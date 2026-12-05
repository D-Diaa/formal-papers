/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.UnifTight

/-!
# General-`p` Magnetic Sobolev Spaces `W^{1,p}_{0,A}(\Omega)`

Develops complexified vector spaces `ComplexVec E`, the classical magnetic gradient
`(∇ + i A) u`, the ambient `L^p` magnetic jet space `MagneticJetLp μ Ω p`, and the zero-boundary
magnetic Sobolev space `MagneticW1p0 μ Ω A p` (`W^{1,p}_{0,A}(Ω)`) for all `1 ≤ p ≤ ∞`, together
with its canonical test-pair and `C¹_c` embeddings (`ofTestPair`, `ofTestPairOfContinuousOn`,
`ofContDiffCompactSupport`).

## Main declarations

* `MagneticSchrodinger.ComplexVec`, `MagneticSchrodinger.magneticClassicalGrad`,
  `MagneticSchrodinger.magneticClassicalGrad_phaseShift`: complexified tangent-vector fiber
  `E ⊕ i E` and classical magnetic gradient `(∇ + i A) f`.
* `MagneticSchrodinger.MagneticJetLp`, `MagneticSchrodinger.magneticTestJetSubmodule`,
  `MagneticSchrodinger.magneticW1p0Submodule`, `MagneticSchrodinger.MagneticW1p0`: general-`p`
  zero-boundary magnetic Sobolev space defined as the closure of complex test jets.
* `MagneticSchrodinger.MagneticW1p0.ofTestPair`,
  `MagneticSchrodinger.MagneticW1p0.ofTestPairOfContinuousOn`,
  `MagneticSchrodinger.MagneticW1p0.ofContDiffCompactSupport`: embeddings from complex test-function
  pairs and compactly supported `C¹` functions.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace MagneticSchrodinger

/-! ### Section 1: Complexified vector fiber `ComplexVec` and classical magnetic gradient -/

section ComplexVecSec

/-- Complexified vector fiber `E ⊕ i E` equipped with the Euclidean product norm `‖(x, y)‖₂`
so that `‖x + i y‖² = ‖x‖² + ‖y‖²`. -/
@[ext]
structure ComplexVec (E : Type*) where
  /-- Underlying `ℓ²` pair `(re, im)`. -/
  toPair : WithLp 2 (E × E)

namespace ComplexVec

/-- Construct a `ComplexVec E` from its real and imaginary parts. -/
def ofPair {E : Type*} (x y : E) : ComplexVec E := ⟨WithLp.toLp 2 (x, y)⟩

/-- Real part of `v : ComplexVec E`. -/
def re {E : Type*} (v : ComplexVec E) : E := WithLp.fst v.toPair

/-- Imaginary part of `v : ComplexVec E`. -/
def im {E : Type*} (v : ComplexVec E) : E := WithLp.snd v.toPair

theorem ofPair_def {E : Type*} (x y : E) :
    ofPair x y = ⟨WithLp.toLp 2 (x, y)⟩ := (rfl)

theorem re_def {E : Type*} (v : ComplexVec E) : v.re = WithLp.fst v.toPair := (rfl)

theorem im_def {E : Type*} (v : ComplexVec E) : v.im = WithLp.snd v.toPair := (rfl)

@[simp] theorem re_ofPair {E : Type*} (x y : E) : (ofPair x y).re = x := (rfl)

@[simp] theorem im_ofPair {E : Type*} (x y : E) : (ofPair x y).im = y := (rfl)

@[simp] theorem ofPair_re_im {E : Type*} (v : ComplexVec E) : ofPair v.re v.im = v := by
  ext; rfl

/-- Extensionality for `ComplexVec E` via real and imaginary parts. -/
@[ext] theorem ext_re_im {E : Type*} {u v : ComplexVec E} (hre : u.re = v.re)
    (him : u.im = v.im) : u = v := by
  rw [← ofPair_re_im u, ← ofPair_re_im v, hre, him]

/-- Embed a real vector `x : E` into `ComplexVec E` with zero imaginary part. -/
def ofReal {E : Type*} [Zero E] (x : E) : ComplexVec E := ofPair x 0

theorem ofReal_def {E : Type*} [Zero E] (x : E) : ofReal x = ofPair x 0 := (rfl)

@[simp] theorem re_ofReal {E : Type*} [Zero E] (x : E) : (ofReal x).re = x := (rfl)

@[simp] theorem im_ofReal {E : Type*} [Zero E] (x : E) : (ofReal x).im = 0 := (rfl)

/-- Complex conjugation on `ComplexVec E`. -/
def conj {E : Type*} [Neg E] (v : ComplexVec E) : ComplexVec E := ofPair v.re (-v.im)

theorem conj_def {E : Type*} [Neg E] (v : ComplexVec E) : v.conj = ofPair v.re (-v.im) := (rfl)

@[simp] theorem re_conj {E : Type*} [Neg E] (v : ComplexVec E) : v.conj.re = v.re := (rfl)

@[simp] theorem im_conj {E : Type*} [Neg E] (v : ComplexVec E) : v.conj.im = -v.im := (rfl)

@[simp] theorem conj_conj {E : Type*} [InvolutiveNeg E] (v : ComplexVec E) :
    v.conj.conj = v := by
  apply ext_re_im <;> simp

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

instance : Zero (ComplexVec E) := ⟨⟨0⟩⟩

instance : Add (ComplexVec E) := ⟨fun u v ↦ ⟨u.toPair + v.toPair⟩⟩

instance : Neg (ComplexVec E) := ⟨fun u ↦ ⟨-u.toPair⟩⟩

instance : Sub (ComplexVec E) := ⟨fun u v ↦ ⟨u.toPair - v.toPair⟩⟩

instance : SMul ℕ (ComplexVec E) := ⟨fun n u ↦ ⟨n • u.toPair⟩⟩

instance : SMul ℤ (ComplexVec E) := ⟨fun n u ↦ ⟨n • u.toPair⟩⟩

instance : AddCommGroup (ComplexVec E) :=
  Function.Injective.addCommGroup ComplexVec.toPair (fun _ _ h ↦ ComplexVec.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem toPair_zero : (0 : ComplexVec E).toPair = 0 := (rfl)

@[simp] theorem toPair_add (u v : ComplexVec E) :
    (u + v).toPair = u.toPair + v.toPair := (rfl)

@[simp] theorem toPair_neg (u : ComplexVec E) : (-u).toPair = -u.toPair := (rfl)

@[simp] theorem toPair_sub (u v : ComplexVec E) :
    (u - v).toPair = u.toPair - v.toPair := (rfl)

@[simp] theorem re_zero : (0 : ComplexVec E).re = 0 := (rfl)

@[simp] theorem im_zero : (0 : ComplexVec E).im = 0 := (rfl)

@[simp] theorem re_add (u v : ComplexVec E) : (u + v).re = u.re + v.re := (rfl)

@[simp] theorem im_add (u v : ComplexVec E) : (u + v).im = u.im + v.im := (rfl)

@[simp] theorem re_neg (u : ComplexVec E) : (-u).re = -u.re := (rfl)

@[simp] theorem im_neg (u : ComplexVec E) : (-u).im = -u.im := (rfl)

@[simp] theorem re_sub (u v : ComplexVec E) : (u - v).re = u.re - v.re := (rfl)

@[simp] theorem im_sub (u v : ComplexVec E) : (u - v).im = u.im - v.im := (rfl)

end AddCommGroup

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

instance : Norm (ComplexVec E) := ⟨fun v ↦ ‖v.toPair‖⟩

instance : Dist (ComplexVec E) := ⟨fun u v ↦ dist u.toPair v.toPair⟩

instance : EDist (ComplexVec E) := ⟨fun u v ↦ edist u.toPair v.toPair⟩

instance : NormedAddCommGroup (ComplexVec E) where
  dist_self u := dist_self u.toPair
  dist_comm u v := dist_comm u.toPair v.toPair
  dist_triangle u v w := dist_triangle u.toPair v.toPair w.toPair
  edist_dist u v := edist_dist u.toPair v.toPair
  eq_of_dist_eq_zero h := ComplexVec.ext (eq_of_dist_eq_zero h)
  dist_eq u v := (dist_eq_norm_neg_add u.toPair v.toPair).trans rfl

theorem norm_eq_toPair (v : ComplexVec E) : ‖v‖ = ‖v.toPair‖ := (rfl)

theorem norm_sq_eq (v : ComplexVec E) : ‖v‖ ^ 2 = ‖v.re‖ ^ 2 + ‖v.im‖ ^ 2 := by
  rw [norm_eq_toPair, WithLp.prod_norm_sq_eq_of_L2 v.toPair, re_def, im_def]

@[simp] theorem norm_conj (v : ComplexVec E) : ‖v.conj‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, re_conj, im_conj,
    norm_neg]

@[simp] theorem norm_ofReal (x : E) : ‖ofReal x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, re_ofReal, im_ofReal, norm_zero,
    zero_pow two_ne_zero, add_zero]

private theorem continuous_toPair : Continuous (toPair : ComplexVec E → WithLp 2 (E × E)) :=
  continuous_iff_continuousAt.2 fun x ↦ by
    rw [Metric.continuousAt_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩

theorem continuous_re : Continuous (re : ComplexVec E → E) :=
  (WithLp.continuous_fst 2 E E).comp continuous_toPair

theorem continuous_im : Continuous (im : ComplexVec E → E) :=
  (WithLp.continuous_snd 2 E E).comp continuous_toPair

theorem continuous_ofPair : Continuous (fun p : E × E ↦ ofPair p.1 p.2) :=
  Metric.continuous_iff.2 fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ by
    have h1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
    have h2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
    rw [dist_eq_norm] at h1 h2
    have hdist : dist (ofPair q.1 q.2) (ofPair p.1 p.2) ≤ ‖q.1 - p.1‖ + ‖q.2 - p.2‖ := by
      rw [dist_eq_norm]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hsq := norm_sq_eq (ofPair q.1 q.2 - ofPair p.1 p.2)
      rw [re_sub, im_sub, re_ofPair, im_ofPair, re_ofPair, im_ofPair] at hsq
      rw [hsq]
      nlinarith [norm_nonneg (q.1 - p.1), norm_nonneg (q.2 - p.2)]
    linarith⟩

end NormedAddCommGroup

section ComplexModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance : SMul ℂ (ComplexVec E) :=
  ⟨fun c v ↦ ofPair (c.re • v.re - c.im • v.im) (c.im • v.re + c.re • v.im)⟩

@[simp] theorem re_smul (c : ℂ) (v : ComplexVec E) :
    (c • v).re = c.re • v.re - c.im • v.im := (rfl)

@[simp] theorem im_smul (c : ℂ) (v : ComplexVec E) :
    (c • v).im = c.im • v.re + c.re • v.im := (rfl)

instance : Module ℂ (ComplexVec E) where
  one_smul v := by apply ext_re_im <;> simp
  mul_smul a b v := by
    apply ext_re_im <;> simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im] <;> module
  smul_zero a := by apply ext_re_im <;> simp
  smul_add a u v := by
    apply ext_re_im <;> simp only [re_smul, im_smul, re_add, im_add] <;> module
  add_smul a b v := by
    apply ext_re_im <;>
      simp only [re_smul, im_smul, Complex.add_re, Complex.add_im, re_add, im_add] <;> module
  zero_smul v := by apply ext_re_im <;> simp

@[simp] theorem re_real_smul (r : ℝ) (v : ComplexVec E) : (r • v).re = r • v.re := by
  simp [← Complex.coe_smul]

@[simp] theorem im_real_smul (r : ℝ) (v : ComplexVec E) : (r • v).im = r • v.im := by
  simp [← Complex.coe_smul]

end ComplexModule

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_smul_eq (c : ℂ) (v : ComplexVec E) : ‖c • v‖ = ‖c‖ * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    norm_sq_eq, norm_sq_eq, re_smul, im_smul, norm_sub_sq_real, norm_add_sq_real,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs]
  ring

instance : NormedSpace ℂ (ComplexVec E) where
  norm_smul_le c v := (norm_smul_eq c v).le

/-- Real-linear isometric equivalence identifying `ComplexVec E` with `WithLp 2 (E × E)`. -/
def toPairₗᵢ : ComplexVec E ≃ₗᵢ[ℝ] WithLp 2 (E × E) where
  toFun := ComplexVec.toPair
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := (WithLp.ext_iff _).2 (Prod.ext (re_real_smul r v) (im_real_smul r v))
  norm_map' _ := rfl

instance [CompleteSpace E] : CompleteSpace (ComplexVec E) :=
  (toPairₗᵢ (E := E)).toIsometryEquiv.completeSpace

/-- Real-part continuous ℝ-linear projection `ComplexVec E →L[ℝ] E`. -/
def reL : ComplexVec E →L[ℝ] E :=
  (WithLp.fstL 2 ℝ E E).comp toPairₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem reL_apply (v : ComplexVec E) : reL v = v.re := (rfl)

/-- Imaginary-part continuous ℝ-linear projection `ComplexVec E →L[ℝ] E`. -/
def imL : ComplexVec E →L[ℝ] E :=
  (WithLp.sndL 2 ℝ E E).comp toPairₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem imL_apply (v : ComplexVec E) : imL v = v.im := (rfl)

/-- Real-vector continuous ℝ-linear embedding `ofRealL : E →L[ℝ] ComplexVec E`. -/
def ofRealL : E →L[ℝ] ComplexVec E :=
  toPairₗᵢ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.id ℝ E |>.prod 0))

@[simp] theorem ofRealL_apply (x : E) : ofRealL x = ofReal x := (rfl)

/-- Complex conjugation as a continuous ℝ-linear isometric equivalence. -/
def conjₗᵢ : ComplexVec E ≃ₗᵢ[ℝ] ComplexVec E where
  toFun := ComplexVec.conj
  invFun := ComplexVec.conj
  left_inv := ComplexVec.conj_conj
  right_inv := ComplexVec.conj_conj
  map_add' u v := by apply ext_re_im <;> simp [neg_add_rev, add_comm]
  map_smul' r v := by apply ext_re_im <;> simp [re_real_smul, im_real_smul]
  norm_map' := ComplexVec.norm_conj

@[simp] theorem conjₗᵢ_apply (v : ComplexVec E) : conjₗᵢ v = v.conj := (rfl)

/-- Action of a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` componentwise on `ComplexVec`. -/
def mapₗᵢ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    ComplexVec E ≃ₗᵢ[ℂ] ComplexVec F where
  toFun v := ofPair (e v.re) (e v.im)
  invFun w := ofPair (e.symm w.re) (e.symm w.im)
  left_inv v := by apply ext_re_im <;> simp
  right_inv w := by apply ext_re_im <;> simp
  map_add' u v := by apply ext_re_im <;> simp
  map_smul' c v := by apply ext_re_im <;> simp [map_sub, map_add, map_smul]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    simp

@[simp] theorem re_mapₗᵢ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (v : ComplexVec E) : (mapₗᵢ e v).re = e v.re := (rfl)

@[simp] theorem im_mapₗᵢ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (v : ComplexVec E) : (mapₗᵢ e v).im = e v.im := (rfl)

end NormedSpace

end ComplexVec

/-! ### Classical magnetic gradient `(∇ + i A) f` -/

section ClassicalMagGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise classical magnetic gradient `(∇ + i A) f(x)` in `ComplexVec E`, defined by
`(∇(Re f)(x) - (Im f)(x) • A(x)) + i (∇(Im f)(x) + (Re f)(x) • A(x))`. -/
def magneticClassicalGrad (A : E → E) (f : E → ℂ) (x : E) : ComplexVec E :=
  ComplexVec.ofPair
    (∇ (fun y ↦ (f y).re) x - (f x).im • A x)
    (∇ (fun y ↦ (f y).im) x + (f x).re • A x)

theorem magneticClassicalGrad_def (A : E → E) (f : E → ℂ) (x : E) :
    magneticClassicalGrad A f x =
      ComplexVec.ofPair
        (∇ (fun y ↦ (f y).re) x - (f x).im • A x)
        (∇ (fun y ↦ (f y).im) x + (f x).re • A x) := (rfl)

@[simp] theorem re_magneticClassicalGrad (A : E → E) (f : E → ℂ) (x : E) :
    (magneticClassicalGrad A f x).re = ∇ (fun y ↦ (f y).re) x - (f x).im • A x := (rfl)

@[simp] theorem im_magneticClassicalGrad (A : E → E) (f : E → ℂ) (x : E) :
    (magneticClassicalGrad A f x).im = ∇ (fun y ↦ (f y).im) x + (f x).re • A x := (rfl)

theorem norm_sq_magneticClassicalGrad (A : E → E) (f : E → ℂ) (x : E) :
    ‖magneticClassicalGrad A f x‖ ^ 2 =
      ‖∇ (fun y ↦ (f y).re) x - (f x).im • A x‖ ^ 2 +
        ‖∇ (fun y ↦ (f y).im) x + (f x).re • A x‖ ^ 2 := by
  rw [ComplexVec.norm_sq_eq, re_magneticClassicalGrad, im_magneticClassicalGrad]

@[simp] theorem magneticClassicalGrad_zero (A : E → E) (x : E) :
    magneticClassicalGrad A 0 x = 0 := by
  apply ComplexVec.ext_re_im <;> simp [gradient]

theorem magneticClassicalGrad_add (A : E → E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    magneticClassicalGrad A (f + g) x =
      magneticClassicalGrad A f x + magneticClassicalGrad A g x := by
  let u₁ : E → ℝ := fun y ↦ (f y).re
  let u₂ : E → ℝ := fun y ↦ (g y).re
  let v₁ : E → ℝ := fun y ↦ (f y).im
  let v₂ : E → ℝ := fun y ↦ (g y).im
  have hre : ∇ (fun y ↦ (f y + g y).re) x = ∇ u₁ x + ∇ u₂ x := by
    have hfun : (fun y ↦ (f y + g y).re) = u₁ + u₂ := funext fun y ↦ Complex.add_re _ _
    rw [hfun]
    exact TauCeti.gradient_add (Complex.reCLM.differentiableAt.comp x hf)
      (Complex.reCLM.differentiableAt.comp x hg)
  have him : ∇ (fun y ↦ (f y + g y).im) x = ∇ v₁ x + ∇ v₂ x := by
    have hfun : (fun y ↦ (f y + g y).im) = v₁ + v₂ := funext fun y ↦ Complex.add_im _ _
    rw [hfun]
    exact TauCeti.gradient_add (Complex.imCLM.differentiableAt.comp x hf)
      (Complex.imCLM.differentiableAt.comp x hg)
  apply ComplexVec.ext_re_im
  · simp only [re_magneticClassicalGrad, ComplexVec.re_add, Pi.add_apply, Complex.add_im]
    rw [hre]
    change (∇ u₁ x + ∇ u₂ x) - (v₁ x + v₂ x) • A x =
      (∇ u₁ x - v₁ x • A x) + (∇ u₂ x - v₂ x • A x)
    module
  · simp only [im_magneticClassicalGrad, ComplexVec.im_add, Pi.add_apply, Complex.add_re]
    rw [him]
    change (∇ v₁ x + ∇ v₂ x) + (u₁ x + u₂ x) • A x =
      (∇ v₁ x + u₁ x • A x) + (∇ v₂ x + u₂ x • A x)
    module

theorem magneticClassicalGrad_smul (A : E → E) (c : ℂ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    magneticClassicalGrad A (fun y ↦ c * f y) x = c • magneticClassicalGrad A f x := by
  let u : E → ℝ := fun y ↦ (f y).re
  let v : E → ℝ := fun y ↦ (f y).im
  have hu_diff : DifferentiableAt ℝ u x := Complex.reCLM.differentiableAt.comp x hf
  have hv_diff : DifferentiableAt ℝ v x := Complex.imCLM.differentiableAt.comp x hf
  have hre : ∇ (fun y ↦ (c * f y).re) x = c.re • ∇ u x - c.im • ∇ v x := by
    have hfn : (fun y ↦ (c * f y).re) = c.re • u - c.im • v := funext fun y ↦ by
      simp [u, v, Complex.mul_re, smul_eq_mul]
    rw [hfn, TauCeti.gradient_sub (hu_diff.const_smul c.re) (hv_diff.const_smul c.im),
      TauCeti.gradient_const_smul, TauCeti.gradient_const_smul, conj_trivial, conj_trivial]
  have him : ∇ (fun y ↦ (c * f y).im) x = c.re • ∇ v x + c.im • ∇ u x := by
    have hfn : (fun y ↦ (c * f y).im) = c.re • v + c.im • u := funext fun y ↦ by
      simp only [u, v, Complex.mul_im, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfn, TauCeti.gradient_add (hv_diff.const_smul c.re) (hu_diff.const_smul c.im),
      TauCeti.gradient_const_smul, TauCeti.gradient_const_smul, conj_trivial, conj_trivial]
  apply ComplexVec.ext_re_im
  · simp only [re_magneticClassicalGrad, ComplexVec.re_smul, Complex.mul_im]
    rw [hre]
    change (c.re • ∇ u x - c.im • ∇ v x) - (c.re * v x + c.im * u x) • A x =
      c.re • (∇ u x - v x • A x) - c.im • (∇ v x + u x • A x)
    module
  · simp only [im_magneticClassicalGrad, ComplexVec.im_smul, Complex.mul_re]
    rw [him]
    change (c.re • ∇ v x + c.im • ∇ u x) + (c.re * u x - c.im * v x) • A x =
      c.im • (∇ u x - v x • A x) + c.re • (∇ v x + u x • A x)
    module

theorem magneticClassicalGrad_conj (A : E → E) (f : E → ℂ) (x : E) :
    magneticClassicalGrad (-A) (fun y ↦ star (f y)) x = (magneticClassicalGrad A f x).conj := by
  apply ComplexVec.ext_re_im
  · simp
  · simp only [im_magneticClassicalGrad, Pi.neg_apply, Complex.star_def, Complex.conj_im,
      Complex.conj_re, ComplexVec.im_conj, neg_add_rev]
    rw [show (fun y ↦ -(f y).im) = -(fun y ↦ (f y).im) from rfl, TauCeti.gradient_neg]
    module

private lemma gradient_mul_real {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ∇ (fun y ↦ u y * v y) x = u x • ∇ v x + v x • ∇ u x := by
  have hfd : HasFDerivAt (fun y ↦ u y * v y)
      (u x • fderiv ℝ v x + v x • fderiv ℝ u x) x :=
    hu.hasFDerivAt.mul hv.hasFDerivAt
  simp only [_root_.gradient, hfd.fderiv, map_add, map_smul]

/-- **Gauge phase-shift identity**:
`(∇ + i (A + ∇φ))(e^{-i φ} f) = e^{-i φ} (∇ + i A) f` at any differentiability point `x`. -/
theorem magneticClassicalGrad_phaseShift (A : E → E) {φ : E → ℝ} {f : E → ℂ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    magneticClassicalGrad (fun y ↦ A y + ∇ φ y)
        (fun y ↦ Complex.exp (-Complex.I * (φ y : ℂ)) * f y) x =
      Complex.exp (-Complex.I * (φ x : ℂ)) • magneticClassicalGrad A f x := by
  set c : E → ℝ := fun y ↦ Real.cos (φ y)
  set s : E → ℝ := fun y ↦ Real.sin (φ y)
  set u : E → ℝ := fun y ↦ (f y).re
  set v : E → ℝ := fun y ↦ (f y).im
  have hexp : ∀ y, Complex.exp (-Complex.I * (φ y : ℂ)) =
      (c y : ℂ) - (s y : ℂ) * Complex.I := fun y ↦ by
    rw [show (-Complex.I * (φ y : ℂ)) = ((-φ y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin, c, s]
    ring
  have hc_diff : DifferentiableAt ℝ c x := Real.differentiable_cos.differentiableAt.comp x hφ
  have hs_diff : DifferentiableAt ℝ s x := Real.differentiable_sin.differentiableAt.comp x hφ
  have hc_grad : ∇ c x = -(s x) • ∇ φ x :=
    ((Real.hasDerivAt_cos (φ x)).comp_hasGradientAt hφ.hasGradientAt).gradient
  have hs_grad : ∇ s x = c x • ∇ φ x :=
    ((Real.hasDerivAt_sin (φ x)).comp_hasGradientAt hφ.hasGradientAt).gradient
  have hu_diff : DifferentiableAt ℝ u x := Complex.reCLM.differentiableAt.comp x hf
  have hv_diff : DifferentiableAt ℝ v x := Complex.imCLM.differentiableAt.comp x hf
  have hre_eq : (fun y ↦ (Complex.exp (-Complex.I * (φ y : ℂ)) * f y).re) =
      c * u + s * v := funext fun y ↦ by
    rw [hexp y]; simp [u, v, mul_comm]
  have him_eq : (fun y ↦ (Complex.exp (-Complex.I * (φ y : ℂ)) * f y).im) =
      c * v - s * u := funext fun y ↦ by
    rw [hexp y]; simp [u, v, mul_comm, sub_eq_add_neg, add_comm]
  have hgrad_re : ∇ (fun y ↦ (Complex.exp (-Complex.I * (φ y : ℂ)) * f y).re) x =
      (c x • ∇ u x + u x • (-(s x) • ∇ φ x)) + (s x • ∇ v x + v x • (c x • ∇ φ x)) := by
    rw [hre_eq, TauCeti.gradient_add (hc_diff.mul hu_diff) (hs_diff.mul hv_diff),
      show c * u = fun y ↦ c y * u y from rfl, show s * v = fun y ↦ s y * v y from rfl,
      gradient_mul_real hc_diff hu_diff, gradient_mul_real hs_diff hv_diff, hc_grad, hs_grad]
  have hgrad_im : ∇ (fun y ↦ (Complex.exp (-Complex.I * (φ y : ℂ)) * f y).im) x =
      (c x • ∇ v x + v x • (-(s x) • ∇ φ x)) - (s x • ∇ u x + u x • (c x • ∇ φ x)) := by
    rw [him_eq, TauCeti.gradient_sub (hc_diff.mul hv_diff) (hs_diff.mul hu_diff),
      show c * v = fun y ↦ c y * v y from rfl, show s * u = fun y ↦ s y * u y from rfl,
      gradient_mul_real hc_diff hv_diff, gradient_mul_real hs_diff hu_diff, hc_grad, hs_grad]
  have hre_x : (Complex.exp (-Complex.I * (φ x : ℂ))).re = c x := by
    rw [hexp x]; simp
  have him_x : (Complex.exp (-Complex.I * (φ x : ℂ))).im = -s x := by
    rw [hexp x]; simp
  have hprod_re : (Complex.exp (-Complex.I * (φ x : ℂ)) * f x).re = c x * u x + s x * v x :=
    congrFun hre_eq x
  have hprod_im : (Complex.exp (-Complex.I * (φ x : ℂ)) * f x).im = c x * v x - s x * u x :=
    congrFun him_eq x
  apply ComplexVec.ext_re_im
  · simp only [re_magneticClassicalGrad, ComplexVec.re_smul, hgrad_re, hre_x, him_x, hprod_im]
    change (c x • ∇ u x + u x • (-s x • ∇ φ x)) + (s x • ∇ v x + v x • (c x • ∇ φ x)) -
        (c x * v x - s x * u x) • (A x + ∇ φ x) =
      c x • (∇ u x - v x • A x) - (-s x) • (∇ v x + u x • A x)
    module
  · simp only [im_magneticClassicalGrad, ComplexVec.im_smul, hgrad_im, hre_x, him_x, hprod_re]
    change (c x • ∇ v x + v x • (-s x • ∇ φ x)) - (s x • ∇ u x + u x • (c x • ∇ φ x)) +
        (c x * u x + s x * v x) • (A x + ∇ φ x) =
      (-s x) • (∇ u x - v x • A x) + c x • (∇ v x + u x • A x)
    module

end ClassicalMagGrad

end ComplexVecSec

/-! ### Section 2: `MagneticJetLp`, `magneticTestJetSubmodule`, and `MagneticW1p0` -/

section MagneticJetAndSpace

section MagneticJetDef

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Ambient `L^p` space of magnetic value-gradient jets `(u, (∇ + i A) u)` on `Ω`. -/
@[ext]
structure MagneticJetLp (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] where
  /-- Underlying `ℓ²` pair `(u, G)` in
  `Lp ℂ p (μ.restrict Ω) × Lp (ComplexVec E) p (μ.restrict Ω)`. -/
  toPair : WithLp 2 (Lp ℂ p (μ.restrict Ω) × Lp (ComplexVec E) p (μ.restrict Ω))

namespace MagneticJetLp

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Construct a `MagneticJetLp` jet from its `L^p` value and magnetic gradient components. -/
def ofPair (u : Lp ℂ p (μ.restrict Ω)) (g : Lp (ComplexVec E) p (μ.restrict Ω)) :
    MagneticJetLp μ Ω p :=
  ⟨WithLp.toLp 2 (u, g)⟩

/-- `L^p` value component of a magnetic jet. -/
def value (J : MagneticJetLp μ Ω p) : Lp ℂ p (μ.restrict Ω) := WithLp.fst J.toPair

/-- `L^p` magnetic gradient component of a magnetic jet. -/
def magGrad (J : MagneticJetLp μ Ω p) : Lp (ComplexVec E) p (μ.restrict Ω) := WithLp.snd J.toPair

theorem ofPair_def (u : Lp ℂ p (μ.restrict Ω)) (g : Lp (ComplexVec E) p (μ.restrict Ω)) :
    ofPair u g = ⟨WithLp.toLp 2 (u, g)⟩ := (rfl)

theorem value_def (J : MagneticJetLp μ Ω p) : J.value = WithLp.fst J.toPair := (rfl)

theorem magGrad_def (J : MagneticJetLp μ Ω p) : J.magGrad = WithLp.snd J.toPair := (rfl)

@[simp] theorem value_ofPair (u : Lp ℂ p (μ.restrict Ω))
    (g : Lp (ComplexVec E) p (μ.restrict Ω)) : (ofPair u g).value = u := (rfl)

@[simp] theorem magGrad_ofPair (u : Lp ℂ p (μ.restrict Ω))
    (g : Lp (ComplexVec E) p (μ.restrict Ω)) : (ofPair u g).magGrad = g := (rfl)

@[simp] theorem ofPair_value_magGrad (J : MagneticJetLp μ Ω p) :
    ofPair J.value J.magGrad = J := by
  ext; rfl

/-- Extensionality for `MagneticJetLp` via value and magnetic-gradient components. -/
@[ext] theorem ext_value_magGrad {J K : MagneticJetLp μ Ω p} (hv : J.value = K.value)
    (hg : J.magGrad = K.magGrad) : J = K := by
  rw [← ofPair_value_magGrad J, ← ofPair_value_magGrad K, hv, hg]

instance : Zero (MagneticJetLp μ Ω p) := ⟨⟨0⟩⟩

instance : Add (MagneticJetLp μ Ω p) := ⟨fun J K ↦ ⟨J.toPair + K.toPair⟩⟩

instance : Neg (MagneticJetLp μ Ω p) := ⟨fun J ↦ ⟨-J.toPair⟩⟩

instance : Sub (MagneticJetLp μ Ω p) := ⟨fun J K ↦ ⟨J.toPair - K.toPair⟩⟩

instance : SMul ℕ (MagneticJetLp μ Ω p) := ⟨fun n J ↦ ⟨n • J.toPair⟩⟩

instance : SMul ℤ (MagneticJetLp μ Ω p) := ⟨fun n J ↦ ⟨n • J.toPair⟩⟩

instance : AddCommGroup (MagneticJetLp μ Ω p) :=
  Function.Injective.addCommGroup MagneticJetLp.toPair (fun _ _ h ↦ MagneticJetLp.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Norm (MagneticJetLp μ Ω p) := ⟨fun J ↦ ‖J.toPair‖⟩

instance : Dist (MagneticJetLp μ Ω p) := ⟨fun J K ↦ dist J.toPair K.toPair⟩

instance : EDist (MagneticJetLp μ Ω p) := ⟨fun J K ↦ edist J.toPair K.toPair⟩

instance : NormedAddCommGroup (MagneticJetLp μ Ω p) where
  dist_self J := dist_self J.toPair
  dist_comm J K := dist_comm J.toPair K.toPair
  dist_triangle J K L := dist_triangle J.toPair K.toPair L.toPair
  edist_dist J K := edist_dist J.toPair K.toPair
  eq_of_dist_eq_zero h := MagneticJetLp.ext (eq_of_dist_eq_zero h)
  dist_eq J K := (dist_eq_norm_neg_add J.toPair K.toPair).trans rfl

@[simp] theorem toPair_zero : (0 : MagneticJetLp μ Ω p).toPair = 0 := (rfl)

@[simp] theorem toPair_add (J K : MagneticJetLp μ Ω p) :
    (J + K).toPair = J.toPair + K.toPair := (rfl)

@[simp] theorem toPair_neg (J : MagneticJetLp μ Ω p) : (-J).toPair = -J.toPair := (rfl)

@[simp] theorem toPair_sub (J K : MagneticJetLp μ Ω p) :
    (J - K).toPair = J.toPair - K.toPair := (rfl)

@[simp] theorem value_zero : (0 : MagneticJetLp μ Ω p).value = 0 := (rfl)

@[simp] theorem magGrad_zero : (0 : MagneticJetLp μ Ω p).magGrad = 0 := (rfl)

@[simp] theorem value_add (J K : MagneticJetLp μ Ω p) :
    (J + K).value = J.value + K.value := (rfl)

@[simp] theorem magGrad_add (J K : MagneticJetLp μ Ω p) :
    (J + K).magGrad = J.magGrad + K.magGrad := (rfl)

@[simp] theorem value_neg (J : MagneticJetLp μ Ω p) : (-J).value = -J.value := (rfl)

@[simp] theorem magGrad_neg (J : MagneticJetLp μ Ω p) : (-J).magGrad = -J.magGrad := (rfl)

@[simp] theorem value_sub (J K : MagneticJetLp μ Ω p) :
    (J - K).value = J.value - K.value := (rfl)

@[simp] theorem magGrad_sub (J K : MagneticJetLp μ Ω p) :
    (J - K).magGrad = J.magGrad - K.magGrad := (rfl)

theorem norm_eq_toPair (J : MagneticJetLp μ Ω p) : ‖J‖ = ‖J.toPair‖ := (rfl)

theorem norm_sq_eq (J : MagneticJetLp μ Ω p) :
    ‖J‖ ^ 2 = ‖J.value‖ ^ 2 + ‖J.magGrad‖ ^ 2 := by
  rw [norm_eq_toPair, WithLp.prod_norm_sq_eq_of_L2 J.toPair, value_def, magGrad_def]

end MagneticJetLp

end MagneticJetDef

section MagneticJetModule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace MagneticJetLp

instance : SMul ℂ (MagneticJetLp μ Ω p) := ⟨fun c J ↦ ⟨c • J.toPair⟩⟩

instance : Module ℂ (MagneticJetLp μ Ω p) :=
  Function.Injective.module ℂ
    { toFun := MagneticJetLp.toPair
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ MagneticJetLp.ext h) (fun _ _ ↦ rfl)

instance : NormedSpace ℂ (MagneticJetLp μ Ω p) where
  norm_smul_le c J := norm_smul_le c J.toPair

@[simp] theorem toPair_smul (c : ℂ) (J : MagneticJetLp μ Ω p) :
    (c • J).toPair = c • J.toPair := (rfl)

@[simp] theorem value_smul (c : ℂ) (J : MagneticJetLp μ Ω p) :
    (c • J).value = c • J.value := (rfl)

@[simp] theorem magGrad_smul (c : ℂ) (J : MagneticJetLp μ Ω p) :
    (c • J).magGrad = c • J.magGrad := (rfl)

/-- Complex-linear isometric equivalence identifying `MagneticJetLp μ Ω p` with
`WithLp 2 (Lp ℂ p (μ.restrict Ω) × Lp (ComplexVec E) p (μ.restrict Ω))`. -/
def toPairₗᵢ :
    MagneticJetLp μ Ω p ≃ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ p (μ.restrict Ω) × Lp (ComplexVec E) p (μ.restrict Ω)) where
  toFun := MagneticJetLp.toPair
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance [CompleteSpace E] : CompleteSpace (MagneticJetLp μ Ω p) :=
  (toPairₗᵢ (μ := μ) (Ω := Ω) (p := p)).toIsometryEquiv.completeSpace

/-- Continuous ℂ-linear projection sending a magnetic jet to its `L^p` value component. -/
def valueL : MagneticJetLp μ Ω p →L[ℂ] Lp ℂ p (μ.restrict Ω) :=
  (WithLp.fstL 2 ℂ (Lp ℂ p (μ.restrict Ω)) (Lp (ComplexVec E) p (μ.restrict Ω))).comp
    toPairₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem valueL_apply (J : MagneticJetLp μ Ω p) : valueL J = J.value := (rfl)

/-- Continuous ℂ-linear projection sending a magnetic jet to its `L^p` magnetic gradient. -/
def magGradL : MagneticJetLp μ Ω p →L[ℂ] Lp (ComplexVec E) p (μ.restrict Ω) :=
  (WithLp.sndL 2 ℂ (Lp ℂ p (μ.restrict Ω)) (Lp (ComplexVec E) p (μ.restrict Ω))).comp
    toPairₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem magGradL_apply (J : MagneticJetLp μ Ω p) : magGradL J = J.magGrad := (rfl)

end MagneticJetLp

end MagneticJetModule

section MagneticSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E]

/-- The complex submodule of `MagneticJetLp μ Ω p` consisting of jets represented by pairs of
real test functions `(φ, ψ) : 𝓓(Ω, ℝ) × 𝓓(Ω, ℝ)` as `(φ + i ψ, (∇ + i A)(φ + i ψ))`. -/
def magneticTestJetSubmodule (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (A : E → E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ (MagneticJetLp μ Ω p) where
  carrier := { J : MagneticJetLp μ Ω p |
    ∃ φ ψ : 𝓓(Ω, ℝ),
      (J.value : E → ℂ) =ᵐ[μ.restrict Ω] (fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ)) ∧
      (J.magGrad : E → ComplexVec E) =ᵐ[μ.restrict Ω]
        fun x ↦ magneticClassicalGrad A (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x }
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ p (μ.restrict Ω)] with x hx
      rw [MagneticJetLp.value_zero, hx, Pi.zero_apply]
      simp
    · filter_upwards [Lp.coeFn_zero (ComplexVec E) p (μ.restrict Ω)] with x hx
      rw [MagneticJetLp.magGrad_zero, hx, Pi.zero_apply]
      have h0 : (fun y : E ↦ (((0 : 𝓓(Ω, ℝ)) y : ℝ) : ℂ) +
          Complex.I * (((0 : 𝓓(Ω, ℝ)) y : ℝ) : ℂ)) = 0 := by
        funext y; simp
      rw [h0, magneticClassicalGrad_zero]
  add_mem' := by
    rintro J K ⟨φ₁, ψ₁, hJv, hJg⟩ ⟨φ₂, ψ₂, hKv, hKg⟩
    refine ⟨φ₁ + φ₂, ψ₁ + ψ₂, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add J.value K.value, hJv, hKv] with x ha h1 h2
      rw [MagneticJetLp.value_add, ha, Pi.add_apply, h1, h2]
      simp only [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add]
      ring
    · filter_upwards [Lp.coeFn_add J.magGrad K.magGrad, hJg, hKg] with x ha h1 h2
      rw [MagneticJetLp.magGrad_add, ha, Pi.add_apply, h1, h2]
      let f₁ : E → ℂ := fun y ↦ (φ₁ y : ℂ) + Complex.I * (ψ₁ y : ℂ)
      let f₂ : E → ℂ := fun y ↦ (φ₂ y : ℂ) + Complex.I * (ψ₂ y : ℂ)
      have hf₁ : DifferentiableAt ℝ f₁ x :=
        (Complex.ofRealCLM.differentiableAt.comp x (φ₁.contDiff.differentiable (by simp) x)).add
          ((Complex.ofRealCLM.differentiableAt.comp x
            (ψ₁.contDiff.differentiable (by simp) x)).const_mul Complex.I)
      have hf₂ : DifferentiableAt ℝ f₂ x :=
        (Complex.ofRealCLM.differentiableAt.comp x (φ₂.contDiff.differentiable (by simp) x)).add
          ((Complex.ofRealCLM.differentiableAt.comp x
            (ψ₂.contDiff.differentiable (by simp) x)).const_mul Complex.I)
      have hsum : (fun y ↦ ((φ₁ + φ₂) y : ℂ) + Complex.I * ((ψ₁ + ψ₂) y : ℂ)) = f₁ + f₂ := by
        funext y; simp only [f₁, f₂, FunLike.coe_add, Pi.add_apply, Complex.ofReal_add]
        ring
      rw [hsum]
      exact (magneticClassicalGrad_add A hf₁ hf₂).symm
  smul_mem' := by
    rintro c J ⟨φ, ψ, hJv, hJg⟩
    refine ⟨c.re • φ - c.im • ψ, c.im • φ + c.re • ψ, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c J.value, hJv] with x hs h1
      rw [MagneticJetLp.value_smul, hs, Pi.smul_apply, smul_eq_mul, h1]
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring_nf; simp [Complex.I_sq]; ring
    · filter_upwards [Lp.coeFn_smul c J.magGrad, hJg] with x hs h1
      rw [MagneticJetLp.magGrad_smul, hs, Pi.smul_apply, h1]
      let f : E → ℂ := fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)
      have hf : DifferentiableAt ℝ f x :=
        (Complex.ofRealCLM.differentiableAt.comp x (φ.contDiff.differentiable (by simp) x)).add
          ((Complex.ofRealCLM.differentiableAt.comp x
            (ψ.contDiff.differentiable (by simp) x)).const_mul Complex.I)
      have hcf : (fun y ↦ (((c.re • φ - c.im • ψ) y : ℝ) : ℂ) +
            Complex.I * (((c.im • φ + c.re • ψ) y : ℝ) : ℂ)) = fun y ↦ c * f y := by
        funext y
        simp only [f, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_add, Complex.ofReal_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring_nf; simp [Complex.I_sq]; ring
      rw [hcf]
      exact (magneticClassicalGrad_smul A c hf).symm

theorem mem_magneticTestJetSubmodule_iff {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : MagneticJetLp μ Ω p) :
    J ∈ magneticTestJetSubmodule μ Ω A p ↔
      ∃ φ ψ : 𝓓(Ω, ℝ),
        (J.value : E → ℂ) =ᵐ[μ.restrict Ω] (fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ)) ∧
        (J.magGrad : E → ComplexVec E) =ᵐ[μ.restrict Ω]
          fun x ↦ magneticClassicalGrad A (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x :=
  Iff.rfl

/-- The closed submodule `W^{1,p}_{0,A}(Ω)` inside `MagneticJetLp μ Ω p`, defined as the
topological closure of `magneticTestJetSubmodule μ Ω A p`. -/
def magneticW1p0Submodule (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (A : E → E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ClosedSubmodule ℂ (MagneticJetLp μ Ω p) :=
  ⟨(magneticTestJetSubmodule μ Ω A p).topologicalClosure,
    (magneticTestJetSubmodule μ Ω A p).isClosed_topologicalClosure⟩

theorem coe_magneticW1p0Submodule (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (A : E → E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (magneticW1p0Submodule μ Ω A p : Set (MagneticJetLp μ Ω p)) =
      closure (magneticTestJetSubmodule μ Ω A p : Set (MagneticJetLp μ Ω p)) :=
  Submodule.topologicalClosure_coe _

theorem magneticW1p0Submodule_subset_of_isClosed {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : Set (MagneticJetLp μ Ω p)} (hs : IsClosed s)
    (h : ∀ J ∈ magneticTestJetSubmodule μ Ω A p, J ∈ s) :
    (magneticW1p0Submodule μ Ω A p : Set (MagneticJetLp μ Ω p)) ⊆ s := by
  rw [coe_magneticW1p0Submodule]
  exact closure_minimal (fun J hJ ↦ h J hJ) hs

/-- The zero-boundary magnetic Sobolev space `W^{1,p}_{0,A}(Ω)`. -/
abbrev MagneticW1p0 (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (A : E → E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  (magneticW1p0Submodule μ Ω A p).toSubmodule

end MagneticSubmodule

section MagneticW1p0API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {A : E → E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace MagneticW1p0

instance instNormedAddCommGroup : NormedAddCommGroup (MagneticW1p0 μ Ω A p) := inferInstance

instance instNormedSpace : NormedSpace ℂ (MagneticW1p0 μ Ω A p) := inferInstance

instance : Nonempty (MagneticW1p0 μ Ω A p) := ⟨0⟩

instance : CompleteSpace (MagneticW1p0 μ Ω A p) :=
  (magneticW1p0Submodule μ Ω A p).isClosed.completeSpace_coe

/-- Continuous ℂ-linear value projection `MagneticW1p0 μ Ω A p →L[ℂ] Lp ℂ p (μ.restrict Ω)`. -/
def valueL : MagneticW1p0 μ Ω A p →L[ℂ] Lp ℂ p (μ.restrict Ω) :=
  MagneticJetLp.valueL.comp (magneticW1p0Submodule μ Ω A p).toSubmodule.subtypeL

/-- `L^p` value component of `u : MagneticW1p0 μ Ω A p`. -/
def value (u : MagneticW1p0 μ Ω A p) : Lp ℂ p (μ.restrict Ω) := valueL u

theorem value_def (u : MagneticW1p0 μ Ω A p) :
    value u = (u : MagneticJetLp μ Ω p).value := (rfl)

@[simp] theorem valueL_apply (u : MagneticW1p0 μ Ω A p) : valueL u = value u := (rfl)

/-- Continuous ℂ-linear magnetic-gradient projection
`MagneticW1p0 μ Ω A p →L[ℂ] Lp (ComplexVec E) p (μ.restrict Ω)`. -/
def magGradL : MagneticW1p0 μ Ω A p →L[ℂ] Lp (ComplexVec E) p (μ.restrict Ω) :=
  MagneticJetLp.magGradL.comp (magneticW1p0Submodule μ Ω A p).toSubmodule.subtypeL

/-- `L^p` magnetic-gradient component of `u : MagneticW1p0 μ Ω A p`. -/
def magGrad (u : MagneticW1p0 μ Ω A p) : Lp (ComplexVec E) p (μ.restrict Ω) := magGradL u

theorem magGrad_def (u : MagneticW1p0 μ Ω A p) :
    magGrad u = (u : MagneticJetLp μ Ω p).magGrad := (rfl)

@[simp] theorem magGradL_apply (u : MagneticW1p0 μ Ω A p) : magGradL u = magGrad u := (rfl)

/-- Extensionality for `MagneticW1p0` via `value` and `magGrad`. -/
@[ext] theorem ext {u v : MagneticW1p0 μ Ω A p} (hv : value u = value v)
    (hg : magGrad u = magGrad v) : u = v :=
  Subtype.ext (MagneticJetLp.ext_value_magGrad hv hg)

@[simp] theorem value_zero : value (0 : MagneticW1p0 μ Ω A p) = 0 := (rfl)

@[simp] theorem magGrad_zero : magGrad (0 : MagneticW1p0 μ Ω A p) = 0 := (rfl)

@[simp] theorem value_add (u v : MagneticW1p0 μ Ω A p) :
    value (u + v) = value u + value v := (rfl)

@[simp] theorem magGrad_add (u v : MagneticW1p0 μ Ω A p) :
    magGrad (u + v) = magGrad u + magGrad v := (rfl)

@[simp] theorem value_neg (u : MagneticW1p0 μ Ω A p) : value (-u) = -value u := (rfl)

@[simp] theorem magGrad_neg (u : MagneticW1p0 μ Ω A p) : magGrad (-u) = -magGrad u := (rfl)

@[simp] theorem value_sub (u v : MagneticW1p0 μ Ω A p) :
    value (u - v) = value u - value v := (rfl)

@[simp] theorem magGrad_sub (u v : MagneticW1p0 μ Ω A p) :
    magGrad (u - v) = magGrad u - magGrad v := (rfl)

@[simp] theorem value_smul (c : ℂ) (u : MagneticW1p0 μ Ω A p) :
    value (c • u) = c • value u := (rfl)

@[simp] theorem magGrad_smul (c : ℂ) (u : MagneticW1p0 μ Ω A p) :
    magGrad (c • u) = c • magGrad u := (rfl)

theorem norm_sq_eq (u : MagneticW1p0 μ Ω A p) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖magGrad u‖ ^ 2 :=
  MagneticJetLp.norm_sq_eq (u : MagneticJetLp μ Ω p)

end MagneticW1p0

end MagneticW1p0API

end MagneticJetAndSpace

/-! ### Section 3: Constructors, embeddings, extensions, symmetries, and gauge invariance -/

section ConstructorsAndSymmetries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace MagneticW1p0

omit [FiniteDimensional ℝ E] in
private theorem memLp_testPair_val {Ω : Opens E} (p : ℝ≥0∞) (φ ψ : 𝓓(Ω, ℝ)) :
    MemLp (fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ)) p (μ.restrict Ω) := by
  have h1 : MemLp (fun x ↦ (φ x : ℂ)) p (μ.restrict Ω) :=
    (Complex.ofRealCLM.continuous.comp φ.continuous).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have h2 : MemLp (fun x ↦ Complex.I * (ψ x : ℂ)) p (μ.restrict Ω) :=
    (continuous_const.mul
      (Complex.ofRealCLM.continuous.comp ψ.continuous)).memLp_of_hasCompactSupport
      ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  exact h1.add h2

private theorem memLp_classicalMagGrad_of_compact_bound {Ω : Opens E} {A : E → E} {p : ℝ≥0∞}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) {K : Set E} (hK : IsCompact K)
    {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hfs : ∀ x ∉ K, f x = 0) {M : ℝ}
    (hAb : ∀ x ∈ K, ‖A x‖ ≤ M) :
    MemLp (magneticClassicalGrad A f) p (μ.restrict Ω) := by
  have hre_supp : ∀ x ∉ K, ∇ (fun y ↦ (f y).re) x = 0 := fun x hx ↦ by
    have hev : (fun y ↦ (f y).re) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono ((isOpen_compl_iff.mpr hK.isClosed).mem_nhds hx)
        fun y hy ↦ by simp [hfs y hy]
    simp [_root_.gradient, hev.fderiv_eq]
  have him_supp : ∀ x ∉ K, ∇ (fun y ↦ (f y).im) x = 0 := fun x hx ↦ by
    have hev : (fun y ↦ (f y).im) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono ((isOpen_compl_iff.mpr hK.isClosed).mem_nhds hx)
        fun y hy ↦ by simp [hfs y hy]
    simp [_root_.gradient, hev.fderiv_eq]
  have hre_cd : ContDiff ℝ 1 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.comp hf
  have him_cd : ContDiff ℝ 1 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.comp hf
  have hre_cpt : HasCompactSupport (fun y ↦ (f y).re) :=
    HasCompactSupport.intro hK fun x hx ↦ by simp [hfs x hx]
  have him_cpt : HasCompactSupport (fun y ↦ (f y).im) :=
    HasCompactSupport.intro hK fun x hx ↦ by simp [hfs x hx]
  have hgre : MemLp (∇ (fun y ↦ (f y).re)) p (μ.restrict Ω) :=
    (_root_.ContDiff.continuous_gradient hre_cd one_ne_zero).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK hre_supp)
  have hgim : MemLp (∇ (fun y ↦ (f y).im)) p (μ.restrict Ω) :=
    (_root_.ContDiff.continuous_gradient him_cd one_ne_zero).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK him_supp)
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hAre : MemLp (fun x ↦ (f x).im • A x) p (μ.restrict Ω) := by
    have him_lp : MemLp (fun x ↦ (f x).im) p (μ.restrict Ω) :=
      him_cd.continuous.memLp_of_hasCompactSupport him_cpt
    refine MemLp.of_le (him_lp.const_mul (max M 0)) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact him_cd.continuous.aestronglyMeasurable.smul hAm
    · by_cases hxK : x ∈ K
      · rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0,
          mul_comm (max M 0)]
        exact mul_le_mul_of_nonneg_left ((hAb x hxK).trans (le_max_left M 0)) (abs_nonneg _)
      · have hfx0 : (f x).im = 0 := by simp [hfs x hxK]
        simp [hfx0]
  have hAim : MemLp (fun x ↦ (f x).re • A x) p (μ.restrict Ω) := by
    have hre_lp : MemLp (fun x ↦ (f x).re) p (μ.restrict Ω) :=
      hre_cd.continuous.memLp_of_hasCompactSupport hre_cpt
    refine MemLp.of_le (hre_lp.const_mul (max M 0)) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact hre_cd.continuous.aestronglyMeasurable.smul hAm
    · by_cases hxK : x ∈ K
      · rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0,
          mul_comm (max M 0)]
        exact mul_le_mul_of_nonneg_left ((hAb x hxK).trans (le_max_left M 0)) (abs_nonneg _)
      · have hfx0 : (f x).re = 0 := by simp [hfs x hxK]
        simp [hfx0]
  have hre_diff : MemLp (fun x ↦ ∇ (fun y ↦ (f y).re) x - (f x).im • A x) p (μ.restrict Ω) :=
    hgre.sub hAre
  have him_diff : MemLp (fun x ↦ ∇ (fun y ↦ (f y).im) x + (f x).re • A x) p (μ.restrict Ω) :=
    hgim.add hAim
  refine MemLp.of_le (hre_diff.norm.add him_diff.norm) ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ComplexVec.continuous_ofPair.comp_aestronglyMeasurable
      (hre_diff.aestronglyMeasurable.prodMk him_diff.aestronglyMeasurable)
  · rw [Pi.add_apply]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [norm_sq_magneticClassicalGrad, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (∇ (fun y ↦ (f y).re) x - (f x).im • A x),
      norm_nonneg (∇ (fun y ↦ (f y).im) x + (f x).re • A x)]

private lemma memLp_testPair_magGrad {Ω : Opens E} {A : E → E} {p : ℝ≥0∞}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) {M : ℝ} (φ ψ : 𝓓(Ω, ℝ))
    (hAb : ∀ x ∈ tsupport (φ : E → ℝ) ∪ tsupport (ψ : E → ℝ), ‖A x‖ ≤ M) :
    MemLp (fun x ↦ magneticClassicalGrad A (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x)
      p (μ.restrict Ω) :=
  memLp_classicalMagGrad_of_compact_bound hAm
    (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact)
    ((Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.of_le (by simp)))))
    (fun x hx ↦ by
      have h1 : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hx (Or.inl h)
      have h2 : x ∉ tsupport (ψ : E → ℝ) := fun h ↦ hx (Or.inr h)
      simp [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2])
    hAb

/-- Embed a pair of real test functions `(φ, ψ) : 𝓓(Ω, ℝ) × 𝓓(Ω, ℝ)` into `MagneticW1p0 μ Ω A p`
when `A` is a.e. strongly measurable on `Ω` and bounded on `tsupport φ ∪ tsupport ψ`. -/
def ofTestPair {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) {M : ℝ} (φ ψ : 𝓓(Ω, ℝ))
    (hAb : ∀ x ∈ tsupport (φ : E → ℝ) ∪ tsupport (ψ : E → ℝ), ‖A x‖ ≤ M) :
    MagneticW1p0 μ Ω A p :=
  ⟨MagneticJetLp.ofPair
    ((memLp_testPair_val p φ ψ).toLp _)
    ((memLp_testPair_magGrad hAm φ ψ hAb).toLp _),
    Submodule.le_topologicalClosure _ ⟨φ, ψ,
      (memLp_testPair_val p φ ψ).coeFn_toLp,
      (memLp_testPair_magGrad hAm φ ψ hAb).coeFn_toLp⟩⟩

theorem value_ofTestPair_ae {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) {M : ℝ} (φ ψ : 𝓓(Ω, ℝ))
    (hAb : ∀ x ∈ tsupport (φ : E → ℝ) ∪ tsupport (ψ : E → ℝ), ‖A x‖ ≤ M) :
    (value (ofTestPair (μ := μ) (Ω := Ω) (A := A) (p := p) hAm φ ψ hAb) : E → ℂ)
      =ᵐ[μ.restrict Ω] fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ) := by
  change ((memLp_testPair_val p φ ψ).toLp _ : E → ℂ) =ᵐ[μ.restrict Ω] _
  exact (memLp_testPair_val p φ ψ).coeFn_toLp

theorem magGrad_ofTestPair_ae {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) {M : ℝ} (φ ψ : 𝓓(Ω, ℝ))
    (hAb : ∀ x ∈ tsupport (φ : E → ℝ) ∪ tsupport (ψ : E → ℝ), ‖A x‖ ≤ M) :
    (magGrad (ofTestPair (μ := μ) (Ω := Ω) (A := A) (p := p) hAm φ ψ hAb) : E → ComplexVec E)
      =ᵐ[μ.restrict Ω]
      fun x ↦ magneticClassicalGrad A (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x := by
  change ((memLp_testPair_magGrad hAm φ ψ hAb).toLp _ : E → ComplexVec E) =ᵐ[μ.restrict Ω] _
  exact (memLp_testPair_magGrad hAm φ ψ hAb).coeFn_toLp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_bound_compact {Ω : Opens E} {A : E → E}
    (hA : ContinuousOn A Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖A x‖ ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (hA.norm.mono hKΩ)
    exact ⟨‖A x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩

/-- Specialization of `ofTestPair` when `A` is `ContinuousOn A Ω`. -/
def ofTestPairOfContinuousOn {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : ContinuousOn A Ω) (φ ψ : 𝓓(Ω, ℝ)) : MagneticW1p0 μ Ω A p :=
  let K := tsupport (φ : E → ℝ) ∪ tsupport (ψ : E → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact
  have hKΩ : K ⊆ (Ω : Set E) := union_subset φ.tsupport_subset ψ.tsupport_subset
  let hbd := (continuousOn_bound_compact hA hK hKΩ).choose_spec
  ofTestPair (hA.aestronglyMeasurable Ω.isOpen.measurableSet) φ ψ hbd.2

theorem value_ofTestPairOfContinuousOn_ae {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : ContinuousOn A Ω) (φ ψ : 𝓓(Ω, ℝ)) :
    (value (ofTestPairOfContinuousOn (μ := μ) (Ω := Ω) (A := A) (p := p) hA φ ψ) : E → ℂ)
      =ᵐ[μ.restrict Ω] fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ) := by
  dsimp only [ofTestPairOfContinuousOn]
  exact value_ofTestPair_ae _ φ ψ _

theorem magGrad_ofTestPairOfContinuousOn_ae {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : ContinuousOn A Ω) (φ ψ : 𝓓(Ω, ℝ)) :
    (magGrad (ofTestPairOfContinuousOn (μ := μ) (Ω := Ω) (A := A) (p := p) hA φ ψ) :
        E → ComplexVec E)
      =ᵐ[μ.restrict Ω]
      fun x ↦ magneticClassicalGrad A (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x := by
  dsimp only [ofTestPairOfContinuousOn]
  exact magGrad_ofTestPair_ae _ φ ψ _

private lemma memLp_contDiff_magGrad {Ω : Opens E} {A : E → E} {p : ℝ≥0∞}
    (hA : ContinuousOn A Ω) {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hts : tsupport f ⊆ (Ω : Set E)) :
    MemLp (magneticClassicalGrad A f) p (μ.restrict Ω) :=
  memLp_classicalMagGrad_of_compact_bound (hA.aestronglyMeasurable Ω.isOpen.measurableSet)
    hfs.isCompact hf (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
    (continuousOn_bound_compact hA hfs.isCompact hts).choose_spec.2

/-- A compactly supported `C¹` complex function `f` with `tsupport f ⊆ Ω` belongs to
`MagneticW1p0 μ Ω A p` whenever `1 ≤ p < ∞` and `ContinuousOn A Ω`. -/
def ofContDiffCompactSupport {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hA : ContinuousOn A Ω) {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hts : tsupport f ⊆ (Ω : Set E)) :
    MagneticW1p0 μ Ω A p :=
  ⟨MagneticJetLp.ofPair
    ((hf.continuous.memLp_of_hasCompactSupport hfs).toLp f)
    ((memLp_contDiff_magGrad hA hf hfs hts).toLp _), by
    have hK : IsCompact (tsupport f) := hfs.isCompact
    have hfs_supp : ∀ x ∉ tsupport f, f x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hf_lp : MemLp f p (μ.restrict Ω) := hf.continuous.memLp_of_hasCompactSupport hfs
    have hgf_lp : MemLp (magneticClassicalGrad A f) p (μ.restrict Ω) :=
      memLp_contDiff_magGrad hA hf hfs hts
    have hre_cd : ContDiff ℝ 1 (fun y ↦ (f y).re) := Complex.reCLM.contDiff.comp hf
    have him_cd : ContDiff ℝ 1 (fun y ↦ (f y).im) := Complex.imCLM.contDiff.comp hf
    have hre_cpt : HasCompactSupport (fun y ↦ (f y).re) := hfs.comp_left Complex.zero_re
    have him_cpt : HasCompactSupport (fun y ↦ (f y).im) := hfs.comp_left Complex.zero_im
    have hre_ts : tsupport (fun y ↦ (f y).re) ⊆ (Ω : Set E) :=
      (tsupport_comp_subset Complex.zero_re f).trans hts
    have him_ts : tsupport (fun y ↦ (f y).im) ⊆ (Ω : Set E) :=
      (tsupport_comp_subset Complex.zero_im f).trans hts
    have hre_lp : MemLp (fun y ↦ (f y).re) p (μ.restrict Ω) :=
      hre_cd.continuous.memLp_of_hasCompactSupport hre_cpt
    have him_lp : MemLp (fun y ↦ (f y).im) p (μ.restrict Ω) :=
      him_cd.continuous.memLp_of_hasCompactSupport him_cpt
    have hgre_lp : MemLp (∇ fun y ↦ (f y).re) p (μ.restrict Ω) :=
      (_root_.ContDiff.continuous_gradient hre_cd one_ne_zero).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hre_cpt.isCompact fun x hx ↦ by
          have hev : (fun y ↦ (f y).re) =ᶠ[𝓝 x] 0 :=
            Filter.Eventually.mono ((isOpen_compl_iff.mpr hre_cpt.isCompact.isClosed).mem_nhds hx)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport (f := fun z ↦ (f z).re) hy
          simp [_root_.gradient, hev.fderiv_eq])
    have hgim_lp : MemLp (∇ fun y ↦ (f y).im) p (μ.restrict Ω) :=
      (_root_.ContDiff.continuous_gradient him_cd one_ne_zero).memLp_of_hasCompactSupport
        (HasCompactSupport.intro him_cpt.isCompact fun x hx ↦ by
          have hev : (fun y ↦ (f y).im) =ᶠ[𝓝 x] 0 :=
            Filter.Eventually.mono ((isOpen_compl_iff.mpr him_cpt.isCompact.isClosed).mem_nhds hx)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport (f := fun z ↦ (f z).im) hy
          simp [_root_.gradient, hev.fderiv_eq])
    obtain ⟨u_re, hu_re_v, hu_re_g⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hre_cd.contDiffOn hre_lp hgre_lp
    obtain ⟨u_im, hu_im_v, hu_im_g⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn him_cd.contDiffOn him_lp hgim_lp
    have hu_re_mem : u_re ∈ (TauCeti.w1p0Submodule μ Ω p : Set (TauCeti.W1p μ Ω p)) :=
      TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp hre_cpt.isCompact hre_ts (by
        filter_upwards [hu_re_v] with x hx hxK
        rw [hx]
        exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ (f y).re) hxK)
    have hu_im_mem : u_im ∈ (TauCeti.w1p0Submodule μ Ω p : Set (TauCeti.W1p μ Ω p)) :=
      TauCeti.W1p.mem_w1p0Submodule_of_isCompact hp him_cpt.isCompact him_ts (by
        filter_upwards [hu_im_v] with x hx hxK
        rw [hx]
        exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ (f y).im) hxK)
    obtain ⟨χ, Mχ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts, hMχ0, hχM_all, hχgradM_all⟩ :=
      hK.exists_contDiff_cutoff_with_bounds Ω.isOpen hts
    have hχM : ∀ x ∈ (Ω : Set E), |χ x| ≤ Mχ := fun x _ ↦ hχM_all x
    have hχgradM : ∀ x ∈ (Ω : Set E), ‖∇ χ x‖ ≤ Mχ := fun x _ ↦ hχgradM_all x
    let Kχ : Set E := tsupport χ
    have hKχ : IsCompact Kχ := hχ_cpt.isCompact
    obtain ⟨MA, hMA0, hMA⟩ := continuousOn_bound_compact hA hKχ hχ_ts
    let cutL : TauCeti.W1p μ Ω p →L[ℝ] TauCeti.W1p μ Ω p :=
      TauCeti.W1p.contDiffSMulL χ hχ_cd hMχ0 hχM hχgradM
    have hcut_re : cutL u_re = u_re := TauCeti.W1p.ext_value (Lp.ext (by
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hχ_cd hMχ0 hχM hχgradM u_re,
        hu_re_v] with x h1 h2
      rw [TauCeti.W1p.contDiffSMulL_apply, h1]
      by_cases hx : x ∈ tsupport f
      · have hχx : χ x = 1 := interior_subset (hχ_one hx)
        rw [hχx, one_smul]
      · have hfx : (f x).re = 0 := by simp [hfs_supp x hx]
        rw [h2, hfx, smul_zero]))
    have hcut_im : cutL u_im = u_im := TauCeti.W1p.ext_value (Lp.ext (by
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hχ_cd hMχ0 hχM hχgradM u_im,
        hu_im_v] with x h1 h2
      rw [TauCeti.W1p.contDiffSMulL_apply, h1]
      by_cases hx : x ∈ tsupport f
      · have hχx : χ x = 1 := interior_subset (hχ_one hx)
        rw [hχx, one_smul]
      · have hfx : (f x).im = 0 := by simp [hfs_supp x hx]
        rw [h2, hfx, smul_zero]))
    rw [TauCeti.coe_w1p0Submodule, Metric.mem_closure_iff] at hu_re_mem hu_im_mem
    have hre_seq : ∃ φ : ℕ → 𝓓(Ω, ℝ),
        Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ μ Ω p (φ n)) atTop (𝓝 u_re) := by
      have h (n : ℕ) : ∃ φ : 𝓓(Ω, ℝ),
          dist u_re (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ) < 1 / ((n : ℝ) + 1) := by
        obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := hu_re_mem (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨φ, hφ⟩
      choose φ hφ using h
      refine ⟨φ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ by
        have hdn := hφ n
        rw [dist_comm] at hdn
        exact hdn.trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
    have him_seq : ∃ ψ : ℕ → 𝓓(Ω, ℝ),
        Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ μ Ω p (ψ n)) atTop (𝓝 u_im) := by
      have h (n : ℕ) : ∃ ψ : 𝓓(Ω, ℝ),
          dist u_im (TauCeti.W1p.ofTestFunctionₗ μ Ω p ψ) < 1 / ((n : ℝ) + 1) := by
        obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := hu_im_mem (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨ψ, hψ⟩
      choose ψ hψ using h
      refine ⟨ψ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ by
        have hdn := hψ n
        rw [dist_comm] at hdn
        exact hdn.trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
    obtain ⟨φ, hφ_lim⟩ := hre_seq
    obtain ⟨ψ, hψ_lim⟩ := him_seq
    let Φ : ℕ → 𝓓(Ω, ℝ) := fun n ↦
      ⟨χ * (φ n : E → ℝ), hχ_cd.mul (φ n).contDiff, (φ n).hasCompactSupport.mul_left,
        tsupport_mul_subset_left.trans hχ_ts⟩
    let Ψ : ℕ → 𝓓(Ω, ℝ) := fun n ↦
      ⟨χ * (ψ n : E → ℝ), hχ_cd.mul (ψ n).contDiff, (ψ n).hasCompactSupport.mul_left,
        tsupport_mul_subset_left.trans hχ_ts⟩
    have hΦ_lim : Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) atTop (𝓝 u_re) := by
      have hcut : ∀ n, cutL (TauCeti.W1p.ofTestFunctionₗ μ Ω p (φ n)) =
          TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n) := fun n ↦
        (TauCeti.W1p.contDiffSMulL_apply hχ_cd hMχ0 hχM hχgradM _).trans
          (TauCeti.W1p.contDiffSMul_ofTestFunctionₗ hχ_cd hMχ0 hχM hχgradM (φ n) (Φ n) rfl)
      simpa only [Function.comp_def, hcut, hcut_re] using
        (cutL.continuous.tendsto u_re).comp hφ_lim
    have hΨ_lim : Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) atTop (𝓝 u_im) := by
      have hcut : ∀ n, cutL (TauCeti.W1p.ofTestFunctionₗ μ Ω p (ψ n)) =
          TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n) := fun n ↦
        (TauCeti.W1p.contDiffSMulL_apply hχ_cd hMχ0 hχM hχgradM _).trans
          (TauCeti.W1p.contDiffSMul_ofTestFunctionₗ hχ_cd hMχ0 hχM hχgradM (ψ n) (Ψ n) rfl)
      simpa only [Function.comp_def, hcut, hcut_im] using
        (cutL.continuous.tendsto u_im).comp hψ_lim
    have hΦ_supp (n : ℕ) (x : E) (hx : x ∉ Kχ) : (Φ n : E → ℝ) x = 0 := by
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [Φ, h0]
    have hΨ_supp (n : ℕ) (x : E) (hx : x ∉ Kχ) : (Ψ n : E → ℝ) x = 0 := by
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [Ψ, h0]
    have hre_v_lim : Tendsto (fun n ↦
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n))) atTop
        (𝓝 (TauCeti.W1p.value u_re)) :=
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hΦ_lim).1
    have hre_g_lim : Tendsto (fun n ↦
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n))) atTop
        (𝓝 (TauCeti.W1p.gradient u_re)) :=
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hΦ_lim).2
    have him_v_lim : Tendsto (fun n ↦
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n))) atTop
        (𝓝 (TauCeti.W1p.value u_im)) :=
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hΨ_lim).1
    have him_g_lim : Tendsto (fun n ↦
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n))) atTop
        (𝓝 (TauCeti.W1p.gradient u_im)) :=
      (TauCeti.W1p.tendsto_iff_value_gradient.1 hΨ_lim).2
    let Jn : ℕ → MagneticJetLp μ Ω p := fun n ↦
      ((ofTestPairOfContinuousOn (μ := μ) (Ω := Ω) (A := A) (p := p) hA (Φ n) (Ψ n) :
        MagneticW1p0 μ Ω A p) : MagneticJetLp μ Ω p)
    have hJn_mem : ∀ n, Jn n ∈ magneticW1p0Submodule μ Ω A p := fun n ↦
      (ofTestPairOfContinuousOn (μ := μ) (Ω := Ω) (A := A) (p := p) hA (Φ n) (Ψ n)).2
    have hJ_val : Tendsto (fun n ↦ (Jn n).value) atTop (𝓝 (hf_lp.toLp f)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim_val : Tendsto (fun n ↦
          ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
              TauCeti.W1p.value u_re‖ +
            ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
              TauCeti.W1p.value u_im‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hre_v_lim).add
          (tendsto_iff_norm_sub_tendsto_zero.1 him_v_lim)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_val
      have hae : ∀ᵐ x ∂μ.restrict Ω, ‖((Jn n).value - hf_lp.toLp f) x‖ ≤
          1 * ‖(TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
              TauCeti.W1p.value u_re) x‖ +
            1 * ‖(TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
              TauCeti.W1p.value u_im) x‖ := by
        have hJv' : ((Jn n).value : E → ℂ) =ᵐ[μ.restrict Ω]
            fun x ↦ (Φ n x : ℂ) + Complex.I * (Ψ n x : ℂ) :=
          value_ofTestPairOfContinuousOn_ae (μ := μ) (Ω := Ω) (A := A) (p := p) hA (Φ n) (Ψ n)
        filter_upwards [Lp.coeFn_sub (Jn n).value (hf_lp.toLp f), hJv', hf_lp.coeFn_toLp,
          Lp.coeFn_sub (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)))
            (TauCeti.W1p.value u_re),
          Lp.coeFn_sub (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)))
            (TauCeti.W1p.value u_im),
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) (Φ n),
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) (Ψ n),
          hu_re_v, hu_im_v] with x hsub hJv hfl hsub1 hsub2 hΦx hΨx hru hiu
        rw [hsub, Pi.sub_apply, hJv, hfl, hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hΦx, hΨx,
          hru, hiu, one_mul, one_mul]
        have hdiff : ((Φ n x : ℂ) + Complex.I * (Ψ n x : ℂ)) - f x =
            (((Φ n x - (f x).re : ℝ) : ℂ) + Complex.I * (((Ψ n x - (f x).im : ℝ) : ℂ))) := by
          conv_lhs => rw [← Complex.re_add_im (f x)]
          push_cast; ring
        rw [hdiff]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real]
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      simpa using MeasureTheory.Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hae
    have hJ_grad : Tendsto (fun n ↦ (Jn n).magGrad) atTop (𝓝 (hgf_lp.toLp _)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound (n : ℕ) : ‖(Jn n).magGrad - hgf_lp.toLp _‖ ≤
          ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
              TauCeti.W1p.gradient u_re‖ +
            ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
              TauCeti.W1p.gradient u_im‖ +
            MA * ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
              TauCeti.W1p.value u_re‖ +
            MA * ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
              TauCeti.W1p.value u_im‖ := by
        have hpart1 : ∀ᵐ x ∂μ.restrict Ω,
            ‖((Jn n).magGrad - hgf_lp.toLp _) x‖ ≤
              (1 * ‖(TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
                  TauCeti.W1p.gradient u_re) x‖ +
                1 * ‖(TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
                  TauCeti.W1p.gradient u_im) x‖) +
              (MA * ‖(TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
                  TauCeti.W1p.value u_re) x‖ +
                MA * ‖(TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
                  TauCeti.W1p.value u_im) x‖) := by
          have hJg' : ((Jn n).magGrad : E → ComplexVec E) =ᵐ[μ.restrict Ω]
              fun x ↦ magneticClassicalGrad A (fun y ↦ (Φ n y : ℂ) + Complex.I * (Ψ n y : ℂ)) x :=
            magGrad_ofTestPairOfContinuousOn_ae (μ := μ) (Ω := Ω) (A := A) (p := p) hA (Φ n) (Ψ n)
          filter_upwards [Lp.coeFn_sub (Jn n).magGrad (hgf_lp.toLp _), hJg', hgf_lp.coeFn_toLp,
            Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)))
              (TauCeti.W1p.gradient u_re),
            Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)))
              (TauCeti.W1p.gradient u_im),
            TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω) p (Φ n),
            TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω) p (Ψ n),
            hu_re_g, hu_im_g,
            Lp.coeFn_sub (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)))
              (TauCeti.W1p.value u_re),
            Lp.coeFn_sub (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)))
              (TauCeti.W1p.value u_im),
            TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) (Φ n),
            TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) (Ψ n),
            hu_re_v, hu_im_v] with x hsub hJg hgfl hsg1 hsg2 hgΦ hgΨ hgru hgiu
              hsv1 hsv2 hΦx hΨx hru hiu
          rw [hsub, Pi.sub_apply, hJg, hgfl, hsg1, hsg2, Pi.sub_apply, Pi.sub_apply,
            TauCeti.W1p.gradient_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ,
            hgΦ, hgΨ, hgru, hgiu, hsv1, hsv2, Pi.sub_apply, Pi.sub_apply, hΦx, hΨx, hru, hiu]
          have hfn_re : (fun y ↦ (((Φ n y : ℝ) : ℂ) + Complex.I * ((Ψ n y : ℝ) : ℂ)).re) =
              (Φ n : E → ℝ) := funext fun y ↦ by simp
          have hfn_im : (fun y ↦ (((Φ n y : ℝ) : ℂ) + Complex.I * ((Ψ n y : ℝ) : ℂ)).im) =
              (Ψ n : E → ℝ) := funext fun y ↦ by simp
          have hf_im_eq : ((Φ n x : ℂ) + Complex.I * (Ψ n x : ℂ)).im = Ψ n x := by simp
          have hf_re_eq : ((Φ n x : ℂ) + Complex.I * (Ψ n x : ℂ)).re = Φ n x := by simp
          have hdiff_vec :
              magneticClassicalGrad A (fun y ↦ (Φ n y : ℂ) + Complex.I * (Ψ n y : ℂ)) x -
                magneticClassicalGrad A f x =
              ComplexVec.ofPair
                ((∇ (Φ n : E → ℝ) x - ∇ (fun y ↦ (f y).re) x) -
                  (Ψ n x - (f x).im) • A x)
                ((∇ (Ψ n : E → ℝ) x - ∇ (fun y ↦ (f y).im) x) +
                  (Φ n x - (f x).re) • A x) := by
            apply ComplexVec.ext_re_im
            · simp only [ComplexVec.re_sub, re_magneticClassicalGrad, ComplexVec.re_ofPair,
                hfn_re, hf_im_eq]
              module
            · simp only [ComplexVec.im_sub, im_magneticClassicalGrad, ComplexVec.im_ofPair,
                hfn_im, hf_re_eq]
              module
          rw [hdiff_vec]
          have hnorm_ofPair (a b : E) : ‖ComplexVec.ofPair a b‖ ≤ ‖a‖ + ‖b‖ := by
            refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
            rw [ComplexVec.norm_sq_eq, ComplexVec.re_ofPair, ComplexVec.im_ofPair]
            nlinarith [norm_nonneg a, norm_nonneg b]
          refine (hnorm_ofPair _ _).trans ?_
          have htri := add_le_add
            (norm_sub_le (∇ (Φ n : E → ℝ) x - ∇ (fun y ↦ (f y).re) x)
              ((Ψ n x - (f x).im) • A x))
            (norm_add_le (∇ (Ψ n : E → ℝ) x - ∇ (fun y ↦ (f y).im) x)
              ((Φ n x - (f x).re) • A x))
          simp only [norm_smul, Real.norm_eq_abs] at htri
          have hK_sub : tsupport f ⊆ Kχ := fun z hz ↦ by
            by_contra hnot
            have hχ0 : χ z = 0 := (notMem_tsupport_iff_eventuallyEq.1 hnot).eq_of_nhds
            have h' : χ z = 1 := interior_subset (hχ_one hz)
            linarith
          have hA_term1 : |Ψ n x - (f x).im| * ‖A x‖ ≤ MA * |(Ψ n x - (f x).im)| := by
            by_cases hx : x ∈ Kχ
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMA x hx) (abs_nonneg _)
            · have hfx0 : (f x).im = 0 := by simp [hfs_supp x fun h ↦ hx (hK_sub h)]
              rw [hΨ_supp n x hx, hfx0, sub_zero, abs_zero, zero_mul, mul_zero]
          have hA_term2 : |Φ n x - (f x).re| * ‖A x‖ ≤ MA * |(Φ n x - (f x).re)| := by
            by_cases hx : x ∈ Kχ
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMA x hx) (abs_nonneg _)
            · have hfx0 : (f x).re = 0 := by simp [hfs_supp x fun h ↦ hx (hK_sub h)]
              rw [hΦ_supp n x hx, hfx0, sub_zero, abs_zero, zero_mul, mul_zero]
          simp only [one_mul, Real.norm_eq_abs]
          linarith
        let G₁ := (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
            TauCeti.W1p.gradient u_re)
        let G₂ := (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
            TauCeti.W1p.gradient u_im)
        let V₁ := (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
            TauCeti.W1p.value u_re)
        let V₂ := (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
            TauCeti.W1p.value u_im)
        have hM1 : MemLp (fun x ↦ ‖G₁ x‖ + ‖G₂ x‖) p (μ.restrict Ω) :=
          (Lp.memLp G₁).norm.add (Lp.memLp G₂).norm
        have hM2 : MemLp (fun x ↦ MA * ‖V₁ x‖ + MA * ‖V₂ x‖) p (μ.restrict Ω) :=
          ((Lp.memLp V₁).norm.const_mul MA).add ((Lp.memLp V₂).norm.const_mul MA)
        let Lsum : Lp ℝ p (μ.restrict Ω) := (hM1.add hM2).toLp _
        have hL_le : ‖(Jn n).magGrad - hgf_lp.toLp _‖ ≤ ‖Lsum‖ :=
          Lp.norm_le_norm_of_ae_le (by
            filter_upwards [hpart1, (hM1.add hM2).coeFn_toLp] with x h1 h2
            rw [h2, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
            simpa only [one_mul] using h1)
        have hL_bound : ‖Lsum‖ ≤ ‖G₁‖ + ‖G₂‖ + MA * ‖V₁‖ + MA * ‖V₂‖ := by
          have h12 : ‖Lsum‖ ≤ ‖hM1.toLp _‖ + ‖hM2.toLp _‖ := by
            simpa only [one_mul] using
              MeasureTheory.Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one (by
                filter_upwards [(hM1.add hM2).coeFn_toLp, hM1.coeFn_toLp, hM2.coeFn_toLp]
                  with x hx h1 h2
                rw [hx, h1, h2, Pi.add_apply, one_mul, one_mul,
                  Real.norm_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
                    (add_nonneg (mul_nonneg hMA0 (norm_nonneg _))
                      (mul_nonneg hMA0 (norm_nonneg _)))),
                  Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
                  Real.norm_of_nonneg (add_nonneg (mul_nonneg hMA0 (norm_nonneg _))
                    (mul_nonneg hMA0 (norm_nonneg _)))])
          have h1 : ‖hM1.toLp _‖ ≤ ‖G₁‖ + ‖G₂‖ := by
            simpa only [one_mul] using
              MeasureTheory.Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one (by
                filter_upwards [hM1.coeFn_toLp] with x hx
                rw [hx, one_mul, one_mul,
                  Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
          have h2 : ‖hM2.toLp _‖ ≤ MA * ‖V₁‖ + MA * ‖V₂‖ := by
            refine MeasureTheory.Lp.norm_le_add_of_ae_norm_le hMA0 hMA0 ?_
            filter_upwards [hM2.coeFn_toLp] with x hx
            rw [hx, Real.norm_of_nonneg (add_nonneg (mul_nonneg hMA0 (norm_nonneg _))
              (mul_nonneg hMA0 (norm_nonneg _)))]
          linarith
        linarith
      have hlim_rhs : Tendsto (fun n ↦
          ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
              TauCeti.W1p.gradient u_re‖ +
            ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
              TauCeti.W1p.gradient u_im‖ +
            MA * ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Φ n)) -
              TauCeti.W1p.value u_re‖ +
            MA * ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω p (Ψ n)) -
              TauCeti.W1p.value u_im‖) atTop (𝓝 0) := by
        have hz1 := tendsto_iff_norm_sub_tendsto_zero.1 hre_g_lim
        have hz2 := tendsto_iff_norm_sub_tendsto_zero.1 him_g_lim
        have hz3 := tendsto_iff_norm_sub_tendsto_zero.1 hre_v_lim
        have hz4 := tendsto_iff_norm_sub_tendsto_zero.1 him_v_lim
        simpa using ((hz1.add hz2).add (tendsto_const_nhds.mul hz3)).add
          (tendsto_const_nhds.mul hz4)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_rhs
    have hJn_tend : Tendsto Jn atTop
        (𝓝 (MagneticJetLp.ofPair (hf_lp.toLp f) (hgf_lp.toLp _))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : ∀ n, ‖Jn n - MagneticJetLp.ofPair (hf_lp.toLp f) (hgf_lp.toLp _)‖ ≤
          ‖(Jn n).value - hf_lp.toLp f‖ + ‖(Jn n).magGrad - hgf_lp.toLp _‖ := fun n ↦ by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        have hn := MagneticJetLp.norm_sq_eq
          (Jn n - MagneticJetLp.ofPair (hf_lp.toLp f) (hgf_lp.toLp _))
        rw [MagneticJetLp.value_sub, MagneticJetLp.magGrad_sub,
          MagneticJetLp.value_ofPair, MagneticJetLp.magGrad_ofPair] at hn
        rw [hn]
        nlinarith [norm_nonneg ((Jn n).value - hf_lp.toLp f),
          norm_nonneg ((Jn n).magGrad - hgf_lp.toLp _)]
      have hsum_tend : Tendsto
          (fun n ↦ ‖(Jn n).value - hf_lp.toLp f‖ + ‖(Jn n).magGrad - hgf_lp.toLp _‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hJ_val).add
          (tendsto_iff_norm_sub_tendsto_zero.1 hJ_grad)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hsq hsum_tend
    exact (magneticW1p0Submodule μ Ω A p).isClosed.mem_of_tendsto hJn_tend
      (Eventually.of_forall hJn_mem)⟩

theorem value_ofContDiffCompactSupport_ae {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hA : ContinuousOn A Ω) {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hts : tsupport f ⊆ (Ω : Set E)) :
    (value (ofContDiffCompactSupport (μ := μ) (Ω := Ω) (A := A) (p := p) hp hA hf hfs hts) :
        E → ℂ)
      =ᵐ[μ.restrict Ω] f := by
  change ((hf.continuous.memLp_of_hasCompactSupport hfs).toLp f : E → ℂ) =ᵐ[μ.restrict Ω] f
  exact (hf.continuous.memLp_of_hasCompactSupport hfs).coeFn_toLp

theorem magGrad_ofContDiffCompactSupport_ae {Ω : Opens E} {A : E → E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hA : ContinuousOn A Ω) {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hts : tsupport f ⊆ (Ω : Set E)) :
    (magGrad (ofContDiffCompactSupport (μ := μ) (Ω := Ω) (A := A) (p := p) hp hA hf hfs hts) :
        E → ComplexVec E)
      =ᵐ[μ.restrict Ω] magneticClassicalGrad A f := by
  change ((memLp_contDiff_magGrad (μ := μ) (Ω := Ω) (p := p) hA hf hfs hts).toLp _ :
    E → ComplexVec E) =ᵐ[μ.restrict Ω] _
  exact (memLp_contDiff_magGrad (μ := μ) (Ω := Ω) (p := p) hA hf hfs hts).coeFn_toLp

end MagneticW1p0

end ConstructorsAndSymmetries

end MagneticSchrodinger

end

end
