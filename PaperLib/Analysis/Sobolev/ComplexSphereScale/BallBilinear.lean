/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereScale
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Bilinear Gradient Energy, Weak Laplacian IBP, and Poincaré on `ComplexBallW12`

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ bounded by $S^d = \partial B_d$,
this module develops:
1. Complex conjugations `PaperLib.SphereSobolev.complexBallW120Conj`,
   `PaperLib.SphereSobolev.complexBallW12Conj`, and `PaperLib.SphereSobolev.ballL2ComplexConj`,
   together with value/gradient projections `PaperLib.SphereSobolev.complexBallW12ValueL` and
   `PaperLib.SphereSobolev.complexBallGradL`.
2. The continuous `ℂ`-bilinear gradient energy form
   `PaperLib.SphereSobolev.complexBallBilinearGradL` and
   `PaperLib.SphereSobolev.complexBallBilinearGrad`.
3. The $L^2 \to H^{-1}$ pairing `PaperLib.SphereSobolev.ballL2ToHMinusOneL` and weak Laplacian
   integration by parts `PaperLib.SphereSobolev.complexBallBilinearGrad_firstOrderL_w120`.
4. The $W^{1,2}_0(B_d; \mathbb{C})$ Poincaré inequalities
   `PaperLib.SphereSobolev.norm_sq_complexBallW120_le_poincare` and
   `PaperLib.SphereSobolev.norm_complexBallW120InclL_le_sqrt_five_mul_grad`.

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

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace PaperLib.SphereSobolev

attribute [local instance] W1p0.instInnerProductSpace

/-! ### Conjugations, Bilinear Energy Form, Weak Laplacian IBP, and Poincaré -/

section BilinearAndIBP

private lemma complexificationConj_norm_sq {X : Type*} [NormedAddCommGroup X]
    (z : WithLp 2 (Complexification X)) :
    ‖WithLp.toLp 2 (⟨z.ofLp.re, -z.ofLp.im⟩ : Complexification X)‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [WithLp.complexification_norm_sq_eq]

/-- Complex conjugation involution `(uRe, uIm) ↦ (uRe, -uIm)` on `ComplexBallW120 d`. -/
def complexBallW120Conj {d : ℕ} : ComplexBallW120 d ≃ₗᵢ⋆[ℂ] ComplexBallW120 d where
  toFun z := ComplexBallW120.ofPair z.re (-z.im)
  invFun z := ComplexBallW120.ofPair z.re (-z.im)
  map_add' z w := ComplexBallW120.ext_re_im rfl (neg_add _ _)
  map_smul' c z := by
    apply ComplexBallW120.ext_re_im
    · simp only [ComplexBallW120.re_ofPair, ComplexBallW120.im_ofPair, ComplexBallW120.re_smul,
        Complex.conj_re, Complex.conj_im]
      module
    · simp only [ComplexBallW120.re_ofPair, ComplexBallW120.im_ofPair, ComplexBallW120.im_smul,
        Complex.conj_re, Complex.conj_im]
      module
  left_inv z := ComplexBallW120.ext_re_im rfl (neg_neg _)
  right_inv z := ComplexBallW120.ext_re_im rfl (neg_neg _)
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    (ComplexBallW120.norm_sq_eq (ComplexBallW120.ofPair z.re (-z.im))).trans <|
      (congrArg₂ (fun a b : ℝ ↦ a ^ 2 + b ^ 2)
        (congrArg norm (ComplexBallW120.re_ofPair z.re (-z.im)))
        ((congrArg norm (ComplexBallW120.im_ofPair z.re (-z.im))).trans (norm_neg z.im))).trans
        (ComplexBallW120.norm_sq_eq z).symm

@[simp] theorem complexBallW120Conj_apply_re {d : ℕ} (v : ComplexBallW120 d) :
    (complexBallW120Conj v).re = v.re := by rw [complexBallW120Conj]; rfl

@[simp] theorem complexBallW120Conj_apply_im {d : ℕ} (v : ComplexBallW120 d) :
    (complexBallW120Conj v).im = -v.im := by rw [complexBallW120Conj]; rfl

@[simp] theorem complexBallW120Conj_conj {d : ℕ} (v : ComplexBallW120 d) :
    complexBallW120Conj (complexBallW120Conj v) = v :=
  ComplexBallW120.ext_re_im
    (by rw [complexBallW120Conj_apply_re, complexBallW120Conj_apply_re])
    (by rw [complexBallW120Conj_apply_im, complexBallW120Conj_apply_im, neg_neg])

@[simp] theorem complexBallW120Conj_symm {d : ℕ} :
    (complexBallW120Conj (d := d)).symm = complexBallW120Conj := by
  ext1 v
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (complexBallW120Conj_conj v).symm

/-- Complex conjugation involution `(uRe, uIm) ↦ (uRe, -uIm)` on `ComplexBallW12 d`. -/
def complexBallW12Conj {d : ℕ} : ComplexBallW12 d ≃ₗᵢ⋆[ℂ] ComplexBallW12 d where
  toFun z := ComplexBallW12.ofPair z.re (-z.im)
  invFun z := ComplexBallW12.ofPair z.re (-z.im)
  map_add' z w := ComplexBallW12.ext_re_im rfl (neg_add _ _)
  map_smul' c z := by
    apply ComplexBallW12.ext_re_im
    · simp only [ComplexBallW12.re_ofPair, ComplexBallW12.im_ofPair, ComplexBallW12.re_smul,
        Complex.conj_re, Complex.conj_im]
      module
    · simp only [ComplexBallW12.re_ofPair, ComplexBallW12.im_ofPair, ComplexBallW12.im_smul,
        Complex.conj_re, Complex.conj_im]
      module
  left_inv z := ComplexBallW12.ext_re_im rfl (neg_neg _)
  right_inv z := ComplexBallW12.ext_re_im rfl (neg_neg _)
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    (ComplexBallW12.norm_sq_eq (ComplexBallW12.ofPair z.re (-z.im))).trans <|
      (congrArg₂ (fun a b : ℝ ↦ a ^ 2 + b ^ 2)
        (congrArg norm (ComplexBallW12.re_ofPair z.re (-z.im)))
        ((congrArg norm (ComplexBallW12.im_ofPair z.re (-z.im))).trans (norm_neg z.im))).trans
        (ComplexBallW12.norm_sq_eq z).symm

@[simp] theorem complexBallW12Conj_apply_re {d : ℕ} (u : ComplexBallW12 d) :
    (complexBallW12Conj u).re = u.re := by rw [complexBallW12Conj]; rfl

@[simp] theorem complexBallW12Conj_apply_im {d : ℕ} (u : ComplexBallW12 d) :
    (complexBallW12Conj u).im = -u.im := by rw [complexBallW12Conj]; rfl

@[simp] theorem complexBallW12Conj_conj {d : ℕ} (u : ComplexBallW12 d) :
    complexBallW12Conj (complexBallW12Conj u) = u :=
  ComplexBallW12.ext_re_im
    (by rw [complexBallW12Conj_apply_re, complexBallW12Conj_apply_re])
    (by rw [complexBallW12Conj_apply_im, complexBallW12Conj_apply_im, neg_neg])

@[simp] theorem complexBallW12Conj_symm {d : ℕ} :
    (complexBallW12Conj (d := d)).symm = complexBallW12Conj := by
  ext1 u
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (complexBallW12Conj_conj u).symm

/-- Complex conjugation involution `(fRe, fIm) ↦ (fRe, -fIm)` on `BallL2Complex d`. -/
def ballL2ComplexConj {d : ℕ} : BallL2Complex d ≃ₗᵢ⋆[ℂ] BallL2Complex d where
  toFun z := WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  invFun z := WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  map_add' z w := WithLp.ofLp_injective 2 (Complexification.ext rfl (neg_add _ _))
  map_smul' c z := by
    apply WithLp.ofLp_injective 2
    apply Complexification.ext
    · simp only [WithLp.ofLp_smul, Complexification.smul_re, Complex.conj_re, Complex.conj_im]
      module
    · simp only [WithLp.ofLp_smul, Complexification.smul_im, Complex.conj_re, Complex.conj_im]
      module
  left_inv z := WithLp.ofLp_injective 2 (Complexification.ext rfl (neg_neg _))
  right_inv z := WithLp.ofLp_injective 2 (Complexification.ext rfl (neg_neg _))
  norm_map' z := complexificationConj_norm_sq z

@[simp] theorem ballL2ComplexConj_apply_re {d : ℕ} (f : BallL2Complex d) :
    (ballL2ComplexConj f).ofLp.re = f.ofLp.re := by rw [ballL2ComplexConj]; rfl

@[simp] theorem ballL2ComplexConj_apply_im {d : ℕ} (f : BallL2Complex d) :
    (ballL2ComplexConj f).ofLp.im = -f.ofLp.im := by rw [ballL2ComplexConj]; rfl

@[simp] theorem ballL2ComplexConj_conj {d : ℕ} (f : BallL2Complex d) :
    ballL2ComplexConj (ballL2ComplexConj f) = f :=
  WithLp.ofLp_injective 2 (Complexification.ext
    (by rw [ballL2ComplexConj_apply_re, ballL2ComplexConj_apply_re])
    (by rw [ballL2ComplexConj_apply_im, ballL2ComplexConj_apply_im, neg_neg]))

@[simp] theorem ballL2ComplexConj_symm {d : ℕ} :
    (ballL2ComplexConj (d := d)).symm = ballL2ComplexConj := by
  ext1 f
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (ballL2ComplexConj_conj f).symm

@[simp] theorem complexBallW12Conj_incl (d : ℕ) (v : ComplexBallW120 d) :
    complexBallW12Conj (complexBallW120InclL d v) =
      complexBallW120InclL d (complexBallW120Conj v) := by
  apply ComplexBallW12.ext_re_im
  · rw [complexBallW12Conj_apply_re, complexBallW120InclL_re, complexBallW120InclL_re,
      complexBallW120Conj_apply_re]
  · rw [complexBallW12Conj_apply_im, complexBallW120InclL_im, complexBallW120InclL_im,
      complexBallW120Conj_apply_im]; rfl

/-- Continuous `ℂ`-linear $L^2$ value projection `ComplexBallW12 d →L[ℂ] BallL2Complex d`. -/
def complexBallW12ValueL (d : ℕ) : ComplexBallW12 d →L[ℂ] BallL2Complex d :=
  (complexifyCLM W1p.valueL).comp (ComplexBallW12.toComplexL d)

theorem complexBallW12ValueL_def (d : ℕ) :
    complexBallW12ValueL d = (complexifyCLM W1p.valueL).comp (ComplexBallW12.toComplexL d) := by
  rw [complexBallW12ValueL]

@[simp]
theorem complexBallW12ValueL_apply_re {d : ℕ} (u : ComplexBallW12 d) :
    (complexBallW12ValueL d u).ofLp.re = W1p.value u.re := by
  rw [complexBallW12ValueL_def, ContinuousLinearMap.comp_apply, ComplexBallW12.toComplexL_apply,
    complexifyCLM_apply_re, W1p.valueL_apply]; rfl

@[simp]
theorem complexBallW12ValueL_apply_im {d : ℕ} (u : ComplexBallW12 d) :
    (complexBallW12ValueL d u).ofLp.im = W1p.value u.im := by
  rw [complexBallW12ValueL_def, ContinuousLinearMap.comp_apply, ComplexBallW12.toComplexL_apply,
    complexifyCLM_apply_im, W1p.valueL_apply]; rfl

theorem norm_complexBallW12ValueL_le (d : ℕ) (u : ComplexBallW12 d) :
    ‖complexBallW12ValueL d u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    ComplexBallW12.norm_sq_eq, complexBallW12ValueL_apply_re, complexBallW12ValueL_apply_im]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le u.re) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le u.im) 2)

/-- Complexified $L^2(B_d; \mathbb{R}^{d+1})$ vector field Hilbert space for weak gradients. -/
abbrev BallGradL2Complex (d : ℕ) : Type :=
  WithLp 2 (Complexification
    (Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict (unitBallOpens d))))

/-- Continuous `ℂ`-linear gradient projection `ComplexBallW12 d →L[ℂ] BallGradL2Complex d`. -/
def complexBallGradL (d : ℕ) : ComplexBallW12 d →L[ℂ] BallGradL2Complex d :=
  (complexifyCLM W1p.gradientL).comp (ComplexBallW12.toComplexL d)

theorem complexBallGradL_def (d : ℕ) :
    complexBallGradL d = (complexifyCLM W1p.gradientL).comp (ComplexBallW12.toComplexL d) := by
  rw [complexBallGradL]

@[simp]
theorem complexBallGradL_apply_re {d : ℕ} (u : ComplexBallW12 d) :
    (complexBallGradL d u).ofLp.re = W1p.gradient u.re := by
  rw [complexBallGradL_def, ContinuousLinearMap.comp_apply, ComplexBallW12.toComplexL_apply,
    complexifyCLM_apply_re, W1p.gradientL_apply]; rfl

@[simp]
theorem complexBallGradL_apply_im {d : ℕ} (u : ComplexBallW12 d) :
    (complexBallGradL d u).ofLp.im = W1p.gradient u.im := by
  rw [complexBallGradL_def, ContinuousLinearMap.comp_apply, ComplexBallW12.toComplexL_apply,
    complexifyCLM_apply_im, W1p.gradientL_apply]; rfl

theorem norm_complexBallGradL_le (d : ℕ) (u : ComplexBallW12 d) :
    ‖complexBallGradL d u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
    ComplexBallW12.norm_sq_eq, complexBallGradL_apply_re, complexBallGradL_apply_im]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u.re) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u.im) 2)

theorem norm_sq_complexBallW12_eq_value_add_grad (d : ℕ) (u : ComplexBallW12 d) :
    ‖u‖ ^ 2 = ‖complexBallW12ValueL d u‖ ^ 2 + ‖complexBallGradL d u‖ ^ 2 := by
  rw [ComplexBallW12.norm_sq_eq, WithLp.complexification_norm_sq_eq,
    WithLp.complexification_norm_sq_eq, complexBallW12ValueL_apply_re,
    complexBallW12ValueL_apply_im, complexBallGradL_apply_re, complexBallGradL_apply_im,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im]
  ring

private lemma w1p_inner_eq_inner_value_add_inner_gradient {d : ℕ}
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    ⟪u, v⟫_ℝ = ⟪W1p.value u, W1p.value v⟫_ℝ + ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  change ⟪(u : Sobolev1JetLp volume (unitBallOpens d) 2),
    (v : Sobolev1JetLp volume (unitBallOpens d) 2)⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient u,
    W1p.coe_ae_eq_toLp_value_gradient v] with x hu hv
  rw [hu, hv, WithLp.prod_inner_apply]

theorem inner_complexBallW12_eq_value_add_grad {d : ℕ} (u v : ComplexBallW12 d) :
    ⟪u, v⟫_ℂ = ⟪complexBallW12ValueL d u, complexBallW12ValueL d v⟫_ℂ +
      ⟪complexBallGradL d u, complexBallGradL d v⟫_ℂ := by
  apply Complex.ext
  · simp only [ComplexBallW12.inner_re, Complex.add_re, WithLp.complexification_re_inner,
      complexBallW12ValueL_apply_re, complexBallW12ValueL_apply_im, complexBallGradL_apply_re,
      complexBallGradL_apply_im]
    rw [w1p_inner_eq_inner_value_add_inner_gradient,
      w1p_inner_eq_inner_value_add_inner_gradient]; ring
  · simp only [ComplexBallW12.inner_im, Complex.add_im, WithLp.complexification_im_inner,
      complexBallW12ValueL_apply_re, complexBallW12ValueL_apply_im, complexBallGradL_apply_re,
      complexBallGradL_apply_im]
    rw [w1p_inner_eq_inner_value_add_inner_gradient,
      w1p_inner_eq_inner_value_add_inner_gradient]; ring

private def complexBallGradInnerL {d : ℕ} (u : ComplexBallW12 d) :
    ComplexBallW12 d →L[ℂ] ℂ :=
  (innerSL ℂ (complexBallGradL d (complexBallW12Conj u))).comp (complexBallGradL d)

private lemma complexBallGradInnerL_apply {d : ℕ} (u v : ComplexBallW12 d) :
    complexBallGradInnerL u v =
      ⟪complexBallGradL d (complexBallW12Conj u), complexBallGradL d v⟫_ℂ := rfl

private lemma complexBallGradInnerL_bound {d : ℕ} (u : ComplexBallW12 d) :
    ‖complexBallGradInnerL u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
  rw [complexBallGradInnerL_apply]
  calc ‖⟪complexBallGradL d (complexBallW12Conj u), complexBallGradL d v⟫_ℂ‖
      ≤ ‖complexBallGradL d (complexBallW12Conj u)‖ * ‖complexBallGradL d v‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖complexBallW12Conj u‖ * ‖v‖ :=
        mul_le_mul (norm_complexBallGradL_le d _) (norm_complexBallGradL_le d _)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Continuous `ℂ`-bilinear gradient pairing `ComplexBallW12 d →L[ℂ] ComplexBallW12 d →L[ℂ] ℂ`,
mapping `(u, v) ↦ ∫_B ∇u · ∇v` without conjugating `u`. -/
def complexBallBilinearGradL (d : ℕ) :
    ComplexBallW12 d →L[ℂ] ComplexBallW12 d →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := complexBallGradInnerL
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [complexBallGradInnerL_apply, FunLike.coe_add, Pi.add_apply,
          map_add, inner_add_left]
      map_smul' := fun c u ↦ by
        ext v; simp only [complexBallGradInnerL_apply, RingHom.id_apply, FunLike.coe_smul,
          Pi.smul_apply, map_smulₛₗ, inner_smul_left, starRingEnd_apply, star_star, smul_eq_mul] }
    1
    complexBallGradInnerL_bound

theorem complexBallBilinearGradL_def (d : ℕ) (u v : ComplexBallW12 d) :
    complexBallBilinearGradL d u v =
      ⟪complexBallGradL d (complexBallW12Conj u), complexBallGradL d v⟫_ℂ := by
  rw [complexBallBilinearGradL, LinearMap.mkContinuous_apply]; rfl

/-- Complex bilinear gradient energy form `B(u, v) = ∫_{B_d} ∇u · ∇v` on `ComplexBallW12 d`. -/
def complexBallBilinearGrad {d : ℕ} (u v : ComplexBallW12 d) : ℂ :=
  complexBallBilinearGradL d u v

theorem complexBallBilinearGrad_def {d : ℕ} (u v : ComplexBallW12 d) :
    complexBallBilinearGrad u v =
      ⟪complexBallGradL d (complexBallW12Conj u), complexBallGradL d v⟫_ℂ := by
  rw [complexBallBilinearGrad, complexBallBilinearGradL_def]

theorem complexBallBilinearGrad_eq {d : ℕ} (u v : ComplexBallW12 d) :
    complexBallBilinearGrad u v =
      ((⟪W1p.gradient u.re, W1p.gradient v.re⟫_ℝ -
        ⟪W1p.gradient u.im, W1p.gradient v.im⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪W1p.gradient u.re, W1p.gradient v.im⟫_ℝ +
        ⟪W1p.gradient u.im, W1p.gradient v.re⟫_ℝ : ℝ) : ℂ) := by
  rw [complexBallBilinearGrad_def]
  apply Complex.ext
  · simp only [WithLp.complexification_re_inner, complexBallGradL_apply_re,
      complexBallGradL_apply_im, complexBallW12Conj_apply_re, complexBallW12Conj_apply_im,
      W1p.gradient_neg, inner_neg_left, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  · simp only [WithLp.complexification_im_inner, complexBallGradL_apply_re,
      complexBallGradL_apply_im, complexBallW12Conj_apply_re, complexBallW12Conj_apply_im,
      W1p.gradient_neg, inner_neg_left, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring

@[simp] theorem complexBallBilinearGrad_re {d : ℕ} (u v : ComplexBallW12 d) :
    (complexBallBilinearGrad u v).re =
      ⟪W1p.gradient u.re, W1p.gradient v.re⟫_ℝ -
        ⟪W1p.gradient u.im, W1p.gradient v.im⟫_ℝ := by
  rw [complexBallBilinearGrad_eq]; simp

@[simp] theorem complexBallBilinearGrad_im {d : ℕ} (u v : ComplexBallW12 d) :
    (complexBallBilinearGrad u v).im =
      ⟪W1p.gradient u.re, W1p.gradient v.im⟫_ℝ +
        ⟪W1p.gradient u.im, W1p.gradient v.re⟫_ℝ := by
  rw [complexBallBilinearGrad_eq]; simp

@[simp] theorem complexBallBilinearGrad_zero_left {d : ℕ} (v : ComplexBallW12 d) :
    complexBallBilinearGrad (0 : ComplexBallW12 d) v = 0 :=
  (complexBallBilinearGradL d).map_zero₂ v

@[simp] theorem complexBallBilinearGrad_zero_right {d : ℕ} (u : ComplexBallW12 d) :
    complexBallBilinearGrad u (0 : ComplexBallW12 d) = 0 :=
  (complexBallBilinearGradL d u).map_zero

@[simp] theorem complexBallBilinearGrad_add_left {d : ℕ} (u₁ u₂ v : ComplexBallW12 d) :
    complexBallBilinearGrad (u₁ + u₂) v =
      complexBallBilinearGrad u₁ v + complexBallBilinearGrad u₂ v := by
  simp only [complexBallBilinearGrad, map_add, FunLike.coe_add, Pi.add_apply]

@[simp] theorem complexBallBilinearGrad_add_right {d : ℕ} (u v₁ v₂ : ComplexBallW12 d) :
    complexBallBilinearGrad u (v₁ + v₂) =
      complexBallBilinearGrad u v₁ + complexBallBilinearGrad u v₂ := by
  simp only [complexBallBilinearGrad, map_add]

@[simp] theorem complexBallBilinearGrad_sub_left {d : ℕ} (u₁ u₂ v : ComplexBallW12 d) :
    complexBallBilinearGrad (u₁ - u₂) v =
      complexBallBilinearGrad u₁ v - complexBallBilinearGrad u₂ v := by
  simp only [complexBallBilinearGrad, map_sub, FunLike.coe_sub, Pi.sub_apply]

@[simp] theorem complexBallBilinearGrad_sub_right {d : ℕ} (u v₁ v₂ : ComplexBallW12 d) :
    complexBallBilinearGrad u (v₁ - v₂) =
      complexBallBilinearGrad u v₁ - complexBallBilinearGrad u v₂ := by
  simp only [complexBallBilinearGrad, map_sub]

@[simp] theorem complexBallBilinearGrad_smul_left {d : ℕ} (c : ℂ) (u v : ComplexBallW12 d) :
    complexBallBilinearGrad (c • u) v = c * complexBallBilinearGrad u v := by
  simp only [complexBallBilinearGrad, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

@[simp] theorem complexBallBilinearGrad_smul_right {d : ℕ} (c : ℂ) (u v : ComplexBallW12 d) :
    complexBallBilinearGrad u (c • v) = c * complexBallBilinearGrad u v := by
  simp only [complexBallBilinearGrad, map_smul, smul_eq_mul]

theorem complexBallBilinearGrad_comm {d : ℕ} (u v : ComplexBallW12 d) :
    complexBallBilinearGrad u v = complexBallBilinearGrad v u := by
  apply Complex.ext
  · rw [complexBallBilinearGrad_re, complexBallBilinearGrad_re,
      real_inner_comm (W1p.gradient u.re), real_inner_comm (W1p.gradient u.im)]
  · rw [complexBallBilinearGrad_im, complexBallBilinearGrad_im,
      real_inner_comm (W1p.gradient u.re), real_inner_comm (W1p.gradient u.im),
      add_comm]

@[simp] theorem complexBallBilinearGrad_conj_left {d : ℕ} (u v : ComplexBallW12 d) :
    complexBallBilinearGrad (complexBallW12Conj u) v =
      ⟪complexBallGradL d u, complexBallGradL d v⟫_ℂ := by
  rw [complexBallBilinearGrad_def, complexBallW12Conj_conj]

theorem complexBallBilinearGrad_conj_self {d : ℕ} (v : ComplexBallW12 d) :
    complexBallBilinearGrad (complexBallW12Conj v) v =
      ((‖W1p.gradient v.re‖ ^ 2 + ‖W1p.gradient v.im‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : complexBallBilinearGrad (complexBallW12Conj v) v =
      ((‖complexBallGradL d v‖ ^ 2 : ℝ) : ℂ) := by
    rw [complexBallBilinearGrad_conj_left, inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_pow]
  have hre : ‖complexBallGradL d v‖ ^ 2 =
      ‖W1p.gradient v.re‖ ^ 2 + ‖W1p.gradient v.im‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq (complexBallGradL d v),
      complexBallGradL_apply_re, complexBallGradL_apply_im]
  exact h1.trans (congrArg (fun r : ℝ ↦ (r : ℂ)) hre)

theorem norm_complexBallBilinearGrad_le {d : ℕ} (u v : ComplexBallW12 d) :
    ‖complexBallBilinearGrad u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [complexBallBilinearGrad_def]
  calc ‖⟪complexBallGradL d (complexBallW12Conj u), complexBallGradL d v⟫_ℂ‖
      ≤ ‖complexBallGradL d (complexBallW12Conj u)‖ * ‖complexBallGradL d v‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖complexBallW12Conj u‖ * ‖v‖ :=
        mul_le_mul (norm_complexBallGradL_le d _) (norm_complexBallGradL_le d _)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]

private def ballL2PairL (d : ℕ) (f : BallL2Complex d) : ComplexBallHMinusOne d :=
  ((innerSL ℂ (ballL2ComplexConj f)).comp (complexBallW12ValueL d)).comp
    (complexBallW120InclL d)

private lemma ballL2PairL_apply {d : ℕ} (f : BallL2Complex d) (v₀ : ComplexBallW120 d) :
    ballL2PairL d f v₀ =
      ⟪ballL2ComplexConj f, complexBallW12ValueL d (complexBallW120InclL d v₀)⟫_ℂ := rfl

private lemma ballL2PairL_bound {d : ℕ} (f : BallL2Complex d) :
    ‖ballL2PairL d f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v₀ ↦ ?_
  rw [ballL2PairL_apply]
  have hnorm_v : ‖complexBallW120InclL d v₀‖ = ‖v₀‖ := norm_complexBallW120InclL d v₀
  have hnorm_f : ‖ballL2ComplexConj f‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ f
  calc ‖⟪ballL2ComplexConj f, complexBallW12ValueL d (complexBallW120InclL d v₀)⟫_ℂ‖
      ≤ ‖ballL2ComplexConj f‖ * ‖complexBallW12ValueL d (complexBallW120InclL d v₀)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖ballL2ComplexConj f‖ * ‖complexBallW120InclL d v₀‖ :=
        mul_le_mul_of_nonneg_left (norm_complexBallW12ValueL_le d _) (norm_nonneg _)
    _ = ‖f‖ * ‖v₀‖ := by rw [hnorm_f, hnorm_v]

private lemma ballL2PairL_add {d : ℕ} (f₁ f₂ : BallL2Complex d) :
    ballL2PairL d (f₁ + f₂) = ballL2PairL d f₁ + ballL2PairL d f₂ := by
  ext v₀
  simp only [ballL2PairL_apply, FunLike.coe_add, Pi.add_apply, map_add, inner_add_left]

private lemma ballL2PairL_smul {d : ℕ} (c : ℂ) (f : BallL2Complex d) :
    ballL2PairL d (c • f) = c • ballL2PairL d f := by
  ext v₀
  simp only [ballL2PairL_apply, FunLike.coe_smul, Pi.smul_apply,
    map_smulₛₗ, inner_smul_left, starRingEnd_apply, star_star, smul_eq_mul]

/-- Canonical $L^2(B_d; \mathbb{C}) \to H^{-1}(B_d; \mathbb{C})$ embedding sending `f` to the
continuous `ℂ`-linear pairing `v₀ ↦ ∫_{B_d} f v₀ = ⟪ballL2ComplexConj f, value v₀⟫_ℂ`. -/
def ballL2ToHMinusOneL (d : ℕ) : BallL2Complex d →L[ℂ] ComplexBallHMinusOne d where
  toFun := ballL2PairL d
  map_add' := ballL2PairL_add
  map_smul' := ballL2PairL_smul
  cont := continuous_of_linear_of_bound ballL2PairL_add ballL2PairL_smul
    (ballL2PairL_bound (d := d))

theorem ballL2ToHMinusOneL_def (d : ℕ) (f : BallL2Complex d) (v₀ : ComplexBallW120 d) :
    ballL2ToHMinusOneL d f v₀ =
      ⟪ballL2ComplexConj f, complexBallW12ValueL d (complexBallW120InclL d v₀)⟫_ℂ := by
  rw [ballL2ToHMinusOneL]; rfl

@[simp]
theorem ballL2ToHMinusOneL_re (d : ℕ) (f : BallL2Complex d) (v₀ : ComplexBallW120 d) :
    (ballL2ToHMinusOneL d f v₀).re =
      ⟪f.ofLp.re, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ -
        ⟪f.ofLp.im, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
  let g : BallL2Complex d := complexBallW12ValueL d (complexBallW120InclL d v₀)
  have h0 : (ballL2ToHMinusOneL d f v₀).re =
      ⟪(ballL2ComplexConj f).ofLp.re, g.ofLp.re⟫_ℝ +
      ⟪(ballL2ComplexConj f).ofLp.im, g.ofLp.im⟫_ℝ :=
    (congrArg Complex.re (ballL2ToHMinusOneL_def d f v₀)).trans
      (WithLp.complexification_re_inner (ballL2ComplexConj f) g)
  have hr1 : (ballL2ComplexConj f).ofLp.re = f.ofLp.re := ballL2ComplexConj_apply_re f
  have hi1 : (ballL2ComplexConj f).ofLp.im = -f.ofLp.im := ballL2ComplexConj_apply_im f
  have hr2 : g.ofLp.re = W1p.value (v₀.re : W1p volume (unitBallOpens d) 2) :=
    (complexBallW12ValueL_apply_re (complexBallW120InclL d v₀)).trans
      (congrArg W1p.value (complexBallW120InclL_re v₀))
  have hi2 : g.ofLp.im = W1p.value (v₀.im : W1p volume (unitBallOpens d) 2) :=
    (complexBallW12ValueL_apply_im (complexBallW120InclL d v₀)).trans
      (congrArg W1p.value (complexBallW120InclL_im v₀))
  have hre : ⟪(ballL2ComplexConj f).ofLp.re, g.ofLp.re⟫_ℝ =
      ⟪f.ofLp.re, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
    rw [hr1, hr2]
  have him : ⟪(ballL2ComplexConj f).ofLp.im, g.ofLp.im⟫_ℝ =
      -⟪f.ofLp.im, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
    rw [hi1, hi2, inner_neg_left]
  linarith

@[simp]
theorem ballL2ToHMinusOneL_im (d : ℕ) (f : BallL2Complex d) (v₀ : ComplexBallW120 d) :
    (ballL2ToHMinusOneL d f v₀).im =
      ⟪f.ofLp.re, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ +
        ⟪f.ofLp.im, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
  let g : BallL2Complex d := complexBallW12ValueL d (complexBallW120InclL d v₀)
  have h0 : (ballL2ToHMinusOneL d f v₀).im =
      ⟪(ballL2ComplexConj f).ofLp.re, g.ofLp.im⟫_ℝ -
      ⟪(ballL2ComplexConj f).ofLp.im, g.ofLp.re⟫_ℝ :=
    (congrArg Complex.im (ballL2ToHMinusOneL_def d f v₀)).trans
      (WithLp.complexification_im_inner (ballL2ComplexConj f) g)
  have hr1 : (ballL2ComplexConj f).ofLp.re = f.ofLp.re := ballL2ComplexConj_apply_re f
  have hi1 : (ballL2ComplexConj f).ofLp.im = -f.ofLp.im := ballL2ComplexConj_apply_im f
  have hr2 : g.ofLp.re = W1p.value (v₀.re : W1p volume (unitBallOpens d) 2) :=
    (complexBallW12ValueL_apply_re (complexBallW120InclL d v₀)).trans
      (congrArg W1p.value (complexBallW120InclL_re v₀))
  have hi2 : g.ofLp.im = W1p.value (v₀.im : W1p volume (unitBallOpens d) 2) :=
    (complexBallW12ValueL_apply_im (complexBallW120InclL d v₀)).trans
      (congrArg W1p.value (complexBallW120InclL_im v₀))
  have h1 : ⟪(ballL2ComplexConj f).ofLp.re, g.ofLp.im⟫_ℝ =
      ⟪f.ofLp.re, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
    rw [hr1, hi2]
  have h2 : ⟪(ballL2ComplexConj f).ofLp.im, g.ofLp.re⟫_ℝ =
      -⟪f.ofLp.im, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
    rw [hi1, hr2, inner_neg_left]
  linarith

theorem norm_ballL2ToHMinusOneL_le (d : ℕ) (f : BallL2Complex d) :
    ‖ballL2ToHMinusOneL d f‖ ≤ ‖f‖ := by
  have heq : ballL2ToHMinusOneL d f = ballL2PairL d f := rfl
  rw [heq]
  simpa only [one_mul] using ballL2PairL_bound f

private lemma ballL2Inner_conj_eq_setIntegral (d : ℕ) (f g : BallL2Complex d) :
    ⟪ballL2ComplexConj f, g⟫_ℂ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (ballL2ComplexEquivLp d).symm f x * (ballL2ComplexEquivLp d).symm g x := by
  let eL2 := (ballL2ComplexEquivLp d).symm
  have hinner : ⟪ballL2ComplexConj f, g⟫_ℂ = ⟪eL2 (ballL2ComplexConj f), eL2 g⟫_ℂ :=
    (eL2.inner_map_map (ballL2ComplexConj f) g).symm
  have hL2 : ⟪eL2 (ballL2ComplexConj f), eL2 g⟫_ℂ =
      ∫ x in (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ⟪eL2 (ballL2ComplexConj f) x, eL2 g x⟫_ℂ :=
    L2.inner_def (eL2 (ballL2ComplexConj f)) (eL2 g)
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := (volume : Measure E).restrict (unitBallOpens d)
  have hcoe : ∀ z : BallL2Complex d,
      (eL2 z : E → ℂ) =ᵐ[μ] fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) :=
    fun z ↦ by
      change ((Complex.ofRealCLM.compLp z.ofLp.re +
          ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im : Lp ℂ 2 μ) :
            _ → ℂ) =ᵐ[μ] _
      filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
          (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp z.ofLp.im]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]; simp [Complex.real_smul, mul_comm Complex.I]
  have hconj : (eL2 (ballL2ComplexConj f) : E → ℂ) =ᵐ[μ]
      fun x ↦ star ((eL2 f : E → ℂ) x) := by
    filter_upwards [hcoe (ballL2ComplexConj f), hcoe f, Lp.coeFn_neg f.ofLp.im]
      with x h1 h2 hneg
    rw [h1, h2, ballL2ComplexConj_apply_re, ballL2ComplexConj_apply_im, hneg]
    apply Complex.ext <;> simp
  have hint :
      ∫ x in (unitBallOpens d : Set E),
          ⟪(eL2 (ballL2ComplexConj f) : E → ℂ) x, (eL2 g : E → ℂ) x⟫_ℂ =
        ∫ x in (unitBallOpens d : Set E), (eL2 f : E → ℂ) x * (eL2 g : E → ℂ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hconj] with x hx
    rw [RCLike.inner_apply', hx, starRingEnd_apply, star_star]
  exact hinner.trans (hL2.trans (hint.trans (congrArg
    (fun S : Set E ↦ ∫ x in S, (eL2 f : E → ℂ) x * (eL2 g : E → ℂ) x)
    (coe_unitBallOpens d))))

theorem ballL2ToHMinusOneL_apply_eq_setIntegral (d : ℕ) (f : BallL2Complex d)
    (v₀ : ComplexBallW120 d) :
    ballL2ToHMinusOneL d f v₀ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (ballL2ComplexEquivLp d).symm f x *
          (ballL2ComplexEquivLp d).symm
            (complexBallW12ValueL d (complexBallW120InclL d v₀)) x :=
  (ballL2ToHMinusOneL_def d f v₀).trans
    (ballL2Inner_conj_eq_setIntegral d f (complexBallW12ValueL d (complexBallW120InclL d v₀)))

private lemma real_inner_gradient_firstOrder_ofTestFunction (d : ℕ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 2)
    (φ : 𝓓(unitBallOpens d, ℝ)) :
    ⟪W1p.gradient (Wkp.firstOrder 1 w),
      W1p.gradient (W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ)⟫_ℝ =
      -⟪realBallWeakLaplacianL d w,
        W1p.value (W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ)⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let Ω := unitBallOpens d
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let e : Fin (d + 1) → E := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hb : ∀ j : Fin (d + 1), b j = e j := fun j ↦ by
    ext i; simp [b, e, EuclideanSpace.basisFun_apply]
  have h1 : ⟪W1p.gradient (Wkp.firstOrder 1 w),
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x in (Ω : Set E), ∑ j : Fin (d + 1),
        lineDeriv ℝ (φ : E → ℝ) x (e j) *
          ⟪e j, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ := by
    rw [L2.inner_def, W1p.gradient_ofTestFunctionₗ, Wkp.gradient_firstOrder_one w]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [hx, real_inner_comm, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb j, inner_gradient_left, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hint_j : ∀ j : Fin (d + 1), Integrable (fun x ↦
      lineDeriv ℝ (φ : E → ℝ) x (e j) *
        ⟪e j, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ) (volume.restrict Ω) := fun j ↦ by
    have hgrad : MemLp (fun x ↦ ⟪e j, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ) 2
        (volume.restrict Ω) :=
      (Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w))).const_inner (e j)
    have hld : MemLp (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (e j)) 2 (volume.restrict Ω) := by
      have hmem := memLp_testFunction (mu := volume) (Omega := Ω) 2
        (TestFunction.lineDerivCLM ℝ (e j) φ)
      rwa [show ((TestFunction.lineDerivCLM ℝ (e j) φ : 𝓓(Ω, ℝ)) : E → ℝ) =
        fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (e j) from TestFunction.coe_lineDerivCLM φ (e j)] at hmem
    exact hld.integrable_mul hgrad
  have hwd : ∀ j : Fin (d + 1), HasWeakLineDerivOn volume Ω
      (fun x ↦ ⟪e j, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ)
      (fun x ↦ ⟪e j, Wkp.iteratedGradient 1 w x (e j)⟫_ℝ) (e j) := fun j ↦ by
    have hbase := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp
      (innerSL ℝ (e j))).hasWeakLineDerivOn (e j)
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hbase
  have hibp : ∀ j : Fin (d + 1),
      ∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x (e j) *
        ⟪e j, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ =
      -∫ x in (Ω : Set E), (φ : E → ℝ) x * ⟪e j, Wkp.iteratedGradient 1 w x (e j)⟫_ℝ :=
    fun j ↦ by
      have h := (hwd j).integral_lineDeriv_smul_eq_neg_integral_smul φ
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) (Ω := Ω) φ (e j),
        ← setIntegral_smul_eq_integral_smul (μ := volume) (Ω := Ω) φ] at h
      simpa only [smul_eq_mul] using h
  have hint_rhs : ∀ j : Fin (d + 1), Integrable (fun x ↦
      (φ : E → ℝ) x * ⟪e j, Wkp.iteratedGradient 1 w x (e j)⟫_ℝ) (volume.restrict Ω) :=
    fun j ↦ by
      have h1 : MemLp (fun x ↦ Wkp.iteratedGradient 1 w x (e j)) 2 (volume.restrict Ω) :=
        MemLp.ae_eq
          ((ContinuousLinearMap.apply ℝ E (e j)).coeFn_compLp (Wkp.iteratedGradient 1 w))
          (Lp.memLp ((ContinuousLinearMap.apply ℝ E (e j)).compLp (Wkp.iteratedGradient 1 w)))
      exact (memLp_testFunction (mu := volume) (Omega := Ω) 2 φ).integrable_mul
        (h1.const_inner (e j))
  rw [h1, integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
  have hsum_ibp :
      (∑ j : Fin (d + 1), ∫ x in (Ω : Set E),
          lineDeriv ℝ (φ : E → ℝ) x (e j) *
            ⟪e j, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ) =
        ∑ j : Fin (d + 1),
          -∫ x in (Ω : Set E), (φ : E → ℝ) x * ⟪e j, Wkp.iteratedGradient 1 w x (e j)⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ hibp j
  rw [hsum_ibp, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun j _ ↦ hint_rhs j),
    L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
    realBallWeakLaplacianL_apply_ae d w] with x hφ hΔ
  rw [hφ, hΔ, real_inner_comm, Real.inner_apply, LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [hb j, ContinuousLinearMap.coe_coe]

private lemma real_inner_gradient_firstOrder_w1p0 (d : ℕ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 2)
    (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    ⟪W1p.gradient (Wkp.firstOrder 1 w),
      W1p.gradient (v : W1p volume (unitBallOpens d) 2)⟫_ℝ =
      -⟪realBallWeakLaplacianL d w,
        W1p.value (v : W1p volume (unitBallOpens d) 2)⟫_ℝ := by
  let Ω := unitBallOpens d
  let lhsL : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient (Wkp.firstOrder 1 w))).comp W1p.gradientL
  let rhsL : W1p volume Ω 2 →L[ℝ] ℝ :=
    -(innerSL ℝ (realBallWeakLaplacianL d w)).comp W1p.valueL
  have hclosed : IsClosed {u : W1p volume Ω 2 | lhsL u = rhsL u} :=
    isClosed_eq lhsL.continuous rhsL.continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
    change lhsL (W1p.ofTestFunctionₗ volume Ω 2 φ) = rhsL (W1p.ofTestFunctionₗ volume Ω 2 φ)
    simp only [lhsL, rhsL, ContinuousLinearMap.comp_apply, neg_apply,
      innerSL_apply_apply, W1p.gradientL_apply, W1p.valueL_apply]
    exact real_inner_gradient_firstOrder_ofTestFunction d w φ) v.2
  simpa only [Set.mem_ofPred_eq, lhsL, rhsL, ContinuousLinearMap.comp_apply, neg_apply,
    innerSL_apply_apply, W1p.gradientL_apply, W1p.valueL_apply] using hmem

private lemma real_sub_neg_inner_eq (a b c d : ℝ) (ha : a = -c) (hb : b = -d) :
    a - b = -(c - d) := by
  rw [ha, hb]; ring

private lemma real_add_neg_inner_eq (a b c d : ℝ) (ha : a = -c) (hb : b = -d) :
    a + b = -(c + d) := by
  rw [ha, hb]; ring

private lemma complexBallBilinearGrad_firstOrderL_w120_aux {d : ℕ}
    (w : ComplexBallWkp d 2) (v₀ : ComplexBallW120 d)
    (u₁ u₂ : ComplexBallW12 d) (L : BallL2Complex d)
    (hu₁_re : u₁.re = Wkp.firstOrder 1 w.re)
    (hu₁_im : u₁.im = Wkp.firstOrder 1 w.im)
    (hu₂_re : u₂.re = (v₀.re : W1p volume (unitBallOpens d) 2))
    (hu₂_im : u₂.im = (v₀.im : W1p volume (unitBallOpens d) 2))
    (hL_re : L.ofLp.re = realBallWeakLaplacianL d w.re)
    (hL_im : L.ofLp.im = realBallWeakLaplacianL d w.im) :
    complexBallBilinearGrad u₁ u₂ = -(ballL2ToHMinusOneL d L) v₀ := by
  have hibp_rr :
      ⟪W1p.gradient u₁.re, W1p.gradient u₂.re⟫_ℝ =
        -⟪L.ofLp.re, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ :=
    (congrArg₂ (fun x y ↦ ⟪W1p.gradient x, W1p.gradient y⟫_ℝ) hu₁_re hu₂_re).trans <|
      (real_inner_gradient_firstOrder_w1p0 d w.re v₀.re).trans <|
        congrArg (fun z ↦ -⟪z, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ)
          hL_re.symm
  have hibp_ii :
      ⟪W1p.gradient u₁.im, W1p.gradient u₂.im⟫_ℝ =
        -⟪L.ofLp.im, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ :=
    (congrArg₂ (fun x y ↦ ⟪W1p.gradient x, W1p.gradient y⟫_ℝ) hu₁_im hu₂_im).trans <|
      (real_inner_gradient_firstOrder_w1p0 d w.im v₀.im).trans <|
        congrArg (fun z ↦ -⟪z, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ)
          hL_im.symm
  have hibp_ri :
      ⟪W1p.gradient u₁.re, W1p.gradient u₂.im⟫_ℝ =
        -⟪L.ofLp.re, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ :=
    (congrArg₂ (fun x y ↦ ⟪W1p.gradient x, W1p.gradient y⟫_ℝ) hu₁_re hu₂_im).trans <|
      (real_inner_gradient_firstOrder_w1p0 d w.re v₀.im).trans <|
        congrArg (fun z ↦ -⟪z, W1p.value (v₀.im : W1p volume (unitBallOpens d) 2)⟫_ℝ)
          hL_re.symm
  have hibp_ir :
      ⟪W1p.gradient u₁.im, W1p.gradient u₂.re⟫_ℝ =
        -⟪L.ofLp.im, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ :=
    (congrArg₂ (fun x y ↦ ⟪W1p.gradient x, W1p.gradient y⟫_ℝ) hu₁_im hu₂_re).trans <|
      (real_inner_gradient_firstOrder_w1p0 d w.im v₀.re).trans <|
        congrArg (fun z ↦ -⟪z, W1p.value (v₀.re : W1p volume (unitBallOpens d) 2)⟫_ℝ)
          hL_im.symm
  have hneg_re : (-(ballL2ToHMinusOneL d L) v₀).re = -((ballL2ToHMinusOneL d L v₀).re) :=
    rfl
  have hneg_im : (-(ballL2ToHMinusOneL d L) v₀).im = -((ballL2ToHMinusOneL d L v₀).im) :=
    rfl
  apply Complex.ext
  · exact (complexBallBilinearGrad_re u₁ u₂).trans <|
      (real_sub_neg_inner_eq _ _ _ _ hibp_rr hibp_ii).trans <|
        (congrArg Neg.neg (ballL2ToHMinusOneL_re d L v₀)).symm.trans hneg_re.symm
  · exact (complexBallBilinearGrad_im u₁ u₂).trans <|
      (real_add_neg_inner_eq _ _ _ _ hibp_ri hibp_ir).trans <|
        (congrArg Neg.neg (ballL2ToHMinusOneL_im d L v₀)).symm.trans hneg_im.symm

/-- **Weak Laplacian integration by parts on `unitBallOpens d`**: for every
`w ∈ ComplexBallWkp d 2` and zero-trace test function `v₀ ∈ ComplexBallW120 d`,
`B(w, v₀) = - ⟨Δw, v₀⟩_{H⁻¹ × H¹₀}`. -/
theorem complexBallBilinearGrad_firstOrderL_w120 {d : ℕ}
    (w : ComplexBallWkp d 2) (v₀ : ComplexBallW120 d) :
    complexBallBilinearGrad (complexBallFirstOrderL d 1 w) (complexBallW120InclL d v₀) =
      -(ballL2ToHMinusOneL d (complexBallValueL d 0 (complexBallLaplacianL d 0 w))) v₀ := by
  let wL : ComplexBallWkp d 0 := ComplexBallWkp.ofComplexL d 0
    (complexifyCLM (realBallWeakLaplacianL d) (ComplexBallWkp.toComplexL d 2 w))
  have hL : complexBallLaplacianL d 0 w = wL := complexBallLaplacianL_zero_eq_weakLaplacian d w
  have hRe : (complexBallValueL d 0 (complexBallLaplacianL d 0 w)).ofLp.re =
      realBallWeakLaplacianL d w.re := by
    rw [hL, complexBallValueL_re]
    change Wkp.value 0 (complexifyCLM (realBallWeakLaplacianL d)
      (ComplexBallWkp.toComplexL d 2 w)).ofLp.re = _
    rw [complexifyCLM_apply_re, Wkp.value_zero]; rfl
  have hIm : (complexBallValueL d 0 (complexBallLaplacianL d 0 w)).ofLp.im =
      realBallWeakLaplacianL d w.im := by
    rw [hL, complexBallValueL_im]
    change Wkp.value 0 (complexifyCLM (realBallWeakLaplacianL d)
      (ComplexBallWkp.toComplexL d 2 w)).ofLp.im = _
    rw [complexifyCLM_apply_im, Wkp.value_zero]; rfl
  exact complexBallBilinearGrad_firstOrderL_w120_aux w v₀
    (complexBallFirstOrderL d 1 w) (complexBallW120InclL d v₀)
    (complexBallValueL d 0 (complexBallLaplacianL d 0 w))
    (complexBallFirstOrderL_re w) (complexBallFirstOrderL_im w)
    (complexBallW120InclL_re v₀) (complexBallW120InclL_im v₀) hRe hIm

private lemma norm_sq_w1p_coe_le_five_mul_norm_gradient_sq {d : ℕ}
    (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2) :
    ‖(v : W1p volume (unitBallOpens d) 2)‖ ^ 2 ≤
      5 * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 := by
  have hp : ‖W1p.value (v : W1p volume (unitBallOpens d) 2)‖ ≤
      2 * (1 : ℝ) * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ :=
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball (c := 0) (R := 1) subset_rfl v.2
  rw [mul_one] at hp
  have hp_sq : ‖W1p.value (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 ≤
      4 * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 := by
    calc ‖W1p.value (v : W1p volume (unitBallOpens d) 2)‖ ^ 2
        ≤ (2 * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp 2
      _ = 4 * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 := by ring
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  calc ‖W1p.value (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 +
        ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2
      ≤ 4 * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 +
          ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 :=
        add_le_add hp_sq le_rfl
    _ = 5 * ‖W1p.gradient (v : W1p volume (unitBallOpens d) 2)‖ ^ 2 := by ring

private lemma add_le_five_mul_add {a₁ a₂ b₁ b₂ : ℝ} (h1 : a₁ ≤ 5 * b₁) (h2 : a₂ ≤ 5 * b₂) :
    a₁ + a₂ ≤ 5 * (b₁ + b₂) := by
  linarith

private lemma le_sqrt_five_mul_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ 5 * b ^ 2) : a ≤ Real.sqrt 5 * b := by
  refine (sq_le_sq₀ ha (by positivity)).mp ?_
  calc a ^ 2 ≤ 5 * b ^ 2 := h
    _ = (Real.sqrt 5 * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Squared Poincaré inequality on `ComplexBallW120 d`: `‖v₀‖² ≤ 5 ‖∇v₀‖²`. -/
theorem norm_sq_complexBallW120_le_poincare {d : ℕ} (v₀ : ComplexBallW120 d) :
    ‖v₀‖ ^ 2 ≤ 5 * ‖complexBallGradL d (complexBallW120InclL d v₀)‖ ^ 2 := by
  have hLHS : ‖v₀‖ ^ 2 =
      ‖(v₀.re : W1p volume (unitBallOpens d) 2)‖ ^ 2 +
        ‖(v₀.im : W1p volume (unitBallOpens d) 2)‖ ^ 2 :=
    (congrArg (· ^ 2) (norm_complexBallW120InclL d v₀).symm).trans <|
      (ComplexBallW12.norm_sq_eq (complexBallW120InclL d v₀)).trans <|
        congrArg₂ (fun a b : ℝ ↦ a ^ 2 + b ^ 2)
          (congrArg norm (complexBallW120InclL_re v₀))
          (congrArg norm (complexBallW120InclL_im v₀))
  have hRHS : ‖complexBallGradL d (complexBallW120InclL d v₀)‖ ^ 2 =
      ‖W1p.gradient (v₀.re : W1p volume (unitBallOpens d) 2)‖ ^ 2 +
        ‖W1p.gradient (v₀.im : W1p volume (unitBallOpens d) 2)‖ ^ 2 :=
    (WithLp.complexification_norm_sq_eq (complexBallGradL d (complexBallW120InclL d v₀))).trans <|
      congrArg₂
        (fun a b : Lp (EuclideanSpace ℝ (Fin (d + 1))) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict
              (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ↦
          ‖a‖ ^ 2 + ‖b‖ ^ 2)
        ((complexBallGradL_apply_re (complexBallW120InclL d v₀)).trans
          (congrArg W1p.gradient (complexBallW120InclL_re v₀)))
        ((complexBallGradL_apply_im (complexBallW120InclL d v₀)).trans
          (congrArg W1p.gradient (complexBallW120InclL_im v₀)))
  exact hLHS.trans_le <|
    (add_le_five_mul_add (norm_sq_w1p_coe_le_five_mul_norm_gradient_sq v₀.re)
      (norm_sq_w1p_coe_le_five_mul_norm_gradient_sq v₀.im)).trans_eq
      (congrArg (5 * ·) hRHS.symm)

/-- Poincaré inequality on `ComplexBallW120 d`: `‖complexBallW120InclL d v₀‖ ≤ √5 ‖∇v₀‖`. -/
theorem norm_complexBallW120InclL_le_sqrt_five_mul_grad {d : ℕ} (v₀ : ComplexBallW120 d) :
    ‖complexBallW120InclL d v₀‖ ≤
      Real.sqrt 5 * ‖complexBallGradL d (complexBallW120InclL d v₀)‖ :=
  (norm_complexBallW120InclL d v₀).trans_le
    (le_sqrt_five_mul_of_sq_le (norm_nonneg v₀) (norm_nonneg _)
      (norm_sq_complexBallW120_le_poincare v₀))

end BilinearAndIBP

end PaperLib.SphereSobolev

end

end
