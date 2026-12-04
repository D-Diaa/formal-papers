module

public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.HilbertTraceConvolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Twisted Intertwining Convolution Operators and Mercer / Duflo–Labesse Kernel Traces

This module develops the operator-theoretic foundations for the spectral side of the twisted
Arthur–Selberg trace formula:

1. **Twisted unitary representations and $\theta$-intertwiners**: Given a group automorphism
   $\theta \in \mathrm{Aut}(G)$ and a unitary representation $\rho : G \to \mathrm{U}(H)$, we
   define the twisted representation $\rho^\theta(g) = \rho(\theta(g))$, $\theta$-intertwiners
   $A \circ \rho(g) = \rho(\theta(g)) \circ A$, pointwise twisted right convolution
   $(R_\theta(\phi)\varphi)(x) = \int_G \varphi(\theta(x y))\phi(y)\,\mathrm{d}\mu_G(y)$, and
   the integrated twisted operator $R_\theta(\phi) = R(\phi) \circ I_\theta$, proving its
   norm bound, convolution-composition law, adjoint formula, Hilbert–Schmidt / trace-class
   membership, and unitary invariance of $\mathrm{Tr}(R_\theta(\phi))$.
2. **Mercer / Duflo–Labesse integral kernel trace formula**: For Hilbert–Schmidt integral
   operators $S_1, S_2 : L^2(X, \mu) \to L^2(X, \mu)$ with $L^2(X \times X)$ kernels $K_1, K_2$,
   we prove via Tonelli's theorem, Parseval's identity, and complex polarization that
   $S_1, S_2$ are Hilbert–Schmidt with $\|S_r\|_{\mathrm{HS}}^2 = \iint \|K_r\|^2$, and that
   $S_1^\dagger \circ S_2$ is trace-class with
   $\mathrm{Tr}(S_1^\dagger \circ S_2) = \int_X K(x, x)\,\mathrm{d}\mu(x)$ where
   $K(x, y) = \int_X \overline{K_1(z, x)} K_2(z, y)\,\mathrm{d}\mu(z)$.

## Main declarations

- `PaperLib.RepresentationTheory.TwistedTrace.twistedUnitaryRep`,
  `PaperLib.RepresentationTheory.TwistedTrace.IsTwistedIntertwiner`,
  `PaperLib.RepresentationTheory.TwistedTrace.IsUnitaryTwistedIntertwiner`,
  `PaperLib.RepresentationTheory.TwistedTrace.twistedAction`,
  `PaperLib.RepresentationTheory.TwistedTrace.twistedRightConvolution`,
  `PaperLib.RepresentationTheory.TwistedTrace.twistedIntegratedCLM`.
- `PaperLib.RepresentationTheory.TwistedTrace.intertwiner_comp_integratedUnitaryCLM`,
  `twistedIntegratedCLM_comp_integratedUnitaryCLM`,
  `PaperLib.RepresentationTheory.TwistedTrace.twistedIntegratedCLM_adjoint`,
  `PaperLib.RepresentationTheory.TwistedTrace.twistedIntegratedCLM_conv_mem_traceClass`,
  `PaperLib.RepresentationTheory.TwistedTrace.operatorTrace_unitary_conj`.
- `PaperLib.RepresentationTheory.TwistedTrace.HasL2Kernel`,
  `PaperLib.RepresentationTheory.TwistedTrace.HasL2Kernel.isHilbertSchmidt`,
  `HasL2Kernel.sq_hilbertSchmidtNorm_eq_integral`,
  `HasL2Kernel.hilbertSchmidtInner_eq_integral`,
  `HasL2Kernel.operatorTrace_adjoint_comp_eq_integral_diagonal`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, 1989.
- M. Duflo and J.-P. Labesse, *Sur la formule des traces de Selberg*, Ann. Sci. ÉNS 4 (1971),
  193–284.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257, 1999.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib.RepresentationTheory.TwistedTrace

/-! ### 1. Twisted Unitary Representations and $\theta$-Intertwiners -/

section TwistedIntertwiners

variable {G : Type*} [Group G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $\theta$-twisted unitary representation $\rho^\theta(g) = \rho(\theta(g))$ associated to a
group automorphism $\theta \in \mathrm{Aut}(G)$ and unitary representation $\rho$. -/
def twistedUnitaryRep (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : G →* (H ≃ₗᵢ[ℂ] H) :=
  ρ.comp θ.toMonoidHom

/-- Definitional equality for `twistedUnitaryRep`. -/
lemma twistedUnitaryRep_def (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    twistedUnitaryRep θ ρ = ρ.comp θ.toMonoidHom := by
  rfl

/-- Evaluation of `twistedUnitaryRep` at $g \in G$. -/
@[simp, grind =] lemma twistedUnitaryRep_apply (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) :
    twistedUnitaryRep θ ρ g = ρ (θ g) := by
  rfl

/-- Twisting by the identity automorphism leaves $\rho$ unchanged. -/
@[simp] lemma twistedUnitaryRep_refl (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    twistedUnitaryRep (MulEquiv.refl G) ρ = ρ := by
  ext g v
  rfl

/-- Twisting by a composite automorphism composes twists:
$\rho^{\theta_1 \circ \theta_2} = (\rho^{\theta_1})^{\theta_2}$. -/
@[simp] lemma twistedUnitaryRep_trans (θ₁ θ₂ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    twistedUnitaryRep (θ₂.trans θ₁) ρ = twistedUnitaryRep θ₂ (twistedUnitaryRep θ₁ ρ) := by
  ext g v
  rfl

/-- Predicate that a bounded operator $A \in \mathcal{B}(H)$ intertwines $\rho$ with $\rho^\theta$:
$A \circ \rho(g) = \rho(\theta(g)) \circ A$ for all $g \in G$. -/
def IsTwistedIntertwiner (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) : Prop :=
  ∀ g : G, A.comp (ρ g).toLinearIsometry.toContinuousLinearMap =
    (ρ (θ g)).toLinearIsometry.toContinuousLinearMap.comp A

/-- Definitional equality for `IsTwistedIntertwiner`. -/
lemma isTwistedIntertwiner_def (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) :
    IsTwistedIntertwiner θ ρ A =
      (∀ g : G, A.comp (ρ g).toLinearIsometry.toContinuousLinearMap =
        (ρ (θ g)).toLinearIsometry.toContinuousLinearMap.comp A) := by
  rfl

/-- Pointwise characterization of `IsTwistedIntertwiner`. -/
@[grind =] lemma isTwistedIntertwiner_iff (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (A : H →L[ℂ] H) :
    IsTwistedIntertwiner θ ρ A ↔ ∀ (g : G) (v : H), A (ρ g v) = ρ (θ g) (A v) := by
  constructor
  · intro h g v
    exact DFunLike.congr_fun (h g) v
  · intro h g
    ext v
    exact h g v

/-- Pointwise evaluation of a $\theta$-intertwiner. -/
lemma IsTwistedIntertwiner.apply {θ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {A : H →L[ℂ] H}
    (hA : IsTwistedIntertwiner θ ρ A) (g : G) (v : H) :
    A (ρ g v) = ρ (θ g) (A v) :=
  (isTwistedIntertwiner_iff θ ρ A).1 hA g v

/-- The zero operator is a $\theta$-intertwiner. -/
@[simp] lemma isTwistedIntertwiner_zero (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) :
    IsTwistedIntertwiner θ ρ 0 := by
  rw [isTwistedIntertwiner_iff]
  intro g v
  simp

/-- The sum of two $\theta$-intertwiners is a $\theta$-intertwiner. -/
lemma IsTwistedIntertwiner.add {θ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {A B : H →L[ℂ] H}
    (hA : IsTwistedIntertwiner θ ρ A) (hB : IsTwistedIntertwiner θ ρ B) :
    IsTwistedIntertwiner θ ρ (A + B) := by
  rw [isTwistedIntertwiner_iff] at hA hB ⊢
  intro g v
  simp [hA g v, hB g v]

/-- A scalar multiple of a $\theta$-intertwiner is a $\theta$-intertwiner. -/
lemma IsTwistedIntertwiner.smul {θ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {A : H →L[ℂ] H}
    (hA : IsTwistedIntertwiner θ ρ A) (c : ℂ) :
    IsTwistedIntertwiner θ ρ (c • A) := by
  rw [isTwistedIntertwiner_iff] at hA ⊢
  intro g v
  simp [hA g v]

/-- Composing a $\theta_1$-intertwiner with a $\theta_2$-intertwiner yields a
$(\theta_2.\mathrm{trans}\ \theta_1)$-intertwiner. -/
theorem IsTwistedIntertwiner.comp {θ₁ θ₂ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {A B : H →L[ℂ] H}
    (hA : IsTwistedIntertwiner θ₁ ρ A) (hB : IsTwistedIntertwiner θ₂ ρ B) :
    IsTwistedIntertwiner (θ₂.trans θ₁) ρ (A.comp B) := by
  rw [isTwistedIntertwiner_iff] at hA hB ⊢
  intro g v
  simp only [ContinuousLinearMap.comp_apply, MulEquiv.trans_apply]
  rw [hB g v, hA (θ₂ g) (B v)]

/-- The Hilbert-space adjoint of a $\theta$-intertwiner is a $\theta^{-1}$-intertwiner. -/
theorem IsTwistedIntertwiner.adjoint [CompleteSpace H] {θ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)}
    {A : H →L[ℂ] H} (hA : IsTwistedIntertwiner θ ρ A) :
    IsTwistedIntertwiner θ.symm ρ (ContinuousLinearMap.adjoint A) := by
  rw [isTwistedIntertwiner_iff]
  intro g v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hρg : ⟪ρ (θ.symm g) (ContinuousLinearMap.adjoint A v), w⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint A v, ρ (θ.symm g)⁻¹ w⟫_ℂ := by
    have h1 := (ρ (θ.symm g)).inner_map_map (ContinuousLinearMap.adjoint A v) (ρ (θ.symm g)⁻¹ w)
    have h2 : ρ (θ.symm g) (ρ (θ.symm g)⁻¹ w) = w := by
      change (ρ (θ.symm g) * ρ (θ.symm g)⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    simpa [h2] using h1
  rw [hρg, ContinuousLinearMap.adjoint_inner_left]
  have hstep : A (ρ (θ.symm g)⁻¹ w) = ρ g⁻¹ (A w) := by
    rw [hA.apply (θ.symm g)⁻¹ w, map_inv, MulEquiv.apply_symm_apply]
  rw [hstep]
  have h3 := (ρ g).inner_map_map v (ρ g⁻¹ (A w))
  have h4 : ρ g (ρ g⁻¹ (A w)) = A w := by
    change (ρ g * ρ g⁻¹) (A w) = A w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  simpa [h4] using h3

/-- Predicate that a unitary operator $I_\theta \in \mathrm{U}(H)$ is a $\theta$-intertwiner for
$\rho$. -/
def IsUnitaryTwistedIntertwiner (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) : Prop :=
  IsTwistedIntertwiner θ ρ Iθ.toLinearIsometry.toContinuousLinearMap

/-- Definitional equality for `IsUnitaryTwistedIntertwiner`. -/
lemma isUnitaryTwistedIntertwiner_def (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) :
    IsUnitaryTwistedIntertwiner θ ρ Iθ =
      IsTwistedIntertwiner θ ρ Iθ.toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Pointwise characterization of `IsUnitaryTwistedIntertwiner`. -/
@[grind =] lemma isUnitaryTwistedIntertwiner_iff (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) :
    IsUnitaryTwistedIntertwiner θ ρ Iθ ↔ ∀ (g : G) (v : H), Iθ (ρ g v) = ρ (θ g) (Iθ v) :=
  isTwistedIntertwiner_iff θ ρ Iθ.toLinearIsometry.toContinuousLinearMap

/-- Pointwise evaluation of a unitary $\theta$-intertwiner. -/
lemma IsUnitaryTwistedIntertwiner.apply {θ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)}
    {Iθ : H ≃ₗᵢ[ℂ] H} (hI : IsUnitaryTwistedIntertwiner θ ρ Iθ) (g : G) (v : H) :
    Iθ (ρ g v) = ρ (θ g) (Iθ v) :=
  (isUnitaryTwistedIntertwiner_iff θ ρ Iθ).1 hI g v

/-- The inverse of a unitary $\theta$-intertwiner is a unitary $\theta^{-1}$-intertwiner. -/
theorem IsUnitaryTwistedIntertwiner.symm {θ : MulAut G} {ρ : G →* (H ≃ₗᵢ[ℂ] H)}
    {Iθ : H ≃ₗᵢ[ℂ] H} (hI : IsUnitaryTwistedIntertwiner θ ρ Iθ) :
    IsUnitaryTwistedIntertwiner θ.symm ρ Iθ.symm := by
  rw [isUnitaryTwistedIntertwiner_iff]
  intro g v
  apply Iθ.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hI.apply (θ.symm g) (Iθ.symm v),
    MulEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- For a unitary operator $I_\theta$, its Hilbert-space adjoint equals $I_\theta^{-1}$. -/
theorem adjoint_linearIsometryEquiv_eq_symm [CompleteSpace H] (Iθ : H ≃ₗᵢ[ℂ] H) :
    ContinuousLinearMap.adjoint Iθ.toLinearIsometry.toContinuousLinearMap =
      Iθ.symm.toLinearIsometry.toContinuousLinearMap := by
  ext v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa [LinearIsometryEquiv.apply_symm_apply] using
    Iθ.inner_map_map (Iθ.symm v) w

end TwistedIntertwiners

/-! ### 2. Pointwise Twisted Automorphic Action and Integrated Twisted Convolution Operators -/

section TwistedConvolution

variable {G : Type*} [Group G]

/-- The pointwise $\theta$-twist operator $(I_\theta \varphi)(x) = \varphi(\theta(x))$ on
complex-valued functions on $G$. -/
def twistedAction (θ : MulAut G) (φ : G → ℂ) (x : G) : ℂ :=
  φ (θ x)

/-- Definitional equality for `twistedAction`. -/
lemma twistedAction_def (θ : MulAut G) (φ : G → ℂ) :
    twistedAction θ φ = fun x ↦ φ (θ x) := by
  rfl

/-- Pointwise evaluation of `twistedAction`. -/
@[simp, grind =] lemma twistedAction_apply (θ : MulAut G) (φ : G → ℂ) (x : G) :
    twistedAction θ φ x = φ (θ x) := by
  rfl

/-- Zero preservation for `twistedAction`. -/
@[simp] lemma twistedAction_zero (θ : MulAut G) : twistedAction θ (0 : G → ℂ) = 0 := by
  ext x; rfl

/-- Additivity of `twistedAction`. -/
lemma twistedAction_add (θ : MulAut G) (φ₁ φ₂ : G → ℂ) :
    twistedAction θ (φ₁ + φ₂) = twistedAction θ φ₁ + twistedAction θ φ₂ := by
  ext x; rfl

/-- Scalar linearity of `twistedAction`. -/
lemma twistedAction_smul (θ : MulAut G) (c : ℂ) (φ : G → ℂ) :
    twistedAction θ (c • φ) = c • twistedAction θ φ := by
  ext x; rfl

/-- Composition of pointwise twisted actions. -/
lemma twistedAction_comp (θ₁ θ₂ : MulAut G) (φ : G → ℂ) :
    twistedAction θ₁ (twistedAction θ₂ φ) = twistedAction (θ₁.trans θ₂) φ := by
  ext x; rfl

/-- When $\theta$ is an involution ($\theta(\theta(x)) = x$), `twistedAction θ` is involutive. -/
theorem twistedAction_involutive {θ : MulAut G} (hθ : ∀ x : G, θ (θ x) = x) (φ : G → ℂ) :
    twistedAction θ (twistedAction θ φ) = φ := by
  ext x
  simp [twistedAction_apply, hθ x]

variable [MeasurableSpace G]

/-- The pointwise twisted right convolution operator
$(R_\theta(f)\varphi)(x) = \int_G \varphi(\theta(x y)) f(y)\,\mathrm{d}\mu_G(y)$. -/
noncomputable def twistedRightConvolution (μG : Measure G) (θ : MulAut G)
    (f φ : G → ℂ) (x : G) : ℂ :=
  rightHeckeConvolution μG f (twistedAction θ φ) x

/-- Definitional equality for `twistedRightConvolution`. -/
lemma twistedRightConvolution_def (μG : Measure G) (θ : MulAut G) (f φ : G → ℂ) :
    twistedRightConvolution μG θ f φ =
      fun x ↦ ∫ y, φ (θ (x * y)) * f y ∂μG := by
  ext x; exact rightHeckeConvolution_apply μG f (twistedAction θ φ) x

/-- Pointwise integral formula for `twistedRightConvolution`. -/
@[simp, grind =] lemma twistedRightConvolution_apply (μG : Measure G) (θ : MulAut G)
    (f φ : G → ℂ) (x : G) :
    twistedRightConvolution μG θ f φ x = ∫ y, φ (θ (x * y)) * f y ∂μG := by
  exact rightHeckeConvolution_apply μG f (twistedAction θ φ) x

/-- Left zero absorption for `twistedRightConvolution`. -/
@[simp] lemma twistedRightConvolution_zero_left (μG : Measure G) (θ : MulAut G) (φ : G → ℂ) :
    twistedRightConvolution μG θ 0 φ = 0 := by
  ext x; simp

/-- Right zero absorption for `twistedRightConvolution`. -/
@[simp] lemma twistedRightConvolution_zero_right (μG : Measure G) (θ : MulAut G) (f : G → ℂ) :
    twistedRightConvolution μG θ f 0 = 0 := by
  ext x; simp

/-- For a measurable $\theta$-invariant measure $\mu_G$, pointwise twisted right convolution
satisfies $R_\theta(f)\varphi = I_\theta(R(f \circ \theta^{-1})\varphi)$. -/
theorem twistedRightConvolution_eq_twistedAction_rightHeckeConvolution
    (μG : Measure G) (θ : MulAut G) (hθm : Measurable θ) (hθsm : Measurable θ.symm)
    (hθinv : Measure.map θ μG = μG) (f φ : G → ℂ) :
    twistedRightConvolution μG θ f φ =
      twistedAction θ (rightHeckeConvolution μG (fun y ↦ f (θ.symm y)) φ) := by
  let e : G ≃ᵐ G :=
    { toEquiv := θ.toEquiv
      measurable_toFun := hθm
      measurable_invFun := hθsm }
  have hmp : MeasurePreserving e μG μG := ⟨hθm, hθinv⟩
  ext x
  rw [twistedRightConvolution_apply, twistedAction_apply,
    rightHeckeConvolution_apply]
  have hchange := hmp.integral_comp' (g := fun y : G ↦ φ (θ x * y) * f (θ.symm y))
  simpa [e, map_mul, MulEquiv.symm_apply_apply] using hchange

end TwistedConvolution

section IntegratedTwistedOperators

variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The integrated twisted unitary operator $R_\theta(\phi) = R(\phi) \circ I_\theta \in
\mathcal{B}(H)$ associated to an integrable test function $\phi : G \to \mathbb{C}$, unitary
representation $\rho$, and unitary $\theta$-intertwiner $I_\theta$. -/
noncomputable def twistedIntegratedCLM (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) (φ : G → ℂ) : H →L[ℂ] H :=
  (integratedUnitaryCLM μG ρ φ).comp Iθ.toLinearIsometry.toContinuousLinearMap

/-- Definitional equality for `twistedIntegratedCLM`. -/
lemma twistedIntegratedCLM_def (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) (φ : G → ℂ) :
    twistedIntegratedCLM μG ρ Iθ φ =
      (integratedUnitaryCLM μG ρ φ).comp
        Iθ.toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation of `twistedIntegratedCLM`. -/
@[simp, grind =] lemma twistedIntegratedCLM_apply (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) (φ : G → ℂ) (v : H) :
    twistedIntegratedCLM μG ρ Iθ φ v = integratedUnitaryCLM μG ρ φ (Iθ v) := by
  rfl

/-- Zero test function gives the zero twisted integrated operator. -/
@[simp] lemma twistedIntegratedCLM_zero (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) :
    twistedIntegratedCLM μG ρ Iθ 0 = 0 := by
  ext v; simp

/-- Zero measure gives the zero twisted integrated operator. -/
@[simp] lemma twistedIntegratedCLM_zero_measure (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) (φ : G → ℂ) :
    twistedIntegratedCLM (0 : Measure G) ρ Iθ φ = 0 := by
  ext v; simp

/-- Integral formula $(R_\theta(\phi) v) = \int_G \phi(g)\,\rho(g)(I_\theta v)\,\mathrm{d}\mu_G(g)$
for an integrable unitary test function $\phi$. -/
theorem twistedIntegratedCLM_apply_of_isIntegrable (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) {φ : G → ℂ} (h : IsIntegrableUnitaryTest μG ρ φ) (v : H) :
    twistedIntegratedCLM μG ρ Iθ φ v = ∫ g, φ g • (ρ g (Iθ v)) ∂μG := by
  rw [twistedIntegratedCLM_apply,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h (Iθ v)]

/-- Operator-norm bound $\|R_\theta(\phi)\| \le \int_G \|\phi(g)\|\,\mathrm{d}\mu_G(g)$. -/
theorem norm_twistedIntegratedCLM_le (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (Iθ : H ≃ₗᵢ[ℂ] H) (φ : G → ℂ) :
    ‖twistedIntegratedCLM μG ρ Iθ φ‖ ≤ ∫ g, ‖φ g‖ ∂μG := by
  have hcomp : ‖twistedIntegratedCLM μG ρ Iθ φ‖ ≤
      ‖integratedUnitaryCLM μG ρ φ‖ * ‖Iθ.toLinearIsometry.toContinuousLinearMap‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have hI : ‖Iθ.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  have h1 :
      ‖integratedUnitaryCLM μG ρ φ‖ *
        ‖Iθ.toLinearIsometry.toContinuousLinearMap‖ ≤
      ‖integratedUnitaryCLM μG ρ φ‖ := by
    calc ‖integratedUnitaryCLM μG ρ φ‖ *
          ‖Iθ.toLinearIsometry.toContinuousLinearMap‖
        ≤ ‖integratedUnitaryCLM μG ρ φ‖ * 1 :=
          mul_le_mul_of_nonneg_left hI (norm_nonneg _)
      _ = ‖integratedUnitaryCLM μG ρ φ‖ := mul_one _
  exact hcomp.trans (h1.trans (norm_integratedUnitaryCLM_le μG ρ φ))

/-- If $\theta$ is a measurable measure-preserving automorphism and $I_\theta$ is a unitary
$\theta$-intertwiner, then twisting an integrable test function by $\theta^{-1}$ preserves
integrability. -/
theorem isIntegrableUnitaryTest_comp_symm {μG : Measure G} {θ : MulAut G}
    (hθ : MeasurePreserving θ μG μG) (hθsymm : MeasurePreserving θ.symm μG μG)
    {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {Iθ : H ≃ₗᵢ[ℂ] H} (hI : IsUnitaryTwistedIntertwiner θ ρ Iθ)
    {φ : G → ℂ} (hφ : IsIntegrableUnitaryTest μG ρ φ) :
    IsIntegrableUnitaryTest μG ρ (fun g ↦ φ (θ.symm g)) := by
  let eSymm : G ≃ᵐ G :=
    { toEquiv := θ.symm.toEquiv
      measurable_toFun := hθsymm.measurable
      measurable_invFun := hθ.measurable }
  have hmp : MeasurePreserving eSymm μG μG := ⟨hθsymm.measurable, hθsymm.map_eq⟩
  rw [isIntegrableUnitaryTest_iff] at hφ ⊢
  refine ⟨(hmp.integrable_comp_emb eSymm.measurableEmbedding).2 hφ.1, fun v ↦ ?_⟩
  have hstep : (fun g ↦ φ (θ.symm g) • ρ g v) =
      fun g ↦ Iθ.toLinearIsometry.toContinuousLinearMap
        (φ (θ.symm g) • ρ (θ.symm g) (Iθ.symm v)) := by
    ext g
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
      map_smul]
    rw [hI.apply (θ.symm g) (Iθ.symm v), MulEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hstep]
  exact Iθ.toLinearIsometry.toContinuousLinearMap.integrable_comp
    ((hmp.integrable_comp_emb eSymm.measurableEmbedding).2 (hφ.2 (Iθ.symm v)))

/-- Intertwining identity $I_\theta \circ R(\phi) = R(\phi \circ \theta^{-1}) \circ I_\theta$ for
a $\theta$-invariant measure $\mu_G$ and unitary $\theta$-intertwiner $I_\theta$. -/
theorem intertwiner_comp_integratedUnitaryCLM [CompleteSpace H] {μG : Measure G} {θ : MulAut G}
    (hθ : MeasurePreserving θ μG μG) (hθsymm : MeasurePreserving θ.symm μG μG)
    {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {Iθ : H ≃ₗᵢ[ℂ] H} (hI : IsUnitaryTwistedIntertwiner θ ρ Iθ)
    {φ : G → ℂ} (hφ : IsIntegrableUnitaryTest μG ρ φ) :
    Iθ.toLinearIsometry.toContinuousLinearMap.comp (integratedUnitaryCLM μG ρ φ) =
      twistedIntegratedCLM μG ρ Iθ (fun g ↦ φ (θ.symm g)) := by
  have hφ' := isIntegrableUnitaryTest_comp_symm hθ hθsymm hI hφ
  let e : G ≃ᵐ G :=
    { toEquiv := θ.toEquiv
      measurable_toFun := hθ.measurable
      measurable_invFun := hθsymm.measurable }
  have hmp : MeasurePreserving e μG μG := ⟨hθ.measurable, hθ.map_eq⟩
  ext v
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.comp_apply, twistedIntegratedCLM_apply]
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hφ v,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ hφ' (Iθ v)]
  change Iθ.toLinearIsometry.toContinuousLinearMap (∫ g, φ g • ρ g v ∂μG) =
    ∫ g, φ (θ.symm g) • ρ g (Iθ v) ∂μG
  rw [← Iθ.toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    (((isIntegrableUnitaryTest_iff _ _ _).1 hφ).2 v)]
  have hpoint : (fun g ↦ Iθ.toLinearIsometry.toContinuousLinearMap (φ g • ρ g v)) =
      fun g ↦ (fun y ↦ φ (θ.symm y) • ρ y (Iθ v)) (e g) := by
    ext g
    have he : e g = θ g := rfl
    simp only [he, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, map_smul, MulEquiv.symm_apply_apply]
    rw [hI.apply g v]
  rw [hpoint]
  exact hmp.integral_comp' (g := fun y ↦ φ (θ.symm y) • ρ y (Iθ v))

/-- Composition law $R_\theta(\phi_1) \circ R(\phi_2) =
R_\theta(\phi_1 * (\phi_2 \circ \theta^{-1}))$ on a right- and $\theta$-invariant
$\sigma$-finite measure group. -/
theorem twistedIntegratedCLM_comp_integratedUnitaryCLM [CompleteSpace H] [MeasurableMul G]
    {μG : Measure G} [SFinite μG] [μG.IsMulRightInvariant] {θ : MulAut G}
    (hθ : MeasurePreserving θ μG μG) (hθsymm : MeasurePreserving θ.symm μG μG)
    {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {Iθ : H ≃ₗᵢ[ℂ] H} (hI : IsUnitaryTwistedIntertwiner θ ρ Iθ)
    {φ₁ φ₂ : G → ℂ}
    (h₁ : IsIntegrableUnitaryTest μG ρ φ₁)
    (h₂ : IsIntegrableUnitaryTest μG ρ φ₂)
    (hconv : IsIntegrableUnitaryTest μG ρ
      (groupTestConvolution μG φ₁ (fun g ↦ φ₂ (θ.symm g))))
    (hprod₁ : ∀ u : H, Integrable
      (Function.uncurry fun g y ↦ (φ₁ (g * y⁻¹) * φ₂ (θ.symm y)) • ρ g u) (μG.prod μG))
    (hprod₂ : ∀ u : H, Integrable
      (Function.uncurry fun x y ↦ (φ₁ x * φ₂ (θ.symm y)) • ρ (x * y) u) (μG.prod μG)) :
    (twistedIntegratedCLM μG ρ Iθ φ₁).comp (integratedUnitaryCLM μG ρ φ₂) =
      twistedIntegratedCLM μG ρ Iθ
        (groupTestConvolution μG φ₁ (fun g ↦ φ₂ (θ.symm g))) := by
  have h₂' := isIntegrableUnitaryTest_comp_symm hθ hθsymm hI h₂
  rw [twistedIntegratedCLM_def, ContinuousLinearMap.comp_assoc,
    intertwiner_comp_integratedUnitaryCLM hθ hθsymm hI h₂, twistedIntegratedCLM_def,
    ← ContinuousLinearMap.comp_assoc,
    ← integratedUnitaryCLM_conv_eq_comp μG ρ h₁ h₂' hconv hprod₁ hprod₂,
    twistedIntegratedCLM_def]

/-- Adjoint formula $(R_\theta(\phi))^\dagger = R(\phi^* \circ \theta) \circ I_\theta^{-1}$ for a
$\theta$- and inversion-invariant measure $\mu_G$. -/
theorem twistedIntegratedCLM_adjoint [CompleteSpace H] [MeasurableInv G]
    {μG : Measure G} [μG.IsInvInvariant] {θ : MulAut G}
    (hθ : MeasurePreserving θ μG μG) (hθsymm : MeasurePreserving θ.symm μG μG)
    {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {Iθ : H ≃ₗᵢ[ℂ] H} (hI : IsUnitaryTwistedIntertwiner θ ρ Iθ)
    {φ : G → ℂ}
    (hφ : IsIntegrableUnitaryTest μG ρ φ)
    (hStar : IsIntegrableUnitaryTest μG ρ (involutiveTestFun φ)) :
    ContinuousLinearMap.adjoint (twistedIntegratedCLM μG ρ Iθ φ) =
      twistedIntegratedCLM μG ρ Iθ.symm (fun g ↦ involutiveTestFun φ (θ g)) := by
  rw [twistedIntegratedCLM_def, ContinuousLinearMap.adjoint_comp,
    adjoint_linearIsometryEquiv_eq_symm,
    ← integratedUnitaryCLM_involutive_eq_adjoint μG ρ hφ hStar]
  simpa using intertwiner_comp_integratedUnitaryCLM hθsymm hθ hI.symm hStar

/-- Composing a Hilbert–Schmidt operator with a unitary $\theta$-intertwiner preserves
Hilbert–Schmidt membership. -/
theorem twistedIntegratedCLM_isHilbertSchmidt [CompleteSpace H] (μG : Measure G)
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (Iθ : H ≃ₗᵢ[ℂ] H) {φ : G → ℂ}
    (hHS : IsHilbertSchmidtOp (integratedUnitaryCLM μG ρ φ)) :
    IsHilbertSchmidtOp (twistedIntegratedCLM μG ρ Iθ φ) :=
  hHS.comp_right Iθ.toLinearIsometry.toContinuousLinearMap

/-- If $R(\phi_1)$ and $R(\phi_2)$ are Hilbert–Schmidt, then $R_\theta(\phi_1 * \phi_2)$ is
trace-class. -/
theorem twistedIntegratedCLM_conv_mem_traceClass [CompleteSpace H] [MeasurableMul G]
    {μG : Measure G} [SFinite μG] [μG.IsMulRightInvariant]
    {ρ : G →* (H ≃ₗᵢ[ℂ] H)} (Iθ : H ≃ₗᵢ[ℂ] H) {φ₁ φ₂ : G → ℂ}
    (h₁ : IsIntegrableUnitaryTest μG ρ φ₁)
    (h₂ : IsIntegrableUnitaryTest μG ρ φ₂)
    (hconv : IsIntegrableUnitaryTest μG ρ
      (groupTestConvolution μG φ₁ φ₂))
    (hprod₁ : ∀ u : H, Integrable
      (Function.uncurry fun g y ↦ (φ₁ (g * y⁻¹) * φ₂ y) • ρ g u) (μG.prod μG))
    (hprod₂ : ∀ u : H, Integrable
      (Function.uncurry fun x y ↦ (φ₁ x * φ₂ y) • ρ (x * y) u) (μG.prod μG))
    (hHS₁ : IsHilbertSchmidtOp (integratedUnitaryCLM μG ρ φ₁))
    (hHS₂ : IsHilbertSchmidtOp (integratedUnitaryCLM μG ρ φ₂)) :
    twistedIntegratedCLM μG ρ Iθ (groupTestConvolution μG φ₁ φ₂) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [twistedIntegratedCLM_def,
    integratedUnitaryCLM_conv_eq_comp μG ρ h₁ h₂ hconv hprod₁ hprod₂,
    ContinuousLinearMap.comp_assoc]
  exact hHS₁.comp_mem_traceClass (hHS₂.comp_right Iθ.toLinearIsometry.toContinuousLinearMap)

/-- Unitary conjugation invariance of the operator trace on trace-class operators:
$\mathrm{Tr}(U \circ T \circ U^{-1}) = \mathrm{Tr}(T)$. -/
theorem operatorTrace_unitary_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    hilbertOperatorTrace (U.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp U.symm.toLinearIsometry.toContinuousLinearMap)) =
      hilbertOperatorTrace T := by
  have hT_nuc : T.nuclearENorm < ∞ :=
    (mem_traceClass_iff_nuclearENorm_lt_top T).1 hT
  have hTU_nuc : (T.comp U.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm < ∞ := by
    have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H) T
      U.symm.toLinearIsometry.toContinuousLinearMap
    simpa using hle.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT_nuc) eNorm_lt_top)
  have hcomm := hilbertOperatorTrace_comp_comm hTU_nuc
    U.toLinearIsometry.toContinuousLinearMap
  have hcancel :
      (T.comp U.symm.toLinearIsometry.toContinuousLinearMap).comp
        U.toLinearIsometry.toContinuousLinearMap = T := by
    ext v
    simp
  rw [hcomm, hcancel]

end IntegratedTwistedOperators

/-! ### 3. Mercer / Duflo–Labesse Integral Kernel Trace Formula on $L^2(X, \mu)$ -/

section MercerKernelTrace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Predicate that a bounded operator $S : L^2(X, \mu) \to L^2(X, \mu)$ is represented by a
square-integrable integral kernel $K \in L^2(X \times X, \mu \otimes \mu)$:
$(S f)(z) = \int_X K(z, x)\,f(x)\,\mathrm{d}\mu(x)$ for $\mu$-a.e. $z$. -/
def HasL2Kernel (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (K : X → X → ℂ) : Prop :=
  MemLp (Function.uncurry K) 2 (μ.prod μ) ∧
  (∀ f : Lp ℂ 2 μ, ∀ᵐ z ∂μ, (S f : X → ℂ) z = ∫ x, K z x * (f : X → ℂ) x ∂μ)

omit [SigmaFinite μ] in
/-- Definitional equality for `HasL2Kernel`. -/
lemma hasL2Kernel_def (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (K : X → X → ℂ) :
    HasL2Kernel S K =
      (MemLp (Function.uncurry K) 2 (μ.prod μ) ∧
        (∀ f : Lp ℂ 2 μ, ∀ᵐ z ∂μ, (S f : X → ℂ) z = ∫ x, K z x * (f : X → ℂ) x ∂μ)) := by
  rfl

omit [SigmaFinite μ] in
/-- The zero operator has the zero $L^2$-kernel. -/
lemma hasL2Kernel_zero : HasL2Kernel (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (fun _ _ ↦ 0) := by
  refine ⟨MemLp.zero, fun f ↦ ?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with z hz
  change ((0 : Lp ℂ 2 μ) : X → ℂ) z = ∫ x, (0 : ℂ) * (f : X → ℂ) x ∂μ
  rw [hz]
  simp

omit [SigmaFinite μ] in
/-- Scalar multiplication preserves `HasL2Kernel`. -/
lemma HasL2Kernel.smul {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : X → X → ℂ}
    (hS : HasL2Kernel S K) (c : ℂ) :
    HasL2Kernel (c • S) (fun z x ↦ c * K z x) := by
  rcases hS with ⟨hmem, happ⟩
  have hfn : Function.uncurry (fun z x ↦ c * K z x) = c • Function.uncurry K := by
    ext ⟨z, x⟩; rfl
  refine ⟨hfn ▸ hmem.const_smul c, fun f ↦ ?_⟩
  filter_upwards [Lp.coeFn_smul c (S f), happ f] with z hz₁ hz₂
  change ((c • S f : Lp ℂ 2 μ) : X → ℂ) z = ∫ x, c * K z x * (f : X → ℂ) x ∂μ
  rw [hz₁, Pi.smul_apply, smul_eq_mul, hz₂, ← integral_const_mul]
  congr 1
  ext x
  ring

private lemma ae_integrable_mul_of_memLp_uncurry {K : X → X → ℂ}
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    ∀ᵐ z ∂μ, Integrable (fun x ↦ K z x * (f : X → ℂ) x) μ := by
  have hsq : Integrable (fun p : X × X ↦ ‖K p.1 p.2‖ ^ 2) (μ.prod μ) :=
    hK.norm.integrable_sq
  have hmeas_ae : ∀ᵐ z ∂μ, AEStronglyMeasurable (fun x ↦ K z x) μ := by
    have hsm : StronglyMeasurable (hK.aestronglyMeasurable.mk (Function.uncurry K)) :=
      hK.aestronglyMeasurable.stronglyMeasurable_mk
    have hae : ∀ᵐ z ∂μ, ∀ᵐ x ∂μ, K z x =
        hK.aestronglyMeasurable.mk (Function.uncurry K) (z, x) :=
      Measure.ae_ae_of_ae_prod hK.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hae] with z hz
    have hzeq : (fun x ↦ hK.aestronglyMeasurable.mk (Function.uncurry K) (z, x)) =ᵐ[μ]
        (fun x ↦ K z x) := Filter.EventuallyEq.symm hz
    exact (hsm.comp_measurable (measurable_prodMk_left (x := z))).aestronglyMeasurable.congr hzeq
  filter_upwards [hsq.prod_right_ae, hmeas_ae] with z hz_sq hz_meas
  have hmem : MemLp (fun x ↦ K z x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hz_meas).2 hz_sq
  exact hmem.integrable_mul (Lp.memLp f)

/-- Addition preserves `HasL2Kernel`. -/
lemma HasL2Kernel.add {S₁ S₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K₁ K₂ : X → X → ℂ}
    (h₁ : HasL2Kernel S₁ K₁) (h₂ : HasL2Kernel S₂ K₂) :
    HasL2Kernel (S₁ + S₂) (fun z x ↦ K₁ z x + K₂ z x) := by
  rcases h₁ with ⟨hm₁, ha₁⟩
  rcases h₂ with ⟨hm₂, ha₂⟩
  have hfn : Function.uncurry (fun z x ↦ K₁ z x + K₂ z x) =
      Function.uncurry K₁ + Function.uncurry K₂ := by
    ext ⟨z, x⟩; rfl
  refine ⟨hfn ▸ hm₁.add hm₂, fun f ↦ ?_⟩
  filter_upwards [Lp.coeFn_add (S₁ f) (S₂ f), ha₁ f, ha₂ f,
    ae_integrable_mul_of_memLp_uncurry hm₁ f,
    ae_integrable_mul_of_memLp_uncurry hm₂ f] with z hz hz₁ hz₂ hi₁ hi₂
  change ((S₁ f + S₂ f : Lp ℂ 2 μ) : X → ℂ) z = ∫ x, (K₁ z x + K₂ z x) * (f : X → ℂ) x ∂μ
  rw [hz, Pi.add_apply, hz₁, hz₂, ← integral_add hi₁ hi₂]
  congr 1
  ext x
  ring

/-- Subtraction preserves `HasL2Kernel`. -/
lemma HasL2Kernel.sub {S₁ S₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K₁ K₂ : X → X → ℂ}
    (h₁ : HasL2Kernel S₁ K₁) (h₂ : HasL2Kernel S₂ K₂) :
    HasL2Kernel (S₁ - S₂) (fun z x ↦ K₁ z x - K₂ z x) := by
  have h := h₁.add (h₂.smul (-1))
  simpa [sub_eq_add_neg, neg_one_smul] using h

omit [SigmaFinite μ] in
private lemma inner_star_star_L2 (u v : Lp ℂ 2 μ) :
    ⟪star u, star v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

omit [SigmaFinite μ] in
private noncomputable def l2HilbertBasisStar {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HilbertBasis ι ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i : ι ↦ star (b i))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_star_star_L2, orthonormal_iff_ite.mp b.orthonormal]
      by_cases h : i = j <;> simp [h, eq_comm])
    (by
      refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
      rw [Submodule.mem_orthogonal] at hf
      have hsf : star f = 0 := by
        refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
        rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        have h0 : ⟪star (b i), f⟫_ℂ = 0 := hf _ (Submodule.subset_span ⟨i, rfl⟩)
        have h1 : ⟪star f, b i⟫_ℂ = ⟪star (b i), f⟫_ℂ := by
          simpa using (inner_star_star_L2 (b i) (star f)).symm
        rw [← inner_conj_symm, h1, h0, map_zero]
      have hz : star (0 : Lp ℂ 2 μ) = 0 :=
        Lp.ext <| by
          filter_upwards [Lp.coeFn_star (0 : Lp ℂ 2 μ), Lp.coeFn_zero ℂ 2 μ] with x hx hz
          rw [hx, Pi.star_apply, hz, Pi.zero_apply, star_zero]
      have h := congrArg star hsf
      simpa only [star_star, hz] using h)

omit [SigmaFinite μ] in
private lemma l2HilbertBasisStar_apply {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (i : ι) :
    l2HilbertBasisStar b i = star (b i) := by
  rw [l2HilbertBasisStar, HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma HasL2Kernel.inner_prod_star_eq {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : X → X → ℂ}
    (hS : HasL2Kernel S K) (g f : Lp ℂ 2 μ) :
    ⟪MeasureTheory.Lp.prodMul g (star f), hS.1.toLp (Function.uncurry K)⟫_ℂ = ⟪g, S f⟫_ℂ := by
  have hae : (fun p : X × X ↦
        ⟪(MeasureTheory.Lp.prodMul g (star f) : X × X → ℂ) p,
          (hS.1.toLp (Function.uncurry K) : X × X → ℂ) p⟫_ℂ) =ᵐ[μ.prod μ]
      fun p : X × X ↦ starRingEnd ℂ ((g : X → ℂ) p.1) * (K p.1 p.2 * (f : X → ℂ) p.2) := by
    filter_upwards [MeasureTheory.Lp.coeFn_prodMul g (star f),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star f),
      hS.1.coeFn_toLp] with p hp hstar hK
    dsimp only [Function.comp_apply] at hstar
    rw [hp, hstar, hK, Function.uncurry, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
      map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hint : Integrable
      (fun p : X × X ↦ starRingEnd ℂ ((g : X → ℂ) p.1) * (K p.1 p.2 * (f : X → ℂ) p.2))
      (μ.prod μ) :=
    (L2.integrable_inner (MeasureTheory.Lp.prodMul g (star f))
      (hS.1.toLp (Function.uncurry K))).congr hae
  rw [L2.inner_def, integral_congr_ae hae, MeasureTheory.integral_prod _ hint, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hS.2 f] with z hz
  rw [integral_const_mul, ← hz, RCLike.inner_apply, mul_comm]

omit [SigmaFinite μ] in
private lemma lintegral_sq_eq_eNorm_sq_toLp {K : X → X → ℂ}
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ)) :
    ‖hK.toLp (Function.uncurry K)‖ₑ ^ 2 = ∫⁻ p : X × X, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  apply lintegral_congr_ae
  filter_upwards [hK.coeFn_toLp] with p hp
  rw [hp, Function.uncurry]

/-- For any Hilbert basis of $L^2(X, \mu)$ and an operator $S$ with $L^2$-kernel $K$, the
Hilbert–Schmidt energy equals $\iint \|K(z, x)\|^2\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(z)$. -/
theorem HasL2Kernel.hilbertSchmidtEnergy_eq_lintegral {ι : Type*}
    {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : X → X → ℂ} (hS : HasL2Kernel S K)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    S.hilbertSchmidtEnergy b = ∫⁻ p : X × X, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let K_Lp : Lp ℂ 2 (μ.prod μ) := hS.1.toLp (Function.uncurry K)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum S b b₁,
    ← lintegral_sq_eq_eNorm_sq_toLp hS.1,
    ← (b₁.prod (l2HilbertBasisStar b)).tsum_enorm_sq_inner K_Lp,
    tsum_prod', _root_.tsum_comm]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [HilbertBasis.prod_apply, l2HilbertBasisStar_apply, hS.inner_prod_star_eq (b₁ i) (b j)]

/-- Every integral operator with an $L^2$-kernel on $L^2(X, \mu)$ is Hilbert–Schmidt. -/
theorem HasL2Kernel.isHilbertSchmidt
    {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : X → X → ℂ} (hS : HasL2Kernel S K) :
    IsHilbertSchmidtOp S := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  rw [isHilbertSchmidtOp_iff_hilbertSchmidtEnergy_ne_top S b,
    hS.hilbertSchmidtEnergy_eq_lintegral b, ← lintegral_sq_eq_eNorm_sq_toLp hS.1]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- The squared Hilbert–Schmidt norm of an $L^2$-kernel operator equals the double integral of
$\|K(z, x)\|^2$. -/
theorem HasL2Kernel.sq_hilbertSchmidtNorm_eq_integral
    {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : X → X → ℂ} (hS : HasL2Kernel S K) :
    S.hilbertSchmidtNorm ^ 2 = ∫ p : X × X, ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm S b, hS.hilbertSchmidtEnergy_eq_lintegral b]
  have hconv : (fun p : X × X ↦ ‖K p.1 p.2‖ₑ ^ 2) =
      fun p : X × X ↦ ENNReal.ofReal (‖K p.1 p.2‖ ^ 2) := by
    ext p
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hconv]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p ↦ sq_nonneg _)
    (hS.1.aestronglyMeasurable.norm.pow 2)).symm

/-- Hilbert–Schmidt inner product of two $L^2$-kernel operators expressed as the double kernel
integral $\iint \overline{K_1(z, x)}\,K_2(z, x)\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(z)$. -/
theorem HasL2Kernel.hilbertSchmidtInner_eq_integral
    {S₁ S₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K₁ K₂ : X → X → ℂ}
    (h₁ : HasL2Kernel S₁ K₁) (h₂ : HasL2Kernel S₂ K₂) :
    hilbertSchmidtInnerOp S₁ S₂ =
      ∫ p : X × X, starRingEnd ℂ (K₁ p.1 p.2) * K₂ p.1 p.2 ∂(μ.prod μ) := by
  have hHS₁ := h₁.isHilbertSchmidt
  have hHS₂ := h₂.isHilbertSchmidt
  have hpol := four_mul_hilbertSchmidtInnerOp hHS₁ hHS₂
  have hadd := h₂.add h₁
  have hsub := h₂.sub h₁
  have hsubI := h₂.sub (h₁.smul Complex.I)
  have haddI := h₂.add (h₁.smul Complex.I)
  have hint : ∀ (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (K : X → X → ℂ), HasL2Kernel S K →
      Integrable (fun p : X × X ↦ ((‖K p.1 p.2‖ ^ 2 : ℝ) : ℂ)) (μ.prod μ) :=
    fun _ _ hK ↦ hK.1.norm.integrable_sq.ofReal
  have heq_c : ∀ (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (K : X → X → ℂ), HasL2Kernel S K →
      ((S.hilbertSchmidtNorm : ℂ) ^ 2) =
        ∫ p : X × X, ((‖K p.1 p.2‖ ^ 2 : ℝ) : ℂ) ∂(μ.prod μ) := by
    intro S K hK
    rw [← Complex.ofReal_pow, hK.sq_hilbertSchmidtNorm_eq_integral]
    exact (Complex.ofRealCLM.integral_comp_comm hK.1.norm.integrable_sq).symm
  rw [heq_c _ _ hadd, heq_c _ _ hsub, heq_c _ _ hsubI, heq_c _ _ haddI] at hpol
  have hi1 := hint _ _ hadd
  have hi2 := hint _ _ hsub
  have hi3 := hint _ _ hsubI
  have hi4 := hint _ _ haddI
  have hi12 : Integrable (fun p : X × X ↦
      ((‖K₂ p.1 p.2 + K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
        ((‖K₂ p.1 p.2 - K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ)) (μ.prod μ) := hi1.sub hi2
  have hi123 : Integrable (fun p : X × X ↦
      (((‖K₂ p.1 p.2 + K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
        ((‖K₂ p.1 p.2 - K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ)) -
      Complex.I * ((‖K₂ p.1 p.2 - Complex.I * K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ)) (μ.prod μ) :=
    hi12.sub (hi3.const_mul Complex.I)
  have hcomb :
      (∫ p : X × X, ((‖K₂ p.1 p.2 + K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ) ∂(μ.prod μ)) -
      (∫ p : X × X, ((‖K₂ p.1 p.2 - K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ) ∂(μ.prod μ)) -
      Complex.I * (∫ p : X × X,
        ((‖K₂ p.1 p.2 - Complex.I * K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ) ∂(μ.prod μ)) +
      Complex.I * (∫ p : X × X,
        ((‖K₂ p.1 p.2 + Complex.I * K₁ p.1 p.2‖ ^ 2 : ℝ) : ℂ) ∂(μ.prod μ)) =
      ∫ p : X × X, (4 : ℂ) * (starRingEnd ℂ (K₁ p.1 p.2) * K₂ p.1 p.2) ∂(μ.prod μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2,
      ← integral_sub hi12 (hi3.const_mul Complex.I),
      ← integral_add hi123 (hi4.const_mul Complex.I)]
    congr 1
    ext p
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
      intro z
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    simp only [hsq, map_add, map_sub, map_mul, Complex.conj_I]
    linear_combination
      (2 * starRingEnd ℂ (K₂ p.1 p.2) * K₁ p.1 p.2 -
        2 * starRingEnd ℂ (K₁ p.1 p.2) * K₂ p.1 p.2) * Complex.I_sq
  rw [hcomb, integral_const_mul] at hpol
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hpol

/-- **Mercer / Duflo–Labesse integral kernel trace formula**: If $S_1, S_2 : L^2(X, \mu) \to
L^2(X, \mu)$ have $L^2$-kernels $K_1, K_2$, then $S_1^\dagger \circ S_2$ is trace-class and its
operator trace equals the diagonal integral $\int_X K(x, x)\,\mathrm{d}\mu(x)$ of the composite
kernel $K(x, y) = \int_X \overline{K_1(z, x)}\,K_2(z, y)\,\mathrm{d}\mu(z)$. -/
theorem HasL2Kernel.operatorTrace_adjoint_comp_eq_integral_diagonal
    {S₁ S₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K₁ K₂ : X → X → ℂ}
    (h₁ : HasL2Kernel S₁ K₁) (h₂ : HasL2Kernel S₂ K₂) :
    (ContinuousLinearMap.adjoint S₁ ∘L S₂) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule ∧
    hilbertOperatorTrace (ContinuousLinearMap.adjoint S₁ ∘L S₂) =
      ∫ x, (∫ z, starRingEnd ℂ (K₁ z x) * K₂ z x ∂μ) ∂μ := by
  have hHS₁ := h₁.isHilbertSchmidt
  have hHS₂ := h₂.isHilbertSchmidt
  refine ⟨hHS₁.adjoint.comp_mem_traceClass hHS₂, ?_⟩
  rw [hilbertOperatorTrace_adjoint_comp, h₁.hilbertSchmidtInner_eq_integral h₂]
  have hconj₁ : MemLp (fun p : X × X ↦ starRingEnd ℂ (K₁ p.1 p.2)) 2 (μ.prod μ) :=
    h₁.1.norm.mono'
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable h₁.1.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simp [Function.uncurry])
  have hint_prod : Integrable (fun p : X × X ↦ starRingEnd ℂ (K₁ p.1 p.2) * K₂ p.1 p.2)
      (μ.prod μ) :=
    hconj₁.integrable_mul h₂.1
  exact MeasureTheory.integral_prod_symm (fun p : X × X ↦ starRingEnd ℂ (K₁ p.1 p.2) * K₂ p.1 p.2)
    hint_prod

end MercerKernelTrace

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma memLp_fin2_count (f : Fin 2 → ℂ) :
    MemLp f 2 (Measure.count : Measure (Fin 2)) :=
  MemLp.of_discrete

/-- Concrete witness for the Mercer / Duflo–Labesse integral kernel trace formula on
$L^2(\mathrm{Fin}\,2, \mu_{\mathrm{count}})$ with a nontrivial off-diagonal kernel whose
composite trace equals $5 \neq 0$. -/
private theorem exists_mercer_kernel_trace_witness :
    ∃ (S₁ S₂ : Lp ℂ 2 (Measure.count : Measure (Fin 2)) →L[ℂ]
        Lp ℂ 2 (Measure.count : Measure (Fin 2)))
      (K₁ K₂ : Fin 2 → Fin 2 → ℂ),
      HasL2Kernel S₁ K₁ ∧ HasL2Kernel S₂ K₂ ∧
      hilbertOperatorTrace (ContinuousLinearMap.adjoint S₁ ∘L S₂) = 5 := by
  let μ : Measure (Fin 2) := Measure.count
  let f₀ : Fin 2 → ℂ := fun z ↦ if z = 0 then 1 else 0
  let f₁ : Fin 2 → ℂ := fun x ↦ if x = 0 then 1 else 2
  let v₀ : Lp ℂ 2 μ := (memLp_fin2_count f₀).toLp f₀
  let v₁ : Lp ℂ 2 μ := (memLp_fin2_count f₁).toLp f₁
  let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := InnerProductSpace.rankOne ℂ v₀ v₁
  let K : Fin 2 → Fin 2 → ℂ := fun z x ↦ f₀ z * starRingEnd ℂ (f₁ x)
  have hK : HasL2Kernel S K := by
    refine ⟨MemLp.of_discrete, fun f ↦ ?_⟩
    filter_upwards [Lp.coeFn_smul ⟪v₁, f⟫_ℂ v₀, (memLp_fin2_count f₀).coeFn_toLp] with
      z hz₁ hz₀
    change ((⟪v₁, f⟫_ℂ • v₀ : Lp ℂ 2 μ) : Fin 2 → ℂ) z = ∫ x, K z x * (f : Fin 2 → ℂ) x ∂μ
    rw [hz₁, Pi.smul_apply, smul_eq_mul, hz₀, L2.inner_def]
    have hint : ∫ x, ⟪(v₁ : Fin 2 → ℂ) x, (f : Fin 2 → ℂ) x⟫_ℂ ∂μ =
        ∫ x, starRingEnd ℂ (f₁ x) * (f : Fin 2 → ℂ) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [(memLp_fin2_count f₁).coeFn_toLp] with x hx
      have hxv : (v₁ : Fin 2 → ℂ) x = f₁ x := hx
      rw [hxv, RCLike.inner_apply, mul_comm]
    rw [hint, ← integral_mul_const]
    congr 1
    ext x
    simp only [K]
    ring
  refine ⟨S, S, K, K, hK, hK, ?_⟩
  have htr := (hK.operatorTrace_adjoint_comp_eq_integral_diagonal hK).2
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    simpa using Complex.conj_ofReal (2 : ℝ)
  rw [htr, integral_fintype Integrable.of_finite]
  simp [μ, integral_fintype Integrable.of_finite, Measure.real, Fin.sum_univ_two, K, f₀, f₁, h2]
  norm_num

/-- Negative sharpness witness: a nonzero bounded operator failing `IsTwistedIntertwiner`. -/
private theorem exists_not_isTwistedIntertwiner_witness :
    ∃ (G H : Type) (_ : Group G) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (θ : MulAut G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H),
      ¬ IsTwistedIntertwiner θ ρ A := by
  let θ : MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1)
      invFun := fun g ↦ Multiplicative.ofAdd ((Multiplicative.toAdd g).2,
        (Multiplicative.toAdd g).1)
      left_inv := fun g ↦ by simp
      right_inv := fun g ↦ by simp
      map_mul' := fun x y ↦ by
        rw [← ofAdd_add]
        rfl }
  let ρ : Multiplicative (ZMod 2 × ZMod 2) →* (ℂ ≃ₗᵢ[ℂ] ℂ) :=
    { toFun := fun g ↦
        if (Multiplicative.toAdd g).1 = 0 then LinearIsometryEquiv.refl ℂ ℂ
        else LinearIsometryEquiv.neg ℂ
      map_one' := by
        ext z
        simp
      map_mul' := fun x y ↦ by
        ext z
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
          intro a; fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h01 (Multiplicative.toAdd x).1 with hx | hx <;>
          rcases h01 (Multiplicative.toAdd y).1 with hy | hy
        · simp [toAdd_mul, hx, hy]
        · simp [toAdd_mul, hx, hy]
        · simp [toAdd_mul, hx, hy]
        · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [toAdd_mul, hx, hy, h2] }
  refine ⟨Multiplicative (ZMod 2 × ZMod 2), ℂ, inferInstance, inferInstance, inferInstance,
    θ, ρ, ContinuousLinearMap.id ℂ ℂ, ?_⟩
  rw [isTwistedIntertwiner_iff]
  intro h
  have h1 := h (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) (1 : ℂ)
  simp [θ, ρ] at h1
  norm_num at h1

end Witnesses

end PaperLib.RepresentationTheory.TwistedTrace
