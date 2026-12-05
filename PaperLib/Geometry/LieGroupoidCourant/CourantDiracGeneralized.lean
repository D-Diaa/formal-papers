module

public import PaperLib.Geometry.Complex.GeneralizedComplex.Manifold
public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Flat

import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Dual

/-!
# Smooth Courant Algebroids and Ševera's Classification of Exact Courant Algebroids

This module develops general smooth vector-bundle Courant algebroids, the standard `H`-twisted
Courant algebroids on `TM ⊕ T^*M`, `B`-field gauge equivalences, and Ševera's third de Rham
cohomology classification under standard Lean axioms:

1. **General smooth Courant algebroids and derived identities**:
   `Manifold.CourantAlgebroid` on an arbitrary smooth vector bundle `V → M`, section pairing and
   anchor derivations (`sectionPairing`, `anchorField`, `anchorDeriv`), left `C^∞(M)`-Leibniz rule
   (`bracket_smul_left`), anchor bracket homomorphism (`anchor_bracket`), differential-lift rules
   (`diffLift_mul`, `bracket_diffLift_right`, `bracket_diffLift_left`, `anchor_diffLift`), and
   orthogonal equivalences (`CourantAlgebroid.Equiv`).
2. **Standard `H`-twisted Courant algebroids and `B`-field gauge**:
   neutral fiber pairing `courantFiberPairing`, section equivalence
   `generalizedTangentSectionEquiv`, `CourantAlgebroid.standardTwisted` and `standardUntwisted`,
   and the `B`-field gauge equivalence `bFieldCourantEquiv`.
3. **Exact Courant algebroids and Ševera `[H] ∈ H^3_{dR}(M)` classification**:
   coadjoint anchor `coanchor` and `coanchorOneForm`, exactness `CourantAlgebroid.IsExact`
   (`isExact_standardTwisted`), smooth isotropic splittings (`IsotropicSplitting`, `ofTwoForm`,
   `twoForm`, `severaThreeForm`, `severaClass`, `severaClass_eq`), and Ševera's classification
   theorem `nonempty_equiv_standardTwisted_iff`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set VectorField
open scoped ContDiff Manifold Topology

namespace Manifold

open PaperLib TauCeti

/-! ### 1. General & Exact Smooth Courant Algebroids and Ševera `H`-Flux Classification -/

section BundlePairingHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {V₁ V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]

/-- Smooth evaluation of a bilinear bundle morphism `β : V₁ → V₂ → ℝ` on two smooth sections,
producing a smooth real-valued function on `M`. -/
def bundleBilinEval
    (β : Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] ℝ, fun x ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] ℝ⟯)
    (e₁ : Cₛ^∞⟮I; F₁, V₁⟯) (e₂ : Cₛ^∞⟮I; F₂, V₂⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ β x (e₁ x) (e₂ x), fun x ↦ by
    have h₁ : ContMDiffAt I (I.prod 𝓘(ℝ, F₂ →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F₂ →L[ℝ] ℝ) (E := fun z ↦ V₂ z →L[ℝ] Trivial M ℝ z) y
          (β y (e₁ y))) x :=
      (β.contMDiff x).clm_bundle_apply (e₁.contMDiff x)
    have h₂ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) y (β y (e₁ y) (e₂ y))) x :=
      h₁.clm_bundle_apply (e₂.contMDiff x)
    simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp h₂).2⟩

/-- Pointwise formula for `bundleBilinEval`. -/
@[simp, grind =] theorem bundleBilinEval_apply
    (β : Cₛ^∞⟮I; F₁ →L[ℝ] F₂ →L[ℝ] ℝ, fun x ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] ℝ⟯)
    (e₁ : Cₛ^∞⟮I; F₁, V₁⟯) (e₂ : Cₛ^∞⟮I; F₂, V₂⟯) (x : M) :
    bundleBilinEval β e₁ e₂ x = β x (e₁ x) (e₂ x) := by rfl

end BundlePairingHelpers

section CourantAlgebroidDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A smooth Courant algebroid over a `C^∞` real manifold `M` with underlying vector bundle `V`:
a fiberwise symmetric nondegenerate bilinear pairing `⟨·, ·⟩`, a smooth bundle anchor
`ρ : V → TM`, a differential lift `D : C^∞(M) → Γ(V)`, and an `ℝ`-bilinear Dorfman bracket
`⟦·, ·⟧` satisfying the left-Leibniz Jacobi identity, right `C^∞(M)`-Leibniz rule, symmetric part
`⟦e₁, e₂⟧ + ⟦e₂, e₁⟧ = D⟨e₁, e₂⟩`, and metric invariance along the anchor. -/
@[ext]
structure CourantAlgebroid where
  /-- Fiberwise continuous bilinear pairing `⟨·, ·⟩` on `V`. -/
  pairing : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ⟯
  /-- Symmetry `⟨u, v⟩ = ⟨v, u⟩` of the fiberwise pairing. -/
  pairing_symm (x : M) (u v : V x) : pairing x u v = pairing x v u
  /-- Fiberwise nondegeneracy of the pairing. -/
  pairing_nondegenerate (x : M) (u : V x) : (∀ v : V x, pairing x u v = 0) → u = 0
  /-- Smooth bundle anchor `ρ : V → TM`. -/
  anchor : Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯
  /-- Differential lift `D : C^∞(M) →ₗ[ℝ] Γ(V)`. -/
  diffLift : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯
  /-- Adjoint characterization `⟨D f, e⟩(x) = df_x(ρ(e(x)))` of `diffLift`. -/
  pairing_diffLift_apply (f : C^∞⟮I, M; ℝ⟯) (e : Cₛ^∞⟮I; F, V⟯) (x : M) :
    pairing x (diffLift f x) (e x) = mvfderiv I f x (anchor x (e x))
  /-- Dorfman bracket `⟦·, ·⟧` on smooth sections of `V`. -/
  bracket : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯
  /-- Left-Leibniz Jacobi identity `⟦e₁, ⟦e₂, e₃⟧⟧ = ⟦⟦e₁, e₂⟧, e₃⟧ + ⟦e₂, ⟦e₁, e₃⟧⟧`. -/
  bracket_bracket (e₁ e₂ e₃ : Cₛ^∞⟮I; F, V⟯) :
    bracket e₁ (bracket e₂ e₃) = bracket (bracket e₁ e₂) e₃ + bracket e₂ (bracket e₁ e₃)
  /-- Right `C^∞(M)`-Leibniz rule `⟦e₁, f • e₂⟧ = f • ⟦e₁, e₂⟧ + (ρ(e₁) f) • e₂`. -/
  bracket_smul_right_apply (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    bracket e₁ (f • e₂) x = f x • bracket e₁ e₂ x + mvfderiv I f x (anchor x (e₁ x)) • e₂ x
  /-- Symmetric part `⟦e₁, e₂⟧ + ⟦e₂, e₁⟧ = D⟨e₁, e₂⟩` of the Dorfman bracket. -/
  bracket_add_swap (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) :
    bracket e₁ e₂ + bracket e₂ e₁ = diffLift (bundleBilinEval pairing e₁ e₂)
  /-- Metric invariance `ρ(e₁)⟨e₂, e₃⟩ = ⟨⟦e₁, e₂⟧, e₃⟩ + ⟨e₂, ⟦e₁, e₃⟧⟩`. -/
  metric_invariance_apply (e₁ e₂ e₃ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    mvfderiv I (bundleBilinEval pairing e₂ e₃) x (anchor x (e₁ x)) =
      pairing x (bracket e₁ e₂ x) (e₃ x) + pairing x (e₂ x) (bracket e₁ e₃ x)

end CourantAlgebroidDef

namespace CourantAlgebroid

section DerivedIdentities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (C : CourantAlgebroid I F V)

/-- Induced `C^∞(M)`-bilinear pairing on smooth sections of `V`. -/
def sectionPairing : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯ (bundleBilinEval C.pairing)
    (fun e₁ e₂ e₃ ↦ by ext x; simp)
    (fun f e₁ e₂ ↦ by ext x; simp [smul_eq_mul])
    (fun e₁ e₂ e₃ ↦ by ext x; simp)
    (fun f e₁ e₂ ↦ by ext x; simp [smul_eq_mul])

/-- Pointwise evaluation of `sectionPairing`. -/
@[simp, grind =] theorem sectionPairing_apply (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    C.sectionPairing e₁ e₂ x = C.pairing x (e₁ x) (e₂ x) := by rfl

/-- Symmetry of `sectionPairing`. -/
theorem sectionPairing_symm (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) :
    C.sectionPairing e₁ e₂ = C.sectionPairing e₂ e₁ := by
  ext x; exact C.pairing_symm x (e₁ x) (e₂ x)

/-- Smooth vector field `ρ(e)` induced by applying the anchor to a section `e`. -/
def anchorField : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun e := ⟨fun x ↦ C.anchor x (e x), C.anchor.contMDiff.clm_bundle_apply e.contMDiff⟩
  map_add' e₁ e₂ := by ext x; simp
  map_smul' f e := by ext x; simp

/-- Pointwise evaluation of `anchorField`. -/
@[simp, grind =] theorem anchorField_apply (e : Cₛ^∞⟮I; F, V⟯) (x : M) :
    C.anchorField e x = C.anchor x (e x) := by rfl

/-- Directional derivative `ρ(e)(f)` of `f : C^∞(M)` along the anchor of `e`. -/
def anchorDeriv (e : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ mvfderiv I f x (C.anchor x (e x)),
    contMDiffOn_univ.1 <| f.contMDiff.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
      (C.anchorField e).contMDiff.contMDiffOn (by simp)⟩

/-- Pointwise formula for `anchorDeriv`. -/
@[simp, grind =] theorem anchorDeriv_apply (e : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    C.anchorDeriv e f x = mvfderiv I f x (C.anchor x (e x)) := by rfl

/-- Agreement of `anchorDeriv` with `vectorFieldDerivation` along `anchorField`. -/
theorem anchorDeriv_eq_vectorFieldDerivation (e : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    C.anchorDeriv e f = vectorFieldDerivation (C.anchorField e) f := by
  ext x
  rw [anchorDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply, anchorField_apply]

/-- Product rule for `anchorDeriv` in the function argument. -/
theorem anchorDeriv_mul (e : Cₛ^∞⟮I; F, V⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    C.anchorDeriv e (f * g) = f * C.anchorDeriv e g + C.anchorDeriv e f * g := by
  simp only [anchorDeriv_eq_vectorFieldDerivation, Derivation.leibniz, smul_eq_mul, mul_comm]

/-- Section-level adjoint identity `⟨D f, e⟩ = ρ(e)(f)`. -/
@[simp] theorem pairing_diffLift (f : C^∞⟮I, M; ℝ⟯) (e : Cₛ^∞⟮I; F, V⟯) :
    C.sectionPairing (C.diffLift f) e = C.anchorDeriv e f := by
  ext x; exact C.pairing_diffLift_apply f e x

/-- Right-hand adjoint identity `⟨e, D f⟩ = ρ(e)(f)`. -/
@[simp] theorem pairing_diffLift_right (e : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    C.sectionPairing e (C.diffLift f) = C.anchorDeriv e f := by
  rw [C.sectionPairing_symm, C.pairing_diffLift]

/-- Right `C^∞(M)`-Leibniz rule at the section level. -/
theorem bracket_smul_right (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    C.bracket e₁ (f • e₂) = f • C.bracket e₁ e₂ + C.anchorDeriv e₁ f • e₂ := by
  ext x; simp [C.bracket_smul_right_apply]

/-- Symmetric-part identity `⟦e₁, e₂⟧ + ⟦e₂, e₁⟧ = D⟨e₁, e₂⟩` in terms of `sectionPairing`. -/
theorem bracket_add_swap_sectionPairing (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) :
    C.bracket e₁ e₂ + C.bracket e₂ e₁ = C.diffLift (C.sectionPairing e₁ e₂) :=
  C.bracket_add_swap e₁ e₂

/-- Metric invariance `ρ(e₁)⟨e₂, e₃⟩ = ⟨⟦e₁, e₂⟧, e₃⟩ + ⟨e₂, ⟦e₁, e₃⟧⟩` on sections. -/
theorem metric_invariance (e₁ e₂ e₃ : Cₛ^∞⟮I; F, V⟯) :
    C.anchorDeriv e₁ (C.sectionPairing e₂ e₃) =
      C.sectionPairing (C.bracket e₁ e₂) e₃ + C.sectionPairing e₂ (C.bracket e₁ e₃) := by
  ext x
  have hpair : C.sectionPairing e₂ e₃ = bundleBilinEval C.pairing e₂ e₃ := by ext y; rfl
  rw [hpair, anchorDeriv_apply, ContMDiffMap.coe_add, Pi.add_apply, sectionPairing_apply,
    sectionPairing_apply]
  exact C.metric_invariance_apply e₁ e₂ e₃ x

section Separation

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- Two smooth sections of `V` coincide whenever their pairings with all smooth sections agree. -/
theorem section_eq_of_forall_sectionPairing_eq {e₁ e₂ : Cₛ^∞⟮I; F, V⟯}
    (h : ∀ c : Cₛ^∞⟮I; F, V⟯, C.sectionPairing e₁ c = C.sectionPairing e₂ c) : e₁ = e₂ := by
  ext x; rw [← sub_eq_zero]
  refine C.pairing_nondegenerate x (e₁ x - e₂ x) fun w ↦ ?_
  obtain ⟨c, hc, hcx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
  simpa [sub_eq_zero, hcx] using congr($(h ⟨c, hc⟩) x)

/-- Leibniz rule `D(f * g) = f • D g + g • D f` for `diffLift`, derived unconditionally from
`pairing_diffLift` and fiberwise nondegeneracy. -/
theorem diffLift_mul (f g : C^∞⟮I, M; ℝ⟯) :
    C.diffLift (f * g) = f • C.diffLift g + g • C.diffLift f := by
  refine C.section_eq_of_forall_sectionPairing_eq fun c ↦ ?_
  ext x
  simp only [pairing_diffLift, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    anchorDeriv_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, smul_eq_mul, Pi.add_apply,
    Pi.mul_apply]
  ring

/-- Left `C^∞(M)`-Leibniz rule `⟦f • e₁, e₂⟧ = f • ⟦e₁, e₂⟧ - (ρ(e₂) f) • e₁ + ⟨e₁, e₂⟩ • D f`,
derived unconditionally from the Courant axioms. -/
theorem bracket_smul_left (f : C^∞⟮I, M; ℝ⟯) (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) :
    C.bracket (f • e₁) e₂ =
      f • C.bracket e₁ e₂ - C.anchorDeriv e₂ f • e₁ + C.sectionPairing e₁ e₂ • C.diffLift f := by
  have hswap1 := eq_sub_of_add_eq (C.bracket_add_swap_sectionPairing (f • e₁) e₂)
  have hswap2 := eq_sub_of_add_eq (C.bracket_add_swap_sectionPairing e₁ e₂)
  rw [hswap1, map_smul, LinearMap.smul_apply, smul_eq_mul, C.diffLift_mul,
    C.bracket_smul_right, hswap2]
  module

/-- Anchor derivation homomorphism `ρ(⟦e₁, e₂⟧) f = ρ(e₁)(ρ(e₂) f) - ρ(e₂)(ρ(e₁) f)`, derived
unconditionally from the left-Leibniz Jacobi identity and right Leibniz rule. -/
theorem anchorDeriv_bracket (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    C.anchorDeriv (C.bracket e₁ e₂) f =
      C.anchorDeriv e₁ (C.anchorDeriv e₂ f) - C.anchorDeriv e₂ (C.anchorDeriv e₁ f) := by
  have key (c : Cₛ^∞⟮I; F, V⟯) :
      (C.anchorDeriv (C.bracket e₁ e₂) f -
        (C.anchorDeriv e₁ (C.anchorDeriv e₂ f) - C.anchorDeriv e₂ (C.anchorDeriv e₁ f))) • c =
        0 := by
    have h := C.bracket_bracket e₁ e₂ (f • c)
    simp only [C.bracket_smul_right, map_add] at h
    linear_combination (norm := module) -h + f • C.bracket_bracket e₁ e₂ c
  rw [← sub_eq_zero]; ext x
  rcases subsingleton_or_nontrivial (V x) with hV | hV
  · have h0 (v : V x) : v = 0 := Subsingleton.elim v 0
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.zero_apply,
      anchorDeriv_apply, h0 (e₁ x), h0 (e₂ x), h0 (C.bracket e₁ e₂ x), map_zero, sub_self]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V x)
    obtain ⟨c, hc, hcx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
    have h := congr($(key ⟨c, hc⟩) x)
    rw [ContMDiffSection.smul_apply] at h
    exact (smul_eq_zero.1 h).resolve_right (by simpa [hcx] using hv)

/-- Anchor bracket homomorphism `ρ(⟦e₁, e₂⟧) = [ρ(e₁), ρ(e₂)]`, derived unconditionally from the
Courant algebroid axioms. -/
theorem anchor_bracket (e₁ e₂ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    C.anchor x (C.bracket e₁ e₂ x) = mlieBracket I (C.anchorField e₁) (C.anchorField e₂) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  refine tangentToPointDerivation_injective x (Derivation.ext fun (f : C^∞⟮I, M; ℝ⟯) ↦ ?_)
  refine (tangentToPointDerivation_apply x _ f).trans <| Eq.trans ?_
    (tangentToPointDerivation_apply x _ f).symm
  rw [_root_.mvfderiv_mlieBracket f.contMDiff.contMDiffAt (by simp)
      ((C.anchorField e₁).contMDiff.mdifferentiableAt (by simp))
      ((C.anchorField e₂).contMDiff.mdifferentiableAt (by simp))]
  have hx := congr($(C.anchorDeriv_bracket e₁ e₂ f) x)
  rw [anchorDeriv_apply, ContMDiffMap.coe_sub, Pi.sub_apply] at hx; exact hx

/-- Right bracket with a differential lift: `⟦e, D f⟧ = D(ρ(e) f)`. -/
@[simp] theorem bracket_diffLift_right (e : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    C.bracket e (C.diffLift f) = C.diffLift (C.anchorDeriv e f) := by
  refine C.section_eq_of_forall_sectionPairing_eq fun c ↦ ?_
  have hm := C.metric_invariance e (C.diffLift f) c
  rw [C.pairing_diffLift, C.pairing_diffLift, C.anchorDeriv_bracket] at hm
  rw [C.pairing_diffLift]; linear_combination -hm

/-- Left bracket with a differential lift vanishes identically: `⟦D f, e⟧ = 0`. -/
@[simp] theorem bracket_diffLift_left (f : C^∞⟮I, M; ℝ⟯) (e : Cₛ^∞⟮I; F, V⟯) :
    C.bracket (C.diffLift f) e = 0 := by
  have h := C.bracket_add_swap_sectionPairing (C.diffLift f) e
  rw [C.bracket_diffLift_right, C.pairing_diffLift] at h; exact add_eq_right.mp h

/-- Anchor derivation along `D f` vanishes identically: `ρ(D f) g = 0`. -/
@[simp] theorem anchorDeriv_diffLift (f g : C^∞⟮I, M; ℝ⟯) :
    C.anchorDeriv (C.diffLift f) g = 0 := by
  ext x
  rcases subsingleton_or_nontrivial (V x) with hV | hV
  · rw [anchorDeriv_apply, Subsingleton.elim (C.diffLift f x) 0, map_zero, map_zero,
      ContMDiffMap.coe_zero, Pi.zero_apply]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V x)
    obtain ⟨c, hc, hcx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ v
    have h := C.bracket_smul_right (C.diffLift f) ⟨c, hc⟩ g
    rw [C.bracket_diffLift_left, C.bracket_diffLift_left, smul_zero, zero_add] at h
    have hx := congr($h.symm x); rw [ContMDiffSection.smul_apply] at hx
    exact (smul_eq_zero.1 hx).resolve_right (by simpa [hcx] using hv)

/-- Chain-complex property `ρ ∘ D = 0`: the anchor vanishes on every differential lift `D f`. -/
@[simp] theorem anchor_diffLift (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    C.anchor x (C.diffLift f x) = 0 := by
  refine tangentToPointDerivation_injective x (Derivation.ext fun (g : C^∞⟮I, M; ℝ⟯) ↦ ?_)
  refine (tangentToPointDerivation_apply x _ g).trans <| Eq.trans ?_
    (tangentToPointDerivation_apply x _ g).symm
  have hx := congr($(C.anchorDeriv_diffLift f g) x)
  rw [anchorDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx
  rw [hx, map_zero]

/-- Section-level chain-complex identity `anchorField (D f) = 0`. -/
@[simp] theorem anchorField_diffLift (f : C^∞⟮I, M; ℝ⟯) :
    C.anchorField (C.diffLift f) = 0 := by ext x; exact C.anchor_diffLift f x

end Separation

end DerivedIdentities

/-! ### Courant Algebroid Equivalences -/

section Equiv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {V₁ V₂ V₃ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]

/-- An orthogonal equivalence between two smooth Courant algebroids over the identity on `M`:
mutually inverse smooth bundle morphisms preserving the symmetric pairing, anchor, and Dorfman
bracket. -/
structure Equiv (C₁ : CourantAlgebroid I F₁ V₁) (C₂ : CourantAlgebroid I F₂ V₂) where
  /-- Forward smooth bundle morphism `V₁ → V₂`. -/
  toBundleHom : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ V₁ x →L[ℝ] V₂ x⟯
  /-- Inverse smooth bundle morphism `V₂ → V₁`. -/
  invBundleHom : Cₛ^∞⟮I; F₂ →L[ℝ] F₁, fun x ↦ V₂ x →L[ℝ] V₁ x⟯
  /-- Pointwise left inverse law. -/
  left_inv (x : M) (u : V₁ x) : invBundleHom x (toBundleHom x u) = u
  /-- Pointwise right inverse law. -/
  right_inv (x : M) (v : V₂ x) : toBundleHom x (invBundleHom x v) = v
  /-- Preservation of the fiberwise symmetric pairing. -/
  map_pairing (x : M) (u v : V₁ x) :
    C₂.pairing x (toBundleHom x u) (toBundleHom x v) = C₁.pairing x u v
  /-- Compatibility with the anchor maps. -/
  anchor_comp (x : M) (u : V₁ x) : C₂.anchor x (toBundleHom x u) = C₁.anchor x u
  /-- Compatibility with the Dorfman brackets on smooth sections. -/
  map_bracket_apply (e₁ e₂ : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    toBundleHom x (C₁.bracket e₁ e₂ x) =
      C₂.bracket ⟨fun y ↦ toBundleHom y (e₁ y), toBundleHom.contMDiff.clm_bundle_apply e₁.contMDiff⟩
        ⟨fun y ↦ toBundleHom y (e₂ y), toBundleHom.contMDiff.clm_bundle_apply e₂.contMDiff⟩ x

namespace Equiv

/-- Forward `C^∞(M)`-linear equivalence on smooth sections induced by a Courant equivalence. -/
def sectionEquiv {C₁ : CourantAlgebroid I F₁ V₁} {C₂ : CourantAlgebroid I F₂ V₂}
    (Φ : C₁.Equiv C₂) : Cₛ^∞⟮I; F₁, V₁⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F₂, V₂⟯ where
  toFun e := ⟨fun x ↦ Φ.toBundleHom x (e x), Φ.toBundleHom.contMDiff.clm_bundle_apply e.contMDiff⟩
  invFun e := ⟨fun x ↦ Φ.invBundleHom x (e x),
    Φ.invBundleHom.contMDiff.clm_bundle_apply e.contMDiff⟩
  left_inv e := by ext x; exact Φ.left_inv x (e x)
  right_inv e := by ext x; exact Φ.right_inv x (e x)
  map_add' e₁ e₂ := by ext x; simp
  map_smul' f e := by ext x; simp

/-- Pointwise evaluation of `sectionEquiv`. -/
@[simp, grind =] theorem sectionEquiv_apply {C₁ : CourantAlgebroid I F₁ V₁}
    {C₂ : CourantAlgebroid I F₂ V₂} (Φ : C₁.Equiv C₂) (e : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    Φ.sectionEquiv e x = Φ.toBundleHom x (e x) := by rfl

/-- Pointwise evaluation of `sectionEquiv.symm`. -/
@[simp, grind =] theorem sectionEquiv_symm_apply {C₁ : CourantAlgebroid I F₁ V₁}
    {C₂ : CourantAlgebroid I F₂ V₂} (Φ : C₁.Equiv C₂) (e : Cₛ^∞⟮I; F₂, V₂⟯) (x : M) :
    Φ.sectionEquiv.symm e x = Φ.invBundleHom x (e x) := by rfl

/-- Section-level Dorfman bracket preservation under a Courant equivalence. -/
theorem map_bracket {C₁ : CourantAlgebroid I F₁ V₁} {C₂ : CourantAlgebroid I F₂ V₂}
    (Φ : C₁.Equiv C₂) (e₁ e₂ : Cₛ^∞⟮I; F₁, V₁⟯) :
    Φ.sectionEquiv (C₁.bracket e₁ e₂) =
      C₂.bracket (Φ.sectionEquiv e₁) (Φ.sectionEquiv e₂) := by
  ext x; exact Φ.map_bracket_apply e₁ e₂ x

/-- Identity Courant algebroid equivalence. -/
def refl [FiniteDimensional ℝ F₁] (C : CourantAlgebroid I F₁ V₁) : C.Equiv C :=
  let idH : Cₛ^∞⟮I; F₁ →L[ℝ] F₁, fun x ↦ V₁ x →L[ℝ] V₁ x⟯ :=
    ⟨fun x ↦ ContinuousLinearMap.id ℝ (V₁ x), (TauCeti.contMDiff_hom_bundle_iff _).mpr contMDiff_id⟩
  ⟨idH, idH, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_toBundleHom [FiniteDimensional ℝ F₁] (C : CourantAlgebroid I F₁ V₁)
    (x : M) : (refl C).toBundleHom x = ContinuousLinearMap.id ℝ (V₁ x) := by rfl

@[simp, grind =] theorem refl_invBundleHom [FiniteDimensional ℝ F₁] (C : CourantAlgebroid I F₁ V₁)
    (x : M) : (refl C).invBundleHom x = ContinuousLinearMap.id ℝ (V₁ x) := by rfl

/-- Symmetric inverse of a Courant algebroid equivalence. -/
def symm {C₁ : CourantAlgebroid I F₁ V₁} {C₂ : CourantAlgebroid I F₂ V₂}
    (Φ : C₁.Equiv C₂) : C₂.Equiv C₁ where
  toBundleHom := Φ.invBundleHom
  invBundleHom := Φ.toBundleHom
  left_inv := Φ.right_inv
  right_inv := Φ.left_inv
  map_pairing x u v := by
    simpa [Φ.right_inv] using (Φ.map_pairing x (Φ.invBundleHom x u) (Φ.invBundleHom x v)).symm
  anchor_comp x u := by
    simpa [Φ.right_inv] using (Φ.anchor_comp x (Φ.invBundleHom x u)).symm
  map_bracket_apply e₁ e₂ x := by
    change Φ.sectionEquiv.symm (C₂.bracket e₁ e₂) x =
      C₁.bracket (Φ.sectionEquiv.symm e₁) (Φ.sectionEquiv.symm e₂) x
    have h : C₁.bracket (Φ.sectionEquiv.symm e₁) (Φ.sectionEquiv.symm e₂) =
        Φ.sectionEquiv.symm (C₂.bracket e₁ e₂) :=
      Φ.sectionEquiv.injective <| by simp [Φ.map_bracket]
    exact congr($h x).symm

@[simp, grind =] theorem symm_toBundleHom {C₁ : CourantAlgebroid I F₁ V₁}
    {C₂ : CourantAlgebroid I F₂ V₂} (Φ : C₁.Equiv C₂) :
    Φ.symm.toBundleHom = Φ.invBundleHom := by rfl

@[simp, grind =] theorem symm_invBundleHom {C₁ : CourantAlgebroid I F₁ V₁}
    {C₂ : CourantAlgebroid I F₂ V₂} (Φ : C₁.Equiv C₂) :
    Φ.symm.invBundleHom = Φ.toBundleHom := by rfl

/-- Composition of Courant algebroid equivalences. -/
def trans {C₁ : CourantAlgebroid I F₁ V₁} {C₂ : CourantAlgebroid I F₂ V₂}
    {C₃ : CourantAlgebroid I F₃ V₃} (Φ : C₁.Equiv C₂) (Ψ : C₂.Equiv C₃) : C₁.Equiv C₃ where
  toBundleHom := Ψ.toBundleHom.clmComp Φ.toBundleHom
  invBundleHom := Φ.invBundleHom.clmComp Ψ.invBundleHom
  left_inv x u := by simp [Ψ.left_inv, Φ.left_inv]
  right_inv x w := by simp [Φ.right_inv, Ψ.right_inv]
  map_pairing x u v := by simp [Ψ.map_pairing, Φ.map_pairing]
  anchor_comp x u := by simp [Ψ.anchor_comp, Φ.anchor_comp]
  map_bracket_apply e₁ e₂ x := by
    have h₁ : (⟨fun y ↦ (Ψ.toBundleHom.clmComp Φ.toBundleHom) y (e₁ y),
        (Ψ.toBundleHom.clmComp Φ.toBundleHom).contMDiff.clm_bundle_apply e₁.contMDiff⟩ :
        Cₛ^∞⟮I; F₃, V₃⟯) = Ψ.sectionEquiv (Φ.sectionEquiv e₁) := by ext y; simp
    have h₂ : (⟨fun y ↦ (Ψ.toBundleHom.clmComp Φ.toBundleHom) y (e₂ y),
        (Ψ.toBundleHom.clmComp Φ.toBundleHom).contMDiff.clm_bundle_apply e₂.contMDiff⟩ :
        Cₛ^∞⟮I; F₃, V₃⟯) = Ψ.sectionEquiv (Φ.sectionEquiv e₂) := by ext y; simp
    rw [h₁, h₂, ← Ψ.map_bracket, ← Φ.map_bracket]; simp

@[simp, grind =] theorem trans_toBundleHom {C₁ : CourantAlgebroid I F₁ V₁}
    {C₂ : CourantAlgebroid I F₂ V₂} {C₃ : CourantAlgebroid I F₃ V₃}
    (Φ : C₁.Equiv C₂) (Ψ : C₂.Equiv C₃) :
    (Φ.trans Ψ).toBundleHom = Ψ.toBundleHom.clmComp Φ.toBundleHom := by rfl

@[simp, grind =] theorem trans_invBundleHom {C₁ : CourantAlgebroid I F₁ V₁}
    {C₂ : CourantAlgebroid I F₂ V₂} {C₃ : CourantAlgebroid I F₃ V₃}
    (Φ : C₁.Equiv C₂) (Ψ : C₂.Equiv C₃) :
    (Φ.trans Ψ).invBundleHom = Φ.invBundleHom.clmComp Ψ.invBundleHom := by rfl

end Equiv

end Equiv

end CourantAlgebroid

/-! ### Standard `H`-Twisted Courant Algebroid and `B`-Field Gauge Equivalence -/

section StandardGeneralizedTangent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

-- Local topological and normed-space instances on duals of `GeneralizedTangentFiber`.
local instance instIsTopologicalAddGroupGenTangentDual (x : M) :
    IsTopologicalAddGroup (GeneralizedTangentFiber I M x →L[ℝ] ℝ) := inferInstance

local instance instContinuousSMulGenTangentDual (x : M) :
    ContinuousSMul ℝ (GeneralizedTangentFiber I M x →L[ℝ] ℝ) := inferInstance

/-- Local seminormed group instance on model generalized tangent duals. -/
local instance instSeminormedAddCommGroupModelGenDual :
    SeminormedAddCommGroup ((E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

/-- Local normed space instance on model generalized tangent duals. -/
local instance instNormedSpaceModelGenDual :
    NormedSpace ℝ ((E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Local normed group instance on model generalized tangent bilinear forms. -/
local instance instNormedAddCommGroupModelGenBilin :
    NormedAddCommGroup ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Local normed space instance on model generalized tangent bilinear forms. -/
local instance instNormedSpaceModelGenBilin :
    NormedSpace ℝ ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

section FiniteDimFiber

variable [FiniteDimensional ℝ E]

/-- Pointwise neutral symmetric bilinear pairing on `GeneralizedTangentFiber I M x`:
`⟨(v, α), (w, β)⟩ = α(w) + β(v)`. -/
def courantFiberPairing (x : M) :
    GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun (u v : GeneralizedTangentFiber I M x) ↦ u.2 v.1 + v.2 u.1)
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [mul_add])).toContinuousBilinearMap

/-- Pointwise evaluation formula for `courantFiberPairing`. -/
@[simp, grind =] theorem courantFiberPairing_apply (x : M)
    (u v : GeneralizedTangentFiber I M x) :
    courantFiberPairing x u v = u.2 v.1 + v.2 u.1 := by
  change (LinearMap.mk₂ ℝ _ _ _ _ _).toContinuousBilinearMap u v = _
  rw [LinearMap.toContinuousBilinearMap_apply]; rfl

/-- Symmetry of `courantFiberPairing`. -/
theorem courantFiberPairing_symm (x : M) (u v : GeneralizedTangentFiber I M x) :
    courantFiberPairing x u v = courantFiberPairing x v u := by
  simp [add_comm]

/-- Nondegeneracy of `courantFiberPairing` at each `x : M`. -/
theorem courantFiberPairing_nondegenerate (x : M) (u : GeneralizedTangentFiber I M x)
    (hu : ∀ v : GeneralizedTangentFiber I M x, courantFiberPairing x u v = 0) : u = 0 := by
  have hnd : (u.1, u.2.toLinearMap) = 0 :=
    PaperLib.nondegenerate_generalizedPairing (V := TangentSpace I x).1
      (u.1, u.2.toLinearMap) fun w ↦ by
        have hw := hu (w.1, w.2.toContinuousLinearMap)
        simpa [courantFiberPairing_apply, PaperLib.generalizedPairing_apply] using hw
  have h1 : u.1 = 0 := congrArg Prod.fst hnd
  have h2 : u.2.toLinearMap = 0 := congrArg Prod.snd hnd
  exact Prod.ext h1 (ContinuousLinearMap.ext fun w ↦ congr($h2 w))

end FiniteDimFiber

section SmoothManifold

variable [IsManifold I ∞ M]

private def genTangentSndSection (s : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, CotangentFiber I M⟯ :=
  ⟨fun x ↦ (s x).2, fun x ↦ ((Bundle.contMDiffAt_totalSpace_prod_iff
    (E₁ := TangentSpace I) (E₂ := CotangentFiber I M)).mp (s.contMDiff x)).2⟩

@[simp] private theorem genTangentSndSection_apply
    (s : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) (x : M) :
    genTangentSndSection s x = (s x).2 := rfl

private def genTangentPairSection (e : GeneralizedTangentSection I M) :
    Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯ :=
  ⟨fun x ↦ (e.1 x, SmoothForm.degreeOneEquiv e.2 x), fun x ↦
    (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mpr
      ⟨e.1.contMDiff x, (SmoothForm.degreeOneEquiv e.2).contMDiff x⟩⟩

@[simp] private theorem genTangentPairSection_apply (e : GeneralizedTangentSection I M) (x : M) :
    genTangentPairSection e x = (e.1 x, SmoothForm.degreeOneEquiv e.2 x) := rfl

/-- Canonical `C^∞(M)`-linear isomorphism between smooth bundle sections of
`GeneralizedTangentFiber I M` and pairs `(X, α) : GeneralizedTangentSection I M`. -/
def generalizedTangentSectionEquiv :
    Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯]
      GeneralizedTangentSection I M where
  toFun s :=
    (⟨fun x ↦ (s x).1, fun x ↦ ((Bundle.contMDiffAt_totalSpace_prod_iff
        (E₁ := TangentSpace I) (E₂ := CotangentFiber I M)).mp (s.contMDiff x)).1⟩,
     SmoothForm.degreeOneContMDiffLinearEquiv.symm (genTangentSndSection s))
  invFun := genTangentPairSection
  left_inv s := ContMDiffSection.ext fun x ↦ Prod.ext rfl <| by
    change SmoothForm.degreeOneEquiv
      (SmoothForm.degreeOneContMDiffLinearEquiv.symm (genTangentSndSection s)) x = (s x).2
    rw [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply, LinearEquiv.apply_symm_apply]; rfl
  right_inv e := Prod.ext (by ext x; rfl) <| by
    change SmoothForm.degreeOneContMDiffLinearEquiv.symm
      (genTangentSndSection (genTangentPairSection e)) = e.2
    rw [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply]
    have hsec : genTangentSndSection (genTangentPairSection e) =
        SmoothForm.degreeOneEquiv e.2 := by ext x; simp
    rw [hsec]; exact SmoothForm.degreeOneEquiv.symm_apply_apply e.2
  map_add' s₁ s₂ := Prod.ext (by ext x; rfl) <| by
    have hsnd : genTangentSndSection (s₁ + s₂) =
        genTangentSndSection s₁ + genTangentSndSection s₂ := by ext x; simp
    change SmoothForm.degreeOneContMDiffLinearEquiv.symm (genTangentSndSection (s₁ + s₂)) = _
    rw [hsnd, map_add]; rfl
  map_smul' f s := Prod.ext (by ext x; simp; rfl) <| by
    have hsnd : genTangentSndSection (f • s) = f • genTangentSndSection s := by ext x; simp
    change SmoothForm.degreeOneContMDiffLinearEquiv.symm (genTangentSndSection (f • s)) = _
    rw [RingHom.id_apply, hsnd, map_smul]; rfl

/-- Vector-field component of `generalizedTangentSectionEquiv`. -/
@[simp, grind =] theorem generalizedTangentSectionEquiv_fst
    (s : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) (x : M) :
    (generalizedTangentSectionEquiv s).1 x = (s x).1 := by rfl

/-- One-form evaluation of `generalizedTangentSectionEquiv` via `degreeOneEquiv`. -/
@[simp, grind =] theorem degreeOneEquiv_generalizedTangentSectionEquiv_snd
    (s : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) (x : M) :
    SmoothForm.degreeOneEquiv (generalizedTangentSectionEquiv s).2 x = (s x).2 := by
  change SmoothForm.degreeOneEquiv (SmoothForm.degreeOneContMDiffLinearEquiv.symm _) x = _
  rw [SmoothForm.degreeOneContMDiffLinearEquiv_symm_apply, LinearEquiv.apply_symm_apply]; rfl

/-- Inverse formula for `generalizedTangentSectionEquiv`. -/
@[simp, grind =] theorem generalizedTangentSectionEquiv_symm_apply
    (e : GeneralizedTangentSection I M) (x : M) :
    generalizedTangentSectionEquiv.symm e x = (e.1 x, SmoothForm.degreeOneEquiv e.2 x) := by rfl

private theorem generalizedTangentSectionEquiv_smul_real (c : ℝ)
    (s : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) :
    generalizedTangentSectionEquiv (c • s) = c • generalizedTangentSectionEquiv s := by
  rw [← algebraMap_smul C^∞⟮I, M; ℝ⟯ c s, map_smul, algebraMap_smul]

private theorem generalizedTangentSectionEquiv_symm_smul_real (c : ℝ)
    (e : GeneralizedTangentSection I M) :
    generalizedTangentSectionEquiv.symm (c • e) = c • generalizedTangentSectionEquiv.symm e := by
  apply generalizedTangentSectionEquiv.injective
  rw [LinearEquiv.apply_symm_apply, generalizedTangentSectionEquiv_smul_real,
    LinearEquiv.apply_symm_apply]

namespace CourantAlgebroid

/-- A `2`-form `B` shifted onto a closed `3`-form `H` via `H + dB` remains closed. -/
theorem isClosed_add_mextDerivₗ {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed)
    (B : SmoothTwoForm I M) : (H_flux + mextDerivₗ I 2 B).IsClosed := by
  rw [SmoothForm.isClosed_def, ← mem_closedForms, mem_closedForms_iff_mextDerivₗ_eq_zero, map_add]
  have h0 : mextDerivₗ I (F := ℝ) 3 H_flux = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero (I := I) H_flux).mp
      ((mem_closedForms (I := I) H_flux).mpr ((SmoothForm.isClosed_def H_flux).mp hH))
  rw [h0, zero_add]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) 2) B

end CourantAlgebroid

section FiniteDimSmooth

variable [FiniteDimensional ℝ E]

/-- Compatibility between `courantPairing` and `courantFiberPairing`. -/
theorem courantPairing_generalizedTangentSectionEquiv
    (s₁ s₂ : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) (x : M) :
    courantPairing (generalizedTangentSectionEquiv s₁) (generalizedTangentSectionEquiv s₂) x =
      courantFiberPairing x (s₁ x) (s₂ x) := by
  rw [courantPairing_def, degreeOneEquiv_generalizedTangentSectionEquiv_snd,
    degreeOneEquiv_generalizedTangentSectionEquiv_snd, generalizedTangentSectionEquiv_fst,
    generalizedTangentSectionEquiv_fst, courantFiberPairing_apply]

/-- Smooth bundle section packaging `courantFiberPairing` on `TM ⊕ T^*M`. -/
def courantFiberPairingSection [T2Space M] :
    Cₛ^∞⟮I; (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ,
      fun x : M ↦ GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x →L[ℝ] ℝ⟯ where
  toFun := courantFiberPairing
  contMDiff_toFun := by
    rw [TauCeti.Manifold.contMDiff_hom_iff (V := GeneralizedTangentFiber I M)
      (W := fun x ↦ GeneralizedTangentFiber I M x →L[ℝ] ℝ)]
    intro s₁ hs₁
    rw [TauCeti.Manifold.contMDiff_hom_iff (V := GeneralizedTangentFiber I M) (W := Trivial M ℝ)]
    intro s₂ hs₂
    have hfun := (courantPairing (generalizedTangentSectionEquiv ⟨s₁, hs₁⟩)
      (generalizedTangentSectionEquiv ⟨s₂, hs₂⟩)).contMDiff
    intro x; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    refine (hfun x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simpa [Trivial.fiberBundle_trivializationAt'] using
      (courantPairing_generalizedTangentSectionEquiv ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ y).symm

/-- Pointwise evaluation of `courantFiberPairingSection`. -/
@[simp, grind =] theorem courantFiberPairingSection_apply [T2Space M] (x : M)
    (u v : GeneralizedTangentFiber I M x) :
    courantFiberPairingSection x u v = courantFiberPairing x u v := by rfl

/-- Smooth bundle anchor `pr₁ : TM ⊕ T^*M → TM` on `GeneralizedTangentFiber I M`. -/
def courantFiberAnchorSection :
    Cₛ^∞⟮I; (E × (E →L[ℝ] ℝ)) →L[ℝ] E,
      fun x : M ↦ GeneralizedTangentFiber I M x →L[ℝ] TangentSpace I x⟯ where
  toFun x := ContinuousLinearMap.fst ℝ (TangentSpace I x) (CotangentFiber I M x)
  contMDiff_toFun := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    intro p
    exact ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp (contMDiffAt_id (x := p))).1

/-- Pointwise evaluation of `courantFiberAnchorSection`. -/
@[simp, grind =] theorem courantFiberAnchorSection_apply (x : M)
    (u : GeneralizedTangentFiber I M x) :
    courantFiberAnchorSection x u = u.1 := by rfl

private def standardTwistedBracket (H_flux : SmoothForm I M ℝ 3) :
    Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯ →ₗ[ℝ]
        Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯ :=
  LinearMap.mk₂ ℝ (fun s₁ s₂ ↦ generalizedTangentSectionEquiv.symm (twistedDorfmanBracket H_flux
      (generalizedTangentSectionEquiv s₁) (generalizedTangentSectionEquiv s₂)))
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by rw [generalizedTangentSectionEquiv_smul_real, map_smul,
      LinearMap.smul_apply, generalizedTangentSectionEquiv_symm_smul_real])
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by rw [generalizedTangentSectionEquiv_smul_real, map_smul,
      generalizedTangentSectionEquiv_symm_smul_real])

private theorem standardTwisted_metric_invariance_apply [T2Space M]
    (H_flux : SmoothForm I M ℝ 3)
    (s₁ s₂ s₃ : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) (x : M) :
    mvfderiv I (bundleBilinEval courantFiberPairingSection s₂ s₃) x
        (courantFiberAnchorSection x (s₁ x)) =
      courantFiberPairingSection x (standardTwistedBracket H_flux s₁ s₂ x) (s₃ x) +
        courantFiberPairingSection x (s₂ x) (standardTwistedBracket H_flux s₁ s₃ x) := by
  have hpair : bundleBilinEval courantFiberPairingSection s₂ s₃ =
      courantPairing (generalizedTangentSectionEquiv s₂) (generalizedTangentSectionEquiv s₃) := by
    ext y; exact (courantPairing_generalizedTangentSectionEquiv s₂ s₃ y).symm
  have hm := congr($(vectorFieldDerivation_courantPairing H_flux (generalizedTangentSectionEquiv s₁)
    (generalizedTangentSectionEquiv s₂) (generalizedTangentSectionEquiv s₃)) x)
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply,
    generalizedTangentSectionEquiv_fst] at hm
  have hp₁ := courantPairing_generalizedTangentSectionEquiv (standardTwistedBracket H_flux s₁ s₂)
    s₃ x
  have hp₂ := courantPairing_generalizedTangentSectionEquiv s₂ (standardTwistedBracket H_flux s₁ s₃)
    x
  simp only [standardTwistedBracket, LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply] at hp₁ hp₂
  rw [hpair]; exact hm.trans (congrArg₂ (· + ·) hp₁ hp₂)

namespace CourantAlgebroid

/-- The standard `H`-twisted Courant algebroid on `TM ⊕ T^*M` (`GeneralizedTangentFiber I M`)
associated to any closed smooth `3`-form `H : SmoothForm I M ℝ 3`. -/
def standardTwisted [T2Space M] (H_flux : SmoothForm I M ℝ 3) (hH : H_flux.IsClosed) :
    CourantAlgebroid I (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) where
  pairing := courantFiberPairingSection
  pairing_symm := courantFiberPairing_symm
  pairing_nondegenerate := courantFiberPairing_nondegenerate
  anchor := courantFiberAnchorSection
  diffLift := (generalizedTangentSectionEquiv.symm.toLinearMap.restrictScalars ℝ).comp
    courantDiffLift
  pairing_diffLift_apply f s x := by
    have h := congr($(courantPairing_courantDiffLift_left f (generalizedTangentSectionEquiv s)) x)
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply,
      generalizedTangentSectionEquiv_fst] at h
    have hp := courantPairing_generalizedTangentSectionEquiv
      (generalizedTangentSectionEquiv.symm (courantDiffLift f)) s x
    rw [LinearEquiv.apply_symm_apply] at hp; exact hp.symm.trans h
  bracket := standardTwistedBracket H_flux
  bracket_bracket _ _ _ := by
    apply generalizedTangentSectionEquiv.injective
    simp only [standardTwistedBracket, LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply, map_add]
    exact twistedDorfmanBracket_leibniz_of_isClosed hH _ _ _
  bracket_smul_right_apply s₁ s₂ f x := by
    change generalizedTangentSectionEquiv.symm (twistedDorfmanBracket H_flux
      (generalizedTangentSectionEquiv s₁) (generalizedTangentSectionEquiv (f • s₂))) x =
      f x • generalizedTangentSectionEquiv.symm (twistedDorfmanBracket H_flux
        (generalizedTangentSectionEquiv s₁) (generalizedTangentSectionEquiv s₂)) x +
        mvfderiv I f x (s₁ x).1 • s₂ x
    rw [map_smul, twistedDorfmanBracket_smul_right, map_add, map_smul, map_smul,
      ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply, LinearEquiv.symm_apply_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply,
      generalizedTangentSectionEquiv_fst]
  bracket_add_swap s₁ s₂ := by
    apply generalizedTangentSectionEquiv.injective
    simp only [standardTwistedBracket, map_add, LinearMap.mk₂_apply,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.comp_apply, twistedDorfmanBracket_add_swap]
    congr 1; ext x; exact courantPairing_generalizedTangentSectionEquiv s₁ s₂ x
  metric_invariance_apply := standardTwisted_metric_invariance_apply H_flux

@[simp, grind =] theorem standardTwisted_pairing [T2Space M] (H_flux : SmoothForm I M ℝ 3)
    (hH : H_flux.IsClosed) : (standardTwisted H_flux hH).pairing = courantFiberPairingSection := by
  rfl

@[simp, grind =] theorem standardTwisted_anchor [T2Space M] (H_flux : SmoothForm I M ℝ 3)
    (hH : H_flux.IsClosed) : (standardTwisted H_flux hH).anchor = courantFiberAnchorSection := by
  rfl

@[simp, grind =] theorem standardTwisted_diffLift [T2Space M] (H_flux : SmoothForm I M ℝ 3)
    (hH : H_flux.IsClosed) (f : C^∞⟮I, M; ℝ⟯) :
    (standardTwisted H_flux hH).diffLift f =
      generalizedTangentSectionEquiv.symm (courantDiffLift f) := by rfl

@[grind =] theorem standardTwisted_diffLift_apply [T2Space M] (H_flux : SmoothForm I M ℝ 3)
    (hH : H_flux.IsClosed) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (standardTwisted H_flux hH).diffLift f x = (0, mvfderiv I f x) := by
  rw [standardTwisted_diffLift, generalizedTangentSectionEquiv_symm_apply, courantDiffLift_fst,
    courantDiffLift_snd, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]; rfl

@[simp, grind =] theorem standardTwisted_bracket_apply [T2Space M] (H_flux : SmoothForm I M ℝ 3)
    (hH : H_flux.IsClosed)
    (s₁ s₂ : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) (x : M) :
    (standardTwisted H_flux hH).bracket s₁ s₂ x =
      generalizedTangentSectionEquiv.symm (twistedDorfmanBracket H_flux
        (generalizedTangentSectionEquiv s₁) (generalizedTangentSectionEquiv s₂)) x := by rfl

/-- The standard untwisted Courant algebroid (`H = 0`) on `TM ⊕ T^*M`. -/
def standardUntwisted [T2Space M] :
    CourantAlgebroid I (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) :=
  standardTwisted 0 SmoothForm.isClosed_zero

theorem standardUntwisted_def [T2Space M] :
    (standardUntwisted (I := I) (M := M)) = standardTwisted 0 SmoothForm.isClosed_zero := by rfl

/-- Smooth bundle endomorphism of `GeneralizedTangentFiber I M` implementing the `B`-field gauge
transformation `(v, α) ↦ (v, α + ι_v B)`. -/
def bFieldBundleHom (B : SmoothTwoForm I M) :
    Cₛ^∞⟮I; (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)),
      fun x : M ↦ GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x⟯ where
  toFun x :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ _ _)
      (ContinuousLinearMap.snd ℝ _ _ +
        (SmoothTwoForm.flat B x).comp (ContinuousLinearMap.fst ℝ _ _))
  contMDiff_toFun := by
    rw [TauCeti.contMDiff_hom_bundle_iff]; intro p
    have hp := (Bundle.contMDiffAt_totalSpace_prod_iff (I := I) (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M) (n := ∞)).mp (contMDiffAt_id (x := p))
    have hB : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj
            (SmoothTwoForm.flat B r.proj r.2.1)) p :=
      ((SmoothTwoForm.contMDiff_flat B p.proj).comp p
        (contMDiff_proj _).contMDiffAt).clm_bundle_apply hp.1
    exact (Bundle.contMDiffAt_totalSpace_prod_iff (I := I) (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mpr ⟨hp.1, ContMDiffAt.add_sectionAlong hp.2 hB⟩

/-- Pointwise evaluation of `bFieldBundleHom`. -/
@[simp, grind =] theorem bFieldBundleHom_apply (B : SmoothTwoForm I M) (x : M)
    (u : GeneralizedTangentFiber I M x) :
    bFieldBundleHom B x u = (u.1, u.2 + SmoothTwoForm.flat B x u.1) := by rfl

/-- `bFieldGauge B` gives a canonical `CourantAlgebroid.Equiv` from
`standardTwisted (H + mextDerivₗ I 2 B)` to `standardTwisted H`. -/
def bFieldCourantEquiv [T2Space M] {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed)
    (B : SmoothTwoForm I M) :
    (standardTwisted (H_flux + mextDerivₗ I 2 B) (isClosed_add_mextDerivₗ hH B)).Equiv
      (standardTwisted H_flux hH) where
  toBundleHom := bFieldBundleHom B
  invBundleHom := bFieldBundleHom (-B)
  left_inv _ _ := Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ by simp [SmoothTwoForm.flat_apply])
  right_inv _ _ := Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ by simp [SmoothTwoForm.flat_apply])
  map_pairing x u v := by
    simp only [standardTwisted_pairing, courantFiberPairingSection_apply, bFieldBundleHom_apply,
      courantFiberPairing_apply, add_apply, SmoothTwoForm.flat_apply]
    linarith [SmoothBundleForm.eval₂_swap B x u.1 v.1]
  anchor_comp _ _ := rfl
  map_bracket_apply s₁ s₂ x := by
    have hsec (s : Cₛ^∞⟮I; E × (E →L[ℝ] ℝ), GeneralizedTangentFiber I M⟯) :
        generalizedTangentSectionEquiv
          ⟨fun y ↦ bFieldBundleHom B y (s y),
            (bFieldBundleHom B).contMDiff.clm_bundle_apply s.contMDiff⟩ =
          bFieldGauge B (generalizedTangentSectionEquiv s) := by
      refine Prod.ext (by ext y; simp [bFieldGauge_fst]) (SmoothForm.degreeOneEquiv.injective ?_)
      ext y w; simp [degreeOneEquiv_generalizedTangentSectionEquiv_snd, bFieldGauge_snd,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothTwoForm.flat_apply,
        SmoothBundleForm.eval₂_apply]
    have hsymm (e : GeneralizedTangentSection I M) :
        bFieldBundleHom B x (generalizedTangentSectionEquiv.symm e x) =
          generalizedTangentSectionEquiv.symm (bFieldGauge B e) x := by
      refine Prod.ext (by simp [generalizedTangentSectionEquiv_symm_apply, bFieldGauge_fst])
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [bFieldGauge_snd, SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]
    change bFieldBundleHom B x (standardTwistedBracket (H_flux + mextDerivₗ I 2 B) s₁ s₂ x) =
      standardTwistedBracket H_flux ⟨_, _⟩ ⟨_, _⟩ x
    simp only [standardTwistedBracket, LinearMap.mk₂_apply]
    rw [hsymm, ← twistedDorfmanBracket_bFieldGauge, hsec s₁, hsec s₂]

@[simp, grind =] theorem bFieldCourantEquiv_toBundleHom [T2Space M]
    {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed) (B : SmoothTwoForm I M) :
    (bFieldCourantEquiv hH B).toBundleHom = bFieldBundleHom B := by rfl

@[simp, grind =] theorem bFieldCourantEquiv_invBundleHom [T2Space M]
    {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed) (B : SmoothTwoForm I M) :
    (bFieldCourantEquiv hH B).invBundleHom = bFieldBundleHom (-B) := by rfl

end CourantAlgebroid

end FiniteDimSmooth

/-! ### Exact Courant Algebroids and Ševera `[H] ∈ H^3_{dR}(M)` Classification -/

namespace CourantAlgebroid

section ExactAndSevera

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

section CoanchorDef

variable [FiniteDimensional ℝ F]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem pairing_isInvertible (C : CourantAlgebroid I F V) (x : M) :
    (C.pairing x).IsInvertible := by
  let e : V x ≃L[ℝ] F :=
    (trivializationAt F V x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt F V x)
  let eDual : (V x →L[ℝ] ℝ) ≃L[ℝ] (F →L[ℝ] ℝ) :=
    e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let L : F →L[ℝ] F →L[ℝ] ℝ :=
    (eDual : (V x →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ)) ∘L (C.pairing x) ∘L (e.symm : F →L[ℝ] V x)
  have hL : L.toBilinForm.SeparatingLeft := fun u hu ↦ by
    apply e.symm.injective; rw [map_zero]
    refine C.pairing_nondegenerate x (e.symm u) fun w ↦ ?_
    simpa [L, eDual, ContinuousLinearEquiv.arrowCongr_apply] using hu (e w)
  have hinv : L.IsInvertible := ContinuousLinearMap.isInvertible_of_separatingLeft hL
  rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := eDual) (f := C.pairing x),
    ← ContinuousLinearMap.isInvertible_comp_equiv (e := e.symm)]
  exact hinv

/-- The coadjoint / transpose anchor `ρ^* : T^*M → V` of a finite-rank Courant algebroid `C`,
characterized by `⟨ρ^*_x α, v⟩ = α(ρ_x v)`. -/
def coanchor (C : CourantAlgebroid I F V) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] F, fun x : M ↦ CotangentFiber I M x →L[ℝ] V x⟯ where
  toFun x :=
    ((C.pairing x).inverse).comp (ContinuousLinearMap.precomp ℝ (C.anchor x))
  contMDiff_toFun := by
    let := FiniteDimensional.completeSpace ℝ F
    have hinv : ContMDiff I (I.prod 𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' ((F →L[ℝ] ℝ) →L[ℝ] F)
          (E := fun y ↦ (V y →L[ℝ] ℝ) →L[ℝ] V y) x (C.pairing x).inverse) :=
      C.pairing.contMDiff.clm_bundle_inverse (pairing_isInvertible C)
    have hpre : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ))) ∞
        (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ))
          (E := fun y ↦ CotangentFiber I M y →L[ℝ] (V y →L[ℝ] ℝ)) x
          (ContinuousLinearMap.precomp ℝ (C.anchor x))) := by
      intro x₀
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      let f : (F →L[ℝ] E) →L[ℝ] ((E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ)) :=
        (ContinuousLinearMap.compL ℝ F E ℝ).flip
      have hf : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ)) ∞
          (fun x ↦ f (ContinuousLinearMap.inCoordinates F V E (TangentSpace I)
            x₀ x x₀ x (C.anchor x))) x₀ :=
        f.contDiff.contMDiff.contMDiffAt.comp x₀
          ((contMDiffAt_hom_bundle _).mp (C.anchor.contMDiff x₀)).2
      refine hf.congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V x₀),
        (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hxV hxT
      ext φ u
      have hxCot : x ∈ (trivializationAt (E →L[ℝ] ℝ) (CotangentFiber I M) x₀).baseSet := by
        simpa [hom_trivializationAt_baseSet, Trivial.eq_trivialization] using hxT
      have hxVDual : x ∈ (trivializationAt (F →L[ℝ] ℝ) (fun y ↦ V y →L[ℝ] ℝ) x₀).baseSet := by
        simpa [hom_trivializationAt_baseSet, Trivial.eq_trivialization] using hxV
      simp only [f, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        (trivializationAt F V x₀).symmL_apply hxV]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hxVDual]
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.id_apply, (trivializationAt F V x₀).symmL_apply hxV]
      set v := C.anchor x ((trivializationAt F V x₀).symm x u)
      set w := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v
      have hvw : (trivializationAt E (TangentSpace I) x₀).symm x w = v :=
        ((trivializationAt E (TangentSpace I) x₀).symmL_apply hxT w).symm.trans
          ((trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt (R := ℝ) hxT v)
      have hφ := congrArg (fun g : E →L[ℝ] ℝ ↦ g w)
        ((trivializationAt (E →L[ℝ] ℝ) (CotangentFiber I M) x₀).continuousLinearMapAt_symmL
          (R := ℝ) hxCot φ)
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hxCot] at hφ
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        (trivializationAt E (TangentSpace I) x₀).symmL_apply hxT] at hφ
      rw [← hvw]; exact hφ
    exact hinv.clm_bundle_comp hpre

/-- Pointwise formula for the coadjoint anchor `coanchor`. -/
@[simp, grind =] theorem coanchor_apply (C : CourantAlgebroid I F V) (x : M)
    (α : CotangentFiber I M x) :
    C.coanchor x α = (C.pairing x).inverse (α.comp (C.anchor x)) := by rfl

/-- Defining adjoint property `⟨coanchor α, v⟩ = α(anchor v)` of `coanchor`. -/
@[grind =] theorem pairing_coanchor
    (C : CourantAlgebroid I F V) (x : M) (α : CotangentFiber I M x) (v : V x) :
    C.pairing x (C.coanchor x α) v = α (C.anchor x v) := by
  have hinv : (C.pairing x).IsInvertible := pairing_isInvertible C x
  rw [coanchor_apply]
  exact congrArg (fun φ : V x →L[ℝ] ℝ ↦ φ v) (hinv.self_apply_inverse _)

/-- `C^∞(M)`-linear map sending smooth `1`-forms `α ∈ Ω¹(M)` to sections `ρ^*(α) ∈ Γ(V)`. -/
def coanchorOneForm (C : CourantAlgebroid I F V) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun α := ⟨fun x ↦ C.coanchor x (SmoothForm.degreeOneEquiv α x),
    C.coanchor.contMDiff.clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff⟩
  map_add' α β := by ext x; simp
  map_smul' f α := by ext x; simp [SmoothForm.degreeOneEquiv_smul_contMDiffMap]

/-- Pointwise evaluation of `coanchorOneForm`. -/
@[simp, grind =] theorem coanchorOneForm_apply
    (C : CourantAlgebroid I F V) (α : SmoothForm I M ℝ 1) (x : M) :
    C.coanchorOneForm α x = C.coanchor x (SmoothForm.degreeOneEquiv α x) := by rfl

/-- Pairing `coanchorOneForm α` with a section `e` evaluates `α` on `anchorField e`. -/
@[simp] theorem sectionPairing_coanchorOneForm
    (C : CourantAlgebroid I F V) (α : SmoothForm I M ℝ 1) (e : Cₛ^∞⟮I; F, V⟯) :
    C.sectionPairing (C.coanchorOneForm α) e = SmoothForm.evalVectorField α (C.anchorField e) := by
  ext x
  rw [sectionPairing_apply, coanchorOneForm_apply, pairing_coanchor,
    SmoothForm.evalVectorField_apply, anchorField_apply]

/-- Compatibility `coanchorOneForm (d f) = diffLift f`. -/
@[simp] theorem coanchorOneForm_mextDeriv_ofFunction [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] [T2Space M]
    (C : CourantAlgebroid I F V) (f : C^∞⟮I, M; ℝ⟯) :
    C.coanchorOneForm (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = C.diffLift f := by
  refine C.section_eq_of_forall_sectionPairing_eq fun e ↦ ?_
  ext x
  rw [sectionPairing_coanchorOneForm, pairing_diffLift, anchorDeriv_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    anchorField_apply]

/-- Exactness of a Courant algebroid: the sequence `0 → T^*M --coanchor--> V --anchor--> TM → 0`
is exact in every fiber. -/
def IsExact (C : CourantAlgebroid I F V) : Prop :=
  (∀ x : M, Function.Surjective (C.anchor x)) ∧
    ∀ x : M, LinearMap.ker (C.anchor x).toLinearMap = LinearMap.range (C.coanchor x).toLinearMap

/-- Unfolding characterization of `CourantAlgebroid.IsExact`. -/
theorem isExact_iff (C : CourantAlgebroid I F V) :
    C.IsExact ↔ (∀ x : M, Function.Surjective (C.anchor x)) ∧
      ∀ x : M, LinearMap.ker (C.anchor x).toLinearMap =
        LinearMap.range (C.coanchor x).toLinearMap := Iff.rfl

/-- Under `IsExact`, the anchor vanishes on `coanchor x α` for every covector `α`. -/
theorem IsExact.anchor_coanchor
    {C : CourantAlgebroid I F V} (hC : C.IsExact) (x : M) (α : CotangentFiber I M x) :
    C.anchor x (C.coanchor x α) = 0 := by
  have hmem : C.coanchor x α ∈ LinearMap.range (C.coanchor x).toLinearMap := ⟨α, rfl⟩
  rw [← hC.2 x] at hmem; exact hmem

/-- Under `IsExact`, `coanchorOneForm α` lies in the kernel of `anchorField`. -/
@[simp] theorem IsExact.anchorField_coanchorOneForm
    {C : CourantAlgebroid I F V} (hC : C.IsExact) (α : SmoothForm I M ℝ 1) :
    C.anchorField (C.coanchorOneForm α) = 0 := by
  ext x; exact IsExact.anchor_coanchor hC x (SmoothForm.degreeOneEquiv α x)

/-- Under `IsExact`, the image of `coanchor` is isotropic. -/
theorem IsExact.pairing_coanchor_coanchor
    {C : CourantAlgebroid I F V} (hC : C.IsExact) (x : M) (α β : CotangentFiber I M x) :
    C.pairing x (C.coanchor x α) (C.coanchor x β) = 0 := by
  rw [pairing_coanchor, IsExact.anchor_coanchor hC, map_zero]

end CoanchorDef

/-- Every standard `H`-twisted Courant algebroid on `TM ⊕ T^*M` is exact. -/
theorem isExact_standardTwisted [FiniteDimensional ℝ E] [T2Space M]
    {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed) :
    (standardTwisted H_flux hH).IsExact := by
  have hco : ∀ (x : M) (α : CotangentFiber I M x),
      (standardTwisted H_flux hH).coanchor x α = (0, α) := by
    intro x α
    apply eq_of_sub_eq_zero
    refine courantFiberPairing_nondegenerate x ((standardTwisted H_flux hH).coanchor x α - (0, α))
      fun w ↦ ?_
    have hp : (standardTwisted H_flux hH).pairing x
        ((standardTwisted H_flux hH).coanchor x α) w = α ((standardTwisted H_flux hH).anchor x w) :=
      CourantAlgebroid.pairing_coanchor (standardTwisted H_flux hH) x α w
    change courantFiberPairing x ((standardTwisted H_flux hH).coanchor x α) w = α w.1 at hp
    rw [map_sub, sub_apply, hp]
    simp [courantFiberPairing_apply]
  refine ⟨fun x v ↦ ⟨(v, 0), rfl⟩, fun x ↦ ?_⟩
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  change u.1 = 0 ↔ _
  refine ⟨fun hu ↦ ⟨u.2, ?_⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  · rw [hco]; exact Prod.ext hu.symm rfl
  · rw [← hα, hco]

/-- A smooth isotropic splitting `s : TM → V` of the anchor of a Courant algebroid `C`:
`anchor ∘ s = id` and `⟨s(v), s(w)⟩ = 0` in every fiber. -/
structure IsotropicSplitting (C : CourantAlgebroid I F V) where
  /-- Smooth bundle morphism `s : TM → V`. -/
  toBundleHom : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯
  /-- Right-splitting identity `ρ(s(v)) = v`. -/
  anchor_comp (x : M) (v : TangentSpace I x) : C.anchor x (toBundleHom x v) = v
  /-- Fiberwise isotropy `⟨s(v), s(w)⟩ = 0`. -/
  isotropic (x : M) (v w : TangentSpace I x) : C.pairing x (toBundleHom x v) (toBundleHom x w) = 0

namespace IsotropicSplitting

/-- `C^∞(M)`-linear map `Γ(TM) → Γ(V)` induced by an isotropic splitting `s`. -/
def mapVectorField {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun X := ⟨fun x ↦ s.toBundleHom x (X x), s.toBundleHom.contMDiff.clm_bundle_apply X.contMDiff⟩
  map_add' X Y := by ext x; simp
  map_smul' f X := by ext x; simp

/-- Pointwise evaluation of `mapVectorField`. -/
@[simp, grind =] theorem mapVectorField_apply {C : CourantAlgebroid I F V}
    (s : C.IsotropicSplitting) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    s.mapVectorField X x = s.toBundleHom x (X x) := by rfl

/-- Section-level right-splitting identity `anchorField (s X) = X`. -/
@[simp] theorem anchorField_mapVectorField {C : CourantAlgebroid I F V}
    (s : C.IsotropicSplitting) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C.anchorField (s.mapVectorField X) = X := by
  ext x; exact s.anchor_comp x (X x)

/-- Section-level isotropy `⟨s X, s Y⟩ = 0`. -/
@[simp] theorem sectionPairing_mapVectorField {C : CourantAlgebroid I F V}
    (s : C.IsotropicSplitting) (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C.sectionPairing (s.mapVectorField X) (s.mapVectorField Y) = 0 := by
  ext x; exact s.isotropic x (X x) (Y x)

/-- Every smooth `2`-form `B` defines an isotropic splitting `v ↦ (v, ι_v B)` of
`standardTwisted H hH`. -/
def ofTwoForm [FiniteDimensional ℝ E] [T2Space M] {H_flux : SmoothForm I M ℝ 3}
    (hH : H_flux.IsClosed) (B : SmoothTwoForm I M) :
    (standardTwisted H_flux hH).IsotropicSplitting where
  toBundleHom :=
    ⟨fun x ↦ ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (TangentSpace I x))
        (SmoothTwoForm.flat B x), by
      rw [TauCeti.contMDiff_hom_bundle_iff]
      intro q
      have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞
          (fun r : TotalSpace E (TangentSpace I) ↦ r.proj) q := (contMDiff_proj _).contMDiffAt
      exact (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mpr
        ⟨contMDiffAt_id, ((SmoothTwoForm.contMDiff_flat B q.proj).comp q hproj).clm_bundle_apply
          contMDiffAt_id⟩⟩
  anchor_comp _ _ := rfl
  isotropic x v w := by
    change SmoothTwoForm.flat B x v w + SmoothTwoForm.flat B x w v = 0
    simp only [SmoothTwoForm.flat_apply]
    linarith [SmoothBundleForm.eval₂_swap B x v w]

@[simp, grind =] theorem ofTwoForm_toBundleHom [FiniteDimensional ℝ E] [T2Space M]
    {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed) (B : SmoothTwoForm I M) (x : M) :
    (ofTwoForm hH B).toBundleHom x =
      ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (TangentSpace I x))
        (SmoothTwoForm.flat B x) := by rfl

/-- Operator `H_s(X, Y, Z) = ⟨⟦s X, s Y⟧, s Z⟩` on global smooth vector fields. -/
def severaSectionEval {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; ℝ⟯ :=
  C.sectionPairing (C.bracket (s.mapVectorField X) (s.mapVectorField Y)) (s.mapVectorField Z)

theorem severaSectionEval_def {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    s.severaSectionEval X Y Z =
      C.sectionPairing (C.bracket (s.mapVectorField X) (s.mapVectorField Y))
        (s.mapVectorField Z) := by rfl

/-- Skew-symmetry of `severaSectionEval` in `(X, Y)`. -/
theorem severaSectionEval_swap_first {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    s.severaSectionEval Y X Z = -s.severaSectionEval X Y Z := by
  have h := C.bracket_add_swap_sectionPairing (s.mapVectorField X) (s.mapVectorField Y)
  rw [s.sectionPairing_mapVectorField, map_zero] at h
  have hneg : C.bracket (s.mapVectorField Y) (s.mapVectorField X) =
      -C.bracket (s.mapVectorField X) (s.mapVectorField Y) := eq_neg_of_add_eq_zero_right h
  simp [severaSectionEval, hneg]

/-- Skew-symmetry of `severaSectionEval` in `(Y, Z)`. -/
theorem severaSectionEval_swap_last {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    s.severaSectionEval X Z Y = -s.severaSectionEval X Y Z := by
  have hm := C.metric_invariance (s.mapVectorField X) (s.mapVectorField Y) (s.mapVectorField Z)
  rw [s.sectionPairing_mapVectorField] at hm
  have h0 : C.anchorDeriv (s.mapVectorField X) 0 = 0 := by ext x; simp
  rw [h0, C.sectionPairing_symm (s.mapVectorField Y)] at hm
  exact eq_neg_of_add_eq_zero_right hm.symm

/-- `C^∞(M)`-linearity of `severaSectionEval` in the third slot. -/
theorem severaSectionEval_smul_third {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    s.severaSectionEval X Y (f • Z) = f • s.severaSectionEval X Y Z := by
  simp [severaSectionEval]

/-- `C^∞(M)`-linearity of `severaSectionEval` in the second slot. -/
theorem severaSectionEval_smul_second {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    s.severaSectionEval X (f • Y) Z = f • s.severaSectionEval X Y Z := by
  rw [← neg_inj, ← s.severaSectionEval_swap_last, s.severaSectionEval_smul_third,
    s.severaSectionEval_swap_last, smul_neg]

/-- `C^∞(M)`-linearity of `severaSectionEval` in the first slot. -/
theorem severaSectionEval_smul_first {C : CourantAlgebroid I F V} (s : C.IsotropicSplitting)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    s.severaSectionEval (f • X) Y Z = f • s.severaSectionEval X Y Z := by
  rw [← neg_inj, ← s.severaSectionEval_swap_first, s.severaSectionEval_smul_second,
    s.severaSectionEval_swap_first, smul_neg]

section MapEquiv

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {V' : M → Type*}
  [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  {C₁ : CourantAlgebroid I F V} {C₂ : CourantAlgebroid I F' V'}

/-- Pushforward of an isotropic splitting along a Courant algebroid equivalence. -/
def mapEquiv (Φ : C₁.Equiv C₂) (s : C₁.IsotropicSplitting) : C₂.IsotropicSplitting where
  toBundleHom := Φ.toBundleHom.clmComp s.toBundleHom
  anchor_comp x v := by simp [Φ.anchor_comp, s.anchor_comp]
  isotropic x v w := by simp [Φ.map_pairing, s.isotropic]

@[simp, grind =] theorem mapEquiv_toBundleHom (Φ : C₁.Equiv C₂) (s : C₁.IsotropicSplitting) :
    (s.mapEquiv Φ).toBundleHom = Φ.toBundleHom.clmComp s.toBundleHom := by rfl

/-- Pushing an isotropic splitting forward along a Courant equivalence preserves
`severaSectionEval`. -/
theorem severaSectionEval_mapEquiv (Φ : C₁.Equiv C₂) (s : C₁.IsotropicSplitting)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (s.mapEquiv Φ).severaSectionEval X Y Z = s.severaSectionEval X Y Z := by
  have hmap : ∀ U, (s.mapEquiv Φ).mapVectorField U = Φ.sectionEquiv (s.mapVectorField U) :=
    fun U ↦ by ext x; simp [mapEquiv]
  ext x; simp only [severaSectionEval, hmap, ← Φ.map_bracket, sectionPairing_apply,
    Equiv.sectionEquiv_apply, Φ.map_pairing]

end MapEquiv

section StandardSplittingClassification

variable [FiniteDimensional ℝ E] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem altBilin_skew
    {β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯}
    (halt : ∀ (x : M) (v : TangentSpace I x), β x v v = 0) (x : M) (v w : TangentSpace I x) :
    β x w v = -β x v w := by
  have hsum := halt x (v + w)
  simp only [map_add, add_apply, halt, zero_add, add_zero] at hsum; linarith

private def smoothTwoFormOfAltBilin
    (β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯)
    (halt : ∀ (x : M) (v : TangentSpace I x), β x v v = 0) : SmoothTwoForm I M :=
  ⟨fun x ↦ let ex := trivializationAt E (TangentSpace I) x
      ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
        (((β x).toLinearMap₁₂.compl₁₂ (ex.symmₗ ℝ x) (ex.symmₗ ℝ x)).toContinuousBilinearMap)
      ).compContinuousLinearMap (ex.continuousLinearMapAt ℝ x),
    IsSmoothForm.mem_smoothBundleForms <|
      (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply (I := I) (n := ∞)).mpr
        fun x₀ w ↦ by
          let e₀ := trivializationAt E (TangentSpace I) x₀
          have hx₀ : x₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
          have htriv : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
              (fun y ↦ ((β y).toLinearMap₁₂.compl₁₂ (e₀.symmₗ ℝ y)
                (e₀.symmₗ ℝ y)).toContinuousBilinearMap) e₀.baseSet :=
            e₀.contMDiffOn_compl₁₂_symmₗ (IB := I) (n := ∞) β.contMDiff.contMDiffOn
          have h₀ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
              (fun y ↦ (((β y).toLinearMap₁₂.compl₁₂ (e₀.symmₗ ℝ y)
                (e₀.symmₗ ℝ y)).toContinuousBilinearMap) (w 0) (w 1)) x₀ :=
            ((htriv.contMDiffAt (e₀.open_baseSet.mem_nhds hx₀)).clm_apply
              (contMDiffAt_const (c := w 0))).clm_apply (contMDiffAt_const (c := w 1))
          refine h₀.congr_of_eventuallyEq ?_
          filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
          let ey := trivializationAt E (TangentSpace I) y
          have hy_ey : y ∈ ey.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) y
          change ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
            (((β y).toLinearMap₁₂.compl₁₂ (ey.symmₗ ℝ y)
              (ey.symmₗ ℝ y)).toContinuousBilinearMap))
            (fun i ↦ ey.continuousLinearMapAt ℝ y (e₀.symmL ℝ y (w i))) =
            β y (e₀.symmL ℝ y (w 0)) (e₀.symmL ℝ y (w 1))
          simp only [ContinuousAlternatingMap.smul_apply,
            TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
            LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
            ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
            ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe,
            Fin.isValue, smul_eq_mul, Bundle.Trivialization.continuousLinearMapAt_apply,
            ey.symmₗ_linearMapAt hy_ey]
          rw [altBilin_skew halt]; ring⟩

omit [T2Space M] in
private theorem smoothTwoFormOfAltBilin_eval₂
    (β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯)
    (halt : ∀ (x : M) (v : TangentSpace I x), β x v v = 0) (x : M)
    (v w : TangentSpace I x) :
    (smoothTwoFormOfAltBilin β halt).eval₂ x v w = β x v w := by
  rw [SmoothBundleForm.eval₂_apply]
  let ex := trivializationAt E (TangentSpace I) x
  have hx : x ∈ ex.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  change ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
    (((β x).toLinearMap₁₂.compl₁₂ (ex.symmₗ ℝ x) (ex.symmₗ ℝ x)).toContinuousBilinearMap))
    (fun i ↦ ex.continuousLinearMapAt ℝ x (![v, w] i)) = β x v w
  simp only [ContinuousAlternatingMap.smul_apply,
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Bundle.Trivialization.continuousLinearMapAt_apply, ex.symmₗ_linearMapAt hx]
  rw [altBilin_skew halt]; ring

/-- Underlying `2`-form `B_s ∈ Ω²(M)` of an isotropic splitting `s` of `standardTwisted H hH`,
satisfying `s(v) = (v, ι_v B_s)`. -/
def twoForm {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) : SmoothTwoForm I M :=
  smoothTwoFormOfAltBilin
    ⟨fun x ↦ (ContinuousLinearMap.snd ℝ (TangentSpace I x) (CotangentFiber I M x)).comp
        (s.toBundleHom x), by
      rw [TauCeti.contMDiff_hom_bundle_iff]; intro q
      have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞
          (fun r : TotalSpace E (TangentSpace I) ↦ r.proj) q := (contMDiff_proj _).contMDiffAt
      have hs := ((s.toBundleHom.contMDiff q.proj).comp q hproj).clm_bundle_apply contMDiffAt_id
      exact ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mp hs).2⟩
    fun x v ↦ by
      have hiso := s.isotropic x v v
      have hfst : (s.toBundleHom x v).1 = v := s.anchor_comp x v
      change courantFiberPairing x (s.toBundleHom x v) (s.toBundleHom x v) = 0 at hiso
      rw [courantFiberPairing_apply, hfst] at hiso
      change (s.toBundleHom x v).2 v = 0; linarith

/-- Pointwise evaluation of `s.twoForm` recovers the cotangent component of `s`. -/
@[grind =] theorem twoForm_eval₂ {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) (x : M) (v w : TangentSpace I x) :
    s.twoForm.eval₂ x v w = (s.toBundleHom x v).2 w :=
  smoothTwoFormOfAltBilin_eval₂ _ _ x v w

/-- Every isotropic splitting of `standardTwisted H hH` has the form `ofTwoForm hH s.twoForm`. -/
@[simp] theorem ofTwoForm_twoForm {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) :
    ofTwoForm hH s.twoForm = s := by
  have hhom : (ofTwoForm hH s.twoForm).toBundleHom = s.toBundleHom := by
    apply ContMDiffSection.ext; intro x; apply ContinuousLinearMap.ext; intro v
    refine Prod.ext (s.anchor_comp x v).symm (ContinuousLinearMap.ext fun w ↦ ?_)
    change SmoothTwoForm.flat s.twoForm x v w = (s.toBundleHom x v).2 w
    rw [SmoothTwoForm.flat_apply, twoForm_eval₂]
  cases s with
  | mk hom hanc hiso => dsimp only [ofTwoForm]; congr 1

/-- Extracting `twoForm` from `ofTwoForm hH B` recovers `B`. -/
@[simp] theorem twoForm_ofTwoForm {H_flux : SmoothForm I M ℝ 3} (hH : H_flux.IsClosed)
    (B : SmoothTwoForm I M) : (ofTwoForm hH B).twoForm = B := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [twoForm_eval₂]; exact SmoothTwoForm.flat_apply B x v w

/-- Under `generalizedTangentSectionEquiv`, `s.mapVectorField X` equals
`bFieldGauge s.twoForm (X, 0)`. -/
theorem generalizedTangentSectionEquiv_mapVectorField {H_flux : SmoothForm I M ℝ 3}
    {hH : H_flux.IsClosed} (s : (standardTwisted H_flux hH).IsotropicSplitting)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    generalizedTangentSectionEquiv (s.mapVectorField X) = bFieldGauge s.twoForm (X, 0) := by
  have hfst : (generalizedTangentSectionEquiv (s.mapVectorField X)).1 =
      (bFieldGauge s.twoForm (X, 0)).1 := by
    ext x
    exact (s.anchor_comp x (X x)).trans
      (congrFun (congrArg DFunLike.coe (bFieldGauge_fst s.twoForm (X, 0))) x).symm
  refine Prod.ext hfst ?_
  apply SmoothForm.degreeOneEquiv.injective; ext x w
  simp [degreeOneEquiv_generalizedTangentSectionEquiv_snd, bFieldGauge_snd,
    SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothBundleForm.eval₂_apply, twoForm_eval₂]

/-- The Ševera curvature `3`-form `H_s = H + d B_s ∈ Ω³(M)` of an isotropic splitting `s` of
`standardTwisted H hH`. -/
def severaThreeForm {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) : SmoothForm I M ℝ 3 :=
  H_flux + mextDerivₗ I 2 s.twoForm

/-- Definitional formula `s.severaThreeForm = H + d(s.twoForm)`. -/
theorem severaThreeForm_def {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) :
    s.severaThreeForm = H_flux + mextDerivₗ I 2 s.twoForm := by rfl

/-- Evaluating `s.severaThreeForm` on three vector fields equals `⟨⟦s X, s Y⟧_H, s Z⟩`. -/
theorem severaThreeForm_apply_vectorFields {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    s.severaThreeForm.1 x ![X x, Y x, Z x] = s.severaSectionEval X Y Z x := by
  have hp := courantPairing_generalizedTangentSectionEquiv
    ((standardTwisted H_flux hH).bracket (s.mapVectorField X) (s.mapVectorField Y))
    (s.mapVectorField Z) x
  change s.severaThreeForm.1 x ![X x, Y x, Z x] = courantFiberPairing x
    ((standardTwisted H_flux hH).bracket (s.mapVectorField X) (s.mapVectorField Y) x)
    (s.mapVectorField Z x)
  have hbr : generalizedTangentSectionEquiv
      ((standardTwisted H_flux hH).bracket (s.mapVectorField X) (s.mapVectorField Y)) =
      bFieldGauge s.twoForm (twistedDorfmanBracket s.severaThreeForm (X, 0) (Y, 0)) := by
    change generalizedTangentSectionEquiv (generalizedTangentSectionEquiv.symm
      (twistedDorfmanBracket H_flux (generalizedTangentSectionEquiv (s.mapVectorField X))
        (generalizedTangentSectionEquiv (s.mapVectorField Y)))) = _
    rw [LinearEquiv.apply_symm_apply, s.generalizedTangentSectionEquiv_mapVectorField X,
      s.generalizedTangentSectionEquiv_mapVectorField Y, twistedDorfmanBracket_bFieldGauge,
      ← severaThreeForm_def]
  rw [← hp, hbr, s.generalizedTangentSectionEquiv_mapVectorField Z, courantPairing_bFieldGauge]
  simp [courantPairing_apply, twistedDorfmanBracket_snd, twistedDorfmanBracket_fst]

/-- Every Ševera curvature `3`-form `s.severaThreeForm` is closed (`d H_s = 0`). -/
theorem isClosed_severaThreeForm {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) : s.severaThreeForm.IsClosed :=
  isClosed_add_mextDerivₗ hH s.twoForm

/-- Difference `2`-form `B = B_{s₂} - B_{s₁}` between two isotropic splittings of
`standardTwisted H hH`. -/
def splittingDiffTwoForm {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s₂ s₁ : (standardTwisted H_flux hH).IsotropicSplitting) : SmoothTwoForm I M :=
  s₂.twoForm - s₁.twoForm

theorem splittingDiffTwoForm_def {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s₂ s₁ : (standardTwisted H_flux hH).IsotropicSplitting) :
    s₂.splittingDiffTwoForm s₁ = s₂.twoForm - s₁.twoForm := by rfl

/-- Any two isotropic splittings shift the Ševera curvature `3`-form by an exact `3`-form:
`s₂.severaThreeForm = s₁.severaThreeForm + d(s₂.splittingDiffTwoForm s₁)`. -/
theorem severaThreeForm_eq_add_mextDerivₗ {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s₂ s₁ : (standardTwisted H_flux hH).IsotropicSplitting) :
    s₂.severaThreeForm = s₁.severaThreeForm + mextDerivₗ I 2 (s₂.splittingDiffTwoForm s₁) := by
  simp only [severaThreeForm_def, splittingDiffTwoForm, map_sub]; abel

/-- The Ševera de Rham cohomology class `[H_s] ∈ H^3_{dR}(M)` of an isotropic splitting `s`. -/
def severaClass {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) : deRhamCohomology I M 3 :=
  deRhamCohomology.mk I 3 ⟨s.severaThreeForm,
    (mem_closedForms (I := I) s.severaThreeForm).mpr
      ((SmoothForm.isClosed_def s.severaThreeForm).mp s.isClosed_severaThreeForm)⟩

theorem severaClass_def {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s : (standardTwisted H_flux hH).IsotropicSplitting) :
    s.severaClass = deRhamCohomology.mk I 3 ⟨s.severaThreeForm,
      (mem_closedForms (I := I) s.severaThreeForm).mpr
        ((SmoothForm.isClosed_def s.severaThreeForm).mp s.isClosed_severaThreeForm)⟩ := by rfl

/-- Independence of `[H_s] ∈ H^3_{dR}(M)` from the choice of isotropic splitting `s`. -/
theorem severaClass_eq {H_flux : SmoothForm I M ℝ 3} {hH : H_flux.IsClosed}
    (s₁ s₂ : (standardTwisted H_flux hH).IsotropicSplitting) :
    s₁.severaClass = s₂.severaClass := by
  symm
  rw [← sub_eq_zero, severaClass, severaClass, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  change s₂.severaThreeForm - s₁.severaThreeForm ∈ exactForms I M 3
  rw [exactForms_succ, s₂.severaThreeForm_eq_add_mextDerivₗ s₁, add_sub_cancel_left]
  exact ⟨s₂.splittingDiffTwoForm s₁, rfl⟩

end StandardSplittingClassification
end IsotropicSplitting

/-- **Ševera's Classification Theorem**: two closed `3`-forms `H₁` and `H₂` define
Courant-equivalent `standardTwisted` Courant algebroids on `TM ⊕ T^*M` if and only if they
represent the same class in third de Rham cohomology `deRhamCohomology I M 3`. -/
theorem nonempty_equiv_standardTwisted_iff [FiniteDimensional ℝ E] [T2Space M]
    {H₁ H₂ : SmoothForm I M ℝ 3} (hH₁ : H₁.IsClosed) (hH₂ : H₂.IsClosed) :
    Nonempty ((standardTwisted H₁ hH₁).Equiv (standardTwisted H₂ hH₂)) ↔
      deRhamCohomology.mk I 3
          ⟨H₁, (mem_closedForms (I := I) H₁).mpr ((SmoothForm.isClosed_def H₁).mp hH₁)⟩ =
        deRhamCohomology.mk I 3
          ⟨H₂, (mem_closedForms (I := I) H₂).mpr ((SmoothForm.isClosed_def H₂).mp hH₂)⟩ := by
  constructor
  · rintro ⟨Φ⟩
    let s₀ := IsotropicSplitting.ofTwoForm hH₁ 0; let s := s₀.mapEquiv Φ
    have hH_eq : H₁ = H₂ + mextDerivₗ I 2 s.twoForm := by
      rw [← sub_eq_zero]
      refine smoothForm_eq_zero_of_forall_interior_eq_zero fun X ↦
        smoothForm_eq_zero_of_forall_interior_eq_zero fun Y ↦
          smoothForm_eq_zero_of_forall_interior_eq_zero fun Z ↦ ?_
      ext x v; fin_cases v
      have h1 := s₀.severaThreeForm_apply_vectorFields X Y Z x
      have h2 := s.severaThreeForm_apply_vectorFields X Y Z x
      have h3 := congr($(s₀.severaSectionEval_mapEquiv Φ X Y Z) x)
      have hs₀ : s₀.severaThreeForm = H₁ := by simp [IsotropicSplitting.severaThreeForm_def, s₀]
      rw [hs₀] at h1; rw [IsotropicSplitting.severaThreeForm_def] at h2
      simp only [SmoothForm.interior_apply, Submodule.coe_zero, Pi.zero_apply,
        ContinuousAlternatingMap.coe_zero, Submodule.coe_sub, Pi.sub_apply,
        ContinuousAlternatingMap.sub_apply]
      exact sub_eq_zero.mpr (h1.trans (h3.symm.trans h2.symm))
    rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
    change H₁ - H₂ ∈ exactForms I M 3
    rw [exactForms_succ, hH_eq, add_sub_cancel_left]; exact ⟨s.twoForm, rfl⟩
  · intro hcoh
    rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff] at hcoh
    change H₁ - H₂ ∈ exactForms I M 3 at hcoh
    rw [exactForms_succ (I := I) (M := M) 2, LinearMap.mem_range] at hcoh
    obtain ⟨B, hB⟩ := hcoh
    obtain rfl : H₁ = H₂ + mextDerivₗ I 2 B := eq_add_of_sub_eq' hB.symm
    exact ⟨bFieldCourantEquiv hH₂ B⟩

end ExactAndSevera
end CourantAlgebroid
end SmoothManifold
end StandardGeneralizedTangent
end Manifold
