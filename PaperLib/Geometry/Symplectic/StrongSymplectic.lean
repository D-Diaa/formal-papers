module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Strong Symplectic Forms, Banach Hamiltonian Flows, and Symplectomorphisms

On a finite-dimensional smooth manifold, injectivity of the flat map
`σ♭_x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ` of a smooth two-form `σ` automatically implies invertibility of
`σ♭_x`. On infinite-dimensional Banach manifolds, fiberwise injectivity (weak nondegeneracy,
`TauCeti.SmoothTwoForm.IsNondegenerate`) and continuous linear invertibility of `σ♭_x` (strong
nondegeneracy, `TauCeti.SmoothTwoForm.IsStronglyNondegenerate`) separate into distinct notions.

Under standard Lean axioms, this module develops strong nondegeneracy and strong symplecticity on
smooth manifolds modeled on normed and Banach spaces, establishes the global contraction
equivalence, energy conservation, Hamiltonian vector-field regularity, Lie-bracket, Jacobi, and
Chernoff–Marsden Hamiltonian Lie-derivative commutator identities on strong symplectic Banach
manifolds, proves symplecticity of global and local Banach Hamiltonian flows without any
finite-dimensionality assumption, and defines `C^n` symplectomorphisms together with their
subgroup structure in `M ≃ₘ^n⟮I, I⟯ M`.

## Main declarations

* `TauCeti.SmoothTwoForm.IsStronglyNondegenerate`, `TauCeti.SmoothTwoForm.IsStronglySymplectic`,
  `TauCeti.SmoothTwoForm.IsStronglyNondegenerate.interiorEquiv`.
* `TauCeti.SmoothTwoForm.IsStronglyNondegenerate.apply_eq_of_isMIntegralCurveOn`,
  `TauCeti.SmoothTwoForm.IsStronglyNondegenerate.contMDiff_hamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.IsStronglyNondegenerate.hamiltonianVectorField_poissonBracket`,
  `TauCeti.SmoothTwoForm.IsStronglyNondegenerate.poissonBracket_jacobi`.
* `TauCeti.SmoothTwoForm.hamiltonianLieDeriv`,
  `TauCeti.SmoothTwoForm.IsStronglyNondegenerate.hamiltonianLieDeriv_comm`,
  `TauCeti.SmoothTwoForm.mlieDerivForm_eq_zero_of_isHamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.mpullback_eq_of_isHamiltonianVectorField_flow`,
  `TauCeti.SmoothTwoForm.mpullback_eq_of_isHamiltonianVectorField_localFlow`.
* `TauCeti.SmoothTwoForm.IsSymplectomorphism`,
  `TauCeti.SmoothTwoForm.isSymplectomorphism_iff_eval₂_mfderiv`,
  `TauCeti.SmoothTwoForm.symplectomorphismSubgroup`.
-/

@[expose] public section

noncomputable section

open TauCeti Bundle VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

section StrongSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-! ### Strong nondegeneracy and strong symplecticity -/

/-- A smooth two-form `σ` on a manifold `M` is **strongly nondegenerate** if at every point `x`
its flat map `σ.flat x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ` is invertible as a continuous linear map. -/
def IsStronglyNondegenerate (σ : SmoothTwoForm I M) : Prop := ∀ x, (σ.flat x).IsInvertible

theorem isStronglyNondegenerate_def (σ : SmoothTwoForm I M) :
    σ.IsStronglyNondegenerate = ∀ x, (σ.flat x).IsInvertible := rfl

@[grind =]
theorem isStronglyNondegenerate_iff :
    σ.IsStronglyNondegenerate ↔ ∀ x, (σ.flat x).IsInvertible := Iff.rfl

/-- At each point, the flat map of a strongly nondegenerate two-form is invertible. -/
theorem IsStronglyNondegenerate.isInvertible_flat (h : σ.IsStronglyNondegenerate) (x : M) :
    (σ.flat x).IsInvertible := h x

/-- Strong nondegeneracy implies weak (fiberwise) nondegeneracy on any normed model space. -/
theorem IsStronglyNondegenerate.isNondegenerate (h : σ.IsStronglyNondegenerate) :
    σ.IsNondegenerate := by
  rw [isNondegenerate_iff_separatingLeft]
  intro x v hv
  refine (h.isInvertible_flat x).injective ?_
  ext w; simpa using hv w

/-- On a finite-dimensional manifold, strong and fiberwise nondegeneracy coincide. -/
theorem isStronglyNondegenerate_iff_isNondegenerate [FiniteDimensional ℝ E] :
    σ.IsStronglyNondegenerate ↔ σ.IsNondegenerate :=
  isNondegenerate_iff_isInvertible_flat.symm

/-- A smooth two-form `σ` is **strongly symplectic** when it is closed and strongly nondegenerate.
On infinite-dimensional Banach manifolds, this strengthens `TauCeti.SmoothTwoForm.IsSymplectic` by
requiring `σ.flat x` to be a topological linear isomorphism onto the continuous dual fiber. -/
structure IsStronglySymplectic (σ : SmoothTwoForm I M) : Prop where
  /-- A strongly symplectic two-form is closed. -/
  isClosed : σ.IsClosed
  /-- A strongly symplectic two-form is strongly nondegenerate. -/
  isStronglyNondegenerate : σ.IsStronglyNondegenerate

@[simp, grind =]
theorem isStronglySymplectic_iff :
    σ.IsStronglySymplectic ↔ σ.IsClosed ∧ σ.IsStronglyNondegenerate :=
  ⟨fun h ↦ ⟨h.isClosed, h.isStronglyNondegenerate⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every strongly symplectic smooth two-form is (weakly) symplectic. -/
theorem IsStronglySymplectic.isSymplectic (h : σ.IsStronglySymplectic) : σ.IsSymplectic :=
  ⟨h.isClosed, h.isStronglyNondegenerate.isNondegenerate⟩

/-- On a finite-dimensional manifold, strong symplecticity and symplecticity are equivalent. -/
theorem isStronglySymplectic_iff_isSymplectic [FiniteDimensional ℝ E] :
    σ.IsStronglySymplectic ↔ σ.IsSymplectic :=
  ⟨IsStronglySymplectic.isSymplectic,
    fun h ↦ ⟨h.isClosed, isStronglyNondegenerate_iff_isNondegenerate.mpr h.isNondegenerate⟩⟩

/-! ### Strong Banach contraction, Hamiltonian vector fields, energy conservation, and brackets -/

namespace IsStronglyNondegenerate

section Pointwise

variable (h : σ.IsStronglyNondegenerate) {f g : M → ℝ} {X : (x : M) → TangentSpace I x}
include h

/-- Applying the flat map to the Hamiltonian vector field recovers `df`. -/
@[simp]
theorem flat_hamiltonianVectorField (f : M → ℝ) (x : M) :
    σ.flat x (σ.hamiltonianVectorField f x) = mvfderiv I f x := by
  rw [hamiltonianVectorField_def]; exact (h.isInvertible_flat x).self_apply_inverse _

/-- For a strongly nondegenerate two-form, `X_f(x) = 0` precisely at critical points of `f`. -/
theorem hamiltonianVectorField_eq_zero_iff {x : M} :
    σ.hamiltonianVectorField f x = 0 ↔ mvfderiv I f x = 0 := by
  rw [← h.flat_hamiltonianVectorField f x]
  exact (map_eq_zero_iff _ (h.isInvertible_flat x).injective).symm

/-- Contracting a strongly nondegenerate two-form with `X_f` produces `df`. -/
theorem eval₂_hamiltonianVectorField (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (σ.hamiltonianVectorField f x) v = mvfderiv I f x v := by
  rw [← flat_apply, h.flat_hamiltonianVectorField]

@[simp]
theorem apply_hamiltonianVectorField (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    σ.1 x ![σ.hamiltonianVectorField f x, v] = mvfderiv I f x v := by
  rw [← SmoothBundleForm.eval₂_apply, h.eval₂_hamiltonianVectorField]

/-- For a strongly nondegenerate two-form, `X_f` satisfies `ι_{X_f} σ = df`. -/
theorem isHamiltonianVectorField_hamiltonianVectorField (f : M → ℝ) :
    σ.IsHamiltonianVectorField f (σ.hamiltonianVectorField f) :=
  isHamiltonianVectorField_iff.mpr (h.eval₂_hamiltonianVectorField f)

/-- Existence and uniqueness of Hamiltonian vector fields for strongly nondegenerate two-forms
without any finite-dimensionality assumption: `X_f` is the unique field with `ι_X σ = df`. -/
theorem isHamiltonianVectorField_iff_eq :
    σ.IsHamiltonianVectorField f X ↔ X = σ.hamiltonianVectorField f := by
  refine ⟨fun hX ↦ funext fun x ↦ (h.isInvertible_flat x).injective ?_,
    fun hX ↦ hX ▸ h.isHamiltonianVectorField_hamiltonianVectorField f⟩
  rw [h.flat_hamiltonianVectorField, isHamiltonianVectorField_iff_flat.1 hX x]

/-- For a strongly nondegenerate two-form, `{f, g} = df(X_g)`. -/
theorem poissonBracket_eq_mvfderiv (f g : M → ℝ) (x : M) :
    σ.poissonBracket f g x = mvfderiv I f x (σ.hamiltonianVectorField g x) := by
  rw [poissonBracket_def]; exact h.eval₂_hamiltonianVectorField f x _

/-- For a strongly nondegenerate two-form, `{f, g} = -dg(X_f)`. -/
theorem poissonBracket_eq_neg_mvfderiv (f g : M → ℝ) (x : M) :
    σ.poissonBracket f g x = -mvfderiv I g x (σ.hamiltonianVectorField f x) := by
  rw [← neg_poissonBracket, h.poissonBracket_eq_mvfderiv]

/-- **Energy conservation on a preconnected time set** for a strongly nondegenerate two-form. -/
theorem apply_eq_of_isMIntegralCurveOn {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField f) s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) :=
  (h.isHamiltonianVectorField_hamiltonianVectorField f).apply_eq_of_isMIntegralCurveOn
    hs hγ hf ht₀ ht

/-- **Global energy conservation** for a strongly nondegenerate two-form. -/
theorem apply_eq_of_isMIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField f))
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t)) (s t : ℝ) :
    f (γ t) = f (γ s) :=
  (h.isHamiltonianVectorField_hamiltonianVectorField f).apply_eq_of_isMIntegralCurve hγ hf s t

end Pointwise

section Banach

/-- On a Banach manifold, the pointwise inverses `(σ.flat x).inverse` of a strongly nondegenerate
smooth two-form `σ` form a smooth section of `Hom(T*M, TM)`. -/
theorem contMDiff_inverse_flat [CompleteSpace E] (h : σ.IsStronglyNondegenerate) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] TangentSpace I y)
        x (σ.flat x).inverse) :=
  ContMDiff.clm_bundle_inverse (b := fun x ↦ x) (ϕ := fun x ↦ σ.flat x) σ.contMDiff_flat
    h.isInvertible_flat

/-- On a smooth Banach manifold carrying a strongly nondegenerate two-form `σ`, contraction
`X ↦ ι_X σ` is an `ℝ`-linear equivalence between smooth vector fields and smooth one-forms. -/
def interiorEquiv [CompleteSpace E] (h : σ.IsStronglyNondegenerate) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ ≃ₗ[ℝ] SmoothForm I M ℝ 1 where
  __ := σ.interiorₗ
  invFun α := ⟨fun x ↦ (σ.flat x).inverse (SmoothForm.degreeOneEquiv α x),
    (h.contMDiff_inverse_flat).clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff⟩
  left_inv X := ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.toFun_eq_coe, degreeOneEquiv_interiorₗ]
    exact (h.isInvertible_flat x).inverse_apply_self (X x)
  right_inv α := SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.toFun_eq_coe, degreeOneEquiv_interiorₗ]
    exact (h.isInvertible_flat x).self_apply_inverse _

@[simp]
theorem interiorEquiv_apply [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : h.interiorEquiv X = σ.interiorₗ X := rfl

@[simp]
theorem interiorEquiv_symm_apply [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
    (α : SmoothForm I M ℝ 1) (x : M) :
    h.interiorEquiv.symm α x = (σ.flat x).inverse (SmoothForm.degreeOneEquiv α x) := rfl

@[simp]
theorem interiorₗ_interiorEquiv_symm [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
    (α : SmoothForm I M ℝ 1) : σ.interiorₗ (h.interiorEquiv.symm α) = α :=
  h.interiorEquiv.apply_symm_apply α

variable [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
include h

omit [CompleteSpace E] h in
private theorem contMDiffAt_totalSpaceMk_mvfderiv {n : WithTop ℕ∞} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (mvfderiv I f y)) x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hf' : ContMDiffAt (I.prod I) 𝓘(ℝ) (n + 1) (fun p : M × M ↦ f p.2) (x, x) :=
    hf.comp (x, x) contMDiffAt_snd
  have hd := ContMDiffAt.mfderiv (fun _ : M ↦ f) id hf' contMDiffAt_id le_rfl
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- Local `C^n` regularity of the Hamiltonian vector field on a Banach manifold: if `f` is
`C^(n + 1)` at `x`, then `X_f` is `C^n` at `x` for `n ≤ ∞`. -/
theorem contMDiffAt_hamiltonianVectorField {n : WithTop ℕ∞} (hn : n ≤ ∞) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I I.tangent n (T% (σ.hamiltonianVectorField f)) x := by
  have h1 := (((h.contMDiff_inverse_flat).of_le hn) x).clm_bundle_apply
    (contMDiffAt_totalSpaceMk_mvfderiv hf)
  have heq :
      (fun y : M ↦ (⟨y, σ.hamiltonianVectorField f y⟩ : TangentBundle I M)) =
        fun y ↦ TotalSpace.mk' E (E := TangentSpace I) y ((σ.flat y).inverse (mvfderiv I f y)) :=
    funext fun y ↦ congrArg (TotalSpace.mk' E y) (σ.hamiltonianVectorField_def f y)
  rwa [heq]

/-- Global `C^n` regularity of the Hamiltonian vector field on a Banach manifold. -/
theorem contMDiff_hamiltonianVectorField {n : WithTop ℕ∞} (hn : n ≤ ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (T% (σ.hamiltonianVectorField f)) :=
  fun x ↦ h.contMDiffAt_hamiltonianVectorField hn (hf x)

/-- Joint `C^n` regularity of the Hamiltonian vector fields of a jointly `C^(n + 1)` family. -/
theorem contMDiff_hamiltonianVectorField_uncurry {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ}
    (hH : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H)) :
    ContMDiff (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) := by
  have h1 := (((h.contMDiff_inverse_flat).of_le hn).comp
    contMDiff_snd).clm_bundle_apply hH.contMDiff_totalSpaceMk_mvfderiv_uncurry
  have heq :
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) =
        fun q ↦ TotalSpace.mk' E (E := TangentSpace I) q.2
          ((σ.flat q.2).inverse (mvfderiv I (H q.1) q.2)) :=
    funext fun q ↦ congrArg (TotalSpace.mk' E q.2) (σ.hamiltonianVectorField_def (H q.1) q.2)
  rwa [heq]

/-- If `f` is `C²` at `x` on a Banach manifold with strongly nondegenerate `σ`, then `X_f` is
differentiable at `x`. -/
theorem mdifferentiableAt_hamiltonianVectorField {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDifferentiableAt I I.tangent
      (fun y ↦ (σ.hamiltonianVectorField f y : TangentBundle I M)) x :=
  (h.contMDiffAt_hamiltonianVectorField (n := 1) (by simp)
    (by simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hf)).mdifferentiableAt
    one_ne_zero

/-- If `f` is `C²` on a Banach manifold with strongly nondegenerate `σ`, then `X_f` is
differentiable on `M`. -/
theorem mdifferentiable_hamiltonianVectorField {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    MDifferentiable I I.tangent (fun y ↦ (σ.hamiltonianVectorField f y : TangentBundle I M)) :=
  fun x ↦ h.mdifferentiableAt_hamiltonianVectorField (hf x)

/-- On a Banach manifold with strongly nondegenerate `σ`, the Poisson bracket of `C^(n + 1)`
functions is `C^n` for `n ≤ ∞`. -/
theorem contMDiff_poissonBracket {n : WithTop ℕ∞} (hn : n ≤ ∞) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hg : ContMDiff I 𝓘(ℝ) (n + 1) g) :
    ContMDiff I 𝓘(ℝ) n (σ.poissonBracket f g) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [funext (h.poissonBracket_eq_mvfderiv f g)]
  exact (hf.contMDiff_mvfderiv_apply le_rfl).comp (h.contMDiff_hamiltonianVectorField hn hg)

/-- Pointwise Lie-bracket identity `X_{{f, g}}(x) = -[X_f, X_g](x)` on a strong symplectic Banach
manifold. -/
theorem hamiltonianVectorField_poissonBracket_apply (hσ : σ.IsClosed) {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    σ.hamiltonianVectorField (σ.poissonBracket f g) x =
      -mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) x := by
  refine (h.isInvertible_flat x).injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [h.flat_hamiltonianVectorField, map_neg, neg_apply, flat_apply]
  have hfg : σ.poissonBracket f g = fun y ↦
      SmoothBundleForm.eval₂ σ y (σ.hamiltonianVectorField f y) (σ.hamiltonianVectorField g y) :=
    funext (σ.poissonBracket_def f g)
  rw [hfg, (h.isHamiltonianVectorField_hamiltonianVectorField f).mvfderiv_eval₂ hσ
    (h.isHamiltonianVectorField_hamiltonianVectorField g) hf hg
    (h.mdifferentiableAt_hamiltonianVectorField hf)
    (h.mdifferentiableAt_hamiltonianVectorField hg)]

/-- Global Lie-bracket identity `X_{{f, g}} = -[X_f, X_g]` on a strong symplectic Banach
manifold. -/
theorem hamiltonianVectorField_poissonBracket (hσ : σ.IsClosed) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    σ.hamiltonianVectorField (σ.poissonBracket f g) =
      -mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) :=
  funext fun x ↦ h.hamiltonianVectorField_poissonBracket_apply hσ (hf x) (hg x)

/-- Pointwise nested Poisson-bracket identity `{f, {g, k}}(x) = {{f, g}, k}(x) - {{f, k}, g}(x)`. -/
theorem poissonBracket_poissonBracket_at (hσ : σ.IsClosed) {f g k : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hk : ContMDiffAt I 𝓘(ℝ) 2 k x) :
    σ.poissonBracket f (σ.poissonBracket g k) x =
      σ.poissonBracket (σ.poissonBracket f g) k x -
        σ.poissonBracket (σ.poissonBracket f k) g x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hfk : σ.poissonBracket f k = fun y ↦ mvfderiv I f y (σ.hamiltonianVectorField k y) :=
    funext (h.poissonBracket_eq_mvfderiv f k)
  have hfg : σ.poissonBracket f g = fun y ↦ mvfderiv I f y (σ.hamiltonianVectorField g y) :=
    funext (h.poissonBracket_eq_mvfderiv f g)
  rw [h.poissonBracket_eq_mvfderiv, h.hamiltonianVectorField_poissonBracket_apply hσ hg hk,
    map_neg, mvfderiv_mlieBracket hf (by simp) (h.mdifferentiableAt_hamiltonianVectorField hg)
      (h.mdifferentiableAt_hamiltonianVectorField hk), h.poissonBracket_eq_mvfderiv,
    h.poissonBracket_eq_mvfderiv, ← hfk, ← hfg]; ring

/-- Global nested Poisson-bracket identity `{f, {g, k}} = {{f, g}, k} - {{f, k}, g}`. -/
theorem poissonBracket_poissonBracket (hσ : σ.IsClosed) {f g k : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (hk : ContMDiff I 𝓘(ℝ) 2 k) (x : M) :
    σ.poissonBracket f (σ.poissonBracket g k) x =
      σ.poissonBracket (σ.poissonBracket f g) k x -
        σ.poissonBracket (σ.poissonBracket f k) g x :=
  h.poissonBracket_poissonBracket_at hσ (hf x) (hg x) (hk x)

/-- Pointwise Jacobi identity `{f, {g, k}}(x) + {g, {k, f}}(x) + {k, {f, g}}(x) = 0`. -/
theorem poissonBracket_jacobi_at (hσ : σ.IsClosed) {f g k : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hk : ContMDiffAt I 𝓘(ℝ) 2 k x) :
    σ.poissonBracket f (σ.poissonBracket g k) x + σ.poissonBracket g (σ.poissonBracket k f) x +
      σ.poissonBracket k (σ.poissonBracket f g) x = 0 := by
  have hkf : σ.poissonBracket k f = -σ.poissonBracket f k :=
    funext fun y ↦ by rw [Pi.neg_apply, neg_poissonBracket]
  rw [h.poissonBracket_poissonBracket_at hσ hf hg hk, hkf, poissonBracket_neg_right,
    ← neg_poissonBracket, ← neg_poissonBracket σ (σ.poissonBracket f k)]; ring

/-- The **Jacobi identity** `{f, {g, k}} + {g, {k, f}} + {k, {f, g}} = 0` on a Banach manifold. -/
theorem poissonBracket_jacobi (hσ : σ.IsClosed) {f g k : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (hk : ContMDiff I 𝓘(ℝ) 2 k) (x : M) :
    σ.poissonBracket f (σ.poissonBracket g k) x + σ.poissonBracket g (σ.poissonBracket k f) x +
      σ.poissonBracket k (σ.poissonBracket f g) x = 0 :=
  h.poissonBracket_jacobi_at hσ (hf x) (hg x) (hk x)

end Banach

end IsStronglyNondegenerate

/-! ### Hamiltonian Lie-derivative operator and commutator -/

/-- The **Hamiltonian Lie-derivative operator** `ℒ_F A = {A, F}` associated with a smooth two-form
`σ` and Hamiltonian `F : M → ℝ`, acting on an observable `A : M → ℝ`. When `σ` is strongly
nondegenerate, `(ℒ_F A)(x) = dA_x(X_F(x))`. -/
def hamiltonianLieDeriv (σ : SmoothTwoForm I M) (F A : M → ℝ) (x : M) : ℝ :=
  σ.poissonBracket A F x

theorem hamiltonianLieDeriv_def (σ : SmoothTwoForm I M) (F A : M → ℝ) :
    σ.hamiltonianLieDeriv F A = σ.poissonBracket A F := rfl

@[grind =]
theorem hamiltonianLieDeriv_apply (σ : SmoothTwoForm I M) (F A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv F A x = σ.poissonBracket A F x := rfl

@[simp]
theorem hamiltonianLieDeriv_self (σ : SmoothTwoForm I M) (F : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv F F x = 0 := σ.poissonBracket_self F x

@[simp]
theorem hamiltonianLieDeriv_const_left (σ : SmoothTwoForm I M) (c : ℝ) (A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv (fun _ ↦ c) A x = 0 := σ.poissonBracket_const_right A c x

@[simp]
theorem hamiltonianLieDeriv_const_right (σ : SmoothTwoForm I M) (F : M → ℝ) (c : ℝ) (x : M) :
    σ.hamiltonianLieDeriv F (fun _ ↦ c) x = 0 := σ.poissonBracket_const_left c F x

/-- Additivity of `hamiltonianLieDeriv` in the Hamiltonian argument. -/
theorem hamiltonianLieDeriv_add_left {F G A : M → ℝ} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ) F x) (hG : MDifferentiableAt I 𝓘(ℝ) G x) :
    σ.hamiltonianLieDeriv (F + G) A x =
      σ.hamiltonianLieDeriv F A x + σ.hamiltonianLieDeriv G A x :=
  σ.poissonBracket_add_right hF hG

/-- Additivity of `hamiltonianLieDeriv` in the observable argument. -/
theorem hamiltonianLieDeriv_add_right {F A B : M → ℝ} {x : M}
    (hA : MDifferentiableAt I 𝓘(ℝ) A x) (hB : MDifferentiableAt I 𝓘(ℝ) B x) :
    σ.hamiltonianLieDeriv F (A + B) x =
      σ.hamiltonianLieDeriv F A x + σ.hamiltonianLieDeriv F B x :=
  σ.poissonBracket_add_left hA hB

/-- Subtractivity of `hamiltonianLieDeriv` in the Hamiltonian argument. -/
theorem hamiltonianLieDeriv_sub_left {F G A : M → ℝ} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ) F x) (hG : MDifferentiableAt I 𝓘(ℝ) G x) :
    σ.hamiltonianLieDeriv (F - G) A x =
      σ.hamiltonianLieDeriv F A x - σ.hamiltonianLieDeriv G A x :=
  σ.poissonBracket_sub_right hF hG

/-- Subtractivity of `hamiltonianLieDeriv` in the observable argument. -/
theorem hamiltonianLieDeriv_sub_right {F A B : M → ℝ} {x : M}
    (hA : MDifferentiableAt I 𝓘(ℝ) A x) (hB : MDifferentiableAt I 𝓘(ℝ) B x) :
    σ.hamiltonianLieDeriv F (A - B) x =
      σ.hamiltonianLieDeriv F A x - σ.hamiltonianLieDeriv F B x :=
  σ.poissonBracket_sub_left hA hB

@[simp]
theorem hamiltonianLieDeriv_neg_left (F A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv (-F) A x = -σ.hamiltonianLieDeriv F A x := σ.poissonBracket_neg_right x

@[simp]
theorem hamiltonianLieDeriv_neg_right (F A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv F (-A) x = -σ.hamiltonianLieDeriv F A x := σ.poissonBracket_neg_left x

/-- Scaling the Hamiltonian by a real constant scales `hamiltonianLieDeriv`. -/
theorem hamiltonianLieDeriv_const_smul_left (c : ℝ) (F A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv (c • F) A x = c • σ.hamiltonianLieDeriv F A x :=
  σ.poissonBracket_const_smul_right c x

/-- Scaling the observable by a real constant scales `hamiltonianLieDeriv`. -/
theorem hamiltonianLieDeriv_const_smul_right (c : ℝ) (F A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv F (c • A) x = c • σ.hamiltonianLieDeriv F A x :=
  σ.poissonBracket_const_smul_left c x

namespace IsStronglyNondegenerate

/-- For a strongly nondegenerate two-form, `ℒ_F A(x) = dA_x(X_F(x))`. -/
theorem hamiltonianLieDeriv_eq_mvfderiv (h : σ.IsStronglyNondegenerate) (F A : M → ℝ) (x : M) :
    σ.hamiltonianLieDeriv F A x = mvfderiv I A x (σ.hamiltonianVectorField F x) :=
  h.poissonBracket_eq_mvfderiv A F x

/-- Local **Chernoff–Marsden Hamiltonian Lie-derivative commutator identity** on a strong
symplectic Banach manifold: `ℒ_F(ℒ_G A)(x) - ℒ_G(ℒ_F A)(x) = ℒ_{{G, F}} A(x)` for `F, G, A` `C²`
at `x`. -/
theorem hamiltonianLieDeriv_comm_at [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
    (hσ : σ.IsClosed) {F G A : M → ℝ} {x : M}
    (hF : ContMDiffAt I 𝓘(ℝ) 2 F x) (hG : ContMDiffAt I 𝓘(ℝ) 2 G x)
    (hA : ContMDiffAt I 𝓘(ℝ) 2 A x) :
    σ.hamiltonianLieDeriv F (σ.hamiltonianLieDeriv G A) x -
        σ.hamiltonianLieDeriv G (σ.hamiltonianLieDeriv F A) x =
      σ.hamiltonianLieDeriv (σ.poissonBracket G F) A x :=
  (h.poissonBracket_poissonBracket_at hσ hA hG hF).symm

/-- Open-neighborhood **Hamiltonian Lie-derivative commutator identity** on a strong symplectic
Banach manifold for `F, G, A` `C²` on an open set `U` containing `x`. -/
theorem hamiltonianLieDeriv_comm_on [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
    (hσ : σ.IsClosed) {F G A : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hF : ContMDiffOn I 𝓘(ℝ) 2 F U) (hG : ContMDiffOn I 𝓘(ℝ) 2 G U)
    (hA : ContMDiffOn I 𝓘(ℝ) 2 A U) :
    σ.hamiltonianLieDeriv F (σ.hamiltonianLieDeriv G A) x -
        σ.hamiltonianLieDeriv G (σ.hamiltonianLieDeriv F A) x =
      σ.hamiltonianLieDeriv (σ.poissonBracket G F) A x :=
  h.hamiltonianLieDeriv_comm_at hσ (hF.contMDiffAt (hU.mem_nhds hx))
    (hG.contMDiffAt (hU.mem_nhds hx)) (hA.contMDiffAt (hU.mem_nhds hx))

/-- Global **Chernoff–Marsden Hamiltonian Lie-derivative commutator identity** on a strong
symplectic Banach manifold for `C²` functions `F, G, A : M → ℝ`. -/
theorem hamiltonianLieDeriv_comm [CompleteSpace E] (h : σ.IsStronglyNondegenerate)
    (hσ : σ.IsClosed) {F G A : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (hG : ContMDiff I 𝓘(ℝ) 2 G) (hA : ContMDiff I 𝓘(ℝ) 2 A)
    (x : M) :
    σ.hamiltonianLieDeriv F (σ.hamiltonianLieDeriv G A) x -
        σ.hamiltonianLieDeriv G (σ.hamiltonianLieDeriv F A) x =
      σ.hamiltonianLieDeriv (σ.poissonBracket G F) A x :=
  h.hamiltonianLieDeriv_comm_at hσ (hF x) (hG x) (hA x)

end IsStronglyNondegenerate

/-! ### Symplecticity of global and local Banach Hamiltonian flows -/

/-- **Cartan vanishing of the Lie derivative along a Hamiltonian vector field**: on any smooth
manifold modeled on a normed space `E`, if `σ` is closed, `H : M → ℝ` is `C²`, and `X` is a
differentiable Hamiltonian vector field for `H`, then `L_X σ = 0`. -/
theorem mlieDerivForm_eq_zero_of_isHamiltonianVectorField (hσ : σ.IsClosed) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hX : σ.IsHamiltonianVectorField H X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) :
    mlieDerivForm X σ.1 = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior hXd hσ,
    isHamiltonianVectorField_iff_interior_eq.mp hX, mextDeriv_mextDeriv_ofFunction hH]

/-- On a strong symplectic Banach manifold, the Lie derivative of `σ` along the Hamiltonian vector
field of any `C²` function vanishes. -/
theorem IsStronglyNondegenerate.mlieDerivForm_hamiltonianVectorField_eq_zero [CompleteSpace E]
    (h : σ.IsStronglyNondegenerate) (hσ : σ.IsClosed) {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) 2 H) :
    mlieDerivForm (σ.hamiltonianVectorField H) σ.1 = 0 :=
  σ.mlieDerivForm_eq_zero_of_isHamiltonianVectorField hσ hH
    (h.isHamiltonianVectorField_hamiltonianVectorField H)
    (h.mdifferentiable_hamiltonianVectorField hH)

/-- **Global Banach Hamiltonian flow symplecticity**: on a boundaryless smooth manifold, if `σ` is
closed, `X` is a differentiable Hamiltonian field of a `C²` Hamiltonian `H`, and `Φ` is a jointly
`C²` global flow of `X`, then `(Φ t)^* σ = σ`. -/
theorem mpullback_eq_of_isHamiltonianVectorField_flow [I.Boundaryless] (hσ : σ.IsClosed)
    {H : M → ℝ} {X : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hH : ContMDiff I 𝓘(ℝ) 2 H) (hX : σ.IsHamiltonianVectorField H X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hΦ_zero : ∀ x, Φ 0 x = x) (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hΦ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ))
    (hΦ_vel : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x))))
    (t : ℝ) :
    TauCeti.mpullback I I (Φ t) σ.1 = σ.1 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have h0 (y : M) :
      HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun u ↦ TauCeti.mpullback I I (Φ u) σ.1 y)
        (mlieDerivForm X σ.1 y) 0 :=
    hasDerivAt_mpullback_of_eq_id (ψ := Φ) (V := X) (t := 0) y
      (Filter.Eventually.of_forall hΦ_zero) (hΦ_smooth (0, y))
      (Filter.Eventually.of_forall fun z ↦ hΦ_vel 0 z) (σ.mdifferentiable y)
  have hd (s : ℝ) (x : M) :
      HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun u ↦ TauCeti.mpullback I I (Φ u) σ.1 x)
        (TauCeti.mpullback I I (Φ s) (mlieDerivForm X σ.1) x) s := by
    refine hasDerivAt_mpullback_of_eq_comp (ψ := Φ) (χ := fun u ↦ Φ (u - s))
      (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun y ↦ by
        simp [← hΦ_add])
      (((hΦ_smooth.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt two_ne_zero)
      (Filter.Eventually.of_forall fun u ↦
        ((hΦ_smooth.comp (contMDiff_const.prodMk contMDiff_id)) (Φ s x)).mdifferentiableAt
          two_ne_zero)
      (HasDerivAt.comp_sub_const (x := s) (a := s) (by simpa only [sub_self] using h0 (Φ s x)))
  have heq := mpullback_eq_of_forall_mlieDerivForm_eq_zero (V := fun _ ↦ X) hd
    (fun _ ↦ σ.mlieDerivForm_eq_zero_of_isHamiltonianVectorField hσ hH hX hXd) t 0
  rwa [show Φ 0 = id from funext hΦ_zero, TauCeti.mpullback_id] at heq

/-- **Local Banach Hamiltonian flow symplecticity**: on a boundaryless smooth manifold modeled on
a normed space `E`, let `Φ : ℝ → M → M` be a `C²` local flow of a differentiable Hamiltonian
vector field `X` of a `C²` Hamiltonian `H` on an open domain `D ⊆ ℝ × M`. For any `x : M` and any
preconnected `J ⊆ ℝ` with `0 ∈ J` and `J × {x} ⊆ D`, `((Φ t)^* σ)_x = σ_x` for all `t ∈ J`. -/
theorem mpullback_eq_of_isHamiltonianVectorField_localFlow [I.Boundaryless] (hσ : σ.IsClosed)
    {H : M → ℝ} {X : (x : M) → TangentSpace I x} {Φ : ℝ → M → M} {D : Set (ℝ × M)} {J : Set ℝ}
    {x : M} (hH : ContMDiff I 𝓘(ℝ) 2 H) (hX : σ.IsHamiltonianVectorField H X)
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hD : IsOpen D) (hΦ_zero : ∀ z, (0, z) ∈ D → Φ 0 z = z)
    (hΦ_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ) D)
    (hΦ_semiflow : ∀ s z, (s, z) ∈ D → (0, Φ s z) ∈ D ∧
      ∀ᶠ u in 𝓝 s, (fun y ↦ Φ u y) =ᶠ[𝓝 z] fun y ↦ Φ (u - s) (Φ s y))
    (hΦ_vel : ∀ t z, (t, z) ∈ D → HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u z) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t z))))
    (hJ : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J) (hJD : ∀ t ∈ J, (t, x) ∈ D)
    {t : ℝ} (ht : t ∈ J) :
    TauCeti.mpullback I I (Φ t) σ.1 x = σ.1 x := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hL := σ.mlieDerivForm_eq_zero_of_isHamiltonianVectorField hσ hH hX hXd
  set P : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ := fun u ↦ TauCeti.mpullback I I (Φ u) σ.1 x
  have hP (s : ℝ) (hs : s ∈ J) : HasDerivAt P 0 s := by
    have hsD : (s, x) ∈ D := hJD s hs
    have h0D : (0, Φ s x) ∈ D := (hΦ_semiflow s x hsD).1
    have hnhds_y : ∀ᶠ z in 𝓝 (Φ s x), (0, z) ∈ D :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hD.mem_nhds h0D)
    have h0 : HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun w ↦ TauCeti.mpullback I I (Φ w) σ.1 (Φ s x)) (mlieDerivForm X σ.1 (Φ s x)) 0 :=
      hasDerivAt_mpullback_of_eq_id (ψ := Φ) (V := X) (t := 0) (Φ s x)
        (hnhds_y.mono hΦ_zero) (hΦ_smooth.contMDiffAt (hD.mem_nhds h0D))
        (hnhds_y.mono fun z hz ↦ hΦ_vel 0 z hz) (σ.mdifferentiable (Φ s x))
    have hslice {w : ℝ} {z : M} (hwz : (w, z) ∈ D) : MDifferentiableAt I I (Φ w) z :=
      (((hΦ_smooth.contMDiffAt (hD.mem_nhds hwz)).comp z
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt two_ne_zero)
    have hnhds_u : ∀ᶠ u in 𝓝 s, (u - s, Φ s x) ∈ D := by
      have hsub : Filter.Tendsto (fun u : ℝ ↦ (u - s, Φ s x)) (𝓝 s) (𝓝 (0, Φ s x)) := by
        simpa only [sub_self] using
          ((continuous_sub_right s).prodMk continuous_const).tendsto s
      exact hsub.eventually (hD.mem_nhds h0D)
    have hd := hasDerivAt_mpullback_of_eq_comp (ψ := Φ) (χ := fun u ↦ Φ (u - s))
      (hΦ_semiflow s x hsD).2 (hslice hsD) (hnhds_u.mono fun _ hu ↦ hslice hu)
      (HasDerivAt.comp_sub_const (x := s) (a := s) (by simpa only [sub_self] using h0))
    rwa [hL, TauCeti.mpullback_zero] at hd
  have hle := hJ.ordConnected.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hP s hs).hasDerivWithinAt) (C := 0) (fun _ _ ↦ by simp) hJ0 ht
  have hPt0 : P t = P 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))
  have hid0 : Φ 0 =ᶠ[𝓝 x] id :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hD.mem_nhds (hJD 0 hJ0))).mono hΦ_zero
  rw [show TauCeti.mpullback I I (Φ t) σ.1 x = P t from rfl, hPt0]
  change TauCeti.mpullback I I (Φ 0) σ.1 x = σ.1 x
  rw [hid0.mpullback_eq, TauCeti.mpullback_id]

/-- Global flow symplecticity for the canonical Hamiltonian vector field on a strong symplectic
Banach manifold. -/
theorem IsStronglyNondegenerate.mpullback_eq_of_hamiltonianVectorField_flow
    [CompleteSpace E] [I.Boundaryless] (h : σ.IsStronglyNondegenerate) (hσ : σ.IsClosed)
    {H : M → ℝ} {Φ : ℝ → M → M} (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hΦ_zero : ∀ x, Φ 0 x = x) (hΦ_add : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (hΦ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ))
    (hΦ_vel : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H (Φ t x))))
    (t : ℝ) :
    TauCeti.mpullback I I (Φ t) σ.1 = σ.1 :=
  σ.mpullback_eq_of_isHamiltonianVectorField_flow hσ hH
    (h.isHamiltonianVectorField_hamiltonianVectorField H)
    (h.mdifferentiable_hamiltonianVectorField hH) hΦ_zero hΦ_add hΦ_smooth hΦ_vel t

/-- Local flow symplecticity for the canonical Hamiltonian vector field on a strong symplectic
Banach manifold. -/
theorem IsStronglyNondegenerate.mpullback_eq_of_hamiltonianVectorField_localFlow
    [CompleteSpace E] [I.Boundaryless] (h : σ.IsStronglyNondegenerate) (hσ : σ.IsClosed)
    {H : M → ℝ} {Φ : ℝ → M → M} {D : Set (ℝ × M)} {J : Set ℝ} {x : M}
    (hH : ContMDiff I 𝓘(ℝ) 2 H) (hD : IsOpen D) (hΦ_zero : ∀ z, (0, z) ∈ D → Φ 0 z = z)
    (hΦ_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry Φ) D)
    (hΦ_semiflow : ∀ s z, (s, z) ∈ D → (0, Φ s z) ∈ D ∧
      ∀ᶠ u in 𝓝 s, (fun y ↦ Φ u y) =ᶠ[𝓝 z] fun y ↦ Φ (u - s) (Φ s y))
    (hΦ_vel : ∀ t z, (t, z) ∈ D → HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ Φ u z) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField H (Φ t z))))
    (hJ : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J) (hJD : ∀ t ∈ J, (t, x) ∈ D)
    {t : ℝ} (ht : t ∈ J) :
    TauCeti.mpullback I I (Φ t) σ.1 x = σ.1 x :=
  σ.mpullback_eq_of_isHamiltonianVectorField_localFlow hσ hH
    (h.isHamiltonianVectorField_hamiltonianVectorField H)
    (h.mdifferentiable_hamiltonianVectorField hH) hD hΦ_zero hΦ_smooth hΦ_semiflow hΦ_vel hJ
    hJ0 hJD ht

/-! ### `C^n` symplectomorphisms and the symplectomorphism subgroup -/

/-- A `C^n` self-diffeomorphism `Φ : M ≃ₘ^n⟮I, I⟯ M` is a **symplectomorphism** for `σ` if
`Φ^* σ = σ`. -/
def IsSymplectomorphism (σ : SmoothTwoForm I M) {n : ℕ∞ω} (Φ : M ≃ₘ^n⟮I, I⟯ M) : Prop :=
  TauCeti.mpullback I I Φ σ.1 = σ.1

theorem isSymplectomorphism_def (σ : SmoothTwoForm I M) {n : ℕ∞ω} (Φ : M ≃ₘ^n⟮I, I⟯ M) :
    σ.IsSymplectomorphism Φ = (TauCeti.mpullback I I Φ σ.1 = σ.1) := rfl

@[simp, grind =]
theorem isSymplectomorphism_iff {n : ℕ∞ω} {Φ : M ≃ₘ^n⟮I, I⟯ M} :
    σ.IsSymplectomorphism Φ ↔ TauCeti.mpullback I I Φ σ.1 = σ.1 := Iff.rfl

/-- Pointwise tangent-differential characterization of `IsSymplectomorphism`. -/
theorem isSymplectomorphism_iff_eval₂_mfderiv {n : ℕ∞ω} {Φ : M ≃ₘ^n⟮I, I⟯ M} :
    σ.IsSymplectomorphism Φ ↔
      ∀ x (v w : TangentSpace I x),
        SmoothBundleForm.eval₂ σ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
          SmoothBundleForm.eval₂ σ x v w := by
  rw [isSymplectomorphism_iff]
  constructor
  · intro h x v w
    have hx := congrArg (fun β ↦ β x ![v, w]) h
    simp only [TauCeti.mpullback_apply] at hx
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, ← hx]
    congr 1; ext i; fin_cases i <;> rfl
  · intro h
    funext x; ext u
    have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
    have hfu : (fun i ↦ mfderiv I I Φ x (u i)) =
        ![mfderiv I I Φ x (u 0), mfderiv I I Φ x (u 1)] := by ext i; fin_cases i <;> rfl
    rw [TauCeti.mpullback_apply, hfu, ← SmoothBundleForm.eval₂_apply, h x (u 0) (u 1),
      SmoothBundleForm.eval₂_apply, ← hu]

/-- For `C^∞` self-diffeomorphisms, `IsSymplectomorphism` coincides with membership in
`SmoothForm.diffeomorphStabilizer σ`. -/
theorem isSymplectomorphism_iff_mem_diffeomorphStabilizer {Φ : M ≃ₘ⟮I, I⟯ M} :
    σ.IsSymplectomorphism Φ ↔ Φ ∈ SmoothForm.diffeomorphStabilizer σ := by
  rw [isSymplectomorphism_iff, SmoothForm.mem_diffeomorphStabilizer, Subtype.ext_iff,
    SmoothForm.coe_mpullback]

/-- The identity `C^n` diffeomorphism is a symplectomorphism. -/
theorem IsSymplectomorphism.refl (σ : SmoothTwoForm I M) (n : ℕ∞ω) :
    σ.IsSymplectomorphism (Diffeomorph.refl I M n) := by
  rw [isSymplectomorphism_iff, Diffeomorph.coe_refl, TauCeti.mpullback_id]

/-- For `n ≠ 0`, the composition `Φ.trans Ψ` of two `C^n` symplectomorphisms is symplectic. -/
theorem IsSymplectomorphism.trans {n : ℕ∞ω} {Φ Ψ : M ≃ₘ^n⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) (hΨ : σ.IsSymplectomorphism Ψ) (hn : n ≠ 0) :
    σ.IsSymplectomorphism (Φ.trans Ψ) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isSymplectomorphism_iff, Diffeomorph.coe_trans,
    TauCeti.mpullback_comp (Φ.mdifferentiable hn) (Ψ.mdifferentiable hn), hΨ, hΦ]

/-- For `n ≠ 0`, the product `Φ * Ψ = Ψ.trans Φ` of `C^n` symplectomorphisms is symplectic. -/
theorem IsSymplectomorphism.mul {n : ℕ∞ω} {Φ Ψ : M ≃ₘ^n⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) (hΨ : σ.IsSymplectomorphism Ψ) (hn : n ≠ 0) :
    σ.IsSymplectomorphism (Φ * Ψ) := hΨ.trans hΦ hn

/-- For `n ≠ 0`, the inverse `Φ.symm` of a `C^n` symplectomorphism is a symplectomorphism. -/
theorem IsSymplectomorphism.symm {n : ℕ∞ω} {Φ : M ≃ₘ^n⟮I, I⟯ M}
    (hΦ : σ.IsSymplectomorphism Φ) (hn : n ≠ 0) :
    σ.IsSymplectomorphism Φ.symm := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isSymplectomorphism_iff]
  calc
    TauCeti.mpullback I I Φ.symm σ.1
      = TauCeti.mpullback I I Φ.symm (TauCeti.mpullback I I Φ σ.1) := by rw [hΦ]
    _ = σ.1 := TauCeti.mpullback_symm_mpullback hn Φ σ.1

/-- The subgroup of `C^n` symplectomorphisms in `M ≃ₘ^n⟮I, I⟯ M` for `n ≠ 0`. -/
def symplectomorphismSubgroup (σ : SmoothTwoForm I M) (n : ℕ∞ω) (hn : n ≠ 0) :
    Subgroup (M ≃ₘ^n⟮I, I⟯ M) where
  carrier := {Φ | σ.IsSymplectomorphism Φ}
  one_mem' := IsSymplectomorphism.refl σ n
  mul_mem' hΦ hΨ := hΦ.mul hΨ hn
  inv_mem' hΦ := hΦ.symm hn

@[simp, grind =]
theorem mem_symplectomorphismSubgroup_iff {n : ℕ∞ω} (hn : n ≠ 0) {Φ : M ≃ₘ^n⟮I, I⟯ M} :
    Φ ∈ σ.symplectomorphismSubgroup n hn ↔ TauCeti.mpullback I I Φ σ.1 = σ.1 := Iff.rfl

end StrongSymplectic

end TauCeti.SmoothTwoForm

end
