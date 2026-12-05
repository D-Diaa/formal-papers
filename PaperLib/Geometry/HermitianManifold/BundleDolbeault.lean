/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

/-!
# Bundle-Valued `(p, q)`-Forms and Coupled Dolbeault Cohomology

On a smooth complex manifold `M` modelled without boundary on a complex normed space `E`, this
module develops differential-geometric foundations for holomorphic vector bundles `V → M` with
model complex normed fiber `F` under standard Lean axioms:

1. **Bundle-valued `(p, q)`-forms and local holomorphic trivializations**:
   `HermitianManifold.BundleTypeForms`, local fiber-coordinate forms `localSmoothForm` and
   `localTrivForm`, `isOfType_iff_forall_holomorphicTrivialization`, and `ofContMDiffSection`.
2. **Coupled Cauchy–Riemann operator and graded Leibniz calculus**:
   `HermitianManifold.bundleDelBar` (`∂̄_V : Ω^{p, q}(M, V) →ₗ[ℂ] Ω^{p, q + 1}(M, V)`),
   `localTrivForm_bundleDelBar`, nilpotency `bundleDelBar_comp_bundleDelBar`, scalar-bundle wedge
   `bundleWedgeType` with graded Leibniz rule `bundleDelBar_bundleWedgeType`, and section
   compatibility `bundleDelBar_zero_zero_apply_eq_holomorphicDbar`.
3. **Coupled bundle Dolbeault cohomology, trivial bundles, and global holomorphic sections**:
   `HermitianManifold.BundleDolbeault.closedForms`, `exactForms`, quotient `ℂ`-vector space
   `HermitianManifold.bundleDolbeaultCohomology`, trivial-bundle isomorphism `trivialEquiv`, and
   degree-`(0, 0)` global holomorphic-section isomorphism `zeroZeroEquivHolomorphicSections`.

## Main declarations

- `HermitianManifold.BundleTypeForms`, `HermitianManifold.BundleTypeForms.localSmoothForm`,
  `HermitianManifold.BundleTypeForms.localTrivForm`,
  `HermitianManifold.BundleTypeForms.isOfType_iff_forall_holomorphicTrivialization`,
  `HermitianManifold.BundleTypeForms.ofContMDiffSection`
- `HermitianManifold.bundleDelBar`, `HermitianManifold.localTrivForm_bundleDelBar`,
  `HermitianManifold.bundleDelBar_comp_bundleDelBar`, `HermitianManifold.bundleWedgeType`,
  `HermitianManifold.bundleDelBar_bundleWedgeType`,
  `HermitianManifold.bundleDelBar_zero_zero_apply_eq_holomorphicDbar`
- `HermitianManifold.BundleDolbeault.closedForms`, `HermitianManifold.BundleDolbeault.exactForms`,
  `HermitianManifold.bundleDolbeaultCohomology`,
  `HermitianManifold.bundleDolbeaultCohomology.trivialEquiv`,
  `HermitianManifold.bundleDolbeaultCohomology.zeroZeroEquivHolomorphicSections`
-/

public section
noncomputable section

open Bundle FiberBundle Filter Function Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace HermitianManifold

open SmoothAlmostComplexStructure

/-! ### 1. Open-submanifold complex-structure and local operator preliminaries -/

section OpenSubmanifoldPrelims

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The open-submanifold tangent equivalence intertwines the canonical almost-complex structures
on `U` and `M`. -/
theorem BundleTypeForms.ofComplexManifold_tangentSpaceOpenEquiv {U : Opens M} (y : U)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    ofComplexManifold E M y.1 (Manifold.tangentSpaceOpenEquiv y v) =
      Manifold.tangentSpaceOpenEquiv y (ofComplexManifold E U y v) := by
  have hsub : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hJ : IsPseudoholomorphic (ofComplexManifold E U) (ofComplexManifold E M)
      (Subtype.val : U → M) :=
    isPseudoholomorphic_iff.mpr fun z ↦
      isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hsub.mdifferentiable (by simp) z)
  have hcomm := (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute v
  rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomm
  exact hcomm.symm

/-- Linear-endomorphism form of `BundleTypeForms.ofComplexManifold_tangentSpaceOpenEquiv`. -/
theorem BundleTypeForms.toEndomorphism_ofComplexManifold_tangentSpaceOpenEquiv {U : Opens M}
    (y : U) (v : TangentSpace 𝓘(ℝ, E) y) :
    (ofComplexManifold E M).toEndomorphism y.1 (Manifold.tangentSpaceOpenEquiv y v) =
      Manifold.tangentSpaceOpenEquiv y ((ofComplexManifold E U).toEndomorphism y v) :=
  BundleTypeForms.ofComplexManifold_tangentSpaceOpenEquiv y v

/-- Restriction of a complex-valued scalar `(r, s)`-form on `M` to an open submanifold `U`. -/
def restrictScalarTypeForm (U : Opens M) {r s : ℕ}
    (f : (ofComplexManifold E M).typeForms (F := ℂ) r s) :
    (ofComplexManifold E U).typeForms (F := ℂ) r s :=
  ⟨SmoothForm.mpullback (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) Subtype.val
      (by simpa using (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (U := U)).restrictScalars ℝ) f.1,
    ((ofComplexManifold E U).mem_typeForms r s _).mpr <|
      (((ofComplexManifold E M).mem_typeForms r s _).mp f.2).mpullback
        (by simpa using (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (U := U)).restrictScalars ℝ)
        (isPseudoholomorphic_iff.mpr fun z ↦ isPseudoholomorphicAt_ofComplexManifold_iff.mpr
          ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (U := U) (n := ∞)).mdifferentiable
            (by simp) z))⟩

/-- Pointwise evaluation of `restrictScalarTypeForm U f` on tangent vectors of `U`. -/
@[simp, grind =] theorem restrictScalarTypeForm_apply (U : Opens M) {r s : ℕ}
    (f : (ofComplexManifold E M).typeForms (F := ℂ) r s) (y : U)
    (v : Fin (r + s) → TangentSpace 𝓘(ℝ, E) y) :
    (restrictScalarTypeForm U f).1.1 y v =
      f.1.1 y.1 (fun j ↦ Manifold.tangentSpaceOpenEquiv y (v j)) := by
  simp only [restrictScalarTypeForm, SmoothForm.coe_mpullback, mpullback_subtype_val_apply,
    Manifold.tangentSpaceOpenEquiv_apply]
  rfl

attribute [-instance] ContinuousLinearMap.topologicalSpaceTotalSpace in
private theorem delBar_comp_holomorphicCLM {U : Opens M} {k : ℕ}
    {g : U → F →L[ℂ] F} (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) ∞ g)
    (ψ ψe : SmoothForm 𝓘(ℝ, E) U F k)
    (hψe : ∀ z, ψe.1 z = ((g z).restrictScalars ℝ).compContinuousAlternatingMap (ψ.1 z))
    (y : U) (v : Fin (k + 1) → TangentSpace 𝓘(ℝ, E) y) :
    ((ofComplexManifold E U).delBar ψe).1 y v =
      g y (((ofComplexManifold E U).delBar ψ).1 y v) := by
  have hgℝ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) ∞ g := by simpa using hg.restrictScalars ℝ
  let G : SmoothForm 𝓘(ℝ, E) U (F →L[ℂ] F) 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) g,
      (isSmoothForm_ofFunction_iff.mpr hgℝ).mem_smoothBundleForms⟩
  let μ : F →L[ℂ] (F →L[ℂ] F) →L[ℂ] F := (ContinuousLinearMap.id ℂ (F →L[ℂ] F)).flip
  have hG_bar : (ofComplexManifold E U).delBar G = 0 := by
    refine SmoothBundleForm.ext fun z w ↦ ?_
    have hw : w = ![w 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hw, delBar_apply_apply]
    have hcomm : mvfderiv 𝓘(ℝ, E) g z (ofComplexManifold E U z (w 0)) =
        Complex.I • mvfderiv 𝓘(ℝ, E) g z (w 0) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact ((isPseudoholomorphicAt_ofComplexManifold_iff.mpr
        (hg.mdifferentiable (by simp) z)).mfderiv_apply_commute (w 0)).trans
        (ofComplexManifold_apply _ _)
    simp only [G, RoughForm.ofFunction_apply]
    change (2 : ℂ)⁻¹ • (mvfderiv 𝓘(ℝ, E) g z (w 0) +
        Complex.I • mvfderiv 𝓘(ℝ, E) g z (ofComplexManifold E U z (w 0))) = 0
    rw [hcomm, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
  have hwedge_eq : ψe = SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) ψ G := by
    refine SmoothBundleForm.ext fun z w ↦ ?_
    rw [hψe z, SmoothForm.wedgeWith_apply_zero_right]; simp [G, μ, RoughForm.ofFunction_apply]
  rw [hwedge_eq, (ofComplexManifold E U).delBar_wedgeWith
    (μ := μ.bilinearRestrictScalars ℝ) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) ψ G,
    hG_bar, LinearMap.map_zero, LinearEquiv.map_zero, smul_zero, add_zero]
  change (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ)
    ((ofComplexManifold E U).delBar ψ) G).1 y v = _
  rw [SmoothForm.wedgeWith_apply_zero_right]; simp [G, μ, RoughForm.ofFunction_apply]

end OpenSubmanifoldPrelims

section TrivOpensPrelims

variable {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]

/-- Open submanifold attached to the base set of a bundle trivialization `e`. -/
abbrev BundleTypeForms.trivOpens (e : Trivialization F (π F V)) : Opens M :=
  ⟨e.baseSet, e.open_baseSet⟩

/-- Explicit definition of the open submanifold `BundleTypeForms.trivOpens e`. -/
theorem BundleTypeForms.trivOpens_def (e : Trivialization F (π F V)) :
    BundleTypeForms.trivOpens e = ⟨e.baseSet, e.open_baseSet⟩ := by rfl

/-- Carrier set of `BundleTypeForms.trivOpens e`. -/
@[simp, grind =] theorem BundleTypeForms.coe_trivOpens (e : Trivialization F (π F V)) :
    (BundleTypeForms.trivOpens e : Set M) = e.baseSet := by rfl

/-- Membership in `BundleTypeForms.trivOpens e` reduces to membership in `e.baseSet`. -/
@[grind =] theorem BundleTypeForms.mem_trivOpens (e : Trivialization F (π F V)) {x : M} :
    x ∈ BundleTypeForms.trivOpens e ↔ x ∈ e.baseSet := by rfl

end TrivOpensPrelims

/-! ### 2. Bundle-valued `(p, q)`-forms and local holomorphic trivializations -/

section BundleDolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
private theorem isSmoothBundleForm_complex_smul {k : ℕ} (c : ℂ)
    {φ : RoughBundleForm 𝓘(ℝ, E) M V k} (hφ : IsSmoothBundleForm 𝓘(ℝ, E) F V ∞ φ) :
    IsSmoothBundleForm 𝓘(ℝ, E) F V ∞ (fun x ↦ c • φ x) := by
  rw [isSmoothBundleForm_def] at hφ ⊢; intro x₀
  have h0 := hφ x₀
  rw [contMDiffAt_continuousAlternatingMap_bundle] at h0 ⊢; refine ⟨h0.1, ?_⟩
  let sCLM : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
    LinearMap.mkContinuous
      { toFun := fun (α : E [⋀^Fin k]→L[ℝ] F) ↦ c • α
        map_add' := fun _ _ ↦ smul_add c _ _
        map_smul' := fun r (α : E [⋀^Fin k]→L[ℝ] F) ↦ smul_comm c r α }
      ‖c‖ fun (α : E [⋀^Fin k]→L[ℝ] F) ↦ ContinuousAlternatingMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg c) (norm_nonneg α)) fun v ↦ by
          change ‖(c • α) v‖ ≤ ‖c‖ * ‖α‖ * ∏ i, ‖v i‖
          rw [ContinuousAlternatingMap.smul_apply, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (α.le_opNorm v) (norm_nonneg c)
  refine (sCLM.contDiff.contDiffAt.comp_contMDiffAt h0.2).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀)] with y hy
  ext v
  simp only [sCLM, LinearMap.mkContinuous_apply, Function.comp_apply,
    ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have heq (w : V y) : (trivializationAt F V x₀).continuousLinearMapAt ℝ y w =
      (trivializationAt F V x₀).continuousLinearMapAt ℂ y w := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy,
      Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hy]
  rw [ContinuousAlternatingMap.smul_apply, heq, map_smul, ← heq]; rfl

variable (E F V) in
/-- Smooth `V`-valued differential forms of bidegree `(p, q)` on a complex manifold `M`. -/
structure BundleTypeForms (p q : ℕ) where
  /-- Underlying smooth `V`-valued `(p + q)`-form. -/
  val : SmoothBundleForm 𝓘(ℝ, E) F V (p + q)
  /-- Pointwise `(p, q)`-type condition for the canonical complex structure on `M`. -/
  isOfType : ∀ x : M, (val.1 x).IsOfType ((ofComplexManifold E M).toEndomorphism x) p q

namespace BundleTypeForms

variable {p q : ℕ}

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Extensionality for bundle-valued `(p, q)`-forms by pointwise evaluation on tangent vectors. -/
@[ext] theorem ext {Φ Ψ : BundleTypeForms E F V p q}
    (h : ∀ x v, Φ.val.1 x v = Ψ.val.1 x v) : Φ = Ψ := by
  cases Φ; cases Ψ; congr 1; exact SmoothBundleForm.ext h

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Extensionality for bundle-valued `(p, q)`-forms via their underlying smooth bundle forms. -/
theorem ext_val {Φ Ψ : BundleTypeForms E F V p q} (h : Φ.val = Ψ.val) : Φ = Ψ := by
  cases Φ; cases Ψ; cases h; rfl

/-- Zero bundle-valued `(p, q)`-form. -/
instance : Zero (BundleTypeForms E F V p q) :=
  ⟨⟨0, fun _ ↦ ContinuousAlternatingMap.isOfType_zero_iff.mpr rfl⟩⟩

/-- Pointwise addition of bundle-valued `(p, q)`-forms. -/
instance : Add (BundleTypeForms E F V p q) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.val + Ψ.val, fun x ↦ (Φ.isOfType x).add (Ψ.isOfType x)⟩⟩

/-- Pointwise negation of bundle-valued `(p, q)`-forms. -/
instance : Neg (BundleTypeForms E F V p q) := ⟨fun Φ ↦ ⟨-Φ.val, fun x ↦ (Φ.isOfType x).neg⟩⟩

/-- Pointwise subtraction of bundle-valued `(p, q)`-forms. -/
instance : Sub (BundleTypeForms E F V p q) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.val - Ψ.val, fun x ↦ (Φ.isOfType x).sub (Ψ.isOfType x)⟩⟩

/-- Natural-number scalar action on bundle-valued `(p, q)`-forms. -/
instance : SMul ℕ (BundleTypeForms E F V p q) := ⟨fun n Φ ↦ ⟨n • Φ.val, fun x ↦ by
  have hsm : (n • Φ.val).1 x = (n : ℂ) • Φ.val.1 x := by
    ext v; change (n • (Φ.val.1 x)) v = ((n : ℂ) • Φ.val.1 x) v
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℂ n (Φ.val.1 x v)]
  rw [hsm]; exact (Φ.isOfType x).smul (n : ℂ)⟩⟩

/-- Integer scalar action on bundle-valued `(p, q)`-forms. -/
instance : SMul ℤ (BundleTypeForms E F V p q) := ⟨fun z Φ ↦ ⟨z • Φ.val, fun x ↦ by
  have hsm : (z • Φ.val).1 x = (z : ℂ) • Φ.val.1 x := by
    ext v; change (z • (Φ.val.1 x)) v = ((z : ℂ) • Φ.val.1 x) v
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ← Int.cast_smul_eq_zsmul ℂ z (Φ.val.1 x v)]
  rw [hsm]; exact (Φ.isOfType x).smul (z : ℂ)⟩⟩

/-- Additive commutative group structure on bundle-valued `(p, q)`-forms. -/
instance : AddCommGroup (BundleTypeForms E F V p q) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ ext_val) (by rfl) (fun _ _ ↦ by rfl)
    (fun _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Underlying smooth bundle form of `0` in `BundleTypeForms`. -/
@[simp, grind =] theorem zero_val : (0 : BundleTypeForms E F V p q).val = 0 := by rfl

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Underlying smooth bundle form of `Φ + Ψ` in `BundleTypeForms`. -/
@[simp, grind =] theorem add_val (Φ Ψ : BundleTypeForms E F V p q) :
    (Φ + Ψ).val = Φ.val + Ψ.val := by rfl

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Underlying smooth bundle form of `-Φ` in `BundleTypeForms`. -/
@[simp, grind =] theorem neg_val (Φ : BundleTypeForms E F V p q) : (-Φ).val = -Φ.val := by rfl

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Underlying smooth bundle form of `Φ - Ψ` in `BundleTypeForms`. -/
@[simp, grind =] theorem sub_val (Φ Ψ : BundleTypeForms E F V p q) :
    (Φ - Ψ).val = Φ.val - Ψ.val := by rfl

/-- Complex scalar multiplication on bundle-valued `(p, q)`-forms. -/
instance : SMul ℂ (BundleTypeForms E F V p q) :=
  ⟨fun c Φ ↦ ⟨⟨fun x ↦ c • Φ.val.1 x, by
    exact mem_smoothBundleForms.mpr
      (isSmoothBundleForm_complex_smul c (mem_smoothBundleForms.mp Φ.val.2))⟩,
    fun x ↦ (Φ.isOfType x).smul c⟩⟩

/-- Real scalar multiplication on bundle-valued `(p, q)`-forms. -/
instance : SMul ℝ (BundleTypeForms E F V p q) :=
  ⟨fun r Φ ↦ ⟨r • Φ.val, fun x ↦ by
    change (r • Φ.val.1 x).IsOfType _ p q
    rw [← algebraMap_smul ℂ r (Φ.val.1 x)]; exact (Φ.isOfType x).smul _⟩⟩

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Pointwise evaluation of complex scalar multiplication on a bundle-valued `(p, q)`-form. -/
@[simp, grind =] theorem smul_complex_apply (c : ℂ) (Φ : BundleTypeForms E F V p q)
    (x : M) (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) x) :
    (c • Φ).val.1 x v = c • Φ.val.1 x v := by rfl

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Underlying smooth bundle form of real scalar multiplication `r • Φ`. -/
@[simp, grind =] theorem smul_real_val (r : ℝ) (Φ : BundleTypeForms E F V p q) :
    (r • Φ).val = r • Φ.val := by rfl

/-- Complex vector space structure on `BundleTypeForms E F V p q`. -/
instance : Module ℂ (BundleTypeForms E F V p q) where
  one_smul _ := ext fun _ _ ↦ one_smul ℂ _; mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ ↦ smul_zero _; smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ _ ↦ zero_smul ℂ _

/-- Real vector space structure on `BundleTypeForms E F V p q`. -/
instance : Module ℝ (BundleTypeForms E F V p q) :=
  Function.Injective.module ℝ ⟨⟨val, by rfl⟩, fun _ _ ↦ by rfl⟩ (fun _ _ ↦ ext_val)
    fun _ _ ↦ by rfl

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `BundleTypeForms E F V p q`. -/
instance : IsScalarTower ℝ ℂ (BundleTypeForms E F V p q) where
  smul_assoc r c Φ := ext fun x v ↦ smul_assoc r c (Φ.val.1 x v)

omit [∀ (x : M), ContinuousSMul ℂ (V x)] in
private theorem contMDiff_trivCoord {k : ℕ} (e : Trivialization F (π F V)) [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (φ : SmoothBundleForm 𝓘(ℝ, E) F V k) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (M := trivOpens e) (F := F) (k := k)
      (fun y : trivOpens e ↦
        ((e.continuousLinearMapAt ℂ y.1).restrictScalars ℝ).compContinuousAlternatingMap
          ((φ.1 y.1).compContinuousLinearMap
            (Manifold.tangentSpaceOpenEquiv y).toContinuousLinearMap)) := by
  rw [isSmoothForm_def]; intro y₀
  let x₀ : M := y₀.1
  let e₀ := trivializationAt F V x₀
  have hx₀ : x₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt F V x₀
  have he₀_max := Trivialization.mem_maximalAtlas_of_memTrivializationAtlas 𝓘(ℂ, E) ∞ e₀
  have hcc_ℂ := Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas he₀_max he
  have hcc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) ∞
      (fun y : trivOpens e ↦ (e₀.coordChangeL ℂ e y.1 : F →L[ℂ] F)) y₀ := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) ∞
        (fun b ↦ (e₀.coordChangeL ℂ e b : F →L[ℂ] F)) (e₀.baseSet ∩ e.baseSet) := by
      simpa using hcc_ℂ.restrictScalars ℝ
    exact (h1.contMDiffAt ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hx₀, y₀.2⟩)).comp
      y₀ (contMDiff_subtype_val (U := trivOpens e)).contMDiffAt
  have hφ0 := ((isSmoothBundleForm_def ∞ φ.1).mp (mem_smoothBundleForms.mp φ.2)) x₀
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hφ0 ⊢; refine ⟨contMDiffAt_id, ?_⟩
  have hφ_coord : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F) ∞
      (fun y : trivOpens e ↦
        ContinuousAlternatingMap.inCoordinates E F x₀ y.1 x₀ y.1 (φ.1 y.1)) y₀ :=
    hφ0.2.comp y₀ (contMDiff_subtype_val (U := trivOpens e)).contMDiffAt
  have hbilin : IsBoundedBilinearMap ℝ
      (fun p : (F →L[ℂ] F) × (E [⋀^Fin k]→L[ℝ] F) ↦
        (p.1.restrictScalars ℝ).compContinuousAlternatingMap p.2) :=
    { add_left := fun _ _ _ ↦ by ext; simp
      smul_left := fun _ _ _ ↦ by ext; simp
      add_right := fun _ _ _ ↦ by ext; simp
      smul_right := fun _ _ _ ↦ by ext; simp
      bound := ⟨1, zero_lt_one, fun L α ↦ by
        rw [one_mul]
        refine ContinuousAlternatingMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg L) (norm_nonneg α)) fun v ↦ ?_
        exact (L.le_opNorm (α v)).trans
          ((mul_le_mul_of_nonneg_left (α.le_opNorm v) (norm_nonneg L)).trans_eq
            (mul_assoc _ _ _).symm)⟩ }
  refine (hbilin.contDiff.contDiffAt.comp_contMDiffAt
    (hcc.prodMk_space hφ_coord)).congr_of_eventuallyEq ?_
  filter_upwards [(e₀.open_baseSet.preimage continuous_subtype_val).mem_nhds hx₀,
    Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, E)) y₀]
    with y hy htan
  ext v
  simp only [Function.comp_apply, ContinuousAlternatingMap.inCoordinates,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe]
  have hvec : ⇑(Manifold.tangentSpaceOpenEquiv y) ∘
      ⇑((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symmL ℝ y) ∘ v =
      ⇑((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y.1) ∘ v :=
    funext fun i ↦ htan (v i)
  rw [hvec]
  let w := φ.1 y.1 (⇑((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y.1) ∘ v)
  have hw0 : e₀.continuousLinearMapAt ℝ y.1 w = e₀.continuousLinearMapAt ℂ y.1 w := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy,
      Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hy]
  have htriv :
      (trivializationAt F (Bundle.Trivial (trivOpens e) F) y₀).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ F := by ext; simp
  rw [hw0, htriv, ContinuousLinearMap.id_apply, Trivialization.coordChangeL_apply e₀ e ⟨hy, y.2⟩,
    ← e₀.symmL_apply (R := ℂ) hy, e₀.symmL_continuousLinearMapAt hy,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ e y.2]

/-- Local fiber-coordinate smooth `k`-form `φ_e ∈ Ω^k(U_e; F)` attached to a smooth `V`-valued
`k`-form `φ` in a holomorphic bundle trivialization `e`. -/
def localSmoothForm {k : ℕ} {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (φ : SmoothBundleForm 𝓘(ℝ, E) F V k) : SmoothForm 𝓘(ℝ, E) (trivOpens e) F k :=
  ⟨fun y ↦ ((e.continuousLinearMapAt ℂ y.1).restrictScalars ℝ).compContinuousAlternatingMap
      ((φ.1 y.1).compContinuousLinearMap
        (Manifold.tangentSpaceOpenEquiv y).toContinuousLinearMap),
    (contMDiff_trivCoord e he φ).mem_smoothBundleForms⟩

omit [∀ (x : M), ContinuousSMul ℂ (V x)] in
/-- Pointwise evaluation of `localSmoothForm` on tangent vectors of `trivOpens e`. -/
@[simp, grind =] theorem localSmoothForm_apply {k : ℕ} {e : Trivialization F (π F V)}
    [e.IsLinear ℂ] (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (φ : SmoothBundleForm 𝓘(ℝ, E) F V k) (y : trivOpens e)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) y) :
    (localSmoothForm he φ).1 y v =
      e.continuousLinearMapAt ℂ y.1
        (φ.1 y.1 (fun i ↦ Manifold.tangentSpaceOpenEquiv y (v i))) := by rfl

/-- Local fiber-coordinate `(p, q)`-form `Φ_e ∈ Ω^{p, q}(U_e; F)` attached to `Φ` in a holomorphic
trivialization `e`. -/
def localTrivForm {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (Φ : BundleTypeForms E F V p q) :
    (ofComplexManifold E (trivOpens e)).typeForms (F := F) p q :=
  ⟨localSmoothForm he Φ.val,
    ((ofComplexManifold E (trivOpens e)).mem_typeForms p q _).mpr <|
      SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun y ↦
        ((Φ.isOfType y.1).compContinuousLinearMap
          (fun v ↦ toEndomorphism_ofComplexManifold_tangentSpaceOpenEquiv y v)
          ).compContinuousAlternatingMap fun c w ↦ map_smul (e.continuousLinearMapAt ℂ y.1) c w⟩⟩

/-- Underlying smooth `F`-valued `(p + q)`-form of `Φ.localTrivForm he`. -/
theorem coe_localTrivForm {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (Φ : BundleTypeForms E F V p q) :
    (Φ.localTrivForm he).1 = localSmoothForm he Φ.val := by rfl

/-- Pointwise evaluation of `Φ.localTrivForm he` on tangent vectors of `trivOpens e`. -/
@[simp, grind =] theorem localTrivForm_apply {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (Φ : BundleTypeForms E F V p q) (y : trivOpens e)
    (v : Fin (p + q) → TangentSpace 𝓘(ℝ, E) y) :
    (Φ.localTrivForm he).1.1 y v =
      e.continuousLinearMapAt ℂ y.1
        (Φ.val.1 y.1 (fun i ↦ Manifold.tangentSpaceOpenEquiv y (v i))) := by rfl

private lemma localTrivForm_add {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (Φ Ψ : BundleTypeForms E F V p q) :
    (Φ + Ψ).localTrivForm he = Φ.localTrivForm he + Ψ.localTrivForm he := by
  apply Subtype.ext; apply SmoothBundleForm.ext; intro y w
  rw [localTrivForm_apply, add_val, Submodule.coe_add, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, map_add]; rfl

private lemma localTrivForm_smul {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    (c : ℂ) (Φ : BundleTypeForms E F V p q) :
    (c • Φ).localTrivForm he = c • Φ.localTrivForm he := by
  apply Subtype.ext; apply SmoothBundleForm.ext; intro y w
  rw [localTrivForm_apply, smul_complex_apply, map_smul]; rfl

/-- Pointwise `(p, q)`-type of a smooth bundle-valued form is equivalent to `(p, q)`-type of its
local fiber-coordinate forms in every holomorphic trivialization. -/
theorem isOfType_iff_forall_holomorphicTrivialization
    (φ : SmoothBundleForm 𝓘(ℝ, E) F V (p + q)) :
    (∀ x : M, (φ.1 x).IsOfType ((ofComplexManifold E M).toEndomorphism x) p q) ↔
      ∀ (e : Trivialization F (π F V)) [e.IsLinear ℂ]
        (he : e.toOpenPartialHomeomorph ∈
          (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V)),
        (localSmoothForm he φ).IsOfType (ofComplexManifold E (trivOpens e)) p q := by
  refine ⟨fun h e _ _ ↦ SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun y ↦ ?_⟩, fun h x ↦ ?_⟩
  · exact ((h y.1).compContinuousLinearMap
      (fun v ↦ toEndomorphism_ofComplexManifold_tangentSpaceOpenEquiv
        y v)).compContinuousAlternatingMap fun c w ↦ map_smul (e.continuousLinearMapAt ℂ y.1) c w
  · let e := trivializationAt F V x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    have he := Trivialization.mem_maximalAtlas_of_memTrivializationAtlas 𝓘(ℂ, E) ∞ e
    let y : trivOpens e := ⟨x, hx⟩
    have hy := (SmoothForm.isOfType_iff_forall.mp (h e he)).2 y
    have hJ_symm (v : TangentSpace 𝓘(ℝ, E) x) :
        (ofComplexManifold E (trivOpens e)).toEndomorphism y
          ((Manifold.tangentSpaceOpenEquiv y).symm v) =
        (Manifold.tangentSpaceOpenEquiv y).symm
          ((ofComplexManifold E M).toEndomorphism x v) := by
      apply (Manifold.tangentSpaceOpenEquiv y).injective
      rw [ContinuousLinearEquiv.apply_symm_apply,
        ← toEndomorphism_ofComplexManifold_tangentSpaceOpenEquiv y,
        ContinuousLinearEquiv.apply_symm_apply]
    convert (hy.compContinuousLinearMap
      (f := (Manifold.tangentSpaceOpenEquiv y).symm.toContinuousLinearMap)
      hJ_symm).compContinuousAlternatingMap
      (L := (e.symmL ℂ x).restrictScalars ℝ) (fun c w ↦ map_smul (e.symmL ℂ x) c w) using 1
    ext v
    simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', localSmoothForm_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (e.symmL_continuousLinearMapAt hx _).symm

end BundleTypeForms

/-! ### 3. Coupled Cauchy–Riemann operator and graded Leibniz calculus -/

omit [∀ x, ContinuousSMul ℂ (V x)] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
private theorem contMDiffAt_of_localTrivSmoothForm {k : ℕ}
    {φ : RoughBundleForm 𝓘(ℝ, E) M V k} (x₀ : M)
    (ψ : SmoothForm 𝓘(ℝ, E) (BundleTypeForms.trivOpens (trivializationAt F V x₀)) F k)
    (hagree : ∀ (y : M) (hy : y ∈ (trivializationAt F V x₀).baseSet),
      φ y = (((trivializationAt F V x₀).symmL ℂ y).restrictScalars
        ℝ).compContinuousAlternatingMap
        ((ψ.1 ⟨y, hy⟩).compContinuousLinearMap
          (Manifold.tangentSpaceOpenEquiv ⟨y, hy⟩).symm.toContinuousLinearMap)) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) x (φ x)) x₀ := by
  let e := trivializationAt F V x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  let hle : BundleTypeForms.trivOpens e ≤ (⊤ : Opens M) := le_top
  let ψTop : RoughForm 𝓘(ℝ, E) (⊤ : Opens M) F k := RoughForm.extendByZero ⊤ ψ.1
  have hψTop_at : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun z : (⊤ : Opens M) ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) z (ψTop z))
      ⟨x₀, Opens.mem_top x₀⟩ := by
    refine (contMDiffAt_mpullback_inclusion_iff hle ψTop ⟨x₀, hx₀⟩).mp ?_
    rw [RoughForm.mpullback_inclusion_extendByZero]
    exact ((isSmoothBundleForm_def ∞ ψ.1).mp (mem_smoothBundleForms.mp ψ.2)) ⟨x₀, hx₀⟩
  let toTop : M → (⊤ : Opens M) := fun x ↦ ⟨x, Opens.mem_top x⟩
  have htoTop : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ toTop :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) toTop).mp contMDiff_id
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hψTop_at ⊢
  refine ⟨contMDiffAt_id, (hψTop_at.2.comp x₀ htoTop.contMDiffAt).congr_of_eventuallyEq ?_⟩
  have htan := Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, E)) (toTop x₀)
  have htanM : ∀ᶠ y in 𝓝 x₀, ∀ w : E,
      (Manifold.tangentSpaceOpenEquiv (toTop y))
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (toTop x₀)).symmL ℝ (toTop y) w) =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ y w :=
    htoTop.contMDiffAt.continuousAt.eventually htan
  filter_upwards [e.open_baseSet.mem_nhds hx₀, htanM] with y hy hty
  ext v
  simp only [Function.comp_apply, ContinuousAlternatingMap.inCoordinates,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hagree y hy,
    ContinuousLinearMap.coe_restrictScalars']
  have heq : e.continuousLinearMapAt ℝ y = (e.continuousLinearMapAt ℂ y).restrictScalars ℝ := by
    ext w
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy,
      ContinuousLinearMap.coe_restrictScalars',
      Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hy]
  rw [heq, ContinuousLinearMap.coe_restrictScalars', e.continuousLinearMapAt_symmL hy]
  have htriv_top :
      (trivializationAt F (Bundle.Trivial (⊤ : Opens M) F) (toTop x₀)).continuousLinearMapAt ℝ
        (toTop y) = ContinuousLinearMap.id ℝ F := by ext; simp
  rw [htriv_top, ContinuousLinearMap.id_apply]
  dsimp only [ψTop]
  rw [RoughForm.extendByZero_apply_of_mem ψ.1 (x := toTop y) hy]
  congr 1; funext j
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  apply (Manifold.tangentSpaceOpenEquiv (⟨y, hy⟩ : BundleTypeForms.trivOpens e)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  let u : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (toTop x₀)).symmL ℝ (toTop y) (v j)
  exact ((hty (v j)).symm.trans
    (Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E)) (toTop y) u)).trans
    (Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E))
      (⟨y, hy⟩ : BundleTypeForms.trivOpens e) u).symm

omit [IsManifold 𝓘(ℂ, E) ∞ M] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℝ F V] in
private lemma mem_maximalAtlas_trivializationAt (x : M) :
    (trivializationAt F V x).toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V) :=
  Trivialization.mem_maximalAtlas_of_memTrivializationAtlas 𝓘(ℂ, E) ∞ (trivializationAt F V x)

omit [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
private lemma isOfType_pullback_trivAt {a b : ℕ} (x : M)
    (α : (ofComplexManifold E (BundleTypeForms.trivOpens (trivializationAt F V x))).typeForms
      (F := F) a b) :
    ((((trivializationAt F V x).symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
      ((α.1.1 ⟨x, mem_baseSet_trivializationAt F V x⟩).compContinuousLinearMap
        (Manifold.tangentSpaceOpenEquiv
          ⟨x, mem_baseSet_trivializationAt F V x⟩).symm.toContinuousLinearMap)).IsOfType
      ((ofComplexManifold E M).toEndomorphism x) a b := by
  let e := trivializationAt F V x
  let y : BundleTypeForms.trivOpens e := ⟨x, mem_baseSet_trivializationAt F V x⟩
  have htype := (((ofComplexManifold E (BundleTypeForms.trivOpens e)).mem_typeForms
    a b _).mp α.2).apply y
  refine (htype.compContinuousLinearMap
    (f := (Manifold.tangentSpaceOpenEquiv y).symm.toContinuousLinearMap)
    (fun v ↦ (Manifold.tangentSpaceOpenEquiv y).injective ?_)).compContinuousAlternatingMap
    (L := (e.symmL ℂ x).restrictScalars ℝ) (fun c w ↦ map_smul (e.symmL ℂ x) c w)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ← BundleTypeForms.toEndomorphism_ofComplexManifold_tangentSpaceOpenEquiv y,
    ContinuousLinearEquiv.apply_symm_apply]

private def bundleDelBarAt {p q : ℕ} (Φ : BundleTypeForms E F V p q) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + (q + 1))]→L[ℝ] V x :=
  let e := trivializationAt F V x
  let y : BundleTypeForms.trivOpens e := ⟨x, mem_baseSet_trivializationAt F V x⟩
  ((e.symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
    ((((ofComplexManifold E (BundleTypeForms.trivOpens e)).delBarType p q
      (Φ.localTrivForm (mem_maximalAtlas_trivializationAt x))).1.1 y).compContinuousLinearMap
        (Manifold.tangentSpaceOpenEquiv y).symm.toContinuousLinearMap)

private theorem bundleDelBarAt_eq_of_mem {p q : ℕ} (Φ : BundleTypeForms E F V p q)
    {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    {x : M} (hx : x ∈ e.baseSet) :
    bundleDelBarAt Φ x =
      let y : BundleTypeForms.trivOpens e := ⟨x, hx⟩
      ((e.symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
        ((((ofComplexManifold E (BundleTypeForms.trivOpens e)).delBarType p q
          (Φ.localTrivForm he)).1.1 y).compContinuousLinearMap
            (Manifold.tangentSpaceOpenEquiv y).symm.toContinuousLinearMap) := by
  let e₀ := trivializationAt F V x
  have hx₀ : x ∈ e₀.baseSet := mem_baseSet_trivializationAt F V x
  have he₀ := mem_maximalAtlas_trivializationAt (E := E) (F := F) (V := V) x
  let W : Opens M := ⟨e₀.baseSet ∩ e.baseSet, e₀.open_baseSet.inter e.open_baseSet⟩
  have hW₀ : W ≤ BundleTypeForms.trivOpens e₀ := fun _ hz ↦ hz.1
  have hWe : W ≤ BundleTypeForms.trivOpens e := fun _ hz ↦ hz.2
  let i₀ : W → BundleTypeForms.trivOpens e₀ := Opens.inclusion hW₀
  let ie : W → BundleTypeForms.trivOpens e := Opens.inclusion hWe
  have hi₀_ℂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i₀ := contMDiff_inclusion hW₀
  have hie_ℂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ie := contMDiff_inclusion hWe
  have hi₀_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i₀ := by simpa using hi₀_ℂ.restrictScalars ℝ
  have hie_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ie := by simpa using hie_ℂ.restrictScalars ℝ
  have hi₀_J : IsPseudoholomorphic (ofComplexManifold E W)
      (ofComplexManifold E (BundleTypeForms.trivOpens e₀)) i₀ :=
    isPseudoholomorphic_iff.mpr fun z ↦
      isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hi₀_ℂ.mdifferentiable (by simp) z)
  have hie_J : IsPseudoholomorphic (ofComplexManifold E W)
      (ofComplexManifold E (BundleTypeForms.trivOpens e)) ie :=
    isPseudoholomorphic_iff.mpr fun z ↦
      isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hie_ℂ.mdifferentiable (by simp) z)
  let z₀ : W := ⟨x, hx₀, hx⟩
  let g : W → F →L[ℂ] F := fun z ↦ (e₀.coordChangeL ℂ e z.1 : F →L[ℂ] F)
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) ∞ g :=
    (Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas he₀ he).comp_contMDiff
      contMDiff_subtype_val fun z ↦ z.2
  let ψ₀ := SmoothForm.mpullback i₀ hi₀_sm (Φ.localTrivForm he₀).1
  let ψe := SmoothForm.mpullback ie hie_sm (Φ.localTrivForm he).1
  have hψ_fun (z : W) :
      ψe.1 z = ((g z).restrictScalars ℝ).compContinuousAlternatingMap (ψ₀.1 z) := by
    ext v
    simp only [ψe, ψ₀, SmoothForm.coe_mpullback,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', g]
    rw [mpullback_apply, mpullback_apply, BundleTypeForms.localTrivForm_apply,
      BundleTypeForms.localTrivForm_apply]
    have htan (j : Fin (p + q)) :
        Manifold.tangentSpaceOpenEquiv (ie z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ie z (v j)) =
          Manifold.tangentSpaceOpenEquiv (i₀ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) i₀ z (v j)) :=
      (Manifold.tangentSpaceOpenEquiv_mfderiv_apply (f := ie) (A := id) rfl (v j)).trans
        (Manifold.tangentSpaceOpenEquiv_mfderiv_apply (f := i₀) (A := id) rfl (v j)).symm
    simp_rw [htan]
    rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply e₀ e z.2,
      ← e₀.symmL_apply (R := ℂ) z.2.1, e₀.symmL_continuousLinearMapAt z.2.1,
      ← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e z.2.2]
  ext v
  let vW : Fin (p + (q + 1)) → TangentSpace 𝓘(ℝ, E) z₀ :=
    fun j ↦ (Manifold.tangentSpaceOpenEquiv z₀).symm (v j)
  have hdel_e₀ : (((ofComplexManifold E (BundleTypeForms.trivOpens e₀)).delBar
      (Φ.localTrivForm he₀).1).1 (i₀ z₀)) vW =
      ((ofComplexManifold E W).delBar ψ₀).1 z₀ vW := by
    have h1 := congrArg (fun (α : SmoothForm 𝓘(ℝ, E) W F (p + q + 1)) ↦ α.1 z₀ vW)
      ((ofComplexManifold E W).mpullback_delBar hi₀_sm hi₀_J (Φ.localTrivForm he₀).1)
    rwa [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h1
  have hdel_e : (((ofComplexManifold E (BundleTypeForms.trivOpens e)).delBar
      (Φ.localTrivForm he).1).1 (ie z₀)) vW =
      ((ofComplexManifold E W).delBar ψe).1 z₀ vW := by
    have h1 := congrArg (fun (α : SmoothForm 𝓘(ℝ, E) W F (p + q + 1)) ↦ α.1 z₀ vW)
      ((ofComplexManifold E W).mpullback_delBar hie_sm hie_J (Φ.localTrivForm he).1)
    rwa [SmoothForm.coe_mpullback, mpullback_inclusion_apply] at h1
  have hrel := delBar_comp_holomorphicCLM hg ψ₀ ψe hψ_fun z₀ vW
  have hv₀ : (fun j ↦ (Manifold.tangentSpaceOpenEquiv (i₀ z₀)).symm (v j)) = vW :=
    funext fun j ↦ (Manifold.tangentSpaceOpenEquiv_symm_apply (i₀ z₀) (v j)).trans
      (Manifold.tangentSpaceOpenEquiv_symm_apply z₀ (v j)).symm
  have hve : (fun j ↦ (Manifold.tangentSpaceOpenEquiv (ie z₀)).symm (v j)) = vW :=
    funext fun j ↦ (Manifold.tangentSpaceOpenEquiv_symm_apply (ie z₀) (v j)).trans
      (Manifold.tangentSpaceOpenEquiv_symm_apply z₀ (v j)).symm
  change (e₀.symmL ℂ x) (((ofComplexManifold E (BundleTypeForms.trivOpens e₀)).delBarType p q
      (Φ.localTrivForm he₀)).1.1 (i₀ z₀)
      (fun j ↦ (Manifold.tangentSpaceOpenEquiv (i₀ z₀)).symm (v j))) =
    (e.symmL ℂ x) (((ofComplexManifold E (BundleTypeForms.trivOpens e)).delBarType p q
      (Φ.localTrivForm he)).1.1 (ie z₀)
      (fun j ↦ (Manifold.tangentSpaceOpenEquiv (ie z₀)).symm (v j)))
  rw [coe_delBarType, coe_delBarType, hv₀, hve, hdel_e₀, hdel_e, hrel]
  apply (e.continuousLinearEquivAt ℂ x hx).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq _ hx, g, z₀,
    ContinuousLinearEquiv.coe_coe, e.continuousLinearMapAt_symmL hx,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx,
    e₀.symmL_apply hx₀, Trivialization.coordChangeL_apply e₀ e ⟨hx₀, hx⟩]

private theorem isSmoothBundleForm_bundleDelBarAt {p q : ℕ} (Φ : BundleTypeForms E F V p q) :
    IsSmoothBundleForm 𝓘(ℝ, E) F V ∞ (bundleDelBarAt Φ) := by
  rw [isSmoothBundleForm_def]; intro x₀
  exact contMDiffAt_of_localTrivSmoothForm x₀
    ((ofComplexManifold E (BundleTypeForms.trivOpens (trivializationAt F V x₀))).delBarType p q
      (Φ.localTrivForm (mem_maximalAtlas_trivializationAt x₀))).1
    (fun y hy ↦ bundleDelBarAt_eq_of_mem Φ (mem_maximalAtlas_trivializationAt x₀) hy)

variable (E F V) in
/-- The coupled Cauchy–Riemann differential `∂̄_V : Ω^{p, q}(M, V) →ₗ[ℂ] Ω^{p, q + 1}(M, V)`
on a holomorphic vector bundle `V`. -/
def bundleDelBar (p q : ℕ) :
    BundleTypeForms E F V p q →ₗ[ℂ] BundleTypeForms E F V p (q + 1) where
  toFun Φ := ⟨⟨bundleDelBarAt Φ, mem_smoothBundleForms.mpr (isSmoothBundleForm_bundleDelBarAt Φ)⟩,
    fun x ↦ isOfType_pullback_trivAt x _⟩
  map_add' Φ Ψ := BundleTypeForms.ext fun x v ↦ by
    have hloc := BundleTypeForms.localTrivForm_add (mem_maximalAtlas_trivializationAt x) Φ Ψ
    change bundleDelBarAt (Φ + Ψ) x v = bundleDelBarAt Φ x v + bundleDelBarAt Ψ x v
    simp [bundleDelBarAt, hloc, Submodule.coe_add, map_add]
  map_smul' c Φ := BundleTypeForms.ext fun x v ↦ by
    have hloc := BundleTypeForms.localTrivForm_smul (mem_maximalAtlas_trivializationAt x) c Φ
    change bundleDelBarAt (c • Φ) x v = c • bundleDelBarAt Φ x v
    simp only [bundleDelBarAt, hloc, map_smul, Submodule.coe_smul,
      ContinuousLinearMap.compContinuousAlternatingMap_coe,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars']
    exact map_smul ((trivializationAt F V x).symmL ℂ x) c _

/-- Pointwise evaluation of `bundleDelBar` in any holomorphic bundle trivialization `e` whose
base set contains `x`. -/
theorem bundleDelBar_apply_of_mem (p q : ℕ) (Φ : BundleTypeForms E F V p q)
    {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    {x : M} (hx : x ∈ e.baseSet)
    (v : Fin (p + (q + 1)) → TangentSpace 𝓘(ℝ, E) x) :
    (bundleDelBar E F V p q Φ).val.1 x v =
      e.symmL ℂ x (((ofComplexManifold E (BundleTypeForms.trivOpens e)).delBarType p q
        (Φ.localTrivForm he)).1.1 ⟨x, hx⟩
        (fun j ↦ (Manifold.tangentSpaceOpenEquiv ⟨x, hx⟩).symm (v j))) := by
  have hbar : (bundleDelBar E F V p q Φ).val.1 x = bundleDelBarAt Φ x := rfl
  rw [hbar, bundleDelBarAt_eq_of_mem Φ he hx]; rfl

/-- Local holomorphic trivializations intertwine `bundleDelBar` with `delBarType`. -/
@[simp, grind =] theorem localTrivForm_bundleDelBar (p q : ℕ) (Φ : BundleTypeForms E F V p q)
    {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V)) :
    (bundleDelBar E F V p q Φ).localTrivForm he =
      (ofComplexManifold E (BundleTypeForms.trivOpens e)).delBarType p q
        (Φ.localTrivForm he) := by
  apply Subtype.ext; apply SmoothBundleForm.ext; intro y v
  rw [BundleTypeForms.localTrivForm_apply, bundleDelBar_apply_of_mem p q Φ he y.2,
    e.continuousLinearMapAt_symmL y.2]
  congr 1; funext j; exact (Manifold.tangentSpaceOpenEquiv y).symm_apply_apply (v j)

/-- Nilpotency `∂̄_V ∘ ∂̄_V = 0` of the coupled Cauchy–Riemann differential. -/
@[simp, grind =] theorem bundleDelBar_comp_bundleDelBar (p q : ℕ) :
    (bundleDelBar E F V p (q + 1)).comp (bundleDelBar E F V p q) = 0 := by
  apply LinearMap.ext; intro Φ; apply BundleTypeForms.ext; intro x v
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have he := mem_maximalAtlas_trivializationAt (E := E) (F := F) (V := V) x
  apply (e.continuousLinearEquivAt ℂ x hx).injective
  have hzero : (e.continuousLinearEquivAt ℂ x hx)
      ((0 : BundleTypeForms E F V p (q + 1 + 1)).val.1 x v) = 0 := map_zero _
  change (e.continuousLinearEquivAt ℂ x hx) ((bundleDelBar E F V p (q + 1)
    (bundleDelBar E F V p q Φ)).val.1 x v) =
    (e.continuousLinearEquivAt ℂ x hx) ((0 : BundleTypeForms E F V p (q + 1 + 1)).val.1 x v)
  rw [hzero, Trivialization.coe_continuousLinearEquivAt_eq _ hx]
  have h1 := congrArg
    (fun (α : (ofComplexManifold E (BundleTypeForms.trivOpens e)).typeForms p (q + 1 + 1)) ↦
      α.1.1 ⟨x, hx⟩ (fun j ↦ (Manifold.tangentSpaceOpenEquiv ⟨x, hx⟩).symm (v j)))
    (localTrivForm_bundleDelBar p (q + 1) (bundleDelBar E F V p q Φ) he)
  rw [localTrivForm_bundleDelBar p q Φ he] at h1
  simp only [BundleTypeForms.localTrivForm_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [h1, coe_delBarType, coe_delBarType, delBar_delBar_ofComplexManifold]; rfl

/-- Applied nilpotency `∂̄_V (∂̄_V Φ) = 0` for any bundle-valued `(p, q)`-form `Φ`. -/
@[simp, grind =] theorem bundleDelBar_bundleDelBar (p q : ℕ) (Φ : BundleTypeForms E F V p q) :
    bundleDelBar E F V p (q + 1) (bundleDelBar E F V p q Φ) = 0 :=
  LinearMap.congr_fun (bundleDelBar_comp_bundleDelBar p q) Φ

private def bundleWedgeTypeAt {r s p q : ℕ}
    (f : (ofComplexManifold E M).typeForms (F := ℂ) r s)
    (Φ : BundleTypeForms E F V p q) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin ((r + p) + (s + q))]→L[ℝ] V x :=
  let e := trivializationAt F V x
  let y : BundleTypeForms.trivOpens e := ⟨x, mem_baseSet_trivializationAt F V x⟩
  ((e.symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
    ((((ofComplexManifold E (BundleTypeForms.trivOpens e)).wedgeWithType
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) r s p q
      (restrictScalarTypeForm _ f)
      (Φ.localTrivForm (mem_maximalAtlas_trivializationAt x))).1.1 y).compContinuousLinearMap
        (Manifold.tangentSpaceOpenEquiv y).symm.toContinuousLinearMap)

private theorem bundleWedgeTypeAt_eq_of_mem {r s p q : ℕ}
    (f : (ofComplexManifold E M).typeForms (F := ℂ) r s) (Φ : BundleTypeForms E F V p q)
    {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V))
    {x : M} (hx : x ∈ e.baseSet) :
    bundleWedgeTypeAt f Φ x =
      let y : BundleTypeForms.trivOpens e := ⟨x, hx⟩
      ((e.symmL ℂ x).restrictScalars ℝ).compContinuousAlternatingMap
        ((((ofComplexManifold E (BundleTypeForms.trivOpens e)).wedgeWithType
          (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) r s p q
          (restrictScalarTypeForm _ f) (Φ.localTrivForm he)).1.1 y).compContinuousLinearMap
            (Manifold.tangentSpaceOpenEquiv y).symm.toContinuousLinearMap) := by
  let e₀ := trivializationAt F V x
  have hx₀ : x ∈ e₀.baseSet := mem_baseSet_trivializationAt F V x
  ext v
  simp only [bundleWedgeTypeAt, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', coe_wedgeWithType, SmoothForm.cast_apply,
    SmoothForm.wedgeWith_apply, ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
    ContinuousLinearMap.lsmul_apply, BundleTypeForms.localTrivForm_apply,
    restrictScalarTypeForm_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  have hR₀ (t : ℝ) (w : F) : (trivializationAt F V x).symmL ℂ x (t • w) =
      t • (trivializationAt F V x).symmL ℂ x w := by
    rw [← algebraMap_smul ℂ t w, ← algebraMap_smul ℂ t ((trivializationAt F V x).symmL ℂ x w)]
    exact LinearMap.map_smul _ _ _
  have hRe (t : ℝ) (w : F) : e.symmL ℂ x (t • w) = t • e.symmL ℂ x w := by
    rw [← algebraMap_smul ℂ t w, ← algebraMap_smul ℂ t (e.symmL ℂ x w)]
    exact LinearMap.map_smul _ _ _
  rw [hR₀, hRe]; congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_zsmul,
    map_smul ((trivializationAt F V x).symmL ℂ x), map_smul (e.symmL ℂ x),
    (trivializationAt F V x).symmL_continuousLinearMapAt hx₀, e.symmL_continuousLinearMapAt hx]

variable (E F V) in
/-- Scalar-bundle exterior product
`Ω^{r, s}(M; ℂ) →ₗ[ℂ] Ω^{p, q}(M, V) →ₗ[ℂ] Ω^{r + p, s + q}(M, V)`. -/
def bundleWedgeType (r s p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) r s →ₗ[ℂ]
      BundleTypeForms E F V p q →ₗ[ℂ] BundleTypeForms E F V (r + p) (s + q) :=
  LinearMap.mk₂ ℂ
    (fun f Φ ↦
      ⟨⟨bundleWedgeTypeAt f Φ, mem_smoothBundleForms.mpr <| by
        rw [isSmoothBundleForm_def]; intro x₀
        have he := mem_maximalAtlas_trivializationAt (E := E) (F := F) (V := V) x₀
        exact contMDiffAt_of_localTrivSmoothForm x₀
          ((ofComplexManifold E (BundleTypeForms.trivOpens _)).wedgeWithType
            (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) r s p q
            (restrictScalarTypeForm _ f) (Φ.localTrivForm he)).1
          (fun y hy ↦ bundleWedgeTypeAt_eq_of_mem f Φ he hy)⟩,
      fun x ↦ isOfType_pullback_trivAt x _⟩)
    (fun f₁ f₂ Φ ↦ BundleTypeForms.ext fun x v ↦ by
      have hr : restrictScalarTypeForm (BundleTypeForms.trivOpens (trivializationAt F V x))
          (f₁ + f₂) = restrictScalarTypeForm _ f₁ + restrictScalarTypeForm _ f₂ := by
        apply Subtype.ext; apply SmoothBundleForm.ext; intro y w; simp [restrictScalarTypeForm]
      change bundleWedgeTypeAt (f₁ + f₂) Φ x v =
        bundleWedgeTypeAt f₁ Φ x v + bundleWedgeTypeAt f₂ Φ x v
      simp [bundleWedgeTypeAt, hr, Submodule.coe_add, map_add])
    (fun c f Φ ↦ BundleTypeForms.ext fun x v ↦ by
      have hr : restrictScalarTypeForm (BundleTypeForms.trivOpens (trivializationAt F V x))
          (c • f) = c • restrictScalarTypeForm _ f := by
        apply Subtype.ext; apply SmoothBundleForm.ext; intro y w; simp [restrictScalarTypeForm]
      change bundleWedgeTypeAt (c • f) Φ x v = c • bundleWedgeTypeAt f Φ x v
      simp only [bundleWedgeTypeAt, hr, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
        ContinuousLinearMap.compContinuousAlternatingMap_coe,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
        ContinuousLinearMap.coe_restrictScalars']
      exact map_smul ((trivializationAt F V x).symmL ℂ x) c _)
    (fun f Φ₁ Φ₂ ↦ BundleTypeForms.ext fun x v ↦ by
      have hloc := BundleTypeForms.localTrivForm_add (mem_maximalAtlas_trivializationAt x) Φ₁ Φ₂
      change bundleWedgeTypeAt f (Φ₁ + Φ₂) x v =
        bundleWedgeTypeAt f Φ₁ x v + bundleWedgeTypeAt f Φ₂ x v
      simp [bundleWedgeTypeAt, hloc, Submodule.coe_add, map_add])
    (fun c f Φ ↦ BundleTypeForms.ext fun x v ↦ by
      have hloc := BundleTypeForms.localTrivForm_smul (mem_maximalAtlas_trivializationAt x) c Φ
      change bundleWedgeTypeAt f (c • Φ) x v = c • bundleWedgeTypeAt f Φ x v
      simp only [bundleWedgeTypeAt, hloc, map_smul, Submodule.coe_smul,
        ContinuousLinearMap.compContinuousAlternatingMap_coe,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
        ContinuousLinearMap.coe_restrictScalars']
      exact map_smul ((trivializationAt F V x).symmL ℂ x) c _)

/-- Local holomorphic trivializations intertwine `bundleWedgeType` with `wedgeWithType`. -/
@[simp, grind =] theorem localTrivForm_bundleWedgeType (r s p q : ℕ)
    (f : (ofComplexManifold E M).typeForms (F := ℂ) r s)
    (Φ : BundleTypeForms E F V p q) {e : Trivialization F (π F V)} [e.IsLinear ℂ]
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M F 𝓘(ℂ, E) ∞).maximalAtlas (TotalSpace F V)) :
    (bundleWedgeType E F V r s p q f Φ).localTrivForm he =
      (ofComplexManifold E (BundleTypeForms.trivOpens e)).wedgeWithType
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) r s p q
        (restrictScalarTypeForm _ f) (Φ.localTrivForm he) := by
  apply Subtype.ext; apply SmoothBundleForm.ext; intro y v
  rw [BundleTypeForms.localTrivForm_apply]
  have hw : (bundleWedgeType E F V r s p q f Φ).val.1 y.1 = bundleWedgeTypeAt f Φ y.1 := rfl
  rw [hw, bundleWedgeTypeAt_eq_of_mem f Φ he y.2]
  dsimp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [e.continuousLinearMapAt_symmL y.2]
  congr 1; funext j; exact (Manifold.tangentSpaceOpenEquiv y).symm_apply_apply (v j)

/-- Graded Leibniz rule `∂̄_V (f ∧ Φ) = ∂̄ f ∧ Φ + (-1)^(r + s) f ∧ ∂̄_V Φ` for scalar
`(r, s)`-forms and bundle-valued `(p, q)`-forms. -/
theorem bundleDelBar_bundleWedgeType (r s p q : ℕ)
    (f : (ofComplexManifold E M).typeForms (F := ℂ) r s)
    (Φ : BundleTypeForms E F V p q) (x : M)
    (v : Fin ((r + p) + (s + q + 1)) → TangentSpace 𝓘(ℝ, E) x) :
    (bundleDelBar E F V (r + p) (s + q) (bundleWedgeType E F V r s p q f Φ)).val.1 x v =
      (bundleWedgeType E F V r (s + 1) p q ((ofComplexManifold E M).delBarType r s f) Φ).val.1 x
        (v ∘ Fin.cast (by omega)) +
      ((-1 : ℝ) ^ (r + s)) •
        (bundleWedgeType E F V r s p (q + 1) f (bundleDelBar E F V p q Φ)).val.1 x
          (v ∘ Fin.cast (by omega)) := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have he := mem_maximalAtlas_trivializationAt (E := E) (F := F) (V := V) x
  apply (e.continuousLinearEquivAt ℂ x hx).injective
  have hadd (a b : V x) : (e.continuousLinearEquivAt ℂ x hx) (a + b) =
      (e.continuousLinearEquivAt ℂ x hx) a + (e.continuousLinearEquivAt ℂ x hx) b := map_add _ a b
  have hsmul (t : ℝ) (a : V x) : (e.continuousLinearEquivAt ℂ x hx) (t • a) =
      t • (e.continuousLinearEquivAt ℂ x hx) a := by
    rw [← algebraMap_smul ℂ t a, ← algebraMap_smul ℂ t ((e.continuousLinearEquivAt ℂ x hx) a)]
    exact map_smul _ _ _
  rw [hadd, hsmul]; simp only [Trivialization.coe_continuousLinearEquivAt_eq _ hx]
  let y : BundleTypeForms.trivOpens e := ⟨x, hx⟩
  let vy : Fin ((r + p) + (s + q + 1)) → TangentSpace 𝓘(ℝ, E) y :=
    fun j ↦ (Manifold.tangentSpaceOpenEquiv y).symm (v j)
  have hlhs := congrArg
    (fun (α : (ofComplexManifold E (BundleTypeForms.trivOpens e)).typeForms (r + p) (s + q + 1)) ↦
      α.1.1 y vy)
    (localTrivForm_bundleDelBar (r + p) (s + q) (bundleWedgeType E F V r s p q f Φ) he)
  rw [localTrivForm_bundleWedgeType r s p q f Φ he] at hlhs
  simp only [BundleTypeForms.localTrivForm_apply, ContinuousLinearEquiv.apply_symm_apply, y, vy]
    at hlhs
  have hr_bar : restrictScalarTypeForm (BundleTypeForms.trivOpens e)
      ((ofComplexManifold E M).delBarType r s f) =
      (ofComplexManifold E (BundleTypeForms.trivOpens e)).delBarType r s
        (restrictScalarTypeForm (BundleTypeForms.trivOpens e) f) := by
    apply Subtype.ext
    simpa [restrictScalarTypeForm] using
      (ofComplexManifold E (BundleTypeForms.trivOpens e)).mpullback_delBar
        (by simpa using (contMDiff_subtype_val (I := 𝓘(ℂ, E))
          (U := BundleTypeForms.trivOpens e)).restrictScalars ℝ)
        (isPseudoholomorphic_iff.mpr fun z ↦ isPseudoholomorphicAt_ofComplexManifold_iff.mpr
          ((contMDiff_subtype_val (I := 𝓘(ℂ, E))
            (U := BundleTypeForms.trivOpens e) (n := ∞)).mdifferentiable (by simp) z)) f.1
  have hrhs1 := congrArg
    (fun (α : (ofComplexManifold E (BundleTypeForms.trivOpens e)).typeForms
        (r + p) (s + 1 + q)) ↦ α.1.1 y (vy ∘ Fin.cast (by omega)))
    (localTrivForm_bundleWedgeType r (s + 1) p q
      ((ofComplexManifold E M).delBarType r s f) Φ he)
  have hrhs2 := congrArg
    (fun (α : (ofComplexManifold E (BundleTypeForms.trivOpens e)).typeForms
        (r + p) (s + (q + 1))) ↦ α.1.1 y (vy ∘ Fin.cast (by omega)))
    (localTrivForm_bundleWedgeType r s p (q + 1) f (bundleDelBar E F V p q Φ) he)
  rw [hr_bar] at hrhs1; rw [localTrivForm_bundleDelBar p q Φ he] at hrhs2
  simp only [BundleTypeForms.localTrivForm_apply, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, y, vy] at hrhs1 hrhs2
  dsimp only [Function.comp_def]
  rw [hlhs, hrhs1, hrhs2, coe_delBarType,
    (ofComplexManifold E (BundleTypeForms.trivOpens e)).delBar_wedgeWithType]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    coe_wedgeWithType, SmoothForm.cast_apply, coe_delBarType]
  congr 1

/-- Canonical `(0, 0)`-form attached to a smooth real section of `V`. -/
def BundleTypeForms.ofContMDiffSection (s : ContMDiffSection 𝓘(ℝ, E) F ∞ V) :
    BundleTypeForms E F V 0 0 where
  val := ⟨fun x ↦
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (s x), by
    rw [mem_smoothBundleForms, isSmoothBundleForm_def]; intro x₀
    rw [contMDiffAt_continuousAlternatingMap_bundle]; refine ⟨contMDiffAt_id, ?_⟩
    have hs := (contMDiffAt_totalSpace_iff.mp (s.contMDiff x₀)).2
    let cCLM : F →L[ℝ] (E [⋀^Fin 0]→L[ℝ] F) :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
    refine (cCLM.contDiff.contDiffAt.comp_contMDiffAt hs).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with y hy
    ext v
    simp only [cCLM, Function.comp_apply, ContinuousAlternatingMap.inCoordinates,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.constOfIsEmpty_apply,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]; rfl⟩
  isOfType x := (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (s x)).isOfType_zero_zero _

omit [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Pointwise evaluation of `BundleTypeForms.ofContMDiffSection s` recovers `s x`. -/
@[simp, grind =] theorem BundleTypeForms.ofContMDiffSection_apply
    (s : ContMDiffSection 𝓘(ℝ, E) F ∞ V) (x : M) (v : Fin 0 → TangentSpace 𝓘(ℝ, E) x) :
    (BundleTypeForms.ofContMDiffSection (E := E) s).val.1 x v = s x := by rfl

/-- On `(0, 0)`-forms induced by smooth sections, `bundleDelBar` agrees pointwise with
`holomorphicDbar`. -/
theorem bundleDelBar_zero_zero_apply_eq_holomorphicDbar
    (s : ContMDiffSection 𝓘(ℝ, E) F ∞ V) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (bundleDelBar E F V 0 0 (BundleTypeForms.ofContMDiffSection s)).val.1 x ![v] =
      holomorphicDbar E F V s x v := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have he := mem_maximalAtlas_trivializationAt (E := E) (F := F) (V := V) x
  let y : BundleTypeForms.trivOpens e := ⟨x, hx⟩
  rw [bundleDelBar_apply_of_mem 0 0 _ he hx, coe_delBarType]
  have hfn : ((BundleTypeForms.ofContMDiffSection s).localTrivForm he).1.1 =
      RoughForm.ofFunction 𝓘(ℝ, E)
        (fun z : BundleTypeForms.trivOpens e ↦ (e ⟨z.1, s z.1⟩).2) := by
    funext z; ext w
    rw [BundleTypeForms.localTrivForm_apply, BundleTypeForms.ofContMDiffSection_apply,
      RoughForm.ofFunction_apply, Trivialization.continuousLinearMapAt_apply_of_mem ℂ e z.2]
  have hvec : (fun i : Fin 1 ↦ (Manifold.tangentSpaceOpenEquiv y).symm (![v] i)) =
      ![(Manifold.tangentSpaceOpenEquiv y).symm v] := funext fun i ↦ by fin_cases i; rfl
  rw [hvec]
  have hform_eq : ((BundleTypeForms.ofContMDiffSection s).localTrivForm he).1 =
      ⟨RoughForm.ofFunction 𝓘(ℝ, E) (fun z : BundleTypeForms.trivOpens e ↦ (e ⟨z.1, s z.1⟩).2),
        hfn ▸ ((BundleTypeForms.ofContMDiffSection s).localTrivForm he).1.2⟩ :=
    Subtype.ext hfn
  rw [hform_eq, delBar_apply_apply]; simp only [RoughForm.ofFunction_apply]
  have hmv (u : TangentSpace 𝓘(ℝ, E) y) :
      mvfderiv 𝓘(ℝ, E) (fun z : BundleTypeForms.trivOpens e ↦ (e ⟨z.1, s z.1⟩).2) y u =
        mvfderiv 𝓘(ℝ, E) (fun b : M ↦ (e ⟨b, s b⟩).2) x
          (Manifold.tangentSpaceOpenEquiv y u) := by
    have hb : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun b : M ↦ (e ⟨b, s b⟩).2) x :=
      (contMDiffAt_totalSpace_iff.mp (s.contMDiff x)).2.mdifferentiableAt (by simp)
    have hsub_ℝ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (Subtype.val : BundleTypeForms.trivOpens e → M) := by
      simpa using (contMDiff_subtype_val (I := 𝓘(ℂ, E))
        (U := BundleTypeForms.trivOpens e)).restrictScalars ℝ
    have hsub := hsub_ℝ.mdifferentiable (by simp) y
    change mvfderiv 𝓘(ℝ, E) ((fun b : M ↦ (e ⟨b, s b⟩).2) ∘ Subtype.val) y u = _
    rw [mvfderiv_comp y hb hsub, ContinuousLinearMap.comp_apply,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  change (e.symmL ℂ x) ((2 : ℂ)⁻¹ • (mvfderiv 𝓘(ℝ, E)
      (fun z : BundleTypeForms.trivOpens e ↦ (e ⟨z.1, s z.1⟩).2) y
        ((Manifold.tangentSpaceOpenEquiv y).symm v) + Complex.I • mvfderiv 𝓘(ℝ, E)
      (fun z : BundleTypeForms.trivOpens e ↦ (e ⟨z.1, s z.1⟩).2) y
        (ofComplexManifold E (BundleTypeForms.trivOpens e) y
          ((Manifold.tangentSpaceOpenEquiv y).symm v)))) = _
  rw [hmv, hmv, ContinuousLinearEquiv.apply_symm_apply,
    ← BundleTypeForms.ofComplexManifold_tangentSpaceOpenEquiv,
    ContinuousLinearEquiv.apply_symm_apply, holomorphicDbar_apply]
  have h2 : (2 : ℂ)⁻¹ = algebraMap ℝ ℂ (2⁻¹ : ℝ) := by simp
  rw [h2, map_smul, algebraMap_smul, map_add, map_smul]

/-! ### 4. Coupled bundle Dolbeault cohomology, trivial bundles, and holomorphic sections -/

namespace BundleDolbeault

variable (E F V) in
/-- Closed `V`-valued `(p, q)`-forms `ker(∂̄_V : Ω^{p, q}(M, V) → Ω^{p, q + 1}(M, V))`. -/
def closedForms (p q : ℕ) : Submodule ℂ (BundleTypeForms E F V p q) :=
  LinearMap.ker (bundleDelBar E F V p q)

/-- Definition of `closedForms` as the kernel of `bundleDelBar`. -/
theorem closedForms_def (p q : ℕ) :
    closedForms E F V p q = LinearMap.ker (bundleDelBar E F V p q) := by rfl

/-- Membership in `closedForms E F V p q` is equivalent to `bundleDelBar E F V p q Φ = 0`. -/
@[simp, grind =] theorem mem_closedForms_iff (p q : ℕ) (Φ : BundleTypeForms E F V p q) :
    Φ ∈ closedForms E F V p q ↔ bundleDelBar E F V p q Φ = 0 := by rfl

variable (E F V) in
/-- Exact `V`-valued `(p, q)`-forms (`⊥` when `q = 0`, `range(∂̄_V)` when `q = q' + 1`). -/
def exactForms (p : ℕ) : (q : ℕ) → Submodule ℂ (BundleTypeForms E F V p q)
  | 0 => ⊥
  | q + 1 => LinearMap.range (bundleDelBar E F V p q)

/-- In antiholomorphic degree `0`, there are no nonzero `∂̄_V`-exact forms. -/
@[simp, grind =] theorem exactForms_zero (p : ℕ) : exactForms E F V p 0 = ⊥ := by rfl

/-- In antiholomorphic degree `q + 1`, `∂̄_V`-exact forms are the range of `bundleDelBar`. -/
@[simp, grind =] theorem exactForms_succ (p q : ℕ) :
    exactForms E F V p (q + 1) = LinearMap.range (bundleDelBar E F V p q) := by rfl

/-- Characterization of `∂̄_V`-exact `(p, q + 1)`-forms as `∂̄_V Ψ` for some `Ψ`. -/
theorem mem_exactForms_succ_iff (p q : ℕ) (Φ : BundleTypeForms E F V p (q + 1)) :
    Φ ∈ exactForms E F V p (q + 1) ↔ ∃ Ψ, bundleDelBar E F V p q Ψ = Φ := by rfl

/-- Every `∂̄_V`-exact `(p, q)`-form is `∂̄_V`-closed. -/
theorem exactForms_le_closedForms (p q : ℕ) :
    exactForms E F V p q ≤ closedForms E F V p q := by
  cases q with
  | zero => exact bot_le
  | succ q => rintro _ ⟨Φ, rfl⟩; exact bundleDelBar_bundleDelBar p q Φ

end BundleDolbeault

variable (E F V) in
/-- Coupled bundle-valued Dolbeault cohomology `H^{p, q}_{∂bar}(M, V)`. -/
structure bundleDolbeaultCohomology (p q : ℕ) where
  /-- Constructor wrapping a quotient cohomology element. -/
  ofQuot ::
  /-- Underlying quotient cohomology class. -/
  val : BundleDolbeault.closedForms E F V p q ⧸
    (BundleDolbeault.exactForms E F V p q).comap (BundleDolbeault.closedForms E F V p q).subtype

namespace bundleDolbeaultCohomology

variable {p q : ℕ}

/-- Extensionality for coupled bundle Dolbeault cohomology classes. -/
@[ext] theorem ext {c₁ c₂ : bundleDolbeaultCohomology E F V p q} (h : c₁.val = c₂.val) :
    c₁ = c₂ := by cases c₁; cases c₂; cases h; rfl

/-- Additive commutative group structure on `bundleDolbeaultCohomology E F V p q`. -/
instance : AddCommGroup (bundleDolbeaultCohomology E F V p q) where
  zero := ⟨0⟩; add a b := ⟨a.val + b.val⟩; neg a := ⟨-a.val⟩; sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul z a := ⟨z • a.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ n a := ext (succ_nsmul a.val n); zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

/-- Complex vector space structure on `bundleDolbeaultCohomology E F V p q`. -/
instance : Module ℂ (bundleDolbeaultCohomology E F V p q) where
  smul c a := ⟨c • a.val⟩; one_smul _ := ext (one_smul ℂ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℂ _)

/-- Cohomology class map `Z^{p, q}_{∂bar}(M, V) →ₗ[ℂ] H^{p, q}_{∂bar}(M, V)`. -/
def mk (p q : ℕ) :
    BundleDolbeault.closedForms E F V p q →ₗ[ℂ] bundleDolbeaultCohomology E F V p q where
  toFun Φ := ⟨Submodule.Quotient.mk Φ⟩
  map_add' _ _ := ext (by rfl)
  map_smul' _ _ := ext (by rfl)

/-- Underlying quotient element of the cohomology class `mk p q Φ`. -/
@[simp, grind =] theorem val_mk (p q : ℕ) (Φ : BundleDolbeault.closedForms E F V p q) :
    (mk p q Φ).val = Submodule.Quotient.mk Φ := by rfl

/-- Every coupled bundle Dolbeault cohomology class is represented by a `∂̄_V`-closed form. -/
theorem mk_surjective (p q : ℕ) : Surjective (mk (E := E) (F := F) (V := V) p q) := by
  rintro ⟨c⟩; obtain ⟨Φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c; exact ⟨Φ, rfl⟩

/-- A `∂̄_V`-closed `(p, q)`-form represents the zero class if and only if it is `∂̄_V`-exact. -/
@[simp, grind =] theorem mk_eq_zero_iff (p q : ℕ) (Φ : BundleDolbeault.closedForms E F V p q) :
    mk p q Φ = 0 ↔ Φ.1 ∈ BundleDolbeault.exactForms E F V p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ext ?_⟩
  · have hval : Submodule.Quotient.mk (p := (BundleDolbeault.exactForms E F V p q).comap
        (BundleDolbeault.closedForms E F V p q).subtype) Φ = 0 := congrArg val h
    exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hval)
  · change Submodule.Quotient.mk Φ = (0 : BundleDolbeault.closedForms E F V p q ⧸ _)
    exact (Submodule.Quotient.mk_eq_zero _).mpr h

end bundleDolbeaultCohomology

/-- In bidegree `(0, 0)`, coupled bundle Dolbeault cohomology `H^{0, 0}_{∂bar}(M, V)` is
canonically isomorphic over `ℂ` to the space `ContMDiffSection 𝓘(ℂ, E) F ∞ V` of global
holomorphic sections of `V`. -/
def bundleDolbeaultCohomology.zeroZeroEquivHolomorphicSections
    [FiniteDimensional ℂ E] [CompleteSpace F] :
    bundleDolbeaultCohomology E F V 0 0 ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ, E) F ∞ V := by
  let toSec : BundleDolbeault.closedForms E F V 0 0 →ₗ[ℂ] ContMDiffSection 𝓘(ℂ, E) F ∞ V :=
    { toFun := fun Φ ↦ ⟨fun x ↦ Φ.1.val.1 x 0, fun x₀ ↦ by
        let e := trivializationAt F V x₀
        have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
        have he := mem_maximalAtlas_trivializationAt (E := E) (F := F) (V := V) x₀
        rw [e.contMDiffAt_section_iff hx₀]
        have hbar0 : (ofComplexManifold E (BundleTypeForms.trivOpens e)).delBar
            (Φ.1.localTrivForm he).1 = 0 := by
          rw [← coe_delBarType, ← localTrivForm_bundleDelBar 0 0 Φ.1 he]
          have h0 : bundleDelBar E F V 0 0 Φ.1 = 0 := Φ.2
          rw [h0]; apply SmoothBundleForm.ext; intro y v
          rw [BundleTypeForms.localTrivForm_apply, BundleTypeForms.zero_val]; exact map_zero _
        let holFn := kerDelBarZeroEquiv E (BundleTypeForms.trivOpens e) F
          ⟨(Φ.1.localTrivForm he).1, LinearMap.mem_ker.mpr hbar0⟩
        have hhol_at := holFn.contMDiff ⟨x₀, hx₀⟩
        rw [contMDiffAt_iff] at hhol_at ⊢; refine ⟨?_, ?_⟩
        · have hreal_sm := (contMDiffAt_continuousAlternatingMap_bundle (IB := 𝓘(ℝ, E))
              (fun x ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] F) x (Φ.1.val.1 x))).mp
              (((isSmoothBundleForm_def ∞ Φ.1.val.1).mp
                (mem_smoothBundleForms.mp Φ.1.val.2)) x₀) |>.2
          have hev_0 : ContinuousAt (fun y ↦
              ContinuousAlternatingMap.inCoordinates E F x₀ y x₀ y (Φ.1.val.1 y) 0) x₀ :=
            ((ContinuousAlternatingMap.apply ℝ E F (0 : Fin 0 → E)).continuous.continuousAt).comp
              hreal_sm.continuousAt
          refine hev_0.congr ?_
          filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
          simp only [ContinuousAlternatingMap.inCoordinates,
            ContinuousLinearMap.compContinuousAlternatingMap_coe,
            ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply]
          rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy]
          exact congrArg (fun u ↦ (e ⟨y, Φ.1.val.1 y u⟩).2) (funext fun i ↦ Fin.elim0 i)
        · have htarget := extChartAt_target_mem_nhdsWithin (I := 𝓘(ℂ, E))
            (⟨x₀, hx₀⟩ : BundleTypeForms.trivOpens e)
          have hpt : extChartAt 𝓘(ℂ, E) (⟨x₀, hx₀⟩ : BundleTypeForms.trivOpens e) ⟨x₀, hx₀⟩ =
              extChartAt 𝓘(ℂ, E) x₀ x₀ := rfl
          rw [hpt] at hhol_at htarget
          rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at htarget
          rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hhol_at ⊢
          refine hhol_at.2.congr_of_eventuallyEq ?_
          filter_upwards [htarget] with z hz
          let yU : BundleTypeForms.trivOpens e :=
            (extChartAt 𝓘(ℂ, E) (⟨x₀, hx₀⟩ : BundleTypeForms.trivOpens e)).symm z
          have hy_eq : (extChartAt 𝓘(ℂ, E) x₀).symm z = yU.1 :=
            (Opens.coe_extChartAt_symm_apply (BundleTypeForms.trivOpens e) ⟨x₀, hx₀⟩ hz).symm
          simp only [Function.comp_apply]
          rw [hy_eq, show holFn yU = ((Φ.1.localTrivForm he).1.1 yU) 0 from
            kerDelBarZeroEquiv_apply _ _, BundleTypeForms.localTrivForm_apply,
            Trivialization.continuousLinearMapAt_apply_of_mem ℂ e yU.2]
          exact congrArg (fun u ↦ (e ⟨yU.1, Φ.1.val.1 yU.1 u⟩).2) (funext fun i ↦ Fin.elim0 i)⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ofSec : ContMDiffSection 𝓘(ℂ, E) F ∞ V →ₗ[ℂ] BundleDolbeault.closedForms E F V 0 0 :=
    { toFun := fun s ↦
        have hsℝ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
            (fun x ↦ TotalSpace.mk' F x (s x)) := fun x ↦ by
          let e := trivializationAt F V x
          have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
          have _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) :=
            contMDiffVectorBundle_restrictScalars_real E F V
          rw [e.contMDiffAt_section_iff hx]
          simpa using ((e.contMDiffAt_section_iff hx).mp (s.contMDiff x)).restrictScalars ℝ
        ⟨BundleTypeForms.ofContMDiffSection ⟨s, hsℝ⟩, by
          rw [BundleDolbeault.mem_closedForms_iff]; apply BundleTypeForms.ext; intro x v
          have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
          rw [hv, bundleDelBar_zero_zero_apply_eq_holomorphicDbar ⟨s, hsℝ⟩ x (v 0)]
          exact DFunLike.congr_fun
            (holomorphicDbar_eq_zero_of_contMDiff E F V s.contMDiff x) (v 0)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| BundleTypeForms.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| BundleTypeForms.ext fun _ _ ↦ rfl }
  let fToFun : bundleDolbeaultCohomology E F V 0 0 → ContMDiffSection 𝓘(ℂ, E) F ∞ V :=
    fun c ↦ Quotient.liftOn' c.val toSec fun Φ₁ Φ₂ h ↦ by
      rw [Submodule.quotientRel_def] at h
      have h0 : Φ₁.1 - Φ₂.1 = 0 := by
        rwa [BundleDolbeault.exactForms_zero, Submodule.mem_comap, Submodule.mem_bot] at h
      exact congrArg toSec (Subtype.ext (sub_eq_zero.mp h0))
  have hfTo_mk (Φ : BundleDolbeault.closedForms E F V 0 0) :
      fToFun (bundleDolbeaultCohomology.mk 0 0 Φ) = toSec Φ := rfl
  let fTo : bundleDolbeaultCohomology E F V 0 0 →ₗ[ℂ] ContMDiffSection 𝓘(ℂ, E) F ∞ V :=
    { toFun := fToFun
      map_add' := fun a b ↦ by
        obtain ⟨Φ₁, rfl⟩ := bundleDolbeaultCohomology.mk_surjective 0 0 a
        obtain ⟨Φ₂, rfl⟩ := bundleDolbeaultCohomology.mk_surjective 0 0 b
        rw [← LinearMap.map_add, hfTo_mk, hfTo_mk, hfTo_mk, LinearMap.map_add]
      map_smul' := fun r a ↦ by
        obtain ⟨Φ, rfl⟩ := bundleDolbeaultCohomology.mk_surjective 0 0 a
        rw [← LinearMap.map_smul, hfTo_mk, RingHom.id_apply, hfTo_mk, LinearMap.map_smul] }
  exact
    { toLinearMap := fTo
      invFun := fun s ↦ bundleDolbeaultCohomology.mk 0 0 (ofSec s)
      left_inv := fun c ↦ by
        obtain ⟨Φ, rfl⟩ := bundleDolbeaultCohomology.mk_surjective 0 0 c
        change bundleDolbeaultCohomology.mk 0 0 (ofSec (toSec Φ)) = _
        congr 1; apply Subtype.ext; apply BundleTypeForms.ext; intro x v
        change (BundleTypeForms.ofContMDiffSection _).val.1 x v = Φ.1.val.1 x v
        rw [BundleTypeForms.ofContMDiffSection_apply]
        exact congrArg (Φ.1.val.1 x) (funext fun i ↦ Fin.elim0 i)
      right_inv := fun s ↦ by ext x; rfl }

/-- Evaluating the global holomorphic section attached to a closed `(0, 0)`-form `Φ` at `x`
recovers `Φ_x(0)`. -/
@[simp, grind =] theorem bundleDolbeaultCohomology.zeroZeroEquivHolomorphicSections_mk_apply
    [FiniteDimensional ℂ E] [CompleteSpace F]
    (Φ : BundleDolbeault.closedForms E F V 0 0) (x : M) :
    bundleDolbeaultCohomology.zeroZeroEquivHolomorphicSections
      (bundleDolbeaultCohomology.mk 0 0 Φ) x = Φ.1.val.1 x 0 := by rfl

end BundleDolbeault

section TrivialBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Complex-linear equivalence between bundle-valued `(p, q)`-forms on `Bundle.Trivial M F` and
`F`-valued `(p, q)`-forms on `M`. -/
def BundleTypeForms.trivialEquiv (p q : ℕ) :
    BundleTypeForms E F (Bundle.Trivial M F) p q ≃ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := F) p q where
  toFun Φ := ⟨Φ.val, ((ofComplexManifold E M).mem_typeForms p q _).mpr
    (SmoothForm.isOfType_iff_forall.mpr ⟨rfl, Φ.isOfType⟩)⟩
  invFun φ := ⟨φ.1, (SmoothForm.isOfType_iff_forall.mp
    (((ofComplexManifold E M).mem_typeForms p q _).mp φ.2)).2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Underlying smooth `F`-valued form of `BundleTypeForms.trivialEquiv p q Φ`. -/
@[simp, grind =] theorem BundleTypeForms.val_trivialEquiv (p q : ℕ)
    (Φ : BundleTypeForms E F (Bundle.Trivial M F) p q) :
    (BundleTypeForms.trivialEquiv p q Φ).1 = Φ.val := by rfl

/-- Underlying smooth bundle form of `(BundleTypeForms.trivialEquiv p q).symm φ`. -/
@[simp, grind =] theorem BundleTypeForms.val_trivialEquiv_symm (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    ((BundleTypeForms.trivialEquiv (E := E) (F := F) (M := M) p q).symm φ).val = φ.1 := by rfl

/-- On the trivial holomorphic bundle `Bundle.Trivial M F`, `bundleDelBar` intertwines with
`delBarType` under `BundleTypeForms.trivialEquiv`. -/
theorem bundleDelBar_trivialEquiv (p q : ℕ)
    (Φ : BundleTypeForms E F (Bundle.Trivial M F) p q) :
    BundleTypeForms.trivialEquiv p (q + 1) (bundleDelBar E F (Bundle.Trivial M F) p q Φ) =
      (ofComplexManifold E M).delBarType p q (BundleTypeForms.trivialEquiv p q Φ) := by
  let e : Trivialization F (π F (Bundle.Trivial M F)) := Bundle.Trivial.trivialization M F
  have _ : MemTrivializationAtlas e := ⟨mem_singleton _⟩
  have he := Trivialization.mem_maximalAtlas_of_memTrivializationAtlas 𝓘(ℂ, E) ∞ e
  apply Subtype.ext; apply SmoothBundleForm.ext; intro x v
  let y : BundleTypeForms.trivOpens e := ⟨x, mem_univ x⟩
  have h1 := congrArg
    (fun (α : (ofComplexManifold E (BundleTypeForms.trivOpens e)).typeForms p (q + 1)) ↦
      α.1.1 y (fun j ↦ (Manifold.tangentSpaceOpenEquiv y).symm (v j)))
    (localTrivForm_bundleDelBar p q Φ he)
  simp only [BundleTypeForms.localTrivForm_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  have he_id (z : M) (w : F) : e.continuousLinearMapAt ℂ z w = w := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e (mem_univ z)]; rfl
  rw [he_id] at h1
  rw [BundleTypeForms.val_trivialEquiv, coe_delBarType, BundleTypeForms.val_trivialEquiv]
  have h1' : (bundleDelBar E F (Bundle.Trivial M F) p q Φ).val.1 x v = _ := h1
  rw [h1', coe_delBarType]
  have hsub_ℂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : BundleTypeForms.trivOpens e → M) :=
    contMDiff_subtype_val
  have hsub_ℝ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : BundleTypeForms.trivOpens e → M) := by
    simpa using hsub_ℂ.restrictScalars ℝ
  have hpb := congrArg
    (fun (α : SmoothForm 𝓘(ℝ, E) (BundleTypeForms.trivOpens e) F (p + q + 1)) ↦
      α.1 y (fun j ↦ (Manifold.tangentSpaceOpenEquiv y).symm (v j)))
    ((ofComplexManifold E (BundleTypeForms.trivOpens e)).mpullback_delBar hsub_ℝ
      (isPseudoholomorphic_iff.mpr fun z ↦
        isPseudoholomorphicAt_ofComplexManifold_iff.mpr (hsub_ℂ.mdifferentiable (by simp) z))
      Φ.val)
  have hloc_eq : (Φ.localTrivForm he).1 = SmoothForm.mpullback Subtype.val hsub_ℝ Φ.val := by
    apply SmoothBundleForm.ext; intro z w
    simp only [BundleTypeForms.localTrivForm_apply, he_id, SmoothForm.coe_mpullback,
      mpullback_subtype_val_apply, Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  rw [hloc_eq]; refine hpb.symm.trans ?_
  rw [SmoothForm.coe_mpullback, mpullback_apply]; congr 1; funext j
  rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

/-- On the trivial holomorphic bundle `M × F`, coupled bundle Dolbeault cohomology is canonically
isomorphic over `ℂ` to `dolbeaultCohomology E M F p q`. -/
def bundleDolbeaultCohomology.trivialEquiv (p q : ℕ) :
    bundleDolbeaultCohomology E F (Bundle.Trivial M F) p q ≃ₗ[ℂ]
      dolbeaultCohomology E M F p q := by
  let ZTo : BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q →ₗ[ℂ]
      Dolbeault.closedForms E M F p q :=
    { toFun := fun Φ ↦ ⟨BundleTypeForms.trivialEquiv p q Φ.1, by
        rw [Dolbeault.mem_closedForms, ← coe_delBarType, ← bundleDelBar_trivialEquiv]
        have h0 : bundleDelBar E F (Bundle.Trivial M F) p q Φ.1 = 0 := Φ.2
        rw [h0, map_zero, Submodule.coe_zero]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ZInv : Dolbeault.closedForms E M F p q →ₗ[ℂ]
      BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q :=
    { toFun := fun φ ↦ ⟨(BundleTypeForms.trivialEquiv p q).symm φ.1, by
        rw [BundleDolbeault.mem_closedForms_iff]
        apply (BundleTypeForms.trivialEquiv p (q + 1)).injective
        rw [map_zero, bundleDelBar_trivialEquiv, LinearEquiv.apply_symm_apply]
        apply Subtype.ext; rw [coe_delBarType, Submodule.coe_zero]
        exact (Dolbeault.mem_closedForms p q φ.1).mp φ.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hZTo (Φ : BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q) : ZInv (ZTo Φ) = Φ :=
    Subtype.ext (LinearEquiv.symm_apply_apply (BundleTypeForms.trivialEquiv p q) Φ.1)
  have hZInv (ψ : Dolbeault.closedForms E M F p q) : ZTo (ZInv ψ) = ψ :=
    Subtype.ext (LinearEquiv.apply_symm_apply (BundleTypeForms.trivialEquiv p q) ψ.1)
  have hexact (Φ : BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q) :
      Φ.1 ∈ BundleDolbeault.exactForms E F (Bundle.Trivial M F) p q ↔
        (ZTo Φ).1 ∈ Dolbeault.exactForms E M F p q := by
    cases q with
    | zero =>
      rw [BundleDolbeault.exactForms_zero, Dolbeault.exactForms_zero,
        Submodule.mem_bot, Submodule.mem_bot]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · change BundleTypeForms.trivialEquiv p 0 Φ.1 = 0; rw [h, map_zero]
      · apply (BundleTypeForms.trivialEquiv p 0).injective; rw [map_zero]; exact h
    | succ q =>
      rw [BundleDolbeault.exactForms_succ, LinearMap.mem_range, Dolbeault.mem_exactForms_succ]
      refine ⟨fun ⟨Ψ, hΨ⟩ ↦ ⟨BundleTypeForms.trivialEquiv p q Ψ, ?_⟩,
        fun ⟨ψ, hψ⟩ ↦ ⟨(BundleTypeForms.trivialEquiv p q).symm ψ, ?_⟩⟩
      · have hc := congrArg Subtype.val ((bundleDelBar_trivialEquiv p q Ψ).symm.trans
          (congrArg (BundleTypeForms.trivialEquiv p (q + 1)) hΨ))
        rwa [coe_delBarType] at hc
      · apply (BundleTypeForms.trivialEquiv p (q + 1)).injective
        rw [bundleDelBar_trivialEquiv, LinearEquiv.apply_symm_apply]
        apply Subtype.ext; rw [coe_delBarType]; exact hψ
  let f₁ : bundleDolbeaultCohomology E F (Bundle.Trivial M F) p q →ₗ[ℂ]
      dolbeaultCohomology E M F p q :=
    LinearMap.liftOfSurjective
      (M := BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q)
      (M₂ := bundleDolbeaultCohomology E F (Bundle.Trivial M F) p q)
      (M₃ := dolbeaultCohomology E M F p q)
      (f := bundleDolbeaultCohomology.mk p q)
      (bundleDolbeaultCohomology.mk_surjective p q)
      ⟨(dolbeaultCohomology.mk p q).comp ZTo, fun Φ hΦ ↦ by
        rw [LinearMap.mem_ker, bundleDolbeaultCohomology.mk_eq_zero_iff] at hΦ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, dolbeaultCohomology.mk_eq_zero_iff]
        exact (hexact Φ).mp hΦ⟩
  let f₂ : dolbeaultCohomology E M F p q →ₗ[ℂ]
      bundleDolbeaultCohomology E F (Bundle.Trivial M F) p q :=
    LinearMap.liftOfSurjective
      (M := Dolbeault.closedForms E M F p q)
      (M₂ := dolbeaultCohomology E M F p q)
      (M₃ := bundleDolbeaultCohomology E F (Bundle.Trivial M F) p q)
      (f := dolbeaultCohomology.mk p q)
      (dolbeaultCohomology.mk_surjective p q)
      ⟨(bundleDolbeaultCohomology.mk p q).comp ZInv, fun φ hφ ↦ by
        rw [LinearMap.mem_ker, dolbeaultCohomology.mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, bundleDolbeaultCohomology.mk_eq_zero_iff,
          hexact, hZInv]
        exact hφ⟩
  have hf₁_mk (Φ : BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q) :
      f₁ (bundleDolbeaultCohomology.mk p q Φ) = dolbeaultCohomology.mk p q (ZTo Φ) :=
    LinearMap.equivOfSurjective_apply _ _
  have hf₂_mk (φ : Dolbeault.closedForms E M F p q) :
      f₂ (dolbeaultCohomology.mk p q φ) = bundleDolbeaultCohomology.mk p q (ZInv φ) :=
    LinearMap.equivOfSurjective_apply _ _
  exact
    { toLinearMap := f₁
      invFun := f₂
      left_inv := fun c ↦ by
        obtain ⟨Φ, rfl⟩ := bundleDolbeaultCohomology.mk_surjective p q c
        rw [LinearMap.toFun_eq_coe, hf₁_mk, hf₂_mk, hZTo]
      right_inv := fun c ↦ by
        obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q c
        rw [hf₂_mk, LinearMap.toFun_eq_coe, hf₁_mk, hZInv] }

/-- Evaluation of `bundleDolbeaultCohomology.trivialEquiv` on the class of a closed form `Φ`. -/
@[simp, grind =] theorem bundleDolbeaultCohomology.trivialEquiv_mk (p q : ℕ)
    (Φ : BundleDolbeault.closedForms E F (Bundle.Trivial M F) p q) :
    bundleDolbeaultCohomology.trivialEquiv p q (bundleDolbeaultCohomology.mk p q Φ) =
      dolbeaultCohomology.mk p q ⟨BundleTypeForms.trivialEquiv p q Φ.1, by
        rw [Dolbeault.mem_closedForms, ← coe_delBarType, ← bundleDelBar_trivialEquiv]
        have h0 : bundleDelBar E F (Bundle.Trivial M F) p q Φ.1 = 0 := Φ.2
        rw [h0, map_zero, Submodule.coe_zero]⟩ :=
  LinearMap.equivOfSurjective_apply _ _

end TrivialBundle

end HermitianManifold
