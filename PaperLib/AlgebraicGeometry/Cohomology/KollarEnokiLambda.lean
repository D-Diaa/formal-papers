module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleLaplacian
public import PaperLib.AlgebraicGeometry.Cohomology.KollarChernCurvature
public import PaperLib.AlgebraicGeometry.Cohomology.KollarDolbeault
public import PaperLib.AlgebraicGeometry.Cohomology.KollarFlatKahler
public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeStar
public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerIdentities
public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerNormal
public import PaperLib.AlgebraicGeometry.Cohomology.KollarLineBridge
public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy

import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Bundle Lefschetz `Λ`, Curved Pointwise Enoki Positivity, and `ℂℙᵏ` Cohomology Reduction

This module establishes:
1. Bundle Lefschetz contraction `Λ`: `lefschetzLambdaBundle`, `lefschetzLambdaBundle_mapHom`,
   `lefschetzLambdaBundle_mulNpowSectionHom`.
2. Curved pointwise and `L²` Enoki curvature nonnegativity and equality characterization:
   `enoki_bundlePointwiseInner_re_nonneg`, `enoki_bundleL2Inner_re_nonneg`,
   `enoki_wedgeOneZeroNpow_delBundle_eq_zero_of_bundleL2Inner_re_le_zero`,
   `eq_zero_of_mulNpowSectionHom_eq_zero_of_dense`.
3. `ℂℙᵏ` analytic structure sheaf cohomology reduction:
   `holomorphicStructureSheafIsoTrivial`, `sheafHUnitIsoDolbeaultTrivial`,
   `dolbeaultClassOfClosed`,
   `subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace_of_delHarmonic`.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Opposite TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold Matrix TauCeti.ComplexManifold ComplexConjugate ComplexOrder
open scoped RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

/-- Finite-dimensionality of `Fin d → ℂ` over `ℝ`. -/
local instance instFiniteDimensionalRealFinComplexEnokiLambda (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-- Smooth real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealInfOfComplexEnokiLambda {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›

/-- `C^2` real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealTwoOfComplexEnokiLambda {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)

/-- `C^1` real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealOneOfComplexEnokiLambda {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Bundle Lefschetz contraction `Λ` -/

section LefschetzLambdaBundle

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma isLocalDiffeomorph_opens_inclusion_man {U V : Opens M} (h : U ≤ V) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (Opens.inclusion h) := by
  have hcont : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (Opens.inclusion h) :=
    contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) h
  intro y
  have hcomp := mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))
    (I'' := 𝓘(ℂ, Fin d → ℂ)) y
    ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := V)).mdifferentiableAt (by simp))
    (hcont.mdifferentiableAt (by simp))
  let eRefl : TangentSpace 𝓘(ℂ, Fin d → ℂ) y ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin d → ℂ) (Opens.inclusion h y) :=
    ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)
  have hmf : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (Opens.inclusion h) y =
      (eRefl : TangentSpace 𝓘(ℂ, Fin d → ℂ) y →L[ℂ]
        TangentSpace 𝓘(ℂ, Fin d → ℂ) (Opens.inclusion h y)) := by
    ext v; have h1 := congrArg (fun L ↦ (L v : Fin d → ℂ)) hcomp
    have h2 : (Subtype.val ∘ Opens.inclusion h : U → M) = Subtype.val := rfl
    rw [h2, ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply] at h1
    exact h1.symm
  have hint : (𝓘(ℂ, Fin d → ℂ)).IsInteriorPoint y := by
    rw [ModelWithCorners.isInteriorPoint_iff, (isOpen_extChartAt_target y).interior_eq]
    exact mem_extChartAt_target y
  exact isLocalDiffeomorphAt_of_mfderiv_eq hcont.contMDiffOn isOpen_univ (Set.mem_univ y) hint
    (by simp) (e := eRefl) hmf.symm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
private lemma mfderiv_opens_inclusion_real {U V : Opens M} (h : U ≤ V)
    (y : U) (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion h) y u : Fin d → ℂ) = u := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) y
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := V)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) h).mdifferentiableAt (by simp))
  have h1 := congrArg (fun L ↦ (L u : Fin d → ℂ)) hcomp
  have h2 : (Subtype.val ∘ Opens.inclusion h : U → M) = Subtype.val := rfl
  rw [h2, ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val,
    Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply] at h1
  exact h1.symm

private lemma mpullback_inclusion_apply_eq {U V : Opens M} (h : U ≤ V) {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k) (x : U) (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) h) φ).1
        x v = φ.1 (Opens.inclusion h x) (fun a ↦ (v a : Fin d → ℂ)) := by
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  exact congrArg (φ.1 (Opens.inclusion h x)) (funext fun a ↦ mfderiv_opens_inclusion_real h x (v a))

private lemma mpullback_inclusion_restrictKahler {U V : Opens M} (h : U ≤ V)
    (σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) h)
      (restrictKahlerForm V σ) = restrictKahlerForm U σ := by
  ext z w
  change (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) h)
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ)).1 z w =
    (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val σ).1 z w
  rw [SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.coe_mpullback, mpullback_apply,
    SmoothForm.coe_mpullback, mpullback_apply]
  congr 1; funext a
  rw [Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply,
    Manifold.tangentSpaceOpenEquiv_apply, mfderiv_opens_inclusion_real h z (w a)]

private lemma lefschetzLambdaSmooth_congr_form {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N} (h₁ : σ₁.IsKahler (Fin d → ℂ))
    (h₂ : σ₂.IsKahler (Fin d → ℂ)) (heq : σ₁ = σ₂) (k : ℕ)
    (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ (k + 2)) :
    lefschetzLambdaSmooth h₁ k ψ = lefschetzLambdaSmooth h₂ k ψ := by subst heq; rfl

private lemma lefschetzLambdaSmooth_apply_of_compat {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {U V O : Opens M} (hU : O ≤ U) (hV : O ≤ V) {k : ℕ}
    (φU : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ (k + 2)) (φV : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ (k + 2))
    (g : O → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (hcompat : ∀ (y : O) (w : Fin (k + 2) → Fin d → ℂ),
      φU.1 (Opens.inclusion hU y) w = g y * φV.1 (Opens.inclusion hV y) w)
    (y : O) (v : Fin k → Fin d → ℂ) :
    (lefschetzLambdaSmooth (isKahler_restrict U hσ) k φU).1 (Opens.inclusion hU y) v =
      g y * (lefschetzLambdaSmooth (isKahler_restrict V hσ) k φV).1 (Opens.inclusion hV y) v := by
  have hpb_eq : SmoothForm.mpullback (Opens.inclusion hU)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) hU) φU =
      smulSmoothForm g hg (SmoothForm.mpullback (Opens.inclusion hV)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) hV) φV) :=
    Subtype.ext <| funext fun z ↦ DFunLike.ext _ _ fun w ↦ by
      rw [mpullback_inclusion_apply_eq hU φU z w, smulSmoothForm_apply,
        mpullback_inclusion_apply_eq hV φV z w]; exact hcompat z w
  have hpb {W : Opens M} (hW : O ≤ W) (φW : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 2)) :
      (lefschetzLambdaSmooth (isKahler_restrict W hσ) k φW).1 (Opens.inclusion hW y) v =
        (lefschetzLambdaSmooth (isKahler_restrict O hσ) k (SmoothForm.mpullback (Opens.inclusion hW)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) hW) φW)).1 y v :=
    (mpullback_inclusion_apply_eq hW _ y v).symm.trans <|
      congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) O ℂ k ↦ η.1 y v) <|
        (lefschetzLambdaSmooth_mpullback (isKahler_restrict W hσ)
          (isLocalDiffeomorph_opens_inclusion_man hW) k φW).trans <|
          lefschetzLambdaSmooth_congr_form _ (isKahler_restrict O hσ)
            (mpullback_inclusion_restrictKahler hW σ) k _
  rw [hpb hU φU, hpb hV φV, hpb_eq]
  exact congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) y [⋀^Fin k]→L[ℝ] ℂ ↦ A v)
    (lefschetzLambdaSmooth_smulSmooth (isKahler_restrict O hσ) k g hg _ y)

/-- Global dual Lefschetz contraction `Λ : A^{p+1, q+1}(M, L) →ₗ[ℂ] A^{p, q}(M, L)` on smooth
`L`-valued `(p + 1, q + 1)`-forms, defined locally via `lefschetzLambdaSmooth`. -/
def lefschetzLambdaBundle {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) :
    BundleDolbeaultForm L ⊤ (p + 1) (q + 1) →ₗ[ℂ] BundleDolbeaultForm L ⊤ p q where
  toFun α :=
    ⟨fun i ↦
      ⟨lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
            (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1),
        ((ofComplexManifold (Fin d → ℂ) _).mem_typeForms p q _).mpr <|
          lefschetzLambdaSmooth_isOfType (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
            ((((ofComplexManifold (Fin d → ℂ) _).mem_typeForms (p + 1) (q + 1) _).mp
              (α.localForm i).2).cast (show (p + 1) + (q + 1) = (p + q) + 2 by omega))⟩,
      fun i j x _ hi hj v ↦ by
        let O : Opens M := L.cover i ⊓ L.cover j
        have hU : O ≤ ⊤ ⊓ L.cover i := fun _ hy ↦ ⟨trivial, hy.1⟩
        have hV : O ≤ ⊤ ⊓ L.cover j := fun _ hy ↦ ⟨trivial, hy.2⟩
        have hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ L.cocycle i j y.1) := by
          simpa only [modelWithCornersSelf_restrictScalars] using
            (L.holomorphic_cocycle i j).restrictScalars ℝ
        exact lefschetzLambdaSmooth_apply_of_compat hσ hU hV
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega) (α.localForm i).1)
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega) (α.localForm j).1)
          (fun y : O ↦ L.cocycle i j y.1) hg
          (fun y w ↦ (SmoothForm.cast_apply (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
            (α.localForm i).1 (Opens.inclusion hU y) w).trans
            ((α.compat i j y.1 trivial y.2.1 y.2.2 _).trans (congrArg (L.cocycle i j y.1 * ·)
              (SmoothForm.cast_apply (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
                (α.localForm j).1 (Opens.inclusion hV y) w).symm)))
          ⟨x, hi, hj⟩ v⟩
  map_add' α β := BundleDolbeaultForm.ext fun i x v ↦ by
    change (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
        (LinearEquiv.cast _ ((α.localForm i).1 + (β.localForm i).1))).1 x v =
      (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          (LinearEquiv.cast _ (α.localForm i).1)).1 x v +
        (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
          (LinearEquiv.cast _ (β.localForm i).1)).1 x v
    rw [map_add, map_add]; rfl
  map_smul' c α := by
    simp only [RingHom.id_apply]; refine BundleDolbeaultForm.ext fun i x v ↦ ?_
    have hcs : LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (c • (α.localForm i).1) =
        c • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
          (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1 :=
      Subtype.ext <| funext fun y ↦ DFunLike.ext _ _ fun w ↦
        (SmoothForm.cast_apply (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
          (c • (α.localForm i).1) y w).trans <|
          congrArg (c * ·) (SmoothForm.cast_apply (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
            (α.localForm i).1 y w).symm
    change (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
        (LinearEquiv.cast _ (c • (α.localForm i).1))).1 x v =
      c * (lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
        (LinearEquiv.cast _ (α.localForm i).1)).1 x v
    rw [hcs, map_smul]; rfl

/-- Local smooth-form formula for `lefschetzLambdaBundle`. -/
@[simp] theorem lefschetzLambdaBundle_localForm_coe {L : HolomorphicLineBundle (Fin d → ℂ) M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) (i : L.ι) :
    ((lefschetzLambdaBundle hσ p q α).localForm i).1 =
      lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (p + q)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
          (show (p + 1) + (q + 1) = (p + q) + 2 by omega) (α.localForm i).1) := by rfl

/-- Any holomorphic line bundle morphism commutes with `lefschetzLambdaBundle`. -/
theorem lefschetzLambdaBundle_mapHom {L₁ L₂ : HolomorphicLineBundle (Fin d → ℂ) M}
    (f : HolomorphicLineBundleHom L₁ L₂) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (α : BundleDolbeaultForm L₁ ⊤ (p + 1) (q + 1)) :
    lefschetzLambdaBundle hσ p q (BundleDolbeaultForm.mapHom f ⊤ (p + 1) (q + 1) α) =
      BundleDolbeaultForm.mapHom f ⊤ p q (lefschetzLambdaBundle hσ p q α) := by
  refine BundleDolbeaultForm.ext fun j x v ↦ ?_
  obtain ⟨i, hi⟩ := L₁.exists_mem_cover x.1
  let O : Opens M := L₂.cover j ⊓ L₁.cover i
  have hU : O ≤ ⊤ ⊓ L₂.cover j := fun _ hy ↦ ⟨trivial, hy.1⟩
  have hV : O ≤ ⊤ ⊓ L₁.cover i := fun _ hy ↦ ⟨trivial, hy.2⟩
  have hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : O ↦ f.map j i y.1) := by
    simpa only [modelWithCornersSelf_restrictScalars] using (f.holomorphic j i).restrictScalars ℝ
  exact (lefschetzLambdaSmooth_apply_of_compat hσ hU hV
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega)
      ((BundleDolbeaultForm.mapHom f ⊤ (p + 1) (q + 1) α).localForm j).1)
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) (by omega) (α.localForm i).1)
    (fun y : O ↦ f.map j i y.1) hg
    (fun y w ↦ (SmoothForm.cast_apply (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
      ((BundleDolbeaultForm.mapHom f ⊤ (p + 1) (q + 1) α).localForm j).1
      (Opens.inclusion hU y) w).trans
      ((BundleDolbeaultForm.mapHom_apply_of_mem f ⊤ (p + 1) (q + 1) α j i
        ⟨y.1, trivial, y.2.1⟩ y.2.2 _).trans (congrArg (f.map j i y.1 * ·)
          (SmoothForm.cast_apply (show (p + 1) + (q + 1) = (p + q) + 2 by omega)
            (α.localForm i).1 (Opens.inclusion hV y) w).symm)))
    ⟨x.1, x.2.2, hi⟩ v).trans (BundleDolbeaultForm.mapHom_apply_of_mem f ⊤ p q
      (lefschetzLambdaBundle hσ p q α) j i x hi v).symm

/-- Multiplication by a global holomorphic section `s ∈ H⁰(M, L^{⊗ m})` commutes with
`lefschetzLambdaBundle`. -/
theorem lefschetzLambdaBundle_mulNpowSectionHom {L : HolomorphicLineBundle (Fin d → ℂ) M} (m : ℕ)
    (s : HolomorphicSection (L.npow m)) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (α : BundleDolbeaultForm L ⊤ (p + 1) (q + 1)) :
    lefschetzLambdaBundle hσ p q
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
          ⊤ (p + 1) (q + 1) α) =
      BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q
        (lefschetzLambdaBundle hσ p q α) :=
  lefschetzLambdaBundle_mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s) hσ p q α

end LefschetzLambdaBundle

/-! ### 2. Linear unitary flattening and curved pointwise Enoki positivity -/

section FlatHelpers

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

lemma pairedWedge_one_apply_eq_wedgeOne_enoki {k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin (k + 1) → Fin d → ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η β
        (v ∘ Fin.cast (Nat.add_comm 1 k)) = wedgeOne η β v := by
  induction k with
  | zero =>
    have hv : v = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    have hcomp : v ∘ Fin.cast (Nat.add_comm 1 0) = ![v 0] := funext fun a ↦ by fin_cases a; rfl
    rw [hcomp, ContinuousAlternatingMap.pairedWedge_apply_zero_right, mulℂ_apply, hv,
      wedgeOne_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero]
    exact congrArg (η ![v 0] * β ·) (Subsingleton.elim _ _)
  | succ m ih =>
    have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Matrix.cons_head_tail v).symm
    let w : Fin (0 + 1 + m) → Fin d → ℂ := Fin.tail v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)
    have harg : v ∘ Fin.cast (Nat.add_comm 1 (m + 1)) = Matrix.vecCons (v 0) w := funext fun a ↦ by
      cases a using Fin.cases with | zero => rfl | succ j => exact congrArg v (Fin.ext rfl)
    have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := m)
      mulℂ mulℂ.continuous₂ η β (v 0) w
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
    have hfirst : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          (η.curryLeftTopological (v 0)) β
          (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) = η ![v 0] * β (Fin.tail v) := by
      rw [ContinuousAlternatingMap.pairedWedge_apply]
      have h0 : (η.curryLeftTopological (v 0)) 0 = η ![v 0] := by
        rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        congr 1; ext a; fin_cases a; rfl
      have hperm (σ : Equiv.Perm (Fin (0 + (m + 1)))) : Equiv.Perm.sign σ • mulℂ
            (η.curryLeftTopological (v 0) fun i ↦
              (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) (σ (Fin.castAdd _ i)))
            (β fun j ↦
              (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) (σ (Fin.natAdd 0 j))) =
          η ![v 0] * β (Fin.tail v) := by
        have hi0 : (fun i : Fin 0 ↦ (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega))
            (σ (Fin.castAdd (m + 1) i))) = 0 := Subsingleton.elim _ _
        have hβarg : (fun j : Fin (m + 1) ↦ (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega))
            (σ (Fin.natAdd 0 j))) =
            Fin.tail v ∘ ((finCongr (Nat.zero_add (m + 1))).permCongr σ) := funext fun j ↦ by
          simp only [Function.comp_apply, w, Equiv.permCongr_apply, finCongr_symm_apply,
            finCongr_apply]; exact congrArg v (Fin.ext (by simp))
        rw [hi0, h0, hβarg, mulℂ_apply]
        change Equiv.Perm.sign σ • (η ![v 0] * β.toAlternatingMap _) = _
        rw [β.toAlternatingMap.map_perm (Fin.tail v) _, Equiv.Perm.sign_permCongr, Units.smul_def,
          Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
        have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        linear_combination (η ![v 0] * β (Fin.tail v)) * hsq
      simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, Nat.factorial_zero, Nat.cast_one, one_mul, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [show (0 + (m + 1)).factorial = (m + 1).factorial by simp, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), one_mul]
    have hsec : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (β.curryLeftTopological (v 0)) w = wedgeOne η (β.curryLeft (v 0)) (Fin.tail v) := by
      have hce : β.curryLeftTopological (v 0) = β.curryLeft (v 0) :=
        DFunLike.ext _ _ fun _ ↦
          (ContinuousAlternatingMap.curryLeftTopological_apply_apply ..).trans
          (ContinuousAlternatingMap.curryLeft_apply_apply ..).symm
      rw [hce]; exact ih (β.curryLeft (v 0)) (Fin.tail v)
    have hwc := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦ A (Fin.tail v))
      (curryLeft_wedgeOne η β (v 0))
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hv] at hwc
    rw [harg, hcur, hfirst, hsec, pow_one, neg_one_smul, ← sub_eq_add_neg, hwc]

lemma pairedWedge_one_one_left_eq {k : ℕ}
    (η₁ η₂ : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin (k + 2) → Fin d → ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η₁ η₂) β
        (v ∘ Fin.cast (show (1 + 1) + k = k + 2 by omega)) = wedgeOne η₁ (wedgeOne η₂ β) v := by
  rw [ContinuousAlternatingMap.pairedWedge_assoc mulℂ mulℂ mulℂ mulℂ
    mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂
    (fun a b c ↦ by simp [mulℂ_apply, mul_assoc]) η₁ η₂ β]
  let v1 : Fin ((1 + k) + 1) → Fin d → ℂ := v ∘ Fin.cast (show (1 + k) + 1 = k + 2 by omega)
  have harg : (v ∘ Fin.cast (show (1 + 1) + k = k + 2 by omega)) ∘
      Fin.cast (Nat.add_assoc 1 1 k).symm = v1 ∘ Fin.cast (Nat.add_comm 1 (1 + k)) :=
    funext fun _ ↦ congrArg v (Fin.ext rfl)
  rw [harg, pairedWedge_one_apply_eq_wedgeOne_enoki, wedgeOne_apply, wedgeOne_apply]
  refine Finset.sum_equiv (finCongr (show (1 + k) + 1 = k + 2 by omega))
    (fun _ ↦ by simp) (fun i _ ↦ ?_)
  have hi : (finCongr (show (1 + k) + 1 = k + 2 by omega) i : ℕ) = (i : ℕ) := rfl
  have hv1 : v1 i = v (finCongr (show (1 + k) + 1 = k + 2 by omega) i) := rfl
  rw [hi, hv1]; congr 1
  rw [← pairedWedge_one_apply_eq_wedgeOne_enoki η₂ β
    ((finCongr (show (1 + k) + 1 = k + 2 by omega) i).removeNth v)]
  congr 1; funext j; simp only [Function.comp_apply, Fin.removeNth, Fin.succAbove, v1]
  split_ifs with h1 h2 h2
  · exact congrArg v (Fin.ext rfl)
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_cast, finCongr_apply] at h1 h2; omega
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_cast, finCongr_apply] at h1 h2; omega
  · exact congrArg v (Fin.ext rfl)

lemma oneZero_eq_sum_dzForm (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 1 0) :
    η = ∑ a : Fin d, η ![Pi.single (M := fun _ : Fin d ↦ ℂ) a 1] • dzForm d a := by
  have hupd1 (w z : Fin d → ℂ) : Function.update ![w] 0 z = ![z] := funext fun j ↦ by
    fin_cases j; rfl
  have hI (u : Fin d → ℂ) : η ![Complex.I • u] = Complex.I * η ![u] := by
    have h1 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ A ![u])
      (ContinuousAlternatingMap.isOfType_iff.mp hη).2
    rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_one,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
    have hc : (((1 : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) * Complex.I = Complex.I := by simp
    have hsm : (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) u = Complex.I • u := rfl
    simpa only [hupd1, hc, Matrix.cons_val_zero, hsm] using h1
  have hlin (w₁ w₂ : Fin d → ℂ) : η ![w₁ + w₂] = η ![w₁] + η ![w₂] := by
    simpa only [hupd1] using η.map_update_add ![w₁] 0 w₁ w₂
  have hr (r : ℝ) (w : Fin d → ℂ) : η ![r • w] = (r : ℂ) * η ![w] := by
    simpa only [hupd1, Complex.real_smul] using η.map_update_smul ![w] 0 r w
  have hsmul (c : ℂ) (u : Fin d → ℂ) : η ![c • u] = c * η ![u] := by
    have hcu : c • u = c.re • u + c.im • (Complex.I • u) := by
      ext b; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      linear_combination -u b * Complex.re_add_im c
    rw [hcu, hlin, hr, hr, hI]; linear_combination η ![u] * Complex.re_add_im c
  ext v; have hv : v = ![v 0] := funext fun j ↦ by fin_cases j; rfl
  rw [hv]
  have hsum : v 0 = ∑ a : Fin d, v 0 a • Pi.single (M := fun _ : Fin d ↦ ℂ) a (1 : ℂ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  have hη_sum (s : Finset (Fin d)) (f : Fin d → Fin d → ℂ) :
      η ![∑ a ∈ s, f a] = ∑ a ∈ s, η ![f a] := by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; rw [← hupd1 0 0]; exact η.map_update_zero _ 0
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
  conv_lhs => rw [hsum, hη_sum]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    dzForm_apply, Matrix.cons_val_zero, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hsmul, mul_comm]

lemma conj_oneZero_eq_sum_dzBarForm (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 1 0) :
    (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap η) =
      ∑ a : Fin d, conj (η ![Pi.single (M := fun _ : Fin d ↦ ℂ) a 1]) • dzBarForm d a := by
  ext v; have hv : v = ![v 0] := funext fun j ↦ by fin_cases j; rfl
  rw [hv]; change conj (η ![v 0]) = _
  simpa only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    dzForm_apply, dzBarForm_apply, Matrix.cons_val_zero, smul_eq_mul, map_sum, map_mul] using
    congrArg (fun A : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ conj (A ![v 0])) (oneZero_eq_sum_dzForm η hη)

/-- Construct a local biholomorphism `φ : W → U` centered at `0 ∈ W` sending `0 ↦ y` whose
pullback of the Kähler form `σ` equals `stdKahlerForm d` at `0`. -/
lemma exists_flat_localBiholomorph {U : Opens M}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U} (hσ : σ.IsKahler (Fin d → ℂ)) (y : U) :
    ∃ (W : Opens (Fin d → ℂ)) (h0 : (0 : Fin d → ℂ) ∈ W) (φ : W → U)
      (hφ : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ φ),
      φ ⟨0, h0⟩ = y ∧
      (∀ u v : Fin d → ℂ,
        ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff σ).1 ⟨0, h0⟩ ![u, v] : ℂ) =
          stdKahlerForm d ![u, v]) ∧
      Function.Surjective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ ⟨0, h0⟩) := by
  let σy : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := σ.1 y
  let e1 : Fin d → Fin d → ℂ := fun a ↦ Pi.single (M := fun _ : Fin d ↦ ℂ) a (1 : ℂ)
  let h₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b ↦
    ((σy ![e1 a, Complex.I • e1 b] : ℝ) : ℂ) - Complex.I * ((σy ![e1 a, e1 b] : ℝ) : ℂ)
  have hinv (u v : Fin d → ℂ) : σy ![Complex.I • u, Complex.I • v] = σy ![u, v] := by
    have hJ (w : Fin d → ℂ) :
        (ofComplexManifold (Fin d → ℂ) U).toEndomorphism y w = Complex.I • w := by
      rw [toEndomorphism_ofComplexManifold]; rfl
    exact ((SmoothBundleForm.eval₂_apply σ y _ _).symm.trans
      (by simpa only [hJ] using SmoothTwoForm.invariant_iff.mp hσ.invariant y u v)).trans
      (SmoothBundleForm.eval₂_apply σ y u v)
  have hskew (u v : Fin d → ℂ) : σy ![v, u] = -σy ![u, v] := by
    have hsw : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := funext fun j ↦ by
      fin_cases j <;> rfl
    have h := σy.toAlternatingMap.map_swap ![u, v] (by decide : (0 : Fin 2) ≠ 1)
    rw [hsw] at h; exact h
  have hupd0 (w₁ w₂ v : Fin d → ℂ) : Function.update ![w₁, v] 0 w₂ = ![w₂, v] := funext fun j ↦ by
    fin_cases j <;> rfl
  have hupd1 (u w₁ w₂ : Fin d → ℂ) : Function.update ![u, w₁] 1 w₂ = ![u, w₂] := funext fun j ↦ by
    fin_cases j <;> rfl
  have hskewI (u v : Fin d → ℂ) : σy ![u, Complex.I • v] = σy ![v, Complex.I • u] := by
    have h1 := hinv u (Complex.I • v)
    have hII : Complex.I • (Complex.I • v) = -v := by
      ext b; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination v b * Complex.I_sq
    have hneg : σy ![Complex.I • u, -v] = -σy ![Complex.I • u, v] := by
      have h := σy.toAlternatingMap.map_update_neg ![Complex.I • u, v] 1 v
      rw [hupd1, hupd1] at h; exact h
    rw [hII, hneg, ← hskew (Complex.I • u) v] at h1; exact h1.symm
  have h0_herm : h₀.IsHermitian := by
    ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, h₀, Complex.star_def, map_sub,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hskewI (e1 b) (e1 a), hskew (e1 b) (e1 a)]; push_cast; ring
  have h0_eval (u v : Fin d → ℂ) :
      hermitianKahlerForm (fun _ ↦ h₀) 0 ![u, v] = (σy ![u, v] : ℂ) := by
    have hdecomp (w : Fin d → ℂ) :
        w = ∑ a : Fin d, ((w a).re • e1 a + (w a).im • (Complex.I • e1 a)) := by
      ext b; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, e1, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro a _ hab; simp [Ne.symm hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have haddL (z₁ z₂ z : Fin d → ℂ) : σy ![z₁ + z₂, z] = σy ![z₁, z] + σy ![z₂, z] := by
      simpa only [hupd0] using σy.map_update_add ![z₁, z] 0 z₁ z₂
    have haddR (z z₁ z₂ : Fin d → ℂ) : σy ![z, z₁ + z₂] = σy ![z, z₁] + σy ![z, z₂] := by
      simpa only [hupd1] using σy.map_update_add ![z, z₁] 1 z₁ z₂
    have hsmL (r : ℝ) (z₁ z₂ : Fin d → ℂ) : σy ![r • z₁, z₂] = r * σy ![z₁, z₂] := by
      simpa only [hupd0, smul_eq_mul] using σy.map_update_smul ![z₁, z₂] 0 r z₁
    have hsmR (r : ℝ) (z₁ z₂ : Fin d → ℂ) : σy ![z₁, r • z₂] = r * σy ![z₁, z₂] := by
      simpa only [hupd1, smul_eq_mul] using σy.map_update_smul ![z₁, z₂] 1 r z₂
    have hsumL (s : Finset (Fin d)) (f : Fin d → Fin d → ℂ) (z : Fin d → ℂ) :
        σy ![∑ a ∈ s, f a, z] = ∑ a ∈ s, σy ![f a, z] := by
      classical
      induction s using Finset.induction with
      | empty => simpa only [Finset.sum_empty, hupd0] using σy.map_update_zero ![0, z] 0
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, haddL, ih]
    have hsumR (z : Fin d → ℂ) (s : Finset (Fin d)) (f : Fin d → Fin d → ℂ) :
        σy ![z, ∑ b ∈ s, f b] = ∑ b ∈ s, σy ![z, f b] := by
      rw [← neg_inj, ← hskew z (∑ b ∈ s, f b), hsumL, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ hskew z (f b)
    have hbilin : (σy ![u, v] : ℂ) = ∑ a : Fin d, ∑ b : Fin d,
          (((u a).re * (v b).re + (u a).im * (v b).im) * (σy ![e1 a, e1 b] : ℂ) +
            ((u a).re * (v b).im - (u a).im * (v b).re) * (σy ![e1 a, Complex.I • e1 b] : ℂ)) := by
      conv_lhs => rw [hdecomp u, hsumL]
      push_cast; refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs => rw [hdecomp v, hsumR]
      push_cast; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hswI : σy ![Complex.I • e1 a, e1 b] = -σy ![e1 a, Complex.I • e1 b] :=
        (hskew (e1 b) (Complex.I • e1 a)).trans (congrArg Neg.neg (hskewI (e1 b) (e1 a)))
      simp_rw [haddL, haddR, hsmL, hsmR, hinv, hswI]; push_cast; ring
    rw [hermitianKahlerForm_apply, hbilin]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap : ∑ a : Fin d, ∑ b : Fin d, h₀ a b * (v a * conj (u b)) =
        ∑ a : Fin d, ∑ b : Fin d, conj (h₀ a b) * (v b * conj (u a)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simpa only [Matrix.conjTranspose_apply, Complex.star_def] using
        congrArg (· * (v b * conj (u a))) (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M b a)
          h0_herm).symm
    rw [hswap, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [h₀, Matrix.of_apply, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
  have h0_pos : h₀.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos h0_herm fun w hw_ne ↦ by
    let w' : Fin d → ℂ := fun a ↦ conj (w a)
    have hw'_ne : w' ≠ 0 := fun h0 ↦ hw_ne <| funext fun a ↦ (map_eq_zero conj).mp (congrFun h0 a)
    have hdot : (star w) ⬝ᵥ (h₀.mulVec w) =
        ∑ a : Fin d, ∑ b : Fin d, h₀ a b * (w' a * conj (w' b)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum, w',
        Complex.conj_conj]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hev : ∑ a : Fin d, ∑ b : Fin d, h₀ a b * (w' a * conj (w' b)) =
        (σy ![w', Complex.I • w'] : ℂ) := by
      have h1 := h0_eval w' (Complex.I • w'); rw [hermitianKahlerForm_apply] at h1; rw [← h1]
      have h2 (a b : Fin d) : h₀ a b * (w' a * conj ((Complex.I • w') b) -
          (Complex.I • w') a * conj (w' b)) =
          (-2 * Complex.I) * (h₀ a b * (w' a * conj (w' b))) := by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]; ring
      simp_rw [h2, ← Finset.mul_sum]
      rw [← mul_assoc,
        show Complex.I / 2 * (-2 * Complex.I) = 1 by linear_combination -Complex.I_sq,
        one_mul]
    have hpos_real : 0 < σy ![w', Complex.I • w'] := by
      let yg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric y
      let w'g : TangentSpace 𝓘(ℝ, Fin d → ℂ) yg := w'
      have hi : @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) yg) _ w'g w'g =
          σy ![w', Complex.I • w'] := by
        rw [WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner,
          SmoothBundleForm.eval₂_apply]
        have hm : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) WithMetric.ofWithMetric yg w'g :
            Fin d → ℂ) = w' := by rw [WithMetric.mfderiv_ofWithMetric]; rfl
        have hJ : (ofComplexManifold (Fin d → ℂ) U).toEndomorphism yg.ofWithMetric w' =
            Complex.I • w' := by rw [toEndomorphism_ofComplexManifold]; rfl
        change (σ.1 y) ![_, (ofComplexManifold (Fin d → ℂ) U).toEndomorphism yg.ofWithMetric _] = _
        rw [hm, hJ]; rfl
      rw [← hi]; exact real_inner_self_pos.mpr hw'_ne
    rw [hdot, hev]; exact Complex.lt_def.mpr ⟨hpos_real, rfl⟩
  obtain ⟨B, ⟨Bu, hBu⟩, hBhB⟩ := exists_mul_conjTranspose_eq_one h0_pos
  let Mmat : Matrix (Fin d) (Fin d) ℂ := Bᵀ
  let Minv : Matrix (Fin d) (Fin d) ℂ :=
    ((Bu⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)ᵀ
  have hM_mul : Mmat * Minv = 1 := by
    rw [← Matrix.transpose_mul, ← hBu, Units.inv_mul, Matrix.transpose_one]
  have hM_mul' : Minv * Mmat = 1 := by
    rw [← Matrix.transpose_mul, ← hBu, Units.mul_inv, Matrix.transpose_one]
  let Mcle : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    ({ toFun := Mmat.mulVec, invFun := Minv.mulVec, map_add' := Mmat.mulVec_add,
       map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul],
       left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, hM_mul'],
       right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, hM_mul] } :
      (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)).toContinuousLinearEquiv
  have hM_std (u v : Fin d → ℂ) : (σy ![Mcle u, Mcle v] : ℂ) = stdKahlerForm d ![u, v] := by
    rw [← h0_eval (Mcle u) (Mcle v), hermitianKahlerForm_apply, stdKahlerForm_apply]
    have hquad (w₁ w₂ : Fin d → ℂ) :
        ∑ a : Fin d, ∑ b : Fin d, h₀ a b * (Mcle w₁ a * conj (Mcle w₂ b)) =
          ∑ c : Fin d, w₁ c * conj (w₂ c) := by
      have h1 (a b : Fin d) : h₀ a b * (Mcle w₁ a * conj (Mcle w₂ b)) =
          ∑ c : Fin d, ∑ r : Fin d, (B c a * h₀ a b * Bᴴ b r) * (w₁ c * conj (w₂ r)) := by
        change h₀ a b * ((∑ c, B c a * w₁ c) * conj (∑ r, B r b * w₂ r)) = _
        rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul]; simp only [Matrix.conjTranspose_apply, Complex.star_def]; ring
      simp_rw [h1]
      trans ∑ c : Fin d, ∑ r : Fin d,
          (∑ a : Fin d, ∑ b : Fin d, B c a * h₀ a b * Bᴴ b r) * (w₁ c * conj (w₂ r))
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hcr (r : Fin d) : (∑ a : Fin d, ∑ b : Fin d, B c a * h₀ a b * Bᴴ b r) =
            (1 : Matrix (Fin d) (Fin d) ℂ) c r := by
          rw [← hBhB]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        simp_rw [hcr, Matrix.one_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro r _ hrc; simp [Ne.symm hrc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
    simp_rw [mul_sub, Finset.sum_sub_distrib, hquad]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  let e := chartAt (Fin d → ℂ) y
  let aff : (Fin d → ℂ) → (Fin d → ℂ) := fun z ↦ e y + Mcle z
  let W : Opens (Fin d → ℂ) := ⟨aff ⁻¹' e.target, e.open_target.preimage
    (continuous_const.add Mcle.continuous)⟩
  have h0 : (0 : Fin d → ℂ) ∈ W := by
    change e y + Mcle 0 ∈ e.target
    rw [map_zero, add_zero]; exact e.map_source (mem_chart_source (Fin d → ℂ) y)
  let φ : W → U := fun z ↦ e.symm (aff z.1)
  have hφ_zero : φ ⟨0, h0⟩ = y := by
    change e.symm (e y + Mcle 0) = y
    rw [map_zero, add_zero]; exact e.left_inv (mem_chart_source (Fin d → ℂ) y)
  have haff_hol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ aff :=
    (contDiff_const.add Mcle.contDiff).contMDiff
  have hφ_hol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ φ := fun z ↦
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (x := y)).contMDiffAt
      (e.open_target.mem_nhds z.2)).comp z ((haff_hol z.1).comp z (contMDiff_subtype_val z))
  have hφ_ld : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ φ := fun z ↦ by
    have hmd_sub := (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞)
      (U := W)).mdifferentiableAt (x := z) (by simp)
    have hmd_aff := haff_hol.mdifferentiableAt (x := z.1) (by simp)
    have hmd_symm := ((contMDiffOn_chart_symm (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞)
      (x := y)).mdifferentiableOn (by simp) (aff z.1) z.2).mdifferentiableAt
      (e.open_target.mem_nhds z.2)
    have hmd_e := ((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (x := y)).mdifferentiableOn
      (by simp) (φ z) (e.map_target z.2)).mdifferentiableAt
      (e.open_source.mem_nhds (e.map_target z.2))
    have hcc := (mfderiv_comp z hmd_symm (hmd_aff.comp z hmd_sub)).trans
      (congrArg _ (mfderiv_comp z hmd_aff hmd_sub))
    have haff_d : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) aff z.1 = Mcle.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_const (e y) z.1).add Mcle.hasFDerivAt).fderiv.trans (zero_add _)
    have he_r : (e ∘ e.symm) =ᶠ[𝓝 (aff z.1)] _root_.id := by
      filter_upwards [e.open_target.mem_nhds z.2] with w hw; exact e.right_inv hw
    have he_l : (e.symm ∘ e) =ᶠ[𝓝 (φ z)] _root_.id := by
      filter_upwards [e.open_source.mem_nhds (e.map_target z.2)] with w hw; exact e.left_inv hw
    have hcomp_r : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e (φ z)).comp
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e.symm (aff z.1)) =
        ContinuousLinearMap.id ℂ _ :=
      (mfderiv_comp (aff z.1) hmd_e hmd_symm).symm.trans
        ((hasMFDerivAt_id (I := 𝓘(ℂ, Fin d → ℂ)) (aff z.1)).congr_of_eventuallyEq he_r).mfderiv
    have hcomp_l : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e.symm (aff z.1)).comp
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e (φ z)) = ContinuousLinearMap.id ℂ _ := by
      have hms : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e.symm (e (φ z)) := by
        rw [show e (φ z) = aff z.1 from e.right_inv z.2]; exact hmd_symm
      have hc := (mfderiv_comp (φ z) hms hmd_e).symm.trans
        ((hasMFDerivAt_id (I := 𝓘(ℂ, Fin d → ℂ)) (φ z)).congr_of_eventuallyEq he_l).mfderiv
      rw [show e (φ z) = aff z.1 from e.right_inv z.2] at hc; exact hc
    let eCLE : TangentSpace 𝓘(ℂ, Fin d → ℂ) z ≃L[ℂ] TangentSpace 𝓘(ℂ, Fin d → ℂ) (φ z) :=
      Mcle.trans (ContinuousLinearEquiv.equivOfInverse
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e.symm (aff z.1))
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e (φ z))
        (fun v ↦ congrArg (fun L ↦ L v) hcomp_r) (fun v ↦ congrArg (fun L ↦ L v) hcomp_l))
    have hmf_eq : (eCLE : TangentSpace 𝓘(ℂ, Fin d → ℂ) z →L[ℂ]
        TangentSpace 𝓘(ℂ, Fin d → ℂ) (φ z)) = mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) φ z := by
      ext v; have h1 := congrArg (fun L ↦ L v) hcc
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        Manifold.tangentSpaceOpenEquiv_apply, haff_d] at h1; exact h1.symm
    have hint : (𝓘(ℂ, Fin d → ℂ)).IsInteriorPoint z := by
      rw [ModelWithCorners.isInteriorPoint_iff, (isOpen_extChartAt_target z).interior_eq]
      exact mem_extChartAt_target z
    exact isLocalDiffeomorphAt_of_mfderiv_eq hφ_hol.contMDiffOn isOpen_univ (Set.mem_univ z) hint
      (by simp) (e := eCLE) hmf_eq
  have hmf (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : W)) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ ⟨0, h0⟩ u : Fin d → ℂ) = Mcle u := by
    have hmd_sub := (contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
      (U := W)).mdifferentiableAt (x := (⟨0, h0⟩ : W)) (by simp)
    have haff_R : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ aff := by
      simpa only [modelWithCornersSelf_restrictScalars] using haff_hol.restrictScalars ℝ
    have hmd_aff := haff_R.mdifferentiableAt (x := (0 : Fin d → ℂ)) (by simp)
    have hmd_symm := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)
      (x := y)).mdifferentiableOn (by simp) (aff 0) h0).mdifferentiableAt
      (e.open_target.mem_nhds h0)
    have hcomp1 := (mfderiv_comp (⟨0, h0⟩ : W) hmd_symm
      (hmd_aff.comp (⟨0, h0⟩ : W) hmd_sub)).trans
      (congrArg _ (mfderiv_comp (⟨0, h0⟩ : W) hmd_aff hmd_sub))
    have hcomp1_u : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ ⟨0, h0⟩ u : Fin d → ℂ) =
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm (aff 0)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) aff 0 (u : Fin d → ℂ)) : Fin d → ℂ) := by
      have h1 := congrArg (fun L ↦ (L u : Fin d → ℂ)) hcomp1
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        Manifold.tangentSpaceOpenEquiv_apply] at h1
      exact h1
    rw [hcomp1_u]
    have haff_d : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) aff 0 u = Mcle u := by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) ↦ L u)
        (((hasFDerivAt_const (e y) (0 : Fin d → ℂ)).add
          (Mcle.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).fderiv.trans (zero_add _))
    rw [haff_d]
    have haff0 : aff 0 = e y := by simp [aff]
    have hmd_e := ((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (x := y)).mdifferentiableOn
      (by simp) y (mem_chart_source (Fin d → ℂ) y)).mdifferentiableAt
      (e.open_source.mem_nhds (mem_chart_source (Fin d → ℂ) y))
    have he_r : (e ∘ e.symm) =ᶠ[𝓝 (e y)] _root_.id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source (Fin d → ℂ) y))]
        with w hw; exact e.right_inv hw
    have hcr := (mfderiv_comp (e y) (by simpa only [e.left_inv (mem_chart_source (Fin d → ℂ) y)]
      using hmd_e) (by simpa only [haff0] using hmd_symm)).symm.trans
      ((hasMFDerivAt_id (I := 𝓘(ℝ, Fin d → ℂ)) (e y)).congr_of_eventuallyEq he_r).mfderiv
    rw [e.left_inv (mem_chart_source (Fin d → ℂ) y)] at hcr
    have he_id : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e y = ContinuousLinearMap.id ℝ _ := by
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source (Fin d → ℂ) y)]
      exact ContinuousLinearMap.ext fun w ↦ tangentCoordChange_self (I := 𝓘(ℝ, Fin d → ℂ))
        (x := y) (v := w) (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) y)
    rw [he_id] at hcr
    have hcr_u : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm (e y) (Mcle u) : Fin d → ℂ) =
        Mcle u := congrArg (fun L ↦ (L (Mcle u) : Fin d → ℂ)) hcr
    exact (congrArg (fun p : Fin d → ℂ ↦
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm p (Mcle u) : Fin d → ℂ)) haff0).trans hcr_u
  refine ⟨W, h0, φ, hφ_ld, hφ_zero, ?_, ?_⟩
  · intro u v
    let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : W) := u
    let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : W) := v
    change ((SmoothForm.mpullback φ (hφ_ld.restrictScalars ℝ).contMDiff σ).1 ⟨0, h0⟩
      ![u', v'] : ℂ) = stdKahlerForm d ![u, v]
    rw [SmoothForm.mpullback_apply]
    have hvec : (fun a : Fin 2 ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ ⟨0, h0⟩
        (![u', v'] a)) = ![Mcle u, Mcle v] := funext fun a ↦ by fin_cases a <;> simpa using hmf _
    rw [hvec, hφ_zero]; exact hM_std u v
  · intro w
    let u0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨0, h0⟩ : W) := Mcle.symm (w : Fin d → ℂ)
    exact ⟨u0, (hmf u0).trans (Mcle.apply_symm_apply (w : Fin d → ℂ))⟩

lemma kahlerVolumeForm_apply_pos_enoki {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M)
    (c : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (hc : c.orientation = (kahlerOrientation (d := d) (M := M)).orientationAt x) :
    0 < (kahlerVolumeForm hσ).1 x c := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
  let cg : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) := c
  rw [kahlerVolumeForm_apply]
  change 0 < riemannianVolumeForm (kahlerWithMetricOrientation hσ) xg cg
  rw [riemannianVolumeForm_apply]
  exact _root_.Orientation.volumeForm_apply_pos_iff.mpr
    (hc.trans (orientationAt_kahlerWithMetricOrientation hσ xg).symm)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] in
lemma dense_sec_ne_zero_in_cover {L : HolomorphicLineBundle (Fin d → ℂ) M} {m : ℕ}
    (s : HolomorphicSection (L.npow m))
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    (i : L.ι) : Dense {y : (⊤ ⊓ L.cover i : Opens M) | s.sec i ⟨y.1, y.2.2⟩ ≠ 0} := by
  intro y; rw [mem_closure_iff]; intro U hU hyU
  obtain ⟨z, ⟨⟨z', hz'U, rfl⟩, j, hj, hsec_j⟩⟩ := hs_dense.inter_open_nonempty _
    ((⊤ ⊓ L.cover i : Opens M).isOpenEmbedding'.isOpenMap U hU) ⟨y.1, y, hyU, rfl⟩
  refine ⟨z', hz'U, ?_⟩
  let im : (L.npow m).ι := i; let jm : (L.npow m).ι := j
  change s.sec im ⟨z'.1, z'.2.2⟩ ≠ 0; rw [s.compat im jm z'.1 z'.2.2 hj]
  exact mul_ne_zero ((L.npow m).cocycle_ne_zero im jm z'.1 z'.2.2 hj) hsec_j

/-- Injectivity of multiplication by a global holomorphic section `s ∈ H⁰(M, L^{⊗ m})` with dense
nonvanishing locus on smooth `L`-valued `(p, q)`-forms. -/
theorem eq_zero_of_mulNpowSectionHom_eq_zero_of_dense {L : HolomorphicLineBundle (Fin d → ℂ) M}
    (m : ℕ) (s : HolomorphicSection (L.npow m))
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    (h0 : BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
      ⊤ p q α = 0) : α = 0 := by
  refine BundleDolbeaultForm.ext fun i y v ↦ ?_
  have hvan : {z : (⊤ ⊓ L.cover i : Opens M) | s.sec i ⟨z.1, z.2.2⟩ ≠ 0} ⊆
      {z : (⊤ ⊓ L.cover i : Opens M) | (α.localForm i).1.1 z = 0} := fun z hsz ↦
    DFunLike.ext _ _ fun w ↦ by
      have hm := congrArg (fun β : BundleDolbeaultForm (L.npow (m + 1)) ⊤ p q ↦
        (β.localForm i).1.1 z w) h0
      have happ := BundleDolbeaultForm.mapHom_apply_of_mem
        (HolomorphicLineBundleHom.mulNpowSectionHom L m s) ⊤ p q α i i z z.2.2 w
      rw [HolomorphicLineBundleHom.mulNpowSectionHom_map, L.cocycle_self i z.1 z.2.2, one_mul,
        s.eval_of_mem i z.2.2] at happ
      exact (mul_eq_zero.mp (happ.symm.trans hm)).resolve_left hsz
  have hy0 : (α.localForm i).1.1 y = 0 :=
    (((α.localForm i).1.isSmoothForm.isClosed_zeroSet.closure_subset_iff.mpr hvan).trans_eq'
      (dense_sec_ne_zero_in_cover s hs_dense i).closure_eq) (Set.mem_univ y)
  rw [hy0]; rfl

end FlatHelpers
end AlgebraicGeometry.Kollar
