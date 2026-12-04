module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarEnokiLambda
public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy

import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Curved Pointwise Enoki Positivity and `ℂℙᵏ` Cohomology Reduction

This module establishes:
1. Curved pointwise and `L²` Enoki curvature nonnegativity and equality characterization:
   `enoki_bundlePointwiseInner_re_nonneg`, `enoki_bundleL2Inner_re_nonneg`,
   `enoki_wedgeOneZeroNpow_delBundle_eq_zero_of_bundleL2Inner_re_le_zero`.
2. `ℂℙᵏ` analytic structure sheaf cohomology reduction:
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
local instance instFiniteDimensionalRealFinComplexEnoki (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-- Smooth real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealInfOfComplexEnoki {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›

/-- `C^2` real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealTwoOfComplexEnoki {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)

/-- `C^1` real manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealOneOfComplexEnoki {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

section EnokiCurvature

variable {d' : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (d' + 1) → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M]

private lemma kahlerPointwiseInner_cast_enoki {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (φ ψ : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℂ k₁) (x : N) :
    kahlerPointwiseInner hσ φ ψ x =
      kahlerPointwiseInner hσ
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk φ)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n) hk ψ) x := by subst hk; rfl

private lemma kahlerPointwiseInner_sum_left {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin (d' + 1) → ℂ) N] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ N]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    {ι : Type*} (S : Finset ι) {k : ℕ}
    (F : ι → SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℂ k) (x : N) :
    kahlerPointwiseInner hσ (∑ a ∈ S, F a) ψ x =
      ∑ a ∈ S, kahlerPointwiseInner hσ (F a) ψ x := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℂ k) =
        (0 : ℂ) • (0 : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) N ℂ k) := (zero_smul ℂ _).symm
    rw [h0, kahlerPointwiseInner_smul_left, map_zero, zero_mul]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, kahlerPointwiseInner_add_left, ih]

private lemma isOfType_at_open {W : Opens (Fin (d' + 1) → ℂ)} {k p q : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) W ℂ k)
    (hφ : φ.IsOfType (ofComplexManifold (Fin (d' + 1) → ℂ) W) p q) (z : W) :
    (φ.1 z : (Fin (d' + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ)) p q := by
  have hpt := (SmoothForm.isOfType_iff_forall.mp hφ).2 z
  let φz : (Fin (d' + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ := φ.1 z
  refine ContinuousAlternatingMap.isOfType_iff.mpr
    ⟨(ContinuousAlternatingMap.isOfType_iff.mp hpt).1, ?_⟩
  change (Complex.I • ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ)).alternatingDerivation φz =
    (((p : ℂ) - (q : ℂ)) * Complex.I) • φz
  ext v; let vz : Fin k → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z := v
  have hv := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z [⋀^Fin k]→L[ℝ] ℂ ↦ A vz)
    (ContinuousAlternatingMap.isOfType_iff.mp hpt).2
  rw [ContinuousLinearMap.alternatingDerivation_apply] at hv
  rw [ContinuousLinearMap.alternatingDerivation_apply]
  have hJ (w : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z) :
      ((ofComplexManifold (Fin (d' + 1) → ℂ) W).toEndomorphism z w : Fin (d' + 1) → ℂ) =
        (Complex.I • ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ)) w := by
    rw [toEndomorphism_ofComplexManifold]; rfl
  simp only [hJ] at hv; exact hv

private lemma mpullback_pairedWedge_apply {U : Opens M} {W : Opens (Fin (d' + 1) → ℂ)}
    {φ : W → U} (hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ)
    {k l : ℕ} (α : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ k)
    (β : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ l) (z₀ : W)
    (w : Fin (k + l) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (α.1 (φ z₀)) (β.1 (φ z₀))
        (fun a ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (w a)) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((SmoothForm.mpullback φ hφR α).1 z₀) ((SmoothForm.mpullback φ hφR β).1 z₀) w := by
  have h1 := congrArg (fun ξ : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) W ℂ (k + l) ↦ ξ.1 z₀ w)
    (SmoothForm.mpullback_wedgeWith mulℂ φ hφR α β)
  have hL : (SmoothForm.mpullback φ hφR (SmoothForm.wedgeWith mulℂ α β)).1 z₀ w =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (α.1 (φ z₀)) (β.1 (φ z₀))
        (fun a ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (w a)) := by
    rw [SmoothForm.mpullback_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  have hR : (SmoothForm.wedgeWith mulℂ (SmoothForm.mpullback φ hφR α)
        (SmoothForm.mpullback φ hφR β)).1 z₀ w =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((SmoothForm.mpullback φ hφR α).1 z₀) ((SmoothForm.mpullback φ hφR β).1 z₀) w := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  exact hL.symm.trans (h1.trans hR)

/-- Pointwise inner product evaluation for a single rank-one `(1, 0)`-term `θ ∧ θ̄` in a flat
unitary frame centered at `z₀`. -/
private lemma enoki_rank1_inner_eq {U : Opens M} {W : Opens (Fin (d' + 1) → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U} (hσU : σ.IsKahler (Fin (d' + 1) → ℂ))
    {φ : W → U} (hφ : IsLocalDiffeomorph 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ φ)
    (hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ) (z₀ : W)
    (hflat : ∀ u v : Fin (d' + 1) → ℂ,
      ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff σ).1 z₀ ![u, v] : ℂ) =
        stdKahlerForm (d' + 1) ![u, v])
    {q : ℕ} (hcast : (d' + 1) + (q + 1) = (d' + q) + 2)
    (αU : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) (d' + 1) (q + 1))
    (lamForm : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) d' q)
    (hlam : (SmoothForm.mpullback φ hφR lamForm.1).1 z₀ =
      lefschetzLambda ((SmoothForm.mpullback φ hφR
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n)
          hcast αU.1)).1 z₀))
    (θ : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) 1 0) :
    kahlerPointwiseInner (hσU.mpullback_of_isLocalDiffeomorph hφ)
      (Complex.I • SmoothForm.mpullback φ hφR
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n) hcast
          (wedgeOneOneLeft (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm).1))
      (SmoothForm.mpullback φ hφR
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n)
          hcast αU.1)) z₀ =
      (hermFormNormSq (wedgeOne ((SmoothForm.mpullback φ hφR θ.1).1 z₀)
        ((SmoothForm.mpullback φ hφR lamForm.1).1 z₀)) : ℂ) := by
  have hpseudo : IsPseudoholomorphic (ofComplexManifold (Fin (d' + 1) → ℂ) W)
      (ofComplexManifold (Fin (d' + 1) → ℂ) U) φ :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hφ.contMDiff.mdifferentiable (by simp))
  let hσW := hσU.mpullback_of_isLocalDiffeomorph hφ
  let castE := LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n)
    hcast
  let uCast := SmoothForm.mpullback φ hφR (castE αU.1)
  let u : (Fin (d' + 1) → ℂ) [⋀^Fin ((d' + q) + 2)]→L[ℝ] ℂ := uCast.1 z₀
  let η : (Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := (SmoothForm.mpullback φ hφR θ.1).1 z₀
  let ηBar : (Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap η
  have hu_type : u.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ))
      (d' + 1) (q + 1) :=
    isOfType_at_open uCast (((((ofComplexManifold (Fin (d' + 1) → ℂ) U).mem_typeForms
      (d' + 1) (q + 1) _).mp αU.2).cast hcast).mpullback hφR hpseudo) z₀
  have hη_ty : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin (d' + 1) → ℂ)) 1 0 :=
    isOfType_at_open (SmoothForm.mpullback φ hφR θ.1)
      ((((ofComplexManifold (Fin (d' + 1) → ℂ) U).mem_typeForms 1 0 _).mp θ.2).mpullback
        hφR hpseudo) z₀
  have hrank : ((SmoothForm.mpullback φ hφR
        (castE (wedgeOneOneLeft (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm).1)).1 z₀ :
      (Fin (d' + 1) → ℂ) [⋀^Fin ((d' + q) + 2)]→L[ℝ] ℂ) =
      wedgeOne η (wedgeOne ηBar (lefschetzLambda u)) := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    let vz : Fin ((d' + q) + 2) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀ := v
    change (SmoothForm.mpullback φ hφR
      (castE (wedgeOneOneLeft (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm).1)).1 z₀ vz = _
    rw [SmoothForm.mpullback_apply, SmoothForm.cast_apply]
    let mv : Fin ((d' + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) (φ z₀) :=
      (fun a ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (vz a)) ∘ Fin.cast hcast
    have h1 := wedgeOneOneLeft_apply (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm (φ z₀) mv
    rw [wedgeC_def, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply'] at h1
    have hη_pb : (SmoothForm.mpullback φ hφR (wedgeOneZeroZeroOne θ (conjOneZero θ)).1).1 z₀ =
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η ηBar := by
      ext w
      let w0 : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀ := w 0
      let w1 : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀ := w 1
      have hw : w = ![w0, w1] := funext fun a ↦ by fin_cases a <;> rfl
      rw [hw, SmoothForm.mpullback_apply]
      have hpw_11 := ContinuousAlternatingMap.pairedWedge_apply_one_one mulℂ.continuous₂
        η ηBar w0 w1
      rw [mulℂ_apply, mulℂ_apply] at hpw_11
      have hm1 : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀
          (![w0, w1] i)) =
          ![mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ w0,
            mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ w1] :=
        funext fun a ↦ by fin_cases a <;> rfl
      rw [hm1]
      let mw0 : Fin (d' + 1) → ℂ := mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ w0
      let mw1 : Fin (d' + 1) → ℂ := mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ w1
      have hev (u0 : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀) : η ![u0] = θ.1.1 (φ z₀)
          ![(mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ)
            𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ u0 : Fin (d' + 1) → ℂ)] := by
        change (SmoothForm.mpullback φ hφR θ.1).1 z₀ ![u0] = _
        rw [SmoothForm.mpullback_apply]; congr 1; ext j; fin_cases j; rfl
      have hc0 : (conjOneZero θ).1.1 (φ z₀) ![mw0] = conj (θ.1.1 (φ z₀) ![mw0]) :=
        conjOneZero_apply θ (φ z₀) ![mw0]
      have hc1 : (conjOneZero θ).1.1 (φ z₀) ![mw1] = conj (θ.1.1 (φ z₀) ![mw1]) :=
        conjOneZero_apply θ (φ z₀) ![mw1]
      have hsub : θ.1.1 (φ z₀) ![mw0] * (conjOneZero θ).1.1 (φ z₀) ![mw1] -
          θ.1.1 (φ z₀) ![mw1] * (conjOneZero θ).1.1 (φ z₀) ![mw0] =
          η ![w0] * ηBar ![w1] - η ![w1] * ηBar ![w0] := by
        rw [hc0, hc1, ← hev w0, ← hev w1]; rfl
      exact (wedgeOneZeroZeroOne_apply_pair θ (conjOneZero θ) (φ z₀) mw0 mw1).trans
        (hsub.trans hpw_11.symm)
    have harg : mv ∘ Fin.cast (show (1 + 1) + (d' + q) = (d' + 1) + (q + 1) by omega) =
        fun a ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀
          ((vz ∘ Fin.cast (show (1 + 1) + (d' + q) = (d' + q) + 2 by omega)) a) :=
      funext fun _ ↦ congrArg (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀)
        (congrArg vz (Fin.ext rfl))
    have hpb_w' := (congrArg
      (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        ((wedgeOneZeroZeroOne θ (conjOneZero θ)).1.1 (φ z₀)) (lamForm.1.1 (φ z₀))) harg).trans
      (mpullback_pairedWedge_apply hφR (wedgeOneZeroZeroOne θ (conjOneZero θ)).1 lamForm.1 z₀
        (vz ∘ Fin.cast (show (1 + 1) + (d' + q) = (d' + q) + 2 by omega)))
    have hlam' : (SmoothForm.mpullback φ hφR lamForm.1).1 z₀ = lefschetzLambda u := hlam
    exact h1.trans ((hpb_w'.trans (congrFun (congrArg DFunLike.coe
      (congrArg₂ (ContinuousAlternatingMap.pairedWedge
        mulℂ mulℂ.continuous₂) hη_pb hlam')) _)).trans
      (pairedWedge_one_one_left_eq η ηBar (lefschetzLambda u) v))
  rw [kahlerPointwiseInner_eq_hermFormInner hσW _ _ z₀ hflat]
  have hsm : ((Complex.I • SmoothForm.mpullback φ hφR
        (castE (wedgeOneOneLeft (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm).1)).1 z₀ :
      (Fin (d' + 1) → ℂ) [⋀^Fin ((d' + q) + 2)]→L[ℝ] ℂ) =
      Complex.I • wedgeOne η (wedgeOne ηBar (lefschetzLambda u)) :=
    DFunLike.ext _ _ fun v ↦ congrArg (Complex.I * ·) (congrArg (fun A ↦ A v) hrank)
  have hres : hermFormInner (Complex.I • wedgeOne η (wedgeOne ηBar (lefschetzLambda u))) u =
      (hermFormNormSq (wedgeOne η (lefschetzLambda u)) : ℂ) := by
    let c : Fin (d' + 1) → ℂ := fun a ↦ η ![Pi.single (M := fun _ : Fin (d' + 1) ↦ ℂ) a 1]
    have hη1 : η = ∑ a : Fin (d' + 1), c a • dzForm (d' + 1) a := oneZero_eq_sum_dzForm η hη_ty
    have hbar : ηBar = ∑ a : Fin (d' + 1), conj (c a) • dzBarForm (d' + 1) a :=
      conj_oneZero_eq_sum_dzBarForm η hη_ty
    rw [hbar, hη1]; exact enoki_pointwise_identity c u hu_type
  have hlam' : (SmoothForm.mpullback φ hφR lamForm.1).1 z₀ = lefschetzLambda u := hlam
  exact (congrArg (fun A ↦ hermFormInner A u) hsm).trans <|
    hres.trans (congrArg (fun B ↦ (hermFormNormSq (wedgeOne η B) : ℂ)) hlam'.symm)

/-- Pointwise decomposition of the pulled-back Enoki curvature wedge at `z₀` into a real scalar
multiple of rank-one terms. -/
private lemma enoki_curv_pb_at_zero {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M}
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (s : HolomorphicSection (L.npow m)) {N : ℕ}
    (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {q : ℕ} (hcast : (d' + 1) + (q + 1) = (d' + q) + 2) {i : L.ι} {x : M} (hi : x ∈ L.cover i)
    (lamForm : (ofComplexManifold (Fin (d' + 1) → ℂ)
      (⊤ ⊓ L.cover i : Opens M)).typeForms (F := ℂ) d' q)
    {W : Opens (Fin (d' + 1) → ℂ)} {φ : W → (⊤ ⊓ L.cover i : Opens M)}
    (hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ)
    (z₀ : W) (hφ0 : φ z₀ = ⟨x, trivial, hi⟩) :
    let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
    let castE := LinearEquiv.cast (R := ℝ)
      (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ n) hcast
    let cscale : ℝ := (((r * m : ℕ) : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩)⁻¹
    let mkTerm : (ofComplexManifold (Fin (d' + 1) → ℂ)
        (⊤ ⊓ L.cover i : Opens M)).typeForms (F := ℂ) 1 0 →
        SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) W ℂ ((d' + q) + 2) := fun θ ↦
      SmoothForm.mpullback φ hφR
        (castE (wedgeOneOneLeft (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm).1)
    (Complex.I • SmoothForm.mpullback φ hφR
      (castE (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i) (chernCurvature h))
        lamForm).1)).1 z₀ =
      ((cscale : ℂ) • (Complex.I • mkTerm (enokiSectionGrad m r hm hr s f hf i) +
        ∑ k : Fin N, Complex.I • mkTerm (enokiBasepointGrad m r hm hr s f hf i k))).1 z₀ := by
  intro h castE cscale mkTerm
  let U : Opens M := ⊤ ⊓ L.cover i; let y : U := ⟨x, trivial, hi⟩
  let θs := enokiSectionGrad m r hm hr s f hf i
  let θf := fun k : Fin N ↦ enokiBasepointGrad m r hm hr s f hf i k
  have hcurv_eq : restrictGlobalTypeForm (U := U) (chernCurvature h) = localCurvatureForm h ⊤ i :=
    Subtype.ext <| Subtype.ext <| funext fun z ↦ DFunLike.ext _ _ fun v ↦
      (restrictGlobalTypeForm_apply (chernCurvature h) z v).trans (chernCurvature_apply h ⊤ i z v)
  have hbase : (SmoothForm.mpullback φ hφR
      (castE (wedgeOneOneLeft (restrictGlobalTypeForm (U := U) (chernCurvature h)) lamForm).1)).1
        z₀ = ((cscale : ℂ) • (mkTerm θs + ∑ k : Fin N, mkTerm (θf k))).1 z₀ := by
    ext v
    have htsum (S : Finset (Fin N))
        (F : Fin N → (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) 1 1)
        (w : Fin (1 + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y) :
        (∑ k ∈ S, F k).1.1 y w = ∑ k ∈ S, (F k).1.1 y w := by
      classical
      induction S using Finset.induction with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((F a).1.1 y w + ·) ih
    have hsf_sum (S : Finset (Fin N))
        (F : Fin N → SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) W ℂ ((d' + q) + 2)) :
        (∑ k ∈ S, F k).1 z₀ v = ∑ k ∈ S, (F k).1 z₀ v := by
      classical
      induction S using Finset.induction with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((F a).1 z₀ v + ·) ih
    change (SmoothForm.mpullback φ hφR (castE (wedgeOneOneLeft
        (restrictGlobalTypeForm (U := U) (chernCurvature h)) lamForm).1)).1 z₀ v =
      (cscale : ℂ) * ((mkTerm θs).1 z₀ v + (∑ k : Fin N, mkTerm (θf k)).1 z₀ v)
    rw [hsf_sum Finset.univ, hcurv_eq]
    let mv : Fin ((d' + 1) + (q + 1)) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y :=
      (fun a ↦ (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (v a) :
        Fin (d' + 1) → ℂ)) ∘ Fin.cast hcast
    have hpb_ev (Ω : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) 1 1) :
        (SmoothForm.mpullback φ hφR (castE (wedgeOneOneLeft Ω lamForm).1)).1 z₀ v =
          (wedgeC Ω.1 lamForm.1).1 y
            (mv ∘ Fin.cast (show (1 + 1) + (d' + q) = (d' + 1) + (q + 1) by omega)) := by
      rw [SmoothForm.mpullback_apply, SmoothForm.cast_apply]
      have h1 : (wedgeOneOneLeft Ω lamForm).1.1 (φ z₀)
          ((fun a ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (v a)) ∘
            Fin.cast hcast) = (wedgeOneOneLeft Ω lamForm).1.1 y mv := by rw [hφ0]; rfl
      exact h1.trans (wedgeOneOneLeft_apply Ω lamForm y mv)
    have hcurv_eval (w : Fin (1 + 1) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) y) :
        (localCurvatureForm h ⊤ i).1.1 y w =
          (cscale : ℂ) * ((wedgeOneZeroZeroOne θs (conjOneZero θs)).1.1 y w +
            ∑ k : Fin N, (wedgeOneZeroZeroOne (θf k) (conjOneZero (θf k))).1.1 y w) := by
      let w0 : Fin (1 + 1) → Fin (d' + 1) → ℂ := w
      have h1 := (congrArg (fun Ω : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ)
        1 1 ↦ Ω.1.1 y w0) (enokiCurvature_eq_sum_wedge m r hm hr s f hf i)).trans
        (smulSmoothTypeForm_apply (p := 1) (q := 1) _ _ _ y w0)
      have hc : ((((r * m : ℕ) : ℂ) * (HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩ : ℂ))⁻¹) =
          (cscale : ℂ) := by
        simp only [cscale, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
      rw [h1, hc]; congr 1
      change (wedgeOneZeroZeroOne θs (conjOneZero θs)).1.1 y w +
        (∑ k : Fin N, wedgeOneZeroZeroOne (θf k) (conjOneZero (θf k))).1.1 y w = _
      rw [htsum Finset.univ]
    rw [hpb_ev, hpb_ev]
    simp_rw [mkTerm, hpb_ev, wedgeC_def, SmoothForm.wedgeWith_apply, mulℂ_apply, Complex.real_smul,
      hcurv_eval]
    simp only [mul_add, add_mul, smul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Units.smul_def, zsmul_eq_mul]; ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Units.smul_def, zsmul_eq_mul]; ring
  have hI : (Complex.I • SmoothForm.mpullback φ hφR
      (castE (wedgeOneOneLeft (restrictGlobalTypeForm (U := U) (chernCurvature h)) lamForm).1)).1
        z₀ = (Complex.I • ((cscale : ℂ) • (mkTerm θs + ∑ k : Fin N, mkTerm (θf k)))).1 z₀ :=
    DFunLike.ext _ _ fun v ↦ congrArg (Complex.I * ·) (congrArg (fun A ↦ A v) hbase)
  have hcomm : Complex.I • ((cscale : ℂ) • (mkTerm θs + ∑ k : Fin N, mkTerm (θf k))) =
      (cscale : ℂ) • (Complex.I • mkTerm θs + ∑ k : Fin N, Complex.I • mkTerm (θf k)) := by
    rw [smul_comm, smul_add, Finset.smul_sum]
  exact hI.trans (congrArg (fun ξ : SmoothForm _ W ℂ ((d' + q) + 2) ↦ ξ.1 z₀) hcomm)

/-- Sum of rank-one flat pointwise inner products for section and basepoint gradients. -/
private lemma enoki_flat_sum_rank1_inner {U : Opens M} {W : Opens (Fin (d' + 1) → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U} (hσU : σ.IsKahler (Fin (d' + 1) → ℂ))
    {φ : W → U} (hφ : IsLocalDiffeomorph 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ φ)
    (hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ) (z₀ : W)
    (hflat : ∀ u v : Fin (d' + 1) → ℂ,
      ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff σ).1 z₀ ![u, v] : ℂ) =
        stdKahlerForm (d' + 1) ![u, v])
    {q : ℕ} (hcast : (d' + 1) + (q + 1) = (d' + q) + 2)
    (αU : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) (d' + 1) (q + 1))
    (lamForm : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) d' q)
    (hlam : (SmoothForm.mpullback φ hφR lamForm.1).1 z₀ =
      lefschetzLambda ((SmoothForm.mpullback φ hφR
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n)
          hcast αU.1)).1 z₀))
    (cscale : ℝ) (θs : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) 1 0)
    {N : ℕ} (θf : Fin N → (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) 1 0) :
    kahlerPointwiseInner (hσU.mpullback_of_isLocalDiffeomorph hφ)
      ((cscale : ℂ) • (Complex.I • SmoothForm.mpullback φ hφR
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n) hcast
            (wedgeOneOneLeft (wedgeOneZeroZeroOne θs (conjOneZero θs)) lamForm).1) +
        ∑ k : Fin N, Complex.I • SmoothForm.mpullback φ hφR
          (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n) hcast
            (wedgeOneOneLeft (wedgeOneZeroZeroOne (θf k) (conjOneZero (θf k))) lamForm).1)))
      (SmoothForm.mpullback φ hφR
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n)
          hcast αU.1)) z₀ =
      (cscale : ℂ) *
        ((hermFormNormSq (wedgeOne ((SmoothForm.mpullback φ hφR θs.1).1 z₀)
            ((SmoothForm.mpullback φ hφR lamForm.1).1 z₀)) : ℂ) +
          ∑ k : Fin N, (hermFormNormSq (wedgeOne ((SmoothForm.mpullback φ hφR (θf k).1).1 z₀)
            ((SmoothForm.mpullback φ hφR lamForm.1).1 z₀)) : ℂ)) := by
  have hσW := hσU.mpullback_of_isLocalDiffeomorph hφ
  let castE := LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ n)
    hcast
  let uCast := SmoothForm.mpullback φ hφR (castE αU.1)
  let mkTerm : (ofComplexManifold (Fin (d' + 1) → ℂ) U).typeForms (F := ℂ) 1 0 →
      SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) W ℂ ((d' + q) + 2) := fun θ ↦
    SmoothForm.mpullback φ hφR
      (castE (wedgeOneOneLeft (wedgeOneZeroZeroOne θ (conjOneZero θ)) lamForm).1)
  rw [kahlerPointwiseInner_smul_left hσW (cscale : ℂ) _ uCast z₀, Complex.conj_ofReal,
    kahlerPointwiseInner_add_left hσW (Complex.I • mkTerm θs) _ uCast z₀,
    kahlerPointwiseInner_sum_left hσW Finset.univ (fun k : Fin N ↦ Complex.I • mkTerm (θf k))
      uCast z₀,
    enoki_rank1_inner_eq hσU hφ hφR z₀ hflat hcast αU lamForm hlam θs]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact enoki_rank1_inner_eq hσU hφ hφR z₀ hflat hcast αU lamForm hlam (θf k)

/-- Flat-chart computation of the local Kähler pointwise inner product of `i Θ_h ∧ Λα` with `α`
at `x ∈ L.cover i`. -/
private lemma enoki_kahlerPointwiseInner_at_flat
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) {i : L.ι} {x : M} (hi : x ∈ L.cover i)
    (Λα : BundleDolbeaultForm L ⊤ d' q)
    (hΛ : (Λα.localForm i).1 = lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
      (d' + q) (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (d' + 1) + (q + 1) = (d' + q) + 2 by omega) (α.localForm i).1))
    (γ : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hγ : (γ.localForm i).1 =
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i)
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)))
        (Λα.localForm i)).1)
    {W : Opens (Fin (d' + 1) → ℂ)} {h0 : (0 : Fin (d' + 1) → ℂ) ∈ W}
    {φ : W → (⊤ ⊓ L.cover i : Opens M)}
    (hφ : IsLocalDiffeomorph 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ φ)
    (hφ0 : φ ⟨0, h0⟩ = ⟨x, trivial, hi⟩)
    (hflat : ∀ u v : Fin (d' + 1) → ℂ,
      ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
        (restrictKahlerForm (⊤ ⊓ L.cover i : Opens M) σ)).1 ⟨0, h0⟩ ![u, v] : ℂ) =
        stdKahlerForm (d' + 1) ![u, v]) :
    kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i : Opens M) hσ)
      (Complex.I • (γ.localForm i).1) (α.localForm i).1 ⟨x, trivial, hi⟩ =
      (((((r * m : ℕ) : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩)⁻¹ : ℝ) : ℂ) *
        ((hermFormNormSq (wedgeOne
            ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
              (enokiSectionGrad m r hm hr s f hf i).1).1 ⟨0, h0⟩)
            ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
              (Λα.localForm i).1).1 ⟨0, h0⟩)) : ℂ) +
          ∑ k : Fin N, (hermFormNormSq (wedgeOne
            ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
              (enokiBasepointGrad m r hm hr s f hf i k).1).1 ⟨0, h0⟩)
            ((SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
              (Λα.localForm i).1).1 ⟨0, h0⟩)) : ℂ)) := by
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let y : (⊤ ⊓ L.cover i : Opens M) := ⟨x, trivial, hi⟩
  have hσU := isKahler_restrict (⊤ ⊓ L.cover i : Opens M) hσ
  have hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ :=
    (hφ.restrictScalars ℝ).contMDiff
  have hcast : (d' + 1) + (q + 1) = (d' + q) + 2 := by omega
  let z₀ : W := ⟨0, h0⟩; have hσW := hσU.mpullback_of_isLocalDiffeomorph hφ
  let castE := LinearEquiv.cast (R := ℝ)
    (M := fun n ↦ SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i : Opens M) ℂ n) hcast
  let uCast := SmoothForm.mpullback φ hφR (castE (α.localForm i).1)
  have hlam : (SmoothForm.mpullback φ hφR (Λα.localForm i).1).1 z₀ =
      lefschetzLambda ((SmoothForm.mpullback φ hφR (castE (α.localForm i).1)).1 z₀) := by
    rw [hΛ]
    exact (congrArg (fun θ : SmoothForm _ W ℂ (d' + q) ↦ θ.1 z₀)
      (lefschetzLambdaSmooth_mpullback hσU hφ (d' + q) (castE (α.localForm i).1))).trans
      (lefschetzLambdaSmooth_eq_flat hσW (d' + q) uCast z₀ hflat)
  let curLoc := Complex.I • (γ.localForm i).1
  have h1 := kahlerPointwiseInner_cast_enoki hσU hcast curLoc (α.localForm i).1 y
  have h2 := (kahlerPointwiseInner_mpullback hσU hφ (castE curLoc) (castE (α.localForm i).1)
    z₀).symm
  rw [hφ0] at h2
  have hsm : (SmoothForm.mpullback φ hφR (castE curLoc)).1 z₀ =
      (Complex.I • SmoothForm.mpullback φ hφR
        (castE (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i) (chernCurvature h))
          (Λα.localForm i)).1)).1 z₀ := by
    rw [show curLoc = Complex.I •
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i) (chernCurvature h))
        (Λα.localForm i)).1 from congrArg (Complex.I • ·) hγ]
    refine DFunLike.ext _ _ fun v ↦ ?_
    let ω₀ := (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i) (chernCurvature h))
      (Λα.localForm i)).1
    exact (SmoothForm.mpullback_apply φ hφR (castE (Complex.I • ω₀)) z₀ v).trans <|
      (SmoothForm.cast_apply hcast (Complex.I • ω₀) (φ z₀) _).trans <|
      congrArg (Complex.I * ·) ((SmoothForm.mpullback_apply φ hφR (castE ω₀) z₀ v).trans
        (SmoothForm.cast_apply hcast ω₀ (φ z₀) _)).symm
  have h3 := kahlerPointwiseInner_congr_left hσW
    (hsm.trans (enoki_curv_pb_at_zero m r hm hr s f hf hcast hi (Λα.localForm i) hφR z₀ hφ0))
    (ψ := uCast)
  have h4 := enoki_flat_sum_rank1_inner hσU hφ hφR z₀ hflat hcast (α.localForm i) (Λα.localForm i)
    hlam ((((r * m : ℕ) : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩)⁻¹)
    (enokiSectionGrad m r hm hr s f hf i) (fun k ↦ enokiBasepointGrad m r hm hr s f hf i k)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Exact curved pointwise Enoki curvature formula at `x ∈ L.cover i`, generalized over `Λα` and
`γ` matching `Λα` and `Θ_h ∧ Λα` locally so kernel checking stays well under heartbeat limits. -/
private lemma enoki_bundlePointwiseInner_flat_formula
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) {i : L.ι} {x : M} (hi : x ∈ L.cover i)
    (Λα : BundleDolbeaultForm L ⊤ d' q)
    (hΛ : (Λα.localForm i).1 = lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
      (d' + q) (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (d' + 1) + (q + 1) = (d' + q) + 2 by omega) (α.localForm i).1))
    (γ : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hγ : (γ.localForm i).1 =
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i)
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)))
        (Λα.localForm i)).1) :
    ∃ (W : Opens (Fin (d' + 1) → ℂ)) (h0 : (0 : Fin (d' + 1) → ℂ) ∈ W)
      (φ : W → (⊤ ⊓ L.cover i : Opens M))
      (hφ : IsLocalDiffeomorph 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ φ)
      (cpos : ℝ) (η₀ : (Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
      (ηf : Fin N → (Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
      (lamU : (Fin (d' + 1) → ℂ) [⋀^Fin (d' + q)]→L[ℝ] ℂ),
      φ ⟨0, h0⟩ = ⟨x, trivial, hi⟩ ∧
      Function.Surjective (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ ⟨0, h0⟩) ∧
      0 < cpos ∧
      η₀ = (SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
        (enokiSectionGrad m r hm hr s f hf i).1).1 ⟨0, h0⟩ ∧
      lamU = (SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
        (Λα.localForm i).1).1 ⟨0, h0⟩ ∧
      bundlePointwiseInner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
        (Complex.I • γ) α x =
        ((cpos * (hermFormNormSq (wedgeOne η₀ lamU) +
          ∑ k : Fin N, hermFormNormSq (wedgeOne (ηf k) lamU)) : ℝ) : ℂ) := by
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  obtain ⟨W, h0, φ, hφ, hφ0, hflat, hsurj⟩ :=
    exists_flat_localBiholomorph (isKahler_restrict (⊤ ⊓ L.cover i : Opens M) hσ) ⟨x, trivial, hi⟩
  let cscale : ℝ := (((r * m : ℕ) : ℝ) * HermitianLineMetric.enokiPhi s f i ⟨x, hi⟩)⁻¹
  have hcpos_pos : 0 < h.weight i ⟨x, hi⟩ * cscale := mul_pos (h.weight_pos i ⟨x, hi⟩) <|
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hr hm))
      (HermitianLineMetric.enokiPhi_pos s f hf i ⟨x, hi⟩))
  have hflat_eq := enoki_kahlerPointwiseInner_at_flat m r hm hr s f hf hσ q α hi Λα hΛ γ hγ
    hφ hφ0 hflat
  refine ⟨W, h0, φ, hφ, h.weight i ⟨x, hi⟩ * cscale,
    (SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
      (enokiSectionGrad m r hm hr s f hf i).1).1 ⟨0, h0⟩,
    fun k ↦ (SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff
      (enokiBasepointGrad m r hm hr s f hf i k).1).1 ⟨0, h0⟩,
    (SmoothForm.mpullback φ (hφ.restrictScalars ℝ).contMDiff (Λα.localForm i).1).1 ⟨0, h0⟩,
    hφ0, hsurj, hcpos_pos, rfl, rfl, ?_⟩
  rw [bundlePointwiseInner_eq_of_mem h hσ (Complex.I • γ) α hi]
  have hsm_loc : ((Complex.I • γ).localForm i).1 = Complex.I • (γ.localForm i).1 := rfl
  rw [hsm_loc, hflat_eq]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum]; ring

private lemma enoki_bundlePointwiseInner_re_nonneg_aux
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) (Λα : BundleDolbeaultForm L ⊤ d' q)
    (hΛ : ∀ i : L.ι, (Λα.localForm i).1 = lefschetzLambdaSmooth
      (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (d' + q) (LinearEquiv.cast (R := ℝ)
        (M := fun n ↦ SmoothForm _ _ ℂ n) (show (d' + 1) + (q + 1) = (d' + q) + 2 by omega)
        (α.localForm i).1))
    (γ : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hγ : ∀ i : L.ι, (γ.localForm i).1 =
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i)
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)))
        (Λα.localForm i)).1) (x : M) :
    0 ≤ (bundlePointwiseInner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • γ) α x).re := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  obtain ⟨_, _, _, _, cpos, _, _, _, _, _, hcpos, _, _, heq⟩ :=
    enoki_bundlePointwiseInner_flat_formula m r hm hr s f hf hσ q α hi Λα (hΛ i) γ (hγ i)
  rw [heq, Complex.ofReal_re]
  exact mul_nonneg hcpos.le (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Pointwise Enoki curvature nonnegativity**: for `h = enokiMetric L m r hm hr s f hf` on a
Kähler manifold of positive dimension `d' + 1` and any smooth `(d' + 1, q + 1)`-form `α`,
`0 ≤ Re ⟨i Θ_h ∧ Λα, α⟩_{L, x}` at every `x : M`. -/
theorem enoki_bundlePointwiseInner_re_nonneg
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) (x : M) :
    0 ≤ (bundlePointwiseInner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • BundleDolbeaultForm.wedgeCurvature
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)) ⊤ d' q
        (lefschetzLambdaBundle hσ d' q α)) α x).re :=
  enoki_bundlePointwiseInner_re_nonneg_aux m r hm hr s f hf hσ q α
    (lefschetzLambdaBundle hσ d' q α) (lefschetzLambdaBundle_localForm_coe hσ d' q α) _
    (fun i ↦ congrArg Subtype.val (BundleDolbeaultForm.wedgeCurvature_localForm
      (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)) ⊤ d' q
      (lefschetzLambdaBundle hσ d' q α) i)) x

private lemma enoki_bundleL2Inner_re_nonneg_aux
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) (Λα : BundleDolbeaultForm L ⊤ d' q)
    (hΛ : ∀ i : L.ι, (Λα.localForm i).1 = lefschetzLambdaSmooth
      (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (d' + q) (LinearEquiv.cast (R := ℝ)
        (M := fun n ↦ SmoothForm _ _ ℂ n) (show (d' + 1) + (q + 1) = (d' + q) + 2 by omega)
        (α.localForm i).1))
    (γ : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hγ : ∀ i : L.ι, (γ.localForm i).1 =
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i)
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)))
        (Λα.localForm i)).1) :
    0 ≤ (bundleL2Inner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • γ) α).re := by
  have : NeZero (2 * (d' + 1)) := ⟨by omega⟩; rw [bundleL2Inner_re]
  refine integralTopForm_nonneg (kahlerOrientation (d := d' + 1) (M := M)) fun x c hc ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (enoki_bundlePointwiseInner_re_nonneg_aux m r hm hr s f hf hσ q α Λα hΛ γ hγ x)
    (kahlerVolumeForm_apply_pos_enoki hσ x c hc).le

/-- **Global `L²` Enoki curvature nonnegativity**: on a compact Hausdorff Kähler manifold of
dimension `d' + 1`, `0 ≤ Re ⟪i Θ_h ∧ Λα, α⟫_{L²}` for every smooth `(d' + 1, q + 1)`-form `α`. -/
theorem enoki_bundleL2Inner_re_nonneg
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) :
    0 ≤ (bundleL2Inner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • BundleDolbeaultForm.wedgeCurvature
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)) ⊤ d' q
        (lefschetzLambdaBundle hσ d' q α)) α).re :=
  enoki_bundleL2Inner_re_nonneg_aux m r hm hr s f hf hσ q α
    (lefschetzLambdaBundle hσ d' q α) (lefschetzLambdaBundle_localForm_coe hσ d' q α) _
    (fun i ↦ congrArg Subtype.val (BundleDolbeaultForm.wedgeCurvature_localForm
      (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)) ⊤ d' q
      (lefschetzLambdaBundle hσ d' q α) i))

private lemma pairedWedge_eq_zero_of_pullback_wedgeOne_eq_zero {U : Opens M}
    {W : Opens (Fin (d' + 1) → ℂ)} {φ : W → U}
    (hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ)
    {z₀ : W} {z : U} (hφ0 : φ z₀ = z)
    (hsurj : Function.Surjective
      (fun u : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀ ↦
        (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ u : Fin (d' + 1) → ℂ)))
    {q : ℕ} (dsLoc : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ 1)
    (lamLoc : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) U ℂ (d' + q))
    (h0 : wedgeOne ((SmoothForm.mpullback φ hφR dsLoc).1 z₀)
      ((SmoothForm.mpullback φ hφR lamLoc).1 z₀) = 0)
    (w : Fin ((d' + 1) + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (dsLoc.1 z) (lamLoc.1 z)
      (w ∘ Fin.cast (show 1 + (d' + q) = (d' + 1) + q by omega)) = 0 := by
  subst hφ0
  have hpre (a : Fin ((d' + 1) + q)) : ∃ u : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀,
      (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ u :
        Fin (d' + 1) → ℂ) = w a := hsurj (w a : Fin (d' + 1) → ℂ)
  let uvec : Fin ((d' + 1) + q) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀ :=
    fun a ↦ (hpre a).choose
  have hcomp_v : (fun a : Fin (1 + (d' + q)) ↦
      mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀
        ((uvec ∘ Fin.cast (show 1 + (d' + q) = (d' + 1) + q by omega)) a)) =
      w ∘ Fin.cast (show 1 + (d' + q) = (d' + 1) + q by omega) :=
    funext fun a ↦ (hpre _).choose_spec
  have hpb := mpullback_pairedWedge_apply hφR dsLoc lamLoc z₀
    (uvec ∘ Fin.cast (show 1 + (d' + q) = (d' + 1) + q by omega))
  rw [hcomp_v] at hpb
  have harg : ((fun a ↦ (uvec a : Fin (d' + 1) → ℂ)) ∘
      Fin.cast (show (d' + q) + 1 = (d' + 1) + q by omega)) ∘
      Fin.cast (Nat.add_comm 1 (d' + q)) =
      (fun a ↦ (uvec a : Fin (d' + 1) → ℂ)) ∘
      Fin.cast (show 1 + (d' + q) = (d' + 1) + q by omega) :=
    funext fun _ ↦ congrArg (fun a ↦ (uvec a : Fin (d' + 1) → ℂ)) (Fin.ext rfl)
  exact hpb.trans <| (congrArg (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
    ((SmoothForm.mpullback φ hφR dsLoc).1 z₀) ((SmoothForm.mpullback φ hφR lamLoc).1 z₀))
    harg.symm).trans <| (pairedWedge_one_apply_eq_wedgeOne_enoki _ _ _).trans <|
    congrArg (fun A : (Fin (d' + 1) → ℂ) [⋀^Fin ((d' + q) + 1)]→L[ℝ] ℂ ↦ A _) h0

private lemma enoki_wedgeOneZeroNpow_zero_at_nonzero
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) (Λα : BundleDolbeaultForm L ⊤ d' q)
    (i : (L.npow (m + 1)).ι)
    (hΛ : (Λα.localForm i).1 = lefschetzLambdaSmooth (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
      (d' + q) (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm _ _ ℂ n)
        (show (d' + 1) + (q + 1) = (d' + q) + 2 by omega) (α.localForm i).1))
    (γ : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hγ : (γ.localForm i).1 =
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i)
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)))
        (Λα.localForm i)).1)
    (z : (⊤ ⊓ L.cover i : Opens M)) (hsz : s.sec i ⟨z.1, z.2.2⟩ ≠ 0)
    (hpt0 : (bundlePointwiseInner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • γ) α z.1).re = 0) :
    ((BundleDolbeaultForm.wedgeOneZeroNpow
      (BundleDolbeaultForm.delBundle
        ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0 (s.toBundleForm ⊤))
      Λα).localForm i).1.1 z = 0 := by
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let i0 : L.ι := i; let im : (L.npow m).ι := i
  refine DFunLike.ext _ _ fun w ↦ ?_
  obtain ⟨W, h0, φ, hφ, cpos, η₀, ηf, lamU, hφ0, hsurj, hcpos, hη₀, hlamU, heq⟩ :=
    enoki_bundlePointwiseInner_flat_formula m r hm hr s f hf hσ q α z.2.2 Λα hΛ γ hγ
  rw [heq, Complex.ofReal_re] at hpt0
  have hsum0 : hermFormNormSq (wedgeOne η₀ lamU) +
      ∑ k : Fin N, hermFormNormSq (wedgeOne (ηf k) lamU) = 0 :=
    (mul_eq_zero.mp hpt0).resolve_left hcpos.ne'
  have hsum_nn : 0 ≤ ∑ k : Fin N, hermFormNormSq (wedgeOne (ηf k) lamU) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw0 : wedgeOne η₀ lamU = 0 :=
    (hermFormNormSq_eq_zero_iff _).mp (le_antisymm (by linarith) (sq_nonneg _))
  have hφR : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ φ :=
    (hφ.restrictScalars ℝ).contMDiff
  let z₀ : W := ⟨0, h0⟩
  let dsLoc : SmoothForm 𝓘(ℝ, Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i0 : Opens M) ℂ 1 :=
    ((BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)).localForm im).1
  let ds : (Fin (d' + 1) → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := (SmoothForm.mpullback φ hφR dsLoc).1 z₀
  let csec : ℂ := (r : ℂ) * s.sec im ⟨z.1, z.2.2⟩ ^ (r - 1)
  have hcsec_ne : csec ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ hsz)
  have hη_eq : η₀ = csec • ds := DFunLike.ext _ _ fun u1 ↦ by
    rw [hη₀]; let u1z : Fin 1 → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) z₀ := u1
    have hL : (SmoothForm.mpullback φ hφR (enokiSectionGrad m r hm hr s f hf i0).1).1 z₀ u1z =
        (enokiSectionGrad m r hm hr s f hf i0).1.1 z (fun a ↦ (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ)
          𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (u1z a) : Fin (d' + 1) → ℂ)) := by
      rw [SmoothForm.mpullback_apply, hφ0]
    have hR : (SmoothForm.mpullback φ hφR dsLoc).1 z₀ u1z = dsLoc.1 z (fun a ↦
        (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) φ z₀ (u1z a) :
          Fin (d' + 1) → ℂ)) := by rw [SmoothForm.mpullback_apply, hφ0]
    exact hL.trans ((enokiSectionGrad_apply m r hm hr s f hf i0 z _).trans
      (congrArg (csec * ·) hR.symm))
  rw [hη_eq, wedgeOne_smul_left] at hw0
  have hds_lam0 : wedgeOne ds lamU = 0 := (smul_eq_zero.mp hw0).resolve_left hcsec_ne
  have hω_eval : ((BundleDolbeaultForm.wedgeOneZeroNpow
      (BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)) Λα).localForm i).1.1 z w =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (dsLoc.1 z)
        ((Λα.localForm i0).1.1 z) (w ∘ Fin.cast (show 1 + (d' + q) = (d' + 1) + q by omega)) := by
    let θ1 : (ofComplexManifold (Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i0 : Opens M)).typeForms (F := ℂ)
        1 0 := restrictTypeForm (le_refl (⊤ ⊓ L.cover i0 : Opens M))
      ((BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)).localForm im)
    let θ2 : (ofComplexManifold (Fin (d' + 1) → ℂ) (⊤ ⊓ L.cover i0 : Opens M)).typeForms (F := ℂ)
        d' q := restrictTypeForm (le_refl (⊤ ⊓ L.cover i0 : Opens M)) (Λα.localForm i0)
    have hpt : ((BundleDolbeaultForm.wedgeOneZeroNpow
        (BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)) Λα).localForm i).1.1 z
        w = (wedgeOneZeroLeft θ1 θ2).1.1 z w :=
      congrArg (fun η : (ofComplexManifold (Fin (d' + 1) → ℂ)
        (⊤ ⊓ L.cover i0 : Opens M)).typeForms (F := ℂ) (d' + 1) q ↦ η.1.1 z w)
        (BundleDolbeaultForm.wedgeOneZeroNpow_localForm
          (BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)) Λα i)
    have hrr1 : θ1.1.1 z = dsLoc.1 z := DFunLike.ext _ _ fun u ↦ restrictTypeForm_apply _ _ z u
    have hrr2 : θ2.1.1 z = (Λα.localForm i0).1.1 z :=
      DFunLike.ext _ _ fun u ↦ restrictTypeForm_apply _ _ z u
    have hwl := wedgeOneZeroLeft_apply θ1 θ2 z w
    rw [wedgeC_def, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', hrr1, hrr2] at hwl
    exact hpt.trans hwl
  rw [hω_eval]
  exact pairedWedge_eq_zero_of_pullback_wedgeOne_eq_zero hφR
    (Subtype.ext (congrArg Subtype.val hφ0)) hsurj dsLoc (Λα.localForm i0).1
    (by rw [← hlamU]; exact hds_lam0) w

private lemma enoki_wedgeOneZeroNpow_delBundle_eq_zero_aux [CompactSpace M]
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1)) (Λα : BundleDolbeaultForm L ⊤ d' q)
    (hΛ : ∀ i : L.ι, (Λα.localForm i).1 = lefschetzLambdaSmooth
      (isKahler_restrict (⊤ ⊓ L.cover i) hσ) (d' + q) (LinearEquiv.cast (R := ℝ)
        (M := fun n ↦ SmoothForm _ _ ℂ n) (show (d' + 1) + (q + 1) = (d' + q) + 2 by omega)
        (α.localForm i).1))
    (γ : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hγ : ∀ i : L.ι, (γ.localForm i).1 =
      (wedgeOneOneLeft (restrictGlobalTypeForm (U := ⊤ ⊓ L.cover i)
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)))
        (Λα.localForm i)).1)
    (hle : (bundleL2Inner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • γ) α).re ≤ 0) :
    BundleDolbeaultForm.wedgeOneZeroNpow
      (BundleDolbeaultForm.delBundle
        ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0 (s.toBundleForm ⊤))
      Λα = 0 := by
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let θ := Complex.I • γ
  have hpt_zero (x : M) : (bundlePointwiseInner h hσ θ α x).re = 0 := by
    have hnn := enoki_bundlePointwiseInner_re_nonneg_aux m r hm hr s f hf hσ q α Λα hΛ γ hγ x
    by_contra hne
    have hpt_pos : 0 < (bundlePointwiseInner h hσ θ α x).re := lt_of_le_of_ne hnn (Ne.symm hne)
    have : NeZero (2 * (d' + 1)) := ⟨by omega⟩
    let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
    let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
    let o := (kahlerWithMetricOrientation hσ).orientationAt xg
    let c₀ : Module.Basis (Fin (2 * (d' + 1))) ℝ (TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x) :=
      (o.finOrthonormalBasis (NeZero.pos (2 * (d' + 1))) Fact.out).toBasis
    have hc₀ : c₀.orientation = (kahlerOrientation (d := d' + 1) (M := M)).orientationAt x :=
      (_root_.Orientation.finOrthonormalBasis_orientation (NeZero.pos (2 * (d' + 1)))
        Fact.out o).trans (orientationAt_kahlerWithMetricOrientation hσ xg)
    have hpos := integralTopForm_pos (kahlerOrientation (d := d' + 1) (M := M))
      (((kahlerVolumeForm hσ).isSmoothForm.fun_smul
        (contMDiff_re_bundlePointwiseInner h hσ θ α)).of_le bot_le)
      (isClosed_tsupport _).isCompact
      (fun y c hc ↦ by
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        exact mul_nonneg (enoki_bundlePointwiseInner_re_nonneg_aux m r hm hr s f hf hσ q α Λα hΛ
          γ hγ y) (kahlerVolumeForm_apply_pos_enoki hσ y c hc).le)
      ⟨x, c₀, hc₀, by
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        exact mul_pos hpt_pos (kahlerVolumeForm_apply_pos_enoki hσ x c₀ hc₀)⟩
    rw [bundleL2Inner_re] at hle; exact not_lt_of_ge hle hpos
  let ηw := BundleDolbeaultForm.wedgeOneZeroNpow
    (BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤)) Λα
  refine BundleDolbeaultForm.ext fun i y v ↦ ?_
  have hvan : {z : (⊤ ⊓ L.cover i : Opens M) | s.sec i ⟨z.1, z.2.2⟩ ≠ 0} ⊆
      {z : (⊤ ⊓ L.cover i : Opens M) | (ηw.localForm i).1.1 z = 0} := fun z hsz ↦
    enoki_wedgeOneZeroNpow_zero_at_nonzero m r hm hr s f hf hσ q α Λα i (hΛ i) γ (hγ i) z hsz
      (hpt_zero z.1)
  have hy0 : (ηw.localForm i).1.1 y = 0 :=
    (((ηw.localForm i).1.isSmoothForm.isClosed_zeroSet.closure_subset_iff.mpr hvan).trans_eq'
      (dense_sec_ne_zero_in_cover s hs_dense i).closure_eq) (Set.mem_univ y)
  rw [hy0]; rfl

/-- **Enoki curvature equality characterization**: if `s ∈ H⁰(M, L^{⊗ m})` has dense nonvanishing
locus and `Re ⟪i Θ_h ∧ Λα, α⟫_{L²} ≤ 0`, then `(D'_{L^{⊗ m}} s) ∧ Λα = 0` everywhere on `M`. -/
theorem enoki_wedgeOneZeroNpow_delBundle_eq_zero_of_bundleL2Inner_re_le_zero
    [CompactSpace M]
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m)) {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    {σ : SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (q : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q + 1))
    (hle : (bundleL2Inner (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (Complex.I • BundleDolbeaultForm.wedgeCurvature
        (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)) ⊤ d' q
        (lefschetzLambdaBundle hσ d' q α)) α).re ≤ 0) :
    BundleDolbeaultForm.wedgeOneZeroNpow
      (BundleDolbeaultForm.delBundle
        ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0 (s.toBundleForm ⊤))
      (lefschetzLambdaBundle hσ d' q α) = 0 :=
  enoki_wedgeOneZeroNpow_delBundle_eq_zero_aux m r hm hr s f hf hs_dense hσ q α
    (lefschetzLambdaBundle hσ d' q α) (lefschetzLambdaBundle_localForm_coe hσ d' q α) _
    (fun i ↦ congrArg Subtype.val (BundleDolbeaultForm.wedgeCurvature_localForm
      (chernCurvature (HermitianLineMetric.enokiMetric L m r hm hr s f hf)) ⊤ d' q
      (lefschetzLambdaBundle hσ d' q α) i)) hle

end EnokiCurvature

/-! ### 3. `ℂℙᵏ` analytic structure sheaf cohomology reduction -/

section ProjectiveStructureSheaf

private def unitToTrivialForm (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (W : (Opens (TopCat.of M))ᵒᵖ)
    (f : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W) :
    HolomorphicBundleForm (HolomorphicLineBundle.trivial E M) W.unop 0 :=
  holomorphicBundleFormZeroOfLocal (HolomorphicLineBundle.trivial E M) W.unop
    (fun _ ↦ (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map
      (homOfLE inf_le_left).op f) (fun _ _ _ _ _ _ ↦ (one_mul _).symm)

private lemma unitToTrivialForm_apply (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (W : (Opens (TopCat.of M))ᵒᵖ)
    (f : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
    (i : (HolomorphicLineBundle.trivial E M).ι)
    (x : (W.unop ⊓ (HolomorphicLineBundle.trivial E M).cover i : Opens M)) (v : Fin (0 + 0) → E) :
    ((unitToTrivialForm E M W f).1.localForm i).1.1 x v = f.1 ⟨x.1, x.2.1⟩ :=
  holomorphicBundleFormZeroOfLocal_apply (HolomorphicLineBundle.trivial E M) W.unop _ _ i x v

private def trivialFormToUnit (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (W : (Opens (TopCat.of M))ᵒᵖ)
    (α : HolomorphicBundleForm (HolomorphicLineBundle.trivial E M) W.unop 0) :
    (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W :=
  (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map
    (homOfLE (le_inf le_rfl (le_top : W.unop ≤ (HolomorphicLineBundle.trivial E M).cover
      PUnit.unit))).op
    (holomorphicBundleFormZeroCoord (HolomorphicLineBundle.trivial E M) W.unop α PUnit.unit)

private lemma trivialFormToUnit_apply (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (W : (Opens (TopCat.of M))ᵒᵖ)
    (α : HolomorphicBundleForm (HolomorphicLineBundle.trivial E M) W.unop 0) (x : W.unop) :
    (trivialFormToUnit E M W α).1 x = (α.1.localForm PUnit.unit).1.1 ⟨x.1, x.2, trivial⟩ 0 :=
  holomorphicBundleFormZeroCoord_apply (HolomorphicLineBundle.trivial E M) W.unop α PUnit.unit
    ⟨x.1, x.2, trivial⟩

private def unitToTrivialHom (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    SheafOfModules.unit (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf ⟶
      holomorphicBundleFormSheafZeroModule (HolomorphicLineBundle.trivial E M) where
  val :=
    { app W := ModuleCat.ofHom
        { toFun := unitToTrivialForm E M W
          map_add' f g := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
            (unitToTrivialForm_apply E M W (f + g) i x v).trans <| congrArg₂ (· + ·)
              (unitToTrivialForm_apply E M W f i x v).symm
              (unitToTrivialForm_apply E M W g i x v).symm
          map_smul' r f := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
            (unitToTrivialForm_apply E M W (r • f) i x v).trans <|
              (congrArg (r.1 ⟨x.1, x.2.1⟩ * ·)
                (unitToTrivialForm_apply E M W f i x v).symm).trans
                (smulHolomorphicBundleForm_apply _ W r (unitToTrivialForm E M W f) i x v).symm }
      naturality {U V} h := ModuleCat.hom_ext <| LinearMap.ext fun f ↦
        Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
          (unitToTrivialForm_apply E M V
            ((holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map h f)
            i x v).trans <|
            (unitToTrivialForm_apply E M U f i ⟨x.1, h.unop.le x.2.1, x.2.2⟩ v).symm.trans
              (BundleDolbeaultForm.restrict_apply h.unop.le
                (unitToTrivialForm E M U f).1 i x v).symm }

private def trivialToUnitHom (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    holomorphicBundleFormSheafZeroModule (HolomorphicLineBundle.trivial E M) ⟶
      SheafOfModules.unit (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf where
  val :=
    { app W := ModuleCat.ofHom
        { toFun := trivialFormToUnit E M W
          map_add' α β := Subtype.ext <| funext fun x ↦
            (trivialFormToUnit_apply E M W (α + β) x).trans <| congrArg₂ (· + ·)
              (trivialFormToUnit_apply E M W α x).symm (trivialFormToUnit_apply E M W β x).symm
          map_smul' r α := Subtype.ext <| funext fun x ↦
            (trivialFormToUnit_apply E M W (r • α) x).trans <|
              (smulHolomorphicBundleForm_apply _ W r α PUnit.unit ⟨x.1, x.2, trivial⟩ 0).trans <|
                congrArg (r.1 x * ·) (trivialFormToUnit_apply E M W α x).symm }
      naturality {U V} h := ModuleCat.hom_ext <| LinearMap.ext fun α ↦
        Subtype.ext <| funext fun x ↦
          (trivialFormToUnit_apply E M V (holomorphicBundleFormRestrict _ h.unop.le 0 α) x).trans <|
            (BundleDolbeaultForm.restrict_apply h.unop.le α.1 PUnit.unit
              ⟨x.1, x.2, trivial⟩ 0).trans
              (trivialFormToUnit_apply E M U α ⟨x.1, h.unop.le x.2⟩).symm }

/-- Canonical isomorphism of `𝒪_M`-module sheaves `𝒪_M ≅ Ω⁰(𝒪_M)` identifying the structure sheaf
of `holomorphicLocallyRingedSpace E M` with `holomorphicBundleFormSheafZeroModule` of the trivial
holomorphic line bundle. -/
def holomorphicStructureSheafIsoTrivial (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    SheafOfModules.unit (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf ≅
      holomorphicBundleFormSheafZeroModule (HolomorphicLineBundle.trivial E M) where
  hom := unitToTrivialHom E M
  inv := trivialToUnitHom E M
  hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext <| LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦ by
      change (trivialFormToUnit E M W (unitToTrivialForm E M W f)).1 x = f.1 x
      exact (trivialFormToUnit_apply E M W (unitToTrivialForm E M W f) x).trans
        (unitToTrivialForm_apply E M W f PUnit.unit ⟨x.1, x.2, trivial⟩ 0)
  inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext <| LinearMap.ext fun α ↦ Subtype.ext <|
      BundleDolbeaultForm.ext fun i x v ↦ by
        have hi : i = PUnit.unit := PUnit.ext _ _; subst hi
        obtain rfl : v = 0 := funext fun k ↦ Fin.elim0 k
        change ((unitToTrivialForm E M W (trivialFormToUnit E M W α)).1.localForm PUnit.unit).1.1
          x 0 = (α.1.localForm PUnit.unit).1.1 x 0
        exact (unitToTrivialForm_apply E M W (trivialFormToUnit E M W α) PUnit.unit x 0).trans
          (trivialFormToUnit_apply E M W α ⟨x.1, x.2.1⟩)

/-- Identification of the sheaf cohomology `Hʳ(M, 𝒪_M)` of the holomorphic structure sheaf with
trivial-bundle Dolbeault cohomology `H^{0, r}(M, 𝒪_M)` on a compact Hausdorff complex manifold. -/
def sheafHUnitIsoDolbeaultTrivial (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive] (r : ℕ) :
    AddCommGrpCat.of (CategoryTheory.Sheaf.H.{0}
        ((SheafOfModules.toSheaf.{0}
          (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf).obj
          (SheafOfModules.unit
            (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf)) r) ≅
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).obj
        ((dolbeaultBundleComplex (HolomorphicLineBundle.trivial E M) 0).homology r) :=
  (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of M)) r).mapIso
      ((SheafOfModules.toSheaf _).mapIso (holomorphicStructureSheafIsoTrivial E M) ≪≫
        holomorphicBundleFormSheafZeroModuleToSheafIso (HolomorphicLineBundle.trivial E M)) ≪≫
    ((TauCeti.Topology.moduleCohomologyForgetComparison (TopCat.of M) ℂ r).app
      (holomorphicBundleFormSheaf (HolomorphicLineBundle.trivial E M) 0)).symm ≪≫
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).mapIso
      (dolbeaultCohomologyIsoRightDerivedΓ (HolomorphicLineBundle.trivial E M) 0 r)

/-- Map a `∂̄_L`-closed smooth `(p, q)`-form `α` to its Dolbeault cohomology class
`[α] ∈ dolbeaultBundleCohomology L p q`. -/
def dolbeaultClassOfClosed {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (L : HolomorphicLineBundle E M) (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q)
    (hα : BundleDolbeaultForm.delBarBundle L ⊤ p q α = 0) :
    dolbeaultBundleCohomology L p q :=
  ((dolbeaultBundleComplex L p).homologyπ q)
    ((dolbeaultBundleComplex L p).cyclesMk (i := q) ((dolbeaultBundleComplexXIso L p q).inv α)
      (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) (by
        change ((dolbeaultBundleComplex L p).d q (q + 1))
          ((dolbeaultBundleComplexXIso L p q).inv α) = 0
        rw [dolbeaultBundleComplex_d_succ]; exact hα))

/-- Definitional unfolding of `dolbeaultClassOfClosed`. -/
theorem dolbeaultClassOfClosed_def {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (L : HolomorphicLineBundle E M) (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q)
    (hα : BundleDolbeaultForm.delBarBundle L ⊤ p q α = 0) :
    dolbeaultClassOfClosed L p q α hα =
      ((dolbeaultBundleComplex L p).homologyπ q)
        ((dolbeaultBundleComplex L p).cyclesMk (i := q) ((dolbeaultBundleComplexXIso L p q).inv α)
          (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) (by
            change ((dolbeaultBundleComplex L p).d q (q + 1))
              ((dolbeaultBundleComplexXIso L p q).inv α) = 0
            rw [dolbeaultBundleComplex_d_succ]; exact hα)) := by rfl

/-- The cohomology class of the zero form is zero. -/
@[simp] theorem dolbeaultClassOfClosed_zero {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (L : HolomorphicLineBundle E M) (p q : ℕ) :
    dolbeaultClassOfClosed L p q 0 (BundleDolbeaultForm.delBarBundle L ⊤ p q).map_zero = 0 := by
  unfold dolbeaultClassOfClosed
  have hcyc0 : (dolbeaultBundleComplex L p).cyclesMk (i := q)
      ((dolbeaultBundleComplexXIso L p q).inv 0) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl)
      (by change ((dolbeaultBundleComplex L p).d q (q + 1)) _ = 0
          rw [dolbeaultBundleComplex_d_succ]
          exact (BundleDolbeaultForm.delBarBundle L ⊤ p q).map_zero) = 0 := by
    apply (ModuleCat.mono_iff_injective ((dolbeaultBundleComplex L p).iCycles q)).mp inferInstance
    change ((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        ((dolbeaultBundleComplex L p).iCycles q)) _ = ((dolbeaultBundleComplex L p).iCycles q) 0
    rw [HomologicalComplex.i_cyclesMk, map_zero, map_zero]
  exact (congrArg ((dolbeaultBundleComplex L p).homologyπ q) hcyc0).trans (map_zero _)

private lemma additive_sheafGamma (M : Type) [TopologicalSpace M] :
    (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive :=
  Functor.additive_of_iso
    (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)
      isTerminalTop ≪≫
    sheafSectionsNatIsoEvaluation (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).symm

/-- **Reduction of `Hʳ(ℂℙᵏ, 𝒪_{ℂℙᵏ}) = 0` (`r > 0`) to `D'`-harmonic representation**:
if every Dolbeault class in `H^{0, r}(ℂℙᵏ, 𝒪_{ℂℙᵏ})` (for `k = d' + 1`) is represented by a
`∂̄`-closed form that is `D'`-harmonic with respect to the Fubini–Study Kähler form, then the
sheaf cohomology `Hʳ(ℂℙᵏ, 𝒪_{ℂℙᵏ})` vanishes (`Subsingleton`). -/
theorem subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace_of_delHarmonic
    (k r : ℕ) (hr : 0 < r)
    (hHarm : ∀ (d' : ℕ), k = d' + 1 →
      ∀ (c : dolbeaultBundleCohomology
        (HolomorphicLineBundle.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1))) 0 r),
      ∃ (α : BundleDolbeaultForm
          (HolomorphicLineBundle.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1)))
          ⊤ 0 r)
        (hα : BundleDolbeaultForm.delBarBundle
          (HolomorphicLineBundle.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1)))
          ⊤ 0 r α = 0),
        dolbeaultClassOfClosed
          (HolomorphicLineBundle.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1)))
          0 r α hα = c ∧
        delLaplacianBundle
          (HermitianLineMetric.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1)))
          (PaperLib.Geometry.Complex.ComplexProjectiveSpace.isKahler_fubiniStudyForm (d' + 1))
          0 r α = 0) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf.{0}
        (holomorphicLocallyRingedSpace (Fin k → ℂ)
          (ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf).obj
        (SheafOfModules.unit
          (holomorphicLocallyRingedSpace (Fin k → ℂ)
            (ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf)) r) := by
  let e := @sheafHUnitIsoDolbeaultTrivial (Fin k → ℂ) (ComplexProjectiveSpace k) _ _ _ _ _ _ _ _
    (additive_sheafGamma (ComplexProjectiveSpace k)) r
  suffices hsub : Subsingleton (dolbeaultBundleCohomology
      (HolomorphicLineBundle.trivial (Fin k → ℂ) (ComplexProjectiveSpace k)) 0 r) by
    refine ⟨fun a b ↦ ?_⟩
    have h1 : e.hom a = e.hom b := Subsingleton.elim (α := dolbeaultBundleCohomology _ 0 r) _ _
    simpa only [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply] using
      congrArg e.inv h1
  cases k with
  | zero =>
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨za, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((dolbeaultBundleComplex _ 0).homologyπ r)).mp inferInstance a
    obtain ⟨zb, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((dolbeaultBundleComplex _ 0).homologyπ r)).mp inferInstance b
    have hX0 : Subsingleton (BundleDolbeaultForm
        (HolomorphicLineBundle.trivial (Fin 0 → ℂ) (ComplexProjectiveSpace 0)) ⊤ 0 r) :=
      ⟨fun α β ↦ (bundleDolbeaultForm_eq_zero_of_lt α (Or.inr hr)).trans
        (bundleDolbeaultForm_eq_zero_of_lt β (Or.inr hr)).symm⟩
    exact congrArg ((dolbeaultBundleComplex _ 0).homologyπ r) <|
      (ModuleCat.mono_iff_injective ((dolbeaultBundleComplex _ 0).sc r).iCycles).mp
        inferInstance (@Subsingleton.elim _ hX0 _ _)
  | succ d' =>
    refine ⟨fun a b ↦ ?_⟩
    have hzero (c : dolbeaultBundleCohomology
        (HolomorphicLineBundle.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1))) 0 r) :
        c = 0 := by
      obtain ⟨α, hα, rfl, hΔ⟩ := hHarm d' rfl c
      let Ltriv := HolomorphicLineBundle.trivial (Fin (d' + 1) → ℂ)
        (ComplexProjectiveSpace (d' + 1))
      let i0 : Ltriv.ι := PUnit.unit
      let htriv := HermitianLineMetric.trivial (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1))
      let hσ := PaperLib.Geometry.Complex.ComplexProjectiveSpace.isKahler_fubiniStudyForm (d' + 1)
      have hK0 : dolbeaultLaplacian htriv hσ r 0
          (KahlerBundleForm.ofForm (conjTrivialBundleForm α)) = 0 :=
        KahlerBundleForm.ext <| (toForm_dolbeaultLaplacian htriv hσ r 0 _).trans <|
          (dolbeaultLaplacianBundle_conjTrivial hσ α).trans
            ((congrArg conjTrivialBundleForm hΔ).trans conjTrivialBundleForm_zero)
      have hdb_conj : BundleDolbeaultForm.delBarBundle Ltriv ⊤ r 0 (conjTrivialBundleForm α) = 0 :=
        congrArg KahlerBundleForm.toForm ((dolbeaultLaplacian_zero_eq_zero_iff htriv hσ r
          (KahlerBundleForm.ofForm (conjTrivialBundleForm α))).mp hK0)
      let toTop : ComplexProjectiveSpace (d' + 1) →
          ((⊤ ⊓ Ltriv.cover i0) : Opens (ComplexProjectiveSpace (d' + 1))) :=
        fun x ↦ ⟨x, trivial, trivial⟩
      have htoTop_C : ContMDiff 𝓘(ℂ, Fin (d' + 1) → ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ toTop :=
        (ContMDiff.subtypeVal_comp_iff _ toTop).mp contMDiff_id
      have htoTop_R : ContMDiff 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) ∞ toTop := by
        simpa only [modelWithCornersSelf_restrictScalars] using htoTop_C.restrictScalars ℝ
      have htoTop_ps : IsPseudoholomorphic
          (ofComplexManifold (Fin (d' + 1) → ℂ) (ComplexProjectiveSpace (d' + 1)))
          (ofComplexManifold (Fin (d' + 1) → ℂ) _) toTop :=
        isPseudoholomorphic_ofComplexManifold_iff.mpr (htoTop_C.mdifferentiable (by simp))
      let φloc := (conjTrivialBundleForm α).localForm i0
      let φ : (ofComplexManifold (Fin (d' + 1) → ℂ)
          (ComplexProjectiveSpace (d' + 1))).typeForms (F := ℂ) r 0 :=
        ⟨SmoothForm.mpullback toTop htoTop_R φloc.1,
          ((ofComplexManifold (Fin (d' + 1) → ℂ) _).mem_typeForms r 0 _).mpr <|
            (((ofComplexManifold (Fin (d' + 1) → ℂ) _).mem_typeForms r 0 _).mp φloc.2).mpullback
              htoTop_R htoTop_ps⟩
      have hφ_db : (ofComplexManifold (Fin (d' + 1) → ℂ)
          (ComplexProjectiveSpace (d' + 1))).delBarType r 0 φ = 0 := by
        apply Subtype.ext; rw [coe_delBarType, ZeroMemClass.coe_zero]
        have hloc0 : (ofComplexManifold (Fin (d' + 1) → ℂ) _).delBar φloc.1 = 0 :=
          (coe_delBarType _ r 0 φloc).symm.trans <|
            (congrArg Subtype.val (BundleDolbeaultForm.delBarBundle_localForm Ltriv ⊤ r 0
              (conjTrivialBundleForm α) i0)).symm.trans
              (congrArg (fun β : BundleDolbeaultForm Ltriv ⊤ r 1 ↦ (β.localForm i0).1) hdb_conj)
        exact ((ofComplexManifold (Fin (d' + 1) → ℂ)
          (ComplexProjectiveSpace (d' + 1))).mpullback_delBar htoTop_R htoTop_ps φloc.1).symm.trans
          ((congrArg _ hloc0).trans (map_zero _))
      have hφ0 := eq_zero_of_delBar_typeForm_complexProjectiveSpace (d' + 1) r hr φ hφ_db
      have hconj0 : conjTrivialBundleForm α = 0 := BundleDolbeaultForm.ext fun i x v ↦ by
        have hi : i = i0 := PUnit.ext _ _; subst hi
        let v' : Fin (r + 0) → TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x.1 := v
        have h1 : (SmoothForm.mpullback toTop htoTop_R φloc.1).1 x.1 v' = 0 :=
          congrArg (fun η : (ofComplexManifold (Fin (d' + 1) → ℂ)
            (ComplexProjectiveSpace (d' + 1))).typeForms (F := ℂ) r 0 ↦ η.1.1 x.1 v') hφ0
        have hmf (u : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x.1) :
            (mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ) 𝓘(ℝ, Fin (d' + 1) → ℂ) toTop x.1 u :
              Fin (d' + 1) → ℂ) = (u : Fin (d' + 1) → ℂ) := by
          have hc := mfderiv_comp x.1
            ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin (d' + 1) → ℂ)) (n := ∞)).mdifferentiable
              (by simp) (toTop x.1)) (htoTop_R.mdifferentiable (by simp) x.1)
          have hid : (Subtype.val ∘ toTop) = id := rfl
          rw [hid, mfderiv_id] at hc
          have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x.1 →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (d' + 1) → ℂ) x.1 ↦ (L u : Fin (d' + 1) → ℂ)) hc
          rw [ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val,
            ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply,
            ContinuousLinearMap.id_apply] at h2; exact h2.symm
        rw [SmoothForm.mpullback_apply] at h1
        have h2 : φloc.1.1 (toTop x.1) (fun j ↦ mfderiv 𝓘(ℝ, Fin (d' + 1) → ℂ)
            𝓘(ℝ, Fin (d' + 1) → ℂ) toTop x.1 (v' j)) = φloc.1.1 x v := by
          rw [show toTop x.1 = x from Subtype.ext rfl]
          exact congrArg (φloc.1.1 x) (funext fun j ↦ hmf (v' j))
        exact h2.symm.trans h1
      have hα0 : α = 0 := (conjTrivialBundleForm_conjTrivialBundleForm α).symm.trans <|
        (congrArg conjTrivialBundleForm hconj0).trans conjTrivialBundleForm_zero
      subst hα0; exact dolbeaultClassOfClosed_zero _ 0 r
    exact (hzero a).trans (hzero b).symm

end ProjectiveStructureSheaf

end AlgebraicGeometry.Kollar

end

end
