/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.IndexTheory.DiracBochner
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Self-Modelled Copy of a Boundaryless Manifold and Isometry Invariance of Signature Data

For a manifold `M` without boundary (`[BoundarylessManifold I M]`) modelled on an arbitrary
`ModelWithCorners ℝ E H`, every chart `c : OpenPartialHomeomorph M H` restricts over
`I ⁻¹' interior (range I)` to an `E`-valued chart `chart I c`. The wrapper type
`TauCeti.InteriorCopy I M` carries this self-modelled atlas over `𝓘(ℝ, E)` together with the
pulled-back smooth Riemannian metric, orientation, and Borel measure, making the canonical
identification `diffeomorph : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ InteriorCopy I M` an orientation-preserving
Riemannian isometry.

We also establish invariance of the Hodge star, codifferential, Hodge Laplacian, middle-degree
harmonic signature index, and Hirzebruch `L`-genus integral under orientation-preserving
Riemannian isometries, reducing `atiyahSinger_hirzebruch_signature` to nonempty closed manifolds
modelled on `𝓘(ℝ, E)`.

## Main declarations

- `TauCeti.InteriorCopy`: self-modelled copy of a boundaryless manifold.
- `TauCeti.InteriorCopy.diffeomorph`, `TauCeti.InteriorCopy.riemannianIsometry`,
  `TauCeti.InteriorCopy.orientation`: canonical smooth isometry and pulled-back orientation.
- `TauCeti.RiemannianIsometry.sig_mpullback_hodgeStar`,
  `TauCeti.RiemannianIsometry.sig_mpullback_codiff`,
  `TauCeti.RiemannianIsometry.sig_mpullback_hodgeLap`,
  `TauCeti.RiemannianIsometry.harmonicSignatureIndex_eq`: invariance of Hodge theory and
  middle-degree harmonic signature index under orientation-preserving Riemannian isometries.
- `TauCeti.RiemannianIsometry.chernWeilGenusDensity_map`,
  `TauCeti.RiemannianIsometry.integral_hirzebruchLDensity_eq`: invariance of Chern–Weil genus
  densities and the Hirzebruch `L`-genus integral.
- `TauCeti.hirzebruch_signature_of_modelWithCornersSelf`: reduction of the Hirzebruch signature
  theorem to nonempty closed manifolds modelled on `𝓘(ℝ, E)`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1. Pointwise Hodge star pullback along a linear isometric equivalence -/

section PointwiseHodgeStar

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ V = n)] [Fact (finrank ℝ W = n)]

/-- Pulling back a `k`-form along a linear isometric equivalence `φ : V ≃ₗᵢ[ℝ] W` commutes with
the fibrewise Hodge star `Orientation.formHodgeStar`. -/
theorem formHodgeStar_compContinuousLinearMap_isometry (φ : V ≃ₗᵢ[ℝ] W)
    (o : _root_.Orientation ℝ V (Fin n)) {k l : ℕ}
    (hV : k + l = finrank ℝ V) (hW : k + l = finrank ℝ W)
    (α : W [⋀^Fin k]→L[ℝ] ℝ) :
    ((_root_.Orientation.map (Fin n) φ.toLinearEquiv o).formHodgeStar hW α).compContinuousLinearMap
        φ.toLinearIsometry.toContinuousLinearMap =
      o.formHodgeStar hV (α.compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap) := by
  let a : ⋀[ℝ]^k V := (alternatingFormEquiv V k).symm
    (α.compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap)
  have hα : α = alternatingFormEquiv W k (exteriorPower.map k φ.toLinearMap a) := by
    have hcomp := LinearIsometry.alternatingFormEquiv_map φ.toLinearIsometry a
    rw [LinearEquiv.apply_symm_apply] at hcomp
    ext v
    have hv := congrArg (fun f : V [⋀^Fin k]→L[ℝ] ℝ ↦ f (fun i ↦ φ.symm (v i))) hcomp
    have hfun : (⇑φ ∘ fun i ↦ φ.symm (v i)) = v := funext fun i ↦ φ.apply_symm_apply (v i)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      hfun] at hv
    exact hv.symm
  have hα_pull : α.compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap =
      alternatingFormEquiv V k a := by
    simp [a]
  rw [hα_pull, hα, Orientation.formHodgeStar_alternatingFormEquiv, o.hodgeStar_map φ hV hW a]
  change (alternatingFormEquiv W l
      (exteriorPower.map l φ.toLinearIsometry.toLinearMap
        (o.hodgeStar hV a))).compContinuousLinearMap
      φ.toLinearIsometry.toContinuousLinearMap = _
  rw [LinearIsometry.alternatingFormEquiv_map φ.toLinearIsometry (o.hodgeStar hV a),
    Orientation.formHodgeStar_alternatingFormEquiv]

end PointwiseHodgeStar

/-! ### 2. Orientation-preserving Riemannian isometry invariance of Hodge theory and genera -/

section SmoothFormPullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

namespace RiemannianIsometry

/-- Pullback of smooth forms along a smooth Riemannian isometry, as a linear equivalence. -/
def smoothFormEquiv (Φ : RiemannianIsometry I J M N) (k : ℕ) :
    SmoothForm J N ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ k :=
  LinearEquiv.ofLinearMap
    (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff)
    (SmoothForm.mpullback Φ.symm Φ.symm.toDiffeomorph.contMDiff)
    (by
      ext α x v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, SmoothForm.mpullback_apply]
      have hcomp := mfderiv_comp_apply x (Φ.symm.mdifferentiableAt (Φ x)) (Φ.mdifferentiableAt x)
      have hid : ∀ w : TangentSpace I x,
          mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x w) = w := fun w ↦ by
        rw [← hcomp]
        have hfun : (⇑Φ.symm ∘ ⇑Φ) = id := funext fun z ↦ Φ.symm_apply_apply z
        rw [hfun, mfderiv_id, ContinuousLinearMap.id_apply]
      have harg : (fun i ↦ mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x (v i))) = v :=
        funext fun i ↦ hid (v i)
      rw [Φ.symm_apply_apply x]
      exact congrArg (α.1 x) harg)
    (by
      ext β y w
      simp only [LinearMap.comp_apply, LinearMap.id_apply, SmoothForm.mpullback_apply]
      have hcomp := mfderiv_comp_apply y (Φ.mdifferentiableAt (Φ.symm y))
        (Φ.symm.mdifferentiableAt y)
      have hid : ∀ u : TangentSpace J y,
          mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y u) = u := fun u ↦ by
        rw [← hcomp]
        have hfun : (⇑Φ ∘ ⇑Φ.symm) = id := funext fun z ↦ Φ.apply_symm_apply z
        rw [hfun, mfderiv_id, ContinuousLinearMap.id_apply]
      have harg : (fun i ↦ mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y (w i))) = w :=
        funext fun i ↦ hid (w i)
      rw [Φ.apply_symm_apply y]
      exact congrArg (β.1 y) harg)

@[simp]
theorem smoothFormEquiv_apply (Φ : RiemannianIsometry I J M N) (k : ℕ)
    (α : SmoothForm J N ℝ k) :
    Φ.smoothFormEquiv k α = SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α := by
  rfl

@[simp]
theorem smoothFormEquiv_symm_apply (Φ : RiemannianIsometry I J M N) (k : ℕ)
    (α : SmoothForm I M ℝ k) :
    (Φ.smoothFormEquiv k).symm α =
      SmoothForm.mpullback Φ.symm Φ.symm.toDiffeomorph.contMDiff α := by
  rfl

/-- Pullback of smooth forms along a Riemannian isometry commutes with exterior differentiation. -/
theorem mpullback_mextDerivₗ (Φ : RiemannianIsometry I J M N) (k : ℕ)
    (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (mextDerivₗ J k α) =
      mextDerivₗ I k (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.coe_mpullback]
  have h1 : IsSmoothBundleForm (I := J) (F := ℝ) (V := Trivial N ℝ) 1 α.1 :=
    (isSmoothBundleForm_def 1 α.1).mpr (((isSmoothBundleForm_def ∞ α.1).mp
      α.isSmoothBundleForm).of_le (by simp))
  exact TauCeti.mpullback_mextDeriv (Φ.toDiffeomorph.contMDiff.of_le (by simp)) h1

private theorem isOrientationPreservingAt_reindex [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {m m' : ℕ} (e : Fin m ≃ Fin m')
    (Φ : RiemannianIsometry I J M N)
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x) (x : M) :
    Manifold.Orientation.IsOrientationPreservingAt (oM.reindex e) (oN.reindex e) Φ x := by
  let D := (Φ.mfderivToLinearIsometryEquiv x).toContinuousLinearEquiv
  have hD : (D : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) = mfderiv I J Φ x := by
    ext v; simp [D]
  have h1 := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oM oN Φ x D hD).1 (hΦ x)
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ Φ x D hD]
  simp only [Manifold.Orientation.orientationAt_reindex]
  rw [← h1]
  exact (oM.orientationAt x).map_reindex D.toLinearEquiv e

end RiemannianIsometry

end SmoothFormPullback

section IsometryInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

namespace RiemannianIsometry

/-- An orientation-preserving Riemannian isometry intertwines the smooth Hodge star. -/
theorem sig_mpullback_hodgeStar (Φ : RiemannianIsometry I J M N) {m k l : ℕ}
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.hodgeStar oN hkl α) =
      SmoothForm.hodgeStar oM hkl (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α) := by
  apply Subtype.ext
  funext x
  let _ := oM.fact_finrank_tangentSpace x
  let _ := oN.fact_finrank_tangentSpace (Φ x)
  let φ : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace J (Φ x) := Φ.mfderivToLinearIsometryEquiv x
  have hor : _root_.Orientation.map (Fin m) φ.toLinearEquiv (oM.orientationAt x) =
      oN.orientationAt (Φ x) := by
    have hpres := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oM oN Φ x
      φ.toContinuousLinearEquiv (by ext v; simp [φ])).1 (hΦ x)
    exact hpres
  have hstar := formHodgeStar_compContinuousLinearMap_isometry φ (oM.orientationAt x)
    (hkl.trans (oM.fact_finrank_tangentSpace x).out.symm)
    (hkl.trans (oN.fact_finrank_tangentSpace (Φ x)).out.symm) (α.1 (Φ x))
  rw [hor] at hstar
  have hpull_eq : (α.1 (Φ x)).compContinuousLinearMap φ.toLinearIsometry.toContinuousLinearMap =
      TauCeti.mpullback I J Φ α.1 x := by
    ext w
    simp [φ, TauCeti.mpullback_apply, Function.comp_def]
  ext v
  have hv := congrArg (fun f : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ ↦ f v) hstar
  rw [hpull_eq] at hv
  simpa only [SmoothForm.coe_mpullback, SmoothForm.coe_hodgeStar, TauCeti.mpullback_apply,
    RoughForm.hodgeStar_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    Function.comp_def, φ, mfderivToLinearIsometryEquiv_apply] using hv

/-- An orientation-preserving Riemannian isometry intertwines the codifferential `d*`. -/
theorem sig_mpullback_codiff (Φ : RiemannianIsometry I J M N) {m k l : ℕ}
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + 1 + l = m) (β : SmoothForm J N ℝ (k + 1)) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.codifferential oN hkl β) =
      SmoothForm.codifferential oM hkl (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff β) := by
  have hlk : l + 1 + k = m := by omega
  rw [SmoothForm.codifferential_apply oN hkl hlk, SmoothForm.codifferential_apply oM hkl hlk,
    map_smul, Φ.sig_mpullback_hodgeStar oM oN hΦ hlk, Φ.mpullback_mextDerivₗ,
    Φ.sig_mpullback_hodgeStar oM oN hΦ hkl]

/-- An orientation-preserving Riemannian isometry intertwines the Hodge Laplacian `Δ`. -/
theorem sig_mpullback_hodgeLap (Φ : RiemannianIsometry I J M N) {m k l : ℕ}
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (hkl : k + l = m) (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.hodgeLaplacian oN hkl α) =
      SmoothForm.hodgeLaplacian oM hkl (SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff α) := by
  cases k with
  | zero =>
    cases l with
    | zero =>
      rw [SmoothForm.hodgeLaplacian_zero_zero, SmoothForm.hodgeLaplacian_zero_zero, map_zero]
    | succ l =>
      rw [SmoothForm.hodgeLaplacian_zero_add_one oN hkl (by omega),
        SmoothForm.hodgeLaplacian_zero_add_one oM hkl (by omega),
        Φ.sig_mpullback_codiff oM oN hΦ, Φ.mpullback_mextDerivₗ]
  | succ k =>
    cases l with
    | zero =>
      rw [SmoothForm.hodgeLaplacian_add_one_zero, SmoothForm.hodgeLaplacian_add_one_zero,
        Φ.mpullback_mextDerivₗ, Φ.sig_mpullback_codiff oM oN hΦ]
    | succ l =>
      rw [SmoothForm.hodgeLaplacian_add_one_add_one oN hkl (by omega),
        SmoothForm.hodgeLaplacian_add_one_add_one oM hkl (by omega),
        map_add, Φ.sig_mpullback_codiff oM oN hΦ, Φ.mpullback_mextDerivₗ,
        Φ.mpullback_mextDerivₗ, Φ.sig_mpullback_codiff oM oN hΦ]

/-- An orientation-preserving Riemannian isometry preserves the middle-degree harmonic signature
index. -/
theorem harmonicSignatureIndex_eq (Φ : RiemannianIsometry I J M N) {m k : ℕ}
    (oM : Manifold.Orientation I M (Fin m)) (oN : Manifold.Orientation J N (Fin m))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x) (hkk : k + k = m) :
    harmonicSignatureIndex oM hkk = harmonicSignatureIndex oN hkk := by
  let oM' := oM.reindex (finCongr hkk.symm)
  let oN' := oN.reindex (finCongr hkk.symm)
  have hΦ' : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM' oN' Φ x :=
    Φ.isOrientationPreservingAt_reindex (finCongr hkk.symm) oM oN hΦ
  let E_eq := Φ.smoothFormEquiv k
  have hself : ∀ α : SmoothForm J N ℝ k,
      E_eq α ∈ harmonicSelfDualForms oM' ↔ α ∈ harmonicSelfDualForms oN' := by
    intro α
    simp only [E_eq, mem_harmonicSelfDualForms, mem_harmonicForms, SmoothForm.mem_selfDualForms,
      smoothFormEquiv_apply, ← Φ.sig_mpullback_hodgeLap oM' oN' hΦ' rfl,
      ← Φ.sig_mpullback_hodgeStar oM' oN' hΦ' rfl]
    have hinj := (Φ.smoothFormEquiv k).injective
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hinj (by simpa using h1), hinj (by simpa using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, map_zero], by rw [h2]⟩
  have hanti : ∀ α : SmoothForm J N ℝ k,
      E_eq α ∈ harmonicAntiSelfDualForms oM' ↔ α ∈ harmonicAntiSelfDualForms oN' := by
    intro α
    simp only [E_eq, mem_harmonicAntiSelfDualForms, mem_harmonicForms,
      SmoothForm.mem_antiSelfDualForms, smoothFormEquiv_apply,
      ← Φ.sig_mpullback_hodgeLap oM' oN' hΦ' rfl, ← Φ.sig_mpullback_hodgeStar oM' oN' hΦ' rfl]
    have hinj := (Φ.smoothFormEquiv k).injective
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hinj (by simpa using h1), hinj ?_⟩
      change SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (SmoothForm.hodgeStar oN' rfl α) =
        SmoothForm.mpullback Φ Φ.toDiffeomorph.contMDiff (-α)
      rw [LinearMap.map_neg]
      exact h2
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, LinearMap.map_zero], by rw [h2, LinearMap.map_neg]⟩
  have heqPos : Submodule.map E_eq.toLinearMap (harmonicSelfDualForms oN') =
      harmonicSelfDualForms oM' := by
    ext β
    obtain ⟨α, rfl⟩ := E_eq.surjective β
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact (hself α).symm
  have heqNeg : Submodule.map E_eq.toLinearMap (harmonicAntiSelfDualForms oN') =
      harmonicAntiSelfDualForms oM' := by
    ext β
    obtain ⟨α, rfl⟩ := E_eq.surjective β
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact (hanti α).symm
  rw [harmonicSignatureIndex_def, harmonicSignatureIndex_def]
  change (finrank ℝ (harmonicSelfDualForms oM') : ℤ) -
      (finrank ℝ (harmonicAntiSelfDualForms oM') : ℤ) =
    (finrank ℝ (harmonicSelfDualForms oN') : ℤ) -
      (finrank ℝ (harmonicAntiSelfDualForms oN') : ℤ)
  rw [← heqPos, ← heqNeg, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

/-- An orientation-preserving Riemannian isometry preserves Chern–Weil characteristic genus
densities pointwise. -/
theorem chernWeilGenusDensity_map [T2Space M] [T2Space N]
    (Φ : RiemannianIsometry I J M N) {k : ℕ}
    (hdimM : finrank ℝ E = 4 * k) (hdimN : finrank ℝ F = 4 * k)
    (oM : Manifold.Orientation I M (Fin (4 * k))) (oN : Manifold.Orientation J N (Fin (4 * k)))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x)
    (Q : PowerSeries ℚ) (x : M) :
    chernWeilGenusDensity J N k hdimN oN Q (Φ x) =
      chernWeilGenusDensity I M k hdimM oM Q x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [chernWeilGenusDensity_def, chernWeilGenusForm_def]
  · let _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
    let b0 := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdimM))
    let e : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I x) :=
      b0.adjustToOrientation (oM.orientationAt x)
    let φ : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace J (Φ x) := Φ.mfderivToLinearIsometryEquiv x
    let f : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace J (Φ x)) := e.map φ
    have he_or : e.toBasis.orientation = oM.orientationAt x :=
      b0.orientation_adjustToOrientation (oM.orientationAt x)
    have hf_or : f.toBasis.orientation = oN.orientationAt (Φ x) := by
      have hpres := (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq oM oN Φ x
        φ.toContinuousLinearEquiv (by ext v; simp [φ])).1 (hΦ x)
      rw [← hpres, ← he_or]
      have hfb : f.toBasis = e.toBasis.map φ.toLinearEquiv := by
        ext i; simp [f]
      rw [hfb, Module.Basis.orientation_map]
      rfl
    have he_vol : riemannianVolumeForm oM x e = 1 :=
      riemannianVolumeForm_apply_orthonormal oM x e he_or
    have hf_vol : riemannianVolumeForm oN (Φ x) f = 1 :=
      riemannianVolumeForm_apply_orthonormal oN (Φ x) f hf_or
    have hcurv : curvatureTwoFormMatrix J N (Φ x) f = curvatureTwoFormMatrix I M x e := by
      ext p q
      simp only [curvatureTwoFormMatrix_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      have hR := Φ.isLocalRiemannianIsometry.inner_curvatureTensor_mfderiv x
        (e a) (e b) (e q) (e p)
      simp [f, φ]
    rw [chernWeilGenusDensity_eq_of_posOrthonormalBasis J N k hdimN oN Q (Φ x) f hf_vol,
      chernWeilGenusDensity_eq_of_posOrthonormalBasis I M k hdimM oM Q x e he_vol, hcurv]

end RiemannianIsometry

end IsometryInvariance

section VolumeInvariance

namespace RiemannianIsometry

/-- An orientation-preserving Riemannian isometry preserves the Hirzebruch `L`-genus integral. -/
theorem integral_hirzebruchLDensity_eq
    {E H M H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ E (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {k : ℕ} (hdim : finrank ℝ E = 4 * k)
    (oM : Manifold.Orientation I M (Fin (4 * k))) (oN : Manifold.Orientation J N (Fin (4 * k)))
    (hΦ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt oM oN Φ x) :
    ∫ y, hirzebruchLDensity J N k hdim oN y ∂riemannianVolume J N =
      ∫ x, hirzebruchLDensity I M k hdim oM x ∂riemannianVolume I M := by
  let e : M ≃ᵐ N := Φ.toDiffeomorph.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (riemannianVolume I M) (riemannianVolume J N) :=
    Φ.measurePreserving_riemannianVolume
  rw [← hmp.integral_comp' (fun y ↦ hirzebruchLDensity J N k hdim oN y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change hirzebruchLDensity J N k hdim oN (Φ x) = hirzebruchLDensity I M k hdim oM x
  rw [hirzebruchLDensity_def, hirzebruchLDensity_def]
  exact Φ.chernWeilGenusDensity_map hdim hdim oM oN hΦ (hirzebruchLSeries ℚ) x

end RiemannianIsometry

end VolumeInvariance

/-! ### 3. Self-modelled interior copy of a boundaryless manifold -/

/-- A copy of a boundaryless manifold `M` whose charts take values directly in the model vector
space `E` rather than `H`. -/
@[ext]
structure InteriorCopy {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (_I : ModelWithCorners ℝ E H) (M : Type*) where
  /-- The underlying point of `M`. -/
  ofInteriorCopy : M

namespace InteriorCopy

section Charts

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*)

/-- The tautological equivalence `M ≃ InteriorCopy I M`. -/
def equiv : M ≃ InteriorCopy I M where
  toFun := InteriorCopy.mk
  invFun := InteriorCopy.ofInteriorCopy
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : M) : equiv I M x = ⟨x⟩ := by rfl

@[simp]
theorem equiv_symm_apply (x : InteriorCopy I M) : (equiv I M).symm x = x.ofInteriorCopy := by
  rfl

variable [TopologicalSpace M]

instance : TopologicalSpace (InteriorCopy I M) :=
  TopologicalSpace.induced ofInteriorCopy ‹_›

/-- The canonical homeomorphism `M ≃ₜ InteriorCopy I M`. -/
def homeomorph : M ≃ₜ InteriorCopy I M where
  toEquiv := equiv I M
  continuous_toFun := continuous_induced_rng.2 continuous_id
  continuous_invFun := continuous_induced_dom

@[simp]
theorem coe_homeomorph : ⇑(homeomorph I M) = InteriorCopy.mk := by rfl

@[simp]
theorem coe_homeomorph_symm : ⇑(homeomorph I M).symm = ofInteriorCopy := by rfl

instance [CompactSpace M] : CompactSpace (InteriorCopy I M) :=
  (homeomorph I M).compactSpace

instance [T2Space M] : T2Space (InteriorCopy I M) :=
  (homeomorph I M).symm.isEmbedding.t2Space

instance [LindelofSpace M] : LindelofSpace (InteriorCopy I M) :=
  isLindelof_univ_iff.1 <| by
    simpa only [(homeomorph I M).surjective.range_eq] using
      isLindelof_range (homeomorph I M).continuous

instance [Nonempty M] : Nonempty (InteriorCopy I M) :=
  Nonempty.map (homeomorph I M) ‹_›

instance : MeasurableSpace (InteriorCopy I M) := borel _

instance : BorelSpace (InteriorCopy I M) := ⟨rfl⟩

/-- The restriction of `I : H → E` to the open subset `I ⁻¹' interior (range I)`, as an
`OpenPartialHomeomorph H E`. -/
def modelInteriorChart : OpenPartialHomeomorph H E where
  toFun := I
  invFun := I.symm
  source := I ⁻¹' interior (range I)
  target := interior (range I)
  map_source' _ hx := hx
  map_target' _ hy := by
    rw [mem_preimage, I.right_inv (interior_subset hy)]
    exact hy
  left_inv' x _ := I.left_inv x
  right_inv' _ hy := I.right_inv (interior_subset hy)
  open_source := isOpen_interior.preimage I.continuous
  open_target := isOpen_interior
  continuousOn_toFun := I.continuous.continuousOn
  continuousOn_invFun := I.continuous_symm.continuousOn

variable {M}

/-- Restrict an `H`-valued chart on `M` to an `E`-valued chart on `InteriorCopy I M` over the
interior of `range I`. -/
def chart (c : OpenPartialHomeomorph M H) : OpenPartialHomeomorph (InteriorCopy I M) E :=
  (homeomorph I M).symm.transOpenPartialHomeomorph (c.trans (modelInteriorChart I))

@[simp]
theorem chart_apply (c : OpenPartialHomeomorph M H) (x : InteriorCopy I M) :
    chart I c x = I (c x.ofInteriorCopy) := by
  rfl

@[simp]
theorem chart_symm_apply (c : OpenPartialHomeomorph M H) (v : E) :
    (chart I c).symm v = ⟨c.symm (I.symm v)⟩ := by
  rfl

theorem chart_source (c : OpenPartialHomeomorph M H) :
    (chart I c).source =
      ofInteriorCopy ⁻¹' (c.source ∩ c ⁻¹' (I ⁻¹' interior (range I))) := by
  ext x
  simp [chart, modelInteriorChart]

theorem chart_target (c : OpenPartialHomeomorph M H) :
    (chart I c).target = interior (range I) ∩ I.symm ⁻¹' c.target := by
  ext v
  simp only [chart, modelInteriorChart, Homeomorph.transOpenPartialHomeomorph_target,
    OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
  exact Iff.rfl

private theorem chart_trans_source_subset (c d : OpenPartialHomeomorph M H) :
    ((chart I c).symm.trans (chart I d)).source ⊆
      I.symm ⁻¹' (c.symm.trans d).source ∩ range I := by
  intro v hv
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage, chart_target, chart_source, chart_symm_apply] at hv
  exact ⟨⟨hv.1.2, hv.2.1⟩, interior_subset hv.1.1⟩

private theorem chart_trans_mem_contDiffGroupoid (c d : OpenPartialHomeomorph M H) {n : ℕ∞ω}
    (hcd : c.symm.trans d ∈ contDiffGroupoid n I) :
    (chart I c).symm.trans (chart I d) ∈ contDiffGroupoid n 𝓘(ℝ, E) := by
  have h1 : ContDiffOn ℝ n (I ∘ (c.symm.trans d) ∘ I.symm)
      (I.symm ⁻¹' (c.symm.trans d).source ∩ range I) := hcd.1
  have h2 : ContDiffOn ℝ n (I ∘ (d.symm.trans c) ∘ I.symm)
      (I.symm ⁻¹' (d.symm.trans c).source ∩ range I) := hcd.2
  refine ⟨?_, ?_⟩
  · have hfun : ⇑((chart I c).symm.trans (chart I d)) = I ∘ ⇑(c.symm.trans d) ∘ I.symm := by
      funext v; rfl
    change ContDiffOn ℝ n (𝓘(ℝ, E) ∘ ((chart I c).symm.trans (chart I d)) ∘ 𝓘(ℝ, E).symm)
      (𝓘(ℝ, E).symm ⁻¹' ((chart I c).symm.trans (chart I d)).source ∩ range 𝓘(ℝ, E))
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, range_id, inter_univ, id_eq, hfun] using
      h1.mono (chart_trans_source_subset I c d)
  · have hfun : ⇑((chart I d).symm.trans (chart I c)) = I ∘ ⇑(d.symm.trans c) ∘ I.symm := by
      funext v; rfl
    change ContDiffOn ℝ n (𝓘(ℝ, E) ∘ ((chart I d).symm.trans (chart I c)) ∘ 𝓘(ℝ, E).symm)
      (𝓘(ℝ, E).symm ⁻¹' ((chart I d).symm.trans (chart I c)).source ∩ range 𝓘(ℝ, E))
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, range_id, inter_univ, id_eq, hfun] using
      h2.mono (chart_trans_source_subset I d c)

variable [ChartedSpace H M] [BoundarylessManifold I M]

instance : ChartedSpace E (InteriorCopy I M) where
  atlas := chart I '' atlas H M
  chartAt x := chart I (chartAt H x.ofInteriorCopy)
  mem_chart_source x := by
    rw [chart_source]
    refine ⟨mem_chart_source H x.ofInteriorCopy, ?_⟩
    exact BoundarylessManifold.isInteriorPoint (I := I) (x := x.ofInteriorCopy)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H x.ofInteriorCopy)

theorem chartAt_eq (x : InteriorCopy I M) :
    chartAt E x = chart I (chartAt H x.ofInteriorCopy) := by
  rfl

instance {n : ℕ∞ω} [IsManifold I n M] : IsManifold 𝓘(ℝ, E) n (InteriorCopy I M) where
  compatible := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact chart_trans_mem_contDiffGroupoid I c d ((contDiffGroupoid n I).compatible hc hd)

/-- The canonical `C^∞` diffeomorphism `M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ InteriorCopy I M`. -/
def diffeomorph : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ InteriorCopy I M where
  toEquiv := equiv I M
  contMDiff_toFun := by
    change ContMDiff I 𝓘(ℝ, E) ∞ (homeomorph I M)
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(homeomorph I M).continuous.continuousAt, ?_⟩
    have hmem : extChartAt I x x ∈ (chart I (chartAt H x)).target := by
      rw [chart_target]
      refine ⟨BoundarylessManifold.isInteriorPoint (I := I) (x := x), ?_⟩
      simpa only [mem_preimage, extChartAt_coe, Function.comp_apply, I.left_inv] using
        mem_chart_target H x
    have hev : writtenInExtChartAt I 𝓘(ℝ, E) x (homeomorph I M) =ᶠ[𝓝 (extChartAt I x x)] id := by
      filter_upwards [(chart I (chartAt H x)).open_target.mem_nhds hmem] with v hv
      rw [chart_target] at hv
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq, coe_homeomorph, chartAt_eq,
        chart_apply]
      rw [(chartAt H x).right_inv hv.2, I.right_inv (interior_subset hv.1)]
    exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, E) I ∞ (homeomorph I M).symm
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(homeomorph I M).symm.continuous.continuousAt, ?_⟩
    have hmem : extChartAt 𝓘(ℝ, E) x x ∈ (chart I (chartAt H x.ofInteriorCopy)).target := by
      rw [chart_target]
      refine ⟨BoundarylessManifold.isInteriorPoint (I := I) (x := x.ofInteriorCopy), ?_⟩
      simpa only [mem_preimage, extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply,
        id_eq, chartAt_eq, chart_apply, I.left_inv] using mem_chart_target H x.ofInteriorCopy
    have hev : writtenInExtChartAt 𝓘(ℝ, E) I x (homeomorph I M).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
        id := by
      filter_upwards [(chart I (chartAt H x.ofInteriorCopy)).open_target.mem_nhds hmem] with v hv
      rw [chart_target] at hv
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, coe_homeomorph_symm, chartAt_eq,
        chart_symm_apply]
      rw [(chartAt H x.ofInteriorCopy).right_inv hv.2, I.right_inv (interior_subset hv.1)]
    exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

@[simp]
theorem coe_diffeomorph : ⇑(diffeomorph I (M := M)) = InteriorCopy.mk := by rfl

@[simp]
theorem coe_diffeomorph_symm : ⇑(diffeomorph I (M := M)).symm = ofInteriorCopy := by rfl

end Charts

section MetricAndOrientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The pulled-back smooth Riemannian metric on `InteriorCopy I M`. -/
def metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : InteriorCopy I M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)).pullback
    (diffeomorph I (M := M)).symm
    (by simpa using (diffeomorph I (M := M)).symm.contMDiff)
    (fun _ ↦ ((diffeomorph I (M := M)).symm.isInvertible_mfderiv (by simp)).injective)

instance : RiemannianBundle (fun x : InteriorCopy I M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ⟨(metric I (M := M)).toRiemannianMetric⟩

instance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : InteriorCopy I M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.instIsContMDiffRiemannianBundle (metric I (M := M))

instance :
    IsContinuousRiemannianBundle E (fun x : InteriorCopy I M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.instIsContinuousRiemannianBundle (metric I (M := M)).toContinuousRiemannianMetric

/-- The canonical smooth Riemannian isometry `InteriorCopy I M → M`. -/
def riemannianIsometry : RiemannianIsometry 𝓘(ℝ, E) I (InteriorCopy I M) M where
  toDiffeomorph := (diffeomorph I (M := M)).symm
  inner_mfderiv' x v w := by
    have h := ContMDiffRiemannianMetric.pullback_inner
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
        (V := fun x : M ↦ TangentSpace I x))
      (diffeomorph I (M := M)).symm
      (by simpa using (diffeomorph I (M := M)).symm.contMDiff)
      (fun _ ↦ ((diffeomorph I (M := M)).symm.isInvertible_mfderiv (by simp)).injective)
      x v w
    rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h
    exact h.symm

@[simp]
theorem coe_riemannianIsometry :
    ⇑(riemannianIsometry I (M := M)) = ofInteriorCopy := by
  rfl

/-- The pulled-back orientation on `InteriorCopy I M`. -/
def orientation {m : ℕ} (hdim : finrank ℝ E = m) (o : Manifold.Orientation I M (Fin m)) :
    Manifold.Orientation 𝓘(ℝ, E) (InteriorCopy I M) (Fin m) :=
  o.pullback ((diffeomorph I (M := M)).symm.contMDiff.of_le (by simp))
    (fun _ ↦ (diffeomorph I (M := M)).symm.isInvertible_mfderiv (by simp))
    (by simp [hdim])

theorem isOrientationPreservingAt_riemannianIsometry {m : ℕ} (hdim : finrank ℝ E = m)
    (o : Manifold.Orientation I M (Fin m)) (x : InteriorCopy I M) :
    Manifold.Orientation.IsOrientationPreservingAt (orientation I hdim o) o
      (riemannianIsometry I (M := M)) x :=
  Manifold.Orientation.isOrientationPreservingAt_pullback o _ _ _ x

end MetricAndOrientation

end InteriorCopy

/-! ### 4. Reduction of the Hirzebruch signature theorem to nonempty self-modelled manifolds -/

universe u

/-- If the Hirzebruch signature theorem holds for every nonempty closed oriented smooth Riemannian
`4k`-manifold modelled on `𝓘(ℝ, E)`, then it holds for every closed oriented smooth Riemannian
`4k`-manifold without boundary over an arbitrary `ModelWithCorners ℝ E H`. -/
theorem hirzebruch_signature_of_modelWithCornersSelf
    {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    (hself : ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [CompactSpace N]
      [T2Space N] [Nonempty N] [MeasurableSpace N] [BorelSpace N] [IsManifold 𝓘(ℝ, E) ∞ N]
      [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)]
      [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace 𝓘(ℝ, E) y)]
      (oN : Manifold.Orientation 𝓘(ℝ, E) N (Fin (4 * k))),
      (harmonicSignatureIndex oN (by omega : 2 * k + 2 * k = 4 * k) : ℝ) =
        ∫ y, hirzebruchLDensity 𝓘(ℝ, E) N k hdim oN y ∂riemannianVolume 𝓘(ℝ, E) N) :
    (harmonicSignatureIndex o (by omega : 2 * k + 2 * k = 4 * k) : ℝ) =
      ∫ x, hirzebruchLDensity I M k hdim o x ∂riemannianVolume I M := by
  by_cases hM : Nonempty M
  · let Φ := InteriorCopy.riemannianIsometry I (M := M)
    let o' := InteriorCopy.orientation I hdim o
    have hΦ := InteriorCopy.isOrientationPreservingAt_riemannianIsometry I hdim o
    rw [← Φ.harmonicSignatureIndex_eq o' o hΦ (by omega : 2 * k + 2 * k = 4 * k),
      Φ.integral_hirzebruchLDensity_eq hdim o' o hΦ]
    exact hself (InteriorCopy I M) o'
  · rw [not_nonempty_iff] at hM
    have hsub : Subsingleton (SmoothForm I M ℝ (2 * k)) :=
      ⟨fun α β ↦ Subtype.ext (funext fun x ↦ (IsEmpty.false x).elim)⟩
    have hpos : Module.finrank ℝ
        (harmonicSelfDualForms (o.reindex (finCongr (by omega : 2 * k + 2 * k = 4 * k).symm))) =
        0 := Module.finrank_zero_of_subsingleton
    have hneg : Module.finrank ℝ
        (harmonicAntiSelfDualForms (o.reindex (finCongr (by omega : 2 * k + 2 * k = 4 * k).symm))) =
        0 := Module.finrank_zero_of_subsingleton
    rw [harmonicSignatureIndex_def, hpos, hneg, MeasureTheory.integral_of_isEmpty]
    simp

end TauCeti
