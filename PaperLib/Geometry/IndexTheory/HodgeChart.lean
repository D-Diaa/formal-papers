/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeEstimate
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Orientation.CoordinateBall
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.ExteriorSquare

/-!
# Oriented Coordinate Charts for the Hodge Laplacian

This file transfers the Euclidean local Gårding inequality and divergence-form testing identities
of `HodgeEstimate` onto any oriented smooth Riemannian manifold `(M, g, o)` modelled on `Euc m`
(`m ≥ 1`):

1. **Local isometry naturality**: pullback along an orientation-preserving
   `IsLocalRiemannianIsometry` preserves `alternatingFormInner`, `riemannianVolumeForm`,
   `hodgeStar`, `codifferential`, and `hodgeLaplacian`.
2. **Global oriented coordinate balls (`HodgeChart`)**: via
   `Manifold.Orientation.exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt`, every
   point `p : M` is the center `e 0 = p` of a global orientation-preserving open embedding and
   smooth local diffeomorphism `e : Euc m → M`. Pulling `g` back along `e` yields a global smooth
   Riemannian metric `c.metric` on `Euc m` making `e` an orientation-preserving local Riemannian
   isometry.
3. **Pullback, pushforward, Gårding inequality, and scalar divergence-form testing on `M`**:
   for every `c : HodgeChart o p`, we export `c.pullForm`, `c.pushForm`, `c.pushFun`, `c.coord`,
   `c.gInv`, `c.coeffB`, `c.coeffC`, `c.formWeight`, `c.testForm`, local Gårding inequality on `M`,
   and the exact scalar divergence-form weak identity for `Δ`.
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace Matrix BigOperators

noncomputable section

namespace TauCeti

namespace HodgeLocal

/-! ### Section 1: Naturality Under Orientation-Preserving Local Riemannian Isometries -/

section LinearIsometryNaturality

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Pulling back alternating forms along a linear isometric equivalence preserves the pointwise
inner product on `k`-forms. -/
theorem alternatingFormInner_comp_linearIsometryEquiv (e : V ≃ₗᵢ[ℝ] W) {k : ℕ}
    (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k
      (α.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap)
      (β.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) =
    alternatingFormInner W k α β := by
  obtain ⟨aW, rfl⟩ := (alternatingFormEquiv W k).surjective α
  obtain ⟨bW, rfl⟩ := (alternatingFormEquiv W k).surjective β
  obtain ⟨a, rfl⟩ := (e.toLinearEquiv.exteriorPower k).surjective aW
  obtain ⟨b, rfl⟩ := (e.toLinearEquiv.exteriorPower k).surjective bW
  have ha : (e.toLinearEquiv.exteriorPower k) a =
      exteriorPower.map k e.toLinearIsometry.toLinearMap a := rfl
  have hb : (e.toLinearEquiv.exteriorPower k) b =
      exteriorPower.map k e.toLinearIsometry.toLinearMap b := rfl
  rw [ha, hb, e.toLinearIsometry.alternatingFormEquiv_map a,
    e.toLinearIsometry.alternatingFormEquiv_map b, alternatingFormInner_apply,
    alternatingFormInner_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact (exteriorPower.inner_map_map e.toLinearIsometry a b).symm

/-- Pulling back alternating forms along a linear isometric equivalence intertwines the Hodge star
with the transported orientation. -/
theorem formHodgeStar_comp_linearIsometryEquiv {m k l : ℕ}
    [Fact (Module.finrank ℝ V = m)] [Fact (Module.finrank ℝ W = m)]
    (o : _root_.Orientation ℝ V (Fin m)) (e : V ≃ₗᵢ[ℝ] W)
    (hV : k + l = Module.finrank ℝ V) (hW : k + l = Module.finrank ℝ W)
    (β : W [⋀^Fin k]→L[ℝ] ℝ) :
    ((_root_.Orientation.map (Fin m) e.toLinearEquiv o).formHodgeStar hW β).compContinuousLinearMap
        e.toLinearIsometry.toContinuousLinearMap =
      o.formHodgeStar hV (β.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) := by
  obtain ⟨aW, rfl⟩ := (alternatingFormEquiv W k).surjective β
  obtain ⟨a, rfl⟩ := (e.toLinearEquiv.exteriorPower k).surjective aW
  have ha : (e.toLinearEquiv.exteriorPower k) a =
      exteriorPower.map k e.toLinearIsometry.toLinearMap a := rfl
  have h1 := o.hodgeStar_map e hV hW a
  change ((_root_.Orientation.map (Fin m) e.toLinearEquiv o).hodgeStar hW)
      (exteriorPower.map k e.toLinearIsometry.toLinearMap a) =
    exteriorPower.map l e.toLinearIsometry.toLinearMap (o.hodgeStar hV a) at h1
  rw [ha, e.toLinearIsometry.alternatingFormEquiv_map a,
    _root_.Orientation.formHodgeStar_alternatingFormEquiv,
    _root_.Orientation.formHodgeStar_alternatingFormEquiv,
    h1, e.toLinearIsometry.alternatingFormEquiv_map]

end LinearIsometryNaturality

section LocalIsometryNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace (M := M) I)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace (M := M) I)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (TangentSpace (M := N) J)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace (M := N) J)]
  {f : M → N}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace (M := M) I)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace (M := M) I)]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [RiemannianBundle (TangentSpace (M := N) J)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace (M := N) J)] in
private theorem mpullback_eq_compCLM {k : ℕ} (α : RoughForm J N ℝ k) (x : M) :
    mpullback I J f α x = (α (f x)).compContinuousLinearMap (mfderiv I J f x) := by
  ext v
  rw [mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace (M := M) I)]
  [IsManifold J ∞ N] [IsContMDiffRiemannianBundle J ∞ F (TangentSpace (M := N) J)] in
/-- Pullback along a local Riemannian isometry preserves pointwise inner products of forms. -/
theorem alternatingFormInner_mpullback (hf : IsLocalRiemannianIsometry I J f) {k : ℕ}
    (α β : RoughForm J N ℝ k) (x : M) :
    alternatingFormInner (TangentSpace I x) k
      (mpullback I J f α x) (mpullback I J f β x) =
    alternatingFormInner (TangentSpace J (f x)) k (α (f x)) (β (f x)) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have heC : e.toLinearIsometry.toContinuousLinearMap = mfderiv I J f x :=
    ContinuousLinearMap.ext he
  rw [mpullback_eq_compCLM, mpullback_eq_compCLM, ← heC]
  exact alternatingFormInner_comp_linearIsometryEquiv e (α (f x)) (β (f x))

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace (M := M) I)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace (M := N) J)] in
/-- Pullback along an orientation-preserving local Riemannian isometry preserves the Riemannian
volume form (for positive dimension). -/
theorem mpullback_riemannianVolumeForm (hf : IsLocalRiemannianIsometry I J f) {m : ℕ}
    (hm : 0 < m) {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)}
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) :
    mpullback I J f (riemannianVolumeForm o') = riemannianVolumeForm o := by
  funext x
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have heC : (e.toContinuousLinearEquiv : TangentSpace I x →L[ℝ] TangentSpace J (f x)) =
      mfderiv I J f x := ContinuousLinearMap.ext he
  have hor : _root_.Orientation.map (Fin m) e.toLinearEquiv (o.orientationAt x) =
      o'.orientationAt (f x) :=
    (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' f x
      e.toContinuousLinearEquiv heC).mp (ho x)
  let b := (o.orientationAt x).finOrthonormalBasis hm (o.fact_finrank_tangentSpace x).out
  have hb : b.toBasis.orientation = o.orientationAt x :=
    _root_.Orientation.finOrthonormalBasis_orientation hm _ _
  have hbe : (b.map e).toBasis.orientation = o'.orientationAt (f x) := by
    rw [OrthonormalBasis.toBasis_map, Module.Basis.orientation_map, hb, hor]
  refine eq_riemannianVolumeForm_of_apply_orthonormal o x _ b hb ?_
  rw [mpullback_apply]
  have hfn : (fun i ↦ mfderiv I J f x (b i)) = (b.map e : Fin m → TangentSpace J (f x)) := by
    funext i
    rw [← he, OrthonormalBasis.map_apply]
  rw [hfn]
  exact riemannianVolumeForm_apply_orthonormal o' (f x) (b.map e) hbe

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace (M := M) I)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace (M := N) J)] in
/-- Pullback along an orientation-preserving local Riemannian isometry commutes with the rough
Hodge star. -/
theorem mpullback_roughForm_hodgeStar (hf : IsLocalRiemannianIsometry I J f) {m k l : ℕ}
    (hkl : k + l = m) {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)}
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) (α : RoughForm J N ℝ k) :
    mpullback I J f (RoughForm.hodgeStar o' hkl α) =
      RoughForm.hodgeStar o hkl (mpullback I J f α) := by
  funext x
  let _ := o.fact_finrank_tangentSpace x
  let _ := o'.fact_finrank_tangentSpace (f x)
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  have heC : (e.toContinuousLinearEquiv : TangentSpace I x →L[ℝ] TangentSpace J (f x)) =
      mfderiv I J f x := ContinuousLinearMap.ext he
  have heI : e.toLinearIsometry.toContinuousLinearMap = mfderiv I J f x :=
    ContinuousLinearMap.ext he
  have hor : _root_.Orientation.map (Fin m) e.toLinearEquiv (o.orientationAt x) =
      o'.orientationAt (f x) :=
    (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o' f x
      e.toContinuousLinearEquiv heC).mp (ho x)
  rw [mpullback_eq_compCLM, RoughForm.hodgeStar_apply, RoughForm.hodgeStar_apply,
    mpullback_eq_compCLM, ← heI]
  have h := formHodgeStar_comp_linearIsometryEquiv (o.orientationAt x) e
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
    (hkl.trans (o'.fact_finrank_tangentSpace (f x)).out.symm) (α (f x))
  rw [hor] at h
  exact h

/-- Pullback along an orientation-preserving local Riemannian isometry commutes with the smooth
Hodge star. -/
theorem mpullback_hodgeStar (hf : IsLocalRiemannianIsometry I J f) {m k l : ℕ}
    (hkl : k + l = m) {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)}
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback f hf.contMDiff (SmoothForm.hodgeStar o' hkl α) =
      SmoothForm.hodgeStar o hkl (SmoothForm.mpullback f hf.contMDiff α) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_hodgeStar, SmoothForm.coe_hodgeStar,
    SmoothForm.coe_mpullback]
  exact mpullback_roughForm_hodgeStar hf hkl ho α.1

/-- Pullback along an orientation-preserving local Riemannian isometry commutes with the
codifferential. -/
theorem mpullback_codifferential (hf : IsLocalRiemannianIsometry I J f) {m k l : ℕ}
    (hkl : k + 1 + l = m) {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)}
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) (α : SmoothForm J N ℝ (k + 1)) :
    SmoothForm.mpullback f hf.contMDiff (SmoothForm.codifferential o' hkl α) =
      SmoothForm.codifferential o hkl (SmoothForm.mpullback f hf.contMDiff α) := by
  have hlk : l + 1 + k = m := by omega
  rw [SmoothForm.codifferential_apply o' hkl hlk, SmoothForm.codifferential_apply o hkl hlk,
    map_smul, mpullback_hodgeStar hf hlk ho, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_hodgeStar hf hkl ho]

/-- Pullback along an orientation-preserving local Riemannian isometry commutes with the Hodge
Laplacian. -/
theorem mpullback_hodgeLaplacian (hf : IsLocalRiemannianIsometry I J f) {m k l : ℕ}
    (hkl : k + l = m) {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)}
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) (α : SmoothForm J N ℝ k) :
    SmoothForm.mpullback f hf.contMDiff (SmoothForm.hodgeLaplacian o' hkl α) =
      SmoothForm.hodgeLaplacian o hkl (SmoothForm.mpullback f hf.contMDiff α) := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp [SmoothForm.hodgeLaplacian_zero_zero]
  · have hkl' : 0 + 1 + l = m := by omega
    rw [SmoothForm.hodgeLaplacian_zero_add_one o' hkl hkl',
      SmoothForm.hodgeLaplacian_zero_add_one o hkl hkl',
      mpullback_codifferential hf hkl' ho, ← SmoothForm.mextDerivₗ_mpullback]
  · rw [SmoothForm.hodgeLaplacian_add_one_zero, SmoothForm.hodgeLaplacian_add_one_zero,
      ← SmoothForm.mextDerivₗ_mpullback, mpullback_codifferential hf hkl ho]
  · have hkl' : k + 1 + 1 + l = m := by omega
    rw [SmoothForm.hodgeLaplacian_add_one_add_one o' hkl hkl',
      SmoothForm.hodgeLaplacian_add_one_add_one o hkl hkl', map_add,
      mpullback_codifferential hf hkl' ho, ← SmoothForm.mextDerivₗ_mpullback,
      ← SmoothForm.mextDerivₗ_mpullback, mpullback_codifferential hf hkl ho]

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace (M := M) I)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace (M := N) J)] in
/-- Pullback of `⟨α, β⟩ vol` along an orientation-preserving local Riemannian isometry. -/
theorem mpullback_inner_smul_riemannianVolumeForm (hf : IsLocalRiemannianIsometry I J f)
    {m k : ℕ} (hm : 0 < m) {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)}
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) (α β : RoughForm J N ℝ k) :
    mpullback I J f
      (fun y ↦ alternatingFormInner (TangentSpace J y) k (α y) (β y) •
        riemannianVolumeForm o' y) =
    fun x ↦ alternatingFormInner (TangentSpace I x) k
        (mpullback I J f α x) (mpullback I J f β x) •
      riemannianVolumeForm o x := by
  funext x
  ext v
  rw [mpullback_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, smul_eq_mul, alternatingFormInner_mpullback hf α β x]
  congr 1
  have hvol := congrFun (mpullback_riemannianVolumeForm hf hm ho) x
  simpa [mpullback_apply] using congrFun (congrArg DFunLike.coe hvol) v

end LocalIsometryNaturality

/-! ### Section 2: Global Oriented Coordinate Charts and Pullback/Pushforward -/

/-- A global orientation-preserving coordinate ball centered at `p : M`: an open embedding and
smooth local diffeomorphism `e : Euc m → M` with `e 0 = p` preserving orientations everywhere. -/
structure HodgeChart {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold (𝓡 m) ∞ M] (o : Manifold.Orientation (𝓡 m) M (Fin m)) (p : M) where
  /-- The smooth orientation-preserving coordinate embedding `Euc m → M`. -/
  e : Euc m → M
  e_zero : e 0 = p
  openEmbedding : IsOpenEmbedding e
  localDiffeo : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ e
  orientPres : ∀ x : Euc m, (stdOrientation m).IsOrientationPreservingAt o e x

/-- Every point of a positive-dimensional oriented smooth manifold modelled on `Euc m` is the
center of a `HodgeChart`. -/
theorem exists_hodgeChart {m : ℕ} (hm : 0 < m) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    (o : Manifold.Orientation (𝓡 m) M (Fin m)) (p : M) :
    Nonempty (HodgeChart o p) := by
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have _ : Nontrivial (Euc m) := inferInstance
  obtain ⟨e, he0, he, hde, hor⟩ :=
    Manifold.Orientation.exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt
      (stdOrientation m) o p
  exact ⟨⟨e, he0, he, hde, hor⟩⟩

namespace HodgeChart

section SmoothChart

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
  (c : HodgeChart o p)

/-- The chart viewed as a global partial diffeomorphism from `Euc m` to `M`. -/
def partialDiffeo : PartialDiffeomorph (𝓡 m) (𝓡 m) (Euc m) M ∞ :=
  (c.localDiffeo.isLocalDiffeomorphOn Set.univ).partialDiffeomorphOfInjOn isOpen_univ
    c.openEmbedding.injective.injOn

@[simp]
theorem partialDiffeo_source : c.partialDiffeo.source = Set.univ :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _

@[simp]
theorem partialDiffeo_target : c.partialDiffeo.target = Set.range c.e := by
  rw [partialDiffeo, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, Set.image_univ]

@[simp]
theorem coe_partialDiffeo : ⇑c.partialDiffeo = c.e :=
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _

/-- The open subset `range c.e` of `M`. -/
def openRange : Opens M :=
  ⟨c.partialDiffeo.target, c.partialDiffeo.open_target⟩

@[simp]
theorem coe_openRange : (c.openRange : Set M) = Set.range c.e :=
  c.partialDiffeo_target

/-- The smooth diffeomorphism `Euc m ≃ₘ^∞ c.openRange` induced by `c.e`. -/
def diffeoRange : Euc m ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ c.openRange :=
  (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞)
    ⟨c.partialDiffeo.source, c.partialDiffeo.open_source⟩
    (SetLike.coe_injective (by simp [partialDiffeo_source]))).symm.trans
    c.partialDiffeo.toDiffeomorphSourceTarget

@[simp]
theorem diffeoRange_apply_val (x : Euc m) : (c.diffeoRange x : M) = c.e x := by
  change (c.partialDiffeo.toDiffeomorphSourceTarget
    ((Diffeomorph.ofTop (I := 𝓡 m) (n := ∞)
      ⟨c.partialDiffeo.source, c.partialDiffeo.open_source⟩
      (SetLike.coe_injective (by simp [partialDiffeo_source]))).symm x) : M) = c.e x
  rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe,
    Diffeomorph.coe_ofTop_symm_apply, coe_partialDiffeo]

theorem e_diffeoRange_symm (y : c.openRange) : c.e (c.diffeoRange.symm y) = y.1 := by
  have h := congrArg Subtype.val (c.diffeoRange.apply_symm_apply y)
  simpa only [diffeoRange_apply_val] using h

/-- Pullback of smooth `k`-forms from `M` to `Euc m` along `c.e`. -/
def pullForm (k : ℕ) :
    SmoothForm (𝓡 m) M ℝ k →ₗ[ℝ] SmoothForm (𝓡 m) (Euc m) ℝ k :=
  SmoothForm.mpullback c.e c.localDiffeo.contMDiff

@[simp]
theorem coe_pullForm (k : ℕ) (α : SmoothForm (𝓡 m) M ℝ k) :
    (c.pullForm k α).1 = mpullback (𝓡 m) (𝓡 m) c.e α.1 :=
  SmoothForm.coe_mpullback c.e c.localDiffeo.contMDiff α

/-- Coordinate functions `α_I(x)` of a smooth `k`-form `α` on `M` in the chart `c`. -/
def coord {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (x : Euc m) : ℝ :=
  tangentFormCoord ((c.pullForm k α).1 x) I

/-- Specification of `HodgeChart.coord` in terms of `pullForm` and `tangentFormCoord`. -/
theorem coord_eq {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (x : Euc m) :
    c.coord α I x = tangentFormCoord ((c.pullForm k α).1 x) I := by rfl

theorem contDiff_coord {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) :
    ContDiff ℝ ∞ (c.coord α I) :=
  contDiff_tangentFormCoord (c.pullForm k α) I

theorem coord_add {k : ℕ} (α β : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (x : Euc m) :
    c.coord (α + β) I x = c.coord α I x + c.coord β I x := by
  simp only [coord, map_add, Submodule.coe_add, Pi.add_apply, tangentFormCoord_add]

theorem coord_smul {k : ℕ} (r : ℝ) (α : SmoothForm (𝓡 m) M ℝ k)
    (I : MultiIdx m k) (x : Euc m) :
    c.coord (r • α) I x = r * c.coord α I x := by
  simp only [coord, map_smul, SetLike.val_smul, Pi.smul_apply, tangentFormCoord_smul]

theorem coord_funSMul {k : ℕ} (f : C^∞⟮𝓡 m, M; ℝ⟯) (α : SmoothForm (𝓡 m) M ℝ k)
    (I : MultiIdx m k) (x : Euc m) :
    c.coord (SmoothForm.funSMulₗ f α) I x = f (c.e x) * c.coord α I x := by
  simp only [coord, coe_pullForm]
  have hpt : mpullback (𝓡 m) (𝓡 m) c.e (SmoothForm.funSMulₗ f α).1 x =
      f (c.e x) • mpullback (𝓡 m) (𝓡 m) c.e α.1 x := by
    ext v
    simp [mpullback_apply]
  rw [hpt, tangentFormCoord_smul]

theorem tsupport_pullForm_subset {k : ℕ} (α : SmoothForm (𝓡 m) M ℝ k) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k α).1 ⊆
      c.e ⁻¹' _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 := by
  rw [coe_pullForm]
  exact RoughForm.tsupport_mpullback_subset_preimage c.localDiffeo.contMDiff.continuous α.1

/-- Change of variables for integrating a compactly supported continuous top form supported in
`range c.e`. -/
theorem integralTopForm_eq_mpullback {φ : RoughForm (𝓡 m) M ℝ m}
    (hφ : IsSmoothForm (𝓡 m) 0 φ)
    (hφc : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ) φ))
    (hφr : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ) φ ⊆ Set.range c.e) :
    integralTopForm o φ =
      integralTopForm (stdOrientation m) (mpullback (𝓡 m) (𝓡 m) c.e φ) := by
  have hint : IntegrableTopForm φ :=
    hφ.integrableTopForm hφc (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let pH := c.partialDiffeo.toOpenPartialHomeomorph
  have heq := pH.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt
    (f := c.e) (o := stdOrientation m) (o' := o)
    (fun x _ ↦ by
      rw [c.partialDiffeo.toFun'_toOpenPartialHomeomorph, coe_partialDiffeo])
    (fun x _ ↦ c.orientPres x)
    hint
    (by rwa [c.partialDiffeo.toOpenPartialHomeomorph_target, partialDiffeo_target])
    (by
      rw [c.partialDiffeo.toOpenPartialHomeomorph_source, partialDiffeo_source]
      exact subset_univ _)
    (fun _ _ ↦ rfl)
  exact heq.symm

section Pushforward

variable [T2Space M]

/-- Pushforward (extension by zero) of a compactly supported smooth `k`-form on `Euc m` to `M`. -/
def pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1)) :
    SmoothForm (𝓡 m) M ℝ k :=
  let βU : compactlySupportedForms (𝓡 m) c.openRange k :=
    ⟨SmoothForm.mpullback c.diffeoRange.symm c.diffeoRange.symm.contMDiff β,
      (mem_compactlySupportedForms (𝓡 m)).mpr <| by
        rw [SmoothForm.coe_mpullback]
        exact RoughForm.isCompact_tsupport_mpullback
          c.diffeoRange.symm.toHomeomorph.isProperMap hβ⟩
  let βTop : SmoothForm (𝓡 m) (⊤ : Opens M) ℝ k :=
    (compactlySupportedForms.extendByZero (I := 𝓡 m) (le_top : c.openRange ≤ ⊤) k βU).1
  SmoothForm.mpullback (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) (⊤ : Opens M) rfl).symm
    (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) (⊤ : Opens M) rfl).symm.contMDiff βTop

private theorem coe_pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1)) :
    (c.pushForm β hβ).1 =
      mpullback (𝓡 m) (𝓡 m)
        (Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) (⊤ : Opens M) rfl).symm
        (RoughForm.extendByZero (⊤ : Opens M)
          (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.1)) := by
  dsimp only [pushForm]
  rw [SmoothForm.coe_mpullback, compactlySupportedForms.coe_extendByZero, SmoothForm.coe_mpullback]

/-- Pulling back a pushed-forward form along `c.e` recovers the original form on `Euc m`. -/
@[simp]
theorem pullForm_pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1)) :
    c.pullForm k (c.pushForm β hβ) = β := by
  apply Subtype.ext
  rw [coe_pullForm, c.coe_pushForm]
  let ΦTop : (⊤ : Opens M) ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M :=
    Diffeomorph.ofTop (⊤ : Opens M) rfl
  let incl : c.openRange → (⊤ : Opens M) := Opens.inclusion le_top
  have hcomp : (ΦTop.symm : M → (⊤ : Opens M)) ∘ c.e = incl ∘ c.diffeoRange := by
    funext x
    apply Subtype.ext
    simp [ΦTop, incl, Diffeomorph.coe_ofTop_symm_apply, diffeoRange_apply_val]
  rw [← mpullback_comp (c.localDiffeo.contMDiff.mdifferentiable (by simp))
    (ΦTop.symm.contMDiff.mdifferentiable (by simp)), hcomp,
    mpullback_comp (c.diffeoRange.contMDiff.mdifferentiable (by simp))
      ((contMDiff_inclusion (n := ∞) le_top).mdifferentiable (by simp)),
    RoughForm.mpullback_inclusion_extendByZero,
    ← mpullback_comp (c.diffeoRange.contMDiff.mdifferentiable (by simp))
      (c.diffeoRange.symm.contMDiff.mdifferentiable (by simp))]
  have hid : (c.diffeoRange.symm : c.openRange → Euc m) ∘ c.diffeoRange = id :=
    funext c.diffeoRange.symm_apply_apply
  rw [hid, mpullback_id]

/-- The support of a pushed-forward form lies in `c.e '' tsupport β`. -/
theorem tsupport_pushForm_subset {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1)) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pushForm β hβ).1 ⊆
      c.e '' _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1 := by
  rw [c.coe_pushForm]
  let ΦTop : (⊤ : Opens M) ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M :=
    Diffeomorph.ofTop (⊤ : Opens M) rfl
  have h1 : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
        (mpullback (𝓡 m) (𝓡 m) ΦTop.symm
          (RoughForm.extendByZero (⊤ : Opens M)
            (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.1))) ⊆
      ΦTop.symm ⁻¹' _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
        (RoughForm.extendByZero (⊤ : Opens M)
          (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.1)) :=
    RoughForm.tsupport_mpullback_subset_preimage ΦTop.symm.continuous _
  have hβU : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
      (mpullback (𝓡 m) (𝓡 m) c.diffeoRange.symm β.1)) :=
    RoughForm.isCompact_tsupport_mpullback c.diffeoRange.symm.toHomeomorph.isProperMap hβ
  have h2 := RoughForm.tsupport_extendByZero_subset (I := 𝓡 m) (M := M)
    (U := c.openRange) (W := (⊤ : Opens M)) (le_top : c.openRange ≤ ⊤) hβU
  have h3 := RoughForm.tsupport_mpullback_subset_preimage (I := 𝓡 m) (I' := 𝓡 m)
    c.diffeoRange.symm.continuous β.1
  intro y hy
  have hy2 := h2 (h1 hy)
  obtain ⟨u, hu, heq⟩ := hy2
  refine ⟨c.diffeoRange.symm u, h3 hu, ?_⟩
  have hval : (u : M) = y := by
    have := congrArg Subtype.val heq
    simpa [ΦTop] using this
  rw [c.e_diffeoRange_symm, hval]

theorem isCompact_tsupport_pushForm {k : ℕ} (β : SmoothForm (𝓡 m) (Euc m) ℝ k)
    (hβ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1)) :
    IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pushForm β hβ).1) :=
  (hβ.image c.localDiffeo.contMDiff.continuous).of_isClosed_subset
    (isClosed_tsupport _) (c.tsupport_pushForm_subset β hβ)

private theorem isCompact_tsupport_ofFunction (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) :
    IsCompact (_root_.tsupport (α := Euc m [⋀^Fin 0]→L[ℝ] ℝ)
      (SmoothForm.ofFunction (I := 𝓡 m) χ).1) := by
  refine hχ.isCompact.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx ?_) (isClosed_tsupport _)
  rw [SmoothForm.coe_ofFunction]
  ext v
  simp [RoughForm.ofFunction_apply, h0]
  rfl

/-- Pushforward (extension by zero) of a compactly supported smooth scalar function on `Euc m` to
a smooth scalar function on `M`. -/
def pushFun (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (hχ : HasCompactSupport (χ : Euc m → ℝ)) :
    C^∞⟮𝓡 m, M; ℝ⟯ :=
  let η := c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ)
    (isCompact_tsupport_ofFunction χ hχ)
  ⟨fun y ↦ η.1 y 0, by
    have heq : η.1 = RoughForm.ofFunction (𝓡 m) (fun y ↦ η.1 y 0) := by
      funext y
      ext v
      rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]
    have hsm := η.isSmoothForm
    rw [heq] at hsm
    exact (isSmoothForm_ofFunction_iff (I := 𝓡 m)).mp hsm⟩

@[simp]
theorem pushFun_apply_e (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) (x : Euc m) :
    c.pushFun χ hχ (c.e x) = χ x := by
  have h0 := isCompact_tsupport_ofFunction χ hχ
  have hpull := congrFun (congrArg Subtype.val
    (c.pullForm_pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0)) x
  have hev := congrFun (congrArg DFunLike.coe hpull) 0
  have hfun :
      (fun i : Fin 0 ↦
        mfderiv (𝓡 m) (𝓡 m) c.e x ((0 : Fin 0 → TangentSpace (𝓡 m) x) i)) =
      (0 : Fin 0 → TangentSpace (𝓡 m) (c.e x)) := Subsingleton.elim _ _
  rw [coe_pullForm, mpullback_apply, hfun, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply] at hev
  exact hev

theorem tsupport_pushFun_subset (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) :
    tsupport (c.pushFun χ hχ : M → ℝ) ⊆ c.e '' tsupport (χ : Euc m → ℝ) := by
  have h0 := isCompact_tsupport_ofFunction χ hχ
  have hsub1 : tsupport (c.pushFun χ hχ : M → ℝ) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin 0]→L[ℝ] ℝ)
        (c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0).1 :=
    closure_minimal
      (fun y hy ↦ subset_closure fun hzero ↦ hy (by
        change (c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0).1 y 0 = 0
        have hzero' : (c.pushForm (SmoothForm.ofFunction (I := 𝓡 m) χ) h0).1 y = 0 := hzero
        rw [hzero']
        rfl))
      (isClosed_tsupport _)
  have hsub2 : _root_.tsupport (α := Euc m [⋀^Fin 0]→L[ℝ] ℝ)
      (SmoothForm.ofFunction (I := 𝓡 m) χ).1 ⊆ tsupport (χ : Euc m → ℝ) :=
    closure_minimal
      (fun x hx ↦ subset_closure fun hzero ↦ hx (by
        rw [SmoothForm.coe_ofFunction]
        ext v
        simp [RoughForm.ofFunction_apply, hzero]
        rfl))
      (isClosed_tsupport _)
  exact hsub1.trans ((c.tsupport_pushForm_subset _ h0).trans (image_mono hsub2))

theorem pushFun_apply_of_notMem_range (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ)) {y : M} (hy : y ∉ Set.range c.e) :
    c.pushFun χ hχ y = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  exact hy ((image_subset_range _ _) (c.tsupport_pushFun_subset χ hχ hmem))

theorem pushFun_mem_Icc (χ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hχ : HasCompactSupport (χ : Euc m → ℝ))
    (hbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (y : M) :
    0 ≤ c.pushFun χ hχ y ∧ c.pushFun χ hχ y ≤ 1 := by
  by_cases hy : y ∈ Set.range c.e
  · obtain ⟨x, rfl⟩ := hy
    rw [c.pushFun_apply_e χ hχ x]
    exact hbound x
  · rw [c.pushFun_apply_of_notMem_range χ hχ hy]
    exact ⟨le_rfl, zero_le_one⟩

end Pushforward

end SmoothChart

/-! ### Section 3: Pulled-Back Metric, Gårding Inequality, and Divergence-Form Testing on `M` -/

section MetricChart

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M} (c : HodgeChart o p)

/-- The smooth Riemannian metric on `Euc m` pulled back from `M` along `c.e`. -/
def metric : ContMDiffRiemannianMetric (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 m) (n := ∞) (F := Euc m) (V := TangentSpace (M := M) (𝓡 m))).pullback
    c.e (by simpa using c.localDiffeo.contMDiff)
    (fun x ↦ (c.localDiffeo.isInvertible_mfderiv (by simp) x).injective)

@[instance_reducible]
private def chartRiemBundle : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) :=
  ⟨c.metric.toRiemannianMetric⟩

private theorem isLocalRiemannianIsometry_e :
    let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
    IsLocalRiemannianIsometry (𝓡 m) (𝓡 m) c.e := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact
    { contMDiff := c.localDiffeo.contMDiff
      isInvertible_mfderiv := c.localDiffeo.isInvertible_mfderiv (by simp)
      inner_mfderiv := fun x v w ↦ by
        change _ = c.metric.inner x v w
        rw [metric, ContMDiffRiemannianMetric.pullback_inner,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        rfl }

/-- Inverse metric matrix `g^{pq}(x)` in the chart `c`. -/
def gInv (x : Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  HodgeLocal.gInv x

/-- First-order coupling coefficient `B^I_{Jq}(x)` of `Δ` in the chart `c`. -/
def coeffB {k l : ℕ} (hkl : k + l = m) (x : Euc m) (I J : MultiIdx m k) (q : Fin m) : ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  HodgeLocal.hodgeCoeffB hkl x I J q

/-- Zeroth-order coupling coefficient `C^I_J(x)` of `Δ` in the chart `c`. -/
def coeffC {k l : ℕ} (hkl : k + l = m) (x : Euc m) (I J : MultiIdx m k) : ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  HodgeLocal.hodgeCoeffC hkl x I J

/-- Weighted form Gram matrix `H_{IJ}(x) = √(det g(x)) G^{IJ}(x)` in the chart `c`. -/
def formWeight (k : ℕ) (x : Euc m) : Matrix (MultiIdx m k) (MultiIdx m k) ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  HodgeLocal.formWeight k x

/-- Riemannian volume density `√(det g(x))` in the chart `c`. -/
def volDensity (x : Euc m) : ℝ :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  HodgeLocal.gVolDensity x

theorem gInv_isSymm (x : Euc m) : (c.gInv x).IsSymm := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.gInv_isSymm x

theorem gInv_posDef (x : Euc m) : (c.gInv x).PosDef := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.gInv_posDef x

theorem contDiff_gInv (p q : Fin m) : ContDiff ℝ ∞ (fun x ↦ c.gInv x p q) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_gInv p q

theorem contDiff_coeffB {k l : ℕ} (hkl : k + l = m) (I J : MultiIdx m k) (q : Fin m) :
    ContDiff ℝ ∞ (fun x ↦ c.coeffB hkl x I J q) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_hodgeCoeffB hkl I J q

theorem contDiff_coeffC {k l : ℕ} (hkl : k + l = m) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x ↦ c.coeffC hkl x I J) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_hodgeCoeffC hkl I J

theorem formWeight_isSymm (k : ℕ) (x : Euc m) : (c.formWeight k x).IsSymm := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.formWeight_isSymm k x

theorem formWeight_posDef (k : ℕ) (x : Euc m) : (c.formWeight k x).PosDef := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  exact HodgeLocal.formWeight_posDef k x

theorem contDiff_formWeight (k : ℕ) (I J : MultiIdx m k) :
    ContDiff ℝ ∞ (fun x ↦ c.formWeight k x I J) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact HodgeLocal.contDiff_formWeight k I J

theorem exists_formWeight_bounds (k : ℕ) {K : Set (Euc m)} (hK : IsCompact K) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x ∈ K, ∀ v : MultiIdx m k → ℝ,
      c₁ * ∑ I : MultiIdx m k, (v I) ^ 2 ≤
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, c.formWeight k x I J * v I * v J ∧
      ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, c.formWeight k x I J * v I * v J ≤
        c₂ * ∑ I : MultiIdx m k, (v I) ^ 2 := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_forall_posDef_quadratic_bound hK
    (A := fun x ↦ c.formWeight k x)
    (fun I J ↦ (c.contDiff_formWeight k I J).continuous)
    (fun x ↦ c.formWeight_posDef k x)
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_forall_abs_le hK
    (ι := MultiIdx m k × MultiIdx m k)
    (f := fun p x ↦ c.formWeight k x p.1 p.2)
    (fun p ↦ (c.contDiff_formWeight k p.1 p.2).continuous)
  let N : ℝ := Fintype.card (MultiIdx m k)
  refine ⟨c₁, hc₁, N * M + 1, by positivity, fun x hx v ↦ ⟨hlow x hx v, ?_⟩⟩
  calc ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, c.formWeight k x I J * v I * v J
      ≤ ∑ I : MultiIdx m k, ∑ J : MultiIdx m k, M * ((v I) ^ 2 + (v J) ^ 2) / 2 := by
        refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J _ ↦ ?_
        have hab : |v I * v J| ≤ ((v I) ^ 2 + (v J) ^ 2) / 2 := by
          rw [abs_mul, ← sq_abs (v I), ← sq_abs (v J)]
          nlinarith [sq_nonneg (|v I| - |v J|)]
        calc c.formWeight k x I J * v I * v J
            ≤ |c.formWeight k x I J * (v I * v J)| := by rw [← mul_assoc]; exact le_abs_self _
          _ = |c.formWeight k x I J| * |v I * v J| := abs_mul _ _
          _ ≤ M * (((v I) ^ 2 + (v J) ^ 2) / 2) :=
              mul_le_mul (hM (I, J) x hx) hab (abs_nonneg _) hM0
          _ = M * ((v I) ^ 2 + (v J) ^ 2) / 2 := by ring
    _ = N * M * ∑ I : MultiIdx m k, (v I) ^ 2 := by
        have hsp (I J : MultiIdx m k) :
            M * ((v I) ^ 2 + (v J) ^ 2) / 2 = (M / 2) * (v I) ^ 2 + (M / 2) * (v J) ^ 2 := by
          ring
        simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ (N * M + 1) * ∑ I : MultiIdx m k, (v I) ^ 2 := by
        have hnn : 0 ≤ ∑ I : MultiIdx m k, (v I) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith

section MetricChartPush

variable [T2Space M]

/-- Pushed-forward inverse-weight test form on `M` associated to multi-index `I` and compactly
supported smooth scalar function `φ` on `Euc m`. -/
def testForm {k : ℕ} (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) : SmoothForm (𝓡 m) M ℝ k :=
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  c.pushForm
    (HodgeLocal.invWeightTestForm k I φ)
    (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp)

theorem tsupport_testForm_subset {k : ℕ} (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).1 ⊆
      c.e '' tsupport (φ : Euc m → ℝ) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact (c.tsupport_pushForm_subset (HodgeLocal.invWeightTestForm k I φ)
      (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp)).trans
    (image_mono (HodgeLocal.tsupport_invWeightTestForm_subset k I φ))

theorem isCompact_tsupport_testForm {k : ℕ} (I : MultiIdx m k)
    (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯) (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
      (c.testForm I φ hsupp).1) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  exact c.isCompact_tsupport_pushForm (HodgeLocal.invWeightTestForm k I φ)
    (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp)

omit [T2Space M] in
/-- Expressing the global `L²` pairing on `M` in chart coordinates when one factor has compact
support inside `range c.e`. -/
theorem integral_inner_eq_integral_formWeight (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (α β : SmoothForm (𝓡 m) M ℝ k)
    (hsupp :
      (IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1) ∧
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 ⊆ Set.range c.e) ∨
      (IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1) ∧
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1 ⊆ Set.range c.e)) :
    integralTopForm o (fun y ↦
        alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
          riemannianVolumeForm o y) =
    ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
      c.formWeight k x I J * c.coord α I x * c.coord β J x := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  have hsm0 : IsSmoothForm (𝓡 m) 0
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
        riemannianVolumeForm o y) :=
    (SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl α β).of_le bot_le
  have hsubL : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
        riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : α.1 y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
        riemannianVolumeForm o y = 0
      rw [h0', LinearMap.map_zero₂, zero_smul])) (isClosed_tsupport _)
  have hsubR : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
        riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) β.1 :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : β.1 y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
        riemannianVolumeForm o y = 0
      rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
  have hφcr :
      IsCompact (_root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
          riemannianVolumeForm o y)) ∧
      _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (β.1 y) •
          riemannianVolumeForm o y) ⊆ Set.range c.e := by
    rcases hsupp with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsubL, hsubL.trans hr⟩
    · exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsubR, hsubR.trans hr⟩
  rw [c.integralTopForm_eq_mpullback hsm0 hφcr.1 hφcr.2,
    mpullback_inner_smul_riemannianVolumeForm c.isLocalRiemannianIsometry_e hm c.orientPres]
  have hcs : HasCompactSupport (fun x : Euc m ↦
      alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((c.pullForm k α).1 x) ((c.pullForm k β).1 x)) := by
    rcases hsupp with ⟨hc, hr⟩ | ⟨hc, hr⟩
    · have hcE :
          IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k α).1) :=
        ((c.openEmbedding.isCompact_preimage_iff hr).mpr hc).of_isClosed_subset
          (isClosed_tsupport _) (c.tsupport_pullForm_subset α)
      exact hasCompactSupport_inner_left (c.pullForm k α) (c.pullForm k β) hcE
    · have hcE :
          IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k β).1) :=
        ((c.openEmbedding.isCompact_preimage_iff hr).mpr hc).of_isClosed_subset
          (isClosed_tsupport _) (c.tsupport_pullForm_subset β)
      exact hasCompactSupport_inner_right (c.pullForm k α) (c.pullForm k β) hcE
  rw [← c.coe_pullForm k α, ← c.coe_pullForm k β]
  exact integralTopForm_inner_eq_integral_formWeight (c.pullForm k α) (c.pullForm k β) hcs

omit [T2Space M] in
/-- **Local Gårding inequality on `M`** in the coordinate chart `c`: for every compact
`K ⊆ Euc m`, there exist `c₀ > 0` and `C ≥ 0` bounding the coordinate gradient `L²` norm by
`∫_M ⟨Δ α, α⟩ vol + C ∫_M ⟨α, α⟩ vol` for forms supported in `c.e '' K`. -/
theorem garding_compactSupport (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    {K : Set (Euc m)} (hK : IsCompact K) :
    ∃ c₀ > 0, ∃ C ≥ 0, ∀ α : SmoothForm (𝓡 m) M ℝ k,
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 ⊆ c.e '' K →
      c₀ * ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ p : Fin m,
          (fderiv ℝ (c.coord α I) x (stdBasis m p)) ^ 2 ≤
        integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
            ((SmoothForm.hodgeLaplacian o hkl α).1 y) (α.1 y) •
          riemannianVolumeForm o y) +
        C * integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
            (α.1 y) (α.1 y) •
          riemannianVolumeForm o y) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  obtain ⟨c₀, hc₀, C, hC, hG⟩ := HodgeLocal.garding_compactSupport hm hkl hK
  refine ⟨c₀, hc₀, C, hC, fun α hαK ↦ ?_⟩
  have hαc : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1) :=
    (hK.image c.localDiffeo.contMDiff.continuous).of_isClosed_subset (isClosed_tsupport _) hαK
  have hαr : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 ⊆ Set.range c.e :=
    hαK.trans (image_subset_range _ _)
  have hpullK :
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.pullForm k α).1 ⊆ K := by
    intro x hx
    have hmem := hαK (c.tsupport_pullForm_subset α hx)
    obtain ⟨z, hzK, hzeq⟩ := hmem
    rwa [c.openEmbedding.injective hzeq] at hzK
  have hΔpull : c.pullForm k (SmoothForm.hodgeLaplacian o hkl α) =
      SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α) :=
    mpullback_hodgeLaplacian c.isLocalRiemannianIsometry_e hkl c.orientPres α
  have hI1 : integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).1 y) (α.1 y) • riemannianVolumeForm o y) =
      integralTopForm (stdOrientation m)
        (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α)).1 x)
          ((c.pullForm k α).1 x) • riemannianVolumeForm (stdOrientation m) x) := by
    have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
          ((SmoothForm.hodgeLaplacian o hkl α).1 y) (α.1 y) • riemannianVolumeForm o y) ⊆
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 :=
      closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
        have h0' : α.1 y = 0 := h0
        change alternatingFormInner (TangentSpace (𝓡 m) y) k
          ((SmoothForm.hodgeLaplacian o hkl α).1 y) (α.1 y) • riemannianVolumeForm o y = 0
        rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
    rw [c.integralTopForm_eq_mpullback
      ((SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl _ α).of_le bot_le)
      (hαc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hαr),
      mpullback_inner_smul_riemannianVolumeForm c.isLocalRiemannianIsometry_e hm c.orientPres]
    have hΔval : mpullback (𝓡 m) (𝓡 m) c.e (SmoothForm.hodgeLaplacian o hkl α).1 =
        (SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α)).1 := by
      rw [← c.coe_pullForm k (SmoothForm.hodgeLaplacian o hkl α), hΔpull]
    rw [hΔval, ← c.coe_pullForm k α]
  have hI2 : integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.1 y) (α.1 y) • riemannianVolumeForm o y) =
      integralTopForm (stdOrientation m)
        (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((c.pullForm k α).1 x) ((c.pullForm k α).1 x) •
          riemannianVolumeForm (stdOrientation m) x) := by
    have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
        (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
          (α.1 y) (α.1 y) • riemannianVolumeForm o y) ⊆
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) α.1 :=
      closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
        have h0' : α.1 y = 0 := h0
        change alternatingFormInner (TangentSpace (𝓡 m) y) k (α.1 y) (α.1 y) •
          riemannianVolumeForm o y = 0
        rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
    rw [c.integralTopForm_eq_mpullback
      ((SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl α α).of_le bot_le)
      (hαc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hαr),
      mpullback_inner_smul_riemannianVolumeForm c.isLocalRiemannianIsometry_e hm c.orientPres,
      ← c.coe_pullForm k α]
  rw [hI1, hI2]
  exact hG (c.pullForm k α) hpullK

/-- Testing any smooth `k`-form `α` on `M` against `c.testForm I φ hsupp` extracts
`∫ c.coord α I x * φ x`. -/
theorem integral_inner_testForm (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.1 y) ((c.testForm I φ hsupp).1 y) • riemannianVolumeForm o y) =
    ∫ x : Euc m, c.coord α I x * φ x := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  have hβc := c.isCompact_tsupport_testForm I φ hsupp
  have hβr : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).1 ⊆
      Set.range c.e := (c.tsupport_testForm_subset I φ hsupp).trans (image_subset_range _ _)
  have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.1 y) ((c.testForm I φ hsupp).1 y) • riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).1 :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : (c.testForm I φ hsupp).1 y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.1 y) ((c.testForm I φ hsupp).1 y) • riemannianVolumeForm o y = 0
      rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
  rw [c.integralTopForm_eq_mpullback
    ((SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl α _).of_le bot_le)
    (hβc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hβr),
    mpullback_inner_smul_riemannianVolumeForm c.isLocalRiemannianIsometry_e hm c.orientPres]
  have hpull_test : mpullback (𝓡 m) (𝓡 m) c.e (c.testForm I φ hsupp).1 =
      (HodgeLocal.invWeightTestForm k I φ).1 := by
    rw [← c.coe_pullForm k (c.testForm I φ hsupp)]
    exact congrArg Subtype.val (c.pullForm_pushForm (HodgeLocal.invWeightTestForm k I φ)
      (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp))
  rw [hpull_test, ← c.coe_pullForm k α]
  exact integralTopForm_inner_invWeightTestForm (c.pullForm k α) I φ hsupp

/-- **Scalar divergence-form weak identity on `M`**: testing `Δ α` against `c.testForm I φ hsupp`
yields the weak form of `-∂_p(g^{pq} ∂_q (c.coord α I))` plus smooth lower-order terms. -/
theorem integral_inner_hodgeLaplacian_testForm (hm : 0 < m) {k l : ℕ} (hkl : k + l = m)
    (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (φ : C^∞⟮𝓡 m, Euc m; ℝ⟯)
    (hsupp : HasCompactSupport (φ : Euc m → ℝ)) :
    integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).1 y) ((c.testForm I φ hsupp).1 y) •
        riemannianVolumeForm o y) =
    ∫ x : Euc m,
      ((∑ p : Fin m, ∑ q : Fin m,
        c.gInv x p q * fderiv ℝ (c.coord α I) x (stdBasis m q) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m p)) +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) +
       ∑ J : MultiIdx m k,
        c.coeffC hkl x I J * c.coord α J x) * φ x) := by
  let _ : RiemannianBundle (TangentSpace (M := Euc m) (𝓡 m)) := c.chartRiemBundle
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := Euc m) (𝓡 m)) :=
    Bundle.instIsContMDiffRiemannianBundle c.metric
  have hβc := c.isCompact_tsupport_testForm I φ hsupp
  have hβr : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).1 ⊆
      Set.range c.e := (c.tsupport_testForm_subset I φ hsupp).trans (image_subset_range _ _)
  have hsub : _root_.tsupport (α := Euc m [⋀^Fin m]→L[ℝ] ℝ)
      (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).1 y) ((c.testForm I φ hsupp).1 y) •
        riemannianVolumeForm o y) ⊆
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (c.testForm I φ hsupp).1 :=
    closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
      have h0' : (c.testForm I φ hsupp).1 y = 0 := h0
      change alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).1 y) ((c.testForm I φ hsupp).1 y) •
        riemannianVolumeForm o y = 0
      rw [h0', map_zero, zero_smul])) (isClosed_tsupport _)
  rw [c.integralTopForm_eq_mpullback
    ((SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl _ _).of_le bot_le)
    (hβc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hβr),
    mpullback_inner_smul_riemannianVolumeForm c.isLocalRiemannianIsometry_e hm c.orientPres]
  have hpull_test : mpullback (𝓡 m) (𝓡 m) c.e (c.testForm I φ hsupp).1 =
      (HodgeLocal.invWeightTestForm k I φ).1 := by
    rw [← c.coe_pullForm k (c.testForm I φ hsupp)]
    exact congrArg Subtype.val (c.pullForm_pushForm (HodgeLocal.invWeightTestForm k I φ)
      (HodgeLocal.hasCompactSupport_invWeightTestForm k I φ hsupp))
  have hΔpull : mpullback (𝓡 m) (𝓡 m) c.e (SmoothForm.hodgeLaplacian o hkl α).1 =
      (SmoothForm.hodgeLaplacian (stdOrientation m) hkl (c.pullForm k α)).1 := by
    rw [← c.coe_pullForm k (SmoothForm.hodgeLaplacian o hkl α)]
    exact congrArg Subtype.val
      (mpullback_hodgeLaplacian c.isLocalRiemannianIsometry_e hkl c.orientPres α)
  rw [hpull_test, hΔpull]
  exact integralTopForm_inner_hodgeLaplacian_invWeightTestForm hm hkl (c.pullForm k α) I φ hsupp

end MetricChartPush

end MetricChart

end HodgeChart

end HodgeLocal

end TauCeti
