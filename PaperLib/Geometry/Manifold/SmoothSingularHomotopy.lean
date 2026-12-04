module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Subcomplex
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic

import Mathlib.Topology.Homotopy.TopCat.ToSSet
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import all TauCeti.Geometry.Manifold.ContMDiff.OnSubset

/-!
# Open Submanifolds, Affine Stability, and Homotopy Invariance for Smooth Singular Chains

This module develops three fundamental properties of `TauCeti.smoothSingularSubcomplex` and
`TauCeti.smoothSingularSubcomplexMap`:

1. **Open submanifold subtype equivalence (`SmoothSingular.contMDiffOnSubset_opens_iff`,
   `SmoothSingular.smoothSingularSubcomplex_opens_eq_preimage`)**:
   For an open subset `W : TopologicalSpace.Opens M`, a map `f : s → W` from a subset `s` of a
   normed space is `C^n` on `s` in the sense of `TauCeti.ContMDiffOnSubset` if and only if
   `Subtype.val ∘ f : s → M` is. Consequently, the smooth singular subcomplex of `W` is the
   preimage of the smooth singular subcomplex of `M` under the inclusion `W ↪ M`.
2. **Affine stability (`SmoothSingular.isAffineStable_smoothSingularSubcomplex`)**:
   Precomposing a smooth singular simplex with any affine map between standard simplices yields a
   smooth singular simplex (`SSet.Subcomplex.IsAffineStable`). This is provided as an explicit
   theorem together with a `scoped` instance in `namespace SmoothSingular` so no global orphan
   instance is registered on `TauCeti.smoothSingularSubcomplex`.
3. **Smooth homotopy invariance (`SmoothSingular.smoothSingularHomotopyOfReal`,
   `SmoothSingular.smoothSingularHomotopy`, `SmoothSingular.smoothSingularCochainHomotopy`,
   `SmoothSingular.congr_smoothSingularCohomologyMap`,
   `SmoothSingular.isIso_smoothSingularCohomologyMap`,
   `SmoothSingular.isIso_smoothSingularCohomologyMap_of_homotopyEquiv`)**:
   Smoothly homotopic maps `f, g : M → N` (either via a smooth map `M × ℝ → N` or via a smooth
   map `M × Set.Icc (0 : ℝ) 1 → N`, reparametrized with `Real.smoothTransition`) induce
   simplicially homotopic morphisms `TauCeti.smoothSingularSubcomplexMap f hf` and
   `TauCeti.smoothSingularSubcomplexMap g hg`. Passing to `SSet.cochainComplexMap` yields
   cochain homotopies and equality on smooth singular cohomology, so smooth homotopy equivalences
   induce isomorphisms on smooth singular cohomology in every degree.

## Main declarations

* `SmoothSingular.contMDiffOnSubset_opens_iff`
* `SmoothSingular.smoothSingularSubcomplex_opens_eq_preimage`
* `SmoothSingular.mem_smoothSingularSubcomplex_opens_iff`
* `SmoothSingular.isAffineStable_smoothSingularSubcomplex`
* `SmoothSingular.instIsAffineStableSmoothSingularSubcomplex`
* `SmoothSingular.smoothSingularHomotopyOfReal`
* `SmoothSingular.smoothSingularHomotopy`
* `SmoothSingular.smoothSingularCochainHomotopy`
* `SmoothSingular.congr_smoothSingularCohomologyMap`
* `SmoothSingular.isIso_smoothSingularCohomologyMap`
* `SmoothSingular.isIso_smoothSingularCohomologyMap_of_homotopyEquiv`
-/

public section

noncomputable section

open CategoryTheory Convexity Limits MonoidalCategory Opposite Set Simplicial Topology
open scoped ContDiff Manifold

universe w v u

namespace SmoothSingular

/-! ### Open submanifolds and smooth singular subcomplexes -/

section Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {s : Set E}

/-- A map into an open submanifold `W : TopologicalSpace.Opens M` is `C^n` on an arbitrary subset
`s` of a normed space iff its composition with the subtype inclusion `W → M` is `C^n` on `s`. -/
@[scoped simp]
theorem contMDiffOnSubset_opens_iff (W : TopologicalSpace.Opens M) (f : s → W) :
    TauCeti.ContMDiffOnSubset I n (Subtype.val ∘ f) ↔ TauCeti.ContMDiffOnSubset I n f := by
  classical
  constructor
  · intro hf x
    obtain ⟨U, hU, g, hg, hgf⟩ := hf x
    have hgx : g x ∈ (W : Set M) := by
      rw [hgf x (mem_of_mem_nhds hU)]
      exact (f x).2
    have hpre : g ⁻¹' (W : Set M) ∈ 𝓝 (x : E) :=
      (hg.continuousOn.continuousAt hU).preimage_mem_nhds (W.isOpen.mem_nhds hgx)
    refine ⟨U ∩ g ⁻¹' (W : Set M), Filter.inter_mem hU hpre,
      fun z ↦ if hz : g z ∈ (W : Set M) then ⟨g z, hz⟩ else f x, ?_, fun y hy ↦ ?_⟩
    · refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff W _ _).mp ?_
      refine (hg.mono Set.inter_subset_left).congr fun z hz ↦ ?_
      dsimp only [Function.comp_apply]
      split_ifs with hgz
      · rfl
      · exact False.elim (hgz hz.2)
    · have hgy : g y ∈ (W : Set M) := by
        rw [hgf y hy.1]
        exact (f y).2
      simp only [hgy, ↓reduceDIte]
      exact Subtype.ext (hgf y hy.1)
  · intro hf
    exact (contMDiff_subtype_val (I := I) (n := n) (U := W)).comp_contMDiffOnSubset hf

end Opens

section OpensSubcomplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth singular subcomplex of an open submanifold `W : TopologicalSpace.Opens M` equals
the preimage of the smooth singular subcomplex of `M` under the inclusion `W ↪ M`. -/
theorem smoothSingularSubcomplex_opens_eq_preimage (W : TopologicalSpace.Opens M) :
    TauCeti.smoothSingularSubcomplex I W =
      (TauCeti.smoothSingularSubcomplex I M).preimage
        (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)) := by
  ext k σ
  simp only [TauCeti.mem_smoothSingularSubcomplex_iff, SSet.Subcomplex.preimage_obj,
    Set.mem_preimage]
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  exact (contMDiffOnSubset_opens_iff W _).symm

/-- A singular simplex of an open submanifold `W` is smooth iff its pushforward along `W ↪ M` is
a smooth singular simplex of `M`. -/
theorem mem_smoothSingularSubcomplex_opens_iff (W : TopologicalSpace.Opens M)
    {k : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (TopCat.of W)).obj k) :
    σ ∈ (TauCeti.smoothSingularSubcomplex I W).obj k ↔
      (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app k σ ∈
        (TauCeti.smoothSingularSubcomplex I M).obj k := by
  rw [smoothSingularSubcomplex_opens_eq_preimage]
  rfl

end OpensSubcomplex

/-! ### Affine stability of the smooth singular subcomplex -/

section AffineStability

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth singular subcomplex of a charted space is affinely stable: precomposing a smooth
singular simplex with an affine map of standard simplices produces a smooth singular simplex. -/
theorem isAffineStable_smoothSingularSubcomplex :
    (TauCeti.smoothSingularSubcomplex I M).IsAffineStable where
  comp_affineMapMk_mem {m k σ} hσ v := by
    obtain ⟨A, hA⟩ := TauCeti.exists_continuousAffineMap_eq_affineMapMk v
    have hst : MapsTo A (TauCeti.fullSimplex k) (TauCeti.fullSimplex m) := fun x hx ↦
      hA ⟨x, hx⟩ ▸ Subtype.prop _
    rw [TauCeti.mem_smoothSingularSubcomplex_iff] at hσ ⊢
    convert hσ.comp_contDiff A.contDiff hst using 1
    funext x
    have hx : hst.restrict A _ _ x = (TauCeti.fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk v (TauCeti.fullSimplexEquivStdSimplex k x)) :=
      Subtype.ext (hA x)
    simp [hx]

end AffineStability

/-- Scoped `SSet.Subcomplex.IsAffineStable` instance for `TauCeti.smoothSingularSubcomplex`. -/
scoped instance instIsAffineStableSmoothSingularSubcomplex
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] :
    (TauCeti.smoothSingularSubcomplex I M).IsAffineStable :=
  isAffineStable_smoothSingularSubcomplex I M

/-! ### Smooth homotopy invariance -/

section Homotopy

private theorem toSSetObjEquiv_toSSetObjI_app (k : ℕ) (τ : (Δ[1] : SSet.{u}) _⦋k⦌)
    (z : StdSimplex ℝ (Fin (k + 1))) :
    ((TopCat.I.homeomorph (TopCat.I.toSSetObjEquiv (op ⦋k⦌)
      (SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋k⦌) τ) z) : unitInterval) : ℝ) =
      ∑ j : Fin (k + 1), if SSet.stdSimplex.objEquiv.{u} τ j = 1 then z.weights j else 0 := by
  let θ : ⦋k⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv.{u} τ
  have hτ : τ = SSet.stdSimplex.objEquiv.{u}.symm θ := (Equiv.symm_apply_apply _ τ).symm
  have h1 : TopCat.I.toSSetObjEquiv (op ⦋k⦌)
      (SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋k⦌) τ) z =
      SSet.stdSimplex.toTopObjIsoI.hom (SSet.toTopObjMk τ z) :=
    (SSet.apply_toTopObjMk SSet.stdSimplex.toTopObjIsoI.hom τ z).symm
  have h2 : SSet.toTopObjMk τ z =
      (SSet.toTop.{u}.map (SSet.stdSimplex.map θ)) (⦋k⦌.toTopHomeo.{u}.symm z) := by
    rw [SSet.toTopObjMk_def]
    change ((sSetTopAdj.{u}.unit.app Δ[1]).app (op ⦋k⦌) τ).down.hom
      (ULift.up.{u} z : SimplexCategory.toTop.{u}.obj ⦋k⦌) = _
    rw [sSetTopAdj_unit_app_app_down, hτ, ← SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
    rfl
  have h3 : TopCat.I.homeomorph (SSet.stdSimplex.toTopObjIsoI.{u}.hom
      (SSet.toTop.{u}.map (SSet.stdSimplex.map θ) (⦋k⦌.toTopHomeo.{u}.symm z))) =
      StdSimplex.homeomorphI (StdSimplex.map θ z) := by
    change StdSimplex.homeomorphI (⦋1⦌.toTopHomeo
      (SSet.toTop.{u}.map (SSet.stdSimplex.map θ) (⦋k⦌.toTopHomeo.{u}.symm z))) = _
    rw [SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
  rw [h1, h2, h3, StdSimplex.homeomorphI_apply_coe, StdSimplex.weights_map,
    Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.single_apply]

private theorem contDiff_simplexTimeCoord {k : ℕ} (τ : (Δ[1] : SSet.{u}) _⦋k⦌) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) ↦
      ∑ j : Fin (k + 1), if SSet.stdSimplex.objEquiv.{u} τ j = 1 then
        Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ m, x m) (fun m ↦ x m) j else 0) := by
  refine ContDiff.sum fun j _ ↦ ?_
  split_ifs
  · cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun m _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) m : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff)
    | succ m =>
      simp only [Fin.cons_succ]
      exact (EuclideanSpace.proj (𝕜 := ℝ) m : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff
  · exact contDiff_const

private theorem contMDiffOnSubset_comp_prod
    {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
    {k : ℕ} {f₀ : TauCeti.fullSimplex k → M} (hf₀ : TauCeti.ContMDiffOnSubset I ∞ f₀)
    {t : EuclideanSpace ℝ (Fin k) → ℝ} (ht : ContDiff ℝ ∞ t)
    {Hmap : M × ℝ → N} (hH : ContMDiff (I.prod 𝓘(ℝ)) J ∞ Hmap) :
    TauCeti.ContMDiffOnSubset J ∞ (fun x : TauCeti.fullSimplex k ↦ Hmap (f₀ x, t x.1)) := by
  intro x
  obtain ⟨U, hU, g, hg, hgf⟩ := hf₀ x
  refine ⟨U, hU, fun z ↦ Hmap (g z, t z), ?_, fun y hy ↦ by dsimp only; rw [hgf y hy]⟩
  exact hH.comp_contMDiffOn (hg.prodMk ht.contMDiff.contMDiffOn)

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth homotopy `H : M × ℝ → N` between smooth maps `f, g : M → N` induces a simplicial
homotopy between `TauCeti.smoothSingularSubcomplexMap f hf` and
`TauCeti.smoothSingularSubcomplexMap g hg`. -/
def smoothSingularHomotopyOfReal
    {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (H : M × ℝ → N) (hH : ContMDiff (I.prod 𝓘(ℝ)) J ∞ H)
    (h₀ : ∀ x, H (x, 0) = f x) (h₁ : ∀ x, H (x, 1) = g x) :
    SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap f hf)
      (TauCeti.smoothSingularSubcomplexMap g hg) :=
  let Htop : TopCat.Homotopy (TopCat.ofHom ⟨f, hf.continuous⟩)
      (TopCat.ofHom ⟨g, hg.continuous⟩) :=
    { toFun := fun p ↦ H (p.2, (p.1 : ℝ))
      continuous_toFun :=
        hH.continuous.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      map_zero_left := fun x ↦ h₀ x
      map_one_left := fun x ↦ h₁ x }
  let hMap : (TauCeti.smoothSingularSubcomplex I M : SSet.{u}) ⊗ Δ[1] ⟶
      (TauCeti.smoothSingularSubcomplex J N : SSet.{u}) :=
    SSet.Subcomplex.lift
      (MonoidalCategoryStruct.whiskerRight (TauCeti.smoothSingularSubcomplex I M).ι Δ[1] ≫
        Htop.toSSet.h) (by
        rintro ⟨n⟩ _ ⟨⟨σ, τ⟩, rfl⟩
        induction n using SimplexCategory.rec with | _ k =>
        rw [TauCeti.mem_smoothSingularSubcomplex_iff]
        let t : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
          ∑ j : Fin (k + 1), if SSet.stdSimplex.objEquiv.{u} τ j = 1 then
            Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ m, z m) (fun m ↦ z m) j else 0
        have hcomp :
            ((TopCat.of N).toSSetObjEquiv (op ⦋k⦌)
                ((MonoidalCategoryStruct.whiskerRight
                  (TauCeti.smoothSingularSubcomplex I M).ι Δ[1] ≫
                    Htop.toSSet.h).app (op ⦋k⦌) ⟨σ, τ⟩) ∘
              TauCeti.fullSimplexEquivStdSimplex k) =
            fun x : TauCeti.fullSimplex k ↦
              H ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ.1
                (TauCeti.fullSimplexEquivStdSimplex k x), t x.1) := by
          funext x
          let z := TauCeti.fullSimplexEquivStdSimplex k x
          let ιτ := SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋k⦌) τ
          change (TopCat.of N).toSSetObjEquiv (op ⦋k⦌)
            ((TopCat.toSSet.map Htop.h).app (op ⦋k⦌)
              ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of M) TopCat.I).app (op ⦋k⦌)
                ⟨σ.1, ιτ⟩)) z = _
          rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
          have hμ : (TopCat.of M ⊗ TopCat.I).toSSetObjEquiv (op ⦋k⦌)
              ((Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of M) TopCat.I).app (op ⦋k⦌)
                ⟨σ.1, ιτ⟩) z =
              ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ.1 z,
                TopCat.I.toSSetObjEquiv (op ⦋k⦌) ιτ z) :=
            TauCeti.TopCat.simplexMap_μ_apply σ.1 ιτ (ULift.up z)
          simp only [ContinuousMap.comp_apply, hμ]
          change H ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ.1 z,
            ((TopCat.I.homeomorph (TopCat.I.toSSetObjEquiv (op ⦋k⦌) ιτ z) : unitInterval) :
              ℝ)) = _
          have ht : ((TopCat.I.homeomorph
              (TopCat.I.toSSetObjEquiv (op ⦋k⦌) ιτ z) : unitInterval) : ℝ) = t x.1 := by
            rw [toSSetObjEquiv_toSSetObjI_app]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs
            · cases j using Fin.cases with
              | zero => exact TauCeti.fullSimplexEquivStdSimplex_weights_zero x
              | succ m => exact TauCeti.fullSimplexEquivStdSimplex_weights_succ x m
            · rfl
          exact congrArg (fun s ↦ H ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ.1 z, s)) ht
        rw [hcomp]
        exact contMDiffOnSubset_comp_prod ((TauCeti.mem_smoothSingularSubcomplex_iff σ.1).mp σ.2)
          (contDiff_simplexTimeCoord τ) hH)
  { h := hMap
    h₀ := by
      change SSet.ι₀ ≫ hMap = TauCeti.smoothSingularSubcomplexMap f hf
      apply (cancel_mono (TauCeti.smoothSingularSubcomplex J N).ι).mp
      rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.ι₀_comp,
        Category.assoc, Htop.toSSet.h₀, ← TauCeti.smoothSingularSubcomplexMap_ι hf]
    h₁ := by
      change SSet.ι₁ ≫ hMap = TauCeti.smoothSingularSubcomplexMap g hg
      apply (cancel_mono (TauCeti.smoothSingularSubcomplex J N).ι).mp
      rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.ι₁_comp,
        Category.assoc, Htop.toSSet.h₁, ← TauCeti.smoothSingularSubcomplexMap_ι hg]
    rel := by
      ext _ ⟨⟨_, ⟨⟩⟩, _⟩ }

/-- A smooth homotopy `H : M × Set.Icc (0 : ℝ) 1 → N` between smooth maps `f, g : M → N` induces
a simplicial homotopy between `TauCeti.smoothSingularSubcomplexMap f hf` and
`TauCeti.smoothSingularSubcomplexMap g hg`, obtained by reparametrizing the interval coordinate
with `Real.smoothTransition`. -/
def smoothSingularHomotopy
    {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (H : M × Set.Icc (0 : ℝ) 1 → N) (hH : ContMDiff (I.prod (𝓡∂ 1)) J ∞ H)
    (h₀ : ∀ x, H (x, 0) = f x) (h₁ : ∀ x, H (x, 1) = g x) :
    SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap f hf)
      (TauCeti.smoothSingularSubcomplexMap g hg) :=
  let H' : M × ℝ → N := fun p ↦
    H (p.1, ⟨Real.smoothTransition p.2,
      Real.smoothTransition.nonneg p.2, Real.smoothTransition.le_one p.2⟩)
  have hH' : ContMDiff (I.prod 𝓘(ℝ)) J ∞ H' :=
    hH.comp (contMDiff_fst.prodMk (contMDiff_snd.smoothTransition le_rfl))
  smoothSingularHomotopyOfReal hf hg H' hH'
    (fun x ↦ by
      have h0 : (⟨Real.smoothTransition 0, Real.smoothTransition.nonneg 0,
          Real.smoothTransition.le_one 0⟩ : Set.Icc (0 : ℝ) 1) = 0 :=
        Subtype.ext Real.smoothTransition.zero
      dsimp only [H']
      rw [h0, h₀])
    (fun x ↦ by
      have h1 : (⟨Real.smoothTransition 1, Real.smoothTransition.nonneg 1,
          Real.smoothTransition.le_one 1⟩ : Set.Icc (0 : ℝ) 1) = 1 :=
        Subtype.ext Real.smoothTransition.one
      dsimp only [H']
      rw [h1, h₁])

end Homotopy

/-! ### Cochain and cohomology consequences -/

section Cohomology

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)

/-- A simplicial homotopy between smooth maps of smooth singular subcomplexes induces a cochain
homotopy on smooth singular cochain complexes. -/
def smoothSingularCochainHomotopy
    {f g : M → N} {hf : ContMDiff I J ∞ f} {hg : ContMDiff I J ∞ g}
    (H : SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap f hf)
      (TauCeti.smoothSingularSubcomplexMap g hg)) :
    _root_.Homotopy
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TauCeti.smoothSingularSubcomplexMap f hf))
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TauCeti.smoothSingularSubcomplexMap g hg)) :=
  (SSet.Homotopy.chainComplexMap H R).linearYonedaFunctorMap k A

/-- Definitional equation for `smoothSingularCochainHomotopy`. -/
theorem smoothSingularCochainHomotopy_def
    {f g : M → N} {hf : ContMDiff I J ∞ f} {hg : ContMDiff I J ∞ g}
    (H : SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap f hf)
      (TauCeti.smoothSingularSubcomplexMap g hg)) :
    smoothSingularCochainHomotopy R k A H =
      (SSet.Homotopy.chainComplexMap H R).linearYonedaFunctorMap k A := by
  rfl

/-- Evaluation of `smoothSingularCochainHomotopy` on a smooth singular cochain is precomposition
with the simplicial chain homotopy. -/
@[simp]
theorem smoothSingularCochainHomotopy_hom_apply
    {f g : M → N} {hf : ContMDiff I J ∞ f} {hg : ContMDiff I J ∞ g}
    (H : SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap f hf)
      (TauCeti.smoothSingularSubcomplexMap g hg))
    (p q : ℕ)
    (x : (((TauCeti.smoothSingularSubcomplex J N : SSet).chainComplex R).linearYonedaObj k A).X
      p) :
    ConcreteCategory.hom ((smoothSingularCochainHomotopy R k A H).hom p q) x =
      (SSet.Homotopy.chainComplexMap H R).hom q p ≫ x :=
  (SSet.Homotopy.chainComplexMap H R).linearYonedaFunctorMap_hom_apply k A p q x

/-- Simplicially homotopic smooth maps induce the same map on smooth singular cohomology in every
degree. -/
theorem congr_smoothSingularCohomologyMap
    {f g : M → N} {hf : ContMDiff I J ∞ f} {hg : ContMDiff I J ∞ g}
    (H : SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap f hf)
      (TauCeti.smoothSingularSubcomplexMap g hg))
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (TauCeti.smoothSingularSubcomplexMap f hf)) n =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := A)
          (TauCeti.smoothSingularSubcomplexMap g hg)) n :=
  (smoothSingularCochainHomotopy R k A H).homologyMap_eq n

/-- Smooth maps `f : M → N` and `f' : N → M` whose compositions are simplicially homotopic to the
respective identities induce isomorphisms on smooth singular cohomology in every degree. -/
theorem isIso_smoothSingularCohomologyMap
    {f : M → N} (hf : ContMDiff I J ∞ f) {f' : N → M} (hf' : ContMDiff J I ∞ f')
    (H₁ : SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap (f' ∘ f) (hf'.comp hf))
      (TauCeti.smoothSingularSubcomplexMap id contMDiff_id))
    (H₂ : SSet.Homotopy (TauCeti.smoothSingularSubcomplexMap (f ∘ f') (hf.comp hf'))
      (TauCeti.smoothSingularSubcomplexMap id contMDiff_id))
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TauCeti.smoothSingularSubcomplexMap f hf)) n) := by
  refine ⟨HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TauCeti.smoothSingularSubcomplexMap f' hf')) n, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
      ← TauCeti.smoothSingularSubcomplexMap_comp,
      congr_smoothSingularCohomologyMap R k A H₂ n,
      TauCeti.smoothSingularSubcomplexMap_id, SSet.cochainComplexMap_id,
      HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
      ← TauCeti.smoothSingularSubcomplexMap_comp,
      congr_smoothSingularCohomologyMap R k A H₁ n,
      TauCeti.smoothSingularSubcomplexMap_id, SSet.cochainComplexMap_id,
      HomologicalComplex.homologyMap_id]

/-- A smooth homotopy equivalence given by smooth maps `f : M → N` and `f' : N → M` together with
smooth homotopies `H₁ : M × [0, 1] → M` (`f' ∘ f ~ id`) and `H₂ : N × [0, 1] → N` (`f ∘ f' ~ id`)
induces an isomorphism on smooth singular cohomology in every degree. -/
theorem isIso_smoothSingularCohomologyMap_of_homotopyEquiv
    {f : M → N} (hf : ContMDiff I J ∞ f) {f' : N → M} (hf' : ContMDiff J I ∞ f')
    (H₁ : M × Set.Icc (0 : ℝ) 1 → M) (hH₁ : ContMDiff (I.prod (𝓡∂ 1)) I ∞ H₁)
    (h₁0 : ∀ x, H₁ (x, 0) = f' (f x)) (h₁1 : ∀ x, H₁ (x, 1) = x)
    (H₂ : N × Set.Icc (0 : ℝ) 1 → N) (hH₂ : ContMDiff (J.prod (𝓡∂ 1)) J ∞ H₂)
    (h₂0 : ∀ y, H₂ (y, 0) = f (f' y)) (h₂1 : ∀ y, H₂ (y, 1) = y)
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TauCeti.smoothSingularSubcomplexMap f hf)) n) :=
  isIso_smoothSingularCohomologyMap R k A hf hf'
    (smoothSingularHomotopy (hf'.comp hf) contMDiff_id H₁ hH₁ h₁0 h₁1)
    (smoothSingularHomotopy (hf.comp hf') contMDiff_id H₂ hH₂ h₂0 h₂1) n

end Cohomology

end SmoothSingular
