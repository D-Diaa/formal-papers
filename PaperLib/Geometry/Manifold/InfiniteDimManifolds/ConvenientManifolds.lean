/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Geometry.Lie.FrechetManifold
public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.ConvenientCalculus
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Kriegl–Michor $c^\infty$-Manifolds

Universe-polymorphic Kriegl–Michor $c^\infty$-manifolds, structure groupoids of
$c^\infty$-diffeomorphisms, smooth maps between $c^\infty$-manifolds, Cartesian products of
$c^\infty$-manifolds, and the Fréchet-to-convenient manifold bridge, proved under standard Lean
axioms.

## Main definitions

- `PaperLib.ConvenientCalculus.convenientSmoothPregroupoid`,
  `PaperLib.ConvenientCalculus.convenientSmoothGroupoid`,
  `PaperLib.ConvenientCalculus.IsConvenientManifold`,
  `PaperLib.ConvenientCalculus.instIsConvenientManifoldSelf`: $c^\infty$-diffeomorphism structure
  groupoids and Kriegl–Michor $c^\infty$-manifolds.
- `PaperLib.ConvenientCalculus.IsConvenientManifoldSmooth`: $c^\infty$-smooth maps between
  $c^\infty$-manifolds.
- `PaperLib.ConvenientCalculus.prodCInftyEquiv`, `PaperLib.ConvenientCalculus.ProdConvenient`,
  `PaperLib.ConvenientCalculus.toProdConvenient`, `PaperLib.ConvenientCalculus.ofProdConvenient`,
  `PaperLib.ConvenientCalculus.instTopologicalSpaceProdConvenient`,
  `PaperLib.ConvenientCalculus.prodConvenientChart`,
  `PaperLib.ConvenientCalculus.instChartedSpaceProdConvenient`: Cartesian products of
  $c^\infty$-manifolds modeled on `WithCInftyTopology (E × F)`.
- `PaperLib.ConvenientCalculus.chartedSpaceWithCInfty`: transported $c^\infty$-charted space
  structure on a Fréchet manifold.

## Main results

- `PaperLib.ConvenientCalculus.convenientSmoothPregroupoid_property`,
  `PaperLib.ConvenientCalculus.mem_convenientSmoothGroupoid_iff`,
  `PaperLib.ConvenientCalculus.instClosedUnderRestrictionConvenientSmoothGroupoid`: membership and
  open-restriction closure of the $c^\infty$-diffeomorphism structure groupoid.
- `PaperLib.ConvenientCalculus.IsConvenientManifoldSmooth.continuousAt`,
  `PaperLib.ConvenientCalculus.IsConvenientManifoldSmooth.continuous`,
  `PaperLib.ConvenientCalculus.IsConvenientManifoldSmooth.id`,
  `PaperLib.ConvenientCalculus.IsConvenientManifoldSmooth.const`,
  `PaperLib.ConvenientCalculus.IsConvenientManifoldSmooth.comp`,
  `PaperLib.ConvenientCalculus.isConvenientManifoldSmooth_vectorSpace_iff`: continuity, closure,
  and model-space characterization of $c^\infty$-smooth manifold maps.
- `PaperLib.ConvenientCalculus.continuous_prodCInftyEquiv`,
  `PaperLib.ConvenientCalculus.instIsConvenientManifoldProdConvenient`,
  `PaperLib.ConvenientCalculus.continuous_ofProdConvenient`,
  `PaperLib.ConvenientCalculus.isConvenientManifoldSmooth_prod_fst`,
  `PaperLib.ConvenientCalculus.isConvenientManifoldSmooth_prod_snd`: $c^\infty$-manifold structure
  and projection smoothness on Cartesian products.
- `PaperLib.ConvenientCalculus.isConvenientManifold_of_isSmoothFrechetManifold`,
  `PaperLib.ConvenientCalculus.isConvenientManifoldSmooth_of_frechetIsSmooth`: Fréchet-to-convenient
  manifold and smooth-map bridges.
- `PaperLib.ConvenientCalculus.isConvenientManifoldSmooth_coordSq_natPi`,
  `PaperLib.ConvenientCalculus.not_isConvenientSmooth_abs_real`: infinite-dimensional sequence-space
  smoothness and absolute-value sharpness separation.

## References

- A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys and
  Monographs 53, American Mathematical Society, Providence, RI, 1997, Ch. VI, §27,
  doi:10.1090/surv/053, ISBN 0-8218-0780-3, MR1471480.

## Tags

convenient manifold, c-infinity topology, structure groupoid, Frechet manifold, infinite-dimensional
-/

public section

open ConvenientCalculus Filter Set Topology OpenPartialHomeomorph
open scoped Manifold ContDiff

namespace PaperLib.ConvenientCalculus

/-! ### Kriegl–Michor $c^\infty$-manifolds and Fréchet manifold bridge -/

section ConvenientManifolds

section GroupoidsAndManifoldClass

section GroupoidDefs

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- The `Pregroupoid` of $c^\infty$-smooth maps on `WithCInftyTopology E`. -/
def convenientSmoothPregroupoid : Pregroupoid (WithCInftyTopology E) where
  property f s := IsConvenientSmoothOn (ofCInfty ∘ f ∘ toCInfty) (toCInfty ⁻¹' s)
  comp := by
    intro f g u v hf hg _ _ huv
    rw [show ofCInfty ∘ (g ∘ f) ∘ toCInfty =
      (ofCInfty ∘ g ∘ toCInfty) ∘ (ofCInfty ∘ f ∘ toCInfty) by ext x; simp]
    exact hg.comp (hf.mono (isOpen_withCInftyTopology_iff.mp huv) (preimage_mono inter_subset_left))
      fun x hx ↦ by simpa using hx.2
  id_mem := by
    rw [show ofCInfty ∘ id ∘ toCInfty = (id : E → E) by ext x; simp, preimage_univ,
      ← isConvenientSmooth_def]
    exact isConvenientSmooth_id
  locality := by
    intro f u hu hloc
    rw [isConvenientSmoothOn_iff]
    refine ⟨isOpen_withCInftyTopology_iff.mp hu, fun c W hW hc hmaps ↦ ?_⟩
    rw [BastianiDiff.contDiffOn_top_iff]; intro m
    refine bastiani_contDiffOnNat_of_open_cover_general hW fun t₀ ht₀ ↦ ?_
    obtain ⟨v, hv_open, hxt₀, hfv⟩ := hloc (toCInfty (c t₀)) (hmaps ht₀)
    obtain ⟨cExt, δ, hδ, _, hcExt, heq⟩ :=
      exists_isSmoothCurve_eventuallyEq_of_contDiffOn hW hc ht₀
    let W₀ : Set ℝ := Metric.ball t₀ δ ∩ (toCInfty ∘ cExt) ⁻¹' (u ∩ v)
    have hW₀_open : IsOpen W₀ := Metric.isOpen_ball.inter
      ((continuous_toCInfty_of_isSmoothCurve hcExt).isOpen_preimage _ (hu.inter hv_open))
    refine ⟨W₀, hW₀_open, ⟨Metric.mem_ball_self hδ, by
      simpa [heq t₀ (Metric.mem_ball_self hδ)] using ⟨hmaps ht₀, hxt₀⟩⟩, ?_⟩
    have hmaps_uv : MapsTo c (W ∩ W₀) (toCInfty ⁻¹' (u ∩ v)) := fun t ht ↦ by
      have hct : c t = cExt t := (heq t ht.2.1).symm; simpa [hct] using ht.2.2
    exact BastianiDiff.contDiffOn_top_iff.mp
      ((isConvenientSmoothOn_iff.mp hfv).2 c (W ∩ W₀) (hW.inter hW₀_open)
        (hc.mono inter_subset_left) hmaps_uv) m
  congr := fun {f g u} _ hgf hf ↦ hf.congr fun x hx ↦ congrArg ofCInfty (hgf (toCInfty x) hx)

/-- The `StructureGroupoid` of $c^\infty$-diffeomorphisms on `WithCInftyTopology E`. -/
def convenientSmoothGroupoid : StructureGroupoid (WithCInftyTopology E) :=
  (convenientSmoothPregroupoid E).groupoid

end GroupoidDefs

/-- Characterization of the `convenientSmoothPregroupoid` property. -/
@[simp]
theorem convenientSmoothPregroupoid_property {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : WithCInftyTopology E → WithCInftyTopology E} {s : Set (WithCInftyTopology E)} :
    (convenientSmoothPregroupoid E).property f s ↔
      IsConvenientSmoothOn (ofCInfty ∘ f ∘ toCInfty) (toCInfty ⁻¹' s) :=
  Iff.rfl

/-- Characterization of membership in `convenientSmoothGroupoid E`. -/
@[grind =]
theorem mem_convenientSmoothGroupoid_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {e : OpenPartialHomeomorph (WithCInftyTopology E) (WithCInftyTopology E)} :
    e ∈ convenientSmoothGroupoid E ↔
      IsConvenientSmoothOn (ofCInfty ∘ e ∘ toCInfty) (toCInfty ⁻¹' e.source) ∧
        IsConvenientSmoothOn (ofCInfty ∘ e.symm ∘ toCInfty) (toCInfty ⁻¹' e.target) := by
  change e ∈ (convenientSmoothPregroupoid E).groupoid ↔ _
  exact Iff.rfl

/-- `convenientSmoothGroupoid E` is closed under restriction to open subsets. -/
instance instClosedUnderRestrictionConvenientSmoothGroupoid {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    ClosedUnderRestriction (convenientSmoothGroupoid E) := by
  refine ⟨fun {e} he s hs ↦ ?_⟩
  rw [mem_convenientSmoothGroupoid_iff] at he ⊢
  rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.restr_target, hs.interior_eq]
  exact ⟨he.1.mono (isOpen_withCInftyTopology_iff.mp (e.open_source.inter hs))
    (preimage_mono inter_subset_left),
    he.2.mono (isOpen_withCInftyTopology_iff.mp
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target hs))
      (preimage_mono inter_subset_left)⟩

/-- A **Kriegl–Michor $c^\infty$-manifold** modeled on a real convenient space `E` is a
`ChartedSpace (WithCInftyTopology E) M` whose chart transitions lie in
`convenientSmoothGroupoid E`. -/
class IsConvenientManifold (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [ConvenientSpace E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (WithCInftyTopology E) M] : Prop where
  /-- All chart transition maps belong to `convenientSmoothGroupoid E`. -/
  hasGroupoid : HasGroupoid M (convenientSmoothGroupoid E)

attribute [instance 100] IsConvenientManifold.hasGroupoid

private theorem mk_isConvenientManifold {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [ConvenientSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
    (h : ∀ {e e' : OpenPartialHomeomorph M (WithCInftyTopology E)},
      e ∈ atlas (WithCInftyTopology E) M → e' ∈ atlas (WithCInftyTopology E) M →
      e.symm ≫ₕ e' ∈ convenientSmoothGroupoid E) :
    IsConvenientManifold E M := ⟨⟨h⟩⟩

/-- Every real convenient vector space `E` (endowed with `WithCInftyTopology E`) is a
$c^\infty$-manifold modeled on itself. -/
instance instIsConvenientManifoldSelf (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [ConvenientSpace E] : IsConvenientManifold E (WithCInftyTopology E) where
  hasGroupoid := inferInstance

end GroupoidsAndManifoldClass

section ManifoldSmoothMaps

section ManifoldSmoothDefs

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
  [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N]

/-- A map `f : M → N` between $c^\infty$-manifolds is **$c^\infty$-smooth**
(`IsConvenientManifoldSmooth E F f`) if it is continuous at every point and its coordinate
representations are `IsConvenientSmoothOn`. -/
def IsConvenientManifoldSmooth (f : M → N) : Prop :=
  ∀ x : M, ContinuousAt f x ∧
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      U ⊆ (chartAt (WithCInftyTopology E) x).source ∩
        f ⁻¹' (chartAt (WithCInftyTopology F) (f x)).source ∧
      IsConvenientSmoothOn (ofCInfty ∘ (chartAt (WithCInftyTopology F) (f x)) ∘ f ∘
        (chartAt (WithCInftyTopology E) x).symm ∘ toCInfty)
        (toCInfty ⁻¹' ((chartAt (WithCInftyTopology E) x) '' U))

/-- Definitional characterization of `IsConvenientManifoldSmooth`. -/
theorem isConvenientManifoldSmooth_def (f : M → N) :
    IsConvenientManifoldSmooth E F f = (∀ x : M, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        U ⊆ (chartAt (WithCInftyTopology E) x).source ∩
          f ⁻¹' (chartAt (WithCInftyTopology F) (f x)).source ∧
        IsConvenientSmoothOn (ofCInfty ∘ (chartAt (WithCInftyTopology F) (f x)) ∘ f ∘
          (chartAt (WithCInftyTopology E) x).symm ∘ toCInfty)
          (toCInfty ⁻¹' ((chartAt (WithCInftyTopology E) x) '' U))) := propext Iff.rfl

/-- Equivalence characterization of `IsConvenientManifoldSmooth`. -/
theorem isConvenientManifoldSmooth_iff {f : M → N} :
    IsConvenientManifoldSmooth E F f ↔ ∀ x : M, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        U ⊆ (chartAt (WithCInftyTopology E) x).source ∩
          f ⁻¹' (chartAt (WithCInftyTopology F) (f x)).source ∧
        IsConvenientSmoothOn (ofCInfty ∘ (chartAt (WithCInftyTopology F) (f x)) ∘ f ∘
          (chartAt (WithCInftyTopology E) x).symm ∘ toCInfty)
          (toCInfty ⁻¹' ((chartAt (WithCInftyTopology E) x) '' U)) := Iff.rfl

end ManifoldSmoothDefs

/-- Every $c^\infty$-smooth map between $c^\infty$-manifolds is continuous at every point. -/
@[fun_prop]
theorem IsConvenientManifoldSmooth.continuousAt {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
    [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N]
    {f : M → N} (hf : IsConvenientManifoldSmooth E F f) (x : M) : ContinuousAt f x :=
  (hf x).1

/-- Every $c^\infty$-smooth map between $c^\infty$-manifolds is continuous. -/
@[fun_prop]
theorem IsConvenientManifoldSmooth.continuous {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
    [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N]
    {f : M → N} (hf : IsConvenientManifoldSmooth E F f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ hf.continuousAt x

/-- The identity map on a $c^\infty$-manifold is $c^\infty$-smooth. -/
theorem IsConvenientManifoldSmooth.id {E M : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M] :
    IsConvenientManifoldSmooth E E (id : M → M) := by
  intro x; let e := chartAt (WithCInftyTopology E) x
  refine ⟨continuousAt_id, e.source, e.open_source, mem_chart_source _ x,
    Set.subset_inter Subset.rfl Subset.rfl, ?_⟩
  have hopen : @IsOpen E (cInftyTopology E) (toCInfty ⁻¹' (e '' e.source)) := by
    rw [← isOpen_withCInftyTopology_iff, e.image_source_eq_target]; exact e.open_target
  refine (isConvenientSmoothOn_id hopen).congr fun y hy ↦ ?_
  rw [mem_preimage, e.image_source_eq_target] at hy
  change ofCInfty (e (e.symm (toCInfty y))) = y
  rw [e.right_inv hy, ofCInfty_toCInfty]

/-- Every constant map between $c^\infty$-manifolds is $c^\infty$-smooth. -/
theorem IsConvenientManifoldSmooth.const {E F M N : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] [TopologicalSpace M]
    [ChartedSpace (WithCInftyTopology E) M] [TopologicalSpace N]
    [ChartedSpace (WithCInftyTopology F) N] (c : N) :
    IsConvenientManifoldSmooth E F (fun _ : M ↦ c) := by
  intro x; let e := chartAt (WithCInftyTopology E) x
  refine ⟨continuousAt_const, e.source, e.open_source, mem_chart_source _ x,
    fun _ hy ↦ ⟨hy, mem_chart_source _ c⟩, ?_⟩
  have hopen : @IsOpen E (cInftyTopology E) (toCInfty ⁻¹' (e '' e.source)) := by
    rw [← isOpen_withCInftyTopology_iff, e.image_source_eq_target]; exact e.open_target
  exact isConvenientSmoothOn_const (ofCInfty (chartAt (WithCInftyTopology F) c c)) hopen

/-- Composition of two $c^\infty$-smooth maps between $c^\infty$-manifolds is $c^\infty$-smooth. -/
theorem IsConvenientManifoldSmooth.comp {E F G M N P : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
    [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N]
    [TopologicalSpace P] [ChartedSpace (WithCInftyTopology G) P]
    {f : M → N} {g : N → P}
    (hg : IsConvenientManifoldSmooth F G g) (hf : IsConvenientManifoldSmooth E F f) :
    IsConvenientManifoldSmooth E G (g ∘ f) := by
  intro x
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x
  obtain ⟨hg_cont, V, hV_open, hfxV, hV_sub, hV_cd⟩ := hg (f x)
  let e := chartAt (WithCInftyTopology E) x
  let e' := chartAt (WithCInftyTopology F) (f x)
  let e'' := chartAt (WithCInftyTopology G) (g (f x))
  let U₀ : Set M := U ∩ f ⁻¹' V
  have hU₀_sub_e : U₀ ⊆ e.source := inter_subset_left.trans (hU_sub.trans inter_subset_left)
  refine ⟨hg_cont.comp hf_cont, U₀, hU_open.inter (hf.continuous.isOpen_preimage _ hV_open),
    ⟨hxU, hfxV⟩, fun y hy ↦ ⟨hU₀_sub_e hy, (hV_sub hy.2).2⟩, ?_⟩
  have heU₀_open : @IsOpen E (cInftyTopology E) (toCInfty ⁻¹' (e '' U₀)) := by
    rw [← isOpen_withCInftyTopology_iff]
    exact (e.isOpen_image_iff_of_subset_source hU₀_sub_e).mpr
      (hU_open.inter (hf.continuous.isOpen_preimage _ hV_open))
  have hmaps : MapsTo (ofCInfty ∘ e' ∘ f ∘ e.symm ∘ toCInfty)
      (toCInfty ⁻¹' (e '' U₀)) (toCInfty ⁻¹' (e' '' V)) := by
    rintro y ⟨z, hz, hzy⟩
    change toCInfty (ofCInfty (e' (f (e.symm (toCInfty y))))) ∈ e' '' V
    rw [toCInfty_ofCInfty, ← hzy, e.left_inv (hU₀_sub_e hz)]; exact mem_image_of_mem e' hz.2
  refine (hV_cd.comp (hU_cd.mono heU₀_open (preimage_mono (image_mono inter_subset_left)))
    hmaps).congr ?_
  rintro y ⟨z, hz, hzy⟩
  change ofCInfty (e'' (g (f (e.symm (toCInfty y))))) =
    ofCInfty (e'' (g (e'.symm (toCInfty (ofCInfty (e' (f (e.symm (toCInfty y)))))))))
  rw [toCInfty_ofCInfty, ← hzy, e.left_inv (hU₀_sub_e hz), e'.left_inv (hU_sub hz.1).2]

/-- On model spaces `WithCInftyTopology E → WithCInftyTopology F`, `IsConvenientManifoldSmooth` is
equivalent to global `IsConvenientSmooth`. -/
theorem isConvenientManifoldSmooth_vectorSpace_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {f : WithCInftyTopology E → WithCInftyTopology F} :
    IsConvenientManifoldSmooth E F f ↔ IsConvenientSmooth (ofCInfty ∘ f ∘ toCInfty) := by
  refine ⟨fun hf ↦ ?_, fun hf x ↦ ?_⟩
  · rw [isConvenientSmooth_def, isConvenientSmoothOn_iff]
    refine ⟨(isOpen_cInftyTopology_iff E).mpr fun _ _ ↦ isOpen_univ, fun c V hV hc _ ↦ ?_⟩
    rw [BastianiDiff.contDiffOn_top_iff]; intro m
    refine bastiani_contDiffOnNat_of_open_cover_general hV fun t₀ ht₀ ↦ ?_
    obtain ⟨_, U, hU_open, hxt₀, _, hU_cd⟩ := hf (toCInfty (c t₀))
    obtain ⟨cExt, δ, hδ, _, hcExt, heq⟩ :=
      exists_isSmoothCurve_eventuallyEq_of_contDiffOn hV hc ht₀
    let W₀ : Set ℝ := Metric.ball t₀ δ ∩ (toCInfty ∘ cExt) ⁻¹' U
    have hW₀_open : IsOpen W₀ := Metric.isOpen_ball.inter
      ((continuous_toCInfty_of_isSmoothCurve hcExt).isOpen_preimage U hU_open)
    refine ⟨W₀, hW₀_open, ⟨Metric.mem_ball_self hδ, by
      simpa [heq t₀ (Metric.mem_ball_self hδ)] using hxt₀⟩, ?_⟩
    have hmaps : MapsTo c (V ∩ W₀) (toCInfty ⁻¹' ((chartAt (WithCInftyTopology E)
        (toCInfty (c t₀))) '' U)) := fun t ht ↦ by
      have hct : c t = cExt t := (heq t ht.2.1).symm; simpa [chartAt_self_eq, hct] using ht.2.2
    have hsub := (isConvenientSmoothOn_iff.mp hU_cd).2 c (V ∩ W₀) (hV.inter hW₀_open)
      (hc.mono inter_subset_left) hmaps
    rw [show (ofCInfty ∘ f ∘ toCInfty) ∘ c =
      (ofCInfty ∘ chartAt (WithCInftyTopology F) (f (toCInfty (c t₀))) ∘ f ∘
        (chartAt (WithCInftyTopology E) (toCInfty (c t₀))).symm ∘ toCInfty) ∘ c by
      ext t; simp [chartAt_self_eq]]
    exact BastianiDiff.contDiffOn_top_iff.mp hsub m
  · have hcont : Continuous f := by
      rw [show f = toCInfty ∘ (ofCInfty ∘ f ∘ toCInfty) ∘ ofCInfty by ext z; simp, continuous_def]
      intro U hU; simpa [Set.preimage_comp] using hf.continuous_cInfty.isOpen_preimage U hU
    refine ⟨hcont.continuousAt, Set.univ, isOpen_univ, trivial, by simp, ?_⟩
    simpa [chartAt_self_eq] using hf

end ManifoldSmoothMaps

section ProductConvenientManifold

/-- Canonical bijection `WithCInftyTopology (E × F) ≃ WithCInftyTopology E × WithCInftyTopology F`.
-/
@[expose] def prodCInftyEquiv (E F : Type*) :
    WithCInftyTopology (E × F) ≃ WithCInftyTopology E × WithCInftyTopology F where
  toFun z := (toCInfty (ofCInfty z).1, toCInfty (ofCInfty z).2)
  invFun w := toCInfty (ofCInfty w.1, ofCInfty w.2)
  left_inv z := by ext <;> rfl
  right_inv w := by ext <;> rfl

/-- First component of `prodCInftyEquiv E F`. -/
@[simp]
theorem prodCInftyEquiv_apply_fst (E F : Type*) (z : WithCInftyTopology (E × F)) :
    (prodCInftyEquiv E F z).1 = toCInfty (ofCInfty z).1 := rfl

/-- Second component of `prodCInftyEquiv E F`. -/
@[simp]
theorem prodCInftyEquiv_apply_snd (E F : Type*) (z : WithCInftyTopology (E × F)) :
    (prodCInftyEquiv E F z).2 = toCInfty (ofCInfty z).2 := rfl

/-- Evaluation of `(prodCInftyEquiv E F).symm`. -/
@[simp]
theorem prodCInftyEquiv_symm_apply (E F : Type*)
    (w : WithCInftyTopology E × WithCInftyTopology F) :
    (prodCInftyEquiv E F).symm w = toCInfty (ofCInfty w.1, ofCInfty w.2) := rfl

/-- `prodCInftyEquiv E F` is continuous from `WithCInftyTopology (E × F)` to
`WithCInftyTopology E × WithCInftyTopology F`. -/
@[fun_prop]
theorem continuous_prodCInftyEquiv (E F : Type*)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] :
    Continuous (prodCInftyEquiv E F) :=
  continuous_toCInfty_fst.prodMk continuous_toCInfty_snd

private theorem prodConvenient_trans_smooth {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {g₁ : WithCInftyTopology E → WithCInftyTopology E} {s₁ : Set (WithCInftyTopology E)}
    {g₂ : WithCInftyTopology F → WithCInftyTopology F} {s₂ : Set (WithCInftyTopology F)}
    (hg₁ : IsConvenientSmoothOn (ofCInfty ∘ g₁ ∘ toCInfty) (toCInfty ⁻¹' s₁))
    (hg₂ : IsConvenientSmoothOn (ofCInfty ∘ g₂ ∘ toCInfty) (toCInfty ⁻¹' s₂))
    (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂) :
    let Ω : Set (WithCInftyTopology (E × F)) := (prodCInftyEquiv E F) ⁻¹' (s₁ ×ˢ s₂)
    let Φ : WithCInftyTopology (E × F) → WithCInftyTopology (E × F) := fun z ↦
      (prodCInftyEquiv E F).symm (g₁ (prodCInftyEquiv E F z).1, g₂ (prodCInftyEquiv E F z).2)
    IsOpen Ω ∧ IsConvenientSmoothOn (ofCInfty ∘ Φ ∘ toCInfty) (toCInfty ⁻¹' Ω) := by
  intro Ω Φ
  have hΩ_open : IsOpen Ω := (continuous_prodCInftyEquiv E F).isOpen_preimage _ (hs₁.prod hs₂)
  have hΩ_E : @IsOpen (E × F) (cInftyTopology (E × F)) (toCInfty ⁻¹' Ω) :=
    isOpen_withCInftyTopology_iff.mp hΩ_open
  have hcomp1 := hg₁.comp (isConvenientSmoothOn_fst hΩ_E) fun p hp ↦ by
    simpa [Ω] using hp.1
  have hcomp2 := hg₂.comp (isConvenientSmoothOn_snd hΩ_E) fun p hp ↦ by
    simpa [Ω] using hp.2
  exact ⟨hΩ_open, (hcomp1.prodMk hcomp2).congr fun p _ ↦ by ext <;> rfl⟩

/-- Type synonym for `M × N` endowed with the Kriegl–Michor product $c^\infty$-manifold structure
modeled on `WithCInftyTopology (E × F)`. -/
@[ext]
structure ProdConvenient (E F M N : Type*) where
  /-- Construct a point in the product $c^\infty$-manifold. -/
  mk ::
  /-- Underlying pair `(x, y) : M × N`. -/
  val : M × N

/-- Canonical `Inhabited` instance on `ProdConvenient E F M N`. -/
instance instInhabitedProdConvenient {E F M N : Type*} [Inhabited M] [Inhabited N] :
    Inhabited (ProdConvenient E F M N) :=
  ⟨⟨default⟩⟩

/-- Canonical `Nonempty` instance on `ProdConvenient E F M N`. -/
instance instNonemptyProdConvenient {E F M N : Type*} [Nonempty M] [Nonempty N] :
    Nonempty (ProdConvenient E F M N) :=
  Nonempty.elim ‹Nonempty M› fun x ↦ Nonempty.elim ‹Nonempty N› fun y ↦ ⟨⟨(x, y)⟩⟩

/-- Canonical bijection `M × N ≃ ProdConvenient E F M N`. -/
@[expose] def toProdConvenient {E F M N : Type*} : M × N ≃ ProdConvenient E F M N :=
  ⟨ProdConvenient.mk, ProdConvenient.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection `ProdConvenient E F M N ≃ M × N`. -/
@[expose] def ofProdConvenient {E F M N : Type*} : ProdConvenient E F M N ≃ M × N :=
  toProdConvenient.symm

/-- Inverse of `toProdConvenient` is `ofProdConvenient`. -/
@[simp] theorem toProdConvenient_symm {E F M N : Type*} :
    (toProdConvenient (E := E) (F := F) (M := M) (N := N)).symm = ofProdConvenient := rfl

/-- Inverse of `ofProdConvenient` is `toProdConvenient`. -/
@[simp] theorem ofProdConvenient_symm {E F M N : Type*} :
    (ofProdConvenient (E := E) (F := F) (M := M) (N := N)).symm = toProdConvenient := rfl

/-- Left inverse cancellation for `ofProdConvenient` and `toProdConvenient`. -/
@[simp] theorem ofProdConvenient_toProdConvenient {E F M N : Type*} (p : M × N) :
    ofProdConvenient (toProdConvenient (E := E) (F := F) p) = p := rfl

/-- Right inverse cancellation for `toProdConvenient` and `ofProdConvenient`. -/
@[simp] theorem toProdConvenient_ofProdConvenient {E F M N : Type*} (p : ProdConvenient E F M N) :
    toProdConvenient (ofProdConvenient p) = p := rfl

/-- Convenient product manifold topology on `ProdConvenient E F M N`. -/
@[instance_reducible]
instance instTopologicalSpaceProdConvenient (E F M N : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
    [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N] :
    TopologicalSpace (ProdConvenient E F M N) :=
  TopologicalSpace.generateFrom
    { U : Set (ProdConvenient E F M N) |
      ∃ (e₁ : OpenPartialHomeomorph M (WithCInftyTopology E))
        (e₂ : OpenPartialHomeomorph N (WithCInftyTopology F))
        (W : Set (WithCInftyTopology (E × F))),
        e₁ ∈ atlas (WithCInftyTopology E) M ∧ e₂ ∈ atlas (WithCInftyTopology F) N ∧ IsOpen W ∧
          U = ofProdConvenient ⁻¹' ((e₁.source ×ˢ e₂.source) ∩
            (fun p : M × N ↦ (prodCInftyEquiv E F).symm (e₁ p.1, e₂ p.2)) ⁻¹' W) }

section ProdChartsAndSmoothness

section ExplicitProdCharts

variable (E F M N : Type*)
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [ConvenientSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [ConvenientSpace F]
  [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M] [IsConvenientManifold E M]
  [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N] [IsConvenientManifold F N]

private theorem prodConvenientChart_continuousOn_invFun
    (e₁ : OpenPartialHomeomorph M (WithCInftyTopology E))
    (e₂ : OpenPartialHomeomorph N (WithCInftyTopology F))
    (he₁ : e₁ ∈ atlas (WithCInftyTopology E) M)
    (he₂ : e₂ ∈ atlas (WithCInftyTopology F) N) :
    ContinuousOn
      (fun z ↦ toProdConvenient (E := E) (F := F)
        (e₁.symm (prodCInftyEquiv E F z).1, e₂.symm (prodCInftyEquiv E F z).2))
      ((prodCInftyEquiv E F) ⁻¹' (e₁.target ×ˢ e₂.target)) := by
  have htgt : IsOpen ((prodCInftyEquiv E F) ⁻¹' (e₁.target ×ˢ e₂.target)) :=
    (continuous_prodCInftyEquiv E F).isOpen_preimage _ (e₁.open_target.prod e₂.open_target)
  rw [continuousOn_open_iff htgt]; intro U hU
  induction hU with
  | basic U hgen =>
    -- Step 1: Reduce basic opens in the product topology to chart transitions in `E` and `F`.
    rcases hgen with ⟨e₁', e₂', W', he₁', he₂', hW', rfl⟩
    have h1 := (mem_convenientSmoothGroupoid_iff.mp
      ((convenientSmoothGroupoid E).compatible he₁ he₁')).1
    have h2 := (mem_convenientSmoothGroupoid_iff.mp
      ((convenientSmoothGroupoid F).compatible he₂ he₂')).1
    obtain ⟨hΩ_open, hΦ_smooth⟩ := prodConvenient_trans_smooth h1 h2
      (e₁.symm ≫ₕ e₁').open_source (e₂.symm ≫ₕ e₂').open_source
    let Ω : Set (WithCInftyTopology (E × F)) :=
      (prodCInftyEquiv E F) ⁻¹' ((e₁.symm ≫ₕ e₁').source ×ˢ (e₂.symm ≫ₕ e₂').source)
    let Φ : WithCInftyTopology (E × F) → WithCInftyTopology (E × F) := fun z ↦
      (prodCInftyEquiv E F).symm
        ((e₁.symm ≫ₕ e₁') (prodCInftyEquiv E F z).1,
          (e₂.symm ≫ₕ e₂') (prodCInftyEquiv E F z).2)
    -- Step 2: Pull back `W'` along the $c^\infty$-continuous transition map `Φ` on `Ω`.
    have hΦ_cont : ContinuousOn Φ Ω := by
      have hc := hΦ_smooth.continuousOn_cInfty
      rw [show toCInfty '' (toCInfty ⁻¹' Ω) = Ω by ext z; simp,
        show (toCInfty ∘ (ofCInfty ∘ Φ ∘ toCInfty) ∘ ofCInfty) = Φ by ext z <;> simp [Φ]] at hc
      exact hc
    rw [show ((prodCInftyEquiv E F) ⁻¹' (e₁.target ×ˢ e₂.target)) ∩
        (fun z ↦ toProdConvenient (E := E) (F := F)
          (e₁.symm (prodCInftyEquiv E F z).1, e₂.symm (prodCInftyEquiv E F z).2)) ⁻¹'
          (ofProdConvenient ⁻¹' ((e₁'.source ×ˢ e₂'.source) ∩
            (fun p ↦ (prodCInftyEquiv E F).symm (e₁' p.1, e₂' p.2)) ⁻¹' W')) =
        Ω ∩ Φ ⁻¹' W' by
      ext z
      simp only [Ω, Φ, mem_inter_iff, mem_preimage, mem_prod, ofProdConvenient_toProdConvenient,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.trans_apply]
      tauto]
    exact (continuousOn_open_iff hΩ_open).mp hΦ_cont W' hW'
  | univ => simpa only [preimage_univ, inter_univ] using htgt
  | inter A B _ _ ihA ihB => rw [preimage_inter, inter_inter_distrib_left]; exact ihA.inter ihB
  | sUnion S _ ihS =>
    rw [preimage_sUnion, inter_iUnion₂]; exact isOpen_biUnion fun A hA ↦ ihS A hA

/-- Product chart on `ProdConvenient E F M N` built from charts `e₁` on `M` and `e₂` on `N`. -/
@[expose]
def prodConvenientChart
    (e₁ : OpenPartialHomeomorph M (WithCInftyTopology E))
    (e₂ : OpenPartialHomeomorph N (WithCInftyTopology F))
    (he₁ : e₁ ∈ atlas (WithCInftyTopology E) M)
    (he₂ : e₂ ∈ atlas (WithCInftyTopology F) N) :
    OpenPartialHomeomorph (ProdConvenient E F M N) (WithCInftyTopology (E × F)) where
  toFun p := (prodCInftyEquiv E F).symm (e₁ (ofProdConvenient p).1, e₂ (ofProdConvenient p).2)
  invFun z := toProdConvenient
    (e₁.symm (prodCInftyEquiv E F z).1, e₂.symm (prodCInftyEquiv E F z).2)
  source := ofProdConvenient ⁻¹' (e₁.source ×ˢ e₂.source)
  target := (prodCInftyEquiv E F) ⁻¹' (e₁.target ×ˢ e₂.target)
  map_source' _ hp := by
    simp only [mem_preimage, mem_prod] at hp ⊢; exact ⟨e₁.map_source hp.1, e₂.map_source hp.2⟩
  map_target' _ hz := by
    simp only [mem_preimage, mem_prod] at hz ⊢; exact ⟨e₁.map_target hz.1, e₂.map_target hz.2⟩
  left_inv' p hp := by
    simp only [mem_preimage, mem_prod] at hp; ext <;> simp [e₁.left_inv hp.1, e₂.left_inv hp.2]
  right_inv' z hz := by
    simp only [mem_preimage, mem_prod] at hz
    change (prodCInftyEquiv E F).symm
      (e₁ (e₁.symm (prodCInftyEquiv E F z).1), e₂ (e₂.symm (prodCInftyEquiv E F z).2)) = z
    rw [e₁.right_inv hz.1, e₂.right_inv hz.2]
    exact (prodCInftyEquiv E F).symm_apply_apply z
  open_source := TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨e₁, e₂, Set.univ, he₁, he₂, isOpen_univ, by simp only [preimage_univ, inter_univ]⟩
  open_target :=
    (continuous_prodCInftyEquiv E F).isOpen_preimage _ (e₁.open_target.prod e₂.open_target)
  continuousOn_toFun := by
    have hsrc : IsOpen (ofProdConvenient ⁻¹' (e₁.source ×ˢ e₂.source) :
        Set (ProdConvenient E F M N)) :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨e₁, e₂, Set.univ, he₁, he₂, isOpen_univ, by simp only [preimage_univ, inter_univ]⟩
    rw [continuousOn_open_iff hsrc]; intro W hW
    have hpre : (ofProdConvenient ⁻¹' (e₁.source ×ˢ e₂.source)) ∩
        (fun p : ProdConvenient E F M N ↦
          (prodCInftyEquiv E F).symm (e₁ (ofProdConvenient p).1, e₂ (ofProdConvenient p).2)) ⁻¹' W =
        ofProdConvenient ⁻¹' ((e₁.source ×ˢ e₂.source) ∩
          (fun p : M × N ↦ (prodCInftyEquiv E F).symm (e₁ p.1, e₂ p.2)) ⁻¹' W) := rfl
    rw [hpre]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨e₁, e₂, W, he₁, he₂, hW, rfl⟩
  continuousOn_invFun := by
    exact prodConvenientChart_continuousOn_invFun E F M N e₁ e₂ he₁ he₂

/-- Product `ChartedSpace (WithCInftyTopology (E × F)) (ProdConvenient E F M N)`. -/
instance instChartedSpaceProdConvenient :
    ChartedSpace (WithCInftyTopology (E × F)) (ProdConvenient E F M N) where
  atlas := { e : OpenPartialHomeomorph (ProdConvenient E F M N) (WithCInftyTopology (E × F)) |
    ∃ (e₁ : OpenPartialHomeomorph M (WithCInftyTopology E))
      (e₂ : OpenPartialHomeomorph N (WithCInftyTopology F))
      (he₁ : e₁ ∈ atlas (WithCInftyTopology E) M)
      (he₂ : e₂ ∈ atlas (WithCInftyTopology F) N),
      e = prodConvenientChart E F M N e₁ e₂ he₁ he₂ }
  chartAt p := prodConvenientChart E F M N
    (chartAt (WithCInftyTopology E) (ofProdConvenient p).1)
    (chartAt (WithCInftyTopology F) (ofProdConvenient p).2)
    (chart_mem_atlas (WithCInftyTopology E) (ofProdConvenient p).1)
    (chart_mem_atlas (WithCInftyTopology F) (ofProdConvenient p).2)
  mem_chart_source p := ⟨mem_chart_source _ (ofProdConvenient p).1,
    mem_chart_source _ (ofProdConvenient p).2⟩
  chart_mem_atlas p := ⟨_, _, chart_mem_atlas _ (ofProdConvenient p).1,
    chart_mem_atlas _ (ofProdConvenient p).2, rfl⟩

/-- Preferred chart evaluation on `ProdConvenient E F M N`. -/
@[simp]
theorem prodConvenient_chartAt (p : ProdConvenient E F M N) :
    chartAt (WithCInftyTopology (E × F)) p = prodConvenientChart E F M N
      (chartAt (WithCInftyTopology E) (ofProdConvenient p).1)
      (chartAt (WithCInftyTopology F) (ofProdConvenient p).2)
      (chart_mem_atlas (WithCInftyTopology E) (ofProdConvenient p).1)
      (chart_mem_atlas (WithCInftyTopology F) (ofProdConvenient p).2) := rfl

/-- The product `ProdConvenient E F M N` of two $c^\infty$-manifolds is a $c^\infty$-manifold
modeled on `E × F`. -/
instance instIsConvenientManifoldProdConvenient
    [LocallyConvexSpace ℝ E] [T1Space E]
    [LocallyConvexSpace ℝ F] [T1Space F] :
    @IsConvenientManifold (E × F) _ _ _ _ _
      (ConvenientSpace.prod (‹ConvenientSpace E›) (‹ConvenientSpace F›))
      (ProdConvenient E F M N) _ _ := by
  have := ConvenientSpace.prod (‹ConvenientSpace E›) (‹ConvenientSpace F›)
  refine mk_isConvenientManifold fun {e e'} he he' ↦ ?_
  rcases he with ⟨e₁, e₂, he₁, he₂, rfl⟩
  rcases he' with ⟨e₁', e₂', he₁', he₂', rfl⟩
  have h1 := mem_convenientSmoothGroupoid_iff.mp
    ((convenientSmoothGroupoid E).compatible he₁ he₁')
  have h2 := mem_convenientSmoothGroupoid_iff.mp
    ((convenientSmoothGroupoid F).compatible he₂ he₂')
  let c1 := prodConvenientChart E F M N e₁ e₂ he₁ he₂
  let c2 := prodConvenientChart E F M N e₁' e₂' he₁' he₂'
  rw [mem_convenientSmoothGroupoid_iff]
  have hf := (prodConvenient_trans_smooth h1.1 h2.1
    (e₁.symm ≫ₕ e₁').open_source (e₂.symm ≫ₕ e₂').open_source).2
  have hb := (prodConvenient_trans_smooth h1.2 h2.2
    (e₁.symm ≫ₕ e₁').open_target (e₂.symm ≫ₕ e₂').open_target).2
  rw [show toCInfty ⁻¹' (c1.symm ≫ₕ c2).source =
      toCInfty ⁻¹' ((prodCInftyEquiv E F) ⁻¹'
        ((e₁.symm ≫ₕ e₁').source ×ˢ (e₂.symm ≫ₕ e₂').source)) by
      ext p
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩,
    show toCInfty ⁻¹' (c1.symm ≫ₕ c2).target =
      toCInfty ⁻¹' ((prodCInftyEquiv E F) ⁻¹'
        ((e₁.symm ≫ₕ e₁').target ×ˢ (e₂.symm ≫ₕ e₂').target)) by
      ext p
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩]
  exact ⟨hf.congr fun p _ ↦ by ext <;> rfl, hb.congr fun p _ ↦ by ext <;> rfl⟩

end ExplicitProdCharts

section ImplicitProdCont

variable {E F M N : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]
  [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M]
  [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N]

private theorem isOpen_ofProdConvenient_prod {U₁ : Set M} {U₂ : Set N}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) :
    IsOpen (ofProdConvenient ⁻¹' (U₁ ×ˢ U₂) : Set (ProdConvenient E F M N)) := by
  rw [isOpen_iff_forall_mem_open]; intro p ⟨hp1, hp2⟩
  let x := (ofProdConvenient p).1; let y := (ofProdConvenient p).2
  let e₁ := chartAt (WithCInftyTopology E) x; let e₂ := chartAt (WithCInftyTopology F) y
  have hW₁ : IsOpen (e₁ '' (e₁.source ∩ U₁)) :=
    (e₁.isOpen_image_iff_of_subset_source inter_subset_left).mpr (e₁.open_source.inter hU₁)
  have hW₂ : IsOpen (e₂ '' (e₂.source ∩ U₂)) :=
    (e₂.isOpen_image_iff_of_subset_source inter_subset_left).mpr (e₂.open_source.inter hU₂)
  let W := (prodCInftyEquiv E F) ⁻¹' ((e₁ '' (e₁.source ∩ U₁)) ×ˢ (e₂ '' (e₂.source ∩ U₂)))
  have hW : IsOpen W := (continuous_prodCInftyEquiv E F).isOpen_preimage _ (hW₁.prod hW₂)
  refine ⟨ofProdConvenient ⁻¹' ((e₁.source ×ˢ e₂.source) ∩
    (fun q : M × N ↦ (prodCInftyEquiv E F).symm (e₁ q.1, e₂ q.2)) ⁻¹' W),
    fun q ⟨⟨hq1, hq2⟩, hqW⟩ ↦ ?_, TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨e₁, e₂, W, chart_mem_atlas _ x, chart_mem_atlas _ y, hW, rfl⟩,
    ⟨⟨mem_chart_source _ x, mem_chart_source _ y⟩, by
      simp only [W, mem_preimage, mem_prod, Equiv.apply_symm_apply]
      exact ⟨mem_image_of_mem e₁ ⟨mem_chart_source _ x, hp1⟩,
        mem_image_of_mem e₂ ⟨mem_chart_source _ y, hp2⟩⟩⟩⟩
  simp only [W, mem_preimage, mem_prod, Equiv.apply_symm_apply] at hqW
  obtain ⟨⟨z₁, ⟨hz1, hzU₁⟩, hze1⟩, ⟨z₂, ⟨hz2, hzU₂⟩, hze2⟩⟩ := hqW
  exact ⟨by rwa [← e₁.injOn hz1 hq1 hze1], by rwa [← e₂.injOn hz2 hq2 hze2]⟩

/-- The coordinate projection `ofProdConvenient : ProdConvenient E F M N → M × N` is continuous. -/
@[fun_prop]
theorem continuous_ofProdConvenient :
    Continuous (ofProdConvenient : ProdConvenient E F M N → M × N) := by
  refine Continuous.prodMk ?_ ?_ <;> rw [continuous_def] <;> intro U hU
  · have h := isOpen_ofProdConvenient_prod (E := E) (F := F) (N := N) hU isOpen_univ
    rwa [Set.prod_univ, Set.preimage_ofPred_eq] at h
  · have h := isOpen_ofProdConvenient_prod (E := E) (F := F) (M := M) isOpen_univ hU
    rwa [Set.univ_prod, Set.preimage_ofPred_eq] at h

end ImplicitProdCont

section ExplicitProdProjSmooth

variable (E F M N : Type*)
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [ConvenientSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [ConvenientSpace F]
  [TopologicalSpace M] [ChartedSpace (WithCInftyTopology E) M] [IsConvenientManifold E M]
  [TopologicalSpace N] [ChartedSpace (WithCInftyTopology F) N] [IsConvenientManifold F N]

/-- First projection `ProdConvenient E F M N → M` is $c^\infty$-smooth. -/
theorem isConvenientManifoldSmooth_prod_fst :
    IsConvenientManifoldSmooth (E × F) E
      (fun p : ProdConvenient E F M N ↦ (ofProdConvenient p).1) := by
  intro p
  let e₁ := chartAt (WithCInftyTopology E) (ofProdConvenient p).1
  let e₂ := chartAt (WithCInftyTopology F) (ofProdConvenient p).2
  let e := prodConvenientChart E F M N e₁ e₂ (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  have he : chartAt (WithCInftyTopology (E × F)) p = e := rfl
  rw [he]
  refine ⟨continuousAt_fst.comp continuous_ofProdConvenient.continuousAt,
    e.source, e.open_source, mem_chart_source _ p, fun q hq ↦ ⟨hq, hq.1⟩, ?_⟩
  have hopen : @IsOpen (E × F) (cInftyTopology (E × F)) (toCInfty ⁻¹' (e '' e.source)) := by
    rw [← isOpen_withCInftyTopology_iff, e.image_source_eq_target]; exact e.open_target
  refine (isConvenientSmoothOn_fst hopen).congr fun z hz ↦ ?_
  rw [mem_preimage, e.image_source_eq_target] at hz
  have hz₁ : (prodCInftyEquiv E F (toCInfty z)).1 ∈ e₁.target := hz.1
  change ofCInfty (e₁ (e₁.symm (prodCInftyEquiv E F (toCInfty z)).1)) = z.1
  rw [e₁.right_inv hz₁]; rfl

/-- Second projection `ProdConvenient E F M N → N` is $c^\infty$-smooth. -/
theorem isConvenientManifoldSmooth_prod_snd :
    IsConvenientManifoldSmooth (E × F) F
      (fun p : ProdConvenient E F M N ↦ (ofProdConvenient p).2) := by
  intro p
  let e₁ := chartAt (WithCInftyTopology E) (ofProdConvenient p).1
  let e₂ := chartAt (WithCInftyTopology F) (ofProdConvenient p).2
  let e := prodConvenientChart E F M N e₁ e₂ (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  have he : chartAt (WithCInftyTopology (E × F)) p = e := rfl
  rw [he]
  refine ⟨continuousAt_snd.comp continuous_ofProdConvenient.continuousAt,
    e.source, e.open_source, mem_chart_source _ p, fun q hq ↦ ⟨hq, hq.2⟩, ?_⟩
  have hopen : @IsOpen (E × F) (cInftyTopology (E × F)) (toCInfty ⁻¹' (e '' e.source)) := by
    rw [← isOpen_withCInftyTopology_iff, e.image_source_eq_target]; exact e.open_target
  refine (isConvenientSmoothOn_snd hopen).congr fun z hz ↦ ?_
  rw [mem_preimage, e.image_source_eq_target] at hz
  have hz₂ : (prodCInftyEquiv E F (toCInfty z)).2 ∈ e₂.target := hz.2
  change ofCInfty (e₂ (e₂.symm (prodCInftyEquiv E F (toCInfty z)).2)) = z.2
  rw [e₂.right_inv hz₂]; rfl

end ExplicitProdProjSmooth

end ProdChartsAndSmoothness

end ProductConvenientManifold

section FrechetManifoldBridge

/-- Transport a `ChartedSpace E M` on a real Fréchet space `E` to a
`ChartedSpace (WithCInftyTopology E) M`. -/
@[expose, instance_reducible]
def chartedSpaceWithCInfty (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    ChartedSpace (WithCInftyTopology E) M where
  atlas := (fun e : OpenPartialHomeomorph M E ↦
    e.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph) '' atlas E M
  chartAt x := (chartAt E x).trans (toCInftyHomeomorph E).toOpenPartialHomeomorph
  mem_chart_source x := by simp [mem_chart_source E x]
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas E x)

/-- Preferred chart evaluation on `chartedSpaceWithCInfty E M`. -/
@[simp]
theorem chartedSpaceWithCInfty_chartAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] (x : M) :
    @chartAt (WithCInftyTopology E) _ M _ (chartedSpaceWithCInfty E M) x =
      (chartAt E x).trans (toCInftyHomeomorph E).toOpenPartialHomeomorph := rfl

/-- Atlas characterization for `chartedSpaceWithCInfty E M`. -/
@[simp]
theorem chartedSpaceWithCInfty_atlas {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] :
    @atlas (WithCInftyTopology E) _ M _ (chartedSpaceWithCInfty E M) =
      (fun e : OpenPartialHomeomorph M E ↦
        e.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph) '' atlas E M := rfl

/-- **Fréchet-to-Convenient Manifold Bridge**: every smooth Fréchet manifold
`FrechetLie.IsSmoothFrechetManifold E M` canonically induces a Kriegl–Michor $c^\infty$-manifold
structure on `M`. -/
theorem isConvenientManifold_of_isSmoothFrechetManifold (E : Type*) [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E] (M : Type*)
    [TopologicalSpace M] [ChartedSpace E M] [FrechetLie.IsSmoothFrechetManifold E M] :
    @IsConvenientManifold E _ _ _
      (by have := hE.isUniformAddGroup; infer_instance)
      (by have := hE.polynormableSpace; exact PolynormableSpace.continuousSMul ℝ E)
      (@CompleteSpace.convenientSpace E _ _ _ hE.isUniformAddGroup
        (by have := hE.polynormableSpace; exact PolynormableSpace.continuousSMul ℝ E)
        hE.completeSpace)
      M _ (chartedSpaceWithCInfty E M) := by
  have := hE.isUniformAddGroup; have := hE.polynormableSpace
  have := PolynormableSpace.continuousSMul ℝ E
  have := @CompleteSpace.convenientSpace E _ _ _ hE.isUniformAddGroup
    (PolynormableSpace.continuousSMul ℝ E) hE.completeSpace
  let : ChartedSpace (WithCInftyTopology E) M := chartedSpaceWithCInfty E M
  refine mk_isConvenientManifold fun {e e'} he he' ↦ ?_
  rcases he with ⟨e₁, he₁, rfl⟩; rcases he' with ⟨e₂, he₂, rfl⟩
  have h12 := FrechetLie.mem_bastianiSmoothGroupoid_iff.mp
    ((FrechetLie.bastianiSmoothGroupoid E).compatible he₁ he₂)
  rw [mem_convenientSmoothGroupoid_iff,
    show toCInfty ⁻¹' ((e₁.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph).symm ≫ₕ
      (e₂.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph)).source =
      (e₁.symm ≫ₕ e₂).source by ext x; simp,
    show toCInfty ⁻¹' ((e₁.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph).symm ≫ₕ
      (e₂.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph)).target =
      (e₁.symm ≫ₕ e₂).target by ext x; simp,
    show (ofCInfty ∘ ((e₁.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph).symm ≫ₕ
      (e₂.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph)) ∘ toCInfty) =
      (e₁.symm ≫ₕ e₂) by ext x; simp,
    show (ofCInfty ∘ ((e₁.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph).symm ≫ₕ
      (e₂.trans (toCInftyHomeomorph E).toOpenPartialHomeomorph)).symm ∘ toCInfty) =
      (e₁.symm ≫ₕ e₂).symm by ext x; simp]
  exact ⟨h12.1.isConvenientSmoothOn (e₁.symm ≫ₕ e₂).open_source,
    h12.2.isConvenientSmoothOn (e₁.symm ≫ₕ e₂).open_target⟩

/-- **Fréchet-to-Convenient Smooth Map Bridge**: every `FrechetLie.IsSmooth E F f` map between
smooth Fréchet manifolds is $c^\infty$-smooth (`IsConvenientManifoldSmooth E F f`). -/
theorem isConvenientManifoldSmooth_of_frechetIsSmooth {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {f : M → N}
    (hf : @FrechetLie.IsSmooth E _ _ _ F _ _ _
      (by have := hF.polynormableSpace; exact PolynormableSpace.continuousSMul ℝ F)
      M N _ _ _ _ f) :
    @IsConvenientManifoldSmooth E _ _ _
      (by have := hE.polynormableSpace; exact PolynormableSpace.continuousSMul ℝ E)
      F _ _ _ (by have := hF.polynormableSpace; exact PolynormableSpace.continuousSMul ℝ F)
      M N _ (chartedSpaceWithCInfty E M) _ (chartedSpaceWithCInfty F N) f := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup; have := hF.polynormableSpace
  have := PolynormableSpace.continuousSMul ℝ E; have := PolynormableSpace.continuousSMul ℝ F
  rw [FrechetLie.isSmooth_iff] at hf
  intro x; obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x
  refine ⟨hf_cont, U, hU_open, hxU, ?_, ?_⟩
  · simpa only [chartedSpaceWithCInfty_chartAt, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ] using hU_sub
  · have heU_open : IsOpen ((chartAt E x) '' U) :=
      ((chartAt E x).isOpen_image_iff_of_subset_source
        (hU_sub.trans inter_subset_left)).mpr hU_open
    rw [show toCInfty ⁻¹' ((@chartAt (WithCInftyTopology E) _ M _
        (chartedSpaceWithCInfty E M) x) '' U) = (chartAt E x) '' U by ext y; simp,
      show (ofCInfty ∘ (@chartAt (WithCInftyTopology F) _ N _
        (chartedSpaceWithCInfty F N) (f x)) ∘ f ∘
        (@chartAt (WithCInftyTopology E) _ M _
          (chartedSpaceWithCInfty E M) x).symm ∘ toCInfty) =
        ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) by ext y; simp]
    exact hU_cd.isConvenientSmoothOn heU_open

end FrechetManifoldBridge

end ConvenientManifolds

/-! ### Infinite-dimensional sequence-space smoothness and sharpness separation -/

section Witnesses

/-- Infinite-dimensional non-normed Fréchet and convenient witness: `ℕ → ℝ` satisfies
`cInftyTopology (ℕ → ℝ) = Pi.topologicalSpace`, `WithCInftyTopology (ℕ → ℝ)` is a non-trivial
infinite-dimensional $c^\infty$-manifold, and coordinatewise squaring `u ↦ (fun k ↦ (u k) ^ 2)`
is globally $c^\infty$-smooth. -/
private theorem convenientManifold_natPi_witness :
    let : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    let hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    let hConv : ConvenientSpace (ℕ → ℝ) :=
      @CompleteSpace.convenientSpace (ℕ → ℝ) _ _ _ hNat.isUniformAddGroup _ hNat.completeSpace
    Nontrivial (WithCInftyTopology (ℕ → ℝ)) ∧ ¬ Module.Finite ℝ (ℕ → ℝ) ∧
      cInftyTopology (ℕ → ℝ) = Pi.topologicalSpace ∧
      @IsConvenientManifold (ℕ → ℝ) _ _ _ _ _ hConv
        (WithCInftyTopology (ℕ → ℝ)) _ inferInstance ∧
      IsConvenientSmooth (fun (u : ℕ → ℝ) (k : ℕ) ↦ (u k) ^ 2) := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  have := hNat.isUniformAddGroup; have := hNat.polynormableSpace
  have hConv : ConvenientSpace (ℕ → ℝ) :=
    @CompleteSpace.convenientSpace (ℕ → ℝ) _ _ _ hNat.isUniformAddGroup _ hNat.completeSpace
  refine ⟨⟨⟨toCInfty (0 : ℕ → ℝ), toCInfty (fun _ : ℕ ↦ (1 : ℝ)), fun h ↦ by
    have h0 := congrArg (fun z : WithCInftyTopology (ℕ → ℝ) ↦ ofCInfty z 0) h
    norm_num at h0⟩⟩,
    fun (_ : Module.Finite ℝ (ℕ → ℝ)) ↦
      Module.Finite.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ ℝ),
    cInftyTopology_eq_of_isFrechetSpace (ℕ → ℝ),
    @instIsConvenientManifoldSelf (ℕ → ℝ) _ _ _ _ _ hConv,
    BastianiDiff.contDiff_top_coordSq_nat_pi.isConvenientSmooth⟩

/-- Manifold-level smoothness of coordinatewise squaring on `WithCInftyTopology (ℕ → ℝ)`. -/
theorem isConvenientManifoldSmooth_coordSq_natPi :
    IsConvenientManifoldSmooth (ℕ → ℝ) (ℕ → ℝ)
      (fun z : WithCInftyTopology (ℕ → ℝ) ↦ toCInfty (fun k : ℕ ↦ (ofCInfty z k) ^ 2)) := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  have := hNat.isUniformAddGroup
  rw [isConvenientManifoldSmooth_vectorSpace_iff]
  exact convenientManifold_natPi_witness.2.2.2.2

/-- Sharpness separation: `abs : ℝ → ℝ` is continuous in the $c^\infty$-topology yet not
$c^\infty$-smooth (`¬ IsConvenientSmooth (abs : ℝ → ℝ)`). -/
theorem not_isConvenientSmooth_abs_real :
    Continuous (toCInfty ∘ (abs : ℝ → ℝ) ∘ ofCInfty) ∧
      ¬ IsConvenientSmooth (abs : ℝ → ℝ) := by
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  refine ⟨(toCInftyHomeomorph ℝ).continuous.comp (continuous_abs.comp continuous_ofCInfty),
    fun h ↦ ?_⟩
  rw [isConvenientSmooth_real_iff_bastiani] at h
  exact BastianiDiff.not_contDiff_one_abs.2
    (BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
      ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp h).of_le le_top))

end Witnesses

end PaperLib.ConvenientCalculus
