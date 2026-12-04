/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.BastianiFrechetCalculus
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.GaugeGroup
public import TauCeti.Topology.FiberBundle.Principal.Basic

/-!
# Smooth Fréchet Principal Bundles and Smooth Fréchet Gauge Groups

Universe-polymorphic Michal–Bastiani smooth Fréchet principal $G$-bundles, smooth cocycle
reconstruction, trivial and pullback bundles, smoothness of right actions, division maps, and local
section trivializations, and smooth Fréchet gauge groups and their canonical group isomorphisms,
proved under standard Lean axioms.
-/

public section

open Bundle Filter MulOpposite OpenPartialHomeomorph Set Topology
open BastianiDiff (HasDirectionalDerivAt bastianiDeriv)
open TauCeti (PrincipalBundle)
open scoped ContDiff Manifold

namespace FrechetLie

/-! ### Section 1: Local Smoothness and Smooth Fréchet Principal Bundles -/

section IsSmoothOn

/-- A map `f : M → N` between Fréchet manifolds is **Michal–Bastiani smooth on `s : Set M`**
if at every `x ∈ s`, `f` is continuous at `x` and its coordinate representation in preferred charts
around `x` and `f x` is `BastianiDiff.ContDiffOn ⊤` on an open chart neighborhood of `x`. -/
def IsSmoothOn (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (s : Set M) : Prop :=
  ∀ x ∈ s, ContinuousAt f x ∧
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      U ⊆ (chartAt E x).source ∩ f ⁻¹' (chartAt F (f x)).source ∧
      BastianiDiff.ContDiffOn ⊤ ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) ((chartAt E x) '' U)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

/-- Definitional characterization of `FrechetLie.IsSmoothOn`. -/
theorem isSmoothOn_def (f : M → N) (s : Set M) :
    IsSmoothOn E F f s = (∀ x ∈ s, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        U ⊆ (chartAt E x).source ∩ f ⁻¹' (chartAt F (f x)).source ∧
        BastianiDiff.ContDiffOn ⊤ ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm)
          ((chartAt E x) '' U)) := by exact propext Iff.rfl

/-- Equivalence characterization of `FrechetLie.IsSmoothOn`. -/
@[simp, grind =]
theorem isSmoothOn_iff {f : M → N} {s : Set M} :
    IsSmoothOn E F f s ↔ ∀ x ∈ s, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        U ⊆ (chartAt E x).source ∩ f ⁻¹' (chartAt F (f x)).source ∧
        BastianiDiff.ContDiffOn ⊤ ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm)
          ((chartAt E x) '' U) := by rfl

/-- `IsSmoothOn E F f Set.univ` coincides with global smoothness `IsSmooth E F f`. -/
@[grind =]
theorem isSmoothOn_univ_iff {f : M → N} : IsSmoothOn E F f Set.univ ↔ IsSmooth E F f := by
  simp [isSmoothOn_iff, isSmooth_iff]

/-- Every globally smooth map is smooth on any subset `s`. -/
theorem IsSmooth.isSmoothOn {f : M → N} (hf : IsSmooth E F f) (s : Set M) : IsSmoothOn E F f s :=
  fun x _ ↦ isSmooth_iff.mp hf x

/-- Domain monotonicity for `IsSmoothOn`. -/
theorem IsSmoothOn.mono {f : M → N} {s t : Set M} (hf : IsSmoothOn E F f s) (hts : t ⊆ s) :
    IsSmoothOn E F f t := fun x hx ↦ isSmoothOn_iff.mp hf x (hts hx)

/-- Every `IsSmoothOn E F f s` map is continuous on `s`. -/
theorem IsSmoothOn.continuousOn {f : M → N} {s : Set M} (hf : IsSmoothOn E F f s) :
    ContinuousOn f s := fun x hx ↦ (isSmoothOn_iff.mp hf x hx).1.continuousWithinAt

/-- Congruence of `IsSmoothOn` on an open set `s`. -/
theorem IsSmoothOn.congr_of_isOpen [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsTopologicalAddGroup F] {f₁ f : M → N} {s : Set M} (hs : IsOpen s)
    (hf : IsSmoothOn E F f s) (hfg : EqOn f₁ f s) : IsSmoothOn E F f₁ s := by
  rw [isSmoothOn_iff] at hf ⊢; intro x hx
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x hx
  have hfx : f₁ x = f x := hfg hx
  have hV_sub : U ∩ s ⊆ (chartAt E x).source :=
    inter_subset_left.trans (hU_sub.trans inter_subset_left)
  have hopen := ((chartAt E x).isOpen_image_iff_of_subset_source hV_sub).mpr (hU_open.inter hs)
  refine ⟨hf_cont.congr (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg).symm,
    U ∩ s, hU_open.inter hs, ⟨hxU, hx⟩, fun y hy ↦ ⟨hV_sub hy, by
      rw [mem_preimage, hfx, hfg hy.2]; exact (hU_sub hy.1).2⟩, ?_⟩
  rw [hfx]; refine (hU_cd.mono (image_mono inter_subset_left)).congr hopen fun y ⟨z, hz, hy⟩ ↦ ?_
  rw [← hy]; change chartAt F (f x) (f₁ ((chartAt E x).symm (chartAt E x z))) =
    chartAt F (f x) (f ((chartAt E x).symm (chartAt E x z)))
  rw [(chartAt E x).left_inv (hV_sub hz), hfg hz.2]

/-- Composition of locally smooth maps `IsSmoothOn`. -/
theorem IsSmoothOn.comp {G P : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [PolynormableSpace ℝ G] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsTopologicalAddGroup F] [TopologicalSpace P] [ChartedSpace G P]
    {f : M → N} {g : N → P} {s : Set M} {t : Set N}
    (hg : IsSmoothOn F G g t) (hf : IsSmoothOn E F f s) (hmaps : MapsTo f s t) :
    IsSmoothOn E G (g ∘ f) s := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ G
  rw [isSmoothOn_iff] at hf hg ⊢; intro x hx
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x hx
  obtain ⟨hg_cont, V, hV_open, hfxV, hV_sub, hV_cd⟩ := hg (f x) (hmaps hx)
  obtain ⟨W, hW_sub, hW_open, hxW⟩ :=
    mem_nhds_iff.mp (hf_cont.preimage_mem_nhds (hV_open.mem_nhds hfxV))
  let e := chartAt E x; let e' := chartAt F (f x); let e'' := chartAt G (g (f x))
  have hU₀ : U ∩ W ⊆ e.source := inter_subset_left.trans (hU_sub.trans inter_subset_left)
  have heU₀ := (e.isOpen_image_iff_of_subset_source hU₀).mpr (hU_open.inter hW_open)
  have he'V := (e'.isOpen_image_iff_of_subset_source (hV_sub.trans inter_subset_left)).mpr hV_open
  refine ⟨hg_cont.comp hf_cont, U ∩ W, hU_open.inter hW_open, ⟨hxU, hxW⟩,
    fun y hy ↦ ⟨hU₀ hy, (hV_sub (hW_sub hy.2)).2⟩, ?_⟩
  refine (hV_cd.comp (hU_cd.mono (image_mono inter_subset_left)) heU₀ he'V fun y ⟨z, hz, hy⟩ ↦ by
    rw [← hy]; change e' (f (e.symm (e z))) ∈ e' '' V
    rw [e.left_inv (hU₀ hz)]; exact mem_image_of_mem e' (hW_sub hz.2)).congr heU₀
      fun y ⟨z, hz, hy⟩ ↦ ?_
  rw [← hy]; change e'' (g (f (e.symm (e z)))) = e'' (g (e'.symm (e' (f (e.symm (e z))))))
  rw [e.left_inv (hU₀ hz), e'.left_inv (hU_sub hz.1).2]

/-- Binary product of locally smooth maps `IsSmoothOn`. -/
theorem IsSmoothOn.prodMk {G P : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [IsTopologicalAddGroup F]
    [TopologicalSpace P] [ChartedSpace G P] {f : M → N} {g : M → P} {s : Set M}
    (hf : IsSmoothOn E F f s) (hg : IsSmoothOn E G g s) :
    @IsSmoothOn E _ _ _ (F × G) _ _ _ _ M (N × P) _ _ _
      (prodChartedSpaceDirect (E := F) (F := G) N P) (fun x ↦ (f x, g x)) s := by
  let _ := prodChartedSpaceDirect (E := F) (F := G) N P
  rw [isSmoothOn_iff] at hf hg ⊢; intro x hx
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x hx
  obtain ⟨hg_cont, V, hV_open, hxV, hV_sub, hV_cd⟩ := hg x hx
  refine ⟨hf_cont.prodMk hg_cont, U ∩ V, hU_open.inter hV_open, ⟨hxU, hxV⟩, fun y hy ↦
    ⟨(hU_sub hy.1).1, by rw [mem_preimage, prodChartedSpaceDirect_chartAt]; exact
      ⟨(hU_sub hy.1).2, (hV_sub hy.2).2⟩⟩, ?_⟩
  rw [prodChartedSpaceDirect_chartAt]
  exact (hU_cd.mono (image_mono inter_subset_left)).prodMk
    (hV_cd.mono (image_mono inter_subset_right))

/-- Local smoothness in arbitrary smooth atlas charts. -/
theorem IsSmoothOn.contDiffOn_of_mem_atlas {E₁ F₁ M₁ N₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [UniformSpace E₁] [hE₁ : IsFrechetSpace ℝ E₁]
    [AddCommGroup F₁] [Module ℝ F₁] [UniformSpace F₁] [hF₁ : IsFrechetSpace ℝ F₁]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsSmoothFrechetManifold E₁ M₁]
    [TopologicalSpace N₁] [ChartedSpace F₁ N₁] [IsSmoothFrechetManifold F₁ N₁]
    {f : M₁ → N₁} {s : Set M₁} (hf : IsSmoothOn E₁ F₁ f s)
    {e : OpenPartialHomeomorph M₁ E₁} {e' : OpenPartialHomeomorph N₁ F₁}
    (he : e ∈ atlas E₁ M₁) (he' : e' ∈ atlas F₁ N₁) {x : M₁} (hxs : x ∈ s)
    (hx : x ∈ e.source) (hfx : f x ∈ e'.source) :
    ∃ W : Set E₁, IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source) ∧
      BastianiDiff.ContDiffOn ⊤ (e' ∘ f ∘ e.symm) W := by
  have := hE₁.isUniformAddGroup; have := hF₁.isUniformAddGroup
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := isSmoothOn_iff.mp hf x hxs
  let e₀ := chartAt E₁ x; let e₀' := chartAt F₁ (f x)
  obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ :=
    mem_nhds_iff.mp (hf_cont.preimage_mem_nhds (e'.open_source.mem_nhds hfx))
  let V : Set M₁ := U ∩ e.source ∩ V₀
  have hV_e : V ⊆ e.source := fun _ hy ↦ hy.1.2
  have hV_U : V ⊆ U := fun _ hy ↦ hy.1.1
  have hW_open := (e.isOpen_image_iff_of_subset_source hV_e).mpr
    ((hU_open.inter e.open_source).inter hV₀_open)
  have htr1 := (mem_bastianiSmoothGroupoid_iff.mp
    ((bastianiSmoothGroupoid E₁).compatible he (chart_mem_atlas E₁ x))).1
  have htr2 := (mem_bastianiSmoothGroupoid_iff.mp
    ((bastianiSmoothGroupoid F₁).compatible (chart_mem_atlas F₁ (f x)) he')).1
  have hcomp1 : BastianiDiff.ContDiffOn ⊤ ((e₀' ∘ f ∘ e₀.symm) ∘ (e.symm ≫ₕ e₀)) (e '' V) :=
    hU_cd.comp (htr1.mono fun y ⟨z, hz, hy⟩ ↦ hy ▸ ⟨e.map_source (hV_e hz),
        by simpa [e.left_inv (hV_e hz)] using (hU_sub (hV_U hz)).1⟩) hW_open
      ((e₀.isOpen_image_iff_of_subset_source (hU_sub.trans inter_subset_left)).mpr hU_open)
      fun y ⟨z, hz, hy⟩ ↦ by
        rw [← hy]; change e₀ (e.symm (e z)) ∈ e₀ '' U
        rw [e.left_inv (hV_e hz)]; exact mem_image_of_mem e₀ (hV_U hz)
  have hcomp2 := htr2.comp hcomp1 hW_open (e₀'.symm ≫ₕ e').open_source fun y ⟨z, hz, hy⟩ ↦ by
    rw [← hy]; change e₀' (f (e₀.symm (e₀ (e.symm (e z))))) ∈ (e₀'.symm ≫ₕ e').source
    rw [e.left_inv (hV_e hz), e₀.left_inv (hU_sub (hV_U hz)).1]
    exact ⟨e₀'.map_source (hU_sub (hV_U hz)).2,
      by simpa [e₀'.left_inv (hU_sub (hV_U hz)).2] using hV₀_sub hz.2⟩
  refine ⟨e '' V, hW_open, mem_image_of_mem e ⟨⟨hxU, hx⟩, hxV₀⟩,
    fun y ⟨z, hz, hy⟩ ↦ hy ▸ ⟨e.map_source (hV_e hz),
      by simpa [e.left_inv (hV_e hz)] using hV₀_sub hz.2⟩,
    hcomp2.congr hW_open fun y ⟨z, hz, hy⟩ ↦ ?_⟩
  rw [← hy]; change e' (f (e.symm (e z))) = e' (e₀'.symm (e₀' (f (e₀.symm (e₀ (e.symm (e z)))))))
  rw [e.left_inv (hV_e hz), e₀.left_inv (hU_sub (hV_U hz)).1, e₀'.left_inv (hU_sub (hV_U hz)).2]

end IsSmoothOn

section PrincipalBundleClass

/-- A **smooth Fréchet principal $G$-bundle** over a smooth Fréchet manifold `B` modeled on `E_B`
with Fréchet Lie structure group `G` modeled on `E_G`. -/
class IsFrechetPrincipalBundle
    (E_B : Type*) [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    (E_G : Type*) [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    (B : Type*) [TopologicalSpace B] [ChartedSpace E_B B]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] : Prop where
  /-- Base space `B` is a smooth Fréchet manifold modeled on `E_B`. -/
  isSmoothFrechetManifold_base : IsSmoothFrechetManifold E_B B
  /-- Structure group `G` is a Fréchet Lie group modeled on `E_G`. -/
  isFrechetLieGroup_group : IsFrechetLieGroup E_G G
  /-- Topological principal bundle structure on `P → B`. -/
  principalBundle : PrincipalBundle G P
  /-- Total space `TotalSpace G P` is a smooth Fréchet manifold modeled on `E_B × E_G`. -/
  isSmoothFrechetManifold_totalSpace :
    @IsSmoothFrechetManifold (E_B × E_G) _ _ _ IsFrechetSpace.prod (TotalSpace G P) _ _
  /-- Bundle projection `π G P : TotalSpace G P → B` is Bastiani-smooth. -/
  isSmooth_proj : IsSmooth (E_B × E_G) E_B (π G P)
  /-- Right `G`-action `(x, g) ↦ ⟨x.proj, op g • x.2⟩` is jointly Bastiani-smooth. -/
  isSmooth_smul :
    @IsSmooth ((E_B × E_G) × E_G) _ _ _ (E_B × E_G) _ _ _ _
      (TotalSpace G P × G) (TotalSpace G P) _
      (prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G) _ _
      (fun p : TotalSpace G P × G ↦ (⟨p.1.proj, op p.2 • p.1.2⟩ : TotalSpace G P))
  /-- Every atlas trivialization `e` is Bastiani-smooth on `e.source`. -/
  isSmoothOn_trivialization :
    ∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
      @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _
        (TotalSpace G P) (B × G) _ _ _
        (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) e e.source
  /-- The inverse of every atlas trivialization `e` is Bastiani-smooth on `e.target`. -/
  isSmoothOn_trivialization_symm :
    ∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
      @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _
        (B × G) (TotalSpace G P) _
        (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) _ _
        e.toOpenPartialHomeomorph.symm e.target

attribute [instance 100] IsFrechetPrincipalBundle.isSmoothFrechetManifold_base
  IsFrechetPrincipalBundle.isFrechetLieGroup_group IsFrechetPrincipalBundle.principalBundle

/-- Field-by-field equivalence for `IsFrechetPrincipalBundle`. -/
theorem isFrechetPrincipalBundle_iff
    {E_B E_G B G : Type*}
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] :
    IsFrechetPrincipalBundle E_B E_G B G P ↔
      IsSmoothFrechetManifold E_B B ∧ IsFrechetLieGroup E_G G ∧ PrincipalBundle G P ∧
      @IsSmoothFrechetManifold (E_B × E_G) _ _ _ IsFrechetSpace.prod (TotalSpace G P) _ _ ∧
      IsSmooth (E_B × E_G) E_B (π G P) ∧
      @IsSmooth ((E_B × E_G) × E_G) _ _ _ (E_B × E_G) _ _ _ _
        (TotalSpace G P × G) (TotalSpace G P) _
        (prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G) _ _
        (fun p : TotalSpace G P × G ↦ (⟨p.1.proj, op p.2 • p.1.2⟩ : TotalSpace G P)) ∧
      (∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
        @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _ (TotalSpace G P) (B × G) _ _ _
          (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) e e.source) ∧
      (∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
        @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _ (B × G) (TotalSpace G P) _
          (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) _ _
          e.toOpenPartialHomeomorph.symm e.target) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Definitional equality for `IsFrechetPrincipalBundle`. -/
theorem isFrechetPrincipalBundle_def
    {E_B E_G B G : Type*}
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] :
    IsFrechetPrincipalBundle E_B E_G B G P =
      (IsSmoothFrechetManifold E_B B ∧ IsFrechetLieGroup E_G G ∧ PrincipalBundle G P ∧
        @IsSmoothFrechetManifold (E_B × E_G) _ _ _ IsFrechetSpace.prod (TotalSpace G P) _ _ ∧
        IsSmooth (E_B × E_G) E_B (π G P) ∧
        @IsSmooth ((E_B × E_G) × E_G) _ _ _ (E_B × E_G) _ _ _ _
          (TotalSpace G P × G) (TotalSpace G P) _
          (prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G) _ _
          (fun p : TotalSpace G P × G ↦ (⟨p.1.proj, op p.2 • p.1.2⟩ : TotalSpace G P)) ∧
        (∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
          @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _ (TotalSpace G P) (B × G) _ _ _
            (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) e e.source) ∧
        (∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
          @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _ (B × G) (TotalSpace G P) _
            (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) _ _
            e.toOpenPartialHomeomorph.symm e.target)) :=
  propext isFrechetPrincipalBundle_iff

section PrincipalBundleAPI

variable (E_B E_G B G : Type*)
  [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
  [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
  [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [hFPB : IsFrechetPrincipalBundle E_B E_G B G P]

/-- Every transition cocycle `b ↦ e.coordChange e' b 1` is locally Bastiani-smooth. -/
theorem IsFrechetPrincipalBundle.isSmoothOn_coordChange_one
    (e e' : Trivialization G (π G P)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    IsSmoothOn E_B E_G (fun b ↦ e.coordChange e' b 1) (e.baseSet ∩ e'.baseSet) := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  have h1 := (hFPB.isSmoothOn_trivialization_symm e).comp
    (((IsSmooth.id (E := E_B)).prodMk (IsSmooth.const (E := E_B) (F := E_G) (1 : G))).isSmoothOn
      (e.baseSet ∩ e'.baseSet)) fun b hb ↦ by simp [e.target_eq, hb.1]
  have h2 := (hFPB.isSmoothOn_trivialization e').comp h1 fun b hb ↦ by
    rw [Function.comp_apply, e'.mem_source]; dsimp only [id_eq]
    rw [e.proj_symm_apply' hb.1]; exact hb.2
  exact ((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp h2
    (mapsTo_univ _ _)

/-- Right translation `R_g x = ⟨x.proj, op g • x.2⟩` is Bastiani-smooth for any `g : G`. -/
theorem IsFrechetPrincipalBundle.isSmooth_rightAction_const (g : G) :
    IsSmooth (E_B × E_G) (E_B × E_G)
      (fun x : TotalSpace G P ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  exact hFPB.isSmooth_smul.comp
    ((IsSmooth.id (E := E_B × E_G)).prodMk (IsSmooth.const (E := E_B × E_G) (F := E_G) g))

/-- Local smoothness of the principal bundle division map on any open set `s`. -/
theorem IsFrechetPrincipalBundle.isSmoothOn_division {E_X X : Type*}
    [AddCommGroup E_X] [Module ℝ E_X] [UniformSpace E_X] [hEX : IsFrechetSpace ℝ E_X]
    [TopologicalSpace X] [ChartedSpace E_X X] {f : X → B} {p q : ∀ x, P (f x)} {s : Set X}
    (hs : IsOpen s)
    (hp : IsSmoothOn E_X (E_B × E_G) (fun x : X ↦ (⟨f x, p x⟩ : TotalSpace G P)) s)
    (hq : IsSmoothOn E_X (E_B × E_G) (fun x : X ↦ (⟨f x, q x⟩ : TotalSpace G P)) s) :
    IsSmoothOn E_X E_G (fun x : X ↦ PrincipalBundle.division G (p x) (q x)) s := by
  have := hEX.isUniformAddGroup; have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
  rw [isSmoothOn_iff]; intro x₀ hx₀
  let e := trivializationAt G P (f x₀); let W : Set X := s ∩ f ⁻¹' e.baseSet
  have hW_open : IsOpen W :=
    (hFPB.isSmooth_proj.continuous.comp_continuousOn hp.continuousOn).isOpen_inter_preimage
      hs e.open_baseSet
  have hep := ((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp
    ((hFPB.isSmoothOn_trivialization e).comp (hp.mono (inter_subset_left : W ⊆ s))
      fun _ hx ↦ e.mem_source.2 hx.2) (mapsTo_univ _ _)
  have heq := ((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp
    ((hFPB.isSmoothOn_trivialization e).comp (hq.mono (inter_subset_left : W ⊆ s))
      fun _ hx ↦ e.mem_source.2 hx.2) (mapsTo_univ _ _)
  have hmul := ((IsFrechetLieGroup.isSmooth_mul (E := E_G) (G := G)).isSmoothOn Set.univ).comp
    ((((IsFrechetLieGroup.isSmooth_inv (E := E_G) (G := G)).isSmoothOn Set.univ).comp
      hep (mapsTo_univ _ _)).prodMk heq) (mapsTo_univ _ _)
  exact isSmoothOn_iff.mp
    (hmul.congr_of_isOpen hW_open fun x hx ↦
      PrincipalBundle.division_eq_of_mem_baseSet hx.2 (p x) (q x))
    x₀ ⟨hx₀, mem_baseSet_trivializationAt G P (f x₀)⟩

/-- Global smoothness of the principal bundle division map `x ↦ division G (p x).2 (q x).2`. -/
theorem IsFrechetPrincipalBundle.isSmooth_division {E_X X : Type*}
    [AddCommGroup E_X] [Module ℝ E_X] [UniformSpace E_X] [IsFrechetSpace ℝ E_X]
    [TopologicalSpace X] [ChartedSpace E_X X] {f : X → B} {p q : ∀ x, P (f x)}
    (hp : IsSmooth E_X (E_B × E_G) (fun x : X ↦ (⟨f x, p x⟩ : TotalSpace G P)))
    (hq : IsSmooth E_X (E_B × E_G) (fun x : X ↦ (⟨f x, q x⟩ : TotalSpace G P))) :
    IsSmooth E_X E_G (fun x : X ↦ PrincipalBundle.division G (p x) (q x)) :=
  isSmoothOn_univ_iff.mp
    (isSmoothOn_division E_B E_G B G P isOpen_univ (hp.isSmoothOn _) (hq.isSmoothOn _))

/-- A locally smooth section `σ` on open `U ⊆ B` induces a locally smooth equivariant
trivialization `trivializationOfSection` (with smooth inverse). -/
theorem IsFrechetPrincipalBundle.isSmoothOn_trivializationOfSection
    (σ : ∀ b, P b) {U : Set B} (hU : IsOpen U)
    (hσ : IsSmoothOn E_B (E_B × E_G) (fun b : B ↦ (⟨b, σ b⟩ : TotalSpace G P)) U) :
    let _ : IsTopologicalGroup G := IsFrechetLieGroup.isTopologicalGroup (E := E_G) (G := G)
    let τ := PrincipalBundle.trivializationOfSection σ hU hσ.continuousOn
    @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _ (TotalSpace G P) (B × G) _ _ _
        (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) τ τ.source ∧
      @IsSmoothOn (E_B × E_G) _ _ _ (E_B × E_G) _ _ _ _ (B × G) (TotalSpace G P) _
        (prodChartedSpaceDirect (E := E_B) (F := E_G) B G) _ _
        τ.toOpenPartialHomeomorph.symm τ.target := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsTopologicalGroup G := IsFrechetLieGroup.isTopologicalGroup (E := E_G) (G := G)
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  let τ := PrincipalBundle.trivializationOfSection σ hU hσ.continuousOn
  have hbase : τ.baseSet = U := PrincipalBundle.baseSet_trivializationOfSection σ hU hσ.continuousOn
  have hfwd_eq : (τ : TotalSpace G P → B × G) =
      fun x ↦ (x.proj, PrincipalBundle.division G (σ x.proj) x.2) :=
    funext fun x ↦ PrincipalBundle.trivializationOfSection_apply σ hU hσ.continuousOn x
  have hinv_eq : (τ.toOpenPartialHomeomorph.symm : B × G → TotalSpace G P) =
      fun p ↦ (⟨p.1, op p.2 • σ p.1⟩ : TotalSpace G P) :=
    funext fun p ↦ PrincipalBundle.trivializationOfSection_symm_apply σ hU hσ.continuousOn p
  have hσ_src := hσ.comp (hFPB.isSmooth_proj.isSmoothOn τ.source)
    fun _ hx ↦ hbase ▸ τ.mem_source.1 hx
  refine ⟨hfwd_eq ▸ (hFPB.isSmooth_proj.isSmoothOn _).prodMk
    (isSmoothOn_division E_B E_G B G P (f := π G P) (p := fun x ↦ σ x.proj) (q := fun x ↦ x.2)
      τ.open_source hσ_src (IsSmooth.id.isSmoothOn _)), ?_⟩
  have hσ1 := hσ.comp ((IsSmooth.fst (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn τ.target)
    fun _ hp ↦ hbase ▸ τ.mem_target.1 hp
  exact hinv_eq ▸ (hFPB.isSmooth_smul.isSmoothOn Set.univ).comp
    (hσ1.prodMk ((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn τ.target))
    (mapsTo_univ _ _)

end PrincipalBundleAPI

section PrincipalChartedSpace

/-- Canonical product-trivialization `ChartedSpace (E_B × E_G)` on `TotalSpace G P`. -/
@[instance_reducible]
def principalChartedSpace (E_B E_G B G : Type*) [TopologicalSpace E_B] [TopologicalSpace E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] : ChartedSpace (E_B × E_G) (TotalSpace G P) where
  atlas := {c | ∃ (e : Trivialization G (π G P)), MemTrivializationAtlas e ∧
    ∃ φ ∈ atlas E_B B, ∃ ψ ∈ atlas E_G G, c = e.toOpenPartialHomeomorph.trans (φ.prod ψ)}
  chartAt x :=
    (trivializationAt G P x.proj).toOpenPartialHomeomorph.trans
      ((chartAt E_B x.proj).prod (chartAt E_G (trivializationAt G P x.proj x).2))
  mem_chart_source x := by
    have hx := (trivializationAt G P x.proj).mem_source.2 (mem_baseSet_trivializationAt G P x.proj)
    refine ⟨hx, ?_⟩
    change (trivializationAt G P x.proj x).1 ∈ (chartAt E_B x.proj).source ∧ _
    rw [(trivializationAt G P x.proj).coe_fst hx]
    exact ⟨mem_chart_source E_B x.proj, mem_chart_source E_G _⟩
  chart_mem_atlas x :=
    ⟨trivializationAt G P x.proj, inferInstance, chartAt E_B x.proj, chart_mem_atlas E_B x.proj,
      chartAt E_G (trivializationAt G P x.proj x).2, chart_mem_atlas E_G _, rfl⟩

/-- Preferred chart evaluation on `principalChartedSpace`. -/
@[simp]
theorem principalChartedSpace_chartAt (E_B E_G B G : Type*)
    [TopologicalSpace E_B] [TopologicalSpace E_G] [TopologicalSpace B] [ChartedSpace E_B B]
    [TopologicalSpace G] [ChartedSpace E_G G] (P : B → Type*)
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    (x : TotalSpace G P) :
    @chartAt (E_B × E_G) _ (TotalSpace G P) _ (principalChartedSpace E_B E_G B G P) x =
      (trivializationAt G P x.proj).toOpenPartialHomeomorph.trans
        ((chartAt E_B x.proj).prod (chartAt E_G (trivializationAt G P x.proj x).2)) := by rfl

/-- Definitional atlas characterization for `principalChartedSpace`. -/
theorem principalChartedSpace_atlas_def (E_B E_G B G : Type*)
    [TopologicalSpace E_B] [TopologicalSpace E_G] [TopologicalSpace B] [ChartedSpace E_B B]
    [TopologicalSpace G] [ChartedSpace E_G G] (P : B → Type*)
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P] :
    (principalChartedSpace E_B E_G B G P).atlas =
      {c | ∃ (e : Trivialization G (π G P)), MemTrivializationAtlas e ∧
        ∃ φ ∈ atlas E_B B, ∃ ψ ∈ atlas E_G G,
          c = e.toOpenPartialHomeomorph.trans (φ.prod ψ)} := by rfl

/-- Membership characterization for `(principalChartedSpace E_B E_G B G P).atlas`. -/
@[simp, grind =]
theorem mem_atlas_principalChartedSpace_iff {E_B E_G B G : Type*}
    [TopologicalSpace E_B] [TopologicalSpace E_G] [TopologicalSpace B] [ChartedSpace E_B B]
    [TopologicalSpace G] [ChartedSpace E_G G] {P : B → Type*}
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    {c : OpenPartialHomeomorph (TotalSpace G P) (E_B × E_G)} :
    c ∈ (principalChartedSpace E_B E_G B G P).atlas ↔
      ∃ (e : Trivialization G (π G P)), MemTrivializationAtlas e ∧
        ∃ φ ∈ atlas E_B B, ∃ ψ ∈ atlas E_G G,
          c = e.toOpenPartialHomeomorph.trans (φ.prod ψ) := by rfl

end PrincipalChartedSpace

section CocycleReconstruction

private theorem bastiani_contDiffOnNat_of_open_cover_loc {H₂ : Type*}
    [AddCommGroup H₂] [Module ℝ H₂] [UniformSpace H₂] [hH₂ : IsFrechetSpace ℝ H₂] {m : ℕ} :
    ∀ {H₁ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁]
      [ContinuousSMul ℝ H₁] {f : H₁ → H₂} {u : Set H₁}, IsOpen u →
        (∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ BastianiDiff.ContDiffOn ⊤ f (u ∩ v)) →
        BastianiDiff.ContDiffOnNat m f u := by
  have := hH₂.isUniformAddGroup; have := hH₂.t2Space
  induction m with
  | zero =>
    intro H₁ _ _ _ _ _ f u hu hloc
    rw [BastianiDiff.contDiffOnNat_zero, continuousOn_iff_continuous_domRestrict,
      continuous_iff_continuousAt]
    intro ⟨x, hx⟩; obtain ⟨v, hv, hxv, hfv⟩ := hloc x hx
    exact (hfv.continuousOn.continuousAt ((hu.inter hv).mem_nhds ⟨hx, hxv⟩)).comp
      continuousAt_subtype_val
  | succ m ih =>
    intro H₁ _ _ _ _ _ f u hu hloc
    have hcont : ContinuousOn f u := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      intro ⟨x, hx⟩; obtain ⟨v, hv, hxv, hfv⟩ := hloc x hx
      exact (hfv.continuousOn.continuousAt ((hu.inter hv).mem_nhds ⟨hx, hxv⟩)).comp
        continuousAt_subtype_val
    rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨hcont, bastianiDeriv f, fun x hx ↦ ?_, ih (hu.prod isOpen_univ) fun p hp ↦ ?_⟩
    · obtain ⟨v, _, hxv, hfv⟩ := hloc x hx
      exact (hfv.of_le le_top).hasDirectionalDerivAt_bastianiDeriv ⟨hx, hxv⟩
    · obtain ⟨v, hv, hp1v, hfv⟩ := hloc p.1 hp.1
      refine ⟨v ×ˢ Set.univ, hv.prod isOpen_univ, ⟨hp1v, trivial⟩, ?_⟩
      have hset : (u ×ˢ (Set.univ : Set H₁)) ∩ (v ×ˢ (Set.univ : Set H₁)) =
          (u ∩ v) ×ˢ (Set.univ : Set H₁) := by ext ⟨a, b⟩; simp
      rw [hset]; exact hfv.contDiffOn_top_bastianiDeriv (hu.inter hv)

private theorem bastiani_contDiffOn_of_open_cover_loc {H₁ H₂ : Type*}
    [AddCommGroup H₁] [Module ℝ H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁]
    [ContinuousSMul ℝ H₁] [AddCommGroup H₂] [Module ℝ H₂] [UniformSpace H₂]
    [IsFrechetSpace ℝ H₂] {f : H₁ → H₂} {u : Set H₁} (hu : IsOpen u)
    (hloc : ∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ BastianiDiff.ContDiffOn ⊤ f (u ∩ v)) :
    BastianiDiff.ContDiffOn ⊤ f u :=
  BastianiDiff.contDiffOn_top_iff.mpr fun _ ↦
    bastiani_contDiffOnNat_of_open_cover_loc hu hloc

/-- **Smooth cocycle reconstruction theorem**: any topological principal `G`-bundle `P → B` with
locally Bastiani-smooth transition cocycles carries a canonical smooth Fréchet principal bundle
structure with respect to `principalChartedSpace E_B E_G B G P`. -/
theorem isFrechetPrincipalBundle_of_smooth_cocycle (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G]
    (hcocycle : ∀ (e e' : Trivialization G (π G P)) [MemTrivializationAtlas e]
      [MemTrivializationAtlas e'],
      IsSmoothOn E_B E_G (fun b ↦ e.coordChange e' b 1) (e.baseSet ∩ e'.baseSet)) :
    @IsFrechetPrincipalBundle E_B _ _ _ _ E_G _ _ _ _ B _ _ G _ _ _ P _
      (principalChartedSpace E_B E_G B G P) _ _ _ := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := principalChartedSpace E_B E_G B G P
  let instCSBG := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
  have hmfld_BG := isSmoothFrechetManifold_prod (E := E_B) (F := E_G) (M := B) (N := G)
  have htrans : ∀ (e₁ e₂ : Trivialization G (π G P)) [MemTrivializationAtlas e₁]
      [MemTrivializationAtlas e₂]
      {φ₁ φ₂ : OpenPartialHomeomorph B E_B} {ψ₁ ψ₂ : OpenPartialHomeomorph G E_G},
      φ₁ ∈ atlas E_B B → φ₂ ∈ atlas E_B B → ψ₁ ∈ atlas E_G G → ψ₂ ∈ atlas E_G G →
      BastianiDiff.ContDiffOn ⊤
        ((e₁.toOpenPartialHomeomorph.trans (φ₁.prod ψ₁)).symm.trans
          (e₂.toOpenPartialHomeomorph.trans (φ₂.prod ψ₂)))
        ((e₁.toOpenPartialHomeomorph.trans (φ₁.prod ψ₁)).symm.trans
          (e₂.toOpenPartialHomeomorph.trans (φ₂.prod ψ₂))).source := by
    intro e₁ e₂ _ _ φ₁ φ₂ ψ₁ ψ₂ hφ₁ hφ₂ hψ₁ hψ₂
    let c₁ := e₁.toOpenPartialHomeomorph.trans (φ₁.prod ψ₁)
    let c₂ := e₂.toOpenPartialHomeomorph.trans (φ₂.prod ψ₂)
    refine bastiani_contDiffOn_of_open_cover_loc (c₁.symm.trans c₂).open_source fun p hp ↦ ?_
    let b : B := φ₁.symm p.1; let g : G := ψ₁.symm p.2
    have hbg : (φ₁.prod ψ₁).symm p = (b, g) := rfl
    have hcsym : c₁.symm p = e₁.toOpenPartialHomeomorph.symm (b, g) := rfl
    have hb₁ : b ∈ e₁.baseSet := e₁.mem_target.1 hp.1.2
    have hb₂ : b ∈ e₂.baseSet := by
      have h2 := e₂.mem_source.1 (by simpa [c₁, hcsym] using hp.2.1)
      rwa [e₁.proj_symm_apply' hb₁] at h2
    have hmap : IsSmoothOn (E_B × E_G) (E_B × E_G)
        (fun q : B × G ↦ (q.1, e₁.coordChange e₂ q.1 1 * q.2))
        ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ) :=
      ((IsSmooth.fst (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn
        ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ)).prodMk
        (((IsFrechetLieGroup.isSmooth_mul (E := E_G) (G := G)).isSmoothOn Set.univ).comp
          ((((hcocycle e₁ e₂).comp ((IsSmooth.fst (E := E_B) (F := E_G) (M := B)
            (N := G)).isSmoothOn ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ))
            fun _ hq ↦ hq.1).prodMk
              ((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn _)))
          (mapsTo_univ _ _))
    have hbg_src : (b, e₁.coordChange e₂ b 1 * g) ∈ (φ₂.prod ψ₂).source := by
      have hp21 : e₁.toOpenPartialHomeomorph.symm (b, g) ∈ e₂.source := by
        simpa [c₁, hcsym] using hp.2.1
      have h2 : e₂ (e₁.toOpenPartialHomeomorph.symm (b, g)) ∈ (φ₂.prod ψ₂).source := by
        simpa [c₁, c₂, hcsym] using hp.2.2
      have h1 : (e₂ (e₁.toOpenPartialHomeomorph.symm (b, g))).1 = b := by
        rw [e₂.coe_fst hp21, e₁.proj_symm_apply' hb₁]
      have hs : (e₂ (e₁.toOpenPartialHomeomorph.symm (b, g))).2 =
          e₁.coordChange e₂ b 1 * g := by rw [← e₁.coordChange_eq_mul e₂ hb₁ hb₂ g]; rfl
      exact ⟨h1 ▸ h2.1, hs ▸ h2.2⟩
    have hp11 : p ∈ (φ₁.prod ψ₁).target := hp.1.1
    obtain ⟨W, hW_open, hpW, _, hW_cd⟩ := hmap.contDiffOn_of_mem_atlas
      (by rw [prodChartedSpaceDirect_atlas]; exact mem_image2_of_mem hφ₁ hψ₁)
      (by rw [prodChartedSpaceDirect_atlas]; exact mem_image2_of_mem hφ₂ hψ₂)
      (x := (b, g)) ⟨⟨hb₁, hb₂⟩, trivial⟩
      ((φ₁.prod ψ₁).map_target hp11) hbg_src
    have hbg_eq : (φ₁.prod ψ₁) (b, g) = p :=
      Prod.ext (φ₁.right_inv hp11.1) (ψ₁.right_inv hp11.2)
    rw [hbg_eq] at hpW
    refine ⟨W, hW_open, hpW, (hW_cd.mono inter_subset_right).congr
      ((c₁.symm.trans c₂).open_source.inter hW_open) fun ⟨u, v⟩ ⟨huv, _⟩ ↦ ?_⟩
    have hc1uv : c₁.symm (u, v) = e₁.toOpenPartialHomeomorph.symm (φ₁.symm u, ψ₁.symm v) := rfl
    have hb'₁ : φ₁.symm u ∈ e₁.baseSet := e₁.mem_target.1 huv.1.2
    have h2src : e₁.toOpenPartialHomeomorph.symm (φ₁.symm u, ψ₁.symm v) ∈ e₂.source := by
      simpa [c₁, hc1uv] using huv.2.1
    have hb'₂ : φ₁.symm u ∈ e₂.baseSet := by
      have h2 := e₂.mem_source.1 h2src; rwa [e₁.proj_symm_apply' hb'₁] at h2
    have h1 : (e₂ (e₁.toOpenPartialHomeomorph.symm (φ₁.symm u, ψ₁.symm v))).1 = φ₁.symm u := by
      rw [e₂.coe_fst h2src, e₁.proj_symm_apply' hb'₁]
    have hs : (e₂ (e₁.toOpenPartialHomeomorph.symm (φ₁.symm u, ψ₁.symm v))).2 =
        e₁.coordChange e₂ (φ₁.symm u) 1 * ψ₁.symm v := by
      rw [← e₁.coordChange_eq_mul e₂ hb'₁ hb'₂ (ψ₁.symm v)]; rfl
    exact Prod.ext (congrArg φ₂ h1) (congrArg ψ₂ hs)
  have hmfld_P : IsSmoothFrechetManifold (E_B × E_G) (TotalSpace G P) := by
    refine ⟨⟨fun {c₁ c₂} hc₁ hc₂ ↦ ?_⟩⟩
    rcases hc₁ with ⟨e₁, _, φ₁, hφ₁, ψ₁, hψ₁, rfl⟩
    rcases hc₂ with ⟨e₂, _, φ₂, hφ₂, ψ₂, hψ₂, rfl⟩
    rw [mem_bastianiSmoothGroupoid_iff]
    exact ⟨htrans e₁ e₂ hφ₁ hφ₂ hψ₁ hψ₂, by
      simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        htrans e₂ e₁ hφ₂ hφ₁ hψ₂ hψ₁⟩
  have htriv : ∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
      IsSmoothOn (E_B × E_G) (E_B × E_G) (M := TotalSpace G P) (N := B × G) e e.source := by
    intro e _; rw [isSmoothOn_iff]; intro x hx
    let φ := chartAt E_B (e x).1; let ψ := chartAt E_G (e x).2
    let c := e.toOpenPartialHomeomorph.trans (φ.prod ψ); let c₀ := chartAt (E_B × E_G) x
    have hc : c ∈ atlas (E_B × E_G) (TotalSpace G P) :=
      ⟨e, inferInstance, φ, chart_mem_atlas E_B _, ψ, chart_mem_atlas E_G _, rfl⟩
    have htr := (mem_bastianiSmoothGroupoid_iff.mp
      ((bastianiSmoothGroupoid (E_B × E_G)).compatible (chart_mem_atlas _ x) hc)).1
    refine ⟨e.continuousAt hx, c₀.source ∩ c.source, c₀.open_source.inter c.open_source,
      ⟨mem_chart_source _ x, ⟨hx, mem_chart_source E_B _, mem_chart_source E_G _⟩⟩,
      fun y hy ↦ ⟨hy.1, by rw [mem_preimage, prodChartedSpaceDirect_chartAt]; exact hy.2.2⟩, ?_⟩
    rw [prodChartedSpaceDirect_chartAt]
    have hmono : BastianiDiff.ContDiffOn ⊤ (c₀.symm ≫ₕ c) (c₀ '' (c₀.source ∩ c.source)) :=
      htr.mono fun u ⟨y, hy, hu⟩ ↦ hu ▸ ⟨c₀.map_source hy.1, by
        change c₀.symm (c₀ y) ∈ c.source; rw [c₀.left_inv hy.1]; exact hy.2⟩
    refine hmono.congr
      ((c₀.isOpen_image_iff_of_subset_source inter_subset_left).mpr
        (c₀.open_source.inter c.open_source)) ?_
    rintro u ⟨y, hy, rfl⟩; rfl
  have htriv_symm : ∀ (e : Trivialization G (π G P)) [MemTrivializationAtlas e],
      IsSmoothOn (E_B × E_G) (E_B × E_G) (M := B × G) (N := TotalSpace G P)
        e.toOpenPartialHomeomorph.symm e.target := by
    intro e _; rw [isSmoothOn_iff]; intro p hp
    let φ := chartAt E_B p.1; let ψ := chartAt E_G p.2
    let c := e.toOpenPartialHomeomorph.trans (φ.prod ψ)
    let x := e.toOpenPartialHomeomorph.symm p; let c₀ := chartAt (E_B × E_G) x
    have hc : c ∈ atlas (E_B × E_G) (TotalSpace G P) :=
      ⟨e, inferInstance, φ, chart_mem_atlas E_B _, ψ, chart_mem_atlas E_G _, rfl⟩
    have htr := (mem_bastianiSmoothGroupoid_iff.mp
      ((bastianiSmoothGroupoid (E_B × E_G)).compatible hc (chart_mem_atlas _ x))).1
    let U : Set (B × G) :=
      (φ.prod ψ).source ∩ (e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' c₀.source)
    have hU : IsOpen U := (φ.prod ψ).open_source.inter
      (e.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage
        e.open_target c₀.open_source)
    refine ⟨e.continuousAt_symm hp, U, hU,
      ⟨⟨mem_chart_source E_B p.1, mem_chart_source E_G p.2⟩, hp, mem_chart_source (E_B × E_G) x⟩,
      fun q hq ↦ ⟨by rw [prodChartedSpaceDirect_chartAt]; exact hq.1, hq.2.2⟩, ?_⟩
    rw [prodChartedSpaceDirect_chartAt]
    have hmono : BastianiDiff.ContDiffOn ⊤ (c.symm ≫ₕ c₀) ((φ.prod ψ) '' U) :=
      htr.mono fun u ⟨q, hq, hu⟩ ↦ by
        rw [← hu]; have hleft := (φ.prod ψ).left_inv hq.1
        refine ⟨⟨(φ.prod ψ).map_source hq.1, ?_⟩, ?_⟩
        · change (φ.prod ψ).symm ((φ.prod ψ) q) ∈ e.target; rw [hleft]; exact hq.2.1
        · change e.toOpenPartialHomeomorph.symm ((φ.prod ψ).symm ((φ.prod ψ) q)) ∈ c₀.source
          rw [hleft]; exact hq.2.2
    exact hmono.congr
      (((φ.prod ψ).isOpen_image_iff_of_subset_source inter_subset_left).mpr hU)
      fun u ⟨q, _, hu⟩ ↦ hu ▸ rfl
  refine ⟨inferInstance, inferInstance, inferInstance, hmfld_P, ?_, ?_, fun e _ ↦ htriv e,
    fun e _ ↦ htriv_symm e⟩
  · rw [isSmooth_iff]; intro x; let e := trivializationAt G P x.proj
    have h1 := ((IsSmooth.fst (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp
      (htriv e) (mapsTo_univ _ _)
    exact isSmoothOn_iff.mp (h1.congr_of_isOpen e.open_source fun y hy ↦ (e.coe_fst hy).symm) x
      (e.mem_source.2 (mem_baseSet_trivializationAt G P x.proj))
  · let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
    rw [isSmooth_iff]; intro p
    let e := trivializationAt G P p.1.proj; let W : Set (TotalSpace G P × G) := e.source ×ˢ Set.univ
    have h1 := (htriv e).comp
      ((IsSmooth.fst (E := E_B × E_G) (F := E_G) (M := TotalSpace G P) (N := G)).isSmoothOn W)
      fun _ hq ↦ hq.1
    have hmul := ((IsFrechetLieGroup.isSmooth_mul (E := E_G) (G := G)).isSmoothOn Set.univ).comp
      ((((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp
          h1 (mapsTo_univ _ _)).prodMk
        ((IsSmooth.snd (E := E_B × E_G) (F := E_G) (M := TotalSpace G P) (N := G)).isSmoothOn W))
      (mapsTo_univ _ _)
    have hcomp := (htriv_symm e).comp
      ((((IsSmooth.fst (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp
        h1 (mapsTo_univ _ _)).prodMk hmul) fun q hq ↦ by
      rw [e.mem_target]; dsimp only [Function.comp_apply]
      rw [e.coe_fst hq.1]; exact e.mem_source.1 hq.1
    exact isSmoothOn_iff.mp
      (hcomp.congr_of_isOpen (e.open_source.prod isOpen_univ) fun q hq ↦ by
        dsimp only [Function.comp_apply]; have hqb := e.mem_source.1 hq.1
        rw [e.coe_fst hq.1, ← e.apply_smul hqb q.1.2 q.2]
        exact (e.symm_apply_apply (x := ⟨q.1.proj, op q.2 • q.1.2⟩) (e.mem_source.2 hqb)).symm)
      p ⟨e.mem_source.2 (mem_baseSet_trivializationAt G P p.1.proj), trivial⟩

/-- **Trivial Fréchet principal bundle**: `Bundle.Trivial B G` is a smooth principal bundle. -/
theorem isFrechetPrincipalBundle_trivial (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] :
    @IsFrechetPrincipalBundle E_B _ _ _ _ E_G _ _ _ _ B _ _ G _ _ _ (Bundle.Trivial B G) _
      (principalChartedSpace E_B E_G B G (Bundle.Trivial B G)) _ _ _ := by
  have := hEG.isUniformAddGroup
  refine isFrechetPrincipalBundle_of_smooth_cocycle E_B E_G B G (Bundle.Trivial B G)
    fun e e' _ _ ↦ ?_
  rw [Bundle.Trivial.eq_trivialization B G e, Bundle.Trivial.eq_trivialization B G e']
  have hc : (fun b : B ↦ (Bundle.Trivial.trivialization B G).coordChange
      (Bundle.Trivial.trivialization B G) b 1) = fun _ ↦ (1 : G) :=
    funext fun _ ↦ by simp [Bundle.Trivialization.coordChange]
  rw [hc]; exact (IsSmooth.const (E := E_B) (F := E_G) (1 : G)).isSmoothOn _

/-- **Pullback Fréchet principal bundle**: `f *ᵖ P` along smooth `f : B' → B` is a smooth Fréchet
principal bundle. -/
theorem isFrechetPrincipalBundle_pullback (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    {E_B' B' : Type*}
    [AddCommGroup E_B'] [Module ℝ E_B'] [UniformSpace E_B'] [hEB' : IsFrechetSpace ℝ E_B']
    [TopologicalSpace B'] [ChartedSpace E_B' B'] [IsSmoothFrechetManifold E_B' B']
    [ChartedSpace (E_B × E_G) (TotalSpace G P)] [IsFrechetPrincipalBundle E_B E_G B G P]
    [∀ b, Nonempty (P b)] (f : C(B', B)) (hf : IsSmooth E_B' E_B f) :
    @IsFrechetPrincipalBundle E_B' _ _ _ _ E_G _ _ _ _ B' _ _ G _ _ _ ((f : B' → B) *ᵖ P) _
      (principalChartedSpace E_B' E_G B' G ((f : B' → B) *ᵖ P)) _ _ _ := by
  have := hEB'.isUniformAddGroup; have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  refine isFrechetPrincipalBundle_of_smooth_cocycle E_B' E_G B' G ((f : B' → B) *ᵖ P)
    fun e₁' e₂' he₁' he₂' ↦ ?_
  obtain ⟨e₁, _, rfl⟩ := he₁'.out; obtain ⟨e₂, _, rfl⟩ := he₂'.out
  exact ((IsFrechetPrincipalBundle.isSmoothOn_coordChange_one E_B E_G B G P e₁ e₂).comp
    (hf.isSmoothOn ((e₁.pullback f).baseSet ∩ (e₂.pullback f).baseSet))
    fun _ hx ↦ ⟨hx.1, hx.2⟩).congr_of_isOpen
      ((e₁.pullback f).open_baseSet.inter (e₂.pullback f).open_baseSet)
      fun _ hx ↦ Bundle.Trivialization.coordChange_pullback e₁ e₂ f hx.1 1

end CocycleReconstruction

end PrincipalBundleClass

/-! ### Section 2: Smooth Fréchet Gauge Groups -/

section SmoothGaugeGroups

/-- The subgroup `SmoothMapGroup E_B E_G B G ≤ C(B, G)` of Bastiani-smooth maps `B → G`. -/
def SmoothMapGroup (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    [IsFrechetLieGroup E_G G] [IsTopologicalGroup G] : Subgroup C(B, G) where
  carrier := {f : C(B, G) | IsSmooth E_B E_G f}
  one_mem' := by have := hEG.isUniformAddGroup; exact IsSmooth.const (E := E_B) (F := E_G) (1 : G)
  mul_mem' {f₁ f₂} hf₁ hf₂ := by
    have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
    let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
    exact (IsFrechetLieGroup.isSmooth_mul (E := E_G) (G := G)).comp (hf₁.prodMk hf₂)
  inv_mem' {f} hf := by
    have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
    exact (IsFrechetLieGroup.isSmooth_inv (E := E_G) (G := G)).comp hf

/-- Membership characterization of `SmoothMapGroup`. -/
@[simp, grind =]
theorem mem_smoothMapGroup_iff (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    [IsFrechetLieGroup E_G G] [IsTopologicalGroup G] {f : C(B, G)} :
    f ∈ SmoothMapGroup E_B E_G B G ↔ IsSmooth E_B E_G f := by rfl

/-- The **smooth Fréchet gauge group** `SmoothGaugeGroup E_B E_G B G P ≤ GaugeGroup G P`. -/
def SmoothGaugeGroup (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [Group G] [TopologicalSpace G] (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [ChartedSpace (E_B × E_G) (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)] :
    Subgroup (Bundle.PrincipalBundle.GaugeGroup G P) where
  carrier := {Φ | IsSmooth (E_B × E_G) (E_B × E_G) Φ.toHomeomorph ∧
    IsSmooth (E_B × E_G) (E_B × E_G) Φ.toHomeomorph.symm}
  one_mem' := by
    have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
    exact ⟨by simpa using IsSmooth.id (E := E_B × E_G) (M := TotalSpace G P),
      by simpa using IsSmooth.id (E := E_B × E_G) (M := TotalSpace G P)⟩
  mul_mem' {Ψ Φ} hΨ hΦ := by
    have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
    have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
    have h1 : ((Ψ * Φ).toHomeomorph : TotalSpace G P → TotalSpace G P) =
        Ψ.toHomeomorph ∘ Φ.toHomeomorph := funext fun x ↦ by
      rw [Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_mul]; rfl
    have h2 : ((Ψ * Φ).toHomeomorph.symm : TotalSpace G P → TotalSpace G P) =
        Φ.toHomeomorph.symm ∘ Ψ.toHomeomorph.symm := funext fun x ↦ by
      rw [Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_mul]; rfl
    exact ⟨h1 ▸ hΨ.1.comp hΦ.1, h2 ▸ hΦ.2.comp hΨ.2⟩
  inv_mem' {Φ} hΦ :=
    ⟨by simpa [Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_inv] using hΦ.2,
      by simpa [Bundle.PrincipalBundle.GaugeGroup.toHomeomorph_inv] using hΦ.1⟩

/-- Membership characterization of `SmoothGaugeGroup`. -/
@[simp, grind =]
theorem mem_smoothGaugeGroup_iff (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [Group G] [TopologicalSpace G] (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [ChartedSpace (E_B × E_G) (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    {Φ : Bundle.PrincipalBundle.GaugeGroup G P} :
    Φ ∈ SmoothGaugeGroup E_B E_G B G P ↔
      IsSmooth (E_B × E_G) (E_B × E_G) Φ.toHomeomorph ∧
      IsSmooth (E_B × E_G) (E_B × E_G) Φ.toHomeomorph.symm := by rfl

/-- The subgroup of Bastiani-smooth conjugation-equivariant maps `P → G`. -/
def smoothConjEquivariantSubgroup (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [ChartedSpace (E_B × E_G) (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetLieGroup E_G G] [IsTopologicalGroup G] :
    Subgroup (Bundle.PrincipalBundle.conjEquivariantSubgroup G P) where
  carrier := {τ | IsSmooth (E_B × E_G) E_G (τ.1 : C(TotalSpace G P, G))}
  one_mem' := by
    have := hEG.isUniformAddGroup; exact IsSmooth.const (E := E_B × E_G) (F := E_G) (1 : G)
  mul_mem' {τ₁ τ₂} h₁ h₂ := by
    have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
    let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
    exact (IsFrechetLieGroup.isSmooth_mul (E := E_G) (G := G)).comp (h₁.prodMk h₂)
  inv_mem' {τ} hτ := by
    have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
    exact (IsFrechetLieGroup.isSmooth_inv (E := E_G) (G := G)).comp hτ

/-- Membership characterization of `smoothConjEquivariantSubgroup`. -/
@[simp, grind =]
theorem mem_smoothConjEquivariantSubgroup_iff (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [ChartedSpace (E_B × E_G) (TotalSpace G P)] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetLieGroup E_G G] [IsTopologicalGroup G]
    {τ : Bundle.PrincipalBundle.conjEquivariantSubgroup G P} :
    τ ∈ smoothConjEquivariantSubgroup E_B E_G B G P ↔
      IsSmooth (E_B × E_G) E_G (τ.1 : C(TotalSpace G P, G)) := by rfl

end SmoothGaugeGroups

section SmoothGaugeGroupIso

variable (E_B E_G B G : Type*)
  [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
  [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
  [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]

section WithBundle

variable (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
  [ChartedSpace (E_B × E_G) (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- **Automatic inverse smoothness for Fréchet principal bundle gauge transformations**. -/
theorem mem_smoothGaugeGroup_of_isSmooth
    [hFPB : IsFrechetPrincipalBundle E_B E_G B G P]
    {Φ : Bundle.PrincipalBundle.GaugeGroup G P}
    (hΦ : IsSmooth (E_B × E_G) (E_B × E_G) Φ.toHomeomorph) :
    Φ ∈ SmoothGaugeGroup E_B E_G B G P := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  have hΦ_eq : (fun x : TotalSpace G P ↦ (⟨x.proj, Φ.equivAt x.proj x.2⟩ : TotalSpace G P)) =
      Φ.toHomeomorph := funext fun x ↦ (PrincipalBundle.Equiv.toHomeomorph_apply Φ x).symm
  refine ⟨hΦ, ?_⟩
  have hτ := IsFrechetPrincipalBundle.isSmooth_division E_B E_G B G P
    (f := π G P) (p := fun x ↦ x.2) (q := fun x ↦ Φ.equivAt x.proj x.2)
    (IsSmooth.id (E := E_B × E_G)) (hΦ_eq ▸ hΦ)
  have hact := hFPB.isSmooth_smul.comp
    ((IsSmooth.id (E := E_B × E_G)).prodMk
      ((IsFrechetLieGroup.isSmooth_inv (E := E_G) (G := G)).comp hτ))
  have heq : (Φ.toHomeomorph.symm : TotalSpace G P → TotalSpace G P) =
      (fun p : TotalSpace G P × G ↦ (⟨p.1.proj, op p.2 • p.1.2⟩ : TotalSpace G P)) ∘
        fun x : TotalSpace G P ↦ (id x, ((fun g : G ↦ g⁻¹) ∘ fun y ↦
          PrincipalBundle.division G y.2 (Φ.equivAt y.proj y.2)) x) := by
    funext ⟨b, p⟩
    rw [PrincipalBundle.Equiv.toHomeomorph_symm_apply]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    apply (Φ.equivAt b).injective; dsimp only [Function.comp_apply, id_eq]
    rw [Equiv.apply_symm_apply, Φ.equivAt_op_smul]
    set d := PrincipalBundle.division G p (Φ.equivAt b p)
    have hd : op d • p = Φ.equivAt b p := PrincipalBundle.smul_division p (Φ.equivAt b p)
    rw [← hd, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact heq ▸ hact

/-- **Canonical smooth gauge group isomorphism**:
`SmoothGaugeGroup E_B E_G B G P ≃* smoothConjEquivariantSubgroup E_B E_G B G P`. -/
noncomputable def smoothGaugeGroupMulEquivConjEquivariant
    [hFPB : IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G] :
    SmoothGaugeGroup E_B E_G B G P ≃* smoothConjEquivariantSubgroup E_B E_G B G P where
  toFun Φ :=
    ⟨Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant Φ.1, by
      have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
      have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
      have hΦ_eq : (fun x : TotalSpace G P ↦
          (⟨x.proj, Φ.1.equivAt x.proj x.2⟩ : TotalSpace G P)) = Φ.1.toHomeomorph :=
        funext fun x ↦ (PrincipalBundle.Equiv.toHomeomorph_apply Φ.1 x).symm
      have heq : (Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant Φ.1 : TotalSpace G P →
        G) =
          fun x ↦ PrincipalBundle.division G x.2 (Φ.1.equivAt x.proj x.2) :=
        funext fun x ↦ Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_apply Φ.1 x
      rw [mem_smoothConjEquivariantSubgroup_iff, heq]
      exact IsFrechetPrincipalBundle.isSmooth_division E_B E_G B G P
        (f := π G P) (p := fun x ↦ x.2) (q := fun x ↦ Φ.1.equivAt x.proj x.2)
        (IsSmooth.id (E := E_B × E_G)) (hΦ_eq ▸ Φ.2.1)⟩
  invFun τ :=
    ⟨Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.symm τ.1, by
      have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
      have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
      let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
      have heq : ((Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.symm τ.1).toHomeomorph :
          TotalSpace G P → TotalSpace G P) =
          (fun p : TotalSpace G P × G ↦ (⟨p.1.proj, op p.2 • p.1.2⟩ : TotalSpace G P)) ∘
            fun x ↦ (id x, (τ.1 : C(TotalSpace G P, G)) x) := funext fun ⟨b, p⟩ ↦ by
        rw [PrincipalBundle.Equiv.toHomeomorph_apply,
          Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_apply]; rfl
      exact mem_smoothGaugeGroup_of_isSmooth E_B E_G B G P
        (heq ▸ hFPB.isSmooth_smul.comp ((IsSmooth.id (E := E_B × E_G)).prodMk τ.2))⟩
  left_inv Φ := Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.left_inv Φ.1)
  right_inv τ :=
    Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.right_inv τ.1)
  map_mul' Ψ Φ :=
    Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant.map_mul Ψ.1 Φ.1)

/-- Forward evaluation of `smoothGaugeGroupMulEquivConjEquivariant`. -/
@[simp, grind =]
theorem smoothGaugeGroupMulEquivConjEquivariant_apply
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    (Φ : SmoothGaugeGroup E_B E_G B G P) (x : TotalSpace G P) :
    ((smoothGaugeGroupMulEquivConjEquivariant E_B E_G B G P Φ).1 :
      C(TotalSpace G P, G)) x = PrincipalBundle.division G x.2 (Φ.1.equivAt x.proj x.2) :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_apply Φ.1 x

/-- Fiberwise evaluation of the inverse of `smoothGaugeGroupMulEquivConjEquivariant`. -/
@[simp, grind =]
theorem smoothGaugeGroupMulEquivConjEquivariant_symm_apply
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    (τ : smoothConjEquivariantSubgroup E_B E_G B G P) (b : B) (p : P b) :
    ((smoothGaugeGroupMulEquivConjEquivariant E_B E_G B G P).symm τ).1.equivAt b p =
      op ((τ.1 : C(TotalSpace G P, G)) ⟨b, p⟩) • p :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivConjEquivariant_symm_apply τ.1 b p

end WithBundle

/-- The trivial-bundle gauge isomorphism maps smooth gauge transformations to smooth maps. -/
theorem gaugeGroupTrivialMulEquiv_mem_smoothMapGroup
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] [IsTopologicalGroup G]
    {Φ : Bundle.PrincipalBundle.GaugeGroup G (Bundle.Trivial B G)}
    (hΦ : let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
      Φ ∈ SmoothGaugeGroup E_B E_G B G (Bundle.Trivial B G)) :
    Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv Φ ∈ SmoothMapGroup E_B E_G B G := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
  let instFPB := isFrechetPrincipalBundle_trivial E_B E_G B G
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization B G) := ⟨Set.mem_singleton _⟩
  have htoProd : IsSmooth (E_B × E_G) (E_B × E_G)
      (M := TotalSpace G (Bundle.Trivial B G)) (N := B × G) (Bundle.Trivial.trivialization B G) :=
    isSmoothOn_univ_iff.mp (instFPB.isSmoothOn_trivialization (Bundle.Trivial.trivialization B G))
  have hofProd : IsSmooth (E_B × E_G) (E_B × E_G)
      (M := B × G) (N := TotalSpace G (Bundle.Trivial B G))
      (Bundle.Trivial.trivialization B G).toOpenPartialHomeomorph.symm :=
    isSmoothOn_univ_iff.mp
      (instFPB.isSmoothOn_trivialization_symm (Bundle.Trivial.trivialization B G))
  rw [mem_smoothMapGroup_iff]
  have heq : (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv Φ : B → G) =
      Prod.snd ∘ (Bundle.Trivial.trivialization B G) ∘ Φ.toHomeomorph ∘
        (Bundle.Trivial.trivialization B G).toOpenPartialHomeomorph.symm ∘
          fun b : B ↦ (id b, (1 : G)) := funext fun b ↦ by
    rw [Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_apply]
    change Φ.equivAt b 1 = ((Bundle.Trivial.trivialization B G) (Φ.toHomeomorph ⟨b, (1 : G)⟩)).2
    rw [PrincipalBundle.Equiv.toHomeomorph_apply]; rfl
  exact heq ▸ (IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).comp
    (htoProd.comp (hΦ.1.comp (hofProd.comp
      ((IsSmooth.id (E := E_B)).prodMk (IsSmooth.const (E := E_B) (F := E_G) 1)))))

/-- The inverse trivial-bundle gauge isomorphism maps smooth maps to smooth gauge
transformations. -/
theorem gaugeGroupTrivialMulEquiv_symm_mem_smoothGaugeGroup
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] [IsTopologicalGroup G]
    {a : C(B, G)} (ha : a ∈ SmoothMapGroup E_B E_G B G) :
    let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
    Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.symm a ∈
      SmoothGaugeGroup E_B E_G B G (Bundle.Trivial B G) := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
  let instFPB := isFrechetPrincipalBundle_trivial E_B E_G B G
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization B G) := ⟨Set.mem_singleton _⟩
  have htoProd : IsSmooth (E_B × E_G) (E_B × E_G)
      (M := TotalSpace G (Bundle.Trivial B G)) (N := B × G) (Bundle.Trivial.trivialization B G) :=
    isSmoothOn_univ_iff.mp (instFPB.isSmoothOn_trivialization (Bundle.Trivial.trivialization B G))
  have hofProd : IsSmooth (E_B × E_G) (E_B × E_G)
      (M := B × G) (N := TotalSpace G (Bundle.Trivial B G))
      (Bundle.Trivial.trivialization B G).toOpenPartialHomeomorph.symm :=
    isSmoothOn_univ_iff.mp
      (instFPB.isSmoothOn_trivialization_symm (Bundle.Trivial.trivialization B G))
  have heq : ((Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.symm a).toHomeomorph :
      TotalSpace G (Bundle.Trivial B G) → TotalSpace G (Bundle.Trivial B G)) =
      (Bundle.Trivial.trivialization B G).toOpenPartialHomeomorph.symm ∘
        fun x : TotalSpace G (Bundle.Trivial B G) ↦
          (x.proj, ((fun p : G × G ↦ p.1 * p.2) ∘ fun y ↦
            ((a ∘ π G (Bundle.Trivial B G)) y,
              (Prod.snd ∘ Bundle.Trivial.trivialization B G) y)) x) := funext fun ⟨b, g⟩ ↦ by
    rw [PrincipalBundle.Equiv.toHomeomorph_apply,
      Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_symm_apply]; rfl
  exact mem_smoothGaugeGroup_of_isSmooth E_B E_G B G (Bundle.Trivial B G)
    (heq ▸ hofProd.comp (instFPB.isSmooth_proj.prodMk
      ((IsFrechetLieGroup.isSmooth_mul (E := E_G) (G := G)).comp
        ((ha.comp instFPB.isSmooth_proj).prodMk
          ((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).comp htoProd)))))

/-- **Trivial smooth Fréchet gauge group identification**:
`SmoothGaugeGroup E_B E_G B G (Bundle.Trivial B G) ≃* SmoothMapGroup E_B E_G B G`. -/
noncomputable def smoothGaugeGroupTrivialMulEquiv
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] [IsTopologicalGroup G] :
    let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
    SmoothGaugeGroup E_B E_G B G (Bundle.Trivial B G) ≃* SmoothMapGroup E_B E_G B G :=
  let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
  { toFun := fun Φ ↦
      ⟨Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv Φ.1,
        gaugeGroupTrivialMulEquiv_mem_smoothMapGroup E_B E_G B G Φ.2⟩
    invFun := fun a ↦
      ⟨Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.symm a.1,
        gaugeGroupTrivialMulEquiv_symm_mem_smoothGaugeGroup E_B E_G B G a.2⟩
    left_inv := fun Φ ↦ Subtype.ext (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.left_inv Φ.1)
    right_inv := fun a ↦
      Subtype.ext (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.right_inv a.1)
    map_mul' := fun Ψ Φ ↦
      Subtype.ext (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.map_mul Ψ.1 Φ.1) }

/-- Definitional unfolding of `smoothGaugeGroupTrivialMulEquiv`. -/
theorem smoothGaugeGroupTrivialMulEquiv_def
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] [IsTopologicalGroup G] :
    let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
    smoothGaugeGroupTrivialMulEquiv E_B E_G B G =
      { toFun := fun Φ ↦
          ⟨Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv Φ.1,
            gaugeGroupTrivialMulEquiv_mem_smoothMapGroup E_B E_G B G Φ.2⟩
        invFun := fun a ↦
          ⟨Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.symm a.1,
            gaugeGroupTrivialMulEquiv_symm_mem_smoothGaugeGroup E_B E_G B G a.2⟩
        left_inv := fun Φ ↦
          Subtype.ext (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.left_inv Φ.1)
        right_inv := fun a ↦
          Subtype.ext (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.right_inv a.1)
        map_mul' := fun Ψ Φ ↦
          Subtype.ext (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv.map_mul Ψ.1 Φ.1) } := by
  let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
  refine MulEquiv.ext fun Φ ↦ Subtype.ext (ContinuousMap.ext fun b ↦ ?_)
  exact (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_apply Φ.1 b).trans
    (Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_apply Φ.1 b).symm

/-- Forward evaluation of `smoothGaugeGroupTrivialMulEquiv`. -/
@[simp, grind =]
theorem smoothGaugeGroupTrivialMulEquiv_apply
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] [IsTopologicalGroup G]
    (Φ : let _ := principalChartedSpace E_B E_G B G (Bundle.Trivial B G)
      SmoothGaugeGroup E_B E_G B G (Bundle.Trivial B G))
    (b : B) :
    ((smoothGaugeGroupTrivialMulEquiv E_B E_G B G Φ).1 : C(B, G)) b =
      Φ.1.equivAt b 1 :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_apply Φ.1 b

/-- Inverse fiberwise evaluation of `smoothGaugeGroupTrivialMulEquiv`. -/
@[simp, grind =]
theorem smoothGaugeGroupTrivialMulEquiv_symm_apply
    [IsSmoothFrechetManifold E_B B] [IsFrechetLieGroup E_G G] [IsTopologicalGroup G]
    (a : SmoothMapGroup E_B E_G B G) (b : B) (g : Bundle.Trivial B G b) :
    ((smoothGaugeGroupTrivialMulEquiv E_B E_G B G).symm a).1.equivAt b g =
      a.1 b * g :=
  Bundle.PrincipalBundle.gaugeGroupTrivialMulEquiv_symm_apply a.1 b g

end SmoothGaugeGroupIso

section AbelianSmoothGaugeGroup

/-- For commutative `G`, the abelian gauge isomorphism maps smooth gauge transformations to
smooth maps. -/
theorem gaugeGroupMulEquivContinuousMapOfComm_mem_smoothMapGroup (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [hFPB : IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    {Φ : Bundle.PrincipalBundle.GaugeGroup G P} (hΦ : Φ ∈ SmoothGaugeGroup E_B E_G B G P) :
    Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm Φ ∈
      SmoothMapGroup E_B E_G B G := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  rw [mem_smoothMapGroup_iff, isSmooth_iff]; intro b₀
  let e := trivializationAt G P b₀
  have hsec := (hFPB.isSmoothOn_trivialization_symm e).comp
    (((IsSmooth.id (E := E_B)).prodMk
      (IsSmooth.const (E := E_B) (F := E_G) 1)).isSmoothOn e.baseSet)
    fun _ hb ↦ by rw [e.mem_target]; exact hb
  have hτ := (smoothGaugeGroupMulEquivConjEquivariant E_B E_G B G P ⟨Φ, hΦ⟩).2
  refine isSmoothOn_iff.mp (((hτ.isSmoothOn Set.univ).comp hsec
    (mapsTo_univ _ _)).congr_of_isOpen e.open_baseSet fun b hb ↦ ?_)
    b₀ (mem_baseSet_trivializationAt G P b₀)
  rw [Function.comp_apply, Function.comp_apply]; dsimp only [id_eq]
  rw [← e.mk_symm hb 1, smoothGaugeGroupMulEquivConjEquivariant_apply E_B E_G B G P ⟨Φ, hΦ⟩]
  exact Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply Φ b (e.symm b 1)

/-- For commutative `G`, the inverse abelian gauge isomorphism maps smooth maps to smooth gauge
transformations. -/
theorem gaugeGroupMulEquivContinuousMapOfComm_symm_mem_smoothGaugeGroup (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [hEB : IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [hEG : IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [hFPB : IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    {f : C(B, G)} (hf : f ∈ SmoothMapGroup E_B E_G B G) :
    Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.symm f ∈
      SmoothGaugeGroup E_B E_G B G P := by
  have := hEB.isUniformAddGroup; have := hEG.isUniformAddGroup
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  have heq : ((Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.symm f).toHomeomorph :
      TotalSpace G P → TotalSpace G P) =
      (fun p : TotalSpace G P × G ↦ (⟨p.1.proj, op p.2 • p.1.2⟩ : TotalSpace G P)) ∘
        fun x ↦ (id x, (f ∘ π G P) x) := funext fun ⟨b, p⟩ ↦ by
    rw [PrincipalBundle.Equiv.toHomeomorph_apply,
      Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_symm_apply]; rfl
  exact mem_smoothGaugeGroup_of_isSmooth E_B E_G B G P (heq ▸ hFPB.isSmooth_smul.comp
    ((IsSmooth.id (E := E_B × E_G)).prodMk (hf.comp hFPB.isSmooth_proj)))

/-- **Abelian smooth Fréchet gauge group identification**: for commutative `G`,
`SmoothGaugeGroup E_B E_G B G P ≃* SmoothMapGroup E_B E_G B G`. -/
noncomputable def smoothGaugeGroupMulEquivSmoothMapOfComm (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G] :
    SmoothGaugeGroup E_B E_G B G P ≃* SmoothMapGroup E_B E_G B G where
  toFun Φ :=
    ⟨Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm Φ.1,
      gaugeGroupMulEquivContinuousMapOfComm_mem_smoothMapGroup E_B E_G B G P Φ.2⟩
  invFun f :=
    ⟨Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.symm f.1,
      gaugeGroupMulEquivContinuousMapOfComm_symm_mem_smoothGaugeGroup E_B E_G B G P f.2⟩
  left_inv Φ :=
    Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.left_inv Φ.1)
  right_inv f :=
    Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.right_inv f.1)
  map_mul' := fun Ψ Φ ↦
    Subtype.ext
      (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.map_mul Ψ.1 Φ.1)

/-- Definitional unfolding of `smoothGaugeGroupMulEquivSmoothMapOfComm`. -/
theorem smoothGaugeGroupMulEquivSmoothMapOfComm_def (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G] :
    smoothGaugeGroupMulEquivSmoothMapOfComm E_B E_G B G P =
      { toFun := fun (Φ : SmoothGaugeGroup E_B E_G B G P) ↦
          ⟨Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm Φ.1,
            gaugeGroupMulEquivContinuousMapOfComm_mem_smoothMapGroup E_B E_G B G P Φ.2⟩
        invFun := fun (f : SmoothMapGroup E_B E_G B G) ↦
          ⟨Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.symm f.1,
            gaugeGroupMulEquivContinuousMapOfComm_symm_mem_smoothGaugeGroup E_B E_G B G P f.2⟩
        left_inv := fun (Φ : SmoothGaugeGroup E_B E_G B G P) ↦
          Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.left_inv Φ.1)
        right_inv := fun (f : SmoothMapGroup E_B E_G B G) ↦
          Subtype.ext (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.right_inv f.1)
        map_mul' := fun (Ψ Φ : SmoothGaugeGroup E_B E_G B G P) ↦
          Subtype.ext
            (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.map_mul Ψ.1 Φ.1) } := by
  refine MulEquiv.ext fun Φ ↦
    Subtype.ext (ContinuousMap.ext fun b ↦ ?_)
  exact (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply Φ.1 b
    ((FiberBundle.homeomorphAt G P b).symm 1)).trans
    (Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply Φ.1 b
      ((FiberBundle.homeomorphAt G P b).symm 1)).symm

/-- Forward evaluation of `smoothGaugeGroupMulEquivSmoothMapOfComm` at the canonical local section
point `(FiberBundle.homeomorphAt G P b).symm 1`. -/
@[simp, grind =]
theorem smoothGaugeGroupMulEquivSmoothMapOfComm_apply (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    (Φ : SmoothGaugeGroup E_B E_G B G P) (b : B) :
    ((smoothGaugeGroupMulEquivSmoothMapOfComm E_B E_G B G P Φ).1 : C(B, G)) b =
      PrincipalBundle.division (P := P) G ((FiberBundle.homeomorphAt G P b).symm 1)
        (Φ.1.equivAt b ((FiberBundle.homeomorphAt G P b).symm 1)) :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply Φ.1 b
    ((FiberBundle.homeomorphAt G P b).symm 1)

/-- Fiber-point-independent evaluation of `smoothGaugeGroupMulEquivSmoothMapOfComm`. -/
theorem smoothGaugeGroupMulEquivSmoothMapOfComm_apply_eq_division (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    (Φ : SmoothGaugeGroup E_B E_G B G P) (b : B) (p : P b) :
    ((smoothGaugeGroupMulEquivSmoothMapOfComm E_B E_G B G P Φ).1 : C(B, G)) b =
      PrincipalBundle.division (P := P) G p (Φ.1.equivAt b p) :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply Φ.1 b p

/-- Inverse fiberwise evaluation of `smoothGaugeGroupMulEquivSmoothMapOfComm`. -/
@[simp, grind =]
theorem smoothGaugeGroupMulEquivSmoothMapOfComm_symm_apply (E_B E_G B G : Type*)
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [TopologicalSpace B] [ChartedSpace E_B B]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetPrincipalBundle E_B E_G B G P] [IsTopologicalGroup G]
    (f : SmoothMapGroup E_B E_G B G) (b : B) (p : P b) :
    ((smoothGaugeGroupMulEquivSmoothMapOfComm E_B E_G B G P).symm
      f).1.equivAt b p = op (f.1 b) • p :=
  Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_symm_apply f.1 b p

end AbelianSmoothGaugeGroup

section Witnesses

/-- Infinite-dimensional non-degenerate witness: over `B = ℕ → ℝ` with structure group
`G = Multiplicative (ℕ → ℝ)` (equipped with the induced product Fréchet topology and singleton
chart `Multiplicative.toAdd`), `Bundle.Trivial (ℕ → ℝ) (Multiplicative (ℕ → ℝ))` satisfies
`IsFrechetPrincipalBundle`, `¬ Module.Finite ℝ (ℕ → ℝ)`, and admits a non-identity smooth gauge
transformation `Φ ≠ 1`. -/
theorem frechetPrincipalBundle_natPi_gaugeGroup_witness :
    let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
      TopologicalSpace.induced Multiplicative.toAdd inferInstance
    let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        continuous_toFun := continuous_induced_dom,
        continuous_invFun := continuous_induced_rng.mpr continuous_id }
    let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
      chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
    have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    let tP := @Bundle.Trivial.topologicalSpace (ℕ → ℝ) (Multiplicative (ℕ → ℝ)) _ tG
    let fbP := @Bundle.Trivial.fiberBundle (ℕ → ℝ) (Multiplicative (ℕ → ℝ)) _ tG
    let csP := @principalChartedSpace (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      _ _ _ _ tG csG (Bundle.Trivial (ℕ → ℝ) (Multiplicative (ℕ → ℝ))) tP _ fbP
    @IsFrechetPrincipalBundle (ℕ → ℝ) _ _ _ hNat (ℕ → ℝ) _ _ _ hNat
      (ℕ → ℝ) _ _ (Multiplicative (ℕ → ℝ)) _ tG csG
      (Bundle.Trivial (ℕ → ℝ) (Multiplicative (ℕ → ℝ))) tP csP _ fbP _ ∧
      ¬ Module.Finite ℝ (ℕ → ℝ) ∧
      ∃ Φ : @SmoothGaugeGroup (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
        _ _ _ hNat _ _ _ hNat _ tG
        (Bundle.Trivial (ℕ → ℝ) (Multiplicative (ℕ → ℝ))) tP csP _, Φ ≠ 1 := by
  let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
    TopologicalSpace.induced Multiplicative.toAdd inferInstance
  let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
    chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  have hInf := isInfiniteDimRegularFrechetLieGroup_natPi_multiplicative
  rw [@isInfiniteDimRegularFrechetLieGroup_iff (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG
    (AbelianFrechetLie (ℕ → ℝ)) _ _ _] at hInf
  obtain ⟨hReg, hNotFin⟩ := hInf
  have hLieG : @IsFrechetLieGroup (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG :=
    hReg.toIsFrechetLieGroup
  have hTopG : @IsTopologicalGroup (Multiplicative (ℕ → ℝ)) tG _ :=
    @IsFrechetLieGroup.isTopologicalGroup (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG hLieG
  refine ⟨@isFrechetPrincipalBundle_trivial (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      _ _ _ hNat _ _ _ hNat _ _ _ tG csG _ hLieG, hNotFin, ?_⟩
  let g₀ : Multiplicative (ℕ → ℝ) := Multiplicative.ofAdd (fun _ : ℕ ↦ (1 : ℝ))
  let c : @ContinuousMap (ℕ → ℝ) (Multiplicative (ℕ → ℝ)) _ tG :=
    @ContinuousMap.const (ℕ → ℝ) (Multiplicative (ℕ → ℝ)) _ tG g₀
  have := hNat.isUniformAddGroup
  have htopNat : IsTopologicalAddGroup (ℕ → ℝ) := inferInstance
  have hc : c ∈ @SmoothMapGroup (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      _ _ _ hNat _ _ _ hNat _ _ _ tG csG hLieG hTopG :=
    @IsSmooth.const (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      _ _ _ _ _ _ htopNat _ _ _ tG csG g₀
  let a : @SmoothMapGroup (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      _ _ _ hNat _ _ _ hNat _ _ _ tG csG hLieG hTopG := ⟨c, hc⟩
  let Φ := (@smoothGaugeGroupTrivialMulEquiv (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
    _ _ _ hNat _ _ _ hNat _ _ _ tG csG _ hLieG hTopG).symm a
  refine ⟨Φ, fun hΦ ↦ ?_⟩
  have hlhs : Φ.1.equivAt (0 : ℕ → ℝ) (1 : Multiplicative (ℕ → ℝ)) =
      a.1 (0 : ℕ → ℝ) * (1 : Multiplicative (ℕ → ℝ)) :=
    @smoothGaugeGroupTrivialMulEquiv_symm_apply (ℕ → ℝ) (ℕ → ℝ) (ℕ → ℝ) (Multiplicative (ℕ → ℝ))
      _ _ _ hNat _ _ _ hNat _ _ _ tG csG _ hLieG hTopG a (0 : ℕ → ℝ)
      (1 : Multiplicative (ℕ → ℝ))
  have hmid : Φ.1.equivAt (0 : ℕ → ℝ) (1 : Multiplicative (ℕ → ℝ)) =
      (1 : Multiplicative (ℕ → ℝ)) :=
    (congrArg (fun Ψ ↦ Ψ.1.equivAt (0 : ℕ → ℝ) (1 : Multiplicative (ℕ → ℝ))) hΦ).trans
      (@Bundle.PrincipalBundle.GaugeGroup.one_equivAt (Multiplicative (ℕ → ℝ)) _ tG (ℕ → ℝ)
        (Bundle.Trivial (ℕ → ℝ) (Multiplicative (ℕ → ℝ))) _ _
        (0 : ℕ → ℝ) (1 : Multiplicative (ℕ → ℝ)))
  have h0 : a.1 (0 : ℕ → ℝ) = (1 : Multiplicative (ℕ → ℝ)) := by
    simpa [mul_one] using hlhs.symm.trans hmid
  have h1 := congrArg (fun g : Multiplicative (ℕ → ℝ) ↦ Multiplicative.toAdd g 0) h0
  simp [a, c, g₀] at h1

end Witnesses

end FrechetLie
