module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.WithTopology

import TauCeti.Topology.Maps.FiniteSheets
import TauCeti.Topology.Maps.LocalSections

/-!
# Closed Quotient Maps, Saturated Sets, and Local-Section Quotients

This module bridges `TauCeti.Topology.Maps.OpenQuotient`, `TauCeti.Topology.Maps.LocalSections`,
`TauCeti.Topology.Maps.FiniteSheets`, `TauCeti.Topology.Maps.IsEmpty`, and
`Mathlib.Topology.Maps.OpenQuotient`, developing the dual theory of closed quotient maps, the
topological operator calculus on saturated sets across quotient, open quotient, and closed quotient
maps, quotient criteria from continuous local sections, pairwise-disjoint finite sheet shrinking in
Hausdorff total spaces, and concrete real-line separation witnesses.

## Main declarations

* `IsClosedQuotientMap`, `isClosedQuotientMap_iff`: predicate for surjective continuous closed maps
  `f : X → Y`, dual to `IsOpenQuotientMap`.
* `IsClosedQuotientMap.surjective`, `IsClosedQuotientMap.continuous`,
  `IsClosedQuotientMap.isClosedMap`, `IsClosedQuotientMap.isQuotientMap`,
  `IsClosedQuotientMap.iff_isClosedMap_isQuotientMap`,
  `IsClosedQuotientMap.of_isClosedMap_isQuotientMap`: structural projections and equivalence with
  closed quotient maps.
* `IsProperMap.isClosedQuotientMap`, `IsClosedQuotientMap.id`,
  `IsHomeomorph.isClosedQuotientMap`, `Homeomorph.isClosedQuotientMap`,
  `IsClosedQuotientMap.comp`, `IsClosedQuotientMap.of_comp`, `IsClosedQuotientMap.of_comp_iff`,
  `IsClosedQuotientMap.continuous_comp_iff`, `IsClosedQuotientMap.isClosedMap_iff`,
  `Homeomorph.isClosedQuotientMap_comp_iff`, `Homeomorph.comp_isClosedQuotientMap_iff`,
  `IsClosedQuotientMap.restrictPreimage`: proper surjections, composition, cancellation, and
  target restriction for closed quotient maps.
* `IsClosedQuotientMap.comap_nhds_eq`, `IsClosedQuotientMap.comap_nhdsSet_eq`,
  `IsClosedQuotientMap.closure_image_eq`: neighborhood-pullback and closure formulas.
* `IsClosedQuotientMap.t1Space`, `IsClosedQuotientMap.normalSpace`,
  `IsClosedQuotientMap.t4Space`: preservation of $T_1$, normality (Willard's theorem via
  `Set.kernImage`), and $T_4$ separation along closed quotient maps.
* `Topology.IsQuotientMap.isOpen_image_iff_of_preimage_image_eq`,
  `Topology.IsQuotientMap.isClosed_image_iff_of_preimage_image_eq`,
  `IsOpenQuotientMap.closure_image_of_preimage_image_eq`,
  `IsOpenQuotientMap.interior_image_of_preimage_image_eq`,
  `IsClosedQuotientMap.interior_image_of_preimage_image_eq`,
  `IsClosedQuotientMap.frontier_image_of_preimage_image_eq`: open, closed, closure, interior, and
  frontier formulas for saturated sets `π ⁻¹' (π '' A) = A` (complementing
  `IsOpenQuotientMap.frontier_image_of_preimage_image_eq`).
* `IsOpenQuotientMap.of_local_sections`, `Topology.IsQuotientMap.of_target_local_sections`,
  `exists_isOpen_pairwiseDisjoint_lift_of_finite_sheets`: open and general quotient criteria from
  local sections (extending `IsOpenMap.of_local_sections`) and pairwise-disjoint finite sheet
  shrinking in Hausdorff spaces (extending `TauCeti.exists_isOpen_lift_mem_of_finite_sheets`).
* `clampingZeroIci`, `isClosedQuotientMap_clampingZeroIci`, `not_isOpenMap_clampingZeroIci`,
  `not_isOpenQuotientMap_clampingZeroIci`, `preimage_image_Iic_zero_clampingZeroIci`,
  `interior_image_Iic_zero_clampingZeroIci`, `image_interior_Iic_zero_clampingZeroIci`,
  `interior_image_Iic_zero_ne_image_interior_clampingZeroIci`,
  `not_isClosedMap_fst_real`, `not_isClosedQuotientMap_fst_real`,
  `not_isClosedQuotientMap_const_zero_real`,
  `continuous_and_isClosedMap_and_not_isClosedQuotientMap_const_zero_real`,
  `foldRealWithDiscrete`, `isQuotientMap_foldRealWithDiscrete`,
  `not_isOpenMap_foldRealWithDiscrete`, `not_isClosedMap_foldRealWithDiscrete`,
  `exists_isClosedQuotientMap_nontrivial`, `exists_not_isClosedQuotientMap_nontrivial`: concrete
  nontrivial separation and nonvacuity witnesses.
-/

@[expose] public section

open Filter Function Set Topology

/-! ### Closed quotient maps -/

section ClosedQuotientBasic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is a *closed quotient map* if it is surjective,
continuous, and sends closed sets to closed sets. Equivalently, `f` is both a closed map and a
quotient map (`IsClosedQuotientMap.iff_isClosedMap_isQuotientMap`). -/
def IsClosedQuotientMap (f : X → Y) : Prop :=
  Function.Surjective f ∧ Continuous f ∧ IsClosedMap f

/-- Definitional characterization of `IsClosedQuotientMap`. -/
@[simp, grind =]
lemma isClosedQuotientMap_iff {f : X → Y} :
    IsClosedQuotientMap f ↔ Function.Surjective f ∧ Continuous f ∧ IsClosedMap f :=
  Iff.rfl

namespace IsClosedQuotientMap

variable {f : X → Y}

/-- A closed quotient map is surjective. -/
theorem surjective (h : IsClosedQuotientMap f) : Function.Surjective f :=
  h.1

/-- A closed quotient map is continuous. -/
theorem continuous (h : IsClosedQuotientMap f) : Continuous f :=
  h.2.1

/-- A closed quotient map is a closed map. -/
theorem isClosedMap (h : IsClosedQuotientMap f) : IsClosedMap f :=
  h.2.2

/-- Every closed quotient map is a topological quotient map. -/
theorem isQuotientMap (h : IsClosedQuotientMap f) : Topology.IsQuotientMap f :=
  h.isClosedMap.isQuotientMap h.continuous h.surjective

/-- A map is a closed quotient map if and only if it is both a closed map and a quotient map. -/
theorem iff_isClosedMap_isQuotientMap :
    IsClosedQuotientMap f ↔ IsClosedMap f ∧ Topology.IsQuotientMap f :=
  ⟨fun h ↦ ⟨h.isClosedMap, h.isQuotientMap⟩, fun ⟨hc, hq⟩ ↦ ⟨hq.surjective, hq.continuous, hc⟩⟩

/-- A closed map that is also a quotient map is a closed quotient map. -/
theorem of_isClosedMap_isQuotientMap (hc : IsClosedMap f) (hq : Topology.IsQuotientMap f) :
    IsClosedQuotientMap f :=
  iff_isClosedMap_isQuotientMap.mpr ⟨hc, hq⟩

/-- The identity map on any topological space is a closed quotient map. -/
protected theorem id : IsClosedQuotientMap (id : X → X) :=
  ⟨surjective_id, continuous_id, .id⟩

/-- Closed quotient maps are closed under composition. -/
theorem comp {g : Y → Z} (hg : IsClosedQuotientMap g) (hf : IsClosedQuotientMap f) :
    IsClosedQuotientMap (g ∘ f) :=
  ⟨hg.surjective.comp hf.surjective, hg.continuous.comp hf.continuous,
    hg.isClosedMap.comp hf.isClosedMap⟩

/-- If `g ∘ f` is a closed quotient map with `f` continuous and surjective and `g` continuous,
then `g` is a closed quotient map. -/
theorem of_comp {g : Y → Z} (hf : Continuous f) (f_surj : Function.Surjective f)
    (hg : Continuous g) (h : IsClosedQuotientMap (g ∘ f)) : IsClosedQuotientMap g :=
  ⟨.of_comp h.surjective, hg, .of_comp_surjective f_surj hf h.isClosedMap⟩

/-- Along a closed quotient map `f : X → Y`, `g ∘ f` is a closed quotient map if and only if `g`
is a closed quotient map. -/
theorem of_comp_iff {g : Y → Z} (hf : IsClosedQuotientMap f) :
    IsClosedQuotientMap (g ∘ f) ↔ IsClosedQuotientMap g :=
  ⟨fun h ↦ .of_comp hf.continuous hf.surjective
    (hf.isQuotientMap.continuous_iff.mpr h.continuous) h, fun hg ↦ hg.comp hf⟩

/-- Precomposing with a closed quotient map `f : X → Y` preserves and reflects continuity. -/
theorem continuous_comp_iff (h : IsClosedQuotientMap f) {g : Y → Z} :
    Continuous (g ∘ f) ↔ Continuous g :=
  h.isQuotientMap.continuous_iff.symm

/-- Along a closed quotient map `f : X → Y`, `g : Y → Z` is a closed map if and only if `g ∘ f` is
a closed map. -/
theorem isClosedMap_iff (hf : IsClosedQuotientMap f) {g : Y → Z} :
    IsClosedMap g ↔ IsClosedMap (g ∘ f) :=
  ⟨fun hg ↦ hg.comp hf.isClosedMap,
    fun h ↦ .of_comp_surjective hf.surjective hf.continuous h⟩

/-- Restricting the target of a closed quotient map `f : X → Y` to any subset `s : Set Y` yields a
closed quotient map `s.restrictPreimage f : f ⁻¹' s → s`. -/
theorem restrictPreimage (hf : IsClosedQuotientMap f) (s : Set Y) :
    IsClosedQuotientMap (s.restrictPreimage f) :=
  ⟨hf.surjective.restrictPreimage s, hf.continuous.restrictPreimage,
    hf.isClosedMap.restrictPreimage s⟩

/-- Pulling back the neighborhood filter of `y` along a closed quotient map `f` gives the
neighborhood filter of the fiber `f ⁻¹' {y}`. -/
theorem comap_nhds_eq (hf : IsClosedQuotientMap f) (y : Y) :
    comap f (𝓝 y) = 𝓝ˢ (f ⁻¹' {y}) :=
  hf.isClosedMap.comap_nhds_eq hf.continuous y

/-- Pulling back the set neighborhood filter `𝓝ˢ s` along a closed quotient map `f` gives
`𝓝ˢ (f ⁻¹' s)`. -/
theorem comap_nhdsSet_eq (hf : IsClosedQuotientMap f) (s : Set Y) :
    comap f (𝓝ˢ s) = 𝓝ˢ (f ⁻¹' s) :=
  hf.isClosedMap.comap_nhdsSet_eq hf.continuous s

/-- A closed quotient map commutes with topological closure on all subsets of the domain. -/
theorem closure_image_eq (hf : IsClosedQuotientMap f) (s : Set X) :
    closure (f '' s) = f '' closure s :=
  hf.isClosedMap.closure_image_eq_of_continuous hf.continuous s

/-- The codomain of a closed quotient map out of a $T_1$ space is $T_1$. -/
theorem t1Space [T1Space X] (hf : IsClosedQuotientMap f) : T1Space Y :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hf.surjective y
    rw [← image_singleton]
    exact hf.isClosedMap {x} isClosed_singleton⟩

/-- Willard's normality transfer theorem: the codomain of a closed quotient map out of a normal
space is normal. Disjoint closed sets in `Y` pull back to disjoint closed sets in `X`, separate by
disjoint opens `U` and `V`, and descend via `Set.kernImage f U` and `Set.kernImage f V`. -/
theorem normalSpace [NormalSpace X] (hf : IsClosedQuotientMap f) : NormalSpace Y where
  normal s t hs ht hst := by
    obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ :=
      normal_separation (hs.preimage hf.continuous) (ht.preimage hf.continuous)
        (hst.preimage f)
    refine ⟨Set.kernImage f U, Set.kernImage f V,
      isClosedMap_iff_kernImage.mp hf.isClosedMap hUo,
      isClosedMap_iff_kernImage.mp hf.isClosedMap hVo,
      subset_kernImage_iff.mpr hsU, subset_kernImage_iff.mpr htV, ?_⟩
    rw [Set.disjoint_left]
    intro y hyU hyV
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact Set.disjoint_left.mp hUV (hyU rfl) (hyV rfl)

/-- The codomain of a closed quotient map out of a $T_4$ space is $T_4$. -/
theorem t4Space [T4Space X] (hf : IsClosedQuotientMap f) : T4Space Y :=
  have := hf.t1Space
  have := hf.normalSpace
  inferInstance

end IsClosedQuotientMap

/-- Every surjective proper map is a closed quotient map. -/
theorem IsProperMap.isClosedQuotientMap {f : X → Y} (hf : IsProperMap f)
    (hsurj : Function.Surjective f) : IsClosedQuotientMap f :=
  ⟨hsurj, hf.continuous, hf.isClosedMap⟩

/-- Every bundled homeomorphism is a closed quotient map. -/
protected theorem Homeomorph.isClosedQuotientMap (h : X ≃ₜ Y) : IsClosedQuotientMap h :=
  ⟨h.surjective, h.continuous, h.isClosedMap⟩

/-- Every map satisfying `IsHomeomorph` is a closed quotient map. -/
theorem IsHomeomorph.isClosedQuotientMap {f : X → Y} (hf : IsHomeomorph f) :
    IsClosedQuotientMap f :=
  ⟨hf.surjective, hf.continuous, fun s hs ↦ by
    simpa only [hf.homeomorph_apply] using hf.homeomorph.isClosedMap s hs⟩

/-- Closed quotient maps are preserved and reflected under postcomposition with a homeomorphism.
Tagged `@[simp high]` so it simplifies before `isClosedQuotientMap_iff` expands the conjunction. -/
@[simp high]
theorem Homeomorph.isClosedQuotientMap_comp_iff (e : Y ≃ₜ Z) {f : X → Y} :
    IsClosedQuotientMap (e ∘ f) ↔ IsClosedQuotientMap f :=
  ⟨fun h ↦ by simpa [← Function.comp_assoc] using e.symm.isClosedQuotientMap.comp h,
    fun hf ↦ e.isClosedQuotientMap.comp hf⟩

/-- Closed quotient maps are preserved and reflected under precomposition with a homeomorphism.
Tagged `@[simp high]` so it simplifies before `isClosedQuotientMap_iff` expands the conjunction. -/
@[simp high]
theorem Homeomorph.comp_isClosedQuotientMap_iff (e : X ≃ₜ Y) {f : Y → Z} :
    IsClosedQuotientMap (f ∘ e) ↔ IsClosedQuotientMap f :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp e.symm.isClosedQuotientMap,
    fun hf ↦ hf.comp e.isClosedQuotientMap⟩

end ClosedQuotientBasic

/-! ### Saturated set calculus across quotient maps -/

section SaturatedSetHelpers

private lemma image_compl_eq_compl_image_of_preimage_image_eq {X Y : Type*} {π : X → Y}
    {A : Set X} (hsurj : Function.Surjective π) (hA : π ⁻¹' (π '' A) = A) :
    π '' Aᶜ = (π '' A)ᶜ := by
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  constructor
  · rintro ⟨x', hx'c, hx'⟩ hmem
    have hx'm : x' ∈ π ⁻¹' (π '' A) := by
      rw [mem_preimage, hx']
      exact hmem
    rw [hA] at hx'm
    exact hx'c hx'm
  · intro hnot
    exact ⟨x, fun hxA ↦ hnot (mem_image_of_mem π hxA), rfl⟩

end SaturatedSetHelpers

section SaturatedSetCalculus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} {A : Set X}

/-- Under a quotient map `π`, the image of a saturated set `A` (`π ⁻¹' (π '' A) = A`) is open if
and only if `A` is open. -/
theorem Topology.IsQuotientMap.isOpen_image_iff_of_preimage_image_eq
    (hπ : Topology.IsQuotientMap π) (hA : π ⁻¹' (π '' A) = A) :
    IsOpen (π '' A) ↔ IsOpen A := by
  rw [← hπ.isOpen_preimage, hA]

/-- Under a quotient map `π`, the image of a saturated set `A` (`π ⁻¹' (π '' A) = A`) is closed if
and only if `A` is closed. -/
theorem Topology.IsQuotientMap.isClosed_image_iff_of_preimage_image_eq
    (hπ : Topology.IsQuotientMap π) (hA : π ⁻¹' (π '' A) = A) :
    IsClosed (π '' A) ↔ IsClosed A := by
  rw [← hπ.isClosed_preimage, hA]

/-- Under an open quotient map `π`, the closure of the image of a saturated set `A` equals the
image of the closure of `A`. -/
theorem IsOpenQuotientMap.closure_image_of_preimage_image_eq (hπ : IsOpenQuotientMap π)
    (hA : π ⁻¹' (π '' A) = A) : closure (π '' A) = π '' closure A := by
  rw [← image_preimage_eq (closure (π '' A)) hπ.surjective,
    hπ.isOpenMap.preimage_closure_eq_closure_preimage hπ.continuous, hA]

/-- Under an open quotient map `π`, the interior of the image of a saturated set `A` equals the
image of the interior of `A`. -/
theorem IsOpenQuotientMap.interior_image_of_preimage_image_eq (hπ : IsOpenQuotientMap π)
    (hA : π ⁻¹' (π '' A) = A) : interior (π '' A) = π '' interior A := by
  rw [← image_preimage_eq (interior (π '' A)) hπ.surjective,
    hπ.isOpenMap.preimage_interior_eq_interior_preimage hπ.continuous, hA]

/-- Under a closed quotient map `π`, the interior of the image of a saturated set `A` equals the
small image `Set.kernImage π (interior A)` of the interior of `A`. -/
theorem IsClosedQuotientMap.interior_image_of_preimage_image_eq (hπ : IsClosedQuotientMap π)
    (hA : π ⁻¹' (π '' A) = A) : interior (π '' A) = Set.kernImage π (interior A) := by
  rw [Set.kernImage_eq_compl, ← closure_compl, ← hπ.closure_image_eq,
    image_compl_eq_compl_image_of_preimage_image_eq hπ.surjective hA,
    interior_eq_compl_closure_compl]

/-- Under a closed quotient map `π`, the frontier of the image of a saturated set `A` equals the
image of the frontier of `A` (dual to `IsOpenQuotientMap.frontier_image_of_preimage_image_eq`). -/
theorem IsClosedQuotientMap.frontier_image_of_preimage_image_eq (hπ : IsClosedQuotientMap π)
    (hA : π ⁻¹' (π '' A) = A) : frontier (π '' A) = π '' frontier A := by
  rw [frontier, frontier, hπ.closure_image_eq, hπ.interior_image_of_preimage_image_eq hA]
  ext y
  constructor
  · rintro ⟨⟨x₁, hx₁cl, rfl⟩, hynot⟩
    have hex : ∃ x₂, π x₂ = π x₁ ∧ x₂ ∉ interior A := by
      by_contra! hall
      exact hynot fun x₂ hx₂ ↦ hall x₂ hx₂
    obtain ⟨x₂, hx₂eq, hx₂not⟩ := hex
    by_cases hx₁A : x₁ ∈ A
    · have hx₂A : x₂ ∈ A := by
        have hm : x₂ ∈ π ⁻¹' (π '' A) := ⟨x₁, hx₁A, hx₂eq.symm⟩
        rwa [hA] at hm
      exact ⟨x₂, ⟨subset_closure hx₂A, hx₂not⟩, hx₂eq⟩
    · exact ⟨x₁, ⟨hx₁cl, fun hx₁i ↦ hx₁A (interior_subset hx₁i)⟩, rfl⟩
  · rintro ⟨x, ⟨hxcl, hxnot⟩, rfl⟩
    exact ⟨⟨x, hxcl, rfl⟩, fun hk ↦ hxnot (hk rfl)⟩

end SaturatedSetCalculus

/-! ### Local sections and finite sheet shrinking -/

section LocalSections

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- A continuous surjective map admitting a continuous local section through every point of its
domain is an open quotient map. -/
theorem IsOpenQuotientMap.of_local_sections (hcont : Continuous f) (hsurj : Function.Surjective f)
    (h : ∀ x, ∃ σ : Y → X, ContinuousAt σ (f x) ∧ σ (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (σ y) = y) :
    IsOpenQuotientMap f :=
  ⟨hsurj, hcont, IsOpenMap.of_local_sections h⟩

/-- A continuous map `f : X → Y` admitting a continuous local section near every point `y : Y` of
its target is automatically surjective and a quotient map (though not necessarily an open map; see
`isQuotientMap_foldRealWithDiscrete` and `not_isOpenMap_foldRealWithDiscrete`). -/
theorem Topology.IsQuotientMap.of_target_local_sections (hcont : Continuous f)
    (h : ∀ y : Y, ∃ σ : Y → X, ContinuousAt σ y ∧ ∀ᶠ y' in 𝓝 y, f (σ y') = y') :
    Topology.IsQuotientMap f := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hs ↦ isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_,
    fun hs ↦ hs.preimage hcont⟩, fun y ↦ ?_⟩
  · obtain ⟨σ, hσc, hσf⟩ := h y
    have hmem : σ y ∈ f ⁻¹' s := by
      rw [mem_preimage, hσf.self_of_nhds]
      exact hy
    filter_upwards [hσc (hs.mem_nhds hmem), hσf] with y' hy' hfy'
    rwa [mem_preimage, mem_preimage, hfy'] at hy'
  · obtain ⟨σ, _, hσf⟩ := h y
    exact ⟨σ y, hσf.self_of_nhds⟩

end LocalSections

section FiniteSheets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- In a Hausdorff total space `Y`, finitely many open sheets `S i` of `q : Y → X` over an open
base neighborhood `U ∋ x` containing distinct points `y i ∈ S i` in the fiber over `x` shrink to a
smaller open base neighborhood `W ⊆ U` of `x` whose lifted sheets `S i ∩ q ⁻¹' W` are open,
pairwise disjoint, and each mapped bijectively onto `W` by `q`. -/
theorem exists_isOpen_pairwiseDisjoint_lift_of_finite_sheets {q : Y → X} {x : X} {U : Set X}
    {I : Type*} [Finite I] (hxU : x ∈ U) (hU : IsOpen U) {S : I → Set Y} {y : I → Y}
    (hSo : ∀ i, IsOpen (S i)) (hSi : ∀ i, (S i).InjOn q) (hSim : ∀ i, q '' S i = U)
    (hSiff : ∀ i, ∀ W ⊆ U, IsOpen W ↔ IsOpen (q ⁻¹' W ∩ S i))
    (hyS : ∀ i, y i ∈ S i) (hyx : ∀ i, q (y i) = x) (hyinj : Function.Injective y) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ (∀ i, IsOpen (S i ∩ q ⁻¹' W)) ∧
      (Set.univ : Set I).PairwiseDisjoint (fun i ↦ S i ∩ q ⁻¹' W) ∧
      ∀ i, Set.BijOn q (S i ∩ q ⁻¹' W) W := by
  obtain ⟨V₀, hV₀, hV₀disj⟩ := (Set.finite_range y).t2_separation
  obtain ⟨W, hWo, hxW, hWU, hlift, hsub⟩ :=
    TauCeti.exists_isOpen_lift_mem_of_finite_sheets (V := fun i ↦ V₀ (y i)) hxU hU hSo hSi hSim
      hSiff (fun i ↦ (hV₀ (y i)).2) hyS (fun i ↦ (hV₀ (y i)).1) hyx
  refine ⟨W, hWo, hxW, hWU, fun i ↦ Set.inter_comm (S i) (q ⁻¹' W) ▸ (hSiff i W hWU).mp hWo, ?_,
    ?_⟩
  · intro i _ j _ hij
    have hdisj : Disjoint (V₀ (y i)) (V₀ (y j)) :=
      hV₀disj (mem_range_self i) (mem_range_self j) (hyinj.ne hij)
    exact hdisj.mono (fun z hz ↦ hsub i z hz.1 hz.2) (fun z hz ↦ hsub j z hz.1 hz.2)
  · intro i
    refine ⟨fun z hz ↦ hz.2, (hSi i).mono inter_subset_left, ?_⟩
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hlift i w hw
    exact ⟨z, ⟨hz.1, hw⟩, rfl⟩

end FiniteSheets

/-! ### Separation and nonvacuity witnesses -/

section Witnesses

private lemma not_isOpen_singleton_zero_Ici :
    ¬ IsOpen ({⟨0, le_rfl⟩} : Set (Set.Ici (0 : ℝ))) := by
  intro hopen
  rw [Topology.IsInducing.subtypeVal.isOpen_iff] at hopen
  obtain ⟨U, hUo, hUeq⟩ := hopen
  have h0U : (0 : ℝ) ∈ U := by
    have : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact mem_singleton _
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hhalf : ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hmem_half : (⟨ε / 2, (half_pos hε).le⟩ : Set.Ici (0 : ℝ)) ∈
      ({⟨0, le_rfl⟩} : Set (Set.Ici (0 : ℝ))) := by
    rw [← hUeq]
    exact hhalf
  rw [mem_singleton_iff, Subtype.ext_iff] at hmem_half
  linarith

private lemma not_isOpen_singleton_real (x : ℝ) : ¬ IsOpen ({x} : Set ℝ) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (mem_singleton x)
  have hmem : x + ε / 2 ∈ ({x} : Set ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  rw [mem_singleton_iff] at hmem
  linarith

/-- Clamping retraction `x ↦ max x 0` from `ℝ` onto the closed nonnegative ray `Set.Ici (0 : ℝ)`. -/
def clampingZeroIci : ℝ → Set.Ici (0 : ℝ) :=
  fun x ↦ ⟨max x 0, le_max_right x 0⟩

/-- Definitional expansion of `clampingZeroIci`. -/
lemma clampingZeroIci_def :
    clampingZeroIci = fun x : ℝ ↦ (⟨max x 0, le_max_right x 0⟩ : Set.Ici (0 : ℝ)) :=
  rfl

/-- Underlying real value of `clampingZeroIci x` is `max x 0`. -/
@[simp, grind =]
lemma clampingZeroIci_coe (x : ℝ) : (clampingZeroIci x : ℝ) = max x 0 :=
  rfl

/-- Evaluation formula for `clampingZeroIci` as a subtype element of `Set.Ici (0 : ℝ)`. -/
lemma clampingZeroIci_apply (x : ℝ) :
    clampingZeroIci x = ⟨max x 0, le_max_right x 0⟩ :=
  rfl

/-- The clamping retraction `clampingZeroIci : ℝ → Set.Ici (0 : ℝ)` is a closed quotient map. -/
theorem isClosedQuotientMap_clampingZeroIci : IsClosedQuotientMap clampingZeroIci := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext (max_eq_left hy)⟩,
    (continuous_id.max continuous_const).subtype_mk _, fun s hs ↦ ?_⟩
  rw [Topology.IsInducing.subtypeVal.isClosed_iff]
  by_cases hnon : (s ∩ Set.Iic 0).Nonempty
  · refine ⟨(s ∩ Set.Ici 0) ∪ {0}, (hs.inter isClosed_Ici).union isClosed_singleton, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_Ici, mem_singleton_iff, mem_image,
      Subtype.ext_iff, clampingZeroIci_coe]
    constructor
    · rintro (⟨hys, _⟩ | rfl)
      · exact ⟨y, hys, max_eq_left hy⟩
      · obtain ⟨x, hxs, hxle⟩ := hnon
        exact ⟨x, hxs, max_eq_right hxle⟩
    · rintro ⟨x, hxs, hxy⟩
      rcases le_total x 0 with hxle | hxge
      · right
        rw [← hxy, max_eq_right hxle]
      · left
        rw [← hxy, max_eq_left hxge]
        exact ⟨hxs, hxge⟩
  · rw [not_nonempty_iff_eq_empty] at hnon
    refine ⟨s ∩ Set.Ici 0, hs.inter isClosed_Ici, ?_⟩
    ext ⟨y, hy⟩
    simp only [mem_preimage, mem_inter_iff, mem_Ici, mem_image, Subtype.ext_iff,
      clampingZeroIci_coe]
    constructor
    · rintro ⟨hys, _⟩
      exact ⟨y, hys, max_eq_left hy⟩
    · rintro ⟨x, hxs, hxy⟩
      have hxpos : 0 < x := by
        by_contra! hxle
        have hmem : x ∈ s ∩ Set.Iic 0 := ⟨hxs, hxle⟩
        rw [hnon] at hmem
        exact hmem
      rw [← hxy, max_eq_left hxpos.le]
      exact ⟨hxs, hxpos.le⟩

private lemma image_Iio_zero_clampingZeroIci :
    clampingZeroIci '' Set.Iio 0 = {⟨0, le_rfl⟩} := by
  ext ⟨y, hy⟩
  simp only [mem_image, mem_Iio, Subtype.ext_iff, clampingZeroIci_coe, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [← hxy, max_eq_right hx.le]
  · rintro rfl
    exact ⟨-1, by norm_num, max_eq_right (by norm_num)⟩

/-- The clamping retraction `clampingZeroIci` is not an open map, since it collapses the open ray
`Set.Iio 0` onto `{0}`. -/
theorem not_isOpenMap_clampingZeroIci : ¬ IsOpenMap clampingZeroIci :=
  fun hop ↦ not_isOpen_singleton_zero_Ici (image_Iio_zero_clampingZeroIci ▸ hop _ isOpen_Iio)

/-- The closed quotient map `clampingZeroIci` is not an open quotient map. -/
theorem not_isOpenQuotientMap_clampingZeroIci : ¬ IsOpenQuotientMap clampingZeroIci :=
  fun h ↦ not_isOpenMap_clampingZeroIci h.isOpenMap

private lemma image_Iic_zero_clampingZeroIci :
    clampingZeroIci '' Set.Iic 0 = {⟨0, le_rfl⟩} := by
  ext ⟨y, hy⟩
  simp only [mem_image, mem_Iic, Subtype.ext_iff, clampingZeroIci_coe, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [← hxy, max_eq_right hx]
  · rintro rfl
    exact ⟨0, le_rfl, max_self 0⟩

/-- The nonpositive ray `Set.Iic (0 : ℝ)` is saturated with respect to `clampingZeroIci`. -/
theorem preimage_image_Iic_zero_clampingZeroIci :
    clampingZeroIci ⁻¹' (clampingZeroIci '' Set.Iic 0) = Set.Iic 0 := by
  rw [image_Iic_zero_clampingZeroIci]
  ext x
  simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, clampingZeroIci_coe,
    max_eq_right_iff, mem_Iic]

/-- The image `clampingZeroIci '' Set.Iic 0 = {0}` has empty interior in `Set.Ici (0 : ℝ)`. -/
theorem interior_image_Iic_zero_clampingZeroIci :
    interior (clampingZeroIci '' Set.Iic 0) = ∅ := by
  rw [image_Iic_zero_clampingZeroIci]
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  have hy0 : y = ⟨0, le_rfl⟩ := interior_subset hy
  exact not_isOpen_singleton_zero_Ici
    (subset_interior_iff_isOpen.mp (singleton_subset_iff.mpr (hy0 ▸ hy)))

/-- The image under `clampingZeroIci` of the interior `interior (Set.Iic 0) = Set.Iio 0` is the
singleton `{0}` in `Set.Ici (0 : ℝ)`. -/
theorem image_interior_Iic_zero_clampingZeroIci :
    clampingZeroIci '' interior (Set.Iic 0) = {⟨0, le_rfl⟩} := by
  rw [interior_Iic, image_Iio_zero_clampingZeroIci]

/-- For the `clampingZeroIci`-saturated set `Set.Iic (0 : ℝ)`, the interior of the image (`∅`) does
not equal the ordinary image of the interior (`{0}`), showing that `Set.kernImage` cannot be
replaced by ordinary image in `IsClosedQuotientMap.interior_image_of_preimage_image_eq`. -/
theorem interior_image_Iic_zero_ne_image_interior_clampingZeroIci :
    interior (clampingZeroIci '' Set.Iic 0) ≠ clampingZeroIci '' interior (Set.Iic 0) := by
  rw [interior_image_Iic_zero_clampingZeroIci, image_interior_Iic_zero_clampingZeroIci]
  exact (singleton_nonempty _).ne_empty.symm

/-- The first projection `Prod.fst : ℝ × ℝ → ℝ` is not a closed map, as the closed hyperbola
`{p : ℝ × ℝ | p.1 * p.2 = 1}` projects onto the nonclosed punctured line `{0}ᶜ`. -/
theorem not_isClosedMap_fst_real : ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) := by
  intro hcl
  have hS : IsClosed {p : ℝ × ℝ | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have himg : (Prod.fst : ℝ × ℝ → ℝ) '' {p : ℝ × ℝ | p.1 * p.2 = 1} = {0}ᶜ := by
    ext x
    simp only [mem_image, Prod.exists, mem_ofPred_eq, exists_and_right, exists_eq_right,
      mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨y, hy⟩ hx0 ↦ by simp [hx0] at hy, fun hx0 ↦ ⟨x⁻¹, mul_inv_cancel₀ hx0⟩⟩
  have hopen_zero : IsOpen ({0} : Set ℝ) :=
    isClosed_compl_iff.mp (himg ▸ hcl _ hS)
  exact not_isOpen_singleton_real 0 hopen_zero

/-- Although `Prod.fst : ℝ × ℝ → ℝ` is an open quotient map (`isOpenQuotientMap_fst`), it is not a
closed quotient map. -/
theorem not_isClosedQuotientMap_fst_real : ¬ IsClosedQuotientMap (Prod.fst : ℝ × ℝ → ℝ) :=
  fun h ↦ not_isClosedMap_fst_real h.isClosedMap

/-- The constant zero map `fun _ : ℝ ↦ (0 : ℝ)` is not a closed quotient map because it fails
surjectivity. -/
theorem not_isClosedQuotientMap_const_zero_real :
    ¬ IsClosedQuotientMap (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨_, hx⟩ := h.surjective 1
  exact zero_ne_one hx

/-- The constant zero map `fun _ : ℝ ↦ (0 : ℝ)` is continuous and a closed map, yet not a closed
quotient map. -/
theorem continuous_and_isClosedMap_and_not_isClosedQuotientMap_const_zero_real :
    Continuous (fun _ : ℝ ↦ (0 : ℝ)) ∧ IsClosedMap (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ IsClosedQuotientMap (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨continuous_const, isClosedMap_const, not_isClosedQuotientMap_const_zero_real⟩

/-- Fold map from the disjoint union of Euclidean `ℝ` and discrete `WithTopology ℝ ⊥` onto `ℝ`,
admitting the global continuous section `Sum.inl` while failing to be open or closed. -/
def foldRealWithDiscrete : ℝ ⊕ WithTopology ℝ ⊥ → ℝ :=
  Sum.elim id WithTopology.ofTopology

/-- Definitional expansion of `foldRealWithDiscrete`. -/
lemma foldRealWithDiscrete_def :
    foldRealWithDiscrete = Sum.elim (id : ℝ → ℝ) (WithTopology.ofTopology (t := ⊥)) :=
  rfl

/-- On the Euclidean left summand `Sum.inl x`, `foldRealWithDiscrete` acts as the identity. -/
@[simp, grind =]
lemma foldRealWithDiscrete_inl (x : ℝ) : foldRealWithDiscrete (Sum.inl x) = x :=
  rfl

/-- On the discrete right summand `Sum.inr x`, `foldRealWithDiscrete` unwraps
`WithTopology.ofTopology x`. -/
@[simp, grind =]
lemma foldRealWithDiscrete_inr (x : WithTopology ℝ ⊥) :
    foldRealWithDiscrete (Sum.inr x) = WithTopology.ofTopology x :=
  rfl

/-- `foldRealWithDiscrete` is a quotient map via `Topology.IsQuotientMap.of_target_local_sections`
using the left summand inclusion `Sum.inl`. -/
theorem isQuotientMap_foldRealWithDiscrete : Topology.IsQuotientMap foldRealWithDiscrete := by
  have hcont_inr : Continuous (WithTopology.ofTopology : WithTopology ℝ ⊥ → ℝ) := by
    rw [continuous_def]
    intro U _
    rw [WithTopology.isOpen_iff]
    trivial
  refine Topology.IsQuotientMap.of_target_local_sections
    (continuous_id.sumElim hcont_inr) fun y ↦ ⟨Sum.inl, continuous_inl.continuousAt, ?_⟩
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- `foldRealWithDiscrete` is not an open map, since an isolated singleton in the discrete right
summand maps to `{0}` in Euclidean `ℝ`. -/
theorem not_isOpenMap_foldRealWithDiscrete : ¬ IsOpenMap foldRealWithDiscrete := by
  intro hop
  have hopen_pt : IsOpen ({WithTopology.toTopology (⊥ : TopologicalSpace ℝ) 0} :
      Set (WithTopology ℝ ⊥)) := by
    rw [WithTopology.isOpen_iff]
    trivial
  have hopen_img : IsOpen (foldRealWithDiscrete ''
      (Sum.inr '' ({WithTopology.toTopology (⊥ : TopologicalSpace ℝ) 0} :
        Set (WithTopology ℝ ⊥)))) :=
    hop _ (isOpenMap_inr _ hopen_pt)
  rw [image_image, image_singleton, foldRealWithDiscrete_inr,
    WithTopology.ofTopology_toTopology] at hopen_img
  exact not_isOpen_singleton_real 0 hopen_img

/-- `foldRealWithDiscrete` is not a closed map, since the closed set `Sum.inr '' (ofTopology ⁻¹'
{0}ᶜ)` in the discrete right summand maps to the nonclosed punctured line `{0}ᶜ` in `ℝ`. -/
theorem not_isClosedMap_foldRealWithDiscrete : ¬ IsClosedMap foldRealWithDiscrete := by
  intro hcl
  let S : Set (WithTopology ℝ ⊥) := WithTopology.ofTopology ⁻¹' ({0}ᶜ : Set ℝ)
  have hclosed_S : IsClosed S := by
    rw [← isOpen_compl_iff, WithTopology.isOpen_iff]
    trivial
  have hclosed_img : IsClosed (foldRealWithDiscrete '' (Sum.inr '' S)) :=
    hcl _ (isClosedMap_inr _ hclosed_S)
  have himg : foldRealWithDiscrete '' (Sum.inr '' S) = ({0}ᶜ : Set ℝ) := by
    rw [image_image]
    ext x
    simp only [S, mem_image, foldRealWithDiscrete_inr, mem_preimage, mem_compl_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz,
      fun hx ↦ ⟨WithTopology.toTopology (⊥ : TopologicalSpace ℝ) x, hx, rfl⟩⟩
  exact not_isOpen_singleton_real 0 (isClosed_compl_iff.mp (himg ▸ hclosed_img))

/-- Nontrivial positive witness: there exist nontrivial topological spaces `X` and `Y` and a
noninjective, nonopen map `f : X → Y` satisfying `IsClosedQuotientMap f`. -/
theorem exists_isClosedQuotientMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (f : X → Y),
      IsClosedQuotientMap f ∧ ¬ Function.Injective f ∧ ¬ IsOpenMap f := by
  refine ⟨ℝ, Set.Ici (0 : ℝ), inferInstance, inferInstance, inferInstance,
    ⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ zero_ne_one (Subtype.ext_iff.mp h)⟩,
    clampingZeroIci, isClosedQuotientMap_clampingZeroIci, ?_, not_isOpenMap_clampingZeroIci⟩
  intro hinj
  have heq : clampingZeroIci (-1) = clampingZeroIci 0 :=
    Subtype.ext (by simp [clampingZeroIci_coe])
  linarith [hinj heq]

/-- Nontrivial negative witness: there exist nontrivial topological spaces `X` and `Y` and an open
quotient map `f : X → Y` satisfying `¬ IsClosedQuotientMap f`. -/
theorem exists_not_isClosedQuotientMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (f : X → Y),
      IsOpenQuotientMap f ∧ ¬ IsClosedQuotientMap f :=
  ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Prod.fst,
    isOpenQuotientMap_fst, not_isClosedQuotientMap_fst_real⟩

end Witnesses
