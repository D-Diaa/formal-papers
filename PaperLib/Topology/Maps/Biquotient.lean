module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocalAtTarget

import TauCeti.Topology.Maps.OpenQuotient

/-!
# Hereditarily Quotient Maps, Bi-Quotient Maps, and Michael's Product Theorem

This module develops hereditarily quotient (pseudo-open) maps and Michael's bi-quotient maps
between topological spaces:

1. **Hierarchy and basic permanence (`IsHereditarilyQuotientMap`, `IsBiquotientMap`)**:
   open maps, closed maps, open quotient maps, surjective proper maps, coordinate projections,
   homeomorphisms, composition, right-factor cancellation, and concrete `[Nontrivial]` witnesses
   on `ℝ`.
2. **Closure, `Set.kernImage`, and Arhangel'skii's restriction theorem**:
   characterizations of hereditarily quotient maps via `closure (Set.kernImage f F) ⊆ f '' F`,
   via `closure B ⊆ f '' closure (f ⁻¹' B)` (from which surjectivity follows automatically), and
   via universal quotientness of preimage restrictions `S.restrictPreimage f` over all subsets
   `S : Set Y`, together with target locality over open covers (`TopologicalSpace.IsOpenCover`).
3. **Ultrafilter adherence characterization**:
   characterization of the fiberwise finite-image neighborhood covering property and of
   `IsBiquotientMap` via ultrafilter lifting along converging ultrafilters on the target, with
   application to surjective proper maps (`IsProperMap.isBiquotientMap`).
4. **Michael's binary and arbitrary product theorems and factor converses**:
   stability of `IsBiquotientMap` (and hence `Topology.IsQuotientMap`) under `Prod.map` and
   `Pi.map`, converses extracting factor bi-quotientness when complementary source factors are
   nonempty, products of surjections onto discrete spaces, and the Hausdorff quotient diagonal
   criterion `IsBiquotientMap.t2Space_iff`.

## Main declarations

- `IsHereditarilyQuotientMap`, `isHereditarilyQuotientMap_iff`: hereditarily quotient
  (pseudo-open) maps.
- `IsBiquotientMap`, `isBiquotientMap_iff`: Michael's bi-quotient maps.
- `isHereditarilyQuotientMap_iff_closure_kernImage_subset_image`,
  `isHereditarilyQuotientMap_iff_closure_subset_image_closure_preimage`,
  `IsHereditarilyQuotientMap.image_closure_preimage`: closure and `Set.kernImage`
  characterizations of hereditarily quotient maps.
- `IsHereditarilyQuotientMap.restrictPreimage`, `IsBiquotientMap.restrictPreimage`,
  `isHereditarilyQuotientMap_iff_forall_isQuotientMap_restrictPreimage`: stability under arbitrary
  preimage restrictions and Arhangel'skii's universal restriction characterization.
- `TopologicalSpace.IsOpenCover.isHereditarilyQuotientMap_iff_restrictPreimage`,
  `TopologicalSpace.IsOpenCover.isBiquotientMap_iff_restrictPreimage`: target locality over open
  covers.
- `exists_finset_image_mem_nhds_iff_ultrafilter`, `isBiquotientMap_iff_ultrafilter`,
  `IsProperMap.isBiquotientMap`: ultrafilter adherence characterization and bi-quotientness of
  surjective proper maps.
- `IsBiquotientMap.prodMap`, `IsBiquotientMap.of_prodMap_left`,
  `IsBiquotientMap.of_prodMap_right`, `isBiquotientMap_prodMap_iff`,
  `IsBiquotientMap.piMap`, `IsBiquotientMap.of_piMap`, `isBiquotientMap_piMap_iff`:
  Michael's binary and indexed product theorems and factor converses.
- `IsBiquotientMap.t2Space_iff`: Hausdorff quotient criterion via closedness of the kernel pair.
-/

@[expose] public section

section BasicProperties

open Filter Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $f : X \to Y$ between topological spaces is a *hereditarily quotient map* (or
*pseudo-open map*) if $f$ is continuous, surjective, and for every $y \in Y$ and every open set
$U \subseteq X$ containing the fiber $f^{-1}(\{y\})$, the image $f '' U$ is a neighborhood of $y$
in $Y$. -/
def IsHereditarilyQuotientMap (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
    ∀ (y : Y) (U : Set X), IsOpen U → f ⁻¹' {y} ⊆ U → f '' U ∈ 𝓝 y

/-- Definitional characterization of `IsHereditarilyQuotientMap`. -/
@[simp, grind =]
lemma isHereditarilyQuotientMap_iff (f : X → Y) :
    IsHereditarilyQuotientMap f ↔ Continuous f ∧ Function.Surjective f ∧
      ∀ (y : Y) (U : Set X), IsOpen U → f ⁻¹' {y} ⊆ U → f '' U ∈ 𝓝 y :=
  Iff.rfl

/-- A continuous map $f : X \to Y$ is a *bi-quotient map* if, whenever $y \in Y$ and $\mathcal{U}$
is a covering of $f^{-1}(\{y\})$ by open subsets of $X$, finitely many $f(U)$ ($U \in \mathcal{U}$)
cover some neighborhood of $y$ in $Y$. -/
def IsBiquotientMap (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (y : Y) (𝒰 : Set (Set X)),
    (∀ U ∈ 𝒰, IsOpen U) → f ⁻¹' {y} ⊆ ⋃₀ 𝒰 →
      ∃ ℱ : Finset (Set X), ↑ℱ ⊆ 𝒰 ∧ (⋃ U ∈ ℱ, f '' U) ∈ 𝓝 y

/-- Definitional characterization of `IsBiquotientMap`. -/
@[simp, grind =]
lemma isBiquotientMap_iff (f : X → Y) :
    IsBiquotientMap f ↔ Continuous f ∧ ∀ (y : Y) (𝒰 : Set (Set X)),
      (∀ U ∈ 𝒰, IsOpen U) → f ⁻¹' {y} ⊆ ⋃₀ 𝒰 →
        ∃ ℱ : Finset (Set X), ↑ℱ ⊆ 𝒰 ∧ (⋃ U ∈ ℱ, f '' U) ∈ 𝓝 y :=
  Iff.rfl

/-- Every hereditarily quotient map is continuous. -/
lemma IsHereditarilyQuotientMap.continuous {f : X → Y} (hf : IsHereditarilyQuotientMap f) :
    Continuous f :=
  hf.1

/-- Every hereditarily quotient map is surjective. -/
lemma IsHereditarilyQuotientMap.surjective {f : X → Y} (hf : IsHereditarilyQuotientMap f) :
    Function.Surjective f :=
  hf.2.1

/-- Every hereditarily quotient map is a topological quotient map. -/
theorem IsHereditarilyQuotientMap.isQuotientMap {f : X → Y} (hf : IsHereditarilyQuotientMap f) :
    Topology.IsQuotientMap f := by
  refine ⟨⟨?_⟩, hf.surjective⟩
  ext V
  refine ⟨fun hV ↦ hV.preimage hf.continuous, fun hpre ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hyV
  have hsub : f ⁻¹' {y} ⊆ f ⁻¹' V := preimage_mono (singleton_subset_iff.mpr hyV)
  exact mem_of_superset (hf.2.2 y (f ⁻¹' V) hpre hsub) (image_preimage_subset f V)

/-- Every continuous, surjective, open map is a hereditarily quotient map. -/
theorem isHereditarilyQuotientMap_of_isOpenMap {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) (hf_open : IsOpenMap f) :
    IsHereditarilyQuotientMap f := by
  refine ⟨hf_cont, hf_surj, fun y U hU hsub ↦ ?_⟩
  rcases hf_surj y with ⟨x, rfl⟩
  exact (hf_open U hU).mem_nhds ⟨x, hsub rfl, rfl⟩

/-- Every open quotient map is a hereditarily quotient map. -/
theorem IsOpenQuotientMap.isHereditarilyQuotientMap {f : X → Y} (hf : IsOpenQuotientMap f) :
    IsHereditarilyQuotientMap f :=
  isHereditarilyQuotientMap_of_isOpenMap hf.continuous hf.surjective hf.isOpenMap

/-- Every continuous, surjective, closed map is a hereditarily quotient map. -/
theorem isHereditarilyQuotientMap_of_isClosedMap {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) (hf_closed : IsClosedMap f) :
    IsHereditarilyQuotientMap f := by
  refine ⟨hf_cont, hf_surj, fun y U hU hsub ↦ ?_⟩
  have hopen : IsOpen (f '' Uᶜ)ᶜ := (hf_closed Uᶜ hU.isClosed_compl).isOpen_compl
  have hy_mem : y ∈ (f '' Uᶜ)ᶜ := fun ⟨x, hxUc, hxy⟩ ↦ hxUc (hsub hxy)
  refine mem_of_superset (hopen.mem_nhds hy_mem) fun z hz ↦ ?_
  rcases hf_surj z with ⟨x, rfl⟩
  by_contra hx
  exact hz ⟨x, fun hxU ↦ hx ⟨x, hxU, rfl⟩, rfl⟩

/-- Every surjective proper map between topological spaces is a hereditarily quotient map. -/
theorem IsProperMap.isHereditarilyQuotientMap {f : X → Y} (hf : IsProperMap f)
    (hsurj : Function.Surjective f) : IsHereditarilyQuotientMap f :=
  isHereditarilyQuotientMap_of_isClosedMap hf.continuous hsurj hf.isClosedMap

/-- When $Y$ is nonempty, the first projection $\mathrm{pr}_1 : X \times Y \to X$ is a hereditarily
quotient map. -/
lemma isHereditarilyQuotientMap_fst [Nonempty Y] :
    IsHereditarilyQuotientMap (Prod.fst : X × Y → X) :=
  isHereditarilyQuotientMap_of_isOpenMap continuous_fst Prod.fst_surjective isOpenMap_fst

/-- When $X$ is nonempty, the second projection $\mathrm{pr}_2 : X \times Y \to Y$ is a
hereditarily quotient map. -/
lemma isHereditarilyQuotientMap_snd [Nonempty X] :
    IsHereditarilyQuotientMap (Prod.snd : X × Y → Y) :=
  isHereditarilyQuotientMap_of_isOpenMap continuous_snd Prod.snd_surjective isOpenMap_snd

/-- The identity map on any topological space is a hereditarily quotient map. -/
lemma IsHereditarilyQuotientMap.id : IsHereditarilyQuotientMap (@id X) :=
  isHereditarilyQuotientMap_of_isOpenMap continuous_id Function.surjective_id IsOpenMap.id

/-- Every bundled homeomorphism between topological spaces is a hereditarily quotient map. -/
lemma isHereditarilyQuotientMap_homeomorph (e : X ≃ₜ Y) : IsHereditarilyQuotientMap e :=
  e.isOpenQuotientMap.isHereditarilyQuotientMap

/-- Every map satisfying `IsHomeomorph` is a hereditarily quotient map. -/
lemma IsHomeomorph.isHereditarilyQuotientMap {f : X → Y} (hf : IsHomeomorph f) :
    IsHereditarilyQuotientMap f :=
  hf.isOpenQuotientMap.isHereditarilyQuotientMap

/-- The composition of two hereditarily quotient maps is a hereditarily quotient map. -/
theorem IsHereditarilyQuotientMap.comp {g : Y → Z} {f : X → Y}
    (hg : IsHereditarilyQuotientMap g) (hf : IsHereditarilyQuotientMap f) :
    IsHereditarilyQuotientMap (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, hg.surjective.comp hf.surjective, fun z U hU hsub ↦ ?_⟩
  have hsub_int : g ⁻¹' {z} ⊆ interior (f '' U) := fun y hy ↦ by
    rw [mem_interior_iff_mem_nhds]
    refine hf.2.2 y U hU fun x hx ↦ hsub ?_
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply] at hx hy ⊢
    rw [hx, hy]
  refine mem_of_superset (hg.2.2 z (interior (f '' U)) isOpen_interior hsub_int) ?_
  rw [image_comp]
  exact image_mono interior_subset

/-- Right-factor cancellation for hereditarily quotient maps: if $f$ and $g$ are continuous and
$g \circ f$ is a hereditarily quotient map, then $g$ is a hereditarily quotient map. -/
theorem IsHereditarilyQuotientMap.of_comp {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) (hgf : IsHereditarilyQuotientMap (g ∘ f)) :
    IsHereditarilyQuotientMap g := by
  refine ⟨hg, hgf.surjective.of_comp, fun z V hV hsub ↦ ?_⟩
  have hsub' : (g ∘ f) ⁻¹' {z} ⊆ f ⁻¹' V := fun x hx ↦ hsub hx
  refine mem_of_superset (hgf.2.2 z (f ⁻¹' V) (hV.preimage hf) hsub') ?_
  rw [image_comp]
  exact image_mono (image_preimage_subset f V)

/-- When $f : X \to Y$ is a hereditarily quotient map, $g \circ f$ is a hereditarily quotient map
if and only if $g$ is a hereditarily quotient map. -/
theorem IsHereditarilyQuotientMap.of_comp_iff {f : X → Y} {g : Y → Z}
    (hf : IsHereditarilyQuotientMap f) :
    IsHereditarilyQuotientMap (g ∘ f) ↔ IsHereditarilyQuotientMap g :=
  ⟨fun hgf ↦ .of_comp hf.continuous (hf.isQuotientMap.continuous_iff.mpr hgf.continuous) hgf,
    fun hg ↦ hg.comp hf⟩

/-- Post-composition with a homeomorphism preserves and reflects hereditarily quotient maps. -/
lemma isHereditarilyQuotientMap_homeomorph_comp_iff (e : Y ≃ₜ Z) {f : X → Y} :
    IsHereditarilyQuotientMap (e ∘ f) ↔ IsHereditarilyQuotientMap f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (isHereditarilyQuotientMap_homeomorph e.symm).comp h,
    fun h ↦ (isHereditarilyQuotientMap_homeomorph e).comp h⟩

/-- Pre-composition with a homeomorphism preserves and reflects hereditarily quotient maps. -/
lemma isHereditarilyQuotientMap_comp_homeomorph_iff (e : X ≃ₜ Y) {g : Y → Z} :
    IsHereditarilyQuotientMap (g ∘ e) ↔ IsHereditarilyQuotientMap g :=
  (isHereditarilyQuotientMap_homeomorph e).of_comp_iff

/-- Every bi-quotient map is continuous. -/
lemma IsBiquotientMap.continuous {f : X → Y} (hf : IsBiquotientMap f) :
    Continuous f :=
  hf.1

/-- Every bi-quotient map is surjective. -/
lemma IsBiquotientMap.surjective {f : X → Y} (hf : IsBiquotientMap f) :
    Function.Surjective f := by
  intro y
  by_contra hy
  have hpre : f ⁻¹' {y} ⊆ ⋃₀ (∅ : Set (Set X)) := fun x hx ↦ False.elim (hy ⟨x, hx⟩)
  rcases hf.2 y ∅ (fun _ h ↦ False.elim h) hpre with ⟨ℱ, hℱ, hnhds⟩
  have hℱ_empty : ℱ = ∅ := by simpa using hℱ
  subst hℱ_empty
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hnhds
  exact empty_notMem (𝓝 y) hnhds

/-- Every bi-quotient map is a hereditarily quotient (pseudo-open) map. -/
theorem IsBiquotientMap.isHereditarilyQuotientMap {f : X → Y} (hf : IsBiquotientMap f) :
    IsHereditarilyQuotientMap f := by
  refine ⟨hf.continuous, hf.surjective, fun y U hU hsub ↦ ?_⟩
  rcases hf.2 y {U} (fun W hW ↦ by rcases mem_singleton_iff.mp hW with rfl; exact hU)
    (by simpa using hsub) with ⟨ℱ, hℱ, hnhds⟩
  refine mem_of_superset hnhds ?_
  rintro z ⟨_, ⟨W, rfl⟩, _, ⟨hWℱ, rfl⟩, x, hxW, rfl⟩
  rw [mem_singleton_iff.mp (hℱ hWℱ)] at hxW
  exact ⟨x, hxW, rfl⟩

/-- Every bi-quotient map is a topological quotient map. -/
lemma IsBiquotientMap.isQuotientMap {f : X → Y} (hf : IsBiquotientMap f) :
    Topology.IsQuotientMap f :=
  hf.isHereditarilyQuotientMap.isQuotientMap

/-- Every continuous, surjective, open map is a bi-quotient map. -/
lemma isBiquotientMap_of_isOpenMap {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) (hf_open : IsOpenMap f) :
    IsBiquotientMap f := by
  refine ⟨hf_cont, fun y 𝒰 hopen hcov ↦ ?_⟩
  rcases hf_surj y with ⟨x, rfl⟩
  rcases mem_sUnion.mp (hcov rfl) with ⟨U, hU𝒰, hxU⟩
  classical
  refine ⟨{U}, by simpa using hU𝒰, ?_⟩
  simpa using (hf_open U (hopen U hU𝒰)).mem_nhds ⟨x, hxU, rfl⟩

/-- Every open quotient map is a bi-quotient map. -/
theorem IsOpenQuotientMap.isBiquotientMap {f : X → Y} (hf : IsOpenQuotientMap f) :
    IsBiquotientMap f :=
  isBiquotientMap_of_isOpenMap hf.continuous hf.surjective hf.isOpenMap

/-- When $Y$ is nonempty, the first projection $\mathrm{pr}_1 : X \times Y \to X$ is a bi-quotient
map. -/
lemma isBiquotientMap_fst [Nonempty Y] : IsBiquotientMap (Prod.fst : X × Y → X) :=
  isBiquotientMap_of_isOpenMap continuous_fst Prod.fst_surjective isOpenMap_fst

/-- When $X$ is nonempty, the second projection $\mathrm{pr}_2 : X \times Y \to Y$ is a bi-quotient
map. -/
lemma isBiquotientMap_snd [Nonempty X] : IsBiquotientMap (Prod.snd : X × Y → Y) :=
  isBiquotientMap_of_isOpenMap continuous_snd Prod.snd_surjective isOpenMap_snd

/-- Every continuous surjective map into a discrete space is a bi-quotient map. -/
lemma isBiquotientMap_of_discreteTopology [DiscreteTopology Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    IsBiquotientMap f :=
  isBiquotientMap_of_isOpenMap hf_cont hf_surj (fun U _ ↦ isOpen_discrete (f '' U))

/-- The identity map on any topological space is a bi-quotient map. -/
lemma IsBiquotientMap.id : IsBiquotientMap (@id X) :=
  isBiquotientMap_of_isOpenMap continuous_id Function.surjective_id IsOpenMap.id

/-- Every bundled homeomorphism between topological spaces is a bi-quotient map. -/
lemma isBiquotientMap_homeomorph (e : X ≃ₜ Y) : IsBiquotientMap e :=
  e.isOpenQuotientMap.isBiquotientMap

/-- Every map satisfying `IsHomeomorph` is a bi-quotient map. -/
lemma IsHomeomorph.isBiquotientMap {f : X → Y} (hf : IsHomeomorph f) : IsBiquotientMap f :=
  hf.isOpenQuotientMap.isBiquotientMap

/-- The composition of two bi-quotient maps is a bi-quotient map. -/
lemma IsBiquotientMap.comp {g : Y → Z} {f : X → Y}
    (hg : IsBiquotientMap g) (hf : IsBiquotientMap f) :
    IsBiquotientMap (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, fun z 𝒰 hopen hcov ↦ ?_⟩
  let 𝒱 : Set (Set Y) :=
    {V : Set Y | IsOpen V ∧ ∃ ℱ : Finset (Set X), ↑ℱ ⊆ 𝒰 ∧ V ⊆ ⋃ U ∈ ℱ, f '' U}
  have h𝒱_cov : g ⁻¹' {z} ⊆ ⋃₀ 𝒱 := fun y hy ↦ by
    have hy_cov : f ⁻¹' {y} ⊆ ⋃₀ 𝒰 := fun x hx ↦ hcov (by
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply] at hx hy ⊢
      rw [hx, hy])
    rcases hf.2 y 𝒰 hopen hy_cov with ⟨ℱ, hℱ𝒰, hℱ_nhds⟩
    rcases mem_nhds_iff.mp hℱ_nhds with ⟨V, hV_sub, hV_open, hyV⟩
    exact mem_sUnion.mpr ⟨V, ⟨hV_open, ℱ, hℱ𝒰, hV_sub⟩, hyV⟩
  rcases hg.2 z 𝒱 (fun _ hV ↦ hV.1) h𝒱_cov with ⟨𝒢, h𝒢𝒱, h𝒢_nhds⟩
  classical
  choose! ℱ hℱ𝒰 hV_sub using fun V (hV : V ∈ 𝒢) ↦ (h𝒢𝒱 hV).2
  refine ⟨𝒢.biUnion ℱ, fun U hU ↦ ?_, mem_of_superset h𝒢_nhds ?_⟩
  · rcases Finset.mem_biUnion.mp hU with ⟨V, hV𝒢, hUℱ⟩
    exact hℱ𝒰 V hV𝒢 hUℱ
  · rintro w ⟨_, ⟨V, rfl⟩, _, ⟨hV𝒢, rfl⟩, y, hyV, rfl⟩
    rcases mem_iUnion₂.mp (hV_sub V hV𝒢 hyV) with ⟨U, hUℱ, x, hxU, rfl⟩
    exact mem_iUnion₂.mpr ⟨U, Finset.mem_biUnion.mpr ⟨V, hV𝒢, hUℱ⟩, x, hxU, rfl⟩

/-- Right-factor cancellation for bi-quotient maps: if $f$ and $g$ are continuous and $g \circ f$
is a bi-quotient map, then $g$ is a bi-quotient map. -/
theorem IsBiquotientMap.of_comp {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) (hgf : IsBiquotientMap (g ∘ f)) :
    IsBiquotientMap g := by
  refine ⟨hg, fun z 𝒱 hopen hcov ↦ ?_⟩
  let 𝒰 : Set (Set X) := preimage f '' 𝒱
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, hV𝒱, rfl⟩
    exact (hopen V hV𝒱).preimage hf
  have h𝒰_cov : (g ∘ f) ⁻¹' {z} ⊆ ⋃₀ 𝒰 := fun x hx ↦ by
    rcases mem_sUnion.mp (hcov hx) with ⟨V, hV𝒱, hfxV⟩
    exact mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hV𝒱, rfl⟩, hfxV⟩
  rcases hgf.2 z 𝒰 h𝒰_open h𝒰_cov with ⟨ℱ, hℱ𝒰, hℱ_nhds⟩
  classical
  choose φ hφ𝒱 hφ_eq using fun U (hU : U ∈ ℱ) ↦ hℱ𝒰 hU
  refine ⟨ℱ.attach.image (fun U ↦ φ U.1 U.2), fun V hV ↦ ?_, mem_of_superset hℱ_nhds ?_⟩
  · rcases Finset.mem_image.mp hV with ⟨U, _, rfl⟩
    exact hφ𝒱 U.1 U.2
  · rintro w ⟨_, ⟨U, rfl⟩, _, ⟨hUℱ, rfl⟩, x, hxU, rfl⟩
    have hfxφ : f x ∈ φ U hUℱ := by
      have : x ∈ f ⁻¹' φ U hUℱ := by rwa [hφ_eq U hUℱ]
      exact this
    exact mem_iUnion₂.mpr ⟨φ U hUℱ,
      Finset.mem_image_of_mem _ (Finset.mem_attach ℱ ⟨U, hUℱ⟩), f x, hfxφ, rfl⟩

/-- When $f : X \to Y$ is a bi-quotient map, $g \circ f$ is a bi-quotient map if and only if $g$
is a bi-quotient map. -/
theorem IsBiquotientMap.of_comp_iff {f : X → Y} {g : Y → Z} (hf : IsBiquotientMap f) :
    IsBiquotientMap (g ∘ f) ↔ IsBiquotientMap g :=
  ⟨fun hgf ↦ .of_comp hf.continuous (hf.isQuotientMap.continuous_iff.mpr hgf.continuous) hgf,
    fun hg ↦ hg.comp hf⟩

/-- Post-composition with a homeomorphism preserves and reflects bi-quotient maps. -/
lemma isBiquotientMap_homeomorph_comp_iff (e : Y ≃ₜ Z) {f : X → Y} :
    IsBiquotientMap (e ∘ f) ↔ IsBiquotientMap f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (isBiquotientMap_homeomorph e.symm).comp h,
    fun h ↦ (isBiquotientMap_homeomorph e).comp h⟩

/-- Pre-composition with a homeomorphism preserves and reflects bi-quotient maps. -/
lemma isBiquotientMap_comp_homeomorph_iff (e : X ≃ₜ Y) {g : Y → Z} :
    IsBiquotientMap (g ∘ e) ↔ IsBiquotientMap g :=
  (isBiquotientMap_homeomorph e).of_comp_iff

/-- The first projection `Prod.fst : ℝ × ℝ → ℝ` is a hereditarily quotient map. -/
theorem isHereditarilyQuotientMap_fst_real :
    IsHereditarilyQuotientMap (Prod.fst : ℝ × ℝ → ℝ) :=
  isHereditarilyQuotientMap_fst

/-- The first projection `Prod.fst : ℝ × ℝ → ℝ` is a bi-quotient map. -/
theorem isBiquotientMap_fst_real : IsBiquotientMap (Prod.fst : ℝ × ℝ → ℝ) :=
  isBiquotientMap_fst

/-- The first projection `Prod.fst : ℝ × ℝ → ℝ` is not injective. -/
theorem not_injective_fst_prod_real : ¬ Function.Injective (Prod.fst : ℝ × ℝ → ℝ) :=
  fun h ↦ zero_ne_one (Prod.ext_iff.mp (@h (0, 0) (0, 1) rfl)).2

/-- The constant map `fun _ ↦ 0` on `ℝ` is not a hereditarily quotient map. -/
theorem not_isHereditarilyQuotientMap_const_real :
    ¬ IsHereditarilyQuotientMap (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ zero_ne_one (h.surjective 1).choose_spec

/-- The constant map `fun _ ↦ 0` on `ℝ` is not a bi-quotient map. -/
theorem not_isBiquotientMap_const_real : ¬ IsBiquotientMap (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ zero_ne_one (h.surjective 1).choose_spec

/-- Non-vacuity witness: `IsHereditarilyQuotientMap` holds for a non-injective quotient surjection
between nontrivial non-discrete spaces (`Prod.fst : ℝ × ℝ → ℝ`). -/
theorem exists_isHereditarilyQuotientMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), IsHereditarilyQuotientMap f :=
  ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Prod.fst,
    isHereditarilyQuotientMap_fst_real⟩

/-- Non-tautology witness: `IsHereditarilyQuotientMap` can fail on a nontrivial space. -/
theorem exists_not_isHereditarilyQuotientMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), ¬ IsHereditarilyQuotientMap f :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ 0,
    not_isHereditarilyQuotientMap_const_real⟩

/-- Non-vacuity witness: `IsBiquotientMap` holds for a non-injective quotient surjection between
nontrivial non-discrete spaces (`Prod.fst : ℝ × ℝ → ℝ`). -/
theorem exists_isBiquotientMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), IsBiquotientMap f :=
  ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Prod.fst,
    isBiquotientMap_fst_real⟩

/-- Non-tautology witness: `IsBiquotientMap` can fail on a nontrivial space. -/
theorem exists_not_isBiquotientMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), ¬ IsBiquotientMap f :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ 0,
    not_isBiquotientMap_const_real⟩

end BasicProperties

section ArhangelskiiAndLocalAtTarget

open Filter Set TopologicalSpace Topology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of hereditarily quotient maps via `Set.kernImage` of closed sets:
$f : X \to Y$ is hereditarily quotient if and only if $f$ is continuous, surjective, and for every
closed subset $F \subseteq X$, $\overline{f_\#(F)} \subseteq f(F)$, where
$f_\#(F) = \{y \in Y \mid f^{-1}(\{y\}) \subseteq F\}$ is `Set.kernImage f F`. -/
theorem isHereditarilyQuotientMap_iff_closure_kernImage_subset_image (f : X → Y) :
    IsHereditarilyQuotientMap f ↔ Continuous f ∧ Function.Surjective f ∧
      ∀ F : Set X, IsClosed F → closure (Set.kernImage f F) ⊆ f '' F := by
  refine ⟨fun ⟨hc, hs, h⟩ ↦ ⟨hc, hs, fun F hF y hy ↦ ?_⟩,
    fun ⟨hc, hs, h⟩ ↦ ⟨hc, hs, fun y U hU hsub ↦ ?_⟩⟩
  · by_contra hyF
    have hsub : f ⁻¹' {y} ⊆ Fᶜ := fun x hx hxF ↦ hyF ⟨x, hxF, hx⟩
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.mp hy (f '' Fᶜ) (h y Fᶜ hF.isOpen_compl hsub)
    rw [kernImage_eq_compl] at hz2
    exact hz2 hz1
  · rw [← mem_interior_iff_mem_nhds, ← compl_compl (f '' U), interior_compl, mem_compl_iff]
    intro hy
    rw [← kernImage_compl] at hy
    obtain ⟨x, hxUc, rfl⟩ := h Uᶜ hU.isClosed_compl hy
    exact hxUc (hsub rfl)

/-- Closure-preimage characterization of hereditarily quotient maps: $f : X \to Y$ is hereditarily
quotient if and only if $f$ is continuous and $\overline{B} \subseteq f(\overline{f^{-1}(B)})$ for
every subset $B \subseteq Y$ (surjectivity follows automatically by taking $B = \{y\}$). -/
theorem isHereditarilyQuotientMap_iff_closure_subset_image_closure_preimage (f : X → Y) :
    IsHereditarilyQuotientMap f ↔ Continuous f ∧
      ∀ B : Set Y, closure B ⊆ f '' closure (f ⁻¹' B) := by
  rw [isHereditarilyQuotientMap_iff_closure_kernImage_subset_image]
  refine ⟨fun ⟨hc, _, h⟩ ↦ ⟨hc, fun B ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun y ↦ ?_, fun F hF ↦ ?_⟩⟩
  · refine (closure_mono ?_).trans (h (closure (f ⁻¹' B)) isClosed_closure)
    exact subset_kernImage_iff.mpr subset_closure
  · obtain ⟨x, _, hxy⟩ := h {y} (subset_closure (mem_singleton y))
    exact ⟨x, hxy⟩
  · refine (h (kernImage f F)).trans ?_
    have hpre : f ⁻¹' kernImage f F ⊆ F := subset_kernImage_iff.mp Subset.rfl
    exact image_mono ((closure_mono hpre).trans hF.closure_subset)

/-- For a hereditarily quotient map $f : X \to Y$ and any subset $B \subseteq Y$, the image of the
closure of $f^{-1}(B)$ equals the closure of $B$. -/
theorem IsHereditarilyQuotientMap.image_closure_preimage {f : X → Y}
    (hf : IsHereditarilyQuotientMap f) (B : Set Y) :
    f '' closure (f ⁻¹' B) = closure B := by
  rcases (isHereditarilyQuotientMap_iff_closure_subset_image_closure_preimage f).mp hf with ⟨hc, h⟩
  exact ((image_closure_subset_closure_image hc).trans
    (closure_mono (image_preimage_subset f B))).antisymm (h B)

/-- The restriction `S.restrictPreimage f : f ⁻¹' S → S` of a hereditarily quotient map to the
preimage of any subset $S \subseteq Y$ is a hereditarily quotient map. -/
theorem IsHereditarilyQuotientMap.restrictPreimage {f : X → Y}
    (hf : IsHereditarilyQuotientMap f) (S : Set Y) :
    IsHereditarilyQuotientMap (S.restrictPreimage f) := by
  refine ⟨hf.continuous.restrictPreimage, hf.surjective.restrictPreimage S, fun y U hU hsub ↦ ?_⟩
  rcases isOpen_induced_iff.mp hU with ⟨W, hW_open, rfl⟩
  have hsubW : f ⁻¹' {y.1} ⊆ W := fun x (hx : f x = y.1) ↦
    hsub (Subtype.ext hx : S.restrictPreimage f ⟨x, show f x ∈ S from hx.symm ▸ y.2⟩ = y)
  rw [nhds_induced, image_restrictPreimage]
  exact preimage_mem_comap (hf.2.2 y.1 W hW_open hsubW)

/-- The restriction `S.restrictPreimage f : f ⁻¹' S → S` of a bi-quotient map to the preimage of
any subset $S \subseteq Y$ is a bi-quotient map. -/
theorem IsBiquotientMap.restrictPreimage {f : X → Y} (hf : IsBiquotientMap f) (S : Set Y) :
    IsBiquotientMap (S.restrictPreimage f) := by
  refine ⟨hf.continuous.restrictPreimage, fun y 𝒰 hopen hcov ↦ ?_⟩
  let 𝒱 : Set (Set X) := {W : Set X | IsOpen W ∧ Subtype.val ⁻¹' W ∈ 𝒰}
  have hcovW : f ⁻¹' {y.1} ⊆ ⋃₀ 𝒱 := fun x (hx : f x = y.1) ↦ by
    have hxS : x ∈ f ⁻¹' S := show f x ∈ S from hx.symm ▸ y.2
    have hx' : (⟨x, hxS⟩ : f ⁻¹' S) ∈ S.restrictPreimage f ⁻¹' {y} := Subtype.ext hx
    rcases mem_sUnion.mp (hcov hx') with ⟨U, hU𝒰, hxU⟩
    rcases isOpen_induced_iff.mp (hopen U hU𝒰) with ⟨W, hW_open, hWU⟩
    have hxW : x ∈ W := by
      have : (⟨x, hxS⟩ : f ⁻¹' S) ∈ Subtype.val ⁻¹' W := by rwa [hWU]
      exact this
    exact mem_sUnion.mpr ⟨W, ⟨hW_open, hWU.symm ▸ hU𝒰⟩, hxW⟩
  rcases hf.2 y.1 𝒱 (fun _ hW ↦ hW.1) hcovW with ⟨ℱ, hℱ𝒱, hℱ_nhds⟩
  classical
  refine ⟨ℱ.image (fun W ↦ (Subtype.val ⁻¹' W : Set (f ⁻¹' S))), fun U hU ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hU with ⟨W, hWℱ, rfl⟩
    exact (hℱ𝒱 hWℱ).2
  · rw [nhds_induced]
    refine mem_of_superset (preimage_mem_comap hℱ_nhds) ?_
    rintro z ⟨_, ⟨W, rfl⟩, _, ⟨hWℱ, rfl⟩, x, hxW, hfx⟩
    have hxS : x ∈ f ⁻¹' S := show f x ∈ S from hfx.symm ▸ z.2
    exact mem_iUnion₂.mpr ⟨Subtype.val ⁻¹' W, Finset.mem_image_of_mem _ hWℱ,
      ⟨x, hxS⟩, hxW, Subtype.ext hfx⟩

/-- **Arhangel'skii's characterization of hereditarily quotient maps**: a map $f : X \to Y$ between
topological spaces is a hereditarily quotient map if and only if for every subset $S \subseteq Y$,
the preimage restriction `S.restrictPreimage f : f ⁻¹' S → S` is a topological quotient map. -/
theorem isHereditarilyQuotientMap_iff_forall_isQuotientMap_restrictPreimage (f : X → Y) :
    IsHereditarilyQuotientMap f ↔ ∀ S : Set Y, Topology.IsQuotientMap (S.restrictPreimage f) := by
  refine ⟨fun hf S ↦ (hf.restrictPreimage S).isQuotientMap, fun h ↦ ?_⟩
  have h_univ := h univ
  have hcont : Continuous f :=
    (continuous_subtype_val.comp h_univ.continuous).comp
      (continuous_id.subtype_mk fun x ↦ mem_univ (f x))
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨⟨x, _⟩, hx⟩ := h_univ.surjective ⟨y, mem_univ y⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  rw [isHereditarilyQuotientMap_iff_closure_subset_image_closure_preimage]
  refine ⟨hcont, fun B y hy ↦ ?_⟩
  by_cases hyB : y ∈ B
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, subset_closure hyB, rfl⟩
  · let S : Set Y := insert y B
    have hq := h S
    have hnotOpen : ¬ IsOpen ({⟨y, mem_insert y B⟩} : Set S) := by
      intro hopen
      rcases isOpen_induced_iff.mp hopen with ⟨V, hV_open, hV_eq⟩
      have hyV : y ∈ V := by
        have : (⟨y, mem_insert y B⟩ : S) ∈ Subtype.val ⁻¹' V := by
          rw [hV_eq]; exact mem_singleton _
        exact this
      obtain ⟨z, hzV, hzB⟩ := mem_closure_iff.mp hy V hV_open hyV
      have hz_mem : (⟨z, mem_insert_of_mem y hzB⟩ : S) ∈ Subtype.val ⁻¹' V := hzV
      rw [hV_eq, mem_singleton_iff, Subtype.mk.injEq] at hz_mem
      exact hyB (hz_mem ▸ hzB)
    have hnotClosed : ¬ IsClosed ({⟨y, mem_insert y B⟩}ᶜ : Set S) :=
      fun hc ↦ hnotOpen (isClosed_compl_iff.mp hc)
    have hpre_notClosed :
        ¬ IsClosed (S.restrictPreimage f ⁻¹' ({⟨y, mem_insert y B⟩}ᶜ : Set S)) :=
      fun hpre ↦ hnotClosed (hq.isCoinducing.isClosed_preimage.mp hpre)
    have hpre_eq : S.restrictPreimage f ⁻¹' ({⟨y, mem_insert y B⟩}ᶜ : Set S) =
        Subtype.val ⁻¹' (f ⁻¹' B) := by
      ext ⟨x, hxS⟩
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, restrictPreimage_mk,
        Subtype.mk.injEq]
      rcases hxS with hxy | hxB
      · exact ⟨fun hne ↦ False.elim (hne hxy), fun hxB ↦ False.elim (hyB (hxy ▸ hxB))⟩
      · exact ⟨fun _ ↦ hxB, fun _ hxy ↦ hyB (hxy ▸ hxB)⟩
    rw [hpre_eq, IsInducing.subtypeVal.isClosed_iff'] at hpre_notClosed
    push Not at hpre_notClosed
    obtain ⟨⟨x, hxS⟩, hx_cl, hx_notB⟩ := hpre_notClosed
    have hsub_cl : closure (((↑) : f ⁻¹' S → X) '' ((↑) ⁻¹' (f ⁻¹' B))) ⊆ closure (f ⁻¹' B) :=
      closure_mono (image_preimage_subset Subtype.val (f ⁻¹' B))
    have hxy : f x = y := by
      rcases hxS with hxy | hxB
      · exact hxy
      · exact False.elim (hx_notB hxB)
    exact ⟨x, hsub_cl hx_cl, hxy⟩

/-- Being a hereditarily quotient map is local on the target for continuous maps: given an open
cover `U` of `Y` and a continuous map `f : X → Y`, `f` is hereditarily quotient if and only if
every restriction `(U i : Set Y).restrictPreimage f` is hereditarily quotient. -/
theorem TopologicalSpace.IsOpenCover.isHereditarilyQuotientMap_iff_restrictPreimage
    {U : ι → Opens Y} {f : X → Y} (hU : IsOpenCover U) (hf : Continuous f) :
    IsHereditarilyQuotientMap f ↔
      ∀ i, IsHereditarilyQuotientMap ((U i : Set Y).restrictPreimage f) := by
  refine ⟨fun h i ↦ h.restrictPreimage _, fun h ↦ ⟨hf, fun y ↦ ?_, fun y W hW hsub ↦ ?_⟩⟩
  · obtain ⟨i, hy⟩ := hU.exists_mem y
    obtain ⟨⟨x, _⟩, hx⟩ := (h i).surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · obtain ⟨i, hy⟩ := hU.exists_mem y
    have hsub' : (U i : Set Y).restrictPreimage f ⁻¹' {⟨y, hy⟩} ⊆ Subtype.val ⁻¹' W :=
      fun x hx ↦ hsub (congrArg Subtype.val hx)
    have hnhds := (h i).2.2 ⟨y, hy⟩ (Subtype.val ⁻¹' W)
      (hW.preimage continuous_subtype_val) hsub'
    refine mem_of_superset ((U i).isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hnhds) ?_
    rintro _ ⟨⟨z, hz⟩, ⟨⟨x, hx⟩, hxW, hfx⟩, rfl⟩
    exact ⟨x, hxW, congrArg Subtype.val hfx⟩

/-- Being a bi-quotient map is local on the target for continuous maps: given an open cover `U` of
`Y` and a continuous map `f : X → Y`, `f` is bi-quotient if and only if every restriction
`(U i : Set Y).restrictPreimage f` is bi-quotient. -/
theorem TopologicalSpace.IsOpenCover.isBiquotientMap_iff_restrictPreimage
    {U : ι → Opens Y} {f : X → Y} (hU : IsOpenCover U) (hf : Continuous f) :
    IsBiquotientMap f ↔ ∀ i, IsBiquotientMap ((U i : Set Y).restrictPreimage f) := by
  refine ⟨fun h i ↦ h.restrictPreimage _, fun h ↦ ⟨hf, fun y 𝒰 hopen hcov ↦ ?_⟩⟩
  obtain ⟨i, hy⟩ := hU.exists_mem y
  let g : Set X → Set (f ⁻¹' (U i : Set Y)) := fun W ↦ Subtype.val ⁻¹' W
  let 𝒱 : Set (Set (f ⁻¹' (U i : Set Y))) := g '' 𝒰
  have h𝒱_open : ∀ V ∈ 𝒱, IsOpen V := by
    rintro _ ⟨W, hW𝒰, rfl⟩
    exact (hopen W hW𝒰).preimage continuous_subtype_val
  have h𝒱_cov : (U i : Set Y).restrictPreimage f ⁻¹' {⟨y, hy⟩} ⊆ ⋃₀ 𝒱 := fun x hx ↦ by
    rcases mem_sUnion.mp (hcov (congrArg Subtype.val hx)) with ⟨W, hW𝒰, hxW⟩
    exact mem_sUnion.mpr ⟨g W, ⟨W, hW𝒰, rfl⟩, hxW⟩
  rcases (h i).2 ⟨y, hy⟩ 𝒱 h𝒱_open h𝒱_cov with ⟨𝒢, h𝒢𝒱, h𝒢_nhds⟩
  classical
  choose φ hφ𝒰 hφ_eq using fun V (hV : V ∈ 𝒢) ↦ h𝒢𝒱 hV
  refine ⟨𝒢.attach.image (fun V ↦ φ V.1 V.2), fun W hW ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hW with ⟨V, _, rfl⟩
    exact hφ𝒰 V.1 V.2
  · refine mem_of_superset ((U i).isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr h𝒢_nhds) ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases mem_iUnion₂.mp hz with ⟨V, hV𝒢, x, hxV, hfx⟩
    have hxφ : x.1 ∈ φ V hV𝒢 := by
      have : x ∈ g (φ V hV𝒢) := by rwa [hφ_eq V hV𝒢]
      exact this
    exact mem_iUnion₂.mpr ⟨φ V hV𝒢,
      Finset.mem_image_of_mem _ (Finset.mem_attach 𝒢 ⟨V, hV𝒢⟩), x.1, hxφ, congrArg Subtype.val hfx⟩

end ArhangelskiiAndLocalAtTarget

section UltrafilterCharacterization

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- At a fixed point $y \in Y$, every open cover $\mathcal{U}$ of the fiber $f^{-1}(\{y\})$ has a
finite subfamily whose $f$-images cover a neighborhood of $y$ if and only if for every ultrafilter
$\mathcal{G}$ on $Y$ converging to $y$ ($\mathcal{G} \le \mathcal{N}(y)$), there exists a point
$x \in f^{-1}(\{y\})$ such that $f(W) \in \mathcal{G}$ for every neighborhood
$W \in \mathcal{N}(x)$. -/
lemma exists_finset_image_mem_nhds_iff_ultrafilter (f : X → Y) (y : Y) :
    (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → f ⁻¹' {y} ⊆ ⋃₀ 𝒰 →
      ∃ ℱ : Finset (Set X), ↑ℱ ⊆ 𝒰 ∧ (⋃ U ∈ ℱ, f '' U) ∈ 𝓝 y) ↔
    ∀ 𝒢 : Ultrafilter Y, ↑𝒢 ≤ 𝓝 y → ∃ x ∈ f ⁻¹' {y}, ∀ W ∈ 𝓝 x, f '' W ∈ 𝒢 := by
  refine ⟨fun hcov 𝒢 h𝒢 ↦ ?_, fun hultra 𝒰 hopen hsub ↦ ?_⟩
  · by_contra! hnot
    let 𝒰 : Set (Set X) := {U : Set X | IsOpen U ∧ f '' U ∉ 𝒢}
    have hsub : f ⁻¹' {y} ⊆ ⋃₀ 𝒰 := fun x hx ↦ by
      rcases hnot x hx with ⟨W, hW_nhds, hW𝒢⟩
      rcases mem_nhds_iff.mp hW_nhds with ⟨U, hUW, hU_open, hxU⟩
      exact mem_sUnion.mpr ⟨U, ⟨hU_open, fun hU𝒢 ↦
        hW𝒢 (mem_of_superset hU𝒢 (image_mono hUW))⟩, hxU⟩
    rcases hcov 𝒰 (fun _ hU ↦ hU.1) hsub with ⟨ℱ, hℱ𝒰, hℱ_nhds⟩
    rcases (Ultrafilter.finite_biUnion_mem_iff ℱ.finite_toSet).mp (h𝒢 hℱ_nhds) with ⟨U, hUℱ, hU𝒢⟩
    exact (hℱ𝒰 hUℱ).2 hU𝒢
  · by_contra! hnot
    let l : Filter Y := 𝓝 y ⊓ ⨅ U ∈ 𝒰, 𝓟 (f '' U)ᶜ
    have hl : l.NeBot := by
      rw [neBot_iff, Ne, ← empty_mem_iff_bot, mem_inf_iff]
      rintro ⟨V, hV, T, hT, hVT⟩
      rw [mem_biInf_principal] at hT
      rcases hT with ⟨I, hIf, hI𝒰, hIT⟩
      classical
      refine hnot hIf.toFinset (by simpa [subset_def] using hI𝒰) ?_
      refine mem_of_superset hV fun z hzV ↦ ?_
      have hzT : z ∉ T := fun hzT ↦ eq_empty_iff_forall_notMem.mp hVT.symm z ⟨hzV, hzT⟩
      have hzI : z ∉ ⋂ U ∈ I, (f '' U)ᶜ := fun h ↦ hzT (hIT h)
      simpa using hzI
    rcases Ultrafilter.exists_le l with ⟨𝒢, h𝒢⟩
    rcases le_inf_iff.mp h𝒢 with ⟨h𝒢_nhds, h𝒢_iInf⟩
    rcases hultra 𝒢 h𝒢_nhds with ⟨x, hx, hx𝒢⟩
    rcases mem_sUnion.mp (hsub hx) with ⟨U, hU𝒰, hxU⟩
    exact 𝒢.compl_notMem (hx𝒢 U ((hopen U hU𝒰).mem_nhds hxU))
      (le_principal_iff.mp (h𝒢_iInf.trans (iInf₂_le U hU𝒰)))

/-- **Ultrafilter characterization of bi-quotient maps**: a map $f : X \to Y$ is a bi-quotient map
if and only if $f$ is continuous and, for every $y \in Y$ and every ultrafilter $\mathcal{G}$ on
$Y$ converging to $y$ ($\mathcal{G} \le \mathcal{N}(y)$), there exists $x \in f^{-1}(\{y\})$ such
that $f(W) \in \mathcal{G}$ for every neighborhood $W \in \mathcal{N}(x)$. -/
theorem isBiquotientMap_iff_ultrafilter (f : X → Y) :
    IsBiquotientMap f ↔ Continuous f ∧
      ∀ (y : Y) (𝒢 : Ultrafilter Y), ↑𝒢 ≤ 𝓝 y → ∃ x ∈ f ⁻¹' {y}, ∀ W ∈ 𝓝 x, f '' W ∈ 𝒢 := by
  simp only [isBiquotientMap_iff, exists_finset_image_mem_nhds_iff_ultrafilter]

/-- Every surjective proper map between topological spaces is a bi-quotient map. -/
theorem IsProperMap.isBiquotientMap {f : X → Y} (hf : IsProperMap f)
    (hsurj : Function.Surjective f) : IsBiquotientMap f := by
  rw [isBiquotientMap_iff_ultrafilter]
  refine ⟨hf.continuous, fun y 𝒢 h𝒢 ↦ ?_⟩
  have : (comap f (𝒢 : Filter Y)).NeBot :=
    comap_neBot fun t ht ↦
      let ⟨z, hz⟩ := 𝒢.nonempty_of_mem ht
      let ⟨x, hx⟩ := hsurj z
      ⟨x, hx.symm ▸ hz⟩
  rcases Ultrafilter.exists_le (comap f (𝒢 : Filter Y)) with ⟨𝒰, h𝒰⟩
  have hmap : Ultrafilter.map f 𝒰 = 𝒢 :=
    Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr h𝒰)
  rcases hf.ultrafilter_le_nhds_of_tendsto
      ((map_le_iff_le_comap.mpr h𝒰).trans h𝒢) with ⟨x, hxy, hx_nhds⟩
  refine ⟨x, hxy, fun W hW ↦ ?_⟩
  rw [← hmap]
  exact image_mem_map (hx_nhds hW)

end UltrafilterCharacterization

section ProductTheorems

open Filter Set Topology

/-- The binary Cartesian product of two bi-quotient maps is a bi-quotient map. -/
theorem IsBiquotientMap.prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsBiquotientMap f) (hg : IsBiquotientMap g) :
    IsBiquotientMap (Prod.map f g) := by
  rw [isBiquotientMap_iff_ultrafilter] at hf hg ⊢
  refine ⟨hf.1.prodMap hg.1, fun y ℋ hℋ ↦ ?_⟩
  rcases hf.2 y.1 (Ultrafilter.map Prod.fst ℋ)
    ((map_mono hℋ).trans (continuous_fst.tendsto y)) with ⟨x₁, hx₁, hW₁⟩
  rcases hg.2 y.2 (Ultrafilter.map Prod.snd ℋ)
    ((map_mono hℋ).trans (continuous_snd.tendsto y)) with ⟨x₂, hx₂, hW₂⟩
  refine ⟨(x₁, x₂), Prod.ext hx₁ hx₂, fun U hU ↦ ?_⟩
  rcases mem_nhds_prod_iff.mp hU with ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩
  refine mem_of_superset (inter_mem (Ultrafilter.mem_map.mp (hW₁ W₁ hW₁_nhds))
    (Ultrafilter.mem_map.mp (hW₂ W₂ hW₂_nhds))) ?_
  rintro ⟨z₁, z₂⟩ ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩
  exact ⟨(a₁, a₂), hW_sub ⟨ha₁, ha₂⟩, rfl⟩

/-- The binary Cartesian product of two bi-quotient maps is a topological quotient map. -/
theorem IsBiquotientMap.isQuotientMap_prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsBiquotientMap f) (hg : IsBiquotientMap g) :
    Topology.IsQuotientMap (Prod.map f g) :=
  (hf.prodMap hg).isQuotientMap

/-- If `Prod.map f g` is a bi-quotient map and the source `X₂` of `g` is nonempty, then `f` is a
bi-quotient map. -/
theorem IsBiquotientMap.of_prodMap_left {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} [Nonempty X₂] (h : IsBiquotientMap (Prod.map f g)) :
    IsBiquotientMap f := by
  obtain ⟨x₂⟩ := ‹Nonempty X₂›
  have hf_cont : Continuous f :=
    continuous_fst.comp (h.continuous.comp (Continuous.prodMk_left x₂))
  have : Nonempty Y₂ := ⟨g x₂⟩
  have hcomp : IsBiquotientMap (f ∘ (Prod.fst : X₁ × X₂ → X₁)) := isBiquotientMap_fst.comp h
  exact IsBiquotientMap.of_comp continuous_fst hf_cont hcomp

/-- If `Prod.map f g` is a bi-quotient map and the source `X₁` of `f` is nonempty, then `g` is a
bi-quotient map. -/
theorem IsBiquotientMap.of_prodMap_right {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} [Nonempty X₁] (h : IsBiquotientMap (Prod.map f g)) :
    IsBiquotientMap g := by
  obtain ⟨x₁⟩ := ‹Nonempty X₁›
  have hg_cont : Continuous g :=
    continuous_snd.comp (h.continuous.comp (Continuous.prodMk_right x₁))
  have : Nonempty Y₁ := ⟨f x₁⟩
  have hcomp : IsBiquotientMap (g ∘ (Prod.snd : X₁ × X₂ → X₂)) := isBiquotientMap_snd.comp h
  exact IsBiquotientMap.of_comp continuous_snd hg_cont hcomp

/-- When both source spaces are nonempty, `Prod.map f g` is a bi-quotient map if and only if both
`f` and `g` are bi-quotient maps. -/
@[simp high]
theorem isBiquotientMap_prodMap_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [Nonempty X₁] [Nonempty X₂] {f : X₁ → Y₁} {g : X₂ → Y₂} :
    IsBiquotientMap (Prod.map f g) ↔ IsBiquotientMap f ∧ IsBiquotientMap g :=
  ⟨fun h ↦ ⟨h.of_prodMap_left, h.of_prodMap_right⟩, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩

/-- **Michael's product theorem**: arbitrary products of bi-quotient maps are bi-quotient maps.
For any indexed family $f_i : X_i \to Y_i$ ($i \in \iota$) of bi-quotient maps between topological
spaces, the Cartesian product map $\prod_{i \in \iota} f_i : \prod_{i \in \iota} X_i \to
\prod_{i \in \iota} Y_i$ is a bi-quotient map. -/
theorem IsBiquotientMap.piMap {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, IsBiquotientMap (f i)) :
    IsBiquotientMap (Pi.map f) := by
  rw [isBiquotientMap_iff_ultrafilter]
  refine ⟨continuous_pi fun i ↦ (hf i).continuous.comp (continuous_apply i), fun y ℋ hℋ ↦ ?_⟩
  have hℋ_coord : ∀ i, ↑(Ultrafilter.map (Function.eval i) ℋ) ≤ 𝓝 (y i) := fun i ↦
    (map_mono hℋ).trans ((continuous_apply i).tendsto y)
  choose x hx_eq hx_mem using fun i ↦
    ((isBiquotientMap_iff_ultrafilter (f i)).mp (hf i)).2 (y i)
      (Ultrafilter.map (Function.eval i) ℋ) (hℋ_coord i)
  refine ⟨x, funext hx_eq, fun U hU ↦ ?_⟩
  rw [nhds_pi, mem_pi'] at hU
  rcases hU with ⟨J, W, hW_nhds, hJW_sub⟩
  have hJ_mem : (⋂ i ∈ J, (Function.eval i) ⁻¹' (f i '' W i)) ∈ (↑ℋ : Filter (∀ i, Y i)) :=
    (biInter_finset_mem J).mpr fun i _ ↦
      Ultrafilter.mem_map.mp (hx_mem i (W i) (hW_nhds i))
  refine mem_of_superset hJ_mem fun z hz ↦ ?_
  have hzJ : ∀ i ∈ J, z i ∈ f i '' W i := by simpa using hz
  classical
  choose a haW haf using fun i (hi : i ∈ J) ↦ hzJ i hi
  choose b hb using fun i ↦ (hf i).surjective (z i)
  let x' : ∀ i, X i := fun i ↦ if hi : i ∈ J then a i hi else b i
  refine ⟨x', hJW_sub fun i (hi : i ∈ J) ↦ ?_, funext fun i ↦ ?_⟩
  · simp only [x', hi, ↓reduceDIte]
    exact haW i hi
  · dsimp [Pi.map, x']
    split_ifs with hi
    · exact haf i hi
    · exact hb i

/-- The Cartesian product of any indexed family of bi-quotient maps is a topological quotient
map. -/
theorem IsBiquotientMap.isQuotientMap_piMap {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, IsBiquotientMap (f i)) :
    Topology.IsQuotientMap (Pi.map f) :=
  (IsBiquotientMap.piMap hf).isQuotientMap

/-- If `Pi.map f` is a bi-quotient map and every factor space `X j` is nonempty, then each
coordinate map `f i` is a bi-quotient map. -/
theorem IsBiquotientMap.of_piMap {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    [∀ j, Nonempty (X j)] {f : ∀ i, X i → Y i} (h : IsBiquotientMap (Pi.map f)) (i : ι) :
    IsBiquotientMap (f i) := by
  classical
  let x₀ : ∀ j, X j := fun j ↦ Classical.arbitrary (X j)
  have : ∀ j, Nonempty (Y j) := fun j ↦ ⟨f j (x₀ j)⟩
  have heval : IsBiquotientMap (Function.eval i : (∀ j, Y j) → Y i) :=
    isBiquotientMap_of_isOpenMap (continuous_apply i) (Function.surjective_eval i)
      (isOpenMap_eval i)
  have hs_cont : Continuous (Function.update x₀ i) :=
    (continuous_update i).comp (continuous_const.prodMk continuous_id')
  have hfi_cont : Continuous (f i) := by
    have heq : f i = Function.eval i ∘ Pi.map f ∘ Function.update x₀ i := by
      ext x
      simp
    rw [heq]
    exact (continuous_apply i).comp (h.continuous.comp hs_cont)
  have hcomp : IsBiquotientMap (f i ∘ (Function.eval i : (∀ j, X j) → X i)) := heval.comp h
  exact IsBiquotientMap.of_comp (continuous_apply i) hfi_cont hcomp

/-- When all source factor spaces are nonempty, `Pi.map f` is a bi-quotient map if and only if
every factor `f i` is a bi-quotient map. -/
@[simp high]
theorem isBiquotientMap_piMap_iff {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, Nonempty (X i)] {f : ∀ i, X i → Y i} :
    IsBiquotientMap (Pi.map f) ↔ ∀ i, IsBiquotientMap (f i) :=
  ⟨fun h i ↦ h.of_piMap i, IsBiquotientMap.piMap⟩

/-- A product of surjective maps into discrete spaces is an open map. -/
lemma isOpenMap_pi_map_of_discreteTopology {ι : Type*} {A B : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    {q : ∀ i, A i → B i} (hq_surj : ∀ i, Function.Surjective (q i)) :
    IsOpenMap (Pi.map q) := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro b ⟨a, haW, rfl⟩
  have hW_nhds : W ∈ 𝓝 a := hW.mem_nhds haW
  rw [nhds_pi, mem_pi'] at hW_nhds
  rcases hW_nhds with ⟨s, t, ht, hst⟩
  let V : Set (∀ i, B i) := (s : Set ι).pi (fun i ↦ {q i (a i)})
  have hV_open : IsOpen V :=
    isOpen_set_pi s.finite_toSet (fun i _ ↦ isOpen_discrete {q i (a i)})
  refine mem_of_superset (hV_open.mem_nhds (fun i _ ↦ rfl)) fun b' hb' ↦ ?_
  classical
  choose c hc using fun i ↦ hq_surj i (b' i)
  let a' : ∀ i, A i := fun i ↦ if i ∈ (s : Set ι) then a i else c i
  refine ⟨a', hst (fun i hi ↦ ?_), funext fun i ↦ ?_⟩
  · simp only [a', hi, ↓reduceIte]
    exact mem_of_mem_nhds (ht i)
  · dsimp [Pi.map, a']
    split_ifs with hi
    · exact (hb' i hi).symm
    · exact hc i

/-- A Cartesian product of continuous surjective maps into discrete spaces is a bi-quotient map. -/
lemma isBiquotientMap_pi_map_of_discreteTopology {ι : Type*} {A B : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    {q : ∀ i, A i → B i} (hq_cont : ∀ i, Continuous (q i))
    (hq_surj : ∀ i, Function.Surjective (q i)) :
    IsBiquotientMap (Pi.map q) :=
  IsBiquotientMap.piMap fun i ↦ isBiquotientMap_of_discreteTopology (hq_cont i) (hq_surj i)

/-- A Cartesian product of continuous surjective maps into discrete spaces is a topological
quotient map. -/
lemma isQuotientMap_pi_map_of_discreteTopology {ι : Type*} {A B : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    {q : ∀ i, A i → B i} (hq_cont : ∀ i, Continuous (q i))
    (hq_surj : ∀ i, Function.Surjective (q i)) :
    Topology.IsQuotientMap (Pi.map q) :=
  (isBiquotientMap_pi_map_of_discreteTopology hq_cont hq_surj).isQuotientMap

/-- **Hausdorff quotient diagonal criterion for bi-quotient maps**: for a bi-quotient map
$\pi : X \to Y$, the codomain $Y$ is Hausdorff ($T_2$) if and only if the kernel pair
$\{(x_1, x_2) \in X \times X \mid \pi(x_1) = \pi(x_2)\}$ is closed in $X \times X$. -/
theorem IsBiquotientMap.t2Space_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsBiquotientMap π) :
    T2Space Y ↔ IsClosed {q : X × X | π q.1 = π q.2} := by
  rw [t2_iff_isClosed_diagonal, ← (hπ.isQuotientMap_prodMap hπ).isCoinducing.isClosed_preimage]
  rfl

end ProductTheorems
