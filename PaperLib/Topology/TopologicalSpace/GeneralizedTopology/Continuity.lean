module

public import PaperLib.Topology.TopologicalSpace.GeneralizedTopology.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Regular

/-!
# Continuity, Connectedness, and Separation for Generalized Topological Spaces

This module develops continuity (`PaperLib.GeneralizedTopology.Continuous`,
`PaperLib.GeneralizedTopology.ContinuousAt`), connectedness
(`PaperLib.GeneralizedTopology.IsConnected`), Hausdorff separation
(`PaperLib.GeneralizedTopology.IsT2`), and normality (`PaperLib.GeneralizedTopology.IsNormal`) for
Császár generalized topological spaces, together with their compatibility with generated topologies
and ordinary topological spaces.

## Main definitions

* `PaperLib.GeneralizedTopology.Continuous`, `PaperLib.GeneralizedTopology.ContinuousAt`: global
  and pointwise $\langle \mu_X, \mu_Y \rangle$-continuity.
* `PaperLib.GeneralizedTopology.IsConnected`: connectedness of a generalized topological space.
* `PaperLib.GeneralizedTopology.IsT2`, `PaperLib.GeneralizedTopology.IsNormal`: Hausdorff and normal
  generalized topological spaces.

## Main results

* `PaperLib.GeneralizedTopology.continuous_id`, `PaperLib.GeneralizedTopology.Continuous.comp`,
  `PaperLib.GeneralizedTopology.continuous_const`: identity, composition, and constant maps.
* `PaperLib.GeneralizedTopology.continuous_iff_continuousAt`,
  `PaperLib.GeneralizedTopology.continuous_iff_isClosed`,
  `PaperLib.GeneralizedTopology.continuous_ofTopologicalSpace_iff`,
  `PaperLib.GeneralizedTopology.Continuous.continuous_generatedTopology`: pointwise, closed-set,
  and generated-topology characterizations of generalized continuity.
* `PaperLib.GeneralizedTopology.isConnected_iff_clopen`,
  `PaperLib.GeneralizedTopology.IsConnected.induce_range`,
  `PaperLib.GeneralizedTopology.IsConnected.isPreconnected_range`: clopen characterization and
  preservation of connectedness under generalized continuity.
* `PaperLib.GeneralizedTopology.isNormal_of_not_isStrong`,
  `PaperLib.GeneralizedTopology.isNormal_ofTopologicalSpace_iff`: vacuous normality of non-strong
  spaces and agreement with `NormalSpace` on ordinary topologies.

## References

* Á. Császár, *Generalized topology, generalized continuity*, Acta Mathematica Hungarica (2002),
  DOI `10.1023/a:1019713018007`.
* Á. Császár, *Separation axioms for generalized topologies*, Acta Mathematica Hungarica (2004),
  DOI `10.1023/b:amhu.0000034362.97008.c6`.
* W. K. Min, *Generalized continuous functions defined by generalized open sets on generalized
  topological spaces*, Acta Mathematica Hungarica (2009), DOI `10.1007/s10474-009-9037-6`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN `0-13-181629-2`.
-/

public section

open Set

namespace PaperLib.GeneralizedTopology

section Continuity

variable {X Y Z : Type*} (μX : GeneralizedTopology X) (μY : GeneralizedTopology Y)
  (μZ : GeneralizedTopology Z)

/-- A map `f : X → Y` is `⟨μX, μY⟩`-continuous if preimages of `μY`-open sets are `μX`-open. -/
def Continuous (f : X → Y) : Prop :=
  ∀ V : Set Y, μY.IsOpen V → μX.IsOpen (f ⁻¹' V)

/-- Definitional equation for `PaperLib.GeneralizedTopology.Continuous`. -/
lemma continuous_def (f : X → Y) :
    μX.Continuous μY f = ∀ V : Set Y, μY.IsOpen V → μX.IsOpen (f ⁻¹' V) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.Continuous`. -/
@[grind =]
lemma continuous_iff (f : X → Y) :
    μX.Continuous μY f ↔ ∀ V : Set Y, μY.IsOpen V → μX.IsOpen (f ⁻¹' V) := by rfl

/-- A map `f : X → Y` is `⟨μX, μY⟩`-continuous at `x : X` if every `μY`-open neighborhood of
`f x` contains `f '' U` for some `μX`-open neighborhood `U` of `x`. -/
def ContinuousAt (f : X → Y) (x : X) : Prop :=
  ∀ V : Set Y, μY.IsOpen V → f x ∈ V → ∃ U : Set X, μX.IsOpen U ∧ x ∈ U ∧ f '' U ⊆ V

/-- Definitional equation for `PaperLib.GeneralizedTopology.ContinuousAt`. -/
lemma continuousAt_def (f : X → Y) (x : X) :
    μX.ContinuousAt μY f x =
      ∀ V : Set Y, μY.IsOpen V → f x ∈ V → ∃ U : Set X, μX.IsOpen U ∧ x ∈ U ∧ f '' U ⊆ V := by
  rfl

/-- The identity map is `⟨μX, μX⟩`-continuous. -/
theorem continuous_id : μX.Continuous μX id := by
  intro _ hV
  exact hV

variable {μX μY μZ}

/-- Composition of continuous maps is continuous. -/
theorem Continuous.comp {g : Y → Z} {f : X → Y} (hg : μY.Continuous μZ g)
    (hf : μX.Continuous μY f) : μX.Continuous μZ (g ∘ f) := by
  intro V hV
  exact hf (g ⁻¹' V) (hg V hV)

variable (μX μY)

/-- Every constant map from a strong GT space is continuous. -/
theorem continuous_const (hμX : μX.IsStrong) (c : Y) :
    μX.Continuous μY (fun _ ↦ c) := by
  intro V _
  by_cases hc : c ∈ V
  · simpa [preimage_const_of_mem hc] using μX.isOpen_univ_of_isStrong hμX
  · simp [preimage_const_of_notMem hc]

/-- Global continuity is equivalent to pointwise continuity at every point. -/
theorem continuous_iff_continuousAt (f : X → Y) :
    μX.Continuous μY f ↔ ∀ x : X, μX.ContinuousAt μY f x := by
  constructor
  · intro hf x V hV hfx
    exact ⟨f ⁻¹' V, hf V hV, hfx, image_preimage_subset f V⟩
  · intro hf V hV
    have hpre : f ⁻¹' V = ⋃ x : {x // f x ∈ V},
        Classical.choose (hf x.1 V hV x.2) := by
      ext y
      constructor
      · intro hy
        obtain ⟨_, hyU, _⟩ := Classical.choose_spec (hf y V hV hy)
        exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyU⟩
      · intro hy
        obtain ⟨⟨x, hxV⟩, hyU⟩ := mem_iUnion.mp hy
        exact (Classical.choose_spec (hf x V hV hxV)).2.2 ⟨y, hyU, rfl⟩
    rw [hpre]
    exact μX.isOpen_iUnion fun ⟨x, hxV⟩ ↦ (Classical.choose_spec (hf x V hV hxV)).1

/-- Continuity is equivalent to preimages of `μY`-closed sets being `μX`-closed. -/
theorem continuous_iff_isClosed (f : X → Y) :
    μX.Continuous μY f ↔ ∀ F : Set Y, μY.IsClosed F → μX.IsClosed (f ⁻¹' F) := by
  constructor
  · intro hf F hF
    rw [isClosed_iff, ← preimage_compl]
    exact hf Fᶜ ((isClosed_iff μY).mp hF)
  · intro hf V hV
    have hVc : μY.IsClosed Vᶜ := by rw [isClosed_iff, compl_compl]; exact hV
    have hpre := hf Vᶜ hVc
    rw [isClosed_iff, ← preimage_compl, compl_compl] at hpre
    exact hpre

/-- Continuity between generalized topologies matches ordinary continuity when both come from
`TopologicalSpace` structures. -/
theorem continuous_ofTopologicalSpace_iff (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
    (f : X → Y) :
    (ofTopologicalSpace tX).Continuous (ofTopologicalSpace tY) f ↔
      @_root_.Continuous X Y tX tY f := by
  let _ := tX
  let _ := tY
  rw [continuous_iff, _root_.continuous_def]
  simp only [isOpen_ofTopologicalSpace_iff]
  rfl

/-- A `⟨μX, μY⟩`-continuous map is continuous with respect to the generated topologies. -/
theorem Continuous.continuous_generatedTopology {f : X → Y} (hf : μX.Continuous μY f) :
    @_root_.Continuous X Y μX.generatedTopology μY.generatedTopology f := by
  let _ := μX.generatedTopology
  let _ := μY.generatedTopology
  rw [_root_.continuous_def]
  intro V hV
  change TopologicalSpace.GenerateOpen {U : Set Y | μY.IsOpen U} V at hV
  induction hV with
  | basic U hU => exact μX.isOpen_generatedTopology_of_isOpen (hf U hU)
  | univ => exact _root_.isOpen_univ
  | inter U W _ _ ihU ihW => simpa only [preimage_inter] using ihU.inter ihW
  | sUnion S _ ihS =>
    simpa only [preimage_sUnion] using
      _root_.isOpen_iUnion fun U ↦ _root_.isOpen_iUnion fun hU ↦ ihS U hU

end Continuity

section ConnectedAndSeparation

variable {X Y : Type*} (μ : GeneralizedTopology X)

/-- A generalized topological space `(X, μ)` is connected if `X` cannot be partitioned into two
nonempty disjoint `μ`-open sets. -/
def IsConnected : Prop :=
  ∀ U V : Set X, μ.IsOpen U → μ.IsOpen V → Disjoint U V → U ∪ V = univ →
    U = ∅ ∨ V = ∅

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsConnected`. -/
lemma isConnected_def :
    μ.IsConnected =
      ∀ U V : Set X, μ.IsOpen U → μ.IsOpen V → Disjoint U V → U ∪ V = univ →
        U = ∅ ∨ V = ∅ := by rfl

/-- Characterization of connectedness for GT spaces in terms of clopen sets. -/
theorem isConnected_iff_clopen :
    μ.IsConnected ↔ ∀ A : Set X, μ.IsOpen A → μ.IsClosed A → A = ∅ ∨ A = univ := by
  constructor
  · intro hc A hAo hAc
    rcases hc A Aᶜ hAo ((isClosed_iff μ).mp hAc) disjoint_compl_right (union_compl_self A) with
      h | h
    · exact Or.inl h
    · exact Or.inr (compl_empty_iff.mp h)
  · intro hcl U V hUo hVo hUV hUVu
    have hUc : μ.IsClosed U := by
      have hVc : Uᶜ = V := by
        ext x
        constructor
        · intro hx
          have : x ∈ U ∪ V := hUVu ▸ mem_univ x
          exact this.resolve_left hx
        · intro hxV hxU
          exact hUV.le_bot ⟨hxU, hxV⟩
      rw [isClosed_iff, hVc]
      exact hVo
    rcases hcl U hUo hUc with rfl | rfl
    · exact Or.inl rfl
    · right
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hxV
      exact hUV.le_bot ⟨mem_univ x, hxV⟩

/-- The image of a connected GT space under a `⟨μX, μY⟩`-continuous map is connected in the
subspace generalized topology `μY.induce (Set.range f)`. -/
theorem IsConnected.induce_range {μX : GeneralizedTopology X} (μY : GeneralizedTopology Y)
    (hμ : μX.IsConnected) {f : X → Y} (hf : μX.Continuous μY f) :
    (μY.induce (range f)).IsConnected := by
  intro U V hU hV hUV hUVu
  obtain ⟨U', hU', rfl⟩ := (isOpen_induce_iff μY).mp hU
  obtain ⟨V', hV', rfl⟩ := (isOpen_induce_iff μY).mp hV
  have hpreU : μX.IsOpen (f ⁻¹' U') := hf U' hU'
  have hpreV : μX.IsOpen (f ⁻¹' V') := hf V' hV'
  have hdisj : Disjoint (f ⁻¹' U') (f ⁻¹' V') := by
    rw [disjoint_left]
    intro x hxU hxV
    exact hUV.le_bot (show (⟨f x, ⟨x, rfl⟩⟩ : range f) ∈
      Subtype.val ⁻¹' U' ∩ Subtype.val ⁻¹' V' from ⟨hxU, hxV⟩)
  have huniv : f ⁻¹' U' ∪ f ⁻¹' V' = univ := by
    ext x
    simp only [mem_union, mem_preimage, mem_univ, iff_true]
    exact show (⟨f x, ⟨x, rfl⟩⟩ : range f) ∈ Subtype.val ⁻¹' U' ∪ Subtype.val ⁻¹' V' from
      hUVu ▸ mem_univ _
  rcases hμ (f ⁻¹' U') (f ⁻¹' V') hpreU hpreV hdisj huniv with hU0 | hV0
  · left
    ext ⟨y, x, rfl⟩
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hyU
    have hx : x ∈ (∅ : Set X) := hU0 ▸ hyU
    exact hx
  · right
    ext ⟨y, x, rfl⟩
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hyV
    have hx : x ∈ (∅ : Set X) := hV0 ▸ hyV
    exact hx

/-- The image of a connected GT space under a map continuous into a topological space is
topologically preconnected. -/
theorem IsConnected.isPreconnected_range {μ : GeneralizedTopology X} (hμ : μ.IsConnected)
    [TopologicalSpace Y] {f : X → Y} (hf : μ.Continuous (ofTopologicalSpace inferInstance) f) :
    IsPreconnected (range f) := by
  intro U V hUo hVo hRUV hRU hRV
  by_contra! hne
  have hdisj : Disjoint (f ⁻¹' U) (f ⁻¹' V) := by
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
    rintro ⟨hxU, hxV⟩
    have : f x ∈ (∅ : Set Y) := hne ▸ ⟨⟨x, rfl⟩, hxU, hxV⟩
    exact this
  have huniv : f ⁻¹' U ∪ f ⁻¹' V = univ := by
    ext x
    simp only [mem_union, mem_preimage, mem_univ, iff_true]
    exact hRUV ⟨x, rfl⟩
  have hpreU : μ.IsOpen (f ⁻¹' U) := hf U ((isOpen_ofTopologicalSpace_iff _ U).mpr hUo)
  have hpreV : μ.IsOpen (f ⁻¹' V) := hf V ((isOpen_ofTopologicalSpace_iff _ V).mpr hVo)
  rcases hμ (f ⁻¹' U) (f ⁻¹' V) hpreU hpreV hdisj huniv with hU | hV
  · obtain ⟨y, ⟨x, rfl⟩, hxU⟩ := hRU
    have hx : x ∈ (∅ : Set X) := hU ▸ hxU
    exact hx
  · obtain ⟨y, ⟨x, rfl⟩, hxV⟩ := hRV
    have hx : x ∈ (∅ : Set X) := hV ▸ hxV
    exact hx

/-- A generalized topological space `(X, μ)` is Hausdorff ($T_2$) if distinct points have
disjoint `μ`-open neighborhoods. -/
def IsT2 : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V : Set X, μ.IsOpen U ∧ μ.IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsT2`. -/
lemma isT2_def :
    μ.IsT2 =
      ∀ x y : X, x ≠ y → ∃ U V : Set X,
        μ.IsOpen U ∧ μ.IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by rfl

/-- A generalized topological space `(X, μ)` is normal if disjoint `μ`-closed sets can be
separated by disjoint `μ`-open sets. -/
def IsNormal : Prop :=
  ∀ A B : Set X, μ.IsClosed A → μ.IsClosed B → Disjoint A B →
    ∃ U V : Set X, μ.IsOpen U ∧ μ.IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsNormal`. -/
lemma isNormal_def :
    μ.IsNormal =
      ∀ A B : Set X, μ.IsClosed A → μ.IsClosed B → Disjoint A B →
        ∃ U V : Set X, μ.IsOpen U ∧ μ.IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by rfl

/-- Every non-strong generalized topological space is vacuously normal. -/
theorem isNormal_of_not_isStrong (h : ¬ μ.IsStrong) : μ.IsNormal := by
  intro _ _ hA hB hAB
  exact (μ.not_disjoint_of_not_isStrong h hA hB hAB).elim

/-- Normality of `ofTopologicalSpace t` matches `NormalSpace` for `t`. -/
theorem isNormal_ofTopologicalSpace_iff (t : TopologicalSpace X) :
    (ofTopologicalSpace t).IsNormal ↔ @NormalSpace X t := by
  let _ := t
  constructor
  · intro h
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
      h A B ((isClosed_ofTopologicalSpace_iff t A).mpr hA)
        ((isClosed_ofTopologicalSpace_iff t B).mpr hB) hAB
    exact ⟨U, V, (isOpen_ofTopologicalSpace_iff t U).mp hUo,
      (isOpen_ofTopologicalSpace_iff t V).mp hVo, hAU, hBV, hUV⟩
  · intro h A B hA hB hAB
    rw [isClosed_ofTopologicalSpace_iff] at hA hB
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := h.normal A B hA hB hAB
    exact ⟨U, V, (isOpen_ofTopologicalSpace_iff t U).mpr hUo,
      (isOpen_ofTopologicalSpace_iff t V).mpr hVo, hAU, hBV, hUV⟩

end ConnectedAndSeparation

end PaperLib.GeneralizedTopology
