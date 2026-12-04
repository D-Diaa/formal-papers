module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Stone--Čech Compactifications of Quotients along Closed Discrete Subsets

This module develops quotients of topological spaces by equivalence relations supported on closed
discrete subsets and describes their Stone--Čech compactifications via ultrafilter set limits:

1. **Equivalence relations supported on a subset (`Setoid.IsSupportedOn`)**: the predicate
   asserting that every nontrivial equivalence class of `s : Setoid X` lies inside `V : Set X`,
   together with monotonicity, saturation identities, and nontrivial witnesses on `ℕ` and `Bool`.
2. **Closed-map and normality preservation (Engelking Prop. 2.4.3)**: if `V ⊆ X` is closed and
   discrete and `s` is supported on `V`, then `Quotient.mk s` is a closed map, `Quotient.mk s '' V`
   is closed and discrete in `Quotient s`, and `T1Space`, `NormalSpace`, and `T4Space` descend to
   `Quotient s`.
3. **Induced Stone--Čech equivalence relation and quotient homeomorphism**: for a $T_4$ space $X$,
   closed discrete $V \subseteq X$, and `s` supported on `V`, the ultrafilter set limits
   `stoneCechQuotientClass s V U` ($V_U = \bigcap_{J \in U} \overline{\bigcup_{i \in J} V_i}$) form
   a pairwise disjoint family of closed subsets of $\overline{\eta_X(V)} \subseteq \beta X$, the
   induced relation `stoneCechQuotientRel s V` coincides with the kernel of
   `stoneCechQuotientMap s : StoneCech X → StoneCech (Quotient s)`, and
   `stoneCechQuotientHomeomorph` identifies `Quotient (stoneCechQuotientSetoid ...)` with
   `StoneCech (Quotient s)`.
4. **Single-class collapse**: `collapseSetoid V` preserves `T4Space`, and
   `stoneCechCollapseHomeomorph` gives
   `Quotient (collapseSetoid (closure (stoneCechUnit '' V))) ≃ₜ`
   `StoneCech (Quotient (collapseSetoid V))` for both empty and nonempty `V`.
5. **Binary sums and gluing along closed discrete families**: functoriality
   `stoneCechSumHomeomorph : StoneCech (X ⊕ Y) ≃ₜ StoneCech X ⊕ StoneCech Y`, injectivity of
   ultrafilter point limits along closed discrete embeddings, normality of
   `Quotient (sumGlueSetoid a b)`, and `stoneCechSumGlueHomeomorph :
   Quotient (betaSumGlueSetoid a b) ≃ₜ StoneCech (Quotient (sumGlueSetoid a b))` for arbitrary
   index types `I`.

## Main declarations

- `Setoid.IsSupportedOn`, `Setoid.isSupportedOn_def`, `Setoid.isSupportedOn_iff`,
  `Setoid.IsSupportedOn.mono`, `Setoid.isSupportedOn_bot`, `Setoid.isSupportedOn_univ`,
  `Setoid.exists_isSupportedOn_nat`, `Setoid.exists_not_isSupportedOn_bool`.
- `TopologicalSpace.isClosedMap_quotientMk_of_isSupportedOn`,
  `TopologicalSpace.isClosed_quotientImage_of_isSupportedOn`,
  `TopologicalSpace.discreteTopology_quotientImage_of_isSupportedOn`,
  `TopologicalSpace.t1Space_quotient_of_isSupportedOn`,
  `TopologicalSpace.normalSpace_quotient_of_isSupportedOn`,
  `TopologicalSpace.t4Space_quotient_of_isSupportedOn`.
- `TopologicalSpace.quotientClassSet`, `TopologicalSpace.stoneCechQuotientClass`,
  `TopologicalSpace.pairwise_disjoint_stoneCechQuotientClass`,
  `TopologicalSpace.stoneCechQuotientRel`, `TopologicalSpace.equivalence_stoneCechQuotientRel`,
  `TopologicalSpace.stoneCechQuotientSetoid`, `TopologicalSpace.stoneCechQuotientMap`,
  `TopologicalSpace.stoneCechQuotientMap_eq_iff`, `TopologicalSpace.stoneCechQuotientHomeomorph`.
- `TopologicalSpace.collapseSetoid`, `TopologicalSpace.t4Space_collapse_of_isClosed_discrete`,
  `TopologicalSpace.stoneCechQuotientRel_collapseSetoid_iff`,
  `TopologicalSpace.stoneCechCollapseHomeomorph`.
- `TopologicalSpace.stoneCechSumHomeomorph`,
  `TopologicalSpace.injective_ultrafilterPointLim_stoneCechUnit_comp`,
  `TopologicalSpace.sumGlueSetoid`, `TopologicalSpace.betaSumGlueSetoid`,
  `TopologicalSpace.t4Space_sumGlue`,
  `TopologicalSpace.betaSumGlueSetoid_iff_stoneCechQuotientMap_eq`,
  `TopologicalSpace.stoneCechSumGlueHomeomorph`.
-/

@[expose] public section

universe u v w

/-! ### 1. Equivalence relations supported on a subset -/

namespace Setoid
section IsSupportedOn
variable {X : Type u}

/-- An equivalence relation `s : Setoid X` is *supported on* `V : Set X` if every pair of distinct
`s`-equivalent elements belongs to `V`. Equivalently, every `s`-equivalence class meeting `Vᶜ` is
a singleton. -/
def IsSupportedOn (s : Setoid X) (V : Set X) : Prop :=
  ∀ ⦃x y : X⦄, s x y → x ≠ y → x ∈ V ∧ y ∈ V

/-- Definitional unfolding of `Setoid.IsSupportedOn`. -/
theorem isSupportedOn_def (s : Setoid X) (V : Set X) :
    s.IsSupportedOn V = ∀ ⦃x y : X⦄, s x y → x ≠ y → x ∈ V ∧ y ∈ V := rfl

@[simp, grind =]
theorem isSupportedOn_iff {s : Setoid X} {V : Set X} :
    s.IsSupportedOn V ↔ ∀ ⦃x y : X⦄, s x y → x ≠ y → x ∈ V ∧ y ∈ V := Iff.rfl

/-- `Setoid.IsSupportedOn` is monotone with respect to enlarging the support subset `V`. -/
theorem IsSupportedOn.mono {s : Setoid X} {V W : Set X}
    (hs : s.IsSupportedOn V) (hVW : V ⊆ W) : s.IsSupportedOn W :=
  fun _ _ hxy hne ↦ ⟨hVW (hs hxy hne).1, hVW (hs hxy hne).2⟩

/-- The equality setoid `⊥` is supported on every subset `V`. -/
theorem isSupportedOn_bot (V : Set X) : (⊥ : Setoid X).IsSupportedOn V :=
  fun _ _ hxy hne ↦ (hne hxy).elim

/-- Every equivalence relation on `X` is supported on `Set.univ`. -/
theorem isSupportedOn_univ (s : Setoid X) : s.IsSupportedOn Set.univ :=
  fun _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- If `s` is supported on `V` and `x ∉ V`, then any `y` with `s x y` equals `x`. -/
theorem IsSupportedOn.eq_of_notMem_left {s : Setoid X} {V : Set X}
    (hs : s.IsSupportedOn V) {x y : X} (hxy : s x y) (hx : x ∉ V) : x = y :=
  by_contra fun hne ↦ hx (hs hxy hne).1

/-- If `s` is supported on `V` and `y ∉ V`, then any `x` with `s x y` equals `y`. -/
theorem IsSupportedOn.eq_of_notMem_right {s : Setoid X} {V : Set X}
    (hs : s.IsSupportedOn V) {x y : X} (hxy : s x y) (hy : y ∉ V) : x = y :=
  by_contra fun hne ↦ hy (hs hxy hne).2

/-- If `s` is supported on `V` and `x ∉ V`, then `Quotient.mk s x = Quotient.mk s y` iff `x = y`. -/
theorem IsSupportedOn.mk_eq_mk_iff_of_notMem {s : Setoid X} {V : Set X}
    (hs : s.IsSupportedOn V) {x y : X} (hx : x ∉ V) :
    Quotient.mk s x = Quotient.mk s y ↔ x = y :=
  ⟨fun h ↦ hs.eq_of_notMem_left (Quotient.exact h) hx, fun h ↦ h ▸ rfl⟩

/-- The `s`-saturation of `A : Set X` when `s` is supported on `V` decomposes as
`A ∪ {x ∈ V | ∃ a ∈ A ∩ V, s x a}`. -/
theorem IsSupportedOn.preimage_mk_image {s : Setoid X} {V : Set X}
    (hs : s.IsSupportedOn V) (A : Set X) :
    Quotient.mk s ⁻¹' (Quotient.mk s '' A) = A ∪ {x ∈ V | ∃ a ∈ A ∩ V, s x a} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨a, haA, hax⟩
    have hxa : s x a := s.symm (Quotient.exact hax)
    by_cases h : x = a
    · exact Or.inl (h ▸ haA)
    · obtain ⟨hxV, haV⟩ := hs hxa h
      exact Or.inr ⟨hxV, a, ⟨haA, haV⟩, hxa⟩
  · rintro (hxA | ⟨_, a, ⟨haA, _⟩, hxa⟩)
    · exact ⟨x, hxA, rfl⟩
    · exact ⟨a, haA, Quotient.sound (s.symm hxa)⟩

/-- When `s` is supported on `V`, `V` itself is `s`-saturated. -/
theorem IsSupportedOn.preimage_mk_image_self {s : Setoid X} {V : Set X}
    (hs : s.IsSupportedOn V) : Quotient.mk s ⁻¹' (Quotient.mk s '' V) = V := by
  rw [hs.preimage_mk_image]
  exact Set.union_eq_left.mpr fun _ hx ↦ hx.1

/-- Positive witness for `Setoid.IsSupportedOn` on the nontrivial carrier `ℕ`: identifying `0` and
`1` defines a nontrivial equivalence relation supported on the proper subset `{0, 1}`. -/
theorem exists_isSupportedOn_nat :
    ∃ (s : Setoid ℕ) (V : Set ℕ), s 0 1 ∧ V ≠ Set.univ ∧ s.IsSupportedOn V := by
  let V : Set ℕ := {0, 1}
  let s : Setoid ℕ := ⟨fun x y ↦ x = y ∨ (x ∈ V ∧ y ∈ V),
    ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩),
      fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _⟩ ↦
        h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩⟩
  refine ⟨s, V, Or.inr ⟨by simp [V], by simp [V]⟩, fun h ↦ ?_,
    fun _ _ hxy hne ↦ hxy.resolve_left hne⟩
  have h2 : (2 : ℕ) ∈ V := h ▸ Set.mem_univ 2
  simp [V] at h2

/-- Negative witness for `Setoid.IsSupportedOn` on the nontrivial carrier `Bool`: the total
equivalence relation `⊤` on `Bool` is not supported on `{true}`. -/
theorem exists_not_isSupportedOn_bool :
    ∃ (s : Setoid Bool) (V : Set Bool), ¬ s.IsSupportedOn V :=
  ⟨⊤, {true}, fun h ↦ by simpa using (h (x := true) (y := false) trivial (by decide)).2⟩

end IsSupportedOn
end Setoid

/-! ### 2. Quotients supported on closed discrete subsets -/

namespace TopologicalSpace

open Filter Function Set Topology

/-- Distinct ultrafilters admit a set in the first whose complement lies in the second. -/
private lemma exists_mem_compl_mem_of_ne {α : Type*} {U₁ U₂ : Ultrafilter α} (hne : U₁ ≠ U₂) :
    ∃ J : Set α, J ∈ U₁ ∧ Jᶜ ∈ U₂ := by
  by_contra h
  push Not at h
  apply hne; ext J
  exact ⟨fun hJ ↦ Ultrafilter.compl_notMem_iff.mp (h J hJ), fun hJ ↦ by_contra fun hJ₁ ↦
    h Jᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hJ₁) (by simpa using hJ)⟩

section ClosedDiscreteQuotient
variable {X : Type u} [TopologicalSpace X]

/-- Every subset of a closed discrete subspace is closed in the ambient space. -/
private lemma isClosed_of_subset_closed_discrete {V A : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hAV : A ⊆ V) : IsClosed A := by
  have hcl : IsClosed ((Subtype.val : V → X) '' ((Subtype.val : V → X) ⁻¹' A)) :=
    hV_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  rwa [Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hAV)] at hcl

variable {s : Setoid X} {V : Set X}

/-- **Closedness of quotients supported on closed discrete subsets**: if `V ⊆ X` is closed and
discrete and `s : Setoid X` is supported on `V`, then the quotient map `Quotient.mk s` is a closed
map. -/
theorem isClosedMap_quotientMk_of_isSupportedOn
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V) :
    IsClosedMap (Quotient.mk s) := by
  intro A hA
  rw [isClosed_coinduced]
  change IsClosed (Quotient.mk s ⁻¹' (Quotient.mk s '' A))
  rw [hs.preimage_mk_image]
  exact hA.union (isClosed_of_subset_closed_discrete hV_closed hV_disc fun _ hx ↦ hx.1)

/-- If `V ⊆ X` is closed and discrete and `s` is supported on `V`, then `Quotient.mk s '' V` is
closed in `Quotient s`. -/
theorem isClosed_quotientImage_of_isSupportedOn
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V) :
    IsClosed (Quotient.mk s '' V) :=
  isClosedMap_quotientMk_of_isSupportedOn hV_closed hV_disc hs V hV_closed

/-- If `V ⊆ X` is closed and discrete and `s` is supported on `V`, then `Quotient.mk s '' V`
carries the discrete subspace topology in `Quotient s`. -/
theorem discreteTopology_quotientImage_of_isSupportedOn
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V) :
    DiscreteTopology (Quotient.mk s '' V) := by
  rw [discreteTopology_iff_forall_isClosed]
  intro T
  have hsub : Quotient.mk s ⁻¹' ((Subtype.val : Quotient.mk s '' V → Quotient s) '' T) ⊆ V :=
    fun x hx ↦ hs.preimage_mk_image_self ▸
      Set.preimage_mono (Subtype.coe_image_subset (Quotient.mk s '' V) T) hx
  have hcl : IsClosed ((Subtype.val : Quotient.mk s '' V → Quotient s) '' T) := by
    rw [isClosed_coinduced]
    exact isClosed_of_subset_closed_discrete hV_closed hV_disc hsub
  rw [← Set.preimage_image_eq T Subtype.val_injective]
  exact hcl.preimage continuous_subtype_val

/-- If `X` is $T_1$, `V ⊆ X` is closed and discrete, and `s` is supported on `V`, then `Quotient s`
is $T_1$. -/
theorem t1Space_quotient_of_isSupportedOn [T1Space X]
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V) :
    T1Space (Quotient s) := ⟨fun y ↦ by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rw [← Set.image_singleton]
  exact isClosedMap_quotientMk_of_isSupportedOn hV_closed hV_disc hs {x} isClosed_singleton⟩

/-- If `X` is normal, `V ⊆ X` is closed and discrete, and `s` is supported on `V`, then
`Quotient s` is normal. -/
theorem normalSpace_quotient_of_isSupportedOn [NormalSpace X]
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V) :
    NormalSpace (Quotient s) := ⟨fun F₁ F₂ hF₁ hF₂ hdisj ↦ by
  obtain ⟨O₁', O₂', hO₁', hO₂', hAO₁', hBO₂', hO'_disj⟩ := normal_separation
    (hF₁.preimage continuous_quotient_mk') (hF₂.preimage continuous_quotient_mk')
    (hdisj.preimage (Quotient.mk s))
  let O₁ : Set X := O₁' \ (V \ (Quotient.mk s ⁻¹' F₁))
  let O₂ : Set X := O₂' \ (V \ (Quotient.mk s ⁻¹' F₂))
  have hAO₁ : Quotient.mk s ⁻¹' F₁ ⊆ O₁ := fun _ hx ↦ ⟨hAO₁' hx, fun h ↦ h.2 hx⟩
  have hBO₂ : Quotient.mk s ⁻¹' F₂ ⊆ O₂ := fun _ hx ↦ ⟨hBO₂' hx, fun h ↦ h.2 hx⟩
  have hsat : ∀ {F : Set (Quotient s)} {O' : Set X},
      Quotient.mk s ⁻¹' F ⊆ O' \ (V \ (Quotient.mk s ⁻¹' F)) →
      Quotient.mk s ⁻¹' (Quotient.mk s '' (O' \ (V \ (Quotient.mk s ⁻¹' F)))) =
        O' \ (V \ (Quotient.mk s ⁻¹' F)) := fun {F O'} hsub ↦
    Subset.antisymm (fun x ⟨a, haO, hax⟩ ↦ by
      by_cases h : x = a
      · exact h ▸ haO
      · have hxa : s x a := s.symm (Quotient.exact hax)
        have haF : a ∈ Quotient.mk s ⁻¹' F :=
          by_contra fun ha_not ↦ haO.2 ⟨(hs hxa h).2, ha_not⟩
        exact hsub (show Quotient.mk s x ∈ F from (Quotient.sound hxa).symm ▸ haF))
      (Set.subset_preimage_image _ _)
  have hU₁ : IsOpen (Quotient.mk s '' O₁) := by
    rw [isOpen_coinduced]; change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' O₁))
    rw [hsat hAO₁]
    exact hO₁'.sdiff (isClosed_of_subset_closed_discrete hV_closed hV_disc Set.sdiff_subset)
  have hU₂ : IsOpen (Quotient.mk s '' O₂) := by
    rw [isOpen_coinduced]; change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' O₂))
    rw [hsat hBO₂]
    exact hO₂'.sdiff (isClosed_of_subset_closed_discrete hV_closed hV_disc Set.sdiff_subset)
  refine ⟨Quotient.mk s '' O₁, Quotient.mk s '' O₂, hU₁, hU₂,
    fun y hy ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep y; exact ⟨x, hAO₁ hy, rfl⟩,
    fun y hy ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep y; exact ⟨x, hBO₂ hy, rfl⟩,
    Set.disjoint_iff.mpr fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  have hx₁ : x ∈ O₁ := by
    have hx : x ∈ Quotient.mk s ⁻¹' (Quotient.mk s '' O₁) := hy₁; rwa [hsat hAO₁] at hx
  have hx₂ : x ∈ O₂ := by
    have hx : x ∈ Quotient.mk s ⁻¹' (Quotient.mk s '' O₂) := hy₂; rwa [hsat hBO₂] at hx
  exact Set.disjoint_left.mp hO'_disj hx₁.1 hx₂.1⟩

/-- If `X` is $T_4$, `V ⊆ X` is closed and discrete, and `s` is supported on `V`, then `Quotient s`
is $T_4$. -/
theorem t4Space_quotient_of_isSupportedOn [T4Space X]
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V) :
    T4Space (Quotient s) := by
  have := t1Space_quotient_of_isSupportedOn hV_closed hV_disc hs
  have := normalSpace_quotient_of_isSupportedOn hV_closed hV_disc hs
  exact ⟨⟩

end ClosedDiscreteQuotient

/-! ### 3. Induced Stone--Čech equivalence relation and quotient homeomorphism -/

section QuotientClassSet
variable {X : Type u}

/-- The subset $V_i \subseteq X$ corresponding to an equivalence class $i \in V / {\sim}$ of a
setoid `s` restricted to `V : Set X`. -/
def quotientClassSet (s : Setoid X) (V : Set X)
    (i : Quotient (s.comap (Subtype.val : V → X))) : Set X :=
  {x | ∃ hv : x ∈ V, Quotient.mk (s.comap (Subtype.val : V → X)) ⟨x, hv⟩ = i}

/-- Definitional unfolding of `TopologicalSpace.quotientClassSet`. -/
theorem quotientClassSet_def (s : Setoid X) (V : Set X)
    (i : Quotient (s.comap (Subtype.val : V → X))) :
    quotientClassSet s V i =
      {x | ∃ hv : x ∈ V, Quotient.mk (s.comap (Subtype.val : V → X)) ⟨x, hv⟩ = i} := rfl

@[simp, grind =]
theorem mem_quotientClassSet_iff {s : Setoid X} {V : Set X}
    {i : Quotient (s.comap (Subtype.val : V → X))} {x : X} :
    x ∈ quotientClassSet s V i ↔
      ∃ hv : x ∈ V, Quotient.mk (s.comap (Subtype.val : V → X)) ⟨x, hv⟩ = i := Iff.rfl

/-- Each equivalence-class set `quotientClassSet s V i` is contained in `V`. -/
theorem quotientClassSet_subset (s : Setoid X) (V : Set X)
    (i : Quotient (s.comap (Subtype.val : V → X))) :
    quotientClassSet s V i ⊆ V := fun _ ⟨hv, _⟩ ↦ hv

/-- Distinct equivalence-class sets `quotientClassSet s V i` are pairwise disjoint. -/
theorem pairwise_disjoint_quotientClassSet (s : Setoid X) (V : Set X) :
    Pairwise (Disjoint on quotientClassSet s V) := fun _ _ hij ↦
  Set.disjoint_iff.mpr fun _ ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ hij (h₁.symm.trans h₂)

/-- The union of all `quotientClassSet s V i` recovers `V`. -/
theorem iUnion_quotientClassSet (s : Setoid X) (V : Set X) :
    ⋃ i, quotientClassSet s V i = V := by
  ext x; simp only [Set.mem_iUnion, mem_quotientClassSet_iff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨Quotient.mk _ ⟨x, hv⟩, hv, rfl⟩⟩

end QuotientClassSet

section StoneCechQuotient
variable {X : Type u} [TopologicalSpace X]

/-- The ultrafilter set limit
$V_U = \bigcap_{J \in U} \overline{\bigcup_{i \in J} \eta_X(V_i)} \subseteq \beta X$ associated to
an ultrafilter $U$ on $V / {\sim}$. -/
def stoneCechQuotientClass (s : Setoid X) (V : Set X)
    (U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X)))) : Set (StoneCech X) :=
  ultrafilterSetLim (fun i ↦ stoneCechUnit '' quotientClassSet s V i) U

/-- Definitional unfolding of `TopologicalSpace.stoneCechQuotientClass`. -/
theorem stoneCechQuotientClass_def (s : Setoid X) (V : Set X)
    (U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X)))) :
    stoneCechQuotientClass s V U =
      ultrafilterSetLim (fun i ↦ stoneCechUnit '' quotientClassSet s V i) U := rfl

@[simp, grind =]
theorem mem_stoneCechQuotientClass_iff {s : Setoid X} {V : Set X}
    {U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X)))} {z : StoneCech X} :
    z ∈ stoneCechQuotientClass s V U ↔
      ∀ J ∈ U, z ∈ closure (⋃ i ∈ J, stoneCechUnit '' quotientClassSet s V i) :=
  mem_ultrafilterSetLim_iff

/-- Every Stone--Čech quotient class `stoneCechQuotientClass s V U` is closed in `StoneCech X`. -/
theorem isClosed_stoneCechQuotientClass (s : Setoid X) (V : Set X)
    (U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X)))) :
    IsClosed (stoneCechQuotientClass s V U) := isClosed_ultrafilterSetLim _ U

/-- Every Stone--Čech quotient class `stoneCechQuotientClass s V U` lies in
`closure (stoneCechUnit '' V)`. -/
theorem stoneCechQuotientClass_subset_closure (s : Setoid X) (V : Set X)
    (U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X)))) :
    stoneCechQuotientClass s V U ⊆ closure (stoneCechUnit '' V) := fun _ hz ↦ by
  have huniv := mem_stoneCechQuotientClass_iff.mp hz Set.univ U.univ_mem
  have himg : (⋃ i ∈ (Set.univ : Set (Quotient (s.comap (Subtype.val : V → X)))),
      stoneCechUnit '' quotientClassSet s V i) = stoneCechUnit '' V := by
    rw [Set.biUnion_univ, ← Set.image_iUnion, iUnion_quotientClassSet]
  rwa [himg] at huniv

/-- In a normal space with closed discrete `V`, the Stone--Čech quotient classes
`stoneCechQuotientClass s V U` are pairwise disjoint for distinct ultrafilters `U`. -/
theorem pairwise_disjoint_stoneCechQuotientClass [NormalSpace X] (s : Setoid X) {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) :
    Pairwise (Disjoint on stoneCechQuotientClass s V) := by
  intro U₁ U₂ hne
  obtain ⟨J, hJ₁, hJ₂⟩ := exists_mem_compl_mem_of_ne hne
  let Z₁ : Set X := ⋃ i ∈ J, quotientClassSet s V i
  let Z₂ : Set X := ⋃ i ∈ Jᶜ, quotientClassSet s V i
  have hZ₁ : IsClosed Z₁ := isClosed_of_subset_closed_discrete hV_closed hV_disc
    (Set.iUnion₂_subset fun i _ ↦ quotientClassSet_subset s V i)
  have hZ₂ : IsClosed Z₂ := isClosed_of_subset_closed_discrete hV_closed hV_disc
    (Set.iUnion₂_subset fun i _ ↦ quotientClassSet_subset s V i)
  have hZdisj : Disjoint Z₁ Z₂ := Set.disjoint_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ by
    simp only [Z₁, Z₂, Set.mem_iUnion, mem_quotientClassSet_iff] at hx₁ hx₂
    obtain ⟨i₁, hi₁, _, h₁⟩ := hx₁; obtain ⟨i₂, hi₂, _, h₂⟩ := hx₂
    exact hi₂ (h₂ ▸ h₁ ▸ hi₁)
  have hdisjβ := disjoint_closure_stoneCechUnit_image_of_disjoint hZ₁ hZ₂ hZdisj
  have himg₁ : (⋃ i ∈ J, stoneCechUnit '' quotientClassSet s V i) = stoneCechUnit '' Z₁ := by
    simp only [Z₁, Set.image_iUnion]
  have himg₂ : (⋃ i ∈ Jᶜ, stoneCechUnit '' quotientClassSet s V i) = stoneCechUnit '' Z₂ := by
    simp only [Z₂, Set.image_iUnion]
  exact Set.disjoint_iff.mpr fun _ ⟨hz₁, hz₂⟩ ↦ Set.disjoint_left.mp hdisjβ
    (himg₁ ▸ mem_stoneCechQuotientClass_iff.mp hz₁ J hJ₁)
    (himg₂ ▸ mem_stoneCechQuotientClass_iff.mp hz₂ Jᶜ hJ₂)

/-- The induced relation ${\sim_\beta}$ on `StoneCech X` identifying pairs lying in a common
ultrafilter set limit `stoneCechQuotientClass s V U` while keeping all other points in singleton
classes. -/
def stoneCechQuotientRel (s : Setoid X) (V : Set X) (z₁ z₂ : StoneCech X) : Prop :=
  z₁ = z₂ ∨ ∃ U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X))),
    z₁ ∈ stoneCechQuotientClass s V U ∧ z₂ ∈ stoneCechQuotientClass s V U

/-- Definitional unfolding of `TopologicalSpace.stoneCechQuotientRel`. -/
theorem stoneCechQuotientRel_def (s : Setoid X) (V : Set X) (z₁ z₂ : StoneCech X) :
    stoneCechQuotientRel s V z₁ z₂ =
      (z₁ = z₂ ∨ ∃ U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X))),
        z₁ ∈ stoneCechQuotientClass s V U ∧ z₂ ∈ stoneCechQuotientClass s V U) := rfl

@[simp, grind =]
theorem stoneCechQuotientRel_iff {s : Setoid X} {V : Set X} {z₁ z₂ : StoneCech X} :
    stoneCechQuotientRel s V z₁ z₂ ↔
      z₁ = z₂ ∨ ∃ U : Ultrafilter (Quotient (s.comap (Subtype.val : V → X))),
        z₁ ∈ stoneCechQuotientClass s V U ∧ z₂ ∈ stoneCechQuotientClass s V U := Iff.rfl

/-- In a normal space with closed discrete `V`, `stoneCechQuotientRel s V` is an equivalence
relation on `StoneCech X`. -/
theorem equivalence_stoneCechQuotientRel [NormalSpace X] (s : Setoid X) {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) :
    Equivalence (stoneCechQuotientRel s V) where
  refl _ := Or.inl rfl
  symm
  | Or.inl h => Or.inl h.symm
  | Or.inr ⟨U, h₁, h₂⟩ => Or.inr ⟨U, h₂, h₁⟩
  trans
  | Or.inl h₁, h₂ => h₁ ▸ h₂
  | h₁, Or.inl h₂ => h₂ ▸ h₁
  | Or.inr ⟨U₁, hz₁, hz₂⟩, Or.inr ⟨U₂, hz₂', hz₃⟩ => by
    have hU : U₁ = U₂ := by_contra fun hne ↦ Set.disjoint_left.mp
      (pairwise_disjoint_stoneCechQuotientClass s hV_closed hV_disc hne) hz₂ hz₂'
    exact Or.inr ⟨U₁, hz₁, hU ▸ hz₃⟩

/-- The induced equivalence relation ${\sim_\beta}$ bundled as a `Setoid (StoneCech X)` for any
normal space `X`, setoid `s`, and closed discrete subset `V ⊆ X`. -/
def stoneCechQuotientSetoid [NormalSpace X] (s : Setoid X) {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) : Setoid (StoneCech X) where
  r := stoneCechQuotientRel s V
  iseqv := equivalence_stoneCechQuotientRel s hV_closed hV_disc

@[simp]
theorem stoneCechQuotientSetoid_iff [NormalSpace X] {s : Setoid X} {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) {z₁ z₂ : StoneCech X} :
    stoneCechQuotientSetoid s hV_closed hV_disc z₁ z₂ ↔ stoneCechQuotientRel s V z₁ z₂ := Iff.rfl

/-- The canonical continuous extension $\beta q : \beta X \to \beta (X / {\sim})$ of the quotient
map `Quotient.mk s`. -/
noncomputable def stoneCechQuotientMap (s : Setoid X) : StoneCech X → StoneCech (Quotient s) :=
  stoneCechExtend (continuous_stoneCechUnit.comp continuous_quotient_mk')

/-- Definitional unfolding of `TopologicalSpace.stoneCechQuotientMap`. -/
theorem stoneCechQuotientMap_def (s : Setoid X) :
    stoneCechQuotientMap s =
      stoneCechExtend (continuous_stoneCechUnit.comp continuous_quotient_mk') := rfl

@[continuity, fun_prop]
theorem continuous_stoneCechQuotientMap (s : Setoid X) : Continuous (stoneCechQuotientMap s) :=
  continuous_stoneCechExtend _

@[simp, grind =]
theorem stoneCechQuotientMap_stoneCechUnit (s : Setoid X) (x : X) :
    stoneCechQuotientMap s (stoneCechUnit x) = stoneCechUnit (Quotient.mk s x) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp continuous_quotient_mk') x

/-- The Stone--Čech extension `stoneCechQuotientMap s` is surjective for any setoid `s`. -/
theorem surjective_stoneCechQuotientMap (s : Setoid X) :
    Function.Surjective (stoneCechQuotientMap s) := by
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range (stoneCechQuotientMap s)) :=
    (isCompact_range (continuous_stoneCechQuotientMap s)).isClosed
  have hsub : Set.range (stoneCechUnit : Quotient s → StoneCech (Quotient s)) ⊆
      Set.range (stoneCechQuotientMap s) := by
    rintro _ ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨stoneCechUnit x, stoneCechQuotientMap_stoneCechUnit s x⟩
  exact Set.univ_subset_iff.mp
    ((denseRange_stoneCechUnit (α := Quotient s)).closure_range ▸ hcl.closure_subset_iff.mpr hsub)

/-- Any point `z₁ ∉ closure (stoneCechUnit '' V)` is separated from every `z₂ ≠ z₁` by
`stoneCechQuotientMap s`. -/
private lemma stoneCechQuotientMap_ne_of_notMem_closure {s : Setoid X} {V : Set X}
    (hs : s.IsSupportedOn V) {z₁ z₂ : StoneCech X}
    (hz₁ : z₁ ∉ closure (stoneCechUnit '' V)) (hne : z₁ ≠ z₂) :
    stoneCechQuotientMap s z₁ ≠ stoneCechQuotientMap s z₂ := by
  intro hEq
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨φ, hφ_cont, hφz₁, hφK⟩ := CompletelyRegularSpace.completely_regular z₁
    (closure (stoneCechUnit '' V) ∪ {z₂}) (isClosed_closure.union isClosed_singleton)
    (fun h ↦ h.elim hz₁ fun h' ↦ hne (Set.mem_singleton_iff.mp h'))
  have hφ_resp : ∀ x y : X, s x y → φ (stoneCechUnit x) = φ (stoneCechUnit y) := fun x y hxy ↦ by
    by_cases h : x = y
    · exact h ▸ rfl
    · obtain ⟨hxV, hyV⟩ := hs hxy h
      exact (hφK (Or.inl (subset_closure ⟨x, hxV, rfl⟩))).trans
        (hφK (Or.inl (subset_closure ⟨y, hyV, rfl⟩))).symm
  have hψ_cont : Continuous (Quotient.lift (φ ∘ stoneCechUnit) hφ_resp) :=
    (hφ_cont.comp continuous_stoneCechUnit).quotient_lift hφ_resp
  have hcomp : stoneCechExtend hψ_cont ∘ stoneCechQuotientMap s = φ :=
    stoneCech_hom_ext
      ((continuous_stoneCechExtend hψ_cont).comp (continuous_stoneCechQuotientMap s))
      hφ_cont <| funext fun x ↦ by
        change stoneCechExtend hψ_cont (stoneCechQuotientMap s (stoneCechUnit x)) = _
        rw [stoneCechQuotientMap_stoneCechUnit]
        exact stoneCechExtend_stoneCechUnit hψ_cont (Quotient.mk s x)
  exact zero_ne_one <| calc
    (0 : unitInterval) = φ z₁ := hφz₁.symm
    _ = stoneCechExtend hψ_cont (stoneCechQuotientMap s z₁) := (congrFun hcomp z₁).symm
    _ = stoneCechExtend hψ_cont (stoneCechQuotientMap s z₂) := congrArg _ hEq
    _ = φ z₂ := congrFun hcomp z₂
    _ = 1 := hφK (Or.inr (Set.mem_singleton z₂))

/-- **Fibre characterization of $\beta q$**: for a $T_4$ space `X`, a closed discrete subset
`V ⊆ X`, and an equivalence relation `s` supported on `V`, two points `z₁, z₂ : StoneCech X` have
the same image under `stoneCechQuotientMap s` if and only if `stoneCechQuotientRel s V z₁ z₂`. -/
theorem stoneCechQuotientMap_eq_iff [T4Space X] {s : Setoid X} {V : Set X}
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V)
    {z₁ z₂ : StoneCech X} :
    stoneCechQuotientMap s z₁ = stoneCechQuotientMap s z₂ ↔ stoneCechQuotientRel s V z₁ z₂ := by
  let I := Quotient (s.comap (Subtype.val : V → X))
  let qV : V → I := Quotient.mk (s.comap (Subtype.val : V → X))
  let W : Set (Quotient s) := Quotient.mk s '' V
  have hT4Q : T4Space (Quotient s) := t4Space_quotient_of_isSupportedOn hV_closed hV_disc hs
  have hW_closed : IsClosed W := isClosed_quotientImage_of_isSupportedOn hV_closed hV_disc hs
  have hW_disc : DiscreteTopology W :=
    discreteTopology_quotientImage_of_isSupportedOn hV_closed hV_disc hs
  have hI_disc : DiscreteTopology I :=
    discreteTopology_iff_forall_isOpen.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)
  let eIFun : I → W := Quotient.lift (fun v : V ↦ ⟨Quotient.mk s v.1, ⟨v.1, v.2, rfl⟩⟩)
    fun _ _ h ↦ Subtype.ext (Quotient.sound h)
  have heI_bij : Function.Bijective eIFun :=
    ⟨fun i₁ i₂ h ↦ by
      obtain ⟨v₁, rfl⟩ := Quotient.exists_rep i₁; obtain ⟨v₂, rfl⟩ := Quotient.exists_rep i₂
      exact Quotient.sound (Quotient.exact (s := s) (congrArg Subtype.val h :
        Quotient.mk s v₁.1 = Quotient.mk s v₂.1)),
     fun ⟨_, ⟨x, hxV, rfl⟩⟩ ↦ ⟨qV ⟨x, hxV⟩, rfl⟩⟩
  let eI : I ≃ₜ W :=
    { toEquiv := Equiv.ofBijective eIFun heI_bij
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let eV := stoneCechClosedSubspaceHomeomorph hV_closed
  let eW := stoneCechClosedSubspaceHomeomorph hW_closed
  let eU := (compactificationEquivStoneCechOfDiscrete (I := I)).toHomeomorph
  let Φ : Ultrafilter I ≃ₜ closure (stoneCechUnit '' W) := (eU.trans (stoneCechCongr eI)).trans eW
  let g : StoneCech V → Ultrafilter I :=
    stoneCechExtend ((continuous_of_discreteTopology (f := (pure : I → Ultrafilter I))).comp
      (continuous_of_discreteTopology (f := qV)))
  let ιV : StoneCech V → StoneCech X := Subtype.val ∘ eV
  have hιV_emb : IsClosedEmbedding ιV :=
    isClosed_closure.isClosedEmbedding_subtypeVal.comp eV.isClosedEmbedding
  have hsq : ∀ w : StoneCech V,
      stoneCechQuotientMap s (ιV w) = (Φ (g w) : StoneCech (Quotient s)) :=
    congrFun <| stoneCech_hom_ext ((continuous_stoneCechQuotientMap s).comp hιV_emb.continuous)
      (continuous_subtype_val.comp (Φ.continuous.comp (continuous_stoneCechExtend _))) <|
      funext fun v ↦ by
        change stoneCechQuotientMap s (eV (stoneCechUnit v) : StoneCech X) =
          (eW (stoneCechCongr eI (eU (g (stoneCechUnit v)))) : StoneCech (Quotient s))
        have hg : g (stoneCechUnit v) = pure (qV v) := stoneCechExtend_stoneCechUnit _ v
        have heU : eU (pure (qV v)) = stoneCechUnit (qV v) :=
          (compactificationEquivStoneCechOfDiscrete (I := I)).apply_iota (qV v)
        rw [stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe hV_closed v,
          stoneCechQuotientMap_stoneCechUnit, hg, heU, stoneCechCongr_stoneCechUnit,
          stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe hW_closed (eI (qV v))]
        rfl
  have hfibre : ∀ U : Ultrafilter I, ιV '' (g ⁻¹' {U}) = stoneCechQuotientClass s V U := fun U ↦ by
    rw [stoneCechExtend_pure_preimage_singleton_eq_ultrafilterSetLim
      (continuous_of_discreteTopology (f := qV)) U, ultrafilterSetLim_def,
      stoneCechQuotientClass_def, ultrafilterSetLim_def]
    have himg_inter : ∀ A : Set I → Set (StoneCech V),
        ιV '' (⋂ J ∈ U, A J) = ⋂ J ∈ U, ιV '' A J := fun A ↦ by
      ext z; simp only [Set.mem_image, Set.mem_iInter]
      refine ⟨fun ⟨w, hw, hwz⟩ J hJ ↦ ⟨w, hw J hJ, hwz⟩, fun hz ↦ ?_⟩
      obtain ⟨w, _, rfl⟩ := hz Set.univ U.univ_mem
      exact ⟨w, fun J hJ ↦ by obtain ⟨_, hw', hEq⟩ := hz J hJ; exact hιV_emb.injective hEq ▸ hw',
        rfl⟩
    rw [himg_inter]
    refine Set.iInter₂_congr fun J _ ↦ ?_
    rw [← hιV_emb.closure_image_eq, Set.image_iUnion₂]
    refine congrArg closure (Set.iUnion₂_congr fun i _ ↦ ?_)
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v.1, ⟨v.2, hv⟩, (stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe hV_closed v).symm⟩
    · rintro ⟨x, ⟨hxV, hq⟩, rfl⟩
      exact ⟨stoneCechUnit ⟨x, hxV⟩, ⟨⟨x, hxV⟩, hq, rfl⟩,
        stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe hV_closed ⟨x, hxV⟩⟩
  refine ⟨fun hEq ↦ ?_, fun h ↦ ?_⟩
  · by_cases h : z₁ = z₂
    · exact Or.inl h
    · have hz₁ : z₁ ∈ closure (stoneCechUnit '' V) :=
        by_contra fun hnot ↦ stoneCechQuotientMap_ne_of_notMem_closure hs hnot h hEq
      have hz₂ : z₂ ∈ closure (stoneCechUnit '' V) :=
        by_contra fun hnot ↦ stoneCechQuotientMap_ne_of_notMem_closure hs hnot (Ne.symm h) hEq.symm
      let w₁ := eV.symm ⟨z₁, hz₁⟩; let w₂ := eV.symm ⟨z₂, hz₂⟩
      have hw₁ : ιV w₁ = z₁ := congrArg Subtype.val (eV.apply_symm_apply ⟨z₁, hz₁⟩)
      have hw₂ : ιV w₂ = z₂ := congrArg Subtype.val (eV.apply_symm_apply ⟨z₂, hz₂⟩)
      have hg_eq : g w₁ = g w₂ := Φ.injective <| Subtype.ext <| calc
        (Φ (g w₁) : StoneCech (Quotient s)) = stoneCechQuotientMap s (ιV w₁) := (hsq w₁).symm
        _ = stoneCechQuotientMap s (ιV w₂) := by rw [hw₁, hw₂, hEq]
        _ = (Φ (g w₂) : StoneCech (Quotient s)) := hsq w₂
      exact Or.inr ⟨g w₁, (hfibre (g w₁)).symm ▸ ⟨w₁, rfl, hw₁⟩,
        (hfibre (g w₁)).symm ▸ ⟨w₂, hg_eq.symm, hw₂⟩⟩
  · rcases h with rfl | ⟨U, hz₁, hz₂⟩
    · rfl
    · rw [← hfibre U] at hz₁ hz₂
      obtain ⟨w₁, hw₁U, rfl⟩ := hz₁; obtain ⟨w₂, hw₂U, rfl⟩ := hz₂
      rw [hsq w₁, hsq w₂, (hw₁U : g w₁ = U), (hw₂U : g w₂ = U)]

section QuotientHomeo
variable [T4Space X] {s : Setoid X} {V : Set X}
  (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) (hs : s.IsSupportedOn V)

/-- **Stone--Čech quotient homeomorphism**: for a $T_4$ space `X`, a closed discrete subset
`V ⊆ X`, and an equivalence relation `s` supported on `V`, the quotient of `StoneCech X` by
`stoneCechQuotientSetoid s hV_closed hV_disc` is canonically homeomorphic to
`StoneCech (Quotient s)`. -/
noncomputable def stoneCechQuotientHomeomorph :
    Quotient (stoneCechQuotientSetoid s hV_closed hV_disc) ≃ₜ StoneCech (Quotient s) :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦
    (stoneCechQuotientMap_eq_iff hV_closed hV_disc hs).symm).trans
    (Topology.quotientKerHomeomorphOfSurjective (continuous_stoneCechQuotientMap s)
      (surjective_stoneCechQuotientMap s))

/-- Evaluation of `stoneCechQuotientHomeomorph` on `Quotient.mk _ z` equals
`stoneCechQuotientMap s z`. -/
theorem stoneCechQuotientHomeomorph_mk (z : StoneCech X) :
    stoneCechQuotientHomeomorph hV_closed hV_disc hs
        (Quotient.mk (stoneCechQuotientSetoid s hV_closed hV_disc) z) =
      stoneCechQuotientMap s z := rfl

@[simp, grind =]
theorem stoneCechQuotientHomeomorph_mk_stoneCechUnit (x : X) :
    stoneCechQuotientHomeomorph hV_closed hV_disc hs
        (Quotient.mk (stoneCechQuotientSetoid s hV_closed hV_disc) (stoneCechUnit x)) =
      stoneCechUnit (Quotient.mk s x) :=
  stoneCechQuotientMap_stoneCechUnit s x

@[simp]
theorem stoneCechQuotientHomeomorph_symm_stoneCechUnit_mk (x : X) :
    (stoneCechQuotientHomeomorph hV_closed hV_disc hs).symm (stoneCechUnit (Quotient.mk s x)) =
      Quotient.mk (stoneCechQuotientSetoid s hV_closed hV_disc) (stoneCechUnit x) :=
  (stoneCechQuotientHomeomorph hV_closed hV_disc hs).symm_apply_eq.mpr
    (stoneCechQuotientHomeomorph_mk_stoneCechUnit hV_closed hV_disc hs x).symm

end QuotientHomeo
end StoneCechQuotient

/-! ### 4. Single-class collapse $\beta(X / V) \simeq_{\mathrm{t}} \beta X / \overline{V}$ -/

section Collapse

/-- The equivalence relation on `Y` collapsing all points of `A : Set Y` to a single equivalence
class while keeping all points outside `A` in singleton classes. -/
def collapseSetoid {Y : Type u} (A : Set Y) : Setoid Y where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩,
     fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _⟩ ↦
       h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz⟩ ↦ Or.inr ⟨hx, hz⟩⟩

@[simp]
theorem collapseSetoid_iff {Y : Type u} {A : Set Y} {x y : Y} :
    collapseSetoid A x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) := Iff.rfl

/-- `collapseSetoid A` is supported on `A`. -/
theorem isSupportedOn_collapseSetoid {Y : Type u} (A : Set Y) :
    (collapseSetoid A).IsSupportedOn A := fun _ _ hxy hne ↦ hxy.resolve_left hne

@[simp] theorem collapseSetoid_empty {Y : Type u} : collapseSetoid (∅ : Set Y) = ⊥ :=
  Setoid.ext fun _ _ ↦ by simp

@[simp] theorem collapseSetoid_univ {Y : Type u} : collapseSetoid (Set.univ : Set Y) = ⊤ :=
  Setoid.ext fun _ _ ↦ by simp

variable {X : Type u} [TopologicalSpace X] {V : Set X}

/-- Collapsing a closed discrete subset `V ⊆ X` of a $T_4$ space yields a $T_4$ quotient space. -/
theorem t4Space_collapse_of_isClosed_discrete [T4Space X]
    (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V) :
    T4Space (Quotient (collapseSetoid V)) :=
  t4Space_quotient_of_isSupportedOn hV_closed hV_disc (isSupportedOn_collapseSetoid V)

/-- For any subset `V : Set X`, the Stone--Čech quotient relation induced by `collapseSetoid V`
coincides with `collapseSetoid (closure (stoneCechUnit '' V))` (for both empty and nonempty `V`). -/
theorem stoneCechQuotientRel_collapseSetoid_iff {z₁ z₂ : StoneCech X} :
    stoneCechQuotientRel (collapseSetoid V) V z₁ z₂ ↔
      collapseSetoid (closure (stoneCechUnit '' V)) z₁ z₂ := by
  by_cases hV : V.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hV
    let i₀ : Quotient ((collapseSetoid V).comap (Subtype.val : V → X)) := Quotient.mk _ ⟨v₀, hv₀⟩
    have hi_eq : ∀ i : Quotient ((collapseSetoid V).comap (Subtype.val : V → X)), i = i₀ := by
      intro i; obtain ⟨v, rfl⟩ := Quotient.exists_rep i; exact Quotient.sound (Or.inr ⟨v.2, hv₀⟩)
    have hclass : stoneCechQuotientClass (collapseSetoid V) V (pure i₀) =
        closure (stoneCechUnit '' V) :=
      Subset.antisymm (stoneCechQuotientClass_subset_closure _ _ _) fun _ hz ↦
        mem_stoneCechQuotientClass_iff.mpr fun J hJ ↦ by
          have hsub : stoneCechUnit '' V ⊆
              ⋃ i ∈ J, stoneCechUnit '' quotientClassSet (collapseSetoid V) V i :=
            fun _ ⟨x, hxV, hx⟩ ↦
              Set.mem_iUnion₂.mpr ⟨i₀, Ultrafilter.mem_pure.mp hJ, x, ⟨hxV, hi_eq _⟩, hx⟩
          exact closure_mono hsub hz
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨U, hz₁, hz₂⟩ ↦
        Or.inr ⟨stoneCechQuotientClass_subset_closure _ _ U hz₁,
          stoneCechQuotientClass_subset_closure _ _ U hz₂⟩,
      fun h ↦ h.elim Or.inl fun ⟨hz₁, hz₂⟩ ↦ Or.inr ⟨pure i₀, hclass.symm ▸ hz₁, hclass.symm ▸ hz₂⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hV; subst hV
    simp only [Set.image_empty, closure_empty, collapseSetoid_iff, Set.mem_empty_iff_false,
      and_self, or_false, stoneCechQuotientRel_iff, or_iff_left_iff_imp]
    rintro ⟨U, _, _⟩
    obtain ⟨i, _⟩ := U.nonempty_of_mem U.univ_mem
    obtain ⟨⟨_, hfalse⟩, _⟩ := Quotient.exists_rep i
    exact hfalse.elim

section CollapseHomeo
variable [T4Space X] (hV_closed : IsClosed V) (hV_disc : DiscreteTopology V)

/-- **Stone--Čech collapse homeomorphism**: for a $T_4$ space `X` and a closed discrete subset
`V ⊆ X`, collapsing $\overline{\eta_X(V)}$ in `StoneCech X` yields a space canonically homeomorphic
to `StoneCech (Quotient (collapseSetoid V))`. -/
noncomputable def stoneCechCollapseHomeomorph :
    Quotient (collapseSetoid (closure (stoneCechUnit '' V))) ≃ₜ
      StoneCech (Quotient (collapseSetoid V)) :=
  (Homeomorph.Quotient.congrRight fun _ _ ↦ stoneCechQuotientRel_collapseSetoid_iff.symm).trans
    (stoneCechQuotientHomeomorph hV_closed hV_disc (isSupportedOn_collapseSetoid V))

@[simp, grind =]
theorem stoneCechCollapseHomeomorph_mk_stoneCechUnit (x : X) :
    stoneCechCollapseHomeomorph hV_closed hV_disc
        (Quotient.mk (collapseSetoid (closure (stoneCechUnit '' V))) (stoneCechUnit x)) =
      stoneCechUnit (Quotient.mk (collapseSetoid V) x) :=
  stoneCechQuotientHomeomorph_mk_stoneCechUnit hV_closed hV_disc (isSupportedOn_collapseSetoid V) x

@[simp]
theorem stoneCechCollapseHomeomorph_symm_stoneCechUnit_mk (x : X) :
    (stoneCechCollapseHomeomorph hV_closed hV_disc).symm
        (stoneCechUnit (Quotient.mk (collapseSetoid V) x)) =
      Quotient.mk (collapseSetoid (closure (stoneCechUnit '' V))) (stoneCechUnit x) :=
  (stoneCechCollapseHomeomorph hV_closed hV_disc).symm_apply_eq.mpr
    (stoneCechCollapseHomeomorph_mk_stoneCechUnit hV_closed hV_disc x).symm

end CollapseHomeo
end Collapse

/-! ### 5. Binary sums and gluing two normal spaces along closed discrete families -/

section SumGlue

section StoneCechSum
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Functorial homeomorphism `StoneCech (X ⊕ Y) ≃ₜ StoneCech X ⊕ StoneCech Y` commuting with the
canonical Stone--Čech embeddings of both summands. -/
noncomputable def stoneCechSumHomeomorph : StoneCech (X ⊕ Y) ≃ₜ StoneCech X ⊕ StoneCech Y where
  toFun := stoneCechExtend (Continuous.sumMap continuous_stoneCechUnit continuous_stoneCechUnit)
  invFun := Sum.elim
    (stoneCechExtend (continuous_stoneCechUnit.comp continuous_inl))
    (stoneCechExtend (continuous_stoneCechUnit.comp continuous_inr))
  left_inv := congrFun <| stoneCech_hom_ext
    ((Continuous.sumElim (continuous_stoneCechExtend _) (continuous_stoneCechExtend _)).comp
      (continuous_stoneCechExtend _)) continuous_id <| funext fun p ↦ by
        cases p with
        | inl x =>
          change Sum.elim _ _ (stoneCechExtend _ (stoneCechUnit (Sum.inl x))) = _
          rw [stoneCechExtend_stoneCechUnit]; exact stoneCechExtend_stoneCechUnit _ x
        | inr y =>
          change Sum.elim _ _ (stoneCechExtend _ (stoneCechUnit (Sum.inr y))) = _
          rw [stoneCechExtend_stoneCechUnit]; exact stoneCechExtend_stoneCechUnit _ y
  right_inv := by
    rintro (z | z)
    · revert z; refine congrFun <| stoneCech_hom_ext
        ((continuous_stoneCechExtend _).comp (continuous_stoneCechExtend _)) continuous_inl <|
        funext fun x ↦ by
          change stoneCechExtend _ (stoneCechExtend _ (stoneCechUnit x)) = _
          simp only [stoneCechExtend_stoneCechUnit, Function.comp_apply, Sum.map_inl]
    · revert z; refine congrFun <| stoneCech_hom_ext
        ((continuous_stoneCechExtend _).comp (continuous_stoneCechExtend _)) continuous_inr <|
        funext fun y ↦ by
          change stoneCechExtend _ (stoneCechExtend _ (stoneCechUnit y)) = _
          simp only [stoneCechExtend_stoneCechUnit, Function.comp_apply, Sum.map_inr]
  continuous_toFun := continuous_stoneCechExtend _
  continuous_invFun := Continuous.sumElim
    (continuous_stoneCechExtend _) (continuous_stoneCechExtend _)

@[simp, grind =]
theorem stoneCechSumHomeomorph_stoneCechUnit_inl (x : X) :
    stoneCechSumHomeomorph (Y := Y) (stoneCechUnit (Sum.inl x)) = Sum.inl (stoneCechUnit x) :=
  stoneCechExtend_stoneCechUnit
    (Continuous.sumMap continuous_stoneCechUnit continuous_stoneCechUnit) (Sum.inl x)

@[simp, grind =]
theorem stoneCechSumHomeomorph_stoneCechUnit_inr (y : Y) :
    stoneCechSumHomeomorph (X := X) (stoneCechUnit (Sum.inr y)) = Sum.inr (stoneCechUnit y) :=
  stoneCechExtend_stoneCechUnit
    (Continuous.sumMap continuous_stoneCechUnit continuous_stoneCechUnit) (Sum.inr y)

@[simp, grind =]
theorem stoneCechSumHomeomorph_symm_inl_stoneCechUnit (x : X) :
    (stoneCechSumHomeomorph (X := X) (Y := Y)).symm (Sum.inl (stoneCechUnit x)) =
      stoneCechUnit (Sum.inl x) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp continuous_inl) x

@[simp, grind =]
theorem stoneCechSumHomeomorph_symm_inr_stoneCechUnit (y : Y) :
    (stoneCechSumHomeomorph (X := X) (Y := Y)).symm (Sum.inr (stoneCechUnit y)) =
      stoneCechUnit (Sum.inr y) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp continuous_inr) y

end StoneCechSum

/-- For an injective family `a : I → X` with closed discrete range in a normal space `X`, the
ultrafilter point-limit map `U ↦ ultrafilterPointLim (stoneCechUnit ∘ a) U` is injective. -/
theorem injective_ultrafilterPointLim_stoneCechUnit_comp {X : Type u} {I : Type w}
    [TopologicalSpace X] [NormalSpace X] {a : I → X}
    (ha_inj : Function.Injective a) (ha_closed : IsClosed (Set.range a))
    (ha_disc : DiscreteTopology (Set.range a)) :
    Function.Injective (ultrafilterPointLim (stoneCechUnit ∘ a)) := by
  intro U₁ U₂ hEq
  by_contra hne
  obtain ⟨J, hJ₁, hJ₂⟩ := exists_mem_compl_mem_of_ne hne
  have hdisjβ := disjoint_closure_stoneCechUnit_image_of_disjoint
    (isClosed_of_subset_closed_discrete ha_closed ha_disc (Set.image_subset_range a J))
    (isClosed_of_subset_closed_discrete ha_closed ha_disc (Set.image_subset_range a Jᶜ))
    (Set.disjoint_image_of_injective ha_inj disjoint_compl_right)
  have hmem : ∀ (U : Ultrafilter I) (K : Set I), K ∈ U →
      ultrafilterPointLim (stoneCechUnit ∘ a) U ∈ closure (stoneCechUnit '' (a '' K)) :=
    fun U K hK ↦ by
      have h := Set.mem_iInter₂.mp
        (singleton_ultrafilterPointLim_eq_biInter_closure (stoneCechUnit ∘ a) U ▸
          Set.mem_singleton _) K hK
      rwa [Set.image_comp] at h
  exact Set.disjoint_left.mp hdisjβ (hmem U₁ J hJ₁) (hEq ▸ hmem U₂ Jᶜ hJ₂)

/-- Explicit description of the equivalence relation on `A ⊕ B` generated by identifying `inl (f i)`
with `inr (g i)` when `f` and `g` are both injective. -/
private lemma eqvGen_sumGlue_iff {A : Type u} {B : Type v} {I : Type w}
    {f : I → A} {g : I → B} (hf : Function.Injective f) (hg : Function.Injective g)
    {p₁ p₂ : A ⊕ B} :
    Relation.EqvGen (fun x y ↦ ∃ i : I, x = Sum.inl (f i) ∧ y = Sum.inr (g i)) p₁ p₂ ↔
      p₁ = p₂ ∨ ∃ i : I,
        (p₁ = Sum.inl (f i) ∧ p₂ = Sum.inr (g i)) ∨
        (p₁ = Sum.inr (g i) ∧ p₂ = Sum.inl (f i)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hfg => obtain ⟨i, rfl, rfl⟩ := hfg; exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨j, ⟨hfalse, _⟩ | ⟨hgj, rfl⟩⟩
        · exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · exact (Sum.inr_ne_inl hfalse).elim
        · exact Or.inl (hg (Sum.inr.inj hgj) ▸ rfl)
      · rcases ih₂ with rfl | ⟨j, ⟨hfj, rfl⟩ | ⟨hfalse, _⟩⟩
        · exact Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl (hf (Sum.inl.inj hfj) ▸ rfl)
        · exact (Sum.inl_ne_inr hfalse).elim
  · rcases h with rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩)

section GlueDefs
variable {X : Type u} {Y : Type v} {I : Type w}

/-- The equivalence relation on `X ⊕ Y` generated by gluing `Sum.inl (a i)` to `Sum.inr (b i)` for
all `i : I`. -/
def sumGlueSetoid (a : I → X) (b : I → Y) : Setoid (X ⊕ Y) :=
  ⟨Relation.EqvGen (fun p₁ p₂ ↦ ∃ i : I, p₁ = Sum.inl (a i) ∧ p₂ = Sum.inr (b i)),
    Relation.EqvGen.is_equivalence _⟩

/-- Every pair `(Sum.inl (a i), Sum.inr (b i))` is identified by `sumGlueSetoid a b`. -/
theorem sumGlueSetoid_inl_inr (a : I → X) (b : I → Y) (i : I) :
    sumGlueSetoid a b (Sum.inl (a i)) (Sum.inr (b i)) := Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩

@[simp]
theorem sumGlueSetoid_iff {a : I → X} {b : I → Y}
    (ha : Function.Injective a) (hb : Function.Injective b) {p₁ p₂ : X ⊕ Y} :
    sumGlueSetoid a b p₁ p₂ ↔
      p₁ = p₂ ∨ ∃ i : I,
        (p₁ = Sum.inl (a i) ∧ p₂ = Sum.inr (b i)) ∨
        (p₁ = Sum.inr (b i) ∧ p₂ = Sum.inl (a i)) :=
  eqvGen_sumGlue_iff ha hb

/-- `sumGlueSetoid a b` is supported on `(Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)`. -/
theorem isSupportedOn_sumGlueSetoid (a : I → X) (b : I → Y) :
    (sumGlueSetoid a b).IsSupportedOn ((Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)) := by
  intro p₁ p₂ h
  change Relation.EqvGen _ p₁ p₂ at h
  induction h with
  | rel _ _ hxy =>
    intro _; obtain ⟨i, rfl, rfl⟩ := hxy
    exact ⟨Or.inl ⟨a i, ⟨i, rfl⟩, rfl⟩, Or.inr ⟨b i, ⟨i, rfl⟩, rfl⟩⟩
  | refl _ => intro hne; exact (hne rfl).elim
  | symm _ _ _ ih => intro hne; exact (ih hne.symm).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro hne
    by_cases hxy : x = y
    · exact hxy ▸ ih₂ (hxy ▸ hne)
    · by_cases hyz : y = z
      · exact hyz ▸ ih₁ hxy
      · exact ⟨(ih₁ hxy).1, (ih₂ hyz).2⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The equivalence relation on `StoneCech X ⊕ StoneCech Y` generated by gluing the ultrafilter
limits `Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U)` and
`Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U)` for all `U : Ultrafilter I`. -/
def betaSumGlueSetoid (a : I → X) (b : I → Y) : Setoid (StoneCech X ⊕ StoneCech Y) :=
  ⟨Relation.EqvGen fun q₁ q₂ ↦ ∃ U : Ultrafilter I,
      q₁ = Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U) ∧
      q₂ = Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U),
    Relation.EqvGen.is_equivalence _⟩

/-- Every pair of ultrafilter limits `(Sum.inl a_U, Sum.inr b_U)` is identified by
`betaSumGlueSetoid a b`. -/
theorem betaSumGlueSetoid_inl_inr (a : I → X) (b : I → Y) (U : Ultrafilter I) :
    betaSumGlueSetoid a b
      (Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U))
      (Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U)) :=
  Relation.EqvGen.rel _ _ ⟨U, rfl, rfl⟩

@[simp]
theorem betaSumGlueSetoid_iff [NormalSpace X] [NormalSpace Y] {a : I → X} {b : I → Y}
    (ha_inj : Function.Injective a) (ha_closed : IsClosed (Set.range a))
    (ha_disc : DiscreteTopology (Set.range a))
    (hb_inj : Function.Injective b) (hb_closed : IsClosed (Set.range b))
    (hb_disc : DiscreteTopology (Set.range b)) {q₁ q₂ : StoneCech X ⊕ StoneCech Y} :
    betaSumGlueSetoid a b q₁ q₂ ↔
      q₁ = q₂ ∨ ∃ U : Ultrafilter I,
        (q₁ = Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U) ∧
          q₂ = Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U)) ∨
        (q₁ = Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U) ∧
          q₂ = Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U)) :=
  eqvGen_sumGlue_iff
    (injective_ultrafilterPointLim_stoneCechUnit_comp ha_inj ha_closed ha_disc)
    (injective_ultrafilterPointLim_stoneCechUnit_comp hb_inj hb_closed hb_disc)

end GlueDefs

section GlueMain
variable {X : Type u} {Y : Type v} {I : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The disjoint union of two normal spaces is normal. -/
private lemma normalSpace_sum [NormalSpace X] [NormalSpace Y] : NormalSpace (X ⊕ Y) :=
  ⟨fun S T hS hT hST ↦ by
    obtain ⟨U₁, U₂, hU₁, hU₂, hSU₁, hTU₂, hU⟩ := normal_separation
      (hS.preimage continuous_inl) (hT.preimage continuous_inl) (hST.preimage Sum.inl)
    obtain ⟨V₁, V₂, hV₁, hV₂, hSV₁, hTV₂, hV⟩ := normal_separation
      (hS.preimage continuous_inr) (hT.preimage continuous_inr) (hST.preimage Sum.inr)
    refine ⟨Sum.inl '' U₁ ∪ Sum.inr '' V₁, Sum.inl '' U₂ ∪ Sum.inr '' V₂,
      (isOpenMap_inl _ hU₁).union (isOpenMap_inr _ hV₁),
      (isOpenMap_inl _ hU₂).union (isOpenMap_inr _ hV₂),
      fun p hp ↦ p.rec (fun x hx ↦ Or.inl ⟨x, hSU₁ hx, rfl⟩) (fun y hy ↦ Or.inr ⟨y, hSV₁ hy, rfl⟩)
        hp,
      fun p hp ↦ p.rec (fun x hx ↦ Or.inl ⟨x, hTU₂ hx, rfl⟩) (fun y hy ↦ Or.inr ⟨y, hTV₂ hy, rfl⟩)
        hp,
      Set.disjoint_iff.mpr fun p ⟨h₁, h₂⟩ ↦ ?_⟩
    cases p with
    | inl x =>
      rcases h₁ with ⟨_, hx₁, h₁⟩ | ⟨_, _, h₁⟩
      · rcases h₂ with ⟨_, hx₂, h₂⟩ | ⟨_, _, h₂⟩
        · exact Set.disjoint_left.mp hU (Sum.inl.inj h₁ ▸ hx₁) (Sum.inl.inj h₂ ▸ hx₂)
        · exact (Sum.inr_ne_inl h₂).elim
      · exact (Sum.inr_ne_inl h₁).elim
    | inr y =>
      rcases h₁ with ⟨_, _, h₁⟩ | ⟨_, hy₁, h₁⟩
      · exact (Sum.inl_ne_inr h₁).elim
      · rcases h₂ with ⟨_, _, h₂⟩ | ⟨_, hy₂, h₂⟩
        · exact (Sum.inl_ne_inr h₂).elim
        · exact Set.disjoint_left.mp hV (Sum.inr.inj h₁ ▸ hy₁) (Sum.inr.inj h₂ ▸ hy₂)⟩

/-- The disjoint union of two $T_4$ spaces is $T_4$. -/
private lemma t4Space_sum [T4Space X] [T4Space Y] : T4Space (X ⊕ Y) := by
  have : T1Space (X ⊕ Y) := ⟨fun p ↦ by
    cases p with
    | inl x =>
      rw [← Set.image_singleton]; exact IsClosedEmbedding.inl.isClosedMap {x} isClosed_singleton
    | inr y =>
      rw [← Set.image_singleton]; exact IsClosedEmbedding.inr.isClosedMap {y} isClosed_singleton⟩
  have := normalSpace_sum (X := X) (Y := Y)
  exact ⟨⟩

/-- The union `(Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)` is closed and discrete in
`X ⊕ Y` whenever `Set.range a` and `Set.range b` are closed and discrete. -/
private lemma isClosed_and_discrete_sumGlueSupport {a : I → X} {b : I → Y}
    (ha_closed : IsClosed (Set.range a)) (ha_disc : DiscreteTopology (Set.range a))
    (hb_closed : IsClosed (Set.range b)) (hb_disc : DiscreteTopology (Set.range b)) :
    IsClosed ((Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)) ∧
      DiscreteTopology ((Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b) : Set (X ⊕ Y)) := by
  let V : Set (X ⊕ Y) := (Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)
  refine ⟨(IsClosedEmbedding.inl.isClosedMap _ ha_closed).union
      (IsClosedEmbedding.inr.isClosedMap _ hb_closed),
    discreteTopology_iff_forall_isClosed.mpr fun T ↦ ?_⟩
  have hSV : (Subtype.val : V → X ⊕ Y) '' T ⊆ V := Subtype.coe_image_subset V T
  have hS_closed : IsClosed ((Subtype.val : V → X ⊕ Y) '' T) := isClosed_sum_iff.mpr
    ⟨isClosed_of_subset_closed_discrete ha_closed ha_disc fun _ hx ↦
        (hSV hx).elim (fun ⟨_, h, e⟩ ↦ Sum.inl.inj e ▸ h) fun ⟨_, _, e⟩ ↦ (Sum.inr_ne_inl e).elim,
     isClosed_of_subset_closed_discrete hb_closed hb_disc fun _ hy ↦
        (hSV hy).elim (fun ⟨_, _, e⟩ ↦ (Sum.inl_ne_inr e).elim) fun ⟨_, h, e⟩ ↦ Sum.inr.inj e ▸ h⟩
  rw [← Set.preimage_image_eq T Subtype.val_injective]
  exact hS_closed.preimage continuous_subtype_val

/-- Gluing two $T_4$ spaces `X` and `Y` along two families `a : I → X`, `b : I → Y` with closed
discrete ranges yields a $T_4$ quotient space. -/
theorem t4Space_sumGlue [T4Space X] [T4Space Y] {a : I → X} {b : I → Y}
    (ha_closed : IsClosed (Set.range a)) (ha_disc : DiscreteTopology (Set.range a))
    (hb_closed : IsClosed (Set.range b)) (hb_disc : DiscreteTopology (Set.range b)) :
    T4Space (Quotient (sumGlueSetoid a b)) := by
  have := t4Space_sum (X := X) (Y := Y)
  obtain ⟨hV_closed, hV_disc⟩ :=
    isClosed_and_discrete_sumGlueSupport ha_closed ha_disc hb_closed hb_disc
  exact t4Space_quotient_of_isSupportedOn hV_closed hV_disc (isSupportedOn_sumGlueSetoid a b)

/-- Image of a Stone--Čech quotient class for `sumGlueSetoid a b` under `stoneCechSumHomeomorph`
is the pair `{Sum.inl a_U, Sum.inr b_U}`. -/
private lemma image_stoneCechQuotientClass_sumGlue {a : I → X} {b : I → Y}
    (eI : I ≃ Quotient ((sumGlueSetoid a b).comap
      (Subtype.val : ((Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b) : Set (X ⊕ Y)) → X ⊕ Y)))
    (hclass : ∀ i : I,
      quotientClassSet (sumGlueSetoid a b)
        ((Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)) (eI i) =
        {Sum.inl (a i), Sum.inr (b i)})
    (U : Ultrafilter I) :
    stoneCechSumHomeomorph ''
      stoneCechQuotientClass (sumGlueSetoid a b)
        ((Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)) (U.map eI) =
      {Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U),
       Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U)} := by
  let V : Set (X ⊕ Y) := (Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)
  let s : Setoid (X ⊕ Y) := sumGlueSetoid a b
  let eSum := stoneCechSumHomeomorph (X := X) (Y := Y)
  ext q
  rw [eSum.image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_stoneCechQuotientClass_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hstep : ∀ K : Set I,
      eSum.symm q ∈ closure (⋃ j ∈ eI '' K, stoneCechUnit '' quotientClassSet s V j) ↔
        q ∈ (Sum.inl '' closure ((stoneCechUnit ∘ a) '' K)) ∪
            (Sum.inr '' closure ((stoneCechUnit ∘ b) '' K)) := fun K ↦ by
    have hset : eSum '' (⋃ j ∈ eI '' K, stoneCechUnit '' quotientClassSet s V j) =
        (Sum.inl '' ((stoneCechUnit ∘ a) '' K)) ∪ (Sum.inr '' ((stoneCechUnit ∘ b) '' K)) := by
      ext r; refine ⟨?_, ?_⟩
      · rintro ⟨_, hx, rfl⟩
        simp only [Set.mem_iUnion, Set.mem_image] at hx
        obtain ⟨_, ⟨i, hiK, rfl⟩, p, hp, rfl⟩ := hx
        rw [hclass i, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · exact Or.inl ⟨stoneCechUnit (a i), ⟨i, hiK, rfl⟩,
            (stoneCechSumHomeomorph_stoneCechUnit_inl (a i)).symm⟩
        · exact Or.inr ⟨stoneCechUnit (b i), ⟨i, hiK, rfl⟩,
            (stoneCechSumHomeomorph_stoneCechUnit_inr (b i)).symm⟩
      · rintro (⟨_, ⟨i, hiK, rfl⟩, rfl⟩ | ⟨_, ⟨i, hiK, rfl⟩, rfl⟩)
        · exact ⟨stoneCechUnit (Sum.inl (a i)), Set.mem_iUnion₂.mpr
            ⟨eI i, ⟨i, hiK, rfl⟩, Sum.inl (a i), by rw [hclass i]; exact Or.inl rfl, rfl⟩,
            stoneCechSumHomeomorph_stoneCechUnit_inl (a i)⟩
        · exact ⟨stoneCechUnit (Sum.inr (b i)), Set.mem_iUnion₂.mpr
            ⟨eI i, ⟨i, hiK, rfl⟩, Sum.inr (b i), by rw [hclass i]; exact Or.inr rfl, rfl⟩,
            stoneCechSumHomeomorph_stoneCechUnit_inr (b i)⟩
    have hcl : eSum '' closure (⋃ j ∈ eI '' K, stoneCechUnit '' quotientClassSet s V j) =
        (Sum.inl '' closure ((stoneCechUnit ∘ a) '' K)) ∪
        (Sum.inr '' closure ((stoneCechUnit ∘ b) '' K)) := by
      rw [eSum.image_closure, hset, closure_union,
        IsClosedEmbedding.inl.closure_image_eq, IsClosedEmbedding.inr.closure_image_eq]
    rw [← hcl, eSum.image_eq_preimage_symm]; rfl
  have hforall : (∀ L ∈ U.map eI,
      eSum.symm q ∈ closure (⋃ j ∈ L, stoneCechUnit '' quotientClassSet s V j)) ↔
    (∀ K ∈ U, q ∈ (Sum.inl '' closure ((stoneCechUnit ∘ a) '' K)) ∪
        (Sum.inr '' closure ((stoneCechUnit ∘ b) '' K))) :=
    ⟨fun h K hK ↦ (hstep K).mp (h (eI '' K)
        (Ultrafilter.mem_map.mpr (by simpa [eI.preimage_image] using hK))),
     fun h L hL ↦ by rw [← eI.image_preimage L]
                     exact (hstep (eI ⁻¹' L)).mpr (h (eI ⁻¹' L) (Ultrafilter.mem_map.mp hL))⟩
  rw [hforall]
  cases q with
  | inl x =>
    simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false]
    have hsing := Set.ext_iff.mp
      (singleton_ultrafilterPointLim_eq_biInter_closure (stoneCechUnit ∘ a) U) x
    simpa [Set.mem_iInter, eq_comm] using hsing.symm
  | inr y =>
    simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, false_or]
    have hsing := Set.ext_iff.mp
      (singleton_ultrafilterPointLim_eq_biInter_closure (stoneCechUnit ∘ b) U) y
    simpa [Set.mem_iInter, eq_comm] using hsing.symm

section GlueHomeo
variable [T4Space X] [T4Space Y] {a : I → X} {b : I → Y}
  (ha_inj : Function.Injective a) (ha_closed : IsClosed (Set.range a))
  (ha_disc : DiscreteTopology (Set.range a))
  (hb_inj : Function.Injective b) (hb_closed : IsClosed (Set.range b))
  (hb_disc : DiscreteTopology (Set.range b))

include ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc

/-- Kernel characterization of `stoneCechQuotientMap (sumGlueSetoid a b)` composed with
`stoneCechSumHomeomorph.symm` in terms of `betaSumGlueSetoid a b`. -/
theorem betaSumGlueSetoid_iff_stoneCechQuotientMap_eq (q₁ q₂ : StoneCech X ⊕ StoneCech Y) :
    betaSumGlueSetoid a b q₁ q₂ ↔
      stoneCechQuotientMap (sumGlueSetoid a b) (stoneCechSumHomeomorph.symm q₁) =
        stoneCechQuotientMap (sumGlueSetoid a b) (stoneCechSumHomeomorph.symm q₂) := by
  have := t4Space_sum (X := X) (Y := Y)
  obtain ⟨hV_closed, hV_disc⟩ :=
    isClosed_and_discrete_sumGlueSupport ha_closed ha_disc hb_closed hb_disc
  rw [stoneCechQuotientMap_eq_iff hV_closed hV_disc (isSupportedOn_sumGlueSetoid a b)]
  let V : Set (X ⊕ Y) := (Sum.inl '' Set.range a) ∪ (Sum.inr '' Set.range b)
  let s : Setoid (X ⊕ Y) := sumGlueSetoid a b
  let J := Quotient (s.comap (Subtype.val : V → X ⊕ Y))
  let eSum := stoneCechSumHomeomorph (X := X) (Y := Y)
  let eIFun : I → J := fun i ↦ Quotient.mk _ ⟨Sum.inl (a i), Or.inl ⟨a i, ⟨i, rfl⟩, rfl⟩⟩
  have heI_bij : Function.Bijective eIFun :=
    ⟨fun i₁ i₂ h ↦ by
      have hrel := (sumGlueSetoid_iff ha_inj hb_inj).mp
        (Quotient.exact (s := s.comap Subtype.val) h)
      rcases hrel with hEq | ⟨_, ⟨_, hfalse⟩ | ⟨hfalse, _⟩⟩
      · exact ha_inj (Sum.inl.inj hEq)
      · exact (Sum.inl_ne_inr hfalse).elim
      · exact (Sum.inl_ne_inr hfalse).elim,
     fun j ↦ by
      obtain ⟨⟨p, hpV⟩, rfl⟩ := Quotient.exists_rep j
      rcases hpV with ⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, Quotient.sound (sumGlueSetoid_inl_inr a b i)⟩⟩
  let eI : I ≃ J := Equiv.ofBijective eIFun heI_bij
  have hclass : ∀ i : I, quotientClassSet s V (eI i) = {Sum.inl (a i), Sum.inr (b i)} := fun i ↦ by
    ext p; simp only [mem_quotientClassSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hmk⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hrel := (sumGlueSetoid_iff ha_inj hb_inj).mp
        (Quotient.exact (s := s.comap Subtype.val) hmk)
      rcases hrel with rfl | ⟨_, ⟨_, hfalse⟩ | ⟨rfl, hEq⟩⟩
      · exact Or.inl rfl
      · exact (Sum.inl_ne_inr hfalse).elim
      · exact Or.inr (ha_inj (Sum.inl.inj hEq.symm) ▸ rfl)
    · rcases h with rfl | rfl
      · exact ⟨Or.inl ⟨a i, ⟨i, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨b i, ⟨i, rfl⟩, rfl⟩, Quotient.sound (s.symm (sumGlueSetoid_inl_inr a b i))⟩
  have himg := image_stoneCechQuotientClass_sumGlue eI hclass
  have hmem_pair : ∀ (U : Ultrafilter I) (q : StoneCech X ⊕ StoneCech Y),
      eSum.symm q ∈ stoneCechQuotientClass s V (U.map eI) ↔
        q = Sum.inl (ultrafilterPointLim (stoneCechUnit ∘ a) U) ∨
        q = Sum.inr (ultrafilterPointLim (stoneCechUnit ∘ b) U) := fun U q ↦ by
    change q ∈ eSum.symm ⁻¹' stoneCechQuotientClass s V (U.map eI) ↔ _
    rw [← eSum.image_eq_preimage_symm, himg U, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [betaSumGlueSetoid_iff ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc,
    stoneCechQuotientRel_iff, eSum.symm.injective.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨U, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨U.map eI, (hmem_pair U _).mpr (Or.inl rfl), (hmem_pair U _).mpr (Or.inr rfl)⟩
    · exact Or.inr ⟨U.map eI, (hmem_pair U _).mpr (Or.inr rfl), (hmem_pair U _).mpr (Or.inl rfl)⟩
  · rintro (rfl | ⟨U', h₁, h₂⟩)
    · exact Or.inl rfl
    · let U : Ultrafilter I := U'.map eI.symm
      have hU : U.map eI = U' := by
        simp only [U, Ultrafilter.map_map]
        rw [(funext eI.apply_symm_apply : (eI ∘ eI.symm : J → J) = id), Ultrafilter.map_id]
      rw [← hU, hmem_pair] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨U, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨U, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl

/-- **Stone--Čech gluing homeomorphism**: given two $T_4$ spaces `X` and `Y` and injective families
`a : I → X`, `b : I → Y` with closed discrete ranges, gluing `StoneCech X ⊕ StoneCech Y` along
ultrafilter point limits `(a_U, b_U)` yields a space canonically homeomorphic to
`StoneCech (Quotient (sumGlueSetoid a b))`. -/
noncomputable def stoneCechSumGlueHomeomorph :
    Quotient (betaSumGlueSetoid a b) ≃ₜ StoneCech (Quotient (sumGlueSetoid a b)) :=
  (Homeomorph.Quotient.congrRight
    (betaSumGlueSetoid_iff_stoneCechQuotientMap_eq ha_inj ha_closed ha_disc hb_inj hb_closed
      hb_disc)).trans
    (Topology.quotientKerHomeomorphOfSurjective
      ((continuous_stoneCechQuotientMap (sumGlueSetoid a b)).comp
        (stoneCechSumHomeomorph (X := X) (Y := Y)).symm.continuous)
      ((surjective_stoneCechQuotientMap (sumGlueSetoid a b)).comp
        (stoneCechSumHomeomorph (X := X) (Y := Y)).symm.surjective))

@[simp, grind =]
theorem stoneCechSumGlueHomeomorph_mk_inl_stoneCechUnit (x : X) :
    stoneCechSumGlueHomeomorph ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc
        (Quotient.mk (betaSumGlueSetoid a b) (Sum.inl (stoneCechUnit x))) =
      stoneCechUnit (Quotient.mk (sumGlueSetoid a b) (Sum.inl x)) := by
  change stoneCechQuotientMap (sumGlueSetoid a b)
      ((stoneCechSumHomeomorph (X := X) (Y := Y)).symm (Sum.inl (stoneCechUnit x))) = _
  rw [stoneCechSumHomeomorph_symm_inl_stoneCechUnit, stoneCechQuotientMap_stoneCechUnit]

@[simp, grind =]
theorem stoneCechSumGlueHomeomorph_mk_inr_stoneCechUnit (y : Y) :
    stoneCechSumGlueHomeomorph ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc
        (Quotient.mk (betaSumGlueSetoid a b) (Sum.inr (stoneCechUnit y))) =
      stoneCechUnit (Quotient.mk (sumGlueSetoid a b) (Sum.inr y)) := by
  change stoneCechQuotientMap (sumGlueSetoid a b)
      ((stoneCechSumHomeomorph (X := X) (Y := Y)).symm (Sum.inr (stoneCechUnit y))) = _
  rw [stoneCechSumHomeomorph_symm_inr_stoneCechUnit, stoneCechQuotientMap_stoneCechUnit]

@[simp]
theorem stoneCechSumGlueHomeomorph_symm_stoneCechUnit_mk_inl (x : X) :
    (stoneCechSumGlueHomeomorph ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc).symm
        (stoneCechUnit (Quotient.mk (sumGlueSetoid a b) (Sum.inl x))) =
      Quotient.mk (betaSumGlueSetoid a b) (Sum.inl (stoneCechUnit x)) :=
  (stoneCechSumGlueHomeomorph ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc).symm_apply_eq.mpr
    (stoneCechSumGlueHomeomorph_mk_inl_stoneCechUnit ha_inj ha_closed ha_disc hb_inj hb_closed
      hb_disc x).symm

@[simp]
theorem stoneCechSumGlueHomeomorph_symm_stoneCechUnit_mk_inr (y : Y) :
    (stoneCechSumGlueHomeomorph ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc).symm
        (stoneCechUnit (Quotient.mk (sumGlueSetoid a b) (Sum.inr y))) =
      Quotient.mk (betaSumGlueSetoid a b) (Sum.inr (stoneCechUnit y)) :=
  (stoneCechSumGlueHomeomorph ha_inj ha_closed ha_disc hb_inj hb_closed hb_disc).symm_apply_eq.mpr
    (stoneCechSumGlueHomeomorph_mk_inr_stoneCechUnit ha_inj ha_closed ha_disc hb_inj hb_closed
      hb_disc y).symm

end GlueHomeo
end GlueMain
end SumGlue

end TopologicalSpace
