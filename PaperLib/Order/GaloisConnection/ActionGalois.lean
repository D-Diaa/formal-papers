module

public import PaperLib.Order.CompleteLattice.ContextClosure
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.Concept
public import Mathlib.Topology.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Base-Filtered Polarity Galois Correspondence and Closed-Subbasis Realizability

This module develops two general order-theoretic and topological constructions across universe
levels:

1. **Base-filtered polarity Galois correspondence (`namespace Order`)**:
   Given a binary relation `r : α → β → Prop` and a base set `B : Set α`, we define the family
   `Order.extentsAbove r B` of `r`-extents containing `B` and the family
   `Order.intentsOfAbove r B` of `r`-intents realized as upper polars of supersets of `B`.
   We establish membership, closure-operator, and intersection properties (noting the nonemptiness
   hypothesis required for intersections in `Order.intentsOfAbove r B`), together with the
   order isomorphism `Order.extentsAboveOrderIsoIntentsOfAbove` between
   `(Order.extentsAbove r B)ᵒᵈ` and `Order.intentsOfAbove r B` and its compatibility with
   `Order.extentClosedsOrderIsoIntentClosedsDual`.

2. **Coarsest topology realizing a closed subbasis (`namespace TopologicalSpace`)**:
   Given a family `ℱ : Set (Set X)`, `TopologicalSpace.ofClosedSubbasis ℱ` is the coarsest
   topology in which every member of `ℱ` is closed (`TopologicalSpace.le_ofClosedSubbasis_iff`).
   We characterize closed sets of `TopologicalSpace.ofClosedSubbasis ℱ` as arbitrary intersections
   of finite unions from `ℱ` (`TopologicalSpace.isClosed_ofClosedSubbasis_iff` and its nonempty
   refinement `TopologicalSpace.isClosed_ofClosedSubbasis_nonempty_iff`), prove the realizability
   equivalence `TopologicalSpace.closedSubbasis_realizable_tfae` relative to a target family
   `𝒜 : Set (Set X)` with `∅ ∉ 𝒜` and a top-bounding member `s₀ ∈ ℱ`, derive sufficient closure
   conditions (`TopologicalSpace.closedSubbasis_realizable_of_union_closed`), and establish a
   binary-union characterization (`TopologicalSpace.closedSubbasis_realizable_iff_union_closed`)
   when `𝒜` is union-closed and `ℱ` is closed under nonempty intersections.

3. **Concrete non-vacuity and sharpness witnesses**:
   Explicit constructions on `Fin 3` exhibiting a nontrivial base-filtered polarity correspondence
   as well as both realizable and non-realizable closed subbases.

## Main declarations

- `Order.extentsAbove`, `Order.extentsAbove_def`, `Order.mem_extentsAbove_iff`,
  `Order.mem_extentsAbove_iff_eq`, `Order.mem_extentsAbove_iff_isClosed_extentClosure`,
  `Order.univ_mem_extentsAbove`, `Order.lowerPolar_mem_extentsAbove_of_subset`,
  `Order.sInter_mem_extentsAbove`, `Order.iInter_mem_extentsAbove`
- `Order.iInter_lowerPolar_eq`, `Order.iInter_upperPolar_eq`
- `Order.intentsOfAbove`, `Order.intentsOfAbove_def`, `Order.mem_intentsOfAbove_iff`,
  `Order.mem_intentsOfAbove_iff_eq`, `Order.mem_intentsOfAbove_iff_isClosed_intentClosure`,
  `Order.upperPolar_mem_intentsOfAbove`, `Order.upperPolar_mem_intentsOfAbove_self`,
  `Order.subset_upperPolar_of_mem_intentsOfAbove`, `Order.sInter_mem_intentsOfAbove`,
  `Order.iInter_mem_intentsOfAbove`
- `Order.extentsAboveOrderIsoIntentsOfAbove`,
  `Order.extentsAboveOrderIsoIntentsOfAbove_apply`,
  `Order.extentsAboveOrderIsoIntentsOfAbove_apply_coe`,
  `Order.extentsAboveOrderIsoIntentsOfAbove_symm_apply`,
  `Order.extentsAboveOrderIsoIntentsOfAbove_symm_apply_coe`,
  `Order.extentsAboveOrderIsoIntentsOfAbove_coe_eq_ambient`
- `TopologicalSpace.ofClosedSubbasis`, `TopologicalSpace.ofClosedSubbasis_def`,
  `TopologicalSpace.le_ofClosedSubbasis_iff`, `TopologicalSpace.isClosed_of_mem_ofClosedSubbasis`,
  `TopologicalSpace.isClosed_ofClosedSubbasis_iff`,
  `TopologicalSpace.isClosed_ofClosedSubbasis_nonempty_iff`,
  `TopologicalSpace.subset_le_ofClosedSubbasis`,
  `TopologicalSpace.closedSubbasis_realizable_tfae`,
  `TopologicalSpace.closedSubbasis_realizable_of_union_closed`,
  `TopologicalSpace.closedSubbasis_realizable_iff_union_closed`
-/

public section

universe u v

/-! ### 1. Base-filtered polarity Galois correspondence -/

namespace Order

section BaseFilteredPolar

variable {α : Type u} {β : Type v}

/-- The family of `r`-extents on `α` containing a given base subset `B : Set α`. -/
def extentsAbove (r : α → β → Prop) (B : Set α) : Set (Set α) :=
  {K : Set α | IsExtent r K ∧ B ⊆ K}

/-- Definitional unfolding of `Order.extentsAbove`. -/
theorem extentsAbove_def (r : α → β → Prop) (B : Set α) :
    extentsAbove r B = {K : Set α | IsExtent r K ∧ B ⊆ K} := by rfl

@[simp, grind =]
theorem mem_extentsAbove_iff {r : α → β → Prop} {B K : Set α} :
    K ∈ extentsAbove r B ↔ IsExtent r K ∧ B ⊆ K := by rfl

/-- Characterization of `Order.extentsAbove r B` via the polar closure equation
`lowerPolar r (upperPolar r K) = K`. -/
theorem mem_extentsAbove_iff_eq {r : α → β → Prop} {B K : Set α} :
    K ∈ extentsAbove r B ↔ B ⊆ K ∧ lowerPolar r (upperPolar r K) = K := by
  rw [mem_extentsAbove_iff, isExtent_iff, and_comm]

/-- Membership in `Order.extentsAbove r B` expressed via `extentClosure r`. -/
theorem mem_extentsAbove_iff_isClosed_extentClosure {r : α → β → Prop} {B K : Set α} :
    K ∈ extentsAbove r B ↔ (extentClosure r).IsClosed K ∧ B ⊆ K := by
  rw [mem_extentsAbove_iff, isClosed_extentClosure_iff_isExtent]

/-- `Set.univ` belongs to `Order.extentsAbove r B` for every `r` and `B`. -/
theorem univ_mem_extentsAbove (r : α → β → Prop) (B : Set α) :
    Set.univ ∈ extentsAbove r B :=
  mem_extentsAbove_iff.2 ⟨IsExtent.univ, Set.subset_univ B⟩

/-- Any lower polar `lowerPolar r H` containing `B` belongs to `Order.extentsAbove r B`. -/
theorem lowerPolar_mem_extentsAbove_of_subset {r : α → β → Prop} {B : Set α} {H : Set β}
    (hH : B ⊆ lowerPolar r H) : lowerPolar r H ∈ extentsAbove r B :=
  mem_extentsAbove_iff.2 ⟨isExtent_lowerPolar, hH⟩

/-- Arbitrary intersections of sets in `Order.extentsAbove r B` remain in
`Order.extentsAbove r B`. -/
theorem sInter_mem_extentsAbove {r : α → β → Prop} {B : Set α} {𝒞 : Set (Set α)}
    (h𝒞 : ∀ K ∈ 𝒞, K ∈ extentsAbove r B) : ⋂₀ 𝒞 ∈ extentsAbove r B := by
  refine mem_extentsAbove_iff.2
    ⟨?_, Set.subset_sInter fun K hK ↦ (mem_extentsAbove_iff.1 (h𝒞 K hK)).2⟩
  rw [Set.sInter_eq_biInter]
  exact IsExtent.iInter₂ _ fun K hK ↦ (mem_extentsAbove_iff.1 (h𝒞 K hK)).1

/-- Indexed intersections of families in `Order.extentsAbove r B` remain in
`Order.extentsAbove r B`. -/
theorem iInter_mem_extentsAbove {r : α → β → Prop} {B : Set α} {ι : Sort*} {K : ι → Set α}
    (hK : ∀ i, K i ∈ extentsAbove r B) : (⋂ i, K i) ∈ extentsAbove r B :=
  mem_extentsAbove_iff.2
    ⟨IsExtent.iInter K fun i ↦ (mem_extentsAbove_iff.1 (hK i)).1,
      Set.subset_iInter fun i ↦ (mem_extentsAbove_iff.1 (hK i)).2⟩

/-- Indexed intersection of lower polars equals the lower polar of the indexed union. -/
theorem iInter_lowerPolar_eq (r : α → β → Prop) {ι : Sort*} (H : ι → Set β) :
    (⋂ i, lowerPolar r (H i)) = lowerPolar r (⋃ i, H i) :=
  (lowerPolar_iUnion r H).symm

/-- Indexed intersection of upper polars equals the upper polar of the indexed union. -/
theorem iInter_upperPolar_eq (r : α → β → Prop) {ι : Sort*} (K : ι → Set α) :
    (⋂ i, upperPolar r (K i)) = upperPolar r (⋃ i, K i) :=
  (upperPolar_iUnion r K).symm

/-- The family of `r`-intents realized as `upperPolar r K` for some superset `K` of `B`. -/
def intentsOfAbove (r : α → β → Prop) (B : Set α) : Set (Set β) :=
  {H : Set β | ∃ K : Set α, B ⊆ K ∧ upperPolar r K = H}

/-- Definitional unfolding of `Order.intentsOfAbove`. -/
theorem intentsOfAbove_def (r : α → β → Prop) (B : Set α) :
    intentsOfAbove r B = {H : Set β | ∃ K : Set α, B ⊆ K ∧ upperPolar r K = H} := by rfl

@[simp, grind =]
theorem mem_intentsOfAbove_iff {r : α → β → Prop} {B : Set α} {H : Set β} :
    H ∈ intentsOfAbove r B ↔ ∃ K : Set α, B ⊆ K ∧ upperPolar r K = H := by rfl

/-- Characterization of `Order.intentsOfAbove r B` via `B ⊆ lowerPolar r H` and the intent
closure equation `upperPolar r (lowerPolar r H) = H`. -/
theorem mem_intentsOfAbove_iff_eq {r : α → β → Prop} {B : Set α} {H : Set β} :
    H ∈ intentsOfAbove r B ↔ B ⊆ lowerPolar r H ∧ upperPolar r (lowerPolar r H) = H := by
  rw [mem_intentsOfAbove_iff]
  constructor
  · rintro ⟨K, hBK, rfl⟩
    exact ⟨hBK.trans (subset_lowerPolar_upperPolar r K), upperPolar_lowerPolar_upperPolar r K⟩
  · rintro ⟨hBH, hH⟩
    exact ⟨lowerPolar r H, hBH, hH⟩

/-- Membership in `Order.intentsOfAbove r B` expressed via `intentClosure r`. -/
theorem mem_intentsOfAbove_iff_isClosed_intentClosure {r : α → β → Prop} {B : Set α}
    {H : Set β} :
    H ∈ intentsOfAbove r B ↔ (intentClosure r).IsClosed H ∧ B ⊆ lowerPolar r H := by
  rw [mem_intentsOfAbove_iff_eq, mem_closeds_intentClosure_iff, and_comm]

/-- For every superset `K` of `B`, `upperPolar r K` lies in `Order.intentsOfAbove r B`. -/
theorem upperPolar_mem_intentsOfAbove {r : α → β → Prop} {B K : Set α} (hBK : B ⊆ K) :
    upperPolar r K ∈ intentsOfAbove r B :=
  mem_intentsOfAbove_iff.2 ⟨K, hBK, rfl⟩

/-- `upperPolar r B` itself belongs to `Order.intentsOfAbove r B`. -/
theorem upperPolar_mem_intentsOfAbove_self (r : α → β → Prop) (B : Set α) :
    upperPolar r B ∈ intentsOfAbove r B :=
  upperPolar_mem_intentsOfAbove Set.Subset.rfl

/-- Every intent in `Order.intentsOfAbove r B` is contained in `upperPolar r B`. -/
theorem subset_upperPolar_of_mem_intentsOfAbove {r : α → β → Prop} {B : Set α} {H : Set β}
    (hH : H ∈ intentsOfAbove r B) : H ⊆ upperPolar r B := by
  rcases mem_intentsOfAbove_iff.1 hH with ⟨K, hBK, rfl⟩
  exact upperPolar_anti r hBK

/-- Nonempty intersections of sets in `Order.intentsOfAbove r B` remain in
`Order.intentsOfAbove r B`. -/
theorem sInter_mem_intentsOfAbove {r : α → β → Prop} {B : Set α} {𝒞 : Set (Set β)}
    (hne : 𝒞.Nonempty) (h𝒞 : ∀ H ∈ 𝒞, H ∈ intentsOfAbove r B) :
    ⋂₀ 𝒞 ∈ intentsOfAbove r B := by
  rw [mem_intentsOfAbove_iff_eq]
  refine ⟨?_, ?_⟩
  · rcases hne with ⟨H₀, hH₀⟩
    exact ((mem_intentsOfAbove_iff_eq.1 (h𝒞 H₀ hH₀)).1).trans
      (lowerPolar_anti r (Set.sInter_subset_of_mem hH₀))
  · rw [Set.sInter_eq_biInter]
    refine (IsIntent.iInter₂ _ fun H hH ↦ ?_).eq
    exact isIntent_iff.2 (mem_intentsOfAbove_iff_eq.1 (h𝒞 H hH)).2

/-- Nonempty indexed intersections of families in `Order.intentsOfAbove r B` remain in
`Order.intentsOfAbove r B`. -/
theorem iInter_mem_intentsOfAbove {r : α → β → Prop} {B : Set α} {ι : Sort*} [Nonempty ι]
    {H : ι → Set β} (hH : ∀ i, H i ∈ intentsOfAbove r B) :
    (⋂ i, H i) ∈ intentsOfAbove r B := by
  rw [mem_intentsOfAbove_iff_eq]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨?_, ?_⟩
  · exact ((mem_intentsOfAbove_iff_eq.1 (hH i₀)).1).trans
      (lowerPolar_anti r (Set.iInter_subset H i₀))
  · exact (IsIntent.iInter _ fun i ↦ isIntent_iff.2 (mem_intentsOfAbove_iff_eq.1 (hH i)).2).eq

/-- Order isomorphism between `(Order.extentsAbove r B)ᵒᵈ` (extents containing `B`, ordered by
reverse inclusion) and `Order.intentsOfAbove r B` (ordered by inclusion), induced by the polar
pair `(upperPolar r, lowerPolar r)`. -/
def extentsAboveOrderIsoIntentsOfAbove (r : α → β → Prop) (B : Set α) :
    (extentsAbove r B)ᵒᵈ ≃o intentsOfAbove r B where
  toFun K := ⟨upperPolar r (OrderDual.ofDual K).1,
    upperPolar_mem_intentsOfAbove (B := B) (mem_extentsAbove_iff.1 (OrderDual.ofDual K).2).2⟩
  invFun H := OrderDual.toDual
    ⟨lowerPolar r H.1,
      lowerPolar_mem_extentsAbove_of_subset (mem_intentsOfAbove_iff_eq.1 H.2).1⟩
  left_inv K := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (isExtent_iff.1 (mem_extentsAbove_iff.1 (OrderDual.ofDual K).2).1)
  right_inv H := Subtype.ext (mem_intentsOfAbove_iff_eq.1 H.2).2
  map_rel_iff' {K₁ K₂} := by
    change upperPolar r (OrderDual.ofDual K₁).1 ⊆ upperPolar r (OrderDual.ofDual K₂).1 ↔
      (OrderDual.ofDual K₂).1 ⊆ (OrderDual.ofDual K₁).1
    rw [subset_upperPolar_iff_subset_lowerPolar,
      isExtent_iff.1 (mem_extentsAbove_iff.1 (OrderDual.ofDual K₁).2).1]

/-- Definitional evaluation of `Order.extentsAboveOrderIsoIntentsOfAbove`. -/
theorem extentsAboveOrderIsoIntentsOfAbove_apply {r : α → β → Prop} {B : Set α}
    (K : (extentsAbove r B)ᵒᵈ) :
    extentsAboveOrderIsoIntentsOfAbove r B K =
      ⟨upperPolar r (OrderDual.ofDual K).1,
        upperPolar_mem_intentsOfAbove (mem_extentsAbove_iff.1 (OrderDual.ofDual K).2).2⟩ := by
  rfl

@[simp, grind =]
theorem extentsAboveOrderIsoIntentsOfAbove_apply_coe {r : α → β → Prop} {B : Set α}
    (K : (extentsAbove r B)ᵒᵈ) :
    ((extentsAboveOrderIsoIntentsOfAbove r B K : intentsOfAbove r B) : Set β) =
      upperPolar r (OrderDual.ofDual K).1 := by rfl

/-- Definitional evaluation of `(Order.extentsAboveOrderIsoIntentsOfAbove r B).symm`. -/
theorem extentsAboveOrderIsoIntentsOfAbove_symm_apply {r : α → β → Prop} {B : Set α}
    (H : intentsOfAbove r B) :
    (extentsAboveOrderIsoIntentsOfAbove r B).symm H =
      OrderDual.toDual
        ⟨lowerPolar r H.1,
          lowerPolar_mem_extentsAbove_of_subset (mem_intentsOfAbove_iff_eq.1 H.2).1⟩ := by
  rfl

@[simp, grind =]
theorem extentsAboveOrderIsoIntentsOfAbove_symm_apply_coe {r : α → β → Prop} {B : Set α}
    (H : intentsOfAbove r B) :
    ((OrderDual.ofDual ((extentsAboveOrderIsoIntentsOfAbove r B).symm H) :
      extentsAbove r B) : Set α) = lowerPolar r H.1 := by rfl

/-- Compatibility between `Order.extentsAboveOrderIsoIntentsOfAbove` and the ambient isomorphism
`Order.extentClosedsOrderIsoIntentClosedsDual` on underlying sets. -/
theorem extentsAboveOrderIsoIntentsOfAbove_coe_eq_ambient {r : α → β → Prop} {B : Set α}
    (K : extentsAbove r B) :
    ((extentsAboveOrderIsoIntentsOfAbove r B (OrderDual.toDual K) : intentsOfAbove r B) :
      Set β) =
      ((OrderDual.ofDual (extentClosedsOrderIsoIntentClosedsDual r
        ⟨K.1, (isClosed_extentClosure_iff_isExtent r K.1).2
          (mem_extentsAbove_iff.1 K.2).1⟩) : (intentClosure r).Closeds) : Set β) := by rfl

end BaseFilteredPolar

end Order

/-! ### 2. Coarsest topology realizing a closed subbasis -/

namespace TopologicalSpace

open scoped Topology

section ClosedSubbasis

variable {X : Type u}

/-- The topology on `X` generated by taking the complements of members of `ℱ` as an open
subbasis, i.e. the coarsest topology making every `s ∈ ℱ` closed. -/
@[instance_reducible]
def ofClosedSubbasis (ℱ : Set (Set X)) : TopologicalSpace X :=
  generateFrom {u : Set X | ∃ s ∈ ℱ, sᶜ = u}

/-- Definitional unfolding of `TopologicalSpace.ofClosedSubbasis`. -/
theorem ofClosedSubbasis_def (ℱ : Set (Set X)) :
    ofClosedSubbasis ℱ = generateFrom {u : Set X | ∃ s ∈ ℱ, sᶜ = u} := by rfl

/-- A topology `t` on `X` is finer than `TopologicalSpace.ofClosedSubbasis ℱ` if and only if
every member of `ℱ` is closed in `t`. -/
theorem le_ofClosedSubbasis_iff {t : TopologicalSpace X} {ℱ : Set (Set X)} :
    t ≤ ofClosedSubbasis ℱ ↔ ∀ s ∈ ℱ, IsClosed[t] s := by
  rw [ofClosedSubbasis_def, le_generateFrom_iff_subset_isOpen]
  constructor
  · intro ht s hs
    exact isOpen_compl_iff.1 (ht ⟨s, hs, rfl⟩)
  · rintro ht u ⟨s, hs, rfl⟩
    exact isOpen_compl_iff.2 (ht s hs)

/-- Every member of `ℱ` is closed in `TopologicalSpace.ofClosedSubbasis ℱ`. -/
theorem isClosed_of_mem_ofClosedSubbasis {ℱ : Set (Set X)} {s : Set X} (hs : s ∈ ℱ) :
    IsClosed[ofClosedSubbasis ℱ] s :=
  le_ofClosedSubbasis_iff.1 le_rfl s hs

private lemma generateOpen_iff_exists_finset {g : Set (Set X)} {U : Set X} :
    GenerateOpen g U ↔
      ∃ 𝒞 : Set (Finset (Set X)), (∀ F ∈ 𝒞, ∀ u ∈ F, u ∈ g) ∧ U = ⋃ F ∈ 𝒞, ⋂ u ∈ F, u := by
  classical
  constructor
  · intro hU
    induction hU with
    | basic u hu =>
      refine ⟨{{u}}, ?_, ?_⟩
      · intro F hF v hv
        subst hF
        rw [Finset.mem_singleton.1 hv]
        exact hu
      · ext x
        simp
    | univ =>
      refine ⟨{∅}, ?_, ?_⟩
      · intro F hF v hv
        subst hF
        exact absurd hv (Finset.notMem_empty v)
      · ext x
        simp
    | inter U₁ U₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨𝒞₁, h𝒞₁, rfl⟩
      rcases ih₂ with ⟨𝒞₂, h𝒞₂, rfl⟩
      refine ⟨{F : Finset (Set X) | ∃ F₁ ∈ 𝒞₁, ∃ F₂ ∈ 𝒞₂, F = F₁ ∪ F₂}, ?_, ?_⟩
      · rintro F ⟨F₁, hF₁, F₂, hF₂, rfl⟩ v hv
        rcases Finset.mem_union.1 hv with hv₁ | hv₂
        · exact h𝒞₁ F₁ hF₁ v hv₁
        · exact h𝒞₂ F₂ hF₂ v hv₂
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨F₁, hF₁, hx₁⟩, ⟨F₂, hF₂, hx₂⟩⟩
          refine ⟨F₁ ∪ F₂, ⟨F₁, hF₁, F₂, hF₂, rfl⟩, fun v hv ↦ ?_⟩
          rcases Finset.mem_union.1 hv with hv₁ | hv₂
          · exact hx₁ v hv₁
          · exact hx₂ v hv₂
        · rintro ⟨F, ⟨F₁, hF₁, F₂, hF₂, rfl⟩, hx⟩
          exact ⟨⟨F₁, hF₁, fun v hv ↦ hx v (Finset.mem_union_left F₂ hv)⟩,
            ⟨F₂, hF₂, fun v hv ↦ hx v (Finset.mem_union_right F₁ hv)⟩⟩
    | sUnion S hS ih =>
      refine ⟨{F : Finset (Set X) | (∀ u ∈ F, u ∈ g) ∧ ∃ U ∈ S, (⋂ u ∈ F, u) ⊆ U}, ?_, ?_⟩
      · intro F hF
        exact hF.1
      · ext x
        simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨U, hUS, hxU⟩
          rcases ih U hUS with ⟨𝒞_U, h𝒞_U, hUeq⟩
          rw [hUeq] at hxU
          simp only [Set.mem_iUnion, Set.mem_iInter] at hxU
          rcases hxU with ⟨F, hF𝒞, hxF⟩
          refine ⟨F, ⟨h𝒞_U F hF𝒞, U, hUS, fun y hy ↦ ?_⟩, hxF⟩
          rw [hUeq]
          simp only [Set.mem_iUnion, Set.mem_iInter]
          exact ⟨F, hF𝒞, fun u hu ↦ Set.mem_iInter₂.1 hy u hu⟩
        · rintro ⟨F, ⟨_, U, hUS, hsub⟩, hxF⟩
          exact ⟨U, hUS, hsub (Set.mem_iInter₂.2 hxF)⟩
  · rintro ⟨𝒞, h𝒞, rfl⟩
    have hfin : ∀ F : Finset (Set X), (∀ u ∈ F, u ∈ g) → GenerateOpen g (⋂ u ∈ F, u) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        simpa using GenerateOpen.univ
      | @insert a F ha ih =>
        intro hF
        have hEq : (⋂ u ∈ insert a F, u) = a ∩ ⋂ u ∈ F, u := by
          ext x
          simp [Finset.mem_insert]
        rw [hEq]
        exact GenerateOpen.inter _ _
          (GenerateOpen.basic a (hF a (Finset.mem_insert_self a F)))
          (ih fun u hu ↦ hF u (Finset.mem_insert_of_mem hu))
    have hUnion : (⋃ F ∈ 𝒞, ⋂ u ∈ F, u) = ⋃₀ ((fun F : Finset (Set X) ↦ ⋂ u ∈ F, u) '' 𝒞) := by
      ext x
      simp
    rw [hUnion]
    refine GenerateOpen.sUnion _ ?_
    rintro U ⟨F, hF, rfl⟩
    exact hfin F (h𝒞 F hF)

/-- A subset `K : Set X` is closed in `TopologicalSpace.ofClosedSubbasis ℱ` if and only if
`K` is an intersection of finite unions of sets in `ℱ`. -/
theorem isClosed_ofClosedSubbasis_iff {ℱ : Set (Set X)} {K : Set X} :
    IsClosed[ofClosedSubbasis ℱ] K ↔
      ∃ 𝒞 : Set (Finset (Set X)), (∀ F ∈ 𝒞, ∀ s ∈ F, s ∈ ℱ) ∧
        K = ⋂ F ∈ 𝒞, ⋃ s ∈ F, s := by
  classical
  constructor
  · intro hK
    have ho : GenerateOpen {u : Set X | ∃ s ∈ ℱ, sᶜ = u} Kᶜ := by
      have ho' : IsOpen[ofClosedSubbasis ℱ] Kᶜ :=
        (@isOpen_compl_iff X K (ofClosedSubbasis ℱ)).2 hK
      rwa [ofClosedSubbasis_def] at ho'
    rcases generateOpen_iff_exists_finset.1 ho with ⟨𝒞₀, h𝒞₀, hKc⟩
    refine ⟨(fun G : Finset (Set X) ↦ G.image compl) '' 𝒞₀, ?_, ?_⟩
    · rintro F ⟨G, hG, rfl⟩ s hs
      rcases Finset.mem_image.1 hs with ⟨u, huG, rfl⟩
      rcases h𝒞₀ G hG u huG with ⟨s', hs', rfl⟩
      simpa using hs'
    · ext x
      have hx : x ∈ K ↔ x ∉ Kᶜ := Set.notMem_compl_iff.symm
      rw [hx, hKc]
      simp only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall, Set.mem_image]
      constructor
      · rintro h F ⟨G, hG, rfl⟩
        rcases h G hG with ⟨u, huG, hxu⟩
        exact ⟨uᶜ, Finset.mem_image_of_mem compl huG, hxu⟩
      · rintro h G hG
        rcases h (G.image compl) ⟨G, hG, rfl⟩ with ⟨s, hs, hxs⟩
        rcases Finset.mem_image.1 hs with ⟨u, huG, rfl⟩
        exact ⟨u, huG, hxs⟩
  · rintro ⟨𝒞, h𝒞, rfl⟩
    let _ := ofClosedSubbasis ℱ
    refine isClosed_biInter fun F hF ↦ ?_
    exact isClosed_biUnion_finset fun s hs ↦ isClosed_of_mem_ofClosedSubbasis (h𝒞 F hF s hs)

/-- Nonempty refinement of `TopologicalSpace.isClosed_ofClosedSubbasis_iff`: if `K` is nonempty
and contained in at least one `s₀ ∈ ℱ`, then `K` is closed in `ofClosedSubbasis ℱ` if and only if
it is a nonempty intersection of nonempty finite unions of sets in `ℱ`. -/
theorem isClosed_ofClosedSubbasis_nonempty_iff {ℱ : Set (Set X)} {K : Set X}
    (hK : K.Nonempty) (hs₀ : ∃ s₀ ∈ ℱ, K ⊆ s₀) :
    IsClosed[ofClosedSubbasis ℱ] K ↔
      ∃ 𝒞 : Set (Finset (Set X)), 𝒞.Nonempty ∧
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ ℱ) ∧ K = ⋂ F ∈ 𝒞, ⋃ s ∈ F, s := by
  constructor
  · intro hKc
    rcases isClosed_ofClosedSubbasis_iff.1 hKc with ⟨𝒞₀, h𝒞₀, hKeq⟩
    rcases hs₀ with ⟨s₀, hs₀ℱ, hKs₀⟩
    refine ⟨insert {s₀} 𝒞₀, Set.insert_nonempty _ _, ?_, ?_⟩
    · intro F hF
      rcases Set.mem_insert_iff.1 hF with rfl | hF𝒞₀
      · refine ⟨Finset.singleton_nonempty s₀, fun s hs ↦ ?_⟩
        rw [Finset.mem_singleton.1 hs]
        exact hs₀ℱ
      · refine ⟨?_, h𝒞₀ F hF𝒞₀⟩
        rcases hK with ⟨x, hxK⟩
        rw [hKeq] at hxK
        simp only [Set.mem_iInter, Set.mem_iUnion] at hxK
        rcases hxK F hF𝒞₀ with ⟨s, hsF, _⟩
        exact ⟨s, hsF⟩
    · have hEq : (⋂ F ∈ insert {s₀} 𝒞₀, ⋃ s ∈ F, s) = s₀ ∩ ⋂ F ∈ 𝒞₀, ⋃ s ∈ F, s := by
        ext x
        simp
      rw [hEq, ← hKeq, Set.inter_eq_right.2 hKs₀]
  · rintro ⟨𝒞, _, h𝒞, rfl⟩
    exact isClosed_ofClosedSubbasis_iff.2 ⟨𝒞, fun F hF ↦ (h𝒞 F hF).2, rfl⟩

/-- Every topology realizing `ℱ` as its `𝒜`-closed sets is finer than
`TopologicalSpace.ofClosedSubbasis ℱ`. -/
theorem subset_le_ofClosedSubbasis (ℱ 𝒜 : Set (Set X)) :
    {t : TopologicalSpace X | {K ∈ 𝒜 | IsClosed[t] K} = ℱ} ⊆
      {t : TopologicalSpace X | t ≤ ofClosedSubbasis ℱ} := by
  intro t ht
  rw [Set.mem_ofPred_eq, le_ofClosedSubbasis_iff]
  intro s hs
  have hmem : s ∈ {K ∈ 𝒜 | IsClosed[t] K} := by
    rw [Set.mem_ofPred_eq] at ht
    rw [ht]
    exact hs
  exact hmem.2

/-- Realizability characterization for a family `ℱ ⊆ 𝒜` (with `∅ ∉ 𝒜` and a bounding member
`s₀ ∈ ℱ`): `ℱ` is the collection of `𝒜`-closed sets of some topology on `X` if and only if
`ℱ` is closed under nonempty intersections of nonempty finite unions falling in `𝒜`, in which
case `TopologicalSpace.ofClosedSubbasis ℱ` realizes `ℱ`. -/
theorem closedSubbasis_realizable_tfae {ℱ 𝒜 : Set (Set X)} (hℱ𝒜 : ℱ ⊆ 𝒜) (hEmpty : ∅ ∉ 𝒜)
    (hs₀ : ∃ s₀ ∈ ℱ, ∀ K ∈ 𝒜, K ⊆ s₀) :
    List.TFAE [
      {t : TopologicalSpace X | {K ∈ 𝒜 | IsClosed[t] K} = ℱ}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set X)), 𝒞.Nonempty → (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ ℱ) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ 𝒜 → (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ ℱ,
      ofClosedSubbasis ℱ ∈ {t : TopologicalSpace X | {K ∈ 𝒜 | IsClosed[t] K} = ℱ}
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨t, ht⟩ 𝒞 _ h𝒞 h𝒜
    have htle : t ≤ ofClosedSubbasis ℱ := subset_le_ofClosedSubbasis ℱ 𝒜 ht
    have hclosedSub : IsClosed[ofClosedSubbasis ℱ] (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) :=
      isClosed_ofClosedSubbasis_iff.2 ⟨𝒞, fun F hF ↦ (h𝒞 F hF).2, rfl⟩
    have hclosedT : IsClosed[t] (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) := hclosedSub.mono htle
    have hmem : (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ {K ∈ 𝒜 | IsClosed[t] K} := ⟨h𝒜, hclosedT⟩
    rw [Set.mem_ofPred_eq] at ht
    rwa [ht] at hmem
  tfae_have 2 → 3 := by
    intro hcond
    rw [Set.mem_ofPred_eq]
    refine Set.Subset.antisymm ?_
      (fun s hs ↦ ⟨hℱ𝒜 hs, isClosed_of_mem_ofClosedSubbasis hs⟩)
    rintro K ⟨hK𝒜, hKc⟩
    have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.2 fun hKe ↦ hEmpty (hKe ▸ hK𝒜)
    rcases hs₀ with ⟨s₀, hs₀ℱ, hsub⟩
    rcases (isClosed_ofClosedSubbasis_nonempty_iff hKne ⟨s₀, hs₀ℱ, hsub K hK𝒜⟩).1 hKc with
      ⟨𝒞, h𝒞ne, h𝒞, rfl⟩
    exact hcond 𝒞 h𝒞ne h𝒞 hK𝒜
  tfae_have 3 → 1 := fun h ↦ ⟨ofClosedSubbasis ℱ, h⟩
  tfae_finish

private lemma biUnion_finset_mem_of_union_closed {ℱ : Set (Set X)}
    (hun : ∀ s₁ ∈ ℱ, ∀ s₂ ∈ ℱ, s₁ ∪ s₂ ∈ ℱ) {F : Finset (Set X)}
    (hFne : F.Nonempty) (hF : ∀ s ∈ F, s ∈ ℱ) : (⋃ s ∈ F, s) ∈ ℱ := by
  classical
  induction hFne using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hF a (Finset.mem_singleton_self a)
  | cons a F ha hne ih =>
    have hEq : (⋃ s ∈ Finset.cons a F ha, s) = a ∪ ⋃ s ∈ F, s := by
      ext x
      simp
    rw [hEq]
    exact hun a (hF a (Finset.mem_cons_self a F)) _
      (ih (fun s hs ↦ hF s (Finset.mem_cons_of_mem hs)))

/-- Sufficient condition for condition `(2)` of `TopologicalSpace.closedSubbasis_realizable_tfae`:
if `ℱ` is closed under binary unions and under nonempty intersections falling in `𝒜`, then `ℱ` is
closed under nonempty intersections of nonempty finite unions falling in `𝒜`. -/
theorem closedSubbasis_realizable_of_union_closed {ℱ 𝒜 : Set (Set X)}
    (hun : ∀ s₁ ∈ ℱ, ∀ s₂ ∈ ℱ, s₁ ∪ s₂ ∈ ℱ)
    (hinter : ∀ 𝒞 : Set (Set X), 𝒞.Nonempty → 𝒞 ⊆ ℱ → (⋂ s ∈ 𝒞, s) ∈ 𝒜 → (⋂ s ∈ 𝒞, s) ∈ ℱ) :
    ∀ 𝒞 : Set (Finset (Set X)), 𝒞.Nonempty → (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ ℱ) →
      (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ 𝒜 → (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ ℱ := by
  intro 𝒞 h𝒞ne h𝒞 hK𝒜
  let 𝒞' : Set (Set X) := (fun F : Finset (Set X) ↦ ⋃ s ∈ F, s) '' 𝒞
  have h𝒞'ne : 𝒞'.Nonempty := h𝒞ne.image _
  have h𝒞'sub : 𝒞' ⊆ ℱ := by
    rintro _ ⟨F, hF, rfl⟩
    exact biUnion_finset_mem_of_union_closed hun (h𝒞 F hF).1 (h𝒞 F hF).2
  have hEq : (⋂ T ∈ 𝒞', T) = ⋂ F ∈ 𝒞, ⋃ s ∈ F, s := by
    ext x
    simp [𝒞']
  rw [← hEq]
  exact hinter 𝒞' h𝒞'ne h𝒞'sub (hEq ▸ hK𝒜)

/-- Binary-union equivalence for closed-subbasis realizability: when `𝒜` is closed under binary
unions and `ℱ` is closed under arbitrary nonempty intersections (besides `ℱ ⊆ 𝒜`, `∅ ∉ 𝒜`, and
a bounding `s₀ ∈ ℱ`), `ℱ` is realizable relative to `𝒜` if and only if `ℱ` is closed under
binary unions. -/
theorem closedSubbasis_realizable_iff_union_closed {ℱ 𝒜 : Set (Set X)}
    (hℱ𝒜 : ℱ ⊆ 𝒜) (hEmpty : ∅ ∉ 𝒜) (hs₀ : ∃ s₀ ∈ ℱ, ∀ K ∈ 𝒜, K ⊆ s₀)
    (h𝒜un : ∀ s₁ ∈ 𝒜, ∀ s₂ ∈ 𝒜, s₁ ∪ s₂ ∈ 𝒜)
    (hℱinter : ∀ 𝒞 : Set (Set X), 𝒞.Nonempty → 𝒞 ⊆ ℱ → (⋂ s ∈ 𝒞, s) ∈ ℱ) :
    {t : TopologicalSpace X | {K ∈ 𝒜 | IsClosed[t] K} = ℱ}.Nonempty ↔
      ∀ s₁ ∈ ℱ, ∀ s₂ ∈ ℱ, s₁ ∪ s₂ ∈ ℱ := by
  constructor
  · rintro ⟨t, ht⟩ s₁ hs₁ s₂ hs₂
    have hs₁' : s₁ ∈ {K ∈ 𝒜 | IsClosed[t] K} := by
      rw [Set.mem_ofPred_eq] at ht
      rwa [ht]
    have hs₂' : s₂ ∈ {K ∈ 𝒜 | IsClosed[t] K} := by
      rw [Set.mem_ofPred_eq] at ht
      rwa [ht]
    have hunClosed : IsClosed[t] (s₁ ∪ s₂) := hs₁'.2.union hs₂'.2
    have hmem : s₁ ∪ s₂ ∈ {K ∈ 𝒜 | IsClosed[t] K} := ⟨h𝒜un s₁ hs₁'.1 s₂ hs₂'.1, hunClosed⟩
    rw [Set.mem_ofPred_eq] at ht
    rwa [← ht]
  · intro hun
    have hcond := closedSubbasis_realizable_of_union_closed (ℱ := ℱ) (𝒜 := 𝒜) hun
      (fun 𝒞 h𝒞ne h𝒞sub _ ↦ hℱinter 𝒞 h𝒞ne h𝒞sub)
    exact ((closedSubbasis_realizable_tfae hℱ𝒜 hEmpty hs₀).out 2 1).1 hcond

end ClosedSubbasis

end TopologicalSpace

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

namespace Order

/-- Concrete non-vacuity witness on `Fin 3` for `Order.extentsAbove` and
`Order.extentsAboveOrderIsoIntentsOfAbove`: `{0}` and `{0, 1}` are distinct extents containing
`{0}`, `{0, 2}` is not an extent, and the isomorphism maps `{0, 1}` to `{1, 2}`. -/
theorem extentsAbove_fin3_witness :
    ({0} : Set (Fin 3)) ∈ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0} ∧
      ({0, 1} : Set (Fin 3)) ∈ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0} ∧
      (∅ : Set (Fin 3)) ∉ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0} ∧
      ({0, 2} : Set (Fin 3)) ∉ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0} ∧
      ∃ h01 : ({0, 1} : Set (Fin 3)) ∈ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0},
        ((extentsAboveOrderIsoIntentsOfAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0}
          (OrderDual.toDual ⟨{0, 1}, h01⟩) :
            intentsOfAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0}) : Set (Fin 3)) = {1, 2} := by
  have h0 : ({0} : Set (Fin 3)) ∈ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0} := by
    rw [mem_extentsAbove_iff_eq]
    refine ⟨Set.Subset.rfl, ?_⟩
    ext x
    fin_cases x
    · simp [upperPolar, lowerPolar]
    · simp only [upperPolar, lowerPolar, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      decide
    · simp only [upperPolar, lowerPolar, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      decide
  have h01 : ({0, 1} : Set (Fin 3)) ∈ extentsAbove (· ≤ · : Fin 3 → Fin 3 → Prop) {0} := by
    rw [mem_extentsAbove_iff_eq]
    refine ⟨fun x hx ↦ Or.inl (Set.mem_singleton_iff.1 hx), ?_⟩
    ext x
    fin_cases x
    · simp [upperPolar, lowerPolar]
    · simp [upperPolar, lowerPolar]
    · simp only [upperPolar, lowerPolar, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      decide
  refine ⟨h0, h01, ?_, ?_, h01, ?_⟩
  · intro h
    exact ((mem_extentsAbove_iff.1 h).2 rfl).elim
  · intro h
    have hmem : (1 : Fin 3) ∈ lowerPolar (· ≤ · : Fin 3 → Fin 3 → Prop)
        (upperPolar (· ≤ · : Fin 3 → Fin 3 → Prop) {0, 2}) := by
      intro y hy
      have hy2 : (2 : Fin 3) ≤ y := hy (Or.inr rfl)
      fin_cases y <;> revert hy2 <;> decide
    have heq := (mem_extentsAbove_iff_eq.1 h).2
    rw [heq] at hmem
    rcases hmem with h1 | h1 <;> revert h1 <;> decide
  · ext x
    fin_cases x <;> simp [upperPolar]

end Order

namespace TopologicalSpace

open scoped Topology

/-- Concrete realizable witness on `Fin 3`: relative to `𝒜 = {K | K.Nonempty}`, the family
`ℱ = {{0}, {1}, {0, 1}, Set.univ}` is realized by `TopologicalSpace.ofClosedSubbasis ℱ`. -/
theorem ofClosedSubbasis_fin3_realizable_witness :
    let 𝒜 : Set (Set (Fin 3)) := {K | K.Nonempty}
    let ℱ : Set (Set (Fin 3)) := {{0}, {1}, {0, 1}, Set.univ}
    ofClosedSubbasis ℱ ∈ {t : TopologicalSpace (Fin 3) | {K ∈ 𝒜 | IsClosed[t] K} = ℱ} := by
  intro 𝒜 ℱ
  have hℱ𝒜 : ℱ ⊆ 𝒜 := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, trivial⟩
  have hEmpty : (∅ : Set (Fin 3)) ∉ 𝒜 := fun h ↦ by simp [𝒜] at h
  have hs₀ : ∃ s₀ ∈ ℱ, ∀ K ∈ 𝒜, K ⊆ s₀ := ⟨Set.univ, by simp [ℱ], fun K _ ↦ Set.subset_univ K⟩
  refine ((closedSubbasis_realizable_tfae hℱ𝒜 hEmpty hs₀).out 2 3).1 ?_
  intro 𝒞 h𝒞ne h𝒞 hK𝒜
  refine closedSubbasis_realizable_of_union_closed (ℱ := ℱ) (𝒜 := 𝒜) ?_ ?_ 𝒞 h𝒞ne h𝒞 hK𝒜
  · intro s₁ hs₁ s₂ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl
    · rcases hs₂ with rfl | rfl | rfl | rfl
      · rw [Set.union_self]; exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl (by ext x; simp)))
      · rw [Set.union_univ]; exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hs₂ with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (Set.union_comm _ _)))
      · rw [Set.union_self]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by ext x; simp)))
      · rw [Set.union_univ]; exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hs₂ with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by ext x; simp [or_comm])))
      · exact Or.inr (Or.inr (Or.inl (by ext x; simp)))
      · rw [Set.union_self]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [Set.union_univ]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [Set.univ_union]; exact Or.inr (Or.inr (Or.inr rfl))
  · intro 𝒞' _ h𝒞'sub hne
    by_cases h2 : (2 : Fin 3) ∈ ⋂ T ∈ 𝒞', T
    · have hEq : (⋂ T ∈ 𝒞', T) = Set.univ := by
        refine Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iInter₂.2 fun T hT ↦ ?_
        have h2T : (2 : Fin 3) ∈ T := Set.mem_iInter₂.1 h2 T hT
        rcases h𝒞'sub hT with rfl | rfl | rfl | rfl
        · exact absurd h2T (by decide)
        · exact absurd h2T (by decide)
        · rcases h2T with h20 | h20 <;> exact absurd h20 (by decide)
        · trivial
      rw [hEq]
      simp [ℱ]
    · by_cases h0 : (0 : Fin 3) ∈ ⋂ T ∈ 𝒞', T
      · by_cases h1 : (1 : Fin 3) ∈ ⋂ T ∈ 𝒞', T
        · have hEq : (⋂ T ∈ 𝒞', T) = {0, 1} := by
            ext x
            fin_cases x <;> simp [h0, h1, h2]
          rw [hEq]
          simp [ℱ]
        · have hEq : (⋂ T ∈ 𝒞', T) = {0} := by
            ext x
            fin_cases x <;> simp [h0, h1, h2]
          rw [hEq]
          simp [ℱ]
      · by_cases h1 : (1 : Fin 3) ∈ ⋂ T ∈ 𝒞', T
        · have hEq : (⋂ T ∈ 𝒞', T) = {1} := by
            ext x
            fin_cases x <;> simp [h0, h1, h2]
          rw [hEq]
          simp [ℱ]
        · exfalso
          rcases hne with ⟨x, hx⟩
          fin_cases x
          · exact h0 hx
          · exact h1 hx
          · exact h2 hx

/-- Concrete non-realizable witness on `Fin 3`: relative to `𝒜 = {K | K.Nonempty}`, the family
`ℱ = {{0}, {1}, Set.univ}` satisfies all standing hypotheses of
`TopologicalSpace.closedSubbasis_realizable_tfae` and is closed under nonempty intersections
falling in `𝒜`, yet is not realized by any topology because `{0} ∪ {1} = {0, 1} ∉ ℱ`. -/
theorem ofClosedSubbasis_fin3_not_realizable_witness :
    let 𝒜 : Set (Set (Fin 3)) := {K | K.Nonempty}
    let ℱ : Set (Set (Fin 3)) := {{0}, {1}, Set.univ}
    ℱ ⊆ 𝒜 ∧ (∅ : Set (Fin 3)) ∉ 𝒜 ∧ (∃ s₀ ∈ ℱ, ∀ K ∈ 𝒜, K ⊆ s₀) ∧
      ¬ {t : TopologicalSpace (Fin 3) | {K ∈ 𝒜 | IsClosed[t] K} = ℱ}.Nonempty := by
  intro 𝒜 ℱ
  have hℱ𝒜 : ℱ ⊆ 𝒜 := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, trivial⟩
  have hEmpty : (∅ : Set (Fin 3)) ∉ 𝒜 := fun h ↦ by simp [𝒜] at h
  have hs₀ : ∃ s₀ ∈ ℱ, ∀ K ∈ 𝒜, K ⊆ s₀ := ⟨Set.univ, by simp [ℱ], fun K _ ↦ Set.subset_univ K⟩
  refine ⟨hℱ𝒜, hEmpty, hs₀, ?_⟩
  rintro ⟨t, ht⟩
  have h0 : IsClosed[t] ({0} : Set (Fin 3)) := by
    have hmem : ({0} : Set (Fin 3)) ∈ {K ∈ 𝒜 | IsClosed[t] K} := by
      rw [Set.mem_ofPred_eq] at ht
      rw [ht]
      exact Or.inl rfl
    exact hmem.2
  have h1 : IsClosed[t] ({1} : Set (Fin 3)) := by
    have hmem : ({1} : Set (Fin 3)) ∈ {K ∈ 𝒜 | IsClosed[t] K} := by
      rw [Set.mem_ofPred_eq] at ht
      rw [ht]
      exact Or.inr (Or.inl rfl)
    exact hmem.2
  have hun : ({0} ∪ {1} : Set (Fin 3)) ∈ {K ∈ 𝒜 | IsClosed[t] K} :=
    ⟨⟨0, Or.inl rfl⟩, h0.union h1⟩
  rw [Set.mem_ofPred_eq] at ht
  rw [ht] at hun
  rcases hun with h | h | h
  · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Or.inr rfl
    revert this; decide
  · have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ Or.inl rfl
    revert this; decide
  · have : (2 : Fin 3) ∈ ({0} ∪ {1} : Set (Fin 3)) := h.symm ▸ trivial
    rcases this with h2 | h2 <;> revert h2 <;> decide

end TopologicalSpace
