module

public import PaperLib.Order.CompleteLattice.FormalConcept
public import PaperLib.Order.DoubleBooleanAlgebra.SemiconceptEmbedding

/-!
# Clarified Formal Contexts and Finite-Attribute Concept Generation

This module develops clarified formal contexts (`Concept.IsObjectClarified`,
`Concept.IsAttributeClarified`, `Concept.IsClarified`), semiconcept characterizations of object and
attribute clarification via `Concept.Semiconcept.ofObj` and `Concept.Semiconcept.ofProp`, universal
formal contexts (`Concept.univConcept`), and finite-attribute meet representations of formal
concepts inside `Concept.Semiconcept`.

## Main declarations

- Clarified formal contexts (`Concept`):
  `IsObjectClarified`, `IsAttributeClarified`, `IsClarified`, `isObjectClarified_iff_forall_mem`,
  `isAttributeClarified_iff_forall_mem`, `IsClarified.obj_eq`, `IsClarified.prop_eq`,
  `IsClarified.swap`, and `IsClarified.congr`.
- Semiconcept characterizations (`Concept`, `Concept.Semiconcept`):
  `Semiconcept.ofObj_sup_self_extent`, `Semiconcept.ofObj_sup_self_intent`,
  `Semiconcept.ofProp_inf_self_extent`, `Semiconcept.ofProp_inf_self_intent`,
  `Semiconcept.ofObj_sup_self_dbaLE_iff`, `Semiconcept.ofObj_sup_self_eq_iff`,
  `Semiconcept.ofProp_inf_self_dbaLE_iff`, `Semiconcept.ofProp_inf_self_eq_iff`,
  `isObjectClarified_iff_ofObj_sup_self_injective`, and
  `isAttributeClarified_iff_ofProp_inf_self_injective`.
- Universal contexts and finite-attribute generation (`Concept`):
  `univConcept`, `univConcept_extent`, `univConcept_intent`, `eq_univConcept_of_forall_rel`,
  `subsingleton_of_forall_rel`, `toSemiconcept_eq_top_of_intent_empty`,
  `toSemiconcept_eq_foldl_ofProp`, and `toSemiconcept_eq_top_or_exists_foldl_ofProp`.
- Non-degenerate witnesses (`Concept`):
  `isClarified_fin2_eq` and `not_isClarified_fin2_const`.
-/

public section

namespace Concept

open Function Order.DoubleBooleanAlgebra Set
open scoped Order.DoubleBooleanAlgebra

/-! ### Clarified formal contexts -/

section ClarifiedContext

variable {G M : Type*} (I : G → M → Prop)

/-- A formal context `I : G → M → Prop` is object-clarified if distinct objects have distinct
attribute polars (`{g₁}' = {g₂}' → g₁ = g₂`). -/
@[expose] def IsObjectClarified : Prop :=
  ∀ g₁ g₂ : G, upperPolar I {g₁} = upperPolar I {g₂} → g₁ = g₂

/-- Definitional unfolding of `Concept.IsObjectClarified`. -/
theorem isObjectClarified_def :
    IsObjectClarified I = (∀ g₁ g₂ : G, upperPolar I {g₁} = upperPolar I {g₂} → g₁ = g₂) :=
  rfl

/-- Definitional equivalence for `Concept.IsObjectClarified`. -/
@[simp, grind =] theorem isObjectClarified_iff :
    IsObjectClarified I ↔ ∀ g₁ g₂ : G, upperPolar I {g₁} = upperPolar I {g₂} → g₁ = g₂ :=
  Iff.rfl

/-- A formal context `I` is object-clarified iff objects with identical attribute rows coincide. -/
theorem isObjectClarified_iff_forall_mem :
    IsObjectClarified I ↔ ∀ g₁ g₂ : G, (∀ m : M, I g₁ m ↔ I g₂ m) → g₁ = g₂ := by
  refine ⟨fun h g₁ g₂ hgm ↦ h g₁ g₂ ?_, fun h g₁ g₂ hpol ↦ h g₁ g₂ ?_⟩
  · ext m
    simpa only [mem_upperPolar_singleton] using hgm m
  · intro m
    simpa only [mem_upperPolar_singleton] using eq_iff_iff.mp (congrArg (fun s ↦ m ∈ s) hpol)

/-- A formal context `I : G → M → Prop` is attribute-clarified if distinct attributes have
distinct object polars (`{m₁}' = {m₂}' → m₁ = m₂`). -/
@[expose] def IsAttributeClarified : Prop :=
  ∀ m₁ m₂ : M, lowerPolar I {m₁} = lowerPolar I {m₂} → m₁ = m₂

/-- Definitional unfolding of `Concept.IsAttributeClarified`. -/
theorem isAttributeClarified_def :
    IsAttributeClarified I = (∀ m₁ m₂ : M, lowerPolar I {m₁} = lowerPolar I {m₂} → m₁ = m₂) :=
  rfl

/-- Definitional equivalence for `Concept.IsAttributeClarified`. -/
@[simp, grind =] theorem isAttributeClarified_iff :
    IsAttributeClarified I ↔ ∀ m₁ m₂ : M, lowerPolar I {m₁} = lowerPolar I {m₂} → m₁ = m₂ :=
  Iff.rfl

/-- A formal context `I` is attribute-clarified iff attributes with identical object columns
coincide. -/
theorem isAttributeClarified_iff_forall_mem :
    IsAttributeClarified I ↔ ∀ m₁ m₂ : M, (∀ g : G, I g m₁ ↔ I g m₂) → m₁ = m₂ := by
  refine ⟨fun h m₁ m₂ hmg ↦ h m₁ m₂ ?_, fun h m₁ m₂ hpol ↦ h m₁ m₂ ?_⟩
  · ext g
    simpa only [mem_lowerPolar_singleton] using hmg g
  · intro g
    simpa only [mem_lowerPolar_singleton] using eq_iff_iff.mp (congrArg (fun s ↦ g ∈ s) hpol)

/-- A formal context `I : G → M → Prop` is clarified if it is both object-clarified and
attribute-clarified. -/
@[expose] def IsClarified : Prop :=
  IsObjectClarified I ∧ IsAttributeClarified I

/-- Definitional unfolding of `Concept.IsClarified`. -/
theorem isClarified_def :
    IsClarified I = (IsObjectClarified I ∧ IsAttributeClarified I) :=
  rfl

/-- Definitional equivalence for `Concept.IsClarified`. -/
@[simp, grind =] theorem isClarified_iff :
    IsClarified I ↔ IsObjectClarified I ∧ IsAttributeClarified I :=
  Iff.rfl

variable {I}

/-- In a clarified context, equal singleton upper polars imply equal objects. -/
theorem IsClarified.obj_eq (h : IsClarified I) {g₁ g₂ : G}
    (hg : upperPolar I {g₁} = upperPolar I {g₂}) : g₁ = g₂ :=
  h.1 g₁ g₂ hg

/-- In a clarified context, equal singleton lower polars imply equal attributes. -/
theorem IsClarified.prop_eq (h : IsClarified I) {m₁ m₂ : M}
    (hm : lowerPolar I {m₁} = lowerPolar I {m₂}) : m₁ = m₂ :=
  h.2 m₁ m₂ hm

/-- Transposing a clarified context yields a clarified context. -/
theorem IsClarified.swap (h : IsClarified I) : IsClarified (fun m g ↦ I g m) := by
  refine ⟨?_, ?_⟩
  · rw [isObjectClarified_iff_forall_mem]
    exact (isAttributeClarified_iff_forall_mem I).mp h.2
  · rw [isAttributeClarified_iff_forall_mem]
    exact (isObjectClarified_iff_forall_mem I).mp h.1

/-- Clarification is preserved under context isomorphism. -/
theorem IsClarified.congr {G₁ M₁ G₂ M₂ : Type*} {I₁ : G₁ → M₁ → Prop} {I₂ : G₂ → M₂ → Prop}
    (eG : G₁ ≃ G₂) (eM : M₁ ≃ M₂) (hI : ∀ g m, I₁ g m ↔ I₂ (eG g) (eM m))
    (h : IsClarified I₁) : IsClarified I₂ := by
  refine ⟨?_, ?_⟩
  · rw [isObjectClarified_iff_forall_mem]
    intro g₁' g₂' hg
    obtain ⟨g₁, rfl⟩ := eG.surjective g₁'
    obtain ⟨g₂, rfl⟩ := eG.surjective g₂'
    have hg₁₂ : ∀ m : M₁, I₁ g₁ m ↔ I₁ g₂ m := fun m ↦ by
      rw [hI g₁ m, hI g₂ m]
      exact hg (eM m)
    exact congrArg eG ((isObjectClarified_iff_forall_mem I₁).mp h.1 g₁ g₂ hg₁₂)
  · rw [isAttributeClarified_iff_forall_mem]
    intro m₁' m₂' hm
    obtain ⟨m₁, rfl⟩ := eM.surjective m₁'
    obtain ⟨m₂, rfl⟩ := eM.surjective m₂'
    have hm₁₂ : ∀ g : G₁, I₁ g m₁ ↔ I₁ g m₂ := fun g ↦ by
      rw [hI g m₁, hI g m₂]
      exact hm (eG g)
    exact congrArg eM ((isAttributeClarified_iff_forall_mem I₁).mp h.2 m₁ m₂ hm₁₂)

end ClarifiedContext

/-! ### Semiconcept characterizations of clarification -/

section SemiconceptCharacterization

variable {G M : Type*} (I : G → M → Prop)

/-- The extent of `Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g` is the object closure
`lowerPolar I (upperPolar I {g})`. -/
@[grind =] theorem Semiconcept.ofObj_sup_self_extent (g : G) :
    (Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g).extent =
      lowerPolar I (upperPolar I {g}) := by
  rw [Semiconcept.sup_extent, Semiconcept.ofObj_intent, Set.inter_self]

/-- The intent of `Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g` is `upperPolar I {g}`. -/
@[grind =] theorem Semiconcept.ofObj_sup_self_intent (g : G) :
    (Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g).intent = upperPolar I {g} := by
  rw [Semiconcept.sup_intent, Semiconcept.ofObj_intent, Set.inter_self]

/-- The extent of `Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m` is `lowerPolar I {m}`. -/
@[grind =] theorem Semiconcept.ofProp_inf_self_extent (m : M) :
    (Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m).extent = lowerPolar I {m} := by
  rw [Semiconcept.inf_extent, Semiconcept.ofProp_extent, Set.inter_self]

/-- The intent of `Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m` is the attribute closure
`upperPolar I (lowerPolar I {m})`. -/
@[grind =] theorem Semiconcept.ofProp_inf_self_intent (m : M) :
    (Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m).intent =
      upperPolar I (lowerPolar I {m}) := by
  rw [Semiconcept.inf_intent, Semiconcept.ofProp_extent, Set.inter_self]

/-- Order characterization of `Semiconcept.ofObj I g₁ ⊔ Semiconcept.ofObj I g₁ ⊑
Semiconcept.ofObj I g₂ ⊔ Semiconcept.ofObj I g₂` in terms of singleton upper polars. -/
theorem Semiconcept.ofObj_sup_self_dbaLE_iff (g₁ g₂ : G) :
    Semiconcept.ofObj I g₁ ⊔ Semiconcept.ofObj I g₁ ⊑
        Semiconcept.ofObj I g₂ ⊔ Semiconcept.ofObj I g₂ ↔
      upperPolar I {g₂} ⊆ upperPolar I {g₁} := by
  rw [Semiconcept.dbaLE_iff, Semiconcept.ofObj_sup_self_extent,
    Semiconcept.ofObj_sup_self_extent, Semiconcept.ofObj_sup_self_intent,
    Semiconcept.ofObj_sup_self_intent]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lowerPolar_anti I h, h⟩⟩

/-- Equality of join-idempotent parts `Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g` holds iff
the corresponding singleton upper polars are equal. -/
theorem Semiconcept.ofObj_sup_self_eq_iff (g₁ g₂ : G) :
    Semiconcept.ofObj I g₁ ⊔ Semiconcept.ofObj I g₁ =
        Semiconcept.ofObj I g₂ ⊔ Semiconcept.ofObj I g₂ ↔
      upperPolar I {g₁} = upperPolar I {g₂} := by
  refine ⟨fun h ↦ ?_, fun h ↦ Semiconcept.ext ?_ ?_⟩
  · have hi := congrArg Semiconcept.intent h
    simpa only [Semiconcept.ofObj_sup_self_intent] using hi
  · simp only [Semiconcept.ofObj_sup_self_extent, h]
  · simp only [Semiconcept.ofObj_sup_self_intent, h]

/-- Order characterization of `Semiconcept.ofProp I m₁ ⊓ Semiconcept.ofProp I m₁ ⊑
Semiconcept.ofProp I m₂ ⊓ Semiconcept.ofProp I m₂` in terms of singleton lower polars. -/
theorem Semiconcept.ofProp_inf_self_dbaLE_iff (m₁ m₂ : M) :
    Semiconcept.ofProp I m₁ ⊓ Semiconcept.ofProp I m₁ ⊑
        Semiconcept.ofProp I m₂ ⊓ Semiconcept.ofProp I m₂ ↔
      lowerPolar I {m₁} ⊆ lowerPolar I {m₂} := by
  rw [Semiconcept.dbaLE_iff, Semiconcept.ofProp_inf_self_extent,
    Semiconcept.ofProp_inf_self_extent, Semiconcept.ofProp_inf_self_intent,
    Semiconcept.ofProp_inf_self_intent]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, upperPolar_anti I h⟩⟩

/-- Equality of meet-idempotent parts `Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m` holds iff
the corresponding singleton lower polars are equal. -/
theorem Semiconcept.ofProp_inf_self_eq_iff (m₁ m₂ : M) :
    Semiconcept.ofProp I m₁ ⊓ Semiconcept.ofProp I m₁ =
        Semiconcept.ofProp I m₂ ⊓ Semiconcept.ofProp I m₂ ↔
      lowerPolar I {m₁} = lowerPolar I {m₂} := by
  refine ⟨fun h ↦ ?_, fun h ↦ Semiconcept.ext ?_ ?_⟩
  · have he := congrArg Semiconcept.extent h
    simpa only [Semiconcept.ofProp_inf_self_extent] using he
  · simp only [Semiconcept.ofProp_inf_self_extent, h]
  · simp only [Semiconcept.ofProp_inf_self_intent, h]

/-- A formal context `I` is object-clarified iff `g ↦ Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g`
is injective. -/
theorem isObjectClarified_iff_ofObj_sup_self_injective :
    IsObjectClarified I ↔
      Injective (fun g : G ↦ Semiconcept.ofObj I g ⊔ Semiconcept.ofObj I g) := by
  simp only [isObjectClarified_iff, Injective, Semiconcept.ofObj_sup_self_eq_iff]

/-- A formal context `I` is attribute-clarified iff
`m ↦ Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m` is injective. -/
theorem isAttributeClarified_iff_ofProp_inf_self_injective :
    IsAttributeClarified I ↔
      Injective (fun m : M ↦ Semiconcept.ofProp I m ⊓ Semiconcept.ofProp I m) := by
  simp only [isAttributeClarified_iff, Injective, Semiconcept.ofProp_inf_self_eq_iff]

end SemiconceptCharacterization

/-! ### Universal contexts and finite-attribute concept generation -/

section UniversalAndFinite

variable {G M : Type*} {I : G → M → Prop}

/-- The unique formal concept `(Set.univ, Set.univ)` of the full context
`fun (_ : G) (_ : M) ↦ True`. -/
def univConcept (G M : Type*) : Concept G M (fun _ _ ↦ True) where
  extent := (Set.univ : Set G)
  intent := (Set.univ : Set M)
  upperPolar_extent := by
    ext m
    simp [mem_upperPolar_iff]
  lowerPolar_intent := by
    ext g
    simp [mem_lowerPolar_iff]

/-- Definitional unfolding of `Concept.univConcept`. -/
theorem univConcept_def (G M : Type*) :
    univConcept G M =
      { extent := (Set.univ : Set G)
        intent := (Set.univ : Set M)
        upperPolar_extent := by ext m; simp [mem_upperPolar_iff]
        lowerPolar_intent := by ext g; simp [mem_lowerPolar_iff] } := by
  rfl

/-- The extent of `Concept.univConcept G M` is `Set.univ`. -/
@[simp, grind =] theorem univConcept_extent (G M : Type*) :
    (univConcept G M).extent = Set.univ := by
  rfl

/-- The intent of `Concept.univConcept G M` is `Set.univ`. -/
@[simp, grind =] theorem univConcept_intent (G M : Type*) :
    (univConcept G M).intent = Set.univ := by
  rfl

/-- If every object is incident to every attribute (`∀ g m, I g m`), then every formal concept
has extent `Set.univ` and intent `Set.univ`. -/
theorem eq_univConcept_of_forall_rel (hI : ∀ g m, I g m) (c : Concept G M I) :
    c.extent = Set.univ ∧ c.intent = Set.univ := by
  have hi : c.intent = Set.univ := by
    rw [← c.upperPolar_extent]
    ext m
    simp only [mem_upperPolar_iff, mem_univ, iff_true]
    exact fun g _ ↦ hI g m
  have he : c.extent = Set.univ := by
    rw [← c.lowerPolar_intent, hi]
    ext g
    simp only [mem_lowerPolar_iff, mem_univ, forall_const, iff_true]
    exact fun m ↦ hI g m
  exact ⟨he, hi⟩

/-- If every object is incident to every attribute, then `Concept G M I` is a subsingleton. -/
theorem subsingleton_of_forall_rel (hI : ∀ g m, I g m) : Subsingleton (Concept G M I) := by
  refine ⟨fun c d ↦ ?_⟩
  apply Concept.ext
  rw [(eq_univConcept_of_forall_rel hI c).1, (eq_univConcept_of_forall_rel hI d).1]

/-- If a formal concept `c` has empty intent, then its image in `Semiconcept G M I` is `⊤`. -/
theorem toSemiconcept_eq_top_of_intent_empty {c : Concept G M I} (h : c.intent = ∅) :
    c.toSemiconcept = (⊤ : Semiconcept G M I) := by
  apply Semiconcept.ext
  · rw [Concept.toSemiconcept_extent, Semiconcept.top_extent, ← c.lowerPolar_intent, h,
      lowerPolar_empty]
  · rw [Concept.toSemiconcept_intent, Semiconcept.top_intent, h]

private lemma foldl_ofProp_extent (s : Semiconcept G M I) (ms : List M) :
    ((ms.map (Semiconcept.ofProp I)).foldl (· ⊓ ·) s).extent =
      s.extent ∩ ⋂ m ∈ ms, lowerPolar I {m} := by
  induction ms generalizing s with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.foldl_cons, ih, Semiconcept.inf_extent,
      Semiconcept.ofProp_extent]
    ext g
    simp [Set.inter_assoc, List.mem_cons]

private lemma foldl_ofProp_intent_of_ne_nil (s : Semiconcept G M I) {ms : List M}
    (hms : ms ≠ []) :
    ((ms.map (Semiconcept.ofProp I)).foldl (· ⊓ ·) s).intent =
      upperPolar I (s.extent ∩ ⋂ m ∈ ms, lowerPolar I {m}) := by
  induction ms generalizing s with
  | nil => contradiction
  | cons m ms ih =>
    cases ms with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        Semiconcept.inf_intent, Semiconcept.ofProp_extent]
      congr 1
      ext g
      simp
    | cons m₂ ms' =>
      have hne : m₂ :: ms' ≠ [] := List.cons_ne_nil m₂ ms'
      rw [List.map_cons, List.foldl_cons, ih (s ⊓ Semiconcept.ofProp I m) hne,
        Semiconcept.inf_extent, Semiconcept.ofProp_extent]
      congr 1
      ext g
      simp [Set.inter_assoc, List.mem_cons]

private lemma lowerPolar_list_set (l : List M) :
    lowerPolar I {m : M | m ∈ l} = ⋂ m ∈ l, lowerPolar I {m} := by
  ext g
  simp [mem_lowerPolar_iff]

/-- Any formal concept whose intent is enumerated by a nonempty list `m₀ :: ms` equals the
iterated semiconcept meet of `Semiconcept.ofProp I` along `m₀ :: ms`. -/
theorem toSemiconcept_eq_foldl_ofProp {c : Concept G M I} (m₀ : M) (ms : List M)
    (h : {m : M | m ∈ m₀ :: ms} = c.intent) :
    (ms.map (Semiconcept.ofProp I)).foldl (· ⊓ ·) (Semiconcept.ofProp I m₀) =
      c.toSemiconcept := by
  have hext :
      ((ms.map (Semiconcept.ofProp I)).foldl (· ⊓ ·) (Semiconcept.ofProp I m₀)).extent =
        c.extent := by
    rw [foldl_ofProp_extent, Semiconcept.ofProp_extent]
    have hinter :
        lowerPolar I {m₀} ∩ ⋂ m ∈ ms, lowerPolar I {m} =
          ⋂ m ∈ m₀ :: ms, lowerPolar I {m} := by
      ext g
      simp [List.mem_cons]
    rw [hinter, ← lowerPolar_list_set, h, c.lowerPolar_intent]
  apply Semiconcept.ext
  · rw [Concept.toSemiconcept_extent, hext]
  · cases ms with
    | nil =>
      simp only [List.map_nil, List.foldl_nil, Semiconcept.ofProp_intent,
        Concept.toSemiconcept_intent]
      rw [← h]
      ext m
      simp
    | cons m₁ ms' =>
      have hne : m₁ :: ms' ≠ [] := List.cons_ne_nil m₁ ms'
      rw [foldl_ofProp_intent_of_ne_nil (Semiconcept.ofProp I m₀) hne,
        Semiconcept.ofProp_extent]
      have hinter :
          lowerPolar I {m₀} ∩ ⋂ m ∈ m₁ :: ms', lowerPolar I {m} =
            ⋂ m ∈ m₀ :: m₁ :: ms', lowerPolar I {m} := by
        ext g
        simp [List.mem_cons]
      rw [hinter, ← lowerPolar_list_set, h, c.lowerPolar_intent, c.upperPolar_extent,
        Concept.toSemiconcept_intent]

/-- When the attribute type `M` is finite, every formal concept `c` is represented in
`Semiconcept G M I` either by `⊤` or by an iterated meet of property-generated semiconcepts
`Semiconcept.ofProp I` over a nonempty list enumerating `c.intent`. -/
theorem toSemiconcept_eq_top_or_exists_foldl_ofProp [Finite M] (c : Concept G M I) :
    c.toSemiconcept = (⊤ : Semiconcept G M I) ∨
      ∃ (m₀ : M) (ms : List M),
        {m : M | m ∈ m₀ :: ms} = c.intent ∧
          (ms.map (Semiconcept.ofProp I)).foldl (· ⊓ ·) (Semiconcept.ofProp I m₀) =
            c.toSemiconcept := by
  classical
  by_cases hempty : c.intent = ∅
  · exact Or.inl (toSemiconcept_eq_top_of_intent_empty hempty)
  · right
    have hne : c.intent.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    let s : Finset M := (Set.toFinite c.intent).toFinset
    have hsne : s.Nonempty := by
      rcases hne with ⟨m, hm⟩
      exact ⟨m, (Set.Finite.mem_toFinset _).mpr hm⟩
    have hlistne : s.toList ≠ [] := by
      intro hnil
      rcases hsne with ⟨m, hm⟩
      have hm' : m ∈ s.toList := Finset.mem_toList.mpr hm
      rw [hnil] at hm'
      exact List.not_mem_nil hm'
    cases hlist : s.toList with
    | nil => exact absurd hlist hlistne
    | cons m₀ ms =>
      refine ⟨m₀, ms, ?_, ?_⟩
      · ext m
        simp only [mem_ofPred_eq, ← hlist, Finset.mem_toList, s, Set.Finite.mem_toFinset]
      · refine toSemiconcept_eq_foldl_ofProp m₀ ms ?_
        ext m
        simp only [mem_ofPred_eq, ← hlist, Finset.mem_toList, s, Set.Finite.mem_toFinset]

end UniversalAndFinite

/-! ### Non-degenerate witnesses -/

section Witnesses

/-- Positive witness: the equality context `(· = · : Fin 2 → Fin 2 → Prop)` is clarified. -/
theorem isClarified_fin2_eq : IsClarified (fun a b : Fin 2 ↦ a = b) := by
  refine ⟨?_, ?_⟩
  · rw [isObjectClarified_iff_forall_mem]
    intro g₁ g₂ hg
    exact (hg g₂).mpr rfl
  · rw [isAttributeClarified_iff_forall_mem]
    intro m₁ m₂ hm
    exact (hm m₁).mp rfl

/-- Negative witness: the constant full relation `fun (_ _ : Fin 2) ↦ True` is not clarified. -/
theorem not_isClarified_fin2_const : ¬ IsClarified (fun (_ _ : Fin 2) ↦ True) := by
  intro h
  have h01 : (0 : Fin 2) = 1 := by
    refine (isObjectClarified_iff_forall_mem _).mp h.1 0 1 (fun _ ↦ Iff.rfl)
  exact absurd h01 (by decide)

end Witnesses

end Concept
