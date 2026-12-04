module

public import PaperLib.Order.BooleanAlgebra.ContactAlgebra.Basic
public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Topology.Connected.Basic

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Topological Regular Closed Contact Algebras and Internal Connectedness

This module equips the complete Boolean algebra `TopologicalSpace.RegularCloseds X`
($\mathrm{RC}(X)$) of regular closed subsets of an arbitrary topological space $X$ with its
canonical **topological contact relation** `PaperLib.TopologicalSpace.RegularCloseds.contact`
($U \mathbin{\mathsf{C}}_X V \iff U \cap V \neq \emptyset$) and develops **internal connectedness**
(`PaperLib.TopologicalSpace.RegularCloseds.IsInternallyConnected`, meaning
`IsConnected (interior U)`), together with the full equivalence suite relating BCA connectedness,
topological connectedness, overlap contact, atoms, contact isomorphisms, and homeomorphism
functoriality.

## Main declarations

- `PaperLib.TopologicalSpace.RegularCloseds.contact`,
  `PaperLib.TopologicalSpace.RegularCloseds.contact_iff`,
  `PaperLib.TopologicalSpace.RegularCloseds.contact_of_mem`,
  `PaperLib.TopologicalSpace.RegularCloseds.isContactRelation_contact`,
  `PaperLib.TopologicalSpace.RegularCloseds.instIsContactRelationContact`,
  `PaperLib.TopologicalSpace.RegularCloseds.isMaxContact_of_exists_mem`,
  `PaperLib.TopologicalSpace.RegularCloseds.instFinite`:
  canonical topological contact relation on `RegularCloseds X`, `(C0)`–`(C4)` verification,
  focal-point criterion for maximal contact, and finiteness transfer.
- `PaperLib.TopologicalSpace.RegularCloseds.ofClopen`,
  `PaperLib.TopologicalSpace.RegularCloseds.coe_ofClopen`,
  `PaperLib.TopologicalSpace.RegularCloseds.ofClopen_compl`:
  canonical embedding of clopen subsets into `RegularCloseds X`.
- `PaperLib.TopologicalSpace.RegularCloseds.IsInternallyConnected`,
  `PaperLib.TopologicalSpace.RegularCloseds.isInternallyConnected_iff`,
  `PaperLib.TopologicalSpace.RegularCloseds.isInternallyConnected_top_iff`,
  `PaperLib.TopologicalSpace.RegularCloseds.IsInternallyConnected.isConnected_coe`,
  `PaperLib.TopologicalSpace.RegularCloseds.IsInternallyConnected.isBCAConnected`:
  internal connectedness $c^{\circ}(U)$ and its relation to `ConnectedSpace X`, `IsConnected`, and
  `PaperLib.BooleanContactAlgebra.IsBCAConnected`.
- `PaperLib.TopologicalSpace.RegularCloseds.isBCAConnected_iff_isPreconnected`,
  `PaperLib.TopologicalSpace.RegularCloseds.isBCAConnected_iff_isConnected`,
  `PaperLib.TopologicalSpace.RegularCloseds.satisfiesConnectednessAxiom_iff_preconnectedSpace`,
  `PaperLib.TopologicalSpace.RegularCloseds.satisfiesConnectednessAxiom_iff_connectedSpace`:
  topological characterization of contact-connectedness and the connectedness axiom.
- `PaperLib.TopologicalSpace.RegularCloseds.isOverlapContact_iff_forall_isClopen`,
  `PaperLib.TopologicalSpace.RegularCloseds.isOverlapContact_of_discreteTopology`,
  `PaperLib.TopologicalSpace.RegularCloseds.IsOverlapContact.interior_eq_coe`,
  `PaperLib.TopologicalSpace.RegularCloseds.IsInternallyConnected.of_isAtom`,
  `PaperLib.TopologicalSpace.RegularCloseds.exists_disjoint_split_of_not_isInternallyConnected`,
  `PaperLib.TopologicalSpace.RegularCloseds.isInternallyConnected_iff_isAtom_of_isOverlapContact`,
  and (in `PaperLib.TopologicalSpace.RegularCloseds`)
  `exists_noncontact_split_top_of_not_isInternallyConnected`,
  `ContactIso.isInternallyConnected_iff_of_isOverlapContact_left`,
  `ContactIso.isInternallyConnected_iff_of_isOverlapContact_right`:
  overlap-contact characterization via clopen regular closed sets, splitting theorems, atom
  characterization of internal connectedness under overlap contact, and contact-isomorphism
  invariance.
- `PaperLib.Homeomorph.regularClosedsContactIso`,
  `PaperLib.TopologicalSpace.RegularCloseds.coe_regularClosedsContactIso_apply`,
  `PaperLib.TopologicalSpace.RegularCloseds.coe_regularClosedsContactIso_symm_apply`,
  `PaperLib.TopologicalSpace.RegularCloseds.isInternallyConnected_regularClosedsContactIso_iff`:
  homeomorphism-induced contact isomorphism preserving internal connectedness.
- Concrete examples on `ℝ`:
  `PaperLib.TopologicalSpace.RegularCloseds.isInternallyConnected_Icc`,
  `PaperLib.TopologicalSpace.RegularCloseds.isInternallyConnected_Icc_zero_one`,
  `PaperLib.TopologicalSpace.RegularCloseds.isRegularClosed_Icc_zero_one_union_two_three`,
  `PaperLib.TopologicalSpace.RegularCloseds.isRegularClosed_Icc_union_not_isInternallyConnected`,
  `PaperLib.TopologicalSpace.RegularCloseds.overlapContact_lt_contact_lt_maxContact_real`.
-/

public section

namespace PaperLib.TopologicalSpace.RegularCloseds

open PaperLib.BooleanContactAlgebra Set
open _root_.TopologicalSpace _root_.TopologicalSpace.RegularCloseds

/-! ### Topological contact relation on `RegularCloseds X` -/

section Contact

/-- The canonical **topological contact relation** on `RegularCloseds X`: two regular closed
subsets `U` and `V` are in contact if and only if their underlying carrier sets intersect
nonemptily (`(U : Set X) ∩ V` is nonempty). -/
@[expose] def contact (X : Type*) [TopologicalSpace X] (U V : RegularCloseds X) : Prop :=
  ((U : Set X) ∩ V).Nonempty

/-- Definitional equality for `PaperLib.TopologicalSpace.RegularCloseds.contact`. -/
lemma contact_def (X : Type*) [TopologicalSpace X] (U V : RegularCloseds X) :
    contact X U V = ((U : Set X) ∩ V).Nonempty := rfl

/-- Characterization of `contact X U V` as `((U : Set X) ∩ V).Nonempty`. -/
@[simp, grind =] theorem contact_iff {X : Type*} [TopologicalSpace X] {U V : RegularCloseds X} :
    contact X U V ↔ ((U : Set X) ∩ V).Nonempty := Iff.rfl

/-- Witnessing a shared point `x ∈ U` and `x ∈ V` establishes `contact X U V`. -/
theorem contact_of_mem {X : Type*} [TopologicalSpace X] {U V : RegularCloseds X} {x : X}
    (hxU : x ∈ U) (hxV : x ∈ V) : contact X U V :=
  ⟨x, hxU, hxV⟩

/-- The topological contact relation `contact X` satisfies the BCA axioms `(C0)`–`(C4)`. -/
theorem isContactRelation_contact (X : Type*) [TopologicalSpace X] :
    IsContactRelation (contact X) where
  contact_bot_left U := by simp [contact_iff]
  contact_self_of_ne_bot {U} hU := by
    obtain ⟨x, hx⟩ := coe_nonempty.mpr hU
    exact contact_of_mem hx hx
  contact_symm {U V} h := by
    obtain ⟨x, hxU, hxV⟩ := contact_iff.mp h
    exact contact_of_mem hxV hxU
  contact_mono_right {U V W} h hVW := by
    obtain ⟨x, hxU, hxV⟩ := contact_iff.mp h
    exact contact_of_mem hxU (SetLike.coe_subset_coe.mpr hVW hxV)
  contact_sup_right {U V W} h := by
    rw [contact_iff, coe_sup, inter_union_distrib_left, union_nonempty] at h
    exact h

/-- Global `IsContactRelation` instance for `contact X` on `RegularCloseds X`. -/
instance instIsContactRelationContact (X : Type*) [TopologicalSpace X] :
    IsContactRelation (contact X) := isContactRelation_contact X

/-- If some point `b : X` belongs to every nonzero regular closed subset of `X`, then
`contact X` coincides with the maximal contact relation on `RegularCloseds X`. -/
theorem isMaxContact_of_exists_mem {X : Type*} [TopologicalSpace X]
    (h : ∃ b : X, ∀ U : RegularCloseds X, U ≠ ⊥ → b ∈ U) :
    IsMaxContact (contact X) := by
  obtain ⟨b, hb⟩ := h
  rw [isMaxContact_iff]
  intro U V
  exact ⟨fun hUV ↦ ne_bot_of_contact hUV, fun ⟨hU, hV⟩ ↦ contact_of_mem (hb U hU) (hb V hV)⟩

/-- On a finite topological space `X`, `RegularCloseds X` is finite. -/
instance instFinite {X : Type*} [TopologicalSpace X] [Finite X] :
    Finite (RegularCloseds X) :=
  Finite.of_injective _ SetLike.coe_injective

end Contact

/-! ### Lifting clopen subsets into `RegularCloseds X` -/

section Clopen

variable {X : Type*} [TopologicalSpace X]

/-- Lift a clopen subset `s : Set X` to an element of `RegularCloseds X`. -/
@[expose] def ofClopen {s : Set X} (hs : IsClopen s) : RegularCloseds X :=
  ⟨s, IsClopen.isRegularClosed hs⟩

/-- Definitional equality for `PaperLib.TopologicalSpace.RegularCloseds.ofClopen`. -/
lemma ofClopen_def {s : Set X} (hs : IsClopen s) :
    ofClopen hs = ⟨s, IsClopen.isRegularClosed hs⟩ := rfl

/-- Underlying carrier set of `ofClopen hs` is `s`. -/
@[simp, grind =] lemma coe_ofClopen {s : Set X} (hs : IsClopen s) :
    (ofClopen hs : Set X) = s := rfl

/-- Complementing a clopen subset commutes with `ofClopen`. -/
lemma ofClopen_compl {s : Set X} (hs : IsClopen s) :
    ofClopen hs.compl = (ofClopen hs)ᶜ := by
  ext x
  rw [coe_ofClopen, coe_compl, coe_ofClopen, hs.compl.isClosed.closure_eq]

end Clopen

/-! ### Internal connectedness of regular closed subsets -/

section InternalConnectedness

variable {X : Type*} [TopologicalSpace X]

/-- A regular closed subset `U : RegularCloseds X` is **internally connected** if its
topological interior `interior (U : Set X)` is a connected subset of `X`. -/
@[expose] def IsInternallyConnected (U : RegularCloseds X) : Prop :=
  IsConnected (interior (U : Set X))

/-- Definitional equality for `PaperLib.TopologicalSpace.RegularCloseds.IsInternallyConnected`. -/
lemma isInternallyConnected_def (U : RegularCloseds X) :
    IsInternallyConnected U = IsConnected (interior (U : Set X)) := rfl

/-- Characterization of `IsInternallyConnected U` as `IsConnected (interior (U : Set X))`. -/
@[simp, grind =] theorem isInternallyConnected_iff {U : RegularCloseds X} :
    IsInternallyConnected U ↔ IsConnected (interior (U : Set X)) := Iff.rfl

/-- An internally connected regular closed set has preconnected interior. -/
theorem IsInternallyConnected.isPreconnected {U : RegularCloseds X}
    (h : IsInternallyConnected U) : IsPreconnected (interior (U : Set X)) :=
  (isInternallyConnected_iff.mp h).isPreconnected

/-- An internally connected regular closed set has nonempty interior. -/
theorem IsInternallyConnected.nonempty_interior {U : RegularCloseds X}
    (h : IsInternallyConnected U) : (interior (U : Set X)).Nonempty :=
  (isInternallyConnected_iff.mp h).nonempty

/-- An internally connected regular closed set is nonzero (`U ≠ ⊥`). -/
theorem IsInternallyConnected.ne_bot {U : RegularCloseds X}
    (h : IsInternallyConnected U) : U ≠ ⊥ :=
  coe_nonempty.mp (h.nonempty_interior.mono interior_subset)

/-- `⊥` is never internally connected. -/
theorem not_isInternallyConnected_bot : ¬ IsInternallyConnected (⊥ : RegularCloseds X) :=
  fun h ↦ h.ne_bot rfl

/-- `⊤ : RegularCloseds X` is internally connected if and only if `X` is a connected space. -/
@[grind =] theorem isInternallyConnected_top_iff :
    IsInternallyConnected (⊤ : RegularCloseds X) ↔ ConnectedSpace X := by
  rw [isInternallyConnected_iff, coe_top, interior_univ, connectedSpace_iff_univ]

/-- Every internally connected regular closed subset `U` has connected carrier `(U : Set X)`. -/
theorem IsInternallyConnected.isConnected_coe {U : RegularCloseds X}
    (h : IsInternallyConnected U) : IsConnected (U : Set X) :=
  U.isRegularClosed ▸ (isInternallyConnected_iff.mp h).closure

end InternalConnectedness

/-! ### Main structural properties of `(RegularCloseds X, contact X)` -/

section Properties

private lemma interior_nonempty_of_ne_bot {X : Type*} [TopologicalSpace X]
    {U : RegularCloseds X} (hU : U ≠ ⊥) : (interior (U : Set X)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  apply hU
  exact coe_eq_empty.mp (U.isRegularClosed.symm.trans (by rw [h, closure_empty]))

private lemma isRegularClosed_inter_of_subset_disjoint_closed {X : Type*} [TopologicalSpace X]
    {U : RegularCloseds X} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hsub : (U : Set X) ⊆ A ∪ B) (hdisj : (U : Set X) ∩ (A ∩ B) = ∅) :
    IsRegularClosed ((U : Set X) ∩ A) := by
  rw [isRegularClosed_iff_subset_closure_interior (U.isClosed.inter hA)]
  intro x ⟨hxU, hxA⟩
  have hxB : x ∉ B := fun h ↦ by
    have hx0 : x ∈ (U : Set X) ∩ (A ∩ B) := ⟨hxU, hxA, h⟩
    rw [hdisj] at hx0
    exact hx0
  rw [mem_closure_iff]
  intro O hO hxO
  have hxcl : x ∈ closure (interior (U : Set X)) := by rwa [U.isRegularClosed]
  obtain ⟨y, ⟨hyO, hyB⟩, hyInt⟩ :=
    mem_closure_iff.mp hxcl (O ∩ Bᶜ) (hO.inter hB.isOpen_compl) ⟨hxO, hxB⟩
  have hyInt_sub : interior (U : Set X) ∩ Bᶜ ⊆ (U : Set X) ∩ A := by
    intro z ⟨hzInt, hzB⟩
    have hzU : z ∈ (U : Set X) := interior_subset hzInt
    exact ⟨hzU, (hsub hzU).resolve_right hzB⟩
  exact ⟨y, hyO, interior_maximal hyInt_sub (isOpen_interior.inter hB.isOpen_compl) ⟨hyInt, hyB⟩⟩

/-- An element `U : RegularCloseds X` is contact-connected in `(RegularCloseds X, contact X)`
if and only if `(U : Set X)` is a preconnected subset of `X`. -/
theorem isBCAConnected_iff_isPreconnected {X : Type*} [TopologicalSpace X]
    {U : RegularCloseds X} :
    IsBCAConnected (contact X) U ↔ IsPreconnected (U : Set X) := by
  rw [isBCAConnected_iff, isPreconnected_iff_subset_of_disjoint_closed]
  constructor
  · intro hU A B hA hB hsub hdisj
    have hVA : IsRegularClosed ((U : Set X) ∩ A) :=
      isRegularClosed_inter_of_subset_disjoint_closed hA hB hsub hdisj
    have hWB : IsRegularClosed ((U : Set X) ∩ B) :=
      isRegularClosed_inter_of_subset_disjoint_closed hB hA (hsub.trans (union_comm A B).subset)
        (by rwa [inter_comm B A])
    let V : RegularCloseds X := ⟨(U : Set X) ∩ A, hVA⟩
    let W : RegularCloseds X := ⟨(U : Set X) ∩ B, hWB⟩
    have hsup : U = V ⊔ W := by
      ext x
      simp only [coe_sup, mem_union]
      exact ⟨fun hx ↦ (hsub hx).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hnc : ¬ contact X V W := by
      rw [contact_iff, not_nonempty_iff_eq_empty]
      change ((U : Set X) ∩ A) ∩ ((U : Set X) ∩ B) = ∅
      rw [← hdisj]
      ext x
      simp only [mem_inter_iff]
      tauto
    by_cases hVbot : V = ⊥
    · refine Or.inr fun x hx ↦ (hsub hx).resolve_left fun hxA ↦ ?_
      have hxV : x ∈ (V : Set X) := ⟨hx, hxA⟩
      rw [hVbot, coe_bot] at hxV
      exact hxV
    · by_cases hWbot : W = ⊥
      · refine Or.inl fun x hx ↦ (hsub hx).resolve_right fun hxB ↦ ?_
        have hxW : x ∈ (W : Set X) := ⟨hx, hxB⟩
        rw [hWbot, coe_bot] at hxW
        exact hxW
      · exact (hnc (hU V W hsup hVbot hWbot)).elim
  · intro hU V W hVW hVbot hWbot
    rw [contact_iff, nonempty_iff_ne_empty]
    intro hVW_empty
    have hsub : (U : Set X) ⊆ (V : Set X) ∪ W := by
      rw [hVW, coe_sup]
    have hdisj : (U : Set X) ∩ ((V : Set X) ∩ W) = ∅ := by
      rw [hVW_empty, inter_empty]
    rcases hU (V : Set X) (W : Set X) V.isClosed W.isClosed hsub hdisj with hUV | hUW
    · apply hWbot
      rw [← coe_eq_empty]
      apply eq_empty_of_subset_empty
      rw [← hVW_empty]
      intro x hxW
      have hxU : x ∈ (U : Set X) := by
        rw [hVW, coe_sup]
        exact Or.inr hxW
      exact ⟨hUV hxU, hxW⟩
    · apply hVbot
      rw [← coe_eq_empty]
      apply eq_empty_of_subset_empty
      rw [← hVW_empty]
      intro x hxV
      have hxU : x ∈ (U : Set X) := by
        rw [hVW, coe_sup]
        exact Or.inl hxV
      exact ⟨hxV, hUW hxU⟩

/-- A nonzero regular closed subset `U ≠ ⊥` is contact-connected in `(RegularCloseds X, contact X)`
if and only if `(U : Set X)` is a connected subset of `X`. -/
theorem isBCAConnected_iff_isConnected {X : Type*} [TopologicalSpace X]
    {U : RegularCloseds X} (hU : U ≠ ⊥) :
    IsBCAConnected (contact X) U ↔ IsConnected (U : Set X) :=
  isBCAConnected_iff_isPreconnected.trans
    ⟨fun h ↦ ⟨coe_nonempty.mpr hU, h⟩, IsConnected.isPreconnected⟩

/-- Every internally connected regular closed subset is contact-connected. -/
theorem IsInternallyConnected.isBCAConnected {X : Type*} [TopologicalSpace X]
    {U : RegularCloseds X} (h : IsInternallyConnected U) :
    IsBCAConnected (contact X) U :=
  isBCAConnected_iff_isPreconnected.mpr h.isConnected_coe.isPreconnected

/-- `(RegularCloseds X, contact X)` satisfies the BCA connectedness axiom if and only if `X` is a
preconnected space. -/
theorem satisfiesConnectednessAxiom_iff_preconnectedSpace {X : Type*} [TopologicalSpace X] :
    SatisfiesConnectednessAxiom (contact X) ↔ PreconnectedSpace X := by
  rw [satisfiesConnectednessAxiom_iff_isBCAConnected_top, isBCAConnected_iff_isPreconnected,
    coe_top, preconnectedSpace_iff_univ]

/-- On a nonempty topological space `X`, `(RegularCloseds X, contact X)` satisfies the BCA
connectedness axiom if and only if `X` is a connected space. -/
theorem satisfiesConnectednessAxiom_iff_connectedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    SatisfiesConnectednessAxiom (contact X) ↔ ConnectedSpace X := by
  rw [satisfiesConnectednessAxiom_iff_preconnectedSpace, connectedSpace_iff_univ,
    preconnectedSpace_iff_univ]
  exact ⟨fun h ↦ ⟨univ_nonempty, h⟩, fun h ↦ h.isPreconnected⟩

/-- `contact X` is the overlap contact relation on `RegularCloseds X` if and only if every
regular closed subset of `X` is clopen. -/
theorem isOverlapContact_iff_forall_isClopen {X : Type*} [TopologicalSpace X] :
    IsOverlapContact (contact X) ↔ ∀ U : RegularCloseds X, IsClopen (U : Set X) := by
  constructor
  · intro h U
    refine ⟨U.isClosed, isClosed_compl_iff.mp ?_⟩
    have hdisj : U ⊓ Uᶜ = ⊥ := inf_compl_eq_bot
    have hnc : ¬ contact X U Uᶜ := by
      rw [h.iff U Uᶜ]
      exact not_not.mpr hdisj
    rw [contact_iff, coe_compl, not_nonempty_iff_eq_empty] at hnc
    have hsub : closure (U : Set X)ᶜ ⊆ (U : Set X)ᶜ := fun x hx hxU ↦ by
      have hx0 : x ∈ (U : Set X) ∩ closure (U : Set X)ᶜ := ⟨hxU, hx⟩
      rw [hnc] at hx0
      exact hx0
    rw [← (hsub.antisymm subset_closure)]
    exact isClosed_closure
  · intro h
    rw [isOverlapContact_iff]
    intro U V
    refine ⟨fun hUV ↦ ?_, fun hinf ↦ contact_of_inf_ne_bot hinf⟩
    obtain ⟨x, hxU, hxV⟩ := contact_iff.mp hUV
    have hopen : IsOpen ((U : Set X) ∩ V) := (h U).isOpen.inter (h V).isOpen
    rw [← coe_nonempty, coe_inf, hopen.interior_eq]
    exact ⟨x, subset_closure ⟨hxU, hxV⟩⟩

/-- In a discrete topological space, `contact X` coincides with the overlap contact relation. -/
theorem isOverlapContact_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] :
    IsOverlapContact (contact X) :=
  isOverlapContact_iff_forall_isClopen.mpr fun U ↦ isClopen_discrete (U : Set X)

/-- When `contact X` is the overlap contact, every regular closed subset equals its interior. -/
theorem IsOverlapContact.interior_eq_coe {X : Type*} [TopologicalSpace X]
    [IsOverlapContact (contact X)] (U : RegularCloseds X) :
    interior (U : Set X) = U :=
  (isOverlapContact_iff_forall_isClopen.mp ‹_› U).isOpen.interior_eq

/-- Every atom of `RegularCloseds X` is internally connected. -/
theorem IsInternallyConnected.of_isAtom {X : Type*} [TopologicalSpace X]
    {A : RegularCloseds X} (hA : IsAtom A) :
    IsInternallyConnected A := by
  rw [isInternallyConnected_iff]
  refine ⟨interior_nonempty_of_ne_bot hA.ne_bot, fun O₁ O₂ hO₁ hO₂ _ hne₁ hne₂ ↦ ?_⟩
  let V : RegularCloseds X := ofClosureInterior (interior (A : Set X) ∩ O₁)
  have hVcoe : (V : Set X) = closure (interior (A : Set X) ∩ O₁) := by
    rw [coe_ofClosureInterior, (isOpen_interior.inter hO₁).interior_eq]
  have hVne : V ≠ ⊥ := coe_nonempty.mp (hne₁.mono (by rw [hVcoe]; exact subset_closure))
  have hVA : V ≤ A := by
    change (V : Set X) ⊆ A
    rw [hVcoe]
    exact closure_minimal (inter_subset_left.trans interior_subset) A.isClosed
  have hVeq : V = A := (hA.le_iff_eq hVne).mp hVA
  obtain ⟨x, hxA, hxO₂⟩ := hne₂
  have hxcl : x ∈ closure (interior (A : Set X) ∩ O₁) := by
    rw [← hVcoe, hVeq]
    exact interior_subset hxA
  obtain ⟨y, ⟨hyA, hyO₂⟩, hyA', hyO₁⟩ :=
    mem_closure_iff.mp hxcl (interior (A : Set X) ∩ O₂) (isOpen_interior.inter hO₂) ⟨hxA, hxO₂⟩
  exact ⟨y, hyA, hyO₁, hyO₂⟩

/-- If `U ≠ ⊥` is not internally connected, then `U` splits as a binary join `V ⊔ W = U` of two
nonzero disjoint regular closed subsets `V, W : RegularCloseds X`. -/
theorem exists_disjoint_split_of_not_isInternallyConnected {X : Type*} [TopologicalSpace X]
    {U : RegularCloseds X} (hU : U ≠ ⊥) (hnot : ¬ IsInternallyConnected U) :
    ∃ V W : RegularCloseds X, V ≠ ⊥ ∧ W ≠ ⊥ ∧ Disjoint V W ∧ V ⊔ W = U := by
  have hne : (interior (U : Set X)).Nonempty := interior_nonempty_of_ne_bot hU
  have hnp : ¬ IsPreconnected (interior (U : Set X)) :=
    fun hp ↦ hnot (isInternallyConnected_iff.mpr ⟨hne, hp⟩)
  unfold IsPreconnected at hnp
  push Not at hnp
  obtain ⟨O₁, O₂, hO₁, hO₂, hcov, hne₁, hne₂, hdisj⟩ := hnp
  let V : RegularCloseds X := ofClosureInterior (interior (U : Set X) ∩ O₁)
  let W : RegularCloseds X := ofClosureInterior (interior (U : Set X) ∩ O₂)
  have hVcoe : (V : Set X) = closure (interior (U : Set X) ∩ O₁) := by
    rw [coe_ofClosureInterior, (isOpen_interior.inter hO₁).interior_eq]
  have hWcoe : (W : Set X) = closure (interior (U : Set X) ∩ O₂) := by
    rw [coe_ofClosureInterior, (isOpen_interior.inter hO₂).interior_eq]
  have hVne : V ≠ ⊥ := coe_nonempty.mp (hne₁.mono (by rw [hVcoe]; exact subset_closure))
  have hWne : W ≠ ⊥ := coe_nonempty.mp (hne₂.mono (by rw [hWcoe]; exact subset_closure))
  have hsup : V ⊔ W = U := by
    ext x
    rw [coe_sup, hVcoe, hWcoe, ← closure_union, ← inter_union_distrib_left,
      inter_eq_left.mpr hcov, U.isRegularClosed]
  have hVWdisj : Disjoint V W := by
    rw [disjoint_iff, ← coe_eq_empty, coe_inf]
    suffices hint : interior ((V : Set X) ∩ W) = ∅ by rw [hint, closure_empty]
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hx_open : x ∈ interior ((V : Set X) ∩ W) := hx
    have hG_sub_V : interior ((V : Set X) ∩ W) ⊆ (V : Set X) :=
      interior_subset.trans inter_subset_left
    have hG_sub_W : interior ((V : Set X) ∩ W) ⊆ (W : Set X) :=
      interior_subset.trans inter_subset_right
    have hxV : x ∈ closure (interior (U : Set X) ∩ O₁) := by
      rw [← hVcoe]
      exact hG_sub_V hx_open
    obtain ⟨y, hyG, hyInt, hyO₁⟩ :=
      mem_closure_iff.mp hxV (interior ((V : Set X) ∩ W)) isOpen_interior hx_open
    have hyW : y ∈ closure (interior (U : Set X) ∩ O₂) := by
      rw [← hWcoe]
      exact hG_sub_W hyG
    obtain ⟨z, ⟨hzInt, hzO₁⟩, _, hzO₂⟩ :=
      mem_closure_iff.mp hyW (interior (U : Set X) ∩ O₁) (isOpen_interior.inter hO₁)
        ⟨hyInt, hyO₁⟩
    have hz : z ∈ interior (U : Set X) ∩ (O₁ ∩ O₂) := ⟨hzInt, hzO₁, hzO₂⟩
    rw [hdisj] at hz
    exact hz
  exact ⟨V, W, hVne, hWne, hVWdisj, hsup⟩

/-- On a nonempty space `X`, if `⊤ : RegularCloseds X` is not internally connected, then `⊤`
splits as `V ⊔ W = ⊤` with `V ≠ ⊥`, `W ≠ ⊥`, and `¬ contact X V W`. -/
theorem exists_noncontact_split_top_of_not_isInternallyConnected {X : Type*} [TopologicalSpace X]
    [Nonempty X] (hnot : ¬ IsInternallyConnected (⊤ : RegularCloseds X)) :
    ∃ V W : RegularCloseds X, V ≠ ⊥ ∧ W ≠ ⊥ ∧ ¬ contact X V W ∧ V ⊔ W = ⊤ := by
  have hns : ¬ SatisfiesConnectednessAxiom (contact X) := by
    rw [satisfiesConnectednessAxiom_iff_connectedSpace, ← isInternallyConnected_top_iff (X := X)]
    exact hnot
  rw [satisfiesConnectednessAxiom_iff] at hns
  push Not at hns
  obtain ⟨V, hVbot, hVtop, hnc⟩ := hns
  exact ⟨V, Vᶜ, hVbot, compl_eq_bot.not.mpr hVtop, hnc, sup_compl_eq_top⟩

/-- When `contact X` is the overlap contact relation, a nonzero regular closed subset `U ≠ ⊥` is
internally connected if and only if `U` is an atom of `RegularCloseds X`. -/
theorem isInternallyConnected_iff_isAtom_of_isOverlapContact {X : Type*} [TopologicalSpace X]
    [IsOverlapContact (contact X)] {U : RegularCloseds X} (hU : U ≠ ⊥) :
    IsInternallyConnected U ↔ IsAtom U := by
  refine ⟨fun hconn ↦ ⟨hU, fun V hVU ↦ ?_⟩, IsInternallyConnected.of_isAtom⟩
  by_contra hVbot
  have hsup : U = V ⊔ (U \ V) := (sup_sdiff_cancel_right hVU.le).symm
  have hsdiff_ne : U \ V ≠ ⊥ := fun h ↦ hVU.not_ge (sdiff_eq_bot_iff.mp h)
  have hc : contact X V (U \ V) := hconn.isBCAConnected V (U \ V) hsup hVbot hsdiff_ne
  rw [IsOverlapContact.iff (C := contact X) V (U \ V)] at hc
  exact hc inf_sdiff_self_right

private theorem isInternallyConnected_iff_of_isOverlapContact_both {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    [IsOverlapContact (contact X₁)] [IsOverlapContact (contact X₂)]
    (e : ContactIso (contact X₁) (contact X₂)) (U : RegularCloseds X₁) :
    IsInternallyConnected (e U) ↔ IsInternallyConnected U := by
  by_cases hU : U = ⊥
  · subst hU
    rw [e.map_bot]
    exact iff_of_false not_isInternallyConnected_bot not_isInternallyConnected_bot
  · have heU : e U ≠ ⊥ := fun h ↦ hU (EquivLike.injective e (h.trans e.map_bot.symm))
    rw [isInternallyConnected_iff_isAtom_of_isOverlapContact heU,
      isInternallyConnected_iff_isAtom_of_isOverlapContact hU]
    exact e.toOrderIso.isAtom_iff U

/-- A contact isomorphism preserves internal connectedness whenever the source space has overlap
contact. -/
theorem ContactIso.isInternallyConnected_iff_of_isOverlapContact_left {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [IsOverlapContact (contact X₁)]
    (e : ContactIso (contact X₁) (contact X₂)) (U : RegularCloseds X₁) :
    IsInternallyConnected (e U) ↔ IsInternallyConnected U := by
  have : IsOverlapContact (contact X₂) := e.isOverlapContact_iff.mpr ‹_›
  exact isInternallyConnected_iff_of_isOverlapContact_both e U

/-- A contact isomorphism preserves internal connectedness whenever the target space has overlap
contact. -/
theorem ContactIso.isInternallyConnected_iff_of_isOverlapContact_right {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [IsOverlapContact (contact X₂)]
    (e : ContactIso (contact X₁) (contact X₂)) (U : RegularCloseds X₁) :
    IsInternallyConnected (e U) ↔ IsInternallyConnected U := by
  have : IsOverlapContact (contact X₁) := e.isOverlapContact_iff.mp ‹_›
  exact isInternallyConnected_iff_of_isOverlapContact_both e U

end Properties

end PaperLib.TopologicalSpace.RegularCloseds

/-! ### Homeomorphism functoriality -/

namespace PaperLib.Homeomorph

open PaperLib.BooleanContactAlgebra PaperLib.TopologicalSpace.RegularCloseds Set
open _root_.TopologicalSpace _root_.TopologicalSpace.RegularCloseds

/-- Every homeomorphism `h : X₁ ≃ₜ X₂` induces a contact isomorphism
`(RegularCloseds X₁, contact X₁) ≃ (RegularCloseds X₂, contact X₂)` via direct image
`U ↦ h '' U`. -/
@[expose] def regularClosedsContactIso {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (h : X₁ ≃ₜ X₂) :
    ContactIso (contact X₁) (contact X₂) where
  toFun U := ⟨h '' (U : Set X₁), (isRegularClosed_image_iff h).mpr U.isRegularClosed⟩
  invFun V := ⟨h.symm '' (V : Set X₂), (isRegularClosed_image_iff h.symm).mpr V.isRegularClosed⟩
  left_inv U := by
    ext x
    simp
  right_inv V := by
    ext y
    simp
  map_rel_iff' {U V} := by
    change h '' (U : Set X₁) ⊆ h '' (V : Set X₁) ↔ (U : Set X₁) ⊆ V
    exact image_subset_image_iff h.injective
  map_contact_iff' {U V} := by
    rw [contact_iff, contact_iff]
    change ((h '' (U : Set X₁)) ∩ (h '' (V : Set X₁))).Nonempty ↔ ((U : Set X₁) ∩ V).Nonempty
    rw [← image_inter h.injective, image_nonempty]

/-- Definitional equality for the underlying map of
`PaperLib.Homeomorph.regularClosedsContactIso`. -/
lemma regularClosedsContactIso_def {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (h : X₁ ≃ₜ X₂) :
    (regularClosedsContactIso h : RegularCloseds X₁ → RegularCloseds X₂) =
      fun U ↦ ⟨h '' (U : Set X₁), (isRegularClosed_image_iff h).mpr U.isRegularClosed⟩ := rfl

end PaperLib.Homeomorph

namespace PaperLib.TopologicalSpace.RegularCloseds

open PaperLib.BooleanContactAlgebra PaperLib.Homeomorph Set
open _root_.TopologicalSpace _root_.TopologicalSpace.RegularCloseds

section Homeomorph

/-- Underlying carrier of `regularClosedsContactIso h U` is `h '' (U : Set X₁)`. -/
@[simp, grind =] theorem coe_regularClosedsContactIso_apply {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (h : X₁ ≃ₜ X₂) (U : RegularCloseds X₁) :
    ((regularClosedsContactIso h U : RegularCloseds X₂) : Set X₂) = h '' (U : Set X₁) := rfl

/-- Underlying carrier of `(regularClosedsContactIso h).symm V` is `h.symm '' (V : Set X₂)`. -/
@[simp, grind =] theorem coe_regularClosedsContactIso_symm_apply {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (h : X₁ ≃ₜ X₂) (V : RegularCloseds X₂) :
    (((regularClosedsContactIso h).symm V : RegularCloseds X₁) : Set X₁) =
      h.symm '' (V : Set X₂) :=
  rfl

/-- Any homeomorphism preserves and reflects internal connectedness under
`PaperLib.Homeomorph.regularClosedsContactIso`. -/
@[grind =] theorem isInternallyConnected_regularClosedsContactIso_iff {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] (h : X₁ ≃ₜ X₂) (U : RegularCloseds X₁) :
    IsInternallyConnected (regularClosedsContactIso h U) ↔ IsInternallyConnected U := by
  rw [isInternallyConnected_iff, isInternallyConnected_iff, coe_regularClosedsContactIso_apply,
    ← h.image_interior]
  exact ⟨fun hs ↦ ⟨image_nonempty.mp hs.nonempty,
    h.isInducing.isPreconnected_image.mp hs.isPreconnected⟩,
    fun hs ↦ hs.image h h.continuous.continuousOn⟩

end Homeomorph

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Every nondegenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) is internally connected in
`RegularCloseds ℝ`. -/
theorem isInternallyConnected_Icc {a b : ℝ} (hab : a < b) :
    IsInternallyConnected (⟨Set.Icc a b, isRegularClosed_Icc hab⟩ : RegularCloseds ℝ) := by
  rw [isInternallyConnected_iff, coe_mk, interior_Icc]
  exact isConnected_Ioo hab

/-- The unit interval `[0, 1] ⊆ ℝ` is internally connected in `RegularCloseds ℝ`. -/
theorem isInternallyConnected_Icc_zero_one :
    IsInternallyConnected (⟨Set.Icc (0 : ℝ) 1, isRegularClosed_Icc_zero_one⟩ : RegularCloseds ℝ) :=
  isInternallyConnected_Icc zero_lt_one

/-- On `ℝ`, the disjoint union `[0, 1] ∪ [2, 3]` is regular closed. -/
theorem isRegularClosed_Icc_zero_one_union_two_three :
    IsRegularClosed (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) :=
  isRegularClosed_Icc_zero_one.union (isRegularClosed_Icc (by norm_num))

/-- On `ℝ`, `[0, 1] ∪ [2, 3]` is regular closed yet fails to be internally connected. -/
theorem isRegularClosed_Icc_union_not_isInternallyConnected :
    IsRegularClosed (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) ∧
      ¬ IsInternallyConnected (⟨Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3,
          isRegularClosed_Icc_zero_one_union_two_three⟩ :
        RegularCloseds ℝ) := by
  refine ⟨isRegularClosed_Icc_zero_one_union_two_three, fun h ↦ ?_⟩
  have hpre : IsPreconnected (interior (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3)) :=
    h.isPreconnected
  have hsub : interior (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) ⊆ Iio (3 / 2 : ℝ) ∪ Ioi (3 / 2 : ℝ) := by
    intro x hx
    rcases interior_subset hx with hx1 | hx2
    · exact Or.inl (lt_of_le_of_lt hx1.2 (by norm_num))
    · exact Or.inr (lt_of_lt_of_le (by norm_num) hx2.1)
  have hne1 : (interior (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) ∩ Iio (3 / 2 : ℝ)).Nonempty := by
    refine ⟨1 / 2, ?_, by norm_num⟩
    exact interior_mono subset_union_left (by rw [interior_Icc]; constructor <;> norm_num)
  have hne2 : (interior (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) ∩ Ioi (3 / 2 : ℝ)).Nonempty := by
    refine ⟨5 / 2, ?_, by norm_num⟩
    exact interior_mono subset_union_right (by rw [interior_Icc]; constructor <;> norm_num)
  obtain ⟨z, _, hz1, hz2⟩ := hpre (Iio (3 / 2 : ℝ)) (Ioi (3 / 2 : ℝ)) isOpen_Iio isOpen_Ioi
    hsub hne1 hne2
  exact (lt_asymm hz1 hz2).elim

/-- On `ℝ`, the canonical topological contact relation lies strictly between the overlap and
maximal contact relations (`overlapContact < contact ℝ < maxContact`), separated explicitly by
`[0, 1]`, `[1, 2]`, and `[3, 4]`. -/
theorem overlapContact_lt_contact_lt_maxContact_real :
    overlapContact (RegularCloseds ℝ) < contact ℝ ∧
      contact ℝ < maxContact (RegularCloseds ℝ) ∧
      ∃ U V W : RegularCloseds ℝ,
        (U : Set ℝ) = Set.Icc 0 1 ∧ (V : Set ℝ) = Set.Icc 1 2 ∧ (W : Set ℝ) = Set.Icc 3 4 ∧
        contact ℝ U V ∧ ¬ overlapContact (RegularCloseds ℝ) U V ∧
        maxContact (RegularCloseds ℝ) U W ∧ ¬ contact ℝ U W := by
  let U : RegularCloseds ℝ := ⟨Set.Icc 0 1, isRegularClosed_Icc_zero_one⟩
  let V : RegularCloseds ℝ := ⟨Set.Icc 1 2, isRegularClosed_Icc one_lt_two⟩
  let W : RegularCloseds ℝ := ⟨Set.Icc 3 4, isRegularClosed_Icc (by norm_num)⟩
  have hUV_c : contact ℝ U V :=
    contact_of_mem (x := (1 : ℝ)) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 1 2 by norm_num)
  have hUV_no : ¬ overlapContact (RegularCloseds ℝ) U V := by
    rw [overlapContact_iff, not_not]
    exact inf_Icc_zero_one_Icc_one_two.2
  have hU_ne : U ≠ ⊥ := coe_nonempty.mp ⟨0, show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num⟩
  have hW_ne : W ≠ ⊥ := coe_nonempty.mp ⟨3, show (3 : ℝ) ∈ Set.Icc 3 4 by norm_num⟩
  have hUW_max : maxContact (RegularCloseds ℝ) U W := maxContact_iff.mpr ⟨hU_ne, hW_ne⟩
  have hUW_nc : ¬ contact ℝ U W := by
    rw [contact_iff]
    rintro ⟨x, hxU, hxW⟩
    change x ∈ Set.Icc (0 : ℝ) 1 at hxU
    change x ∈ Set.Icc (3 : ℝ) 4 at hxW
    linarith [hxU.2, hxW.1]
  refine ⟨lt_of_le_not_ge overlapContact_le fun hle ↦ hUV_no (hle U V hUV_c),
    lt_of_le_not_ge le_maxContact fun hle ↦ hUW_nc (hle U W hUW_max),
    U, V, W, rfl, rfl, rfl, hUV_c, hUV_no, hUW_max, hUW_nc⟩

private theorem bool_overlapContact_not_connectedSpace_and_witnesses :
    IsOverlapContact (contact Bool) ∧ ¬ ConnectedSpace Bool ∧
      IsInternallyConnected (ofClopen (isClopen_discrete ({true} : Set Bool))) ∧
      ¬ IsInternallyConnected (⊤ : RegularCloseds Bool) := by
  have hover : IsOverlapContact (contact Bool) := isOverlapContact_of_discreteTopology
  let T : RegularCloseds Bool := ofClopen (isClopen_discrete ({true} : Set Bool))
  have hT_ne_bot : T ≠ ⊥ := coe_nonempty.mp ⟨true, rfl⟩
  have hT_ne_top : T ≠ ⊤ := fun h ↦ by
    have hf : false ∈ (T : Set Bool) := by
      rw [h, coe_top]
      trivial
    exact Bool.false_ne_true hf
  have hT_conn : IsInternallyConnected T := by
    rw [isInternallyConnected_iff, coe_ofClopen, (isOpen_discrete _).interior_eq]
    exact isConnected_singleton
  have hnconn : ¬ ConnectedSpace Bool := by
    intro hconn
    have hs := satisfiesConnectednessAxiom_iff_connectedSpace.mpr hconn
    have hc : contact Bool T Tᶜ := satisfiesConnectednessAxiom_iff.mp hs T hT_ne_bot hT_ne_top
    rw [hover.iff T Tᶜ] at hc
    exact hc inf_compl_eq_bot
  have htop_not : ¬ IsInternallyConnected (⊤ : RegularCloseds Bool) := by
    rwa [isInternallyConnected_top_iff]
  exact ⟨hover, hnconn, hT_conn, htop_not⟩

end Witnesses

end PaperLib.TopologicalSpace.RegularCloseds
