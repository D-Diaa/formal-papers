module

public import PaperLib.Order.CompleteLattice.CompletePrime
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Order.Concept

import Mathlib.Order.PrimeSeparator

/-!
# Canonical Extensions of Posets and Distributive Lattices

This module develops canonical extensions of partially ordered sets and distributive lattices:
closed elements (`Order.IsClosedElem`), open elements (`Order.IsOpenElem`), density and compactness
(`Order.IsCanonicalExtension`), explicit construction of the canonical extension
`Order.CanonicalExt A` via the filter–ideal formal context, uniqueness up to order isomorphism
fixing `A` (`Order.IsCanonicalExtension.orderIso`), preservation of existing meets, joins, and
bounds, complete distributivity of canonical extensions of distributive lattices
(`Order.IsCanonicalExtension.completelyDistribLattice`), canonical extensions of antitone
self-adjoint negations (`Order.sigmaNeg`, `Order.piNeg`), and lower/upper canonical extensions
(`Order.sigmaExt`, `Order.piExt`) of monotone maps.

## Main declarations

- `Order.IsClosedElem`, `Order.IsOpenElem`: closed elements $K(A')$ (meets of nonempty
  down-directed subsets of $A$) and open elements $O(A')$ (joins of nonempty up-directed subsets
  of $A$) relative to an order-preserving map $e : A \to_o A'$.
- `Order.IsCanonicalExtension`: structure asserting density and compactness of $e : A \to_o A'$,
  with `Order.IsCanonicalExtension.le_iff_le`, `Order.IsCanonicalExtension.orderEmbedding`,
  `Order.IsCanonicalExtension.exists_between_of_isClosedElem_le_isOpenElem`,
  `Order.IsCanonicalExtension.map_inf`, `Order.IsCanonicalExtension.map_sup`,
  `Order.IsCanonicalExtension.map_top`, `Order.IsCanonicalExtension.map_bot`,
  `Order.IsCanonicalExtension.isClosedElem_sInf`, and
  `Order.IsCanonicalExtension.isOpenElem_sSup`.
- `Order.CanonicalExt`, `Order.CanonicalExt.emb`, `Order.CanonicalExt.isCanonicalExtension`:
  canonical construction of the canonical extension of any poset $A$ via `Concept` polarity
  between nonempty down-directed upper sets and nonempty up-directed lower sets.
- `Order.IsCanonicalExtension.orderIso`: uniqueness of canonical extensions up to an `OrderIso`
  commuting with the embeddings of $A$.
- `Order.IsCanonicalExtension.isSupDense_completeSupPrime`,
  `Order.IsCanonicalExtension.completelyDistribLattice`,
  `Order.CanonicalExt.instCompletelyDistribLattice`: complete distributivity of canonical
  extensions of distributive lattices.
- `Order.sigmaNeg`, `Order.piNeg`: $\sigma$- and $\pi$-extensions of antitone self-adjoint maps
  on a poset.
- `Order.sigmaExt`, `Order.piExt`: $\sigma$- and $\pi$-extensions of monotone maps $A \to A'$.
-/

public section

open Set OrderDual

universe u v w

namespace Order

/-! ### Closed and open elements in a completion -/

section ClosedOpen

variable {A : Type u} {L : Type v} [PartialOrder A] [CompleteLattice L]

/-- An element `k : L` is **closed** relative to `e : A →o L` if `k = sInf (e '' F)` for some
nonempty down-directed subset `F : Set A`. -/
def IsClosedElem (e : A →o L) (k : L) : Prop :=
  ∃ F : Set A, F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ k = sInf (e '' F)

/-- An element `o : L` is **open** relative to `e : A →o L` if `o = sSup (e '' I)` for some
nonempty up-directed subset `I : Set A`. -/
def IsOpenElem (e : A →o L) (o : L) : Prop :=
  ∃ I : Set A, I.Nonempty ∧ DirectedOn (· ≤ ·) I ∧ o = sSup (e '' I)

/-- Definitional equivalence for `Order.IsClosedElem`. -/
lemma isClosedElem_iff {e : A →o L} {k : L} :
    IsClosedElem e k ↔ ∃ F : Set A, F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ k = sInf (e '' F) :=
  Iff.rfl

/-- Definitional equivalence for `Order.IsOpenElem`. -/
lemma isOpenElem_iff {e : A →o L} {o : L} :
    IsOpenElem e o ↔ ∃ I : Set A, I.Nonempty ∧ DirectedOn (· ≤ ·) I ∧ o = sSup (e '' I) :=
  Iff.rfl

/-- Propositional unfolding of `Order.IsClosedElem`. -/
lemma isClosedElem_def (e : A →o L) (k : L) :
    IsClosedElem e k = ∃ F : Set A, F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧ k = sInf (e '' F) :=
  propext isClosedElem_iff

/-- Propositional unfolding of `Order.IsOpenElem`. -/
lemma isOpenElem_def (e : A →o L) (o : L) :
    IsOpenElem e o = ∃ I : Set A, I.Nonempty ∧ DirectedOn (· ≤ ·) I ∧ o = sSup (e '' I) :=
  propext isOpenElem_iff

/-- Every embedded element `e a` is closed. -/
theorem isClosedElem_emb (e : A →o L) (a : A) : IsClosedElem e (e a) :=
  ⟨{a}, singleton_nonempty a, directedOn_singleton a, by simp⟩

/-- Every embedded element `e a` is open. -/
theorem isOpenElem_emb (e : A →o L) (a : A) : IsOpenElem e (e a) :=
  ⟨{a}, singleton_nonempty a, directedOn_singleton a, by simp⟩

/-- Replacing a down-directed set by its upward closure preserves its image infimum and yields a
down-directed upper set. -/
theorem sInf_image_upperClosure {F : Set A} (hFne : F.Nonempty) (hFdir : DirectedOn (· ≥ ·) F)
    (e : A →o L) :
    sInf (e '' (upperClosure F : Set A)) = sInf (e '' F) ∧
      (upperClosure F : Set A).Nonempty ∧ DirectedOn (· ≥ ·) (upperClosure F : Set A) := by
  refine ⟨le_antisymm (sInf_le_sInf (image_mono subset_upperClosure)) (le_sInf ?_),
    hFne.mono subset_upperClosure, ?_⟩
  · rintro _ ⟨x, ⟨f, hf, hfx⟩, rfl⟩
    exact (sInf_le (mem_image_of_mem e hf)).trans (e.monotone hfx)
  · rintro x ⟨f₁, hf₁, hfx₁⟩ y ⟨f₂, hf₂, hfx₂⟩
    obtain ⟨f₃, hf₃, hf₃₁, hf₃₂⟩ := hFdir f₁ hf₁ f₂ hf₂
    exact ⟨f₃, subset_upperClosure hf₃, hf₃₁.trans hfx₁, hf₃₂.trans hfx₂⟩

/-- Replacing an up-directed set by its downward closure preserves its image supremum and yields an
up-directed lower set. -/
theorem sSup_image_lowerClosure {I : Set A} (hIne : I.Nonempty) (hIdir : DirectedOn (· ≤ ·) I)
    (e : A →o L) :
    sSup (e '' (lowerClosure I : Set A)) = sSup (e '' I) ∧
      (lowerClosure I : Set A).Nonempty ∧ DirectedOn (· ≤ ·) (lowerClosure I : Set A) := by
  refine ⟨le_antisymm (sSup_le ?_) (sSup_le_sSup (image_mono subset_lowerClosure)),
    hIne.mono subset_lowerClosure, ?_⟩
  · rintro _ ⟨x, ⟨i, hi, hxi⟩, rfl⟩
    exact (e.monotone hxi).trans (le_sSup (mem_image_of_mem e hi))
  · rintro x ⟨i₁, hi₁, hxi₁⟩ y ⟨i₂, hi₂, hxi₂⟩
    obtain ⟨i₃, hi₃, hi₁₃, hi₂₃⟩ := hIdir i₁ hi₁ i₂ hi₂
    exact ⟨i₃, subset_lowerClosure hi₃, hxi₁.trans hi₁₃, hxi₂.trans hi₂₃⟩

/-- A complete lattice `L` together with an order-preserving map `e : A →o L` is a **canonical
extension** of `A` when closed elements are join-dense, open elements are meet-dense, and
nonempty down-directed infima separated from nonempty up-directed suprema witness an order
comparison in `A`. -/
structure IsCanonicalExtension (e : A →o L) : Prop where
  /-- Every element is the supremum of the closed elements below it. -/
  sSup_closed_le : ∀ x : L, sSup {k : L | IsClosedElem e k ∧ k ≤ x} = x
  /-- Every element is the infimum of the open elements above it. -/
  sInf_open_ge : ∀ x : L, sInf {o : L | IsOpenElem e o ∧ x ≤ o} = x
  /-- Compactness: if `sInf (e '' F) ≤ sSup (e '' I)` for nonempty down-directed `F` and
  nonempty up-directed `I`, then `a ≤ b` for some `a ∈ F` and `b ∈ I`. -/
  compact : ∀ (F I : Set A), F.Nonempty → DirectedOn (· ≥ ·) F →
    I.Nonempty → DirectedOn (· ≤ ·) I → sInf (e '' F) ≤ sSup (e '' I) →
    ∃ a ∈ F, ∃ b ∈ I, a ≤ b

end ClosedOpen

/-! ### Basic properties of canonical extensions -/

namespace IsCanonicalExtension

section Basic

variable {A : Type u} {L : Type v} [PartialOrder A] [CompleteLattice L]

/-- `e` reflects as well as preserves the partial order on `A`. -/
theorem le_iff_le {e : A →o L} (he : IsCanonicalExtension e) {a b : A} : e a ≤ e b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.monotone h⟩
  have h' : sInf (e '' {a}) ≤ sSup (e '' {b}) := by simpa using h
  obtain ⟨a', ha', b', hb', hab⟩ := he.compact {a} {b} (singleton_nonempty a)
    (directedOn_singleton a) (singleton_nonempty b) (directedOn_singleton b) h'
  rw [mem_singleton_iff] at ha' hb'
  rwa [ha', hb'] at hab

/-- Canonical extension embeddings are order embeddings. -/
def orderEmbedding {e : A →o L} (he : IsCanonicalExtension e) : A ↪o L :=
  OrderEmbedding.ofMapLEIff e (fun _ _ ↦ he.le_iff_le)

/-- General compactness between a closed element and an open element: if `k` is closed, `o` is
open, and `k ≤ o`, then `k ≤ e a ≤ o` for some `a : A`. -/
theorem exists_between_of_isClosedElem_le_isOpenElem {e : A →o L} (he : IsCanonicalExtension e)
    {k o : L} (hk : IsClosedElem e k) (ho : IsOpenElem e o) (hko : k ≤ o) :
    ∃ a : A, k ≤ e a ∧ e a ≤ o := by
  obtain ⟨F, hFne, hFdir, rfl⟩ := hk
  obtain ⟨I, hIne, hIdir, rfl⟩ := ho
  obtain ⟨a, haF, b, hbI, hab⟩ := he.compact F I hFne hFdir hIne hIdir hko
  exact ⟨a, sInf_le (mem_image_of_mem e haF),
    (e.monotone hab).trans (le_sSup (mem_image_of_mem e hbI))⟩

/-- Closed-to-element compactness: `sInf (e '' F) ≤ e a ↔ ∃ f ∈ F, f ≤ a`. -/
theorem sInf_image_le_emb_iff {e : A →o L} (he : IsCanonicalExtension e) {F : Set A}
    (hFne : F.Nonempty) (hFdir : DirectedOn (· ≥ ·) F) (a : A) :
    sInf (e '' F) ≤ e a ↔ ∃ f ∈ F, f ≤ a := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, hfa⟩ ↦ (sInf_le (mem_image_of_mem e hf)).trans (e.monotone hfa)⟩
  have h' : sInf (e '' F) ≤ sSup (e '' {a}) := by simpa using h
  obtain ⟨f, hf, b, hb, hfb⟩ := he.compact F {a} hFne hFdir (singleton_nonempty a)
    (directedOn_singleton a) h'
  rw [mem_singleton_iff] at hb
  exact ⟨f, hf, hb ▸ hfb⟩

/-- Element-to-open compactness: `e a ≤ sSup (e '' I) ↔ ∃ i ∈ I, a ≤ i`. -/
theorem emb_le_sSup_image_iff {e : A →o L} (he : IsCanonicalExtension e) {I : Set A}
    (hIne : I.Nonempty) (hIdir : DirectedOn (· ≤ ·) I) (a : A) :
    e a ≤ sSup (e '' I) ↔ ∃ i ∈ I, a ≤ i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hai⟩ ↦ (e.monotone hai).trans (le_sSup (mem_image_of_mem e hi))⟩
  have h' : sInf (e '' {a}) ≤ sSup (e '' I) := by simpa using h
  obtain ⟨b, hb, i, hi, hbi⟩ := he.compact {a} I (singleton_nonempty a)
    (directedOn_singleton a) hIne hIdir h'
  rw [mem_singleton_iff] at hb
  exact ⟨i, hi, hb ▸ hbi⟩

/-- Order between two elements of `L` is determined by closed elements below and open elements
above. -/
theorem le_iff_forall_closed_open {e : A →o L} (he : IsCanonicalExtension e) {x y : L} :
    x ≤ y ↔ ∀ k o : L, IsClosedElem e k → k ≤ x → IsOpenElem e o → y ≤ o → k ≤ o := by
  refine ⟨fun hxy k o _ hkx _ hyo ↦ hkx.trans (hxy.trans hyo), fun h ↦ ?_⟩
  rw [← he.sSup_closed_le x, ← he.sInf_open_ge y]
  exact sSup_le fun k ⟨hk, hkx⟩ ↦ le_sInf fun o ⟨ho, hyo⟩ ↦ h k o hk hkx ho hyo

/-- `x ≤ y` holds if and only if every closed element below `x` is also below `y`. -/
theorem le_iff_forall_closed {e : A →o L} (he : IsCanonicalExtension e) {x y : L} :
    x ≤ y ↔ ∀ k : L, IsClosedElem e k → k ≤ x → k ≤ y := by
  refine ⟨fun hxy k _ hkx ↦ hkx.trans hxy, fun h ↦ ?_⟩
  rw [← he.sSup_closed_le x]
  exact sSup_le fun k ⟨hk, hkx⟩ ↦ h k hk hkx

/-- `x ≤ y` holds if and only if every open element above `y` is also above `x`. -/
theorem le_iff_forall_open {e : A →o L} (he : IsCanonicalExtension e) {x y : L} :
    x ≤ y ↔ ∀ o : L, IsOpenElem e o → y ≤ o → x ≤ o := by
  refine ⟨fun hxy o _ hyo ↦ hxy.trans hyo, fun h ↦ ?_⟩
  rw [← he.sInf_open_ge y]
  exact le_sInf fun o ⟨ho, hyo⟩ ↦ h o ho hyo

end Basic

section LatticePreservation

variable {A : Type u} {L : Type v}

/-- A canonical extension of a meet-semilattice preserves binary meets. -/
theorem map_inf [SemilatticeInf A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) (a b : A) : e (a ⊓ b) = e a ⊓ e b := by
  apply le_antisymm (le_inf (e.monotone inf_le_left) (e.monotone inf_le_right))
  rw [he.le_iff_forall_closed]
  rintro k ⟨F, hFne, hFdir, rfl⟩ hk
  have hka : sInf (e '' F) ≤ e a := hk.trans inf_le_left
  have hkb : sInf (e '' F) ≤ e b := hk.trans inf_le_right
  obtain ⟨f₁, hf₁, hf₁a⟩ := (he.sInf_image_le_emb_iff hFne hFdir a).mp hka
  obtain ⟨f₂, hf₂, hf₂b⟩ := (he.sInf_image_le_emb_iff hFne hFdir b).mp hkb
  obtain ⟨f₃, hf₃, hf₃₁, hf₃₂⟩ := hFdir f₁ hf₁ f₂ hf₂
  exact (sInf_le (mem_image_of_mem e hf₃)).trans
    (e.monotone (le_inf (hf₃₁.trans hf₁a) (hf₃₂.trans hf₂b)))

/-- A canonical extension of a join-semilattice preserves binary joins. -/
theorem map_sup [SemilatticeSup A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) (a b : A) : e (a ⊔ b) = e a ⊔ e b := by
  apply le_antisymm _ (sup_le (e.monotone le_sup_left) (e.monotone le_sup_right))
  rw [he.le_iff_forall_open]
  rintro o ⟨I, hIne, hIdir, rfl⟩ ho
  have hoa : e a ≤ sSup (e '' I) := le_sup_left.trans ho
  have hob : e b ≤ sSup (e '' I) := le_sup_right.trans ho
  obtain ⟨i₁, hi₁, hai₁⟩ := (he.emb_le_sSup_image_iff hIne hIdir a).mp hoa
  obtain ⟨i₂, hi₂, hbi₂⟩ := (he.emb_le_sSup_image_iff hIne hIdir b).mp hob
  obtain ⟨i₃, hi₃, hi₁₃, hi₂₃⟩ := hIdir i₁ hi₁ i₂ hi₂
  exact (e.monotone (sup_le (hai₁.trans hi₁₃) (hbi₂.trans hi₂₃))).trans
    (le_sSup (mem_image_of_mem e hi₃))

/-- A canonical extension of a poset with top preserves `⊤`. -/
theorem map_top [PartialOrder A] [OrderTop A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) : e ⊤ = ⊤ := by
  apply top_unique
  rw [he.le_iff_forall_closed]
  rintro k ⟨F, ⟨f, hf⟩, _, rfl⟩ _
  exact (sInf_le (mem_image_of_mem e hf)).trans (e.monotone (le_top : f ≤ ⊤))

/-- A canonical extension of a poset with bottom preserves `⊥`. -/
theorem map_bot [PartialOrder A] [OrderBot A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) : e ⊥ = ⊥ := by
  apply bot_unique
  rw [he.le_iff_forall_open]
  rintro o ⟨I, ⟨i, hi⟩, _, rfl⟩ _
  exact (e.monotone (bot_le : ⊥ ≤ i)).trans (le_sSup (mem_image_of_mem e hi))

/-- `⊤` is closed in any canonical extension of a poset with top. -/
theorem isClosedElem_top [PartialOrder A] [OrderTop A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) : IsClosedElem e ⊤ :=
  he.map_top ▸ isClosedElem_emb e ⊤

/-- `⊥` is open in any canonical extension of a poset with bottom. -/
theorem isOpenElem_bot [PartialOrder A] [OrderBot A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) : IsOpenElem e ⊥ :=
  he.map_bot ▸ isOpenElem_emb e ⊥

/-- In a canonical extension of a meet-semilattice, nonempty arbitrary infima of closed elements
are closed. -/
theorem isClosedElem_sInf [SemilatticeInf A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) {K : Set L} (hKne : K.Nonempty)
    (hK : ∀ k ∈ K, IsClosedElem e k) : IsClosedElem e (sInf K) := by
  let F : Set A := {x : A | sInf K ≤ e x}
  have hFne : F.Nonempty := by
    obtain ⟨k, hk⟩ := hKne
    obtain ⟨Fk, ⟨a, ha⟩, _, rfl⟩ := hK k hk
    exact ⟨a, (sInf_le hk).trans (sInf_le (mem_image_of_mem e ha))⟩
  have hFdir : DirectedOn (· ≥ ·) F := by
    intro x hx y hy
    refine ⟨x ⊓ y, ?_, inf_le_left, inf_le_right⟩
    change sInf K ≤ e (x ⊓ y)
    rw [he.map_inf]
    exact le_inf hx hy
  refine ⟨F, hFne, hFdir, le_antisymm (le_sInf ?_) (le_sInf ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro k hk
    obtain ⟨Fk, _, _, rfl⟩ := hK k hk
    refine sInf_le_sInf fun y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, (sInf_le hk).trans (sInf_le (mem_image_of_mem e ha)), rfl⟩

/-- Binary meets of closed elements are closed in any canonical extension of a meet-semilattice. -/
theorem isClosedElem_inf [SemilatticeInf A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) {k₁ k₂ : L} (hk₁ : IsClosedElem e k₁)
    (hk₂ : IsClosedElem e k₂) : IsClosedElem e (k₁ ⊓ k₂) := by
  rw [← sInf_pair]
  refine he.isClosedElem_sInf ⟨k₁, mem_insert k₁ {k₂}⟩ fun k hk ↦ ?_
  rcases hk with rfl | rfl
  · exact hk₁
  · exact hk₂

/-- In a canonical extension of a join-semilattice, nonempty arbitrary suprema of open elements
are open. -/
theorem isOpenElem_sSup [SemilatticeSup A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) {O : Set L} (hOne : O.Nonempty)
    (hO : ∀ o ∈ O, IsOpenElem e o) : IsOpenElem e (sSup O) := by
  let I : Set A := {x : A | e x ≤ sSup O}
  have hIne : I.Nonempty := by
    obtain ⟨o, ho⟩ := hOne
    obtain ⟨Io, ⟨a, ha⟩, _, rfl⟩ := hO o ho
    exact ⟨a, (le_sSup (mem_image_of_mem e ha)).trans (le_sSup ho)⟩
  have hIdir : DirectedOn (· ≤ ·) I := by
    intro x hx y hy
    refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
    change e (x ⊔ y) ≤ sSup O
    rw [he.map_sup]
    exact sup_le hx hy
  refine ⟨I, hIne, hIdir, le_antisymm (sSup_le ?_) (sSup_le ?_)⟩
  · intro o ho
    obtain ⟨Io, _, _, rfl⟩ := hO o ho
    refine sSup_le_sSup fun y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, (le_sSup (mem_image_of_mem e ha)).trans (le_sSup ho), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

/-- Binary joins of open elements are open in any canonical extension of a join-semilattice. -/
theorem isOpenElem_sup [SemilatticeSup A] [CompleteLattice L] {e : A →o L}
    (he : IsCanonicalExtension e) {o₁ o₂ : L} (ho₁ : IsOpenElem e o₁)
    (ho₂ : IsOpenElem e o₂) : IsOpenElem e (o₁ ⊔ o₂) := by
  rw [← sSup_pair]
  refine he.isOpenElem_sSup ⟨o₁, mem_insert o₁ {o₂}⟩ fun o ho ↦ ?_
  rcases ho with rfl | rfl
  · exact ho₁
  · exact ho₂

end LatticePreservation

end IsCanonicalExtension

/-! ### Explicit construction of the canonical extension of a poset -/

section Construction

variable (A : Type u) [PartialOrder A]

/-- A nonempty down-directed upper set (filter base) in a poset `A`. -/
abbrev FilterBase : Type u :=
  {F : Set A // F.Nonempty ∧ IsUpperSet F ∧ DirectedOn (· ≥ ·) F}

/-- A nonempty up-directed lower set (ideal base) in a poset `A`. -/
abbrev IdealBase : Type u :=
  {I : Set A // I.Nonempty ∧ IsLowerSet I ∧ DirectedOn (· ≤ ·) I}

/-- The overlap incidence relation between filter bases and ideal bases of a poset `A`. -/
def filterIdealIncidence (F : FilterBase A) (I : IdealBase A) : Prop :=
  ((F : Set A) ∩ (I : Set A)).Nonempty

/-- The canonical extension of a poset `A`, constructed as the concept lattice of the
overlap incidence relation between nonempty down-directed upper sets and nonempty up-directed
lower sets. -/
@[expose] def CanonicalExt : Type u :=
  Concept (FilterBase A) (IdealBase A) (filterIdealIncidence A)

namespace CanonicalExt

noncomputable instance instCompleteLattice : CompleteLattice (CanonicalExt A) :=
  inferInstanceAs (CompleteLattice (Concept (FilterBase A) (IdealBase A) (filterIdealIncidence A)))

variable {A}

private def principalFilterBase (a : A) : FilterBase A :=
  ⟨Set.Ici a, ⟨a, le_rfl⟩, IsUpperSet.Ici a, fun _ hx _ hy ↦ ⟨a, le_rfl, hx, hy⟩⟩

private def principalIdealBase (a : A) : IdealBase A :=
  ⟨Set.Iic a, ⟨a, le_rfl⟩, IsLowerSet.Iic a, fun _ hx _ hy ↦ ⟨a, le_rfl, hx, hy⟩⟩

private lemma incidence_principalFilterBase_iff (a : A) (I : IdealBase A) :
    filterIdealIncidence A (principalFilterBase a) I ↔ a ∈ (I : Set A) := by
  refine ⟨fun ⟨x, hax, hxI⟩ ↦ I.2.2.1 hax hxI, fun haI ↦ ⟨a, le_rfl, haI⟩⟩

private lemma incidence_principalIdealBase_iff (F : FilterBase A) (a : A) :
    filterIdealIncidence A F (principalIdealBase a) ↔ a ∈ (F : Set A) := by
  refine ⟨fun ⟨x, hxF, hxa⟩ ↦ F.2.2.1 hxa hxF, fun haF ↦ ⟨a, haF, le_rfl⟩⟩

private def ofFilter (F : FilterBase A) : CanonicalExt A :=
  Concept.ofObject (filterIdealIncidence A) F

private def ofIdeal (I : IdealBase A) : CanonicalExt A :=
  Concept.ofAttribute (filterIdealIncidence A) I

private lemma le_iff_intent_subset {c d : CanonicalExt A} :
    c ≤ d ↔ d.intent ⊆ c.intent := by
  refine ⟨fun hcd ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← c.upperPolar_extent, ← d.upperPolar_extent]
    exact upperPolar_anti _ hcd
  · change c.extent ⊆ d.extent
    rw [← c.lowerPolar_intent, ← d.lowerPolar_intent]
    exact lowerPolar_anti _ hsub

private lemma ofFilter_le_ofIdeal_iff (F : FilterBase A) (I : IdealBase A) :
    ofFilter F ≤ ofIdeal I ↔ filterIdealIncidence A F I :=
  Concept.ofObject_le_ofAttribute_iff

private lemma ofFilter_principal_eq_ofIdeal (a : A) :
    ofFilter (principalFilterBase a) = ofIdeal (principalIdealBase a) := by
  apply le_antisymm
  · rw [ofFilter_le_ofIdeal_iff]
    exact ⟨a, le_rfl, le_rfl⟩
  · intro F hF I hI
    change F ∈ lowerPolar (filterIdealIncidence A) {principalIdealBase a} at hF
    rw [mem_upperPolar_singleton, incidence_principalFilterBase_iff] at hI
    rw [mem_lowerPolar_singleton, incidence_principalIdealBase_iff] at hF
    exact ⟨a, hF, hI⟩

variable (A)

/-- The canonical order-preserving embedding `A →o CanonicalExt A`. -/
def emb : A →o CanonicalExt A where
  toFun a := ofFilter (principalFilterBase a)
  monotone' a b hab := by
    intro F hF I hI
    rw [mem_upperPolar_singleton, incidence_principalFilterBase_iff] at hI
    exact hF (by
      rw [mem_upperPolar_singleton, incidence_principalFilterBase_iff]
      exact I.2.2.1 hab hI)

private lemma emb_eq_ofIdeal (a : A) :
    emb A a = ofIdeal (principalIdealBase a) :=
  ofFilter_principal_eq_ofIdeal a

private lemma ofFilter_eq_sInf_emb (F : FilterBase A) :
    ofFilter F = sInf (emb A '' (F : Set A)) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨a, haF, rfl⟩
    rw [emb_eq_ofIdeal, ofFilter_le_ofIdeal_iff]
    exact (incidence_principalIdealBase_iff F a).mpr haF
  · intro G hG I hFI
    rw [mem_upperPolar_singleton] at hFI
    obtain ⟨x, hxF, hxI⟩ := hFI
    have hGx : G ∈ (emb A x).extent :=
      (sInf_le (mem_image_of_mem (emb A) hxF) : sInf (emb A '' (F : Set A)) ≤ emb A x) hG
    rw [emb_eq_ofIdeal] at hGx
    change G ∈ lowerPolar (filterIdealIncidence A) {principalIdealBase x} at hGx
    rw [mem_lowerPolar_singleton, incidence_principalIdealBase_iff] at hGx
    exact ⟨x, hGx, hxI⟩

private lemma ofIdeal_eq_sSup_emb (I : IdealBase A) :
    ofIdeal I = sSup (emb A '' (I : Set A)) := by
  apply le_antisymm
  · rw [le_iff_intent_subset]
    intro J hJ F hFI
    rw [mem_lowerPolar_singleton] at hFI
    obtain ⟨x, hxF, hxI⟩ := hFI
    have hle : emb A x ≤ sSup (emb A '' (I : Set A)) := le_sSup (mem_image_of_mem (emb A) hxI)
    have hJx : J ∈ (emb A x).intent := (le_iff_intent_subset.mp hle) hJ
    change J ∈ upperPolar (filterIdealIncidence A) {principalFilterBase x} at hJx
    rw [mem_upperPolar_singleton, incidence_principalFilterBase_iff] at hJx
    exact ⟨x, hxF, hJx⟩
  · refine sSup_le ?_
    rintro _ ⟨a, haI, rfl⟩
    change ofFilter (principalFilterBase a) ≤ ofIdeal I
    rw [ofFilter_le_ofIdeal_iff]
    exact (incidence_principalFilterBase_iff a I).mpr haI

/-- `Order.CanonicalExt A` together with `Order.CanonicalExt.emb A` is a canonical extension of
`A`. -/
theorem isCanonicalExtension : IsCanonicalExtension (emb A) where
  sSup_closed_le x := by
    apply le_antisymm (sSup_le (by rintro _ ⟨_, hkx⟩; exact hkx))
    intro F hFx
    have hFk : ofFilter F ≤ x := by
      intro G hG
      rw [← x.lowerPolar_intent]
      intro I hI
      apply hG
      rw [mem_upperPolar_singleton]
      have hIx : I ∈ upperPolar (filterIdealIncidence A) x.extent := by rwa [x.upperPolar_extent]
      exact hIx hFx
    have hkClosed : IsClosedElem (emb A) (ofFilter F) :=
      ⟨F.1, F.2.1, F.2.2.2, ofFilter_eq_sInf_emb A F⟩
    have hle : ofFilter F ≤ sSup {k : CanonicalExt A | IsClosedElem (emb A) k ∧ k ≤ x} :=
      le_sSup (s := {k : CanonicalExt A | IsClosedElem (emb A) k ∧ k ≤ x}) ⟨hkClosed, hFk⟩
    exact hle (fun _ hI ↦ hI rfl)
  sInf_open_ge x := by
    apply le_antisymm _ (le_sInf (by rintro _ ⟨_, hxo⟩; exact hxo))
    rw [le_iff_intent_subset]
    intro I hIx
    have hxI : x ≤ ofIdeal I := by
      rw [le_iff_intent_subset]
      intro J hJ
      rw [← x.upperPolar_extent]
      intro F hF
      apply hJ
      rw [mem_lowerPolar_singleton]
      have hFx : F ∈ lowerPolar (filterIdealIncidence A) x.intent := by rwa [x.lowerPolar_intent]
      exact hFx hIx
    have hoOpen : IsOpenElem (emb A) (ofIdeal I) :=
      ⟨I.1, I.2.1, I.2.2.2, ofIdeal_eq_sSup_emb A I⟩
    have hle : sInf {o : CanonicalExt A | IsOpenElem (emb A) o ∧ x ≤ o} ≤ ofIdeal I :=
      sInf_le (s := {o : CanonicalExt A | IsOpenElem (emb A) o ∧ x ≤ o}) ⟨hoOpen, hxI⟩
    exact (le_iff_intent_subset.mp hle) (fun _ hF ↦ hF rfl)
  compact F₀ I₀ hF₀ne hF₀dir hI₀ne hI₀dir hle := by
    obtain ⟨hFeq, hFne, hFdir⟩ := sInf_image_upperClosure hF₀ne hF₀dir (emb A)
    obtain ⟨hIeq, hIne, hIdir⟩ := sSup_image_lowerClosure hI₀ne hI₀dir (emb A)
    let F : FilterBase A := ⟨upperClosure F₀, hFne, (upperClosure F₀).upper, hFdir⟩
    let I : IdealBase A := ⟨lowerClosure I₀, hIne, (lowerClosure I₀).lower, hIdir⟩
    have hle' : ofFilter F ≤ ofIdeal I := by
      rw [ofFilter_eq_sInf_emb, ofIdeal_eq_sSup_emb, hFeq, hIeq]
      exact hle
    rw [ofFilter_le_ofIdeal_iff] at hle'
    obtain ⟨z, ⟨a, haF₀, haz⟩, ⟨b, hbI₀, hzb⟩⟩ := hle'
    exact ⟨a, haF₀, b, hbI₀, haz.trans hzb⟩

end CanonicalExt

end Construction

/-! ### Uniqueness of canonical extensions up to `OrderIso` fixing `A` -/

namespace IsCanonicalExtension

section Uniqueness

variable {A : Type u} {L₁ : Type v} {L₂ : Type w}
  [PartialOrder A] [CompleteLattice L₁] [CompleteLattice L₂]

private noncomputable def toCanonicalMap (e₁ : A →o L₁) (e₂ : A →o L₂) (x : L₁) : L₂ :=
  sSup {sInf (e₂ '' F) | (F : Set A) (_ : F.Nonempty) (_ : DirectedOn (· ≥ ·) F)
    (_ : sInf (e₁ '' F) ≤ x)}

private lemma toCanonicalMap_le_iff (e₁ : A →o L₁) (e₂ : A →o L₂) (x : L₁) (y : L₂) :
    toCanonicalMap e₁ e₂ x ≤ y ↔ ∀ (F : Set A), F.Nonempty → DirectedOn (· ≥ ·) F →
      sInf (e₁ '' F) ≤ x → sInf (e₂ '' F) ≤ y := by
  simp only [toCanonicalMap, sSup_le_iff, mem_ofPred_eq, forall_exists_index]
  exact ⟨fun h F hFne hFdir hFx ↦ h _ F hFne hFdir hFx rfl,
    by rintro h _ F hFne hFdir hFx rfl; exact h F hFne hFdir hFx⟩

private lemma toCanonicalMap_le_sSup_image_iff {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) (x : L₁) {I : Set A}
    (hIne : I.Nonempty) (hIdir : DirectedOn (· ≤ ·) I) :
    toCanonicalMap e₁ e₂ x ≤ sSup (e₂ '' I) ↔ x ≤ sSup (e₁ '' I) := by
  rw [toCanonicalMap_le_iff]
  refine ⟨fun h ↦ ?_, fun h F hFne hFdir hFx ↦ ?_⟩
  · rw [he₁.le_iff_forall_closed]
    rintro k ⟨F, hFne, hFdir, rfl⟩ hkx
    obtain ⟨a, haF, b, hbI, hab⟩ := he₂.compact F I hFne hFdir hIne hIdir (h F hFne hFdir hkx)
    exact (sInf_le (mem_image_of_mem e₁ haF)).trans
      ((e₁.monotone hab).trans (le_sSup (mem_image_of_mem e₁ hbI)))
  · obtain ⟨a, haF, b, hbI, hab⟩ := he₁.compact F I hFne hFdir hIne hIdir (hFx.trans h)
    exact (sInf_le (mem_image_of_mem e₂ haF)).trans
      ((e₂.monotone hab).trans (le_sSup (mem_image_of_mem e₂ hbI)))

private lemma toCanonicalMap_le_iff_le {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) (x y : L₁) :
    toCanonicalMap e₁ e₂ x ≤ toCanonicalMap e₁ e₂ y ↔ x ≤ y := by
  rw [he₂.le_iff_forall_open, he₁.le_iff_forall_open]
  refine ⟨fun h o ho hyo ↦ ?_, fun h o ho hyo ↦ ?_⟩
  · obtain ⟨I, hIne, hIdir, rfl⟩ := ho
    rw [← toCanonicalMap_le_sSup_image_iff he₁ he₂ x hIne hIdir]
    exact h _ ⟨I, hIne, hIdir, rfl⟩
      ((toCanonicalMap_le_sSup_image_iff he₁ he₂ y hIne hIdir).mpr hyo)
  · obtain ⟨I, hIne, hIdir, rfl⟩ := ho
    rw [toCanonicalMap_le_sSup_image_iff he₁ he₂ x hIne hIdir]
    exact h _ ⟨I, hIne, hIdir, rfl⟩
      ((toCanonicalMap_le_sSup_image_iff he₁ he₂ y hIne hIdir).mp hyo)

private lemma toCanonicalMap_comp {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) (x : L₁) :
    toCanonicalMap e₂ e₁ (toCanonicalMap e₁ e₂ x) = x := by
  apply le_antisymm
  · rw [toCanonicalMap_le_iff]
    intro F hFne hFdir hF
    rw [he₁.le_iff_forall_open]
    rintro o ⟨I, hIne, hIdir, rfl⟩ hxo
    have hF' : sInf (e₂ '' F) ≤ sSup (e₂ '' I) :=
      hF.trans ((toCanonicalMap_le_sSup_image_iff he₁ he₂ x hIne hIdir).mpr hxo)
    obtain ⟨a, haF, b, hbI, hab⟩ := he₂.compact F I hFne hFdir hIne hIdir hF'
    exact (sInf_le (mem_image_of_mem e₁ haF)).trans
      ((e₁.monotone hab).trans (le_sSup (mem_image_of_mem e₁ hbI)))
  · rw [he₁.le_iff_forall_closed]
    rintro k ⟨F, hFne, hFdir, rfl⟩ hkx
    have hF₂ : sInf (e₂ '' F) ≤ toCanonicalMap e₁ e₂ x :=
      le_sSup ⟨F, hFne, hFdir, hkx, rfl⟩
    exact le_sSup ⟨F, hFne, hFdir, hF₂, rfl⟩

/-- Any two canonical extensions of the same poset `A` are uniquely order-isomorphic via an
isomorphism fixing the embedded image of `A`. -/
noncomputable def orderIso {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) : L₁ ≃o L₂ where
  toFun := toCanonicalMap e₁ e₂
  invFun := toCanonicalMap e₂ e₁
  left_inv := toCanonicalMap_comp he₁ he₂
  right_inv := toCanonicalMap_comp he₂ he₁
  map_rel_iff' := toCanonicalMap_le_iff_le he₁ he₂ _ _

/-- The canonical isomorphism between two canonical extensions fixes `A`. -/
@[simp, grind =]
theorem orderIso_apply_emb {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) (a : A) :
    orderIso he₁ he₂ (e₁ a) = e₂ a := by
  apply le_antisymm
  · rw [orderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, toCanonicalMap_le_iff]
    intro F hFne hFdir hFa
    obtain ⟨f, hf, hfa⟩ := (he₁.sInf_image_le_emb_iff hFne hFdir a).mp hFa
    exact (sInf_le (mem_image_of_mem e₂ hf)).trans (e₂.monotone hfa)
  · change e₂ a ≤ toCanonicalMap e₁ e₂ (e₁ a)
    have hsing : sInf (e₂ '' {a}) ≤ toCanonicalMap e₁ e₂ (e₁ a) :=
      le_sSup ⟨{a}, singleton_nonempty a, directedOn_singleton a, by simp, rfl⟩
    simpa using hsing

/-- The inverse canonical isomorphism fixes `A`. -/
@[simp, grind =]
theorem orderIso_symm_apply_emb {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂) (a : A) :
    (orderIso he₁ he₂).symm (e₂ a) = e₁ a :=
  orderIso_apply_emb he₂ he₁ a

/-- Any order isomorphism `φ : L₁ ≃o L₂` commuting with the embeddings `e₁` and `e₂` coincides
with `orderIso he₁ he₂`. -/
theorem orderIso_unique {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : IsCanonicalExtension e₁) (he₂ : IsCanonicalExtension e₂)
    (φ : L₁ ≃o L₂) (hφ : ∀ a : A, φ (e₁ a) = e₂ a) :
    φ = orderIso he₁ he₂ := by
  ext x
  have hclosed : ∀ F : Set A, φ (sInf (e₁ '' F)) = sInf (e₂ '' F) := fun F ↦ by
    rw [map_sInf, ← image_comp]
    congr 1
    ext y
    simp only [mem_image, Function.comp_apply]
    exact ⟨fun ⟨a, ha, hya⟩ ↦ ⟨a, ha, (hφ a) ▸ hya⟩,
      fun ⟨a, ha, hya⟩ ↦ ⟨a, ha, (hφ a).symm ▸ hya⟩⟩
  apply le_antisymm
  · conv_lhs => rw [← he₁.sSup_closed_le x]
    rw [map_sSup]
    refine sSup_le ?_
    rintro _ ⟨k, ⟨⟨F, hFne, hFdir, rfl⟩, hkx⟩, rfl⟩
    rw [hclosed F]
    exact le_sSup ⟨F, hFne, hFdir, hkx, rfl⟩
  · rw [orderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, toCanonicalMap_le_iff]
    intro F _ _ hFx
    rw [← hclosed F]
    exact φ.monotone hFx

end Uniqueness

/-! ### Complete distributivity for distributive lattices -/

section DistribLattice

variable {A : Type u} {L : Type v} [DistribLattice A] [CompleteLattice L]

private def pfilterClosed (e : A →o L) (P : Order.PFilter A) : L :=
  sInf (e '' (P : Set A))

private lemma finset_sup'_notMem_of_isPrime {P : Order.PFilter A} (hP : P.IsPrime)
    {s : Finset A} (hsne : s.Nonempty) (hsub : ∀ x ∈ s, x ∉ P) :
    s.sup' hsne id ∉ P := by
  induction hsne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hsub a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, id_eq]
    exact hP.compl_ideal.toIdeal.sup_mem (hsub a (Finset.mem_cons_self a s))
      (ih fun x hx ↦ hsub x (Finset.mem_cons_of_mem hx))

private lemma completeSupPrime_pfilterClosed {e : A →o L} (he : IsCanonicalExtension e)
    {P : Order.PFilter A} (hP : P.IsPrime) :
    CompleteSupPrime (pfilterClosed e P) := by
  classical
  intro S hS
  by_contra! hnot
  have hex : ∀ s ∈ S, ∃ I : Set A, I.Nonempty ∧ DirectedOn (· ≤ ·) I ∧
      s ≤ sSup (e '' I) ∧ Disjoint (P : Set A) I := by
    intro s hs
    have hns : ¬ pfilterClosed e P ≤ s := hnot s hs
    rw [he.le_iff_forall_open] at hns
    push Not at hns
    obtain ⟨o, ⟨I, hIne, hIdir, rfl⟩, hso, hPo⟩ := hns
    refine ⟨I, hIne, hIdir, hso, Set.disjoint_left.mpr fun a haP haI ↦ hPo ?_⟩
    exact (sInf_le (mem_image_of_mem e haP)).trans (le_sSup (mem_image_of_mem e haI))
  choose I hIne hIdir hSI hPdisj using hex
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [sSup_empty] at hS
    obtain ⟨b, hbP⟩ : ∃ b : A, b ∉ P := by
      by_contra! hall
      exact hP.isProper (Set.eq_univ_of_forall hall)
    have hle : sInf (e '' (P : Set A)) ≤ sSup (e '' {b}) := hS.trans (by simp)
    obtain ⟨a, haP, c, hc, hac⟩ := he.compact (P : Set A) {b} P.nonempty P.directed
      (singleton_nonempty b) (directedOn_singleton b) hle
    rw [mem_singleton_iff] at hc
    exact hbP (P.mem_of_le (hc ▸ hac) haP)
  · let U : Set A := ⋃ s : S, I s.1 s.2
    have hUne : U.Nonempty :=
      let ⟨a, ha⟩ := hIne s₀ hs₀
      ⟨a, mem_iUnion.mpr ⟨⟨s₀, hs₀⟩, ha⟩⟩
    have hUnotP : ∀ u ∈ U, u ∉ P := by
      rintro u ⟨_, ⟨s, rfl⟩, hu⟩ huP
      exact Set.disjoint_left.mp (hPdisj s.1 s.2) huP hu
    let J : Set A := {x : A | ∃ (s : Finset A) (hsne : s.Nonempty),
      (∀ u ∈ s, u ∈ U) ∧ x ≤ s.sup' hsne id}
    have hJne : J.Nonempty := by
      obtain ⟨u, hu⟩ := hUne
      exact ⟨u, {u}, Finset.singleton_nonempty u, by simpa using hu, by simp⟩
    have hJdir : DirectedOn (· ≤ ·) J := by
      rintro x ⟨s₁, hs₁ne, hs₁U, hx⟩ y ⟨s₂, hs₂ne, hs₂U, hy⟩
      refine ⟨(s₁ ∪ s₂).sup' (hs₁ne.mono Finset.subset_union_left) id,
        ⟨s₁ ∪ s₂, hs₁ne.mono Finset.subset_union_left, fun u hu ↦ ?_, le_rfl⟩,
        hx.trans (Finset.sup'_mono id Finset.subset_union_left hs₁ne),
        hy.trans (Finset.sup'_mono id Finset.subset_union_right hs₂ne)⟩
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · exact hs₁U u hu₁
      · exact hs₂U u hu₂
    have hle : sInf (e '' (P : Set A)) ≤ sSup (e '' J) := by
      refine hS.trans (sSup_le fun s hs ↦ (hSI s hs).trans (sSup_le_sSup ?_))
      rintro _ ⟨a, ha, rfl⟩
      refine mem_image_of_mem e ⟨{a}, Finset.singleton_nonempty a, ?_, by simp⟩
      intro u hu
      rw [Finset.mem_singleton] at hu
      exact hu ▸ mem_iUnion.mpr ⟨⟨s, hs⟩, ha⟩
    obtain ⟨a, haP, b, ⟨s, hsne, hsU, hbs⟩, hab⟩ :=
      he.compact (P : Set A) J P.nonempty P.directed hJne hJdir hle
    exact finset_sup'_notMem_of_isPrime hP hsne (fun u hu ↦ hUnotP u (hsU u hu))
      (P.mem_of_le (hab.trans hbs) haP)

/-- In a canonical extension of a distributive lattice, the completely join-prime elements are
join-dense. -/
theorem isSupDense_completeSupPrime {e : A →o L} (he : IsCanonicalExtension e) :
    IsSupDense {j : L | CompleteSupPrime j} := by
  intro x
  refine ⟨{j : L | CompleteSupPrime j ∧ j ≤ x}, fun _ h ↦ h.1, ?_⟩
  apply le_antisymm _ (sSup_le (by rintro _ ⟨_, h⟩; exact h))
  rw [he.le_iff_forall_closed]
  rintro k ⟨F, hFne, hFdir, rfl⟩ hkx
  by_contra hky
  rw [he.le_iff_forall_open] at hky
  push Not at hky
  obtain ⟨o, ho, hyo, hko⟩ := hky
  obtain ⟨I, hIne, hIdir, rfl⟩ := ho
  obtain ⟨hFeq, hPFne, hPFdir⟩ := sInf_image_upperClosure hFne hFdir e
  obtain ⟨hIeq, hJIne, hJIdir⟩ := sSup_image_lowerClosure hIne hIdir e
  let P : Order.PFilter A := Order.IsPFilter.toPFilter
    (Order.IsPFilter.of_def hPFne hPFdir fun hab ha ↦ (upperClosure F).upper hab ha)
  let J : Order.Ideal A := Order.IsIdeal.toIdeal
    { IsLowerSet := (lowerClosure I).lower
      Nonempty := hJIne
      Directed := hJIdir }
  have hdisj : Disjoint (P : Set A) (J : Set A) := by
    rw [Set.disjoint_left]
    intro a haP haJ
    apply hko
    rw [← hFeq, ← hIeq]
    exact (sInf_le (mem_image_of_mem e haP)).trans (le_sSup (mem_image_of_mem e haJ))
  obtain ⟨K, hK, hJK, hPK⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  let Q : Order.PFilter A := hK.toPrimePair.F
  have hQ : Q.IsPrime := hK.toPrimePair.F_isPrime
  have hjQ_prime : CompleteSupPrime (pfilterClosed e Q) := completeSupPrime_pfilterClosed he hQ
  have hjQ_le_k : pfilterClosed e Q ≤ sInf (e '' F) := by
    rw [← hFeq]
    exact sInf_le_sInf (image_mono fun x hx ↦ Set.disjoint_left.mp hPK hx)
  have hjQ_le_y : pfilterClosed e Q ≤ sSup {j : L | CompleteSupPrime j ∧ j ≤ x} :=
    le_sSup (s := {j : L | CompleteSupPrime j ∧ j ≤ x}) ⟨hjQ_prime, hjQ_le_k.trans hkx⟩
  have hQ_le_I : sInf (e '' (Q : Set A)) ≤ sSup (e '' I) := hjQ_le_y.trans hyo
  obtain ⟨a, haQ, b, hbI, hab⟩ := he.compact (Q : Set A) I Q.nonempty Q.directed hIne hIdir hQ_le_I
  have haJ : a ∈ (J : Set A) :=
    (lowerClosure I).lower (a := b) (b := a) hab (subset_lowerClosure hbI)
  exact haQ (hJK haJ)

/-- Every canonical extension of a distributive lattice is a completely distributive lattice. -/
@[instance_reducible]
noncomputable def completelyDistribLattice {e : A →o L} (he : IsCanonicalExtension e) :
    CompletelyDistribLattice L :=
  completelyDistribLatticeOfIsSupDenseCompleteSupPrime (isSupDense_completeSupPrime he)

end DistribLattice

end IsCanonicalExtension

noncomputable instance CanonicalExt.instCompletelyDistribLattice {A : Type u} [DistribLattice A] :
    CompletelyDistribLattice (CanonicalExt A) :=
  IsCanonicalExtension.completelyDistribLattice (CanonicalExt.isCanonicalExtension A)

/-! ### Canonical extensions of antitone self-adjoint maps and monotone operators -/

section Extensions

variable {A : Type u} {L : Type v} [PartialOrder A] [CompleteLattice L]

/-- The intermediate open-element evaluation of the `σ`-extension of an antitone map
`neg : A → A`, sending `o : L` to `sInf {e (neg a) | a : A, e a ≤ o}`. -/
noncomputable def sigmaNegOpen (e : A →o L) (neg : A → A) (o : L) : L :=
  sInf {e (neg a) | (a : A) (_ : e a ≤ o)}

/-- The `σ`-extension of an antitone map `neg : A → A` to a completion `e : A →o L`, sending
`u : L` to `sSup {sigmaNegOpen e neg o | o : L, IsOpenElem e o ∧ u ≤ o}`. -/
noncomputable def sigmaNeg (e : A →o L) (neg : A → A) (u : L) : L :=
  sSup {sigmaNegOpen e neg o | (o : L) (_ : IsOpenElem e o) (_ : u ≤ o)}

/-- The intermediate closed-element evaluation of the `π`-extension of an antitone map
`neg : A → A`, sending `k : L` to `sSup {e (neg a) | a : A, k ≤ e a}`. -/
noncomputable def piNegClosed (e : A →o L) (neg : A → A) (k : L) : L :=
  sSup {e (neg a) | (a : A) (_ : k ≤ e a)}

/-- The `π`-extension of an antitone map `neg : A → A` to a completion `e : A →o L`, sending
`u : L` to `sInf {piNegClosed e neg k | k : L, IsClosedElem e k ∧ k ≤ u}`. -/
noncomputable def piNeg (e : A →o L) (neg : A → A) (u : L) : L :=
  sInf {piNegClosed e neg k | (k : L) (_ : IsClosedElem e k) (_ : k ≤ u)}

/-- On embedded elements `e a`, `sigmaNegOpen` evaluates to `e (neg a)` when `neg` is antitone
and `e` is order-reflecting. -/
theorem sigmaNegOpen_emb {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (a : A) : sigmaNegOpen e neg (e a) = e (neg a) := by
  apply le_antisymm
  · exact sInf_le ⟨a, le_rfl, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨b, hba, rfl⟩
    exact e.monotone (hneg (he.le_iff_le.mp hba))

/-- On embedded elements `e a`, `sigmaNeg` agrees with `neg`. -/
theorem sigmaNeg_emb {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (a : A) : sigmaNeg e neg (e a) = e (neg a) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨o, _, hao, rfl⟩
    exact (sInf_le ⟨a, hao, rfl⟩ : sigmaNegOpen e neg o ≤ e (neg a))
  · rw [← sigmaNegOpen_emb he hneg a]
    exact le_sSup ⟨e a, isOpenElem_emb e a, le_rfl, rfl⟩

/-- `sigmaNeg` is antitone. -/
theorem sigmaNeg_antitone (e : A →o L) (neg : A → A) : Antitone (sigmaNeg e neg) := by
  intro u v huv
  refine sSup_le_sSup ?_
  rintro _ ⟨o, ho, hvo, rfl⟩
  exact ⟨o, ho, huv.trans hvo, rfl⟩

/-- `piNeg` is antitone. -/
theorem piNeg_antitone (e : A →o L) (neg : A → A) : Antitone (piNeg e neg) := by
  intro u v huv
  refine sInf_le_sInf ?_
  rintro _ ⟨k, hk, hku, rfl⟩
  exact ⟨k, hk, hku.trans huv, rfl⟩

/-- On embedded elements `e a`, `piNeg` agrees with `neg`. -/
theorem piNeg_emb {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (a : A) : piNeg e neg (e a) = e (neg a) := by
  apply le_antisymm
  · have hle : piNeg e neg (e a) ≤ piNegClosed e neg (e a) :=
      sInf_le ⟨e a, isClosedElem_emb e a, le_rfl, rfl⟩
    refine hle.trans (sSup_le ?_)
    rintro _ ⟨b, hab, rfl⟩
    exact e.monotone (hneg (he.le_iff_le.mp hab))
  · refine le_sInf ?_
    rintro _ ⟨k, _, hka, rfl⟩
    exact (le_sSup ⟨a, hka, rfl⟩ : e (neg a) ≤ piNegClosed e neg k)

/-- On open elements `o`, `sigmaNeg e neg o` equals `sInf {e (neg a) | a : A, e a ≤ o}`. -/
theorem sigmaNeg_of_isOpenElem (e : A →o L) (neg : A → A) {o : L} (ho : IsOpenElem e o) :
    sigmaNeg e neg o = sigmaNegOpen e neg o := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨o', _, hoo', rfl⟩
    refine sInf_le_sInf ?_
    rintro _ ⟨a, hao, rfl⟩
    exact ⟨a, hao.trans hoo', rfl⟩
  · exact le_sSup ⟨o, ho, le_rfl, rfl⟩

/-- On closed elements `k`, `piNeg e neg k` equals `sSup {e (neg a) | a : A, k ≤ e a}`. -/
theorem piNeg_of_isClosedElem (e : A →o L) (neg : A → A) {k : L} (hk : IsClosedElem e k) :
    piNeg e neg k = piNegClosed e neg k := by
  apply le_antisymm
  · exact sInf_le ⟨k, hk, le_rfl, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨k', _, hk'k, rfl⟩
    refine sSup_le_sSup ?_
    rintro _ ⟨a, hka, rfl⟩
    exact ⟨a, hk'k.trans hka, rfl⟩

/-- `sigmaNeg e neg u` is the supremum of `sigmaNeg e neg o` over open elements `u ≤ o`. -/
theorem sigmaNeg_eq_sSup_open (e : A →o L) (neg : A → A) (u : L) :
    sigmaNeg e neg u = sSup {sigmaNeg e neg o | (o : L) (_ : IsOpenElem e o) (_ : u ≤ o)} := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨o, ho, huo, rfl⟩
    rw [← sigmaNeg_of_isOpenElem e neg ho]
    exact le_sSup ⟨o, ho, huo, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨o, _, huo, rfl⟩
    exact sigmaNeg_antitone e neg huo

/-- `piNeg e neg u` is the infimum of `piNeg e neg k` over closed elements `k ≤ u`. -/
theorem piNeg_eq_sInf_closed (e : A →o L) (neg : A → A) (u : L) :
    piNeg e neg u = sInf {piNeg e neg k | (k : L) (_ : IsClosedElem e k) (_ : k ≤ u)} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨k, _, hku, rfl⟩
    exact piNeg_antitone e neg hku
  · refine le_sInf ?_
    rintro _ ⟨k, hk, hku, rfl⟩
    rw [← piNeg_of_isClosedElem e neg hk]
    exact sInf_le ⟨k, hk, hku, rfl⟩

/-- If `neg : A → A` is antitone and self-adjoint (`neg a ≤ b ↔ neg b ≤ a`), then `sigmaNeg e neg`
is self-adjoint on `L`. -/
theorem sigmaNeg_adj {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (hadj : ∀ a b : A, neg a ≤ b ↔ neg b ≤ a) (u v : L) :
    sigmaNeg e neg u ≤ v ↔ sigmaNeg e neg v ≤ u := by
  suffices h : ∀ x y : L, sigmaNeg e neg x ≤ y → sigmaNeg e neg y ≤ x from
    ⟨h u v, h v u⟩
  intro x y hxy
  rw [he.le_iff_forall_open]
  rintro o ⟨I, hIne, hIdir, rfl⟩ hxo
  refine sSup_le ?_
  rintro _ ⟨o', ⟨I', hI'ne, hI'dir, rfl⟩, hyo', rfl⟩
  have ho_le : sigmaNegOpen e neg (sSup (e '' I)) ≤ sSup (e '' I') := by
    have hsub : sigmaNegOpen e neg (sSup (e '' I)) ≤ sigmaNeg e neg x :=
      le_sSup ⟨sSup (e '' I), ⟨I, hIne, hIdir, rfl⟩, hxo, rfl⟩
    exact hsub.trans (hxy.trans hyo')
  let F₀ : Set A := {a : A | e a ≤ sSup (e '' I)}
  let J : Set A := neg '' F₀
  have hJne : J.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hIne
    exact ⟨neg i₀, ⟨i₀, le_sSup (mem_image_of_mem e hi₀), rfl⟩⟩
  have hJdir : DirectedOn (· ≥ ·) J := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
    obtain ⟨i₁, hi₁, hai₁⟩ := (he.emb_le_sSup_image_iff hIne hIdir a₁).mp ha₁
    obtain ⟨i₂, hi₂, hai₂⟩ := (he.emb_le_sSup_image_iff hIne hIdir a₂).mp ha₂
    obtain ⟨i₃, hi₃, hi₁₃, hi₂₃⟩ := hIdir i₁ hi₁ i₂ hi₂
    refine ⟨neg i₃, ⟨i₃, le_sSup (mem_image_of_mem e hi₃), rfl⟩,
      hneg (hai₁.trans hi₁₃), hneg (hai₂.trans hi₂₃)⟩
  have hJ_eq : sInf (e '' J) = sigmaNegOpen e neg (sSup (e '' I)) := by
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨a, ha, rfl⟩
      exact sInf_le (mem_image_of_mem e ⟨a, ha, rfl⟩)
    · refine le_sInf ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact sInf_le ⟨a, ha, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, i', hi', hni⟩ :=
    he.compact J I' hJne hJdir hI'ne hI'dir (hJ_eq ▸ ho_le)
  have hni' : neg i' ≤ a := (hadj a i').mp hni
  have hle_neg : sigmaNegOpen e neg (sSup (e '' I')) ≤ e (neg i') :=
    sInf_le ⟨i', le_sSup (mem_image_of_mem e hi'), rfl⟩
  exact hle_neg.trans ((e.monotone hni').trans ha)

/-- If `neg` satisfies `a ≤ neg (neg a)` for all `a : A`, then
`u ≤ sigmaNeg e neg (sigmaNeg e neg u)` for all `u : L`. -/
theorem le_sigmaNeg_sigmaNeg {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (hinv : ∀ a : A, a ≤ neg (neg a)) (u : L) :
    u ≤ sigmaNeg e neg (sigmaNeg e neg u) := by
  rw [he.le_iff_forall_closed]
  rintro k ⟨F, hFne, hFdir, rfl⟩ hku
  let J : Set A := {neg f | f ∈ F}
  have hJne : J.Nonempty := hFne.image neg
  have hJdir : DirectedOn (· ≤ ·) J := by
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    obtain ⟨f₃, hf₃, hf₃₁, hf₃₂⟩ := hFdir f₁ hf₁ f₂ hf₂
    exact ⟨neg f₃, ⟨f₃, hf₃, rfl⟩, hneg hf₃₁, hneg hf₃₂⟩
  have h_le_J : sigmaNeg e neg (sInf (e '' F)) ≤ sSup (e '' J) := by
    refine sSup_le ?_
    rintro _ ⟨o, ⟨I, hIne, hIdir, rfl⟩, hFo, rfl⟩
    obtain ⟨f, hfF, i, hiI, hfi⟩ := he.compact F I hFne hFdir hIne hIdir hFo
    have hinf_le : sigmaNegOpen e neg (sSup (e '' I)) ≤ e (neg i) :=
      sInf_le ⟨i, le_sSup (mem_image_of_mem e hiI), rfl⟩
    exact hinf_le.trans
      ((e.monotone (hneg hfi)).trans (le_sSup (mem_image_of_mem e ⟨f, hfF, rfl⟩)))
  have h_sigmaJ : sigmaNegOpen e neg (sSup (e '' J)) ≤
      sigmaNeg e neg (sigmaNeg e neg (sInf (e '' F))) :=
    le_sSup ⟨sSup (e '' J), ⟨J, hJne, hJdir, rfl⟩, h_le_J, rfl⟩
  have hF_le_sigmaJ : sInf (e '' F) ≤ sigmaNegOpen e neg (sSup (e '' J)) := by
    refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, haf⟩ := (he.emb_le_sSup_image_iff hJne hJdir a).mp ha
    exact (sInf_le (mem_image_of_mem e hf)).trans (e.monotone ((hinv f).trans (hneg haf)))
  exact (hF_le_sigmaJ.trans h_sigmaJ).trans (sigmaNeg_antitone e neg (sigmaNeg_antitone e neg hku))

/-- If `neg` is an antitone self-adjoint involution on `A`, then `sigmaNeg e neg` is an
involution on `L`. -/
theorem sigmaNeg_sigmaNeg_eq {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (hadj : ∀ a b : A, neg a ≤ b ↔ neg b ≤ a)
    (hinv : ∀ a : A, neg (neg a) = a) (u : L) :
    sigmaNeg e neg (sigmaNeg e neg u) = u :=
  le_antisymm ((sigmaNeg_adj he hneg hadj u (sigmaNeg e neg u)).mp le_rfl)
    (le_sigmaNeg_sigmaNeg he hneg (fun a ↦ (hinv a).ge) u)

/-- If `neg : A → A` is antitone and dual-self-adjoint (`a ≤ neg b ↔ b ≤ neg a`), then
`piNeg e neg` is dual-self-adjoint on `L`. -/
theorem piNeg_adj {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (hadj : ∀ a b : A, a ≤ neg b ↔ b ≤ neg a) (u v : L) :
    u ≤ piNeg e neg v ↔ v ≤ piNeg e neg u := by
  suffices h : ∀ x y : L, x ≤ piNeg e neg y → y ≤ piNeg e neg x from
    ⟨h u v, h v u⟩
  intro x y hxy
  rw [he.le_iff_forall_closed]
  rintro k ⟨F, hFne, hFdir, rfl⟩ hky
  refine le_sInf ?_
  rintro _ ⟨k', ⟨F', hF'ne, hF'dir, rfl⟩, hk'x, rfl⟩
  have hk'_le : sInf (e '' F') ≤ piNegClosed e neg (sInf (e '' F)) := by
    have hsub : piNeg e neg y ≤ piNegClosed e neg (sInf (e '' F)) :=
      sInf_le ⟨sInf (e '' F), ⟨F, hFne, hFdir, rfl⟩, hky, rfl⟩
    exact hk'x.trans (hxy.trans hsub)
  let I₀ : Set A := {a : A | sInf (e '' F) ≤ e a}
  let J : Set A := neg '' I₀
  have hJne : J.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hFne
    exact ⟨neg f₀, ⟨f₀, sInf_le (mem_image_of_mem e hf₀), rfl⟩⟩
  have hJdir : DirectedOn (· ≤ ·) J := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
    obtain ⟨f₁, hf₁, hf₁a⟩ := (he.sInf_image_le_emb_iff hFne hFdir a₁).mp ha₁
    obtain ⟨f₂, hf₂, hf₂a⟩ := (he.sInf_image_le_emb_iff hFne hFdir a₂).mp ha₂
    obtain ⟨f₃, hf₃, hf₃₁, hf₃₂⟩ := hFdir f₁ hf₁ f₂ hf₂
    refine ⟨neg f₃, ⟨f₃, sInf_le (mem_image_of_mem e hf₃), rfl⟩,
      hneg (hf₃₁.trans hf₁a), hneg (hf₃₂.trans hf₂a)⟩
  have h_eq_J : piNegClosed e neg (sInf (e '' F)) = sSup (e '' J) := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact le_sSup (mem_image_of_mem e ⟨a, ha, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact le_sSup ⟨a, ha, rfl⟩
  obtain ⟨f', hf', _, ⟨a, ha, rfl⟩, hnf⟩ :=
    he.compact F' J hF'ne hF'dir hJne hJdir (hk'_le.trans h_eq_J.le)
  have hnf' : a ≤ neg f' := (hadj f' a).mp hnf
  have hle_neg : e (neg f') ≤ piNegClosed e neg (sInf (e '' F')) :=
    le_sSup ⟨f', sInf_le (mem_image_of_mem e hf'), rfl⟩
  exact (ha.trans (e.monotone hnf')).trans hle_neg

/-- If `neg` satisfies `neg (neg a) ≤ a` for all `a : A`, then `piNeg e neg (piNeg e neg u) ≤ u`
for all `u : L`. -/
theorem piNeg_piNeg_le {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (hinv : ∀ a : A, neg (neg a) ≤ a) (u : L) :
    piNeg e neg (piNeg e neg u) ≤ u := by
  rw [he.le_iff_forall_open]
  rintro o ⟨I, hIne, hIdir, rfl⟩ huo
  let J : Set A := {neg i | i ∈ I}
  have hJne : J.Nonempty := hIne.image neg
  have hJdir : DirectedOn (· ≥ ·) J := by
    rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩
    obtain ⟨i₃, hi₃, hi₁₃, hi₂₃⟩ := hIdir i₁ hi₁ i₂ hi₂
    exact ⟨neg i₃, ⟨i₃, hi₃, rfl⟩, hneg hi₁₃, hneg hi₂₃⟩
  have hJ_le : sInf (e '' J) ≤ piNeg e neg (sSup (e '' I)) := by
    refine le_sInf ?_
    rintro _ ⟨k, ⟨F, hFne, hFdir, rfl⟩, hkI, rfl⟩
    obtain ⟨f, hfF, i, hiI, hfi⟩ := he.compact F I hFne hFdir hIne hIdir hkI
    have h_le_sup : e (neg f) ≤ piNegClosed e neg (sInf (e '' F)) :=
      le_sSup ⟨f, sInf_le (mem_image_of_mem e hfF), rfl⟩
    have hmem : neg i ∈ J := ⟨i, hiI, rfl⟩
    exact ((sInf_le (mem_image_of_mem e hmem)).trans (e.monotone (hneg hfi))).trans h_le_sup
  have h_piJ : piNeg e neg (piNeg e neg (sSup (e '' I))) ≤ piNegClosed e neg (sInf (e '' J)) :=
    sInf_le ⟨sInf (e '' J), ⟨J, hJne, hJdir, rfl⟩, hJ_le, rfl⟩
  have h_piJ_le_I : piNegClosed e neg (sInf (e '' J)) ≤ sSup (e '' I) := by
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨i, hi, rfl⟩, hia⟩ := (he.sInf_image_le_emb_iff hJne hJdir a).mp ha
    exact (e.monotone ((hneg hia).trans (hinv i))).trans (le_sSup (mem_image_of_mem e hi))
  exact (piNeg_antitone e neg (piNeg_antitone e neg huo)).trans (h_piJ.trans h_piJ_le_I)

/-- If `neg` is an antitone dual-self-adjoint involution on `A`, then `piNeg e neg` is an
involution on `L`. -/
theorem piNeg_piNeg_eq {e : A →o L} (he : IsCanonicalExtension e) {neg : A → A}
    (hneg : Antitone neg) (hadj : ∀ a b : A, a ≤ neg b ↔ b ≤ neg a)
    (hinv : ∀ a : A, neg (neg a) = a) (u : L) :
    piNeg e neg (piNeg e neg u) = u :=
  le_antisymm (piNeg_piNeg_le he hneg (fun a ↦ (hinv a).le) u)
    ((piNeg_adj he hneg hadj (piNeg e neg u) u).mp le_rfl)

/-- The `σ`-extension of a map `f : A → L` to `L`, sending `u : L` to
`sSup {sInf {f a | a : A, k ≤ e a} | k : L, IsClosedElem e k ∧ k ≤ u}`. -/
noncomputable def sigmaExt (e : A →o L) (f : A → L) (u : L) : L :=
  sSup {sInf {f a | (a : A) (_ : k ≤ e a)} | (k : L) (_ : IsClosedElem e k) (_ : k ≤ u)}

/-- The `π`-extension of a map `f : A → L` to `L`, sending `u : L` to
`sInf {sSup {f a | a : A, e a ≤ o} | o : L, IsOpenElem e o ∧ u ≤ o}`. -/
noncomputable def piExt (e : A →o L) (f : A → L) (u : L) : L :=
  sInf {sSup {f a | (a : A) (_ : e a ≤ o)} | (o : L) (_ : IsOpenElem e o) (_ : u ≤ o)}

/-- `sigmaExt e f` is monotone. -/
theorem sigmaExt_monotone (e : A →o L) (f : A → L) : Monotone (sigmaExt e f) := by
  intro u v huv
  refine sSup_le_sSup ?_
  rintro _ ⟨k, hk, hku, rfl⟩
  exact ⟨k, hk, hku.trans huv, rfl⟩

/-- `piExt e f` is monotone. -/
theorem piExt_monotone (e : A →o L) (f : A → L) : Monotone (piExt e f) := by
  intro u v huv
  refine sInf_le_sInf ?_
  rintro _ ⟨o, ho, hvo, rfl⟩
  exact ⟨o, ho, huv.trans hvo, rfl⟩

/-- On closed elements `k`, `sigmaExt e f k = sInf {f a | a : A, k ≤ e a}`. -/
theorem sigmaExt_of_isClosedElem (e : A →o L) (f : A → L) {k : L} (hk : IsClosedElem e k) :
    sigmaExt e f k = sInf {f a | (a : A) (_ : k ≤ e a)} := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨k', _, hk'k, rfl⟩
    refine sInf_le_sInf ?_
    rintro _ ⟨a, hka, rfl⟩
    exact ⟨a, hk'k.trans hka, rfl⟩
  · exact le_sSup ⟨k, hk, le_rfl, rfl⟩

/-- On open elements `o`, `piExt e f o = sSup {f a | a : A, e a ≤ o}`. -/
theorem piExt_of_isOpenElem (e : A →o L) (f : A → L) {o : L} (ho : IsOpenElem e o) :
    piExt e f o = sSup {f a | (a : A) (_ : e a ≤ o)} := by
  apply le_antisymm
  · exact sInf_le ⟨o, ho, le_rfl, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨o', _, hoo', rfl⟩
    refine sSup_le_sSup ?_
    rintro _ ⟨a, hao, rfl⟩
    exact ⟨a, hao.trans hoo', rfl⟩

/-- On embedded elements `e a`, `sigmaExt e f (e a) = f a` whenever `f` is monotone. -/
theorem sigmaExt_emb {e : A →o L} (he : IsCanonicalExtension e) {f : A → L} (hf : Monotone f)
    (a : A) : sigmaExt e f (e a) = f a := by
  rw [sigmaExt_of_isClosedElem e f (isClosedElem_emb e a)]
  apply le_antisymm
  · exact sInf_le ⟨a, le_rfl, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨b, hab, rfl⟩
    exact hf (he.le_iff_le.mp hab)

/-- On embedded elements `e a`, `piExt e f (e a) = f a` whenever `f` is monotone. -/
theorem piExt_emb {e : A →o L} (he : IsCanonicalExtension e) {f : A → L} (hf : Monotone f)
    (a : A) : piExt e f (e a) = f a := by
  rw [piExt_of_isOpenElem e f (isOpenElem_emb e a)]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨b, hba, rfl⟩
    exact hf (he.le_iff_le.mp hba)
  · exact le_sSup ⟨a, le_rfl, rfl⟩

/-- `sigmaExt e f u` is the supremum of `sigmaExt e f k` over closed elements `k ≤ u`. -/
theorem sigmaExt_eq_sSup_closed (e : A →o L) (f : A → L) (u : L) :
    sigmaExt e f u = sSup {sigmaExt e f k | (k : L) (_ : IsClosedElem e k) (_ : k ≤ u)} := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨k, hk, hku, rfl⟩
    rw [← sigmaExt_of_isClosedElem e f hk]
    exact le_sSup ⟨k, hk, hku, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨k, _, hku, rfl⟩
    exact sigmaExt_monotone e f hku

/-- `piExt e f u` is the infimum of `piExt e f o` over open elements `u ≤ o`. -/
theorem piExt_eq_sInf_open (e : A →o L) (f : A → L) (u : L) :
    piExt e f u = sInf {piExt e f o | (o : L) (_ : IsOpenElem e o) (_ : u ≤ o)} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨o, _, huo, rfl⟩
    exact piExt_monotone e f huo
  · refine le_sInf ?_
    rintro _ ⟨o, ho, huo, rfl⟩
    rw [← piExt_of_isOpenElem e f ho]
    exact sInf_le ⟨o, ho, huo, rfl⟩

end Extensions

end Order
