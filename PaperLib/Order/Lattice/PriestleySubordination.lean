/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.SubordinationAlgebra

/-!
# Priestley Subordination Spaces and Canonical-Extension Duality

This module develops the Priestley-space and canonical-extension duals of subordination relations
on distributive lattices:

- The dual accessibility relation `Order.PrimeFilterRel r P Q` (`r[P] ⊆ Q`) on prime filters of a
  distributive lattice `A`.
- The order-reversing bijection `Order.pfilterClosed` / `Order.closedPFilter` between prime filters
  of a bounded distributive lattice `A` and completely join-prime elements of any canonical
  extension `e : A →o L`.
- The isomorphism between the prime-filter subordination space `(X(A), R_≺)` and the
  join-prime subordination space `(J^∞(A^δ), R_≺)` (`Order.primeFilterRel_iff_joinPrimeRel`).
- The dual order-reversing correspondence `Order.pfilterOpen` between prime filters of `A` and
  completely meet-prime open elements of `L`, together with the characterization of `subordBox` on
  completely meet-prime elements (`Order.subordBox_piExt_pfilterOpen_le_iff`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Order.PrimeFilterRel`: dual accessibility relation `r[P] ⊆ Q` on `Order.PFilter A`.
- `Order.JoinPrimeRel`: dual accessibility relation `i ≤ Diamond^σ j` on `L`.
- `Order.pfilterClosed`, `Order.closedPFilter`: order-reversing correspondence between prime
  filters of a bounded distributive lattice and completely join-prime elements of its canonical
  extension.
- `Order.pfilterOpen`: map sending each prime filter `P` to the completely meet-prime open
  element `sSup (e '' Pᶜ)`.

## Main results

- `Order.completeSupPrime_pfilterClosed`, `Order.isPrime_closedPFilter`,
  `Order.closedPFilter_pfilterClosed`, `Order.pfilterClosed_closedPFilter`: order-reversing
  bijection between prime filters of `A` and completely join-prime elements of `L`.
- `Order.primeFilterRel_iff_joinPrimeRel`: isomorphism between the prime-filter and join-prime
  subordination relations.
- `Order.completeInfPrime_pfilterOpen`, `Order.emb_le_pfilterOpen_iff`, `Order.pfilterOpen_le_iff`:
  completely meet-prime open correspondence for prime filters.
- `Order.subordBox_piExt_pfilterOpen_le_iff`: dual characterization `Box^π m_Q ≤ m_P ↔ r[P] ⊆ Q`.

## References

- S. A. Celani, *Subordinations on Bounded Distributive Lattices*, Order **39** (2022),
  267–288, `doi:10.1007/s11083-021-09580-5`.
- A. De Domenico, A. Farjami, K. Manoorkar, A. Palmigiano, M. Panettiere, and X. Wang,
  *Subordination Algebras as Semantic Environment of Input/Output Logic*, Lecture Notes in Computer
  Science, Springer, 2022, `doi:10.1007/978-3-031-15298-6_21`.
- M. Gehrke and J. Harding, *Bounded Lattice Expansions*, J. Algebra **238** (2001), 345–371,
  `doi:10.1006/jabr.2000.8622`.
- G. Bezhanishvili, *Lattice subordinations and Priestley duality*, Algebra Universalis **70**
  (2013), 1–16, `doi:10.1007/s00012-013-0253-0`.

## Tags

subordination algebra, Priestley duality, prime filter, canonical extension, completely join-prime,
completely meet-prime
-/

public section

open Set

universe u v

namespace Order

/-! ### Prime-filter and join-prime subordination relations -/

section Relations

variable {A : Type u} {L : Type v} [PartialOrder A] [CompleteLattice L]

/-- The Priestley dual accessibility relation `R_r` on `Order.PFilter A`, defined by
`r[P] ⊆ Q`. -/
@[expose]
def PrimeFilterRel (r : A → A → Prop) (P Q : Order.PFilter A) : Prop :=
  subordSetImage r (P : Set A) ⊆ (Q : Set A)

/-- The canonical-extension dual accessibility relation on `L`, defined by
`i ≤ Diamond^σ j`. -/
@[expose]
def JoinPrimeRel (e : A →o L) (r : A → A → Prop) (j i : L) : Prop :=
  i ≤ sigmaExt e (subordDiamond e r) j

/-- Elementwise characterization of `PrimeFilterRel`. -/
lemma primeFilterRel_iff {r : A → A → Prop} {P Q : Order.PFilter A} :
    PrimeFilterRel r P Q ↔ ∀ ⦃a b : A⦄, a ∈ P → r a b → b ∈ Q := by
  refine ⟨fun h a b ha hab ↦ h (mem_subordSetImage_iff.mpr ⟨a, ha, hab⟩), fun h b hb ↦ ?_⟩
  obtain ⟨a, ha, hab⟩ := mem_subordSetImage_iff.mp hb
  exact h ha hab

/-- Definitional characterization of `JoinPrimeRel`. -/
lemma joinPrimeRel_iff {e : A →o L} {r : A → A → Prop} {j i : L} :
    JoinPrimeRel e r j i ↔ i ≤ sigmaExt e (subordDiamond e r) j :=
  Iff.rfl

end Relations

/-! ### Prime filters and completely join-prime elements in canonical extensions -/

section JoinPrimeDuality

variable {A : Type u} {L : Type v} [DistribLattice A] [CompleteLattice L]

/-- The closed element `j_P = sInf (e '' P)` associated with a filter `P` of `A`. -/
@[expose]
noncomputable def pfilterClosed (e : A →o L) (P : Order.PFilter A) : L :=
  sInf (e '' (P : Set A))

/-- For every prime filter `P` of a distributive lattice `A`, `pfilterClosed e P` is completely
join-prime in any canonical extension `e : A →o L`. -/
theorem completeSupPrime_pfilterClosed {e : A →o L} (he : IsCanonicalExtension e)
    {P : Order.PFilter A} (hP : P.IsPrime) :
    CompleteSupPrime (pfilterClosed e P) := by
  classical
  intro S hS
  by_contra! hnot
  -- Step 1: By open density, separate each `s ∈ S` from `j_P` by an open element disjoint from `P`.
  have hex : ∀ s ∈ S, ∃ I : Set A, I.Nonempty ∧ DirectedOn (· ≤ ·) I ∧
      s ≤ sSup (e '' I) ∧ Disjoint (P : Set A) I := by
    intro s hs
    have hns : ¬ pfilterClosed e P ≤ s := hnot s hs
    rw [he.le_iff_forall_open] at hns
    push Not at hns
    obtain ⟨o, ho, hso, hPo⟩ := hns
    obtain ⟨I, hIne, hIdir, rfl⟩ := isOpenElem_iff.mp ho
    refine ⟨I, hIne, hIdir, hso, Set.disjoint_left.mpr fun a haP haI ↦ hPo ?_⟩
    exact (sInf_le (mem_image_of_mem e haP)).trans (le_sSup (mem_image_of_mem e haI))
  choose I hIne hIdir hSI hPdisj using hex
  -- Step 2: Handle `S = ∅` via properness of `P` and compactness.
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [sSup_empty] at hS
    obtain ⟨b, hbP⟩ := hP.compl_ideal.toIdeal.nonempty
    have hle : sInf (e '' (P : Set A)) ≤ sSup (e '' {b}) := hS.trans (by simp)
    obtain ⟨a, haP, c, hc, hac⟩ := he.compact (P : Set A) {b} P.nonempty P.directed
      (singleton_nonempty b) (directedOn_singleton b) hle
    rw [mem_singleton_iff] at hc
    exact hbP (P.mem_of_le (hc ▸ hac) haP)
  -- Step 3: For `S.Nonempty`, take finite-join closure of `⋃ s, I s` and apply compactness.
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
    have hsupNotP : s.sup' hsne id ∉ P :=
      Finset.sup'_mem (P : Set A)ᶜ (fun _ hx _ hy ↦ hP.compl_ideal.toIdeal.sup_mem hx hy)
        s hsne id fun u hu ↦ hUnotP u (hsU u hu)
    exact hsupNotP (P.mem_of_le (hab.trans hbs) haP)

/-- `pfilterClosed e` is antitone. -/
theorem pfilterClosed_antitone (e : A →o L) : Antitone (pfilterClosed e) :=
  fun _ _ hPQ ↦ sInf_le_sInf (image_mono hPQ)

/-- For a filter `P` and element `a : A`, `pfilterClosed e P ≤ e a ↔ a ∈ P`. -/
theorem pfilterClosed_le_emb_iff {e : A →o L} (he : IsCanonicalExtension e)
    (P : Order.PFilter A) (a : A) :
    pfilterClosed e P ≤ e a ↔ a ∈ P := by
  refine ⟨fun hle ↦ ?_, fun haP ↦ sInf_le (mem_image_of_mem e haP)⟩
  obtain ⟨p, hpP, hpa⟩ := (he.sInf_image_le_emb_iff P.nonempty P.directed a).mp hle
  exact P.mem_of_le hpa hpP

/-- For any two filters `P, Q` of `A`, `pfilterClosed e Q ≤ pfilterClosed e P ↔ P ≤ Q`. -/
theorem pfilterClosed_le_iff {e : A →o L} (he : IsCanonicalExtension e)
    (P Q : Order.PFilter A) :
    pfilterClosed e Q ≤ pfilterClosed e P ↔ P ≤ Q := by
  refine ⟨fun hle a haP ↦ ?_, fun hPQ ↦ pfilterClosed_antitone e hPQ⟩
  exact (pfilterClosed_le_emb_iff he Q a).mp (hle.trans (sInf_le (mem_image_of_mem e haP)))

/-- For `j : L` in a canonical extension `e : A →o L` of a bounded distributive lattice,
`closedPFilter he j = {a : A | j ≤ e a}` is the associated filter of `A` (which is prime
whenever `j` is completely join-prime). -/
@[expose]
def closedPFilter [BoundedOrder A] {e : A →o L} (he : IsCanonicalExtension e) (j : L) :
    Order.PFilter A :=
  Order.IsPFilter.toPFilter
    (Order.IsPFilter.of_def (F := {a : A | j ≤ e a})
      ⟨⊤, le_top.trans he.map_top.ge⟩
      (fun a ha b hb ↦
        ⟨a ⊓ b, (le_inf ha hb).trans (he.map_inf a b).ge, inf_le_left, inf_le_right⟩)
      (fun hab ha ↦ ha.trans (e.monotone hab)))

/-- Membership characterization of `closedPFilter`. -/
@[simp]
lemma mem_closedPFilter_iff [BoundedOrder A] {e : A →o L} (he : IsCanonicalExtension e)
    {j : L} {a : A} :
    a ∈ closedPFilter he j ↔ j ≤ e a :=
  Iff.rfl

/-- When `j : L` is completely join-prime in a canonical extension of a bounded distributive
lattice, `closedPFilter he j` is a prime filter of `A`. -/
theorem isPrime_closedPFilter [BoundedOrder A] {e : A →o L} (he : IsCanonicalExtension e)
    {j : L} (hj : CompleteSupPrime j) :
    (closedPFilter he j).IsPrime := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro a b hab ha hle
    exact ha (hle.trans (e.monotone hab))
  · refine ⟨⊥, fun hbot ↦ ?_⟩
    exact hj.ne_bot (le_bot_iff.mp (by simpa [he.map_bot] using hbot))
  · intro a ha b hb
    refine ⟨a ⊔ b, fun hsup ↦ ?_, le_sup_left, le_sup_right⟩
    change j ≤ e (a ⊔ b) at hsup
    rw [he.map_sup, ← sSup_pair] at hsup
    obtain ⟨x, hx, hjx⟩ := hj {e a, e b} hsup
    rcases hx with rfl | rfl
    · exact ha hjx
    · exact hb hjx

/-- `closedPFilter he (pfilterClosed e P) = P` for every filter `P`. -/
@[simp]
theorem closedPFilter_pfilterClosed [BoundedOrder A] {e : A →o L} (he : IsCanonicalExtension e)
    (P : Order.PFilter A) :
    closedPFilter he (pfilterClosed e P) = P := by
  ext a
  exact pfilterClosed_le_emb_iff he P a

/-- `pfilterClosed e (closedPFilter he j) = j` for every completely join-prime `j : L`. -/
@[simp]
theorem pfilterClosed_closedPFilter [BoundedOrder A] {e : A →o L} (he : IsCanonicalExtension e)
    {j : L} (hj : CompleteSupPrime j) :
    pfilterClosed e (closedPFilter he j) = j := by
  apply le_antisymm
  · rw [he.le_iff_forall_open]
    rintro o ho hjo
    obtain ⟨I, _, _, rfl⟩ := isOpenElem_iff.mp ho
    obtain ⟨_, ⟨a, haI, rfl⟩, hja⟩ := hj (e '' I) hjo
    have haMem : a ∈ (closedPFilter he j : Set A) := hja
    exact (sInf_le (mem_image_of_mem e haMem)).trans (le_sSup (mem_image_of_mem e haI))
  · refine le_sInf ?_
    rintro _ ⟨a, hja, rfl⟩
    exact hja

/-- Isomorphism between the prime-filter subordination relation `PrimeFilterRel r P Q` and the
canonical-extension join-prime relation `JoinPrimeRel e r (pfilterClosed e P) (pfilterClosed e Q)`
under `(SI)`. -/
theorem primeFilterRel_iff_joinPrimeRel {e : A →o L} (he : IsCanonicalExtension e)
    {r : A → A → Prop} (hsi : SubordSI r) (P Q : Order.PFilter A) :
    PrimeFilterRel r P Q ↔ JoinPrimeRel e r (pfilterClosed e P) (pfilterClosed e Q) := by
  rw [JoinPrimeRel, pfilterClosed, pfilterClosed,
    subordDiamond_sigmaExt_eq he hsi P.nonempty P.directed, le_sInf_iff]
  refine ⟨fun hsub ↦ ?_, fun hle b hb ↦ ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact (pfilterClosed_le_emb_iff he Q b).mpr (hsub hb)
  · exact (pfilterClosed_le_emb_iff he Q b).mp (hle (e b) (mem_image_of_mem e hb))

end JoinPrimeDuality

/-! ### Prime filters and completely meet-prime open elements in canonical extensions -/

section MeetPrimeDuality

variable {A : Type u} {L : Type v} [DistribLattice A] [CompleteLattice L]

/-- The open element `m_P = sSup (e '' Pᶜ)` associated with a prime filter `P` of `A`. -/
@[expose]
noncomputable def pfilterOpen (e : A →o L) (P : Order.PFilter A) : L :=
  sSup (e '' (P : Set A)ᶜ)

/-- For every prime filter `P` of a distributive lattice `A`, `pfilterOpen e P` is completely
meet-prime in any canonical extension `e : A →o L`. -/
theorem completeInfPrime_pfilterOpen {e : A →o L} (he : IsCanonicalExtension e)
    {P : Order.PFilter A} (hP : P.IsPrime) :
    CompleteInfPrime (pfilterOpen e P) := by
  classical
  intro S hS
  by_contra! hnot
  -- Step 1: By closed density, separate each `s ∈ S` from `m_P` by a closed element inside `P`.
  have hex : ∀ s ∈ S, ∃ F : Set A, F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧
      sInf (e '' F) ≤ s ∧ F ⊆ (P : Set A) := by
    intro s hs
    have hns : ¬ s ≤ pfilterOpen e P := hnot s hs
    rw [he.le_iff_forall_closed] at hns
    push Not at hns
    obtain ⟨k, hk, hks, hkP⟩ := hns
    obtain ⟨F, hFne, hFdir, rfl⟩ := isClosedElem_iff.mp hk
    refine ⟨F, hFne, hFdir, hks, fun a haF ↦ ?_⟩
    by_contra haP
    exact hkP ((sInf_le (mem_image_of_mem e haF)).trans (le_sSup (mem_image_of_mem e haP)))
  choose F hFne hFdir hFS hFP using hex
  -- Step 2: Handle `S = ∅` via nonemptiness of `P`, up-directedness of `Pᶜ`, and compactness.
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [sInf_empty] at hS
    obtain ⟨a, haP⟩ := P.nonempty
    have hle : sInf (e '' {a}) ≤ sSup (e '' (P : Set A)ᶜ) := le_top.trans hS
    obtain ⟨x, hx, b, hb, hxb⟩ := he.compact {a} (P : Set A)ᶜ (singleton_nonempty a)
      (directedOn_singleton a) hP.compl_ideal.toIdeal.nonempty hP.compl_ideal.toIdeal.directed hle
    rw [mem_singleton_iff] at hx
    exact hb (P.mem_of_le (hx ▸ hxb) haP)
  -- Step 3: For `S.Nonempty`, take finite-meet closure of `⋃ s, F s` and apply compactness.
  · let U : Set A := ⋃ s : S, F s.1 s.2
    have hUne : U.Nonempty :=
      let ⟨a, ha⟩ := hFne s₀ hs₀
      ⟨a, mem_iUnion.mpr ⟨⟨s₀, hs₀⟩, ha⟩⟩
    have hUP : ∀ u ∈ U, u ∈ P := by
      rintro u ⟨_, ⟨s, rfl⟩, hu⟩
      exact hFP s.1 s.2 hu
    let J : Set A := {x : A | ∃ (s : Finset A) (hsne : s.Nonempty),
      (∀ u ∈ s, u ∈ U) ∧ s.inf' hsne id ≤ x}
    have hJne : J.Nonempty := by
      obtain ⟨u, hu⟩ := hUne
      exact ⟨u, {u}, Finset.singleton_nonempty u, by simpa using hu, by simp⟩
    have hJdir : DirectedOn (· ≥ ·) J := by
      rintro x ⟨s₁, hs₁ne, hs₁U, hx⟩ y ⟨s₂, hs₂ne, hs₂U, hy⟩
      refine ⟨(s₁ ∪ s₂).inf' (hs₁ne.mono Finset.subset_union_left) id,
        ⟨s₁ ∪ s₂, hs₁ne.mono Finset.subset_union_left, fun u hu ↦ ?_, le_rfl⟩,
        (Finset.inf'_mono id Finset.subset_union_left hs₁ne).trans hx,
        (Finset.inf'_mono id Finset.subset_union_right hs₂ne).trans hy⟩
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · exact hs₁U u hu₁
      · exact hs₂U u hu₂
    have hle : sInf (e '' J) ≤ sSup (e '' (P : Set A)ᶜ) := by
      refine (le_sInf fun s hs ↦ (sInf_le_sInf ?_).trans (hFS s hs)).trans hS
      rintro _ ⟨a, ha, rfl⟩
      refine mem_image_of_mem e ⟨{a}, Finset.singleton_nonempty a, ?_, by simp⟩
      intro u hu
      rw [Finset.mem_singleton] at hu
      exact hu ▸ mem_iUnion.mpr ⟨⟨s, hs⟩, ha⟩
    obtain ⟨a, ⟨s, hsne, hsU, hsa⟩, b, hb, hab⟩ :=
      he.compact J (P : Set A)ᶜ hJne hJdir hP.compl_ideal.toIdeal.nonempty
        hP.compl_ideal.toIdeal.directed hle
    have hinfP : s.inf' hsne id ∈ P :=
      Finset.inf'_mem (P : Set A) (fun _ hx _ hy ↦ P.inf_mem hx hy) s hsne id
        fun u hu ↦ hUP u (hsU u hu)
    exact hb (P.mem_of_le (hsa.trans hab) hinfP)

/-- For a prime filter `P` and element `a : A`, `e a ≤ pfilterOpen e P ↔ a ∉ P`. -/
theorem emb_le_pfilterOpen_iff {e : A →o L} (he : IsCanonicalExtension e)
    {P : Order.PFilter A} (hP : P.IsPrime) (a : A) :
    e a ≤ pfilterOpen e P ↔ a ∉ P := by
  refine ⟨fun hle ↦ ?_, fun ha ↦ le_sSup (mem_image_of_mem e ha)⟩
  obtain ⟨b, hb, hab⟩ := (he.emb_le_sSup_image_iff hP.compl_ideal.toIdeal.nonempty
    hP.compl_ideal.toIdeal.directed a).mp hle
  exact fun haP ↦ hb (P.mem_of_le hab haP)

/-- `pfilterOpen e` is antitone. -/
theorem pfilterOpen_antitone (e : A →o L) : Antitone (pfilterOpen e) :=
  fun _ _ hPQ ↦ sSup_le_sSup (image_mono (compl_subset_compl.mpr hPQ))

/-- For prime filters `P, Q`, `pfilterOpen e Q ≤ pfilterOpen e P ↔ P ≤ Q`. -/
theorem pfilterOpen_le_iff {e : A →o L} (he : IsCanonicalExtension e)
    {P Q : Order.PFilter A} (hP : P.IsPrime) :
    pfilterOpen e Q ≤ pfilterOpen e P ↔ P ≤ Q := by
  refine ⟨fun hle a haP ↦ ?_, fun hPQ ↦ pfilterOpen_antitone e hPQ⟩
  by_contra haQ
  have hle' : e a ≤ pfilterOpen e P := (le_sSup (mem_image_of_mem e haQ)).trans hle
  exact (emb_le_pfilterOpen_iff he hP a).mp hle' haP

/-- Dual characterization of `subordBox` on meet-prime open elements: under `(WO)`, for prime
filters `P, Q`,
`piExt e (subordBox e r) (pfilterOpen e Q) ≤ pfilterOpen e P ↔ PrimeFilterRel r P Q`. -/
theorem subordBox_piExt_pfilterOpen_le_iff {e : A →o L} (he : IsCanonicalExtension e)
    {r : A → A → Prop} (hwo : SubordWO r) {P Q : Order.PFilter A}
    (hP : P.IsPrime) (hQ : Q.IsPrime) :
    piExt e (subordBox e r) (pfilterOpen e Q) ≤ pfilterOpen e P ↔ PrimeFilterRel r P Q := by
  rw [pfilterOpen, subordBox_piExt_eq he hwo (U := (Q : Set A)ᶜ)
    hQ.compl_ideal.toIdeal.nonempty hQ.compl_ideal.toIdeal.directed, sSup_le_iff]
  refine ⟨fun hle b hb ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨a, haP, hab⟩ := mem_subordSetImage_iff.mp hb
    by_contra hbQ
    have ha_le : e a ≤ pfilterOpen e P :=
      hle (e a) (mem_image_of_mem e (mem_subordSetPreimage_iff.mpr ⟨b, hbQ, hab⟩))
    exact (emb_le_pfilterOpen_iff he hP a).mp ha_le haP
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hbQ, hab⟩ := mem_subordSetPreimage_iff.mp ha
    exact (emb_le_pfilterOpen_iff he hP a).mpr fun haP ↦
      hbQ (hsub (mem_subordSetImage_iff.mpr ⟨a, haP, hab⟩))

end MeetPrimeDuality

end Order
