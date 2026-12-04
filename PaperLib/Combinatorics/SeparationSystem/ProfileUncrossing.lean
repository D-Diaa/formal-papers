module

public import PaperLib.Combinatorics.SeparationSystem.SubmodularUniverse

/-!
# Bundled Order-`k` Profiles, Efficiency, and Corner Uncrossing

Bundled order-bounded profiles (`Combinatorics.ProfileOf`) over `Combinatorics.SubmodularUniverse`,
restriction `ProfileOf.induce`, profile classes (`IsRegular`, `IsClosed`, `IsHereditarilyClosed`,
`IsRobust`), separation distinguishing and minimum-order efficiency (`Distinguishes`,
`Distinguishable`, `EfficientlyDistinguishes`, `EfficientlyDistinguishesSet`), the Diestel--
Hundertmark--Lemanczyk corner uncrossing theorem (`efficientlyDistinguishes_corner_of_lt`), and a
concrete finite submodular universe benchmark on `Set (Fin 3)`.

## Main declarations

- `Combinatorics.ProfileOf`, `Combinatorics.ProfileOf.emptyProfile`,
  `Combinatorics.ProfileOf.induce`: bundled `(order, seps)` pairs with induction to smaller orders.
- `Combinatorics.ProfileOf.IsRegular`, `Combinatorics.ProfileOf.IsClosed`,
  `Combinatorics.ProfileOf.IsHereditarilyClosed`, `Combinatorics.ProfileOf.IsRobust`,
  `Combinatorics.ProfileOf.IsClosed.isHereditarilyClosed_of_isOrderBoundedChainClosed`: regularity,
  chain-closedness, hereditary closedness, and robustness of bundled profiles.
- `Combinatorics.ProfileOf.Distinguishes`, `Combinatorics.ProfileOf.Distinguishable`,
  `Combinatorics.ProfileOf.EfficientlyDistinguishes`,
  `Combinatorics.ProfileOf.EfficientlyDistinguishesSet`,
  `Combinatorics.ProfileOf.exists_distinguishes_of_order_eq_of_ne`,
  `Combinatorics.ProfileOf.exists_efficientlyDistinguishes_of_distinguishable`: distinguishing and
  minimum-order efficiency predicates.
- `Combinatorics.ProfileOf.efficientlyDistinguishes_corner_of_lt`: corner uncrossing theorem
  (Lemma 3.6 of Diestel, Hundertmark, and Lemanczyk, *Combinatorica* 39 (2019), 37--75).
- `Combinatorics.ProfileOf.finThreeOrd`, `Combinatorics.ProfileOf.finThreeSubmodularUniverse`,
  `Combinatorics.ProfileOf.finThreeProfileZero`, `Combinatorics.ProfileOf.finThreeProfileOne`,
  `Combinatorics.ProfileOf.finThreeSubmodularUniverse_spec`: finite benchmark on `Set (Fin 3)`.
-/

public section

namespace Combinatorics

/-- Bundled profile `(order, seps)` of a submodular separation universe `U`, pairing an order
bound `order : ℕ` with an order-`order` profile `seps : Set U`. -/
structure ProfileOf (U : Type*) [SubmodularUniverse U] where
  /-- Order `k` of the profile (orienting `SubmodularUniverse.ordSubsys U order`). -/
  order : ℕ
  /-- Underlying set of oriented separations of order `< order`. -/
  seps : Set U
  /-- Proof that `seps` is a profile of `SubmodularUniverse.ordSubsys U order`. -/
  isOrderProfile : SubmodularUniverse.IsOrderProfile order seps

namespace ProfileOf

section CoreAPI

variable {U : Type*} [SubmodularUniverse U]

/-- Membership of separations in a bundled profile `P : ProfileOf U`. -/
instance instMembership : Membership U (ProfileOf U) where
  mem P s := s ∈ P.seps

/-- Coercion of a bundled profile `P : ProfileOf U` to its underlying set `P.seps : Set U`. -/
@[coe, expose]
def toSet (P : ProfileOf U) : Set U := P.seps

/-- `CoeOut` instance from `ProfileOf U` to `Set U`. -/
instance instCoeOutSet : CoeOut (ProfileOf U) (Set U) where
  coe := toSet

@[simp, grind =] lemma mem_toSet_iff {P : ProfileOf U} {s : U} : s ∈ (P : Set U) ↔ s ∈ P := by rfl

@[simp] lemma mem_seps_iff {P : ProfileOf U} {s : U} : s ∈ P.seps ↔ s ∈ P := by rfl

lemma coe_seps (P : ProfileOf U) : P.seps = (P : Set U) := by rfl

@[ext]
theorem ext {P Q : ProfileOf U} (ho : P.order = Q.order) (hs : ∀ s : U, s ∈ P ↔ s ∈ Q) :
    P = Q := by
  cases P; cases Q; cases ho; congr; exact Set.ext hs

theorem isProfile (P : ProfileOf U) :
    SeparationLattice.IsProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U) :=
  SubmodularUniverse.isOrderProfile_iff.mp P.isOrderProfile

theorem isConsistentOrientation (P : ProfileOf U) :
    IsConsistentOrientation (P : Set U) :=
  P.isProfile.isConsistentOrientation

theorem isOrientation (P : ProfileOf U) :
    IsOrientation (SubmodularUniverse.ordSubsys U P.order) (P : Set U) :=
  P.isProfile.isOrientation

theorem ord_lt {P : ProfileOf U} {s : U} (hs : s ∈ P) : SubmodularUniverse.ord s < P.order :=
  SubmodularUniverse.mem_ordSubsys_iff.mp (P.isProfile.subset hs)

theorem mem_or_rev_mem (P : ProfileOf U) {s : U} (hs : SubmodularUniverse.ord s < P.order) :
    s ∈ P ∨ SeparationOrder.rev s ∈ P :=
  P.isOrientation.mem_or_rev_mem (SubmodularUniverse.mem_ordSubsys_iff.mpr hs)

theorem rev_notMem (P : ProfileOf U) {s : U} (hs : s ∈ P) : SeparationOrder.rev s ∉ P :=
  P.isOrientation.toIsPartialOrientation hs

theorem rev_mem_iff (P : ProfileOf U) {s : U} (hs : SubmodularUniverse.ord s < P.order) :
    SeparationOrder.rev s ∈ P ↔ s ∉ P :=
  P.isOrientation.rev_mem_iff (SubmodularUniverse.mem_ordSubsys_iff.mpr hs)

theorem not_isDegenerate_of_ord_lt (P : ProfileOf U) {s : U}
    (hs : SubmodularUniverse.ord s < P.order) : ¬ SeparationOrder.IsDegenerate s :=
  P.isProfile.not_isDegenerate (SubmodularUniverse.mem_ordSubsys_iff.mpr hs)

theorem not_isDegenerate_of_mem {P : ProfileOf U} {s : U} (hs : s ∈ P) :
    ¬ SeparationOrder.IsDegenerate s :=
  P.not_isDegenerate_of_ord_lt (P.ord_lt hs)

theorem mem_of_le_of_ne_rev (P : ProfileOf U) {s t : U}
    (hs : SubmodularUniverse.ord s < P.order) (ht : t ∈ P) (hst : s ≤ t)
    (hne : s ≠ SeparationOrder.rev t) : s ∈ P :=
  (isConsistentOrientation_iff_mem_of_le_of_ne_rev
    (SubmodularUniverse.isRevClosed_ordSubsys P.order) P.isOrientation).mp
    P.isConsistentOrientation (SubmodularUniverse.mem_ordSubsys_iff.mpr hs) ht hst hne

theorem sup_mem {P : ProfileOf U} {s t : U} (hs : s ∈ P) (ht : t ∈ P)
    (hsup : SubmodularUniverse.ord (s ⊔ t) < P.order) : s ⊔ t ∈ P :=
  P.isProfile.sup_mem hs ht (SubmodularUniverse.mem_ordSubsys_iff.mpr hsup)

theorem eq_of_order_zero {P Q : ProfileOf U} (hP : P.order = 0) (hQ : Q.order = 0) : P = Q :=
  ext (hP.trans hQ.symm) fun _ ↦
    ⟨fun hs ↦ False.elim (Nat.not_lt_zero _ (hP ▸ P.ord_lt hs)),
     fun hs ↦ False.elim (Nat.not_lt_zero _ (hQ ▸ Q.ord_lt hs))⟩

variable (U) in
/-- The unique profile of order `0` in `U`, whose separation set is `∅`. -/
@[expose]
def emptyProfile : ProfileOf U where
  order := 0
  seps := ∅
  isOrderProfile := (SubmodularUniverse.isOrderProfile_zero_iff ∅).mpr rfl

@[simp] lemma order_emptyProfile : (emptyProfile U).order = 0 := by rfl

@[simp] lemma notMem_emptyProfile (s : U) : s ∉ emptyProfile U := Set.notMem_empty s

/-- Induce an `l`-profile from a `P.order`-profile `P` for `l ≤ P.order` by intersecting `P` with
`SubmodularUniverse.ordSubsys U l`. -/
@[expose]
def induce (P : ProfileOf U) (l : ℕ) (hl : l ≤ P.order) : ProfileOf U where
  order := l
  seps := (P : Set U) ∩ SubmodularUniverse.ordSubsys U l
  isOrderProfile := SubmodularUniverse.isOrderProfile_iff.mpr
    (P.isProfile.inter (SubmodularUniverse.isRevClosed_ordSubsys l)
      (SubmodularUniverse.ordSubsys_mono hl))

@[simp]
lemma order_induce (P : ProfileOf U) (l : ℕ) (hl : l ≤ P.order) : (P.induce l hl).order = l := by
  rfl

lemma seps_induce (P : ProfileOf U) (l : ℕ) (hl : l ≤ P.order) :
    (P.induce l hl).seps = (P : Set U) ∩ SubmodularUniverse.ordSubsys U l := by rfl

@[simp, grind =]
lemma mem_induce_iff {P : ProfileOf U} {l : ℕ} {hl : l ≤ P.order} {s : U} :
    s ∈ P.induce l hl ↔ s ∈ P ∧ SubmodularUniverse.ord s < l :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, Set.mem_univ _, h₂⟩⟩

@[simp]
lemma induce_self (P : ProfileOf U) (hl : P.order ≤ P.order := le_rfl) :
    P.induce P.order hl = P :=
  ext rfl fun _ ↦ ⟨fun h ↦ (mem_induce_iff.mp h).1, fun h ↦ mem_induce_iff.mpr ⟨h, P.ord_lt h⟩⟩

@[simp]
lemma induce_induce (P : ProfileOf U) {l m : ℕ} (hl : l ≤ P.order) (hm : m ≤ l) :
    (P.induce l hl).induce m hm = P.induce m (hm.trans hl) :=
  ext rfl fun _ ↦
    ⟨fun h ↦ mem_induce_iff.mpr ⟨(mem_induce_iff.mp (mem_induce_iff.mp h).1).1,
      (mem_induce_iff.mp h).2⟩,
     fun h ↦ mem_induce_iff.mpr ⟨mem_induce_iff.mpr ⟨(mem_induce_iff.mp h).1,
      lt_of_lt_of_le (mem_induce_iff.mp h).2 hm⟩, (mem_induce_iff.mp h).2⟩⟩

theorem induce_zero_eq_emptyProfile (P : ProfileOf U) (h0 : 0 ≤ P.order := Nat.zero_le _) :
    P.induce 0 h0 = emptyProfile U := eq_of_order_zero rfl rfl

end CoreAPI

section ProfileClasses

variable {U : Type*} [SubmodularUniverse U]

/-- A bundled profile `P : ProfileOf U` is *regular* if it contains no co-small separations. -/
def IsRegular (P : ProfileOf U) : Prop :=
  SeparationLattice.IsRegularProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U)

lemma isRegular_def (P : ProfileOf U) :
    P.IsRegular ↔
      SeparationLattice.IsRegularProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U) :=
  by rfl

@[simp, grind =]
lemma isRegular_iff {P : ProfileOf U} :
    P.IsRegular ↔
      SeparationLattice.IsRegularProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U) :=
  by rfl

theorem IsRegular.not_isCoSmall {P : ProfileOf U} (hP : P.IsRegular) {s : U} (hs : s ∈ P) :
    ¬ SeparationOrder.IsCoSmall s := (isRegular_iff.mp hP).not_isCoSmall hs

theorem IsRegular.mem_of_le {P : ProfileOf U} (hP : P.IsRegular) {s t : U}
    (hs : SubmodularUniverse.ord s < P.order) (ht : t ∈ P) (hst : s ≤ t) : s ∈ P :=
  (isRegular_iff.mp hP).mem_of_le (SubmodularUniverse.isRevClosed_ordSubsys P.order)
    (SubmodularUniverse.mem_ordSubsys_iff.mpr hs) ht hst

/-- Every profile induced from a regular profile is regular. -/
theorem IsRegular.induce {P : ProfileOf U} (hP : P.IsRegular) (l : ℕ) (hl : l ≤ P.order) :
    (P.induce l hl).IsRegular :=
  isRegular_iff.mpr ((isRegular_iff.mp hP).inter
    (SubmodularUniverse.isRevClosed_ordSubsys l) (SubmodularUniverse.ordSubsys_mono hl))

/-- A bundled profile `P : ProfileOf U` is *closed* (chain-closed) if every nonempty chain in `P`
has a least upper bound in `U` belonging to `P`. -/
def IsClosed (P : ProfileOf U) : Prop :=
  SeparationLattice.IsClosedProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U)

lemma isClosed_def (P : ProfileOf U) :
    P.IsClosed ↔
      SeparationLattice.IsClosedProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U) :=
  by rfl

@[simp, grind =]
lemma isClosed_iff {P : ProfileOf U} :
    P.IsClosed ↔
      SeparationLattice.IsClosedProfile (SubmodularUniverse.ordSubsys U P.order) (P : Set U) :=
  by rfl

theorem IsClosed.exists_isLUB {P : ProfileOf U} (hP : P.IsClosed) {C : Set U}
    (hCP : C ⊆ (P : Set U)) (hCne : C.Nonempty) (hC : IsChain (· ≤ ·) C) :
    ∃ s ∈ P, IsLUB C s := (isClosed_iff.mp hP).exists_isLUB hCP hCne hC

/-- A bundled profile `P : ProfileOf U` is *hereditarily closed* if every induced profile
`P.induce l hl` (`l ≤ P.order`) is closed. -/
def IsHereditarilyClosed (P : ProfileOf U) : Prop :=
  ∀ (l : ℕ) (hl : l ≤ P.order), (P.induce l hl).IsClosed

lemma isHereditarilyClosed_def (P : ProfileOf U) :
    P.IsHereditarilyClosed ↔ ∀ (l : ℕ) (hl : l ≤ P.order), (P.induce l hl).IsClosed := by rfl

@[simp, grind =]
lemma isHereditarilyClosed_iff {P : ProfileOf U} :
    P.IsHereditarilyClosed ↔ ∀ (l : ℕ) (hl : l ≤ P.order), (P.induce l hl).IsClosed := by rfl

/-- Every hereditarily closed profile is closed. -/
theorem IsHereditarilyClosed.isClosed {P : ProfileOf U} (hP : P.IsHereditarilyClosed) :
    P.IsClosed := by
  have h := isHereditarilyClosed_iff.mp hP P.order le_rfl
  rwa [induce_self] at h

/-- Every profile induced from a hereditarily closed profile is hereditarily closed. -/
theorem IsHereditarilyClosed.induce {P : ProfileOf U} (hP : P.IsHereditarilyClosed)
    (l : ℕ) (hl : l ≤ P.order) : (P.induce l hl).IsHereditarilyClosed := by
  refine isHereditarilyClosed_iff.mpr fun m hm ↦ ?_
  have hm' : m ≤ l := hm
  change ((P.induce l hl).induce m hm').IsClosed
  rw [induce_induce]
  exact isHereditarilyClosed_iff.mp hP m (hm'.trans hl)

/-- When `U` has chain-closed bounded-order subsystems (`IsOrderBoundedChainClosed U`), every
closed profile of `U` is automatically hereditarily closed. -/
theorem IsClosed.isHereditarilyClosed_of_isOrderBoundedChainClosed
    (hU : SubmodularUniverse.IsOrderBoundedChainClosed U) {P : ProfileOf U} (hP : P.IsClosed) :
    P.IsHereditarilyClosed := by
  refine isHereditarilyClosed_iff.mpr fun l hl ↦ ?_
  rw [isClosed_iff, SeparationLattice.isClosedProfile_iff]
  refine ⟨(P.induce l hl).isProfile, fun C hCind hCne hC ↦ ?_⟩
  have hCP : C ⊆ (P : Set U) := fun s hs ↦ (mem_induce_iff.mp (hCind hs)).1
  have hCord : C ⊆ SubmodularUniverse.ordSubsys U l := fun s hs ↦
    SubmodularUniverse.mem_ordSubsys_iff.mpr (mem_induce_iff.mp (hCind hs)).2
  obtain ⟨s, hsP, hsLUB⟩ := hP.exists_isLUB hCP hCne hC
  have hs_ord := SubmodularUniverse.isOrderBoundedChainClosed_iff.mp hU l hCord hCne hC hsLUB
  exact ⟨s, mem_induce_iff.mpr ⟨hsP, SubmodularUniverse.mem_ordSubsys_iff.mp hs_ord⟩, hsLUB⟩

/-- A profile `P : ProfileOf U` is *robust* (following Diestel, Hundertmark, and Lemanczyk,
*Combinatorica* 39 (2019), Section 3.1) if for every `r ∈ P` and every `s : U`, whenever both
corners `rev r ⊓ s` and `rev r ⊓ rev s` have order strictly less than `ord r`, they do not both
belong to `P`. -/
def IsRobust (P : ProfileOf U) : Prop :=
  ∀ ⦃r : U⦄, r ∈ P → ∀ s : U,
    SubmodularUniverse.ord (SeparationOrder.rev r ⊓ s) < SubmodularUniverse.ord r →
    SubmodularUniverse.ord (SeparationOrder.rev r ⊓ SeparationOrder.rev s) <
      SubmodularUniverse.ord r →
    ¬ (SeparationOrder.rev r ⊓ s ∈ P ∧ SeparationOrder.rev r ⊓ SeparationOrder.rev s ∈ P)

lemma isRobust_def (P : ProfileOf U) :
    P.IsRobust ↔ ∀ ⦃r : U⦄, r ∈ P → ∀ s : U,
      SubmodularUniverse.ord (SeparationOrder.rev r ⊓ s) < SubmodularUniverse.ord r →
      SubmodularUniverse.ord (SeparationOrder.rev r ⊓ SeparationOrder.rev s) <
        SubmodularUniverse.ord r →
      ¬ (SeparationOrder.rev r ⊓ s ∈ P ∧ SeparationOrder.rev r ⊓ SeparationOrder.rev s ∈ P) :=
  by rfl

lemma isRobust_iff {P : ProfileOf U} :
    P.IsRobust ↔ ∀ ⦃r : U⦄, r ∈ P → ∀ s : U,
      SubmodularUniverse.ord (SeparationOrder.rev r ⊓ s) < SubmodularUniverse.ord r →
      SubmodularUniverse.ord (SeparationOrder.rev r ⊓ SeparationOrder.rev s) <
        SubmodularUniverse.ord r →
      ¬ (SeparationOrder.rev r ⊓ s ∈ P ∧ SeparationOrder.rev r ⊓ SeparationOrder.rev s ∈ P) :=
  by rfl

/-- Every profile induced from a robust profile is robust. -/
theorem IsRobust.induce {P : ProfileOf U} (hP : P.IsRobust) (l : ℕ) (hl : l ≤ P.order) :
    (P.induce l hl).IsRobust :=
  isRobust_iff.mpr fun _ hr s h₁ h₂ ⟨hc₁, hc₂⟩ ↦
    isRobust_iff.mp hP (mem_induce_iff.mp hr).1 s h₁ h₂
      ⟨(mem_induce_iff.mp hc₁).1, (mem_induce_iff.mp hc₂).1⟩

end ProfileClasses

section DistinguishingAndUncrossing

variable {U : Type*} [SubmodularUniverse U]

/-- Separation `s : U` *distinguishes* two bundled profiles `P, Q : ProfileOf U` if `s` is
non-degenerate and `P` and `Q` contain opposite orientations of `s`. -/
def Distinguishes (s : U) (P Q : ProfileOf U) : Prop :=
  SeparationLattice.Distinguishes s (P : Set U) (Q : Set U)

lemma distinguishes_def (s : U) (P Q : ProfileOf U) :
    Distinguishes s P Q ↔ SeparationLattice.Distinguishes s (P : Set U) (Q : Set U) := by rfl

@[simp, grind =]
lemma distinguishes_iff {s : U} {P Q : ProfileOf U} :
    Distinguishes s P Q ↔ SeparationLattice.Distinguishes s (P : Set U) (Q : Set U) := by rfl

theorem Distinguishes.not_isDegenerate {s : U} {P Q : ProfileOf U} (h : Distinguishes s P Q) :
    ¬ SeparationOrder.IsDegenerate s := (distinguishes_iff.mp h).not_isDegenerate

theorem Distinguishes.symm {s : U} {P Q : ProfileOf U} (h : Distinguishes s P Q) :
    Distinguishes s Q P := distinguishes_iff.mpr (distinguishes_iff.mp h).symm

theorem distinguishes_comm {s : U} {P Q : ProfileOf U} :
    Distinguishes s P Q ↔ Distinguishes s Q P := ⟨Distinguishes.symm, Distinguishes.symm⟩

theorem distinguishes_rev_iff {s : U} {P Q : ProfileOf U} :
    Distinguishes (SeparationOrder.rev s) P Q ↔ Distinguishes s P Q := by
  rw [distinguishes_iff, distinguishes_iff, SeparationLattice.distinguishes_rev_iff]

theorem Distinguishes.ord_lt_left {s : U} {P Q : ProfileOf U} (h : Distinguishes s P Q) :
    SubmodularUniverse.ord s < P.order := by
  rcases (SeparationLattice.distinguishes_iff.mp (distinguishes_iff.mp h)).2 with
    ⟨hs, -⟩ | ⟨his, -⟩
  · exact P.ord_lt hs
  · simpa only [SubmodularUniverse.ord_rev] using P.ord_lt his

theorem Distinguishes.ord_lt_right {s : U} {P Q : ProfileOf U} (h : Distinguishes s P Q) :
    SubmodularUniverse.ord s < Q.order := h.symm.ord_lt_left

theorem Distinguishes.ne {s : U} {P Q : ProfileOf U} (h : Distinguishes s P Q) : P ≠ Q := by
  intro heq; subst heq
  exact SeparationLattice.Distinguishes.ne P.isProfile (distinguishes_iff.mp h) rfl

/-- Two distinct profiles `P ≠ Q` of the same order `P.order = Q.order` are distinguished by some
separation `s : U` of order strictly less than `P.order`. -/
theorem exists_distinguishes_of_order_eq_of_ne {P Q : ProfileOf U}
    (ho : P.order = Q.order) (hne : P ≠ Q) :
    ∃ s : U, SubmodularUniverse.ord s < P.order ∧ Distinguishes s P Q := by
  have hne_set : (P : Set U) ≠ (Q : Set U) := fun hset ↦
    hne (ext ho fun s ↦ by simpa only [mem_toSet_iff] using Set.ext_iff.mp hset s)
  have hQ' : SeparationLattice.IsProfile (SubmodularUniverse.ordSubsys U P.order) (Q : Set U) :=
    ho ▸ Q.isProfile
  obtain ⟨s, hs_ord, hdist⟩ :=
    SeparationLattice.exists_distinguishes_of_ne P.isProfile hQ' hne_set
  exact ⟨s, SubmodularUniverse.mem_ordSubsys_iff.mp hs_ord, distinguishes_iff.mpr hdist⟩

/-- Two bundled profiles `P, Q : ProfileOf U` are *distinguishable* if some separation `s : U`
distinguishes them. -/
def Distinguishable (P Q : ProfileOf U) : Prop := ∃ s : U, Distinguishes s P Q

lemma distinguishable_def (P Q : ProfileOf U) :
    Distinguishable P Q ↔ ∃ s : U, Distinguishes s P Q := by rfl

@[simp, grind =]
lemma distinguishable_iff {P Q : ProfileOf U} :
    Distinguishable P Q ↔ ∃ s : U, Distinguishes s P Q := by rfl

theorem Distinguishable.symm {P Q : ProfileOf U} (h : Distinguishable P Q) :
    Distinguishable Q P := by
  obtain ⟨s, hs⟩ := distinguishable_iff.mp h
  exact distinguishable_iff.mpr ⟨s, hs.symm⟩

theorem distinguishable_comm {P Q : ProfileOf U} :
    Distinguishable P Q ↔ Distinguishable Q P := ⟨Distinguishable.symm, Distinguishable.symm⟩

theorem Distinguishable.ne {P Q : ProfileOf U} (h : Distinguishable P Q) : P ≠ Q := by
  obtain ⟨_, hs⟩ := distinguishable_iff.mp h; exact hs.ne

/-- A separation `s : U` *efficiently distinguishes* `P` and `Q` if it distinguishes `P` and `Q`
with minimum possible order `ord s` among all separations distinguishing `P` and `Q`. -/
def EfficientlyDistinguishes (s : U) (P Q : ProfileOf U) : Prop :=
  Distinguishes s P Q ∧ ∀ ⦃t : U⦄, Distinguishes t P Q →
    SubmodularUniverse.ord s ≤ SubmodularUniverse.ord t

lemma efficientlyDistinguishes_def (s : U) (P Q : ProfileOf U) :
    EfficientlyDistinguishes s P Q ↔ Distinguishes s P Q ∧ ∀ ⦃t : U⦄, Distinguishes t P Q →
      SubmodularUniverse.ord s ≤ SubmodularUniverse.ord t := by rfl

@[simp, grind =]
lemma efficientlyDistinguishes_iff {s : U} {P Q : ProfileOf U} :
    EfficientlyDistinguishes s P Q ↔ Distinguishes s P Q ∧ ∀ ⦃t : U⦄, Distinguishes t P Q →
      SubmodularUniverse.ord s ≤ SubmodularUniverse.ord t := by rfl

theorem EfficientlyDistinguishes.distinguishes {s : U} {P Q : ProfileOf U}
    (h : EfficientlyDistinguishes s P Q) : Distinguishes s P Q :=
  (efficientlyDistinguishes_iff.mp h).1

theorem EfficientlyDistinguishes.ord_le {s t : U} {P Q : ProfileOf U}
    (h : EfficientlyDistinguishes s P Q) (ht : Distinguishes t P Q) :
    SubmodularUniverse.ord s ≤ SubmodularUniverse.ord t :=
  (efficientlyDistinguishes_iff.mp h).2 ht

theorem EfficientlyDistinguishes.symm {s : U} {P Q : ProfileOf U}
    (h : EfficientlyDistinguishes s P Q) : EfficientlyDistinguishes s Q P :=
  efficientlyDistinguishes_iff.mpr ⟨h.distinguishes.symm, fun _ ht ↦ h.ord_le ht.symm⟩

theorem efficientlyDistinguishes_comm {s : U} {P Q : ProfileOf U} :
    EfficientlyDistinguishes s P Q ↔ EfficientlyDistinguishes s Q P :=
  ⟨EfficientlyDistinguishes.symm, EfficientlyDistinguishes.symm⟩

theorem efficientlyDistinguishes_rev_iff {s : U} {P Q : ProfileOf U} :
    EfficientlyDistinguishes (SeparationOrder.rev s) P Q ↔ EfficientlyDistinguishes s P Q := by
  simp only [efficientlyDistinguishes_iff, distinguishes_rev_iff, SubmodularUniverse.ord_rev]

/-- Any two distinguishable profiles of a submodular universe admit an efficiently distinguishing
separation, by well-ordering of `ℕ`. -/
theorem exists_efficientlyDistinguishes_of_distinguishable {P Q : ProfileOf U}
    (h : Distinguishable P Q) : ∃ s : U, EfficientlyDistinguishes s P Q := by
  classical
  obtain ⟨s₀, hs₀⟩ := distinguishable_iff.mp h
  have hex : ∃ k : ℕ, ∃ s : U, Distinguishes s P Q ∧ SubmodularUniverse.ord s = k :=
    ⟨SubmodularUniverse.ord s₀, s₀, hs₀, rfl⟩
  obtain ⟨s, hs, hord⟩ := Nat.find_spec hex
  refine ⟨s, efficientlyDistinguishes_iff.mpr ⟨hs, fun t ht ↦ ?_⟩⟩
  rw [hord]
  exact Nat.find_min' hex ⟨t, ht, rfl⟩

/-- A set of separations `T ⊆ U` *efficiently distinguishes* a family `F` of bundled profiles if
every pair of distinguishable profiles in `F` is efficiently distinguished by some `t ∈ T`. -/
def EfficientlyDistinguishesSet (T : Set U) (F : Set (ProfileOf U)) : Prop :=
  ∀ ⦃P Q : ProfileOf U⦄, P ∈ F → Q ∈ F → Distinguishable P Q →
    ∃ t ∈ T, EfficientlyDistinguishes t P Q

lemma efficientlyDistinguishesSet_def (T : Set U) (F : Set (ProfileOf U)) :
    EfficientlyDistinguishesSet T F ↔ ∀ ⦃P Q : ProfileOf U⦄, P ∈ F → Q ∈ F →
      Distinguishable P Q → ∃ t ∈ T, EfficientlyDistinguishes t P Q := by rfl

@[simp, grind =]
lemma efficientlyDistinguishesSet_iff {T : Set U} {F : Set (ProfileOf U)} :
    EfficientlyDistinguishesSet T F ↔ ∀ ⦃P Q : ProfileOf U⦄, P ∈ F → Q ∈ F →
      Distinguishable P Q → ∃ t ∈ T, EfficientlyDistinguishes t P Q := by rfl

private lemma efficientlyDistinguishes_corner_of_ord_le {Q Q' : ProfileOf U} {r s : U}
    (hs : EfficientlyDistinguishes s Q Q') (hisQ : SeparationOrder.rev s ∈ Q) (hsQ' : s ∈ Q')
    (hirQ' : SeparationOrder.rev r ∈ Q')
    (hge : SubmodularUniverse.ord r ≤ SubmodularUniverse.ord (SeparationOrder.rev r ⊓ s)) :
    EfficientlyDistinguishes (r ⊓ SeparationOrder.rev s) Q Q' := by
  have hsub := SubmodularUniverse.ord_sup_add_ord_inf_le (SeparationOrder.rev r) s
  rw [SubmodularUniverse.ord_rev] at hsub
  have hsup_le : SubmodularUniverse.ord (SeparationOrder.rev r ⊔ s) ≤ SubmodularUniverse.ord s :=
    by omega
  have hsQ'_ord : SubmodularUniverse.ord s < Q'.order := Q'.ord_lt hsQ'
  have hsQ_ord : SubmodularUniverse.ord s < Q.order := by
    simpa only [SubmodularUniverse.ord_rev] using Q.ord_lt hisQ
  have hsup_mem : SeparationOrder.rev r ⊔ s ∈ Q' :=
    Q'.sup_mem hirQ' hsQ' (lt_of_le_of_lt hsup_le hsQ'_ord)
  have hic : SeparationOrder.rev (r ⊓ SeparationOrder.rev s) = SeparationOrder.rev r ⊔ s := by
    rw [SeparationLattice.rev_inf, SeparationOrder.rev_rev]
  have hicQ' : SeparationOrder.rev (r ⊓ SeparationOrder.rev s) ∈ Q' := hic ▸ hsup_mem
  have hc_ord_le :
      SubmodularUniverse.ord (r ⊓ SeparationOrder.rev s) ≤ SubmodularUniverse.ord s := by
    rw [← SubmodularUniverse.ord_rev, hic]; exact hsup_le
  have hndeg : ¬ SeparationOrder.IsDegenerate (r ⊓ SeparationOrder.rev s) := by
    rw [← SeparationOrder.isDegenerate_rev_iff]; exact Q'.not_isDegenerate_of_mem hicQ'
  have hc_ne : r ⊓ SeparationOrder.rev s ≠ SeparationOrder.rev (SeparationOrder.rev s) := by
    rw [SeparationOrder.rev_rev]; exact fun heq ↦ Q'.rev_notMem hsQ' (heq ▸ hicQ')
  have hcQ : r ⊓ SeparationOrder.rev s ∈ Q :=
    Q.mem_of_le_of_ne_rev (lt_of_le_of_lt hc_ord_le hsQ_ord) hisQ inf_le_right hc_ne
  have hdist : Distinguishes (r ⊓ SeparationOrder.rev s) Q Q' :=
    distinguishes_iff.mpr (SeparationLattice.distinguishes_iff.mpr ⟨hndeg, .inl ⟨hcQ, hicQ'⟩⟩)
  exact efficientlyDistinguishes_iff.mpr ⟨hdist, fun _ ht ↦ hc_ord_le.trans (hs.ord_le ht)⟩

private lemma efficientlyDistinguishes_corner_normalized
    {P P' Q Q' : ProfileOf U} (hP : P.IsRobust) {r s : U}
    (hr : EfficientlyDistinguishes r P P') (hrP : r ∈ P) (hirP' : SeparationOrder.rev r ∈ P')
    (hs : EfficientlyDistinguishes s Q Q') (hisQ : SeparationOrder.rev s ∈ Q) (hsQ' : s ∈ Q')
    (hirQ : SeparationOrder.rev r ∈ Q) (hirQ' : SeparationOrder.rev r ∈ Q') :
    EfficientlyDistinguishes (r ⊓ s) Q Q' ∨
      EfficientlyDistinguishes (r ⊓ SeparationOrder.rev s) Q Q' := by
  have hor :
      SubmodularUniverse.ord r ≤ SubmodularUniverse.ord (SeparationOrder.rev r ⊓ s) ∨
        SubmodularUniverse.ord r ≤
          SubmodularUniverse.ord (SeparationOrder.rev r ⊓ SeparationOrder.rev s) := by
    by_contra! hlt_both
    rcases hlt_both with ⟨h₁, h₂⟩
    have hrP_ord : SubmodularUniverse.ord r < P.order := P.ord_lt hrP
    have hrP'_ord : SubmodularUniverse.ord r < P'.order := by
      simpa only [SubmodularUniverse.ord_rev] using P'.ord_lt hirP'
    have hmemP' : ∀ x : U,
        SubmodularUniverse.ord (SeparationOrder.rev r ⊓ x) < SubmodularUniverse.ord r →
          SeparationOrder.rev r ⊓ x ∈ P' := fun x hx ↦ by
      refine P'.mem_of_le_of_ne_rev (hx.trans hrP'_ord) hirP' inf_le_left ?_
      rw [SeparationOrder.rev_rev]
      exact fun heq ↦ hx.ne (congrArg SubmodularUniverse.ord heq)
    have hc₁P' := hmemP' s h₁
    have hc₂P' := hmemP' (SeparationOrder.rev s) h₂
    have hnot_both := isRobust_iff.mp hP hrP s h₁ h₂
    have hex_dist : ∀ c : U, SubmodularUniverse.ord c < SubmodularUniverse.ord r →
        c ∈ P' → c ∉ P → False := fun c hc_lt hcP' hncP ↦ by
      have hicP : SeparationOrder.rev c ∈ P := (P.rev_mem_iff (hc_lt.trans hrP_ord)).mpr hncP
      have hcdist : Distinguishes c P P' :=
        distinguishes_iff.mpr (SeparationLattice.distinguishes_iff.mpr
          ⟨P'.not_isDegenerate_of_mem hcP', .inr ⟨hicP, hcP'⟩⟩)
      exact Nat.not_le_of_lt hc_lt (hr.ord_le hcdist)
    by_cases hc₁P : SeparationOrder.rev r ⊓ s ∈ P
    · exact hex_dist _ h₂ hc₂P' fun hc₂P ↦ hnot_both ⟨hc₁P, hc₂P⟩
    · exact hex_dist _ h₁ hc₁P' hc₁P
  rcases hor with hge₁ | hge₂
  · exact .inr (efficientlyDistinguishes_corner_of_ord_le hs hisQ hsQ' hirQ' hge₁)
  · have hs' : EfficientlyDistinguishes (SeparationOrder.rev s) Q' Q :=
      (efficientlyDistinguishes_rev_iff.mpr hs).symm
    have his' : SeparationOrder.rev (SeparationOrder.rev s) ∈ Q' := by
      simpa only [SeparationOrder.rev_rev] using hsQ'
    have hres := efficientlyDistinguishes_corner_of_ord_le hs' his' hisQ hirQ hge₂
    rw [SeparationOrder.rev_rev] at hres
    exact .inl hres.symm

private lemma efficientlyDistinguishes_corner_aux_r
    {P P' Q Q' : ProfileOf U} (hP : P.IsRobust) (hP' : P'.IsRobust) {r s : U}
    (hr : EfficientlyDistinguishes r P P')
    (hs : EfficientlyDistinguishes s Q Q') (hisQ : SeparationOrder.rev s ∈ Q) (hsQ' : s ∈ Q')
    (hirQ : SeparationOrder.rev r ∈ Q) (hirQ' : SeparationOrder.rev r ∈ Q') :
    EfficientlyDistinguishes (r ⊓ s) Q Q' ∨
      EfficientlyDistinguishes (r ⊓ SeparationOrder.rev s) Q Q' := by
  rcases (SeparationLattice.distinguishes_iff.mp (distinguishes_iff.mp hr.distinguishes)).2 with
    ⟨hrP, hirP'⟩ | ⟨hirP, hrP'⟩
  · exact efficientlyDistinguishes_corner_normalized hP hr hrP hirP' hs hisQ hsQ' hirQ hirQ'
  · exact efficientlyDistinguishes_corner_normalized hP' hr.symm hrP' hirP hs hisQ hsQ' hirQ hirQ'

/-- **Corner Uncrossing Theorem for Robust Profiles** (Diestel, Hundertmark, and Lemanczyk,
*Combinatorica* 39 (2019), Lemma 3.6): if `P` and `P'` are robust profiles efficiently
distinguished by `r`, `Q` and `Q'` are profiles efficiently distinguished by `s`, and
`ord r < ord s`, then at least one of the four corners `r ⊓ s`, `r ⊓ rev s`, `rev r ⊓ s`, and
`rev r ⊓ rev s` efficiently distinguishes `Q` and `Q'`. -/
theorem efficientlyDistinguishes_corner_of_lt
    {P P' Q Q' : ProfileOf U} (hP : P.IsRobust) (hP' : P'.IsRobust) {r s : U}
    (hr : EfficientlyDistinguishes r P P') (hs : EfficientlyDistinguishes s Q Q')
    (hlt : SubmodularUniverse.ord r < SubmodularUniverse.ord s) :
    EfficientlyDistinguishes (r ⊓ s) Q Q' ∨
      EfficientlyDistinguishes (r ⊓ SeparationOrder.rev s) Q Q' ∨
      EfficientlyDistinguishes (SeparationOrder.rev r ⊓ s) Q Q' ∨
      EfficientlyDistinguishes (SeparationOrder.rev r ⊓ SeparationOrder.rev s) Q Q' := by
  have step_s : ∀ {Q₁ Q₂ : ProfileOf U},
      EfficientlyDistinguishes s Q₁ Q₂ → SeparationOrder.rev s ∈ Q₁ → s ∈ Q₂ →
      EfficientlyDistinguishes (r ⊓ s) Q₁ Q₂ ∨
        EfficientlyDistinguishes (r ⊓ SeparationOrder.rev s) Q₁ Q₂ ∨
        EfficientlyDistinguishes (SeparationOrder.rev r ⊓ s) Q₁ Q₂ ∨
        EfficientlyDistinguishes (SeparationOrder.rev r ⊓ SeparationOrder.rev s) Q₁ Q₂ := by
    intro Q₁ Q₂ hs₁₂ hisQ₁ hsQ₂
    have hrQ₁_ord : SubmodularUniverse.ord r < Q₁.order :=
      hlt.trans (by simpa only [SubmodularUniverse.ord_rev] using Q₁.ord_lt hisQ₁)
    have hrQ₂_ord : SubmodularUniverse.ord r < Q₂.order := hlt.trans (Q₂.ord_lt hsQ₂)
    have hndeg_r : ¬ SeparationOrder.IsDegenerate r := hr.distinguishes.not_isDegenerate
    have hnot_dist : ¬ Distinguishes r Q₁ Q₂ := fun hrd ↦
      Nat.not_le_of_lt hlt (hs₁₂.ord_le hrd)
    rcases Q₁.mem_or_rev_mem hrQ₁_ord with hrQ₁ | hirQ₁ <;>
      rcases Q₂.mem_or_rev_mem hrQ₂_ord with hrQ₂ | hirQ₂
    · have hr' : EfficientlyDistinguishes (SeparationOrder.rev r) P P' :=
        efficientlyDistinguishes_rev_iff.mpr hr
      have hir'Q₁ : SeparationOrder.rev (SeparationOrder.rev r) ∈ Q₁ := by
        simpa only [SeparationOrder.rev_rev] using hrQ₁
      have hir'Q₂ : SeparationOrder.rev (SeparationOrder.rev r) ∈ Q₂ := by
        simpa only [SeparationOrder.rev_rev] using hrQ₂
      rcases efficientlyDistinguishes_corner_aux_r hP hP' hr' hs₁₂ hisQ₁ hsQ₂ hir'Q₁ hir'Q₂
        with h₁ | h₂
      · exact .inr (.inr (.inl h₁))
      · exact .inr (.inr (.inr h₂))
    · exact False.elim (hnot_dist (distinguishes_iff.mpr
        (SeparationLattice.distinguishes_iff.mpr ⟨hndeg_r, .inl ⟨hrQ₁, hirQ₂⟩⟩)))
    · exact False.elim (hnot_dist (distinguishes_iff.mpr
        (SeparationLattice.distinguishes_iff.mpr ⟨hndeg_r, .inr ⟨hirQ₁, hrQ₂⟩⟩)))
    · rcases efficientlyDistinguishes_corner_aux_r hP hP' hr hs₁₂ hisQ₁ hsQ₂ hirQ₁ hirQ₂
        with h₁ | h₂
      · exact .inl h₁
      · exact .inr (.inl h₂)
  rcases (SeparationLattice.distinguishes_iff.mp (distinguishes_iff.mp hs.distinguishes)).2 with
    ⟨hsQ, hisQ'⟩ | ⟨hisQ, hsQ'⟩
  · rcases step_s hs.symm hisQ' hsQ with h₁ | h₂ | h₃ | h₄
    · exact .inl h₁.symm
    · exact .inr (.inl h₂.symm)
    · exact .inr (.inr (.inl h₃.symm))
    · exact .inr (.inr (.inr h₄.symm))
  · exact step_s hs hisQ hsQ'

end DistinguishingAndUncrossing

section ConcreteBenchmark

/-- Symmetric submodular order function on `Set (Fin 3)` assigning `0` to `∅` and `Set.univ` and
`1` to every nonempty proper subset. -/
noncomputable def finThreeOrd (A : Set (Fin 3)) : ℕ :=
  @ite ℕ (A = ∅ ∨ A = Set.univ) (Classical.propDecidable _) 0 1

private lemma finThreeOrd_eq_zero_iff {A : Set (Fin 3)} :
    finThreeOrd A = 0 ↔ A = ∅ ∨ A = Set.univ := by
  change @ite ℕ (A = ∅ ∨ A = Set.univ) (Classical.propDecidable _) 0 1 = 0 ↔ _
  split_ifs with h <;> simp [h]

private lemma finThreeOrd_eq_one_iff {A : Set (Fin 3)} :
    finThreeOrd A = 1 ↔ A ≠ ∅ ∧ A ≠ Set.univ := by
  change @ite ℕ (A = ∅ ∨ A = Set.univ) (Classical.propDecidable _) 0 1 = 1 ↔ _
  split_ifs with h
  · exact ⟨fun h01 ↦ (by cases h01), fun ⟨hne, hnu⟩ ↦ False.elim (h.elim hne hnu)⟩
  · rw [not_or] at h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma finThreeOrd_le_one (A : Set (Fin 3)) : finThreeOrd A ≤ 1 := by
  change @ite ℕ (A = ∅ ∨ A = Set.univ) (Classical.propDecidable _) 0 1 ≤ 1
  split_ifs <;> omega

/-- Concrete `SubmodularUniverse` structure on `Set (Fin 3)` with order function `finThreeOrd`. -/
@[expose, instance_reducible]
noncomputable def finThreeSubmodularUniverse : SubmodularUniverse (Set (Fin 3)) where
  __ := SeparationLattice.ofBooleanAlgebra (Set (Fin 3))
  ord := finThreeOrd
  ord_rev' A := by
    change finThreeOrd Aᶜ = finThreeOrd A
    by_cases h : A = ∅ ∨ A = Set.univ
    · have hc : Aᶜ = ∅ ∨ Aᶜ = Set.univ :=
        h.elim (fun h₀ ↦ .inr (by simp [h₀])) (fun h₁ ↦ .inl (by simp [h₁]))
      rw [finThreeOrd_eq_zero_iff.mpr hc, finThreeOrd_eq_zero_iff.mpr h]
    · rw [not_or] at h
      have hc : Aᶜ ≠ ∅ ∧ Aᶜ ≠ Set.univ :=
        ⟨fun hc₀ ↦ h.2 (by simpa using congrArg compl hc₀),
         fun hc₁ ↦ h.1 (by simpa using congrArg compl hc₁)⟩
      rw [finThreeOrd_eq_one_iff.mpr hc, finThreeOrd_eq_one_iff.mpr h]
  ord_submodular := (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
    change finThreeOrd (A ∪ B) + finThreeOrd (A ∩ B) ≤ finThreeOrd A + finThreeOrd B
    by_cases hA : A = ∅ ∨ A = Set.univ
    · rcases hA with rfl | rfl <;>
        simp [finThreeOrd_eq_zero_iff.mpr (.inl rfl), finThreeOrd_eq_zero_iff.mpr (.inr rfl)]
    · by_cases hB : B = ∅ ∨ B = Set.univ
      · rcases hB with rfl | rfl <;>
          simp [finThreeOrd_eq_zero_iff.mpr (.inl rfl), finThreeOrd_eq_zero_iff.mpr (.inr rfl)]
      · rw [not_or] at hA hB
        rw [finThreeOrd_eq_one_iff.mpr hA, finThreeOrd_eq_one_iff.mpr hB]
        have h₁ := finThreeOrd_le_one (A ∪ B)
        have h₂ := finThreeOrd_le_one (A ∩ B)
        omega

/-- Local `SubmodularUniverse` instance on `Set (Fin 3)` for benchmark verification. -/
noncomputable local instance instFinThreeSubmodularUniverse : SubmodularUniverse (Set (Fin 3)) :=
  finThreeSubmodularUniverse

private lemma finThree_rev_eq (A : Set (Fin 3)) : SeparationOrder.rev A = Aᶜ := by rfl

private lemma finThree_ord_eq (A : Set (Fin 3)) : SubmodularUniverse.ord A = finThreeOrd A := by rfl

private lemma isLUB_sUnion_finThree (C : Set (Set (Fin 3))) : IsLUB C (⋃₀ C) :=
  ⟨fun _ hA ↦ Set.subset_sUnion_of_mem hA, fun _ hB ↦ Set.sUnion_subset hB⟩

private lemma isOrderBoundedChainClosed_finThree :
    SubmodularUniverse.IsOrderBoundedChainClosed (Set (Fin 3)) := by
  refine SubmodularUniverse.isOrderBoundedChainClosed_iff.mpr fun k C hC hCne _ s hsLUB ↦ ?_
  rw [SubmodularUniverse.mem_ordSubsys_iff, finThree_ord_eq]
  match k with
  | 0 =>
    obtain ⟨x, hx⟩ := hCne
    exact False.elim (Nat.not_lt_zero _ (SubmodularUniverse.mem_ordSubsys_iff.mp (hC hx)))
  | 1 =>
    have hs_eq : s = ⋃₀ C := hsLUB.unique (isLUB_sUnion_finThree C)
    subst hs_eq
    suffices finThreeOrd (⋃₀ C) = 0 by omega
    rw [finThreeOrd_eq_zero_iff]
    by_cases hu : (Set.univ : Set (Fin 3)) ∈ C
    · exact .inr (Set.eq_univ_of_forall fun x ↦ ⟨Set.univ, hu, Set.mem_univ x⟩)
    · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨A, hAC, hxA⟩ ↦ ?_)
      have hA0 : finThreeOrd A = 0 := by
        have hlt : finThreeOrd A < 1 := by
          simpa only [SubmodularUniverse.mem_ordSubsys_iff, finThree_ord_eq] using hC hAC
        omega
      rcases finThreeOrd_eq_zero_iff.mp hA0 with rfl | rfl
      · exact hxA
      · exact hu hAC
  | k + 2 => have := finThreeOrd_le_one s; omega

private lemma isOrderProfile_principal_finThree (i : Fin 3) :
    SubmodularUniverse.IsOrderProfile 2 {A : Set (Fin 3) | A ≠ Set.univ ∧ i ∉ A} := by
  have hsubsys : SubmodularUniverse.ordSubsys (Set (Fin 3)) 2 = Set.univ := by
    ext A
    simp only [SubmodularUniverse.mem_ordSubsys_iff, finThree_ord_eq, Set.mem_univ, iff_true]
    exact lt_of_le_of_lt (finThreeOrd_le_one A) (by omega)
  have hsimpl : {A : Set (Fin 3) | A ≠ Set.univ ∧ i ∉ A} = {A : Set (Fin 3) | i ∉ A} := by
    ext A; exact ⟨fun h ↦ h.2, fun hi ↦ ⟨fun hu ↦ hi (hu ▸ Set.mem_univ i), hi⟩⟩
  rw [SubmodularUniverse.isOrderProfile_iff, hsubsys, hsimpl]
  refine SeparationLattice.isProfile_iff.mpr ⟨⟨Set.subset_univ _, fun A _ ↦ ?_⟩, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, finThree_rev_eq]
    by_cases hi : i ∈ A <;> simp [hi]
  · intro A B hle _ hiA hiB
    rw [Set.mem_ofPred_eq, finThree_rev_eq, Set.mem_compl_iff, not_not] at hiA
    exact hiB (hle hiA)
  · intro A B hiA hiB hmem
    rw [Set.mem_ofPred_eq, finThree_rev_eq] at hmem
    exact hmem fun hAB ↦ hAB.elim hiA hiB

/-- Principal `2`-profile `{A | A ≠ Set.univ ∧ 0 ∉ A}` in `Set (Fin 3)`. -/
noncomputable def finThreeProfileZero : ProfileOf (Set (Fin 3)) where
  order := 2
  seps := {A : Set (Fin 3) | A ≠ Set.univ ∧ (0 : Fin 3) ∉ A}
  isOrderProfile := isOrderProfile_principal_finThree 0

/-- Principal `2`-profile `{A | A ≠ Set.univ ∧ 1 ∉ A}` in `Set (Fin 3)`. -/
noncomputable def finThreeProfileOne : ProfileOf (Set (Fin 3)) where
  order := 2
  seps := {A : Set (Fin 3) | A ≠ Set.univ ∧ (1 : Fin 3) ∉ A}
  isOrderProfile := isOrderProfile_principal_finThree 1

private lemma principal_profile_props (i : Fin 3) :
    let P : ProfileOf (Set (Fin 3)) :=
      ⟨2, {A | A ≠ Set.univ ∧ i ∉ A}, isOrderProfile_principal_finThree i⟩
    P.IsRegular ∧ P.IsRobust ∧ P.IsHereditarilyClosed := by
  intro P
  have hmem : ∀ {A : Set (Fin 3)}, A ∈ P ↔ i ∉ A := fun {A} ↦
    ⟨fun h ↦ h.2, fun hi ↦ ⟨fun hu ↦ hi (hu ▸ Set.mem_univ i), hi⟩⟩
  have hreg : P.IsRegular := by
    refine isRegular_iff.mpr (SeparationLattice.isRegularProfile_iff.mpr ⟨P.isProfile, ?_⟩)
    intro A hA hcs
    have hsub : Aᶜ ⊆ A := by
      simpa only [SeparationOrder.isCoSmall_iff, finThree_rev_eq] using hcs
    exact (hmem.mp hA) (hsub (hmem.mp hA))
  have hrob : P.IsRobust := by
    refine isRobust_iff.mpr fun r hr s _ _ ⟨hc₁, hc₂⟩ ↦ ?_
    rw [finThree_rev_eq] at hc₁ hc₂; rw [finThree_rev_eq] at hc₂
    by_cases his : i ∈ s
    · exact hmem.mp hc₁ ⟨hmem.mp hr, his⟩
    · exact hmem.mp hc₂ ⟨hmem.mp hr, his⟩
  have hclosed : P.IsClosed := by
    refine isClosed_iff.mpr (SeparationLattice.isClosedProfile_iff.mpr ⟨P.isProfile, ?_⟩)
    intro C hCP _ _
    refine ⟨⋃₀ C, hmem.mpr fun ⟨A, hAC, hiA⟩ ↦ hmem.mp (hCP hAC) hiA, isLUB_sUnion_finThree C⟩
  exact ⟨hreg, hrob, hclosed.isHereditarilyClosed_of_isOrderBoundedChainClosed
    isOrderBoundedChainClosed_finThree⟩

/-- Concrete non-vacuity witness: `finThreeProfileZero` and `finThreeProfileOne` are distinct
regular, robust, hereditarily closed `2`-profiles of `Set (Fin 3)` that are efficiently
distinguished by `{(0 : Fin 3)}`. -/
theorem finThreeSubmodularUniverse_spec :
    finThreeProfileZero.IsRegular ∧ finThreeProfileZero.IsRobust ∧
      finThreeProfileZero.IsHereditarilyClosed ∧
    finThreeProfileOne.IsRegular ∧ finThreeProfileOne.IsRobust ∧
      finThreeProfileOne.IsHereditarilyClosed ∧
    finThreeProfileZero ≠ finThreeProfileOne ∧
    EfficientlyDistinguishes ({(0 : Fin 3)} : Set (Fin 3))
      finThreeProfileZero finThreeProfileOne := by
  obtain ⟨hr₀, hrb₀, hhc₀⟩ := principal_profile_props 0
  obtain ⟨hr₁, hrb₁, hhc₁⟩ := principal_profile_props 1
  have hdist : Distinguishes ({(0 : Fin 3)} : Set (Fin 3))
      finThreeProfileZero finThreeProfileOne := by
    refine distinguishes_iff.mpr (SeparationLattice.distinguishes_iff.mpr ⟨?_, .inr ⟨?_, ?_⟩⟩)
    · rw [SeparationOrder.isDegenerate_iff, finThree_rev_eq]
      intro heq
      have h0 : (0 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := heq.symm ▸ Set.mem_singleton 0
      exact h0 (Set.mem_singleton 0)
    · change _ ∈ finThreeProfileZero.seps
      simp only [finThreeProfileZero, Set.mem_ofPred_eq, finThree_rev_eq]
      refine ⟨fun hu ↦ ?_, fun h0 ↦ h0 (Set.mem_singleton 0)⟩
      have h0 : (0 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := hu ▸ Set.mem_univ 0
      exact h0 (Set.mem_singleton 0)
    · change _ ∈ finThreeProfileOne.seps
      simp only [finThreeProfileOne, Set.mem_ofPred_eq]
      refine ⟨fun hu ↦ ?_, by decide⟩
      have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) := hu ▸ Set.mem_univ 2
      exact absurd (Set.mem_singleton_iff.mp h2) (by decide)
  have heff : EfficientlyDistinguishes ({(0 : Fin 3)} : Set (Fin 3))
      finThreeProfileZero finThreeProfileOne := by
    refine efficientlyDistinguishes_iff.mpr ⟨hdist, fun t ht ↦ ?_⟩
    have hord0 : finThreeOrd ({(0 : Fin 3)} : Set (Fin 3)) ≤ 1 := finThreeOrd_le_one _
    have ht_ne : t ≠ ∅ ∧ t ≠ Set.univ := by
      rcases (SeparationLattice.distinguishes_iff.mp (distinguishes_iff.mp ht)).2 with
        ⟨ht₀, hit₁⟩ | ⟨hit₀, ht₁⟩
      · refine ⟨fun h ↦ ?_, ht₀.1⟩; subst h
        exact absurd Set.compl_empty (by simpa only [finThree_rev_eq] using hit₁.1)
      · refine ⟨fun h ↦ ?_, ht₁.1⟩; subst h
        exact absurd Set.compl_empty (by simpa only [finThree_rev_eq] using hit₀.1)
    have hord_t : finThreeOrd t = 1 := finThreeOrd_eq_one_iff.mpr ht_ne
    rw [finThree_ord_eq, finThree_ord_eq]
    omega
  exact ⟨hr₀, hrb₀, hhc₀, hr₁, hrb₁, hhc₁, hdist.ne, heff⟩

end ConcreteBenchmark

end ProfileOf

end Combinatorics
