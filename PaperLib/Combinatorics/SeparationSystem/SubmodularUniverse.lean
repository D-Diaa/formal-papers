module

public import PaperLib.Combinatorics.SeparationSystem.TreeSet
public import TauCeti.Order.Lattice.Submodular

/-!
# Separation Lattice Bridges, Subsystem Profiles, and Submodular Universes

Lattice-level bridges between `Combinatorics.SeparationLattice`, `InvolutionLattice`,
`BooleanAlgebra`, and `Combinatorics.SetSeparation`, together with subuniverses (`Subuniv`),
profiles of separation subsystems (`SeparationLattice.IsProfile`, `IsRegularProfile`,
`IsClosedProfile`), profile distinction (`Distinguishes`, `DistinguishesSet`), and submodular
universes (`Combinatorics.SubmodularUniverse`, `ordSubsys`, `IsOrderBoundedChainClosed`,
`IsOrderProfile`).

## Main declarations

- `Combinatorics.SeparationLattice.toInvolutionLattice`,
  `Combinatorics.SeparationLattice.ofInvolutionLattice`,
  `Combinatorics.SeparationLattice.ofBooleanAlgebra`: canonical bridges connecting
  `SeparationLattice`, `InvolutionLattice`, and `BooleanAlgebra`.
- `Combinatorics.SeparationLattice.IsSubuniverse`,
  `Combinatorics.SeparationLattice.Subuniv`: subuniverses closed under `rev`, `⊔`, and `⊓`.
- `Combinatorics.SeparationLattice.IsProfile`,
  `Combinatorics.SeparationLattice.IsRegularProfile`,
  `Combinatorics.SeparationLattice.IsClosedProfile`,
  `Combinatorics.SeparationLattice.Distinguishes`,
  `Combinatorics.SeparationLattice.DistinguishesSet`,
  `Combinatorics.SeparationLattice.exists_distinguishes_of_ne`: profiles of arbitrary
  subsystems, regularity, chain-closedness, and separation distinguishing.
- `Combinatorics.isProfile_setSeparation_iff`,
  `Combinatorics.isRegularProfile_setSeparation_iff`,
  `Combinatorics.isProfile_of_isSetTangle`: bridges to `SetSeparation V` profiles and tangles.
- `Combinatorics.SubmodularUniverse`, `Combinatorics.SubmodularUniverse.isOrderFunction_ord`,
  `Combinatorics.SubmodularUniverse.ordSubsys`,
  `Combinatorics.SubmodularUniverse.isStructurallySubmodular_ordSubsys`,
  `Combinatorics.SubmodularUniverse.IsOrderBoundedChainClosed`,
  `Combinatorics.SubmodularUniverse.IsOrderProfile`,
  `Combinatorics.SeparationLattice.Subuniv.instSubmodularUniverse`: submodular separation
  universes, bounded-order sublevel systems, and `k`-profiles.
-/

public section

namespace Combinatorics

namespace SeparationLattice

section CanonicalBridges

/-- View any `SeparationLattice` as an `InvolutionLattice`. -/
@[expose, instance_reducible]
def toInvolutionLattice (U : Type*) [SeparationLattice U] : InvolutionLattice U where
  inv := SeparationOrder.rev
  inv_antitone _ _ h := (SeparationOrder.rev_le_rev_iff _ _).mpr h
  inv_inv := SeparationOrder.rev_rev

lemma toInvolutionLattice_def (U : Type*) [SeparationLattice U] :
    @InvolutionLattice.inv U (toInvolutionLattice U) = SeparationOrder.rev := by rfl

@[simp, grind =]
lemma inv_toInvolutionLattice {U : Type*} [SeparationLattice U] (s : U) :
    @InvolutionLattice.inv U (toInvolutionLattice U) s = SeparationOrder.rev s := by rfl

/-- Construct a `SeparationLattice` from any `InvolutionLattice`. -/
@[expose, instance_reducible]
def ofInvolutionLattice (L : Type*) [InvolutionLattice L] : SeparationLattice L where
  __ := SeparationOrder.ofInvolutionLattice L
  __ := (inferInstance : Lattice L)

lemma ofInvolutionLattice_def (L : Type*) [InvolutionLattice L] :
    @SeparationOrder.rev L (ofInvolutionLattice L).toSeparationOrder =
      InvolutionLattice.inv := by rfl

lemma rev_ofInvolutionLattice {L : Type*} [InvolutionLattice L] (a : L) :
    @SeparationOrder.rev L (ofInvolutionLattice L).toSeparationOrder a =
      InvolutionLattice.inv a := by rfl

/-- Canonical `SeparationLattice` structure on any `BooleanAlgebra`, with reversal given by
complementation and underlying `SeparationOrder` definitionally equal to
`SeparationOrder.ofBooleanAlgebra`. -/
@[expose, instance_reducible]
def ofBooleanAlgebra (α : Type*) [BooleanAlgebra α] : SeparationLattice α where
  __ := SeparationOrder.ofBooleanAlgebra α
  __ := (inferInstance : Lattice α)

lemma ofBooleanAlgebra_def (α : Type*) [BooleanAlgebra α] :
    @SeparationOrder.rev α (ofBooleanAlgebra α).toSeparationOrder = Compl.compl := by rfl

lemma rev_ofBooleanAlgebra {α : Type*} [BooleanAlgebra α] (a : α) :
    @SeparationOrder.rev α (ofBooleanAlgebra α).toSeparationOrder a = aᶜ := by rfl

lemma toSeparationOrder_ofBooleanAlgebra (α : Type*) [BooleanAlgebra α] :
    (ofBooleanAlgebra α).toSeparationOrder = SeparationOrder.ofBooleanAlgebra α := by rfl

/-- Scoped `SeparationLattice` instance on Boolean algebras within
`Combinatorics.SeparationLattice`. -/
@[instance_reducible]
scoped instance instBooleanAlgebra {α : Type*} [BooleanAlgebra α] : SeparationLattice α :=
  ofBooleanAlgebra α

end CanonicalBridges

section Subuniverses

variable {U : Type*} [SeparationLattice U]

/-- A subset `A` of a separation lattice `U` is a *subuniverse* if it is closed under `rev` and
binary joins `⊔` (and therefore also under binary meets `⊓` by De Morgan's law). -/
def IsSubuniverse (A : Set U) : Prop :=
  IsRevClosed A ∧ ∀ ⦃s t : U⦄, s ∈ A → t ∈ A → s ⊔ t ∈ A

lemma isSubuniverse_def (A : Set U) :
    IsSubuniverse A ↔ IsRevClosed A ∧ ∀ ⦃s t : U⦄, s ∈ A → t ∈ A → s ⊔ t ∈ A := by rfl

@[simp, grind =]
lemma isSubuniverse_iff {A : Set U} :
    IsSubuniverse A ↔ IsRevClosed A ∧ ∀ ⦃s t : U⦄, s ∈ A → t ∈ A → s ⊔ t ∈ A := by rfl

theorem IsSubuniverse.isRevClosed {A : Set U} (hA : IsSubuniverse A) :
    IsRevClosed A := (isSubuniverse_iff.mp hA).1

theorem IsSubuniverse.rev_mem {A : Set U} (hA : IsSubuniverse A) {s : U} (hs : s ∈ A) :
    SeparationOrder.rev s ∈ A := hA.isRevClosed.rev_mem hs

theorem IsSubuniverse.sup_mem {A : Set U} (hA : IsSubuniverse A) {s t : U}
    (hs : s ∈ A) (ht : t ∈ A) : s ⊔ t ∈ A := (isSubuniverse_iff.mp hA).2 hs ht

/-- Every subuniverse is closed under binary meets `⊓` by De Morgan duality. -/
theorem IsSubuniverse.inf_mem {A : Set U} (hA : IsSubuniverse A) {s t : U}
    (hs : s ∈ A) (ht : t ∈ A) : s ⊓ t ∈ A := by
  have h := hA.rev_mem (hA.sup_mem (hA.rev_mem hs) (hA.rev_mem ht))
  rwa [← rev_inf, SeparationOrder.rev_rev] at h

/-- The full carrier `Set.univ` is a subuniverse. -/
theorem isSubuniverse_univ : IsSubuniverse (Set.univ : Set U) :=
  isSubuniverse_iff.mpr ⟨isRevClosed_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩

end Subuniverses

/-- Bundled subuniverse of a separation lattice `U`. -/
structure Subuniv (U : Type*) [SeparationLattice U] where
  /-- Underlying subset of `U`. -/
  carrier : Set U
  /-- Closure of `carrier` under orientation reversal `rev`. -/
  rev_mem' ⦃s : U⦄ : s ∈ carrier → SeparationOrder.rev s ∈ carrier
  /-- Closure of `carrier` under binary joins `⊔`. -/
  sup_mem' ⦃s t : U⦄ : s ∈ carrier → t ∈ carrier → s ⊔ t ∈ carrier

namespace Subuniv

variable {U : Type*} [SeparationLattice U]

/-- Set-membership coercion on `Subuniv U`. -/
instance instSetLike : SetLike (Subuniv U) U where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

@[ext]
theorem ext {A B : Subuniv U} (h : ∀ s, s ∈ A ↔ s ∈ B) : A = B := SetLike.ext h

/-- The underlying set of a bundled `Subuniv` satisfies `IsSubuniverse`. -/
theorem isSubuniverse (A : Subuniv U) : IsSubuniverse (A : Set U) :=
  isSubuniverse_iff.mpr ⟨A.rev_mem', A.sup_mem'⟩

theorem isRevClosed (A : Subuniv U) : IsRevClosed (A : Set U) :=
  A.isSubuniverse.isRevClosed

theorem rev_mem (A : Subuniv U) {s : U} (hs : s ∈ A) : SeparationOrder.rev s ∈ A :=
  A.rev_mem' hs

theorem sup_mem (A : Subuniv U) {s t : U} (hs : s ∈ A) (ht : t ∈ A) : s ⊔ t ∈ A :=
  A.sup_mem' hs ht

theorem inf_mem (A : Subuniv U) {s t : U} (hs : s ∈ A) (ht : t ∈ A) : s ⊓ t ∈ A :=
  A.isSubuniverse.inf_mem hs ht

/-- Induced `SeparationOrder` instance on a bundled subuniverse `A : Subuniv U`. -/
instance instSeparationOrder (A : Subuniv U) : SeparationOrder A where
  toPartialOrder := inferInstance
  rev s := ⟨SeparationOrder.rev s.1, A.rev_mem s.2⟩
  rev_rev s := Subtype.ext (SeparationOrder.rev_rev s.1)
  rev_le_rev_iff _ _ := SeparationOrder.rev_le_rev_iff _ _

/-- Induced `Lattice` instance on a bundled subuniverse `A : Subuniv U`. -/
instance instLattice (A : Subuniv U) : Lattice A where
  toPartialOrder := inferInstance
  sup s t := ⟨s.1 ⊔ t.1, A.sup_mem s.2 t.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf s t := ⟨s.1 ⊓ t.1, A.inf_mem s.2 t.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂

/-- Induced `SeparationLattice` instance on a bundled subuniverse `A : Subuniv U`. -/
instance instSeparationLattice (A : Subuniv U) : SeparationLattice A where
  toSeparationOrder := instSeparationOrder A
  __ := instLattice A

@[simp, grind =]
lemma coe_rev (A : Subuniv U) (s : A) :
    ((SeparationOrder.rev s : A) : U) = SeparationOrder.rev (s : U) := by rfl

@[simp, grind =]
lemma coe_sup (A : Subuniv U) (s t : A) : ((s ⊔ t : A) : U) = (s : U) ⊔ (t : U) := by rfl

@[simp, grind =]
lemma coe_inf (A : Subuniv U) (s t : A) : ((s ⊓ t : A) : U) = (s : U) ⊓ (t : U) := by rfl

lemma coe_le_coe (A : Subuniv U) {s t : A} : ((s : U) ≤ (t : U)) ↔ s ≤ t := Subtype.coe_le_coe

/-- Bundle a subset `A : Set U` satisfying `IsSubuniverse A` as a `Subuniv U`. -/
@[expose]
def ofIsSubuniverse {A : Set U} (hA : IsSubuniverse A) : Subuniv U where
  carrier := A
  rev_mem' _ hs := hA.rev_mem hs
  sup_mem' _ _ hs ht := hA.sup_mem hs ht

lemma ofIsSubuniverse_def {A : Set U} (hA : IsSubuniverse A) :
    (ofIsSubuniverse hA : Set U) = A := by rfl

@[simp, grind =]
lemma mem_ofIsSubuniverse {A : Set U} (hA : IsSubuniverse A) {s : U} :
    s ∈ ofIsSubuniverse hA ↔ s ∈ A := by rfl

@[simp]
lemma coe_ofIsSubuniverse {A : Set U} (hA : IsSubuniverse A) :
    (ofIsSubuniverse hA : Set U) = A := by rfl

end Subuniv

section SubsystemProfiles

variable {U : Type*} [SeparationLattice U]

/-- A *profile* of a separation subsystem `S ⊆ U` is an orientation `P` of `S` that is
consistent (`IsConsistentOrientation P`) and avoids `{r, s, rev (r ⊔ s)}`. -/
def IsProfile (S P : Set U) : Prop :=
  IsOrientation S P ∧ IsConsistentOrientation P ∧
    ∀ ⦃s t : U⦄, s ∈ P → t ∈ P → SeparationOrder.rev (s ⊔ t) ∉ P

lemma isProfile_def (S P : Set U) :
    IsProfile S P ↔ IsOrientation S P ∧ IsConsistentOrientation P ∧
      ∀ ⦃s t : U⦄, s ∈ P → t ∈ P → SeparationOrder.rev (s ⊔ t) ∉ P := by rfl

@[simp, grind =]
lemma isProfile_iff {S P : Set U} :
    IsProfile S P ↔ IsOrientation S P ∧ IsConsistentOrientation P ∧
      ∀ ⦃s t : U⦄, s ∈ P → t ∈ P → SeparationOrder.rev (s ⊔ t) ∉ P := by rfl

theorem IsProfile.isOrientation {S P : Set U} (hP : IsProfile S P) :
    IsOrientation S P := (isProfile_iff.mp hP).1

theorem IsProfile.isConsistentOrientation {S P : Set U} (hP : IsProfile S P) :
    IsConsistentOrientation P := (isProfile_iff.mp hP).2.1

theorem IsProfile.subset {S P : Set U} (hP : IsProfile S P) : P ⊆ S :=
  hP.isOrientation.subset

theorem IsProfile.rev_sup_notMem {S P : Set U} (hP : IsProfile S P) {s t : U}
    (hs : s ∈ P) (ht : t ∈ P) : SeparationOrder.rev (s ⊔ t) ∉ P :=
  (isProfile_iff.mp hP).2.2 hs ht

/-- Closure of a profile `P` of `S` under joins `s ⊔ t` whenever `s ⊔ t ∈ S`. -/
theorem IsProfile.sup_mem {S P : Set U} (hP : IsProfile S P) {s t : U}
    (hs : s ∈ P) (ht : t ∈ P) (hsup : s ⊔ t ∈ S) : s ⊔ t ∈ P := by
  rcases hP.isOrientation.mem_or_rev_mem hsup with h | h
  · exact h
  · exact False.elim (hP.rev_sup_notMem hs ht h)

theorem IsProfile.not_isDegenerate {S P : Set U} (hP : IsProfile S P) {s : U} (hs : s ∈ S) :
    ¬ SeparationOrder.IsDegenerate s := hP.isOrientation.not_isDegenerate hs

/-- No subsystem containing a degenerate separation admits a profile. -/
theorem IsProfile.not_exists_of_isDegenerate {S : Set U} {s : U} (hs : s ∈ S)
    (hdeg : SeparationOrder.IsDegenerate s) : ¬ ∃ P, IsProfile S P :=
  fun ⟨_, hP⟩ ↦ hP.not_isDegenerate hs hdeg

/-- Every separation in an involution-closed subsystem `S` that is trivial within `S` belongs to
every profile of `S`. -/
theorem IsProfile.mem_of_isTrivial {S P : Set U} (hS : IsRevClosed S)
    (hP : IsProfile S P) {s : U} (hs : s ∈ S)
    (htriv : ∃ t ∈ S, s < t ∧ s < SeparationOrder.rev t) : s ∈ P :=
  hP.isConsistentOrientation.mem_of_isTrivial hS hP.isOrientation hs htriv

/-- Restricting a profile `P` of `S` to an involution-closed subset `T ⊆ S` yields a profile
`P ∩ T` of `T`. -/
theorem IsProfile.inter {S T P : Set U} (hT : IsRevClosed T) (hTS : T ⊆ S)
    (hP : IsProfile S P) : IsProfile T (P ∩ T) :=
  isProfile_iff.mpr ⟨hP.isOrientation.inter_subset hT hTS,
    hP.isConsistentOrientation.inter_subset,
    fun _ _ hs ht hmem ↦ hP.rev_sup_notMem hs.1 ht.1 hmem.1⟩

/-- A *regular profile* of `S ⊆ U` is a profile `P` of `S` containing no co-small separations. -/
def IsRegularProfile (S P : Set U) : Prop :=
  IsProfile S P ∧ ∀ ⦃s : U⦄, s ∈ P → ¬ SeparationOrder.IsCoSmall s

lemma isRegularProfile_def (S P : Set U) :
    IsRegularProfile S P ↔ IsProfile S P ∧ ∀ ⦃s : U⦄, s ∈ P → ¬ SeparationOrder.IsCoSmall s :=
  by rfl

@[simp, grind =]
lemma isRegularProfile_iff {S P : Set U} :
    IsRegularProfile S P ↔ IsProfile S P ∧ ∀ ⦃s : U⦄, s ∈ P → ¬ SeparationOrder.IsCoSmall s :=
  by rfl

theorem IsRegularProfile.isProfile {S P : Set U} (hP : IsRegularProfile S P) : IsProfile S P :=
  (isRegularProfile_iff.mp hP).1

theorem IsRegularProfile.not_isCoSmall {S P : Set U} (hP : IsRegularProfile S P) {s : U}
    (hs : s ∈ P) : ¬ SeparationOrder.IsCoSmall s := (isRegularProfile_iff.mp hP).2 hs

/-- Every small separation belonging to `S` lies in every regular profile of `S`. -/
theorem IsRegularProfile.isSmall_mem {S P : Set U} (hP : IsRegularProfile S P) {s : U}
    (hsS : s ∈ S) (hs : SeparationOrder.IsSmall s) : s ∈ P := by
  rcases hP.isProfile.isOrientation.mem_or_rev_mem hsS with hsP | hisP
  · exact hsP
  · exact False.elim (hP.not_isCoSmall hisP (SeparationOrder.isCoSmall_rev_iff.mpr hs))

/-- Downward closure of a regular profile `P` inside an involution-closed subsystem `S`. -/
theorem IsRegularProfile.mem_of_le {S P : Set U} (hS : IsRevClosed S)
    (hP : IsRegularProfile S P) {s t : U} (hs : s ∈ S) (ht : t ∈ P) (hst : s ≤ t) : s ∈ P :=
  hP.isProfile.isConsistentOrientation.mem_of_le_of_not_isCoSmall hS hP.isProfile.isOrientation
    hs ht hst (hP.not_isCoSmall ht)

/-- In a regular profile `P` of an involution-closed subsystem `S`, `s ⊔ t ∈ P` (when `s, t` and
`s ⊔ t` lie in `S`) holds iff both `s ∈ P` and `t ∈ P`. -/
theorem IsRegularProfile.sup_mem_iff {S P : Set U} (hS : IsRevClosed S)
    (hP : IsRegularProfile S P) {s t : U} (hs : s ∈ S) (ht : t ∈ S) (hsup : s ⊔ t ∈ S) :
    s ⊔ t ∈ P ↔ s ∈ P ∧ t ∈ P :=
  ⟨fun h ↦ ⟨hP.mem_of_le hS hs h le_sup_left, hP.mem_of_le hS ht h le_sup_right⟩,
   fun ⟨hsP, htP⟩ ↦ hP.isProfile.sup_mem hsP htP hsup⟩

/-- Every profile of an involution-closed subsystem containing no small separations is regular. -/
theorem isRegularProfile_of_not_isSmall {S P : Set U} (hS : IsRevClosed S)
    (hreg : ∀ ⦃s : U⦄, s ∈ S → ¬ SeparationOrder.IsSmall s) (hP : IsProfile S P) :
    IsRegularProfile S P :=
  isRegularProfile_iff.mpr ⟨hP, fun _ hs hcs ↦
    hreg (hS.rev_mem (hP.subset hs)) (SeparationOrder.isSmall_rev_iff.mpr hcs)⟩

theorem IsRegularProfile.inter {S T P : Set U} (hT : IsRevClosed T) (hTS : T ⊆ S)
    (hP : IsRegularProfile S P) : IsRegularProfile T (P ∩ T) :=
  isRegularProfile_iff.mpr ⟨hP.isProfile.inter hT hTS, fun _ hs ↦ hP.not_isCoSmall hs.1⟩

/-- A profile `P` of `S ⊆ U` is *closed* (chain-closed) if every nonempty chain `C ⊆ P` admits a
least upper bound in `U` that lies in `P`. -/
def IsClosedProfile (S P : Set U) : Prop :=
  IsProfile S P ∧ ∀ ⦃C : Set U⦄, C ⊆ P → C.Nonempty → IsChain (· ≤ ·) C → ∃ s ∈ P, IsLUB C s

lemma isClosedProfile_def (S P : Set U) :
    IsClosedProfile S P ↔ IsProfile S P ∧
      ∀ ⦃C : Set U⦄, C ⊆ P → C.Nonempty → IsChain (· ≤ ·) C → ∃ s ∈ P, IsLUB C s := by rfl

@[simp, grind =]
lemma isClosedProfile_iff {S P : Set U} :
    IsClosedProfile S P ↔ IsProfile S P ∧
      ∀ ⦃C : Set U⦄, C ⊆ P → C.Nonempty → IsChain (· ≤ ·) C → ∃ s ∈ P, IsLUB C s := by rfl

theorem IsClosedProfile.isProfile {S P : Set U} (hP : IsClosedProfile S P) : IsProfile S P :=
  (isClosedProfile_iff.mp hP).1

theorem IsClosedProfile.exists_isLUB {S P : Set U} (hP : IsClosedProfile S P) {C : Set U}
    (hCP : C ⊆ P) (hCne : C.Nonempty) (hC : IsChain (· ≤ ·) C) : ∃ s ∈ P, IsLUB C s :=
  (isClosedProfile_iff.mp hP).2 hCP hCne hC

/-- A non-degenerate separation `s : U` *distinguishes* two subsets `P, Q : Set U` if `P` and
`Q` contain opposite orientations of `s`. -/
def Distinguishes (s : U) (P Q : Set U) : Prop :=
  ¬ SeparationOrder.IsDegenerate s ∧
    ((s ∈ P ∧ SeparationOrder.rev s ∈ Q) ∨ (SeparationOrder.rev s ∈ P ∧ s ∈ Q))

lemma distinguishes_def (s : U) (P Q : Set U) :
    Distinguishes s P Q ↔ ¬ SeparationOrder.IsDegenerate s ∧
      ((s ∈ P ∧ SeparationOrder.rev s ∈ Q) ∨ (SeparationOrder.rev s ∈ P ∧ s ∈ Q)) := by rfl

@[simp, grind =]
lemma distinguishes_iff {s : U} {P Q : Set U} :
    Distinguishes s P Q ↔ ¬ SeparationOrder.IsDegenerate s ∧
      ((s ∈ P ∧ SeparationOrder.rev s ∈ Q) ∨ (SeparationOrder.rev s ∈ P ∧ s ∈ Q)) := by rfl

theorem Distinguishes.not_isDegenerate {s : U} {P Q : Set U} (h : Distinguishes s P Q) :
    ¬ SeparationOrder.IsDegenerate s := (distinguishes_iff.mp h).1

theorem Distinguishes.symm {s : U} {P Q : Set U} (h : Distinguishes s P Q) :
    Distinguishes s Q P := by
  rcases distinguishes_iff.mp h with ⟨hnd, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact distinguishes_iff.mpr ⟨hnd, .inr ⟨h₂, h₁⟩⟩
  · exact distinguishes_iff.mpr ⟨hnd, .inl ⟨h₂, h₁⟩⟩

theorem distinguishes_comm {s : U} {P Q : Set U} : Distinguishes s P Q ↔ Distinguishes s Q P :=
  ⟨Distinguishes.symm, Distinguishes.symm⟩

theorem distinguishes_rev_iff {s : U} {P Q : Set U} :
    Distinguishes (SeparationOrder.rev s) P Q ↔ Distinguishes s P Q := by
  simp only [distinguishes_iff, SeparationOrder.isDegenerate_rev_iff, SeparationOrder.rev_rev]
  tauto

theorem Distinguishes.ne {S P Q : Set U} (hP : IsProfile S P) {s : U}
    (h : Distinguishes s P Q) : P ≠ Q := by
  rintro rfl
  rcases (distinguishes_iff.mp h).2 with ⟨hs, his⟩ | ⟨his, hs⟩ <;>
    exact hP.isOrientation.toIsPartialOrientation hs his

/-- Any two distinct profiles `P ≠ Q` of the same subsystem `S ⊆ U` are distinguished by some
separation `s ∈ S`. -/
theorem exists_distinguishes_of_ne {S P Q : Set U} (hP : IsProfile S P) (hQ : IsProfile S Q)
    (hne : P ≠ Q) : ∃ s ∈ S, Distinguishes s P Q := by
  obtain ⟨s, hs⟩ := not_forall.mp (Set.ext_iff.not.mp hne)
  by_cases hsP : s ∈ P
  · have hnsQ : s ∉ Q := fun hsQ ↦ hs ⟨fun _ ↦ hsQ, fun _ ↦ hsP⟩
    have hsS : s ∈ S := hP.subset hsP
    have hisQ : SeparationOrder.rev s ∈ Q := (hQ.isOrientation.rev_mem_iff hsS).mpr hnsQ
    exact ⟨s, hsS, distinguishes_iff.mpr ⟨hP.not_isDegenerate hsS, .inl ⟨hsP, hisQ⟩⟩⟩
  · have hsQ : s ∈ Q := Classical.byContradiction fun hnsQ ↦
      hs ⟨fun h ↦ False.elim (hsP h), fun h ↦ False.elim (hnsQ h)⟩
    have hsS : s ∈ S := hQ.subset hsQ
    have hisP : SeparationOrder.rev s ∈ P := (hP.isOrientation.rev_mem_iff hsS).mpr hsP
    exact ⟨s, hsS, distinguishes_iff.mpr ⟨hQ.not_isDegenerate hsS, .inr ⟨hisP, hsQ⟩⟩⟩

/-- A set of separations `T ⊆ U` *distinguishes* a family `F` of subsets of `U` if every pair in
`F` distinguished by some separation in `U` is also distinguished by some `t ∈ T`. -/
def DistinguishesSet (T : Set U) (F : Set (Set U)) : Prop :=
  ∀ ⦃P Q : Set U⦄, P ∈ F → Q ∈ F → (∃ s : U, Distinguishes s P Q) → ∃ t ∈ T, Distinguishes t P Q

lemma distinguishesSet_def (T : Set U) (F : Set (Set U)) :
    DistinguishesSet T F ↔ ∀ ⦃P Q : Set U⦄, P ∈ F → Q ∈ F →
      (∃ s : U, Distinguishes s P Q) → ∃ t ∈ T, Distinguishes t P Q := by rfl

@[simp, grind =]
lemma distinguishesSet_iff {T : Set U} {F : Set (Set U)} :
    DistinguishesSet T F ↔ ∀ ⦃P Q : Set U⦄, P ∈ F → Q ∈ F →
      (∃ s : U, Distinguishes s P Q) → ∃ t ∈ T, Distinguishes t P Q := by rfl

end SubsystemProfiles

end SeparationLattice

section SetSeparationBridges

/-- `SeparationLattice.IsProfile S P` on `SetSeparation V` agrees with `Combinatorics.IsProfile`.
-/
theorem isProfile_setSeparation_iff {V : Type*} {S P : Set (SetSeparation V)} :
    SeparationLattice.IsProfile S P ↔ IsProfile S P := by
  rw [SeparationLattice.isProfile_iff, isProfile_def, isProfileProp_def]

/-- `SeparationLattice.IsRegularProfile S P` on `SetSeparation V` agrees with
`Combinatorics.IsRegularProfile`. -/
theorem isRegularProfile_setSeparation_iff {V : Type*} {S P : Set (SetSeparation V)} :
    SeparationLattice.IsRegularProfile S P ↔ IsRegularProfile S P := by
  rw [SeparationLattice.isRegularProfile_iff, isRegularProfile_def,
    isProfile_setSeparation_iff, SeparationOrder.isRegular_setSeparation_iff_forall_not_isCoSmall]

/-- Every `SetSeparation V` tangle induces a `SeparationLattice.IsRegularProfile`. -/
theorem isProfile_of_isSetTangle {V : Type*} {S τ : Set (SetSeparation V)}
    (hτ : IsSetTangle S τ) : SeparationLattice.IsRegularProfile S τ :=
  isRegularProfile_setSeparation_iff.mpr hτ.toIsRegularProfile

end SetSeparationBridges

/-- A *submodular universe of separations* is a separation lattice equipped with a symmetric
submodular natural-number order function `ord : U → ℕ`. -/
class SubmodularUniverse (U : Type*) extends SeparationLattice U where
  /-- Nonnegative integer order function on separations in `U`. -/
  ord : U → ℕ
  /-- Invariance of the order function under orientation reversal `rev`. -/
  ord_rev' (s : U) : ord (SeparationOrder.rev s) = ord s
  /-- Submodularity `ord (s ⊔ t) + ord (s ⊓ t) ≤ ord s + ord t` across the separation lattice. -/
  ord_submodular : TauCeti.IsSubmodular ord

namespace SubmodularUniverse

variable {U : Type*} [SubmodularUniverse U]

/-- Invariance of the order function under orientation reversal `SeparationOrder.rev`. -/
@[simp, grind =]
theorem ord_rev (s : U) : ord (SeparationOrder.rev s) = ord s :=
  ord_rev' s

/-- Submodular inequality `ord (s ⊔ t) + ord (s ⊓ t) ≤ ord s + ord t` on `U`. -/
theorem ord_sup_add_ord_inf_le (s t : U) :
    ord (s ⊔ t) + ord (s ⊓ t) ≤ ord s + ord t := ord_submodular.apply s t

variable (U) in
/-- The order function `ord` of a submodular universe satisfies `Combinatorics.IsOrderFunction`. -/
theorem isOrderFunction_ord : IsOrderFunction (ord (U := U)) :=
  ⟨fun _ ↦ Nat.zero_le _, ord_rev⟩

variable (U) in
/-- Bounded-order subsystem `S_k = {s ∈ U | ord s < k}` of separations of order `< k`, defined via
`Combinatorics.sublevel`. -/
@[expose]
def ordSubsys (k : ℕ) : Set U := sublevel Set.univ ord k

variable (U) in
lemma ordSubsys_def (k : ℕ) : ordSubsys U k = {s : U | ord s < k} := by
  ext s; simp [ordSubsys]

@[simp, grind =]
lemma mem_ordSubsys_iff {k : ℕ} {s : U} : s ∈ ordSubsys U k ↔ ord s < k := by
  simp [ordSubsys]

@[simp]
lemma ordSubsys_zero : ordSubsys U 0 = ∅ := by ext s; simp

/-- Every bounded-order subsystem `ordSubsys U k` is closed under `rev`. -/
theorem isRevClosed_ordSubsys (k : ℕ) : IsRevClosed (ordSubsys U k) :=
  isRevClosed_univ.sublevel ord_rev k

/-- Monotonicity of `ordSubsys U k` in the order bound `k`. -/
theorem ordSubsys_mono {k l : ℕ} (h : k ≤ l) : ordSubsys U k ⊆ ordSubsys U l :=
  sublevel_mono_right h

/-- Every bounded-order subsystem `ordSubsys U k` of a submodular universe is structurally
submodular (`Combinatorics.IsStructurallySubmodular`). -/
theorem isStructurallySubmodular_ordSubsys (k : ℕ) :
    IsStructurallySubmodular (ordSubsys U k) :=
  isStructurallySubmodular_sublevel_of_isSubmodular (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) ord_submodular k

variable (U) in
/-- A submodular universe `U` has *chain-closed bounded-order subsystems* if for every `k : ℕ` and
every nonempty chain `C ⊆ ordSubsys U k`, any least upper bound `s` of `C` in `U` also satisfies
`ord s < k`. -/
def IsOrderBoundedChainClosed : Prop :=
  ∀ (k : ℕ) ⦃C : Set U⦄, C ⊆ ordSubsys U k → C.Nonempty → IsChain (· ≤ ·) C →
    ∀ ⦃s : U⦄, IsLUB C s → s ∈ ordSubsys U k

variable (U) in
lemma isOrderBoundedChainClosed_def :
    IsOrderBoundedChainClosed U ↔ ∀ (k : ℕ) ⦃C : Set U⦄, C ⊆ ordSubsys U k → C.Nonempty →
      IsChain (· ≤ ·) C → ∀ ⦃s : U⦄, IsLUB C s → s ∈ ordSubsys U k := by rfl

lemma isOrderBoundedChainClosed_iff :
    IsOrderBoundedChainClosed U ↔ ∀ (k : ℕ) ⦃C : Set U⦄, C ⊆ ordSubsys U k → C.Nonempty →
      IsChain (· ≤ ·) C → ∀ ⦃s : U⦄, IsLUB C s → s ∈ ordSubsys U k := by rfl

/-- Predicate stating that `P : Set U` is a *`k`-profile* of `U`, i.e., a profile of
`ordSubsys U k`. -/
def IsOrderProfile (k : ℕ) (P : Set U) : Prop :=
  SeparationLattice.IsProfile (ordSubsys U k) P

lemma isOrderProfile_def (k : ℕ) (P : Set U) :
    IsOrderProfile k P ↔ SeparationLattice.IsProfile (ordSubsys U k) P := by rfl

@[simp, grind =]
lemma isOrderProfile_iff {k : ℕ} {P : Set U} :
    IsOrderProfile k P ↔ SeparationLattice.IsProfile (ordSubsys U k) P := by rfl

/-- The unique `0`-profile of any submodular universe is the empty set `∅`. -/
theorem isOrderProfile_zero_iff (P : Set U) : IsOrderProfile 0 P ↔ P = ∅ := by
  rw [isOrderProfile_iff, ordSubsys_zero]
  refine ⟨fun h ↦ Set.eq_empty_of_subset h.subset rfl, ?_⟩
  rintro rfl
  exact SeparationLattice.isProfile_iff.mpr
    ⟨(isOrientation_def _ _).mpr ⟨Set.Subset.rfl, fun _ h ↦ False.elim h⟩,
      fun _ _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩

end SubmodularUniverse

namespace SeparationLattice.Subuniv

variable {U : Type*} [SubmodularUniverse U]

/-- Restriction of a `SubmodularUniverse` structure to any bundled subuniverse `A : Subuniv U`. -/
instance instSubmodularUniverse (A : Subuniv U) : SubmodularUniverse A where
  toSeparationLattice := instSeparationLattice A
  ord s := SubmodularUniverse.ord (s : U)
  ord_rev' s := SubmodularUniverse.ord_rev (s : U)
  ord_submodular := (TauCeti.isSubmodular_def _).mpr fun s t ↦
    SubmodularUniverse.ord_sup_add_ord_inf_le (s : U) (t : U)

@[simp, grind =]
lemma coe_ord (A : Subuniv U) (s : A) :
    SubmodularUniverse.ord s = SubmodularUniverse.ord (s : U) := by rfl

lemma mem_ordSubsys_subuniv_iff (A : Subuniv U) {k : ℕ} {s : A} :
    s ∈ SubmodularUniverse.ordSubsys A k ↔ (s : U) ∈ SubmodularUniverse.ordSubsys U k := by
  simp

end SeparationLattice.Subuniv

end Combinatorics
