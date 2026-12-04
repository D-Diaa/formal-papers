module

public import PaperLib.GroupTheory.Formation.Basic
public import Mathlib.GroupTheory.IsSubnormal

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Fitting Classes, Fitting Radicals, Fitting Products, and Injectors

Foundational definitions and closure predicates for Fitting classes (`IsSnClosed`,
`IsNormalJoinClosed`, `IsFittingClass`, `IsNonemptyFittingClass`, `FittingClass`), standard
Fitting classes (`trivialGroupClass`, `nilpotentClass`, `piGroupClass`, `solvablePiClass`,
`nilpotentPiClass`, `pGroupClass`), Fitting radicals (`fittingRadical`), Fitting products and
iterated Fitting powers (`fittingProduct`, `iterFittingPow`), Fitting closures (`fittingClosure`),
prime supports (`primeSupport`), $\mathfrak{F}$-maximal subgroups (`IsFMaximal`),
$\mathfrak{F}$-injectors (`IsFInjector`), and $\mathfrak{F}$-constrained groups
(`IsFConstrained`), together with private `[Nontrivial]` separation witnesses on $C_2$,
$\mathrm{Sym}(3)$, and $A_5$.

## Main definitions

- `PaperLib.GroupClass.IsSnClosed`, `PaperLib.GroupClass.IsNormalJoinClosed`,
  `PaperLib.GroupClass.IsFittingClass`, `PaperLib.GroupClass.IsNonemptyFittingClass`,
  `PaperLib.GroupClass.FittingClass`: normal-subgroup closure ($S_n$), normal-join closure ($N_0$),
  Fitting-class predicates, and the bundled `FittingClass` lattice (`PartialOrder`,
  `SemilatticeInf`, `OrderTop`).
- `PaperLib.GroupClass.trivialGroupClass`, `PaperLib.GroupClass.nilpotentClass`,
  `PaperLib.GroupClass.piGroupClass`, `PaperLib.GroupClass.solvablePiClass`,
  `PaperLib.GroupClass.nilpotentPiClass`, `PaperLib.GroupClass.pGroupClass`: standard group
  classes and their bundled `FittingClass` instances.
- `PaperLib.GroupClass.fittingRadical`, `PaperLib.GroupClass.fittingProduct`,
  `PaperLib.GroupClass.iterFittingPow`, `PaperLib.GroupClass.fittingClosure`,
  `PaperLib.GroupClass.primeSupport`: radicals, products, closures, and prime support
  $\pi(\mathfrak{F})$.
- `PaperLib.Subgroup.IsFMaximal`, `PaperLib.Subgroup.IsFInjector`,
  `PaperLib.Group.IsFConstrained`: $\mathfrak{F}$-maximal subgroups, $\mathfrak{F}$-injectors, and
  $\mathfrak{F}$-constrained groups.

## Main results

- `PaperLib.GroupClass.IsFittingClass.of_isSubnormal`, `PaperLib.GroupClass.isFittingClass_iInf`:
  subnormal closure and complete-meet closure of Fitting classes.
- `PaperLib.GroupClass.isNonemptyFittingClass_nilpotentClass`,
  `PaperLib.GroupClass.isNonemptyFittingClass_piGroupClass`,
  `PaperLib.GroupClass.isNonemptyFittingClass_solvableClass`,
  `PaperLib.GroupClass.isNonemptyFittingClass_pGroupClass`: nonempty Fitting-class proofs for
  standard group classes.
- `PaperLib.GroupClass.instNormalFittingRadicalOfGroupClass`,
  `PaperLib.GroupClass.characteristic_fittingRadical`: normality and characteristicness of the
  $\mathfrak{F}$-radical.

## References

- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics 4,
  Walter de Gruyter, Berlin, 1992, doi:10.1515/9783110870138.
- A. Ballester-Bolinches and L. M. Ezquerro, *Classes of Finite Groups*, Mathematics and Its
  Applications 584, Springer, Dordrecht, 2006, doi:10.1007/1-4020-4719-3.
- B. Fischer, W. Gaschütz, and B. Hartley, *Injektoren endlicher auflösbarer Gruppen*,
  Math. Z. 102 (1967), 337–339, doi:10.1007/bf01111070.
-/

public section

open scoped IsMulCommutative Pointwise

universe u

namespace PaperLib

/-! ### 1. Normal closure conditions, Fitting classes, and bundled `FittingClass` -/

namespace GroupClass

section FittingClassDefs

variable {ℭ ℭ₁ ℭ₂ : GroupClass.{u}}

/-- A `GroupClass` is *normal-subgroup closed on finite groups* ($S_n$-closed) if whenever a
finite group $G$ belongs to $\mathfrak{F}$ and $N \trianglelefteq G$, we also have
$N \in \mathfrak{F}$. -/
def IsSnClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], ℭ G → ℭ N

/-- Definitional expansion of `IsSnClosed`. -/
theorem isSnClosed_def (ℭ : GroupClass.{u}) :
    IsSnClosed ℭ =
      (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], ℭ G → ℭ N) := by rfl

/-- Characterization of `IsSnClosed`. -/
@[grind =]
theorem isSnClosed_iff :
    IsSnClosed ℭ ↔
      ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], ℭ G → ℭ N := by rfl

/-- Intersection of two $S_n$-closed group classes is $S_n$-closed. -/
theorem IsSnClosed.inf (h₁ : IsSnClosed ℭ₁) (h₂ : IsSnClosed ℭ₂) : IsSnClosed (ℭ₁ ⊓ ℭ₂) :=
  fun G _ _ N _ ⟨hG₁, hG₂⟩ ↦ ⟨h₁ G N hG₁, h₂ G N hG₂⟩

/-- Normal subgroup closure from `IsSnClosed`. -/
theorem IsSnClosed.of_normal (hℭ : IsSnClosed ℭ) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : ℭ G) : ℭ N :=
  hℭ G N hG

/-- Every subgroup-closed group class is $S_n$-closed. -/
theorem IsSubgroupClosed.isSnClosed (h : IsSubgroupClosed ℭ) : IsSnClosed ℭ :=
  fun G _ _ N _ hG ↦ (isSubgroupClosed_iff.mp h) G N hG

private lemma iInf_groupClass_iff {ι : Type*} (f : ι → GroupClass.{u})
    (G : Type u) [Group G] : (⨅ i, f i) G ↔ ∀ i, f i G := by
  simp only [iInf_apply, iInf_Prop_eq]

/-- An indexed infimum of $S_n$-closed group classes is $S_n$-closed. -/
theorem isSnClosed_iInf {ι : Type*} (f : ι → GroupClass.{u}) (hf : ∀ i, IsSnClosed (f i)) :
    IsSnClosed (⨅ i, f i) := fun G _ _ N _ hG ↦ by
  rw [iInf_groupClass_iff] at hG ⊢
  exact fun i ↦ hf i G N (hG i)

/-- The universal group class $\top$ is $S_n$-closed. -/
theorem isSnClosed_top : IsSnClosed (⊤ : GroupClass.{u}) := fun _ _ _ _ _ _ ↦ trivial

/-- An $S_n$-closed isomorphism-closed group class is closed under subnormal subgroups of finite
groups. -/
theorem IsSnClosed.of_isSubnormal (hG : IsGroupClass ℭ) (hSn : IsSnClosed ℭ)
    {G : Type u} [Group G] [Finite G] {K : Subgroup G} (hsub : K.IsSubnormal) (hℭG : ℭ G) :
    ℭ K := by
  induction hsub with
  | top => exact hG.of_mulEquiv Subgroup.topEquiv.symm hℭG
  | step A B hAB _ hAnorm ih =>
    have : (A.subgroupOf B).Normal := hAnorm
    exact hG.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hAB) (hSn B (A.subgroupOf B) ih)

/-- A `GroupClass` is *normal-join closed on finite groups* ($N_0$-closed) if whenever $G$ is
finite and $N_1, N_2 \trianglelefteq G$ belong to $\mathfrak{F}$, then $N_1 \sqcup N_2$ belongs
to $\mathfrak{F}$. -/
def IsNormalJoinClosed (ℭ : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
    ℭ N₁ → ℭ N₂ → ℭ ↥(N₁ ⊔ N₂)

/-- Definitional expansion of `IsNormalJoinClosed`. -/
theorem isNormalJoinClosed_def (ℭ : GroupClass.{u}) :
    IsNormalJoinClosed ℭ =
      (∀ (G : Type u) [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        ℭ N₁ → ℭ N₂ → ℭ ↥(N₁ ⊔ N₂)) := by rfl

/-- Characterization of `IsNormalJoinClosed`. -/
@[grind =]
theorem isNormalJoinClosed_iff :
    IsNormalJoinClosed ℭ ↔
      ∀ (G : Type u) [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal],
        ℭ N₁ → ℭ N₂ → ℭ ↥(N₁ ⊔ N₂) := by rfl

/-- Normal join closure from `IsNormalJoinClosed`. -/
theorem IsNormalJoinClosed.sup_of_normal (hℭ : IsNormalJoinClosed ℭ) {G : Type u} [Group G]
    [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal] (h₁ : ℭ N₁) (h₂ : ℭ N₂) :
    ℭ ↥(N₁ ⊔ N₂) :=
  hℭ G N₁ N₂ h₁ h₂

/-- Intersection of two $N_0$-closed group classes is $N_0$-closed. -/
theorem IsNormalJoinClosed.inf (h₁ : IsNormalJoinClosed ℭ₁) (h₂ : IsNormalJoinClosed ℭ₂) :
    IsNormalJoinClosed (ℭ₁ ⊓ ℭ₂) :=
  fun G _ _ N₁ N₂ _ _ ⟨h1₁, h1₂⟩ ⟨h2₁, h2₂⟩ ↦ ⟨h₁ G N₁ N₂ h1₁ h2₁, h₂ G N₁ N₂ h1₂ h2₂⟩

/-- An indexed infimum of $N_0$-closed group classes is $N_0$-closed. -/
theorem isNormalJoinClosed_iInf {ι : Type*} (f : ι → GroupClass.{u})
    (hf : ∀ i, IsNormalJoinClosed (f i)) :
    IsNormalJoinClosed (⨅ i, f i) := fun G _ _ N₁ N₂ _ _ hN₁ hN₂ ↦ by
  rw [iInf_groupClass_iff] at hN₁ hN₂ ⊢
  exact fun i ↦ hf i G N₁ N₂ (hN₁ i) (hN₂ i)

/-- The universal group class $\top$ is $N_0$-closed. -/
theorem isNormalJoinClosed_top : IsNormalJoinClosed (⊤ : GroupClass.{u}) :=
  fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- A `GroupClass` is a *Fitting class* if it is invariant under group isomorphisms (`MulEquiv`)
and satisfies both $S_n$-closure and $N_0$-closure on finite groups. Notice that the empty class
$\bot$ is allowed; see `IsNonemptyFittingClass` when trivial groups must belong to $\mathfrak{F}$.
-/
def IsFittingClass (ℭ : GroupClass.{u}) : Prop :=
  (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → ℭ G → ℭ H) ∧
    IsSnClosed ℭ ∧ IsNormalJoinClosed ℭ

/-- Definitional expansion of `IsFittingClass`. -/
theorem isFittingClass_def (ℭ : GroupClass.{u}) :
    IsFittingClass ℭ =
      ((∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → ℭ G → ℭ H) ∧
        IsSnClosed ℭ ∧ IsNormalJoinClosed ℭ) := by rfl

/-- Logical characterization of `IsFittingClass`. -/
@[grind =]
theorem isFittingClass_iff :
    IsFittingClass ℭ ↔
      (∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → ℭ G → ℭ H) ∧
        IsSnClosed ℭ ∧ IsNormalJoinClosed ℭ := by rfl

/-- Transport membership in a Fitting class along a group isomorphism. -/
theorem IsFittingClass.of_mulEquiv (hℭ : IsFittingClass ℭ) {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (hG : ℭ G) : ℭ H :=
  hℭ.1 e hG

/-- Membership equivalence in a Fitting class along a group isomorphism. -/
theorem IsFittingClass.congr (hℭ : IsFittingClass ℭ) {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) : ℭ G ↔ ℭ H :=
  ⟨hℭ.of_mulEquiv e, hℭ.of_mulEquiv e.symm⟩

/-- Every Fitting class is $S_n$-closed on finite groups. -/
theorem IsFittingClass.isSnClosed (hℭ : IsFittingClass ℭ) : IsSnClosed ℭ := hℭ.2.1

/-- Every Fitting class is $N_0$-closed on finite groups. -/
theorem IsFittingClass.isNormalJoinClosed (hℭ : IsFittingClass ℭ) : IsNormalJoinClosed ℭ := hℭ.2.2

/-- Normal subgroup closure of a Fitting class on finite groups. -/
theorem IsFittingClass.of_normal (hℭ : IsFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hG : ℭ G) : ℭ N :=
  hℭ.2.1 G N hG

/-- Normal join closure of a Fitting class on finite groups. -/
theorem IsFittingClass.sup_of_normal (hℭ : IsFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal] (h₁ : ℭ N₁) (h₂ : ℭ N₂) : ℭ ↥(N₁ ⊔ N₂) :=
  hℭ.2.2 G N₁ N₂ h₁ h₂

/-- Subnormal subgroup closure of a Fitting class on finite groups. -/
theorem IsFittingClass.of_isSubnormal (hℭ : IsFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {K : Subgroup G} (hsub : K.IsSubnormal) (hG : ℭ G) : ℭ K := by
  induction hsub with
  | top => exact hℭ.of_mulEquiv Subgroup.topEquiv.symm hG
  | step A B hAB _ hAnorm ih =>
    have : (A.subgroupOf B).Normal := hAnorm
    exact hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hAB) (hℭ.of_normal (A.subgroupOf B) ih)

/-- Intersection of two Fitting classes is a Fitting class. -/
theorem IsFittingClass.inf (h₁ : IsFittingClass ℭ₁) (h₂ : IsFittingClass ℭ₂) :
    IsFittingClass (ℭ₁ ⊓ ℭ₂) :=
  ⟨fun e ⟨hG₁, hG₂⟩ ↦ ⟨h₁.of_mulEquiv e hG₁, h₂.of_mulEquiv e hG₂⟩,
    h₁.2.1.inf h₂.2.1, h₁.2.2.inf h₂.2.2⟩

/-- Indexed infimum of Fitting classes is a Fitting class. -/
theorem isFittingClass_iInf {ι : Type*} (f : ι → GroupClass.{u})
    (hf : ∀ i, IsFittingClass (f i)) :
    IsFittingClass (⨅ i, f i) :=
  ⟨fun e hG ↦ by
      rw [iInf_groupClass_iff] at hG ⊢
      exact fun i ↦ (hf i).of_mulEquiv e (hG i),
    isSnClosed_iInf f fun i ↦ (hf i).2.1,
    isNormalJoinClosed_iInf f fun i ↦ (hf i).2.2⟩

/-- The universal group class $\top$ is a Fitting class. -/
theorem isFittingClass_top : IsFittingClass (⊤ : GroupClass.{u}) :=
  ⟨fun _ _ ↦ trivial, isSnClosed_top, isNormalJoinClosed_top⟩

/-- The empty group class $\bot$ is a Fitting class. -/
theorem isFittingClass_bot : IsFittingClass (⊥ : GroupClass.{u}) :=
  ⟨fun _ h ↦ h, fun _ _ _ _ _ h ↦ h, fun _ _ _ _ _ _ _ h _ ↦ h⟩

/-- A `GroupClass` is a *nonempty Fitting class* if it is a Fitting class containing all
subsingleton groups (i.e., `IsGroupClass`, $S_n$-closed, and $N_0$-closed). -/
def IsNonemptyFittingClass (ℭ : GroupClass.{u}) : Prop :=
  IsGroupClass ℭ ∧ IsSnClosed ℭ ∧ IsNormalJoinClosed ℭ

/-- Definitional expansion of `IsNonemptyFittingClass`. -/
theorem isNonemptyFittingClass_def (ℭ : GroupClass.{u}) :
    IsNonemptyFittingClass ℭ = (IsGroupClass ℭ ∧ IsSnClosed ℭ ∧ IsNormalJoinClosed ℭ) := by rfl

/-- Logical characterization of `IsNonemptyFittingClass`. -/
@[grind =]
theorem isNonemptyFittingClass_iff :
    IsNonemptyFittingClass ℭ ↔ IsGroupClass ℭ ∧ IsSnClosed ℭ ∧ IsNormalJoinClosed ℭ := by rfl

/-- A nonempty Fitting class is in particular a Fitting class. -/
theorem IsNonemptyFittingClass.isFittingClass (hℭ : IsNonemptyFittingClass ℭ) :
    IsFittingClass ℭ :=
  ⟨fun e ↦ hℭ.1.of_mulEquiv e, hℭ.2.1, hℭ.2.2⟩

/-- A nonempty Fitting class is isomorphism-closed (`IsGroupClass`). -/
theorem IsNonemptyFittingClass.isGroupClass (hℭ : IsNonemptyFittingClass ℭ) : IsGroupClass ℭ :=
  hℭ.1

/-- Every nonempty Fitting class is $S_n$-closed on finite groups. -/
theorem IsNonemptyFittingClass.isSnClosed (hℭ : IsNonemptyFittingClass ℭ) : IsSnClosed ℭ :=
  hℭ.2.1

/-- Every nonempty Fitting class is $N_0$-closed on finite groups. -/
theorem IsNonemptyFittingClass.isNormalJoinClosed (hℭ : IsNonemptyFittingClass ℭ) :
    IsNormalJoinClosed ℭ :=
  hℭ.2.2

/-- Equivalence between `IsNonemptyFittingClass ℭ` and `IsFittingClass ℭ` together with a
subsingleton member (`Multiplicative PUnit`). -/
theorem isNonemptyFittingClass_iff_isFittingClass_and_subsingleton :
    IsNonemptyFittingClass ℭ ↔ IsFittingClass ℭ ∧ ℭ (Multiplicative PUnit.{u + 1}) := by
  refine ⟨fun h ↦ ⟨h.isFittingClass, h.1.of_subsingleton _⟩, fun ⟨hF, h1⟩ ↦ ?_⟩
  refine ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ ?_, hF.1⟩, hF.2⟩
  have : Unique G := uniqueOfSubsingleton 1
  exact hF.of_mulEquiv (MulEquiv.ofUnique (M := Multiplicative PUnit.{u + 1}) (N := G)) h1

/-- Equivalence between `IsNonemptyFittingClass ℭ` and `IsFittingClass ℭ` together with
nonemptiness on some finite group. -/
theorem isNonemptyFittingClass_iff_isFittingClass_and_exists_finite :
    IsNonemptyFittingClass ℭ ↔
      IsFittingClass ℭ ∧ ∃ (G : Type u) (_ : Group G) (_ : Finite G), ℭ G := by
  rw [isNonemptyFittingClass_iff_isFittingClass_and_subsingleton]
  refine and_congr_right fun hF ↦ ⟨fun h ↦ ⟨_, inferInstance, inferInstance, h⟩, ?_⟩
  rintro ⟨G, _, _, hG⟩
  have : (⊥ : Subgroup G).Normal := inferInstance
  exact hF.of_mulEquiv (MulEquiv.ofUnique (M := ↥(⊥ : Subgroup G))
    (N := Multiplicative PUnit.{u + 1})) (hF.of_normal ⊥ hG)

/-- A nonempty Fitting class contains every subsingleton group. -/
theorem IsNonemptyFittingClass.of_subsingleton (hℭ : IsNonemptyFittingClass ℭ)
    (G : Type u) [Group G] [Subsingleton G] : ℭ G :=
  hℭ.1.of_subsingleton G

/-- A nonempty Fitting class is closed under group isomorphisms. -/
theorem IsNonemptyFittingClass.of_mulEquiv (hℭ : IsNonemptyFittingClass ℭ) {G H : Type u}
    [Group G] [Group H] (e : G ≃* H) (hG : ℭ G) : ℭ H :=
  hℭ.1.of_mulEquiv e hG

/-- Membership equivalence in a nonempty Fitting class along a group isomorphism. -/
theorem IsNonemptyFittingClass.congr (hℭ : IsNonemptyFittingClass ℭ) {G H : Type u}
    [Group G] [Group H] (e : G ≃* H) : ℭ G ↔ ℭ H :=
  hℭ.1.congr e

/-- Normal subgroup closure of a nonempty Fitting class on finite groups. -/
theorem IsNonemptyFittingClass.of_normal (hℭ : IsNonemptyFittingClass ℭ) {G : Type u}
    [Group G] [Finite G] (N : Subgroup G) [N.Normal] (hG : ℭ G) : ℭ N :=
  hℭ.2.1 G N hG

/-- Normal join closure of a nonempty Fitting class on finite groups. -/
theorem IsNonemptyFittingClass.sup_of_normal (hℭ : IsNonemptyFittingClass ℭ) {G : Type u}
    [Group G] [Finite G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal] (h₁ : ℭ N₁) (h₂ : ℭ N₂) :
    ℭ ↥(N₁ ⊔ N₂) :=
  hℭ.2.2 G N₁ N₂ h₁ h₂

/-- Subnormal subgroup closure of a nonempty Fitting class on finite groups. -/
theorem IsNonemptyFittingClass.of_isSubnormal (hℭ : IsNonemptyFittingClass ℭ) {G : Type u}
    [Group G] [Finite G] {K : Subgroup G} (hsub : K.IsSubnormal) (hG : ℭ G) : ℭ K :=
  hℭ.isFittingClass.of_isSubnormal hsub hG

/-- Intersection of two nonempty Fitting classes is a nonempty Fitting class. -/
theorem IsNonemptyFittingClass.inf (h₁ : IsNonemptyFittingClass ℭ₁)
    (h₂ : IsNonemptyFittingClass ℭ₂) : IsNonemptyFittingClass (ℭ₁ ⊓ ℭ₂) :=
  ⟨h₁.1.inf h₂.1, h₁.2.1.inf h₂.2.1, h₁.2.2.inf h₂.2.2⟩

/-- Indexed infimum of nonempty Fitting classes is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_iInf {ι : Type*} (f : ι → GroupClass.{u})
    (hf : ∀ i, IsNonemptyFittingClass (f i)) :
    IsNonemptyFittingClass (⨅ i, f i) :=
  ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ by
      rw [iInf_groupClass_iff]
      exact fun i ↦ (hf i).of_subsingleton G,
      fun e hG ↦ by
      rw [iInf_groupClass_iff] at hG ⊢
      exact fun i ↦ (hf i).of_mulEquiv e (hG i)⟩,
    isSnClosed_iInf f fun i ↦ (hf i).2.1,
    isNormalJoinClosed_iInf f fun i ↦ (hf i).2.2⟩

/-- The universal group class $\top$ is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_top : IsNonemptyFittingClass (⊤ : GroupClass.{u}) :=
  ⟨isGroupClass_top, isSnClosed_top, isNormalJoinClosed_top⟩

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields (`GroupClass` unfolds to a `Prop`-valued predicate). -/
/-- A bundled nonempty *Fitting class* of groups in universe `u`. -/
@[expose] def FittingClass : Type (u + 1) :=
  { ℭ : GroupClass.{u} // IsNonemptyFittingClass ℭ }

/-- The underlying group class of a bundled `FittingClass`. -/
@[expose] def FittingClass.carrier (F : FittingClass.{u}) : GroupClass.{u} := F.1

/-- Proof that the underlying group class of a bundled `FittingClass` is a nonempty Fitting
class. -/
theorem FittingClass.isNonemptyFittingClass (F : FittingClass.{u}) :
    IsNonemptyFittingClass F.carrier := F.2

/-- Construct a bundled `FittingClass` from a `GroupClass` and a proof that it is a nonempty
Fitting class. -/
@[expose] def FittingClass.mk (carrier : GroupClass.{u})
    (h : IsNonemptyFittingClass carrier) : FittingClass.{u} :=
  ⟨carrier, h⟩

/-- Coercion from a bundled `FittingClass` to its underlying `GroupClass`. -/
instance instCoeFittingClassGroupClass : Coe FittingClass.{u} GroupClass.{u} :=
  ⟨FittingClass.carrier⟩

/-- Extensionality for bundled Fitting classes via their underlying group classes. -/
@[ext]
theorem FittingClass.ext {F₁ F₂ : FittingClass.{u}}
    (h : (F₁ : GroupClass.{u}) = (F₂ : GroupClass.{u})) : F₁ = F₂ :=
  Subtype.ext h

/-- Bundled Fitting classes are partially ordered by inclusion of underlying group classes. -/
instance instPartialOrderFittingClass : PartialOrder FittingClass.{u} where
  le F₁ F₂ := F₁.carrier ≤ F₂.carrier
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := FittingClass.ext (le_antisymm h₁ h₂)

/-- Bundled Fitting classes form a meet-semilattice under intersection. -/
instance instSemilatticeInfFittingClass : SemilatticeInf FittingClass.{u} where
  inf F₁ F₂ := ⟨F₁.carrier ⊓ F₂.carrier, F₁.isNonemptyFittingClass.inf F₂.isNonemptyFittingClass⟩
  inf_le_left _ _ := inf_le_left (α := GroupClass.{u})
  inf_le_right _ _ := inf_le_right (α := GroupClass.{u})
  le_inf _ _ _ h₁ h₂ := le_inf (α := GroupClass.{u}) h₁ h₂

/-- The universal Fitting class $\top$ is the top element of `FittingClass`. -/
instance instOrderTopFittingClass : OrderTop FittingClass.{u} where
  top := ⟨⊤, isNonemptyFittingClass_top⟩
  le_top _ _ _ _ := trivial

/-- Order characterization for bundled Fitting classes via their underlying group classes. -/
theorem FittingClass.le_iff {F₁ F₂ : FittingClass.{u}} :
    F₁ ≤ F₂ ↔ (F₁ : GroupClass.{u}) ≤ (F₂ : GroupClass.{u}) := by rfl

/-- Coercion of a binary meet of `FittingClass`es. -/
@[simp]
theorem FittingClass.coe_inf (F₁ F₂ : FittingClass.{u}) :
    ((F₁ ⊓ F₂ : FittingClass.{u}) : GroupClass.{u}) =
      (F₁ : GroupClass.{u}) ⊓ (F₂ : GroupClass.{u}) := by rfl

/-- Coercion of the top `FittingClass`. -/
@[simp]
theorem FittingClass.coe_top :
    ((⊤ : FittingClass.{u}) : GroupClass.{u}) = (⊤ : GroupClass.{u}) := by rfl

/-- Indexed infimum of bundled `FittingClass`es. -/
def FittingClass.iInf {ι : Type*} (f : ι → FittingClass.{u}) : FittingClass.{u} :=
  ⟨⨅ i, (f i : GroupClass.{u}), isNonemptyFittingClass_iInf _ fun i ↦ (f i).isNonemptyFittingClass⟩

/-- Definitional expansion of `FittingClass.iInf`. -/
theorem FittingClass.iInf_def {ι : Type*} (f : ι → FittingClass.{u}) :
    FittingClass.iInf f =
      ⟨⨅ i, (f i : GroupClass.{u}),
        isNonemptyFittingClass_iInf _ fun i ↦ (f i).isNonemptyFittingClass⟩ := by rfl

/-- Coercion of `FittingClass.iInf` to `GroupClass`. -/
@[simp, grind =]
theorem FittingClass.coe_iInf {ι : Type*} (f : ι → FittingClass.{u}) :
    ((FittingClass.iInf f : FittingClass.{u}) : GroupClass.{u}) =
      ⨅ i, (f i : GroupClass.{u}) := by rfl

end FittingClassDefs

/-! ### 2. Standard group classes and Fitting class instances -/

section StandardFittingClasses

private theorem isPGroup_sup_of_normal {p : ℕ} {G : Type*} [Group G]
    (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal] (h₁ : IsPGroup p N₁) (h₂ : IsPGroup p N₂) :
    IsPGroup p ↥(N₁ ⊔ N₂) :=
  (Subgroup.isPGroup_pCore p G).to_le
    (sup_le (Subgroup.le_pCore_of_normal_of_isPGroup h₁)
      (Subgroup.le_pCore_of_normal_of_isPGroup h₂))

/-- The trivial group class $(1)$ consisting of all subsingleton groups. -/
def trivialGroupClass : GroupClass.{u} := fun G _ ↦ Subsingleton G

/-- Definitional expansion of `trivialGroupClass`. -/
theorem trivialGroupClass_def :
    trivialGroupClass.{u} = fun (G : Type u) [Group G] ↦ Subsingleton G := by rfl

/-- Characterization of `trivialGroupClass`. -/
@[grind =]
theorem trivialGroupClass_apply (G : Type u) [Group G] :
    trivialGroupClass G ↔ Subsingleton G := by rfl

/-- `trivialGroupClass` is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_trivialGroupClass :
    IsNonemptyFittingClass trivialGroupClass.{u} := by
  refine ⟨isGroupClass_iff.mpr ⟨fun _ _ h ↦ h, fun e h ↦ e.toEquiv.subsingleton_congr.mp h⟩,
    fun _ _ _ N _ hG ↦ ?_, fun _ _ _ N₁ N₂ _ _ h₁ h₂ ↦ ?_⟩
  · have : Subsingleton _ := (trivialGroupClass_apply _).mp hG
    exact (trivialGroupClass_apply _).mpr inferInstance
  · rw [trivialGroupClass_apply] at h₁ h₂ ⊢
    have hbot₁ : N₁ = ⊥ := Subgroup.eq_bot_of_subsingleton N₁
    have hbot₂ : N₂ = ⊥ := Subgroup.eq_bot_of_subsingleton N₂
    rw [hbot₁, hbot₂, bot_sup_eq]
    infer_instance

/-- The bundled trivial Fitting class $(1)$. -/
def trivialFittingClass : FittingClass.{u} :=
  ⟨trivialGroupClass, isNonemptyFittingClass_trivialGroupClass⟩

@[simp] theorem coe_trivialFittingClass :
    (trivialFittingClass.{u} : GroupClass.{u}) = trivialGroupClass.{u} := by rfl

/-- The class $\mathfrak{N}$ of nilpotent groups. -/
def nilpotentClass : GroupClass.{u} := fun G _ ↦ Group.IsNilpotent G

/-- Definitional expansion of `nilpotentClass`. -/
theorem nilpotentClass_def :
    nilpotentClass.{u} = fun (G : Type u) [Group G] ↦ Group.IsNilpotent G := by rfl

/-- Characterization of `nilpotentClass`. -/
@[grind =]
theorem nilpotentClass_apply (G : Type u) [Group G] :
    nilpotentClass G ↔ Group.IsNilpotent G := by rfl

/-- `nilpotentClass` is a nonempty Fitting class (by Fitting's theorem). -/
theorem isNonemptyFittingClass_nilpotentClass :
    IsNonemptyFittingClass nilpotentClass.{u} :=
  ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ (nilpotentClass_apply G).mpr CommGroup.isNilpotent,
      fun {G H} _ _ e hG ↦ by
        have : Group.IsNilpotent G := (nilpotentClass_apply G).mp hG
        exact (nilpotentClass_apply H).mpr
          (Group.nilpotent_of_surjective e.toMonoidHom e.surjective)⟩,
    fun _ _ _ N _ hG ↦ by
      have : Group.IsNilpotent _ := (nilpotentClass_apply _).mp hG
      exact (nilpotentClass_apply _).mpr (by infer_instance),
    fun _ _ _ N₁ N₂ _ _ h₁ h₂ ↦ by
      have : Group.IsNilpotent N₁ := (nilpotentClass_apply _).mp h₁
      have : Group.IsNilpotent N₂ := (nilpotentClass_apply _).mp h₂
      exact (nilpotentClass_apply _).mpr (Subgroup.isNilpotent_sup_of_normal N₁ N₂)⟩

/-- The bundled Fitting class $\mathfrak{N}$ of nilpotent groups. -/
def nilpotentFittingClass : FittingClass.{u} :=
  ⟨nilpotentClass, isNonemptyFittingClass_nilpotentClass⟩

@[simp] theorem coe_nilpotentFittingClass :
    (nilpotentFittingClass.{u} : GroupClass.{u}) = nilpotentClass.{u} := by rfl

/-- The class $\mathfrak{E}_\pi$ of $\pi$-groups. -/
def piGroupClass (π : Set ℕ) : GroupClass.{u} := fun G _ ↦ IsPiGroup π G

/-- Definitional expansion of `piGroupClass`. -/
theorem piGroupClass_def (π : Set ℕ) :
    piGroupClass.{u} π = fun (G : Type u) [Group G] ↦ IsPiGroup π G := by rfl

/-- Characterization of `piGroupClass`. -/
@[grind =]
theorem piGroupClass_apply (π : Set ℕ) (G : Type u) [Group G] :
    piGroupClass π G ↔ IsPiGroup π G := by rfl

/-- `piGroupClass π` is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_piGroupClass (π : Set ℕ) :
    IsNonemptyFittingClass (piGroupClass.{u} π) :=
  ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ IsPiGroup.of_subsingleton π G,
      fun e hG ↦ hG.of_equiv e⟩,
    fun _ _ _ N _ hG ↦ hG.to_subgroup N,
    fun _ _ _ _ _ _ _ h₁ h₂ ↦ h₁.sup_of_normal_left h₂⟩

/-- The bundled Fitting class $\mathfrak{E}_\pi$ of $\pi$-groups. -/
def piGroupFittingClass (π : Set ℕ) : FittingClass.{u} :=
  ⟨piGroupClass π, isNonemptyFittingClass_piGroupClass π⟩

@[simp] theorem coe_piGroupFittingClass (π : Set ℕ) :
    (piGroupFittingClass.{u} π : GroupClass.{u}) = piGroupClass.{u} π := by rfl

/-- `solvableClass` is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_solvableClass :
    IsNonemptyFittingClass solvableClass.{u} :=
  ⟨isGroupClass_solvableClass,
    IsSubgroupClosed.isSnClosed isSubgroupClosed_solvableClass,
    fun _ _ _ N₁ N₂ _ _ h₁ h₂ ↦ by
      have : Group.IsSolvable N₁ := (solvableClass_apply _).mp h₁
      have : Group.IsSolvable N₂ := (solvableClass_apply _).mp h₂
      exact (solvableClass_apply _).mpr (Subgroup.isSolvable_sup_of_normal N₁ N₂)⟩

/-- The bundled Fitting class $\mathfrak{S}$ of solvable groups. -/
def solvableFittingClass : FittingClass.{u} :=
  ⟨solvableClass, isNonemptyFittingClass_solvableClass⟩

@[simp] theorem coe_solvableFittingClass :
    (solvableFittingClass.{u} : GroupClass.{u}) = solvableClass.{u} := by rfl

/-- The class $\mathfrak{S}_\pi = \mathfrak{S} \cap \mathfrak{E}_\pi$ of solvable $\pi$-groups.
-/
def solvablePiClass (π : Set ℕ) : GroupClass.{u} := solvableClass.{u} ⊓ piGroupClass.{u} π

/-- Definitional expansion of `solvablePiClass`. -/
theorem solvablePiClass_def (π : Set ℕ) :
    solvablePiClass.{u} π = solvableClass.{u} ⊓ piGroupClass.{u} π := by rfl

/-- Characterization of `solvablePiClass`. -/
@[grind =]
theorem solvablePiClass_apply (π : Set ℕ) (G : Type u) [Group G] :
    solvablePiClass π G ↔ Group.IsSolvable G ∧ IsPiGroup π G := by
  change (solvableClass.{u} ⊓ piGroupClass.{u} π) G ↔ _
  simp only [Pi.inf_apply, inf_Prop_eq, solvableClass_apply, piGroupClass_apply]

/-- `solvablePiClass π` is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_solvablePiClass (π : Set ℕ) :
    IsNonemptyFittingClass (solvablePiClass.{u} π) :=
  isNonemptyFittingClass_solvableClass.inf (isNonemptyFittingClass_piGroupClass π)

/-- The bundled Fitting class $\mathfrak{S}_\pi$ of solvable $\pi$-groups. -/
def solvablePiFittingClass (π : Set ℕ) : FittingClass.{u} :=
  ⟨solvablePiClass π, isNonemptyFittingClass_solvablePiClass π⟩

@[simp] theorem coe_solvablePiFittingClass (π : Set ℕ) :
    (solvablePiFittingClass.{u} π : GroupClass.{u}) = solvablePiClass.{u} π := by rfl

/-- The class $\mathfrak{N}_\pi = \mathfrak{N} \cap \mathfrak{E}_\pi$ of nilpotent
$\pi$-groups. -/
def nilpotentPiClass (π : Set ℕ) : GroupClass.{u} := nilpotentClass.{u} ⊓ piGroupClass.{u} π

/-- Definitional expansion of `nilpotentPiClass`. -/
theorem nilpotentPiClass_def (π : Set ℕ) :
    nilpotentPiClass.{u} π = nilpotentClass.{u} ⊓ piGroupClass.{u} π := by rfl

/-- Characterization of `nilpotentPiClass`. -/
@[grind =]
theorem nilpotentPiClass_apply (π : Set ℕ) (G : Type u) [Group G] :
    nilpotentPiClass π G ↔ Group.IsNilpotent G ∧ IsPiGroup π G := by rfl

/-- `nilpotentPiClass π` is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_nilpotentPiClass (π : Set ℕ) :
    IsNonemptyFittingClass (nilpotentPiClass.{u} π) :=
  isNonemptyFittingClass_nilpotentClass.inf (isNonemptyFittingClass_piGroupClass π)

/-- The bundled Fitting class $\mathfrak{N}_\pi$ of nilpotent $\pi$-groups. -/
def nilpotentPiFittingClass (π : Set ℕ) : FittingClass.{u} :=
  ⟨nilpotentPiClass π, isNonemptyFittingClass_nilpotentPiClass π⟩

@[simp] theorem coe_nilpotentPiFittingClass (π : Set ℕ) :
    (nilpotentPiFittingClass.{u} π : GroupClass.{u}) = nilpotentPiClass.{u} π := by rfl

/-- The class $\mathfrak{N}_p$ of $p$-groups (`IsPGroup p`). -/
def pGroupClass (p : ℕ) : GroupClass.{u} := fun G _ ↦ IsPGroup p G

/-- Definitional expansion of `pGroupClass`. -/
theorem pGroupClass_def (p : ℕ) :
    pGroupClass.{u} p = fun (G : Type u) [Group G] ↦ IsPGroup p G := by rfl

/-- Characterization of `pGroupClass`. -/
@[grind =]
theorem pGroupClass_apply (p : ℕ) (G : Type u) [Group G] :
    pGroupClass p G ↔ IsPGroup p G := by rfl

/-- `pGroupClass p` is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_pGroupClass (p : ℕ) :
    IsNonemptyFittingClass (pGroupClass.{u} p) :=
  ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ IsPGroup.of_subsingleton p G, fun e h ↦ h.of_equiv e⟩,
    fun _ _ _ N _ hG ↦ hG.to_subgroup N,
    fun _ _ _ N₁ N₂ _ _ h₁ h₂ ↦ isPGroup_sup_of_normal N₁ N₂ h₁ h₂⟩

/-- The bundled Fitting class $\mathfrak{N}_p$ of $p$-groups. -/
def pGroupFittingClass (p : ℕ) : FittingClass.{u} :=
  ⟨pGroupClass p, isNonemptyFittingClass_pGroupClass p⟩

@[simp] theorem coe_pGroupFittingClass (p : ℕ) :
    (pGroupFittingClass.{u} p : GroupClass.{u}) = pGroupClass.{u} p := by rfl

/-- For a prime $p$, `pGroupClass p` equals `piGroupClass {p}`. -/
theorem pGroupClass_eq_piGroupClass {p : ℕ} (hp : p.Prime) :
    pGroupClass.{u} p = piGroupClass.{u} {p} := by
  have : Fact p.Prime := ⟨hp⟩
  funext G _
  exact propext isPiGroup_singleton_iff_isPGroup.symm

end StandardFittingClasses

/-! ### 3. Fitting radicals, products, closures, and prime support -/

section RadicalProductClosureSupport

/-- The *$\mathfrak{F}$-radical* $G_{\mathfrak{F}} = \bigsqcup \{N \trianglelefteq G \mid
N \in \mathfrak{F}\}$ of a group $G$ with respect to a group class $\mathfrak{F}$. -/
def fittingRadical (ℭ : GroupClass.{u}) (G : Type u) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | ∃ (_ : N.Normal), ℭ N}

/-- Definitional expansion of `fittingRadical`. -/
theorem fittingRadical_def (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    fittingRadical ℭ G = sSup {N : Subgroup G | ∃ (_ : N.Normal), ℭ N} := by rfl

/-- Any normal $\mathfrak{F}$-subgroup of $G$ lies in `fittingRadical ℭ G`. -/
theorem le_fittingRadical_of_normal {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hN : ℭ N) : N ≤ fittingRadical ℭ G :=
  le_sSup ⟨‹_›, hN⟩

/-- Characterization of normal subgroups containing `fittingRadical ℭ G`. -/
theorem fittingRadical_le_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {K : Subgroup G} :
    fittingRadical ℭ G ≤ K ↔ ∀ (N : Subgroup G) [N.Normal], ℭ N → N ≤ K := by
  rw [fittingRadical_def, sSup_le_iff]
  simp only [Set.mem_ofPred_eq, forall_exists_index]

private theorem map_fittingRadical_le {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (fittingRadical ℭ G).map e.toMonoidHom ≤ fittingRadical ℭ H := by
  rw [Subgroup.map_le_iff_le_comap, fittingRadical_le_iff]
  intro N _ hCN
  have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map ‹_› e.toMonoidHom e.surjective
  exact Subgroup.map_le_iff_le_comap.mp
    (le_fittingRadical_of_normal (N.map e.toMonoidHom) (hℭ.of_mulEquiv (e.subgroupMap N) hCN))

/-- Isomorphisms transport the $\mathfrak{F}$-radical whenever $\mathfrak{F}$ is
isomorphism-closed. -/
theorem fittingRadical_map_equiv {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (fittingRadical ℭ G).map e.toMonoidHom = fittingRadical ℭ H :=
  le_antisymm (map_fittingRadical_le hℭ e) <| calc
    fittingRadical ℭ H =
        ((fittingRadical ℭ H).map e.symm.toMonoidHom).map e.toMonoidHom := by
      simp [Subgroup.map_map]
    _ ≤ (fittingRadical ℭ G).map e.toMonoidHom :=
      Subgroup.map_mono (map_fittingRadical_le hℭ e.symm)

/-- When $\mathfrak{F}$ is isomorphism-closed, `fittingRadical ℭ G` is a characteristic subgroup
of $G$. -/
theorem characteristic_fittingRadical {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (G : Type u) [Group G] : (fittingRadical ℭ G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦ fittingRadical_map_equiv hℭ ϕ

/-- When $\mathfrak{F}$ is isomorphism-closed, `fittingRadical ℭ G` is a normal subgroup of $G$. -/
theorem normal_fittingRadical_of_isGroupClass {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (G : Type u) [Group G] : (fittingRadical ℭ G).Normal :=
  @Subgroup.normal_of_characteristic G _ (fittingRadical ℭ G) (characteristic_fittingRadical hℭ G)

/-- For a subsingleton group $G$, `fittingRadical ℭ G = ⊥`. -/
@[simp]
theorem fittingRadical_eq_bot_of_subsingleton {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    [Subsingleton G] : fittingRadical ℭ G = ⊥ :=
  Subsingleton.elim _ _

private theorem mem_normalizer_fittingRadical (ℭ : GroupClass.{u}) (G : Type u) [Group G] (g : G) :
    g ∈ Subgroup.normalizer (fittingRadical ℭ G : Set G) := by
  have hle : (fittingRadical ℭ G).map (MulAut.conj g).toMonoidHom ≤ fittingRadical ℭ G := by
    rw [Subgroup.map_le_iff_le_comap, fittingRadical_le_iff]
    intro N _ hCN
    rw [← Subgroup.map_le_iff_le_comap]
    have hconj : N.map (MulAut.conj g).toMonoidHom = N := Subgroup.Normal.conj_smul_eq_self g N
    rw [hconj]
    exact le_fittingRadical_of_normal N hCN
  have hle_inv : (fittingRadical ℭ G).map (MulAut.conj g⁻¹).toMonoidHom ≤ fittingRadical ℭ G := by
    rw [Subgroup.map_le_iff_le_comap, fittingRadical_le_iff]
    intro N _ hCN
    rw [← Subgroup.map_le_iff_le_comap]
    have hconj : N.map (MulAut.conj g⁻¹).toMonoidHom = N :=
      Subgroup.Normal.conj_smul_eq_self g⁻¹ N
    rw [hconj]
    exact le_fittingRadical_of_normal N hCN
  intro x
  constructor
  · intro hx
    exact hle (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
  · intro hx
    have hx' : (MulAut.conj g⁻¹).toMonoidHom (g * x * g⁻¹) ∈
        (fittingRadical ℭ G).map (MulAut.conj g⁻¹).toMonoidHom :=
      Subgroup.mem_map_of_mem (MulAut.conj g⁻¹).toMonoidHom hx
    have hx'' := hle_inv hx'
    simpa [MulAut.conj_apply, mul_assoc] using hx''

/-- For **every** group class $\mathfrak{F}$, the $\mathfrak{F}$-radical $G_{\mathfrak{F}}$ is a
normal subgroup of $G$. -/
instance instNormalFittingRadicalOfGroupClass (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    (fittingRadical ℭ G).Normal :=
  ⟨fun n hn g ↦ (mem_normalizer_fittingRadical ℭ G g n).mp hn⟩

/-- The *Fitting product* $\mathfrak{F}\mathfrak{H} = \{G \mid G / G_{\mathfrak{F}} \in
\mathfrak{H}\}$ of two group classes. -/
def fittingProduct (ℭ₁ ℭ₂ : GroupClass.{u}) : GroupClass.{u} :=
  fun G _ ↦ ℭ₂ (G ⧸ fittingRadical ℭ₁ G)

/-- Definitional expansion of `fittingProduct`. -/
theorem fittingProduct_def (ℭ₁ ℭ₂ : GroupClass.{u}) :
    fittingProduct ℭ₁ ℭ₂ = fun (G : Type u) [Group G] ↦ ℭ₂ (G ⧸ fittingRadical ℭ₁ G) := by rfl

/-- Characterization of `fittingProduct`. -/
@[grind =]
theorem fittingProduct_apply (ℭ₁ ℭ₂ : GroupClass.{u}) (G : Type u) [Group G] :
    fittingProduct ℭ₁ ℭ₂ G ↔ ℭ₂ (G ⧸ fittingRadical ℭ₁ G) := by rfl

/-- The iterated Fitting powers $\mathfrak{F}^k$ defined recursively by $\mathfrak{F}^0 = (1)$ and
$\mathfrak{F}^{k+1} = \mathfrak{F}^k \mathfrak{F}$. -/
def iterFittingPow (ℭ : GroupClass.{u}) : ℕ → GroupClass.{u}
  | 0 => trivialGroupClass.{u}
  | k + 1 => fittingProduct (iterFittingPow ℭ k) ℭ

/-- Zeroth Fitting power is `(1)`. -/
@[simp, grind =]
theorem iterFittingPow_zero (ℭ : GroupClass.{u}) :
    iterFittingPow ℭ 0 = trivialGroupClass.{u} := by rfl

/-- Successor step of `iterFittingPow`. -/
@[simp, grind =]
theorem iterFittingPow_succ (ℭ : GroupClass.{u}) (k : ℕ) :
    iterFittingPow ℭ (k + 1) = fittingProduct (iterFittingPow ℭ k) ℭ := by rfl

/-- The *Fitting closure* $\mathrm{Fit}(\mathfrak{X}) = \bigcap \{\mathfrak{F} \mid
\mathfrak{F}\text{ Fitting class},\; \mathfrak{X} \subseteq \mathfrak{F}\}$ of an arbitrary group
class $\mathfrak{X}$. -/
def fittingClosure (X : GroupClass.{u}) : GroupClass.{u} :=
  fun G _ ↦ ∀ (ℭ : GroupClass.{u}), IsFittingClass ℭ → X ≤ ℭ → ℭ G

/-- Definitional expansion of `fittingClosure`. -/
theorem fittingClosure_def (X : GroupClass.{u}) :
    fittingClosure X = fun (G : Type u) [Group G] ↦
      ∀ (ℭ : GroupClass.{u}), IsFittingClass ℭ → X ≤ ℭ → ℭ G := by rfl

/-- Characterization of `fittingClosure`. -/
@[grind =]
theorem fittingClosure_apply (X : GroupClass.{u}) (G : Type u) [Group G] :
    fittingClosure X G ↔ ∀ (ℭ : GroupClass.{u}), IsFittingClass ℭ → X ≤ ℭ → ℭ G := by rfl

/-- The *prime support* (characteristic) $\pi(\mathfrak{F})$ of a group class $\mathfrak{F}$: the
set of primes $p$ dividing $|G|$ for some finite group $G \in \mathfrak{F}$. -/
def primeSupport (ℭ : GroupClass.{u}) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ (G : Type u) (_ : Group G) (_ : Finite G), ℭ G ∧ p ∣ Nat.card G}

/-- Definitional expansion of `primeSupport`. -/
theorem primeSupport_def (ℭ : GroupClass.{u}) :
    primeSupport ℭ = {p : ℕ |
      p.Prime ∧ ∃ (G : Type u) (_ : Group G) (_ : Finite G), ℭ G ∧ p ∣ Nat.card G} := by rfl

/-- Membership characterization for `primeSupport`. -/
@[grind =]
theorem mem_primeSupport_iff {ℭ : GroupClass.{u}} {p : ℕ} :
    p ∈ primeSupport ℭ ↔
      p.Prime ∧ ∃ (G : Type u) (_ : Group G) (_ : Finite G), ℭ G ∧ p ∣ Nat.card G := by rfl

end RadicalProductClosureSupport

end GroupClass

/-! ### 4. $\mathfrak{F}$-maximal subgroups, $\mathfrak{F}$-injectors, and constrained groups -/

section InjectorAndConstrained

open GroupClass

/-- A subgroup $V \le G$ is *$\mathfrak{F}$-maximal* in $G$ (`Subgroup.IsFMaximal ℭ V`) if
$V \in \mathfrak{F}$ and $W = V$ for every subgroup $W \le G$ with $V \le W$ and $W \in
\mathfrak{F}$. -/
def Subgroup.IsFMaximal (ℭ : GroupClass.{u}) {G : Type u} [Group G] (V : Subgroup G) : Prop :=
  ℭ V ∧ ∀ (W : Subgroup G), V ≤ W → ℭ W → W = V

/-- Definitional expansion of `Subgroup.IsFMaximal`. -/
theorem Subgroup.isFMaximal_def (ℭ : GroupClass.{u}) {G : Type u} [Group G] (V : Subgroup G) :
    Subgroup.IsFMaximal ℭ V = (ℭ V ∧ ∀ (W : Subgroup G), V ≤ W → ℭ W → W = V) := by rfl

/-- Logical characterization of `Subgroup.IsFMaximal`. -/
@[grind =]
theorem Subgroup.isFMaximal_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {V : Subgroup G} :
    Subgroup.IsFMaximal ℭ V ↔ ℭ V ∧ ∀ (W : Subgroup G), V ≤ W → ℭ W → W = V := by rfl

/-- Membership of an $\mathfrak{F}$-maximal subgroup in $\mathfrak{F}$. -/
theorem Subgroup.IsFMaximal.mem {ℭ : GroupClass.{u}} {G : Type u} [Group G] {V : Subgroup G}
    (hV : Subgroup.IsFMaximal ℭ V) : ℭ V := hV.1

/-- Maximality property of an $\mathfrak{F}$-maximal subgroup. -/
theorem Subgroup.IsFMaximal.eq_of_le {ℭ : GroupClass.{u}} {G : Type u} [Group G] {V W : Subgroup G}
    (hV : Subgroup.IsFMaximal ℭ V) (hle : V ≤ W) (hW : ℭ W) : W = V := hV.2 W hle hW

/-- A subgroup $V \le G$ is an *$\mathfrak{F}$-injector* of $G$ (`Subgroup.IsFInjector ℭ V`) if
for every subnormal subgroup $K \trianglelefteq\trianglelefteq G$, the intersection
`V.subgroupOf K` ($V \cap K$ as a subgroup of $K$) is $\mathfrak{F}$-maximal in $K$. -/
def Subgroup.IsFInjector (ℭ : GroupClass.{u}) {G : Type u} [Group G] (V : Subgroup G) : Prop :=
  ∀ (K : Subgroup G), K.IsSubnormal → Subgroup.IsFMaximal ℭ (V.subgroupOf K)

/-- Definitional expansion of `Subgroup.IsFInjector`. -/
theorem Subgroup.isFInjector_def (ℭ : GroupClass.{u}) {G : Type u} [Group G] (V : Subgroup G) :
    Subgroup.IsFInjector ℭ V =
      ∀ (K : Subgroup G), K.IsSubnormal → Subgroup.IsFMaximal ℭ (V.subgroupOf K) := by rfl

/-- Logical characterization of `Subgroup.IsFInjector`. -/
@[grind =]
theorem Subgroup.isFInjector_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {V : Subgroup G} :
    Subgroup.IsFInjector ℭ V ↔
      ∀ (K : Subgroup G), K.IsSubnormal → Subgroup.IsFMaximal ℭ (V.subgroupOf K) := by rfl

/-- Subnormal intersection characterization of `Subgroup.IsFInjector`. -/
theorem Subgroup.IsFInjector.isFMaximal_subgroupOf {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    {V : Subgroup G} (hV : Subgroup.IsFInjector ℭ V) {K : Subgroup G} (hK : K.IsSubnormal) :
    Subgroup.IsFMaximal ℭ (V.subgroupOf K) :=
  (Subgroup.isFInjector_iff.mp hV) K hK

/-- A group $G$ is *$\mathfrak{F}$-constrained* (`Group.IsFConstrained ℭ G`) if
$C_G(G_{\mathfrak{F}}) \le G_{\mathfrak{F}}$. -/
def Group.IsFConstrained (ℭ : GroupClass.{u}) (G : Type u) [Group G] : Prop :=
  Subgroup.centralizer (fittingRadical ℭ G : Set G) ≤ fittingRadical ℭ G

/-- Definitional expansion of `Group.IsFConstrained`. -/
theorem Group.isFConstrained_def (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    Group.IsFConstrained ℭ G =
      (Subgroup.centralizer (fittingRadical ℭ G : Set G) ≤ fittingRadical ℭ G) := by rfl

/-- Logical characterization of `Group.IsFConstrained`. -/
@[grind =]
theorem Group.isFConstrained_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] :
    Group.IsFConstrained ℭ G ↔
      Subgroup.centralizer (fittingRadical ℭ G : Set G) ≤ fittingRadical ℭ G := by rfl

end InjectorAndConstrained

/-! ### 5. Domain-authentic `[Nontrivial]` separation witnesses -/

namespace GroupClass

section ConcreteWitnesses

private lemma fittingRadical_nilpotentClass_perm_fin_three :
    fittingRadical nilpotentClass.{0} (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  let S3 := Equiv.Perm (Fin 3)
  have hcommA3 : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hnilA3 : Group.IsNilpotent (alternatingGroup (Fin 3)) := CommGroup.isNilpotent
  have hA3_le : alternatingGroup (Fin 3) ≤ fittingRadical nilpotentClass.{0} S3 :=
    le_fittingRadical_of_normal (alternatingGroup (Fin 3)) hnilA3
  have hle : fittingRadical nilpotentClass.{0} S3 ≤ Subgroup.fittingSubgroup S3 :=
    fittingRadical_le_iff.mpr fun N _ hnil ↦ by
      have : Group.IsNilpotent N := hnil
      exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  exact le_antisymm (hle.trans Subgroup.fittingSubgroup_perm_fin_three.le) hA3_le

private lemma fittingRadical_nilpotentClass_alternatingGroup_fin_five :
    fittingRadical nilpotentClass.{0} (alternatingGroup (Fin 5)) = ⊥ := by
  have hle : fittingRadical nilpotentClass.{0} (alternatingGroup (Fin 5)) ≤
      Subgroup.fittingSubgroup (alternatingGroup (Fin 5)) :=
    fittingRadical_le_iff.mpr fun N _ hnil ↦ by
      have : Group.IsNilpotent N := hnil
      exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  exact le_bot_iff.mp (hle.trans Subgroup.fittingSubgroup_alternatingGroup_fin_five.le)

/-- **Concrete separation witness** for `(1)`, $\mathfrak{N}$, and $\mathfrak{N}^2$ on
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and $\mathrm{Sym}(3)$: both groups are
nontrivial, $C_2 \in \mathfrak{N} \setminus (1)$, and $S_3 \in \mathfrak{N}^2 \setminus
\mathfrak{N}$. -/
private theorem witness_fittingClass_zmod_two_perm_fin_three :
    Nontrivial (Multiplicative (ZMod 2)) ∧ Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ trivialGroupClass.{0} (Multiplicative (ZMod 2)) ∧
      nilpotentClass.{0} (Multiplicative (ZMod 2)) ∧
      ¬ nilpotentClass.{0} (Equiv.Perm (Fin 3)) ∧
      fittingProduct nilpotentClass.{0} nilpotentClass.{0} (Equiv.Perm (Fin 3)) := by
  have hnotTriv : ¬ trivialGroupClass.{0} (Multiplicative (ZMod 2)) := fun h ↦ by
    have hsub : Subsingleton (Multiplicative (ZMod 2)) := (trivialGroupClass_apply _).mp h
    have h01 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    exact h01 (hsub.elim _ _)
  have hnilC2 : nilpotentClass.{0} (Multiplicative (ZMod 2)) := CommGroup.isNilpotent
  have hS3_quot : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3) ≃* Multiplicative (ZMod 2) := by
    have hcard : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
      rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
    have hcyc : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
      isCyclic_of_prime_card hcard
    exact (zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)
  have hS3_n2 : fittingProduct nilpotentClass.{0} nilpotentClass.{0} (Equiv.Perm (Fin 3)) := by
    rw [fittingProduct_apply]
    refine (isNonemptyFittingClass_nilpotentClass.congr ?_).mpr hnilC2
    exact (QuotientGroup.quotientMulEquivOfEq fittingRadical_nilpotentClass_perm_fin_three).trans
      hS3_quot
  have hnotNilS3 : ¬ nilpotentClass.{0} (Equiv.Perm (Fin 3)) := fun hnil ↦ by
    have : Group.IsNilpotent (Equiv.Perm (Fin 3)) := hnil
    have hlt : MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦
        TauCeti.not_normal_stabilizer_perm_fin_three (0 : Fin 3) (by rw [htop]; infer_instance)
    obtain ⟨g, hgNorm, hgStab⟩ := IsConcreteLE.exists_of_lt
      (Group.normalizerCondition_of_isNilpotent _ hlt)
    have h12 : Equiv.swap (1 : Fin 3) 2 ∈
        MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
      simp only [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
      decide
    have h12' : g * Equiv.swap 1 2 * g⁻¹ ∈
        MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) :=
      ((Subgroup.mem_normalizer_iff.mp hgNorm) (Equiv.swap 1 2)).mp h12
    have hfixed : g 0 ≠ 0 := by simpa [MulAction.mem_stabilizer_iff] using hgStab
    have happly : (g * Equiv.swap (1 : Fin 3) 2 * g⁻¹) 0 = 0 := by
      simpa [MulAction.mem_stabilizer_iff] using h12'
    have happly' : Equiv.swap (1 : Fin 3) 2 (g⁻¹ 0) = g⁻¹ 0 := by
      apply g.injective
      calc
        g (Equiv.swap (1 : Fin 3) 2 (g⁻¹ 0)) = (g * Equiv.swap (1 : Fin 3) 2 * g⁻¹) 0 := rfl
        _ = 0 := happly
        _ = g (g⁻¹ 0) := (g.apply_symm_apply 0).symm
    have h0' : g⁻¹ 0 ≠ 0 := fun h ↦ hfixed (by
      calc
        g 0 = g (g⁻¹ 0) := congrArg g h.symm
        _ = 0 := g.apply_symm_apply 0)
    match g⁻¹ 0, happly', h0' with
    | 0, _, h0 => exact h0 rfl
    | 1, h1, _ => exact absurd h1 (by decide)
    | 2, h2, _ => exact absurd h2 (by decide)
  exact ⟨inferInstance, ⟨1, Equiv.swap 0 1, by decide⟩, hnotTriv, hnilC2, hnotNilS3, hS3_n2⟩

/-- **Concrete separation witness** on $A_5$: $A_5$ is nontrivial and is **not**
$\mathfrak{N}$-constrained, since $(A_5)_{\mathfrak{N}} = \bot$ while $C_{A_5}(\bot) = \top$. -/
private theorem witness_not_isFConstrained_nilpotentClass_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      fittingRadical nilpotentClass.{0} (alternatingGroup (Fin 5)) = ⊥ ∧
      ¬ Group.IsFConstrained nilpotentClass.{0} (alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  refine ⟨inferInstance, fittingRadical_nilpotentClass_alternatingGroup_fin_five, fun hC ↦ ?_⟩
  rw [Group.isFConstrained_iff, fittingRadical_nilpotentClass_alternatingGroup_fin_five] at hC
  refine top_ne_bot (le_bot_iff.mp (le_trans (fun _ _ x hx ↦ ?_) hC))
  rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
  simp [hx]

end ConcreteWitnesses

end GroupClass

end PaperLib
