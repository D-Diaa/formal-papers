module

public import PaperLib.Algebra.Group.CanonicalHypergroup.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs

import Mathlib.Data.Int.Basic

/-!
# Subhypergroups, Hypergroup Homomorphisms, and Additive Group Bridges

Building on `PaperLib.Algebra.Group.CanonicalHypergroup.Defs`, this module develops inclusion
(weak) and good (strong) homomorphisms of hypergroupoids, subhypergroups of canonical hypergroups
(including closure under arbitrary intersections, finite hypersums, and the one-step subtraction
criterion), canonical hypergroup homomorphisms (automatic negation preservation, subhypergroup
preimages and images, and commutation with finite hypersums), singleton hyperaddition instances on
additive magmas, semigroups, monoids, and groups, and integer non-vacuity and non-tautology
witnesses.

## Main declarations

- `Hypergroupoid.IsInclusionHom`, `Hypergroupoid.IsGoodHom`: inclusion (weak) and good (strong)
  homomorphisms of hypergroupoids, with setwise lifting and subsemihypergroup functoriality.
- `CanonicalHypergroup.IsSubhypergroup`,
  `CanonicalHypergroup.isSubhypergroup_iff_sub_subset`: subhypergroups of a canonical hypergroup
  and the one-step $x + (-y) \subseteq S$ criterion.
- `CanonicalHypergroup.IsCanonicalHypergroupHom`,
  `CanonicalHypergroup.IsCanonicalHypergroupHom.map_neg`,
  `CanonicalHypergroup.IsCanonicalHypergroupHom.isSubhypergroup_preimage`,
  `CanonicalHypergroup.IsCanonicalHypergroupHom.isSubhypergroup_image`,
  `CanonicalHypergroup.IsCanonicalHypergroupHom.image_hopList`: canonical hypergroup
  homomorphisms and their preservation of negation, subhypergroups, and finite hypersums.
- `Add.toHypergroupoid`, `AddSemigroup.toSemihypergroup`, `AddMonoid.toHypermonoid`,
  `AddCommMonoid.toCommHypermonoid`, `AddGroup.toCanonicalHypergroup`,
  `AddCommGroup.toAbelianCanonicalHypergroup`: canonical singleton hyperaddition instances.
- `Add.isInclusionHom_iff`, `Add.isGoodHom_iff`, `AddGroup.isSubhypergroup_iff`,
  `CanonicalHypergroup.IsSubhypergroup.toAddSubgroup`, `AddSubgroup.isSubhypergroup`,
  `AddGroup.isCanonicalHypergroupHom_iff`, `AddHomClass.isCanonicalHypergroupHom`: bridges between
  hypergroup subobjects/homomorphisms and Mathlib additive groups, subgroups, and homomorphisms.
-/

@[expose] public section

section HypergroupoidHomomorphisms

namespace Hypergroupoid

open Hyperop

variable {H H' : Type*} [Hypergroupoid H] [Hypergroupoid H']

/-- A map `f : H → H'` between hypergroupoids is an inclusion homomorphism (or weak homomorphism)
if $f(x \cdot y) \subseteq f(x) \cdot' f(y)$ for all `x, y : H`. -/
def IsInclusionHom (f : H → H') : Prop :=
  Hyperop.IsInclusionHom hop hop f

/-- Characterization of `Hypergroupoid.IsInclusionHom` by elementwise image inclusion. -/
@[simp, grind =] theorem isInclusionHom_iff {f : H → H'} :
    IsInclusionHom f ↔ ∀ x y : H, f '' hop x y ⊆ hop (f x) (f y) := Iff.rfl

/-- An inclusion homomorphism maps binary hyperproducts into binary hyperproducts of images. -/
lemma IsInclusionHom.image_hop_subset {f : H → H'} (hf : IsInclusionHom f) (x y : H) :
    f '' hop x y ⊆ hop (f x) (f y) := hf x y

/-- Elementwise form of `Hypergroupoid.IsInclusionHom`: if $z \in x \cdot y$, then
$f(z) \in f(x) \cdot' f(y)$. -/
lemma IsInclusionHom.map_mem_hop {f : H → H'} (hf : IsInclusionHom f) {x y z : H}
    (hz : z ∈ hop x y) : f z ∈ hop (f x) (f y) :=
  hf x y ⟨z, hz, rfl⟩

/-- An inclusion homomorphism of hypergroupoids satisfies
$f(A \cdot B) \subseteq f(A) \cdot' f(B)$ for all subsets `A, B : Set H`. -/
theorem IsInclusionHom.image_hopSet_subset {f : H → H'} (hf : IsInclusionHom f) (A B : Set H) :
    f '' hopSet hop A B ⊆ hopSet hop (f '' A) (f '' B) :=
  Hyperop.IsInclusionHom.image_hopSet_subset hf A B

/-- The preimage of a subsemihypergroup under an inclusion homomorphism is a subsemihypergroup. -/
theorem IsInclusionHom.isSubsemihypergroup_preimage {f : H → H'} (hf : IsInclusionHom f)
    {T : Set H'} (hT : IsSubsemihypergroup T) : IsSubsemihypergroup (f ⁻¹' T) := by
  rw [isSubsemihypergroup_iff] at hT ⊢
  intro x hx y hy z hz
  exact hT (f x) hx (f y) hy (hf.map_mem_hop hz)

/-- A map `f : H → H'` between hypergroupoids is a good homomorphism (or strong homomorphism) if
$f(x \cdot y) = f(x) \cdot' f(y)$ for all `x, y : H`. -/
def IsGoodHom (f : H → H') : Prop :=
  Hyperop.IsGoodHom hop hop f

/-- Characterization of `Hypergroupoid.IsGoodHom` by elementwise image equality. -/
@[simp, grind =] theorem isGoodHom_iff {f : H → H'} :
    IsGoodHom f ↔ ∀ x y : H, f '' hop x y = hop (f x) (f y) := Iff.rfl

/-- A good homomorphism preserves binary hyperproduct sets exactly. -/
lemma IsGoodHom.image_hop {f : H → H'} (hf : IsGoodHom f) (x y : H) :
    f '' hop x y = hop (f x) (f y) := hf x y

/-- Every good homomorphism of hypergroupoids is an inclusion homomorphism. -/
theorem IsGoodHom.isInclusionHom {f : H → H'} (hf : IsGoodHom f) : IsInclusionHom f :=
  Hyperop.IsGoodHom.isInclusionHom hf

/-- A good homomorphism of hypergroupoids commutes with setwise hyperoperation lifting:
$f(A \cdot B) = f(A) \cdot' f(B)$ for all subsets `A, B : Set H`. -/
theorem IsGoodHom.image_hopSet {f : H → H'} (hf : IsGoodHom f) (A B : Set H) :
    f '' hopSet hop A B = hopSet hop (f '' A) (f '' B) :=
  Hyperop.IsGoodHom.image_hopSet hf A B

/-- The image of a subsemihypergroup under a good homomorphism is a subsemihypergroup. -/
theorem IsGoodHom.isSubsemihypergroup_image {f : H → H'} (hf : IsGoodHom f)
    {S : Set H} (hS : IsSubsemihypergroup S) : IsSubsemihypergroup (f '' S) := by
  rw [isSubsemihypergroup_iff] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ w hw
  rw [← hf x y] at hw
  rcases hw with ⟨z, hz, rfl⟩
  exact ⟨z, hS x hx y hy hz, rfl⟩

/-- The identity map on any hypergroupoid is an inclusion homomorphism. -/
theorem isInclusionHom_id : IsInclusionHom (id : H → H) :=
  fun x y ↦ (Set.image_id (hop x y)).subset

/-- The composition of two inclusion homomorphisms of hypergroupoids is an inclusion
homomorphism. -/
theorem IsInclusionHom.comp {H'' : Type*} [Hypergroupoid H''] {g : H' → H''} {f : H → H'}
    (hg : IsInclusionHom g) (hf : IsInclusionHom f) : IsInclusionHom (g ∘ f) :=
  fun x y ↦ by
    rw [Set.image_comp]
    exact (Set.image_mono (hf x y)).trans (hg (f x) (f y))

/-- The identity map on any hypergroupoid is a good homomorphism. -/
theorem isGoodHom_id : IsGoodHom (id : H → H) :=
  fun x y ↦ Set.image_id (hop x y)

/-- The composition of two good homomorphisms of hypergroupoids is a good homomorphism. -/
theorem IsGoodHom.comp {H'' : Type*} [Hypergroupoid H''] {g : H' → H''} {f : H → H'}
    (hg : IsGoodHom g) (hf : IsGoodHom f) : IsGoodHom (g ∘ f) :=
  fun x y ↦ by rw [Set.image_comp, hf x y, hg (f x) (f y)]; rfl

end Hypergroupoid

end HypergroupoidHomomorphisms

section Subhypergroups

namespace CanonicalHypergroup

variable {H : Type*} [CanonicalHypergroup H]

open Hyperop Hypergroupoid

/-- A subset `S : Set H` of a canonical hypergroup `H` is a subhypergroup if $0 \in S$,
$-x \in S$ for all $x \in S$, and $x + y \subseteq S$ for all $x, y \in S$. -/
def IsSubhypergroup (S : Set H) : Prop :=
  (0 : H) ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, hop x y ⊆ S)

/-- Characterization of `CanonicalHypergroup.IsSubhypergroup` by membership of `0`, closure under
negation, and closure under binary hyperaddition. -/
@[simp, grind =] theorem isSubhypergroup_iff {S : Set H} :
    IsSubhypergroup S ↔
      (0 : H) ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, hop x y ⊆ S) := Iff.rfl

/-- Every subhypergroup of `H` contains `0`. -/
lemma IsSubhypergroup.zero_mem {S : Set H} (hS : IsSubhypergroup S) : (0 : H) ∈ S := hS.1

/-- Every subhypergroup of `H` is closed under negation. -/
lemma IsSubhypergroup.neg_mem {S : Set H} (hS : IsSubhypergroup S) {x : H} (hx : x ∈ S) :
    -x ∈ S := hS.2.1 x hx

/-- For a subhypergroup `S` of a canonical hypergroup `H`, $-x \in S$ if and only if $x \in S$. -/
theorem IsSubhypergroup.neg_mem_iff {S : Set H} (hS : IsSubhypergroup S) {x : H} :
    -x ∈ S ↔ x ∈ S :=
  ⟨fun hx ↦ neg_neg x ▸ hS.neg_mem hx, hS.neg_mem⟩

/-- Every subhypergroup of `H` is closed under binary hyperaddition. -/
lemma IsSubhypergroup.hop_subset {S : Set H} (hS : IsSubhypergroup S) {x y : H}
    (hx : x ∈ S) (hy : y ∈ S) : hop x y ⊆ S := hS.2.2 x hx y hy

/-- Every subhypergroup of a canonical hypergroup `H` is a subsemihypergroup of the underlying
hypergroupoid. -/
theorem IsSubhypergroup.isSubsemihypergroup {S : Set H} (hS : IsSubhypergroup S) :
    IsSubsemihypergroup S := hS.2.2

/-- If `S` is a subhypergroup of `H` and $A, B \subseteq S$, then $A + B \subseteq S$. -/
theorem IsSubhypergroup.hopSet_subset {S A B : Set H} (hS : IsSubhypergroup S)
    (hA : A ⊆ S) (hB : B ⊆ S) : hopSet hop A B ⊆ S :=
  (hopSet_mono hA hB).trans (isSubsemihypergroup_iff_hopSet_subset.mp hS.isSubsemihypergroup)

/-- If `S` is a subhypergroup of `H`, the finite hypersum of any list of elements in `S` is
contained in `S`. -/
theorem IsSubhypergroup.hopList_subset {S : Set H} (hS : IsSubhypergroup S) {l : List H}
    (hl : ∀ x ∈ l, x ∈ S) : hopList hop (0 : H) l ⊆ S :=
  Hyperop.hopList_subset hS.zero_mem hS.2.2 hl

/-- The full carrier `Set.univ` is a subhypergroup of any canonical hypergroup `H`. -/
theorem isSubhypergroup_univ : IsSubhypergroup (Set.univ : Set H) :=
  ⟨Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ _ ↦ Set.mem_univ _⟩

/-- The singleton `{0}` is a subhypergroup of any canonical hypergroup `H`. -/
theorem isSubhypergroup_singleton_zero : IsSubhypergroup ({0} : Set H) := by
  refine ⟨Set.mem_singleton 0, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hx, neg_zero]
    exact Set.mem_singleton 0
  · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, Hypermonoid.zero_hop]

/-- The intersection of two subhypergroups of `H` is a subhypergroup. -/
theorem IsSubhypergroup.inter {S₁ S₂ : Set H}
    (h₁ : IsSubhypergroup S₁) (h₂ : IsSubhypergroup S₂) : IsSubhypergroup (S₁ ∩ S₂) :=
  ⟨⟨h₁.zero_mem, h₂.zero_mem⟩,
    fun _ hx ↦ ⟨h₁.neg_mem hx.1, h₂.neg_mem hx.2⟩,
    fun _ hx _ hy _ hz ↦ ⟨h₁.hop_subset hx.1 hy.1 hz, h₂.hop_subset hx.2 hy.2 hz⟩⟩

/-- Any indexed intersection of subhypergroups of `H` is a subhypergroup. -/
theorem isSubhypergroup_iInter {ι : Sort*} {S : ι → Set H}
    (hS : ∀ i, IsSubhypergroup (S i)) : IsSubhypergroup (⋂ i, S i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (hS i).zero_mem,
    fun _ hx ↦ Set.mem_iInter.mpr fun i ↦ (hS i).neg_mem (Set.mem_iInter.mp hx i),
    fun _ hx _ hy _ hz ↦ Set.mem_iInter.mpr fun i ↦
      (hS i).hop_subset (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i) hz⟩

/-- One-step subhypergroup criterion in a canonical hypergroup: $S \subseteq H$ is a subhypergroup
if and only if $0 \in S$ and $x + (-y) \subseteq S$ for all $x, y \in S$. -/
theorem isSubhypergroup_iff_sub_subset {S : Set H} :
    IsSubhypergroup S ↔ (0 : H) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, hop x (-y) ⊆ S := by
  refine ⟨fun hS ↦ ⟨hS.zero_mem, fun x hx y hy ↦ hS.hop_subset hx (hS.neg_mem hy)⟩, ?_⟩
  rintro ⟨h0, hsub⟩
  have hneg : ∀ y ∈ S, -y ∈ S := fun y hy ↦
    hsub 0 h0 y hy (Hypermonoid.zero_hop (-y) ▸ Set.mem_singleton (-y))
  refine ⟨h0, hneg, fun x hx y hy ↦ ?_⟩
  have h := hsub x hx (-y) (hneg y hy)
  rwa [neg_neg] at h

end CanonicalHypergroup

end Subhypergroups

section CanonicalHypergroupHomomorphisms

namespace CanonicalHypergroup

variable {H H' : Type*} [CanonicalHypergroup H] [CanonicalHypergroup H']

open Hyperop Hypergroupoid

/-- A map `f : H → H'` between canonical hypergroups is a canonical hypergroup homomorphism if
$f(0) = 0$ and $f(x + y) = f(x) +' f(y)$ for all `x, y : H`. -/
def IsCanonicalHypergroupHom (f : H → H') : Prop :=
  f 0 = 0 ∧ ∀ x y : H, f '' hop x y = hop (f x) (f y)

/-- Characterization of `CanonicalHypergroup.IsCanonicalHypergroupHom` by preservation of `0` and
binary hyperaddition sets. -/
@[simp, grind =] theorem isCanonicalHypergroupHom_iff {f : H → H'} :
    IsCanonicalHypergroupHom f ↔ f 0 = 0 ∧ ∀ x y : H, f '' hop x y = hop (f x) (f y) := Iff.rfl

/-- Characterization of `IsCanonicalHypergroupHom` as zero preservation together with
`Hypergroupoid.IsGoodHom`. -/
theorem isCanonicalHypergroupHom_iff_map_zero_and_isGoodHom {f : H → H'} :
    IsCanonicalHypergroupHom f ↔ f 0 = 0 ∧ IsGoodHom f := Iff.rfl

/-- A canonical hypergroup homomorphism maps `0` to `0`. -/
lemma IsCanonicalHypergroupHom.map_zero {f : H → H'} (hf : IsCanonicalHypergroupHom f) :
    f 0 = 0 := hf.1

/-- A canonical hypergroup homomorphism preserves hyperaddition sets. -/
lemma IsCanonicalHypergroupHom.image_hop {f : H → H'} (hf : IsCanonicalHypergroupHom f)
    (x y : H) : f '' hop x y = hop (f x) (f y) := hf.2 x y

/-- Every canonical hypergroup homomorphism is a good homomorphism of the underlying
hypergroupoids. -/
lemma IsCanonicalHypergroupHom.isGoodHom {f : H → H'} (hf : IsCanonicalHypergroupHom f) :
    IsGoodHom f := hf.2

/-- Every canonical hypergroup homomorphism is an inclusion homomorphism of the underlying
hypergroupoids. -/
lemma IsCanonicalHypergroupHom.isInclusionHom {f : H → H'} (hf : IsCanonicalHypergroupHom f) :
    IsInclusionHom f := hf.isGoodHom.isInclusionHom

/-- The identity map on any canonical hypergroup is a canonical hypergroup homomorphism. -/
theorem isCanonicalHypergroupHom_id : IsCanonicalHypergroupHom (id : H → H) :=
  ⟨rfl, isGoodHom_id⟩

/-- The composition of two canonical hypergroup homomorphisms is a canonical hypergroup
homomorphism. -/
theorem IsCanonicalHypergroupHom.comp {H'' : Type*} [CanonicalHypergroup H'']
    {g : H' → H''} {f : H → H'}
    (hg : IsCanonicalHypergroupHom g) (hf : IsCanonicalHypergroupHom f) :
    IsCanonicalHypergroupHom (g ∘ f) :=
  ⟨by simp only [Function.comp_apply, hf.map_zero, hg.map_zero], hg.isGoodHom.comp hf.isGoodHom⟩

/-- Every canonical hypergroup homomorphism automatically preserves negation:
$f(-x) = -f(x)$ for all `x : H`. -/
theorem IsCanonicalHypergroupHom.map_neg {f : H → H'} (hf : IsCanonicalHypergroupHom f) (x : H) :
    f (-x) = -f x := by
  have hz : (0 : H') ∈ hop (f x) (f (-x)) := by
    rw [← hf.image_hop, ← hf.map_zero]
    exact ⟨0, CanonicalHypergroup.zero_mem_hop_neg x, rfl⟩
  exact CanonicalHypergroup.eq_neg_of_zero_mem_hop hz

/-- The preimage of a subhypergroup under a canonical hypergroup homomorphism is a
subhypergroup. -/
theorem IsCanonicalHypergroupHom.isSubhypergroup_preimage {f : H → H'}
    (hf : IsCanonicalHypergroupHom f) {T : Set H'} (hT : CanonicalHypergroup.IsSubhypergroup T) :
    CanonicalHypergroup.IsSubhypergroup (f ⁻¹' T) := by
  refine ⟨by simp only [Set.mem_preimage, hf.map_zero]; exact hT.zero_mem, fun x hx ↦ ?_,
    hf.isInclusionHom.isSubsemihypergroup_preimage hT.isSubsemihypergroup⟩
  simp only [Set.mem_preimage] at hx ⊢
  rw [hf.map_neg]
  exact hT.neg_mem hx

/-- The image of a subhypergroup under a canonical hypergroup homomorphism is a subhypergroup. -/
theorem IsCanonicalHypergroupHom.isSubhypergroup_image {f : H → H'}
    (hf : IsCanonicalHypergroupHom f) {S : Set H} (hS : CanonicalHypergroup.IsSubhypergroup S) :
    CanonicalHypergroup.IsSubhypergroup (f '' S) := by
  refine ⟨⟨0, hS.zero_mem, hf.map_zero⟩, ?_,
    hf.isGoodHom.isSubsemihypergroup_image hS.isSubsemihypergroup⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hS.neg_mem hx, hf.map_neg x⟩

/-- Any canonical hypergroup homomorphism commutes with finite hypersums over lists:
$f\bigl(\sum_{i=1}^n x_i\bigr) = \sum_{i=1}^n f(x_i)$. -/
theorem IsCanonicalHypergroupHom.image_hopList {f : H → H'}
    (hf : IsCanonicalHypergroupHom f) :
    ∀ l : List H,
      f '' hopList hop (0 : H) l = hopList hop (0 : H') (l.map f)
  | [] => by rw [List.map_nil, hopList_nil, hopList_nil, Set.image_singleton, hf.map_zero]
  | [x] => by
    rw [List.map_cons, List.map_nil, hopList_singleton, hopList_singleton, Set.image_singleton]
  | x :: y :: xs => by
    rw [List.map_cons, List.map_cons, hopList_cons_cons, hopList_cons_cons,
      ← hopSet_singleton_left, ← hopSet_singleton_left, hf.isGoodHom.image_hopSet,
      Set.image_singleton, hf.image_hopList (y :: xs), List.map_cons]

end CanonicalHypergroup

end CanonicalHypergroupHomomorphisms

section SingletonHyperstructures

open Hyperop

/- Lower-priority terminal bridge instances from Mathlib's additive algebraic hierarchy to the
hyperstructure hierarchy via singleton hyperaddition `x ⊕ y = {x + y}`. All shared base projections
(`Hypergroupoid`, `Semihypergroup`, `Hypermonoid`, `Zero`, `Neg`) agree definitionally. -/

namespace Add

/-- Every type with `+` (`Add G`) carries a canonical `Hypergroupoid` structure via singleton
hyperaddition $x \oplus y = \{x + y\}$. -/
instance (priority := 100) toHypergroupoid {G : Type*} [Add G] : Hypergroupoid G where
  hop x y := {x + y}
  hop_nonempty x y := Set.singleton_nonempty (x + y)

/-- Evaluation of `Hypergroupoid.hop` on an additive carrier `G` gives the singleton `{x + y}`. -/
theorem hop_eq_singleton {G : Type*} [Add G] (x y : G) :
    Hypergroupoid.hop x y = ({x + y} : Set G) := rfl

end Add

namespace AddSemigroup

/-- Every `AddSemigroup G` carries a canonical `Semihypergroup` structure under singleton
hyperaddition. -/
instance (priority := 100) toSemihypergroup {G : Type*} [AddSemigroup G] :
    Semihypergroup G where
  hop_assoc a b c := by
    rw [Add.hop_eq_singleton, Add.hop_eq_singleton, hopRight_singleton, hopLeft_singleton,
      Add.hop_eq_singleton, Add.hop_eq_singleton, add_assoc]

end AddSemigroup

namespace AddMonoid

/-- Every `AddMonoid G` carries a canonical `Hypermonoid` structure under singleton
hyperaddition with scalar zero `0`. -/
instance (priority := 100) toHypermonoid {G : Type*} [AddMonoid G] : Hypermonoid G where
  zero_hop a := by rw [Add.hop_eq_singleton, zero_add]
  hop_zero a := by rw [Add.hop_eq_singleton, add_zero]

end AddMonoid

namespace AddCommMonoid

/-- Every `AddCommMonoid G` carries a canonical `CommHypermonoid` structure under singleton
hyperaddition. -/
instance (priority := 100) toCommHypermonoid {G : Type*} [AddCommMonoid G] :
    CommHypermonoid G where
  hop_comm a b := by rw [Add.hop_eq_singleton, Add.hop_eq_singleton, add_comm]

end AddCommMonoid

namespace AddGroup

/-- Every `AddGroup G` carries a canonical `CanonicalHypergroup` structure under singleton
hyperaddition with scalar zero `0` and negation `-`. -/
instance (priority := 100) toCanonicalHypergroup {G : Type*} [AddGroup G] :
    CanonicalHypergroup G where
  zero_mem_hop_neg x := by simp only [Add.hop_eq_singleton, add_neg_cancel, Set.mem_singleton_iff]
  hop_neg_comm x := by simp only [Add.hop_eq_singleton, add_neg_cancel, neg_add_cancel]
  mem_hop_neg_of_mem_hop {x y z} hz := by
    simp only [Add.hop_eq_singleton, Set.mem_singleton_iff] at hz ⊢
    subst hz
    exact (add_neg_cancel_right x y).symm
  mem_neg_hop_of_mem_hop {x y z} hz := by
    simp only [Add.hop_eq_singleton, Set.mem_singleton_iff] at hz ⊢
    subst hz
    exact (neg_add_cancel_left x y).symm

end AddGroup

namespace AddCommGroup

/-- Every `AddCommGroup G` carries a canonical `AbelianCanonicalHypergroup` structure under
singleton hyperaddition. -/
instance (priority := 100) toAbelianCanonicalHypergroup {G : Type*} [AddCommGroup G] :
    AbelianCanonicalHypergroup G where
  hop_comm a b := by rw [Add.hop_eq_singleton, Add.hop_eq_singleton, add_comm]

end AddCommGroup

end SingletonHyperstructures

section AdditiveMagmaBridges

variable {G G' : Type*} [Add G] [Add G']

/-- Between additive magmas equipped with singleton hyperaddition, a map is an inclusion
homomorphism if and only if it preserves addition: $f(x + y) = f(x) + f(y)$ for all `x, y : G`. -/
theorem Add.isInclusionHom_iff {f : G → G'} :
    Hypergroupoid.IsInclusionHom f ↔ ∀ x y : G, f (x + y) = f x + f y := by
  simp only [Hypergroupoid.isInclusionHom_iff, Add.hop_eq_singleton, Set.image_singleton,
    Set.singleton_subset_iff, Set.mem_singleton_iff]

/-- Between additive magmas equipped with singleton hyperaddition, a map is a good homomorphism
if and only if it preserves addition: $f(x + y) = f(x) + f(y)$ for all `x, y : G`. -/
theorem Add.isGoodHom_iff {f : G → G'} :
    Hypergroupoid.IsGoodHom f ↔ ∀ x y : G, f (x + y) = f x + f y := by
  simp only [Hypergroupoid.isGoodHom_iff, Add.hop_eq_singleton, Set.image_singleton,
    Set.singleton_eq_singleton_iff]

/-- Every bundled additive homomorphism (`AddHomClass`) between additive magmas is a good
homomorphism under singleton hyperaddition. -/
theorem AddHomClass.isGoodHom {F : Type*} [FunLike F G G'] [AddHomClass F G G'] (f : F) :
    Hypergroupoid.IsGoodHom (f : G → G') :=
  Add.isGoodHom_iff.mpr (map_add f)

/-- Every bundled additive homomorphism (`AddHomClass`) between additive magmas is an inclusion
homomorphism under singleton hyperaddition. -/
theorem AddHomClass.isInclusionHom {F : Type*} [FunLike F G G'] [AddHomClass F G G'] (f : F) :
    Hypergroupoid.IsInclusionHom (f : G → G') :=
  (AddHomClass.isGoodHom f).isInclusionHom

end AdditiveMagmaBridges

section AdditiveGroupBridges

variable {G G' : Type*} [AddGroup G] [AddGroup G']

/-- On an additive group equipped with singleton hyperaddition, a subset `S : Set G` is a
subhypergroup if and only if $0 \in S$, $-x \in S$ for all $x \in S$, and $x + y \in S$ for all
$x, y \in S$. -/
theorem AddGroup.isSubhypergroup_iff {S : Set G} :
    CanonicalHypergroup.IsSubhypergroup S ↔
      (0 : G) ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) := by
  simp only [CanonicalHypergroup.isSubhypergroup_iff, Add.hop_eq_singleton,
    Set.singleton_subset_iff]

/-- Every subset of an additive group `G` satisfying `CanonicalHypergroup.IsSubhypergroup` under
singleton hyperaddition defines an `AddSubgroup G`. -/
def CanonicalHypergroup.IsSubhypergroup.toAddSubgroup {S : Set G}
    (hS : CanonicalHypergroup.IsSubhypergroup S) : AddSubgroup G where
  carrier := S
  zero_mem' := hS.zero_mem
  add_mem' hx hy := (AddGroup.isSubhypergroup_iff.mp hS).2.2 _ hx _ hy
  neg_mem' hx := hS.neg_mem hx

/-- Definitional unfolding of `CanonicalHypergroup.IsSubhypergroup.toAddSubgroup`. -/
lemma CanonicalHypergroup.IsSubhypergroup.toAddSubgroup_def {S : Set G}
    (hS : CanonicalHypergroup.IsSubhypergroup S) :
    hS.toAddSubgroup =
      { carrier := S
        zero_mem' := hS.zero_mem
        add_mem' := fun hx hy ↦ (AddGroup.isSubhypergroup_iff.mp hS).2.2 _ hx _ hy
        neg_mem' := fun hx ↦ hS.neg_mem hx } := rfl

/-- The underlying set of `hS.toAddSubgroup` is `S`. -/
@[simp, grind =] theorem CanonicalHypergroup.IsSubhypergroup.coe_toAddSubgroup {S : Set G}
    (hS : CanonicalHypergroup.IsSubhypergroup S) : (hS.toAddSubgroup : Set G) = S := rfl

/-- Membership in `hS.toAddSubgroup` coincides with membership in `S`. -/
@[simp, grind =] theorem CanonicalHypergroup.IsSubhypergroup.mem_toAddSubgroup {S : Set G}
    (hS : CanonicalHypergroup.IsSubhypergroup S) {x : G} : x ∈ hS.toAddSubgroup ↔ x ∈ S := Iff.rfl

/-- The underlying set of any `AddSubgroup G` is a subhypergroup of `G` under singleton
hyperaddition. -/
theorem AddSubgroup.isSubhypergroup (K : AddSubgroup G) :
    CanonicalHypergroup.IsSubhypergroup (K : Set G) :=
  AddGroup.isSubhypergroup_iff.mpr ⟨K.zero_mem, fun _ hx ↦ K.neg_mem hx,
    fun _ hx _ hy ↦ K.add_mem hx hy⟩

/-- On an additive group `G`, a subset `S : Set G` is a subhypergroup if and only if it is the
carrier set of some `AddSubgroup G`. -/
theorem AddGroup.isSubhypergroup_iff_exists_addSubgroup {S : Set G} :
    CanonicalHypergroup.IsSubhypergroup S ↔ ∃ K : AddSubgroup G, (K : Set G) = S :=
  ⟨fun hS ↦ ⟨hS.toAddSubgroup, rfl⟩, fun ⟨K, hK⟩ ↦ hK ▸ K.isSubhypergroup⟩

/-- Between additive groups equipped with singleton hyperaddition, a map is a canonical hypergroup
homomorphism if and only if it preserves addition: $f(x + y) = f(x) + f(y)$ for all `x, y : G`. -/
theorem AddGroup.isCanonicalHypergroupHom_iff {f : G → G'} :
    CanonicalHypergroup.IsCanonicalHypergroupHom f ↔ ∀ x y : G, f (x + y) = f x + f y := by
  rw [CanonicalHypergroup.isCanonicalHypergroupHom_iff_map_zero_and_isGoodHom, Add.isGoodHom_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h0 : f 0 + f 0 = f 0 + 0 := by rw [← h 0 0, zero_add, add_zero]
  exact add_left_cancel h0

/-- Every bundled additive homomorphism (`AddHomClass`) between additive groups is a canonical
hypergroup homomorphism under singleton hyperaddition. -/
theorem AddHomClass.isCanonicalHypergroupHom {F : Type*} [FunLike F G G'] [AddHomClass F G G']
    (f : F) : CanonicalHypergroup.IsCanonicalHypergroupHom (f : G → G') :=
  AddGroup.isCanonicalHypergroupHom_iff.mpr (map_add f)

end AdditiveGroupBridges

section IntegerExamplesAndWitnesses

namespace CanonicalHypergroup

open Hyperop

/-- The set of even integers $\{k \in \mathbb{Z} \mid \mathrm{Even}(k)\}$ is a subsemihypergroup
of `ℤ` under singleton hyperaddition. -/
theorem isSubsemihypergroup_evenInt :
    Hypergroupoid.IsSubsemihypergroup {k : ℤ | Even k} := by
  rintro a ⟨k, rfl⟩ b ⟨m, rfl⟩ z hz
  rw [Add.hop_eq_singleton, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨k + m, by omega⟩

/-- The set of even integers contains at least two distinct elements ($0$ and $2$). -/
theorem nontrivial_evenInt : ({k : ℤ | Even k}).Nontrivial :=
  ⟨0, ⟨0, by omega⟩, 2, ⟨1, by omega⟩, by omega⟩

/-- The set of even integers is a proper subset of $\mathbb{Z}$ ($1 \notin 2\mathbb{Z}$). -/
theorem evenInt_ne_univ : ({k : ℤ | Even k}) ≠ Set.univ := by
  intro h
  have h1 : (1 : ℤ) ∈ ({k : ℤ | Even k}) := h ▸ Set.mem_univ 1
  rcases h1 with ⟨k, hk⟩
  omega

/-- Positive non-vacuity witness for `AbelianCanonicalHypergroup` on a nontrivial carrier. -/
theorem exists_nontrivial_abelianCanonicalHypergroup :
    ∃ (H : Type) (_ : Nontrivial H), Nonempty (AbelianCanonicalHypergroup H) :=
  ⟨ℤ, inferInstance, ⟨inferInstance⟩⟩

/-- Positive non-vacuity witness for `CanonicalHypergroup` on a nontrivial carrier. -/
theorem exists_nontrivial_canonicalHypergroup :
    ∃ (H : Type) (_ : Nontrivial H), Nonempty (CanonicalHypergroup H) :=
  ⟨ℤ, inferInstance, ⟨inferInstance⟩⟩

/-- Positive non-vacuity witness for `Hyperop.IsTotal` on a nontrivial carrier. -/
theorem exists_nontrivial_isTotal :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H), IsTotal hop :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, Hypergroupoid.isTotal ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsAssoc` on a nontrivial carrier. -/
theorem exists_nontrivial_isAssoc :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H), IsAssoc hop :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, Semihypergroup.isAssoc ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsComm` on a nontrivial carrier. -/
theorem exists_nontrivial_isComm :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H), IsComm hop :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, CommHypermonoid.isComm ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsScalarId` on a nontrivial carrier. -/
theorem exists_nontrivial_isScalarId :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (e : H), IsScalarId hop e :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, 0, Hypermonoid.isScalarId ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsHypermonoid` on a nontrivial carrier. -/
theorem exists_nontrivial_isHypermonoid :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (e : H), IsHypermonoid hop e :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, 0, Hypermonoid.isHypermonoid ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsCommHypermonoid` on a nontrivial carrier. -/
theorem exists_nontrivial_isCommHypermonoid :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (e : H), IsCommHypermonoid hop e :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, 0, CommHypermonoid.isCommHypermonoid ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.HasSymmetricInverse` on a nontrivial carrier. -/
theorem exists_nontrivial_hasSymmetricInverse_int :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (zero : H) (neg : H → H),
      HasSymmetricInverse hop zero neg :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, 0, Neg.neg, CanonicalHypergroup.hasSymmetricInverse ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsReversibleHyperop` on a nontrivial carrier. -/
theorem exists_nontrivial_isReversibleHyperop_int :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (neg : H → H),
      IsReversibleHyperop hop neg :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, Neg.neg, CanonicalHypergroup.isReversibleHyperop ℤ⟩

/-- Positive non-vacuity witness for `Hyperop.IsReproductive` on a nontrivial carrier. -/
theorem exists_nontrivial_isReproductive_int :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H), IsReproductive hop :=
  ⟨ℤ, inferInstance, Hypergroupoid.hop, CanonicalHypergroup.isReproductive ℤ⟩

/-- Positive non-vacuity witness for `Hypergroupoid.IsSubsemihypergroup` via the proper nontrivial
subset $2\mathbb{Z} \subsetneq \mathbb{Z}$. -/
theorem exists_nontrivial_isSubsemihypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : Semihypergroup H) (S : Set H),
      S.Nontrivial ∧ S ≠ Set.univ ∧ Hypergroupoid.IsSubsemihypergroup S :=
  ⟨ℤ, inferInstance, inferInstance, {k : ℤ | Even k},
    nontrivial_evenInt, evenInt_ne_univ, isSubsemihypergroup_evenInt⟩

/-- Negative non-tautology witness: the empty binary map on `ℤ` is not total. -/
theorem exists_nontrivial_not_isTotal :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H), ¬ IsTotal hop :=
  ⟨ℤ, inferInstance, fun _ _ ↦ ∅, fun h ↦ Set.not_nonempty_empty (h.nonempty 0 0)⟩

/-- Negative non-tautology witness: subtraction $x \ominus y = \{x - y\}$ on `ℤ` is a total
hyperoperation that is not associative. -/
theorem exists_nontrivial_not_isAssoc :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H),
      IsTotal hop ∧ ¬ IsAssoc hop := by
  refine ⟨ℤ, inferInstance, fun x y ↦ {x - y},
    isTotal_iff.mpr fun x y ↦ Set.singleton_nonempty _, fun h ↦ ?_⟩
  have h1 := h.assoc 0 0 1
  simp only [hopRight_singleton, hopLeft_singleton] at h1
  have hmem : ((0 : ℤ) - 0 - 1) ∈ ({(0 : ℤ) - (0 - 1)} : Set ℤ) :=
    h1 ▸ Set.mem_singleton ((0 : ℤ) - 0 - 1)
  have heq : (0 : ℤ) - 0 - 1 = 0 - (0 - 1) := Set.mem_singleton_iff.mp hmem
  omega

/-- Negative non-tautology witness: the left-projection hyperoperation $x \cdot y = \{x\}$ on `ℤ`
is a total associative hyperoperation that is not commutative. -/
theorem exists_nontrivial_not_isComm :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H),
      IsTotal hop ∧ IsAssoc hop ∧ ¬ IsComm hop := by
  refine ⟨ℤ, inferInstance, fun x _ ↦ {x},
    isTotal_iff.mpr fun x _ ↦ Set.singleton_nonempty x,
    isAssoc_iff.mpr fun _ _ _ ↦ by simp only [hopRight_singleton, hopLeft_singleton],
    fun hcomm ↦ ?_⟩
  have h : ({0} : Set ℤ) = {1} := hcomm.comm 0 1
  have heq : (0 : ℤ) = 1 := Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton 0)
  omega

/-- Negative non-tautology witness for `Hypergroupoid.IsSubsemihypergroup`:
$\{1\} \subseteq \mathbb{Z}$ is not closed under singleton addition. -/
theorem exists_nontrivial_not_isSubsemihypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : Semihypergroup H) (S : Set H),
      ¬ Hypergroupoid.IsSubsemihypergroup S := by
  refine ⟨ℤ, inferInstance, inferInstance, {1}, fun hS ↦ ?_⟩
  have h2 : (2 : ℤ) ∈ ({1} : Set ℤ) :=
    hS 1 (Set.mem_singleton 1) 1 (Set.mem_singleton 1) (Set.mem_singleton 2)
  have heq : (2 : ℤ) = 1 := Set.mem_singleton_iff.mp h2
  omega

/-- Negative non-tautology witness: $1 \in \mathbb{Z}$ is not a scalar identity for singleton
addition on `ℤ`. -/
theorem exists_nontrivial_not_isScalarId :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (e : H),
      IsTotal hop ∧ ¬ IsScalarId hop e := by
  refine ⟨ℤ, inferInstance, Hypergroupoid.hop, 1, Hypergroupoid.isTotal ℤ, fun h ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ ({0} : Set ℤ) := h.hop_left 0 ▸ Set.mem_singleton (1 + 0)
  have heq : (1 : ℤ) = 0 := Set.mem_singleton_iff.mp h1
  omega

/-- Negative non-tautology witness for `Hyperop.IsHypermonoid` on `ℤ`. -/
theorem exists_nontrivial_not_isHypermonoid :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (e : H),
      IsTotal hop ∧ ¬ IsHypermonoid hop e := by
  rcases exists_nontrivial_not_isScalarId with ⟨H, hN, hop, e, hhop, hne⟩
  exact ⟨H, hN, hop, e, hhop, fun hm ↦ hne hm.isScalarId⟩

/-- Negative non-tautology witness for `Hyperop.IsCommHypermonoid` on `ℤ`. -/
theorem exists_nontrivial_not_isCommHypermonoid :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (e : H),
      IsTotal hop ∧ ¬ IsCommHypermonoid hop e := by
  rcases exists_nontrivial_not_isHypermonoid with ⟨H, hN, hop, e, hhop, hne⟩
  exact ⟨H, hN, hop, e, hhop, fun hcm ↦ hne hcm.isHypermonoid⟩

/-- Negative non-tautology witness for `Hyperop.HasSymmetricInverse` on `ℤ`. -/
theorem exists_nontrivial_not_hasSymmetricInverse :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (zero : H) (neg : H → H),
      ¬ HasSymmetricInverse hop zero neg := by
  refine ⟨ℤ, inferInstance, fun x y ↦ {x + y}, 1, id, fun h ↦ ?_⟩
  have h0 : (1 : ℤ) = 0 + 0 := Set.mem_singleton_iff.mp (h 0).1
  omega

/-- Negative non-tautology witness for `Hyperop.IsReversibleHyperop` on `ℤ`. -/
theorem exists_nontrivial_not_isReversibleHyperop :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H) (neg : H → H),
      ¬ IsReversibleHyperop hop neg := by
  refine ⟨ℤ, inferInstance, fun _ _ ↦ {0}, id, fun h ↦ ?_⟩
  have h1 : (1 : ℤ) = 0 := Set.mem_singleton_iff.mp ((h 1 0 0 (Set.mem_singleton 0)).1)
  omega

/-- Negative non-tautology witness: the left-projection hyperoperation $x \cdot y = \{x\}$ on `ℤ`
does not satisfy Marty's reproduction property. -/
theorem exists_nontrivial_not_isReproductive :
    ∃ (H : Type) (_ : Nontrivial H) (hop : H → H → Set H),
      IsTotal hop ∧ IsAssoc hop ∧ ¬ IsReproductive hop := by
  refine ⟨ℤ, inferInstance, fun x _ ↦ {x},
    isTotal_iff.mpr fun x _ ↦ Set.singleton_nonempty x,
    isAssoc_iff.mpr fun _ _ _ ↦ by simp only [hopRight_singleton, hopLeft_singleton],
    fun hrep ↦ ?_⟩
  have h := hrep.hopLeft_univ 0
  have hmem : (1 : ℤ) ∈ hopLeft (fun x (_ : ℤ) ↦ ({x} : Set ℤ)) 0 Set.univ := by
    rw [h]; exact Set.mem_univ 1
  rcases mem_hopLeft_iff.mp hmem with ⟨_, _, hb⟩
  have heq : (1 : ℤ) = 0 := Set.mem_singleton_iff.mp hb
  omega


/-- The set of even integers $\{k \in \mathbb{Z} \mid \mathrm{Even}(k)\}$ is a proper nontrivial
subhypergroup of `ℤ` under singleton hyperaddition. -/
theorem isSubhypergroup_evenInt : CanonicalHypergroup.IsSubhypergroup {k : ℤ | Even k} := by
  rw [CanonicalHypergroup.isSubhypergroup_iff]
  refine ⟨⟨0, by omega⟩, ?_, isSubsemihypergroup_evenInt⟩
  rintro x ⟨k, rfl⟩
  exact ⟨-k, by omega⟩

/-- For any integer $n \in \mathbb{Z}$, scalar multiplication $x \mapsto n x$ is a canonical
hypergroup endomorphism of `ℤ` under singleton hyperaddition. -/
theorem isCanonicalHypergroupHom_mul (n : ℤ) :
    IsCanonicalHypergroupHom (fun x : ℤ ↦ n * x) :=
  AddGroup.isCanonicalHypergroupHom_iff.mpr (Int.mul_add n)

private lemma injective_mulTwo : Function.Injective (fun x : ℤ ↦ 2 * x) :=
  fun _ _ (h : 2 * _ = 2 * _) ↦ by omega

private lemma mulTwo_ne_id : (fun x : ℤ ↦ 2 * x) ≠ id := by
  intro h
  have h1 : (2 : ℤ) * 1 = id 1 := congrFun h 1
  simp only [id_eq] at h1
  omega


/-- Positive non-vacuity witness for `CanonicalHypergroup.IsSubhypergroup` via the proper
nontrivial subhypergroup $2\mathbb{Z} \subsetneq \mathbb{Z}$. -/
theorem exists_nontrivial_isSubhypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : CanonicalHypergroup H) (S : Set H),
      S.Nontrivial ∧ S ≠ Set.univ ∧ CanonicalHypergroup.IsSubhypergroup S :=
  ⟨ℤ, inferInstance, inferInstance, {k : ℤ | Even k},
    nontrivial_evenInt, evenInt_ne_univ, isSubhypergroup_evenInt⟩

/-- Positive non-vacuity witness for `Hypergroupoid.IsInclusionHom` via the injective non-identity
map $x \mapsto 2 x$ on $\mathbb{Z}$. -/
theorem exists_nontrivial_isInclusionHom :
    ∃ (H : Type) (_ : Nontrivial H) (_ : Semihypergroup H) (f : H → H),
      Function.Injective f ∧ f ≠ id ∧ Hypergroupoid.IsInclusionHom f :=
  ⟨ℤ, inferInstance, inferInstance, fun x ↦ 2 * x,
    injective_mulTwo, mulTwo_ne_id, (isCanonicalHypergroupHom_mul 2).isInclusionHom⟩

/-- Positive non-vacuity witness for `Hypergroupoid.IsGoodHom` via the injective non-identity map
$x \mapsto 2 x$ on $\mathbb{Z}$. -/
theorem exists_nontrivial_isGoodHom :
    ∃ (H : Type) (_ : Nontrivial H) (_ : Semihypergroup H) (f : H → H),
      Function.Injective f ∧ f ≠ id ∧ Hypergroupoid.IsGoodHom f :=
  ⟨ℤ, inferInstance, inferInstance, fun x ↦ 2 * x,
    injective_mulTwo, mulTwo_ne_id, (isCanonicalHypergroupHom_mul 2).isGoodHom⟩


/-- Positive non-vacuity witness for `IsCanonicalHypergroupHom` via the injective non-identity map
$x \mapsto 2 x$ on $\mathbb{Z}$. -/
theorem exists_nontrivial_isCanonicalHypergroupHom :
    ∃ (H : Type) (_ : Nontrivial H) (_ : CanonicalHypergroup H) (f : H → H),
      Function.Injective f ∧ f ≠ id ∧ IsCanonicalHypergroupHom f :=
  ⟨ℤ, inferInstance, inferInstance, fun x ↦ 2 * x,
    injective_mulTwo, mulTwo_ne_id, isCanonicalHypergroupHom_mul 2⟩

/-- Negative non-tautology witness: on $\mathbb{Z}$, the singleton $\{1\}$ is not a
subhypergroup. -/
theorem exists_nontrivial_not_isSubhypergroup :
    ∃ (H : Type) (_ : Nontrivial H) (_ : CanonicalHypergroup H) (S : Set H),
      ¬ CanonicalHypergroup.IsSubhypergroup S := by
  refine ⟨ℤ, inferInstance, inferInstance, {1}, fun hS ↦ ?_⟩
  have h0 : (0 : ℤ) = 1 := Set.mem_singleton_iff.mp hS.zero_mem
  omega

/-- Negative non-tautology witness for `Hypergroupoid.IsInclusionHom`: on $\mathbb{Z}$, the
constant map $x \mapsto 1$ is not an inclusion homomorphism. -/
theorem exists_nontrivial_not_isInclusionHom :
    ∃ (H : Type) (_ : Nontrivial H) (_ : Semihypergroup H) (f : H → H),
      ¬ Hypergroupoid.IsInclusionHom f := by
  refine ⟨ℤ, inferInstance, inferInstance, fun _ ↦ 1, fun hf ↦ ?_⟩
  have h0 : (1 : ℤ) = 1 + 1 := (Add.isInclusionHom_iff.mp hf) 0 0
  omega

/-- Negative non-tautology witness for `Hypergroupoid.IsGoodHom`: on $\mathbb{Z}$, the constant map
$x \mapsto 1$ is not a good homomorphism. -/
theorem exists_nontrivial_not_isGoodHom :
    ∃ (H : Type) (_ : Nontrivial H) (_ : Semihypergroup H) (f : H → H),
      ¬ Hypergroupoid.IsGoodHom f := by
  rcases exists_nontrivial_not_isInclusionHom with ⟨H, hN, hS, f, hf⟩
  exact ⟨H, hN, hS, f, fun hg ↦ hf hg.isInclusionHom⟩

/-- Negative non-tautology witness: on $\mathbb{Z}$, the constant map $x \mapsto 1$ is not a
canonical hypergroup homomorphism. -/
theorem exists_nontrivial_not_isCanonicalHypergroupHom :
    ∃ (H : Type) (_ : Nontrivial H) (_ : CanonicalHypergroup H) (f : H → H),
      ¬ IsCanonicalHypergroupHom f := by
  refine ⟨ℤ, inferInstance, inferInstance, fun _ ↦ 1, fun hf ↦ ?_⟩
  have h0 : (1 : ℤ) = 0 := hf.map_zero
  omega


end CanonicalHypergroup

end IntegerExamplesAndWitnesses
