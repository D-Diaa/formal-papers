module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.List.Palindrome

/-!
# Twisted Subgroups, Reversible Elements, and Extended Centralizers

This module develops the foundational group-theoretic theory of twisted subgroups (in the sense of
Aschbacher and Foguel--Ungar), reversible group elements, reverser sets, and extended centralizers
(following O'Farrell--Short):

1. **Twisted subgroups (`PaperLib.TwistedSubgroup G`)**: subsets of a group `G` containing `1`,
   closed under inversion, and closed under the twisted ternary product `(x, y) ↦ x * y * x`,
   equipped with `SetLike`, `PartialOrder`, `OneMemClass`, `InvMemClass`, extensionality, integer
   power closure and cyclic subgroup containment `zpowers_le` (Aschbacher Lemma 1.2), palindromic
   word closure (`prod_mem_of_reverse_eq`), basic lattice operations (`⊥`, `⊤`, `⊓`), `map`/`comap`,
   and the canonical embedding `PaperLib.Subgroup.toTwistedSubgroup` characterizing subgroups as
   multiplicatively closed twisted subgroups.
2. **Reversible elements, reverser sets, and reversed twisted subgroups**:
   `PaperLib.Group.IsReversible g` (`∃ h, h * g * h⁻¹ = g⁻¹`), the reverser set
   `PaperLib.Group.reversers g = {h | h * g * h⁻¹ = g⁻¹}`, the twisted subgroup
   `PaperLib.Group.reversedBy h` of elements reversed by `h`, and the reversible locus
   `PaperLib.Group.reversibleSet G = ⋃ h : G, (reversedBy h : Set G)`.
3. **Extended centralizers and coset structure**: `PaperLib.Subgroup.extendedCentralizer g` as a
   subgroup with carrier `(Subgroup.centralizer {g} : Set G) ∪ PaperLib.Group.reversers g`, coset
   descriptions of `PaperLib.Group.reversers g` as left and right cosets of
   `Subgroup.centralizer {g}`, empty/involution degenerations, inversion and conjugation laws,
   normality and index `2` of `centralizer {g}` in `extendedCentralizer g`, and the product
   reversibility theorem `PaperLib.Group.mul_mem_reversers_mul`.
4. **Non-abelian centralizer and dihedral witnesses**: non-commutativity of `centralizer {1}` in
   any non-abelian group (`PaperLib.Subgroup.not_isMulCommutative_centralizer_one`), centrality of
   the half-turn `r n` in `DihedralGroup (2 * n)` (`PaperLib.DihedralGroup.r_mem_center_two_mul`,
   `PaperLib.DihedralGroup.centralizer_r_two_mul`) with non-abelian centralizer for `2 ≤ n`
   (`PaperLib.DihedralGroup.not_isMulCommutative_centralizer_r`), and nontrivial concrete twisted
   subgroups in `DihedralGroup n` that fail to be subgroups
   (`PaperLib.DihedralGroup.reflectionsTwistedSubgroup`,
   `PaperLib.Group.reversedBy (DihedralGroup.sr 0)`).

## Main declarations

- `PaperLib.TwistedSubgroup`, `PaperLib.TwistedSubgroup.instSetLike`,
  `PaperLib.TwistedSubgroup.ext`, `PaperLib.TwistedSubgroup.one_mem`,
  `PaperLib.TwistedSubgroup.inv_mem`, `PaperLib.TwistedSubgroup.inv_mem_iff`,
  `PaperLib.TwistedSubgroup.twisted_mem`, `PaperLib.TwistedSubgroup.mul_inv_mul_mem`,
  `PaperLib.TwistedSubgroup.pow_mem`, `PaperLib.TwistedSubgroup.zpow_mem`,
  `PaperLib.TwistedSubgroup.zpowers_le`, `PaperLib.TwistedSubgroup.prod_mem_of_reverse_eq`,
  `PaperLib.Subgroup.toTwistedSubgroup`, `PaperLib.TwistedSubgroup.toSubgroup`,
  `PaperLib.TwistedSubgroup.mem_range_toTwistedSubgroup_iff`.
- `PaperLib.Group.IsReversible`, `PaperLib.Group.isReversible_def`,
  `PaperLib.Group.isReversible_iff`, `PaperLib.Group.reversers`,
  `PaperLib.Group.mem_reversers_iff`, `PaperLib.Group.reversedBy`,
  `PaperLib.Group.mem_reversedBy_iff`, `PaperLib.Group.reversibleSet`,
  `PaperLib.Group.one_mem_reversibleSet`, `PaperLib.Group.inv_mem_reversibleSet`,
  `PaperLib.Group.reversibleSet_eq_iUnion_reversedBy`.
- `PaperLib.Subgroup.extendedCentralizer`, `PaperLib.Subgroup.mem_extendedCentralizer_iff`,
  `PaperLib.Subgroup.extendedCentralizer_coe_eq_centralizer_union_reversers`,
  `PaperLib.Subgroup.centralizer_le_extendedCentralizer`,
  `PaperLib.Group.reversers_eq_image_mul_left_centralizer`,
  `PaperLib.Group.reversers_eq_image_mul_right_centralizer`,
  `PaperLib.Group.reversers_eq_leftCoset_centralizer`,
  `PaperLib.Group.reversers_eq_rightCoset_centralizer`, `PaperLib.Group.reversers_eq_empty_iff`,
  `PaperLib.Subgroup.extendedCentralizer_eq_centralizer_of_not_isReversible`,
  `PaperLib.Group.reversers_eq_centralizer_of_sq_eq_one`,
  `PaperLib.Subgroup.extendedCentralizer_eq_centralizer_of_sq_eq_one`,
  `PaperLib.Subgroup.centralizer_singleton_inv`, `PaperLib.Group.reversers_inv`,
  `PaperLib.Subgroup.centralizer_singleton_conj`, `PaperLib.Group.reversers_conj`,
  `PaperLib.Group.mul_mem_reversers_mul`.
- `PaperLib.Subgroup.not_isMulCommutative_centralizer_one`,
  `PaperLib.DihedralGroup.r_mem_center_two_mul`,
  `PaperLib.DihedralGroup.centralizer_r_two_mul`,
  `PaperLib.DihedralGroup.not_isMulCommutative_centralizer_r`,
  `PaperLib.DihedralGroup.reflectionsTwistedSubgroup`,
  `PaperLib.DihedralGroup.reflectionsTwistedSubgroup_not_mem_range_toTwistedSubgroup`,
  `PaperLib.DihedralGroup.reversedBy_sr_zero_not_mul_closed`.

## References

- M. Aschbacher, *Near subgroups of finite groups*, J. Group Theory **1** (1998), 113–129.
- T. Foguel and A. A. Ungar, *Involutory decomposition of groups into twisted subgroups and
  subgroups*, J. Group Theory **3** (2000), 27–46.
- A. G. O'Farrell and I. Short, *Reversibility in Dynamics and Group Theory*, LMS Lecture Note
  Series **416**, Cambridge University Press, 2015.
-/

public section

namespace PaperLib

/-! ### 1. Twisted Subgroups -/

/-- A *twisted subgroup* of a group `G` (Aschbacher, Foguel--Ungar) is a subset containing `1`,
closed under inversion, and closed under the twisted ternary product `(x, y) ↦ x * y * x`. -/
structure TwistedSubgroup (G : Type*) [Group G] where
  /-- The underlying set of elements of a twisted subgroup. -/
  carrier : Set G
  /-- A twisted subgroup contains the identity element `1`. -/
  one_mem' : (1 : G) ∈ carrier
  /-- A twisted subgroup is closed under inverses. -/
  inv_mem' : ∀ {x : G}, x ∈ carrier → x⁻¹ ∈ carrier
  /-- A twisted subgroup is closed under `(x, y) ↦ x * y * x`. -/
  twisted_mem' : ∀ {x y : G}, x ∈ carrier → y ∈ carrier → x * y * x ∈ carrier

namespace TwistedSubgroup

section CoreAPI

variable {G H : Type*} [Group G] [Group H]

/-- `SetLike` instance viewing a `TwistedSubgroup G` as a subset of `G`. -/
instance instSetLike : SetLike (TwistedSubgroup G) G where
  coe T := T.carrier
  coe_injective p q h := by
    obtain ⟨_, _, _, _⟩ := p
    obtain ⟨_, _, _, _⟩ := q
    congr

/-- Inclusion partial order on `TwistedSubgroup G`. -/
instance instPartialOrder : PartialOrder (TwistedSubgroup G) :=
  .ofSetLike (TwistedSubgroup G)

/-- `OneMemClass` instance for `TwistedSubgroup G`. -/
@[expose]
instance instOneMemClass : OneMemClass (TwistedSubgroup G) G where
  one_mem T := T.one_mem'

/-- `InvMemClass` instance for `TwistedSubgroup G`. -/
@[expose]
instance instInvMemClass : InvMemClass (TwistedSubgroup G) G where
  inv_mem {T _} hx := T.inv_mem' hx

initialize_simps_projections TwistedSubgroup (carrier → coe, as_prefix coe)

theorem mem_carrier {T : TwistedSubgroup G} {x : G} : x ∈ T.carrier ↔ x ∈ T := Iff.rfl

@[simp, grind =]
theorem mem_mk {s : Set G} {h₁ hinv htw} {x : G} : x ∈ mk s h₁ hinv htw ↔ x ∈ s := Iff.rfl

@[simp, grind =]
theorem coe_mk {s : Set G} {h₁ hinv htw} : (mk s h₁ hinv htw : Set G) = s := rfl

@[simp]
theorem mk_le_mk {s t : Set G} {h₁ hinv htw h₁' hinv' htw'} :
    mk s h₁ hinv htw ≤ mk t h₁' hinv' htw' ↔ s ≤ t := Iff.rfl

/-- Two twisted subgroups are equal iff they have the same elements. -/
@[ext]
theorem ext {T₁ T₂ : TwistedSubgroup G} (h : ∀ x, x ∈ T₁ ↔ x ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- Two twisted subgroups are equal iff their underlying sets coincide. -/
theorem ext'_iff {T₁ T₂ : TwistedSubgroup G} : T₁ = T₂ ↔ (T₁ : Set G) = T₂ :=
  SetLike.ext'_iff

/-- Ordering on `TwistedSubgroup G` coincides with subset inclusion of carriers. -/
theorem le_iff {T₁ T₂ : TwistedSubgroup G} : T₁ ≤ T₂ ↔ (T₁ : Set G) ⊆ T₂ := Iff.rfl

/-- Copy of a twisted subgroup with a new `carrier` equal to the old one. -/
@[expose, simps]
protected def copy (T : TwistedSubgroup G) (s : Set G) (hs : s = T) : TwistedSubgroup G where
  carrier := s
  one_mem' := hs.symm ▸ T.one_mem'
  inv_mem' {x} hx := by rw [hs] at hx ⊢; exact T.inv_mem' hx
  twisted_mem' {x y} hx hy := by rw [hs] at hx hy ⊢; exact T.twisted_mem' hx hy

/-- Copying a twisted subgroup with a propositionally equal carrier yields the same twisted
subgroup. -/
theorem copy_eq (T : TwistedSubgroup G) (s : Set G) (hs : s = T) : T.copy s hs = T :=
  SetLike.coe_injective hs

variable (T : TwistedSubgroup G)

/-- A twisted subgroup contains the identity element `1`. -/
protected theorem one_mem : (1 : G) ∈ T := OneMemClass.one_mem T

/-- A twisted subgroup is closed under inversion. -/
protected theorem inv_mem {x : G} (hx : x ∈ T) : x⁻¹ ∈ T := InvMemClass.inv_mem hx

/-- Membership of `x⁻¹` in a twisted subgroup is equivalent to membership of `x`. -/
protected theorem inv_mem_iff {x : G} : x⁻¹ ∈ T ↔ x ∈ T := _root_.inv_mem_iff

/-- A twisted subgroup is closed under `(x, y) ↦ x * y * x`. -/
@[simp]
protected theorem twisted_mem {x y : G} (hx : x ∈ T) (hy : y ∈ T) : x * y * x ∈ T :=
  T.twisted_mem' hx hy

/-- A twisted subgroup is closed under `(x, y) ↦ x * y⁻¹ * x`. -/
protected theorem mul_inv_mul_mem {x y : G} (hx : x ∈ T) (hy : y ∈ T) : x * y⁻¹ * x ∈ T :=
  T.twisted_mem' hx (T.inv_mem hy)

/-- A twisted subgroup is closed under `(x, y) ↦ x⁻¹ * y * x⁻¹`. -/
protected theorem inv_mul_inv_mem {x y : G} (hx : x ∈ T) (hy : y ∈ T) : x⁻¹ * y * x⁻¹ ∈ T :=
  T.twisted_mem' (T.inv_mem hx) hy

/-- A twisted subgroup contains the square of each of its elements. -/
protected theorem sq_mem {x : G} (hx : x ∈ T) : x ^ 2 ∈ T := by
  simpa [sq] using T.twisted_mem hx T.one_mem

/-- Aschbacher's power closure lemma (natural-number powers): a twisted subgroup is closed under
`ℕ`-powers. -/
protected theorem pow_mem {T : TwistedSubgroup G} {x : G} (hx : x ∈ T) : ∀ n : ℕ, x ^ n ∈ T
  | 0 => by rw [pow_zero]; exact T.one_mem
  | 1 => by rw [pow_one]; exact hx
  | n + 2 => by
    rw [show x ^ (n + 2) = x * x ^ n * x by rw [pow_succ', pow_succ, mul_assoc]]
    exact T.twisted_mem hx (TwistedSubgroup.pow_mem hx n)

/-- Aschbacher's power closure lemma (integer powers): a twisted subgroup is closed under
`ℤ`-powers. -/
protected theorem zpow_mem {T : TwistedSubgroup G} {x : G} (hx : x ∈ T) : ∀ k : ℤ, x ^ k ∈ T
  | (n : ℕ) => by rw [zpow_natCast]; exact T.pow_mem hx n
  | Int.negSucc n => by rw [zpow_negSucc]; exact T.inv_mem (T.pow_mem hx (n + 1))

/-- Aschbacher's power closure lemma: every cyclic subgroup generated by an element of a twisted
subgroup `T` is contained in `T`. -/
theorem zpowers_le {T : TwistedSubgroup G} {x : G} (hx : x ∈ T) :
    (_root_.Subgroup.zpowers x : Set G) ⊆ T := by
  rintro _ ⟨k, rfl⟩
  exact T.zpow_mem hx k

private theorem prod_mem_of_palindrome {T : TwistedSubgroup G} {w : List G}
    (hw : w.Palindrome) (hmem : ∀ x ∈ w, x ∈ T) : w.prod ∈ T := by
  induction hw with
  | nil => rw [List.prod_nil]; exact T.one_mem
  | singleton x => rw [List.prod_singleton]; exact hmem x (by simp)
  | @cons_concat x l hl ih =>
    rw [List.prod_cons, List.prod_append, List.prod_singleton, ← mul_assoc]
    exact T.twisted_mem (hmem x (by simp)) (ih fun y hy ↦ hmem y (by simp [hy]))

/-- Palindromic word closure: if `w` is a palindrome (`w.reverse = w`) whose entries all lie in a
twisted subgroup `T`, then `w.prod ∈ T`. -/
theorem prod_mem_of_reverse_eq {T : TwistedSubgroup G} {w : List G}
    (hw : w.reverse = w) (hmem : ∀ x ∈ w, x ∈ T) : w.prod ∈ T :=
  prod_mem_of_palindrome (List.Palindrome.of_reverse_eq hw) hmem

/-- Trivial bottom twisted subgroup `⊥ = {1}`. -/
instance instBot : Bot (TwistedSubgroup G) where
  bot :=
    { carrier := {1}
      one_mem' := rfl
      inv_mem' := by rintro x rfl; simp
      twisted_mem' := by rintro x y rfl rfl; simp }

/-- Top twisted subgroup `⊤ = Set.univ`. -/
instance instTop : Top (TwistedSubgroup G) where
  top :=
    { carrier := Set.univ
      one_mem' := trivial
      inv_mem' := fun _ ↦ trivial
      twisted_mem' := fun _ _ ↦ trivial }

/-- Default `TwistedSubgroup G` given by `⊥`. -/
instance instInhabited : Inhabited (TwistedSubgroup G) := ⟨⊥⟩

/-- Intersection of two twisted subgroups as a twisted subgroup. -/
instance instMin : Min (TwistedSubgroup G) where
  min T₁ T₂ :=
    { carrier := (T₁ : Set G) ∩ T₂
      one_mem' := ⟨T₁.one_mem, T₂.one_mem⟩
      inv_mem' := fun ⟨hx₁, hx₂⟩ ↦ ⟨T₁.inv_mem hx₁, T₂.inv_mem hx₂⟩
      twisted_mem' := fun ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ ↦
        ⟨T₁.twisted_mem hx₁ hy₁, T₂.twisted_mem hx₂ hy₂⟩ }

/-- Bounded order on `TwistedSubgroup G` with `⊥ = {1}` and `⊤ = Set.univ`. -/
instance instBoundedOrder : BoundedOrder (TwistedSubgroup G) where
  top := ⊤
  bot := ⊥
  le_top _ _ _ := trivial
  bot_le T _ hx := by
    change _ ∈ ({1} : Set G) at hx
    rcases hx with rfl
    exact T.one_mem

/-- Meet-semilattice structure on `TwistedSubgroup G`. -/
instance instSemilatticeInf : SemilatticeInf (TwistedSubgroup G) where
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

@[simp, grind =]
theorem coe_bot : ((⊥ : TwistedSubgroup G) : Set G) = {1} := rfl

@[simp, grind =]
theorem mem_bot {x : G} : x ∈ (⊥ : TwistedSubgroup G) ↔ x = 1 := Iff.rfl

@[simp, grind =]
theorem coe_top : ((⊤ : TwistedSubgroup G) : Set G) = Set.univ := rfl

@[simp, grind .]
theorem mem_top (x : G) : x ∈ (⊤ : TwistedSubgroup G) := trivial

@[simp, grind =]
theorem coe_inf (T₁ T₂ : TwistedSubgroup G) :
    ((T₁ ⊓ T₂ : TwistedSubgroup G) : Set G) = (T₁ : Set G) ∩ T₂ := rfl

@[simp, grind =]
theorem mem_inf {T₁ T₂ : TwistedSubgroup G} {x : G} : x ∈ T₁ ⊓ T₂ ↔ x ∈ T₁ ∧ x ∈ T₂ := Iff.rfl

/-- The image of a twisted subgroup along a group homomorphism `f : G →* H`. -/
@[expose]
def map (f : G →* H) (T : TwistedSubgroup G) : TwistedSubgroup H where
  carrier := f '' T
  one_mem' := ⟨1, T.one_mem, f.map_one⟩
  inv_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x⁻¹, T.inv_mem hx, f.map_inv x⟩
  twisted_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y * x, T.twisted_mem hx hy, by simp [f.map_mul]⟩

@[simp, grind =]
theorem coe_map (f : G →* H) (T : TwistedSubgroup G) : (T.map f : Set H) = f '' T := rfl

@[simp, grind =]
theorem mem_map {f : G →* H} {T : TwistedSubgroup G} {y : H} :
    y ∈ T.map f ↔ ∃ x ∈ T, f x = y := Iff.rfl

/-- The preimage of a twisted subgroup along a group homomorphism `f : G →* H`. -/
@[expose]
def comap (f : G →* H) (T : TwistedSubgroup H) : TwistedSubgroup G where
  carrier := f ⁻¹' T
  one_mem' := by change f 1 ∈ T; rw [f.map_one]; exact T.one_mem
  inv_mem' hx := by change f _ ∈ T; rw [f.map_inv]; exact T.inv_mem hx
  twisted_mem' hx hy := by
    change f (_ * _ * _) ∈ T; simp only [f.map_mul]; exact T.twisted_mem hx hy

@[simp, grind =]
theorem coe_comap (f : G →* H) (T : TwistedSubgroup H) : (T.comap f : Set G) = f ⁻¹' T := rfl

@[simp, grind =]
theorem mem_comap {f : G →* H} {T : TwistedSubgroup H} {x : G} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

/-- A twisted subgroup closed under binary multiplication defines a genuine `Subgroup G`. -/
@[expose]
def toSubgroup (T : TwistedSubgroup G) (hmul : ∀ {x y : G}, x ∈ T → y ∈ T → x * y ∈ T) :
    _root_.Subgroup G where
  carrier := T
  one_mem' := T.one_mem
  mul_mem' := hmul
  inv_mem' := T.inv_mem

@[simp, grind =]
theorem coe_toSubgroup (T : TwistedSubgroup G)
    (hmul : ∀ {x y : G}, x ∈ T → y ∈ T → x * y ∈ T) : (T.toSubgroup hmul : Set G) = T := rfl

@[simp, grind =]
theorem mem_toSubgroup (T : TwistedSubgroup G)
    (hmul : ∀ {x y : G}, x ∈ T → y ∈ T → x * y ∈ T) {x : G} :
    x ∈ T.toSubgroup hmul ↔ x ∈ T := Iff.rfl

end CoreAPI

end TwistedSubgroup

namespace Subgroup

section TwistedBridge

variable {G : Type*} [Group G]

/-- Reinterpret any `Subgroup G` as a `TwistedSubgroup G`. -/
@[expose]
def toTwistedSubgroup (H : _root_.Subgroup G) : TwistedSubgroup G where
  carrier := H
  one_mem' := H.one_mem
  inv_mem' := H.inv_mem
  twisted_mem' hx hy := H.mul_mem (H.mul_mem hx hy) hx

/-- Definitional carrier equality for `PaperLib.Subgroup.toTwistedSubgroup`. -/
@[simp, grind =]
theorem coe_toTwistedSubgroup (H : _root_.Subgroup G) :
    (toTwistedSubgroup H : Set G) = H := rfl

/-- Membership in `toTwistedSubgroup H` coincides with membership in `H`. -/
@[simp, grind =]
theorem mem_toTwistedSubgroup (H : _root_.Subgroup G) {x : G} :
    x ∈ toTwistedSubgroup H ↔ x ∈ H := Iff.rfl

/-- `PaperLib.Subgroup.toTwistedSubgroup` is injective. -/
theorem toTwistedSubgroup_injective :
    Function.Injective (toTwistedSubgroup : _root_.Subgroup G → TwistedSubgroup G) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp h x

@[simp]
theorem toTwistedSubgroup_inj {H K : _root_.Subgroup G} :
    toTwistedSubgroup H = toTwistedSubgroup K ↔ H = K :=
  toTwistedSubgroup_injective.eq_iff

@[simp]
theorem toTwistedSubgroup_le {H K : _root_.Subgroup G} :
    toTwistedSubgroup H ≤ toTwistedSubgroup K ↔ H ≤ K := Iff.rfl

end TwistedBridge

end Subgroup

namespace TwistedSubgroup

/-- A twisted subgroup lies in the range of `PaperLib.Subgroup.toTwistedSubgroup` if and only if
it is closed under binary multiplication. -/
theorem mem_range_toTwistedSubgroup_iff {G : Type*} [Group G] (T : TwistedSubgroup G) :
    T ∈ Set.range (Subgroup.toTwistedSubgroup : _root_.Subgroup G → TwistedSubgroup G) ↔
      ∀ {x y : G}, x ∈ T → y ∈ T → x * y ∈ T :=
  ⟨fun ⟨H, hH⟩ _ _ hx hy ↦ by subst hH; exact H.mul_mem hx hy,
    fun hmul ↦ ⟨T.toSubgroup hmul, ext fun _ ↦ Iff.rfl⟩⟩

end TwistedSubgroup

/-! ### 2. Reversible Elements, Reversers, and `reversedBy` -/

namespace Group

section ReversibleDefs

variable {G : Type*} [_root_.Group G]

/-- An element `g : G` is *reversible* if it is conjugate to its inverse, i.e., there exists
`h : G` such that `h * g * h⁻¹ = g⁻¹`. -/
@[expose]
def IsReversible (g : G) : Prop := ∃ h : G, h * g * h⁻¹ = g⁻¹

/-- Definitional formula for `PaperLib.Group.IsReversible`. -/
theorem isReversible_def (g : G) : IsReversible g = (∃ h : G, h * g * h⁻¹ = g⁻¹) := rfl

/-- Characterization of `PaperLib.Group.IsReversible`. -/
theorem isReversible_iff {g : G} : IsReversible g ↔ ∃ h : G, h * g * h⁻¹ = g⁻¹ := Iff.rfl

/-- The set of *reversers* of `g : G`, namely `{h : G | h * g * h⁻¹ = g⁻¹}`. -/
@[expose]
def reversers (g : G) : Set G := {h | h * g * h⁻¹ = g⁻¹}

/-- Definitional formula for `PaperLib.Group.reversers`. -/
theorem reversers_def (g : G) : reversers g = {h | h * g * h⁻¹ = g⁻¹} := rfl

/-- Membership in `PaperLib.Group.reversers g` means `h * g * h⁻¹ = g⁻¹`. -/
@[simp, grind =]
theorem mem_reversers_iff {g h : G} : h ∈ reversers g ↔ h * g * h⁻¹ = g⁻¹ := Iff.rfl

/-- Conjugation by `h` inverts `g` iff conjugation by `h⁻¹` inverts `g`. -/
private theorem conj_eq_inv_iff_inv_conj_eq_inv {g h : G} :
    h * g * h⁻¹ = g⁻¹ ↔ h⁻¹ * g * h = g⁻¹ := by
  constructor <;> intro hyp
  · have hinv := congrArg Inv.inv hyp
    have h1 := congrArg (fun u ↦ h⁻¹ * u * h) hinv
    simpa [mul_inv_rev, mul_assoc] using h1.symm
  · have hinv := congrArg Inv.inv hyp
    have h1 := congrArg (fun u ↦ h * u * h⁻¹) hinv
    simpa [mul_inv_rev, mul_assoc] using h1.symm

/-- Rewriting `h ∈ PaperLib.Group.reversers g` using right conjugation `h⁻¹ * g * h = g⁻¹`. -/
theorem mem_reversers_inv_conj_iff {g h : G} : h ∈ reversers g ↔ h⁻¹ * g * h = g⁻¹ :=
  conj_eq_inv_iff_inv_conj_eq_inv

/-- Reverser sets are closed under inversion: `h⁻¹ ∈ reversers g ↔ h ∈ reversers g`. -/
theorem inv_mem_reversers_iff {g h : G} : h⁻¹ ∈ reversers g ↔ h ∈ reversers g := by
  simpa [mem_reversers_iff] using (conj_eq_inv_iff_inv_conj_eq_inv (g := g) (h := h)).symm

/-- The *reversed twisted subgroup* `PaperLib.Group.reversedBy h` consisting of all `g : G`
reversed by `h`, i.e., `h * g * h⁻¹ = g⁻¹`. -/
@[expose]
def reversedBy (h : G) : TwistedSubgroup G where
  carrier := {g | h * g * h⁻¹ = g⁻¹}
  one_mem' := by simp
  inv_mem' {g} hg := by
    change h * g⁻¹ * h⁻¹ = (g⁻¹)⁻¹
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hg
  twisted_mem' {x y} hx hy := by
    change h * (x * y * x) * h⁻¹ = (x * y * x)⁻¹
    calc
      h * (x * y * x) * h⁻¹
          = (h * x * h⁻¹) * (h * y * h⁻¹) * (h * x * h⁻¹) := by simp [mul_assoc]
      _ = x⁻¹ * y⁻¹ * x⁻¹ := by rw [hx, hy]
      _ = (x * y * x)⁻¹ := by simp [mul_inv_rev, mul_assoc]

/-- Coercion of `PaperLib.Group.reversedBy h` to `Set G`. -/
@[simp, grind =]
theorem coe_reversedBy (h : G) : (reversedBy h : Set G) = {g | h * g * h⁻¹ = g⁻¹} := rfl

/-- Membership in `PaperLib.Group.reversedBy h` means `h * g * h⁻¹ = g⁻¹`. -/
@[simp, grind =]
theorem mem_reversedBy_iff {h g : G} : g ∈ reversedBy h ↔ h * g * h⁻¹ = g⁻¹ := Iff.rfl

/-- Symmetry between `PaperLib.Group.reversedBy` and `PaperLib.Group.reversers`. -/
theorem mem_reversedBy_iff_mem_reversers {h g : G} : g ∈ reversedBy h ↔ h ∈ reversers g := Iff.rfl

variable (G) in
/-- The set of all reversible elements of a group `G`. -/
@[expose]
def reversibleSet : Set G := {g | IsReversible g}

/-- Definitional formula for `PaperLib.Group.reversibleSet`. -/
theorem reversibleSet_def : reversibleSet G = {g | IsReversible g} := rfl

/-- Membership in `PaperLib.Group.reversibleSet G` is `PaperLib.Group.IsReversible`. -/
@[simp, grind =]
theorem mem_reversibleSet_iff {g : G} : g ∈ reversibleSet G ↔ IsReversible g := Iff.rfl

end ReversibleDefs

section ReversibleBasic

variable {G : Type*} [_root_.Group G]

/-- An element is reversible iff its reverser set is nonempty. -/
theorem isReversible_iff_reversers_nonempty {g : G} :
    IsReversible g ↔ (reversers g).Nonempty := Iff.rfl

/-- An element is reversible iff it is conjugate to its inverse (`IsConj g⁻¹ g`). -/
theorem isReversible_iff_isConj_inv {g : G} : IsReversible g ↔ IsConj g⁻¹ g := by
  simp only [isReversible_iff, isConj_iff]
  refine exists_congr fun h ↦ ⟨fun hyp ↦ ?_, fun hyp ↦ ?_⟩ <;>
    simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hyp

/-- The reverser set of `1 : G` is the whole group `G`. -/
@[simp]
theorem reversers_one : reversers (1 : G) = Set.univ := by ext h; simp

/-- The identity element `1 : G` is reversible. -/
@[simp]
theorem isReversible_one : IsReversible (1 : G) := ⟨1, by simp⟩

/-- `1 ∈ reversers g` if and only if `g ^ 2 = 1`. -/
theorem one_mem_reversers_iff_sq_eq_one {g : G} : (1 : G) ∈ reversers g ↔ g ^ 2 = 1 := by
  rw [mem_reversers_iff, one_mul, inv_one, mul_one, eq_inv_iff_mul_eq_one, sq]

/-- Every element satisfying `g ^ 2 = 1` is reversible (reversed by `1`). -/
theorem isReversible_of_sq_eq_one {g : G} (hg : g ^ 2 = 1) : IsReversible g :=
  ⟨1, one_mem_reversers_iff_sq_eq_one.mpr hg⟩

/-- In a commutative group, `g` is reversible iff `g ^ 2 = 1`. -/
theorem isReversible_iff_sq_eq_one_of_isMulCommutative [IsMulCommutative G] {g : G} :
    IsReversible g ↔ g ^ 2 = 1 := by
  simp only [isReversible_iff, sq, ← eq_inv_iff_mul_eq_one]
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hg ↦ ⟨1, by rw [one_mul, inv_one, mul_one, ← hg]⟩⟩
  simpa [mul_comm' h g, mul_assoc] using hh

/-- The twisted subgroup `PaperLib.Group.reversedBy (1 : G)` consists precisely of elements
satisfying `g ^ 2 = 1`. -/
theorem reversedBy_one_mem_iff {g : G} : g ∈ reversedBy (1 : G) ↔ g ^ 2 = 1 :=
  one_mem_reversers_iff_sq_eq_one

/-- Reversing `g` is equivalent to reversing `g⁻¹`. -/
@[simp]
theorem reversers_inv (g : G) : reversers g⁻¹ = reversers g := by
  ext h
  simp only [mem_reversers_iff, inv_inv]
  refine ⟨fun hyp ↦ ?_, fun hyp ↦ ?_⟩ <;>
    simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hyp

/-- An element `g` is reversible iff `g⁻¹` is reversible. -/
@[simp]
theorem isReversible_inv_iff {g : G} : IsReversible g⁻¹ ↔ IsReversible g := by
  simp [isReversible_iff_reversers_nonempty]

/-- Reversing `a * g * a⁻¹` corresponds to conjugating reversers of `g` by `a`. -/
theorem mem_reversers_conj_iff {a g h : G} :
    h ∈ reversers (a * g * a⁻¹) ↔ a⁻¹ * h * a ∈ reversers g := by
  simp only [mem_reversers_iff, mul_inv_rev, inv_inv, mul_assoc]
  constructor <;> intro hyp
  · simpa [mul_assoc] using congrArg (fun u ↦ a⁻¹ * u * a) hyp
  · simpa [mul_assoc] using congrArg (fun u ↦ a * u * a⁻¹) hyp

/-- Conjugation formula for reverser sets:
`reversers (a * g * a⁻¹) = (fun x ↦ a * x * a⁻¹) '' reversers g`. -/
theorem reversers_conj (a g : G) :
    reversers (a * g * a⁻¹) = (fun x ↦ a * x * a⁻¹) '' reversers g := by
  ext h
  rw [mem_reversers_conj_iff]
  refine ⟨fun hh ↦ ⟨a⁻¹ * h * a, hh, by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa [mul_assoc] using hx

/-- Conjugation formula for `PaperLib.Group.reversedBy`:
`reversedBy (a * h * a⁻¹) = (reversedBy h).map (MulAut.conj a).toMonoidHom`. -/
theorem reversedBy_conj (a h : G) :
    reversedBy (a * h * a⁻¹) = (reversedBy h).map (MulAut.conj a).toMonoidHom := by
  ext g
  simp only [mem_reversedBy_iff, TwistedSubgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hg
    refine ⟨a⁻¹ * g * a, ?_, by simp [mul_assoc]⟩
    simpa [mul_inv_rev, mul_assoc] using congrArg (fun u ↦ a⁻¹ * u * a) hg
  · rintro ⟨x, hx, rfl⟩
    simpa [mul_inv_rev, mul_assoc] using congrArg (fun u ↦ a * u * a⁻¹) hx

/-- Conjugacy invariance of reversibility. -/
@[simp]
theorem isReversible_conj_iff {a g : G} : IsReversible (a * g * a⁻¹) ↔ IsReversible g := by
  simp [isReversible_iff_reversers_nonempty, reversers_conj]

/-- `PaperLib.Group.reversibleSet G` is closed under inversion. -/
theorem inv_mem_reversibleSet {g : G} (hg : g ∈ reversibleSet G) : g⁻¹ ∈ reversibleSet G :=
  isReversible_inv_iff.mpr hg

/-- `PaperLib.Group.reversibleSet G` is closed under integer powers. -/
theorem zpow_mem_reversibleSet {g : G} (hg : g ∈ reversibleSet G) (k : ℤ) :
    g ^ k ∈ reversibleSet G := by
  obtain ⟨h, hh⟩ := hg
  exact ⟨h, (reversedBy h).zpow_mem hh k⟩

/-- `PaperLib.Group.reversibleSet G` is closed under conjugation. -/
theorem conj_mem_reversibleSet {g : G} (hg : g ∈ reversibleSet G) (a : G) :
    a * g * a⁻¹ ∈ reversibleSet G :=
  isReversible_conj_iff.mpr hg

/-- O'Farrell--Short product theorem: if `f` and `g` are both reversed by `h`, then `h * g`
reverses `f * g`. -/
theorem mul_mem_reversers_mul {h f g : G} (hf : f ∈ reversedBy h) (hg : g ∈ reversedBy h) :
    h * g ∈ reversers (f * g) := by
  rw [mem_reversedBy_iff] at hf hg
  rw [mem_reversers_iff]
  calc
    (h * g) * (f * g) * (h * g)⁻¹
        = (h * g * h⁻¹) * (h * f * h⁻¹) := by simp [mul_inv_rev, mul_assoc]
    _ = (f * g)⁻¹ := by rw [hg, hf, mul_inv_rev]

/-- Symmetric companion to `PaperLib.Group.mul_mem_reversers_mul`: if `f, g ∈ reversedBy h`, then
`f * h ∈ reversers (f * g)`. -/
theorem mul_left_mem_reversers_mul {h f g : G} (hf : f ∈ reversedBy h) (hg : g ∈ reversedBy h) :
    f * h ∈ reversers (f * g) := by
  rw [mem_reversedBy_iff] at hf hg
  rw [mem_reversers_iff]
  calc
    (f * h) * (f * g) * (f * h)⁻¹
        = f * (h * f * h⁻¹) * (h * g * h⁻¹) * f⁻¹ := by simp [mul_inv_rev, mul_assoc]
    _ = (f * g)⁻¹ := by rw [hf, hg]; simp [mul_inv_rev]

/-- Any product of two elements reversed by the same `h : G` is reversible. -/
theorem isReversible_mul_of_mem_reversedBy {h f g : G}
    (hf : f ∈ reversedBy h) (hg : g ∈ reversedBy h) : IsReversible (f * g) :=
  ⟨h * g, mul_mem_reversers_mul hf hg⟩

/-- Any product of two elements of order dividing `2` is reversible (reversed by the second
factor). -/
theorem isReversible_mul_of_sq_eq_one {f g : G} (hf : f ^ 2 = 1) (hg : g ^ 2 = 1) :
    IsReversible (f * g) :=
  ⟨1 * g, mul_mem_reversers_mul (reversedBy_one_mem_iff.mpr hf) (reversedBy_one_mem_iff.mpr hg)⟩

end ReversibleBasic

section ReversibleAmbient

/-- `1` belongs to `PaperLib.Group.reversibleSet G`. -/
theorem one_mem_reversibleSet (G : Type*) [_root_.Group G] : (1 : G) ∈ reversibleSet G :=
  isReversible_one

/-- The reversible locus `PaperLib.Group.reversibleSet G` is the union of all reversed twisted
subgroups `PaperLib.Group.reversedBy h`. -/
theorem reversibleSet_eq_iUnion_reversedBy (G : Type*) [_root_.Group G] :
    reversibleSet G = ⋃ h : G, (reversedBy h : Set G) := by
  ext g
  simp [IsReversible]

end ReversibleAmbient

end Group

/-! ### 3. Extended Centralizers and Coset Descriptions of Reversers -/

namespace Subgroup

section ExtendedCentralizer

open _root_.Subgroup (centralizer coe_map mem_centralizer_singleton_iff mem_map mem_subgroupOf)

variable {G : Type*} [_root_.Group G]

/-- The *extended centralizer* of `g : G`, consisting of all `h : G` that either centralize or
reverse `g`: `{h | h⁻¹ * g * h = g ∨ h⁻¹ * g * h = g⁻¹}`. -/
@[expose]
def extendedCentralizer (g : G) : _root_.Subgroup G where
  carrier := {h | h⁻¹ * g * h = g ∨ h⁻¹ * g * h = g⁻¹}
  one_mem' := Or.inl (by simp)
  mul_mem' {a b} ha hb := by
    have hconj : (a * b)⁻¹ * g * (a * b) = b⁻¹ * (a⁻¹ * g * a) * b := by
      simp [mul_inv_rev, mul_assoc]
    have hinv : b⁻¹ * g⁻¹ * b = (b⁻¹ * g * b)⁻¹ := by simp [mul_assoc]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (by rw [hconj, ha, hb])
    · exact Or.inr (by rw [hconj, ha, hb])
    · exact Or.inr (by rw [hconj, ha, hinv, hb])
    · exact Or.inl (by rw [hconj, ha, hinv, hb, inv_inv])
  inv_mem' {a} ha := by
    change (a⁻¹)⁻¹ * g * a⁻¹ = g ∨ (a⁻¹)⁻¹ * g * a⁻¹ = g⁻¹
    rw [inv_inv]
    rcases ha with ha | ha
    · exact Or.inl (by simpa [mul_assoc] using (congrArg (fun u ↦ a * u * a⁻¹) ha).symm)
    · have h2 : a * g⁻¹ * a⁻¹ = g := by
        simpa [mul_assoc] using (congrArg (fun u ↦ a * u * a⁻¹) ha).symm
      exact Or.inr (by simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv h2)

/-- Membership in `PaperLib.Subgroup.extendedCentralizer g` means
`h⁻¹ * g * h = g ∨ h⁻¹ * g * h = g⁻¹`. -/
@[simp, grind =]
theorem mem_extendedCentralizer_iff {g h : G} :
    h ∈ extendedCentralizer g ↔ h⁻¹ * g * h = g ∨ h⁻¹ * g * h = g⁻¹ := Iff.rfl

private theorem mem_centralizer_singleton_inv_conj_iff {g h : G} :
    h ∈ centralizer {g} ↔ h⁻¹ * g * h = g := by
  rw [mem_centralizer_singleton_iff]
  refine ⟨fun hyp ↦ ?_, fun hyp ↦ ?_⟩
  · calc h⁻¹ * g * h = h⁻¹ * (h * g) := by rw [mul_assoc, hyp]
      _ = g := by simp
  · calc h * g = h * (h⁻¹ * g * h) := by rw [hyp]
      _ = g * h := by simp [mul_assoc]

/-- The carrier of `PaperLib.Subgroup.extendedCentralizer g` is the union of the centralizer of `g`
and the reverser set `PaperLib.Group.reversers g`. -/
theorem extendedCentralizer_coe_eq_centralizer_union_reversers (g : G) :
    (extendedCentralizer g : Set G) = (centralizer {g} : Set G) ∪ Group.reversers g := by
  ext h
  simp only [SetLike.mem_coe, mem_extendedCentralizer_iff, Set.mem_union,
    mem_centralizer_singleton_inv_conj_iff, Group.mem_reversers_inv_conj_iff]

/-- The centralizer `centralizer {g}` is contained in `extendedCentralizer g`. -/
theorem centralizer_le_extendedCentralizer (g : G) : centralizer {g} ≤ extendedCentralizer g :=
  fun _ hh ↦ Or.inl (mem_centralizer_singleton_inv_conj_iff.mp hh)

/-- If `g` is not reversible, its extended centralizer collapses to `centralizer {g}`. -/
theorem extendedCentralizer_eq_centralizer_of_not_isReversible {g : G}
    (hg : ¬ Group.IsReversible g) : extendedCentralizer g = centralizer {g} := by
  refine SetLike.coe_injective ?_
  rw [extendedCentralizer_coe_eq_centralizer_union_reversers]
  have hempty : Group.reversers g = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun h hh ↦ hg ⟨h, hh⟩
  rw [hempty, Set.union_empty]

/-- If `g ^ 2 = 1`, then `extendedCentralizer g = centralizer {g}`. -/
theorem extendedCentralizer_eq_centralizer_of_sq_eq_one {g : G} (hg : g ^ 2 = 1) :
    extendedCentralizer g = centralizer {g} := by
  ext h
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right (sq g ▸ hg)
  simp [mem_extendedCentralizer_iff, mem_centralizer_singleton_inv_conj_iff, hgi]

/-- The centralizer of `{g⁻¹}` equals the centralizer of `{g}`. -/
@[simp]
theorem centralizer_singleton_inv (g : G) : centralizer {g⁻¹} = centralizer {g} := by
  ext h
  simp only [mem_centralizer_singleton_iff]
  refine ⟨fun hyp ↦ ?_, fun hyp ↦ ?_⟩
  · calc h * g = g * (g⁻¹ * h) * g := by simp
      _ = g * (h * g⁻¹) * g := by rw [hyp]
      _ = g * h := by simp [mul_assoc]
  · calc h * g⁻¹ = g⁻¹ * (g * h) * g⁻¹ := by simp
      _ = g⁻¹ * (h * g) * g⁻¹ := by rw [hyp]
      _ = g⁻¹ * h := by simp [mul_assoc]

/-- The extended centralizer of `g⁻¹` equals the extended centralizer of `g`. -/
@[simp]
theorem extendedCentralizer_inv (g : G) : extendedCentralizer g⁻¹ = extendedCentralizer g := by
  apply SetLike.coe_injective
  simp only [extendedCentralizer_coe_eq_centralizer_union_reversers, centralizer_singleton_inv,
    Group.reversers_inv]

/-- Conjugation formula for singleton centralizers:
`centralizer {a * g * a⁻¹} = (centralizer {g}).map (MulAut.conj a).toMonoidHom`. -/
theorem centralizer_singleton_conj (a g : G) :
    centralizer {a * g * a⁻¹} = (centralizer {g}).map (MulAut.conj a).toMonoidHom := by
  ext h
  simp only [mem_centralizer_singleton_iff, mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hh
    refine ⟨a⁻¹ * h * a, ?_, by simp [mul_assoc]⟩
    calc (a⁻¹ * h * a) * g = a⁻¹ * (h * (a * g * a⁻¹)) * a := by simp [mul_assoc]
      _ = a⁻¹ * ((a * g * a⁻¹) * h) * a := by rw [hh]
      _ = g * (a⁻¹ * h * a) := by simp [mul_assoc]
  · rintro ⟨x, hx, rfl⟩
    calc (a * x * a⁻¹) * (a * g * a⁻¹) = a * (x * g) * a⁻¹ := by simp [mul_assoc]
      _ = a * (g * x) * a⁻¹ := by rw [hx]
      _ = (a * g * a⁻¹) * (a * x * a⁻¹) := by simp [mul_assoc]

/-- Conjugation formula for extended centralizers:
`extendedCentralizer (a * g * a⁻¹) = (extendedCentralizer g).map (MulAut.conj a).toMonoidHom`. -/
theorem extendedCentralizer_conj (a g : G) :
    extendedCentralizer (a * g * a⁻¹) =
      (extendedCentralizer g).map (MulAut.conj a).toMonoidHom := by
  apply SetLike.coe_injective
  simp only [extendedCentralizer_coe_eq_centralizer_union_reversers, coe_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, centralizer_singleton_conj, Group.reversers_conj]
  exact (Set.image_union _ _ _).symm

/-- `centralizer {g}` is always a normal subgroup of `extendedCentralizer g`. -/
instance normal_centralizer_subgroupOf_extendedCentralizer (g : G) :
    ((centralizer {g}).subgroupOf (extendedCentralizer g)).Normal where
  conj_mem x hx h := by
    have hxi : (x : G) * g⁻¹ = g⁻¹ * (x : G) :=
      mem_centralizer_singleton_iff.mp (centralizer_singleton_inv g ▸ hx)
    rw [mem_subgroupOf, mem_centralizer_singleton_iff] at hx ⊢
    change ((h : G) * (x : G) * (h : G)⁻¹) * g = g * ((h : G) * (x : G) * (h : G)⁻¹)
    rcases mem_extendedCentralizer_iff.mp h.2 with hh | hh
    · calc ((h : G) * (x : G) * (h : G)⁻¹) * g
          = (h : G) * ((x : G) * ((h : G)⁻¹ * g * (h : G))) * (h : G)⁻¹ := by simp [mul_assoc]
        _ = (h : G) * (((h : G)⁻¹ * g * (h : G)) * (x : G)) * (h : G)⁻¹ := by rw [hh, hx]
        _ = g * ((h : G) * (x : G) * (h : G)⁻¹) := by simp [mul_assoc]
    · calc ((h : G) * (x : G) * (h : G)⁻¹) * g
          = (h : G) * ((x : G) * ((h : G)⁻¹ * g * (h : G))) * (h : G)⁻¹ := by simp [mul_assoc]
        _ = (h : G) * (((h : G)⁻¹ * g * (h : G)) * (x : G)) * (h : G)⁻¹ := by rw [hh, hxi]
        _ = g * ((h : G) * (x : G) * (h : G)⁻¹) := by simp [mul_assoc]

/-- Complete characterization of when `extendedCentralizer g = centralizer {g}`:
this happens iff `g` is not reversible or `g ^ 2 = 1`. -/
theorem extendedCentralizer_eq_centralizer_iff {g : G} :
    extendedCentralizer g = centralizer {g} ↔ ¬ Group.IsReversible g ∨ g ^ 2 = 1 := by
  constructor
  · intro heq
    by_cases hrev : Group.IsReversible g
    · right
      obtain ⟨h, hh⟩ := hrev
      have hc : h ∈ centralizer {g} := heq ▸ Or.inr (Group.mem_reversers_inv_conj_iff.mp hh)
      rw [mem_centralizer_singleton_iff] at hc
      have hcg : h * g * h⁻¹ = g := by rw [hc, mul_inv_cancel_right]
      simpa [sq, ← eq_inv_iff_mul_eq_one] using hcg.symm.trans hh
    · exact Or.inl hrev
  · rintro (h | h)
    · exact extendedCentralizer_eq_centralizer_of_not_isReversible h
    · exact extendedCentralizer_eq_centralizer_of_sq_eq_one h

end ExtendedCentralizer

end Subgroup

namespace Group

section ReverserCosets

open scoped Pointwise

variable {G : Type*} [_root_.Group G]

/-- O'Farrell--Short coset theorem (left form): if `h ∈ PaperLib.Group.reversers g`, then
`PaperLib.Group.reversers g = (fun c ↦ h * c) '' (Subgroup.centralizer {g} : Set G)`. -/
theorem reversers_eq_image_mul_left_centralizer {g h : G} (hh : h ∈ reversers g) :
    reversers g = (fun c ↦ h * c) '' (_root_.Subgroup.centralizer {g} : Set G) := by
  have hh' : h⁻¹ * g * h = g⁻¹ := mem_reversers_inv_conj_iff.mp hh
  ext k
  simp only [mem_reversers_iff, Set.mem_image, SetLike.mem_coe,
    _root_.Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hk
    refine ⟨h⁻¹ * k, ?_, by simp⟩
    have hconj : (h⁻¹ * k) * g * (h⁻¹ * k)⁻¹ = g := by
      calc (h⁻¹ * k) * g * (h⁻¹ * k)⁻¹
          = h⁻¹ * (k * g * k⁻¹) * h := by simp [mul_inv_rev, mul_assoc]
        _ = (h⁻¹ * g * h)⁻¹ := by rw [hk]; simp [mul_assoc]
        _ = g := by rw [hh', inv_inv]
    exact eq_mul_of_mul_inv_eq hconj
  · rintro ⟨c, hc, rfl⟩
    have hcg : c * g * c⁻¹ = g := by rw [hc, mul_inv_cancel_right]
    calc (h * c) * g * (h * c)⁻¹ = h * (c * g * c⁻¹) * h⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = g⁻¹ := by rw [hcg]; exact hh

/-- O'Farrell--Short coset theorem (right form): if `h ∈ PaperLib.Group.reversers g`, then
`PaperLib.Group.reversers g = (fun c ↦ c * h) '' (Subgroup.centralizer {g} : Set G)`. -/
theorem reversers_eq_image_mul_right_centralizer {g h : G} (hh : h ∈ reversers g) :
    reversers g = (fun c ↦ c * h) '' (_root_.Subgroup.centralizer {g} : Set G) := by
  have hh' : h⁻¹ * g * h = g⁻¹ := mem_reversers_inv_conj_iff.mp hh
  ext k
  simp only [mem_reversers_iff, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hk
    refine ⟨k * h⁻¹, ?_, by simp⟩
    have hconj : (k * h⁻¹) * g⁻¹ * (k * h⁻¹)⁻¹ = g⁻¹ := by
      calc (k * h⁻¹) * g⁻¹ * (k * h⁻¹)⁻¹
          = k * (h⁻¹ * g * h)⁻¹ * k⁻¹ := by simp [mul_inv_rev, mul_assoc]
        _ = k * g * k⁻¹ := by rw [hh', inv_inv]
        _ = g⁻¹ := hk
    have hcg : (k * h⁻¹) * g * (k * h⁻¹)⁻¹ = g := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hconj
    exact _root_.Subgroup.mem_centralizer_singleton_iff.mpr (eq_mul_of_mul_inv_eq hcg)
  · rintro ⟨c, hc, rfl⟩
    have hci : c * g⁻¹ * c⁻¹ = g⁻¹ := by
      have hc' : c * g⁻¹ = g⁻¹ * c :=
        _root_.Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.centralizer_singleton_inv g ▸ hc)
      rw [hc', mul_inv_cancel_right]
    calc (c * h) * g * (c * h)⁻¹ = c * (h * g * h⁻¹) * c⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = g⁻¹ := by rw [hh]; exact hci

/-- Left-coset form of `PaperLib.Group.reversers_eq_image_mul_left_centralizer`:
`PaperLib.Group.reversers g = h • (Subgroup.centralizer {g} : Set G)`. -/
theorem reversers_eq_leftCoset_centralizer {g h : G} (hh : h ∈ reversers g) :
    reversers g = h • (_root_.Subgroup.centralizer {g} : Set G) :=
  reversers_eq_image_mul_left_centralizer hh

/-- Right-coset form of `PaperLib.Group.reversers_eq_image_mul_right_centralizer`:
`PaperLib.Group.reversers g = MulOpposite.op h • (Subgroup.centralizer {g} : Set G)`. -/
theorem reversers_eq_rightCoset_centralizer {g h : G} (hh : h ∈ reversers g) :
    reversers g = MulOpposite.op h • (_root_.Subgroup.centralizer {g} : Set G) :=
  reversers_eq_image_mul_right_centralizer hh

/-- The reverser set `PaperLib.Group.reversers g` is empty iff `g` is not reversible. -/
theorem reversers_eq_empty_iff {g : G} : reversers g = ∅ ↔ ¬ IsReversible g := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp [IsReversible]

/-- If `g ^ 2 = 1`, then the reverser set of `g` coincides with `Subgroup.centralizer {g}`. -/
theorem reversers_eq_centralizer_of_sq_eq_one {g : G} (hg : g ^ 2 = 1) :
    reversers g = (_root_.Subgroup.centralizer {g} : Set G) := by
  have h1 : (1 : G) ∈ reversers g := one_mem_reversers_iff_sq_eq_one.mpr hg
  simpa using reversers_eq_image_mul_left_centralizer h1

/-- `PaperLib.Group.reversers g` equals `(Subgroup.centralizer {g} : Set G)` iff `g ^ 2 = 1`. -/
theorem reversers_eq_centralizer_iff_sq_eq_one {g : G} :
    reversers g = (_root_.Subgroup.centralizer {g} : Set G) ↔ g ^ 2 = 1 := by
  refine ⟨fun h ↦ one_mem_reversers_iff_sq_eq_one.mp ?_, reversers_eq_centralizer_of_sq_eq_one⟩
  rw [h]
  exact _root_.Subgroup.one_mem _

/-- When `g ^ 2 ≠ 1`, the centralizer `Subgroup.centralizer {g}` and `PaperLib.Group.reversers g`
are disjoint. -/
theorem disjoint_centralizer_reversers_of_sq_ne_one {g : G} (hg : g ^ 2 ≠ 1) :
    Disjoint (_root_.Subgroup.centralizer {g} : Set G) (reversers g) := by
  rw [Set.disjoint_left]
  intro h hc hr
  rw [SetLike.mem_coe, _root_.Subgroup.mem_centralizer_singleton_iff] at hc
  rw [mem_reversers_iff] at hr
  have hcg : h * g * h⁻¹ = g := by rw [hc, mul_inv_cancel_right]
  exact hg (by simpa [sq, ← eq_inv_iff_mul_eq_one] using hcg.symm.trans hr)

end ReverserCosets

end Group

namespace Subgroup

section ExtendedCentralizerIndex

open _root_.Subgroup (card_top centralizer index_ker mem_subgroupOf relIndex)

/-- When `g` is reversible and `g ^ 2 ≠ 1`, the centralizer `centralizer {g}` has index `2` inside
`extendedCentralizer g`. -/
theorem relIndex_centralizer_extendedCentralizer {G : Type*} [_root_.Group G] {g : G}
    (hrev : Group.IsReversible g) (hsq : g ^ 2 ≠ 1) :
    (centralizer {g}).relIndex (extendedCentralizer g) = 2 := by
  classical
  have hdisj : Disjoint (centralizer {g} : Set G) (Group.reversers g) :=
    Group.disjoint_centralizer_reversers_of_sq_ne_one hsq
  have mem_ext_cases : ∀ h : extendedCentralizer g,
      (h : G) ∈ centralizer {g} ∨ (h : G) ∈ Group.reversers g := by
    intro h
    have hh : (h : G) ∈ (extendedCentralizer g : Set G) := h.2
    rwa [extendedCentralizer_coe_eq_centralizer_union_reversers] at hh
  let φ : extendedCentralizer g →* Multiplicative (ZMod 2) :=
    { toFun := fun h ↦ if (h : G) ∈ centralizer {g} then 1 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rcases mem_ext_cases a with ha | ha <;> rcases mem_ext_cases b with hb | hb
        · have hab : (a * b : G) ∈ centralizer {g} := (centralizer {g}).mul_mem ha hb
          simp [ha, hb, hab]
        · have hnotb : (b : G) ∉ centralizer {g} := Set.disjoint_right.mp hdisj hb
          have hab_rev : (a * b : G) ∈ Group.reversers g := by
            rw [Group.reversers_eq_image_mul_right_centralizer hb]
            exact ⟨a, ha, rfl⟩
          have hab_not : (a * b : G) ∉ centralizer {g} := Set.disjoint_right.mp hdisj hab_rev
          simp [ha, hnotb, hab_not]
        · have hnota : (a : G) ∉ centralizer {g} := Set.disjoint_right.mp hdisj ha
          have hab_rev : (a * b : G) ∈ Group.reversers g := by
            rw [Group.reversers_eq_image_mul_left_centralizer ha]
            exact ⟨b, hb, rfl⟩
          have hab_not : (a * b : G) ∉ centralizer {g} := Set.disjoint_right.mp hdisj hab_rev
          simp [hnota, hb, hab_not]
        · have hnota : (a : G) ∉ centralizer {g} := Set.disjoint_right.mp hdisj ha
          have hnotb : (b : G) ∉ centralizer {g} := Set.disjoint_right.mp hdisj hb
          have hab_cent : (a * b : G) ∈ centralizer {g} := by
            have ha' := Group.mem_reversers_inv_conj_iff.mp ha
            have hb' := Group.mem_reversers_inv_conj_iff.mp hb
            rw [mem_centralizer_singleton_inv_conj_iff]
            calc ((a : G) * (b : G))⁻¹ * g * ((a : G) * (b : G))
                = (b : G)⁻¹ * ((a : G)⁻¹ * g * (a : G)) * (b : G) := by
                  simp [mul_inv_rev, mul_assoc]
              _ = ((b : G)⁻¹ * g * (b : G))⁻¹ := by rw [ha']; simp [mul_assoc]
              _ = g := by rw [hb', inv_inv]
          have heq : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
            by decide
          simp [hnota, hnotb, hab_cent, heq] }
  have hker : φ.ker = (centralizer {g}).subgroupOf (extendedCentralizer g) := by
    ext h
    simp only [MonoidHom.mem_ker, mem_subgroupOf, φ, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with hc
    · exact iff_of_true rfl hc
    · refine iff_of_false (by decide) hc
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using Multiplicative.rec with | _ y =>
    fin_cases y
    · exact ⟨1, by simp [φ]; rfl⟩
    · obtain ⟨h, hh⟩ := hrev
      have hmem : h ∈ extendedCentralizer g := Or.inr (Group.mem_reversers_inv_conj_iff.mp hh)
      have hnot : h ∉ centralizer {g} := Set.disjoint_right.mp hdisj hh
      exact ⟨⟨h, hmem⟩, by simp [φ, hnot]; rfl⟩
  rw [relIndex, ← hker, index_ker, MonoidHom.range_eq_top.mpr hsurj, card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end ExtendedCentralizerIndex

end Subgroup

/-! ### 4. Non-Abelian Centralizer and Dihedral Witnesses -/

namespace Subgroup

section CentralizerOneWitness

open _root_.Subgroup (centralizer mem_centralizer_singleton_iff)

/-- The centralizer of the identity element `{1}` is the entire group `⊤`. -/
@[simp]
theorem centralizer_singleton_one (G : Type*) [_root_.Group G] : centralizer {(1 : G)} = ⊤ := by
  ext h
  simp [mem_centralizer_singleton_iff]

/-- In any non-abelian group `G`, the centralizer `centralizer {(1 : G)}` is non-abelian. -/
theorem not_isMulCommutative_centralizer_one {G : Type*} [_root_.Group G]
    (hG : ¬ IsMulCommutative G) : ¬ IsMulCommutative (centralizer {(1 : G)}) := by
  intro hcomm
  rw [centralizer_singleton_one] at hcomm
  refine hG ⟨⟨fun a b ↦ ?_⟩⟩
  exact congrArg Subtype.val
    (hcomm.is_comm.comm (⟨a, trivial⟩ : (⊤ : _root_.Subgroup G)) ⟨b, trivial⟩)

end CentralizerOneWitness

end Subgroup

namespace DihedralGroup

section DihedralWitnesses

open _root_.DihedralGroup

/-- For every `n : ℕ`, the half-turn rotation `r (n : ZMod (2 * n))` lies in the center of
`DihedralGroup (2 * n)`. -/
theorem r_mem_center_two_mul (n : ℕ) :
    r (n : ZMod (2 * n)) ∈ _root_.Subgroup.center (_root_.DihedralGroup (2 * n)) := by
  rw [_root_.Subgroup.mem_center_iff]
  have hnn : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hneg : -(n : ZMod (2 * n)) = (n : ZMod (2 * n)) := neg_eq_iff_add_eq_zero.mpr hnn
  rintro (j | j)
  · simp [add_comm]
  · simp [sub_eq_add_neg, hneg]

/-- For every `n : ℕ`, the centralizer of `{r (n : ZMod (2 * n))}` in `DihedralGroup (2 * n)`
is the whole group `⊤`. -/
theorem centralizer_r_two_mul (n : ℕ) :
    _root_.Subgroup.centralizer {(r (n : ZMod (2 * n)) : _root_.DihedralGroup (2 * n))} = ⊤ :=
  _root_.Subgroup.centralizer_eq_top_iff_subset.mpr
    (Set.singleton_subset_iff.mpr (r_mem_center_two_mul n))

/-- For `2 ≤ n`, the half-turn rotation `r (n : ZMod (2 * n))` in `DihedralGroup (2 * n)` is a
central element whose centralizer `Subgroup.centralizer {r n}` is non-abelian. -/
theorem not_isMulCommutative_centralizer_r {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsMulCommutative
      (_root_.Subgroup.centralizer {(r (n : ZMod (2 * n)) : _root_.DihedralGroup (2 * n))}) := by
  intro hcomm
  rw [centralizer_r_two_mul] at hcomm
  have hG : IsMulCommutative (_root_.DihedralGroup (2 * n)) :=
    ⟨⟨fun a b ↦ congrArg Subtype.val (hcomm.is_comm.comm ⟨a, trivial⟩ ⟨b, trivial⟩)⟩⟩
  exact not_commutative (by omega) (by omega) hG

/-- The twisted subgroup of `DihedralGroup n` formed by `1` together with all reflections
`sr i`. -/
@[expose]
def reflectionsTwistedSubgroup (n : ℕ) : TwistedSubgroup (_root_.DihedralGroup n) where
  carrier := {g | g = 1 ∨ ∃ i : ZMod n, g = sr i}
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Or.inl inv_one
    · exact Or.inr ⟨i, inv_sr i⟩
  twisted_mem' := by
    rintro _ _ (rfl | ⟨i, rfl⟩) (rfl | ⟨j, rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨j, by simp⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨2 * i - j, by simp; ring⟩

/-- Membership characterization for `PaperLib.DihedralGroup.reflectionsTwistedSubgroup`. -/
@[grind =]
theorem mem_reflectionsTwistedSubgroup_iff {n : ℕ} {g : _root_.DihedralGroup n} :
    g ∈ reflectionsTwistedSubgroup n ↔ g = 1 ∨ ∃ i : ZMod n, g = sr i := Iff.rfl

/-- For `n ≠ 1`, `PaperLib.DihedralGroup.reflectionsTwistedSubgroup n` is not closed under
multiplication: `sr 0 * sr 1 = r 1 ∉ reflectionsTwistedSubgroup n`. -/
theorem reflectionsTwistedSubgroup_not_mul_closed {n : ℕ} (hn : n ≠ 1) :
    ∃ x ∈ reflectionsTwistedSubgroup n, ∃ y ∈ reflectionsTwistedSubgroup n,
      x * y ∉ reflectionsTwistedSubgroup n := by
  refine ⟨sr 0, Or.inr ⟨0, rfl⟩, sr 1, Or.inr ⟨1, rfl⟩, ?_⟩
  rw [sr_mul_sr, sub_zero, mem_reflectionsTwistedSubgroup_iff]
  rintro (h1 | ⟨i, hi⟩)
  · rw [one_def, r.injEq] at h1
    have hmod : (1 : ZMod n) = 0 := h1
    rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff, Nat.dvd_one] at hmod
    exact hn hmod
  · simp at hi

/-- For `n ≠ 1`, `PaperLib.DihedralGroup.reflectionsTwistedSubgroup n` is a twisted subgroup that
is not induced by any `Subgroup (DihedralGroup n)`. -/
theorem reflectionsTwistedSubgroup_not_mem_range_toTwistedSubgroup {n : ℕ} (hn : n ≠ 1) :
    reflectionsTwistedSubgroup n ∉
      Set.range (Subgroup.toTwistedSubgroup :
        _root_.Subgroup (_root_.DihedralGroup n) → TwistedSubgroup (_root_.DihedralGroup n)) := by
  rw [TwistedSubgroup.mem_range_toTwistedSubgroup_iff]
  push Not
  obtain ⟨x, hx, y, hy, hxy⟩ := reflectionsTwistedSubgroup_not_mul_closed hn
  exact ⟨x, y, hx, hy, hxy⟩

/-- Every reflection `sr j` reverses every rotation `r i` in `DihedralGroup n`. -/
theorem sr_mem_reversers_r {n : ℕ} (i j : ZMod n) : sr j ∈ Group.reversers (r i) := by
  rw [Group.mem_reversers_iff, inv_sr, sr_mul_r, sr_mul_sr, inv_r]
  exact congrArg r (by ring)

/-- Every element of `DihedralGroup n` is reversible. -/
theorem isReversible (n : ℕ) (g : _root_.DihedralGroup n) : Group.IsReversible g := by
  rcases g with i | i
  · exact ⟨sr 0, sr_mem_reversers_r i 0⟩
  · exact Group.isReversible_of_sq_eq_one (by rw [sq, sr_mul_self])

/-- Every rotation belongs to the twisted subgroup `PaperLib.Group.reversedBy (sr 0)`. -/
theorem r_mem_reversedBy_sr_zero {n : ℕ} (i : ZMod n) :
    r i ∈ Group.reversedBy (sr (0 : ZMod n)) :=
  sr_mem_reversers_r i 0

/-- For `n ≠ 1` and `n ≠ 2`, `PaperLib.Group.reversedBy (sr 0)` is a genuine twisted subgroup of
`DihedralGroup n` that is not closed under multiplication (`sr 0 * r 1 = sr 1 ∉ reversedBy (sr 0)`).
-/
theorem reversedBy_sr_zero_not_mul_closed {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    ∃ x ∈ Group.reversedBy (sr (0 : ZMod n)), ∃ y ∈ Group.reversedBy (sr (0 : ZMod n)),
      x * y ∉ Group.reversedBy (sr (0 : ZMod n)) := by
  refine ⟨sr 0, ?_, r 1, r_mem_reversedBy_sr_zero 1, ?_⟩
  · simp [Group.mem_reversedBy_iff]
  · rw [sr_mul_r, zero_add, Group.mem_reversedBy_iff, inv_sr, sr_mul_sr, r_mul_sr, inv_sr,
      sr.injEq, sub_zero, zero_sub, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
    intro h2
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two] at h2
    rcases h2 with rfl | rfl
    · exact hn1 rfl
    · exact hn2 rfl

/-- For `n ≠ 1` and `n ≠ 2`, the centralizer of `r 1` is strictly contained in the extended
centralizer `PaperLib.Subgroup.extendedCentralizer (r 1) = ⊤` in `DihedralGroup n`. -/
theorem centralizer_r_one_lt_extendedCentralizer {n : ℕ} (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    _root_.Subgroup.centralizer {(r (1 : ZMod n) : _root_.DihedralGroup n)} <
      Subgroup.extendedCentralizer (r (1 : ZMod n)) := by
  have hext : Subgroup.extendedCentralizer (r (1 : ZMod n)) = ⊤ := by
    rw [_root_.Subgroup.eq_top_iff']
    rintro (i | i)
    · exact Subgroup.centralizer_le_extendedCentralizer _
        (_root_.Subgroup.mem_centralizer_singleton_iff.mpr
          ((commute_iff_eq _ _).mpr (by simp [add_comm])))
    · exact Or.inr (Group.mem_reversers_inv_conj_iff.mp (sr_mem_reversers_r 1 i))
  rw [hext]
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hmem : sr 0 ∈ _root_.Subgroup.centralizer {(r (1 : ZMod n) : _root_.DihedralGroup n)} := by
    rw [htop]
    trivial
  rw [_root_.Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, sr_mul_r, r_mul_sr, zero_add,
    zero_sub, sr.injEq, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at hmem
  rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two] at hmem
  rcases hmem with rfl | rfl
  · exact hn1 rfl
  · exact hn2 rfl

end DihedralWitnesses

end DihedralGroup

namespace ZMod

/-- Non-reversible witness: in the cyclic group `Multiplicative (ZMod 3)`, the generator
`Multiplicative.ofAdd (1 : ZMod 3)` is not reversible, so its reverser set is empty and its
extended centralizer equals its centralizer. -/
theorem not_isReversible_ofAdd_one_three :
    ¬ Group.IsReversible (Multiplicative.ofAdd (1 : _root_.ZMod 3)) := by
  rw [Group.isReversible_iff_sq_eq_one_of_isMulCommutative]
  decide

end ZMod

end PaperLib
