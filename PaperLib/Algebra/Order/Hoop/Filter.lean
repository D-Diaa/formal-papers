module

public import PaperLib.Algebra.Order.Hoop.Defs

/-!
# Multiplicative Filters, Congruences, Quotient Hoops, Filter Homomorphisms, and Nuclei

This module develops multiplicative filters, congruences, quotient hoops, homomorphism kernels,
filter homomorphisms, the First Isomorphism Theorem, and nuclei for Bosbach–Büchi–Owens hoops
(`PaperLib.Hoop`), covering subhoop and complete lattice structures on `PaperLib.Hoop.Filter A`,
the lattice isomorphism `Filter A ≃o Congruence A`, factor hoops `A / F` with binary join
preservation, filter homomorphisms and `A / Ker(f) ≃ₕ Set.range f`, and nucleus images `γ.Image`.

## Main definitions

- `PaperLib.Hoop.IsFilter`, `PaperLib.Hoop.Filter`, `PaperLib.Hoop.Filter.instHoop`,
  `PaperLib.Hoop.Filter.subtype`, `PaperLib.Hoop.Filter.instCompleteLattice`,
  `PaperLib.Hoop.Filter.principal`, `PaperLib.Hoop.Filter.comap`.
- `PaperLib.Hoop.Congruence`, `PaperLib.Hoop.Congruence.instCompleteLattice`,
  `PaperLib.Hoop.Congruence.oneFilter`, `PaperLib.Hoop.Filter.congruence`,
  `PaperLib.Hoop.Filter.equivCongruence`.
- `PaperLib.Hoop.Filter.Quotient`, `PaperLib.Hoop.Filter.mkQuot`,
  `PaperLib.Hoop.Filter.Quotient.lift`, `PaperLib.Hoop.Filter.quotientBotEquiv`,
  `PaperLib.Hoop.Filter.Quotient.classOf`.
- `PaperLib.HoopHom.ker`, `PaperLib.HoopHom.instHoopRange`,
  `PaperLib.HoopHom.quotientKerEquivRange`, `PaperLib.HoopHom.IsFilterHom`,
  `PaperLib.HoopHom.IsFilterHom.filter`, `PaperLib.HoopHom.quotientKerEquivFilter`.
- `PaperLib.Hoop.Nucleus`, `PaperLib.Hoop.Nucleus.Image`, `PaperLib.Hoop.Nucleus.Image.instHoop`.

## Main results

- `PaperLib.Hoop.Filter.oneFilter_congruence`, `PaperLib.Hoop.Filter.congruence_oneFilter`,
  `PaperLib.Hoop.Filter.isLUB_mkQuot`, `PaperLib.Hoop.Filter.Quotient.sup_mem_classOf_of_isLUB`.
- `PaperLib.HoopHom.injective_iff_ker_eq_bot`, `PaperLib.HoopHom.isFilterHom_of_surjective`,
  `PaperLib.Hoop.Nucleus.apply_imp_eq`, `PaperLib.Hoop.Nucleus.apply_imp_apply`.

## References

- W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis 43 (2000),
  233–257, DOI `10.1007/s000120050156`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Elsevier, Amsterdam, 2007, DOI `10.1016/s0049-237x(07)x8002-9`.
-/

public section

namespace PaperLib

namespace Hoop
open scoped Hoop

/-! ### Multiplicative Filters (`Hoop.IsFilter` and `Hoop.Filter`) -/

section IsFilter
variable {A : Type*} [Hoop A]
/-- A subset `F ⊆ A` of a hoop `A` is a *multiplicative filter* if it is nonempty, upward-closed
with respect to `≤`, and closed under multiplication `*`. -/
@[expose] def IsFilter (F : Set A) : Prop :=
  F.Nonempty ∧ (∀ ⦃x y : A⦄, x ∈ F → x ≤ y → y ∈ F) ∧ (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x * y ∈ F)

/-- Definitional expansion of `Hoop.IsFilter`. -/
theorem isFilter_def (F : Set A) :
    IsFilter F = (F.Nonempty ∧ (∀ ⦃x y : A⦄, x ∈ F → x ≤ y → y ∈ F) ∧
      (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x * y ∈ F)) := rfl

@[grind =] theorem isFilter_iff {F : Set A} :
    IsFilter F ↔ F.Nonempty ∧ (∀ ⦃x y : A⦄, x ∈ F → x ≤ y → y ∈ F) ∧
      (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x * y ∈ F) := Iff.rfl

/-- Characterization of `Hoop.IsFilter` replacing nonemptiness by `1 ∈ F`. -/
theorem isFilter_iff_one_mem {F : Set A} :
    IsFilter F ↔ (1 : A) ∈ F ∧ (∀ ⦃x y : A⦄, x ∈ F → x ≤ y → y ∈ F) ∧
      (∀ ⦃x y : A⦄, x ∈ F → y ∈ F → x * y ∈ F) :=
  ⟨fun ⟨⟨x₀, hx₀⟩, hup, hmul⟩ ↦ ⟨hup hx₀ (le_one x₀), hup, hmul⟩,
   fun ⟨h1, hup, hmul⟩ ↦ ⟨⟨1, h1⟩, hup, hmul⟩⟩
end IsFilter

/-- Bundled multiplicative filter of a hoop `A`: an upward-closed subset containing `1` and closed
under multiplication `*`. -/
structure Filter (A : Type*) [Hoop A] where
  /-- Underlying subset of the filter. -/
  carrier : Set A
  /-- Every filter contains the multiplicative identity `1`. -/
  one_mem' : (1 : A) ∈ carrier
  /-- Upward closure `(F1)`: `x ∈ F` and `x ≤ y` imply `y ∈ F`. -/
  mem_of_le' : ∀ {x y : A}, x ∈ carrier → x ≤ y → y ∈ carrier
  /-- Multiplicative closure `(F2)`: `x ∈ F` and `y ∈ F` imply `x * y ∈ carrier`. -/
  mul_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace Filter
section Basic
variable {A : Type*} [Hoop A]

/-- `SetLike` coercion from `Filter A` to `Set A`. -/
instance instSetLike : SetLike (Filter A) A where
  coe := carrier; coe_injective F G h := by cases F; cases G; congr

/-- Partial order on `Filter A` given by set inclusion `⊆`. -/
instance instPartialOrder : PartialOrder (Filter A) := .ofSetLike (Filter A)

/-- Extensionality for hoop filters: two filters are equal iff they contain the same elements. -/
@[ext] theorem ext {F G : Filter A} (h : ∀ x : A, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

/-- Construct a bundled `Filter A` from a subset `s : Set A` satisfying `Hoop.IsFilter s`. -/
@[expose] def ofIsFilter (s : Set A) (hs : IsFilter s) : Filter A where
  carrier := s; one_mem' := (isFilter_iff_one_mem.mp hs).1
  mem_of_le' hx hxy := hs.2.1 hx hxy; mul_mem' hx hy := hs.2.2 hx hy

@[simp] theorem coe_ofIsFilter (s : Set A) (hs : IsFilter s) : (ofIsFilter s hs : Set A) = s := rfl

@[simp, grind =] theorem mem_ofIsFilter {s : Set A} (hs : IsFilter s) {x : A} :
    x ∈ ofIsFilter s hs ↔ x ∈ s := Iff.rfl

/-- Construct a `Filter A` directly from a nonempty subset closed upwards and under `*`. -/
@[expose] def mkOfNonempty (s : Set A) (hne : s.Nonempty) (hup : ∀ {x y : A}, x ∈ s → x ≤ y → y ∈ s)
    (hmul : ∀ {x y : A}, x ∈ s → y ∈ s → x * y ∈ s) : Filter A :=
  ofIsFilter s ⟨hne, fun _ _ hx hxy ↦ hup hx hxy, fun _ _ hx hy ↦ hmul hx hy⟩

@[simp] theorem coe_mkOfNonempty (s : Set A) (hne : s.Nonempty)
    (hup : ∀ {x y : A}, x ∈ s → x ≤ y → y ∈ s) (hmul : ∀ {x y : A}, x ∈ s → y ∈ s → x * y ∈ s) :
    (mkOfNonempty s hne hup hmul : Set A) = s := rfl

@[simp, grind =] theorem mem_mkOfNonempty {s : Set A} (hne : s.Nonempty)
    (hup : ∀ {x y : A}, x ∈ s → x ≤ y → y ∈ s) (hmul : ∀ {x y : A}, x ∈ s → y ∈ s → x * y ∈ s)
    {x : A} : x ∈ mkOfNonempty s hne hup hmul ↔ x ∈ s := Iff.rfl

/-- The carrier set of every bundled `Filter A` satisfies `Hoop.IsFilter`. -/
theorem isFilter_coe (F : Filter A) : IsFilter (F : Set A) :=
  ⟨⟨1, F.one_mem'⟩, fun _ _ hx hxy ↦ F.mem_of_le' hx hxy, fun _ _ hx hy ↦ F.mul_mem' hx hy⟩

@[simp, grind ←] theorem one_mem (F : Filter A) : (1 : A) ∈ F := F.one_mem'

@[simp, grind ←] theorem top_mem (F : Filter A) : (⊤ : A) ∈ F := top_eq_one (A := A) ▸ F.one_mem

/-- Upward closure of a hoop filter: `x ∈ F` and `x ≤ y` imply `y ∈ F`. -/
theorem mem_of_le {F : Filter A} {x y : A} (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F := F.mem_of_le' hx hxy

/-- Multiplicative closure of a hoop filter: `x ∈ F` and `y ∈ F` imply `x * y ∈ F`. -/
theorem mul_mem {F : Filter A} {x y : A} (hx : x ∈ F) (hy : y ∈ F) : x * y ∈ F := F.mul_mem' hx hy

/-- Every hoop filter is closed under binary meets `⊓`. -/
theorem inf_mem {F : Filter A} {x y : A} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.mem_of_le (F.mul_mem hx hy) (mul_le_inf x y)

/-- Weakening into a hoop filter: `y ∈ F` implies `x ⇝ y ∈ F` for every `x : A`. -/
theorem imp_mem {F : Filter A} {x y : A} (hy : y ∈ F) : x ⇝ y ∈ F := F.mem_of_le hy (le_imp x y)

/-- Every hoop filter is closed under natural powers `x ^ n`. -/
theorem pow_mem {F : Filter A} {x : A} (hx : x ∈ F) : ∀ n : ℕ, x ^ n ∈ F
  | 0 => pow_zero x ▸ F.one_mem
  | n + 1 => pow_succ x n ▸ F.mul_mem (pow_mem hx n) hx

@[simp, grind =] theorem mul_mem_iff {F : Filter A} {x y : A} : x * y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_le h (mul_le_left x y), F.mem_of_le h (mul_le_right x y)⟩,
   fun ⟨hx, hy⟩ ↦ F.mul_mem hx hy⟩

@[simp, grind =] theorem inf_mem_iff {F : Filter A} {x y : A} : x ⊓ y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_le h inf_le_left, F.mem_of_le h inf_le_right⟩,
   fun ⟨hx, hy⟩ ↦ F.inf_mem hx hy⟩

/-! ### Subhoop Structure on `F : Filter A` -/

/-- Every filter `F : Filter A` forms a subhoop of `A` under the restricted operations. -/
instance instHoop (F : Filter A) : Hoop F where
  toCommMonoid :=
    { one := ⟨1, F.one_mem⟩, mul x y := ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩
      mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
      one_mul x := Subtype.ext (one_mul x.1), mul_one x := Subtype.ext (mul_one x.1)
      mul_comm x y := Subtype.ext (mul_comm x.1 y.1) }
  toSemilatticeInf :=
    { inf x y := ⟨x.1 ⊓ y.1, F.inf_mem x.2 y.2⟩
      inf_le_left _ _ := inf_le_left, inf_le_right _ _ := inf_le_right, le_inf _ _ _ := le_inf }
  toOrderTop := { top := ⟨⊤, F.top_mem⟩, le_top _ := le_top }
  imp x y := ⟨x.1 ⇝ y.1, F.imp_mem y.2⟩; imp_self x := Subtype.ext (Hoop.imp_self x.1)
  mul_imp x y z := Subtype.ext (Hoop.mul_imp x.1 y.1 z.1)
  mul_imp_comm x y := Subtype.ext (Hoop.mul_imp_comm x.1 y.1)
  le_iff_eq_imp x y :=
    (Hoop.le_iff_eq_imp x.1 y.1).trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  top_eq_one := Subtype.ext Hoop.top_eq_one
  inf_eq_mul_imp x y := Subtype.ext (Hoop.inf_eq_mul_imp x.1 y.1)

@[simp] theorem coe_one (F : Filter A) : ((1 : F) : A) = 1 := rfl

@[simp] theorem coe_top (F : Filter A) : ((⊤ : F) : A) = ⊤ := rfl

@[simp, grind =] theorem coe_mul {F : Filter A} (x y : F) :
    ((x * y : F) : A) = (x : A) * (y : A) := rfl

@[simp, grind =] theorem coe_imp {F : Filter A} (x y : F) :
    ((x ⇝ y : F) : A) = ((x : A) ⇝ (y : A)) := rfl

@[simp, grind =] theorem coe_inf {F : Filter A} (x y : F) :
    ((x ⊓ y : F) : A) = (x : A) ⊓ (y : A) := rfl

@[simp, grind =] theorem coe_pow {F : Filter A} (x : F) : ∀ n : ℕ, ((x ^ n : F) : A) = (x : A) ^ n
  | 0 => by rw [pow_zero, pow_zero, coe_one]
  | n + 1 => by rw [pow_succ, pow_succ, coe_mul, coe_pow x n]

/-- Natural order comparison on constructor elements of `F : Filter A`. -/
@[grind =] theorem mk_le_mk {F : Filter A} {x y : A} {hx : x ∈ F} {hy : y ∈ F} :
    (⟨x, hx⟩ : F) ≤ ⟨y, hy⟩ ↔ x ≤ y := Iff.rfl

/-- Natural order comparison under coercion from `F : Filter A` to `A`. -/
@[grind =] theorem coe_le_coe {F : Filter A} {x y : F} : (x : A) ≤ (y : A) ↔ x ≤ y := Iff.rfl

/-- Canonical injective subhoop inclusion `F →ₕ A` of a hoop filter `F`. -/
@[expose] def subtype (F : Filter A) : F →ₕ A := ⟨Subtype.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Definitional coercion of `Filter.subtype`. -/
theorem subtype_def (F : Filter A) : ⇑F.subtype = Subtype.val := rfl

@[simp, grind =] theorem subtype_apply (F : Filter A) (x : F) : F.subtype x = x := rfl

/-- The canonical inclusion `F.subtype : F →ₕ A` is injective. -/
theorem subtype_injective (F : Filter A) : Function.Injective F.subtype := Subtype.coe_injective

/-! ### Complete Lattice Structure, Principal Filters, and Preimages -/

/-- Least filter `⊥ = {1}` of a hoop `A`. -/
instance instBot : Bot (Filter A) where
  bot :=
    { carrier := {1}, one_mem' := rfl, mem_of_le' hx hxy := one_le_iff.mp (hx ▸ hxy)
      mul_mem' hx hy := by rw [Set.mem_singleton_iff] at hx hy ⊢; rw [hx, hy, one_mul] }

/-- Greatest filter `⊤ = Set.univ` of a hoop `A`. -/
instance instTop : Top (Filter A) where
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Binary intersection of hoop filters. -/
instance instInf : Min (Filter A) where
  min F G :=
    { carrier := (F : Set A) ∩ G, one_mem' := ⟨F.one_mem, G.one_mem⟩
      mem_of_le' hx hxy := ⟨F.mem_of_le hx.1 hxy, G.mem_of_le hx.2 hxy⟩
      mul_mem' hx hy := ⟨F.mul_mem hx.1 hy.1, G.mul_mem hx.2 hy.2⟩ }

/-- Arbitrary intersection of a family of hoop filters. -/
instance instInfSet : InfSet (Filter A) where
  sInf S :=
    { carrier := ⋂ F ∈ S, (F : Set A), one_mem' := Set.mem_iInter₂.mpr fun F _ ↦ F.one_mem
      mem_of_le' hx hxy :=
        Set.mem_iInter₂.mpr fun F hF ↦ F.mem_of_le (Set.mem_iInter₂.mp hx F hF) hxy
      mul_mem' hx hy := Set.mem_iInter₂.mpr fun F hF ↦
        F.mul_mem (Set.mem_iInter₂.mp hx F hF) (Set.mem_iInter₂.mp hy F hF) }

/-- `Filter A` is inhabited by `⊥ = {1}`. -/
instance instInhabited : Inhabited (Filter A) := ⟨⊥⟩

/-- Complete lattice structure on `Filter A` ordered by inclusion, with `⊥ = {1}` and
`⊤ = Set.univ`. -/
instance instCompleteLattice : CompleteLattice (Filter A) where
  bot := ⊥; bot_le F _ hx := hx ▸ F.one_mem; top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (Filter A)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

@[simp, grind =] theorem mem_bot_iff {x : A} : x ∈ (⊥ : Filter A) ↔ x = 1 := Iff.rfl

@[simp] theorem coe_bot : ((⊥ : Filter A) : Set A) = {1} := rfl

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : Filter A) := trivial

@[simp] theorem coe_top_set : ((⊤ : Filter A) : Set A) = Set.univ := rfl

@[simp, grind =] theorem mem_inf_iff {F G : Filter A} {x : A} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

@[simp] theorem coe_inf_set (F G : Filter A) : ((F ⊓ G : Filter A) : Set A) = (F : Set A) ∩ G := rfl

@[grind =] theorem mem_sInf_iff {S : Set (Filter A)} {x : A} :
    x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := by
  change x ∈ (⋂ F ∈ S, (F : Set A)) ↔ _; simp only [Set.mem_iInter, SetLike.mem_coe]

@[simp] theorem coe_sInf (S : Set (Filter A)) :
    ((sInf S : Filter A) : Set A) = ⋂ F ∈ S, (F : Set A) := rfl

/-- A filter equals `⊥` iff `1` is its only element. -/
theorem eq_bot_iff {F : Filter A} : F = ⊥ ↔ ∀ x ∈ F, x = 1 :=
  ⟨fun h _ hx ↦ mem_bot_iff.mp (h ▸ hx), fun h ↦ ext fun x ↦ ⟨h x, fun hx ↦ hx ▸ F.one_mem⟩⟩

/-- A filter is nontrivial (`≠ ⊥`) iff it contains an element distinct from `1`. -/
theorem ne_bot_iff {F : Filter A} : F ≠ ⊥ ↔ ∃ x ∈ F, x ≠ 1 := by
  rw [ne_eq, eq_bot_iff]; push Not; rfl

/-- A filter equals `⊤` iff it contains every element of `A`. -/
theorem eq_top_iff_forall {F : Filter A} : F = ⊤ ↔ ∀ x : A, x ∈ F :=
  ⟨fun h x ↦ h ▸ mem_top x, fun h ↦ ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩⟩

/-- In a bounded hoop (`OrderBot A`), any filter containing `⊥` is the improper filter `⊤`. -/
theorem eq_top_of_bot_mem [OrderBot A] {F : Filter A} (h : (⊥ : A) ∈ F) : F = ⊤ :=
  eq_top_iff_forall.mpr fun _ ↦ F.mem_of_le h bot_le

/-- As a subhoop carrier, `F` is a subsingleton iff `F = ⊥`. -/
theorem subsingleton_iff_eq_bot {F : Filter A} : Subsingleton F ↔ F = ⊥ :=
  ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (@Subsingleton.elim F h ⟨x, hx⟩ 1),
   fun h ↦ h ▸ ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (hx.trans hy.symm)⟩⟩

/-- As a subhoop carrier, `F` is nontrivial iff `F ≠ ⊥`. -/
theorem nontrivial_iff_ne_bot {F : Filter A} : Nontrivial F ↔ F ≠ ⊥ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff_eq_bot]

/-- The *principal filter* `⟨a⟩ = {z : A | ∃ n : ℕ, a ^ n ≤ z}` generated by `a : A`. -/
@[expose] def principal (a : A) : Filter A where
  carrier := {z : A | ∃ n : ℕ, a ^ n ≤ z}; one_mem' := ⟨0, (pow_zero a).le⟩
  mem_of_le' := fun ⟨n, hn⟩ hxy ↦ ⟨n, hn.trans hxy⟩
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, (pow_add a m n).le.trans (mul_le_mul hm hn)⟩

/-- Definitional expansion of `Filter.principal`. -/
theorem principal_def (a : A) : (principal a : Set A) = {z : A | ∃ n : ℕ, a ^ n ≤ z} := rfl

@[grind =] theorem mem_principal_iff {a z : A} : z ∈ principal a ↔ ∃ n : ℕ, a ^ n ≤ z :=
  Iff.rfl

/-- Every element belongs to the principal filter it generates. -/
theorem self_mem_principal (a : A) : a ∈ principal a := ⟨1, (pow_one a).le⟩

/-- Universal property of principal filters: `principal a ≤ F ↔ a ∈ F`. -/
@[simp, grind =] theorem principal_le_iff {a : A} {F : Filter A} : principal a ≤ F ↔ a ∈ F :=
  ⟨fun h ↦ h (self_mem_principal a), fun ha _ ⟨n, hn⟩ ↦ F.mem_of_le (F.pow_mem ha n) hn⟩

@[simp] theorem principal_one : principal (1 : A) = ⊥ :=
  le_antisymm (principal_le_iff.mpr (one_mem ⊥)) bot_le
end Basic

section Comap
variable {A B : Type*} [Hoop A] [Hoop B]
/-- Preimage filter `f⁻¹(G)` of a filter `G : Filter B` along a hoop homomorphism `f : A →ₕ B`. -/
@[expose] def comap (f : A →ₕ B) (G : Filter B) : Filter A where
  carrier := f ⁻¹' G
  one_mem' := by change f 1 ∈ G; rw [f.map_one]; exact G.one_mem
  mem_of_le' hx hxy := G.mem_of_le hx (f.monotone hxy)
  mul_mem' hx hy := by change f (_ * _) ∈ G; rw [f.map_mul]; exact G.mul_mem hx hy

/-- Definitional expansion of `Filter.comap`. -/
theorem comap_def (f : A →ₕ B) (G : Filter B) : (comap f G : Set A) = f ⁻¹' G := rfl

@[simp, grind =] theorem mem_comap_iff {f : A →ₕ B} {G : Filter B} {x : A} :
    x ∈ comap f G ↔ f x ∈ G := Iff.rfl
end Comap
end Filter

/-! ### Hoop Congruences (`Hoop.Congruence`) and the Filter–Congruence Lattice Isomorphism -/

/-- Bundled congruence relation on a hoop `A`: an equivalence relation compatible with `*` and
`⇝`. -/
structure Congruence (A : Type*) [Hoop A] extends Setoid A where
  /-- Compatibility of `r` with multiplication `*`. -/
  mul' : ∀ {x₁ y₁ x₂ y₂ : A}, r x₁ y₁ → r x₂ y₂ → r (x₁ * x₂) (y₁ * y₂)
  /-- Compatibility of `r` with residuation `⇝`. -/
  imp' : ∀ {x₁ y₁ x₂ y₂ : A}, r x₁ y₁ → r x₂ y₂ → r (x₁ ⇝ x₂) (y₁ ⇝ y₂)

/-- Underlying `Setoid A` of a hoop congruence `θ`. -/
add_decl_doc Congruence.toSetoid

namespace Congruence
variable {A : Type*} [Hoop A]

/-- Underlying binary relation of a hoop congruence `θ`. -/
@[expose] def rel (θ : Congruence A) (x y : A) : Prop := θ.r x y

/-- Extensionality for hoop congruences: two congruences are equal iff they relate the same
pairs. -/
@[ext] theorem ext {θ₁ θ₂ : Congruence A} (h : ∀ x y : A, θ₁.rel x y ↔ θ₂.rel x y) :
    θ₁ = θ₂ := by
  obtain ⟨s₁, _, _⟩ := θ₁
  obtain ⟨s₂, _, _⟩ := θ₂
  congr 1
  exact Setoid.ext h

@[simp] theorem refl (θ : Congruence A) (x : A) : θ.rel x x := θ.iseqv.refl x

/-- Symmetry of a hoop congruence. -/
theorem symm {θ : Congruence A} {x y : A} (h : θ.rel x y) : θ.rel y x := θ.iseqv.symm h

/-- Transitivity of a hoop congruence. -/
theorem trans {θ : Congruence A} {x y z : A} (h₁ : θ.rel x y) (h₂ : θ.rel y z) : θ.rel x z :=
  θ.iseqv.trans h₁ h₂

/-- Compatibility of a hoop congruence with multiplication `*`. -/
theorem mul {θ : Congruence A} {x₁ y₁ x₂ y₂ : A} (h₁ : θ.rel x₁ y₁) (h₂ : θ.rel x₂ y₂) :
    θ.rel (x₁ * x₂) (y₁ * y₂) := θ.mul' h₁ h₂

/-- Compatibility of a hoop congruence with residuation `⇝`. -/
theorem imp {θ : Congruence A} {x₁ y₁ x₂ y₂ : A} (h₁ : θ.rel x₁ y₁) (h₂ : θ.rel x₂ y₂) :
    θ.rel (x₁ ⇝ x₂) (y₁ ⇝ y₂) := θ.imp' h₁ h₂

/-- Compatibility of a hoop congruence with binary meet `⊓`. -/
theorem inf {θ : Congruence A} {x₁ y₁ x₂ y₂ : A} (h₁ : θ.rel x₁ y₁) (h₂ : θ.rel x₂ y₂) :
    θ.rel (x₁ ⊓ x₂) (y₁ ⊓ y₂) := by
  rw [inf_eq_mul_imp, inf_eq_mul_imp]; exact θ.mul h₁ (θ.imp h₁ h₂)

/-- Underlying `Equivalence` proof for `θ.rel`. -/
theorem equivalence (θ : Congruence A) : Equivalence θ.rel := ⟨θ.refl, θ.symm, θ.trans⟩

/-- Definitional expansion of `Congruence.toSetoid`. -/
theorem toSetoid_def (θ : Congruence A) : θ.toSetoid = ⟨θ.r, θ.iseqv⟩ := rfl

@[simp] theorem toSetoid_rel_iff (θ : Congruence A) (x y : A) :
    θ.toSetoid.r x y ↔ θ.rel x y := Iff.rfl

/-- Inclusion partial order on `Congruence A`. -/
instance instPartialOrder : PartialOrder (Congruence A) where
  le θ₁ θ₂ := ∀ ⦃x y : A⦄, θ₁.rel x y → θ₂.rel x y
  le_refl _ _ _ h := h; le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

@[grind =] theorem le_iff {θ₁ θ₂ : Congruence A} :
    θ₁ ≤ θ₂ ↔ ∀ ⦃x y : A⦄, θ₁.rel x y → θ₂.rel x y := Iff.rfl

/-- Equality congruence `⊥` on `A`. -/
instance instBot : Bot (Congruence A) where
  bot :=
    { r := Eq, iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩
      mul' := congrArg₂ (· * ·), imp' := congrArg₂ (· ⇝ ·) }

/-- Universal congruence `⊤` on `A`. -/
instance instTop : Top (Congruence A) where
  top :=
    { r := fun _ _ ↦ True, iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      mul' := fun _ _ ↦ trivial, imp' := fun _ _ ↦ trivial }

/-- Binary intersection of hoop congruences. -/
instance instInf : Min (Congruence A) where
  min θ₁ θ₂ :=
    { r x y := θ₁.rel x y ∧ θ₂.rel x y
      iseqv :=
        { refl x := ⟨θ₁.refl x, θ₂.refl x⟩
          symm h := ⟨θ₁.symm h.1, θ₂.symm h.2⟩
          trans h₁ h₂ := ⟨θ₁.trans h₁.1 h₂.1, θ₂.trans h₁.2 h₂.2⟩ }
      mul' h₁ h₂ := ⟨θ₁.mul h₁.1 h₂.1, θ₂.mul h₁.2 h₂.2⟩
      imp' h₁ h₂ := ⟨θ₁.imp h₁.1 h₂.1, θ₂.imp h₁.2 h₂.2⟩ }

/-- Arbitrary intersection of a family of hoop congruences. -/
instance instInfSet : InfSet (Congruence A) where
  sInf S :=
    { r x y := ∀ θ ∈ S, θ.rel x y
      iseqv :=
        { refl x θ _ := θ.refl x
          symm h θ hθ := θ.symm (h θ hθ)
          trans h₁ h₂ θ hθ := θ.trans (h₁ θ hθ) (h₂ θ hθ) }
      mul' h₁ h₂ θ hθ := θ.mul (h₁ θ hθ) (h₂ θ hθ)
      imp' h₁ h₂ θ hθ := θ.imp (h₁ θ hθ) (h₂ θ hθ) }

/-- `Congruence A` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Congruence A) := ⟨⊥⟩

/-- Complete lattice structure on `Congruence A` ordered by relation inclusion. -/
instance instCompleteLattice : CompleteLattice (Congruence A) where
  bot := ⊥; bot_le θ _ _ h := h ▸ θ.refl _; top := ⊤; le_top _ _ _ _ := trivial
  inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  inf_le_left _ _ _ _ := And.left; inf_le_right _ _ _ _ := And.right
  __ := completeLatticeOfInf (Congruence A) fun _ ↦
      ⟨fun θ hθ _ _ h ↦ h θ hθ, fun _ hlb _ _ h _ hθ ↦ hlb hθ h⟩

@[simp, grind =] theorem bot_rel_iff {x y : A} : (⊥ : Congruence A).rel x y ↔ x = y := Iff.rfl

@[simp] theorem top_rel (x y : A) : (⊤ : Congruence A).rel x y := trivial

@[simp, grind =] theorem inf_rel_iff {θ₁ θ₂ : Congruence A} {x y : A} :
    (θ₁ ⊓ θ₂).rel x y ↔ θ₁.rel x y ∧ θ₂.rel x y := Iff.rfl

@[grind =] theorem sInf_rel_iff {S : Set (Congruence A)} {x y : A} :
    (sInf S).rel x y ↔ ∀ θ ∈ S, θ.rel x y := Iff.rfl

/-- The `1`-coset filter `1 / θ = {x : A | θ.rel x 1}` associated to a hoop congruence `θ`. -/
@[expose] def oneFilter (θ : Congruence A) : Filter A where
  carrier := {x : A | θ.rel x 1}; one_mem' := θ.refl 1
  mem_of_le' {_ y} hx hxy := by
    have h := θ.imp hx (θ.refl y); rw [le_iff_imp_eq_one.mp hxy, one_imp] at h; exact θ.symm h
  mul_mem' hx hy := mul_one (1 : A) ▸ θ.mul hx hy

/-- Definitional expansion of `Congruence.oneFilter`. -/
theorem oneFilter_def (θ : Congruence A) : (θ.oneFilter : Set A) = {x : A | θ.rel x 1} := rfl

@[simp, grind =] theorem mem_oneFilter_iff {θ : Congruence A} {x : A} :
    x ∈ θ.oneFilter ↔ θ.rel x 1 := Iff.rfl
end Congruence

namespace Filter
section CongruenceIso
variable {A : Type*} [Hoop A]

private theorem mul_imp_mul_le (x₁ y₁ x₂ y₂ : A) :
    (x₁ ⇝ y₁) * (x₂ ⇝ y₂) ≤ (x₁ * x₂) ⇝ (y₁ * y₂) :=
  le_imp_iff.mpr <| calc
    (x₁ ⇝ y₁) * (x₂ ⇝ y₂) * (x₁ * x₂) = (x₁ ⇝ y₁) * x₁ * ((x₂ ⇝ y₂) * x₂) := by ac_rfl
    _ ≤ y₁ * y₂ := mul_le_mul (imp_mul_le x₁ y₁) (imp_mul_le x₂ y₂)

private theorem imp_imp_imp_le (x₁ y₁ x₂ y₂ : A) :
    (y₁ ⇝ x₁) * (x₂ ⇝ y₂) ≤ (x₁ ⇝ x₂) ⇝ (y₁ ⇝ y₂) := by
  rw [le_imp_iff, le_imp_iff]
  calc
    (y₁ ⇝ x₁) * (x₂ ⇝ y₂) * (x₁ ⇝ x₂) * y₁
        = (x₂ ⇝ y₂) * ((x₁ ⇝ x₂) * ((y₁ ⇝ x₁) * y₁)) := by ac_rfl
    _ ≤ (x₂ ⇝ y₂) * ((x₁ ⇝ x₂) * x₁) :=
        mul_le_mul_left (mul_le_mul_left (imp_mul_le y₁ x₁) _) _
    _ ≤ (x₂ ⇝ y₂) * x₂ := mul_le_mul_left (imp_mul_le x₁ x₂) _
    _ ≤ y₂ := imp_mul_le x₂ y₂

/-- Hoop congruence `θ_F` induced by a filter `F : Filter A`, defined by
`(x ⇝ y) * (y ⇝ x) ∈ F`. -/
@[expose] def congruence (F : Filter A) : Congruence A where
  r x y := (x ⇝ y) * (y ⇝ x) ∈ F
  iseqv :=
    { refl _ := by rw [imp_self, one_mul]; exact F.one_mem
      symm {x y} h := mul_comm (x ⇝ y) (y ⇝ x) ▸ h
      trans {x y z} hxy hyz := by
        obtain ⟨hxy₁, hxy₂⟩ := F.mul_mem_iff.mp hxy
        obtain ⟨hyz₁, hyz₂⟩ := F.mul_mem_iff.mp hyz
        exact F.mul_mem (F.mem_of_le (F.mul_mem hxy₁ hyz₁) (imp_trans_le x y z))
          (F.mem_of_le (F.mul_mem hyz₂ hxy₂) (imp_trans_le z y x)) }
  mul' {x₁ y₁ x₂ y₂} h₁ h₂ := by
    obtain ⟨h₁l, h₁r⟩ := F.mul_mem_iff.mp h₁; obtain ⟨h₂l, h₂r⟩ := F.mul_mem_iff.mp h₂
    exact F.mul_mem (F.mem_of_le (F.mul_mem h₁l h₂l) (mul_imp_mul_le x₁ y₁ x₂ y₂))
      (F.mem_of_le (F.mul_mem h₁r h₂r) (mul_imp_mul_le y₁ x₁ y₂ x₂))
  imp' {x₁ y₁ x₂ y₂} h₁ h₂ := by
    obtain ⟨h₁l, h₁r⟩ := F.mul_mem_iff.mp h₁; obtain ⟨h₂l, h₂r⟩ := F.mul_mem_iff.mp h₂
    exact F.mul_mem (F.mem_of_le (F.mul_mem h₁r h₂l) (imp_imp_imp_le x₁ y₁ x₂ y₂))
      (F.mem_of_le (F.mul_mem h₁l h₂r) (imp_imp_imp_le y₁ x₁ y₂ x₂))

/-- Definitional expansion of `Filter.congruence`. -/
theorem congruence_def (F : Filter A) (x y : A) :
    F.congruence.rel x y = ((x ⇝ y) * (y ⇝ x) ∈ F) := rfl

/-- Defining biconditional of `F.congruence.rel x y`. -/
theorem congruence_rel_iff {F : Filter A} {x y : A} :
    F.congruence.rel x y ↔ (x ⇝ y) * (y ⇝ x) ∈ F := Iff.rfl

/-- Equivalent conjunction characterization of `F.congruence.rel x y`. -/
@[simp, grind =] theorem congruence_rel_iff_and {F : Filter A} {x y : A} :
    F.congruence.rel x y ↔ x ⇝ y ∈ F ∧ y ⇝ x ∈ F := F.mul_mem_iff

@[simp] theorem oneFilter_congruence (F : Filter A) : F.congruence.oneFilter = F :=
  ext fun x ↦ by change (x ⇝ 1) * (1 ⇝ x) ∈ F ↔ x ∈ F; rw [imp_one, one_imp, one_mul]

@[simp] theorem congruence_oneFilter (θ : Congruence A) : θ.oneFilter.congruence = θ :=
  Congruence.ext fun x y ↦ by
    rw [congruence_rel_iff_and, Congruence.mem_oneFilter_iff, Congruence.mem_oneFilter_iff]
    refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hx : θ.rel (x * (x ⇝ y)) x := by simpa only [mul_one] using θ.mul (θ.refl x) hxy
      have hy : θ.rel (y * (y ⇝ x)) y := by simpa only [mul_one] using θ.mul (θ.refl y) hyx
      exact θ.trans (θ.symm hx) (mul_imp_comm x y ▸ hy)
    · exact ⟨imp_self y ▸ θ.imp h (θ.refl y), imp_self x ▸ θ.imp (θ.symm h) (θ.refl x)⟩

variable (A) in
/-- Canonical order (hence complete lattice) isomorphism `Filter A ≃o Congruence A` sending
`F ↦ F.congruence` with inverse `θ ↦ θ.oneFilter`. -/
@[expose] def equivCongruence : Filter A ≃o Congruence A where
  toFun := congruence; invFun := Congruence.oneFilter
  left_inv := oneFilter_congruence; right_inv := congruence_oneFilter
  map_rel_iff' {F G} :=
    ⟨fun h x hx ↦
      G.oneFilter_congruence ▸ h (F.oneFilter_congruence.symm ▸ hx : x ∈ F.congruence.oneFilter),
     fun h _ _ hxy ↦ h hxy⟩

@[simp, grind =] theorem equivCongruence_apply (F : Filter A) :
    equivCongruence A F = F.congruence := rfl

@[simp, grind =] theorem equivCongruence_symm_apply (θ : Congruence A) :
    (equivCongruence A).symm θ = θ.oneFilter := rfl
end CongruenceIso

/-! ### Quotient Hoops (`Filter.Quotient`), Cosets (`classOf`), and Join Preservation -/

section Quotient
variable {A B : Type*} [Hoop A] [Hoop B]

/-- The quotient hoop `A / F` of `A` modulo the congruence `F.congruence` induced by `F`. -/
@[expose] def Quotient (F : Filter A) : Type _ := _root_.Quotient F.congruence.toSetoid

namespace Quotient
/-- Finiteness is inherited by `F.Quotient` when `A` is finite. -/
instance instFinite (F : Filter A) [Finite A] : Finite F.Quotient :=
  _root_.Quotient.finite F.congruence.toSetoid

/-- Canonical hoop structure on the factor algebra `F.Quotient = A / F`. -/
instance instHoop (F : Filter A) : Hoop F.Quotient :=
  let cm : CommMonoid F.Quotient :=
    { one := _root_.Quotient.mk F.congruence.toSetoid 1
      mul := _root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk F.congruence.toSetoid (x * y))
        fun _ _ _ _ h₁ h₂ ↦ _root_.Quotient.sound (F.congruence.mul h₁ h₂)
      mul_assoc := _root_.Quotient.ind fun x ↦ _root_.Quotient.ind fun y ↦
        _root_.Quotient.ind fun z ↦ congrArg (_root_.Quotient.mk F.congruence.toSetoid)
          (mul_assoc x y z)
      one_mul := _root_.Quotient.ind fun x ↦
        congrArg (_root_.Quotient.mk F.congruence.toSetoid) (one_mul x)
      mul_one := _root_.Quotient.ind fun x ↦
        congrArg (_root_.Quotient.mk F.congruence.toSetoid) (mul_one x)
      mul_comm := _root_.Quotient.ind₂ fun x y ↦
        congrArg (_root_.Quotient.mk F.congruence.toSetoid) (mul_comm x y) }
  @ofEquationalAxioms F.Quotient cm
    (_root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk F.congruence.toSetoid (x ⇝ y))
      fun _ _ _ _ h₁ h₂ ↦ _root_.Quotient.sound (F.congruence.imp h₁ h₂))
    (_root_.Quotient.ind fun x ↦
      congrArg (_root_.Quotient.mk F.congruence.toSetoid) (imp_self x))
    (_root_.Quotient.ind fun x ↦ _root_.Quotient.ind fun y ↦ _root_.Quotient.ind fun z ↦
      congrArg (_root_.Quotient.mk F.congruence.toSetoid) (mul_imp x y z))
    (_root_.Quotient.ind₂ fun x y ↦
      congrArg (_root_.Quotient.mk F.congruence.toSetoid) (mul_imp_comm x y))

/-- `F.Quotient` is inhabited by `1`. -/
instance instInhabited (F : Filter A) : Inhabited F.Quotient := ⟨1⟩

/-- The quotient modulo the improper filter `⊤` is a subsingleton. -/
instance instSubsingletonTop : Subsingleton (⊤ : Filter A).Quotient :=
  ⟨_root_.Quotient.ind₂ fun _ _ ↦ _root_.Quotient.sound (mem_top _)⟩
end Quotient

/-- Canonical surjective quotient hoop homomorphism `A →ₕ F.Quotient` (`x ↦ x / F`). -/
@[expose] def mkQuot (F : Filter A) : A →ₕ F.Quotient :=
  ⟨_root_.Quotient.mk F.congruence.toSetoid, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- The canonical quotient projection `F.mkQuot : A →ₕ F.Quotient` is surjective. -/
theorem mkQuot_surjective (F : Filter A) : Function.Surjective F.mkQuot :=
  _root_.Quotient.mk_surjective

/-- Two elements have the same image in `F.Quotient` iff `(x ⇝ y) * (y ⇝ x) ∈ F`. -/
theorem mkQuot_eq_mkQuot_iff {F : Filter A} {x y : A} :
    F.mkQuot x = F.mkQuot y ↔ (x ⇝ y) * (y ⇝ x) ∈ F := _root_.Quotient.eq

/-- Conjunction form of quotient equality: `F.mkQuot x = F.mkQuot y ↔ x ⇝ y ∈ F ∧ y ⇝ x ∈ F`. -/
theorem mkQuot_eq_mkQuot_iff_and {F : Filter A} {x y : A} :
    F.mkQuot x = F.mkQuot y ↔ x ⇝ y ∈ F ∧ y ⇝ x ∈ F :=
  mkQuot_eq_mkQuot_iff.trans F.mul_mem_iff

@[simp, grind =] theorem mkQuot_eq_one_iff {F : Filter A} {x : A} :
    F.mkQuot x = 1 ↔ x ∈ F := by
  change F.mkQuot x = F.mkQuot 1 ↔ x ∈ F; rw [mkQuot_eq_mkQuot_iff, imp_one, one_imp, one_mul]

@[simp, grind =] theorem mkQuot_le_mkQuot_iff {F : Filter A} {x y : A} :
    F.mkQuot x ≤ F.mkQuot y ↔ x ⇝ y ∈ F := by
  rw [le_iff_imp_eq_one, ← F.mkQuot.map_imp, mkQuot_eq_one_iff]

namespace Quotient
/-- Induction principle for `F.Quotient` along `F.mkQuot`. -/
@[elab_as_elim]
theorem inductionOn {F : Filter A} {motive : F.Quotient → Prop} (X : F.Quotient)
    (h : ∀ a : A, motive (F.mkQuot a)) : motive X :=
  _root_.Quotient.inductionOn X h

/-- Universal property of the quotient hoop: lift `f : A →ₕ B` vanishing on `F` to
`F.Quotient →ₕ B`. -/
@[expose] def lift (F : Filter A) (f : A →ₕ B) (hf : ∀ x ∈ F, f x = 1) : F.Quotient →ₕ B where
  toFun := _root_.Quotient.lift f fun x y hxy ↦ by
    obtain ⟨h₁, h₂⟩ := F.mul_mem_iff.mp hxy
    exact le_antisymm (le_iff_imp_eq_one.mpr ((f.map_imp x y).symm.trans (hf _ h₁)))
      (le_iff_imp_eq_one.mpr ((f.map_imp y x).symm.trans (hf _ h₂)))
  map_mul' X Y := by
    induction X using inductionOn with | h x =>
    induction Y using inductionOn with | h y => exact f.map_mul x y
  map_imp' X Y := by
    induction X using inductionOn with | h x =>
    induction Y using inductionOn with | h y => exact f.map_imp x y
  map_one' := f.map_one

@[simp, grind =] theorem lift_mkQuot (F : Filter A) (f : A →ₕ B) (hf : ∀ x ∈ F, f x = 1) (x : A) :
    lift F f hf (F.mkQuot x) = f x := rfl

@[simp] theorem lift_comp_mkQuot (F : Filter A) (f : A →ₕ B) (hf : ∀ x ∈ F, f x = 1) :
    (lift F f hf).comp F.mkQuot = f := HoopHom.ext fun _ ↦ rfl
end Quotient

/-- The quotient `F.Quotient` is a subsingleton iff `F = ⊤`. -/
theorem subsingleton_quotient_iff {F : Filter A} : Subsingleton F.Quotient ↔ F = ⊤ :=
  ⟨fun h ↦ eq_top_iff_forall.mpr fun _ ↦ mkQuot_eq_one_iff.mp (@Subsingleton.elim _ h _ 1),
   fun h ↦ h ▸ inferInstance⟩

/-- The quotient `F.Quotient` is nontrivial iff `F ≠ ⊤`. -/
theorem nontrivial_quotient_iff {F : Filter A} : Nontrivial F.Quotient ↔ F ≠ ⊤ := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_quotient_iff]

variable (A) in
/-- Canonical hoop isomorphism `(⊥ : Filter A).Quotient ≃ₕ A`. -/
@[expose] def quotientBotEquiv : (⊥ : Filter A).Quotient ≃ₕ A :=
  let fwd : (⊥ : Filter A).Quotient →ₕ A :=
    Quotient.lift ⊥ (HoopHom.id A) fun _ hx ↦ mem_bot_iff.mp hx
  { toFun := fwd, invFun := (⊥ : Filter A).mkQuot
    left_inv X := by induction X using Quotient.inductionOn with | h _ => rfl
    right_inv _ := rfl, map_mul' := fwd.map_mul, map_imp' := fwd.map_imp }

@[simp, grind =] theorem quotientBotEquiv_mkQuot (x : A) :
    quotientBotEquiv A ((⊥ : Filter A).mkQuot x) = x := rfl

@[simp, grind =] theorem quotientBotEquiv_symm_apply (x : A) :
    (quotientBotEquiv A).symm x = (⊥ : Filter A).mkQuot x := rfl

/-- The canonical projection `F.mkQuot` preserves any existing binary least upper bound in `A`. -/
theorem isLUB_mkQuot (F : Filter A) {x y w : A} (hw : IsLUB {x, y} w) :
    IsLUB {F.mkQuot x, F.mkQuot y} (F.mkQuot w) := by
  refine ⟨?_, fun Z hZ ↦ ?_⟩
  · rintro _ (rfl | rfl)
    · exact F.mkQuot.monotone (hw.1 (Set.mem_insert x {y}))
    · exact F.mkQuot.monotone (hw.1 (Set.mem_insert_of_mem x rfl))
  · induction Z using Quotient.inductionOn with | h z =>
    have hxz : x ⇝ z ∈ F := mkQuot_le_mkQuot_iff.mp (hZ (Set.mem_insert (F.mkQuot x) _))
    have hyz : y ⇝ z ∈ F := mkQuot_le_mkQuot_iff.mp (hZ (Set.mem_insert_of_mem (F.mkQuot x) rfl))
    rw [mkQuot_le_mkQuot_iff, imp_of_isLUB z hw]; exact F.inf_mem hxz hyz

namespace Quotient
/-- Underlying coset / equivalence class `{a : A | F.mkQuot a = X}` of `X : F.Quotient`. -/
@[expose] def classOf {F : Filter A} (X : F.Quotient) : Set A := {a : A | F.mkQuot a = X}

/-- Definitional expansion of `Filter.Quotient.classOf`. -/
theorem classOf_def {F : Filter A} (X : F.Quotient) : X.classOf = {a : A | F.mkQuot a = X} := rfl

@[simp, grind =] theorem mem_classOf_iff {F : Filter A} {X : F.Quotient} {a : A} :
    a ∈ X.classOf ↔ F.mkQuot a = X := Iff.rfl

/-- Every equivalence class `X.classOf` in `A` is nonempty. -/
theorem classOf_nonempty {F : Filter A} (X : F.Quotient) : X.classOf.Nonempty := by
  induction X using inductionOn with | h a => exact ⟨a, rfl⟩

/-- Distinct quotient elements have distinct cosets in `A`. -/
theorem classOf_injective (F : Filter A) : Function.Injective (classOf (F := F)) := fun X _ h ↦ by
  obtain ⟨a, ha⟩ := X.classOf_nonempty
  exact (mem_classOf_iff.mp ha).symm.trans (mem_classOf_iff.mp (h ▸ ha))

@[simp, grind =] theorem classOf_inj {F : Filter A} {X Y : F.Quotient} :
    X.classOf = Y.classOf ↔ X = Y := (classOf_injective F).eq_iff

@[simp] theorem classOf_one (F : Filter A) : (1 : F.Quotient).classOf = (F : Set A) :=
  Set.ext fun _ ↦ mkQuot_eq_one_iff

/-- Coset compatibility with multiplication: `a ∈ X` and `b ∈ Y` imply `a * b ∈ X * Y`. -/
theorem mul_mem_classOf_mul {F : Filter A} {X Y : F.Quotient} {a b : A}
    (ha : a ∈ X.classOf) (hb : b ∈ Y.classOf) : a * b ∈ (X * Y).classOf := by
  rw [mem_classOf_iff] at ha hb ⊢; rw [F.mkQuot.map_mul, ha, hb]

/-- Coset compatibility with residuation: `a ∈ X` and `b ∈ Y` imply `a ⇝ b ∈ X ⇝ Y`. -/
theorem imp_mem_classOf_imp {F : Filter A} {X Y : F.Quotient} {a b : A}
    (ha : a ∈ X.classOf) (hb : b ∈ Y.classOf) : (a ⇝ b) ∈ (X ⇝ Y).classOf := by
  rw [mem_classOf_iff] at ha hb ⊢; rw [F.mkQuot.map_imp, ha, hb]

/-- Coset compatibility with meet: `a ∈ X` and `b ∈ Y` imply `a ⊓ b ∈ X ⊓ Y`. -/
theorem inf_mem_classOf_inf {F : Filter A} {X Y : F.Quotient} {a b : A}
    (ha : a ∈ X.classOf) (hb : b ∈ Y.classOf) : a ⊓ b ∈ (X ⊓ Y).classOf := by
  rw [mem_classOf_iff] at ha hb ⊢; rw [F.mkQuot.map_inf, ha, hb]

/-- Coset compatibility with existing binary joins: if `a ∈ X`, `b ∈ Y`, `u` is the least upper
bound of `{a, b}`, and `Z` is the least upper bound of `{X, Y}`, then `u ∈ Z`. -/
theorem sup_mem_classOf_of_isLUB {F : Filter A} {X Y Z : F.Quotient} {a b u : A}
    (ha : a ∈ X.classOf) (hb : b ∈ Y.classOf) (hu : IsLUB {a, b} u) (hZ : IsLUB {X, Y} Z) :
    u ∈ Z.classOf := by
  have hlub := F.isLUB_mkQuot hu
  rw [mem_classOf_iff.mp ha, mem_classOf_iff.mp hb] at hlub
  exact mem_classOf_iff.mpr (hlub.unique hZ)
end Quotient
end Quotient
end Filter
end Hoop

/-! ### Kernels, Filter Homomorphisms, and the First Isomorphism Theorem (`HoopHom`) -/

section HoopHomTheory
open scoped Hoop

namespace HoopHom
variable {A B : Type*} [Hoop A] [Hoop B]

/-- Kernel filter `Ker(f) = {x : A | f x = 1}` of a hoop homomorphism `f : A →ₕ B`. -/
@[expose] def ker (f : A →ₕ B) : Hoop.Filter A := Hoop.Filter.comap f ⊥

/-- Definitional expansion of `HoopHom.ker`. -/
theorem ker_def (f : A →ₕ B) : (f.ker : Set A) = {x : A | f x = 1} := rfl

@[simp, grind =] theorem mem_ker_iff {f : A →ₕ B} {x : A} : x ∈ f.ker ↔ f x = 1 := Iff.rfl

@[simp] theorem ker_mkQuot (F : Hoop.Filter A) : F.mkQuot.ker = F :=
  Hoop.Filter.ext fun _ ↦ F.mkQuot_eq_one_iff

/-- Two elements have the same image under `f` iff they are congruent modulo `f.ker`. -/
theorem apply_eq_apply_iff_mkQuot_eq {f : A →ₕ B} {x y : A} :
    f x = f y ↔ f.ker.mkQuot x = f.ker.mkQuot y := by
  rw [Hoop.Filter.mkQuot_eq_mkQuot_iff_and, mem_ker_iff, mem_ker_iff, f.map_imp, f.map_imp,
    Hoop.imp_eq_one_iff, Hoop.imp_eq_one_iff]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩

/-- A hoop homomorphism `f : A →ₕ B` is injective iff `f.ker = ⊥`. -/
theorem injective_iff_ker_eq_bot {f : A →ₕ B} : Function.Injective f ↔ f.ker = ⊥ := by
  refine ⟨fun hf ↦ Hoop.Filter.eq_bot_iff.mpr fun _ hx ↦ hf ((mem_ker_iff.mp hx).trans
    f.map_one.symm), fun hker x y hxy ↦ ?_⟩
  have hq : f.ker.mkQuot x = f.ker.mkQuot y := apply_eq_apply_iff_mkQuot_eq.mp hxy
  rw [hker] at hq
  simpa only [Hoop.Filter.quotientBotEquiv_mkQuot] using
    congrArg (Hoop.Filter.quotientBotEquiv A) hq

/-- Canonical subhoop structure on the image `Set.range f` of a hoop homomorphism `f : A →ₕ B`. -/
instance instHoopRange (f : A →ₕ B) : Hoop (Set.range f) where
  toCommMonoid :=
    { one := ⟨1, 1, f.map_one⟩
      mul x y := ⟨x.1 * y.1, by
        obtain ⟨a, ha⟩ := x.2; obtain ⟨b, hb⟩ := y.2; exact ⟨a * b, by rw [f.map_mul, ha, hb]⟩⟩
      mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
      one_mul x := Subtype.ext (one_mul x.1), mul_one x := Subtype.ext (mul_one x.1)
      mul_comm x y := Subtype.ext (mul_comm x.1 y.1) }
  toSemilatticeInf :=
    { inf x y := ⟨x.1 ⊓ y.1, by
        obtain ⟨a, ha⟩ := x.2; obtain ⟨b, hb⟩ := y.2; exact ⟨a ⊓ b, by rw [f.map_inf, ha, hb]⟩⟩
      inf_le_left _ _ := inf_le_left, inf_le_right _ _ := inf_le_right, le_inf _ _ _ := le_inf }
  toOrderTop := { top := ⟨⊤, ⊤, f.map_top⟩, le_top _ := le_top }
  imp x y := ⟨x.1 ⇝ y.1, by
    obtain ⟨a, ha⟩ := x.2; obtain ⟨b, hb⟩ := y.2; exact ⟨a ⇝ b, by rw [f.map_imp, ha, hb]⟩⟩
  imp_self x := Subtype.ext (Hoop.imp_self x.1)
  mul_imp x y z := Subtype.ext (Hoop.mul_imp x.1 y.1 z.1)
  mul_imp_comm x y := Subtype.ext (Hoop.mul_imp_comm x.1 y.1)
  le_iff_eq_imp x y :=
    (Hoop.le_iff_eq_imp x.1 y.1).trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  top_eq_one := Subtype.ext Hoop.top_eq_one
  inf_eq_mul_imp x y := Subtype.ext (Hoop.inf_eq_mul_imp x.1 y.1)

@[simp] theorem coe_one (f : A →ₕ B) : ((1 : Set.range f) : B) = 1 := rfl

@[simp] theorem coe_top (f : A →ₕ B) : ((⊤ : Set.range f) : B) = ⊤ := rfl

@[simp, grind =] theorem coe_mul {f : A →ₕ B} (x y : Set.range f) :
    ((x * y : Set.range f) : B) = (x : B) * (y : B) := rfl

@[simp, grind =] theorem coe_imp {f : A →ₕ B} (x y : Set.range f) :
    ((x ⇝ y : Set.range f) : B) = ((x : B) ⇝ (y : B)) := rfl

@[simp, grind =] theorem coe_inf {f : A →ₕ B} (x y : Set.range f) :
    ((x ⊓ y : Set.range f) : B) = (x : B) ⊓ (y : B) := rfl

/-- Natural order comparison under coercion from `Set.range f` to `B`. -/
@[grind =] theorem coe_le_coe {f : A →ₕ B} {x y : Set.range f} :
    (x : B) ≤ (y : B) ↔ x ≤ y := Iff.rfl

/-- Corestriction `A →ₕ Set.range f` of a hoop homomorphism onto its range. -/
@[expose] def rangeRestrict (f : A →ₕ B) : A →ₕ Set.range f :=
  ⟨Set.rangeFactorization f, fun x y ↦ Subtype.ext (f.map_mul x y),
    fun x y ↦ Subtype.ext (f.map_imp x y), Subtype.ext f.map_one⟩

@[simp, grind =] theorem coe_rangeRestrict_apply (f : A →ₕ B) (x : A) :
    (f.rangeRestrict x : B) = f x := rfl

/-- First Isomorphism Theorem for hoops: `A / Ker(f) ≃ₕ Set.range f`. -/
@[expose] noncomputable def quotientKerEquivRange (f : A →ₕ B) : f.ker.Quotient ≃ₕ Set.range f :=
  HoopEquiv.ofBijective
    (Hoop.Filter.Quotient.lift f.ker f.rangeRestrict fun _ hx ↦ Subtype.ext (mem_ker_iff.mp hx))
    ⟨fun X Y hXY ↦ by
      induction X using Hoop.Filter.Quotient.inductionOn with | h x =>
      induction Y using Hoop.Filter.Quotient.inductionOn with | h y =>
      exact apply_eq_apply_iff_mkQuot_eq.mp (congrArg Subtype.val hXY),
     fun ⟨_, x, rfl⟩ ↦ ⟨f.ker.mkQuot x, rfl⟩⟩

@[simp, grind =] theorem coe_quotientKerEquivRange_mkQuot (f : A →ₕ B) (x : A) :
    (f.quotientKerEquivRange (f.ker.mkQuot x) : B) = f x := rfl

@[simp, grind =] theorem quotientKerEquivRange_symm_rangeRestrict (f : A →ₕ B) (x : A) :
    f.quotientKerEquivRange.symm (f.rangeRestrict x) = f.ker.mkQuot x :=
  f.quotientKerEquivRange.symm_apply_apply (f.ker.mkQuot x)

/-- A hoop homomorphism `f : A →ₕ B` is a *filter homomorphism* if its image `Set.range f` is a
multiplicative filter of `B`. -/
@[expose] def IsFilterHom (f : A →ₕ B) : Prop := Hoop.IsFilter (Set.range f)

/-- Definitional expansion of `HoopHom.IsFilterHom`. -/
theorem isFilterHom_def (f : A →ₕ B) : f.IsFilterHom = Hoop.IsFilter (Set.range f) := rfl

@[grind =] theorem isFilterHom_iff {f : A →ₕ B} :
    f.IsFilterHom ↔ ∀ ⦃y z : B⦄, y ∈ Set.range f → y ≤ z → z ∈ Set.range f :=
  ⟨fun h ↦ h.2.1, fun hup ↦ ⟨⟨1, 1, f.map_one⟩, hup,
    fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [f.map_mul, ha, hb]⟩⟩⟩

/-- Bundled image filter `hf.filter : Hoop.Filter B` of a filter homomorphism `f : A →ₕ B`. -/
@[expose] def IsFilterHom.filter {f : A →ₕ B} (hf : f.IsFilterHom) : Hoop.Filter B :=
  Hoop.Filter.ofIsFilter (Set.range f) hf

@[simp, grind =] theorem IsFilterHom.coe_filter {f : A →ₕ B} (hf : f.IsFilterHom) :
    (hf.filter : Set B) = Set.range f := rfl

@[simp, grind =] theorem IsFilterHom.mem_filter_iff {f : A →ₕ B} (hf : f.IsFilterHom) {y : B} :
    y ∈ hf.filter ↔ y ∈ Set.range f := Iff.rfl

/-- Every surjective hoop homomorphism is a filter homomorphism (with image filter `⊤`). -/
theorem isFilterHom_of_surjective {f : A →ₕ B} (hf : Function.Surjective f) : f.IsFilterHom :=
  isFilterHom_iff.mpr fun _ z _ _ ↦ hf z

@[simp] theorem filter_isFilterHom_of_surjective {f : A →ₕ B} (hf : Function.Surjective f) :
    (isFilterHom_of_surjective hf).filter = ⊤ :=
  Hoop.Filter.eq_top_iff_forall.mpr fun y ↦ hf y

/-- The initial hoop homomorphism `fromPUnit : PUnit →ₕ A` is a filter homomorphism (onto `⊥`). -/
theorem isFilterHom_fromPUnit : (fromPUnit : PUnit →ₕ A).IsFilterHom :=
  isFilterHom_iff.mpr fun _ _ ⟨_, hy⟩ hyz ↦
    ⟨PUnit.unit, by rw [fromPUnit_apply] at hy ⊢; exact (Hoop.one_le_iff.mp (hy ▸ hyz)).symm⟩

@[simp] theorem filter_isFilterHom_fromPUnit :
    (isFilterHom_fromPUnit (A := A)).filter = ⊥ :=
  Hoop.Filter.eq_bot_iff.mpr fun _ ⟨u, hu⟩ ↦ hu.symm.trans (fromPUnit_apply u)

/-- The terminal hoop homomorphism `toPUnit : A →ₕ PUnit` is a filter homomorphism (onto `⊤`). -/
theorem isFilterHom_toPUnit : (toPUnit : A →ₕ PUnit).IsFilterHom :=
  isFilterHom_of_surjective fun ⟨⟩ ↦ ⟨1, rfl⟩

@[simp] theorem filter_isFilterHom_toPUnit :
    (isFilterHom_toPUnit (A := A)).filter = ⊤ :=
  Hoop.Filter.eq_top_iff_forall.mpr fun ⟨⟩ ↦ ⟨1, rfl⟩

/-- First Isomorphism Theorem specialized to a filter homomorphism `f : A →ₕ B`, yielding a
bundled hoop isomorphism `f.ker.Quotient ≃ₕ hf.filter`. -/
@[expose] noncomputable def quotientKerEquivFilter (f : A →ₕ B) (hf : f.IsFilterHom) :
    f.ker.Quotient ≃ₕ hf.filter :=
  f.quotientKerEquivRange.trans ⟨Equiv.refl _, fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩

@[simp, grind =] theorem coe_quotientKerEquivFilter_mkQuot (f : A →ₕ B) (hf : f.IsFilterHom)
    (x : A) : (f.quotientKerEquivFilter hf (f.ker.mkQuot x) : B) = f x := rfl
end HoopHom

namespace Hoop.Filter
variable {A : Type*} [Hoop A]
/-- The canonical inclusion `F.subtype : F →ₕ A` of any filter `F` is a filter homomorphism. -/
theorem isFilterHom_subtype (F : Filter A) : F.subtype.IsFilterHom :=
  HoopHom.isFilterHom_iff.mpr fun _ z ⟨x, hx⟩ hyz ↦ ⟨⟨z, F.mem_of_le (hx ▸ x.2) hyz⟩, rfl⟩

@[simp] theorem filter_isFilterHom_subtype (F : Filter A) :
    F.isFilterHom_subtype.filter = F :=
  ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
end Hoop.Filter
end HoopHomTheory

/-! ### Nuclei (`Hoop.Nucleus`) and Nucleus Images (`Hoop.Nucleus.Image`) -/

namespace Hoop
open scoped Hoop

/-- A *nucleus* on a hoop `A` is an inflationary, monotone, idempotent operator `γ : A → A`
satisfying `γ x * γ y ≤ γ (x * y)` for all `x, y : A`. -/
structure Nucleus (A : Type*) [Hoop A] where
  /-- Underlying function of the nucleus. -/
  toFun : A → A
  /-- Inflationarity `(N1)`: `x ≤ γ x`. -/
  le_apply' : ∀ x : A, x ≤ toFun x
  /-- Monotonicity `(N2)`: `x ≤ y → γ x ≤ γ y`. -/
  monotone' : Monotone toFun
  /-- Idempotence `(N3)`: `γ (γ x) = γ x`. -/
  idempotent' : ∀ x : A, toFun (toFun x) = toFun x
  /-- Submultiplicativity `(N4)`: `γ x * γ y ≤ γ (x * y)`. -/
  mul_le' : ∀ x y : A, toFun x * toFun y ≤ toFun (x * y)

namespace Nucleus
variable {A : Type*} [Hoop A]

/-- Function coercion for `Nucleus A`. -/
instance instFunLike : FunLike (Nucleus A) A A where
  coe := toFun; coe_injective γ₁ γ₂ h := by cases γ₁; cases γ₂; congr

/-- Extensionality for nuclei: two nuclei are equal iff they agree pointwise. -/
@[ext] theorem ext {γ₁ γ₂ : Nucleus A} (h : ∀ x : A, γ₁ x = γ₂ x) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

@[simp, grind =] theorem toFun_eq_coe (γ : Nucleus A) : γ.toFun = ⇑γ := rfl

@[simp, grind =] theorem mk_apply (f : A → A) (h₁ : ∀ x, x ≤ f x) (h₂ : Monotone f)
    (h₃ : ∀ x, f (f x) = f x) (h₄ : ∀ x y, f x * f y ≤ f (x * y)) (x : A) :
    (mk f h₁ h₂ h₃ h₄) x = f x := rfl

/-- Inflationarity `(N1)`: `x ≤ γ x`. -/
theorem le_apply (γ : Nucleus A) (x : A) : x ≤ γ x := γ.le_apply' x

/-- Monotonicity `(N2)` of a nucleus `γ`. -/
theorem monotone (γ : Nucleus A) : Monotone γ := γ.monotone'

@[simp, grind =] theorem apply_apply (γ : Nucleus A) (x : A) : γ (γ x) = γ x := γ.idempotent' x

/-- Submultiplicativity `(N4)`: `γ x * γ y ≤ γ (x * y)`. -/
theorem mul_le (γ : Nucleus A) (x y : A) : γ x * γ y ≤ γ (x * y) := γ.mul_le' x y

@[simp, grind =] theorem map_one (γ : Nucleus A) : γ 1 = 1 :=
  le_antisymm (le_one _) (γ.le_apply 1)

@[simp, grind =] theorem map_top (γ : Nucleus A) : γ ⊤ = ⊤ := by rw [top_eq_one, γ.map_one]

@[simp, grind =] theorem apply_mul_left (γ : Nucleus A) (x y : A) : γ (γ x * y) = γ (x * y) :=
  le_antisymm
    ((γ.monotone ((mul_le_mul_left (γ.le_apply y) (γ x)).trans (γ.mul_le x y))).trans
      (γ.apply_apply _).le)
    (γ.monotone (mul_le_mul_right (γ.le_apply x) y))

@[simp, grind =] theorem apply_mul_right (γ : Nucleus A) (x y : A) : γ (x * γ y) = γ (x * y) := by
  rw [mul_comm x (γ y), γ.apply_mul_left, mul_comm y x]

/-- Any implication into a `γ`-closed element is itself `γ`-closed:
`γ y = y → γ (x ⇝ y) = x ⇝ y`. -/
theorem apply_imp_eq (γ : Nucleus A) {x y : A} (hy : γ y = y) : γ (x ⇝ y) = (x ⇝ y) :=
  le_antisymm
    (le_imp_iff.mpr <| calc
      γ (x ⇝ y) * x ≤ γ (x ⇝ y) * γ x := mul_le_mul_left (γ.le_apply x) _
      _ ≤ γ ((x ⇝ y) * x) := γ.mul_le _ _
      _ ≤ γ y := γ.monotone (imp_mul_le x y)
      _ = y := hy)
    (γ.le_apply _)

/-- Nucleus residuation identity `(γ x ⇝ γ y) = (x ⇝ γ y)`. -/
theorem apply_imp_apply (γ : Nucleus A) (x y : A) : (γ x ⇝ γ y) = (x ⇝ γ y) :=
  le_antisymm (imp_le_imp_right (γ.le_apply x) (γ y))
    (le_imp_iff.mpr <| calc
      (x ⇝ γ y) * γ x ≤ γ (x ⇝ γ y) * γ x := mul_le_mul_right (γ.le_apply _) _
      _ ≤ γ ((x ⇝ γ y) * x) := γ.mul_le _ _
      _ ≤ γ (γ y) := γ.monotone (imp_mul_le x (γ y))
      _ = γ y := γ.apply_apply y)

/-- Binary meets of `γ`-closed elements remain `γ`-closed:
`γ x = x → γ y = y → γ (x ⊓ y) = x ⊓ y`. -/
theorem apply_inf_eq (γ : Nucleus A) {x y : A} (hx : γ x = x) (hy : γ y = y) :
    γ (x ⊓ y) = x ⊓ y :=
  le_antisymm
    (le_inf ((γ.monotone inf_le_left).trans hx.le) ((γ.monotone inf_le_right).trans hy.le))
    (γ.le_apply _)

/-- The *nucleus image* `A_γ = {x : A // γ x = x}` of fixed points of a nucleus `γ`. -/
@[expose] def Image (γ : Nucleus A) : Type _ := {x : A // γ x = x}

namespace Image
/-- Coercion from the nucleus image `γ.Image` to the ambient hoop `A`. -/
instance instCoeOut (γ : Nucleus A) : CoeOut γ.Image A := ⟨Subtype.val⟩

/-- Extensionality on `γ.Image`. -/
@[ext] theorem ext {γ : Nucleus A} {x y : γ.Image} (h : (x : A) = (y : A)) : x = y := Subtype.ext h

/-- Finiteness is inherited by `γ.Image` when `A` is finite. -/
instance instFinite (γ : Nucleus A) [Finite A] : Finite γ.Image := Subtype.finite

/-- Decidable equality on `γ.Image` when `A` has decidable equality. -/
instance instDecidableEq (γ : Nucleus A) [DecidableEq A] : DecidableEq γ.Image :=
  fun x y ↦ decidable_of_iff ((x : A) = (y : A)) ⟨ext, congrArg Subtype.val⟩

/-- Canonical hoop structure on `γ.Image` with unit `1`, multiplication `x * y = γ (x * y)`,
implication `x ⇝ y`, meet `x ⊓ y`, and natural order inherited from `A`. -/
instance instHoop (γ : Nucleus A) : Hoop γ.Image :=
  let semi : SemilatticeInf γ.Image :=
    { le x y := x.1 ≤ y.1, le_refl x := le_refl x.1, le_trans _ _ _ := le_trans
      le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
      inf x y := ⟨x.1 ⊓ y.1, γ.apply_inf_eq x.2 y.2⟩
      inf_le_left _ _ := inf_le_left, inf_le_right _ _ := inf_le_right, le_inf _ _ _ := le_inf }
  { toCommMonoid :=
      { one := ⟨1, γ.map_one⟩, mul x y := ⟨γ (x.1 * y.1), γ.apply_apply _⟩
        mul_assoc x y z := Subtype.ext <| by
          change γ (γ (x.1 * y.1) * z.1) = γ (x.1 * γ (y.1 * z.1))
          rw [γ.apply_mul_left, γ.apply_mul_right, mul_assoc]
        one_mul x := Subtype.ext <| by change γ (1 * x.1) = x.1; rw [one_mul, x.2]
        mul_one x := Subtype.ext <| by change γ (x.1 * 1) = x.1; rw [mul_one, x.2]
        mul_comm x y := Subtype.ext <| congrArg γ (mul_comm x.1 y.1) }
    toSemilatticeInf := semi
    toOrderTop := { top := ⟨⊤, top_eq_one (A := A) ▸ γ.map_one⟩, le_top _ := le_top }
    imp x y := ⟨x.1 ⇝ y.1, γ.apply_imp_eq y.2⟩, imp_self x := Subtype.ext (Hoop.imp_self x.1)
    mul_imp x y z := Subtype.ext <| by
      change γ (x.1 * y.1) ⇝ z.1 = x.1 ⇝ (y.1 ⇝ z.1)
      rw [← z.2, γ.apply_imp_apply, z.2, Hoop.mul_imp]
    mul_imp_comm x y := Subtype.ext <| by
      change γ (x.1 * (x.1 ⇝ y.1)) = γ (y.1 * (y.1 ⇝ x.1)); rw [Hoop.mul_imp_comm]
    le_iff_eq_imp x y :=
      (Hoop.le_iff_eq_imp x.1 y.1).trans ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    top_eq_one := Subtype.ext Hoop.top_eq_one
    inf_eq_mul_imp x y := Subtype.ext <| by
      change x.1 ⊓ y.1 = γ (x.1 * (x.1 ⇝ y.1))
      rw [← Hoop.inf_eq_mul_imp, γ.apply_inf_eq x.2 y.2] }

/-- `γ.Image` is inhabited by `1`. -/
instance instInhabited (γ : Nucleus A) : Inhabited γ.Image := ⟨1⟩

@[simp] theorem coe_mk {γ : Nucleus A} (x : A) (hx : γ x = x) :
    ((⟨x, hx⟩ : γ.Image) : A) = x := rfl

@[simp] theorem coe_one (γ : Nucleus A) : ((1 : γ.Image) : A) = 1 := rfl

@[simp] theorem coe_top (γ : Nucleus A) : ((⊤ : γ.Image) : A) = ⊤ := rfl

@[simp, grind =] theorem coe_mul {γ : Nucleus A} (x y : γ.Image) :
    ((x * y : γ.Image) : A) = γ ((x : A) * y) := rfl

@[simp, grind =] theorem coe_imp {γ : Nucleus A} (x y : γ.Image) :
    ((x ⇝ y : γ.Image) : A) = ((x : A) ⇝ y) := rfl

@[simp, grind =] theorem coe_inf {γ : Nucleus A} (x y : γ.Image) :
    ((x ⊓ y : γ.Image) : A) = (x : A) ⊓ y := rfl

/-- Natural order comparison on constructor elements of `γ.Image`. -/
@[grind =] theorem mk_le_mk {γ : Nucleus A} {x y : A} {hx : γ x = x} {hy : γ y = y} :
    (⟨x, hx⟩ : γ.Image) ≤ ⟨y, hy⟩ ↔ x ≤ y := Iff.rfl

@[simp, grind =] theorem coe_le_coe {γ : Nucleus A} {x y : γ.Image} :
    (x : A) ≤ (y : A) ↔ x ≤ y := Iff.rfl
end Image
end Nucleus

/-! ### Non-Vacuity Witnesses on `Bool × Bool` -/

/-- Non-vacuity witness: `(HoopHom.fst Bool Bool).ker` on `Bool × Bool` is strictly larger than
`⊥ = {1}` (`(true, false)` belongs to the kernel and differs from `(true, true)`). -/
theorem ker_fst_bool_ne_bot : (HoopHom.fst Bool Bool).ker ≠ ⊥ :=
  Filter.ne_bot_iff.mpr ⟨(true, false), rfl, by decide⟩

/-- Non-vacuity witness: `(HoopHom.fst Bool Bool).ker` on `Bool × Bool` is a proper filter (`≠ ⊤`,
since `(false, true)` does not belong to the kernel). -/
theorem ker_fst_bool_ne_top : (HoopHom.fst Bool Bool).ker ≠ ⊤ := fun h ↦ by
  have hm : (false, true) ∈ (HoopHom.fst Bool Bool).ker := h ▸ Filter.mem_top _
  cases HoopHom.mem_ker_iff.mp hm

/-- Joint non-vacuity witness: `(HoopHom.fst Bool Bool)` is a filter homomorphism on `Bool × Bool`
whose kernel filter is both nontrivial (`≠ ⊥`) and proper (`≠ ⊤`). -/
theorem isFilterHom_and_proper_nontrivial_ker_fst_bool :
    (HoopHom.fst Bool Bool).IsFilterHom ∧
      (HoopHom.fst Bool Bool).ker ≠ ⊥ ∧ (HoopHom.fst Bool Bool).ker ≠ ⊤ :=
  ⟨HoopHom.isFilterHom_of_surjective fun b ↦ ⟨(b, true), rfl⟩,
   ker_fst_bool_ne_bot, ker_fst_bool_ne_top⟩

end Hoop

end PaperLib
