module

public import PaperLib.CategoryTheory.Groupoid.PartialCategory
public import PaperLib.GroupTheory.Semigroup.Ehresmann.Basic
public import Mathlib.Order.Atoms

/-!
# Subset Ehresmann Monoids, Boolean Ehresmann Monoids, and Partial Isometries

Algebraic and order-theoretic infrastructure for subset Ehresmann monoids of partial
categories (Lawson 1991, *Semigroups and ordered categories. I. The reduced case*, J. Algebra
**141**, 422–462; Lawson 1998, *Inverse Semigroups: The Theory of Partial Symmetries*;
Gomes–Gould 2001, *Fundamental Ehresmann semigroups*, Semigroup Forum **63**, 11–33):

1. **Subset Ehresmann monoid on a `PartialCategory`**: complex product
   `PaperLib.CategoryTheory.PartialCategory.subsetMul`, unit `𝒞.identities`, domain/range
   projections `𝒞.dom '' A` and `𝒞.ran '' A`,
   `PaperLib.CategoryTheory.PartialCategory.subsetEhresmannMonoid`, the binary-relation
   specialization `PaperLib.CategoryTheory.PartialCategory.pairSubsetEhresmannMonoid` together
   with its isomorphism `PaperLib.CategoryTheory.PartialCategory.pairSubsetEquivRelMonoid` onto
   `PaperLib.Semigroup.RelMonoid X`, and characterizations of
   `PaperLib.EhresmannSemigroup.IsDeterministic` and
   `PaperLib.EhresmannSemigroup.IsCodeterministic` in `Set C`.
2. **Boolean Ehresmann monoids**: `PaperLib.BooleanEhresmannMonoid` and
   `PaperLib.ZeroBooleanEhresmannMonoid`, a separating `[Nontrivial]` witness on `Bool × Bool`
   where `⊥ * a ≠ ⊥` and an atom fails to have an atomic `starOp`, order/projection properties,
   the induced `BooleanAlgebra` on `PaperLib.EhresmannSemigroup.Projection M`, and
   `PaperLib.CategoryTheory.PartialCategory.subsetZeroBooleanEhresmannMonoid`.
3. **Partial isometries**: `PaperLib.BooleanEhresmannMonoid.IsPartialIsometry`, order-ideal
   closure, bideterminism, atomicity in `PaperLib.ZeroBooleanEhresmannMonoid`, subset
   characterization in `Set C`, multiplicative closure, the restriction monoid
   `PaperLib.CategoryTheory.PartialCategory.PartialIsometries`, and the `InverseMonoid` instance
   on `PartialIsometries 𝒢.toPartialCategory` for a `PartialGroupoid` matching
   `PaperLib.InverseMonoid.toEhresmannMonoid`.

## Main declarations

- `PaperLib.CategoryTheory.PartialCategory.subsetMul`,
  `PaperLib.CategoryTheory.PartialCategory.mem_subsetMul_iff`,
  `PaperLib.CategoryTheory.PartialCategory.subsetMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.subsetEhresmannMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.projections_subsetEhresmannMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.pairSubsetEhresmannMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.relMonoidEhresmannMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.pairSubsetEquivRelMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.isDeterministic_subset_iff`,
  `PaperLib.CategoryTheory.PartialCategory.isCodeterministic_subset_iff`.
- `PaperLib.BooleanEhresmannMonoid`, `PaperLib.ZeroBooleanEhresmannMonoid`,
  `PaperLib.BooleanEhresmannMonoid.exists_booleanEhresmannMonoid_not_bot_mul`,
  `PaperLib.BooleanEhresmannMonoid.mul_mono_of_le`,
  `PaperLib.BooleanEhresmannMonoid.starOp_mono_of_le_bool`,
  `PaperLib.BooleanEhresmannMonoid.plusOp_mono_of_le_bool`,
  `PaperLib.BooleanEhresmannMonoid.starOp_top`,
  `PaperLib.BooleanEhresmannMonoid.plusOp_top`,
  `PaperLib.BooleanEhresmannMonoid.projections_mul_eq_inf`,
  `PaperLib.BooleanEhresmannMonoid.projection_le_iff_coe_le`,
  `PaperLib.BooleanEhresmannMonoid.instBooleanAlgebraProjection`,
  `PaperLib.CategoryTheory.PartialCategory.subsetZeroBooleanEhresmannMonoid`,
  `PaperLib.CategoryTheory.PartialCategory.subsetBooleanEhresmannMonoid`.
- `PaperLib.BooleanEhresmannMonoid.IsPartialIsometry`,
  `PaperLib.BooleanEhresmannMonoid.IsPartialIsometry.of_le`,
  `PaperLib.BooleanEhresmannMonoid.IsPartialIsometry.isBideterministic`,
  `PaperLib.BooleanEhresmannMonoid.isPartialIsometry_of_isAtom`,
  `PaperLib.CategoryTheory.PartialCategory.isPartialIsometry_subset_iff`,
  `PaperLib.BooleanEhresmannMonoid.IsPartialIsometry.mul_subset`,
  `PaperLib.CategoryTheory.PartialCategory.PartialIsometries`,
  `PaperLib.CategoryTheory.PartialCategory.instMonoidPartialIsometries`,
  `PaperLib.CategoryTheory.PartialCategory.instEhresmannMonoidPartialIsometries`,
  `PaperLib.CategoryTheory.PartialCategory.instIsRestrictionSemigroupPartialIsometries`,
  `PaperLib.CategoryTheory.PartialGroupoid.instInverseMonoidPartialIsometries`,
  `PaperLib.CategoryTheory.PartialGroupoid.toEhresmannMonoid_partialIsometries_eq`.

## References

- G. M. S. Gomes and V. Gould, *Fundamental Ehresmann semigroups*, Semigroup Forum **63** (2001),
  no. 1, 11–33.
- M. V. Lawson, *Semigroups and ordered categories. I. The reduced case*, J. Algebra **141**
  (1991), no. 2, 422–462.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

universe u

namespace PaperLib

/-! ### 1. Subset Ehresmann Monoid on a `PartialCategory` -/

namespace CategoryTheory
namespace PartialCategory

section SubsetOps

open _root_.CategoryTheory.PartialCategory (mem_identities_iff)

variable {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C)

/-- Complex (subset) multiplication $A \cdot B = \{z \in C \mid \exists a \in A, b \in B,\,
a b = z\}$ in a partial category `𝒞`. -/
@[expose]
def subsetMul (A B : Set C) : Set C :=
  {z : C | ∃ a ∈ A, ∃ b ∈ B, 𝒞.comp? a b = some z}

/-- Definitional formula for `PartialCategory.subsetMul`. -/
lemma subsetMul_def (A B : Set C) :
    subsetMul 𝒞 A B = {z : C | ∃ a ∈ A, ∃ b ∈ B, 𝒞.comp? a b = some z} := rfl

/-- Membership characterization for `PartialCategory.subsetMul`. -/
@[grind =] theorem mem_subsetMul_iff {A B : Set C} {z : C} :
    z ∈ subsetMul 𝒞 A B ↔ ∃ a ∈ A, ∃ b ∈ B, 𝒞.comp? a b = some z := Iff.rfl

private theorem subsetMul_assoc (A B D : Set C) :
    subsetMul 𝒞 (subsetMul 𝒞 A B) D = subsetMul 𝒞 A (subsetMul 𝒞 B D) := by
  ext z
  simp only [mem_subsetMul_iff]
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, hab⟩, d, hd, habd⟩
    have hassoc := 𝒞.comp?_assoc a b d
    rw [hab, Option.bind_some, habd] at hassoc
    cases hbd : 𝒞.comp? b d with
    | none => rw [hbd, Option.bind_none] at hassoc; cases hassoc
    | some bd =>
        rw [hbd, Option.bind_some] at hassoc
        exact ⟨a, ha, bd, ⟨b, hb, d, hd, hbd⟩, hassoc⟩
  · rintro ⟨a, ha, bd, ⟨b, hb, d, hd, hbd⟩, habd⟩
    have hassoc := 𝒞.comp?_assoc a b d
    rw [hbd, Option.bind_some, habd] at hassoc
    cases hab : 𝒞.comp? a b with
    | none => rw [hab, Option.bind_none] at hassoc; cases hassoc
    | some ab =>
        rw [hab, Option.bind_some] at hassoc
        exact ⟨ab, ⟨a, ha, b, hb, hab⟩, d, hd, hassoc.symm⟩

private lemma eq_of_isIdentity_comp?_left {e a z : C} (he : 𝒞.IsIdentity e)
    (hea : 𝒞.comp? e a = some z) : z = a :=
  have hc : 𝒞.Comp e a := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hea⟩
  (𝒞.comp_eq_of_comp?_eq_some hea hc).symm.trans (𝒞.comp_left_of_isIdentity he hc)

private lemma eq_of_isIdentity_comp?_right {a e z : C} (he : 𝒞.IsIdentity e)
    (hae : 𝒞.comp? a e = some z) : z = a :=
  have hc : 𝒞.Comp a e := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hae⟩
  (𝒞.comp_eq_of_comp?_eq_some hae hc).symm.trans (𝒞.comp_right_of_isIdentity he hc)

private theorem identities_subsetMul (A : Set C) : subsetMul 𝒞 𝒞.identities A = A := by
  ext z; simp only [mem_subsetMul_iff, mem_identities_iff]
  exact ⟨fun ⟨_, he, a, ha, hea⟩ ↦ eq_of_isIdentity_comp?_left 𝒞 he hea ▸ ha,
    fun hz ↦ ⟨𝒞.ran z, 𝒞.isIdentity_ran z, z, hz, by simp⟩⟩

private theorem subsetMul_identities (A : Set C) : subsetMul 𝒞 A 𝒞.identities = A := by
  ext z; simp only [mem_subsetMul_iff, mem_identities_iff]
  exact ⟨fun ⟨a, ha, _, he, hae⟩ ↦ eq_of_isIdentity_comp?_right 𝒞 he hae ▸ ha,
    fun hz ↦ ⟨z, hz, 𝒞.dom z, 𝒞.isIdentity_dom z, by simp⟩⟩

/-- The subset product of two subsets of `𝒞.identities` is their intersection. -/
theorem subsetMul_eq_inter_of_subset_identities {E F : Set C}
    (hE : E ⊆ 𝒞.identities) (hF : F ⊆ 𝒞.identities) :
    subsetMul 𝒞 E F = E ∩ F := by
  ext z; simp only [mem_subsetMul_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨e, he, f, hf, hef⟩ ↦ ?_, fun ⟨hzE, hzF⟩ ↦
    ⟨z, hzE, z, hzF, 𝒞.comp?_self_of_isIdentity (hE hzE)⟩⟩
  have heq : e = f := 𝒞.eq_of_isIdentity_comp (hE he) (hF hf)
    (𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hef⟩)
  subst heq
  have hz : z = e := by simpa [𝒞.comp?_self_of_isIdentity (hE he)] using hef.symm
  exact ⟨hz ▸ he, hz ▸ hf⟩

private theorem dom_image_eq_of_subset_identities {E : Set C} (hE : E ⊆ 𝒞.identities) :
    𝒞.dom '' E = E := by
  ext e; exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ (hE hx : 𝒞.dom x = x).symm ▸ hx, fun he ↦ ⟨e, he, hE he⟩⟩

private theorem ran_image_eq_of_subset_identities {E : Set C} (hE : E ⊆ 𝒞.identities) :
    𝒞.ran '' E = E := by
  ext e; exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ (𝒞.isIdentity_iff_ran_eq.mp (hE hx)).symm ▸ hx,
    fun he ↦ ⟨e, he, 𝒞.isIdentity_iff_ran_eq.mp (hE he)⟩⟩

private theorem subsetMul_dom_image (A : Set C) : subsetMul 𝒞 A (𝒞.dom '' A) = A := by
  ext z; simp only [mem_subsetMul_iff, Set.mem_image]
  exact ⟨fun ⟨a, ha, _, ⟨b, _, hbe⟩, hae⟩ ↦
      eq_of_isIdentity_comp?_right 𝒞 (hbe ▸ 𝒞.isIdentity_dom b) hae ▸ ha,
    fun hz ↦ ⟨z, hz, 𝒞.dom z, ⟨z, hz, rfl⟩, by simp⟩⟩

private theorem ran_image_subsetMul (A : Set C) : subsetMul 𝒞 (𝒞.ran '' A) A = A := by
  ext z; simp only [mem_subsetMul_iff, Set.mem_image]
  exact ⟨fun ⟨_, ⟨b, _, hbe⟩, a, ha, hea⟩ ↦
      eq_of_isIdentity_comp?_left 𝒞 (hbe ▸ 𝒞.isIdentity_ran b) hea ▸ ha,
    fun hz ↦ ⟨𝒞.ran z, ⟨z, hz, rfl⟩, z, hz, by simp⟩⟩

private theorem dom_image_subsetMul_dom_image (A B : Set C) :
    𝒞.dom '' subsetMul 𝒞 (𝒞.dom '' A) B = 𝒞.dom '' subsetMul 𝒞 A B := by
  ext d
  simp only [Set.mem_image, mem_subsetMul_iff]
  constructor
  · rintro ⟨z, ⟨_, ⟨a, ha, rfl⟩, b, hb, hcomp⟩, rfl⟩
    have hc : 𝒞.Comp (𝒞.dom a) b := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hcomp⟩
    have hzb : z = b :=
      (𝒞.comp_eq_of_comp?_eq_some hcomp hc).symm.trans (𝒞.comp_left_of_isIdentity (by simp) hc)
    have hdab : 𝒞.Comp a b :=
      𝒞.comp_iff_dom_eq_ran.mpr (𝒞.ran_unique (𝒞.isIdentity_dom a) hc)
    obtain ⟨w, hw⟩ := 𝒞.comp_iff_exists_comp?_eq_some.mp hdab
    exact ⟨w, ⟨a, ha, b, hb, hw⟩, (𝒞.dom_comp hw).trans (congrArg 𝒞.dom hzb.symm)⟩
  · rintro ⟨w, ⟨a, ha, b, hb, hw⟩, rfl⟩
    have hc : 𝒞.Comp a b := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨w, hw⟩
    have hcomp : 𝒞.comp? (𝒞.dom a) b = some b := by
      rw [𝒞.comp_iff_dom_eq_ran.mp hc]; exact 𝒞.comp?_ran_self b
    exact ⟨b, ⟨𝒞.dom a, ⟨a, ha, rfl⟩, b, hb, hcomp⟩, (𝒞.dom_comp hw).symm⟩

private theorem ran_image_subsetMul_ran_image (A B : Set C) :
    𝒞.ran '' subsetMul 𝒞 A (𝒞.ran '' B) = 𝒞.ran '' subsetMul 𝒞 A B := by
  ext r
  simp only [Set.mem_image, mem_subsetMul_iff]
  constructor
  · rintro ⟨z, ⟨a, ha, _, ⟨b, hb, rfl⟩, hcomp⟩, rfl⟩
    have hc : 𝒞.Comp a (𝒞.ran b) := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hcomp⟩
    have hza : z = a :=
      (𝒞.comp_eq_of_comp?_eq_some hcomp hc).symm.trans (𝒞.comp_right_of_isIdentity (by simp) hc)
    have hdab : 𝒞.Comp a b :=
      𝒞.comp_iff_dom_eq_ran.mpr (𝒞.dom_unique (𝒞.isIdentity_ran b) hc).symm
    obtain ⟨w, hw⟩ := 𝒞.comp_iff_exists_comp?_eq_some.mp hdab
    exact ⟨w, ⟨a, ha, b, hb, hw⟩, (𝒞.ran_comp hw).trans (congrArg 𝒞.ran hza.symm)⟩
  · rintro ⟨w, ⟨a, ha, b, hb, hw⟩, rfl⟩
    have hc : 𝒞.Comp a b := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨w, hw⟩
    have hcomp : 𝒞.comp? a (𝒞.ran b) = some a := by
      rw [← 𝒞.comp_iff_dom_eq_ran.mp hc]; exact 𝒞.comp?_self_dom a
    exact ⟨a, ⟨a, ha, 𝒞.ran b, ⟨b, hb, rfl⟩, hcomp⟩, (𝒞.ran_comp hw).symm⟩

/-- The monoid structure on `Set C` induced by complex multiplication `subsetMul 𝒞` and unit
`𝒞.identities`. -/
@[expose, instance_reducible]
def subsetMonoid : _root_.Monoid (Set C) where
  mul := subsetMul 𝒞
  mul_assoc := by exact subsetMul_assoc 𝒞
  one := 𝒞.identities
  one_mul := by exact identities_subsetMul 𝒞
  mul_one := by exact subsetMul_identities 𝒞

theorem subsetMonoid_mul (A B : Set C) :
    @Mul.mul (Set C) (subsetMonoid 𝒞).toMul A B = subsetMul 𝒞 A B := rfl

theorem subsetMonoid_one :
    @One.one (Set C) (subsetMonoid 𝒞).toOne = 𝒞.identities := rfl

/-- The power set `Set C` of a partial category `𝒞 : PartialCategory C` forms an Ehresmann monoid
under subset multiplication `subsetMul 𝒞`, identity `𝒞.identities`, `starOp A = 𝒞.dom '' A`,
and `plusOp A = 𝒞.ran '' A`. -/
@[expose, instance_reducible]
def subsetEhresmannMonoid : @EhresmannMonoid (Set C) (subsetMonoid 𝒞) :=
  let _ := subsetMonoid 𝒞
  let i := @EhresmannSemigroup.ofSubset (Set C) (subsetMonoid 𝒞).toSemigroup
    {E : Set C | E ⊆ 𝒞.identities}
    (fun A ↦ ⟨𝒞.dom '' A, fun _ ⟨x, _, hx⟩ ↦ hx ▸ 𝒞.dom_mem_identities x⟩)
    (fun A ↦ ⟨𝒞.ran '' A, fun _ ⟨x, _, hx⟩ ↦ hx ▸ 𝒞.ran_mem_identities x⟩)
    (fun E F hE hF ↦ by
      change subsetMul 𝒞 E F ⊆ 𝒞.identities
      rw [subsetMul_eq_inter_of_subset_identities 𝒞 hE hF]; exact Set.inter_subset_left.trans hE)
    (fun E F hE hF ↦ by
      change subsetMul 𝒞 E F = subsetMul 𝒞 F E
      rw [subsetMul_eq_inter_of_subset_identities 𝒞 hE hF,
        subsetMul_eq_inter_of_subset_identities 𝒞 hF hE, Set.inter_comm])
    (fun _ hE ↦ by exact dom_image_eq_of_subset_identities 𝒞 hE)
    (fun _ hE ↦ by exact ran_image_eq_of_subset_identities 𝒞 hE)
    (by exact subsetMul_dom_image 𝒞) (by exact ran_image_subsetMul 𝒞)
    (fun A B ↦ Subtype.ext (by exact dom_image_subsetMul_dom_image 𝒞 A B))
    (fun A B ↦ Subtype.ext (by exact ran_image_subsetMul_ran_image 𝒞 A B))
  { toEhresmannSemigroup := i }

theorem starOp_subsetEhresmannMonoid (A : Set C) :
    @EhresmannSemigroup.starOp (Set C) (subsetMonoid 𝒞).toSemigroup
      (subsetEhresmannMonoid 𝒞).toEhresmannSemigroup A = 𝒞.dom '' A := rfl

theorem plusOp_subsetEhresmannMonoid (A : Set C) :
    @EhresmannSemigroup.plusOp (Set C) (subsetMonoid 𝒞).toSemigroup
      (subsetEhresmannMonoid 𝒞).toEhresmannSemigroup A = 𝒞.ran '' A := rfl

/-- The projections of `subsetEhresmannMonoid 𝒞` are precisely the subsets of
`𝒞.identities`. -/
theorem projections_subsetEhresmannMonoid :
    @EhresmannSemigroup.projections (Set C) (subsetMonoid 𝒞).toSemigroup
      (subsetEhresmannMonoid 𝒞).toEhresmannSemigroup = {E : Set C | E ⊆ 𝒞.identities} := by
  ext E
  refine ⟨fun hE x hx ↦ ?_, fun hE ↦ dom_image_eq_of_subset_identities 𝒞 hE⟩
  have hstar : 𝒞.dom '' E = E := hE
  obtain ⟨y, _, rfl⟩ := hstar.symm ▸ hx
  exact 𝒞.dom_mem_identities y

/-- Characterization of deterministic subsets in `Set C`: `A` is deterministic iff arrows in `A`
with the same domain also have the same range. -/
theorem isDeterministic_subset_iff (A : Set C) :
    @EhresmannSemigroup.IsDeterministic (Set C) (subsetMonoid 𝒞).toSemigroup
        (subsetEhresmannMonoid 𝒞).toEhresmannSemigroup A ↔
      ∀ a ∈ A, ∀ b ∈ A, 𝒞.dom a = 𝒞.dom b → 𝒞.ran a = 𝒞.ran b := by
  let _ := subsetMonoid 𝒞
  let _ := subsetEhresmannMonoid 𝒞
  rw [EhresmannSemigroup.isDeterministic_iff, projections_subsetEhresmannMonoid 𝒞]
  refine ⟨fun hdet a ha b hb hdom ↦ ?_, fun hfun E hE ↦ ?_⟩
  · have hsub : ({𝒞.ran b} : Set C) ⊆ 𝒞.identities :=
      Set.singleton_subset_iff.mpr (𝒞.ran_mem_identities b)
    have hb_mem : b ∈ subsetMul 𝒞 ({𝒞.ran b} : Set C) A :=
      ⟨𝒞.ran b, rfl, b, hb, 𝒞.comp?_ran_self b⟩
    have ha_mem : a ∈ subsetMul 𝒞 A (𝒞.dom '' subsetMul 𝒞 ({𝒞.ran b} : Set C) A) :=
      ⟨a, ha, 𝒞.dom b, ⟨b, hb_mem, rfl⟩, hdom ▸ 𝒞.comp?_self_dom a⟩
    change a ∈ A * EhresmannSemigroup.starOp ({𝒞.ran b} * A) at ha_mem
    rw [← hdet {𝒞.ran b} hsub] at ha_mem
    obtain ⟨_, rfl, x, _, hxa⟩ := ha_mem
    have hc : 𝒞.Comp (𝒞.ran b) x := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨a, hxa⟩
    have hax : a = x := eq_of_isIdentity_comp?_left 𝒞 (by simp) hxa
    exact (𝒞.ran_unique (𝒞.isIdentity_ran b) (hax ▸ hc)).symm
  · ext z
    change z ∈ subsetMul 𝒞 E A ↔ z ∈ subsetMul 𝒞 A (𝒞.dom '' subsetMul 𝒞 E A)
    simp only [mem_subsetMul_iff, Set.mem_image]
    constructor
    · rintro ⟨e, he, a, ha, hea⟩
      have hza : z = a := eq_of_isIdentity_comp?_left 𝒞 (hE he) hea
      exact ⟨z, hza ▸ ha, 𝒞.dom z, ⟨z, ⟨e, he, a, ha, hea⟩, rfl⟩, 𝒞.comp?_self_dom z⟩
    · rintro ⟨a, ha, _, ⟨b, ⟨e, he, c, hc, hec⟩, rfl⟩, had⟩
      have hbc : b = c := eq_of_isIdentity_comp?_left 𝒞 (hE he) hec
      have he_ran : e = 𝒞.ran b := hbc ▸ 𝒞.ran_unique (hE he)
        (𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨b, hec⟩)
      have hza : z = a := eq_of_isIdentity_comp?_right 𝒞 (𝒞.isIdentity_dom b) had
      have hdom_ab : 𝒞.dom a = 𝒞.dom b :=
        (𝒞.dom_unique (𝒞.isIdentity_dom b)
          (𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, had⟩)).symm
      have hran_ab : 𝒞.ran a = 𝒞.ran b := hfun a ha b (hbc ▸ hc) hdom_ab
      exact ⟨e, he, z, hza ▸ ha, by rw [hza, he_ran, ← hran_ab]; exact 𝒞.comp?_ran_self a⟩

/-- Characterization of codeterministic subsets in `Set C`: `A` is codeterministic iff arrows in
`A` with the same range also have the same domain. -/
theorem isCodeterministic_subset_iff (A : Set C) :
    @EhresmannSemigroup.IsCodeterministic (Set C) (subsetMonoid 𝒞).toSemigroup
        (subsetEhresmannMonoid 𝒞).toEhresmannSemigroup A ↔
      ∀ a ∈ A, ∀ b ∈ A, 𝒞.ran a = 𝒞.ran b → 𝒞.dom a = 𝒞.dom b := by
  let _ := subsetMonoid 𝒞
  let _ := subsetEhresmannMonoid 𝒞
  rw [EhresmannSemigroup.isCodeterministic_iff, projections_subsetEhresmannMonoid 𝒞]
  refine ⟨fun hcod a ha b hb hran ↦ ?_, fun hfun E hE ↦ ?_⟩
  · have hsub : ({𝒞.dom b} : Set C) ⊆ 𝒞.identities :=
      Set.singleton_subset_iff.mpr (𝒞.dom_mem_identities b)
    have hb_mem : b ∈ subsetMul 𝒞 A ({𝒞.dom b} : Set C) :=
      ⟨b, hb, 𝒞.dom b, rfl, 𝒞.comp?_self_dom b⟩
    have ha_mem : a ∈ subsetMul 𝒞 (𝒞.ran '' subsetMul 𝒞 A ({𝒞.dom b} : Set C)) A :=
      ⟨𝒞.ran b, ⟨b, hb_mem, rfl⟩, a, ha, hran ▸ 𝒞.comp?_ran_self a⟩
    change a ∈ EhresmannSemigroup.plusOp (A * {𝒞.dom b}) * A at ha_mem
    rw [← hcod {𝒞.dom b} hsub] at ha_mem
    obtain ⟨x, _, _, rfl, hxa⟩ := ha_mem
    have hc : 𝒞.Comp x (𝒞.dom b) := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨a, hxa⟩
    have hax : a = x := eq_of_isIdentity_comp?_right 𝒞 (by simp) hxa
    exact (𝒞.dom_unique (𝒞.isIdentity_dom b) (hax ▸ hc)).symm
  · ext z
    change z ∈ subsetMul 𝒞 A E ↔ z ∈ subsetMul 𝒞 (𝒞.ran '' subsetMul 𝒞 A E) A
    simp only [mem_subsetMul_iff, Set.mem_image]
    constructor
    · rintro ⟨a, ha, e, he, hae⟩
      have hza : z = a := eq_of_isIdentity_comp?_right 𝒞 (hE he) hae
      exact ⟨𝒞.ran z, ⟨z, ⟨a, ha, e, he, hae⟩, rfl⟩, z, hza ▸ ha, 𝒞.comp?_ran_self z⟩
    · rintro ⟨_, ⟨b, ⟨c, hc, e, he, hce⟩, rfl⟩, a, ha, hra⟩
      have hbc : b = c := eq_of_isIdentity_comp?_right 𝒞 (hE he) hce
      have he_dom : e = 𝒞.dom b := hbc ▸ 𝒞.dom_unique (hE he)
        (𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨b, hce⟩)
      have hza : z = a := eq_of_isIdentity_comp?_left 𝒞 (𝒞.isIdentity_ran b) hra
      have hran_ab : 𝒞.ran a = 𝒞.ran b :=
        (𝒞.ran_unique (𝒞.isIdentity_ran b)
          (𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hra⟩)).symm
      have hdom_ab : 𝒞.dom a = 𝒞.dom b := hfun a ha b (hbc ▸ hc) hran_ab
      exact ⟨z, hza ▸ ha, e, he, by rw [hza, he_dom, ← hdom_ab]; exact 𝒞.comp?_self_dom a⟩

end SubsetOps

section PairSubset

open _root_.CategoryTheory.PartialCategory
  (pair pair_comp?_eq pair_comp?_of_eq pair_comp?_of_ne)

/-- The Ehresmann monoid of binary relations `Set (X × X)` induced by `PartialCategory.pair X`. -/
@[expose, instance_reducible]
noncomputable def pairSubsetEhresmannMonoid (X : Type u) :
    @EhresmannMonoid (Set (X × X)) (subsetMonoid (pair X)) :=
  subsetEhresmannMonoid (pair X)

/-- Characterization of relational composition in `pairSubsetEhresmannMonoid X`. -/
theorem mem_pairSubsetMul_iff {X : Type u} {R S : Set (X × X)} {p : X × X} :
    p ∈ subsetMul (pair X) R S ↔ ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S := by
  simp only [mem_subsetMul_iff]
  refine ⟨?_, fun ⟨y, hR, hS⟩ ↦ ⟨(p.1, y), hR, (y, p.2), hS, pair_comp?_eq p.1 y p.2⟩⟩
  rintro ⟨⟨a₁, a₂⟩, hR, ⟨b₁, b₂⟩, hS, hcomp⟩
  by_cases hab : a₂ = b₁
  · rw [pair_comp?_of_eq hab, Option.some.injEq] at hcomp
    subst hcomp; subst hab; exact ⟨a₂, hR, hS⟩
  · rw [pair_comp?_of_ne hab] at hcomp; cases hcomp

/-- `PaperLib.Semigroup.RelMonoid X` viewed as a `PaperLib.EhresmannMonoid` via
`EhresmannMonoid.ofSemigroupEhresmannMonoid`. -/
@[expose, instance_reducible]
def relMonoidEhresmannMonoid (X : Type u) :
    @EhresmannMonoid (PaperLib.Semigroup.RelMonoid X)
      PaperLib.Semigroup.RelMonoid.instMonoid :=
  EhresmannMonoid.ofSemigroupEhresmannMonoid (PaperLib.Semigroup.RelMonoid X)
    PaperLib.Semigroup.RelMonoid.instEhresmannMonoid

@[simp, grind =] theorem starOp_relMonoid {X : Type u} (R : PaperLib.Semigroup.RelMonoid X) :
    @EhresmannSemigroup.starOp (PaperLib.Semigroup.RelMonoid X)
        PaperLib.Semigroup.RelMonoid.instMonoid.toSemigroup
        (relMonoidEhresmannMonoid X).toEhresmannSemigroup R =
      @PaperLib.Semigroup.rproj (PaperLib.Semigroup.RelMonoid X)
        PaperLib.Semigroup.RelMonoid.instEhresmannMonoid.toRightProj R := rfl

@[simp, grind =] theorem plusOp_relMonoid {X : Type u} (R : PaperLib.Semigroup.RelMonoid X) :
    @EhresmannSemigroup.plusOp (PaperLib.Semigroup.RelMonoid X)
        PaperLib.Semigroup.RelMonoid.instMonoid.toSemigroup
        (relMonoidEhresmannMonoid X).toEhresmannSemigroup R =
      @PaperLib.Semigroup.lproj (PaperLib.Semigroup.RelMonoid X)
        PaperLib.Semigroup.RelMonoid.instEhresmannMonoid.toLeftProj R := rfl

/-- Canonical Ehresmann isomorphism between `pairSubsetEhresmannMonoid X` on `Set (X × X)` and
`relMonoidEhresmannMonoid X` on `PaperLib.Semigroup.RelMonoid X`. -/
@[expose]
noncomputable def pairSubsetEquivRelMonoid (X : Type u) :
    @EhresmannEquiv (Set (X × X)) (PaperLib.Semigroup.RelMonoid X)
      (subsetMonoid (pair X)).toSemigroup
      PaperLib.Semigroup.RelMonoid.instMonoid.toSemigroup
      (pairSubsetEhresmannMonoid X).toEhresmannSemigroup
      (relMonoidEhresmannMonoid X).toEhresmannSemigroup :=
  let _ := subsetMonoid (pair X)
  let _ := pairSubsetEhresmannMonoid X
  let _ : _root_.Monoid (PaperLib.Semigroup.RelMonoid X) :=
    PaperLib.Semigroup.RelMonoid.instMonoid
  let _ := relMonoidEhresmannMonoid X
  { toMulEquiv :=
      { toFun := fun A ↦ ⟨A⟩
        invFun := fun R ↦ R.toRel
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun A B ↦ PaperLib.Semigroup.RelMonoid.ext <| by
          ext ⟨x, z⟩
          rw [PaperLib.Semigroup.RelMonoid.toRel_mul, SetRel.mem_comp]
          change (x, z) ∈ subsetMul (pair X) A B ↔ ∃ y, (x, y) ∈ A ∧ (y, z) ∈ B
          exact mem_pairSubsetMul_iff }
    map_starOp' := fun A ↦ PaperLib.Semigroup.RelMonoid.ext <| by
      ext ⟨a, b⟩
      rw [starOp_relMonoid, PaperLib.Semigroup.RelMonoid.mem_toRel_rproj, SetRel.mem_cod]
      change (a, b) ∈ (pair X).dom '' A ↔ a = b ∧ ∃ x, (x, a) ∈ A
      simp only [Set.mem_image, _root_.CategoryTheory.PartialCategory.pair_dom, Prod.ext_iff]
      exact ⟨fun ⟨⟨x, y⟩, hxy, h1, h2⟩ ↦ ⟨h1.symm.trans h2, x, h1 ▸ hxy⟩,
        fun ⟨hab, x, hx⟩ ↦ ⟨(x, a), hx, rfl, hab⟩⟩
    map_plusOp' := fun A ↦ PaperLib.Semigroup.RelMonoid.ext <| by
      ext ⟨a, b⟩
      rw [plusOp_relMonoid, PaperLib.Semigroup.RelMonoid.mem_toRel_lproj, SetRel.mem_dom]
      change (a, b) ∈ (pair X).ran '' A ↔ a = b ∧ ∃ y, (a, y) ∈ A
      simp only [Set.mem_image, _root_.CategoryTheory.PartialCategory.pair_ran, Prod.ext_iff]
      exact ⟨fun ⟨⟨x, y⟩, hxy, h1, h2⟩ ↦ ⟨h1.symm.trans h2, y, h1 ▸ hxy⟩,
        fun ⟨hab, y, hy⟩ ↦ ⟨(a, y), hy, rfl, hab⟩⟩ }

@[simp, grind =] theorem pairSubsetEquivRelMonoid_apply {X : Type u} (A : Set (X × X)) :
    (pairSubsetEquivRelMonoid X A).toRel = A := rfl

theorem pairSubsetEquivRelMonoid_symm_apply {X : Type u}
    (R : PaperLib.Semigroup.RelMonoid X) :
    @DFunLike.coe
        (@EhresmannEquiv (PaperLib.Semigroup.RelMonoid X) (Set (X × X))
          PaperLib.Semigroup.RelMonoid.instMonoid.toSemigroup
          (subsetMonoid (pair X)).toSemigroup
          (relMonoidEhresmannMonoid X).toEhresmannSemigroup
          (pairSubsetEhresmannMonoid X).toEhresmannSemigroup)
        (PaperLib.Semigroup.RelMonoid X) (fun _ ↦ Set (X × X))
        (@EquivLike.toFunLike _ _ _
          (@EhresmannEquiv.instEquivLike (PaperLib.Semigroup.RelMonoid X) (Set (X × X))
            PaperLib.Semigroup.RelMonoid.instMonoid.toSemigroup
            (subsetMonoid (pair X)).toSemigroup
            (relMonoidEhresmannMonoid X).toEhresmannSemigroup
            (pairSubsetEhresmannMonoid X).toEhresmannSemigroup))
        ((@EhresmannEquiv.symm (Set (X × X)) (PaperLib.Semigroup.RelMonoid X)
          (subsetMonoid (pair X)).toSemigroup
          PaperLib.Semigroup.RelMonoid.instMonoid.toSemigroup
          (pairSubsetEhresmannMonoid X).toEhresmannSemigroup
          (relMonoidEhresmannMonoid X).toEhresmannSemigroup
          (pairSubsetEquivRelMonoid X))) R = R.toRel := rfl

@[simp] theorem pairSubsetEquivRelMonoid_one (X : Type u) :
    pairSubsetEquivRelMonoid X
      (@One.one (Set (X × X)) (subsetMonoid (pair X)).toOne) = 1 :=
  PaperLib.Semigroup.RelMonoid.ext <| by
    ext ⟨a, b⟩
    change (a, b) ∈ (pair X).identities ↔ (a, b) ∈ SetRel.id
    simp only [_root_.CategoryTheory.PartialCategory.mem_identities_iff,
      _root_.CategoryTheory.PartialCategory.pair_isIdentity_iff, SetRel.mem_id]

end PairSubset

end PartialCategory
end CategoryTheory

/-! ### 2. Boolean Ehresmann Monoids -/

/-- A *Boolean Ehresmann monoid* is an Ehresmann monoid simultaneously carrying a `BooleanAlgebra`
structure in which multiplication and the projection maps `starOp`, `plusOp` distribute over
binary joins, projections are downward closed, `projLE` agrees with `≤` on projections, and
multiplying by a projection moves downward in `≤`. -/
class BooleanEhresmannMonoid (M : Type u) [_root_.Monoid M] [BooleanAlgebra M] extends
    EhresmannMonoid M where
  /-- Left distributivity of multiplication over binary supremum. -/
  mul_sup : ∀ c a b : M, c * (a ⊔ b) = c * a ⊔ c * b
  /-- Right distributivity of multiplication over binary supremum. -/
  sup_mul : ∀ a b c : M, (a ⊔ b) * c = a * c ⊔ b * c
  /-- Any element below a projection in `≤` is a projection. -/
  mem_projections_of_le_bool :
    ∀ {e a : M}, e ∈ EhresmannSemigroup.projections M → a ≤ e → a ∈ EhresmannSemigroup.projections M
  /-- On projections, `EhresmannSemigroup.projLE` coincides with the Boolean order `≤`. -/
  projLE_iff_le :
    ∀ {e f : M}, e ∈ EhresmannSemigroup.projections M → f ∈ EhresmannSemigroup.projections M →
      (EhresmannSemigroup.projLE e f ↔ e ≤ f)
  /-- Left multiplication by a projection is decreasing in `≤`. -/
  le_of_eq_proj_mul : ∀ {a b e : M}, e ∈ EhresmannSemigroup.projections M → a = e * b → a ≤ b
  /-- Right multiplication by a projection is decreasing in `≤`. -/
  le_of_eq_mul_proj : ∀ {a b e : M}, e ∈ EhresmannSemigroup.projections M → a = b * e → a ≤ b
  /-- `starOp` distributes over binary supremum. -/
  starOp_sup : ∀ a b : M,
    EhresmannSemigroup.starOp (a ⊔ b) = EhresmannSemigroup.starOp a ⊔ EhresmannSemigroup.starOp b
  /-- `plusOp` distributes over binary supremum. -/
  plusOp_sup : ∀ a b : M,
    EhresmannSemigroup.plusOp (a ⊔ b) = EhresmannSemigroup.plusOp a ⊔ EhresmannSemigroup.plusOp b

attribute [simp, grind =] BooleanEhresmannMonoid.starOp_sup BooleanEhresmannMonoid.plusOp_sup

/-- A *zero Boolean Ehresmann monoid* is a Boolean Ehresmann monoid in which `⊥` is a two-sided
multiplicative zero. -/
class ZeroBooleanEhresmannMonoid (M : Type u) [_root_.Monoid M] [BooleanAlgebra M] extends
    BooleanEhresmannMonoid M where
  /-- `⊥` is a left multiplicative zero. -/
  bot_mul : ∀ a : M, (⊥ : M) * a = ⊥
  /-- `⊥` is a right multiplicative zero. -/
  mul_bot : ∀ a : M, a * (⊥ : M) = ⊥

attribute [simp, grind =] ZeroBooleanEhresmannMonoid.bot_mul ZeroBooleanEhresmannMonoid.mul_bot

namespace BooleanEhresmannMonoid

section Witness

private def boolPairMul (a b : Bool × Bool) : Bool × Bool := (a.1 && b.1, a.2 || b.2)

private def boolPairStar (a : Bool × Bool) : Bool × Bool := (a.1, false)

@[instance_reducible]
private def boolPairMonoid : _root_.Monoid (Bool × Bool) :=
  { mul := boolPairMul,
    one := (true, false),
    mul_assoc := by decide,
    one_mul := by decide,
    mul_one := by decide }

@[instance_reducible]
private def boolPairBooleanEhresmannMonoid :
    @BooleanEhresmannMonoid (Bool × Bool) boolPairMonoid inferInstance :=
  let _ := boolPairMonoid
  { starOp := boolPairStar,
    plusOp := boolPairStar,
    plusOp_starOp := by decide,
    starOp_plusOp := by decide,
    starOp_mul_comm := by decide,
    starOp_mul_closed := by decide,
    mul_starOp := by decide,
    plusOp_mul := by decide,
    starOp_starOp_mul := by decide,
    plusOp_mul_plusOp := by decide,
    mul_sup := by decide,
    sup_mul := by decide,
    mem_projections_of_le_bool := fun {e a} ↦ by
      simp only [EhresmannSemigroup.mem_projections_iff]; revert e a; decide,
    projLE_iff_le := fun {e f} ↦ by
      simp only [EhresmannSemigroup.projLE_iff, EhresmannSemigroup.mem_projections_iff]
      revert e f; decide,
    le_of_eq_proj_mul := fun {a b e} ↦ by
      simp only [EhresmannSemigroup.mem_projections_iff]; revert a b e; decide,
    le_of_eq_mul_proj := fun {a b e} ↦ by
      simp only [EhresmannSemigroup.mem_projections_iff]; revert a b e; decide,
    starOp_sup := by decide,
    plusOp_sup := by decide }

/-- Separating `[Nontrivial]` witness: `Bool × Bool` with `(a₁, a₂) * (b₁, b₂) =
(a₁ && b₁, a₂ || b₂)`, unit `(true, false)`, and `starOp (a₁, a₂) = plusOp (a₁, a₂) = (a₁, false)`
is a Boolean Ehresmann monoid in which `⊥ * a ≠ ⊥` and an atom `(false, true)` has non-atomic
`starOp (false, true) = ⊥`. -/
theorem exists_booleanEhresmannMonoid_not_bot_mul :
    ∃ (M : Type) (mon : _root_.Monoid M) (boolAlg : BooleanAlgebra M)
      (B : @BooleanEhresmannMonoid M mon boolAlg) (_ : Nontrivial M),
      let _ := mon; let _ := boolAlg; let _ := B
      (∃ a : M, (⊥ : M) * a ≠ ⊥) ∧
        ∃ a : M, IsAtom a ∧ ¬ IsAtom (EhresmannSemigroup.starOp a) := by
  let _ := boolPairMonoid
  let _ := boolPairBooleanEhresmannMonoid
  refine ⟨Bool × Bool, boolPairMonoid, inferInstance, boolPairBooleanEhresmannMonoid,
    inferInstance, ⟨(false, true), by decide⟩,
    ⟨(false, true), ⟨by decide, fun x hx ↦ by
      rw [lt_iff_le_not_ge] at hx; revert x; decide⟩, fun h ↦ by
      have hne : EhresmannSemigroup.starOp ((false, true) : Bool × Bool) ≠ ⊥ := h.1
      exact absurd hne (by decide)⟩⟩

end Witness

section Properties

variable {M : Type u} [_root_.Monoid M] [BooleanAlgebra M] [BooleanEhresmannMonoid M]

/-- Multiplication in a Boolean Ehresmann monoid is monotone in both arguments for `≤`. -/
theorem mul_mono_of_le {a b c d : M} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := by
    rw [← sup_of_le_right hab, sup_mul]
    exact le_sup_left
  have h2 : b * c ≤ b * d := by
    rw [← sup_of_le_right hcd, mul_sup]
    exact le_sup_left
  exact h1.trans h2

/-- `starOp` is monotone with respect to the Boolean order `≤`. -/
theorem starOp_mono_of_le_bool {a b : M} (hab : a ≤ b) :
    EhresmannSemigroup.starOp a ≤ EhresmannSemigroup.starOp b := by
  rw [← sup_of_le_right hab]
  rw [BooleanEhresmannMonoid.starOp_sup]
  exact le_sup_left

/-- `plusOp` is monotone with respect to the Boolean order `≤`. -/
theorem plusOp_mono_of_le_bool {a b : M} (hab : a ≤ b) :
    EhresmannSemigroup.plusOp a ≤ EhresmannSemigroup.plusOp b := by
  rw [← sup_of_le_right hab]
  rw [BooleanEhresmannMonoid.plusOp_sup]
  exact le_sup_left

/-- Every projection in a Boolean Ehresmann monoid lies below `1`. -/
theorem le_one_of_mem_projections {e : M} (he : e ∈ EhresmannSemigroup.projections M) : e ≤ 1 :=
  (projLE_iff_le he EhresmannSemigroup.one_mem_projections).mp ⟨he,
    EhresmannSemigroup.one_mem_projections, mul_one e⟩

/-- `⊥` is a projection in every Boolean Ehresmann monoid. -/
theorem bot_mem_projections : (⊥ : M) ∈ EhresmannSemigroup.projections M :=
  mem_projections_of_le_bool EhresmannSemigroup.one_mem_projections bot_le

/-- `starOp ⊥ = ⊥` in every Boolean Ehresmann monoid. -/
@[simp, grind =] theorem starOp_bot : EhresmannSemigroup.starOp (⊥ : M) = ⊥ :=
  EhresmannSemigroup.starOp_of_mem_projections bot_mem_projections

/-- `plusOp ⊥ = ⊥` in every Boolean Ehresmann monoid. -/
@[simp, grind =] theorem plusOp_bot : EhresmannSemigroup.plusOp (⊥ : M) = ⊥ :=
  EhresmannSemigroup.plusOp_of_mem_projections bot_mem_projections

/-- `starOp ⊤ = 1` in every Boolean Ehresmann monoid. -/
@[simp, grind =] theorem starOp_top : EhresmannSemigroup.starOp (⊤ : M) = 1 :=
  le_antisymm (le_one_of_mem_projections (EhresmannSemigroup.starOp_mem_projections ⊤))
    (EhresmannSemigroup.starOp_one.symm.trans_le (starOp_mono_of_le_bool le_top))

/-- `plusOp ⊤ = 1` in every Boolean Ehresmann monoid. -/
@[simp, grind =] theorem plusOp_top : EhresmannSemigroup.plusOp (⊤ : M) = 1 :=
  le_antisymm (le_one_of_mem_projections (EhresmannSemigroup.plusOp_mem_projections ⊤))
    (EhresmannSemigroup.plusOp_one.symm.trans_le (plusOp_mono_of_le_bool le_top))

private theorem sup_mem_projections {e f : M}
    (he : e ∈ EhresmannSemigroup.projections M) (hf : f ∈ EhresmannSemigroup.projections M) :
    e ⊔ f ∈ EhresmannSemigroup.projections M := by
  change EhresmannSemigroup.starOp (e ⊔ f) = e ⊔ f
  rw [BooleanEhresmannMonoid.starOp_sup]
  exact congrArg₂ (· ⊔ ·) he hf

private theorem sdiff_mem_projections {e f : M}
    (he : e ∈ EhresmannSemigroup.projections M) (_hf : f ∈ EhresmannSemigroup.projections M) :
    e \ f ∈ EhresmannSemigroup.projections M :=
  mem_projections_of_le_bool he sdiff_le

/-- On projections of a Boolean Ehresmann monoid, multiplication coincides with Boolean meet `⊓`.
-/
theorem projections_mul_eq_inf (e f : EhresmannSemigroup.Projection M) :
    (e : M) * (f : M) = (e : M) ⊓ (f : M) := by
  have hmul : (e : M) * (f : M) ∈ EhresmannSemigroup.projections M :=
    EhresmannSemigroup.mul_mem_projections e.mem f.mem
  have hinf : (e : M) ⊓ (f : M) ∈ EhresmannSemigroup.projections M :=
    mem_projections_of_le_bool e.mem inf_le_left
  refine le_antisymm
    (le_inf (le_of_eq_mul_proj f.mem rfl) (le_of_eq_proj_mul e.mem rfl))
    ((projLE_iff_le hinf hmul).mp ⟨hinf, hmul, ?_⟩)
  have h1 : ((e : M) ⊓ (f : M)) * (e : M) = (e : M) ⊓ (f : M) :=
    ((projLE_iff_le hinf e.mem).mpr inf_le_left).2.2
  have h2 : ((e : M) ⊓ (f : M)) * (f : M) = (e : M) ⊓ (f : M) :=
    ((projLE_iff_le hinf f.mem).mpr inf_le_right).2.2
  rw [← mul_assoc, h1, h2]

/-- In a Boolean Ehresmann monoid, the projection semilattice order on
`EhresmannSemigroup.Projection M` coincides with the ambient Boolean order `≤`. -/
theorem projection_le_iff_coe_le {e f : EhresmannSemigroup.Projection M} :
    e ≤ f ↔ (e : M) ≤ (f : M) :=
  (EhresmannSemigroup.projLE_iff_projection_le (e := e) (f := f)).symm.trans
    (projLE_iff_le e.mem f.mem)

/-- Boolean algebra structure on the projection sublattice `EhresmannSemigroup.Projection M`,
extending `EhresmannSemigroup.Projection.instSemilatticeInf` definitionally (`toSemilatticeInf`)
with no typeclass diamond. -/
instance instBooleanAlgebraProjection :
    BooleanAlgebra (EhresmannSemigroup.Projection M) :=
  let SInf : SemilatticeInf (EhresmannSemigroup.Projection M) := inferInstance
  let SSup : SemilatticeSup (EhresmannSemigroup.Projection M) :=
    { toPartialOrder := SInf.toPartialOrder
      sup := fun e f ↦ ⟨(e : M) ⊔ (f : M), by exact sup_mem_projections e.mem f.mem⟩
      le_sup_left := fun _ _ ↦ projection_le_iff_coe_le.mpr le_sup_left
      le_sup_right := fun _ _ ↦ projection_le_iff_coe_le.mpr le_sup_right
      sup_le := fun _ _ _ heg hfg ↦ projection_le_iff_coe_le.mpr
        (sup_le (projection_le_iff_coe_le.mp heg) (projection_le_iff_coe_le.mp hfg)) }
  let L : Lattice (EhresmannSemigroup.Projection M) :=
    { toSemilatticeSup := SSup
      inf := SInf.inf
      inf_le_left := SInf.inf_le_left
      inf_le_right := SInf.inf_le_right
      le_inf := SInf.le_inf }
  let DL : DistribLattice (EhresmannSemigroup.Projection M) :=
    { toLattice := L
      le_sup_inf := fun x y z ↦ projection_le_iff_coe_le.mpr <| by
        change ((L.inf (SSup.sup x y) (SSup.sup x z) : EhresmannSemigroup.Projection M) : M) ≤
          ((SSup.sup x (L.inf y z) : EhresmannSemigroup.Projection M) : M)
        change (((x : M) ⊔ (y : M)) * ((x : M) ⊔ (z : M))) ≤ (x : M) ⊔ ((y : M) * (z : M))
        have hx : ((⟨(x : M) ⊔ (y : M), by exact sup_mem_projections x.mem y.mem⟩ :
            EhresmannSemigroup.Projection M) : M) = (x : M) ⊔ (y : M) := rfl
        have hy : ((⟨(x : M) ⊔ (z : M), by exact sup_mem_projections x.mem z.mem⟩ :
            EhresmannSemigroup.Projection M) : M) = (x : M) ⊔ (z : M) := rfl
        rw [← hx, ← hy, projections_mul_eq_inf, projections_mul_eq_inf y z]
        exact le_sup_inf }
  let C : Compl (EhresmannSemigroup.Projection M) :=
    ⟨fun e ↦ ⟨1 \ (e : M),
      by exact sdiff_mem_projections EhresmannSemigroup.one_mem_projections e.mem⟩⟩
  let S : SDiff (EhresmannSemigroup.Projection M) :=
    ⟨fun e f ↦ ⟨(e : M) \ (f : M), by exact sdiff_mem_projections e.mem f.mem⟩⟩
  let H : HImp (EhresmannSemigroup.Projection M) :=
    ⟨fun e f ↦ ⟨(1 \ (e : M)) ⊔ (f : M), by
      exact sup_mem_projections
        (sdiff_mem_projections EhresmannSemigroup.one_mem_projections e.mem) f.mem⟩⟩
  let T : Top (EhresmannSemigroup.Projection M) :=
    ⟨⟨1, EhresmannSemigroup.one_mem_projections⟩⟩
  let B : Bot (EhresmannSemigroup.Projection M) :=
    ⟨⟨⊥, bot_mem_projections⟩⟩
  { toDistribLattice := DL
    toCompl := C
    toSDiff := S
    toHImp := H
    toTop := T
    toBot := B
    inf_compl_le_bot := fun e ↦ projection_le_iff_coe_le.mpr <| by
      change ((L.inf e (C.compl e) : EhresmannSemigroup.Projection M) : M) ≤ ⊥
      change (e : M) * (1 \ (e : M)) ≤ ⊥
      have hc : ((⟨1 \ (e : M), by
          exact sdiff_mem_projections EhresmannSemigroup.one_mem_projections e.mem⟩ :
          EhresmannSemigroup.Projection M) : M) = 1 \ (e : M) := rfl
      rw [← hc, projections_mul_eq_inf]
      simp
    top_le_sup_compl := fun e ↦ projection_le_iff_coe_le.mpr <| by
      change (1 : M) ≤ ((SSup.sup e (C.compl e) : EhresmannSemigroup.Projection M) : M)
      change (1 : M) ≤ (e : M) ⊔ (1 \ (e : M))
      rw [sup_sdiff_self_right]
      exact le_sup_right
    le_top := fun e ↦ projection_le_iff_coe_le.mpr (le_one_of_mem_projections e.mem)
    bot_le := fun _ ↦ projection_le_iff_coe_le.mpr bot_le
    sdiff_eq := fun e f ↦ EhresmannSemigroup.Projection.ext <| by
      change (S.sdiff e f : M) = (L.inf e (C.compl f) : M)
      have hmul : (e : M) * (C.compl f : M) = (e : M) ⊓ (C.compl f : M) :=
        projections_mul_eq_inf e (C.compl f)
      change (e : M) \ (f : M) = (e : M) * (C.compl f : M)
      rw [hmul]
      change (e : M) \ (f : M) = (e : M) ⊓ (1 \ (f : M))
      rw [sdiff_eq, sdiff_eq, ← inf_assoc]
      exact congrArg (· ⊓ (f : M)ᶜ) (inf_of_le_left (le_one_of_mem_projections e.mem)).symm
    himp_eq := fun e f ↦ EhresmannSemigroup.Projection.ext <| sup_comm _ _ }

@[simp, grind =] theorem projections_top_coe :
    ((⊤ : EhresmannSemigroup.Projection M) : M) = 1 := rfl

@[simp, grind =] theorem projections_bot_coe :
    ((⊥ : EhresmannSemigroup.Projection M) : M) = ⊥ := rfl

@[simp, grind =] theorem projections_sup_coe (e f : EhresmannSemigroup.Projection M) :
    ((e ⊔ f : EhresmannSemigroup.Projection M) : M) = (e : M) ⊔ (f : M) := rfl

@[simp, grind =] theorem projections_compl_coe (e : EhresmannSemigroup.Projection M) :
    ((eᶜ : EhresmannSemigroup.Projection M) : M) = 1 \ (e : M) := rfl

@[simp, grind =] theorem projections_sdiff_coe (e f : EhresmannSemigroup.Projection M) :
    ((e \ f : EhresmannSemigroup.Projection M) : M) = (e : M) \ (f : M) := rfl

end Properties
end BooleanEhresmannMonoid

namespace CategoryTheory
namespace PartialCategory

/-- The power set `Set C` of a partial category `𝒞` forms a zero Boolean Ehresmann monoid. -/
@[expose, instance_reducible]
def subsetZeroBooleanEhresmannMonoid {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C) :
    @ZeroBooleanEhresmannMonoid (Set C) (subsetMonoid 𝒞) inferInstance :=
  let _ := subsetMonoid 𝒞
  { subsetEhresmannMonoid 𝒞 with
    mul_sup := fun D A B ↦ by
      ext z; change z ∈ subsetMul 𝒞 D (A ∪ B) ↔ z ∈ subsetMul 𝒞 D A ∪ subsetMul 𝒞 D B
      simp only [mem_subsetMul_iff, Set.mem_union]
      exact ⟨fun ⟨d, hd, x, hx, h⟩ ↦ hx.elim (fun hA ↦ Or.inl ⟨d, hd, x, hA, h⟩)
          (fun hB ↦ Or.inr ⟨d, hd, x, hB, h⟩),
        fun h ↦ h.elim (fun ⟨d, hd, x, hA, h⟩ ↦ ⟨d, hd, x, Or.inl hA, h⟩)
          (fun ⟨d, hd, x, hB, h⟩ ↦ ⟨d, hd, x, Or.inr hB, h⟩)⟩,
    sup_mul := fun A B D ↦ by
      ext z; change z ∈ subsetMul 𝒞 (A ∪ B) D ↔ z ∈ subsetMul 𝒞 A D ∪ subsetMul 𝒞 B D
      simp only [mem_subsetMul_iff, Set.mem_union]
      exact ⟨fun ⟨x, hx, d, hd, h⟩ ↦ hx.elim (fun hA ↦ Or.inl ⟨x, hA, d, hd, h⟩)
          (fun hB ↦ Or.inr ⟨x, hB, d, hd, h⟩),
        fun h ↦ h.elim (fun ⟨x, hA, d, hd, h⟩ ↦ ⟨x, Or.inl hA, d, hd, h⟩)
          (fun ⟨x, hB, d, hd, h⟩ ↦ ⟨x, Or.inr hB, d, hd, h⟩)⟩,
    mem_projections_of_le_bool := fun he ha ↦ by
      rw [projections_subsetEhresmannMonoid 𝒞] at he ⊢; exact ha.trans he,
    projLE_iff_le := fun {E F} hE hF ↦ by
      rw [projections_subsetEhresmannMonoid 𝒞] at hE hF
      simp only [EhresmannSemigroup.projLE_iff, projections_subsetEhresmannMonoid 𝒞]
      change (E ⊆ 𝒞.identities ∧ F ⊆ 𝒞.identities ∧ subsetMul 𝒞 E F = E) ↔ E ⊆ F
      rw [subsetMul_eq_inter_of_subset_identities 𝒞 hE hF, Set.inter_eq_left]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hE, hF, h⟩⟩,
    le_of_eq_proj_mul := fun {A B E} hE hEq z hz ↦ by
      rw [projections_subsetEhresmannMonoid 𝒞] at hE; rw [hEq] at hz
      obtain ⟨e, he, b, hb, heb⟩ := hz
      have hc : 𝒞.Comp e b := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, heb⟩
      exact ((𝒞.comp_eq_of_comp?_eq_some heb hc).symm.trans
        (𝒞.comp_left_of_isIdentity (hE he) hc)) ▸ hb,
    le_of_eq_mul_proj := fun {A B E} hE hEq z hz ↦ by
      rw [projections_subsetEhresmannMonoid 𝒞] at hE; rw [hEq] at hz
      obtain ⟨b, hb, e, he, hbe⟩ := hz
      have hc : 𝒞.Comp b e := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hbe⟩
      exact ((𝒞.comp_eq_of_comp?_eq_some hbe hc).symm.trans
        (𝒞.comp_right_of_isIdentity (hE he) hc)) ▸ hb,
    starOp_sup := fun A B ↦ Set.image_union 𝒞.dom A B,
    plusOp_sup := fun A B ↦ Set.image_union 𝒞.ran A B,
    bot_mul := fun A ↦ by
      ext z; change z ∈ subsetMul 𝒞 ∅ A ↔ z ∈ (∅ : Set C); simp [mem_subsetMul_iff],
    mul_bot := fun A ↦ by
      ext z; change z ∈ subsetMul 𝒞 A ∅ ↔ z ∈ (∅ : Set C); simp [mem_subsetMul_iff] }

/-- The power set `Set C` of a partial category `𝒞` viewed as a `BooleanEhresmannMonoid`. -/
@[expose, instance_reducible]
def subsetBooleanEhresmannMonoid {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C) :
    @BooleanEhresmannMonoid (Set C) (subsetMonoid 𝒞) inferInstance :=
  (subsetZeroBooleanEhresmannMonoid 𝒞).toBooleanEhresmannMonoid

end PartialCategory
end CategoryTheory

/-! ### 3. Partial Isometries and `PartialIsometries 𝒞` -/

namespace BooleanEhresmannMonoid

/-- An element `a` of a Boolean Ehresmann monoid `M` is a *partial isometry* if every element
`b ≤ a` in the Boolean order lies below `a` in the two-sided Ehresmann order
`EhresmannSemigroup.le`. -/
@[expose]
def IsPartialIsometry {M : Type u} [_root_.Monoid M] [BooleanAlgebra M]
    [BooleanEhresmannMonoid M] (a : M) : Prop :=
  ∀ b : M, b ≤ a → EhresmannSemigroup.le b a

/-- Definitional formula for `BooleanEhresmannMonoid.IsPartialIsometry`. -/
lemma isPartialIsometry_def {M : Type u} [_root_.Monoid M] [BooleanAlgebra M]
    [BooleanEhresmannMonoid M] (a : M) :
    IsPartialIsometry a = ∀ b : M, b ≤ a → EhresmannSemigroup.le b a := rfl

/-- Membership characterization for `BooleanEhresmannMonoid.IsPartialIsometry`. -/
@[grind =] theorem isPartialIsometry_iff {M : Type u} [_root_.Monoid M] [BooleanAlgebra M]
    [BooleanEhresmannMonoid M] {a : M} :
    IsPartialIsometry a ↔ ∀ b : M, b ≤ a → EhresmannSemigroup.le b a := Iff.rfl

section General

variable {M : Type u} [_root_.Monoid M] [BooleanAlgebra M] [BooleanEhresmannMonoid M]

/-- Partial isometries form a downward-closed order ideal in `(M, ≤)`. -/
theorem IsPartialIsometry.of_le {a b : M} (ha : IsPartialIsometry a) (hba : b ≤ a) :
    IsPartialIsometry b := by
  intro c hcb
  have hca : EhresmannSemigroup.le c a := ha c (hcb.trans hba)
  have hba' : EhresmannSemigroup.le b a := ha b hba
  have hstar_mul : EhresmannSemigroup.starOp b * EhresmannSemigroup.starOp c =
      EhresmannSemigroup.starOp c := by
    rw [EhresmannSemigroup.starOp_mul_comm]
    exact ((projLE_iff_le (EhresmannSemigroup.starOp_mem_projections c)
      (EhresmannSemigroup.starOp_mem_projections b)).mpr (starOp_mono_of_le_bool hcb)).2.2
  have hplus_mul : EhresmannSemigroup.plusOp c * EhresmannSemigroup.plusOp b =
      EhresmannSemigroup.plusOp c :=
    ((projLE_iff_le (EhresmannSemigroup.plusOp_mem_projections c)
      (EhresmannSemigroup.plusOp_mem_projections b)).mpr (plusOp_mono_of_le_bool hcb)).2.2
  refine ⟨EhresmannSemigroup.leL_iff_eq_mul_starOp.mpr ?_,
    EhresmannSemigroup.leR_iff_eq_plusOp_mul.mpr ?_⟩
  · calc c = a * EhresmannSemigroup.starOp c := EhresmannSemigroup.leL_iff_eq_mul_starOp.mp hca.1
      _ = (a * EhresmannSemigroup.starOp b) * EhresmannSemigroup.starOp c := by
          conv_lhs => rw [← hstar_mul]
          rw [mul_assoc]
      _ = b * EhresmannSemigroup.starOp c := by
          rw [← EhresmannSemigroup.leL_iff_eq_mul_starOp.mp hba'.1]
  · calc c = EhresmannSemigroup.plusOp c * a := EhresmannSemigroup.leR_iff_eq_plusOp_mul.mp hca.2
      _ = EhresmannSemigroup.plusOp c * (EhresmannSemigroup.plusOp b * a) := by
          conv_lhs => rw [← hplus_mul]
          rw [mul_assoc]
      _ = EhresmannSemigroup.plusOp c * b := by
          rw [← EhresmannSemigroup.leR_iff_eq_plusOp_mul.mp hba'.2]

/-- Every partial isometry in a Boolean Ehresmann monoid is bideterministic. -/
theorem IsPartialIsometry.isBideterministic {a : M} (ha : IsPartialIsometry a) :
    EhresmannSemigroup.IsBideterministic a :=
  ⟨fun e he ↦ EhresmannSemigroup.leL_iff_eq_mul_starOp.mp (ha (e * a) (le_of_eq_proj_mul he rfl)).1,
   fun e he ↦ EhresmannSemigroup.leR_iff_eq_plusOp_mul.mp (ha (a * e) (le_of_eq_mul_proj he rfl)).2⟩

/-- Every projection in a Boolean Ehresmann monoid is a partial isometry. -/
theorem isPartialIsometry_of_mem_projections {e : M} (he : e ∈ EhresmannSemigroup.projections M) :
    IsPartialIsometry e := fun _ hbe ↦
  (EhresmannSemigroup.le_iff_projLE (mem_projections_of_le_bool he hbe) he).mpr
    ((projLE_iff_le (mem_projections_of_le_bool he hbe) he).mpr hbe)

end General

/-- Every atom of a zero Boolean Ehresmann monoid is a partial isometry. -/
theorem isPartialIsometry_of_isAtom {M : Type u} [_root_.Monoid M] [BooleanAlgebra M]
    [ZeroBooleanEhresmannMonoid M] {a : M} (ha : IsAtom a) : IsPartialIsometry a := by
  intro b hba
  rcases ha.le_iff.mp hba with rfl | rfl
  · refine ⟨EhresmannSemigroup.leL_iff_eq_mul_starOp.mpr ?_,
      EhresmannSemigroup.leR_iff_eq_plusOp_mul.mpr ?_⟩ <;> simp
  · exact EhresmannSemigroup.le_refl _

end BooleanEhresmannMonoid

namespace CategoryTheory
namespace PartialCategory

section PartialIsometrySubset

variable {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C)

/-- A subset `A : Set C` is a partial isometry in `subsetBooleanEhresmannMonoid 𝒞` iff `𝒞.dom` and
`𝒞.ran` are both injective on `A`. -/
theorem isPartialIsometry_subset_iff (A : Set C) :
    @BooleanEhresmannMonoid.IsPartialIsometry (Set C) (subsetMonoid 𝒞) inferInstance
        (subsetBooleanEhresmannMonoid 𝒞) A ↔
      (∀ a ∈ A, ∀ b ∈ A, 𝒞.dom a = 𝒞.dom b → a = b) ∧
        (∀ a ∈ A, ∀ b ∈ A, 𝒞.ran a = 𝒞.ran b → a = b) := by
  let _ := subsetMonoid 𝒞
  let _ := subsetBooleanEhresmannMonoid 𝒞
  refine ⟨fun hA ↦ ⟨fun a ha b hb hdom ↦ ?_, fun a ha b hb hran ↦ ?_⟩, fun ⟨hdom, hran⟩ B hBA ↦ ?_⟩
  · have hle : EhresmannSemigroup.le ({b} : Set C) A := hA {b} (Set.singleton_subset_iff.mpr hb)
    have ha_mem : a ∈ subsetMul 𝒞 A (𝒞.dom '' ({b} : Set C)) :=
      ⟨a, ha, 𝒞.dom b, ⟨b, rfl, rfl⟩, hdom ▸ 𝒞.comp?_self_dom a⟩
    have heq : ({b} : Set C) = subsetMul 𝒞 A (𝒞.dom '' ({b} : Set C)) :=
      EhresmannSemigroup.leL_iff_eq_mul_starOp.mp hle.1
    rw [← heq] at ha_mem; exact Set.mem_singleton_iff.mp ha_mem
  · have hle : EhresmannSemigroup.le ({b} : Set C) A := hA {b} (Set.singleton_subset_iff.mpr hb)
    have ha_mem : a ∈ subsetMul 𝒞 (𝒞.ran '' ({b} : Set C)) A :=
      ⟨𝒞.ran b, ⟨b, rfl, rfl⟩, a, ha, hran ▸ 𝒞.comp?_ran_self a⟩
    have heq : ({b} : Set C) = subsetMul 𝒞 (𝒞.ran '' ({b} : Set C)) A :=
      EhresmannSemigroup.leR_iff_eq_plusOp_mul.mp hle.2
    rw [← heq] at ha_mem; exact Set.mem_singleton_iff.mp ha_mem
  · refine ⟨EhresmannSemigroup.leL_iff_eq_mul_starOp.mpr ?_,
      EhresmannSemigroup.leR_iff_eq_plusOp_mul.mpr ?_⟩
    · ext z; change z ∈ B ↔ z ∈ subsetMul 𝒞 A (𝒞.dom '' B)
      simp only [mem_subsetMul_iff, Set.mem_image]
      refine ⟨fun hz ↦ ⟨z, hBA hz, 𝒞.dom z, ⟨z, hz, rfl⟩, 𝒞.comp?_self_dom z⟩, ?_⟩
      rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, hab⟩
      have hc : 𝒞.Comp a (𝒞.dom b) := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hab⟩
      have hza : z = a := (𝒞.comp_eq_of_comp?_eq_some hab hc).symm.trans
        (𝒞.comp_right_of_isIdentity (𝒞.isIdentity_dom b) hc)
      exact hza ▸ (hdom a ha b (hBA hb) (𝒞.dom_unique (𝒞.isIdentity_dom b) hc).symm) ▸ hb
    · ext z; change z ∈ B ↔ z ∈ subsetMul 𝒞 (𝒞.ran '' B) A
      simp only [mem_subsetMul_iff, Set.mem_image]
      refine ⟨fun hz ↦ ⟨𝒞.ran z, ⟨z, hz, rfl⟩, z, hBA hz, 𝒞.comp?_ran_self z⟩, ?_⟩
      rintro ⟨_, ⟨b, hb, rfl⟩, a, ha, hba⟩
      have hc : 𝒞.Comp (𝒞.ran b) a := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z, hba⟩
      have hza : z = a := (𝒞.comp_eq_of_comp?_eq_some hba hc).symm.trans
        (𝒞.comp_left_of_isIdentity (𝒞.isIdentity_ran b) hc)
      exact hza ▸ (hran a ha b (hBA hb) (𝒞.ran_unique (𝒞.isIdentity_ran b) hc).symm) ▸ hb

end PartialIsometrySubset

end PartialCategory
end CategoryTheory

namespace BooleanEhresmannMonoid

/-- The subset product of two partial isometries in `Set C` is a partial isometry. -/
theorem IsPartialIsometry.mul_subset {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C)
    {A B : Set C}
    (hA : @IsPartialIsometry (Set C) (CategoryTheory.PartialCategory.subsetMonoid 𝒞)
      inferInstance (CategoryTheory.PartialCategory.subsetBooleanEhresmannMonoid 𝒞) A)
    (hB : @IsPartialIsometry (Set C) (CategoryTheory.PartialCategory.subsetMonoid 𝒞)
      inferInstance (CategoryTheory.PartialCategory.subsetBooleanEhresmannMonoid 𝒞) B) :
    @IsPartialIsometry (Set C) (CategoryTheory.PartialCategory.subsetMonoid 𝒞)
      inferInstance (CategoryTheory.PartialCategory.subsetBooleanEhresmannMonoid 𝒞)
      (CategoryTheory.PartialCategory.subsetMul 𝒞 A B) := by
  obtain ⟨hAdom, hAran⟩ := (CategoryTheory.PartialCategory.isPartialIsometry_subset_iff 𝒞 A).mp hA
  obtain ⟨hBdom, hBran⟩ := (CategoryTheory.PartialCategory.isPartialIsometry_subset_iff 𝒞 B).mp hB
  rw [CategoryTheory.PartialCategory.isPartialIsometry_subset_iff]
  refine ⟨?_, ?_⟩
  · rintro z₁ ⟨a₁, ha₁, b₁, hb₁, h1⟩ z₂ ⟨a₂, ha₂, b₂, hb₂, h2⟩ hdom
    have hb_eq : b₁ = b₂ :=
      hBdom b₁ hb₁ b₂ hb₂ ((𝒞.dom_comp h1).symm.trans (hdom.trans (𝒞.dom_comp h2)))
    subst hb_eq
    have hc1 : 𝒞.Comp a₁ b₁ := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z₁, h1⟩
    have hc2 : 𝒞.Comp a₂ b₁ := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z₂, h2⟩
    have ha_eq : a₁ = a₂ := hAdom a₁ ha₁ a₂ ha₂
      ((𝒞.comp_iff_dom_eq_ran.mp hc1).trans (𝒞.comp_iff_dom_eq_ran.mp hc2).symm)
    subst ha_eq; exact Option.some.inj (h1.symm.trans h2)
  · rintro z₁ ⟨a₁, ha₁, b₁, hb₁, h1⟩ z₂ ⟨a₂, ha₂, b₂, hb₂, h2⟩ hran
    have ha_eq : a₁ = a₂ :=
      hAran a₁ ha₁ a₂ ha₂ ((𝒞.ran_comp h1).symm.trans (hran.trans (𝒞.ran_comp h2)))
    subst ha_eq
    have hc1 : 𝒞.Comp a₁ b₁ := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z₁, h1⟩
    have hc2 : 𝒞.Comp a₁ b₂ := 𝒞.comp_iff_exists_comp?_eq_some.mpr ⟨z₂, h2⟩
    have hb_eq : b₁ = b₂ := hBran b₁ hb₁ b₂ hb₂
      ((𝒞.comp_iff_dom_eq_ran.mp hc1).symm.trans (𝒞.comp_iff_dom_eq_ran.mp hc2))
    subst hb_eq; exact Option.some.inj (h1.symm.trans h2)

end BooleanEhresmannMonoid

namespace CategoryTheory
namespace PartialCategory

/-- The subtype of partial isometries of a partial category `𝒞 : PartialCategory C`. -/
@[expose]
def PartialIsometries {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C) : Type u :=
  {A : Set C // @BooleanEhresmannMonoid.IsPartialIsometry (Set C) (subsetMonoid 𝒞)
    inferInstance (subsetBooleanEhresmannMonoid 𝒞) A}

section PartialIsometriesInstances

variable {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C)

/-- Monoid structure on `PartialIsometries 𝒞` under complex multiplication `subsetMul 𝒞` and
unit `𝒞.identities`. -/
instance instMonoidPartialIsometries : _root_.Monoid (PartialIsometries 𝒞) where
  mul A B := ⟨subsetMul 𝒞 A.1 B.1, BooleanEhresmannMonoid.IsPartialIsometry.mul_subset 𝒞 A.2 B.2⟩
  mul_assoc A B D := Subtype.ext ((subsetMonoid 𝒞).mul_assoc A.1 B.1 D.1)
  one := ⟨𝒞.identities,
    @BooleanEhresmannMonoid.isPartialIsometry_of_mem_projections (Set C)
      (subsetMonoid 𝒞) inferInstance (subsetBooleanEhresmannMonoid 𝒞) 𝒞.identities
      ((projections_subsetEhresmannMonoid 𝒞).symm ▸ Set.Subset.rfl)⟩
  one_mul A := Subtype.ext ((subsetMonoid 𝒞).one_mul A.1)
  mul_one A := Subtype.ext ((subsetMonoid 𝒞).mul_one A.1)

/-- The partial isometries `PartialIsometries 𝒞` of a partial category form an Ehresmann monoid
with `starOp A = 𝒞.dom '' A` and `plusOp A = 𝒞.ran '' A`. -/
instance instEhresmannMonoidPartialIsometries : EhresmannMonoid (PartialIsometries 𝒞) where
  starOp A := ⟨𝒞.dom '' A.1,
    @BooleanEhresmannMonoid.isPartialIsometry_of_mem_projections (Set C)
      (subsetMonoid 𝒞) inferInstance (subsetBooleanEhresmannMonoid 𝒞) (𝒞.dom '' A.1)
      ((projections_subsetEhresmannMonoid 𝒞).symm ▸ fun _ ⟨x, _, hx⟩ ↦
        hx ▸ 𝒞.dom_mem_identities x)⟩
  plusOp A := ⟨𝒞.ran '' A.1,
    @BooleanEhresmannMonoid.isPartialIsometry_of_mem_projections (Set C)
      (subsetMonoid 𝒞) inferInstance (subsetBooleanEhresmannMonoid 𝒞) (𝒞.ran '' A.1)
      ((projections_subsetEhresmannMonoid 𝒞).symm ▸ fun _ ⟨x, _, hx⟩ ↦
        hx ▸ 𝒞.ran_mem_identities x)⟩
  plusOp_starOp A := Subtype.ext ((subsetEhresmannMonoid 𝒞).plusOp_starOp A.1)
  starOp_plusOp A := Subtype.ext ((subsetEhresmannMonoid 𝒞).starOp_plusOp A.1)
  starOp_mul_comm A B := Subtype.ext ((subsetEhresmannMonoid 𝒞).starOp_mul_comm A.1 B.1)
  starOp_mul_closed A B := Subtype.ext ((subsetEhresmannMonoid 𝒞).starOp_mul_closed A.1 B.1)
  mul_starOp A := Subtype.ext ((subsetEhresmannMonoid 𝒞).mul_starOp A.1)
  plusOp_mul A := Subtype.ext ((subsetEhresmannMonoid 𝒞).plusOp_mul A.1)
  starOp_starOp_mul A B := Subtype.ext ((subsetEhresmannMonoid 𝒞).starOp_starOp_mul A.1 B.1)
  plusOp_mul_plusOp A B := Subtype.ext ((subsetEhresmannMonoid 𝒞).plusOp_mul_plusOp A.1 B.1)

@[simp, grind =] theorem partialIsometries_coe_mul (A B : PartialIsometries 𝒞) :
    (A * B).1 = subsetMul 𝒞 A.1 B.1 := rfl

theorem partialIsometries_coe_one : (1 : PartialIsometries 𝒞).1 = 𝒞.identities := rfl

@[simp, grind =] theorem partialIsometries_coe_starOp (A : PartialIsometries 𝒞) :
    (EhresmannSemigroup.starOp A).1 = 𝒞.dom '' A.1 := rfl

@[simp, grind =] theorem partialIsometries_coe_plusOp (A : PartialIsometries 𝒞) :
    (EhresmannSemigroup.plusOp A).1 = 𝒞.ran '' A.1 := rfl

/-- The Ehresmann monoid `PartialIsometries 𝒞` is a restriction semigroup. -/
instance instIsRestrictionSemigroupPartialIsometries :
    IsRestrictionSemigroup (PartialIsometries 𝒞) where
  bideterministic A := by
    have hbid := @BooleanEhresmannMonoid.IsPartialIsometry.isBideterministic (Set C)
      (subsetMonoid 𝒞) inferInstance (subsetBooleanEhresmannMonoid 𝒞) A.1 A.2
    have hproj : ∀ {E : PartialIsometries 𝒞},
        E ∈ EhresmannSemigroup.projections (PartialIsometries 𝒞) →
        E.1 ∈ @EhresmannSemigroup.projections (Set C) (subsetMonoid 𝒞).toSemigroup
          (subsetEhresmannMonoid 𝒞).toEhresmannSemigroup := by
      intro E hE
      rw [projections_subsetEhresmannMonoid 𝒞]
      have hstar : 𝒞.dom '' E.1 = E.1 := congrArg Subtype.val hE
      intro x hx; obtain ⟨y, _, rfl⟩ := hstar.symm ▸ hx; exact 𝒞.dom_mem_identities y
    exact ⟨fun E hE ↦ Subtype.ext (hbid.1 E.1 (hproj hE)),
      fun E hE ↦ Subtype.ext (hbid.2 E.1 (hproj hE))⟩

end PartialIsometriesInstances
end PartialCategory

namespace PartialGroupoid

section PartialIsometriesInverseMonoid

open _root_.CategoryTheory.PartialGroupoid
  (toPartialCategory_comp? toPartialCategory_dom toPartialCategory_ran
    toPartialCategory_isIdentity_iff dom_inv ran_inv inv_inv)

variable {G : Type u} (𝒢 : _root_.CategoryTheory.PartialGroupoid G)

private theorem inv_image_isPartialIsometry
    (A : PartialCategory.PartialIsometries 𝒢.toPartialCategory) :
    @BooleanEhresmannMonoid.IsPartialIsometry (Set G)
      (PartialCategory.subsetMonoid 𝒢.toPartialCategory) inferInstance
      (PartialCategory.subsetBooleanEhresmannMonoid 𝒢.toPartialCategory) (𝒢.inv '' A.1) := by
  obtain ⟨hdom, hran⟩ :=
    (PartialCategory.isPartialIsometry_subset_iff 𝒢.toPartialCategory A.1).mp A.2
  rw [PartialCategory.isPartialIsometry_subset_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    simp only [toPartialCategory_dom, dom_inv] at h; exact congrArg 𝒢.inv (hran a ha b hb h)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    simp only [toPartialCategory_ran, ran_inv] at h; exact congrArg 𝒢.inv (hdom a ha b hb h)

private theorem subsetMul_inv_image (A B : Set G) :
    𝒢.inv '' PartialCategory.subsetMul 𝒢.toPartialCategory A B =
      PartialCategory.subsetMul 𝒢.toPartialCategory (𝒢.inv '' B) (𝒢.inv '' A) := by
  ext w
  simp only [Set.mem_image, PartialCategory.mem_subsetMul_iff, toPartialCategory_comp?]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, hab⟩, rfl⟩
    have hc : 𝒢.Comp a b := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨z, hab⟩
    have hz : z = 𝒢.mul a b hc := (𝒢.mul_eq_of_mul?_eq_some hab hc).symm
    refine ⟨𝒢.inv b, ⟨b, hb, rfl⟩, 𝒢.inv a, ⟨a, ha, rfl⟩, ?_⟩
    rw [hz, 𝒢.inv_mul hc, 𝒢.mul?_eq_some (𝒢.comp_inv_iff.mpr hc)]
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, hba⟩
    have hc : 𝒢.Comp (𝒢.inv b) (𝒢.inv a) := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨w, hba⟩
    have hc' : 𝒢.Comp a b := 𝒢.comp_inv_iff.mp hc
    refine ⟨𝒢.mul a b hc', ⟨a, ha, b, hb, 𝒢.mul?_eq_some hc'⟩, ?_⟩
    rw [𝒢.inv_mul hc']; exact 𝒢.mul_eq_of_mul?_eq_some hba hc

private theorem partialIsometry_mul_inv_mul_self
    (A : PartialCategory.PartialIsometries 𝒢.toPartialCategory) :
    PartialCategory.subsetMul 𝒢.toPartialCategory
        (PartialCategory.subsetMul 𝒢.toPartialCategory A.1 (𝒢.inv '' A.1)) A.1 = A.1 := by
  obtain ⟨hdom, _⟩ :=
    (PartialCategory.isPartialIsometry_subset_iff 𝒢.toPartialCategory A.1).mp A.2
  ext z
  simp only [PartialCategory.mem_subsetMul_iff, Set.mem_image, toPartialCategory_comp?]
  refine ⟨?_, fun hz ↦ ⟨𝒢.ran z, ⟨z, hz, 𝒢.inv z, ⟨z, hz, rfl⟩, 𝒢.mul?_self_inv z⟩, z, hz,
    𝒢.mul?_ran z⟩⟩
  rintro ⟨u, ⟨a₁, ha₁, _, ⟨b, hb, rfl⟩, hab⟩, a₂, ha₂, hua⟩
  have hc1 : 𝒢.Comp a₁ (𝒢.inv b) := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨u, hab⟩
  have hab_eq : a₁ = b := hdom a₁ ha₁ b hb (by
    have h := 𝒢.comp_iff_dom_eq_ran.mp hc1; rwa [𝒢.ran_inv] at h)
  subst hab_eq
  have hu : u = 𝒢.ran a₁ := Option.some.inj (hab.symm.trans (𝒢.mul?_self_inv a₁))
  subst hu
  have hc2 : 𝒢.Comp (𝒢.ran a₁) a₂ := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨z, hua⟩
  exact ((𝒢.mul_eq_of_mul?_eq_some hua hc2).symm.trans
    (𝒢.mul_left_of_isIdentity (by simp) hc2)) ▸ ha₂

private theorem partialIsometry_idempotent_subset_identities
    {E : PartialCategory.PartialIsometries 𝒢.toPartialCategory} (hE : E * E = E) :
    E.1 ⊆ 𝒢.toPartialCategory.identities := by
  obtain ⟨hdom, hran⟩ :=
    (PartialCategory.isPartialIsometry_subset_iff 𝒢.toPartialCategory E.1).mp E.2
  intro e he
  have he_mul : e ∈ (E * E).1 := hE.symm ▸ he
  obtain ⟨e₁, he₁, e₂, he₂, hee⟩ := he_mul
  have he_e₁ : e = e₁ := hran e he e₁ he₁ (𝒢.toPartialCategory.ran_comp hee)
  have he_e₂ : e = e₂ := hdom e he e₂ he₂ (𝒢.toPartialCategory.dom_comp hee)
  subst he_e₁; subst he_e₂
  rw [_root_.CategoryTheory.PartialCategory.mem_identities_iff, toPartialCategory_isIdentity_iff]
  exact 𝒢.isIdentity_iff_mul?_self_eq_some.mpr hee

/-- The partial isometries `PartialCategory.PartialIsometries 𝒢.toPartialCategory` of a partial
groupoid `𝒢` form an `InverseMonoid` with `star A = ⟨𝒢.inv '' A.1, ...⟩`. -/
noncomputable instance instInverseMonoidPartialIsometries :
    _root_.InverseMonoid (PartialCategory.PartialIsometries 𝒢.toPartialCategory) :=
  { PartialCategory.instMonoidPartialIsometries 𝒢.toPartialCategory with
    star := fun A ↦ ⟨𝒢.inv '' A.1, by exact inv_image_isPartialIsometry 𝒢 A⟩
    star_involutive := fun A ↦ Subtype.ext (by
      ext g; simp only [Set.mem_image, exists_exists_and_eq_and, inv_inv, exists_eq_right])
    star_mul := fun A B ↦ Subtype.ext (by exact subsetMul_inv_image 𝒢 A.1 B.1)
    mul_star_mul_self := fun A ↦ Subtype.ext (by exact partialIsometry_mul_inv_mul_self 𝒢 A)
    comm_of_idempotent := fun {E F} hE hF ↦ Subtype.ext (by
      have hE' := partialIsometry_idempotent_subset_identities 𝒢 hE
      have hF' := partialIsometry_idempotent_subset_identities 𝒢 hF
      change PartialCategory.subsetMul 𝒢.toPartialCategory E.1 F.1 =
        PartialCategory.subsetMul 𝒢.toPartialCategory F.1 E.1
      rw [PartialCategory.subsetMul_eq_inter_of_subset_identities 𝒢.toPartialCategory hE' hF',
        PartialCategory.subsetMul_eq_inter_of_subset_identities 𝒢.toPartialCategory hF' hE',
        Set.inter_comm]) }

@[simp, grind =] theorem partialIsometries_coe_star
    (A : PartialCategory.PartialIsometries 𝒢.toPartialCategory) :
    (star A).1 = 𝒢.inv '' A.1 := rfl

private theorem ehresmannMonoid_ext {M : Type u} [_root_.Monoid M] {E₁ E₂ : EhresmannMonoid M}
    (he : E₁.toEhresmannSemigroup = E₂.toEhresmannSemigroup) : E₁ = E₂ := by
  cases E₁; cases E₂; cases he; rfl

/-- The Ehresmann monoid structure induced by `InverseMonoid.toEhresmannMonoid` on
`PartialCategory.PartialIsometries 𝒢.toPartialCategory` coincides with
`PartialCategory.instEhresmannMonoidPartialIsometries`. -/
theorem toEhresmannMonoid_partialIsometries_eq :
    @InverseMonoid.toEhresmannMonoid (PartialCategory.PartialIsometries 𝒢.toPartialCategory)
        (instInverseMonoidPartialIsometries 𝒢) =
      PartialCategory.instEhresmannMonoidPartialIsometries 𝒢.toPartialCategory := by
  have hstar :
      (fun A : PartialCategory.PartialIsometries 𝒢.toPartialCategory ↦ star A * A) =
        @EhresmannSemigroup.starOp (PartialCategory.PartialIsometries 𝒢.toPartialCategory) _
          (PartialCategory.instEhresmannMonoidPartialIsometries
            𝒢.toPartialCategory).toEhresmannSemigroup := by
    funext A
    obtain ⟨_, hran⟩ :=
      (PartialCategory.isPartialIsometry_subset_iff 𝒢.toPartialCategory A.1).mp A.2
    apply Subtype.ext; ext z
    simp only [PartialCategory.partialIsometries_coe_mul, partialIsometries_coe_star,
      PartialCategory.partialIsometries_coe_starOp, PartialCategory.mem_subsetMul_iff,
      Set.mem_image, toPartialCategory_comp?, toPartialCategory_dom]
    refine ⟨?_, fun ⟨a, ha, hza⟩ ↦ ⟨𝒢.inv a, ⟨a, ha, rfl⟩, a, ha, hza ▸ 𝒢.mul?_inv_self a⟩⟩
    rintro ⟨_, ⟨a₁, ha₁, rfl⟩, a₂, ha₂, h12⟩
    have hc : 𝒢.Comp (𝒢.inv a₁) a₂ := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨z, h12⟩
    have ha_eq : a₁ = a₂ := hran a₁ ha₁ a₂ ha₂ (by
      have h := 𝒢.comp_iff_dom_eq_ran.mp hc; rwa [𝒢.dom_inv] at h)
    subst ha_eq; exact ⟨a₁, ha₁, Option.some.inj ((𝒢.mul?_inv_self a₁).symm.trans h12)⟩
  have hplus :
      (fun A : PartialCategory.PartialIsometries 𝒢.toPartialCategory ↦ A * star A) =
        @EhresmannSemigroup.plusOp (PartialCategory.PartialIsometries 𝒢.toPartialCategory) _
          (PartialCategory.instEhresmannMonoidPartialIsometries
            𝒢.toPartialCategory).toEhresmannSemigroup := by
    funext A
    obtain ⟨hdom, _⟩ :=
      (PartialCategory.isPartialIsometry_subset_iff 𝒢.toPartialCategory A.1).mp A.2
    apply Subtype.ext; ext z
    simp only [PartialCategory.partialIsometries_coe_mul, partialIsometries_coe_star,
      PartialCategory.partialIsometries_coe_plusOp, PartialCategory.mem_subsetMul_iff,
      Set.mem_image, toPartialCategory_comp?, toPartialCategory_ran]
    refine ⟨?_, fun ⟨a, ha, hza⟩ ↦ ⟨a, ha, 𝒢.inv a, ⟨a, ha, rfl⟩, hza ▸ 𝒢.mul?_self_inv a⟩⟩
    rintro ⟨a₁, ha₁, _, ⟨a₂, ha₂, rfl⟩, h12⟩
    have hc : 𝒢.Comp a₁ (𝒢.inv a₂) := 𝒢.comp_iff_exists_mul?_eq_some.mpr ⟨z, h12⟩
    have ha_eq : a₁ = a₂ := hdom a₁ ha₁ a₂ ha₂ (by
      have h := 𝒢.comp_iff_dom_eq_ran.mp hc; rwa [𝒢.ran_inv] at h)
    subst ha_eq; exact ⟨a₁, ha₁, Option.some.inj ((𝒢.mul?_self_inv a₁).symm.trans h12)⟩
  exact ehresmannMonoid_ext (EhresmannSemigroup.ext hstar hplus)

end PartialIsometriesInverseMonoid
end PartialGroupoid
end CategoryTheory

end PaperLib
