module

public import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
public import PaperLib.KnotTheory.Slice.AmbientIsotopy
public import PaperLib.KnotTheory.Slice.FoxMilnor
public import PaperLib.KnotTheory.TwoBridge.Group
public import PaperLib.LowDimTopology.Cork.RationalLattice
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.IsPrimePow
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.KnotTheory.KnotGroup

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metabolic Linking Forms, Casson–Gordon Metabelian Signature Obstructions, and Gilmer Bounds

This module develops the algebraic and geometric theory of non-singular torsion linking pairings on
abelian groups, metabolic subgroups, Atiyah–Patodi–Singer / Casson–Gordon metabelian twisted
signature defects, prime-power cyclic branched cover first homology groups, and the Casson–Gordon
slice obstruction for twist knots:

1. **Symmetric torsion linking forms and metabolizers**:
   `PaperLib.KnotTheory.Slice.TorsionCharacterGroup`, `PaperLib.KnotTheory.Slice.LinkingForm`,
   `PaperLib.KnotTheory.Slice.LinkingEquiv`, orthogonal complements `LinkingForm.orthogonal`,
   isotropic and metabolic subgroups (`IsIsotropic`, `IsMetabolizer`, `IsMetabolic`), short exact
   sequences `0 → A → H → TorsionCharacterGroup A → 0`, square-order theorem `|H| = |A|²`
   (`metabolic_linking_square_order`), and orthogonal direct sums under connected sum.
2. **Cyclic `ZMod` linking pairings and prime-square metabolizer uniqueness**: non-singular cyclic
   linking forms `zmodLinkingForm n u` on `ZMod n`, non-metabolic sharpness on `ZMod p` for primes
   `p`, and uniqueness of the order-`p` metabolizer `pℤ / p²ℤ` on `ZMod (p ^ 2)` forcing every
   non-trivial character vanishing on the metabolizer to have exact prime order `p`.
3. **Casson–Gordon twisted signature defects and intrinsic branched cover homology**:
   `PaperLib.KnotTheory.Slice.CassonGordonInvariant` packaging a non-singular linking form together
   with its rational character signature defect `sigmaDefect` and character nullity `nullity`,
   bordism realization, Novikov direct-sum additivity, and the intrinsic `r`-fold cyclic branched
   cover homology `BranchedCoverFirstHomology K x₀ r` of a smooth knot in `S³` (vanishing on every
   knot with perfect commutator subgroup, including `TauCeti.unknot`).
4. **Algebraically slice twist-knot classification**: exact characterization
   `IsMetabolicSeifertMatrix (twistKnotSeifertMatrix k) ↔ ∃ m : ℤ, k = m * (m + 1)` together with
   base-case isomorphism `TwoBridgeGroup 1 1 ≃* Multiplicative ℤ`.
5. **Casson–Gordon published pillar and corollaries**: Casson–Gordon's twist-knot slice obstruction
   (`casson_gordon_slice_obstruction`), smooth and topological non-sliceness corollaries, and a
   private non-degenerate algebraically slice `k = 6` (`m = 2`, `|H| = 25 = 5²`) obstruction check.

## Main declarations

* `PaperLib.KnotTheory.Slice.TorsionCharacterGroup`, `PaperLib.KnotTheory.Slice.LinkingForm`,
  `PaperLib.KnotTheory.Slice.LinkingEquiv`, `PaperLib.KnotTheory.Slice.LinkingForm.IsNonsingular`,
  `PaperLib.KnotTheory.Slice.LinkingForm.orthogonal`,
  `PaperLib.KnotTheory.Slice.LinkingForm.IsMetabolizer`,
  `PaperLib.KnotTheory.Slice.LinkingForm.IsMetabolic`,
  `PaperLib.KnotTheory.Slice.metabolic_linking_square_order`.
* `PaperLib.KnotTheory.Slice.zmodLinkingForm`, `PaperLib.KnotTheory.Slice.zmodPrimeSqSubgroup`,
  `PaperLib.KnotTheory.Slice.isMetabolizer_iff_eq_zmodPrimeSqSubgroup`,
  `PaperLib.KnotTheory.Slice.not_isMetabolic_zmodLinkingForm_prime`.
* `PaperLib.KnotTheory.Slice.CassonGordonInvariant`,
  `PaperLib.KnotTheory.Slice.BranchedCoverFirstHomology`,
  `PaperLib.KnotTheory.Slice.subsingleton_branchedCoverFirstHomology_unknot`.
* `PaperLib.KnotTheory.Slice.isMetabolicSeifertMatrix_twistKnotSeifertMatrix_iff`,
  `PaperLib.KnotTheory.Slice.casson_gordon_slice_obstruction`,
  `PaperLib.KnotTheory.Slice.not_isTopologicallySlice_of_twistKnotGroup`,
  `PaperLib.KnotTheory.Slice.not_isSmoothlySlice_of_twistKnotGroup`.
-/

public section

noncomputable section

open Matrix Metric LaurentPolynomial Set Topology
open scoped Manifold

namespace PaperLib.KnotTheory.Slice

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

universe u v w

/-! ### 1. Symmetric Torsion Linking Forms and Metabolizers -/

section LinkingForms

/-- Pontryagin $\mathbb{Q}/\mathbb{Z}$-valued character group `H →+ AddCircle (1 : ℚ)` of an
abelian group `H`. -/
abbrev TorsionCharacterGroup (H : Type u) [AddCommGroup H] : Type u :=
  H →+ AddCircle (1 : ℚ)

/-- For every abelian group `H`, `Nat.card (TorsionCharacterGroup H) = Nat.card H`. -/
theorem natCard_torsionCharacterGroup (H : Type u) [AddCommGroup H] :
    Nat.card (TorsionCharacterGroup H) = Nat.card H := by
  have heq : TorsionCharacterGroup H = CharacterModule H := rfl
  rw [heq]
  exact TauCeti.natCard_characterModule H

/-- Every character `χ : TorsionCharacterGroup A` on a subgroup `A ≤ H` extends to a character on
`H` by divisibility (Baer injectivity) of `AddCircle (1 : ℚ)`. -/
theorem exists_extension_torsionCharacter {H : Type u} [AddCommGroup H]
    (A : AddSubgroup H) (χ : TorsionCharacterGroup A) :
    ∃ ψ : TorsionCharacterGroup H, ψ.comp A.subtype = χ :=
  (CharacterModule.dual_surjective_of_injective A.subtype.toIntLinearMap A.subtype_injective) χ

/-- A symmetric torsion **linking form** on an abelian group `H`, valued in `AddCircle (1 : ℚ)`
($\mathbb{Q}/\mathbb{Z}$). -/
@[ext]
structure LinkingForm (H : Type u) [AddCommGroup H] where
  /-- Adjoint additive homomorphism `H →+ (H →+ AddCircle (1 : ℚ))`. -/
  toAddHom : H →+ TorsionCharacterGroup H
  /-- Symmetry `lk(x, y) = lk(y, x)` for all `x, y : H`. -/
  symm' : ∀ x y : H, toAddHom x y = toAddHom y x

/-- Function coercion evaluating a linking form `L : LinkingForm H` on `x : H` to a character
`L x : TorsionCharacterGroup H`. -/
instance instFunLikeLinkingForm (H : Type u) [AddCommGroup H] :
    FunLike (LinkingForm H) H (TorsionCharacterGroup H) where
  coe L := L.toAddHom
  coe_injective _ _ h := LinkingForm.ext (DFunLike.coe_injective h)

/-- Evaluating `L.toAddHom` agrees with function coercion. -/
@[simp, grind =]
theorem LinkingForm.toAddHom_apply {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x : H) :
    L.toAddHom x = L x := by rfl

/-- Symmetry of a linking form `L x y = L y x`. -/
theorem LinkingForm.apply_symm {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x y : H) :
    L x y = L y x :=
  L.symm' x y

/-- Left additivity of a linking form. -/
@[simp, grind =]
theorem LinkingForm.map_add_left {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x₁ x₂ y : H) :
    L (x₁ + x₂) y = L x₁ y + L x₂ y := by
  change (L.toAddHom (x₁ + x₂)) y = (L.toAddHom x₁) y + (L.toAddHom x₂) y
  rw [map_add, AddMonoidHom.add_apply]

/-- Right additivity of a linking form. -/
@[simp, grind =]
theorem LinkingForm.map_add_right {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x y₁ y₂ : H) :
    L x (y₁ + y₂) = L x y₁ + L x y₂ :=
  map_add (L x) y₁ y₂

/-- Left zero law for a linking form. -/
@[simp, grind =]
theorem LinkingForm.map_zero_left {H : Type u} [AddCommGroup H] (L : LinkingForm H) (y : H) :
    L 0 y = 0 := by
  change (L.toAddHom 0) y = 0
  rw [map_zero, AddMonoidHom.zero_apply]

/-- Right zero law for a linking form. -/
@[simp, grind =]
theorem LinkingForm.map_zero_right {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x : H) :
    L x 0 = 0 :=
  map_zero (L x)

/-- Left negation law for a linking form. -/
@[simp, grind =]
theorem LinkingForm.map_neg_left {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x y : H) :
    L (-x) y = -L x y := by
  change (L.toAddHom (-x)) y = -(L.toAddHom x) y
  rw [map_neg, AddMonoidHom.neg_apply]

/-- Right negation law for a linking form. -/
@[simp, grind =]
theorem LinkingForm.map_neg_right {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x y : H) :
    L x (-y) = -L x y :=
  map_neg (L x) y

/-- Zero linking form on `H`. -/
instance instZeroLinkingForm (H : Type u) [AddCommGroup H] : Zero (LinkingForm H) where
  zero := ⟨0, fun _ _ ↦ rfl⟩

/-- Inhabited instance on `LinkingForm H` via the zero linking form. -/
instance instInhabitedLinkingForm (H : Type u) [AddCommGroup H] : Inhabited (LinkingForm H) :=
  ⟨0⟩

/-- Evaluating the zero linking form gives `0`. -/
@[simp, grind =]
theorem LinkingForm.zero_apply {H : Type u} [AddCommGroup H] (x y : H) :
    (0 : LinkingForm H) x y = 0 := by rfl

/-- Negation of a linking form (orientation reversal of a 3-manifold). -/
instance instNegLinkingForm (H : Type u) [AddCommGroup H] : Neg (LinkingForm H) where
  neg L := ⟨-L.toAddHom, fun x y ↦ by
    change -(L.toAddHom x y) = -(L.toAddHom y x)
    rw [L.symm' x y]⟩

/-- Evaluating `-L` negates the linking value. -/
@[simp, grind =]
theorem LinkingForm.neg_apply {H : Type u} [AddCommGroup H] (L : LinkingForm H) (x y : H) :
    (-L) x y = -L x y := by rfl

/-- Orthogonal direct sum `L₁.directSum L₂` of linking forms on `H₁ × H₂` (modeling connected sum
of knots $\Sigma_r(K_1 \# K_2) = \Sigma_r(K_1) \# \Sigma_r(K_2)$). -/
def LinkingForm.directSum {H₁ : Type u} {H₂ : Type v} [AddCommGroup H₁] [AddCommGroup H₂]
    (L₁ : LinkingForm H₁) (L₂ : LinkingForm H₂) : LinkingForm (H₁ × H₂) where
  toAddHom :=
    { toFun := fun p ↦
        (L₁ p.1).comp (AddMonoidHom.fst H₁ H₂) + (L₂ p.2).comp (AddMonoidHom.snd H₁ H₂)
      map_zero' := by ext ⟨a, b⟩; simp
      map_add' := fun p q ↦ by ext ⟨a, b⟩; simp [add_add_add_comm] }
  symm' := fun p q ↦ by
    change L₁ p.1 q.1 + L₂ p.2 q.2 = L₁ q.1 p.1 + L₂ q.2 p.2
    rw [L₁.apply_symm, L₂.apply_symm]

/-- Evaluation formula for `LinkingForm.directSum`. -/
@[simp, grind =]
theorem LinkingForm.directSum_apply {H₁ : Type u} {H₂ : Type v}
    [AddCommGroup H₁] [AddCommGroup H₂]
    (L₁ : LinkingForm H₁) (L₂ : LinkingForm H₂) (p q : H₁ × H₂) :
    L₁.directSum L₂ p q = L₁ p.1 q.1 + L₂ p.2 q.2 := by rfl

/-- An isometric equivalence between two linking forms `L₁` and `L₂`. -/
structure LinkingEquiv {H₁ : Type u} {H₂ : Type v} [AddCommGroup H₁] [AddCommGroup H₂]
    (L₁ : LinkingForm H₁) (L₂ : LinkingForm H₂) extends H₁ ≃+ H₂ where
  /-- Preservation of the linking pairing. -/
  map_linking' : ∀ x y : H₁, L₂ (toFun x) (toFun y) = L₁ x y

/-- Identity `LinkingEquiv`. -/
def LinkingEquiv.refl {H : Type u} [AddCommGroup H] (L : LinkingForm H) : LinkingEquiv L L :=
  { AddEquiv.refl H with map_linking' := fun _ _ ↦ rfl }

/-- Inverse `LinkingEquiv`. -/
def LinkingEquiv.symm {H₁ : Type u} {H₂ : Type v} [AddCommGroup H₁] [AddCommGroup H₂]
    {L₁ : LinkingForm H₁} {L₂ : LinkingForm H₂} (e : LinkingEquiv L₁ L₂) : LinkingEquiv L₂ L₁ :=
  { e.toAddEquiv.symm with
    map_linking' := fun x y ↦ by
      simpa using (e.map_linking' (e.toAddEquiv.symm x) (e.toAddEquiv.symm y)).symm }

/-- Composition of `LinkingEquiv` isomorphisms. -/
def LinkingEquiv.trans {H₁ : Type u} {H₂ : Type v} {H₃ : Type w}
    [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup H₃]
    {L₁ : LinkingForm H₁} {L₂ : LinkingForm H₂} {L₃ : LinkingForm H₃}
    (e₁₂ : LinkingEquiv L₁ L₂) (e₂₃ : LinkingEquiv L₂ L₃) : LinkingEquiv L₁ L₃ :=
  { e₁₂.toAddEquiv.trans e₂₃.toAddEquiv with
    map_linking' := fun x y ↦ (e₂₃.map_linking' _ _).trans (e₁₂.map_linking' x y) }

/-- A linking form `L : LinkingForm H` is **non-singular** when its adjoint homomorphism
`L.toAddHom : H →+ TorsionCharacterGroup H` is bijective. -/
def LinkingForm.IsNonsingular {H : Type u} [AddCommGroup H] (L : LinkingForm H) : Prop :=
  Function.Bijective L.toAddHom

/-- Definitional unfolding of `LinkingForm.IsNonsingular`. -/
theorem LinkingForm.isNonsingular_def {H : Type u} [AddCommGroup H] (L : LinkingForm H) :
    L.IsNonsingular ↔ Function.Bijective L.toAddHom := Iff.rfl

/-- On a finite abelian group `H`, a linking form is non-singular if and only if its adjoint map is
injective (`∀ x, (∀ y, L x y = 0) → x = 0`), because `|TorsionCharacterGroup H| = |H|`. -/
theorem LinkingForm.isNonsingular_iff_injective {H : Type u} [AddCommGroup H] [Finite H]
    (L : LinkingForm H) :
    L.IsNonsingular ↔ Function.Injective L.toAddHom := by
  refine ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, ?_⟩⟩
  have hfinC : Finite (CharacterModule H) := inferInstance
  have hfinT : Finite (TorsionCharacterGroup H) := hfinC
  cases nonempty_fintype H
  cases nonempty_fintype (TorsionCharacterGroup H)
  have hcard : Fintype.card H = Fintype.card (TorsionCharacterGroup H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_torsionCharacterGroup]
  exact (Fintype.bijective_iff_injective_and_card L.toAddHom).mpr ⟨hinj, hcard⟩ |>.2

/-- Negation preserves non-singularity of a linking form. -/
theorem LinkingForm.IsNonsingular.neg {H : Type u} [AddCommGroup H] {L : LinkingForm H}
    (hL : L.IsNonsingular) : (-L).IsNonsingular := by
  refine ⟨fun x y h ↦ hL.1 ?_, fun χ ↦ ?_⟩
  · ext z
    have hz : (-L.toAddHom x) z = (-L.toAddHom y) z := DFunLike.congr_fun h z
    exact neg_inj.mp hz
  · obtain ⟨x, hx⟩ := hL.2 (-χ)
    refine ⟨x, ?_⟩
    ext z
    have hz : L.toAddHom x z = (-χ) z := DFunLike.congr_fun hx z
    change -(L.toAddHom x z) = χ z
    rw [hz, AddMonoidHom.neg_apply, neg_neg]

/-- Orthogonal direct sum preserves non-singularity of linking forms. -/
theorem LinkingForm.IsNonsingular.directSum {H₁ : Type u} {H₂ : Type v}
    [AddCommGroup H₁] [AddCommGroup H₂] {L₁ : LinkingForm H₁} {L₂ : LinkingForm H₂}
    (h₁ : L₁.IsNonsingular) (h₂ : L₂.IsNonsingular) :
    (L₁.directSum L₂).IsNonsingular := by
  constructor
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
    have h1 : L₁.toAddHom x₁ = L₁.toAddHom y₁ := by
      ext z₁
      simpa [LinkingForm.directSum] using DFunLike.congr_fun h (z₁, 0)
    have h2 : L₂.toAddHom x₂ = L₂.toAddHom y₂ := by
      ext z₂
      simpa [LinkingForm.directSum] using DFunLike.congr_fun h (0, z₂)
    exact Prod.ext (h₁.1 h1) (h₂.1 h2)
  · intro χ
    obtain ⟨x₁, hx₁⟩ := h₁.2 (χ.comp (AddMonoidHom.inl H₁ H₂))
    obtain ⟨x₂, hx₂⟩ := h₂.2 (χ.comp (AddMonoidHom.inr H₁ H₂))
    refine ⟨(x₁, x₂), ?_⟩
    ext ⟨z₁, z₂⟩
    change L₁ x₁ z₁ + L₂ x₂ z₂ = χ (z₁, z₂)
    have hz₁ : L₁ x₁ z₁ = χ (z₁, 0) := DFunLike.congr_fun hx₁ z₁
    have hz₂ : L₂ x₂ z₂ = χ (0, z₂) := DFunLike.congr_fun hx₂ z₂
    rw [hz₁, hz₂, ← map_add]
    simp

/-- Orthogonal complement $A^\perp = \{x \in H \mid \forall a \in A,\; L(x, a) = 0\}$ of a subgroup
`A : AddSubgroup H` under a linking form `L`. -/
def LinkingForm.orthogonal {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) : AddSubgroup H where
  carrier := {x : H | ∀ a ∈ A, L x a = 0}
  zero_mem' := fun a _ ↦ L.map_zero_left a
  add_mem' := fun hx hy a ha ↦ by rw [L.map_add_left, hx a ha, hy a ha, add_zero]
  neg_mem' := fun hx a ha ↦ by rw [L.map_neg_left, hx a ha, neg_zero]

/-- Membership characterization for `LinkingForm.orthogonal`. -/
@[grind =]
theorem LinkingForm.mem_orthogonal_iff {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) (x : H) :
    x ∈ L.orthogonal A ↔ ∀ a ∈ A, L x a = 0 := Iff.rfl

/-- Restriction map `H →+ TorsionCharacterGroup A` sending `x` to `(L x) ∘ A.subtype`. -/
def LinkingForm.restrictToSubgroup {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) : H →+ TorsionCharacterGroup A where
  toFun x := (L x).comp A.subtype
  map_zero' := by ext a; simp
  map_add' x y := by ext a; simp

/-- Evaluation formula for `LinkingForm.restrictToSubgroup`. -/
@[simp, grind =]
theorem LinkingForm.restrictToSubgroup_apply {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) (x : H) (a : A) :
    L.restrictToSubgroup A x a = L x a.1 := by rfl

/-- The kernel of `L.restrictToSubgroup A` equals `L.orthogonal A`. -/
@[simp]
theorem LinkingForm.ker_restrictToSubgroup {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) :
    (L.restrictToSubgroup A).ker = L.orthogonal A := by
  ext x
  simp only [AddMonoidHom.mem_ker, DFunLike.ext_iff, restrictToSubgroup_apply,
    AddMonoidHom.zero_apply, mem_orthogonal_iff, Subtype.forall]

/-- For every non-singular linking form `L` and subgroup `A ≤ H`, the restriction homomorphism
`L.restrictToSubgroup A : H →+ TorsionCharacterGroup A` is surjective. -/
theorem LinkingForm.surjective_restrictToSubgroup {H : Type u} [AddCommGroup H]
    {L : LinkingForm H} (hL : L.IsNonsingular) (A : AddSubgroup H) :
    Function.Surjective (L.restrictToSubgroup A) := by
  intro χ
  obtain ⟨ψ, hψ⟩ := exists_extension_torsionCharacter A χ
  obtain ⟨x, hx⟩ := hL.2 ψ
  refine ⟨x, ?_⟩
  ext a
  change L.toAddHom x a.1 = χ a
  rw [hx]
  exact DFunLike.congr_fun hψ a

/-- Canonical isomorphism `(H ⧸ L.orthogonal A) ≃+ TorsionCharacterGroup A` induced by a
non-singular linking form `L`. -/
def LinkingForm.quotientOrthogonalEquivCharacterGroup {H : Type u} [AddCommGroup H]
    {L : LinkingForm H} (hL : L.IsNonsingular) (A : AddSubgroup H) :
    (H ⧸ L.orthogonal A) ≃+ TorsionCharacterGroup A :=
  (QuotientAddGroup.quotientAddEquivOfEq (L.ker_restrictToSubgroup A).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (L.restrictToSubgroup A)
      (L.surjective_restrictToSubgroup hL A))

/-- Evaluation of `quotientOrthogonalEquivCharacterGroup` on cosets. -/
@[simp]
theorem LinkingForm.quotientOrthogonalEquivCharacterGroup_mk {H : Type u} [AddCommGroup H]
    {L : LinkingForm H} (hL : L.IsNonsingular) (A : AddSubgroup H) (x : H) (a : A) :
    L.quotientOrthogonalEquivCharacterGroup hL A (QuotientAddGroup.mk x) a = L x a.1 := by rfl

/-- A subgroup `A ≤ H` is **isotropic** for `L` if `A ≤ L.orthogonal A`. -/
def LinkingForm.IsIsotropic {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) : Prop :=
  A ≤ L.orthogonal A

/-- A subgroup `A ≤ H` is a **metabolizer** (Lagrangian subgroup) for `L` if `L.orthogonal A = A`
($A^\perp = A$). -/
def LinkingForm.IsMetabolizer {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) : Prop :=
  L.orthogonal A = A

/-- Definitional unfolding of `LinkingForm.IsMetabolizer`. -/
theorem LinkingForm.isMetabolizer_def {H : Type u} [AddCommGroup H] (L : LinkingForm H)
    (A : AddSubgroup H) :
    L.IsMetabolizer A ↔ L.orthogonal A = A := Iff.rfl

/-- Every metabolizer is isotropic. -/
theorem LinkingForm.IsMetabolizer.isIsotropic {H : Type u} [AddCommGroup H] {L : LinkingForm H}
    {A : AddSubgroup H} (hA : L.IsMetabolizer A) : L.IsIsotropic A :=
  hA.symm.le

/-- A linking form `L` is **metabolic** if it admits a metabolizer subgroup `A ≤ H`. -/
def LinkingForm.IsMetabolic {H : Type u} [AddCommGroup H] (L : LinkingForm H) : Prop :=
  ∃ A : AddSubgroup H, L.IsMetabolizer A

/-- Definitional unfolding of `LinkingForm.IsMetabolic`. -/
theorem LinkingForm.isMetabolic_def {H : Type u} [AddCommGroup H] (L : LinkingForm H) :
    L.IsMetabolic ↔ ∃ A : AddSubgroup H, L.IsMetabolizer A := Iff.rfl

/-- Product characterization of metabolizers under orthogonal direct sum `L₁.directSum L₂`. -/
theorem LinkingForm.isMetabolizer_prod_iff {H₁ : Type u} {H₂ : Type v}
    [AddCommGroup H₁] [AddCommGroup H₂]
    (L₁ : LinkingForm H₁) (L₂ : LinkingForm H₂) (A₁ : AddSubgroup H₁) (A₂ : AddSubgroup H₂) :
    (L₁.directSum L₂).IsMetabolizer (A₁.prod A₂) ↔ L₁.IsMetabolizer A₁ ∧ L₂.IsMetabolizer A₂ := by
  have horth : (L₁.directSum L₂).orthogonal (A₁.prod A₂) =
      (L₁.orthogonal A₁).prod (L₂.orthogonal A₂) := by
    ext ⟨x₁, x₂⟩
    simp only [mem_orthogonal_iff, AddSubgroup.mem_prod, Prod.forall, directSum_apply]
    refine ⟨fun h ↦ ⟨fun a₁ ha₁ ↦ ?_, fun a₂ ha₂ ↦ ?_⟩,
      fun ⟨h₁, h₂⟩ a₁ a₂ ⟨ha₁, ha₂⟩ ↦ by rw [h₁ a₁ ha₁, h₂ a₂ ha₂, add_zero]⟩
    · simpa using h a₁ 0 ⟨ha₁, A₂.zero_mem⟩
    · simpa using h 0 a₂ ⟨A₁.zero_mem, ha₂⟩
  rw [IsMetabolizer, IsMetabolizer, IsMetabolizer, horth]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · ext x₁
    have hx := SetLike.ext_iff.mp h (x₁, 0)
    simpa [AddSubgroup.mem_prod] using hx
  · ext x₂
    have hx := SetLike.ext_iff.mp h (0, x₂)
    simpa [AddSubgroup.mem_prod] using hx

/-- **Metabolic Linking Exact Sequence and Square Order Theorem**: whenever an abelian group `H`
carries a non-singular linking form `L` admitting a metabolizer `A = A^\perp`, the sequence
`0 → A → H → TorsionCharacterGroup A → 0` is short exact and `Nat.card H = Nat.card A ^ 2`. -/
theorem metabolic_linking_square_order {H : Type u} [AddCommGroup H]
    {L : LinkingForm H} (hL : L.IsNonsingular) {A : AddSubgroup H} (hA : L.IsMetabolizer A) :
    Function.Injective A.subtype ∧
      Function.Exact A.subtype (L.restrictToSubgroup A) ∧
      Function.Surjective (L.restrictToSubgroup A) ∧
      Nat.card H = Nat.card A ^ 2 := by
  refine ⟨A.subtype_injective, fun x ↦ ?_, L.surjective_restrictToSubgroup hL A, ?_⟩
  · rw [← AddMonoidHom.mem_ker, L.ker_restrictToSubgroup, hA]
    simp
  · have hlag : Nat.card H = Nat.card A * Nat.card (H ⧸ A) :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup A).trans (mul_comm _ _)
    have hquot : Nat.card (H ⧸ A) = Nat.card (TorsionCharacterGroup A) := by
      have heq : Nat.card (H ⧸ L.orthogonal A) = Nat.card (TorsionCharacterGroup A) :=
        Nat.card_congr (L.quotientOrthogonalEquivCharacterGroup hL A).toEquiv
      rwa [hA] at heq
    rw [hlag, hquot, natCard_torsionCharacterGroup A, sq]

/-- Every abelian group admitting a metabolic non-singular linking form has square `Nat.card`. -/
theorem isSquare_natCard_of_isMetabolic {H : Type u} [AddCommGroup H]
    {L : LinkingForm H} (hL : L.IsNonsingular) (hm : L.IsMetabolic) :
    IsSquare (Nat.card H) := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨-, -, -, hsq⟩ := metabolic_linking_square_order hL hA
  exact ⟨Nat.card A, by rw [hsq, sq]⟩

/-- No abelian group of non-square `Nat.card` admits a metabolic non-singular linking form. -/
theorem not_isMetabolic_of_not_isSquare_natCard {H : Type u} [AddCommGroup H]
    (hnsq : ¬ IsSquare (Nat.card H)) {L : LinkingForm H} (hL : L.IsNonsingular) :
    ¬ L.IsMetabolic :=
  fun hm ↦ hnsq (isSquare_natCard_of_isMetabolic hL hm)

end LinkingForms

/-! ### 2. Cyclic `ZMod` Linking Forms and Prime-Square Metabolizer Uniqueness -/

section CyclicLinking

/-- Helper: two rationals define equal elements in `AddCircle (1 : ℚ)` when their difference is an
integer. -/
private theorem addCircle_coe_eq_of_sub_eq_int {a b : ℚ} {m : ℤ} (h : a - b = (m : ℚ)) :
    (a : AddCircle (1 : ℚ)) = (b : AddCircle (1 : ℚ)) := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by rw [zsmul_one, h]⟩

/-- Auxiliary character on `ZMod n` sending `y` to `(k * y.val / n : AddCircle (1 : ℚ))`. -/
private def zmodCharOfInt (n : ℕ) [NeZero n] (k : ℤ) : TorsionCharacterGroup (ZMod n) where
  toFun y := (((k * (y.val : ℤ) : ℚ) / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))
  map_zero' := by simp
  map_add' y₁ y₂ := by
    have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hmod : ((y₁ + y₂).val : ℤ) = (y₁.val : ℤ) + (y₂.val : ℤ) -
        (n : ℤ) * (((y₁.val + y₂.val) / n : ℕ) : ℤ) := by
      have hdiv := Nat.div_add_mod (y₁.val + y₂.val) n
      have hval : (y₁ + y₂).val = (y₁.val + y₂.val) % n := ZMod.val_add y₁ y₂
      omega
    rw [← QuotientAddGroup.mk_add]
    refine addCircle_coe_eq_of_sub_eq_int
      (m := -k * (((y₁.val + y₂.val) / n : ℕ) : ℤ)) ?_
    have hmod_q : (((y₁ + y₂).val : ℤ) : ℚ) = ((y₁.val : ℤ) : ℚ) + ((y₂.val : ℤ) : ℚ) -
        (n : ℚ) * ((((y₁.val + y₂.val) / n : ℕ) : ℤ) : ℚ) := by exact_mod_cast hmod
    rw [hmod_q]
    push_cast
    field_simp [hn]
    ring

/-- Canonical non-singular cyclic linking form on `ZMod n` scaled by a unit `u : (ZMod n)ˣ`:
$\mathrm{lk}_{n, u}(x, y) = u x y / n \pmod 1 \in \mathrm{AddCircle}(1 : \mathbb{Q})$. -/
def zmodLinkingForm (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : LinkingForm (ZMod n) where
  toAddHom :=
    { toFun := fun x ↦ zmodCharOfInt n (((u : ZMod n).val : ℤ) * (x.val : ℤ))
      map_zero' := by
        ext y
        simp [zmodCharOfInt]
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [zmodCharOfInt, AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hmod : ((x₁ + x₂).val : ℤ) = (x₁.val : ℤ) + (x₂.val : ℤ) -
            (n : ℤ) * (((x₁.val + x₂.val) / n : ℕ) : ℤ) := by
          have hdiv := Nat.div_add_mod (x₁.val + x₂.val) n
          have hval : (x₁ + x₂).val = (x₁.val + x₂.val) % n := ZMod.val_add x₁ x₂
          omega
        rw [← QuotientAddGroup.mk_add]
        refine addCircle_coe_eq_of_sub_eq_int
          (m := -(((u : ZMod n).val : ℤ) * (((x₁.val + x₂.val) / n : ℕ) : ℤ) * (y.val : ℤ))) ?_
        have hmod_q : (((x₁ + x₂).val : ℤ) : ℚ) = ((x₁.val : ℤ) : ℚ) + ((x₂.val : ℤ) : ℚ) -
            (n : ℚ) * ((((x₁.val + x₂.val) / n : ℕ) : ℤ) : ℚ) := by exact_mod_cast hmod
        push_cast [hmod_q]
        field_simp [hn]
        ring }
  symm' := fun x y ↦ by
    simp only [zmodCharOfInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    push_cast
    ring

/-- Evaluation formula for `zmodLinkingForm`. -/
theorem zmodLinkingForm_apply (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (x y : ZMod n) :
    zmodLinkingForm n u x y =
      (((((u : ZMod n).val : ℚ) * (x.val : ℚ) * (y.val : ℚ)) / (n : ℚ) : ℚ) :
        AddCircle (1 : ℚ)) := by
  change zmodCharOfInt n (((u : ZMod n).val : ℤ) * (x.val : ℤ)) y = _
  simp only [zmodCharOfInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1
  push_cast
  ring

/-- `zmodLinkingForm n u` is non-singular for every `n ≥ 1` and every unit `u : (ZMod n)ˣ`. -/
theorem isNonsingular_zmodLinkingForm (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    (zmodLinkingForm n u).IsNonsingular := by
  rw [LinkingForm.isNonsingular_iff_injective]
  intro x₁ x₂ h
  suffices h0 : ∀ x : ZMod n, zmodLinkingForm n u x 1 = 0 → x = 0 by
    have hsub : zmodLinkingForm n u (x₁ - x₂) 1 = 0 := by
      rw [sub_eq_add_neg, LinkingForm.map_add_left, LinkingForm.map_neg_left]
      have h1 : zmodLinkingForm n u x₁ 1 = zmodLinkingForm n u x₂ 1 := DFunLike.congr_fun h 1
      rw [h1, add_neg_cancel]
    exact sub_eq_zero.mp (h0 _ hsub)
  intro x hx
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim x 0
  have : Fact (1 < n) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩⟩
  rw [zmodLinkingForm_apply, ZMod.val_one, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  rw [zsmul_one] at hm
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmul : ((u : ZMod n).val : ℚ) * (x.val : ℚ) = (m : ℚ) * (n : ℚ) := by
    have hm1 : ((u : ZMod n).val : ℚ) * (x.val : ℚ) * (1 : ℕ) / (n : ℚ) = (m : ℚ) := hm.symm
    simp only [Nat.cast_one, mul_one] at hm1
    exact (div_eq_iff hnq).mp hm1
  have hint : ((u : ZMod n).val : ℤ) * (x.val : ℤ) = m * (n : ℤ) := by exact_mod_cast hmul
  have hzmod : ((u : ZMod n) * x : ZMod n) = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod n) hint
    simpa using hcast
  have hinv := congrArg (fun z : ZMod n ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) hzmod
  simpa [← mul_assoc] using hinv

/-- **Sharpness counterexample**: for every prime `p` and unit `u : (ZMod p)ˣ` (e.g. `p = 3` for
the trefoil double cover), `zmodLinkingForm p u` is non-singular yet admits **no** metabolizer. -/
theorem not_isMetabolic_zmodLinkingForm_prime {p : ℕ} (hp : p.Prime)
    [NeZero p] (u : (ZMod p)ˣ) :
    ¬ (zmodLinkingForm p u).IsMetabolic := by
  refine not_isMetabolic_of_not_isSquare_natCard ?_ (isNonsingular_zmodLinkingForm p u)
  rw [Nat.card_zmod]
  rintro ⟨r, hr⟩
  have hval := congrArg (fun m : ℕ ↦ m.factorization p) hr
  have hr0 : r ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [hr, h0, mul_zero])
  rw [Nat.Prime.factorization_self hp, Nat.factorization_mul hr0 hr0] at hval
  simp only [Finsupp.coe_add, Pi.add_apply] at hval
  omega

/-- Canonical order-`p` subgroup `pℤ / p²ℤ` of `ZMod (p ^ 2)`. -/
def zmodPrimeSqSubgroup (p : ℕ) : AddSubgroup (ZMod (p ^ 2)) :=
  AddSubgroup.zmultiples (p : ZMod (p ^ 2))

/-- Membership characterization for `zmodPrimeSqSubgroup p`: an element `x : ZMod (p ^ 2)` lies in
`pℤ / p²ℤ` if and only if `p ∣ x.val` (for `1 ≤ p`). -/
theorem mem_zmodPrimeSqSubgroup_iff {p : ℕ} (hp : 1 ≤ p) (x : ZMod (p ^ 2)) :
    x ∈ zmodPrimeSqSubgroup p ↔ p ∣ x.val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  rw [zmodPrimeSqSubgroup, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hcast : (k • (p : ZMod (p ^ 2)) : ZMod (p ^ 2)) = ((k * (p : ℤ) : ℤ) : ZMod (p ^ 2)) := by
      simp [zsmul_eq_mul]
    rw [hcast]
    set z : ZMod (p ^ 2) := ((k * (p : ℤ) : ℤ) : ZMod (p ^ 2))
    have hmod := ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) - k * (p : ℤ)) (p ^ 2)
    have h0 : ((((z.val : ℤ) - k * (p : ℤ) : ℤ)) : ZMod (p ^ 2)) = 0 := by
      simp [z]
    obtain ⟨q, hq⟩ := hmod.mp h0
    have hp2q : ((p ^ 2 : ℕ) : ℤ) * q = (p : ℤ) * ((p : ℤ) * q) := by
      push_cast
      ring
    have hdvd : (p : ℤ) ∣ (z.val : ℤ) := ⟨k + (p : ℤ) * q, by linarith⟩
    exact Int.ofNat_dvd.mp hdvd
  · rintro ⟨m, hm⟩
    refine ⟨(m : ℤ), ?_⟩
    have hx : ((x.val : ℕ) : ZMod (p ^ 2)) = x := ZMod.natCast_zmod_val x
    rw [hm] at hx
    simpa [zsmul_eq_mul, mul_comm] using hx

/-- For every prime `p` and unit `u : (ZMod (p ^ 2))ˣ`, `zmodPrimeSqSubgroup p` is the **unique**
metabolizer of `zmodLinkingForm (p ^ 2) u` on `ZMod (p ^ 2)`. -/
theorem isMetabolizer_iff_eq_zmodPrimeSqSubgroup {p : ℕ} (hp : p.Prime)
    [NeZero (p ^ 2)] (u : (ZMod (p ^ 2))ˣ) (A : AddSubgroup (ZMod (p ^ 2))) :
    (zmodLinkingForm (p ^ 2) u).IsMetabolizer A ↔ A = zmodPrimeSqSubgroup p := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2_pos : 0 < (p ^ 2 : ℕ) := pow_pos hp.pos 2
  have hMetaP : (zmodLinkingForm (p ^ 2) u).IsMetabolizer (zmodPrimeSqSubgroup p) := by
    ext x
    rw [LinkingForm.mem_orthogonal_iff, mem_zmodPrimeSqSubgroup_iff hp1]
    constructor
    · intro hx
      have hxp := hx (p : ZMod (p ^ 2)) (AddSubgroup.mem_zmultiples _)
      rw [zmodLinkingForm_apply, AddCircle.coe_eq_zero_iff] at hxp
      obtain ⟨m, hm⟩ := hxp
      rw [zsmul_one] at hm
      have hp_val : ((p : ZMod (p ^ 2)).val : ℕ) = p :=
        ZMod.val_natCast_of_lt (by nlinarith [hp.two_le])
      have hnq : ((p ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp2_pos.ne'
      have hmul : ((u : ZMod (p ^ 2)).val : ℚ) * (x.val : ℚ) * (p : ℚ) =
          (m : ℚ) * ((p ^ 2 : ℕ) : ℚ) := by
        have hm1 : ((u : ZMod (p ^ 2)).val : ℚ) * (x.val : ℚ) * ((p : ZMod (p ^ 2)).val : ℚ) /
            ((p ^ 2 : ℕ) : ℚ) = (m : ℚ) := hm.symm
        rw [hp_val] at hm1
        exact (div_eq_iff hnq).mp hm1
      have hint : ((u : ZMod (p ^ 2)).val : ℤ) * (x.val : ℤ) * (p : ℤ) =
          m * ((p : ℤ) ^ 2) := by
        have h1 : (((u : ZMod (p ^ 2)).val : ℤ) * (x.val : ℤ) * (p : ℤ) : ℚ) =
            (m * ((p : ℤ) ^ 2) : ℚ) := by push_cast at hmul ⊢; linarith
        exact_mod_cast h1
      have hcancel : ((u : ZMod (p ^ 2)).val : ℤ) * (x.val : ℤ) = m * (p : ℤ) :=
        mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linarith [sq (p : ℤ)])
      have hcop : Nat.Coprime p (u : ZMod (p ^ 2)).val := by
        have hcop2 : Nat.Coprime (u : ZMod (p ^ 2)).val (p ^ 2) :=
          ZMod.val_coe_unit_coprime u
        exact (hcop2.coprime_dvd_right (dvd_pow_self p (by decide))).symm
      have hdvd_prod : p ∣ (u : ZMod (p ^ 2)).val * x.val := by
        refine Int.ofNat_dvd.mp ⟨m, ?_⟩
        push_cast
        linarith
      exact hcop.dvd_of_dvd_mul_left hdvd_prod
    · rintro ⟨k, hk⟩ a ha
      obtain ⟨l, hl⟩ := (mem_zmodPrimeSqSubgroup_iff hp1 a).mp ha
      rw [zmodLinkingForm_apply, hk, hl, AddCircle.coe_eq_zero_iff]
      refine ⟨((u : ZMod (p ^ 2)).val : ℤ) * (k : ℤ) * (l : ℤ), ?_⟩
      rw [zsmul_one]
      have hnq : ((p ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp2_pos.ne'
      push_cast
      field_simp [hnq]
  refine ⟨fun hA ↦ ?_, fun h ↦ h ▸ hMetaP⟩
  obtain ⟨-, -, -, hcardA⟩ :=
    metabolic_linking_square_order (isNonsingular_zmodLinkingForm (p ^ 2) u) hA
  obtain ⟨-, -, -, hcardP⟩ :=
    metabolic_linking_square_order (isNonsingular_zmodLinkingForm (p ^ 2) u) hMetaP
  rw [Nat.card_zmod] at hcardA hcardP
  have hA_eq_p : Nat.card A = p := by nlinarith [Nat.zero_le (Nat.card A), hp.pos]
  have hP_eq_p : Nat.card (zmodPrimeSqSubgroup p) = p := by
    nlinarith [Nat.zero_le (Nat.card (zmodPrimeSqSubgroup p)), hp.pos]
  have hsub : A ≤ zmodPrimeSqSubgroup p := by
    intro x hx
    rw [mem_zmodPrimeSqSubgroup_iff hp1]
    by_contra hndvd
    have hcop_p : Nat.Coprime x.val p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hcop_p2 : Nat.Coprime x.val (p ^ 2) := hcop_p.pow_right 2
    have hunit : IsUnit x := (ZMod.isUnit_iff_coprime x.val (p ^ 2)).mpr hcop_p2 |>.imp
      fun v hv ↦ by rwa [ZMod.natCast_zmod_val] at hv
    obtain ⟨v, rfl⟩ := hunit
    have h1_mem : (1 : ZMod (p ^ 2)) ∈ A := by
      have hinv : ((v⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val • (v : ZMod (p ^ 2)) ∈ A :=
        nsmul_mem hx _
      simpa [ZMod.natCast_zmod_val] using hinv
    have htop : A = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y.val • (1 : ZMod (p ^ 2)) ∈ A := nsmul_mem h1_mem y.val
      simpa [ZMod.natCast_zmod_val] using hy
    have hcard_top : Nat.card A = p ^ 2 := by
      rw [htop]
      exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans (Nat.card_zmod (p ^ 2))
    nlinarith [hp.two_le]
  exact AddSubgroup.eq_of_le_of_card_ge hsub (by rw [hA_eq_p, hP_eq_p])

/-- Every non-trivial character `χ : TorsionCharacterGroup (ZMod (p ^ 2))` (`χ ≠ 0`) vanishing on
the unique metabolizer `zmodPrimeSqSubgroup p` has exact prime additive order `addOrderOf χ = p`. -/
theorem addOrderOf_eq_prime_of_vanish_zmodPrimeSqSubgroup {p : ℕ} (hp : p.Prime)
    [NeZero (p ^ 2)] {χ : TorsionCharacterGroup (ZMod (p ^ 2))} (hχ : χ ≠ 0)
    (hvan : ∀ a ∈ zmodPrimeSqSubgroup p, χ a = 0) :
    addOrderOf χ = p := by
  have hp_smul : p • χ = 0 := by
    ext x
    change p • χ x = 0
    rw [← map_nsmul]
    have hpx : p • x ∈ zmodPrimeSqSubgroup p := by
      refine ⟨(x.val : ℤ), ?_⟩
      have hx : ((x.val : ℕ) : ZMod (p ^ 2)) = x := ZMod.natCast_zmod_val x
      calc (x.val : ℤ) • (p : ZMod (p ^ 2))
          = ((x.val : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by simp [zsmul_eq_mul]
        _ = p • x := by rw [hx, mul_comm, nsmul_eq_mul]
    exact hvan _ hpx
  have hdvd : addOrderOf χ ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hp_smul
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hχ
  · exact hp_eq

end CyclicLinking

/-! ### 3. Casson–Gordon Twisted Signature Invariants and Branched Cover Homology -/

section CassonGordonAndBranchedCover

/-- **Casson–Gordon Metabelian Twisted Signature Package** on an abelian group `H` (representing
$H_1(\Sigma_r(K); \mathbb{Z})$ of a rational homology $3$-sphere branched cover): pairs a
non-singular torsion linking form `linking` with its rational Atiyah–Patodi–Singer character
signature defect `sigmaDefect` ($\sigma_1(K, \chi) \in \mathbb{Q}$) and character nullity `nullity`
($\mathrm{null}_\chi \in \mathbb{N}$), normalized at `0` and conjugation-invariant (`-χ`). -/
@[ext]
structure CassonGordonInvariant (H : Type u) [AddCommGroup H] where
  /-- Underlying torsion linking form on `H`. -/
  linking : LinkingForm H
  /-- Non-singularity of the linking form. -/
  isNonsingular : linking.IsNonsingular
  /-- Rational Atiyah–Patodi–Singer / Casson–Gordon twisted signature defect $\sigma_1(\chi)$. -/
  sigmaDefect : TorsionCharacterGroup H → ℚ
  /-- Twisted homology nullity $\mathrm{null}_\chi \in \mathbb{N}$. -/
  nullity : TorsionCharacterGroup H → ℕ
  /-- Normalization $\sigma_1(0) = 0$ at the trivial character. -/
  sigmaDefect_zero : sigmaDefect 0 = 0
  /-- Conjugation symmetry $\sigma_1(-\chi) = \sigma_1(\chi)$. -/
  sigmaDefect_neg : ∀ χ : TorsionCharacterGroup H, sigmaDefect (-χ) = sigmaDefect χ
  /-- Normalization $\mathrm{null}_0 = 0$ at the trivial character. -/
  nullity_zero : nullity 0 = 0
  /-- Conjugation symmetry $\mathrm{null}_{-\chi} = \mathrm{null}_\chi$. -/
  nullity_neg : ∀ χ : TorsionCharacterGroup H, nullity (-χ) = nullity χ

/-- Trivial `CassonGordonInvariant` on a subsingleton abelian group (e.g. $\Sigma_r(U) = S^3$). -/
def CassonGordonInvariant.ofSubsingleton (H : Type u) [AddCommGroup H] [Subsingleton H] :
    CassonGordonInvariant H where
  linking := 0
  isNonsingular := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun χ ↦ ⟨0, by
    ext x
    simp [Subsingleton.elim x 0]⟩⟩
  sigmaDefect := fun _ ↦ 0
  nullity := fun _ ↦ 0
  sigmaDefect_zero := rfl
  sigmaDefect_neg := fun _ ↦ rfl
  nullity_zero := rfl
  nullity_neg := fun _ ↦ rfl

/-- `CassonGordonInvariant PUnit` is inhabited via `ofSubsingleton`. -/
instance instInhabitedCassonGordonInvariantPUnit : Inhabited (CassonGordonInvariant PUnit) :=
  ⟨CassonGordonInvariant.ofSubsingleton PUnit⟩

/-- Orientation reversal of a `CassonGordonInvariant`: negates both `linking` and `sigmaDefect`
while preserving `nullity`. -/
def CassonGordonInvariant.neg {H : Type u} [AddCommGroup H] (C : CassonGordonInvariant H) :
    CassonGordonInvariant H where
  linking := -C.linking
  isNonsingular := C.isNonsingular.neg
  sigmaDefect := fun χ ↦ -C.sigmaDefect χ
  nullity := C.nullity
  sigmaDefect_zero := by simp [C.sigmaDefect_zero]
  sigmaDefect_neg := fun χ ↦ by simp [C.sigmaDefect_neg]
  nullity_zero := C.nullity_zero
  nullity_neg := C.nullity_neg

/-- Orthogonal direct sum of two `CassonGordonInvariant` packages under connected sum of knots,
satisfying Novikov signature-defect additivity. -/
def CassonGordonInvariant.directSum {H₁ : Type u} {H₂ : Type v}
    [AddCommGroup H₁] [AddCommGroup H₂]
    (C₁ : CassonGordonInvariant H₁) (C₂ : CassonGordonInvariant H₂) :
    CassonGordonInvariant (H₁ × H₂) where
  linking := C₁.linking.directSum C₂.linking
  isNonsingular := C₁.isNonsingular.directSum C₂.isNonsingular
  sigmaDefect := fun χ ↦
    C₁.sigmaDefect (χ.comp (AddMonoidHom.inl H₁ H₂)) +
      C₂.sigmaDefect (χ.comp (AddMonoidHom.inr H₁ H₂))
  nullity := fun χ ↦
    C₁.nullity (χ.comp (AddMonoidHom.inl H₁ H₂)) +
      C₂.nullity (χ.comp (AddMonoidHom.inr H₁ H₂))
  sigmaDefect_zero := by
    have h1 : (0 : TorsionCharacterGroup (H₁ × H₂)).comp (AddMonoidHom.inl H₁ H₂) = 0 := by
      ext; rfl
    have h2 : (0 : TorsionCharacterGroup (H₁ × H₂)).comp (AddMonoidHom.inr H₁ H₂) = 0 := by
      ext; rfl
    rw [h1, h2, C₁.sigmaDefect_zero, C₂.sigmaDefect_zero, add_zero]
  sigmaDefect_neg := fun χ ↦ by
    have h1 : (-χ).comp (AddMonoidHom.inl H₁ H₂) = -(χ.comp (AddMonoidHom.inl H₁ H₂)) := by
      ext; rfl
    have h2 : (-χ).comp (AddMonoidHom.inr H₁ H₂) = -(χ.comp (AddMonoidHom.inr H₁ H₂)) := by
      ext; rfl
    rw [h1, h2, C₁.sigmaDefect_neg, C₂.sigmaDefect_neg]
  nullity_zero := by
    have h1 : (0 : TorsionCharacterGroup (H₁ × H₂)).comp (AddMonoidHom.inl H₁ H₂) = 0 := by
      ext; rfl
    have h2 : (0 : TorsionCharacterGroup (H₁ × H₂)).comp (AddMonoidHom.inr H₁ H₂) = 0 := by
      ext; rfl
    rw [h1, h2, C₁.nullity_zero, C₂.nullity_zero, add_zero]
  nullity_neg := fun χ ↦ by
    have h1 : (-χ).comp (AddMonoidHom.inl H₁ H₂) = -(χ.comp (AddMonoidHom.inl H₁ H₂)) := by
      ext; rfl
    have h2 : (-χ).comp (AddMonoidHom.inr H₁ H₂) = -(χ.comp (AddMonoidHom.inr H₁ H₂)) := by
      ext; rfl
    rw [h1, h2, C₁.nullity_neg, C₂.nullity_neg]

/-- **Novikov Additivity of `CassonGordonInvariant.directSum`**: evaluating `C₁.directSum C₂` on a
product character `χ₁ ⊕ χ₂` adds the individual signature defects. -/
@[simp, grind =]
theorem CassonGordonInvariant.directSum_sigmaDefect {H₁ : Type u} {H₂ : Type v}
    [AddCommGroup H₁] [AddCommGroup H₂]
    (C₁ : CassonGordonInvariant H₁) (C₂ : CassonGordonInvariant H₂)
    (χ₁ : TorsionCharacterGroup H₁) (χ₂ : TorsionCharacterGroup H₂) :
    (C₁.directSum C₂).sigmaDefect
        (χ₁.comp (AddMonoidHom.fst H₁ H₂) + χ₂.comp (AddMonoidHom.snd H₁ H₂)) =
      C₁.sigmaDefect χ₁ + C₂.sigmaDefect χ₂ := by
  have h1 : (χ₁.comp (AddMonoidHom.fst H₁ H₂) + χ₂.comp (AddMonoidHom.snd H₁ H₂)).comp
      (AddMonoidHom.inl H₁ H₂) = χ₁ := by ext x; simp
  have h2 : (χ₁.comp (AddMonoidHom.fst H₁ H₂) + χ₂.comp (AddMonoidHom.snd H₁ H₂)).comp
      (AddMonoidHom.inr H₁ H₂) = χ₂ := by ext y; simp
  change C₁.sigmaDefect _ + C₂.sigmaDefect _ = _
  rw [h1, h2]

/-- Rational Casson–Gordon bordism signature defect $\sigma_1 = (\sigma(W) - \sigma_\chi(W)) / m$
associated to an oriented `4`-manifold bounding `m ≥ 1` copies of $(\Sigma_r(K), \chi)$ with
ordinary signature `ordSig : ℤ` and twisted signature `twistedSig : ℤ`. -/
def bordismSignatureDefect (m : ℕ) (ordSig twistedSig : ℤ) : ℚ :=
  ((ordSig - twistedSig : ℤ) : ℚ) / (m : ℚ)

/-- Boundary connected sum of `m`-fold bounding `4`-manifolds adds `bordismSignatureDefect`. -/
theorem bordismSignatureDefect_add (m : ℕ) (s₁ t₁ s₂ t₂ : ℤ) :
    bordismSignatureDefect m (s₁ + s₂) (t₁ + t₂) =
      bordismSignatureDefect m s₁ t₁ + bordismSignatureDefect m s₂ t₂ := by
  simp only [bordismSignatureDefect]
  push_cast
  ring

/-- Subgroup of `Additive (Abelianization (commutator (K.KnotGroup x₀)))` spanned by `r`-th power
deck differences $[g^r u g^{-r}] - [u]$ (`g ∈ π_1(S³ \ K)`, `u ∈ [π_1, π_1]`), cutting out the
first integral homology $H_1(\Sigma_r(K); \mathbb{Z})$ of the `r`-fold cyclic branched cover. -/
def cyclicDeckSpan
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (r : ℕ) :
    AddSubgroup (Additive (Group.Abelianization (commutator (K.KnotGroup x₀)))) :=
  AddSubgroup.closure
    {d | ∃ (g : K.KnotGroup x₀) (u : commutator (K.KnotGroup x₀)),
      d = Additive.ofMul (Group.Abelianization.of
            ⟨g ^ r * u.1 * (g ^ r)⁻¹,
              @Subgroup.Normal.conj_mem _ _ (commutator (K.KnotGroup x₀)) inferInstance
                u.1 u.2 (g ^ r)⟩) -
          Additive.ofMul (Group.Abelianization.of u)}

/-- Intrinsic first integral homology group $H_1(\Sigma_r(K); \mathbb{Z})$ of the `r`-fold cyclic
cover of `S³` branched along a smooth knot `K`, defined as the coinvariants of the Alexander module
$H_1(\widetilde{E}_K; \mathbb{Z}) = [\pi_K, \pi_K]^{\mathrm{ab}}$ under `r`-th power meridian
conjugations. -/
abbrev BranchedCoverFirstHomology
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (r : ℕ) : Type :=
  Additive (Group.Abelianization (commutator (K.KnotGroup x₀))) ⧸ cyclicDeckSpan K x₀ r

/-- Every smooth knot `K` with perfect commutator subgroup (`K.HasPerfectCommutatorSubgroup`, i.e.
$\Delta_K(t) = 1$) has trivial branched cover homology `BranchedCoverFirstHomology K x₀ r` for all
`r : ℕ`. -/
theorem subsingleton_branchedCoverFirstHomology_of_hasPerfectCommutatorSubgroup
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K.HasPerfectCommutatorSubgroup)
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (r : ℕ) :
    Subsingleton (BranchedCoverFirstHomology K x₀ r) := by
  have hperf : commutator (commutator (K.KnotGroup x₀)) = ⊤ :=
    ((K.hasPerfectCommutatorSubgroup_iff.mp hK) x₀).1
  have hsub_ab : Subsingleton (Group.Abelianization (commutator (K.KnotGroup x₀))) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using QuotientGroup.induction_on with | H x =>
    induction b using QuotientGroup.induction_on with | H y =>
    have hxy : x⁻¹ * y ∈ commutator (commutator (K.KnotGroup x₀)) := by
      rw [hperf]; exact Subgroup.mem_top _
    exact QuotientGroup.eq.mpr hxy
  have hsub_add : Subsingleton (Additive (Group.Abelianization (commutator (K.KnotGroup x₀)))) :=
    ⟨fun a b ↦ Additive.toMul.injective (hsub_ab.elim (Additive.toMul a) (Additive.toMul b))⟩
  exact ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
    congrArg Quotient.mk'' (hsub_add.elim x y)⟩

/-- **Base-case theorem**: for the standard unknot `TauCeti.unknot`, every `r`-fold cyclic branched
cover has trivial first homology `Subsingleton (BranchedCoverFirstHomology TauCeti.unknot x₀ r)`. -/
theorem subsingleton_branchedCoverFirstHomology_unknot
    (x₀ : ((range TauCeti.unknot)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (r : ℕ) :
    Subsingleton (BranchedCoverFirstHomology TauCeti.unknot x₀ r) :=
  subsingleton_branchedCoverFirstHomology_of_hasPerfectCommutatorSubgroup
    TauCeti.hasPerfectCommutatorSubgroup_unknot x₀ r

end CassonGordonAndBranchedCover

/-! ### 4. Twist-Knot Seifert Matrix Metabolicity and Base-Case Two-Bridge Group -/

section TwistKnotAlgebraicSliceness

/-- Every twist-knot Seifert matrix `PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k` is a
unimodular knot Seifert matrix (`det(V - Vᵀ) = 1`). -/
theorem isKnotSeifertMatrix_twistKnotSeifertMatrix (k : ℤ) :
    TauCeti.KnotTheory.IsKnotSeifertMatrix
      (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k) := by
  rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff, Matrix.det_fin_two]
  simp

/-- Evaluating the Conway-normalized Alexander polynomial of `twistKnotSeifertMatrix k` at `T = -1`
gives `4 * k + 1`. -/
theorem eval₂_neg_one_alexander_twistKnotSeifertMatrix (k : ℤ) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (TauCeti.KnotTheory.alexander (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k)) =
      4 * k + 1 := by
  rw [PaperLib.LowDimTopology.Cork.alexander_twistKnotSeifertMatrix]
  have hneg : ((-1 : ℤˣ) ^ (-1 : ℤ) : ℤˣ) = -1 := by ext; simp
  simp only [map_sub, map_add, map_mul, map_neg, eval₂_C, eval₂_T, RingHom.id_apply, zpow_one,
    hneg, Units.val_neg, Units.val_one]
  ring

/-- **Algebraic Sliceness Classification of Twist-Knot Seifert Matrices**: the genus-one twist-knot
Seifert matrix `PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k` is metabolic over `ℤ` if
and only if `k = m * (m + 1)` for some `m : ℤ` (`m = 0` gives `k = 0`, `m = 1` gives stevedore
`k = 2` with `|H| = 9`, and `m = 2` gives `k = 6` with `|H| = 25`). -/
theorem isMetabolicSeifertMatrix_twistKnotSeifertMatrix_iff (k : ℤ) :
    TauCeti.KnotTheory.IsMetabolicSeifertMatrix
        (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k) ↔
      ∃ m : ℤ, k = m * (m + 1) := by
  constructor
  · intro hmet
    have hunit : IsUnit (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k -
        (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix k)ᵀ).det :=
      (TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp
        (isKnotSeifertMatrix_twistKnotSeifertMatrix k)
    obtain ⟨m, hm⟩ := hmet.exists_eval₂_neg_one_alexander_eq_odd_sq hunit
    rw [eval₂_neg_one_alexander_twistKnotSeifertMatrix] at hm
    refine ⟨m, ?_⟩
    linarith [show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]
  · rintro ⟨m, rfl⟩
    let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
      { toFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
        invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
      Matrix.fromBlocks (Matrix.of ![![(-m : ℤ)]]) (Matrix.of ![![(1 : ℤ)]])
        (Matrix.of ![![(1 : ℤ)]]) (Matrix.of ![![(0 : ℤ)]])
    have hP : IsUnit P.det := by
      have hd : P.det = -1 := by
        let e2 : Fin 2 ≃ Fin 1 ⊕ Fin 1 := e
        rw [← Matrix.det_submatrix_equiv_self e2 P, Matrix.det_fin_two]
        simp [P, e2, e]
      rw [hd]
      exact isUnit_one.neg
    refine ⟨1, e, P, hP, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp [P, e, Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type]
    ring

/-- **Base-case two-bridge unknot group isomorphism (`k = 0`)**: at `k = 0`,
`KnotTheory.TwoBridge.TwoBridgeGroup 1 1` is canonically isomorphic to `Multiplicative ℤ`. -/
def twoBridgeGroupOneOneEquivMultiplicativeInt :
    KnotTheory.TwoBridge.TwoBridgeGroup 1 1 ≃* Multiplicative ℤ := by
  have hrel1 :
      FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ℤ)]
          (KnotTheory.TwoBridge.schubertWord 1 1) * Multiplicative.ofAdd (1 : ℤ) =
        Multiplicative.ofAdd (1 : ℤ) *
          FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ℤ)]
            (KnotTheory.TwoBridge.schubertWord 1 1) := by
    rw [KnotTheory.TwoBridge.schubertWord_def]
    simp
  let toInt : KnotTheory.TwoBridge.TwoBridgeGroup 1 1 →* Multiplicative ℤ :=
    KnotTheory.TwoBridge.lift (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (1 : ℤ)) hrel1
  let ofInt : Multiplicative ℤ →* KnotTheory.TwoBridge.TwoBridgeGroup 1 1 :=
    zpowersHom (KnotTheory.TwoBridge.TwoBridgeGroup 1 1) (KnotTheory.TwoBridge.genA 1 1)
  have hab : KnotTheory.TwoBridge.genA 1 1 = KnotTheory.TwoBridge.genB 1 1 := by
    have hr := KnotTheory.TwoBridge.rel_eq 1 1
    rw [KnotTheory.TwoBridge.schubertWord_def] at hr
    simpa using hr
  have hcomp : ofInt.comp toInt = MonoidHom.id _ := by
    refine KnotTheory.TwoBridge.hom_ext ?_ ?_
    · simp [toInt, ofInt, zpowersHom_apply]
    · simp [toInt, ofInt, zpowersHom_apply, hab]
  exact
    { toFun := toInt
      invFun := ofInt
      left_inv := fun x ↦ DFunLike.congr_fun hcomp x
      right_inv := fun z ↦ by
        change toInt (KnotTheory.TwoBridge.genA 1 1 ^ Multiplicative.toAdd z) = z
        rw [map_zpow, KnotTheory.TwoBridge.lift_genA]
        apply Multiplicative.toAdd.injective
        simp
      map_mul' := map_mul toInt }

end TwistKnotAlgebraicSliceness

/-! ### 5. Casson–Gordon Published Pillar, Corollaries, and Non-Degenerate Witnesses -/

section MegatheoremsAndCorollaries

/-- **Casson–Gordon Metabelian Twist-Knot Slice Obstruction Pillar** (A. J. Casson and
C. McA. Gordon, *On a slice knot in dimension three*, Proc. Sympos. Pure Math. 32 (1978), 39–53,
Theorem 3; *Cobordism of classical knots*, Progress in Math. 62, Birkhäuser, 1986, 181–199,
Theorem 2; C. McA. Gordon and J. Luecke, *Knots are determined by their complements*, J. Amer.
Math. Soc. 2 (1989), 371–415): if a smooth knot `K : S¹ → S³` is topologically locally flat slice
and its knot group `K.KnotGroup x₀` is isomorphic to the `k`-twist two-bridge knot group
`TwoBridgeGroup (2 * k + 1) (4 * k + 1)`, then `k = 0` (unknot) or `k = 2` (stevedore knot `6₁`),
all higher algebraically slice twist knots `k = m(m + 1)` (`m ≥ 2`, beginning at `k = 6`, with
`4k + 1 = d²` for odd `d = 2m + 1`, prime or composite) being obstructed by the Casson–Gordon
signature defect on prime-power-order characters vanishing on a metabolizer of
`H₁(Σ₂(T_k)) ≅ ℤ/(4k + 1)ℤ`. -/
public megatheorem casson_gordon_slice_obstruction
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (k : ℕ)
    (hSlice : TauCeti.IsTopologicallySlice K)
    (hGrp : Nonempty
      (K.KnotGroup x₀ ≃* KnotTheory.TwoBridge.TwoBridgeGroup (2 * k + 1) (4 * k + 1))) :
    k = 0 ∨ k = 2

/-- No smooth knot `K : S¹ → S³` whose knot group is isomorphic to the `k`-twist two-bridge group
`TwoBridgeGroup (2 * k + 1) (4 * k + 1)` with `k ≠ 0` and `k ≠ 2` is topologically locally flat
slice. -/
@[megatheorem_corollary]
theorem not_isTopologicallySlice_of_twistKnotGroup
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2)
    (hGrp : Nonempty (K.KnotGroup x₀ ≃*
      KnotTheory.TwoBridge.TwoBridgeGroup (2 * k + 1) (4 * k + 1))) :
    ¬ TauCeti.IsTopologicallySlice K := by
  intro hSlice
  rcases casson_gordon_slice_obstruction K x₀ k hSlice hGrp with rfl | rfl
  · exact hk0 rfl
  · exact hk2 rfl

/-- No smooth knot `K : S¹ → S³` with `k`-twist two-bridge group (`k ≠ 0`, `k ≠ 2`) is smoothly
slice. -/
@[megatheorem_corollary]
theorem not_isSmoothlySlice_of_twistKnotGroup
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2)
    (hGrp : Nonempty (K.KnotGroup x₀ ≃*
      KnotTheory.TwoBridge.TwoBridgeGroup (2 * k + 1) (4 * k + 1))) :
    ¬ TauCeti.IsSmoothlySlice K :=
  fun hSm ↦ not_isTopologicallySlice_of_twistKnotGroup x₀ hk0 hk2 hGrp hSm.isTopologicallySlice

/-- **Non-Degenerate Algebraically Slice Twist-Knot Obstruction Witness (`m = 2`, `k = 6`,
`|H₁(Σ₂)| = 25 = 5²`)**:
1. For `m = 2` (`k = 6`), `twistKnotSeifertMatrix 6` is metabolic (hence algebraically slice) with
   `Δ(-1) = 25 = 5²`;
2. On `ZMod 25 = ZMod (5 ^ 2)`, every non-singular linking form `zmodLinkingForm 25 u` has unique
   metabolizer `zmodPrimeSqSubgroup 5 = 5ℤ / 25ℤ`, and every non-trivial character vanishing on
   `5ℤ / 25ℤ` has exact prime order `5`;
3. Every smooth knot `K : S¹ → S³` with `6`-twist knot group `TwoBridgeGroup 13 25` is obstructed
   from topological (and hence smooth) sliceness by Casson–Gordon. -/
@[megatheorem_corollary]
private theorem casson_gordon_twist_knot_witness (u : (ZMod (5 ^ 2))ˣ) :
    TauCeti.KnotTheory.IsMetabolicSeifertMatrix
        (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix 6) ∧
      eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (TauCeti.KnotTheory.alexander
            (PaperLib.LowDimTopology.Cork.twistKnotSeifertMatrix 6)) = 25 ∧
      (∀ A : AddSubgroup (ZMod (5 ^ 2)),
        (zmodLinkingForm (5 ^ 2) u).IsMetabolizer A ↔ A = zmodPrimeSqSubgroup 5) ∧
      (∀ χ : TorsionCharacterGroup (ZMod (5 ^ 2)), χ ≠ 0 →
        (∀ a ∈ zmodPrimeSqSubgroup 5, χ a = 0) → addOrderOf χ = 5) ∧
      (∀ (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))),
        Nonempty (K.KnotGroup x₀ ≃* KnotTheory.TwoBridge.TwoBridgeGroup 13 25) →
          ¬ TauCeti.IsTopologicallySlice K ∧ ¬ TauCeti.IsSmoothlySlice K) := by
  have hp5 : Nat.Prime 5 := by decide
  refine ⟨(isMetabolicSeifertMatrix_twistKnotSeifertMatrix_iff 6).mpr ⟨2, by norm_num⟩,
    by rw [eval₂_neg_one_alexander_twistKnotSeifertMatrix]; norm_num,
    fun A ↦ isMetabolizer_iff_eq_zmodPrimeSqSubgroup hp5 u A,
    fun χ hχ hvan ↦ addOrderOf_eq_prime_of_vanish_zmodPrimeSqSubgroup hp5 hχ hvan,
    fun K x₀ hGrp ↦ ⟨not_isTopologicallySlice_of_twistKnotGroup (k := 6) x₀
        (by decide) (by decide) hGrp,
      not_isSmoothlySlice_of_twistKnotGroup (k := 6) x₀ (by decide) (by decide) hGrp⟩⟩

end MegatheoremsAndCorollaries

end PaperLib.KnotTheory.Slice
