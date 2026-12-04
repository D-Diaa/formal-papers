module

public import PaperLib.Order.Ortholattice.Basic
public import PaperLib.Order.Lattice.Orthoposet.Constructions
import Mathlib.Order.BooleanSubalgebra

/-!
# Strong Orthoposets and Boolean Subalgebras of Orthoposets

This module extends `PaperLib.Order.Lattice.Orthoposet.Basic`,
`PaperLib.Order.Lattice.Orthoposet.Constructions`, and `PaperLib.Order.Ortholattice.Basic` with:

1. **Strong orthoposets (`PaperLib.Orthoposet.StrongOrthoposet`)**: orthoposets in which every pair
   of orthogonal elements admits a least upper bound
   (`PaperLib.Orthoposet.StrongOrthoposet.orthJoin`) and every pair of elements with orthogonal
   complements admits a greatest lower bound (`PaperLib.Orthoposet.StrongOrthoposet.orthMeet`),
   together with canonical instances from `OrthomodularPoset` and `Ortholattice`, a minimal De
   Morgan constructor `PaperLib.Orthoposet.ofIsLUBCompl`, `Prop` mixins
   `PaperLib.Orthoposet.IsOrthomodularPoset` and `PaperLib.Ortholattice.IsOrthomodularLattice`, and
   bundled morphisms `PaperLib.Orthoposet.StrongOrthoposetHom` (with canonical forgetful coercions
   from `PaperLib.OrthoposetHom` on orthomodular posets and from `OrtholatticeHom`, plus the
   minimal three-axiom constructor
   `PaperLib.Orthoposet.StrongOrthoposetHom.ofMapComplOrthogonal`).
2. **Boolean subalgebras of orthoposets (`PaperLib.Orthoposet.BooleanSubalgebra`)**: subsets
   `B : Set α` of an orthoposet containing `⊥` and `⊤`, closed under orthocomplementation and
   existing binary joins and meets in `α`, and forming a `BooleanAlgebra` under the inherited
   operations, together with `PaperLib.Orthoposet.IsBooleanSubalgebra` and canonical subtype
   `BooleanAlgebra` API.
3. **Eight-element Boolean subalgebra theorem and orthomodular characterization**:
   `PaperLib.Orthoposet.exists_booleanSubalgebra_card_le_eight_iff` characterizing when `x ≤ y`
   belong to a common Boolean subalgebra (equivalently one of cardinality at most `8`, or
   `y = x ⊔ (xᶜ ⊓ y)` and `xᶜ = yᶜ ⊔ (xᶜ ⊓ y)`), and
   `PaperLib.Orthoposet.isOrthomodularPoset_iff_forall_le_exists_booleanSubalgebra` characterizing
   orthomodular posets as orthoposets whose partial order is the union of the orderings of their
   Boolean subalgebras.

## Main definitions

- `PaperLib.Orthoposet.ofIsLUBCompl`: De Morgan constructor for an `Orthoposet`.
- `PaperLib.Orthoposet.IsOrthomodularPoset`, `PaperLib.Ortholattice.IsOrthomodularLattice`:
  `Prop` mixins for orthomodularity on orthoposets and ortholattices.
- `PaperLib.Orthoposet.StrongOrthoposet`, `PaperLib.Orthoposet.StrongOrthoposet.orthJoin`,
  `PaperLib.Orthoposet.StrongOrthoposet.orthMeet`,
  `PaperLib.OrthomodularPoset.toStrongOrthoposet`, `PaperLib.Ortholattice.toStrongOrthoposet`:
  strong orthoposets, binary orthogonal joins/meets, and canonical instances.
- `PaperLib.Orthoposet.StrongOrthoposetHom`,
  `PaperLib.Orthoposet.StrongOrthoposetHom.ofMapComplOrthogonal`,
  `PaperLib.OrthoposetHom.toStrongOrthoposetHom`,
  `PaperLib.OrtholatticeHom.toStrongOrthoposetHom`: bundled strong orthoposet morphisms and
  forgetful coercions.
- `PaperLib.Orthoposet.IsBooleanSubalgebra`, `PaperLib.Orthoposet.BooleanSubalgebra`,
  `PaperLib.Orthoposet.BooleanSubalgebra.instBooleanAlgebraCoe`,
  `PaperLib.Orthoposet.BooleanSubalgebra.bot`, `PaperLib.Orthoposet.BooleanSubalgebra.ofThreeAtoms`,
  `PaperLib.Orthoposet.BooleanSubalgebra.ofElem`,
  `PaperLib.Orthoposet.BooleanSubalgebra.ofOrtholattice`,
  `PaperLib.Orthoposet.BooleanSubalgebra.map`, `PaperLib.Orthoposet.BooleanSubalgebra.comap`:
  Boolean subalgebras of orthoposets and their canonical `BooleanAlgebra` structure.

## Main results

- `PaperLib.Orthoposet.isOrthomodularPoset_iff_nonempty_orthomodularPoset`,
  `PaperLib.Ortholattice.isOrthomodularLattice_iff_isOrthomodularPoset`,
  `PaperLib.Orthoposet.isOrthomodularPoset_iff_exists_isLUB_compl_eq`: equivalences between
  orthomodularity mixins and bundled orthomodular structures.
- `PaperLib.Orthoposet.BooleanSubalgebra.isBooleanSubalgebra_iff_nonempty_booleanAlgebra`:
  intrinsic characterization of Boolean subalgebras via inherited `BooleanAlgebra` structures.
- `PaperLib.Orthoposet.exists_booleanSubalgebra_card_le_eight_iff`,
  `PaperLib.Orthoposet.exists_booleanSubalgebra_finite_ncard_le_eight`,
  `PaperLib.Orthoposet.iUnion_booleanSubalgebra_eq_univ`: eight-element Boolean subalgebra
  generation and covering of every orthoposet by its Boolean subalgebras.
- `PaperLib.Orthoposet.isOrthomodularPoset_iff_forall_le_exists_booleanSubalgebra`,
  `PaperLib.Orthoposet.isOrthomodularPoset_iff_order_eq_iUnion_booleanSubalgebra`:
  characterization of orthomodular posets as orthoposets whose order is the union of the orderings
  of their Boolean subalgebras.

## References

- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*,
  Kluwer Academic Publishers, 1991.
- G. Kalmbach, *Orthomodular Lattices*, 1984, `doi:10.1016/s0304-0208(08)73817-9`.
- L. Beran, *Orthomodular Lattices: Algebraic Approach*, 1985,
  `doi:10.1007/978-94-009-5215-7`.
-/

public section

namespace PaperLib

open Orthoposet

namespace Orthoposet

/-- Constructs an `Orthoposet` from a bounded partial order with an involutive, order-reversing
operation `ᶜ` satisfying `IsLUB {x, xᶜ} ⊤`, deriving `IsGLB {x, xᶜ} ⊥` via De Morgan duality. -/
@[implicit_reducible, expose]
def ofIsLUBCompl {α : Type*} [PartialOrder α] [BoundedOrder α] [Compl α]
    (hcompl : ∀ x : α, xᶜᶜ = x) (hanti : ∀ {x y : α}, x ≤ y → yᶜ ≤ xᶜ)
    (hlub : ∀ x : α, IsLUB {x, xᶜ} ⊤) : Orthoposet α where
  compl_compl := hcompl
  compl_anti := hanti
  isLUB_compl := hlub
  isGLB_compl x := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro u (hux | huxc)
      · rw [hux]; exact bot_le
      · rw [Set.mem_singleton_iff.mp huxc]; exact bot_le
    · have hbx : b ≤ x := hb (Set.mem_insert x {xᶜ})
      have hbxc : b ≤ xᶜ := hb (Set.mem_insert_of_mem x rfl)
      have hub : (⊤ : α) ≤ bᶜ := (hlub x).2 (by
        rintro u (hux | huxc)
        · rw [hux]; exact hcompl x ▸ hanti hbxc
        · rw [Set.mem_singleton_iff.mp huxc]; exact hanti hbx)
      have hbc : bᶜ = ⊤ := top_le_iff.mp hub
      have htop_compl : (⊤ : α)ᶜ = ⊥ :=
        le_bot_iff.mp (hcompl ⊥ ▸ hanti (le_top : (⊥ : α)ᶜ ≤ ⊤))
      rw [← hcompl b, hbc, htop_compl]

/-- A `Prop` mixin asserting that an orthoposet `(α, ≤, ⊥, ⊤, ᶜ)` is an orthomodular poset:
every orthogonal pair admits a least upper bound, and every comparison `x ≤ y` admits an orthogonal
relative difference `d` with `Orthogonal x d` and `IsLUB {x, d} y`. -/
class IsOrthomodularPoset (α : Type*) [Orthoposet α] : Prop where
  /-- Every orthogonal pair `{x, y}` in an orthomodular poset admits a least upper bound. -/
  exists_isLUB_of_orthogonal : ∀ {x y : α}, Orthogonal x y → ∃ z : α, IsLUB {x, y} z
  /-- Orthomodular law: if `x ≤ y`, there exists `d` orthogonal to `x` with `IsLUB {x, d} y`. -/
  orthomodular_exists : ∀ {x y : α}, x ≤ y → ∃ d : α, Orthogonal x d ∧ IsLUB {x, d} y

/-- Upgrades an `[Orthoposet α]` satisfying `[PaperLib.Orthoposet.IsOrthomodularPoset α]` to a
bundled `OrthomodularPoset α` sharing the exact underlying `Orthoposet` structure. -/
@[instance_reducible, expose]
def toOrthomodularPoset (α : Type*) [Orthoposet α] [IsOrthomodularPoset α] :
    OrthomodularPoset α :=
  OrthomodularPoset.ofOrthogonalExists
    IsOrthomodularPoset.exists_isLUB_of_orthogonal
    IsOrthomodularPoset.orthomodular_exists

/-- An orthoposet satisfies `PaperLib.Orthoposet.IsOrthomodularPoset α` if and only if it admits a
bundled `OrthomodularPoset α` structure extending its exact `Orthoposet` structure. -/
theorem isOrthomodularPoset_iff_nonempty_orthomodularPoset {α : Type*}
    [inst : Orthoposet α] :
    IsOrthomodularPoset α ↔
      Nonempty { homp : OrthomodularPoset α // homp.toOrthoposet = inst } := by
  constructor
  · intro h
    exact ⟨⟨OrthomodularPoset.ofOrthogonalExists
      h.exists_isLUB_of_orthogonal h.orthomodular_exists, rfl⟩⟩
  · rintro ⟨op, heq⟩
    have h1 : ∀ {x y : α}, Orthogonal x y → ∃ z : α, IsLUB {x, y} z := by
      intro x y hxy
      have hxy' : @Orthogonal α op.toOrthoposet x y := by rw [heq]; exact hxy
      obtain ⟨z, hz⟩ := @OrthomodularPoset.exists_isLUB_of_orthogonal α op x y hxy'
      exact ⟨z, by rw [← heq]; exact hz⟩
    have h2 : ∀ {x y : α}, x ≤ y → ∃ d : α, Orthogonal x d ∧ IsLUB {x, d} y := by
      intro x y hxy
      have hxy' : @LE.le α op.toOrthoposet.toPreorder.toLE x y := by rw [heq]; exact hxy
      obtain ⟨d, had, hlub⟩ := @OrthomodularPoset.orthomodular_exists α op x y hxy'
      exact ⟨d, by rw [← heq]; exact had, by rw [← heq]; exact hlub⟩
    exact ⟨h1, h2⟩

end Orthoposet

/-- Every bundled `OrthomodularPoset` satisfies `PaperLib.Orthoposet.IsOrthomodularPoset`. -/
instance (priority := 100) OrthomodularPoset.toIsOrthomodularPoset {α : Type*}
    [OrthomodularPoset α] : Orthoposet.IsOrthomodularPoset α where
  exists_isLUB_of_orthogonal := OrthomodularPoset.exists_isLUB_of_orthogonal
  orthomodular_exists := OrthomodularPoset.orthomodular_exists

namespace Ortholattice

/-- A `Prop` mixin asserting that an ortholattice `(L, ≤, ⊔, ⊓, ⊥, ⊤, ᶜ)` satisfies Husimi's
orthomodular law `x ≤ y → y = x ⊔ (y ⊓ xᶜ)`. -/
class IsOrthomodularLattice (L : Type*) [_root_.Ortholattice L] : Prop where
  /-- Husimi's orthomodular law for ortholattices. -/
  orthomodular : ∀ {x y : L}, x ≤ y → y = x ⊔ (y ⊓ xᶜ)

/-- Upgrades an `[Ortholattice L]` satisfying `[PaperLib.Ortholattice.IsOrthomodularLattice L]` to
a `ComplOrthomodularLattice L` sharing the exact underlying `Ortholattice` structure. -/
@[instance_reducible, expose]
def toComplOrthomodularLattice (L : Type*) [_root_.Ortholattice L]
    [IsOrthomodularLattice L] : ComplOrthomodularLattice L where
  orthomodular := IsOrthomodularLattice.orthomodular

/-- An ortholattice satisfies `PaperLib.Ortholattice.IsOrthomodularLattice L` if and only if its
underlying orthoposet satisfies `PaperLib.Orthoposet.IsOrthomodularPoset L`. -/
theorem isOrthomodularLattice_iff_isOrthomodularPoset (L : Type*) [_root_.Ortholattice L] :
    IsOrthomodularLattice L ↔ Orthoposet.IsOrthomodularPoset L := by
  rw [Orthoposet.isOrthomodularPoset_iff_nonempty_orthomodularPoset]
  constructor
  · rintro ⟨hom⟩
    exact ⟨⟨@OrthomodularPoset.ofOrthogonalExists L PaperLib.Ortholattice.toOrthoposet
      (fun _ ↦ ⟨_, isLUB_pair⟩) (fun {x y} h ↦
        ⟨y ⊓ xᶜ, le_compl_iff_le_compl.mpr inf_le_right, by
          nth_rw 2 [hom h]
          exact isLUB_pair⟩), rfl⟩⟩
  · rintro ⟨homp, heq⟩
    refine ⟨fun {x y} hxy ↦ ?_⟩
    refine (Ortholattice.orthomodular_iff_orthomodular_exists.mpr ?_) hxy
    intro a b hab
    obtain ⟨d, had, hlub⟩ := @OrthomodularPoset.orthomodular_exists L homp a b (heq.symm ▸ hab)
    exact ⟨d, heq ▸ had, heq ▸ hlub⟩

end Ortholattice

/-- Every `ComplOrthomodularLattice` satisfies `PaperLib.Ortholattice.IsOrthomodularLattice`. -/
instance (priority := 100) ComplOrthomodularLattice.toIsOrthomodularLattice {L : Type*}
    [ComplOrthomodularLattice L] : Ortholattice.IsOrthomodularLattice L where
  orthomodular := ComplOrthomodularLattice.orthomodular

namespace Orthoposet

/-- A strong orthoposet is an orthoposet in which any two orthogonal elements admit a least upper
bound. -/
class StrongOrthoposet (α : Type*) extends Orthoposet α where
  /-- Every pair of orthogonal elements in a strong orthoposet admits a least upper bound. -/
  exists_isLUB_of_orthogonal {x y : α} : Orthogonal x y → ∃ z : α, IsLUB {x, y} z

end Orthoposet

/-- Every orthomodular poset is canonically a strong orthoposet. -/
instance (priority := 100) OrthomodularPoset.toStrongOrthoposet {α : Type*}
    [OrthomodularPoset α] : Orthoposet.StrongOrthoposet α where
  exists_isLUB_of_orthogonal := OrthomodularPoset.exists_isLUB_of_orthogonal

/-- Every ortholattice is canonically a strong orthoposet, extending `Ortholattice.toOrthoposet`
without typeclass diamonds. -/
instance (priority := 90) Ortholattice.toStrongOrthoposet {L : Type*} [_root_.Ortholattice L] :
    Orthoposet.StrongOrthoposet L where
  toOrthoposet := PaperLib.Ortholattice.toOrthoposet
  exists_isLUB_of_orthogonal _ := ⟨_, isLUB_pair⟩

namespace Orthoposet

namespace StrongOrthoposet

variable {α : Type*} [StrongOrthoposet α]

/-- The least upper bound of an orthogonal pair `h : Orthogonal x y` in a strong orthoposet. -/
noncomputable def orthJoin {x y : α} (h : Orthogonal x y) : α :=
  (exists_isLUB_of_orthogonal h).choose

/-- Definitional unfolding of `StrongOrthoposet.orthJoin`. -/
lemma orthJoin_def {x y : α} (h : Orthogonal x y) :
    orthJoin h = (exists_isLUB_of_orthogonal h).choose := by rfl

/-- `StrongOrthoposet.orthJoin h` is the least upper bound of `{x, y}`. -/
theorem isLUB_orthJoin {x y : α} (h : Orthogonal x y) : IsLUB {x, y} (orthJoin h) :=
  (exists_isLUB_of_orthogonal h).choose_spec

/-- The left summand lies below `orthJoin h`. -/
theorem le_orthJoin_left {x y : α} (h : Orthogonal x y) : x ≤ orthJoin h :=
  (isLUB_orthJoin h).1 (Set.mem_insert x {y})

/-- The right summand lies below `orthJoin h`. -/
theorem le_orthJoin_right {x y : α} (h : Orthogonal x y) : y ≤ orthJoin h :=
  (isLUB_orthJoin h).1 (Set.mem_insert_of_mem x rfl)

/-- Universal upper-bound property of `StrongOrthoposet.orthJoin`. -/
theorem orthJoin_le {x y z : α} (h : Orthogonal x y) (hx : x ≤ z) (hy : y ≤ z) :
    orthJoin h ≤ z :=
  (isLUB_orthJoin h).2 (by
    rintro u (hux | huy)
    · exact hux ▸ hx
    · exact Set.mem_singleton_iff.mp huy ▸ hy)

/-- Characterization of upper bounds of `StrongOrthoposet.orthJoin h`. -/
@[simp, grind =] theorem orthJoin_le_iff {x y z : α} (h : Orthogonal x y) :
    orthJoin h ≤ z ↔ x ≤ z ∧ y ≤ z :=
  ⟨fun hz ↦ ⟨(le_orthJoin_left h).trans hz, (le_orthJoin_right h).trans hz⟩,
    fun ⟨hx, hy⟩ ↦ orthJoin_le h hx hy⟩

/-- Any least upper bound of `{x, y}` equals `StrongOrthoposet.orthJoin h`. -/
theorem eq_orthJoin_of_isLUB {x y z : α} (h : Orthogonal x y) (hz : IsLUB {x, y} z) :
    z = orthJoin h :=
  hz.unique (isLUB_orthJoin h)

/-- Commutativity of `StrongOrthoposet.orthJoin`. -/
theorem orthJoin_comm {x y : α} (h : Orthogonal x y) : orthJoin h = orthJoin h.symm :=
  (isLUB_orthJoin h).unique (Set.pair_comm x y ▸ isLUB_orthJoin h.symm)

/-- In a strong orthoposet, any two elements with orthogonal complements admit a greatest lower
bound. -/
theorem exists_isGLB_of_compl_orthogonal {x y : α} (h : Orthogonal xᶜ yᶜ) :
    ∃ z : α, IsGLB {x, y} z := by
  refine ⟨(orthJoin h)ᶜ, ?_⟩
  have hlub : IsLUB {xᶜ, yᶜ} (orthJoin h)ᶜᶜ := by
    rw [Orthoposet.compl_compl]
    exact isLUB_orthJoin h
  have hglb := (isGLB_pair_compl_iff_isLUB (x := xᶜ) (y := yᶜ) (z := (orthJoin h)ᶜ)).mpr hlub
  simpa only [Orthoposet.compl_compl] using hglb

/-- The greatest lower bound of `{x, y}` when `xᶜ` and `yᶜ` are orthogonal. -/
noncomputable def orthMeet {x y : α} (h : Orthogonal xᶜ yᶜ) : α :=
  (orthJoin h)ᶜ

/-- Definitional unfolding of `StrongOrthoposet.orthMeet`. -/
lemma orthMeet_def {x y : α} (h : Orthogonal xᶜ yᶜ) :
    orthMeet h = (orthJoin h)ᶜ := by rfl

/-- `StrongOrthoposet.orthMeet h` is the greatest lower bound of `{x, y}`. -/
theorem isGLB_orthMeet {x y : α} (h : Orthogonal xᶜ yᶜ) : IsGLB {x, y} (orthMeet h) := by
  rw [orthMeet_def]
  have hlub : IsLUB {xᶜ, yᶜ} (orthJoin h)ᶜᶜ := by
    rw [Orthoposet.compl_compl]
    exact isLUB_orthJoin h
  have hglb := (isGLB_pair_compl_iff_isLUB (x := xᶜ) (y := yᶜ) (z := (orthJoin h)ᶜ)).mpr hlub
  simpa only [Orthoposet.compl_compl] using hglb

/-- `StrongOrthoposet.orthMeet h` lies below the left argument. -/
theorem orthMeet_le_left {x y : α} (h : Orthogonal xᶜ yᶜ) : orthMeet h ≤ x :=
  (isGLB_orthMeet h).1 (Set.mem_insert x {y})

/-- `StrongOrthoposet.orthMeet h` lies below the right argument. -/
theorem orthMeet_le_right {x y : α} (h : Orthogonal xᶜ yᶜ) : orthMeet h ≤ y :=
  (isGLB_orthMeet h).1 (Set.mem_insert_of_mem x rfl)

/-- Characterization of lower bounds of `StrongOrthoposet.orthMeet h`. -/
@[simp, grind =] theorem le_orthMeet_iff {x y z : α} (h : Orthogonal xᶜ yᶜ) :
    z ≤ orthMeet h ↔ z ≤ x ∧ z ≤ y :=
  ⟨fun hz ↦ ⟨hz.trans (orthMeet_le_left h), hz.trans (orthMeet_le_right h)⟩,
    fun ⟨hx, hy⟩ ↦ (isGLB_orthMeet h).2 (by
      rintro u (hux | huy)
      · exact hux ▸ hx
      · exact Set.mem_singleton_iff.mp huy ▸ hy)⟩

end StrongOrthoposet

/-- A strong orthoposet is an orthomodular poset if and only if for every `x ≤ y`, the meet
`xᶜ ⊓ y` exists and `x ⊔ (xᶜ ⊓ y) = y`. -/
theorem isOrthomodularPoset_iff_exists_isLUB_compl_eq {α : Type*} [StrongOrthoposet α] :
    IsOrthomodularPoset α ↔
      ∀ {x y : α}, x ≤ y → ∃ m : α, IsGLB {xᶜ, y} m ∧ IsLUB {x, m} y := by
  constructor
  · intro homp x y hxy
    let _ := Orthoposet.toOrthomodularPoset α
    refine ⟨OrthomodularPoset.orthDiff hxy, ?_, OrthomodularPoset.isLUB_orthDiff hxy⟩
    rw [Set.pair_comm]
    exact OrthomodularPoset.isGLB_orthDiff hxy
  · intro h
    refine ⟨StrongOrthoposet.exists_isLUB_of_orthogonal, fun {x y} hxy ↦ ?_⟩
    obtain ⟨m, hm_glb, hm_lub⟩ := h hxy
    exact ⟨m, (orthogonal_iff x m).mpr
        (le_compl_iff_le_compl.mp (hm_glb.1 (Set.mem_insert xᶜ {y}))),
      hm_lub⟩

/-- A bundled morphism of strong orthoposets: an order-preserving map commuting with
orthocomplementation and preserving least upper bounds of orthogonal pairs. -/
structure StrongOrthoposetHom (α β : Type*) [StrongOrthoposet α] [StrongOrthoposet β]
    extends OrthoposetHom α β where
  /-- A strong orthoposet morphism is order-preserving. -/
  monotone' : Monotone toFun

namespace StrongOrthoposetHom

section Basic

variable {α β γ : Type*} [StrongOrthoposet α] [StrongOrthoposet β] [StrongOrthoposet γ]

/-- `FunLike` coercion from `StrongOrthoposetHom α β` to functions `α → β`. -/
instance instFunLike : FunLike (StrongOrthoposetHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for strong orthoposet morphisms. -/
@[ext] theorem ext {f g : StrongOrthoposetHom α β} (h : ∀ x : α, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Constructs a `StrongOrthoposetHom` from monotonicity, preservation of orthocomplementation,
and preservation of binary orthogonal joins, deriving `f ⊤ = ⊤` from `⊥ ⊥ ⊥ᶜ` and
`IsLUB {⊥, ⊥ᶜ} ⊤`. -/
def ofMapComplOrthogonal (f : α → β) (hmono : Monotone f)
    (hcompl : ∀ x : α, f xᶜ = (f x)ᶜ)
    (horth : ∀ {x y z : α}, Orthogonal x y → IsLUB {x, y} z → IsLUB {f x, f y} (f z)) :
    StrongOrthoposetHom α β where
  toFun := f
  map_top' := by
    have hbot_orth : Orthogonal (⊥ : α) (⊥ : α)ᶜ :=
      Orthoposet.orthogonal_self_compl ⊥
    have hlub : IsLUB {f ⊥, (f ⊥)ᶜ} (f ⊤) := by
      simpa only [hcompl] using horth hbot_orth (Orthoposet.isLUB_compl (⊥ : α))
    exact hlub.unique (Orthoposet.isLUB_compl (f ⊥))
  map_compl' := hcompl
  map_orthogonal_isLUB' := horth
  monotone' := hmono

/-- Pointwise evaluation of `StrongOrthoposetHom.ofMapComplOrthogonal`. -/
@[simp, grind =] theorem ofMapComplOrthogonal_apply (f : α → β) (hmono : Monotone f)
    (hcompl : ∀ x : α, f xᶜ = (f x)ᶜ)
    (horth : ∀ {x y z : α}, Orthogonal x y → IsLUB {x, y} z → IsLUB {f x, f y} (f z))
    (x : α) :
    ofMapComplOrthogonal f hmono hcompl horth x = f x := by rfl

/-- Coercion to the underlying `OrthoposetHom` agrees pointwise. -/
@[simp, grind =] theorem coe_toOrthoposetHom (f : StrongOrthoposetHom α β) (x : α) :
    f.toOrthoposetHom x = f x := by rfl

/-- Every strong orthoposet morphism is monotone. -/
theorem mono (f : StrongOrthoposetHom α β) : Monotone f := f.monotone'

/-- Every strong orthoposet morphism maps `⊤` to `⊤`. -/
@[simp, grind =] theorem map_top (f : StrongOrthoposetHom α β) : f ⊤ = ⊤ :=
  f.toOrthoposetHom.map_top

/-- Every strong orthoposet morphism maps `⊥` to `⊥`. -/
@[simp, grind =] theorem map_bot (f : StrongOrthoposetHom α β) : f ⊥ = ⊥ :=
  f.toOrthoposetHom.map_bot

/-- Every strong orthoposet morphism commutes with orthocomplementation. -/
@[simp, grind =] theorem map_compl (f : StrongOrthoposetHom α β) (x : α) : f xᶜ = (f x)ᶜ :=
  f.toOrthoposetHom.map_compl x

/-- Every strong orthoposet morphism preserves least upper bounds of orthogonal pairs. -/
theorem map_orthogonal_isLUB (f : StrongOrthoposetHom α β) {x y z : α}
    (hxy : Orthogonal x y) (hz : IsLUB {x, y} z) : IsLUB {f x, f y} (f z) :=
  f.toOrthoposetHom.map_orthogonal_isLUB hxy hz

/-- Every strong orthoposet morphism preserves orthogonality. -/
theorem map_orthogonal (f : StrongOrthoposetHom α β) {x y : α}
    (hxy : Orthogonal x y) : Orthogonal (f x) (f y) := by
  rw [Orthoposet.orthogonal_iff, ← f.map_compl]
  exact f.mono hxy

/-- Every strong orthoposet morphism preserves `StrongOrthoposet.orthJoin`. -/
theorem map_orthJoin (f : StrongOrthoposetHom α β) {x y : α}
    (hxy : Orthogonal x y) :
    f (StrongOrthoposet.orthJoin hxy) = StrongOrthoposet.orthJoin (f.map_orthogonal hxy) :=
  (f.map_orthogonal_isLUB hxy (StrongOrthoposet.isLUB_orthJoin hxy)).unique
    (StrongOrthoposet.isLUB_orthJoin (f.map_orthogonal hxy))

variable (α) in
/-- Identity morphism on a strong orthoposet `α`. -/
protected def id : StrongOrthoposetHom α α where
  toOrthoposetHom := OrthoposetHom.id α
  monotone' x y h := by
    change OrthoposetHom.id α x ≤ OrthoposetHom.id α y
    simpa only [OrthoposetHom.id_apply] using h

/-- Pointwise evaluation of `StrongOrthoposetHom.id`. -/
@[simp, grind =] theorem id_apply (x : α) : StrongOrthoposetHom.id α x = x := by
  change OrthoposetHom.id α x = x
  simp

/-- Composition of strong orthoposet morphisms. -/
def comp (f : StrongOrthoposetHom β γ) (g : StrongOrthoposetHom α β) :
    StrongOrthoposetHom α γ where
  toOrthoposetHom := f.toOrthoposetHom.compOfMapOrthogonal g.toOrthoposetHom g.map_orthogonal
  monotone' x y h := by
    change f.toOrthoposetHom.compOfMapOrthogonal g.toOrthoposetHom g.map_orthogonal x ≤
      f.toOrthoposetHom.compOfMapOrthogonal g.toOrthoposetHom g.map_orthogonal y
    simpa only [OrthoposetHom.compOfMapOrthogonal_apply, coe_toOrthoposetHom] using
      f.mono (g.mono h)

/-- Pointwise evaluation of composed strong orthoposet morphisms. -/
@[simp, grind =] theorem comp_apply (f : StrongOrthoposetHom β γ) (g : StrongOrthoposetHom α β)
    (x : α) : (f.comp g) x = f (g x) := by
  change f.toOrthoposetHom.compOfMapOrthogonal g.toOrthoposetHom g.map_orthogonal x = f (g x)
  simp

/-- Right identity law for composition of strong orthoposet morphisms. -/
@[simp, grind =] theorem comp_id (f : StrongOrthoposetHom α β) :
    f.comp (StrongOrthoposetHom.id α) = f := by
  ext x; simp

/-- Left identity law for composition of strong orthoposet morphisms. -/
@[simp, grind =] theorem id_comp (f : StrongOrthoposetHom α β) :
    (StrongOrthoposetHom.id β).comp f = f := by
  ext x; simp

end Basic

/-- Associativity of composition of strong orthoposet morphisms. -/
theorem comp_assoc {α β γ δ : Type*} [StrongOrthoposet α] [StrongOrthoposet β]
    [StrongOrthoposet γ] [StrongOrthoposet δ]
    (f : StrongOrthoposetHom γ δ) (g : StrongOrthoposetHom β γ) (h : StrongOrthoposetHom α β) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext x; simp

end StrongOrthoposetHom

end Orthoposet

/-- Every `OrthoposetHom` out of an orthomodular poset upgrades canonically to a
`PaperLib.Orthoposet.StrongOrthoposetHom`. -/
def OrthoposetHom.toStrongOrthoposetHom {α β : Type*} [OrthomodularPoset α]
    [Orthoposet.StrongOrthoposet β] (f : OrthoposetHom α β) :
    Orthoposet.StrongOrthoposetHom α β where
  toOrthoposetHom := f
  monotone' := f.mono

/-- Pointwise evaluation of `OrthoposetHom.toStrongOrthoposetHom`. -/
@[simp, grind =] theorem OrthoposetHom.toStrongOrthoposetHom_apply {α β : Type*}
    [OrthomodularPoset α] [Orthoposet.StrongOrthoposet β] (f : OrthoposetHom α β) (x : α) :
    f.toStrongOrthoposetHom x = f x := by rfl

namespace OrtholatticeHom

section StrongOrthoposetBridge

variable {L M : Type*} [_root_.Ortholattice L] [_root_.Ortholattice M]

/-- Every ortholattice homomorphism preserves binary joins. -/
theorem map_sup (f : _root_.OrtholatticeHom L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y :=
  SupHomClass.map_sup f x y

/-- Every ortholattice homomorphism preserves binary meets. -/
theorem map_inf (f : _root_.OrtholatticeHom L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y :=
  InfHomClass.map_inf f x y

/-- Every ortholattice homomorphism preserves `⊤`. -/
theorem map_top (f : _root_.OrtholatticeHom L M) : f ⊤ = ⊤ :=
  TopHomClass.map_top f

/-- Every ortholattice homomorphism preserves `⊥`. -/
theorem map_bot (f : _root_.OrtholatticeHom L M) : f ⊥ = ⊥ :=
  BotHomClass.map_bot f

/-- Underlying `PaperLib.Orthoposet.StrongOrthoposetHom` of an ortholattice homomorphism. -/
def toStrongOrthoposetHom (f : _root_.OrtholatticeHom L M) :
    Orthoposet.StrongOrthoposetHom L M where
  toFun := f
  map_top' := map_top f
  map_compl' := f.map_compl
  map_orthogonal_isLUB' {x y z} _ hz := by
    have hz_eq : z = x ⊔ y := hz.unique isLUB_pair
    rw [hz_eq, map_sup f]
    exact isLUB_pair
  monotone' := f.mono

/-- Pointwise evaluation of `PaperLib.OrtholatticeHom.toStrongOrthoposetHom`. -/
@[simp, grind =] theorem toStrongOrthoposetHom_apply (f : _root_.OrtholatticeHom L M) (x : L) :
    toStrongOrthoposetHom f x = f x := by rfl

end StrongOrthoposetBridge

end OrtholatticeHom

namespace Orthoposet

section BooleanSubalgebra

variable {α : Type*} [Orthoposet α]

/-- Predicate asserting that a subset `B : Set α` of an orthoposet `α` is a Boolean subalgebra:
it contains `⊥` and `⊤`, is closed under orthocomplementation, is closed under existing binary joins
and meets in `α`, and satisfies distributivity of inherited meets over inherited joins. -/
def IsBooleanSubalgebra (B : Set α) : Prop :=
  ⊥ ∈ B ∧
  (∀ {x : α}, x ∈ B → xᶜ ∈ B) ∧
  (∀ {x y : α}, x ∈ B → y ∈ B → ∃ z ∈ B, IsLUB {x, y} z) ∧
  (∀ {x y : α}, x ∈ B → y ∈ B → ∃ z ∈ B, IsGLB {x, y} z) ∧
  (∀ {x y z u v w s : α}, x ∈ B → y ∈ B → z ∈ B →
    IsLUB {y, z} u → IsGLB {x, u} s → IsGLB {x, y} v → IsGLB {x, z} w → IsLUB {v, w} s)

/-- Definitional unfolding of `PaperLib.Orthoposet.IsBooleanSubalgebra`. -/
theorem isBooleanSubalgebra_def (B : Set α) :
    IsBooleanSubalgebra B = (⊥ ∈ B ∧
      (∀ {x : α}, x ∈ B → xᶜ ∈ B) ∧
      (∀ {x y : α}, x ∈ B → y ∈ B → ∃ z ∈ B, IsLUB {x, y} z) ∧
      (∀ {x y : α}, x ∈ B → y ∈ B → ∃ z ∈ B, IsGLB {x, y} z) ∧
      (∀ {x y z u v w s : α}, x ∈ B → y ∈ B → z ∈ B →
        IsLUB {y, z} u → IsGLB {x, u} s → IsGLB {x, y} v → IsGLB {x, z} w → IsLUB {v, w} s)) := by
  rfl

variable (α) in
/-- A bundled Boolean subalgebra of an orthoposet `α`: a subset of `α` containing `⊥` and `⊤`,
closed under orthocomplementation and existing binary joins and meets in `α`, and forming a
Boolean algebra under the operations inherited from `α`. -/
structure BooleanSubalgebra where
  /-- Underlying carrier set of a Boolean subalgebra of `α`. -/
  carrier : Set α
  /-- A Boolean subalgebra contains `⊥`. -/
  bot_mem' : ⊥ ∈ carrier
  /-- A Boolean subalgebra is closed under orthocomplementation. -/
  compl_mem' : ∀ {x : α}, x ∈ carrier → xᶜ ∈ carrier
  /-- Any two elements of a Boolean subalgebra admit a join in `α` belonging to the subalgebra. -/
  exists_isLUB' : ∀ {x y : α}, x ∈ carrier → y ∈ carrier → ∃ z ∈ carrier, IsLUB {x, y} z
  /-- Any two elements of a Boolean subalgebra admit a meet in `α` belonging to the subalgebra. -/
  exists_isGLB' : ∀ {x y : α}, x ∈ carrier → y ∈ carrier → ∃ z ∈ carrier, IsGLB {x, y} z
  /-- Inherited meets distribute over inherited joins. -/
  inf_sup_eq' : ∀ {x y z u v w s : α}, x ∈ carrier → y ∈ carrier → z ∈ carrier →
    IsLUB {y, z} u → IsGLB {x, u} s → IsGLB {x, y} v → IsGLB {x, z} w → IsLUB {v, w} s

namespace BooleanSubalgebra

/-- `SetLike` instance viewing a `BooleanSubalgebra α` as its underlying subset of `α`. -/
instance instSetLike : SetLike (BooleanSubalgebra α) α where
  coe B := B.carrier
  coe_injective B C h := by cases B; cases C; congr

/-- Inclusion partial order on Boolean subalgebras of `α`. -/
instance instPartialOrder : PartialOrder (BooleanSubalgebra α) := .ofSetLike (BooleanSubalgebra α)

/-- Extensionality for Boolean subalgebras of an orthoposet. -/
@[ext] theorem ext {B C : BooleanSubalgebra α} (h : ∀ x : α, x ∈ B ↔ x ∈ C) : B = C :=
  SetLike.ext h

/-- Membership in `B.carrier` agrees with membership in `B`. -/
@[simp, grind =] lemma mem_carrier {B : BooleanSubalgebra α} {x : α} : x ∈ B.carrier ↔ x ∈ B :=
  Iff.rfl

/-- Every Boolean subalgebra contains `⊥`. -/
@[simp] lemma bot_mem (B : BooleanSubalgebra α) : (⊥ : α) ∈ B := B.bot_mem'

/-- Every Boolean subalgebra contains `⊤`. -/
@[simp] lemma top_mem (B : BooleanSubalgebra α) : (⊤ : α) ∈ B :=
  (Orthoposet.compl_bot (P := α)) ▸ B.compl_mem' B.bot_mem'

/-- A Boolean subalgebra is closed under orthocomplementation. -/
lemma compl_mem {B : BooleanSubalgebra α} {x : α} (hx : x ∈ B) : xᶜ ∈ B :=
  B.compl_mem' hx

/-- Membership in a Boolean subalgebra is invariant under orthocomplementation. -/
@[simp, grind =] lemma compl_mem_iff {B : BooleanSubalgebra α} {x : α} : xᶜ ∈ B ↔ x ∈ B :=
  ⟨fun h ↦ Orthoposet.compl_compl x ▸ compl_mem h, compl_mem⟩

/-- Any two elements of `B` admit a least upper bound in `α` belonging to `B`. -/
theorem exists_isLUB (B : BooleanSubalgebra α) {x y : α} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ z ∈ B, IsLUB {x, y} z :=
  B.exists_isLUB' hx hy

/-- Any two elements of `B` admit a greatest lower bound in `α` belonging to `B`. -/
theorem exists_isGLB (B : BooleanSubalgebra α) {x y : α} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ z ∈ B, IsGLB {x, y} z :=
  B.exists_isGLB' hx hy

/-- Every `B : BooleanSubalgebra α` satisfies `IsBooleanSubalgebra (B : Set α)`. -/
theorem isBooleanSubalgebra (B : BooleanSubalgebra α) : IsBooleanSubalgebra (B : Set α) :=
  ⟨B.bot_mem', B.compl_mem', B.exists_isLUB', B.exists_isGLB', B.inf_sup_eq'⟩

/-- Constructs a `BooleanSubalgebra α` from a subset satisfying `IsBooleanSubalgebra`. -/
def ofIsBooleanSubalgebra {B : Set α} (h : IsBooleanSubalgebra B) : BooleanSubalgebra α where
  carrier := B
  bot_mem' := h.1
  compl_mem' := h.2.1
  exists_isLUB' := h.2.2.1
  exists_isGLB' := h.2.2.2.1
  inf_sup_eq' := h.2.2.2.2

/-- Membership in `BooleanSubalgebra.ofIsBooleanSubalgebra h`. -/
@[simp, grind =] lemma mem_ofIsBooleanSubalgebra {B : Set α} (h : IsBooleanSubalgebra B)
    {x : α} : x ∈ ofIsBooleanSubalgebra h ↔ x ∈ B := by rfl

/-- Canonical `BooleanAlgebra` structure on any `B : PaperLib.Orthoposet.BooleanSubalgebra α` under
the operations inherited from `α`. -/
noncomputable instance instBooleanAlgebraCoe (B : BooleanSubalgebra α) : BooleanAlgebra B :=
  let supCoe : B → B → B := fun a b ↦
    ⟨(B.exists_isLUB a.2 b.2).choose, (B.exists_isLUB a.2 b.2).choose_spec.1⟩
  let infCoe : B → B → B := fun a b ↦
    ⟨(B.exists_isGLB a.2 b.2).choose, (B.exists_isGLB a.2 b.2).choose_spec.1⟩
  let isLUB_supCoe : ∀ a b : B, IsLUB {(a : α), (b : α)} (supCoe a b : α) :=
    fun a b ↦ (B.exists_isLUB a.2 b.2).choose_spec.2
  let isGLB_infCoe : ∀ a b : B, IsGLB {(a : α), (b : α)} (infCoe a b : α) :=
    fun a b ↦ (B.exists_isGLB a.2 b.2).choose_spec.2
  let _instPO : PartialOrder B := PartialOrder.lift _ Subtype.coe_injective
  let _instLat : Lattice B :=
    { _instPO with
      sup := supCoe
      inf := infCoe
      le_sup_left := fun a b ↦ (isLUB_supCoe a b).1 (Set.mem_insert (a : α) {(b : α)})
      le_sup_right := fun a b ↦ (isLUB_supCoe a b).1 (Set.mem_insert_of_mem (a : α) rfl)
      sup_le := fun a b c hac hbc ↦ (isLUB_supCoe a b).2 (by
        rintro u (hua | hub)
        · exact hua ▸ hac
        · exact Set.mem_singleton_iff.mp hub ▸ hbc)
      inf_le_left := fun a b ↦ (isGLB_infCoe a b).1 (Set.mem_insert (a : α) {(b : α)})
      inf_le_right := fun a b ↦ (isGLB_infCoe a b).1 (Set.mem_insert_of_mem (a : α) rfl)
      le_inf := fun a b c hab hac ↦ (isGLB_infCoe b c).2 (by
        rintro u (hub | huc)
        · exact hub ▸ hab
        · exact Set.mem_singleton_iff.mp huc ▸ hac) }
  let _instDistrib : DistribLattice B :=
    { _instLat with
      le_sup_inf := fun a b c ↦ by
        have hinf_sup : ∀ x y z : B, infCoe x (supCoe y z) =
            supCoe (infCoe x y) (infCoe x z) := fun x y z ↦ by
          apply Subtype.ext
          have hlub := B.inf_sup_eq' x.2 y.2 z.2 (isLUB_supCoe y z)
            (isGLB_infCoe x (supCoe y z)) (isGLB_infCoe x y) (isGLB_infCoe x z)
          exact hlub.unique (isLUB_supCoe (infCoe x y) (infCoe x z))
        let complFn : B → B := fun x ↦ ⟨(x : α)ᶜ, B.compl_mem x.2⟩
        have hcompl_sup : ∀ x y : B, complFn (supCoe x y) =
            infCoe (complFn x) (complFn y) := fun x y ↦ by
          apply Subtype.ext
          have hglb : IsGLB {(x : α)ᶜ, (y : α)ᶜ} (supCoe x y : α)ᶜ :=
            isGLB_pair_compl_iff_isLUB.mpr
              (by simpa only [Orthoposet.compl_compl] using isLUB_supCoe x y)
          exact hglb.unique (isGLB_infCoe (complFn x) (complFn y))
        have hcompl_inf : ∀ x y : B, complFn (infCoe x y) =
            supCoe (complFn x) (complFn y) := fun x y ↦ by
          apply Subtype.ext
          have hlub : IsLUB {(x : α)ᶜ, (y : α)ᶜ} (infCoe x y : α)ᶜ :=
            isLUB_pair_compl_iff_isGLB.mpr
              (by simpa only [Orthoposet.compl_compl] using isGLB_infCoe x y)
          exact hlub.unique (isLUB_supCoe (complFn x) (complFn y))
        have hcompl_compl : ∀ x : B, complFn (complFn x) = x := fun x ↦
          Subtype.ext (Orthoposet.compl_compl (x : α))
        have h1 := hinf_sup (complFn a) (complFn b) (complFn c)
        have h2 := congrArg complFn h1
        rw [hcompl_inf, hcompl_sup, hcompl_sup, hcompl_inf, hcompl_inf,
          hcompl_compl, hcompl_compl, hcompl_compl] at h2
        exact h2.ge }
  { _instDistrib with
    bot := ⟨⊥, B.bot_mem⟩
    top := ⟨⊤, B.top_mem⟩
    compl := fun a ↦ ⟨(a : α)ᶜ, B.compl_mem a.2⟩
    inf_compl_le_bot := fun a ↦
      ((isGLB_infCoe a ⟨(a : α)ᶜ, B.compl_mem a.2⟩).unique
        (Orthoposet.isGLB_compl (a : α))).le
    top_le_sup_compl := fun a ↦
      ((isLUB_supCoe a ⟨(a : α)ᶜ, B.compl_mem a.2⟩).unique
        (Orthoposet.isLUB_compl (a : α))).ge
    le_top := fun a ↦ (le_top : (a : α) ≤ ⊤)
    bot_le := fun a ↦ (bot_le : ⊥ ≤ (a : α)) }

/-- Coercion of `⊥ : B` to `α` is `⊥`. -/
@[simp, norm_cast] lemma val_bot (B : BooleanSubalgebra α) : ((⊥ : B) : α) = ⊥ := rfl

/-- Coercion of `⊤ : B` to `α` is `⊤`. -/
@[simp, norm_cast] lemma val_top (B : BooleanSubalgebra α) : ((⊤ : B) : α) = ⊤ := rfl

/-- Coercion of `aᶜ : B` to `α` is `(a : α)ᶜ`. -/
@[norm_cast] lemma val_compl {B : BooleanSubalgebra α} (a : B) :
    ((aᶜ : B) : α) = (a : α)ᶜ := rfl

/-- Coercion of `a ≤ b` on `B` to `α`. -/
@[norm_cast] lemma coe_le_coe {B : BooleanSubalgebra α} {a b : B} :
    (a : α) ≤ (b : α) ↔ a ≤ b := Iff.rfl

/-- `((a ⊔ b : B) : α)` is the least upper bound of `{(a : α), (b : α)}` in `α`. -/
theorem isLUB_val_sup {B : BooleanSubalgebra α} (a b : B) :
    IsLUB {(a : α), (b : α)} ((a ⊔ b : B) : α) :=
  (B.exists_isLUB a.2 b.2).choose_spec.2

/-- `((a ⊓ b : B) : α)` is the greatest lower bound of `{(a : α), (b : α)}` in `α`. -/
theorem isGLB_val_inf {B : BooleanSubalgebra α} (a b : B) :
    IsGLB {(a : α), (b : α)} ((a ⊓ b : B) : α) :=
  (B.exists_isGLB a.2 b.2).choose_spec.2

/-- Whenever `IsLUB {(a : α), (b : α)} z` in `α`, `((a ⊔ b : B) : α) = z`. -/
theorem val_sup_eq_of_isLUB {B : BooleanSubalgebra α} {a b : B} {z : α}
    (hz : IsLUB {(a : α), (b : α)} z) : ((a ⊔ b : B) : α) = z :=
  (isLUB_val_sup a b).unique hz

/-- Whenever `IsGLB {(a : α), (b : α)} z` in `α`, `((a ⊓ b : B) : α) = z`. -/
theorem val_inf_eq_of_isGLB {B : BooleanSubalgebra α} {a b : B} {z : α}
    (hz : IsGLB {(a : α), (b : α)} z) : ((a ⊓ b : B) : α) = z :=
  (isGLB_val_inf a b).unique hz

/-- Equivalence between `PaperLib.Orthoposet.IsBooleanSubalgebra B` and admitting a
`BooleanAlgebra B` structure whose order, bounds, complement, joins, and meets agree with those
inherited from `α`. -/
theorem isBooleanSubalgebra_iff_nonempty_booleanAlgebra (B : Set α) :
    IsBooleanSubalgebra B ↔
      ⊥ ∈ B ∧ (∀ {x : α}, x ∈ B → xᶜ ∈ B) ∧
      (∀ {x y : α}, x ∈ B → y ∈ B → ∃ z ∈ B, IsLUB {x, y} z) ∧
      (∀ {x y : α}, x ∈ B → y ∈ B → ∃ z ∈ B, IsGLB {x, y} z) ∧
      ∃ inst : BooleanAlgebra B,
        (∀ a b : B, @LE.le B inst.toLE a b ↔ (a : α) ≤ (b : α)) ∧
        ((@Bot.bot B inst.toBot : B) : α) = ⊥ ∧
        ((@Top.top B inst.toTop : B) : α) = ⊤ ∧
        (∀ a : B, ((@Compl.compl B inst.toCompl a : B) : α) = (a : α)ᶜ) ∧
        (∀ a b : B, IsLUB {(a : α), (b : α)} ((@Max.max B inst.toMax a b : B) : α)) ∧
        (∀ a b : B, IsGLB {(a : α), (b : α)} ((@Min.min B inst.toMin a b : B) : α)) := by
  constructor
  · intro h
    let S : BooleanSubalgebra α := ofIsBooleanSubalgebra h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, instBooleanAlgebraCoe S,
      fun _ _ ↦ Iff.rfl, rfl, rfl, fun _ ↦ rfl,
      fun a b : S ↦ isLUB_val_sup a b, fun a b : S ↦ isGLB_val_inf a b⟩
  · rintro ⟨hbot, hcompl, hlub, hglb, inst, _, _, _, _, hsup, hinf⟩
    refine ⟨hbot, hcompl, hlub, hglb, ?_⟩
    intro x y z u v w s hx hy hz hu hs hv hw
    let bx : B := ⟨x, hx⟩
    let by_ : B := ⟨y, hy⟩
    let bz : B := ⟨z, hz⟩
    let supFn : B → B → B := @Max.max B inst.toMax
    let infFn : B → B → B := @Min.min B inst.toMin
    have hsu : (infFn bx (supFn by_ bz) : α) = s := by
      have hu_eq : (supFn by_ bz : α) = u := (hsup by_ bz).unique hu
      have his : IsGLB {x, u} (infFn bx (supFn by_ bz) : α) := by
        simpa only [hu_eq] using hinf bx (supFn by_ bz)
      exact his.unique hs
    have hvw : (supFn (infFn bx by_) (infFn bx bz) : α) = (infFn bx (supFn by_ bz) : α) := by
      have hdist : supFn (infFn bx by_) (infFn bx bz) = infFn bx (supFn by_ bz) :=
        (@inf_sup_left B inst.toDistribLattice bx by_ bz).symm
      exact congrArg Subtype.val hdist
    have hsup_vw : IsLUB {(infFn bx by_ : α), (infFn bx bz : α)}
        (supFn (infFn bx by_) (infFn bx bz) : α) :=
      hsup (infFn bx by_) (infFn bx bz)
    have hv_eq : (infFn bx by_ : α) = v := (hinf bx by_).unique hv
    have hw_eq : (infFn bx bz : α) = w := (hinf bx bz).unique hw
    rwa [hv_eq, hw_eq, hvw, hsu] at hsup_vw

variable (α) in
/-- The trivial two-element Boolean subalgebra `{⊥, ⊤}` of an orthoposet `α`. -/
def bot : BooleanSubalgebra α where
  carrier := {⊥, ⊤}
  bot_mem' := Set.mem_insert ⊥ {⊤}
  compl_mem' := by
    rintro x (hx | hx)
    · rw [hx, Orthoposet.compl_bot]
      exact Set.mem_insert_of_mem ⊥ rfl
    · rw [Set.mem_singleton_iff.mp hx, Orthoposet.compl_top]
      exact Set.mem_insert ⊥ {⊤}
  exists_isLUB' := by
    have h01 : IsLUB {(⊥ : α), ⊤} ⊤ := by
      simpa only [Orthoposet.compl_bot] using isLUB_compl (⊥ : α)
    have h10 : IsLUB {(⊤ : α), ⊥} ⊤ := Set.pair_comm (⊤ : α) ⊥ ▸ h01
    rintro x y (hx | hx) (hy | hy)
    · rw [hx, hy]
      exact ⟨⊥, Set.mem_insert ⊥ {⊤}, by simp⟩
    · rw [hx, Set.mem_singleton_iff.mp hy]
      exact ⟨⊤, Set.mem_insert_of_mem ⊥ rfl, h01⟩
    · rw [Set.mem_singleton_iff.mp hx, hy]
      exact ⟨⊤, Set.mem_insert_of_mem ⊥ rfl, h10⟩
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      exact ⟨⊤, Set.mem_insert_of_mem ⊥ rfl, by simp⟩
  exists_isGLB' := by
    have h01 : IsGLB {(⊥ : α), ⊤} ⊥ := by
      simpa only [Orthoposet.compl_bot] using isGLB_compl (⊥ : α)
    have h10 : IsGLB {(⊤ : α), ⊥} ⊥ := Set.pair_comm (⊤ : α) ⊥ ▸ h01
    rintro x y (hx | hx) (hy | hy)
    · rw [hx, hy]
      exact ⟨⊥, Set.mem_insert ⊥ {⊤}, by simp⟩
    · rw [hx, Set.mem_singleton_iff.mp hy]
      exact ⟨⊥, Set.mem_insert ⊥ {⊤}, h01⟩
    · rw [Set.mem_singleton_iff.mp hx, hy]
      exact ⟨⊥, Set.mem_insert ⊥ {⊤}, h10⟩
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      exact ⟨⊤, Set.mem_insert_of_mem ⊥ rfl, by simp⟩
  inf_sup_eq' := by
    have h01_lub : IsLUB {(⊥ : α), ⊤} ⊤ := by
      simpa only [Orthoposet.compl_bot] using isLUB_compl (⊥ : α)
    have h10_lub : IsLUB {(⊤ : α), ⊥} ⊤ := Set.pair_comm (⊤ : α) ⊥ ▸ h01_lub
    have h01_glb : IsGLB {(⊥ : α), ⊤} ⊥ := by
      simpa only [Orthoposet.compl_bot] using isGLB_compl (⊥ : α)
    have h10_glb : IsGLB {(⊤ : α), ⊥} ⊥ := Set.pair_comm (⊤ : α) ⊥ ▸ h01_glb
    rintro x y z u v w s (rfl | rfl) (rfl | rfl) (rfl | rfl) hu hs hv hw
    · obtain rfl : u = ⊥ := hu.unique (by simp)
      obtain rfl : s = ⊥ := hs.unique (by simp)
      obtain rfl : v = ⊥ := hv.unique (by simp)
      obtain rfl : w = ⊥ := hw.unique (by simp)
      simp
    · obtain rfl : u = ⊤ := hu.unique h01_lub
      obtain rfl : s = ⊥ := hs.unique h01_glb
      obtain rfl : v = ⊥ := hv.unique (by simp)
      obtain rfl : w = ⊥ := hw.unique h01_glb
      simp
    · obtain rfl : u = ⊤ := hu.unique h10_lub
      obtain rfl : s = ⊥ := hs.unique h01_glb
      obtain rfl : v = ⊥ := hv.unique h01_glb
      obtain rfl : w = ⊥ := hw.unique (by simp)
      simp
    · obtain rfl : u = ⊤ := hu.unique (by simp)
      obtain rfl : s = ⊥ := hs.unique h01_glb
      obtain rfl : v = ⊥ := hv.unique h01_glb
      obtain rfl : w = ⊥ := hw.unique h01_glb
      simp
    · obtain rfl : u = ⊥ := hu.unique (by simp)
      obtain rfl : s = ⊥ := hs.unique h10_glb
      obtain rfl : v = ⊥ := hv.unique h10_glb
      obtain rfl : w = ⊥ := hw.unique h10_glb
      simp
    · obtain rfl : u = ⊤ := hu.unique h01_lub
      obtain rfl : s = ⊤ := hs.unique (by simp)
      obtain rfl : v = ⊥ := hv.unique h10_glb
      obtain rfl : w = ⊤ := hw.unique (by simp)
      exact h01_lub
    · obtain rfl : u = ⊤ := hu.unique h10_lub
      obtain rfl : s = ⊤ := hs.unique (by simp)
      obtain rfl : v = ⊤ := hv.unique (by simp)
      obtain rfl : w = ⊥ := hw.unique h10_glb
      exact h10_lub
    · obtain rfl : u = ⊤ := hu.unique (by simp)
      obtain rfl : s = ⊤ := hs.unique (by simp)
      obtain rfl : v = ⊤ := hv.unique (by simp)
      obtain rfl : w = ⊤ := hw.unique (by simp)
      simp

/-- Membership in `BooleanSubalgebra.bot α`. -/
@[simp, grind =] lemma mem_bot_iff {x : α} : x ∈ bot α ↔ x = ⊥ ∨ x = ⊤ := by rfl

/-- Constructs a `BooleanSubalgebra L` of an ortholattice `L` from a subset containing `⊥` and
closed under `ᶜ`, `⊔`, and `⊓` on which `⊓` distributes over `⊔`. -/
def ofOrtholattice {L : Type*} [_root_.Ortholattice L] (B : Set L)
    (hbot : ⊥ ∈ B) (hcompl : ∀ {x : L}, x ∈ B → xᶜ ∈ B)
    (hsup : ∀ {x y : L}, x ∈ B → y ∈ B → x ⊔ y ∈ B)
    (hinf : ∀ {x y : L}, x ∈ B → y ∈ B → x ⊓ y ∈ B)
    (hdist : ∀ {x y z : L}, x ∈ B → y ∈ B → z ∈ B → x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) :
    BooleanSubalgebra L where
  carrier := B
  bot_mem' := hbot
  compl_mem' := hcompl
  exists_isLUB' hx hy := ⟨_, hsup hx hy, isLUB_pair⟩
  exists_isGLB' hx hy := ⟨_, hinf hx hy, isGLB_pair⟩
  inf_sup_eq' {x y z u v w s} hx hy hz hu hs hv hw := by
    obtain rfl : u = y ⊔ z := hu.unique isLUB_pair
    obtain rfl : s = x ⊓ (y ⊔ z) := hs.unique isGLB_pair
    obtain rfl : v = x ⊓ y := hv.unique isGLB_pair
    obtain rfl : w = x ⊓ z := hw.unique isGLB_pair
    rw [hdist hx hy hz]
    exact isLUB_pair

/-- Membership in `BooleanSubalgebra.ofOrtholattice`. -/
@[simp, grind =] lemma mem_ofOrtholattice {L : Type*} [_root_.Ortholattice L] (B : Set L)
    (hbot : ⊥ ∈ B) (hcompl : ∀ {x : L}, x ∈ B → xᶜ ∈ B)
    (hsup : ∀ {x y : L}, x ∈ B → y ∈ B → x ⊔ y ∈ B)
    (hinf : ∀ {x y : L}, x ∈ B → y ∈ B → x ⊓ y ∈ B)
    (hdist : ∀ {x y z : L}, x ∈ B → y ∈ B → z ∈ B → x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))
    {x : L} : x ∈ ofOrtholattice B hbot hcompl hsup hinf hdist ↔ x ∈ B := by rfl

/-- Image of a Boolean subalgebra along an ortholattice homomorphism. -/
def map {L M : Type*} [_root_.Ortholattice L] [_root_.Ortholattice M]
    (f : _root_.OrtholatticeHom L M) (B : BooleanSubalgebra L) : BooleanSubalgebra M :=
  ofOrtholattice (f '' (B : Set L))
    ⟨⊥, B.bot_mem, OrtholatticeHom.map_bot f⟩
    (by
      rintro _ ⟨x, hxB, rfl⟩
      exact ⟨xᶜ, B.compl_mem hxB, f.map_compl x⟩)
    (by
      rintro _ _ ⟨x, hxB, rfl⟩ ⟨y, hyB, rfl⟩
      obtain ⟨z, hzB, hz⟩ := B.exists_isLUB hxB hyB
      exact ⟨z, hzB, by rw [hz.unique isLUB_pair, OrtholatticeHom.map_sup f]⟩)
    (by
      rintro _ _ ⟨x, hxB, rfl⟩ ⟨y, hyB, rfl⟩
      obtain ⟨z, hzB, hz⟩ := B.exists_isGLB hxB hyB
      exact ⟨z, hzB, by rw [hz.unique isGLB_pair, OrtholatticeHom.map_inf f]⟩)
    (by
      rintro _ _ _ ⟨x, hxB, rfl⟩ ⟨y, hyB, rfl⟩ ⟨z, hzB, rfl⟩
      let bx : B := ⟨x, hxB⟩
      let by_ : B := ⟨y, hyB⟩
      let bz : B := ⟨z, hzB⟩
      have hdist : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
        have h1 : ((bx ⊓ (by_ ⊔ bz) : B) : L) = x ⊓ (y ⊔ z) := by
          rw [val_inf_eq_of_isGLB (by
            rw [val_sup_eq_of_isLUB (isLUB_pair : IsLUB {y, z} (y ⊔ z))]
            exact isGLB_pair)]
        have h2 : (((bx ⊓ by_) ⊔ (bx ⊓ bz) : B) : L) = (x ⊓ y) ⊔ (x ⊓ z) := by
          rw [val_sup_eq_of_isLUB (by
            rw [val_inf_eq_of_isGLB (isGLB_pair : IsGLB {x, y} (x ⊓ y)),
              val_inf_eq_of_isGLB (isGLB_pair : IsGLB {x, z} (x ⊓ z))]
            exact isLUB_pair)]
        rw [← h1, ← h2, inf_sup_left]
      rw [← OrtholatticeHom.map_sup f, ← OrtholatticeHom.map_inf f, hdist,
        OrtholatticeHom.map_sup f, OrtholatticeHom.map_inf f, OrtholatticeHom.map_inf f])

/-- Membership in `BooleanSubalgebra.map f B`. -/
@[simp, grind =] lemma mem_map {L M : Type*} [_root_.Ortholattice L] [_root_.Ortholattice M]
    (f : _root_.OrtholatticeHom L M) (B : BooleanSubalgebra L) {y : M} :
    y ∈ B.map f ↔ ∃ x ∈ B, f x = y := by rfl

/-- Preimage of a Boolean subalgebra along an injective ortholattice homomorphism. -/
def comap {L M : Type*} [_root_.Ortholattice L] [_root_.Ortholattice M]
    (f : _root_.OrtholatticeHom L M) (hf : Function.Injective f) (B : BooleanSubalgebra M) :
    BooleanSubalgebra L :=
  ofOrtholattice (f ⁻¹' (B : Set M))
    (by simp [OrtholatticeHom.map_bot f])
    (fun {x} hx ↦ by
      change f xᶜ ∈ B
      rw [f.map_compl]
      exact B.compl_mem hx)
    (fun {x y} hx hy ↦ by
      change f (x ⊔ y) ∈ B
      obtain ⟨z, hzB, hz⟩ := B.exists_isLUB hx hy
      rw [OrtholatticeHom.map_sup f, ← hz.unique isLUB_pair]
      exact hzB)
    (fun {x y} hx hy ↦ by
      change f (x ⊓ y) ∈ B
      obtain ⟨z, hzB, hz⟩ := B.exists_isGLB hx hy
      rw [OrtholatticeHom.map_inf f, ← hz.unique isGLB_pair]
      exact hzB)
    (fun {x y z} hx hy hz ↦ by
      apply hf
      rw [OrtholatticeHom.map_inf f, OrtholatticeHom.map_sup f, OrtholatticeHom.map_sup f,
        OrtholatticeHom.map_inf f, OrtholatticeHom.map_inf f]
      let bx : B := ⟨f x, hx⟩
      let by_ : B := ⟨f y, hy⟩
      let bz : B := ⟨f z, hz⟩
      have h1 : ((bx ⊓ (by_ ⊔ bz) : B) : M) = f x ⊓ (f y ⊔ f z) := by
        rw [val_inf_eq_of_isGLB (by
          rw [val_sup_eq_of_isLUB (isLUB_pair : IsLUB {f y, f z} (f y ⊔ f z))]
          exact isGLB_pair)]
      have h2 : (((bx ⊓ by_) ⊔ (bx ⊓ bz) : B) : M) = (f x ⊓ f y) ⊔ (f x ⊓ f z) := by
        rw [val_sup_eq_of_isLUB (by
          rw [val_inf_eq_of_isGLB (isGLB_pair : IsGLB {f x, f y} (f x ⊓ f y)),
            val_inf_eq_of_isGLB (isGLB_pair : IsGLB {f x, f z} (f x ⊓ f z))]
          exact isLUB_pair)]
      rw [← h1, ← h2, inf_sup_left])

/-- Membership in `BooleanSubalgebra.comap f hf B`. -/
@[simp, grind =] lemma mem_comap {L M : Type*} [_root_.Ortholattice L] [_root_.Ortholattice M]
    (f : _root_.OrtholatticeHom L M) (hf : Function.Injective f) (B : BooleanSubalgebra M)
    {x : L} : x ∈ B.comap f hf ↔ f x ∈ B := by rfl

end BooleanSubalgebra

end BooleanSubalgebra

section EightElementCharacterization

variable {α : Type*} [Orthoposet α]

/-- Evaluates a subset `S ⊆ {0, 1, 2}` of atoms on the three atoms `(x, m, yᶜ)` in an
orthoposet `α`. -/
def threeAtomEval (x m y : α) (S : Finset (Fin 3)) : α :=
  if 0 ∈ S then
    if 1 ∈ S then
      if 2 ∈ S then ⊤ else y
    else
      if 2 ∈ S then mᶜ else x
  else
    if 1 ∈ S then
      if 2 ∈ S then xᶜ else m
    else
      if 2 ∈ S then yᶜ else ⊥

/-- Definitional unfolding of `PaperLib.Orthoposet.threeAtomEval`. -/
theorem threeAtomEval_def (x m y : α) (S : Finset (Fin 3)) :
    threeAtomEval x m y S =
      if 0 ∈ S then
        if 1 ∈ S then
          if 2 ∈ S then ⊤ else y
        else
          if 2 ∈ S then mᶜ else x
      else
        if 1 ∈ S then
          if 2 ∈ S then xᶜ else m
        else
          if 2 ∈ S then yᶜ else ⊥ := by rfl

@[simp, grind =] lemma threeAtomEval_empty (x m y : α) :
    threeAtomEval x m y ∅ = ⊥ := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_univ (x m y : α) :
    threeAtomEval x m y Finset.univ = ⊤ := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_singleton_zero (x m y : α) :
    threeAtomEval x m y {0} = x := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_singleton_one (x m y : α) :
    threeAtomEval x m y {1} = m := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_singleton_two (x m y : α) :
    threeAtomEval x m y {2} = yᶜ := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_pair_zero_one (x m y : α) :
    threeAtomEval x m y {0, 1} = y := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_pair_zero_two (x m y : α) :
    threeAtomEval x m y {0, 2} = mᶜ := by simp [threeAtomEval]

@[simp, grind =] lemma threeAtomEval_pair_one_two (x m y : α) :
    threeAtomEval x m y {1, 2} = xᶜ := by simp [threeAtomEval]

/-- `PaperLib.Orthoposet.threeAtomEval` commutes with complementation on `Finset (Fin 3)`. -/
@[simp, grind =] theorem threeAtomEval_compl (x m y : α) (S : Finset (Fin 3)) :
    threeAtomEval x m y Sᶜ = (threeAtomEval x m y S)ᶜ := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    simp [threeAtomEval, h0, h1, h2]

private lemma threeAtomEval_isLUB {x m y : α} (hxy_lub : IsLUB {x, m} y)
    (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) (S : Finset (Fin 3)) :
    IsLUB {z : α | (0 ∈ S ∧ z = x) ∨ (1 ∈ S ∧ z = m) ∨ (2 ∈ S ∧ z = yᶜ)}
      (threeAtomEval x m y S) := by
  have hj_lub : IsLUB {x, yᶜ} mᶜ := by
    have h := (isLUB_pair_compl_iff_isGLB (x := xᶜ) (y := y) (z := mᶜ)).mpr
      (by simpa only [Orthoposet.compl_compl] using hxm_glb)
    simpa only [Orthoposet.compl_compl] using h
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro z (rfl | rfl | rfl) <;> exact le_top
    · have hx : x ≤ b := hb (Or.inl rfl)
      have hm : m ≤ b := hb (Or.inr (Or.inl rfl))
      have hyc : yᶜ ≤ b := hb (Or.inr (Or.inr rfl))
      have hy : y ≤ b := hxy_lub.2 (by
        rintro u (hux | hum)
        · exact hux ▸ hx
        · exact Set.mem_singleton_iff.mp hum ▸ hm)
      exact (isLUB_compl y).2 (by
        rintro u (huy | huyc)
        · exact huy ▸ hy
        · exact Set.mem_singleton_iff.mp huyc ▸ hyc)
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and, false_and, or_false]
    convert hxy_lub using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and, false_and, false_or]
    convert hj_lub using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and, false_and, or_false]
    convert (isLUB_singleton : IsLUB {x} x) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and, false_and, false_or]
    convert hyc_lub using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and, false_and, or_false, false_or]
    convert (isLUB_singleton : IsLUB {m} m) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, true_and, false_and, false_or]
    convert (isLUB_singleton : IsLUB {yᶜ} yᶜ) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  · simp only [threeAtomEval, h0, h1, h2, ↓reduceIte, false_and, or_self, Set.ofPred_false]
    exact isLUB_empty

/-- `PaperLib.Orthoposet.threeAtomEval` sends binary unions in `Finset (Fin 3)` to least upper
bounds in `α`. -/
theorem threeAtomEval_union_isLUB {x m y : α} (hxy_lub : IsLUB {x, m} y)
    (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) (S T : Finset (Fin 3)) :
    IsLUB {threeAtomEval x m y S, threeAtomEval x m y T} (threeAtomEval x m y (S ∪ T)) := by
  have hS := threeAtomEval_isLUB hxy_lub hxm_glb hyc_lub S
  have hT := threeAtomEval_isLUB hxy_lub hxm_glb hyc_lub T
  have hST := threeAtomEval_isLUB hxy_lub hxm_glb hyc_lub (S ∪ T)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro z (hzs | hzt)
    · rw [hzs]
      exact hS.2 fun u hu ↦ hST.1 (by
        rcases hu with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · exact Or.inl ⟨Finset.mem_union_left T h0, rfl⟩
        · exact Or.inr (Or.inl ⟨Finset.mem_union_left T h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨Finset.mem_union_left T h2, rfl⟩))
    · rw [Set.mem_singleton_iff.mp hzt]
      exact hT.2 fun u hu ↦ hST.1 (by
        rcases hu with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
        · exact Or.inl ⟨Finset.mem_union_right S h0, rfl⟩
        · exact Or.inr (Or.inl ⟨Finset.mem_union_right S h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨Finset.mem_union_right S h2, rfl⟩))
  · refine hST.2 fun u hu ↦ ?_
    rcases hu with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · rcases Finset.mem_union.mp h0 with hs | ht
      · exact (hS.1 (Or.inl ⟨hs, rfl⟩)).trans (hb (Set.mem_insert _ _))
      · exact (hT.1 (Or.inl ⟨ht, rfl⟩)).trans (hb (Set.mem_insert_of_mem _ rfl))
    · rcases Finset.mem_union.mp h1 with hs | ht
      · exact (hS.1 (Or.inr (Or.inl ⟨hs, rfl⟩))).trans (hb (Set.mem_insert _ _))
      · exact (hT.1 (Or.inr (Or.inl ⟨ht, rfl⟩))).trans (hb (Set.mem_insert_of_mem _ rfl))
    · rcases Finset.mem_union.mp h2 with hs | ht
      · exact (hS.1 (Or.inr (Or.inr ⟨hs, rfl⟩))).trans (hb (Set.mem_insert _ _))
      · exact (hT.1 (Or.inr (Or.inr ⟨ht, rfl⟩))).trans (hb (Set.mem_insert_of_mem _ rfl))

/-- `PaperLib.Orthoposet.threeAtomEval` sends binary intersections in `Finset (Fin 3)` to greatest
lower bounds in `α`. -/
theorem threeAtomEval_inter_isGLB {x m y : α} (hxy_lub : IsLUB {x, m} y)
    (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) (S T : Finset (Fin 3)) :
    IsGLB {threeAtomEval x m y S, threeAtomEval x m y T} (threeAtomEval x m y (S ∩ T)) := by
  have hlub := threeAtomEval_union_isLUB hxy_lub hxm_glb hyc_lub Sᶜ Tᶜ
  rw [← Finset.compl_inter, threeAtomEval_compl x m y S,
    threeAtomEval_compl x m y T, threeAtomEval_compl x m y (S ∩ T)] at hlub
  simpa only [Orthoposet.compl_compl] using (isLUB_pair_compl_iff_isGLB.mp hlub)

/-- Boolean subalgebra of at most `8` elements generated by `x ≤ y` and `m = xᶜ ⊓ y` in an
orthoposet `α`. -/
def BooleanSubalgebra.ofThreeAtoms {x m y : α} (hxy_lub : IsLUB {x, m} y)
    (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) : BooleanSubalgebra α where
  carrier := Set.range (threeAtomEval x m y)
  bot_mem' := ⟨∅, threeAtomEval_empty x m y⟩
  compl_mem' := by
    rintro _ ⟨S, rfl⟩
    exact ⟨Sᶜ, threeAtomEval_compl x m y S⟩
  exists_isLUB' := by
    rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩
    exact ⟨threeAtomEval x m y (S ∪ T), ⟨S ∪ T, rfl⟩,
      threeAtomEval_union_isLUB hxy_lub hxm_glb hyc_lub S T⟩
  exists_isGLB' := by
    rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩
    exact ⟨threeAtomEval x m y (S ∩ T), ⟨S ∩ T, rfl⟩,
      threeAtomEval_inter_isGLB hxy_lub hxm_glb hyc_lub S T⟩
  inf_sup_eq' := by
    rintro _ _ _ u v w s ⟨S, rfl⟩ ⟨T, rfl⟩ ⟨U, rfl⟩ hu hs hv hw
    have hu_eq : u = threeAtomEval x m y (T ∪ U) :=
      hu.unique (threeAtomEval_union_isLUB hxy_lub hxm_glb hyc_lub T U)
    have hs_eq : s = threeAtomEval x m y (S ∩ (T ∪ U)) := by
      subst hu_eq
      exact hs.unique (threeAtomEval_inter_isGLB hxy_lub hxm_glb hyc_lub S (T ∪ U))
    have hv_eq : v = threeAtomEval x m y (S ∩ T) :=
      hv.unique (threeAtomEval_inter_isGLB hxy_lub hxm_glb hyc_lub S T)
    have hw_eq : w = threeAtomEval x m y (S ∩ U) :=
      hw.unique (threeAtomEval_inter_isGLB hxy_lub hxm_glb hyc_lub S U)
    subst hs_eq hv_eq hw_eq
    rw [Finset.inter_union_distrib_left]
    exact threeAtomEval_union_isLUB hxy_lub hxm_glb hyc_lub (S ∩ T) (S ∩ U)

/-- Every value `threeAtomEval x m y S` belongs to `BooleanSubalgebra.ofThreeAtoms`. -/
lemma BooleanSubalgebra.threeAtomEval_mem_ofThreeAtoms {x m y : α}
    (hxy_lub : IsLUB {x, m} y) (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ)
    (S : Finset (Fin 3)) :
    threeAtomEval x m y S ∈ BooleanSubalgebra.ofThreeAtoms hxy_lub hxm_glb hyc_lub :=
  ⟨S, rfl⟩

@[simp] lemma BooleanSubalgebra.mem_ofThreeAtoms_left {x m y : α}
    (hxy_lub : IsLUB {x, m} y) (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) :
    x ∈ BooleanSubalgebra.ofThreeAtoms hxy_lub hxm_glb hyc_lub :=
  ⟨{0}, threeAtomEval_singleton_zero x m y⟩

@[simp] lemma BooleanSubalgebra.mem_ofThreeAtoms_mid {x m y : α}
    (hxy_lub : IsLUB {x, m} y) (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) :
    m ∈ BooleanSubalgebra.ofThreeAtoms hxy_lub hxm_glb hyc_lub :=
  ⟨{1}, threeAtomEval_singleton_one x m y⟩

@[simp] lemma BooleanSubalgebra.mem_ofThreeAtoms_right {x m y : α}
    (hxy_lub : IsLUB {x, m} y) (hxm_glb : IsGLB {xᶜ, y} m) (hyc_lub : IsLUB {yᶜ, m} xᶜ) :
    y ∈ BooleanSubalgebra.ofThreeAtoms hxy_lub hxm_glb hyc_lub :=
  ⟨{0, 1}, threeAtomEval_pair_zero_one x m y⟩

/-- For `x ≤ y` in an orthoposet `α`, `x` and `y` belong to a common Boolean subalgebra of `α` if
and only if there exists `m : α` such that `IsGLB {xᶜ, y} m`, `IsLUB {x, m} y`, and
`IsLUB {yᶜ, m} xᶜ` (see `exists_booleanSubalgebra_finite_ncard_le_eight` for a witness of
cardinality at most `8`). -/
theorem exists_booleanSubalgebra_card_le_eight_iff {x y : α} (hxy : x ≤ y) :
    (∃ B : BooleanSubalgebra α, x ∈ B ∧ y ∈ B) ↔
      (∃ m : α, IsGLB {xᶜ, y} m ∧ IsLUB {x, m} y ∧ IsLUB {yᶜ, m} xᶜ) := by
  constructor
  · rintro ⟨B, hxB, hyB⟩
    let bx : B := ⟨x, hxB⟩
    let by_ : B := ⟨y, hyB⟩
    have hbx_le : bx ≤ by_ := hxy
    refine ⟨((bxᶜ ⊓ by_ : B) : α), BooleanSubalgebra.isGLB_val_inf bxᶜ by_, ?_, ?_⟩
    · have h1 : bx ⊔ (bxᶜ ⊓ by_) = by_ := by
        rw [sup_inf_left, _root_.sup_compl_eq_top, top_inf_eq, sup_eq_right.mpr hbx_le]
      have h2 := BooleanSubalgebra.isLUB_val_sup bx (bxᶜ ⊓ by_)
      rwa [h1] at h2
    · have h1 : by_ᶜ ⊔ (bxᶜ ⊓ by_) = bxᶜ := by
        rw [sup_inf_left, _root_.compl_sup_eq_top, inf_top_eq,
          sup_eq_right.mpr (compl_le_compl hbx_le)]
      have h2 := BooleanSubalgebra.isLUB_val_sup by_ᶜ (bxᶜ ⊓ by_)
      rwa [h1] at h2
  · rintro ⟨m, hxm_glb, hxy_lub, hyc_lub⟩
    refine ⟨BooleanSubalgebra.ofThreeAtoms hxy_lub hxm_glb hyc_lub, ?_, ?_⟩
    · exact ⟨{0}, by simp [threeAtomEval]⟩
    · exact ⟨{0, 1}, by simp [threeAtomEval]⟩

/-- Finite `8`-element version of
`PaperLib.Orthoposet.exists_booleanSubalgebra_card_le_eight_iff`. -/
theorem exists_booleanSubalgebra_finite_ncard_le_eight {x y : α} (hxy : x ≤ y)
    (hB : ∃ B : BooleanSubalgebra α, x ∈ B ∧ y ∈ B) :
    ∃ B : BooleanSubalgebra α, x ∈ B ∧ y ∈ B ∧ (B : Set α).Finite ∧ Set.ncard (B : Set α) ≤ 8 := by
  obtain ⟨m, hxm_glb, hxy_lub, hyc_lub⟩ := (exists_booleanSubalgebra_card_le_eight_iff hxy).mp hB
  refine ⟨BooleanSubalgebra.ofThreeAtoms hxy_lub hxm_glb hyc_lub,
    ⟨{0}, by simp [threeAtomEval]⟩,
    ⟨{0, 1}, by simp [threeAtomEval]⟩,
    Set.finite_range _, ?_⟩
  calc Set.ncard (Set.range (threeAtomEval x m y))
      = Set.ncard (threeAtomEval x m y '' (Set.univ : Set (Finset (Fin 3)))) := by
        rw [Set.image_univ]
    _ ≤ Set.ncard (Set.univ : Set (Finset (Fin 3))) :=
        Set.ncard_image_le (Set.univ : Set (Finset (Fin 3))).toFinite
    _ = 8 := by simp

/-- Four-element Boolean subalgebra generated by a single element `x : α`. -/
def BooleanSubalgebra.ofElem (x : α) : BooleanSubalgebra α :=
  BooleanSubalgebra.ofThreeAtoms
    ⟨by
      rintro z (rfl | h)
      · exact le_rfl
      · exact Set.mem_singleton_iff.mp h ▸ bot_le,
      fun b hb ↦ hb (Set.mem_insert x {⊥})⟩
    (Set.pair_comm x xᶜ ▸ isGLB_compl x)
    ⟨by
      rintro z (rfl | h)
      · exact le_rfl
      · exact Set.mem_singleton_iff.mp h ▸ bot_le,
      fun b hb ↦ hb (Set.mem_insert xᶜ {⊥})⟩

/-- Every element `x : α` belongs to `BooleanSubalgebra.ofElem x`. -/
@[simp] lemma BooleanSubalgebra.mem_ofElem_self (x : α) : x ∈ BooleanSubalgebra.ofElem x :=
  ⟨{0}, by simp [threeAtomEval]⟩

/-- Every orthoposet `α` is the set-theoretic union of its Boolean subalgebras. -/
theorem iUnion_booleanSubalgebra_eq_univ :
    (⋃ B : BooleanSubalgebra α, (B : Set α)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact ⟨BooleanSubalgebra.ofElem x, BooleanSubalgebra.mem_ofElem_self x⟩

/-- An orthoposet is an orthomodular poset if and only if any two comparable elements belong to a
common Boolean subalgebra. -/
theorem isOrthomodularPoset_iff_forall_le_exists_booleanSubalgebra :
    IsOrthomodularPoset α ↔
      ∀ x y : α, x ≤ y → ∃ B : BooleanSubalgebra α, x ∈ B ∧ y ∈ B := by
  constructor
  · intro homp x y hxy
    let _ := Orthoposet.toOrthomodularPoset α
    refine (exists_booleanSubalgebra_card_le_eight_iff hxy).mpr ?_
    refine ⟨OrthomodularPoset.orthDiff hxy, ?_, OrthomodularPoset.isLUB_orthDiff hxy, ?_⟩
    · rw [Set.pair_comm]
      exact OrthomodularPoset.isGLB_orthDiff hxy
    · have hdiff_eq : OrthomodularPoset.orthDiff (compl_anti hxy) =
          OrthomodularPoset.orthDiff hxy :=
        (OrthomodularPoset.isGLB_orthDiff (compl_anti hxy)).unique
          (by simpa only [Orthoposet.compl_compl, Set.pair_comm] using
            OrthomodularPoset.isGLB_orthDiff hxy)
      exact hdiff_eq ▸ OrthomodularPoset.isLUB_orthDiff (compl_anti hxy)
  · intro h
    let hsop : StrongOrthoposet α :=
      { toOrthoposet := ‹Orthoposet α›
        exists_isLUB_of_orthogonal := fun {x y} hxy ↦ by
          obtain ⟨B, hxB, hycB⟩ := h x yᶜ hxy
          have hyB : y ∈ B := Orthoposet.compl_compl y ▸ B.compl_mem hycB
          exact ⟨((⟨x, hxB⟩ ⊔ ⟨y, hyB⟩ : B) : α),
            BooleanSubalgebra.isLUB_val_sup ⟨x, hxB⟩ ⟨y, hyB⟩⟩ }
    refine (@isOrthomodularPoset_iff_exists_isLUB_compl_eq α hsop).mpr ?_
    intro x y hxy
    obtain ⟨m, hm_glb, hm_lub, _⟩ := (exists_booleanSubalgebra_card_le_eight_iff hxy).mp (h x y hxy)
    exact ⟨m, hm_glb, hm_lub⟩

/-- An orthoposet is an orthomodular poset if and only if its ordering is the union of the
orderings of its Boolean subalgebras. -/
theorem isOrthomodularPoset_iff_order_eq_iUnion_booleanSubalgebra :
    IsOrthomodularPoset α ↔
      {p : α × α | p.1 ≤ p.2} =
        ⋃ B : BooleanSubalgebra α, {p : α × α | p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2} := by
  rw [isOrthomodularPoset_iff_forall_le_exists_booleanSubalgebra]
  constructor
  · intro h
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hxy ↦ let ⟨B, hxB, hyB⟩ := h x y hxy; ⟨B, hxB, hyB, hxy⟩,
      fun ⟨_, _, _, hxy⟩ ↦ hxy⟩
  · intro h x y hxy
    have hmem : (x, y) ∈ ⋃ B : BooleanSubalgebra α,
        {p : α × α | p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2} := h ▸ hxy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨B, hxB, hyB, _⟩
    exact ⟨B, hxB, hyB⟩

end EightElementCharacterization

end Orthoposet

end PaperLib
