module

public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization
public import Mathlib.Order.ModularLattice
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Transfer and Cotransfer Subcategories, Lattice Squares, and Lifting Self-Duality

This module develops the categorical and order-theoretic foundations of transfer and cotransfer
subcategories (`PaperLib.CategoryTheory.TransferSubcategory` and
`PaperLib.CategoryTheory.CotransferSubcategory`) on general categories and on lattices viewed as
thin categories:

1. **Preorder lifting, partial-order retracts, lattice squares, and short arrows**:
   - Retract stability
     `PaperLib.CategoryTheory.TransferSystem.isStableUnderRetracts_of_partialOrder`
     on partial orders, preorder lifting `PaperLib.CategoryTheory.hasLiftingProperty_iff_le`,
     join/meet characterizations of pushouts and pullbacks on lattices, categorical short arrows
     `PaperLib.CategoryTheory.IsShortArrow` (`PaperLib.CategoryTheory.isShortArrow_homOfLE_iff`),
     and short-arrow criteria for upper, lower, and finite-lattice modularity.
2. **Transfer and cotransfer subcategories, complete lattices, and Rubin's generation formula**:
   - Mixin classes `PaperLib.CategoryTheory.MorphismProperty.IsTransfer` and
     `PaperLib.CategoryTheory.MorphismProperty.IsCotransfer`, bundled complete lattices
     `PaperLib.CategoryTheory.TransferSubcategory` and
     `PaperLib.CategoryTheory.CotransferSubcategory`, closures
     `PaperLib.CategoryTheory.MorphismProperty.transferClosure` and
     `PaperLib.CategoryTheory.MorphismProperty.cotransferClosure`, Rubin's explicit pullback/pushout
     multiplicative-closure formulas, and `Finite`, `Fintype`, and `DecidableEq` instances.
3. **Lifting Galois connection, weak factorization systems, and self-duality on finite lattices**:
   - Lifting instances `instIsCotransferLlp` and `instIsTransferRlp`, bundled maps
     `TransferSubcategory.llpCotransfer` and `CotransferSubcategory.rlpTransfer`, canonical
     weak factorization systems `(T.llp, T)` and `(K, K.rlp)` on finite lattices, saturation
     characterizations `rlp_llp_of_isTransfer` and `llp_rlp_of_isCotransfer`, dual order
     isomorphisms `TransferSubcategory.llpOrderIso` and `CotransferSubcategory.rlpOrderIso`, and
     `TransferSubcategory.card_eq_card_cotransferSubcategory`.
4. **Luo–Rognerud chain nonmodularity and concrete benchmarks**:
   - Strict three-element chain nonmodularity `TransferSubcategory.not_isModularLattice_of_lt_lt`,
     together with benchmarks on `Bool` (`TransferSubcategory.orderIsoBool`,
     `TransferSubcategory.card_bool`, `TransferSubcategory.instIsModularLatticeBool`) and `Fin 3`
     (`TransferSubcategory.not_isModularLattice_fin_three`).

## Main declarations (inside `namespace PaperLib.CategoryTheory`)

- `TransferSystem.isStableUnderRetracts_of_partialOrder`,
  `hasLiftingProperty_iff_le`, `Limits.isPushout_sup`,
  `Limits.isPushout_iff_eq_sup`, `Limits.isPullback_inf`,
  `Limits.isPullback_iff_eq_inf`,
  `MorphismProperty.pushouts_homOfLE_iff`,
  `MorphismProperty.pullbacks_homOfLE_iff`.
- `IsShortArrow`, `isShortArrow_homOfLE_iff`,
  `isUpperModularLattice_iff_pushout_isShortArrow`,
  `isLowerModularLattice_iff_pullback_isShortArrow`,
  `isModularLattice_iff_isUpperModularLattice_and_isLowerModularLattice`,
  `isModularLattice_iff_pushout_and_pullback_isShortArrow`.
- `MorphismProperty.IsTransfer`, `MorphismProperty.IsCotransfer`,
  `TransferSubcategory`, `CotransferSubcategory`,
  `MorphismProperty.transferClosure`,
  `MorphismProperty.cotransferClosure`,
  `MorphismProperty.transferClosure_toMorphismProperty`,
  `MorphismProperty.cotransferClosure_toMorphismProperty`.
- `TransferSubcategory.llpCotransfer`,
  `CotransferSubcategory.rlpTransfer`,
  `MorphismProperty.rlp_llp_of_isTransfer`,
  `MorphismProperty.llp_rlp_of_isCotransfer`,
  `MorphismProperty.isTransfer_iff_rlp_llp_eq`,
  `MorphismProperty.isCotransfer_iff_llp_rlp_eq`,
  `TransferSubcategory.llpOrderIso`,
  `CotransferSubcategory.rlpOrderIso`,
  `TransferSubcategory.card_eq_card_cotransferSubcategory`.
- `TransferSubcategory.not_isModularLattice_of_lt_lt`,
  `TransferSubcategory.orderIsoBool`,
  `TransferSubcategory.card_bool`,
  `TransferSubcategory.instIsModularLatticeBool`,
  `TransferSubcategory.not_isModularLattice_fin_three`.
-/

public section

universe v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.MorphismProperty

/-! ### Part 1: Preorder Lifting, Retracts, Lattice Squares, Short Arrows, and Modularity -/

namespace TransferSystem

/-- On a partial order `P`, every morphism property is closed under arrow retracts. -/
scoped instance (priority := 100) isStableUnderRetracts_of_partialOrder
    {P : Type*} [PartialOrder P] (W : MorphismProperty P) : W.IsStableUnderRetracts where
  of_retract {X Y Z U f g} h hg := by
    obtain rfl : X = Z := le_antisymm h.i.left.le h.r.left.le
    obtain rfl : Y = U := le_antisymm h.i.right.le h.r.right.le
    rwa [Subsingleton.elim f g]

end TransferSystem

/-- In a preorder `P`, `HasLiftingProperty f g` holds iff `a ≤ x → b ≤ y → b ≤ x`. -/
@[grind =]
theorem hasLiftingProperty_iff_le {P : Type*} [Preorder P] {a b x y : P}
    (f : a ⟶ b) (g : x ⟶ y) :
    HasLiftingProperty f g ↔ (a ≤ x → b ≤ y → b ≤ x) := by
  refine ⟨fun _ hax hby ↦ ?_, fun h ↦ ⟨fun {u v} _ ↦ ?_⟩⟩
  · have sq : CommSq (homOfLE hax) f g (homOfLE hby) := ⟨Subsingleton.elim _ _⟩
    exact sq.lift.le
  · exact ⟨⟨{ l := homOfLE (h u.le v.le)
              fac_left := Subsingleton.elim _ _
              fac_right := Subsingleton.elim _ _ }⟩⟩

namespace Limits

section LatticeSquares

variable {L : Type*} [Lattice L]

/-- In a lattice `L`, the canonical square from `a ≤ x` and `a ≤ y` to `x ⊔ y` is a pushout. -/
theorem isPushout_sup {a x y : L} (hax : a ≤ x) (hay : a ≤ y) :
    IsPushout (homOfLE hax) (homOfLE hay)
      (homOfLE (le_sup_left : x ≤ x ⊔ y)) (homOfLE (le_sup_right : y ≤ x ⊔ y)) :=
  { w := Subsingleton.elim _ _
    isColimit' := ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ homOfLE (sup_le s.inl.le s.inr.le))
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩ }

/-- Pushout square characterization in a lattice `L` via `z = x ⊔ y`. -/
@[grind =]
theorem isPushout_iff_eq_sup {a x y z : L}
    (hax : a ≤ x) (hay : a ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) :
    IsPushout (homOfLE hax) (homOfLE hay) (homOfLE hxz) (homOfLE hyz) ↔ z = x ⊔ y := by
  refine ⟨fun h ↦ le_antisymm ?_ (sup_le hxz hyz), ?_⟩
  · exact (h.desc (homOfLE (le_sup_left : x ≤ x ⊔ y))
      (homOfLE (le_sup_right : y ≤ x ⊔ y)) (Subsingleton.elim _ _)).le
  · rintro rfl; exact isPushout_sup hax hay

/-- In a lattice `L`, the canonical square from `x ⊓ y` to `x ≤ b` and `y ≤ b` is a pullback. -/
theorem isPullback_inf {x y b : L} (hxb : x ≤ b) (hyb : y ≤ b) :
    IsPullback (homOfLE (inf_le_left : x ⊓ y ≤ x)) (homOfLE (inf_le_right : x ⊓ y ≤ y))
      (homOfLE hxb) (homOfLE hyb) :=
  { w := Subsingleton.elim _ _
    isLimit' := ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ homOfLE (le_inf s.fst.le s.snd.le))
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩ }

/-- Pullback square characterization in a lattice `L` via `z = x ⊓ y`. -/
@[grind =]
theorem isPullback_iff_eq_inf {z x y b : L}
    (hzx : z ≤ x) (hzy : z ≤ y) (hxb : x ≤ b) (hyb : y ≤ b) :
    IsPullback (homOfLE hzx) (homOfLE hzy) (homOfLE hxb) (homOfLE hyb) ↔ z = x ⊓ y := by
  refine ⟨fun h ↦ le_antisymm (le_inf hzx hzy) ?_, ?_⟩
  · exact (h.lift (homOfLE (inf_le_left : x ⊓ y ≤ x))
      (homOfLE (inf_le_right : x ⊓ y ≤ y)) (Subsingleton.elim _ _)).le
  · rintro rfl; exact isPullback_inf hxb hyb

end LatticeSquares

end Limits

open Limits

namespace TransferSystem

section LatticeColimits

variable {L : Type*} [Lattice L]

/-- Every lattice admits all pushouts, realized by binary joins. -/
scoped instance (priority := 100) hasPushouts_of_lattice :
    Limits.HasPushouts L :=
  have {a x y : L} (f : a ⟶ x) (g : a ⟶ y) : HasColimit (span f g) :=
    (isPushout_sup f.le g.le).hasPushout
  hasPushouts_of_hasColimit_span L

/-- Every lattice admits all pullbacks, realized by binary meets. -/
scoped instance (priority := 100) hasPullbacks_of_lattice :
    Limits.HasPullbacks L :=
  have {x y b : L} (f : x ⟶ b) (g : y ⟶ b) : HasLimit (cospan f g) :=
    (isPullback_inf f.le g.le).hasPullback
  hasPullbacks_of_hasLimit_cospan L

end LatticeColimits

end TransferSystem

namespace MorphismProperty

/-- Pushout hull membership on a lattice `L` via joins. -/
@[grind =]
theorem pushouts_homOfLE_iff {L : Type*} [Lattice L] (S : MorphismProperty L)
    {p q : L} (hpq : p ≤ q) :
    S.pushouts (homOfLE hpq) ↔
      ∃ x y : L, ∃ hxy : x ≤ y, S (homOfLE hxy) ∧ x ≤ p ∧ q = p ⊔ y := by
  constructor
  · rintro ⟨x, y, f, g₁, g₂, hf, hsq⟩
    exact ⟨x, y, f.le, hf, g₁.le, (isPushout_iff_eq_sup g₁.le f.le hpq g₂.le).mp hsq⟩
  · rintro ⟨x, y, hxy, hf, hxp, rfl⟩
    exact ⟨x, y, homOfLE hxy, homOfLE hxp, homOfLE le_sup_right, hf, isPushout_sup hxp hxy⟩

/-- Pullback hull membership on a lattice `L` via meets. -/
@[grind =]
theorem pullbacks_homOfLE_iff {L : Type*} [Lattice L] (S : MorphismProperty L)
    {p q : L} (hpq : p ≤ q) :
    S.pullbacks (homOfLE hpq) ↔
      ∃ x y : L, ∃ hxy : x ≤ y, S (homOfLE hxy) ∧ q ≤ y ∧ p = x ⊓ q := by
  constructor
  · rintro ⟨x, y, f, g₁, g₂, hf, hsq⟩
    exact ⟨x, y, f.le, hf, g₂.le, (isPullback_iff_eq_inf g₁.le hpq f.le g₂.le).mp hsq⟩
  · rintro ⟨x, y, hxy, hf, hqy, rfl⟩
    exact ⟨x, y, homOfLE hxy, homOfLE inf_le_left, homOfLE hqy, hf, isPullback_inf hxy hqy⟩

end MorphismProperty

section ShortArrowsAndModularity

/-- A morphism `f` is a short arrow (`IsShortArrow`) if it is not an isomorphism and every
factorization `g ≫ h = f` forces `g` or `h` to be an isomorphism. -/
@[expose]
def IsShortArrow {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ¬ IsIso f ∧ ∀ ⦃Z : C⦄ (g : X ⟶ Z) (h : Z ⟶ Y), g ≫ h = f → IsIso g ∨ IsIso h

/-- Definitional unfolding of `IsShortArrow`. -/
lemma isShortArrow_def {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) :
    IsShortArrow f =
      (¬ IsIso f ∧ ∀ ⦃Z : C⦄ (g : X ⟶ Z) (h : Z ⟶ Y), g ≫ h = f → IsIso g ∨ IsIso h) := rfl

@[grind =]
lemma isShortArrow_iff {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) :
    IsShortArrow f ↔
      ¬ IsIso f ∧ ∀ ⦃Z : C⦄ (g : X ⟶ Z) (h : Z ⟶ Y), g ≫ h = f → IsIso g ∨ IsIso h := Iff.rfl

/-- Opposite-category transfer for `IsShortArrow`. -/
theorem IsShortArrow.op {C : Type*} [Category* C] {X Y : C} {f : X ⟶ Y}
    (hf : IsShortArrow f) : IsShortArrow f.op := by
  refine ⟨fun _ ↦ hf.1 (isIso_of_op f), fun _ g h hfac ↦ ?_⟩
  rcases hf.2 h.unop g.unop (Quiver.Hom.op_inj hfac) with hh | hg
  · exact Or.inr (inferInstanceAs (IsIso h.unop.op))
  · exact Or.inl (inferInstanceAs (IsIso g.unop.op))

/-- Unop transfer for `IsShortArrow`. -/
theorem IsShortArrow.unop {C : Type*} [Category* C] {X Y : Cᵒᵖ} {f : X ⟶ Y}
    (hf : IsShortArrow f) : IsShortArrow f.unop := by
  refine ⟨fun _ ↦ hf.1 (inferInstanceAs (IsIso f.unop.op)), fun _ g h hfac ↦ ?_⟩
  rcases hf.2 h.op g.op (Quiver.Hom.unop_inj hfac) with hh | hg
  · exact Or.inr (isIso_of_op h)
  · exact Or.inl (isIso_of_op g)

@[simp, grind =]
theorem isShortArrow_op_iff {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) :
    IsShortArrow f.op ↔ IsShortArrow f := ⟨IsShortArrow.unop, IsShortArrow.op⟩

@[simp, grind =]
theorem isShortArrow_unop_iff {C : Type*} [Category* C] {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    IsShortArrow f.unop ↔ IsShortArrow f := ⟨IsShortArrow.op, IsShortArrow.unop⟩

/-- On a partial order `P`, `homOfLE h : x ⟶ y` is a short arrow iff `x ⋖ y`. -/
@[simp, grind =]
theorem isShortArrow_homOfLE_iff {P : Type*} [PartialOrder P] {x y : P} (h : x ≤ y) :
    IsShortArrow (homOfLE h) ↔ x ⋖ y := by
  rw [isShortArrow_iff, PartialOrder.isIso_iff_eq, covBy_iff_lt_and_eq_or_eq, lt_iff_le_and_ne]
  refine ⟨fun ⟨hne, hfac⟩ ↦ ⟨⟨h, hne⟩, fun z hxz hzy ↦ ?_⟩,
    fun ⟨⟨_, hne⟩, hcov⟩ ↦ ⟨hne, fun z g k _ ↦ ?_⟩⟩
  · rcases hfac (homOfLE hxz) (homOfLE hzy) (Subsingleton.elim _ _) with hg | hk
    · exact Or.inl ((PartialOrder.isIso_iff_eq _).mp hg).symm
    · exact Or.inr ((PartialOrder.isIso_iff_eq _).mp hk)
  · exact (hcov z g.le k.le).imp (fun hzx ↦ (PartialOrder.isIso_iff_eq _).mpr hzx.symm)
      (fun hzy ↦ (PartialOrder.isIso_iff_eq _).mpr hzy)

/-- A lattice `L` is upper modular iff every non-isomorphic pushout of a short arrow is short. -/
theorem isUpperModularLattice_iff_pushout_isShortArrow (L : Type*) [Lattice L] :
    IsUpperModularLattice L ↔
      ∀ ⦃a b c d : L⦄ (g : a ⟶ c) (f : a ⟶ b) (f' : c ⟶ d) (g' : b ⟶ d),
        IsPushout g f f' g' → IsShortArrow f → ¬ IsIso f' → IsShortArrow f' := by
  constructor
  · intro _ a b c d g f f' g' hsq hf hnf'
    have hd : d = c ⊔ b := (isPushout_iff_eq_sup g.le f.le f'.le g'.le).mp hsq
    have hab : a ⋖ b := (isShortArrow_homOfLE_iff f.le).mp hf
    have hcd : c ≠ d := mt (PartialOrder.isIso_iff_eq f').mpr hnf'
    have hbc : b ⊓ c = a := (hab.eq_or_eq (le_inf f.le g.le) inf_le_left).resolve_right
      fun h ↦ hcd (hd.trans (sup_eq_left.mpr (inf_eq_left.mp h))).symm
    have hcov : c ⋖ b ⊔ c := covBy_sup_of_inf_covBy_left (hbc.symm ▸ hab)
    rw [sup_comm, ← hd] at hcov
    exact (isShortArrow_homOfLE_iff f'.le).mpr hcov
  · intro H
    refine ⟨fun {x y} hcov ↦ ?_⟩
    have hnf' : ¬ IsIso (homOfLE (le_sup_left : y ≤ y ⊔ x)) := fun h ↦
      hcov.ne (inf_eq_left.mpr (le_sup_right.trans ((PartialOrder.isIso_iff_eq _).mp h).symm.le))
    have hf' := H _ _ _ _ (isPushout_sup (inf_le_right : x ⊓ y ≤ y) inf_le_left)
      ((isShortArrow_homOfLE_iff inf_le_left).mpr hcov) hnf'
    exact sup_comm y x ▸ (isShortArrow_homOfLE_iff le_sup_left).mp hf'

/-- A lattice `L` is lower modular iff every non-isomorphic pullback of a short arrow is short. -/
theorem isLowerModularLattice_iff_pullback_isShortArrow (L : Type*) [Lattice L] :
    IsLowerModularLattice L ↔
      ∀ ⦃a b c d : L⦄ (f' : a ⟶ c) (g' : a ⟶ b) (g : c ⟶ d) (f : b ⟶ d),
        IsPullback f' g' g f → IsShortArrow g → ¬ IsIso g' → IsShortArrow g' := by
  constructor
  · intro _ a b c d f' g' g f hsq hg hng'
    have ha : a = c ⊓ b := (isPullback_iff_eq_inf f'.le g'.le g.le f.le).mp hsq
    have hcd : c ⋖ d := (isShortArrow_homOfLE_iff g.le).mp hg
    have hab : a ≠ b := mt (PartialOrder.isIso_iff_eq g').mpr hng'
    have hcb : c ⊔ b = d := (hcd.eq_or_eq le_sup_left (sup_le g.le f.le)).resolve_left
      fun h ↦ hab (ha.trans (inf_eq_right.mpr (sup_eq_left.mp h)))
    have hcov : c ⊓ b ⋖ b := inf_covBy_of_covBy_sup_left (hcb.symm ▸ hcd)
    exact (isShortArrow_homOfLE_iff g'.le).mpr (ha.symm ▸ hcov)
  · intro H
    refine ⟨fun {x y} hcov ↦ ?_⟩
    have hng' : ¬ IsIso (homOfLE (inf_le_right : x ⊓ y ≤ y)) := fun h ↦
      hcov.ne (sup_eq_left.mpr (((PartialOrder.isIso_iff_eq _).mp h) ▸ inf_le_left)).symm
    exact (isShortArrow_homOfLE_iff inf_le_right).mp
      (H _ _ _ _ (isPullback_inf (le_sup_left : x ≤ x ⊔ y) le_sup_right)
        ((isShortArrow_homOfLE_iff le_sup_left).mpr hcov) hng')

private def IsPentagonTuple {L : Type*} [Lattice L] (p u w a t : L) : Prop :=
  u < w ∧ u ⊔ a = t ∧ w ⊔ a = t ∧ u ⊓ a = p ∧ w ⊓ a = p

/-- A finite lattice `L` is modular if and only if it is both upper modular and lower modular. -/
theorem isModularLattice_iff_isUpperModularLattice_and_isLowerModularLattice
    (L : Type*) [Lattice L] [Finite L] :
    IsModularLattice L ↔ IsUpperModularLattice L ∧ IsLowerModularLattice L := by
  refine ⟨fun h ↦ ⟨@IsModularLattice.to_isUpperModularLattice L _ h,
      @IsModularLattice.to_isLowerModularLattice L _ h⟩, fun ⟨_, _⟩ ↦ ?_⟩
  by_contra hnotmod
  have hex : ∃ t : L, ∃ p u w a : L, IsPentagonTuple p u w a t := by
    have hnot : ¬ ∀ {x : L} (a : L) {z : L}, x ≤ z → (x ⊔ a) ⊓ z ≤ x ⊔ a ⊓ z :=
      fun hall ↦ hnotmod ⟨hall⟩
    push Not at hnot
    obtain ⟨x, a, z, hxz, hnle⟩ := hnot
    refine ⟨x ⊔ a, a ⊓ z, x ⊔ a ⊓ z, (x ⊔ a) ⊓ z, a,
      lt_of_le_not_ge (sup_le (le_inf le_sup_left hxz) (inf_le_inf_right z le_sup_right)) hnle,
      le_antisymm (sup_le (sup_le le_sup_left (inf_le_left.trans le_sup_right)) le_sup_right)
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right),
      le_antisymm (sup_le inf_le_left le_sup_right)
        (sup_le (le_sup_of_le_left (le_inf le_sup_left hxz)) le_sup_right),
      le_antisymm (le_inf inf_le_right (inf_le_of_left_le (sup_le hxz inf_le_right)))
        (le_inf le_sup_right inf_le_left),
      le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
        (le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right) inf_le_left)⟩
  let Tset : Set L := { t | ∃ p u w a : L, IsPentagonTuple p u w a t }
  let t : L := wellFounded_lt.min Tset hex
  have ht_mem : t ∈ Tset := wellFounded_lt.min_mem Tset hex
  let Pset : Set L := { p | ∃ u w a : L, IsPentagonTuple p u w a t }
  let p : L := wellFounded_gt.min Pset ht_mem
  obtain ⟨u, w, a, huw, huat, hwat, huap, hwap⟩ : ∃ u w a : L, IsPentagonTuple p u w a t :=
    wellFounded_gt.min_mem Pset ht_mem
  have hpa : p < a := by
    refine lt_of_le_of_ne (huap ▸ inf_le_right) fun hpa_eq ↦ huw.not_ge ?_
    have hau : a ≤ u := hpa_eq ▸ huap ▸ inf_le_left
    exact le_sup_left.trans ((hwat.trans huat.symm).trans (sup_eq_left.mpr hau)).le
  let Bset : Set L := { b | p < b ∧ b ≤ a }
  have hBne : Bset.Nonempty := ⟨a, hpa, le_rfl⟩
  let b₁ : L := wellFounded_lt.min Bset hBne
  obtain ⟨hpb₁, hb₁a⟩ : p < b₁ ∧ b₁ ≤ a := wellFounded_lt.min_mem Bset hBne
  have hcov_pb₁ : p ⋖ b₁ :=
    ⟨hpb₁, fun c hpc hcb₁ ↦ wellFounded_lt.not_lt_min Bset ⟨hpc, hcb₁.le.trans hb₁a⟩ hcb₁⟩
  let u₁ : L := u ⊔ b₁
  let w₁ : L := w ⊔ b₁
  have hb₁u : b₁ ⊓ u = p :=
    le_antisymm ((inf_le_inf_right u hb₁a).trans (inf_comm a u ▸ huap.le))
      (le_inf hpb₁.le (huap ▸ inf_le_left))
  have hb₁w : b₁ ⊓ w = p :=
    le_antisymm ((inf_le_inf_right w hb₁a).trans (inf_comm a w ▸ hwap.le))
      (le_inf hpb₁.le (hwap ▸ inf_le_left))
  have hcov_uu₁ : u ⋖ u₁ := by
    change u ⋖ u ⊔ b₁; rw [sup_comm]; exact covBy_sup_of_inf_covBy_left (hb₁u.symm ▸ hcov_pb₁)
  have hcov_ww₁ : w ⋖ w₁ := by
    change w ⋖ w ⊔ b₁; rw [sup_comm]; exact covBy_sup_of_inf_covBy_left (hb₁w.symm ▸ hcov_pb₁)
  have hu₁w₁ : u₁ < w₁ := by
    refine lt_of_le_of_ne (sup_le_sup_right huw.le b₁) fun heq ↦ ?_
    rcases hcov_uu₁.eq_or_eq huw.le (le_sup_left.trans heq.symm.le) with rfl | hwu₁
    · exact huw.false
    · exact hpb₁.not_ge (hwap ▸ le_inf ((le_sup_right : b₁ ≤ u₁).trans hwu₁.symm.le) hb₁a)
  have hu₁at : u₁ ⊔ a = t := by rw [sup_assoc, sup_eq_right.mpr hb₁a, huat]
  have hw₁at : w₁ ⊔ a = t := by rw [sup_assoc, sup_eq_right.mpr hb₁a, hwat]
  let u₂ : L := u₁ ⊓ a
  let w₂ : L := w₁ ⊓ a
  have hb₁u₂ : b₁ ≤ u₂ := le_inf le_sup_right hb₁a
  by_cases h₂ : u₂ = w₂
  · exact wellFounded_gt.not_lt_min Pset ⟨u₁, w₁, a, hu₁w₁, hu₁at, hw₁at, rfl, h₂.symm⟩
      (hpb₁.trans_le hb₁u₂)
  · have hu₂w₂ : u₂ < w₂ := lt_of_le_of_ne (inf_le_inf_right a hu₁w₁.le) h₂
    have hu₂w_sup : u₂ ⊔ w = w₁ :=
      le_antisymm (sup_le (inf_le_left.trans hu₁w₁.le) le_sup_left)
        (sup_le le_sup_right (hb₁u₂.trans le_sup_left))
    have hw₁_mem : w₁ ∈ Tset :=
      ⟨p, u₂, w₂, w, hu₂w₂, hu₂w_sup,
        le_antisymm (sup_le inf_le_left le_sup_left) (hu₂w_sup ▸ sup_le_sup_right hu₂w₂.le w),
        le_antisymm ((inf_le_inf_right w inf_le_right).trans (inf_comm a w ▸ hwap.le))
          (le_inf (hpb₁.le.trans hb₁u₂) (hwap ▸ inf_le_left)),
        le_antisymm ((inf_le_inf_right w inf_le_right).trans (inf_comm a w ▸ hwap.le))
          (le_inf (hpb₁.le.trans (hb₁u₂.trans hu₂w₂.le)) (hwap ▸ inf_le_left))⟩
    have hw₁_le : w₁ ≤ t :=
      sup_le (le_sup_left.trans hwat.le) (hb₁a.trans (le_sup_right.trans hwat.le))
    have hw₁t : w₁ = t :=
      (eq_or_lt_of_le hw₁_le).resolve_right (wellFounded_lt.not_lt_min Tset hw₁_mem)
    have hcov_pa : p ⋖ a := hwap ▸ inf_covBy_of_covBy_sup_left (hwat ▸ hw₁t ▸ hcov_ww₁)
    rcases hcov_pa.eq_or_eq hpb₁.le hb₁a with hb₁p | hb₁a_eq
    · exact hpb₁.ne hb₁p.symm
    · have hu₁t : u₁ = t := by simp only [u₁, hb₁a_eq, huat]
      have hw₁t' : w₁ = t := by simp only [w₁, hb₁a_eq, hwat]
      exact hu₁w₁.ne (hu₁t.trans hw₁t'.symm)

/-- A finite lattice `L` is modular iff both pushouts and pullbacks preserve short arrows. -/
theorem isModularLattice_iff_pushout_and_pullback_isShortArrow
    (L : Type*) [Lattice L] [Finite L] :
    IsModularLattice L ↔
      (∀ ⦃a b c d : L⦄ (g : a ⟶ c) (f : a ⟶ b) (f' : c ⟶ d) (g' : b ⟶ d),
        IsPushout g f f' g' → IsShortArrow f → ¬ IsIso f' → IsShortArrow f') ∧
      (∀ ⦃a b c d : L⦄ (f' : a ⟶ c) (g' : a ⟶ b) (g : c ⟶ d) (f : b ⟶ d),
        IsPullback f' g' g f → IsShortArrow g → ¬ IsIso g' → IsShortArrow g') := by
  rw [isModularLattice_iff_isUpperModularLattice_and_isLowerModularLattice,
    isUpperModularLattice_iff_pushout_isShortArrow,
    isLowerModularLattice_iff_pullback_isShortArrow]

end ShortArrowsAndModularity

/-! ### Part 2: Transfer and Cotransfer Subcategories, Complete Lattices, and Rubin's Formula -/

namespace MorphismProperty

section IsTransferAndCotransfer

variable {C : Type u} [Category.{v} C]

/-- Arbitrary intersections `sInf` preserve `IsStableUnderBaseChange`. -/
theorem IsStableUnderBaseChange.sInf {S : Set (MorphismProperty C)}
    (h : ∀ P ∈ S, P.IsStableUnderBaseChange) : (sInf S).IsStableUnderBaseChange where
  of_isPullback sq hg := by
    rw [sInf_iff] at hg ⊢
    exact fun P hP ↦ @IsStableUnderBaseChange.of_isPullback _ _ _ (h P hP) _ _ _ _ _ _ _ _ sq
      (hg P hP)

/-- Arbitrary intersections `sInf` preserve `IsStableUnderCobaseChange`. -/
theorem IsStableUnderCobaseChange.sInf {S : Set (MorphismProperty C)}
    (h : ∀ P ∈ S, P.IsStableUnderCobaseChange) : (sInf S).IsStableUnderCobaseChange where
  of_isPushout sq hf := by
    rw [sInf_iff] at hf ⊢
    exact fun P hP ↦ @IsStableUnderCobaseChange.of_isPushout _ _ _ (h P hP) _ _ _ _ _ _ _ _ sq
      (hf P hP)

end IsTransferAndCotransfer

end MorphismProperty

namespace TransferSystem

section IsTransferAndCotransfer

variable {C : Type u} [Category.{v} C]

/-- Indexed intersections `iInf` preserve `IsStableUnderBaseChange`. -/
scoped instance isStableUnderBaseChange_iInf {ι : Sort*}
    {P : ι → MorphismProperty C} [∀ i, (P i).IsStableUnderBaseChange] :
    (⨅ i, P i).IsStableUnderBaseChange := by
  change (InfSet.sInf (Set.range P)).IsStableUnderBaseChange
  exact MorphismProperty.IsStableUnderBaseChange.sInf (by rintro _ ⟨i, rfl⟩; infer_instance)

/-- Indexed intersections `iInf` over any `Sort*` preserve `IsMultiplicative`. -/
scoped instance isMultiplicative_iInfSort {ι : Sort*}
    {P : ι → MorphismProperty C} [∀ i, (P i).IsMultiplicative] :
    (⨅ i, P i).IsMultiplicative := by
  change (InfSet.sInf (Set.range P)).IsMultiplicative
  exact MorphismProperty.IsMultiplicative.sInf (by rintro _ ⟨i, rfl⟩; infer_instance)

/-- Indexed intersections `iInf` preserve `IsStableUnderCobaseChange`. -/
scoped instance isStableUnderCobaseChange_iInf {ι : Sort*}
    {P : ι → MorphismProperty C} [∀ i, (P i).IsStableUnderCobaseChange] :
    (⨅ i, P i).IsStableUnderCobaseChange := by
  change (InfSet.sInf (Set.range P)).IsStableUnderCobaseChange
  exact MorphismProperty.IsStableUnderCobaseChange.sInf (by rintro _ ⟨i, rfl⟩; infer_instance)

/-- Binary joins preserve `IsStableUnderBaseChange`. -/
scoped instance isStableUnderBaseChange_sup
    {P Q : MorphismProperty C} [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange] :
    (P ⊔ Q).IsStableUnderBaseChange where
  of_isPullback sq hg := hg.imp (P.of_isPullback sq) (Q.of_isPullback sq)

/-- Binary joins preserve `IsStableUnderCobaseChange`. -/
scoped instance isStableUnderCobaseChange_sup
    {P Q : MorphismProperty C} [P.IsStableUnderCobaseChange] [Q.IsStableUnderCobaseChange] :
    (P ⊔ Q).IsStableUnderCobaseChange where
  of_isPushout sq hf := hf.imp (P.of_isPushout sq) (Q.of_isPushout sq)

end IsTransferAndCotransfer

end TransferSystem

open scoped TransferSystem

namespace MorphismProperty

section IsTransferAndCotransfer

variable {C : Type u} [Category.{v} C]

/-- A morphism property `T` on `C` is a transfer subcategory (`IsTransfer`) if it is multiplicative
and stable under base change along pullbacks. -/
class IsTransfer (T : MorphismProperty C) : Prop where
  /-- Membership of identities and closure under composition. -/
  isMultiplicative : T.IsMultiplicative := by infer_instance
  /-- Closure under base change along pullback squares. -/
  isStableUnderBaseChange : T.IsStableUnderBaseChange := by infer_instance

attribute [instance] IsTransfer.isMultiplicative IsTransfer.isStableUnderBaseChange

@[grind =]
lemma isTransfer_iff (T : MorphismProperty C) :
    IsTransfer T ↔ T.IsMultiplicative ∧ T.IsStableUnderBaseChange :=
  ⟨fun h ↦ ⟨h.isMultiplicative, h.isStableUnderBaseChange⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Propositional equality unfolding `PaperLib.CategoryTheory.MorphismProperty.IsTransfer`. -/
lemma isTransfer_def (T : MorphismProperty C) :
    IsTransfer T = (T.IsMultiplicative ∧ T.IsStableUnderBaseChange) :=
  propext (isTransfer_iff T)

/-- Every transfer subcategory contains all isomorphisms via `IsPullback e e (𝟙 Y) (𝟙 Y)`. -/
theorem IsTransfer.isomorphisms_le (T : MorphismProperty C) [IsTransfer T] :
    isomorphisms C ≤ T := by
  intro _ Y e (_ : IsIso e)
  have sq : IsPullback e e (𝟙 Y) (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact T.of_isPullback sq (T.id_mem Y)

/-- Every transfer subcategory respects arrow isomorphisms. -/
theorem IsTransfer.respectsIso (T : MorphismProperty C) [IsTransfer T] : T.RespectsIso :=
  inferInstance

/-- A morphism property `K` on `C` is a cotransfer subcategory (`IsCotransfer`) if it is
multiplicative and stable under cobase change along pushouts. -/
class IsCotransfer (K : MorphismProperty C) : Prop where
  /-- Membership of identities and closure under composition. -/
  isMultiplicative : K.IsMultiplicative := by infer_instance
  /-- Closure under cobase change along pushout squares. -/
  isStableUnderCobaseChange : K.IsStableUnderCobaseChange := by infer_instance

attribute [instance] IsCotransfer.isMultiplicative IsCotransfer.isStableUnderCobaseChange

@[grind =]
lemma isCotransfer_iff (K : MorphismProperty C) :
    IsCotransfer K ↔ K.IsMultiplicative ∧ K.IsStableUnderCobaseChange :=
  ⟨fun h ↦ ⟨h.isMultiplicative, h.isStableUnderCobaseChange⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Propositional equality unfolding `PaperLib.CategoryTheory.MorphismProperty.IsCotransfer`. -/
lemma isCotransfer_def (K : MorphismProperty C) :
    IsCotransfer K = (K.IsMultiplicative ∧ K.IsStableUnderCobaseChange) :=
  propext (isCotransfer_iff K)

/-- Every cotransfer subcategory contains all isomorphisms via `IsPushout (𝟙 X) (𝟙 X) e e`. -/
theorem IsCotransfer.isomorphisms_le (K : MorphismProperty C) [IsCotransfer K] :
    isomorphisms C ≤ K := by
  intro X _ e (_ : IsIso e)
  have sq : IsPushout (𝟙 X) (𝟙 X) e e := IsPushout.of_horiz_isIso ⟨by simp⟩
  exact K.of_isPushout sq (K.id_mem X)

/-- Every cotransfer subcategory respects arrow isomorphisms. -/
theorem IsCotransfer.respectsIso (K : MorphismProperty C) [IsCotransfer K] : K.RespectsIso :=
  inferInstance

/-- `isomorphisms C` is a transfer subcategory. -/
instance instIsTransferIsomorphisms : IsTransfer (isomorphisms C) where

/-- `isomorphisms C` is a cotransfer subcategory. -/
instance instIsCotransferIsomorphisms : IsCotransfer (isomorphisms C) where

/-- `⊤` is a transfer subcategory. -/
instance instIsTransferTop : IsTransfer (⊤ : MorphismProperty C) where

/-- `⊤` is a cotransfer subcategory. -/
instance instIsCotransferTop : IsCotransfer (⊤ : MorphismProperty C) where

/-- Binary meets of transfer subcategories are transfer subcategories. -/
instance instIsTransferInf {T₁ T₂ : MorphismProperty C} [IsTransfer T₁] [IsTransfer T₂] :
    IsTransfer (T₁ ⊓ T₂) where

/-- Binary meets of cotransfer subcategories are cotransfer subcategories. -/
instance instIsCotransferInf {K₁ K₂ : MorphismProperty C} [IsCotransfer K₁] [IsCotransfer K₂] :
    IsCotransfer (K₁ ⊓ K₂) where

/-- Indexed intersections of transfer subcategories are transfer subcategories. -/
instance instIsTransferIInf {ι : Type*} {T : ι → MorphismProperty C}
    [∀ i, IsTransfer (T i)] : IsTransfer (⨅ i, T i) where

/-- Indexed intersections of cotransfer subcategories are cotransfer subcategories. -/
instance instIsCotransferIInf {ι : Type*} {K : ι → MorphismProperty C}
    [∀ i, IsCotransfer (K i)] : IsCotransfer (⨅ i, K i) where

/-- Arbitrary `sInf` intersections of transfer subcategories are transfer subcategories. -/
theorem IsTransfer.sInf {S : Set (MorphismProperty C)} (h : ∀ T ∈ S, IsTransfer T) :
    IsTransfer (sInf S) where
  isMultiplicative := IsMultiplicative.sInf fun T hT ↦ (h T hT).isMultiplicative
  isStableUnderBaseChange :=
    IsStableUnderBaseChange.sInf fun T hT ↦ (h T hT).isStableUnderBaseChange

/-- Arbitrary `sInf` intersections of cotransfer subcategories are cotransfer subcategories. -/
theorem IsCotransfer.sInf {S : Set (MorphismProperty C)} (h : ∀ K ∈ S, IsCotransfer K) :
    IsCotransfer (sInf S) where
  isMultiplicative := IsMultiplicative.sInf fun K hK ↦ (h K hK).isMultiplicative
  isStableUnderCobaseChange :=
    IsStableUnderCobaseChange.sInf fun K hK ↦ (h K hK).isStableUnderCobaseChange

/-- Passing to `Cᵒᵖ` sends a transfer subcategory `T` to a cotransfer subcategory `T.op`. -/
instance instIsCotransferOp (T : MorphismProperty C) [IsTransfer T] : IsCotransfer T.op where

/-- Passing to `Cᵒᵖ` sends a cotransfer subcategory `K` to a transfer subcategory `K.op`. -/
instance instIsTransferOp (K : MorphismProperty C) [IsCotransfer K] : IsTransfer K.op where

/-- Passing from `Cᵒᵖ` sends a transfer subcategory `T` to a cotransfer subcategory `T.unop`. -/
instance instIsCotransferUnop (T : MorphismProperty Cᵒᵖ) [IsTransfer T] : IsCotransfer T.unop where

/-- Passing from `Cᵒᵖ` sends a cotransfer subcategory `K` to a transfer subcategory `K.unop`. -/
instance instIsTransferUnop (K : MorphismProperty Cᵒᵖ) [IsCotransfer K] : IsTransfer K.unop where

@[grind =]
theorem isCotransfer_op_iff (T : MorphismProperty C) :
    IsCotransfer T.op ↔ IsTransfer T :=
  ⟨fun h ↦ @instIsTransferUnop _ _ T.op h, fun _ ↦ inferInstance⟩

@[grind =]
theorem isTransfer_op_iff (K : MorphismProperty C) :
    IsTransfer K.op ↔ IsCotransfer K :=
  ⟨fun h ↦ @instIsCotransferUnop _ _ K.op h, fun _ ↦ inferInstance⟩

@[grind =]
theorem isCotransfer_unop_iff (T : MorphismProperty Cᵒᵖ) :
    IsCotransfer T.unop ↔ IsTransfer T :=
  ⟨fun h ↦ @instIsTransferOp _ _ T.unop h, fun _ ↦ inferInstance⟩

@[grind =]
theorem isTransfer_unop_iff (K : MorphismProperty Cᵒᵖ) :
    IsTransfer K.unop ↔ IsCotransfer K :=
  ⟨fun h ↦ @instIsCotransferOp _ _ K.unop h, fun _ ↦ inferInstance⟩

end IsTransferAndCotransfer

end MorphismProperty

section BundledTransferAndCotransfer

/-- A bundled transfer subcategory (`TransferSubcategory C`) on a category `C`. -/
@[ext]
structure TransferSubcategory (C : Type u) [Category.{v} C] where
  /-- Underlying morphism property of the transfer subcategory. -/
  toMorphismProperty : MorphismProperty C
  /-- Membership of identities and closure under composition. -/
  isMultiplicative' : toMorphismProperty.IsMultiplicative := by infer_instance
  /-- Closure under base change along pullback squares. -/
  isStableUnderBaseChange' : toMorphismProperty.IsStableUnderBaseChange := by infer_instance

/-- A bundled cotransfer subcategory (`CotransferSubcategory C`) on a category `C`. -/
@[ext]
structure CotransferSubcategory (C : Type u) [Category.{v} C] where
  /-- Underlying morphism property of the cotransfer subcategory. -/
  toMorphismProperty : MorphismProperty C
  /-- Membership of identities and closure under composition. -/
  isMultiplicative' : toMorphismProperty.IsMultiplicative := by infer_instance
  /-- Closure under cobase change along pushout squares. -/
  isStableUnderCobaseChange' : toMorphismProperty.IsStableUnderCobaseChange := by infer_instance

namespace TransferSubcategory

variable {C : Type u} [Category.{v} C]

/-- `toMorphismProperty` is injective on `TransferSubcategory C`. -/
theorem toMorphismProperty_injective : Function.Injective (toMorphismProperty (C := C)) :=
  fun _ _ ↦ TransferSubcategory.ext

/-- Multiplicativity instance on `T.toMorphismProperty`. -/
instance instIsMultiplicative (T : TransferSubcategory C) :
    T.toMorphismProperty.IsMultiplicative := T.isMultiplicative'

/-- Base-change stability instance on `T.toMorphismProperty`. -/
instance instIsStableUnderBaseChange (T : TransferSubcategory C) :
    T.toMorphismProperty.IsStableUnderBaseChange := T.isStableUnderBaseChange'

/-- `IsTransfer` instance on `T.toMorphismProperty`. -/
instance instIsTransfer (T : TransferSubcategory C) :
    MorphismProperty.IsTransfer T.toMorphismProperty where

end TransferSubcategory

namespace CotransferSubcategory

variable {C : Type u} [Category.{v} C]

/-- `toMorphismProperty` is injective on `CotransferSubcategory C`. -/
theorem toMorphismProperty_injective : Function.Injective (toMorphismProperty (C := C)) :=
  fun _ _ ↦ CotransferSubcategory.ext

/-- Multiplicativity instance on `K.toMorphismProperty`. -/
instance instIsMultiplicative (K : CotransferSubcategory C) :
    K.toMorphismProperty.IsMultiplicative := K.isMultiplicative'

/-- Cobase-change stability instance on `K.toMorphismProperty`. -/
instance instIsStableUnderCobaseChange (K : CotransferSubcategory C) :
    K.toMorphismProperty.IsStableUnderCobaseChange := K.isStableUnderCobaseChange'

/-- `IsCotransfer` instance on `K.toMorphismProperty`. -/
instance instIsCotransfer (K : CotransferSubcategory C) :
    MorphismProperty.IsCotransfer K.toMorphismProperty where

end CotransferSubcategory

namespace MorphismProperty

/-- The smallest bundled transfer subcategory on `C` containing `S : MorphismProperty C`. -/
@[expose]
def transferClosure {C : Type u} [Category.{v} C]
    (S : MorphismProperty C) : TransferSubcategory C where
  toMorphismProperty := ⨅ (T : TransferSubcategory C) (_ : S ≤ T.toMorphismProperty),
    T.toMorphismProperty

/-- Every generating morphism property `S` is contained in `transferClosure S`. -/
theorem le_transferClosure {C : Type u} [Category.{v} C] (S : MorphismProperty C) :
    S ≤ (transferClosure S).toMorphismProperty :=
  le_iInf₂ fun _ hT ↦ hT

/-- Monotone upper-bound elimination for `MorphismProperty.transferClosure`. -/
theorem transferClosure_toMorphismProperty_le {C : Type u} [Category.{v} C]
    {S : MorphismProperty C} {T : TransferSubcategory C} (h : S ≤ T.toMorphismProperty) :
    (transferClosure S).toMorphismProperty ≤ T.toMorphismProperty :=
  iInf₂_le (f := fun (U : TransferSubcategory C) (_ : S ≤ U.toMorphismProperty) ↦
    U.toMorphismProperty) T h

/-- The smallest bundled cotransfer subcategory on `C` containing `S : MorphismProperty C`. -/
@[expose]
def cotransferClosure {C : Type u} [Category.{v} C]
    (S : MorphismProperty C) : CotransferSubcategory C where
  toMorphismProperty := ⨅ (K : CotransferSubcategory C) (_ : S ≤ K.toMorphismProperty),
    K.toMorphismProperty

/-- Every generating morphism property `S` is contained in `cotransferClosure S`. -/
theorem le_cotransferClosure {C : Type u} [Category.{v} C] (S : MorphismProperty C) :
    S ≤ (cotransferClosure S).toMorphismProperty :=
  le_iInf₂ fun _ hK ↦ hK

/-- Monotone upper-bound elimination for `MorphismProperty.cotransferClosure`. -/
theorem cotransferClosure_toMorphismProperty_le {C : Type u} [Category.{v} C]
    {S : MorphismProperty C} {K : CotransferSubcategory C} (h : S ≤ K.toMorphismProperty) :
    (cotransferClosure S).toMorphismProperty ≤ K.toMorphismProperty :=
  iInf₂_le (f := fun (U : CotransferSubcategory C) (_ : S ≤ U.toMorphismProperty) ↦
    U.toMorphismProperty) K h

end MorphismProperty

namespace TransferSubcategory

variable {C : Type u} [Category.{v} C]

/-- Complete lattice structure on `TransferSubcategory C` for any category `C`. -/
instance instCompleteLattice : CompleteLattice (TransferSubcategory C) where
  le T₁ T₂ := T₁.toMorphismProperty ≤ T₂.toMorphismProperty
  le_refl T := le_refl T.toMorphismProperty
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := TransferSubcategory.ext (le_antisymm h₁ h₂)
  sup T₁ T₂ := MorphismProperty.transferClosure (T₁.toMorphismProperty ⊔ T₂.toMorphismProperty)
  le_sup_left T₁ T₂ := (le_sup_left : T₁.toMorphismProperty ≤ _).trans
    (MorphismProperty.le_transferClosure (T₁.toMorphismProperty ⊔ T₂.toMorphismProperty))
  le_sup_right T₁ T₂ := (le_sup_right : T₂.toMorphismProperty ≤ _).trans
    (MorphismProperty.le_transferClosure (T₁.toMorphismProperty ⊔ T₂.toMorphismProperty))
  sup_le _ _ _ h₁ h₂ := MorphismProperty.transferClosure_toMorphismProperty_le (sup_le h₁ h₂)
  inf T₁ T₂ := { toMorphismProperty := T₁.toMorphismProperty ⊓ T₂.toMorphismProperty }
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  sSup S := MorphismProperty.transferClosure (⨆ T ∈ S, T.toMorphismProperty)
  isLUB_sSup S :=
    ⟨fun T hT ↦ (le_biSup (fun U : TransferSubcategory C ↦ U.toMorphismProperty) hT).trans
        (MorphismProperty.le_transferClosure _),
     fun _ h ↦ MorphismProperty.transferClosure_toMorphismProperty_le (iSup₂_le fun _ hU ↦ h hU)⟩
  sInf S := { toMorphismProperty := ⨅ T ∈ S, T.toMorphismProperty }
  isGLB_sInf S :=
    ⟨fun T hT ↦ iInf₂_le (f := fun (U : TransferSubcategory C) (_ : U ∈ S) ↦
        U.toMorphismProperty) T hT,
     fun B h ↦ (le_iInf₂ fun T hT ↦ h hT : B.toMorphismProperty ≤ ⨅ T ∈ S, T.toMorphismProperty)⟩
  top := { toMorphismProperty := ⊤ }
  le_top _ := le_top
  bot := { toMorphismProperty := MorphismProperty.isomorphisms C }
  bot_le T := MorphismProperty.IsTransfer.isomorphisms_le T.toMorphismProperty

lemma le_def {T₁ T₂ : TransferSubcategory C} :
    (T₁ ≤ T₂) = (T₁.toMorphismProperty ≤ T₂.toMorphismProperty) := rfl

@[simp, grind =]
lemma toMorphismProperty_le_iff {T₁ T₂ : TransferSubcategory C} :
    T₁.toMorphismProperty ≤ T₂.toMorphismProperty ↔ T₁ ≤ T₂ := Iff.rfl

@[simp, grind =]
lemma bot_toMorphismProperty :
    (⊥ : TransferSubcategory C).toMorphismProperty = MorphismProperty.isomorphisms C := rfl

@[simp, grind =]
lemma top_toMorphismProperty : (⊤ : TransferSubcategory C).toMorphismProperty = ⊤ := rfl

@[simp, grind =]
lemma inf_toMorphismProperty (T₁ T₂ : TransferSubcategory C) :
    (T₁ ⊓ T₂).toMorphismProperty = T₁.toMorphismProperty ⊓ T₂.toMorphismProperty := rfl

@[simp, grind =]
lemma sInf_toMorphismProperty (S : Set (TransferSubcategory C)) :
    (sInf S).toMorphismProperty = ⨅ T ∈ S, T.toMorphismProperty := rfl

/-- Underlying morphism property of a binary join `T₁ ⊔ T₂` of transfer subcategories. -/
theorem sup_toMorphismProperty (T₁ T₂ : TransferSubcategory C) :
    (T₁ ⊔ T₂).toMorphismProperty =
      (MorphismProperty.transferClosure
        (T₁.toMorphismProperty ⊔ T₂.toMorphismProperty)).toMorphismProperty := rfl

/-- Classical decidable equality on `TransferSubcategory C`. -/
noncomputable instance instDecidableEq : DecidableEq (TransferSubcategory C) :=
  Classical.decEq _

/-- On any finite preorder `L`, `TransferSubcategory L` is finite. -/
instance instFinite {L : Type*} [Preorder L] [Finite L] : Finite (TransferSubcategory L) :=
  Finite.of_injective (fun T (x y : L) (g : x ⟶ y) ↦ T.toMorphismProperty g) fun _ _ h ↦
    TransferSubcategory.ext <| MorphismProperty.ext _ _ fun x y g ↦
      iff_of_eq (congrFun (congrFun (congrFun h x) y) g)

/-- On any `Fintype` preorder `L`, `TransferSubcategory L` carries a `Fintype` instance. -/
noncomputable instance instFintype {L : Type*} [Preorder L] [Fintype L] :
    Fintype (TransferSubcategory L) :=
  Fintype.ofFinite (TransferSubcategory L)

end TransferSubcategory

namespace CotransferSubcategory

variable {C : Type u} [Category.{v} C]

/-- Complete lattice structure on `CotransferSubcategory C` for any category `C`. -/
instance instCompleteLattice : CompleteLattice (CotransferSubcategory C) where
  le K₁ K₂ := K₁.toMorphismProperty ≤ K₂.toMorphismProperty
  le_refl K := le_refl K.toMorphismProperty
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := CotransferSubcategory.ext (le_antisymm h₁ h₂)
  sup K₁ K₂ := MorphismProperty.cotransferClosure (K₁.toMorphismProperty ⊔ K₂.toMorphismProperty)
  le_sup_left K₁ K₂ := (le_sup_left : K₁.toMorphismProperty ≤ _).trans
    (MorphismProperty.le_cotransferClosure (K₁.toMorphismProperty ⊔ K₂.toMorphismProperty))
  le_sup_right K₁ K₂ := (le_sup_right : K₂.toMorphismProperty ≤ _).trans
    (MorphismProperty.le_cotransferClosure (K₁.toMorphismProperty ⊔ K₂.toMorphismProperty))
  sup_le _ _ _ h₁ h₂ := MorphismProperty.cotransferClosure_toMorphismProperty_le (sup_le h₁ h₂)
  inf K₁ K₂ := { toMorphismProperty := K₁.toMorphismProperty ⊓ K₂.toMorphismProperty }
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  sSup S := MorphismProperty.cotransferClosure (⨆ K ∈ S, K.toMorphismProperty)
  isLUB_sSup S :=
    ⟨fun K hK ↦ (le_biSup (fun U : CotransferSubcategory C ↦ U.toMorphismProperty) hK).trans
        (MorphismProperty.le_cotransferClosure _),
     fun _ h ↦ MorphismProperty.cotransferClosure_toMorphismProperty_le (iSup₂_le fun _ hU ↦ h hU)⟩
  sInf S := { toMorphismProperty := ⨅ K ∈ S, K.toMorphismProperty }
  isGLB_sInf S :=
    ⟨fun K hK ↦ iInf₂_le (f := fun (U : CotransferSubcategory C) (_ : U ∈ S) ↦
        U.toMorphismProperty) K hK,
     fun B h ↦
       (le_iInf₂ fun K hK ↦ h hK : B.toMorphismProperty ≤ ⨅ K ∈ S, K.toMorphismProperty)⟩
  top := { toMorphismProperty := ⊤ }
  le_top _ := le_top
  bot := { toMorphismProperty := MorphismProperty.isomorphisms C }
  bot_le K := MorphismProperty.IsCotransfer.isomorphisms_le K.toMorphismProperty

lemma le_def {K₁ K₂ : CotransferSubcategory C} :
    (K₁ ≤ K₂) = (K₁.toMorphismProperty ≤ K₂.toMorphismProperty) := rfl

@[simp, grind =]
lemma toMorphismProperty_le_iff {K₁ K₂ : CotransferSubcategory C} :
    K₁.toMorphismProperty ≤ K₂.toMorphismProperty ↔ K₁ ≤ K₂ := Iff.rfl

@[simp, grind =]
lemma bot_toMorphismProperty :
    (⊥ : CotransferSubcategory C).toMorphismProperty = MorphismProperty.isomorphisms C := rfl

@[simp, grind =]
lemma top_toMorphismProperty : (⊤ : CotransferSubcategory C).toMorphismProperty = ⊤ := rfl

@[simp, grind =]
lemma inf_toMorphismProperty (K₁ K₂ : CotransferSubcategory C) :
    (K₁ ⊓ K₂).toMorphismProperty = K₁.toMorphismProperty ⊓ K₂.toMorphismProperty := rfl

@[simp, grind =]
lemma sInf_toMorphismProperty (S : Set (CotransferSubcategory C)) :
    (sInf S).toMorphismProperty = ⨅ K ∈ S, K.toMorphismProperty := rfl

/-- Underlying morphism property of a binary join `K₁ ⊔ K₂` of cotransfer subcategories. -/
theorem sup_toMorphismProperty (K₁ K₂ : CotransferSubcategory C) :
    (K₁ ⊔ K₂).toMorphismProperty =
      (MorphismProperty.cotransferClosure
        (K₁.toMorphismProperty ⊔ K₂.toMorphismProperty)).toMorphismProperty := rfl

/-- Classical decidable equality on `CotransferSubcategory C`. -/
noncomputable instance instDecidableEq : DecidableEq (CotransferSubcategory C) :=
  Classical.decEq _

/-- On any finite preorder `L`, `CotransferSubcategory L` is finite. -/
instance instFinite {L : Type*} [Preorder L] [Finite L] : Finite (CotransferSubcategory L) :=
  Finite.of_injective (fun K (x y : L) (g : x ⟶ y) ↦ K.toMorphismProperty g) fun _ _ h ↦
    CotransferSubcategory.ext <| MorphismProperty.ext _ _ fun x y g ↦
      iff_of_eq (congrFun (congrFun (congrFun h x) y) g)

/-- On any `Fintype` preorder `L`, `CotransferSubcategory L` carries a `Fintype` instance. -/
noncomputable instance instFintype {L : Type*} [Preorder L] [Fintype L] :
    Fintype (CotransferSubcategory L) :=
  Fintype.ofFinite (CotransferSubcategory L)

end CotransferSubcategory

namespace MorphismProperty

section ClosureAPIAndRubin

variable {C : Type u} [Category.{v} C]

lemma transferClosure_def (S : MorphismProperty C) :
    transferClosure S = sInf { T : TransferSubcategory C | S ≤ T.toMorphismProperty } := rfl

/-- Universal property (Galois adjunction) of `MorphismProperty.transferClosure`. -/
@[simp, grind =]
theorem transferClosure_le_iff (S : MorphismProperty C) (T : TransferSubcategory C) :
    transferClosure S ≤ T ↔ S ≤ T.toMorphismProperty :=
  ⟨fun h ↦ (le_transferClosure S).trans h, transferClosure_toMorphismProperty_le⟩

/-- Monotonicity of `MorphismProperty.transferClosure`. -/
theorem transferClosure_mono : Monotone (transferClosure (C := C)) :=
  fun _ T h ↦ (transferClosure_le_iff _ _).mpr (h.trans (le_transferClosure T))

@[simp, grind =]
lemma transferClosure_toMorphismProperty_self (T : TransferSubcategory C) :
    transferClosure T.toMorphismProperty = T :=
  le_antisymm ((transferClosure_le_iff _ _).mpr le_rfl)
    (TransferSubcategory.toMorphismProperty_le_iff.mp (le_transferClosure T.toMorphismProperty))

lemma cotransferClosure_def (S : MorphismProperty C) :
    cotransferClosure S = sInf { K : CotransferSubcategory C | S ≤ K.toMorphismProperty } := rfl

/-- Universal property (Galois adjunction) of `MorphismProperty.cotransferClosure`. -/
@[simp, grind =]
theorem cotransferClosure_le_iff (S : MorphismProperty C) (K : CotransferSubcategory C) :
    cotransferClosure S ≤ K ↔ S ≤ K.toMorphismProperty :=
  ⟨fun h ↦ (le_cotransferClosure S).trans h, cotransferClosure_toMorphismProperty_le⟩

/-- Monotonicity of `MorphismProperty.cotransferClosure`. -/
theorem cotransferClosure_mono : Monotone (cotransferClosure (C := C)) :=
  fun _ T h ↦ (cotransferClosure_le_iff _ _).mpr (h.trans (le_cotransferClosure T))

@[simp, grind =]
lemma cotransferClosure_toMorphismProperty_self (K : CotransferSubcategory C) :
    cotransferClosure K.toMorphismProperty = K :=
  le_antisymm ((cotransferClosure_le_iff _ _).mpr le_rfl)
    (CotransferSubcategory.toMorphismProperty_le_iff.mp (le_cotransferClosure K.toMorphismProperty))

end ClosureAPIAndRubin

section RubinGeneration

/-- Base-change stability of `P.multiplicativeClosure` when
`isomorphisms C ≤ P.multiplicativeClosure` and `C` has pullbacks. -/
theorem isStableUnderBaseChange_multiplicativeClosure {C : Type u} [Category.{v} C]
    [HasPullbacks C] {P : MorphismProperty C} [P.IsStableUnderBaseChange]
    (hiso : isomorphisms C ≤ P.multiplicativeClosure) :
    P.multiplicativeClosure.IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hg := by
    induction hg generalizing X Y' with
    | of g hg₀ => exact .of g' (P.of_isPullback sq hg₀)
    | id _ =>
      have : IsIso g' := sq.isIso_snd_of_isIso
      exact hiso g' inferInstance
    | comp_of g₁ g₂ _ hg₂ ih =>
      let t := IsPullback.of_hasPullback g₂ f
      have hfac : t.lift (f' ≫ g₁) g' (by rw [Category.assoc, sq.w]) ≫ pullback.snd g₂ f = g' :=
        t.lift_snd _ _ _
      rw [← hfac]
      exact .comp_of _ _ (ih (sq.of_bot' t)) (P.of_isPullback t hg₂)

/-- Cobase-change stability of `P.multiplicativeClosure` when
`isomorphisms C ≤ P.multiplicativeClosure` and `C` has pushouts. -/
theorem isStableUnderCobaseChange_multiplicativeClosure {C : Type u} [Category.{v} C]
    [HasPushouts C] {P : MorphismProperty C} [P.IsStableUnderCobaseChange]
    (hiso : isomorphisms C ≤ P.multiplicativeClosure) :
    P.multiplicativeClosure.IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq hf := by
    rw [multiplicativeClosure_eq_multiplicativeClosure'] at hf ⊢
    induction hf generalizing B B' with
    | of f hf₀ => exact .of f' (P.of_isPushout sq hf₀)
    | id _ =>
      have : IsIso f' := sq.isIso_inl_of_isIso
      rw [← multiplicativeClosure_eq_multiplicativeClosure']
      exact hiso f' inferInstance
    | of_comp f₁ f₂ hf₁ _ ih =>
      let t := (IsPushout.of_hasPushout f₁ g).flip
      have hfac : pushout.inr f₁ g ≫ t.desc f' (f₂ ≫ g') (by rw [sq.w, Category.assoc]) = f' :=
        t.inl_desc _ _ _
      rw [← hfac]
      exact .of_comp _ _ (P.of_isPushout t hf₁) (ih (sq.of_top' t))

/-- Rubin's generation formula on an arbitrary category `C` with pullbacks:
`(transferClosure S).toMorphismProperty = (S.pullbacks ⊔ isomorphisms C).multiplicativeClosure`. -/
theorem transferClosure_toMorphismProperty_eq_sup_isomorphisms {C : Type u} [Category.{v} C]
    [HasPullbacks C] (S : MorphismProperty C) :
    (transferClosure S).toMorphismProperty =
      (S.pullbacks ⊔ isomorphisms C).multiplicativeClosure := by
  let M : MorphismProperty C := (S.pullbacks ⊔ isomorphisms C).multiplicativeClosure
  have hbc : M.IsStableUnderBaseChange :=
    isStableUnderBaseChange_multiplicativeClosure (le_sup_right.trans (le_multiplicativeClosure _))
  let T_M : TransferSubcategory C := { toMorphismProperty := M }
  refine le_antisymm ((transferClosure_le_iff S T_M).mpr
    ((S.le_pullbacks.trans le_sup_left).trans (le_multiplicativeClosure _))) ?_
  rw [multiplicativeClosure_le_iff]
  exact sup_le ((pullbacks_monotone (le_transferClosure S)).trans
      (transferClosure S).toMorphismProperty.pullbacks_le)
    (IsTransfer.isomorphisms_le (transferClosure S).toMorphismProperty)

/-- On any category `C` with pullbacks, if `[S.ContainsIdentities]`, then
`(transferClosure S).toMorphismProperty = S.pullbacks.multiplicativeClosure`. -/
theorem transferClosure_toMorphismProperty_of_containsIdentities {C : Type u} [Category.{v} C]
    [HasPullbacks C] (S : MorphismProperty C) [S.ContainsIdentities] :
    (transferClosure S).toMorphismProperty = S.pullbacks.multiplicativeClosure := by
  have hiso : isomorphisms C ≤ S.pullbacks := fun _ Y e (_ : IsIso e) ↦
    ⟨Y, Y, 𝟙 Y, e, 𝟙 Y, S.id_mem Y, IsPullback.of_horiz_isIso ⟨by simp⟩⟩
  rw [transferClosure_toMorphismProperty_eq_sup_isomorphisms, sup_eq_left.mpr hiso]

/-- Rubin's explicit generation theorem on any partial order `L` with pullbacks (in particular on
every lattice `L`): `(transferClosure S).toMorphismProperty = S.pullbacks.multiplicativeClosure`. -/
theorem transferClosure_toMorphismProperty {L : Type u} [PartialOrder L] [HasPullbacks L]
    (S : MorphismProperty L) :
    (transferClosure S).toMorphismProperty = S.pullbacks.multiplicativeClosure := by
  rw [transferClosure_toMorphismProperty_eq_sup_isomorphisms]
  refine le_antisymm ?_ (multiplicativeClosure_monotone le_sup_left)
  rw [multiplicativeClosure_le_iff]
  refine sup_le (le_multiplicativeClosure _) fun x y e (he : IsIso e) ↦ ?_
  obtain rfl : x = y := (PartialOrder.isIso_iff_eq e).mp he
  exact Subsingleton.elim e (𝟙 x) ▸ .id x

/-- Dual pushout-composition generation formula on an arbitrary category `C` with pushouts. -/
theorem cotransferClosure_toMorphismProperty_eq_sup_isomorphisms {C : Type u} [Category.{v} C]
    [HasPushouts C] (S : MorphismProperty C) :
    (cotransferClosure S).toMorphismProperty =
      (S.pushouts ⊔ isomorphisms C).multiplicativeClosure := by
  let M : MorphismProperty C := (S.pushouts ⊔ isomorphisms C).multiplicativeClosure
  have hcbc : M.IsStableUnderCobaseChange :=
    isStableUnderCobaseChange_multiplicativeClosure
      (le_sup_right.trans (le_multiplicativeClosure _))
  let K_M : CotransferSubcategory C := { toMorphismProperty := M }
  refine le_antisymm ((cotransferClosure_le_iff S K_M).mpr
    ((S.le_pushouts.trans le_sup_left).trans (le_multiplicativeClosure _))) ?_
  rw [multiplicativeClosure_le_iff]
  exact sup_le ((pushouts_monotone (le_cotransferClosure S)).trans
      (cotransferClosure S).toMorphismProperty.pushouts_le)
    (IsCotransfer.isomorphisms_le (cotransferClosure S).toMorphismProperty)

/-- On any category `C` with pushouts, if `[S.ContainsIdentities]`, then
`(cotransferClosure S).toMorphismProperty = S.pushouts.multiplicativeClosure`. -/
theorem cotransferClosure_toMorphismProperty_of_containsIdentities {C : Type u} [Category.{v} C]
    [HasPushouts C] (S : MorphismProperty C) [S.ContainsIdentities] :
    (cotransferClosure S).toMorphismProperty = S.pushouts.multiplicativeClosure := by
  have hiso : isomorphisms C ≤ S.pushouts := fun X _ e (_ : IsIso e) ↦
    ⟨X, X, 𝟙 X, 𝟙 X, e, S.id_mem X, IsPushout.of_horiz_isIso ⟨by simp⟩⟩
  rw [cotransferClosure_toMorphismProperty_eq_sup_isomorphisms, sup_eq_left.mpr hiso]

/-- Dual pushout-composition generation theorem on any partial order `L` with pushouts (in
particular on every lattice `L`):
`(cotransferClosure S).toMorphismProperty = S.pushouts.multiplicativeClosure`. -/
theorem cotransferClosure_toMorphismProperty {L : Type u} [PartialOrder L] [HasPushouts L]
    (S : MorphismProperty L) :
    (cotransferClosure S).toMorphismProperty = S.pushouts.multiplicativeClosure := by
  rw [cotransferClosure_toMorphismProperty_eq_sup_isomorphisms]
  refine le_antisymm ?_ (multiplicativeClosure_monotone le_sup_left)
  rw [multiplicativeClosure_le_iff]
  refine sup_le (le_multiplicativeClosure _) fun x y e (he : IsIso e) ↦ ?_
  obtain rfl : x = y := (PartialOrder.isIso_iff_eq e).mp he
  exact Subsingleton.elim e (𝟙 x) ▸ .id x

end RubinGeneration

end MorphismProperty

end BundledTransferAndCotransfer

/-! ### Part 3: Lifting Galois Connection and Self-Duality on Finite Lattices -/

section LiftingSelfDuality

/-- For any morphism property `S`, its left lifting class `S.llp` is a cotransfer subcategory. -/
instance MorphismProperty.instIsCotransferLlp {C : Type u} [Category.{v} C]
    (S : MorphismProperty C) : MorphismProperty.IsCotransfer S.llp where

/-- For any morphism property `S`, its right lifting class `S.rlp` is a transfer subcategory. -/
instance MorphismProperty.instIsTransferRlp {C : Type u} [Category.{v} C]
    (S : MorphismProperty C) : MorphismProperty.IsTransfer S.rlp where

/-- Maps a bundled transfer subcategory `T` on `C` to its left lifting cotransfer subcategory. -/
@[expose]
def TransferSubcategory.llpCotransfer {C : Type u} [Category.{v} C]
    (T : TransferSubcategory C) : CotransferSubcategory C where
  toMorphismProperty := T.toMorphismProperty.llp

lemma TransferSubcategory.llpCotransfer_def {C : Type u} [Category.{v} C]
    (T : TransferSubcategory C) :
    T.llpCotransfer = { toMorphismProperty := T.toMorphismProperty.llp } := rfl

@[simp, grind =]
lemma TransferSubcategory.llpCotransfer_toMorphismProperty {C : Type u} [Category.{v} C]
    (T : TransferSubcategory C) :
    T.llpCotransfer.toMorphismProperty = T.toMorphismProperty.llp := rfl

/-- Maps a bundled cotransfer subcategory `K` on `C` to its right lifting transfer subcategory. -/
@[expose]
def CotransferSubcategory.rlpTransfer {C : Type u} [Category.{v} C]
    (K : CotransferSubcategory C) : TransferSubcategory C where
  toMorphismProperty := K.toMorphismProperty.rlp

lemma CotransferSubcategory.rlpTransfer_def {C : Type u} [Category.{v} C]
    (K : CotransferSubcategory C) :
    K.rlpTransfer = { toMorphismProperty := K.toMorphismProperty.rlp } := rfl

@[simp, grind =]
lemma CotransferSubcategory.rlpTransfer_toMorphismProperty {C : Type u} [Category.{v} C]
    (K : CotransferSubcategory C) :
    K.rlpTransfer.toMorphismProperty = K.toMorphismProperty.rlp := rfl

/-- Antitone Galois connection between `llpCotransfer` and `rlpTransfer` on any category `C`. -/
theorem TransferSubcategory.le_llpCotransfer_iff_le_rlpTransfer {C : Type u} [Category.{v} C]
    (T : TransferSubcategory C) (K : CotransferSubcategory C) :
    K ≤ T.llpCotransfer ↔ T ≤ K.rlpTransfer :=
  _root_.CategoryTheory.MorphismProperty.le_llp_iff_le_rlp _ _

namespace MorphismProperty

/-- Canonical `(T.llp, T)` factorization on a finite lattice `L` for `[IsTransfer T]`. -/
instance instHasFactorizationLlpOfIsTransfer {L : Type u} [Lattice L] [Finite L]
    (T : MorphismProperty L) [IsTransfer T] : HasFactorization T.llp T where
  nonempty_mapFactorizationData {a b} f := by
    let S : Set L := { z | ∃ hzb : z ≤ b, a ≤ z ∧ T (homOfLE hzb) }
    have hSne : S.Nonempty := ⟨b, le_rfl, f.le, T.id_mem b⟩
    let c : L := wellFounded_lt.min S hSne
    obtain ⟨hcb, hac, hTc⟩ : ∃ hzb : c ≤ b, a ≤ c ∧ T (homOfLE hzb) :=
      wellFounded_lt.min_mem S hSne
    refine ⟨{ Z := c, i := homOfLE hac, p := homOfLE hcb, fac := Subsingleton.elim _ _
              hi := fun x y g hg ↦ (hasLiftingProperty_iff_le _ _).mpr fun hax hcy ↦ ?_
              hp := hTc }⟩
    have hpb : T (homOfLE (inf_le_right : x ⊓ c ≤ c)) :=
      T.of_isPullback (isPullback_inf g.le hcy) hg
    have hmem : x ⊓ c ∈ S :=
      ⟨inf_le_right.trans hcb, le_inf hax hac,
        homOfLE_comp (inf_le_right : x ⊓ c ≤ c) hcb ▸ T.comp_mem _ _ hpb hTc⟩
    have hge : c ≤ x ⊓ c := le_of_eq (le_antisymm inf_le_right
      (by_contra fun hnle ↦
        wellFounded_lt.not_lt_min S hmem (lt_of_le_not_ge inf_le_right hnle))).symm
    exact hge.trans inf_le_left

/-- On a finite lattice `L`, `(T.llp, T)` is a weak factorization system for `[IsTransfer T]`. -/
instance instIsWeakFactorizationSystemLlpOfIsTransfer {L : Type u} [Lattice L] [Finite L]
    (T : MorphismProperty L) [IsTransfer T] : IsWeakFactorizationSystem T.llp T :=
  IsWeakFactorizationSystem.mk' T.llp T fun _ _ hi hp ↦ mem_llp_iff.mp hi _ hp

/-- On a finite lattice `L`, every transfer subcategory `T` satisfies `T.llp.rlp = T`. -/
@[simp, grind =]
theorem rlp_llp_of_isTransfer {L : Type u} [Lattice L] [Finite L]
    (T : MorphismProperty L) [IsTransfer T] : T.llp.rlp = T :=
  rlp_eq_of_wfs T.llp T

/-- On a finite lattice `L`, `IsTransfer T` holds if and only if `T.llp.rlp = T`. -/
theorem isTransfer_iff_rlp_llp_eq {L : Type u} [Lattice L] [Finite L] (T : MorphismProperty L) :
    IsTransfer T ↔ T.llp.rlp = T :=
  ⟨fun _ ↦ rlp_llp_of_isTransfer T, fun h ↦ h ▸ inferInstance⟩

/-- Canonical `(K, K.rlp)` factorization on a finite lattice `L` for `[IsCotransfer K]`. -/
instance instHasFactorizationRlpOfIsCotransfer {L : Type u} [Lattice L] [Finite L]
    (K : MorphismProperty L) [IsCotransfer K] : HasFactorization K K.rlp where
  nonempty_mapFactorizationData {a b} f := by
    let S : Set L := { z | ∃ haz : a ≤ z, z ≤ b ∧ K (homOfLE haz) }
    have hSne : S.Nonempty := ⟨a, le_rfl, f.le, K.id_mem a⟩
    let c : L := wellFounded_gt.min S hSne
    obtain ⟨hac, hcb, hKc⟩ : ∃ haz : a ≤ c, c ≤ b ∧ K (homOfLE haz) :=
      wellFounded_gt.min_mem S hSne
    refine ⟨{ Z := c, i := homOfLE hac, p := homOfLE hcb, fac := Subsingleton.elim _ _
              hi := hKc
              hp := fun x y g hg ↦ (hasLiftingProperty_iff_le _ _).mpr fun hxc hyb ↦ ?_ }⟩
    have hpo : K (homOfLE (le_sup_left : c ≤ c ⊔ y)) :=
      K.of_isPushout (isPushout_sup hxc g.le) hg
    have hmem : c ⊔ y ∈ S :=
      ⟨hac.trans le_sup_left, sup_le hcb hyb,
        homOfLE_comp hac (le_sup_left : c ≤ c ⊔ y) ▸ K.comp_mem _ _ hKc hpo⟩
    have hle : c ⊔ y ≤ c := le_of_eq (le_antisymm
      (by_contra fun hnle ↦
        wellFounded_gt.not_lt_min S hmem (lt_of_le_not_ge le_sup_left hnle))
      le_sup_left)
    exact le_sup_right.trans hle

/-- On a finite lattice `L`, `(K, K.rlp)` is a weak factorization system for `[IsCotransfer K]`. -/
instance instIsWeakFactorizationSystemRlpOfIsCotransfer {L : Type u} [Lattice L] [Finite L]
    (K : MorphismProperty L) [IsCotransfer K] : IsWeakFactorizationSystem K K.rlp :=
  IsWeakFactorizationSystem.mk' K K.rlp fun _ _ hi hp ↦ mem_rlp_iff.mp hp _ hi

/-- On a finite lattice `L`, every cotransfer subcategory `K` satisfies `K.rlp.llp = K`. -/
@[simp, grind =]
theorem llp_rlp_of_isCotransfer {L : Type u} [Lattice L] [Finite L]
    (K : MorphismProperty L) [IsCotransfer K] : K.rlp.llp = K :=
  llp_eq_of_wfs K K.rlp

/-- On a finite lattice `L`, `IsCotransfer K` holds if and only if `K.rlp.llp = K`. -/
theorem isCotransfer_iff_llp_rlp_eq {L : Type u} [Lattice L] [Finite L] (K : MorphismProperty L) :
    IsCotransfer K ↔ K.rlp.llp = K :=
  ⟨fun _ ↦ llp_rlp_of_isCotransfer K, fun h ↦ h ▸ inferInstance⟩

end MorphismProperty

/-- Order-reversing isomorphism between `TransferSubcategory L` and `CotransferSubcategory L` on a
finite lattice `L`, given by `T ↦ T.llpCotransfer` and `K ↦ K.rlpTransfer`. -/
@[expose]
def TransferSubcategory.llpOrderIso (L : Type u) [Lattice L] [Finite L] :
    TransferSubcategory L ≃o (CotransferSubcategory L)ᵒᵈ where
  toFun T := OrderDual.toDual T.llpCotransfer
  invFun K := (OrderDual.ofDual K).rlpTransfer
  left_inv T := TransferSubcategory.ext
    (MorphismProperty.rlp_llp_of_isTransfer T.toMorphismProperty)
  right_inv K := OrderDual.toDual.injective
    (CotransferSubcategory.ext
      (MorphismProperty.llp_rlp_of_isCotransfer (OrderDual.ofDual K).toMorphismProperty))
  map_rel_iff' {T₁ T₂} :=
    ⟨fun (h : T₂.toMorphismProperty.llp ≤ T₁.toMorphismProperty.llp) ↦ by
      have h' := _root_.CategoryTheory.MorphismProperty.antitone_rlp h
      rwa [MorphismProperty.rlp_llp_of_isTransfer T₁.toMorphismProperty,
        MorphismProperty.rlp_llp_of_isTransfer T₂.toMorphismProperty] at h',
     fun h ↦ _root_.CategoryTheory.MorphismProperty.antitone_llp h⟩

@[simp, grind =]
lemma TransferSubcategory.llpOrderIso_apply {L : Type u} [Lattice L] [Finite L]
    (T : TransferSubcategory L) :
    TransferSubcategory.llpOrderIso L T = OrderDual.toDual T.llpCotransfer := rfl

@[simp, grind =]
lemma TransferSubcategory.llpOrderIso_symm_apply {L : Type u} [Lattice L] [Finite L]
    (K : (CotransferSubcategory L)ᵒᵈ) :
    (TransferSubcategory.llpOrderIso L).symm K = (OrderDual.ofDual K).rlpTransfer := rfl

/-- Dual order-reversing isomorphism between `CotransferSubcategory L` and `TransferSubcategory L`
on a finite lattice `L`. -/
@[expose]
def CotransferSubcategory.rlpOrderIso (L : Type u) [Lattice L] [Finite L] :
    CotransferSubcategory L ≃o (TransferSubcategory L)ᵒᵈ :=
  (TransferSubcategory.llpOrderIso L).symm.dual

lemma CotransferSubcategory.rlpOrderIso_def (L : Type u) [Lattice L] [Finite L] :
    CotransferSubcategory.rlpOrderIso L = (TransferSubcategory.llpOrderIso L).symm.dual := rfl

@[simp, grind =]
lemma CotransferSubcategory.rlpOrderIso_apply {L : Type u} [Lattice L] [Finite L]
    (K : CotransferSubcategory L) :
    CotransferSubcategory.rlpOrderIso L K = OrderDual.toDual K.rlpTransfer := rfl

@[simp, grind =]
lemma CotransferSubcategory.rlpOrderIso_symm_apply {L : Type u} [Lattice L] [Finite L]
    (T : (TransferSubcategory L)ᵒᵈ) :
    (CotransferSubcategory.rlpOrderIso L).symm T = (OrderDual.ofDual T).llpCotransfer := rfl

/-- On any finite lattice `L`, `Nat.card (TransferSubcategory L)` equals
`Nat.card (CotransferSubcategory L)`. -/
theorem TransferSubcategory.card_eq_card_cotransferSubcategory
    (L : Type u) [Lattice L] [Finite L] :
    Nat.card (TransferSubcategory L) = Nat.card (CotransferSubcategory L) :=
  Nat.card_congr ((TransferSubcategory.llpOrderIso L).toEquiv.trans OrderDual.ofDual)

/-- `Fintype.card` version of `TransferSubcategory.card_eq_card_cotransferSubcategory`. -/
theorem TransferSubcategory.fintypeCard_eq_fintypeCard_cotransferSubcategory
    (L : Type u) [Lattice L] [Fintype L] :
    Fintype.card (TransferSubcategory L) = Fintype.card (CotransferSubcategory L) :=
  Fintype.card_congr ((TransferSubcategory.llpOrderIso L).toEquiv.trans OrderDual.ofDual)

end LiftingSelfDuality

/-! ### Part 4: Luo–Rognerud Nonmodularity and Concrete Benchmarks -/

namespace TransferSubcategory

section NonmodularityAndBenchmarks

/-- Luo–Rognerud chain nonmodularity criterion: whenever a lattice `L` contains a strict
three-element chain `x₀ < x₁ < x₂`, `TransferSubcategory L` is not modular. -/
theorem not_isModularLattice_of_lt_lt {L : Type*} [Lattice L] {x₀ x₁ x₂ : L}
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    ¬ IsModularLattice (TransferSubcategory L) := by
  intro hmod
  let f₀₁ : x₀ ⟶ x₁ := homOfLE h₀₁.le
  let f₁₂ : x₁ ⟶ x₂ := homOfLE h₁₂.le
  let f₀₂ : x₀ ⟶ x₂ := homOfLE (h₀₁.trans h₁₂).le
  let T_A : TransferSubcategory L := MorphismProperty.transferClosure (.single f₀₁)
  let T_B : TransferSubcategory L := MorphismProperty.transferClosure (.single f₁₂)
  let T_C : TransferSubcategory L := MorphismProperty.transferClosure (.single f₀₂)
  have hAC : T_A ≤ T_C := by
    rw [MorphismProperty.transferClosure_le_iff, MorphismProperty.single_le_iff]
    have hpb : IsPullback (homOfLE le_rfl) f₀₁ f₀₂ f₁₂ :=
      (isPullback_iff_eq_inf le_rfl h₀₁.le (h₀₁.trans h₁₂).le h₁₂.le).mpr
        (inf_eq_left.mpr h₀₁.le).symm
    exact T_C.toMorphismProperty.of_isPullback hpb
      (MorphismProperty.le_transferClosure (.single f₀₂) f₀₂ (MorphismProperty.prop_single f₀₂))
  have hf₀₂_lhs : ((T_A ⊔ T_B) ⊓ T_C).toMorphismProperty f₀₂ := by
    refine ⟨?_, MorphismProperty.le_transferClosure (.single f₀₂) f₀₂
      (MorphismProperty.prop_single f₀₂)⟩
    have hf₀₁ : (T_A ⊔ T_B).toMorphismProperty f₀₁ := (le_sup_left : T_A ≤ T_A ⊔ T_B) f₀₁
      (MorphismProperty.le_transferClosure (.single f₀₁) f₀₁ (MorphismProperty.prop_single f₀₁))
    have hf₁₂ : (T_A ⊔ T_B).toMorphismProperty f₁₂ := (le_sup_right : T_B ≤ T_A ⊔ T_B) f₁₂
      (MorphismProperty.le_transferClosure (.single f₁₂) f₁₂ (MorphismProperty.prop_single f₁₂))
    exact Subsingleton.elim (f₀₁ ≫ f₁₂) f₀₂ ▸
      (T_A ⊔ T_B).toMorphismProperty.comp_mem f₀₁ f₁₂ hf₀₁ hf₁₂
  let P_B : TransferSubcategory L :=
    { toMorphismProperty := fun p q _ ↦ p ⊓ x₁ = q ⊓ x₁
      isMultiplicative' := { id_mem := fun _ ↦ rfl, comp_mem := fun _ _ h₁ h₂ ↦ h₁.trans h₂ }
      isStableUnderBaseChange' :=
        { of_isPullback := fun {q v p s f g f' g'} sq hg ↦ by
            have hp : p = v ⊓ q := (isPullback_iff_eq_inf f'.le g'.le g.le f.le).mp sq
            calc p ⊓ x₁ = q ⊓ (v ⊓ x₁) := by rw [hp, inf_comm v q, inf_assoc]
              _ = (q ⊓ s) ⊓ x₁ := by rw [hg, ← inf_assoc]
              _ = q ⊓ x₁ := by rw [inf_eq_left.mpr f.le] } }
  let P_C : TransferSubcategory L :=
    { toMorphismProperty := fun p q _ ↦ p = q ∨ (p ≤ x₀ ∧ q ≤ x₂)
      isMultiplicative' :=
        { id_mem := fun _ ↦ Or.inl rfl
          comp_mem := fun _ _ hf hg ↦ by
            rcases hf with rfl | ⟨hp, hq⟩
            · exact hg
            · rcases hg with rfl | ⟨_, hr⟩
              · exact Or.inr ⟨hp, hq⟩
              · exact Or.inr ⟨hp, hr⟩ }
      isStableUnderBaseChange' :=
        { of_isPullback := fun {_ _ p _ f g f' g'} sq hg ↦ by
            have hp : p = _ ⊓ _ := (isPullback_iff_eq_inf f'.le g'.le g.le f.le).mp sq
            rcases hg with rfl | ⟨hv, hs⟩
            · exact Or.inl (hp.trans (inf_eq_right.mpr f.le))
            · exact Or.inr ⟨hp.le.trans (inf_le_left.trans hv), f.le.trans hs⟩ } }
  let P_sep : TransferSubcategory L :=
    { toMorphismProperty := fun p q _ ↦ p = q ∨ q < x₂
      isMultiplicative' :=
        { id_mem := fun _ ↦ Or.inl rfl
          comp_mem := fun _ _ hf hg ↦ hg.elim (fun h ↦ h ▸ hf) Or.inr }
      isStableUnderBaseChange' :=
        { of_isPullback := fun {_ _ p _ f g f' g'} sq hg ↦ by
            have hp : p = _ ⊓ _ := (isPullback_iff_eq_inf f'.le g'.le g.le f.le).mp sq
            rcases hg with rfl | hs
            · exact Or.inl (hp.trans (inf_eq_right.mpr f.le))
            · exact Or.inr (f.le.trans_lt hs) } }
  have hB : T_B ≤ P_B := by
    rw [MorphismProperty.transferClosure_le_iff, MorphismProperty.single_le_iff]
    change x₁ ⊓ x₁ = x₂ ⊓ x₁
    rw [inf_idem, inf_eq_right.mpr h₁₂.le]
  have hC : T_C ≤ P_C := by
    rw [MorphismProperty.transferClosure_le_iff, MorphismProperty.single_le_iff]
    exact Or.inr ⟨le_rfl, le_rfl⟩
  have hA_sep : T_A ≤ P_sep := by
    rw [MorphismProperty.transferClosure_le_iff, MorphismProperty.single_le_iff]
    exact Or.inr h₁₂
  have hBC_sep : T_B ⊓ T_C ≤ P_sep := by
    refine (inf_le_inf hB hC).trans ?_
    intro p q f (h : P_B.toMorphismProperty f ∧ P_C.toMorphismProperty f)
    rcases h.2 with rfl | ⟨hp₀, hq₂⟩
    · exact Or.inl rfl
    · refine Or.inr (lt_of_le_of_ne hq₂ ?_)
      rintro rfl
      have hpx₁ : p ⊓ x₁ = x₁ := h.1.trans (inf_eq_right.mpr h₁₂.le)
      exact h₀₁.not_ge ((hpx₁ ▸ inf_le_left : x₁ ≤ p).trans hp₀)
  have hmod_le : (T_A ⊔ T_B) ⊓ T_C ≤ T_A ⊔ T_B ⊓ T_C :=
    sup_inf_le_assoc_of_le T_B hAC
  have hf₀₂_sep : P_sep.toMorphismProperty f₀₂ :=
    (hmod_le.trans (sup_le hA_sep hBC_sep)) f₀₂ hf₀₂_lhs
  rcases hf₀₂_sep with heq | hlt
  · exact (h₀₁.trans h₁₂).ne heq
  · exact hlt.false

private lemma eq_bot_or_eq_top_bool (T : TransferSubcategory Bool) : T = ⊥ ∨ T = ⊤ := by
  let f₀₁ : false ⟶ true := homOfLE (Bool.false_le true)
  by_cases hf : T.toMorphismProperty f₀₁
  · refine Or.inr (TransferSubcategory.ext <| MorphismProperty.ext _ _
      fun x y g ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
    cases x <;> cases y
    · rw [Subsingleton.elim g (𝟙 false)]; exact T.toMorphismProperty.id_mem false
    · rw [Subsingleton.elim g f₀₁]; exact hf
    · exact absurd g.le (by decide)
    · rw [Subsingleton.elim g (𝟙 true)]; exact T.toMorphismProperty.id_mem true
  · refine Or.inl (TransferSubcategory.ext <| MorphismProperty.ext _ _ fun x y g ↦ ?_)
    cases x <;> cases y
    · rw [Subsingleton.elim g (𝟙 false)]
      exact ⟨fun _ ↦ MorphismProperty.isomorphisms.infer_property _,
        fun _ ↦ T.toMorphismProperty.id_mem false⟩
    · rw [Subsingleton.elim g f₀₁]
      exact ⟨fun h ↦ False.elim (hf h), fun (h : IsIso f₀₁) ↦
        False.elim (Bool.false_ne_true ((PartialOrder.isIso_iff_eq f₀₁).mp h))⟩
    · exact absurd g.le (by decide)
    · rw [Subsingleton.elim g (𝟙 true)]
      exact ⟨fun _ ↦ MorphismProperty.isomorphisms.infer_property _,
        fun _ ↦ T.toMorphismProperty.id_mem true⟩

private lemma not_bot_false_le_true :
    ¬ (⊥ : TransferSubcategory Bool).toMorphismProperty (homOfLE (Bool.false_le true)) :=
  fun h ↦ Bool.false_ne_true ((PartialOrder.isIso_iff_eq _).mp h)

private lemma top_ne_bot_bool : (⊤ : TransferSubcategory Bool) ≠ ⊥ := fun h ↦
  not_bot_false_le_true (h ▸ trivial)

/-- Order isomorphism between `TransferSubcategory Bool` and `Bool` (`⊥ ↦ false`, `⊤ ↦ true`). -/
@[expose]
noncomputable def orderIsoBool : TransferSubcategory Bool ≃o Bool where
  toFun T := by
    classical
    exact decide (T.toMorphismProperty (homOfLE (Bool.false_le true)))
  invFun b := if b then ⊤ else ⊥
  left_inv T := by
    classical
    rcases eq_bot_or_eq_top_bool T with rfl | rfl
    · simp [not_bot_false_le_true]
    · simp [top_toMorphismProperty]
  right_inv b := by
    classical
    cases b
    · simp [not_bot_false_le_true]
    · simp [top_toMorphismProperty]
  map_rel_iff' {T₁ T₂} := by
    classical
    rcases eq_bot_or_eq_top_bool T₁ with rfl | rfl <;>
      rcases eq_bot_or_eq_top_bool T₂ with rfl | rfl
    · simp
    · simp [not_bot_false_le_true, top_toMorphismProperty]
    · simp [not_bot_false_le_true, top_toMorphismProperty, top_ne_bot_bool]
    · simp

@[grind =]
lemma orderIsoBool_bot : orderIsoBool ⊥ = false :=
  orderIsoBool.toEquiv.eq_symm_apply.mp rfl

@[grind =]
lemma orderIsoBool_top : orderIsoBool ⊤ = true :=
  orderIsoBool.toEquiv.eq_symm_apply.mp rfl

@[simp, grind =]
lemma orderIsoBool_symm_apply (b : Bool) : orderIsoBool.symm b = if b then ⊤ else ⊥ := rfl

/-- There are `2` transfer subcategories on `Bool` (`Nat.card`). -/
@[grind =]
theorem card_bool : Nat.card (TransferSubcategory Bool) = 2 := by
  rw [Nat.card_congr orderIsoBool.toEquiv]; simp

/-- `Fintype.card` version: `Fintype.card (TransferSubcategory Bool) = 2`. -/
@[simp, grind =]
theorem fintypeCard_bool : Fintype.card (TransferSubcategory Bool) = 2 := by
  rw [Fintype.card_congr orderIsoBool.toEquiv]; simp

/-- `TransferSubcategory Bool` is a modular lattice. -/
instance instIsModularLatticeBool : IsModularLattice (TransferSubcategory Bool) where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    rw [← orderIsoBool.le_iff_le, orderIsoBool.map_inf, orderIsoBool.map_sup,
      orderIsoBool.map_sup, orderIsoBool.map_inf]
    exact sup_inf_le_assoc_of_le (orderIsoBool y) (orderIsoBool.monotone hxz)

/-- `TransferSubcategory (Fin 3)` is nonmodular. -/
theorem not_isModularLattice_fin_three : ¬ IsModularLattice (TransferSubcategory (Fin 3)) :=
  not_isModularLattice_of_lt_lt (x₀ := (0 : Fin 3)) (x₁ := 1) (x₂ := 2) (by decide) (by decide)

end NonmodularityAndBenchmarks

end TransferSubcategory

end PaperLib.CategoryTheory
