module

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.Opposite

/-!
# Opposite Loops, Principal Loop Isotopes, and Universal Properties

Opposite loops (`MulOpposite.instLoop`), principal loop isotopes (`Loop.PrincipalIsotope`),
general loop isotopisms (`Loop.IsIsotopism`) and Bruck–Albert's reduction of arbitrary isotopisms
to principal isotopes (`Loop.IsIsotopism.mulEquivPrincipalIsotope`), and the left semi-universal,
right semi-universal, semi-universal, and universal property modifiers for loop properties.

## Main declarations

- `MulOpposite.instLoop`, `MulOpposite.op_ldiv`, `MulOpposite.op_rdiv`, `MulOpposite.leftInv_op`,
  `MulOpposite.rightInv_op`, `Loop.hasTwoSidedInverses_mulOpposite_iff`,
  `Loop.hasLeftInverseProperty_mulOpposite_iff`, `Loop.hasRightInverseProperty_mulOpposite_iff`,
  `Loop.hasInverseProperty_mulOpposite_iff`, `Loop.isLeftBol_mulOpposite_iff`,
  `Loop.isRightBol_mulOpposite_iff`, `Loop.isMoufang_mulOpposite_iff`: opposite loop structure and
  variety/inverse-property dualities.
- `Loop.PrincipalIsotope`, `Loop.PrincipalIsotope.instLoop`,
  `Loop.PrincipalIsotope.equivSelfOneOne`, `Loop.PrincipalIsotope.mulOppositeRightEquiv`,
  `Loop.IsIsotopism`, `Loop.PrincipalIsotope.isIsotopism`,
  `Loop.IsIsotopism.mulEquivPrincipalIsotope`: principal loop isotopes and general isotopisms.
- `Loop.IsLeftSemiUniversal`, `Loop.IsRightSemiUniversal`, `Loop.IsSemiUniversal`,
  `Loop.IsUniversal`, `Loop.isUniversal_iff_forall_isIsotopism`: universal and semi-universal
  properties of loops.
-/

@[expose] public section

universe u

/-! ### Opposite Loops -/

section Opposite
variable {L : Type*} [Loop L]

/-- The opposite loop `(Lᵒᵖ, ⋆)` of a loop `(L, *)`, with `op x ⋆ op y = op (y * x)`,
left division `op x \ op y = op (y / x)`, and right division `op x / op y = op (x \ y)`. -/
instance MulOpposite.instLoop : Loop (MulOpposite L) where
  ldiv x y := MulOpposite.op (Quasigroup.rdiv y.unop x.unop)
  rdiv x y := MulOpposite.op (Quasigroup.ldiv y.unop x.unop)
  mul_ldiv_cancel x y := MulOpposite.unop_injective <| by
    change Quasigroup.rdiv y.unop x.unop * x.unop = y.unop
    exact Quasigroup.rdiv_mul_cancel y.unop x.unop
  ldiv_mul_cancel x y := MulOpposite.unop_injective <| by
    change Quasigroup.rdiv (y.unop * x.unop) x.unop = y.unop
    exact Quasigroup.mul_rdiv_cancel y.unop x.unop
  rdiv_mul_cancel x y := MulOpposite.unop_injective <| by
    change y.unop * Quasigroup.ldiv y.unop x.unop = x.unop
    exact Quasigroup.mul_ldiv_cancel y.unop x.unop
  mul_rdiv_cancel x y := MulOpposite.unop_injective <| by
    change Quasigroup.ldiv y.unop (y.unop * x.unop) = x.unop
    exact Quasigroup.ldiv_mul_cancel y.unop x.unop

@[simp, grind =] theorem MulOpposite.op_ldiv (x y : L) :
    Quasigroup.ldiv (MulOpposite.op x) (MulOpposite.op y) =
      MulOpposite.op (Quasigroup.rdiv y x) := rfl

@[simp, grind =] theorem MulOpposite.op_rdiv (x y : L) :
    Quasigroup.rdiv (MulOpposite.op x) (MulOpposite.op y) =
      MulOpposite.op (Quasigroup.ldiv y x) := rfl

@[simp, grind =] theorem MulOpposite.unop_ldiv (x y : MulOpposite L) :
    (Quasigroup.ldiv x y).unop = Quasigroup.rdiv y.unop x.unop := rfl

@[simp, grind =] theorem MulOpposite.unop_rdiv (x y : MulOpposite L) :
    (Quasigroup.rdiv x y).unop = Quasigroup.ldiv y.unop x.unop := rfl

@[simp, grind =] theorem MulOpposite.leftInv_op (x : L) :
    Loop.leftInv (MulOpposite.op x) = MulOpposite.op (Loop.rightInv x) := rfl

@[simp, grind =] theorem MulOpposite.rightInv_op (x : L) :
    Loop.rightInv (MulOpposite.op x) = MulOpposite.op (Loop.leftInv x) := rfl

end Opposite

namespace Loop

section OppositeProperties
variable {L : Type*} [Loop L]

/-- Two-sided inverses are self-dual under passing to the opposite loop. -/
theorem hasTwoSidedInverses_mulOpposite_iff :
    HasTwoSidedInverses (MulOpposite L) ↔ HasTwoSidedInverses L := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop (h (MulOpposite.op x))
    exact hx.symm
  · obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    exact congrArg MulOpposite.op (h y).symm

/-- The left inverse property of `Lᵒᵖ` is equivalent to the right inverse property of `L`. -/
theorem hasLeftInverseProperty_mulOpposite_iff :
    HasLeftInverseProperty (MulOpposite L) ↔ HasRightInverseProperty L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · exact congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y))
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    exact congrArg MulOpposite.op (h u v)

/-- The right inverse property of `Lᵒᵖ` is equivalent to the left inverse property of `L`. -/
theorem hasRightInverseProperty_mulOpposite_iff :
    HasRightInverseProperty (MulOpposite L) ↔ HasLeftInverseProperty L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · exact congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y))
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    exact congrArg MulOpposite.op (h u v)

/-- The inverse property is self-dual under passing to the opposite loop. -/
theorem hasInverseProperty_mulOpposite_iff :
    HasInverseProperty (MulOpposite L) ↔ HasInverseProperty L := by
  simp only [hasInverseProperty_iff, hasLeftInverseProperty_mulOpposite_iff,
    hasRightInverseProperty_mulOpposite_iff, and_comm]

/-- Left Bol on `Lᵒᵖ` is equivalent to right Bol on `L`. -/
theorem isLeftBol_mulOpposite_iff :
    IsLeftBol (MulOpposite L) ↔ IsRightBol L := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop
      (h (MulOpposite.op x) (MulOpposite.op y) (MulOpposite.op z))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨w, rfl⟩ := MulOpposite.op_surjective z
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h u v w)

/-- Right Bol on `Lᵒᵖ` is equivalent to left Bol on `L`. -/
theorem isRightBol_mulOpposite_iff :
    IsRightBol (MulOpposite L) ↔ IsLeftBol L := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop
      (h (MulOpposite.op x) (MulOpposite.op y) (MulOpposite.op z))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨w, rfl⟩ := MulOpposite.op_surjective z
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h u v w)

/-- Commutativity is self-dual under passing to the opposite loop. -/
theorem isCommutative_mulOpposite_iff :
    IsCommutative (MulOpposite L) ↔ IsCommutative L := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op] at hx
    exact hx.symm
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    simp only [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (h u v).symm

/-- The Moufang identity is self-dual under passing to the opposite loop. -/
theorem isMoufang_mulOpposite_iff :
    IsMoufang (MulOpposite L) ↔ IsMoufang L := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hipL := hasInverseProperty_mulOpposite_iff.mp h.hasInverseProperty
    have hx := congrArg (fun w ↦ leftInv w.unop)
      (h (MulOpposite.op (leftInv x)) (MulOpposite.op (leftInv y)) (MulOpposite.op (leftInv z)))
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op, hipL.leftInv_mul_rev,
      hipL.leftInv_leftInv] at hx
    exact hx
  · obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨w, rfl⟩ := MulOpposite.op_surjective z
    have hip := h.hasInverseProperty
    have hx := congrArg (fun t ↦ MulOpposite.op (leftInv t))
      (h (leftInv u) (leftInv v) (leftInv w))
    simp only [hip.leftInv_mul_rev, hip.leftInv_leftInv] at hx
    simpa only [← MulOpposite.op_mul] using hx

end OppositeProperties

/-! ### Principal Loop Isotopes -/

/-- The principal loop isotope `(L, ·_{a,b}, \_{a,b}, /_{a,b}, b * a)` of a loop `L` with
parameters `a, b : L`, defined by `x ·_{a,b} y = (x / a) * (b \ y)`. Left loop isotopes are
those with `b = 1` and right loop isotopes are those with `a = 1`. -/
@[ext] structure PrincipalIsotope {L : Type*} (a b : L) where
  /-- Underlying element of `L`. -/
  val : L

namespace PrincipalIsotope

section Carrier
variable {L : Type*} {a b : L}

@[simp] theorem val_mk (x : L) : (⟨x⟩ : PrincipalIsotope a b).val = x := rfl

/-- Equivalence between `PrincipalIsotope a b` and `L`. -/
def equiv (a b : L) : PrincipalIsotope a b ≃ L where
  toFun := PrincipalIsotope.val
  invFun := PrincipalIsotope.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply (x : PrincipalIsotope a b) : equiv a b x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (x : L) : (equiv a b).symm x = ⟨x⟩ := rfl

instance instNontrivial [Nontrivial L] : Nontrivial (PrincipalIsotope a b) :=
  (equiv a b).symm.injective.nontrivial

end Carrier

section LoopStructure
variable {L : Type*} [Loop L] {a b : L}

/-- Loop structure on `Loop.PrincipalIsotope a b`, with identity `b * a`, multiplication
`x ·_{a,b} y = (x / a) * (b \ y)`, left division `b * ((x / a) \ y)`, and right division
`(x / (b \ y)) * a`. -/
instance instLoop : Loop (PrincipalIsotope a b) where
  one := ⟨b * a⟩
  mul x y := ⟨Quasigroup.rdiv x.val a * Quasigroup.ldiv b y.val⟩
  ldiv x y := ⟨b * Quasigroup.ldiv (Quasigroup.rdiv x.val a) y.val⟩
  rdiv x y := ⟨Quasigroup.rdiv x.val (Quasigroup.ldiv b y.val) * a⟩
  one_mul y := PrincipalIsotope.ext <| by
    change Quasigroup.rdiv (b * a) a * Quasigroup.ldiv b y.val = y.val
    rw [Quasigroup.mul_rdiv_cancel, Quasigroup.mul_ldiv_cancel]
  mul_one x := PrincipalIsotope.ext <| by
    change Quasigroup.rdiv x.val a * Quasigroup.ldiv b (b * a) = x.val
    rw [Quasigroup.ldiv_mul_cancel, Quasigroup.rdiv_mul_cancel]
  mul_ldiv_cancel x y := PrincipalIsotope.ext <| by
    change Quasigroup.rdiv x.val a *
      Quasigroup.ldiv b (b * Quasigroup.ldiv (Quasigroup.rdiv x.val a) y.val) = y.val
    rw [Quasigroup.ldiv_mul_cancel, Quasigroup.mul_ldiv_cancel]
  ldiv_mul_cancel x y := PrincipalIsotope.ext <| by
    change b * Quasigroup.ldiv (Quasigroup.rdiv x.val a)
      (Quasigroup.rdiv x.val a * Quasigroup.ldiv b y.val) = y.val
    rw [Quasigroup.ldiv_mul_cancel, Quasigroup.mul_ldiv_cancel]
  rdiv_mul_cancel x y := PrincipalIsotope.ext <| by
    change Quasigroup.rdiv (Quasigroup.rdiv x.val (Quasigroup.ldiv b y.val) * a) a *
      Quasigroup.ldiv b y.val = x.val
    rw [Quasigroup.mul_rdiv_cancel, Quasigroup.rdiv_mul_cancel]
  mul_rdiv_cancel x y := PrincipalIsotope.ext <| by
    change Quasigroup.rdiv (Quasigroup.rdiv x.val a * Quasigroup.ldiv b y.val)
      (Quasigroup.ldiv b y.val) * a = x.val
    rw [Quasigroup.mul_rdiv_cancel, Quasigroup.rdiv_mul_cancel]

@[simp, grind =] theorem one_val : (1 : PrincipalIsotope a b).val = b * a := rfl

@[simp, grind =] theorem mul_val (x y : PrincipalIsotope a b) :
    (x * y).val = Quasigroup.rdiv x.val a * Quasigroup.ldiv b y.val := rfl

@[simp, grind =] theorem ldiv_val (x y : PrincipalIsotope a b) :
    (Quasigroup.ldiv x y).val = b * Quasigroup.ldiv (Quasigroup.rdiv x.val a) y.val := rfl

@[simp, grind =] theorem rdiv_val (x y : PrincipalIsotope a b) :
    (Quasigroup.rdiv x y).val = Quasigroup.rdiv x.val (Quasigroup.ldiv b y.val) * a := rfl

@[simp, grind =] theorem leftInv_val (x : PrincipalIsotope a b) :
    (leftInv x).val = Quasigroup.rdiv (b * a) (Quasigroup.ldiv b x.val) * a := rfl

@[simp, grind =] theorem rightInv_val (x : PrincipalIsotope a b) :
    (rightInv x).val = b * Quasigroup.ldiv (Quasigroup.rdiv x.val a) (b * a) := rfl

/-- The principal isotope with parameters `(1, 1)` is canonically isomorphic to `L`. -/
def equivSelfOneOne : PrincipalIsotope (1 : L) (1 : L) ≃* L where
  toFun := PrincipalIsotope.val
  invFun := PrincipalIsotope.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by simp only [mul_val, rdiv_one, one_ldiv]

@[simp, grind =] theorem equivSelfOneOne_apply (x : PrincipalIsotope (1 : L) (1 : L)) :
    equivSelfOneOne x = x.val := rfl

@[simp, grind =] theorem equivSelfOneOne_symm_apply (x : L) :
    equivSelfOneOne.symm x = ⟨x⟩ := rfl

/-- The opposite of a right loop isotope `PrincipalIsotope (1 : L) b` is canonically isomorphic to
the left loop isotope `PrincipalIsotope (MulOpposite.op b) (1 : MulOpposite L)` of `Lᵒᵖ`. -/
def mulOppositeRightEquiv (b : L) :
    MulOpposite (PrincipalIsotope (1 : L) b) ≃*
      PrincipalIsotope (MulOpposite.op b) (1 : MulOpposite L) where
  toFun x := ⟨MulOpposite.op x.unop.val⟩
  invFun x := MulOpposite.op ⟨x.val.unop⟩
  left_inv x := by obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x; rfl
  right_inv x := by obtain ⟨y⟩ := x; rfl
  map_mul' x y := by
    obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    apply PrincipalIsotope.ext
    change MulOpposite.op (v * u).val =
      Quasigroup.rdiv (MulOpposite.op u.val) (MulOpposite.op b) *
        Quasigroup.ldiv (MulOpposite.op (1 : L)) (MulOpposite.op v.val)
    rw [MulOpposite.op_ldiv, MulOpposite.op_rdiv, ← MulOpposite.op_mul, rdiv_one, mul_val,
      rdiv_one]

@[simp, grind =] theorem mulOppositeRightEquiv_apply (b : L)
    (x : MulOpposite (PrincipalIsotope (1 : L) b)) :
    mulOppositeRightEquiv b x = ⟨MulOpposite.op x.unop.val⟩ := rfl

@[simp, grind =] theorem mulOppositeRightEquiv_symm_apply (b : L)
    (x : PrincipalIsotope (MulOpposite.op b) (1 : MulOpposite L)) :
    (mulOppositeRightEquiv b).symm x = MulOpposite.op ⟨x.val.unop⟩ := rfl

end LoopStructure
end PrincipalIsotope

/-! ### General Loop Isotopisms and Bruck–Albert's Principal Isotope Reduction -/

/-- A triple of bijections `(f, g, h)` between loops `L` and `M` is an isotopism if
`h (x * y) = f x * g y` for all `x, y : L`. -/
def IsIsotopism {L M : Type*} [Loop L] [Loop M] (f g h : L ≃ M) : Prop :=
  ∀ x y : L, h (x * y) = f x * g y

section Isotopism
variable {L M : Type*} [Loop L] [Loop M]

@[simp, grind =] theorem isIsotopism_iff {f g h : L ≃ M} :
    IsIsotopism f g h ↔ ∀ x y : L, h (x * y) = f x * g y := Iff.rfl

/-- Every principal isotope `PrincipalIsotope a b` of `L` is isotopic to `L` via
`(rightMulPerm a, leftMulPerm b, Equiv.refl L)`. -/
theorem PrincipalIsotope.isIsotopism (a b : L) :
    IsIsotopism ((PrincipalIsotope.equiv a b).trans (Quasigroup.rightMulPerm a).symm)
      ((PrincipalIsotope.equiv a b).trans (Quasigroup.leftMulPerm b).symm)
      (PrincipalIsotope.equiv a b) :=
  fun _ _ ↦ rfl

/-- Bruck–Albert's principal isotope theorem: if `(f, g, h)` is an isotopism from `L` to `M`,
then `h.symm` defines a loop isomorphism `M ≃* PrincipalIsotope (g.symm 1) (f.symm 1)`. -/
def IsIsotopism.mulEquivPrincipalIsotope {f g h : L ≃ M} (his : IsIsotopism f g h) :
    M ≃* PrincipalIsotope (g.symm 1) (f.symm 1) where
  toFun m := ⟨h.symm m⟩
  invFun x := h x.val
  left_inv _ := h.apply_symm_apply _
  right_inv x := PrincipalIsotope.ext (h.symm_apply_apply x.val)
  map_mul' u v := by
    apply PrincipalIsotope.ext
    have hmul : h (f.symm u * g.symm v) = u * v := by
      rw [his (f.symm u) (g.symm v), f.apply_symm_apply, g.apply_symm_apply]
    have hinv : h.symm (u * v) = f.symm u * g.symm v := by
      rw [← hmul, h.symm_apply_apply]
    have hu : f.symm u = Quasigroup.rdiv (h.symm u) (g.symm 1) :=
      Quasigroup.eq_rdiv_iff.mpr <| h.injective <| by
        rw [his, f.apply_symm_apply, g.apply_symm_apply, mul_one, h.apply_symm_apply]
    have hv : g.symm v = Quasigroup.ldiv (f.symm 1) (h.symm v) :=
      Quasigroup.eq_ldiv_iff.mpr <| h.injective <| by
        rw [his, f.apply_symm_apply, g.apply_symm_apply, one_mul, h.apply_symm_apply]
    simpa only [PrincipalIsotope.mul_val, ← hu, ← hv] using hinv

@[simp, grind =] theorem IsIsotopism.mulEquivPrincipalIsotope_apply {f g h : L ≃ M}
    (his : IsIsotopism f g h) (m : M) :
    his.mulEquivPrincipalIsotope m = ⟨h.symm m⟩ := rfl

@[simp, grind =] theorem IsIsotopism.mulEquivPrincipalIsotope_symm_apply {f g h : L ≃ M}
    (his : IsIsotopism f g h) (x : PrincipalIsotope (g.symm 1) (f.symm 1)) :
    his.mulEquivPrincipalIsotope.symm x = h x.val := rfl

end Isotopism

/-! ### Universal and Semi-Universal Loop Properties -/

section UniversalProperties
variable (P : ∀ (Q : Type u) [Loop Q], Prop) (L : Type u) [Loop L]

/-- A loop `L` is left semi-universally `P` if every left loop isotope `PrincipalIsotope a 1`
satisfies `P`. -/
def IsLeftSemiUniversal : Prop := ∀ a : L, P (PrincipalIsotope a (1 : L))

/-- A loop `L` is right semi-universally `P` if every right loop isotope `PrincipalIsotope 1 b`
satisfies `P`. -/
def IsRightSemiUniversal : Prop := ∀ b : L, P (PrincipalIsotope (1 : L) b)

/-- A loop `L` is semi-universally `P` if it is both left and right semi-universally `P`. -/
def IsSemiUniversal : Prop := IsLeftSemiUniversal P L ∧ IsRightSemiUniversal P L

/-- A loop `L` is universally `P` if every principal loop isotope `PrincipalIsotope a b`
satisfies `P`. -/
def IsUniversal : Prop := ∀ a b : L, P (PrincipalIsotope a b)

variable {P L}

@[simp, grind =] theorem isLeftSemiUniversal_iff :
    IsLeftSemiUniversal P L ↔ ∀ a : L, P (PrincipalIsotope a (1 : L)) := Iff.rfl

@[simp, grind =] theorem isRightSemiUniversal_iff :
    IsRightSemiUniversal P L ↔ ∀ b : L, P (PrincipalIsotope (1 : L) b) := Iff.rfl

@[simp, grind =] theorem isSemiUniversal_iff :
    IsSemiUniversal P L ↔ IsLeftSemiUniversal P L ∧ IsRightSemiUniversal P L := Iff.rfl

@[simp, grind =] theorem isUniversal_iff :
    IsUniversal P L ↔ ∀ a b : L, P (PrincipalIsotope a b) := Iff.rfl

theorem IsUniversal.isSemiUniversal (h : IsUniversal P L) : IsSemiUniversal P L :=
  ⟨fun a ↦ h a 1, fun b ↦ h 1 b⟩

theorem IsSemiUniversal.isLeftSemiUniversal (h : IsSemiUniversal P L) :
    IsLeftSemiUniversal P L := h.1

theorem IsSemiUniversal.isRightSemiUniversal (h : IsSemiUniversal P L) :
    IsRightSemiUniversal P L := h.2

/-- Any isomorphism-invariant loop property holds universally on `L` if and only if it holds on
`L` and on every loop isotopic to `L`. -/
theorem isUniversal_iff_forall_isIsotopism
    (hiso : ∀ {Q₁ Q₂ : Type u} [Loop Q₁] [Loop Q₂], (Q₁ ≃* Q₂) → P Q₁ → P Q₂) :
    IsUniversal P L ↔
      ∀ (M : Type u) [Loop M] (f g h : L ≃ M), IsIsotopism f g h → P M := by
  refine ⟨fun hU M _ f g h his ↦ ?_, fun hM a b ↦ ?_⟩
  · exact hiso his.mulEquivPrincipalIsotope.symm (hU (g.symm 1) (f.symm 1))
  · exact hM (PrincipalIsotope a b)
      ((Quasigroup.rightMulPerm a).trans (PrincipalIsotope.equiv a b).symm)
      ((Quasigroup.leftMulPerm b).trans (PrincipalIsotope.equiv a b).symm)
      (PrincipalIsotope.equiv a b).symm fun x y ↦ PrincipalIsotope.ext <| by
        change x * y = Quasigroup.rdiv (x * a) a * Quasigroup.ldiv b (b * y)
        rw [Quasigroup.mul_rdiv_cancel, Quasigroup.ldiv_mul_cancel]

/-- Any isomorphism-invariant property that holds universally on `L` holds on `L` itself. -/
theorem IsUniversal.self
    (hiso : ∀ {Q₁ Q₂ : Type u} [Loop Q₁] [Loop Q₂], (Q₁ ≃* Q₂) → P Q₁ → P Q₂)
    (h : IsUniversal P L) : P L :=
  hiso PrincipalIsotope.equivSelfOneOne (h 1 1)

/-- Any isomorphism-invariant property that holds left semi-universally on `L` holds on `L`. -/
theorem IsLeftSemiUniversal.self
    (hiso : ∀ {Q₁ Q₂ : Type u} [Loop Q₁] [Loop Q₂], (Q₁ ≃* Q₂) → P Q₁ → P Q₂)
    (h : IsLeftSemiUniversal P L) : P L :=
  hiso PrincipalIsotope.equivSelfOneOne (h 1)

/-- Any isomorphism-invariant property that holds right semi-universally on `L` holds on `L`. -/
theorem IsRightSemiUniversal.self
    (hiso : ∀ {Q₁ Q₂ : Type u} [Loop Q₁] [Loop Q₂], (Q₁ ≃* Q₂) → P Q₁ → P Q₂)
    (h : IsRightSemiUniversal P L) : P L :=
  hiso PrincipalIsotope.equivSelfOneOne (h 1)

end UniversalProperties

end Loop
