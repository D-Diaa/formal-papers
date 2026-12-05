module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Basic

/-!
# Quasigroups, Loops, Nuclei, Varieties, and Non-Associative Witnesses
Foundational theory of quasigroups and loops: left and right division, multiplication permutations,
cancellation, group embeddings, binary products, left and right inverses, homomorphism preservation,
inverse properties, subloops, nuclei and center, classical loop varieties (commutative, left/right
Bol, Moufang), and three finite `[Nontrivial]` non-associative separating witnesses.

## Main declarations
- `Quasigroup`, `Quasigroup.leftMulPerm`, `Quasigroup.rightMulPerm`, `Quasigroup.mul_left_cancel`,
  `Quasigroup.mul_right_cancel`, `Quasigroup.instIsLeftCancelMul`,
  `Quasigroup.instIsRightCancelMul`, `Quasigroup.ldiv_eq_iff`, `Quasigroup.rdiv_eq_iff`,
  `Prod.instQuasigroup`: quasigroups, cancellation, and binary products.
- `Loop`, `Group.toLoop`, `Prod.instLoop`, `Loop.leftInv`, `Loop.rightInv`, `Loop.map_ldiv`,
  `Loop.map_rdiv`, `Loop.map_leftInv`, `Loop.map_rightInv`, `Loop.HasTwoSidedInverses`,
  `Loop.HasLeftInverseProperty`, `Loop.HasRightInverseProperty`, `Loop.HasInverseProperty`:
  loops, inverses, homomorphism preservation, and inverse properties.
- `Loop.IsSubloop`, `Loop.subloopClosure`, `Loop.leftNucleus`, `Loop.midNucleus`,
  `Loop.rightNucleus`, `Loop.nucleus`, `Loop.center`, `Loop.isSubloop_nucleus`,
  `Loop.nucleus_eq_univ_iff_mul_assoc`, `Loop.groupOfMulAssoc`: subloops, nuclei, and center.
- `Loop.IsCommutative`, `Loop.IsLeftBol`, `Loop.IsRightBol`, `Loop.IsMoufang`,
  `Loop.IsLeftBol.hasLeftInverseProperty`, `Loop.IsLeftBol.hasTwoSidedInverses`,
  `Loop.IsLeftBol.leftNucleus_eq_midNucleus`,
  `Loop.IsLeftBol.midNucleus_inter_rightNucleus_eq_nucleus`, `Loop.IsMoufang.isLeftBol`,
  `Loop.IsMoufang.hasInverseProperty`, `Loop.IsMoufang.isRightBol`: loop varieties.
- `Loop.CommLoop6`, `Loop.LeftBolLoop8`, `Loop.OctonionUnitLoop`,
  `Loop.OctonionUnitLoop.mul_assoc_of_two_gen`: finite `[Nontrivial]` non-associative witnesses.
-/

@[expose] public section

/-! ### Quasigroups -/
/-- A quasigroup is a magma `(Q, *)` equipped with left division `ldiv` and right division `rdiv`
satisfying the four cancellation laws, so left and right multiplication by every element are
bijections. -/
class Quasigroup (Q : Type*) extends Mul Q where
  /-- Left division `ldiv x y`, the unique solution `z` to `x * z = y`. -/
  ldiv : Q → Q → Q
  /-- Right division `rdiv x y`, the unique solution `z` to `z * y = x`. -/
  rdiv : Q → Q → Q
  /-- Left multiplication cancels left division: `x * ldiv x y = y`. -/
  mul_ldiv_cancel : ∀ x y : Q, x * ldiv x y = y
  /-- Left division cancels left multiplication: `ldiv x (x * y) = y`. -/
  ldiv_mul_cancel : ∀ x y : Q, ldiv x (x * y) = y
  /-- Right multiplication cancels right division: `rdiv x y * y = x`. -/
  rdiv_mul_cancel : ∀ x y : Q, rdiv x y * y = x
  /-- Right division cancels right multiplication: `rdiv (x * y) y = x`. -/
  mul_rdiv_cancel : ∀ x y : Q, rdiv (x * y) y = x
attribute [simp, grind =] Quasigroup.mul_ldiv_cancel Quasigroup.ldiv_mul_cancel
  Quasigroup.rdiv_mul_cancel Quasigroup.mul_rdiv_cancel

namespace Quasigroup
section Basic
variable {Q : Type*} [Quasigroup Q]
/-- Left multiplication by `x : Q` as a permutation `Equiv.Perm Q`, with inverse `ldiv x`. -/
def leftMulPerm (x : Q) : Equiv.Perm Q where
  toFun y := x * y
  invFun y := ldiv x y
  left_inv := ldiv_mul_cancel x
  right_inv := mul_ldiv_cancel x

@[simp, grind =] theorem leftMulPerm_apply (x y : Q) : leftMulPerm x y = x * y := rfl

@[simp, grind =] theorem leftMulPerm_symm_apply (x y : Q) :
    (leftMulPerm x).symm y = ldiv x y := rfl

/-- Right multiplication by `x : Q` as a permutation `Equiv.Perm Q`, with inverse `rdiv · x`. -/
def rightMulPerm (x : Q) : Equiv.Perm Q where
  toFun y := y * x
  invFun y := rdiv y x
  left_inv y := mul_rdiv_cancel y x
  right_inv y := rdiv_mul_cancel y x

@[simp, grind =] theorem rightMulPerm_apply (x y : Q) : rightMulPerm x y = y * x := rfl

@[simp, grind =] theorem rightMulPerm_symm_apply (x y : Q) :
    (rightMulPerm x).symm y = rdiv y x := rfl

/-- Left cancellation in a quasigroup. -/
theorem mul_left_cancel {x y z : Q} (h : x * y = x * z) : y = z := by
  have h' := congrArg (ldiv x) h; simpa only [ldiv_mul_cancel] using h'

/-- Right cancellation in a quasigroup. -/
theorem mul_right_cancel {x y z : Q} (h : y * x = z * x) : y = z := by
  have h' := congrArg (fun w ↦ rdiv w x) h; simpa only [mul_rdiv_cancel] using h'

/-- Every quasigroup is left-cancellative. -/
instance instIsLeftCancelMul : IsLeftCancelMul Q where mul_left_cancel _ _ _ := mul_left_cancel

/-- Every quasigroup is right-cancellative. -/
instance instIsRightCancelMul : IsRightCancelMul Q where mul_right_cancel _ _ _ := mul_right_cancel

theorem ldiv_eq_iff {x y z : Q} : ldiv x y = z ↔ x * z = y :=
  ⟨fun h ↦ by rw [← h, mul_ldiv_cancel], fun h ↦ by rw [← h, ldiv_mul_cancel]⟩

theorem eq_ldiv_iff {x y z : Q} : z = ldiv x y ↔ x * z = y := eq_comm.trans ldiv_eq_iff

theorem rdiv_eq_iff {x y z : Q} : rdiv x y = z ↔ z * y = x :=
  ⟨fun h ↦ by rw [← h, rdiv_mul_cancel], fun h ↦ by rw [← h, mul_rdiv_cancel]⟩

theorem eq_rdiv_iff {x y z : Q} : z = rdiv x y ↔ z * y = x := eq_comm.trans rdiv_eq_iff
end Basic
end Quasigroup

/-- Direct product of two quasigroups, with coordinatewise multiplication and divisions. -/
instance Prod.instQuasigroup {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] :
    Quasigroup (Q₁ × Q₂) where
  ldiv p q := (Quasigroup.ldiv p.1 q.1, Quasigroup.ldiv p.2 q.2)
  rdiv p q := (Quasigroup.rdiv p.1 q.1, Quasigroup.rdiv p.2 q.2)
  mul_ldiv_cancel _ _ := Prod.ext (Quasigroup.mul_ldiv_cancel _ _) (Quasigroup.mul_ldiv_cancel _ _)
  ldiv_mul_cancel _ _ := Prod.ext (Quasigroup.ldiv_mul_cancel _ _) (Quasigroup.ldiv_mul_cancel _ _)
  rdiv_mul_cancel _ _ := Prod.ext (Quasigroup.rdiv_mul_cancel _ _) (Quasigroup.rdiv_mul_cancel _ _)
  mul_rdiv_cancel _ _ := Prod.ext (Quasigroup.mul_rdiv_cancel _ _) (Quasigroup.mul_rdiv_cancel _ _)

namespace Prod
variable {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂]
@[simp, grind =] theorem fst_ldiv (p q : Q₁ × Q₂) :
    (Quasigroup.ldiv p q).1 = Quasigroup.ldiv p.1 q.1 := rfl

@[simp, grind =] theorem snd_ldiv (p q : Q₁ × Q₂) :
    (Quasigroup.ldiv p q).2 = Quasigroup.ldiv p.2 q.2 := rfl

@[simp, grind =] theorem fst_rdiv (p q : Q₁ × Q₂) :
    (Quasigroup.rdiv p q).1 = Quasigroup.rdiv p.1 q.1 := rfl

@[simp, grind =] theorem snd_rdiv (p q : Q₁ × Q₂) :
    (Quasigroup.rdiv p q).2 = Quasigroup.rdiv p.2 q.2 := rfl
end Prod

/-! ### Loops, Inverses, and Homomorphism Preservation -/
/-- A loop is a quasigroup equipped with a two-sided identity element `1`. -/
class Loop (L : Type*) extends Quasigroup L, MulOneClass L

/-- Every group is a loop with left division `x⁻¹ * y` and right division `x * y⁻¹`. -/
instance (priority := 100) Group.toLoop {G : Type*} [Group G] : Loop G where
  ldiv x y := x⁻¹ * y
  rdiv x y := x * y⁻¹
  mul_ldiv_cancel _ _ := mul_inv_cancel_left _ _
  ldiv_mul_cancel _ _ := inv_mul_cancel_left _ _
  rdiv_mul_cancel _ _ := inv_mul_cancel_right _ _
  mul_rdiv_cancel _ _ := mul_inv_cancel_right _ _

/-- Direct product of two loops, with coordinatewise operations and identity `(1, 1)`. -/
instance Prod.instLoop {Q L : Type*} [Loop Q] [Loop L] : Loop (Q × L) where
  toQuasigroup := Prod.instQuasigroup
  one_mul := one_mul
  mul_one := mul_one

namespace Loop
section Basic
variable {L M : Type*} [Loop L] [Loop M]
@[simp, grind =] theorem one_ldiv (x : L) : Quasigroup.ldiv 1 x = x :=
  Quasigroup.ldiv_eq_iff.mpr (one_mul x)

@[simp, grind =] theorem rdiv_one (x : L) : Quasigroup.rdiv x 1 = x :=
  Quasigroup.rdiv_eq_iff.mpr (mul_one x)

@[simp, grind =] theorem ldiv_self (x : L) : Quasigroup.ldiv x x = 1 :=
  Quasigroup.ldiv_eq_iff.mpr (mul_one x)

@[simp, grind =] theorem rdiv_self (x : L) : Quasigroup.rdiv x x = 1 :=
  Quasigroup.rdiv_eq_iff.mpr (one_mul x)

/-- The unique left inverse `leftInv x` of `x : L`, satisfying `leftInv x * x = 1`. -/
def leftInv (x : L) : L := Quasigroup.rdiv 1 x

/-- The unique right inverse `rightInv x` of `x : L`, satisfying `x * rightInv x = 1`. -/
def rightInv (x : L) : L := Quasigroup.ldiv x 1

theorem leftInv_def (x : L) : leftInv x = Quasigroup.rdiv 1 x := rfl

theorem rightInv_def (x : L) : rightInv x = Quasigroup.ldiv x 1 := rfl

@[simp, grind =] theorem leftInv_mul (x : L) : leftInv x * x = 1 := Quasigroup.rdiv_mul_cancel 1 x

@[simp, grind =] theorem mul_rightInv (x : L) : x * rightInv x = 1 := Quasigroup.mul_ldiv_cancel x 1

@[simp, grind =] theorem leftInv_one : leftInv (1 : L) = 1 := rdiv_self 1

@[simp, grind =] theorem rightInv_one : rightInv (1 : L) = 1 := ldiv_self 1

theorem leftInv_eq_iff {x y : L} : leftInv x = y ↔ y * x = 1 := Quasigroup.rdiv_eq_iff

theorem rightInv_eq_iff {x y : L} : rightInv x = y ↔ x * y = 1 := Quasigroup.ldiv_eq_iff

@[simp, grind =] theorem leftInv_rightInv (x : L) : leftInv (rightInv x) = x :=
  leftInv_eq_iff.mpr (mul_rightInv x)

@[simp, grind =] theorem rightInv_leftInv (x : L) : rightInv (leftInv x) = x :=
  rightInv_eq_iff.mpr (leftInv_mul x)

/-- Every `MulOneClass` homomorphism `f : L →* M` between loops preserves left division. -/
@[simp, grind =] theorem map_ldiv (f : L →* M) (x y : L) :
    f (Quasigroup.ldiv x y) = Quasigroup.ldiv (f x) (f y) :=
  Quasigroup.mul_left_cancel (x := f x) <| by
    rw [← map_mul, Quasigroup.mul_ldiv_cancel, Quasigroup.mul_ldiv_cancel]

/-- Every `MulOneClass` homomorphism `f : L →* M` between loops preserves right division. -/
@[simp, grind =] theorem map_rdiv (f : L →* M) (x y : L) :
    f (Quasigroup.rdiv x y) = Quasigroup.rdiv (f x) (f y) :=
  Quasigroup.mul_right_cancel (x := f y) <| by
    rw [← map_mul, Quasigroup.rdiv_mul_cancel, Quasigroup.rdiv_mul_cancel]

/-- Every `MulOneClass` homomorphism `f : L →* M` between loops preserves left inverses. -/
@[simp, grind =] theorem map_leftInv (f : L →* M) (x : L) : f (leftInv x) = leftInv (f x) := by
  simp only [leftInv_def, map_rdiv, map_one]

/-- Every `MulOneClass` homomorphism `f : L →* M` between loops preserves right inverses. -/
@[simp, grind =] theorem map_rightInv (f : L →* M) (x : L) : f (rightInv x) = rightInv (f x) := by
  simp only [rightInv_def, map_ldiv, map_one]
end Basic

section GroupCompat
variable {G : Type*} [Group G]
@[simp] theorem group_ldiv (x y : G) : Quasigroup.ldiv x y = x⁻¹ * y := rfl

@[simp] theorem group_rdiv (x y : G) : Quasigroup.rdiv x y = x * y⁻¹ := rfl

@[simp] theorem group_leftInv (x : G) : leftInv x = x⁻¹ := by
  simp only [leftInv_def, group_rdiv, one_mul]

@[simp] theorem group_rightInv (x : G) : rightInv x = x⁻¹ := by
  simp only [rightInv_def, group_ldiv, mul_one]
end GroupCompat

/-- A loop `L` has two-sided inverses if every element's left and right inverses coincide. -/
def HasTwoSidedInverses (L : Type*) [Loop L] : Prop := ∀ x : L, leftInv x = rightInv x

/-- A loop `L` has the left inverse property if `leftInv x * (x * y) = y` for all `x, y : L`. -/
def HasLeftInverseProperty (L : Type*) [Loop L] : Prop := ∀ x y : L, leftInv x * (x * y) = y

/-- A loop `L` has the right inverse property if `(y * x) * rightInv x = y` for all `x, y : L`. -/
def HasRightInverseProperty (L : Type*) [Loop L] : Prop := ∀ x y : L, (y * x) * rightInv x = y

/-- A loop `L` has the inverse property if it has both the left and right inverse properties. -/
def HasInverseProperty (L : Type*) [Loop L] : Prop :=
  HasLeftInverseProperty L ∧ HasRightInverseProperty L

section InverseProperties
variable {L : Type*} [Loop L]
@[simp, grind =] theorem hasTwoSidedInverses_iff :
    HasTwoSidedInverses L ↔ ∀ x : L, leftInv x = rightInv x := Iff.rfl

@[simp, grind =] theorem hasLeftInverseProperty_iff :
    HasLeftInverseProperty L ↔ ∀ x y : L, leftInv x * (x * y) = y := Iff.rfl

@[simp, grind =] theorem hasRightInverseProperty_iff :
    HasRightInverseProperty L ↔ ∀ x y : L, (y * x) * rightInv x = y := Iff.rfl

@[simp, grind =] theorem hasInverseProperty_iff :
    HasInverseProperty L ↔ HasLeftInverseProperty L ∧ HasRightInverseProperty L := Iff.rfl

/-- The left inverse property implies two-sided inverses. -/
theorem HasLeftInverseProperty.hasTwoSidedInverses (h : HasLeftInverseProperty L) :
    HasTwoSidedInverses L := fun x ↦ by
  have hx := h x (rightInv x); rwa [mul_rightInv, mul_one] at hx

/-- The right inverse property implies two-sided inverses. -/
theorem HasRightInverseProperty.hasTwoSidedInverses (h : HasRightInverseProperty L) :
    HasTwoSidedInverses L := fun x ↦ by
  have hx := h x (leftInv x); rw [leftInv_mul, one_mul] at hx; exact hx.symm

/-- Every loop with the inverse property has two-sided inverses. -/
theorem HasInverseProperty.hasTwoSidedInverses (h : HasInverseProperty L) :
    HasTwoSidedInverses L := h.1.hasTwoSidedInverses

/-- In a loop with two-sided inverses, `leftInv x = rightInv x`. -/
theorem HasTwoSidedInverses.leftInv_eq_rightInv (h : HasTwoSidedInverses L) (x : L) :
    leftInv x = rightInv x := h x

/-- In a loop with two-sided inverses, `leftInv` is an involution. -/
theorem HasTwoSidedInverses.leftInv_leftInv (h : HasTwoSidedInverses L) (x : L) :
    leftInv (leftInv x) = x := by rw [h x, leftInv_rightInv]

/-- In a loop with two-sided inverses, `x * leftInv x = 1`. -/
theorem HasTwoSidedInverses.mul_leftInv (h : HasTwoSidedInverses L) (x : L) :
    x * leftInv x = 1 := by rw [h x, mul_rightInv]

/-- In a loop with the inverse property, `leftInv x = rightInv x`. -/
theorem HasInverseProperty.leftInv_eq_rightInv (h : HasInverseProperty L) (x : L) :
    leftInv x = rightInv x := h.hasTwoSidedInverses x

/-- In a loop with the inverse property, `leftInv (leftInv x) = x`. -/
theorem HasInverseProperty.leftInv_leftInv (h : HasInverseProperty L) (x : L) :
    leftInv (leftInv x) = x := h.hasTwoSidedInverses.leftInv_leftInv x

/-- Anti-automorphic inverse law in a loop with the inverse property:
`leftInv (x * y) = leftInv y * leftInv x`. -/
theorem HasInverseProperty.leftInv_mul_rev (h : HasInverseProperty L) (x y : L) :
    leftInv (x * y) = leftInv y * leftInv x := by
  have h2 := h.hasTwoSidedInverses
  have h1 : leftInv (x * y) * x = rightInv y := by
    have hxy := h.1 (x * y) (rightInv y); rwa [h.2 y x] at hxy
  have h3 := h.2 x (leftInv (x * y)); rw [h1] at h3; rw [← h3, h2 y, h2 x]
end InverseProperties

/-! ### Subloops, Nuclei, and Center -/
/-- The left nucleus `N_λ(L) = {a | ∀ x y, (a * x) * y = a * (x * y)}`. -/
def leftNucleus (L : Type*) [Loop L] : Set L := {a : L | ∀ x y : L, (a * x) * y = a * (x * y)}

/-- The middle nucleus `N_μ(L) = {a | ∀ x y, (x * a) * y = x * (a * y)}`. -/
def midNucleus (L : Type*) [Loop L] : Set L := {a : L | ∀ x y : L, (x * a) * y = x * (a * y)}

/-- The right nucleus `N_ρ(L) = {a | ∀ x y, (x * y) * a = x * (y * a)}`. -/
def rightNucleus (L : Type*) [Loop L] : Set L := {a : L | ∀ x y : L, (x * y) * a = x * (y * a)}

/-- The nucleus `N(L) = N_λ(L) ∩ N_μ(L) ∩ N_ρ(L)` of a loop `L`. -/
def nucleus (L : Type*) [Loop L] : Set L := leftNucleus L ∩ midNucleus L ∩ rightNucleus L

/-- The center `Z(L)` of a loop `L`: elements of `nucleus L` commuting with every element of `L`. -/
def center (L : Type*) [Loop L] : Set L := {a : L | a ∈ nucleus L ∧ ∀ x : L, a * x = x * a}

section Subloop
variable {L : Type*} [Loop L]
/-- A subset `S` of a loop `L` is a subloop if it contains `1` and is closed under multiplication,
left division, and right division. -/
def IsSubloop (S : Set L) : Prop :=
  (1 : L) ∈ S ∧ (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) ∧
  (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → Quasigroup.ldiv x y ∈ S) ∧
  (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → Quasigroup.rdiv x y ∈ S)

@[simp, grind =] theorem isSubloop_iff {S : Set L} :
    IsSubloop S ↔ (1 : L) ∈ S ∧ (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → x * y ∈ S) ∧
      (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → Quasigroup.ldiv x y ∈ S) ∧
      (∀ ⦃x y : L⦄, x ∈ S → y ∈ S → Quasigroup.rdiv x y ∈ S) := Iff.rfl

theorem IsSubloop.one_mem {S : Set L} (hS : IsSubloop S) : (1 : L) ∈ S := hS.1

theorem IsSubloop.mul_mem {S : Set L} (hS : IsSubloop S) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    x * y ∈ S := hS.2.1 hx hy

theorem IsSubloop.ldiv_mem {S : Set L} (hS : IsSubloop S) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    Quasigroup.ldiv x y ∈ S := hS.2.2.1 hx hy

theorem IsSubloop.rdiv_mem {S : Set L} (hS : IsSubloop S) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    Quasigroup.rdiv x y ∈ S := hS.2.2.2 hx hy

/-- The intersection of two subloops is a subloop. -/
theorem IsSubloop.inter {S T : Set L} (hS : IsSubloop S) (hT : IsSubloop T) :
    IsSubloop (S ∩ T) :=
  ⟨⟨hS.one_mem, hT.one_mem⟩, fun _ _ hx hy ↦ ⟨hS.mul_mem hx.1 hy.1, hT.mul_mem hx.2 hy.2⟩,
    fun _ _ hx hy ↦ ⟨hS.ldiv_mem hx.1 hy.1, hT.ldiv_mem hx.2 hy.2⟩,
    fun _ _ hx hy ↦ ⟨hS.rdiv_mem hx.1 hy.1, hT.rdiv_mem hx.2 hy.2⟩⟩

/-- The whole loop `Set.univ` is a subloop. -/
theorem isSubloop_univ : IsSubloop (Set.univ : Set L) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The subloop generated by `S : Set L`: the intersection of all subloops containing `S`. -/
def subloopClosure (S : Set L) : Set L := ⋂₀ {H : Set L | IsSubloop H ∧ S ⊆ H}

theorem subloopClosure_def (S : Set L) :
    subloopClosure S = ⋂₀ {H : Set L | IsSubloop H ∧ S ⊆ H} := rfl

/-- `subloopClosure S` is a subloop of `L`. -/
theorem isSubloop_subloopClosure (S : Set L) : IsSubloop (subloopClosure S) :=
  ⟨fun _ hH ↦ hH.1.one_mem, fun _ _ hx hy H hH ↦ hH.1.mul_mem (hx H hH) (hy H hH),
    fun _ _ hx hy H hH ↦ hH.1.ldiv_mem (hx H hH) (hy H hH),
    fun _ _ hx hy H hH ↦ hH.1.rdiv_mem (hx H hH) (hy H hH)⟩

/-- Any subset `S` is contained in `subloopClosure S`. -/
theorem subset_subloopClosure (S : Set L) : S ⊆ subloopClosure S := fun _ hx _ hH ↦ hH.2 hx

/-- `subloopClosure S` is contained in every subloop containing `S`. -/
theorem subloopClosure_minimal {S H : Set L} (hH : IsSubloop H) (hSH : S ⊆ H) :
    subloopClosure S ⊆ H := fun _ hx ↦ hx H ⟨hH, hSH⟩

@[simp, grind =] theorem mem_leftNucleus_iff {a : L} :
    a ∈ leftNucleus L ↔ ∀ x y : L, (a * x) * y = a * (x * y) := Iff.rfl

@[simp, grind =] theorem mem_midNucleus_iff {a : L} :
    a ∈ midNucleus L ↔ ∀ x y : L, (x * a) * y = x * (a * y) := Iff.rfl

@[simp, grind =] theorem mem_rightNucleus_iff {a : L} :
    a ∈ rightNucleus L ↔ ∀ x y : L, (x * y) * a = x * (y * a) := Iff.rfl

@[simp, grind =] theorem mem_nucleus_iff {a : L} :
    a ∈ nucleus L ↔ a ∈ leftNucleus L ∧ a ∈ midNucleus L ∧ a ∈ rightNucleus L := by
  simp only [nucleus, Set.mem_inter_iff, and_assoc]

@[simp, grind =] theorem mem_center_iff {a : L} :
    a ∈ center L ↔ a ∈ nucleus L ∧ ∀ x : L, a * x = x * a := Iff.rfl

/-- `1` belongs to `leftNucleus L`. -/
theorem one_mem_leftNucleus : (1 : L) ∈ leftNucleus L := fun _ _ ↦ by simp only [one_mul]

/-- `1` belongs to `midNucleus L`. -/
theorem one_mem_midNucleus : (1 : L) ∈ midNucleus L := fun _ _ ↦ by simp only [mul_one, one_mul]

/-- `1` belongs to `rightNucleus L`. -/
theorem one_mem_rightNucleus : (1 : L) ∈ rightNucleus L := fun _ _ ↦ by simp only [mul_one]

/-- `1` belongs to `nucleus L`. -/
theorem one_mem_nucleus : (1 : L) ∈ nucleus L :=
  mem_nucleus_iff.mpr ⟨one_mem_leftNucleus, one_mem_midNucleus, one_mem_rightNucleus⟩

/-- `1` belongs to `center L`. -/
theorem one_mem_center : (1 : L) ∈ center L :=
  ⟨one_mem_nucleus, fun _ ↦ by rw [one_mul, mul_one]⟩

/-- `leftNucleus L` is closed under multiplication. -/
theorem mul_mem_leftNucleus {a b : L} (ha : a ∈ leftNucleus L) (hb : b ∈ leftNucleus L) :
    a * b ∈ leftNucleus L := fun x y ↦ by rw [ha b x, ha (b * x) y, hb x y, ha b (x * y)]

/-- `midNucleus L` is closed under multiplication. -/
theorem mul_mem_midNucleus {a b : L} (ha : a ∈ midNucleus L) (hb : b ∈ midNucleus L) :
    a * b ∈ midNucleus L := fun x y ↦ by rw [← ha x b, hb (x * a) y, ha x (b * y), ← hb a y]

/-- `rightNucleus L` is closed under multiplication. -/
theorem mul_mem_rightNucleus {a b : L} (ha : a ∈ rightNucleus L) (hb : b ∈ rightNucleus L) :
    a * b ∈ rightNucleus L := fun x y ↦ by rw [← hb (x * y) a, ha x y, hb x (y * a), hb y a]

/-- `nucleus L` is closed under multiplication. -/
theorem mul_mem_nucleus {a b : L} (ha : a ∈ nucleus L) (hb : b ∈ nucleus L) :
    a * b ∈ nucleus L := by
  rw [mem_nucleus_iff] at ha hb ⊢
  exact ⟨mul_mem_leftNucleus ha.1 hb.1, mul_mem_midNucleus ha.2.1 hb.2.1,
    mul_mem_rightNucleus ha.2.2 hb.2.2⟩

/-- `center L` is closed under multiplication. -/
theorem mul_mem_center {a b : L} (ha : a ∈ center L) (hb : b ∈ center L) :
    a * b ∈ center L := by
  refine ⟨mul_mem_nucleus ha.1 hb.1, fun x ↦ ?_⟩
  have han := mem_nucleus_iff.mp ha.1; have hbn := mem_nucleus_iff.mp hb.1
  calc (a * b) * x = a * (x * b) := by rw [han.1 b x, hb.2 x]
    _ = (x * a) * b := by rw [← han.1 x b, ha.2 x]
    _ = x * (a * b) := hbn.2.2 x a

/-- `leftNucleus L` is a subloop of `L`. -/
theorem isSubloop_leftNucleus : IsSubloop (leftNucleus L) := by
  refine ⟨one_mem_leftNucleus, fun _ _ ha hb ↦ mul_mem_leftNucleus ha hb, ?_, ?_⟩
  · intro a b ha hb x y
    apply Quasigroup.mul_left_cancel (x := a)
    calc a * ((Quasigroup.ldiv a b * x) * y) = b * (x * y) := by
          rw [← ha, ← ha, Quasigroup.mul_ldiv_cancel, hb x y]
      _ = a * (Quasigroup.ldiv a b * (x * y)) := by rw [← ha, Quasigroup.mul_ldiv_cancel]
  · intro a b ha hb
    have hri : rightInv b ∈ leftNucleus L := fun x y ↦ Quasigroup.mul_left_cancel (x := b) <| by
      rw [← hb, ← hb, mul_rightInv, one_mul, ← hb, mul_rightInv, one_mul]
    have hri_mul : rightInv b * b = 1 :=
      Quasigroup.mul_left_cancel (x := b) <| by rw [← hb, mul_rightInv, one_mul, mul_one]
    have hrdiv : Quasigroup.rdiv a b = a * rightInv b :=
      Quasigroup.rdiv_eq_iff.mpr <| by rw [ha, hri_mul, mul_one]
    rw [hrdiv]; exact mul_mem_leftNucleus ha hri

/-- `midNucleus L` is a subloop of `L`. -/
theorem isSubloop_midNucleus : IsSubloop (midNucleus L) := by
  have inv_eq : ∀ {a : L}, a ∈ midNucleus L → leftInv a = rightInv a := fun {a} ha ↦ by
    have h := ha (leftInv a) (rightInv a)
    rw [leftInv_mul, mul_rightInv, one_mul, mul_one] at h; exact h.symm
  have rdiv_eq : ∀ {a : L}, a ∈ midNucleus L → ∀ x : L, Quasigroup.rdiv x a = x * rightInv a :=
    fun {a} ha x ↦ by
      have h := ha (Quasigroup.rdiv x a) (rightInv a)
      rw [Quasigroup.rdiv_mul_cancel, mul_rightInv, mul_one] at h; exact h.symm
  have ldiv_eq : ∀ {a : L}, a ∈ midNucleus L → ∀ x : L, Quasigroup.ldiv a x = rightInv a * x :=
    fun {a} ha x ↦ by
      have h := ha (leftInv a) (Quasigroup.ldiv a x)
      rw [leftInv_mul, Quasigroup.mul_ldiv_cancel, one_mul, inv_eq ha] at h; exact h
  have inv_mem : ∀ {a : L}, a ∈ midNucleus L → rightInv a ∈ midNucleus L := fun {a} ha x y ↦ by
    let v := Quasigroup.ldiv a y
    have hv : a * v = y := Quasigroup.mul_ldiv_cancel a y
    calc (x * rightInv a) * y = ((x * rightInv a) * a) * v := by rw [← hv, ← ha]
      _ = x * (rightInv a * y) := by rw [← rdiv_eq ha x, Quasigroup.rdiv_mul_cancel, ← ldiv_eq ha y]
  refine ⟨one_mem_midNucleus, fun _ _ ha hb ↦ mul_mem_midNucleus ha hb, ?_, ?_⟩
  · intro a b ha hb; rw [ldiv_eq ha b]; exact mul_mem_midNucleus (inv_mem ha) hb
  · intro a b ha hb; rw [rdiv_eq hb a]; exact mul_mem_midNucleus ha (inv_mem hb)

/-- `rightNucleus L` is a subloop of `L`. -/
theorem isSubloop_rightNucleus : IsSubloop (rightNucleus L) := by
  refine ⟨one_mem_rightNucleus, fun _ _ ha hb ↦ mul_mem_rightNucleus ha hb, ?_, ?_⟩
  · intro a b ha hb
    have hli : leftInv a ∈ rightNucleus L := fun x y ↦ Quasigroup.mul_right_cancel (x := a) <| by
      rw [ha, leftInv_mul, mul_one, ha, ha, leftInv_mul, mul_one]
    have hli_mul : a * leftInv a = 1 :=
      Quasigroup.mul_right_cancel (x := a) <| by rw [ha, leftInv_mul, mul_one, one_mul]
    have hldiv : Quasigroup.ldiv a b = leftInv a * b :=
      Quasigroup.ldiv_eq_iff.mpr <| by rw [← hb, hli_mul, one_mul]
    rw [hldiv]; exact mul_mem_rightNucleus hli hb
  · intro a b ha hb x y
    apply Quasigroup.mul_right_cancel (x := b)
    calc ((x * y) * Quasigroup.rdiv a b) * b = x * (y * (Quasigroup.rdiv a b * b)) := by
          rw [hb, Quasigroup.rdiv_mul_cancel, ha x y]
      _ = (x * (y * Quasigroup.rdiv a b)) * b := by rw [hb, hb]

/-- `nucleus L` is a subloop of `L`. -/
theorem isSubloop_nucleus : IsSubloop (nucleus L) :=
  (isSubloop_leftNucleus.inter isSubloop_midNucleus).inter isSubloop_rightNucleus

/-- `center L` is a subloop of `L`. -/
theorem isSubloop_center : IsSubloop (center L) := by
  refine ⟨one_mem_center, fun _ _ ha hb ↦ mul_mem_center ha hb, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨isSubloop_nucleus.ldiv_mem ha.1 hb.1, fun x ↦ Quasigroup.mul_left_cancel (x := a) ?_⟩
    have han := mem_nucleus_iff.mp ha.1
    let d := Quasigroup.ldiv a b; have hd : a * d = b := Quasigroup.mul_ldiv_cancel a b
    calc a * (d * x) = b * x := by rw [← han.1, hd]
      _ = x * (a * d) := by rw [hb.2 x, hd]
      _ = (a * x) * d := by rw [← han.2.1, ← ha.2 x]
      _ = a * (x * d) := han.1 _ _
  · intro a b ha hb
    refine ⟨isSubloop_nucleus.rdiv_mem ha.1 hb.1, fun x ↦ Quasigroup.mul_right_cancel (x := b) ?_⟩
    have hbn := mem_nucleus_iff.mp hb.1
    let d := Quasigroup.rdiv a b; have hd : d * b = a := Quasigroup.rdiv_mul_cancel a b
    calc (d * x) * b = d * (b * x) := by rw [hbn.2.2, ← hb.2 x]
      _ = x * (d * b) := by rw [← hbn.2.1, hd, ha.2 x]
      _ = (x * d) * b := (hbn.2.2 _ _).symm

/-- A loop `L` has `nucleus L = Set.univ` if and only if multiplication on `L` is associative. -/
theorem nucleus_eq_univ_iff_mul_assoc :
    nucleus L = Set.univ ↔ ∀ x y z : L, (x * y) * z = x * (y * z) := by
  constructor
  · intro h x y z; exact (mem_nucleus_iff.mp (h.symm ▸ Set.mem_univ x)).1 y z
  · intro h; ext a
    simp only [mem_nucleus_iff, mem_leftNucleus_iff, mem_midNucleus_iff, mem_rightNucleus_iff,
      Set.mem_univ, iff_true]
    exact ⟨fun x y ↦ h a x y, fun x y ↦ h x a y, fun x y ↦ h x y a⟩

/-- An associative loop carries a canonical `Group` structure sharing `Loop.toMulOneClass`. -/
@[instance_reducible]
def groupOfMulAssoc (h : ∀ x y z : L, (x * y) * z = x * (y * z)) : Group L where
  toMulOneClass := Loop.toMulOneClass
  mul_assoc := h
  inv := leftInv
  inv_mul_cancel := leftInv_mul
end Subloop

section SubloopHom
variable {L Q : Type*} [Loop L] [Loop Q]
/-- The image of a loop homomorphism `f : L →* Q` is a subloop of `Q`. -/
theorem isSubloop_range (f : L →* Q) : IsSubloop (Set.range f) :=
  ⟨⟨1, map_one f⟩,
    fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x * y, by rw [map_mul, hx, hy]⟩,
    fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨Quasigroup.ldiv x y, by rw [map_ldiv, hx, hy]⟩,
    fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨Quasigroup.rdiv x y, by rw [map_rdiv, hx, hy]⟩⟩

/-- The kernel `{x : L | f x = 1}` of a loop homomorphism `f : L →* Q` is a subloop of `L`. -/
theorem isSubloop_ker (f : L →* Q) : IsSubloop {x : L | f x = 1} := by
  refine ⟨map_one f, ?_, ?_, ?_⟩
  · intro x y hx hy; change f (x * y) = 1; rw [map_mul, hx, hy, mul_one]
  · intro x y hx hy; change f (Quasigroup.ldiv x y) = 1; rw [map_ldiv, hx, hy, ldiv_self]
  · intro x y hx hy; change f (Quasigroup.rdiv x y) = 1; rw [map_rdiv, hx, hy, rdiv_self]
end SubloopHom

/-! ### Loop Varieties: Commutative, Left/Right Bol, and Moufang Loops -/
/-- A loop `L` is commutative if `x * y = y * x` for all `x, y : L`. -/
def IsCommutative (L : Type*) [Loop L] : Prop := ∀ x y : L, x * y = y * x

/-- A loop `L` is a left Bol loop if `x * (y * (x * z)) = (x * (y * x)) * z` for all `x, y, z`. -/
def IsLeftBol (L : Type*) [Loop L] : Prop :=
  ∀ x y z : L, x * (y * (x * z)) = (x * (y * x)) * z

/-- A loop `L` is a right Bol loop if `((z * x) * y) * x = z * ((x * y) * x)` for all `x, y, z`. -/
def IsRightBol (L : Type*) [Loop L] : Prop :=
  ∀ x y z : L, ((z * x) * y) * x = z * ((x * y) * x)

/-- A loop `L` is a Moufang loop if `x * (y * (x * z)) = ((x * y) * x) * z` for all `x, y, z`. -/
def IsMoufang (L : Type*) [Loop L] : Prop :=
  ∀ x y z : L, x * (y * (x * z)) = ((x * y) * x) * z

section Varieties
variable {L : Type*} [Loop L]
@[simp, grind =] theorem isCommutative_iff :
    IsCommutative L ↔ ∀ x y : L, x * y = y * x := Iff.rfl

@[simp, grind =] theorem isLeftBol_iff :
    IsLeftBol L ↔ ∀ x y z : L, x * (y * (x * z)) = (x * (y * x)) * z := Iff.rfl

@[simp, grind =] theorem isRightBol_iff :
    IsRightBol L ↔ ∀ x y z : L, ((z * x) * y) * x = z * ((x * y) * x) := Iff.rfl

@[simp, grind =] theorem isMoufang_iff :
    IsMoufang L ↔ ∀ x y z : L, x * (y * (x * z)) = ((x * y) * x) * z := Iff.rfl

/-- Every left Bol loop has the left inverse property. -/
theorem IsLeftBol.hasLeftInverseProperty (h : IsLeftBol L) : HasLeftInverseProperty L :=
  fun x y ↦ by
    have h1 := h x (leftInv x) y; rw [leftInv_mul, mul_one] at h1
    exact Quasigroup.mul_left_cancel h1

/-- Every left Bol loop has two-sided inverses. -/
theorem IsLeftBol.hasTwoSidedInverses (h : IsLeftBol L) : HasTwoSidedInverses L :=
  h.hasLeftInverseProperty.hasTwoSidedInverses

/-- In any left Bol loop, the left and middle nuclei coincide: `N_λ(L) = N_μ(L)`. -/
theorem IsLeftBol.leftNucleus_eq_midNucleus (h : IsLeftBol L) : leftNucleus L = midNucleus L := by
  ext a; constructor
  · intro ha y z
    apply Quasigroup.mul_left_cancel (x := a)
    calc a * ((y * a) * z) = (a * (y * a)) * z := (ha (y * a) z).symm
      _ = a * (y * (a * z)) := (h a y z).symm
  · intro ha w z
    let y := Quasigroup.rdiv w a; have hy : y * a = w := Quasigroup.rdiv_mul_cancel w a
    calc (a * w) * z = (a * (y * a)) * z := by rw [hy]
      _ = a * (y * (a * z)) := (h a y z).symm
      _ = a * (w * z) := by rw [← ha y z, hy]

/-- In any left Bol loop, `N_μ(L) ∩ N_ρ(L) = N(L)`. -/
theorem IsLeftBol.midNucleus_inter_rightNucleus_eq_nucleus (h : IsLeftBol L) :
    midNucleus L ∩ rightNucleus L = nucleus L := by
  rw [nucleus, h.leftNucleus_eq_midNucleus, Set.inter_self]

/-- Every Moufang loop is flexible: `(x * y) * x = x * (y * x)`. -/
theorem IsMoufang.flexible (h : IsMoufang L) (x y : L) : (x * y) * x = x * (y * x) := by
  have h1 := h x y 1; simp only [mul_one] at h1; exact h1.symm

/-- Every Moufang loop is a left Bol loop. -/
theorem IsMoufang.isLeftBol (h : IsMoufang L) : IsLeftBol L :=
  fun x y z ↦ by rw [h x y z, h.flexible x y]

/-- Every Moufang loop has the right inverse property. -/
theorem IsMoufang.hasRightInverseProperty (h : IsMoufang L) : HasRightInverseProperty L :=
  fun x w ↦ by
    let y := Quasigroup.ldiv x w; have h1 := h x y (rightInv x)
    rw [mul_rightInv, mul_one, Quasigroup.mul_ldiv_cancel] at h1; exact h1.symm

/-- Every Moufang loop has the inverse property. -/
theorem IsMoufang.hasInverseProperty (h : IsMoufang L) : HasInverseProperty L :=
  ⟨h.isLeftBol.hasLeftInverseProperty, h.hasRightInverseProperty⟩

/-- Every Moufang loop is a right Bol loop. -/
theorem IsMoufang.isRightBol (h : IsMoufang L) : IsRightBol L := fun x y z ↦ by
  have hip := h.hasInverseProperty
  have h1 := congrArg leftInv (h (leftInv x) (leftInv y) (leftInv z))
  simp only [hip.leftInv_mul_rev, hip.leftInv_leftInv] at h1; rwa [← h.flexible x y] at h1
end Varieties

/-! ### Finite Non-Associative Separating Witnesses -/
private theorem bool_xor_cancel_l : ∀ x y : Bool, xor x (xor x y) = y := by decide

private theorem bool_xor_cancel_r : ∀ x y : Bool, xor (xor x y) y = x := by decide

private theorem bool_xor_cancel3_l : ∀ x y t : Bool, xor (xor x (xor (xor x y) t)) t = y := by
  decide

private theorem bool_xor_cancel3_r : ∀ x y t : Bool, xor (xor (xor (xor x y) t) y) t = x := by
  decide

private theorem bool_xor_bol_lhs : ∀ a b c d e f : Bool,
    xor (xor a (xor (xor b (xor (xor a c) d)) e)) f = xor (xor b c) (xor (xor d e) f) := by decide

/-! #### Witness 1: 6-element non-associative commutative loop `CommLoop6` -/
/-- A 6-element non-associative commutative loop on `Fin 6` with identity `0`, where `x * x = 0`
and distinct nonzero elements multiply via the midpoint quasigroup `3 * ((x - 1) + (y - 1)) mod 5`
shifted to `{1, ..., 5}`. -/
@[ext] structure CommLoop6 where
  /-- Underlying index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

namespace CommLoop6
/-- Multiplication table on `Fin 6` for `CommLoop6`. -/
def mulVal (x y : Fin 6) : Fin 6 :=
  if x = 0 then y else if y = 0 then x else if x = y then 0
  else ⟨1 + (3 * ((x.val - 1) + (y.val - 1))) % 5, by omega⟩

/-- Division table on `Fin 6` for `CommLoop6`. -/
def divVal (x y : Fin 6) : Fin 6 :=
  if x = 0 then y else if y = 0 then x else if x = y then 0
  else ⟨1 + (2 * (y.val - 1) + 4 * (x.val - 1)) % 5, by omega⟩

private theorem zero_mulVal : ∀ x : Fin 6, mulVal 0 x = x := by decide

private theorem mulVal_zero : ∀ x : Fin 6, mulVal x 0 = x := by decide

private theorem mulVal_divVal : ∀ x y : Fin 6, mulVal x (divVal x y) = y := by decide

private theorem divVal_mulVal : ∀ x y : Fin 6, divVal x (mulVal x y) = y := by decide

private theorem mulVal_comm : ∀ x y : Fin 6, mulVal x y = mulVal y x := by decide

/-- Loop structure on `CommLoop6`. -/
instance instLoop : Loop CommLoop6 where
  one := ⟨0⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨divVal x.val y.val⟩
  rdiv x y := ⟨divVal y.val x.val⟩
  one_mul x := CommLoop6.ext (by exact zero_mulVal x.val)
  mul_one x := CommLoop6.ext (by exact mulVal_zero x.val)
  mul_ldiv_cancel x y := CommLoop6.ext (by exact mulVal_divVal x.val y.val)
  ldiv_mul_cancel x y := CommLoop6.ext (by exact divVal_mulVal x.val y.val)
  rdiv_mul_cancel x y := CommLoop6.ext
    (by change mulVal (divVal y.val x.val) y.val = x.val
        rw [mulVal_comm]; exact mulVal_divVal y.val x.val)
  mul_rdiv_cancel x y := CommLoop6.ext
    (by change divVal y.val (mulVal x.val y.val) = x.val
        rw [mulVal_comm]; exact divVal_mulVal y.val x.val)

/-- `CommLoop6` is nontrivial. -/
instance instNontrivial : Nontrivial CommLoop6 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- `CommLoop6` is commutative. -/
theorem isCommutative : IsCommutative CommLoop6 :=
  fun x y ↦ CommLoop6.ext (mulVal_comm x.val y.val)

/-- `CommLoop6` is not associative. -/
theorem not_mul_assoc : ¬ ∀ a b c : CommLoop6, (a * b) * c = a * (b * c) := by
  intro h; have h123 := congrArg CommLoop6.val (h ⟨1⟩ ⟨2⟩ ⟨3⟩); revert h123; decide
end CommLoop6

/-! #### Witness 2: 8-element non-associative left Bol loop `LeftBolLoop8` -/
/-- An 8-element non-associative left Bol loop on `Bool × Bool × Bool`, with multiplication
`(a, b, c) * (d, e, f) = (a ⊕ d, b ⊕ e, c ⊕ f ⊕ (a ∧ b ∧ d))`. -/
@[ext] structure LeftBolLoop8 where
  /-- First Boolean coordinate. -/
  a : Bool
  /-- Second Boolean coordinate. -/
  b : Bool
  /-- Third Boolean coordinate. -/
  c : Bool
  deriving DecidableEq

namespace LeftBolLoop8
private theorem bol8_rhs_frame : ∀ c f i t1 t2 t3 : Bool,
    xor (xor (xor (xor c (xor (xor f c) t1)) t2) i) t3 =
      xor (xor f i) (xor (xor t1 t2) t3) := by decide

private theorem bol8_twist : ∀ a b d e g : Bool,
    xor (xor (a && b && g) (d && e && xor a g)) (a && b && xor d (xor a g)) =
      xor (xor (d && e && a) (a && b && xor d a)) (d && e && g) := by decide

/-- Loop structure on `LeftBolLoop8`. -/
instance instLoop : Loop LeftBolLoop8 where
  one := ⟨false, false, false⟩
  mul x y := ⟨xor x.a y.a, xor x.b y.b, xor (xor x.c y.c) (x.a && x.b && y.a)⟩
  ldiv x y := ⟨xor x.a y.a, xor x.b y.b, xor (xor x.c y.c) (x.a && x.b && xor x.a y.a)⟩
  rdiv x y := ⟨xor x.a y.a, xor x.b y.b, xor (xor x.c y.c) (xor x.a y.a && xor x.b y.b && y.a)⟩
  one_mul x := LeftBolLoop8.ext (by exact Bool.false_xor x.a) (by exact Bool.false_xor x.b)
    (by change xor (xor false x.c) (false && false && x.a) = x.c; simp)
  mul_one x := LeftBolLoop8.ext (by exact Bool.xor_false x.a) (by exact Bool.xor_false x.b)
    (by change xor (xor x.c false) (x.a && x.b && false) = x.c; simp)
  mul_ldiv_cancel x y := LeftBolLoop8.ext (by exact bool_xor_cancel_l x.a y.a)
    (by exact bool_xor_cancel_l x.b y.b) (by exact bool_xor_cancel3_l x.c y.c _)
  ldiv_mul_cancel x y := LeftBolLoop8.ext (by exact bool_xor_cancel_l x.a y.a)
    (by exact bool_xor_cancel_l x.b y.b)
    (by change xor (xor x.c (xor (xor x.c y.c) (x.a && x.b && y.a)))
          (x.a && x.b && xor x.a (xor x.a y.a)) = y.c
        rw [bool_xor_cancel_l]; exact bool_xor_cancel3_l x.c y.c _)
  rdiv_mul_cancel x y := LeftBolLoop8.ext (by exact bool_xor_cancel_r x.a y.a)
    (by exact bool_xor_cancel_r x.b y.b) (by exact bool_xor_cancel3_r x.c y.c _)
  mul_rdiv_cancel x y := LeftBolLoop8.ext (by exact bool_xor_cancel_r x.a y.a)
    (by exact bool_xor_cancel_r x.b y.b)
    (by change xor (xor (xor (xor x.c y.c) (x.a && x.b && y.a)) y.c)
          (xor (xor x.a y.a) y.a && xor (xor x.b y.b) y.b && y.a) = x.c
        rw [bool_xor_cancel_r, bool_xor_cancel_r]; exact bool_xor_cancel3_r x.c y.c _)

@[simp] theorem mul_a (x y : LeftBolLoop8) : (x * y).a = xor x.a y.a := rfl

@[simp] theorem mul_b (x y : LeftBolLoop8) : (x * y).b = xor x.b y.b := rfl

@[simp] theorem mul_c (x y : LeftBolLoop8) :
    (x * y).c = xor (xor x.c y.c) (x.a && x.b && y.a) := rfl

/-- `LeftBolLoop8` is nontrivial. -/
instance instNontrivial : Nontrivial LeftBolLoop8 :=
  ⟨⟨⟨false, false, false⟩, ⟨true, false, false⟩, by decide⟩⟩

/-- `LeftBolLoop8` is a left Bol loop. -/
theorem isLeftBol : IsLeftBol LeftBolLoop8 := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
  apply LeftBolLoop8.ext
  · simp only [mul_a]; cases a <;> cases d <;> cases g <;> rfl
  · simp only [mul_b]; cases b <;> cases e <;> cases h <;> rfl
  · simp only [mul_a, mul_b, mul_c]
    have ha : xor a (xor d a) = d := by cases a <;> cases d <;> rfl
    have hb : xor b (xor e b) = e := by cases b <;> cases e <;> rfl
    rw [ha, hb, bool_xor_bol_lhs, bol8_rhs_frame, bol8_twist]

/-- `LeftBolLoop8` is not associative. -/
theorem not_mul_assoc : ¬ ∀ a b c : LeftBolLoop8, (a * b) * c = a * (b * c) := by
  intro h; have h1 := congrArg LeftBolLoop8.c
    (h ⟨true, false, false⟩ ⟨false, true, false⟩ ⟨true, false, false⟩)
  revert h1; decide
end LeftBolLoop8

/-! #### Witness 3: 16-element Cayley–Dickson octonion unit loop `OctonionUnitLoop` -/
/-- The 16-element Cayley–Dickson octonion unit loop `{±e₀, ±e₁, ..., ±e₇}`, represented as a
sign bit `neg : Bool` (`false` for `+`, `true` for `-`) paired with a basis index `idx : Fin 8`. -/
@[ext] structure OctonionUnitLoop where
  /-- Sign bit: `false` denotes `+1` and `true` denotes `-1`. -/
  neg : Bool
  /-- Basis index in `Fin 8`, with `0` denoting the identity unit `e₀ = 1`. -/
  idx : Fin 8
  deriving DecidableEq

namespace OctonionUnitLoop
/-- Quaternion basis XOR index on `Fin 4`. -/
def qIdx (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by omega)⟩

/-- Quaternion basis multiplication sign on `Fin 4` (`true` for `-`, `false` for `+`). -/
def qSign (a b : Fin 4) : Bool :=
  match a.val, b.val with | 1, 1 | 1, 3 | 2, 1 | 2, 2 | 3, 2 | 3, 3 => true | _, _ => false

/-- Cayley–Dickson sign helper on `Bool × Fin 4`. -/
def octSignAux (bi : Bool) (qi : Fin 4) (bj : Bool) (qj : Fin 4) : Bool :=
  match bi, bj with
  | false, false => qSign qi qj | false, true => qSign qj qi
  | true, false => xor (qSign qi qj) (qj != 0)
  | true, true => xor (xor true (qj != 0)) (qSign qj qi)

/-- Bitwise XOR on basis indices `Fin 8`: the index of `e_i * e_j` in the octonion basis. -/
def octIdx (i j : Fin 8) : Fin 8 := ⟨(i.val ^^^ j.val) % 8, Nat.mod_lt _ (by omega)⟩

/-- Cayley–Dickson sign bit of `e_i * e_j` (`true` for `-`, `false` for `+`). -/
def octSign (i j : Fin 8) : Bool :=
  octSignAux (decide (4 ≤ i.val)) ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
    (decide (4 ≤ j.val)) ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩

private theorem octIdx_zero_left : ∀ i : Fin 8, octIdx 0 i = i := by decide

private theorem octIdx_zero_right : ∀ i : Fin 8, octIdx i 0 = i := by decide

private theorem octSign_zero_left : ∀ i : Fin 8, octSign 0 i = false := by decide

private theorem octSign_zero_right : ∀ i : Fin 8, octSign i 0 = false := by decide

private theorem octIdx_self : ∀ i : Fin 8, octIdx i i = 0 := by decide

private theorem octIdx_comm : ∀ i j : Fin 8, octIdx i j = octIdx j i := by decide

private theorem octIdx_cancel_left : ∀ i j : Fin 8, octIdx i (octIdx i j) = j := by decide

private theorem octIdx_cancel_right : ∀ i j : Fin 8, octIdx (octIdx i j) j = i := by decide

private theorem octIdx_cancel_left' : ∀ i j : Fin 8, octIdx j (octIdx i j) = i := by decide

private theorem octIdx_cancel_right' : ∀ i j : Fin 8, octIdx (octIdx i j) i = j := by decide

private theorem octIdx_hi : ∀ i j : Fin 8,
    decide (4 ≤ (octIdx i j).val) = xor (decide (4 ≤ i.val)) (decide (4 ≤ j.val)) := by decide

private theorem octIdx_lo : ∀ i j : Fin 8,
    (⟨(octIdx i j).val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
      qIdx ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩ := by decide

private theorem octIdx_assoc (i j k : Fin 8) : octIdx (octIdx i j) k = octIdx i (octIdx j k) := by
  apply Fin.ext; simp only [octIdx]
  have h1 : i.val ^^^ j.val < 8 := Nat.xor_lt_two_pow (n := 3) i.isLt j.isLt
  have h2 : j.val ^^^ k.val < 8 := Nat.xor_lt_two_pow (n := 3) j.isLt k.isLt
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.xor_assoc]

private theorem octSignAux_moufang (bi bj bk : Bool) :
    ∀ qi qj qk : Fin 4,
      xor (xor (octSignAux bi qi bk qk) (octSignAux bj qj (xor bi bk) (qIdx qi qk)))
          (octSignAux bi qi (xor bj (xor bi bk)) (qIdx qj (qIdx qi qk))) =
      xor (xor (octSignAux bi qi bj qj) (octSignAux (xor bi bj) (qIdx qi qj) bi qi))
          (octSignAux bj qj bk qk) := by
  cases bi <;> cases bj <;> cases bk <;> decide

private theorem octSign_moufang (i j k : Fin 8) :
    xor (xor (octSign i k) (octSign j (octIdx i k))) (octSign i (octIdx j (octIdx i k))) =
    xor (xor (octSign i j) (octSign (octIdx i j) i)) (octSign j k) := by
  simp only [octSign, octIdx_hi, octIdx_lo]; exact octSignAux_moufang _ _ _ _ _ _

/-- Loop structure on `OctonionUnitLoop`. -/
instance instLoop : Loop OctonionUnitLoop where
  one := ⟨false, 0⟩
  mul x y := ⟨xor (xor x.neg y.neg) (octSign x.idx y.idx), octIdx x.idx y.idx⟩
  ldiv x y := ⟨xor (xor x.neg y.neg) (octSign x.idx (octIdx x.idx y.idx)), octIdx x.idx y.idx⟩
  rdiv x y := ⟨xor (xor x.neg y.neg) (octSign (octIdx x.idx y.idx) y.idx), octIdx x.idx y.idx⟩
  one_mul x := OctonionUnitLoop.ext
    (by change xor (xor false x.neg) (octSign 0 x.idx) = x.neg; simp [octSign_zero_left])
    (by exact octIdx_zero_left x.idx)
  mul_one x := OctonionUnitLoop.ext
    (by change xor (xor x.neg false) (octSign x.idx 0) = x.neg; simp [octSign_zero_right])
    (by exact octIdx_zero_right x.idx)
  mul_ldiv_cancel x y := OctonionUnitLoop.ext
    (by exact bool_xor_cancel3_l x.neg y.neg _) (by exact octIdx_cancel_left x.idx y.idx)
  ldiv_mul_cancel x y := OctonionUnitLoop.ext
    (by change xor (xor x.neg (xor (xor x.neg y.neg) (octSign x.idx y.idx)))
          (octSign x.idx (octIdx x.idx (octIdx x.idx y.idx))) = y.neg
        rw [octIdx_cancel_left]; exact bool_xor_cancel3_l x.neg y.neg _)
    (by exact octIdx_cancel_left x.idx y.idx)
  rdiv_mul_cancel x y := OctonionUnitLoop.ext
    (by exact bool_xor_cancel3_r x.neg y.neg _) (by exact octIdx_cancel_right x.idx y.idx)
  mul_rdiv_cancel x y := OctonionUnitLoop.ext
    (by change xor (xor (xor (xor x.neg y.neg) (octSign x.idx y.idx)) y.neg)
          (octSign (octIdx (octIdx x.idx y.idx) y.idx) y.idx) = x.neg
        rw [octIdx_cancel_right]; exact bool_xor_cancel3_r x.neg y.neg _)
    (by exact octIdx_cancel_right x.idx y.idx)

@[simp] theorem one_neg : (1 : OctonionUnitLoop).neg = false := rfl

@[simp] theorem one_idx : (1 : OctonionUnitLoop).idx = 0 := rfl

@[simp] theorem mul_neg (x y : OctonionUnitLoop) :
    (x * y).neg = xor (xor x.neg y.neg) (octSign x.idx y.idx) := rfl

@[simp] theorem mul_idx (x y : OctonionUnitLoop) : (x * y).idx = octIdx x.idx y.idx := rfl

@[simp] theorem ldiv_idx (x y : OctonionUnitLoop) :
    (Quasigroup.ldiv x y).idx = octIdx x.idx y.idx := rfl

@[simp] theorem rdiv_idx (x y : OctonionUnitLoop) :
    (Quasigroup.rdiv x y).idx = octIdx x.idx y.idx := rfl

/-- `OctonionUnitLoop` is nontrivial. -/
instance instNontrivial : Nontrivial OctonionUnitLoop := ⟨⟨⟨false, 0⟩, ⟨true, 0⟩, by decide⟩⟩

private theorem oct_moufang_rhs_frame : ∀ a b c d e f : Bool,
    xor (xor (xor (xor (xor (xor a b) d) a) e) c) f = xor (xor b c) (xor (xor d e) f) := by decide

/-- `OctonionUnitLoop` is a Moufang loop. -/
theorem isMoufang : IsMoufang OctonionUnitLoop := by
  rintro ⟨sx, ix⟩ ⟨sy, iy⟩ ⟨sz, iz⟩
  apply OctonionUnitLoop.ext
  · simp only [mul_neg, mul_idx, octIdx_cancel_right']
    rw [bool_xor_bol_lhs, oct_moufang_rhs_frame, octSign_moufang]
  · simp only [mul_idx, octIdx_cancel_right']
    rw [← octIdx_assoc, octIdx_comm ix iy, octIdx_assoc, octIdx_cancel_left]

/-- `OctonionUnitLoop` has the inverse property. -/
theorem hasInverseProperty : HasInverseProperty OctonionUnitLoop := isMoufang.hasInverseProperty

private theorem octSign_assoc_left_alt : ∀ u v : Fin 8,
    xor (octSign u u) (octSign (octIdx u u) v) = xor (octSign u v) (octSign u (octIdx u v)) := by
  decide

private theorem octSign_assoc_right_alt : ∀ u v : Fin 8,
    xor (octSign u v) (octSign (octIdx u v) v) = xor (octSign v v) (octSign u (octIdx v v)) := by
  decide

private theorem octSign_assoc_flex : ∀ u v : Fin 8,
    xor (octSign u v) (octSign (octIdx u v) u) = xor (octSign v u) (octSign u (octIdx v u)) := by
  decide

private theorem octSign_assoc_prod : ∀ u v : Fin 8,
    xor (octSign u v) (octSign (octIdx u v) (octIdx u v)) =
      xor (octSign v (octIdx u v)) (octSign u (octIdx v (octIdx u v))) := by decide

private theorem octIdx_mem_klein (i j : Fin 8) {u v : Fin 8}
    (hu : u = 0 ∨ u = i ∨ u = j ∨ u = octIdx i j)
    (hv : v = 0 ∨ v = i ∨ v = j ∨ v = octIdx i j) :
    octIdx u v = 0 ∨ octIdx u v = i ∨ octIdx u v = j ∨ octIdx u v = octIdx i j := by
  rcases hu with rfl | rfl | rfl | rfl
  · rwa [octIdx_zero_left]
  all_goals rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (octIdx_zero_right _))
  · exact Or.inl (octIdx_self _)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (octIdx_cancel_left _ _)))
  · exact Or.inr (Or.inr (Or.inl (octIdx_zero_right _)))
  · exact Or.inr (Or.inr (Or.inr (octIdx_comm _ _)))
  · exact Or.inl (octIdx_self _)
  · exact Or.inr (Or.inl (octIdx_cancel_left' _ _))
  · exact Or.inr (Or.inr (Or.inr (octIdx_zero_right _)))
  · exact Or.inr (Or.inr (Or.inl (octIdx_cancel_right' _ _)))
  · exact Or.inr (Or.inl (octIdx_cancel_right _ _))
  · exact Or.inl (octIdx_self _)

private theorem octSign_assoc_klein (i j : Fin 8) {u v w : Fin 8}
    (hu : u = 0 ∨ u = i ∨ u = j ∨ u = octIdx i j)
    (hv : v = 0 ∨ v = i ∨ v = j ∨ v = octIdx i j)
    (hw : w = 0 ∨ w = i ∨ w = j ∨ w = octIdx i j) :
    xor (octSign u v) (octSign (octIdx u v) w) = xor (octSign v w) (octSign u (octIdx v w)) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [octSign_zero_left, octIdx_zero_left]
  by_cases hv0 : v = 0
  · subst hv0; simp [octSign_zero_left, octSign_zero_right, octIdx_zero_left, octIdx_zero_right]
  by_cases hw0 : w = 0
  · subst hw0; simp [octSign_zero_right, octIdx_zero_right]
  by_cases huv : u = v
  · subst huv; exact octSign_assoc_left_alt u w
  by_cases hvw : v = w
  · subst hvw; exact octSign_assoc_right_alt u v
  by_cases huw : u = w
  · subst huw; exact octSign_assoc_flex u v
  have hw_eq : w = octIdx u v := by
    rcases hu.resolve_left hu0 with rfl | rfl | rfl <;>
      rcases hv.resolve_left hv0 with rfl | rfl | rfl <;>
      rcases hw.resolve_left hw0 with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv | exact absurd rfl hvw | exact absurd rfl huw
      | exact rfl | exact octIdx_comm _ _ | exact (octIdx_cancel_left _ _).symm
      | exact (octIdx_cancel_right _ _).symm | exact (octIdx_cancel_left' _ _).symm
      | exact (octIdx_cancel_right' _ _).symm
  rw [hw_eq]; exact octSign_assoc_prod u v

private theorem oct_assoc_lhs_frame : ∀ s1 s2 s3 t1 t2 : Bool,
    xor (xor (xor (xor s1 s2) t1) s3) t2 = xor (xor s1 (xor s2 s3)) (xor t1 t2) := by decide

private theorem oct_assoc_rhs_frame : ∀ s1 s2 s3 t1 t2 : Bool,
    xor (xor s1 (xor (xor s2 s3) t1)) t2 = xor (xor s1 (xor s2 s3)) (xor t1 t2) := by decide

/-- Diassociativity of the octonion unit loop: any three elements in the subloop generated by
two elements `x, y : OctonionUnitLoop` associate. -/
theorem mul_assoc_of_two_gen (x y : OctonionUnitLoop) {a b c : OctonionUnitLoop}
    (ha : a ∈ subloopClosure ({x, y} : Set OctonionUnitLoop))
    (hb : b ∈ subloopClosure ({x, y} : Set OctonionUnitLoop))
    (hc : c ∈ subloopClosure ({x, y} : Set OctonionUnitLoop)) :
    (a * b) * c = a * (b * c) := by
  let H : Set OctonionUnitLoop :=
    {z | z.idx = 0 ∨ z.idx = x.idx ∨ z.idx = y.idx ∨ z.idx = octIdx x.idx y.idx}
  have hH : IsSubloop H :=
    ⟨Or.inl one_idx,
      fun _ _ hu hv ↦ by
        simpa only [H, Set.mem_ofPred_eq, mul_idx] using octIdx_mem_klein _ _ hu hv,
      fun _ _ hu hv ↦ by
        simpa only [H, Set.mem_ofPred_eq, ldiv_idx] using octIdx_mem_klein _ _ hu hv,
      fun _ _ hu hv ↦ by
        simpa only [H, Set.mem_ofPred_eq, rdiv_idx] using octIdx_mem_klein _ _ hu hv⟩
  have hxy : ({x, y} : Set OctonionUnitLoop) ⊆ H := by
    rintro z (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hsub := subloopClosure_minimal hH hxy
  apply OctonionUnitLoop.ext
  · simp only [mul_neg, mul_idx]
    rw [oct_assoc_lhs_frame, oct_assoc_rhs_frame,
      octSign_assoc_klein x.idx y.idx (hsub ha) (hsub hb) (hsub hc)]
  · simp only [mul_idx]; exact octIdx_assoc a.idx b.idx c.idx

/-- `OctonionUnitLoop` is not associative. -/
theorem not_mul_assoc : ¬ ∀ a b c : OctonionUnitLoop, (a * b) * c = a * (b * c) := by
  intro h; have h124 := congrArg OctonionUnitLoop.neg (h ⟨false, 1⟩ ⟨false, 2⟩ ⟨false, 4⟩)
  revert h124; decide
end OctonionUnitLoop
end Loop
