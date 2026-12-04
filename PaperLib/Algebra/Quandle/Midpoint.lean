module

public import PaperLib.Algebra.Loop.Medial
public import PaperLib.Algebra.Quandle.HomQuandle
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Latin and Cocommutative Racks, Midpoint Quandles, and Bruck--Murdoch--Toyoda Classification

Building on `PaperLib.Algebra.Quandle.HomQuandle`, `PaperLib.Algebra.Loop.Medial`,
`Mathlib.LinearAlgebra.AffineSpace.Midpoint`, and `Mathlib.RingTheory.Localization.Away.Basic`,
this module establishes automatic idempotence of Latin and commutative racks, develops
cocommutative racks (`x ◃⁻¹ y = y ◃⁻¹ x`) and their characterization by right-action involutivity
`(y ◃ x) ◃ x = y`, constructs midpoint quandles `Quandle.Midpoint R M` over arbitrary rings with
invertible `2` alongside cyclic midpoint quandles `Quandle.CyclicMidpoint n`, and proves the
Bruck--Murdoch--Toyoda representation theorems classifying nonempty medial Latin quandles as Latin
additive Alexander quandles and nonempty medial commutative quandles as midpoint quandles over
`Localization.Away (2 : ℤ)` ($\mathbb{Z}[1/2]$), together with `PEmpty` emptiness-sharpness
counterexamples.

## Main declarations

- `PEmpty.instShelf`, `PEmpty.instRack`, `PEmpty.instQuandle`, `PEmpty.instMedialShelf`,
  `Shelf.isCommutative_pempty`, `Shelf.isLatin_pempty`, `Rack.isCocommutative_pempty`: empty
  quandle instances and properties.
- `Shelf.IsLatin.act_self`, `Shelf.IsLatin.toQuandle`, `Shelf.IsCommutative.act_self`,
  `Shelf.IsCommutative.toQuandle`: automatic idempotence and promotion of Latin and commutative
  racks to quandles.
- `Rack.IsCocommutative`, `Rack.isCocommutative_iff`, `Rack.isCocommutative_congr`,
  `Rack.isCocommutative_iff_involutive_right`, `Rack.IsCocommutative.act_act_self`,
  `Rack.IsCocommutative.isLatin`, `Rack.IsCocommutative.act_self`,
  `Rack.IsCocommutative.toQuandle`, `Rack.isCocommutative_iff_isInvolutory`,
  `Quandle.isCocommutative_dihedral_three`, `Quandle.not_isCocommutative_dihedral_five`,
  `Quandle.exists_nontrivial_isCocommutative_and_not`: cocommutative racks, equivalence with
  right-action involutivity, promotion to Latin quandles, and `[Nontrivial]` dihedral witnesses.
- `Quandle.Midpoint`, `Quandle.Midpoint.equiv`, `Quandle.Midpoint.instQuandle`,
  `Quandle.Midpoint.act_eq`, `Quandle.Midpoint.invAct_eq`, `Quandle.Midpoint.act_eq_smul_add`,
  `Quandle.Midpoint.val_invAct`, `Quandle.Midpoint.instMedial`, `Quandle.Midpoint.isAbelian`,
  `Quandle.Midpoint.isCommutative`, `Quandle.Midpoint.isLatin`, `Quandle.Midpoint.mapAffine`,
  `Quandle.Midpoint.mapAffineEquiv`, `Quandle.Midpoint.mapLinear`,
  `Quandle.Midpoint.mapLinearEquiv`, `Quandle.Midpoint.ringChangeEquiv`,
  `Quandle.Midpoint.prodEquiv`, `Quandle.Midpoint.piEquiv`, `Quandle.halfAddAut`,
  `Quandle.Midpoint.equivAddAlexander`, `Shelf.isCommutative_addAlexander_iff`,
  `Quandle.instInvertibleTwoZModOdd`, `Quandle.CyclicMidpoint`, `Quandle.cyclicMidpoint_val_act`,
  `Quandle.cyclicMidpointOneEquivDihedralThree`: midpoint and cyclic midpoint quandles, affine and
  linear functoriality, ring independence, products, and additive Alexander bridge.
- `Rack.LatinQuasigroup`, `Rack.LatinQuasigroup.quasigroup`,
  `Rack.LatinQuasigroup.medial_quasigroup`, `Quandle.exists_addAlexander_of_medial_isLatin`,
  `Quandle.instInvertibleTwoLocalizationAway`, `Quandle.exists_midpoint_of_medial_isCommutative`,
  `Quandle.not_exists_addAlexander_pempty`, `Quandle.not_exists_midpoint_pempty`:
  Bruck--Murdoch--Toyoda classification of nonempty medial Latin and medial commutative quandles
  and sharpness of `[Nonempty Q]`.
-/

@[expose] public section

open scoped Quandles

universe u v

/-! ### Empty Shelf, Rack, and Quandle Instances -/

/-- Unique shelf structure on the empty type `PEmpty`. -/
instance PEmpty.instShelf : Shelf PEmpty.{u + 1} where
  act x := x.elim
  self_distrib {x} := x.elim

/-- Unique rack structure on the empty type `PEmpty`. -/
instance PEmpty.instRack : Rack PEmpty.{u + 1} where
  invAct x := x.elim
  left_inv x := x.elim
  right_inv x := x.elim

/-- Unique quandle structure on the empty type `PEmpty`. -/
instance PEmpty.instQuandle : Quandle PEmpty.{u + 1} where
  fix {x} := x.elim

/-- `PEmpty` is vacuously a medial shelf. -/
instance PEmpty.instMedialShelf : Shelf.Medial PEmpty.{u + 1} where
  medial x := x.elim

namespace Shelf

/-- `PEmpty` is vacuously a commutative shelf. -/
theorem isCommutative_pempty : IsCommutative PEmpty.{u + 1} := fun x ↦ x.elim

/-- `PEmpty` is vacuously a Latin shelf. -/
theorem isLatin_pempty : IsLatin PEmpty.{u + 1} := fun y ↦ y.elim

/-! ### Automatic Idempotence of Latin and Commutative Racks -/

/-- Every Latin rack satisfies the quandle idempotence law `x ◃ x = x`, obtained by right
cancelling `· ◃ x` in `(x ◃ x) ◃ x = x ◃ x`. -/
theorem IsLatin.act_self {R : Type*} [Rack R] (h : IsLatin R) (x : R) : x ◃ x = x :=
  (h x).injective Rack.self_act_act_eq

/-- Every Latin rack promotes canonically to a `Quandle` sharing its underlying `Rack` structure. -/
@[instance_reducible]
def IsLatin.toQuandle {R : Type*} [Rack R] (h : IsLatin R) : Quandle R where
  fix := h.act_self _

/-- Every commutative rack satisfies the quandle idempotence law `x ◃ x = x`. -/
theorem IsCommutative.act_self {R : Type*} [Rack R] (h : IsCommutative R) (x : R) : x ◃ x = x :=
  h.isLatin.act_self x

/-- Every commutative rack promotes canonically to a `Quandle` sharing its `Rack` structure. -/
@[instance_reducible]
def IsCommutative.toQuandle {R : Type*} [Rack R] (h : IsCommutative R) : Quandle R :=
  h.isLatin.toQuandle

end Shelf

/-! ### Cocommutative Racks and Right-Action Involutivity -/

namespace Rack

/-- A rack `R` is cocommutative if its opposite rack `Rᵐᵒᵖ` is commutative, i.e.,
`x ◃⁻¹ y = y ◃⁻¹ x` holds for all `x, y : R`. -/
def IsCocommutative (R : Type*) [Rack R] : Prop := Shelf.IsCommutative Rᵐᵒᵖ

/-- Definitional unfolding of `Rack.IsCocommutative`. -/
theorem isCocommutative_def (R : Type*) [Rack R] :
    IsCocommutative R = Shelf.IsCommutative Rᵐᵒᵖ := rfl

/-- Characterization of `Rack.IsCocommutative R` as symmetry of `◃⁻¹`. -/
@[simp, grind =] theorem isCocommutative_iff {R : Type*} [Rack R] :
    IsCocommutative R ↔ ∀ x y : R, x ◃⁻¹ y = y ◃⁻¹ x := by
  refine ⟨fun h x y ↦ MulOpposite.op_injective (h (.op x) (.op y)), fun h a b ↦ ?_⟩
  exact congrArg MulOpposite.op (h (MulOpposite.unop a) (MulOpposite.unop b))

/-- Symmetry of `◃⁻¹` in a cocommutative rack. -/
theorem IsCocommutative.invAct_comm {R : Type*} [Rack R] (h : IsCocommutative R) (x y : R) :
    x ◃⁻¹ y = y ◃⁻¹ x :=
  isCocommutative_iff.mp h x y

/-- Cocommutativity descends along surjective shelf homomorphisms between racks. -/
theorem IsCocommutative.of_surjective {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h : IsCocommutative R₁) (f : R₁ →◃ R₂) (hf : Function.Surjective f) :
    IsCocommutative R₂ := by
  rw [isCocommutative_iff]
  intro u v
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨y, rfl⟩ := hf v
  rw [← f.map_invAct, ← f.map_invAct, h.invAct_comm x y]

/-- Cocommutativity is invariant under rack equivalence. -/
theorem isCocommutative_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsCocommutative R₁ ↔ IsCocommutative R₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- Binary Cartesian product of cocommutative racks is cocommutative. -/
theorem IsCocommutative.prod {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (h₁ : IsCocommutative R₁) (h₂ : IsCocommutative R₂) : IsCocommutative (R₁ × R₂) :=
  isCocommutative_iff.mpr fun p q ↦ Prod.ext (h₁.invAct_comm p.1 q.1) (h₂.invAct_comm p.2 q.2)

/-- Indexed direct product of cocommutative racks is cocommutative. -/
theorem IsCocommutative.pi {ι : Type*} {R : ι → Type*} [∀ i, Rack (R i)]
    (h : ∀ i, IsCocommutative (R i)) : IsCocommutative (∀ i, R i) :=
  isCocommutative_iff.mpr fun f g ↦ funext fun i ↦ (h i).invAct_comm (f i) (g i)

/-- `PEmpty` is vacuously a cocommutative rack. -/
theorem isCocommutative_pempty : IsCocommutative PEmpty.{u + 1} :=
  isCocommutative_iff.mpr fun x ↦ x.elim

/-- A rack `R` is cocommutative if and only if every right-translation map `y ↦ y ◃ x` is
involutive (`(y ◃ x) ◃ x = y` for all `x, y : R`). -/
theorem isCocommutative_iff_involutive_right {R : Type*} [Rack R] :
    IsCocommutative R ↔ ∀ x : R, Function.Involutive (fun y : R ↦ y ◃ x) := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ isCocommutative_iff.mpr fun x y ↦ ?_⟩
  · have hyy : y ◃ y = y := by
      have hop : (MulOpposite.op y : Rᵐᵒᵖ) ◃ MulOpposite.op y = MulOpposite.op y := h.act_self _
      have hyinv : y ◃⁻¹ y = y := MulOpposite.op_injective hop
      simpa only [hyinv] using act_invAct_eq y y
    let z : R := y ◃⁻¹ x
    have hyz : y ◃ z = x := act_invAct_eq y x
    have hxz : x ◃ z = y := by
      dsimp [z]
      rw [h.invAct_comm y x, act_invAct_eq]
    calc (y ◃ x) ◃ x = (y ◃ x) ◃ (y ◃ z) := by rw [hyz]
      _ = y ◃ (x ◃ z) := Shelf.self_distrib.symm
      _ = y ◃ y := by rw [hxz]
      _ = y := hyy
  · let z : R := y ◃⁻¹ x
    have hxz : x ◃ z = y := by
      calc x ◃ z = (y ◃ z) ◃ z := by rw [act_invAct_eq]
        _ = y := h z y
    exact (left_cancel x).mp ((act_invAct_eq x y).trans hxz.symm)

/-- In a cocommutative rack, right action by any element `x` is involutive: `(y ◃ x) ◃ x = y`. -/
theorem IsCocommutative.act_act_self {R : Type*} [Rack R] (h : IsCocommutative R) (x y : R) :
    (y ◃ x) ◃ x = y :=
  isCocommutative_iff_involutive_right.mp h x y

/-- Every cocommutative rack is Latin, as each right translation `y ↦ y ◃ x` is involutive. -/
theorem IsCocommutative.isLatin {R : Type*} [Rack R] (h : IsCocommutative R) : Shelf.IsLatin R :=
  fun x ↦ (isCocommutative_iff_involutive_right.mp h x).bijective

/-- Every cocommutative rack satisfies `x ◃ x = x`. -/
theorem IsCocommutative.act_self {R : Type*} [Rack R] (h : IsCocommutative R) (x : R) :
    x ◃ x = x :=
  h.isLatin.act_self x

/-- Every cocommutative rack promotes canonically to a `Quandle` sharing its `Rack` structure. -/
@[instance_reducible]
def IsCocommutative.toQuandle {R : Type*} [Rack R] (h : IsCocommutative R) : Quandle R :=
  h.isLatin.toQuandle

/-- On any commutative rack `R`, cocommutativity is equivalent to involutivity (`IsInvolutory`). -/
theorem isCocommutative_iff_isInvolutory {R : Type*} [Rack R] (hc : Shelf.IsCommutative R) :
    IsCocommutative R ↔ IsInvolutory R := by
  rw [isCocommutative_iff, isInvolutory_iff_invAct_eq_act]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ by rw [h x y, h y x, hc x y]⟩
  apply (left_cancel y).mp
  have hyx : (x ◃ y) ◃ y = x := isCocommutative_iff_involutive_right.mp
    (isCocommutative_iff.mpr h) y x
  rw [h x y, act_invAct_eq, hc y (x ◃ y), hyx]

end Rack

namespace Quandle

/-- The three-element dihedral quandle `Quandle.Dihedral 3` is cocommutative. -/
theorem isCocommutative_dihedral_three : Rack.IsCocommutative (Dihedral 3) :=
  (Rack.isCocommutative_iff_isInvolutory isCommutative_dihedral_three).mpr
    (isInvolutory_dihedral 3)

/-- The five-element dihedral quandle `Quandle.Dihedral 5` is not cocommutative, even though it is
Latin, medial, and involutory. -/
theorem not_isCocommutative_dihedral_five : ¬ Rack.IsCocommutative (Dihedral 5) := by
  intro h
  refine not_isCommutative_dihedral_five fun x y ↦ ?_
  have hinv := Rack.involutory_invAct_eq_act (isInvolutory_dihedral 5)
  rw [← hinv x y, h.invAct_comm x y, hinv y x]

/-- Nontrivial positive and negative witnesses for `Rack.IsCocommutative`, separating
cocommutativity from Latin medial involutory quandles (`Dihedral 3` vs `Dihedral 5`). -/
theorem exists_nontrivial_isCocommutative_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Rack.IsCocommutative Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      Shelf.IsLatin Q ∧ Shelf.Medial Q ∧ Rack.IsInvolutory Q ∧ ¬ Rack.IsCocommutative Q) :=
  have : Fact (1 < 5) := ⟨by decide⟩
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isCocommutative_dihedral_three⟩,
   ⟨Dihedral 5, inferInstance, inferInstance, isLatin_dihedral_of_odd ⟨2, rfl⟩, inferInstance,
     isInvolutory_dihedral 5, not_isCocommutative_dihedral_five⟩⟩

/-! ### Midpoint Quandles and Cyclic Midpoint Quandles -/

/-- Type wrapper equipping a left `R`-module `M` over an associative unital ring `R` with
`[Invertible (2 : R)]` with the midpoint quandle structure `x ◃ y = midpoint R x y` and inverse
action `x ◃⁻¹ y = Equiv.pointReflection y x = 2 • y - x`. -/
@[ext]
structure Midpoint (R : Type*) (M : Type*) where
  /-- Wraps an element of `M` into `Quandle.Midpoint R M`. -/
  ofVal ::
  /-- Extracts the underlying element of `M`. -/
  val : M

namespace Midpoint

section Carrier
variable {R M : Type*}

/-- Extracting `.val` after `Quandle.Midpoint.ofVal` recovers `m`. -/
@[simp] theorem val_ofVal (m : M) : (ofVal m : Midpoint R M).val = m := rfl

/-- Wrapping `x.val` via `Quandle.Midpoint.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : Midpoint R M) : ofVal x.val = x := rfl

variable (R M) in
/-- Canonical bijection between `Quandle.Midpoint R M` and `M`. -/
def equiv : Midpoint R M ≃ M := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.Midpoint.equiv R M`. -/
@[simp, grind =] theorem equiv_apply (x : Midpoint R M) : equiv R M x = x.val := rfl

/-- Evaluation of `(Quandle.Midpoint.equiv R M).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (m : M) : (equiv R M).symm m = ofVal m := rfl

/-- `Quandle.Midpoint R M` is nonempty whenever `M` is nonempty. -/
instance instNonempty [h : Nonempty M] : Nonempty (Midpoint R M) := h.map ofVal

/-- `Quandle.Midpoint R M` is inhabited by `ofVal 0` whenever `M` has `0`. -/
instance instInhabited [Zero M] : Inhabited (Midpoint R M) := ⟨ofVal 0⟩

/-- `Quandle.Midpoint R M` is a subsingleton whenever `M` is a subsingleton. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (Midpoint R M) :=
  (equiv R M).injective.subsingleton

/-- `Quandle.Midpoint R M` is nontrivial whenever `M` is nontrivial. -/
instance instNontrivial [Nontrivial M] : Nontrivial (Midpoint R M) :=
  (equiv R M).symm.injective.nontrivial

/-- `Quandle.Midpoint R M` is finite whenever `M` is finite. -/
instance instFinite [Finite M] : Finite (Midpoint R M) :=
  Finite.of_equiv M (equiv R M).symm

/-- `Quandle.Midpoint R M` carries a canonical `Fintype` structure whenever `M` does. -/
instance instFintype [Fintype M] : Fintype (Midpoint R M) :=
  Fintype.ofEquiv M (equiv R M).symm

/-- `Quandle.Midpoint R M` inherits decidable equality from `M`. -/
instance instDecidableEq [DecidableEq M] : DecidableEq (Midpoint R M) :=
  (equiv R M).decidableEq

end Carrier

section Module
variable {R M N P : Type*} [Ring R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Midpoint quandle structure on `Quandle.Midpoint R M` with forward operation
`x ◃ y = ofVal (midpoint R x.val y.val)` and inverse operation
`x ◃⁻¹ y = ofVal (Equiv.pointReflection y.val x.val)`. -/
instance instQuandle : Quandle (Midpoint R M) where
  act x y := ofVal (midpoint R x.val y.val)
  invAct x y := ofVal (Equiv.pointReflection y.val x.val)
  self_distrib {x y z} := Midpoint.ext <| by
    dsimp
    simp only [midpoint_eq_smul_add, smul_add]
    nth_rw 1 [← invOf_two_smul_add_invOf_two_smul R ((⅟(2 : R)) • x.val)]
    abel
  left_inv x y := Midpoint.ext (Equiv.pointReflection_midpoint_left x.val y.val)
  right_inv x y := Midpoint.ext (midpoint_pointReflection_right y.val x.val)
  fix {x} := Midpoint.ext (midpoint_self R x.val)

/-- Forward quandle operation on `Quandle.Midpoint R M` via `midpoint`. -/
@[simp, grind =] theorem act_eq (x y : Midpoint R M) :
    x ◃ y = ofVal (midpoint R x.val y.val) := rfl

/-- Inverse quandle operation on `Quandle.Midpoint R M` via `Equiv.pointReflection`. -/
@[simp, grind =] theorem invAct_eq (x y : Midpoint R M) :
    x ◃⁻¹ y = ofVal (Equiv.pointReflection y.val x.val) := rfl

/-- Explicit module formula `(x ◃ y).val = (⅟(2 : R)) • (x.val + y.val)` on `Midpoint R M`. -/
theorem act_eq_smul_add (x y : Midpoint R M) :
    (x ◃ y).val = (⅟(2 : R)) • (x.val + y.val) :=
  midpoint_eq_smul_add R x.val y.val

/-- Explicit module formula `(x ◃⁻¹ y).val = 2 • y.val - x.val` on `Midpoint R M`. -/
theorem val_invAct (x y : Midpoint R M) :
    (x ◃⁻¹ y).val = 2 • y.val - x.val := by
  simp only [invAct_eq, val_ofVal, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
    two_nsmul]
  abel

/-- Explicit wrapper formula `x ◃⁻¹ y = ofVal (2 • y.val - x.val)` on `Midpoint R M`. -/
theorem invAct_eq_two_nsmul_sub (x y : Midpoint R M) :
    x ◃⁻¹ y = ofVal (2 • y.val - x.val) :=
  Midpoint.ext (val_invAct x y)

/-- Every midpoint quandle `Quandle.Midpoint R M` is medial (`Shelf.Medial`). -/
instance instMedial : Shelf.Medial (Midpoint R M) where
  medial x y z w := Midpoint.ext <| by
    simp only [act_eq, val_ofVal, midpoint_eq_smul_add, ← smul_add]
    congr 2
    abel

/-- Every midpoint quandle `Quandle.Midpoint R M` satisfies `Rack.IsAbelian`. -/
theorem isAbelian : Rack.IsAbelian (Midpoint R M) :=
  Rack.IsAbelian.of_medial

/-- Every midpoint quandle `Quandle.Midpoint R M` is commutative (`x ◃ y = y ◃ x`). -/
theorem isCommutative : Shelf.IsCommutative (Midpoint R M) :=
  fun x y ↦ Midpoint.ext (midpoint_comm x.val y.val)

/-- Every midpoint quandle `Quandle.Midpoint R M` is Latin. -/
theorem isLatin : Shelf.IsLatin (Midpoint R M) :=
  isCommutative.isLatin

/-- Every `R`-affine map `f : M →ᵃ[R] N` induces a quandle homomorphism
`Midpoint R M →◃ Midpoint R N`. -/
def mapAffine (f : M →ᵃ[R] N) : Midpoint R M →◃ Midpoint R N where
  toFun x := ofVal (f x.val)
  map_act' {x y} := Midpoint.ext (f.map_midpoint x.val y.val)

/-- Evaluation of `Quandle.Midpoint.mapAffine f`. -/
@[simp, grind =] theorem mapAffine_apply (f : M →ᵃ[R] N) (x : Midpoint R M) :
    mapAffine f x = ofVal (R := R) (f x.val) := rfl

/-- `Quandle.Midpoint.mapAffine` sends `AffineMap.id R M` to `ShelfHom.id (Midpoint R M)`. -/
@[simp] theorem mapAffine_id :
    mapAffine (AffineMap.id R M) = ShelfHom.id (Midpoint R M) := by
  ext x; rfl

/-- Composition law for `Quandle.Midpoint.mapAffine`. -/
theorem mapAffine_comp (g : N →ᵃ[R] P) (f : M →ᵃ[R] N) :
    mapAffine (g.comp f) = (mapAffine g).comp (mapAffine f) := by
  ext x; rfl

/-- Every `R`-affine equivalence `e : M ≃ᵃ[R] N` induces a quandle isomorphism
`Midpoint R M ≃◃ Midpoint R N`. -/
def mapAffineEquiv (e : M ≃ᵃ[R] N) : Midpoint R M ≃◃ Midpoint R N where
  toFun x := ofVal (e x.val)
  invFun y := ofVal (e.symm y.val)
  left_inv x := Midpoint.ext (e.symm_apply_apply x.val)
  right_inv y := Midpoint.ext (e.apply_symm_apply y.val)
  map_act' {x y} := Midpoint.ext (e.map_midpoint x.val y.val)

/-- Evaluation of `Quandle.Midpoint.mapAffineEquiv e`. -/
@[simp, grind =] theorem mapAffineEquiv_apply (e : M ≃ᵃ[R] N) (x : Midpoint R M) :
    mapAffineEquiv e x = ofVal (R := R) (e x.val) := rfl

/-- Evaluation of `(Quandle.Midpoint.mapAffineEquiv e).symm`. -/
@[simp, grind =] theorem mapAffineEquiv_symm_apply (e : M ≃ᵃ[R] N) (y : Midpoint R N) :
    (mapAffineEquiv e).symm y = ofVal (R := R) (e.symm y.val) := rfl

/-- `Quandle.Midpoint.mapAffineEquiv` preserves `AffineEquiv.refl R M`. -/
@[simp] theorem mapAffineEquiv_refl :
    mapAffineEquiv (AffineEquiv.refl R M) = ShelfEquiv.refl (Midpoint R M) := by
  ext x; rfl

/-- Composition law for `Quandle.Midpoint.mapAffineEquiv`. -/
theorem mapAffineEquiv_trans (e₁ : M ≃ᵃ[R] N) (e₂ : N ≃ᵃ[R] P) :
    mapAffineEquiv (e₁.trans e₂) = (mapAffineEquiv e₁).trans (mapAffineEquiv e₂) := by
  ext x; rfl

/-- Every `R`-linear map `f : M →ₗ[R] N` induces a quandle homomorphism
`Midpoint R M →◃ Midpoint R N`. -/
def mapLinear (f : M →ₗ[R] N) : Midpoint R M →◃ Midpoint R N :=
  mapAffine f.toAffineMap

/-- Evaluation of `Quandle.Midpoint.mapLinear f`. -/
@[simp, grind =] theorem mapLinear_apply (f : M →ₗ[R] N) (x : Midpoint R M) :
    mapLinear f x = ofVal (R := R) (f x.val) := rfl

/-- `Quandle.Midpoint.mapLinear` sends `LinearMap.id` to `ShelfHom.id (Midpoint R M)`. -/
@[simp] theorem mapLinear_id :
    mapLinear (LinearMap.id : M →ₗ[R] M) = ShelfHom.id (Midpoint R M) := by
  ext x; rfl

/-- Composition law for `Quandle.Midpoint.mapLinear`. -/
theorem mapLinear_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    mapLinear (g.comp f) = (mapLinear g).comp (mapLinear f) := by
  ext x; rfl

/-- Every `R`-linear equivalence `e : M ≃ₗ[R] N` induces a quandle isomorphism
`Midpoint R M ≃◃ Midpoint R N`. -/
def mapLinearEquiv (e : M ≃ₗ[R] N) : Midpoint R M ≃◃ Midpoint R N :=
  mapAffineEquiv e.toAffineEquiv

/-- Evaluation of `Quandle.Midpoint.mapLinearEquiv e`. -/
@[simp, grind =] theorem mapLinearEquiv_apply (e : M ≃ₗ[R] N) (x : Midpoint R M) :
    mapLinearEquiv e x = ofVal (R := R) (e x.val) := rfl

/-- Evaluation of `(Quandle.Midpoint.mapLinearEquiv e).symm`. -/
@[simp, grind =] theorem mapLinearEquiv_symm_apply (e : M ≃ₗ[R] N) (y : Midpoint R N) :
    (mapLinearEquiv e).symm y = ofVal (R := R) (e.symm y.val) := rfl

/-- `Quandle.Midpoint.mapLinearEquiv` preserves `LinearEquiv.refl R M`. -/
@[simp] theorem mapLinearEquiv_refl :
    mapLinearEquiv (LinearEquiv.refl R M) = ShelfEquiv.refl (Midpoint R M) := by
  ext x; rfl

/-- Composition law for `Quandle.Midpoint.mapLinearEquiv`. -/
theorem mapLinearEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    mapLinearEquiv (e₁.trans e₂) = (mapLinearEquiv e₁).trans (mapLinearEquiv e₂) := by
  ext x; rfl

end Module

section RingChangeAndProducts

/-- Ring-independence isomorphism `Midpoint R M ≃◃ Midpoint R' M`: the midpoint operation on `M`
depends only on the underlying additive group `M`, not on the scalar ring with invertible `2`. -/
def ringChangeEquiv (R R' M : Type*) [Ring R] [Invertible (2 : R)] [Ring R'] [Invertible (2 : R')]
    [AddCommGroup M] [Module R M] [Module R' M] :
    Midpoint R M ≃◃ Midpoint R' M where
  toFun x := ofVal x.val
  invFun y := ofVal y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := Midpoint.ext (midpoint_unique R R' x.val y.val)

/-- Evaluation of `Quandle.Midpoint.ringChangeEquiv R R' M`. -/
@[simp, grind =] theorem ringChangeEquiv_apply {R R' M : Type*} [Ring R] [Invertible (2 : R)]
    [Ring R'] [Invertible (2 : R')] [AddCommGroup M] [Module R M] [Module R' M]
    (x : Midpoint R M) :
    ringChangeEquiv R R' M x = ofVal (R := R') x.val := rfl

/-- Evaluation of `(Quandle.Midpoint.ringChangeEquiv R R' M).symm`. -/
@[simp, grind =] theorem ringChangeEquiv_symm_apply {R R' M : Type*} [Ring R] [Invertible (2 : R)]
    [Ring R'] [Invertible (2 : R')] [AddCommGroup M] [Module R M] [Module R' M]
    (y : Midpoint R' M) :
    (ringChangeEquiv R R' M).symm y = ofVal (R := R) y.val := rfl

/-- Canonical quandle isomorphism `Midpoint R (M × N) ≃◃ Midpoint R M × Midpoint R N`. -/
def prodEquiv (R M N : Type*) [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Midpoint R (M × N) ≃◃ Midpoint R M × Midpoint R N where
  toFun x := (ofVal x.val.1, ofVal x.val.2)
  invFun p := ofVal (p.1.val, p.2.val)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := Prod.ext
    (Midpoint.ext (by
      change (midpoint R x.val y.val).1 = midpoint R x.val.1 y.val.1
      simp only [midpoint_eq_smul_add]; rfl))
    (Midpoint.ext (by
      change (midpoint R x.val y.val).2 = midpoint R x.val.2 y.val.2
      simp only [midpoint_eq_smul_add]; rfl))

/-- Evaluation of `Quandle.Midpoint.prodEquiv R M N`. -/
@[simp, grind =] theorem prodEquiv_apply {R M N : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (x : Midpoint R (M × N)) :
    prodEquiv R M N x = (ofVal (R := R) x.val.1, ofVal (R := R) x.val.2) := rfl

/-- Evaluation of `(Quandle.Midpoint.prodEquiv R M N).symm`. -/
@[simp, grind =] theorem prodEquiv_symm_apply {R M N : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : Midpoint R M × Midpoint R N) :
    (prodEquiv R M N).symm p = ofVal (R := R) (p.1.val, p.2.val) := rfl

/-- Canonical quandle isomorphism `Midpoint R (∀ i, M i) ≃◃ ∀ i, Midpoint R (M i)`. -/
def piEquiv (R : Type*) {ι : Type*} (M : ι → Type*) [Ring R] [Invertible (2 : R)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Midpoint R (∀ i, M i) ≃◃ ∀ i, Midpoint R (M i) where
  toFun x i := ofVal (x.val i)
  invFun f := ofVal fun i ↦ (f i).val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := funext fun i ↦
    Midpoint.ext (by simp only [Shelf.pi_act_apply, act_eq, val_ofVal, midpoint_eq_smul_add]; rfl)

/-- Evaluation of `Quandle.Midpoint.piEquiv R M`. -/
@[simp, grind =] theorem piEquiv_apply {R : Type*} {ι : Type*} {M : ι → Type*}
    [Ring R] [Invertible (2 : R)] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : Midpoint R (∀ i, M i)) (i : ι) :
    piEquiv R M x i = ofVal (R := R) (x.val i) := rfl

/-- Evaluation of `(Quandle.Midpoint.piEquiv R M).symm`. -/
@[simp, grind =] theorem piEquiv_symm_apply {R : Type*} {ι : Type*} {M : ι → Type*}
    [Ring R] [Invertible (2 : R)] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (f : ∀ i, Midpoint R (M i)) :
    (piEquiv R M).symm f = ofVal (R := R) (fun i ↦ (f i).val) := rfl

end RingChangeAndProducts

end Midpoint

/-- Halving additive automorphism `m ↦ (⅟(2 : R)) • m` on an `R`-module `M`, with inverse
`m ↦ 2 • m`. -/
def halfAddAut (R M : Type*) [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M] :
    AddAut M where
  toFun m := (⅟(2 : R)) • m
  invFun m := 2 • m
  left_inv m := by
    dsimp only
    rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_two, smul_smul, mul_invOf_self, one_smul]
  right_inv m := by
    dsimp only
    rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_two, smul_smul, invOf_mul_self, one_smul]
  map_add' := smul_add (⅟(2 : R))

/-- Evaluation of `Quandle.halfAddAut R M`. -/
@[simp, grind =] theorem halfAddAut_apply {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (m : M) :
    halfAddAut R M m = (⅟(2 : R)) • m := rfl

/-- Evaluation of `(Quandle.halfAddAut R M).symm`. -/
@[simp, grind =] theorem halfAddAut_symm_apply {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (m : M) :
    (halfAddAut R M).symm m = 2 • m := rfl

namespace Midpoint

/-- Canonical quandle isomorphism identifying `Quandle.Midpoint R M` with the additive Alexander
quandle `Quandle.AddAlexander M (Quandle.halfAddAut R M)`. -/
def equivAddAlexander (R M : Type*) [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M] :
    Midpoint R M ≃◃ AddAlexander M (halfAddAut R M) where
  toFun x := AddAlexander.ofVal x.val
  invFun y := ofVal y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := AddAlexander.ext <| by
    simp only [act_eq, val_ofVal, midpoint_eq_smul_add, smul_add, AddAlexander.act_eq,
      AddAlexander.val_ofVal, halfAddAut_apply]
    have hx : x.val - (⅟(2 : R)) • x.val = (⅟(2 : R)) • x.val :=
      sub_eq_of_eq_add (invOf_two_smul_add_invOf_two_smul R x.val).symm
    rw [add_sub_assoc, hx, add_comm]

/-- Evaluation of `Quandle.Midpoint.equivAddAlexander R M`. -/
@[simp, grind =] theorem equivAddAlexander_apply {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (x : Midpoint R M) :
    equivAddAlexander R M x = AddAlexander.ofVal (φ := halfAddAut R M) x.val := rfl

/-- Evaluation of `(Quandle.Midpoint.equivAddAlexander R M).symm`. -/
@[simp, grind =] theorem equivAddAlexander_symm_apply {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (y : AddAlexander M (halfAddAut R M)) :
    (equivAddAlexander R M).symm y = ofVal (R := R) y.val := rfl

end Midpoint

end Quandle

namespace Shelf

/-- An additive Alexander quandle `Quandle.AddAlexander A φ` is commutative if and only if `φ` is
the inverse of doubling on `A` (`∀ a : A, 2 • φ a = a`). -/
theorem isCommutative_addAlexander_iff {A : Type*} [AddCommGroup A] (φ : AddAut A) :
    IsCommutative (Quandle.AddAlexander A φ) ↔ ∀ a : A, 2 • φ a = a := by
  rw [isCommutative_iff]
  refine ⟨fun h a ↦ ?_, fun h x y ↦ Quandle.AddAlexander.ext ?_⟩
  · have ha := congrArg Quandle.AddAlexander.val (h (.ofVal a) (.ofVal 0))
    simp only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, map_zero, zero_add,
      add_zero, sub_zero] at ha
    rw [two_nsmul]
    exact (sub_eq_iff_eq_add.mp ha).symm
  · simp only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal]
    have hx : x.val - φ x.val = φ x.val :=
      sub_eq_of_eq_add (by rw [← two_nsmul, h x.val])
    have hy : y.val - φ y.val = φ y.val :=
      sub_eq_of_eq_add (by rw [← two_nsmul, h y.val])
    rw [add_sub_assoc, hx, add_sub_assoc, hy, add_comm]

end Shelf

namespace Quandle

/-- Explicit `Invertible 2` instance on the odd modular ring `ZMod (2 * n + 1)` with inverse
`n + 1`. -/
instance instInvertibleTwoZModOdd (n : ℕ) : Invertible (2 : ZMod (2 * n + 1)) where
  invOf := (n + 1 : ZMod (2 * n + 1))
  invOf_mul_self := by
    have h0 : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self (2 * n + 1)
    push_cast at h0
    calc ((n : ZMod (2 * n + 1)) + 1) * 2 = (2 * (n : ZMod (2 * n + 1)) + 1) + 1 := by ring
      _ = 1 := by rw [h0, zero_add]
  mul_invOf_self := by
    have h0 : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self (2 * n + 1)
    push_cast at h0
    calc 2 * ((n : ZMod (2 * n + 1)) + 1) = (2 * (n : ZMod (2 * n + 1)) + 1) + 1 := by ring
      _ = 1 := by rw [h0, zero_add]

/-- The cyclic midpoint quandle of odd order `2 * n + 1`, realized as
`Quandle.Midpoint (ZMod (2 * n + 1)) (ZMod (2 * n + 1))`. -/
abbrev CyclicMidpoint (n : ℕ) : Type := Midpoint (ZMod (2 * n + 1)) (ZMod (2 * n + 1))

/-- Explicit coordinate formula `(x ◃ y).val = (n + 1) * (x.val + y.val)` on
`Quandle.CyclicMidpoint n`. -/
theorem cyclicMidpoint_val_act (n : ℕ) (x y : CyclicMidpoint n) :
    (x ◃ y).val = (n + 1 : ZMod (2 * n + 1)) * (x.val + y.val) := by
  rw [Midpoint.act_eq_smul_add, smul_eq_mul]
  rfl

/-- Canonical quandle isomorphism `CyclicMidpoint 1 ≃◃ Dihedral 3` (`2 * (x + y) = 2 * x - y` in
`ZMod 3`). -/
def cyclicMidpointOneEquivDihedralThree : CyclicMidpoint 1 ≃◃ Dihedral 3 where
  toFun x := Dihedral.ofZMod x.val
  invFun y := Midpoint.ofVal (Dihedral.toZMod y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := Dihedral.ext <| by
    simp only [Dihedral.toZMod_ofZMod, Dihedral.toZMod_act, cyclicMidpoint_val_act]
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    calc ((1 : ZMod 3) + 1) * (x.val + y.val)
        = (2 * x.val - y.val) + 3 * y.val := by ring
      _ = 2 * x.val - y.val := by rw [h3, zero_mul, add_zero]

/-- Evaluation of `Quandle.cyclicMidpointOneEquivDihedralThree`. -/
@[simp, grind =] theorem cyclicMidpointOneEquivDihedralThree_apply (x : CyclicMidpoint 1) :
    cyclicMidpointOneEquivDihedralThree x = Dihedral.ofZMod x.val := rfl

/-- Evaluation of `Quandle.cyclicMidpointOneEquivDihedralThree.symm`. -/
@[simp, grind =] theorem cyclicMidpointOneEquivDihedralThree_symm_apply (y : Dihedral 3) :
    cyclicMidpointOneEquivDihedralThree.symm y =
      Midpoint.ofVal (R := ZMod 3) (Dihedral.toZMod y) := rfl

end Quandle

/-! ### Bruck--Murdoch--Toyoda Classification of Medial Latin and Medial Commutative Quandles -/

namespace Rack

/-- Type wrapper equipping a Latin rack `R` with the opposite-argument quasigroup multiplication
`x * y = y ◃ x`. -/
@[ext]
structure LatinQuasigroup (R : Type*) where
  /-- Wraps an element of `R` into `Rack.LatinQuasigroup R`. -/
  ofVal ::
  /-- Extracts the underlying element of `R`. -/
  val : R

namespace LatinQuasigroup

section Carrier
variable {R : Type*}

/-- Extracting `.val` after `Rack.LatinQuasigroup.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : R) : (ofVal x : LatinQuasigroup R).val = x := rfl

/-- Wrapping `x.val` via `Rack.LatinQuasigroup.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : LatinQuasigroup R) : ofVal x.val = x := rfl

variable (R) in
/-- Canonical bijection between `Rack.LatinQuasigroup R` and `R`. -/
def equiv : LatinQuasigroup R ≃ R := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Rack.LatinQuasigroup.equiv R`. -/
@[simp, grind =] theorem equiv_apply (x : LatinQuasigroup R) : equiv R x = x.val := rfl

/-- Evaluation of `(Rack.LatinQuasigroup.equiv R).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : R) : (equiv R).symm x = ofVal x := rfl

/-- `Rack.LatinQuasigroup R` is nonempty whenever `R` is nonempty. -/
instance instNonempty [h : Nonempty R] : Nonempty (LatinQuasigroup R) := h.map ofVal

end Carrier

section Ops
variable {R : Type*} [Shelf R]

/-- Multiplication `x * y = ofVal (y.val ◃ x.val)` on `Rack.LatinQuasigroup R`. -/
instance instMul : Mul (LatinQuasigroup R) where
  mul x y := ofVal (y.val ◃ x.val)

/-- Underlying value of `x * y` in `Rack.LatinQuasigroup R` is `y.val ◃ x.val`. -/
@[simp, grind =] theorem val_mul (x y : LatinQuasigroup R) : (x * y).val = y.val ◃ x.val := rfl

end Ops

/-- Quasigroup structure on `Rack.LatinQuasigroup R` induced by a Latin rack `R`. -/
@[instance_reducible]
noncomputable def quasigroup {R : Type*} [Rack R] (hL : Shelf.IsLatin R) :
    Quasigroup (LatinQuasigroup R) where
  mul := (· * ·)
  ldiv x w := ofVal ((Equiv.ofBijective (fun z : R ↦ z ◃ x.val) (hL x.val)).symm w.val)
  rdiv w y := ofVal (y.val ◃⁻¹ w.val)
  mul_ldiv_cancel x w := LatinQuasigroup.ext <|
    (Equiv.ofBijective (fun z : R ↦ z ◃ x.val) (hL x.val)).apply_symm_apply w.val
  ldiv_mul_cancel x y := LatinQuasigroup.ext <|
    (Equiv.ofBijective (fun z : R ↦ z ◃ x.val) (hL x.val)).symm_apply_apply y.val
  rdiv_mul_cancel w y := LatinQuasigroup.ext (Rack.act_invAct_eq y.val w.val)
  mul_rdiv_cancel x y := LatinQuasigroup.ext (Rack.invAct_act_eq y.val x.val)

/-- When `R` is a medial Latin rack, `Rack.LatinQuasigroup R` is a medial quasigroup. -/
theorem medial_quasigroup {R : Type*} [Rack R] [Shelf.Medial R] (hL : Shelf.IsLatin R) :
    @Quasigroup.Medial (LatinQuasigroup R) (quasigroup hL) := by
  let _ : Quasigroup (LatinQuasigroup R) := quasigroup hL
  refine ⟨fun w x y z ↦ LatinQuasigroup.ext ?_⟩
  simp only [val_mul]
  exact Shelf.Medial.medial z.val y.val x.val w.val

end LatinQuasigroup

end Rack

namespace Quandle

/-- **Bruck--Murdoch--Toyoda Theorem for Medial Latin Quandles**: every nonempty medial Latin
quandle `Q` is isomorphic to an additive Alexander quandle `Quandle.AddAlexander A φ` over an
abelian group `A` in the same universe such that `a ↦ a - φ a` (`id - φ`) is bijective. -/
theorem exists_addAlexander_of_medial_isLatin (Q : Type u) [Quandle Q] [Shelf.Medial Q]
    [Nonempty Q] (hL : Shelf.IsLatin Q) :
    ∃ (A : Type u) (_ : AddCommGroup A) (φ : AddAut A),
      Function.Bijective (fun a : A ↦ a - φ a) ∧ Nonempty (Q ≃◃ AddAlexander A φ) := by
  let _ : Quasigroup (Rack.LatinQuasigroup Q) := Rack.LatinQuasigroup.quasigroup hL
  have _ : Quasigroup.Medial (Rack.LatinQuasigroup Q) := Rack.LatinQuasigroup.medial_quasigroup hL
  obtain ⟨A, instA, φ, ψ, z, _, ⟨e⟩⟩ := Quasigroup.exists_affine_of_medial (Rack.LatinQuasigroup Q)
  have hidem : ∀ a : A, φ a + ψ a + z = a := fun a ↦ by
    let x : Quasigroup.Affine A φ ψ z := .ofVal a
    have hsq : e.symm x * e.symm x = e.symm x :=
      Rack.LatinQuasigroup.ext Quandle.fix
    have hx : x * x = x := by
      calc x * x = e (e.symm x) * e (e.symm x) := by rw [e.apply_symm_apply]
        _ = e (e.symm x * e.symm x) := (e.map_mul _ _).symm
        _ = x := by rw [hsq, e.apply_symm_apply]
    exact congrArg Quasigroup.Affine.val hx
  have hz : z = 0 := by
    have h0 := hidem 0
    simpa only [map_zero, add_zero, zero_add] using h0
  subst hz
  have hψ : ∀ a : A, a - φ a = ψ a := fun a ↦ by
    have ha := hidem a
    rw [add_zero] at ha
    exact sub_eq_of_eq_add' ha.symm
  have hbij : Function.Bijective (fun a : A ↦ a - φ a) := by
    have hfun : (fun a : A ↦ a - φ a) = ⇑ψ := funext hψ
    rw [hfun]
    exact ψ.bijective
  refine ⟨A, instA, φ, hbij, ⟨{
    toFun := fun q ↦ AddAlexander.ofVal (e (.ofVal q)).val
    invFun := fun w ↦ (e.symm (.ofVal w.val)).val
    left_inv := fun q ↦ by
      change (e.symm (Quasigroup.Affine.ofVal (e (.ofVal q)).val)).val = q
      rw [Quasigroup.Affine.ofVal_val, e.symm_apply_apply]
    right_inv := fun w ↦ AddAlexander.ext <| by
      change (e (Rack.LatinQuasigroup.ofVal (e.symm (.ofVal w.val)).val)).val = w.val
      rw [Rack.LatinQuasigroup.ofVal_val, e.apply_symm_apply]
    map_act' := fun {x y} ↦ AddAlexander.ext <| by
      have hmul : e (.ofVal (x ◃ y)) = e (.ofVal y) * e (.ofVal x) :=
        e.map_mul (.ofVal y) (.ofVal x)
      change (e (.ofVal (x ◃ y))).val =
        φ (e (.ofVal y)).val + (e (.ofVal x)).val - φ (e (.ofVal x)).val
      rw [hmul, Quasigroup.Affine.val_mul, add_zero, ← hψ (e (.ofVal x)).val,
        add_sub_assoc] }⟩⟩

/-- Canonical `Invertible 2` instance on the localization `Localization.Away (2 : ℤ)`
($\mathbb{Z}[1/2]$). -/
noncomputable instance instInvertibleTwoLocalizationAway :
    Invertible (2 : Localization.Away (2 : ℤ)) where
  invOf := IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
  invOf_mul_self := by
    rw [mul_comm]
    simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)
  mul_invOf_self := by
    simpa using IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)

/-- **Bruck--Murdoch--Toyoda Theorem for Medial Commutative Quandles**: every nonempty medial
commutative quandle `Q` is isomorphic to the midpoint quandle
`Quandle.Midpoint (Localization.Away (2 : ℤ)) M` over a $\mathbb{Z}[1/2]$-module `M` in the same
universe. -/
theorem exists_midpoint_of_medial_isCommutative (Q : Type u) [Quandle Q] [Shelf.Medial Q]
    [Nonempty Q] (hc : Shelf.IsCommutative Q) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (Localization.Away (2 : ℤ)) M),
      Nonempty (Q ≃◃ Midpoint (Localization.Away (2 : ℤ)) M) := by
  obtain ⟨A, instA, φ, _, ⟨e⟩⟩ := exists_addAlexander_of_medial_isLatin Q hc.isLatin
  have hcA : Shelf.IsCommutative (AddAlexander A φ) := hc.of_surjective e.toShelfHom e.surjective
  have h2 : ∀ a : A, 2 • φ a = a := (Shelf.isCommutative_addAlexander_iff φ).mp hcA
  have hφ2 : ∀ a : A, φ (2 • a) = a := fun a ↦ by
    rw [two_nsmul, map_add, ← two_nsmul, h2 a]
  let φLin : Module.End ℤ A :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun n a ↦ map_zsmul φ n a }
  have hφ_center : φLin ∈ Subring.center (Module.End ℤ A) := by
    rw [Subring.mem_center_iff]
    intro g
    ext a
    calc g (φ a) = φ (2 • g (φ a)) := (hφ2 (g (φ a))).symm
      _ = φ (g (φ a) + g (φ a)) := by rw [two_nsmul]
      _ = φ (g (φ a + φ a)) := by rw [← map_add g]
      _ = φ (g (2 • φ a)) := by rw [← two_nsmul]
      _ = φ (g a) := by rw [h2 a]
  let C := Subring.center (Module.End ℤ A)
  have hmul_one : (2 : C) * ⟨φLin, hφ_center⟩ = 1 := by
    ext a
    change ((2 : Module.End ℤ A) * φLin) a = a
    rw [← one_add_one_eq_two, add_mul, one_mul, LinearMap.add_apply, ← two_nsmul]
    exact h2 a
  have hg : IsUnit (Int.castRingHom C (2 : ℤ)) := by
    rw [map_ofNat]
    exact (⟨(2 : C), ⟨φLin, hφ_center⟩, hmul_one, mul_comm (2 : C) _ ▸ hmul_one⟩ : Cˣ).isUnit
  let ρ₀ : Localization.Away (2 : ℤ) →+* C :=
    IsLocalization.Away.lift (S := Localization.Away (2 : ℤ)) (2 : ℤ) hg
  let ρ : Localization.Away (2 : ℤ) →+* Module.End ℤ A := C.subtype.comp ρ₀
  let instMod : Module (Localization.Away (2 : ℤ)) A := Module.compHom A ρ
  have hρ2 : ρ 2 = 2 := map_ofNat ρ 2
  have hρ_half : ∀ a : A, (⅟(2 : Localization.Away (2 : ℤ))) • a = φ a := fun a ↦ by
    let s : Localization.Away (2 : ℤ) := ⅟(2 : Localization.Away (2 : ℤ))
    have hs : 2 * s = 1 := mul_invOf_self (2 : Localization.Away (2 : ℤ))
    have hρs : (2 : Module.End ℤ A) * ρ s = 1 := by
      calc (2 : Module.End ℤ A) * ρ s = ρ 2 * ρ s := by rw [hρ2]
        _ = ρ (2 * s) := (ρ.map_mul 2 s).symm
        _ = 1 := by rw [hs, map_one]
    have h2s : 2 • (ρ s a) = a := by
      have happ := LinearMap.congr_fun hρs a
      rw [← one_add_one_eq_two, add_mul, one_mul, LinearMap.add_apply, one_apply_eq_self,
        ← two_nsmul] at happ
      exact happ
    calc s • a = ρ s a := rfl
      _ = φ (2 • (ρ s a)) := (hφ2 _).symm
      _ = φ a := by rw [h2s]
  let eMid : AddAlexander A φ ≃◃ Midpoint (Localization.Away (2 : ℤ)) A :=
    { toFun := fun x ↦ Midpoint.ofVal x.val
      invFun := fun y ↦ AddAlexander.ofVal y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_act' := fun {x y} ↦ Midpoint.ext <| by
        rw [Midpoint.act_eq_smul_add]
        dsimp only [AddAlexander.act_eq, AddAlexander.val_ofVal, Midpoint.val_ofVal]
        rw [hρ_half (x.val + y.val), map_add]
        have hx : x.val - φ x.val = φ x.val :=
          sub_eq_of_eq_add (by rw [← two_nsmul, h2 x.val])
        rw [add_sub_assoc, hx, add_comm] }
  exact ⟨A, instA, instMod, ⟨e.trans eMid⟩⟩

/-- Sharpness of `[Nonempty Q]` in `Quandle.exists_addAlexander_of_medial_isLatin`: `PEmpty` is a
medial Latin quandle, yet no additive Alexander quandle can be isomorphic to `PEmpty` because every
abelian group contains `0`. -/
theorem not_exists_addAlexander_pempty :
    ¬ ∃ (A : Type u) (_ : AddCommGroup A) (φ : AddAut A),
      Nonempty (PEmpty.{v + 1} ≃◃ AddAlexander A φ) := by
  rintro ⟨A, _, φ, ⟨e⟩⟩
  exact (e.symm (.ofVal 0)).elim

/-- Sharpness of `[Nonempty Q]` in `Quandle.exists_midpoint_of_medial_isCommutative`: `PEmpty` is a
medial commutative quandle, yet no midpoint quandle can be isomorphic to `PEmpty` because every
module contains `0`. -/
theorem not_exists_midpoint_pempty :
    ¬ ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (Localization.Away (2 : ℤ)) M),
      Nonempty (PEmpty.{v + 1} ≃◃ Midpoint (Localization.Away (2 : ℤ)) M) := by
  rintro ⟨M, _, _, ⟨e⟩⟩
  exact (e.symm (.ofVal 0)).elim

end Quandle

end
