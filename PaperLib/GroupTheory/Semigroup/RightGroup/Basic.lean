module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
public import PaperLib.GroupTheory.Semigroup.ReesMatrix

/-!
# Right Groups, Canonical Projections, and Automorphism Decompositions

Foundational theory of right simple semigroups, right zero semigroups, and right groups in both
multiplicative and additive conventions: Clifford--Preston Lemma 1.26 and Theorem 1.27, constructive
`RightGroup` and `AddRightGroup` typeclasses, canonical idempotent and groupal projections, the
subgroup $S e$, the basepoint-independent group congruence $S / {\sim}$, and the automorphism group
isomorphism $\mathrm{Aut}_{\mathrm{SGrp}}(S) \simeq^* \mathrm{Aut}_{\mathrm{Grp}}(S e) \times
\mathrm{Sym}_{E(S)}$.

## Main declarations

- `AddSemigroup.IsRightSimple`, `Semigroup.IsRightSimple.mul_of_isIdempotentElem`,
  `AddSemigroup.IsRightSimple.add_of_isAddIdempotentElem`: additive right simple semigroups and
  Clifford--Preston Lemma 1.26.
- `AddSemigroup.IsAddRightZeroSemigroup`, `AddSemigroup.IsAddLeftZeroSemigroup`,
  `AddRightZeroSemigroup`, `Semigroup.IsRightZeroSemigroup.mulHomOfFun`,
  `AddSemigroup.IsAddRightZeroSemigroup.addHomOfFun`: additive zero bands and homomorphisms from
  arbitrary maps.
- `Semigroup.isRightGroup_iff_forall_existsUnique`, `AddSemigroup.IsAddRightGroup`,
  `Semigroup.isRightGroup_tfae`, `Semigroup.isRightGroup_of_mulEquiv_prod`,
  `AddSemigroup.isAddRightGroup_tfae`, `AddSemigroup.isAddRightGroup_of_addEquiv_prod`:
  right-group characterizations and Clifford--Preston Theorem 1.27.
- `RightGroup`, `AddRightGroup`, `AddHom.map_addLdiv`, `AddEquiv.map_addLdiv`,
  `MulEquiv.map_ldiv`: constructive right-group typeclasses, instances, and left-division
  preservation.
- `RightGroup.idempotents`, `RightGroup.idempotentsSubsemigroup`,
  `RightGroup.isGroup_iff_subsingleton_idempotents`, `RightGroup.idemProj`,
  `RightGroup.idemProjHom`, `RightGroup.groupProj`, `RightGroup.groupProjHom`,
  `RightGroup.groupPart`, `RightGroup.groupPartSubsemigroup`, `RightGroup.groupPartGroup`,
  `RightGroup.groupInv`, `RightGroup.groupInv_mul_eq_ldiv`, `RightGroup.mulEquivProd`,
  `RightGroup.exists_idemProj_mul_groupProj_ne_self`, `RightGroup.groupCon`,
  `RightGroup.groupPartMulEquivQuotient`, `RightGroup.autMulEquiv` (and full `AddRightGroup`
  counterparts): canonical projections, subgroup $S e$, congruences, and automorphism decomposition.
-/

public section

namespace PaperLib

/-! ### 1. Right Simple Semigroups and Right Zero Semigroups -/

namespace Semigroup
open _root_.Semigroup
/-- Clifford--Preston Lemma 1.26: every idempotent of a right simple semigroup is a left
identity. -/
theorem IsRightSimple.mul_of_isIdempotentElem {S : Type*} [Semigroup S] (hS : IsRightSimple S)
    {e : S} (he : IsIdempotentElem e) (s : S) : e * s = s := by
  obtain ⟨x, rfl⟩ := isRightSimple_iff_forall_exists_mul.mp hS e s; rw [← mul_assoc, he.eq]
/-- Every right zero semigroup is right simple. -/
theorem IsRightZeroSemigroup.isRightSimple {E : Type*} [Semigroup E] (hE : IsRightZeroSemigroup E) :
    IsRightSimple E := hE.isRightGroup.isRightSimple
/-- Every set-theoretic map between right zero semigroups is a semigroup homomorphism. -/
@[expose] def IsRightZeroSemigroup.mulHomOfFun {E₁ E₂ : Type*} [Semigroup E₁] [Semigroup E₂]
    (h₁ : IsRightZeroSemigroup E₁) (h₂ : IsRightZeroSemigroup E₂) (f : E₁ → E₂) : E₁ →ₙ* E₂ where
  toFun := f
  map_mul' x y := by rw [isRightZeroSemigroup_iff.mp h₁ x y, isRightZeroSemigroup_iff.mp h₂]
lemma IsRightZeroSemigroup.mulHomOfFun_def {E₁ E₂ : Type*} [Semigroup E₁] [Semigroup E₂]
    (h₁ : IsRightZeroSemigroup E₁) (h₂ : IsRightZeroSemigroup E₂) (f : E₁ → E₂) :
    (IsRightZeroSemigroup.mulHomOfFun h₁ h₂ f : E₁ → E₂) = f := rfl
@[simp, grind =] theorem IsRightZeroSemigroup.mulHomOfFun_apply {E₁ E₂ : Type*}
    [Semigroup E₁] [Semigroup E₂] (h₁ : IsRightZeroSemigroup E₁) (h₂ : IsRightZeroSemigroup E₂)
    (f : E₁ → E₂) (x : E₁) : IsRightZeroSemigroup.mulHomOfFun h₁ h₂ f x = f x := rfl
/-- `Fintype` instance on `Semigroup.RightZeroSemigroup α`. -/
instance RightZeroSemigroup.instFintype {α : Type*} [Fintype α] :
    Fintype (RightZeroSemigroup α) := Fintype.ofEquiv α (RightZeroSemigroup.equiv α).symm
/-- `Subsingleton` instance on `Semigroup.RightZeroSemigroup α`. -/
instance RightZeroSemigroup.instSubsingleton {α : Type*} [Subsingleton α] :
    Subsingleton (RightZeroSemigroup α) := (RightZeroSemigroup.equiv α).injective.subsingleton
/-- Unique-left-division characterization of `Semigroup.IsRightGroup`: a semigroup `S` is a right
group iff every equation `a * x = b` admits a unique solution `x : S`. -/
theorem isRightGroup_iff_forall_existsUnique {S : Type*} [Semigroup S] :
    IsRightGroup S ↔ ∀ a b : S, ∃! x : S, a * x = b := by
  rw [isRightGroup_iff, isRightSimple_iff_forall_exists_mul]
  refine ⟨fun ⟨hRS, hLC⟩ a b ↦
      let ⟨x, hx⟩ := hRS a b
      ⟨x, hx, fun y hy ↦ @mul_left_cancel S _ hLC a y x (hy.trans hx.symm)⟩,
    fun h ↦ ⟨fun a b ↦ (h a b).exists, ⟨fun a x y hxy ↦ (h a (a * y)).unique hxy rfl⟩⟩⟩
end Semigroup

namespace AddSemigroup
/-- An additive semigroup `S` is *right simple* if `∀ a b : S, ∃ x : S, a + x = b`. -/
@[expose] def IsRightSimple (S : Type*) [AddSemigroup S] : Prop := ∀ a b : S, ∃ x : S, a + x = b
lemma isRightSimple_def (S : Type*) [AddSemigroup S] :
    IsRightSimple S = ∀ a b : S, ∃ x : S, a + x = b := rfl
@[grind =] theorem isRightSimple_iff {S : Type*} [AddSemigroup S] :
    IsRightSimple S ↔ ∀ a b : S, ∃ x : S, a + x = b := Iff.rfl
/-- Additive Clifford--Preston Lemma 1.26: every additive idempotent of a right simple additive
semigroup is a left identity (`e + s = s`). -/
theorem IsRightSimple.add_of_isAddIdempotentElem {S : Type*} [AddSemigroup S] (hS : IsRightSimple S)
    {e : S} (he : IsAddIdempotentElem e) (s : S) : e + s = s := by
  obtain ⟨x, rfl⟩ := hS e s; rw [← add_assoc, he.eq]
/-- An additive semigroup `S` is an *additive right zero semigroup* if `x + y = y` for all
`x, y`. -/
@[expose] def IsAddRightZeroSemigroup (S : Type*) [AddSemigroup S] : Prop := ∀ x y : S, x + y = y
lemma isAddRightZeroSemigroup_def (S : Type*) [AddSemigroup S] :
    IsAddRightZeroSemigroup S = ∀ x y : S, x + y = y := rfl
@[grind =] theorem isAddRightZeroSemigroup_iff {S : Type*} [AddSemigroup S] :
    IsAddRightZeroSemigroup S ↔ ∀ x y : S, x + y = y := Iff.rfl
/-- An additive semigroup `S` is an *additive left zero semigroup* if `x + y = x` for all `x, y`. -/
@[expose] def IsAddLeftZeroSemigroup (S : Type*) [AddSemigroup S] : Prop := ∀ x y : S, x + y = x
lemma isAddLeftZeroSemigroup_def (S : Type*) [AddSemigroup S] :
    IsAddLeftZeroSemigroup S = ∀ x y : S, x + y = x := rfl
@[grind =] theorem isAddLeftZeroSemigroup_iff {S : Type*} [AddSemigroup S] :
    IsAddLeftZeroSemigroup S ↔ ∀ x y : S, x + y = x := Iff.rfl
/-- Every additive right zero semigroup is right simple. -/
theorem IsAddRightZeroSemigroup.isRightSimple {E : Type*} [AddSemigroup E]
    (hE : IsAddRightZeroSemigroup E) : IsRightSimple E := fun a b ↦ ⟨b, hE a b⟩
/-- Every set-theoretic map between additive right zero semigroups is an `AddHom`. -/
@[expose]
def IsAddRightZeroSemigroup.addHomOfFun {E₁ E₂ : Type*} [AddSemigroup E₁] [AddSemigroup E₂]
    (h₁ : IsAddRightZeroSemigroup E₁) (h₂ : IsAddRightZeroSemigroup E₂) (f : E₁ → E₂) :
    E₁ →ₙ+ E₂ where
  toFun := f
  map_add' x y := by rw [h₁ x y, h₂ (f x) (f y)]
lemma IsAddRightZeroSemigroup.addHomOfFun_def {E₁ E₂ : Type*} [AddSemigroup E₁] [AddSemigroup E₂]
    (h₁ : IsAddRightZeroSemigroup E₁) (h₂ : IsAddRightZeroSemigroup E₂) (f : E₁ → E₂) :
    (h₁.addHomOfFun h₂ f : E₁ → E₂) = f := rfl
@[simp, grind =] theorem IsAddRightZeroSemigroup.addHomOfFun_apply {E₁ E₂ : Type*}
    [AddSemigroup E₁] [AddSemigroup E₂] (h₁ : IsAddRightZeroSemigroup E₁)
    (h₂ : IsAddRightZeroSemigroup E₂) (f : E₁ → E₂) (x : E₁) :
    h₁.addHomOfFun h₂ f x = f x := rfl
/-- Predicate that an additive semigroup `S` is an *additive right group*: `S` is nonempty and
every `a + x = b` has a unique solution `x`. -/
@[expose] def IsAddRightGroup (S : Type*) [AddSemigroup S] : Prop :=
  Nonempty S ∧ ∀ a b : S, ∃! x : S, a + x = b
lemma isAddRightGroup_def (S : Type*) [AddSemigroup S] :
    IsAddRightGroup S = (Nonempty S ∧ ∀ a b : S, ∃! x : S, a + x = b) := rfl
@[grind =] theorem isAddRightGroup_iff {S : Type*} [AddSemigroup S] :
    IsAddRightGroup S ↔ Nonempty S ∧ ∀ a b : S, ∃! x : S, a + x = b := Iff.rfl
end AddSemigroup

/-- Wrapper equipping any type `α` with the additive right-zero semigroup law `x + y = y`. -/
@[ext] structure AddRightZeroSemigroup (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α
  deriving DecidableEq

namespace AddRightZeroSemigroup
/-- Canonical bijection `AddRightZeroSemigroup α ≃ α`. -/
@[expose]
def equiv (α : Type*) : AddRightZeroSemigroup α ≃ α := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
lemma equiv_def (α : Type*) : equiv α = ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp, grind =] theorem equiv_apply {α : Type*} (x : AddRightZeroSemigroup α) :
    equiv α x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = ⟨a⟩ := rfl
/-- `AddSemigroup` structure on `AddRightZeroSemigroup α` given by `x + y = y`. -/
instance instAddSemigroup (α : Type*) : AddSemigroup (AddRightZeroSemigroup α) where
  add _ y := y; add_assoc _ _ _ := rfl
@[simp, grind =] theorem add_eq {α : Type*} (x y : AddRightZeroSemigroup α) : x + y = y := rfl
/-- `Finite` instance on `AddRightZeroSemigroup α`. -/
instance instFinite {α : Type*} [Finite α] : Finite (AddRightZeroSemigroup α) :=
  Finite.of_equiv α (equiv α).symm
/-- `Fintype` instance on `AddRightZeroSemigroup α`. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (AddRightZeroSemigroup α) :=
  Fintype.ofEquiv α (equiv α).symm
/-- `Nonempty` instance on `AddRightZeroSemigroup α`. -/
instance instNonempty {α : Type*} [Nonempty α] : Nonempty (AddRightZeroSemigroup α) :=
  Nonempty.map mk (inferInstance : Nonempty α)
/-- `Nontrivial` instance on `AddRightZeroSemigroup α`. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (AddRightZeroSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩
/-- `Subsingleton` instance on `AddRightZeroSemigroup α`. -/
instance instSubsingleton {α : Type*} [Subsingleton α] : Subsingleton (AddRightZeroSemigroup α) :=
  (equiv α).injective.subsingleton
/-- `AddRightZeroSemigroup α` satisfies `AddSemigroup.IsAddRightZeroSemigroup`. -/
theorem isAddRightZeroSemigroup (α : Type*) :
    AddSemigroup.IsAddRightZeroSemigroup (AddRightZeroSemigroup α) := fun _ _ ↦ rfl
end AddRightZeroSemigroup

/-! ### 2. Constructive `RightGroup` and `AddRightGroup` Typeclasses -/

/-- Constructive multiplicative right group: a nonempty semigroup equipped with left division
`ldiv` cancelling left multiplication on both sides. -/
class RightGroup (S : Type*) [Semigroup S] where
  /-- Multiplicative left division `ldiv x y`, the unique solution `z` to `x * z = y`. -/
  ldiv : S → S → S
  /-- Left multiplication cancels `ldiv`. -/
  mul_ldiv_cancel : ∀ x y : S, x * ldiv x y = y
  /-- `ldiv` cancels left multiplication. -/
  ldiv_mul_cancel : ∀ x y : S, ldiv x (x * y) = y
  /-- Nonemptiness of the underlying carrier `S`. -/
  nonempty' : Nonempty S

namespace RightGroup
/-- Every `RightGroup` is canonically a `LeftQuasigroup` with left division `RightGroup.ldiv`. -/
instance (priority := 100) toLeftQuasigroup (S : Type*) [Semigroup S] [RightGroup S] :
    LeftQuasigroup S where
  ldiv := RightGroup.ldiv
  mul_ldiv_cancel := RightGroup.mul_ldiv_cancel
  ldiv_mul_cancel := RightGroup.ldiv_mul_cancel
/-- Any two `RightGroup` structures on the same semigroup coincide. -/
@[ext] theorem ext {S : Type*} [Semigroup S] {r₁ r₂ : RightGroup S} : r₁ = r₂ := by
  cases r₁ with | mk d₁ ml₁ lm₁ ne₁ =>
    cases r₂ with | mk d₂ ml₂ lm₂ ne₂ =>
      have hd : d₁ = d₂ := funext₂ fun x y ↦ by
        have h := lm₁ x (d₂ x y); rw [ml₂ x y] at h; exact h
      subst hd; rfl
/-- Every `RightGroup` is `Nonempty`. -/
scoped instance instNonempty (S : Type*) [Semigroup S] [RightGroup S] : Nonempty S := nonempty'
/-- Every `RightGroup` is right simple. -/
theorem isRightSimple (S : Type*) [Semigroup S] [RightGroup S] : Semigroup.IsRightSimple S :=
  Semigroup.isRightSimple_iff_forall_exists_mul.mpr fun a b ↦
    ⟨LeftQuasigroup.ldiv a b, LeftQuasigroup.mul_ldiv_cancel a b⟩
/-- Every `RightGroup` satisfies `Semigroup.IsRightGroup`. -/
theorem isRightGroup (S : Type*) [Semigroup S] [RightGroup S] : Semigroup.IsRightGroup S :=
  ⟨isRightSimple S, inferInstance⟩
/-- Construct a `RightGroup` structure from `Semigroup.IsRightGroup` on a nonempty semigroup. -/
@[expose, instance_reducible]
noncomputable def ofIsRightGroup {S : Type*} [Semigroup S] [Nonempty S]
    (h : Semigroup.IsRightGroup S) : RightGroup S :=
  let h' := Semigroup.isRightGroup_iff_forall_existsUnique.mp h
  let bij (x : S) : Function.Bijective (x * ·) :=
    ⟨fun _ _ huv ↦ (h' x _).unique huv rfl, fun b ↦ (h' x b).exists⟩
  { ldiv := fun x y ↦ (Equiv.ofBijective (x * ·) (bij x)).symm y
    mul_ldiv_cancel := fun x y ↦ (Equiv.ofBijective (x * ·) (bij x)).apply_symm_apply y
    ldiv_mul_cancel := fun x y ↦ (Equiv.ofBijective (x * ·) (bij x)).symm_apply_apply y
    nonempty' := inferInstance }
end RightGroup

open scoped RightGroup

/-- Every multiplicative isomorphism between left quasigroups preserves `LeftQuasigroup.ldiv`. -/
@[simp, grind =] theorem MulEquiv.map_ldiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ ≃* Q₂) (x y : Q₁) :
    f (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (f x) (f y) :=
  MulHom.map_ldiv (f : Q₁ →ₙ* Q₂) x y
/-- Every `Group` is canonically a `RightGroup` with `ldiv a b = a⁻¹ * b`. -/
instance (priority := 100) Group.toRightGroup {G : Type*} [Group G] : RightGroup G where
  ldiv a b := a⁻¹ * b
  mul_ldiv_cancel := mul_inv_cancel_left
  ldiv_mul_cancel := inv_mul_cancel_left
  nonempty' := ⟨1⟩
@[simp, grind =] theorem Group.leftQuasigroup_ldiv {G : Type*} [Group G] (a b : G) :
    LeftQuasigroup.ldiv a b = a⁻¹ * b := rfl
/-- Every nonempty `Semigroup.RightZeroSemigroup α` is a `RightGroup` with `ldiv _ b = b`. -/
instance Semigroup.RightZeroSemigroup.instRightGroup {α : Type*} [Nonempty α] :
    RightGroup (Semigroup.RightZeroSemigroup α) where
  ldiv _ b := b; mul_ldiv_cancel _ _ := rfl; ldiv_mul_cancel _ _ := rfl; nonempty' := inferInstance
@[simp, grind =] theorem Semigroup.RightZeroSemigroup.ldiv_eq {α : Type*} [Nonempty α]
    (a b : Semigroup.RightZeroSemigroup α) : LeftQuasigroup.ldiv a b = b := rfl
/-- Direct product of two `RightGroup`s with coordinatewise multiplication and left division. -/
instance Prod.instRightGroup {S₁ S₂ :
    Type*} [Semigroup S₁] [RightGroup S₁] [Semigroup S₂] [RightGroup S₂] :
    RightGroup (S₁ × S₂) where
  ldiv p q := (LeftQuasigroup.ldiv p.1 q.1, LeftQuasigroup.ldiv p.2 q.2)
  mul_ldiv_cancel _ _ :=
    Prod.ext (LeftQuasigroup.mul_ldiv_cancel _ _) (LeftQuasigroup.mul_ldiv_cancel _ _)
  ldiv_mul_cancel _ _ :=
    Prod.ext (LeftQuasigroup.ldiv_mul_cancel _ _) (LeftQuasigroup.ldiv_mul_cancel _ _)
  nonempty' := inferInstance

/-- Constructive additive right group: a nonempty additive semigroup equipped with additive left
division `addLdiv` cancelling left addition on both sides. -/
class AddRightGroup (S : Type*) [AddSemigroup S] where
  /-- Additive left division `addLdiv x y`, the unique solution `z` to `x + z = y`. -/
  addLdiv : S → S → S
  /-- Left addition cancels `addLdiv`. -/
  add_addLdiv_cancel : ∀ x y : S, x + addLdiv x y = y
  /-- `addLdiv` cancels left addition. -/
  addLdiv_add_cancel : ∀ x y : S, addLdiv x (x + y) = y
  /-- Nonemptiness of the underlying carrier `S`. -/
  nonempty' : Nonempty S
attribute [simp, grind =] AddRightGroup.add_addLdiv_cancel AddRightGroup.addLdiv_add_cancel

namespace AddRightGroup
/-- Any two `AddRightGroup` structures on the same additive semigroup coincide. -/
@[ext] theorem ext {S : Type*} [AddSemigroup S] {r₁ r₂ : AddRightGroup S} : r₁ = r₂ := by
  cases r₁ with | mk d₁ ad₁ da₁ ne₁ =>
    cases r₂ with | mk d₂ ad₂ da₂ ne₂ =>
      have hd : d₁ = d₂ := funext₂ fun x y ↦ by
        have h := da₁ x (d₂ x y); rw [ad₂ x y] at h; exact h
      subst hd; rfl

section Basic
variable {S : Type*} [AddSemigroup S] [AddRightGroup S]
/-- Every `AddRightGroup` is `Nonempty`. -/
scoped instance instNonempty : Nonempty S := nonempty'
/-- Left addition by `x : S` packaged as a permutation `Equiv.Perm S`. -/
@[expose] def leftAddPerm (x : S) : Equiv.Perm S :=
  ⟨(x + ·), addLdiv x, addLdiv_add_cancel x, add_addLdiv_cancel x⟩
lemma leftAddPerm_def (x : S) :
    leftAddPerm x = ⟨(x + ·), addLdiv x, addLdiv_add_cancel x, add_addLdiv_cancel x⟩ := rfl
@[simp, grind =] theorem leftAddPerm_apply (x y : S) : leftAddPerm x y = x + y := rfl
@[simp, grind =] theorem leftAddPerm_symm_apply (x y : S) :
    (leftAddPerm x).symm y = addLdiv x y := rfl
/-- Left cancellation in an additive right group. -/
theorem add_left_cancel {x y z : S} (h : x + y = x + z) : y = z := by
  simpa only [addLdiv_add_cancel] using congrArg (addLdiv x) h
/-- Every `AddRightGroup` is left-cancellative under addition. -/
scoped instance instIsLeftCancelAdd :
    IsLeftCancelAdd S where add_left_cancel _ _ _ := add_left_cancel
/-- Characterization of `addLdiv x y = z` via `x + z = y`. -/
theorem addLdiv_eq_iff {x y z : S} : addLdiv x y = z ↔ x + z = y :=
  ⟨fun h ↦ by rw [← h, add_addLdiv_cancel], fun h ↦ by rw [← h, addLdiv_add_cancel]⟩
/-- Characterization of `z = addLdiv x y` via `x + z = y`. -/
theorem eq_addLdiv_iff {x y z : S} : z = addLdiv x y ↔ x + z = y := eq_comm.trans addLdiv_eq_iff
end Basic

/-- Every `AddRightGroup` is right simple. -/
theorem isRightSimple (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    AddSemigroup.IsRightSimple S :=
  fun a b ↦ ⟨addLdiv a b, add_addLdiv_cancel a b⟩
/-- Every `AddRightGroup` satisfies `AddSemigroup.IsAddRightGroup`. -/
theorem isAddRightGroup (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    AddSemigroup.IsAddRightGroup S :=
  ⟨inferInstance, fun a b ↦ ⟨addLdiv a b, add_addLdiv_cancel a b,
    fun _ hx ↦ eq_addLdiv_iff.mpr hx⟩⟩
/-- Construct an `AddRightGroup` structure from `AddSemigroup.IsAddRightGroup`. -/
@[expose, instance_reducible] noncomputable def ofIsAddRightGroup {S : Type*} [AddSemigroup S]
    (h : AddSemigroup.IsAddRightGroup S) : AddRightGroup S :=
  let bij (x : S) : Function.Bijective (x + ·) :=
    ⟨fun _ _ huv ↦ (h.2 x _).unique huv rfl, fun b ↦ (h.2 x b).exists⟩
  { addLdiv := fun x y ↦ (Equiv.ofBijective (x + ·) (bij x)).symm y
    add_addLdiv_cancel := fun x y ↦ (Equiv.ofBijective (x + ·) (bij x)).apply_symm_apply y
    addLdiv_add_cancel := fun x y ↦ (Equiv.ofBijective (x + ·) (bij x)).symm_apply_apply y
    nonempty' := h.1 }
end AddRightGroup

open scoped AddRightGroup

/-- Every additive semigroup homomorphism between additive right groups preserves `addLdiv`. -/
@[simp, grind =] theorem AddHom.map_addLdiv {S₁ S₂ :
    Type*} [AddSemigroup S₁] [AddRightGroup S₁] [AddSemigroup S₂] [AddRightGroup S₂]
    (f : S₁ →ₙ+ S₂) (x y : S₁) :
    f (AddRightGroup.addLdiv x y) = AddRightGroup.addLdiv (f x) (f y) :=
  AddRightGroup.add_left_cancel (x := f x) <| by
    rw [← map_add, AddRightGroup.add_addLdiv_cancel, AddRightGroup.add_addLdiv_cancel]
/-- Every additive isomorphism between additive right groups preserves `addLdiv`. -/
@[simp, grind =] theorem AddEquiv.map_addLdiv {S₁ S₂ :
    Type*} [AddSemigroup S₁] [AddRightGroup S₁] [AddSemigroup S₂] [AddRightGroup S₂]
    (f : S₁ ≃+ S₂) (x y : S₁) :
    f (AddRightGroup.addLdiv x y) = AddRightGroup.addLdiv (f x) (f y) :=
  AddHom.map_addLdiv (f : S₁ →ₙ+ S₂) x y
/-- Every `AddGroup` is canonically an `AddRightGroup` with `addLdiv a b = -a + b`. -/
instance (priority := 100) AddGroup.toAddRightGroup {G : Type*} [AddGroup G] : AddRightGroup G where
  addLdiv a b := -a + b
  add_addLdiv_cancel := add_neg_cancel_left
  addLdiv_add_cancel := neg_add_cancel_left
  nonempty' := ⟨0⟩
@[simp, grind =] theorem AddGroup.addLdiv_eq {G : Type*} [AddGroup G] (a b : G) :
    AddRightGroup.addLdiv a b = -a + b := rfl
/-- Every nonempty `AddRightZeroSemigroup α` is an `AddRightGroup` with `addLdiv _ b = b`. -/
instance AddRightZeroSemigroup.instAddRightGroup {α : Type*} [Nonempty α] :
    AddRightGroup (AddRightZeroSemigroup α) where
  addLdiv _ b := b; add_addLdiv_cancel _ _ := rfl; addLdiv_add_cancel _ _ := rfl
  nonempty' := inferInstance
@[simp, grind =] theorem AddRightZeroSemigroup.addLdiv_eq {α : Type*} [Nonempty α]
    (a b : AddRightZeroSemigroup α) : AddRightGroup.addLdiv a b = b := rfl
/-- Direct product of two `AddRightGroup`s with coordinatewise addition and `addLdiv`. -/
instance Prod.instAddRightGroup {S₁ S₂ :
    Type*} [AddSemigroup S₁] [AddRightGroup S₁] [AddSemigroup S₂] [AddRightGroup S₂] :
    AddRightGroup (S₁ × S₂) where
  addLdiv p q := (AddRightGroup.addLdiv p.1 q.1, AddRightGroup.addLdiv p.2 q.2)
  add_addLdiv_cancel _ _ :=
    Prod.ext (AddRightGroup.add_addLdiv_cancel _ _) (AddRightGroup.add_addLdiv_cancel _ _)
  addLdiv_add_cancel _ _ :=
    Prod.ext (AddRightGroup.addLdiv_add_cancel _ _) (AddRightGroup.addLdiv_add_cancel _ _)
  nonempty' := inferInstance
@[simp, grind =] theorem Prod.fst_addRightGroup_addLdiv {S₁ S₂ : Type*}
    [AddSemigroup S₁] [AddRightGroup S₁] [AddSemigroup S₂] [AddRightGroup S₂] (p q : S₁ × S₂) :
    (AddRightGroup.addLdiv p q).1 = AddRightGroup.addLdiv p.1 q.1 := rfl
@[simp, grind =] theorem Prod.snd_addRightGroup_addLdiv {S₁ S₂ : Type*}
    [AddSemigroup S₁] [AddRightGroup S₁] [AddSemigroup S₂] [AddRightGroup S₂] (p q : S₁ × S₂) :
    (AddRightGroup.addLdiv p q).2 = AddRightGroup.addLdiv p.2 q.2 := rfl
/-- `Multiplicative S` inherits a `RightGroup` structure from `[AddRightGroup S]`. -/
instance Multiplicative.instRightGroup {S : Type*} [AddSemigroup S] [AddRightGroup S] :
    RightGroup (Multiplicative S) where
  ldiv x y := Multiplicative.ofAdd (AddRightGroup.addLdiv x.toAdd y.toAdd)
  mul_ldiv_cancel x y := Multiplicative.toAdd.injective
    (AddRightGroup.add_addLdiv_cancel x.toAdd y.toAdd)
  ldiv_mul_cancel x y := Multiplicative.toAdd.injective
    (AddRightGroup.addLdiv_add_cancel x.toAdd y.toAdd)
  nonempty' := Nonempty.map Multiplicative.ofAdd (inferInstance : Nonempty S)
@[simp, grind =] theorem Multiplicative.toAdd_ldiv {S : Type*} [AddSemigroup S] [AddRightGroup S]
    (x y : Multiplicative S) :
    (LeftQuasigroup.ldiv x y).toAdd = AddRightGroup.addLdiv x.toAdd y.toAdd := rfl
/-- `Additive S` inherits an `AddRightGroup` structure from `[RightGroup S]`. -/
instance Additive.instAddRightGroup {S : Type*} [Semigroup S] [RightGroup S] :
    AddRightGroup (Additive S) where
  addLdiv x y := Additive.ofMul (LeftQuasigroup.ldiv x.toMul y.toMul)
  add_addLdiv_cancel x y := Additive.toMul.injective
    (LeftQuasigroup.mul_ldiv_cancel x.toMul y.toMul)
  addLdiv_add_cancel x y := Additive.toMul.injective
    (LeftQuasigroup.ldiv_mul_cancel x.toMul y.toMul)
  nonempty' := Nonempty.map Additive.ofMul (inferInstance : Nonempty S)
@[simp, grind =] theorem Additive.toMul_addLdiv {S : Type*} [Semigroup S] [RightGroup S] (x y :
    Additive S) :
    (AddRightGroup.addLdiv x y).toMul = LeftQuasigroup.ldiv x.toMul y.toMul := rfl

/-! ### 3. Canonical Projections, Subgroup $S e$, Congruences, and Automorphisms (`RightGroup`) -/

namespace RightGroup
/-- The set $E(S) = \{e \in S \mid e^2 = e\}$ of idempotents of a right group `S`. -/
@[expose] def idempotents (S : Type*) [Semigroup S] [RightGroup S] :
    Set S := {e | IsIdempotentElem e}
lemma idempotents_def (S : Type*) [Semigroup S] [RightGroup S] :
    idempotents S = {e | IsIdempotentElem e} := rfl
@[simp, grind =] theorem mem_idempotents_iff {S : Type*} [Semigroup S] [RightGroup S] {e : S} :
    e ∈ idempotents S ↔ IsIdempotentElem e := Iff.rfl

section IdemProj
variable {S : Type*} [Semigroup S] [RightGroup S]
/-- Every idempotent in a right group is a left identity. -/
theorem mul_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) (s : S) : e * s = s :=
  PaperLib.Semigroup.IsRightSimple.mul_of_isIdempotentElem (isRightSimple S) he s
/-- Every element of `RightGroup.idempotents S` is a left identity of `S`. -/
theorem mul_of_mem_idempotents {e : S} (he : e ∈ idempotents S) (s : S) : e * s = s :=
  mul_of_isIdempotentElem he s
/-- Absorbing middle idempotent identity `(a * e) * b = a * b` for `IsIdempotentElem e`. -/
theorem mul_assoc_idempotent {e : S} (he : IsIdempotentElem e) (a b : S) :
    (a * e) * b = a * b := by rw [mul_assoc, mul_of_isIdempotentElem he]
/-- Canonical idempotent projection $\sigma(s) = s \backslash s$ of a right group. -/
@[expose] def idemProj (s : S) : S := LeftQuasigroup.ldiv s s
lemma idemProj_def (s : S) : idemProj s = LeftQuasigroup.ldiv s s := rfl
@[simp, grind =] theorem mul_idemProj (s : S) : s * idemProj s = s :=
  LeftQuasigroup.mul_ldiv_cancel s s
/-- `idemProj s` is idempotent for every `s : S`. -/
theorem isIdempotentElem_idemProj (s : S) : IsIdempotentElem (idemProj s) :=
  LeftQuasigroup.mul_left_cancel (x := s) (by rw [← mul_assoc, mul_idemProj, mul_idemProj])
theorem idemProj_mem_idempotents (s : S) : idemProj s ∈ idempotents S :=
  isIdempotentElem_idemProj s
/-- `idemProj` fixes every idempotent element. -/
theorem idemProj_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) : idemProj e = e :=
  LeftQuasigroup.ldiv_eq_iff.mpr he.eq
/-- `idemProj` fixes every element of `idempotents S`. -/
theorem idemProj_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : idemProj e = e :=
  idemProj_of_isIdempotentElem he
@[simp, grind =] theorem idemProj_idemProj (s : S) : idemProj (idemProj s) = idemProj s :=
  idemProj_of_isIdempotentElem (isIdempotentElem_idemProj s)
@[simp, grind =] theorem idemProj_mul (s t : S) : idemProj (s * t) = idemProj t :=
  LeftQuasigroup.ldiv_eq_iff.mpr (by rw [mul_assoc, mul_idemProj])
end IdemProj

section GlobalIdempotents
/-- The idempotent set `RightGroup.idempotents S` of a right group is nonempty. -/
theorem idempotents_nonempty (S : Type*) [Semigroup S] [RightGroup S] : (idempotents S).Nonempty :=
  let ⟨s⟩ := (inferInstance : Nonempty S); ⟨idemProj s, idemProj_mem_idempotents s⟩
/-- `Nonempty` instance on `↥(RightGroup.idempotents S)`. -/
instance instNonemptyIdempotents (S : Type*) [Semigroup S] [RightGroup S] :
    Nonempty (idempotents S) :=
  (idempotents_nonempty S).to_subtype
/-- `idemProj` packaged as an idempotent semigroup endomorphism `S →ₙ* S`. -/
@[expose] def idemProjHom (S : Type*) [Semigroup S] [RightGroup S] : S →ₙ* S where
  toFun := idemProj
  map_mul' s t := by rw [idemProj_mul, mul_of_isIdempotentElem (isIdempotentElem_idemProj s)]
lemma idemProjHom_def (S : Type*) [Semigroup S] [RightGroup S] : (idemProjHom S :
    S → S) = idemProj := rfl
@[simp, grind =] theorem idemProjHom_apply {S : Type*} [Semigroup S] [RightGroup S] (s : S) :
    idemProjHom S s = idemProj s := rfl
@[simp] theorem range_idemProj (S : Type*) [Semigroup S] [RightGroup S] :
    Set.range (idemProj (S := S)) = idempotents S :=
  Set.ext fun _ ↦ ⟨fun ⟨s, hs⟩ ↦ hs ▸ idemProj_mem_idempotents s,
    fun he ↦ ⟨_, idemProj_of_mem_idempotents he⟩⟩
/-- The idempotents of `S` form a subsemigroup `idempotentsSubsemigroup S ≤ S`. -/
@[expose] def idempotentsSubsemigroup (S : Type*) [Semigroup S] [RightGroup S] :
    Subsemigroup S where
  carrier := idempotents S
  mul_mem' {a b} ha hb := by rw [mem_idempotents_iff, mul_of_mem_idempotents ha]; exact hb
lemma idempotentsSubsemigroup_def (S : Type*) [Semigroup S] [RightGroup S] :
    (idempotentsSubsemigroup S : Set S) = idempotents S := rfl
@[simp, grind =] theorem coe_idempotentsSubsemigroup (S : Type*) [Semigroup S] [RightGroup S] :
    (idempotentsSubsemigroup S : Set S) = idempotents S := rfl
@[simp, grind =] theorem mem_idempotentsSubsemigroup_iff {S :
    Type*} [Semigroup S] [RightGroup S] {e : S} :
    e ∈ idempotentsSubsemigroup S ↔ IsIdempotentElem e := Iff.rfl
@[simp, grind =] theorem idempotentsSubsemigroup_mul {S : Type*} [Semigroup S] [RightGroup S]
    (x y : idempotentsSubsemigroup S) : x * y = y := Subtype.ext (mul_of_mem_idempotents x.2 y.1)
/-- `idempotentsSubsemigroup S` is a right zero semigroup. -/
theorem isRightZeroSemigroup_idempotentsSubsemigroup (S : Type*) [Semigroup S] [RightGroup S] :
    Semigroup.IsRightZeroSemigroup (idempotentsSubsemigroup S) :=
  Semigroup.isRightZeroSemigroup_iff.mpr idempotentsSubsemigroup_mul
/-- `idempotentsSubsemigroup S` is itself a `RightGroup` with `ldiv _ y = y`. -/
instance instRightGroupIdempotentsSubsemigroup (S : Type*) [Semigroup S] [RightGroup S] :
    RightGroup (idempotentsSubsemigroup S) where
  ldiv _ y := y
  mul_ldiv_cancel := idempotentsSubsemigroup_mul
  ldiv_mul_cancel := idempotentsSubsemigroup_mul
  nonempty' := let ⟨e, he⟩ := idempotents_nonempty S; ⟨⟨e, he⟩⟩
@[simp, grind =] theorem idempotentsSubsemigroup_ldiv {S : Type*} [Semigroup S] [RightGroup S]
    (x y : idempotentsSubsemigroup S) : LeftQuasigroup.ldiv x y = y := rfl
/-- A right group `S` admits a `Group` structure extending its `Semigroup` iff `idempotents S` is
a subsingleton. -/
theorem isGroup_iff_subsingleton_idempotents (S : Type*) [Semigroup S] [RightGroup S] :
    (∃ inst : Group S, inst.toSemigroup = (inferInstance : Semigroup S)) ↔
      Subsingleton (idempotents S) := by
  refine ⟨fun ⟨inst, hsem⟩ ↦ ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩, fun hsub ↦ ?_⟩
  · let u : S := @One.one S inst.toOne
    have hmul : inst.toMul = (inferInstance : Semigroup S).toMul :=
      congrArg (@Semigroup.toMul S) hsem
    have hmul_one : ∀ x : S, x * u = x := fun x ↦ by
      have h1 : @HMul.hMul S S S (@instHMul S inst.toMul) x u = x := @mul_one S inst.toMulOneClass x
      rwa [hmul] at h1
    exact (hmul_one e₁).symm.trans ((mul_of_isIdempotentElem he₁ u).trans
      ((mul_of_isIdempotentElem he₂ u).symm.trans (hmul_one e₂)))
  · obtain ⟨e, he⟩ := idempotents_nonempty S
    have heq : ∀ {f : S}, IsIdempotentElem f → f = e := fun hf ↦
      congrArg Subtype.val (hsub.elim ⟨_, hf⟩ ⟨e, he⟩)
    refine ⟨{ toSemigroup := inferInstance, one := e,
              inv := fun s ↦ LeftQuasigroup.ldiv s e,
              one_mul := mul_of_isIdempotentElem he,
              mul_one := fun s ↦ show s * e = s by
                rw [← heq (isIdempotentElem_idemProj s), mul_idemProj],
              inv_mul_cancel := fun s ↦ show LeftQuasigroup.ldiv s e * s = e from heq (by
                rw [IsIdempotentElem, mul_assoc, ← mul_assoc s, LeftQuasigroup.mul_ldiv_cancel,
                  mul_of_isIdempotentElem he]) }, rfl⟩
end GlobalIdempotents

section GroupPartAndDecomposition
variable {S : Type*} [Semigroup S] [RightGroup S]
/-- Groupal projection $\sigma_e(s) = s \cdot e$ onto $S e$. -/
@[expose] def groupProj (e s : S) : S := s * e
lemma groupProj_def (e s : S) : groupProj e s = s * e := rfl
@[simp, grind =] theorem groupProj_apply (e s : S) : groupProj e s = s * e := rfl
/-- For idempotent `e`, `(s * t) * e = (s * e) * (t * e)`. -/
theorem groupProj_mul {e : S} (he : IsIdempotentElem e) (s t : S) :
    groupProj e (s * t) = groupProj e s * groupProj e t :=
  (mul_assoc s t e).trans (mul_assoc_idempotent he s (t * e)).symm
/-- For idempotent `e`, `groupProj e` is idempotent under composition. -/
theorem groupProj_idem {e : S} (he : IsIdempotentElem e) (s : S) :
    groupProj e (groupProj e s) = groupProj e s := by simp only [groupProj_apply, mul_assoc, he.eq]
/-- `groupProj e` maps every idempotent `f` to `e`. -/
theorem groupProj_of_isIdempotentElem {e f : S} (hf : IsIdempotentElem f) :
    groupProj e f = e := mul_of_isIdempotentElem hf e
/-- `groupProj e` packaged as an idempotent semigroup endomorphism `S →ₙ* S`. -/
@[expose] def groupProjHom {e : S} (he : IsIdempotentElem e) : S →ₙ* S where
  toFun := groupProj e; map_mul' := groupProj_mul he
lemma groupProjHom_def {e : S} (he : IsIdempotentElem e) :
    (groupProjHom he : S → S) = groupProj e := rfl
@[simp, grind =] theorem groupProjHom_apply {e : S} (he : IsIdempotentElem e) (s : S) :
    groupProjHom he s = s * e := rfl
/-- The groupal subset $S e = \{x \in S \mid \exists s \in S,\; s \cdot e = x\}$. -/
@[expose] def groupPart (e : S) : Set S := {x | ∃ s : S, s * e = x}
lemma groupPart_def (e : S) : groupPart e = {x | ∃ s : S, s * e = x} := rfl
/-- For idempotent `e`, `x ∈ groupPart e` holds iff `x * e = x`. -/
theorem mem_groupPart_iff {e : S} (he : IsIdempotentElem e) {x : S} :
    x ∈ groupPart e ↔ x * e = x :=
  ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, mul_assoc, he.eq], fun hx ↦ ⟨x, hx⟩⟩
@[simp] theorem groupProj_mem_groupPart (e s : S) : s * e ∈ groupPart e := ⟨s, rfl⟩
/-- An idempotent `e` belongs to `groupPart e`. -/
theorem self_mem_groupPart {e : S} (he : IsIdempotentElem e) : e ∈ groupPart e := ⟨e, he.eq⟩
/-- `groupPart e` is closed under multiplication for every `e : S`. -/
theorem mul_mem_groupPart {e x y : S} (hx : x ∈ groupPart e) (hy : y ∈ groupPart e) :
    x * y ∈ groupPart e := by
  rcases hx with ⟨_, rfl⟩; rcases hy with ⟨t, rfl⟩; exact ⟨_ * t, mul_assoc _ t e⟩
@[simp] theorem range_groupProj (e : S) : Set.range (groupProj e) = groupPart e := rfl
/-- `groupPart e` packaged as a `Subsemigroup S`. -/
@[expose] def groupPartSubsemigroup (e : S) : Subsemigroup S where
  carrier := groupPart e; mul_mem' := mul_mem_groupPart
lemma groupPartSubsemigroup_def (e : S) : (groupPartSubsemigroup e : Set S) = groupPart e := rfl
@[simp, grind =] theorem coe_groupPartSubsemigroup (e : S) :
    (groupPartSubsemigroup e : Set S) = groupPart e := rfl
@[simp, grind =] theorem mem_groupPartSubsemigroup_iff {e x : S} :
    x ∈ groupPartSubsemigroup e ↔ x ∈ groupPart e := Iff.rfl
/-- `Semigroup` structure on `↥(groupPart e)`. -/
instance instSemigroupGroupPart (e : S) : Semigroup (groupPart e) where
  mul x y := ⟨x.1 * y.1, mul_mem_groupPart x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
@[simp, grind =] theorem coe_groupPart_mul {e : S} (x y : groupPart e) :
    ((x * y : groupPart e) : S) = x.1 * y.1 := rfl
/-- Groupal inverse $s^{(-e)} = s \backslash e$ relative to `e : S`. -/
@[expose] def groupInv (e s : S) : S := LeftQuasigroup.ldiv s e
lemma groupInv_def (e s : S) : groupInv e s = LeftQuasigroup.ldiv s e := rfl
@[simp, grind =] theorem mul_groupInv (e s : S) : s * groupInv e s = e :=
  LeftQuasigroup.mul_ldiv_cancel s e
/-- Right inverse identity `(s * e) * groupInv e s = e` for idempotent `e`. -/
theorem groupProj_mul_groupInv {e : S} (he : IsIdempotentElem e) (s : S) :
    (s * e) * groupInv e s = e := by rw [mul_assoc_idempotent he, mul_groupInv]
/-- `groupInv e s * s` is idempotent when `e` is idempotent. -/
theorem isIdempotentElem_groupInv_mul_self {e : S} (he : IsIdempotentElem e) (s : S) :
    IsIdempotentElem (groupInv e s * s) := by
  rw [IsIdempotentElem, mul_assoc, ← mul_assoc s, mul_groupInv, mul_of_isIdempotentElem he]
/-- Left cancellation law `groupInv e s * (s * t) = t` for idempotent `e`. -/
theorem groupInv_mul_cancel_left {e : S} (he : IsIdempotentElem e) (s t : S) :
    groupInv e s * (s * t) = t := by
  rw [← mul_assoc, mul_of_isIdempotentElem (isIdempotentElem_groupInv_mul_self he s)]
/-- Left inverse identity `groupInv e s * (s * e) = e` for idempotent `e`. -/
theorem groupInv_mul_groupProj {e : S} (he : IsIdempotentElem e) (s : S) :
    groupInv e s * (s * e) = e := groupInv_mul_cancel_left he s e
/-- Fundamental left-division identity $a^{(-e)} \cdot b = a \backslash b$ for idempotent `e`. -/
theorem groupInv_mul_eq_ldiv {e : S} (he : IsIdempotentElem e) (a b : S) :
    groupInv e a * b = LeftQuasigroup.ldiv a b := by
  conv_lhs => rw [← LeftQuasigroup.mul_ldiv_cancel a b]
  exact groupInv_mul_cancel_left he a (LeftQuasigroup.ldiv a b)
/-- `groupInv e s` is fixed under right multiplication by `e`. -/
theorem groupInv_mul_idempotent {e : S} (he : IsIdempotentElem e) (s : S) :
    groupInv e s * e = groupInv e s := groupInv_mul_eq_ldiv he s e
/-- `groupInv e s` lies in `groupPart e` for idempotent `e`. -/
theorem groupInv_mem_groupPart {e : S} (he : IsIdempotentElem e) (s : S) :
    groupInv e s ∈ groupPart e := ⟨groupInv e s, groupInv_mul_idempotent he s⟩
/-- `groupInv e` absorbs right multiplication by `e`: `groupInv e (s * e) = groupInv e s`. -/
theorem groupInv_groupProj {e : S} (he : IsIdempotentElem e) (s : S) :
    groupInv e (s * e) = groupInv e s :=
  LeftQuasigroup.ldiv_eq_iff.mpr (groupProj_mul_groupInv he s)
/-- Anti-multiplicativity `groupInv e (s * t) = groupInv e t * groupInv e s` for idempotent `e`. -/
theorem groupInv_mul {e : S} (he : IsIdempotentElem e) (s t : S) :
    groupInv e (s * t) = groupInv e t * groupInv e s :=
  LeftQuasigroup.ldiv_eq_iff.mpr <| by
    rw [mul_assoc, ← mul_assoc t, mul_groupInv, mul_of_isIdempotentElem he, mul_groupInv]
/-- Explicit `Group` structure on `↥(groupPart e)` for an idempotent `e : S`, with identity `e`
and inverse `groupInv e`. -/
@[expose, instance_reducible] def groupPartGroup {e : S} (he : IsIdempotentElem e) :
    Group (groupPart e) where
  toSemigroup := instSemigroupGroupPart e
  one := ⟨e, self_mem_groupPart he⟩
  inv x := ⟨groupInv e x.1, groupInv_mem_groupPart he x.1⟩
  one_mul x := Subtype.ext (mul_of_isIdempotentElem he x.1)
  mul_one x := Subtype.ext ((mem_groupPart_iff he).mp x.2)
  inv_mul_cancel x := Subtype.ext
    ((congrArg (groupInv e x.1 * ·) ((mem_groupPart_iff he).mp x.2).symm).trans
      (groupInv_mul_groupProj he x.1))
/-- Typeclass `Group` instance on `↥(groupPart e)` given `[Fact (IsIdempotentElem e)]`. -/
instance instGroupGroupPart (e : S) [Fact (IsIdempotentElem e)] : Group (groupPart e) :=
  groupPartGroup Fact.out
theorem coe_groupPart_one (e : S) [Fact (IsIdempotentElem e)] : ((1 : groupPart e) : S) = e := rfl
@[simp, grind =] theorem coe_groupPart_inv {e : S} [Fact (IsIdempotentElem e)] (x : groupPart e) :
    ((x⁻¹ : groupPart e) : S) = groupInv e x.1 := rfl
/-- Canonical factorization `(s * e) * idemProj s = s` in a right group. -/
theorem groupProj_mul_idemProj {e : S} (he : IsIdempotentElem e) (s : S) :
    (s * e) * idemProj s = s := by rw [mul_assoc_idempotent he, mul_idemProj]
/-- Uniqueness of the canonical factorization `s = g * f` with `g ∈ groupPart e` and
`f ∈ idempotents S`. -/
theorem eq_groupProj_and_eq_idemProj_of_mul_eq {e : S} (he : IsIdempotentElem e) {s g f : S}
    (hg : g ∈ groupPart e) (hf : f ∈ idempotents S) (h : g * f = s) :
    g = s * e ∧ f = idemProj s :=
  ⟨by rw [← h, mul_assoc, mul_of_mem_idempotents hf, (mem_groupPart_iff he).mp hg],
   by rw [← h, idemProj_mul, idemProj_of_mem_idempotents hf]⟩
/-- Canonical semigroup isomorphism $S \simeq^* (S e) \times E(S)$ sending
$s \mapsto (s \cdot e, \sigma(s))$ with inverse $(g, f) \mapsto g \cdot f$. -/
@[expose] def mulEquivProd {e : S} (he : IsIdempotentElem e) :
    S ≃* groupPart e × idempotentsSubsemigroup S where
  toFun s := (⟨s * e, groupProj_mem_groupPart e s⟩, ⟨idemProj s, idemProj_mem_idempotents s⟩)
  invFun p := p.1.1 * p.2.1
  left_inv := groupProj_mul_idemProj he
  right_inv p := by
    rcases eq_groupProj_and_eq_idemProj_of_mul_eq he p.1.2 p.2.2 rfl with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
  map_mul' s t := Prod.ext (Subtype.ext (groupProj_mul he s t))
    (Subtype.ext (map_mul (idemProjHom S) s t))
@[simp, grind =] theorem mulEquivProd_apply_fst_coe {e : S} (he : IsIdempotentElem e) (s : S) :
    (((mulEquivProd he s).1 : groupPart e) : S) = s * e := rfl
@[simp, grind =] theorem mulEquivProd_apply_snd_coe {e : S} (he : IsIdempotentElem e) (s : S) :
    (((mulEquivProd he s).2 : idempotentsSubsemigroup S) : S) = idemProj s := rfl
@[simp, grind =] theorem mulEquivProd_symm_apply {e : S} (he : IsIdempotentElem e)
    (p : groupPart e × idempotentsSubsemigroup S) :
    (mulEquivProd he).symm p = p.1.1 * p.2.1 := rfl
end GroupPartAndDecomposition

/-- Concrete non-commutativity witness on
`Multiplicative (ZMod 2) × Semigroup.RightZeroSemigroup Bool`: the reversed product
`idemProj s * groupProj e s` need not equal `s`. -/
theorem exists_idemProj_mul_groupProj_ne_self :
    ∃ e s : Multiplicative (ZMod 2) × Semigroup.RightZeroSemigroup Bool,
      IsIdempotentElem e ∧ idemProj s * groupProj e s ≠ s :=
  ⟨(1, ⟨false⟩), (1, ⟨true⟩), Prod.ext (mul_one 1) rfl, fun h ↦
    Bool.false_ne_true
      (congrArg (fun p : Multiplicative (ZMod 2) × Semigroup.RightZeroSemigroup Bool ↦ p.2.val) h)⟩

/-- Canonical basepoint-independent group congruence on a right group `S`:
`groupCon S a b ↔ ∀ f ∈ idempotents S, a * f = b * f`. -/
@[expose] def groupCon (S : Type*) [Semigroup S] [RightGroup S] : Con S where
  r a b := ∀ f ∈ idempotents S, a * f = b * f
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h f hf ↦ (h f hf).symm,
    fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩
  mul' {a₁ b₁ _ _} h₁ h₂ f hf := by
    rw [mul_assoc, ← mul_assoc_idempotent hf a₁, h₁ f hf, h₂ f hf,
      mul_assoc_idempotent hf b₁, ← mul_assoc]
lemma groupCon_def (S : Type*) [Semigroup S] [RightGroup S] (a b : S) :
    groupCon S a b = (∀ f ∈ idempotents S, a * f = b * f) := rfl
@[grind =] theorem groupCon_iff {S : Type*} [Semigroup S] [RightGroup S] {a b : S} :
    groupCon S a b ↔ ∀ f ∈ idempotents S, a * f = b * f := Iff.rfl

section CongruenceAPI
variable {S : Type*} [Semigroup S] [RightGroup S]
/-- Relative to any idempotent `e`, `groupCon S a b` holds iff `a * e = b * e`. -/
theorem groupCon_iff_of_idempotent {e : S} (he : IsIdempotentElem e) {a b : S} :
    groupCon S a b ↔ a * e = b * e :=
  ⟨fun h ↦ h e he, fun h f _ ↦ by rw [← mul_assoc_idempotent he a, h, mul_assoc_idempotent he]⟩
/-- Compatibility of `groupCon S` with left division `LeftQuasigroup.ldiv`. -/
theorem groupCon_ldiv {a₁ b₁ a₂ b₂ : S} (h₁ : groupCon S a₁ b₁) (h₂ : groupCon S a₂ b₂) :
    groupCon S (LeftQuasigroup.ldiv a₁ a₂) (LeftQuasigroup.ldiv b₁ b₂) := by
  obtain ⟨e, he⟩ := idempotents_nonempty S; rw [mem_idempotents_iff] at he
  rw [groupCon_iff_of_idempotent he] at h₁ h₂ ⊢
  change groupProjHom he (LeftQuasigroup.ldiv a₁ a₂) = groupProjHom he (LeftQuasigroup.ldiv b₁ b₂)
  rw [MulHom.map_ldiv, MulHom.map_ldiv]; simp only [groupProjHom_apply, h₁, h₂]
/-- Each `groupCon S`-class `{b | groupCon S a b}` equals the right orbit `a * idempotents S`. -/
theorem groupCon_setOf_eq_image_idempotents (a : S) :
    {b : S | groupCon S a b} = (a * ·) '' idempotents S := by
  obtain ⟨e, he⟩ := idempotents_nonempty S; rw [mem_idempotents_iff] at he
  ext b; rw [Set.mem_ofPred_eq, groupCon_iff_of_idempotent he]
  refine ⟨fun h ↦ ⟨idemProj b, idemProj_mem_idempotents b, ?_⟩, ?_⟩
  · dsimp only; rw [← mul_assoc_idempotent he a, h, groupProj_mul_idemProj he]
  · rintro ⟨f, hf, rfl⟩; rw [mul_assoc, mul_of_mem_idempotents hf]
end CongruenceAPI

/-- Canonical `Group` structure on `(groupCon S).Quotient`. -/
noncomputable instance instGroupQuotientGroupCon (S : Type*) [Semigroup S] [RightGroup S] :
    Group (groupCon S).Quotient where
  toSemigroup := inferInstance
  one := Con.toQuotient (idempotents_nonempty S).some
  inv q := Con.liftOn q (fun s ↦ Con.toQuotient (groupInv (idempotents_nonempty S).some s))
    fun a b hab ↦ by
      have he : IsIdempotentElem (idempotents_nonempty S).some := (idempotents_nonempty S).some_mem
      have hab' := (groupCon_iff_of_idempotent he).mp hab
      exact congrArg Con.toQuotient
        ((groupInv_groupProj he a).symm.trans (by rw [hab', groupInv_groupProj he b]))
  one_mul q := Con.induction_on q fun s ↦
    congrArg Con.toQuotient (mul_of_isIdempotentElem (idempotents_nonempty S).some_mem s)
  mul_one q := Con.induction_on q fun s ↦ by
    have he : IsIdempotentElem (idempotents_nonempty S).some := (idempotents_nonempty S).some_mem
    exact (Con.eq _).mpr ((groupCon_iff_of_idempotent he).mpr (by rw [mul_assoc, he.eq]))
  inv_mul_cancel q := Con.induction_on q fun s ↦ by
    have he : IsIdempotentElem (idempotents_nonempty S).some := (idempotents_nonempty S).some_mem
    exact (Con.eq _).mpr ((groupCon_iff_of_idempotent he).mpr
      (by rw [mul_assoc, groupInv_mul_groupProj he, he.eq]))

section QuotientAndAutomorphism
variable {S : Type*} [Semigroup S] [RightGroup S]
/-- Every idempotent of `S` maps to `1` in `(groupCon S).Quotient`. -/
@[simp] theorem coe_idempotent_eq_one {e : S} (he : IsIdempotentElem e) :
    (e : (groupCon S).Quotient) = 1 := by
  have he₀ : IsIdempotentElem (idempotents_nonempty S).some := (idempotents_nonempty S).some_mem
  exact (Con.eq _).mpr ((groupCon_iff_of_idempotent he₀).mpr
    (by rw [mul_of_isIdempotentElem he, he₀.eq]))
/-- Canonical group isomorphism $S e \simeq^* S / {\sim}$ for any idempotent `e : S`. -/
@[expose] def groupPartMulEquivQuotient {e : S} (he : IsIdempotentElem e) :
    groupPart e ≃* (groupCon S).Quotient where
  toFun x := Con.toQuotient x.1
  invFun q := Con.liftOn q (fun s ↦ ⟨s * e, groupProj_mem_groupPart e s⟩)
    fun _ _ hab ↦ Subtype.ext ((groupCon_iff_of_idempotent he).mp hab)
  left_inv x := Subtype.ext ((mem_groupPart_iff he).mp x.2)
  right_inv q := Con.induction_on q fun s ↦
    (Con.eq _).mpr ((groupCon_iff_of_idempotent he).mpr
      (show (s * e) * e = s * e by rw [mul_assoc, he.eq]))
  map_mul' _ _ := rfl
@[simp, grind =] theorem groupPartMulEquivQuotient_apply {e : S} (he : IsIdempotentElem e)
    (x : groupPart e) : groupPartMulEquivQuotient he x = (x.1 : (groupCon S).Quotient) := rfl
@[simp, grind =] theorem groupPartMulEquivQuotient_symm_coe {e : S} (he : IsIdempotentElem e)
    (s : S) : ((groupPartMulEquivQuotient he).symm (s : (groupCon S).Quotient) : S) = s * e := rfl

/-- Canonical automorphism group decomposition
$\mathrm{Aut}_{\mathrm{SGrp}}(S) \simeq^* \mathrm{Aut}_{\mathrm{Grp}}(S e) \times
\mathrm{Sym}_{E(S)}$ sending $\alpha \mapsto (\alpha(\cdot) e, \alpha|_{E(S)})$ with inverse
$(\beta, \pi) \mapsto (s \mapsto \beta(s e) \cdot \pi(\sigma(s)))$. -/
@[expose] def autMulEquiv {e : S} (he : IsIdempotentElem e) :
    MulAut S ≃* MulAut (groupPart e) × Equiv.Perm (idempotents S) where
  toFun α :=
    ({ toFun := fun x ↦ ⟨α x.1 * e, groupProj_mem_groupPart e (α x.1)⟩
       invFun := fun x ↦ ⟨α.symm x.1 * e, groupProj_mem_groupPart e (α.symm x.1)⟩
       left_inv := fun x ↦ Subtype.ext <| by
         dsimp only
         rw [map_mul, mul_assoc, mul_of_isIdempotentElem (he.map α.symm), α.symm_apply_apply,
           (mem_groupPart_iff he).mp x.2]
       right_inv := fun x ↦ Subtype.ext <| by
         dsimp only
         rw [map_mul, mul_assoc, mul_of_isIdempotentElem (he.map α), α.apply_symm_apply,
           (mem_groupPart_iff he).mp x.2]
       map_mul' := fun x y ↦ Subtype.ext <| by
         change α (x.1 * y.1) * e = (α x.1 * e) * (α y.1 * e)
         rw [map_mul, ← groupProj_apply, groupProj_mul he]; rfl },
     { toFun := fun f ↦ ⟨α f.1, f.2.map α⟩
       invFun := fun f ↦ ⟨α.symm f.1, f.2.map α.symm⟩
       left_inv := fun f ↦ Subtype.ext (α.symm_apply_apply f.1)
       right_inv := fun f ↦ Subtype.ext (α.apply_symm_apply f.1) })
  invFun p :=
    { toFun := fun s ↦ (p.1 ⟨s * e, groupProj_mem_groupPart e s⟩).1 *
        (p.2 ⟨idemProj s, idemProj_mem_idempotents s⟩).1
      invFun := fun s ↦ (p.1.symm ⟨s * e, groupProj_mem_groupPart e s⟩).1 *
        (p.2.symm ⟨idemProj s, idemProj_mem_idempotents s⟩).1
      left_inv := fun s ↦ by
        have h := eq_groupProj_and_eq_idemProj_of_mul_eq he
          (p.1 ⟨s * e, groupProj_mem_groupPart e s⟩).2
          (p.2 ⟨idemProj s, idemProj_mem_idempotents s⟩).2 rfl
        have h1 : (⟨_, groupProj_mem_groupPart e _⟩ : groupPart e) =
            p.1 ⟨s * e, groupProj_mem_groupPart e s⟩ := Subtype.ext h.1.symm
        have h2 : (⟨_, idemProj_mem_idempotents _⟩ : idempotents S) =
            p.2 ⟨idemProj s, idemProj_mem_idempotents s⟩ := Subtype.ext h.2.symm
        change (p.1.symm ⟨_, _⟩).1 * (p.2.symm ⟨_, _⟩).1 = s
        rw [h1, h2, p.1.symm_apply_apply, p.2.symm_apply_apply]; exact groupProj_mul_idemProj he s
      right_inv := fun s ↦ by
        have h := eq_groupProj_and_eq_idemProj_of_mul_eq he
          (p.1.symm ⟨s * e, groupProj_mem_groupPart e s⟩).2
          (p.2.symm ⟨idemProj s, idemProj_mem_idempotents s⟩).2 rfl
        have h1 : (⟨_, groupProj_mem_groupPart e _⟩ : groupPart e) =
            p.1.symm ⟨s * e, groupProj_mem_groupPart e s⟩ := Subtype.ext h.1.symm
        have h2 : (⟨_, idemProj_mem_idempotents _⟩ : idempotents S) =
            p.2.symm ⟨idemProj s, idemProj_mem_idempotents s⟩ := Subtype.ext h.2.symm
        change (p.1 ⟨_, _⟩).1 * (p.2 ⟨_, _⟩).1 = s
        rw [h1, h2, p.1.apply_symm_apply, p.2.apply_symm_apply]; exact groupProj_mul_idemProj he s
      map_mul' := fun s t ↦ by
        have hgt : (⟨(s * t) * e, groupProj_mem_groupPart e (s * t)⟩ : groupPart e) =
            ⟨s * e, groupProj_mem_groupPart e s⟩ * ⟨t * e, groupProj_mem_groupPart e t⟩ :=
          Subtype.ext (groupProj_mul he s t)
        have hit : (⟨idemProj (s * t), idemProj_mem_idempotents (s * t)⟩ : idempotents S) =
            ⟨idemProj t, idemProj_mem_idempotents t⟩ := Subtype.ext (idemProj_mul s t)
        have hf : IsIdempotentElem (p.2 ⟨idemProj s, idemProj_mem_idempotents s⟩).1 := (p.2 _).2
        change (p.1 ⟨(s * t) * e, _⟩).1 * (p.2 ⟨idemProj (s * t), _⟩).1 =
          ((p.1 ⟨s * e, _⟩).1 * (p.2 ⟨idemProj s, _⟩).1) *
            ((p.1 ⟨t * e, _⟩).1 * (p.2 ⟨idemProj t, _⟩).1)
        rw [hgt, p.1.map_mul, coe_groupPart_mul, hit, mul_assoc, mul_assoc,
          ← mul_assoc (p.2 ⟨idemProj s, _⟩).1, mul_of_isIdempotentElem hf] }
  left_inv α := MulEquiv.ext fun s ↦ by
    change (α (s * e) * e) * α (idemProj s) = α s
    rw [mul_assoc_idempotent he, ← map_mul, groupProj_mul_idemProj he]
  right_inv p := by
    refine Prod.ext (MulEquiv.ext fun x ↦ Subtype.ext ?_) (Equiv.ext fun f ↦ Subtype.ext ?_)
    · have h := eq_groupProj_and_eq_idemProj_of_mul_eq he
        (p.1 ⟨x.1 * e, groupProj_mem_groupPart e x.1⟩).2
        (p.2 ⟨idemProj x.1, idemProj_mem_idempotents x.1⟩).2 rfl
      have hx : (⟨x.1 * e, groupProj_mem_groupPart e x.1⟩ : groupPart e) = x :=
        Subtype.ext ((mem_groupPart_iff he).mp x.2)
      exact h.1.symm.trans (congrArg (fun z ↦ (p.1 z).1) hx)
    · let e₀ : groupPart e := ⟨e, self_mem_groupPart he⟩
      have he₀ : e₀ * e₀ = e₀ := Subtype.ext he.eq
      have hu : IsIdempotentElem (p.1 e₀).1 := by
        change (p.1 e₀ * p.1 e₀ : groupPart e).1 = (p.1 e₀).1; rw [← p.1.map_mul, he₀]
      have hpe : p.1 e₀ = e₀ := Subtype.ext
        (((mem_groupPart_iff he).mp (p.1 e₀).2).symm.trans (mul_of_isIdempotentElem hu e))
      have hfe : (⟨f.1 * e, groupProj_mem_groupPart e f.1⟩ : groupPart e) = e₀ :=
        Subtype.ext (mul_of_mem_idempotents f.2 e)
      have hfi : (⟨idemProj f.1, idemProj_mem_idempotents f.1⟩ : idempotents S) = f :=
        Subtype.ext (idemProj_of_mem_idempotents f.2)
      change (p.1 ⟨f.1 * e, _⟩).1 * (p.2 ⟨idemProj f.1, _⟩).1 = (p.2 f).1
      rw [hfe, hpe, hfi, mul_of_isIdempotentElem he]
  map_mul' α β := Prod.ext (MulEquiv.ext fun x ↦ Subtype.ext <| by
    change α (β x.1) * e = α (β x.1 * e) * e
    rw [map_mul, mul_assoc, mul_of_isIdempotentElem (he.map α)]) (Equiv.ext fun _ ↦ rfl)
@[simp, grind =] theorem autMulEquiv_apply_fst_apply_coe {e : S} (he : IsIdempotentElem e)
    (α : MulAut S) (x : groupPart e) :
    (((autMulEquiv he α).1 x : groupPart e) : S) = α x.1 * e := rfl
@[simp, grind =] theorem autMulEquiv_apply_snd_apply_coe {e : S} (he : IsIdempotentElem e)
    (α : MulAut S) (f : idempotents S) :
    (((autMulEquiv he α).2 f : idempotents S) : S) = α f.1 := rfl
@[simp, grind =] theorem autMulEquiv_symm_apply_apply {e : S} (he : IsIdempotentElem e)
    (p : MulAut (groupPart e) × Equiv.Perm (idempotents S)) (s : S) :
    (autMulEquiv he).symm p s =
      (p.1 ⟨s * e, groupProj_mem_groupPart e s⟩ : S) *
        (p.2 ⟨idemProj s, idemProj_mem_idempotents s⟩ : S) := rfl
end QuotientAndAutomorphism
end RightGroup

/-! ### 4. Canonical Projections, Subgroup $S + e$, Congruences, and Automorphisms
(`AddRightGroup`) -/

namespace AddRightGroup
/-- The set $E_{+}(S) = \{e \in S \mid e + e = e\}$ of additive idempotents of `S`. -/
@[expose] def idempotents (S : Type*) [AddSemigroup S] : Set S := {e | IsAddIdempotentElem e}
lemma idempotents_def (S : Type*) [AddSemigroup S] :
    idempotents S = {e | IsAddIdempotentElem e} := rfl
@[simp, grind =] theorem mem_idempotents_iff {S : Type*} [AddSemigroup S] {e : S} :
    e ∈ idempotents S ↔ IsAddIdempotentElem e := Iff.rfl

section IdemProj
variable {S : Type*} [AddSemigroup S] [AddRightGroup S]
/-- Every additive idempotent in an additive right group satisfies `e + s = s`. -/
theorem add_of_isAddIdempotentElem {e : S} (he : IsAddIdempotentElem e) (s : S) : e + s = s :=
  (isRightSimple S).add_of_isAddIdempotentElem he s
/-- Every element of `AddRightGroup.idempotents S` satisfies `e + s = s`. -/
theorem add_of_mem_idempotents {e : S} (he : e ∈ idempotents S) (s : S) : e + s = s :=
  add_of_isAddIdempotentElem he s
/-- Absorbing middle additive idempotent identity `(a + e) + b = a + b`. -/
theorem add_assoc_idempotent {e : S} (he : IsAddIdempotentElem e) (a b : S) :
    (a + e) + b = a + b := by rw [add_assoc, add_of_isAddIdempotentElem he]
/-- Canonical additive idempotent projection $\sigma(s) = \mathrm{addLdiv}\; s\; s$. -/
@[expose] def idemProj (s : S) : S := addLdiv s s
lemma idemProj_def (s : S) : idemProj s = addLdiv s s := rfl
@[simp, grind =] theorem add_idemProj (s : S) : s + idemProj s = s := add_addLdiv_cancel s s
/-- `idemProj s` is additively idempotent for every `s : S`. -/
theorem isAddIdempotentElem_idemProj (s : S) : IsAddIdempotentElem (idemProj s) :=
  add_left_cancel (x := s) (by rw [← add_assoc, add_idemProj, add_idemProj])
theorem idemProj_mem_idempotents (s : S) : idemProj s ∈ idempotents S :=
  isAddIdempotentElem_idemProj s
/-- `idemProj` fixes every additive idempotent. -/
theorem idemProj_of_isAddIdempotentElem {e : S} (he : IsAddIdempotentElem e) : idemProj e = e :=
  addLdiv_eq_iff.mpr he.eq
/-- `idemProj` fixes every element of `idempotents S`. -/
theorem idemProj_of_mem_idempotents {e : S} (he : e ∈ idempotents S) : idemProj e = e :=
  idemProj_of_isAddIdempotentElem he
@[simp, grind =] theorem idemProj_idemProj (s : S) : idemProj (idemProj s) = idemProj s :=
  idemProj_of_isAddIdempotentElem (isAddIdempotentElem_idemProj s)
@[simp, grind =] theorem idemProj_add (s t : S) : idemProj (s + t) = idemProj t :=
  addLdiv_eq_iff.mpr (by rw [add_assoc, add_idemProj])
end IdemProj

section GlobalIdempotents
/-- `AddRightGroup.idempotents S` is nonempty. -/
theorem idempotents_nonempty (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    (idempotents S).Nonempty :=
  let ⟨s⟩ := (inferInstance : Nonempty S); ⟨idemProj s, idemProj_mem_idempotents s⟩
/-- `Nonempty` instance on `↥(AddRightGroup.idempotents S)`. -/
instance instNonemptyIdempotents (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    Nonempty (idempotents S) :=
  (idempotents_nonempty S).to_subtype
/-- `idemProj` packaged as an idempotent additive semigroup endomorphism `S →ₙ+ S`. -/
@[expose] def idemProjAddHom (S : Type*) [AddSemigroup S] [AddRightGroup S] : S →ₙ+ S where
  toFun := idemProj
  map_add' s t := by rw [idemProj_add, add_of_isAddIdempotentElem (isAddIdempotentElem_idemProj s)]
lemma idemProjAddHom_def (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    (idemProjAddHom S : S → S) = idemProj := rfl
@[simp, grind =] theorem idemProjAddHom_apply {S :
    Type*} [AddSemigroup S] [AddRightGroup S] (s : S) :
    idemProjAddHom S s = idemProj s := rfl
@[simp] theorem range_idemProj (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    Set.range (idemProj (S := S)) = idempotents S :=
  Set.ext fun _ ↦ ⟨fun ⟨s, hs⟩ ↦ hs ▸ idemProj_mem_idempotents s,
    fun he ↦ ⟨_, idemProj_of_mem_idempotents he⟩⟩
/-- The additive idempotents of `S` form an `AddSubsemigroup S`. -/
@[expose] def idempotentsAddSubsemigroup (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    AddSubsemigroup S where
  carrier := idempotents S
  add_mem' {a b} ha hb := by rw [mem_idempotents_iff, add_of_mem_idempotents ha]; exact hb
lemma idempotentsAddSubsemigroup_def (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    (idempotentsAddSubsemigroup S : Set S) = idempotents S := rfl
@[simp, grind =] theorem coe_idempotentsAddSubsemigroup (S :
    Type*) [AddSemigroup S] [AddRightGroup S] :
    (idempotentsAddSubsemigroup S : Set S) = idempotents S := rfl
@[simp, grind =] theorem mem_idempotentsAddSubsemigroup_iff {S :
    Type*} [AddSemigroup S] [AddRightGroup S] {e : S} :
    e ∈ idempotentsAddSubsemigroup S ↔ IsAddIdempotentElem e := Iff.rfl
@[simp, grind =] theorem idempotentsAddSubsemigroup_add {S :
    Type*} [AddSemigroup S] [AddRightGroup S]
    (x y : idempotentsAddSubsemigroup S) : x + y = y := Subtype.ext (add_of_mem_idempotents x.2 y.1)
/-- `idempotentsAddSubsemigroup S` is an additive right zero semigroup. -/
theorem isAddRightZeroSemigroup_idempotentsAddSubsemigroup (S :
    Type*) [AddSemigroup S] [AddRightGroup S] :
    AddSemigroup.IsAddRightZeroSemigroup (idempotentsAddSubsemigroup S) :=
  idempotentsAddSubsemigroup_add
/-- `idempotentsAddSubsemigroup S` is itself an `AddRightGroup` with `addLdiv _ y = y`. -/
instance instAddRightGroupIdempotentsAddSubsemigroup (S :
    Type*) [AddSemigroup S] [AddRightGroup S] :
    AddRightGroup (idempotentsAddSubsemigroup S) where
  addLdiv _ y := y
  add_addLdiv_cancel := idempotentsAddSubsemigroup_add
  addLdiv_add_cancel := idempotentsAddSubsemigroup_add
  nonempty' := let ⟨e, he⟩ := idempotents_nonempty S; ⟨⟨e, he⟩⟩
@[simp, grind =] theorem idempotentsAddSubsemigroup_addLdiv {S :
    Type*} [AddSemigroup S] [AddRightGroup S]
    (x y : idempotentsAddSubsemigroup S) : addLdiv x y = y := rfl
/-- An additive right group `S` admits an `AddGroup` structure extending its `AddSemigroup` iff
`idempotents S` is a subsingleton. -/
theorem isAddGroup_iff_subsingleton_idempotents (S : Type*) [AddSemigroup S] [AddRightGroup S] :
    (∃ inst : AddGroup S, inst.toAddSemigroup = (inferInstance : AddSemigroup S)) ↔
      Subsingleton (idempotents S) := by
  refine ⟨fun ⟨inst, hsem⟩ ↦ ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩, fun hsub ↦ ?_⟩
  · let u : S := @Zero.zero S inst.toZero
    have hadd : inst.toAdd = (inferInstance : AddSemigroup S).toAdd :=
      congrArg (@AddSemigroup.toAdd S) hsem
    have hadd_zero : ∀ x : S, x + u = x := fun x ↦ by
      have h0 : @HAdd.hAdd S S S (@instHAdd S inst.toAdd) x u = x :=
        @add_zero S inst.toAddZeroClass x
      rwa [hadd] at h0
    exact (hadd_zero e₁).symm.trans ((add_of_isAddIdempotentElem he₁ u).trans
      ((add_of_isAddIdempotentElem he₂ u).symm.trans (hadd_zero e₂)))
  · obtain ⟨e, he⟩ := idempotents_nonempty S
    have heq : ∀ {f : S}, IsAddIdempotentElem f → f = e := fun hf ↦
      congrArg Subtype.val (hsub.elim ⟨_, hf⟩ ⟨e, he⟩)
    let instZ : Zero S := ⟨e⟩
    let instN : Neg S := ⟨fun s ↦ addLdiv s e⟩
    refine ⟨{ toAddSemigroup := inferInstance, zero := e,
              neg := fun s ↦ addLdiv s e,
              nsmul := @nsmulRec S instZ _,
              zsmul := @zsmulRec S instZ _ instN (@nsmulRec S instZ _),
              zero_add := add_of_isAddIdempotentElem he,
              add_zero := fun s ↦ by
                change s + e = s; rw [← heq (isAddIdempotentElem_idemProj s), add_idemProj],
              neg_add_cancel := fun s ↦ heq <| by
                change (addLdiv s e + s) + (addLdiv s e + s) = addLdiv s e + s
                rw [add_assoc, ← add_assoc s, add_addLdiv_cancel, add_of_isAddIdempotentElem he] },
      rfl⟩
end GlobalIdempotents

section GroupPartBase
variable {S : Type*} [AddSemigroup S]
/-- Additive groupal projection $\sigma_e(s) = s + e$ onto $S + e$. -/
@[expose] def groupProj (e s : S) : S := s + e
lemma groupProj_def (e s : S) : groupProj e s = s + e := rfl
@[simp, grind =] theorem groupProj_apply (e s : S) : groupProj e s = s + e := rfl
/-- For additively idempotent `e`, `groupProj e` is idempotent under composition. -/
theorem groupProj_idem {e : S} (he : IsAddIdempotentElem e) (s : S) :
    groupProj e (groupProj e s) = groupProj e s := by simp only [groupProj_apply, add_assoc, he.eq]
/-- The additive groupal subset $S + e = \{x \in S \mid \exists s \in S,\; s + e = x\}$. -/
@[expose] def groupPart (e : S) : Set S := {x | ∃ s : S, s + e = x}
lemma groupPart_def (e : S) : groupPart e = {x | ∃ s : S, s + e = x} := rfl
/-- For additively idempotent `e`, `x ∈ groupPart e` holds iff `x + e = x`. -/
theorem mem_groupPart_iff {e : S} (he : IsAddIdempotentElem e) {x : S} :
    x ∈ groupPart e ↔ x + e = x :=
  ⟨fun ⟨s, hs⟩ ↦ by rw [← hs, add_assoc, he.eq], fun hx ↦ ⟨x, hx⟩⟩
@[simp] theorem groupProj_mem_groupPart (e s : S) : s + e ∈ groupPart e := ⟨s, rfl⟩
/-- An additive idempotent `e` belongs to `groupPart e`. -/
theorem self_mem_groupPart {e : S} (he : IsAddIdempotentElem e) : e ∈ groupPart e := ⟨e, he.eq⟩
/-- `groupPart e` is closed under addition for every `e : S`. -/
theorem add_mem_groupPart {e x y : S} (hx : x ∈ groupPart e) (hy : y ∈ groupPart e) :
    x + y ∈ groupPart e := by
  rcases hx with ⟨_, rfl⟩; rcases hy with ⟨t, rfl⟩; exact ⟨_ + t, add_assoc _ t e⟩
@[simp] theorem range_groupProj (e : S) : Set.range (groupProj e) = groupPart e := rfl
/-- `groupPart e` packaged as an `AddSubsemigroup S`. -/
@[expose] def groupPartAddSubsemigroup (e : S) : AddSubsemigroup S where
  carrier := groupPart e; add_mem' := add_mem_groupPart
lemma groupPartAddSubsemigroup_def (e : S) :
    (groupPartAddSubsemigroup e : Set S) = groupPart e := rfl
@[simp, grind =] theorem coe_groupPartAddSubsemigroup (e : S) :
    (groupPartAddSubsemigroup e : Set S) = groupPart e := rfl
@[simp, grind =] theorem mem_groupPartAddSubsemigroup_iff {e x : S} :
    x ∈ groupPartAddSubsemigroup e ↔ x ∈ groupPart e := Iff.rfl
/-- `AddSemigroup` structure on `↥(groupPart e)`. -/
instance instAddSemigroupGroupPart (e : S) : AddSemigroup (groupPart e) where
  add x y := ⟨x.1 + y.1, add_mem_groupPart x.2 y.2⟩
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
@[simp, grind =] theorem coe_groupPart_add {e : S} (x y : groupPart e) :
    ((x + y : groupPart e) : S) = x.1 + y.1 := rfl
end GroupPartBase

section GroupPartAndDecomposition
variable {S : Type*} [AddSemigroup S] [AddRightGroup S]
/-- For additively idempotent `e`, `(s + t) + e = (s + e) + (t + e)`. -/
theorem groupProj_add {e : S} (he : IsAddIdempotentElem e) (s t : S) :
    groupProj e (s + t) = groupProj e s + groupProj e t :=
  (add_assoc s t e).trans (add_assoc_idempotent he s (t + e)).symm
/-- `groupProj e` maps every additive idempotent `f` to `e`. -/
theorem groupProj_of_isAddIdempotentElem {e f : S} (hf : IsAddIdempotentElem f) :
    groupProj e f = e := add_of_isAddIdempotentElem hf e
/-- `groupProj e` packaged as an idempotent additive semigroup endomorphism `S →ₙ+ S`. -/
@[expose] def groupProjAddHom {e : S} (he : IsAddIdempotentElem e) : S →ₙ+ S where
  toFun := groupProj e; map_add' := groupProj_add he
lemma groupProjAddHom_def {e : S} (he : IsAddIdempotentElem e) :
    (groupProjAddHom he : S → S) = groupProj e := rfl
@[simp, grind =] theorem groupProjAddHom_apply {e : S} (he : IsAddIdempotentElem e) (s : S) :
    groupProjAddHom he s = s + e := rfl
/-- Additive groupal negation $g_e^-(s) = \mathrm{addLdiv}\; s\; e$ relative to `e : S`. -/
@[expose] def groupNeg (e s : S) : S := addLdiv s e
lemma groupNeg_def (e s : S) : groupNeg e s = addLdiv s e := rfl
@[simp, grind =] theorem add_groupNeg (e s : S) : s + groupNeg e s = e := add_addLdiv_cancel s e
/-- Right inverse identity `(s + e) + groupNeg e s = e` for additively idempotent `e`. -/
theorem groupProj_add_groupNeg {e : S} (he : IsAddIdempotentElem e) (s : S) :
    (s + e) + groupNeg e s = e := by rw [add_assoc_idempotent he, add_groupNeg]
/-- `groupNeg e s + s` is additively idempotent when `e` is additively idempotent. -/
theorem isAddIdempotentElem_groupNeg_add_self {e : S} (he : IsAddIdempotentElem e) (s : S) :
    IsAddIdempotentElem (groupNeg e s + s) := by
  rw [isAddIdempotentElem_iff, add_assoc, ← add_assoc s, add_groupNeg,
    add_of_isAddIdempotentElem he]
/-- Left cancellation law `groupNeg e s + (s + t) = t` for additively idempotent `e`. -/
theorem groupNeg_add_cancel_left {e : S} (he : IsAddIdempotentElem e) (s t : S) :
    groupNeg e s + (s + t) = t := by
  rw [← add_assoc, add_of_isAddIdempotentElem (isAddIdempotentElem_groupNeg_add_self he s)]
/-- Left inverse identity `groupNeg e s + (s + e) = e` for additively idempotent `e`. -/
theorem groupNeg_add_groupProj {e : S} (he : IsAddIdempotentElem e) (s : S) :
    groupNeg e s + (s + e) = e := groupNeg_add_cancel_left he s e
/-- Fundamental additive left-division identity `groupNeg e a + b = addLdiv a b`. -/
theorem groupNeg_add_eq_addLdiv {e : S} (he : IsAddIdempotentElem e) (a b : S) :
    groupNeg e a + b = addLdiv a b := by
  conv_lhs => rw [← add_addLdiv_cancel a b]
  exact groupNeg_add_cancel_left he a (addLdiv a b)
/-- `groupNeg e s` is fixed under right addition by `e`. -/
theorem groupNeg_add_idempotent {e : S} (he : IsAddIdempotentElem e) (s : S) :
    groupNeg e s + e = groupNeg e s := groupNeg_add_eq_addLdiv he s e
/-- `groupNeg e s` lies in `groupPart e` for additively idempotent `e`. -/
theorem groupNeg_mem_groupPart {e : S} (he : IsAddIdempotentElem e) (s : S) :
    groupNeg e s ∈ groupPart e := ⟨groupNeg e s, groupNeg_add_idempotent he s⟩
/-- `groupNeg e` absorbs right addition by `e`: `groupNeg e (s + e) = groupNeg e s`. -/
theorem groupNeg_groupProj {e : S} (he : IsAddIdempotentElem e) (s : S) :
    groupNeg e (s + e) = groupNeg e s :=
  addLdiv_eq_iff.mpr (groupProj_add_groupNeg he s)
/-- Anti-additivity `groupNeg e (s + t) = groupNeg e t + groupNeg e s` for idempotent `e`. -/
theorem groupNeg_add {e : S} (he : IsAddIdempotentElem e) (s t : S) :
    groupNeg e (s + t) = groupNeg e t + groupNeg e s :=
  addLdiv_eq_iff.mpr <| by
    rw [add_assoc, ← add_assoc t, add_groupNeg, add_of_isAddIdempotentElem he, add_groupNeg]
/-- Explicit `AddGroup` structure on `↥(groupPart e)` for an additive idempotent `e : S`, with zero
`e` and negation `groupNeg e`. -/
@[expose, instance_reducible] def groupPartAddGroup {e : S} (he : IsAddIdempotentElem e) :
    AddGroup (groupPart e) :=
  let z0 : groupPart e := ⟨e, self_mem_groupPart he⟩
  let neg0 (x : groupPart e) : groupPart e := ⟨groupNeg e x.1, groupNeg_mem_groupPart he x.1⟩
  let instZ : Zero (groupPart e) := ⟨z0⟩
  let instN : Neg (groupPart e) := ⟨neg0⟩
  { toAddSemigroup := instAddSemigroupGroupPart e
    zero := z0
    neg := neg0
    nsmul := @nsmulRec (groupPart e) instZ (instAddSemigroupGroupPart e).toAdd
    zsmul := @zsmulRec (groupPart e) instZ (instAddSemigroupGroupPart e).toAdd instN
      (@nsmulRec (groupPart e) instZ (instAddSemigroupGroupPart e).toAdd)
    zero_add := fun x ↦ Subtype.ext (add_of_isAddIdempotentElem he x.1)
    add_zero := fun x ↦ Subtype.ext ((mem_groupPart_iff he).mp x.2)
    neg_add_cancel := fun x ↦ Subtype.ext
      ((congrArg (groupNeg e x.1 + ·) ((mem_groupPart_iff he).mp x.2).symm).trans
        (groupNeg_add_groupProj he x.1)) }
/-- Typeclass `AddGroup` instance on `↥(groupPart e)` given `[Fact (IsAddIdempotentElem e)]`. -/
instance instAddGroupGroupPart (e : S) [Fact (IsAddIdempotentElem e)] : AddGroup (groupPart e) :=
  groupPartAddGroup Fact.out
theorem coe_groupPart_zero (e : S) [Fact (IsAddIdempotentElem e)] :
    ((0 : groupPart e) : S) = e := rfl
@[simp, grind =] theorem coe_groupPart_neg {e : S} [Fact (IsAddIdempotentElem e)]
    (x : groupPart e) : ((-x : groupPart e) : S) = groupNeg e x.1 := rfl
/-- Canonical additive factorization `(s + e) + idemProj s = s`. -/
theorem groupProj_add_idemProj {e : S} (he : IsAddIdempotentElem e) (s : S) :
    (s + e) + idemProj s = s := by rw [add_assoc_idempotent he, add_idemProj]
/-- Uniqueness of the canonical additive factorization `s = g + f` with `g ∈ groupPart e` and
`f ∈ idempotents S`. -/
theorem eq_groupProj_and_eq_idemProj_of_add_eq {e : S} (he : IsAddIdempotentElem e) {s g f : S}
    (hg : g ∈ groupPart e) (hf : f ∈ idempotents S) (h : g + f = s) :
    g = s + e ∧ f = idemProj s :=
  ⟨by rw [← h, add_assoc, add_of_mem_idempotents hf, (mem_groupPart_iff he).mp hg],
   by rw [← h, idemProj_add, idemProj_of_mem_idempotents hf]⟩
/-- Canonical additive isomorphism $S \simeq_+ (S + e) \times E_{+}(S)$ sending
$s \mapsto (s + e, \sigma(s))$ with inverse $(g, f) \mapsto g + f$. -/
@[expose] def addEquivProd {e : S} (he : IsAddIdempotentElem e) :
    S ≃+ groupPart e × idempotentsAddSubsemigroup S where
  toFun s := (⟨s + e, groupProj_mem_groupPart e s⟩, ⟨idemProj s, idemProj_mem_idempotents s⟩)
  invFun p := p.1.1 + p.2.1
  left_inv := groupProj_add_idemProj he
  right_inv p := by
    rcases eq_groupProj_and_eq_idemProj_of_add_eq he p.1.2 p.2.2 rfl with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
  map_add' s t := Prod.ext (Subtype.ext (groupProj_add he s t))
    (Subtype.ext (map_add (idemProjAddHom S) s t))
@[simp, grind =] theorem addEquivProd_apply_fst_coe {e : S} (he : IsAddIdempotentElem e) (s : S) :
    (((addEquivProd he s).1 : groupPart e) : S) = s + e := rfl
@[simp, grind =] theorem addEquivProd_apply_snd_coe {e : S} (he : IsAddIdempotentElem e) (s : S) :
    (((addEquivProd he s).2 : idempotentsAddSubsemigroup S) : S) = idemProj s := rfl
@[simp, grind =] theorem addEquivProd_symm_apply {e : S} (he : IsAddIdempotentElem e)
    (p : groupPart e × idempotentsAddSubsemigroup S) :
    (addEquivProd he).symm p = p.1.1 + p.2.1 := rfl
end GroupPartAndDecomposition

/-- Concrete additive non-commutativity witness on `ZMod 2 × AddRightZeroSemigroup Bool`:
`idemProj s + groupProj e s ≠ s`. -/
theorem exists_idemProj_add_groupProj_ne_self :
    ∃ e s : ZMod 2 × AddRightZeroSemigroup Bool,
      IsAddIdempotentElem e ∧ idemProj s + groupProj e s ≠ s :=
  ⟨(0, ⟨false⟩), (0, ⟨true⟩), Prod.ext (add_zero 0) rfl, fun h ↦
    Bool.false_ne_true (congrArg (fun p : ZMod 2 × AddRightZeroSemigroup Bool ↦ p.2.val) h)⟩

/-- Canonical basepoint-independent additive group congruence on `S`:
`addGroupCon S a b ↔ ∀ f ∈ idempotents S, a + f = b + f`. -/
@[expose] def addGroupCon (S : Type*) [AddSemigroup S] [AddRightGroup S] : AddCon S where
  r a b := ∀ f ∈ idempotents S, a + f = b + f
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h f hf ↦ (h f hf).symm,
    fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩
  add' {a₁ b₁ _ _} h₁ h₂ f hf := by
    rw [add_assoc, ← add_assoc_idempotent hf a₁, h₁ f hf, h₂ f hf,
      add_assoc_idempotent hf b₁, ← add_assoc]
lemma addGroupCon_def (S : Type*) [AddSemigroup S] [AddRightGroup S] (a b : S) :
    addGroupCon S a b = (∀ f ∈ idempotents S, a + f = b + f) := rfl
@[grind =] theorem addGroupCon_iff {S : Type*} [AddSemigroup S] [AddRightGroup S] {a b : S} :
    addGroupCon S a b ↔ ∀ f ∈ idempotents S, a + f = b + f := Iff.rfl

section CongruenceAPI
variable {S : Type*} [AddSemigroup S] [AddRightGroup S]
/-- Relative to any additive idempotent `e`, `addGroupCon S a b` holds iff `a + e = b + e`. -/
theorem addGroupCon_iff_of_idempotent {e : S} (he : IsAddIdempotentElem e) {a b : S} :
    addGroupCon S a b ↔ a + e = b + e :=
  ⟨fun h ↦ h e he, fun h f _ ↦ by rw [← add_assoc_idempotent he a, h, add_assoc_idempotent he]⟩
/-- Compatibility of `addGroupCon S` with `addLdiv`. -/
theorem addGroupCon_addLdiv {a₁ b₁ a₂ b₂ : S} (h₁ : addGroupCon S a₁ b₁)
    (h₂ : addGroupCon S a₂ b₂) : addGroupCon S (addLdiv a₁ a₂) (addLdiv b₁ b₂) := by
  obtain ⟨e, he⟩ := idempotents_nonempty S; rw [mem_idempotents_iff] at he
  rw [addGroupCon_iff_of_idempotent he] at h₁ h₂ ⊢
  change groupProjAddHom he (addLdiv a₁ a₂) = groupProjAddHom he (addLdiv b₁ b₂)
  rw [AddHom.map_addLdiv, AddHom.map_addLdiv]; simp only [groupProjAddHom_apply, h₁, h₂]
/-- Each `addGroupCon S`-class `{b | addGroupCon S a b}` equals `a + idempotents S`. -/
theorem addGroupCon_setOf_eq_image_idempotents (a : S) :
    {b : S | addGroupCon S a b} = (a + ·) '' idempotents S := by
  obtain ⟨e, he⟩ := idempotents_nonempty S; rw [mem_idempotents_iff] at he
  ext b; rw [Set.mem_ofPred_eq, addGroupCon_iff_of_idempotent he]
  refine ⟨fun h ↦ ⟨idemProj b, idemProj_mem_idempotents b, ?_⟩, ?_⟩
  · dsimp only; rw [← add_assoc_idempotent he a, h, groupProj_add_idemProj he]
  · rintro ⟨f, hf, rfl⟩; rw [add_assoc, add_of_mem_idempotents hf]
end CongruenceAPI

/-- Canonical `AddGroup` structure on `(addGroupCon S).Quotient`. -/
noncomputable instance instAddGroupQuotientAddGroupCon (S :
    Type*) [AddSemigroup S] [AddRightGroup S] :
    AddGroup (addGroupCon S).Quotient :=
  let z0 : (addGroupCon S).Quotient := AddCon.toQuotient (idempotents_nonempty S).some
  let neg0 (q : (addGroupCon S).Quotient) : (addGroupCon S).Quotient :=
    AddCon.liftOn q (fun s ↦ AddCon.toQuotient (groupNeg (idempotents_nonempty S).some s))
      fun a b hab ↦ by
        have he : IsAddIdempotentElem (idempotents_nonempty S).some :=
          (idempotents_nonempty S).some_mem
        have hab' := (addGroupCon_iff_of_idempotent he).mp hab
        exact congrArg AddCon.toQuotient
          ((groupNeg_groupProj he a).symm.trans (by rw [hab', groupNeg_groupProj he b]))
  let instZ : Zero (addGroupCon S).Quotient := ⟨z0⟩
  let instN : Neg (addGroupCon S).Quotient := ⟨neg0⟩
  { toAddSemigroup := inferInstance
    zero := z0
    neg := neg0
    nsmul := @nsmulRec (addGroupCon S).Quotient instZ inferInstance
    zsmul := @zsmulRec (addGroupCon S).Quotient instZ inferInstance instN
      (@nsmulRec (addGroupCon S).Quotient instZ inferInstance)
    zero_add := fun q ↦ AddCon.induction_on q fun s ↦
      congrArg AddCon.toQuotient (add_of_isAddIdempotentElem (idempotents_nonempty S).some_mem s)
    add_zero := fun q ↦ AddCon.induction_on q fun s ↦ by
      have he : IsAddIdempotentElem (idempotents_nonempty S).some :=
        (idempotents_nonempty S).some_mem
      exact (AddCon.eq _).mpr ((addGroupCon_iff_of_idempotent he).mpr (by rw [add_assoc, he.eq]))
    neg_add_cancel := fun q ↦ AddCon.induction_on q fun s ↦ by
      have he : IsAddIdempotentElem (idempotents_nonempty S).some :=
        (idempotents_nonempty S).some_mem
      exact (AddCon.eq _).mpr ((addGroupCon_iff_of_idempotent he).mpr
        (by rw [add_assoc, groupNeg_add_groupProj he, he.eq])) }

section QuotientAndAutomorphism
variable {S : Type*} [AddSemigroup S] [AddRightGroup S]
/-- Every additive idempotent of `S` maps to `0` in `(addGroupCon S).Quotient`. -/
theorem coe_idempotent_eq_zero {e : S} (he : IsAddIdempotentElem e) :
    (e : (addGroupCon S).Quotient) = 0 := by
  have he₀ : IsAddIdempotentElem (idempotents_nonempty S).some := (idempotents_nonempty S).some_mem
  exact (AddCon.eq _).mpr ((addGroupCon_iff_of_idempotent he₀).mpr
    (by rw [add_of_isAddIdempotentElem he, he₀.eq]))
/-- Canonical additive group isomorphism $(S + e) \simeq_+ S / {\sim_+}$ for any additive
idempotent `e : S`. -/
@[expose] def groupPartAddEquivQuotient {e : S} (he : IsAddIdempotentElem e) :
    groupPart e ≃+ (addGroupCon S).Quotient where
  toFun x := AddCon.toQuotient x.1
  invFun q := AddCon.liftOn q (fun s ↦ ⟨s + e, groupProj_mem_groupPart e s⟩)
    fun _ _ hab ↦ Subtype.ext ((addGroupCon_iff_of_idempotent he).mp hab)
  left_inv x := Subtype.ext ((mem_groupPart_iff he).mp x.2)
  right_inv q := AddCon.induction_on q fun s ↦
    (AddCon.eq _).mpr ((addGroupCon_iff_of_idempotent he).mpr
      (show (s + e) + e = s + e by rw [add_assoc, he.eq]))
  map_add' _ _ := rfl
@[simp, grind =] theorem groupPartAddEquivQuotient_apply {e : S} (he : IsAddIdempotentElem e)
    (x : groupPart e) : groupPartAddEquivQuotient he x = (x.1 : (addGroupCon S).Quotient) := rfl
@[simp, grind =] theorem groupPartAddEquivQuotient_symm_coe {e : S} (he : IsAddIdempotentElem e)
    (s : S) : ((groupPartAddEquivQuotient he).symm (s : (addGroupCon S).Quotient) : S) = s + e :=
  rfl

/-- Canonical additive automorphism group decomposition
$\mathrm{AddAut}(S) \simeq_+ \mathrm{AddAut}(S + e) \times
\mathrm{Additive}(\mathrm{Sym}_{E_{+}(S)})$ for an additive right group `S`. -/
@[expose] def autAddEquiv {e : S} (he : IsAddIdempotentElem e) :
    AddAut S ≃+ AddAut (groupPart e) × Additive (Equiv.Perm (idempotents S)) where
  toFun α :=
    ({ toFun := fun x ↦ ⟨α x.1 + e, groupProj_mem_groupPart e (α x.1)⟩
       invFun := fun x ↦ ⟨α.symm x.1 + e, groupProj_mem_groupPart e (α.symm x.1)⟩
       left_inv := fun x ↦ Subtype.ext <| by
         dsimp only
         rw [map_add, add_assoc, add_of_isAddIdempotentElem (he.map α.symm), α.symm_apply_apply,
           (mem_groupPart_iff he).mp x.2]
       right_inv := fun x ↦ Subtype.ext <| by
         dsimp only
         rw [map_add, add_assoc, add_of_isAddIdempotentElem (he.map α), α.apply_symm_apply,
           (mem_groupPart_iff he).mp x.2]
       map_add' := fun x y ↦ Subtype.ext <| by
         change α (x.1 + y.1) + e = (α x.1 + e) + (α y.1 + e)
         rw [map_add, ← groupProj_apply, groupProj_add he]; rfl },
     Additive.ofMul
       { toFun := fun f ↦ ⟨α f.1, f.2.map α⟩
         invFun := fun f ↦ ⟨α.symm f.1, f.2.map α.symm⟩
         left_inv := fun f ↦ Subtype.ext (α.symm_apply_apply f.1)
         right_inv := fun f ↦ Subtype.ext (α.apply_symm_apply f.1) })
  invFun p :=
    { toFun := fun s ↦ (p.1 ⟨s + e, groupProj_mem_groupPart e s⟩).1 +
        (p.2.toMul ⟨idemProj s, idemProj_mem_idempotents s⟩).1
      invFun := fun s ↦ (p.1.symm ⟨s + e, groupProj_mem_groupPart e s⟩).1 +
        (p.2.toMul.symm ⟨idemProj s, idemProj_mem_idempotents s⟩).1
      left_inv := fun s ↦ by
        have h := eq_groupProj_and_eq_idemProj_of_add_eq he
          (p.1 ⟨s + e, groupProj_mem_groupPart e s⟩).2
          (p.2.toMul ⟨idemProj s, idemProj_mem_idempotents s⟩).2 rfl
        have h1 : (⟨_, groupProj_mem_groupPart e _⟩ : groupPart e) =
            p.1 ⟨s + e, groupProj_mem_groupPart e s⟩ := Subtype.ext h.1.symm
        have h2 : (⟨_, idemProj_mem_idempotents _⟩ : idempotents S) =
            p.2.toMul ⟨idemProj s, idemProj_mem_idempotents s⟩ := Subtype.ext h.2.symm
        change (p.1.symm ⟨_, _⟩).1 + (p.2.toMul.symm ⟨_, _⟩).1 = s
        rw [h1, h2, p.1.symm_apply_apply, p.2.toMul.symm_apply_apply]
        exact groupProj_add_idemProj he s
      right_inv := fun s ↦ by
        have h := eq_groupProj_and_eq_idemProj_of_add_eq he
          (p.1.symm ⟨s + e, groupProj_mem_groupPart e s⟩).2
          (p.2.toMul.symm ⟨idemProj s, idemProj_mem_idempotents s⟩).2 rfl
        have h1 : (⟨_, groupProj_mem_groupPart e _⟩ : groupPart e) =
            p.1.symm ⟨s + e, groupProj_mem_groupPart e s⟩ := Subtype.ext h.1.symm
        have h2 : (⟨_, idemProj_mem_idempotents _⟩ : idempotents S) =
            p.2.toMul.symm ⟨idemProj s, idemProj_mem_idempotents s⟩ := Subtype.ext h.2.symm
        change (p.1 ⟨_, _⟩).1 + (p.2.toMul ⟨_, _⟩).1 = s
        rw [h1, h2, p.1.apply_symm_apply, p.2.toMul.apply_symm_apply]
        exact groupProj_add_idemProj he s
      map_add' := fun s t ↦ by
        have hgt : (⟨(s + t) + e, groupProj_mem_groupPart e (s + t)⟩ : groupPart e) =
            ⟨s + e, groupProj_mem_groupPart e s⟩ + ⟨t + e, groupProj_mem_groupPart e t⟩ :=
          Subtype.ext (groupProj_add he s t)
        have hit : (⟨idemProj (s + t), idemProj_mem_idempotents (s + t)⟩ : idempotents S) =
            ⟨idemProj t, idemProj_mem_idempotents t⟩ := Subtype.ext (idemProj_add s t)
        have hf : IsAddIdempotentElem (p.2.toMul ⟨idemProj s, idemProj_mem_idempotents s⟩).1 :=
          (p.2.toMul _).2
        change (p.1 ⟨(s + t) + e, _⟩).1 + (p.2.toMul ⟨idemProj (s + t), _⟩).1 =
          ((p.1 ⟨s + e, _⟩).1 + (p.2.toMul ⟨idemProj s, _⟩).1) +
            ((p.1 ⟨t + e, _⟩).1 + (p.2.toMul ⟨idemProj t, _⟩).1)
        rw [hgt, p.1.map_add, coe_groupPart_add, hit, add_assoc, add_assoc,
          ← add_assoc (p.2.toMul ⟨idemProj s, _⟩).1, add_of_isAddIdempotentElem hf] }
  left_inv α := AddEquiv.ext fun s ↦ by
    change (α (s + e) + e) + α (idemProj s) = α s
    rw [add_assoc_idempotent he, ← map_add, groupProj_add_idemProj he]
  right_inv p := by
    refine Prod.ext (AddEquiv.ext fun x ↦ Subtype.ext ?_)
      (Additive.toMul.injective (Equiv.ext fun f ↦ Subtype.ext ?_))
    · have h := eq_groupProj_and_eq_idemProj_of_add_eq he
        (p.1 ⟨x.1 + e, groupProj_mem_groupPart e x.1⟩).2
        (p.2.toMul ⟨idemProj x.1, idemProj_mem_idempotents x.1⟩).2 rfl
      have hx : (⟨x.1 + e, groupProj_mem_groupPart e x.1⟩ : groupPart e) = x :=
        Subtype.ext ((mem_groupPart_iff he).mp x.2)
      exact h.1.symm.trans (congrArg (fun z ↦ (p.1 z).1) hx)
    · let e₀ : groupPart e := ⟨e, self_mem_groupPart he⟩
      have he₀ : e₀ + e₀ = e₀ := Subtype.ext he.eq
      have hu : IsAddIdempotentElem (p.1 e₀).1 := by
        change (p.1 e₀ + p.1 e₀ : groupPart e).1 = (p.1 e₀).1; rw [← p.1.map_add, he₀]
      have hpe : p.1 e₀ = e₀ := Subtype.ext
        (((mem_groupPart_iff he).mp (p.1 e₀).2).symm.trans (add_of_isAddIdempotentElem hu e))
      have hfe : (⟨f.1 + e, groupProj_mem_groupPart e f.1⟩ : groupPart e) = e₀ :=
        Subtype.ext (add_of_mem_idempotents f.2 e)
      have hfi : (⟨idemProj f.1, idemProj_mem_idempotents f.1⟩ : idempotents S) = f :=
        Subtype.ext (idemProj_of_mem_idempotents f.2)
      change (p.1 ⟨f.1 + e, _⟩).1 + (p.2.toMul ⟨idemProj f.1, _⟩).1 = (p.2.toMul f).1
      rw [hfe, hpe, hfi, add_of_isAddIdempotentElem he]
  map_add' α β := Prod.ext (AddEquiv.ext fun x ↦ Subtype.ext <| by
    change α (β x.1) + e = α (β x.1 + e) + e
    rw [map_add, add_assoc, add_of_isAddIdempotentElem (he.map α)])
    (Additive.toMul.injective (Equiv.ext fun _ ↦ rfl))
@[simp, grind =] theorem autAddEquiv_apply_fst_apply_coe {e : S} (he : IsAddIdempotentElem e)
    (α : AddAut S) (x : groupPart e) :
    (((autAddEquiv he α).1 x : groupPart e) : S) = α x.1 + e := rfl
@[simp, grind =] theorem autAddEquiv_apply_snd_toMul_apply_coe {e : S}
    (he : IsAddIdempotentElem e) (α : AddAut S) (f : idempotents S) :
    ((((autAddEquiv he α).2).toMul f : idempotents S) : S) = α f.1 := rfl
@[simp, grind =] theorem autAddEquiv_symm_apply_apply {e : S} (he : IsAddIdempotentElem e)
    (p : AddAut (groupPart e) × Additive (Equiv.Perm (idempotents S))) (s : S) :
    (autAddEquiv he).symm p s =
      (p.1 ⟨s + e, groupProj_mem_groupPart e s⟩ : S) +
        (p.2.toMul ⟨idemProj s, idemProj_mem_idempotents s⟩ : S) := rfl

/-- Canonical multiplicative automorphism group decomposition for an additive right group `S`:
$\mathrm{Multiplicative}(\mathrm{AddAut}(S)) \simeq^*
\mathrm{Multiplicative}(\mathrm{AddAut}(S + e)) \times \mathrm{Sym}_{E_{+}(S)}$. -/
@[expose] def autMulEquiv {e : S} (he : IsAddIdempotentElem e) :
    Multiplicative (AddAut S) ≃*
      Multiplicative (AddAut (groupPart e)) × Equiv.Perm (idempotents S) where
  toFun α := (Multiplicative.ofAdd (autAddEquiv he α.toAdd).1,
    ((autAddEquiv he α.toAdd).2).toMul)
  invFun p := Multiplicative.ofAdd ((autAddEquiv he).symm (p.1.toAdd, Additive.ofMul p.2))
  left_inv α := Multiplicative.toAdd.injective ((autAddEquiv he).symm_apply_apply α.toAdd)
  right_inv p := by
    have h := (autAddEquiv he).apply_symm_apply (p.1.toAdd, Additive.ofMul p.2)
    exact Prod.ext (congrArg (fun q ↦ Multiplicative.ofAdd q.1) h)
      (congrArg (fun q ↦ q.2.toMul) h)
  map_mul' α β := by
    have h := map_add (autAddEquiv he) α.toAdd β.toAdd
    exact Prod.ext (congrArg (fun q ↦ Multiplicative.ofAdd q.1) h)
      (congrArg (fun q ↦ q.2.toMul) h)
@[simp, grind =] theorem autMulEquiv_apply_fst_toAdd_apply_coe {e : S}
    (he : IsAddIdempotentElem e) (α : Multiplicative (AddAut S)) (x : groupPart e) :
    ((((autMulEquiv he α).1).toAdd x : groupPart e) : S) = α.toAdd x.1 + e := rfl
@[simp, grind =] theorem autMulEquiv_apply_snd_apply_coe {e : S} (he : IsAddIdempotentElem e)
    (α : Multiplicative (AddAut S)) (f : idempotents S) :
    (((autMulEquiv he α).2 f : idempotents S) : S) = α.toAdd f.1 := rfl
@[simp, grind =] theorem autMulEquiv_symm_apply_toAdd_apply {e : S} (he : IsAddIdempotentElem e)
    (p : Multiplicative (AddAut (groupPart e)) × Equiv.Perm (idempotents S)) (s : S) :
    ((autMulEquiv he).symm p).toAdd s =
      (p.1.toAdd ⟨s + e, groupProj_mem_groupPart e s⟩ : S) +
        (p.2 ⟨idemProj s, idemProj_mem_idempotents s⟩ : S) := rfl
end QuotientAndAutomorphism
end AddRightGroup
/-! ### 5. Clifford--Preston Theorem 1.27 (Four-Way Characterizations) -/
namespace Semigroup
open _root_.Semigroup
/-- Any semigroup isomorphic across arbitrary universes to `G × E` for a group `G` and a right zero
semigroup `E` is a right group. -/
theorem isRightGroup_of_mulEquiv_prod {S G E : Type*} [Semigroup S] [Group G] [Semigroup E]
    (hE : IsRightZeroSemigroup E) (φ : S ≃* G × E) : IsRightGroup S := by
  refine isRightGroup_iff_forall_existsUnique.mpr fun a b ↦
    ⟨φ.symm ((φ a).1⁻¹ * (φ b).1, (φ b).2), ?_, fun x hx ↦ ?_⟩
  · apply φ.injective; rw [map_mul, φ.apply_symm_apply]
    exact Prod.ext (mul_inv_cancel_left (φ a).1 (φ b).1) (isRightZeroSemigroup_iff.mp hE _ _)
  · apply φ.injective; rw [φ.apply_symm_apply]
    have hmul : φ a * φ x = φ b := by rw [← map_mul, hx]
    exact Prod.ext (eq_inv_mul_of_mul_eq (congrArg Prod.fst hmul))
      ((isRightZeroSemigroup_iff.mp hE (φ a).2 (φ x).2).symm.trans (congrArg Prod.snd hmul))

/-- Clifford--Preston Theorem 1.27: four-way characterization of nonempty right groups. -/
theorem isRightGroup_tfae.{u} (S : Type u) [Semigroup S] [Nonempty S] :
    [IsRightSimple S ∧ IsLeftCancelMul S,
     ∀ a b : S, ∃! x : S, a * x = b,
     IsRightSimple S ∧ ∃ e : S, IsIdempotentElem e,
     ∃ (G E : Type u) (instG : Group G) (instE : Semigroup E) (_ : Nonempty E),
       @IsRightZeroSemigroup E instE ∧
         Nonempty (@MulEquiv S (G × E) _ (@Prod.instMul G E instG.toMul instE.toMul))].TFAE := by
  tfae_have 1 → 2 := fun h ↦ isRightGroup_iff_forall_existsUnique.mp h
  tfae_have 2 → 3 := fun h ↦ by
    let instRG : RightGroup S := RightGroup.ofIsRightGroup
      (isRightGroup_iff_forall_existsUnique.mpr h)
    exact ⟨@RightGroup.isRightSimple S _ instRG, @RightGroup.idempotents_nonempty S _ instRG⟩
  tfae_have 3 → 1 := fun ⟨hRS, e, he⟩ ↦ ⟨hRS, ⟨fun a x y hxy ↦ by
    change a * x = a * y at hxy
    obtain ⟨a', ha'⟩ := isRightSimple_iff_forall_exists_mul.mp hRS a e
    have hidem : IsIdempotentElem (a' * a) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc a, ha',
        IsRightSimple.mul_of_isIdempotentElem hRS he]
    calc x = (a' * a) * x := (IsRightSimple.mul_of_isIdempotentElem hRS hidem x).symm
      _ = a' * (a * x) := mul_assoc a' a x
      _ = a' * (a * y) := by rw [hxy]
      _ = (a' * a) * y := (mul_assoc a' a y).symm
      _ = y := IsRightSimple.mul_of_isIdempotentElem hRS hidem y⟩⟩
  tfae_have 2 → 4 := fun h ↦ by
    let instRG : RightGroup S := RightGroup.ofIsRightGroup
      (isRightGroup_iff_forall_existsUnique.mpr h)
    obtain ⟨e, he⟩ := @RightGroup.idempotents_nonempty S _ instRG
    exact ⟨@RightGroup.groupPart S _ instRG e, @RightGroup.idempotentsSubsemigroup S _ instRG,
      @RightGroup.groupPartGroup S _ instRG e he, inferInstance,
      ⟨⟨e, he⟩⟩, @RightGroup.isRightZeroSemigroup_idempotentsSubsemigroup S _ instRG,
      ⟨@RightGroup.mulEquivProd S _ instRG e he⟩⟩
  tfae_have 4 → 2 := fun ⟨G, E, instG, instE, _, hE, ⟨φ⟩⟩ ↦
    isRightGroup_iff_forall_existsUnique.mp
      (@isRightGroup_of_mulEquiv_prod S G E _ instG instE hE φ)
  tfae_finish
end Semigroup

namespace AddSemigroup
/-- Any additive semigroup isomorphic across arbitrary universes to `G × E` for an additive group
`G` and a nonempty additive right zero semigroup `E` is an additive right group. -/
theorem isAddRightGroup_of_addEquiv_prod {S G E : Type*} [AddSemigroup S] [AddGroup G]
    [AddSemigroup E] [Nonempty E] (hE : IsAddRightZeroSemigroup E) (φ : S ≃+ G × E) :
    IsAddRightGroup S := by
  let ⟨e₀⟩ := (inferInstance : Nonempty E)
  refine ⟨⟨φ.symm (0, e₀)⟩, fun a b ↦ ⟨φ.symm (-(φ a).1 + (φ b).1, (φ b).2), ?_, fun x hx ↦ ?_⟩⟩
  · apply φ.injective; rw [map_add, φ.apply_symm_apply]
    exact Prod.ext (add_neg_cancel_left (φ a).1 (φ b).1) (hE _ _)
  · apply φ.injective; rw [φ.apply_symm_apply]
    have hadd : φ a + φ x = φ b := by rw [← map_add, hx]
    exact Prod.ext (eq_neg_add_of_add_eq (congrArg Prod.fst hadd))
      ((hE (φ a).2 (φ x).2).symm.trans (congrArg Prod.snd hadd))

/-- Additive Clifford--Preston Theorem 1.27: four-way characterization of nonempty additive right
groups. -/
theorem isAddRightGroup_tfae.{u} (S : Type u) [AddSemigroup S] [Nonempty S] :
    [IsRightSimple S ∧ IsLeftCancelAdd S,
     ∀ a b : S, ∃! x : S, a + x = b,
     IsRightSimple S ∧ ∃ e : S, IsAddIdempotentElem e,
     ∃ (G E : Type u) (instG : AddGroup G) (instE : AddSemigroup E) (_ : Nonempty E),
       @IsAddRightZeroSemigroup E instE ∧
         Nonempty (@AddEquiv S (G × E) _ (@Prod.instAdd G E instG.toAdd instE.toAdd))].TFAE := by
  tfae_have 1 → 2 := fun ⟨hRS, hLC⟩ a b ↦
    let ⟨x, hx⟩ := hRS a b
    ⟨x, hx, fun y hy ↦ @add_left_cancel S _ hLC a y x (hy.trans hx.symm)⟩
  tfae_have 2 → 3 := fun h ↦ by
    let instRG : AddRightGroup S := AddRightGroup.ofIsAddRightGroup ⟨inferInstance, h⟩
    exact ⟨@AddRightGroup.isRightSimple S _ instRG, @AddRightGroup.idempotents_nonempty S _ instRG⟩
  tfae_have 3 → 1 := fun ⟨hRS, e, he⟩ ↦ ⟨hRS, ⟨fun a x y hxy ↦ by
    change a + x = a + y at hxy
    obtain ⟨a', ha'⟩ := hRS a e
    have hidem : IsAddIdempotentElem (a' + a) := by
      rw [isAddIdempotentElem_iff, add_assoc, ← add_assoc a, ha',
        hRS.add_of_isAddIdempotentElem he]
    calc x = (a' + a) + x := (hRS.add_of_isAddIdempotentElem hidem x).symm
      _ = a' + (a + x) := add_assoc a' a x
      _ = a' + (a + y) := by rw [hxy]
      _ = (a' + a) + y := (add_assoc a' a y).symm
      _ = y := hRS.add_of_isAddIdempotentElem hidem y⟩⟩
  tfae_have 2 → 4 := fun h ↦ by
    let instRG : AddRightGroup S := AddRightGroup.ofIsAddRightGroup ⟨inferInstance, h⟩
    obtain ⟨e, he⟩ := @AddRightGroup.idempotents_nonempty S _ instRG
    exact ⟨@AddRightGroup.groupPart S _ e, @AddRightGroup.idempotentsAddSubsemigroup S _ instRG,
      @AddRightGroup.groupPartAddGroup S _ instRG e he, inferInstance,
      ⟨⟨e, he⟩⟩, @AddRightGroup.isAddRightZeroSemigroup_idempotentsAddSubsemigroup S _ instRG,
      ⟨@AddRightGroup.addEquivProd S _ instRG e he⟩⟩
  tfae_have 4 → 2 := fun ⟨G, E, instG, instE, hneE, hE, ⟨φ⟩⟩ ↦
    (@isAddRightGroup_of_addEquiv_prod S G E _ instG instE hneE hE φ).2
  tfae_finish
end AddSemigroup

end PaperLib
