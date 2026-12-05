module

public import PaperLib.Algebra.NonAssociative.Semibrace.ShelfTwist
public import PaperLib.GroupTheory.Semigroup.RightGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Left Averaging Operators, Semidirect and Zappa--Szép Products, and Conjugation Spindles

Algebraic constructions of right groups, additive right groups, and associated Yang--Baxter
spindles: right groups induced unconditionally by left averaging operators on groups, semidirect
products of right groups with the exact basepoint-shift formula for groupal projections and the
induced semidirect-product isomorphism on groupal parts, Zappa--Szép (matched) products of right
groups, and conjugation spindles on multiplicative and additive right groups together with the
canonical decomposition of their derived braidings.

## Main declarations

- `Group.IsLeftAveragingOp`, `Group.IdempotentEndo.isLeftAveragingOp`, `Group.averagingKer`,
  `Group.LeftAveraging`, `Group.LeftAveraging.inv_map_one_mem_ker`,
  `Group.LeftAveraging.semigroupOfIsLeftAveragingOp`,
  `Group.LeftAveraging.rightGroupOfIsLeftAveragingOp`, `Group.LeftAveraging.instRightGroup`,
  `Group.LeftAveraging.isIdempotentElem_iff`, `Group.LeftAveraging.idemProj_val`,
  `Group.LeftAveraging.groupProj_val`, `Group.LeftAveraging.groupInv_val`,
  `Group.LeftAveraging.groupPart_eq_range` (and `AddGroup` / `AddGroup.LeftAveraging`
  counterparts): left averaging operators and induced averaging right groups.
- `RightGroup.SemidirectProduct`, `RightGroup.SemidirectProduct.instRightGroup`,
  `RightGroup.SemidirectProduct.map_of_isIdempotentElem`,
  `RightGroup.SemidirectProduct.isIdempotentElem_iff`,
  `RightGroup.SemidirectProduct.idemProj_eq`, `RightGroup.SemidirectProduct.groupProj_eq`,
  `RightGroup.SemidirectProduct.groupProj_eq_pair_iff`,
  `RightGroup.SemidirectProduct.exists_groupProj_ne_pair`,
  `RightGroup.SemidirectProduct.groupInv_eq`, `RightGroup.SemidirectProduct.inducedGroupAction`,
  `RightGroup.SemidirectProduct.groupPartMulEquivSemidirectProduct` (and
  `AddRightGroup.SemidirectProduct` counterparts): semidirect products of right groups and exact
  groupal-part structure.
- `RightGroup.MatchedPair`, `RightGroup.MatchedPair.ofSemidirect`,
  `RightGroup.ZappaSzepProduct`, `RightGroup.ZappaSzepProduct.instRightGroup`,
  `RightGroup.ZappaSzepProduct.mulEquivSemidirectProduct`: Zappa--Szép matched pairs and products
  of right groups.
- `RightGroup.ConjSpindle`, `RightGroup.ConjSpindle.instSpindle`,
  `RightGroup.ConjSpindle.act_eq_groupInv_mul`, `RightGroup.ConjSpindle.idemProj_act`,
  `RightGroup.ConjSpindle.groupProj_act`, `RightGroup.ConjSpindle.mapEquiv`,
  `AddRightGroup.ConjSpindle`, `AddRightGroup.ConjSpindle.instSpindle`,
  `AddRightGroup.ConjSpindle.act_eq_groupNeg_add`, `AddRightGroup.ConjSpindle.idemProj_act`,
  `AddRightGroup.ConjSpindle.groupProj_act`, `AddRightGroup.ConjSpindle.mapEquiv`,
  `AddRightGroup.ConjSpindle.derivedBraidingSolEquiv`,
  `AddRightGroup.ConjSpindle.derivedBraiding_conj_eq_prodSol`: conjugation spindles and canonical
  product decomposition of derived braidings.
-/

public section

namespace PaperLib

open scoped Quandles RightGroup AddRightGroup

/-! ### 1. Left Averaging Operators on Groups and Additive Groups -/

namespace Group
/-- A map `φ : G → G` on a multiplicative magma `G` is a *left averaging operator* if
`φ a * φ b = φ (φ a * b)` for all `a, b : G`. -/
@[expose]
def IsLeftAveragingOp {G : Type*} [Mul G] (φ : G → G) : Prop := ∀ a b : G, φ a * φ b = φ (φ a * b)

lemma isLeftAveragingOp_def {G : Type*} [Mul G] (φ : G → G) :
    IsLeftAveragingOp φ = ∀ a b : G, φ a * φ b = φ (φ a * b) := rfl

@[grind =] theorem isLeftAveragingOp_iff {G : Type*} [Mul G] {φ : G → G} :
    IsLeftAveragingOp φ ↔ ∀ a b : G, φ a * φ b = φ (φ a * b) := Iff.rfl

/-- The identity map `id : G → G` on any multiplicative magma is a left averaging operator. -/
theorem isLeftAveragingOp_id {G : Type*} [Mul G] : IsLeftAveragingOp (id : G → G) :=
  fun _ _ ↦ rfl

/-- Every idempotent monoid endomorphism `φ : G →* G` (`φ ∘ φ = φ`) is a left averaging
operator. -/
theorem IdempotentEndo.isLeftAveragingOp {G : Type*} [MulOneClass G] (φ : G →* G)
    (hφ : (φ : G → G) ∘ φ = φ) : IsLeftAveragingOp φ := fun a b ↦ by
  have ha : φ (φ a) = φ a := congrFun hφ a; rw [map_mul, ha]

/-- The averaging kernel `{a : G | φ a = 1}` of a map `φ : G → G`. -/
@[expose] def averagingKer {G : Type*} [One G] (φ : G → G) : Set G := {a | φ a = 1}

lemma averagingKer_def {G : Type*} [One G] (φ : G → G) : averagingKer φ = {a | φ a = 1} := rfl

@[simp, grind =] theorem mem_averagingKer_iff {G : Type*} [One G] {φ : G → G} {a : G} :
    a ∈ averagingKer φ ↔ φ a = 1 := Iff.rfl

/-- Type wrapper equipping `G` with the left-averaging binary operation
`x * y = of (φ x.val * y.val)`. -/
@[ext] structure LeftAveraging (G : Type*) (φ : G → G) where
  /-- Wraps an element of `G` into `Group.LeftAveraging G φ`. -/
  of ::
  /-- Extracts the underlying element of `G`. -/
  val : G
  deriving DecidableEq

namespace LeftAveraging
/-- Canonical bijection `Group.LeftAveraging G φ ≃ G`. -/
@[expose]
def equiv (G : Type*) (φ : G → G) : LeftAveraging G φ ≃ G := ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (G : Type*) (φ : G → G) :
    equiv G φ = ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply {G : Type*} {φ : G → G} (x : LeftAveraging G φ) :
    equiv G φ x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {G : Type*} {φ : G → G} (a : G) :
    (equiv G φ).symm a = of a := rfl

/-- `Finite` instance on `Group.LeftAveraging G φ`. -/
instance instFinite {G : Type*} {φ : G → G} [Finite G] : Finite (LeftAveraging G φ) :=
  Finite.of_equiv G (equiv G φ).symm

/-- `Fintype` instance on `Group.LeftAveraging G φ`. -/
instance instFintype {G : Type*} {φ : G → G} [Fintype G] : Fintype (LeftAveraging G φ) :=
  Fintype.ofEquiv G (equiv G φ).symm

/-- `Nonempty` instance on `Group.LeftAveraging G φ`. -/
instance instNonempty {G : Type*} {φ : G → G} [Nonempty G] : Nonempty (LeftAveraging G φ) :=
  Nonempty.map of (inferInstance : Nonempty G)

/-- `Nontrivial` instance on `Group.LeftAveraging G φ`. -/
instance instNontrivial {G : Type*} {φ : G → G} [Nontrivial G] : Nontrivial (LeftAveraging G φ) :=
  (equiv G φ).symm.injective.nontrivial

/-- `Subsingleton` instance on `Group.LeftAveraging G φ`. -/
instance instSubsingleton {G : Type*} {φ : G → G} [Subsingleton G] :
    Subsingleton (LeftAveraging G φ) := (equiv G φ).injective.subsingleton

/-- Induced left-averaging multiplication `x * y = of (φ x.val * y.val)` on
`Group.LeftAveraging G φ`. -/
instance instMul {G : Type*} [Mul G] (φ : G → G) : Mul (LeftAveraging G φ) where
  mul x y := of (φ x.val * y.val)

lemma mul_def {G : Type*} [Mul G] {φ : G → G} (x y : LeftAveraging G φ) :
    x * y = of (φ x.val * y.val) := rfl

@[simp, grind =] theorem val_mul {G : Type*} [Mul G] {φ : G → G} (x y : LeftAveraging G φ) :
    (x * y).val = φ x.val * y.val := rfl

/-- For every left averaging operator `φ` on a group `G`, `(φ 1)⁻¹` lies in the averaging kernel
`{a | φ a = 1}` unconditionally. -/
theorem inv_map_one_mem_ker {G : Type*} [Group G] {φ : G → G} (hφ : IsLeftAveragingOp φ) :
    φ (φ 1)⁻¹ = 1 := by
  have h : φ 1 * φ (φ 1)⁻¹ = φ 1 * 1 := by rw [hφ 1 (φ 1)⁻¹, mul_inv_cancel, mul_one]
  exact mul_left_cancel h

/-- The averaging kernel `Group.averagingKer φ` of any left averaging operator on a group `G` is
nonempty. -/
theorem averagingKer_nonempty {G : Type*} [Group G] {φ : G → G} (hφ : IsLeftAveragingOp φ) :
    (averagingKer φ).Nonempty := ⟨(φ 1)⁻¹, inv_map_one_mem_ker hφ⟩

/-- Explicit `Semigroup` structure on `Group.LeftAveraging G φ` from `Group.IsLeftAveragingOp φ`. -/
@[expose, instance_reducible] def semigroupOfIsLeftAveragingOp {G : Type*} [Semigroup G] {φ : G → G}
    (hφ : IsLeftAveragingOp φ) : Semigroup (LeftAveraging G φ) where
  mul_assoc x y z := LeftAveraging.ext <| by
    change φ (φ x.val * y.val) * z.val = φ x.val * (φ y.val * z.val)
    rw [← hφ x.val y.val, mul_assoc]

/-- `Semigroup` instance on `Group.LeftAveraging G φ` given `[Fact (Group.IsLeftAveragingOp φ)]`. -/
instance instSemigroup {G : Type*} [Semigroup G] (φ : G → G) [Fact (IsLeftAveragingOp φ)] :
    Semigroup (LeftAveraging G φ) := semigroupOfIsLeftAveragingOp Fact.out

/-- Explicit `RightGroup` structure on `Group.LeftAveraging G φ` from `Group.IsLeftAveragingOp φ`
on a group `G`, with left division `ldiv a b = of ((φ a.val)⁻¹ * b.val)`. -/
@[expose, instance_reducible] def rightGroupOfIsLeftAveragingOp {G : Type*} [Group G] {φ : G → G}
    (hφ : IsLeftAveragingOp φ) :
    @RightGroup (LeftAveraging G φ) (semigroupOfIsLeftAveragingOp hφ) :=
  @RightGroup.mk (LeftAveraging G φ) (semigroupOfIsLeftAveragingOp hφ)
    (fun a b ↦ of ((φ a.val)⁻¹ * b.val))
    (fun a b ↦ LeftAveraging.ext (mul_inv_cancel_left (φ a.val) b.val))
    (fun a b ↦ LeftAveraging.ext (inv_mul_cancel_left (φ a.val) b.val))
    ⟨of 1⟩

/-- `RightGroup` instance on `Group.LeftAveraging G φ` given `[Group G]` and
`[Fact (Group.IsLeftAveragingOp φ)]`. -/
instance instRightGroup {G : Type*} [Group G] (φ : G → G) [Fact (IsLeftAveragingOp φ)] :
    RightGroup (LeftAveraging G φ) :=
  rightGroupOfIsLeftAveragingOp (Fact.out (p := IsLeftAveragingOp φ))

/-- An element `x : Group.LeftAveraging G φ` is idempotent if and only if `φ x.val = 1`. -/
@[simp, grind =] theorem isIdempotentElem_iff {G : Type*} [Group G] {φ : G → G}
    {x : LeftAveraging G φ} : IsIdempotentElem x ↔ φ x.val = 1 := by
  rw [IsIdempotentElem, LeftAveraging.ext_iff, val_mul]
  exact ⟨fun h ↦ mul_right_cancel (h.trans (one_mul x.val).symm), fun h ↦ by rw [h, one_mul]⟩

section RightGroupAPI
variable {G : Type*} [Group G] {φ : G → G} [Fact (IsLeftAveragingOp φ)]
@[simp, grind =] theorem val_ldiv (a b : LeftAveraging G φ) :
    (LeftQuasigroup.ldiv a b).val = (φ a.val)⁻¹ * b.val := rfl

/-- Underlying value `(RightGroup.idemProj x).val = (φ x.val)⁻¹ * x.val` of the canonical
idempotent projection in `Group.LeftAveraging G φ`. -/
@[simp, grind =] theorem idemProj_val (x : LeftAveraging G φ) :
    (RightGroup.idemProj x).val = (φ x.val)⁻¹ * x.val := rfl

/-- Underlying value `(RightGroup.groupProj e x).val = φ x.val * e.val` of the groupal projection
in `Group.LeftAveraging G φ`. -/
theorem groupProj_val (e x : LeftAveraging G φ) :
    (RightGroup.groupProj e x).val = φ x.val * e.val := rfl

/-- Underlying value `(RightGroup.groupInv e x).val = (φ x.val)⁻¹ * e.val` of the groupal inverse
in `Group.LeftAveraging G φ`. -/
@[simp, grind =] theorem groupInv_val (e x : LeftAveraging G φ) :
    (RightGroup.groupInv e x).val = (φ x.val)⁻¹ * e.val := rfl

/-- The groupal part `RightGroup.groupPart e` in `Group.LeftAveraging G φ` equals the range of
`a ↦ of (φ a * e.val)`. -/
theorem groupPart_eq_range (e : LeftAveraging G φ) :
    RightGroup.groupPart e = Set.range (fun a : G ↦ of (φ a * e.val)) := by
  ext y; simp only [RightGroup.groupPart_def, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨a, ha⟩ ↦ ⟨of a, ha⟩⟩

/-- Canonical factorization `of (φ a * e) * of ((φ a)⁻¹ * a) = of a` in `Group.LeftAveraging G φ`
for any `e` in the averaging kernel (`φ e = 1`). -/
theorem mul_factorization {e : G} (he : φ e = 1) (a : G) :
    of (φ := φ) (φ a * e) * of ((φ a)⁻¹ * a) = of a := by
  have hφ : IsLeftAveragingOp φ := Fact.out
  exact LeftAveraging.ext <| by
    change φ (φ a * e) * ((φ a)⁻¹ * a) = a; rw [← hφ a e, he, mul_one, mul_inv_cancel_left]
end RightGroupAPI
end LeftAveraging
end Group

namespace AddGroup
/-- A map `φ : G → G` on an additive magma `G` is an *additive left averaging operator* if
`φ a + φ b = φ (φ a + b)` for all `a, b : G`. -/
@[expose]
def IsLeftAveragingOp {G : Type*} [Add G] (φ : G → G) : Prop := ∀ a b : G, φ a + φ b = φ (φ a + b)

lemma isLeftAveragingOp_def {G : Type*} [Add G] (φ : G → G) :
    IsLeftAveragingOp φ = ∀ a b : G, φ a + φ b = φ (φ a + b) := rfl

@[grind =] theorem isLeftAveragingOp_iff {G : Type*} [Add G] {φ : G → G} :
    IsLeftAveragingOp φ ↔ ∀ a b : G, φ a + φ b = φ (φ a + b) := Iff.rfl

/-- The identity map `id : G → G` on any additive magma is an additive left averaging operator. -/
theorem isLeftAveragingOp_id {G : Type*} [Add G] : IsLeftAveragingOp (id : G → G) :=
  fun _ _ ↦ rfl

/-- Every idempotent additive monoid endomorphism `φ : G →+ G` (`φ ∘ φ = φ`) is an additive left
averaging operator. -/
theorem IdempotentEndo.isLeftAveragingOp {G : Type*} [AddZeroClass G] (φ : G →+ G)
    (hφ : (φ : G → G) ∘ φ = φ) : IsLeftAveragingOp φ := fun a b ↦ by
  have ha : φ (φ a) = φ a := congrFun hφ a; rw [map_add, ha]

/-- The additive averaging kernel `{a : G | φ a = 0}` of a map `φ : G → G`. -/
@[expose] def averagingKer {G : Type*} [Zero G] (φ : G → G) : Set G := {a | φ a = 0}

lemma averagingKer_def {G : Type*} [Zero G] (φ : G → G) : averagingKer φ = {a | φ a = 0} := rfl

@[simp, grind =] theorem mem_averagingKer_iff {G : Type*} [Zero G] {φ : G → G} {a : G} :
    a ∈ averagingKer φ ↔ φ a = 0 := Iff.rfl

/-- Type wrapper equipping `G` with the additive left-averaging operation
`x + y = of (φ x.val + y.val)`. -/
@[ext] structure LeftAveraging (G : Type*) (φ : G → G) where
  /-- Wraps an element of `G` into `AddGroup.LeftAveraging G φ`. -/
  of ::
  /-- Extracts the underlying element of `G`. -/
  val : G
  deriving DecidableEq

namespace LeftAveraging
/-- Canonical bijection `AddGroup.LeftAveraging G φ ≃ G`. -/
@[expose]
def equiv (G : Type*) (φ : G → G) : LeftAveraging G φ ≃ G := ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (G : Type*) (φ : G → G) :
    equiv G φ = ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply {G : Type*} {φ : G → G} (x : LeftAveraging G φ) :
    equiv G φ x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {G : Type*} {φ : G → G} (a : G) :
    (equiv G φ).symm a = of a := rfl

/-- `Finite` instance on `AddGroup.LeftAveraging G φ`. -/
instance instFinite {G : Type*} {φ : G → G} [Finite G] : Finite (LeftAveraging G φ) :=
  Finite.of_equiv G (equiv G φ).symm

/-- `Fintype` instance on `AddGroup.LeftAveraging G φ`. -/
instance instFintype {G : Type*} {φ : G → G} [Fintype G] : Fintype (LeftAveraging G φ) :=
  Fintype.ofEquiv G (equiv G φ).symm

/-- `Nonempty` instance on `AddGroup.LeftAveraging G φ`. -/
instance instNonempty {G : Type*} {φ : G → G} [Nonempty G] : Nonempty (LeftAveraging G φ) :=
  Nonempty.map of (inferInstance : Nonempty G)

/-- `Nontrivial` instance on `AddGroup.LeftAveraging G φ`. -/
instance instNontrivial {G : Type*} {φ : G → G} [Nontrivial G] : Nontrivial (LeftAveraging G φ) :=
  (equiv G φ).symm.injective.nontrivial

/-- `Subsingleton` instance on `AddGroup.LeftAveraging G φ`. -/
instance instSubsingleton {G : Type*} {φ : G → G} [Subsingleton G] :
    Subsingleton (LeftAveraging G φ) := (equiv G φ).injective.subsingleton

/-- Induced additive left-averaging law `x + y = of (φ x.val + y.val)` on
`AddGroup.LeftAveraging G φ`. -/
instance instAdd {G : Type*} [Add G] (φ : G → G) : Add (LeftAveraging G φ) where
  add x y := of (φ x.val + y.val)

lemma add_def {G : Type*} [Add G] {φ : G → G} (x y : LeftAveraging G φ) :
    x + y = of (φ x.val + y.val) := rfl

@[simp, grind =] theorem val_add {G : Type*} [Add G] {φ : G → G} (x y : LeftAveraging G φ) :
    (x + y).val = φ x.val + y.val := rfl

/-- For every additive left averaging operator `φ` on an additive group `G`, `-φ 0` lies in the
averaging kernel `{a | φ a = 0}` unconditionally. -/
theorem neg_map_zero_mem_ker {G : Type*} [AddGroup G] {φ : G → G} (hφ : IsLeftAveragingOp φ) :
    φ (-φ 0) = 0 := by
  have h : φ 0 + φ (-φ 0) = φ 0 + 0 := by rw [hφ 0 (-φ 0), add_neg_cancel, add_zero]
  exact add_left_cancel h

/-- The additive averaging kernel `AddGroup.averagingKer φ` of any left averaging operator on an
additive group `G` is nonempty. -/
theorem averagingKer_nonempty {G : Type*} [AddGroup G] {φ : G → G} (hφ : IsLeftAveragingOp φ) :
    (averagingKer φ).Nonempty := ⟨-φ 0, neg_map_zero_mem_ker hφ⟩

/-- Explicit `AddSemigroup` structure on `AddGroup.LeftAveraging G φ` from
`AddGroup.IsLeftAveragingOp φ`. -/
@[expose, instance_reducible] def addSemigroupOfIsLeftAveragingOp {G : Type*} [AddSemigroup G]
    {φ : G → G} (hφ : IsLeftAveragingOp φ) : AddSemigroup (LeftAveraging G φ) where
  add_assoc x y z := LeftAveraging.ext <| by
    change φ (φ x.val + y.val) + z.val = φ x.val + (φ y.val + z.val)
    rw [← hφ x.val y.val, add_assoc]

/-- `AddSemigroup` instance on `AddGroup.LeftAveraging G φ` given
`[Fact (AddGroup.IsLeftAveragingOp φ)]`. -/
instance instAddSemigroup {G : Type*} [AddSemigroup G] (φ : G → G)
    [Fact (IsLeftAveragingOp φ)] : AddSemigroup (LeftAveraging G φ) :=
  addSemigroupOfIsLeftAveragingOp Fact.out

/-- Explicit `AddRightGroup` structure on `AddGroup.LeftAveraging G φ` from
`AddGroup.IsLeftAveragingOp φ` on an additive group `G`, with
`addLdiv a b = of (-φ a.val + b.val)`. -/
@[expose, instance_reducible]
def addRightGroupOfIsLeftAveragingOp {G : Type*} [AddGroup G] {φ : G → G}
    (hφ : IsLeftAveragingOp φ) :
    @AddRightGroup (LeftAveraging G φ) (addSemigroupOfIsLeftAveragingOp hφ) :=
  @AddRightGroup.mk (LeftAveraging G φ) (addSemigroupOfIsLeftAveragingOp hφ)
    (fun a b ↦ of (-φ a.val + b.val))
    (fun a b ↦ LeftAveraging.ext (add_neg_cancel_left (φ a.val) b.val))
    (fun a b ↦ LeftAveraging.ext (neg_add_cancel_left (φ a.val) b.val))
    ⟨of 0⟩

/-- `AddRightGroup` instance on `AddGroup.LeftAveraging G φ` given `[AddGroup G]` and
`[Fact (AddGroup.IsLeftAveragingOp φ)]`. -/
instance instAddRightGroup {G : Type*} [AddGroup G] (φ : G → G) [Fact (IsLeftAveragingOp φ)] :
    AddRightGroup (LeftAveraging G φ) :=
  addRightGroupOfIsLeftAveragingOp (Fact.out (p := IsLeftAveragingOp φ))

/-- An element `x : AddGroup.LeftAveraging G φ` is additively idempotent iff `φ x.val = 0`. -/
theorem isAddIdempotentElem_iff {G : Type*} [AddGroup G] {φ : G → G}
    {x : LeftAveraging G φ} : IsAddIdempotentElem x ↔ φ x.val = 0 := by
  rw [_root_.isAddIdempotentElem_iff, LeftAveraging.ext_iff, val_add]
  exact ⟨fun h ↦ add_right_cancel (h.trans (zero_add x.val).symm), fun h ↦ by rw [h, zero_add]⟩

section AddRightGroupAPI
variable {G : Type*} [AddGroup G] {φ : G → G} [Fact (IsLeftAveragingOp φ)]
@[simp, grind =] theorem val_addLdiv (a b : LeftAveraging G φ) :
    (AddRightGroup.addLdiv a b).val = -φ a.val + b.val := rfl

/-- Underlying value `(AddRightGroup.idemProj x).val = -φ x.val + x.val` of the canonical
idempotent projection in `AddGroup.LeftAveraging G φ`. -/
@[simp, grind =] theorem idemProj_val (x : LeftAveraging G φ) :
    (AddRightGroup.idemProj x).val = -φ x.val + x.val := rfl

/-- Underlying value `(AddRightGroup.groupProj e x).val = φ x.val + e.val` of the groupal
projection in `AddGroup.LeftAveraging G φ`. -/
theorem groupProj_val (e x : LeftAveraging G φ) :
    (AddRightGroup.groupProj e x).val = φ x.val + e.val := rfl

/-- Underlying value `(AddRightGroup.groupNeg e x).val = -φ x.val + e.val` of the groupal negation
in `AddGroup.LeftAveraging G φ`. -/
@[simp, grind =] theorem groupNeg_val (e x : LeftAveraging G φ) :
    (AddRightGroup.groupNeg e x).val = -φ x.val + e.val := rfl

/-- The additive groupal part `AddRightGroup.groupPart e` in `AddGroup.LeftAveraging G φ` equals
the range of `a ↦ of (φ a + e.val)`. -/
theorem groupPart_eq_range (e : LeftAveraging G φ) :
    AddRightGroup.groupPart e = Set.range (fun a : G ↦ of (φ a + e.val)) := by
  ext y; simp only [AddRightGroup.groupPart_def, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨a, ha⟩ ↦ ⟨of a, ha⟩⟩
end AddRightGroupAPI
end LeftAveraging
end AddGroup

/-! ### 2. Semidirect Products of Right Groups and Additive Right Groups -/

namespace RightGroup
/-- The semidirect product $B \rtimes_\sigma C$ of right groups `B` and `C` along a semigroup
homomorphism `σ : C →ₙ* MulAut B`, with multiplication
`⟨a, u⟩ * ⟨b, v⟩ = ⟨a * σ u b, u * v⟩`. -/
@[ext] structure SemidirectProduct {B C :
    Type*} [Semigroup B] [RightGroup B] [Semigroup C] [RightGroup C]
    (σ : C →ₙ* MulAut B) where
  /-- Left coordinate in `B`. -/
  left : B
  /-- Right coordinate in `C`. -/
  right : C
  deriving DecidableEq

namespace SemidirectProduct
section Basic
variable {B C : Type*} [Semigroup B] [RightGroup B] [Semigroup C] [RightGroup C]
/-- Canonical bijection `RightGroup.SemidirectProduct σ ≃ B × C`. -/
@[expose] def equivProd (σ : C →ₙ* MulAut B) : SemidirectProduct σ ≃ B × C :=
  ⟨fun p ↦ (p.left, p.right), fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

lemma equivProd_def (σ : C →ₙ* MulAut B) :
    equivProd σ =
      ⟨fun p ↦ (p.left, p.right), fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equivProd_apply {σ : C →ₙ* MulAut B} (p : SemidirectProduct σ) :
    equivProd σ p = (p.left, p.right) := rfl

@[simp, grind =] theorem equivProd_symm_apply {σ : C →ₙ* MulAut B} (q : B × C) :
    (equivProd σ).symm q = ⟨q.1, q.2⟩ := rfl

/-- `Finite` instance on `RightGroup.SemidirectProduct σ`. -/
instance instFinite {σ : C →ₙ* MulAut B} [Finite B] [Finite C] : Finite (SemidirectProduct σ) :=
  Finite.of_equiv (B × C) (equivProd σ).symm

/-- `Fintype` instance on `RightGroup.SemidirectProduct σ`. -/
instance instFintype {σ : C →ₙ* MulAut B} [Fintype B] [Fintype C] :
    Fintype (SemidirectProduct σ) := Fintype.ofEquiv (B × C) (equivProd σ).symm

/-- `Nonempty` instance on `RightGroup.SemidirectProduct σ`. -/
instance instNonempty {σ : C →ₙ* MulAut B} : Nonempty (SemidirectProduct σ) :=
  Nonempty.map (equivProd σ).symm inferInstance

/-- `Nontrivial` instance on `RightGroup.SemidirectProduct σ` whenever `B × C` is nontrivial. -/
instance instNontrivial {σ : C →ₙ* MulAut B} [Nontrivial (B × C)] :
    Nontrivial (SemidirectProduct σ) := (equivProd σ).symm.injective.nontrivial

/-- `Subsingleton` instance on `RightGroup.SemidirectProduct σ`. -/
instance instSubsingleton {σ : C →ₙ* MulAut B} [Subsingleton B] [Subsingleton C] :
    Subsingleton (SemidirectProduct σ) := (equivProd σ).injective.subsingleton

/-- `Semigroup` structure on `RightGroup.SemidirectProduct σ` with
`⟨a, u⟩ * ⟨b, v⟩ = ⟨a * σ u b, u * v⟩`. -/
instance instSemigroup {σ : C →ₙ* MulAut B} : Semigroup (SemidirectProduct σ) where
  mul x y := ⟨x.left * σ x.right y.left, x.right * y.right⟩
  mul_assoc x y z := SemidirectProduct.ext
    (by
      change (x.left * σ x.right y.left) * σ (x.right * y.right) z.left =
        x.left * σ x.right (y.left * σ y.right z.left)
      rw [map_mul σ, MulAut.mul_apply, mul_assoc, ← map_mul (σ x.right)])
    (mul_assoc x.right y.right z.right)

/-- `RightGroup` structure on `RightGroup.SemidirectProduct σ` with
`ldiv ⟨a, u⟩ ⟨b, v⟩ = ⟨(σ u).symm (ldiv a b), ldiv u v⟩`. -/
instance instRightGroup {σ : C →ₙ* MulAut B} : RightGroup (SemidirectProduct σ) where
  ldiv x y := ⟨(σ x.right).symm (LeftQuasigroup.ldiv x.left y.left),
    LeftQuasigroup.ldiv x.right y.right⟩
  mul_ldiv_cancel x y := SemidirectProduct.ext
    (by
      change x.left * σ x.right ((σ x.right).symm (LeftQuasigroup.ldiv x.left y.left)) = y.left
      rw [MulEquiv.apply_symm_apply, LeftQuasigroup.mul_ldiv_cancel])
    (LeftQuasigroup.mul_ldiv_cancel x.right y.right)
  ldiv_mul_cancel x y := SemidirectProduct.ext
    (by
      change (σ x.right).symm (LeftQuasigroup.ldiv x.left (x.left * σ x.right y.left)) = y.left
      rw [LeftQuasigroup.ldiv_mul_cancel, MulEquiv.symm_apply_apply])
    (LeftQuasigroup.ldiv_mul_cancel x.right y.right)
  nonempty' := inferInstance

section Operations
variable {σ : C →ₙ* MulAut B}
lemma mul_def (x y : SemidirectProduct σ) :
    x * y = ⟨x.left * σ x.right y.left, x.right * y.right⟩ := rfl

@[simp, grind =] theorem mul_left (x y : SemidirectProduct σ) :
    (x * y).left = x.left * σ x.right y.left := rfl

@[simp, grind =] theorem mul_right (x y : SemidirectProduct σ) :
    (x * y).right = x.right * y.right := rfl

lemma ldiv_def (x y : SemidirectProduct σ) :
    LeftQuasigroup.ldiv x y =
      ⟨(σ x.right).symm (LeftQuasigroup.ldiv x.left y.left),
        LeftQuasigroup.ldiv x.right y.right⟩ := rfl

@[simp, grind =] theorem ldiv_left (x y : SemidirectProduct σ) :
    (LeftQuasigroup.ldiv x y).left = (σ x.right).symm (LeftQuasigroup.ldiv x.left y.left) := rfl

@[simp, grind =] theorem ldiv_right (x y : SemidirectProduct σ) :
    (LeftQuasigroup.ldiv x y).right = LeftQuasigroup.ldiv x.right y.right := rfl

/-- Every idempotent `f : C` acts trivially under a semigroup homomorphism `σ : C →ₙ* MulAut B`. -/
theorem map_of_isIdempotentElem {f : C} (hf : IsIdempotentElem f) : σ f = 1 :=
  mul_left_cancel (a := σ f) (by rw [← map_mul, hf.eq, mul_one])

/-- For any idempotent `eC : C`, `σ (u * eC) = σ u` for all `u : C`. -/
theorem map_groupProj {eC : C} (heC : IsIdempotentElem eC) (u : C) : σ (u * eC) = σ u := by
  conv_rhs => rw [← groupProj_mul_idemProj heC u, map_mul,
    map_of_isIdempotentElem (isIdempotentElem_idemProj u), mul_one]

/-- An element `p : RightGroup.SemidirectProduct σ` is idempotent iff both `p.left` and `p.right`
are idempotent. -/
@[simp, grind =] theorem isIdempotentElem_iff {p : SemidirectProduct σ} :
    IsIdempotentElem p ↔ IsIdempotentElem p.left ∧ IsIdempotentElem p.right := by
  rw [IsIdempotentElem, SemidirectProduct.ext_iff, mul_left, mul_right]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rw [map_of_isIdempotentElem hr, MulAut.one_apply] at hl; exact ⟨hl, hr⟩
  · rw [map_of_isIdempotentElem hr, MulAut.one_apply]; exact ⟨hl, hr⟩

/-- Explicit formula for the canonical idempotent projection in `RightGroup.SemidirectProduct σ`. -/
theorem idemProj_eq (p : SemidirectProduct σ) :
    idemProj p = ⟨(σ p.right).symm (idemProj p.left), idemProj p.right⟩ := rfl

@[simp, grind =] theorem left_idemProj (p : SemidirectProduct σ) :
    (idemProj p).left = (σ p.right).symm (idemProj p.left) := rfl

@[simp, grind =] theorem right_idemProj (p : SemidirectProduct σ) :
    (idemProj p).right = idemProj p.right := rfl

/-- Exact groupal projection formula in `RightGroup.SemidirectProduct σ` relative to `(eB, eC)` for
idempotent `eB : B`: `p * ⟨eB, eC⟩ = ⟨(p.left * eB) * σ p.right eB, p.right * eC⟩`. -/
theorem groupProj_eq {eB : B} {eC : C} (heB : IsIdempotentElem eB) (p : SemidirectProduct σ) :
    p * ⟨eB, eC⟩ = ⟨(p.left * eB) * σ p.right eB, p.right * eC⟩ :=
  SemidirectProduct.ext (mul_assoc_idempotent heB p.left (σ p.right eB)).symm rfl

/-- Exact groupal projection formula in terms of `(p.right * eC)` when both `eB` and `eC` are
idempotent. -/
theorem groupProj_eq_of_idempotents {eB : B} {eC : C} (heB : IsIdempotentElem eB)
    (heC : IsIdempotentElem eC) (p : SemidirectProduct σ) :
    p * ⟨eB, eC⟩ = ⟨(p.left * eB) * σ (p.right * eC) eB, p.right * eC⟩ := by
  rw [map_groupProj heC, groupProj_eq heB]

/-- Necessary and sufficient condition for the groupal projection in
`RightGroup.SemidirectProduct σ` to split coordinatewise as `⟨p.left * eB, p.right * eC⟩`: `σ u`
fixes `eB` for every `u : C`. -/
theorem groupProj_eq_pair_iff {eB : B} {eC : C} (heB : IsIdempotentElem eB) :
    (∀ p : SemidirectProduct σ, p * ⟨eB, eC⟩ = ⟨p.left * eB, p.right * eC⟩) ↔
      ∀ u : C, σ u eB = eB := by
  refine ⟨fun h u ↦ ?_, fun hu p ↦ SemidirectProduct.ext (by rw [mul_left, hu p.right]) rfl⟩
  simpa only [mul_left, mul_of_isIdempotentElem heB, heB.eq] using congrArg left (h ⟨eB, u⟩)

/-- Explicit formula for the groupal inverse in `RightGroup.SemidirectProduct σ`. -/
theorem groupInv_eq (eB : B) (eC : C) (p : SemidirectProduct σ) :
    groupInv (⟨eB, eC⟩ : SemidirectProduct σ) p =
      ⟨(σ p.right).symm (groupInv eB p.left), groupInv eC p.right⟩ := rfl

@[simp, grind =] theorem left_groupInv (eB : B) (eC : C) (p : SemidirectProduct σ) :
    (groupInv (⟨eB, eC⟩ : SemidirectProduct σ) p).left =
      (σ p.right).symm (groupInv eB p.left) := rfl

@[simp, grind =] theorem right_groupInv (eB : B) (eC : C) (p : SemidirectProduct σ) :
    (groupInv (⟨eB, eC⟩ : SemidirectProduct σ) p).right = groupInv eC p.right := rfl
end Operations

/-- Induced group action `groupPart eC →* MulAut (groupPart eB)` of `σ : C →ₙ* MulAut B`, sending
`w ∈ C eC` to `x ↦ σ w x * eB`. -/
@[expose] def inducedGroupAction (σ : C →ₙ* MulAut B) {eB : B} {eC : C}
    (heB : IsIdempotentElem eB) (heC : IsIdempotentElem eC) [Fact (IsIdempotentElem eC)] :
    groupPart eC →* MulAut (groupPart eB) where
  toFun w := (autMulEquiv heB (σ w.1)).1
  map_one' := by
    have h1 : ((1 : groupPart eC) : C) = eC := rfl
    rw [h1, map_of_isIdempotentElem heC, map_one]; rfl
  map_mul' w₁ w₂ := by
    change (autMulEquiv heB (σ (w₁.1 * w₂.1))).1 =
      (autMulEquiv heB (σ w₁.1)).1 * (autMulEquiv heB (σ w₂.1)).1
    rw [map_mul σ, map_mul (autMulEquiv heB)]; rfl

@[simp, grind =] theorem coe_inducedGroupAction_apply (σ : C →ₙ* MulAut B) {eB : B} {eC : C}
    (heB : IsIdempotentElem eB) (heC : IsIdempotentElem eC) [Fact (IsIdempotentElem eC)]
    (w : groupPart eC) (x : groupPart eB) :
    ((inducedGroupAction σ heB heC w x : groupPart eB) : B) = σ w.1 x.1 * eB := rfl

/-- Canonical group isomorphism `(B eB) ⋊[inducedGroupAction σ heB heC] (C eC) ≃*
(B ⋊_σ C) ⟨eB, eC⟩` sending `⟨x, w⟩ ↦ ⟨x * σ w eB, w⟩` with inverse `⟨y, w⟩ ↦ ⟨y * eB, w⟩`. -/
@[expose] def groupPartMulEquivSemidirectProduct (σ : C →ₙ* MulAut B) {eB : B} {eC : C}
    (heB : IsIdempotentElem eB) (heC : IsIdempotentElem eC)
    [Fact (IsIdempotentElem eB)] [Fact (IsIdempotentElem eC)] :
    (groupPart eB) ⋊[inducedGroupAction σ heB heC] (groupPart eC) ≃*
      groupPart (⟨eB, eC⟩ : SemidirectProduct σ) where
  toFun q :=
    ⟨⟨q.left.1 * σ q.right.1 eB, q.right.1⟩,
      (mem_groupPart_iff (isIdempotentElem_iff.mpr ⟨heB, heC⟩)).mpr <|
        SemidirectProduct.ext (by rw [mul_left, mul_assoc, (heB.map (σ q.right.1)).eq])
          ((mem_groupPart_iff heC).mp q.right.2)⟩
  invFun y :=
    ⟨⟨y.1.left * eB, groupProj_mem_groupPart eB y.1.left⟩,
      ⟨y.1.right, (mem_groupPart_iff heC).mpr <|
        congrArg right ((mem_groupPart_iff (isIdempotentElem_iff.mpr ⟨heB, heC⟩)).mp y.2)⟩⟩
  left_inv q := by
    refine _root_.SemidirectProduct.ext (Subtype.ext ?_) (Subtype.ext rfl); dsimp only
    rw [mul_assoc, mul_of_isIdempotentElem (heB.map (σ q.right.1)),
      (mem_groupPart_iff heB).mp q.left.2]
  right_inv y := by
    have hy := (mem_groupPart_iff (isIdempotentElem_iff.mpr ⟨heB, heC⟩)).mp y.2
    refine Subtype.ext (SemidirectProduct.ext ?_ rfl); dsimp only
    rw [mul_assoc_idempotent heB]; exact congrArg left hy
  map_mul' q₁ q₂ := by
    refine Subtype.ext (SemidirectProduct.ext ?_ rfl)
    change ((q₁.left.1 * (σ q₁.right.1 q₂.left.1 * eB)) * σ (q₁.right.1 * q₂.right.1) eB) =
      (q₁.left.1 * σ q₁.right.1 eB) * σ q₁.right.1 (q₂.left.1 * σ q₂.right.1 eB)
    rw [mul_assoc, mul_assoc_idempotent heB (σ q₁.right.1 q₂.left.1), map_mul σ, MulAut.mul_apply,
      ← map_mul (σ q₁.right.1),
      (mul_assoc_idempotent (heB.map (σ q₁.right.1)) q₁.left.1 _).symm]

@[simp, grind =] theorem coe_groupPartMulEquivSemidirectProduct_apply (σ : C →ₙ* MulAut B)
    {eB : B} {eC : C} (heB : IsIdempotentElem eB) (heC : IsIdempotentElem eC)
    [Fact (IsIdempotentElem eB)] [Fact (IsIdempotentElem eC)]
    (q : (groupPart eB) ⋊[inducedGroupAction σ heB heC] (groupPart eC)) :
    ((groupPartMulEquivSemidirectProduct σ heB heC q :
      groupPart (⟨eB, eC⟩ : SemidirectProduct σ)) : SemidirectProduct σ) =
      ⟨q.left.1 * σ q.right.1 eB, q.right.1⟩ := rfl

@[simp, grind =] theorem groupPartMulEquivSemidirectProduct_symm_left_coe (σ : C →ₙ* MulAut B)
    {eB : B} {eC : C} (heB : IsIdempotentElem eB) (heC : IsIdempotentElem eC)
    [Fact (IsIdempotentElem eB)] [Fact (IsIdempotentElem eC)]
    (y : groupPart (⟨eB, eC⟩ : SemidirectProduct σ)) :
    (((groupPartMulEquivSemidirectProduct σ heB heC).symm y).left : B) = y.1.left * eB := rfl

@[simp, grind =] theorem groupPartMulEquivSemidirectProduct_symm_right_coe (σ : C →ₙ* MulAut B)
    {eB : B} {eC : C} (heB : IsIdempotentElem eB) (heC : IsIdempotentElem eC)
    [Fact (IsIdempotentElem eB)] [Fact (IsIdempotentElem eC)]
    (y : groupPart (⟨eB, eC⟩ : SemidirectProduct σ)) :
    (((groupPartMulEquivSemidirectProduct σ heB heC).symm y).right : C) = y.1.right := rfl
end Basic

/-- Concrete `[Nontrivial]` counterexample on `Semigroup.RightZeroSemigroup Bool` and
`Multiplicative (ZMod 2)`: when `σ` swaps `false` and `true` on the non-identity element of
`Multiplicative (ZMod 2)`, the groupal projection `p * ⟨eB, eC⟩` does not equal
`⟨p.left * eB, p.right * eC⟩`. -/
theorem exists_groupProj_ne_pair :
    ∃ (σ : Multiplicative (ZMod 2) →ₙ* MulAut (Semigroup.RightZeroSemigroup Bool))
      (eB : Semigroup.RightZeroSemigroup Bool) (eC : Multiplicative (ZMod 2))
      (p : SemidirectProduct σ),
      IsIdempotentElem eB ∧ IsIdempotentElem eC ∧
        p * ⟨eB, eC⟩ ≠ ⟨p.left * eB, p.right * eC⟩ := by
  let swapAut : MulAut (Semigroup.RightZeroSemigroup Bool) :=
    { toFun := fun x ↦ ⟨!x.val⟩, invFun := fun x ↦ ⟨!x.val⟩
      left_inv := fun x ↦ by ext; exact Bool.not_not x.val
      right_inv := fun x ↦ by ext; exact Bool.not_not x.val, map_mul' := fun _ _ ↦ rfl }
  have hswap_sq : swapAut * swapAut = 1 := MulEquiv.ext fun x ↦ by ext; exact Bool.not_not x.val
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let σ : Multiplicative (ZMod 2) →ₙ* MulAut (Semigroup.RightZeroSemigroup Bool) :=
    { toFun := fun u ↦ if u.toAdd = 0 then 1 else swapAut
      map_mul' := fun u v ↦ by
        change (if u.toAdd + v.toAdd = 0 then 1 else swapAut) =
          (if u.toAdd = 0 then 1 else swapAut) * (if v.toAdd = 0 then 1 else swapAut)
        rcases hz2 u.toAdd with hu | hu <;> rcases hz2 v.toAdd with hv | hv
        · rw [hu, hv, add_zero, ite_eq_left rfl, mul_one]
        · rw [hu, hv, zero_add, ite_eq_left rfl, ite_eq_right one_ne_zero, one_mul]
        · rw [hu, hv, add_zero, ite_eq_left rfl, ite_eq_right one_ne_zero, mul_one]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [hu, hv, h11, ite_eq_left rfl, ite_eq_right one_ne_zero, hswap_sq] }
  refine ⟨σ, ⟨false⟩, 1, ⟨⟨false⟩, Multiplicative.ofAdd 1⟩, rfl, mul_one 1, fun h ↦ ?_⟩
  have hl : (⟨⟨false⟩, Multiplicative.ofAdd 1⟩ *
      (⟨⟨false⟩, 1⟩ : SemidirectProduct σ)).left.val = true := by
    rw [mul_left]
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd ≠ 0 := one_ne_zero
    change ((⟨false⟩ : Semigroup.RightZeroSemigroup Bool) *
      (if (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 0 then 1 else swapAut) ⟨false⟩).val = true
    rw [ite_eq_right h1]; rfl
  have hr : (⟨(⟨false⟩ : Semigroup.RightZeroSemigroup Bool) * ⟨false⟩,
      Multiplicative.ofAdd 1 * 1⟩ : SemidirectProduct σ).left.val = false := rfl
  exact Bool.false_ne_true (hr.symm.trans ((congrArg (fun q ↦ q.left.val) h.symm).trans hl))
end SemidirectProduct
end RightGroup

namespace AddRightGroup
/-- The additive semidirect product $B \rtimes_\sigma C$ of additive right groups `B` and `C` along
an additive semigroup homomorphism `σ : C →ₙ+ AddAut B`, with addition
`⟨a, u⟩ + ⟨b, v⟩ = ⟨a + σ u b, u + v⟩`. -/
@[ext] structure SemidirectProduct {B C :
    Type*} [AddSemigroup B] [AddRightGroup B] [AddSemigroup C] [AddRightGroup C]
    (σ : C →ₙ+ AddAut B) where
  /-- Left coordinate in `B`. -/
  left : B
  /-- Right coordinate in `C`. -/
  right : C
  deriving DecidableEq

namespace SemidirectProduct
variable {B C : Type*} [AddSemigroup B] [AddRightGroup B] [AddSemigroup C] [AddRightGroup C]
/-- Canonical bijection `AddRightGroup.SemidirectProduct σ ≃ B × C`. -/
@[expose] def equivProd (σ : C →ₙ+ AddAut B) : SemidirectProduct σ ≃ B × C :=
  ⟨fun p ↦ (p.left, p.right), fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

lemma equivProd_def (σ : C →ₙ+ AddAut B) :
    equivProd σ =
      ⟨fun p ↦ (p.left, p.right), fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equivProd_apply {σ : C →ₙ+ AddAut B} (p : SemidirectProduct σ) :
    equivProd σ p = (p.left, p.right) := rfl

@[simp, grind =] theorem equivProd_symm_apply {σ : C →ₙ+ AddAut B} (q : B × C) :
    (equivProd σ).symm q = ⟨q.1, q.2⟩ := rfl

/-- `Finite` instance on `AddRightGroup.SemidirectProduct σ`. -/
instance instFinite {σ : C →ₙ+ AddAut B} [Finite B] [Finite C] : Finite (SemidirectProduct σ) :=
  Finite.of_equiv (B × C) (equivProd σ).symm

/-- `Fintype` instance on `AddRightGroup.SemidirectProduct σ`. -/
instance instFintype {σ : C →ₙ+ AddAut B} [Fintype B] [Fintype C] :
    Fintype (SemidirectProduct σ) := Fintype.ofEquiv (B × C) (equivProd σ).symm

/-- `Nonempty` instance on `AddRightGroup.SemidirectProduct σ`. -/
instance instNonempty {σ : C →ₙ+ AddAut B} : Nonempty (SemidirectProduct σ) :=
  Nonempty.map (equivProd σ).symm inferInstance

/-- `Nontrivial` instance on `AddRightGroup.SemidirectProduct σ` whenever `B × C` is nontrivial. -/
instance instNontrivial {σ : C →ₙ+ AddAut B} [Nontrivial (B × C)] :
    Nontrivial (SemidirectProduct σ) := (equivProd σ).symm.injective.nontrivial

/-- `Subsingleton` instance on `AddRightGroup.SemidirectProduct σ`. -/
instance instSubsingleton {σ : C →ₙ+ AddAut B} [Subsingleton B] [Subsingleton C] :
    Subsingleton (SemidirectProduct σ) := (equivProd σ).injective.subsingleton

/-- `AddSemigroup` structure on `AddRightGroup.SemidirectProduct σ` with
`⟨a, u⟩ + ⟨b, v⟩ = ⟨a + σ u b, u + v⟩`. -/
instance instAddSemigroup {σ : C →ₙ+ AddAut B} : AddSemigroup (SemidirectProduct σ) where
  add x y := ⟨x.left + σ x.right y.left, x.right + y.right⟩
  add_assoc x y z := SemidirectProduct.ext
    (by
      change (x.left + σ x.right y.left) + σ (x.right + y.right) z.left =
        x.left + σ x.right (y.left + σ y.right z.left)
      rw [map_add σ, AddAut.add_apply, add_assoc, ← map_add (σ x.right)])
    (add_assoc x.right y.right z.right)

/-- `AddRightGroup` structure on `AddRightGroup.SemidirectProduct σ` with
`addLdiv ⟨a, u⟩ ⟨b, v⟩ = ⟨(σ u).symm (addLdiv a b), addLdiv u v⟩`. -/
instance instAddRightGroup {σ : C →ₙ+ AddAut B} : AddRightGroup (SemidirectProduct σ) where
  addLdiv x y := ⟨(σ x.right).symm (addLdiv x.left y.left), addLdiv x.right y.right⟩
  add_addLdiv_cancel x y := SemidirectProduct.ext
    (by
      change x.left + σ x.right ((σ x.right).symm (addLdiv x.left y.left)) = y.left
      rw [AddEquiv.apply_symm_apply, add_addLdiv_cancel])
    (add_addLdiv_cancel x.right y.right)
  addLdiv_add_cancel x y := SemidirectProduct.ext
    (by
      change (σ x.right).symm (addLdiv x.left (x.left + σ x.right y.left)) = y.left
      rw [addLdiv_add_cancel, AddEquiv.symm_apply_apply])
    (addLdiv_add_cancel x.right y.right)
  nonempty' := inferInstance

section Operations
variable {σ : C →ₙ+ AddAut B}
lemma add_def (x y : SemidirectProduct σ) :
    x + y = ⟨x.left + σ x.right y.left, x.right + y.right⟩ := rfl

@[simp, grind =] theorem add_left (x y : SemidirectProduct σ) :
    (x + y).left = x.left + σ x.right y.left := rfl

@[simp, grind =] theorem add_right (x y : SemidirectProduct σ) :
    (x + y).right = x.right + y.right := rfl

lemma addLdiv_def (x y : SemidirectProduct σ) :
    addLdiv x y = ⟨(σ x.right).symm (addLdiv x.left y.left), addLdiv x.right y.right⟩ := rfl

@[simp, grind =] theorem addLdiv_left (x y : SemidirectProduct σ) :
    (addLdiv x y).left = (σ x.right).symm (addLdiv x.left y.left) := rfl

@[simp, grind =] theorem addLdiv_right (x y : SemidirectProduct σ) :
    (addLdiv x y).right = addLdiv x.right y.right := rfl

omit [AddRightGroup B] [AddRightGroup C] in
/-- Every additive idempotent `f : C` acts trivially (`σ f = 0`) under `σ : C →ₙ+ AddAut B`. -/
theorem map_of_isAddIdempotentElem {f : C} (hf : IsAddIdempotentElem f) : σ f = 0 :=
  _root_.add_left_cancel (a := σ f) (by rw [← map_add, hf.eq, add_zero])

omit [AddRightGroup B] in
/-- For any additive idempotent `eC : C`, `σ (u + eC) = σ u` for all `u : C`. -/
theorem map_groupProj {eC : C} (heC : IsAddIdempotentElem eC) (u : C) : σ (u + eC) = σ u := by
  conv_rhs => rw [← groupProj_add_idemProj heC u, map_add,
    map_of_isAddIdempotentElem (isAddIdempotentElem_idemProj u), add_zero]

/-- An element `p : AddRightGroup.SemidirectProduct σ` is additively idempotent iff both `p.left`
and `p.right` are additively idempotent. -/
theorem isAddIdempotentElem_iff {p : SemidirectProduct σ} :
    IsAddIdempotentElem p ↔ IsAddIdempotentElem p.left ∧ IsAddIdempotentElem p.right := by
  rw [_root_.isAddIdempotentElem_iff, SemidirectProduct.ext_iff, add_left, add_right]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rw [map_of_isAddIdempotentElem hr, AddAut.zero_apply] at hl; exact ⟨hl, hr⟩
  · rw [map_of_isAddIdempotentElem hr, AddAut.zero_apply]; exact ⟨hl, hr⟩

/-- Explicit formula for the canonical additive idempotent projection in
`AddRightGroup.SemidirectProduct σ`. -/
theorem idemProj_eq (p : SemidirectProduct σ) :
    idemProj p = ⟨(σ p.right).symm (idemProj p.left), idemProj p.right⟩ := rfl

@[simp, grind =] theorem left_idemProj (p : SemidirectProduct σ) :
    (idemProj p).left = (σ p.right).symm (idemProj p.left) := rfl

@[simp, grind =] theorem right_idemProj (p : SemidirectProduct σ) :
    (idemProj p).right = idemProj p.right := rfl

/-- Exact additive groupal projection formula in `AddRightGroup.SemidirectProduct σ` relative to
`(eB, eC)` for additively idempotent `eB : B`. -/
theorem groupProj_eq {eB : B} {eC : C} (heB : IsAddIdempotentElem eB) (p : SemidirectProduct σ) :
    p + ⟨eB, eC⟩ = ⟨(p.left + eB) + σ p.right eB, p.right + eC⟩ :=
  SemidirectProduct.ext (add_assoc_idempotent heB p.left (σ p.right eB)).symm rfl

/-- Necessary and sufficient condition for the additive groupal projection in
`AddRightGroup.SemidirectProduct σ` to split coordinatewise: `σ u eB = eB` for all `u : C`. -/
theorem groupProj_eq_pair_iff {eB : B} {eC : C} (heB : IsAddIdempotentElem eB) :
    (∀ p : SemidirectProduct σ, p + ⟨eB, eC⟩ = ⟨p.left + eB, p.right + eC⟩) ↔
      ∀ u : C, σ u eB = eB := by
  refine ⟨fun h u ↦ ?_, fun hu p ↦ SemidirectProduct.ext (by rw [add_left, hu p.right]) rfl⟩
  simpa only [add_left, add_of_isAddIdempotentElem heB, heB.eq] using congrArg left (h ⟨eB, u⟩)

/-- Explicit formula for the additive groupal negation in `AddRightGroup.SemidirectProduct σ`. -/
theorem groupNeg_eq (eB : B) (eC : C) (p : SemidirectProduct σ) :
    groupNeg (⟨eB, eC⟩ : SemidirectProduct σ) p =
      ⟨(σ p.right).symm (groupNeg eB p.left), groupNeg eC p.right⟩ := rfl

@[simp, grind =] theorem left_groupNeg (eB : B) (eC : C) (p : SemidirectProduct σ) :
    (groupNeg (⟨eB, eC⟩ : SemidirectProduct σ) p).left =
      (σ p.right).symm (groupNeg eB p.left) := rfl

@[simp, grind =] theorem right_groupNeg (eB : B) (eC : C) (p : SemidirectProduct σ) :
    (groupNeg (⟨eB, eC⟩ : SemidirectProduct σ) p).right = groupNeg eC p.right := rfl
end Operations
end SemidirectProduct
end AddRightGroup

/-! ### 3. Zappa--Szép (Matched) Products of Right Groups -/

namespace RightGroup
/-- A matched pair $(\sigma, \delta)$ on right groups `B` and `C`: bijective left actions
`actLeft u : B → B` and right back-actions `actRight a : C → C` satisfying the four Zappa--Szép
compatibility laws. -/
@[ext] structure MatchedPair (B C :
    Type*) [Semigroup B] [RightGroup B] [Semigroup C] [RightGroup C] where
  /-- Left action $\sigma_u : B \to B$ of `u : C` on `B`. -/
  actLeft : C → B → B
  /-- Right back-action $\delta_a : C \to C$ of `a : B` on `C`. -/
  actRight : B → C → C
  /-- Bijectivity of `actLeft u` for every `u : C`. -/
  actLeft_bijective : ∀ u : C, Function.Bijective (actLeft u)
  /-- Twisted multiplicativity $\sigma_u(a \cdot b) = \sigma_u(a) \cdot \sigma_{\delta_a(u)}(b)$. -/
  actLeft_mul : ∀ (u : C) (a b : B), actLeft u (a * b) = actLeft u a * actLeft (actRight a u) b
  /-- Left-action composition law $\sigma_{u \cdot v}(a) = \sigma_u(\sigma_v(a))$. -/
  mul_actLeft : ∀ (u v : C) (a : B), actLeft (u * v) a = actLeft u (actLeft v a)
  /-- Twisted back-action multiplicativity
  $\delta_a(u \cdot v) = \delta_{\sigma_v(a)}(u) \cdot \delta_a(v)$. -/
  actRight_mul : ∀ (a : B) (u v : C), actRight a (u * v) = actRight (actLeft v a) u * actRight a v
  /-- Right back-action anti-composition law $\delta_{a \cdot b}(u) = \delta_b(\delta_a(u))$. -/
  mul_actRight : ∀ (a b : B) (u : C), actRight (a * b) u = actRight b (actRight a u)

namespace MatchedPair
variable {B C : Type*} [Semigroup B] [RightGroup B] [Semigroup C] [RightGroup C]
/-- `M.actLeft u` packaged as a permutation `Equiv.Perm B`. -/
@[expose] noncomputable def actLeftPerm (M : MatchedPair B C) (u : C) : Equiv.Perm B :=
  Equiv.ofBijective (M.actLeft u) (M.actLeft_bijective u)

lemma actLeftPerm_def (M : MatchedPair B C) (u : C) :
    M.actLeftPerm u = Equiv.ofBijective (M.actLeft u) (M.actLeft_bijective u) := rfl

@[simp, grind =] theorem actLeftPerm_apply (M : MatchedPair B C) (u : C) (a : B) :
    M.actLeftPerm u a = M.actLeft u a := rfl

@[simp, grind =] theorem actLeft_actLeftPerm_symm (M : MatchedPair B C) (u : C) (b : B) :
    M.actLeft u ((M.actLeftPerm u).symm b) = b := (M.actLeftPerm u).apply_symm_apply b

@[simp, grind =] theorem actLeftPerm_symm_actLeft (M : MatchedPair B C) (u : C) (a : B) :
    (M.actLeftPerm u).symm (M.actLeft u a) = a := (M.actLeftPerm u).symm_apply_apply a

/-- Canonical matched pair associated to a semidirect-product action `σ : C →ₙ* MulAut B`, with
trivial back-action `actRight _ u = u`. -/
@[expose] def ofSemidirect (σ : C →ₙ* MulAut B) : MatchedPair B C where
  actLeft u a := σ u a
  actRight _ u := u
  actLeft_bijective u := (σ u).bijective
  actLeft_mul u a b := map_mul (σ u) a b
  mul_actLeft _ _ _ := by rw [map_mul]; rfl
  actRight_mul _ _ _ := rfl
  mul_actRight _ _ _ := rfl

lemma ofSemidirect_def (σ : C →ₙ* MulAut B) :
    ofSemidirect σ =
      ⟨fun u a ↦ σ u a, fun _ u ↦ u, fun u ↦ (σ u).bijective, fun u a b ↦ map_mul (σ u) a b,
        fun _ _ _ ↦ by rw [map_mul]; rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem ofSemidirect_actLeft (σ : C →ₙ* MulAut B) (u : C) (a : B) :
    (ofSemidirect σ).actLeft u a = σ u a := rfl

@[simp, grind =] theorem ofSemidirect_actRight (σ : C →ₙ* MulAut B) (a : B) (u : C) :
    (ofSemidirect σ).actRight a u = u := rfl

@[simp, grind =] theorem ofSemidirect_actLeftPerm_symm (σ : C →ₙ* MulAut B) (u : C) (b : B) :
    ((ofSemidirect σ).actLeftPerm u).symm b = (σ u).symm b :=
  (σ u).injective <| by
    rw [MulEquiv.apply_symm_apply]; exact (ofSemidirect σ).actLeft_actLeftPerm_symm u b
end MatchedPair

/-- The Zappa--Szép (matched) product $B \bowtie_M C$ of right groups `B` and `C` with respect to
`M : RightGroup.MatchedPair B C`, endowed with multiplication
`⟨a, u⟩ * ⟨b, v⟩ = ⟨a * M.actLeft u b, M.actRight b u * v⟩`. -/
@[ext] structure ZappaSzepProduct {B C :
    Type*} [Semigroup B] [RightGroup B] [Semigroup C] [RightGroup C]
    (M : MatchedPair B C) where
  /-- Left coordinate in `B`. -/
  left : B
  /-- Right coordinate in `C`. -/
  right : C
  deriving DecidableEq

namespace ZappaSzepProduct
variable {B C : Type*} [Semigroup B] [RightGroup B] [Semigroup C] [RightGroup C]
/-- Canonical bijection `RightGroup.ZappaSzepProduct M ≃ B × C`. -/
@[expose] def equivProd (M : MatchedPair B C) : ZappaSzepProduct M ≃ B × C :=
  ⟨fun p ↦ (p.left, p.right), fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

lemma equivProd_def (M : MatchedPair B C) :
    equivProd M =
      ⟨fun p ↦ (p.left, p.right), fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equivProd_apply {M : MatchedPair B C} (p : ZappaSzepProduct M) :
    equivProd M p = (p.left, p.right) := rfl

@[simp, grind =] theorem equivProd_symm_apply {M : MatchedPair B C} (q : B × C) :
    (equivProd M).symm q = ⟨q.1, q.2⟩ := rfl

/-- `Finite` instance on `RightGroup.ZappaSzepProduct M`. -/
instance instFinite {M : MatchedPair B C} [Finite B] [Finite C] : Finite (ZappaSzepProduct M) :=
  Finite.of_equiv (B × C) (equivProd M).symm

/-- `Fintype` instance on `RightGroup.ZappaSzepProduct M`. -/
instance instFintype {M : MatchedPair B C} [Fintype B] [Fintype C] :
    Fintype (ZappaSzepProduct M) := Fintype.ofEquiv (B × C) (equivProd M).symm

/-- `Nonempty` instance on `RightGroup.ZappaSzepProduct M`. -/
instance instNonempty {M : MatchedPair B C} : Nonempty (ZappaSzepProduct M) :=
  Nonempty.map (equivProd M).symm inferInstance

/-- `Nontrivial` instance on `RightGroup.ZappaSzepProduct M` whenever `B × C` is nontrivial. -/
instance instNontrivial {M : MatchedPair B C} [Nontrivial (B × C)] :
    Nontrivial (ZappaSzepProduct M) := (equivProd M).symm.injective.nontrivial

/-- `Subsingleton` instance on `RightGroup.ZappaSzepProduct M`. -/
instance instSubsingleton {M : MatchedPair B C} [Subsingleton B] [Subsingleton C] :
    Subsingleton (ZappaSzepProduct M) := (equivProd M).injective.subsingleton

/-- Computable `Semigroup` structure on `RightGroup.ZappaSzepProduct M`. -/
instance instSemigroup {M : MatchedPair B C} : Semigroup (ZappaSzepProduct M) where
  mul x y := ⟨x.left * M.actLeft x.right y.left, M.actRight y.left x.right * y.right⟩
  mul_assoc x y z := ZappaSzepProduct.ext
    (by
      change (x.left * M.actLeft x.right y.left) *
          M.actLeft (M.actRight y.left x.right * y.right) z.left =
        x.left * M.actLeft x.right (y.left * M.actLeft y.right z.left)
      rw [M.mul_actLeft, mul_assoc, ← M.actLeft_mul])
    (by
      change M.actRight z.left (M.actRight y.left x.right * y.right) * z.right =
        M.actRight (y.left * M.actLeft y.right z.left) x.right *
          (M.actRight z.left y.right * z.right)
      rw [M.actRight_mul, M.mul_actRight, mul_assoc])

lemma mul_def {M : MatchedPair B C} (x y : ZappaSzepProduct M) :
    x * y = ⟨x.left * M.actLeft x.right y.left, M.actRight y.left x.right * y.right⟩ := rfl

@[simp, grind =] theorem mul_left {M : MatchedPair B C} (x y : ZappaSzepProduct M) :
    (x * y).left = x.left * M.actLeft x.right y.left := rfl

@[simp, grind =] theorem mul_right {M : MatchedPair B C} (x y : ZappaSzepProduct M) :
    (x * y).right = M.actRight y.left x.right * y.right := rfl

/-- `RightGroup` structure on `RightGroup.ZappaSzepProduct M` with left division
`⟨t, LeftQuasigroup.ldiv (M.actRight t x.right) y.right⟩` where
`t = (M.actLeftPerm x.right).symm (LeftQuasigroup.ldiv x.left y.left)`. -/
noncomputable instance instRightGroup {M : MatchedPair B C} : RightGroup (ZappaSzepProduct M) where
  ldiv x y :=
    let t := (M.actLeftPerm x.right).symm (LeftQuasigroup.ldiv x.left y.left)
    ⟨t, LeftQuasigroup.ldiv (M.actRight t x.right) y.right⟩
  mul_ldiv_cancel x y := ZappaSzepProduct.ext
    (by dsimp only [mul_left]; rw [M.actLeft_actLeftPerm_symm, LeftQuasigroup.mul_ldiv_cancel])
    (by dsimp only [mul_right]; exact LeftQuasigroup.mul_ldiv_cancel _ y.right)
  ldiv_mul_cancel x y := by
    have ht : (M.actLeftPerm x.right).symm
        (LeftQuasigroup.ldiv x.left (x.left * M.actLeft x.right y.left)) = y.left := by
      rw [LeftQuasigroup.ldiv_mul_cancel, M.actLeftPerm_symm_actLeft]
    refine ZappaSzepProduct.ext ht ?_
    change LeftQuasigroup.ldiv (M.actRight _ x.right) (M.actRight y.left x.right * y.right) =
      y.right
    rw [mul_left, ht, LeftQuasigroup.ldiv_mul_cancel]
  nonempty' := inferInstance

@[simp, grind =] theorem ldiv_left {M : MatchedPair B C} (x y : ZappaSzepProduct M) :
    (LeftQuasigroup.ldiv x y).left =
      (M.actLeftPerm x.right).symm (LeftQuasigroup.ldiv x.left y.left) := rfl

@[simp, grind =] theorem ldiv_right {M : MatchedPair B C} (x y : ZappaSzepProduct M) :
    (LeftQuasigroup.ldiv x y).right =
      LeftQuasigroup.ldiv
        (M.actRight ((M.actLeftPerm x.right).symm (LeftQuasigroup.ldiv x.left y.left)) x.right)
        y.right := rfl

/-- Canonical multiplicative isomorphism reducing `RightGroup.ZappaSzepProduct` for
`MatchedPair.ofSemidirect σ` to `RightGroup.SemidirectProduct σ`. -/
@[expose] def mulEquivSemidirectProduct (σ : C →ₙ* MulAut B) :
    ZappaSzepProduct (MatchedPair.ofSemidirect σ) ≃* SemidirectProduct σ where
  toFun p := ⟨p.left, p.right⟩
  invFun p := ⟨p.left, p.right⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem left_mulEquivSemidirectProduct (σ : C →ₙ* MulAut B)
    (p : ZappaSzepProduct (MatchedPair.ofSemidirect σ)) :
    (mulEquivSemidirectProduct σ p).left = p.left := rfl

@[simp, grind =] theorem right_mulEquivSemidirectProduct (σ : C →ₙ* MulAut B)
    (p : ZappaSzepProduct (MatchedPair.ofSemidirect σ)) :
    (mulEquivSemidirectProduct σ p).right = p.right := rfl

@[simp, grind =] theorem left_mulEquivSemidirectProduct_symm (σ : C →ₙ* MulAut B)
    (p : SemidirectProduct σ) :
    ((mulEquivSemidirectProduct σ).symm p).left = p.left := rfl

@[simp, grind =] theorem right_mulEquivSemidirectProduct_symm (σ : C →ₙ* MulAut B)
    (p : SemidirectProduct σ) :
    ((mulEquivSemidirectProduct σ).symm p).right = p.right := rfl
end ZappaSzepProduct

/-! ### 4. Conjugation Spindles on Multiplicative and Additive Right Groups -/

/-- Type wrapper equipping a right group `S` with its conjugation spindle operation
`a ◃ b = of (LeftQuasigroup.ldiv a.val (b.val * a.val))`. -/
@[ext] structure ConjSpindle (S : Type*) where
  /-- Wraps an element of `S` into `RightGroup.ConjSpindle S`. -/
  of ::
  /-- Extracts the underlying element of `S`. -/
  val : S
  deriving DecidableEq

namespace ConjSpindle
/-- Canonical bijection `RightGroup.ConjSpindle S ≃ S`. -/
@[expose] def equiv (S : Type*) : ConjSpindle S ≃ S := ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (S : Type*) : equiv S = ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply {S : Type*} (x : ConjSpindle S) : equiv S x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {S : Type*} (s : S) : (equiv S).symm s = of s := rfl

/-- `Finite` instance on `RightGroup.ConjSpindle S`. -/
instance instFinite {S : Type*} [Finite S] : Finite (ConjSpindle S) :=
  Finite.of_equiv S (equiv S).symm

/-- `Fintype` instance on `RightGroup.ConjSpindle S`. -/
instance instFintype {S : Type*} [Fintype S] : Fintype (ConjSpindle S) :=
  Fintype.ofEquiv S (equiv S).symm

/-- `Nonempty` instance on `RightGroup.ConjSpindle S`. -/
instance instNonempty {S : Type*} [Nonempty S] : Nonempty (ConjSpindle S) :=
  Nonempty.map of (inferInstance : Nonempty S)

/-- `Nontrivial` instance on `RightGroup.ConjSpindle S`. -/
instance instNontrivial {S : Type*} [Nontrivial S] : Nontrivial (ConjSpindle S) :=
  (equiv S).symm.injective.nontrivial

/-- `Subsingleton` instance on `RightGroup.ConjSpindle S`. -/
instance instSubsingleton {S : Type*} [Subsingleton S] : Subsingleton (ConjSpindle S) :=
  (equiv S).injective.subsingleton

section SpindleStructure
variable {S : Type*} [Semigroup S] [RightGroup S]
/-- Conjugation `Shelf` structure on `RightGroup.ConjSpindle S` defined by
`a ◃ b = of (LeftQuasigroup.ldiv a.val (b.val * a.val))`. -/
instance instShelf : Shelf (ConjSpindle S) where
  act a b := of (LeftQuasigroup.ldiv a.val (b.val * a.val))
  self_distrib {x y z} := ConjSpindle.ext <| by
    obtain ⟨e, he⟩ := idempotents_nonempty S; rw [mem_idempotents_iff] at he
    simp only [← groupInv_mul_eq_ldiv he]
    have hinv_inv : groupInv e (groupInv e x.val) = x.val * e :=
      LeftQuasigroup.ldiv_eq_iff.mpr (groupInv_mul_groupProj he x.val)
    have hinv_xy : groupInv e (groupInv e x.val * (y.val * x.val)) =
        groupInv e x.val * groupInv e y.val * (x.val * e) := by
      rw [groupInv_mul he, groupInv_mul he, hinv_inv, mul_assoc]
    rw [hinv_xy]
    let r := (groupInv e x.val * (z.val * x.val)) * (groupInv e x.val * (y.val * x.val))
    calc groupInv e x.val * ((groupInv e y.val * (z.val * y.val)) * x.val)
        = groupInv e x.val * groupInv e y.val * z.val * y.val * x.val := by simp only [mul_assoc]
      _ = groupInv e x.val * groupInv e y.val * (x.val * groupInv e x.val) * z.val *
            (x.val * groupInv e x.val) * y.val * x.val := by
          rw [mul_groupInv, mul_assoc _ e z.val, mul_of_isIdempotentElem he z.val,
            mul_assoc _ e y.val, mul_of_isIdempotentElem he y.val]
      _ = (groupInv e x.val * groupInv e y.val * x.val) * r := by simp only [r, mul_assoc]
      _ = (groupInv e x.val * groupInv e y.val) * (x.val * r) := by rw [mul_assoc]
      _ = (groupInv e x.val * groupInv e y.val) * ((x.val * e) * r) := by
          rw [mul_assoc_idempotent he x.val r]
      _ = (groupInv e x.val * groupInv e y.val * (x.val * e)) * r := by rw [← mul_assoc]

/-- Conjugation `Spindle` structure on `RightGroup.ConjSpindle S`. -/
instance instSpindle : PaperLib.Spindle (ConjSpindle S) where
  act_self a := ConjSpindle.ext (LeftQuasigroup.ldiv_mul_cancel a.val a.val)

lemma act_def (a b : ConjSpindle S) :
    a ◃ b = of (LeftQuasigroup.ldiv a.val (b.val * a.val)) := rfl

@[simp, grind =] theorem val_act (a b : ConjSpindle S) :
    (a ◃ b).val = LeftQuasigroup.ldiv a.val (b.val * a.val) := rfl

/-- Relative to any idempotent `e : S`, `(a ◃ b).val = groupInv e a.val * b.val * a.val`. -/
theorem act_eq_groupInv_mul {e : S} (he : IsIdempotentElem e) (a b : ConjSpindle S) :
    (a ◃ b).val = groupInv e a.val * b.val * a.val := by
  rw [val_act, ← groupInv_mul_eq_ldiv he, mul_assoc]

/-- The canonical idempotent projection of `(a ◃ b).val` equals `idemProj a.val`. -/
theorem idemProj_act (a b : ConjSpindle S) :
    idemProj (a ◃ b).val = idemProj a.val := by
  obtain ⟨e, he⟩ := idempotents_nonempty S; rw [act_eq_groupInv_mul he, idemProj_mul]

/-- Groupal projection formula for `(a ◃ b).val` relative to an idempotent `e : S`. -/
theorem groupProj_act {e : S} (he : IsIdempotentElem e) (a b : ConjSpindle S) :
    groupProj e (a ◃ b).val = groupInv e a.val * groupProj e b.val * groupProj e a.val := by
  rw [act_eq_groupInv_mul he, groupProj_mul he, groupProj_mul he, groupProj_apply,
    groupInv_mul_idempotent he]
end SpindleStructure

/-- Every multiplicative isomorphism `S ≃* S'` of right groups induces a shelf isomorphism
`ConjSpindle S ≃◃ ConjSpindle S'` between their conjugation spindles. -/
@[expose] def mapEquiv {S S' :
    Type*} [Semigroup S] [RightGroup S] [Semigroup S'] [RightGroup S'] (f : S ≃* S') :
    ConjSpindle S ≃◃ ConjSpindle S' where
  toFun x := of (f x.val)
  invFun y := of (f.symm y.val)
  left_inv x := ConjSpindle.ext (f.symm_apply_apply x.val)
  right_inv y := ConjSpindle.ext (f.apply_symm_apply y.val)
  map_act' {a b} := ConjSpindle.ext <| by
    change f (LeftQuasigroup.ldiv a.val (b.val * a.val)) =
      LeftQuasigroup.ldiv (f a.val) (f b.val * f a.val)
    rw [MulEquiv.map_ldiv, map_mul]

@[simp, grind =] theorem val_mapEquiv_apply {S S' :
    Type*} [Semigroup S] [RightGroup S] [Semigroup S'] [RightGroup S']
    (f : S ≃* S') (x : ConjSpindle S) : (mapEquiv f x).val = f x.val := rfl

@[simp, grind =] theorem val_mapEquiv_symm_apply {S S' :
    Type*} [Semigroup S] [RightGroup S] [Semigroup S'] [RightGroup S']
    (f : S ≃* S') (y : ConjSpindle S') : ((mapEquiv f).symm y).val = f.symm y.val := rfl
end ConjSpindle
end RightGroup

namespace AddRightGroup
/-- Type wrapper equipping an additive right group `S` with its conjugation spindle operation
`a ◃ b = of (AddRightGroup.addLdiv a.val (b.val + a.val))`. -/
@[ext] structure ConjSpindle (S : Type*) where
  /-- Wraps an element of `S` into `AddRightGroup.ConjSpindle S`. -/
  of ::
  /-- Extracts the underlying element of `S`. -/
  val : S
  deriving DecidableEq

namespace ConjSpindle
/-- Canonical bijection `AddRightGroup.ConjSpindle S ≃ S`. -/
@[expose] def equiv (S : Type*) : ConjSpindle S ≃ S := ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (S : Type*) : equiv S = ⟨val, of, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply {S : Type*} (x : ConjSpindle S) : equiv S x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {S : Type*} (s : S) : (equiv S).symm s = of s := rfl

/-- `Finite` instance on `AddRightGroup.ConjSpindle S`. -/
instance instFinite {S : Type*} [Finite S] : Finite (ConjSpindle S) :=
  Finite.of_equiv S (equiv S).symm

/-- `Fintype` instance on `AddRightGroup.ConjSpindle S`. -/
instance instFintype {S : Type*} [Fintype S] : Fintype (ConjSpindle S) :=
  Fintype.ofEquiv S (equiv S).symm

/-- `Nonempty` instance on `AddRightGroup.ConjSpindle S`. -/
instance instNonempty {S : Type*} [Nonempty S] : Nonempty (ConjSpindle S) :=
  Nonempty.map of (inferInstance : Nonempty S)

/-- `Nontrivial` instance on `AddRightGroup.ConjSpindle S`. -/
instance instNontrivial {S : Type*} [Nontrivial S] : Nontrivial (ConjSpindle S) :=
  (equiv S).symm.injective.nontrivial

/-- `Subsingleton` instance on `AddRightGroup.ConjSpindle S`. -/
instance instSubsingleton {S : Type*} [Subsingleton S] : Subsingleton (ConjSpindle S) :=
  (equiv S).injective.subsingleton

section SpindleStructure
variable {S : Type*} [AddSemigroup S] [AddRightGroup S]
/-- Conjugation `Shelf` structure on `AddRightGroup.ConjSpindle S` defined by
`a ◃ b = of (AddRightGroup.addLdiv a.val (b.val + a.val))`. -/
instance instShelf : Shelf (ConjSpindle S) where
  act a b := of (addLdiv a.val (b.val + a.val))
  self_distrib {x y z} := ConjSpindle.ext <| by
    obtain ⟨e, he⟩ := idempotents_nonempty S; rw [mem_idempotents_iff] at he
    simp only [← groupNeg_add_eq_addLdiv he]
    have hneg_neg : groupNeg e (groupNeg e x.val) = x.val + e :=
      addLdiv_eq_iff.mpr (groupNeg_add_groupProj he x.val)
    have hneg_xy : groupNeg e (groupNeg e x.val + (y.val + x.val)) =
        groupNeg e x.val + groupNeg e y.val + (x.val + e) := by
      rw [groupNeg_add he, groupNeg_add he, hneg_neg, add_assoc]
    rw [hneg_xy]
    let r := (groupNeg e x.val + (z.val + x.val)) + (groupNeg e x.val + (y.val + x.val))
    calc groupNeg e x.val + ((groupNeg e y.val + (z.val + y.val)) + x.val)
        = groupNeg e x.val + groupNeg e y.val + z.val + y.val + x.val := by simp only [add_assoc]
      _ = groupNeg e x.val + groupNeg e y.val + (x.val + groupNeg e x.val) + z.val +
            (x.val + groupNeg e x.val) + y.val + x.val := by
          rw [add_groupNeg, add_assoc _ e z.val, add_of_isAddIdempotentElem he z.val,
            add_assoc _ e y.val, add_of_isAddIdempotentElem he y.val]
      _ = (groupNeg e x.val + groupNeg e y.val + x.val) + r := by simp only [r, add_assoc]
      _ = (groupNeg e x.val + groupNeg e y.val) + (x.val + r) := by rw [add_assoc]
      _ = (groupNeg e x.val + groupNeg e y.val) + ((x.val + e) + r) := by
          rw [add_assoc_idempotent he x.val r]
      _ = (groupNeg e x.val + groupNeg e y.val + (x.val + e)) + r := by rw [← add_assoc]

/-- Conjugation `Spindle` structure on `AddRightGroup.ConjSpindle S`. -/
instance instSpindle : PaperLib.Spindle (ConjSpindle S) where
  act_self a := ConjSpindle.ext (addLdiv_add_cancel a.val a.val)

lemma act_def (a b : ConjSpindle S) : a ◃ b = of (addLdiv a.val (b.val + a.val)) := rfl

@[simp, grind =] theorem val_act (a b : ConjSpindle S) :
    (a ◃ b).val = addLdiv a.val (b.val + a.val) := rfl

/-- Relative to any additive idempotent `e : S`, `(a ◃ b).val` equals
`groupNeg e a.val + b.val + a.val`. -/
theorem act_eq_groupNeg_add {e : S} (he : IsAddIdempotentElem e) (a b : ConjSpindle S) :
    (a ◃ b).val = groupNeg e a.val + b.val + a.val := by
  rw [val_act, ← groupNeg_add_eq_addLdiv he, add_assoc]

/-- The canonical additive idempotent projection of `(a ◃ b).val` equals `idemProj a.val`. -/
theorem idemProj_act (a b : ConjSpindle S) :
    idemProj (a ◃ b).val = idemProj a.val := by
  obtain ⟨e, he⟩ := idempotents_nonempty S; rw [act_eq_groupNeg_add he, idemProj_add]

/-- Additive groupal projection formula for `(a ◃ b).val` relative to an additive idempotent
`e : S`. -/
theorem groupProj_act {e : S} (he : IsAddIdempotentElem e) (a b : ConjSpindle S) :
    groupProj e (a ◃ b).val = groupNeg e a.val + groupProj e b.val + groupProj e a.val := by
  rw [act_eq_groupNeg_add he, groupProj_add he, groupProj_add he, groupProj_apply,
    groupNeg_add_idempotent he]

/-- Explicit conjugation identity transporting
`PaperLib.Shelf.derivedBraiding (AddRightGroup.ConjSpindle S)` along `AddRightGroup.addEquivProd he`
to `YangBaxter.prodSol` of `PaperLib.YangBaxter.addConjBraiding` on `groupPart e` (equipped with
`groupPartAddGroup he`) and `PaperLib.YangBaxter.rightZeroBraiding` on
`idempotentsAddSubsemigroup S`. -/
theorem derivedBraiding_conj_eq_prodSol {e : S} (he : IsAddIdempotentElem e)
    (a b : ConjSpindle S) :
    Prod.map ((equiv S).trans (addEquivProd he).toEquiv)
        ((equiv S).trans (addEquivProd he).toEquiv)
        (PaperLib.Shelf.derivedBraiding (ConjSpindle S) (a, b)) =
      YangBaxter.prodSol
        (@PaperLib.YangBaxter.addConjBraiding (groupPart e) (groupPartAddGroup he))
        (PaperLib.YangBaxter.rightZeroBraiding (idempotentsAddSubsemigroup S))
        ((equiv S).trans (addEquivProd he).toEquiv a,
          (equiv S).trans (addEquivProd he).toEquiv b) := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext (idemProj_act b a)))
  change (b ◃ a).val + e = groupNeg e (b.val + e) + (a.val + e) + (b.val + e)
  rw [groupNeg_groupProj he]; exact groupProj_act he b a

/-- Canonical `YangBaxter.SolEquiv` isomorphism between the derived braiding of
`AddRightGroup.ConjSpindle S` and
`YangBaxter.prodSol (PaperLib.YangBaxter.addConjBraiding (groupPart e))
(PaperLib.YangBaxter.rightZeroBraiding (idempotentsAddSubsemigroup S))` along `addEquivProd`. -/
@[expose] def derivedBraidingSolEquiv (e : S) [Fact (IsAddIdempotentElem e)] :
    YangBaxter.SolEquiv
      (PaperLib.Shelf.derivedBraiding (ConjSpindle S))
      (YangBaxter.prodSol
        (PaperLib.YangBaxter.addConjBraiding (groupPart e))
        (PaperLib.YangBaxter.rightZeroBraiding (idempotentsAddSubsemigroup S))) where
  toEquiv := (equiv S).trans (addEquivProd (Fact.out (p := IsAddIdempotentElem e))).toEquiv
  map_sol a b := (derivedBraiding_conj_eq_prodSol Fact.out a b).symm

@[simp, grind =] theorem derivedBraidingSolEquiv_apply (e : S) [Fact (IsAddIdempotentElem e)]
    (a : ConjSpindle S) :
    derivedBraidingSolEquiv e a = addEquivProd (Fact.out (p := IsAddIdempotentElem e)) a.val := rfl

@[simp, grind =] theorem val_derivedBraidingSolEquiv_symm_apply (e : S)
    [Fact (IsAddIdempotentElem e)] (p : groupPart e × idempotentsAddSubsemigroup S) :
    (YangBaxter.SolEquiv.symm (derivedBraidingSolEquiv e) p).val = p.1.1 + p.2.1 := rfl
end SpindleStructure

/-- Every additive isomorphism `S ≃+ S'` of additive right groups induces a shelf isomorphism
`ConjSpindle S ≃◃ ConjSpindle S'` between their conjugation spindles. -/
@[expose] def mapEquiv {S S' :
    Type*} [AddSemigroup S] [AddRightGroup S] [AddSemigroup S'] [AddRightGroup S'] (f : S ≃+ S') :
    ConjSpindle S ≃◃ ConjSpindle S' where
  toFun x := of (f x.val)
  invFun y := of (f.symm y.val)
  left_inv x := ConjSpindle.ext (f.symm_apply_apply x.val)
  right_inv y := ConjSpindle.ext (f.apply_symm_apply y.val)
  map_act' {a b} := ConjSpindle.ext <| by
    change f (addLdiv a.val (b.val + a.val)) = addLdiv (f a.val) (f b.val + f a.val)
    rw [AddEquiv.map_addLdiv, map_add]

@[simp, grind =] theorem val_mapEquiv_apply {S S' :
    Type*} [AddSemigroup S] [AddRightGroup S] [AddSemigroup S'] [AddRightGroup S']
    (f : S ≃+ S') (x : ConjSpindle S) : (mapEquiv f x).val = f x.val := rfl

@[simp, grind =] theorem val_mapEquiv_symm_apply {S S' : Type*}
    [AddSemigroup S] [AddRightGroup S] [AddSemigroup S'] [AddRightGroup S'] (f : S ≃+ S') (y :
    ConjSpindle S') :
    ((mapEquiv f).symm y).val = f.symm y.val := rfl
end ConjSpindle
end AddRightGroup

end PaperLib

end
