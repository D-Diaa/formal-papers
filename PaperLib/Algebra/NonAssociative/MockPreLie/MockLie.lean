module

public import PaperLib.Algebra.NonAssociative.MockPoisson.MockLie
public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mock-Lie Algebra Representations, Duals, Semidirect Products, and Rota–Baxter Operators

Extensions of `PaperLib.LinearMap.IsMockLieBracket` and `PaperLib.LinearMap.IsMockLieRep` over
arbitrary commutative rings `R`: bridges to bundled `IsJacobiJordan` / `JacobiJordan.IsRep`
structures, right-associated Jacobi identity, negative-dual action `negDualAction`, contragredient
dual and coadjoint representations, semidirect product mock-Lie algebras, homomorphisms, relative
Rota–Baxter operators of weight `0`, and characteristic-free separation witnesses under standard
Lean axioms.

## Main declarations

- `LinearMap.IsMockLieBracket.jacobi_right`, `LinearMap.BilinAlg.nonUnitalNonAssocCommRing`,
  `LinearMap.IsMockLieBracket.isJacobiJordan_bilinAlg`, `IsJacobiJordan.isMockLieBracket_mul`,
  `JacobiJordan.IsRep.isMockLieRep`, `LinearMap.isMockLieRep_mul_iff_isRep`: right-associated
  Jacobi identity and bridges between `PaperLib.LinearMap.IsMockLieBracket` / `IsMockLieRep` and
  `IsJacobiJordan` / `JacobiJordan.IsRep`.
- `LinearMap.dualTransposeAction`, `LinearMap.negDualAction`, `LinearMap.isMockLieRep_iff_apply`,
  `LinearMap.IsMockLieRep.neg_negDualAction`, `LinearMap.IsMockLieBracket.isMockLieRep_coadjoint`:
  representations of mock-Lie brackets, dual representations `(V^*; -ρ^*)`, and coadjoint
  representation.
- `LinearMap.semidirectMockLieBracket`, `LinearMap.isMockLieBracket_semidirectMockLieBracket_iff`:
  semidirect product mock-Lie algebra `L ⋉_ρ V` and exact characterization of representations.
- `LinearMap.IsMockLieHom`, `LinearMap.IsMockLieRelRotaBaxter`, `LinearMap.mockLieRBBracket`,
  `LinearMap.isMockLieBracket_mockLieRBBracket`: homomorphisms and relative Rota–Baxter operators of
  weight `0` on mock-Lie algebras.
- `LinearMap.twoNilpMockLieBracket`, `LinearMap.isMockLieBracket_twoNilpMockLieBracket`,
  `LinearMap.nonMockLieBracket`, `LinearMap.not_isMockLieBracket_nonMockLieBracket`:
  characteristic-free separation witnesses.
-/

public section

namespace LinearMap

/-! ### 1. Right-Associated Jacobi Identity and `JacobiJordan` Bridges -/

section MockLieJacobiRight
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Right-associated cyclic Jacobi identity `B x (B y z) + B y (B z x) + B z (B x y) = 0` for a
mock-Lie bracket. -/
theorem IsMockLieBracket.jacobi_right {B : A →ₗ[R] A →ₗ[R] A}
    (hB : PaperLib.LinearMap.IsMockLieBracket B) (x y z : A) :
    B x (B y z) + B y (B z x) + B z (B x y) = 0 := by
  rw [hB.comm x (B y z), hB.comm y (B z x), hB.comm z (B x y)]
  exact hB.jacobi y z x

end MockLieJacobiRight

section BilinAlgJacobiJordan
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {B : A →ₗ[R] A →ₗ[R] A}

/-- Equipping `BilinAlg B` with `NonUnitalNonAssocCommRing` from
`PaperLib.LinearMap.IsMockLieBracket B`. -/
@[expose, instance_reducible]
def BilinAlg.nonUnitalNonAssocCommRing (hB : PaperLib.LinearMap.IsMockLieBracket B) :
    NonUnitalNonAssocCommRing (BilinAlg B) where
  mul_comm x y := BilinAlg.ext (hB.comm x.val y.val)

/-- Every mock-Lie bracket `B` makes `BilinAlg B` a Jacobi–Jordan algebra. -/
theorem IsMockLieBracket.isJacobiJordan_bilinAlg (hB : PaperLib.LinearMap.IsMockLieBracket B) :
    @IsJacobiJordan (BilinAlg B) (BilinAlg.nonUnitalNonAssocCommRing hB) :=
  let _ := BilinAlg.nonUnitalNonAssocCommRing hB
  ⟨fun x y z ↦ BilinAlg.ext (hB.jacobi x.val y.val z.val)⟩

end BilinAlgJacobiJordan

end LinearMap

namespace IsJacobiJordan

/-- Every `IsJacobiJordan` `R`-algebra induces a `PaperLib.LinearMap.IsMockLieBracket` on
`LinearMap.mul R A`. -/
theorem isMockLieBracket_mul {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsJacobiJordan A] :
    PaperLib.LinearMap.IsMockLieBracket (LinearMap.mul R A) :=
  PaperLib.LinearMap.isMockLieBracket_iff.mpr ⟨mul_comm, IsJacobiJordan.jacobi⟩

end IsJacobiJordan

namespace JacobiJordan

/-- Bridging `JacobiJordan.IsRep` to `PaperLib.LinearMap.IsMockLieRep (LinearMap.mul R A)`. -/
theorem IsRep.isMockLieRep {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]
    {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) :
    PaperLib.LinearMap.IsMockLieRep (LinearMap.mul R A) ρ := by
  rw [PaperLib.LinearMap.isMockLieRep_iff]
  intro x y
  rw [LinearMap.mul_apply', hρ x y, neg_mul]
  abel

end JacobiJordan

namespace LinearMap

section JacobiJordanRepBridge
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]

/-- Equivalence between `PaperLib.LinearMap.IsMockLieRep (LinearMap.mul R A) ρ` and
`JacobiJordan.IsRep ρ` on a commutative non-associative `R`-algebra `A`. -/
theorem isMockLieRep_mul_iff_isRep (ρ : A →ₗ[R] Module.End R V) :
    PaperLib.LinearMap.IsMockLieRep (LinearMap.mul R A) ρ ↔ JacobiJordan.IsRep ρ := by
  rw [PaperLib.LinearMap.isMockLieRep_iff, JacobiJordan.isRep_def]
  refine forall₂_congr fun x y ↦ ?_
  rw [LinearMap.mul_apply']
  have hneg : -(ρ x * ρ y + ρ y * ρ x) = -ρ x * ρ y - ρ y * ρ x := by
    rw [neg_mul]; abel
  rw [hneg]

end JacobiJordanRepBridge

/-! ### 2. Representations, Negative-Dual Action, Coadjoint, and Semidirect Products -/

section DualAction
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Unnegated transpose operator family `f ↦ (x ↦ (f x).dualMap)`. -/
def dualTransposeAction (f : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x := (f x).dualMap
  map_add' _ _ := by ext _ _; simp
  map_smul' _ _ := by ext _ _; simp

/-- Definitional unfolding of `LinearMap.dualTransposeAction`. -/
theorem dualTransposeAction_def (f : A →ₗ[R] Module.End R V) (x : A) :
    dualTransposeAction f x = (f x).dualMap := by rfl

@[simp, grind =] theorem dualTransposeAction_apply_apply (f : A →ₗ[R] Module.End R V)
    (x : A) (α : Module.Dual R V) (v : V) :
    dualTransposeAction f x α v = α (f x v) := by rfl

@[simp, grind =] theorem dualTransposeAction_zero :
    dualTransposeAction (0 : A →ₗ[R] Module.End R V) = 0 := by
  ext x α v; simp

@[simp, grind =] theorem dualTransposeAction_add (f g : A →ₗ[R] Module.End R V) :
    dualTransposeAction (f + g) = dualTransposeAction f + dualTransposeAction g := by
  ext x α v; simp

@[simp, grind =] theorem dualTransposeAction_neg (f : A →ₗ[R] Module.End R V) :
    dualTransposeAction (-f) = -dualTransposeAction f := by
  ext x α v; simp

@[simp, grind =] theorem dualTransposeAction_smul (r : R) (f : A →ₗ[R] Module.End R V) :
    dualTransposeAction (r • f) = r • dualTransposeAction f := by
  ext x α v; simp

/-- Negative-transpose operator family `f^*` defined by `⟨f^*(x) α, u⟩ = -⟨α, f(x) u⟩`. -/
def negDualAction (f : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  -dualTransposeAction f

/-- Definitional unfolding of `LinearMap.negDualAction`. -/
theorem negDualAction_def (f : A →ₗ[R] Module.End R V) :
    negDualAction f = -dualTransposeAction f := by rfl

@[simp, grind =] theorem negDualAction_apply_apply (f : A →ₗ[R] Module.End R V)
    (x : A) (α : Module.Dual R V) (v : V) :
    negDualAction f x α v = -α (f x v) := by rfl

/-- Double negation of `negDualAction` recovers `dualTransposeAction`. -/
theorem neg_negDualAction_eq (f : A →ₗ[R] Module.End R V) :
    -negDualAction f = dualTransposeAction f := by
  rw [negDualAction_def, neg_neg]

@[simp, grind =] theorem negDualAction_zero :
    negDualAction (0 : A →ₗ[R] Module.End R V) = 0 := by
  ext x α v; simp

@[simp, grind =] theorem negDualAction_add (f g : A →ₗ[R] Module.End R V) :
    negDualAction (f + g) = negDualAction f + negDualAction g := by
  ext x α v; simp [add_comm]

@[simp, grind =] theorem negDualAction_neg (f : A →ₗ[R] Module.End R V) :
    negDualAction (-f) = -negDualAction f := by
  ext x α v; simp

@[simp, grind =] theorem negDualAction_smul (r : R) (f : A →ₗ[R] Module.End R V) :
    negDualAction (r • f) = r • negDualAction f := by
  ext x α v; simp

end DualAction

section MockLieRep
variable {R L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Pointwise characterization of `PaperLib.LinearMap.IsMockLieRep`. -/
theorem isMockLieRep_iff_apply {bracket : L →ₗ[R] L →ₗ[R] L} {ρ : L →ₗ[R] Module.End R V} :
    PaperLib.LinearMap.IsMockLieRep bracket ρ ↔
      ∀ (x y : L) (v : V), ρ (bracket x y) v = -(ρ x (ρ y v) + ρ y (ρ x v)) := by
  rw [PaperLib.LinearMap.isMockLieRep_iff]
  refine ⟨fun h x y v ↦ ?_, fun h x y ↦ LinearMap.ext fun v ↦ h x y v⟩
  rw [h x y]
  rfl

/-- Operator form of the mock-Lie representation identity. -/
theorem IsMockLieRep.map_bracket {bracket : L →ₗ[R] L →ₗ[R] L} {ρ : L →ₗ[R] Module.End R V}
    (h : PaperLib.LinearMap.IsMockLieRep bracket ρ) (x y : L) :
    ρ (bracket x y) = -(ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ x) :=
  PaperLib.LinearMap.isMockLieRep_iff.mp h x y

/-- Elementwise form of the mock-Lie representation identity. -/
theorem IsMockLieRep.map_bracket_apply {bracket : L →ₗ[R] L →ₗ[R] L}
    {ρ : L →ₗ[R] Module.End R V} (h : PaperLib.LinearMap.IsMockLieRep bracket ρ)
    (x y : L) (v : V) :
    ρ (bracket x y) v = -(ρ x (ρ y v) + ρ y (ρ x v)) :=
  (isMockLieRep_iff_apply.mp h) x y v

/-- The zero representation is a mock-Lie representation. -/
theorem isMockLieRep_zero (bracket : L →ₗ[R] L →ₗ[R] L) :
    PaperLib.LinearMap.IsMockLieRep bracket (0 : L →ₗ[R] Module.End R V) :=
  PaperLib.LinearMap.isMockLieRep_iff.mpr fun _ _ ↦ by ext; simp

/-- Conjugating a mock-Lie representation along a linear equivalence `e : V ≃ₗ[R] W` yields a
mock-Lie representation on `W`. -/
theorem IsMockLieRep.conj {bracket : L →ₗ[R] L →ₗ[R] L} {ρ : L →ₗ[R] Module.End R V}
    (h : PaperLib.LinearMap.IsMockLieRep bracket ρ) (e : V ≃ₗ[R] W) :
    PaperLib.LinearMap.IsMockLieRep bracket (e.conj.toLinearMap ∘ₗ ρ) := by
  rw [isMockLieRep_iff_apply]
  intro x y w
  simp only [comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply,
    e.symm_apply_apply, IsMockLieRep.map_bracket_apply h, map_neg, map_add]

/-- **Dual representation of a mock-Lie algebra**: if `(V; ρ)` is a representation of
`(L, bracket)`, then `(V^*; -ρ^*)` is also a representation of `(L, bracket)`. -/
theorem IsMockLieRep.neg_negDualAction {bracket : L →ₗ[R] L →ₗ[R] L}
    {ρ : L →ₗ[R] Module.End R V} (h : PaperLib.LinearMap.IsMockLieRep bracket ρ) :
    PaperLib.LinearMap.IsMockLieRep bracket (-negDualAction ρ) := by
  rw [neg_negDualAction_eq, isMockLieRep_iff_apply]
  intro x y α
  ext v
  simp only [LinearMap.neg_apply, LinearMap.add_apply, dualTransposeAction_apply_apply,
    IsMockLieRep.map_bracket_apply h, map_neg, map_add]
  abel

/-- **Coadjoint representation**: `-negDualAction bracket` is a representation of a mock-Lie
bracket `bracket` on `Module.Dual R L`. -/
theorem IsMockLieBracket.isMockLieRep_coadjoint {bracket : L →ₗ[R] L →ₗ[R] L}
    (h : PaperLib.LinearMap.IsMockLieBracket bracket) :
    PaperLib.LinearMap.IsMockLieRep bracket (-negDualAction bracket) :=
  IsMockLieRep.neg_negDualAction h.isMockLieRep_leftMul

/-- Semidirect product mock-Lie bracket `{x + u, y + v}_⋉ = {x, y} + ρ(x) v + ρ(y) u` on
`L × V`. -/
def semidirectMockLieBracket (bracket : L →ₗ[R] L →ₗ[R] L)
    (ρ : L →ₗ[R] Module.End R V) : (L × V) →ₗ[R] (L × V) →ₗ[R] (L × V) where
  toFun a :=
    { toFun := fun b ↦ (bracket a.1 b.1, ρ a.1 b.2 + ρ b.1 a.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      map_smul' := fun _ _ ↦ Prod.ext (by simp)
        (by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add]
          rfl) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp)
    (by
      simp only [coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, map_add]
      abel)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp)
    (by
      simp only [coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
        map_smul, smul_add]
      rfl)

/-- Definitional unfolding of `LinearMap.semidirectMockLieBracket`. -/
theorem semidirectMockLieBracket_def (bracket : L →ₗ[R] L →ₗ[R] L)
    (ρ : L →ₗ[R] Module.End R V) (a b : L × V) :
    semidirectMockLieBracket bracket ρ a b = (bracket a.1 b.1, ρ a.1 b.2 + ρ b.1 a.2) := by rfl

@[simp, grind =] theorem semidirectMockLieBracket_apply (bracket : L →ₗ[R] L →ₗ[R] L)
    (ρ : L →ₗ[R] Module.End R V) (x y : L) (u v : V) :
    semidirectMockLieBracket bracket ρ (x, u) (y, v) = (bracket x y, ρ x v + ρ y u) := by rfl

/-- **Semidirect product characterization**: for a mock-Lie algebra `(L, bracket)`, `(V; ρ)` is a
representation of `(L, bracket)` if and only if `semidirectMockLieBracket bracket ρ` makes `L × V`
a mock-Lie algebra. -/
theorem isMockLieBracket_semidirectMockLieBracket_iff {bracket : L →ₗ[R] L →ₗ[R] L}
    (h : PaperLib.LinearMap.IsMockLieBracket bracket) (ρ : L →ₗ[R] Module.End R V) :
    PaperLib.LinearMap.IsMockLieBracket (semidirectMockLieBracket bracket ρ) ↔
      PaperLib.LinearMap.IsMockLieRep bracket ρ := by
  rw [PaperLib.LinearMap.isMockLieBracket_iff, isMockLieRep_iff_apply]
  refine ⟨fun ⟨_, hjac⟩ x y v ↦ ?_, fun hρ ↦ ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩⟩
  · have h2 := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, v))
    simp only [cyclicSum_apply, semidirectMockLieBracket_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.snd_add, Prod.snd_zero] at h2
    exact eq_neg_of_add_eq_zero_left (by rw [← h2]; abel)
  · exact Prod.ext (h.comm a.1 b.1) (add_comm _ _)
  · refine Prod.ext (h.jacobi a.1 b.1 c.1) ?_
    simp only [cyclicSum_apply, Prod.snd_add, semidirectMockLieBracket_def, Prod.snd_zero, map_add,
      hρ (a.1) (b.1) c.2, hρ (b.1) (c.1) a.2, hρ (c.1) (a.1) b.2]
    abel

/-- Constructing the semidirect product mock-Lie bracket from a mock-Lie algebra and
representation. -/
theorem IsMockLieBracket.semidirectMockLieBracket {bracket : L →ₗ[R] L →ₗ[R] L}
    (h : PaperLib.LinearMap.IsMockLieBracket bracket) {ρ : L →ₗ[R] Module.End R V}
    (hρ : PaperLib.LinearMap.IsMockLieRep bracket ρ) :
    PaperLib.LinearMap.IsMockLieBracket (semidirectMockLieBracket bracket ρ) :=
  (isMockLieBracket_semidirectMockLieBracket_iff h ρ).mpr hρ

end MockLieRep

/-! ### 3. Relative Rota–Baxter Operators of Weight `0` and Homomorphisms -/

section HomRelRB
variable {R L₁ L₂ V : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂] [AddCommGroup V] [Module R V]

/-- A linear map `f : L₁ →ₗ[R] L₂` is a *homomorphism of mock-Lie algebras* (or brackets) if it
preserves the bracket: `f (b₁ x y) = b₂ (f x) (f y)`. -/
def IsMockLieHom (b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂)
    (f : L₁ →ₗ[R] L₂) : Prop :=
  ∀ x y : L₁, f (b₁ x y) = b₂ (f x) (f y)

/-- Definitional unfolding of `LinearMap.IsMockLieHom`. -/
theorem isMockLieHom_def (b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂)
    (f : L₁ →ₗ[R] L₂) :
    IsMockLieHom b₁ b₂ f = (∀ x y : L₁, f (b₁ x y) = b₂ (f x) (f y)) := by rfl

@[simp, grind =] theorem isMockLieHom_iff {b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁}
    {b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂} {f : L₁ →ₗ[R] L₂} :
    IsMockLieHom b₁ b₂ f ↔ ∀ x y : L₁, f (b₁ x y) = b₂ (f x) (f y) := by rfl

/-- The identity linear map is a mock-Lie homomorphism. -/
theorem isMockLieHom_id (b : L₁ →ₗ[R] L₁ →ₗ[R] L₁) : IsMockLieHom b b LinearMap.id := by
  intro _ _; rfl

/-- Composition of mock-Lie homomorphisms is a mock-Lie homomorphism. -/
theorem IsMockLieHom.comp {L₃ : Type*} [AddCommGroup L₃] [Module R L₃]
    {b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁} {b₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂} {b₃ : L₃ →ₗ[R] L₃ →ₗ[R] L₃}
    {g : L₂ →ₗ[R] L₃} {f : L₁ →ₗ[R] L₂}
    (hg : IsMockLieHom b₂ b₃ g) (hf : IsMockLieHom b₁ b₂ f) :
    IsMockLieHom b₁ b₃ (g ∘ₗ f) := by
  intro x y
  rw [comp_apply, hf x y, hg (f x) (f y)]
  rfl

/-- `LinearMap.inl` embeds `L₁` into `semidirectMockLieBracket b₁ ρ` as a bracket homomorphism. -/
theorem isMockLieHom_inl_semidirect (b₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁)
    (ρ : L₁ →ₗ[R] Module.End R V) :
    IsMockLieHom b₁ (semidirectMockLieBracket b₁ ρ) (LinearMap.inl R L₁ V) := by
  intro x y; simp

/-- A linear map `T : V →ₗ[R] L₁` is a *relative Rota–Baxter operator of weight `0`* with respect
to `(L₁; ρ)` if `{T u, T v} = T (ρ (T u) v + ρ (T v) u)` for all `u, v ∈ V`. -/
def IsMockLieRelRotaBaxter (bracket : L₁ →ₗ[R] L₁ →ₗ[R] L₁)
    (ρ : L₁ →ₗ[R] Module.End R V) (T : V →ₗ[R] L₁) : Prop :=
  ∀ u v : V, bracket (T u) (T v) = T (ρ (T u) v + ρ (T v) u)

/-- Definitional unfolding of `LinearMap.IsMockLieRelRotaBaxter`. -/
theorem isMockLieRelRotaBaxter_def (bracket : L₁ →ₗ[R] L₁ →ₗ[R] L₁)
    (ρ : L₁ →ₗ[R] Module.End R V) (T : V →ₗ[R] L₁) :
    IsMockLieRelRotaBaxter bracket ρ T =
      (∀ u v : V, bracket (T u) (T v) = T (ρ (T u) v + ρ (T v) u)) := by rfl

@[simp, grind =] theorem isMockLieRelRotaBaxter_iff {bracket : L₁ →ₗ[R] L₁ →ₗ[R] L₁}
    {ρ : L₁ →ₗ[R] Module.End R V} {T : V →ₗ[R] L₁} :
    IsMockLieRelRotaBaxter bracket ρ T ↔
      ∀ u v : V, bracket (T u) (T v) = T (ρ (T u) v + ρ (T v) u) := by rfl

/-- Induced bilinear bracket `{u, v}_T = ρ (T u) v + ρ (T v) u` associated to a linear map
`T : V →ₗ[R] L₁` and representation `ρ`. -/
def mockLieRBBracket (ρ : L₁ →ₗ[R] Module.End R V) (T : V →ₗ[R] L₁) :
    V →ₗ[R] V →ₗ[R] V where
  toFun u :=
    { toFun := fun v ↦ ρ (T u) v + ρ (T v) u
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_add]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_add]; rfl

/-- Definitional unfolding of `LinearMap.mockLieRBBracket`. -/
theorem mockLieRBBracket_def (ρ : L₁ →ₗ[R] Module.End R V) (T : V →ₗ[R] L₁) (u v : V) :
    mockLieRBBracket ρ T u v = ρ (T u) v + ρ (T v) u := by rfl

@[simp, grind =] theorem mockLieRBBracket_apply (ρ : L₁ →ₗ[R] Module.End R V)
    (T : V →ₗ[R] L₁) (u v : V) :
    mockLieRBBracket ρ T u v = ρ (T u) v + ρ (T v) u := by rfl

/-- A relative Rota–Baxter operator `T` of weight `0` induces a mock-Lie algebra structure
`mockLieRBBracket ρ T` on `V`, and `T` is a mock-Lie homomorphism
`(V, {_ , _}_T) → (L₁, {_, _})`. -/
theorem isMockLieBracket_mockLieRBBracket {bracket : L₁ →ₗ[R] L₁ →ₗ[R] L₁}
    {ρ : L₁ →ₗ[R] Module.End R V} {T : V →ₗ[R] L₁}
    (hρ : PaperLib.LinearMap.IsMockLieRep bracket ρ)
    (hT : IsMockLieRelRotaBaxter bracket ρ T) :
    PaperLib.LinearMap.IsMockLieBracket (mockLieRBBracket ρ T) ∧
      IsMockLieHom (mockLieRBBracket ρ T) bracket T := by
  refine ⟨PaperLib.LinearMap.isMockLieBracket_iff.mpr ⟨fun u v ↦ add_comm _ _, fun u v w ↦ ?_⟩,
    fun u v ↦ (hT u v).symm⟩
  simp only [cyclicSum_apply, mockLieRBBracket_apply]
  rw [← hT u v, ← hT v w, ← hT w u]
  simp only [map_add, IsMockLieRep.map_bracket_apply hρ]
  abel

end HomRelRB

/-! ### 4. Characteristic-Free Separation Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Three-dimensional 2-nilpotent symmetric bilinear bracket on `Fin 3 → R` with `{e₀, e₁} = e₂`
and all other basis brackets vanishing, yielding a non-abelian mock-Lie algebra over every
nontrivial commutative ring `R`. -/
def twoNilpMockLieBracket : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ if i = 2 then x 0 * y 1 + x 1 * y 0 else 0
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by
    ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by
    ext y i; fin_cases i <;> simp; ring

/-- Definitional unfolding of `LinearMap.twoNilpMockLieBracket`. -/
theorem twoNilpMockLieBracket_def (x y : Fin 3 → R) :
    twoNilpMockLieBracket R x y = fun i ↦ if i = 2 then x 0 * y 1 + x 1 * y 0 else 0 := by rfl

@[simp, grind =] theorem twoNilpMockLieBracket_apply (x y : Fin 3 → R) (i : Fin 3) :
    twoNilpMockLieBracket R x y i = if i = 2 then x 0 * y 1 + x 1 * y 0 else 0 := by rfl

/-- `twoNilpMockLieBracket R` is a mock-Lie algebra over every commutative ring `R`. -/
theorem isMockLieBracket_twoNilpMockLieBracket :
    PaperLib.LinearMap.IsMockLieBracket (twoNilpMockLieBracket R) := by
  rw [PaperLib.LinearMap.isMockLieBracket_iff]
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp; ring
  · ext i; fin_cases i <;> simp [cyclicSum_apply]

/-- Over any nontrivial commutative ring `R`, `twoNilpMockLieBracket R` has a nonzero bracket. -/
theorem exists_ne_zero_twoNilpMockLieBracket [Nontrivial R] :
    ∃ x y : Fin 3 → R, twoNilpMockLieBracket R x y ≠ 0 := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 1 then 1 else 0, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  simp at h2

/-- Two-dimensional symmetric bilinear bracket on `Fin 2 → R` with `{e₀, e₀} = e₀`, violating the
Jacobi identity whenever `3 ≠ 0` in `R`. -/
def nonMockLieBracket : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ if i = 0 then x 0 * y 0 else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' _ _ := by ext y i; fin_cases i <;> simp [add_mul]
  map_smul' _ _ := by ext y i; fin_cases i <;> simp [mul_assoc]

/-- Definitional unfolding of `LinearMap.nonMockLieBracket`. -/
theorem nonMockLieBracket_def (x y : Fin 2 → R) :
    nonMockLieBracket R x y = fun i ↦ if i = 0 then x 0 * y 0 else 0 := by rfl

@[simp, grind =] theorem nonMockLieBracket_apply (x y : Fin 2 → R) (i : Fin 2) :
    nonMockLieBracket R x y i = if i = 0 then x 0 * y 0 else 0 := by rfl

/-- Over any commutative ring `R` with `(3 : R) ≠ 0`, `nonMockLieBracket R` is symmetric yet not a
mock-Lie bracket. -/
theorem not_isMockLieBracket_nonMockLieBracket (h3 : (3 : R) ≠ 0) :
    ¬ PaperLib.LinearMap.IsMockLieBracket (nonMockLieBracket R) := by
  intro h
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  have hjac := congrFun (h.jacobi e₀ e₀ e₀) 0
  simp only [nonMockLieBracket_apply, Pi.add_apply, Pi.zero_apply, e₀] at hjac
  apply h3
  calc (3 : R) = 1 * (1 * 1) + 1 * (1 * 1) + 1 * (1 * 1) := by ring
    _ = 0 := by simpa using hjac

end Witnesses
end LinearMap
