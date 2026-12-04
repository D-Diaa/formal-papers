module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Torsion Tate Twists, Cyclotomic Weight Characters, and Matlis–Pontryagin Duality

In $\ell$-adic étale cohomology over a scheme $X$ on which $\ell$ is invertible (Deligne,
SGA 4½, *Dualité*, §1, and Milne, *Étale Cohomology*, Ch. V, §1 and Ch. VI, §11), top-degree trace
maps and Gysin pushforwards shift cohomological degrees by even integers while twisting Galois and
Frobenius actions by integer tensor powers of $\mu_{\ell^n}$. Because $\Lambda_n =
\mathbb{Z}/\ell^n\mathbb{Z}$ is a finite self-injective ring rather than a field for $n \ge 2$,
Poincaré duality is formulated via Matlis–Pontryagin $\Lambda_n$-linear duality
$M^\vee = \mathrm{Hom}_{\Lambda_n}(M, \Lambda_n)$. This module develops:

1. **Torsion Tate twist modules and cyclotomic actions (`TateTwistMod`, `CyclotomicAction`)**:
   rank-one $\mathbb{Z}/\ell^n\mathbb{Z}$-modules indexed by Tate weights $r \in \mathbb{Z}$,
   canonical basis generators `tateTwistGen`, weight-zero trivialization `tateTwistZeroEquiv`,
   and linear Galois/Frobenius representations acting via integer powers
   $\chi(g)^r \in (\mathbb{Z}/\ell^n\mathbb{Z})^\times$.
2. **Tensor additivity, dual twist inversion, equivariance, and adic reduction**:
   the bilinear twist pairing `tateTwistCup`, the tensor-product isomorphism
   `tateTwistTensorEquiv : Λ_n(r) ⊗ Λ_n(s) ≃ₗ[Λ_n] Λ_n(r + s)`, dual twist inversion
   `tateTwistDualEquiv : Dual Λ_n (Λ_n(r)) ≃ₗ[Λ_n] Λ_n(-r)`, cyclotomic equivariance of both
   operations, and surjective projective-limit transitions `tateTwistReduce` for $m \le n$.
3. **Matlis–Pontryagin reflexivity and perfect bilinear pairings (`IsMatlisReflexive`)**:
   closure of Matlis reflexivity under `ZMod N`, `TateTwistMod`, finite products, and finite
   indexed families, together with the fundamental upgrade theorem proving that any two-sided
   nondegenerate `ZMod N`-bilinear pairing between finite Matlis-reflexive modules enforces equal
   cardinalities and upgrades both left and right adjoint transposes to `LinearEquiv`s.

## Main declarations

- `AlgebraicGeometry.EtaleCohomology.TateTwistMod`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistGen`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistCoordEquiv`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistZeroEquiv`
- `AlgebraicGeometry.EtaleCohomology.CyclotomicAction`,
  `AlgebraicGeometry.EtaleCohomology.CyclotomicAction.act`,
  `AlgebraicGeometry.EtaleCohomology.trivialCyclotomicAction`,
  `AlgebraicGeometry.EtaleCohomology.unitGroupCyclotomicAction`
- `AlgebraicGeometry.EtaleCohomology.tateTwistCup`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistTensorEquiv`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistDualEquiv`,
  `AlgebraicGeometry.EtaleCohomology.CyclotomicAction.act_tateTwistCup`,
  `AlgebraicGeometry.EtaleCohomology.CyclotomicAction.tateTwistDual_equivariant`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistReduce`,
  `AlgebraicGeometry.EtaleCohomology.surjective_tateTwistReduce`,
  `AlgebraicGeometry.EtaleCohomology.tateTwistReduce_comp`
- `AlgebraicGeometry.EtaleCohomology.IsMatlisReflexive`,
  `AlgebraicGeometry.EtaleCohomology.instIsMatlisReflexivePUnit`,
  `AlgebraicGeometry.EtaleCohomology.instIsMatlisReflexiveZMod`,
  `AlgebraicGeometry.EtaleCohomology.instIsMatlisReflexiveTateTwistMod`,
  `AlgebraicGeometry.EtaleCohomology.instIsMatlisReflexiveProd`,
  `AlgebraicGeometry.EtaleCohomology.instIsMatlisReflexivePi`,
  `AlgebraicGeometry.EtaleCohomology.isMatlisReflexive_of_linearEquiv`,
  `AlgebraicGeometry.EtaleCohomology.card_eq_of_nondegenerate_pairing`,
  `AlgebraicGeometry.EtaleCohomology.bijective_left_of_nondegenerate_pairing`,
  `AlgebraicGeometry.EtaleCohomology.bijective_right_of_nondegenerate_pairing`,
  `AlgebraicGeometry.EtaleCohomology.perfectLeftEquivOfNondegenerate`,
  `AlgebraicGeometry.EtaleCohomology.perfectRightEquivOfNondegenerate`,
  `AlgebraicGeometry.EtaleCohomology.bijective_eval_zmod`,
  `AlgebraicGeometry.EtaleCohomology.bijective_eval_tateTwistMod`
- `AlgebraicGeometry.EtaleCohomology.nontrivial_tateTwistMod_witness`,
  `AlgebraicGeometry.EtaleCohomology.nontrivial_cyclotomicAction_zmod4_witness`
-/

@[expose] public noncomputable section

open TensorProduct

namespace AlgebraicGeometry.EtaleCohomology

/-! ### 1. Torsion Tate Twist Modules and Basic Module Instances -/

/-- The torsion Tate twist module `(ℤ/ℓ^n ℤ)(r)` at prime/base `ℓ`, adic level `n`, and integer
Tate weight `r : ℤ`, realized as a rank-one `ZMod (ℓ ^ n)`-module indexed by `r`. -/
structure TateTwistMod (ℓ n : ℕ) (r : ℤ) : Type where
  /-- Underlying `ZMod (ℓ ^ n)`-coordinate with respect to the canonical twist generator `e_r`. -/
  val : ZMod (ℓ ^ n)
  deriving DecidableEq

namespace TateTwistMod

/-- Extensionality for elements of `TateTwistMod ℓ n r`. -/
theorem ext {ℓ n : ℕ} {r : ℤ} {x y : TateTwistMod ℓ n r} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- Zero element of `TateTwistMod ℓ n r`. -/
scoped instance instZero (ℓ n : ℕ) (r : ℤ) : Zero (TateTwistMod ℓ n r) where
  zero := ⟨0⟩

/-- Addition on `TateTwistMod ℓ n r`. -/
scoped instance instAdd (ℓ n : ℕ) (r : ℤ) : Add (TateTwistMod ℓ n r) where
  add x y := ⟨x.val + y.val⟩

/-- Negation on `TateTwistMod ℓ n r`. -/
scoped instance instNeg (ℓ n : ℕ) (r : ℤ) : Neg (TateTwistMod ℓ n r) where
  neg x := ⟨-x.val⟩

/-- Subtraction on `TateTwistMod ℓ n r`. -/
scoped instance instSub (ℓ n : ℕ) (r : ℤ) : Sub (TateTwistMod ℓ n r) where
  sub x y := ⟨x.val - y.val⟩

/-- Natural-number scalar multiplication on `TateTwistMod ℓ n r`. -/
scoped instance instNSMul (ℓ n : ℕ) (r : ℤ) : SMul ℕ (TateTwistMod ℓ n r) where
  smul k x := ⟨k • x.val⟩

/-- Integer scalar multiplication on `TateTwistMod ℓ n r`. -/
scoped instance instZSMul (ℓ n : ℕ) (r : ℤ) : SMul ℤ (TateTwistMod ℓ n r) where
  smul k x := ⟨k • x.val⟩

/-- Abelian group structure on `TateTwistMod ℓ n r`. -/
scoped instance instAddCommGroup (ℓ n : ℕ) (r : ℤ) : AddCommGroup (TateTwistMod ℓ n r) where
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul k x := k • x
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ k x := ext (succ_nsmul x.val k)
  zsmul k x := k • x
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

/-- Left `ZMod (ℓ ^ n)`-scalar multiplication on `TateTwistMod ℓ n r`. -/
scoped instance instSMulZMod (ℓ n : ℕ) (r : ℤ) : SMul (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r) where
  smul a x := ⟨a * x.val⟩

/-- `ZMod (ℓ ^ n)`-module structure on `TateTwistMod ℓ n r`. -/
scoped instance instModuleZMod (ℓ n : ℕ) (r : ℤ) :
    Module (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r) where
  one_smul x := ext (one_mul x.val)
  mul_smul a b x := ext (mul_assoc a b x.val)
  smul_zero a := ext (mul_zero a)
  smul_add a x y := ext (mul_add a x.val y.val)
  add_smul a b x := ext ( right_distrib a b x.val )
  zero_smul x := ext (zero_mul x.val)

/-- Coordinate of `0 : TateTwistMod ℓ n r`. -/
@[scoped simp]
theorem val_zero (ℓ n : ℕ) (r : ℤ) : (0 : TateTwistMod ℓ n r).val = 0 := rfl

/-- Coordinate of `x + y` in `TateTwistMod ℓ n r`. -/
@[scoped simp]
theorem val_add {ℓ n : ℕ} {r : ℤ} (x y : TateTwistMod ℓ n r) :
    (x + y).val = x.val + y.val := rfl

/-- Coordinate of `-x` in `TateTwistMod ℓ n r`. -/
@[scoped simp]
theorem val_neg {ℓ n : ℕ} {r : ℤ} (x : TateTwistMod ℓ n r) : (-x).val = -x.val := rfl

/-- Coordinate of `x - y` in `TateTwistMod ℓ n r`. -/
@[scoped simp]
theorem val_sub {ℓ n : ℕ} {r : ℤ} (x y : TateTwistMod ℓ n r) :
    (x - y).val = x.val - y.val := rfl

/-- Coordinate of `a • x` in `TateTwistMod ℓ n r`. -/
@[scoped simp]
theorem val_smul {ℓ n : ℕ} {r : ℤ} (a : ZMod (ℓ ^ n)) (x : TateTwistMod ℓ n r) :
    (a • x).val = a * x.val := rfl

end TateTwistMod

open scoped TateTwistMod

/-- Canonical basis generator `e_r` of `TateTwistMod ℓ n r`. -/
def tateTwistGen (ℓ n : ℕ) (r : ℤ) : TateTwistMod ℓ n r := ⟨1⟩

/-- Coordinate of the canonical generator `tateTwistGen ℓ n r`. -/
@[scoped simp]
theorem val_tateTwistGen (ℓ n : ℕ) (r : ℤ) : (tateTwistGen ℓ n r).val = 1 := rfl

/-- Every element `x : TateTwistMod ℓ n r` expands uniquely as `x.val • tateTwistGen ℓ n r`. -/
theorem smul_tateTwistGen_eq {ℓ n : ℕ} {r : ℤ} (x : TateTwistMod ℓ n r) :
    x.val • tateTwistGen ℓ n r = x := by
  apply TateTwistMod.ext
  exact mul_one x.val

/-- Coordinate `ZMod (ℓ ^ n)`-linear equivalence `TateTwistMod ℓ n r ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)`
evaluating at the basis generator `e_r`. -/
def tateTwistCoordEquiv (ℓ n : ℕ) (r : ℤ) :
    TateTwistMod ℓ n r ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n) where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨a⟩
  left_inv _ := TateTwistMod.ext rfl
  right_inv _ := rfl

/-- Forward application of `tateTwistCoordEquiv`. -/
@[scoped simp]
theorem tateTwistCoordEquiv_apply {ℓ n : ℕ} {r : ℤ} (x : TateTwistMod ℓ n r) :
    tateTwistCoordEquiv ℓ n r x = x.val := rfl

/-- Inverse application of `tateTwistCoordEquiv`. -/
@[scoped simp]
theorem tateTwistCoordEquiv_symm_apply {ℓ n : ℕ} {r : ℤ} (a : ZMod (ℓ ^ n)) :
    (tateTwistCoordEquiv ℓ n r).symm a = a • tateTwistGen ℓ n r := by
  apply TateTwistMod.ext
  exact (mul_one a).symm

/-- Weight-zero canonical trivialization `(ℤ/ℓ^n ℤ)(0) ≃ₗ[ℤ/ℓ^n ℤ] ℤ/ℓ^n ℤ`. -/
def tateTwistZeroEquiv (ℓ n : ℕ) :
    TateTwistMod ℓ n 0 ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n) :=
  tateTwistCoordEquiv ℓ n 0

/-- Evaluation of `tateTwistZeroEquiv` on `tateTwistGen ℓ n 0`. -/
@[scoped simp]
theorem tateTwistZeroEquiv_gen (ℓ n : ℕ) :
    tateTwistZeroEquiv ℓ n (tateTwistGen ℓ n 0) = 1 := rfl

/-- Reindexing equivalence between equal Tate weights `r = s`. -/
def tateTwistCastEquiv (ℓ n : ℕ) {r s : ℤ} (_hrs : r = s) :
    TateTwistMod ℓ n r ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n s where
  toFun x := ⟨x.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val⟩
  left_inv _ := TateTwistMod.ext rfl
  right_inv _ := TateTwistMod.ext rfl

/-! ### 2. Cyclotomic Weight Characters and Galois Equivariance -/

/-- A cyclotomic weight action of a group `G` at adic level `(ℓ, n)` is a multiplicative character
`χ : G →* (ZMod (ℓ ^ n))ˣ`, through which `G` acts on `(ℤ/ℓ^n ℤ)(r)` via `χ(g)^r`. -/
structure CyclotomicAction (G : Type*) [Group G] (ℓ n : ℕ) : Type _ where
  /-- Underlying mod-`ℓ^n` cyclotomic character `G →* (ZMod (ℓ ^ n))ˣ`. -/
  char : G →* (ZMod (ℓ ^ n))ˣ

namespace CyclotomicAction

variable {G : Type*} [Group G] {ℓ n : ℕ}

/-- Linear endomorphism of `TateTwistMod ℓ n r` given by `g : G` in weight `r : ℤ`, multiplying
by `((A.char g) ^ r : (ZMod (ℓ ^ n))ˣ)`. -/
def act (A : CyclotomicAction G ℓ n) (r : ℤ) (g : G) :
    TateTwistMod ℓ n r →ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n r where
  toFun x := ⟨(((A.char g) ^ r : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * x.val⟩
  map_add' x y := TateTwistMod.ext (mul_add _ x.val y.val)
  map_smul' a x := TateTwistMod.ext (by
    dsimp only [RingHom.id_apply, TateTwistMod.val_smul]
    ring)

/-- Coordinate formula for `CyclotomicAction.act`. -/
@[scoped simp]
theorem val_act (A : CyclotomicAction G ℓ n) (r : ℤ) (g : G) (x : TateTwistMod ℓ n r) :
    (A.act r g x).val = (((A.char g) ^ r : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * x.val := rfl

/-- The identity element `1 : G` acts as the identity on `TateTwistMod ℓ n r`. -/
@[scoped simp]
theorem act_one (A : CyclotomicAction G ℓ n) (r : ℤ) (x : TateTwistMod ℓ n r) :
    A.act r 1 x = x := by
  apply TateTwistMod.ext
  rw [val_act, map_one, one_zpow, Units.val_one, one_mul]

/-- Group-law compatibility `A.act r (g₁ * g₂) x = A.act r g₁ (A.act r g₂ x)`. -/
theorem act_mul (A : CyclotomicAction G ℓ n) (r : ℤ) (g₁ g₂ : G) (x : TateTwistMod ℓ n r) :
    A.act r (g₁ * g₂) x = A.act r g₁ (A.act r g₂ x) := by
  apply TateTwistMod.ext
  rw [val_act, val_act, val_act, map_mul]
  have hcomm : Commute (A.char g₁) (A.char g₂) := Commute.all _ _
  rw [hcomm.mul_zpow, Units.val_mul, mul_assoc]

/-- Weight-zero invariance: `G` acts trivially on `TateTwistMod ℓ n 0`. -/
@[scoped simp]
theorem act_zero_weight (A : CyclotomicAction G ℓ n) (g : G) (x : TateTwistMod ℓ n 0) :
    A.act 0 g x = x := by
  apply TateTwistMod.ext
  rw [val_act, zpow_zero, Units.val_one, one_mul]

/-- Linear equivalence form of `CyclotomicAction.act`. -/
def actEquiv (A : CyclotomicAction G ℓ n) (r : ℤ) (g : G) :
    TateTwistMod ℓ n r ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n r :=
  LinearEquiv.ofLinearMap (A.act r g) (A.act r g⁻¹)
    (by
      ext x
      change A.act r g (A.act r g⁻¹ x) = x
      rw [← act_mul, mul_inv_cancel, act_one])
    (by
      ext x
      change A.act r g⁻¹ (A.act r g x) = x
      rw [← act_mul, inv_mul_cancel, act_one])

/-- Contragredient `ZMod (ℓ ^ n)`-linear action of `g : G` on `Module.Dual (ZMod (ℓ ^ n))
(TateTwistMod ℓ n r)` defined by `(g • φ)(x) = φ(g⁻¹ • x)`. -/
def contragredientAct (A : CyclotomicAction G ℓ n) (r : ℤ) (g : G) :
    Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r) →ₗ[ZMod (ℓ ^ n)]
      Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r) :=
  (A.act r g⁻¹).dualMap

/-- Evaluation of `contragredientAct` on a functional `φ` and element `x`. -/
@[scoped simp]
theorem contragredientAct_apply (A : CyclotomicAction G ℓ n) (r : ℤ) (g : G)
    (φ : Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r)) (x : TateTwistMod ℓ n r) :
    A.contragredientAct r g φ x = φ (A.act r g⁻¹ x) := rfl

end CyclotomicAction

/-- Ground realization 1 for `CyclotomicAction`: the trivial character `g ↦ 1` for any group `G`
(modeling étale cohomology over a separably closed base field). -/
def trivialCyclotomicAction (G : Type*) [Group G] (ℓ n : ℕ) : CyclotomicAction G ℓ n where
  char := 1

/-- Ground realization 2 for `CyclotomicAction`: the tautological full cyclotomic unit group
character `id : (ZMod (ℓ ^ n))ˣ →* (ZMod (ℓ ^ n))ˣ` (modeling the full cyclotomic Galois group
over `ℚ`). -/
def unitGroupCyclotomicAction (ℓ n : ℕ) : CyclotomicAction (ZMod (ℓ ^ n))ˣ ℓ n where
  char := MonoidHom.id (ZMod (ℓ ^ n))ˣ

/-! ### 3. Twist Tensor Pairing, Dual Inversion, and Projective Reduction Tower -/

/-- Bilinear Tate twist pairing `(ℤ/ℓ^n ℤ)(r) →ₗ (ℤ/ℓ^n ℤ)(s) →ₗ (ℤ/ℓ^n ℤ)(r + s)`. -/
def tateTwistCup (ℓ n : ℕ) (r s : ℤ) :
    TateTwistMod ℓ n r →ₗ[ZMod (ℓ ^ n)]
      TateTwistMod ℓ n s →ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n (r + s) where
  toFun x :=
    { toFun := fun y ↦ ⟨x.val * y.val⟩
      map_add' := fun y₁ y₂ ↦ TateTwistMod.ext (mul_add x.val y₁.val y₂.val)
      map_smul' := fun b y ↦ TateTwistMod.ext (by
        dsimp only [RingHom.id_apply, TateTwistMod.val_smul]
        ring) }
  map_add' x₁ x₂ := by
    ext y : 1
    exact TateTwistMod.ext (add_mul x₁.val x₂.val y.val)
  map_smul' a x := by
    ext y : 1
    exact TateTwistMod.ext (mul_assoc a x.val y.val)

/-- Coordinate evaluation of `tateTwistCup`. -/
@[scoped simp]
theorem val_tateTwistCup {ℓ n : ℕ} {r s : ℤ}
    (x : TateTwistMod ℓ n r) (y : TateTwistMod ℓ n s) :
    (tateTwistCup ℓ n r s x y).val = x.val * y.val := rfl

/-- Action of `tateTwistCup` on canonical basis generators: `e_r ⌣ e_s = e_{r+s}`. -/
@[scoped simp]
theorem tateTwistCup_gen (ℓ n : ℕ) (r s : ℤ) :
    tateTwistCup ℓ n r s (tateTwistGen ℓ n r) (tateTwistGen ℓ n s) =
      tateTwistGen ℓ n (r + s) := by
  apply TateTwistMod.ext
  exact one_mul 1

/-- Commutativity of `tateTwistCup` along `r + s = s + r`. -/
theorem tateTwistCup_comm {ℓ n : ℕ} {r s : ℤ}
    (x : TateTwistMod ℓ n r) (y : TateTwistMod ℓ n s) :
    tateTwistCup ℓ n r s x y =
      tateTwistCastEquiv ℓ n (add_comm s r) (tateTwistCup ℓ n s r y x) := by
  apply TateTwistMod.ext
  exact mul_comm x.val y.val

/-- Associativity of `tateTwistCup` along `(r + s) + t = r + (s + t)`. -/
theorem tateTwistCup_assoc {ℓ n : ℕ} {r s t : ℤ}
    (x : TateTwistMod ℓ n r) (y : TateTwistMod ℓ n s) (z : TateTwistMod ℓ n t) :
    tateTwistCastEquiv ℓ n (add_assoc r s t)
      (tateTwistCup ℓ n (r + s) t (tateTwistCup ℓ n r s x y) z) =
      tateTwistCup ℓ n r (s + t) x (tateTwistCup ℓ n s t y z) := by
  apply TateTwistMod.ext
  exact mul_assoc x.val y.val z.val

/-- Canonical `ZMod (ℓ ^ n)`-linear equivalence
`(ℤ/ℓ^n ℤ)(r) ⊗[ℤ/ℓ^n ℤ] (ℤ/ℓ^n ℤ)(s) ≃ₗ[ℤ/ℓ^n ℤ] (ℤ/ℓ^n ℤ)(r + s)`. -/
def tateTwistTensorEquiv (ℓ n : ℕ) (r s : ℤ) :
    (TateTwistMod ℓ n r ⊗[ZMod (ℓ ^ n)] TateTwistMod ℓ n s) ≃ₗ[ZMod (ℓ ^ n)]
      TateTwistMod ℓ n (r + s) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (tateTwistCup ℓ n r s))
    { toFun := fun z ↦ (z.val • tateTwistGen ℓ n r) ⊗ₜ[ZMod (ℓ ^ n)] tateTwistGen ℓ n s
      map_add' := fun z₁ z₂ ↦ by
        change ((z₁.val + z₂.val) • tateTwistGen ℓ n r) ⊗ₜ[ZMod (ℓ ^ n)] tateTwistGen ℓ n s = _
        rw [add_smul, add_tmul]
      map_smul' := fun a z ↦ by
        dsimp only [RingHom.id_apply]
        change ((a * z.val) • tateTwistGen ℓ n r) ⊗ₜ[ZMod (ℓ ^ n)] tateTwistGen ℓ n s = _
        rw [← smul_smul, smul_tmul'] }
    (by
      ext z
      apply TateTwistMod.ext
      change (z.val * 1) * 1 = z.val
      rw [mul_one, mul_one])
    (TensorProduct.ext' fun x y ↦ by
      change ((x.val * y.val) • tateTwistGen ℓ n r) ⊗ₜ[ZMod (ℓ ^ n)] tateTwistGen ℓ n s =
        x ⊗ₜ[ZMod (ℓ ^ n)] y
      have hx : x = x.val • tateTwistGen ℓ n r := (smul_tateTwistGen_eq x).symm
      have hy : y = y.val • tateTwistGen ℓ n s := (smul_tateTwistGen_eq y).symm
      conv_rhs => rw [hx, hy]
      rw [tmul_smul, smul_tmul', smul_smul, mul_comm y.val x.val])

/-- Action of `tateTwistTensorEquiv` on pure tensors `x ⊗ₜ y`. -/
@[scoped simp]
theorem tateTwistTensorEquiv_tmul {ℓ n : ℕ} {r s : ℤ}
    (x : TateTwistMod ℓ n r) (y : TateTwistMod ℓ n s) :
    tateTwistTensorEquiv ℓ n r s (x ⊗ₜ[ZMod (ℓ ^ n)] y) = tateTwistCup ℓ n r s x y := rfl

/-- Canonical twist duality equivalence
`Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r) ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n (-r)`. -/
def tateTwistDualEquiv (ℓ n : ℕ) (r : ℤ) :
    Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r) ≃ₗ[ZMod (ℓ ^ n)]
      TateTwistMod ℓ n (-r) where
  toFun φ := ⟨φ (tateTwistGen ℓ n r)⟩
  map_add' φ ψ := TateTwistMod.ext rfl
  map_smul' a φ := TateTwistMod.ext rfl
  invFun y :=
    { toFun := fun x ↦ y.val * x.val
      map_add' := fun x₁ x₂ ↦ mul_add y.val x₁.val x₂.val
      map_smul' := fun a x ↦ by
        dsimp only [RingHom.id_apply, TateTwistMod.val_smul]
        ring }
  left_inv φ := by
    ext x
    have hx : x = x.val • tateTwistGen ℓ n r := (smul_tateTwistGen_eq x).symm
    conv_rhs => rw [hx]
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  right_inv y := by
    apply TateTwistMod.ext
    exact mul_one y.val

/-- Coordinate formula for `tateTwistDualEquiv`. -/
@[scoped simp]
theorem val_tateTwistDualEquiv {ℓ n : ℕ} {r : ℤ}
    (φ : Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r)) :
    (tateTwistDualEquiv ℓ n r φ).val = φ (tateTwistGen ℓ n r) := rfl

/-- Cyclotomic equivariance of the Tate twist pairing:
`(g • x) ⌣ (g • y) = g • (x ⌣ y)` in `(ℤ/ℓ^n ℤ)(r + s)`. -/
theorem CyclotomicAction.act_tateTwistCup {G : Type*} [Group G] {ℓ n : ℕ}
    (A : CyclotomicAction G ℓ n) (r s : ℤ) (g : G)
    (x : TateTwistMod ℓ n r) (y : TateTwistMod ℓ n s) :
    tateTwistCup ℓ n r s (A.act r g x) (A.act s g y) =
      A.act (r + s) g (tateTwistCup ℓ n r s x y) := by
  apply TateTwistMod.ext
  rw [val_tateTwistCup, val_act, val_act, val_act, val_tateTwistCup, zpow_add, Units.val_mul]
  ring

/-- Cyclotomic equivariance of `tateTwistDualEquiv`: the contragredient action on `Λ_n(r)^∨`
corresponds to the weight-`(-r)` action on `Λ_n(-r)`. -/
theorem CyclotomicAction.tateTwistDual_equivariant {G : Type*} [Group G] {ℓ n : ℕ}
    (A : CyclotomicAction G ℓ n) (r : ℤ) (g : G)
    (φ : Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r)) :
    tateTwistDualEquiv ℓ n r (A.contragredientAct r g φ) =
      A.act (-r) g (tateTwistDualEquiv ℓ n r φ) := by
  apply TateTwistMod.ext
  rw [val_tateTwistDualEquiv, contragredientAct_apply, val_act, val_tateTwistDualEquiv]
  have hgen : A.act r g⁻¹ (tateTwistGen ℓ n r) =
      (((A.char g⁻¹) ^ r : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) • tateTwistGen ℓ n r := by
    apply TateTwistMod.ext
    rw [val_act, TateTwistMod.val_smul]
  rw [hgen, map_smul, smul_eq_mul, map_inv, inv_zpow', zpow_neg]

/-- Mod-`ℓ^m` reduction additive homomorphism `(ℤ/ℓ^n ℤ)(r) →+ (ℤ/ℓ^m ℤ)(r)` for `m ≤ n`. -/
def tateTwistReduce (ℓ : ℕ) {m n : ℕ} (hmn : m ≤ n) (r : ℤ) :
    TateTwistMod ℓ n r →+ TateTwistMod ℓ m r where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) x.val⟩
  map_zero' := TateTwistMod.ext (map_zero _)
  map_add' x y := TateTwistMod.ext (map_add _ x.val y.val)

/-- Coordinate formula for `tateTwistReduce`. -/
@[scoped simp]
theorem val_tateTwistReduce (ℓ : ℕ) {m n : ℕ} (hmn : m ≤ n) (r : ℤ) (x : TateTwistMod ℓ n r) :
    (tateTwistReduce ℓ hmn r x).val =
      ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m)) x.val := rfl

/-- Reduction `tateTwistReduce` sends `tateTwistGen ℓ n r` to `tateTwistGen ℓ m r`. -/
@[scoped simp]
theorem tateTwistReduce_gen (ℓ : ℕ) {m n : ℕ} (hmn : m ≤ n) (r : ℤ) :
    tateTwistReduce ℓ hmn r (tateTwistGen ℓ n r) = tateTwistGen ℓ m r := by
  apply TateTwistMod.ext
  exact map_one _

/-- Surjectivity of the mod-`ℓ^m` Tate twist reduction map `Λ_n(r) → Λ_m(r)` for `m ≤ n`. -/
theorem surjective_tateTwistReduce (ℓ : ℕ) {m n : ℕ} (hmn : m ≤ n) (r : ℤ) :
    Function.Surjective (tateTwistReduce ℓ hmn r) := by
  intro y
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (pow_dvd_pow ℓ hmn) y.val
  exact ⟨⟨a⟩, TateTwistMod.ext ha⟩

/-- Identity law `tateTwistReduce ℓ (le_refl n) r = AddMonoidHom.id _`. -/
@[scoped simp]
theorem tateTwistReduce_refl (ℓ n : ℕ) (r : ℤ) :
    tateTwistReduce ℓ (le_refl n) r = AddMonoidHom.id (TateTwistMod ℓ n r) := by
  ext x : 1
  apply TateTwistMod.ext
  simp only [val_tateTwistReduce, ZMod.castHom_self, RingHom.id_apply, AddMonoidHom.id_apply]

/-- Inverse-system transitivity `ρ_{m,k} ∘ ρ_{n,m} = ρ_{n,k}` for `k ≤ m ≤ n`. -/
theorem tateTwistReduce_comp (ℓ : ℕ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (r : ℤ) :
    (tateTwistReduce ℓ hkm r).comp (tateTwistReduce ℓ hmn r) =
      tateTwistReduce ℓ (le_trans hkm hmn) r := by
  ext x : 1
  apply TateTwistMod.ext
  simp only [AddMonoidHom.comp_apply, val_tateTwistReduce]
  have hcomp :
      (ZMod.castHom (pow_dvd_pow ℓ hkm) (ZMod (ℓ ^ k))).comp
        (ZMod.castHom (pow_dvd_pow ℓ hmn) (ZMod (ℓ ^ m))) =
        ZMod.castHom (pow_dvd_pow ℓ (le_trans hkm hmn)) (ZMod (ℓ ^ k)) :=
    Subsingleton.elim _ _
  exact RingHom.congr_fun hcomp x.val

/-- Compatibility of `tateTwistReduce` with `tateTwistCup`. -/
theorem tateTwistReduce_cup (ℓ : ℕ) {m n : ℕ} (hmn : m ≤ n) (r s : ℤ)
    (x : TateTwistMod ℓ n r) (y : TateTwistMod ℓ n s) :
    tateTwistReduce ℓ hmn (r + s) (tateTwistCup ℓ n r s x y) =
      tateTwistCup ℓ m r s (tateTwistReduce ℓ hmn r x) (tateTwistReduce ℓ hmn s y) := by
  apply TateTwistMod.ext
  simp only [val_tateTwistReduce, val_tateTwistCup, map_mul]

/-! ### 4. Matlis–Pontryagin Reflexivity and Upgrade of Nondegenerate Pairings -/

/-- A `ZMod N`-module `M` is **Matlis-reflexive** if `M` is finite (`0 < Nat.card M`) and its
`ZMod N`-linear dual `Module.Dual (ZMod N) M` has the same cardinality as `M`. Over a finite
self-injective ring `ZMod N` (`N ≥ 1`), this holds for all finitely generated modules and upgrades
any two-sided nondegenerate bilinear pairing to a pair of mutually inverse `LinearEquiv`s. -/
class IsMatlisReflexive (N : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod N) M] : Prop where
  /-- Positive finite `Nat.card` ensuring `Finite M` and `Nonempty M`. -/
  card_pos : 0 < Nat.card M
  /-- Exact Pontryagin–Matlis cardinality equality `|Hom_{ZMod N}(M, ZMod N)| = |M|`. -/
  card_dual_eq : Nat.card (Module.Dual (ZMod N) M) = Nat.card M

section MatlisReflexive

variable {N : ℕ}

/-- Every `IsMatlisReflexive N M` module is finite. -/
theorem finite_of_isMatlisReflexive (M : Type*) [AddCommGroup M] [Module (ZMod N) M]
    [hM : IsMatlisReflexive N M] : Finite M :=
  Nat.finite_of_card_ne_zero (Nat.ne_of_gt hM.card_pos)

/-- The `ZMod N`-linear dual of a Matlis-reflexive module is finite. -/
theorem finite_dual_of_isMatlisReflexive (M : Type*) [AddCommGroup M] [Module (ZMod N) M]
    [hM : IsMatlisReflexive N M] : Finite (Module.Dual (ZMod N) M) := by
  apply Nat.finite_of_card_ne_zero
  rw [hM.card_dual_eq]
  exact Nat.ne_of_gt hM.card_pos

/-- Transport of `IsMatlisReflexive N` across any `ZMod N`-linear equivalence `M ≃ₗ[ZMod N] M'`. -/
theorem isMatlisReflexive_of_linearEquiv {M M' : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup M'] [Module (ZMod N) M']
    (e : M ≃ₗ[ZMod N] M') [hM : IsMatlisReflexive N M] :
    IsMatlisReflexive N M' where
  card_pos := by
    rw [← Nat.card_congr e.toEquiv]
    exact hM.card_pos
  card_dual_eq := by
    have h1 : Nat.card (Module.Dual (ZMod N) M') = Nat.card (Module.Dual (ZMod N) M) :=
      Nat.card_congr e.dualMap.toEquiv
    have h2 : Nat.card M = Nat.card M' := Nat.card_congr e.toEquiv
    exact h1.trans (hM.card_dual_eq.trans h2)

/-- Ground instance 1 for `IsMatlisReflexive`: the zero module `PUnit` (`Nat.card = 1`). -/
scoped instance instIsMatlisReflexivePUnit (N : ℕ) : IsMatlisReflexive N PUnit where
  card_pos := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_punit, Nat.zero_lt_one]
  card_dual_eq := by
    have hsub : Subsingleton (Module.Dual (ZMod N) PUnit) := by
      refine ⟨fun f g ↦ ?_⟩
      ext ⟨⟩
      have hz : (PUnit.unit : PUnit) = 0 := rfl
      rw [hz, map_zero, map_zero]
    have huniq : Unique (Module.Dual (ZMod N) PUnit) :=
      { default := 0
        uniq := fun f ↦ hsub.elim f 0 }
    have hc1 : Nat.card (Module.Dual (ZMod N) PUnit) = 1 := Nat.card_unique
    have hc2 : Nat.card PUnit = 1 := Nat.card_unique
    exact hc1.trans hc2.symm

/-- Ground instance 2 for `IsMatlisReflexive`: the regular module `ZMod N` for `N ≥ 1`
(`Nat.card = N`). -/
scoped instance instIsMatlisReflexiveZMod (N : ℕ) [NeZero N] :
    IsMatlisReflexive N (ZMod N) where
  card_pos := by
    rw [Nat.card_zmod]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
  card_dual_eq := by
    let e : Module.Dual (ZMod N) (ZMod N) ≃ₗ[ZMod N] ZMod N :=
      LinearMap.ringLmapEquivSelf (ZMod N) (ZMod N) (ZMod N)
    exact Nat.card_congr e.toEquiv

/-- Ground instance 3 for `IsMatlisReflexive`: every torsion Tate twist module
`TateTwistMod ℓ n r` with `[NeZero ℓ]` (`Nat.card = ℓ ^ n`). -/
scoped instance instIsMatlisReflexiveTateTwistMod (ℓ n : ℕ) [NeZero ℓ] (r : ℤ) :
    IsMatlisReflexive (ℓ ^ n) (TateTwistMod ℓ n r) := by
  have hne : NeZero (ℓ ^ n) := inferInstance
  exact isMatlisReflexive_of_linearEquiv (tateTwistCoordEquiv ℓ n r).symm

/-- Exact cardinality of `TateTwistMod ℓ n r` for `ℓ ≠ 0`. -/
theorem card_tateTwistMod (ℓ n : ℕ) [NeZero ℓ] (r : ℤ) :
    Nat.card (TateTwistMod ℓ n r) = ℓ ^ n := by
  have hne : NeZero (ℓ ^ n) := inferInstance
  rw [Nat.card_congr (tateTwistCoordEquiv ℓ n r).toEquiv, Nat.card_zmod]

/-- Binary products of Matlis-reflexive `ZMod N`-modules are Matlis-reflexive. -/
scoped instance instIsMatlisReflexiveProd (N : ℕ) (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module (ZMod N) M₁] [AddCommGroup M₂] [Module (ZMod N) M₂]
    [h₁ : IsMatlisReflexive N M₁] [h₂ : IsMatlisReflexive N M₂] :
    IsMatlisReflexive N (M₁ × M₂) where
  card_pos := by
    rw [Nat.card_prod]
    exact Nat.mul_pos h₁.card_pos h₂.card_pos
  card_dual_eq := by
    let e := (Module.dualProdDualEquivDual (ZMod N) M₁ M₂).symm
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, h₁.card_dual_eq, h₂.card_dual_eq, Nat.card_prod]

/-- Finite indexed Pi products of Matlis-reflexive `ZMod N`-modules are Matlis-reflexive. -/
scoped instance instIsMatlisReflexivePi (N : ℕ) {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod N) (M i)]
    [hM : ∀ i, IsMatlisReflexive N (M i)] :
    IsMatlisReflexive N (∀ i, M i) where
  card_pos := by
    classical
    have hF : Fintype ι := Fintype.ofFinite ι
    rw [Nat.card_pi]
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.ne_of_gt (hM i).card_pos
  card_dual_eq := by
    classical
    have hF : Fintype ι := Fintype.ofFinite ι
    let e : (∀ i, Module.Dual (ZMod N) (M i)) ≃ₗ[ZMod N]
        Module.Dual (ZMod N) (∀ i, M i) :=
      LinearMap.lsum (ZMod N) M (ZMod N)
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_pi, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (hM i).card_dual_eq

/-- Every `Subsingleton` `ZMod N`-module is Matlis-reflexive (`Nat.card = 1`). -/
theorem isMatlisReflexive_of_subsingleton (N : ℕ) (M : Type*)
    [AddCommGroup M] [Module (ZMod N) M] [Subsingleton M] :
    IsMatlisReflexive N M where
  card_pos := by
    have huniq : Unique M :=
      { default := 0
        uniq := fun x ↦ Subsingleton.elim x 0 }
    rw [Nat.card_unique]
    exact Nat.zero_lt_one
  card_dual_eq := by
    have hM : Unique M :=
      { default := 0
        uniq := fun x ↦ Subsingleton.elim x 0 }
    have hD : Unique (Module.Dual (ZMod N) M) :=
      { default := 0
        uniq := fun φ ↦ by
          ext x
          rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply] }
    exact Nat.card_unique.trans Nat.card_unique.symm

/-- **Matlis–Pontryagin Cardinality Equality from Nondegeneracy**: if a `ZMod N`-bilinear pairing
`B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N` between Matlis-reflexive modules has zero left and right
kernels, then `Nat.card M = Nat.card P`. -/
theorem card_eq_of_nondegenerate_pairing {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [hM : IsMatlisReflexive N M] [hP : IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0) :
    Nat.card M = Nat.card P := by
  have hfDP : Finite (Module.Dual (ZMod N) P) := finite_dual_of_isMatlisReflexive P
  have hfDM : Finite (Module.Dual (ZMod N) M) := finite_dual_of_isMatlisReflexive M
  have hinjL : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact hLeft x fun y ↦ congr($hx y)
  have hinjR : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact hRight y fun x ↦ congr($hy x)
  have hle1 : Nat.card M ≤ Nat.card P := by
    rw [← hP.card_dual_eq]
    exact Nat.card_le_card_of_injective B hinjL
  have hle2 : Nat.card P ≤ Nat.card M := by
    rw [← hM.card_dual_eq]
    exact Nat.card_le_card_of_injective B.flip hinjR
  exact Nat.le_antisymm hle1 hle2

/-- **Left Perfect-Pairing Upgrade**: under two-sided nondegeneracy on Matlis-reflexive `ZMod N`-
modules, the left transpose `B : M →ₗ[ZMod N] Module.Dual (ZMod N) P` is bijective. -/
theorem bijective_left_of_nondegenerate_pairing {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [hM : IsMatlisReflexive N M] [hP : IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0) :
    Function.Bijective B := by
  have hfDP : Finite (Module.Dual (ZMod N) P) := finite_dual_of_isMatlisReflexive P
  have hinjL : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact hLeft x fun y ↦ congr($hx y)
  have hcard : Nat.card M = Nat.card (Module.Dual (ZMod N) P) :=
    (card_eq_of_nondegenerate_pairing B hLeft hRight).trans hP.card_dual_eq.symm
  exact (Nat.bijective_iff_injective_and_card B).mpr ⟨hinjL, hcard⟩

/-- **Right Perfect-Pairing Upgrade**: under two-sided nondegeneracy on Matlis-reflexive `ZMod N`-
modules, the right transpose `B.flip : P →ₗ[ZMod N] Module.Dual (ZMod N) M` is bijective. -/
theorem bijective_right_of_nondegenerate_pairing {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [hM : IsMatlisReflexive N M] [hP : IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0) :
    Function.Bijective B.flip :=
  bijective_left_of_nondegenerate_pairing B.flip hRight hLeft

/-- Left adjoint `ZMod N`-linear equivalence `M ≃ₗ[ZMod N] Module.Dual (ZMod N) P` upgraded from
two-sided nondegeneracy. -/
def perfectLeftEquivOfNondegenerate {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [IsMatlisReflexive N M] [IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0) :
    M ≃ₗ[ZMod N] Module.Dual (ZMod N) P :=
  LinearEquiv.ofBijective B (bijective_left_of_nondegenerate_pairing B hLeft hRight)

/-- Right adjoint `ZMod N`-linear equivalence `P ≃ₗ[ZMod N] Module.Dual (ZMod N) M` upgraded from
two-sided nondegeneracy. -/
def perfectRightEquivOfNondegenerate {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [IsMatlisReflexive N M] [IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0) :
    P ≃ₗ[ZMod N] Module.Dual (ZMod N) M :=
  LinearEquiv.ofBijective B.flip (bijective_right_of_nondegenerate_pairing B hLeft hRight)

/-- Evaluation of `perfectLeftEquivOfNondegenerate`. -/
@[scoped simp]
theorem perfectLeftEquivOfNondegenerate_apply {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [IsMatlisReflexive N M] [IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0)
    (x : M) (y : P) :
    perfectLeftEquivOfNondegenerate B hLeft hRight x y = B x y := rfl

/-- Evaluation of `perfectRightEquivOfNondegenerate`. -/
@[scoped simp]
theorem perfectRightEquivOfNondegenerate_apply {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [IsMatlisReflexive N M] [IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0)
    (y : P) (x : M) :
    perfectRightEquivOfNondegenerate B hLeft hRight y x = B x y := rfl

/-- Bidual reflexivity `Bijective (Module.Dual.eval (ZMod N) (ZMod N))` for `N ≥ 1`. -/
theorem bijective_eval_zmod (N : ℕ) [NeZero N] :
    Function.Bijective (Module.Dual.eval (ZMod N) (ZMod N)) := by
  let e : Module.Dual (ZMod N) (ZMod N) ≃ₗ[ZMod N] ZMod N :=
    LinearMap.ringLmapEquivSelf (ZMod N) (ZMod N) (ZMod N)
  have hd : IsMatlisReflexive N (Module.Dual (ZMod N) (ZMod N)) :=
    isMatlisReflexive_of_linearEquiv e.symm
  refine bijective_left_of_nondegenerate_pairing
    (Module.Dual.eval (ZMod N) (ZMod N)) ?_ ?_
  · intro x hx
    exact hx LinearMap.id
  · intro φ hφ
    exact LinearMap.ext fun x ↦ hφ x

/-- Bidual reflexivity `Bijective (Module.Dual.eval (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r))`. -/
theorem bijective_eval_tateTwistMod (ℓ n : ℕ) [NeZero ℓ] (r : ℤ) :
    Function.Bijective (Module.Dual.eval (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r)) := by
  have hd : IsMatlisReflexive (ℓ ^ n) (Module.Dual (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r)) :=
    isMatlisReflexive_of_linearEquiv (tateTwistDualEquiv ℓ n r).symm
  refine bijective_left_of_nondegenerate_pairing
    (Module.Dual.eval (ZMod (ℓ ^ n)) (TateTwistMod ℓ n r)) ?_ ?_
  · intro x hx
    apply TateTwistMod.ext
    exact hx (tateTwistCoordEquiv ℓ n r).toLinearMap
  · intro φ hφ
    exact LinearMap.ext fun x ↦ hφ x

end MatlisReflexive

/-! ### 5. Concrete Non-Degeneracy Witnesses -/

/-- Unconditional nontriviality witness for `TateTwistMod 2 2 1` (`(ℤ/4ℤ)(1)`): the canonical
generator `e_1` is nonzero, has additive order `4` (`2 • e_1 ≠ 0`), and pairs with `e_{-1}` to
`e_0 ≠ 0`. -/
theorem nontrivial_tateTwistMod_witness :
    ∃ (x : TateTwistMod 2 2 1) (y : TateTwistMod 2 2 (-1)),
      x ≠ 0 ∧ (2 : ℕ) • x ≠ 0 ∧ tateTwistCup 2 2 1 (-1) x y ≠ 0 := by
  refine ⟨tateTwistGen 2 2 1, tateTwistGen 2 2 (-1), ?_, ?_, ?_⟩
  · intro h0
    have hv : (tateTwistGen 2 2 1).val = (0 : TateTwistMod 2 2 1).val :=
      congrArg TateTwistMod.val h0
    revert hv
    decide
  · intro h2
    have hv : ((2 : ℕ) • tateTwistGen 2 2 1).val = (0 : TateTwistMod 2 2 1).val :=
      congrArg TateTwistMod.val h2
    revert hv
    decide
  · intro hc
    have hv : (tateTwistCup 2 2 1 (-1) (tateTwistGen 2 2 1) (tateTwistGen 2 2 (-1))).val =
        (0 : TateTwistMod 2 2 (1 + -1)).val :=
      congrArg TateTwistMod.val hc
    revert hv
    decide

/-- Unconditional cyclotomic witness over `ℤ/4ℤ`: the tautological character
`unitGroupCyclotomicAction 2 2` and `trivialCyclotomicAction (ZMod 4)ˣ 2 2` act differently in odd
Tate weight `r = 1` at `-1 ∈ (ℤ/4ℤ)ˣ`, while agreeing in even weight `r = 2`. -/
theorem nontrivial_cyclotomicAction_zmod4_witness :
    ∃ (u : (ZMod (2 ^ 2))ˣ),
      (unitGroupCyclotomicAction 2 2).act 1 u (tateTwistGen 2 2 1) ≠
        (trivialCyclotomicAction (ZMod (2 ^ 2))ˣ 2 2).act 1 u (tateTwistGen 2 2 1) ∧
      (unitGroupCyclotomicAction 2 2).act 2 u (tateTwistGen 2 2 2) =
        (trivialCyclotomicAction (ZMod (2 ^ 2))ˣ 2 2).act 2 u (tateTwistGen 2 2 2) := by
  refine ⟨-1, ?_, ?_⟩
  · intro heq
    have hv := congrArg TateTwistMod.val heq
    revert hv
    decide
  · apply TateTwistMod.ext
    decide

end AlgebraicGeometry.EtaleCohomology
