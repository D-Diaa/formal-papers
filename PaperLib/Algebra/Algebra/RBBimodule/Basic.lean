module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import PaperLib.RingTheory.RotaBaxter.Splitting

/-!
# Rota–Baxter Bimodules, Trivial-Multiplication Algebras, and Automorphisms

This module develops foundational algebraic constructions over a commutative semiring $k$ around
weight-$0$ Rota–Baxter algebras and dendriform algebras:

1. **Rota–Baxter bimodules** (`RotaBaxter.RBBimodule`): associative $A$-bimodules $B$ over a
   weight-$0$ Rota–Baxter algebra $(A, R)$ equipped with a $k$-linear operator $S : B \to_k B$
   satisfying the left and right Rota–Baxter bimodule identities
   $R(a) \cdot S(u) = S(R(a) \cdot u + a \cdot S(u))$ and
   $S(u) \cdot R(a) = S(S(u) \cdot a + u \cdot R(a))$, together with the zero bimodule and the
   regular (adjoint) Rota–Baxter bimodule `RotaBaxter.RBBimodule.adjoint` of $(A, R)$ over itself.
2. **Weight-$0$ induced dendriform functor** (`RotaBaxter.inducedDendriform`,
   `RotaBaxter.inducedDendriformHom`): specialization of the Rota–Baxter-to-dendriform splitting
   functor at weight $0$, assigning to $(A, R)$ the dendriform products $a \prec b = a R(b)$,
   $a \succ b = R(a) b$, and total associative product $a *_R b = R(a) b + a R(b)$.
3. **Trivial-multiplication algebra carrier** (`RotaBaxter.ZeroMulAlg`): type wrapper equipping a
   $k$-module $M$ with the zero associative multiplication $u \cdot v = 0$, diamond-free semiring
   and ring structures, and the weight-$0$ Rota–Baxter operator
   `RotaBaxter.ZeroMulAlg.rotaBaxterOperator` associated to any $k$-linear endomorphism of $M$.
4. **Rota–Baxter and dendriform isomorphisms and automorphism groups**
   (`RotaBaxter.RotaBaxterEquiv`, `RotaBaxter.RotaBaxterAut`, `RotaBaxter.DendriformEquiv`,
   `RotaBaxter.DendriformAut`): bundled equivalences and their composition groups, together with
   functoriality `RotaBaxter.RotaBaxterEquiv.toDendriformEquiv` and the group homomorphism
   `RotaBaxter.RotaBaxterAut.toDendriformAut` from Rota–Baxter automorphisms to dendriform
   automorphisms.
5. **Non-degenerate realizations**: explicit nontrivial witnesses using dual numbers and
   `ZeroMulAlg`.

All proofs in this module rely only on standard Lean axioms.

## Main declarations

- `RotaBaxter.RBBimodule`: weight-$0$ Rota–Baxter bimodule over $(A, R)$.
- `RotaBaxter.RBBimodule.adjoint`: regular Rota–Baxter bimodule structure on $(A, R)$ over itself.
- `RotaBaxter.inducedDendriform`, `RotaBaxter.inducedDendriformHom`: weight-$0$ induced dendriform
  algebra and morphism functor.
- `RotaBaxter.ZeroMulAlg`, `RotaBaxter.ZeroMulAlg.rotaBaxterOperator`: trivial-multiplication
  algebra wrapper and weight-$0$ Rota–Baxter operator for any $k$-linear endomorphism.
- `RotaBaxter.RotaBaxterEquiv`, `RotaBaxter.RotaBaxterAut`: bundled Rota–Baxter isomorphisms and
  automorphism group.
- `RotaBaxter.DendriformEquiv`, `RotaBaxter.DendriformAut`: bundled dendriform isomorphisms and
  automorphism group.
- `RotaBaxter.RotaBaxterEquiv.toDendriformEquiv`, `RotaBaxter.RotaBaxterAut.toDendriformAut`:
  functoriality on isomorphisms and group homomorphism on automorphism groups.
-/

public section

namespace RotaBaxter

/-! ### 1. Rota–Baxter bimodules -/

section RBBimodule

variable (k A B : Type*) [CommSemiring k] [NonUnitalSemiring A] [Module k A]
  [AddCommMonoid B] [Module k B]

/-- A Rota–Baxter bimodule over a weight-$0$ Rota–Baxter algebra $(A, R)$ consists of an
associative $A$-bimodule structure on $B$ (`RotaBaxter.Bimodule k A B`) together with a $k$-linear
operator $S : B \to_k B$ satisfying
$R(a) \cdot S(u) = S(R(a) \cdot u + a \cdot S(u))$ and
$S(u) \cdot R(a) = S(S(u) \cdot a + u \cdot R(a))$ for all $a \in A$, $u \in B$. -/
@[ext]
structure RBBimodule (R : RotaBaxterOperator (0 : k) A) extends RotaBaxter.Bimodule k A B where
  /-- The distinguished $k$-linear operator $S : B \to_k B$ on the bimodule. -/
  op : B →ₗ[k] B
  /-- Left Rota–Baxter bimodule identity: $R(a) \cdot S(u) = S(R(a) \cdot u + a \cdot S(u))$. -/
  lsmul_op' : ∀ (a : A) (u : B),
    lsmul (R a) (op u) = op (lsmul (R a) u + lsmul a (op u))
  /-- Right Rota–Baxter bimodule identity: $S(u) \cdot R(a) = S(S(u) \cdot a + u \cdot R(a))$. -/
  rsmul_op' : ∀ (u : B) (a : A),
    rsmul (op u) (R a) = op (rsmul (op u) a + rsmul u (R a))

namespace RBBimodule

variable {k A B} {R : RotaBaxterOperator (0 : k) A}

/-- Left Rota–Baxter bimodule compatibility $R(a) \cdot S(u) = S(R(a) \cdot u + a \cdot S(u))$. -/
theorem lsmul_op (M : RBBimodule k A B R) (a : A) (u : B) :
    M.lsmul (R a) (M.op u) = M.op (M.lsmul (R a) u + M.lsmul a (M.op u)) :=
  M.lsmul_op' a u

/-- Right Rota–Baxter bimodule compatibility $S(u) \cdot R(a) = S(S(u) \cdot a + u \cdot R(a))$. -/
theorem rsmul_op (M : RBBimodule k A B R) (u : B) (a : A) :
    M.rsmul (M.op u) (R a) = M.op (M.rsmul (M.op u) a + M.rsmul u (R a)) :=
  M.rsmul_op' u a

/-- Trivial Rota–Baxter bimodule structure with zero actions and zero operator. -/
instance instZero : Zero (RBBimodule k A B R) where
  zero :=
    { toBimodule := 0
      op := 0
      lsmul_op' := fun _ _ ↦ rfl
      rsmul_op' := fun _ _ ↦ rfl }

/-- Default inhabited Rota–Baxter bimodule given by the zero structure. -/
instance instInhabited : Inhabited (RBBimodule k A B R) := ⟨0⟩

@[simp, grind =] lemma zero_lsmul : (0 : RBBimodule k A B R).lsmul = 0 := by rfl

@[simp, grind =] lemma zero_rsmul : (0 : RBBimodule k A B R).rsmul = 0 := by rfl

@[simp, grind =] lemma zero_op : (0 : RBBimodule k A B R).op = 0 := by rfl

variable (k A) in
/-- Every weight-$0$ Rota–Baxter algebra $(A, R)$ is a Rota–Baxter bimodule over itself via left
and right algebra multiplication and the operator $R$. -/
def adjoint [IsScalarTower k A A] [SMulCommClass k A A] (R : RotaBaxterOperator (0 : k) A) :
    RBBimodule k A A R where
  toBimodule := RotaBaxter.Bimodule.adjoint k A
  op := R.toLinearMap
  lsmul_op' a u := by
    have h := R.map_mul_map a u
    simp only [zero_smul, add_zero] at h
    simpa only [RotaBaxter.Bimodule.adjoint_lsmul_apply, RotaBaxterOperator.toLinearMap_apply]
      using h
  rsmul_op' u a := by
    have h := R.map_mul_map u a
    simp only [zero_smul, add_zero] at h
    simpa only [RotaBaxter.Bimodule.adjoint_rsmul_apply, RotaBaxterOperator.toLinearMap_apply]
      using h

@[simp, grind =]
lemma adjoint_lsmul_apply [IsScalarTower k A A] [SMulCommClass k A A]
    (R : RotaBaxterOperator (0 : k) A) (a b : A) :
    (adjoint k A R).lsmul a b = a * b := by rfl

@[simp, grind =]
lemma adjoint_rsmul_apply [IsScalarTower k A A] [SMulCommClass k A A]
    (R : RotaBaxterOperator (0 : k) A) (a b : A) :
    (adjoint k A R).rsmul a b = a * b := by rfl

@[simp, grind =]
lemma adjoint_op [IsScalarTower k A A] [SMulCommClass k A A]
    (R : RotaBaxterOperator (0 : k) A) :
    (adjoint k A R).op = R.toLinearMap := by rfl

end RBBimodule

end RBBimodule

/-! ### 2. Weight-$0$ induced dendriform algebra functor -/

section InducedDendriform

variable {k A B C : Type*} [CommSemiring k]
  [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [NonUnitalSemiring B] [Module k B] [IsScalarTower k B B] [SMulCommClass k B B]
  [NonUnitalSemiring C] [Module k C] [IsScalarTower k C C] [SMulCommClass k C C]

/-- The dendriform algebra $(A, \prec, \succ)$ induced by a weight-$0$ Rota–Baxter algebra $(A, R)$,
with $a \prec b = a R(b)$ and $a \succ b = R(a) b$. -/
def inducedDendriform (R : RotaBaxterOperator (0 : k) A) : DendriformAlgebra k A :=
  R.dendriformAlgebra

lemma inducedDendriform_def (R : RotaBaxterOperator (0 : k) A) :
    inducedDendriform R = R.dendriformAlgebra := by rfl

@[simp, grind =]
lemma inducedDendriform_prec_apply (R : RotaBaxterOperator (0 : k) A) (a b : A) :
    (inducedDendriform R).prec a b = a * R b := by
  simp only [inducedDendriform, RotaBaxterOperator.dendriformAlgebra_prec_apply, zero_smul,
    add_zero]

@[simp, grind =]
lemma inducedDendriform_succ_apply (R : RotaBaxterOperator (0 : k) A) (a b : A) :
    (inducedDendriform R).succ a b = R a * b := by rfl

/-- The total associative multiplication $a *_R b = R(a) b + a R(b)$ of the dendriform algebra
induced by a weight-$0$ Rota–Baxter algebra $(A, R)$. -/
theorem inducedDendriform_totalMul_apply (R : RotaBaxterOperator (0 : k) A) (a b : A) :
    (inducedDendriform R).totalMul a b = R a * b + a * R b := by
  rw [DendriformAlgebra.totalMul_apply, inducedDendriform_prec_apply, inducedDendriform_succ_apply,
    add_comm]

/-- Functoriality from weight-$0$ Rota–Baxter algebras to dendriform algebras: every Rota–Baxter
morphism $f : (A, R) \to (B, S)$ induces a dendriform morphism
`inducedDendriform R → inducedDendriform S`. -/
def inducedDendriformHom {R : RotaBaxterOperator (0 : k) A} {S : RotaBaxterOperator (0 : k) B}
    (f : RotaBaxterHom R.toLinearMap S.toLinearMap) :
    DendriformHom (inducedDendriform R) (inducedDendriform S) :=
  f.toDendriformHom R S

@[simp, grind =]
lemma inducedDendriformHom_apply {R : RotaBaxterOperator (0 : k) A}
    {S : RotaBaxterOperator (0 : k) B} (f : RotaBaxterHom R.toLinearMap S.toLinearMap) (a : A) :
    inducedDendriformHom f a = f a := by rfl

@[simp, grind =]
theorem inducedDendriformHom_id (R : RotaBaxterOperator (0 : k) A) :
    inducedDendriformHom (RotaBaxterHom.id R.toLinearMap) =
      DendriformHom.id (inducedDendriform R) :=
  RotaBaxterHom.toDendriformHom_id R

@[simp, grind =]
theorem inducedDendriformHom_comp {R : RotaBaxterOperator (0 : k) A}
    {S : RotaBaxterOperator (0 : k) B} {T : RotaBaxterOperator (0 : k) C}
    (g : RotaBaxterHom S.toLinearMap T.toLinearMap)
    (f : RotaBaxterHom R.toLinearMap S.toLinearMap) :
    inducedDendriformHom (g.comp f) =
      (inducedDendriformHom g).comp (inducedDendriformHom f) :=
  RotaBaxterHom.toDendriformHom_comp R S T g f

end InducedDendriform

/-! ### 3. Trivial-multiplication algebra carrier `ZeroMulAlg` -/

/-- Type wrapper equipping an additive monoid / $k$-module $M$ with the trivial associative
multiplication $u \cdot v = 0$, allowing any $k$-linear endomorphism of $M$ to be viewed as a
weight-$0$ Rota–Baxter algebra with zero multiplication. -/
@[ext]
structure ZeroMulAlg (M : Type*) where
  /-- Wraps an element of $M$ into `ZeroMulAlg M`. -/
  ofVal ::
  /-- Underlying element of $M$. -/
  val : M

namespace ZeroMulAlg

@[simp, grind =] lemma ofVal_val {M : Type*} (x : ZeroMulAlg M) : ofVal x.val = x := rfl

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- Zero element of `ZeroMulAlg M`. -/
instance instZero : Zero (ZeroMulAlg M) := ⟨⟨0⟩⟩

/-- Default inhabited element of `ZeroMulAlg M` given by zero. -/
instance instInhabited : Inhabited (ZeroMulAlg M) := ⟨0⟩

/-- Addition on `ZeroMulAlg M`. -/
instance instAdd : Add (ZeroMulAlg M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Trivial (zero) multiplication on `ZeroMulAlg M`. -/
instance instMul : Mul (ZeroMulAlg M) := ⟨fun _ _ ↦ ⟨0⟩⟩

@[simp, grind =] lemma zero_val : (0 : ZeroMulAlg M).val = 0 := rfl

@[simp, grind =] lemma add_val (x y : ZeroMulAlg M) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] lemma mul_eq_zero (x y : ZeroMulAlg M) : x * y = 0 := rfl

@[grind =] lemma mul_val (x y : ZeroMulAlg M) : (x * y).val = 0 := rfl

/-- Additive commutative monoid structure on `ZeroMulAlg M`. -/
instance instAddCommMonoid : AddCommMonoid (ZeroMulAlg M) where
  add_assoc _ _ _ := ZeroMulAlg.ext (add_assoc _ _ _)
  zero_add _ := ZeroMulAlg.ext (zero_add _)
  add_zero _ := ZeroMulAlg.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := ZeroMulAlg.ext (zero_nsmul _)
  nsmul_succ n x := ZeroMulAlg.ext (succ_nsmul x.val n)
  add_comm _ _ := ZeroMulAlg.ext (add_comm _ _)

/-- Non-unital associative semiring structure on `ZeroMulAlg M` with $x * y = 0$. -/
instance instNonUnitalSemiring : NonUnitalSemiring (ZeroMulAlg M) where
  __ := instAddCommMonoid
  mul := (· * ·)
  left_distrib _ _ _ := ZeroMulAlg.ext (add_zero 0).symm
  right_distrib _ _ _ := ZeroMulAlg.ext (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl

end AddCommMonoid

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

/-- Negation on `ZeroMulAlg M`. -/
instance instNeg : Neg (ZeroMulAlg M) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `ZeroMulAlg M`. -/
instance instSub : Sub (ZeroMulAlg M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =] lemma neg_val (x : ZeroMulAlg M) : (-x).val = -x.val := rfl

@[simp, grind =] lemma sub_val (x y : ZeroMulAlg M) : (x - y).val = x.val - y.val := rfl

/-- Additive commutative group structure on `ZeroMulAlg M`, extending `instAddCommMonoid`
without diamonds. -/
instance instAddCommGroup : AddCommGroup (ZeroMulAlg M) where
  __ := instAddCommMonoid
  neg := (- ·)
  sub := (· - ·)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := ZeroMulAlg.ext (zero_zsmul _)
  zsmul_succ' n x := ZeroMulAlg.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ZeroMulAlg.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := ZeroMulAlg.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ZeroMulAlg.ext (sub_eq_add_neg _ _)

/-- Non-unital associative ring structure on `ZeroMulAlg M` with $x * y = 0$, extending
`instNonUnitalSemiring` and `instAddCommGroup` without diamonds. -/
instance instNonUnitalRing : NonUnitalRing (ZeroMulAlg M) where
  __ := instNonUnitalSemiring
  __ := instAddCommGroup

end AddCommGroup

section Module

variable {k M : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]

/-- Scalar multiplication on `ZeroMulAlg M` over $k$. -/
instance instSMul : SMul k (ZeroMulAlg M) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp, grind =] lemma smul_val (r : k) (x : ZeroMulAlg M) : (r • x).val = r • x.val := rfl

/-- $k$-module structure on `ZeroMulAlg M`. -/
instance instModule : Module k (ZeroMulAlg M) where
  one_smul _ := ZeroMulAlg.ext (one_smul k _)
  mul_smul _ _ _ := ZeroMulAlg.ext (mul_smul _ _ _)
  smul_zero _ := ZeroMulAlg.ext (smul_zero _)
  smul_add _ _ _ := ZeroMulAlg.ext (smul_add _ _ _)
  add_smul _ _ _ := ZeroMulAlg.ext (add_smul _ _ _)
  zero_smul _ := ZeroMulAlg.ext (zero_smul k _)

/-- Left scalar compatibility on `ZeroMulAlg M`. -/
instance instIsScalarTower : IsScalarTower k (ZeroMulAlg M) (ZeroMulAlg M) where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y)
    simp only [mul_eq_zero, smul_zero]

/-- Right scalar compatibility on `ZeroMulAlg M`. -/
instance instSMulCommClass : SMulCommClass k (ZeroMulAlg M) (ZeroMulAlg M) where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y)
    simp only [mul_eq_zero, smul_zero]

variable (k M) in
/-- Canonical $k$-linear equivalence `ZeroMulAlg M ≃ₗ[k] M`. -/
def linearEquiv : ZeroMulAlg M ≃ₗ[k] M where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma linearEquiv_apply (x : ZeroMulAlg M) : linearEquiv k M x = x.val := by rfl

@[simp, grind =] lemma linearEquiv_symm_apply (m : M) : (linearEquiv k M).symm m = ⟨m⟩ := by rfl

/-- Any $k$-linear endomorphism $S : M \to_k M$ defines a weight-$0$ Rota–Baxter operator on
`ZeroMulAlg M`. -/
def rotaBaxterOperator (S : M →ₗ[k] M) : RotaBaxterOperator (0 : k) (ZeroMulAlg M) where
  toFun x := ⟨S x.val⟩
  map_add' x y := ZeroMulAlg.ext (map_add S x.val y.val)
  map_smul' r x := ZeroMulAlg.ext (map_smul S r x.val)
  map_mul_map' _ _ := ZeroMulAlg.ext (by simp)

@[simp, grind =]
lemma rotaBaxterOperator_val (S : M →ₗ[k] M) (x : ZeroMulAlg M) :
    (rotaBaxterOperator S x).val = S x.val := by rfl

@[simp, grind =]
lemma rotaBaxterOperator_ofVal (S : M →ₗ[k] M) (m : M) :
    rotaBaxterOperator S ⟨m⟩ = ⟨S m⟩ := by rfl

end Module

end ZeroMulAlg

/-! ### 4. Rota–Baxter isomorphisms and automorphism groups -/

section RotaBaxterEquiv

variable {k A B C : Type*} [CommSemiring k]
  [NonUnitalSemiring A] [Module k A]
  [NonUnitalSemiring B] [Module k B]
  [NonUnitalSemiring C] [Module k C]

/-- A bundled isomorphism of Rota–Baxter algebras from $(A, R)$ to $(B, S)$: a $k$-linear
equivalence preserving multiplication and intertwining $R$ and $S$. -/
structure RotaBaxterEquiv (R : A →ₗ[k] A) (S : B →ₗ[k] B) extends A ≃ₗ[k] B where
  /-- Multiplicativity: $\varphi(x y) = \varphi(x) \varphi(y)$. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Operator intertwining: $\varphi(R(x)) = S(\varphi(x))$. -/
  map_op' : ∀ x : A, toFun (R x) = S (toFun x)

namespace RotaBaxterEquiv

variable {R : A →ₗ[k] A} {S : B →ₗ[k] B} {T : C →ₗ[k] C}

/-- `EquivLike` instance for bundled Rota–Baxter isomorphisms. -/
instance instEquivLike : EquivLike (RotaBaxterEquiv R S) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by
    rcases f with ⟨fₑ, _, _⟩
    rcases g with ⟨gₑ, _, _⟩
    obtain rfl : fₑ = gₑ := LinearEquiv.coe_injective h₁
    rfl

/-- `LinearEquivClass` instance for bundled Rota–Baxter isomorphisms. -/
instance instLinearEquivClass : LinearEquivClass (RotaBaxterEquiv R S) k A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- `MulEquivClass` instance for bundled Rota–Baxter isomorphisms. -/
instance instMulEquivClass : MulEquivClass (RotaBaxterEquiv R S) A B where
  map_mul f := f.map_mul'

/-- Two Rota–Baxter isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : RotaBaxterEquiv R S} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_toLinearEquiv (f : RotaBaxterEquiv R S) : ⇑f.toLinearEquiv = ⇑f := rfl

@[simp, grind =] lemma toLinearEquiv_apply (f : RotaBaxterEquiv R S) (x : A) :
    f.toLinearEquiv x = f x := rfl

@[simp, grind =] lemma map_op (f : RotaBaxterEquiv R S) (x : A) : f (R x) = S (f x) :=
  f.map_op' x

/-- Underlying `RotaBaxterHom` of a Rota–Baxter isomorphism. -/
def toRotaBaxterHom (f : RotaBaxterEquiv R S) : RotaBaxterHom R S where
  toLinearMap := f.toLinearEquiv.toLinearMap
  map_mul' := f.map_mul'
  map_op' := f.map_op'

@[simp, grind =] lemma toRotaBaxterHom_apply (f : RotaBaxterEquiv R S) (x : A) :
    f.toRotaBaxterHom x = f x := by rfl

/-- Identity Rota–Baxter isomorphism on $(A, R)$. -/
def refl (R : A →ₗ[k] A) : RotaBaxterEquiv R R where
  toLinearEquiv := LinearEquiv.refl k A
  map_mul' _ _ := rfl
  map_op' _ := rfl

@[simp, grind =] lemma refl_apply (R : A →ₗ[k] A) (x : A) : refl R x = x := by rfl

/-- Inverse of a Rota–Baxter isomorphism. -/
def symm (f : RotaBaxterEquiv R S) : RotaBaxterEquiv S R where
  toLinearEquiv := f.toLinearEquiv.symm
  map_mul' x y := by
    apply f.injective
    have hx : f (f.toLinearEquiv.symm x) = x := f.toLinearEquiv.apply_symm_apply x
    have hy : f (f.toLinearEquiv.symm y) = y := f.toLinearEquiv.apply_symm_apply y
    have hxy : f (f.toLinearEquiv.symm (x * y)) = x * y :=
      f.toLinearEquiv.apply_symm_apply (x * y)
    have hm : f (f.toLinearEquiv.symm x * f.toLinearEquiv.symm y) =
        f (f.toLinearEquiv.symm x) * f (f.toLinearEquiv.symm y) :=
      f.map_mul' (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y)
    change f (f.toLinearEquiv.symm (x * y)) =
      f (f.toLinearEquiv.symm x * f.toLinearEquiv.symm y)
    rw [hxy, hm, hx, hy]
  map_op' x := by
    apply f.injective
    have h1 : f (f.toLinearEquiv.symm (S x)) = S x := f.toLinearEquiv.apply_symm_apply (S x)
    have h2 : f (R (f.toLinearEquiv.symm x)) = S (f (f.toLinearEquiv.symm x)) :=
      f.map_op' (f.toLinearEquiv.symm x)
    have h3 : f (f.toLinearEquiv.symm x) = x := f.toLinearEquiv.apply_symm_apply x
    rw [h3] at h2
    exact h1.trans h2.symm

@[simp, grind =] lemma symm_apply_apply (f : RotaBaxterEquiv R S) (x : A) :
    f.symm (f x) = x := f.toLinearEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (f : RotaBaxterEquiv R S) (y : B) :
    f (f.symm y) = y := f.toLinearEquiv.apply_symm_apply y

@[simp, grind =] lemma symm_symm (f : RotaBaxterEquiv R S) : f.symm.symm = f := by
  ext x; rfl

/-- Composition of Rota–Baxter isomorphisms in diagrammatic order `f.trans g = g ∘ f`. -/
def trans (f : RotaBaxterEquiv R S) (g : RotaBaxterEquiv S T) : RotaBaxterEquiv R T where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_mul' x y := by
    change g (f (x * y)) = g (f x) * g (f y)
    rw [map_mul, map_mul]
  map_op' x := by
    change g (f (R x)) = T (g (f x))
    rw [f.map_op, g.map_op]

@[simp, grind =] lemma trans_apply (f : RotaBaxterEquiv R S) (g : RotaBaxterEquiv S T) (x : A) :
    f.trans g x = g (f x) := by rfl

end RotaBaxterEquiv

end RotaBaxterEquiv

section RotaBaxterAut

variable {k A : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]

/-- The automorphism group $\mathrm{Aut}(A, R)$ of a Rota–Baxter algebra $(A, R)$, with group
multiplication given by composition $(\alpha_1 * \alpha_2)(x) = \alpha_1(\alpha_2(x))$. -/
abbrev RotaBaxterAut (R : A →ₗ[k] A) :=
  RotaBaxterEquiv R R

namespace RotaBaxterAut

variable {R : A →ₗ[k] A}

/-- Group structure on $\mathrm{Aut}(A, R)$ under composition. -/
instance instGroup : Group (RotaBaxterAut R) where
  mul f g := g.trans f
  one := RotaBaxterEquiv.refl R
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x

@[simp, grind =] lemma one_apply (x : A) : (1 : RotaBaxterAut R) x = x := by rfl

@[simp, grind =] lemma mul_apply (f g : RotaBaxterAut R) (x : A) : (f * g) x = f (g x) := by rfl

lemma inv_apply (f : RotaBaxterAut R) (x : A) : f⁻¹ x = f.symm x := by rfl

@[simp, grind =] lemma inv_apply_apply (f : RotaBaxterAut R) (x : A) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

@[simp, grind =] lemma apply_inv_apply (f : RotaBaxterAut R) (x : A) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

end RotaBaxterAut

end RotaBaxterAut

/-! ### 5. Dendriform isomorphisms and automorphism groups -/

section DendriformEquiv

variable {k A B C : Type*} [CommSemiring k]
  [AddCommMonoid A] [Module k A]
  [AddCommMonoid B] [Module k B]
  [AddCommMonoid C] [Module k C]

/-- A bundled isomorphism of dendriform algebras from $(A, D_1)$ to $(B, D_2)$: a $k$-linear
equivalence preserving both $\prec$ and $\succ$. -/
structure DendriformEquiv (D₁ : DendriformAlgebra k A) (D₂ : DendriformAlgebra k B)
    extends A ≃ₗ[k] B where
  /-- Compatibility with $\prec$: $\varphi(x \prec y) = \varphi(x) \prec \varphi(y)$. -/
  map_prec' : ∀ x y : A, toFun (D₁.prec x y) = D₂.prec (toFun x) (toFun y)
  /-- Compatibility with $\succ$: $\varphi(x \succ y) = \varphi(x) \succ \varphi(y)$. -/
  map_succ' : ∀ x y : A, toFun (D₁.succ x y) = D₂.succ (toFun x) (toFun y)

namespace DendriformEquiv

variable {D₁ : DendriformAlgebra k A} {D₂ : DendriformAlgebra k B} {D₃ : DendriformAlgebra k C}

/-- `EquivLike` instance for bundled dendriform isomorphisms. -/
instance instEquivLike : EquivLike (DendriformEquiv D₁ D₂) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by
    rcases f with ⟨fₑ, _, _⟩
    rcases g with ⟨gₑ, _, _⟩
    obtain rfl : fₑ = gₑ := LinearEquiv.coe_injective h₁
    rfl

/-- `LinearEquivClass` instance for bundled dendriform isomorphisms. -/
instance instLinearEquivClass : LinearEquivClass (DendriformEquiv D₁ D₂) k A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Two dendriform isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : DendriformEquiv D₁ D₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_toLinearEquiv (f : DendriformEquiv D₁ D₂) :
    ⇑f.toLinearEquiv = ⇑f := rfl

@[simp, grind =] lemma toLinearEquiv_apply (f : DendriformEquiv D₁ D₂) (x : A) :
    f.toLinearEquiv x = f x := rfl

@[simp, grind =] lemma map_prec (f : DendriformEquiv D₁ D₂) (x y : A) :
    f (D₁.prec x y) = D₂.prec (f x) (f y) := f.map_prec' x y

@[simp, grind =] lemma map_succ (f : DendriformEquiv D₁ D₂) (x y : A) :
    f (D₁.succ x y) = D₂.succ (f x) (f y) := f.map_succ' x y

/-- Underlying `DendriformHom` of a dendriform isomorphism. -/
def toDendriformHom (f : DendriformEquiv D₁ D₂) : DendriformHom D₁ D₂ where
  toLinearMap := f.toLinearEquiv.toLinearMap
  map_prec' := f.map_prec'
  map_succ' := f.map_succ'

@[simp, grind =] lemma toDendriformHom_apply (f : DendriformEquiv D₁ D₂) (x : A) :
    f.toDendriformHom x = f x := by rfl

lemma map_totalMul (f : DendriformEquiv D₁ D₂) (x y : A) :
    f (D₁.totalMul x y) = D₂.totalMul (f x) (f y) :=
  f.toDendriformHom.map_totalMul x y

/-- Identity dendriform isomorphism on $(A, D)$. -/
def refl (D : DendriformAlgebra k A) : DendriformEquiv D D where
  toLinearEquiv := LinearEquiv.refl k A
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl

@[simp, grind =] lemma refl_apply (D : DendriformAlgebra k A) (x : A) : refl D x = x := by rfl

/-- Inverse of a dendriform isomorphism. -/
def symm (f : DendriformEquiv D₁ D₂) : DendriformEquiv D₂ D₁ where
  toLinearEquiv := f.toLinearEquiv.symm
  map_prec' x y := by
    apply f.injective
    have hx : f (f.toLinearEquiv.symm x) = x := f.toLinearEquiv.apply_symm_apply x
    have hy : f (f.toLinearEquiv.symm y) = y := f.toLinearEquiv.apply_symm_apply y
    have hxy : f (f.toLinearEquiv.symm (D₂.prec x y)) = D₂.prec x y :=
      f.toLinearEquiv.apply_symm_apply (D₂.prec x y)
    have hm : f (D₁.prec (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y)) =
        D₂.prec (f (f.toLinearEquiv.symm x)) (f (f.toLinearEquiv.symm y)) :=
      f.map_prec' (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y)
    change f (f.toLinearEquiv.symm (D₂.prec x y)) =
      f (D₁.prec (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y))
    rw [hxy, hm, hx, hy]
  map_succ' x y := by
    apply f.injective
    have hx : f (f.toLinearEquiv.symm x) = x := f.toLinearEquiv.apply_symm_apply x
    have hy : f (f.toLinearEquiv.symm y) = y := f.toLinearEquiv.apply_symm_apply y
    have hxy : f (f.toLinearEquiv.symm (D₂.succ x y)) = D₂.succ x y :=
      f.toLinearEquiv.apply_symm_apply (D₂.succ x y)
    have hm : f (D₁.succ (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y)) =
        D₂.succ (f (f.toLinearEquiv.symm x)) (f (f.toLinearEquiv.symm y)) :=
      f.map_succ' (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y)
    change f (f.toLinearEquiv.symm (D₂.succ x y)) =
      f (D₁.succ (f.toLinearEquiv.symm x) (f.toLinearEquiv.symm y))
    rw [hxy, hm, hx, hy]

@[simp, grind =] lemma symm_apply_apply (f : DendriformEquiv D₁ D₂) (x : A) :
    f.symm (f x) = x := f.toLinearEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (f : DendriformEquiv D₁ D₂) (y : B) :
    f (f.symm y) = y := f.toLinearEquiv.apply_symm_apply y

@[simp, grind =] lemma symm_symm (f : DendriformEquiv D₁ D₂) : f.symm.symm = f := by
  ext x; rfl

/-- Composition of dendriform isomorphisms in diagrammatic order `f.trans g = g ∘ f`. -/
def trans (f : DendriformEquiv D₁ D₂) (g : DendriformEquiv D₂ D₃) : DendriformEquiv D₁ D₃ where
  toLinearEquiv := f.toLinearEquiv.trans g.toLinearEquiv
  map_prec' x y := by
    change g (f (D₁.prec x y)) = D₃.prec (g (f x)) (g (f y))
    rw [f.map_prec, g.map_prec]
  map_succ' x y := by
    change g (f (D₁.succ x y)) = D₃.succ (g (f x)) (g (f y))
    rw [f.map_succ, g.map_succ]

@[simp, grind =] lemma trans_apply (f : DendriformEquiv D₁ D₂) (g : DendriformEquiv D₂ D₃)
    (x : A) : f.trans g x = g (f x) := by rfl

end DendriformEquiv

end DendriformEquiv

section DendriformAut

variable {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]

/-- The automorphism group $\mathrm{Aut}(A, D)$ of a dendriform algebra $(A, D)$ under
composition. -/
abbrev DendriformAut (D : DendriformAlgebra k A) :=
  DendriformEquiv D D

namespace DendriformAut

variable {D : DendriformAlgebra k A}

/-- Group structure on $\mathrm{Aut}(A, D)$ under composition. -/
instance instGroup : Group (DendriformAut D) where
  mul f g := g.trans f
  one := DendriformEquiv.refl D
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x

@[simp, grind =] lemma one_apply (x : A) : (1 : DendriformAut D) x = x := by rfl

@[simp, grind =] lemma mul_apply (f g : DendriformAut D) (x : A) : (f * g) x = f (g x) := by rfl

lemma inv_apply (f : DendriformAut D) (x : A) : f⁻¹ x = f.symm x := by rfl

@[simp, grind =] lemma inv_apply_apply (f : DendriformAut D) (x : A) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

@[simp, grind =] lemma apply_inv_apply (f : DendriformAut D) (x : A) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

end DendriformAut

end DendriformAut

/-! ### 6. Induced dendriform equivalence functoriality and non-degenerate realizations -/

section InducedDendriformEquiv

variable {k A B : Type*} [CommSemiring k]
  [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [NonUnitalSemiring B] [Module k B] [IsScalarTower k B B] [SMulCommClass k B B]

/-- Every isomorphism of weight-$0$ Rota–Baxter algebras induces an isomorphism of their
associated dendriform algebras. -/
def RotaBaxterEquiv.toDendriformEquiv {R : RotaBaxterOperator (0 : k) A}
    {S : RotaBaxterOperator (0 : k) B}
    (f : RotaBaxterEquiv R.toLinearMap S.toLinearMap) :
    DendriformEquiv (inducedDendriform R) (inducedDendriform S) where
  toLinearEquiv := f.toLinearEquiv
  map_prec' x y := by
    change f ((inducedDendriform R).prec x y) = (inducedDendriform S).prec (f x) (f y)
    simp only [inducedDendriform_prec_apply, map_mul]
    exact congrArg (f x * ·) (f.map_op y)
  map_succ' x y := by
    change f ((inducedDendriform R).succ x y) = (inducedDendriform S).succ (f x) (f y)
    simp only [inducedDendriform_succ_apply, map_mul]
    exact congrArg (· * f y) (f.map_op x)

@[simp, grind =]
lemma RotaBaxterEquiv.toDendriformEquiv_apply {R : RotaBaxterOperator (0 : k) A}
    {S : RotaBaxterOperator (0 : k) B}
    (f : RotaBaxterEquiv R.toLinearMap S.toLinearMap) (x : A) :
    f.toDendriformEquiv x = f x := by rfl

/-- The group homomorphism $\mathrm{Aut}(A, R) \to \mathrm{Aut}(\mathrm{inducedDendriform}(R))$
induced by the weight-$0$ Rota–Baxter-to-dendriform functor. -/
def RotaBaxterAut.toDendriformAut (R : RotaBaxterOperator (0 : k) A) :
    RotaBaxterAut R.toLinearMap →* DendriformAut (inducedDendriform R) where
  toFun f := f.toDendriformEquiv
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp, grind =]
lemma RotaBaxterAut.toDendriformAut_apply (R : RotaBaxterOperator (0 : k) A)
    (f : RotaBaxterAut R.toLinearMap) (x : A) :
    RotaBaxterAut.toDendriformAut R f x = f x := by rfl

end InducedDendriformEquiv

section Realizations

/-- Non-degenerate realization of `RBBimodule`: over any nontrivial commutative semiring $R$, the
regular Rota–Baxter bimodule of the dual-number weight-$0$ Rota–Baxter operator is nonzero. -/
theorem RBBimodule.adjoint_dualEpsOperator_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    RBBimodule.adjoint R (DualNumber R) (dualEpsOperator R) ≠ 0 := by
  intro h
  have h1 : (RBBimodule.adjoint R (DualNumber R) (dualEpsOperator R)).op 1 =
      (0 : RBBimodule R (DualNumber R) (DualNumber R) (dualEpsOperator R)).op 1 :=
    congrArg (fun M ↦ M.op 1) h
  simp only [RBBimodule.adjoint_op, RotaBaxterOperator.toLinearMap_apply, RBBimodule.zero_op,
    LinearMap.zero_apply] at h1
  exact dualEpsOperator_one_ne_zero R h1

/-- Non-degenerate realization of `ZeroMulAlg.rotaBaxterOperator`: over any nontrivial commutative
semiring $R$, the identity endomorphism of $R$ induces a nonzero weight-$0$ Rota–Baxter operator on
`ZeroMulAlg R`. -/
theorem ZeroMulAlg.rotaBaxterOperator_id_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    ZeroMulAlg.rotaBaxterOperator (LinearMap.id : R →ₗ[R] R) ≠ 0 := by
  intro h
  have h1 : (ZeroMulAlg.rotaBaxterOperator (LinearMap.id : R →ₗ[R] R) ⟨(1 : R)⟩).val =
      ((0 : RotaBaxterOperator (0 : R) (ZeroMulAlg R)) ⟨(1 : R)⟩).val :=
    congrArg (fun P ↦ (P ⟨(1 : R)⟩).val) h
  simp only [ZeroMulAlg.rotaBaxterOperator_val, LinearMap.id_coe, id_eq,
    RotaBaxterOperator.zero_apply, ZeroMulAlg.zero_val] at h1
  exact one_ne_zero h1

/-- The negation automorphism $x \mapsto -x$ on `ZeroMulAlg ℤ` equipped with the identity
weight-$0$ Rota–Baxter operator. -/
def ZeroMulAlg.negAut :
    RotaBaxterAut (ZeroMulAlg.rotaBaxterOperator (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).toLinearMap where
  toFun x := -x
  map_add' x y := neg_add x y
  map_smul' r x := by
    apply ZeroMulAlg.ext
    simp only [RingHom.id_apply, smul_val, neg_val, smul_neg]
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_mul' _ _ := by
    simp only [ZeroMulAlg.mul_eq_zero, neg_zero]
  map_op' x := by
    apply ZeroMulAlg.ext
    change -(ZeroMulAlg.rotaBaxterOperator (LinearMap.id : ℤ →ₗ[ℤ] ℤ) x).val =
      (ZeroMulAlg.rotaBaxterOperator (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (-x)).val
    simp only [ZeroMulAlg.rotaBaxterOperator_val, LinearMap.id_coe, id_eq, ZeroMulAlg.neg_val]

@[simp, grind =]
lemma ZeroMulAlg.negAut_apply (x : ZeroMulAlg ℤ) : ZeroMulAlg.negAut x = -x := by rfl

/-- The negation automorphism on `ZeroMulAlg ℤ` is nontrivial. -/
theorem ZeroMulAlg.negAut_ne_one : ZeroMulAlg.negAut ≠ 1 := by
  intro h
  have h1 : (ZeroMulAlg.negAut ⟨(1 : ℤ)⟩).val =
      ((1 : RotaBaxterAut (ZeroMulAlg.rotaBaxterOperator
        (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).toLinearMap) ⟨(1 : ℤ)⟩).val :=
    congrArg (fun f ↦ (f ⟨(1 : ℤ)⟩).val) h
  simp only [ZeroMulAlg.negAut_apply, ZeroMulAlg.neg_val, RotaBaxterAut.one_apply] at h1
  omega

/-- The negation automorphism on `ZeroMulAlg ℤ` is an involution: `negAut ^ 2 = 1`. -/
theorem ZeroMulAlg.negAut_sq : ZeroMulAlg.negAut ^ 2 = 1 := by
  ext x
  simp only [sq, RotaBaxterAut.mul_apply, ZeroMulAlg.negAut_apply, neg_neg,
    RotaBaxterAut.one_apply]

end Realizations

end RotaBaxter
