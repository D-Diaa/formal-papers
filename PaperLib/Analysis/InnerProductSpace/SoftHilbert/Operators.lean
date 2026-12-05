module

public import PaperLib.Analysis.InnerProductSpace.SoftHilbert.Defs
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Bounded Soft Linear Operators, Adjoints, and Soft Loewner Order

Bounded soft linear operators between soft normed spaces, Thakur–Samanta fiber decomposition,
soft operator norms, soft Hilbert-space adjoints, self-adjointness, positivity, soft Loewner
orders, operator inversion bounds, and parameter-varying witnesses on `WeightedSoftHilbert`.

## Main declarations

* Operators (`PaperLib.InnerProductSpace`): `SoftCLM`, `SoftCLM.ext_apply`, `SoftCLM.map_softSmul`,
  `SoftCLM.apply_eq_of_apply_eq`, `SoftCLM.id`, `SoftCLM.comp`, `SoftCLM.instRing`,
  `SoftCLM.instAlgebra`, `SoftCLM.softSmulId`.
* Fiber decomposition & series (`PaperLib.InnerProductSpace`): `SoftCLM.fiber`,
  `SoftCLM.fiber_apply`,
  `SoftCLM.ofFiber`, `SoftCLM.fiber_ofFiber`, `SoftCLM.ofFiber_fiber`, `SoftCLM.fiber_id`,
  `SoftCLM.fiber_comp`, `SoftCLM.fiber_add`, `SoftCLM.fiber_smul`, `SoftCLM.fiber_softSmul`,
  `SoftCLM.fiberEquiv`, `SoftCLM.ringEquivPi`, `SoftTendsto.map`, `SoftHasSum.map`,
  `SoftCLM.isUnit_iff_forall_isUnit`, `SoftCLM.ringInverse_fiber`.
* Soft operator norm (`PaperLib.InnerProductSpace`): `softOpNorm`, `softOpNorm_nonneg`,
  `softNorm_apply_le_softOpNorm_mul`, `softOpNorm_le_iff`, `softOpNorm_id_le`, `softOpNorm_id`,
  `softOpNorm_comp_le`, `softOpNorm_eq_sSup_closedUnitBall`, `softOpNorm_eq_sSup_unitSphere`.
* Soft adjoint, positivity, & Loewner order (`PaperLib.InnerProductSpace`): `SoftCLM.adjoint`,
  `SoftCLM.fiber_adjoint`, `softInner_adjoint_right`, `softInner_adjoint_left`,
  `SoftCLM.eq_adjoint_iff`, `SoftCLM.adjoint_adjoint`, `SoftCLM.adjoint_id`,
  `SoftCLM.adjoint_comp`, `SoftCLM.adjoint_add`, `SoftCLM.adjoint_smul`, `softOpNorm_adjoint`,
  `IsSoftSelfAdjoint`, `isSoftSelfAdjoint_iff_forall_isSelfAdjoint`, `IsSoftPositive`,
  `isSoftPositive_iff_forall_isPositive`, `SoftOpLe`, `softOpLe_iff_forall_le`,
  `softOpLe_iff_re_softInner_le`, `SoftOpLt`, `not_softOpLt`, `SoftOpLtNeZero`,
  `softOpLtNeZero_iff_forall_fiber`, `SoftOpLtNeZero.softOpLe`,
  `isSoftSelfAdjoint_ringInverse`, `isSoftPositive_ringInverse`, `softOpLe_ringInverse_of_bounds`.
* Weighted witnesses (`PaperLib.InnerProductSpace.WeightedSoftHilbert`): `weightedDiagOp`,
  `weightedTestOp`, `softOpNorm_weightedTestOp_zero`, `softOpNorm_weightedTestOp_one`,
  `isSoftPositive_weightedTestOp`, `softOpLtNeZero_zero_weightedTestOp`,
  `not_softOpLt_zero_weightedTestOp`, `softOpLe_ringInverse_weightedTestOp`.

## References

* S. Das and S. K. Samanta, *Operators on Soft Inner Product Spaces*, Fuzzy Information and
  Engineering 6(4) (2014), 435–450, doi:10.1016/j.fiae.2015.01.003.
* M. I. Yazar, T. Bilgin, S. Bayramov, and Ç. Gündüz Aras, *A new view on soft normed spaces*,
  International Mathematical Forum 9 (2014), 1149–1159, doi:10.12988/imf.2014.4470.
* D. Molodtsov, *Soft set theory—First results*, Computers & Mathematics with Applications
  37(4–5) (1999), 19–31, doi:10.1016/S0898-1221(99)00056-5.
* M. I. Ali, F. Feng, X. Liu, W. K. Min, and M. Shabir, *On some new operations in soft set
  theory*, Computers & Mathematics with Applications 57(9) (2009), 1547–1553,
  doi:10.1016/j.camwa.2008.11.009.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  doi:10.1007/978-1-4757-3828-5.
* K. Yosida, *Functional Analysis*, Springer, 1965, doi:10.1007/978-3-642-52814-9.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Bounded soft linear operators -/

/-- A bounded soft linear operator from `(U, A)` to `(V, A)` is an additive map
`(A → U) → (A → V)` commuting with pointwise scaling by arbitrary soft scalars `α : A → 𝕜`
and satisfying `softNorm (T x) a ≤ M a * softNorm x a` for some soft real `M : A → ℝ`. -/
@[ext]
structure SoftCLM (𝕜 U V A : Type*) [RCLike 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A]
    [AddCommGroup V] [Module 𝕜 V] [SoftNormedSpace 𝕜 V A] where
  /-- The underlying map between soft vector spaces. -/
  toFun : (A → U) → (A → V)
  /-- Additivity on soft vectors. -/
  map_add' : ∀ x y : A → U, toFun (x + y) = toFun x + toFun y
  /-- Homogeneity under arbitrary soft scalars `α : A → 𝕜`. -/
  map_softSmul' : ∀ (α : A → 𝕜) (x : A → U), toFun (α • x) = α • toFun x
  /-- Existence of a nonnegative soft real bound for `softNorm (toFun x)`. -/
  bound' : ∃ M : A → ℝ, (∀ a : A, 0 ≤ M a) ∧
    ∀ (x : A → U) (a : A), softNorm (toFun x) a ≤ M a * softNorm x a

section SoftCLM

variable {𝕜 U V W A : Type*} [RCLike 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A]
  [AddCommGroup V] [Module 𝕜 V] [SoftNormedSpace 𝕜 V A]
  [AddCommGroup W] [Module 𝕜 W] [SoftNormedSpace 𝕜 W A]

namespace SoftCLM

/-- Function coercion for `SoftCLM 𝕜 U V A`. -/
instance instFunLike : FunLike (SoftCLM 𝕜 U V A) (A → U) (A → V) where
  coe := SoftCLM.toFun
  coe_injective _ _ h := SoftCLM.ext h

/-- Every bounded soft linear operator is `𝕜`-linear for constant scalars `c : 𝕜`. -/
instance instLinearMapClass : LinearMapClass (SoftCLM 𝕜 U V A) 𝕜 (A → U) (A → V) where
  map_add T := T.map_add'
  map_smulₛₗ T c x := T.map_softSmul' (softConst A c) x

@[simp, grind =] lemma coe_mk (f : (A → U) → (A → V)) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (α : A → 𝕜) x, f (α • x) = α • f x)
    (hb : ∃ M : A → ℝ, (∀ a, 0 ≤ M a) ∧ ∀ x a, softNorm (f x) a ≤ M a * softNorm x a) :
    ⇑(mk f hadd hsmul hb) = f := rfl

/-- Pointwise extensionality for bounded soft linear operators. -/
@[ext] lemma ext_apply {T₁ T₂ : SoftCLM 𝕜 U V A} (h : ∀ x : A → U, T₁ x = T₂ x) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

/-- Commutation with pointwise scaling by arbitrary soft scalars `α : A → 𝕜`. -/
@[simp, grind =] lemma map_softSmul (T : SoftCLM 𝕜 U V A) (α : A → 𝕜) (x : A → U) :
    T (α • x) = α • T x := T.map_softSmul' α x

/-- Every bounded soft linear operator admits a nonnegative soft real bound. -/
lemma bound (T : SoftCLM 𝕜 U V A) : ∃ M : A → ℝ, (∀ a : A, 0 ≤ M a) ∧
    ∀ (x : A → U) (a : A), softNorm (T x) a ≤ M a * softNorm x a := T.bound'

/-- **Locality of bounded soft linear operators**: `T x a` depends only on `x a`. -/
theorem apply_eq_of_apply_eq (T : SoftCLM 𝕜 U V A) {x₁ x₂ : A → U} {a : A}
    (h : x₁ a = x₂ a) : T x₁ a = T x₂ a := by
  classical
  let α : A → 𝕜 := Pi.single a 1
  have hsingle : α • x₁ = α • x₂ := by ext b; by_cases hb : b = a <;> simp [α, hb, h]
  have h1 : T x₁ a = (T (α • x₁)) a := by simp [α]
  have h2 : T x₂ a = (T (α • x₂)) a := by simp [α]
  rw [h1, hsingle, ← h2]

/-- Zero soft linear operator. -/
instance instZero : Zero (SoftCLM 𝕜 U V A) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    ⟨0, fun _ ↦ le_rfl, fun _ a ↦ by simp [softNorm_zero]⟩⟩⟩

/-- Pointwise addition of bounded soft linear operators. -/
instance instAdd : Add (SoftCLM 𝕜 U V A) where
  add S T := ⟨fun x ↦ S x + T x, fun x y ↦ by simp only [map_add]; abel,
    fun α x ↦ by simp only [map_softSmul, smul_add], by
      obtain ⟨M₁, hM₁0, hM₁⟩ := S.bound; obtain ⟨M₂, hM₂0, hM₂⟩ := T.bound
      exact ⟨M₁ + M₂, fun a ↦ add_nonneg (hM₁0 a) (hM₂0 a), fun x a ↦ (softNorm_add_le _ _ a).trans
        ((add_le_add (hM₁ x a) (hM₂ x a)).trans_eq (add_mul (M₁ a) (M₂ a) _).symm)⟩⟩

/-- Pointwise negation of a bounded soft linear operator. -/
instance instNeg : Neg (SoftCLM 𝕜 U V A) where
  neg T := ⟨fun x ↦ -T x, fun x y ↦ by simp [map_add, add_comm],
    fun α x ↦ by simp [map_softSmul],
    let ⟨M, hM0, hM⟩ := T.bound; ⟨M, hM0, fun x a ↦ by simpa [softNorm_neg] using hM x a⟩⟩

/-- Pointwise subtraction of bounded soft linear operators. -/
instance instSub : Sub (SoftCLM 𝕜 U V A) where
  sub S T := ⟨fun x ↦ S x - T x, fun x y ↦ by simp only [map_add]; abel,
    fun α x ↦ by simp only [map_softSmul, smul_sub], by
      obtain ⟨M₁, hM₁0, hM₁⟩ := S.bound; obtain ⟨M₂, hM₂0, hM₂⟩ := T.bound
      refine ⟨M₁ + M₂, fun a ↦ add_nonneg (hM₁0 a) (hM₂0 a), fun x a ↦ ?_⟩
      rw [sub_eq_add_neg]; exact (softNorm_add_le (S x) (-T x) a).trans
        (by simpa [softNorm_neg, add_mul] using add_le_add (hM₁ x a) (hM₂ x a))⟩

/-- Scaling a bounded soft linear operator by a constant scalar `c : 𝕜`. -/
instance instSMulScalar : SMul 𝕜 (SoftCLM 𝕜 U V A) where
  smul c T := ⟨fun x ↦ c • T x, fun x y ↦ by simp [map_add, smul_add],
    fun α x ↦ by ext a; simp [map_softSmul, smul_comm c (α a)], by
      obtain ⟨M, hM0, hM⟩ := T.bound
      exact ⟨fun a ↦ ‖c‖ * M a, fun a ↦ mul_nonneg (norm_nonneg c) (hM0 a), fun x a ↦ by
        rw [softNorm_smul_const, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM x a) (norm_nonneg c)⟩⟩

/-- Scaling a bounded soft linear operator by a soft scalar `α : A → 𝕜`. -/
instance instSMulSoft : SMul (A → 𝕜) (SoftCLM 𝕜 U V A) where
  smul α T := ⟨fun x ↦ α • T x, fun x y ↦ by simp [map_add, smul_add],
    fun β x ↦ by ext a; simp [map_softSmul, smul_comm (α a) (β a)], by
      obtain ⟨M, hM0, hM⟩ := T.bound
      exact ⟨fun a ↦ ‖α a‖ * M a, fun a ↦ mul_nonneg (norm_nonneg _) (hM0 a), fun x a ↦ by
        rw [softNorm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hM x a) (norm_nonneg _)⟩⟩

@[simp, grind =] lemma zero_apply (x : A → U) : (0 : SoftCLM 𝕜 U V A) x = 0 := rfl

@[simp, grind =] lemma add_apply (S T : SoftCLM 𝕜 U V A) (x : A → U) : (S + T) x = S x + T x := rfl

@[simp, grind =] lemma neg_apply (T : SoftCLM 𝕜 U V A) (x : A → U) : (-T) x = -T x := rfl

@[simp, grind =] lemma sub_apply (S T : SoftCLM 𝕜 U V A) (x : A → U) : (S - T) x = S x - T x := rfl

@[simp, grind =] lemma smul_apply (c : 𝕜) (T : SoftCLM 𝕜 U V A) (x : A → U) :
    (c • T) x = c • T x := rfl

@[simp, grind =] lemma softSmul_apply (α : A → 𝕜) (T : SoftCLM 𝕜 U V A) (x : A → U) :
    (α • T) x = α • T x := rfl

/-- Additive commutative group structure on `SoftCLM 𝕜 U V A`. -/
instance instAddCommGroup : AddCommGroup (SoftCLM 𝕜 U V A) where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  neg_add_cancel _ := by ext x; simp
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]
  add_comm _ _ := by ext x; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `𝕜`-module structure on `SoftCLM 𝕜 U V A`. -/
instance instModuleScalar : Module 𝕜 (SoftCLM 𝕜 U V A) :=
  Function.Injective.module 𝕜
    ⟨⟨(DFunLike.coe : SoftCLM 𝕜 U V A → (A → U) → (A → V)), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- `(A → 𝕜)`-module structure on `SoftCLM 𝕜 U V A`. -/
instance instModuleSoft : Module (A → 𝕜) (SoftCLM 𝕜 U V A) :=
  Function.Injective.module (A → 𝕜)
    ⟨⟨(DFunLike.coe : SoftCLM 𝕜 U V A → (A → U) → (A → V)), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

variable (𝕜 U A) in
/-- Identity bounded soft linear operator on `(U, A)`. -/
def id : SoftCLM 𝕜 U U A :=
  ⟨fun x ↦ x, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun x a ↦ by rw [one_mul]⟩⟩

@[simp, grind =] lemma id_apply (x : A → U) : id 𝕜 U A x = x := by rw [id]; rfl

/-- Composition of two bounded soft linear operators. -/
def comp (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) : SoftCLM 𝕜 U W A where
  toFun x := S (T x)
  map_add' x y := by simp [map_add]
  map_softSmul' α x := by simp [map_softSmul]
  bound' := by
    obtain ⟨M₂, hM₂0, hM₂⟩ := S.bound; obtain ⟨M₁, hM₁0, hM₁⟩ := T.bound
    exact ⟨fun a ↦ M₂ a * M₁ a, fun a ↦ mul_nonneg (hM₂0 a) (hM₁0 a), fun x a ↦
      (hM₂ (T x) a).trans ((mul_le_mul_of_nonneg_left (hM₁ x a) (hM₂0 a)).trans_eq
        (mul_assoc _ _ _).symm)⟩

@[simp, grind =] lemma comp_apply (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) (x : A → U) :
    S.comp T x = S (T x) := by rw [comp]; rfl

@[simp] lemma comp_id (T : SoftCLM 𝕜 U V A) : T.comp (id 𝕜 U A) = T := by ext x; rfl

@[simp] lemma id_comp (T : SoftCLM 𝕜 U V A) : (id 𝕜 V A).comp T = T := by ext x; rfl

@[simp] lemma zero_comp (T : SoftCLM 𝕜 U V A) : (0 : SoftCLM 𝕜 V W A).comp T = 0 := by ext x; rfl

@[simp] lemma comp_zero (S : SoftCLM 𝕜 V W A) : S.comp (0 : SoftCLM 𝕜 U V A) = 0 := by ext x; simp

lemma comp_assoc {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z] [SoftNormedSpace 𝕜 Z A]
    (R : SoftCLM 𝕜 W Z A) (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) :
    (R.comp S).comp T = R.comp (S.comp T) := by ext x; simp [comp_apply]

lemma comp_add (S : SoftCLM 𝕜 V W A) (T₁ T₂ : SoftCLM 𝕜 U V A) :
    S.comp (T₁ + T₂) = S.comp T₁ + S.comp T₂ := by ext x; simp [map_add]

lemma add_comp (S₁ S₂ : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) :
    (S₁ + S₂).comp T = S₁.comp T + S₂.comp T := by ext x; rfl

lemma smul_comp (c : 𝕜) (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) :
    (c • S).comp T = c • S.comp T := by ext x; rfl

lemma comp_smul (c : 𝕜) (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) :
    S.comp (c • T) = c • S.comp T := by ext x; simp [map_smul]

/-- Multiplicative unit `1` on `SoftCLM 𝕜 U U A` given by `SoftCLM.id`. -/
instance instOne : One (SoftCLM 𝕜 U U A) := ⟨id 𝕜 U A⟩

/-- Multiplication on `SoftCLM 𝕜 U U A` given by operator composition `SoftCLM.comp`. -/
instance instMul : Mul (SoftCLM 𝕜 U U A) := ⟨comp⟩

lemma one_def : (1 : SoftCLM 𝕜 U U A) = id 𝕜 U A := rfl

lemma mul_def (S T : SoftCLM 𝕜 U U A) : S * T = S.comp T := rfl

@[simp, grind =] lemma one_apply (x : A → U) : (1 : SoftCLM 𝕜 U U A) x = x := by
  rw [one_def, id_apply]

@[simp, grind =] lemma mul_apply (S T : SoftCLM 𝕜 U U A) (x : A → U) : (S * T) x = S (T x) := by
  rw [mul_def, comp_apply]

/-- Ring structure on endomorphisms `SoftCLM 𝕜 U U A` under pointwise addition and composition. -/
instance instRing : Ring (SoftCLM 𝕜 U U A) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id
  zero_mul := zero_comp
  mul_zero := comp_zero
  left_distrib := comp_add
  right_distrib := add_comp
  natCast n := (n : 𝕜) • (1 : SoftCLM 𝕜 U U A)
  natCast_zero := by apply ext_apply; intro x; simp
  natCast_succ n := by
    apply ext_apply; intro x; change ((n + 1 : ℕ) : 𝕜) • x = (n : 𝕜) • x + x; simp [add_smul]
  intCast z := (z : 𝕜) • (1 : SoftCLM 𝕜 U U A)
  intCast_ofNat n := by apply ext_apply; intro x; change ((n : ℤ) : 𝕜) • x = ((n : ℕ) : 𝕜) • x; simp
  intCast_negSucc n := by
    apply ext_apply; intro x
    change (Int.negSucc n : 𝕜) • x = -(((n + 1 : ℕ) : 𝕜) • x); simp [add_smul, add_comm]

/-- `𝕜`-algebra structure on `SoftCLM 𝕜 U U A`. -/
instance instAlgebra : Algebra 𝕜 (SoftCLM 𝕜 U U A) :=
  Algebra.ofModule smul_comp fun _ _ _ ↦ comp_smul _ _ _

@[simp] lemma algebraMap_apply (c : 𝕜) (x : A → U) :
    (algebraMap 𝕜 (SoftCLM 𝕜 U U A) c) x = c • x := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Multiplication operator `x ↦ α • x` associated with a soft scalar `α : A → 𝕜`. -/
def softSmulId (α : A → 𝕜) : SoftCLM 𝕜 U U A := α • id 𝕜 U A

lemma softSmulId_def (α : A → 𝕜) : (softSmulId α : SoftCLM 𝕜 U U A) = α • id 𝕜 U A := by
  rw [softSmulId]

@[simp, grind =] lemma softSmulId_apply (α : A → 𝕜) (x : A → U) :
    (softSmulId α : SoftCLM 𝕜 U U A) x = α • x := by
  rw [softSmulId_def, softSmul_apply, id_apply]

@[simp] lemma softSmulId_zero : (softSmulId (0 : A → 𝕜) : SoftCLM 𝕜 U U A) = 0 := by ext x; simp

@[simp] lemma softSmulId_one : (softSmulId (1 : A → 𝕜) : SoftCLM 𝕜 U U A) = 1 := by ext x; simp

@[simp] lemma softSmulId_add (α β : A → 𝕜) :
    (softSmulId (α + β) : SoftCLM 𝕜 U U A) = softSmulId α + softSmulId β := by
  ext x a; simp [add_smul]

@[simp] lemma softSmulId_sub (α β : A → 𝕜) :
    (softSmulId (α - β) : SoftCLM 𝕜 U U A) = softSmulId α - softSmulId β := by
  ext x a; simp [sub_smul]

@[simp] lemma softSmulId_mul (α β : A → 𝕜) :
    (softSmulId (α * β) : SoftCLM 𝕜 U U A) = softSmulId α * softSmulId β := by
  ext x a; change (α a * β a) • x a = α a • β a • x a; rw [mul_smul]

end SoftCLM

/-! ### Operator fiber decomposition and soft series preservation -/

namespace SoftCLM

/-- **Operator Fiber Decomposition**: restrict `T : SoftCLM 𝕜 U V A` to a fiber map
`SoftFiber U a →L[𝕜] SoftFiber V a`. -/
def fiber (T : SoftCLM 𝕜 U V A) (a : A) : SoftFiber U a →L[𝕜] SoftFiber V a :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ SoftFiber.of V a (T (fun _ ↦ u.val) a)
      map_add' := fun u v ↦ SoftFiber.ext <| by
        have hadd : (fun _ : A ↦ u.val + v.val) = (fun _ ↦ u.val) + (fun _ ↦ v.val) := rfl
        simp [hadd, map_add]
      map_smul' := fun c u ↦ SoftFiber.ext <| by
        have hsmul : (fun _ : A ↦ c • u.val) = c • (fun _ ↦ u.val) := rfl
        simp [hsmul, map_smul] }
    (T.bound.choose a)
    (fun u ↦ show ‖SoftFiber.of V a (T (fun _ ↦ u.val) a)‖ ≤ T.bound.choose a * ‖u‖ by
      rw [SoftFiber.norm_of, SoftFiber.norm_def]; exact T.bound.choose_spec.2 (fun _ ↦ u.val) a)

lemma fiber_def (T : SoftCLM 𝕜 U V A) (a : A) (u : SoftFiber U a) :
    T.fiber a u = SoftFiber.of V a (T (fun _ ↦ u.val) a) := by rw [fiber]; rfl

@[simp, grind =_] lemma fiber_apply (T : SoftCLM 𝕜 U V A) (x : A → U) (a : A) :
    T.fiber a (SoftFiber.of U a (x a)) = SoftFiber.of V a (T x a) := by
  apply SoftFiber.ext; rw [fiber_def, SoftFiber.val_of, SoftFiber.val_of]
  exact T.apply_eq_of_apply_eq (x₁ := fun _ ↦ x a) (x₂ := x) rfl

/-- Assemble a bounded soft linear operator from fiber maps
`f : ∀ a, SoftFiber U a →L[𝕜] SoftFiber V a`. -/
def ofFiber (f : ∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a) : SoftCLM 𝕜 U V A where
  toFun x a := (f a (SoftFiber.of U a (x a))).val
  map_add' x y := by ext a; simp [SoftFiber.of_add, map_add]
  map_softSmul' α x := by ext a; simp [SoftFiber.of_smul, map_smul]
  bound' := ⟨fun a ↦ ‖f a‖, fun a ↦ ContinuousLinearMap.opNorm_nonneg (f a), fun x a ↦ by
    rw [← SoftFiber.norm_of (fun b ↦ (f b (SoftFiber.of U b (x b))).val) a,
      ← SoftFiber.norm_of x a, SoftFiber.of_val]
    exact (f a).le_opNorm (SoftFiber.of U a (x a))⟩

lemma ofFiber_def (f : ∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a) :
    ⇑(ofFiber f) = fun x a ↦ (f a (SoftFiber.of U a (x a))).val := by rw [ofFiber]; rfl

@[simp, grind =] lemma ofFiber_apply (f : ∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a)
    (x : A → U) (a : A) : ofFiber f x a = (f a (SoftFiber.of U a (x a))).val := by
  rw [ofFiber]; rfl

@[simp, grind =] lemma fiber_ofFiber (f : ∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a) (a : A) :
    (ofFiber f).fiber a = f a := by
  ext u; rw [fiber_def, ofFiber_apply, SoftFiber.val_of, SoftFiber.of_val U a u]

@[simp, grind =] lemma ofFiber_fiber (T : SoftCLM 𝕜 U V A) : ofFiber T.fiber = T := by ext x a; simp

private lemma ext_fiber {S T : SoftCLM 𝕜 U V A} (h : ∀ a : A, S.fiber a = T.fiber a) : S = T := by
  rw [← ofFiber_fiber S, ← ofFiber_fiber T]; congr 1; exact funext h

@[simp, grind =] lemma fiber_zero (a : A) : (0 : SoftCLM 𝕜 U V A).fiber a = 0 := by
  ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_id (a : A) :
    (id 𝕜 U A).fiber a = ContinuousLinearMap.id 𝕜 (SoftFiber U a) := by ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_one (a : A) : (1 : SoftCLM 𝕜 U U A).fiber a = 1 := fiber_id a

@[simp, grind =] lemma fiber_comp (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) (a : A) :
    (S.comp T).fiber a = (S.fiber a).comp (T.fiber a) := by
  ext u; rw [fiber_def, ContinuousLinearMap.comp_apply, fiber_def, fiber_def, SoftCLM.comp_apply,
    SoftFiber.val_of]; exact S.apply_eq_of_apply_eq (by simp)

@[simp, grind =] lemma fiber_mul (S T : SoftCLM 𝕜 U U A) (a : A) :
    (S * T).fiber a = S.fiber a * T.fiber a := fiber_comp S T a

@[simp, grind =] lemma fiber_add (S T : SoftCLM 𝕜 U V A) (a : A) :
    (S + T).fiber a = S.fiber a + T.fiber a := by ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_neg (T : SoftCLM 𝕜 U V A) (a : A) :
    (-T).fiber a = -(T.fiber a) := by ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_sub (S T : SoftCLM 𝕜 U V A) (a : A) :
    (S - T).fiber a = S.fiber a - T.fiber a := by ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_smul (c : 𝕜) (T : SoftCLM 𝕜 U V A) (a : A) :
    (c • T).fiber a = c • T.fiber a := by ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_softSmul (α : A → 𝕜) (T : SoftCLM 𝕜 U V A) (a : A) :
    (α • T).fiber a = α a • T.fiber a := by ext u; simp [fiber_def]

@[simp, grind =] lemma fiber_softSmulId (α : A → 𝕜) (a : A) :
    (softSmulId α : SoftCLM 𝕜 U U A).fiber a = α a • ContinuousLinearMap.id 𝕜 (SoftFiber U a) := by
  simp [softSmulId_def]

variable (𝕜 U V A) in
/-- `𝕜`-linear equivalence identifying `SoftCLM 𝕜 U V A` with
`∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a`. -/
def fiberEquiv : SoftCLM 𝕜 U V A ≃ₗ[𝕜] (∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a) where
  toFun := SoftCLM.fiber
  invFun := SoftCLM.ofFiber
  left_inv := SoftCLM.ofFiber_fiber
  right_inv f := funext fun a ↦ SoftCLM.fiber_ofFiber f a
  map_add' S T := funext fun a ↦ SoftCLM.fiber_add S T a
  map_smul' c T := funext fun a ↦ SoftCLM.fiber_smul c T a

@[simp] lemma fiberEquiv_apply (T : SoftCLM 𝕜 U V A) : fiberEquiv 𝕜 U V A T = T.fiber := by
  rw [fiberEquiv]; rfl

@[simp] lemma fiberEquiv_symm_apply (f : ∀ a : A, SoftFiber U a →L[𝕜] SoftFiber V a) :
    (fiberEquiv 𝕜 U V A).symm f = ofFiber f := by rw [fiberEquiv]; rfl

variable (𝕜 U A) in
/-- Ring isomorphism identifying `SoftCLM 𝕜 U U A` with
`∀ a : A, SoftFiber U a →L[𝕜] SoftFiber U a`. -/
def ringEquivPi : SoftCLM 𝕜 U U A ≃+* (∀ a : A, SoftFiber U a →L[𝕜] SoftFiber U a) where
  toFun := SoftCLM.fiber
  invFun := SoftCLM.ofFiber
  left_inv := SoftCLM.ofFiber_fiber
  right_inv f := funext fun a ↦ SoftCLM.fiber_ofFiber f a
  map_mul' S T := funext fun a ↦ SoftCLM.fiber_mul S T a
  map_add' S T := funext fun a ↦ SoftCLM.fiber_add S T a

@[simp] lemma ringEquivPi_apply (T : SoftCLM 𝕜 U U A) : ringEquivPi 𝕜 U A T = T.fiber := by
  rw [ringEquivPi]; rfl

@[simp] lemma ringEquivPi_symm_apply (f : ∀ a : A, SoftFiber U a →L[𝕜] SoftFiber U a) :
    (ringEquivPi 𝕜 U A).symm f = ofFiber f := by rw [ringEquivPi]; rfl

/-- A bounded soft linear operator is invertible in `SoftCLM 𝕜 U U A` if and only if each
parameter fiber operator is invertible. -/
theorem isUnit_iff_forall_isUnit (T : SoftCLM 𝕜 U U A) :
    IsUnit T ↔ ∀ a : A, IsUnit (T.fiber a) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, rfl⟩ a
    exact ⟨⟨u.1.fiber a, u.2.fiber a, by rw [← fiber_mul, u.val_inv, fiber_one],
      by rw [← fiber_mul, u.inv_val, fiber_one]⟩, rfl⟩
  · choose u hu using h
    exact ⟨⟨ofFiber fun a ↦ (u a : SoftFiber U a →L[𝕜] SoftFiber U a),
      ofFiber fun a ↦ ↑(u a)⁻¹, ext_fiber fun a ↦ by simp,
      ext_fiber fun a ↦ by simp⟩, ext_fiber fun a ↦ by simp [hu]⟩

/-- Fiber compatibility of `Ring.inverse` for invertible bounded soft linear operators. -/
@[simp] lemma ringInverse_fiber {T : SoftCLM 𝕜 U U A} (hT : IsUnit T) (a : A) :
    (Ring.inverse T).fiber a = Ring.inverse (T.fiber a) := by
  have ha : IsUnit (T.fiber a) := (isUnit_iff_forall_isUnit T).mp hT a
  refine ha.mul_right_cancel ?_
  rw [← fiber_mul, Ring.inverse_mul_cancel T hT, Ring.inverse_mul_cancel (T.fiber a) ha, fiber_one]

end SoftCLM

/-- Every bounded soft linear operator preserves soft convergence along any filter. -/
theorem SoftTendsto.map {ι : Type*} {u : ι → A → U} {l : Filter ι} {x : A → U}
    (hu : SoftTendsto u l x) (T : SoftCLM 𝕜 U V A) : SoftTendsto (fun i ↦ T (u i)) l (T x) := by
  rw [softTendsto_def] at hu ⊢
  obtain ⟨M, hM0, hM⟩ := T.bound; intro ε hε
  rw [softLt_iff] at hε
  let δ : A → ℝ := fun a ↦ ε a / (M a + 1)
  have hδa : ∀ a : A, 0 < δ a :=
    fun a ↦ div_pos (hε a) (add_pos_of_nonneg_of_pos (hM0 a) zero_lt_one)
  have hδ : SoftLt (softConst A 0) δ := (softLt_iff _ _).mpr hδa
  filter_upwards [hu δ hδ] with i hi
  rw [softLt_iff] at hi ⊢
  intro a
  have hdiff : softNorm (T (u i) - T x) a ≤ M a * softNorm (u i - x) a := by
    rw [← map_sub]; exact hM (u i - x) a
  have hlt : M a * softNorm (u i - x) a < (M a + 1) * δ a :=
    (mul_le_mul_of_nonneg_left (hi a).le (hM0 a)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one (M a)) (hδa a))
  exact hdiff.trans_lt (hlt.trans_eq (mul_div_cancel₀ (ε a)
    (add_pos_of_nonneg_of_pos (hM0 a) zero_lt_one).ne'))

/-- Every bounded soft linear operator preserves unconditional soft series convergence. -/
theorem SoftHasSum.map {ι : Type*} {f : ι → A → U} {x : A → U}
    (hf : SoftHasSum f x) (T : SoftCLM 𝕜 U V A) : SoftHasSum (fun i ↦ T (f i)) (T x) := by
  rw [softHasSum_def] at hf ⊢; simpa only [map_sum] using SoftTendsto.map hf T

/-! ### Soft operator norm -/

/-- The soft operator norm of `T : SoftCLM 𝕜 U V A` at `a : A`, defined as `‖T.fiber a‖`. -/
def softOpNorm (T : SoftCLM 𝕜 U V A) (a : A) : ℝ := ‖T.fiber a‖

lemma softOpNorm_def (T : SoftCLM 𝕜 U V A) (a : A) : softOpNorm T a = ‖T.fiber a‖ := by
  rw [softOpNorm]

/-- The soft operator norm is nonnegative at every parameter. -/
lemma softOpNorm_nonneg (T : SoftCLM 𝕜 U V A) (a : A) : 0 ≤ softOpNorm T a :=
  ContinuousLinearMap.opNorm_nonneg _

/-- Fundamental operator norm bound: `softNorm (T x) a ≤ softOpNorm T a * softNorm x a`. -/
lemma softNorm_apply_le_softOpNorm_mul (T : SoftCLM 𝕜 U V A) (x : A → U) (a : A) :
    softNorm (T x) a ≤ softOpNorm T a * softNorm x a := by
  rw [softOpNorm_def, ← SoftFiber.norm_of (T x) a, ← SoftFiber.norm_of x a,
    ← SoftCLM.fiber_apply]
  exact (T.fiber a).le_opNorm _

/-- Pointwise characterization of `softOpNorm T a ≤ m` for `0 ≤ m`. -/
lemma softOpNorm_apply_le_iff (T : SoftCLM 𝕜 U V A) {a : A} {m : ℝ} (hm : 0 ≤ m) :
    softOpNorm T a ≤ m ↔ ∀ x : A → U, softNorm (T x) a ≤ m * softNorm x a := by
  rw [softOpNorm_def, ContinuousLinearMap.opNorm_le_iff hm]
  refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
  · rw [← SoftFiber.norm_of (T x) a, ← SoftFiber.norm_of x a, ← SoftCLM.fiber_apply]; exact h _
  · have hu := h (fun _ ↦ u.val); rw [← SoftFiber.norm_def u] at hu
    have hval : softNorm (T (fun _ ↦ u.val)) a = ‖T.fiber a u‖ := by
      rw [SoftCLM.fiber_def, SoftFiber.norm_def]; exact softNorm_eq_of_apply_eq (by simp)
    rwa [← hval]

/-- Global characterization of `SoftLe (softOpNorm T) M` for nonnegative soft reals `M`. -/
theorem softOpNorm_le_iff (T : SoftCLM 𝕜 U V A) {M : A → ℝ} (hM : ∀ a : A, 0 ≤ M a) :
    SoftLe (softOpNorm T) M ↔
      ∀ (x : A → U) (a : A), softNorm (T x) a ≤ M a * softNorm x a := by
  rw [softLe_iff]
  exact ⟨fun h x a ↦ (softOpNorm_apply_le_iff T (hM a)).mp (h a) x,
    fun h a ↦ (softOpNorm_apply_le_iff T (hM a)).mpr (fun x ↦ h x a)⟩

@[simp] lemma softOpNorm_zero (a : A) : softOpNorm (0 : SoftCLM 𝕜 U V A) a = 0 := by
  simp [softOpNorm_def]

/-- A bounded soft linear operator vanishes iff its soft operator norm vanishes everywhere. -/
lemma softOpNorm_eq_zero_iff (T : SoftCLM 𝕜 U V A) :
    (∀ a : A, softOpNorm T a = 0) ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h a ↦ by simp [h]⟩
  rw [← SoftCLM.ofFiber_fiber T]; ext x a; rw [SoftCLM.ofFiber_apply, norm_eq_zero.mp (h a)]; simp

@[simp] lemma softOpNorm_neg (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm (-T) a = softOpNorm T a := by simp [softOpNorm_def]

lemma softOpNorm_add_le (S T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm (S + T) a ≤ softOpNorm S a + softOpNorm T a := by
  rw [softOpNorm_def, SoftCLM.fiber_add]; exact ContinuousLinearMap.opNorm_add_le _ _

@[simp] lemma softOpNorm_smul (c : 𝕜) (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm (c • T) a = ‖c‖ * softOpNorm T a := by simp [softOpNorm_def, norm_smul]

@[simp] lemma softOpNorm_softSmul (α : A → 𝕜) (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm (α • T) a = ‖α a‖ * softOpNorm T a := by simp [softOpNorm_def, norm_smul]

/-- The soft operator norm of the identity operator is at most `1` at every parameter. -/
lemma softOpNorm_id_le (a : A) : softOpNorm (SoftCLM.id 𝕜 U A) a ≤ 1 := by
  rw [softOpNorm_def, SoftCLM.fiber_id]; exact ContinuousLinearMap.norm_id_le

/-- When `U` is nontrivial, the soft operator norm of the identity equals `1` at every
parameter. -/
@[simp] lemma softOpNorm_id [Nontrivial U] (a : A) : softOpNorm (SoftCLM.id 𝕜 U A) a = 1 := by
  have : Nontrivial (SoftFiber U a) :=
    let ⟨u, v, huv⟩ := exists_pair_ne U
    ⟨⟨SoftFiber.of U a u, SoftFiber.of U a v, fun h ↦ huv (congrArg SoftFiber.val h)⟩⟩
  rw [softOpNorm_def, SoftCLM.fiber_id]; exact ContinuousLinearMap.norm_id

/-- Submultiplicativity of the soft operator norm under composition. -/
lemma softOpNorm_comp_le (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm (S.comp T) a ≤ softOpNorm S a * softOpNorm T a := by
  rw [softOpNorm_def, SoftCLM.fiber_comp]; exact (S.fiber a).opNorm_comp_le (T.fiber a)

/-- Submultiplicativity of the soft operator norm for endomorphism multiplication. -/
lemma softOpNorm_mul_le (S T : SoftCLM 𝕜 U U A) (a : A) :
    softOpNorm (S * T) a ≤ softOpNorm S a * softOpNorm T a := softOpNorm_comp_le S T a

private lemma image_softNorm_fiber_eq (T : SoftCLM 𝕜 U V A) (a : A) (P : ℝ → Prop) :
    (fun x : A → U ↦ softNorm (T x) a) '' { x : A → U | P (softNorm x a) } =
      (fun u : SoftFiber U a ↦ ‖T.fiber a u‖) '' { u : SoftFiber U a | P ‖u‖ } := by
  ext r; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨SoftFiber.of U a (x a), by simpa [SoftFiber.norm_of] using hx, ?_⟩
    dsimp only; rw [SoftCLM.fiber_apply, SoftFiber.norm_of]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun _ ↦ u.val, by simpa [SoftFiber.norm_def] using hu, ?_⟩
    dsimp only; rw [SoftCLM.fiber_def, SoftFiber.norm_def]; exact softNorm_eq_of_apply_eq (by simp)

/-- Supremum formula for the soft operator norm over the fiber closed unit ball at `a : A`. -/
theorem softOpNorm_eq_sSup_closedUnitBall (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm T a =
      sSup ((fun x : A → U ↦ softNorm (T x) a) '' { x : A → U | softNorm x a ≤ 1 }) := by
  rw [softOpNorm_def, ← ContinuousLinearMap.sSup_unitClosedBall_eq_norm (T.fiber a)]
  have hs : Metric.closedBall (0 : SoftFiber U a) 1 = { u : SoftFiber U a | ‖u‖ ≤ 1 } :=
    Set.ext fun _ ↦ by simp [Metric.mem_closedBall, dist_zero_right]
  rw [hs]; exact congrArg sSup (image_softNorm_fiber_eq T a (· ≤ 1)).symm

/-- When `U` is nontrivial, the soft unit sphere at `a : A` is nonempty. -/
lemma unitSphere_nonempty [Nontrivial U] (a : A) : { x : A → U | softNorm x a = 1 }.Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne U
  have hne : SoftFiber.of U a (u - v) ≠ 0 := fun h ↦ huv (sub_eq_zero.mp (congrArg SoftFiber.val h))
  have hnorm : ‖SoftFiber.of U a (u - v)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  let w : SoftFiber U a := ((‖SoftFiber.of U a (u - v)‖⁻¹ : ℝ) : 𝕜) • SoftFiber.of U a (u - v)
  refine ⟨fun _ ↦ w.val, ?_⟩
  change softNorm (fun _ ↦ w.val) a = 1
  rw [← SoftFiber.norm_def w]; dsimp only [w]
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hnorm]

/-- The soft operator norm equals the supremum over the fiber unit sphere. -/
theorem softOpNorm_eq_sSup_unitSphere (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm T a =
      sSup ((fun x : A → U ↦ softNorm (T x) a) '' { x : A → U | softNorm x a = 1 }) := by
  rw [softOpNorm_def, ← ContinuousLinearMap.sSup_sphere_eq_norm (T.fiber a)]
  have hs : Metric.sphere (0 : SoftFiber U a) 1 = { u : SoftFiber U a | ‖u‖ = 1 } :=
    Set.ext fun _ ↦ by simp
  rw [hs]; exact congrArg sSup (image_softNorm_fiber_eq T a (· = 1)).symm

end SoftCLM

/-! ### Soft adjoints, self-adjointness, positivity, and soft Loewner order -/

section FiberCompletenessLocal

local instance instCompleteSpaceSoftFiber {𝕜 U A : Type*} [RCLike 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A] [IsSoftComplete 𝕜 U A] (a : A) :
    CompleteSpace (SoftFiber U a) :=
  completeSpace_softFiber_of_isSoftComplete (𝕜 := 𝕜) a

section AdjointAndLoewner

variable {𝕜 U V W A : Type*} [RCLike 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [SoftInnerProductSpace 𝕜 U A] [IsSoftComplete 𝕜 U A]
  [AddCommGroup V] [Module 𝕜 V] [SoftInnerProductSpace 𝕜 V A] [IsSoftComplete 𝕜 V A]
  [AddCommGroup W] [Module 𝕜 W] [SoftInnerProductSpace 𝕜 W A] [IsSoftComplete 𝕜 W A]

namespace SoftCLM

/-- Soft Hilbert-space adjoint of `T : SoftCLM 𝕜 U V A`, defined fiberwise via
`(T.fiber a).adjoint`. -/
def adjoint (T : SoftCLM 𝕜 U V A) : SoftCLM 𝕜 V U A := ofFiber fun a ↦ (T.fiber a).adjoint

lemma adjoint_def (T : SoftCLM 𝕜 U V A) :
    T.adjoint = ofFiber (fun a ↦ (T.fiber a).adjoint) := by rw [adjoint]

@[simp, grind =] lemma fiber_adjoint (T : SoftCLM 𝕜 U V A) (a : A) :
    (T.adjoint).fiber a = (T.fiber a).adjoint := fiber_ofFiber _ a

end SoftCLM

/-- Adjoint identity in the second slot of `softInner` (linear in the first slot). -/
theorem softInner_adjoint_right (T : SoftCLM 𝕜 U V A) (x : A → U) (y : A → V) (a : A) :
    softInner (T x) y a = softInner x (T.adjoint y) a := by
  rw [softInner_eq_fiberInner, softInner_eq_fiberInner, ← SoftCLM.fiber_apply,
    ← SoftCLM.fiber_apply, SoftCLM.fiber_adjoint]
  exact ((T.fiber a).adjoint_inner_left (SoftFiber.of U a (x a)) (SoftFiber.of V a (y a))).symm

/-- Adjoint identity in the first slot of `softInner`. -/
theorem softInner_adjoint_left (T : SoftCLM 𝕜 U V A) (x : A → U) (y : A → V) (a : A) :
    softInner (T.adjoint y) x a = softInner y (T x) a := by
  rw [softInner_eq_fiberInner, softInner_eq_fiberInner, ← SoftCLM.fiber_apply,
    ← SoftCLM.fiber_apply, SoftCLM.fiber_adjoint]
  exact (T.fiber a).adjoint_inner_right (SoftFiber.of U a (x a)) (SoftFiber.of V a (y a))

namespace SoftCLM

/-- Uniqueness characterization of the soft adjoint. -/
theorem eq_adjoint_iff (S : SoftCLM 𝕜 V U A) (T : SoftCLM 𝕜 U V A) :
    S = T.adjoint ↔
      ∀ (x : A → U) (y : A → V) (a : A), softInner (T x) y a = softInner x (S y) a := by
  refine ⟨fun h x y a ↦ h ▸ softInner_adjoint_right T x y a, fun h ↦ ext_fiber fun a ↦ ?_⟩
  rw [fiber_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [fiber_def, fiber_def, SoftFiber.inner_def, SoftFiber.inner_def, SoftFiber.val_of,
    SoftFiber.val_of,
    softInner_eq_of_apply_eq (y₁ := fun _ ↦ S (fun _ ↦ u.val) a) (y₂ := S (fun _ ↦ u.val)) rfl rfl,
    softInner_eq_of_apply_eq (x₁ := fun _ ↦ T (fun _ ↦ v.val) a) (x₂ := T (fun _ ↦ v.val)) rfl rfl]
  exact (h (fun _ ↦ v.val) (fun _ ↦ u.val) a).symm

@[simp] lemma adjoint_adjoint (T : SoftCLM 𝕜 U V A) : T.adjoint.adjoint = T :=
  ext_fiber fun a ↦ by simp

@[simp] lemma adjoint_zero : (0 : SoftCLM 𝕜 U V A).adjoint = 0 := ext_fiber fun a ↦ by simp

@[simp] lemma adjoint_id : (id 𝕜 U A).adjoint = id 𝕜 U A :=
  ext_fiber fun a ↦ by simp [ContinuousLinearMap.adjoint_id]

@[simp] lemma adjoint_one : (1 : SoftCLM 𝕜 U U A).adjoint = 1 := adjoint_id

@[simp] lemma adjoint_comp (S : SoftCLM 𝕜 V W A) (T : SoftCLM 𝕜 U V A) :
    (S.comp T).adjoint = T.adjoint.comp S.adjoint := ext_fiber fun a ↦ by simp

@[simp] lemma adjoint_mul (S T : SoftCLM 𝕜 U U A) : (S * T).adjoint = T.adjoint * S.adjoint :=
  adjoint_comp S T

@[simp] lemma adjoint_add (S T : SoftCLM 𝕜 U V A) : (S + T).adjoint = S.adjoint + T.adjoint :=
  ext_fiber fun a ↦ by simp

@[simp] lemma adjoint_neg (T : SoftCLM 𝕜 U V A) : (-T).adjoint = -T.adjoint :=
  ext_fiber fun a ↦ by simp

@[simp] lemma adjoint_sub (S T : SoftCLM 𝕜 U V A) : (S - T).adjoint = S.adjoint - T.adjoint :=
  ext_fiber fun a ↦ by simp

@[simp] lemma adjoint_smul (c : 𝕜) (T : SoftCLM 𝕜 U V A) :
    (c • T).adjoint = (starRingEnd 𝕜 c) • T.adjoint := ext_fiber fun a ↦ by
  rw [fiber_adjoint, fiber_smul, LinearIsometryEquiv.map_smulₛₗ, fiber_smul, fiber_adjoint]

@[simp] lemma adjoint_softSmul (α : A → 𝕜) (T : SoftCLM 𝕜 U V A) :
    (α • T).adjoint = (fun a ↦ starRingEnd 𝕜 (α a)) • T.adjoint := ext_fiber fun a ↦ by
  rw [fiber_adjoint, fiber_softSmul, LinearIsometryEquiv.map_smulₛₗ, fiber_softSmul, fiber_adjoint]

@[simp] lemma adjoint_softSmulId (α : A → 𝕜) :
    (softSmulId α : SoftCLM 𝕜 U U A).adjoint = softSmulId (fun a ↦ starRingEnd 𝕜 (α a)) := by
  rw [softSmulId_def, adjoint_softSmul, adjoint_id, softSmulId_def]

end SoftCLM

/-- Taking the soft adjoint preserves the soft operator norm at every parameter. -/
@[simp] lemma softOpNorm_adjoint (T : SoftCLM 𝕜 U V A) (a : A) :
    softOpNorm T.adjoint a = softOpNorm T a := by
  rw [softOpNorm_def, softOpNorm_def, SoftCLM.fiber_adjoint, LinearIsometryEquiv.norm_map]

/-- Star structure on `SoftCLM 𝕜 U U A` given by the soft adjoint. -/
instance instStarSoftCLM : Star (SoftCLM 𝕜 U U A) := ⟨SoftCLM.adjoint⟩

/-- Star-ring structure on `SoftCLM 𝕜 U U A`. -/
instance instStarRingSoftCLM : StarRing (SoftCLM 𝕜 U U A) where
  star_involutive := SoftCLM.adjoint_adjoint
  star_mul := SoftCLM.adjoint_mul
  star_add := SoftCLM.adjoint_add

lemma star_eq_adjoint (T : SoftCLM 𝕜 U U A) : star T = T.adjoint := rfl

/-- A soft endomorphism `T : SoftCLM 𝕜 U U A` is soft self-adjoint if `T.adjoint = T`. -/
def IsSoftSelfAdjoint (T : SoftCLM 𝕜 U U A) : Prop := T.adjoint = T

lemma isSoftSelfAdjoint_def (T : SoftCLM 𝕜 U U A) : IsSoftSelfAdjoint T ↔ T.adjoint = T := Iff.rfl

@[simp, grind =] lemma isSoftSelfAdjoint_iff (T : SoftCLM 𝕜 U U A) :
    IsSoftSelfAdjoint T ↔ T.adjoint = T := Iff.rfl

/-- Fiberwise characterization of soft self-adjointness. -/
theorem isSoftSelfAdjoint_iff_forall_isSelfAdjoint (T : SoftCLM 𝕜 U U A) :
    IsSoftSelfAdjoint T ↔ ∀ a : A, IsSelfAdjoint (T.fiber a) := by
  rw [isSoftSelfAdjoint_def]
  refine ⟨fun h a ↦ ?_, fun h ↦ SoftCLM.ext_fiber fun a ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ← SoftCLM.fiber_adjoint, h]
  · rw [SoftCLM.fiber_adjoint]; exact (h a).adjoint_eq

/-- Soft inner-product symmetry characterization of soft self-adjointness. -/
theorem isSoftSelfAdjoint_iff_softInner (T : SoftCLM 𝕜 U U A) :
    IsSoftSelfAdjoint T ↔
      ∀ (x y : A → U) (a : A), softInner (T x) y a = softInner x (T y) a := by
  rw [isSoftSelfAdjoint_def, eq_comm, SoftCLM.eq_adjoint_iff]

lemma isSoftSelfAdjoint_zero : IsSoftSelfAdjoint (0 : SoftCLM 𝕜 U U A) := by simp

lemma isSoftSelfAdjoint_id : IsSoftSelfAdjoint (SoftCLM.id 𝕜 U A) := by simp

lemma isSoftSelfAdjoint_one : IsSoftSelfAdjoint (1 : SoftCLM 𝕜 U U A) := by simp

lemma IsSoftSelfAdjoint.add {S T : SoftCLM 𝕜 U U A}
    (hS : IsSoftSelfAdjoint S) (hT : IsSoftSelfAdjoint T) : IsSoftSelfAdjoint (S + T) := by
  simp only [isSoftSelfAdjoint_iff, SoftCLM.adjoint_add] at hS hT ⊢; rw [hS, hT]

lemma IsSoftSelfAdjoint.sub {S T : SoftCLM 𝕜 U U A}
    (hS : IsSoftSelfAdjoint S) (hT : IsSoftSelfAdjoint T) : IsSoftSelfAdjoint (S - T) := by
  simp only [isSoftSelfAdjoint_iff, SoftCLM.adjoint_sub] at hS hT ⊢; rw [hS, hT]

lemma isSoftSelfAdjoint_softSmulId_ofReal (C : A → ℝ) :
    IsSoftSelfAdjoint (SoftCLM.softSmulId (RCLike.ofReal ∘ C) : SoftCLM 𝕜 U U A) := by
  simp [isSoftSelfAdjoint_iff, Function.comp_def]

/-- A soft endomorphism `T : SoftCLM 𝕜 U U A` is soft positive if it is soft self-adjoint and
satisfies `0 ≤ RCLike.re (softInner (T x) x a)` for all `x : A → U` and `a : A`. -/
def IsSoftPositive (T : SoftCLM 𝕜 U U A) : Prop :=
  IsSoftSelfAdjoint T ∧ ∀ (x : A → U) (a : A), 0 ≤ RCLike.re (softInner (T x) x a)

lemma isSoftPositive_def (T : SoftCLM 𝕜 U U A) : IsSoftPositive T ↔
    IsSoftSelfAdjoint T ∧ ∀ (x : A → U) (a : A), 0 ≤ RCLike.re (softInner (T x) x a) := Iff.rfl

@[grind =] lemma isSoftPositive_iff (T : SoftCLM 𝕜 U U A) : IsSoftPositive T ↔
    IsSoftSelfAdjoint T ∧ ∀ (x : A → U) (a : A), 0 ≤ RCLike.re (softInner (T x) x a) := Iff.rfl

lemma IsSoftPositive.isSoftSelfAdjoint {T : SoftCLM 𝕜 U U A} (hT : IsSoftPositive T) :
    IsSoftSelfAdjoint T := hT.1

/-- Fiberwise characterization of soft positivity. -/
theorem isSoftPositive_iff_forall_isPositive (T : SoftCLM 𝕜 U U A) :
    IsSoftPositive T ↔ ∀ a : A, (T.fiber a).IsPositive := by
  constructor
  · rintro ⟨hsa, hpos⟩ a
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨(isSoftSelfAdjoint_iff_forall_isSelfAdjoint T).mp hsa a, fun u ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, SoftCLM.fiber_def,
      SoftFiber.inner_def, SoftFiber.val_of, softInner_eq_of_apply_eq
        (x₁ := fun _ ↦ T (fun _ ↦ u.val) a) (x₂ := T (fun _ ↦ u.val)) rfl rfl]
    exact hpos (fun _ ↦ u.val) a
  · intro h
    refine ⟨(isSoftSelfAdjoint_iff_forall_isSelfAdjoint T).mpr fun a ↦ (h a).isSelfAdjoint,
      fun x a ↦ ?_⟩
    rw [softInner_eq_fiberInner, ← SoftCLM.fiber_apply, inner_re_symm]
    exact (h a).re_inner_nonneg_left _

lemma isSoftPositive_zero : IsSoftPositive (0 : SoftCLM 𝕜 U U A) :=
  ⟨isSoftSelfAdjoint_zero, fun _ _ ↦ by simp⟩

lemma isSoftPositive_one : IsSoftPositive (1 : SoftCLM 𝕜 U U A) := by
  refine ⟨isSoftSelfAdjoint_one, fun x a ↦ ?_⟩
  rw [SoftCLM.one_apply, ← softNorm_sq_eq_re_softInner]; exact sq_nonneg _

lemma IsSoftPositive.add {S T : SoftCLM 𝕜 U U A}
    (hS : IsSoftPositive S) (hT : IsSoftPositive T) : IsSoftPositive (S + T) := by
  rw [isSoftPositive_iff_forall_isPositive] at hS hT ⊢
  intro a; rw [SoftCLM.fiber_add]; exact (hS a).add (hT a)

lemma isSoftPositive_softSmulId_ofReal {C : A → ℝ} (hC : ∀ a : A, 0 ≤ C a) :
    IsSoftPositive (SoftCLM.softSmulId (RCLike.ofReal ∘ C) : SoftCLM 𝕜 U U A) := by
  refine ⟨isSoftSelfAdjoint_softSmulId_ofReal C, fun x a ↦ ?_⟩
  rw [SoftCLM.softSmulId_apply, softInner_smul_left, Function.comp_apply,
    RCLike.re_ofReal_mul, ← softNorm_sq_eq_re_softInner]
  exact mul_nonneg (hC a) (sq_nonneg _)

/-- Soft Loewner non-strict order `S₁ ≤̃ S₂`, defined as `IsSoftPositive (S₂ - S₁)`. -/
def SoftOpLe (S₁ S₂ : SoftCLM 𝕜 U U A) : Prop := IsSoftPositive (S₂ - S₁)

lemma softOpLe_def (S₁ S₂ : SoftCLM 𝕜 U U A) : SoftOpLe S₁ S₂ ↔ IsSoftPositive (S₂ - S₁) := Iff.rfl

@[simp, grind =] lemma softOpLe_iff (S₁ S₂ : SoftCLM 𝕜 U U A) :
    SoftOpLe S₁ S₂ ↔ IsSoftPositive (S₂ - S₁) := Iff.rfl

/-- Fiberwise Loewner order characterization of `SoftOpLe`. -/
theorem softOpLe_iff_forall_le (S₁ S₂ : SoftCLM 𝕜 U U A) :
    SoftOpLe S₁ S₂ ↔ ∀ a : A, S₁.fiber a ≤ S₂.fiber a := by
  rw [softOpLe_iff, isSoftPositive_iff_forall_isPositive]
  simp [SoftCLM.fiber_sub, ContinuousLinearMap.le_def]

omit [IsSoftComplete 𝕜 U A] in
private lemma re_softInner_sub_left (S₁ S₂ : SoftCLM 𝕜 U U A) (x : A → U) (a : A) :
    RCLike.re (softInner ((S₂ - S₁) x) x a) =
      RCLike.re (softInner (S₂ x) x a) - RCLike.re (softInner (S₁ x) x a) := by
  rw [SoftCLM.sub_apply, sub_eq_add_neg, softInner_add_left,
    softInner_eq_fiberInner (-(S₁ x)) x a, Pi.neg_apply, SoftFiber.of_neg, inner_neg_right,
    ← softInner_eq_fiberInner, map_add, map_neg]; ring

/-- Quadratic-form characterization of `SoftOpLe` for soft self-adjoint operators. -/
theorem softOpLe_iff_re_softInner_le {S₁ S₂ : SoftCLM 𝕜 U U A}
    (h₁ : IsSoftSelfAdjoint S₁) (h₂ : IsSoftSelfAdjoint S₂) :
    SoftOpLe S₁ S₂ ↔ ∀ (x : A → U) (a : A),
      RCLike.re (softInner (S₁ x) x a) ≤ RCLike.re (softInner (S₂ x) x a) := by
  rw [softOpLe_iff, isSoftPositive_iff]
  refine ⟨fun ⟨_, h⟩ x a ↦ ?_, fun h ↦ ⟨h₂.sub h₁, fun x a ↦ ?_⟩⟩
  · have hx := h x a; rw [re_softInner_sub_left] at hx; linarith
  · rw [re_softInner_sub_left]; linarith [h x a]

/-- Reflexivity of the soft Loewner order. -/
lemma softOpLe_refl (S : SoftCLM 𝕜 U U A) : SoftOpLe S S := by
  rw [softOpLe_iff, sub_self]; exact isSoftPositive_zero

/-- Transitivity of the soft Loewner order. -/
lemma softOpLe_trans {S₁ S₂ S₃ : SoftCLM 𝕜 U U A}
    (h₁₂ : SoftOpLe S₁ S₂) (h₂₃ : SoftOpLe S₂ S₃) : SoftOpLe S₁ S₃ := by
  rw [softOpLe_iff_forall_le] at h₁₂ h₂₃ ⊢; intro a; exact (h₁₂ a).trans (h₂₃ a)

/-- Antisymmetry of the soft Loewner order. -/
lemma softOpLe_antisymm {S₁ S₂ : SoftCLM 𝕜 U U A}
    (h₁₂ : SoftOpLe S₁ S₂) (h₂₁ : SoftOpLe S₂ S₁) : S₁ = S₂ := by
  rw [softOpLe_iff_forall_le] at h₁₂ h₂₁
  exact SoftCLM.ext_fiber fun a ↦ le_antisymm (h₁₂ a) (h₂₁ a)

/-- Naive strict soft operator order `S₁ <̃ S₂` requiring strict inequality for all `x : A → U`.
On any nonempty parameter set, this predicate is vacuously false (test at `x = 0`). -/
def SoftOpLt (S₁ S₂ : SoftCLM 𝕜 U U A) : Prop :=
  IsSoftSelfAdjoint (S₂ - S₁) ∧
    ∀ (x : A → U) (a : A), RCLike.re (softInner (S₁ x) x a) < RCLike.re (softInner (S₂ x) x a)

lemma softOpLt_def (S₁ S₂ : SoftCLM 𝕜 U U A) : SoftOpLt S₁ S₂ ↔ IsSoftSelfAdjoint (S₂ - S₁) ∧
    ∀ (x : A → U) (a : A),
      RCLike.re (softInner (S₁ x) x a) < RCLike.re (softInner (S₂ x) x a) := Iff.rfl

@[grind =] lemma softOpLt_iff (S₁ S₂ : SoftCLM 𝕜 U U A) :
    SoftOpLt S₁ S₂ ↔ IsSoftSelfAdjoint (S₂ - S₁) ∧ ∀ (x : A → U) (a : A),
      RCLike.re (softInner (S₁ x) x a) < RCLike.re (softInner (S₂ x) x a) := Iff.rfl

/-- Whenever `A` is nonempty, `SoftOpLt S₁ S₂` fails identically (evaluating at `x = 0`). -/
theorem not_softOpLt [Nonempty A] (S₁ S₂ : SoftCLM 𝕜 U U A) : ¬ SoftOpLt S₁ S₂ := by
  rintro ⟨_, h⟩; have h0 := h 0 (Classical.arbitrary A); simp at h0

/-- Non-vacuous strict soft Loewner order `S₁ <̃₀ S₂`, requiring strict inequality at every
parameter `a : A` for all soft vectors `x : A → U` that are fiberwise nonzero (`∀ a, x a ≠ 0`). -/
def SoftOpLtNeZero (S₁ S₂ : SoftCLM 𝕜 U U A) : Prop :=
  IsSoftSelfAdjoint (S₂ - S₁) ∧
    ∀ x : A → U, (∀ a : A, x a ≠ 0) →
      ∀ a : A, RCLike.re (softInner (S₁ x) x a) < RCLike.re (softInner (S₂ x) x a)

lemma softOpLtNeZero_def (S₁ S₂ : SoftCLM 𝕜 U U A) :
    SoftOpLtNeZero S₁ S₂ ↔ IsSoftSelfAdjoint (S₂ - S₁) ∧ ∀ x : A → U, (∀ a : A, x a ≠ 0) →
      ∀ a : A, RCLike.re (softInner (S₁ x) x a) < RCLike.re (softInner (S₂ x) x a) := Iff.rfl

@[grind =] lemma softOpLtNeZero_iff (S₁ S₂ : SoftCLM 𝕜 U U A) :
    SoftOpLtNeZero S₁ S₂ ↔ IsSoftSelfAdjoint (S₂ - S₁) ∧ ∀ x : A → U, (∀ a : A, x a ≠ 0) →
      ∀ a : A, RCLike.re (softInner (S₁ x) x a) < RCLike.re (softInner (S₂ x) x a) := Iff.rfl

/-- Fiberwise characterization of `SoftOpLtNeZero`. -/
theorem softOpLtNeZero_iff_forall_fiber (S₁ S₂ : SoftCLM 𝕜 U U A) :
    SoftOpLtNeZero S₁ S₂ ↔ IsSoftSelfAdjoint (S₂ - S₁) ∧
      ∀ (a : A) (u : SoftFiber U a), u ≠ 0 →
        RCLike.re ⟪u, S₁.fiber a u⟫_𝕜 < RCLike.re ⟪u, S₂.fiber a u⟫_𝕜 := by
  refine and_congr_right fun _ ↦ ⟨fun h a u hu ↦ ?_, fun h x hx a ↦ ?_⟩
  · have hlt := h (fun _ ↦ u.val) (fun _ h0 ↦ hu (SoftFiber.ext h0)) a
    rw [SoftCLM.fiber_def, SoftCLM.fiber_def, SoftFiber.inner_def, SoftFiber.inner_def,
      SoftFiber.val_of, SoftFiber.val_of]
    simpa [softInner_eq_of_apply_eq] using hlt
  · have hne : SoftFiber.of U a (x a) ≠ 0 := fun h0 ↦ hx a (congrArg SoftFiber.val h0)
    rw [softInner_eq_fiberInner, softInner_eq_fiberInner, ← SoftCLM.fiber_apply,
      ← SoftCLM.fiber_apply]
    exact h a (SoftFiber.of U a (x a)) hne

/-- Every strict soft Loewner inequality `SoftOpLtNeZero` implies `SoftOpLe`. -/
theorem SoftOpLtNeZero.softOpLe {S₁ S₂ : SoftCLM 𝕜 U U A} (h : SoftOpLtNeZero S₁ S₂) :
    SoftOpLe S₁ S₂ := by
  refine ⟨h.1, fun x a ↦ ?_⟩
  by_cases hxa : x a = 0
  · have hzx : (S₂ - S₁) x a = 0 := by
      rw [(S₂ - S₁).apply_eq_of_apply_eq (x₁ := x) (x₂ := 0) hxa, map_zero]; rfl
    have h0 : softInner ((S₂ - S₁) x) x a = 0 := by
      rw [softInner_eq_of_apply_eq (x₁ := (S₂ - S₁) x) (x₂ := 0) (y₁ := x) (y₂ := 0) hzx hxa]; simp
    rw [h0, map_zero]
  · have hlt := h.2 (fun _ ↦ x a) (fun _ ↦ hxa) a
    have heq : softInner ((S₂ - S₁) x) x a =
        softInner ((S₂ - S₁) (fun _ ↦ x a)) (fun _ ↦ x a) a :=
      softInner_eq_of_apply_eq ((S₂ - S₁).apply_eq_of_apply_eq rfl) rfl
    rw [heq, re_softInner_sub_left]; linarith

/-- Self-adjointness of `Ring.inverse T` whenever `T` is soft self-adjoint. -/
theorem isSoftSelfAdjoint_ringInverse {T : SoftCLM 𝕜 U U A} (hT : IsSoftSelfAdjoint T) :
    IsSoftSelfAdjoint (Ring.inverse T) := by
  by_cases hunit : IsUnit T
  · rw [isSoftSelfAdjoint_iff_forall_isSelfAdjoint] at hT ⊢
    intro a; rw [SoftCLM.ringInverse_fiber hunit a]; exact (hT a).ringInverse
  · rw [Ring.inverse_non_unit T hunit]; exact isSoftSelfAdjoint_zero

/-- Positivity of `Ring.inverse T` whenever `T` is soft positive. -/
theorem isSoftPositive_ringInverse {T : SoftCLM 𝕜 U U A} (hT : IsSoftPositive T) :
    IsSoftPositive (Ring.inverse T) := by
  by_cases hunit : IsUnit T
  · rw [isSoftPositive_iff_forall_isPositive] at hT ⊢
    intro a; have ha : IsUnit (T.fiber a) := (SoftCLM.isUnit_iff_forall_isUnit T).mp hunit a
    rw [SoftCLM.ringInverse_fiber hunit a]
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨(hT a).isSelfAdjoint.ringInverse, fun u ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    let v : SoftFiber U a := Ring.inverse (T.fiber a) u
    have huv : T.fiber a v = u := by
      simpa [mul_apply_eq_comp, one_apply_eq_self, v] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel (T.fiber a) ha) u
    calc 0 ≤ RCLike.re ⟪T.fiber a v, v⟫_𝕜 := (hT a).re_inner_nonneg_left v
      _ = RCLike.re ⟪v, T.fiber a v⟫_𝕜 := inner_re_symm _ _
      _ = RCLike.re ⟪Ring.inverse (T.fiber a) u, u⟫_𝕜 := by rw [huv]
  · rw [Ring.inverse_non_unit T hunit]; exact isSoftPositive_zero

private lemma clm_isSymmetric_ofReal_smul_id {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (r : ℝ) :
    (((r : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric := fun u v ↦ by
  simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

private lemma clm_re_inner_ofReal_smul_id {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (r : ℝ) (u : H) :
    RCLike.re ⟪((r : 𝕜) • ContinuousLinearMap.id 𝕜 H) u, u⟫_𝕜 = r * ‖u‖ ^ 2 := by
  simp [inner_smul_left, RCLike.conj_ofReal]

private lemma clm_inv_bounds_of_bounds {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T : H →L[𝕜] H} {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hlower : ((c : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ T)
    (hupper : T ≤ ((d : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H) :
    IsUnit T ∧ ((d⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ Ring.inverse T ∧
      Ring.inverse T ≤ ((c⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  have hd : 0 < d := hc.trans_le hcd
  have hlower_pos := (ContinuousLinearMap.le_def).mp hlower
  have hupper_pos := (ContinuousLinearMap.le_def).mp hupper
  have hTsymm : (T : H →ₗ[𝕜] H).IsSymmetric := by
    have hsum : (T : H →ₗ[𝕜] H) =
        ((T - (c : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) : H →ₗ[𝕜] H) +
          (((c : 𝕜) • ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) : H →ₗ[𝕜] H) := by ext u; simp
    rw [hsum]; exact hlower_pos.isSymmetric.add (clm_isSymmetric_ofReal_smul_id (𝕜 := 𝕜) c)
  have hlow : ∀ u : H, c * ‖u‖ ^ 2 ≤ RCLike.re ⟪T u, u⟫_𝕜 := fun u ↦ by
    have hu := hlower_pos.re_inner_nonneg_left u
    rw [sub_apply, inner_sub_left, map_sub, clm_re_inner_ofReal_smul_id] at hu; linarith
  have hupp : ∀ u : H, RCLike.re ⟪T u, u⟫_𝕜 ≤ d * ‖u‖ ^ 2 := fun u ↦ by
    have hu := hupper_pos.re_inner_nonneg_left u
    rw [sub_apply, inner_sub_left, map_sub, clm_re_inner_ofReal_smul_id] at hu; linarith
  have hunit : IsUnit T :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map T (c := ⟨c, hc.le⟩) hc fun u ↦
      (mul_comm _ _).le.trans ((hlow u).trans (RCLike.re_le_norm _))
  let Tinv : H →L[𝕜] H := Ring.inverse T
  have hTinv_symm : (Tinv : H →ₗ[𝕜] H).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hTsymm).ringInverse.isSymmetric
  have hT_Tinv : ∀ y : H, T (Tinv y) = y := fun y ↦ by
    simpa [mul_apply_eq_comp, one_apply_eq_self, Tinv] using
      DFunLike.congr_fun (Ring.mul_inverse_cancel T hunit) y
  have hnorm_lower : ∀ x : H, ‖x‖ ≤ c⁻¹ * ‖T x‖ := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    · have hcs : c * ‖x‖ ^ 2 ≤ ‖T x‖ * ‖x‖ :=
        (hlow x).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
      have hcx : c * ‖x‖ ≤ ‖T x‖ := by have := norm_pos_iff.mpr hx; nlinarith [sq_nonneg ‖x‖]
      rw [← div_eq_inv_mul]; exact (le_div_iff₀ hc).mpr (by linarith)
  have hinv_upper : Tinv ≤ ((c⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
    refine ⟨(clm_isSymmetric_ofReal_smul_id (𝕜 := 𝕜) c⁻¹).sub hTinv_symm, fun y ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
      clm_re_inner_ofReal_smul_id]
    let x := Tinv y; have hy : T x = y := hT_Tinv y
    exact sub_nonneg.mpr <| by
      calc RCLike.re ⟪x, y⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜 := by rw [← hy, inner_re_symm]
        _ ≤ ‖T x‖ * ‖x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖T x‖ * (c⁻¹ * ‖T x‖) := mul_le_mul_of_nonneg_left (hnorm_lower x) (norm_nonneg _)
        _ = c⁻¹ * ‖y‖ ^ 2 := by rw [hy]; ring
  have hnorm_upper : ∀ x : H, d⁻¹ * ‖T x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    · have hax : 0 < RCLike.re ⟪T x, x⟫_𝕜 :=
        lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hlow x)
      have hTx : T x ≠ 0 := fun h0 ↦ by
        have hnl := hnorm_lower x; rw [h0, norm_zero, mul_zero] at hnl
        linarith [norm_pos_iff.mpr hx]
      let t : ℝ := ‖T x‖ ^ 2 / RCLike.re ⟪T x, x⟫_𝕜
      have hquad : 0 ≤ RCLike.re ⟪T (T x - (t : 𝕜) • x), T x - (t : 𝕜) • x⟫_𝕜 :=
        (mul_nonneg hc.le (sq_nonneg _)).trans (hlow _)
      have hcross1 : ⟪T (T x), x⟫_𝕜 = (‖T x‖ ^ 2 : 𝕜) := by
        simpa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow] using hTsymm (T x) x
      have hcross2 : ⟪T x, x⟫_𝕜 = (RCLike.re ⟪T x, x⟫_𝕜 : 𝕜) :=
        (RCLike.conj_eq_iff_re.mp (by simpa [inner_conj_symm] using (hTsymm x x).symm)).symm
      have hexp : RCLike.re ⟪T (T x - (t : 𝕜) • x), T x - (t : 𝕜) • x⟫_𝕜 =
          RCLike.re ⟪T (T x), T x⟫_𝕜 - 2 * t * ‖T x‖ ^ 2 + t ^ 2 * RCLike.re ⟪T x, x⟫_𝕜 := by
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_ofReal, hcross1, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re]
        rw [hcross2, RCLike.ofReal_re]; ring
      rw [hexp] at hquad
      have hdisc : ‖T x‖ ^ 4 ≤ RCLike.re ⟪T x, x⟫_𝕜 * RCLike.re ⟪T (T x), T x⟫_𝕜 := by
        have ht1 : t * RCLike.re ⟪T x, x⟫_𝕜 = ‖T x‖ ^ 2 := div_mul_cancel₀ _ hax.ne'
        have hmul := mul_nonneg hax.le hquad; nlinarith [ht1]
      have hsq_le : ‖T x‖ ^ 2 ≤ d * RCLike.re ⟪T x, x⟫_𝕜 := by
        have hstep := hdisc.trans (mul_le_mul_of_nonneg_left (hupp (T x)) hax.le)
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hTx)]
      rw [← div_eq_inv_mul]; exact (div_le_iff₀' hd).mpr hsq_le
  have hinv_lower : ((d⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ Tinv := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
    refine ⟨hTinv_symm.sub (clm_isSymmetric_ofReal_smul_id (𝕜 := 𝕜) d⁻¹), fun y ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
      clm_re_inner_ofReal_smul_id]
    let x := Tinv y; have hy : T x = y := hT_Tinv y
    exact sub_nonneg.mpr <| calc d⁻¹ * ‖y‖ ^ 2 = d⁻¹ * ‖T x‖ ^ 2 := by rw [hy]
      _ ≤ RCLike.re ⟪T x, x⟫_𝕜 := hnorm_upper x
      _ = RCLike.re ⟪x, y⟫_𝕜 := by rw [← hy, inner_re_symm]
  exact ⟨hunit, hinv_lower, hinv_upper⟩

/-- **Soft Loewner Inverse Bounds**: if `0 < C a ≤ D a` for all `a : A` and
`C • I ≤̃ S ≤̃ D • I`, then `S` is invertible in `SoftCLM 𝕜 U U A` and
`D⁻¹ • I ≤̃ Ring.inverse S ≤̃ C⁻¹ • I`. -/
theorem softOpLe_ringInverse_of_bounds {S : SoftCLM 𝕜 U U A} {C D : A → ℝ}
    (hC : ∀ a : A, 0 < C a) (hCD : ∀ a : A, C a ≤ D a)
    (hlower : SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ C)) S)
    (hupper : SoftOpLe S (SoftCLM.softSmulId (RCLike.ofReal ∘ D))) :
    IsUnit S ∧
      SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ D⁻¹)) (Ring.inverse S) ∧
      SoftOpLe (Ring.inverse S) (SoftCLM.softSmulId (RCLike.ofReal ∘ C⁻¹)) := by
  rw [softOpLe_iff_forall_le] at hlower hupper
  have hfib : ∀ a : A, IsUnit (S.fiber a) ∧
      (((D a)⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (SoftFiber U a) ≤ Ring.inverse (S.fiber a) ∧
      Ring.inverse (S.fiber a) ≤ (((C a)⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (SoftFiber U a) :=
    fun a ↦ by
      have hl := hlower a; have hu := hupper a
      simp only [SoftCLM.fiber_softSmulId, Function.comp_apply] at hl hu
      exact clm_inv_bounds_of_bounds (hC a) (hCD a) hl hu
  have hunit : IsUnit S := (SoftCLM.isUnit_iff_forall_isUnit S).mpr fun a ↦ (hfib a).1
  refine ⟨hunit, ?_, ?_⟩
  · rw [softOpLe_iff_forall_le]; intro a
    simp only [SoftCLM.fiber_softSmulId, Function.comp_apply, Pi.inv_apply,
      SoftCLM.ringInverse_fiber hunit a]; exact (hfib a).2.1
  · rw [softOpLe_iff_forall_le]; intro a
    simp only [SoftCLM.fiber_softSmulId, Function.comp_apply, Pi.inv_apply,
      SoftCLM.ringInverse_fiber hunit a]; exact (hfib a).2.2

end AdjointAndLoewner

end FiberCompletenessLocal

/-! ### Nontrivial parameter-varying witnesses on `WeightedSoftHilbert` -/

namespace WeightedSoftHilbert

private lemma re_ofReal_mul_inner_self (r : ℝ) (z : ℂ) :
    RCLike.re ((r : ℂ) * ⟪z, z⟫_ℂ) = r * ‖z‖ ^ 2 := by
  have h := RCLike.re_ofReal_mul r ⟪z, z⟫_ℂ; rwa [← norm_sq_eq_re_inner] at h

/-- Soft-norm bound for coordinatewise real multiplication on `WeightedSoftHilbert`. -/
lemma softNorm_weightedDiag_le (w : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → WeightedSoftHilbert)
    (a : Fin 2) :
    softNorm (fun b ↦ of (WithLp.toLp 2 fun i ↦ (w b i : ℂ) * (x b).val.ofLp i)) a ≤
      max |w a 0| |w a 1| * softNorm x a := by
  have hm0 : 0 ≤ max |w a 0| |w a 1| := le_max_of_le_left (abs_nonneg _)
  refine (sq_le_sq₀ (softNorm_nonneg _ _) (mul_nonneg hm0 (softNorm_nonneg _ _))).mp ?_
  rw [mul_pow, softNorm_sq_apply, softNorm_sq_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [val_of, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hwi : |w a i| ^ 2 ≤ (max |w a 0| |w a 1|) ^ 2 := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc weightedSoftWeight a i * (|w a i| ^ 2 * ‖(x a).val.ofLp i‖ ^ 2)
      ≤ weightedSoftWeight a i * ((max |w a 0| |w a 1|) ^ 2 * ‖(x a).val.ofLp i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwi (sq_nonneg _))
          (weightedSoftWeight_pos a i).le
    _ = (max |w a 0| |w a 1|) ^ 2 * (weightedSoftWeight a i * ‖(x a).val.ofLp i‖ ^ 2) := by ring

/-- Diagonal bounded soft linear operator on `WeightedSoftHilbert` acting on coordinate `i` at
parameter `a` by multiplication by `w a i`. -/
def weightedDiagOp (w : Fin 2 → Fin 2 → ℝ) :
    SoftCLM ℂ WeightedSoftHilbert WeightedSoftHilbert (Fin 2) where
  toFun x a := WeightedSoftHilbert.of (WithLp.toLp 2 fun i ↦ (w a i : ℂ) * (x a).val.ofLp i)
  map_add' x y := by ext a i; simp [mul_add]
  map_softSmul' α x := by ext a i; simp [mul_left_comm]
  bound' := ⟨fun a ↦ max |w a 0| |w a 1|, fun _ ↦ le_max_of_le_left (abs_nonneg _),
    softNorm_weightedDiag_le w⟩

@[simp, grind =] lemma weightedDiagOp_apply (w : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → WeightedSoftHilbert) (a i : Fin 2) :
    ((weightedDiagOp w x a).val.ofLp i) = (w a i : ℂ) * (x a).val.ofLp i := by
  rw [weightedDiagOp]; rfl

private lemma weightedDiagOp_inner_term (r s : ℝ) (z : ℂ) :
    RCLike.re ((r : ℂ) * ⟪z, (s : ℂ) * z⟫_ℂ) = (r * s) * ‖z‖ ^ 2 := by
  have hm : (s : ℂ) * z = (s : ℂ) • z := rfl
  rw [hm, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, re_ofReal_mul_inner_self]

/-- Every real diagonal operator `weightedDiagOp w` is soft self-adjoint. -/
lemma isSoftSelfAdjoint_weightedDiagOp (w : Fin 2 → Fin 2 → ℝ) :
    IsSoftSelfAdjoint (weightedDiagOp w) := by
  rw [isSoftSelfAdjoint_iff_softInner]; intro x y a
  simp only [softInner_apply, weightedDiagOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul (starRingEnd ℂ), Complex.conj_ofReal]; ring

/-- Nonnegative diagonal entries yield a soft positive operator on `WeightedSoftHilbert`. -/
lemma isSoftPositive_weightedDiagOp {w : Fin 2 → Fin 2 → ℝ} (hw : ∀ a i, 0 ≤ w a i) :
    IsSoftPositive (weightedDiagOp w) := by
  refine ⟨isSoftSelfAdjoint_weightedDiagOp w, fun x a ↦ ?_⟩
  simp only [softInner_apply, weightedDiagOp_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [weightedDiagOp_inner_term]
  exact mul_nonneg (mul_nonneg (weightedSoftWeight_pos a i).le (hw a i)) (sq_nonneg _)

private lemma abs_le_softOpNorm_weightedDiagOp (w : Fin 2 → Fin 2 → ℝ) (a i : Fin 2) :
    |w a i| ≤ softOpNorm (weightedDiagOp w) a := by
  let e : Fin 2 → WeightedSoftHilbert := fun _ ↦ of (WithLp.toLp 2 (Pi.single i 1))
  have hne : softNorm e a ≠ 0 := by
    intro h0; have hsq : softNorm e a ^ 2 = 0 := by rw [h0]; norm_num
    rw [softNorm_sq_apply] at hsq
    have hterm : weightedSoftWeight a i * ‖(e a).val.ofLp i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (weightedSoftWeight_pos a j).le (sq_nonneg _)).mp hsq i (Finset.mem_univ i)
    simp only [e, val_of, Pi.single_eq_same, norm_one, one_pow, mul_one] at hterm
    exact (weightedSoftWeight_pos a i).ne' hterm
  have hnorm : softNorm (weightedDiagOp w e) a = |w a i| * softNorm e a := by
    refine (sq_eq_sq₀ (softNorm_nonneg _ _) (mul_nonneg (abs_nonneg _)
      (softNorm_nonneg _ _))).mp ?_
    rw [mul_pow, softNorm_sq_apply, softNorm_sq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [weightedDiagOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow]; ring
    · simp [e, hj]
  have hle := softNorm_apply_le_softOpNorm_mul (weightedDiagOp w) e a
  rw [hnorm] at hle
  exact le_of_mul_le_mul_right hle (lt_of_le_of_ne (softNorm_nonneg _ _) hne.symm)

/-- Exact formula for the soft operator norm of `weightedDiagOp w`. -/
lemma softOpNorm_weightedDiagOp (w : Fin 2 → Fin 2 → ℝ) (a : Fin 2) :
    softOpNorm (weightedDiagOp w) a = max |w a 0| |w a 1| := by
  refine le_antisymm ?_ (max_le (abs_le_softOpNorm_weightedDiagOp w a 0)
    (abs_le_softOpNorm_weightedDiagOp w a 1))
  rw [softOpNorm_apply_le_iff _ (le_max_of_le_left (abs_nonneg _))]
  exact fun x ↦ softNorm_weightedDiag_le w x a

private lemma re_softInner_weightedDiagOp_le (u v : Fin 2 → Fin 2 → ℝ) (huv : ∀ a i, u a i ≤ v a i)
    (x : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    RCLike.re (softInner (weightedDiagOp u x) x a) ≤
      RCLike.re (softInner (weightedDiagOp v x) x a) := by
  simp only [softInner_apply, weightedDiagOp_apply, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [weightedDiagOp_inner_term, weightedDiagOp_inner_term]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (huv a i) (weightedSoftWeight_pos a i).le) (sq_nonneg _)

private lemma softSmulId_eq_weightedDiagOp (C : Fin 2 → ℝ) :
    (SoftCLM.softSmulId (RCLike.ofReal ∘ C) :
      SoftCLM ℂ WeightedSoftHilbert WeightedSoftHilbert (Fin 2)) =
        weightedDiagOp (fun a _ ↦ C a) := by ext x a i; simp [SoftCLM.softSmulId_apply]

/-- Lower Loewner bound for `weightedDiagOp w` by a soft scalar multiple of the identity. -/
lemma softOpLe_weightedDiagOp_of_le {w : Fin 2 → Fin 2 → ℝ} {C : Fin 2 → ℝ}
    (hC : ∀ a i, C a ≤ w a i) :
    SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ C)) (weightedDiagOp w) := by
  rw [softSmulId_eq_weightedDiagOp, softOpLe_iff_re_softInner_le
    (isSoftSelfAdjoint_weightedDiagOp _) (isSoftSelfAdjoint_weightedDiagOp w)]
  exact re_softInner_weightedDiagOp_le _ w hC

/-- Upper Loewner bound for `weightedDiagOp w` by a soft scalar multiple of the identity. -/
lemma weightedDiagOp_le_of_le {w : Fin 2 → Fin 2 → ℝ} {D : Fin 2 → ℝ}
    (hD : ∀ a i, w a i ≤ D a) :
    SoftOpLe (weightedDiagOp w) (SoftCLM.softSmulId (RCLike.ofReal ∘ D)) := by
  rw [softSmulId_eq_weightedDiagOp, softOpLe_iff_re_softInner_le
    (isSoftSelfAdjoint_weightedDiagOp w) (isSoftSelfAdjoint_weightedDiagOp _)]
  exact re_softInner_weightedDiagOp_le w _ hD

/-- Parameter-dependent eigenvalues `![2, 5]` at `a = 0` and `![3, 4]` at `a = 1`. -/
def weightedTestEig (a : Fin 2) : Fin 2 → ℝ := if a = 0 then ![2, 5] else ![3, 4]

@[simp] lemma weightedTestEig_zero : weightedTestEig 0 = ![2, 5] := by simp [weightedTestEig]

@[simp] lemma weightedTestEig_one : weightedTestEig 1 = ![3, 4] := by simp [weightedTestEig]

/-- Self-adjoint, positive, invertible operator on `WeightedSoftHilbert` with distinct fiber
eigenvalues `![2, 5]` at parameter `0` and `![3, 4]` at parameter `1`. -/
def weightedTestOp : SoftCLM ℂ WeightedSoftHilbert WeightedSoftHilbert (Fin 2) :=
  weightedDiagOp weightedTestEig

/-- Soft operator norm of `weightedTestOp` at parameter `0` is `5`. -/
theorem softOpNorm_weightedTestOp_zero : softOpNorm weightedTestOp 0 = 5 := by
  rw [weightedTestOp, softOpNorm_weightedDiagOp, weightedTestEig_zero]; norm_num

/-- Soft operator norm of `weightedTestOp` at parameter `1` is `4`. -/
theorem softOpNorm_weightedTestOp_one : softOpNorm weightedTestOp 1 = 4 := by
  rw [weightedTestOp, softOpNorm_weightedDiagOp, weightedTestEig_one]; norm_num

/-- `weightedTestOp` is soft positive. -/
theorem isSoftPositive_weightedTestOp : IsSoftPositive weightedTestOp :=
  isSoftPositive_weightedDiagOp fun a i ↦ by
    fin_cases a <;> fin_cases i <;> norm_num [weightedTestEig_zero, weightedTestEig_one]

/-- `weightedTestOp` satisfies the non-vacuous strict soft positivity condition
`0 <̃₀ weightedTestOp`. -/
theorem softOpLtNeZero_zero_weightedTestOp :
    SoftOpLtNeZero (0 : SoftCLM ℂ WeightedSoftHilbert WeightedSoftHilbert (Fin 2))
      weightedTestOp := by
  refine ⟨by rw [sub_zero]; exact isSoftPositive_weightedTestOp.isSoftSelfAdjoint, fun x hx a ↦ ?_⟩
  simp only [SoftCLM.zero_apply, softInner_apply, weightedTestOp, weightedDiagOp_apply, map_sum]
  have hxne : ∃ i : Fin 2, (x a).val.ofLp i ≠ 0 := by
    by_contra h; push Not at h; exact hx a (WeightedSoftHilbert.ext (PiLp.ext h))
  obtain ⟨i₀, hi₀⟩ := hxne
  have hwig : ∀ i : Fin 2, 0 < weightedTestEig a i := fun i ↦ by
    fin_cases a <;> fin_cases i <;> norm_num [weightedTestEig_zero, weightedTestEig_one]
  have hpos : 0 < RCLike.re (((weightedSoftWeight a i₀ : ℝ) : ℂ) *
      ⟪(x a).val.ofLp i₀, (weightedTestEig a i₀ : ℂ) * (x a).val.ofLp i₀⟫_ℂ) := by
    rw [weightedDiagOp_inner_term]
    exact mul_pos (mul_pos (weightedSoftWeight_pos a i₀) (hwig i₀))
      (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
  have hterm : ∀ i : Fin 2, 0 ≤ RCLike.re (((weightedSoftWeight a i : ℝ) : ℂ) *
      ⟪(x a).val.ofLp i, (weightedTestEig a i : ℂ) * (x a).val.ofLp i⟫_ℂ) := fun i ↦ by
    rw [weightedDiagOp_inner_term]
    exact mul_nonneg (mul_nonneg (weightedSoftWeight_pos a i).le (hwig i).le) (sq_nonneg _)
  simpa using Finset.sum_pos' (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- The vacuous naive strict inequality `0 <̃ weightedTestOp` fails
(`SoftOpLt` tests at `x = 0`). -/
theorem not_softOpLt_zero_weightedTestOp :
    ¬ SoftOpLt (0 : SoftCLM ℂ WeightedSoftHilbert WeightedSoftHilbert (Fin 2)) weightedTestOp :=
  not_softOpLt _ _

/-- Invertibility, soft Loewner inverse bounds, explicit inverse formula, and distinct fiber
inverse norms for `weightedTestOp`. -/
theorem softOpLe_ringInverse_weightedTestOp :
    IsUnit weightedTestOp ∧
      SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ (![5, 4] : Fin 2 → ℝ)⁻¹))
        (Ring.inverse weightedTestOp) ∧
      SoftOpLe (Ring.inverse weightedTestOp)
        (SoftCLM.softSmulId (RCLike.ofReal ∘ (![2, 3] : Fin 2 → ℝ)⁻¹)) ∧
      Ring.inverse weightedTestOp = weightedDiagOp (fun a i ↦ (weightedTestEig a i)⁻¹) ∧
      softOpNorm (Ring.inverse weightedTestOp) 0 = 2⁻¹ ∧
      softOpNorm (Ring.inverse weightedTestOp) 1 = 3⁻¹ := by
  have hC : ∀ a : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) a := by intro a; fin_cases a <;> norm_num
  have hCD : ∀ a : Fin 2, (![2, 3] : Fin 2 → ℝ) a ≤ (![5, 4] : Fin 2 → ℝ) a := by
    intro a; fin_cases a <;> norm_num
  have hlow := softOpLe_weightedDiagOp_of_le (w := weightedTestEig) (C := ![2, 3]) fun a i ↦ by
    fin_cases a <;> fin_cases i <;> norm_num [weightedTestEig_zero, weightedTestEig_one]
  have hupp := weightedDiagOp_le_of_le (w := weightedTestEig) (D := ![5, 4]) fun a i ↦ by
    fin_cases a <;> fin_cases i <;> norm_num [weightedTestEig_zero, weightedTestEig_one]
  obtain ⟨hunit, hinv_low, hinv_upp⟩ := softOpLe_ringInverse_of_bounds hC hCD hlow hupp
  have hunit' : IsUnit weightedTestOp := hunit
  have hinv_eq :
      Ring.inverse weightedTestOp = weightedDiagOp (fun a i ↦ (weightedTestEig a i)⁻¹) := by
    refine hunit'.mul_right_cancel ?_; rw [Ring.inverse_mul_cancel _ hunit']; ext x a i
    have hne : (weightedTestEig a i : ℂ) ≠ 0 := by
      fin_cases a <;> fin_cases i <;> norm_num [weightedTestEig_zero, weightedTestEig_one]
    change (x a).val.ofLp i =
      (((weightedTestEig a i)⁻¹ : ℝ) : ℂ) * ((weightedTestEig a i : ℂ) * (x a).val.ofLp i)
    rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hn0 : softOpNorm (Ring.inverse weightedTestOp) 0 = 2⁻¹ := by
    rw [hinv_eq, softOpNorm_weightedDiagOp, weightedTestEig_zero]; norm_num
  have hn1 : softOpNorm (Ring.inverse weightedTestOp) 1 = 3⁻¹ := by
    rw [hinv_eq, softOpNorm_weightedDiagOp, weightedTestEig_one]; norm_num
  exact ⟨hunit', hinv_low, hinv_upp, hinv_eq, hn0, hn1⟩

end WeightedSoftHilbert

end PaperLib.InnerProductSpace
