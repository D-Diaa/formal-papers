module

public import PaperLib.Algebra.Star.FormLocalization
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.BimoduleConnection
public import Mathlib.Basic.Complex.Basic

/-!
# Conjugate Bimodules, Star Objects, and the Bar Functor on Bimodule Connections

Over a commutative star ring `k` and a star `k`-algebra `A`, this module develops the bar functor
`E ↦ ConjugateBimodule E` on `A`-bimodules, star objects (`BimoduleStarObj`), star first-order
differential calculi (`IsStarDifferentialCalculus`), right connections (`RightConnection`), the
conjugate right connection (`BimoduleConnection.conjugateRightConnection`), and the bar functor on
bimodule connections with invertible braiding (`BimoduleConnection.conjugate`), together with
functoriality, monoidal coherence, double-bar compatibility, and `[Nontrivial]` witnesses.

## Main declarations

- `TauCeti.ConjugateBimodule`, `TauCeti.BimoduleLinearMap.conjugate`
- `TauCeti.conjugateTensorEquiv`, `TauCeti.conjugateTensorHom`,
  `TauCeti.doubleConjugateEquiv`, `TauCeti.doubleConjugateHom`
- `TauCeti.BimoduleStarObj`, `TauCeti.BimoduleStarObj.self`, `TauCeti.IsStarDifferentialCalculus`
- `TauCeti.IsRightConnection`, `TauCeti.RightConnection`,
  `TauCeti.BimoduleConnection.conjugateRightConnection`,
  `TauCeti.BimoduleConnection.conjugateRightBraiding`
- `TauCeti.IsConnectionHom`, `TauCeti.BimoduleConnection.conjugate`,
  `TauCeti.IsConnectionHom.conjugate`, `TauCeti.isConnectionHom_conjugateTensor`,
  `TauCeti.isConnectionHom_doubleConjugate`
- `TauCeti.isStarDifferentialCalculus_polynomialDerivative`,
  `TauCeti.not_isStarDifferentialCalculus_negSelf_polynomialDerivative`
-/

public section
namespace TauCeti
open MulOpposite BalancedTensorProduct
universe u v w w'

/-! ### Conjugate bimodules and functoriality -/

/-- The conjugate (bar) bimodule `Ē` of an `A`-bimodule `E`, carrying the conjugate scalar actions
`r • of e = of (star r • e)`, `a • of e = of (op (star a) • e)`, and
`op a • of e = of (star a • e)`. -/
structure ConjugateBimodule (E : Type w) where
  /-- Wrap an element `e : E` as `ē : ConjugateBimodule E`. -/
  of ::
  /-- Extract the underlying element of `E` from `ConjugateBimodule E`. -/
  unbar : E

namespace ConjugateBimodule

section AddCommGroup
variable {E : Type w}

/-- Two elements of `ConjugateBimodule E` are equal when their underlying elements agree. -/
@[ext] theorem ext {x y : ConjugateBimodule E} (h : x.unbar = y.unbar) : x = y := by
  cases x; cases y; cases h; rfl

@[simp] theorem of_unbar (x : ConjugateBimodule E) : of x.unbar = x := by rfl
@[simp] theorem unbar_of (e : E) : (of e).unbar = e := by rfl

section ZeroAdd
variable [AddCommGroup E]

/-- Zero element of `ConjugateBimodule E`. -/
instance instZero : Zero (ConjugateBimodule E) := ⟨of 0⟩
/-- Addition on `ConjugateBimodule E`. -/
instance instAdd : Add (ConjugateBimodule E) := ⟨fun x y ↦ of (x.unbar + y.unbar)⟩
/-- Negation on `ConjugateBimodule E`. -/
instance instNeg : Neg (ConjugateBimodule E) := ⟨fun x ↦ of (-x.unbar)⟩
/-- Subtraction on `ConjugateBimodule E`. -/
instance instSub : Sub (ConjugateBimodule E) := ⟨fun x y ↦ of (x.unbar - y.unbar)⟩

@[simp, grind =] theorem unbar_zero : (0 : ConjugateBimodule E).unbar = 0 := by rfl
@[simp, grind =] theorem of_zero : of (0 : E) = 0 := by rfl
@[simp, grind =] theorem unbar_add (x y : ConjugateBimodule E) :
    (x + y).unbar = x.unbar + y.unbar := by rfl
@[simp, grind =] theorem of_add (e₁ e₂ : E) : of (e₁ + e₂) = of e₁ + of e₂ := by rfl
@[simp, grind =] theorem unbar_neg (x : ConjugateBimodule E) : (-x).unbar = -x.unbar := by rfl
@[simp, grind =] theorem of_neg (e : E) : of (-e) = -of e := by rfl
@[simp, grind =] theorem unbar_sub (x y : ConjugateBimodule E) :
    (x - y).unbar = x.unbar - y.unbar := by rfl
@[simp, grind =] theorem of_sub (e₁ e₂ : E) : of (e₁ - e₂) = of e₁ - of e₂ := by rfl

/-- Additive commutative group structure on `ConjugateBimodule E` inherited from `E`. -/
instance instAddCommGroup : AddCommGroup (ConjugateBimodule E) where
  add_assoc x y z := ext (add_assoc x.unbar y.unbar z.unbar)
  zero_add x := ext (zero_add x.unbar)
  add_zero x := ext (add_zero x.unbar)
  add_comm x y := ext (add_comm x.unbar y.unbar)
  neg_add_cancel x := ext (neg_add_cancel x.unbar)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.unbar y.unbar)
  nsmul n x := of (n • x.unbar)
  nsmul_zero x := ext (zero_nsmul x.unbar)
  nsmul_succ n x := ext (succ_nsmul x.unbar n)
  zsmul z x := of (z • x.unbar)
  zsmul_zero' x := ext (zero_zsmul x.unbar)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.unbar)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.unbar)

/-- The additive equivalence `E ≃+ ConjugateBimodule E` sending `e ↦ of e`. -/
def ofAddEquiv : E ≃+ ConjugateBimodule E :=
  ⟨⟨of, unbar, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem ofAddEquiv_apply (e : E) : ofAddEquiv e = of e := by rfl
@[simp, grind =] theorem ofAddEquiv_symm_apply (x : ConjugateBimodule E) :
    ofAddEquiv.symm x = x.unbar := by rfl

end ZeroAdd
end AddCommGroup

section Actions
variable {k : Type u} {A : Type v} {E : Type w}
  [CommRing k] [StarRing k] [Ring A] [StarRing A] [AddCommGroup E]

/-- Conjugate scalar multiplication of `k` on `ConjugateBimodule E`. -/
instance instSMulBase [Module k E] : SMul k (ConjugateBimodule E) :=
  ⟨fun r x ↦ of (star r • x.unbar)⟩
@[simp, grind =] theorem unbar_smul_base [Module k E] (r : k) (x : ConjugateBimodule E) :
    (r • x).unbar = star r • x.unbar := by rfl
@[simp, grind =] theorem smul_of_base [Module k E] (r : k) (e : E) :
    r • of e = of (star r • e) := by rfl

/-- Conjugate `k`-module structure on `ConjugateBimodule E`: `r • of e = of (star r • e)`. -/
instance instModuleBase [Module k E] : Module k (ConjugateBimodule E) where
  one_smul _ := ext (by simp)
  mul_smul _ _ _ := ext (by simp [mul_smul])
  smul_zero _ := ext (by simp)
  smul_add _ _ _ := ext (by simp [smul_add])
  add_smul _ _ _ := ext (by simp [add_smul])
  zero_smul _ := ext (by simp)

/-- Left `A`-scalar multiplication on `ConjugateBimodule E`: `a • of e = of (op (star a) • e)`. -/
instance instSMulLeft [Module Aᵐᵒᵖ E] : SMul A (ConjugateBimodule E) :=
  ⟨fun a x ↦ of (op (star a) • x.unbar)⟩
@[simp, grind =] theorem unbar_smul_left [Module Aᵐᵒᵖ E] (a : A) (x : ConjugateBimodule E) :
    (a • x).unbar = op (star a) • x.unbar := by rfl
@[simp, grind =] theorem smul_of_left [Module Aᵐᵒᵖ E] (a : A) (e : E) :
    a • of e = of (op (star a) • e) := by rfl

/-- Left `A`-module structure on `ConjugateBimodule E`: `a • of e = of (op (star a) • e)`. -/
instance instModuleLeft [Module Aᵐᵒᵖ E] : Module A (ConjugateBimodule E) where
  one_smul _ := ext (by simp)
  mul_smul _ _ _ := ext (by simp [op_mul, mul_smul])
  smul_zero _ := ext (by simp)
  smul_add _ _ _ := ext (by simp [smul_add])
  add_smul _ _ _ := ext (by simp [op_add, add_smul])
  zero_smul _ := ext (by simp)

/-- Right `A`-scalar multiplication on `ConjugateBimodule E`: `op a • of e = of (star a • e)`. -/
instance instSMulRight [Module A E] : SMul Aᵐᵒᵖ (ConjugateBimodule E) :=
  ⟨fun a x ↦ of (star a.unop • x.unbar)⟩
@[simp, grind =] theorem unbar_smul_right [Module A E] (a : A) (x : ConjugateBimodule E) :
    (op a • x).unbar = star a • x.unbar := by rfl
@[simp, grind =] theorem smul_of_right [Module A E] (a : A) (e : E) :
    op a • of e = of (star a • e) := by rfl

/-- Right `A`-module structure on `ConjugateBimodule E`: `op a • of e = of (star a • e)`. -/
instance instModuleRight [Module A E] : Module Aᵐᵒᵖ (ConjugateBimodule E) where
  one_smul x := ext (by change star (1 : A) • x.unbar = x.unbar; simp)
  mul_smul a b x := ext (by
    change star (a * b).unop • x.unbar = star a.unop • (star b.unop • x.unbar)
    rw [unop_mul, star_mul, mul_smul])
  smul_zero a := ext (smul_zero (star a.unop))
  smul_add a x y := ext (smul_add (star a.unop) x.unbar y.unbar)
  add_smul a b x := ext (by
    change star (a + b).unop • x.unbar = star a.unop • x.unbar + star b.unop • x.unbar
    rw [unop_add, star_add, add_smul])
  zero_smul x := ext (by change star (0 : A) • x.unbar = 0; simp)

/-- Left `A`-action and `k`-action commute on `ConjugateBimodule E`. -/
instance instSMulCommClassLeftBase [Module k E] [Module Aᵐᵒᵖ E] [SMulCommClass Aᵐᵒᵖ k E] :
    SMulCommClass A k (ConjugateBimodule E) :=
  ⟨fun a r x ↦ ext (smul_comm (op (star a)) (star r) x.unbar)⟩
/-- Right `A`-action and `k`-action commute on `ConjugateBimodule E`. -/
instance instSMulCommClassRightBase [Module k E] [Module A E] [SMulCommClass A k E] :
    SMulCommClass Aᵐᵒᵖ k (ConjugateBimodule E) :=
  ⟨fun a r x ↦ ext (smul_comm (star a.unop) (star r) x.unbar)⟩
/-- Left and right `A`-actions commute on `ConjugateBimodule E`. -/
instance instSMulCommClassLeftRight [Module A E] [Module Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] :
    SMulCommClass A Aᵐᵒᵖ (ConjugateBimodule E) :=
  ⟨fun a b x ↦ ext (smul_comm (star b.unop) (op (star a)) x.unbar).symm⟩

section ScalarTower
variable [Algebra k A] [StarModule k A]

/-- Scalar tower `IsScalarTower k A (ConjugateBimodule E)` from `IsScalarTower k Aᵐᵒᵖ E`. -/
instance instIsScalarTowerLeft [Module k E] [Module Aᵐᵒᵖ E] [IsScalarTower k Aᵐᵒᵖ E] :
    IsScalarTower k A (ConjugateBimodule E) :=
  ⟨fun r a x ↦ ext <| by
    change op (star (r • a)) • x.unbar = star r • (op (star a) • x.unbar)
    rw [star_smul, Algebra.smul_def, Algebra.commutes, op_mul, mul_smul,
      ← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul]⟩

/-- Scalar tower `IsScalarTower k Aᵐᵒᵖ (ConjugateBimodule E)` from `IsScalarTower k A E`. -/
instance instIsScalarTowerRight [Module k E] [Module A E] [IsScalarTower k A E] :
    IsScalarTower k Aᵐᵒᵖ (ConjugateBimodule E) :=
  ⟨fun r a x ↦ ext <| by
    change star (r • a).unop • x.unbar = star r • (star a.unop • x.unbar)
    rw [show (r • a).unop = r • a.unop from rfl, star_smul, smul_assoc]⟩

end ScalarTower
end Actions
end ConjugateBimodule

private def conjLinearMap {k : Type u} {E F : Type*} [CommRing k] [StarRing k]
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F] (f : E →ₗ[k] F) :
    ConjugateBimodule E →ₗ[k] ConjugateBimodule F where
  toFun x := .of (f x.unbar)
  map_add' x y := ConjugateBimodule.ext (map_add f x.unbar y.unbar)
  map_smul' r x := ConjugateBimodule.ext (map_smul f (star r) x.unbar)

/-! ### Functoriality on bimodule linear maps -/

namespace BimoduleLinearMap
section Conjugate
variable {k : Type u} {A : Type v} {E : Type w} {F : Type w'}
  [CommRing k] [StarRing k] [Ring A] [StarRing A] [AddCommGroup E] [AddCommGroup F]
  [Module k E] [Module k F] [Module A E] [Module A F] [Module Aᵐᵒᵖ E] [Module Aᵐᵒᵖ F]

/-- Functorial action of the bar functor on `A`-bimodule maps: `f̄ (of e) = of (f e)`. -/
def conjugate (f : BimoduleLinearMap k A E F) :
    BimoduleLinearMap k A (ConjugateBimodule E) (ConjugateBimodule F) where
  toLinearMap := conjLinearMap f.toLinearMap
  map_smul_left' a x := ConjugateBimodule.ext (f.map_smul_right (star a) x.unbar)
  map_smul_right' a x := ConjugateBimodule.ext (f.map_smul_left (star a) x.unbar)

theorem conjugate_def (f : BimoduleLinearMap k A E F) (x : ConjugateBimodule E) :
    f.conjugate x = .of (f x.unbar) := by rfl
@[simp, grind =] theorem conjugate_apply (f : BimoduleLinearMap k A E F) (e : E) :
    f.conjugate (.of e) = .of (f e) := by rfl
@[simp] theorem unbar_conjugate_apply (f : BimoduleLinearMap k A E F)
    (x : ConjugateBimodule E) : (f.conjugate x).unbar = f x.unbar := by rfl
@[simp, grind =] theorem conjugate_id :
    (BimoduleLinearMap.id : BimoduleLinearMap k A E E).conjugate = BimoduleLinearMap.id := by
  ext x; simp
@[simp, grind =] theorem conjugate_comp {G : Type*} [AddCommGroup G] [Module k G] [Module A G]
    [Module Aᵐᵒᵖ G] (g : BimoduleLinearMap k A F G) (f : BimoduleLinearMap k A E F) :
    (g.comp f).conjugate = g.conjugate.comp f.conjugate := by ext x; simp

end Conjugate
end BimoduleLinearMap

private theorem balanced_eq_of_tmul {k : Type u} {A : Type v} {M N α : Type*}
    [CommRing k] [Semiring A] [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] [AddCommMonoid α]
    (f g : BalancedTensorProduct k A M N → α)
    (hf : ∀ u v, f (u + v) = f u + f v) (hg : ∀ u v, g (u + v) = g u + g v)
    (ht : ∀ m n, f (tmul k A m n) = g (tmul k A m n)) (z) : f z = g z := by
  induction z using induction_on with
  | ht m n => exact ht m n
  | ha u v hu hv => rw [hf, hg, hu, hv]

private theorem toLinearMap_map_smul_right_op {k : Type u} {A : Type v} {E F : Type*}
    [CommRing k] [Semiring A] [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
    [AddCommGroup F] [Module k F] [Module A F] [Module Aᵐᵒᵖ F]
    (f : BimoduleLinearMap k A E F) (b : Aᵐᵒᵖ) (x : E) :
    f.toLinearMap (b • x) = b • f.toLinearMap x := by
  change f (b • x) = b • f x; simpa only [op_unop] using f.map_smul_right b.unop x

/-! ### Tensor reversal and double-bar isomorphisms -/

section MonoidalBar
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

section TensorEquiv
variable {k : Type u} {A : Type v} {E : Type w} {F : Type w'}
  [CommRing k] [StarRing k] [Ring A] [StarRing A]
  [AddCommGroup E] [Module k E] [Module Aᵐᵒᵖ E] [AddCommGroup F] [Module k F] [Module A F]

private def conjugateTensorFwdAux :
    E →ₗ[k] F →ₗ[k] ConjugateBimodule (BalancedTensorProduct k A (ConjugateBimodule F)
      (ConjugateBimodule E)) where
  toFun e :=
    { toFun := fun f ↦ .of (tmul k A (ConjugateBimodule.of f) (ConjugateBimodule.of e))
      map_add' := fun _ _ ↦ ConjugateBimodule.ext (add_tmul k A _ _ _)
      map_smul' := fun r f ↦ ConjugateBimodule.ext <| by
        change tmul k A (ConjugateBimodule.of (r • f)) _ = star r • tmul k A _ _
        rw [show ConjugateBimodule.of (r • f) = star r • .of f by simp, smul_tmul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ ConjugateBimodule.ext (tmul_add k A _ _ _)
  map_smul' r e := LinearMap.ext fun f ↦ ConjugateBimodule.ext <| by
    change tmul k A _ (ConjugateBimodule.of (r • e)) = star r • tmul k A _ _
    rw [show ConjugateBimodule.of (r • e) = star r • .of e by simp, tmul_smul]

private theorem conjugateTensorFwdAux_balanced (a : A) (e : E) (f : F) :
    conjugateTensorFwdAux (k := k) (A := A) (op a • e) f =
      conjugateTensorFwdAux (k := k) (A := A) e (a • f) :=
  ConjugateBimodule.ext <| by
    change tmul k A (ConjugateBimodule.of f) (ConjugateBimodule.of (op a • e)) =
      tmul k A (ConjugateBimodule.of (a • f)) (ConjugateBimodule.of e)
    rw [show ConjugateBimodule.of (op a • e) = star a • .of e by simp,
      show ConjugateBimodule.of (a • f) = op (star a) • .of f by
        rw [ConjugateBimodule.smul_of_right, star_star]]
    exact (balance k A (star a) (ConjugateBimodule.of f) (ConjugateBimodule.of e)).symm

private def conjugateTensorFwd :
    ConjugateBimodule (BalancedTensorProduct k A E F) →ₗ[k]
      BalancedTensorProduct k A (ConjugateBimodule F) (ConjugateBimodule E) where
  toFun x := (lift (conjugateTensorFwdAux (k := k) (A := A) (E := E) (F := F))
    conjugateTensorFwdAux_balanced x.unbar).unbar
  map_add' x y := congrArg ConjugateBimodule.unbar (map_add _ x.unbar y.unbar)
  map_smul' r x := by
    change (lift (conjugateTensorFwdAux (k := k) (A := A) (E := E) (F := F))
      conjugateTensorFwdAux_balanced (star r • x.unbar)).unbar = _
    rw [map_smul, ConjugateBimodule.unbar_smul_base, star_star, RingHom.id_apply]

private theorem conjugateTensorFwd_of_tmul (e : E) (f : F) :
    conjugateTensorFwd (.of (tmul k A e f)) =
      tmul k A (ConjugateBimodule.of f) (ConjugateBimodule.of e) := by
  change (lift (conjugateTensorFwdAux (k := k) (A := A) (E := E) (F := F))
    conjugateTensorFwdAux_balanced (tmul k A e f)).unbar = _
  rw [lift_tmul]; rfl

private def conjugateTensorBwd :
    BalancedTensorProduct k A (ConjugateBimodule F) (ConjugateBimodule E) →ₗ[k]
      ConjugateBimodule (BalancedTensorProduct k A E F) :=
  lift
    { toFun := fun f : ConjugateBimodule F ↦
        { toFun := fun e : ConjugateBimodule E ↦ .of (tmul k A e.unbar f.unbar)
          map_add' := fun e₁ e₂ ↦ ConjugateBimodule.ext (add_tmul k A e₁.unbar e₂.unbar f.unbar)
          map_smul' := fun r e ↦ ConjugateBimodule.ext (smul_tmul k A (star r) e.unbar f.unbar) }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun e ↦
        ConjugateBimodule.ext (tmul_add k A e.unbar f₁.unbar f₂.unbar)
      map_smul' := fun r f ↦ LinearMap.ext fun e ↦
        ConjugateBimodule.ext (tmul_smul k A (star r) e.unbar f.unbar) }
    fun a f e ↦ ConjugateBimodule.ext (balance k A (star a) e.unbar f.unbar).symm

private theorem conjugateTensorBwd_tmul (f : ConjugateBimodule F) (e : ConjugateBimodule E) :
    conjugateTensorBwd (tmul k A f e) = .of (tmul k A e.unbar f.unbar) := by
  rw [conjugateTensorBwd, lift_tmul]; rfl

/-- The bar tensor-reversal `k`-linear equivalence
`Υ_{E,F} : ConjugateBimodule (E ⊗_A F) ≃ₗ[k] ConjugateBimodule F ⊗_A ConjugateBimodule E`
sending `of (e ⊗_A f) ↦ of f ⊗_A of e`. -/
def conjugateTensorEquiv :
    ConjugateBimodule (BalancedTensorProduct k A E F) ≃ₗ[k]
      BalancedTensorProduct k A (ConjugateBimodule F) (ConjugateBimodule E) :=
  LinearEquiv.ofLinearMap conjugateTensorFwd conjugateTensorBwd
    (hom_ext fun ⟨f⟩ ⟨e⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, conjugateTensorBwd_tmul,
        conjugateTensorFwd_of_tmul])
    (LinearMap.ext fun ⟨z⟩ ↦ balanced_eq_of_tmul
      (fun u ↦ (conjugateTensorBwd ∘ₗ conjugateTensorFwd) (.of u)) (fun u ↦ LinearMap.id (.of u))
      (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp) (fun _ _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, conjugateTensorFwd_of_tmul,
          conjugateTensorBwd_tmul]) z)

@[simp, grind =] theorem conjugateTensorEquiv_of_tmul (e : E) (f : F) :
    conjugateTensorEquiv (.of (tmul k A e f)) =
      tmul k A (ConjugateBimodule.of f) (ConjugateBimodule.of e) :=
  conjugateTensorFwd_of_tmul e f
@[simp, grind =] theorem conjugateTensorEquiv_symm_tmul (f : ConjugateBimodule F)
    (e : ConjugateBimodule E) :
    conjugateTensorEquiv.symm (tmul k A f e) = .of (tmul k A e.unbar f.unbar) :=
  conjugateTensorBwd_tmul f e

/-- Left `A`-linearity of `conjugateTensorEquiv` when `F` is an `A`-bimodule. -/
theorem conjugateTensorEquiv_smul_left [Module Aᵐᵒᵖ F] [SMulCommClass Aᵐᵒᵖ k F]
    [SMulCommClass A Aᵐᵒᵖ F] (a : A) (x : ConjugateBimodule (BalancedTensorProduct k A E F)) :
    conjugateTensorEquiv (a • x) = a • conjugateTensorEquiv x :=
  balanced_eq_of_tmul (fun u ↦ conjugateTensorEquiv (a • .of u))
    (fun u ↦ a • conjugateTensorEquiv (.of u))
    (fun _ _ ↦ by simp [smul_add, map_add]) (fun _ _ ↦ by simp [smul_add, map_add])
    (fun _ _ ↦ by simp [smul_tmul_right, smul_tmul_left]) x.unbar
/-- Right `A`-linearity of `conjugateTensorEquiv` when `E` is an `A`-bimodule. -/
theorem conjugateTensorEquiv_smul_right [Module A E] [SMulCommClass A k E]
    [SMulCommClass A Aᵐᵒᵖ E] (a : A) (x : ConjugateBimodule (BalancedTensorProduct k A E F)) :
    conjugateTensorEquiv (op a • x) = op a • conjugateTensorEquiv x :=
  balanced_eq_of_tmul (fun u ↦ conjugateTensorEquiv (op a • .of u))
    (fun u ↦ op a • conjugateTensorEquiv (.of u))
    (fun _ _ ↦ by simp [smul_add, map_add]) (fun _ _ ↦ by simp [smul_add, map_add])
    (fun _ _ ↦ by simp [smul_tmul_left, smul_tmul_right]) x.unbar
/-- Left `A`-linearity of `conjugateTensorEquiv.symm` when `F` is an `A`-bimodule. -/
theorem conjugateTensorEquiv_symm_smul_left [Module Aᵐᵒᵖ F] [SMulCommClass Aᵐᵒᵖ k F]
    [SMulCommClass A Aᵐᵒᵖ F] (a : A)
    (y : BalancedTensorProduct k A (ConjugateBimodule F) (ConjugateBimodule E)) :
    conjugateTensorEquiv.symm (a • y) = a • conjugateTensorEquiv.symm y :=
  conjugateTensorEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, conjugateTensorEquiv_smul_left, LinearEquiv.apply_symm_apply]
/-- Right `A`-linearity of `conjugateTensorEquiv.symm` when `E` is an `A`-bimodule. -/
theorem conjugateTensorEquiv_symm_smul_right [Module A E] [SMulCommClass A k E]
    [SMulCommClass A Aᵐᵒᵖ E] (a : A)
    (y : BalancedTensorProduct k A (ConjugateBimodule F) (ConjugateBimodule E)) :
    conjugateTensorEquiv.symm (op a • y) = op a • conjugateTensorEquiv.symm y :=
  conjugateTensorEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, conjugateTensorEquiv_smul_right, LinearEquiv.apply_symm_apply]

/-- The bar tensor-reversal isomorphism `Υ_{E,F}` bundled as a `BimoduleLinearMap`. -/
def conjugateTensorHom [Module A E] [SMulCommClass A k E] [SMulCommClass A Aᵐᵒᵖ E]
    [Module Aᵐᵒᵖ F] [SMulCommClass Aᵐᵒᵖ k F] [SMulCommClass A Aᵐᵒᵖ F] :
    BimoduleLinearMap k A (ConjugateBimodule (BalancedTensorProduct k A E F))
      (BalancedTensorProduct k A (ConjugateBimodule F) (ConjugateBimodule E)) where
  toLinearMap := conjugateTensorEquiv.toLinearMap
  map_smul_left' := conjugateTensorEquiv_smul_left
  map_smul_right' := conjugateTensorEquiv_smul_right
@[simp, grind =] theorem conjugateTensorHom_apply [Module A E] [SMulCommClass A k E]
    [SMulCommClass A Aᵐᵒᵖ E] [Module Aᵐᵒᵖ F] [SMulCommClass Aᵐᵒᵖ k F] [SMulCommClass A Aᵐᵒᵖ F]
    (x : ConjugateBimodule (BalancedTensorProduct k A E F)) :
    conjugateTensorHom x = conjugateTensorEquiv x := by rfl

/-- Naturality of `conjugateTensorEquiv` with respect to `BalancedTensorProduct.map` on bimodule
morphisms. -/
theorem conjugateTensorEquiv_naturality {E' F' : Type*}
    [AddCommGroup E'] [Module k E'] [Module A E'] [Module Aᵐᵒᵖ E']
    [AddCommGroup F'] [Module k F'] [Module A F'] [Module Aᵐᵒᵖ F'] [Module A E] [Module Aᵐᵒᵖ F]
    (f : BimoduleLinearMap k A E E') (g : BimoduleLinearMap k A F F')
    (z : BalancedTensorProduct k A E F) :
    conjugateTensorEquiv (.of (map f.toLinearMap g.toLinearMap
      (fun a e ↦ f.map_smul_right a e) (fun a y ↦ g.map_smul_left a y) z)) =
      map g.conjugate.toLinearMap f.conjugate.toLinearMap
        (fun a y ↦ g.conjugate.map_smul_right a y)
        (fun a e ↦ f.conjugate.map_smul_left a e) (conjugateTensorEquiv (.of z)) :=
  balanced_eq_of_tmul
    (fun u ↦ conjugateTensorEquiv (.of (map f.toLinearMap g.toLinearMap _ _ u)))
    (fun u ↦ map g.conjugate.toLinearMap f.conjugate.toLinearMap _ _ (conjugateTensorEquiv (.of u)))
    (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp) z

end TensorEquiv

section TripleCoherence
variable {k : Type u} {A : Type v} {F E G : Type*}
  [CommRing k] [StarRing k] [Ring A] [StarRing A]

/-- First triple-tensor coherence for `Υ`: reversing `(F ⊗_A E) ⊗_A G` then reversing `F ⊗_A E` in
the second factor agrees up to `assoc` with reassociating first and reversing `F ⊗_A (E ⊗_A G)`. -/
theorem conjugateTensorEquiv_triple_first
    [AddCommGroup F] [Module k F] [Module Aᵐᵒᵖ F]
    [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
    [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]
    [AddCommGroup G] [Module k G] [Module A G]
    (z : BalancedTensorProduct k A (BalancedTensorProduct k A F E) G) :
    map (conjugateTensorEquiv (E := E) (F := G)).symm.toLinearMap
      (LinearMap.id : ConjugateBimodule F →ₗ[k] ConjugateBimodule F)
      (fun a x ↦ conjugateTensorEquiv_symm_smul_right a x) (fun _ _ ↦ rfl)
      (assoc.symm (map (LinearMap.id : ConjugateBimodule G →ₗ[k] ConjugateBimodule G)
        (conjugateTensorEquiv (E := F) (F := E)).toLinearMap
        (fun _ _ ↦ rfl) (fun a x ↦ conjugateTensorEquiv_smul_left a x)
        (conjugateTensorEquiv (.of z)))) =
      conjugateTensorEquiv (.of (assoc z)) := by
  let lhs (u : BalancedTensorProduct k A (BalancedTensorProduct k A F E) G) :=
    map (conjugateTensorEquiv (E := E) (F := G)).symm.toLinearMap LinearMap.id
      (fun a x ↦ conjugateTensorEquiv_symm_smul_right a x) (fun _ _ ↦ rfl)
      (assoc.symm (map LinearMap.id (conjugateTensorEquiv (E := F) (F := E)).toLinearMap
        (fun _ _ ↦ rfl) (fun a x ↦ conjugateTensorEquiv_smul_left a x)
        (conjugateTensorEquiv (.of u))))
  exact balanced_eq_of_tmul lhs (fun u ↦ conjugateTensorEquiv (.of (assoc u)))
    (fun _ _ ↦ by simp [lhs, map_add]) (fun _ _ ↦ by simp [map_add]) (fun x g ↦
      balanced_eq_of_tmul (fun u ↦ lhs (tmul k A u g))
        (fun u ↦ conjugateTensorEquiv (.of (assoc (tmul k A u g))))
        (fun _ _ ↦ by simp [lhs, add_tmul, map_add]) (fun _ _ ↦ by simp [add_tmul, map_add])
        (fun _ _ ↦ by simp [lhs]) x) z

/-- Second triple-tensor coherence for `Υ`: reversing `F ⊗_A (G ⊗_A E)`, reversing `G ⊗_A E` in the
first factor, reassociating, and inverting `Υ_{F,G}` in the second factor yields
`Υ_{F⊗G,E} (of (assoc⁻¹ w))`. -/
theorem conjugateTensorEquiv_triple_second
    [AddCommGroup F] [Module k F] [Module Aᵐᵒᵖ F]
    [AddCommGroup G] [Module k G] [Module A G] [Module Aᵐᵒᵖ G]
    [SMulCommClass A k G] [SMulCommClass Aᵐᵒᵖ k G] [SMulCommClass A Aᵐᵒᵖ G]
    [AddCommGroup E] [Module k E] [Module A E]
    (w : BalancedTensorProduct k A F (BalancedTensorProduct k A G E)) :
    map (LinearMap.id : ConjugateBimodule E →ₗ[k] ConjugateBimodule E)
      (conjugateTensorEquiv (E := F) (F := G)).symm.toLinearMap
      (fun _ _ ↦ rfl) (fun a x ↦ conjugateTensorEquiv_symm_smul_left a x)
      (assoc (map (conjugateTensorEquiv (E := G) (F := E)).toLinearMap
        (LinearMap.id : ConjugateBimodule F →ₗ[k] ConjugateBimodule F)
        (fun a x ↦ conjugateTensorEquiv_smul_right a x) (fun _ _ ↦ rfl)
        (conjugateTensorEquiv (.of w)))) =
      conjugateTensorEquiv (.of (assoc.symm w)) := by
  let lhs (u : BalancedTensorProduct k A F (BalancedTensorProduct k A G E)) :=
    map LinearMap.id (conjugateTensorEquiv (E := F) (F := G)).symm.toLinearMap
      (fun _ _ ↦ rfl) (fun a x ↦ conjugateTensorEquiv_symm_smul_left a x)
      (assoc (map (conjugateTensorEquiv (E := G) (F := E)).toLinearMap LinearMap.id
        (fun a x ↦ conjugateTensorEquiv_smul_right a x) (fun _ _ ↦ rfl)
        (conjugateTensorEquiv (.of u))))
  exact balanced_eq_of_tmul lhs (fun u ↦ conjugateTensorEquiv (.of (assoc.symm u)))
    (fun _ _ ↦ by simp [lhs, map_add]) (fun _ _ ↦ by simp [map_add]) (fun f y ↦
      balanced_eq_of_tmul (fun u ↦ lhs (tmul k A f u))
        (fun u ↦ conjugateTensorEquiv (.of (assoc.symm (tmul k A f u))))
        (fun _ _ ↦ by simp [lhs, tmul_add, map_add]) (fun _ _ ↦ by simp [tmul_add, map_add])
        (fun _ _ ↦ by simp [lhs]) y) w

end TripleCoherence

section DoubleConjugate
variable {k : Type u} {A : Type v} {E : Type w}
  [CommRing k] [StarRing k] [Ring A] [StarRing A] [AddCommGroup E] [Module k E]

/-- The canonical `k`-linear double-bar isomorphism `bb_E : E ≃ₗ[k] E̿` sending `e ↦ of (of e)`. -/
def doubleConjugateEquiv : E ≃ₗ[k] ConjugateBimodule (ConjugateBimodule E) where
  toFun e := .of (.of e)
  invFun x := x.unbar.unbar
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := ConjugateBimodule.ext <| ConjugateBimodule.ext <| by simp
@[simp, grind =] theorem doubleConjugateEquiv_apply (e : E) :
    doubleConjugateEquiv (k := k) e = .of (.of e) := by rfl
@[simp, grind =] theorem doubleConjugateEquiv_symm_apply
    (x : ConjugateBimodule (ConjugateBimodule E)) :
    (doubleConjugateEquiv (k := k)).symm x = x.unbar.unbar := by rfl
/-- Left `A`-linearity of `doubleConjugateEquiv`. -/
theorem doubleConjugateEquiv_smul_left [Module A E] (a : A) (e : E) :
    doubleConjugateEquiv (k := k) (a • e) = a • doubleConjugateEquiv (k := k) e :=
  ConjugateBimodule.ext <| ConjugateBimodule.ext <| by
    change a • e = star (star a) • e; rw [star_star]
/-- Right `A`-linearity of `doubleConjugateEquiv`. -/
theorem doubleConjugateEquiv_smul_right [Module Aᵐᵒᵖ E] (a : A) (e : E) :
    doubleConjugateEquiv (k := k) (op a • e) = op a • doubleConjugateEquiv (k := k) e :=
  ConjugateBimodule.ext <| ConjugateBimodule.ext <| by
    change op a • e = op (star (star a)) • e; rw [star_star]

/-- The double-bar isomorphism `bb_E : E → E̿` bundled as a `BimoduleLinearMap`. -/
def doubleConjugateHom [Module A E] [Module Aᵐᵒᵖ E] :
    BimoduleLinearMap k A E (ConjugateBimodule (ConjugateBimodule E)) where
  toLinearMap := (doubleConjugateEquiv (k := k)).toLinearMap
  map_smul_left' := doubleConjugateEquiv_smul_left
  map_smul_right' := doubleConjugateEquiv_smul_right
@[simp, grind =] theorem doubleConjugateHom_apply [Module A E] [Module Aᵐᵒᵖ E] (e : E) :
    doubleConjugateHom (k := k) (A := A) e = .of (.of e) := by rfl

end DoubleConjugate
end MonoidalBar

/-! ### Star objects and star first-order differential calculi -/

/-- A star object in the bar category of `A`-bimodules over `k`, equipped with an `A`-bimodule
morphism `starMap : E → Ē` satisfying `(starMap (starMap e).unbar).unbar = e`
(`⋆̄ ∘ ⋆ = bb_E`). -/
structure BimoduleStarObj (k : Type u) (A : Type v) (E : Type w)
    [CommRing k] [StarRing k] [Ring A] [StarRing A]
    [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E] where
  /-- The bimodule star morphism `⋆ : E → ConjugateBimodule E`. -/
  starMap : BimoduleLinearMap k A E (ConjugateBimodule E)
  /-- Involution law `(starMap (starMap e).unbar).unbar = e`. -/
  starMap_invol : ∀ e : E, (starMap (starMap e).unbar).unbar = e

namespace BimoduleStarObj
section Basic
variable {k : Type u} {A : Type v} {E : Type w}
  [CommRing k] [StarRing k] [Ring A] [StarRing A]
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]

/-- Two `BimoduleStarObj` structures are equal when their `starMap`s agree. -/
@[ext] theorem ext {S₁ S₂ : BimoduleStarObj k A E} (h : S₁.starMap = S₂.starMap) : S₁ = S₂ := by
  cases S₁; cases S₂; cases h; rfl

/-- Underlying antilinear involution `e ↦ e* := (S.starMap e).unbar` on `E`. -/
def starElem (S : BimoduleStarObj k A E) (e : E) : E := (S.starMap e).unbar

theorem starElem_def (S : BimoduleStarObj k A E) (e : E) :
    S.starElem e = (S.starMap e).unbar := by rfl
@[simp, grind =] theorem starMap_apply (S : BimoduleStarObj k A E) (e : E) :
    S.starMap e = .of (S.starElem e) := by rfl
@[simp, grind =] theorem starElem_starElem (S : BimoduleStarObj k A E) (e : E) :
    S.starElem (S.starElem e) = e := S.starMap_invol e
@[simp, grind =] theorem starElem_add (S : BimoduleStarObj k A E) (e₁ e₂ : E) :
    S.starElem (e₁ + e₂) = S.starElem e₁ + S.starElem e₂ :=
  congrArg ConjugateBimodule.unbar (map_add S.starMap e₁ e₂)
@[simp, grind =] theorem starElem_zero (S : BimoduleStarObj k A E) : S.starElem 0 = 0 :=
  congrArg ConjugateBimodule.unbar (map_zero S.starMap)
@[simp, grind =] theorem starElem_neg (S : BimoduleStarObj k A E) (e : E) :
    S.starElem (-e) = -S.starElem e := congrArg ConjugateBimodule.unbar (map_neg S.starMap e)
@[simp, grind =] theorem starElem_sub (S : BimoduleStarObj k A E) (e₁ e₂ : E) :
    S.starElem (e₁ - e₂) = S.starElem e₁ - S.starElem e₂ :=
  congrArg ConjugateBimodule.unbar (map_sub S.starMap e₁ e₂)
@[simp, grind =] theorem starElem_smul (S : BimoduleStarObj k A E) (r : k) (e : E) :
    S.starElem (r • e) = star r • S.starElem e :=
  congrArg ConjugateBimodule.unbar (map_smul S.starMap r e)
@[simp, grind =] theorem starElem_smul_left (S : BimoduleStarObj k A E) (a : A) (e : E) :
    S.starElem (a • e) = op (star a) • S.starElem e :=
  congrArg ConjugateBimodule.unbar (S.starMap.map_smul_left a e)
@[simp, grind =] theorem starElem_smul_right (S : BimoduleStarObj k A E) (a : A) (e : E) :
    S.starElem (op a • e) = star a • S.starElem e :=
  congrArg ConjugateBimodule.unbar (S.starMap.map_smul_right a e)

/-- The `k`-linear equivalence `⋆ : E ≃ₗ[k] ConjugateBimodule E` induced by `S`. -/
def starEquiv (S : BimoduleStarObj k A E) : E ≃ₗ[k] ConjugateBimodule E :=
  LinearEquiv.ofLinearMap S.starMap.toLinearMap
    { toFun := fun x ↦ S.starElem x.unbar
      map_add' := fun x y ↦ S.starElem_add x.unbar y.unbar
      map_smul' := fun r x ↦ by
        change S.starElem (star r • x.unbar) = _
        rw [S.starElem_smul, star_star, RingHom.id_apply] }
    (LinearMap.ext fun x ↦ ConjugateBimodule.ext (S.starElem_starElem x.unbar))
    (LinearMap.ext fun e ↦ S.starElem_starElem e)

@[simp, grind =] theorem starEquiv_apply (S : BimoduleStarObj k A E) (e : E) :
    S.starEquiv e = .of (S.starElem e) := by rfl
@[simp, grind =] theorem starEquiv_symm_apply (S : BimoduleStarObj k A E)
    (x : ConjugateBimodule E) : S.starEquiv.symm x = S.starElem x.unbar := by rfl
theorem starEquiv_smul_left (S : BimoduleStarObj k A E) (a : A) (e : E) :
    S.starEquiv (a • e) = a • S.starEquiv e := S.starMap.map_smul_left a e
theorem starEquiv_smul_right (S : BimoduleStarObj k A E) (a : A) (e : E) :
    S.starEquiv (op a • e) = op a • S.starEquiv e := S.starMap.map_smul_right a e
theorem starEquiv_symm_smul_left (S : BimoduleStarObj k A E) (a : A) (x : ConjugateBimodule E) :
    S.starEquiv.symm (a • x) = a • S.starEquiv.symm x := by
  simp only [starEquiv_symm_apply, ConjugateBimodule.unbar_smul_left, S.starElem_smul_right,
    star_star]
theorem starEquiv_symm_smul_right (S : BimoduleStarObj k A E) (a : A) (x : ConjugateBimodule E) :
    S.starEquiv.symm (op a • x) = op a • S.starEquiv.symm x := by
  simp only [starEquiv_symm_apply, ConjugateBimodule.unbar_smul_right, S.starElem_smul_left,
    star_star]

/-- The inverse star map `⋆⁻¹ : ConjugateBimodule E → E` as a `BimoduleLinearMap`. -/
def starInvMap (S : BimoduleStarObj k A E) : BimoduleLinearMap k A (ConjugateBimodule E) E where
  toLinearMap := S.starEquiv.symm.toLinearMap
  map_smul_left' := S.starEquiv_symm_smul_left
  map_smul_right' := S.starEquiv_symm_smul_right

@[simp, grind =] theorem starInvMap_apply (S : BimoduleStarObj k A E) (x : ConjugateBimodule E) :
    S.starInvMap x = S.starElem x.unbar := by rfl

/-- In categorical form, `S.starMap.conjugate.comp S.starMap = doubleConjugateHom`. -/
theorem conjugate_comp_starMap (S : BimoduleStarObj k A E) :
    S.starMap.conjugate.comp S.starMap = doubleConjugateHom (k := k) (A := A) := by ext e; simp

/-- Negating `starMap` on a `BimoduleStarObj` yields a twisted `BimoduleStarObj` sending
`e ↦ of (-S.starElem e)`. -/
def neg (S : BimoduleStarObj k A E) : BimoduleStarObj k A E where
  starMap := -S.starMap
  starMap_invol e := by
    change -(S.starElem (-S.starElem e)) = e; rw [S.starElem_neg, neg_neg, S.starElem_starElem]

@[simp, grind =] theorem neg_starElem (S : BimoduleStarObj k A E) (e : E) :
    S.neg.starElem e = -S.starElem e := by rfl

end Basic

section Regular
variable (k : Type u) (A : Type v)
  [CommRing k] [StarRing k] [Ring A] [StarRing A] [Algebra k A] [StarModule k A]

/-- The canonical star-object structure on the regular `A`-bimodule `A` via `a ↦ of (star a)`. -/
def self : BimoduleStarObj k A A where
  starMap :=
    { toLinearMap :=
        { toFun := fun a ↦ .of (star a)
          map_add' := fun a b ↦ ConjugateBimodule.ext (star_add a b)
          map_smul' := fun r a ↦ ConjugateBimodule.ext (star_smul r a) }
      map_smul_left' := fun a b ↦ ConjugateBimodule.ext (star_mul a b)
      map_smul_right' := fun a b ↦ ConjugateBimodule.ext (star_mul b a) }
  starMap_invol := star_star

@[simp, grind =] theorem self_starElem (a : A) : (self k A).starElem a = star a := by rfl
@[grind =] theorem self_starMap_apply (a : A) :
    (self k A).starMap a = .of (star a) := by rfl

end Regular
end BimoduleStarObj

section StarCalculus
variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [StarRing k] [Ring A] [StarRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]

/-- Compatibility of a first-order differential calculus `d : A → Ω` with a star-object structure
`SΩ` on `Ω`: `(d a)* = d (a*)` for all `a : A`. -/
def IsStarDifferentialCalculus (d : BimoduleDerivation k A Ω) (SΩ : BimoduleStarObj k A Ω) :
    Prop := ∀ a : A, SΩ.starElem (d a) = d (star a)

theorem isStarDifferentialCalculus_def (d : BimoduleDerivation k A Ω)
    (SΩ : BimoduleStarObj k A Ω) :
    IsStarDifferentialCalculus d SΩ = ∀ a : A, SΩ.starElem (d a) = d (star a) := by rfl
@[simp, grind =] theorem isStarDifferentialCalculus_iff (d : BimoduleDerivation k A Ω)
    (SΩ : BimoduleStarObj k A Ω) :
    IsStarDifferentialCalculus d SΩ ↔ ∀ a : A, SΩ.starElem (d a) = d (star a) := by exact Iff.rfl

/-- On left-multiplied exact forms, a star differential calculus obeys
`(a • d b)* = d (b*) • a*`. -/
theorem IsStarDifferentialCalculus.starElem_smul_d {d : BimoduleDerivation k A Ω}
    {SΩ : BimoduleStarObj k A Ω} (hd : IsStarDifferentialCalculus d SΩ) (a b : A) :
    SΩ.starElem (a • d b) = op (star a) • d (star b) := by rw [SΩ.starElem_smul_left, hd b]

end StarCalculus

/-! ### Right connections and morphisms of bimodule connections -/

section RightAndHom
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

/-- A right connection on a right `A`-module `E` with respect to `d : BimoduleDerivation k A Ω`. -/
structure RightConnection (d : BimoduleDerivation k A Ω) (E : Type w')
    [AddCommGroup E] [Module k E] [Module Aᵐᵒᵖ E]
    extends E →ₗ[k] BalancedTensorProduct k A E Ω where
  /-- The right Leibniz rule `nabla (op a • e) = e ⊗_A d a + op a • nabla e`. -/
  protected leibniz_right' (a : A) (e : E) :
    toLinearMap (op a • e) = tmul k A e (d a) + op a • toLinearMap e

section RightConn
variable {E : Type w'} [AddCommGroup E] [Module k E] [Module Aᵐᵒᵖ E]

/-- Predicate asserting that `nabla : E → E ⊗_A Ω` satisfies the right Leibniz rule
`nabla (op a • e) = e ⊗_A d a + op a • nabla e`. -/
def IsRightConnection (d : BimoduleDerivation k A Ω)
    (nabla : E →ₗ[k] BalancedTensorProduct k A E Ω) : Prop :=
  ∀ (a : A) (e : E), nabla (op a • e) = tmul k A e (d a) + op a • nabla e

theorem isRightConnection_def (d : BimoduleDerivation k A Ω)
    (nabla : E →ₗ[k] BalancedTensorProduct k A E Ω) :
    IsRightConnection d nabla =
      ∀ (a : A) (e : E), nabla (op a • e) = tmul k A e (d a) + op a • nabla e := by rfl
@[simp, grind =] theorem isRightConnection_iff (d : BimoduleDerivation k A Ω)
    (nabla : E →ₗ[k] BalancedTensorProduct k A E Ω) :
    IsRightConnection d nabla ↔
      ∀ (a : A) (e : E), nabla (op a • e) = tmul k A e (d a) + op a • nabla e := by exact Iff.rfl

namespace RightConnection
variable {d : BimoduleDerivation k A Ω}

instance instFunLike : FunLike (RightConnection d E) E (BalancedTensorProduct k A E Ω) where
  coe nabla := nabla.toLinearMap
  coe_injective nabla₁ nabla₂ h := by
    cases nabla₁; cases nabla₂; congr; exact LinearMap.ext fun e ↦ congrFun h e
instance instLinearMapClass :
    LinearMapClass (RightConnection d E) k E (BalancedTensorProduct k A E Ω) where
  map_add nabla := nabla.toLinearMap.map_add
  map_smulₛₗ nabla := nabla.toLinearMap.map_smul
instance instCoeLinearMap :
    CoeOut (RightConnection d E) (E →ₗ[k] BalancedTensorProduct k A E Ω) := ⟨(·.toLinearMap)⟩
@[simp] theorem coe_toLinearMap (nabla : RightConnection d E) :
    ⇑nabla.toLinearMap = nabla := by rfl
/-- Two right connections are equal when they agree on all elements. -/
@[ext] theorem ext {nabla₁ nabla₂ : RightConnection d E} (h : ∀ e, nabla₁ e = nabla₂ e) :
    nabla₁ = nabla₂ := DFunLike.ext nabla₁ nabla₂ h
/-- The right Leibniz rule for a bundled `RightConnection`. -/
theorem leibniz_right (nabla : RightConnection d E) (a : A) (e : E) :
    nabla (op a • e) = tmul k A e (d a) + op a • nabla e := nabla.leibniz_right' a e
/-- The underlying `k`-linear map of a `RightConnection` satisfies `IsRightConnection`. -/
theorem isRightConnection (nabla : RightConnection d E) :
    IsRightConnection d nabla.toLinearMap := nabla.leibniz_right'
/-- Bundle a `k`-linear map satisfying `IsRightConnection` as a `RightConnection`. -/
def ofIsRightConnection (nabla : E →ₗ[k] BalancedTensorProduct k A E Ω)
    (h : IsRightConnection d nabla) : RightConnection d E := ⟨nabla, h⟩
@[simp, grind =] theorem ofIsRightConnection_apply (nabla : E →ₗ[k] BalancedTensorProduct k A E Ω)
    (h : IsRightConnection d nabla) (e : E) : ofIsRightConnection nabla h e = nabla e := by rfl

end RightConnection
end RightConn

variable [SMulCommClass A k Ω]

section Single
variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]

/-- Bundled `A`-bimodule equivalence `σ_E : E ⊗_A Ω ≃ Ω ⊗_A E` when `nablaE.braiding` is
bijective. -/
noncomputable def BimoduleConnection.braidingEquiv {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (hσ : Function.Bijective nablaE.braiding) :
    BalancedTensorProduct k A E Ω ≃ₗ[k] BalancedTensorProduct k A Ω E :=
  LinearEquiv.ofBijective nablaE.braiding hσ

@[simp] theorem BimoduleConnection.braidingEquiv_apply {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (hσ : Function.Bijective nablaE.braiding)
    (z : BalancedTensorProduct k A E Ω) :
    nablaE.braidingEquiv hσ z = nablaE.braiding z := by rfl

theorem BimoduleConnection.braidingEquiv_symm_smul_left {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (hσ : Function.Bijective nablaE.braiding)
    (a : A) (z : BalancedTensorProduct k A Ω E) :
    (nablaE.braidingEquiv hσ).symm (a • z) = a • (nablaE.braidingEquiv hσ).symm z :=
  (nablaE.braidingEquiv hσ).injective <| by
    rw [LinearEquiv.apply_symm_apply, nablaE.braidingEquiv_apply hσ, nablaE.braiding_smul_left,
      ← nablaE.braidingEquiv_apply hσ, LinearEquiv.apply_symm_apply]

theorem BimoduleConnection.braidingEquiv_symm_smul_right {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (hσ : Function.Bijective nablaE.braiding)
    (a : A) (z : BalancedTensorProduct k A Ω E) :
    (nablaE.braidingEquiv hσ).symm (op a • z) = op a • (nablaE.braidingEquiv hσ).symm z :=
  (nablaE.braidingEquiv hσ).injective <| by
    rw [LinearEquiv.apply_symm_apply, nablaE.braidingEquiv_apply hσ, nablaE.braiding_smul_right,
      ← nablaE.braidingEquiv_apply hσ, LinearEquiv.apply_symm_apply]

/-- Inverse braiding `σ_E⁻¹ : Ω ⊗_A E → E ⊗_A Ω` as a `BimoduleLinearMap`. -/
noncomputable def BimoduleConnection.braidingInvHom {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (hσ : Function.Bijective nablaE.braiding) :
    BimoduleLinearMap k A (BalancedTensorProduct k A Ω E) (BalancedTensorProduct k A E Ω) where
  toLinearMap := (nablaE.braidingEquiv hσ).symm.toLinearMap
  map_smul_left' := nablaE.braidingEquiv_symm_smul_left hσ
  map_smul_right' := nablaE.braidingEquiv_symm_smul_right hσ

@[simp] theorem BimoduleConnection.braidingInvHom_apply {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (hσ : Function.Bijective nablaE.braiding)
    (z : BalancedTensorProduct k A Ω E) :
    nablaE.braidingInvHom hσ z = (nablaE.braidingEquiv hσ).symm z := by rfl

end Single

section Pair
variable {E F : Type*}
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]
  [AddCommGroup F] [Module k F] [Module A F] [Module Aᵐᵒᵖ F]
  [SMulCommClass A k F] [SMulCommClass Aᵐᵒᵖ k F] [SMulCommClass A Aᵐᵒᵖ F]

/-- Predicate asserting that an `A`-bimodule morphism `f : E → F` intertwines two bimodule
connections: `nablaF (f e) = (id_Ω ⊗_A f) (nablaE e)` for all `e : E`. -/
def IsConnectionHom {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (nablaF : BimoduleConnection d F)
    (f : BimoduleLinearMap k A E F) : Prop :=
  ∀ e : E, nablaF (f e) =
    map LinearMap.id f.toLinearMap (fun _ _ ↦ rfl) (fun a x ↦ f.map_smul_left a x) (nablaE e)

theorem isConnectionHom_def {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (nablaF : BimoduleConnection d F)
    (f : BimoduleLinearMap k A E F) :
    IsConnectionHom nablaE nablaF f = ∀ e : E, nablaF (f e) =
      map LinearMap.id f.toLinearMap (fun _ _ ↦ rfl)
        (fun a x ↦ f.map_smul_left a x) (nablaE e) := by rfl
@[simp, grind =] theorem isConnectionHom_iff {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (nablaF : BimoduleConnection d F)
    (f : BimoduleLinearMap k A E F) :
    IsConnectionHom nablaE nablaF f ↔ ∀ e : E, nablaF (f e) =
      map LinearMap.id f.toLinearMap (fun _ _ ↦ rfl)
        (fun a x ↦ f.map_smul_left a x) (nablaE e) := by exact Iff.rfl

/-- Identity bimodule morphism is a connection morphism. -/
theorem isConnectionHom_id {d : BimoduleDerivation k A Ω} (nablaE : BimoduleConnection d E) :
    IsConnectionHom nablaE nablaE BimoduleLinearMap.id := fun e ↦ by
  rw [BimoduleLinearMap.id_apply]
  have hid : map (k := k) (A := A) (M := Ω) (N := E) LinearMap.id
      (BimoduleLinearMap.id : BimoduleLinearMap k A E E).toLinearMap (fun _ _ ↦ rfl)
      (fun a x ↦ (BimoduleLinearMap.id : BimoduleLinearMap k A E E).map_smul_left a x) =
      LinearMap.id := hom_ext fun _ _ ↦ by simp
  exact (LinearMap.congr_fun hid (nablaE e)).symm

/-- Composition of connection morphisms is a connection morphism. -/
theorem IsConnectionHom.comp {G : Type*}
    [AddCommGroup G] [Module k G] [Module A G] [Module Aᵐᵒᵖ G]
    [SMulCommClass A k G] [SMulCommClass Aᵐᵒᵖ k G] [SMulCommClass A Aᵐᵒᵖ G]
    {d : BimoduleDerivation k A Ω} {nablaE : BimoduleConnection d E}
    {nablaF : BimoduleConnection d F} {nablaG : BimoduleConnection d G}
    {g : BimoduleLinearMap k A F G} {f : BimoduleLinearMap k A E F}
    (hg : IsConnectionHom nablaF nablaG g) (hf : IsConnectionHom nablaE nablaF f) :
    IsConnectionHom nablaE nablaG (g.comp f) := fun e ↦ by
  rw [BimoduleLinearMap.comp_apply, hg (f e), hf e]
  have hcomp :
      map (k := k) (A := A) (M := Ω) (N := F) LinearMap.id g.toLinearMap
        (fun _ _ ↦ rfl) (fun a x ↦ g.map_smul_left a x) ∘ₗ
      map (k := k) (A := A) (M := Ω) (N := E) LinearMap.id f.toLinearMap
        (fun _ _ ↦ rfl) (fun a x ↦ f.map_smul_left a x) =
      map LinearMap.id (g.comp f).toLinearMap (fun _ _ ↦ rfl)
        (fun a x ↦ (g.comp f).map_smul_left a x) := hom_ext fun _ _ ↦ by simp
  exact LinearMap.congr_fun hcomp (nablaE e)

/-- For a surjective differential calculus, any connection morphism automatically intertwines the
generalized braidings: `(id_Ω ⊗_A f) ∘ σ_E = σ_F ∘ (f ⊗_A id_Ω)`. -/
theorem IsConnectionHom.braiding_comm {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective)
    {nablaE : BimoduleConnection d E} {nablaF : BimoduleConnection d F}
    {f : BimoduleLinearMap k A E F} (hf : IsConnectionHom nablaE nablaF f)
    (z : BalancedTensorProduct k A E Ω) :
    map LinearMap.id f.toLinearMap (fun _ _ ↦ rfl) (fun a x ↦ f.map_smul_left a x)
      (nablaE.braiding z) =
      nablaF.braiding
        (map f.toLinearMap LinearMap.id (fun a e ↦ f.map_smul_right a e) (fun _ _ ↦ rfl) z) := by
  have hext :
      map LinearMap.id f.toLinearMap (fun _ _ ↦ rfl) (fun a x ↦ f.map_smul_left a x) ∘ₗ
        nablaE.braiding =
      nablaF.braiding ∘ₗ
        map f.toLinearMap LinearMap.id (fun a e ↦ f.map_smul_right a e) (fun _ _ ↦ rfl) := by
    apply hd.ext_balancedTensor_right; intro e a
    simp only [LinearMap.comp_apply, map_tmul, LinearMap.id_apply,
      BimoduleLinearMap.coe_toLinearMap]
    rw [← sub_eq_of_eq_add (nablaE.leibniz_right a e), map_sub, ← hf (op a • e),
      f.map_smul_right,
      map_smul_right Aᵐᵒᵖ LinearMap.id f.toLinearMap (fun _ _ ↦ rfl)
        (fun b x ↦ f.map_smul_left b x) (toLinearMap_map_smul_right_op f),
      ← hf e, sub_eq_of_eq_add (nablaF.leibniz_right a (f e))]
  exact LinearMap.congr_fun hext z

end Pair
end RightAndHom

/-! ### Conjugate right connections and the bar functor on bimodule connections -/

section BarConnection
attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [StarRing k] [Ring A] [StarRing A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

private abbrev mapStarInvR {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    (SΩ : BimoduleStarObj k A Ω) :
    BalancedTensorProduct k A M (ConjugateBimodule Ω) →ₗ[k] BalancedTensorProduct k A M Ω :=
  map LinearMap.id SΩ.starInvMap.toLinearMap (fun _ _ ↦ rfl)
    (fun a y ↦ SΩ.starInvMap.map_smul_left a y)

private abbrev mapStarInvL {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
    (SΩ : BimoduleStarObj k A Ω) :
    BalancedTensorProduct k A (ConjugateBimodule Ω) N →ₗ[k] BalancedTensorProduct k A Ω N :=
  map SΩ.starInvMap.toLinearMap LinearMap.id (fun a y ↦ SΩ.starInvMap.map_smul_right a y)
    (fun _ _ ↦ rfl)

private abbrev mapStarL {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
    (SΩ : BimoduleStarObj k A Ω) :
    BalancedTensorProduct k A Ω N →ₗ[k] BalancedTensorProduct k A (ConjugateBimodule Ω) N :=
  map SΩ.starMap.toLinearMap LinearMap.id (fun a ω ↦ SΩ.starMap.map_smul_right a ω) (fun _ _ ↦ rfl)

private abbrev mapStarR {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    (SΩ : BimoduleStarObj k A Ω) :
    BalancedTensorProduct k A M Ω →ₗ[k] BalancedTensorProduct k A M (ConjugateBimodule Ω) :=
  map LinearMap.id SΩ.starMap.toLinearMap (fun _ _ ↦ rfl) (fun a ω ↦ SΩ.starMap.map_smul_left a ω)

section SingleObject
variable {E : Type w'} [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]

/-- The right connection `∇̂ : Ē → Ē ⊗_A Ω` induced on `ConjugateBimodule E` by a bimodule
connection `nablaE` on `E` and a star differential calculus `(Ω, d, SΩ)` via
`∇̂ (of e) = (id_{Ē} ⊗_A ⋆⁻¹) (Υ_{Ω,E} (of (nablaE e)))`. -/
def BimoduleConnection.conjugateRightConnection {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hd : IsStarDifferentialCalculus d SΩ) :
    RightConnection d (ConjugateBimodule E) where
  toLinearMap :=
    { toFun := fun x ↦ mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE x.unbar)))
      map_add' := fun x y ↦ by
        change mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE (x.unbar + y.unbar)))) = _
        rw [nablaE.map_add, ConjugateBimodule.of_add, LinearEquiv.map_add, LinearMap.map_add]
      map_smul' := fun r x ↦ by
        change mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE (star r • x.unbar)))) = _
        rw [show ConjugateBimodule.of (nablaE (star r • x.unbar)) = r • .of (nablaE x.unbar) by
            rw [nablaE.map_smul]; rfl,
          LinearEquiv.map_smul, LinearMap.map_smul, RingHom.id_apply] }
  leibniz_right' a := fun ⟨e⟩ ↦ by
    change mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE.toLeftConnection (star a • e)))) =
      tmul k A (.of e) (d a) +
        op a • mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE.toLeftConnection e)))
    rw [nablaE.toLeftConnection.leibniz_left, ConjugateBimodule.of_add, LinearEquiv.map_add,
      LinearMap.map_add, conjugateTensorEquiv_of_tmul, map_tmul, LinearMap.id_apply,
      BimoduleLinearMap.coe_toLinearMap, SΩ.starInvMap_apply, ConjugateBimodule.unbar_of,
      hd (star a), star_star]
    congr 1
    rw [show ConjugateBimodule.of (star a • nablaE.toLeftConnection e) =
        op a • .of (nablaE.toLeftConnection e) from (ConjugateBimodule.smul_of_right a _).symm,
      conjugateTensorEquiv_smul_right, map_smul_right Aᵐᵒᵖ LinearMap.id SΩ.starInvMap.toLinearMap
        _ _ (toLinearMap_map_smul_right_op SΩ.starInvMap)]

@[simp, grind =] theorem BimoduleConnection.conjugateRightConnection_apply
    {d : BimoduleDerivation k A Ω} (nablaE : BimoduleConnection d E)
    (SΩ : BimoduleStarObj k A Ω) (hd : IsStarDifferentialCalculus d SΩ) (e : E) :
    nablaE.conjugateRightConnection SΩ hd (.of e) =
      map LinearMap.id SΩ.starInvMap.toLinearMap (fun _ _ ↦ rfl)
        (fun a y ↦ SΩ.starInvMap.map_smul_left a y)
        (conjugateTensorEquiv (.of (nablaE e))) := by rfl

/-- The companion braiding `σ̂ : Ω ⊗_A Ē → Ē ⊗_A Ω` defined by
`(id_{Ē} ⊗_A ⋆⁻¹) ∘ Υ_{Ω,E} ∘ σ̄_E ∘ Υ_{E,Ω}⁻¹ ∘ (⋆ ⊗_A id_{Ē})`. -/
def BimoduleConnection.conjugateRightBraiding {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω) :
    BimoduleLinearMap k A (BalancedTensorProduct k A Ω (ConjugateBimodule E))
      (BalancedTensorProduct k A (ConjugateBimodule E) Ω) where
  toLinearMap :=
    mapStarInvR SΩ ∘ₗ (conjugateTensorEquiv (E := Ω) (F := E)).toLinearMap ∘ₗ
      ({ toLinearMap := nablaE.braiding
         map_smul_left' := nablaE.braiding_smul_left
         map_smul_right' := nablaE.braiding_smul_right } :
        BimoduleLinearMap k A _ _).conjugate.toLinearMap ∘ₗ
      (conjugateTensorEquiv (E := E) (F := Ω)).symm.toLinearMap ∘ₗ mapStarL SΩ
  map_smul_left' a z := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [map_smul_left A SΩ.starMap.toLinearMap LinearMap.id _ _
        (fun b ω ↦ SΩ.starMap.map_smul_left b ω),
      conjugateTensorEquiv_symm_smul_left, BimoduleLinearMap.coe_toLinearMap,
      BimoduleLinearMap.map_smul_left, conjugateTensorEquiv_smul_left,
      map_smul_left A LinearMap.id SΩ.starInvMap.toLinearMap _ _ (fun _ _ ↦ rfl)]
  map_smul_right' a z := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [map_smul_right Aᵐᵒᵖ SΩ.starMap.toLinearMap LinearMap.id _ _ (fun _ _ ↦ rfl),
      conjugateTensorEquiv_symm_smul_right, BimoduleLinearMap.coe_toLinearMap,
      BimoduleLinearMap.map_smul_right, conjugateTensorEquiv_smul_right,
      map_smul_right Aᵐᵒᵖ LinearMap.id SΩ.starInvMap.toLinearMap _ _
        (toLinearMap_map_smul_right_op SΩ.starInvMap)]

@[simp, grind =] theorem BimoduleConnection.conjugateRightBraiding_tmul
    {d : BimoduleDerivation k A Ω} (nablaE : BimoduleConnection d E)
    (SΩ : BimoduleStarObj k A Ω) (ω : Ω) (e : E) :
    nablaE.conjugateRightBraiding SΩ (tmul k A ω (.of e)) =
      map LinearMap.id SΩ.starInvMap.toLinearMap (fun _ _ ↦ rfl)
        (fun a y ↦ SΩ.starInvMap.map_smul_left a y)
        (conjugateTensorEquiv (.of (nablaE.braiding (tmul k A e (SΩ.starElem ω))))) := by
  change (mapStarInvR SΩ ∘ₗ _ ∘ₗ _ ∘ₗ _ ∘ₗ _) (tmul k A ω (ConjugateBimodule.of e)) = _
  simp; rfl

/-- Left Leibniz rule for `conjugateRightConnection`:
`∇̂ (a • ē) = a • ∇̂ ē + σ̂ (d a ⊗_A ē)`. -/
theorem BimoduleConnection.conjugateRightConnection_smul_left {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hd : IsStarDifferentialCalculus d SΩ) (a : A) : ∀ x : ConjugateBimodule E,
    nablaE.conjugateRightConnection SΩ hd (a • x) =
      a • nablaE.conjugateRightConnection SΩ hd x +
        nablaE.conjugateRightBraiding SΩ (tmul k A (d a) x) := fun ⟨e⟩ ↦ by
  rw [ConjugateBimodule.smul_of_left, nablaE.conjugateRightConnection_apply, nablaE.leibniz_right,
    ConjugateBimodule.of_add, LinearEquiv.map_add, LinearMap.map_add,
    nablaE.conjugateRightBraiding_tmul, hd a, add_comm]
  congr 1
  rw [show ConjugateBimodule.of (op (star a) • nablaE e) = a • .of (nablaE e) from
      (ConjugateBimodule.smul_of_left a _).symm,
    conjugateTensorEquiv_smul_left,
    map_smul_left A LinearMap.id SΩ.starInvMap.toLinearMap _ _ (fun _ _ ↦ rfl)]
  rfl

private noncomputable def conjugateBraidingLinear {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hσ : Function.Bijective nablaE.braiding) :
    BalancedTensorProduct k A (ConjugateBimodule E) Ω →ₗ[k]
      BalancedTensorProduct k A Ω (ConjugateBimodule E) :=
  mapStarInvL SΩ ∘ₗ (conjugateTensorEquiv (E := E) (F := Ω)).toLinearMap ∘ₗ
    (nablaE.braidingInvHom hσ).conjugate.toLinearMap ∘ₗ
    (conjugateTensorEquiv (E := Ω) (F := E)).symm.toLinearMap ∘ₗ mapStarR SΩ

/-- The conjugate bimodule connection `(∇_{Ē}, σ_{Ē})` on `ConjugateBimodule E` induced by a
bimodule connection `nablaE` with bijective braiding `hσ` and a star differential calculus
`(Ω, d, SΩ)`. -/
noncomputable def BimoduleConnection.conjugate {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding) :
    BimoduleConnection d (ConjugateBimodule E) where
  toLinearMap :=
    { toFun := fun x ↦ mapStarInvL SΩ
        (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm (nablaE x.unbar))))
      map_add' := fun x y ↦ by
        change mapStarInvL SΩ (conjugateTensorEquiv
          (.of ((nablaE.braidingEquiv hσ).symm (nablaE (x.unbar + y.unbar))))) = _
        rw [nablaE.map_add, LinearEquiv.map_add, ConjugateBimodule.of_add, LinearEquiv.map_add,
          LinearMap.map_add]
      map_smul' := fun r x ↦ by
        change mapStarInvL SΩ (conjugateTensorEquiv
          (.of ((nablaE.braidingEquiv hσ).symm (nablaE (star r • x.unbar))))) = _
        rw [show ConjugateBimodule.of ((nablaE.braidingEquiv hσ).symm (nablaE (star r • x.unbar))) =
            r • .of ((nablaE.braidingEquiv hσ).symm (nablaE x.unbar)) by
            rw [nablaE.map_smul, LinearEquiv.map_smul]; rfl,
          LinearEquiv.map_smul, LinearMap.map_smul, RingHom.id_apply] }
  leibniz_left' a := fun ⟨e⟩ ↦ by
    change mapStarInvL SΩ (conjugateTensorEquiv
        (.of ((nablaE.braidingEquiv hσ).symm (nablaE (op (star a) • e))))) =
      tmul k A (d a) (.of e) + a • mapStarInvL SΩ
        (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm (nablaE e))))
    rw [nablaE.leibniz_right, LinearEquiv.map_add,
      show (nablaE.braidingEquiv hσ).symm (nablaE.braiding (tmul k A e (d (star a)))) =
        tmul k A e (d (star a)) from (nablaE.braidingEquiv hσ).symm_apply_apply _,
      nablaE.braidingEquiv_symm_smul_right hσ, ConjugateBimodule.of_add, LinearEquiv.map_add,
      LinearMap.map_add, conjugateTensorEquiv_of_tmul, map_tmul, LinearMap.id_apply,
      BimoduleLinearMap.coe_toLinearMap, SΩ.starInvMap_apply, ConjugateBimodule.unbar_of,
      hSΩ (star a), star_star]
    congr 1
    rw [show ConjugateBimodule.of (op (star a) • (nablaE.braidingEquiv hσ).symm (nablaE e)) =
        a • .of ((nablaE.braidingEquiv hσ).symm (nablaE e)) from
        (ConjugateBimodule.smul_of_left a _).symm,
      conjugateTensorEquiv_smul_left, map_smul_left A SΩ.starInvMap.toLinearMap LinearMap.id _ _
        (fun b y ↦ SΩ.starInvMap.map_smul_left b y)]
  braiding := conjugateBraidingLinear nablaE SΩ hσ
  braiding_smul_left' a z := by
    simp only [conjugateBraidingLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [map_smul_left A LinearMap.id SΩ.starMap.toLinearMap _ _ (fun _ _ ↦ rfl),
      conjugateTensorEquiv_symm_smul_left, BimoduleLinearMap.coe_toLinearMap,
      BimoduleLinearMap.map_smul_left, conjugateTensorEquiv_smul_left,
      map_smul_left A SΩ.starInvMap.toLinearMap LinearMap.id _ _
        (fun b y ↦ SΩ.starInvMap.map_smul_left b y)]
  braiding_smul_right' a z := by
    simp only [conjugateBraidingLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [map_smul_right Aᵐᵒᵖ LinearMap.id SΩ.starMap.toLinearMap _ _
        (toLinearMap_map_smul_right_op SΩ.starMap),
      conjugateTensorEquiv_symm_smul_right, BimoduleLinearMap.coe_toLinearMap,
      BimoduleLinearMap.map_smul_right, conjugateTensorEquiv_smul_right,
      map_smul_right Aᵐᵒᵖ SΩ.starInvMap.toLinearMap LinearMap.id _ _ (fun _ _ ↦ rfl)]
  leibniz_right' a := fun ⟨e⟩ ↦ by
    change mapStarInvL SΩ (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm
        (nablaE.toLeftConnection (star a • e))))) =
      conjugateBraidingLinear nablaE SΩ hσ (tmul k A (.of e) (d a)) + op a • mapStarInvL SΩ
        (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm (nablaE.toLeftConnection e))))
    rw [nablaE.toLeftConnection.leibniz_left, LinearEquiv.map_add,
      nablaE.braidingEquiv_symm_smul_left hσ, ConjugateBimodule.of_add, LinearEquiv.map_add,
      LinearMap.map_add]
    congr 1
    · simp only [conjugateBraidingLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        map_tmul, LinearMap.id_apply, BimoduleLinearMap.coe_toLinearMap, SΩ.starMap_apply,
        conjugateTensorEquiv_symm_tmul, hSΩ a, BimoduleLinearMap.conjugate_apply,
        BimoduleConnection.braidingInvHom_apply]
    · rw [show ConjugateBimodule.of (star a • (nablaE.braidingEquiv hσ).symm
          (nablaE.toLeftConnection e)) =
          op a • .of ((nablaE.braidingEquiv hσ).symm (nablaE.toLeftConnection e)) from
          (ConjugateBimodule.smul_of_right a _).symm,
        conjugateTensorEquiv_smul_right,
        map_smul_right Aᵐᵒᵖ SΩ.starInvMap.toLinearMap LinearMap.id _ _ (fun _ _ ↦ rfl)]

@[simp, grind =] theorem BimoduleConnection.conjugate_apply {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding) (e : E) :
    nablaE.conjugate SΩ hSΩ hσ (.of e) =
      map SΩ.starInvMap.toLinearMap LinearMap.id
        (fun a y ↦ SΩ.starInvMap.map_smul_right a y) (fun _ _ ↦ rfl)
        (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm (nablaE e)))) := by rfl

@[simp, grind =] theorem BimoduleConnection.conjugate_braiding_tmul {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding)
    (e : E) (ω : Ω) :
    (nablaE.conjugate SΩ hSΩ hσ).braiding (tmul k A (.of e) ω) =
      map SΩ.starInvMap.toLinearMap LinearMap.id
        (fun a y ↦ SΩ.starInvMap.map_smul_right a y) (fun _ _ ↦ rfl)
        (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm
          (tmul k A (SΩ.starElem ω) e)))) := by
  change conjugateBraidingLinear nablaE SΩ hσ (tmul k A (.of e) ω) = _
  simp [conjugateBraidingLinear]

theorem BimoduleConnection.conjugate_braiding_apply {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding)
    (z : BalancedTensorProduct k A (ConjugateBimodule E) Ω) :
    (nablaE.conjugate SΩ hSΩ hσ).braiding z =
      map SΩ.starInvMap.toLinearMap LinearMap.id
        (fun a y ↦ SΩ.starInvMap.map_smul_right a y) (fun _ _ ↦ rfl)
        (conjugateTensorEquiv ((nablaE.braidingInvHom hσ).conjugate
          ((conjugateTensorEquiv (E := Ω) (F := E)).symm
            (map LinearMap.id SΩ.starMap.toLinearMap (fun _ _ ↦ rfl)
              (fun a ω ↦ SΩ.starMap.map_smul_left a ω) z)))) := by rfl

private theorem conjugateRightBraiding_starInv {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (u : BalancedTensorProduct k A E Ω) :
    nablaE.conjugateRightBraiding SΩ (mapStarInvL SΩ (conjugateTensorEquiv (.of u))) =
      mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE.braiding u))) :=
  balanced_eq_of_tmul
    (fun v ↦ nablaE.conjugateRightBraiding SΩ (mapStarInvL SΩ (conjugateTensorEquiv (.of v))))
    (fun v ↦ mapStarInvR SΩ (conjugateTensorEquiv (.of (nablaE.braiding v))))
    (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp) u

private theorem conjugateBraiding_right_inv {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding) :
    (nablaE.conjugate SΩ hSΩ hσ).braiding ∘ₗ (nablaE.conjugateRightBraiding SΩ).toLinearMap =
      LinearMap.id :=
  hom_ext fun ω ⟨e⟩ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, BimoduleLinearMap.coe_toLinearMap,
      BimoduleConnection.conjugateRightBraiding_tmul]
    have h : ∀ w : BalancedTensorProduct k A Ω E,
        (nablaE.conjugate SΩ hSΩ hσ).braiding (mapStarInvR SΩ (conjugateTensorEquiv (.of w))) =
          mapStarInvL SΩ (conjugateTensorEquiv (.of ((nablaE.braidingEquiv hσ).symm w))) :=
      balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add])
        (fun _ _ ↦ by simp)
    rw [h, show (nablaE.braidingEquiv hσ).symm (nablaE.braiding (tmul k A e (SΩ.starElem ω))) =
      tmul k A e (SΩ.starElem ω) from (nablaE.braidingEquiv hσ).symm_apply_apply _]
    simp

/-- The braiding of `nablaE.conjugate SΩ hSΩ hσ` is bijective whenever `nablaE.braiding` is
bijective, with explicit inverse `nablaE.conjugateRightBraiding SΩ`. -/
theorem BimoduleConnection.bijective_conjugate_braiding {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding) :
    Function.Bijective (nablaE.conjugate SΩ hSΩ hσ).braiding := by
  have hleft :
      (nablaE.conjugateRightBraiding SΩ).toLinearMap ∘ₗ (nablaE.conjugate SΩ hSΩ hσ).braiding =
        LinearMap.id :=
    hom_ext fun ⟨e⟩ ω ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        BimoduleConnection.conjugate_braiding_tmul, BimoduleLinearMap.coe_toLinearMap]
      rw [conjugateRightBraiding_starInv,
        show nablaE.braiding ((nablaE.braidingEquiv hσ).symm (tmul k A (SΩ.starElem ω) e)) =
          tmul k A (SΩ.starElem ω) e from (nablaE.braidingEquiv hσ).apply_symm_apply _]
      simp
  exact Function.bijective_iff_has_inverse.mpr ⟨(nablaE.conjugateRightBraiding SΩ).toLinearMap,
    fun z ↦ LinearMap.congr_fun hleft z,
    fun z ↦ LinearMap.congr_fun (conjugateBraiding_right_inv nablaE SΩ hSΩ hσ) z⟩

@[simp] theorem BimoduleConnection.braidingEquiv_conjugate_symm_apply
    {d : BimoduleDerivation k A Ω} (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding)
    (z : BalancedTensorProduct k A Ω (ConjugateBimodule E)) :
    ((nablaE.conjugate SΩ hSΩ hσ).braidingEquiv
      (nablaE.bijective_conjugate_braiding SΩ hSΩ hσ)).symm z =
      nablaE.conjugateRightBraiding SΩ z :=
  ((nablaE.conjugate SΩ hSΩ hσ).braidingEquiv
    (nablaE.bijective_conjugate_braiding SΩ hSΩ hσ)).injective <| by
    rw [LinearEquiv.apply_symm_apply, BimoduleConnection.braidingEquiv_apply]
    exact (LinearMap.congr_fun (conjugateBraiding_right_inv nablaE SΩ hSΩ hσ) z).symm

end SingleObject

section BarLemmas
variable {E F : Type*}
  [AddCommGroup E] [Module k E] [Module A E] [Module Aᵐᵒᵖ E]
  [SMulCommClass A k E] [SMulCommClass Aᵐᵒᵖ k E] [SMulCommClass A Aᵐᵒᵖ E]
  [AddCommGroup F] [Module k F] [Module A F] [Module Aᵐᵒᵖ F]
  [SMulCommClass A k F] [SMulCommClass Aᵐᵒᵖ k F] [SMulCommClass A Aᵐᵒᵖ F]

/-- Functoriality of the bar connection under an explicit braiding-intertwining hypothesis (valid
for arbitrary, not necessarily surjective, differential calculi). -/
theorem IsConnectionHom.conjugate_of_braiding_comm {d : BimoduleDerivation k A Ω}
    {nablaE : BimoduleConnection d E} {nablaF : BimoduleConnection d F}
    {f : BimoduleLinearMap k A E F} (hf : IsConnectionHom nablaE nablaF f)
    (SΩ : BimoduleStarObj k A Ω) (hSΩ : IsStarDifferentialCalculus d SΩ)
    (hσE : Function.Bijective nablaE.braiding) (hσF : Function.Bijective nablaF.braiding)
    (hbraid : ∀ z : BalancedTensorProduct k A E Ω,
      map LinearMap.id f.toLinearMap (fun _ _ ↦ rfl) (fun a x ↦ f.map_smul_left a x)
        (nablaE.braiding z) =
        nablaF.braiding
          (map f.toLinearMap LinearMap.id (fun a e ↦ f.map_smul_right a e) (fun _ _ ↦ rfl) z)) :
    IsConnectionHom (nablaE.conjugate SΩ hSΩ hσE) (nablaF.conjugate SΩ hSΩ hσF) f.conjugate := by
  rintro ⟨e⟩
  have hinv : (nablaF.braidingEquiv hσF).symm (nablaF (f e)) =
      map f.toLinearMap LinearMap.id (fun a x ↦ f.map_smul_right a x) (fun _ _ ↦ rfl)
        ((nablaE.braidingEquiv hσE).symm (nablaE e)) :=
    (nablaF.braidingEquiv hσF).injective <| by
      rw [LinearEquiv.apply_symm_apply, nablaF.braidingEquiv_apply hσF, ← hbraid,
        ← nablaE.braidingEquiv_apply hσE, LinearEquiv.apply_symm_apply, hf e]
  rw [BimoduleLinearMap.conjugate_apply, BimoduleConnection.conjugate_apply,
    BimoduleConnection.conjugate_apply, hinv]
  exact balanced_eq_of_tmul
    (fun u ↦ mapStarInvL SΩ (conjugateTensorEquiv (.of (map f.toLinearMap LinearMap.id _ _ u))))
    (fun u ↦ map LinearMap.id f.conjugate.toLinearMap _ _
      (mapStarInvL SΩ (conjugateTensorEquiv (.of u))))
    (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp)
    ((nablaE.braidingEquiv hσE).symm (nablaE e))

/-- Functoriality of the bar connection on morphisms when `d` is surjective: if `f : E → F` is a
connection morphism, then `f.conjugate : Ē → F̄` is a connection morphism. -/
theorem IsConnectionHom.conjugate {d : BimoduleDerivation k A Ω} (hd : d.IsSurjective)
    {nablaE : BimoduleConnection d E} {nablaF : BimoduleConnection d F}
    {f : BimoduleLinearMap k A E F} (hf : IsConnectionHom nablaE nablaF f)
    (SΩ : BimoduleStarObj k A Ω) (hSΩ : IsStarDifferentialCalculus d SΩ)
    (hσE : Function.Bijective nablaE.braiding) (hσF : Function.Bijective nablaF.braiding) :
    IsConnectionHom (nablaE.conjugate SΩ hSΩ hσE) (nablaF.conjugate SΩ hSΩ hσF) f.conjugate :=
  hf.conjugate_of_braiding_comm SΩ hSΩ hσE hσF (hf.braiding_comm hd)

omit [StarRing k] [StarRing A] in
private theorem tensor_braiding_inv_apply {d : BimoduleDerivation k A Ω}
    (nablaF : BimoduleConnection d F) (nablaE : BimoduleConnection d E)
    (hσF : Function.Bijective nablaF.braiding) (hσE : Function.Bijective nablaE.braiding)
    (f : F) (e : E) :
    ((nablaF.tensor nablaE).braidingEquiv
      (BimoduleConnection.bijective_tensor_braiding nablaF nablaE hσF hσE)).symm
        ((nablaF.tensor nablaE) (tmul k A f e)) =
      assoc.symm (tmul k A f ((nablaE.braidingEquiv hσE).symm (nablaE e)) +
        map LinearMap.id (nablaE.braidingEquiv hσE).symm.toLinearMap (fun _ _ ↦ rfl)
          (fun a x ↦ nablaE.braidingEquiv_symm_smul_left hσE a x)
          (assoc (tmul k A ((nablaF.braidingEquiv hσF).symm (nablaF f)) e))) := by
  apply ((nablaF.tensor nablaE).braidingEquiv
    (BimoduleConnection.bijective_tensor_braiding nablaF nablaE hσF hσE)).injective
  rw [LinearEquiv.apply_symm_apply, BimoduleConnection.braidingEquiv_apply,
    BimoduleConnection.tensor_tmul, LinearEquiv.map_add, LinearMap.map_add]
  have h1 : ∀ (f' : F) (z : BalancedTensorProduct k A E Ω),
      (nablaF.tensor nablaE).braiding (assoc.symm (tmul k A f' z)) =
        nablaF.braidingRight E (tmul k A f' (nablaE.braiding z)) := fun f' ↦
    balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [tmul_add, map_add])
      (fun _ _ ↦ by simp [tmul_add, map_add]) (fun _ _ ↦ by simp)
  have h2 : ∀ w : BalancedTensorProduct k A F Ω,
      (nablaF.tensor nablaE).braiding (assoc.symm
        (map LinearMap.id (nablaE.braidingEquiv hσE).symm.toLinearMap (fun _ _ ↦ rfl)
          (fun a x ↦ nablaE.braidingEquiv_symm_smul_left hσE a x) (assoc (tmul k A w e)))) =
        assoc (tmul k A (nablaF.braiding w) e) :=
    balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [add_tmul, map_add])
      (fun _ _ ↦ by simp [add_tmul, map_add]) fun f' ω ↦ by
        simp only [assoc_tmul, map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
        rw [h1, show nablaE.braiding ((nablaE.braidingEquiv hσE).symm (tmul k A ω e)) =
          tmul k A ω e from (nablaE.braidingEquiv hσE).apply_symm_apply _,
          BimoduleConnection.braidingRight_tmul]
  rw [h1, show nablaE.braiding ((nablaE.braidingEquiv hσE).symm (nablaE e)) = nablaE e from
    (nablaE.braidingEquiv hσE).apply_symm_apply _, h2,
    show nablaF.braiding ((nablaF.braidingEquiv hσF).symm (nablaF f)) = nablaF f from
    (nablaF.braidingEquiv hσF).apply_symm_apply _, add_comm]

/-- Monoidal compatibility of the bar functor on bimodule connections: the tensor-reversal map
`Υ_{F,E} : ConjugateBimodule (F ⊗_A E) → Ē ⊗_A F̄` is a morphism of bimodule connections. -/
theorem isConnectionHom_conjugateTensor {d : BimoduleDerivation k A Ω}
    (nablaF : BimoduleConnection d F) (nablaE : BimoduleConnection d E)
    (SΩ : BimoduleStarObj k A Ω) (hSΩ : IsStarDifferentialCalculus d SΩ)
    (hσF : Function.Bijective nablaF.braiding) (hσE : Function.Bijective nablaE.braiding) :
    IsConnectionHom
      ((nablaF.tensor nablaE).conjugate SΩ hSΩ
        (BimoduleConnection.bijective_tensor_braiding nablaF nablaE hσF hσE))
      ((nablaE.conjugate SΩ hSΩ hσE).tensor (nablaF.conjugate SΩ hSΩ hσF))
      (conjugateTensorHom (E := F) (F := E)) := fun ⟨z⟩ ↦
  balanced_eq_of_tmul
    (fun u ↦ ((nablaE.conjugate SΩ hSΩ hσE).tensor (nablaF.conjugate SΩ hSΩ hσF))
      (conjugateTensorHom (.of u)))
    (fun u ↦ map LinearMap.id (conjugateTensorHom (E := F) (F := E)).toLinearMap (fun _ _ ↦ rfl)
      (fun a x ↦ (conjugateTensorHom (E := F) (F := E)).map_smul_left a x)
      (((nablaF.tensor nablaE).conjugate SΩ hSΩ
        (BimoduleConnection.bijective_tensor_braiding nablaF nablaE hσF hσE)) (.of u)))
    (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add])
    (fun f e ↦ by
      rw [conjugateTensorHom_apply, conjugateTensorEquiv_of_tmul, BimoduleConnection.tensor_tmul,
        BimoduleConnection.conjugate_apply, BimoduleConnection.conjugate_apply,
        BimoduleConnection.conjugate_apply, tensor_braiding_inv_apply nablaF nablaE hσF hσE f e]
      have hSplit : ∀ W : BalancedTensorProduct k A F (BalancedTensorProduct k A E Ω),
          map LinearMap.id (conjugateTensorHom (k := k) (A := A) (E := F) (F := E)).toLinearMap
            (fun _ _ ↦ rfl) (fun a x ↦ (conjugateTensorHom (E := F) (F := E)).map_smul_left a x)
            (mapStarInvL SΩ (conjugateTensorEquiv (.of (assoc.symm W)))) =
          mapStarInvL SΩ (assoc (map (conjugateTensorEquiv (E := E) (F := Ω)).toLinearMap
            LinearMap.id (fun a x ↦ conjugateTensorEquiv_smul_right a x) (fun _ _ ↦ rfl)
            (conjugateTensorEquiv (.of W)))) :=
        balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add])
          fun f' ↦ balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [tmul_add, map_add])
            (fun _ _ ↦ by simp [tmul_add, map_add]) (fun _ _ ↦ by simp)
      have hAssoc : ∀ (f' : F) (u : BalancedTensorProduct k A E Ω),
          assoc (tmul k A (mapStarInvL SΩ (conjugateTensorEquiv (.of u)))
            (ConjugateBimodule.of f')) =
          mapStarInvL SΩ (assoc (tmul k A (conjugateTensorEquiv (.of u))
            (ConjugateBimodule.of f'))) :=
        fun f' ↦ balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [add_tmul, map_add])
          (fun _ _ ↦ by simp [add_tmul, map_add]) (fun _ _ ↦ by simp)
      rw [hSplit, ConjugateBimodule.of_add, LinearEquiv.map_add, LinearMap.map_add,
        LinearEquiv.map_add, LinearMap.map_add]
      congr 1
      · rw [conjugateTensorEquiv_of_tmul, map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
        exact hAssoc f ((nablaE.braidingEquiv hσE).symm (nablaE e))
      · have h2 : ∀ v : BalancedTensorProduct k A F Ω,
            (nablaE.conjugate SΩ hSΩ hσE).braidingRight (ConjugateBimodule F)
              (tmul k A (.of e) (mapStarInvL SΩ (conjugateTensorEquiv (.of v)))) =
            mapStarInvL SΩ (assoc (map (conjugateTensorEquiv (E := E) (F := Ω)).toLinearMap
              LinearMap.id (fun a x ↦ conjugateTensorEquiv_smul_right a x) (fun _ _ ↦ rfl)
              (conjugateTensorEquiv (.of (map LinearMap.id
                (nablaE.braidingEquiv hσE).symm.toLinearMap (fun _ _ ↦ rfl)
                (fun a x ↦ nablaE.braidingEquiv_symm_smul_left hσE a x)
                (assoc (tmul k A v e))))))) :=
          balanced_eq_of_tmul _ _ (fun _ _ ↦ by simp [tmul_add, map_add])
            (fun _ _ ↦ by simp [add_tmul, map_add]) fun f' ω ↦ by
              simp only [conjugateTensorEquiv_of_tmul, map_tmul, LinearMap.id_apply,
                BimoduleLinearMap.coe_toLinearMap, SΩ.starInvMap_apply,
                BimoduleConnection.braidingRight_tmul, BimoduleConnection.conjugate_braiding_tmul,
                SΩ.starElem_starElem, assoc_tmul, LinearEquiv.coe_toLinearMap]
              exact hAssoc f' ((nablaE.braidingEquiv hσE).symm (tmul k A ω e))
        exact h2 ((nablaF.braidingEquiv hσF).symm (nablaF f))) z

/-- Double-bar compatibility of the bar functor on bimodule connections: the canonical isomorphism
`bb_E : E → E̿` is a morphism of bimodule connections. -/
theorem isConnectionHom_doubleConjugate {d : BimoduleDerivation k A Ω}
    (nablaE : BimoduleConnection d E) (SΩ : BimoduleStarObj k A Ω)
    (hSΩ : IsStarDifferentialCalculus d SΩ) (hσ : Function.Bijective nablaE.braiding) :
    IsConnectionHom nablaE
      ((nablaE.conjugate SΩ hSΩ hσ).conjugate SΩ hSΩ
        (nablaE.bijective_conjugate_braiding SΩ hSΩ hσ))
      (doubleConjugateHom (k := k) (A := A) (E := E)) := fun e ↦ by
  rw [doubleConjugateHom_apply, BimoduleConnection.conjugate_apply,
    BimoduleConnection.conjugate_apply, BimoduleConnection.braidingEquiv_conjugate_symm_apply,
    conjugateRightBraiding_starInv,
    show nablaE.braiding ((nablaE.braidingEquiv hσ).symm (nablaE e)) = nablaE e from
      (nablaE.braidingEquiv hσ).apply_symm_apply _]
  exact balanced_eq_of_tmul
    (fun w ↦ mapStarInvL SΩ (conjugateTensorEquiv (.of
      (mapStarInvR SΩ (conjugateTensorEquiv (.of w))))))
    (fun w ↦ map LinearMap.id (doubleConjugateHom (k := k) (A := A) (E := E)).toLinearMap _ _ w)
    (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp [map_add]) (fun _ _ ↦ by simp) (nablaE e)

end BarLemmas
end BarConnection

/-! ### Concrete star differential calculi and `[Nontrivial]` witnesses -/

section Witnesses

/-- The formal polynomial derivative calculus on `Polynomial k` over any commutative star ring `k`
is a star differential calculus with respect to `BimoduleStarObj.self`. -/
theorem isStarDifferentialCalculus_polynomialDerivative (k : Type u) [CommRing k] [StarRing k] :
    IsStarDifferentialCalculus (polynomialDerivativeBimoduleDerivation k)
      (BimoduleStarObj.self k (Polynomial k)) := fun p ↦ by
  rw [BimoduleStarObj.self_starElem, polynomialDerivativeBimoduleDerivation_apply,
    polynomialDerivativeBimoduleDerivation_apply]
  ext n
  rw [Polynomial.coeff_star, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    Polynomial.coeff_star, star_mul', star_add, star_natCast, star_one]

/-- The braiding of `BimoduleConnection.regular` is bijective for any derivation `d`. -/
theorem BimoduleConnection.bijective_regular_braiding {k : Type u} {A : Type v} {Ω : Type w}
    [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
    [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
    [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
    (d : BimoduleDerivation k A Ω) :
    Function.Bijective (BimoduleConnection.regular d).braiding := by
  have h : (BimoduleConnection.regular d).braiding =
      (rid k A Ω).symm.toLinearMap ∘ₗ (lid k A Ω).toLinearMap := hom_ext fun a ω ↦ by simp
  rw [h]; exact (rid k A Ω).symm.bijective.comp (lid k A Ω).bijective

private theorem ev_conjugate_regular_apply {k : Type u} {A : Type v}
    [CommRing k] [StarRing k] [Ring A] [StarRing A] [Algebra k A] [StarModule k A]
    (d : BimoduleDerivation k A A) (hd : IsStarDifferentialCalculus d (BimoduleStarObj.self k A))
    (a : A) :
    ((rid k A A).toLinearMap ∘ₗ
      map LinearMap.id (BimoduleStarObj.self k A).starInvMap.toLinearMap (fun _ _ ↦ rfl)
        (fun x y ↦ (BimoduleStarObj.self k A).starInvMap.map_smul_left x y))
      (((BimoduleConnection.regular d).conjugate (BimoduleStarObj.self k A) hd
        (BimoduleConnection.bijective_regular_braiding d)) (.of a)) = star (d a) := by
  have h1 : ((BimoduleConnection.regular d).braidingEquiv
      (BimoduleConnection.bijective_regular_braiding d)).symm
      ((BimoduleConnection.regular d) a) = tmul k A (1 : A) (d a) :=
    ((BimoduleConnection.regular d).braidingEquiv _).injective <| by
      rw [LinearEquiv.apply_symm_apply, BimoduleConnection.braidingEquiv_apply,
        BimoduleConnection.regular_braiding_tmul, BimoduleConnection.regular_apply, one_smul]
  rw [BimoduleConnection.conjugate_apply, h1, conjugateTensorEquiv_of_tmul, map_tmul]
  simp [BimoduleStarObj.self_starElem]

/-- Positive `[Nontrivial]` witness: the conjugate bimodule connection of
`BimoduleConnection.regular` on `Polynomial ℂ` evaluates nontrivially on `of (C I * X)`. -/
theorem conjugate_regular_complexPolynomial_ne_zero :
    ((BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation ℂ)).conjugate
      (BimoduleStarObj.self ℂ (Polynomial ℂ))
      (isStarDifferentialCalculus_polynomialDerivative ℂ)
      (BimoduleConnection.bijective_regular_braiding
        (polynomialDerivativeBimoduleDerivation ℂ)))
      (.of (Polynomial.C Complex.I * Polynomial.X)) ≠ 0 := by
  intro h
  have h0 := ev_conjugate_regular_apply (polynomialDerivativeBimoduleDerivation ℂ)
    (isStarDifferentialCalculus_polynomialDerivative ℂ) (Polynomial.C Complex.I * Polynomial.X)
  rw [h, map_zero] at h0
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0.symm
  simp [polynomialDerivativeBimoduleDerivation_apply] at hc

/-- Negative `[Nontrivial]` witness: when `(2 : k) ≠ 0`, negating `BimoduleStarObj.self` on
`Polynomial k` breaks star-compatibility with `polynomialDerivativeBimoduleDerivation k`. -/
theorem not_isStarDifferentialCalculus_negSelf_polynomialDerivative
    {k : Type u} [CommRing k] [StarRing k] (h2 : (2 : k) ≠ 0) :
    ¬ IsStarDifferentialCalculus (polynomialDerivativeBimoduleDerivation k)
      (BimoduleStarObj.self k (Polynomial k)).neg := by
  intro h
  have hX := h Polynomial.X
  rw [BimoduleStarObj.neg_starElem, BimoduleStarObj.self_starElem, Polynomial.star_X,
    polynomialDerivativeBimoduleDerivation_apply, Polynomial.derivative_X, star_one] at hX
  have hc := congrArg (fun p : Polynomial k ↦ p.coeff 0) hX
  simp only [Polynomial.coeff_neg, AddMonoidAlgebra.coeff_one_zero] at hc
  exact h2 (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact hc)

/-- Negative `[Nontrivial]` witness: multiplication by `X` on `Polynomial k` fails to intertwine
`BimoduleConnection.regular` with itself over any nontrivial commutative ring `k`. -/
theorem not_isConnectionHom_mulX_regular_polynomial {k : Type u} [CommRing k] [Nontrivial k] :
    ¬ IsConnectionHom
      (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k))
      (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k))
      ((BimoduleLinearMap.centralEquiv k (Polynomial k) (Polynomial k)).symm
        ⟨Polynomial.X, (mem_centralSubmodule_iff (k := k) (A := Polynomial k)
          (M := Polynomial k)).mpr fun a ↦ by
            simp [MulOpposite.smul_eq_mul_unop, mul_comm]⟩) := by
  intro h
  have h1 := h 1
  simp only [BimoduleLinearMap.centralEquiv_symm_apply, one_smul, BimoduleConnection.regular_apply,
    polynomialDerivativeBimoduleDerivation_apply, Polynomial.derivative_X,
    Polynomial.derivative_one, zero_tmul, map_zero] at h1
  have hrid := congrArg (rid k (Polynomial k) (Polynomial k)) h1
  simp at hrid

end Witnesses

end TauCeti
