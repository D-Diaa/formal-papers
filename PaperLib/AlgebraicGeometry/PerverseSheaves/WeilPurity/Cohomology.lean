module

public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# $\ell$-adic Cohomology Module Structure, Coefficient Extensions, and Degree `0`

This module equips Mathlib's pro-étale $\ell$-adic cohomology (`Scheme.EllAdicCohomology`) with
its canonical `ℤ_[ℓ]`-module structure, defines rational and algebraically closed coefficient
extensions `Scheme.EllAdicCohomologyQ` and `Scheme.EllAdicCohomologyAlgClosed`, proves vanishing on
empty schemes, and identifies degree-`0` cohomology with continuous `ℤ_[ℓ]`-valued functions and
with the coefficient ring over spectra of fields.

## Main declarations

* `AlgebraicGeometry.Scheme.ellAdicSheafSmul`,
  `AlgebraicGeometry.Scheme.instModulePadicIntEllAdicCohomology`,
  `AlgebraicGeometry.Scheme.smul_ellAdicCohomology_eq`
* `AlgebraicGeometry.Scheme.EllAdicCohomologyQ`,
  `AlgebraicGeometry.Scheme.EllAdicCohomologyAlgClosed`,
  `AlgebraicGeometry.Scheme.instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty`
* `AlgebraicGeometry.Scheme.ProEt.isTerminalMkId`,
  `AlgebraicGeometry.Scheme.ellAdicCohomologyZeroLinearEquiv`,
  `AlgebraicGeometry.Scheme.ellAdicCohomologyZeroSpecFieldLinearEquiv`,
  `AlgebraicGeometry.Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv`
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

section ModuleStructure

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Scalar multiplication by `a : ℤ_[ℓ]` on the pro-étale $\ell$-adic coefficient sheaf
`X.ellAdicSheaf ℓ`, acting on continuous maps `C(U, ℤ_[ℓ])` by pointwise multiplication. -/
@[expose] noncomputable def ellAdicSheafSmul (a : ℤ_[ℓ]) :
    X.ellAdicSheaf ℓ ⟶ X.ellAdicSheaf ℓ where
  hom :=
    { app U := AddCommGrpCat.ofHom
        { toFun (g : C(U.unop.left, ℤ_[ℓ])) := a • g
          map_zero' := smul_zero a
          map_add' g₁ g₂ := smul_add a g₁ g₂ }
      naturality _ _ _ := by ext (g : C(_, ℤ_[ℓ])); exact ContinuousMap.ext fun _ ↦ rfl }

/-- Applying `X.ellAdicSheafSmul ℓ a` to a section `g` over `U` yields pointwise scalar
multiplication `a • g`. -/
@[simp, grind =]
theorem ellAdicSheafSmul_hom_app_apply (a : ℤ_[ℓ]) (U : X.ProEtᵒᵖ)
    (g : C(U.unop.left, ℤ_[ℓ])) :
    ((X.ellAdicSheafSmul ℓ a).hom.app U) g = a • g := rfl

/-- Scalar multiplication by `0 : ℤ_[ℓ]` on `X.ellAdicSheaf ℓ` is the zero sheaf endomorphism. -/
@[simp, grind =]
theorem ellAdicSheafSmul_zero : X.ellAdicSheafSmul ℓ 0 = 0 := by
  ext U (g : C(U.unop.left, ℤ_[ℓ])); exact ContinuousMap.ext fun x ↦ zero_mul (g x)

/-- Scalar multiplication by `1 : ℤ_[ℓ]` on `X.ellAdicSheaf ℓ` is the identity endomorphism. -/
@[simp, grind =]
theorem ellAdicSheafSmul_one : X.ellAdicSheafSmul ℓ 1 = 𝟙 (X.ellAdicSheaf ℓ) := by
  ext U (g : C(U.unop.left, ℤ_[ℓ])); exact ContinuousMap.ext fun x ↦ one_mul (g x)

/-- Scalar multiplication on `X.ellAdicSheaf ℓ` is additive in the `ℤ_[ℓ]`-scalar. -/
@[simp, grind =]
theorem ellAdicSheafSmul_add (a b : ℤ_[ℓ]) :
    X.ellAdicSheafSmul ℓ (a + b) = X.ellAdicSheafSmul ℓ a + X.ellAdicSheafSmul ℓ b := by
  ext U (g : C(U.unop.left, ℤ_[ℓ])); exact ContinuousMap.ext fun x ↦ add_mul a b (g x)

/-- Scalar multiplication on `X.ellAdicSheaf ℓ` sends products in `ℤ_[ℓ]` to reversed composition
of sheaf endomorphisms. -/
@[simp, grind =]
theorem ellAdicSheafSmul_mul (a b : ℤ_[ℓ]) :
    X.ellAdicSheafSmul ℓ (a * b) = X.ellAdicSheafSmul ℓ b ≫ X.ellAdicSheafSmul ℓ a := by
  ext U (g : C(U.unop.left, ℤ_[ℓ])); exact ContinuousMap.ext fun x ↦ mul_assoc a b (g x)

private noncomputable abbrev uliftEllAdicSheaf : Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ)

private noncomputable abbrev uliftEllAdicSheafSmul (a : ℤ_[ℓ]) :
    uliftEllAdicSheaf X ℓ ⟶ uliftEllAdicSheaf X ℓ :=
  (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).map
    (X.ellAdicSheafSmul ℓ a)

private lemma uliftEllAdicSheafSmul_zero : uliftEllAdicSheafSmul X ℓ 0 = 0 := by
  ext U (g : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ]))
  exact ULift.ext (ContinuousMap.ext fun x ↦ zero_mul (g.down x))

private lemma uliftEllAdicSheafSmul_one :
    uliftEllAdicSheafSmul X ℓ 1 = 𝟙 (uliftEllAdicSheaf X ℓ) := by
  rw [uliftEllAdicSheafSmul, ellAdicSheafSmul_one, CategoryTheory.Functor.map_id]

private lemma uliftEllAdicSheafSmul_add (a b : ℤ_[ℓ]) :
    uliftEllAdicSheafSmul X ℓ (a + b) =
      uliftEllAdicSheafSmul X ℓ a + uliftEllAdicSheafSmul X ℓ b := by
  ext U (g : ULift.{u + 1} C(U.unop.left, ℤ_[ℓ]))
  exact ULift.ext (ContinuousMap.ext fun x ↦ add_mul a b (g.down x))

private lemma uliftEllAdicSheafSmul_mul (a b : ℤ_[ℓ]) :
    uliftEllAdicSheafSmul X ℓ (a * b) =
      uliftEllAdicSheafSmul X ℓ b ≫ uliftEllAdicSheafSmul X ℓ a := by
  rw [uliftEllAdicSheafSmul, ellAdicSheafSmul_mul, CategoryTheory.Functor.map_comp]

/-- Canonical `ℤ_[ℓ]`-module structure on `X.EllAdicCohomology ℓ n`, induced functorially from
scalar multiplication `X.ellAdicSheafSmul ℓ a` on the pro-étale coefficient sheaf. -/
noncomputable instance instModulePadicIntEllAdicCohomology (n : ℕ) :
    Module ℤ_[ℓ] (X.EllAdicCohomology ℓ n) :=
  let mkMod {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A]
      (P Q : A) (f : ℤ_[ℓ] → (Q ⟶ Q))
      (h0 : f 0 = 0) (h1 : f 1 = 𝟙 Q)
      (hadd : ∀ a b, f (a + b) = f a + f b)
      (hmul : ∀ a b, f (a * b) = f b ≫ f a) : Module ℤ_[ℓ] (Abelian.Ext P Q n) :=
    { smul a x := (Abelian.Ext.mk₀ (f a)).postcomp P (add_zero n) x
      one_smul x := by
        change x.comp (Abelian.Ext.mk₀ (f 1)) (add_zero n) = x
        rw [h1, Abelian.Ext.comp_mk₀_id]
      mul_smul a b x := by
        change x.comp (Abelian.Ext.mk₀ (f (a * b))) (add_zero n) =
          (x.comp (Abelian.Ext.mk₀ (f b)) (add_zero n)).comp (Abelian.Ext.mk₀ (f a)) (add_zero n)
        rw [hmul, ← Abelian.Ext.mk₀_comp_mk₀,
          Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n)]
      smul_zero a := map_zero ((Abelian.Ext.mk₀ (f a)).postcomp P (add_zero n))
      smul_add a x y := map_add ((Abelian.Ext.mk₀ (f a)).postcomp P (add_zero n)) x y
      add_smul a b x := by
        change x.comp (Abelian.Ext.mk₀ (f (a + b))) (add_zero n) =
          x.comp (Abelian.Ext.mk₀ (f a)) (add_zero n) +
          x.comp (Abelian.Ext.mk₀ (f b)) (add_zero n)
        rw [hadd, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
      zero_smul x := by
        change x.comp (Abelian.Ext.mk₀ (f 0)) (add_zero n) = 0
        rw [h0, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero] }
  mkMod
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ)))
    ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ))
    (fun a ↦ (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).map
      (X.ellAdicSheafSmul ℓ a))
    (by exact uliftEllAdicSheafSmul_zero X ℓ) (by exact uliftEllAdicSheafSmul_one X ℓ)
    (by exact uliftEllAdicSheafSmul_add X ℓ) (by exact uliftEllAdicSheafSmul_mul X ℓ)

/-- Action of `ℤ_[ℓ]` on `X.EllAdicCohomology ℓ n` via the sheaf endomorphism `ellAdicSheafSmul`. -/
theorem smul_ellAdicCohomology_eq (n : ℕ) (a : ℤ_[ℓ]) (x : X.EllAdicCohomology ℓ n) :
    a • x = Sheaf.H.map ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).map
      (X.ellAdicSheafSmul ℓ a)) n x := (rfl)

/-- Rational $\ell$-adic cohomology
$H^n(X, \mathbb{Q}_\ell) = \mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H^n(X, \mathbb{Z}_\ell)$. -/
@[expose] def EllAdicCohomologyQ (n : ℕ) : Type (u + 1) :=
  TensorProduct ℤ_[ℓ] ℚ_[ℓ] (X.EllAdicCohomology ℓ n)

/-- Definitional expansion of `AlgebraicGeometry.Scheme.EllAdicCohomologyQ`. -/
theorem EllAdicCohomologyQ_def (n : ℕ) :
    X.EllAdicCohomologyQ ℓ n = TensorProduct ℤ_[ℓ] ℚ_[ℓ] (X.EllAdicCohomology ℓ n) := rfl

/-- Additive group structure on rational $\ell$-adic cohomology `X.EllAdicCohomologyQ ℓ n`. -/
noncomputable instance instAddCommGroupEllAdicCohomologyQ (n : ℕ) :
    AddCommGroup (X.EllAdicCohomologyQ ℓ n) := TensorProduct.addCommGroup

/-- `ℚ_[ℓ]`-vector space structure on rational $\ell$-adic cohomology `X.EllAdicCohomologyQ ℓ n`. -/
noncomputable instance instModulePadicEllAdicCohomologyQ (n : ℕ) :
    Module ℚ_[ℓ] (X.EllAdicCohomologyQ ℓ n) := TensorProduct.leftModule

/-- Algebraically closed $\ell$-adic cohomology
$H^n(X, \overline{\mathbb{Q}}_\ell) = \overline{\mathbb{Q}}_\ell \otimes_{\mathbb{Z}_\ell}
H^n(X, \mathbb{Z}_\ell)$. -/
@[expose] def EllAdicCohomologyAlgClosed (n : ℕ) : Type (u + 1) :=
  TensorProduct ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (X.EllAdicCohomology ℓ n)

/-- Definitional expansion of `AlgebraicGeometry.Scheme.EllAdicCohomologyAlgClosed`. -/
theorem EllAdicCohomologyAlgClosed_def (n : ℕ) :
    X.EllAdicCohomologyAlgClosed ℓ n =
      TensorProduct ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (X.EllAdicCohomology ℓ n) := rfl

/-- Additive group structure on algebraically closed $\ell$-adic cohomology. -/
noncomputable instance instAddCommGroupEllAdicCohomologyAlgClosed (n : ℕ) :
    AddCommGroup (X.EllAdicCohomologyAlgClosed ℓ n) := TensorProduct.addCommGroup

/-- `AlgebraicClosure ℚ_[ℓ]`-vector space structure on `X.EllAdicCohomologyAlgClosed ℓ n`. -/
noncomputable instance instModuleAlgClosedEllAdicCohomologyAlgClosed (n : ℕ) :
    Module (AlgebraicClosure ℚ_[ℓ]) (X.EllAdicCohomologyAlgClosed ℓ n) := TensorProduct.leftModule

/-- Algebraically closed $\ell$-adic cohomology vanishes on any empty scheme. -/
instance instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty [IsEmpty X] (n : ℕ) :
    Subsingleton (X.EllAdicCohomologyAlgClosed ℓ n) := by
  change Subsingleton (TensorProduct ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (X.EllAdicCohomology ℓ n))
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    have hy : y = 0 := Subsingleton.elim y 0
    rw [hy, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end ModuleStructure

section DegreeZero

/-- The identity object `ProEt.mk (𝟙 X)` is terminal in the small pro-étale site `X.ProEt`. -/
def ProEt.isTerminalMkId (X : Scheme.{u}) : Limits.IsTerminal (ProEt.mk (𝟙 X)) :=
  @IsTerminal.ofUnique _ _ (ProEt.mk (𝟙 X)) fun U ↦
    { default := MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom) trivial
      uniq a := (ProEt.forget X).map_injective (by
        ext
        have hw : a.left ≫ 𝟙 X = U.hom := CategoryTheory.Over.w ((ProEt.forget X).map a)
        exact (Category.comp_id a.left).symm.trans hw) }

private noncomputable def linearEquivOfAddEquivDown
    {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e₀ : M ≃+ ULift N)
    (hsmul : ∀ (a : R) (x : M), ULift.down (e₀ (a • x)) = a • ULift.down (e₀ x)) :
    M ≃ₗ[R] N where
  toFun x := ULift.down (e₀ x)
  invFun g := e₀.symm (ULift.up g)
  left_inv x := e₀.symm_apply_apply x
  right_inv g := congrArg ULift.down (e₀.apply_symm_apply (ULift.up g))
  map_add' x y := congrArg ULift.down (e₀.map_add x y)
  map_smul' a x := hsmul a x

/-- Canonical `ℤ_[ℓ]`-linear isomorphism `X.EllAdicCohomology ℓ 0 ≃ₗ[ℤ_[ℓ]] C(X, ℤ_[ℓ])`
identifying degree-`0` $\ell$-adic cohomology with continuous `ℤ_[ℓ]`-valued functions on `X`. -/
noncomputable def ellAdicCohomologyZeroLinearEquiv (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    X.EllAdicCohomology ℓ 0 ≃ₗ[ℤ_[ℓ]] C(X, ℤ_[ℓ]) :=
  linearEquivOfAddEquivDown
    (Sheaf.H.equiv₀ (uliftEllAdicSheaf X ℓ) (ProEt.isTerminalMkId X))
    fun a x ↦ congrArg ULift.down
      (Sheaf.H.equiv₀_naturality (ProEt.isTerminalMkId X) (uliftEllAdicSheafSmul X ℓ a) x).symm

/-- Evaluation of `ellAdicCohomologyZeroLinearEquiv X ℓ` on `x` via `Sheaf.H.equiv₀` at the
terminal object `ProEt.isTerminalMkId X`. -/
theorem ellAdicCohomologyZeroLinearEquiv_apply (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    (x : X.EllAdicCohomology ℓ 0) :
    ellAdicCohomologyZeroLinearEquiv X ℓ x =
      ULift.down (Sheaf.H.equiv₀
        ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf ℓ))
        (ProEt.isTerminalMkId X) x) := (rfl)

/-- Over a field `Ω`, degree-`0` integral $\ell$-adic cohomology of `Spec (.of Ω)` is canonically
`ℤ_[ℓ]`-linearly isomorphic to `ℤ_[ℓ]`. -/
noncomputable def ellAdicCohomologyZeroSpecFieldLinearEquiv (Ω : Type u) [Field Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    (Spec (.of Ω)).EllAdicCohomology ℓ 0 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  let ePt : C(Spec (.of Ω), ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
    { toFun g := g pt
      invFun c := ContinuousMap.const (Spec (.of Ω)) c
      left_inv g := by ext x; rw [Subsingleton.elim x pt]; rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  (ellAdicCohomologyZeroLinearEquiv (Spec (.of Ω)) ℓ).trans ePt

private noncomputable def baseChangeLinearEquivSelf
    {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    {M : Type*} [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) :
    TensorProduct R A M ≃ₗ[A] A :=
  let eBase : TensorProduct R A M ≃ₗ[A] TensorProduct R A R :=
    LinearEquiv.ofLinearMap
      (e.toLinearMap.baseChange A)
      (e.symm.toLinearMap.baseChange A)
      (by rw [← LinearMap.baseChange_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id])
      (by rw [← LinearMap.baseChange_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id])
  let eRid : TensorProduct R A R ≃ₗ[A] A :=
    { toAddEquiv := (TensorProduct.rid R A).toAddEquiv
      map_smul' c x := by
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          change (TensorProduct.rid R A) ((c * a) ⊗ₜ[R] b) =
            c * (TensorProduct.rid R A) (a ⊗ₜ[R] b)
          simp only [TensorProduct.rid_tmul, Algebra.smul_def]
          exact mul_left_comm _ _ _
        | add x y hx hy =>
          change (TensorProduct.rid R A) (c • (x + y)) = c • (TensorProduct.rid R A) (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
  eBase.trans eRid

/-- Over a field `Ω`, degree-`0` algebraically closed $\ell$-adic cohomology of `Spec (.of Ω)` is
canonically `AlgebraicClosure ℚ_[ℓ]`-linearly isomorphic to `AlgebraicClosure ℚ_[ℓ]`. -/
noncomputable def ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv (Ω : Type u) [Field Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    (Spec (.of Ω)).EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      AlgebraicClosure ℚ_[ℓ] :=
  baseChangeLinearEquivSelf (AlgebraicClosure ℚ_[ℓ])
    (ellAdicCohomologyZeroSpecFieldLinearEquiv Ω ℓ)

end DegreeZero

end AlgebraicGeometry.Scheme
