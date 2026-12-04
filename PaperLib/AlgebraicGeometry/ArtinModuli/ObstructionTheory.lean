module

public import PaperLib.AlgebraicGeometry.ArtinModuli.LimitPreserving
public import PaperLib.AlgebraicGeometry.Deformation.InfinitesimalLifting
public import TauCeti.Algebra.Category.CommAlgCat.Fppf

/-!
# Infinitesimal Lifting, Artin Obstruction Theories, and Core Artin Moduli Axioms

This module formalizes square-zero extensions of commutative `R`-algebras
(`CommAlgCat.IsSquareZeroExt`) and their canonical lift-independent kernel modules
(`kerModule`, `kerModuleCat`, `kerMapOfSquare`),
trivial square-zero extensions and derivation tangent fibers (`trivSqZeroLiftEquivDerivation`),
functorial Artin obstruction theories (`ArtinObstructionTheory`, `ArtinObstructionComparison`) and
relative infinitesimal lifting existence/uniqueness criteria, the core algebraic Artin moduli
axioms (`CoreArtinAlgebraAxioms`), and positive/negative witnesses on `R[X]`, `A ↦ (ℕ → A)`, and
the non-reduced double-point algebra `R[X] ⧸ (X^2)`.

## Main declarations

* `CommAlgCat.IsSquareZeroExt`, `CommAlgCat.kerModule`, `CommAlgCat.kerModuleCat`,
  `CommAlgCat.kerMapOfSquare`, `CommAlgCat.trivSqZeroAlg`, `CommAlgCat.trivSqZeroFst`,
  `CommAlgCat.trivSqZeroInl`, `CommAlgCat.kerTrivSqZeroLinearEquiv`, and
  `CommAlgCat.trivSqZeroLiftEquivDerivation`.
* `TauCeti.Deformation.relativeLiftMap`, `TauCeti.Deformation.IsInfinitesimallySmoothAlong`,
  `TauCeti.Deformation.IsFormallySmoothElement`, `TauCeti.Deformation.ArtinObstructionTheory`,
  `TauCeti.Deformation.ArtinObstructionTheory.PreservesFinitePresentation`,
  `TauCeti.Deformation.ArtinObstructionComparison`,
  `TauCeti.Deformation.ArtinObstructionComparison.exists_relative_lift`,
  `TauCeti.Deformation.ArtinObstructionComparison.existsUnique_relative_lift`, and
  `TauCeti.Deformation.CoreArtinAlgebraAxioms`.
* `TauCeti.Deformation.coreArtinAlgebraAxioms_coyoneda_polyAlg`,
  `TauCeti.Deformation.not_coreArtinAlgebraAxioms_natTupleFunctor`,
  `TauCeti.Deformation.doublePointObstructionTheory`,
  `TauCeti.Deformation.preservesFinitePresentation_doublePointObstructionTheory`,
  `TauCeti.Deformation.obClass_id_doublePointAlg_ne_zero`, and
  `TauCeti.Deformation.not_isFormallySmoothElement_doublePointAlg`.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Polynomial TensorProduct

universe u v w

namespace CommAlgCat

section SquareZeroExtensions

variable {R : Type u} [CommRing R]

/-- A morphism `π : A' ⟶ A` in `CommAlgCat R` is a *square-zero extension* if `π` is surjective
and `RingHom.ker π ^ 2 = ⊥`. -/
def IsSquareZeroExt {A' A : CommAlgCat.{u} R} (π : A' ⟶ A) : Prop :=
  Function.Surjective π.hom ∧ RingHom.ker π.hom.toRingHom ^ 2 = ⊥

/-- Explicit formula for `IsSquareZeroExt`. -/
theorem isSquareZeroExt_def {A' A : CommAlgCat.{u} R} (π : A' ⟶ A) :
    IsSquareZeroExt π = (Function.Surjective π.hom ∧ RingHom.ker π.hom.toRingHom ^ 2 = ⊥) :=
  rfl

/-- Logical characterization of `IsSquareZeroExt`. -/
@[grind =]
theorem isSquareZeroExt_iff {A' A : CommAlgCat.{u} R} (π : A' ⟶ A) :
    IsSquareZeroExt π ↔ Function.Surjective π.hom ∧ RingHom.ker π.hom.toRingHom ^ 2 = ⊥ :=
  Iff.rfl

/-- Surjectivity of the underlying `R`-algebra homomorphism of a square-zero extension. -/
theorem IsSquareZeroExt.surjective {A' A : CommAlgCat.{u} R} {π : A' ⟶ A}
    (hπ : IsSquareZeroExt π) : Function.Surjective π.hom :=
  hπ.1

/-- Square-zero vanishing of the kernel ideal of a square-zero extension. -/
theorem IsSquareZeroExt.ker_sq_eq_bot {A' A : CommAlgCat.{u} R} {π : A' ⟶ A}
    (hπ : IsSquareZeroExt π) : RingHom.ker π.hom.toRingHom ^ 2 = ⊥ :=
  hπ.2

/-- Product of any two elements in the kernel of a square-zero extension is zero. -/
theorem IsSquareZeroExt.mul_eq_zero {A' A : CommAlgCat.{u} R} {π : A' ⟶ A}
    (hπ : IsSquareZeroExt π) {x y : A'}
    (hx : x ∈ RingHom.ker π.hom.toRingHom) (hy : y ∈ RingHom.ker π.hom.toRingHom) :
    x * y = 0 := by
  have hmem : x * y ∈ (⊥ : Ideal A') := by
    rw [← hπ.ker_sq_eq_bot, pow_two]
    exact Ideal.mul_mem_mul hx hy
  simpa using hmem

/-- Every identity morphism in `CommAlgCat R` is a square-zero extension. -/
theorem isSquareZeroExt_id (A : CommAlgCat.{u} R) : IsSquareZeroExt (𝟙 A) := by
  refine ⟨Function.surjective_id, ?_⟩
  have hker : RingHom.ker (𝟙 A : A ⟶ A).hom.toRingHom = ⊥ := by
    ext x
    exact Iff.rfl
  rw [hker, pow_two, Ideal.bot_mul]

/-- Canonical lift-independent `A`-module structure on `RingHom.ker π.hom.toRingHom` for a
square-zero extension `π : A' ⟶ A`, acting by `π(a') • x = a' * x`. -/
@[instance_reducible]
noncomputable def kerModule {A' A : CommAlgCat.{u} R} {π : A' ⟶ A}
    (hπ : IsSquareZeroExt π) : Module A (RingHom.ker π.hom.toRingHom) where
  smul a x := ⟨(hπ.surjective a).choose * x.1, by
    rw [RingHom.mem_ker, map_mul, show π.hom.toRingHom x.1 = 0 from x.2, mul_zero]⟩
  one_smul x := Subtype.ext <| by
    have h1 : π.hom ((hπ.surjective 1).choose - 1) = 0 := by
      rw [map_sub, (hπ.surjective 1).choose_spec, map_one, sub_self]
    have h0 := hπ.mul_eq_zero h1 x.2
    rwa [sub_mul, one_mul, sub_eq_zero] at h0
  mul_smul a b x := Subtype.ext <| by
    have hab : π.hom ((hπ.surjective (a * b)).choose -
        (hπ.surjective a).choose * (hπ.surjective b).choose) = 0 := by
      rw [map_sub, map_mul, (hπ.surjective (a * b)).choose_spec,
        (hπ.surjective a).choose_spec, (hπ.surjective b).choose_spec, sub_self]
    have h0 := hπ.mul_eq_zero hab x.2
    rwa [sub_mul, mul_assoc, sub_eq_zero] at h0
  smul_zero _ := Subtype.ext (mul_zero _)
  smul_add _ x y := Subtype.ext (mul_add _ x.1 y.1)
  add_smul a b x := Subtype.ext <| by
    have hab : π.hom ((hπ.surjective (a + b)).choose -
        ((hπ.surjective a).choose + (hπ.surjective b).choose)) = 0 := by
      rw [map_sub, map_add, (hπ.surjective (a + b)).choose_spec,
        (hπ.surjective a).choose_spec, (hπ.surjective b).choose_spec, sub_self]
    have h0 := hπ.mul_eq_zero hab x.2
    rwa [sub_mul, add_mul, sub_eq_zero] at h0
  zero_smul x := Subtype.ext <| hπ.mul_eq_zero (hπ.surjective 0).choose_spec x.2

/-- Lift-independent scalar multiplication formula `(π(a') • x).1 = a' * x.1` on `kerModule hπ`. -/
theorem kerModule_smul_coe {A' A : CommAlgCat.{u} R} {π : A' ⟶ A}
    (hπ : IsSquareZeroExt π) (a' : A') (x : RingHom.ker π.hom.toRingHom) :
    ((@SMul.smul A (RingHom.ker π.hom.toRingHom) (kerModule hπ).toSMul
      (π.hom a') x).1 : A') = a' * x.1 := by
  have hdiff : π.hom ((hπ.surjective (π.hom a')).choose - a') = 0 := by
    rw [map_sub, (hπ.surjective (π.hom a')).choose_spec, sub_self]
  have h0 := hπ.mul_eq_zero hdiff x.2
  rwa [sub_mul, sub_eq_zero] at h0

/-- Kernel of a square-zero extension `π : A' ⟶ A` packaged as an object of `ModuleCat A`. -/
noncomputable def kerModuleCat {A' A : CommAlgCat.{u} R} {π : A' ⟶ A}
    (hπ : IsSquareZeroExt π) : ModuleCat.{u} A :=
  let _ := kerModule hπ
  ModuleCat.of A (RingHom.ker π.hom.toRingHom)

/-- Induced `A₁`-linear morphism on square-zero kernel modules associated to a commutative square
`π₁ ≫ f = f' ≫ π₂` comparing two square-zero extensions over `f : A₁ ⟶ A₂`. -/
noncomputable def kerMapOfSquare {A'₁ A₁ A'₂ A₂ : CommAlgCat.{u} R}
    {π₁ : A'₁ ⟶ A₁} {π₂ : A'₂ ⟶ A₂} (hπ₁ : IsSquareZeroExt π₁) (hπ₂ : IsSquareZeroExt π₂)
    (f : A₁ ⟶ A₂) (f' : A'₁ ⟶ A'₂) (hsq : π₁ ≫ f = f' ≫ π₂) :
    kerModuleCat hπ₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj (kerModuleCat hπ₂) :=
  let _ := Module.compHom (kerModuleCat hπ₂) f.hom.toRingHom
  ModuleCat.ofHom (X := kerModuleCat hπ₁)
    (Y := (ModuleCat.restrictScalars f.hom.toRingHom).obj (kerModuleCat hπ₂))
    { toFun := fun x ↦ ⟨f'.hom x.1, by
        have hx : (f' ≫ π₂).hom x.1 = 0 := by
          rw [← hsq, CommAlgCat.hom_comp, AlgHom.comp_apply,
            show π₁.hom x.1 = 0 from x.2, map_zero]
        exact hx⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f'.hom x.1 y.1)
      map_smul' := fun a₁ x ↦ Subtype.ext <| by
        obtain ⟨a'₁, rfl⟩ := hπ₁.surjective a₁
        have hf : f.hom (π₁.hom a'₁) = π₂.hom (f'.hom a'₁) :=
          DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hsq) a'₁
        have hx₂ : (f' ≫ π₂).hom x.1 = 0 := by
          rw [← hsq, CommAlgCat.hom_comp, AlgHom.comp_apply,
            show π₁.hom x.1 = 0 from x.2, map_zero]
        change f'.hom ((@SMul.smul A₁ (RingHom.ker π₁.hom.toRingHom) (kerModule hπ₁).toSMul
            (π₁.hom a'₁) x).1) =
          (@SMul.smul A₂ (RingHom.ker π₂.hom.toRingHom) (kerModule hπ₂).toSMul
            (f.hom (π₁.hom a'₁)) ⟨f'.hom x.1, hx₂⟩).1
        rw [kerModule_smul_coe hπ₁ a'₁ x, map_mul, hf,
          kerModule_smul_coe hπ₂ (f'.hom a'₁) ⟨f'.hom x.1, hx₂⟩] }

/-- Underlying element formula for the induced kernel-module morphism `kerMapOfSquare`:
evaluating on `x ∈ ker π₁` yields `f'(x) ∈ ker π₂`. -/
@[grind =]
theorem kerMapOfSquare_apply_coe {A'₁ A₁ A'₂ A₂ : CommAlgCat.{u} R}
    {π₁ : A'₁ ⟶ A₁} {π₂ : A'₂ ⟶ A₂} (hπ₁ : IsSquareZeroExt π₁) (hπ₂ : IsSquareZeroExt π₂)
    (f : A₁ ⟶ A₂) (f' : A'₁ ⟶ A'₂) (hsq : π₁ ≫ f = f' ≫ π₂) (x : kerModuleCat hπ₁) :
    (((kerMapOfSquare hπ₁ hπ₂ f f' hsq).hom x : kerModuleCat hπ₂).1 : A'₂) = f'.hom x.1 :=
  rfl

section TrivSqZero

variable (A : CommAlgCat.{u} R) (M : Type u) [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- Trivial square-zero extension `A ⊕ M` packaged as an object of `CommAlgCat R`. -/
abbrev trivSqZeroAlg : CommAlgCat.{u} R :=
  CommAlgCat.of R (TrivSqZeroExt A M)

/-- First-projection morphism `A ⊕ M ⟶ A` in `CommAlgCat R`. -/
def trivSqZeroFst : trivSqZeroAlg A M ⟶ A :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A M)

/-- Explicit formula for `trivSqZeroFst`. -/
theorem trivSqZeroFst_def :
    trivSqZeroFst A M = CommAlgCat.ofHom (TrivSqZeroExt.fstHom R A M) :=
  rfl

/-- Evaluation of the first projection `trivSqZeroFst A M` returns `x.fst`. -/
@[simp, grind =]
theorem trivSqZeroFst_hom_apply (x : trivSqZeroAlg A M) :
    (trivSqZeroFst A M).hom x = x.fst :=
  rfl

/-- Zero-section inclusion `A ⟶ A ⊕ M` in `CommAlgCat R`. -/
def trivSqZeroInl : A ⟶ trivSqZeroAlg A M :=
  CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom R A M)

/-- Explicit formula for `trivSqZeroInl`. -/
theorem trivSqZeroInl_def :
    trivSqZeroInl A M = CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom R A M) :=
  rfl

/-- Evaluation of the zero-section inclusion `trivSqZeroInl A M` on `a : A` gives `inl a`. -/
@[simp, grind =]
theorem trivSqZeroInl_hom_apply (a : A) :
    (trivSqZeroInl A M).hom a = TrivSqZeroExt.inl a :=
  rfl

/-- The zero section `trivSqZeroInl` splits `trivSqZeroFst`. -/
@[simp, grind =]
theorem trivSqZeroInl_comp_trivSqZeroFst :
    trivSqZeroInl A M ≫ trivSqZeroFst A M = 𝟙 A :=
  CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ TrivSqZeroExt.fst_inl A a

/-- The projection `trivSqZeroFst A M : A ⊕ M ⟶ A` is a square-zero extension. -/
theorem isSquareZeroExt_trivSqZeroFst : IsSquareZeroExt (trivSqZeroFst A M) := by
  refine ⟨fun a ↦ ⟨TrivSqZeroExt.inl a, TrivSqZeroExt.fst_inl A a⟩, ?_⟩
  rw [pow_two, eq_bot_iff]
  rintro z hz
  refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_)
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  have hx' : x.fst = 0 := hx
  have hy' : y.fst = 0 := hy
  change x * y = 0
  ext <;> simp [hx', hy']

/-- On `trivSqZeroFst A M`, `kerModule` agrees with the standard `A`-module structure via `inl`. -/
theorem kerModule_trivSqZeroFst_eq :
    kerModule (isSquareZeroExt_trivSqZeroFst A M) =
      (inferInstance : Module A (RingHom.ker (trivSqZeroFst A M).hom.toRingHom)) := by
  refine Module.ext' _ _ fun a x ↦ Subtype.ext ?_
  have h1 := kerModule_smul_coe (isSquareZeroExt_trivSqZeroFst A M) (TrivSqZeroExt.inl a) x
  have hinl : (trivSqZeroFst A M).hom (TrivSqZeroExt.inl a) = a := TrivSqZeroExt.fst_inl A a
  rw [hinl] at h1
  exact h1.trans (Algebra.smul_def a x.1).symm

/-- Canonical `A`-linear isomorphism identifying `ker(trivSqZeroFst A M)` with `M`. -/
def kerTrivSqZeroLinearEquiv :
    RingHom.ker (trivSqZeroFst A M).hom.toRingHom ≃ₗ[A] M where
  toFun x := x.1.snd
  map_add' _ _ := rfl
  map_smul' a x := by
    have hx : x.1.fst = 0 := x.2
    change (a • x.1).snd = a • x.1.snd
    rw [Algebra.smul_def]
    change (TrivSqZeroExt.inl a * x.1).snd = a • x.1.snd
    simp [hx]
  invFun m := ⟨TrivSqZeroExt.inr m, TrivSqZeroExt.fst_inr A m⟩
  left_inv x := Subtype.ext <| by
    have hx : x.1.fst = 0 := x.2
    ext
    · exact (TrivSqZeroExt.fst_inr A x.1.snd).trans hx.symm
    · exact TrivSqZeroExt.snd_inr A x.1.snd
  right_inv m := TrivSqZeroExt.snd_inr A m

/-- Forward evaluation of `kerTrivSqZeroLinearEquiv A M`: extracts the `M`-component `x.1.snd`. -/
@[grind =]
theorem kerTrivSqZeroLinearEquiv_apply
    (x : RingHom.ker (trivSqZeroFst A M).hom.toRingHom) :
    kerTrivSqZeroLinearEquiv A M x = x.1.snd :=
  rfl

/-- Inverse evaluation of `kerTrivSqZeroLinearEquiv A M` coerced into `trivSqZeroAlg A M`
equals `TrivSqZeroExt.inr m`. -/
@[grind =]
theorem kerTrivSqZeroLinearEquiv_symm_coe (m : M) :
    ((kerTrivSqZeroLinearEquiv A M).symm m : trivSqZeroAlg A M) = TrivSqZeroExt.inr m :=
  rfl

/-- Relative tangent fiber identification: given an
`A`-point `u : B ⟶ A`, morphisms `f : B ⟶ trivSqZeroAlg A M` lifting `u` correspond bijectively to
`R`-derivations `Derivation R B M` (where `M` is viewed as a `B`-module via `u`). -/
def trivSqZeroLiftEquivDerivation {B : CommAlgCat.{u} R} (u : B ⟶ A) :
    {f : B ⟶ trivSqZeroAlg A M // f ≫ trivSqZeroFst A M = u} ≃
      @Derivation R B M _ _ _ _ (Module.compHom M u.hom.toRingHom) _ := by
  let _ : Algebra B A := u.hom.toRingHom.toAlgebra
  let _ : Module B M := Module.compHom M u.hom.toRingHom
  have : IsScalarTower R B M := IsScalarTower.of_algebraMap_smul fun r m ↦ by
    change (u.hom (algebraMap R B r)) • m = r • m
    rw [u.hom.commutes, algebraMap_smul]
  have : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact
    { toFun := fun ⟨f, hf⟩ ↦
        { toFun := fun b ↦ (f.hom b).snd
          map_add' := fun x y ↦ by
            change (f.hom (x + y)).snd = (f.hom x).snd + (f.hom y).snd
            rw [map_add]; rfl
          map_smul' := fun r b ↦ by
            change (f.hom (r • b)).snd = r • (f.hom b).snd
            rw [Algebra.smul_def, map_mul, f.hom.commutes]
            have hr : algebraMap R (TrivSqZeroExt A M) r =
                TrivSqZeroExt.inl (algebraMap R A r) := rfl
            rw [hr]; simp [algebraMap_smul]
          map_one_eq_zero' := by change (f.hom 1).snd = 0; rw [map_one]; rfl
          leibniz' := fun x y ↦ by
            change (f.hom (x * y)).snd = x • (f.hom y).snd + y • (f.hom x).snd
            rw [map_mul]
            have hx : (f.hom x).fst = u.hom x :=
              DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hf) x
            have hy : (f.hom y).fst = u.hom y :=
              DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hf) y
            change (f.hom x).fst • (f.hom y).snd +
                MulOpposite.op ((f.hom y).fst) • (f.hom x).snd =
              u.hom x • (f.hom y).snd + u.hom y • (f.hom x).snd
            rw [hx, hy, op_smul_eq_smul] }
      invFun := fun D ↦
        ⟨CommAlgCat.ofHom
          { toFun := fun b ↦ TrivSqZeroExt.inl (u.hom b) + TrivSqZeroExt.inr (D b)
            map_one' := by simp [TrivSqZeroExt.inl_one]
            map_mul' := fun x y ↦ by
              ext
              · simp
              · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
                  TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
                  TrivSqZeroExt.snd_inr, zero_add, D.leibniz x y, op_smul_eq_smul]
                rfl
            map_zero' := by simp
            map_add' := fun x y ↦ by ext <;> simp
            commutes' := fun r ↦ by
              have hr : algebraMap R (TrivSqZeroExt A M) r =
                  TrivSqZeroExt.inl (algebraMap R A r) := rfl
              rw [hr]; ext <;> simp [u.hom.commutes r, D.map_algebraMap r] },
          CommAlgCat.hom_ext <| AlgHom.ext fun b ↦ by
            change ((TrivSqZeroExt.inl (u.hom b) + TrivSqZeroExt.inr (D b) :
              TrivSqZeroExt A M).fst) = u.hom b
            simp⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| CommAlgCat.hom_ext <| AlgHom.ext fun b ↦ by
        have hb : (f.hom b).fst = u.hom b :=
          DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hf) b
        ext
        · simp [hb]
        · simp only [CommAlgCat.hom_ofHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add]
          rfl
      right_inv := fun D ↦ Derivation.ext fun b ↦ by
        change (TrivSqZeroExt.inl (u.hom b) + TrivSqZeroExt.inr (D b) :
          TrivSqZeroExt A M).snd = D b
        simp }

/-- Evaluation of the derivation corresponding to a lift `f : B ⟶ trivSqZeroAlg A M` of `u`
extracts the `M`-component `(f.1.hom b).snd`. -/
@[grind =]
theorem trivSqZeroLiftEquivDerivation_apply_apply {B : CommAlgCat.{u} R} (u : B ⟶ A)
    (f : {f : B ⟶ trivSqZeroAlg A M // f ≫ trivSqZeroFst A M = u}) (b : B) :
    trivSqZeroLiftEquivDerivation A M u f b = (f.1.hom b).snd :=
  rfl

/-- Evaluation of the lift `B ⟶ trivSqZeroAlg A M` attached to a derivation `D` sends `b : B`
to `TrivSqZeroExt.inl (u.hom b) + TrivSqZeroExt.inr (D b)`. -/
@[simp, grind =]
theorem trivSqZeroLiftEquivDerivation_symm_coe_apply {B : CommAlgCat.{u} R} (u : B ⟶ A)
    (D : @Derivation R B M _ _ _ _ (Module.compHom M u.hom.toRingHom) _) (b : B) :
    (((trivSqZeroLiftEquivDerivation A M u).symm D).1.hom b) =
      TrivSqZeroExt.inl (u.hom b) + TrivSqZeroExt.inr (D b) :=
  rfl

end TrivSqZero

end SquareZeroExtensions

end CommAlgCat

namespace TauCeti.Deformation

open _root_.CommAlgCat

section InfinitesimalSmoothnessAndObstructions

variable {R : Type u} [CommRing R]

/-- Canonical relative lifting map
`Hom_{Alg_R}(B, A') → Hom_{Alg_R}(B, A) ×_{F(A)} F(A')` associated to a family `ξ : F.obj B` and a
morphism `π : A' ⟶ A`. -/
def relativeLiftMap (F : CommAlgCat.{u} R ⥤ Type v) {B A' A : CommAlgCat.{u} R}
    (ξ : F.obj B) (π : A' ⟶ A)
    (u' : B ⟶ A') : {p : (B ⟶ A) × F.obj A' // F.map p.1 ξ = F.map π p.2} :=
  ⟨(u' ≫ π, F.map u' ξ), by simp⟩

/-- First component of `relativeLiftMap F ξ π u'` is the composite `u' ≫ π`. -/
@[simp, grind =]
theorem relativeLiftMap_coe_fst (F : CommAlgCat.{u} R ⥤ Type v) {B A' A : CommAlgCat.{u} R}
    (ξ : F.obj B) (π : A' ⟶ A) (u' : B ⟶ A') :
    (relativeLiftMap F ξ π u').1.1 = u' ≫ π :=
  rfl

/-- Second component of `relativeLiftMap F ξ π u'` is the pushed-forward family `F.map u' ξ`. -/
@[simp, grind =]
theorem relativeLiftMap_coe_snd (F : CommAlgCat.{u} R ⥤ Type v) {B A' A : CommAlgCat.{u} R}
    (ξ : F.obj B) (π : A' ⟶ A) (u' : B ⟶ A') :
    (relativeLiftMap F ξ π u').1.2 = F.map u' ξ :=
  rfl

/-- A presentation `ξ : F.obj B` is *infinitesimally smooth along `π : A' ⟶ A`* if the relative
lifting map `Hom_R(B, A') → Hom_R(B, A) ×_{F(A)} F(A')` is surjective. -/
def IsInfinitesimallySmoothAlong (F : CommAlgCat.{u} R ⥤ Type v) {B A' A : CommAlgCat.{u} R}
    (ξ : F.obj B) (π : A' ⟶ A) : Prop :=
  Function.Surjective (relativeLiftMap F ξ π)

/-- Explicit formula for `IsInfinitesimallySmoothAlong`. -/
theorem isInfinitesimallySmoothAlong_def (F : CommAlgCat.{u} R ⥤ Type v)
    {B A' A : CommAlgCat.{u} R} (ξ : F.obj B) (π : A' ⟶ A) :
    IsInfinitesimallySmoothAlong F ξ π = Function.Surjective (relativeLiftMap F ξ π) :=
  rfl

/-- Unfolded lifting characterization of `IsInfinitesimallySmoothAlong`. -/
@[grind =]
theorem isInfinitesimallySmoothAlong_iff (F : CommAlgCat.{u} R ⥤ Type v)
    {B A' A : CommAlgCat.{u} R} (ξ : F.obj B) (π : A' ⟶ A) :
    IsInfinitesimallySmoothAlong F ξ π ↔
      ∀ (u : B ⟶ A) (x' : F.obj A'), F.map u ξ = F.map π x' →
        ∃ u' : B ⟶ A', u' ≫ π = u ∧ F.map u' ξ = x' := by
  constructor
  · intro h u x' hux
    obtain ⟨u', hu'⟩ := h ⟨(u, x'), hux⟩
    exact ⟨u', congrArg (Prod.fst ∘ Subtype.val) hu', congrArg (Prod.snd ∘ Subtype.val) hu'⟩
  · rintro h ⟨⟨u, x'⟩, hux⟩
    obtain ⟨u', rfl, rfl⟩ := h u x' hux
    exact ⟨u', rfl⟩

/-- A presentation `ξ : F.obj B` is *formally smooth* if it is infinitesimally smooth along every
square-zero extension `π : A' ⟶ A` in `CommAlgCat R`. -/
def IsFormallySmoothElement (F : CommAlgCat.{u} R ⥤ Type v) {B : CommAlgCat.{u} R}
    (ξ : F.obj B) : Prop :=
  ∀ ⦃A' A : CommAlgCat.{u} R⦄ (π : A' ⟶ A),
    IsSquareZeroExt π → IsInfinitesimallySmoothAlong F ξ π

/-- Explicit formula for `IsFormallySmoothElement`. -/
theorem isFormallySmoothElement_def (F : CommAlgCat.{u} R ⥤ Type v) {B : CommAlgCat.{u} R}
    (ξ : F.obj B) :
    IsFormallySmoothElement F ξ =
      ∀ ⦃A' A : CommAlgCat.{u} R⦄ (π : A' ⟶ A),
        IsSquareZeroExt π → IsInfinitesimallySmoothAlong F ξ π :=
  rfl

/-- Logical characterization of `IsFormallySmoothElement F ξ` as infinitesimal smoothness along
every square-zero extension `π : A' ⟶ A`. -/
@[grind =]
theorem isFormallySmoothElement_iff (F : CommAlgCat.{u} R ⥤ Type v) {B : CommAlgCat.{u} R}
    (ξ : F.obj B) :
    IsFormallySmoothElement F ξ ↔
      ∀ ⦃A' A : CommAlgCat.{u} R⦄ (π : A' ⟶ A),
        IsSquareZeroExt π → IsInfinitesimallySmoothAlong F ξ π :=
  Iff.rfl

/-- An *Artin obstruction theory* on a covariant moduli functor `F : CommAlgCat R ⥤ Type v`
assigns to each `A` and `x₀ ∈ F(A)` an `A`-linear
obstruction module functor `obMod A x₀ : ModuleCat A ⥤ ModuleCat A`, base-change comparison maps
along `A₁ ⟶ A₂`, and an obstruction class `obClass hπ x₀ ∈ (obMod A x₀)(ker π)` for every
square-zero extension `π : A' ⟶ A`, satisfying exactness and square-zero functoriality. -/
structure ArtinObstructionTheory (F : CommAlgCat.{u} R ⥤ Type v) where
  /-- Obstruction module functor `M ↦ O_{x₀}(M)` for each `R`-algebra `A` and `x₀ ∈ F(A)`. -/
  obMod : (A : CommAlgCat.{u} R) → F.obj A → (ModuleCat.{u} A ⥤ ModuleCat.{u} A)
  /-- Canonical base-change comparison maps along `f : A₁ ⟶ A₂` and `φ : M₁ ⟶ f_* M₂`. -/
  baseChange : ∀ {A₁ A₂ : CommAlgCat.{u} R} (f : A₁ ⟶ A₂) (x₀ : F.obj A₁)
    (M₁ : ModuleCat.{u} A₁) (M₂ : ModuleCat.{u} A₂),
    (M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₂) →
      ((obMod A₁ x₀).obj M₁ ⟶
        (ModuleCat.restrictScalars f.hom.toRingHom).obj ((obMod A₂ (F.map f x₀)).obj M₂))
  /-- Obstruction class `ob_π(x₀) ∈ O_{x₀}(ker π)` attached to a square-zero extension `π`. -/
  obClass : ∀ {A' A : CommAlgCat.{u} R} {π : A' ⟶ A} (hπ : IsSquareZeroExt π) (x₀ : F.obj A),
    (obMod A x₀).obj (kerModuleCat hπ)
  /-- Exactness criterion: `ob_π(x₀) = 0` if and only if `x₀` lifts to `F(A')` along `π`. -/
  obClass_eq_zero_iff : ∀ {A' A : CommAlgCat.{u} R} {π : A' ⟶ A} (hπ : IsSquareZeroExt π)
    (x₀ : F.obj A), obClass hπ x₀ = 0 ↔ ∃ x' : F.obj A', F.map π x' = x₀
  /-- Functoriality under commutative squares `π₁ ≫ f = f' ≫ π₂` of square-zero extensions. -/
  map_obClass : ∀ {A'₁ A₁ A'₂ A₂ : CommAlgCat.{u} R} {π₁ : A'₁ ⟶ A₁} {π₂ : A'₂ ⟶ A₂}
    (hπ₁ : IsSquareZeroExt π₁) (hπ₂ : IsSquareZeroExt π₂) (f : A₁ ⟶ A₂) (f' : A'₁ ⟶ A'₂)
    (hsq : π₁ ≫ f = f' ≫ π₂) (x₀ : F.obj A₁),
    (baseChange f x₀ (kerModuleCat hπ₁) (kerModuleCat hπ₂) (kerMapOfSquare hπ₁ hπ₂ f f' hsq)).hom
      (obClass hπ₁ x₀) = obClass hπ₂ (F.map f x₀)

/-- Comparison of Artin obstruction theories along a natural transformation `η : F ⟶ G`. -/
@[ext]
structure ArtinObstructionComparison {F G : CommAlgCat.{u} R ⥤ Type v} (η : F ⟶ G)
    (OF : ArtinObstructionTheory F) (OG : ArtinObstructionTheory G) where
  /-- Natural transformation of obstruction module functors `O^F_{x₀} ⟶ O^G_{η_A(x₀)}`. -/
  mapOb : ∀ (A : CommAlgCat.{u} R) (x₀ : F.obj A),
    OF.obMod A x₀ ⟶ OG.obMod A (η.app A x₀)
  /-- Compatibility of `mapOb` with obstruction classes on square-zero extensions. -/
  map_obClass : ∀ {A' A : CommAlgCat.{u} R} {π : A' ⟶ A} (hπ : IsSquareZeroExt π)
    (x₀ : F.obj A),
    ((mapOb A x₀).app (kerModuleCat hπ)).hom (OF.obClass hπ x₀) =
      OG.obClass hπ (η.app A x₀)

/-- Fiber of `F.map π : F.obj A' → F.obj A` over a base element `x₀ : F.obj A`. -/
def SqZeroLiftFiber (F : CommAlgCat.{u} R ⥤ Type v) {A' A : CommAlgCat.{u} R}
    (π : A' ⟶ A) (x₀ : F.obj A) : Type v :=
  {x' : F.obj A' // F.map π x' = x₀}

/-- Induced map on square-zero lift fibers along a natural transformation `η : F ⟶ G`. -/
def sqZeroLiftFiberMap {F G : CommAlgCat.{u} R ⥤ Type v}
    (η : F ⟶ G) {A' A : CommAlgCat.{u} R} (π : A' ⟶ A) (x₀ : F.obj A) :
    SqZeroLiftFiber F π x₀ → SqZeroLiftFiber G π (η.app A x₀) :=
  fun ⟨x', hx'⟩ ↦ ⟨η.app A' x', by
    have hnat : G.map π (η.app A' x') = η.app A (F.map π x') :=
      (NatTrans.naturality_apply η π x').symm
    exact hnat.trans (congrArg (η.app A) hx')⟩

/-- Underlying value of `sqZeroLiftFiberMap η π x₀ x'` is `η.app A' x'.1`. -/
@[simp, grind =]
theorem sqZeroLiftFiberMap_coe {F G : CommAlgCat.{u} R ⥤ Type v}
    (η : F ⟶ G) {A' A : CommAlgCat.{u} R} (π : A' ⟶ A) (x₀ : F.obj A)
    (x' : SqZeroLiftFiber F π x₀) :
    (sqZeroLiftFiberMap η π x₀ x').1 = η.app A' x'.1 :=
  rfl

/-- Canonical `ObstructedTorsorHom` attached to an `ArtinObstructionComparison` and compatible
tangent actions on `SqZeroLiftFiber`. -/
@[simps]
noncomputable def ArtinObstructionComparison.toObstructedTorsorHom
    {F G : CommAlgCat.{u} R ⥤ Type v}
    {η : F ⟶ G} {OF : ArtinObstructionTheory F} {OG : ArtinObstructionTheory G}
    (C : ArtinObstructionComparison η OF OG)
    {A' A : CommAlgCat.{u} R} {π : A' ⟶ A} (hπ : IsSquareZeroExt π) (x₀ : F.obj A)
    (T₁F T₁G : Type*) [AddCommGroup T₁F] [Module A T₁F] [AddCommGroup T₁G] [Module A T₁G]
    [AddAction T₁F (SqZeroLiftFiber F π x₀)]
    [AddAction T₁G (SqZeroLiftFiber G π (η.app A x₀))]
    (dη : T₁F →ₗ[A] T₁G)
    (hequiv : ∀ (v : T₁F) (x' : SqZeroLiftFiber F π x₀),
      sqZeroLiftFiberMap η π x₀ (v +ᵥ x') = dη v +ᵥ sqZeroLiftFiberMap η π x₀ x') :
    ObstructedTorsorHom A T₁F T₁G
      (SqZeroLiftFiber F π x₀) (SqZeroLiftFiber G π (η.app A x₀))
      (OF.obClass hπ x₀) (OG.obClass hπ (η.app A x₀)) where
  mapLift := sqZeroLiftFiberMap η π x₀
  mapTangent := dη
  mapObstruction := ((C.mapOb A x₀).app (kerModuleCat hπ)).hom
  map_ob := C.map_obClass hπ x₀
  map_vadd := hequiv

/-- Surjectivity of `ObstructedTorsorHom.mapLift` from obstruction injectivity and tangent
surjectivity. -/
theorem ObstructedTorsorHom.surjective_mapLift {S : Type*} [Semiring S]
    {T₁ T₁' T₂ T₂' L L' : Type*}
    [AddCommGroup T₁] [Module S T₁] [AddCommGroup T₁'] [Module S T₁']
    [AddCommMonoid T₂] [Module S T₂] [AddCommMonoid T₂'] [Module S T₂']
    [AddAction T₁ L] [AddAction T₁' L'] {ob : T₂} {ob' : T₂'}
    [hL : IsObstructedAddTorsor T₁ L ob] [hL' : IsObstructedAddTorsor T₁' L' ob']
    (Φ : ObstructedTorsorHom S T₁ T₁' L L' ob ob')
    (hinj : Function.Injective Φ.mapObstruction)
    (hsurj : Function.Surjective Φ.mapTangent) :
    Function.Surjective Φ.mapLift := by
  intro y'
  have hob' : ob' = 0 := hL'.nonempty_iff_ob_eq_zero.mp ⟨y'⟩
  have hob : ob = 0 := (Φ.ob_eq_zero_iff_of_injective hinj).mpr hob'
  obtain ⟨x₀⟩ := hL.nonempty_iff_ob_eq_zero.mpr hob
  obtain ⟨w, hw⟩ := (hL'.bijective_vadd (Φ.mapLift x₀)).2 y'
  obtain ⟨v, rfl⟩ := hsurj w
  exact ⟨v +ᵥ x₀, (Φ.map_vadd v x₀).trans hw⟩

/-- **Artin's Relative Infinitesimal Lifting Criterion — Existence**: if the obstruction
comparison map
`O^F_{x₀}(ker π) → O^G_{η(x₀)}(ker π)` is injective and the tangent map `dη : T¹_F → T¹_G` is
surjective, then every `y' ∈ G(A')` lifting `η_A(x₀)` admits a lift `x' ∈ F(A')` of `x₀` satisfying
`η_{A'}(x') = y'`. -/
theorem ArtinObstructionComparison.exists_relative_lift
    {F G : CommAlgCat.{u} R ⥤ Type v}
    {η : F ⟶ G} {OF : ArtinObstructionTheory F} {OG : ArtinObstructionTheory G}
    (C : ArtinObstructionComparison η OF OG)
    {A' A : CommAlgCat.{u} R} {π : A' ⟶ A} (hπ : IsSquareZeroExt π) (x₀ : F.obj A)
    (T₁F T₁G : Type*) [AddCommGroup T₁F] [Module A T₁F] [AddCommGroup T₁G] [Module A T₁G]
    [AddAction T₁F (SqZeroLiftFiber F π x₀)]
    [AddAction T₁G (SqZeroLiftFiber G π (η.app A x₀))]
    [IsObstructedAddTorsor T₁F (SqZeroLiftFiber F π x₀) (OF.obClass hπ x₀)]
    [IsObstructedAddTorsor T₁G (SqZeroLiftFiber G π (η.app A x₀))
      (OG.obClass hπ (η.app A x₀))]
    (dη : T₁F →ₗ[A] T₁G)
    (hequiv : ∀ (v : T₁F) (x' : SqZeroLiftFiber F π x₀),
      sqZeroLiftFiberMap η π x₀ (v +ᵥ x') = dη v +ᵥ sqZeroLiftFiberMap η π x₀ x')
    (hinj : Function.Injective ((C.mapOb A x₀).app (kerModuleCat hπ)).hom)
    (hsurj : Function.Surjective dη)
    {y' : G.obj A'} (hy' : G.map π y' = η.app A x₀) :
    ∃ x' : F.obj A', F.map π x' = x₀ ∧ η.app A' x' = y' := by
  let Φ := C.toObstructedTorsorHom hπ x₀ T₁F T₁G dη hequiv
  obtain ⟨⟨x', hx'⟩, hmap⟩ := Φ.surjective_mapLift hinj hsurj ⟨y', hy'⟩
  exact ⟨x', hx', congrArg Subtype.val hmap⟩

/-- **Artin's Relative Infinitesimal Lifting Criterion — Uniqueness**: if in addition the tangent
map `dη : T¹_F → T¹_G` is
bijective, the relative lift `x' ∈ F(A')` over `x₀` and `y'` is unique. -/
theorem ArtinObstructionComparison.existsUnique_relative_lift
    {F G : CommAlgCat.{u} R ⥤ Type v}
    {η : F ⟶ G} {OF : ArtinObstructionTheory F} {OG : ArtinObstructionTheory G}
    (C : ArtinObstructionComparison η OF OG)
    {A' A : CommAlgCat.{u} R} {π : A' ⟶ A} (hπ : IsSquareZeroExt π) (x₀ : F.obj A)
    (T₁F T₁G : Type*) [AddCommGroup T₁F] [Module A T₁F] [AddCommGroup T₁G] [Module A T₁G]
    [AddAction T₁F (SqZeroLiftFiber F π x₀)]
    [AddAction T₁G (SqZeroLiftFiber G π (η.app A x₀))]
    [IsObstructedAddTorsor T₁F (SqZeroLiftFiber F π x₀) (OF.obClass hπ x₀)]
    [IsObstructedAddTorsor T₁G (SqZeroLiftFiber G π (η.app A x₀))
      (OG.obClass hπ (η.app A x₀))]
    (dη : T₁F →ₗ[A] T₁G)
    (hequiv : ∀ (v : T₁F) (x' : SqZeroLiftFiber F π x₀),
      sqZeroLiftFiberMap η π x₀ (v +ᵥ x') = dη v +ᵥ sqZeroLiftFiberMap η π x₀ x')
    (hinj : Function.Injective ((C.mapOb A x₀).app (kerModuleCat hπ)).hom)
    (hbij : Function.Bijective dη)
    {y' : G.obj A'} (hy' : G.map π y' = η.app A x₀) :
    ∃! x' : F.obj A', F.map π x' = x₀ ∧ η.app A' x' = y' := by
  let Φ := C.toObstructedTorsorHom hπ x₀ T₁F T₁G dη hequiv
  have hΦ : Φ.IsDeformationEquivalence := ⟨hbij, hinj⟩
  have hbijLift := hΦ.bijective_mapLift
  obtain ⟨⟨x', hx'⟩, hmap⟩ := hbijLift.2 ⟨y', hy'⟩
  refine ⟨x', ⟨hx', congrArg Subtype.val hmap⟩, fun x'' ⟨hx'', hmap''⟩ ↦ ?_⟩
  have heq : (⟨x'', hx''⟩ : SqZeroLiftFiber F π x₀) = ⟨x', hx'⟩ :=
    hbijLift.1 ((Subtype.ext hmap'').trans hmap.symm)
  exact congrArg Subtype.val heq

/-- An `ArtinObstructionTheory` on `F` *preserves finite presentation* if for every `R`-algebra
`A`, base point `x₀ ∈ F(A)`, and finitely presented `A`-module `M`, the obstruction module
`(O.obMod A x₀).obj M` is finitely presented over `A`. -/
def ArtinObstructionTheory.PreservesFinitePresentation {F : CommAlgCat.{u} R ⥤ Type v}
    (O : ArtinObstructionTheory F) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (x₀ : F.obj A) (M : ModuleCat.{u} A),
    Module.FinitePresentation A M → Module.FinitePresentation A ((O.obMod A x₀).obj M)

/-- Explicit formula for `ArtinObstructionTheory.PreservesFinitePresentation`. -/
theorem ArtinObstructionTheory.preservesFinitePresentation_def {F : CommAlgCat.{u} R ⥤ Type v}
    (O : ArtinObstructionTheory F) :
    O.PreservesFinitePresentation =
      ∀ (A : CommAlgCat.{u} R) (x₀ : F.obj A) (M : ModuleCat.{u} A),
        Module.FinitePresentation A M → Module.FinitePresentation A ((O.obMod A x₀).obj M) :=
  rfl

/-- Logical characterization of `ArtinObstructionTheory.PreservesFinitePresentation`. -/
@[grind =]
theorem ArtinObstructionTheory.preservesFinitePresentation_iff {F : CommAlgCat.{u} R ⥤ Type v}
    (O : ArtinObstructionTheory F) :
    O.PreservesFinitePresentation ↔
      ∀ (A : CommAlgCat.{u} R) (x₀ : F.obj A) (M : ModuleCat.{u} A),
        Module.FinitePresentation A M → Module.FinitePresentation A ((O.obMod A x₀).obj M) :=
  Iff.rfl

/-- **Core Algebraic Artin Moduli Axioms**: a covariant functor `F : CommAlgCat.{u} R ⥤ Type v`
satisfies the core algebraic Artin axioms if:
(1) `F` is an fppf sheaf on affine `R`-schemes `(CommAlgCat R)ᵒᵖ`,
(2) `F` is limit preserving (`CommAlgCat.IsLimitPreserving F`),
(3) `F` satisfies Rim–Schlessinger pullback homogeneity along square-zero extensions, and
(4) `F` admits a functorial `ArtinObstructionTheory` preserving finite presentation of modules. -/
structure CoreArtinAlgebraAxioms (F : CommAlgCat.{u} R ⥤ Type v) : Prop where
  /-- (1) Sheaf condition for the affine fppf topology on `(CommAlgCat R)ᵒᵖ`. -/
  isSheaf_fppf :
    Presieve.IsSheaf (TauCeti.CommAlgCat.fppfTopology R)
      ((opOpEquivalence (CommAlgCat.{u} R)).functor ⋙ F)
  /-- (2) Preservation of `u`-small filtered colimits of commutative `R`-algebras. -/
  isLimitPreserving : CommAlgCat.IsLimitPreserving F
  /-- (3) Rim–Schlessinger pullback homogeneity along square-zero extensions `π : A' ⟶ A`. -/
  preservesPullbacks_of_isSquareZeroExt :
    ∀ {A' A B : CommAlgCat.{u} R} (π : A' ⟶ A) (g : B ⟶ A),
      IsSquareZeroExt π → Nonempty (PreservesLimit (cospan g π) F)
  /-- (4) Existence of a functorial Artin obstruction theory preserving finite presentation. -/
  exists_obstructionTheory :
    ∃ O : ArtinObstructionTheory F, O.PreservesFinitePresentation

/-- Logical characterization of `CoreArtinAlgebraAxioms F` as the conjunction of the fppf sheaf
condition, limit preservation, square-zero pullback homogeneity, and existence of a
finite-presentation-preserving Artin obstruction theory. -/
@[grind =]
theorem coreArtinAlgebraAxioms_iff (F : CommAlgCat.{u} R ⥤ Type v) :
    CoreArtinAlgebraAxioms F ↔
      Presieve.IsSheaf (TauCeti.CommAlgCat.fppfTopology R)
        ((opOpEquivalence (CommAlgCat.{u} R)).functor ⋙ F) ∧
      CommAlgCat.IsLimitPreserving F ∧
      (∀ {A' A B : CommAlgCat.{u} R} (π : A' ⟶ A) (g : B ⟶ A),
        IsSquareZeroExt π → Nonempty (PreservesLimit (cospan g π) F)) ∧
      (∃ O : ArtinObstructionTheory F, O.PreservesFinitePresentation) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

end InfinitesimalSmoothnessAndObstructions

end TauCeti.Deformation


namespace TauCeti.Deformation

open _root_.CommAlgCat

section SmoothAndObstructedWitnesses

variable (R : Type u) [CommRing R]

/-- Polynomial algebra `R[X]` packaged as an object of `CommAlgCat R`. -/
noncomputable abbrev polyAlg : CommAlgCat.{u} R :=
  CommAlgCat.of R R[X]

/-- Terminal functor `CommAlgCat R ⥤ Type u` sending every `R`-algebra to `PUnit.{u + 1}`. -/
abbrev terminalAlgFunctor : CommAlgCat.{u} R ⥤ Type u :=
  (Functor.const (CommAlgCat.{u} R)).obj PUnit.{u + 1}

/-- For a presentation `B ⟶ *` of `terminalAlgFunctor R`, formal smoothness of the unique point
over `B` is equivalent to lifting every morphism `B ⟶ A` along all square-zero extensions. -/
theorem isFormallySmoothElement_terminalAlgFunctor_iff (B : CommAlgCat.{u} R) :
    IsFormallySmoothElement (terminalAlgFunctor R) (B := B) PUnit.unit ↔
      ∀ ⦃A' A : CommAlgCat.{u} R⦄ (π : A' ⟶ A), IsSquareZeroExt π →
        ∀ u : B ⟶ A, ∃ u' : B ⟶ A', u' ≫ π = u := by
  rw [isFormallySmoothElement_iff]
  constructor
  · intro h A' A π hπ u
    obtain ⟨u', hu', -⟩ :=
      (isInfinitesimallySmoothAlong_iff _ _ _).mp (h π hπ) u PUnit.unit rfl
    exact ⟨u', hu'⟩
  · intro h A' A π hπ
    rw [isInfinitesimallySmoothAlong_iff]
    intro u x' _
    obtain ⟨u', hu'⟩ := h π hπ u
    exact ⟨u', hu', PUnit.ext _ _⟩

/-- The polynomial algebra `polyAlg R = R[X]` is formally smooth over `R`. -/
theorem isFormallySmoothElement_polyAlg :
    IsFormallySmoothElement (terminalAlgFunctor R) (B := polyAlg R) PUnit.unit := by
  rw [isFormallySmoothElement_terminalAlgFunctor_iff]
  intro A' A π hπ u
  obtain ⟨a', ha'⟩ := hπ.surjective (u.hom (Polynomial.X : R[X]))
  refine ⟨CommAlgCat.ofHom (Polynomial.aeval a'), ?_⟩
  exact CommAlgCat.hom_ext (Polynomial.algHom_ext (by simpa using ha'))

/-- The affine-line functor `Hom_R(R[X], -)` satisfies all four `CoreArtinAlgebraAxioms` over any
commutative base ring `R`. -/
theorem coreArtinAlgebraAxioms_coyoneda_polyAlg :
    CoreArtinAlgebraAxioms (coyoneda.obj (Opposite.op (polyAlg R))) where
  isSheaf_fppf := by
    have hsub : (TauCeti.CommAlgCat.fppfTopology R).Subcanonical := inferInstance
    have hyon : Presieve.IsSheaf (TauCeti.CommAlgCat.fppfTopology R)
        (yoneda.obj (Opposite.op (polyAlg R))) :=
      hsub.isSheaf_of_isRepresentable (yoneda.obj (Opposite.op (polyAlg R)))
    refine Presieve.isSheaf_iso (TauCeti.CommAlgCat.fppfTopology R) ?_ hyon
    exact NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun f ↦ f.unop
          invFun := fun g ↦ g.op
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl)
  isLimitPreserving := inferInstance
  preservesPullbacks_of_isSquareZeroExt := fun _ _ _ ↦ ⟨inferInstance⟩
  exists_obstructionTheory := ⟨{
    obMod := fun A _ ↦ { obj := fun _ ↦ ModuleCat.of A PUnit.{u + 1}, map := fun _ ↦ 0 }
    baseChange := fun {A₁ A₂} f _ _ _ _ ↦
      let _ := Module.compHom (ModuleCat.of A₂ PUnit.{u + 1}) f.hom.toRingHom
      ModuleCat.ofHom (X := ModuleCat.of A₁ PUnit.{u + 1})
        (Y := (ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of A₂ PUnit.{u + 1}))
        { toFun := fun _ ↦ PUnit.unit, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    obClass := fun _ _ ↦ (0 : PUnit.{u + 1})
    obClass_eq_zero_iff := fun hπ x₀ ↦ by
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      obtain ⟨a', ha'⟩ := hπ.surjective (x₀.hom Polynomial.X)
      exact ⟨CommAlgCat.ofHom (Polynomial.aeval a'),
        CommAlgCat.hom_ext (Polynomial.algHom_ext (by simpa using ha'))⟩
    map_obClass := fun _ _ _ _ _ _ ↦ rfl },
    fun A _ _ _ ↦ by change Module.FinitePresentation A PUnit.{u + 1}; infer_instance⟩

/-- Negative `[Nontrivial]` witness for `CoreArtinAlgebraAxioms`: over any nontrivial commutative
ring `R`, the countable-tuple functor `CommAlgCat.natTupleFunctor R` (`A ↦ (ℕ → A)`) fails
`CoreArtinAlgebraAxioms` because it is not limit preserving. -/
theorem not_coreArtinAlgebraAxioms_natTupleFunctor [Nontrivial R] :
    ¬ CoreArtinAlgebraAxioms (CommAlgCat.natTupleFunctor R) :=
  fun h ↦ CommAlgCat.not_isLimitPreserving_natTupleFunctor R h.isLimitPreserving

/-- Non-reduced double-point algebra `R[X] ⧸ (X^2)` in `CommAlgCat R`. -/
noncomputable abbrev doublePointAlg : CommAlgCat.{u} R :=
  CommAlgCat.of R (R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ 2})

/-- Non-reduced triple-point algebra `R[X] ⧸ (X^3)` in `CommAlgCat R`. -/
noncomputable abbrev triplePointAlg : CommAlgCat.{u} R :=
  CommAlgCat.of R (R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ 3})

/-- Canonical reduction `R[X] ⧸ (X^3) ⟶ R[X] ⧸ (X^2)` in `CommAlgCat R`. -/
noncomputable def tripleToDoubleExt : triplePointAlg R ⟶ doublePointAlg R :=
  CommAlgCat.ofHom (Ideal.Quotient.factorₐ R
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr ⟨(Polynomial.X : R[X]), by ring⟩))))

/-- `tripleToDoubleExt R : R[X] ⧸ (X^3) ⟶ R[X] ⧸ (X^2)` is a square-zero extension. -/
theorem isSquareZeroExt_tripleToDoubleExt : IsSquareZeroExt (tripleToDoubleExt R) := by
  refine ⟨Ideal.Quotient.factor_surjective
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr ⟨(Polynomial.X : R[X]), by ring⟩))), ?_⟩
  rw [pow_two, eq_bot_iff]
  intro z hz
  refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_)
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(Polynomial.X : R[X]) ^ 3}) x
  obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(Polynomial.X : R[X]) ^ 3}) y
  have hpx : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) px = 0 := hx
  have hpy : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) py = 0 := hy
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hpx hpy
  obtain ⟨qx, rfl⟩ := hpx
  obtain ⟨qy, rfl⟩ := hpy
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 3})
    (Polynomial.X ^ 2 * qx * (Polynomial.X ^ 2 * qy)) ∈ (⊥ : Ideal (triplePointAlg R))
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨Polynomial.X * qx * qy, by ring⟩

/-- Distinguished square-zero generator `X̄` of `doublePointAlg R = R[X] ⧸ (X^2)`. -/
noncomputable def doublePointGen : doublePointAlg R :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) Polynomial.X

/-- The generator `doublePointGen R` of `doublePointAlg R = R[X] ⧸ (X^2)` squares to zero. -/
@[simp, grind =]
theorem doublePointGen_sq : doublePointGen R ^ 2 = 0 := by
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) (Polynomial.X ^ 2) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- Universal property of `doublePointAlg R`: `R`-algebra morphisms `doublePointAlg R ⟶ A`
correspond bijectively to square-zero elements `{e : A // e ^ 2 = 0}`. -/
noncomputable def doublePointHomEquiv (A : CommAlgCat.{u} R) :
    (doublePointAlg R ⟶ A) ≃ {e : A // e ^ 2 = 0} where
  toFun φ := ⟨φ.hom (doublePointGen R), by rw [← map_pow, doublePointGen_sq, map_zero]⟩
  invFun e := CommAlgCat.ofHom (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : R[X]) ^ 2})
    (Polynomial.aeval e.1) (fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [e.2]))
  left_inv φ := CommAlgCat.hom_ext <| Ideal.Quotient.algHom_ext R <| Polynomial.algHom_ext <| by
    change (Polynomial.aeval (φ.hom (doublePointGen R))) Polynomial.X = φ.hom (doublePointGen R)
    exact Polynomial.aeval_X _
  right_inv e := Subtype.ext <| by
    change Polynomial.aeval e.1 Polynomial.X = e.1
    exact Polynomial.aeval_X e.1

/-- Forward evaluation of `doublePointHomEquiv R A` sends `φ` to `φ.hom (doublePointGen R)`. -/
@[simp, grind =]
theorem doublePointHomEquiv_apply_val (A : CommAlgCat.{u} R) (φ : doublePointAlg R ⟶ A) :
    (doublePointHomEquiv R A φ).1 = φ.hom (doublePointGen R) :=
  rfl

/-- The morphism `(doublePointHomEquiv R A).symm e` maps `doublePointGen R` to `e.1`. -/
@[simp, grind =]
theorem doublePointHomEquiv_symm_apply_doublePointGen (A : CommAlgCat.{u} R)
    (e : {e : A // e ^ 2 = 0}) :
    ((doublePointHomEquiv R A).symm e).hom (doublePointGen R) = e.1 :=
  Polynomial.aeval_X e.1

/-- Obstruction module functor `M ↦ M ⧸ (2 * x₀(X̄)) • M` for `Hom_R(R[X] ⧸ (X^2), -)`. -/
noncomputable def doublePointObMod (A : CommAlgCat.{u} R)
    (x₀ : (coyoneda.obj (Opposite.op (doublePointAlg R))).obj A) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj M :=
    ModuleCat.of A (M ⧸ LinearMap.range (LinearMap.lsmul A M (2 * x₀.hom (doublePointGen R))))
  map g := ModuleCat.ofHom <| Submodule.mapQ _ _ g.hom <| by
    rintro _ ⟨m, rfl⟩
    exact ⟨g.hom m, (g.hom.map_smul _ m).symm⟩
  map_id _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl

/-- Base-change comparison maps for `doublePointObMod`. -/
noncomputable def doublePointBaseChange
    {A₁ A₂ : CommAlgCat.{u} R} (f : A₁ ⟶ A₂)
    (x₀ : (coyoneda.obj (Opposite.op (doublePointAlg R))).obj A₁)
    (M₁ : ModuleCat.{u} A₁) (M₂ : ModuleCat.{u} A₂)
    (φ : M₁ ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M₂) :
    (doublePointObMod R A₁ x₀).obj M₁ ⟶
      (ModuleCat.restrictScalars f.hom.toRingHom).obj
        ((doublePointObMod R A₂ ((coyoneda.obj (Opposite.op (doublePointAlg R))).map f x₀)).obj
          M₂) :=
  let e₁ : A₁ := x₀.hom (doublePointGen R)
  let e₂ : A₂ := (x₀ ≫ f).hom (doublePointGen R)
  let P₁ := LinearMap.range (LinearMap.lsmul A₁ M₁ (2 * e₁))
  let P₂ := LinearMap.range (LinearMap.lsmul A₂ M₂ (2 * e₂))
  let _ := Module.compHom ((doublePointObMod R A₂ (x₀ ≫ f)).obj M₂) f.hom.toRingHom
  let _ := Module.compHom M₂ f.hom.toRingHom
  let ψ : M₁ →+ M₂ := φ.hom.toAddMonoidHom
  ModuleCat.ofHom (X := (doublePointObMod R A₁ x₀).obj M₁)
    (Y := (ModuleCat.restrictScalars f.hom.toRingHom).obj
      ((doublePointObMod R A₂ (x₀ ≫ f)).obj M₂))
    { toFun := Quot.lift (fun m₁ : M₁ ↦ Submodule.Quotient.mk (p := P₂) (ψ m₁)) <| by
        intro a b hab
        obtain ⟨m, hm⟩ := (Submodule.quotientRel_def P₁).mp hab
        apply (Submodule.Quotient.eq P₂).mpr
        rw [← map_sub ψ, ← hm]
        have h1 : ψ ((2 * e₁) • m) = f.hom (2 * e₁) • ψ m := φ.hom.map_smul (2 * e₁) m
        have he : f.hom (2 * e₁) = 2 * e₂ := by rw [map_mul, map_ofNat]; rfl
        exact ⟨ψ m, by rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, h1, he]⟩
      map_add' := fun x y ↦ by
        obtain ⟨mx, rfl⟩ := Submodule.Quotient.mk_surjective P₁ x
        obtain ⟨my, rfl⟩ := Submodule.Quotient.mk_surjective P₁ y
        change Submodule.Quotient.mk (p := P₂) (ψ (mx + my)) =
          Submodule.Quotient.mk (p := P₂) (ψ mx) + Submodule.Quotient.mk (p := P₂) (ψ my)
        rw [map_add]; rfl
      map_smul' := fun a₁ x ↦ by
        obtain ⟨mx, rfl⟩ := Submodule.Quotient.mk_surjective P₁ x
        change Submodule.Quotient.mk (p := P₂) (ψ (a₁ • mx)) =
          f.hom a₁ • Submodule.Quotient.mk (p := P₂) (ψ mx)
        have h1 : ψ (a₁ • mx) = f.hom a₁ • ψ mx := φ.hom.map_smul a₁ mx
        rw [h1]; rfl }

/-- Explicit functorial `ArtinObstructionTheory` on `Hom_R(R[X] ⧸ (X^2), -)` assigning to each
`x₀ : doublePointAlg R ⟶ A` and square-zero extension `π : A' ⟶ A` the residue class of `e'^2` in
`ker(π) ⧸ (2 * x₀(X̄)) • ker(π)` for any lift `e' ∈ A'` of `x₀(X̄)`. -/
noncomputable def doublePointObstructionTheory :
    ArtinObstructionTheory (coyoneda.obj (Opposite.op (doublePointAlg R))) where
  obMod := doublePointObMod R
  baseChange := doublePointBaseChange R
  obClass {_ A π} hπ x₀ :=
    let e : A := x₀.hom (doublePointGen R)
    let e' := (hπ.surjective e).choose
    have he' : e' ^ 2 ∈ RingHom.ker π.hom.toRingHom := by
      rw [RingHom.mem_ker]
      change π.hom (e' ^ 2) = 0
      rw [map_pow, (hπ.surjective e).choose_spec, ← map_pow, doublePointGen_sq, map_zero]
    Submodule.Quotient.mk
      (p := LinearMap.range (LinearMap.lsmul A (kerModuleCat hπ) (2 * e)))
      (⟨e' ^ 2, he'⟩ : kerModuleCat hπ)
  obClass_eq_zero_iff {A' A π} hπ x₀ := by
    let e : A := x₀.hom (doublePointGen R)
    let e' : A' := (hπ.surjective e).choose
    have he'_map : π.hom e' = e := (hπ.surjective e).choose_spec
    have he' : e' ^ 2 ∈ RingHom.ker π.hom.toRingHom := by
      rw [RingHom.mem_ker]
      change π.hom (e' ^ 2) = 0
      rw [map_pow, he'_map, ← map_pow, doublePointGen_sq, map_zero]
    let P := LinearMap.range (LinearMap.lsmul A (kerModuleCat hπ) (2 * e))
    let u₀ : kerModuleCat hπ := ⟨e' ^ 2, he'⟩
    change Submodule.Quotient.mk (p := P) u₀ = 0 ↔ ∃ x' : doublePointAlg R ⟶ A', x' ≫ π = x₀
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨k, hk⟩
      have hk_coe : 2 * e' * k.1 = e' ^ 2 := by
        have hmap : π.hom (2 * e') = 2 * e := by rw [map_mul, map_ofNat, he'_map]
        have hsmul := kerModule_smul_coe hπ (2 * e') k
        rw [hmap] at hsmul
        exact hsmul.symm.trans (congrArg Subtype.val hk)
      have hksq : k.1 * k.1 = 0 := hπ.mul_eq_zero k.2 k.2
      have hlift_sq : (e' - k.1) ^ 2 = 0 := by
        have hring : (e' - k.1) ^ 2 = e' ^ 2 - 2 * e' * k.1 + k.1 * k.1 := by ring
        rw [hring, hk_coe, sub_self, zero_add, hksq]
      let x' : doublePointAlg R ⟶ A' := (doublePointHomEquiv R A').symm ⟨e' - k.1, hlift_sq⟩
      refine ⟨x', (doublePointHomEquiv R A).injective (Subtype.ext ?_)⟩
      have hx' : x'.hom (doublePointGen R) = e' - k.1 :=
        congrArg Subtype.val ((doublePointHomEquiv R A').apply_symm_apply ⟨e' - k.1, hlift_sq⟩)
      change π.hom (x'.hom (doublePointGen R)) = e
      rw [hx', map_sub, he'_map, show π.hom k.1 = 0 from k.2, sub_zero]
    · rintro ⟨x', hx'⟩
      let e₁' : A' := x'.hom (doublePointGen R)
      have he₁'_sq : e₁' ^ 2 = 0 := by rw [← map_pow, doublePointGen_sq, map_zero]
      have he₁'_map : π.hom e₁' = e := by
        change (x' ≫ π).hom (doublePointGen R) = x₀.hom (doublePointGen R)
        rw [hx']
      have hdiff_mem : e' - e₁' ∈ RingHom.ker π.hom.toRingHom := by
        rw [RingHom.mem_ker]
        change π.hom (e' - e₁') = 0
        rw [map_sub, he'_map, he₁'_map, sub_self]
      let k : kerModuleCat hπ := ⟨e' - e₁', hdiff_mem⟩
      refine ⟨k, Subtype.ext ?_⟩
      have hmap : π.hom (2 * e') = 2 * e := by rw [map_mul, map_ofNat, he'_map]
      have hsmul := kerModule_smul_coe hπ (2 * e') k
      rw [hmap] at hsmul
      change ((@SMul.smul A (RingHom.ker π.hom.toRingHom) (kerModule hπ).toSMul
        (2 * e) k).1 : A') = e' ^ 2
      have hksq : (e' - e₁') * (e' - e₁') = 0 := hπ.mul_eq_zero hdiff_mem hdiff_mem
      have hring : 2 * e' * (e' - e₁') = e' ^ 2 - e₁' ^ 2 + (e' - e₁') * (e' - e₁') := by ring
      rw [hsmul, hring, he₁'_sq, sub_zero, hksq, add_zero]
  map_obClass {A'₁ A₁ A'₂ A₂ π₁ π₂} hπ₁ hπ₂ f f' hsq x₀ := by
    let e₁ : A₁ := x₀.hom (doublePointGen R)
    let e₂ : A₂ := (x₀ ≫ f).hom (doublePointGen R)
    let e'₁ : A'₁ := (hπ₁.surjective e₁).choose
    let e'₂ : A'₂ := (hπ₂.surjective e₂).choose
    have he'₁_map : π₁.hom e'₁ = e₁ := (hπ₁.surjective e₁).choose_spec
    have he'₂_map : π₂.hom e'₂ = e₂ := (hπ₂.surjective e₂).choose_spec
    let P₂ := LinearMap.range (LinearMap.lsmul A₂ (kerModuleCat hπ₂) (2 * e₂))
    apply (Submodule.Quotient.eq P₂).mpr
    have hf'_map : π₂.hom (f'.hom e'₁) = e₂ := by
      have hcomm : π₂.hom (f'.hom e'₁) = f.hom (π₁.hom e'₁) :=
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hsq) e'₁).symm
      rw [hcomm, he'₁_map]; rfl
    have hdiff_mem : f'.hom e'₁ - e'₂ ∈ RingHom.ker π₂.hom.toRingHom := by
      rw [RingHom.mem_ker]
      change π₂.hom (f'.hom e'₁ - e'₂) = 0
      rw [map_sub, hf'_map, he'₂_map, sub_self]
    let k : kerModuleCat hπ₂ := ⟨f'.hom e'₁ - e'₂, hdiff_mem⟩
    refine ⟨k, Subtype.ext ?_⟩
    have hmap : π₂.hom (2 * e'₂) = 2 * e₂ := by rw [map_mul, map_ofNat, he'₂_map]
    have hsmul := kerModule_smul_coe hπ₂ (2 * e'₂) k
    rw [hmap] at hsmul
    change ((@SMul.smul A₂ (RingHom.ker π₂.hom.toRingHom) (kerModule hπ₂).toSMul
      (2 * e₂) k).1 : A'₂) = f'.hom (e'₁ ^ 2) - e'₂ ^ 2
    have hksq : (f'.hom e'₁ - e'₂) * (f'.hom e'₁ - e'₂) = 0 :=
      hπ₂.mul_eq_zero hdiff_mem hdiff_mem
    have hring : 2 * e'₂ * (f'.hom e'₁ - e'₂) =
        (f'.hom e'₁) ^ 2 - e'₂ ^ 2 - (f'.hom e'₁ - e'₂) * (f'.hom e'₁ - e'₂) := by ring
    rw [hsmul, map_pow, hring, hksq, sub_zero]

/-- **Obstructed Square-Zero Lifting Witness**: over any
nontrivial commutative ring `R`, the identity morphism `𝟙 (doublePointAlg R)` on `R[X] ⧸ (X^2)` has
nonzero Artin obstruction class along `R[X] ⧸ (X^3) ⟶ R[X] ⧸ (X^2)`. -/
theorem obClass_id_doublePointAlg_ne_zero [Nontrivial R] :
    (doublePointObstructionTheory R).obClass (isSquareZeroExt_tripleToDoubleExt R)
      (𝟙 (doublePointAlg R)) ≠ 0 := by
  rw [Ne, (doublePointObstructionTheory R).obClass_eq_zero_iff]
  rintro ⟨σ, hσ⟩
  have hσ' : σ ≫ tripleToDoubleExt R = 𝟙 (doublePointAlg R) := hσ
  let t : triplePointAlg R := σ.hom (doublePointGen R)
  have ht_sq : t ^ 2 = 0 := by rw [← map_pow, doublePointGen_sq, map_zero]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(Polynomial.X : R[X]) ^ 3}) t
  have hproj : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) p = doublePointGen R := by
    have h1 : (tripleToDoubleExt R).hom t = doublePointGen R := by
      change (σ ≫ tripleToDoubleExt R).hom (doublePointGen R) = doublePointGen R
      rw [hσ']; rfl
    rwa [← hp] at h1
  have hdiff : p - Polynomial.X ∈ Ideal.span {(Polynomial.X : R[X]) ^ 2} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact sub_eq_zero.mpr hproj
  rw [Ideal.mem_span_singleton] at hdiff
  obtain ⟨q, hq⟩ := hdiff
  have hp_eq : p = Polynomial.X + Polynomial.X ^ 2 * q := eq_add_of_sub_eq' hq
  have hp_sq : p ^ 2 ∈ Ideal.span {(Polynomial.X : R[X]) ^ 3} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hp, ht_sq]
  rw [Ideal.mem_span_singleton, hp_eq] at hp_sq
  obtain ⟨r, hr⟩ := hp_sq
  have hc2 := congrArg (fun f : R[X] ↦ f.coeff 2) hr
  have hlhs : ((Polynomial.X + Polynomial.X ^ 2 * q) ^ 2).coeff 2 = (1 : R) := by
    have hexp : (Polynomial.X + Polynomial.X ^ 2 * q) ^ 2 =
        Polynomial.X ^ 2 + Polynomial.X ^ 3 * (2 * q + Polynomial.X * q ^ 2) := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul']; simp
  have hrhs : (Polynomial.X ^ 3 * r).coeff 2 = (0 : R) := by
    rw [Polynomial.coeff_X_pow_mul']; simp
  exact one_ne_zero (hlhs.symm.trans (hc2.trans hrhs))

/-- Over any nontrivial commutative ring `R`, `doublePointAlg R = R[X] ⧸ (X^2)` is NOT formally
smooth over `R`. -/
theorem not_isFormallySmoothElement_doublePointAlg [Nontrivial R] :
    ¬ IsFormallySmoothElement (terminalAlgFunctor R) (B := doublePointAlg R) PUnit.unit := by
  rw [isFormallySmoothElement_terminalAlgFunctor_iff]
  intro h
  obtain ⟨σ, hσ⟩ :=
    h (tripleToDoubleExt R) (isSquareZeroExt_tripleToDoubleExt R) (𝟙 (doublePointAlg R))
  exact obClass_id_doublePointAlg_ne_zero R
    (((doublePointObstructionTheory R).obClass_eq_zero_iff
      (isSquareZeroExt_tripleToDoubleExt R) (𝟙 (doublePointAlg R))).mpr ⟨σ, hσ⟩)

/-- The double-point obstruction theory `doublePointObstructionTheory R` preserves finite
presentation of `A`-modules: if `M` is finitely presented over `A`, then
`M ⧸ (2 * x₀(X̄)) • M` is finitely presented over `A`. -/
theorem preservesFinitePresentation_doublePointObstructionTheory :
    (doublePointObstructionTheory R).PreservesFinitePresentation := by
  intro A x₀ M hfp
  let P := LinearMap.range (LinearMap.lsmul A M (2 * x₀.hom (doublePointGen R)))
  have hfg : (LinearMap.ker P.mkQ).FG := by
    rw [Submodule.ker_mkQ]
    exact Submodule.fg_range _
  exact Module.finitePresentation_of_surjective P.mkQ (Submodule.mkQ_surjective P) hfg

end SmoothAndObstructedWitnesses

end TauCeti.Deformation
