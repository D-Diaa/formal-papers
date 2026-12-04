module

public import PaperLib.LinearAlgebra.BilinearForm.Reflexive
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum

import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Symplectic Modules, Hyperbolic Splitting, and Symplectic Matrix Stabilization

Over a commutative ring `R`, a *symplectic module* is a finitely generated projective `R`-module
`P` equipped with an alternating bilinear form `form : LinearMap.BilinForm R P` that is a perfect
pairing (`form.IsPerfPair`, equivalently `Function.Bijective form` by alternation). This module
develops the algebraic and matrix-theoretic foundations of symplectic modules over arbitrary
commutative rings under standard Lean axioms: bundled symplectic modules and their dual
equivalences, symplectic isometries, scalar extension, evenness of localized stalk ranks
`Module.rankAtStalk`, isomorphism and constant-rank bundle classes with unconditional rank-`0`
rigidity, orthogonal direct sums, the hyperbolic plane and standard hyperbolic spaces, universal
hyperbolic pair splitting, the hyperbolic homomorphism `SL_l(R) →* Sp_{2l}(R)` with its
`J`-conjugation and `Abelianization` identities, injective block stabilization, and integral
`[Nontrivial]` separation witnesses.

## Main declarations

- `PaperLib.LinearMap.BilinForm.isAlt_prod_iff`,
  `PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_of_bijective`,
  `PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_iff_bijective`,
  `PaperLib.LinearMap.BilinForm.IsAlt.baseChange`,
  `PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_baseChange`: alternating perfect-pairing lemmas.
- `PaperLib.SymplecticModule`, `PaperLib.SymplecticModule.adjEquiv`,
  `PaperLib.SymplecticModule.isSkewSymm_form`, `PaperLib.SymplecticModule.isRefl_form`,
  `PaperLib.SymplecticModule.nondegenerate_form`: bundled symplectic projective modules and their
  fundamental bilinear properties.
- `PaperLib.SymplecticModule.IsometryEquiv`, `PaperLib.SymplecticModule.baseChange`,
  `PaperLib.SymplecticModule.even_rankAtStalk`, `PaperLib.SymplecticModule.HasConstantRank`,
  `PaperLib.SymplecticIsoClass`, `PaperLib.SymplecticBundleClass`,
  `PaperLib.SymplecticModule.HasConstantRank.subsingleton`,
  `PaperLib.instSubsingletonSymplecticBundleClassZero`: symplectic isometries, base change,
  stalk-rank evenness, isomorphism classes, and unconditional rank-`0` uniqueness.
- `PaperLib.SymplecticModule.zero`, `PaperLib.SymplecticModule.orthSum`,
  `PaperLib.SymplecticModule.hyperbolicPlane`, `PaperLib.SymplecticModule.hyperbolicSpace`,
  `PaperLib.SymplecticModule.hyperbolicSpaceZeroEquiv`,
  `PaperLib.SymplecticModule.hyperbolicSpaceOneEquiv`,
  `PaperLib.SymplecticModule.hyperbolicSpaceAddEquiv`, `PaperLib.SymplecticBundleClass.stabilize`,
  `PaperLib.SymplecticBundleClass.stabilize_zero_injective`: orthogonal sums, standard hyperbolic
  models, and stabilization.
- `PaperLib.SymplecticModule.IsHyperbolicPair`,
  `PaperLib.SymplecticModule.IsHyperbolicPair.splitModule`,
  `PaperLib.SymplecticModule.IsHyperbolicPair.splitEquiv`,
  `PaperLib.SymplecticModule.exists_orthSum_hyperbolicPlane_iff`,
  `PaperLib.SymplecticModule.HasConstantRank.exists_orthSum_hyperbolicPlane_iff`,
  `PaperLib.SymplecticBundleClass.mem_range_stabilize_iff`: universal hyperbolic plane splitting.
- `PaperLib.Matrix.SymplecticGroup.hyperbolicHom`, `PaperLib.SymplecticGroup.toSL`,
  `PaperLib.Matrix.SpecialLinearGroup.blockDiagHom`,
  `PaperLib.Matrix.SpecialLinearGroup.blockStabilize`,
  `PaperLib.Matrix.SpecialLinearGroup.inrBlockHom`, `PaperLib.Matrix.SpecialLinearGroup.symJ`,
  `PaperLib.Matrix.SpecialLinearGroup.symJ_mul_blockStabilize_mul_inv`,
  `PaperLib.Matrix.SpecialLinearGroup.abelianization_of_blockDiagHom_eq_blockStabilize_mul`,
  `PaperLib.Matrix.SymplecticGroup.abelianization_of_toSL_hyperbolicHom`,
  `PaperLib.SymplecticGroup.blockStabilize`, `PaperLib.SymplecticGroup.blockStabilize_injective`:
  hyperbolic matrix homomorphism, `J`-conjugation, abelianization identities, and block
  stabilization.
- `PaperLib.nontrivial_symplecticIsoClass_int`,
  `PaperLib.LinearMap.BilinForm.doubleHyperbolicPlaneInt`,
  `PaperLib.LinearMap.BilinForm.exists_isAlt_nondegenerate_not_isPerfPair_int_prod`: nontrivial
  integral separation witnesses.

## References

- M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Grundlehren der mathematischen
  Wissenschaften 294, Springer, Berlin, 1991.
- W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften 270,
  Springer, Berlin, 1985.
- N. Bourbaki, *Algèbre, Chapitre IX*, Springer, Berlin, 2007 (reprint of 1959 edition).
- L. N. Vaseršteĭn, *Stabilization of unitary and orthogonal groups over a ring with involution*,
  Math. USSR-Sb. 10 (1970), 307–326.
-/

public section

namespace PaperLib

universe u
open scoped TensorProduct

/-! ### Part 1: Alternating Perfect Pairings and Bundled Symplectic Modules -/

namespace LinearMap.BilinForm
section CommSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- An orthogonal product of bilinear forms is alternating if and only if both factors are. -/
@[simp, grind =] theorem isAlt_prod_iff
    {B : _root_.LinearMap.BilinForm R M} {C : _root_.LinearMap.BilinForm R N} :
    (B.prod C).IsAlt ↔ B.IsAlt ∧ C.IsAlt := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hB, hC⟩ p ↦ ?_⟩
  · simpa using h (x, 0)
  · simpa using h (0, y)
  · simp [hB p.1, hC p.2]

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An alternating bilinear form whose left adjoint is bijective is automatically a two-sided
perfect pairing, because its right adjoint equals the negation of its left adjoint. -/
theorem IsAlt.isPerfPair_of_bijective {B : _root_.LinearMap.BilinForm R M} (hAlt : B.IsAlt)
    (hBij : Function.Bijective B) : B.IsPerfPair where
  bijective_left := hBij
  bijective_right := by
    have hflip : B.flip = -B :=
      _root_.LinearMap.BilinMap.isSkewSymm_iff_flip_eq_neg.mp
        (_root_.LinearMap.IsAlt.isSkewSymm hAlt)
    change Function.Bijective ⇑B.flip
    rw [hflip]
    exact (Equiv.neg (Module.Dual R M)).bijective.comp hBij

/-- An alternating bilinear form is a perfect pairing if and only if its left adjoint is
bijective. -/
theorem IsAlt.isPerfPair_iff_bijective {B : _root_.LinearMap.BilinForm R M} (hAlt : B.IsAlt) :
    B.IsPerfPair ↔ Function.Bijective B :=
  ⟨fun h ↦ h.bijective_left, IsAlt.isPerfPair_of_bijective hAlt⟩

/-- Scalar extension along any commutative `R`-algebra preserves alternation of bilinear forms. -/
theorem IsAlt.baseChange (S : Type*) [CommRing S] [Algebra R S]
    {B : _root_.LinearMap.BilinForm R M} (hB : B.IsAlt) : (B.baseChange S).IsAlt := by
  have hskew : ∀ x y : S ⊗[R] M, B.baseChange S x y = -B.baseChange S y x := by
    have hBf : ∀ m₁ m₂ : M, B m₁ m₂ = -B m₂ m₁ := _root_.LinearMap.IsAlt.isSkewSymm hB
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul s₁ m₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ m₂ => simp [hBf m₁ m₂, mul_comm]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂, add_comm]
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂, add_comm]
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul s m => simp [hB m]
  | add x y hx hy =>
    simp only [map_add, _root_.LinearMap.add_apply, hx, hy, zero_add, add_zero]
    rw [hskew x y]
    abel

/-- Scalar extension along any commutative `R`-algebra preserves alternating perfect pairings on
finitely generated projective `R`-modules. -/
theorem IsAlt.isPerfPair_baseChange [Module.Finite R M] [Module.Projective R M]
    (S : Type*) [CommRing S] [Algebra R S] {B : _root_.LinearMap.BilinForm R M}
    (hAlt : B.IsAlt) [hPerf : B.IsPerfPair] : (B.baseChange S).IsPerfPair := by
  refine IsAlt.isPerfPair_of_bijective (IsAlt.baseChange S hAlt) ?_
  have hfactor : B.baseChange S =
      (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M)).toLinearMap ∘ₗ
        _root_.LinearMap.baseChange S B := by
    refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
    refine TensorProduct.AlgebraTensorModule.ext fun b n ↦ ?_
    simp only [_root_.LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
      _root_.LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, _root_.LinearMap.baseChange_tmul,
      TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
      TauCeti.Module.Dual.baseChangeEvaluation_tmul]
    ring
  rw [hfactor, _root_.LinearMap.coe_comp]
  exact (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := S) (M := M)).bijective.comp
    ((LinearEquiv.ofBijective B hPerf.bijective_left).baseChange R S M (Module.Dual R M)).bijective

end CommRing
end LinearMap.BilinForm

/-- A bundled symplectic module over a commutative ring `R`: a finitely generated projective
`R`-module equipped with an alternating bilinear form that induces a perfect pairing with its
linear dual. -/
structure SymplecticModule (R : Type u) [CommRing R] where
  /-- The underlying carrier type of the symplectic module. -/
  carrier : Type u
  /-- The additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- Finite generation of `carrier` over `R`. -/
  [finite : Module.Finite R carrier]
  /-- Projectivity of `carrier` over `R`. -/
  [projective : Module.Projective R carrier]
  /-- The symplectic `R`-bilinear form on `carrier`. -/
  form : _root_.LinearMap.BilinForm R carrier
  /-- Alternation of `form`: `∀ x, form x x = 0`. -/
  isAlt : form.IsAlt
  /-- Perfect-pairing property of `form`: `form` induces a bijection onto `Dual R carrier`. -/
  isPerfPair : form.IsPerfPair

attribute [instance] SymplecticModule.addCommGroup SymplecticModule.module
  SymplecticModule.finite SymplecticModule.projective SymplecticModule.isPerfPair

namespace SymplecticModule
section Basic

variable {R : Type u} [CommRing R]

/-- Coercion of a symplectic module to its underlying carrier type. -/
instance instCoeSort : CoeSort (SymplecticModule R) (Type u) := ⟨SymplecticModule.carrier⟩

/-- The canonical `R`-linear isomorphism `P ≃ₗ[R] Module.Dual R P` induced by `P.form`. -/
@[expose] noncomputable def adjEquiv (P : SymplecticModule R) : P ≃ₗ[R] Module.Dual R P :=
  P.form.toPerfPair

/-- Explicit definition of `SymplecticModule.adjEquiv`. -/
theorem adjEquiv_def (P : SymplecticModule R) : P.adjEquiv = P.form.toPerfPair := rfl

/-- Evaluating `P.adjEquiv x` at `y` recovers `P.form x y`. -/
@[simp, grind =] theorem adjEquiv_apply (P : SymplecticModule R) (x y : P) :
    P.adjEquiv x y = P.form x y := rfl

/-- Applying `P.form` to `P.adjEquiv.symm φ` recovers the linear functional `φ`. -/
@[simp, grind =] theorem apply_adjEquiv_symm (P : SymplecticModule R) (φ : Module.Dual R P) :
    P.form (P.adjEquiv.symm φ) = φ := P.adjEquiv.apply_symm_apply φ

/-- Pointwise evaluation of `P.form` on `P.adjEquiv.symm φ`. -/
theorem apply_adjEquiv_symm_apply (P : SymplecticModule R) (φ : Module.Dual R P) (y : P) :
    P.form (P.adjEquiv.symm φ) y = φ y := DFunLike.congr_fun (P.apply_adjEquiv_symm φ) y

/-- Self-pairings under the symplectic form vanish identically. -/
@[simp, grind =] theorem form_self (P : SymplecticModule R) (x : P) : P.form x x = 0 := P.isAlt x

/-- The bilinear form of a symplectic module is skew-symmetric. -/
theorem isSkewSymm_form (P : SymplecticModule R) : P.form.IsSkewSymm :=
  _root_.LinearMap.IsAlt.isSkewSymm P.isAlt

/-- Skew-symmetry of `P.form` at a pair of elements: `P.form x y = -P.form y x`. -/
theorem form_swap (P : SymplecticModule R) (x y : P) : P.form x y = -P.form y x :=
  P.isSkewSymm_form x y

/-- The bilinear form of a symplectic module is reflexive. -/
theorem isRefl_form (P : SymplecticModule R) : P.form.IsRefl := P.isAlt.isRefl

/-- The bilinear form of a symplectic module is separating nondegenerate on both sides. -/
theorem nondegenerate_form (P : SymplecticModule R) : P.form.Nondegenerate :=
  P.isPerfPair.nondegenerate

/-- Every symplectic module is reflexive as an `R`-module. -/
instance instIsReflexive (P : SymplecticModule R) : Module.IsReflexive R P :=
  Module.IsReflexive.of_isPerfPair P.form

end Basic

/-! ### Part 2: Symplectic Isometries, Base Change, Constant Rank, and Isomorphism Classes -/

section IsometryAndRank

variable {R : Type u} [CommRing R]

/-- An isometric `R`-linear equivalence between symplectic `R`-modules `P` and `Q`, wrapping
`P.form.IsometryEquiv Q.form`. -/
structure IsometryEquiv (P Q : SymplecticModule R) where
  /-- The underlying bilinear-form isometric equivalence `P.form.IsometryEquiv Q.form`. -/
  toBilinIsometryEquiv : P.form.IsometryEquiv Q.form

namespace IsometryEquiv

variable {P Q S : SymplecticModule R}

/-- Underlying `R`-linear equivalence of a symplectic isometry. -/
@[expose] def toLinearEquiv (e : P.IsometryEquiv Q) : P ≃ₗ[R] Q :=
  e.toBilinIsometryEquiv.toLinearEquiv

/-- Construct a symplectic isometry from an `R`-linear equivalence preserving the forms. -/
@[expose] def ofLinearEquiv (e : P ≃ₗ[R] Q) (he : ∀ x y : P, Q.form (e x) (e y) = P.form x y) :
    P.IsometryEquiv Q := ⟨{ e with map_app' := he }⟩

/-- `EquivLike` instance on `SymplecticModule.IsometryEquiv`. -/
instance instEquivLike : EquivLike (P.IsometryEquiv Q) P Q where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁ with | mk b₁ =>
    cases e₂ with | mk b₂ =>
    exact congrArg IsometryEquiv.mk (DFunLike.coe_injective h)

/-- `LinearEquivClass` instance on `SymplecticModule.IsometryEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (P.IsometryEquiv Q) R P Q where
  map_add e := map_add e.toLinearEquiv
  map_smulₛₗ e := map_smulₛₗ e.toLinearEquiv

/-- Two symplectic isometries agreeing on every element are equal. -/
@[ext] theorem ext {e₁ e₂ : P.IsometryEquiv Q} (h : ∀ x : P, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toLinearEquiv` agrees with `e`. -/
@[simp, grind =] theorem coe_toLinearEquiv (e : P.IsometryEquiv Q) : ⇑e.toLinearEquiv = ⇑e := rfl

/-- Coercion of `e.toBilinIsometryEquiv` agrees with `e`. -/
@[simp, grind =] theorem coe_toBilinIsometryEquiv (e : P.IsometryEquiv Q) :
    ⇑e.toBilinIsometryEquiv = ⇑e := rfl

/-- Applying `IsometryEquiv.ofLinearEquiv e he` evaluates `e`. -/
@[simp, grind =] theorem ofLinearEquiv_apply (e : P ≃ₗ[R] Q)
    (he : ∀ x y : P, Q.form (e x) (e y) = P.form x y) (x : P) :
    ofLinearEquiv e he x = e x := rfl

/-- Every symplectic isometry preserves the symplectic bilinear forms. -/
@[simp, grind =] theorem map_form (e : P.IsometryEquiv Q) (x y : P) :
    Q.form (e x) (e y) = P.form x y := e.toBilinIsometryEquiv.map_app' x y

/-- Identity symplectic isometry on `P`. -/
@[expose, refl] def refl (P : SymplecticModule R) : P.IsometryEquiv P :=
  ⟨_root_.LinearMap.BilinForm.IsometryEquiv.refl P.form⟩

/-- Inverse of a symplectic isometry `e : P.IsometryEquiv Q`. -/
@[expose, symm] def symm (e : P.IsometryEquiv Q) : Q.IsometryEquiv P :=
  ⟨e.toBilinIsometryEquiv.symm⟩

/-- Composition of symplectic isometries `P.IsometryEquiv Q` and `Q.IsometryEquiv S`. -/
@[expose, trans] def trans (e₁ : P.IsometryEquiv Q) (e₂ : Q.IsometryEquiv S) : P.IsometryEquiv S :=
  ⟨e₁.toBilinIsometryEquiv.trans e₂.toBilinIsometryEquiv⟩

/-- Evaluation of `IsometryEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (P : SymplecticModule R) (x : P) : refl P x = x := rfl

/-- Evaluation of `IsometryEquiv.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : P.IsometryEquiv Q) (e₂ : Q.IsometryEquiv S) (x : P) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Left inverse identity `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : P.IsometryEquiv Q) (x : P) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right inverse identity `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : P.IsometryEquiv Q) (y : Q) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Involution of `IsometryEquiv.symm`. -/
@[simp, grind =] theorem symm_symm (e : P.IsometryEquiv Q) : e.symm.symm = e := by ext; rfl

/-- Evaluation of `(ofLinearEquiv e he).symm`. -/
@[simp, grind =] theorem ofLinearEquiv_symm_apply (e : P ≃ₗ[R] Q)
    (he : ∀ x y : P, Q.form (e x) (e y) = P.form x y) (y : Q) :
    (ofLinearEquiv e he).symm y = e.symm y := rfl

/-- Any two subsingleton symplectic modules over `R` are canonically isometric. -/
@[expose] def ofSubsingleton (P Q : SymplecticModule R) [Subsingleton P] [Subsingleton Q] :
    P.IsometryEquiv Q :=
  ofLinearEquiv
    { toFun := 0
      invFun := 0
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
    fun x y ↦ by rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp

/-- Symplectic isometries preserve localized stalk rank at every prime ideal. -/
theorem rankAtStalk_eq (e : P.IsometryEquiv Q) (p : PrimeSpectrum R) :
    Module.rankAtStalk (M := P) p = Module.rankAtStalk (M := Q) p :=
  congrFun (Module.rankAtStalk_eq_of_equiv e.toLinearEquiv) p

end IsometryEquiv

/-- Scalar extension of a symplectic `R`-module `P` along a commutative `R`-algebra `S`. -/
@[expose] def baseChange (S : Type u) [CommRing S] [Algebra R S] (P : SymplecticModule R) :
    SymplecticModule S where
  carrier := S ⊗[R] P
  form := _root_.LinearMap.BilinForm.baseChange S P.form
  isAlt := PaperLib.LinearMap.BilinForm.IsAlt.baseChange S P.isAlt
  isPerfPair := PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_baseChange S P.isAlt

/-- Evaluation of `(P.baseChange S).form` on pure tensors. -/
@[simp, grind =]
theorem baseChange_form_tmul (S : Type u) [CommRing S] [Algebra R S] (P : SymplecticModule R)
    (s₁ s₂ : S) (x₁ x₂ : P) :
    (P.baseChange S).form (s₁ ⊗ₜ[R] x₁) (s₂ ⊗ₜ[R] x₂) =
      s₁ * s₂ * algebraMap R S (P.form x₁ x₂) := by
  change _root_.LinearMap.BilinForm.baseChange S P.form (s₁ ⊗ₜ[R] x₁) (s₂ ⊗ₜ[R] x₂) = _
  rw [_root_.LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_comm]

/-- At every prime ideal `p : PrimeSpectrum R`, the localized stalk rank of a symplectic
`R`-module `P` is even. -/
theorem even_rankAtStalk (P : SymplecticModule R) (p : PrimeSpectrum R) :
    Even (Module.rankAtStalk (M := P) p) := by
  rw [Module.rankAtStalk_eq]
  let k := p.asIdeal.ResidueField
  exact (PaperLib.LinearMap.BilinForm.IsAlt.baseChange k P.isAlt).even_finrank
    (PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_baseChange k P.isAlt).nondegenerate

/-- A symplectic `R`-module `P` has constant rank `r` if its localized stalk rank equals `r` at
every prime ideal `p : PrimeSpectrum R`. -/
@[expose] def HasConstantRank (P : SymplecticModule R) (r : ℕ) : Prop :=
  ∀ p : PrimeSpectrum R, Module.rankAtStalk (M := P) p = r

/-- Explicit definition of `SymplecticModule.HasConstantRank`. -/
theorem hasConstantRank_def (P : SymplecticModule R) (r : ℕ) :
    P.HasConstantRank r = ∀ p : PrimeSpectrum R, Module.rankAtStalk (M := P) p = r := rfl

/-- Pointwise stalk-rank characterization of `SymplecticModule.HasConstantRank`. -/
@[grind =]
theorem hasConstantRank_iff {P : SymplecticModule R} {r : ℕ} :
    P.HasConstantRank r ↔ ∀ p : PrimeSpectrum R, Module.rankAtStalk (M := P) p = r := Iff.rfl

/-- Constant stalk rank transfers along a symplectic isometry. -/
theorem HasConstantRank.congr {P Q : SymplecticModule R} {r : ℕ} (hP : P.HasConstantRank r)
    (e : P.IsometryEquiv Q) : Q.HasConstantRank r := fun p ↦ by
  rw [← e.rankAtStalk_eq p, hP p]

/-- Symplectic isometries preserve `HasConstantRank r`. -/
theorem IsometryEquiv.hasConstantRank_iff {P Q : SymplecticModule R} (e : P.IsometryEquiv Q)
    {r : ℕ} : P.HasConstantRank r ↔ Q.HasConstantRank r :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Over a nontrivial commutative ring, any constant rank of a symplectic module is even. -/
theorem HasConstantRank.even [Nontrivial R] {P : SymplecticModule R} {r : ℕ}
    (hP : P.HasConstantRank r) : Even r := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let p : PrimeSpectrum R := ⟨𝔪, h𝔪.isPrime⟩
  rw [← hP p]
  exact P.even_rankAtStalk p

/-- Existence of a prime ideal in `PrimeSpectrum R` forces `R` to be nontrivial. -/
private theorem nontrivial_of_primeSpectrum (p : PrimeSpectrum R) : Nontrivial R :=
  ⟨⟨1, 0, fun h ↦ p.isPrime.ne_top <|
    Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [← mul_one x, h, mul_zero]
      exact p.asIdeal.zero_mem⟩⟩

/-- Every symplectic module with a finite `R`-basis indexed by `ι` has constant stalk rank
`Fintype.card ι` over any commutative ring `R`. -/
theorem hasConstantRank_of_basis {P : SymplecticModule R} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R P) : P.HasConstantRank (Fintype.card ι) := fun p ↦ by
  have : Nontrivial R := nontrivial_of_primeSpectrum p
  have : Module.Free R P := Module.Free.of_basis b
  have hfn := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := P)) p
  rw [hfn, Module.finrank_eq_card_basis b]
  rfl

/-- Every constant-rank-`0` symplectic module over any commutative ring `R` is a subsingleton. -/
theorem HasConstantRank.subsingleton {P : SymplecticModule R} (hP : P.HasConstantRank 0) :
    Subsingleton P :=
  Module.rankAtStalk_eq_zero_iff_subsingleton.mp (funext hP)

/-- A symplectic module has constant rank `0` if and only if its carrier is a subsingleton. -/
@[simp, grind =] theorem hasConstantRank_zero_iff_subsingleton {P : SymplecticModule R} :
    P.HasConstantRank 0 ↔ Subsingleton P :=
  ⟨HasConstantRank.subsingleton, fun _ p ↦
    congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := R) (M := P)) p⟩

/-- Any two constant-rank-`0` symplectic modules over an arbitrary commutative ring `R` are
symplectically isometric. -/
theorem nonempty_isometryEquiv_of_hasConstantRank_zero {P Q : SymplecticModule R}
    (hP : P.HasConstantRank 0) (hQ : Q.HasConstantRank 0) :
    Nonempty (P.IsometryEquiv Q) := by
  have : Subsingleton P := hP.subsingleton
  have : Subsingleton Q := hQ.subsingleton
  exact ⟨IsometryEquiv.ofSubsingleton P Q⟩

variable (R)

/-- Setoid of symplectic `R`-modules under existence of a symplectic isometry. -/
@[expose] def isometrySetoid : Setoid (SymplecticModule R) where
  r P Q := Nonempty (P.IsometryEquiv Q)
  iseqv :=
    { refl := fun P ↦ ⟨.refl P⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Setoid of constant-rank-`r` symplectic `R`-modules under symplectic isometry. -/
@[expose] def constantRankSetoid (r : ℕ) :
    Setoid { P : SymplecticModule R // P.HasConstantRank r } where
  r P Q := Nonempty (P.1.IsometryEquiv Q.1)
  iseqv :=
    { refl := fun P ↦ ⟨.refl P.1⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end IsometryAndRank

end SymplecticModule

/-- Isomorphism classes of symplectic `R`-modules modulo `SymplecticModule.IsometryEquiv`. -/
@[expose] def SymplecticIsoClass (R : Type u) [CommRing R] : Type (u + 1) :=
  Quotient (SymplecticModule.isometrySetoid R)

namespace SymplecticIsoClass
variable {R : Type u} [CommRing R]

/-- The symplectic isomorphism class `[P]` of a symplectic `R`-module `P`. -/
@[expose] def mk (P : SymplecticModule R) : SymplecticIsoClass R :=
  Quotient.mk (SymplecticModule.isometrySetoid R) P

/-- Two symplectic modules represent the same isomorphism class if and only if they are
isometric. -/
@[simp, grind =] theorem mk_eq_mk_iff {P Q : SymplecticModule R} :
    mk P = mk Q ↔ Nonempty (P.IsometryEquiv Q) := Quotient.eq

end SymplecticIsoClass

/-- Isomorphism classes of constant-rank-`r` symplectic `R`-modules (symplectic vector bundles of
rank `r` over `Spec R`). -/
@[expose] def SymplecticBundleClass (R : Type u) [CommRing R] (r : ℕ) : Type (u + 1) :=
  Quotient (SymplecticModule.constantRankSetoid R r)

namespace SymplecticBundleClass
variable {R : Type u} [CommRing R]

/-- The constant-rank bundle class `[P]` of a symplectic `R`-module `P` satisfying
`P.HasConstantRank r`. -/
@[expose] def mk {r : ℕ} (P : SymplecticModule R) (hP : P.HasConstantRank r) :
    SymplecticBundleClass R r :=
  Quotient.mk (SymplecticModule.constantRankSetoid R r) ⟨P, hP⟩

/-- Two constant-rank-`r` symplectic modules represent the same bundle class if and only if they
are isometric. -/
@[simp, grind =] theorem mk_eq_mk_iff {r : ℕ} {P Q : SymplecticModule R}
    {hP : P.HasConstantRank r} {hQ : Q.HasConstantRank r} :
    mk P hP = mk Q hQ ↔ Nonempty (P.IsometryEquiv Q) := Quotient.eq

/-- Forgetful map from constant-rank-`r` symplectic bundle classes to `SymplecticIsoClass R`. -/
@[expose] def toIsoClass {r : ℕ} : SymplecticBundleClass R r → SymplecticIsoClass R :=
  Quotient.lift (fun P ↦ SymplecticIsoClass.mk P.1) fun _ _ h ↦
    SymplecticIsoClass.mk_eq_mk_iff.mpr h

/-- Evaluation of `SymplecticBundleClass.toIsoClass` on `[P]`. -/
@[simp, grind =] theorem toIsoClass_mk {r : ℕ} (P : SymplecticModule R) (hP : P.HasConstantRank r) :
    toIsoClass (mk P hP) = SymplecticIsoClass.mk P := rfl

/-- `toIsoClass` is injective in every rank `r`. -/
theorem toIsoClass_injective (r : ℕ) :
    Function.Injective (toIsoClass (R := R) (r := r)) := by
  intro c₁ c₂ h
  rcases Quotient.exists_rep c₁ with ⟨⟨P, hP⟩, rfl⟩
  rcases Quotient.exists_rep c₂ with ⟨⟨Q, hQ⟩, rfl⟩
  exact mk_eq_mk_iff.mpr (SymplecticIsoClass.mk_eq_mk_iff.mp h)

end SymplecticBundleClass

/-- Over every commutative ring `R`, `SymplecticBundleClass R 0` has at most one element. -/
instance instSubsingletonSymplecticBundleClassZero {R : Type u} [CommRing R] :
    Subsingleton (SymplecticBundleClass R 0) where
  allEq c₁ c₂ := by
    rcases Quotient.exists_rep c₁ with ⟨⟨P, hP⟩, rfl⟩
    rcases Quotient.exists_rep c₂ with ⟨⟨Q, hQ⟩, rfl⟩
    exact SymplecticBundleClass.mk_eq_mk_iff.mpr
      (SymplecticModule.nonempty_isometryEquiv_of_hasConstantRank_zero hP hQ)

/-! ### Part 3: Zero Module, Orthogonal Direct Sum, Hyperbolic Models, and Stabilization -/

namespace SymplecticModule
section Constructions
variable (R : Type u) [CommRing R]

/-- The rank-`0` symplectic module over `R` on `PUnit` with the zero bilinear form. -/
@[expose] def zero : SymplecticModule R where
  carrier := PUnit.{u + 1}
  form := 0
  isAlt _ := rfl
  isPerfPair :=
    { bijective_left := Function.bijective_of_subsingleton' _
      bijective_right := Function.bijective_of_subsingleton' _ }

/-- `SymplecticModule.zero R` has a unique element (`PUnit.unit`). -/
instance instUniqueZero : Unique (zero R) := inferInstanceAs (Unique PUnit.{u + 1})

/-- `SymplecticModule.zero R` has constant stalk rank `0`. -/
theorem hasConstantRank_zero : (zero R).HasConstantRank 0 :=
  hasConstantRank_zero_iff_subsingleton.mpr inferInstance

/-- The bilinear form of `SymplecticModule.zero R` vanishes identically. -/
@[simp, grind =] theorem zero_form_apply (x y : zero R) : (zero R).form x y = 0 := rfl

variable {R}

/-- Orthogonal direct sum `P ⊥ Q` of two symplectic `R`-modules on `P × Q` with block-diagonal
form `P.form.prod Q.form`. -/
@[expose] def orthSum (P Q : SymplecticModule R) : SymplecticModule R where
  carrier := P × Q
  form := P.form.prod Q.form
  isAlt := PaperLib.LinearMap.BilinForm.isAlt_prod_iff.mpr ⟨P.isAlt, Q.isAlt⟩
  isPerfPair := inferInstance

/-- Explicit form of `SymplecticModule.orthSum`. -/
theorem orthSum_form_def (P Q : SymplecticModule R) :
    (P.orthSum Q).form = P.form.prod Q.form := rfl

/-- Pointwise evaluation of `(P.orthSum Q).form`. -/
@[simp, grind =] theorem orthSum_form_apply (P Q : SymplecticModule R) (x y : P × Q) :
    (P.orthSum Q).form x y = P.form x.1 y.1 + Q.form x.2 y.2 :=
  _root_.LinearMap.BilinForm.prod_apply P.form Q.form x y

/-- Constant stalk rank is additive under `SymplecticModule.orthSum`. -/
theorem HasConstantRank.orthSum {P Q : SymplecticModule R} {r s : ℕ}
    (hP : P.HasConstantRank r) (hQ : Q.HasConstantRank s) :
    (P.orthSum Q).HasConstantRank (r + s) := fun p ↦ by
  have hprod := congrFun (Module.rankAtStalk_prod (R := R) P Q) p
  change Module.rankAtStalk (P × Q) p = r + s
  rw [hprod, Pi.add_apply, hP p, hQ p]

/-- Right cancellation of constant stalk rank across `SymplecticModule.orthSum`. -/
theorem HasConstantRank.of_orthSum_right {P Q : SymplecticModule R} {r s : ℕ}
    (hPQ : (P.orthSum Q).HasConstantRank (r + s)) (hQ : Q.HasConstantRank s) :
    P.HasConstantRank r := fun p ↦ by
  have hprod := congrFun (Module.rankAtStalk_prod (R := R) P Q) p
  have hp : Module.rankAtStalk P p + Module.rankAtStalk Q p = r + s := by
    simpa [Pi.add_apply] using hprod.symm.trans (hPQ p)
  rw [hQ p] at hp
  exact Nat.add_right_cancel hp

/-- Left cancellation of constant stalk rank across `SymplecticModule.orthSum`. -/
theorem HasConstantRank.of_orthSum_left {P Q : SymplecticModule R} {r s : ℕ}
    (hPQ : (P.orthSum Q).HasConstantRank (r + s)) (hP : P.HasConstantRank r) :
    Q.HasConstantRank s := fun p ↦ by
  have hprod := congrFun (Module.rankAtStalk_prod (R := R) P Q) p
  have hp : Module.rankAtStalk P p + Module.rankAtStalk Q p = r + s := by
    simpa [Pi.add_apply] using hprod.symm.trans (hPQ p)
  rw [hP p] at hp
  exact Nat.add_left_cancel hp

/-- Orthogonal direct sum of two symplectic isometries. -/
@[expose] def IsometryEquiv.orthSumCongr {P₁ P₂ Q₁ Q₂ : SymplecticModule R}
    (e₁ : P₁.IsometryEquiv Q₁) (e₂ : P₂.IsometryEquiv Q₂) :
    (P₁.orthSum P₂).IsometryEquiv (Q₁.orthSum Q₂) :=
  IsometryEquiv.ofLinearEquiv (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv)
    fun (x y : P₁ × P₂) ↦ by
      change (Q₁.form.prod Q₂.form) (e₁ x.1, e₂ x.2) (e₁ y.1, e₂ y.2) =
        (P₁.form.prod P₂.form) x y
      simp

/-- Evaluation of `IsometryEquiv.orthSumCongr`. -/
@[simp, grind =] theorem IsometryEquiv.orthSumCongr_apply {P₁ P₂ Q₁ Q₂ : SymplecticModule R}
    (e₁ : P₁.IsometryEquiv Q₁) (e₂ : P₂.IsometryEquiv Q₂) (x : P₁ × P₂) :
    e₁.orthSumCongr e₂ x = (e₁ x.1, e₂ x.2) := rfl

/-- Commutativity isometry `(P.orthSum Q).IsometryEquiv (Q.orthSum P)`. -/
@[expose] def orthSumComm (P Q : SymplecticModule R) : (P.orthSum Q).IsometryEquiv (Q.orthSum P) :=
  IsometryEquiv.ofLinearEquiv (LinearEquiv.prodComm R P Q) fun (x y : P × Q) ↦ by
    change (Q.form.prod P.form) x.swap y.swap = (P.form.prod Q.form) x y; simp [add_comm]

/-- Evaluation of `SymplecticModule.orthSumComm`. -/
@[simp, grind =] theorem orthSumComm_apply (P Q : SymplecticModule R) (x : P × Q) :
    orthSumComm P Q x = x.swap := rfl

/-- Associativity isometry `((P.orthSum Q).orthSum S).IsometryEquiv (P.orthSum (Q.orthSum S))`. -/
@[expose] def orthSumAssoc (P Q S : SymplecticModule R) :
    ((P.orthSum Q).orthSum S).IsometryEquiv (P.orthSum (Q.orthSum S)) :=
  IsometryEquiv.ofLinearEquiv (LinearEquiv.prodAssoc R P Q S) fun (x y : (P × Q) × S) ↦ by
    change (P.form.prod (Q.form.prod S.form)) (x.1.1, (x.1.2, x.2)) (y.1.1, (y.1.2, y.2)) =
      ((P.form.prod Q.form).prod S.form) x y
    simp [add_assoc]

/-- Evaluation of `SymplecticModule.orthSumAssoc`. -/
@[simp, grind =] theorem orthSumAssoc_apply (P Q S : SymplecticModule R) (x : (P × Q) × S) :
    orthSumAssoc P Q S x = (x.1.1, (x.1.2, x.2)) := rfl

/-- Left unit isometry `((zero R).orthSum P).IsometryEquiv P`. -/
@[expose] def zeroOrthSum (P : SymplecticModule R) : ((zero R).orthSum P).IsometryEquiv P :=
  IsometryEquiv.ofLinearEquiv
    { toFun := Prod.snd
      invFun := fun x ↦ (0, x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨z, x⟩ ↦ Prod.ext (Subsingleton.elim _ z) rfl
      right_inv := fun _ ↦ rfl }
    fun (x y : PUnit × P) ↦ by
      change P.form x.2 y.2 = ((0 : _root_.LinearMap.BilinForm R PUnit).prod P.form) x y; simp

/-- Right unit isometry `(P.orthSum (zero R)).IsometryEquiv P`. -/
@[expose] def orthSumZero (P : SymplecticModule R) : (P.orthSum (zero R)).IsometryEquiv P :=
  (orthSumComm P (zero R)).trans (zeroOrthSum P)

variable (R)

/-- The canonical alternating bilinear form `(x₁, y₁), (x₂, y₂) ↦ x₁ * y₂ - y₁ * x₂` on `R × R`. -/
@[expose] def hyperbolicPlaneForm : _root_.LinearMap.BilinForm R (R × R) :=
  (_root_.LinearMap.mul R R).compl₁₂ (_root_.LinearMap.fst R R R) (_root_.LinearMap.snd R R R) -
    (_root_.LinearMap.mul R R).compl₁₂ (_root_.LinearMap.snd R R R) (_root_.LinearMap.fst R R R)

/-- Pointwise formula for `SymplecticModule.hyperbolicPlaneForm`. -/
@[simp, grind =] theorem hyperbolicPlaneForm_apply (p q : R × R) :
    hyperbolicPlaneForm R p q = p.1 * q.2 - p.2 * q.1 := rfl

/-- Alternation of `hyperbolicPlaneForm R`. -/
theorem isAlt_hyperbolicPlaneForm : (hyperbolicPlaneForm R).IsAlt := fun p ↦ by simp [mul_comm]

/-- Perfect-pairing instance for `hyperbolicPlaneForm R` over any commutative ring `R`. -/
instance instIsPerfPairHyperbolicPlaneForm : (hyperbolicPlaneForm R).IsPerfPair :=
  PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_of_bijective (isAlt_hyperbolicPlaneForm R) <|
    Function.bijective_iff_has_inverse.mpr
      ⟨fun φ ↦ (φ (0, 1), -φ (1, 0)),
        fun p ↦ by ext <;> simp,
        fun φ ↦ by ext <;> simp⟩

/-- The symplectic hyperbolic plane `ℍ(R)` on `R × R` with form `x₁ * y₂ - y₁ * x₂`. -/
@[expose] def hyperbolicPlane : SymplecticModule R where
  carrier := R × R
  form := hyperbolicPlaneForm R
  isAlt := isAlt_hyperbolicPlaneForm R
  isPerfPair := inferInstance

/-- Pointwise evaluation of `(hyperbolicPlane R).form`. -/
@[simp, grind =] theorem hyperbolicPlane_form_apply (p q : R × R) :
    (hyperbolicPlane R).form p q = p.1 * q.2 - p.2 * q.1 := rfl

/-- `SymplecticModule.hyperbolicPlane R` unconditionally has constant stalk rank `2` over every
commutative ring `R`. -/
theorem hasConstantRank_hyperbolicPlane : (hyperbolicPlane R).HasConstantRank 2 := fun p ↦ by
  have : Nontrivial R := nontrivial_of_primeSpectrum p
  have hprod := congrFun (Module.rankAtStalk_prod (R := R) R R) p
  have hself : Module.rankAtStalk (R := R) R p = 1 :=
    congrFun (Module.rankAtStalk_self (R := R)) p
  change Module.rankAtStalk (R × R) p = 2
  rw [hprod, Pi.add_apply, hself]

/-- Alternation of `(Matrix.J (Fin n) R).toBilin'` over any commutative ring `R`. -/
theorem isAlt_toBilin'_J (n : ℕ) : ((Matrix.J (Fin n) R).toBilin').IsAlt := fun u ↦ by
  rw [Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, mul_neg]
  simp [mul_comm]

/-- Perfect-pairing instance for `(Matrix.J (Fin n) R).toBilin'` over any commutative ring `R`. -/
instance instIsPerfPairToBilin'J (n : ℕ) : ((Matrix.J (Fin n) R).toBilin').IsPerfPair := by
  let b := Pi.basisFun R (Fin n ⊕ Fin n)
  refine b.isPerfPair_of_isUnit_det b (Matrix.J (Fin n) R).toBilin' ?_
  have hmat :
      _root_.LinearMap.toMatrix₂ b b (Matrix.J (Fin n) R).toBilin' = Matrix.J (Fin n) R := by
    ext i j
    simp [b, _root_.LinearMap.toMatrix₂_apply]
  rw [hmat]
  exact Matrix.isUnit_det_J (Fin n) R

/-- The standard hyperbolic space of rank `2 * n` on `Fin n ⊕ Fin n → R` equipped with
`(Matrix.J (Fin n) R).toBilin'`. -/
@[expose] def hyperbolicSpace (n : ℕ) : SymplecticModule R where
  carrier := Fin n ⊕ Fin n → R
  form := (Matrix.J (Fin n) R).toBilin'
  isAlt := isAlt_toBilin'_J R n
  isPerfPair := inferInstance

/-- Pointwise evaluation of `(hyperbolicSpace R n).form` as a `Matrix.J` dot product. -/
@[simp, grind =] theorem hyperbolicSpace_form_apply (n : ℕ) (u v : Fin n ⊕ Fin n → R) :
    (hyperbolicSpace R n).form u v = dotProduct u ((Matrix.J (Fin n) R).mulVec v) :=
  Matrix.toBilin'_apply' (Matrix.J (Fin n) R) u v

/-- `hyperbolicSpace R 0` is a subsingleton module. -/
instance instSubsingletonHyperbolicSpaceZero : Subsingleton (hyperbolicSpace R 0) :=
  inferInstanceAs (Subsingleton (Fin 0 ⊕ Fin 0 → R))

/-- `SymplecticModule.hyperbolicSpace R n` unconditionally has constant stalk rank `2 * n` over
every commutative ring `R`. -/
theorem hasConstantRank_hyperbolicSpace (n : ℕ) :
    (hyperbolicSpace R n).HasConstantRank (2 * n) := by
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [← hcard]
  exact hasConstantRank_of_basis (Pi.basisFun R (Fin n ⊕ Fin n))

/-- Canonical symplectic isometry `(hyperbolicSpace R 0).IsometryEquiv (zero R)`. -/
@[expose] def hyperbolicSpaceZeroEquiv : (hyperbolicSpace R 0).IsometryEquiv (zero R) :=
  IsometryEquiv.ofSubsingleton (hyperbolicSpace R 0) (zero R)

/-- Canonical symplectic isometry `(hyperbolicSpace R 1).IsometryEquiv (hyperbolicPlane R)`
sending `u ↦ (u (Sum.inr 0), u (Sum.inl 0))`. -/
@[expose] def hyperbolicSpaceOneEquiv : (hyperbolicSpace R 1).IsometryEquiv (hyperbolicPlane R) :=
  IsometryEquiv.ofLinearEquiv
    { toFun := fun u : Fin 1 ⊕ Fin 1 → R ↦ (u (Sum.inr 0), u (Sum.inl 0))
      invFun := fun p : R × R ↦ Sum.elim (fun _ ↦ p.2) (fun _ ↦ p.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ funext fun x ↦ by
        rcases x with i | i <;> rw [Subsingleton.elim i 0] <;> rfl
      right_inv := fun _ ↦ rfl }
    fun (u v : Fin 1 ⊕ Fin 1 → R) ↦ by
      change u (Sum.inr 0) * v (Sum.inl 0) - u (Sum.inl 0) * v (Sum.inr 0) =
        (hyperbolicSpace R 1).form u v
      rw [hyperbolicSpace_form_apply]
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.J]
      ring

/-- Evaluation of `SymplecticModule.hyperbolicSpaceOneEquiv`. -/
@[simp, grind =] theorem hyperbolicSpaceOneEquiv_apply (u : Fin 1 ⊕ Fin 1 → R) :
    hyperbolicSpaceOneEquiv R u = (u (Sum.inr 0), u (Sum.inl 0)) := rfl

/-- Canonical symplectic isometry splitting `hyperbolicSpace R (m + n)` into the orthogonal direct
sum `(hyperbolicSpace R m).orthSum (hyperbolicSpace R n)`. -/
@[expose] def hyperbolicSpaceAddEquiv (m n : ℕ) :
    (hyperbolicSpace R (m + n)).IsometryEquiv
      ((hyperbolicSpace R m).orthSum (hyperbolicSpace R n)) :=
  IsometryEquiv.ofLinearEquiv
    ((LinearEquiv.funCongrLeft R R
      (((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
        (Equiv.sumSumSumComm (Fin m) (Fin n) (Fin m) (Fin n))).symm)).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) R R))
    fun (u v : Fin (m + n) ⊕ Fin (m + n) → R) ↦ by
      let σ : Fin (m + n) ⊕ Fin (m + n) ≃ (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) :=
        (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
          (Equiv.sumSumSumComm (Fin m) (Fin n) (Fin m) (Fin n))
      let L : (Fin (m + n) ⊕ Fin (m + n) → R) ≃ₗ[R]
          (Fin m ⊕ Fin m → R) × (Fin n ⊕ Fin n → R) :=
        (LinearEquiv.funCongrLeft R R σ.symm).trans
          (LinearEquiv.sumArrowLequivProdArrow (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) R R)
      have hJ : (Matrix.J (Fin (m + n)) R).submatrix σ.symm σ.symm =
          Matrix.fromBlocks (Matrix.J (Fin m) R) 0 0 (Matrix.J (Fin n) R) := by
        ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
          simp [σ, Matrix.J, Equiv.sumSumSumComm, Matrix.one_apply, Fin.ext_iff] <;> omega
      have hdot : dotProduct u ((Matrix.J (Fin (m + n)) R).mulVec v) =
          dotProduct (u ∘ σ.symm)
            ((Matrix.fromBlocks (Matrix.J (Fin m) R) 0 0 (Matrix.J (Fin n) R)).mulVec
              (v ∘ σ.symm)) := by
        have hvσ : (v ∘ σ.symm) ∘ σ = v := funext fun x ↦ by simp
        rw [← hJ, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, hvσ]
        exact (σ.symm.sum_comp fun x ↦ u x * ((Matrix.J (Fin (m + n)) R).mulVec v) x).symm
      have hsum_u : u ∘ σ.symm = Sum.elim (L u).1 (L u).2 := by ext (_ | _) <;> rfl
      have hsum_v : v ∘ σ.symm = Sum.elim (L v).1 (L v).2 := by ext (_ | _) <;> rfl
      change ((Matrix.J (Fin m) R).toBilin'.prod (Matrix.J (Fin n) R).toBilin') (L u) (L v) =
        (Matrix.J (Fin (m + n)) R).toBilin' u v
      rw [_root_.LinearMap.BilinForm.prod_apply, Matrix.toBilin'_apply', Matrix.toBilin'_apply',
        Matrix.toBilin'_apply', hdot, hsum_u, hsum_v, Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]

end Constructions
end SymplecticModule

namespace SymplecticIsoClass
variable {R : Type u} [CommRing R]

/-- Orthogonal direct sum descended to `SymplecticIsoClass R`. -/
@[expose] def orthSum : SymplecticIsoClass R → SymplecticIsoClass R → SymplecticIsoClass R :=
  Quotient.lift₂ (fun P Q ↦ mk (P.orthSum Q)) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦
    mk_eq_mk_iff.mpr ⟨e₁.orthSumCongr e₂⟩

/-- Evaluation of `SymplecticIsoClass.orthSum` on `[P]` and `[Q]`. -/
@[simp, grind =] theorem orthSum_mk (P Q : SymplecticModule R) :
    orthSum (mk P) (mk Q) = mk (P.orthSum Q) := rfl

/-- Commutativity of `SymplecticIsoClass.orthSum`. -/
theorem orthSum_comm (c₁ c₂ : SymplecticIsoClass R) : orthSum c₁ c₂ = orthSum c₂ c₁ := by
  rcases Quotient.exists_rep c₁ with ⟨P, rfl⟩
  rcases Quotient.exists_rep c₂ with ⟨Q, rfl⟩
  exact mk_eq_mk_iff.mpr ⟨SymplecticModule.orthSumComm P Q⟩

/-- Associativity of `SymplecticIsoClass.orthSum`. -/
theorem orthSum_assoc (c₁ c₂ c₃ : SymplecticIsoClass R) :
    orthSum (orthSum c₁ c₂) c₃ = orthSum c₁ (orthSum c₂ c₃) := by
  rcases Quotient.exists_rep c₁ with ⟨P, rfl⟩
  rcases Quotient.exists_rep c₂ with ⟨Q, rfl⟩
  rcases Quotient.exists_rep c₃ with ⟨S, rfl⟩
  exact mk_eq_mk_iff.mpr ⟨SymplecticModule.orthSumAssoc P Q S⟩

/-- Left identity law for `SymplecticModule.zero R` in `SymplecticIsoClass R`. -/
@[simp, grind =] theorem zero_orthSum (c : SymplecticIsoClass R) :
    orthSum (mk (SymplecticModule.zero R)) c = c := by
  rcases Quotient.exists_rep c with ⟨P, rfl⟩
  exact mk_eq_mk_iff.mpr ⟨SymplecticModule.zeroOrthSum P⟩

/-- Right identity law for `SymplecticModule.zero R` in `SymplecticIsoClass R`. -/
@[simp, grind =] theorem orthSum_zero (c : SymplecticIsoClass R) :
    orthSum c (mk (SymplecticModule.zero R)) = c := by
  rcases Quotient.exists_rep c with ⟨P, rfl⟩
  exact mk_eq_mk_iff.mpr ⟨SymplecticModule.orthSumZero P⟩

end SymplecticIsoClass

namespace SymplecticBundleClass
variable {R : Type u} [CommRing R]

/-- Pointed `Inhabited` instance on `SymplecticBundleClass R 0` given by `zero R`. -/
instance instInhabitedZero : Inhabited (SymplecticBundleClass R 0) :=
  ⟨mk (SymplecticModule.zero R) (SymplecticModule.hasConstantRank_zero R)⟩

/-- Orthogonal direct sum descended to constant-rank symplectic bundle classes. -/
@[expose] def orthSum {r s : ℕ} :
    SymplecticBundleClass R r → SymplecticBundleClass R s → SymplecticBundleClass R (r + s) :=
  Quotient.lift₂ (fun P Q ↦ mk (P.1.orthSum Q.1) (P.2.orthSum Q.2))
    fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ mk_eq_mk_iff.mpr ⟨e₁.orthSumCongr e₂⟩

/-- Evaluation of `SymplecticBundleClass.orthSum` on `[P]` and `[Q]`. -/
@[simp, grind =] theorem orthSum_mk {r s : ℕ} (P : SymplecticModule R) (hP : P.HasConstantRank r)
    (Q : SymplecticModule R) (hQ : Q.HasConstantRank s) :
    orthSum (mk P hP) (mk Q hQ) = mk (P.orthSum Q) (hP.orthSum hQ) := rfl

/-- Right identity law for `SymplecticModule.zero R` in `SymplecticBundleClass R r`. -/
@[simp, grind =] theorem orthSum_zero {r : ℕ} (c : SymplecticBundleClass R r) :
    orthSum c (mk (SymplecticModule.zero R) (SymplecticModule.hasConstantRank_zero R)) = c := by
  rcases Quotient.exists_rep c with ⟨⟨P, hP⟩, rfl⟩
  exact mk_eq_mk_iff.mpr ⟨SymplecticModule.orthSumZero P⟩

variable (R)

/-- Hyperbolic stabilization `[P] ↦ [P.orthSum (hyperbolicPlane R)]` on constant-rank symplectic
bundle classes. -/
@[expose] def stabilize (r : ℕ) : SymplecticBundleClass R r → SymplecticBundleClass R (r + 2) :=
  fun c ↦ orthSum c (mk (SymplecticModule.hyperbolicPlane R)
    (SymplecticModule.hasConstantRank_hyperbolicPlane R))

/-- Evaluation of `SymplecticBundleClass.stabilize` on `[P]`. -/
@[simp, grind =] theorem stabilize_mk {r : ℕ} (P : SymplecticModule R) (hP : P.HasConstantRank r) :
    stabilize R r (mk P hP) =
      mk (P.orthSum (SymplecticModule.hyperbolicPlane R))
        (hP.orthSum (SymplecticModule.hasConstantRank_hyperbolicPlane R)) := rfl

/-- Stabilization sends the standard hyperbolic space class of rank `2 * n` to that of rank
`2 * (n + 1)`. -/
theorem stabilize_hyperbolicSpace (n : ℕ) :
    stabilize R (2 * n)
        (mk (SymplecticModule.hyperbolicSpace R n)
          (SymplecticModule.hasConstantRank_hyperbolicSpace R n)) =
      mk (SymplecticModule.hyperbolicSpace R (n + 1))
        (SymplecticModule.hasConstantRank_hyperbolicSpace R (n + 1)) := by
  rw [stabilize_mk, mk_eq_mk_iff]
  exact ⟨((SymplecticModule.IsometryEquiv.refl _).orthSumCongr
    (SymplecticModule.hyperbolicSpaceOneEquiv R).symm).trans
      (SymplecticModule.hyperbolicSpaceAddEquiv R n 1).symm⟩

/-- Over every commutative ring `R`, `SymplecticBundleClass.stabilize R 0` is unconditionally
injective. -/
theorem stabilize_zero_injective : Function.Injective (stabilize R 0) :=
  Function.injective_of_subsingleton _

end SymplecticBundleClass

/-! ### Part 4: Universal Hyperbolic Pair Splitting over Arbitrary Commutative Rings -/

namespace SymplecticModule
section HyperbolicSplitting
variable {R : Type u} [CommRing R]

/-- Two elements `e, f` in a symplectic `R`-module `P` form a *hyperbolic pair* if
`P.form e f = 1`. -/
@[expose] def IsHyperbolicPair (P : SymplecticModule R) (e f : P) : Prop := P.form e f = 1

/-- Explicit definition of `SymplecticModule.IsHyperbolicPair`. -/
theorem isHyperbolicPair_def (P : SymplecticModule R) (e f : P) :
    P.IsHyperbolicPair e f = (P.form e f = 1) := rfl

/-- Pointwise characterization of `SymplecticModule.IsHyperbolicPair`. -/
@[grind =] theorem isHyperbolicPair_iff {P : SymplecticModule R} {e f : P} :
    P.IsHyperbolicPair e f ↔ P.form e f = 1 := Iff.rfl

/-- If `(e, f)` is a hyperbolic pair in `P`, then `P.form f e = -1`. -/
theorem IsHyperbolicPair.form_swap {P : SymplecticModule R} {e f : P}
    (h : P.IsHyperbolicPair e f) : P.form f e = -1 := by
  rw [P.form_swap, h]

/-- Coordinate projection `u ↦ (P.form u f, P.form e u)` onto `R × R` associated to `(e, f)`. -/
@[expose] def hypProj (P : SymplecticModule R) (e f : P) : P →ₗ[R] R × R :=
  _root_.LinearMap.prod (P.form.flip f) (P.form e)

/-- Isometric section `(a, b) ↦ a • e + b • f` from `R × R` into `P` associated to `(e, f)`. -/
@[expose] def hypIncl (P : SymplecticModule R) (e f : P) : R × R →ₗ[R] P :=
  (_root_.LinearMap.fst R R R).smulRight e + (_root_.LinearMap.snd R R R).smulRight f

private theorem hypProj_comp_hypIncl {P : SymplecticModule R} {e f : P}
    (h : P.IsHyperbolicPair e f) : hypProj P e f ∘ₗ hypIncl P e f = _root_.LinearMap.id := by
  have hef : P.form e f = 1 := h
  ext <;> simp [hypProj, hypIncl, hef]

private theorem form_hypIncl {P : SymplecticModule R} {e f : P}
    (h : P.IsHyperbolicPair e f) (p q : R × R) :
    P.form (hypIncl P e f p) (hypIncl P e f q) = (hyperbolicPlane R).form p q := by
  have hef : P.form e f = 1 := h
  simp [hypIncl, hef, h.form_swap, smul_eq_mul]
  ring

private theorem form_ker_hypProj_hypIncl (P : SymplecticModule R) (e f : P)
    (z : _root_.LinearMap.ker (hypProj P e f)) (p : R × R) :
    P.form (z : P) (hypIncl P e f p) = 0 := by
  have hz : P.form (z : P) f = 0 ∧ P.form e (z : P) = 0 := Prod.mk.inj z.2
  have hze : P.form (z : P) e = 0 := by rw [P.form_swap, hz.2, neg_zero]
  simp [hypIncl, hz.1, hze]

/-- Direct-sum linear equivalence `P ≃ₗ[R] LinearMap.ker (hypProj P e f) × (R × R)` induced by a
hyperbolic pair `(e, f)`. -/
@[expose] def IsHyperbolicPair.splitLinearEquiv {P : SymplecticModule R} {e f : P}
    (h : P.IsHyperbolicPair e f) :
    P ≃ₗ[R] ↥(_root_.LinearMap.ker (hypProj P e f)) × (R × R) where
  toFun u :=
    ⟨⟨u - hypIncl P e f (hypProj P e f u), by
      rw [_root_.LinearMap.mem_ker, map_sub, ← _root_.LinearMap.comp_apply, hypProj_comp_hypIncl h,
        _root_.LinearMap.id_apply, sub_self]⟩, hypProj P e f u⟩
  invFun zp := (zp.1 : P) + hypIncl P e f zp.2
  map_add' u v := Prod.ext
    (Subtype.ext <| by simp only [map_add, Prod.fst_add, Submodule.coe_add]; abel)
    (map_add (hypProj P e f) u v)
  map_smul' r u := Prod.ext (Subtype.ext <| by simp [smul_sub]) (map_smul (hypProj P e f) r u)
  left_inv u := by simp
  right_inv := fun ⟨z, p⟩ ↦ by
    have hz : hypProj P e f (z : P) = 0 := z.2
    have hp : hypProj P e f (hypIncl P e f p) = p :=
      _root_.LinearMap.congr_fun (hypProj_comp_hypIncl h) p
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [map_add, hz, hp]

/-- Given a hyperbolic pair `(e, f)` in `P`, the orthogonal complement `ker (hypProj P e f)` is a
symplectic `R`-module. -/
@[expose] def IsHyperbolicPair.splitModule {P : SymplecticModule R} {e f : P}
    (h : P.IsHyperbolicPair e f) : SymplecticModule R where
  carrier := _root_.LinearMap.ker (hypProj P e f)
  finite := Module.Finite.of_surjective
    ((_root_.LinearMap.fst R (_root_.LinearMap.ker (hypProj P e f)) (R × R)).comp
      h.splitLinearEquiv.toLinearMap)
    (Prod.fst_surjective.comp h.splitLinearEquiv.surjective)
  projective := Module.Projective.of_split
    (h.splitLinearEquiv.symm.toLinearMap.comp
      (_root_.LinearMap.inl R (_root_.LinearMap.ker (hypProj P e f)) (R × R)))
    ((_root_.LinearMap.fst R (_root_.LinearMap.ker (hypProj P e f)) (R × R)).comp
      h.splitLinearEquiv.toLinearMap)
    (by ext z; simp [splitLinearEquiv])
  form := P.form.restrict (_root_.LinearMap.ker (hypProj P e f))
  isAlt z := P.form_self z
  isPerfPair := by
    let Z := _root_.LinearMap.ker (hypProj P e f)
    let Φ := h.splitLinearEquiv
    refine PaperLib.LinearMap.BilinForm.IsAlt.isPerfPair_of_bijective (fun z ↦ P.form_self z)
      ⟨fun z₁ z₂ hz ↦ ?_, fun φ ↦ ?_⟩
    · apply Subtype.ext
      apply P.isPerfPair.bijective_left.injective
      ext v
      have hv : v = ((Φ v).1 : P) + hypIncl P e f (Φ v).2 := (Φ.symm_apply_apply v).symm
      have hzw : P.form (z₁ : P) ((Φ v).1 : P) = P.form (z₂ : P) ((Φ v).1 : P) :=
        DFunLike.congr_fun hz (Φ v).1
      rw [hv, map_add, map_add, form_ker_hypProj_hypIncl P e f z₁ (Φ v).2,
        form_ker_hypProj_hypIncl P e f z₂ (Φ v).2, add_zero, add_zero, hzw]
    · obtain ⟨u, hu⟩ := P.isPerfPair.bijective_left.surjective
        (φ.comp ((_root_.LinearMap.fst R Z (R × R)).comp Φ.toLinearMap))
      refine ⟨(Φ u).1, _root_.LinearMap.ext fun w ↦ ?_⟩
      have hu_eq : ((Φ u).1 : P) = u - hypIncl P e f (hypProj P e f u) := rfl
      have h_incl_w : P.form (hypIncl P e f (hypProj P e f u)) (w : P) = 0 := by
        rw [P.form_swap, form_ker_hypProj_hypIncl P e f w (hypProj P e f u), neg_zero]
      have hΦw : (Φ (w : P)).1 = w := Subtype.ext (by simp [Φ, splitLinearEquiv])
      change P.form ((Φ u).1 : P) (w : P) = φ w
      rw [hu_eq, map_sub, _root_.LinearMap.sub_apply, h_incl_w, sub_zero,
        DFunLike.congr_fun hu (w : P)]
      exact congrArg φ hΦw

/-- Canonical symplectic isometry `P.IsometryEquiv (h.splitModule.orthSum (hyperbolicPlane R))`
associated to a hyperbolic pair `h : P.IsHyperbolicPair e f`. -/
@[expose] def IsHyperbolicPair.splitEquiv {P : SymplecticModule R} {e f : P}
    (h : P.IsHyperbolicPair e f) :
    P.IsometryEquiv (h.splitModule.orthSum (hyperbolicPlane R)) :=
  IsometryEquiv.ofLinearEquiv h.splitLinearEquiv fun u v ↦ by
    let Φ := h.splitLinearEquiv
    have hu : u = ((Φ u).1 : P) + hypIncl P e f (Φ u).2 := (Φ.symm_apply_apply u).symm
    have hv : v = ((Φ v).1 : P) + hypIncl P e f (Φ v).2 := (Φ.symm_apply_apply v).symm
    have h₁₂ := form_ker_hypProj_hypIncl P e f (Φ u).1 (Φ v).2
    have h₂₁ : P.form (hypIncl P e f (Φ u).2) ((Φ v).1 : P) = 0 := by
      rw [P.form_swap, form_ker_hypProj_hypIncl P e f (Φ v).1 (Φ u).2, neg_zero]
    change ((P.form.restrict (_root_.LinearMap.ker (hypProj P e f))).prod
        (hyperbolicPlaneForm R)) (Φ u) (Φ v) = P.form u v
    rw [_root_.LinearMap.BilinForm.prod_apply]
    change P.form ((Φ u).1 : P) ((Φ v).1 : P) + (hyperbolicPlane R).form (Φ u).2 (Φ v).2 =
      P.form u v
    conv_rhs => rw [hu, hv]
    simp [h₁₂, h₂₁, form_hypIncl h (Φ u).2 (Φ v).2]

/-- **Universal Hyperbolic Plane Splitting Theorem**: over any commutative ring `R`, a symplectic
`R`-module `P` splits off a `hyperbolicPlane R` summand if and only if there exist `e, f : P` with
`P.form e f = 1`. -/
theorem exists_orthSum_hyperbolicPlane_iff (P : SymplecticModule R) :
    (∃ Q : SymplecticModule R, Nonempty (P.IsometryEquiv (Q.orthSum (hyperbolicPlane R)))) ↔
      ∃ e f : P, P.form e f = 1 := by
  refine ⟨fun ⟨Q, ⟨φ⟩⟩ ↦ ?_, fun ⟨e, f, hef⟩ ↦ ?_⟩
  · let e₀ : Q.orthSum (hyperbolicPlane R) := ((0 : Q), ((1 : R), (0 : R)))
    let f₀ : Q.orthSum (hyperbolicPlane R) := ((0 : Q), ((0 : R), (1 : R)))
    refine ⟨φ.symm e₀, φ.symm f₀, ?_⟩
    have hmap := φ.map_form (φ.symm e₀) (φ.symm f₀)
    rw [φ.apply_symm_apply e₀, φ.apply_symm_apply f₀] at hmap
    simpa [e₀, f₀, orthSum_form_apply] using hmap.symm
  · have h : P.IsHyperbolicPair e f := hef
    exact ⟨h.splitModule, ⟨h.splitEquiv⟩⟩

/-- Constant-rank refinement of `exists_orthSum_hyperbolicPlane_iff`: when `P` has constant stalk
rank `r + 2`, `P` splits off `hyperbolicPlane R` with a constant-rank-`r` complement `Q` if and
only if there exist `e, f : P` with `P.form e f = 1`. -/
theorem HasConstantRank.exists_orthSum_hyperbolicPlane_iff {P : SymplecticModule R} {r : ℕ}
    (hP : P.HasConstantRank (r + 2)) :
    (∃ Q : SymplecticModule R,
        Q.HasConstantRank r ∧ Nonempty (P.IsometryEquiv (Q.orthSum (hyperbolicPlane R)))) ↔
      ∃ e f : P, P.form e f = 1 := by
  refine ⟨fun ⟨Q, _, hφ⟩ ↦ (SymplecticModule.exists_orthSum_hyperbolicPlane_iff P).mp ⟨Q, hφ⟩,
    fun h ↦ ?_⟩
  obtain ⟨Q, ⟨φ⟩⟩ := (SymplecticModule.exists_orthSum_hyperbolicPlane_iff P).mpr h
  exact ⟨Q, (hP.congr φ).of_orthSum_right (hasConstantRank_hyperbolicPlane R), ⟨φ⟩⟩

end HyperbolicSplitting

end SymplecticModule

/-- Class-level hyperbolic splitting criterion: for `P : SymplecticModule R` of constant rank
`r + 2`, `[P]` lies in the range of `SymplecticBundleClass.stabilize R r` if and only if there
exist `e, f : P` with `P.form e f = 1`. -/
theorem SymplecticBundleClass.mem_range_stabilize_iff {R : Type u} [CommRing R]
    {P : SymplecticModule R} {r : ℕ} (hP : P.HasConstantRank (r + 2)) :
    SymplecticBundleClass.mk P hP ∈ Set.range (SymplecticBundleClass.stabilize R r) ↔
      ∃ e f : P, P.form e f = 1 := by
  rw [← hP.exists_orthSum_hyperbolicPlane_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨Q, hQ, ⟨φ⟩⟩ ↦ ⟨SymplecticBundleClass.mk Q hQ, ?_⟩⟩
  · rcases Quotient.exists_rep c with ⟨⟨Q, hQ⟩, rfl⟩
    change SymplecticBundleClass.stabilize R r (SymplecticBundleClass.mk Q hQ) =
      SymplecticBundleClass.mk P hP at hc
    rw [SymplecticBundleClass.stabilize_mk, SymplecticBundleClass.mk_eq_mk_iff] at hc
    exact ⟨Q, hQ, ⟨hc.some.symm⟩⟩
  · rw [SymplecticBundleClass.stabilize_mk, SymplecticBundleClass.mk_eq_mk_iff]
    exact ⟨φ.symm⟩

/-! ### Part 5: Symplectic Matrix Stabilization, Hyperbolic Embedding, and Abelianization -/

namespace Matrix.SpecialLinearGroup

section BlockDiag

variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R]

/-- Block-diagonal homomorphism `SL_l(R) × SL_l(R) →* SL_{l ⊕ l}(R)` sending
`(A, B) ↦ fromBlocks A 0 0 B`. -/
@[expose] def blockDiagHom :
    _root_.Matrix.SpecialLinearGroup l R × _root_.Matrix.SpecialLinearGroup l R →*
      _root_.Matrix.SpecialLinearGroup (l ⊕ l) R where
  toFun p :=
    ⟨_root_.Matrix.fromBlocks (p.1 : _root_.Matrix l l R) 0 0 (p.2 : _root_.Matrix l l R), by
      rw [_root_.Matrix.det_fromBlocks_zero₂₁, p.1.2, p.2.2, mul_one]⟩
  map_one' := Subtype.ext _root_.Matrix.fromBlocks_one
  map_mul' p q := Subtype.ext <| by
    change _root_.Matrix.fromBlocks ((p.1 : _root_.Matrix l l R) * (q.1 : _root_.Matrix l l R)) 0 0
        ((p.2 : _root_.Matrix l l R) * (q.2 : _root_.Matrix l l R)) =
      _root_.Matrix.fromBlocks (p.1 : _root_.Matrix l l R) 0 0 (p.2 : _root_.Matrix l l R) *
        _root_.Matrix.fromBlocks (q.1 : _root_.Matrix l l R) 0 0 (q.2 : _root_.Matrix l l R)
    simp [_root_.Matrix.fromBlocks_multiply]

/-- Underlying matrix of `Matrix.SpecialLinearGroup.blockDiagHom`. -/
@[simp, grind =] theorem coe_blockDiagHom
    (p : _root_.Matrix.SpecialLinearGroup l R × _root_.Matrix.SpecialLinearGroup l R) :
    (blockDiagHom l R p : _root_.Matrix (l ⊕ l) (l ⊕ l) R) =
      _root_.Matrix.fromBlocks (p.1 : _root_.Matrix l l R) 0 0 (p.2 : _root_.Matrix l l R) := rfl

/-- The canonical skew-symmetric matrix `Matrix.J l R` as an element of
`Matrix.SpecialLinearGroup (l ⊕ l) R`. -/
@[expose] def symJ : _root_.Matrix.SpecialLinearGroup (l ⊕ l) R :=
  ⟨_root_.Matrix.J l R, _root_.Matrix.det_J l R⟩

/-- Underlying matrix of `Matrix.SpecialLinearGroup.symJ`. -/
@[simp, grind =] theorem coe_symJ :
    (symJ l R : _root_.Matrix (l ⊕ l) (l ⊕ l) R) = _root_.Matrix.J l R := rfl

end BlockDiag

section BlockStabilize

variable (l₁ l₂ : Type*) [DecidableEq l₁] [DecidableEq l₂]
  [Fintype l₁] [Fintype l₂] (R : Type*) [CommRing R]

/-- Upper-left block stabilization `SL_{l₁}(R) →* SL_{l₁ ⊕ l₂}(R)` sending
`A ↦ fromBlocks A 0 0 1`. -/
@[expose] def blockStabilize :
    _root_.Matrix.SpecialLinearGroup l₁ R →* _root_.Matrix.SpecialLinearGroup (l₁ ⊕ l₂) R where
  toFun A :=
    ⟨_root_.Matrix.fromBlocks (A : _root_.Matrix l₁ l₁ R) 0 0 1, by
      rw [_root_.Matrix.det_fromBlocks_zero₂₁, A.2, _root_.Matrix.det_one, mul_one]⟩
  map_one' := Subtype.ext _root_.Matrix.fromBlocks_one
  map_mul' A B := Subtype.ext <| by
    change _root_.Matrix.fromBlocks ((A : _root_.Matrix l₁ l₁ R) * (B : _root_.Matrix l₁ l₁ R))
        0 0 1 =
      _root_.Matrix.fromBlocks (A : _root_.Matrix l₁ l₁ R) 0 0 1 *
        _root_.Matrix.fromBlocks (B : _root_.Matrix l₁ l₁ R) 0 0 1
    simp [_root_.Matrix.fromBlocks_multiply]

/-- Underlying matrix of `Matrix.SpecialLinearGroup.blockStabilize`. -/
@[simp, grind =] theorem coe_blockStabilize (A : _root_.Matrix.SpecialLinearGroup l₁ R) :
    (blockStabilize l₁ l₂ R A : _root_.Matrix (l₁ ⊕ l₂) (l₁ ⊕ l₂) R) =
      _root_.Matrix.fromBlocks (A : _root_.Matrix l₁ l₁ R) 0 0 1 := rfl

/-- Lower-right block inclusion `SL_{l₂}(R) →* SL_{l₁ ⊕ l₂}(R)` sending
`B ↦ fromBlocks 1 0 0 B`. -/
@[expose] def inrBlockHom :
    _root_.Matrix.SpecialLinearGroup l₂ R →* _root_.Matrix.SpecialLinearGroup (l₁ ⊕ l₂) R where
  toFun B :=
    ⟨_root_.Matrix.fromBlocks 1 0 0 (B : _root_.Matrix l₂ l₂ R), by
      rw [_root_.Matrix.det_fromBlocks_zero₂₁, _root_.Matrix.det_one, B.2, mul_one]⟩
  map_one' := Subtype.ext _root_.Matrix.fromBlocks_one
  map_mul' A B := Subtype.ext <| by
    change _root_.Matrix.fromBlocks 1 0 0
        ((A : _root_.Matrix l₂ l₂ R) * (B : _root_.Matrix l₂ l₂ R)) =
      _root_.Matrix.fromBlocks 1 0 0 (A : _root_.Matrix l₂ l₂ R) *
        _root_.Matrix.fromBlocks 1 0 0 (B : _root_.Matrix l₂ l₂ R)
    simp [_root_.Matrix.fromBlocks_multiply]

/-- Underlying matrix of `Matrix.SpecialLinearGroup.inrBlockHom`. -/
@[simp, grind =] theorem coe_inrBlockHom (B : _root_.Matrix.SpecialLinearGroup l₂ R) :
    (inrBlockHom l₁ l₂ R B : _root_.Matrix (l₁ ⊕ l₂) (l₁ ⊕ l₂) R) =
      _root_.Matrix.fromBlocks 1 0 0 (B : _root_.Matrix l₂ l₂ R) := rfl

end BlockStabilize

section ConjugationAndAbelianization

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Exact conjugation identity in `SL_{l ⊕ l}(R)`: conjugating `fromBlocks B 0 0 1` by
`⟨Matrix.J l R, Matrix.det_J l R⟩` equals `fromBlocks 1 0 0 B`. -/
theorem symJ_mul_blockStabilize_mul_inv (B : _root_.Matrix.SpecialLinearGroup l R) :
    symJ l R * blockStabilize l l R B * (symJ l R)⁻¹ = inrBlockHom l l R B := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change _root_.Matrix.J l R * _root_.Matrix.fromBlocks (B : _root_.Matrix l l R) 0 0 1 =
    _root_.Matrix.fromBlocks 1 0 0 (B : _root_.Matrix l l R) * _root_.Matrix.J l R
  simp [_root_.Matrix.J, _root_.Matrix.fromBlocks_multiply]

/-- Factorization of `blockDiagHom l R (A, B)` as
`blockStabilize l l R A * inrBlockHom l l R B`. -/
theorem blockDiagHom_eq_mul (A B : _root_.Matrix.SpecialLinearGroup l R) :
    blockDiagHom l R (A, B) = blockStabilize l l R A * inrBlockHom l l R B := by
  apply Subtype.ext
  change _root_.Matrix.fromBlocks (A : _root_.Matrix l l R) 0 0 (B : _root_.Matrix l l R) =
    _root_.Matrix.fromBlocks (A : _root_.Matrix l l R) 0 0 1 *
      _root_.Matrix.fromBlocks 1 0 0 (B : _root_.Matrix l l R)
  simp [_root_.Matrix.fromBlocks_multiply]

/-- In `Abelianization (SL_{l ⊕ l}(R))`, `[fromBlocks 1 0 0 B] = [fromBlocks B 0 0 1]`. -/
theorem abelianization_of_inrBlockHom_eq_blockStabilize (B : _root_.Matrix.SpecialLinearGroup l R) :
    Group.Abelianization.of (inrBlockHom l l R B) =
      Group.Abelianization.of (blockStabilize l l R B) := by
  rw [← symJ_mul_blockStabilize_mul_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- In `Abelianization (SL_{l ⊕ l}(R))`, `[fromBlocks A 0 0 B] = [fromBlocks (A * B) 0 0 1]`. -/
theorem abelianization_of_blockDiagHom_eq_blockStabilize_mul
    (A B : _root_.Matrix.SpecialLinearGroup l R) :
    Group.Abelianization.of (blockDiagHom l R (A, B)) =
      Group.Abelianization.of (blockStabilize l l R (A * B)) := by
  rw [blockDiagHom_eq_mul, map_mul, abelianization_of_inrBlockHom_eq_blockStabilize, ← map_mul,
    ← map_mul]

end ConjugationAndAbelianization

end Matrix.SpecialLinearGroup

namespace SymplecticGroup

section ToSL

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- Forgetful group homomorphism `Matrix.symplecticGroup l R →* Matrix.SpecialLinearGroup (l ⊕ l) R`
built from `SymplecticGroup.det_eq_one`. -/
@[expose] def toSL :
    _root_.Matrix.symplecticGroup l R →* _root_.Matrix.SpecialLinearGroup (l ⊕ l) R where
  toFun g := ⟨(g : _root_.Matrix (l ⊕ l) (l ⊕ l) R), _root_.SymplecticGroup.det_eq_one g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Underlying matrix of `SymplecticGroup.toSL`. -/
@[simp, grind =] theorem coe_toSL (g : _root_.Matrix.symplecticGroup l R) :
    (toSL g : _root_.Matrix (l ⊕ l) (l ⊕ l) R) = (g : _root_.Matrix (l ⊕ l) (l ⊕ l) R) := rfl

/-- `SymplecticGroup.toSL` is injective. -/
theorem toSL_injective : Function.Injective (toSL (l := l) (R := R)) := by
  intro g h hgh
  apply Subtype.ext
  exact congrArg
    (fun M : _root_.Matrix.SpecialLinearGroup (l ⊕ l) R ↦
      (M : _root_.Matrix (l ⊕ l) (l ⊕ l) R)) hgh

end ToSL

section BlockStabilize
variable (l₁ l₂ : Type*) [DecidableEq l₁] [DecidableEq l₂] [Fintype l₁] [Fintype l₂]
  (R : Type*) [CommRing R]

/-- Block stabilization homomorphism `Sp_{2 l₁}(R) →* Sp_{2 (l₁ ⊕ l₂)}(R)` extending a symplectic
matrix by the identity on the second summand via `Matrix.symplecticSum`. -/
@[expose] def blockStabilize :
    _root_.Matrix.symplecticGroup l₁ R →* _root_.Matrix.symplecticGroup (l₁ ⊕ l₂) R where
  toFun g :=
    ⟨_root_.Matrix.symplecticSum (g : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R)
        (1 : _root_.Matrix (l₂ ⊕ l₂) (l₂ ⊕ l₂) R),
      _root_.Matrix.symplecticSum_mem_symplecticGroup g.2
        (_root_.Matrix.symplecticGroup l₂ R).one_mem⟩
  map_one' := Subtype.ext _root_.Matrix.symplecticSum_one
  map_mul' g h := Subtype.ext <| by
    change _root_.Matrix.symplecticSum ((g : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R) *
        (h : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R)) (1 : _root_.Matrix (l₂ ⊕ l₂) (l₂ ⊕ l₂) R) =
      _root_.Matrix.symplecticSum (g : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R) 1 *
        _root_.Matrix.symplecticSum (h : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R) 1
    rw [← mul_one (1 : _root_.Matrix (l₂ ⊕ l₂) (l₂ ⊕ l₂) R), _root_.Matrix.symplecticSum_mul,
      mul_one]

/-- Underlying matrix of `SymplecticGroup.blockStabilize`. -/
@[simp, grind =] theorem coe_blockStabilize (g : _root_.Matrix.symplecticGroup l₁ R) :
    (blockStabilize l₁ l₂ R g : _root_.Matrix ((l₁ ⊕ l₂) ⊕ (l₁ ⊕ l₂)) ((l₁ ⊕ l₂) ⊕ (l₁ ⊕ l₂)) R) =
      _root_.Matrix.symplecticSum (g : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R) 1 := rfl

/-- Reindexing `SymplecticGroup.blockStabilize` along `(Equiv.sumSumSumComm l₁ l₂ l₁ l₂).symm`
recovers `Matrix.fromBlocks g 0 0 1`. -/
theorem blockStabilize_submatrix (g : _root_.Matrix.symplecticGroup l₁ R) :
    (blockStabilize l₁ l₂ R g : _root_.Matrix _ _ R).submatrix
        (Equiv.sumSumSumComm l₁ l₂ l₁ l₂).symm (Equiv.sumSumSumComm l₁ l₂ l₁ l₂).symm =
      _root_.Matrix.fromBlocks (g : _root_.Matrix (l₁ ⊕ l₁) (l₁ ⊕ l₁) R) 0 0 1 := by
  rw [coe_blockStabilize, _root_.Matrix.symplecticSum_def, _root_.Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, _root_.Matrix.submatrix_id_id]

/-- `SymplecticGroup.blockStabilize` is injective for all finite index types `l₁, l₂` and
commutative rings `R`. -/
theorem blockStabilize_injective : Function.Injective (blockStabilize l₁ l₂ R) := by
  intro g h hgh
  apply Subtype.ext
  have hsub := congrArg
    (fun M : _root_.Matrix.symplecticGroup (l₁ ⊕ l₂) R ↦
      (M : _root_.Matrix _ _ R).submatrix
        (Equiv.sumSumSumComm l₁ l₂ l₁ l₂).symm (Equiv.sumSumSumComm l₁ l₂ l₁ l₂).symm) hgh
  rw [blockStabilize_submatrix, blockStabilize_submatrix] at hsub
  exact (_root_.Matrix.fromBlocks_inj.mp hsub).1

end BlockStabilize
end SymplecticGroup

namespace Matrix.SymplecticGroup
section HyperbolicHom
variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R]

/-- Hyperbolic group homomorphism `SL_l(R) →* Sp_{2l}(R)` sending
`g ↦ fromBlocks g 0 0 (g⁻¹)ᵀ` via `SymplecticGroup.fromBlocks_diagonal_mem`. -/
@[expose] def hyperbolicHom :
    _root_.Matrix.SpecialLinearGroup l R →* _root_.Matrix.symplecticGroup l R where
  toFun g :=
    ⟨_root_.Matrix.fromBlocks (g : _root_.Matrix l l R) 0 0
        ((g⁻¹ : _root_.Matrix.SpecialLinearGroup l R) : _root_.Matrix l l R).transpose,
      _root_.SymplecticGroup.fromBlocks_diagonal_mem <| by
        rw [← _root_.Matrix.transpose_mul, ← _root_.Matrix.SpecialLinearGroup.coe_mul,
          inv_mul_cancel,
          _root_.Matrix.SpecialLinearGroup.coe_one, _root_.Matrix.transpose_one]⟩
  map_one' := Subtype.ext <| by simp [_root_.Matrix.fromBlocks_one]
  map_mul' g h := Subtype.ext <| by
    change _root_.Matrix.fromBlocks ((g : _root_.Matrix l l R) * (h : _root_.Matrix l l R)) 0 0
        (((g * h)⁻¹ : _root_.Matrix.SpecialLinearGroup l R) : _root_.Matrix l l R).transpose =
      _root_.Matrix.fromBlocks (g : _root_.Matrix l l R) 0 0
          ((g⁻¹ : _root_.Matrix.SpecialLinearGroup l R) : _root_.Matrix l l R).transpose *
        _root_.Matrix.fromBlocks (h : _root_.Matrix l l R) 0 0
          ((h⁻¹ : _root_.Matrix.SpecialLinearGroup l R) : _root_.Matrix l l R).transpose
    rw [_root_.mul_inv_rev, _root_.Matrix.SpecialLinearGroup.coe_mul, _root_.Matrix.transpose_mul]
    simp [_root_.Matrix.fromBlocks_multiply]

/-- Underlying matrix of `Matrix.SymplecticGroup.hyperbolicHom`. -/
@[simp, grind =] theorem coe_hyperbolicHom (g : _root_.Matrix.SpecialLinearGroup l R) :
    (hyperbolicHom l R g : _root_.Matrix (l ⊕ l) (l ⊕ l) R) =
      _root_.Matrix.fromBlocks (g : _root_.Matrix l l R) 0 0
        ((g⁻¹ : _root_.Matrix.SpecialLinearGroup l R) : _root_.Matrix l l R).transpose := rfl

/-- `Matrix.SymplecticGroup.hyperbolicHom` is injective. -/
theorem hyperbolicHom_injective : Function.Injective (hyperbolicHom l R) := by
  intro g h hgh
  ext i j
  have hval := congrArg (fun M : _root_.Matrix.symplecticGroup l R ↦
    (M : _root_.Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl j)) hgh
  simpa using hval

variable {l R}

/-- `SymplecticGroup.toSL` applied to `hyperbolicHom l R g` equals the block-diagonal `SL` element
`blockDiagHom l R (g, g⁻¹.transpose)`. -/
theorem toSL_hyperbolicHom (g : _root_.Matrix.SpecialLinearGroup l R) :
    PaperLib.SymplecticGroup.toSL (hyperbolicHom l R g) =
      PaperLib.Matrix.SpecialLinearGroup.blockDiagHom l R (g, g⁻¹.transpose) := rfl

/-- In `Abelianization (SL_{l ⊕ l}(R))`, the class of `toSL (hyperbolicHom l R g)` factors as
`[fromBlocks g 0 0 1] * [fromBlocks (g⁻¹)ᵀ 0 0 1]`. -/
theorem abelianization_of_toSL_hyperbolicHom (g : _root_.Matrix.SpecialLinearGroup l R) :
    Group.Abelianization.of (PaperLib.SymplecticGroup.toSL (hyperbolicHom l R g)) =
      Group.Abelianization.of (PaperLib.Matrix.SpecialLinearGroup.blockStabilize l l R g) *
        Group.Abelianization.of
          (PaperLib.Matrix.SpecialLinearGroup.blockStabilize l l R g⁻¹.transpose) := by
  rw [toSL_hyperbolicHom,
    PaperLib.Matrix.SpecialLinearGroup.abelianization_of_blockDiagHom_eq_blockStabilize_mul,
    map_mul, map_mul]

/-- Equivalent single-block form in `Abelianization (SL_{l ⊕ l}(R))`:
`[toSL (hyperbolicHom l R g)] = [fromBlocks (g * (g⁻¹)ᵀ) 0 0 1]`. -/
theorem abelianization_of_toSL_hyperbolicHom_eq_blockStabilize
    (g : _root_.Matrix.SpecialLinearGroup l R) :
    Group.Abelianization.of (PaperLib.SymplecticGroup.toSL (hyperbolicHom l R g)) =
      Group.Abelianization.of
        (PaperLib.Matrix.SpecialLinearGroup.blockStabilize l l R (g * g⁻¹.transpose))
        := by
  rw [toSL_hyperbolicHom,
    PaperLib.Matrix.SpecialLinearGroup.abelianization_of_blockDiagHom_eq_blockStabilize_mul]

end HyperbolicHom
end Matrix.SymplecticGroup

/-! ### Part 6: `[Nontrivial]` Separation Witnesses -/

/-- Over any nontrivial commutative ring `R`, `[zero R] ≠ [hyperbolicPlane R]` in
`SymplecticIsoClass R`. -/
theorem SymplecticIsoClass.zero_ne_hyperbolicPlane {R : Type u} [CommRing R] [Nontrivial R] :
    SymplecticIsoClass.mk (SymplecticModule.zero R) ≠
      SymplecticIsoClass.mk (SymplecticModule.hyperbolicPlane R) := by
  intro h
  obtain ⟨e⟩ := SymplecticIsoClass.mk_eq_mk_iff.mp h
  have hsub : Subsingleton (R × R) := e.symm.toLinearEquiv.injective.subsingleton
  have h10 : ((1 : R), (0 : R)) = ((0 : R), (0 : R)) := Subsingleton.elim _ _
  exact one_ne_zero (Prod.mk.inj h10).1

/-- `SymplecticIsoClass R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivialSymplecticIsoClass {R : Type u} [CommRing R] [Nontrivial R] :
    Nontrivial (SymplecticIsoClass R) :=
  ⟨⟨SymplecticIsoClass.mk (SymplecticModule.zero R),
    SymplecticIsoClass.mk (SymplecticModule.hyperbolicPlane R),
    SymplecticIsoClass.zero_ne_hyperbolicPlane⟩⟩

/-- Explicit `[Nontrivial]` witness for integral symplectic isomorphism classes
`SymplecticIsoClass ℤ`. -/
theorem nontrivial_symplecticIsoClass_int : Nontrivial (SymplecticIsoClass ℤ) := inferInstance

namespace LinearMap.BilinForm

/-- The doubled hyperbolic plane form `(x₁, y₁), (x₂, y₂) ↦ 2 * (x₁ * y₂ - y₁ * x₂)` on `ℤ × ℤ`. -/
@[expose] def doubleHyperbolicPlaneInt : _root_.LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  (2 : ℤ) • (SymplecticModule.hyperbolicPlane ℤ).form

/-- Pointwise formula for `LinearMap.BilinForm.doubleHyperbolicPlaneInt`. -/
@[simp, grind =] theorem doubleHyperbolicPlaneInt_apply (p q : ℤ × ℤ) :
    doubleHyperbolicPlaneInt p q = 2 * (p.1 * q.2 - p.2 * q.1) := rfl

/-- `doubleHyperbolicPlaneInt` is nonzero on `ℤ × ℤ`. -/
theorem doubleHyperbolicPlaneInt_ne_zero : doubleHyperbolicPlaneInt ≠ 0 := by
  intro h
  have hval := DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (0, 1)
  norm_num at hval

/-- `doubleHyperbolicPlaneInt` is alternating. -/
theorem isAlt_doubleHyperbolicPlaneInt : doubleHyperbolicPlaneInt.IsAlt := fun p ↦ by
  simp [mul_comm]

/-- `doubleHyperbolicPlaneInt` is separating nondegenerate on `ℤ × ℤ`. -/
theorem nondegenerate_doubleHyperbolicPlaneInt : doubleHyperbolicPlaneInt.Nondegenerate := by
  refine isAlt_doubleHyperbolicPlaneInt.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rintro ⟨x, y⟩ hxy
  have h₁ := hxy (0, 1)
  have h₂ := hxy (1, 0)
  simp at h₁ h₂
  exact Prod.ext (by omega) (by omega)

/-- `doubleHyperbolicPlaneInt` fails `IsPerfPair` on `ℤ × ℤ` because `(u, v) ↦ u` is not in the
range of its left adjoint. -/
theorem not_isPerfPair_doubleHyperbolicPlaneInt : ¬ doubleHyperbolicPlaneInt.IsPerfPair := by
  intro h
  obtain ⟨⟨x, y⟩, hxy⟩ := h.bijective_left.surjective (_root_.LinearMap.fst ℤ ℤ ℤ)
  have heval := DFunLike.congr_fun hxy (1, 0)
  simp at heval
  omega

/-- Explicit witness on the nontrivial module `ℤ × ℤ` of a nonzero alternating nondegenerate
bilinear form that fails `IsPerfPair`. -/
theorem exists_isAlt_nondegenerate_not_isPerfPair_int_prod :
    Nontrivial (ℤ × ℤ) ∧
      ∃ B : _root_.LinearMap.BilinForm ℤ (ℤ × ℤ),
        B ≠ 0 ∧ B.IsAlt ∧ B.Nondegenerate ∧ ¬ B.IsPerfPair :=
  ⟨inferInstance, doubleHyperbolicPlaneInt, doubleHyperbolicPlaneInt_ne_zero,
    isAlt_doubleHyperbolicPlaneInt, nondegenerate_doubleHyperbolicPlaneInt,
    not_isPerfPair_doubleHyperbolicPlaneInt⟩

end LinearMap.BilinForm

end PaperLib
