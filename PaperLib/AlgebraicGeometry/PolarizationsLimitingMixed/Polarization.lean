module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.GradedWeilForm
public import TauCeti.Geometry.Hodge.HodgeForm
public import TauCeti.Geometry.Hodge.Semisimple
public import TauCeti.Geometry.Hodge.Tate.Twist

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Rational Polarizations of Pure Hodge Structures

This module develops rational polarizations (`TauCeti.Hodge.IsRatPolarization`,
`TauCeti.Hodge.RatPolarization`, `TauCeti.Hodge.IsRatPolarizable`) of pure Hodge structures on
abstract `(Vℤ, Vℚ, Vℂ)` base-change triples, proving Hodge component orthogonality, Weil operator
isometry, Hermitian symmetry and positive definiteness of the Hodge form, permanence under positive
scalings, Tate twists, injective rational Hodge morphisms, rational Hodge substructures, orthogonal
complements (`RationalHodgeSubstructure.ratOrthogonal`, semisimplicity over finite-dimensional
`Vℚ`), orthogonal direct sums, and equivalence with integral polarizability on finite free
`ℤ`-lattices.

## Main declarations

* `TauCeti.Hodge.isBaseChange_ratId`, `TauCeti.Hodge.ratBilinFormToComplex`: `ℚ → ℂ` scalar
  extension of rational bilinear forms on `(Vℤ, Vℚ, Vℂ)`.
* `TauCeti.Hodge.IsRatPolarization`, `TauCeti.Hodge.RatPolarization`,
  `TauCeti.Hodge.IsRatPolarizable`, `TauCeti.Hodge.IsGradedRatPolarization`,
  `TauCeti.Hodge.IsGradedRatPolarizable`: rational Hodge–Riemann polarization predicates and
  structures.
* `TauCeti.Hodge.RatPolarization.hodgeForm`, `TauCeti.Hodge.RatPolarization.isSymm_hodgeForm`,
  `TauCeti.Hodge.RatPolarization.hodgeForm_self_pos`: positive-definite Hermitian Hodge form.
* `TauCeti.Hodge.IsRatPolarization.smul`, `TauCeti.Hodge.IsRatPolarization.tateTwist`,
  `TauCeti.Hodge.IsRatPolarization.comp`, `TauCeti.Hodge.IsRatPolarization.restrictSubstructure`:
  rescaling, Tate twist, and pullback functoriality.
* `TauCeti.Hodge.RationalHodgeSubstructure.disjoint_WQ_ratOrthogonal`,
  `TauCeti.Hodge.RationalHodgeSubstructure.ratOrthogonal`,
  `TauCeti.Hodge.RationalHodgeSubstructure.isCompl_ratOrthogonal`,
  `TauCeti.Hodge.RationalHodgeSubstructure.isRatPolarization_ratOrthogonal`,
  `TauCeti.Hodge.RationalHodgeSubstructure.complementedLattice_of_isRatPolarizable`,
  `TauCeti.Hodge.exists_finset_isAtom_sup_eq_top_of_isRatPolarizable`: orthogonal complements and
  semisimplicity of rationally polarizable pure Hodge structures.
* `TauCeti.Hodge.IsRatPolarization.of_isInternal_orthogonal`,
  `TauCeti.Hodge.isRatPolarizable_of_isInternal`,
  `TauCeti.Hodge.isRatPolarizable_iff_isPolarizable`: orthogonal direct-sum assembly and integral
  lattice equivalence.
-/

public section
open scoped ComplexOrder DirectSum TensorProduct

namespace TauCeti.Hodge
open IsBaseChange
universe u v w u' v' w'

/-- Every `ℚ`-vector space `U` is its own rational scalar extension over `ℤ` via the identity map
restricted to `ℤ`-scalars. -/
theorem isBaseChange_ratId (U : Type*) [AddCommGroup U] [Module ℚ U] :
    IsBaseChange ℚ ((LinearMap.id : U →ₗ[ℚ] U).restrictScalars ℤ) :=
  isBaseChange_restrictScalars_id ℤ ℚ U

/-- For the canonical base-change triple `(U, U, ℂ ⊗[ℚ] U)` of a `ℚ`-vector space `U`,
`rationalToComplexLinearEquiv` acts as the identity on pure tensors `z ⊗ₜ[ℚ] u`. -/
@[simp]
theorem rationalToComplexLinearEquiv_ratTensorMap_tmul (U : Type*) [AddCommGroup U] [Module ℚ U]
    (z : ℂ) (u : U) :
    rationalToComplexLinearEquiv (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U)
        (z ⊗ₜ[ℚ] u) = z ⊗ₜ[ℚ] u := by
  have hz : z ⊗ₜ[ℚ] u = z • (1 : ℂ) ⊗ₜ[ℚ] ((LinearMap.id : U →ₗ[ℚ] U).restrictScalars ℤ u) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
  conv_lhs => rw [hz]
  rw [map_smul, rationalToComplexLinearEquiv_one_tmul_ι (isBaseChange_ratId U)
    (isBaseChange_ratTensorMap ℂ U), ratTensorMap_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

section RatBilinForm
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

section FixedTriple
variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)

/-- Scalar extension of a rational bilinear form `S` on `Vℚ` to a complex bilinear form on an
abstract complexification `Vℂ` of the same integral module `Vℤ`. -/
noncomputable def ratBilinFormToComplex (S : LinearMap.BilinForm ℚ Vℚ) : LinearMap.BilinForm ℂ Vℂ :=
  LinearMap.BilinForm.congr (rationalToComplexLinearEquiv hℚ hℂ) (S.baseChange ℂ)

/-- Definitional unfolding of `ratBilinFormToComplex` as transport of `S.baseChange ℂ` along
`rationalToComplexLinearEquiv hℚ hℂ`. -/
theorem ratBilinFormToComplex_def (S : LinearMap.BilinForm ℚ Vℚ) :
    ratBilinFormToComplex hℚ hℂ S =
      LinearMap.BilinForm.congr (rationalToComplexLinearEquiv hℚ hℂ) (S.baseChange ℂ) := by rfl

/-- Evaluation of `ratBilinFormToComplex hℚ hℂ S` on images of pure tensors `z₁ ⊗ₜ[ℚ] x` and
`z₂ ⊗ₜ[ℚ] y`. -/
theorem ratBilinFormToComplex_apply_tmul (S : LinearMap.BilinForm ℚ Vℚ) (z₁ z₂ : ℂ) (x y : Vℚ) :
    ratBilinFormToComplex hℚ hℂ S
        (rationalToComplexLinearEquiv hℚ hℂ (z₁ ⊗ₜ[ℚ] x))
        (rationalToComplexLinearEquiv hℚ hℂ (z₂ ⊗ₜ[ℚ] y)) = z₁ * z₂ * (S x y : ℂ) := by
  simp only [ratBilinFormToComplex_def, LinearMap.BilinForm.congr_apply,
    LinearEquiv.symm_apply_apply, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_comm]
  rfl

/-- Evaluation of `ratBilinFormToComplex hℚ hℂ S` on images of rational vectors `1 ⊗ₜ[ℚ] x` and
`1 ⊗ₜ[ℚ] y`. -/
@[simp, grind =]
theorem ratBilinFormToComplex_apply_one_tmul (S : LinearMap.BilinForm ℚ Vℚ) (x y : Vℚ) :
    ratBilinFormToComplex hℚ hℂ S
        (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x))
        (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] y)) = (S x y : ℂ) := by
  simpa using ratBilinFormToComplex_apply_tmul hℚ hℂ S 1 1 x y

/-- Evaluation of `ratBilinFormToComplex hℚ hℂ S` on images under `rationalToComplexMap hℚ ιℂ`. -/
@[simp, grind =]
theorem ratBilinFormToComplex_apply_rationalToComplexMap (S : LinearMap.BilinForm ℚ Vℚ) (x y : Vℚ) :
    ratBilinFormToComplex hℚ hℂ S (rationalToComplexMap hℚ ιℂ x) (rationalToComplexMap hℚ ιℂ y) =
      (S x y : ℂ) := by
  rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ x,
    ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ y, ratBilinFormToComplex_apply_one_tmul]

/-- Evaluation of `ratBilinFormToComplex hℚ hℂ S` on integral lattice elements `ιℂ x` and
`ιℂ y`. -/
@[simp] theorem ratBilinFormToComplex_apply_ι (S : LinearMap.BilinForm ℚ Vℚ) (x y : Vℤ) :
    ratBilinFormToComplex hℚ hℂ S (ιℂ x) (ιℂ y) = (S (ιℚ x) (ιℚ y) : ℂ) := by
  rw [← rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ x,
    ← rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ y, ratBilinFormToComplex_apply_one_tmul]

/-- Uniqueness of the complexification `ratBilinFormToComplex hℚ hℂ S`: any complex bilinear form
agreeing with `S` on rational pure tensors `1 ⊗ₜ[ℚ] x` equals `ratBilinFormToComplex hℚ hℂ S`. -/
theorem ratBilinFormToComplex_unique (S : LinearMap.BilinForm ℚ Vℚ) (B : LinearMap.BilinForm ℂ Vℂ)
    (hB : ∀ x y : Vℚ,
      B (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] x))
        (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] y)) = (S x y : ℂ)) :
    B = ratBilinFormToComplex hℚ hℂ S := by
  ext u v
  obtain ⟨t₁, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective u
  obtain ⟨t₂, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective v
  induction t₁ using TensorProduct.inductionOn with
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]
  | tmul z₁ x =>
    induction t₂ using TensorProduct.inductionOn with
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
    | tmul z₂ y =>
      have hz (z : ℂ) (w : Vℚ) : z ⊗ₜ[ℚ] w = z • (1 : ℂ) ⊗ₜ[ℚ] w := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ratBilinFormToComplex_apply_tmul, hz z₁ x, hz z₂ y, map_smul, map_smul, map_smul,
        LinearMap.smul_apply, map_smul, hB x y, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Complexifying the rational base change `bilinForm hℚ Qint` of an integral bilinear form
recovers its direct complex base change `bilinForm hℂ Qint`. -/
@[simp] theorem ratBilinFormToComplex_bilinForm (Qint : LinearMap.BilinForm ℤ Vℤ) :
    ratBilinFormToComplex hℚ hℂ (bilinForm hℚ Qint) = bilinForm hℂ Qint :=
  bilinForm_unique hℂ Qint (ratBilinFormToComplex hℚ hℂ (bilinForm hℚ Qint)) fun x y ↦ by simp

/-- The complexification of a rational bilinear form is real with respect to `latticeConj hℂ`. -/
@[simp] theorem ratBilinFormToComplex_latticeConj (S : LinearMap.BilinForm ℚ Vℚ) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ S (latticeConj hℂ x) (latticeConj hℂ y) =
      starRingEnd ℂ (ratBilinFormToComplex hℚ hℂ S x y) := by
  obtain ⟨t₁, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective x
  obtain ⟨t₂, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective y
  induction t₁ using TensorProduct.inductionOn with
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, LinearMap.add_apply, ha₁, ha₂]
  | tmul z₁ u =>
    induction t₂ using TensorProduct.inductionOn with
    | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
    | tmul z₂ v =>
      rw [latticeConj_rationalToComplexLinearEquiv_tmul,
        latticeConj_rationalToComplexLinearEquiv_tmul, ratBilinFormToComplex_apply_tmul,
        ratBilinFormToComplex_apply_tmul, map_mul, map_mul, map_ratCast]

/-- `ratBilinFormToComplex` preserves negation of rational bilinear forms. -/
@[simp] theorem ratBilinFormToComplex_neg (S : LinearMap.BilinForm ℚ Vℚ) :
    ratBilinFormToComplex hℚ hℂ (-S) = -ratBilinFormToComplex hℚ hℂ S :=
  (ratBilinFormToComplex_unique hℚ hℂ _ _ fun _ _ ↦ by simp).symm

/-- `ratBilinFormToComplex` respects rational scalar multiplication. -/
@[simp] theorem ratBilinFormToComplex_smul (q : ℚ) (S : LinearMap.BilinForm ℚ Vℚ) :
    ratBilinFormToComplex hℚ hℂ (q • S) = (q : ℂ) • ratBilinFormToComplex hℚ hℂ S :=
  (ratBilinFormToComplex_unique hℚ hℂ _ _ fun _ _ ↦ by simp).symm

/-- `ratBilinFormToComplex` commutes with flipping the two arguments of a bilinear form. -/
@[simp] theorem ratBilinFormToComplex_flip (S : LinearMap.BilinForm ℚ Vℚ) :
    ratBilinFormToComplex hℚ hℂ S.flip = (ratBilinFormToComplex hℚ hℂ S).flip :=
  (ratBilinFormToComplex_unique hℚ hℂ _ _ fun _ _ ↦ by simp).symm

/-- If `S y x = r * S x y` on `Vℚ`, then its complexification satisfies the same symmetry relation
on `Vℂ`. -/
theorem ratBilinFormToComplex_symm_weight (S : LinearMap.BilinForm ℚ Vℚ) {r : ℚ}
    (hS : ∀ x y, S y x = r * S x y) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ S y x = (r : ℂ) * ratBilinFormToComplex hℚ hℂ S x y := by
  have hflip : S.flip = r • S := LinearMap.BilinForm.ext fun u v ↦ hS u v
  have hforms : (ratBilinFormToComplex hℚ hℂ S).flip = (r : ℂ) • ratBilinFormToComplex hℚ hℂ S := by
    rw [← ratBilinFormToComplex_flip, hflip, ratBilinFormToComplex_smul]
  simpa only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul] using
    congr($(hforms) x y)

/-- Complexification of rational bilinear forms preserves nondegeneracy. -/
theorem nondegenerate_ratBilinFormToComplex {S : LinearMap.BilinForm ℚ Vℚ} (hS : S.Nondegenerate) :
    (ratBilinFormToComplex hℚ hℂ S).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.congr (rationalToComplexLinearEquiv hℚ hℂ) (hS.baseChange ℂ)

/-- Scalar extension of rational subspaces maps the rational orthogonal complement of `U` into the
complex orthogonal complement of its complexification. -/
theorem rationalToComplexSubmodule_ratOrthogonal_le (S : LinearMap.BilinForm ℚ Vℚ)
    (U : Submodule ℚ Vℚ) :
    rationalToComplexSubmodule hℚ hℂ (LinearMap.BilinForm.orthogonal S U) ≤
      LinearMap.BilinForm.orthogonal (ratBilinFormToComplex hℚ hℂ S)
        (rationalToComplexSubmodule hℚ hℂ U) := by
  rw [rationalToComplexSubmodule_eq_span]; refine Submodule.span_le.2 ?_; rintro _ ⟨u, hu, rfl⟩
  have hker : rationalToComplexSubmodule hℚ hℂ U ≤ LinearMap.ker (LinearMap.flip
      (ratBilinFormToComplex hℚ hℂ S) (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] u))) := by
    rw [rationalToComplexSubmodule_eq_span]; refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩; simp [hu v hv]
  exact fun w hw ↦ by simpa using hker hw
end FixedTriple

/-- Complexification of rational bilinear forms is functorial under composition with `ℚ`-linear
maps via `rationalMapToComplex`. -/
theorem ratBilinFormToComplex_comp {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
    [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
    {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
    (h'ℚ : IsBaseChange ℚ ι'ℚ) (h'ℂ : IsBaseChange ℂ ι'ℂ)
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (S : LinearMap.BilinForm ℚ Vℚ) (l r : V'ℚ →ₗ[ℚ] Vℚ) :
    ratBilinFormToComplex h'ℚ h'ℂ (S.comp l r) =
      (ratBilinFormToComplex hℚ hℂ S).comp
        (rationalMapToComplex h'ℚ h'ℂ hℚ hℂ l) (rationalMapToComplex h'ℚ h'ℂ hℚ hℂ r) :=
  (ratBilinFormToComplex_unique h'ℚ h'ℂ _ _ fun x y ↦ by simp).symm

/-- Complexifying the restriction of `S` to a rational subspace `U` agrees with restricting
`ratBilinFormToComplex hℚ hℂ S` to `rationalToComplexSubmodule hℚ hℂ U`. -/
theorem ratBilinFormToComplex_restrict (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (S : LinearMap.BilinForm ℚ Vℚ) (U : Submodule ℚ Vℚ) :
    ratBilinFormToComplex (isBaseChange_integralSubmoduleToRational hℚ U)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ U) (S.restrict U) =
      (ratBilinFormToComplex hℚ hℂ S).restrict (rationalToComplexSubmodule hℚ hℂ U) := by
  have hcomp : S.restrict U = S.comp U.subtype U.subtype := by ext; rfl
  rw [hcomp, ratBilinFormToComplex_comp (isBaseChange_integralSubmoduleToRational hℚ U)
    (isBaseChange_integralSubmoduleToComplex hℚ hℂ U) hℚ hℂ, rationalMapToComplex_subtype]
  ext; rfl

/-- On the canonical base-change triple `(U, U, ℂ ⊗[ℚ] U)`, `ratBilinFormToComplex` agrees with
`LinearMap.BilinForm.baseChange ℂ`. -/
theorem ratBilinFormToComplex_ratTensorMap {U : Type*} [AddCommGroup U] [Module ℚ U]
    (S : LinearMap.BilinForm ℚ U) :
    ratBilinFormToComplex (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U) S =
      S.baseChange ℂ := by
  refine (ratBilinFormToComplex_unique (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U) S
    (S.baseChange ℂ) fun u₁ u₂ ↦ ?_).symm
  rw [rationalToComplexLinearEquiv_ratTensorMap_tmul,
    rationalToComplexLinearEquiv_ratTensorMap_tmul, LinearMap.BilinForm.baseChange_tmul,
    Algebra.smul_def, one_mul, mul_one]; rfl

/-- Evaluation of `ratBilinFormToComplex` on pure tensors in `ℂ ⊗[ℚ] U`. -/
@[simp, grind =]
theorem ratBilinFormToComplex_ratTensorMap_tmul {U : Type*} [AddCommGroup U] [Module ℚ U]
    (S : LinearMap.BilinForm ℚ U) (z₁ z₂ : ℂ) (u₁ u₂ : U) :
    ratBilinFormToComplex (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U) S
        (z₁ ⊗ₜ[ℚ] u₁) (z₂ ⊗ₜ[ℚ] u₂) = z₁ * z₂ * (S u₁ u₂ : ℂ) := by
  rw [ratBilinFormToComplex_ratTensorMap, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
    mul_comm]; rfl
end RatBilinForm

/-- Any morphism of pure Hodge structures commutes with the Weil operator. -/
theorem HodgeStructureOn.IsMorphism.commutes_weilOperator
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {n : ℤ}
    {hs₁ : HodgeStructureOn W₁ ω₁ n} {hs₂ : HodgeStructureOn W₂ ω₂ n}
    {g : W₁ →ₗ[ℂ] W₂} (hg : HodgeStructureOn.IsMorphism hs₁ hs₂ g) (x : W₁) :
    g (hs₁.weilOperator x) = hs₂.weilOperator (g x) := by
  refine hs₁.piece_induction_on
    (motive := fun w ↦ g (hs₁.weilOperator w) = hs₂.weilOperator (g w)) x
    (fun p y hy ↦ ?_) fun y z hy hz ↦ by simp [map_add, hy, hz]
  rw [hs₁.weilOperator_apply_of_mem hy, map_smul,
    hs₂.weilOperator_apply_of_mem (hg.map_piece_le p ⟨y, hy, rfl⟩)]

section RatPolarization
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

/-- The **rational Hodge–Riemann bilinear relations** for a rational bilinear form `S` on `Vℚ`
polarizing a weight-`n` pure Hodge structure `hs` on `(Vℤ, Vℚ, Vℂ)`. -/
structure IsRatPolarization (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) (S : LinearMap.BilinForm ℚ Vℚ) : Prop where
  /-- The form is symmetric in even weight and antisymmetric in odd weight. -/
  symm_weight : ∀ x y, S y x = (n.negOnePow : ℚ) * S x y
  /-- The rational form has trivial radical. -/
  nondegenerate : S.Nondegenerate
  /-- The first Hodge–Riemann relation: `F p` and `F (n + 1 - p)` are orthogonal. -/
  orthogonal : ∀ p, ∀ x ∈ hs.F p, ∀ y ∈ hs.F (n + 1 - p),
    ratBilinFormToComplex hℚ hℂ S x y = 0
  /-- The second Hodge–Riemann relation: `i^(2p - n) S x (conj x)` is positive on `H^{p, n-p}`. -/
  positive : ∀ p, ∀ x ∈ hs.piece p, x ≠ 0 →
    0 < Complex.I ^ (2 * p - n) * ratBilinFormToComplex hℚ hℂ S x (latticeConj hℂ x)

/-- Unfolded characterization of `IsRatPolarization` in terms of `(-1)^n`-symmetry, nondegeneracy,
and the first and second Hodge–Riemann bilinear relations. -/
@[grind =]
theorem isRatPolarization_iff {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {S : LinearMap.BilinForm ℚ Vℚ} :
    IsRatPolarization hℚ hℂ hs S ↔
      (∀ x y, S y x = (n.negOnePow : ℚ) * S x y) ∧
        S.Nondegenerate ∧
        (∀ p, ∀ x ∈ hs.F p, ∀ y ∈ hs.F (n + 1 - p),
          ratBilinFormToComplex hℚ hℂ S x y = 0) ∧
        (∀ p, ∀ x ∈ hs.piece p, x ≠ 0 →
          0 < Complex.I ^ (2 * p - n) * ratBilinFormToComplex hℚ hℂ S x (latticeConj hℂ x)) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A **rational polarization** of a pure Hodge structure: a rational bilinear form bundled with
its Hodge–Riemann bilinear relations. -/
@[ext]
structure RatPolarization (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) where
  /-- The underlying rational bilinear form. -/
  S : LinearMap.BilinForm ℚ Vℚ
  /-- Proof that `S` satisfies the rational Hodge–Riemann relations. -/
  isRatPolarization : IsRatPolarization hℚ hℂ hs S

/-- A pure Hodge structure is **rationally polarizable** when some rational bilinear form on `Vℚ`
satisfies the Hodge–Riemann bilinear relations. -/
def IsRatPolarizable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : HodgeStructure hℂ n) : Prop :=
  ∃ S : LinearMap.BilinForm ℚ Vℚ, IsRatPolarization hℚ hℂ hs S

/-- Unfolded characterization of `IsRatPolarizable` as existence of a rationally polarizing bilinear
form on `Vℚ`. -/
@[grind =]
theorem isRatPolarizable_iff {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} :
    IsRatPolarizable hℚ hℂ hs ↔ ∃ S : LinearMap.BilinForm ℚ Vℚ, IsRatPolarization hℚ hℂ hs S :=
  Iff.rfl

/-- Any bundled rational polarization witnesses that its underlying pure Hodge structure is
rationally polarizable. -/
theorem RatPolarization.isRatPolarizable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} (P : RatPolarization hℚ hℂ hs) :
    IsRatPolarizable hℚ hℂ hs := ⟨P.S, P.isRatPolarization⟩

/-- A pure Hodge structure is rationally polarizable if and only if the type of bundled rational
polarizations `RatPolarization hℚ hℂ hs` is nonempty. -/
theorem isRatPolarizable_iff_nonempty {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} :
    IsRatPolarizable hℚ hℂ hs ↔ Nonempty (RatPolarization hℚ hℂ hs) :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨⟨S, hS⟩⟩, fun ⟨P⟩ ↦ P.isRatPolarizable⟩

/-- Specialization of `IsRatPolarization` to a pure Hodge structure on `ℂ ⊗[ℚ] U`. -/
abbrev IsGradedRatPolarization {U : Type*} [AddCommGroup U] [Module ℚ U] {n : ℤ}
    (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ U) n) (S : LinearMap.BilinForm ℚ U) : Prop :=
  IsRatPolarization (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U) hs S

/-- Specialization of `IsRatPolarizable` to a pure Hodge structure on `ℂ ⊗[ℚ] U`. -/
abbrev IsGradedRatPolarizable {U : Type*} [AddCommGroup U] [Module ℚ U] {n : ℤ}
    (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ U) n) : Prop :=
  IsRatPolarizable (isBaseChange_ratId U) (isBaseChange_ratTensorMap ℂ U) hs

namespace IsRatPolarization
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} {S : LinearMap.BilinForm ℚ Vℚ}

/-- Every rationally polarizing bilinear form is reflexive. -/
theorem isRefl (h : IsRatPolarization hℚ hℂ hs S) : S.IsRefl := by
  intro x y hxy; rw [h.symm_weight x y, hxy, mul_zero]

/-- The complexification of a weight-`n` rational polarization is `(-1)^n`-symmetric on `Vℂ`. -/
theorem complex_symm_weight (h : IsRatPolarization hℚ hℂ hs S) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ S y x =
      (n.negOnePow : ℤ) * ratBilinFormToComplex hℚ hℂ S x y := by
  simpa using ratBilinFormToComplex_symm_weight hℚ hℂ S h.symm_weight x y

/-- The complexification of a rational polarization is nondegenerate on `Vℂ`. -/
theorem complex_nondegenerate (h : IsRatPolarization hℚ hℂ hs S) :
    (ratBilinFormToComplex hℚ hℂ S).Nondegenerate :=
  nondegenerate_ratBilinFormToComplex hℚ hℂ h.nondegenerate

/-- Conjugate first Hodge–Riemann relation: `hs.conjF p` and `hs.conjF (n + 1 - p)` are orthogonal
for the complexified polarizing form. -/
theorem orthogonal_conjF (h : IsRatPolarization hℚ hℂ hs S) (p : ℤ) {x y : Vℂ}
    (hx : x ∈ hs.conjF p) (hy : y ∈ hs.conjF (n + 1 - p)) :
    ratBilinFormToComplex hℚ hℂ S x y = 0 := by
  have hx' : latticeConj hℂ x ∈ hs.F p := by simpa using (hs.mem_conjF_iff p x).mp hx
  have hy' : latticeConj hℂ y ∈ hs.F (n + 1 - p) := by
    simpa using (hs.mem_conjF_iff (n + 1 - p) y).mp hy
  have hzero := h.orthogonal p _ hx' _ hy'
  rw [ratBilinFormToComplex_latticeConj] at hzero
  simpa using congrArg (starRingEnd ℂ) hzero

/-- **Orthogonality of Hodge components** under a rational polarization. -/
theorem orthogonal_piece (h : IsRatPolarization hℚ hℂ hs S) {p p' : ℤ} (hpp : p + p' ≠ n)
    {x y : Vℂ} (hx : x ∈ hs.piece p) (hy : y ∈ hs.piece p') :
    ratBilinFormToComplex hℚ hℂ S x y = 0 := by
  rcases lt_or_gt_of_ne hpp with hlt | hgt
  · exact h.orthogonal_conjF (n - p) (hs.piece_le_conjF p hx)
      (hs.conjF_antitone (by omega) (hs.piece_le_conjF p' hy))
  · exact h.orthogonal p x (hs.piece_le_F p hx) y (hs.F_antitone (by omega) (hs.piece_le_F p' hy))

/-- For every nonzero `x ∈ hs.piece p`, the pairing of `x` with its conjugate `latticeConj hℂ x`
under the complexified polarizing form is nonzero. -/
theorem pairing_conj_ne_zero (h : IsRatPolarization hℚ hℂ hs S) {p : ℤ} {x : Vℂ}
    (hx : x ∈ hs.piece p) (hx0 : x ≠ 0) :
    ratBilinFormToComplex hℚ hℂ S x (latticeConj hℂ x) ≠ 0 := fun hzero ↦ by
  have hpos := h.positive p x hx hx0; rw [hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- A Hodge projection of a vector orthogonal to a component-spanned subspace remains orthogonal to
it under a rational polarization. -/
theorem proj_mem_orthogonal (h : IsRatPolarization hℚ hℂ hs S) {A : Submodule ℂ Vℂ}
    (hA : A ≤ ⨆ q, A ⊓ hs.piece q) {x : Vℂ}
    (hx : x ∈ LinearMap.BilinForm.orthogonal (ratBilinFormToComplex hℚ hℂ S) A) (p : ℤ) :
    hs.proj p x ∈ LinearMap.BilinForm.orthogonal (ratBilinFormToComplex hℚ hℂ S) A := by
  have hker : A ≤ LinearMap.ker
      (LinearMap.flip (ratBilinFormToComplex hℚ hℂ S) (hs.proj p x)) := by
    refine hA.trans (iSup_le fun q w hw ↦ ?_)
    simp only [LinearMap.mem_ker, LinearMap.flip_apply]
    rcases eq_or_ne (q + p) n with hqp | hqp
    · have hcomp : (ratBilinFormToComplex hℚ hℂ S w) ∘ₗ hs.proj p =
          ratBilinFormToComplex hℚ hℂ S w := hs.addHom_ext_of_piece fun p' y hy ↦ by
        rcases eq_or_ne p' p with rfl | hp'
        · simp [hs.proj_apply_of_mem hy]
        · rw [LinearMap.comp_apply, hs.proj_apply_eq_zero_of_mem_of_ne hy hp', map_zero]
          exact (h.orthogonal_piece (by omega) hw.2 hy).symm
      simpa using (DFunLike.congr_fun hcomp x).trans (hx w hw.1)
    · exact h.orthogonal_piece hqp hw.2 (hs.proj_mem p x)
  exact fun w hw ↦ by simpa using hker hw

/-- The complex orthogonal complement of a component-spanned subspace under a rational polarization
is again spanned by its intersections with the Hodge components. -/
theorem orthogonal_le_iSup_inf_piece (h : IsRatPolarization hℚ hℂ hs S) {A : Submodule ℂ Vℂ}
    (hA : A ≤ ⨆ q, A ⊓ hs.piece q) :
    LinearMap.BilinForm.orthogonal (ratBilinFormToComplex hℚ hℂ S) A ≤
      ⨆ p, LinearMap.BilinForm.orthogonal (ratBilinFormToComplex hℚ hℂ S) A ⊓ hs.piece p :=
  fun x hx ↦ hs.mem_iSup_of_proj_mem fun p ↦ ⟨h.proj_mem_orthogonal hA hx p, hs.proj_mem p x⟩

/-- The Weil operator is an isometry of the complexified rational polarizing form. -/
theorem isOrthogonal_weilOperator (h : IsRatPolarization hℚ hℂ hs S) :
    (ratBilinFormToComplex hℚ hℂ S).IsOrthogonal hs.weilOperator := by
  have key : ((ratBilinFormToComplex hℚ hℂ S) ∘ₗ hs.weilOperator).compl₂ hs.weilOperator =
      ratBilinFormToComplex hℚ hℂ S :=
    hs.addHom_ext_of_piece fun p x hx ↦ hs.addHom_ext_of_piece fun p' y hy ↦ by
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
      by_cases hpp : p + p' = n
      · rw [hs.weilOperator_apply_of_mem hx, hs.weilOperator_apply_of_mem hy]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← zpow_add₀ Complex.I_ne_zero,
          show 2 * p' - n + (2 * p - n) = 0 by omega, zpow_zero, one_mul]
      · rw [h.orthogonal_piece hpp (hs.weilOperator_mem_piece hx) (hs.weilOperator_mem_piece hy),
          h.orthogonal_piece hpp hx hy]
  intro x y; simpa using DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- Positive rational rescalings preserve rational polarizations. -/
theorem smul {q : ℚ} (hq : 0 < q) (h : IsRatPolarization hℚ hℂ hs S) :
    IsRatPolarization hℚ hℂ hs (q • S) where
  symm_weight x y := by simp only [LinearMap.smul_apply, smul_eq_mul, h.symm_weight x y]; ring
  nondegenerate := ⟨fun x hx ↦ h.nondegenerate.1 x fun y ↦
      (mul_eq_zero.mp (by simpa using hx y)).resolve_left hq.ne',
    fun y hy ↦ h.nondegenerate.2 y fun x ↦
      (mul_eq_zero.mp (by simpa using hy x)).resolve_left hq.ne'⟩
  orthogonal p x hx y hy := by simp [h.orthogonal p x hx y hy]
  positive p x hx hx0 := by
    rw [ratBilinFormToComplex_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    have hpos := h.positive p x hx hx0
    have hcomm : Complex.I ^ (2 * p - n) * ((q : ℂ) *
        ratBilinFormToComplex hℚ hℂ S x (latticeConj hℂ x)) =
        ((q : ℝ) : ℂ) * (Complex.I ^ (2 * p - n) *
          ratBilinFormToComplex hℚ hℂ S x (latticeConj hℂ x)) := by
      rw [Complex.ofReal_ratCast]; ring
    rw [hcomm]; rw [Complex.pos_iff] at hpos ⊢
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← hpos.2, mul_zero]
    exact ⟨mul_pos (Rat.cast_pos.mpr hq) hpos.1, rfl⟩

/-- A rational form polarizing a pure Hodge structure also polarizes each of its Tate twists. -/
theorem tateTwist (h : IsRatPolarization hℚ hℂ hs S) (m : ℤ) :
    IsRatPolarization hℚ hℂ (hs.tateTwist m) S where
  symm_weight x y := by
    rw [show (n - 2 * m).negOnePow = n.negOnePow by
      rw [Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]]
    exact h.symm_weight x y
  nondegenerate := h.nondegenerate
  orthogonal p x hx y hy := by
    rw [HodgeStructureOn.tateTwist_F] at hx hy
    rw [show n - 2 * m + 1 - p + m = n + 1 - (p + m) by ring] at hy
    exact h.orthogonal (p + m) x hx y hy
  positive p x hx hx0 := by
    rw [HodgeStructureOn.tateTwist_piece] at hx
    rw [show 2 * p - (n - 2 * m) = 2 * (p + m) - n by ring]
    exact h.positive (p + m) x hx hx0

/-- Transport of a rational polarization to any Hodge structure with translated filtration
`hs'.F p = hs.F (p + m)` in weight `n' = n - 2 * m`. -/
theorem of_F_eq_F_add (h : IsRatPolarization hℚ hℂ hs S) {n' : ℤ} {hs' : HodgeStructure hℂ n'}
    (m : ℤ) (hn : n' = n - 2 * m) (hF : ∀ p, hs'.F p = hs.F (p + m)) :
    IsRatPolarization hℚ hℂ hs' S := by
  subst hn
  obtain rfl : hs' = hs.tateTwist m := HodgeStructureOn.ext (funext fun p ↦ by
    rw [HodgeStructureOn.tateTwist_F, hF p])
  exact h.tateTwist m
end IsRatPolarization

/-- Every integral polarization induces a rational polarization via `IsBaseChange.bilinForm`. -/
theorem IsPolarization.isRatPolarization (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {Qint : LinearMap.BilinForm ℤ Vℤ}
    (hQ : IsPolarization hℂ hs Qint) :
    IsRatPolarization hℚ hℂ hs (bilinForm hℚ Qint) where
  symm_weight x y := by simpa using bilinForm_apply_symm hℚ Qint hQ.symm_weight x y
  nondegenerate := by
    rw [bilinForm_def]
    exact LinearMap.BilinForm.Nondegenerate.congr hℚ.equiv
      (hQ.nondegenerate.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ))
  orthogonal p x hx y hy := by rw [ratBilinFormToComplex_bilinForm]; exact hQ.orthogonal p x hx y hy
  positive p x hx hx0 := by rw [ratBilinFormToComplex_bilinForm]; exact hQ.positive p x hx hx0

/-- Every integrally polarizable pure Hodge structure is rationally polarizable. -/
theorem IsPolarizable.isRatPolarizable (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} (h : IsPolarizable hℂ hs) :
    IsRatPolarizable hℚ hℂ hs := by
  obtain ⟨P⟩ := isPolarizable_iff_nonempty.mp h
  exact ⟨bilinForm hℚ P.Qint, P.isPolarization.isRatPolarization hℚ⟩

namespace RatPolarization
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}

/-- **The Hodge form** of a rational polarization: `h u v = Sℂ (C (conj u)) v`. -/
noncomputable def hodgeForm (P : RatPolarization hℚ hℂ hs) :
    Vℂ →ₛₗ[starRingEnd ℂ] Vℂ →ₗ[ℂ] ℂ :=
  (ratBilinFormToComplex hℚ hℂ P.S ∘ₗ hs.weilOperator) ∘ₛₗ latticeConj hℂ

/-- Evaluation formula for the Hodge form `P.hodgeForm u v = Sℂ (C (conj u)) v`. -/
theorem hodgeForm_apply (P : RatPolarization hℚ hℂ hs) (u v : Vℂ) :
    P.hodgeForm u v =
      ratBilinFormToComplex hℚ hℂ P.S (hs.weilOperator (latticeConj hℂ u)) v := by rfl

/-- Conjugate evaluation formula for the Hodge form:
`P.hodgeForm u v = conj (Sℂ (C u) (conj v))`. -/
theorem hodgeForm_eq_conj (P : RatPolarization hℚ hℂ hs) (u v : Vℂ) :
    P.hodgeForm u v =
      starRingEnd ℂ (ratBilinFormToComplex hℚ hℂ P.S (hs.weilOperator u) (latticeConj hℂ v)) := by
  have hconj : latticeConj hℂ (hs.weilOperator u) = hs.weilOperator (latticeConj hℂ u) := by
    simpa only [latticeConjugation_toEquiv_apply] using hs.conj_weilOperator u
  rw [← ratBilinFormToComplex_latticeConj hℚ hℂ P.S, hconj, latticeConj_apply_apply,
    hodgeForm_apply]

private theorem negOnePow_cast_complex (k : ℤ) : ((k.negOnePow : ℤ) : ℂ) = (-1 : ℂ) ^ k := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even _ hk, hk.neg_one_zpow]; norm_num
  · rw [Int.negOnePow_odd _ hk, hk.neg_one_zpow]; norm_num

/-- **The Hodge form of a rational polarization is Hermitian.** -/
theorem isSymm_hodgeForm (P : RatPolarization hℚ hℂ hs) : P.hodgeForm.IsSymm where
  eq u v := by
    rw [hodgeForm_eq_conj, Complex.conj_conj, hodgeForm_apply]
    have hsquare : hs.weilOperator (hs.weilOperator u) = ((-1 : ℂ) ^ n) • u := by
      simpa using DFunLike.congr_fun hs.weilOperator_comp_weilOperator u
    calc ratBilinFormToComplex hℚ hℂ P.S (hs.weilOperator u) (latticeConj hℂ v)
        = ratBilinFormToComplex hℚ hℂ P.S (hs.weilOperator (hs.weilOperator u))
            (hs.weilOperator (latticeConj hℂ v)) :=
          (P.isRatPolarization.isOrthogonal_weilOperator _ _).symm
      _ = ((-1 : ℂ) ^ n) *
            ratBilinFormToComplex hℚ hℂ P.S u (hs.weilOperator (latticeConj hℂ v)) := by
          rw [hsquare, map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = ratBilinFormToComplex hℚ hℂ P.S (hs.weilOperator (latticeConj hℂ v)) u := by
          rw [P.isRatPolarization.complex_symm_weight u _, negOnePow_cast_complex]

/-- The Hodge form of a rational polarization is strictly positive on every nonzero vector in a
single Hodge component `hs.piece p`. -/
theorem hodgeForm_pos_of_mem_piece (P : RatPolarization hℚ hℂ hs) {p : ℤ} {x : Vℂ}
    (hx : x ∈ hs.piece p) (hx0 : x ≠ 0) : 0 < P.hodgeForm x x := by
  rw [hodgeForm_apply, ← latticeConjugation_toEquiv_apply,
    hs.apply_weilOperator_conj_self_of_mem_piece _ P.isRatPolarization.complex_symm_weight hx,
    latticeConjugation_toEquiv_apply]
  exact P.isRatPolarization.positive p x hx hx0

/-- Distinct Hodge components are orthogonal for the Hodge form of a rational polarization. -/
theorem hodgeForm_eq_zero_of_mem_piece (P : RatPolarization hℚ hℂ hs) {p p' : ℤ} (hpp : p ≠ p')
    {x y : Vℂ} (hx : x ∈ hs.piece p) (hy : y ∈ hs.piece p') : P.hodgeForm x y = 0 := by
  have hconj_mem : latticeConj hℂ x ∈ hs.piece (n - p) := by simpa using hs.conj_mem_piece hx
  rw [hodgeForm_apply]
  exact P.isRatPolarization.orthogonal_piece (by omega)
    (hs.weilOperator_mem_piece hconj_mem) hy

/-- **Positive definiteness of the Hodge form** of a rational polarization. -/
theorem hodgeForm_self_pos (P : RatPolarization hℚ hℂ hs) {x : Vℂ} (hx : x ≠ 0) :
    0 < P.hodgeForm x x := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp hs.piece x).mp
    (hs.iSup_piece_eq_top ▸ Submodule.mem_top)
  rw [Finsupp.sum] at hx ⊢
  have hexpand : P.hodgeForm (∑ p ∈ f.support, f p) (∑ p ∈ f.support, f p) =
      ∑ p ∈ f.support, P.hodgeForm (f p) (f p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_single q
      (fun p _ hpq ↦ P.hodgeForm_eq_zero_of_mem_piece hpq (hf p) (hf q))
      fun hq' ↦ absurd hq hq'
  rw [hexpand]
  refine Finset.sum_pos' (fun p _ ↦ ?_) ?_
  · rcases eq_or_ne (f p) 0 with h0 | h0
    · simp [h0]
    · exact (P.hodgeForm_pos_of_mem_piece (hf p) h0).le
  · obtain ⟨p, hp, hfp⟩ : ∃ p ∈ f.support, f p ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hx (Finset.sum_eq_zero hcon)
    exact ⟨p, hp, P.hodgeForm_pos_of_mem_piece (hf p) hfp⟩

/-- A vector has zero self-pairing under the Hodge form of a rational polarization if and only if
it is zero. -/
@[simp] theorem hodgeForm_self_eq_zero_iff (P : RatPolarization hℚ hℂ hs) {x : Vℂ} :
    P.hodgeForm x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact absurd h (P.hodgeForm_self_pos hx).ne', fun h ↦ by simp [h]⟩

/-- The Hodge form of a rational polarization is nondegenerate. -/
theorem hodgeForm_nondegenerate (P : RatPolarization hℚ hℂ hs) :
    LinearMap.Nondegenerate P.hodgeForm :=
  ⟨fun x hx ↦ P.hodgeForm_self_eq_zero_iff.mp (hx x),
    fun y hy ↦ P.hodgeForm_self_eq_zero_iff.mp (hy y)⟩
end RatPolarization

/-- **Pullback of rational polarizations along injective rational Hodge morphisms.** -/
theorem IsRatPolarization.comp {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
    [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
    {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
    {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs' : HodgeStructure h'ℂ n} {hs : HodgeStructure hℂ n}
    {S : LinearMap.BilinForm ℚ Vℚ} (hS : IsRatPolarization hℚ hℂ hs S)
    {f : V'ℚ →ₗ[ℚ] Vℚ} (hf_inj : Function.Injective f)
    (hf : HodgeStructureOn.IsMorphism hs' hs (rationalMapToComplex h'ℚ h'ℂ hℚ hℂ f)) :
    IsRatPolarization h'ℚ h'ℂ hs' (S.comp f f) := by
  let fℂ := rationalMapToComplex h'ℚ h'ℂ hℚ hℂ f
  have hfℂ_inj : Function.Injective fℂ := by
    rwa [← LinearMap.ker_eq_bot, ker_rationalMapToComplex, rationalToComplexSubmodule_eq_bot_iff,
      LinearMap.ker_eq_bot]
  have hsymm : ∀ x y, S.comp f f y x = (n.negOnePow : ℚ) * S.comp f f x y := fun x y ↦
    hS.symm_weight (f x) (f y)
  refine ⟨hsymm, ?_, fun p x hx y hy ↦ ?_, fun p x hx hx0 ↦ ?_⟩
  · refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y hxy ↦ by
      rw [hsymm, hxy, mul_zero]).mpr fun v hv ↦ ?_
    let P : RatPolarization hℚ hℂ hs := ⟨S, hS⟩
    let u : V'ℂ := rationalToComplexLinearEquiv h'ℚ h'ℂ (1 ⊗ₜ[ℚ] v)
    have hzero : ∀ z : V'ℂ, ratBilinFormToComplex hℚ hℂ S (fℂ u) (fℂ z) = 0 := fun z ↦ by
      rw [← LinearMap.BilinForm.comp_apply, ← ratBilinFormToComplex_comp h'ℚ h'ℂ hℚ hℂ S f f]
      obtain ⟨t, rfl⟩ := (rationalToComplexLinearEquiv h'ℚ h'ℂ).surjective z
      induction t using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂, add_zero]
      | tmul c w =>
        change ratBilinFormToComplex h'ℚ h'ℂ (S.comp f f)
          (rationalToComplexLinearEquiv h'ℚ h'ℂ (1 ⊗ₜ[ℚ] v))
          (rationalToComplexLinearEquiv h'ℚ h'ℂ (c ⊗ₜ[ℚ] w)) = 0
        rw [ratBilinFormToComplex_apply_tmul, hv w, Rat.cast_zero, mul_zero]
    have hconj_u : latticeConj hℂ (fℂ u) = fℂ u := by
      rw [← rationalMapToComplex_commutes_conj h'ℚ h'ℂ hℚ hℂ f u,
        latticeConj_rationalToComplexLinearEquiv_one_tmul]
    have hnorm : P.hodgeForm (fℂ u) (fℂ u) =
        (n.negOnePow : ℤ) * ratBilinFormToComplex hℚ hℂ S (fℂ u) (fℂ (hs'.weilOperator u)) := by
      rw [P.hodgeForm_apply, hconj_u, hS.complex_symm_weight, hf.commutes_weilOperator]
    have hu : u = 0 := hfℂ_inj <| (P.hodgeForm_self_eq_zero_iff.mp
      (by rw [hnorm, hzero, mul_zero])).trans (map_zero fℂ).symm
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V'ℚ v).mp
      ((rationalToComplexLinearEquiv h'ℚ h'ℂ).map_eq_zero_iff.mp hu)
  · rw [ratBilinFormToComplex_comp h'ℚ h'ℂ hℚ hℂ S f f, LinearMap.BilinForm.comp_apply]
    exact hS.orthogonal p _ (hf.map_F_le p ⟨x, hx, rfl⟩) _ (hf.map_F_le _ ⟨y, hy, rfl⟩)
  · rw [ratBilinFormToComplex_comp h'ℚ h'ℂ hℚ hℂ S f f, LinearMap.BilinForm.comp_apply,
      rationalMapToComplex_commutes_conj]
    exact hS.positive p (fℂ x) (hf.map_piece_le p ⟨x, hx, rfl⟩)
      fun h0 ↦ hx0 (hfℂ_inj (h0.trans (map_zero fℂ).symm))

/-- **Induced rational polarization on a rational Hodge substructure.** -/
theorem IsRatPolarization.restrictSubstructure {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
    {n : ℤ} {hs : HodgeStructure hℂ n} {S : LinearMap.BilinForm ℚ Vℚ}
    (hS : IsRatPolarization hℚ hℂ hs S) (W : RationalHodgeSubstructure hℚ hs) :
    IsRatPolarization (isBaseChange_integralSubmoduleToRational hℚ W.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ W.WQ) W.hodgeStructure (S.restrict W.WQ) := by
  rw [show S.restrict W.WQ = S.comp W.WQ.subtype W.WQ.subtype by ext; rfl]
  exact hS.comp (Submodule.injective_subtype W.WQ)
    (by rw [rationalMapToComplex_subtype]; exact W.isMorphism_subtype)

namespace RationalHodgeSubstructure
section Disjoint
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} {S : LinearMap.BilinForm ℚ Vℚ}

/-- A rational polarization is nondegenerate on every rational Hodge substructure: `W.WQ` meets its
rational orthogonal complement trivially. -/
theorem disjoint_WQ_ratOrthogonal (hS : IsRatPolarization hℚ hℂ hs S)
    (W : RationalHodgeSubstructure hℚ hs) :
    Disjoint W.WQ (LinearMap.BilinForm.orthogonal S W.WQ) := by
  rw [Submodule.disjoint_def]; intro x hxW hxO
  exact congrArg Subtype.val
    ((hS.restrictSubstructure W).nondegenerate.2 ⟨x, hxW⟩ fun y ↦ hxO y.1 y.2)

/-- A rational polarization is nondegenerate on the complexification of every rational Hodge
substructure. -/
theorem disjoint_WC_ratOrthogonal (hS : IsRatPolarization hℚ hℂ hs S)
    (W : RationalHodgeSubstructure hℚ hs) :
    Disjoint W.WC (LinearMap.BilinForm.orthogonal (ratBilinFormToComplex hℚ hℂ S) W.WC) := by
  rw [Submodule.disjoint_def]; intro x hxWC hxO
  have hnd := (hS.restrictSubstructure W).complex_nondegenerate
  rw [ratBilinFormToComplex_restrict] at hnd
  exact congrArg Subtype.val
    (hnd.2 ⟨x, W.WC_def ▸ hxWC⟩ fun y ↦ hxO y.1 (W.WC_def.symm ▸ y.2))
end Disjoint

section FiniteDimensional
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} [Module.Finite ℚ Vℚ]

private theorem isCompl_WQ_orthogonal_aux (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) : IsCompl W.WQ (P.S.orthogonal W.WQ) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint P.isRatPolarization.isRefl).2
    (disjoint_WQ_ratOrthogonal P.isRatPolarization W)

private theorem isCompl_WC_rationalToComplexSubmodule_orthogonal_aux
    (P : RatPolarization hℚ hℂ hs) (W : RationalHodgeSubstructure hℚ hs) :
    IsCompl W.WC (rationalToComplexSubmodule hℚ hℂ (P.S.orthogonal W.WQ)) := by
  refine ⟨(disjoint_WC_ratOrthogonal P.isRatPolarization W).mono_right
    (W.WC_def ▸ rationalToComplexSubmodule_ratOrthogonal_le hℚ hℂ P.S W.WQ), ?_⟩
  rw [codisjoint_iff, W.WC_def, ← rationalToComplexSubmodule_sup,
    (isCompl_WQ_orthogonal_aux P W).sup_eq_top, rationalToComplexSubmodule_top]

/-- Over a finite-dimensional rational carrier `Vℚ`, the complexification of the rational
orthogonal complement of a rational Hodge substructure equals its complex orthogonal complement. -/
theorem rationalToComplexSubmodule_ratOrthogonal (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) :
    rationalToComplexSubmodule hℚ hℂ (P.S.orthogonal W.WQ) =
      (ratBilinFormToComplex hℚ hℂ P.S).orthogonal W.WC :=
  (le_iff_eq_of_codisjoint_of_disjoint
    (isCompl_WC_rationalToComplexSubmodule_orthogonal_aux P W).symm.codisjoint
    (disjoint_WC_ratOrthogonal P.isRatPolarization W)).1
    (W.WC_def ▸ rationalToComplexSubmodule_ratOrthogonal_le hℚ hℂ P.S W.WQ)

/-- **The rational orthogonal complement of a rational Hodge substructure** with respect to a
rational polarization `P` on a finite-dimensional rational space `Vℚ`. -/
noncomputable def ratOrthogonal (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) : RationalHodgeSubstructure hℚ hs where
  WQ := P.S.orthogonal W.WQ
  hodge_spanning := by
    rw [rationalToComplexSubmodule_ratOrthogonal P W]
    exact le_antisymm
      (P.isRatPolarization.orthogonal_le_iSup_inf_piece W.WC_eq_iSup_inf_piece.le)
      (iSup_le fun _ ↦ inf_le_left)

/-- The underlying rational subspace of `ratOrthogonal P W` is `P.S.orthogonal W.WQ`. -/
@[simp] theorem ratOrthogonal_WQ (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) : (ratOrthogonal P W).WQ = P.S.orthogonal W.WQ := by rfl

/-- The complexified subspace of `ratOrthogonal P W` is the complex orthogonal complement of
`W.WC` under `ratBilinFormToComplex hℚ hℂ P.S`. -/
@[simp] theorem ratOrthogonal_WC (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) :
    (ratOrthogonal P W).WC = (ratBilinFormToComplex hℚ hℂ P.S).orthogonal W.WC := by
  rw [WC_def, ratOrthogonal_WQ, rationalToComplexSubmodule_ratOrthogonal]

/-- **A rational polarization splits off every rational Hodge substructure** over `ℚ`. -/
theorem isCompl_WQ_ratOrthogonal_WQ (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) : IsCompl W.WQ (ratOrthogonal P W).WQ :=
  isCompl_WQ_orthogonal_aux P W

/-- **A rational polarization splits off every rational Hodge substructure** in the lattice of
rational Hodge substructures. -/
theorem isCompl_ratOrthogonal (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) : IsCompl W (ratOrthogonal P W) :=
  isCompl_iff_WQ.2 (isCompl_WQ_ratOrthogonal_WQ P W)

/-- **A rational polarization splits off every rational Hodge substructure** after
complexification. -/
theorem isCompl_WC_ratOrthogonal_WC (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) : IsCompl W.WC (ratOrthogonal P W).WC := by
  rw [ratOrthogonal_WC, ← rationalToComplexSubmodule_ratOrthogonal P W]
  exact isCompl_WC_rationalToComplexSubmodule_orthogonal_aux P W

/-- Restricting a rational polarization `P` to the orthogonal complement `ratOrthogonal P W` yields
a rational polarization of `(ratOrthogonal P W).hodgeStructure`. -/
theorem isRatPolarization_ratOrthogonal (P : RatPolarization hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) :
    IsRatPolarization (isBaseChange_integralSubmoduleToRational hℚ (ratOrthogonal P W).WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ (ratOrthogonal P W).WQ)
      (ratOrthogonal P W).hodgeStructure (P.S.restrict (ratOrthogonal P W).WQ) :=
  P.isRatPolarization.restrictSubstructure (ratOrthogonal P W)

/-- **Every rational Hodge substructure of a rationally polarizable pure Hodge structure is a direct
summand**: the lattice of rational Hodge substructures is complemented. -/
theorem complementedLattice_of_isRatPolarizable (h : IsRatPolarizable hℚ hℂ hs) :
    ComplementedLattice (RationalHodgeSubstructure hℚ hs) :=
  let ⟨P⟩ := isRatPolarizable_iff_nonempty.1 h
  ⟨fun W ↦ ⟨ratOrthogonal P W, isCompl_ratOrthogonal P W⟩⟩

/-- **Every rational Hodge substructure of a rationally polarizable pure Hodge structure is a finite
direct sum of simple substructures.** -/
theorem exists_finset_isAtom_sup_eq_of_isRatPolarizable (h : IsRatPolarizable hℚ hℂ hs)
    (W : RationalHodgeSubstructure hℚ hs) :
    ∃ s : Finset (RationalHodgeSubstructure hℚ hs),
      (∀ U ∈ s, IsAtom U) ∧ s.SupIndep id ∧ s.sup id = W :=
  have : ComplementedLattice (RationalHodgeSubstructure hℚ hs) :=
    complementedLattice_of_isRatPolarizable h
  _root_.TauCeti.exists_finset_isAtom_sup_eq W
end FiniteDimensional
end RationalHodgeSubstructure

/-- **Semisimplicity of rationally polarizable pure Hodge structures.** Over a finite-dimensional
rational space `Vℚ`, every rationally polarizable pure Hodge structure is the direct sum of finitely
many simple rational Hodge substructures. -/
theorem exists_finset_isAtom_sup_eq_top_of_isRatPolarizable [Module.Finite ℚ Vℚ]
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}
    (h : IsRatPolarizable hℚ hℂ hs) :
    ∃ s : Finset (RationalHodgeSubstructure hℚ hs),
      (∀ U ∈ s, IsAtom U) ∧ s.SupIndep id ∧ s.sup id = ⊤ :=
  RationalHodgeSubstructure.exists_finset_isAtom_sup_eq_of_isRatPolarizable h ⊤

section OrthogonalAssembly
variable {ι : Type*} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} {W : ι → RationalHodgeSubstructure hℚ hs}

/-- **Orthogonal spanning assembly of rational polarizations.** -/
theorem IsRatPolarization.of_iSup_eq_top_orthogonal {S : LinearMap.BilinForm ℚ Vℚ}
    (hspan : ⨆ i, (W i).WQ = ⊤)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ (W i).WQ, ∀ y ∈ (W j).WQ, S x y = 0)
    (hpol : ∀ i, IsRatPolarization (isBaseChange_integralSubmoduleToRational hℚ (W i).WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ (W i).WQ)
      (W i).hodgeStructure (S.restrict (W i).WQ)) :
    IsRatPolarization hℚ hℂ hs S := by
  let Sℂ := ratBilinFormToComplex hℚ hℂ S
  have hsymm : ∀ x y, S y x = (n.negOnePow : ℚ) * S x y := fun x y ↦ by
    refine Submodule.iSup_induction (fun i ↦ (W i).WQ) (motive := fun u ↦
      S y u = (n.negOnePow : ℚ) * S u y) (hspan ▸ Submodule.mem_top) (fun i u hu ↦ ?_) (by simp)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
    refine Submodule.iSup_induction (fun j ↦ (W j).WQ) (motive := fun v ↦
      S v u = (n.negOnePow : ℚ) * S u v) (hspan ▸ Submodule.mem_top) (fun j v hv ↦ ?_) (by simp)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
    by_cases hij : i = j
    · subst hij; exact (hpol i).symm_weight ⟨u, hu⟩ ⟨v, hv⟩
    · rw [horth j i (Ne.symm hij) v hv u hu, horth i j hij u hu v hv, mul_zero]
  have horthℂ : ∀ i j, i ≠ j → ∀ x ∈ (W i).WC, ∀ y ∈ (W j).WC, Sℂ x y = 0 := by
    intro i j hij x hx y hy
    rw [(W i).WC_def, rationalToComplexSubmodule_eq_span] at hx
    rw [(W j).WC_def, rationalToComplexSubmodule_eq_span] at hy
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hu ↦ by simp [hu]) hx
    rcases hu with ⟨u, hu, rfl⟩
    refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hv ↦ by simp [hv]) hy
    rcases hv with ⟨v, hv, rfl⟩; simp [Sℂ, horth i j hij u hu v hv]
  have hspanℂ : ⨆ i, (W i).WC = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨t, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective z
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
    | tmul c u =>
      refine Submodule.iSup_induction (fun i ↦ (W i).WQ)
        (motive := fun v ↦ rationalToComplexLinearEquiv hℚ hℂ (c ⊗ₜ[ℚ] v) ∈ ⨆ i, (W i).WC)
        (hspan ▸ Submodule.mem_top) (fun i v hv ↦ ?_) (by simp) fun _ _ h₁ h₂ ↦ by
          rw [TensorProduct.tmul_add, map_add]; exact add_mem h₁ h₂
      have hc : c ⊗ₜ[ℚ] v = c • (1 : ℂ) ⊗ₜ[ℚ] v := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, map_smul]
      exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem i
        ((W i).WC_def ▸ rationalToComplexLinearEquiv_one_tmul_mem hℚ hℂ hv))
  have hpiece_span : ∀ p, hs.piece p ≤ ⨆ i, (W i).WC ⊓ hs.piece p := fun p z hz ↦ by
    rw [← hs.proj_apply_of_mem hz]
    exact Submodule.iSup_induction (fun i ↦ (W i).WC)
      (motive := fun w ↦ hs.proj p w ∈ ⨆ i, (W i).WC ⊓ hs.piece p) (hspanℂ ▸ Submodule.mem_top)
      (fun i w hw ↦ Submodule.mem_iSup_of_mem i
        ⟨(W i).isSubstructure.proj_mem hw p, hs.proj_mem p w⟩)
      (by simp) fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂
  have hF_span : ∀ p, hs.F p ≤ ⨆ i, (W i).WC ⊓ hs.F p := fun p ↦ by
    conv_lhs => rw [hs.F_eq_iSup_piece p]
    exact iSup₂_le fun q hpq ↦ (hpiece_span q).trans
      (iSup_mono fun i ↦ inf_le_inf_left _ ((hs.piece_le_F q).trans (hs.F_antitone hpq)))
  refine ⟨hsymm, ?_, fun p x hx y hy ↦ ?_, fun p x hx hx0 ↦ ?_⟩
  · refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y hxy ↦ by
      rw [hsymm, hxy, mul_zero]).mpr fun x hx ↦ ?_
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp (fun i ↦ (W i).WQ) x).mp
      (hspan ▸ Submodule.mem_top)
    suffices ∀ i, f i = 0 by simp [Finsupp.sum, this]
    intro i; refine congrArg Subtype.val ((hpol i).nondegenerate.1 ⟨f i, hf i⟩ fun y ↦ ?_)
    have htot := hx y.1; rw [Finsupp.sum, map_sum, LinearMap.sum_apply] at htot
    by_cases hi : i ∈ f.support
    · rwa [Finset.sum_eq_single i (fun j _ hji ↦ horth j i hji (f j) (hf j) y.1 y.2)
        fun hi' ↦ absurd hi hi'] at htot
    · simp [Finsupp.notMem_support_iff.mp hi]
  · refine Submodule.iSup_induction (fun i ↦ (W i).WC ⊓ hs.F p) (motive := fun u ↦ Sℂ u y = 0)
      (hF_span p hx) (fun i u hu ↦ ?_) (by simp) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    refine Submodule.iSup_induction (fun j ↦ (W j).WC ⊓ hs.F (n + 1 - p))
      (motive := fun v ↦ Sℂ u v = 0) (hF_span (n + 1 - p) hy) (fun j v hv ↦ ?_) (by simp)
      fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    by_cases hij : i = j
    · subst hij
      have hres := (hpol i).orthogonal p ⟨u, (W i).WC_def ▸ hu.1⟩ (by simpa using hu.2)
        ⟨v, (W i).WC_def ▸ hv.1⟩ (by simpa using hv.2)
      rwa [ratBilinFormToComplex_restrict] at hres
    · exact horthℂ i j hij u hu.1 v hv.1
  · obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp
      (fun i ↦ (W i).WC ⊓ hs.piece p) x).mp (hpiece_span p hx)
    rw [Finsupp.sum] at hx0 ⊢
    have hexpand : Complex.I ^ (2 * p - n) *
        Sℂ (∑ i ∈ f.support, f i) (latticeConj hℂ (∑ i ∈ f.support, f i)) =
        ∑ i ∈ f.support, Complex.I ^ (2 * p - n) * Sℂ (f i) (latticeConj hℂ (f i)) := by
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) fun hi' ↦ absurd hi hi'
      rw [horthℂ i j hji.symm (f i) (hf i).1 _ (by simpa using (W j).conj_mem_WC (hf j).1),
        mul_zero]
    rw [hexpand]
    have hterm_pos : ∀ i, f i ≠ 0 →
        0 < Complex.I ^ (2 * p - n) * Sℂ (f i) (latticeConj hℂ (f i)) := fun i hfi0 ↦ by
      let ui : rationalToComplexSubmodule hℚ hℂ (W i).WQ := ⟨f i, (W i).WC_def ▸ (hf i).1⟩
      have hpos := (hpol i).positive p ui (by simpa using (hf i).2)
        fun h0 ↦ hfi0 (congrArg Subtype.val h0)
      rwa [ratBilinFormToComplex_restrict, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, coe_latticeConj_integralSubmoduleToComplex] at hpos
    refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
    · rcases eq_or_ne (f i) 0 with h0 | h0
      · simp [h0]
      · exact (hterm_pos i h0).le
    · obtain ⟨i, hi, hfi0⟩ : ∃ i ∈ f.support, f i ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hx0 (Finset.sum_eq_zero hcon)
      exact ⟨i, hi, hterm_pos i hfi0⟩

/-- **Orthogonal internal direct-sum assembly of rational polarizations.** -/
theorem IsRatPolarization.of_isInternal_orthogonal [DecidableEq ι] {S : LinearMap.BilinForm ℚ Vℚ}
    (hW : DirectSum.IsInternal fun i ↦ (W i).WQ)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ (W i).WQ, ∀ y ∈ (W j).WQ, S x y = 0)
    (hpol : ∀ i, IsRatPolarization (isBaseChange_integralSubmoduleToRational hℚ (W i).WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ (W i).WQ)
      (W i).hodgeStructure (S.restrict (W i).WQ)) : IsRatPolarization hℚ hℂ hs S :=
  IsRatPolarization.of_iSup_eq_top_orthogonal hW.submodule_iSup_eq_top horth hpol

/-- Assembling rational polarizations on an internal direct sum via `ofIsInternal`. -/
theorem IsRatPolarization.ofIsInternal [DecidableEq ι]
    (hW : DirectSum.IsInternal fun i ↦ (W i).WQ) {S : ∀ i, LinearMap.BilinForm ℚ (W i).WQ}
    (hpol : ∀ i, IsRatPolarization (isBaseChange_integralSubmoduleToRational hℚ (W i).WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ (W i).WQ) (W i).hodgeStructure (S i)) :
    IsRatPolarization hℚ hℂ hs (LinearMap.BilinForm.ofIsInternal hW S) :=
  IsRatPolarization.of_isInternal_orthogonal hW
    (fun _ _ hij _ hx _ hy ↦ LinearMap.BilinForm.ofIsInternal_apply_of_mem_ne hW S hij hx hy)
    fun i ↦ by rw [LinearMap.BilinForm.ofIsInternal_restrict]; exact hpol i

/-- Any internal direct sum of rationally polarizable rational Hodge substructures is rationally
polarizable. -/
theorem isRatPolarizable_of_isInternal [DecidableEq ι]
    (hW : DirectSum.IsInternal fun i ↦ (W i).WQ)
    (hpol : ∀ i, IsRatPolarizable (isBaseChange_integralSubmoduleToRational hℚ (W i).WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ (W i).WQ) (W i).hodgeStructure) :
    IsRatPolarizable hℚ hℂ hs :=
  ⟨LinearMap.BilinForm.ofIsInternal hW fun i ↦ (hpol i).choose,
    IsRatPolarization.ofIsInternal hW fun i ↦ (hpol i).choose_spec⟩
end OrthogonalAssembly

/-- Clearing denominators on a finite free `ℤ`-lattice turns any rational polarization into an
integral polarization. -/
theorem IsRatPolarizable.isPolarizable [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ]
    {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n}
    (h : IsRatPolarizable hℚ hℂ hs) : IsPolarizable hℂ hs := by
  classical
  obtain ⟨S, hS⟩ := h
  let b := Module.Free.chooseBasis ℤ Vℤ
  let d : ℕ := ∏ p : Module.Free.ChooseBasisIndex ℤ Vℤ × Module.Free.ChooseBasisIndex ℤ Vℤ,
    (S (ιℚ (b p.1)) (ιℚ (b p.2))).den
  have hd_pos : 0 < d := Finset.prod_pos fun p _ ↦ (S (ιℚ (b p.1)) (ιℚ (b p.2))).den_pos
  let m : Module.Free.ChooseBasisIndex ℤ Vℤ → Module.Free.ChooseBasisIndex ℤ Vℤ → ℤ :=
    fun i j ↦ ((d / (S (ιℚ (b i)) (ιℚ (b j))).den : ℕ) : ℤ) * (S (ιℚ (b i)) (ιℚ (b j))).num
  have hm_cast : ∀ i j, (m i j : ℚ) = (d : ℚ) * S (ιℚ (b i)) (ιℚ (b j)) := fun i j ↦ by
    obtain ⟨k, hk⟩ : (S (ιℚ (b i)) (ιℚ (b j))).den ∣ d :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    dsimp only [m]
    rw [show d / (S (ιℚ (b i)) (ιℚ (b j))).den = k by
      rw [hk, Nat.mul_div_cancel_left _ (S (ιℚ (b i)) (ιℚ (b j))).den_pos],
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (S (ιℚ (b i)) (ιℚ (b j))), hk]; push_cast; ring
  let Qint : LinearMap.BilinForm ℤ Vℤ := b.constr ℤ fun i ↦ b.constr ℤ fun j ↦ m i j
  have hQint_basis : ∀ i j, Qint (b i) (b j) = m i j := fun i j ↦ by simp [Qint]
  have hQint_rat : bilinForm hℚ Qint = (d : ℚ) • S := by
    refine (bilinForm_unique hℚ Qint ((d : ℚ) • S) fun x y ↦ ?_).symm
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, hQint_basis,
      zsmul_eq_mul, smul_eq_mul, Finset.mul_sum, eq_intCast, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hm_cast]
  have hS' : IsRatPolarization hℚ hℂ hs ((d : ℚ) • S) := hS.smul (Nat.cast_pos.mpr hd_pos)
  have hQint_C : bilinForm hℂ Qint = ratBilinFormToComplex hℚ hℂ ((d : ℚ) • S) := by
    rw [← ratBilinFormToComplex_bilinForm hℚ hℂ Qint, hQint_rat]
  refine (Polarization.mk Qint ⟨fun x y ↦ ?_, ?_, fun p x hx y hy ↦ ?_,
    fun p x hx hx0 ↦ ?_⟩).isPolarizable
  · apply Int.cast_injective (α := ℚ)
    have h₁ := bilinForm_apply hℚ Qint y x; have h₂ := bilinForm_apply hℚ Qint x y
    rw [hQint_rat, eq_intCast] at h₁ h₂
    change (Qint y x : ℚ) = (((n.negOnePow : ℤ) * Qint x y : ℤ) : ℚ)
    rw [Int.cast_mul, ← h₁, ← h₂]; exact hS'.symm_weight (ιℚ x) (ιℚ y)
  · refine LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange ℚ Qint b ?_
    have hcongr := hS'.nondegenerate; rw [← hQint_rat, bilinForm_def] at hcongr
    simpa [LinearMap.BilinForm.congr_congr] using
      LinearMap.BilinForm.Nondegenerate.congr hℚ.equiv.symm hcongr
  · rw [hQint_C]; exact hS'.orthogonal p x hx y hy
  · rw [hQint_C]; exact hS'.positive p x hx hx0

/-- **Integral lattice bridge.** On a finite free `ℤ`-lattice `Vℤ`, rational polarizability and
integral polarizability are equivalent. -/
theorem isRatPolarizable_iff_isPolarizable [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ]
    (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : HodgeStructure hℂ n} :
    IsRatPolarizable hℚ hℂ hs ↔ IsPolarizable hℂ hs :=
  ⟨fun h ↦ h.isPolarizable, fun h ↦ h.isRatPolarizable hℚ⟩
end RatPolarization

/-- Positive `[Nontrivial]` witness of `IsRatPolarization`: rational multiplication polarizes
`tate m`. -/
theorem isRatPolarization_tate (m : ℤ) :
    IsRatPolarization (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (tate m) (LinearMap.mul ℚ ℚ) := by
  have hmul : bilinForm (IsBaseChange.linearMap ℤ ℚ) (LinearMap.mul ℤ ℤ) = LinearMap.mul ℚ ℚ :=
    (bilinForm_unique (IsBaseChange.linearMap ℤ ℚ) _ _ fun x y ↦ by simp).symm
  rw [← hmul]; exact (isPolarization_tate m).isRatPolarization (IsBaseChange.linearMap ℤ ℚ)

/-- Negative `[Nontrivial]` witness of `IsRatPolarization`: `-LinearMap.mul ℚ ℚ` is nondegenerate
and symmetric on `ℚ`, yet fails Hodge–Riemann positivity on `tate m`. -/
theorem not_isRatPolarization_tate_neg_mul (m : ℤ) :
    ¬ IsRatPolarization (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (tate m) (-LinearMap.mul ℚ ℚ) := fun h ↦ by
  have hpos := h.positive (-m) 1 (by simp) one_ne_zero
  have hmul : bilinForm (IsBaseChange.linearMap ℤ ℚ) (LinearMap.mul ℤ ℤ) = LinearMap.mul ℚ ℚ :=
    (bilinForm_unique (IsBaseChange.linearMap ℤ ℚ) _ _ fun x y ↦ by simp).symm
  rw [show 2 * -m - -2 * m = 0 by ring, zpow_zero, one_mul, ratBilinFormToComplex_neg, ← hmul,
    ratBilinFormToComplex_bilinForm, bilinForm_tateLatticeMap_mul, LinearMap.neg_apply,
    LinearMap.neg_apply, LinearMap.mul_apply', latticeConj_tateLatticeMap, map_one,
    mul_one, Complex.pos_iff] at hpos
  linarith [hpos.1, Complex.neg_re 1, Complex.one_re]

end TauCeti.Hodge
