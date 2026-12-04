module

public import PaperLib.AlgebraicGeometry.HilbertScheme.SubmoduleIdeal
public import PaperLib.AlgebraicGeometry.Grassmannian.Tangent


/-!
# Infinitesimal Square-Zero Deformations and Zariski Tangent Spaces of Hilbert Functors

For a commutative ring `R`, commutative `R`-algebras `S` and `A`, an `A`-module `M`, and an
ideal-locus point `(N, hN : N.hilbIdealLocus = ⊥)` in `G(k, A ⊗[R] S; A)`, this module characterizes
which Grassmannian square-zero lifts over `TrivSqZeroExt A M` and `DualNumber A` remain on the
Hilbert ideal locus:

1. **Module-linear deformations**: `instModuleTensorQuotientHilbIdeal` endows
   `M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` with the right-factor `(A ⊗[R] S)`-action annihilated by
   `N.hilbIdeal hN` (`hilbIdeal_smul_tensorQuotient_eq_zero`), compatible with `A`.
2. **Square-zero criterion and fiber equivalence**: `(squareZeroLift N θ).hilbIdealLocus = ⊥` holds
   iff the transported map on `N.hilbIdeal hN` is `(A ⊗[R] S)`-linear, equivalently `(1 ⊗ₜ s)`-
   equivariant for all `s : S`, yielding `hilbSquareZeroFiberEquiv`.
3. **Zariski tangent space and naturality**: `hilbDualNumberFiberEquiv` identifies
   `N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` with the dual-number Hilbert fiber
   over `N`, naturally along `f : A →ₐ[R] B` (`hilbDualNumberFiberEquiv_naturality`).
4. **Principal non-zero-divisor ideals and `ℤ[X] ⧸ (X ^ k)` witnesses**: `principalIdealHomEquiv`
   and `hilbTangentPrincipalLinearEquiv` identify the Hilbert tangent module of a principal
   non-zero-divisor ideal with `(A ⊗[R] S) ⧸ N.hilbIdeal hN`. Over `ℤ[X]` at `I = (X ^ k)`
   (`intPolyPowPoint k`), the Hilbert tangent module is free of rank `k`, whereas for `1 ≤ k` the
   ambient Grassmannian tangent module is not finitely generated over `ℤ`
   (`not_finite_intPolyPowPoint_grassmannianTangent`), and at `k = 2` `intPolyPowSqBadDeformation`
   leaves the Hilbert locus.

## Main declarations

* `Module.Grassmannian.instModuleTensorQuotientHilbIdeal`,
  `Module.Grassmannian.hilbIdeal_smul_tensorQuotient_eq_zero`,
  `Module.Grassmannian.hilbDeformationLinearEquiv`,
  `Module.Grassmannian.hilbDualDeformationLinearEquiv`
* `Module.Grassmannian.trivSqZeroExtTensorEquiv_one_tmul_mul`,
  `Module.Grassmannian.hilbIdealLocus_squareZeroLift_eq_bot_iff_forall_mul`,
  `Module.Grassmannian.hilbIdealLocus_squareZeroLift_eq_bot_iff`,
  `Module.Grassmannian.hilbSquareZeroFiberEquiv`
* `Module.Grassmannian.hilbDualNumberFiberEquiv`,
  `Module.Grassmannian.hilbDualNumberFiberEquiv_naturality`
* `Module.Grassmannian.principalIdealHomEquiv`,
  `Module.Grassmannian.hilbTangentPrincipalLinearEquiv`,
  `Module.Grassmannian.rankAtStalk_hilbTangent_of_principal`
* `Module.Grassmannian.intPolyPowPoint`, `Module.Grassmannian.intPolyPowHilbTangentEquiv`,
  `Module.Grassmannian.not_finite_intPolyPowPoint_grassmannianTangent`,
  `Module.Grassmannian.intPolyPowSqBadDeformation`,
  `Module.Grassmannian.hilbIdealLocus_dualNumber_intPolyPowSqBadDeformation_ne_bot`
-/

public section

universe u v w

open TensorProduct
open PaperLib.Module.Grassmannian

namespace Module.Grassmannian

/-! ### 1. `(A ⊗[R] S)`-module structure on `M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` -/

section QuotientAction

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {A M : Type w} [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M] {k : ℕ}

/-- Canonical `(A ⊗[R] S)`-module structure on `M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` for an
ideal-locus Grassmannian point `(N, hN : N.hilbIdealLocus = ⊥)`, given on pure tensors by
`x • (m ⊗ₜ q) = m ⊗ₜ (x • q)`. -/
noncomputable instance instModuleTensorQuotientHilbIdeal
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    Module (A ⊗[R] S) (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :=
  Module.compHom _
    ((Module.End.lTensorAlgHom A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) M).comp
      (Algebra.lsmul A A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))).toRingHom

/-- Action of `x : A ⊗[R] S` on a pure tensor `m ⊗ₜ[A] q` in
`M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`. -/
@[simp, grind =]
theorem smul_tmul_quotientHilbIdeal (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (x : A ⊗[R] S) (m : M) (q : (A ⊗[R] S) ⧸ N.hilbIdeal hN) :
    x • (m ⊗ₜ[A] q) = m ⊗ₜ[A] (x • q) := (rfl)

/-- Scalar tower compatibility between the `A`-action and `(A ⊗[R] S)`-action on
`M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`. -/
instance instIsScalarTowerTensorQuotientHilbIdeal
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    IsScalarTower A (A ⊗[R] S) (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) where
  smul_assoc a x z := by
    induction z using TensorProduct.inductionOn with
    | tmul m q =>
      rw [smul_tmul_quotientHilbIdeal, smul_assoc, tmul_smul, smul_tmul_quotientHilbIdeal]
    | add _ _ hz₁ hz₂ => simp only [smul_add, hz₁, hz₂]

/-- Commutativity between the `A`-action and `(A ⊗[R] S)`-action on
`M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`, endowing `(A ⊗[R] S)`-linear homomorphisms into
`M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` with their canonical `A`-module structure. -/
instance instSMulCommClassTensorQuotientHilbIdeal
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    SMulCommClass A (A ⊗[R] S) (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) where
  smul_comm a x z := by
    induction z using TensorProduct.inductionOn with
    | tmul m q =>
      rw [smul_tmul_quotientHilbIdeal, smul_tmul', smul_tmul', smul_tmul_quotientHilbIdeal]
    | add _ _ hz₁ hz₂ => simp only [smul_add, hz₁, hz₂]

/-- Symmetric commutativity between the `(A ⊗[R] S)`-action and `A`-action on
`M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`. -/
instance instSMulCommClassTensorQuotientHilbIdeal'
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    SMulCommClass (A ⊗[R] S) A (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :=
  SMulCommClass.symm _ _ _

/-- Every element of `N.hilbIdeal hN` annihilates `M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`. -/
theorem hilbIdeal_smul_tensorQuotient_eq_zero
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    {x : A ⊗[R] S} (hx : x ∈ N.hilbIdeal hN) (z : M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :
    x • z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul m q =>
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [smul_tmul_quotientHilbIdeal]
    change m ⊗ₜ[A] Ideal.Quotient.mk (N.hilbIdeal hN) (x * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ((N.hilbIdeal hN).mul_mem_right y hx), tmul_zero]
  | add _ _ hz₁ hz₂ => rw [smul_add, hz₁, hz₂, add_zero]

/-- Canonical `A`-linear equivalence between `N.hilbIdeal hN` and `N.toSubmodule`, acting as the
identity on underlying elements of `A ⊗[R] S`. -/
def hilbIdealSubmoduleEquiv (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    N.hilbIdeal hN ≃ₗ[A] N.toSubmodule where
  toFun y := ⟨y.1, (mem_hilbIdeal N hN).1 y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1, (mem_hilbIdeal N hN).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit constructor description of `Module.Grassmannian.hilbIdealSubmoduleEquiv`. -/
theorem hilbIdealSubmoduleEquiv_def (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (y : N.hilbIdeal hN) :
    hilbIdealSubmoduleEquiv N hN y = ⟨y.1, (mem_hilbIdeal N hN).1 y.2⟩ := (rfl)

/-- `hilbIdealSubmoduleEquiv` preserves underlying elements of `A ⊗[R] S`. -/
@[simp, grind =] theorem hilbIdealSubmoduleEquiv_coe
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) (y : N.hilbIdeal hN) :
    (hilbIdealSubmoduleEquiv N hN y).1 = y.1 := (rfl)

/-- `(hilbIdealSubmoduleEquiv N hN).symm` preserves underlying elements of `A ⊗[R] S`. -/
@[simp, grind =] theorem hilbIdealSubmoduleEquiv_symm_coe
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) (y : N.toSubmodule) :
    ((hilbIdealSubmoduleEquiv N hN).symm y).1 = y.1 := (rfl)

/-- Canonical `A`-linear equivalence identifying `A`-linear homomorphisms
`N.hilbIdeal hN →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` with ambient Grassmannian deformation
homomorphisms `N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)`. -/
noncomputable def hilbDeformationLinearEquiv (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ≃ₗ[A]
      (N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) :=
  (hilbIdealSubmoduleEquiv N hN).arrowCongr
    (AlgebraTensorModule.congr (.refl A M) (quotHilbIdealLinearEquiv N hN))

/-- Definitional description of `Module.Grassmannian.hilbDeformationLinearEquiv`. -/
theorem hilbDeformationLinearEquiv_def (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    hilbDeformationLinearEquiv (M := M) N hN =
      (hilbIdealSubmoduleEquiv N hN).arrowCongr
        (AlgebraTensorModule.congr (.refl A M) (quotHilbIdealLinearEquiv N hN)) := (rfl)

/-- Pointwise evaluation formula for `hilbDeformationLinearEquiv`. -/
@[simp, grind =]
theorem hilbDeformationLinearEquiv_apply (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) (y : N.toSubmodule) :
    hilbDeformationLinearEquiv N hN φ y =
      (quotHilbIdealLinearEquiv N hN).toLinearMap.lTensor M
        (φ ⟨y.1, (mem_hilbIdeal N hN).2 y.2⟩) := (rfl)

/-- Pointwise evaluation formula for `(hilbDeformationLinearEquiv N hN).symm`. -/
@[simp, grind =]
theorem hilbDeformationLinearEquiv_symm_apply (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) (y : N.hilbIdeal hN) :
    (hilbDeformationLinearEquiv N hN).symm θ y =
      (quotHilbIdealLinearEquiv N hN).symm.toLinearMap.lTensor M
        (θ ⟨y.1, (mem_hilbIdeal N hN).1 y.2⟩) := (rfl)

/-- Canonical `A`-linear equivalence identifying `A`-linear homomorphisms
`N.hilbIdeal hN →ₗ[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` with ambient Grassmannian tangent
homomorphisms `N.toSubmodule →ₗ[A] ((A ⊗[R] S) ⧸ N.toSubmodule)`. -/
noncomputable def hilbDualDeformationLinearEquiv
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN →ₗ[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ≃ₗ[A]
      (N.toSubmodule →ₗ[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) :=
  (hilbIdealSubmoduleEquiv N hN).arrowCongr (quotHilbIdealLinearEquiv N hN)

/-- Definitional description of `Module.Grassmannian.hilbDualDeformationLinearEquiv`. -/
theorem hilbDualDeformationLinearEquiv_def (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    hilbDualDeformationLinearEquiv N hN =
      (hilbIdealSubmoduleEquiv N hN).arrowCongr (quotHilbIdealLinearEquiv N hN) := (rfl)

/-- Pointwise evaluation formula for `hilbDualDeformationLinearEquiv`. -/
@[simp, grind =] theorem hilbDualDeformationLinearEquiv_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) (y : N.toSubmodule) :
    hilbDualDeformationLinearEquiv N hN φ y =
      quotHilbIdealLinearEquiv N hN (φ ⟨y.1, (mem_hilbIdeal N hN).2 y.2⟩) := (rfl)

/-- Pointwise evaluation formula for `(hilbDualDeformationLinearEquiv N hN).symm`. -/
@[simp, grind =] theorem hilbDualDeformationLinearEquiv_symm_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (θ : N.toSubmodule →ₗ[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) (y : N.hilbIdeal hN) :
    (hilbDualDeformationLinearEquiv N hN).symm θ y =
      (quotHilbIdealLinearEquiv N hN).symm (θ ⟨y.1, (mem_hilbIdeal N hN).1 y.2⟩) := (rfl)

private lemma lTensor_mkQ_mulLeft_eq_smul (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (s : S) (w : M ⊗[A] (A ⊗[R] S)) :
    (quotHilbIdealLinearEquiv N hN).symm.toLinearMap.lTensor M
        (N.toSubmodule.mkQ.lTensor M ((LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s)).lTensor M w)) =
      ((1 : A) ⊗ₜ[R] s) •
        (quotHilbIdealLinearEquiv N hN).symm.toLinearMap.lTensor M
          (N.toSubmodule.mkQ.lTensor M w) := by
  induction w using TensorProduct.inductionOn with
  | tmul m p =>
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, Submodule.mkQ_apply,
      quotHilbIdealLinearEquiv_symm_mk, LinearMap.mulLeft_apply, smul_tmul_quotientHilbIdeal]
    rfl
  | add _ _ hw₁ hw₂ => simp only [map_add, smul_add, hw₁, hw₂]

end QuotientAction

/-! ### 2. Square-zero ideal deformation criterion and fiber classification -/

section SquareZero

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {A M : Type w} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [IsScalarTower R Aᵐᵒᵖ M] {k : ℕ}

/-- Under `trivSqZeroExtTensorEquiv R S A M`, multiplication by `(1 : TrivSqZeroExt A M) ⊗ₜ[R] s`
acts componentwise by left multiplication by `(1 : A) ⊗ₜ[R] s` on both factors. -/
theorem trivSqZeroExtTensorEquiv_one_tmul_mul (s : S) (z : TrivSqZeroExt A M ⊗[R] S) :
    trivSqZeroExtTensorEquiv R S A M (((1 : TrivSqZeroExt A M) ⊗ₜ[R] s) * z) =
      (((1 : A) ⊗ₜ[R] s) * (trivSqZeroExtTensorEquiv R S A M z).1,
        (LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s)).lTensor M
          (trivSqZeroExtTensorEquiv R S A M z).2) := by
  induction z using TensorProduct.inductionOn with
  | tmul x t =>
    rw [← x.inl_fst_add_inr_snd_eq, add_tmul, mul_add, map_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      trivSqZeroExtTensorEquiv_inl_tmul, trivSqZeroExtTensorEquiv_inr_tmul,
      map_add, trivSqZeroExtTensorEquiv_inl_tmul, trivSqZeroExtTensorEquiv_inr_tmul]
    ext <;> simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add _ _ hz₁ hz₂ => rw [mul_add, map_add, hz₁, hz₂, map_add]; ext <;> simp [mul_add]

/-- **Generator form of the square-zero ideal deformation criterion.** For `(N, hN)` on the
ideal locus and `θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)`, the square-zero
lift `squareZeroLift N θ` lies on the Hilbert ideal locus if and only if the transported map on
`N.hilbIdeal hN` commutes with scalar multiplication by `(1 : A) ⊗ₜ[R] s` for every `s : S`. -/
theorem hilbIdealLocus_squareZeroLift_eq_bot_iff_forall_mul
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) :
    (squareZeroLift N θ).hilbIdealLocus = ⊥ ↔
      ∀ (s : S) (y : N.hilbIdeal hN),
        (hilbDeformationLinearEquiv N hN).symm θ (((1 : A) ⊗ₜ[R] s) • y) =
          ((1 : A) ⊗ₜ[R] s) • (hilbDeformationLinearEquiv N hN).symm θ y := by
  rw [hilbIdealLocus_eq_bot_iff_forall_mul_mem]
  constructor
  · intro hmul s y
    obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective M N.toSubmodule.mkQ_surjective
      (θ ⟨y.1, (mem_hilbIdeal N hN).1 y.2⟩)
    let z : TrivSqZeroExt A M ⊗[R] S := (trivSqZeroExtTensorEquiv R S A M).symm (y.1, w)
    have hz : z ∈ (squareZeroLift N θ).toSubmodule := by
      rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff]
      simpa [z, (mem_hilbIdeal N hN).1 y.2] using hw
    have hsz := hmul s hz
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
      trivSqZeroExtTensorEquiv_one_tmul_mul] at hsz
    rcases hsz with ⟨hsz1, hsz2⟩
    simp only [z, LinearEquiv.apply_symm_apply] at hsz1 hsz2
    have hkey := congrArg ((quotHilbIdealLinearEquiv N hN).symm.toLinearMap.lTensor M) hsz2
    rw [lTensor_mkQ_mulLeft_eq_smul N hN s w, hw] at hkey
    simpa [hilbDeformationLinearEquiv_symm_apply] using hkey.symm
  · intro hθ s z hz
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff] at hz ⊢
    rcases hz with ⟨hz1, hz2⟩
    rw [trivSqZeroExtTensorEquiv_one_tmul_mul]
    set y0 := (trivSqZeroExtTensorEquiv R S A M z).1
    set w0 := (trivSqZeroExtTensorEquiv R S A M z).2
    have hy : y0 ∈ N.hilbIdeal hN := (mem_hilbIdeal N hN).2 hz1
    have hsy : ((1 : A) ⊗ₜ[R] s) * y0 ∈ N.toSubmodule :=
      (mem_hilbIdeal N hN).1 ((N.hilbIdeal hN).mul_mem_left _ hy)
    refine ⟨hsy, ?_⟩
    apply (AlgebraTensorModule.congr (.refl A M) (quotHilbIdealLinearEquiv N hN).symm).injective
    have h1 := lTensor_mkQ_mulLeft_eq_smul N hN s w0
    have h2 := hθ s ⟨y0, hy⟩
    change (quotHilbIdealLinearEquiv N hN).symm.toLinearMap.lTensor M
        (N.toSubmodule.mkQ.lTensor M ((LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s)).lTensor M w0)) =
      (quotHilbIdealLinearEquiv N hN).symm.toLinearMap.lTensor M (θ ⟨((1 : A) ⊗ₜ[R] s) * y0, hsy⟩)
    rw [h1, hz2]
    exact h2.symm

/-- **Full `(A ⊗[R] S)`-linearity criterion for square-zero ideal deformations.** For `(N, hN)` on
the ideal locus and `θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)`,
`(squareZeroLift N θ).hilbIdealLocus = ⊥` if and only if `(hilbDeformationLinearEquiv N hN).symm θ`
is `(A ⊗[R] S)`-linear. -/
theorem hilbIdealLocus_squareZeroLift_eq_bot_iff
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) :
    (squareZeroLift N θ).hilbIdealLocus = ⊥ ↔
      ∀ (x : A ⊗[R] S) (y : N.hilbIdeal hN),
        (hilbDeformationLinearEquiv N hN).symm θ (x • y) =
          x • (hilbDeformationLinearEquiv N hN).symm θ y := by
  rw [hilbIdealLocus_squareZeroLift_eq_bot_iff_forall_mul]
  refine ⟨fun h x y ↦ x.inductionOn
    (fun a s ↦ by rw [tmul_eq_smul_one_tmul a s, smul_assoc, map_smul, h s y, smul_assoc])
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [add_smul, map_add, hx₁, hx₂, add_smul]),
    fun h s y ↦ h ((1 : A) ⊗ₜ[R] s) y⟩

/-- **Classification of Hilbert square-zero deformations.** Restricting the Grassmannian
square-zero fiber equivalence yields a canonical bijection between `(A ⊗[R] S)`-linear homomorphisms
`N.hilbIdeal hN →ₗ[A ⊗[R] S] M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` and ideal-locus points over
`TrivSqZeroExt A M` reducing to `N` along `TrivSqZeroExt.fstHom R A M`. -/
noncomputable def hilbSquareZeroFiberEquiv
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN →ₗ[A ⊗[R] S] (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) ≃
      {N' : G(k, TrivSqZeroExt A M ⊗[R] S; TrivSqZeroExt A M) //
        map (TrivSqZeroExt.fstHom R A M) N' = N ∧ N'.hilbIdealLocus = ⊥} where
  toFun φ :=
    ⟨squareZeroLift N (hilbDeformationLinearEquiv N hN (φ.restrictScalars A)),
      map_fstHom_squareZeroLift N _,
      (hilbIdealLocus_squareZeroLift_eq_bot_iff N hN _).2 fun x y ↦ by
        rw [LinearEquiv.symm_apply_apply]
        exact φ.map_smul x y⟩
  invFun N' :=
    { toFun := (hilbDeformationLinearEquiv N hN).symm
        ((squareZeroFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)
      map_add' := map_add _
      map_smul' x y := by
        rw [RingHom.id_apply]
        have h := N'.2.2
        rw [← squareZeroLift_squareZeroFiberEquiv_symm N ⟨N'.1, N'.2.1⟩,
          hilbIdealLocus_squareZeroLift_eq_bot_iff N hN] at h
        exact h x y }
  left_inv φ := by
    ext y
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (⟨squareZeroLift N (hilbDeformationLinearEquiv N hN (φ.restrictScalars A)),
        map_fstHom_squareZeroLift N _⟩ :
          {N' // map (TrivSqZeroExt.fstHom R A M) N' = N}) =
        squareZeroFiberEquiv N (hilbDeformationLinearEquiv N hN (φ.restrictScalars A)) from
      (squareZeroFiberEquiv_def N _).symm,
      Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  right_inv N' := Subtype.ext <| by
    change squareZeroLift N
      (hilbDeformationLinearEquiv N hN
        ((hilbDeformationLinearEquiv N hN).symm
          ((squareZeroFiberEquiv N).symm ⟨N'.1, N'.2.1⟩))) = N'.1
    rw [LinearEquiv.apply_symm_apply, squareZeroLift_squareZeroFiberEquiv_symm]

/-- Defining formula for `Module.Grassmannian.hilbSquareZeroFiberEquiv`. -/
theorem hilbSquareZeroFiberEquiv_def
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) :
    hilbSquareZeroFiberEquiv N hN φ =
      ⟨squareZeroLift N (hilbDeformationLinearEquiv N hN (φ.restrictScalars A)),
        map_fstHom_squareZeroLift N _,
        (hilbIdealLocus_squareZeroLift_eq_bot_iff N hN _).2 fun x y ↦ by
          rw [LinearEquiv.symm_apply_apply]
          exact φ.map_smul x y⟩ := (rfl)

/-- Underlying Grassmannian point of `hilbSquareZeroFiberEquiv N hN φ`. -/
@[simp, grind =] theorem hilbSquareZeroFiberEquiv_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] (M ⊗[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) :
    (hilbSquareZeroFiberEquiv N hN φ).1 =
      squareZeroLift N (hilbDeformationLinearEquiv N hN (φ.restrictScalars A)) := (rfl)

/-- Pointwise evaluation formula for `(hilbSquareZeroFiberEquiv N hN).symm`. -/
@[simp, grind =] theorem hilbSquareZeroFiberEquiv_symm_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (N' : {N' : G(k, TrivSqZeroExt A M ⊗[R] S; TrivSqZeroExt A M) //
      map (TrivSqZeroExt.fstHom R A M) N' = N ∧ N'.hilbIdealLocus = ⊥})
    (y : N.hilbIdeal hN) :
    (hilbSquareZeroFiberEquiv N hN).symm N' y =
      (hilbDeformationLinearEquiv N hN).symm
        ((squareZeroFiberEquiv N).symm ⟨N'.1, N'.2.1⟩) y := (rfl)

/-- Under `hilbSquareZeroFiberEquiv`, `0` corresponds to the trivial scalar extension
`map (TrivSqZeroExt.inlAlgHom R A M) N`. -/
theorem hilbSquareZeroFiberEquiv_zero
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (hilbSquareZeroFiberEquiv (M := M) N hN 0).1 = map (TrivSqZeroExt.inlAlgHom R A M) N := by
  rw [hilbSquareZeroFiberEquiv_apply, LinearMap.restrictScalars_zero, map_zero,
    squareZeroLift_zero]

end SquareZero

/-! ### 3. Zariski tangent space over dual numbers and base-change naturality -/

section DualNumber

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {k : ℕ}

/-- Generator form of the ideal-locus criterion for a dual-number Grassmannian deformation. -/
theorem hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff_forall_mul
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (θ : N.toSubmodule →ₗ[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) :
    (dualNumberFiberEquiv (M := S) N θ).1.hilbIdealLocus = ⊥ ↔
      ∀ (s : S) (y : N.hilbIdeal hN),
        (hilbDualDeformationLinearEquiv N hN).symm θ (((1 : A) ⊗ₜ[R] s) • y) =
          ((1 : A) ⊗ₜ[R] s) • (hilbDualDeformationLinearEquiv N hN).symm θ y := by
  rw [dualNumberFiberEquiv_apply, hilbIdealLocus_squareZeroLift_eq_bot_iff_forall_mul N hN]
  refine forall_congr' fun s ↦ forall_congr' fun y ↦ ?_
  rw [← (TensorProduct.lid A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)).injective.eq_iff]
  simp only [hilbDeformationLinearEquiv_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, LinearMap.lTensor_tmul, smul_tmul_quotientHilbIdeal,
    TensorProduct.lid_tmul, one_smul, hilbDualDeformationLinearEquiv_symm_apply]

/-- Full `(A ⊗[R] S)`-linearity criterion for a dual-number Grassmannian deformation to remain on
the Hilbert ideal locus. -/
theorem hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (θ : N.toSubmodule →ₗ[A] ((A ⊗[R] S) ⧸ N.toSubmodule)) :
    (dualNumberFiberEquiv (M := S) N θ).1.hilbIdealLocus = ⊥ ↔
      ∀ (x : A ⊗[R] S) (y : N.hilbIdeal hN),
        (hilbDualDeformationLinearEquiv N hN).symm θ (x • y) =
          x • (hilbDualDeformationLinearEquiv N hN).symm θ y := by
  rw [hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff_forall_mul]
  refine ⟨fun h x y ↦ x.inductionOn
    (fun a s ↦ by rw [tmul_eq_smul_one_tmul a s, smul_assoc, map_smul, h s y, smul_assoc])
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [add_smul, map_add, hx₁, hx₂, add_smul]),
    fun h s y ↦ h ((1 : A) ⊗ₜ[R] s) y⟩

/-- **Hilbert Zariski tangent space bijection.** Canonical bijection between the Hilbert Zariski
tangent `A`-module `N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` and the dual-number
fiber of the Hilbert ideal locus over `(N, hN)`. -/
noncomputable def hilbDualNumberFiberEquiv
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ≃
      {N' : G(k, DualNumber A ⊗[R] S; DualNumber A) //
        map (TrivSqZeroExt.fstHom R A A) N' = N ∧ N'.hilbIdealLocus = ⊥} where
  toFun φ :=
    ⟨(dualNumberFiberEquiv N (hilbDualDeformationLinearEquiv N hN (φ.restrictScalars A))).1,
      (dualNumberFiberEquiv N _).2,
      (hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff N hN _).2 fun x y ↦ by
        rw [LinearEquiv.symm_apply_apply]
        exact φ.map_smul x y⟩
  invFun N' :=
    { toFun := (hilbDualDeformationLinearEquiv N hN).symm
        ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)
      map_add' := map_add _
      map_smul' x y := by
        rw [RingHom.id_apply]
        have h := N'.2.2
        have hpt :
            (dualNumberFiberEquiv N ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)).1 = N'.1 :=
          congrArg Subtype.val ((dualNumberFiberEquiv N).apply_symm_apply ⟨N'.1, N'.2.1⟩)
        rw [← hpt, hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff N hN] at h
        exact h x y }
  left_inv φ := by
    ext y
    change (hilbDualDeformationLinearEquiv N hN).symm
      ((dualNumberFiberEquiv N).symm
        (dualNumberFiberEquiv N
          (hilbDualDeformationLinearEquiv N hN (φ.restrictScalars A)))) y = φ y
    rw [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  right_inv N' := Subtype.ext <| by
    change (dualNumberFiberEquiv N
      (hilbDualDeformationLinearEquiv N hN
        ((hilbDualDeformationLinearEquiv N hN).symm
          ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)))).1 = N'.1
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val ((dualNumberFiberEquiv N).apply_symm_apply ⟨N'.1, N'.2.1⟩)

/-- Defining formula for `Module.Grassmannian.hilbDualNumberFiberEquiv`. -/
theorem hilbDualNumberFiberEquiv_def
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :
    hilbDualNumberFiberEquiv N hN φ =
      ⟨(dualNumberFiberEquiv N (hilbDualDeformationLinearEquiv N hN (φ.restrictScalars A))).1,
        (dualNumberFiberEquiv N _).2,
        (hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff N hN _).2 fun x y ↦ by
          rw [LinearEquiv.symm_apply_apply]
          exact φ.map_smul x y⟩ := (rfl)

/-- Underlying dual-number Grassmannian point of `hilbDualNumberFiberEquiv N hN φ`. -/
theorem hilbDualNumberFiberEquiv_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :
    (hilbDualNumberFiberEquiv N hN φ).1 =
      (dualNumberFiberEquiv N
        (hilbDualDeformationLinearEquiv N hN (φ.restrictScalars A))).1 := (rfl)

/-- Pointwise evaluation formula for `(hilbDualNumberFiberEquiv N hN).symm`. -/
@[simp, grind =] theorem hilbDualNumberFiberEquiv_symm_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (N' : {N' : G(k, DualNumber A ⊗[R] S; DualNumber A) //
      map (TrivSqZeroExt.fstHom R A A) N' = N ∧ N'.hilbIdealLocus = ⊥})
    (y : N.hilbIdeal hN) :
    (hilbDualNumberFiberEquiv N hN).symm N' y =
      (hilbDualDeformationLinearEquiv N hN).symm
        ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩) y := (rfl)

/-- Under `hilbDualNumberFiberEquiv`, `0` corresponds to `map (TrivSqZeroExt.inlAlgHom R A A) N`. -/
@[simp] theorem hilbDualNumberFiberEquiv_zero
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    (hilbDualNumberFiberEquiv N hN 0).1 = map (TrivSqZeroExt.inlAlgHom R A A) N := by
  rw [hilbDualNumberFiberEquiv_apply, LinearMap.restrictScalars_zero, map_zero,
    dualNumberFiberEquiv_zero]

/-- **Naturality of `hilbDualNumberFiberEquiv` along `f : A →ₐ[R] B`.** Pushing forward
`hilbDualNumberFiberEquiv N hN φ` along `f.dualNumberMap` yields an ideal-locus dual-number point
over `map f N` whose `(B ⊗[R] S)`-linear tangent homomorphism maps the image of `y ∈ N.hilbIdeal hN`
to `(1 : B) ⊗ₜ[A] φ y` under the quotient-algebra base-change isomorphism
`quotHilbIdealMapAlgEquiv`. -/
theorem hilbDualNumberFiberEquiv_naturality (f : A →ₐ[R] B)
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :
    ∃ hN' : map (TrivSqZeroExt.fstHom R B B)
          (map f.dualNumberMap (hilbDualNumberFiberEquiv N hN φ).1) = map f N ∧
        (map f.dualNumberMap (hilbDualNumberFiberEquiv N hN φ).1).hilbIdealLocus = ⊥,
      ∀ y : N.hilbIdeal hN,
        let : Algebra A B := f.toRingHom.toAlgebra
        let : IsScalarTower R A B :=
          IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
        quotHilbIdealMapAlgEquiv (B := B) hN
          (Ideal.quotientEquivAlgOfEq B
            (congrArg (fun g : A →ₐ[R] B ↦ (map g N).hilbIdeal (hilbIdealLocus_map_eq_bot hN g))
              (AlgHom.ext fun _ ↦ rfl : f = IsScalarTower.toAlgHom R A B))
            (((hilbDualNumberFiberEquiv (map f N) (hilbIdealLocus_map_eq_bot hN f)).symm
              ⟨map f.dualNumberMap (hilbDualNumberFiberEquiv N hN φ).1, hN'⟩)
              ⟨f.toLinearMap.rTensor S y.1,
                (mem_hilbIdeal _ _).2 (rTensor_mem_map f ((mem_hilbIdeal N hN).1 y.2))⟩)) =
          (1 : B) ⊗ₜ[A] φ y := by
  let θ := hilbDualDeformationLinearEquiv N hN (φ.restrictScalars A)
  obtain ⟨hN'1, hnat⟩ := dualNumberFiberEquiv_naturality f N θ
  have hN'2 : (map f.dualNumberMap (hilbDualNumberFiberEquiv N hN φ).1).hilbIdealLocus = ⊥ :=
    hilbIdealLocus_map_eq_bot (hilbDualNumberFiberEquiv N hN φ).2.2 f.dualNumberMap
  refine ⟨⟨hN'1, hN'2⟩, fun y ↦ ?_⟩
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
  set qB := ((dualNumberFiberEquiv (map f N)).symm
    ⟨map f.dualNumberMap (dualNumberFiberEquiv N θ).1, hN'1⟩)
    ⟨f.toLinearMap.rTensor S y.1, rTensor_mem_map f ((mem_hilbIdeal N hN).1 y.2)⟩
  change quotHilbIdealMapAlgEquiv (B := B) hN
      (Ideal.quotientEquivAlgOfEq B _
        ((quotHilbIdealLinearEquiv (map f N) (hilbIdealLocus_map_eq_bot hN f)).symm qB)) =
    (1 : B) ⊗ₜ[A] φ y
  obtain ⟨zB, hqB⟩ := Submodule.Quotient.mk_surjective _ qB
  rw [← hqB, quotHilbIdealLinearEquiv_symm_mk, Ideal.quotientEquivAlgOfEq_mk,
    quotHilbIdealMapAlgEquiv_def]
  have hnat_y := hnat ⟨y.1, (mem_hilbIdeal N hN).1 y.2⟩
  change ((baseChangeMkQ B N.toSubmodule).quotKerEquivOfSurjective
      (baseChangeMkQ_surjective N.toSubmodule))
    ((Submodule.quotEquivOfEq _ _ (map_toSubmodule f N)) qB) = (1 : B) ⊗ₜ[A] θ ⟨y.1, _⟩ at hnat_y
  rw [← hqB, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk] at hnat_y
  rw [hnat_y]
  simp [θ]

end DualNumber

/-! ### 4. Principal non-zero-divisor tangent isomorphism and `ℤ[X] ⧸ (X ^ k)` witnesses -/

section PrincipalIdeal

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {A : Type w} [CommRing A] [Algebra R A] {k : ℕ}

private noncomputable def spanSingletonLinearEquiv {P : Type*} [CommRing P] {g : P}
    (hg : ∀ z : P, g * z = 0 → z = 0) : P ≃ₗ[P] Ideal.span ({g} : Set P) :=
  LinearEquiv.ofBijective
    ((LinearMap.mulRight P g).codRestrict (Ideal.span ({g} : Set P)) fun z ↦
      Ideal.mem_span_singleton.2 ⟨z, mul_comm z g⟩)
    ⟨fun z₁ z₂ h ↦ sub_eq_zero.1 <| hg (z₁ - z₂) <| by
        have h' : z₁ * g = z₂ * g := congrArg Subtype.val h
        rw [mul_comm, sub_mul, h', sub_self],
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hx
        exact ⟨z, Subtype.ext (mul_comm z g)⟩⟩

/-- **Evaluation isomorphism for a principal non-zero-divisor ideal.** When `g ∈ A ⊗[R] S` is a
non-zero-divisor, evaluating an `(A ⊗[R] S)`-linear homomorphism `Ideal.span {g} →
(A ⊗[R] S) ⧸ Ideal.span {g}` at `g` defines an `A`-linear isomorphism onto
`(A ⊗[R] S) ⧸ Ideal.span {g}`. -/
noncomputable def principalIdealHomEquiv {g : A ⊗[R] S}
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0) :
    (Ideal.span ({g} : Set (A ⊗[R] S)) →ₗ[A ⊗[R] S]
        ((A ⊗[R] S) ⧸ Ideal.span ({g} : Set (A ⊗[R] S)))) ≃ₗ[A]
      ((A ⊗[R] S) ⧸ Ideal.span ({g} : Set (A ⊗[R] S))) where
  toFun φ := φ ⟨g, Ideal.subset_span rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := LinearMap.toSpanSingleton (A ⊗[R] S) _ q ∘ₗ
    (spanSingletonLinearEquiv hg).symm.toLinearMap
  left_inv φ := by
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
    have hc : spanSingletonLinearEquiv hg c = ⟨g * c, Ideal.mem_span_singleton.2 ⟨c, rfl⟩⟩ :=
      Subtype.ext (mul_comm c g)
    have hcsym :
        (spanSingletonLinearEquiv hg).symm ⟨g * c, Ideal.mem_span_singleton.2 ⟨c, rfl⟩⟩ = c :=
      (spanSingletonLinearEquiv hg).injective (by simp [hc])
    have hsmul :
        (⟨g * c, Ideal.mem_span_singleton.2 ⟨c, rfl⟩⟩ : Ideal.span ({g} : Set (A ⊗[R] S))) =
          c • ⟨g, Ideal.subset_span rfl⟩ :=
      Subtype.ext (mul_comm g c)
    dsimp only
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hcsym, LinearMap.toSpanSingleton_apply,
      hsmul, map_smul]
  right_inv q := by
    have hg1 : spanSingletonLinearEquiv hg 1 = ⟨g, Ideal.subset_span rfl⟩ :=
      Subtype.ext (one_mul g)
    have hgsym : (spanSingletonLinearEquiv hg).symm ⟨g, Ideal.subset_span rfl⟩ = 1 :=
      (spanSingletonLinearEquiv hg).injective (by simp [hg1])
    dsimp only
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hgsym, LinearMap.toSpanSingleton_apply, one_smul]

/-- Evaluation formula for `Module.Grassmannian.principalIdealHomEquiv`. -/
@[simp, grind =] theorem principalIdealHomEquiv_apply {g : A ⊗[R] S}
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0)
    (φ : Ideal.span ({g} : Set (A ⊗[R] S)) →ₗ[A ⊗[R] S]
      ((A ⊗[R] S) ⧸ Ideal.span ({g} : Set (A ⊗[R] S)))) :
    principalIdealHomEquiv hg φ = φ ⟨g, Ideal.subset_span rfl⟩ := (rfl)

/-- Evaluation of `(principalIdealHomEquiv hg).symm q` on a multiple `c * g` of the generator. -/
@[simp] theorem principalIdealHomEquiv_symm_apply_mul {g : A ⊗[R] S}
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0)
    (q : (A ⊗[R] S) ⧸ Ideal.span ({g} : Set (A ⊗[R] S))) (c : A ⊗[R] S) :
    (principalIdealHomEquiv hg).symm q ⟨c * g, Ideal.mem_span_singleton.2 ⟨c, mul_comm c g⟩⟩ =
      c • q := by
  have hc : spanSingletonLinearEquiv hg c = ⟨c * g, Ideal.mem_span_singleton.2 ⟨c, mul_comm c g⟩⟩ :=
    rfl
  have hcsym : (spanSingletonLinearEquiv hg).symm
      ⟨c * g, Ideal.mem_span_singleton.2 ⟨c, mul_comm c g⟩⟩ = c :=
    (spanSingletonLinearEquiv hg).injective (by simp [hc])
  dsimp only [principalIdealHomEquiv, LinearEquiv.coe_symm_mk]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hcsym, LinearMap.toSpanSingleton_apply]

private def idealHomCongrOfEq {I J : Ideal (A ⊗[R] S)} (h : I = J) :
    (I →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ I)) ≃ₗ[A] (J →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ J)) := by
  cases h
  exact LinearEquiv.refl A _

private lemma idealHomCongrOfEq_eval {I J : Ideal (A ⊗[R] S)} (h : I = J)
    (φ : I →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ I)) {x : A ⊗[R] S} (hxJ : x ∈ J) :
    Ideal.quotientEquivAlgOfEq A h.symm (idealHomCongrOfEq h φ ⟨x, hxJ⟩) =
      φ ⟨x, h.symm ▸ hxJ⟩ := by
  cases h
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (φ ⟨x, hxJ⟩)
  change Ideal.quotientEquivAlgOfEq A rfl (φ ⟨x, hxJ⟩) = φ ⟨x, hxJ⟩
  rw [← hw, Ideal.quotientEquivAlgOfEq_mk]

/-- **Hilbert Zariski tangent isomorphism for principal non-zero-divisor ideals.** If
`N.hilbIdeal hN = Ideal.span {g}` for a non-zero-divisor `g ∈ A ⊗[R] S`, then evaluation at `g`
identifies the Hilbert Zariski tangent `A`-module `A`-linearly with
`(A ⊗[R] S) ⧸ N.hilbIdeal hN`. -/
noncomputable def hilbTangentPrincipalLinearEquiv
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) {g : A ⊗[R] S}
    (hI : N.hilbIdeal hN = Ideal.span ({g} : Set (A ⊗[R] S)))
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0) :
    (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ≃ₗ[A]
      ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  (idealHomCongrOfEq hI).trans <|
    (principalIdealHomEquiv hg).trans (Ideal.quotientEquivAlgOfEq A hI.symm).toLinearEquiv

/-- Evaluation formula for `hilbTangentPrincipalLinearEquiv` at the principal generator `g`. -/
@[simp, grind =] theorem hilbTangentPrincipalLinearEquiv_apply
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) {g : A ⊗[R] S}
    (hI : N.hilbIdeal hN = Ideal.span ({g} : Set (A ⊗[R] S)))
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0)
    (φ : N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :
    hilbTangentPrincipalLinearEquiv N hN hI hg φ = φ ⟨g, hI ▸ Ideal.subset_span rfl⟩ :=
  idealHomCongrOfEq_eval hI φ (Ideal.subset_span rfl)

/-- For a principal non-zero-divisor ideal `N.hilbIdeal hN = Ideal.span {g}`, the Hilbert Zariski
tangent module is finitely generated over `A`. -/
theorem finite_hilbTangent_of_principal
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) {g : A ⊗[R] S}
    (hI : N.hilbIdeal hN = Ideal.span ({g} : Set (A ⊗[R] S)))
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0) :
    Module.Finite A (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :=
  Module.Finite.equiv (hilbTangentPrincipalLinearEquiv N hN hI hg).symm

/-- For a principal non-zero-divisor ideal `N.hilbIdeal hN = Ideal.span {g}`, the Hilbert Zariski
tangent module is projective over `A`. -/
theorem projective_hilbTangent_of_principal
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) {g : A ⊗[R] S}
    (hI : N.hilbIdeal hN = Ideal.span ({g} : Set (A ⊗[R] S)))
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0) :
    Module.Projective A (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :=
  Module.Projective.of_equiv (hilbTangentPrincipalLinearEquiv N hN hI hg).symm

/-- For a principal non-zero-divisor ideal `N.hilbIdeal hN = Ideal.span {g}`, the Hilbert Zariski
tangent module has constant stalk rank `k` at every prime ideal `p : PrimeSpectrum A`. -/
theorem rankAtStalk_hilbTangent_of_principal
    (N : G(k, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) {g : A ⊗[R] S}
    (hI : N.hilbIdeal hN = Ideal.span ({g} : Set (A ⊗[R] S)))
    (hg : ∀ z : A ⊗[R] S, g * z = 0 → z = 0) (p : PrimeSpectrum A) :
    Module.rankAtStalk (N.hilbIdeal hN →ₗ[A ⊗[R] S] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) p = k := by
  rw [Module.rankAtStalk_eq_of_equiv (hilbTangentPrincipalLinearEquiv N hN hI hg)]
  exact rankAtStalk_quotient_hilbIdeal N hN p

end PrincipalIdeal

section IntPolyPowWitnesses

open Polynomial

private noncomputable def intPolyPowMap (k : ℕ) : ℤ ⊗[ℤ] ℤ[X] →ₗ[ℤ] (Fin k → ℤ) :=
  (LinearMap.pi fun i : Fin k ↦ lcoeff ℤ i.1).comp
    (Algebra.TensorProduct.lid ℤ ℤ[X]).toLinearMap

private theorem intPolyPowMap_apply (k : ℕ) (z : ℤ ⊗[ℤ] ℤ[X]) (i : Fin k) :
    intPolyPowMap k z i = (Algebra.TensorProduct.lid ℤ ℤ[X] z).coeff i.1 := (rfl)

private theorem intPolyPowMap_surjective (k : ℕ) : Function.Surjective (intPolyPowMap k) :=
  fun w ↦ ⟨(1 : ℤ) ⊗ₜ[ℤ] ∑ j : Fin k, C (w j) * X ^ j.1, by
    ext i
    rw [intPolyPowMap_apply, Algebra.TensorProduct.lid_tmul, one_smul, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [show i.1 ≠ j.1 from fun h ↦ hji (Fin.ext h.symm)]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim⟩

private theorem dvd_X_pow_iff_forall_coeff_eq_zero (k : ℕ) (f : ℤ[X]) :
    (X ^ k : ℤ[X]) ∣ f ↔ ∀ i : Fin k, f.coeff i.1 = 0 := by
  rw [X_pow_dvd_iff]
  exact ⟨fun h i ↦ h i.1 i.2, fun h d hd ↦ h ⟨d, hd⟩⟩

private noncomputable def polyPowIntIdeal (k : ℕ) : Ideal (ℤ ⊗[ℤ] ℤ[X]) :=
  Ideal.span ({(1 : ℤ) ⊗ₜ[ℤ] (X ^ k : ℤ[X])} : Set (ℤ ⊗[ℤ] ℤ[X]))

private theorem mem_polyPowIntIdeal_iff (k : ℕ) (z : ℤ ⊗[ℤ] ℤ[X]) :
    z ∈ polyPowIntIdeal k ↔ z ∈ LinearMap.ker (intPolyPowMap k) := by
  rw [polyPowIntIdeal, Ideal.mem_span_singleton, LinearMap.mem_ker, funext_iff]
  simp only [intPolyPowMap_apply, Pi.zero_apply, ← dvd_X_pow_iff_forall_coeff_eq_zero]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Algebra.TensorProduct.lid ℤ ℤ[X] w, ?_⟩
    rw [map_mul, Algebra.TensorProduct.lid_tmul, one_smul]
  · rintro ⟨q, hq⟩
    refine ⟨(1 : ℤ) ⊗ₜ[ℤ] q, ?_⟩
    apply (Algebra.TensorProduct.lid ℤ ℤ[X]).injective
    rw [hq, map_mul, Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul,
      one_smul, one_smul]

private noncomputable def polyPowIntQuotEquiv (k : ℕ) :
    ((ℤ ⊗[ℤ] ℤ[X]) ⧸ polyPowIntIdeal k) ≃ₗ[ℤ] (Fin k → ℤ) :=
  (Submodule.Quotient.restrictScalarsEquiv ℤ (polyPowIntIdeal k)).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (Submodule.ext (mem_polyPowIntIdeal_iff k))).trans
      ((intPolyPowMap k).quotKerEquivOfSurjective (intPolyPowMap_surjective k))

private noncomputable def polyPowIntIdealSubtype (k : ℕ) :
    {I : Ideal (ℤ ⊗[ℤ] ℤ[X]) //
      Module.Finite ℤ ((ℤ ⊗[ℤ] ℤ[X]) ⧸ I) ∧ Module.Projective ℤ ((ℤ ⊗[ℤ] ℤ[X]) ⧸ I) ∧
        ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ((ℤ ⊗[ℤ] ℤ[X]) ⧸ I) p = k} :=
  ⟨polyPowIntIdeal k,
    Module.Finite.equiv (polyPowIntQuotEquiv k).symm,
    Module.Projective.of_equiv (polyPowIntQuotEquiv k).symm,
    fun p ↦ by
      rw [Module.rankAtStalk_eq_of_equiv (polyPowIntQuotEquiv k)]
      simp⟩

/-- The rank-`k` Grassmannian point in `G(k, ℤ ⊗[ℤ] ℤ[X]; ℤ)` cut out by the principal monomial
ideal `(1 ⊗ₜ X ^ k)`, whose quotient `ℤ[X] ⧸ (X ^ k) ≅ ℤ^k` is free of rank `k` over `ℤ`. -/
noncomputable def intPolyPowPoint (k : ℕ) : G(k, ℤ ⊗[ℤ] ℤ[X]; ℤ) :=
  (hilbIdealLocusEquiv.symm (polyPowIntIdealSubtype k)).1

/-- `intPolyPowPoint k` lies on the Hilbert ideal-multiplication locus (`hilbIdealLocus = ⊥`). -/
@[simp] theorem hilbIdealLocus_intPolyPowPoint (k : ℕ) : (intPolyPowPoint k).hilbIdealLocus = ⊥ :=
  (hilbIdealLocusEquiv.symm (polyPowIntIdealSubtype k)).2

/-- The Hilbert ideal of `intPolyPowPoint k` is generated by `1 ⊗ₜ X ^ k`. -/
theorem hilbIdeal_intPolyPowPoint (k : ℕ) :
    (intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k) =
      Ideal.span ({(1 : ℤ) ⊗ₜ[ℤ] (X ^ k : ℤ[X])} : Set (ℤ ⊗[ℤ] ℤ[X])) :=
  hilbIdeal_eq (intPolyPowPoint k) (hilbIdealLocus_intPolyPowPoint k)
    (toSubmodule_hilbIdealLocusEquiv_symm_apply (polyPowIntIdealSubtype k)).symm

private theorem mul_eq_zero_of_one_tmul_X_pow (k : ℕ) (z : ℤ ⊗[ℤ] ℤ[X])
    (hz : ((1 : ℤ) ⊗ₜ[ℤ] (X ^ k : ℤ[X])) * z = 0) : z = 0 := by
  apply (Algebra.TensorProduct.lid ℤ ℤ[X]).injective
  rw [map_zero]
  have hz' := congrArg (Algebra.TensorProduct.lid ℤ ℤ[X]) hz
  rw [map_mul, map_zero, Algebra.TensorProduct.lid_tmul, one_smul] at hz'
  exact (mul_eq_zero.1 hz').resolve_left (monic_X_pow k).ne_zero

private theorem toSubmodule_intPolyPowPoint_eq_ker (k : ℕ) :
    (intPolyPowPoint k).toSubmodule = LinearMap.ker (intPolyPowMap k) := by
  have h1 := restrictScalars_hilbIdeal (intPolyPowPoint k) (hilbIdealLocus_intPolyPowPoint k)
  rw [hilbIdeal_intPolyPowPoint] at h1
  exact h1.symm.trans (Submodule.ext (mem_polyPowIntIdeal_iff k))

/-- Canonical `ℤ`-linear isomorphism identifying the Hilbert Zariski tangent module at
`intPolyPowPoint k` (`I = (X ^ k) ⊆ ℤ[X]`) with `Fin k → ℤ`. -/
noncomputable def intPolyPowHilbTangentEquiv (k : ℕ) :
    ((intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k) →ₗ[ℤ ⊗[ℤ] ℤ[X]]
        ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k))) ≃ₗ[ℤ]
      (Fin k → ℤ) :=
  (hilbTangentPrincipalLinearEquiv (intPolyPowPoint k) (hilbIdealLocus_intPolyPowPoint k)
    (hilbIdeal_intPolyPowPoint k) (mul_eq_zero_of_one_tmul_X_pow k)).trans <|
    (quotHilbIdealLinearEquiv (intPolyPowPoint k) (hilbIdealLocus_intPolyPowPoint k)).trans <|
      (Submodule.quotEquivOfEq _ _ (toSubmodule_intPolyPowPoint_eq_ker k)).trans
        ((intPolyPowMap k).quotKerEquivOfSurjective (intPolyPowMap_surjective k))

/-- The Hilbert Zariski tangent module at `intPolyPowPoint k` is finitely generated over `ℤ`. -/
theorem finite_intPolyPowPoint_hilbTangent (k : ℕ) :
    Module.Finite ℤ
      ((intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k) →ₗ[ℤ ⊗[ℤ] ℤ[X]]
        ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k))) :=
  Module.Finite.equiv (intPolyPowHilbTangentEquiv k).symm

/-- The Hilbert Zariski tangent module at `intPolyPowPoint k` is free over `ℤ`. -/
theorem free_intPolyPowPoint_hilbTangent (k : ℕ) :
    Module.Free ℤ
      ((intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k) →ₗ[ℤ ⊗[ℤ] ℤ[X]]
        ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k))) :=
  Module.Free.of_equiv (intPolyPowHilbTangentEquiv k).symm

/-- The Hilbert Zariski tangent module at `intPolyPowPoint k` has constant stalk rank `k` at every
prime ideal of `ℤ`. -/
@[simp] theorem rankAtStalk_intPolyPowPoint_hilbTangent (k : ℕ) (p : PrimeSpectrum ℤ) :
    Module.rankAtStalk
      ((intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k) →ₗ[ℤ ⊗[ℤ] ℤ[X]]
        ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).hilbIdeal (hilbIdealLocus_intPolyPowPoint k))) p =
      k :=
  rankAtStalk_hilbTangent_of_principal (intPolyPowPoint k) (hilbIdealLocus_intPolyPowPoint k)
    (hilbIdeal_intPolyPowPoint k) (mul_eq_zero_of_one_tmul_X_pow k) p

private theorem mem_toSubmodule_intPolyPowPoint_iff (k : ℕ) (z : ℤ ⊗[ℤ] ℤ[X]) :
    z ∈ (intPolyPowPoint k).toSubmodule ↔
      (X ^ k : ℤ[X]) ∣ Algebra.TensorProduct.lid ℤ ℤ[X] z := by
  rw [toSubmodule_intPolyPowPoint_eq_ker, LinearMap.mem_ker, funext_iff,
    dvd_X_pow_iff_forall_coeff_eq_zero]
  rfl

private noncomputable def intPolyPowSubmoduleMap (k : ℕ) :
    ℤ[X] →ₗ[ℤ] (intPolyPowPoint k).toSubmodule :=
  ((TensorProduct.mk ℤ ℤ ℤ[X] 1).comp (LinearMap.mulLeft ℤ (X ^ k : ℤ[X]))).codRestrict
    (intPolyPowPoint k).toSubmodule fun f ↦ by
      rw [mem_toSubmodule_intPolyPowPoint_iff]
      change (X ^ k : ℤ[X]) ∣ Algebra.TensorProduct.lid ℤ ℤ[X] ((1 : ℤ) ⊗ₜ[ℤ] (X ^ k * f))
      rw [Algebra.TensorProduct.lid_tmul, one_smul]
      exact dvd_mul_right _ _

private theorem intPolyPowSubmoduleMap_coe (k : ℕ) (f : ℤ[X]) :
    (intPolyPowSubmoduleMap k f).1 = (1 : ℤ) ⊗ₜ[ℤ] (X ^ k * f) := (rfl)

private noncomputable def intPolyPowSubmoduleEquiv (k : ℕ) :
    ℤ[X] ≃ₗ[ℤ] (intPolyPowPoint k).toSubmodule :=
  LinearEquiv.ofBijective (intPolyPowSubmoduleMap k)
    ⟨fun f₁ f₂ h ↦ by
        have h' := congrArg (Algebra.TensorProduct.lid ℤ ℤ[X] ∘ Subtype.val) h
        simp only [Function.comp_apply, intPolyPowSubmoduleMap_coe,
          Algebra.TensorProduct.lid_tmul, one_smul] at h'
        exact (mul_right_inj' (monic_X_pow k).ne_zero).1 h',
      fun ⟨z, hz⟩ ↦ by
        obtain ⟨q, hq⟩ := (mem_toSubmodule_intPolyPowPoint_iff k z).1 hz
        refine ⟨q, Subtype.ext ?_⟩
        apply (Algebra.TensorProduct.lid ℤ ℤ[X]).injective
        rw [intPolyPowSubmoduleMap_coe, Algebra.TensorProduct.lid_tmul, one_smul, hq]⟩

/-- **Contrast with the ambient Grassmannian tangent space.** For `1 ≤ k`, whereas the Hilbert
tangent module at `intPolyPowPoint k` is free of finite rank `k` over `ℤ`, the ambient Grassmannian
tangent module `(intPolyPowPoint k).toSubmodule →ₗ[ℤ] ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k))` is
not finitely generated over `ℤ`. -/
theorem not_finite_intPolyPowPoint_grassmannianTangent {k : ℕ} (hk : 1 ≤ k) :
    ¬ Module.Finite ℤ
      ((intPolyPowPoint k).toSubmodule →ₗ[ℤ]
        ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).toSubmodule)) := by
  intro hfin
  let i0 : Fin k := ⟨0, hk⟩
  let qEquiv : ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).toSubmodule) ≃ₗ[ℤ] (Fin k → ℤ) :=
    (Submodule.quotEquivOfEq _ _ (toSubmodule_intPolyPowPoint_eq_ker k)).trans
      ((intPolyPowMap k).quotKerEquivOfSurjective (intPolyPowMap_surjective k))
  let e : ((intPolyPowPoint k).toSubmodule →ₗ[ℤ]
      ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint k).toSubmodule)) ≃ₗ[ℤ] (ℤ[X] →ₗ[ℤ] (Fin k → ℤ)) :=
    (intPolyPowSubmoduleEquiv k).symm.arrowCongr qEquiv
  have hfin' : Module.Finite ℤ (ℤ[X] →ₗ[ℤ] (Fin k → ℤ)) := Module.Finite.equiv e
  let projMap : (ℤ[X] →ₗ[ℤ] (Fin k → ℤ)) →ₗ[ℤ] Module.Dual ℤ ℤ[X] :=
    LinearMap.llcomp ℤ ℤ[X] (Fin k → ℤ) ℤ (LinearMap.proj i0)
  have hsurj : Function.Surjective projMap := fun φ ↦
    ⟨LinearMap.single ℤ (fun _ : Fin k ↦ ℤ) i0 ∘ₗ φ, by ext f; simp [projMap]⟩
  have hdual : Module.Finite ℤ (Module.Dual ℤ ℤ[X]) := Module.Finite.of_surjective projMap hsurj
  exact Polynomial.not_finite ((Module.finite_dual_iff ℤ).1 hdual)

/-- Explicit `ℤ`-linear Grassmannian tangent vector at `intPolyPowPoint 2` (`I = (X ^ 2) ⊆ ℤ[X]`)
sending `1 ⊗ₜ X ^ 2 ↦ [1 ⊗ₜ 1]` and `1 ⊗ₜ X ^ m ↦ 0` for `m ≥ 3`, which fails `ℤ[X]`-linearity. -/
noncomputable def intPolyPowSqBadDeformation :
    (intPolyPowPoint 2).toSubmodule →ₗ[ℤ]
      ((ℤ ⊗[ℤ] ℤ[X]) ⧸ (intPolyPowPoint 2).toSubmodule) :=
  ((intPolyPowPoint 2).toSubmodule.mkQ ∘ₗ
    (TensorProduct.mk ℤ ℤ ℤ[X] 1) ∘ₗ
      Algebra.linearMap ℤ ℤ[X] ∘ₗ
        Polynomial.lcoeff ℤ 2 ∘ₗ
          (Algebra.TensorProduct.lid ℤ ℤ[X]).toLinearMap) ∘ₗ
    (intPolyPowPoint 2).toSubmodule.subtype

/-- Evaluation formula for `Module.Grassmannian.intPolyPowSqBadDeformation`. -/
theorem intPolyPowSqBadDeformation_def (y : (intPolyPowPoint 2).toSubmodule) :
    intPolyPowSqBadDeformation y =
      (intPolyPowPoint 2).toSubmodule.mkQ
        ((1 : ℤ) ⊗ₜ[ℤ] C ((Algebra.TensorProduct.lid ℤ ℤ[X] y.1).coeff 2)) := (rfl)

/-- The dual-number Grassmannian deformation associated to `intPolyPowSqBadDeformation` does not
lie on the Hilbert ideal locus (`hilbIdealLocus ≠ ⊥`), witnessing strictness of the `(A ⊗[R] S)`-
linearity condition inside the ambient Grassmannian tangent space. -/
theorem hilbIdealLocus_dualNumber_intPolyPowSqBadDeformation_ne_bot :
    (dualNumberFiberEquiv (M := ℤ[X]) (intPolyPowPoint 2)
      intPolyPowSqBadDeformation).1.hilbIdealLocus ≠ ⊥ := by
  intro hbot
  have hmul := (hilbIdealLocus_dualNumberFiberEquiv_eq_bot_iff_forall_mul
    (R := ℤ) (S := ℤ[X]) (A := ℤ) (intPolyPowPoint 2) (hilbIdealLocus_intPolyPowPoint 2)
    intPolyPowSqBadDeformation).1 hbot
  have hy : ((1 : ℤ) ⊗ₜ[ℤ] (X ^ 2 : ℤ[X])) ∈
      (intPolyPowPoint 2).hilbIdeal (hilbIdealLocus_intPolyPowPoint 2) := by
    rw [hilbIdeal_intPolyPowPoint]
    exact Ideal.subset_span rfl
  let y₀ : (intPolyPowPoint 2).hilbIdeal (hilbIdealLocus_intPolyPowPoint 2) :=
    ⟨(1 : ℤ) ⊗ₜ[ℤ] (X ^ 2 : ℤ[X]), hy⟩
  have hX := hmul X y₀
  have hX3 : ((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) * ((1 : ℤ) ⊗ₜ[ℤ] (X ^ 2 : ℤ[X])) =
      (1 : ℤ) ⊗ₜ[ℤ] (X ^ 3 : ℤ[X]) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg ((1 : ℤ) ⊗ₜ[ℤ] ·) (by ring)
  have h0 : intPolyPowSqBadDeformation ⟨((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) * y₀.1,
      (mem_hilbIdeal (R := ℤ) (S := ℤ[X]) (A := ℤ) (intPolyPowPoint 2)
        (hilbIdealLocus_intPolyPowPoint 2)).1 (((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) • y₀).2⟩ = 0 := by
    simp [y₀, intPolyPowSqBadDeformation_def, hX3, coeff_X_pow]
  have hlhs : ((hilbDualDeformationLinearEquiv (R := ℤ) (S := ℤ[X]) (A := ℤ) (intPolyPowPoint 2)
      (hilbIdealLocus_intPolyPowPoint 2)).symm intPolyPowSqBadDeformation)
        (((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) • y₀) = 0 :=
    ((quotHilbIdealLinearEquiv (R := ℤ) (S := ℤ[X]) (A := ℤ) (intPolyPowPoint 2)
      (hilbIdealLocus_intPolyPowPoint 2)).symm.map_eq_zero_iff).2 h0
  have h1 : intPolyPowSqBadDeformation ⟨y₀.1, (mem_hilbIdeal (R := ℤ) (S := ℤ[X]) (A := ℤ)
      (intPolyPowPoint 2) (hilbIdealLocus_intPolyPowPoint 2)).1 y₀.2⟩ =
      Submodule.Quotient.mk ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ[X])) := by
    simp [y₀, intPolyPowSqBadDeformation_def]
  have hq1 : ((hilbDualDeformationLinearEquiv (R := ℤ) (S := ℤ[X]) (A := ℤ) (intPolyPowPoint 2)
      (hilbIdealLocus_intPolyPowPoint 2)).symm intPolyPowSqBadDeformation) y₀ =
      Ideal.Quotient.mk
        ((intPolyPowPoint 2).hilbIdeal (hilbIdealLocus_intPolyPowPoint 2))
        ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ[X])) := by
    refine (congrArg ((quotHilbIdealLinearEquiv (R := ℤ) (S := ℤ[X]) (A := ℤ)
      (intPolyPowPoint 2) (hilbIdealLocus_intPolyPowPoint 2)).symm) h1).trans ?_
    exact quotHilbIdealLinearEquiv_symm_mk (R := ℤ) (S := ℤ[X]) (A := ℤ)
      (intPolyPowPoint 2) (hilbIdealLocus_intPolyPowPoint 2) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ[X]))
  have hrhs : ((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) • ((hilbDualDeformationLinearEquiv (R := ℤ) (S := ℤ[X])
      (A := ℤ) (intPolyPowPoint 2) (hilbIdealLocus_intPolyPowPoint 2)).symm
        intPolyPowSqBadDeformation y₀) =
      Ideal.Quotient.mk
        ((intPolyPowPoint 2).hilbIdeal (hilbIdealLocus_intPolyPowPoint 2))
        ((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) := by
    rw [hq1]
    change Ideal.Quotient.mk
      ((intPolyPowPoint 2).hilbIdeal (hilbIdealLocus_intPolyPowPoint 2))
      (((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) * ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ[X]))) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hlhs, hrhs] at hX
  have hmem : ((1 : ℤ) ⊗ₜ[ℤ] (X : ℤ[X])) ∈ (intPolyPowPoint 2).toSubmodule :=
    (mem_hilbIdeal (R := ℤ) (S := ℤ[X]) (A := ℤ) (intPolyPowPoint 2)
      (hilbIdealLocus_intPolyPowPoint 2)).1 (Ideal.Quotient.eq_zero_iff_mem.1 hX.symm)
  rw [toSubmodule_intPolyPowPoint_eq_ker, LinearMap.mem_ker] at hmem
  have h2 := congrFun hmem (1 : Fin 2)
  simp [intPolyPowMap_apply] at h2

end IntPolyPowWitnesses

end Module.Grassmannian
