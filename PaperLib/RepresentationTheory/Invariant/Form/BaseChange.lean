module

public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.InvariantForm

import TauCeti.RepresentationTheory.InvariantForm.BaseChange

/-!
# Scalar extension, Scharlau transfer, and tensor products of invariant bilinear forms

We study how invariant bilinear forms on monoid and group representations behave under Scharlau
transfer along linear functionals, scalar extension and faithful descent along commutative algebras,
flat base change, and tensor products of representations.

1. **Scharlau transfer, lifted base change, and faithful scalar descent**:
   Composing an `A`-bilinear form `B` on `V` with `f : A →ₗ[R] R` defines the Scharlau transfer
   `PaperLib.LinearMap.BilinForm.scharlauTransfer B f`, preserving symmetry, alternativity, and
   invariance for `ρ.restrictScalars R`. Dually, `LinearMap.BilinMap.liftBaseChange A C` is
   invariant for `Representation.baseChange A σ` iff `C` is `G`-invariant on `W`, and under
   `[FaithfulSMul R A]` scalar extension reflects invariance and embeds `invariantForms σ`
   injectively.
2. **Flat base change and field-extension rank invariance**:
   For finite projective `W`, `TauCeti.Module.Dual.baseChangeEvaluationEquiv` upgrades to an
   equivalence of `L`-representations `PaperLib.Representation.baseChangeDualEquiv L σ`. For flat
   `L`, finite `G`, and finite free `W`, this combines with
   `TauCeti.Representation.invariantFormsEquivIntertwiningMapDual` and
   `Representation.intertwiningMapBaseChangeEquiv` to yield the canonical `L`-linear isomorphism
   `PaperLib.Representation.invariantFormsBaseChangeEquiv L σ`, implying `finrank` invariance over
   field extensions (`PaperLib.Representation.finrank_invariantForms_baseChange`).
3. **Tensor products, orthogonal–symplectic parity, and perfect pairings**:
   Tensor products preserve `G`-invariance (`PaperLib.Representation.IsInvariantForm.tmul`),
   satisfy the characteristic-free orthogonal–symplectic parity rules
   (`PaperLib.LinearMap.IsAlt.tmul_isSymm`, `PaperLib.LinearMap.IsSymm.tmul_isAlt`,
   `PaperLib.LinearMap.IsAlt.tmul_isAlt_of_isSymm`), and preserve perfect pairings on finite
   projective modules (`PaperLib.LinearMap.BilinForm.instIsPerfPairTmul`) and nondegeneracy on
   finite-dimensional vector spaces (`PaperLib.LinearMap.BilinForm.Nondegenerate.tmul`).

## Main definitions

* `PaperLib.LinearMap.BilinForm.scharlauTransfer`,
  `PaperLib.LinearMap.BilinForm.scharlauTransferLinearMap`: Scharlau transfer of an `A`-bilinear
  form along an `R`-linear functional `f : A →ₗ[R] R`.
* `PaperLib.Representation.invariantFormsScharlauMap`,
  `PaperLib.Representation.symmetricInvariantFormsScharlauMap`,
  `PaperLib.Representation.alternatingInvariantFormsScharlauMap`: `R`-linear Scharlau transfer maps
  on invariant, symmetric invariant, and alternating invariant bilinear forms.
* `PaperLib.Representation.invariantFormsBaseChangeMap`,
  `PaperLib.Representation.symmetricInvariantFormsBaseChangeMap`,
  `PaperLib.Representation.alternatingInvariantFormsBaseChangeMap`: `R`-linear scalar extension maps
  on invariant, symmetric invariant, and alternating invariant bilinear forms.
* `PaperLib.Representation.baseChangeDualEquiv`,
  `PaperLib.Representation.invariantFormsBaseChangeEquiv`: equivariant dual base-change equivalence
  and flat base-change isomorphism for invariant bilinear forms.
* `PaperLib.Representation.invariantFormsTmul`: `k`-bilinear tensor product map on invariant
  bilinear forms.

## Main results

* `PaperLib.LinearMap.BilinForm.scharlauTransfer_def`,
  `PaperLib.LinearMap.BilinForm.scharlauTransfer_apply`,
  `PaperLib.LinearMap.BilinForm.toQuadraticMap_scharlauTransfer`,
  `PaperLib.LinearMap.BilinForm.IsSymm.scharlauTransfer`,
  `PaperLib.LinearMap.BilinForm.IsAlt.scharlauTransfer`,
  `PaperLib.Representation.IsInvariantForm.scharlauTransfer`: compatibility of Scharlau transfer
  with quadratic forms, symmetry, alternativity, and `G`-invariance.
* `PaperLib.Representation.isInvariantForm_liftBaseChange_iff`,
  `PaperLib.Representation.isInvariantForm_baseChange_iff`,
  `PaperLib.Representation.invariantFormsBaseChangeMap_injective`,
  `PaperLib.Representation.symmetricInvariantFormsBaseChangeMap_injective`,
  `PaperLib.Representation.alternatingInvariantFormsBaseChangeMap_injective`: lifted base-change
  invariance characterization and faithful scalar descent.
* `PaperLib.Representation.baseChangeDualEquiv_tmul`,
  `PaperLib.Representation.baseChangeDualEquiv_symm_baseChange`,
  `PaperLib.Representation.coe_invariantFormsBaseChangeEquiv_tmul`,
  `PaperLib.Representation.invariantFormsBaseChangeEquiv_symm_baseChange`,
  `PaperLib.Representation.instModuleFreeInvariantFormsBaseChange`,
  `PaperLib.Representation.instModuleFiniteInvariantFormsBaseChange`,
  `PaperLib.Representation.finrank_invariantForms_baseChange`: explicit evaluation and rank
  invariance of invariant bilinear forms under scalar extension.
* `PaperLib.Representation.IsInvariantForm.tmul`, `PaperLib.LinearMap.IsAlt.tmul_isSymm`,
  `PaperLib.LinearMap.IsSymm.tmul_isAlt`, `PaperLib.LinearMap.IsAlt.tmul_isAlt_of_isSymm`,
  `PaperLib.LinearMap.BilinForm.instIsPerfPairTmul`, `PaperLib.LinearMap.IsPerfPair.tmul`,
  `PaperLib.LinearMap.BilinForm.Nondegenerate.tmul`: tensor-product invariance,
  orthogonal–symplectic parity, perfect pairings, and nondegeneracy.

## References

* Winfried Scharlau, *Quadratic and Hermitian Forms*, Springer, 1985,
  `doi:10.1007/978-3-642-69971-9`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, American Mathematical Society, 2004,
  `doi:10.1090/gsm/067`.
* Richard Elman, Nikita Karpenko, and Alexander Merkurjev, *The Algebraic and Geometric Theory of
  Quadratic Forms*, Vol. 56, American Mathematical Society, 2008, `doi:10.1090/coll/056`,
  ISBN 978-0-8218-4329-1, MR2427530.
* Nicolas Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, ISBN 978-3-540-35338-6.
-/

public section

open scoped TensorProduct
open _root_.LinearMap (BilinForm BilinMap)

/-! ### Scharlau transfer of bilinear forms -/

namespace PaperLib.LinearMap.BilinForm

section ScharlauSemiring

variable {R A V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- The **Scharlau transfer** of an `A`-bilinear form `B` on an `A`-module `V` along an `R`-linear
functional `f : A →ₗ[R] R`, producing the `R`-bilinear form `(x, y) ↦ f (B x y)` on `V`. -/
def scharlauTransfer (B : BilinForm A V) (f : A →ₗ[R] R) : BilinForm R V :=
  (B.restrictScalars₁₂ R R).compr₂ f

/-- Explicit formula for `PaperLib.LinearMap.BilinForm.scharlauTransfer` as scalar restriction
followed by postcomposition with `f`. -/
theorem scharlauTransfer_def (B : BilinForm A V) (f : A →ₗ[R] R) :
    scharlauTransfer B f = (B.restrictScalars₁₂ R R).compr₂ f := by
  rfl

/-- Pointwise evaluation of `PaperLib.LinearMap.BilinForm.scharlauTransfer`. -/
@[simp, grind =]
theorem scharlauTransfer_apply (B : BilinForm A V) (f : A →ₗ[R] R) (x y : V) :
    scharlauTransfer B f x y = f (B x y) := by
  rfl

/-- Compatibility of `PaperLib.LinearMap.BilinForm.scharlauTransfer` with
`QuadraticMap.scharlauTransfer` on associated quadratic forms. -/
@[simp]
theorem toQuadraticMap_scharlauTransfer (B : BilinForm A V) (f : A →ₗ[R] R) :
    (scharlauTransfer B f).toQuadraticMap = B.toQuadraticMap.scharlauTransfer f := by
  ext x
  simp

/-- The Scharlau transfer of the zero bilinear form is zero. -/
@[simp]
theorem scharlauTransfer_zero (f : A →ₗ[R] R) :
    scharlauTransfer (0 : BilinForm A V) f = 0 := by
  ext x y
  simp

/-- The Scharlau transfer along the zero linear functional is zero. -/
@[simp]
theorem scharlauTransfer_zero_functional (B : BilinForm A V) :
    scharlauTransfer B (0 : A →ₗ[R] R) = 0 := by
  ext x y
  simp

/-- Scharlau transfer distributes over addition of bilinear forms. -/
@[simp]
theorem scharlauTransfer_add (B₁ B₂ : BilinForm A V) (f : A →ₗ[R] R) :
    scharlauTransfer (B₁ + B₂) f = scharlauTransfer B₁ f + scharlauTransfer B₂ f := by
  ext x y
  simp

/-- Scharlau transfer is `R`-homogeneous with respect to scalar multiplication on bilinear forms. -/
@[simp]
theorem scharlauTransfer_smul (B : BilinForm A V) (f : A →ₗ[R] R) (r : R) :
    scharlauTransfer (r • B) f = r • scharlauTransfer B f := by
  ext x y
  simp

/-- Scharlau transfer commutes with flipping the arguments of a bilinear form. -/
@[simp]
theorem scharlauTransfer_flip (B : BilinForm A V) (f : A →ₗ[R] R) :
    scharlauTransfer B.flip f = (scharlauTransfer B f).flip := by
  ext x y
  simp

/-- Scharlau transfer along `f : A →ₗ[R] R`, bundled as an `R`-linear map from `A`-bilinear forms
on `V` to `R`-bilinear forms on `V`. -/
def scharlauTransferLinearMap (f : A →ₗ[R] R) : BilinForm A V →ₗ[R] BilinForm R V where
  toFun B := scharlauTransfer B f
  map_add' B₁ B₂ := scharlauTransfer_add B₁ B₂ f
  map_smul' r B := scharlauTransfer_smul B f r

/-- Explicit formula for `PaperLib.LinearMap.BilinForm.scharlauTransferLinearMap` on underlying
functions. -/
theorem scharlauTransferLinearMap_def (f : A →ₗ[R] R) :
    ⇑(scharlauTransferLinearMap (V := V) f) = fun B ↦ scharlauTransfer B f := by
  rfl

/-- Applying `PaperLib.LinearMap.BilinForm.scharlauTransferLinearMap f` to `B` yields
`scharlauTransfer B f`. -/
@[simp, grind =]
theorem scharlauTransferLinearMap_apply (f : A →ₗ[R] R) (B : BilinForm A V) :
    scharlauTransferLinearMap f B = scharlauTransfer B f := by
  rfl

/-- Scharlau transfer preserves symmetry of bilinear forms. -/
theorem IsSymm.scharlauTransfer {B : BilinForm A V} (hB : B.IsSymm) (f : A →ₗ[R] R) :
    (scharlauTransfer B f).IsSymm :=
  ⟨fun x y ↦ congrArg f (hB.eq x y)⟩

/-- Scharlau transfer preserves alternativity of bilinear forms. -/
theorem IsAlt.scharlauTransfer {B : BilinForm A V} (hB : B.IsAlt) (f : A →ₗ[R] R) :
    (scharlauTransfer B f).IsAlt :=
  fun x ↦ by simp [hB.self_eq_zero x]

end ScharlauSemiring

section ScharlauRing

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- Scharlau transfer commutes with negation of bilinear forms. -/
@[simp]
theorem scharlauTransfer_neg (B : BilinForm A V) (f : A →ₗ[R] R) :
    scharlauTransfer (-B) f = -scharlauTransfer B f :=
  map_neg (scharlauTransferLinearMap f) B

/-- Scharlau transfer commutes with subtraction of bilinear forms. -/
@[simp]
theorem scharlauTransfer_sub (B₁ B₂ : BilinForm A V) (f : A →ₗ[R] R) :
    scharlauTransfer (B₁ - B₂) f = scharlauTransfer B₁ f - scharlauTransfer B₂ f :=
  map_sub (scharlauTransferLinearMap f) B₁ B₂

end ScharlauRing

end PaperLib.LinearMap.BilinForm

/-! ### Orthogonal–symplectic parity and perfect pairings for tensor products of forms -/

namespace PaperLib.LinearMap

section Parity

variable {R A M₁ M₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
  [AddCommGroup M₂] [Module R M₂]

private lemma isAlt_tmul_of_pure_of_add_flip {F : BilinMap A (M₁ ⊗[R] M₂) A}
    (hpure : ∀ (m₁ : M₁) (m₂ : M₂), F (m₁ ⊗ₜ[R] m₂) (m₁ ⊗ₜ[R] m₂) = 0)
    (hsum : F + F.flip = 0) :
    F.IsAlt := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul m₁ m₂ => exact hpure m₁ m₂
  | add x y hx hy =>
    calc
      F (x + y) (x + y) = (F x x + F y x) + (F x y + F y y) := by
        simp only [map_add, _root_.LinearMap.add_apply]
      _ = F y x + F x y := by rw [hx, hy, zero_add, add_zero]
      _ = (F + F.flip) y x := rfl
      _ = 0 := by simp [hsum]

/-- **Symplectic–symplectic parity**: the tensor product of two alternating bilinear forms over
arbitrary commutative rings is symmetric. -/
theorem IsAlt.tmul_isSymm {B₁ : BilinForm A M₁} {B₂ : BilinForm R M₂}
    (hB₁ : B₁.IsAlt) (hB₂ : B₂.IsAlt) : (B₁.tmul B₂).IsSymm := by
  rw [_root_.LinearMap.isSymm_iff_eq_flip]
  ext x₁ x₂ y₁ y₂
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    _root_.LinearMap.coe_restrictScalars, _root_.LinearMap.flip_apply,
    _root_.LinearMap.BilinForm.tmul, _root_.LinearMap.BilinForm.tensorDistrib_tmul,
    ← hB₁.neg_eq x₁ y₁, ← hB₂.neg_eq x₂ y₂, neg_smul_neg]

/-- **Orthogonal–symplectic parity**: the tensor product of a symmetric bilinear form and an
alternating bilinear form is alternating in every characteristic (including characteristic two). -/
theorem IsSymm.tmul_isAlt {B₁ : BilinForm A M₁} {B₂ : BilinForm R M₂}
    (hB₁ : _root_.LinearMap.IsSymm B₁) (hB₂ : B₂.IsAlt) : (B₁.tmul B₂).IsAlt := by
  refine isAlt_tmul_of_pure_of_add_flip (fun m₁ m₂ ↦ by simp [hB₂.self_eq_zero m₂]) ?_
  ext x₁ x₂ y₁ y₂
  have h1 : B₁ y₁ x₁ = B₁ x₁ y₁ := (hB₁.eq x₁ y₁).symm
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    _root_.LinearMap.coe_restrictScalars, _root_.LinearMap.add_apply,
    _root_.LinearMap.flip_apply, _root_.LinearMap.BilinForm.tmul,
    _root_.LinearMap.BilinForm.tensorDistrib_tmul, _root_.LinearMap.zero_apply, h1,
    ← hB₂.neg_eq x₂ y₂, ← add_smul, add_neg_cancel, zero_smul]

/-- **Symplectic–orthogonal parity**: the tensor product of an alternating bilinear form and a
symmetric bilinear form is alternating in every characteristic (including characteristic two). -/
theorem IsAlt.tmul_isAlt_of_isSymm {B₁ : BilinForm A M₁} {B₂ : BilinForm R M₂}
    (hB₁ : B₁.IsAlt) (hB₂ : _root_.LinearMap.IsSymm B₂) : (B₁.tmul B₂).IsAlt := by
  refine isAlt_tmul_of_pure_of_add_flip (fun m₁ m₂ ↦ by simp [hB₁.self_eq_zero m₁]) ?_
  ext x₁ x₂ y₁ y₂
  have h2 : B₂ y₂ x₂ = B₂ x₂ y₂ := (hB₂.eq x₂ y₂).symm
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    _root_.LinearMap.coe_restrictScalars, _root_.LinearMap.add_apply,
    _root_.LinearMap.flip_apply, _root_.LinearMap.BilinForm.tmul,
    _root_.LinearMap.BilinForm.tensorDistrib_tmul, _root_.LinearMap.zero_apply, h2,
    ← hB₁.neg_eq x₁ y₁, ← smul_add, add_neg_cancel, smul_zero]

/-- Convenience form of `PaperLib.LinearMap.IsSymm.tmul_isAlt` accepting
`LinearMap.BilinForm.IsSymm`. -/
theorem BilinForm.IsSymm.tmul_isAlt {B₁ : BilinForm A M₁} {B₂ : BilinForm R M₂}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsAlt) : (B₁.tmul B₂).IsAlt :=
  PaperLib.LinearMap.IsSymm.tmul_isAlt (B₁.isSymm_iff.mp hB₁) hB₂

/-- Convenience form of `PaperLib.LinearMap.IsAlt.tmul_isAlt_of_isSymm` accepting
`LinearMap.BilinForm.IsSymm`. -/
theorem BilinForm.IsAlt.tmul_isAlt_of_isSymm {B₁ : BilinForm A M₁} {B₂ : BilinForm R M₂}
    (hB₁ : B₁.IsAlt) (hB₂ : B₂.IsSymm) : (B₁.tmul B₂).IsAlt :=
  PaperLib.LinearMap.IsAlt.tmul_isAlt_of_isSymm hB₁ (B₂.isSymm_iff.mp hB₂)

end Parity

section PerfectPairing

variable {k M₁ M₂ : Type*} [CommRing k]
  [AddCommGroup M₁] [Module k M₁] [Module.Projective k M₁] [Module.Finite k M₁]
  [AddCommGroup M₂] [Module k M₂] [Module.Projective k M₂] [Module.Finite k M₂]

namespace BilinForm

/-- **The tensor product of perfect pairings on finite projective modules is a perfect pairing.** -/
scoped instance instIsPerfPairTmul (B₁ : BilinForm k M₁) (B₂ : BilinForm k M₂)
    [B₁.IsPerfPair] [B₂.IsPerfPair] : (B₁.tmul B₂).IsPerfPair := by
  let e : M₁ ⊗[k] M₂ ≃ₗ[k] Module.Dual k (M₁ ⊗[k] M₂) :=
    (TensorProduct.congr B₁.toPerfPair B₂.toPerfPair).trans
      (TensorProduct.dualDistribEquiv k M₁ M₂)
  have he : (B₁.tmul B₂ : M₁ ⊗[k] M₂ →ₗ[k] Module.Dual k (M₁ ⊗[k] M₂)) = e.toLinearMap := by
    ext m₁ m₂ m₁' m₂'
    simp [e]
  rw [he]
  exact _root_.LinearMap.IsPerfPair.of_bijective e.toLinearMap e.bijective

end BilinForm

/-- Explicit theorem form of `PaperLib.LinearMap.BilinForm.instIsPerfPairTmul`. -/
theorem IsPerfPair.tmul {B₁ : BilinForm k M₁} {B₂ : BilinForm k M₂}
    (hB₁ : B₁.IsPerfPair) (hB₂ : B₂.IsPerfPair) : (B₁.tmul B₂).IsPerfPair :=
  @BilinForm.instIsPerfPairTmul k M₁ M₂ _ _ _ _ _ _ _ _ _ B₁ B₂ hB₁ hB₂

end PerfectPairing

section NondegenerateField

variable {k M₁ M₂ : Type*} [Field k]
  [AddCommGroup M₁] [Module k M₁] [FiniteDimensional k M₁]
  [AddCommGroup M₂] [Module k M₂] [FiniteDimensional k M₂]

/-- **The tensor product of nondegenerate bilinear forms on finite-dimensional vector spaces is
nondegenerate.** -/
theorem BilinForm.Nondegenerate.tmul {B₁ : BilinForm k M₁} {B₂ : BilinForm k M₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) : (B₁.tmul B₂).Nondegenerate := by
  have hB₁' : B₁.IsPerfPair :=
    _root_.LinearMap.IsPerfPair.of_injective (_root_.LinearMap.ker_eq_bot.mp hB₁.ker_eq_bot)
      (_root_.LinearMap.ker_eq_bot.mp hB₁.flip.ker_eq_bot)
  have hB₂' : B₂.IsPerfPair :=
    _root_.LinearMap.IsPerfPair.of_injective (_root_.LinearMap.ker_eq_bot.mp hB₂.ker_eq_bot)
      (_root_.LinearMap.ker_eq_bot.mp hB₂.flip.ker_eq_bot)
  exact _root_.LinearMap.IsPerfPair.nondegenerate (IsPerfPair.tmul hB₁' hB₂')

end NondegenerateField

end PaperLib.LinearMap

/-! ### Invariance under Scharlau transfer, lifted base change, and faithful descent -/

namespace PaperLib.Representation

open TauCeti.Representation
open PaperLib.LinearMap.BilinForm (scharlauTransfer)

section ScharlauInvariance

variable {R A G V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Monoid G] [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- **Scharlau transfer preserves `G`-invariance**: if `B` is invariant for an `A`-representation
`ρ`, then `scharlauTransfer B f` is invariant for the scalar-restricted `R`-representation
`ρ.restrictScalars R`. -/
theorem IsInvariantForm.scharlauTransfer {ρ : _root_.Representation A G V} {B : BilinForm A V}
    (hB : IsInvariantForm ρ B) (f : A →ₗ[R] R) :
    IsInvariantForm (ρ.restrictScalars R) (scharlauTransfer B f) :=
  isInvariantForm_iff.mpr fun g x y ↦ by simp [hB.apply g x y]

/-- Scharlau transfer along `f : A →ₗ[R] R` as an `R`-linear map from the `G`-invariant `A`-bilinear
forms of `ρ` to the `G`-invariant `R`-bilinear forms of `ρ.restrictScalars R`. -/
def invariantFormsScharlauMap (ρ : _root_.Representation A G V) (f : A →ₗ[R] R) :
    invariantForms ρ →ₗ[R] invariantForms (ρ.restrictScalars R) where
  toFun B := ⟨scharlauTransfer (B : BilinForm A V) f,
    mem_invariantForms.mpr (IsInvariantForm.scharlauTransfer (mem_invariantForms.mp B.2) f)⟩
  map_add' B₁ B₂ := Subtype.ext <| by simp
  map_smul' r B := Subtype.ext <| by simp

/-- The underlying bilinear form of `invariantFormsScharlauMap ρ f B` is
`scharlauTransfer B f`. -/
@[simp, grind =]
theorem coe_invariantFormsScharlauMap_apply (ρ : _root_.Representation A G V) (f : A →ₗ[R] R)
    (B : invariantForms ρ) :
    ((invariantFormsScharlauMap ρ f B : invariantForms (ρ.restrictScalars R)) : BilinForm R V) =
      scharlauTransfer (B : BilinForm A V) f := by
  rfl

/-- Scharlau transfer along `f : A →ₗ[R] R` restricted to symmetric `G`-invariant forms. -/
def symmetricInvariantFormsScharlauMap (ρ : _root_.Representation A G V) (f : A →ₗ[R] R) :
    symmetricInvariantForms ρ →ₗ[R] symmetricInvariantForms (ρ.restrictScalars R) where
  toFun B := ⟨scharlauTransfer (B : BilinForm A V) f,
    mem_symmetricInvariantForms.mpr
      ⟨IsInvariantForm.scharlauTransfer (mem_symmetricInvariantForms.mp B.2).1 f,
        PaperLib.LinearMap.BilinForm.IsSymm.scharlauTransfer
          (mem_symmetricInvariantForms.mp B.2).2 f⟩⟩
  map_add' B₁ B₂ := Subtype.ext <| by simp
  map_smul' r B := Subtype.ext <| by simp

/-- The underlying bilinear form of `symmetricInvariantFormsScharlauMap ρ f B` is
`scharlauTransfer B f`. -/
@[simp, grind =]
theorem coe_symmetricInvariantFormsScharlauMap_apply (ρ : _root_.Representation A G V)
    (f : A →ₗ[R] R) (B : symmetricInvariantForms ρ) :
    ((symmetricInvariantFormsScharlauMap ρ f B :
      symmetricInvariantForms (ρ.restrictScalars R)) : BilinForm R V) =
        scharlauTransfer (B : BilinForm A V) f := by
  rfl

/-- Scharlau transfer along `f : A →ₗ[R] R` restricted to alternating `G`-invariant forms. -/
def alternatingInvariantFormsScharlauMap (ρ : _root_.Representation A G V) (f : A →ₗ[R] R) :
    alternatingInvariantForms ρ →ₗ[R] alternatingInvariantForms (ρ.restrictScalars R) where
  toFun B := ⟨scharlauTransfer (B : BilinForm A V) f,
    mem_alternatingInvariantForms.mpr
      ⟨IsInvariantForm.scharlauTransfer (mem_alternatingInvariantForms.mp B.2).1 f,
        PaperLib.LinearMap.BilinForm.IsAlt.scharlauTransfer
          (mem_alternatingInvariantForms.mp B.2).2 f⟩⟩
  map_add' B₁ B₂ := Subtype.ext <| by simp
  map_smul' r B := Subtype.ext <| by simp

/-- The underlying bilinear form of `alternatingInvariantFormsScharlauMap ρ f B` is
`scharlauTransfer B f`. -/
@[simp, grind =]
theorem coe_alternatingInvariantFormsScharlauMap_apply (ρ : _root_.Representation A G V)
    (f : A →ₗ[R] R) (B : alternatingInvariantForms ρ) :
    ((alternatingInvariantFormsScharlauMap ρ f B :
      alternatingInvariantForms (ρ.restrictScalars R)) : BilinForm R V) =
        scharlauTransfer (B : BilinForm A V) f := by
  rfl

end ScharlauInvariance

section LiftAndBaseChangeMaps

variable {R A G W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Monoid G] [AddCommMonoid W] [Module R W]

/-- **Invariance of a lifted bilinear map**: the `A`-bilinear extension
`LinearMap.BilinMap.liftBaseChange A C` on `A ⊗[R] W` is invariant for
`Representation.baseChange A σ` if and only if `C` is `G`-invariant on `W`. -/
theorem isInvariantForm_liftBaseChange_iff (σ : _root_.Representation R G W)
    (C : BilinMap R W A) :
    IsInvariantForm (_root_.Representation.baseChange A σ) (BilinMap.liftBaseChange A C) ↔
      ∀ (g : G) (x y : W), C (σ g x) (σ g y) = C x y := by
  rw [isInvariantForm_iff]
  refine ⟨fun h g x y ↦ ?_, fun h g u v ↦ ?_⟩
  · simpa using h g (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)
  · induction u using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, _root_.LinearMap.add_apply, hu₁, hu₂]
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
      | tmul b y => simp [h g x y]

private lemma baseChange_bilinForm_add (B₁ B₂ : BilinForm R W) :
    (B₁ + B₂).baseChange A = B₁.baseChange A + B₂.baseChange A := by
  ext w₁ w₂
  simp [add_smul]

private lemma baseChange_bilinForm_smul (r : R) (B : BilinForm R W) :
    (r • B).baseChange A = r • B.baseChange A := by
  ext w₁ w₂
  simp [mul_smul]

variable (A) in
/-- Scalar extension of `G`-invariant bilinear forms as an `R`-linear map from `invariantForms σ`
to `invariantForms (Representation.baseChange A σ)`. -/
def invariantFormsBaseChangeMap (σ : _root_.Representation R G W) :
    invariantForms σ →ₗ[R] invariantForms (_root_.Representation.baseChange A σ) where
  toFun B := ⟨(B : BilinForm R W).baseChange A,
    mem_invariantForms.mpr (mem_invariantForms.mp B.2).baseChange⟩
  map_add' B₁ B₂ := Subtype.ext <| by
    simp only [Submodule.coe_add]
    exact baseChange_bilinForm_add B₁.1 B₂.1
  map_smul' r B := Subtype.ext <| by
    simp only [SetLike.val_smul]
    exact baseChange_bilinForm_smul r B.1

/-- The underlying bilinear form of `invariantFormsBaseChangeMap A σ B` is `B.baseChange A`. -/
@[simp, grind =]
theorem coe_invariantFormsBaseChangeMap_apply (σ : _root_.Representation R G W)
    (B : invariantForms σ) :
    ((invariantFormsBaseChangeMap A σ B :
      invariantForms (_root_.Representation.baseChange A σ)) : BilinForm A (A ⊗[R] W)) =
        (B : BilinForm R W).baseChange A := by
  rfl

variable (A) in
/-- Scalar extension of symmetric `G`-invariant bilinear forms as an `R`-linear map. -/
def symmetricInvariantFormsBaseChangeMap (σ : _root_.Representation R G W) :
    symmetricInvariantForms σ →ₗ[R]
      symmetricInvariantForms (_root_.Representation.baseChange A σ) where
  toFun B := ⟨(B : BilinForm R W).baseChange A,
    mem_symmetricInvariantForms.mpr
      ⟨(mem_symmetricInvariantForms.mp B.2).1.baseChange,
        ((B : BilinForm R W).baseChange A).isSymm_iff.mpr
          (_root_.LinearMap.BilinForm.IsSymm.baseChange A
            (((B : BilinForm R W).isSymm_iff).mp (mem_symmetricInvariantForms.mp B.2).2))⟩⟩
  map_add' B₁ B₂ := Subtype.ext <| by
    simp only [Submodule.coe_add]
    exact baseChange_bilinForm_add B₁.1 B₂.1
  map_smul' r B := Subtype.ext <| by
    simp only [SetLike.val_smul]
    exact baseChange_bilinForm_smul r B.1

/-- The underlying bilinear form of `symmetricInvariantFormsBaseChangeMap A σ B` is
`B.baseChange A`. -/
@[simp, grind =]
theorem coe_symmetricInvariantFormsBaseChangeMap_apply (σ : _root_.Representation R G W)
    (B : symmetricInvariantForms σ) :
    ((symmetricInvariantFormsBaseChangeMap A σ B :
      symmetricInvariantForms (_root_.Representation.baseChange A σ)) : BilinForm A (A ⊗[R] W)) =
        (B : BilinForm R W).baseChange A := by
  rfl

end LiftAndBaseChangeMaps

section AlternatingBaseChangeMap

variable {R A G W : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Monoid G] [AddCommGroup W] [Module R W]

private lemma isAlt_baseChange_bilinForm {B : BilinForm R W} (hB : B.IsAlt) :
    (B.baseChange A).IsAlt :=
  PaperLib.LinearMap.IsSymm.tmul_isAlt ⟨mul_comm⟩ hB

variable (A) in
/-- Scalar extension of alternating `G`-invariant bilinear forms over commutative rings as an
`R`-linear map. -/
def alternatingInvariantFormsBaseChangeMap (σ : _root_.Representation R G W) :
    alternatingInvariantForms σ →ₗ[R]
      alternatingInvariantForms (_root_.Representation.baseChange A σ) where
  toFun B := ⟨(B : BilinForm R W).baseChange A,
    mem_alternatingInvariantForms.mpr
      ⟨(mem_alternatingInvariantForms.mp B.2).1.baseChange,
        isAlt_baseChange_bilinForm (mem_alternatingInvariantForms.mp B.2).2⟩⟩
  map_add' B₁ B₂ := Subtype.ext <| by
    simp only [Submodule.coe_add]
    exact baseChange_bilinForm_add B₁.1 B₂.1
  map_smul' r B := Subtype.ext <| by
    simp only [SetLike.val_smul]
    exact baseChange_bilinForm_smul r B.1

/-- The underlying bilinear form of `alternatingInvariantFormsBaseChangeMap A σ B` is
`B.baseChange A`. -/
@[simp, grind =]
theorem coe_alternatingInvariantFormsBaseChangeMap_apply (σ : _root_.Representation R G W)
    (B : alternatingInvariantForms σ) :
    ((alternatingInvariantFormsBaseChangeMap A σ B :
      alternatingInvariantForms (_root_.Representation.baseChange A σ)) : BilinForm A (A ⊗[R] W)) =
        (B : BilinForm R W).baseChange A := by
  rfl

end AlternatingBaseChangeMap

section FaithfulDescent

variable {R A G W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [FaithfulSMul R A]
  [Monoid G] [AddCommMonoid W] [Module R W]

/-- **Faithful scalar descent of invariance**: along an `R`-faithful commutative algebra `A`, the
base-changed form `B.baseChange A` is invariant for `Representation.baseChange A σ` if and only if
`B` is invariant for `σ`. -/
@[simp]
theorem isInvariantForm_baseChange_iff {σ : _root_.Representation R G W} {B : BilinForm R W} :
    IsInvariantForm (_root_.Representation.baseChange A σ) (B.baseChange A) ↔
      IsInvariantForm σ B := by
  refine ⟨fun h ↦ isInvariantForm_iff.mpr fun g x y ↦ ?_, IsInvariantForm.baseChange⟩
  apply FaithfulSMul.algebraMap_injective R A
  have hxy := h.apply g (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)
  simpa [← Algebra.algebraMap_eq_smul_one] using hxy

variable (A) in
/-- Along an `R`-faithful algebra `A`, scalar extension of invariant bilinear forms is injective. -/
theorem invariantFormsBaseChangeMap_injective (σ : _root_.Representation R G W) :
    Function.Injective (invariantFormsBaseChangeMap A σ) := by
  intro B₁ B₂ h
  ext x y
  apply FaithfulSMul.algebraMap_injective R A
  have hxy := congr($(congrArg Subtype.val h) (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y))
  simpa [← Algebra.algebraMap_eq_smul_one] using hxy

variable (A) in
/-- Along an `R`-faithful algebra `A`, scalar extension of symmetric invariant bilinear forms is
injective. -/
theorem symmetricInvariantFormsBaseChangeMap_injective (σ : _root_.Representation R G W) :
    Function.Injective (symmetricInvariantFormsBaseChangeMap A σ) := by
  intro B₁ B₂ h
  ext x y
  apply FaithfulSMul.algebraMap_injective R A
  have hxy := congr($(congrArg Subtype.val h) (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y))
  simpa [← Algebra.algebraMap_eq_smul_one] using hxy

end FaithfulDescent

section FaithfulDescentRing

variable {R A G W : Type*} [CommRing R] [CommRing A] [Algebra R A] [FaithfulSMul R A]
  [Monoid G] [AddCommGroup W] [Module R W]

variable (A) in
/-- Along an `R`-faithful commutative ring `A`, scalar extension of alternating invariant bilinear
forms is injective. -/
theorem alternatingInvariantFormsBaseChangeMap_injective (σ : _root_.Representation R G W) :
    Function.Injective (alternatingInvariantFormsBaseChangeMap A σ) := by
  intro B₁ B₂ h
  ext x y
  apply FaithfulSMul.algebraMap_injective R A
  have hxy := congr($(congrArg Subtype.val h) (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y))
  simpa [← Algebra.algebraMap_eq_smul_one] using hxy

end FaithfulDescentRing

/-! ### Equivariant dual base change, flat base change of invariant forms, and rank invariance -/

section DualBaseChange

variable {K G W : Type*} [CommSemiring K] [Group G] [AddCommMonoid W] [Module K W]
  [Module.Finite K W] [Module.Projective K W]

/-- **Scalar extension commutes with the contragredient of a finite projective representation**:
`TauCeti.Module.Dual.baseChangeEvaluationEquiv` intertwines the base change of `σ.dual` with the
dual of `Representation.baseChange L σ`. -/
noncomputable def baseChangeDualEquiv (L : Type*) [CommSemiring L] [Algebra K L]
    (σ : _root_.Representation K G W) :
    (_root_.Representation.baseChange L σ.dual).Equiv
      (_root_.Representation.baseChange L σ).dual :=
  _root_.Representation.Equiv.mk
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := K) (A := L) (M := W))
    fun g ↦ by
      ext φ w
      simp [Module.Dual.transpose_apply, TauCeti.Module.Dual.baseChangeEvaluation_tmul]

/-- The underlying `L`-linear isomorphism of `PaperLib.Representation.baseChangeDualEquiv` is
`TauCeti.Module.Dual.baseChangeEvaluationEquiv`. -/
theorem toLinearEquiv_baseChangeDualEquiv (L : Type*) [CommSemiring L] [Algebra K L]
    (σ : _root_.Representation K G W) :
    (baseChangeDualEquiv L σ).toLinearEquiv =
      TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := K) (A := L) (M := W) := by
  rfl

/-- Evaluation formula for `PaperLib.Representation.baseChangeDualEquiv` on pure tensors. -/
@[simp, grind =]
theorem baseChangeDualEquiv_tmul {L : Type*} [CommSemiring L] [Algebra K L]
    (σ : _root_.Representation K G W) (a b : L) (φ : Module.Dual K W) (w : W) :
    baseChangeDualEquiv L σ (a ⊗ₜ[K] φ) (b ⊗ₜ[K] w) = a * b * algebraMap K L (φ w) := by
  simp [baseChangeDualEquiv]

/-- Evaluating `PaperLib.Representation.baseChangeDualEquiv` at `1 ⊗ₜ φ` recovers
`Module.Dual.baseChange`. -/
theorem baseChangeDualEquiv_one_tmul {L : Type*} [CommSemiring L] [Algebra K L]
    (σ : _root_.Representation K G W) (φ : Module.Dual K W) :
    baseChangeDualEquiv L σ (1 ⊗ₜ[K] φ) = Module.Dual.baseChange L φ := by
  simp [baseChangeDualEquiv, TauCeti.Module.Dual.baseChangeEvaluation_one_tmul]

/-- The inverse of `PaperLib.Representation.baseChangeDualEquiv` sends `Module.Dual.baseChange L φ`
to `1 ⊗ₜ φ`. -/
@[simp]
theorem baseChangeDualEquiv_symm_baseChange {L : Type*} [CommSemiring L] [Algebra K L]
    (σ : _root_.Representation K G W) (φ : Module.Dual K W) :
    (baseChangeDualEquiv L σ).symm (Module.Dual.baseChange L φ) = 1 ⊗ₜ[K] φ := by
  rw [← baseChangeDualEquiv_one_tmul σ φ, _root_.Representation.Equiv.symm_apply_apply]

end DualBaseChange

private def intertwiningMapCongrRight {A G V U₁ U₂ : Type*} [CommSemiring A] [Monoid G]
    [AddCommMonoid V] [Module A V] [AddCommMonoid U₁] [Module A U₁]
    [AddCommMonoid U₂] [Module A U₂]
    (ρ : _root_.Representation A G V) {τ₁ : _root_.Representation A G U₁}
    {τ₂ : _root_.Representation A G U₂} (φ : τ₁.Equiv τ₂) :
    _root_.Representation.IntertwiningMap ρ τ₁ ≃ₗ[A]
      _root_.Representation.IntertwiningMap ρ τ₂ where
  toFun f := φ.toIntertwiningMap.comp f
  invFun h := φ.symm.toIntertwiningMap.comp h
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

section FlatBaseChange

variable {K G W : Type*} [CommRing K] [Group G] [Finite G]
  [AddCommGroup W] [Module K W] [Module.Free K W] [Module.Finite K W]

/-- **Flat base change commutes with `G`-invariant bilinear forms**: for a flat commutative
`K`-algebra `L`, a finite group `G`, and a finite free `K`-module `W`, scalar extension induces a
canonical `L`-linear isomorphism from `L ⊗[K] invariantForms σ` onto
`invariantForms (Representation.baseChange L σ)`. -/
noncomputable def invariantFormsBaseChangeEquiv (L : Type*) [CommRing L] [Algebra K L]
    [Module.Flat K L] (σ : _root_.Representation K G W) :
    L ⊗[K] invariantForms σ ≃ₗ[L] invariantForms (_root_.Representation.baseChange L σ) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L)
      (invariantFormsEquivIntertwiningMapDual σ)).trans <|
    (σ.intertwiningMapBaseChangeEquiv σ.dual).trans <|
      (intertwiningMapCongrRight (_root_.Representation.baseChange L σ)
          (baseChangeDualEquiv L σ)).trans
        (invariantFormsEquivIntertwiningMapDual (_root_.Representation.baseChange L σ)).symm

/-- On a pure tensor `a ⊗ₜ B`, `invariantFormsBaseChangeEquiv L σ` produces `a • B.baseChange L`. -/
@[simp]
theorem coe_invariantFormsBaseChangeEquiv_tmul {L : Type*} [CommRing L] [Algebra K L]
    [Module.Flat K L] (σ : _root_.Representation K G W) (a : L) (B : invariantForms σ) :
    ((invariantFormsBaseChangeEquiv L σ (a ⊗ₜ[K] B) :
      invariantForms (_root_.Representation.baseChange L σ)) : BilinForm L (L ⊗[K] W)) =
        a • (B : BilinForm K W).baseChange L := by
  ext w₁ w₂
  simp [invariantFormsBaseChangeEquiv, intertwiningMapCongrRight, Algebra.smul_def, mul_comm]

/-- The inverse of `invariantFormsBaseChangeEquiv L σ` sends `invariantFormsBaseChangeMap L σ B`
to `1 ⊗ₜ B`. -/
@[simp]
theorem invariantFormsBaseChangeEquiv_symm_baseChange {L : Type*} [CommRing L] [Algebra K L]
    [Module.Flat K L] (σ : _root_.Representation K G W) (B : invariantForms σ) :
    (invariantFormsBaseChangeEquiv L σ).symm (invariantFormsBaseChangeMap L σ B) = 1 ⊗ₜ[K] B := by
  rw [LinearEquiv.symm_apply_eq]
  ext x y
  simp

end FlatBaseChange

section FieldExtensionRank

variable {K G W : Type*} [Field K] [Group G] [Finite G]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Over a field `K`, for any finite group `G`, finite-dimensional `W`, and commutative `K`-algebra
`L`, the `L`-module `invariantForms (Representation.baseChange L σ)` is free. -/
scoped instance instModuleFreeInvariantFormsBaseChange (L : Type*) [CommRing L] [Algebra K L]
    (σ : _root_.Representation K G W) :
    Module.Free L (invariantForms (_root_.Representation.baseChange L σ)) :=
  Module.Free.of_equiv (invariantFormsBaseChangeEquiv L σ)

/-- Over a field `K`, for any finite group `G`, finite-dimensional `W`, and commutative `K`-algebra
`L`, the `L`-module `invariantForms (Representation.baseChange L σ)` is finitely generated. -/
scoped instance instModuleFiniteInvariantFormsBaseChange (L : Type*) [CommRing L] [Algebra K L]
    (σ : _root_.Representation K G W) :
    Module.Finite L (invariantForms (_root_.Representation.baseChange L σ)) :=
  have : FiniteDimensional K (invariantForms σ) :=
    FiniteDimensional.of_injective (invariantFormsEquivIntertwiningMapDual σ).toLinearMap
      (invariantFormsEquivIntertwiningMapDual σ).injective
  Module.Finite.equiv (invariantFormsBaseChangeEquiv L σ)

/-- **Rank invariance of `G`-invariant bilinear forms under scalar extension**: for a
finite-dimensional representation `σ` of a finite group `G` over a field `K` and any nontrivial
commutative `K`-algebra `L`, the `L`-rank of `invariantForms (Representation.baseChange L σ)` equals
the `K`-dimension of `invariantForms σ`. -/
theorem finrank_invariantForms_baseChange (L : Type*) [CommRing L] [Nontrivial L] [Algebra K L]
    (σ : _root_.Representation K G W) :
    Module.finrank L (invariantForms (_root_.Representation.baseChange L σ)) =
      Module.finrank K (invariantForms σ) := by
  rw [(invariantFormsEquivIntertwiningMapDual (_root_.Representation.baseChange L σ)).finrank_eq,
    ← (intertwiningMapCongrRight (_root_.Representation.baseChange L σ)
        (baseChangeDualEquiv L σ)).finrank_eq,
    σ.finrank_intertwiningMap_baseChange σ.dual,
    (invariantFormsEquivIntertwiningMapDual σ).finrank_eq]

end FieldExtensionRank

/-! ### Tensor products of invariant bilinear forms -/

section TensorProductInvariance

variable {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- **The tensor product of invariant bilinear forms is invariant** for the tensor-product
representation `ρ₁.tprod ρ₂`. -/
theorem IsInvariantForm.tmul {ρ₁ : _root_.Representation k G V₁}
    {ρ₂ : _root_.Representation k G V₂} {B₁ : BilinForm k V₁} {B₂ : BilinForm k V₂}
    (hB₁ : IsInvariantForm ρ₁ B₁) (hB₂ : IsInvariantForm ρ₂ B₂) :
    IsInvariantForm (ρ₁.tprod ρ₂) (B₁.tmul B₂) := by
  refine isInvariantForm_iff.mpr fun g x y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, _root_.LinearMap.add_apply, hx₁, hx₂]
  | tmul v₁ v₂ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | tmul w₁ w₂ =>
      simp only [_root_.Representation.tprod_apply, TensorProduct.map_tmul,
        _root_.LinearMap.BilinForm.tmul, _root_.LinearMap.BilinForm.tensorDistrib_tmul,
        hB₁.apply g v₁ w₁, hB₂.apply g v₂ w₂]

/-- The `k`-bilinear map taking a pair of `G`-invariant bilinear forms on `ρ₁` and `ρ₂` to their
tensor product on `ρ₁.tprod ρ₂`. -/
noncomputable def invariantFormsTmul (ρ₁ : _root_.Representation k G V₁)
    (ρ₂ : _root_.Representation k G V₂) :
    invariantForms ρ₁ →ₗ[k] invariantForms ρ₂ →ₗ[k] invariantForms (ρ₁.tprod ρ₂) :=
  _root_.LinearMap.mk₂ k
    (fun B₁ B₂ ↦ ⟨(B₁ : BilinForm k V₁).tmul (B₂ : BilinForm k V₂),
      mem_invariantForms.mpr
        (IsInvariantForm.tmul (mem_invariantForms.mp B₁.2) (mem_invariantForms.mp B₂.2))⟩)
    (fun B₁ B₁' B₂ ↦ Subtype.ext <| by
      dsimp only
      rw [Submodule.coe_add, Submodule.coe_add, _root_.LinearMap.BilinForm.tmul,
        TensorProduct.add_tmul, map_add])
    (fun c B₁ B₂ ↦ Subtype.ext <| by
      ext x₁ y₁ x₂ y₂
      simp [_root_.LinearMap.BilinForm.tmul, mul_left_comm])
    (fun B₁ B₂ B₂' ↦ Subtype.ext <| by
      dsimp only
      rw [Submodule.coe_add, Submodule.coe_add, _root_.LinearMap.BilinForm.tmul,
        TensorProduct.tmul_add, map_add])
    (fun c B₁ B₂ ↦ Subtype.ext <| by
      ext x₁ y₁ x₂ y₂
      simp [_root_.LinearMap.BilinForm.tmul])

/-- The underlying bilinear form of `invariantFormsTmul ρ₁ ρ₂ B₁ B₂` is the tensor product
`B₁.tmul B₂`. -/
@[simp, grind =]
theorem coe_invariantFormsTmul_apply (ρ₁ : _root_.Representation k G V₁)
    (ρ₂ : _root_.Representation k G V₂) (B₁ : invariantForms ρ₁) (B₂ : invariantForms ρ₂) :
    ((invariantFormsTmul ρ₁ ρ₂ B₁ B₂ : invariantForms (ρ₁.tprod ρ₂)) :
      BilinForm k (V₁ ⊗[k] V₂)) = (B₁ : BilinForm k V₁).tmul (B₂ : BilinForm k V₂) := by
  rfl

end TensorProductInvariance

end PaperLib.Representation
