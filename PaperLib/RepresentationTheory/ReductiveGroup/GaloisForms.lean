module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Splitting
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.Bialgebra.TensorProduct
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Galois Forms of Hopf Algebras, Speiser Descent, and Anisotropic Group Schemes

Develops two foundational layers of the arithmetic theory of affine and reductive group schemes
over fields under standard Lean axioms:

1. **Twisted `L/k`-forms of bialgebras/Hopf algebras and Speiser Galois descent**:
   `HopfAlgebra.IsGaloisForm`, pointed isomorphism classes `HopfAlgebra.GaloisFormClass`, and the
   pointed bijection `HopfAlgebra.galoisFormClassEquivNonabelianH1` with
   `TauCeti.NonabelianH1 (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))` for finite Galois `L/k`.
2. **Anisotropic affine group schemes and cocharacter bridges**:
   `HopfAlgebra.IsAnisotropicGroup` (`Subsingleton (H →ₐc[R] LaurentPolynomial R)`), invariance
   under bialgebra equivalence, diagonalizable character-lattice criterion, split `𝔾_m` negative
   witness, finite constant-group anisotropy, and the norm-one real circle torus `U(1)_ℝ` as a
   nontrivial anisotropic `ℂ/ℝ`-Galois form of `𝔾_{m,ℝ}`.
-/

public section

open scoped TensorProduct

/-! ### 1. Twisted `L/k`-Forms of Bialgebras/Hopf Algebras and Speiser Galois Descent -/

namespace HopfAlgebra

section GaloisFormBasic

/-- `H` is an `L/k`-Galois form of a reference `k`-bialgebra `H₀` when scalar extension along
`k → L` renders `L ⊗[k] H` isomorphic to `L ⊗[k] H₀` as `L`-bialgebras. -/
def IsGaloisForm (k L H₀ H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] [CommSemiring H] [Bialgebra k H] : Prop :=
  Nonempty ((L ⊗[k] H) ≃ₐc[L] (L ⊗[k] H₀))

theorem isGaloisForm_def (k L H₀ H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] [CommSemiring H] [Bialgebra k H] :
    IsGaloisForm k L H₀ H ↔ Nonempty ((L ⊗[k] H) ≃ₐc[L] (L ⊗[k] H₀)) := Iff.rfl

@[simp, grind =]
theorem isGaloisForm_iff (k L H₀ H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] [CommSemiring H] [Bialgebra k H] :
    IsGaloisForm k L H₀ H ↔ Nonempty ((L ⊗[k] H) ≃ₐc[L] (L ⊗[k] H₀)) := Iff.rfl

/-- Every `k`-bialgebra `H₀` is an `L/k`-form of itself. -/
theorem IsGaloisForm.refl (k L H₀ : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] : IsGaloisForm k L H₀ H₀ :=
  ⟨BialgEquiv.refl L (L ⊗[k] H₀)⟩

/-- Symmetry of the `L/k`-form relation between `k`-bialgebras. -/
theorem IsGaloisForm.symm {k L H₀ H : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] [CommSemiring H] [Bialgebra k H]
    (h : IsGaloisForm k L H₀ H) : IsGaloisForm k L H H₀ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of the `L/k`-form relation across `k`-bialgebras. -/
theorem IsGaloisForm.trans {k L H₀ H₁ H₂ : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] [CommSemiring H₁] [Bialgebra k H₁]
    [CommSemiring H₂] [Bialgebra k H₂]
    (h₁ : IsGaloisForm k L H₀ H₁) (h₂ : IsGaloisForm k L H₁ H₂) : IsGaloisForm k L H₀ H₂ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₂.trans e₁⟩

/-- Base change of a `k`-bialgebra equivalence `H₁ ≃ₐc[k] H₂` along `k → L`. -/
noncomputable def baseChangeBialgEquiv {k : Type*} (L : Type*) {H₁ H₂ : Type*}
    [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₁] [Bialgebra k H₁] [CommSemiring H₂] [Bialgebra k H₂]
    (e : H₁ ≃ₐc[k] H₂) : (L ⊗[k] H₁) ≃ₐc[L] (L ⊗[k] H₂) :=
  BialgEquiv.ofAlgEquiv (Algebra.TensorProduct.congr AlgEquiv.refl e.toAlgEquiv)
    (by apply Algebra.TensorProduct.ext'; intro l h; simp)
    (by
      apply Algebra.TensorProduct.ext'
      intro l h
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.congr_apply,
        AlgEquiv.refl_toAlgHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.comulAlgHom_baseChange]
      have hc : Coalgebra.comul (R := k) (e h) =
          Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
            (Coalgebra.comul (R := k) h) :=
        (CoalgHomClass.map_comp_comul_apply e h).symm
      rw [Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply,
        show e.toAlgEquiv h = e h from rfl, hc]
      generalize Coalgebra.comul (R := k) h = t
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy])

@[simp, grind =]
theorem baseChangeBialgEquiv_tmul {k : Type*} (L : Type*) {H₁ H₂ : Type*}
    [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₁] [Bialgebra k H₁] [CommSemiring H₂] [Bialgebra k H₂]
    (e : H₁ ≃ₐc[k] H₂) (l : L) (h : H₁) :
    baseChangeBialgEquiv L e (l ⊗ₜ[k] h) = l ⊗ₜ[k] e h := by rfl

/-- Any `k`-bialgebra isomorphic to an `L/k`-form of `H₀` is itself an `L/k`-form of `H₀`. -/
theorem IsGaloisForm.of_bialgEquiv {k L H₀ H₁ H₂ : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [CommSemiring H₀] [Bialgebra k H₀] [CommSemiring H₁] [Bialgebra k H₁]
    [CommSemiring H₂] [Bialgebra k H₂] (h : IsGaloisForm k L H₀ H₁) (e : H₁ ≃ₐc[k] H₂) :
    IsGaloisForm k L H₀ H₂ :=
  let ⟨φ⟩ := h; ⟨(baseChangeBialgEquiv L e.symm).trans φ⟩

end GaloisFormBasic

section GaloisFormClassSection

universe u

/-- Bundled `L/k`-Galois form of a commutative Hopf `k`-algebra `H₀` in universe `u`. -/
structure GaloisForm (k L H₀ : Type u) [CommRing k] [CommRing L] [Algebra k L]
    [CommRing H₀] [HopfAlgebra k H₀] : Type (u + 1) where
  /-- Underlying commutative `k`-Hopf algebra carrier. -/
  carrier : Type u
  /-- Commutative ring structure on `carrier`. -/
  [commRing : CommRing carrier]
  /-- `k`-Hopf algebra structure on `carrier`. -/
  [hopfAlgebra : HopfAlgebra k carrier]
  /-- Existence of an `L`-bialgebra isomorphism `(L ⊗[k] carrier) ≃ₐc[L] (L ⊗[k] H₀)`. -/
  isGaloisForm : IsGaloisForm k L H₀ carrier

attribute [instance] GaloisForm.commRing GaloisForm.hopfAlgebra

namespace GaloisForm

variable (k L H₀ : Type u) [CommRing k] [CommRing L] [Algebra k L]
  [CommRing H₀] [HopfAlgebra k H₀]

/-- The trivial (split) `L/k`-Galois form `H₀` itself. -/
def trivial : GaloisForm k L H₀ where
  carrier := H₀
  isGaloisForm := IsGaloisForm.refl k L H₀

/-- `k`-bialgebra isomorphism setoid on `GaloisForm k L H₀`. -/
def setoid : Setoid (GaloisForm k L H₀) where
  r F₁ F₂ := Nonempty (F₁.carrier ≃ₐc[k] F₂.carrier)
  iseqv := ⟨fun F ↦ ⟨BialgEquiv.refl k F.carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

end GaloisForm

/-- Pointed set of `k`-bialgebra isomorphism classes of `L/k`-Galois forms of `H₀`. -/
def GaloisFormClass (k L H₀ : Type u) [CommRing k] [CommRing L] [Algebra k L]
    [CommRing H₀] [HopfAlgebra k H₀] : Type (u + 1) :=
  Quotient (GaloisForm.setoid k L H₀)

namespace GaloisFormClass

variable {k L H₀ : Type u} [CommRing k] [CommRing L] [Algebra k L]
  [CommRing H₀] [HopfAlgebra k H₀]

/-- Quotient constructor sending a bundled `GaloisForm` to its isomorphism class. -/
def mk (F : GaloisForm k L H₀) : GaloisFormClass k L H₀ :=
  Quotient.mk (GaloisForm.setoid k L H₀) F

@[simp, grind =]
theorem mk_eq_mk_iff {F₁ F₂ : GaloisForm k L H₀} :
    mk F₁ = mk F₂ ↔ Nonempty (F₁.carrier ≃ₐc[k] F₂.carrier) := Quotient.eq

/-- Every class in `GaloisFormClass k L H₀` has a bundled representative. -/
theorem exists_rep (x : GaloisFormClass k L H₀) : ∃ F : GaloisForm k L H₀, mk F = x :=
  Quotient.exists_rep x

/-- Distinguished basepoint `1` given by the split form `H₀`. -/
instance instOne : One (GaloisFormClass k L H₀) where
  one := mk (GaloisForm.trivial k L H₀)

theorem one_def : (1 : GaloisFormClass k L H₀) = mk (GaloisForm.trivial k L H₀) := rfl

@[simp, grind =]
theorem mk_eq_one_iff {F : GaloisForm k L H₀} :
    mk F = 1 ↔ Nonempty (F.carrier ≃ₐc[k] H₀) := Quotient.eq

end GaloisFormClass

end GaloisFormClassSection

section SpeiserDescent

universe u

/-- Group structure on `R`-bialgebra automorphisms `A ≃ₐc[R] A` via composition
`(f * g) x = f (g x)`. -/
scoped instance instGroupBialgAut {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] : Group (A ≃ₐc[R] A) where
  mul f g := g.trans f
  one := BialgEquiv.refl R A
  inv f := f.symm
  mul_assoc _ _ _ := BialgEquiv.ext fun _ ↦ rfl
  one_mul _ := BialgEquiv.ext fun _ ↦ rfl
  mul_one _ := BialgEquiv.ext fun _ ↦ rfl
  inv_mul_cancel f := BialgEquiv.ext f.symm_apply_apply

/-- Discrete topology on `A ≃ₐc[R] A` for continuous Galois cohomology. -/
scoped instance instTopologicalSpaceBialgAut {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [CoalgebraStruct R A] : TopologicalSpace (A ≃ₐc[R] A) := ⊥

/-- `A ≃ₐc[R] A` carries the discrete topology. -/
scoped instance instDiscreteTopologyBialgAut {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [CoalgebraStruct R A] : DiscreteTopology (A ≃ₐc[R] A) := ⟨rfl⟩

@[simp]
theorem bialgAut_mul_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (f g : A ≃ₐc[R] A) (x : A) : (f * g) x = f (g x) := rfl

@[simp]
theorem bialgAut_one_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (x : A) : (1 : A ≃ₐc[R] A) x = x := rfl

@[simp]
theorem bialgAut_inv_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (f : A ≃ₐc[R] A) (x : A) : f⁻¹ x = f.symm x := rfl

/-- Scalar `k`-algebra automorphism `σ ⊗ id_M` on `L ⊗[k] M` attached to `σ : L ≃ₐ[k] L`. -/
noncomputable def scalarGalHom {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (σ : L ≃ₐ[k] L) : L ⊗[k] M →ₐ[k] L ⊗[k] M :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k M)

@[simp, grind =]
theorem scalarGalHom_tmul {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (σ : L ≃ₐ[k] L) (a : L) (m : M) :
    scalarGalHom σ (a ⊗ₜ[k] m) = σ a ⊗ₜ[k] m := by
  rfl

@[simp]
theorem scalarGalHom_one {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (z : L ⊗[k] M) :
    scalarGalHom (1 : L ≃ₐ[k] L) z = z := by
  change Algebra.TensorProduct.map (AlgHom.id k L) (AlgHom.id k M) z = z
  rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]

theorem scalarGalHom_mul {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (σ τ : L ≃ₐ[k] L) (z : L ⊗[k] M) :
    scalarGalHom (σ * τ) z = scalarGalHom σ (scalarGalHom τ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp [map_add, hx, hy]

@[simp]
theorem scalarGalHom_inv_self {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (σ : L ≃ₐ[k] L) (z : L ⊗[k] M) :
    scalarGalHom σ⁻¹ (scalarGalHom σ z) = z := by
  rw [← scalarGalHom_mul, inv_mul_cancel, scalarGalHom_one]

@[simp]
theorem scalarGalHom_self_inv {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (σ : L ≃ₐ[k] L) (z : L ⊗[k] M) :
    scalarGalHom σ (scalarGalHom σ⁻¹ z) = z := by
  rw [← scalarGalHom_mul, mul_inv_cancel, scalarGalHom_one]

private lemma scalarGalHom_smul {k L M : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [Semiring M] [Algebra k M] (σ : L ≃ₐ[k] L) (a : L) (z : L ⊗[k] M) :
    scalarGalHom σ (a • z) = σ a • scalarGalHom σ z := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    change σ (a * b) ⊗ₜ[k] m = σ a • (σ b ⊗ₜ[k] m)
    rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

private lemma counit_scalarGalHom {k L H : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [CommSemiring H] [Bialgebra k H] (σ : L ≃ₐ[k] L) (z : L ⊗[k] H) :
    Coalgebra.counit (R := L) (scalarGalHom σ z) = σ (Coalgebra.counit (R := L) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a h => simp [Algebra.smul_def]
  | add x y hx hy => simp [map_add, hx, hy]

private noncomputable def scalarGalTensorHom {k L H₁ H₂ : Type*} [CommSemiring k]
    [CommSemiring L] [Algebra k L] [CommSemiring H₁] [Algebra k H₁] [CommSemiring H₂]
    [Algebra k H₂] (σ : L ≃ₐ[k] L) :
    ((L ⊗[k] H₁) ⊗[L] (L ⊗[k] H₂)) →ₐ[k] ((L ⊗[k] H₁) ⊗[L] (L ⊗[k] H₂)) :=
  let e := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H₁ H₂
  (e.toAlgHom.restrictScalars k).comp
    ((scalarGalHom (M := H₁ ⊗[k] H₂) σ).comp (e.symm.toAlgHom.restrictScalars k))

private lemma scalarGalTensorHom_tmul {k L H₁ H₂ : Type*} [CommSemiring k]
    [CommSemiring L] [Algebra k L] [CommSemiring H₁] [Algebra k H₁] [CommSemiring H₂]
    [Algebra k H₂] (σ : L ≃ₐ[k] L) (w₁ : L ⊗[k] H₁) (w₂ : L ⊗[k] H₂) :
    scalarGalTensorHom σ (w₁ ⊗ₜ[L] w₂) = scalarGalHom σ w₁ ⊗ₜ[L] scalarGalHom σ w₂ := by
  induction w₁ using TensorProduct.inductionOn with
  | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a₁ h₁ =>
    induction w₂ using TensorProduct.inductionOn with
    | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a₂ h₂ =>
      change TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H₁ H₂
        (scalarGalHom σ ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H₁ H₂).symm
          ((a₁ ⊗ₜ[k] h₁) ⊗ₜ[L] (a₂ ⊗ₜ[k] h₂)))) = _
      rw [TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul, scalarGalHom_tmul,
        map_mul, TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul]
      have hsmul : ((σ a₁ * σ a₂) ⊗ₜ[k] h₁) = σ a₂ • (σ a₁ ⊗ₜ[k] h₁) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
      rw [hsmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl

private lemma baseChangeTensorAlgEquiv_scalarGalHom {k L H₁ H₂ : Type*} [CommSemiring k]
    [CommSemiring L] [Algebra k L] [CommSemiring H₁] [Algebra k H₁] [CommSemiring H₂]
    [Algebra k H₂] (σ : L ≃ₐ[k] L) (w : L ⊗[k] (H₁ ⊗[k] H₂)) :
    TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H₁ H₂ (scalarGalHom σ w) =
      scalarGalTensorHom σ
        (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L H₁ H₂ w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul h₁ h₂ =>
      rw [scalarGalHom_tmul, TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul,
        TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul, scalarGalTensorHom_tmul,
        scalarGalHom_tmul, scalarGalHom_tmul, map_one]

private lemma comul_scalarGalHom {k L H : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [CommSemiring H] [Bialgebra k H] (σ : L ≃ₐ[k] L) (w : L ⊗[k] H) :
    Bialgebra.comulAlgHom L (L ⊗[k] H) (scalarGalHom σ w) =
      scalarGalTensorHom σ (Bialgebra.comulAlgHom L (L ⊗[k] H) w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a h =>
    simp only [scalarGalHom_tmul, TensorProduct.comulAlgHom_baseChange,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    generalize Bialgebra.comulAlgHom k H h = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y => simp [scalarGalTensorHom_tmul]

private noncomputable def galConjAlgHom {k L M₁ M₂ : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [CommSemiring M₁] [Algebra k M₁] [CommSemiring M₂] [Algebra k M₂]
    (τ : L ≃ₐ[k] L) (g : L ⊗[k] M₁ →ₐ[L] L ⊗[k] M₂) : L ⊗[k] M₁ →ₐ[L] L ⊗[k] M₂ where
  toRingHom := ((scalarGalHom τ).comp ((g.restrictScalars k).comp (scalarGalHom τ⁻¹))).toRingHom
  commutes' a := by
    change scalarGalHom τ (g (scalarGalHom τ⁻¹ (algebraMap L (L ⊗[k] M₁) a))) =
      algebraMap L (L ⊗[k] M₂) a
    have h1 : scalarGalHom (M := M₁) τ⁻¹ (algebraMap L (L ⊗[k] M₁) a) =
        algebraMap L (L ⊗[k] M₁) (τ⁻¹ a) := by
      change scalarGalHom τ⁻¹ (a ⊗ₜ[k] 1) = τ⁻¹ a ⊗ₜ[k] 1
      exact scalarGalHom_tmul τ⁻¹ a 1
    rw [h1, g.commutes]
    change scalarGalHom τ (τ⁻¹ a ⊗ₜ[k] 1) = a ⊗ₜ[k] 1
    rw [scalarGalHom_tmul, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- Semilinear Galois conjugation of an `L`-bialgebra morphism `(L ⊗[k] H₁) →ₐc[L] (L ⊗[k] H₂)`
by `σ : L ≃ₐ[k] L`, sending `f` to `scalarGalHom σ ∘ f ∘ scalarGalHom σ⁻¹`. -/
noncomputable def galConjBialgEquiv {k L H₁ H₂ : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [CommSemiring H₁] [Bialgebra k H₁] [CommSemiring H₂] [Bialgebra k H₂]
    (σ : L ≃ₐ[k] L) (f : (L ⊗[k] H₁) ≃ₐc[L] (L ⊗[k] H₂)) :
    (L ⊗[k] H₁) ≃ₐc[L] (L ⊗[k] H₂) :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom
      (galConjAlgHom σ f.toAlgEquiv.toAlgHom)
      (galConjAlgHom σ f.symm.toAlgEquiv.toAlgHom)
      (AlgHom.ext fun z ↦ by
        change scalarGalHom σ (f.toAlgEquiv (scalarGalHom σ⁻¹
          (scalarGalHom σ (f.symm.toAlgEquiv (scalarGalHom σ⁻¹ z))))) = z
        simp)
      (AlgHom.ext fun z ↦ by
        change scalarGalHom σ (f.symm.toAlgEquiv (scalarGalHom σ⁻¹
          (scalarGalHom σ (f.toAlgEquiv (scalarGalHom σ⁻¹ z))))) = z
        simp))
    (by
      apply AlgHom.ext; intro z
      change Coalgebra.counit (R := L) (scalarGalHom σ (f (scalarGalHom σ⁻¹ z))) =
        Coalgebra.counit (R := L) z
      rw [counit_scalarGalHom, CoalgHomClass.counit_comp_apply, counit_scalarGalHom,
        ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
    (by
      apply AlgHom.ext; intro z
      change Algebra.TensorProduct.map (galConjAlgHom σ f.toAlgEquiv.toAlgHom)
          (galConjAlgHom σ f.toAlgEquiv.toAlgHom) (Bialgebra.comulAlgHom L (L ⊗[k] H₁) z) =
        Bialgebra.comulAlgHom L (L ⊗[k] H₂) (scalarGalHom σ (f (scalarGalHom σ⁻¹ z)))
      have hf : Bialgebra.comulAlgHom L (L ⊗[k] H₂) (f (scalarGalHom σ⁻¹ z)) =
          Algebra.TensorProduct.map f.toAlgEquiv.toAlgHom f.toAlgEquiv.toAlgHom
            (Bialgebra.comulAlgHom L (L ⊗[k] H₁) (scalarGalHom σ⁻¹ z)) :=
        (CoalgHomClass.map_comp_comul_apply f (scalarGalHom σ⁻¹ z)).symm
      rw [comul_scalarGalHom, hf, comul_scalarGalHom]
      generalize Bialgebra.comulAlgHom L (L ⊗[k] H₁) z = u
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        rw [scalarGalTensorHom_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, scalarGalTensorHom_tmul]
        rfl
      | add x y hx hy => simp [map_add, hx, hy])

@[simp, grind =]
theorem galConjBialgEquiv_apply {k L H₁ H₂ : Type*} [CommSemiring k] [CommSemiring L]
    [Algebra k L] [CommSemiring H₁] [Bialgebra k H₁] [CommSemiring H₂] [Bialgebra k H₂]
    (σ : L ≃ₐ[k] L) (f : (L ⊗[k] H₁) ≃ₐc[L] (L ⊗[k] H₂)) (z : L ⊗[k] H₁) :
    galConjBialgEquiv σ f z = scalarGalHom σ (f (scalarGalHom σ⁻¹ z)) := by
  rfl

/-- Semilinear Galois conjugation action `σ • f = scalarGalHom σ ∘ f ∘ scalarGalHom σ⁻¹` of
`L ≃ₐ[k] L` by group automorphisms on `(L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)`. -/
noncomputable scoped instance instMulDistribMulActionGalBaseChangeBialgAut
    {k L H₀ : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] :
    MulDistribMulAction (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)) where
  smul σ f := galConjBialgEquiv σ f
  one_smul f := BialgEquiv.ext fun z ↦ by
    change galConjBialgEquiv 1 f z = f z
    simp
  mul_smul σ τ f := BialgEquiv.ext fun z ↦ by
    change galConjBialgEquiv (σ * τ) f z = galConjBialgEquiv σ (galConjBialgEquiv τ f) z
    simp [mul_inv_rev, scalarGalHom_mul]
  smul_one σ := BialgEquiv.ext fun z ↦ by
    change galConjBialgEquiv σ 1 z = z
    simp
  smul_mul σ f g := BialgEquiv.ext fun z ↦ by
    change galConjBialgEquiv σ (f * g) z = (galConjBialgEquiv σ f * galConjBialgEquiv σ g) z
    simp

@[simp, grind =]
theorem galSmul_bialgAut_apply {k L H₀ : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    [CommSemiring H₀] [Bialgebra k H₀] (σ : L ≃ₐ[k] L)
    (f : (L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)) (z : L ⊗[k] H₀) :
    (σ • f) z = scalarGalHom σ (f (scalarGalHom σ⁻¹ z)) := by
  rfl

private lemma bialgEquiv_map_antipode {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [HopfAlgebra R A] [CommSemiring B] [HopfAlgebra R B] (φ : A ≃ₐc[R] B) (a : A) :
    φ (HopfAlgebra.antipode R a) = HopfAlgebra.antipode R (φ a) := by
  let idB : WithConv (B →ₐ[R] B) := WithConv.toConv (AlgHom.id R B)
  have hinv := congrArg (fun g : WithConv (A →ₐ[R] B) ↦ g.ofConv a)
    (map_inv (BialgHom.mapDomain (A := B) φ.toBialgHom) idB)
  simpa [idB, BialgHom.mapDomain_inv_apply, WithConv.algHom_inv_apply] using hinv.symm

private lemma antipode_scalarGalHom {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [CommRing H] [HopfAlgebra k H] (σ : L ≃ₐ[k] L) (z : L ⊗[k] H) :
    HopfAlgebra.antipode L (scalarGalHom σ z) = scalarGalHom σ (HopfAlgebra.antipode L z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a h => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma continuous_of_finiteDimensional_gal {k L X : Type*} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [TopologicalSpace X] (f : (L ≃ₐ[k] L) → X) :
    Continuous f := by
  have : FiniteDimensional k (⊤ : IntermediateField k L) :=
    Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv.symm
  have hopen1 : IsOpen ({(1 : L ≃ₐ[k] L)} : Set (L ≃ₐ[k] L)) := by
    convert (⊤ : IntermediateField k L).fixingSubgroup_isOpen using 1
    ext σ
    simp only [Set.mem_singleton_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x _ ↦ by rw [h]; rfl, fun h ↦ AlgEquiv.ext fun x ↦ h x trivial⟩
  have : DiscreteTopology (L ≃ₐ[k] L) :=
    discreteTopology_iff_isOpen_singleton_one.mpr hopen1
  exact continuous_of_discreteTopology

/-- Forward Speiser `1`-cocycle `σ ↦ φ ∘ scalarGalHom σ ∘ φ⁻¹ ∘ scalarGalHom σ⁻¹` attached to a
trivialization `φ : (L ⊗[k] H) ≃ₐc[L] (L ⊗[k] H₀)`. -/
private noncomputable def cocycleOfTriv {k L H₀ H : Type u} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [CommRing H₀] [HopfAlgebra k H₀] [CommRing H] [HopfAlgebra k H]
    (φ : (L ⊗[k] H) ≃ₐc[L] (L ⊗[k] H₀)) :
    TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)) where
  toFun σ := (galConjBialgEquiv σ φ.symm).trans φ
  continuous_toFun := continuous_of_finiteDimensional_gal _
  map_mul' σ τ := BialgEquiv.ext fun w ↦ by
    change φ (scalarGalHom (σ * τ) (φ.symm (scalarGalHom (σ * τ)⁻¹ w))) =
      φ (scalarGalHom σ (φ.symm (scalarGalHom σ⁻¹
        (scalarGalHom σ (φ (scalarGalHom τ (φ.symm (scalarGalHom τ⁻¹ (scalarGalHom σ⁻¹ w)))))))))
    simp [mul_inv_rev, scalarGalHom_mul]

@[simp]
private lemma cocycleOfTriv_apply {k L H₀ H : Type u} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [CommRing H₀] [HopfAlgebra k H₀] [CommRing H] [HopfAlgebra k H]
    (φ : (L ⊗[k] H) ≃ₐc[L] (L ⊗[k] H₀)) (σ : L ≃ₐ[k] L) (w : L ⊗[k] H₀) :
    cocycleOfTriv φ σ w = φ (scalarGalHom σ (φ.symm (scalarGalHom σ⁻¹ w))) := by
  rfl

private noncomputable def twistedSubalgebra {k L H₀ : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    Subalgebra k (L ⊗[k] H₀) where
  carrier := {z | ∀ σ : L ≃ₐ[k] L, c σ (scalarGalHom σ z) = z}
  mul_mem' {x y} hx hy σ := by rw [map_mul, map_mul, hx σ, hy σ]
  one_mem' _ := by rw [map_one, map_one]
  add_mem' {x y} hx hy σ := by rw [map_add, map_add, hx σ, hy σ]
  zero_mem' _ := by rw [map_zero, map_zero]
  algebraMap_mem' r σ := by
    change c σ (scalarGalHom σ (algebraMap k L r ⊗ₜ[k] 1)) = algebraMap k L r ⊗ₜ[k] 1
    rw [scalarGalHom_tmul, σ.commutes]
    have halg : (algebraMap k L r : L) ⊗ₜ[k] (1 : H₀) =
        algebraMap L (L ⊗[k] H₀) (algebraMap k L r) := rfl
    rw [halg]
    exact (c σ).toAlgEquiv.commutes (algebraMap k L r)

private noncomputable def twistedRepresentation {k L H₀ : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    Representation k (L ≃ₐ[k] L) (L ⊗[k] H₀) where
  toFun σ :=
    (((c σ).toAlgEquiv.toAlgHom.restrictScalars k).comp (scalarGalHom σ)).toLinearMap
  map_one' := LinearMap.ext fun z ↦ by
    change c 1 (scalarGalHom 1 z) = z
    rw [c.apply_one, scalarGalHom_one, bialgAut_one_apply]
  map_mul' σ τ := LinearMap.ext fun z ↦ by
    change c (σ * τ) (scalarGalHom (σ * τ) z) = c σ (scalarGalHom σ (c τ (scalarGalHom τ z)))
    rw [c.apply_mul, bialgAut_mul_apply, galSmul_bialgAut_apply, scalarGalHom_mul,
      scalarGalHom_inv_self]

private lemma twistedRepresentation_smul {k L H₀ : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (σ : L ≃ₐ[k] L) (a : L) (z : L ⊗[k] H₀) :
    twistedRepresentation c σ (a • z) = (σ • a) • twistedRepresentation c σ z := by
  change c σ (scalarGalHom σ (a • z)) = (σ • a) • c σ (scalarGalHom σ z)
  rw [scalarGalHom_smul, map_smul, AlgEquiv.smul_def]

private noncomputable def twistedBaseChangeAlgEquiv {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    (L ⊗[k] twistedSubalgebra c) ≃ₐ[L] (L ⊗[k] H₀) := by
  let B := twistedSubalgebra c
  let ρ := twistedRepresentation c
  have hrange : LinearMap.range B.val.toLinearMap = ρ.invariants := by
    ext z
    simp only [LinearMap.mem_range, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      Representation.mem_invariants]
    exact ⟨fun ⟨x, hx⟩ σ ↦ hx ▸ x.2 σ, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have hinj : Function.Injective (B.val.toLinearMap.liftBaseChange L) :=
    TauCeti.GaloisDescent.liftBaseChange_injective_of_invariant (ρ := ρ)
      Subtype.val_injective fun σ a x ↦ by
        rw [AlgHom.toLinearMap_apply, Subalgebra.coe_val, twistedRepresentation_smul]
        exact congrArg ((σ • a) • ·) (x.2 σ)
  have hsurj : Function.Surjective (B.val.toLinearMap.liftBaseChange L) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, hrange]
    exact TauCeti.GaloisDescent.span_invariants_eq_top (twistedRepresentation_smul c)
  have hbij : Function.Bijective (AlgHom.liftEquiv k L B (L ⊗[k] H₀) B.val) := by
    rw [show (⇑(AlgHom.liftEquiv k L B (L ⊗[k] H₀) B.val) : L ⊗[k] B → L ⊗[k] H₀) =
        ⇑(B.val.toLinearMap.liftBaseChange L) by
      rw [← AlgHom.liftEquiv_toLinearMap]; rfl]
    exact ⟨hinj, hsurj⟩
  exact AlgEquiv.ofBijective (AlgHom.liftEquiv k L B (L ⊗[k] H₀) B.val) hbij

@[simp]
private lemma twistedBaseChangeAlgEquiv_tmul {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (a : L) (x : twistedSubalgebra c) :
    twistedBaseChangeAlgEquiv c (a ⊗ₜ[k] x) = a • (x : L ⊗[k] H₀) := by
  change AlgHom.liftEquiv k L _ _ (twistedSubalgebra c).val (a ⊗ₜ[k] x) = _
  simp

private lemma twistedBaseChangeAlgEquiv_scalarGalHom {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (σ : L ≃ₐ[k] L) (z : L ⊗[k] twistedSubalgebra c) :
    twistedBaseChangeAlgEquiv c (scalarGalHom σ z) =
      c σ (scalarGalHom σ (twistedBaseChangeAlgEquiv c z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [scalarGalHom_tmul, twistedBaseChangeAlgEquiv_tmul, twistedBaseChangeAlgEquiv_tmul,
      scalarGalHom_smul, map_smul, x.2 σ]
  | add x y hx hy => simp [map_add, hx, hy]

private noncomputable def twistedCounit {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    twistedSubalgebra c →ₐ[k] k := by
  let B := twistedSubalgebra c
  let εL : B →ₐ[k] L :=
    ((Bialgebra.counitAlgHom L (L ⊗[k] H₀)).restrictScalars k).comp B.val
  have hmem (x : B) : εL x ∈ (Algebra.ofId k L).range := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (K := L) (εL x)).mpr
    intro σ
    change σ (Coalgebra.counit (R := L) (x : L ⊗[k] H₀)) =
      Coalgebra.counit (R := L) (x : L ⊗[k] H₀)
    rw [← counit_scalarGalHom, ← CoalgHomClass.counit_comp_apply (c σ), x.2 σ]
  exact (AlgEquiv.ofInjective (Algebra.ofId k L) (algebraMap k L).injective).symm.toAlgHom.comp
    (εL.codRestrict (Algebra.ofId k L).range hmem)

private lemma algebraMap_twistedCounit {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (x : twistedSubalgebra c) :
    algebraMap k L (twistedCounit c x) = Coalgebra.counit (R := L) (x : L ⊗[k] H₀) := by
  let e := AlgEquiv.ofInjective (Algebra.ofId k L) (algebraMap k L).injective
  exact congrArg Subtype.val (e.apply_symm_apply _)

private noncomputable def twistedComulAux {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    L ⊗[k] twistedSubalgebra c →ₐ[L] L ⊗[k] (twistedSubalgebra c ⊗[k] twistedSubalgebra c) :=
  let e := twistedBaseChangeAlgEquiv c
  let e₂ := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L
    (twistedSubalgebra c) (twistedSubalgebra c)
  e₂.symm.toAlgHom.comp ((Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp
    ((Bialgebra.comulAlgHom L (L ⊗[k] H₀)).comp e.toAlgHom))

private lemma twistedComulAux_galoisEquivariant {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (σ : L ≃ₐ[k] L) (z : L ⊗[k] twistedSubalgebra c) :
    twistedComulAux c (TensorProduct.map σ.toLinearMap LinearMap.id z) =
      TensorProduct.map σ.toLinearMap LinearMap.id (twistedComulAux c z) := by
  let e := twistedBaseChangeAlgEquiv c
  let e₂ := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L
    (twistedSubalgebra c) (twistedSubalgebra c)
  have hmap_eq {M : Type u} [CommRing M] [Algebra k M] (w : L ⊗[k] M) :
      TensorProduct.map σ.toLinearMap LinearMap.id w = scalarGalHom σ w := rfl
  rw [hmap_eq, hmap_eq]
  have he_symm (w : L ⊗[k] H₀) :
      e.symm (c σ (scalarGalHom σ w)) = scalarGalHom σ (e.symm w) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, twistedBaseChangeAlgEquiv_scalarGalHom,
      AlgEquiv.apply_symm_apply]
  apply e₂.injective
  rw [baseChangeTensorAlgEquiv_scalarGalHom]
  simp only [twistedComulAux, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change e₂ (e₂.symm _) = scalarGalTensorHom σ (e₂ (e₂.symm _))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, twistedBaseChangeAlgEquiv_scalarGalHom]
  have hc : Bialgebra.comulAlgHom L (L ⊗[k] H₀) (c σ (scalarGalHom σ (e z))) =
      Algebra.TensorProduct.map (c σ).toAlgEquiv.toAlgHom (c σ).toAlgEquiv.toAlgHom
        (Bialgebra.comulAlgHom L (L ⊗[k] H₀) (scalarGalHom σ (e z))) :=
    (CoalgHomClass.map_comp_comul_apply (c σ) (scalarGalHom σ (e z))).symm
  rw [hc, comul_scalarGalHom]
  generalize Bialgebra.comulAlgHom L (L ⊗[k] H₀) (e z) = u
  induction u using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    rw [scalarGalTensorHom_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, scalarGalTensorHom_tmul]
    change e.symm (c σ (scalarGalHom σ w₁)) ⊗ₜ[L] e.symm (c σ (scalarGalHom σ w₂)) =
      scalarGalHom σ (e.symm w₁) ⊗ₜ[L] scalarGalHom σ (e.symm w₂)
    rw [he_symm, he_symm]
  | add x y hx hy => simp [map_add, hx, hy]

private noncomputable def twistedComul {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    twistedSubalgebra c →ₐ[k] twistedSubalgebra c ⊗[k] twistedSubalgebra c :=
  (twistedComulAux c).galoisDescend (twistedComulAux_galoisEquivariant c)

private noncomputable def twistedTensorIncl {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    twistedSubalgebra c ⊗[k] twistedSubalgebra c →ₐ[k] (L ⊗[k] H₀) ⊗[L] (L ⊗[k] H₀) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft (R := L) (S := L)).restrictScalars k).comp
      (twistedSubalgebra c).val)
    (((Algebra.TensorProduct.includeRight (R := L)).restrictScalars k).comp
      (twistedSubalgebra c).val)
    fun _ _ ↦ Commute.all _ _

@[simp]
private lemma twistedTensorIncl_tmul {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (x y : twistedSubalgebra c) :
    twistedTensorIncl c (x ⊗ₜ[k] y) = (x : L ⊗[k] H₀) ⊗ₜ[L] (y : L ⊗[k] H₀) := by
  simp [twistedTensorIncl]

private lemma twistedTensorIncl_injective {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    Function.Injective (twistedTensorIncl c) := by
  intro u v huv
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  let eqv := (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L
    (twistedSubalgebra c) (twistedSubalgebra c)).trans
    (Algebra.TensorProduct.congr (twistedBaseChangeAlgEquiv c) (twistedBaseChangeAlgEquiv c))
  apply eqv.injective
  have h1 (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
      eqv (1 ⊗ₜ[k] t) = twistedTensorIncl c t := by
    induction t using TensorProduct.inductionOn with
    | tmul p q => simp [eqv]
    | add p q hp hq => simp [TensorProduct.tmul_add, map_add, hp, hq]
  change eqv (1 ⊗ₜ[k] u) = eqv (1 ⊗ₜ[k] v)
  rw [h1, h1, huv]

private lemma twistedTensorIncl_comul {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)))
    (x : twistedSubalgebra c) :
    twistedTensorIncl c (twistedComul c x) = Coalgebra.comul (R := L) (x : L ⊗[k] H₀) := by
  let e := twistedBaseChangeAlgEquiv c
  let e₂ := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L
    (twistedSubalgebra c) (twistedSubalgebra c)
  have h2 := congrArg (fun u ↦ Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (e₂ u))
    (AlgHom.one_tmul_galoisDescend (twistedComulAux c) (twistedComulAux_galoisEquivariant c) x)
  have hlhs (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
      Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (e₂ (1 ⊗ₜ[k] t)) =
        twistedTensorIncl c t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [e, e₂]
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  rw [show ((twistedComulAux c).galoisDescend (twistedComulAux_galoisEquivariant c)) x =
    twistedComul c x from rfl, hlhs] at h2
  refine h2.trans ?_
  simp only [twistedComulAux, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)
    (e₂ (e₂.symm ((Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) _))) = _
  rw [e₂.apply_symm_apply]
  have hid : (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) = AlgHom.id L _ := by
    ext <;> simp
  simpa [e] using DFunLike.congr_fun hid (Bialgebra.comulAlgHom L (L ⊗[k] H₀) (e (1 ⊗ₜ[k] x)))

@[instance_reducible]
private noncomputable def instBialgebraTwistedSubalgebra {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    Bialgebra k (twistedSubalgebra c) where
  comul := (twistedComul c).toLinearMap
  counit := (twistedCounit c).toLinearMap
  coassoc := by
    let e := twistedBaseChangeAlgEquiv c
    let e₂ : L ⊗[k] (twistedSubalgebra c ⊗[k] twistedSubalgebra c) ≃ₐ[L]
        (L ⊗[k] H₀) ⊗[L] (L ⊗[k] H₀) :=
      (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L
        (twistedSubalgebra c) (twistedSubalgebra c)).trans (Algebra.TensorProduct.congr e e)
    have he₂_one (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        e₂ (1 ⊗ₜ[k] t) = twistedTensorIncl c t := by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [e₂, e]
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    let e₃ : L ⊗[k] (twistedSubalgebra c ⊗[k] (twistedSubalgebra c ⊗[k] twistedSubalgebra c)) ≃ₐ[L]
        (L ⊗[k] H₀) ⊗[L] ((L ⊗[k] H₀) ⊗[L] (L ⊗[k] H₀)) :=
      (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv k L
        (twistedSubalgebra c) (twistedSubalgebra c ⊗[k] twistedSubalgebra c)).trans
        (Algebra.TensorProduct.congr e e₂)
    let tripleIncl :
        twistedSubalgebra c ⊗[k] (twistedSubalgebra c ⊗[k] twistedSubalgebra c) →ₐ[k]
          (L ⊗[k] H₀) ⊗[L] ((L ⊗[k] H₀) ⊗[L] (L ⊗[k] H₀)) :=
      (e₃.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight
    have htriple_inj : Function.Injective tripleIncl :=
      e₃.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
    have htriple_tmul (x : twistedSubalgebra c)
        (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        tripleIncl (x ⊗ₜ[k] t) = (x : L ⊗[k] H₀) ⊗ₜ[L] twistedTensorIncl c t := by
      simp [tripleIncl, e₃, e, he₂_one]
    have htriple_assoc (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c)
        (z : twistedSubalgebra c) :
        tripleIncl (TensorProduct.assoc k _ _ _ (t ⊗ₜ[k] z)) =
          TensorProduct.assoc L (L ⊗[k] H₀) (L ⊗[k] H₀) (L ⊗[k] H₀)
            (twistedTensorIncl c t ⊗ₜ[L] (z : L ⊗[k] H₀)) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [htriple_tmul]
      | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
    have hleft (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        tripleIncl (TensorProduct.assoc k _ _ _
          ((twistedComul c).toLinearMap.rTensor (twistedSubalgebra c) t)) =
          TensorProduct.assoc L (L ⊗[k] H₀) (L ⊗[k] H₀) (L ⊗[k] H₀)
            ((Coalgebra.comul (R := L)).rTensor (L ⊗[k] H₀) (twistedTensorIncl c t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [htriple_assoc, twistedTensorIncl_comul]
      | add x y hx hy => simp [map_add, hx, hy]
    have hright (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        tripleIncl ((twistedComul c).toLinearMap.lTensor (twistedSubalgebra c) t) =
          (Coalgebra.comul (R := L)).lTensor (L ⊗[k] H₀) (twistedTensorIncl c t) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [htriple_tmul, twistedTensorIncl_comul]
      | add x y hx hy => simp [map_add, hx, hy]
    ext x
    apply htriple_inj
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, hleft, hright, twistedTensorIncl_comul]
    exact Coalgebra.coassoc_apply (R := L) (x : L ⊗[k] H₀)
  rTensor_counit_comp_comul := by
    have h (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        ((TensorProduct.lid k (twistedSubalgebra c)
          ((twistedCounit c).toLinearMap.rTensor (twistedSubalgebra c) t) :
            twistedSubalgebra c) : L ⊗[k] H₀) =
          TensorProduct.lid L (L ⊗[k] H₀)
            ((Coalgebra.counit (R := L)).rTensor (L ⊗[k] H₀) (twistedTensorIncl c t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        rw [twistedTensorIncl_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
          SetLike.val_smul, ← IsScalarTower.algebraMap_smul L, algebraMap_twistedCounit]
      | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]
    ext x
    apply (TensorProduct.lid k (twistedSubalgebra c)).injective
    apply Subtype.val_injective
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, twistedTensorIncl_comul,
      Coalgebra.rTensor_counit_comul]
    simp
  lTensor_counit_comp_comul := by
    have h (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        ((TensorProduct.rid k (twistedSubalgebra c)
          ((twistedCounit c).toLinearMap.lTensor (twistedSubalgebra c) t) :
            twistedSubalgebra c) : L ⊗[k] H₀) =
          TensorProduct.rid L (L ⊗[k] H₀)
            ((Coalgebra.counit (R := L)).lTensor (L ⊗[k] H₀) (twistedTensorIncl c t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        rw [twistedTensorIncl_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
          SetLike.val_smul, ← IsScalarTower.algebraMap_smul L, algebraMap_twistedCounit]
      | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]
    ext x
    apply (TensorProduct.rid k (twistedSubalgebra c)).injective
    apply Subtype.val_injective
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, twistedTensorIncl_comul,
      Coalgebra.lTensor_counit_comul]
    simp
  counit_one := map_one (twistedCounit c)
  mul_compr₂_counit := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ map_mul (twistedCounit c) x y
  comul_one := map_one (twistedComul c)
  mul_compr₂_comul := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ map_mul (twistedComul c) x y

attribute [local instance] instBialgebraTwistedSubalgebra

@[instance_reducible]
private noncomputable def instHopfAlgebraTwistedSubalgebra {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    HopfAlgebra k (twistedSubalgebra c) := by
  have hant_mem (x : twistedSubalgebra c) :
      HopfAlgebra.antipodeAlgHom L (L ⊗[k] H₀) (x : L ⊗[k] H₀) ∈ twistedSubalgebra c := fun σ ↦ by
    change c σ (scalarGalHom σ (HopfAlgebra.antipode L (x : L ⊗[k] H₀))) =
      HopfAlgebra.antipode L (x : L ⊗[k] H₀)
    rw [← antipode_scalarGalHom, bialgEquiv_map_antipode (c σ), x.2 σ]
  let S_B : twistedSubalgebra c →ₐ[k] twistedSubalgebra c :=
    ((HopfAlgebra.antipodeAlgHom L (L ⊗[k] H₀)).restrictScalars k).comp (twistedSubalgebra c).val
      |>.codRestrict (twistedSubalgebra c) hant_mem
  refine HopfAlgebra.ofAlgHom S_B ?_ ?_
  · apply AlgHom.ext; intro x; apply Subtype.val_injective
    have hmul (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        ((Algebra.TensorProduct.lift S_B (.id k (twistedSubalgebra c))
          (fun _ _ ↦ Commute.all _ _) t : twistedSubalgebra c) : L ⊗[k] H₀) =
          LinearMap.mul' L (L ⊗[k] H₀)
            ((HopfAlgebra.antipode L).rTensor (L ⊗[k] H₀) (twistedTensorIncl c t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        rw [Algebra.TensorProduct.lift_tmul, Subalgebra.coe_mul, AlgHom.id_apply,
          twistedTensorIncl_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
        rfl
      | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    change ((Algebra.TensorProduct.lift S_B (.id k (twistedSubalgebra c))
        (fun _ _ ↦ Commute.all _ _) (twistedComul c x) : twistedSubalgebra c) : L ⊗[k] H₀) =
      (algebraMap k (twistedSubalgebra c) (twistedCounit c x) : L ⊗[k] H₀)
    rw [hmul, twistedTensorIncl_comul, HopfAlgebra.mul_antipode_rTensor_comul_apply]
    change algebraMap L (L ⊗[k] H₀) (Coalgebra.counit (R := L) (x : L ⊗[k] H₀)) = _
    rw [← algebraMap_twistedCounit]
    exact (IsScalarTower.algebraMap_apply k L (L ⊗[k] H₀) _).symm
  · apply AlgHom.ext; intro x; apply Subtype.val_injective
    have hmul (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        ((Algebra.TensorProduct.lift (.id k (twistedSubalgebra c)) S_B
          (fun _ _ ↦ Commute.all _ _) t : twistedSubalgebra c) : L ⊗[k] H₀) =
          LinearMap.mul' L (L ⊗[k] H₀)
            ((HopfAlgebra.antipode L).lTensor (L ⊗[k] H₀) (twistedTensorIncl c t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        rw [Algebra.TensorProduct.lift_tmul, Subalgebra.coe_mul, AlgHom.id_apply,
          twistedTensorIncl_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
        rfl
      | add u v hu hv => simp only [map_add, Subalgebra.coe_add, hu, hv]
    change ((Algebra.TensorProduct.lift (.id k (twistedSubalgebra c)) S_B
        (fun _ _ ↦ Commute.all _ _) (twistedComul c x) : twistedSubalgebra c) : L ⊗[k] H₀) =
      (algebraMap k (twistedSubalgebra c) (twistedCounit c x) : L ⊗[k] H₀)
    rw [hmul, twistedTensorIncl_comul, HopfAlgebra.mul_antipode_lTensor_comul_apply]
    change algebraMap L (L ⊗[k] H₀) (Coalgebra.counit (R := L) (x : L ⊗[k] H₀)) = _
    rw [← algebraMap_twistedCounit]
    exact (IsScalarTower.algebraMap_apply k L (L ⊗[k] H₀) _).symm

attribute [local instance] instHopfAlgebraTwistedSubalgebra

private noncomputable def twistedBaseChangeBialgEquiv {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    (L ⊗[k] twistedSubalgebra c) ≃ₐc[L] (L ⊗[k] H₀) := by
  refine BialgEquiv.ofAlgEquiv (twistedBaseChangeAlgEquiv c) ?_ ?_
  · apply Algebra.TensorProduct.ext'
    intro a x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, twistedBaseChangeAlgEquiv_tmul,
      Bialgebra.counitAlgHom_apply, map_smul]
    change a • Coalgebra.counit (R := L) (x : L ⊗[k] H₀) =
      Coalgebra.counit (R := L) (a ⊗ₜ[k] x)
    rw [← algebraMap_twistedCounit]
    simp only [smul_eq_mul, TensorProduct.counit_tmul, CommSemiring.counit_apply]
    rw [Algebra.smul_def, mul_comm]
    rfl
  · apply Algebra.TensorProduct.ext'
    intro a x
    have h1 (t : twistedSubalgebra c ⊗[k] twistedSubalgebra c) :
        Algebra.TensorProduct.map (twistedBaseChangeAlgEquiv c).toAlgHom
            (twistedBaseChangeAlgEquiv c).toAlgHom
          (TensorProduct.AlgebraTensorModule.distribBaseChange k L _ _ (a ⊗ₜ[k] t)) =
          a • twistedTensorIncl c t := by
      induction t using TensorProduct.inductionOn with
      | tmul u v => simp [TensorProduct.smul_tmul']
      | add u v hu hv => simp [TensorProduct.tmul_add, map_add, smul_add, hu, hv]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, twistedBaseChangeAlgEquiv_tmul, map_smul]
    rw [TensorProduct.comulAlgHom_baseChange]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change Algebra.TensorProduct.map (twistedBaseChangeAlgEquiv c).toAlgHom
        (twistedBaseChangeAlgEquiv c).toAlgHom
      (TensorProduct.AlgebraTensorModule.distribBaseChange k L _ _ (a ⊗ₜ[k] twistedComul c x)) =
      a • Coalgebra.comul (R := L) (x : L ⊗[k] H₀)
    rw [h1, twistedTensorIncl_comul]

private noncomputable def galoisFormOfCocycle {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (c : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))) :
    GaloisForm k L H₀ where
  carrier := twistedSubalgebra c
  isGaloisForm := (isGaloisForm_iff k L H₀ (twistedSubalgebra c)).mpr
    ⟨twistedBaseChangeBialgEquiv c⟩

private noncomputable def carrierEquivTwistedOfTriv {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    (F : GaloisForm k L H₀) (φ : (L ⊗[k] F.carrier) ≃ₐc[L] (L ⊗[k] H₀)) :
    F.carrier ≃ₐc[k] twistedSubalgebra (cocycleOfTriv φ) := by
  let c := cocycleOfTriv φ
  have hmem (h : F.carrier) : φ (1 ⊗ₜ[k] h) ∈ twistedSubalgebra c := fun σ ↦ by
    change φ (scalarGalHom σ (φ.symm (scalarGalHom σ⁻¹ (scalarGalHom σ (φ (1 ⊗ₜ[k] h)))))) =
      φ (1 ⊗ₜ[k] h)
    simp
  have hsurj (z : twistedSubalgebra c) : ∃ h : F.carrier, φ (1 ⊗ₜ[k] h) = (z : L ⊗[k] H₀) := by
    have hfix : ∀ σ : L ≃ₐ[k] L,
        TensorProduct.map σ.toLinearMap LinearMap.id (φ.symm (z : L ⊗[k] H₀)) =
          φ.symm (z : L ⊗[k] H₀) := fun σ ↦ by
      have hz : cocycleOfTriv φ σ (scalarGalHom σ (z : L ⊗[k] H₀)) = (z : L ⊗[k] H₀) := z.2 σ
      rw [cocycleOfTriv_apply, scalarGalHom_inv_self] at hz
      exact (φ.symm_apply_apply _).symm.trans (congrArg φ.symm hz)
    obtain ⟨h, hh⟩ :=
      (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
        (φ.symm (z : L ⊗[k] H₀))).mp hfix
    exact ⟨h, by rw [hh, BialgEquiv.apply_symm_apply]⟩
  let toTwisted : F.carrier →ₐ[k] twistedSubalgebra c :=
    ((φ.toAlgEquiv.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight)
      |>.codRestrict (twistedSubalgebra c) hmem
  have hbij : Function.Bijective toTwisted :=
    ⟨fun h₁ h₂ hEq ↦ Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective
      (φ.injective (congrArg Subtype.val hEq)),
     fun z ↦ let ⟨h, hh⟩ := hsurj z; ⟨h, Subtype.ext hh⟩⟩
  refine BialgEquiv.ofAlgEquiv (AlgEquiv.ofBijective toTwisted hbij) ?_ ?_
  · ext h
    apply (algebraMap k L).injective
    change algebraMap k L (twistedCounit c (toTwisted h)) =
      algebraMap k L (Coalgebra.counit (R := k) h)
    rw [algebraMap_twistedCounit]
    change Coalgebra.counit (R := L) (φ (1 ⊗ₜ[k] h)) = _
    rw [CoalgHomClass.counit_comp_apply]
    simp [Algebra.smul_def]
  · ext h
    apply twistedTensorIncl_injective c
    have hmap (t : F.carrier ⊗[k] F.carrier) :
        twistedTensorIncl c (Algebra.TensorProduct.map toTwisted toTwisted t) =
          Algebra.TensorProduct.map φ.toAlgEquiv.toAlgHom φ.toAlgEquiv.toAlgHom
            (TensorProduct.AlgebraTensorModule.distribBaseChange k L _ _ (1 ⊗ₜ[k] t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul p q => simp [toTwisted]; rfl
      | add p q hp hq => simp [TensorProduct.tmul_add, map_add, hp, hq]
    change twistedTensorIncl c (Algebra.TensorProduct.map toTwisted toTwisted
        (Bialgebra.comulAlgHom k F.carrier h)) =
      twistedTensorIncl c (twistedComul c (toTwisted h))
    rw [hmap, twistedTensorIncl_comul]
    have hφ : Algebra.TensorProduct.map φ.toAlgEquiv.toAlgHom φ.toAlgEquiv.toAlgHom
          (Bialgebra.comulAlgHom L (L ⊗[k] F.carrier) (1 ⊗ₜ[k] h)) =
        Coalgebra.comul (R := L) (φ (1 ⊗ₜ[k] h)) :=
      CoalgHomClass.map_comp_comul_apply φ (1 ⊗ₜ[k] h)
    change _ = Coalgebra.comul (R := L) (φ (1 ⊗ₜ[k] h))
    rw [← hφ, TensorProduct.comulAlgHom_baseChange]
    simp

private noncomputable def twistedEquivOfCohomologous {k L H₀ : Type u} [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀]
    {c₁ c₂ : TauCeti.NonabelianH1.Cocycle (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀))}
    (a : (L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)) (ha : ∀ σ, c₂ σ = a⁻¹ * c₁ σ * σ • a) :
    twistedSubalgebra c₁ ≃ₐc[k] twistedSubalgebra c₂ := by
  have hmem₂ (x : twistedSubalgebra c₁) : a⁻¹ (x : L ⊗[k] H₀) ∈ twistedSubalgebra c₂ := fun σ ↦ by
    rw [ha σ]
    simp only [bialgAut_mul_apply, bialgAut_inv_apply, galSmul_bialgAut_apply,
      scalarGalHom_inv_self]
    rw [BialgEquiv.apply_symm_apply, x.2 σ]
  have hmem₁ (y : twistedSubalgebra c₂) : a (y : L ⊗[k] H₀) ∈ twistedSubalgebra c₁ := fun σ ↦ by
    have hy := y.2 σ
    rw [ha σ] at hy
    simpa only [bialgAut_mul_apply, bialgAut_inv_apply, galSmul_bialgAut_apply,
      BialgEquiv.apply_symm_apply, scalarGalHom_inv_self] using congrArg a hy
  let fwdAlg : twistedSubalgebra c₁ →ₐ[k] twistedSubalgebra c₂ :=
    ((a.symm.toAlgEquiv.toAlgHom.restrictScalars k).comp (twistedSubalgebra c₁).val).codRestrict
      (twistedSubalgebra c₂) hmem₂
  let bwdAlg : twistedSubalgebra c₂ →ₐ[k] twistedSubalgebra c₁ :=
    ((a.toAlgEquiv.toAlgHom.restrictScalars k).comp (twistedSubalgebra c₂).val).codRestrict
      (twistedSubalgebra c₁) hmem₁
  let eAlg : twistedSubalgebra c₁ ≃ₐ[k] twistedSubalgebra c₂ :=
    AlgEquiv.ofAlgHom fwdAlg bwdAlg
      (AlgHom.ext fun y ↦ Subtype.ext (a.symm_apply_apply (y : L ⊗[k] H₀)))
      (AlgHom.ext fun x ↦ Subtype.ext (a.apply_symm_apply (x : L ⊗[k] H₀)))
  refine BialgEquiv.ofAlgEquiv eAlg ?_ ?_
  · ext x
    apply (algebraMap k L).injective
    change algebraMap k L (twistedCounit c₂ (fwdAlg x)) = algebraMap k L (twistedCounit c₁ x)
    rw [algebraMap_twistedCounit, algebraMap_twistedCounit]
    exact CoalgHomClass.counit_comp_apply a.symm (x : L ⊗[k] H₀)
  · ext x
    apply twistedTensorIncl_injective c₂
    have hmap (t : twistedSubalgebra c₁ ⊗[k] twistedSubalgebra c₁) :
        twistedTensorIncl c₂ (Algebra.TensorProduct.map fwdAlg fwdAlg t) =
          Algebra.TensorProduct.map a.symm.toAlgEquiv.toAlgHom a.symm.toAlgEquiv.toAlgHom
            (twistedTensorIncl c₁ t) := by
      induction t using TensorProduct.inductionOn with
      | tmul p q => simp [fwdAlg]; rfl
      | add p q hp hq => simp [map_add, hp, hq]
    change twistedTensorIncl c₂ (Algebra.TensorProduct.map fwdAlg fwdAlg (twistedComul c₁ x)) =
      twistedTensorIncl c₂ (twistedComul c₂ (fwdAlg x))
    rw [hmap, twistedTensorIncl_comul, twistedTensorIncl_comul]
    exact CoalgHomClass.map_comp_comul_apply a.symm (x : L ⊗[k] H₀)

private noncomputable def galoisFormClassToH1 (k L H₀ : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [CommRing H₀] [HopfAlgebra k H₀] :
    GaloisFormClass k L H₀ →
      TauCeti.NonabelianH1 (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)) :=
  Quotient.lift
    (fun F ↦ by
      classical
      exact TauCeti.NonabelianH1.mk
        (cocycleOfTriv ((isGaloisForm_iff k L H₀ F.carrier).mp F.isGaloisForm).some))
    (fun F₁ F₂ ⟨ψ⟩ ↦ by
      classical
      let φ₁ := ((isGaloisForm_iff k L H₀ F₁.carrier).mp F₁.isGaloisForm).some
      let φ₂ := ((isGaloisForm_iff k L H₀ F₂.carrier).mp F₂.isGaloisForm).some
      let eψ := baseChangeBialgEquiv L ψ.symm
      let a : (L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀) := (φ₂.symm.trans eψ).trans φ₁
      have ha_apply (u : L ⊗[k] H₀) : a u = φ₁ (eψ (φ₂.symm u)) := rfl
      have ha_symm (u : L ⊗[k] H₀) : a.symm u = φ₂ (eψ.symm (φ₁.symm u)) := rfl
      rw [TauCeti.NonabelianH1.mk_eq_mk_iff]
      refine ⟨a, fun σ ↦ BialgEquiv.ext fun w ↦ ?_⟩
      have hcomm (z : L ⊗[k] F₂.carrier) :
          scalarGalHom σ (eψ z) = eψ (scalarGalHom σ z) := by
        induction z using TensorProduct.inductionOn with
        | tmul b h => simp [eψ]
        | add x y hx hy => simp [map_add, hx, hy]
      simp only [cocycleOfTriv_apply, bialgAut_mul_apply, bialgAut_inv_apply,
        galSmul_bialgAut_apply]
      rw [ha_symm, ha_apply, scalarGalHom_inv_self, BialgEquiv.symm_apply_apply,
        BialgEquiv.symm_apply_apply, hcomm, BialgEquiv.symm_apply_apply])

/-- **Speiser Galois descent for commutative Hopf algebras**: for any finite Galois field
extension `L / k` and reference commutative Hopf `k`-algebra `H₀`, `k`-bialgebra isomorphism
classes of `L/k`-forms of `H₀` correspond bijectively to `H¹(Gal(L/k), Aut_{L-bialg}(L ⊗[k] H₀))`
under the semilinear Galois conjugation action, preserving the basepoint `1`. -/
noncomputable def galoisFormClassEquivNonabelianH1 (k L H₀ : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀] :
    GaloisFormClass k L H₀ ≃
      TauCeti.NonabelianH1 (L ≃ₐ[k] L) ((L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀)) :=
  Equiv.ofBijective (galoisFormClassToH1 k L H₀)
    ⟨fun x₁ x₂ hEq ↦ by
      classical
      obtain ⟨F₁, rfl⟩ := GaloisFormClass.exists_rep x₁
      obtain ⟨F₂, rfl⟩ := GaloisFormClass.exists_rep x₂
      let φ₁ := ((isGaloisForm_iff k L H₀ F₁.carrier).mp F₁.isGaloisForm).some
      let φ₂ := ((isGaloisForm_iff k L H₀ F₂.carrier).mp F₂.isGaloisForm).some
      obtain ⟨a, ha⟩ := TauCeti.NonabelianH1.mk_eq_mk_iff.mp hEq
      exact GaloisFormClass.mk_eq_mk_iff.mpr
        ⟨((carrierEquivTwistedOfTriv F₁ φ₁).trans (twistedEquivOfCohomologous a ha)).trans
          (carrierEquivTwistedOfTriv F₂ φ₂).symm⟩,
     fun q ↦ by
      classical
      obtain ⟨c, rfl⟩ := TauCeti.NonabelianH1.mk_surjective q
      let F := galoisFormOfCocycle c
      refine ⟨GaloisFormClass.mk F, ?_⟩
      let φ := ((isGaloisForm_iff k L H₀ F.carrier).mp F.isGaloisForm).some
      let ψ : (L ⊗[k] F.carrier) ≃ₐc[L] (L ⊗[k] H₀) := twistedBaseChangeBialgEquiv c
      let a : (L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀) := ψ.symm.trans φ
      have ha_apply (u : L ⊗[k] H₀) : a u = φ (ψ.symm u) := rfl
      have ha_symm (u : L ⊗[k] H₀) : a.symm u = ψ (φ.symm u) := rfl
      change TauCeti.NonabelianH1.mk (cocycleOfTriv φ) = TauCeti.NonabelianH1.mk c
      rw [TauCeti.NonabelianH1.mk_eq_mk_iff]
      refine ⟨a, fun σ ↦ BialgEquiv.ext fun w ↦ ?_⟩
      have hψ : cocycleOfTriv ψ σ w = c σ w := by
        have htw := twistedBaseChangeAlgEquiv_scalarGalHom c σ (ψ.symm (scalarGalHom σ⁻¹ w))
        have happ : twistedBaseChangeAlgEquiv c (ψ.symm (scalarGalHom σ⁻¹ w)) =
            scalarGalHom σ⁻¹ w := ψ.apply_symm_apply (scalarGalHom σ⁻¹ w)
        change twistedBaseChangeAlgEquiv c (scalarGalHom σ (ψ.symm (scalarGalHom σ⁻¹ w))) = c σ w
        rw [htw, happ, scalarGalHom_self_inv]
      rw [← hψ]
      simp only [cocycleOfTriv_apply, bialgAut_mul_apply, bialgAut_inv_apply,
        galSmul_bialgAut_apply]
      rw [ha_symm, ha_apply, scalarGalHom_inv_self, BialgEquiv.symm_apply_apply,
        BialgEquiv.symm_apply_apply]⟩

/-- Speiser Galois descent carries the split class `1` to the trivial cohomology class `1`. -/
@[simp, grind =]
theorem galoisFormClassEquivNonabelianH1_one (k L H₀ : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀] :
    galoisFormClassEquivNonabelianH1 k L H₀ 1 = 1 := by
  classical
  let φ : (L ⊗[k] H₀) ≃ₐc[L] (L ⊗[k] H₀) :=
    ((isGaloisForm_iff k L H₀ (GaloisForm.trivial k L H₀).carrier).mp
      (GaloisForm.trivial k L H₀).isGaloisForm).some
  change TauCeti.NonabelianH1.mk (cocycleOfTriv φ) = 1
  rw [TauCeti.NonabelianH1.mk_eq_one_iff]
  refine ⟨φ.symm, fun σ ↦ BialgEquiv.ext fun w ↦ ?_⟩
  simp only [cocycleOfTriv_apply, bialgAut_mul_apply, bialgAut_inv_apply, galSmul_bialgAut_apply]
  rfl

/-- Inverse Speiser Galois descent carries the trivial cohomology class `1` to `1`. -/
@[simp, grind =]
theorem galoisFormClassEquivNonabelianH1_symm_one (k L H₀ : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [CommRing H₀] [HopfAlgebra k H₀] :
    (galoisFormClassEquivNonabelianH1 k L H₀).symm 1 = 1 :=
  (galoisFormClassEquivNonabelianH1 k L H₀).injective (by simp)

end SpeiserDescent

/-! ### 2. Anisotropic Group Schemes, Cocharacter Bridges, and Circle/Constant Witnesses -/

section AnisotropicGroupSection

/-- An affine group scheme `Spec H` over a commutative ring `R` is **anisotropic** over `R` when
every `R`-cocharacter `𝔾_{m, R} → Spec H` (equivalently every `R`-bialgebra homomorphism
`H →ₐc[R] LaurentPolynomial R`) is trivial. -/
def IsAnisotropicGroup (R : Type*) (H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] : Prop :=
  Subsingleton (H →ₐc[R] LaurentPolynomial R)

theorem isAnisotropicGroup_def (R : Type*) (H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] :
    IsAnisotropicGroup R H ↔ Subsingleton (H →ₐc[R] LaurentPolynomial R) := Iff.rfl

@[simp, grind =]
theorem isAnisotropicGroup_iff (R : Type*) (H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] :
    IsAnisotropicGroup R H ↔ Subsingleton (H →ₐc[R] LaurentPolynomial R) := Iff.rfl

/-- The trivial `R`-cocharacter `H →ₐc[R] LaurentPolynomial R` factoring through the counit. -/
noncomputable def trivialCocharacter (R H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] :
    H →ₐc[R] LaurentPolynomial R :=
  (Bialgebra.unitBialgHom R (LaurentPolynomial R)).comp (Bialgebra.counitBialgHom R H)

@[simp, grind =]
theorem trivialCocharacter_apply (R H : Type*) [CommRing R] [CommRing H] [Bialgebra R H] (h : H) :
    trivialCocharacter R H h =
      algebraMap R (LaurentPolynomial R) (Coalgebra.counit (R := R) h) := by rfl

/-- `IsAnisotropicGroup R H` holds iff every `R`-bialgebra map `H →ₐc[R] LaurentPolynomial R`
equals `trivialCocharacter R H`. -/
theorem isAnisotropicGroup_iff_forall_eq_trivialCocharacter (R H : Type*) [CommRing R]
    [CommRing H] [Bialgebra R H] :
    IsAnisotropicGroup R H ↔ ∀ φ : H →ₐc[R] LaurentPolynomial R, φ = trivialCocharacter R H :=
  subsingleton_iff_forall_eq (trivialCocharacter R H)

/-- Invariance of `IsAnisotropicGroup` under `R`-bialgebra equivalence. -/
theorem isAnisotropicGroup_congr {R H₁ H₂ : Type*} [CommRing R] [CommRing H₁] [Bialgebra R H₁]
    [CommRing H₂] [Bialgebra R H₂] (e : H₁ ≃ₐc[R] H₂) :
    IsAnisotropicGroup R H₁ ↔ IsAnisotropicGroup R H₂ :=
  Equiv.subsingleton_congr
    { toFun := fun φ ↦ φ.comp e.symm.toBialgHom
      invFun := fun ψ ↦ ψ.comp e.toBialgHom
      left_inv := fun φ ↦ BialgHom.ext fun x ↦ by simp
      right_inv := fun ψ ↦ BialgHom.ext fun y ↦ by simp }

/-- Over an integral domain `R`, the diagonalizable group `Spec R[M]` of an abelian group `M` is
anisotropic iff `Hom(M, ℤ)` is trivial. -/
theorem isAnisotropicGroup_addMonoidAlgebra_iff (R M : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup M] :
    IsAnisotropicGroup R (AddMonoidAlgebra R M) ↔ Subsingleton (M →+ ℤ) :=
  (Equiv.subsingleton_congr (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := R)
    (G := M) (H := ℤ))).symm

/-- Negative witness: over any nontrivial commutative ring `k`, the multiplicative group `𝔾_{m, k}`
(`LaurentPolynomial k`) is **not** anisotropic (`id ≠ trivialCocharacter`). -/
theorem not_isAnisotropicGroup_laurentPolynomial (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsAnisotropicGroup k (LaurentPolynomial k) := by
  rw [isAnisotropicGroup_iff_forall_eq_trivialCocharacter]
  intro hall
  have hEq := congrArg (fun φ : LaurentPolynomial k →ₐc[k] LaurentPolynomial k ↦
    (φ (LaurentPolynomial.T 1)).coeff 1) (hall (BialgHom.id k (LaurentPolynomial k)))
  simp only [BialgHom.id_apply, LaurentPolynomial.T_apply, ↓reduceIte, trivialCocharacter_apply,
    ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply, one_ne_zero] at hEq

/-- Positive witness 1: over any integral domain `k`, the finite constant group scheme
`Spec (TauCeti.ConstantGroup.coordinateRing k Γ)` of any finite group `Γ` is anisotropic. -/
theorem isAnisotropicGroup_constantGroup_coordinateRing (k Γ : Type*) [CommRing k] [IsDomain k]
    [Group Γ] [Finite Γ] :
    IsAnisotropicGroup k (TauCeti.ConstantGroup.coordinateRing k Γ) := by
  classical
  cases nonempty_fintype Γ
  rw [isAnisotropicGroup_iff_forall_eq_trivialCocharacter]
  intro φ
  apply BialgHom.coe_toAlgHom_injective
  apply AlgHom.ext; intro f
  have hsum : f = ∑ g : Γ, TauCeti.ConstantGroup.functionAlgEquiv k Γ f g •
      TauCeti.ConstantGroup.delta k Γ g := by
    apply (TauCeti.ConstantGroup.functionAlgEquiv k Γ).injective
    ext h
    simp only [map_sum, map_smul, TauCeti.ConstantGroup.functionAlgEquiv_delta,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower]
  congr 1
  let δ := TauCeti.ConstantGroup.delta k Γ g
  change φ δ = trivialCocharacter k _ δ
  have hidem : δ * δ = δ := by
    apply (TauCeti.ConstantGroup.functionAlgEquiv k Γ).injective
    ext h; simp [δ]
  have hp_idem : φ δ * φ δ = φ δ := by rw [← map_mul, hidem]
  have hzero_or_one : φ δ = 0 ∨ φ δ = 1 :=
    (mul_eq_zero.mp (by rw [mul_sub, mul_one, hp_idem, sub_self])).imp id sub_eq_zero.mp
  have hcounit := CoalgHomClass.counit_comp_apply φ δ
  rcases hzero_or_one with h0 | h1
  · rw [h0] at hcounit ⊢; rw [map_zero] at hcounit; simp [← hcounit]
  · rw [h1] at hcounit ⊢; rw [Bialgebra.counit_one] at hcounit; simp [← hcounit]

private lemma conjAe_ne_one : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := fun h ↦ by
  have hi := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ ↦ (f Complex.I).im) h
  simp at hi; linarith

private lemma real_gal_eq_one_or_conj (γ : ℂ ≃ₐ[ℝ] ℂ) : γ = 1 ∨ γ = Complex.conjAe :=
  (Complex.real_algHom_eq_id_or_conj γ.toAlgHom).imp
    (fun h ↦ AlgEquiv.coe_toAlgHom_injective (h.trans AlgEquiv.refl_toAlgHom.symm))
    (fun h ↦ AlgEquiv.coe_toAlgHom_injective h)

/-- Inversion action of `Gal(ℂ/ℝ)` on the character lattice `ℤ` of the real norm-one circle torus:
`1 ↦ id`, `conj ↦ -id`. -/
noncomputable def realCircleCharacterRep : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ where
  toFun σ := by classical exact if σ = 1 then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hsq : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) := AlgEquiv.ext fun _ ↦ by simp
    rcases real_gal_eq_one_or_conj σ with rfl | rfl <;>
      rcases real_gal_eq_one_or_conj τ with rfl | rfl <;> simp [conjAe_ne_one, hsq]

/-- Coordinate Hopf algebra over `ℝ` of the norm-one real circle torus `U(1)_ℝ`, constructed by
Galois descent of `ℂ[ℤ]` under complex conjugation and character inversion. -/
abbrev realCircleHopfAlgebra : Type :=
  TauCeti.GaloisDescent.groupAlgebraInvariants realCircleCharacterRep

/-- Canonical `ℂ`-bialgebra splitting equivalence `(ℂ ⊗[ℝ] realCircleHopfAlgebra) ≃ₐc[ℂ]
(ℂ ⊗[ℝ] LaurentPolynomial ℝ)`. -/
noncomputable def realCircleBaseChangeBialgEquiv :
    (ℂ ⊗[ℝ] realCircleHopfAlgebra) ≃ₐc[ℂ] (ℂ ⊗[ℝ] LaurentPolynomial ℝ) :=
  ((TauCeti.GaloisDescent.groupAlgebraInvariantsBaseChangeBialgEquiv realCircleCharacterRep).trans
    (MonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := Multiplicative ℤ)).symm).trans
      (baseChangeBialgEquiv ℂ (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ).symm)

/-- `realCircleHopfAlgebra` is a `ℂ/ℝ`-Galois form of `LaurentPolynomial ℝ` (`𝔾_{m, ℝ}`). -/
theorem isGaloisForm_realCircleHopfAlgebra :
    IsGaloisForm ℝ ℂ (LaurentPolynomial ℝ) realCircleHopfAlgebra :=
  ⟨realCircleBaseChangeBialgEquiv⟩

/-- After scalar extension to `ℂ`, `realCircleHopfAlgebra` splits as `𝔾_{m, ℂ}` and is therefore
**not** anisotropic over `ℂ`. -/
theorem not_isAnisotropicGroup_baseChange_realCircleHopfAlgebra :
    ¬ IsAnisotropicGroup ℂ (ℂ ⊗[ℝ] realCircleHopfAlgebra) := by
  let e : (ℂ ⊗[ℝ] realCircleHopfAlgebra) ≃ₐc[ℂ] LaurentPolynomial ℂ :=
    (TauCeti.GaloisDescent.groupAlgebraInvariantsBaseChangeBialgEquiv realCircleCharacterRep).trans
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℂ ℂ ℤ).symm
  rw [isAnisotropicGroup_congr e]
  exact not_isAnisotropicGroup_laurentPolynomial ℂ

/-- Positive witness 2: the norm-one real circle Hopf algebra `realCircleHopfAlgebra` (`U(1)_ℝ`)
is anisotropic over `ℝ`. -/
theorem isAnisotropicGroup_realCircleHopfAlgebra :
    IsAnisotropicGroup ℝ realCircleHopfAlgebra := by
  rw [isAnisotropicGroup_iff_forall_eq_trivialCocharacter]
  intro φ
  let eSrc := TauCeti.GaloisDescent.groupAlgebraInvariantsBaseChangeBialgEquiv
    realCircleCharacterRep
  let eC := AddMonoidAlgebra.toMultiplicativeBialgEquiv ℂ ℂ ℤ
  let eTgt : (ℂ ⊗[ℝ] LaurentPolynomial ℝ) ≃ₐc[ℂ] LaurentPolynomial ℂ :=
    (baseChangeBialgEquiv ℂ (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ)).trans
      ((MonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ (G := Multiplicative ℤ)).trans eC.symm)
  have hsingle_eTgt (k : ℤ) (r : ℝ) :
      eTgt (1 ⊗ₜ[ℝ] AddMonoidAlgebra.single k r) =
        AddMonoidAlgebra.single k (algebraMap ℝ ℂ r) := by
    change eC.symm (MonoidAlgebra.scalarTensorBialgEquiv ℝ ℂ
      (1 ⊗ₜ[ℝ] AddMonoidAlgebra.toMultiplicativeBialgEquiv ℝ ℝ ℤ
        (AddMonoidAlgebra.single k r))) = _
    rw [AddMonoidAlgebra.toMultiplicativeBialgEquiv_single,
      MonoidAlgebra.scalarTensorBialgEquiv_tmul, MonoidAlgebra.mapAlgHom_single,
      Algebra.ofId_apply, one_smul]
    exact AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single _ _
  let φC : (ℂ ⊗[ℝ] realCircleHopfAlgebra) →ₐc[ℂ] (ℂ ⊗[ℝ] LaurentPolynomial ℝ) :=
    BialgHom.ofAlgHom (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) φ.toAlgHom)
      (by apply Algebra.TensorProduct.ext'; intro c x; simp [Algebra.smul_def])
      (by
        apply Algebra.TensorProduct.ext'; intro c x
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          TensorProduct.comulAlgHom_baseChange]
        have hx : Bialgebra.comulAlgHom ℝ (LaurentPolynomial ℝ) (φ x) =
            Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom
              (Bialgebra.comulAlgHom ℝ realCircleHopfAlgebra x) :=
          (CoalgHomClass.map_comp_comul_apply φ x).symm
        rw [show φ.toAlgHom x = φ x from rfl, hx]
        generalize Bialgebra.comulAlgHom ℝ realCircleHopfAlgebra x = t
        induction t using TensorProduct.inductionOn with
        | tmul u v => simp
        | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv])
  let ψ : LaurentPolynomial ℂ →ₐc[ℂ] LaurentPolynomial ℂ :=
    eTgt.toBialgHom.comp (φC.comp (eSrc.symm.toBialgHom.comp eC.toBialgHom))
  let m : ℤ →+ ℤ := (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := ℂ) (G := ℤ) (H := ℤ)).symm ψ
  have hψ : ψ = AddMonoidAlgebra.mapDomainBialgHom ℂ m := by simp [m]
  have hm0 : m 1 = 0 := by
    let uminus : MonoidAlgebra ℂ (Multiplicative ℤ) :=
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) Complex.I -
        MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) Complex.I
    have hmem : uminus ∈ TauCeti.GaloisDescent.groupAlgebraInvariants realCircleCharacterRep := by
      rw [TauCeti.GaloisDescent.mem_groupAlgebraInvariants_iff]
      intro σ
      rcases real_gal_eq_one_or_conj σ with rfl | rfl
      · simp [uminus]
      · simp [uminus, realCircleCharacterRep, conjAe_ne_one, sub_eq_add_neg, add_comm]
    let x₀ : realCircleHopfAlgebra := ⟨uminus, hmem⟩
    have hψ_uminus : ψ (AddMonoidAlgebra.single 1 Complex.I -
        AddMonoidAlgebra.single (-1) Complex.I) = eTgt (1 ⊗ₜ[ℝ] φ x₀) := by
      have heq1 : eC (AddMonoidAlgebra.single 1 Complex.I -
          AddMonoidAlgebra.single (-1) Complex.I) = uminus := by
        rw [map_sub, AddMonoidAlgebra.toMultiplicativeBialgEquiv_single,
          AddMonoidAlgebra.toMultiplicativeBialgEquiv_single]
      change eTgt (φC (eSrc.symm (eC _))) = _
      rw [heq1, show uminus = (x₀ : MonoidAlgebra ℂ (Multiplicative ℤ)) from rfl,
        TauCeti.GaloisDescent.groupAlgebraInvariantsBaseChangeBialgEquiv_symm_apply
          realCircleCharacterRep x₀]
      rfl
    have hreal_coeff (p : LaurentPolynomial ℝ) (n : ℤ) :
        Complex.im ((eTgt (1 ⊗ₜ[ℝ] p)).coeff n) = 0 := by
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        rw [TensorProduct.tmul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Complex.add_im, hp, hq, add_zero]
      | C_mul_T k r =>
        have hcr : LaurentPolynomial.C r * LaurentPolynomial.T k =
            AddMonoidAlgebra.single k r := by
          rw [← LaurentPolynomial.single_eq_C, LaurentPolynomial.T,
            AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hcr, hsingle_eTgt, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> simp
    have him := hreal_coeff (φ x₀) (m 1)
    rw [← hψ_uminus, hψ, map_sub, AddMonoidAlgebra.mapDomainBialgHom_single,
      AddMonoidAlgebra.mapDomainBialgHom_single, map_neg, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply] at him
    by_cases hneg : -(m 1) = m 1
    · omega
    · simp only [↓reduceIte, hneg, sub_zero, Complex.I_im, one_ne_zero] at him
  have hm_eq : m = 0 := AddMonoidHom.ext_int hm0
  have hψ_triv : ψ = trivialCocharacter ℂ (LaurentPolynomial ℂ) := by
    rw [hψ, hm_eq]
    ext n : 1
    · rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.zero_apply,
        trivialCocharacter_apply, AddMonoidAlgebra.counit_single, Bialgebra.counit_one]
      rfl
    · ext
  apply BialgHom.ext; intro x
  apply Algebra.TensorProduct.includeRight_injective (A := ℂ) (algebraMap ℝ ℂ).injective
  apply eTgt.injective
  have hlhs : eTgt (1 ⊗ₜ[ℝ] φ x) = ψ (eC.symm (x : MonoidAlgebra ℂ (Multiplicative ℤ))) := by
    change eTgt (φC (1 ⊗ₜ[ℝ] x)) =
      eTgt (φC (eSrc.symm (eC (eC.symm (x : MonoidAlgebra ℂ (Multiplicative ℤ))))))
    rw [BialgEquiv.apply_symm_apply,
      TauCeti.GaloisDescent.groupAlgebraInvariantsBaseChangeBialgEquiv_symm_apply
        realCircleCharacterRep x]
  have hrhs : eTgt (1 ⊗ₜ[ℝ] trivialCocharacter ℝ realCircleHopfAlgebra x) =
      trivialCocharacter ℂ (LaurentPolynomial ℂ)
        (eC.symm (x : MonoidAlgebra ℂ (Multiplicative ℤ))) := by
    have hcounit := TauCeti.GaloisDescent.algebraMap_groupAlgebraInvariantsCounit
      realCircleCharacterRep x
    have hc2 := CoalgHomClass.counit_comp_apply eC.symm (x : MonoidAlgebra ℂ (Multiplicative ℤ))
    rw [trivialCocharacter_apply, trivialCocharacter_apply, hc2, ← hcounit]
    exact hsingle_eTgt 0 (Coalgebra.counit (R := ℝ) x)
  change eTgt (1 ⊗ₜ[ℝ] φ x) = eTgt (1 ⊗ₜ[ℝ] trivialCocharacter ℝ realCircleHopfAlgebra x)
  rw [hlhs, hψ_triv, hrhs]

/-- Bundled `ℂ/ℝ`-Galois form of `LaurentPolynomial ℝ` (`𝔾_{m, ℝ}`) represented by `U(1)_ℝ`. -/
noncomputable def realCircleGaloisForm : GaloisForm ℝ ℂ (LaurentPolynomial ℝ) where
  carrier := realCircleHopfAlgebra
  isGaloisForm := isGaloisForm_realCircleHopfAlgebra

/-- Non-vacuity of `GaloisFormClass` and `galoisFormClassEquivNonabelianH1`: the real circle
`U(1)_ℝ` defines a non-split `ℂ/ℝ`-form class (`≠ 1`) of `𝔾_{m, ℝ}`, and its Speiser cohomology
class in `NonabelianH1` is non-trivial. -/
theorem galoisFormClass_realCircleHopfAlgebra_ne_one :
    GaloisFormClass.mk realCircleGaloisForm ≠ 1 ∧
      galoisFormClassEquivNonabelianH1 ℝ ℂ (LaurentPolynomial ℝ)
        (GaloisFormClass.mk realCircleGaloisForm) ≠ 1 := by
  have hne : GaloisFormClass.mk realCircleGaloisForm ≠ 1 := fun h1 ↦ by
    obtain ⟨e⟩ := GaloisFormClass.mk_eq_one_iff.mp h1
    exact not_isAnisotropicGroup_laurentPolynomial ℝ
      ((isAnisotropicGroup_congr e).mp isAnisotropicGroup_realCircleHopfAlgebra)
  refine ⟨hne, fun h1 ↦ hne ?_⟩
  apply (galoisFormClassEquivNonabelianH1 ℝ ℂ (LaurentPolynomial ℝ)).injective
  rwa [galoisFormClassEquivNonabelianH1_one]

end AnisotropicGroupSection

end HopfAlgebra
