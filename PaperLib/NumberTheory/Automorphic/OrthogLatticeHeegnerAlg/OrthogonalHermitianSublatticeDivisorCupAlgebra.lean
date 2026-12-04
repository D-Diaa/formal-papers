module

public import PaperLib.NumberTheory.Automorphic.Factor
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Signature

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Orthogonal and Hermitian Sublattice Filtrations and Special-Cycle Cup Algebras

Equivariant automorphy-cocycle pullback and tensor/Chern-weight algebra on symmetric domains,
positive-definite sublattice codimension filtrations for signature-`(n, 2)` orthogonal lattices
and signature-`(m, 1)` Hermitian lattices under the discriminant kernel, Kudla–Millson special
cycle combinatorics `Z(T, μ)` with transversal Gram-block intersection and tautological Hodge-line
restriction, and an explicit signature-`(2, 2)` product realization on `U ⊕ U` and `ℍ × ℍ`.

All proofs use standard Lean axioms without custom axioms or external pillars.

## Main declarations

- Section 1: `pullbackAutomorphyFactor`, `weightedFactorProduct`, `ProdDomain`,
  `prodAutomorphyFactor`, `equivariantFactorBundle_chernWeight_pullback`.
- Section 2: `IsOrthogonalSignatureNTwo`, `tupleGramMatrix`, `tupleOrthogonal`, `IsPosDefTuple`,
  `HermitianSublattice`, `orthogonalPositiveSublattice_codimFiltration`.
- Section 3: `specialCycleTupleSet`, `blockGramMatrix`, `SpecialCycleAlgebra`, `kudlaMillsonProd`,
  `kudlaMillsonIntersection_gramSplit_additivity`.
- Section 4: `sigTwoTwoLattice`, `upperHalfPlaneProdAutomorphyFactor`, `posDefSymmetricCone`,
  `signatureTwoTwo_deligneCone_witness`.
-/

public section

open scoped Matrix MatrixGroups UpperHalfPlane

namespace NumberTheory.DeligneTorusConeLattice

/-! ### Section 1: Equivariant Automorphy-Cocycle Pullback and Chern-Weight Algebra -/

section PullbackAlgebra
variable {G₁ X₁ G₂ X₂ M : Type*} [Monoid G₁] [MulAction G₁ X₁] [Monoid G₂] [MulAction G₂ X₂]
  (φ : G₁ →* G₂) (ι : X₁ → X₂) (hι : ∀ (g : G₁) (x : X₁), ι (g • x) = φ g • ι x)

/-- Equivariant pullback of a bundled automorphy factor along `(φ : G₁ →* G₂, ι : X₁ → X₂)`. -/
def pullbackAutomorphyFactor [Monoid M] (j : AutomorphyFactor G₂ X₂ M) : AutomorphyFactor G₁ X₁ M :=
  j.pullback φ ι hι
/-- Definitional unfolding of `pullbackAutomorphyFactor`. -/
theorem pullbackAutomorphyFactor_def [Monoid M] (j : AutomorphyFactor G₂ X₂ M) :
    pullbackAutomorphyFactor φ ι hι j = j.pullback φ ι hι := by rfl
/-- Pointwise evaluation of `pullbackAutomorphyFactor` at `(g, x)`. -/
@[simp, grind =] theorem pullbackAutomorphyFactor_apply [Monoid M] (j : AutomorphyFactor G₂ X₂ M)
    (g : G₁) (x : X₁) : pullbackAutomorphyFactor φ ι hι j g x = j (φ g) (ι x) := by
  rw [pullbackAutomorphyFactor_def, AutomorphyFactor.pullback_apply]
/-- Pulling back the trivial automorphy factor `1` yields `1`. -/
@[simp] theorem pullbackAutomorphyFactor_one [Monoid M] :
    pullbackAutomorphyFactor φ ι hι (1 : AutomorphyFactor G₂ X₂ M) = 1 := by ext g x; simp
/-- Pullback of automorphy factors commutes with pointwise multiplication. -/
@[simp] theorem pullbackAutomorphyFactor_mul [CommGroup M] (j₁ j₂ : AutomorphyFactor G₂ X₂ M) :
    pullbackAutomorphyFactor φ ι hι (j₁ * j₂) =
      pullbackAutomorphyFactor φ ι hι j₁ * pullbackAutomorphyFactor φ ι hι j₂ := by ext g x; simp
/-- Pullback of automorphy factors commutes with integer powers `j ^ k`. -/
@[simp] theorem pullbackAutomorphyFactor_zpow [CommGroup M] (j : AutomorphyFactor G₂ X₂ M)
    (k : ℤ) : pullbackAutomorphyFactor φ ι hι (j ^ k) =
      (pullbackAutomorphyFactor φ ι hι j) ^ k := by
  ext g x; simp
/-- Bundled group homomorphism pulling back automorphy factors along an equivariant map. -/
def pullbackAutomorphyFactorHom [CommGroup M] :
    AutomorphyFactor G₂ X₂ M →* AutomorphyFactor G₁ X₁ M where
  toFun := pullbackAutomorphyFactor φ ι hι
  map_one' := pullbackAutomorphyFactor_one φ ι hι
  map_mul' := pullbackAutomorphyFactor_mul φ ι hι
/-- Pullback of a coboundary `δ η` is the coboundary of the pulled-back frame `η ∘ ι`. -/
theorem pullbackAutomorphyFactor_coboundary [CommGroup M] (η : X₂ → M) :
    pullbackAutomorphyFactor φ ι hι (AutomorphyFactor.automorphyCoboundary η) =
      AutomorphyFactor.automorphyCoboundary (η ∘ ι) := by
  ext g x; simp only [pullbackAutomorphyFactor_apply, AutomorphyFactor.automorphyCoboundary_apply,
    Function.comp_apply, hι]
/-- Equivariant pullback preserves cohomological equivalence `AutomorphyFactor.IsCohomologous`. -/
theorem isCohomologous_pullbackAutomorphyFactor [CommGroup M] {j₁ j₂ : AutomorphyFactor G₂ X₂ M}
    (h : AutomorphyFactor.IsCohomologous j₁ j₂) :
    AutomorphyFactor.IsCohomologous (pullbackAutomorphyFactor φ ι hι j₁)
      (pullbackAutomorphyFactor φ ι hι j₂) := by
  obtain ⟨η, hη⟩ := AutomorphyFactor.isCohomologous_iff.mp h
  rw [AutomorphyFactor.isCohomologous_iff]; refine ⟨η ∘ ι, fun g x ↦ ?_⟩
  simpa only [pullbackAutomorphyFactor_apply, AutomorphyFactor.automorphyCoboundary_apply,
    Function.comp_apply, hι] using hη (φ g) (ι x)
end PullbackAlgebra

section PullbackFunctorial
variable {G₁ X₁ G₂ X₂ M : Type*} [Monoid G₁] [MulAction G₁ X₁] [Monoid G₂] [MulAction G₂ X₂]
/-- Pulling back along the identity equivariant map `(id, id)` leaves `j` unchanged. -/
@[simp] theorem pullbackAutomorphyFactor_id [Monoid M] (j : AutomorphyFactor G₁ X₁ M) :
    pullbackAutomorphyFactor (MonoidHom.id G₁) id (fun _ _ ↦ rfl) j = j := by ext g x; simp
/-- Functoriality of `pullbackAutomorphyFactor` under composition of equivariant maps. -/
theorem pullbackAutomorphyFactor_comp [Monoid M] {G₃ X₃ : Type*} [Monoid G₃] [MulAction G₃ X₃]
    (φ₁ : G₁ →* G₂) (ι₁ : X₁ → X₂) (hι₁ : ∀ g x, ι₁ (g • x) = φ₁ g • ι₁ x)
    (φ₂ : G₂ →* G₃) (ι₂ : X₂ → X₃) (hι₂ : ∀ g x, ι₂ (g • x) = φ₂ g • ι₂ x)
    (j : AutomorphyFactor G₃ X₃ M) :
    pullbackAutomorphyFactor φ₁ ι₁ hι₁ (pullbackAutomorphyFactor φ₂ ι₂ hι₂ j) =
      pullbackAutomorphyFactor (φ₂.comp φ₁) (ι₂ ∘ ι₁)
        (fun g x ↦ by simp only [Function.comp_apply, MonoidHom.comp_apply, hι₁, hι₂]) j := by
  ext g x; simp
/-- Graded tensor-weight product `j₁ ^ k₁ * j₂ ^ k₂` of two scalar automorphy factors. -/
def weightedFactorProduct {G X : Type*} [Monoid G] [MulAction G X] [CommGroup M]
    (j₁ j₂ : AutomorphyFactor G X M) (k₁ k₂ : ℤ) : AutomorphyFactor G X M := j₁ ^ k₁ * j₂ ^ k₂
/-- Definitional unfolding of `weightedFactorProduct`. -/
theorem weightedFactorProduct_def {G X : Type*} [Monoid G] [MulAction G X] [CommGroup M]
    (j₁ j₂ : AutomorphyFactor G X M) (k₁ k₂ : ℤ) :
    weightedFactorProduct j₁ j₂ k₁ k₂ = j₁ ^ k₁ * j₂ ^ k₂ := by rfl
/-- Pointwise evaluation of `weightedFactorProduct`. -/
@[simp, grind =] theorem weightedFactorProduct_apply {G X : Type*} [Monoid G] [MulAction G X]
    [CommGroup M] (j₁ j₂ : AutomorphyFactor G X M) (k₁ k₂ : ℤ) (g : G) (x : X) :
    weightedFactorProduct j₁ j₂ k₁ k₂ g x = j₁ g x ^ k₁ * j₂ g x ^ k₂ := by
  simp only [weightedFactorProduct_def, AutomorphyFactor.mul_apply, AutomorphyFactor.zpow_apply]
/-- Weight additivity for equal base factors: `j ^ k₁ * j ^ k₂ = j ^ (k₁ + k₂)`. -/
theorem weightedFactorProduct_self {G X : Type*} [Monoid G] [MulAction G X] [CommGroup M]
    (j : AutomorphyFactor G X M) (k₁ k₂ : ℤ) :
    weightedFactorProduct j j k₁ k₂ = j ^ (k₁ + k₂) := by rw [weightedFactorProduct_def, zpow_add]
/-- Pullback commutes with the graded tensor-weight product `weightedFactorProduct`. -/
theorem pullbackAutomorphyFactor_weightedFactorProduct [CommGroup M] (φ : G₁ →* G₂) (ι : X₁ → X₂)
    (hι : ∀ g x, ι (g • x) = φ g • ι x) (j₁ j₂ : AutomorphyFactor G₂ X₂ M) (k₁ k₂ : ℤ) :
    pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁ j₂ k₁ k₂) =
      weightedFactorProduct (pullbackAutomorphyFactor φ ι hι j₁)
        (pullbackAutomorphyFactor φ ι hι j₂) k₁ k₂ := by ext g x; simp
/-- Cohomological equivalence is preserved under graded tensor-weight products. -/
theorem isCohomologous_weightedFactorProduct {G X : Type*} [Monoid G] [MulAction G X] [CommGroup M]
    {j₁ j₁' j₂ j₂' : AutomorphyFactor G X M}
    (h₁ : AutomorphyFactor.IsCohomologous j₁ j₁') (h₂ : AutomorphyFactor.IsCohomologous j₂ j₂')
    (k₁ k₂ : ℤ) :
    AutomorphyFactor.IsCohomologous (weightedFactorProduct j₁ j₂ k₁ k₂)
      (weightedFactorProduct j₁' j₂' k₁ k₂) := by
  obtain ⟨η₁, hη₁⟩ := AutomorphyFactor.isCohomologous_iff.mp h₁
  obtain ⟨η₂, hη₂⟩ := AutomorphyFactor.isCohomologous_iff.mp h₂
  rw [AutomorphyFactor.isCohomologous_iff]; refine ⟨fun x ↦ η₁ x ^ k₁ * η₂ x ^ k₂, fun g x ↦ ?_⟩
  simp only [weightedFactorProduct_apply, AutomorphyFactor.automorphyCoboundary_apply,
    hη₁ g x, hη₂ g x, mul_zpow, inv_zpow, mul_inv]; ac_rfl
end PullbackFunctorial

section StabilizerAndSlash
variable {G₁ X₁ G₂ X₂ M : Type*} [Group G₁] [MulAction G₁ X₁] [Group G₂] [MulAction G₂ X₂]
  (φ : G₁ →* G₂) (ι : X₁ → X₂) (hι : ∀ (g : G₁) (x : X₁), ι (g • x) = φ g • ι x)

/-- Induced group homomorphism `Stab_{G₁}(x₀) →* Stab_{G₂}(ι x₀)` from an equivariant map. -/
def stabilizerMapOfEquivariant (x₀ : X₁) :
    MulAction.stabilizer G₁ x₀ →* MulAction.stabilizer G₂ (ι x₀) where
  toFun u := ⟨φ u.1, by
    rw [MulAction.mem_stabilizer_iff, ← hι, MulAction.mem_stabilizer_iff.mp u.2]⟩
  map_one' := by ext; exact map_one φ
  map_mul' u v := by ext; exact map_mul φ u.1 v.1
/-- Underlying group element of `stabilizerMapOfEquivariant φ ι hι x₀ u`. -/
@[simp, grind =] theorem coe_stabilizerMapOfEquivariant (x₀ : X₁)
    (u : MulAction.stabilizer G₁ x₀) : (stabilizerMapOfEquivariant φ ι hι x₀ u : G₂) = φ u.1 := by
  rfl
/-- Stabilizer Chern character of a pulled-back factor equals composition with stabilizer map. -/
theorem stabilizerChar_pullbackAutomorphyFactor [Monoid M] (j : AutomorphyFactor G₂ X₂ M)
    (x₀ : X₁) : (pullbackAutomorphyFactor φ ι hι j).stabilizerChar x₀ =
      (j.stabilizerChar (ι x₀)).comp (stabilizerMapOfEquivariant φ ι hι x₀) := by
  ext u; simp [AutomorphyFactor.stabilizerChar_apply, pullbackAutomorphyFactor_apply]
/-- Pullback of automorphy factors intertwines `AutomorphyFactor.slashLinearMap` on `f ∘ ι`. -/
theorem slashLinearMap_pullback_comp {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (j : AutomorphyFactor G₂ X₂ Rˣ) (k : ℤ) (g : G₁) (f : X₂ → V) :
    (pullbackAutomorphyFactor φ ι hι j).slashLinearMap k g (f ∘ ι) =
      (j.slashLinearMap k (φ g) f) ∘ ι := by
  ext x; simp only [AutomorphyFactor.slashLinearMap_apply, pullbackAutomorphyFactor_apply,
    Function.comp_apply, hι]
/-- Pulling back a classical automorphic section lands in the pulled-back automorphic submodule. -/
theorem classicalAutomorphicSubmodule_pullback_mem {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] (j : AutomorphyFactor G₂ X₂ Rˣ) (Γ₁ : Subgroup G₁)
    (Γ₂ : Subgroup G₂) (hΓ : ∀ γ : Γ₁, φ γ.1 ∈ Γ₂) (ψ₁ : Γ₁ →* Rˣ) (ψ₂ : Γ₂ →* Rˣ)
    (hψ : ∀ γ : Γ₁, ψ₁ γ = ψ₂ ⟨φ γ.1, hΓ γ⟩) (k : ℤ) {f : X₂ → V}
    (hf : f ∈ j.classicalAutomorphicSubmodule Γ₂ ψ₂ k V) :
    f ∘ ι ∈ (pullbackAutomorphyFactor φ ι hι j).classicalAutomorphicSubmodule Γ₁ ψ₁ k V := by
  rw [AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff] at hf ⊢; intro γ
  rw [slashLinearMap_pullback_comp, hψ γ]; ext x; exact congr_fun (hf ⟨φ γ.1, hΓ γ⟩) (ι x)

/-- **Equivariant Factor-Bundle Chern-Weight Pullback Theorem.**
Pulling back automorphy factors along `(φ : G₁ →* G₂, ι : X₁ → X₂)` commutes with tensor-weight
products `j₁ ^ k₁ * j₂ ^ k₂`, preserves `IsCohomologous`, intertwines `slashLinearMap` on
sections `f ∘ ι`, and pulls back the stabilizer Chern character multiplicatively with weight
additivity `k₁ + k₂`. -/
theorem equivariantFactorBundle_chernWeight_pullback {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] (j₁ j₂ : AutomorphyFactor G₂ X₂ Rˣ) (k₁ k₂ : ℤ) (x₀ : X₁) :
    pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁ j₂ k₁ k₂) =
        weightedFactorProduct (pullbackAutomorphyFactor φ ι hι j₁)
          (pullbackAutomorphyFactor φ ι hι j₂) k₁ k₂ ∧
      (∀ j₁' j₂' : AutomorphyFactor G₂ X₂ Rˣ,
        AutomorphyFactor.IsCohomologous j₁ j₁' → AutomorphyFactor.IsCohomologous j₂ j₂' →
        AutomorphyFactor.IsCohomologous
          (pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁ j₂ k₁ k₂))
          (pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁' j₂' k₁ k₂))) ∧
      (∀ (g : G₁) (f : X₂ → V),
        (pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁ j₂ k₁ k₂)).slashLinearMap
          1 g (f ∘ ι) = ((weightedFactorProduct j₁ j₂ k₁ k₂).slashLinearMap 1 (φ g) f) ∘ ι) ∧
      (∀ u : MulAction.stabilizer G₁ x₀,
        (pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁ j₂ k₁ k₂)).stabilizerChar
          x₀ u = j₁.stabilizerChar (ι x₀) (stabilizerMapOfEquivariant φ ι hι x₀ u) ^ k₁ *
            j₂.stabilizerChar (ι x₀) (stabilizerMapOfEquivariant φ ι hι x₀ u) ^ k₂) ∧
      (∀ u : MulAction.stabilizer G₁ x₀,
        (pullbackAutomorphyFactor φ ι hι (weightedFactorProduct j₁ j₁ k₁ k₂)).stabilizerChar
          x₀ u = j₁.stabilizerChar (ι x₀) (stabilizerMapOfEquivariant φ ι hι x₀ u) ^ (k₁ +
            k₂)) := by
  refine ⟨pullbackAutomorphyFactor_weightedFactorProduct φ ι hι j₁ j₂ k₁ k₂,
    fun j₁' j₂' h₁ h₂ ↦ isCohomologous_pullbackAutomorphyFactor φ ι hι
      (isCohomologous_weightedFactorProduct h₁ h₂ k₁ k₂),
    fun g f ↦ slashLinearMap_pullback_comp φ ι hι (weightedFactorProduct j₁ j₂ k₁ k₂) 1 g f,
    fun u ↦ by simp [AutomorphyFactor.stabilizerChar_apply, pullbackAutomorphyFactor_apply,
      weightedFactorProduct_apply],
    fun u ↦ by rw [weightedFactorProduct_self, pullbackAutomorphyFactor_zpow,
      AutomorphyFactor.stabilizerChar_zpow]; simp [AutomorphyFactor.stabilizerChar_apply,
        pullbackAutomorphyFactor_apply]⟩
end StabilizerAndSlash

section ProductAndDiagonal
/-- Product domain carrying the componentwise `G₁ × G₂`-action without clashing with `Prod`. -/
@[ext] structure ProdDomain (X₁ X₂ : Type*) where
  /-- First domain coordinate. -/
  fst : X₁
  /-- Second domain coordinate. -/
  snd : X₂
/-- Componentwise scalar multiplication of `G₁ × G₂` on `ProdDomain X₁ X₂`. -/
instance instSMulProdDomain {G₁ X₁ G₂ X₂ : Type*} [SMul G₁ X₁] [SMul G₂ X₂] :
    SMul (G₁ × G₂) (ProdDomain X₁ X₂) where
  smul g x := ⟨g.1 • x.fst, g.2 • x.snd⟩
/-- First coordinate of componentwise `SMul` on `ProdDomain`. -/
@[simp, grind =] theorem prodDomain_smul_fst {G₁ X₁ G₂ X₂ : Type*} [SMul G₁ X₁] [SMul G₂ X₂]
    (g : G₁ × G₂) (x : ProdDomain X₁ X₂) : (g • x).fst = g.1 • x.fst := by rfl
/-- Second coordinate of componentwise `SMul` on `ProdDomain`. -/
@[simp, grind =] theorem prodDomain_smul_snd {G₁ X₁ G₂ X₂ : Type*} [SMul G₁ X₁] [SMul G₂ X₂]
    (g : G₁ × G₂) (x : ProdDomain X₁ X₂) : (g • x).snd = g.2 • x.snd := by rfl
/-- Componentwise `MulAction` of `G₁ × G₂` on `ProdDomain X₁ X₂`. -/
instance instMulActionProdDomain {G₁ X₁ G₂ X₂ : Type*} [Monoid G₁] [MulAction G₁ X₁]
    [Monoid G₂] [MulAction G₂ X₂] : MulAction (G₁ × G₂) (ProdDomain X₁ X₂) where
  one_smul x := by ext <;> simp
  mul_smul g h x := by ext <;> simp [mul_smul]
/-- Diagonal embedding `x ↦ ⟨x, x⟩` into `ProdDomain X X`. -/
def ProdDomain.diag {X : Type*} (x : X) : ProdDomain X X := ⟨x, x⟩
/-- First coordinate of `ProdDomain.diag`. -/
@[simp, grind =] theorem ProdDomain.diag_fst {X : Type*} (x : X) :
    (ProdDomain.diag x).fst = x := by rfl
/-- Second coordinate of `ProdDomain.diag`. -/
@[simp, grind =] theorem ProdDomain.diag_snd {X : Type*} (x : X) :
    (ProdDomain.diag x).snd = x := by rfl
/-- Diagonal embedding `ProdDomain.diag` is equivariant for the diagonal group homomorphism. -/
theorem ProdDomain.diag_smul {G X : Type*} [Monoid G] [MulAction G X] (g : G) (x : X) :
    ProdDomain.diag (g • x) =
      (MonoidHom.prod (MonoidHom.id G) (MonoidHom.id G)) g • ProdDomain.diag x := by ext <;> rfl

variable {G₁ X₁ G₂ X₂ M : Type*} [Monoid G₁] [MulAction G₁ X₁] [Monoid G₂] [MulAction G₂ X₂]
  [CommGroup M]
/-- External product automorphy factor on `ProdDomain X₁ X₂` under `G₁ × G₂`. -/
def prodAutomorphyFactor (j₁ : AutomorphyFactor G₁ X₁ M) (j₂ : AutomorphyFactor G₂ X₂ M) :
    AutomorphyFactor (G₁ × G₂) (ProdDomain X₁ X₂) M where
  toFun g x := j₁ g.1 x.fst * j₂ g.2 x.snd
  map_one' x := by simp only [Prod.fst_one, Prod.snd_one, AutomorphyFactor.apply_one, mul_one]
  map_mul' g h x := by
    simp only [Prod.fst_mul, Prod.snd_mul, prodDomain_smul_fst, prodDomain_smul_snd,
      AutomorphyFactor.apply_mul]
    exact mul_mul_mul_comm ..
/-- Pointwise evaluation of `prodAutomorphyFactor`. -/
@[simp, grind =] theorem prodAutomorphyFactor_apply (j₁ : AutomorphyFactor G₁ X₁ M)
    (j₂ : AutomorphyFactor G₂ X₂ M) (g : G₁ × G₂) (x : ProdDomain X₁ X₂) :
    prodAutomorphyFactor j₁ j₂ g x = j₁ g.1 x.fst * j₂ g.2 x.snd := by rfl
/-- Weighted external product automorphy factor `j₁ ^ k₁ ⊠ j₂ ^ k₂` on `ProdDomain X₁ X₂`. -/
def prodWeightedAutomorphyFactor (j₁ : AutomorphyFactor G₁ X₁ M) (j₂ : AutomorphyFactor G₂ X₂ M)
    (k₁ k₂ : ℤ) : AutomorphyFactor (G₁ × G₂) (ProdDomain X₁ X₂) M :=
  prodAutomorphyFactor (j₁ ^ k₁) (j₂ ^ k₂)
/-- Pointwise evaluation of `prodWeightedAutomorphyFactor`. -/
@[simp, grind =] theorem prodWeightedAutomorphyFactor_apply (j₁ : AutomorphyFactor G₁ X₁ M)
    (j₂ : AutomorphyFactor G₂ X₂ M) (k₁ k₂ : ℤ) (g : G₁ × G₂) (x : ProdDomain X₁ X₂) :
    prodWeightedAutomorphyFactor j₁ j₂ k₁ k₂ g x = j₁ g.1 x.fst ^ k₁ * j₂ g.2 x.snd ^ k₂ := by
  simp only [prodWeightedAutomorphyFactor, prodAutomorphyFactor_apply, AutomorphyFactor.zpow_apply]
/-- Diagonal pullback of `j₁ ^ k₁ ⊠ j₂ ^ k₂` recovers `j₁ ^ k₁ * j₂ ^ k₂`. -/
theorem diagPullback_prodWeightedAutomorphyFactor (j₁ j₂ : AutomorphyFactor G₁ X₁ M) (k₁ k₂ : ℤ) :
    pullbackAutomorphyFactor (MonoidHom.prod (MonoidHom.id G₁) (MonoidHom.id G₁))
      ProdDomain.diag ProdDomain.diag_smul
      (prodWeightedAutomorphyFactor j₁ j₂ k₁ k₂) =
      weightedFactorProduct j₁ j₂ k₁ k₂ := by
  ext g x
  simp [pullbackAutomorphyFactor_apply, prodWeightedAutomorphyFactor_apply,
    weightedFactorProduct_apply]
/-- Diagonal pullback of `j ^ k₁ ⊠ j ^ k₂` adds weights to `j ^ (k₁ + k₂)`. -/
theorem diagPullback_prodWeightedAutomorphyFactor_self (j : AutomorphyFactor G₁ X₁ M)
    (k₁ k₂ : ℤ) :
    pullbackAutomorphyFactor (MonoidHom.prod (MonoidHom.id G₁) (MonoidHom.id G₁))
      ProdDomain.diag ProdDomain.diag_smul
      (prodWeightedAutomorphyFactor j j k₁ k₂) = j ^ (k₁ + k₂) := by
  rw [diagPullback_prodWeightedAutomorphyFactor, weightedFactorProduct_self]
/-- Diagonal pullback of equal weights `(k, k)` doubles the weight to `2 * k`. -/
theorem diagPullback_prodWeightedAutomorphyFactor_double (j : AutomorphyFactor G₁ X₁ M) (k : ℤ) :
    pullbackAutomorphyFactor (MonoidHom.prod (MonoidHom.id G₁) (MonoidHom.id G₁))
      ProdDomain.diag ProdDomain.diag_smul
      (prodWeightedAutomorphyFactor j j k k) = j ^ (2 * k) := by
  rw [diagPullback_prodWeightedAutomorphyFactor_self, two_mul]
end ProductAndDiagonal

/-! ### Section 2: Signature-`(n, 2)` Orthogonal and Signature-`(m, 1)` Hermitian Sublattices -/

section OrthogonalSublattice
variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V)

/-- Predicate asserting that an integral lattice `L` has orthogonal signature `(n, 0, 2)`. -/
def IsOrthogonalSignatureNTwo (n : ℕ) : Prop := L.signature = (n, 0, 2)
/-- Definitional unfolding of `IsOrthogonalSignatureNTwo`. -/
theorem isOrthogonalSignatureNTwo_def (n : ℕ) :
    IsOrthogonalSignatureNTwo L n = (L.signature = (n, 0, 2)) := by rfl
/-- Characterization of `IsOrthogonalSignatureNTwo`. -/
@[simp, grind =] theorem isOrthogonalSignatureNTwo_iff {L : TauCeti.IntegralLattice V} {n : ℕ} :
    IsOrthogonalSignatureNTwo L n ↔ L.signature = (n, 0, 2) := Iff.rfl
/-- Signature indices and ambient rank of a signature-`(n, 2)` lattice. -/
theorem IsOrthogonalSignatureNTwo.sig_and_finrank {L : TauCeti.IntegralLattice V} {n : ℕ}
    (hL : IsOrthogonalSignatureNTwo L n) :
    L.sigPos = n ∧ L.sigNull = 0 ∧ L.sigNeg = 2 ∧ Module.finrank ℚ V = n + 2 ∧
      L.form.Nondegenerate := by
  have hp : L.sigPos = n := congrArg Prod.fst hL
  have h0 : L.sigNull = 0 := congrArg (fun p ↦ p.2.1) hL
  have hn : L.sigNeg = 2 := congrArg (fun p ↦ p.2.2) hL
  have hsum := L.signature_sum_eq_finrank; rw [hp, h0, hn] at hsum
  have hnd : L.form.Nondegenerate :=
    not_not.mp <| (L.isDegenerate_iff_not_nondegenerate).not.mp <| by
      rw [L.isDegenerate_iff_sigNull_pos, h0]; omega
  exact ⟨hp, h0, hn, by omega, hnd⟩
/-- The rational `r × r` Gram matrix `((vᵢ, vⱼ))` of a tuple `v : Fin r → L.dualCarrier`. -/
def tupleGramMatrix {r : ℕ} (v : Fin r → L.dualCarrier) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j ↦ L.form (v i : V) (v j : V)
/-- Entry formula for `tupleGramMatrix`. -/
@[simp, grind =] theorem tupleGramMatrix_apply {r : ℕ} (v : Fin r → L.dualCarrier) (i j : Fin r) :
    tupleGramMatrix L v i j = L.form (v i : V) (v j : V) := by rfl
/-- `tupleGramMatrix L v` is symmetric (and Hermitian over `ℚ`). -/
theorem tupleGramMatrix_isSymm {r : ℕ} (v : Fin r → L.dualCarrier) :
    (tupleGramMatrix L v).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, tupleGramMatrix_apply]
  exact L.isSymm.eq (v j : V) (v i : V)
/-- Permuting a tuple conjugates its Gram matrix by the permutation. -/
theorem tupleGramMatrix_comp_perm {r : ℕ} (v : Fin r → L.dualCarrier) (σ : Equiv.Perm (Fin r)) :
    tupleGramMatrix L (v ∘ σ) = (tupleGramMatrix L v).submatrix σ σ := by ext i j; rfl
/-- Linear change of tuple by an integral matrix `A` acts by congruence on `tupleGramMatrix`. -/
theorem tupleGramMatrix_intLinearComb {s r : ℕ} (A : Matrix (Fin s) (Fin r) ℤ)
    (v : Fin r → L.dualCarrier) :
    tupleGramMatrix L (fun i ↦ ∑ j : Fin r, A i j • v j) =
      A.map (Int.cast : ℤ → ℚ) * tupleGramMatrix L v * (A.map (Int.cast : ℤ → ℚ))ᵀ := by
  ext i j
  simp only [tupleGramMatrix_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
  have hcast : ∀ k : Fin s, ((∑ l : Fin r, A k l • v l : L.dualCarrier) : V) =
      ∑ l : Fin r, (A k l : ℚ) • (v l : V) := fun k ↦ by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [SetLike.val_smul, Int.cast_smul_eq_zsmul ℚ]
  rw [hcast i, hcast j]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
/-- Every lattice isometry `g : Isometry L L` preserves `tupleGramMatrix`. -/
theorem tupleGramMatrix_isometry {r : ℕ} (g : TauCeti.IntegralLattice.Isometry L L)
    (v : Fin r → L.dualCarrier) :
    tupleGramMatrix L (fun i ↦ g.dualCarrierEquiv (v i)) = tupleGramMatrix L v := by
  ext i j
  simp only [tupleGramMatrix_apply, TauCeti.IntegralLattice.Isometry.coe_dualCarrierEquiv_apply]
  exact g.map_app' (v i : V) (v j : V)
/-- Every element of `Isometry.discriminantKernel L` fixes every coset `v i mod L`. -/
theorem discriminantGroup_mk_of_mem_discriminantKernel {g : TauCeti.IntegralLattice.Isometry L L}
    (hg : g ∈ TauCeti.IntegralLattice.Isometry.discriminantKernel L) (x : L.dualCarrier) :
    (Submodule.Quotient.mk (g.dualCarrierEquiv x) : L.DiscriminantGroup) =
      Submodule.Quotient.mk x := by
  rw [TauCeti.IntegralLattice.discriminantGroup_mk_eq_iff]
  have hmem := (TauCeti.IntegralLattice.Isometry.mem_discriminantKernel_iff.mp hg) (x : V) x.2
  simpa only [Submodule.coe_sub, TauCeti.IntegralLattice.Isometry.coe_dualCarrierEquiv_apply]
    using hmem
/-- Quadratic evaluation formula `L.form (∑ cᵢ vᵢ) (∑ cⱼ vⱼ) = c ⬝ᵥ (G *ᵥ c)`. -/
theorem form_sum_smul_eq_dotProduct_mulVec {r : ℕ} (v : Fin r → L.dualCarrier) (c : Fin r → ℚ) :
    L.form (∑ i : Fin r, c i • (v i : V)) (∑ j : Fin r, c j • (v j : V)) =
      c ⬝ᵥ (tupleGramMatrix L v *ᵥ c) := by
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, tupleGramMatrix_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- The `ℚ`-linear span of a dual-lattice tuple `v : Fin r → L.dualCarrier`. -/
def tupleSpan {r : ℕ} (v : Fin r → L.dualCarrier) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range fun i : Fin r ↦ (v i : V))
/-- The orthogonal complement subspace `{x : V | ∀ i, L.form (v i) x = 0}` of a tuple `v`. -/
def tupleOrthogonal {r : ℕ} (v : Fin r → L.dualCarrier) : Submodule ℚ V where
  carrier := {x : V | ∀ i : Fin r, L.form (v i : V) x = 0}
  zero_mem' i := map_zero (L.form (v i : V))
  add_mem' {x y} hx hy i := by rw [map_add, hx i, hy i, add_zero]
  smul_mem' a {x} hx i := by rw [map_smul, hx i, smul_zero]
/-- Membership criterion for `tupleOrthogonal L v`. -/
@[simp, grind =] theorem mem_tupleOrthogonal_iff {r : ℕ} (v : Fin r → L.dualCarrier) (x : V) :
    x ∈ tupleOrthogonal L v ↔ ∀ i : Fin r, L.form (v i : V) x = 0 := Iff.rfl
/-- Positive-definiteness predicate for a dual-lattice tuple `v : Fin r → L.dualCarrier`. -/
def IsPosDefTuple {r : ℕ} (v : Fin r → L.dualCarrier) : Prop := (tupleGramMatrix L v).PosDef
/-- Characterization of `IsPosDefTuple`. -/
@[simp, grind =] theorem isPosDefTuple_iff {L : TauCeti.IntegralLattice V} {r : ℕ}
    {v : Fin r → L.dualCarrier} : IsPosDefTuple L v ↔ (tupleGramMatrix L v).PosDef := Iff.rfl
/-- Prefix restriction of a tuple `v : Fin r₂ → L.dualCarrier` to `Fin r₁` for `r₁ ≤ r₂`. -/
def tuplePrefix {L : TauCeti.IntegralLattice V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (v : Fin r₂ → L.dualCarrier) : Fin r₁ → L.dualCarrier := fun i ↦ v (Fin.castLE h i)
/-- Every prefix of a positive-definite tuple is positive-definite. -/
theorem IsPosDefTuple.prefix {L : TauCeti.IntegralLattice V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {v : Fin r₂ → L.dualCarrier} (hv : IsPosDefTuple L v) :
    IsPosDefTuple L (tuplePrefix h v) := hv.submatrix (Fin.castLE_injective h)
/-- Prefix restriction is antitone on `tupleOrthogonal`. -/
theorem tupleOrthogonal_le_tuplePrefix {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (v : Fin r₂ → L.dualCarrier) :
    tupleOrthogonal L v ≤ tupleOrthogonal L (tuplePrefix h v) := fun _ hx i ↦ hx (Fin.castLE h i)
/-- A positive-definite tuple is `ℚ`-linearly independent in `V`. -/
theorem IsPosDefTuple.linearIndependent {L : TauCeti.IntegralLattice V} {r : ℕ}
    {v : Fin r → L.dualCarrier} (hv : IsPosDefTuple L v) :
    LinearIndependent ℚ (fun i : Fin r ↦ (v i : V)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  have hpos : 0 < c ⬝ᵥ (tupleGramMatrix L v *ᵥ c) := by
    simpa only [star_trivial] using hv.dotProduct_mulVec_pos fun h0 ↦ hne fun i ↦ congr_fun h0 i
  rw [← form_sum_smul_eq_dotProduct_mulVec, hc, map_zero] at hpos; exact lt_irrefl 0 hpos
/-- The span of a positive-definite `r`-tuple has `ℚ`-dimension `r`. -/
theorem IsPosDefTuple.finrank_tupleSpan {L : TauCeti.IntegralLattice V} {r : ℕ}
    {v : Fin r → L.dualCarrier} (hv : IsPosDefTuple L v) :
    Module.finrank ℚ (tupleSpan L v) = r := by
  rw [tupleSpan, finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
/-- The bilinear form `L.form` is strictly positive on nonzero vectors of `tupleSpan L v`. -/
theorem IsPosDefTuple.form_pos_on_tupleSpan {L : TauCeti.IntegralLattice V} {r : ℕ}
    {v : Fin r → L.dualCarrier} (hv : IsPosDefTuple L v) {x : V} (hx : x ∈ tupleSpan L v)
    (hx0 : x ≠ 0) : 0 < L.form x x := by
  rw [tupleSpan, Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
  rw [form_sum_smul_eq_dotProduct_mulVec]
  simpa only [star_trivial] using hv.dotProduct_mulVec_pos fun h0 ↦ hx0 (by simp [h0])
/-- Orthogonal direct-sum splitting `V = tupleSpan L v ⊕ tupleOrthogonal L v`. -/
theorem IsPosDefTuple.isCompl_tupleSpan_tupleOrthogonal {L : TauCeti.IntegralLattice V} {r : ℕ}
    {v : Fin r → L.dualCarrier} (hv : IsPosDefTuple L v) :
    IsCompl (tupleSpan L v) (tupleOrthogonal L v) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro x hxSpan hxOrth; by_contra hx0
    have hpos := hv.form_pos_on_tupleSpan hxSpan hx0
    rw [tupleSpan, Submodule.mem_span_range_iff_exists_fun] at hxSpan; obtain ⟨c, rfl⟩ := hxSpan
    have hzero : L.form (∑ i : Fin r, c i • (v i : V)) (∑ i : Fin r, c i • (v i : V)) = 0 := by
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : ∑ j : Fin r, c j * L.form (v j : V) (v i : V) = 0 := by
        have hi := hxOrth i
        simp_rw [map_sum, map_smul, smul_eq_mul] at hi
        simpa only [L.isSymm.eq (v i : V)] using hi
      rw [← Finset.mul_sum, h0, mul_zero]
    linarith
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    let G : Matrix (Fin r) (Fin r) ℚ := tupleGramMatrix L v
    have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hv.det_pos)
    let b : Fin r → ℚ := fun i ↦ L.form (v i : V) x
    let c : Fin r → ℚ := G⁻¹ *ᵥ b
    let y : V := ∑ j : Fin r, c j • (v j : V)
    have hy : y ∈ tupleSpan L v := by
      rw [tupleSpan, Submodule.mem_span_range_iff_exists_fun]; exact ⟨c, rfl⟩
    have hz : x - y ∈ tupleOrthogonal L v := fun i ↦ by
      rw [map_sub, sub_eq_zero]
      have hproj : L.form (v i : V) y = (G *ᵥ c) i := by
        simp only [y, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, G,
          tupleGramMatrix_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hproj]
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hGdet, Matrix.one_mulVec]
      rfl
    rw [← add_sub_cancel y x]; exact Submodule.add_mem_sup hy hz
/-- Exact codimension formula `finrank (tupleOrthogonal L v) = finrank V - r` and `r ≤ L.sigPos`. -/
theorem IsPosDefTuple.rank_le_sigPos_and_finrank_tupleOrthogonal {L : TauCeti.IntegralLattice V}
    {r : ℕ} {v : Fin r → L.dualCarrier} (hv : IsPosDefTuple L v) :
    r ≤ L.sigPos ∧ Module.finrank ℚ (tupleOrthogonal L v) = Module.finrank ℚ V - r := by
  have := L.finiteDimensional
  have hsum := Submodule.finrank_add_eq_of_isCompl hv.isCompl_tupleSpan_tupleOrthogonal
  rw [hv.finrank_tupleSpan] at hsum
  let Q := L.form.toQuadraticMap
  have hposDef : (Q.restrict (tupleSpan L v)).PosDef := fun x hx ↦ by
    simpa [Q, QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
      hv.form_pos_on_tupleSpan x.2 (Subtype.coe_ne_coe.mpr hx)
  have hcrit := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot
    (Q.restrict (tupleSpan L v))).mp hposDef
  have hadd := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q.restrict (tupleSpan L v))
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hcrit.2)
  rw [hcrit.1, add_zero, hv.finrank_tupleSpan] at hadd
  have hle := QuadraticForm.sigPos_restrict_le Q (tupleSpan L v); rw [hadd] at hle
  exact ⟨hle, by omega⟩

/-- **Orthogonal Positive-Sublattice Codimension Filtration Theorem.**
For any signature-`(n, 2)` integral lattice `L`, positive-definite `r₂`-tuple `v`, prefix
`r₁ ≤ r₂`, and `g ∈ Isometry.discriminantKernel L`: `r₂ ≤ n`, prefix positive-definiteness,
antitone orthogonal complements, direct-sum splittings `IsCompl`, exact codimension drop
`finrank = n + 2 - r`, and discriminant-kernel invariance of Gram matrix and coset tuple. -/
theorem orthogonalPositiveSublattice_codimFiltration {L : TauCeti.IntegralLattice V}
    {n r₁ r₂ : ℕ} (hL : IsOrthogonalSignatureNTwo L n) (hle : r₁ ≤ r₂)
    {v : Fin r₂ → L.dualCarrier} (hv : IsPosDefTuple L v)
    {g : TauCeti.IntegralLattice.Isometry L L}
    (hg : g ∈ TauCeti.IntegralLattice.Isometry.discriminantKernel L) :
    r₂ ≤ n ∧
      IsPosDefTuple L (tuplePrefix hle v) ∧
      tupleOrthogonal L v ≤ tupleOrthogonal L (tuplePrefix hle v) ∧
      IsCompl (tupleSpan L v) (tupleOrthogonal L v) ∧
      IsCompl (tupleSpan L (tuplePrefix hle v)) (tupleOrthogonal L (tuplePrefix hle v)) ∧
      Module.finrank ℚ (tupleOrthogonal L v) = n + 2 - r₂ ∧
      Module.finrank ℚ (tupleOrthogonal L (tuplePrefix hle v)) = n + 2 - r₁ ∧
      tupleGramMatrix L (fun i ↦ g.dualCarrierEquiv (v i)) = tupleGramMatrix L v ∧
      ∀ i : Fin r₂,
        (Submodule.Quotient.mk (g.dualCarrierEquiv (v i)) : L.DiscriminantGroup) =
          Submodule.Quotient.mk (v i) := by
  have hv₁ := hv.prefix hle
  have hsig := hL.sig_and_finrank
  have hr₂ := hv.rank_le_sigPos_and_finrank_tupleOrthogonal
  have hr₁ := hv₁.rank_le_sigPos_and_finrank_tupleOrthogonal
  refine ⟨by rw [← hsig.1]; exact hr₂.1, hv₁, tupleOrthogonal_le_tuplePrefix L hle v,
    hv.isCompl_tupleSpan_tupleOrthogonal, hv₁.isCompl_tupleSpan_tupleOrthogonal,
    by rw [hr₂.2, hsig.2.2.2.1], by rw [hr₁.2, hsig.2.2.2.1],
    tupleGramMatrix_isometry L g v,
    fun i ↦ discriminantGroup_mk_of_mem_discriminantKernel L hg (v i)⟩
end OrthogonalSublattice

section HermitianSublatticeTheory
/-- A Hermitian integral sublattice inside a complex vector space `W`, carrying a Hermitian
sesquilinear form `form : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ` and an integral `ℤ`-carrier. -/
structure HermitianSublattice (W : Type*) [AddCommGroup W] [Module ℂ W] where
  /-- The Hermitian sesquilinear form `H(x, y)`, conjugate-linear in `x` and linear in `y`. -/
  form : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ
  /-- Conjugate symmetry `conj (H x y) = H y x`. -/
  isHermitian : form.IsSymm
  /-- Underlying `ℤ`-submodule of integral lattice vectors. -/
  carrier : Submodule ℤ W

namespace HermitianSublattice
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (H : HermitianSublattice W)

/-- Signature-`(m, 1)` decomposition predicate for a Hermitian sublattice on `W`. -/
def HasSignatureMOne (m : ℕ) : Prop :=
  ∃ P N : Submodule ℂ W,
    IsCompl P N ∧ Module.finrank ℂ P = m ∧ Module.finrank ℂ N = 1 ∧
      (∀ x ∈ P, x ≠ 0 → 0 < (H.form x x).re) ∧ (∀ x ∈ N, x ≠ 0 → (H.form x x).re < 0)
/-- The `r × r` Hermitian Gram matrix `((vᵢ, vⱼ))` of a tuple `v : Fin r → H.carrier`. -/
def tupleGramMatrix {r : ℕ} (v : Fin r → H.carrier) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ H.form (v i : W) (v j : W)
/-- Entry evaluation of `HermitianSublattice.tupleGramMatrix`. -/
@[simp, grind =] theorem tupleGramMatrix_apply {r : ℕ} (v : Fin r → H.carrier) (i j : Fin r) :
    H.tupleGramMatrix v i j = H.form (v i : W) (v j : W) := by rfl
/-- `HermitianSublattice.tupleGramMatrix` is Hermitian. -/
theorem tupleGramMatrix_isHermitian {r : ℕ} (v : Fin r → H.carrier) :
    (H.tupleGramMatrix v).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, tupleGramMatrix_apply]
  exact H.isHermitian.eq (v j : W) (v i : W)
/-- Sesquilinear evaluation formula `H.form (∑ cᵢ vᵢ) (∑ cⱼ vⱼ) = star c ⬝ᵥ (G *ᵥ c)`. -/
theorem form_sum_smul_eq_dotProduct_mulVec {r : ℕ} (v : Fin r → H.carrier) (c : Fin r → ℂ) :
    H.form (∑ i : Fin r, c i • (v i : W)) (∑ j : Fin r, c j • (v j : W)) =
      star c ⬝ᵥ (H.tupleGramMatrix v *ᵥ c) := by
  simp_rw [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    RingHom.id_apply]
  simp only [dotProduct, Matrix.mulVec, tupleGramMatrix_apply, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- The `ℂ`-linear span of a tuple `v : Fin r → H.carrier`. -/
def tupleSpan {r : ℕ} (v : Fin r → H.carrier) : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun i : Fin r ↦ (v i : W))
/-- The Hermitian orthogonal complement `{x : W | ∀ i, H.form (v i) x = 0}`. -/
def tupleOrthogonal {r : ℕ} (v : Fin r → H.carrier) : Submodule ℂ W where
  carrier := {x : W | ∀ i : Fin r, H.form (v i : W) x = 0}
  zero_mem' i := map_zero (H.form (v i : W))
  add_mem' {x y} hx hy i := by rw [map_add, hx i, hy i, add_zero]
  smul_mem' a {x} hx i := by rw [map_smul, hx i, smul_zero]
/-- Membership criterion for `HermitianSublattice.tupleOrthogonal`. -/
@[simp, grind =] theorem mem_tupleOrthogonal_iff {r : ℕ} (v : Fin r → H.carrier) (x : W) :
    x ∈ H.tupleOrthogonal v ↔ ∀ i : Fin r, H.form (v i : W) x = 0 := Iff.rfl
/-- Positive-definiteness of a Hermitian tuple `v : Fin r → H.carrier`. -/
def IsPosDefTuple {r : ℕ} (v : Fin r → H.carrier) : Prop :=
  ∀ c : Fin r → ℂ, c ≠ 0 → 0 < (star c ⬝ᵥ (H.tupleGramMatrix v *ᵥ c)).re
/-- Prefix restriction of a Hermitian tuple `v : Fin r₂ → H.carrier` for `r₁ ≤ r₂`. -/
def tuplePrefix {H : HermitianSublattice W} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (v : Fin r₂ → H.carrier) :
    Fin r₁ → H.carrier := fun i ↦ v (Fin.castLE h i)
/-- Every prefix of a positive-definite Hermitian tuple is positive-definite, with antitone
orthogonal complements. -/
theorem IsPosDefTuple.prefix_and_orthogonal_le {H : HermitianSublattice W} {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) {v : Fin r₂ → H.carrier} (hv : H.IsPosDefTuple v) :
    H.IsPosDefTuple (tuplePrefix h v) ∧
      H.tupleOrthogonal v ≤ H.tupleOrthogonal (tuplePrefix h v) := by
  classical
  refine ⟨fun c hc ↦ ?_, fun _ hx i ↦ hx (Fin.castLE h i)⟩
  let c' : Fin r₂ → ℂ := fun j ↦ if hj : j.1 < r₁ then c ⟨j.1, hj⟩ else 0
  have hc' : c' ≠ 0 := fun h0 ↦ hc <| funext fun i ↦ by
    simpa [c', Fin.val_castLE, i.2] using congr_fun h0 (Fin.castLE h i)
  have hsum : ∑ i : Fin r₁, c i • (tuplePrefix h v i : W) = ∑ j : Fin r₂, c' j • (v j : W) := by
    have himg : ∑ i : Fin r₁, c i • (tuplePrefix h v i : W) =
        ∑ j ∈ Finset.univ.image (Fin.castLE h), c' j • (v j : W) := by
      rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective h hab]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c', Fin.val_castLE, i.2, tuplePrefix]
    rw [himg]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hlt : ¬ j.1 < r₁ := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
    simp [c', hlt]
  rw [← form_sum_smul_eq_dotProduct_mulVec, hsum, form_sum_smul_eq_dotProduct_mulVec]
  exact hv c' hc'
/-- Linear independence, direct-sum splitting, and signature-`(m, 1)` codimension filtration
`r ≤ m` and `finrank (H.tupleOrthogonal v) = m + 1 - r`. -/
theorem HasSignatureMOne.codimFiltration {H : HermitianSublattice W} {m r : ℕ}
    [Module.Finite ℂ W] (hH : H.HasSignatureMOne m) {v : Fin r → H.carrier}
    (hv : H.IsPosDefTuple v) :
    LinearIndependent ℂ (fun i : Fin r ↦ (v i : W)) ∧
      IsCompl (H.tupleSpan v) (H.tupleOrthogonal v) ∧
      r ≤ m ∧ Module.finrank ℂ (H.tupleOrthogonal v) = m + 1 - r := by
  have hli : LinearIndependent ℂ (fun i : Fin r ↦ (v i : W)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
    have hpos := hv c fun h0 ↦ hne fun i ↦ congr_fun h0 i
    rw [← form_sum_smul_eq_dotProduct_mulVec, hc, map_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hspan : Module.finrank ℂ (H.tupleSpan v) = r := by
    rw [tupleSpan, finrank_span_eq_card hli, Fintype.card_fin]
  have hposSpan : ∀ x ∈ H.tupleSpan v, x ≠ 0 → 0 < (H.form x x).re := fun x hx hx0 ↦ by
    rw [tupleSpan, Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
    rw [form_sum_smul_eq_dotProduct_mulVec]; exact hv c fun h0 ↦ hx0 (by simp [h0])
  have hdet : (H.tupleGramMatrix v).det ≠ 0 := fun hd ↦ by
    obtain ⟨c, hcne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hpos := hv c hcne; rw [hmul, dotProduct_zero,
      Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hcompl : IsCompl (H.tupleSpan v) (H.tupleOrthogonal v) := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxSpan hxOrth ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
    · by_contra hx0; have hpos := hposSpan x hxSpan hx0
      rw [tupleSpan, Submodule.mem_span_range_iff_exists_fun] at hxSpan; obtain ⟨c, rfl⟩ := hxSpan
      have hzero : H.form (∑ i : Fin r, c i • (v i : W)) (∑ i : Fin r, c i • (v i : W)) = 0 := by
        simp_rw [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : ∑ j : Fin r, starRingEnd ℂ (c j) * H.form (v j : W) (v i : W) = 0 := by
          have hi : starRingEnd ℂ (H.form (v i : W) (∑ j : Fin r, c j • (v j : W))) = 0 := by
            rw [hxOrth i, map_zero]
          rw [map_sum, map_sum] at hi
          refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hi
          rw [map_smul, smul_eq_mul, map_mul, H.isHermitian.eq (v i : W) (v j : W)]
        rw [← Finset.mul_sum, h0, mul_zero]
      rw [hzero, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    · let G := H.tupleGramMatrix v; have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
      let b : Fin r → ℂ := fun i ↦ H.form (v i : W) x; let c : Fin r → ℂ := G⁻¹ *ᵥ b
      let y : W := ∑ j : Fin r, c j • (v j : W)
      have hy : y ∈ H.tupleSpan v := by
        rw [tupleSpan, Submodule.mem_span_range_iff_exists_fun]; exact ⟨c, rfl⟩
      have hz : x - y ∈ H.tupleOrthogonal v := fun i ↦ by
        rw [map_sub, sub_eq_zero]
        have hproj : H.form (v i : W) y = (G *ᵥ c) i := by
          simp only [y, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, G,
            tupleGramMatrix_apply]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hproj]; simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hGdet,
          Matrix.one_mulVec]; rfl
      rw [← add_sub_cancel y x]; exact Submodule.add_mem_sup hy hz
  obtain ⟨P, N, hPN, hP, hN, _, hNneg⟩ := hH
  have hfinW : Module.finrank ℂ W = m + 1 := by
    have hs := Submodule.finrank_add_eq_of_isCompl hPN; rw [hP, hN] at hs; exact hs.symm
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl; rw [hspan, hfinW] at hsum
  have hdisj : Disjoint (H.tupleSpan v) N := Submodule.disjoint_def.mpr fun x hxS hxN ↦ by
    by_contra hx0; linarith [hposSpan x hxS hx0, hNneg x hxN hx0]
  have hsup : Module.finrank ℂ (H.tupleSpan v ⊔ N : Submodule ℂ W) = r + 1 := by
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq (H.tupleSpan v) N
    rw [hdisj.eq_bot, finrank_bot, add_zero, hspan, hN] at hsi; exact hsi
  have hle := Submodule.finrank_le (H.tupleSpan v ⊔ N : Submodule ℂ W)
  rw [hsup, hfinW] at hle; exact ⟨hli, hcompl, by omega, by omega⟩
/-- Canonical signature-`(m, 1)` Hermitian sublattice on `Fin (m + 1) → ℂ` with form
`diag(1, ..., 1, -1)` and integer carrier. -/
noncomputable def stdHermitianSigMOne (m : ℕ) : HermitianSublattice (Fin (m + 1) → ℂ) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (∑ i : Fin m, star (x (Fin.castSucc i)) * y (Fin.castSucc i)) -
              star (x (Fin.last m)) * y (Fin.last m)
          map_add' := fun y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun c y ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
            exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (by ring) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, star_add,
          add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, star_mul', Complex.star_def, mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (by ring) }
  isHermitian := ⟨fun x y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_mul, Complex.star_def,
      Complex.conj_conj]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) (mul_comm _ _)⟩
  carrier := Submodule.span ℤ (Set.range (Pi.basisFun ℂ (Fin (m + 1))))
/-- `stdHermitianSigMOne m` satisfies `HasSignatureMOne m`. -/
theorem stdHermitianSigMOne_hasSignatureMOne (m : ℕ) :
    (stdHermitianSigMOne m).HasSignatureMOne m := by
  let e : Fin m → (Fin (m + 1) → ℂ) := fun i ↦ Pi.single (Fin.castSucc i) (1 : ℂ)
  let P : Submodule ℂ (Fin (m + 1) → ℂ) := Submodule.span ℂ (Set.range e)
  let N : Submodule ℂ (Fin (m + 1) → ℂ) := Submodule.span ℂ {Pi.single (Fin.last m) (1 : ℂ)}
  have hP_mem : ∀ x, x ∈ P ↔ x (Fin.last m) = 0 := fun x ↦
    ⟨fun hx ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
      simp [e, Fin.castSucc_ne_last],
    fun hx ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun i ↦ x (Fin.castSucc i), funext fun k ↦ Fin.lastCases
        (by simp [e, Fin.castSucc_ne_last, hx])
        (fun i ↦ by simp [e, Pi.single_apply, Fin.castSucc_inj]) k⟩⟩
  have hN_mem : ∀ x, x ∈ N ↔ ∀ i : Fin m, x (Fin.castSucc i) = 0 := fun x ↦
    ⟨fun hx i ↦ by
      rw [Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx; simp [Fin.castSucc_ne_last],
    fun hx ↦ Submodule.mem_span_singleton.mpr
      ⟨x (Fin.last m), funext fun k ↦ Fin.lastCases (by simp)
        (fun i ↦ by simp [Fin.castSucc_ne_last, hx i]) k⟩⟩
  have hPN : IsCompl P N :=
    ⟨Submodule.disjoint_def.mpr fun x hxP hxN ↦ funext fun k ↦
      Fin.lastCases ((hP_mem x).mp hxP) (fun i ↦ (hN_mem x).mp hxN i) k,
    codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ by
      let xP : Fin (m + 1) → ℂ := fun k ↦ if k = Fin.last m then 0 else x k
      let xN : Fin (m + 1) → ℂ := fun k ↦ if k = Fin.last m then x k else 0
      have hadd : xP + xN = x := funext fun k ↦ by
        by_cases hk : k = Fin.last m <;> simp [xP, xN, hk]
      rw [← hadd]
      exact Submodule.add_mem_sup ((hP_mem xP).mpr (by simp [xP]))
        ((hN_mem xN).mpr fun i ↦ by simp [xN, Fin.castSucc_ne_last])⟩
  have hliP : LinearIndependent ℂ e :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      simpa [e, Pi.single_apply, Fin.castSucc_inj] using congr_fun hc (Fin.castSucc i)
  refine ⟨P, N, hPN, by rw [finrank_span_eq_card hliP, Fintype.card_fin],
    finrank_span_singleton fun h0 ↦ by simpa using congr_fun h0 (Fin.last m), ?_, ?_⟩
  · intro x hxP hx0
    have hlast := (hP_mem x).mp hxP
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, x (Fin.castSucc i) ≠ 0 := by
      by_contra hall; push Not at hall; exact hx0 (funext fun k ↦ Fin.lastCases hlast hall k)
    simp only [stdHermitianSigMOne, LinearMap.coe_mk, AddHom.coe_mk, hlast, star_zero, mul_zero,
      sub_zero, Complex.re_sum]
    have hnorm : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z ↦ by
      simp [Complex.normSq_apply]
    exact Finset.sum_pos' (fun i _ ↦ by rw [hnorm]; exact Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ _, by rw [hnorm]; exact Complex.normSq_pos.mpr hi₀⟩
  · intro x hxN hx0
    have hfirst := (hN_mem x).mp hxN
    have hlast : x (Fin.last m) ≠ 0 := fun h0 ↦ hx0 (funext fun k ↦ Fin.lastCases h0 hfirst k)
    simp only [stdHermitianSigMOne, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [hfirst i, star_zero, zero_mul], zero_sub,
      Complex.neg_re, show (star (x (Fin.last m)) * x (Fin.last m)).re =
        Complex.normSq (x (Fin.last m)) by simp [Complex.normSq_apply]]
    exact neg_lt_zero.mpr (Complex.normSq_pos.mpr hlast)
end HermitianSublattice

/-- Concrete positive-definite `r = 1` tuple `![e₀]` in
`HermitianSublattice.stdHermitianSigMOne 1`. -/
noncomputable def stdHermitianOnePosVec :
    Fin 1 → (HermitianSublattice.stdHermitianSigMOne 1).carrier :=
  ![⟨Pi.basisFun ℂ (Fin 2) 0, Submodule.subset_span ⟨0, rfl⟩⟩]
/-- Positive-definite `r = 1` witness instantiating
`HermitianSublattice.HasSignatureMOne.codimFiltration` on `stdHermitianSigMOne 1`. -/
theorem stdHermitianSigMOne_codimFiltration_witness :
    (HermitianSublattice.stdHermitianSigMOne 1).IsPosDefTuple stdHermitianOnePosVec ∧
      LinearIndependent ℂ (fun i : Fin 1 ↦ (stdHermitianOnePosVec i : Fin 2 → ℂ)) ∧
      IsCompl ((HermitianSublattice.stdHermitianSigMOne 1).tupleSpan stdHermitianOnePosVec)
        ((HermitianSublattice.stdHermitianSigMOne 1).tupleOrthogonal stdHermitianOnePosVec) ∧
      Module.finrank ℂ
        ((HermitianSublattice.stdHermitianSigMOne 1).tupleOrthogonal stdHermitianOnePosVec) =
          1 := by
  have hv : (HermitianSublattice.stdHermitianSigMOne 1).IsPosDefTuple stdHermitianOnePosVec := by
    intro c hc
    have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by fin_cases i; exact h0)
    have hform : (HermitianSublattice.stdHermitianSigMOne 1).form
        (stdHermitianOnePosVec 0 : Fin 2 → ℂ) (stdHermitianOnePosVec 0 : Fin 2 → ℂ) = 1 := by
      simp [HermitianSublattice.stdHermitianSigMOne, stdHermitianOnePosVec, Pi.basisFun_apply]
    have hval : star c ⬝ᵥ ((HermitianSublattice.stdHermitianSigMOne 1).tupleGramMatrix
        stdHermitianOnePosVec *ᵥ c) = star (c 0) * c 0 := by
      simp [Matrix.mulVec, dotProduct, HermitianSublattice.tupleGramMatrix_apply, hform]
    rw [hval, show (star (c 0) * c 0).re = Complex.normSq (c 0) by simp [Complex.normSq_apply]]
    exact Complex.normSq_pos.mpr hc0
  have hfilt := (HermitianSublattice.stdHermitianSigMOne_hasSignatureMOne 1).codimFiltration hv
  exact ⟨hv, hfilt.1, hfilt.2.1, hfilt.2.2.2⟩
end HermitianSublatticeTheory

/-! ### Section 3: Kudla–Millson Special Cycles `Z(T, μ)` and Gram-Block Cup Algebra -/

section BlockGramTheory
variable {r₁ r₂ : ℕ} (T₁ : Matrix (Fin r₁) (Fin r₁) ℚ) (B : Matrix (Fin r₁) (Fin r₂) ℚ)
  (T₂ : Matrix (Fin r₂) (Fin r₂) ℚ)
/-- Symmetric block Gram matrix `[[T₁, B], [Bᵀ, T₂]]` indexed by `Fin (r₁ + r₂)`. -/
def blockGramMatrix : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℚ :=
  (Matrix.fromBlocks T₁ B Bᵀ T₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- Top-left block evaluation of `blockGramMatrix`. -/
@[simp] theorem blockGramMatrix_castAdd_castAdd (i j : Fin r₁) :
    blockGramMatrix T₁ B T₂ (Fin.castAdd r₂ i) (Fin.castAdd r₂ j) = T₁ i j := by
  simp [blockGramMatrix, Matrix.submatrix_apply]
/-- Top-right block evaluation of `blockGramMatrix`. -/
@[simp] theorem blockGramMatrix_castAdd_natAdd (i : Fin r₁) (j : Fin r₂) :
    blockGramMatrix T₁ B T₂ (Fin.castAdd r₂ i) (Fin.natAdd r₁ j) = B i j := by
  simp [blockGramMatrix, Matrix.submatrix_apply]
/-- Bottom-left block evaluation of `blockGramMatrix`. -/
@[simp] theorem blockGramMatrix_natAdd_castAdd (i : Fin r₂) (j : Fin r₁) :
    blockGramMatrix T₁ B T₂ (Fin.natAdd r₁ i) (Fin.castAdd r₂ j) = B j i := by
  simp [blockGramMatrix, Matrix.submatrix_apply]
/-- Bottom-right block evaluation of `blockGramMatrix`. -/
@[simp] theorem blockGramMatrix_natAdd_natAdd (i j : Fin r₂) :
    blockGramMatrix T₁ B T₂ (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) = T₂ i j := by
  simp [blockGramMatrix, Matrix.submatrix_apply]
/-- Positive-semidefiniteness of `blockGramMatrix T₁ B T₂` equals that of `fromBlocks`. -/
theorem blockGramMatrix_posSemidef_iff :
    (blockGramMatrix T₁ B T₂).PosSemidef ↔ (Matrix.fromBlocks T₁ B Bᵀ T₂).PosSemidef :=
  Matrix.posSemidef_submatrix_equiv finSumFinEquiv.symm
/-- Positive-definiteness of `blockGramMatrix T₁ B T₂` equals that of `fromBlocks`. -/
theorem blockGramMatrix_posDef_iff :
    (blockGramMatrix T₁ B T₂).PosDef ↔ (Matrix.fromBlocks T₁ B Bᵀ T₂).PosDef :=
  ⟨fun h ↦ by simpa [blockGramMatrix, Matrix.submatrix_submatrix] using
    h.submatrix finSumFinEquiv.injective,
   fun h ↦ h.submatrix finSumFinEquiv.symm.injective⟩
/-- Schur-complement criterion for `blockGramMatrix T₁ B T₂` when `T₁.PosDef`. -/
theorem blockGramMatrix_posSemidef_iff_schur {T₁ : Matrix (Fin r₁) (Fin r₁) ℚ} (hT₁ : T₁.PosDef) :
    (blockGramMatrix T₁ B T₂).PosSemidef ↔ (T₂ - Bᵀ * T₁⁻¹ * B).PosSemidef := by
  have : Invertible T₁ :=
    Matrix.invertibleOfIsUnitDet T₁ (isUnit_iff_ne_zero.mpr (ne_of_gt hT₁.det_pos))
  rw [blockGramMatrix_posSemidef_iff]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.PosDef.fromBlocks₁₁ B T₂ hT₁)
/-- Duplicating a positive-definite block `T₀` (`r > 0`) yields a singular `PosSemidef ∧ ¬ PosDef`
block `blockGramMatrix T₀ T₀ T₀`. -/
theorem blockGramMatrix_self_posSemidef_and_not_posDef {r : ℕ} (hr : 0 < r)
    {T₀ : Matrix (Fin r) (Fin r) ℚ} (hT₀ : T₀.PosDef) :
    (blockGramMatrix T₀ T₀ T₀).PosSemidef ∧ ¬ (blockGramMatrix T₀ T₀ T₀).PosDef := by
  have hT₀det : IsUnit T₀.det := isUnit_iff_ne_zero.mpr (ne_of_gt hT₀.det_pos)
  have hsym : T₀ᵀ = T₀ := hT₀.isHermitian
  have hpsd : (blockGramMatrix T₀ T₀ T₀).PosSemidef := by
    rw [blockGramMatrix_posSemidef_iff_schur _ _ hT₀, hsym, Matrix.mul_nonsing_inv T₀ hT₀det,
      Matrix.one_mul, sub_self]
    exact Matrix.PosSemidef.zero
  refine ⟨hpsd, fun hpd ↦ ?_⟩
  rw [blockGramMatrix_posDef_iff] at hpd
  let i₀ : Fin r := ⟨0, hr⟩
  let x : Fin r ⊕ Fin r → ℚ := Sum.elim (Pi.single i₀ 1) (-(Pi.single i₀ 1))
  have hxne : x ≠ 0 := fun h0 ↦ by simpa [x] using congr_fun h0 (Sum.inl i₀)
  have hpos := hpd.dotProduct_mulVec_pos hxne
  have hmul0 : Matrix.fromBlocks T₀ T₀ T₀ᵀ T₀ *ᵥ x = 0 := by
    ext k; cases k <;> simp [x, hsym, Matrix.fromBlocks_mulVec, Matrix.mulVec_neg]
  rw [hmul0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
/-- Set of all symmetric Gram-block completions `blockGramMatrix T₁ B T₂`. -/
def gramBlockCompletions : Set (Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℚ) :=
  {T | ∃ B : Matrix (Fin r₁) (Fin r₂) ℚ, T = blockGramMatrix T₁ B T₂}
/-- Transversal (`PosDef`) Gram-block completions of `(T₁, T₂)`. -/
def transversalGramCompletions : Set (Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℚ) :=
  {T ∈ gramBlockCompletions T₁ T₂ | T.PosDef}
/-- Degenerate (`PosSemidef ∧ ¬ PosDef`) Gram-block completions of `(T₁, T₂)`. -/
def degenerateGramCompletions : Set (Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℚ) :=
  {T ∈ gramBlockCompletions T₁ T₂ | T.PosSemidef ∧ ¬ T.PosDef}
/-- Non-positive-semidefinite Gram-block completions of `(T₁, T₂)`. -/
def indefiniteGramCompletions : Set (Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℚ) :=
  {T ∈ gramBlockCompletions T₁ T₂ | ¬ T.PosSemidef}
/-- Exhaustive pairwise-disjoint trichotomy of `gramBlockCompletions T₁ T₂`. -/
theorem gramBlockCompletions_partition :
    transversalGramCompletions T₁ T₂ ∪ degenerateGramCompletions T₁ T₂ ∪
        indefiniteGramCompletions T₁ T₂ = gramBlockCompletions T₁ T₂ ∧
      Disjoint (transversalGramCompletions T₁ T₂) (degenerateGramCompletions T₁ T₂) ∧
      Disjoint (transversalGramCompletions T₁ T₂) (indefiniteGramCompletions T₁ T₂) ∧
      Disjoint (degenerateGramCompletions T₁ T₂) (indefiniteGramCompletions T₁ T₂) := by
  refine ⟨?_, Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2.posSemidef,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2.1⟩
  ext T; simp only [Set.mem_union, transversalGramCompletions, degenerateGramCompletions,
    indefiniteGramCompletions, Set.mem_ofPred_eq]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
  by_cases hpsd : T.PosSemidef
  · by_cases hpd : T.PosDef
    · exact Or.inl (Or.inl ⟨h, hpd⟩)
    · exact Or.inl (Or.inr ⟨h, hpsd, hpd⟩)
  · exact Or.inr ⟨h, hpsd⟩
/-- Transversal (`PosDef`) off-diagonal blocks inside a finite set `S`. -/
noncomputable def transversalBlocks (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    Finset (Matrix (Fin r₁) (Fin r₂) ℚ) := by
  classical exact S.filter fun B ↦ (blockGramMatrix T₁ B T₂).PosDef
/-- Degenerate (`PosSemidef ∧ ¬ PosDef`) off-diagonal blocks inside a finite set `S`. -/
noncomputable def degenerateBlocks (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    Finset (Matrix (Fin r₁) (Fin r₂) ℚ) := by
  classical
  exact S.filter fun B ↦ (blockGramMatrix T₁ B T₂).PosSemidef ∧ ¬ (blockGramMatrix T₁ B T₂).PosDef
/-- Membership criterion for `transversalBlocks`. -/
@[simp] theorem mem_transversalBlocks_iff (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    B ∈ transversalBlocks T₁ T₂ S ↔ B ∈ S ∧ (blockGramMatrix T₁ B T₂).PosDef := by
  classical simp [transversalBlocks]
/-- Membership criterion for `degenerateBlocks`. -/
@[simp] theorem mem_degenerateBlocks_iff (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    B ∈ degenerateBlocks T₁ T₂ S ↔
      B ∈ S ∧ (blockGramMatrix T₁ B T₂).PosSemidef ∧ ¬ (blockGramMatrix T₁ B T₂).PosDef := by
  classical simp [degenerateBlocks]
end BlockGramTheory

section SpecialCycleAlgebraTheory
variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V)

/-- Tuple representation set for the special cycle `Z(T, μ)`. -/
def specialCycleTupleSet {r : ℕ} (T : Matrix (Fin r) (Fin r) ℚ) (μ : Fin r → L.DiscriminantGroup) :
    Set (Fin r → L.dualCarrier) :=
  {v | tupleGramMatrix L v = T ∧
    ∀ i : Fin r, (Submodule.Quotient.mk (v i) : L.DiscriminantGroup) = μ i}
/-- Membership characterization for `specialCycleTupleSet`. -/
@[simp, grind =] theorem mem_specialCycleTupleSet_iff {r : ℕ} (T : Matrix (Fin r) (Fin r) ℚ)
    (μ : Fin r → L.DiscriminantGroup) (v : Fin r → L.dualCarrier) :
    v ∈ specialCycleTupleSet L T μ ↔ tupleGramMatrix L v = T ∧
      ∀ i : Fin r, (Submodule.Quotient.mk (v i) : L.DiscriminantGroup) = μ i := Iff.rfl
/-- `specialCycleTupleSet L T μ` is invariant under `Isometry.discriminantKernel L`. -/
theorem specialCycleTupleSet_discriminantKernel_invariant {r : ℕ} (T : Matrix (Fin r) (Fin r) ℚ)
    (μ : Fin r → L.DiscriminantGroup) {g : TauCeti.IntegralLattice.Isometry L L}
    (hg : g ∈ TauCeti.IntegralLattice.Isometry.discriminantKernel L) (v : Fin r → L.dualCarrier) :
    (fun i ↦ g.dualCarrierEquiv (v i)) ∈ specialCycleTupleSet L T μ ↔
      v ∈ specialCycleTupleSet L T μ := by
  simp only [mem_specialCycleTupleSet_iff, tupleGramMatrix_isometry,
    discriminantGroup_mk_of_mem_discriminantKernel L hg]
/-- Cross Gram matrix `((v₁ i, v₂ j))` between two dual-lattice tuples. -/
def crossGramMatrix {r₁ r₂ : ℕ} (v₁ : Fin r₁ → L.dualCarrier) (v₂ : Fin r₂ → L.dualCarrier) :
    Matrix (Fin r₁) (Fin r₂) ℚ := Matrix.of fun i j ↦ L.form (v₁ i : V) (v₂ j : V)
/-- Entry evaluation for `crossGramMatrix`. -/
@[simp, grind =] theorem crossGramMatrix_apply {r₁ r₂ : ℕ} (v₁ : Fin r₁ → L.dualCarrier)
    (v₂ : Fin r₂ → L.dualCarrier) (i : Fin r₁) (j : Fin r₂) :
    crossGramMatrix L v₁ v₂ i j = L.form (v₁ i : V) (v₂ j : V) := by rfl
/-- Appending two dual-lattice tuples produces `blockGramMatrix`. -/
theorem tupleGramMatrix_finAppend {r₁ r₂ : ℕ} (v₁ : Fin r₁ → L.dualCarrier)
    (v₂ : Fin r₂ → L.dualCarrier) :
    tupleGramMatrix L (Fin.append v₁ v₂) =
      blockGramMatrix (tupleGramMatrix L v₁) (crossGramMatrix L v₁ v₂)
        (tupleGramMatrix L v₂) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · simp [tupleGramMatrix_apply, Fin.append_left]
  · simp [tupleGramMatrix_apply, crossGramMatrix_apply, Fin.append_left, Fin.append_right]
  · simp only [tupleGramMatrix_apply, Fin.append_right, Fin.append_left,
      blockGramMatrix_natAdd_castAdd, crossGramMatrix_apply]
    exact (L.isSymm.eq (v₁ j₁ : V) (v₂ i₂ : V)).symm
  · simp [tupleGramMatrix_apply, Fin.append_right]
/-- Exact Gram-block bijection on special-cycle tuple realizations. -/
def specialCycleTupleSetEquiv {r₁ r₂ : ℕ} (T₁ : Matrix (Fin r₁) (Fin r₁) ℚ)
    (μ₁ : Fin r₁ → L.DiscriminantGroup) (T₂ : Matrix (Fin r₂) (Fin r₂) ℚ)
    (μ₂ : Fin r₂ → L.DiscriminantGroup) :
    (specialCycleTupleSet L T₁ μ₁ × specialCycleTupleSet L T₂ μ₂) ≃
      Σ B : Matrix (Fin r₁) (Fin r₂) ℚ,
        specialCycleTupleSet L (blockGramMatrix T₁ B T₂) (Fin.append μ₁ μ₂) where
  toFun p :=
    ⟨crossGramMatrix L p.1.1 p.2.1,
      ⟨Fin.append p.1.1 p.2.1, by rw [tupleGramMatrix_finAppend, p.1.2.1, p.2.2.1],
        fun k ↦ Fin.addCases (fun i ↦ by simp [Fin.append_left, p.1.2.2 i])
          (fun j ↦ by simp [Fin.append_right, p.2.2.2 j]) k⟩⟩
  invFun q :=
    (⟨fun i ↦ q.2.1 (Fin.castAdd r₂ i),
      by ext i j; simpa [tupleGramMatrix_apply] using
        congrFun (congrFun q.2.2.1 (Fin.castAdd r₂ i)) (Fin.castAdd r₂ j),
      fun i ↦ by simpa [Fin.append_left] using q.2.2.2 (Fin.castAdd r₂ i)⟩,
     ⟨fun j ↦ q.2.1 (Fin.natAdd r₁ j),
      by ext i j; simpa [tupleGramMatrix_apply] using
        congrFun (congrFun q.2.2.1 (Fin.natAdd r₁ i)) (Fin.natAdd r₁ j),
      fun j ↦ by simpa [Fin.append_right] using q.2.2.2 (Fin.natAdd r₁ j)⟩)
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv q := by
    rcases q with ⟨B, ⟨v, hvG, hvμ⟩⟩
    have hv : Fin.append (fun i ↦ v (Fin.castAdd r₂ i)) (fun j ↦ v (Fin.natAdd r₁ j)) = v :=
      funext fun k ↦ Fin.addCases (fun i ↦ by simp [Fin.append_left])
        (fun j ↦ by simp [Fin.append_right]) k
    have hB : crossGramMatrix L (fun i ↦ v (Fin.castAdd r₂ i))
        (fun j ↦ v (Fin.natAdd r₁ j)) = B := by
      ext i j; simpa [tupleGramMatrix_apply, crossGramMatrix_apply] using
        congrFun (congrFun hvG (Fin.castAdd r₂ i)) (Fin.natAdd r₁ j)
    refine Sigma.ext hB ?_; cases hB; exact heq_of_eq (Subtype.ext hv)

/-- Basis generator indexing a formal Kudla–Millson special cycle `Z(T, μ) · c₁(ω)^d`. -/
@[ext] structure SpecialCycleGenerator where
  /-- Rank `r` of the Gram matrix `T`. -/
  rank : ℕ
  /-- Exponent `d` of the tautological Hodge line class `c₁(ω)`. -/
  hodgePower : ℕ
  /-- Rational `r × r` Gram matrix `T`. -/
  gram : Matrix (Fin rank) (Fin rank) ℚ
  /-- Discriminant-group coset tuple `μ ∈ (L^∨ / L)^r`. -/
  coset : Fin rank → L.DiscriminantGroup
/-- Formal `ℚ`-linear special-cycle cup algebra generated by `SpecialCycleGenerator L`. -/
abbrev SpecialCycleAlgebra : Type _ := SpecialCycleGenerator L →₀ ℚ
/-- Hodge-weighted special cycle class `Z(T, μ) · c₁(ω)^d`, vanishing if `¬ T.PosSemidef`. -/
noncomputable def hodgeWeightedCycleClass {r : ℕ} (d : ℕ) (T : Matrix (Fin r) (Fin r) ℚ)
    (μ : Fin r → L.DiscriminantGroup) : SpecialCycleAlgebra L := by
  classical exact if T.PosSemidef then Finsupp.single ⟨r, d, T, μ⟩ 1 else 0
/-- Basic special cycle class `Z(T, μ) := hodgeWeightedCycleClass L 0 T μ`. -/
noncomputable def specialCycleClass {r : ℕ} (T : Matrix (Fin r) (Fin r) ℚ)
    (μ : Fin r → L.DiscriminantGroup) : SpecialCycleAlgebra L :=
  hodgeWeightedCycleClass L 0 T μ
/-- `specialCycleClass L T μ = 0` whenever `¬ T.PosSemidef`. -/
theorem specialCycleClass_eq_zero_of_not_posSemidef {r : ℕ} {T : Matrix (Fin r) (Fin r) ℚ}
    (hT : ¬ T.PosSemidef) (μ : Fin r → L.DiscriminantGroup) : specialCycleClass L T μ = 0 := by
  classical simp [specialCycleClass, hodgeWeightedCycleClass, hT]
/-- Linear operator `c₁(ω) · (-)` multiplying a cycle by the tautological Hodge line class. -/
noncomputable def hodgeLineOperator : SpecialCycleAlgebra L →ₗ[ℚ] SpecialCycleAlgebra L :=
  Finsupp.lmapDomain ℚ ℚ fun g : SpecialCycleGenerator L ↦
    ⟨g.rank, g.hodgePower + 1, g.gram, g.coset⟩
/-- `hodgeLineOperator L` raises `hodgePower` by `1` on `hodgeWeightedCycleClass`. -/
@[simp] theorem hodgeLineOperator_hodgeWeightedCycleClass {r : ℕ} (d : ℕ)
    (T : Matrix (Fin r) (Fin r) ℚ) (μ : Fin r → L.DiscriminantGroup) :
    hodgeLineOperator L (hodgeWeightedCycleClass L d T μ) =
      hodgeWeightedCycleClass L (d + 1) T μ := by
  classical by_cases hT : T.PosSemidef <;> simp [hodgeLineOperator, hodgeWeightedCycleClass, hT]
/-- Single Gram-block contribution `Z(T₁, μ₁) ·_B Z(T₂, μ₂)` in `SpecialCycleAlgebra L`. -/
noncomputable def kudlaMillsonBlockTerm {r₁ r₂ : ℕ} (T₁ : Matrix (Fin r₁) (Fin r₁) ℚ)
    (μ₁ : Fin r₁ → L.DiscriminantGroup) (T₂ : Matrix (Fin r₂) (Fin r₂) ℚ)
    (μ₂ : Fin r₂ → L.DiscriminantGroup) (B : Matrix (Fin r₁) (Fin r₂) ℚ) :
    SpecialCycleAlgebra L := by
  classical
  let T := blockGramMatrix T₁ B T₂; let μ := Fin.append μ₁ μ₂
  exact if T.PosDef then specialCycleClass L T μ
    else if T.PosSemidef then hodgeLineOperator L (specialCycleClass L T μ) else 0
/-- Kudla–Millson Gram-block intersection product over a finite set `S` of off-diagonal blocks. -/
noncomputable def kudlaMillsonProd {r₁ r₂ : ℕ} (T₁ : Matrix (Fin r₁) (Fin r₁) ℚ)
    (μ₁ : Fin r₁ → L.DiscriminantGroup) (T₂ : Matrix (Fin r₂) (Fin r₂) ℚ)
    (μ₂ : Fin r₂ → L.DiscriminantGroup) (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    SpecialCycleAlgebra L :=
  ∑ B ∈ S, kudlaMillsonBlockTerm L T₁ μ₁ T₂ μ₂ B
/-- Exact Gram-block split additivity decomposing `kudlaMillsonProd` into transversal `PosDef`
cycles plus degenerate Hodge-line restriction terms with non-PSD blocks vanishing. -/
theorem kudlaMillsonProd_split {r₁ r₂ : ℕ} (T₁ : Matrix (Fin r₁) (Fin r₁) ℚ)
    (μ₁ : Fin r₁ → L.DiscriminantGroup) (T₂ : Matrix (Fin r₂) (Fin r₂) ℚ)
    (μ₂ : Fin r₂ → L.DiscriminantGroup) (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    kudlaMillsonProd L T₁ μ₁ T₂ μ₂ S =
      (∑ B ∈ transversalBlocks T₁ T₂ S,
          specialCycleClass L (blockGramMatrix T₁ B T₂) (Fin.append μ₁ μ₂)) +
        (∑ B ∈ degenerateBlocks T₁ T₂ S,
          hodgeLineOperator L
            (specialCycleClass L (blockGramMatrix T₁ B T₂) (Fin.append μ₁ μ₂))) := by
  classical
  unfold kudlaMillsonProd
  rw [← Finset.sum_filter_add_sum_filter_not S (fun B ↦ (blockGramMatrix T₁ B T₂).PosDef)]
  have htr : S.filter (fun B ↦ (blockGramMatrix T₁ B T₂).PosDef) = transversalBlocks T₁ T₂ S := by
    ext B; simp
  rw [htr]; congr 1
  · exact Finset.sum_congr rfl fun B hB ↦ by
      simp [kudlaMillsonBlockTerm, (mem_transversalBlocks_iff ..).mp hB]
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter fun B ↦ ¬ (blockGramMatrix T₁ B T₂).PosDef)
      (fun B ↦ (blockGramMatrix T₁ B T₂).PosSemidef)]
    have hzero : ∑ B ∈ (S.filter fun B ↦ ¬ (blockGramMatrix T₁ B T₂).PosDef).filter
          (fun B ↦ ¬ (blockGramMatrix T₁ B T₂).PosSemidef),
        kudlaMillsonBlockTerm L T₁ μ₁ T₂ μ₂ B = 0 :=
      Finset.sum_eq_zero fun B hB ↦ by
        have h := Finset.mem_filter.mp hB
        simp [kudlaMillsonBlockTerm, h.2, (Finset.mem_filter.mp h.1).2]
    rw [hzero, add_zero]
    have hdeg : (S.filter fun B ↦ ¬ (blockGramMatrix T₁ B T₂).PosDef).filter
          (fun B ↦ (blockGramMatrix T₁ B T₂).PosSemidef) = degenerateBlocks T₁ T₂ S := by
      ext B; simp only [Finset.mem_filter, mem_degenerateBlocks_iff]; tauto
    rw [hdeg]
    exact Finset.sum_congr rfl fun B hB ↦ by
      have hm := (mem_degenerateBlocks_iff ..).mp hB
      simp [kudlaMillsonBlockTerm, hm.2.1, hm.2.2]

/-- **Kudla–Millson Intersection Gram-Split Additivity Theorem.**
Unifies: (a) the exact tuple-set Gram-block bijection across `blockGramMatrix T₁ B T₂`,
(b) Gram-block split additivity decomposing `kudlaMillsonProd` into transversal positive-definite
cycles plus degenerate Hodge-line restriction terms, and (c) non-PSD vanishing together with
explicit rank-drop Hodge-line self-intersection on `blockGramMatrix T₀ T₀ T₀`. -/
theorem kudlaMillsonIntersection_gramSplit_additivity {r₁ r₂ : ℕ} (T₁ : Matrix (Fin r₁) (Fin r₁) ℚ)
    (μ₁ : Fin r₁ → L.DiscriminantGroup) (T₂ : Matrix (Fin r₂) (Fin r₂) ℚ)
    (μ₂ : Fin r₂ → L.DiscriminantGroup) (S : Finset (Matrix (Fin r₁) (Fin r₂) ℚ)) :
    Nonempty ((specialCycleTupleSet L T₁ μ₁ × specialCycleTupleSet L T₂ μ₂) ≃
        Σ B : Matrix (Fin r₁) (Fin r₂) ℚ,
          specialCycleTupleSet L (blockGramMatrix T₁ B T₂) (Fin.append μ₁ μ₂)) ∧
      kudlaMillsonProd L T₁ μ₁ T₂ μ₂ S =
        (∑ B ∈ transversalBlocks T₁ T₂ S,
            specialCycleClass L (blockGramMatrix T₁ B T₂) (Fin.append μ₁ μ₂)) +
          (∑ B ∈ degenerateBlocks T₁ T₂ S,
            hodgeLineOperator L
              (specialCycleClass L (blockGramMatrix T₁ B T₂) (Fin.append μ₁ μ₂))) ∧
      (∀ B : Matrix (Fin r₁) (Fin r₂) ℚ, ¬ (blockGramMatrix T₁ B T₂).PosSemidef →
        kudlaMillsonBlockTerm L T₁ μ₁ T₂ μ₂ B = 0) ∧
      (∀ {r : ℕ}, 0 < r → ∀ {T₀ : Matrix (Fin r) (Fin r) ℚ}, T₀.PosDef →
        ∀ μ₀ : Fin r → L.DiscriminantGroup,
          blockGramMatrix T₀ T₀ T₀ ∈ degenerateGramCompletions T₀ T₀ ∧
            kudlaMillsonBlockTerm L T₀ μ₀ T₀ μ₀ T₀ =
              hodgeLineOperator L
                (specialCycleClass L (blockGramMatrix T₀ T₀ T₀) (Fin.append μ₀ μ₀))) := by
  classical
  refine ⟨⟨specialCycleTupleSetEquiv L T₁ μ₁ T₂ μ₂⟩,
    kudlaMillsonProd_split L T₁ μ₁ T₂ μ₂ S,
    fun B hB ↦ by
      have hnpd : ¬ (blockGramMatrix T₁ B T₂).PosDef := fun h ↦ hB h.posSemidef
      simp [kudlaMillsonBlockTerm, hB, hnpd],
    fun {r} hr {T₀} hT₀ μ₀ ↦ ?_⟩
  have hdeg := blockGramMatrix_self_posSemidef_and_not_posDef hr hT₀
  exact ⟨⟨⟨_, rfl⟩, hdeg⟩, by simp [kudlaMillsonBlockTerm, hdeg.1, hdeg.2]⟩
end SpecialCycleAlgebraTheory

/-! ### Section 4: Explicit Signature-`(2, 2)` Realization and Positive/Negative Witnesses -/

section SignatureTwoTwoWitness
/-- Explicit `4 × 4` Gram matrix of `U ⊕ U` with hyperbolic plane `U = !![0, 1; 1, 0]`. -/
def sigTwoTwoGram : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
/-- `sigTwoTwoGram` is symmetric. -/
theorem sigTwoTwoGram_isSymm : sigTwoTwoGram.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `sigTwoTwoGram` has determinant `1` (unimodular). -/
theorem sigTwoTwoGram_det : sigTwoTwoGram.det = 1 := by decide
/-- Explicit even unimodular signature-`(2, 2)` integral lattice `U ⊕ U` on `Fin 4 → ℚ`. -/
noncomputable def sigTwoTwoLattice : TauCeti.IntegralLattice (Fin 4 → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) sigTwoTwoGram sigTwoTwoGram_isSymm
/-- Explicit bilinear-form evaluation formula on `sigTwoTwoLattice = U ⊕ U`. -/
theorem sigTwoTwoLattice_form_apply (x y : Fin 4 → ℚ) :
    sigTwoTwoLattice.form x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
  rw [sigTwoTwoLattice, TauCeti.IntegralLattice.ofGramMatrix_form]
  simp only [Matrix.toBilin_apply, Pi.basisFun_repr, Fin.sum_univ_four, Matrix.map_apply]
  have hval : ∀ i j : Fin 4, (algebraMap ℤ ℚ) (sigTwoTwoGram i j) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      then 1 else 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  simp only [hval]; norm_num
/-- `sigTwoTwoLattice` is unimodular and has subsingleton discriminant group. -/
theorem sigTwoTwoLattice_isUnimodular :
    sigTwoTwoLattice.IsUnimodular ∧ Subsingleton sigTwoTwoLattice.DiscriminantGroup := by
  have hunim : sigTwoTwoLattice.IsUnimodular := by
    unfold sigTwoTwoLattice
    rw [TauCeti.IntegralLattice.isUnimodular_iff_natAbs_gramDet_eq_one _
      (TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) sigTwoTwoGram
        sigTwoTwoGram_isSymm),
      TauCeti.IntegralLattice.gramDet_ofGramMatrix, sigTwoTwoGram_det]
    rfl
  exact ⟨hunim,
    (TauCeti.IntegralLattice.isUnimodular_iff_subsingleton_discriminantGroup _).mp hunim⟩
/-- `sigTwoTwoLattice` has signature `(2, 0, 2)` (`IsOrthogonalSignatureNTwo`). -/
theorem sigTwoTwoLattice_signature : IsOrthogonalSignatureNTwo sigTwoTwoLattice 2 := by
  have hnondeg := sigTwoTwoLattice_isUnimodular.1.nondegenerate
  have hnull : sigTwoTwoLattice.sigNull = 0 := by
    have hnotpos := (sigTwoTwoLattice.isDegenerate_iff_sigNull_pos).not.mp
      fun h ↦ ((sigTwoTwoLattice.isDegenerate_iff_not_nondegenerate).mp h) hnondeg
    omega
  have hsum : sigTwoTwoLattice.sigPos + sigTwoTwoLattice.sigNull + sigTwoTwoLattice.sigNeg = 4 := by
    simpa [Module.finrank_fin_fun] using sigTwoTwoLattice.signature_sum_eq_finrank
  let posVecs : Fin 2 → (Fin 4 → ℚ) := ![![1, 1, 0, 0], ![0, 0, 1, 1]]
  have hposOrtho : sigTwoTwoLattice.form.iIsOrtho posVecs := fun i j hij ↦ by
    dsimp [Function.onFun, posVecs]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [sigTwoTwoLattice_form_apply]; norm_num
    · rw [sigTwoTwoLattice_form_apply]; norm_num
    · exact absurd rfl hij
  have hposLe : 2 ≤ sigTwoTwoLattice.sigPos := by
    simpa [Fintype.card_fin] using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho
      sigTwoTwoLattice.form hposOrtho fun i ↦ by fin_cases i <;> simp [posVecs,
        sigTwoTwoLattice_form_apply]
  let negVecs : Fin 2 → (Fin 4 → ℚ) := ![![1, -1, 0, 0], ![0, 0, 1, -1]]
  have hnegOrtho : sigTwoTwoLattice.form.iIsOrtho negVecs := fun i j hij ↦ by
    dsimp [Function.onFun, negVecs]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [sigTwoTwoLattice_form_apply]; norm_num
    · rw [sigTwoTwoLattice_form_apply]; norm_num
    · exact absurd rfl hij
  have hnegLe : 2 ≤ sigTwoTwoLattice.sigNeg := by
    simpa [Fintype.card_fin] using LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      sigTwoTwoLattice.form hnegOrtho fun i ↦ by fin_cases i <;> simp [negVecs,
        sigTwoTwoLattice_form_apply]
  rw [isOrthogonalSignatureNTwo_iff]
  change (sigTwoTwoLattice.sigPos, sigTwoTwoLattice.sigNull, sigTwoTwoLattice.sigNeg) = (2, 0, 2)
  rw [show sigTwoTwoLattice.sigPos = 2 by omega, hnull, show sigTwoTwoLattice.sigNeg = 2 by omega]
/-- Helper for basis-sum membership in `sigTwoTwoLattice.dualCarrier`. -/
private theorem add_basis_mem_sigTwoTwoDual (i j : Fin 4) :
    Pi.basisFun ℚ (Fin 4) i + Pi.basisFun ℚ (Fin 4) j ∈ sigTwoTwoLattice.dualCarrier := by
  apply sigTwoTwoLattice.le_dualCarrier
  rw [sigTwoTwoLattice, TauCeti.IntegralLattice.ofGramMatrix_carrier]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
/-- First explicit positive-norm vector `v₁ = (1, 1, 0, 0)` of norm `2` in `U ⊕ U`. -/
noncomputable def sigTwoTwoVec₁ : sigTwoTwoLattice.dualCarrier :=
  ⟨![1, 1, 0, 0], by
    rw [show (![(1 : ℚ), 1, 0, 0] : Fin 4 → ℚ) = Pi.basisFun ℚ (Fin 4) 0 + Pi.basisFun ℚ (Fin 4) 1
      by ext k; fin_cases k <;> norm_num]; exact add_basis_mem_sigTwoTwoDual 0 1⟩
/-- Second explicit positive-norm vector `v₂ = (0, 0, 1, 1)` of norm `2` in `U ⊕ U`. -/
noncomputable def sigTwoTwoVec₂ : sigTwoTwoLattice.dualCarrier :=
  ⟨![0, 0, 1, 1], by
    rw [show (![(0 : ℚ), 0, 1, 1] : Fin 4 → ℚ) = Pi.basisFun ℚ (Fin 4) 2 + Pi.basisFun ℚ (Fin 4) 3
      by ext k; fin_cases k <;> norm_num]; exact add_basis_mem_sigTwoTwoDual 2 3⟩
/-- Explicit transversal positive-definite `2`-tuple `(v₁, v₂)` in `U ⊕ U`. -/
noncomputable def sigTwoTwoTransversalTuple : Fin 2 → sigTwoTwoLattice.dualCarrier :=
  ![sigTwoTwoVec₁, sigTwoTwoVec₂]
/-- Explicit degenerate rank-`1` self-intersection `2`-tuple `(v₁, v₁)` in `U ⊕ U`. -/
noncomputable def sigTwoTwoDegenerateTuple : Fin 2 → sigTwoTwoLattice.dualCarrier :=
  ![sigTwoTwoVec₁, sigTwoTwoVec₁]
/-- Gram matrix and positive-definiteness of `sigTwoTwoTransversalTuple`. -/
theorem sigTwoTwoTransversalTuple_posDef :
    tupleGramMatrix sigTwoTwoLattice sigTwoTwoTransversalTuple = !![(2 : ℚ), 0; 0, 2] ∧
      IsPosDefTuple sigTwoTwoLattice sigTwoTwoTransversalTuple := by
  have hgram : tupleGramMatrix sigTwoTwoLattice sigTwoTwoTransversalTuple =
      !![(2 : ℚ), 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tupleGramMatrix_apply, sigTwoTwoTransversalTuple, sigTwoTwoVec₁, sigTwoTwoVec₂,
        sigTwoTwoLattice_form_apply] <;> norm_num
  refine ⟨hgram, ?_⟩
  rw [isPosDefTuple_iff, hgram, show (!![(2 : ℚ), 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ) =
    Matrix.diagonal ![2, 2] by ext i j; fin_cases i <;> fin_cases j <;> simp]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
/-- `sigTwoTwoDegenerateTuple` has Gram matrix `!![2, 2; 2, 2]` (`PosSemidef ∧ ¬ PosDef`). -/
theorem sigTwoTwoDegenerateTuple_degenerate :
    tupleGramMatrix sigTwoTwoLattice sigTwoTwoDegenerateTuple = !![(2 : ℚ), 2; 2, 2] ∧
      (tupleGramMatrix sigTwoTwoLattice sigTwoTwoDegenerateTuple).PosSemidef ∧
      ¬ (tupleGramMatrix sigTwoTwoLattice sigTwoTwoDegenerateTuple).PosDef := by
  have hgram : tupleGramMatrix sigTwoTwoLattice sigTwoTwoDegenerateTuple =
      !![(2 : ℚ), 2; 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tupleGramMatrix_apply, sigTwoTwoDegenerateTuple, sigTwoTwoVec₁,
        sigTwoTwoLattice_form_apply] <;> norm_num
  refine ⟨hgram, ?_, ?_⟩
  · rw [hgram, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x ↦ ?_⟩
    have hval : star x ⬝ᵥ (!![(2 : ℚ), 2; 2, 2] *ᵥ x) = 2 * (x 0 + x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hval]; positivity
  · rw [hgram]; intro hpd
    have hdet : (!![(2 : ℚ), 2; 2, 2] : Matrix (Fin 2) (Fin 2) ℚ).det = 0 := by
      rw [Matrix.det_fin_two]; norm_num
    linarith [hpd.det_pos]
/-- Explicit indefinite symmetric `2 × 2` matrix `!![2, 3; 3, 2]` with determinant `-5 < 0`. -/
def indefiniteTwoByTwoMat : Matrix (Fin 2) (Fin 2) ℚ := !![2, 3; 3, 2]
/-- `indefiniteTwoByTwoMat` is NOT positive-semidefinite. -/
theorem not_posSemidef_indefiniteTwoByTwoMat : ¬ indefiniteTwoByTwoMat.PosSemidef := fun hpsd ↦ by
  have hnn := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  have hval : star ![(1 : ℚ), -1] ⬝ᵥ (indefiniteTwoByTwoMat *ᵥ ![1, -1]) = -2 := by
    simp only [indefiniteTwoByTwoMat, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num
  linarith
/-- Product `SL(2, ℝ) × SL(2, ℝ)` automorphy factor of bidegree `(k₁, k₂)` on `ProdDomain ℍ ℍ`. -/
noncomputable def upperHalfPlaneProdAutomorphyFactor (k₁ k₂ : ℤ) :
    AutomorphyFactor (SL(2, ℝ) × SL(2, ℝ)) (ProdDomain ℍ ℍ) ℂˣ :=
  prodWeightedAutomorphyFactor UpperHalfPlane.automorphyFactor UpperHalfPlane.automorphyFactor k₁ k₂
/-- Diagonal pullback of `upperHalfPlaneProdAutomorphyFactor k₁ k₂` yields weight `k₁ + k₂`. -/
theorem diagPullback_upperHalfPlaneProdAutomorphyFactor (k₁ k₂ : ℤ) :
    pullbackAutomorphyFactor (MonoidHom.prod (MonoidHom.id SL(2, ℝ)) (MonoidHom.id SL(2, ℝ)))
      ProdDomain.diag ProdDomain.diag_smul (upperHalfPlaneProdAutomorphyFactor k₁ k₂) =
      UpperHalfPlane.automorphyFactor ^ (k₁ + k₂) :=
  diagPullback_prodWeightedAutomorphyFactor_self UpperHalfPlane.automorphyFactor k₁ k₂
/-- Positive-definite `n × n` real symmetric cone `{A : Matrix (Fin n) (Fin n) ℝ | A.PosDef}`. -/
def posDefSymmetricCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {A | A.PosDef}
/-- Membership characterization for `posDefSymmetricCone`. -/
@[simp, grind =] theorem mem_posDefSymmetricCone_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ posDefSymmetricCone n ↔ A.PosDef := Iff.rfl
/-- `posDefSymmetricCone n` is closed under addition and positive real scaling. -/
theorem posDefSymmetricCone_convexCone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ posDefSymmetricCone n) (hB : B ∈ posDefSymmetricCone n) {t : ℝ} (ht : 0 < t) :
    A + B ∈ posDefSymmetricCone n ∧ t • A ∈ posDefSymmetricCone n := by
  refine ⟨hA.add hB, ?_⟩
  rw [mem_posDefSymmetricCone_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    star_trivial]; rw [show A j i = A i j by simpa using congrFun (congrFun hA.isHermitian i) j],
    fun x hx ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
                  exact mul_pos ht (hA.dotProduct_mulVec_pos hx)⟩
/-- Explicit cone separation: `!![2, 0; 0, 2] ∈ posDefSymmetricCone 2` while
`!![2, 3; 3, 2] ∉ posDefSymmetricCone 2`. -/
theorem posDefSymmetricCone_two_separation :
    (!![(2 : ℝ), 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∈ posDefSymmetricCone 2 ∧
      (!![(2 : ℝ), 3; 3, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∉ posDefSymmetricCone 2 := by
  refine ⟨?_, fun hpd ↦ ?_⟩
  · rw [mem_posDefSymmetricCone_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
    have hval : star x ⬝ᵥ (!![(2 : ℝ), 0; 0, 2] *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]
  · have hpos := hpd.dotProduct_mulVec_pos (x := ![(1 : ℝ), -1]) fun h0 ↦ by
      have h1 := congr_fun h0 0; norm_num at h1
    have hval : star ![(1 : ℝ), -1] ⬝ᵥ (!![(2 : ℝ), 3; 3, 2] *ᵥ ![1, -1]) = -2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    linarith

/-- **Signature-`(2, 2)` Deligne-Cone Positive and Negative Witness Theorem.**
Bundles the concrete signature-`(2, 2)` unimodular lattice `U ⊕ U`, its transversal positive-
definite `2`-tuple `(v₁, v₂)` with `2`-dimensional orthogonal complement, its degenerate rank-`1`
self-intersection tuple `(v₁, v₁)` triggering Hodge-line restriction, the indefinite vanishing
witness `!![2, 3; 3, 2]`, cone separation in `posDefSymmetricCone 2`, and diagonal weight-addition
pullback of `upperHalfPlaneProdAutomorphyFactor` on `ℍ × ℍ`. -/
theorem signatureTwoTwo_deligneCone_witness :
    (IsOrthogonalSignatureNTwo sigTwoTwoLattice 2 ∧
        Subsingleton sigTwoTwoLattice.DiscriminantGroup) ∧
      (IsPosDefTuple sigTwoTwoLattice sigTwoTwoTransversalTuple ∧
        tupleGramMatrix sigTwoTwoLattice sigTwoTwoTransversalTuple = !![(2 : ℚ), 0; 0, 2] ∧
        Module.finrank ℚ (tupleOrthogonal sigTwoTwoLattice sigTwoTwoTransversalTuple) = 2) ∧
      ((tupleGramMatrix sigTwoTwoLattice sigTwoTwoDegenerateTuple).PosSemidef ∧
        ¬ (tupleGramMatrix sigTwoTwoLattice sigTwoTwoDegenerateTuple).PosDef) ∧
      (¬ indefiniteTwoByTwoMat.PosSemidef ∧
        specialCycleClass sigTwoTwoLattice indefiniteTwoByTwoMat 0 = 0) ∧
      ((!![(2 : ℝ), 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∈ posDefSymmetricCone 2 ∧
        (!![(2 : ℝ), 3; 3, 2] : Matrix (Fin 2) (Fin 2) ℝ) ∉ posDefSymmetricCone 2) ∧
      (∀ k₁ k₂ : ℤ,
        pullbackAutomorphyFactor
            (MonoidHom.prod (MonoidHom.id SL(2, ℝ)) (MonoidHom.id SL(2, ℝ)))
            ProdDomain.diag ProdDomain.diag_smul (upperHalfPlaneProdAutomorphyFactor k₁ k₂) =
          UpperHalfPlane.automorphyFactor ^ (k₁ + k₂)) := by
  have htr := sigTwoTwoTransversalTuple_posDef
  have hfin := htr.2.rank_le_sigPos_and_finrank_tupleOrthogonal.2
  rw [sigTwoTwoLattice_signature.sig_and_finrank.2.2.2.1] at hfin
  refine ⟨⟨sigTwoTwoLattice_signature, sigTwoTwoLattice_isUnimodular.2⟩, ⟨htr.2, htr.1, hfin⟩,
    ⟨sigTwoTwoDegenerateTuple_degenerate.2.1, sigTwoTwoDegenerateTuple_degenerate.2.2⟩,
    ⟨not_posSemidef_indefiniteTwoByTwoMat,
      specialCycleClass_eq_zero_of_not_posSemidef sigTwoTwoLattice
        not_posSemidef_indefiniteTwoByTwoMat 0⟩,
    posDefSymmetricCone_two_separation, diagPullback_upperHalfPlaneProdAutomorphyFactor⟩

/-- Concrete nonempty-support Kudla–Millson intersection witness on `sigTwoTwoLattice` separating
transversal `!![2, 0; 0, 2]`, degenerate Hodge-line `!![2, 2; 2, 2]`, and vanishing indefinite
`!![2, 3; 3, 2]` blocks via `kudlaMillsonIntersection_gramSplit_additivity`. -/
theorem sigTwoTwoKudlaMillsonProdWitness :
    let T₁ : Matrix (Fin 1) (Fin 1) ℚ := !![(2 : ℚ)]
    let S : Finset (Matrix (Fin 1) (Fin 1) ℚ) := {!![(0 : ℚ)], !![(2 : ℚ)], !![(3 : ℚ)]}
    transversalBlocks T₁ T₁ S = {!![(0 : ℚ)]} ∧
      degenerateBlocks T₁ T₁ S = {!![(2 : ℚ)]} ∧
      kudlaMillsonBlockTerm sigTwoTwoLattice T₁ 0 T₁ 0 !![(3 : ℚ)] = 0 ∧
      kudlaMillsonProd sigTwoTwoLattice T₁ 0 T₁ 0 S =
        specialCycleClass sigTwoTwoLattice !![(2 : ℚ), 0; 0, 2] 0 +
          hodgeLineOperator sigTwoTwoLattice
            (specialCycleClass sigTwoTwoLattice !![(2 : ℚ), 2; 2, 2] 0) ∧
      kudlaMillsonProd sigTwoTwoLattice T₁ 0 T₁ 0 S ≠ 0 := by
  classical
  dsimp only
  let T₁ : Matrix (Fin 1) (Fin 1) ℚ := !![(2 : ℚ)]
  let S : Finset (Matrix (Fin 1) (Fin 1) ℚ) := {!![(0 : ℚ)], !![(2 : ℚ)], !![(3 : ℚ)]}
  have hB0 : blockGramMatrix T₁ !![(0 : ℚ)] T₁ = !![(2 : ℚ), 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB2 : blockGramMatrix T₁ !![(2 : ℚ)] T₁ = !![(2 : ℚ), 2; 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB3 : blockGramMatrix T₁ !![(3 : ℚ)] T₁ = indefiniteTwoByTwoMat := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpd0 : (blockGramMatrix T₁ !![(0 : ℚ)] T₁).PosDef := by
    rw [hB0, ← sigTwoTwoTransversalTuple_posDef.1]
    exact isPosDefTuple_iff.mp sigTwoTwoTransversalTuple_posDef.2
  have hdeg2 : (blockGramMatrix T₁ !![(2 : ℚ)] T₁).PosSemidef ∧
      ¬ (blockGramMatrix T₁ !![(2 : ℚ)] T₁).PosDef := by
    simpa [hB2, sigTwoTwoDegenerateTuple_degenerate.1] using sigTwoTwoDegenerateTuple_degenerate.2
  have hnp3 : ¬ (blockGramMatrix T₁ !![(3 : ℚ)] T₁).PosSemidef :=
    hB3 ▸ not_posSemidef_indefiniteTwoByTwoMat
  have htr : transversalBlocks T₁ T₁ S = {!![(0 : ℚ)]} := by
    ext B; simp only [mem_transversalBlocks_iff, S, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hB, hpd⟩ ↦ by rcases hB with rfl | rfl | rfl; exacts [rfl, (hdeg2.2 hpd).elim,
        (hnp3 hpd.posSemidef).elim], fun h ↦ ⟨Or.inl h, h ▸ hpd0⟩⟩
  have hdeg : degenerateBlocks T₁ T₁ S = {!![(2 : ℚ)]} := by
    ext B; simp only [mem_degenerateBlocks_iff, S, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hB, hpsd, hnpd⟩ ↦ by rcases hB with rfl | rfl | rfl; exacts [(hnpd hpd0).elim, rfl,
        (hnp3 hpsd).elim], fun h ↦ ⟨Or.inr (Or.inl h), h ▸ hdeg2.1, h ▸ hdeg2.2⟩⟩
  obtain ⟨_, hsplit, hindef, _⟩ :=
    kudlaMillsonIntersection_gramSplit_additivity sigTwoTwoLattice T₁ 0 T₁ 0 S
  have hμ : Fin.append (0 : Fin 1 → sigTwoTwoLattice.DiscriminantGroup)
      (0 : Fin 1 → sigTwoTwoLattice.DiscriminantGroup) =
      (0 : Fin 2 → sigTwoTwoLattice.DiscriminantGroup) := funext fun k ↦ by fin_cases k <;> rfl
  have hprod : kudlaMillsonProd sigTwoTwoLattice T₁ 0 T₁ 0 S =
      specialCycleClass sigTwoTwoLattice !![(2 : ℚ), 0; 0, 2] 0 +
        hodgeLineOperator sigTwoTwoLattice
          (specialCycleClass sigTwoTwoLattice !![(2 : ℚ), 2; 2, 2] 0) := by
    rw [hsplit, htr, hdeg, Finset.sum_singleton, Finset.sum_singleton, hB0, hB2, hμ]
  have hne : kudlaMillsonProd sigTwoTwoLattice T₁ 0 T₁ 0 S ≠ 0 := by
    let G₁ : SpecialCycleGenerator sigTwoTwoLattice := ⟨2, 0, !![(2 : ℚ), 0; 0, 2], 0⟩
    rw [hprod, specialCycleClass, specialCycleClass, hodgeWeightedCycleClass,
      hodgeLineOperator_hodgeWeightedCycleClass, hodgeWeightedCycleClass,
      ite_eq_left (hB0 ▸ hpd0.posSemidef), ite_eq_left (hB2 ▸ hdeg2.1)]
    intro h0
    have hval := congrArg (fun f : SpecialCycleAlgebra sigTwoTwoLattice ↦ f G₁) h0
    simp [G₁] at hval
  exact ⟨htr, hdeg, hindef !![(3 : ℚ)] hnp3, hprod, hne⟩
end SignatureTwoTwoWitness
end NumberTheory.DeligneTorusConeLattice
