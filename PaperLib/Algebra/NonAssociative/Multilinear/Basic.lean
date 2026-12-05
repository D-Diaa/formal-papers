module

public import PaperLib.LinearAlgebra.Multilinear.Derivation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Derivations, Ideals, Local Rigidity, and Direct Products of Multilinear Algebras

An $\iota$-ary multilinear algebra over a commutative ring $R$ consists of an $R$-module $M$
equipped with a multilinear multiplication $\mu : M^\iota \to M$, represented on Mathlib's canonical
carrier `MultilinearMap R (fun _ : ι ↦ M) M`. This module develops the structural, Lie-theoretic,
and local-rigidity foundations of multilinear algebras:

1. *Derivations, homomorphisms, and automorphisms*:
   `PaperLib.MultilinearMap.IsDerivation`, its bridge to `LinearMap.multilinearDerivation`, the
   commutator Lie subalgebra `PaperLib.MultilinearMap.derivationLieAlgebra`, homomorphisms
   `PaperLib.MultilinearMap.IsAlgHom`, isomorphisms `PaperLib.MultilinearMap.AlgEquiv`, the
   automorphism group `PaperLib.MultilinearMap.AlgAut`, and conjugation
   `PaperLib.MultilinearMap.AlgEquiv.conjDerivation` on derivation Lie algebras.
2. *Ideals, derived submodule, and simplicity*:
   Absorbing submodules `PaperLib.MultilinearMap.IsIdeal`, the derived submodule
   `PaperLib.MultilinearMap.derivedSubmodule`, and simplicity `PaperLib.MultilinearMap.IsSimple`
   with perfection (`derivedSubmodule μ = ⊤`) and isomorphism invariance.
3. *Local derivations and $2$-local derivations*:
   Linear local derivations `PaperLib.MultilinearMap.IsLocalDerivation`, the submodule
   `PaperLib.MultilinearMap.localDerivationSubmodule`, proper local derivations
   `PaperLib.MultilinearMap.IsProperLocalDerivation`, not-necessarily-linear $2$-local derivations
   `PaperLib.MultilinearMap.IsTwoLocalDerivation`, homogeneity, closure laws, and conjugation
   invariance.
4. *Skew-symmetric rigidity and automatic linearity*:
   Over any commutative ring $R$ (without `Invertible 2`), zero-diagonal skew-symmetry of
   `derivationLieAlgebra μ` in a finite basis `b` forces zero-diagonal skew-symmetry of every local
   derivation and automatic $R$-linearity of every $2$-local derivation $\Delta : M \to M$ via
   $L_{ij} = -b_j^*(\Delta(b_i))$; a coordinate-free counterpart establishes automatic linearity
   with respect to any left-separating bilinear form `B : LinearMap.BilinForm R M`.
5. *Finite direct product reduction and separation witnesses over $\mathbb{Q}$*:
   Coordinatewise product `PaperLib.MultilinearMap.piMul` on `∀ s : σ, M s`; when
   `2 ≤ Fintype.card ι` and each factor is perfect, derivations decompose diagonally via
   `PaperLib.MultilinearMap.derivationLieAlgebraPiEquiv`, reducing local and $2$-local derivation
   rigidity to the factors. Concrete $\mathbb{Q}$-witnesses separate local and $2$-local rigidity on
   `0` and instantiate simplicity, skew-symmetric rigidity, and product rigidity on
   `PaperLib.MultilinearMap.crossMulRat`.

## Main definitions

* `PaperLib.MultilinearMap.IsDerivation`, `PaperLib.MultilinearMap.derivationLieAlgebra`,
  `PaperLib.MultilinearMap.IsAlgHom`, `PaperLib.MultilinearMap.AlgEquiv`,
  `PaperLib.MultilinearMap.AlgAut`, `PaperLib.MultilinearMap.AlgEquiv.conjDerivation`: derivations,
  derivation Lie algebra, homomorphisms, automorphism group, and conjugation Lie equivalence.
* `PaperLib.MultilinearMap.IsIdeal`, `PaperLib.MultilinearMap.derivedSubmodule`,
  `PaperLib.MultilinearMap.IsSimple`: multilinear ideals, derived submodule, and simple multilinear
  algebras.
* `PaperLib.MultilinearMap.IsLocalDerivation`, `PaperLib.MultilinearMap.localDerivationSubmodule`,
  `PaperLib.MultilinearMap.IsProperLocalDerivation`,
  `PaperLib.MultilinearMap.AlgEquiv.localDerivationSubmoduleEquiv`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation`: local and $2$-local derivations and conjugation
  transport.
* `PaperLib.MultilinearMap.IsTwoLocalDerivation.linearMapOfSkewToMatrix`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.linearMapOfBilinFormSkew`,
  `PaperLib.MultilinearMap.piMul`, `PaperLib.MultilinearMap.piDerivation`,
  `PaperLib.MultilinearMap.derivationLieAlgebraPiEquiv`,
  `PaperLib.MultilinearMap.zeroNonlinearTwoLocal`, `PaperLib.MultilinearMap.crossMulRat`:
  realizations of linear maps from skew-symmetric $2$-local derivations, direct product
  constructions, and concrete $\mathbb{Q}$-witnesses.

## Main results

* `PaperLib.MultilinearMap.IsSimple.derivedSubmodule_eq_top`,
  `PaperLib.MultilinearMap.AlgEquiv.isSimple_iff`: perfection and isomorphism invariance of simple
  multilinear algebras.
* `PaperLib.MultilinearMap.IsLocalDerivation.toMatrix_apply_self_eq_zero`,
  `PaperLib.MultilinearMap.IsLocalDerivation.transpose_toMatrix_eq_neg`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.existsUnique_linearMap_of_skew_toMatrix`,
  `PaperLib.MultilinearMap.IsLocalDerivation.mem_derivationLieAlgebra_of_iff_skew_toMatrix`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.existsUnique_derivation_of_iff_skew_toMatrix`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.existsUnique_linearMap_of_separatingLeft`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.existsUnique_linearMap_of_isSymm_of_separatingLeft`:
  skew-symmetric local rigidity and automatic linearity in finite bases and for bilinear forms.
* `PaperLib.MultilinearMap.IsLocalDerivation.mem_derivationLieAlgebra_piMul`,
  `PaperLib.MultilinearMap.IsTwoLocalDerivation.exists_derivation_piMul`,
  `PaperLib.MultilinearMap.isTwoLocalDerivation_zeroNonlinearTwoLocal`,
  `PaperLib.MultilinearMap.not_exists_linearMap_eq_zeroNonlinearTwoLocal`,
  `PaperLib.MultilinearMap.exists_derivation_piMul_crossMulRat`: direct product reduction and
  concrete $\mathbb{Q}$ separation and rigidity witnesses.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, 1998, ISBN 3-540-64243-9.
* R. V. Kadison, *Local derivations*, J. Algebra **130** (1990), no. 2, 494–509,
  DOI `10.1016/0021-8693(90)90095-6`.
* P. Šemrl, *Local automorphisms and derivations on $\mathcal{B}(\mathcal{H})$*, Proc. Amer. Math.
  Soc. **125** (1997), no. 9, 2677–2680, DOI `10.1090/s0002-9939-97-04073-2`.
* J. A. de Azcárraga and J. M. Izquierdo, *$n$-ary algebras: a review with applications*, J. Phys.
  A **43** (2010), no. 29, 293001, DOI `10.1088/1751-8113/43/29/293001`.
-/

public section

open Function Finset
open scoped Matrix

namespace PaperLib.MultilinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Derivations, homomorphisms, and automorphisms of multilinear algebras -/

section Derivations
variable {R ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]

/-- An `R`-linear endomorphism `D : Module.End R M` is a **derivation** of an `ι`-ary multilinear
algebra `μ` if `D (μ x) = ∑ i : ι, μ (Function.update x i (D (x i)))` for all `x : ι → M`. -/
def IsDerivation (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (D : Module.End R M) : Prop :=
  ∀ x : ι → M, D (μ x) = ∑ i : ι, μ (Function.update x i (D (x i)))

/-- Explicit Leibniz formula defining `PaperLib.MultilinearMap.IsDerivation`. -/
theorem isDerivation_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (D : Module.End R M) :
    IsDerivation μ D = ∀ x : ι → M, D (μ x) = ∑ i : ι, μ (Function.update x i (D (x i))) := by
  rfl

@[grind =] theorem isDerivation_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {D : Module.End R M} :
    IsDerivation μ D ↔ ∀ x : ι → M, D (μ x) = ∑ i : ι, μ (Function.update x i (D (x i))) := Iff.rfl

/-- Bridge between `PaperLib.MultilinearMap.IsDerivation` and `LinearMap.multilinearDerivation`. -/
theorem isDerivation_iff_compMultilinearMap_eq_multilinearDerivation
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {D : Module.End R M} :
    IsDerivation μ D ↔ D.compMultilinearMap μ = LinearMap.multilinearDerivation D μ := by
  rw [isDerivation_iff, _root_.MultilinearMap.ext_iff]; simp

/-- The **derivation Lie algebra** `Der(μ)` of `μ`, realized as a Lie subalgebra of
`Module.End R M` under the commutator bracket `⁅D₁, D₂⁆ = D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁`. -/
def derivationLieAlgebra (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    LieSubalgebra R (Module.End R M) where
  carrier := {D | IsDerivation μ D}
  add_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isDerivation_iff_compMultilinearMap_eq_multilinearDerivation] at h₁ h₂ ⊢
    ext x; simp [DFunLike.congr_fun h₁ x, DFunLike.congr_fun h₂ x]
  zero_mem' := by simp [isDerivation_iff]
  smul_mem' c {D} hD := by
    rw [Set.mem_ofPred_eq, isDerivation_iff_compMultilinearMap_eq_multilinearDerivation] at hD ⊢
    ext x; simp [DFunLike.congr_fun hD x, Finset.smul_sum]
  lie_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isDerivation_iff_compMultilinearMap_eq_multilinearDerivation] at h₁ h₂ ⊢
    have hcomp₁₂ : (D₁ ∘ₗ D₂).compMultilinearMap μ =
        D₂.multilinearDerivation (D₁.multilinearDerivation μ) := by
      calc (D₁ ∘ₗ D₂).compMultilinearMap μ = D₁.compMultilinearMap (D₂.compMultilinearMap μ) := rfl
        _ = D₁.compMultilinearMap (D₂.multilinearDerivation μ) := by rw [h₂]
        _ = D₂.multilinearDerivation (D₁.compMultilinearMap μ) :=
          (LinearMap.multilinearDerivation_compMultilinearMap D₂ D₁ μ).symm
        _ = D₂.multilinearDerivation (D₁.multilinearDerivation μ) := by rw [h₁]
    have hcomp₂₁ : (D₂ ∘ₗ D₁).compMultilinearMap μ =
        D₁.multilinearDerivation (D₂.multilinearDerivation μ) := by
      calc (D₂ ∘ₗ D₁).compMultilinearMap μ = D₂.compMultilinearMap (D₁.compMultilinearMap μ) := rfl
        _ = D₂.compMultilinearMap (D₁.multilinearDerivation μ) := by rw [h₁]
        _ = D₁.multilinearDerivation (D₂.compMultilinearMap μ) :=
          (LinearMap.multilinearDerivation_compMultilinearMap D₁ D₂ μ).symm
        _ = D₁.multilinearDerivation (D₂.multilinearDerivation μ) := by rw [h₂]
    have hsub : (⁅D₁, D₂⁆ : Module.End R M).compMultilinearMap μ =
        (D₁ ∘ₗ D₂).compMultilinearMap μ - (D₂ ∘ₗ D₁).compMultilinearMap μ := by
      ext x; simp [Ring.lie_def]
    rw [hsub, hcomp₁₂, hcomp₂₁, LinearMap.multilinearDerivation_multilinearDerivation_sub]
    simp [Ring.lie_def, Module.End.mul_eq_comp]

@[simp, grind =] theorem mem_derivationLieAlgebra
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {D : Module.End R M} : D ∈ derivationLieAlgebra μ ↔ IsDerivation μ D := Iff.rfl

namespace derivationLieAlgebra

/-- **Multilinear Leibniz law** for bundled elements of
`PaperLib.MultilinearMap.derivationLieAlgebra`. -/
theorem leibniz {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (D : derivationLieAlgebra μ) (x : ι → M) :
    (D : Module.End R M) (μ x) =
      ∑ i : ι, μ (Function.update x i ((D : Module.End R M) (x i))) := D.2 x

/-- Bundled derivations in `PaperLib.MultilinearMap.derivationLieAlgebra` are determined pointwise
on `M`. -/
@[ext] theorem ext {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {D E : derivationLieAlgebra μ}
    (h : ∀ x : M, (D : Module.End R M) x = (E : Module.End R M) x) : D = E :=
  Subtype.ext (LinearMap.ext h)

end derivationLieAlgebra
end Derivations

section HomAndEquiv
variable {R ι M M' M'' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- An `R`-linear map `f : M →ₗ[R] M'` is a **multilinear algebra homomorphism** from `μ` to `μ'`
if `f (μ x) = μ' (fun i ↦ f (x i))` for every `x : ι → M`. -/
def IsAlgHom (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M') (f : M →ₗ[R] M') : Prop :=
  ∀ x : ι → M, f (μ x) = μ' (fun i ↦ f (x i))

/-- Explicit definition of `PaperLib.MultilinearMap.IsAlgHom`. -/
theorem isAlgHom_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M') (f : M →ₗ[R] M') :
    IsAlgHom μ μ' f = ∀ x : ι → M, f (μ x) = μ' (fun i ↦ f (x i)) := by rfl

@[grind =] theorem isAlgHom_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} {f : M →ₗ[R] M'} :
    IsAlgHom μ μ' f ↔ ∀ x : ι → M, f (μ x) = μ' (fun i ↦ f (x i)) := Iff.rfl

/-- An `R`-linear isomorphism between multilinear algebras `μ` and `μ'` preserving the multilinear
operation. -/
structure AlgEquiv (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M') extends M ≃ₗ[R] M' where
  /-- Compatibility of the underlying `R`-linear equivalence with `μ` and `μ'`. -/
  map_multilinear' : ∀ x : ι → M, toLinearEquiv (μ x) = μ' (fun i ↦ toLinearEquiv (x i))

/-- The automorphism group carrier `Aut(μ)` of a multilinear algebra `μ`. -/
abbrev AlgAut (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) := AlgEquiv μ μ

namespace AlgEquiv
variable {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
  {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'}
  {μ'' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M'') M''}

attribute [coe] AlgEquiv.toLinearEquiv

/-- Coercion from `PaperLib.MultilinearMap.AlgEquiv` to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (AlgEquiv μ μ') (M ≃ₗ[R] M') :=
  ⟨AlgEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `PaperLib.MultilinearMap.AlgEquiv` (inducing `FunLike` via
`EquivLike`). -/
instance instEquivLike : EquivLike (AlgEquiv μ μ') M M' where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h)

/-- `LinearEquivClass` instance on `PaperLib.MultilinearMap.AlgEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (AlgEquiv μ μ') R M M' where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp, norm_cast] theorem coe_toLinearEquiv (e : AlgEquiv μ μ') : ⇑(e : M ≃ₗ[R] M') = e := rfl

@[simp] theorem mk_apply (e : M ≃ₗ[R] M') (h) (x : M) : (⟨e, h⟩ : AlgEquiv μ μ') x = e x := rfl

/-- Applying an `AlgEquiv` to `μ x` pushes the equivalence into each coordinate of `μ'`. -/
@[simp, grind =] theorem apply_multilinear (e : AlgEquiv μ μ') (x : ι → M) :
    e (μ x) = μ' (fun i ↦ e (x i)) := e.map_multilinear' x

/-- Every `AlgEquiv` defines a multilinear algebra homomorphism via its underlying linear map. -/
theorem isAlgHom (e : AlgEquiv μ μ') : IsAlgHom μ μ' e.toLinearEquiv.toLinearMap :=
  e.apply_multilinear

/-- Two multilinear algebra equivalences are equal if they agree pointwise on `M`. -/
@[ext] theorem ext {e₁ e₂ : AlgEquiv μ μ'} (h : ∀ x : M, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity equivalence on a multilinear algebra `μ`. -/
@[expose] def refl (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : AlgEquiv μ μ :=
  ⟨LinearEquiv.refl R M, fun _ ↦ rfl⟩

/-- `AlgEquiv μ μ` is inhabited by `AlgEquiv.refl μ`. -/
instance instInhabited : Inhabited (AlgEquiv μ μ) := ⟨refl μ⟩

@[simp, grind =] theorem refl_apply (x : M) : refl μ x = x := rfl

/-- Inverse of a multilinear algebra equivalence. -/
@[expose, symm] def symm (e : AlgEquiv μ μ') : AlgEquiv μ' μ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_multilinear' y := e.toLinearEquiv.injective <| by
    have hlhs : e (e.toLinearEquiv.symm (μ' y)) = μ' y := e.toLinearEquiv.apply_symm_apply (μ' y)
    change e (e.toLinearEquiv.symm (μ' y)) = e (μ (fun i ↦ e.toLinearEquiv.symm (y i)))
    rw [hlhs, e.apply_multilinear]
    exact congrArg μ' (funext fun i ↦ (e.toLinearEquiv.apply_symm_apply (y i)).symm)

@[simp] theorem coe_toLinearEquiv_symm (e : AlgEquiv μ μ') :
    ⇑(e : M ≃ₗ[R] M').symm = e.symm := rfl

@[simp, grind =] theorem symm_apply_apply (e : AlgEquiv μ μ') (x : M) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : AlgEquiv μ μ') (y : M') : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : AlgEquiv μ μ') : e.symm.symm = e := rfl

/-- Composition of multilinear algebra equivalences. -/
@[expose, trans] def trans (e₁ : AlgEquiv μ μ') (e₂ : AlgEquiv μ' μ'') : AlgEquiv μ μ'' where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_multilinear' x := by simp

@[simp, grind =] theorem trans_apply (e₁ : AlgEquiv μ μ') (e₂ : AlgEquiv μ' μ'') (x : M) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem self_trans_symm (e : AlgEquiv μ μ') : e.trans e.symm = refl μ :=
  ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : AlgEquiv μ μ') : e.symm.trans e = refl μ' :=
  ext e.apply_symm_apply

/-- Automorphism group structure on `AlgAut μ = AlgEquiv μ μ` under `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (AlgEquiv μ μ) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl μ
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := self_trans_symm

@[simp] theorem one_apply (x : M) : (1 : AlgEquiv μ μ) x = x := rfl

@[simp] theorem mul_apply (e₁ e₂ : AlgEquiv μ μ) (x : M) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp] theorem inv_apply (e : AlgEquiv μ μ) (x : M) : e⁻¹ x = e.symm x := rfl

end AlgEquiv
end HomAndEquiv

section ConjDerivation
variable {R ι M M' : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
  {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'}

namespace AlgEquiv

private lemma lieConj_mem_derivationLieAlgebra (e : AlgEquiv μ μ') {D : Module.End R M}
    (hD : D ∈ derivationLieAlgebra μ) :
    e.toLinearEquiv.lieConj D ∈ derivationLieAlgebra μ' := fun y ↦ by
  let x : ι → M := fun i ↦ e.symm (y i)
  have hy : y = fun i ↦ e (x i) := funext fun i ↦ (e.apply_symm_apply (y i)).symm
  have hμy : e.symm (μ' y) = μ x := by rw [hy, ← e.apply_multilinear, e.symm_apply_apply]
  simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
    coe_toLinearEquiv, coe_toLinearEquiv_symm]
  rw [hμy, hD x, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.apply_multilinear]
  refine congrArg μ' (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hji
  · simp [x]
  · simp [x, hji]

/-- Conjugating an endomorphism `D` by `e : AlgEquiv μ μ'` preserves and reflects membership in
`PaperLib.MultilinearMap.derivationLieAlgebra`. -/
theorem lieConj_mem_derivationLieAlgebra_iff (e : AlgEquiv μ μ') {D : Module.End R M} :
    e.toLinearEquiv.lieConj D ∈ derivationLieAlgebra μ' ↔ D ∈ derivationLieAlgebra μ := by
  refine ⟨fun h ↦ ?_, e.lieConj_mem_derivationLieAlgebra⟩
  have h' := e.symm.lieConj_mem_derivationLieAlgebra h
  have hEq : e.symm.toLinearEquiv.lieConj (e.toLinearEquiv.lieConj D) = D := by ext x; simp
  rwa [hEq] at h'

/-- Conjugation by `e : AlgEquiv μ μ'` induces an `R`-Lie algebra isomorphism
`derivationLieAlgebra μ ≃ₗ⁅R⁆ derivationLieAlgebra μ'` sending `D` to
`e.toLinearEquiv ∘ₗ D ∘ₗ e.symm.toLinearEquiv`. -/
def conjDerivation (e : AlgEquiv μ μ') :
    derivationLieAlgebra μ ≃ₗ⁅R⁆ derivationLieAlgebra μ' :=
  LieEquiv.ofSubalgebras _ _ e.toLinearEquiv.lieConj <| by
    refine SetLike.ext fun D' ↦ ?_
    obtain ⟨D, rfl⟩ := e.toLinearEquiv.lieConj.surjective D'
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, e.lieConj_mem_derivationLieAlgebra_iff]

/-- Underlying endomorphism composition formula for
`PaperLib.MultilinearMap.AlgEquiv.conjDerivation`. -/
theorem coe_conjDerivation (e : AlgEquiv μ μ') (D : derivationLieAlgebra μ) :
    (e.conjDerivation D : Module.End R M') =
      e.toLinearEquiv.toLinearMap ∘ₗ (D : Module.End R M) ∘ₗ e.symm.toLinearEquiv.toLinearMap := by
  ext y; simp [conjDerivation]

@[simp, grind =] theorem conjDerivation_apply (e : AlgEquiv μ μ') (D : derivationLieAlgebra μ)
    (y : M') : (e.conjDerivation D : Module.End R M') y = e ((D : Module.End R M) (e.symm y)) := by
  simp [conjDerivation]

@[simp, grind =] theorem conjDerivation_symm_apply (e : AlgEquiv μ μ')
    (D : derivationLieAlgebra μ') (x : M) :
    (e.conjDerivation.symm D : Module.End R M) x = e.symm ((D : Module.End R M') (e x)) := by
  simp [conjDerivation]

end AlgEquiv
end ConjDerivation

/-! ### 2. Ideals, derived submodule, and simplicity -/

section IdealsAndSimplicity
variable {R ι M M' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- A submodule `I : Submodule R M` is an **ideal** of `μ` if `μ x ∈ I` whenever some coordinate
`x i` belongs to `I`. -/
def IsIdeal (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) (I : Submodule R M) : Prop :=
  ∀ (i : ι) (x : ι → M), x i ∈ I → μ x ∈ I

/-- Explicit definition of `PaperLib.MultilinearMap.IsIdeal`. -/
theorem isIdeal_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) (I : Submodule R M) :
    IsIdeal μ I = ∀ (i : ι) (x : ι → M), x i ∈ I → μ x ∈ I := by rfl

@[grind =] theorem isIdeal_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {I : Submodule R M} :
    IsIdeal μ I ↔ ∀ (i : ι) (x : ι → M), x i ∈ I → μ x ∈ I := Iff.rfl

/-- The zero submodule `⊥` is an ideal of every multilinear algebra. -/
theorem isIdeal_bot (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : IsIdeal μ ⊥ := by
  intro i x hx; rw [Submodule.mem_bot] at hx ⊢; exact μ.map_coord_zero i hx

/-- The improper submodule `⊤` is an ideal of every multilinear algebra. -/
theorem isIdeal_top (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : IsIdeal μ ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- The sum `I ⊔ J` of two ideals of `μ` is an ideal of `μ`. -/
theorem IsIdeal.sup {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {I J : Submodule R M}
    (hI : IsIdeal μ I) (hJ : IsIdeal μ J) : IsIdeal μ (I ⊔ J) := by
  classical
  intro i x hxi
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxi
  have hx : x = Function.update x i (y + z) := by rw [hyz, Function.update_eq_self]
  rw [hx, μ.map_update_add]
  refine Submodule.add_mem_sup (hI i _ ?_) (hJ i _ ?_) <;> simp [hy, hz]

/-- The intersection `I ⊓ J` of two ideals of `μ` is an ideal of `μ`. -/
theorem IsIdeal.inf {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {I J : Submodule R M}
    (hI : IsIdeal μ I) (hJ : IsIdeal μ J) : IsIdeal μ (I ⊓ J) :=
  fun i x hx ↦ ⟨hI i x hx.1, hJ i x hx.2⟩

/-- Pushing an ideal forward along `e : AlgEquiv μ μ'` yields an ideal of `μ'`. -/
theorem IsIdeal.map {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    {I : Submodule R M} (hI : IsIdeal μ I) :
    IsIdeal μ' (I.map e.toLinearEquiv.toLinearMap) := by
  rintro i y ⟨a, ha, hai⟩
  refine ⟨μ (fun j ↦ e.symm (y j)), hI i _ ?_, by simp [AlgEquiv.apply_multilinear]⟩
  have hsymm : e.symm (y i) = a := by rw [← hai]; exact e.symm_apply_apply a
  simpa [hsymm] using ha

/-- The **derived submodule** `[M, …, M]_μ` of `μ`, defined as `Submodule.span R (Set.range μ)`. -/
def derivedSubmodule (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : Submodule R M :=
  Submodule.span R (Set.range μ)

/-- Explicit span formula for `PaperLib.MultilinearMap.derivedSubmodule`. -/
theorem derivedSubmodule_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    derivedSubmodule μ = Submodule.span R (Set.range μ) := by rfl

/-- Every multilinear product `μ x` belongs to `derivedSubmodule μ`. -/
@[simp, grind ←] theorem apply_mem_derivedSubmodule
    (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (x : ι → M) : μ x ∈ derivedSubmodule μ := Submodule.subset_span ⟨x, rfl⟩

@[grind =] theorem derivedSubmodule_le_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {I : Submodule R M} : derivedSubmodule μ ≤ I ↔ ∀ x : ι → M, μ x ∈ I := by
  rw [derivedSubmodule_def, Submodule.span_le, Set.range_subset_iff]; rfl

/-- The derived submodule `derivedSubmodule μ` is an ideal of `μ`. -/
theorem isIdeal_derivedSubmodule (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    IsIdeal μ (derivedSubmodule μ) := fun _ x _ ↦ apply_mem_derivedSubmodule μ x

/-- The derived submodule `derivedSubmodule μ` is `⊥` if and only if `μ = 0`. -/
@[simp, grind =] theorem derivedSubmodule_eq_bot_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} :
    derivedSubmodule μ = ⊥ ↔ μ = 0 := by
  rw [← le_bot_iff, derivedSubmodule_le_iff, _root_.MultilinearMap.ext_iff]; simp

/-- A multilinear algebra `μ` is **simple** if `M` is nontrivial, `μ ≠ 0`, and `⊥` and `⊤` are the
only ideals of `μ`. -/
def IsSimple (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) : Prop :=
  Nontrivial M ∧ μ ≠ 0 ∧ ∀ I : Submodule R M, IsIdeal μ I → I = ⊥ ∨ I = ⊤

/-- Explicit definition of `PaperLib.MultilinearMap.IsSimple`. -/
theorem isSimple_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    IsSimple μ = (Nontrivial M ∧ μ ≠ 0 ∧ ∀ I : Submodule R M, IsIdeal μ I → I = ⊥ ∨ I = ⊤) := by
  rfl

/-- Unfolded characterization of `PaperLib.MultilinearMap.IsSimple`. -/
@[grind =] theorem isSimple_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} :
    IsSimple μ ↔ Nontrivial M ∧ μ ≠ 0 ∧ ∀ I : Submodule R M, IsIdeal μ I → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every simple multilinear algebra is perfect: `derivedSubmodule μ = ⊤`. -/
theorem IsSimple.derivedSubmodule_eq_top {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    (h : IsSimple μ) : derivedSubmodule μ = ⊤ := by
  rcases h.2.2 (derivedSubmodule μ) (isIdeal_derivedSubmodule μ) with hbot | htop
  · exact absurd (derivedSubmodule_eq_bot_iff.mp hbot) h.2.1
  · exact htop

/-- Transport of `PaperLib.MultilinearMap.IsSimple` forward along an `AlgEquiv`. -/
theorem IsSimple.map {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') (h : IsSimple μ) :
    IsSimple μ' := by
  obtain ⟨_, hne, hideal⟩ := h
  refine ⟨e.toLinearEquiv.toEquiv.symm.nontrivial, ?_, fun I' hI' ↦ ?_⟩
  · intro hzero; apply hne; ext x; apply e.injective; simp [hzero]
  · rcases hideal _ (hI'.map e.symm) with hbot | htop
    · left
      apply Submodule.map_injective_of_injective e.symm.injective
      simpa using hbot
    · right
      refine top_unique fun y _ ↦ ?_
      have hy : e.symm y ∈ I'.map e.symm.toLinearEquiv.toLinearMap := by
        rw [htop]; exact Submodule.mem_top
      obtain ⟨z, hz, hzy⟩ := hy
      rwa [e.symm.injective hzy.symm]

/-- Simplicity of multilinear algebras is invariant under `PaperLib.MultilinearMap.AlgEquiv`. -/
theorem AlgEquiv.isSimple_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') :
    IsSimple μ ↔ IsSimple μ' :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

end IdealsAndSimplicity

/-! ### 3. Local derivations and $2$-local derivations -/

section LocalAndTwoLocal
variable {R ι M M' : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- An `R`-linear endomorphism `Δ : Module.End R M` is a **local derivation** of `μ` if at every
point `x : M` it agrees with some global derivation `D ∈ derivationLieAlgebra μ`. -/
def IsLocalDerivation (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (Δ : Module.End R M) : Prop :=
  ∀ x : M, ∃ D ∈ derivationLieAlgebra μ, Δ x = D x

/-- Explicit definition of `PaperLib.MultilinearMap.IsLocalDerivation`. -/
theorem isLocalDerivation_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (Δ : Module.End R M) :
    IsLocalDerivation μ Δ = ∀ x : M, ∃ D ∈ derivationLieAlgebra μ, Δ x = D x := by rfl

@[grind =] theorem isLocalDerivation_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : Module.End R M} :
    IsLocalDerivation μ Δ ↔ ∀ x : M, ∃ D ∈ derivationLieAlgebra μ, Δ x = D x := Iff.rfl

/-- Every global derivation of `μ` is a local derivation of `μ`. -/
theorem IsDerivation.isLocalDerivation {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {D : Module.End R M} (hD : IsDerivation μ D) : IsLocalDerivation μ D :=
  fun _ ↦ ⟨D, hD, rfl⟩

/-- The `R`-submodule of `Module.End R M` consisting of all local derivations of `μ`. -/
def localDerivationSubmodule (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    Submodule R (Module.End R M) where
  carrier := {Δ | IsLocalDerivation μ Δ}
  zero_mem' _ := ⟨0, (derivationLieAlgebra μ).zero_mem, rfl⟩
  add_mem' h₁ h₂ x := by
    obtain ⟨D₁, hD₁, hx₁⟩ := h₁ x; obtain ⟨D₂, hD₂, hx₂⟩ := h₂ x
    exact ⟨D₁ + D₂, (derivationLieAlgebra μ).add_mem hD₁ hD₂, by simp [hx₁, hx₂]⟩
  smul_mem' c _ hΔ x := by
    obtain ⟨D, hD, hx⟩ := hΔ x
    exact ⟨c • D, (derivationLieAlgebra μ).smul_mem c hD, by simp [hx]⟩

@[simp, grind =] theorem mem_localDerivationSubmodule
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : Module.End R M} : Δ ∈ localDerivationSubmodule μ ↔ IsLocalDerivation μ Δ := Iff.rfl

/-- Every global derivation in `derivationLieAlgebra μ` belongs to
`localDerivationSubmodule μ`. -/
theorem derivationToSubmodule_le_localDerivationSubmodule
    (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    (derivationLieAlgebra μ).toSubmodule ≤ localDerivationSubmodule μ :=
  fun _ hD ↦ IsDerivation.isLocalDerivation hD

/-- A linear endomorphism `Δ` is a **proper local derivation** of `μ` if it is a local derivation
not belonging to `derivationLieAlgebra μ`. -/
def IsProperLocalDerivation (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (Δ : Module.End R M) : Prop :=
  IsLocalDerivation μ Δ ∧ Δ ∉ derivationLieAlgebra μ

/-- Explicit definition of `PaperLib.MultilinearMap.IsProperLocalDerivation`. -/
theorem isProperLocalDerivation_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M)
    (Δ : Module.End R M) :
    IsProperLocalDerivation μ Δ = (IsLocalDerivation μ Δ ∧ Δ ∉ derivationLieAlgebra μ) := by rfl

@[simp, grind =] theorem isProperLocalDerivation_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : Module.End R M} :
    IsProperLocalDerivation μ Δ ↔ IsLocalDerivation μ Δ ∧ Δ ∉ derivationLieAlgebra μ := Iff.rfl

/-- Forward transport of `PaperLib.MultilinearMap.IsLocalDerivation` along `e : AlgEquiv μ μ'`. -/
theorem IsLocalDerivation.conj {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    {Δ : Module.End R M} (hΔ : IsLocalDerivation μ Δ) :
    IsLocalDerivation μ' (e.toLinearEquiv.conj Δ) := fun y ↦ by
  obtain ⟨D, hD, hx⟩ := hΔ (e.symm y)
  exact ⟨e.toLinearEquiv.lieConj D, e.lieConj_mem_derivationLieAlgebra_iff.mpr hD, by simp [hx]⟩

/-- Conjugation by `e : AlgEquiv μ μ'` preserves and reflects
`PaperLib.MultilinearMap.IsLocalDerivation`. -/
theorem AlgEquiv.isLocalDerivation_conj_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    (Δ : Module.End R M) :
    IsLocalDerivation μ' (e.toLinearEquiv.conj Δ) ↔ IsLocalDerivation μ Δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have h' := h.conj e.symm
  have hEq : e.symm.toLinearEquiv.conj (e.toLinearEquiv.conj Δ) = Δ := by ext x; simp
  rwa [hEq] at h'

/-- Conjugation by `e : AlgEquiv μ μ'` preserves and reflects
`PaperLib.MultilinearMap.IsProperLocalDerivation`. -/
theorem AlgEquiv.isProperLocalDerivation_conj_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    (Δ : Module.End R M) :
    IsProperLocalDerivation μ' (e.toLinearEquiv.conj Δ) ↔ IsProperLocalDerivation μ Δ := by
  rw [isProperLocalDerivation_iff, isProperLocalDerivation_iff, e.isLocalDerivation_conj_iff]
  exact and_congr_right fun _ ↦ not_congr e.lieConj_mem_derivationLieAlgebra_iff

/-- A multilinear algebra isomorphism `e : AlgEquiv μ μ'` induces an `R`-linear equivalence between
`localDerivationSubmodule μ` and `localDerivationSubmodule μ'` by conjugation. -/
def AlgEquiv.localDerivationSubmoduleEquiv {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') :
    localDerivationSubmodule μ ≃ₗ[R] localDerivationSubmodule μ' where
  toFun Δ := ⟨e.toLinearEquiv.conj Δ.1, Δ.2.conj e⟩
  invFun Δ' := ⟨e.symm.toLinearEquiv.conj Δ'.1, Δ'.2.conj e.symm⟩
  map_add' Δ₁ Δ₂ := Subtype.ext (map_add e.toLinearEquiv.conj Δ₁.1 Δ₂.1)
  map_smul' r Δ := Subtype.ext (map_smul e.toLinearEquiv.conj r Δ.1)
  left_inv Δ := Subtype.ext <| by ext x; simp
  right_inv Δ' := Subtype.ext <| by ext y; simp

@[simp, grind =] theorem AlgEquiv.localDerivationSubmoduleEquiv_apply
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'}
    (e : AlgEquiv μ μ') (Δ : localDerivationSubmodule μ) (y : M') :
    (e.localDerivationSubmoduleEquiv Δ : Module.End R M') y =
      e ((Δ : Module.End R M) (e.symm y)) := by
  simp [AlgEquiv.localDerivationSubmoduleEquiv]

@[simp, grind =] theorem AlgEquiv.localDerivationSubmoduleEquiv_symm_apply
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'}
    (e : AlgEquiv μ μ') (Δ' : localDerivationSubmodule μ') (x : M) :
    (e.localDerivationSubmoduleEquiv.symm Δ' : Module.End R M) x =
      e.symm ((Δ' : Module.End R M') (e x)) := by
  simp [AlgEquiv.localDerivationSubmoduleEquiv]

/-- A (not necessarily linear) map `Δ : M → M` is a **$2$-local derivation** of `μ` if for every
pair `x y : M` there exists `D ∈ derivationLieAlgebra μ` agreeing with `Δ` at both `x` and `y`. -/
def IsTwoLocalDerivation (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) (Δ : M → M) : Prop :=
  ∀ x y : M, ∃ D ∈ derivationLieAlgebra μ, Δ x = D x ∧ Δ y = D y

/-- Explicit definition of `PaperLib.MultilinearMap.IsTwoLocalDerivation`. -/
theorem isTwoLocalDerivation_def (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) (Δ : M → M) :
    IsTwoLocalDerivation μ Δ = ∀ x y : M, ∃ D ∈ derivationLieAlgebra μ, Δ x = D x ∧ Δ y = D y := by
  rfl

@[grind =] theorem isTwoLocalDerivation_iff
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M} :
    IsTwoLocalDerivation μ Δ ↔
      ∀ x y : M, ∃ D ∈ derivationLieAlgebra μ, Δ x = D x ∧ Δ y = D y := Iff.rfl

/-- Every global derivation of `μ` is a $2$-local derivation of `μ`. -/
theorem IsDerivation.isTwoLocalDerivation {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {D : Module.End R M} (hD : IsDerivation μ D) : IsTwoLocalDerivation μ D :=
  fun _ _ ↦ ⟨D, hD, rfl, rfl⟩

/-- Every $2$-local derivation is automatically `R`-homogeneous (`Δ (r • x) = r • Δ x`). -/
theorem IsTwoLocalDerivation.map_smul {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : M → M} (hΔ : IsTwoLocalDerivation μ Δ) (r : R) (x : M) : Δ (r • x) = r • Δ x := by
  obtain ⟨D, _, hrx, hx⟩ := hΔ (r • x) x; rw [hrx, D.map_smul, ← hx]

/-- Every $2$-local derivation maps `0` to `0`. -/
theorem IsTwoLocalDerivation.map_zero {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : M → M} (hΔ : IsTwoLocalDerivation μ Δ) : Δ 0 = 0 := by
  simpa using hΔ.map_smul (0 : R) 0

/-- Every $2$-local derivation commutes with negation (`Δ (-x) = -Δ x`). -/
theorem IsTwoLocalDerivation.map_neg {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : M → M} (hΔ : IsTwoLocalDerivation μ Δ) (x : M) : Δ (-x) = -Δ x := by
  simpa using hΔ.map_smul (-1 : R) x

/-- The zero map `0 : M → M` is a $2$-local derivation of `μ`. -/
theorem isTwoLocalDerivation_zero (μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) :
    IsTwoLocalDerivation μ (0 : M → M) :=
  fun _ _ ↦ ⟨0, (derivationLieAlgebra μ).zero_mem, rfl, rfl⟩

/-- Scalar multiples of a $2$-local derivation are $2$-local derivations. -/
theorem IsTwoLocalDerivation.smul {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (r : R) : IsTwoLocalDerivation μ (r • Δ) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨r • D, (derivationLieAlgebra μ).smul_mem r hD, by simp [hx], by simp [hy]⟩

/-- Negating a $2$-local derivation yields a $2$-local derivation. -/
theorem IsTwoLocalDerivation.neg {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) : IsTwoLocalDerivation μ (-Δ) := by
  simpa using hΔ.smul (-1 : R)

/-- Adding a global derivation to a $2$-local derivation yields a $2$-local derivation. -/
theorem IsTwoLocalDerivation.add_derivation {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : M → M} (hΔ : IsTwoLocalDerivation μ Δ) {D : Module.End R M}
    (hD : D ∈ derivationLieAlgebra μ) : IsTwoLocalDerivation μ (Δ + D) := fun x y ↦ by
  obtain ⟨D₀, hD₀, hx, hy⟩ := hΔ x y
  exact ⟨D₀ + D, (derivationLieAlgebra μ).add_mem hD₀ hD,
    by simp [Pi.add_apply, hx], by simp [Pi.add_apply, hy]⟩

/-- Subtracting a global derivation from a $2$-local derivation yields a $2$-local derivation. -/
theorem IsTwoLocalDerivation.sub_derivation {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {Δ : M → M} (hΔ : IsTwoLocalDerivation μ Δ) {D : Module.End R M}
    (hD : D ∈ derivationLieAlgebra μ) : IsTwoLocalDerivation μ (Δ - D) := by
  have hsub : (Δ - (D : M → M)) = Δ + ((-D : Module.End R M) : M → M) := by
    ext x; simp [sub_eq_add_neg]
  rw [hsub]; exact hΔ.add_derivation ((derivationLieAlgebra μ).neg_mem hD)

/-- Forward conjugation of `PaperLib.MultilinearMap.IsTwoLocalDerivation` along
`e : AlgEquiv μ μ'`. -/
theorem IsTwoLocalDerivation.conj {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ')
    {Δ : M → M} (hΔ : IsTwoLocalDerivation μ Δ) :
    IsTwoLocalDerivation μ' (e ∘ Δ ∘ e.symm) := fun x y ↦ by
  obtain ⟨D, hD, hx, hy⟩ := hΔ (e.symm x) (e.symm y)
  exact ⟨e.toLinearEquiv.lieConj D, e.lieConj_mem_derivationLieAlgebra_iff.mpr hD,
    by simp [hx], by simp [hy]⟩

/-- Conjugation by `e : AlgEquiv μ μ'` preserves and reflects
`PaperLib.MultilinearMap.IsTwoLocalDerivation`. -/
theorem AlgEquiv.isTwoLocalDerivation_conj_iff {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M}
    {μ' : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M') M'} (e : AlgEquiv μ μ') (Δ : M → M) :
    IsTwoLocalDerivation μ' (e ∘ Δ ∘ e.symm) ↔ IsTwoLocalDerivation μ Δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have h' := h.conj e.symm
  have hEq : (e.symm ∘ (e ∘ Δ ∘ e.symm) ∘ e.symm.symm) = Δ := by ext x; simp
  rwa [hEq] at h'

/-- Any `R`-linear endomorphism `L : Module.End R M` that is a $2$-local derivation of `μ` is a
local derivation of `μ`. -/
theorem IsTwoLocalDerivation.isLocalDerivation_of_linear
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {L : Module.End R M}
    (hL : IsTwoLocalDerivation μ L) : IsLocalDerivation μ L := fun x ↦ by
  obtain ⟨D, hD, hx, -⟩ := hL x x; exact ⟨D, hD, hx⟩

end LocalAndTwoLocal

/-! ### 4. Skew-symmetric rigidity and automatic linearity -/

section SkewSymmetricBasisRigidity
variable {R ι κ M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module R M]

/-- **Basis diagonal rigidity for local derivations**: if every `D ∈ derivationLieAlgebra μ` has
zero diagonal in a finite basis `b`, then every local derivation `Δ` of `μ` also has zero diagonal
in `b` (without assuming `Invertible 2`). -/
theorem IsLocalDerivation.toMatrix_apply_self_eq_zero
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : Module.End R M}
    (hΔ : IsLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hdiag : ∀ D ∈ derivationLieAlgebra μ, ∀ k : κ, LinearMap.toMatrix b b D k k = 0)
    (k : κ) : LinearMap.toMatrix b b Δ k k = 0 := by
  obtain ⟨D, hD, hbk⟩ := hΔ (b k)
  rw [LinearMap.toMatrix_apply, hbk, ← LinearMap.toMatrix_apply]
  exact hdiag D hD k

/-- **Basis skew-symmetry rigidity for local derivations**: over any commutative ring `R`, if every
`D ∈ derivationLieAlgebra μ` has zero-diagonal antisymmetric matrix in a finite basis `b`, then
every local derivation `Δ` of `μ` also has antisymmetric matrix in `b`. -/
theorem IsLocalDerivation.transpose_toMatrix_eq_neg
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : Module.End R M}
    (hΔ : IsLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hskew : ∀ D ∈ derivationLieAlgebra μ,
      (∀ k : κ, LinearMap.toMatrix b b D k k = 0) ∧
        (LinearMap.toMatrix b b D)ᵀ = -LinearMap.toMatrix b b D) :
    (LinearMap.toMatrix b b Δ)ᵀ = -LinearMap.toMatrix b b Δ := by
  have hΔdiag := hΔ.toMatrix_apply_self_eq_zero b (fun D hD ↦ (hskew D hD).1)
  ext k l
  obtain ⟨D, hD, hbkl⟩ := hΔ (b k + b l)
  have hDdiag := (hskew D hD).1
  have hDskew := congrFun (congrFun (hskew D hD).2 k) l
  have hcoord_k : LinearMap.toMatrix b b Δ k l = LinearMap.toMatrix b b D k l := by
    simpa only [map_add, Finsupp.add_apply, ← LinearMap.toMatrix_apply b b,
      hΔdiag k, hDdiag k, zero_add] using congrArg (fun v ↦ b.repr v k) hbkl
  have hcoord_l : LinearMap.toMatrix b b Δ l k = LinearMap.toMatrix b b D l k := by
    simpa only [map_add, Finsupp.add_apply, ← LinearMap.toMatrix_apply b b,
      hΔdiag l, hDdiag l, add_zero] using congrArg (fun v ↦ b.repr v l) hbkl
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hDskew ⊢
  rw [hcoord_l, hDskew, hcoord_k]

/-- Explicit `R`-linear endomorphism realizing a $2$-local derivation `Δ : M → M` in a finite basis
`b` under skew-symmetry of `derivationLieAlgebra μ`, with `L_{ij} = - b.repr (Δ (b i)) j`. -/
noncomputable def IsTwoLocalDerivation.linearMapOfSkewToMatrix
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (_hΔ : IsTwoLocalDerivation μ Δ) (b : Module.Basis κ R M) : Module.End R M :=
  Matrix.toLin b b (Matrix.of fun i j ↦ -b.repr (Δ (b i)) j)

@[simp, grind =] theorem IsTwoLocalDerivation.toMatrix_linearMapOfSkewToMatrix_apply
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (b : Module.Basis κ R M) (i j : κ) :
    LinearMap.toMatrix b b (hΔ.linearMapOfSkewToMatrix b) i j = -b.repr (Δ (b i)) j := by
  simp [IsTwoLocalDerivation.linearMapOfSkewToMatrix]

/-- **Automatic linearity of $2$-local derivations in a skew-symmetric basis**: if every derivation
of `μ` has antisymmetric matrix in a finite basis `b`, then every $2$-local derivation `Δ : M → M`
coincides pointwise with `hΔ.linearMapOfSkewToMatrix b`. -/
@[simp, grind =] theorem IsTwoLocalDerivation.linearMapOfSkewToMatrix_apply
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hskew : ∀ D ∈ derivationLieAlgebra μ,
      (LinearMap.toMatrix b b D)ᵀ = -LinearMap.toMatrix b b D)
    (a : M) : hΔ.linearMapOfSkewToMatrix b a = Δ a := by
  apply b.repr.injective; ext i
  obtain ⟨D, hD, hbi, ha⟩ := hΔ (b i) a
  have hL : b.repr (hΔ.linearMapOfSkewToMatrix b a) i =
      ∑ j : κ, (-b.repr (Δ (b i)) j) * b.repr a j := by
    simpa [Matrix.mulVec, dotProduct] using
      (congrFun (LinearMap.toMatrix_mulVec_repr b b (hΔ.linearMapOfSkewToMatrix b) a) i).symm
  have hDa : b.repr (D a) i = ∑ j : κ, LinearMap.toMatrix b b D i j * b.repr a j := by
    simpa [Matrix.mulVec, dotProduct] using
      (congrFun (LinearMap.toMatrix_mulVec_repr b b D a) i).symm
  rw [hL, ha, hDa]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hDskew := congrFun (congrFun (hskew D hD) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hDskew
  rw [hbi, ← LinearMap.toMatrix_apply b b D j i, hDskew, neg_neg]

/-- Under basis skew-symmetry of `derivationLieAlgebra μ`, `hΔ.linearMapOfSkewToMatrix b` is a
local derivation of `μ`. -/
theorem IsTwoLocalDerivation.isLocalDerivation_linearMapOfSkewToMatrix
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hskew : ∀ D ∈ derivationLieAlgebra μ,
      (LinearMap.toMatrix b b D)ᵀ = -LinearMap.toMatrix b b D) :
    IsLocalDerivation μ (hΔ.linearMapOfSkewToMatrix b) := by
  refine IsTwoLocalDerivation.isLocalDerivation_of_linear fun x y ↦ ?_
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y
  exact ⟨D, hD, (hΔ.linearMapOfSkewToMatrix_apply b hskew x).trans hx,
    (hΔ.linearMapOfSkewToMatrix_apply b hskew y).trans hy⟩

/-- **Master automatic linearity theorem (basis version)**: if every `D ∈ derivationLieAlgebra μ`
has zero-diagonal antisymmetric matrix in a finite basis `b`, then every $2$-local derivation
`Δ : M → M` equals `(L : M → M)` for a unique `L : Module.End R M`, and `L` is a local derivation
with `L_{ij} = - b.repr (Δ (b i)) j`. -/
theorem IsTwoLocalDerivation.existsUnique_linearMap_of_skew_toMatrix
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hskew : ∀ D ∈ derivationLieAlgebra μ,
      (∀ k : κ, LinearMap.toMatrix b b D k k = 0) ∧
        (LinearMap.toMatrix b b D)ᵀ = -LinearMap.toMatrix b b D) :
    ∃! L : Module.End R M, (∀ x : M, Δ x = L x) ∧ IsLocalDerivation μ L ∧
      ∀ i j : κ, LinearMap.toMatrix b b L i j = -b.repr (Δ (b i)) j := by
  have hskew' := fun D hD ↦ (hskew D hD).2
  refine ⟨hΔ.linearMapOfSkewToMatrix b,
    ⟨fun x ↦ (hΔ.linearMapOfSkewToMatrix_apply b hskew' x).symm,
      hΔ.isLocalDerivation_linearMapOfSkewToMatrix b hskew',
      hΔ.toMatrix_linearMapOfSkewToMatrix_apply b⟩, ?_⟩
  rintro L' ⟨hL', -, -⟩; ext x
  rw [← hL' x, hΔ.linearMapOfSkewToMatrix_apply b hskew' x]

/-- **Global local-derivation rigidity criterion**: if `derivationLieAlgebra μ` consists of all
endomorphisms whose matrix in `b` is zero-diagonal and antisymmetric, then every local derivation
of `μ` is a global derivation. -/
theorem IsLocalDerivation.mem_derivationLieAlgebra_of_iff_skew_toMatrix
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : Module.End R M}
    (hΔ : IsLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hchar : ∀ D : Module.End R M,
      D ∈ derivationLieAlgebra μ ↔
        (∀ k : κ, LinearMap.toMatrix b b D k k = 0) ∧
          (LinearMap.toMatrix b b D)ᵀ = -LinearMap.toMatrix b b D) :
    Δ ∈ derivationLieAlgebra μ := by
  have hskew := fun D hD ↦ (hchar D).mp hD
  exact (hchar Δ).mpr
    ⟨hΔ.toMatrix_apply_self_eq_zero b (fun D hD ↦ (hskew D hD).1),
      hΔ.transpose_toMatrix_eq_neg b hskew⟩

/-- **Global $2$-local derivation rigidity criterion**: if `derivationLieAlgebra μ` consists of all
endomorphisms whose matrix in `b` is zero-diagonal and antisymmetric, then every $2$-local
derivation `Δ : M → M` coincides with a unique global derivation `D : derivationLieAlgebra μ`. -/
theorem IsTwoLocalDerivation.existsUnique_derivation_of_iff_skew_toMatrix
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (b : Module.Basis κ R M)
    (hchar : ∀ D : Module.End R M,
      D ∈ derivationLieAlgebra μ ↔
        (∀ k : κ, LinearMap.toMatrix b b D k k = 0) ∧
          (LinearMap.toMatrix b b D)ᵀ = -LinearMap.toMatrix b b D) :
    ∃! D : derivationLieAlgebra μ, ∀ x : M, Δ x = (D : Module.End R M) x := by
  have hskew := fun D hD ↦ ((hchar D).mp hD).2
  let L := hΔ.linearMapOfSkewToMatrix b
  have hL_loc := hΔ.isLocalDerivation_linearMapOfSkewToMatrix b hskew
  have hL_der : L ∈ derivationLieAlgebra μ :=
    hL_loc.mem_derivationLieAlgebra_of_iff_skew_toMatrix b hchar
  refine ⟨⟨L, hL_der⟩, fun x ↦ (hΔ.linearMapOfSkewToMatrix_apply b hskew x).symm, ?_⟩
  rintro ⟨D', hD'⟩ hEq; ext x
  change D' x = L x
  rw [← hEq x, hΔ.linearMapOfSkewToMatrix_apply b hskew x]

end SkewSymmetricBasisRigidity

section SkewSymmetricBilinFormRigidity
variable {R ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]

/-- If every `D ∈ derivationLieAlgebra μ` is skew-adjoint with respect to `B`, then every $2$-local
derivation `Δ : M → M` satisfies `B (Δ x) y = - B x (Δ y)`. -/
theorem IsTwoLocalDerivation.bilinForm_apply_eq_neg
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (B : LinearMap.BilinForm R M)
    (hskew : ∀ D ∈ derivationLieAlgebra μ, ∀ x y : M, B (D x) y = -B x (D y))
    (x y : M) : B (Δ x) y = -B x (Δ y) := by
  obtain ⟨D, hD, hx, hy⟩ := hΔ x y; rw [hx, hy, hskew D hD x y]

/-- Explicit `R`-linear endomorphism underlying a $2$-local derivation `Δ : M → M` when every
derivation of `μ` is skew-adjoint with respect to a left-separating bilinear form `B`. -/
def IsTwoLocalDerivation.linearMapOfBilinFormSkew
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (B : LinearMap.BilinForm R M)
    (hSep : B.SeparatingLeft)
    (hskew : ∀ D ∈ derivationLieAlgebra μ, ∀ x y : M, B (D x) y = -B x (D y)) :
    Module.End R M where
  toFun := Δ
  map_add' x y := eq_of_sub_eq_zero <| hSep (Δ (x + y) - (Δ x + Δ y)) fun z ↦ by
    have hxy := hΔ.bilinForm_apply_eq_neg B hskew (x + y) z
    have hx := hΔ.bilinForm_apply_eq_neg B hskew x z
    have hy := hΔ.bilinForm_apply_eq_neg B hskew y z
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hxy hx hy ⊢
    rw [hxy, hx, hy]; abel
  map_smul' := hΔ.map_smul

@[simp, grind =] theorem IsTwoLocalDerivation.linearMapOfBilinFormSkew_apply
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (B : LinearMap.BilinForm R M)
    (hSep : B.SeparatingLeft)
    (hskew : ∀ D ∈ derivationLieAlgebra μ, ∀ x y : M, B (D x) y = -B x (D y)) (x : M) :
    hΔ.linearMapOfBilinFormSkew B hSep hskew x = Δ x := by rfl

/-- `hΔ.linearMapOfBilinFormSkew` is a local derivation of `μ`. -/
theorem IsTwoLocalDerivation.isLocalDerivation_linearMapOfBilinFormSkew
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (B : LinearMap.BilinForm R M)
    (hSep : B.SeparatingLeft)
    (hskew : ∀ D ∈ derivationLieAlgebra μ, ∀ x y : M, B (D x) y = -B x (D y)) :
    IsLocalDerivation μ (hΔ.linearMapOfBilinFormSkew B hSep hskew) :=
  IsTwoLocalDerivation.isLocalDerivation_of_linear hΔ

/-- **Automatic linearity of $2$-local derivations for left-separating bilinear forms**: if every
`D ∈ derivationLieAlgebra μ` satisfies `B (D x) y = - B x (D y)` for `B.SeparatingLeft`, then every
$2$-local derivation `Δ : M → M` equals `(L : M → M)` for a unique `L : Module.End R M` with
`IsLocalDerivation μ L`. -/
theorem IsTwoLocalDerivation.existsUnique_linearMap_of_separatingLeft
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (B : LinearMap.BilinForm R M)
    (hSep : B.SeparatingLeft)
    (hskew : ∀ D ∈ derivationLieAlgebra μ, ∀ x y : M, B (D x) y = -B x (D y)) :
    ∃! L : Module.End R M, (∀ x : M, Δ x = L x) ∧ IsLocalDerivation μ L := by
  refine ⟨hΔ.linearMapOfBilinFormSkew B hSep hskew,
    ⟨fun _ ↦ rfl, hΔ.isLocalDerivation_linearMapOfBilinFormSkew B hSep hskew⟩, ?_⟩
  rintro L' ⟨hL', -⟩; ext x; exact (hL' x).symm

/-- **Symmetric bilinear-form automatic linearity theorem**: for `B : LinearMap.BilinForm R M` with
`B.IsSymm` and `B.SeparatingLeft`, if every `D ∈ derivationLieAlgebra μ` satisfies
`B (D x) y = - B x (D y)`, then every $2$-local derivation `Δ : M → M` satisfies
`B (Δ x) y = - B x (Δ y)` and `B (Δ x) y = - B (Δ y) x`, and equals `(L : M → M)` for a unique
`L : Module.End R M` with `IsLocalDerivation μ L`. -/
theorem IsTwoLocalDerivation.existsUnique_linearMap_of_isSymm_of_separatingLeft
    {μ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M} {Δ : M → M}
    (hΔ : IsTwoLocalDerivation μ Δ) (B : LinearMap.BilinForm R M)
    (hSymm : B.IsSymm) (hSep : B.SeparatingLeft)
    (hskew : ∀ D ∈ derivationLieAlgebra μ, ∀ x y : M, B (D x) y = -B x (D y)) :
    (∀ x y : M, B (Δ x) y = -B x (Δ y)) ∧
      (∀ x y : M, B (Δ x) y = -B (Δ y) x) ∧
      ∃! L : Module.End R M, (∀ x : M, Δ x = L x) ∧ IsLocalDerivation μ L := by
  have hneg := hΔ.bilinForm_apply_eq_neg B hskew
  refine ⟨hneg, fun x y ↦ ?_, hΔ.existsUnique_linearMap_of_separatingLeft B hSep hskew⟩
  rw [hneg x y, hSymm.eq x (Δ y)]

end SkewSymmetricBilinFormRigidity

/-! ### 5. Finite direct product reduction -/

section DirectProduct
variable {R ι σ : Type*} [CommRing R]
  {M : σ → Type*} [∀ s, AddCommGroup (M s)] [∀ s, Module R (M s)]

/-- Coordinatewise **direct product multilinear algebra** `∏_s μ_s` on `∀ s : σ, M s`. -/
def piMul (μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)) :
    MultilinearMap (RingHom.id R) (fun _ : ι ↦ ∀ s : σ, M s) (∀ s : σ, M s) :=
  _root_.MultilinearMap.pi fun s ↦ (μ s).compLinearMap (fun _ ↦ LinearMap.proj s)

/-- Explicit coordinatewise formula for `PaperLib.MultilinearMap.piMul`. -/
theorem piMul_def (μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)) :
    piMul μ = _root_.MultilinearMap.pi fun s ↦ (μ s).compLinearMap (fun _ ↦ LinearMap.proj s) := by
  rfl

@[simp, grind =] theorem piMul_apply
    (μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s))
    (x : ι → ∀ s : σ, M s) (s : σ) : piMul μ x s = μ s (fun i ↦ x i s) := by rfl

/-- On a tuple supported in factor `t`, `piMul μ` evaluates to `Pi.single t (μ t y)` when
`Nonempty ι`. -/
theorem piMul_single [Nonempty ι] [DecidableEq σ]
    (μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)) (t : σ) (y : ι → M t) :
    piMul μ (fun i ↦ Pi.single t (y i)) = Pi.single t (μ t y) := by
  ext u
  rcases eq_or_ne u t with rfl | hut
  · simp
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [piMul_apply, Pi.single_eq_of_ne hut]
    exact (μ u).map_coord_zero i₀ (Pi.single_eq_of_ne hut (y i₀))

section PiDerivations
variable [Fintype ι] [DecidableEq ι]

/-- Diagonal action of factor derivations `d : ∀ s, derivationLieAlgebra (μ s)` on `piMul μ`. -/
def piDerivation (μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)) :
    (∀ s : σ, derivationLieAlgebra (μ s)) →ₗ[R] derivationLieAlgebra (piMul μ) where
  toFun d :=
    ⟨LinearMap.pi fun s ↦ (d s : Module.End R (M s)).comp (LinearMap.proj s), fun x ↦ by
      ext s
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, piMul_apply,
        Finset.sum_apply]
      rw [(d s).2 (fun i ↦ x i s)]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (μ s) (funext fun i ↦ ?_)
      rcases eq_or_ne i r with rfl | hir <;> simp [*]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem piDerivation_apply
    (μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s))
    (d : ∀ s : σ, derivationLieAlgebra (μ s)) (v : ∀ s : σ, M s) (s : σ) :
    (piDerivation μ d : Module.End R (∀ s : σ, M s)) v s =
      (d s : Module.End R (M s)) (v s) := by rfl

/-- **Off-diagonal vanishing for derivations of direct products**: when `2 ≤ Fintype.card ι` and
every factor `μ t` is perfect, any derivation `D` of `piMul μ` sends `Pi.single t m` to a vector
vanishing at every coordinate `s ≠ t`. -/
theorem derivation_piMul_single_apply_of_ne [DecidableEq σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤)
    {D : Module.End R (∀ s : σ, M s)} (hD : D ∈ derivationLieAlgebra (piMul μ))
    {t s : σ} (hts : t ≠ s) (m : M t) :
    D (Pi.single t m) s = 0 := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hcard)
  have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp
    (Nat.lt_of_lt_of_le (by decide : 1 < 2) hcard)
  let φ : M t →ₗ[R] M s := (LinearMap.proj s).comp (D.comp (LinearMap.single R M t))
  change φ m = 0
  have hm : m ∈ derivedSubmodule (μ t) := by rw [hperf t]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨y, rfl⟩ := hy
    change D (Pi.single t (μ t y)) s = 0
    rw [← piMul_single μ t y, hD (fun i ↦ Pi.single t (y i)), Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [piMul_apply]
    obtain ⟨j, hjr⟩ := exists_ne r
    exact (μ s).map_coord_zero j (by rw [Function.update_of_ne hjr, Pi.single_eq_of_ne hts.symm])
  | zero => exact _root_.map_zero φ
  | add a b _ _ ha hb => rw [_root_.map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [_root_.map_smul, ha, smul_zero]

/-- When `2 ≤ Fintype.card ι` and every factor `(μ s)` is perfect, every derivation `D` of
`piMul μ` acts diagonally: `D v s = D (Pi.single s (v s)) s`. -/
theorem derivation_piMul_apply [Finite σ] [DecidableEq σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤)
    {D : Module.End R (∀ s : σ, M s)} (hD : D ∈ derivationLieAlgebra (piMul μ))
    (v : ∀ s : σ, M s) (s : σ) :
    D v s = D (Pi.single s (v s)) s := by
  cases nonempty_fintype σ
  have hv : D v = ∑ t : σ, D (Pi.single t (v t)) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact _root_.map_sum D _ _
  rw [hv, Finset.sum_apply, Finset.sum_eq_single s]
  · exact fun t _ hts ↦ derivation_piMul_single_apply_of_ne hcard hperf hD hts (v t)
  · exact fun hs ↦ absurd (Finset.mem_univ s) hs

/-- **Direct product decomposition of derivation Lie algebras**: for a finite family `μ` of perfect
`ι`-ary multilinear algebras with `2 ≤ Fintype.card ι`, `derivationLieAlgebra (piMul μ)` decomposes
canonically as `∀ s : σ, derivationLieAlgebra (μ s)`. -/
def derivationLieAlgebraPiEquiv [Fintype σ] [DecidableEq σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤) :
    derivationLieAlgebra (piMul μ) ≃ₗ[R] ∀ s : σ, derivationLieAlgebra (μ s) where
  toFun D s :=
    ⟨(LinearMap.proj s).comp (D.1.comp (LinearMap.single R M s)), fun y ↦ by
      have _ : Nonempty ι := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hcard)
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
      rw [← piMul_single μ s y, D.2 (fun i ↦ Pi.single s (y i)), Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [piMul_apply]
      refine congrArg (μ s) (funext fun i ↦ ?_)
      rcases eq_or_ne i r with rfl | hir <;> simp [*]⟩
  invFun := piDerivation μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := by ext v s; simp [derivation_piMul_apply hcard hperf D.2 v s]
  right_inv d := by ext s m; simp

@[simp, grind =] theorem derivationLieAlgebraPiEquiv_apply [Fintype σ] [DecidableEq σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤)
    (D : derivationLieAlgebra (piMul μ)) (s : σ) (m : M s) :
    (derivationLieAlgebraPiEquiv hcard hperf D s : Module.End R (M s)) m =
      (D : Module.End R (∀ u : σ, M u)) (Pi.single s m) s := by rfl

@[simp, grind =] theorem derivationLieAlgebraPiEquiv_symm_apply [Fintype σ] [DecidableEq σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤)
    (d : ∀ s : σ, derivationLieAlgebra (μ s)) (v : ∀ s : σ, M s) (s : σ) :
    ((derivationLieAlgebraPiEquiv hcard hperf).symm d :
        Module.End R (∀ u : σ, M u)) v s =
      (d s : Module.End R (M s)) (v s) := by rfl

/-- **Direct product reduction for local derivations**: if `2 ≤ Fintype.card ι`, each factor `μ s`
is perfect, and every local derivation of each `μ s` is a global derivation, then every local
derivation of `piMul μ` is a global derivation. -/
theorem IsLocalDerivation.mem_derivationLieAlgebra_piMul [Finite σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤)
    (hloc : ∀ (s : σ) (L : Module.End R (M s)),
      IsLocalDerivation (μ s) L → L ∈ derivationLieAlgebra (μ s))
    {Δ : Module.End R (∀ s : σ, M s)} (hΔ : IsLocalDerivation (piMul μ) Δ) :
    Δ ∈ derivationLieAlgebra (piMul μ) := by
  classical
  cases nonempty_fintype σ
  have hoff : ∀ {t s : σ}, t ≠ s → ∀ m : M t, Δ (Pi.single t m) s = 0 := by
    intro t s hts m; obtain ⟨D, hD, hm⟩ := hΔ (Pi.single t m)
    rw [hm]; exact derivation_piMul_single_apply_of_ne hcard hperf hD hts m
  let Δs : ∀ s : σ, Module.End R (M s) :=
    fun s ↦ (LinearMap.proj s).comp (Δ.comp (LinearMap.single R M s))
  have hΔs_loc : ∀ s : σ, IsLocalDerivation (μ s) (Δs s) := fun s m ↦ by
    obtain ⟨D, hD, hm⟩ := hΔ (Pi.single s m)
    exact ⟨(derivationLieAlgebraPiEquiv hcard hperf ⟨D, hD⟩ s : Module.End R (M s)),
      (derivationLieAlgebraPiEquiv hcard hperf ⟨D, hD⟩ s).2, by simp [Δs, hm]⟩
  let d : ∀ s : σ, derivationLieAlgebra (μ s) := fun s ↦ ⟨Δs s, hloc s (Δs s) (hΔs_loc s)⟩
  have hEq : Δ = ((derivationLieAlgebraPiEquiv hcard hperf).symm d :
      Module.End R (∀ s : σ, M s)) := LinearMap.ext fun v ↦ funext fun s ↦ by
    have hv : Δ v = ∑ t : σ, Δ (Pi.single t (v t)) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      exact _root_.map_sum Δ _ _
    simp only [derivationLieAlgebraPiEquiv_symm_apply, d, Δs, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.coe_single]
    rw [hv, Finset.sum_apply, Finset.sum_eq_single s]
    · exact fun t _ hts ↦ hoff hts (v t)
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
  rw [hEq]; exact ((derivationLieAlgebraPiEquiv hcard hperf).symm d).2

/-- **Direct product reduction for $2$-local derivations**: if `2 ≤ Fintype.card ι`, each factor
`μ s` is perfect, and every (not necessarily linear) $2$-local derivation of each `μ s` is a global
derivation, then every $2$-local derivation of `piMul μ` is a global derivation. -/
theorem IsTwoLocalDerivation.exists_derivation_piMul [Finite σ]
    {μ : ∀ s : σ, MultilinearMap (RingHom.id R) (fun _ : ι ↦ M s) (M s)}
    (hcard : 2 ≤ Fintype.card ι) (hperf : ∀ s : σ, derivedSubmodule (μ s) = ⊤)
    (h2loc : ∀ (s : σ) (Δs : M s → M s),
      IsTwoLocalDerivation (μ s) Δs →
        ∃ Ds ∈ derivationLieAlgebra (μ s), ∀ m : M s, Δs m = Ds m)
    {Δ : (∀ s : σ, M s) → ∀ s : σ, M s} (hΔ : IsTwoLocalDerivation (piMul μ) Δ) :
    ∃ D ∈ derivationLieAlgebra (piMul μ), ∀ x : ∀ s : σ, M s, Δ x = D x := by
  classical
  cases nonempty_fintype σ
  let Δs : ∀ s : σ, M s → M s := fun s m ↦ Δ (Pi.single s m) s
  have hΔs : ∀ s : σ, IsTwoLocalDerivation (μ s) (Δs s) := fun s m₁ m₂ ↦ by
    obtain ⟨E, hE, hm₁, hm₂⟩ := hΔ (Pi.single s m₁) (Pi.single s m₂)
    exact ⟨(derivationLieAlgebraPiEquiv hcard hperf ⟨E, hE⟩ s : Module.End R (M s)),
      (derivationLieAlgebraPiEquiv hcard hperf ⟨E, hE⟩ s).2,
      by simp [Δs, hm₁], by simp [Δs, hm₂]⟩
  choose d hd_mem hd_eq using fun s ↦ h2loc s (Δs s) (hΔs s)
  let D := (derivationLieAlgebraPiEquiv hcard hperf).symm (fun s ↦ ⟨d s, hd_mem s⟩)
  refine ⟨D.1, D.2, fun x ↦ funext fun s ↦ ?_⟩
  obtain ⟨E, hE, hx, hxs⟩ := hΔ x (Pi.single s (x s))
  calc Δ x s = E x s := by rw [hx]
    _ = E (Pi.single s (x s)) s := derivation_piMul_apply hcard hperf hE x s
    _ = Δ (Pi.single s (x s)) s := by rw [hxs]
    _ = d s (x s) := hd_eq s (x s)
    _ = D.1 x s := rfl

end PiDerivations
end DirectProduct

/-! ### 6. Concrete witnesses over `ℚ`: separating local and $2$-local rigidity & `𝔰𝔬₃(ℚ)` -/

section RationalWitnesses

/-- On the zero multilinear algebra `0`, every `R`-linear endomorphism is a global derivation. -/
theorem mem_derivationLieAlgebra_zero {R ι M : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M] (D : Module.End R M) :
    D ∈ derivationLieAlgebra (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) M) := by
  simp [isDerivation_iff]

/-- The zero bilinear algebra on `Fin 2 → ℚ` admits no proper local derivations. -/
theorem not_isProperLocalDerivation_zero (Δ : Module.End ℚ (Fin 2 → ℚ)) :
    ¬ IsProperLocalDerivation
        (0 : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ (Fin 2 → ℚ)) (Fin 2 → ℚ)) Δ :=
  fun h ↦ h.2 (mem_derivationLieAlgebra_zero Δ)

/-- Explicit nonlinear `ℚ`-homogeneous map on `Fin 2 → ℚ` sending `(u₀, u₁)` to `(u₀, 0)` when
`u₁ = 0` and to `(0, 0)` otherwise. -/
def zeroNonlinearTwoLocal (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun i ↦ if i = 0 then (if v 1 = 0 then v 0 else 0) else 0

/-- Explicit formula for `PaperLib.MultilinearMap.zeroNonlinearTwoLocal`. -/
theorem zeroNonlinearTwoLocal_def (v : Fin 2 → ℚ) :
    zeroNonlinearTwoLocal v = fun i ↦ if i = 0 then (if v 1 = 0 then v 0 else 0) else 0 := by rfl

@[simp, grind =] theorem zeroNonlinearTwoLocal_apply_zero (v : Fin 2 → ℚ) :
    zeroNonlinearTwoLocal v 0 = if v 1 = 0 then v 0 else 0 := by rfl

@[simp, grind =] theorem zeroNonlinearTwoLocal_apply_one (v : Fin 2 → ℚ) :
    zeroNonlinearTwoLocal v 1 = 0 := by rfl

@[simp] private lemma zeroNonlinearTwoLocal_zero : zeroNonlinearTwoLocal 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma zeroNonlinearTwoLocal_smul (c : ℚ) (v : Fin 2 → ℚ) :
    zeroNonlinearTwoLocal (c • v) = c • zeroNonlinearTwoLocal v := by
  ext i; fin_cases i
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · by_cases hv : v 1 = 0 <;> simp [hc, hv]
  · simp

/-- `PaperLib.MultilinearMap.zeroNonlinearTwoLocal` is a $2$-local derivation of `0` on
`Fin 2 → ℚ`. -/
theorem isTwoLocalDerivation_zeroNonlinearTwoLocal :
    IsTwoLocalDerivation
      (0 : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ (Fin 2 → ℚ)) (Fin 2 → ℚ))
      zeroNonlinearTwoLocal := by
  intro x y
  by_cases hd : x 0 * y 1 - x 1 * y 0 ≠ 0
  · let d : ℚ := x 0 * y 1 - x 1 * y 0
    let c₁ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := (y 1 / d) • LinearMap.proj 0 - (y 0 / d) • LinearMap.proj 1
    let c₂ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := (x 0 / d) • LinearMap.proj 1 - (x 1 / d) • LinearMap.proj 0
    refine ⟨c₁.smulRight (zeroNonlinearTwoLocal x) + c₂.smulRight (zeroNonlinearTwoLocal y),
      mem_derivationLieAlgebra_zero _, ?_, ?_⟩
    · have hc₁x : c₁ x = 1 := by
        calc c₁ x = (x 0 * y 1 - x 1 * y 0) / d := by simp [c₁]; ring
          _ = 1 := div_self hd
      have hc₂x : c₂ x = 0 := by simp [c₂]; ring
      simp [hc₁x, hc₂x]
    · have hc₁y : c₁ y = 0 := by simp [c₁]; ring
      have hc₂y : c₂ y = 1 := by
        calc c₂ y = (x 0 * y 1 - x 1 * y 0) / d := by simp [c₂]; ring
          _ = 1 := div_self hd
      simp [hc₁y, hc₂y]
  · push Not at hd
    have hdet : x 0 * y 1 = x 1 * y 0 := sub_eq_zero.mp hd
    by_cases hx0 : x 0 ≠ 0
    · let φ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := (x 0)⁻¹ • LinearMap.proj 0
      have hy : y = (φ y) • x := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, φ, LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [mul_assoc, mul_comm (y 0) (x 0), inv_mul_cancel_left₀ hx0]
        · simp only [Fin.mk_one, φ, LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply,
            smul_eq_mul]
          calc y 1 = (x 0)⁻¹ * (x 0 * y 1) := by rw [inv_mul_cancel_left₀ hx0]
            _ = (x 0)⁻¹ * (x 1 * y 0) := by rw [hdet]
            _ = (x 0)⁻¹ * y 0 * x 1 := by ring
      refine ⟨φ.smulRight (zeroNonlinearTwoLocal x), mem_derivationLieAlgebra_zero _, ?_, ?_⟩
      · simp [φ, inv_mul_cancel₀ hx0]
      · rw [hy, zeroNonlinearTwoLocal_smul]; simp [φ, hx0]
    · push Not at hx0
      by_cases hx1 : x 1 ≠ 0
      · have hmul0 : x 1 * y 0 = 0 := by rw [← hdet, hx0, zero_mul]
        have hy0 : y 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hx1
        let φ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := (x 1)⁻¹ • LinearMap.proj 1
        have hy : y = (φ y) • x := by
          ext i; fin_cases i
          · simp [φ, hx0, hy0]
          · simp only [Fin.mk_one, φ, LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply,
              smul_eq_mul]
            rw [mul_assoc, mul_comm (y 1) (x 1), inv_mul_cancel_left₀ hx1]
        refine ⟨φ.smulRight (zeroNonlinearTwoLocal x), mem_derivationLieAlgebra_zero _, ?_, ?_⟩
        · simp [φ, inv_mul_cancel₀ hx1]
        · rw [hy, zeroNonlinearTwoLocal_smul]; simp [φ, hx1]
      · push Not at hx1
        have hx : x = 0 := by ext i; fin_cases i <;> simp [hx0, hx1]
        subst hx
        by_cases hy0 : y 0 ≠ 0
        · exact ⟨((y 0)⁻¹ • LinearMap.proj 0).smulRight (zeroNonlinearTwoLocal y),
            mem_derivationLieAlgebra_zero _, by simp, by simp [inv_mul_cancel₀ hy0]⟩
        · push Not at hy0
          by_cases hy1 : y 1 ≠ 0
          · exact ⟨((y 1)⁻¹ • LinearMap.proj 1).smulRight (zeroNonlinearTwoLocal y),
              mem_derivationLieAlgebra_zero _, by simp, by simp [inv_mul_cancel₀ hy1]⟩
          · push Not at hy1
            have hy : y = 0 := by ext i; fin_cases i <;> simp [hy0, hy1]
            subst hy; exact ⟨0, mem_derivationLieAlgebra_zero _, by simp, by simp⟩

/-- `PaperLib.MultilinearMap.zeroNonlinearTwoLocal` does not coincide with any linear endomorphism
on `Fin 2 → ℚ`, separating local and $2$-local derivation rigidity when derivations are not
skew-symmetric. -/
theorem not_exists_linearMap_eq_zeroNonlinearTwoLocal :
    ¬ ∃ L : Module.End ℚ (Fin 2 → ℚ), ∀ v : Fin 2 → ℚ, zeroNonlinearTwoLocal v = L v := by
  rintro ⟨L, hL⟩
  have hadd := congrFun (map_add L (Pi.single 0 1) (Pi.single 1 1)) 0
  rw [← hL (Pi.single 0 1 + Pi.single 1 1), ← hL (Pi.single 0 1), ← hL (Pi.single 1 1)] at hadd
  simp at hadd

/-- The three-dimensional **cross-product bilinear algebra** on `Fin 3 → ℚ`. -/
def crossMulRat :
    MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ (Fin 3 → ℚ)) (Fin 3 → ℚ) where
  toFun x k :=
    match k with
    | 0 => x 0 1 * x 1 2 - x 0 2 * x 1 1
    | 1 => x 0 2 * x 1 0 - x 0 0 * x 1 2
    | 2 => x 0 0 * x 1 1 - x 0 1 * x 1 0
  map_update_add' m i u v := by
    have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec; ext k; fin_cases i <;> fin_cases k <;> simp <;> ring
  map_update_smul' m i c u := by
    have hdec : ‹DecidableEq (Fin 2)› = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec; ext k; fin_cases i <;> fin_cases k <;> simp <;> ring

@[simp, grind =] theorem crossMulRat_apply_zero (x : Fin 2 → Fin 3 → ℚ) :
    crossMulRat x 0 = x 0 1 * x 1 2 - x 0 2 * x 1 1 := by rfl

@[simp, grind =] theorem crossMulRat_apply_one (x : Fin 2 → Fin 3 → ℚ) :
    crossMulRat x 1 = x 0 2 * x 1 0 - x 0 0 * x 1 2 := by rfl

@[simp, grind =] theorem crossMulRat_apply_two (x : Fin 2 → Fin 3 → ℚ) :
    crossMulRat x 2 = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by rfl

private def fin2Pair (u v : Fin 3 → ℚ) : Fin 2 → Fin 3 → ℚ := fun r ↦ if r = 0 then u else v

@[simp] private lemma fin2Pair_zero (u v : Fin 3 → ℚ) : fin2Pair u v 0 = u := rfl

@[simp] private lemma fin2Pair_one (u v : Fin 3 → ℚ) : fin2Pair u v 1 = v := rfl

private lemma crossMulRat_e0_e1 :
    crossMulRat (fin2Pair (Pi.single 0 1) (Pi.single 1 1)) = Pi.single 2 1 := by
  ext k; fin_cases k <;> simp

private lemma crossMulRat_e1_e2 :
    crossMulRat (fin2Pair (Pi.single 1 1) (Pi.single 2 1)) = Pi.single 0 1 := by
  ext k; fin_cases k <;> simp

private lemma crossMulRat_e2_e0 :
    crossMulRat (fin2Pair (Pi.single 2 1) (Pi.single 0 1)) = Pi.single 1 1 := by
  ext k; fin_cases k <;> simp

/-- The rational cross-product algebra `PaperLib.MultilinearMap.crossMulRat` is simple. -/
theorem isSimple_crossMulRat : IsSimple crossMulRat := by
  refine ⟨inferInstance, ?_, fun I hI ↦ ?_⟩
  · intro hzero
    have hval := congrFun (DFunLike.congr_fun hzero
      (fin2Pair (Pi.single 1 1) (Pi.single 2 1))) 0
    simp at hval
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hsmul0 : v 0 • Pi.single 1 (1 : ℚ) ∈ I := by
        convert hI 0 (fin2Pair (crossMulRat (fin2Pair v (Pi.single 1 1))) (Pi.single 0 1))
          (hI 0 (fin2Pair v (Pi.single 1 1)) hvI) using 1
        ext k; fin_cases k <;> simp
      have hsmul1 : v 1 • Pi.single 2 (1 : ℚ) ∈ I := by
        convert hI 0 (fin2Pair (crossMulRat (fin2Pair v (Pi.single 2 1))) (Pi.single 1 1))
          (hI 0 (fin2Pair v (Pi.single 2 1)) hvI) using 1
        ext k; fin_cases k <;> simp
      have hsmul2 : v 2 • Pi.single 0 (1 : ℚ) ∈ I := by
        convert hI 0 (fin2Pair (crossMulRat (fin2Pair v (Pi.single 0 1))) (Pi.single 2 1))
          (hI 0 (fin2Pair v (Pi.single 0 1)) hvI) using 1
        ext k; fin_cases k <;> simp
      have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra h; push Not at h; apply hv0; ext k; fin_cases k <;> simp [h]
      have hall : Pi.single 0 (1 : ℚ) ∈ I ∧ Pi.single 1 (1 : ℚ) ∈ I ∧
          Pi.single 2 (1 : ℚ) ∈ I := by
        rcases hcoord with hv0' | hv1' | hv2'
        · have he1 : Pi.single 1 (1 : ℚ) ∈ I := by
            simpa [inv_smul_smul₀ hv0'] using I.smul_mem (v 0)⁻¹ hsmul0
          have he0 : Pi.single 0 (1 : ℚ) ∈ I :=
            crossMulRat_e1_e2 ▸ hI 0 (fin2Pair (Pi.single 1 1) (Pi.single 2 1)) he1
          exact ⟨he0, he1,
            crossMulRat_e0_e1 ▸ hI 0 (fin2Pair (Pi.single 0 1) (Pi.single 1 1)) he0⟩
        · have he2 : Pi.single 2 (1 : ℚ) ∈ I := by
            simpa [inv_smul_smul₀ hv1'] using I.smul_mem (v 1)⁻¹ hsmul1
          have he1 : Pi.single 1 (1 : ℚ) ∈ I :=
            crossMulRat_e2_e0 ▸ hI 0 (fin2Pair (Pi.single 2 1) (Pi.single 0 1)) he2
          exact ⟨crossMulRat_e1_e2 ▸ hI 0 (fin2Pair (Pi.single 1 1) (Pi.single 2 1)) he1,
            he1, he2⟩
        · have he0 : Pi.single 0 (1 : ℚ) ∈ I := by
            simpa [inv_smul_smul₀ hv2'] using I.smul_mem (v 2)⁻¹ hsmul2
          have he2 : Pi.single 2 (1 : ℚ) ∈ I :=
            crossMulRat_e0_e1 ▸ hI 0 (fin2Pair (Pi.single 0 1) (Pi.single 1 1)) he0
          exact ⟨he0,
            crossMulRat_e2_e0 ▸ hI 0 (fin2Pair (Pi.single 2 1) (Pi.single 0 1)) he2, he2⟩
      refine top_unique fun w _ ↦ ?_
      rw [← Finset.univ_sum_single w]
      refine Submodule.sum_mem I fun k _ ↦ ?_
      have hsingle : Pi.single k (w k) = w k • Pi.single k (1 : ℚ) := by
        ext j; rcases eq_or_ne j k with rfl | hjk <;> simp [*]
      rw [hsingle]
      fin_cases k
      · exact I.smul_mem (w 0) hall.1
      · exact I.smul_mem (w 1) hall.2.1
      · exact I.smul_mem (w 2) hall.2.2

/-- The derived submodule of `PaperLib.MultilinearMap.crossMulRat` is `⊤`. -/
theorem derivedSubmodule_crossMulRat_eq_top : derivedSubmodule crossMulRat = ⊤ :=
  isSimple_crossMulRat.derivedSubmodule_eq_top

/-- In the standard basis `Pi.basisFun ℚ (Fin 3)`, `derivationLieAlgebra crossMulRat` consists
precisely of the zero-diagonal antisymmetric `3 × 3` matrices (`𝔰𝔬₃(ℚ)`). -/
theorem mem_derivationLieAlgebra_crossMulRat_iff (D : Module.End ℚ (Fin 3 → ℚ)) :
    D ∈ derivationLieAlgebra crossMulRat ↔
      (∀ k : Fin 3,
        LinearMap.toMatrix (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3)) D k k = 0) ∧
      (LinearMap.toMatrix (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3)) D)ᵀ =
        -LinearMap.toMatrix (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3)) D := by
  let b := Pi.basisFun ℚ (Fin 3)
  have hupd0 (u v w : Fin 3 → ℚ) : Function.update (fin2Pair u v) 0 w = fin2Pair w v := by
    ext r k; fin_cases r <;> simp [fin2Pair]
  have hupd1 (u v w : Fin 3 → ℚ) : Function.update (fin2Pair u v) 1 w = fin2Pair u w := by
    ext r k; fin_cases r <;> simp [fin2Pair]
  constructor
  · intro hD
    have h01 := hD (fin2Pair (Pi.single 0 1) (Pi.single 1 1))
    have h12 := hD (fin2Pair (Pi.single 1 1) (Pi.single 2 1))
    have h20 := hD (fin2Pair (Pi.single 2 1) (Pi.single 0 1))
    have e01_0 := congrFun h01 0; have e01_1 := congrFun h01 1; have e01_2 := congrFun h01 2
    have e12_0 := congrFun h12 0; have e12_1 := congrFun h12 1; have e12_2 := congrFun h12 2
    have e20_0 := congrFun h20 0; have e20_1 := congrFun h20 1; have e20_2 := congrFun h20 2
    simp only [Fin.sum_univ_two, crossMulRat_e0_e1, crossMulRat_e1_e2, crossMulRat_e2_e0,
      fin2Pair_zero, fin2Pair_one, hupd0, hupd1,
      Pi.add_apply, crossMulRat_apply_zero, crossMulRat_apply_one, crossMulRat_apply_two,
      Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      mul_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub]
      at e01_0 e01_1 e01_2 e12_0 e12_1 e12_2 e20_0 e20_1 e20_2
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> linarith
  · rintro ⟨hdiag, hskew⟩ x
    have hentry (i j : Fin 3) : D (Pi.single j 1) i = -D (Pi.single i 1) j := by
      simpa [b, LinearMap.toMatrix_apply, Matrix.transpose_apply] using
        congrFun (congrFun hskew j) i
    have hd0 : D (Pi.single 0 1) 0 = 0 := by simpa [b, LinearMap.toMatrix_apply] using hdiag 0
    have hd1 : D (Pi.single 1 1) 1 = 0 := by simpa [b, LinearMap.toMatrix_apply] using hdiag 1
    have hd2 : D (Pi.single 2 1) 2 = 0 := by simpa [b, LinearMap.toMatrix_apply] using hdiag 2
    have hexpand (v : Fin 3 → ℚ) :
        D v = v 0 • D (Pi.single 0 1) + v 1 • D (Pi.single 1 1) + v 2 • D (Pi.single 2 1) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      simp only [Fin.sum_univ_three, _root_.map_add]
      have hs (k : Fin 3) : Pi.single k (v k) = v k • Pi.single k (1 : ℚ) := by
        ext j; rcases eq_or_ne j k with rfl | hjk <;> simp [*]
      rw [hs 0, hs 1, hs 2, _root_.map_smul, _root_.map_smul, _root_.map_smul, add_assoc]
    have hxc := hexpand (crossMulRat x)
    have hx0 := hexpand (x 0)
    have hx1 := hexpand (x 1)
    ext k
    rw [hxc]
    simp only [Fin.sum_univ_two, Finset.sum_apply]
    fin_cases k <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          crossMulRat_apply_zero, crossMulRat_apply_one, crossMulRat_apply_two,
          Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rw [hx0, hx1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hd0, hd1, hd2, hentry 1 0, hentry 2 0, hentry 2 1]
        ring

/-- Every (not necessarily linear) $2$-local derivation on the finite direct product
`piMul (fun _ : Fin 2 ↦ crossMulRat)` is a global derivation, instantiating both skew-symmetric
rigidity and direct-product reduction on a non-abelian semisimple algebra. -/
theorem exists_derivation_piMul_crossMulRat
    {Δ : (Fin 2 → Fin 3 → ℚ) → (Fin 2 → Fin 3 → ℚ)}
    (hΔ : IsTwoLocalDerivation (piMul (fun _ : Fin 2 ↦ crossMulRat)) Δ) :
    ∃ D ∈ derivationLieAlgebra (piMul (fun _ : Fin 2 ↦ crossMulRat)),
      ∀ x : Fin 2 → Fin 3 → ℚ, Δ x = D x := by
  refine hΔ.exists_derivation_piMul (by decide : 2 ≤ Fintype.card (Fin 2))
    (fun _ ↦ derivedSubmodule_crossMulRat_eq_top) fun _ Δs hΔs ↦ ?_
  obtain ⟨D, hD, -⟩ := hΔs.existsUnique_derivation_of_iff_skew_toMatrix
    (Pi.basisFun ℚ (Fin 3)) mem_derivationLieAlgebra_crossMulRat_iff
  exact ⟨D.1, D.2, hD⟩

end RationalWitnesses

end PaperLib.MultilinearMap
