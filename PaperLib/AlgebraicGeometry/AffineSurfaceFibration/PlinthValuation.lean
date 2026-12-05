module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
public import PaperLib.Meta.Megatheorem
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.TorsionFree
import PaperLib.AlgebraicGeometry.Surface.AffineSurfaceFibration.PlaneCancellation
import PaperLib.AlgebraicGeometry.Surface.AffineSurfaceFibration.PlinthPrincipality

/-!
# Sathaye Fibration, Threefold Abhyankar–Moh–Suzuki, and Plinth Valuation Theory

This module develops schematic affine plane fiber criteria (`Algebra.HasAffinePlaneFibers`),
Sathaye's Affine Plane Fibration Property (`Algebra.SathayeAffinePlaneFibrationProperty`), the
open 3-dimensional Abhyankar–Sathaye Conjecture
(`MvPolynomial.ThreefoldAbhyankarMohSuzukiProperty`), and the Daigle–Kaliman Plinth Principality
Theorem (`Derivation.isPrincipal_plinthIdeal`, proved as a `@[megatheorem_corollary]` of
Bonnet–Miyanishi–Kambayashi Quotient Surjectivity), together with degree-one valuation formulas,
coset multiplicity identities, coordinate-rank criteria, triangular plinth structure, singular-fiber
obstructions, Kuroda-type coordinate-polynomial plinth generators on `MvPolynomial (Fin 3) k`,
and (under standard Lean axioms) base-case witnesses and characteristic-`p` / dimension-four
sharpness counterexamples.

## Main declarations

- `Algebra.HasAffinePlaneFibers`, `Algebra.SathayeAffinePlaneFibrationProperty`,
  `MvPolynomial.ThreefoldAbhyankarMohSuzukiProperty`, `Derivation.isPrincipal_plinthIdeal`.
- `Algebra.hasAffinePlaneFibers_mvPolynomial_fin_two`, `Algebra.HasAffinePlaneFibers.of_algEquiv`,
  `AlgEquiv.hasAffinePlaneFibers_iff`, `Algebra.hasAffinePlaneFibers_of_nonempty_algEquiv`,
  `Algebra.not_hasAffinePlaneFibers_mvPolynomial_fin_one`,
  `Algebra.not_hasAffinePlaneFibers_polynomial`,
  `Algebra.nonempty_algEquiv_mvPolynomial_fin_two_iff_hasAffinePlaneFibers`,
  `Algebra.isCoordinate_algebraMap_X_of_hasAffinePlaneFibers`,
  `MvPolynomial.isCoordinate_iff_nonempty_quotient_algEquiv`.
- `Derivation.nonempty_notMem_kerSubalgebra_and_apply_mem_of_plinthIdeal_eq_span`,
  `Derivation.emultiplicity_eq_sInf_image_apply_of_plinthIdeal_eq_span`,
  `Derivation.exists_preslice_unique_decomposition_of_plinthIdeal_eq_span`,
  `Derivation.exists_emultiplicity_add_and_pow_dvd_coset_of_plinthIdeal_eq_span`,
  `Derivation.plinthIdeal_le_span_of_dvd_apply_of_forall_not_dvd_add`.
- `Derivation.rank_eq_three_of_plinthIdeal_eq_span_of_algebraicIndependent_dvd`,
  `Derivation.IsTriangular.apply_X_zero_and_X_one_of_plinthIdeal_ne_top`,
  `Derivation.IsTriangularizable.exists_isCoordinate_and_mem_plinthIdeal_adjoin`,
  `Derivation.IsTamelyTriangularizable.exists_isTameCoordinate_and_mem_plinthIdeal_adjoin`,
  `Derivation.IsTriangularizable.isCoordinate_of_plinthIdeal_le_span_of_aeval_eq_zero`,
  `Derivation.not_isTriangularizable_of_plinthIdeal_le_span_of_aeval_pderiv_eq_zero`,
  `Derivation.IsTriangularizable.isCoordinate_of_plinthIdeal_le_span_of_isAlgClosed`.
- `@[megatheorem_corollary]` consequences of Bonnet–Miyanishi–Kambayashi Quotient Surjectivity:
  `Derivation.isPrincipal_plinthIdeal`,
  `Derivation.exists_prime_plinthIdeal_le_span`,
  `Derivation.IsTriangularizable.exists_isCoordinate_plinthIdeal_eq_span_aeval`,
  `Derivation.IsTamelyTriangularizable.exists_isTameCoordinate_plinthIdeal_eq_span_aeval`,
  `Derivation.IsTriangularizable.exists_isCoordinate_plinthIdeal_le_span_of_isAlgClosed`.
- Base-case witnesses and sharpness counterexamples (under standard Lean axioms):
  `Algebra.exists_nontrivial_hasAffinePlaneFibers`,
  `Algebra.exists_nontrivial_not_hasAffinePlaneFibers`,
  `Algebra.exists_nontrivial_sathayeAffinePlaneFibration_witness`,
  `MvPolynomial.exists_nontrivial_threefoldAbhyankarMohSuzuki_witness`,
  `Derivation.exists_nontrivial_daigleKalimanPlinthPrincipality_witness`,
  `Derivation.isPrincipal_plinthIdeal_pderiv_zero`,
  `Derivation.not_isPrincipal_plinthIdeal_charP`,
  `Derivation.not_isPrincipal_plinthIdeal_fin_four`.

## References

- D. Daigle and S. Kaliman, *A note on locally nilpotent derivations and variables of $k[X,Y,Z]$*,
  Canad. Math. Bull. 52 (2009), no. 4, 535–543 (DOI: `10.4153/cmb-2009-054-5`).
- P. Bonnet, *Surjectivity of quotient maps for algebraic $(\mathbb{C}, +)$-actions and polynomial
  maps with contractible fibers*, Transformation Groups 7 (2002), no. 1, 3–14, Theorem 1.2
  (DOI: `10.1007/BF01253462`, MR1888473, Zbl 1013.14017).
- G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, 2nd ed., Springer, 2017
  (DOI: `10.1007/978-3-662-55350-3`).
- A. Sathaye, *Polynomial ring in two variables over a D.V.R.: A criterion*, Invent. Math. 74
  (1983), 159–168 (DOI: `10.1007/bf01388536`).
- T. Asanuma, *Polynomial fibre rings of algebras over noetherian rings*, Invent. Math. 87 (1987),
  101–127 (DOI: `10.1007/bf01389155`).
-/

public section

open scoped TensorProduct
universe u
/-! ### 1. Affine plane fibers, Sathaye fibration, AMS rectification, and Daigle–Kaliman -/
namespace Algebra
/-- A commutative `R`-algebra `B` over a commutative ring `R` *has affine plane fibers* over
$\mathrm{Spec}(R)$ if for every prime ideal $\mathfrak{p}$ of $R$, the schematic fiber
$\kappa(\mathfrak{p}) \otimes_R B$ is isomorphic over $\kappa(\mathfrak{p})$ to
$\kappa(\mathfrak{p})[Y_0, Y_1]$. -/
@[expose]
def HasAffinePlaneFibers (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] MvPolynomial (Fin 2) p.ResidueField)

/-- Definitional unfolding of `Algebra.HasAffinePlaneFibers`. -/
theorem hasAffinePlaneFibers_def (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    HasAffinePlaneFibers R B = ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] MvPolynomial (Fin 2) p.ResidueField) :=
  rfl

@[simp, grind =]
theorem hasAffinePlaneFibers_iff (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    HasAffinePlaneFibers R B ↔ ∀ (p : Ideal R) [p.IsPrime],
      Nonempty ((p.ResidueField ⊗[R] B) ≃ₐ[p.ResidueField] MvPolynomial (Fin 2) p.ResidueField) :=
  Iff.rfl

/-- **Sathaye's Affine Plane Fibration Property** at universe `u`: every finitely generated flat
commutative `k[T]`-algebra `B : Type u` over a characteristic-zero field `k : Type u` having affine
plane fibers over $\mathrm{Spec}(k[T])$ is isomorphic over `k[T]` to `MvPolynomial (Fin 2)
(Polynomial k)`. -/
@[expose]
def SathayeAffinePlaneFibrationProperty : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (B : Type u) [CommRing B] [Algebra (Polynomial k) B]
    [Algebra.FiniteType (Polynomial k) B] [Module.Flat (Polynomial k) B],
    HasAffinePlaneFibers (Polynomial k) B →
      Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k))

/-- Definitional unfolding of `Algebra.SathayeAffinePlaneFibrationProperty`. -/
theorem sathayeAffinePlaneFibrationProperty_def :
    SathayeAffinePlaneFibrationProperty.{u} =
      ∀ (k : Type u) [Field k] [CharZero k] (B : Type u) [CommRing B] [Algebra (Polynomial k) B]
        [Algebra.FiniteType (Polynomial k) B] [Module.Flat (Polynomial k) B],
        HasAffinePlaneFibers (Polynomial k) B →
          Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) := rfl

@[simp, grind =] theorem sathayeAffinePlaneFibrationProperty_iff :
    SathayeAffinePlaneFibrationProperty.{u} ↔
      ∀ (k : Type u) [Field k] [CharZero k] (B : Type u) [CommRing B] [Algebra (Polynomial k) B]
        [Algebra.FiniteType (Polynomial k) B] [Module.Flat (Polynomial k) B],
        HasAffinePlaneFibers (Polynomial k) B →
          Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) := Iff.rfl

end Algebra
namespace MvPolynomial

/-- **Open 3-dimensional Abhyankar–Sathaye Conjecture** (Threefold Abhyankar–Moh–Suzuki Coordinate
Property) at universe `u`: for every characteristic-zero field `k : Type u` and
`f : MvPolynomial (Fin 3) k`, if `MvPolynomial (Fin 3) k ⧸ Ideal.span {f}` is isomorphic over `k`
to `MvPolynomial (Fin 2) k`, then `f` is a polynomial coordinate of `MvPolynomial (Fin 3) k` over
`k`. Because this conjecture remains open in dimension 3, it is intentionally formulated as a
`def ... : Prop` hypothesis and is never declared as a `megatheorem`. -/
@[expose]
def ThreefoldAbhyankarMohSuzukiProperty : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (f : MvPolynomial (Fin 3) k),
    Nonempty ((MvPolynomial (Fin 3) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 2) k) →
      f.IsCoordinate

/-- Definitional unfolding of `MvPolynomial.ThreefoldAbhyankarMohSuzukiProperty`. -/
theorem threefoldAbhyankarMohSuzukiProperty_def :
    ThreefoldAbhyankarMohSuzukiProperty.{u} =
      ∀ (k : Type u) [Field k] [CharZero k] (f : MvPolynomial (Fin 3) k),
        Nonempty ((MvPolynomial (Fin 3) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 2) k) →
          f.IsCoordinate := rfl

@[simp, grind =] theorem threefoldAbhyankarMohSuzukiProperty_iff :
    ThreefoldAbhyankarMohSuzukiProperty.{u} ↔
      ∀ (k : Type u) [Field k] [CharZero k] (f : MvPolynomial (Fin 3) k),
        Nonempty ((MvPolynomial (Fin 3) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 2) k) →
          f.IsCoordinate := Iff.rfl

end MvPolynomial
namespace Derivation

/-- **Daigle–Kaliman Plinth Principality Theorem** (D. Daigle and S. Kaliman, *A note on locally
nilpotent derivations and variables of $k[X,Y,Z]$*, Canad. Math. Bull. 52 (2009), no. 4,
535–543): over any characteristic-zero field `k`, the plinth ideal `D.plinthIdeal` of every
locally nilpotent `k`-derivation `D` on `MvPolynomial (Fin 3) k` is a principal ideal of
`D.kerSubalgebra`. -/
@[megatheorem_corollary]
theorem isPrincipal_plinthIdeal
    {k : Type u} [Field k] [CharZero k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) :
    D.plinthIdeal.IsPrincipal := by
  by_cases hD0 : D = 0
  · refine ⟨⟨0, ?_⟩⟩
    rw [Ideal.submodule_span_eq, Ideal.span_singleton_zero, D.plinthIdeal_eq_bot_iff hD]
    exact hD0
  · obtain ⟨φ, hsurj⟩ :=
      PaperLib.AffineSurfaceFibration.exists_algEquiv_kerSubalgebra_and_surjective_comap hD0 hD
    exact PaperLib.AffineSurfaceFibration.isPrincipal_plinthIdeal_of_algEquiv_and_surjective_comap
      hD0 hD φ hsurj

end Derivation
/-! ### 2. Unconditional converses, fiber criteria, and coordinate equivalences -/
namespace Algebra
/-- Over every commutative ring `R`, the bivariate polynomial algebra `MvPolynomial (Fin 2) R`
unconditionally has affine plane fibers over $\mathrm{Spec}(R)$. -/
theorem hasAffinePlaneFibers_mvPolynomial_fin_two (R : Type*) [CommRing R] :
    HasAffinePlaneFibers R (MvPolynomial (Fin 2) R) := by
  rw [hasAffinePlaneFibers_iff]; intro p hp
  exact ⟨MvPolynomial.algebraTensorAlgEquiv R p.ResidueField⟩

/-- `Algebra.HasAffinePlaneFibers` transfers forward along any `R`-algebra isomorphism. -/
theorem HasAffinePlaneFibers.of_algEquiv {R B₁ B₂ : Type*} [CommRing R] [CommRing B₁]
    [CommRing B₂] [Algebra R B₁] [Algebra R B₂]
    (h : HasAffinePlaneFibers R B₁) (e : B₁ ≃ₐ[R] B₂) :
    HasAffinePlaneFibers R B₂ := by
  rw [hasAffinePlaneFibers_iff] at h ⊢; intro p hp; obtain ⟨φ⟩ := h p
  exact ⟨(Algebra.TensorProduct.congr
    (AlgEquiv.refl : p.ResidueField ≃ₐ[p.ResidueField] p.ResidueField) e.symm).trans φ⟩
end Algebra
namespace AlgEquiv
/-- Invariance of `Algebra.HasAffinePlaneFibers` across `R`-algebra isomorphisms. -/
theorem hasAffinePlaneFibers_iff {R B₁ B₂ : Type*} [CommRing R] [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] (e : B₁ ≃ₐ[R] B₂) :
    Algebra.HasAffinePlaneFibers R B₁ ↔ Algebra.HasAffinePlaneFibers R B₂ :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩
end AlgEquiv
namespace Algebra
/-- Every commutative `R`-algebra isomorphic over `R` to `MvPolynomial (Fin 2) R` has affine
plane fibers over $\mathrm{Spec}(R)$. -/
theorem hasAffinePlaneFibers_of_nonempty_algEquiv {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (h : Nonempty (B ≃ₐ[R] MvPolynomial (Fin 2) R)) :
    HasAffinePlaneFibers R B := by
  rcases h with ⟨e⟩; exact (hasAffinePlaneFibers_mvPolynomial_fin_two R).of_algEquiv e.symm

/-- Over every integral domain `R`, `MvPolynomial (Fin 1) R` does not have affine plane fibers
over $\mathrm{Spec}(R)$, since its generic fiber over `(0)` has transcendence degree `1 ≠ 2`. -/
theorem not_hasAffinePlaneFibers_mvPolynomial_fin_one (R : Type*) [CommRing R] [IsDomain R] :
    ¬ HasAffinePlaneFibers R (MvPolynomial (Fin 1) R) := by
  rw [hasAffinePlaneFibers_iff]; intro h; obtain ⟨φ⟩ := h (⊥ : Ideal R)
  let K := (⊥ : Ideal R).ResidueField
  let ψ : MvPolynomial (Fin 1) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    (MvPolynomial.algebraTensorAlgEquiv R K).symm.trans φ
  have htr := ψ.trdeg_eq
  rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr; simp at htr

/-- Over every integral domain `R`, the univariate polynomial algebra `Polynomial R` does not
have affine plane fibers over $\mathrm{Spec}(R)$. -/
theorem not_hasAffinePlaneFibers_polynomial (R : Type*) [CommRing R] [IsDomain R] :
    ¬ HasAffinePlaneFibers R (Polynomial R) := by
  let e : Polynomial R ≃ₐ[R] MvPolynomial (Fin 1) R :=
    AlgEquiv.ofAlgHom (Polynomial.aeval (MvPolynomial.X 0))
      (MvPolynomial.aeval fun i ↦ Fin.cases Polynomial.X Fin.elim0 i)
      (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)
      (Polynomial.algHom_ext (by simp))
  exact e.hasAffinePlaneFibers_iff.not.mpr (not_hasAffinePlaneFibers_mvPolynomial_fin_one R)

/-- Under `Algebra.SathayeAffinePlaneFibrationProperty`, a finitely generated flat commutative
`k[T]`-algebra `B` over a characteristic-zero field `k` is isomorphic over `k[T]` to
`(k[T])[Y_0, Y_1]` if and only if `B` has affine plane fibers over $\mathrm{Spec}(k[T])$. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_iff_hasAffinePlaneFibers
    (hSathaye : SathayeAffinePlaneFibrationProperty.{u})
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B] [Algebra (Polynomial k) B]
    [Algebra.FiniteType (Polynomial k) B] [Module.Flat (Polynomial k) B] :
    Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) ↔
      HasAffinePlaneFibers (Polynomial k) B :=
  ⟨hasAffinePlaneFibers_of_nonempty_algEquiv, hSathaye k B⟩

/-- Under `Algebra.SathayeAffinePlaneFibrationProperty`, if a commutative `k[T]`-algebra `B` over
a characteristic-zero field `k` has affine plane fibers over $\mathrm{Spec}(k[T])$ and admits a
`k`-algebra isomorphism `e : B ≃ₐ[k] MvPolynomial (Fin 3) k` compatible with `k → k[T] → B`, then
`e (algebraMap (Polynomial k) B Polynomial.X)` is a polynomial coordinate over `k`. -/
theorem isCoordinate_algebraMap_X_of_hasAffinePlaneFibers
    (hSathaye : SathayeAffinePlaneFibrationProperty.{u})
    {k : Type u} [Field k] [CharZero k] {B : Type u} [CommRing B]
    [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
    (hfib : HasAffinePlaneFibers (Polynomial k) B) (e : B ≃ₐ[k] MvPolynomial (Fin 3) k) :
    (e (algebraMap (Polynomial k) B Polynomial.X)).IsCoordinate := by
  have : Algebra.FiniteType k B :=
    (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 3) k)).equiv e.symm
  have : Algebra.FiniteType (Polynomial k) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) B
  have : IsDomain B := Function.Injective.isDomain e.toRingHom e.injective
  have hinj : Function.Injective (algebraMap (Polynomial k) B) := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    by_contra hp
    let K := (⊥ : Ideal (Polynomial k)).ResidueField
    obtain ⟨φ⟩ := hfib (⊥ : Ideal (Polynomial k))
    have hpK : algebraMap (Polynomial k) K p ≠ 0 := by
      simpa [K, Ideal.algebraMap_residueField_eq_zero] using hp
    have h10 : (1 : K ⊗[Polynomial k] B) = 0 := by
      calc (1 : K ⊗[Polynomial k] B)
          = (1 : K) ⊗ₜ[Polynomial k] (1 : B) := rfl
        _ = (p • (algebraMap (Polynomial k) K p)⁻¹) ⊗ₜ[Polynomial k] (1 : B) := by
            rw [Algebra.smul_def, mul_inv_cancel₀ hpK]
        _ = (algebraMap (Polynomial k) K p)⁻¹ ⊗ₜ[Polynomial k] (p • (1 : B)) :=
            TensorProduct.smul_tmul p _ _
        _ = (algebraMap (Polynomial k) K p)⁻¹ ⊗ₜ[Polynomial k] 0 := by
            rw [Algebra.smul_def, hp0, zero_mul]
        _ = 0 := TensorProduct.tmul_zero _ _
    have hφ := congr_arg φ h10
    rw [map_one, map_zero] at hφ
    exact one_ne_zero hφ
  have : Module.IsTorsionFree (Polynomial k) B := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro p b hpb
    rw [Algebra.smul_def, mul_eq_zero] at hpb
    exact hpb.imp (fun hp ↦ hinj (hp.trans (map_zero _).symm)) (fun hb ↦ hb)
  have : Module.Flat (Polynomial k) B :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  obtain ⟨ψ⟩ := hSathaye k B hfib
  let σ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
    (MvPolynomial.finZeroPolynomialEquiv k 2).trans ((ψ.symm.restrictScalars k).trans e)
  refine ⟨0, σ, ?_⟩
  simp only [σ, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    MvPolynomial.finZeroPolynomialEquiv_X_zero]
  rw [← MvPolynomial.algebraMap_eq, ψ.symm.commutes Polynomial.X]
end Algebra
namespace MvPolynomial
/-- Under `MvPolynomial.ThreefoldAbhyankarMohSuzukiProperty`, `f : MvPolynomial (Fin 3) k` over a
characteristic-zero field `k` is a coordinate over `k` if and only if `MvPolynomial (Fin 3) k ⧸
Ideal.span {f}` is isomorphic over `k` to `MvPolynomial (Fin 2) k`. -/
theorem isCoordinate_iff_nonempty_quotient_algEquiv
    (hAMS : ThreefoldAbhyankarMohSuzukiProperty.{u})
    {k : Type u} [Field k] [CharZero k] (f : MvPolynomial (Fin 3) k) :
    f.IsCoordinate ↔
      Nonempty ((MvPolynomial (Fin 3) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 2) k) :=
  ⟨IsCoordinate.nonempty_quotient_algEquiv, hAMS k f⟩
end MvPolynomial
/-! ### 3. Valuation decomposition, singular-plinth obstructions, and coordinate plinths -/
namespace Derivation
section PrincipalPlinthValuation
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- If `D.plinthIdeal = Ideal.span {α}` with `α ≠ 0`, then the set `{g : A | g ∉ D.kerSubalgebra
∧ D g ∈ D.kerSubalgebra}` of degree-one elements is nonempty. -/
theorem nonempty_notMem_kerSubalgebra_and_apply_mem_of_plinthIdeal_eq_span
    {D : Derivation R A A} {α : D.kerSubalgebra} (hα : α ≠ 0)
    (hpl : D.plinthIdeal = Ideal.span {α}) :
    ({g : A | g ∉ D.kerSubalgebra ∧ D g ∈ D.kerSubalgebra}).Nonempty := by
  obtain ⟨s, hs⟩ := (D.mem_plinthIdeal_iff α).mp (hpl ▸ Ideal.subset_span rfl)
  refine ⟨s, fun hs_ker ↦ hα (Subtype.ext ?_), hs.symm ▸ α.2⟩
  rw [← hs, (D.mem_kerSubalgebra_iff s).mp hs_ker, ZeroMemClass.coe_zero]

/-- **Degree-one plinth valuation formula**: if `D.plinthIdeal = Ideal.span {α}` with `α ≠ 0`,
then for every `q : A`, `emultiplicity q (α : A)` equals the infimum in `ℕ∞` of `emultiplicity q
(D g)` over `{g : A | g ∉ D.kerSubalgebra ∧ D g ∈ D.kerSubalgebra}`. -/
theorem emultiplicity_eq_sInf_image_apply_of_plinthIdeal_eq_span
    {D : Derivation R A A} {α : D.kerSubalgebra} (hα : α ≠ 0)
    (hpl : D.plinthIdeal = Ideal.span {α}) (q : A) :
    emultiplicity q (α : A) =
      sInf ((fun g : A ↦ emultiplicity q (D g)) ''
        {g : A | g ∉ D.kerSubalgebra ∧ D g ∈ D.kerSubalgebra}) := by
  obtain ⟨s, hs⟩ := (D.mem_plinthIdeal_iff α).mp (hpl ▸ Ideal.subset_span rfl)
  have hs_set : s ∈ {g : A | g ∉ D.kerSubalgebra ∧ D g ∈ D.kerSubalgebra} := by
    refine ⟨fun hs_ker ↦ hα (Subtype.ext ?_), hs.symm ▸ α.2⟩
    rw [← hs, (D.mem_kerSubalgebra_iff s).mp hs_ker, ZeroMemClass.coe_zero]
  refine le_antisymm (le_sInf ?_) (hs ▸ sInf_le ⟨s, hs_set, rfl⟩)
  rintro _ ⟨g, ⟨_, hg_ker⟩, rfl⟩; have hg_pl : (⟨D g, hg_ker⟩ : D.kerSubalgebra) ∈ Ideal.span {α} :=
    hpl ▸ (D.mem_plinthIdeal_iff _).mpr ⟨g, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hg_pl
  exact emultiplicity_le_emultiplicity_of_dvd_right ⟨c.1, congr_arg Subtype.val hc⟩

/-- **Preslice decomposition for principal plinth ideals**: over an integral domain `A`, if
`D.plinthIdeal = Ideal.span {α}` with `α ≠ 0`, then there exists `s : A` with `D s = (α : A)`
such that every `g : A` with `D g ∈ D.kerSubalgebra` admits a unique `c : D.kerSubalgebra`
satisfying `D g = (c : A) * (α : A)` and `g - (c : A) * s ∈ D.kerSubalgebra`. -/
theorem exists_preslice_unique_decomposition_of_plinthIdeal_eq_span [IsDomain A]
    {D : Derivation R A A} {α : D.kerSubalgebra} (hα : α ≠ 0)
    (hpl : D.plinthIdeal = Ideal.span {α}) :
    ∃ s : A, D s = (α : A) ∧
      ∀ g : A, D g ∈ D.kerSubalgebra →
        ∃! c : D.kerSubalgebra, D g = (c : A) * (α : A) ∧ g - (c : A) * s ∈ D.kerSubalgebra := by
  have hαA : (α : A) ≠ 0 := fun h0 ↦ hα (Subtype.ext h0)
  obtain ⟨s, hs⟩ := (D.mem_plinthIdeal_iff α).mp (hpl ▸ Ideal.subset_span rfl)
  refine ⟨s, hs, fun g hg_ker ↦ ?_⟩
  have hg_pl : (⟨D g, hg_ker⟩ : D.kerSubalgebra) ∈ Ideal.span {α} :=
    hpl ▸ (D.mem_plinthIdeal_iff _).mpr ⟨g, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hg_pl
  have hDg : D g = (c : A) * (α : A) := by simpa [mul_comm] using congr_arg Subtype.val hc
  refine ⟨c, ⟨hDg, ?_⟩, fun c' ⟨hc'₁, _⟩ ↦
    Subtype.ext (mul_right_cancel₀ hαA (hc'₁.symm.trans hDg))⟩
  rw [D.mem_kerSubalgebra_iff, map_sub, D.map_mul_of_mem_kerSubalgebra_left c.2 s, hDg, hs,
    sub_self]
end PrincipalPlinthValuation
section CosetValuationUFD
variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [Algebra R A]
/-- **Coset valuation identity**: over a unique factorization domain `A`, if `D.plinthIdeal =
Ideal.span {q}`, `s : A` satisfies `D s ≠ 0` and `D s ∈ D.kerSubalgebra`, and `p :
D.kerSubalgebra` is irreducible in `A`, then there exist `i, l : ℕ` with `emultiplicity (p : A)
(q : A) = i`, `emultiplicity (p : A) (D s) = (i + l : ℕ)`, `(s + ker(D)) ∩ p^l A ≠ ∅`, and `(s +
ker(D)) ∩ p^(l + 1) A = ∅`. -/
theorem exists_emultiplicity_add_and_pow_dvd_coset_of_plinthIdeal_eq_span
    {D : Derivation R A A} {q : D.kerSubalgebra} (hq : D.plinthIdeal = Ideal.span {q})
    {s : A} (hDs_ne : D s ≠ 0) (hDs_ker : D s ∈ D.kerSubalgebra)
    {p : D.kerSubalgebra} (hp : Irreducible (p : A)) :
    ∃ i l : ℕ, emultiplicity (p : A) (q : A) = i ∧ emultiplicity (p : A) (D s) = (i + l : ℕ) ∧
      (∃ c ∈ D.kerSubalgebra, (p : A) ^ l ∣ s + c) ∧
      ¬ ∃ c ∈ D.kerSubalgebra, (p : A) ^ (l + 1) ∣ s + c := by
  have hs_pl : (⟨D s, hDs_ker⟩ : D.kerSubalgebra) ∈ Ideal.span {q} :=
    hq ▸ (D.mem_plinthIdeal_iff _).mpr ⟨s, rfl⟩
  obtain ⟨h₁, hh₁⟩ := Ideal.mem_span_singleton.mp hs_pl
  have hDs_fac : D s = (q : A) * (h₁ : A) := congr_arg Subtype.val hh₁
  have hp_prime : Prime (p : A) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hq_fin : FiniteMultiplicity (p : A) (q : A) :=
    FiniteMultiplicity.of_not_isUnit hp.not_isUnit (left_ne_zero_of_mul (hDs_fac ▸ hDs_ne))
  have hh₁_fin : FiniteMultiplicity (p : A) (h₁ : A) :=
    FiniteMultiplicity.of_not_isUnit hp.not_isUnit (right_ne_zero_of_mul (hDs_fac ▸ hDs_ne))
  let i : ℕ := multiplicity (p : A) (q : A); let l : ℕ := multiplicity (p : A) (h₁ : A)
  have hi_eq : emultiplicity (p : A) (q : A) = i := hq_fin.emultiplicity_eq_multiplicity
  have hl_eq : emultiplicity (p : A) (h₁ : A) = l := hh₁_fin.emultiplicity_eq_multiplicity
  have hDs_mult : emultiplicity (p : A) (D s) = (i + l : ℕ) := by
    rw [hDs_fac, emultiplicity_mul hp_prime, hi_eq, hl_eq, Nat.cast_add]
  obtain ⟨t, ht⟩ := (D.mem_plinthIdeal_iff q).mp (hq ▸ Ideal.subset_span rfl)
  refine ⟨i, l, hi_eq, hDs_mult, ⟨t * (h₁ : A) - s, ?_, ?_⟩, ?_⟩
  · rw [D.mem_kerSubalgebra_iff, map_sub, mul_comm t (h₁ : A),
      D.map_mul_of_mem_kerSubalgebra_left h₁.2 t, ht, hDs_fac, mul_comm, sub_self]
  · rw [add_sub_cancel]; exact dvd_mul_of_dvd_right (pow_multiplicity_dvd (p : A) (h₁ : A)) t
  · rintro ⟨c, hc_ker, u, hu⟩
    have hp_pow_ker : (p : A) ^ (l + 1) ∈ D.kerSubalgebra := Subalgebra.pow_mem _ p.2 (l + 1)
    have hDs_u : D s = (p : A) ^ (l + 1) * D u := by
      have h1 := congr_arg D hu; rwa [map_add, (D.mem_kerSubalgebra_iff c).mp hc_ker, add_zero,
        D.map_mul_of_mem_kerSubalgebra_left hp_pow_ker u] at h1
    have hDu_ker : D u ∈ D.kerSubalgebra := by
      rw [D.mem_kerSubalgebra_iff]
      have h2 := congr_arg D hDs_u
      rw [(D.mem_kerSubalgebra_iff (D s)).mp hDs_ker,
        D.map_mul_of_mem_kerSubalgebra_left hp_pow_ker (D u)] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero (l + 1) hp.ne_zero)
    have hDu_pl : (⟨D u, hDu_ker⟩ : D.kerSubalgebra) ∈ Ideal.span {q} :=
      hq ▸ (D.mem_plinthIdeal_iff _).mpr ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hDu_pl
    have hi_le_Du : (i : ℕ∞) ≤ emultiplicity (p : A) (D u) :=
      hi_eq ▸ emultiplicity_le_emultiplicity_of_dvd_right ⟨v.1, congr_arg Subtype.val hv⟩
    have hle : ((l + 1 + i : ℕ) : ℕ∞) ≤ ((i + l : ℕ) : ℕ∞) := by
      rw [← hDs_mult, hDs_u, emultiplicity_mul hp_prime,
        emultiplicity_pow_self hp.ne_zero hp.not_isUnit (l + 1), Nat.cast_add]
      exact add_le_add_right hi_le_Du _
    have hnat : l + 1 + i ≤ i + l := Nat.cast_le.mp hle; omega

/-- **Disjoint-coset plinth containment**: over a characteristic-zero unique factorization domain
`A`, if `D` is locally nilpotent with `D.plinthIdeal = Ideal.span {q}`, `s : A` satisfies `D s ≠
0` and `D s ∈ D.kerSubalgebra`, `p : D.kerSubalgebra` is irreducible in `A` with `(p : A) ∣ D s`,
and `(p : A)` divides `s + c` for no `c ∈ D.kerSubalgebra`, then `D.plinthIdeal ≤ Ideal.span
{p}`. -/
theorem plinthIdeal_le_span_of_dvd_apply_of_forall_not_dvd_add [CharZero A]
    {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {q : D.kerSubalgebra} (hq : D.plinthIdeal = Ideal.span {q})
    {s : A} (hDs_ne : D s ≠ 0) (hDs_ker : D s ∈ D.kerSubalgebra)
    {p : D.kerSubalgebra} (hp : Irreducible (p : A)) (hp_dvd : (p : A) ∣ D s)
    (hdisj : ∀ c ∈ D.kerSubalgebra, ¬ ((p : A) ∣ s + c)) :
    D.plinthIdeal ≤ Ideal.span {p} := by
  obtain ⟨i, l, hi_eq, hDs_mult, ⟨c₀, hc₀_ker, hc₀_dvd⟩, _⟩ :=
    exists_emultiplicity_add_and_pow_dvd_coset_of_plinthIdeal_eq_span hq hDs_ne hDs_ker hp
  have hl0 : l = 0 := by
    by_contra hl_ne; exact hdisj c₀ hc₀_ker ((dvd_pow_self (p : A) hl_ne).trans hc₀_dvd)
  have h1_le : (1 : ℕ∞) ≤ emultiplicity (p : A) (q : A) := by
    rw [hi_eq, ← add_zero i, ← hl0, ← hDs_mult]
    exact le_emultiplicity_of_pow_dvd (by simpa using hp_dvd)
  have hp_dvd_q : p ∣ q :=
    (D.dvd_kerSubalgebra_iff hD p q).mpr (by simpa using pow_dvd_of_le_emultiplicity h1_le)
  rwa [hq, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
end CosetValuationUFD
section RankThreePlinthCriterion
/-- **Rank-three plinth criterion**: over any field `k`, let `D` be a `k`-derivation on
`MvPolynomial (Fin 3) k` such that every coordinate `p : D.kerSubalgebra` admits a nonzero
element of `D.plinthIdeal` lying in `k[p]`. If `D.plinthIdeal = Ideal.span {q}` where `q` is
divisible by two algebraically independent polynomials `p₁, p₂`, then `D.rank = 3`. -/
theorem rank_eq_three_of_plinthIdeal_eq_span_of_algebraicIndependent_dvd
    {k : Type*} [Field k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hcoord : ∀ p : D.kerSubalgebra, (p : MvPolynomial (Fin 3) k).IsCoordinate →
      ∃ h : D.kerSubalgebra, h ≠ 0 ∧ h ∈ D.plinthIdeal ∧
        (h : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)})
    {q : D.kerSubalgebra} (hq : D.plinthIdeal = Ideal.span {q})
    {p₁ p₂ : MvPolynomial (Fin 3) k}
    (hp₁ : p₁ ∣ (q : MvPolynomial (Fin 3) k)) (hp₂ : p₂ ∣ (q : MvPolynomial (Fin 3) k))
    (hind : AlgebraicIndependent k ![p₁, p₂]) :
    D.rank = 3 := by
  refine le_antisymm (by simpa using D.rank_le_card) ?_; by_contra hlt
  obtain ⟨e, he⟩ := (D.rank_fin_le_iff (by decide : 2 ≤ 3)).mp (by omega : D.rank ≤ 2)
  let p : D.kerSubalgebra := ⟨e (MvPolynomial.X 2), he 2 (by decide)⟩
  have hp_coord : (p : MvPolynomial (Fin 3) k).IsCoordinate := ⟨2, e, rfl⟩
  obtain ⟨h, hh_ne, hh_pl, hh_adj⟩ := hcoord p hp_coord
  rw [hq, Ideal.mem_span_singleton] at hh_pl; obtain ⟨c, rfl⟩ := hh_pl
  have hqc_ne : (q : MvPolynomial (Fin 3) k) * (c : MvPolynomial (Fin 3) k) ≠ 0 :=
    fun h0 ↦ hh_ne (Subtype.ext h0)
  have hq_ne : (q : MvPolynomial (Fin 3) k) ≠ 0 := left_ne_zero_of_mul hqc_ne
  have hq_adj : (q : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} :=
    ((MvPolynomial.mul_mem_adjoin_coordinate_iff hp_coord hq_ne
      (right_ne_zero_of_mul hqc_ne)).mp hh_adj).1
  obtain ⟨r₁, hr₁⟩ := hp₁
  have hp₁_adj : p₁ ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} :=
    ((MvPolynomial.mul_mem_adjoin_coordinate_iff hp_coord (left_ne_zero_of_mul (hr₁ ▸ hq_ne))
      (right_ne_zero_of_mul (hr₁ ▸ hq_ne))).mp (hr₁ ▸ hq_adj)).1
  obtain ⟨r₂, hr₂⟩ := hp₂
  have hp₂_adj : p₂ ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} :=
    ((MvPolynomial.mul_mem_adjoin_coordinate_iff hp_coord (left_ne_zero_of_mul (hr₂ ▸ hq_ne))
      (right_ne_zero_of_mul (hr₂ ▸ hq_ne))).mp (hr₂ ▸ hq_adj)).1
  exact MvPolynomial.not_algebraicIndependent_of_mem_adjoin_coordinate hp_coord hp₁_adj hp₂_adj hind
end RankThreePlinthCriterion
section TriangularPlinthAndObstructions
variable {k : Type*} [Field k]
private theorem exists_eq_C_of_isUnit_mvPolynomial {ι : Type*} {f : MvPolynomial ι k}
    (hf : IsUnit f) : ∃ r : k, r ≠ 0 ∧ f = MvPolynomial.C r := by
  obtain ⟨u, rfl⟩ := hf
  have hdeg : (u : MvPolynomial ι k).totalDegree + (↑u⁻¹ : MvPolynomial ι k).totalDegree = 0 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero, Units.mul_inv,
      ← MvPolynomial.C_1, MvPolynomial.totalDegree_C]
  have hu_C : (u : MvPolynomial ι k) = MvPolynomial.C ((u : MvPolynomial ι k).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hdeg)
  refine ⟨(u : MvPolynomial ι k).coeff 0, fun h0 ↦ u.ne_zero ?_, hu_C⟩
  rw [hu_C, h0, map_zero]

/-- For an irreducible triangular `k`-derivation `D` on `MvPolynomial (Fin 3) k` with
`D.plinthIdeal ≠ ⊤`, `D (X 0) = 0`, `D (X 1)` is nonzero and lies in `k[X 0]`, and `D (X 1)`
defines an element of `D.plinthIdeal`. -/
theorem IsTriangular.apply_X_zero_and_X_one_of_plinthIdeal_ne_top
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangular) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    D (MvPolynomial.X 0) = 0 ∧ D (MvPolynomial.X 1) ≠ 0 ∧
      D (MvPolynomial.X 1) ∈
        Algebra.adjoin k ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 3) k)) ∧
      ∃ h : D.kerSubalgebra,
        (h : MvPolynomial (Fin 3) k) = D (MvPolynomial.X 1) ∧ h ∈ D.plinthIdeal := by
  have hset0 : {j : Fin 3 | j < (0 : Fin 3)} = ∅ := by ext j; simp
  have hDX0_bot : D (MvPolynomial.X 0) ∈ (⊥ : Subalgebra k (MvPolynomial (Fin 3) k)) := by
    have h0 := (D.isTriangular_iff.mp htri) 0
    rwa [hset0, Set.image_empty, Algebra.adjoin_empty] at h0
  obtain ⟨c, hc_eq⟩ := Algebra.mem_bot.mp hDX0_bot
  have hc0 : c = 0 := by
    by_contra hc_ne
    refine hpl_ne ((D.plinthIdeal_eq_top_iff).mpr ⟨c⁻¹ • MvPolynomial.X 0, ?_⟩)
    rw [map_smul, ← hc_eq, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc_ne,
      one_smul]
  have hDX0 : D (MvPolynomial.X 0) = 0 := by rw [← hc_eq, hc0, map_zero]
  have hset1 : {j : Fin 3 | j < (1 : Fin 3)} = {(0 : Fin 3)} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.lt_def, Fin.ext_iff]; omega
  have hDX1_adj : D (MvPolynomial.X 1) ∈
      Algebra.adjoin k ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 3) k)) := by
    have h1 := (D.isTriangular_iff.mp htri) 1; rwa [hset1, Set.image_singleton] at h1
  have hDX1_ker : D (MvPolynomial.X 1) ∈ D.kerSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((D.mem_kerSubalgebra_iff _).mpr hDX0))
      hDX1_adj
  have hDX1_ne : D (MvPolynomial.X 1) ≠ 0 := by
    intro hDX1_zero
    have hu : IsUnit (D (MvPolynomial.X 2)) :=
      (MvPolynomial.isIrreducible_derivation_iff D).mp hirr (D (MvPolynomial.X 2)) fun i ↦ by
        fin_cases i
        · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, hDX0]; exact dvd_zero _
        · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, hDX1_zero]; exact dvd_zero _
        · exact dvd_rfl
    obtain ⟨r, hr_ne, hr_eq⟩ := exists_eq_C_of_isUnit_mvPolynomial hu
    refine hpl_ne ((D.plinthIdeal_eq_top_iff).mpr ⟨r⁻¹ • MvPolynomial.X 2, ?_⟩)
    rw [map_smul, hr_eq, ← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  exact ⟨hDX0, hDX1_ne, hDX1_adj, ⟨⟨D (MvPolynomial.X 1), hDX1_ker⟩, rfl,
    (D.mem_plinthIdeal_iff _).mpr ⟨MvPolynomial.X 1, rfl⟩⟩⟩

private theorem conj_exists_mem_plinthIdeal_adjoin
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤)
    (τ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (htri : (D.conjAlgEquiv τ.symm).IsTriangular) :
    ∃ (hp : τ (MvPolynomial.X 0) ∈ D.kerSubalgebra) (h : D.kerSubalgebra),
      h ≠ 0 ∧ h ∈ D.plinthIdeal ∧ (h : MvPolynomial (Fin 3) k) ∈
        Algebra.adjoin k ({(⟨τ (MvPolynomial.X 0), hp⟩ : D.kerSubalgebra).1} :
          Set (MvPolynomial (Fin 3) k)) := by
  let E := D.conjAlgEquiv τ.symm
  have hE_irr : E.IsIrreducible := (D.isIrreducible_conjAlgEquiv_iff τ.symm).mpr hirr
  have hE_pl : E.plinthIdeal ≠ ⊤ := fun htop ↦ by
    obtain ⟨s, hs⟩ := (E.plinthIdeal_eq_top_iff).mp htop
    refine hpl_ne ((D.plinthIdeal_eq_top_iff).mpr ⟨τ s, ?_⟩)
    have h1 := congr_arg τ hs
    rwa [conjAlgEquiv_apply, AlgEquiv.symm_symm, τ.apply_symm_apply, map_one] at h1
  obtain ⟨hEX0, hEX1_ne, hEX1_adj, ⟨hE, hhE_eq, _⟩⟩ :=
    htri.apply_X_zero_and_X_one_of_plinthIdeal_ne_top hE_irr hE_pl
  have hp_ker : τ (MvPolynomial.X 0) ∈ D.kerSubalgebra :=
    (D.mem_kerSubalgebra_iff _).mpr (τ.symm.injective (by simpa [E] using hEX0))
  have hh_eq : τ (E (MvPolynomial.X 1)) = D (τ (MvPolynomial.X 1)) := by simp [E]
  have hh_ker : D (τ (MvPolynomial.X 1)) ∈ D.kerSubalgebra := by
    rw [D.mem_kerSubalgebra_iff]; refine τ.symm.injective ?_
    have hkerE : E (E (MvPolynomial.X 1)) = 0 := hhE_eq ▸ (E.mem_kerSubalgebra_iff _).mp hE.2
    simpa [E, hh_eq] using hkerE
  refine ⟨hp_ker, ⟨D (τ (MvPolynomial.X 1)), hh_ker⟩, ?_,
    (D.mem_plinthIdeal_iff _).mpr ⟨τ (MvPolynomial.X 1), rfl⟩, ?_⟩
  · intro h0
    have hval : D (τ (MvPolynomial.X 1)) = 0 := congr_arg Subtype.val h0; rw [← hh_eq] at hval
    exact hEX1_ne (τ.injective (hval.trans (map_zero τ).symm))
  · change D (τ (MvPolynomial.X 1)) ∈ Algebra.adjoin k {τ.toAlgHom (MvPolynomial.X 0)}
    rw [← hh_eq, ← AlgHom.map_adjoin_singleton τ.toAlgHom (MvPolynomial.X 0)]
    exact Subalgebra.mem_map.mpr ⟨E (MvPolynomial.X 1), hEX1_adj, rfl⟩

/-- If an irreducible `k`-derivation `D` on `MvPolynomial (Fin 3) k` with `D.plinthIdeal ≠ ⊤` is
triangularizable, then `D.kerSubalgebra` contains a coordinate `p` together with a nonzero
element `h ∈ D.plinthIdeal` lying in `k[p]`. -/
theorem IsTriangularizable.exists_isCoordinate_and_mem_plinthIdeal_adjoin
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    ∃ (p : D.kerSubalgebra), (p : MvPolynomial (Fin 3) k).IsCoordinate ∧
      ∃ h : D.kerSubalgebra, h ≠ 0 ∧ h ∈ D.plinthIdeal ∧
        (h : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} := by
  obtain ⟨τ, hτ_tri⟩ := D.isTriangularizable_iff.mp htri
  obtain ⟨hp_ker, h, hh_ne, hh_pl, hh_adj⟩ :=
    conj_exists_mem_plinthIdeal_adjoin hirr hpl_ne τ hτ_tri
  exact ⟨⟨τ (MvPolynomial.X 0), hp_ker⟩, ⟨0, τ, rfl⟩, h, hh_ne, hh_pl, hh_adj⟩

/-- If an irreducible `k`-derivation `D` on `MvPolynomial (Fin 3) k` with `D.plinthIdeal ≠ ⊤` is
tamely triangularizable, then `D.kerSubalgebra` contains a tame coordinate `p` together with a
nonzero element `h ∈ D.plinthIdeal` lying in `k[p]`. -/
theorem IsTamelyTriangularizable.exists_isTameCoordinate_and_mem_plinthIdeal_adjoin
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htame : D.IsTamelyTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    ∃ (p : D.kerSubalgebra), (p : MvPolynomial (Fin 3) k).IsTameCoordinate ∧
      ∃ h : D.kerSubalgebra, h ≠ 0 ∧ h ∈ D.plinthIdeal ∧
        (h : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} := by
  obtain ⟨τ, hτ_tame, hτ_tri⟩ := D.isTamelyTriangularizable_iff.mp htame
  obtain ⟨hp_ker, h, hh_ne, hh_pl, hh_adj⟩ :=
    conj_exists_mem_plinthIdeal_adjoin hirr hpl_ne τ hτ_tri
  exact ⟨⟨τ (MvPolynomial.X 0), hp_ker⟩, ⟨0, τ, hτ_tame, rfl⟩, h, hh_ne, hh_pl, hh_adj⟩

private theorem exists_irreducible_poly_aeval_eq_of_plinthIdeal_le_span
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤)
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) :
    ∃ (p : D.kerSubalgebra) (P : Polynomial k),
      (p : MvPolynomial (Fin 3) k).IsCoordinate ∧ Irreducible P ∧
        Polynomial.aeval (p : MvPolynomial (Fin 3) k) P = (q : MvPolynomial (Fin 3) k) := by
  obtain ⟨p, hp_coord, h, hh_ne, hh_pl, hh_adj⟩ :=
    htri.exists_isCoordinate_and_mem_plinthIdeal_adjoin hirr hpl_ne
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hpl_le hh_pl)
  have hqc_ne : (q : MvPolynomial (Fin 3) k) * (c : MvPolynomial (Fin 3) k) ≠ 0 :=
    fun h0 ↦ hh_ne (Subtype.ext h0)
  have hq_adj : (q : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} :=
    ((MvPolynomial.mul_mem_adjoin_coordinate_iff hp_coord
      (left_ne_zero_of_mul hqc_ne) (right_ne_zero_of_mul hqc_ne)).mp hh_adj).1
  let x : Algebra.adjoin k ({(p : MvPolynomial (Fin 3) k)} : Set (MvPolynomial (Fin 3) k)) :=
    ⟨(q : MvPolynomial (Fin 3) k), hq_adj⟩
  let P : Polynomial k := (MvPolynomial.adjoinCoordinateAlgEquiv hp_coord).symm x
  have hP_irr : Irreducible P :=
    MvPolynomial.irreducible_adjoinCoordinateAlgEquiv_symm hp_coord hq_prime.irreducible
  have hP_eval :
      Polynomial.aeval (p : MvPolynomial (Fin 3) k) P = (q : MvPolynomial (Fin 3) k) := by
    rw [← MvPolynomial.adjoinCoordinateAlgEquiv_apply hp_coord P]
    exact congr_arg Subtype.val
      ((MvPolynomial.adjoinCoordinateAlgEquiv hp_coord).apply_symm_apply x)
  exact ⟨p, P, hp_coord, hP_irr, hP_eval⟩

/-- Let `D` be an irreducible triangularizable `k`-derivation on `MvPolynomial (Fin 3) k` with
`D.plinthIdeal ≠ ⊤`, and let `q : D.kerSubalgebra` be prime in `MvPolynomial (Fin 3) k` with
`D.plinthIdeal ≤ Ideal.span {q}`. If `q` vanishes at `x : Fin 3 → k`, then `q` is a coordinate. -/
theorem IsTriangularizable.isCoordinate_of_plinthIdeal_le_span_of_aeval_eq_zero
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤)
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) {x : Fin 3 → k}
    (hx : MvPolynomial.aeval x (q : MvPolynomial (Fin 3) k) = 0) :
    (q : MvPolynomial (Fin 3) k).IsCoordinate := by
  obtain ⟨p, P, hp_coord, hP_irr, hP_eval⟩ :=
    exists_irreducible_poly_aeval_eq_of_plinthIdeal_le_span htri hirr hpl_ne hq_prime hpl_le
  let r₀ : k := MvPolynomial.aeval x (p : MvPolynomial (Fin 3) k)
  have hroot : Polynomial.IsRoot P r₀ := by
    have hcomp := congr_arg (MvPolynomial.aeval x) hP_eval
    rw [← Polynomial.aeval_algHom_apply, hx] at hcomp; simpa [r₀] using hcomp
  obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hU_unit : IsUnit U :=
    (hP_irr.isUnit_or_isUnit hU).resolve_left (Polynomial.not_isUnit_X_sub_C r₀)
  obtain ⟨u, hu_unit, rfl⟩ := Polynomial.isUnit_iff.mp hU_unit
  have hq_lin : (q : MvPolynomial (Fin 3) k) =
      MvPolynomial.C u * (p : MvPolynomial (Fin 3) k) + MvPolynomial.C (-(u * r₀)) := by
    rw [← hP_eval, hU, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_neg, map_mul]
    ring
  rw [hq_lin]; exact MvPolynomial.isCoordinate_C_mul_add_C hp_coord hu_unit.ne_zero (-(u * r₀))

/-- **Singular-fiber non-triangularizability obstruction**: if `D` is an irreducible
`k`-derivation on `MvPolynomial (Fin 3) k` with `D.plinthIdeal ≠ ⊤` and `D.plinthIdeal ≤
Ideal.span {q}` for a polynomial `q : D.kerSubalgebra` prime in `MvPolynomial (Fin 3) k` having a
`k`-rational singular zero `x : Fin 3 → k`, then `D` is not triangularizable. -/
theorem not_isTriangularizable_of_plinthIdeal_le_span_of_aeval_pderiv_eq_zero
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤)
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) {x : Fin 3 → k}
    (hx : MvPolynomial.aeval x (q : MvPolynomial (Fin 3) k) = 0)
    (hsing : ∀ j : Fin 3,
      MvPolynomial.aeval x (MvPolynomial.pderiv j (q : MvPolynomial (Fin 3) k)) = 0) :
    ¬ D.IsTriangularizable :=
  fun htri ↦ MvPolynomial.not_isCoordinate_of_forall_aeval_pderiv_eq_zero x hsing
    (htri.isCoordinate_of_plinthIdeal_le_span_of_aeval_eq_zero hirr hpl_ne hq_prime hpl_le hx)

/-- Over an algebraically closed field `k`, if `D` is an irreducible triangularizable
`k`-derivation on `MvPolynomial (Fin 3) k` with `D.plinthIdeal ≠ ⊤`, then every `q :
D.kerSubalgebra` prime in `MvPolynomial (Fin 3) k` with `D.plinthIdeal ≤ Ideal.span {q}` is a
coordinate over `k`. -/
theorem IsTriangularizable.isCoordinate_of_plinthIdeal_le_span_of_isAlgClosed [IsAlgClosed k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤)
    {q : D.kerSubalgebra} (hq_prime : Prime (q : MvPolynomial (Fin 3) k))
    (hpl_le : D.plinthIdeal ≤ Ideal.span {q}) :
    (q : MvPolynomial (Fin 3) k).IsCoordinate := by
  obtain ⟨p, P, hp_coord, hP_irr, hP_eval⟩ :=
    exists_irreducible_poly_aeval_eq_of_plinthIdeal_le_span htri hirr hpl_ne hq_prime hpl_le
  have hdeg : P.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k hP_irr
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_irr.ne_zero
  have hP_lin := Polynomial.eq_X_add_C_of_degree_eq_one hdeg
  have hq_lin : (q : MvPolynomial (Fin 3) k) =
      MvPolynomial.C P.leadingCoeff * (p : MvPolynomial (Fin 3) k) +
        MvPolynomial.C (P.coeff 0) := by
    conv_lhs => rw [← hP_eval, hP_lin]
    simp [MvPolynomial.algebraMap_eq]
  rw [hq_lin]; exact MvPolynomial.isCoordinate_C_mul_add_C hp_coord hlead (P.coeff 0)

private theorem ne_zero_of_isIrreducible
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hirr : D.IsIrreducible) : D ≠ 0 := by
  rintro rfl; exact not_isUnit_zero (hirr 0 fun _ ↦ by simp)
end TriangularPlinthAndObstructions
section KurodaPlinthUnderDaigleKaliman
variable {k : Type u} [Field k] [CharZero k]
/-- Unconditional characteristic-zero corollary of `Derivation.isPrincipal_plinthIdeal`: every
nonzero locally nilpotent `k`-derivation `D` on `MvPolynomial (Fin 3) k` over a characteristic-zero
field `k` with `D.plinthIdeal ≠ ⊤` satisfies `D.plinthIdeal ≤ Ideal.span {q}` for some
`q : D.kerSubalgebra` prime in `MvPolynomial (Fin 3) k`. -/
@[megatheorem_corollary]
theorem exists_prime_plinthIdeal_le_span
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD_ne : D ≠ 0) (hD : D.IsLocallyNilpotent) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    ∃ q : D.kerSubalgebra, Prime (q : MvPolynomial (Fin 3) k) ∧ D.plinthIdeal ≤ Ideal.span {q} := by
  have hprin : D.plinthIdeal.IsPrincipal := isPrincipal_plinthIdeal hD
  let α : D.kerSubalgebra := Submodule.IsPrincipal.generator D.plinthIdeal
  have hα_span : Ideal.span {α} = D.plinthIdeal := Ideal.span_singleton_generator D.plinthIdeal
  have hα_ne : α ≠ 0 := fun h0 ↦ hD_ne ((D.plinthIdeal_eq_bot_iff hD).mp
    (by rw [← hα_span, h0, Ideal.span_singleton_eq_bot]))
  have hα_nu : ¬ IsUnit α := fun hu ↦ hpl_ne
    (by rw [← hα_span, Ideal.span_singleton_eq_top]; exact hu)
  let : UniqueFactorizationMonoid D.kerSubalgebra := D.uniqueFactorizationMonoid_kerSubalgebra hD
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hα_nu hα_ne
  have hq_prime_ker : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  refine ⟨q, (D.prime_kerSubalgebra_iff hD q).mp hq_prime_ker, ?_⟩
  rwa [← hα_span, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]

@[megatheorem_corollary]
private theorem exists_plinthIdeal_eq_span_aeval_of_coordinate
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (hD : D.IsLocallyNilpotent) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤)
    {p : D.kerSubalgebra} (hp_coord : (p : MvPolynomial (Fin 3) k).IsCoordinate)
    {h : D.kerSubalgebra} (hh_ne : h ≠ 0) (hh_pl : h ∈ D.plinthIdeal)
    (hh_adj : (h : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)}) :
    ∃ (P : Polynomial k)
      (hmem : Polynomial.aeval (p : MvPolynomial (Fin 3) k) P ∈ D.kerSubalgebra),
      P ≠ 0 ∧ 1 ≤ P.natDegree ∧
        D.plinthIdeal = Ideal.span {⟨Polynomial.aeval (p : MvPolynomial (Fin 3) k) P, hmem⟩} := by
  have hprin : D.plinthIdeal.IsPrincipal := isPrincipal_plinthIdeal hD
  let α : D.kerSubalgebra := Submodule.IsPrincipal.generator D.plinthIdeal
  have hα_span : D.plinthIdeal = Ideal.span {α} :=
    (Ideal.span_singleton_generator D.plinthIdeal).symm
  have hα_ne : α ≠ 0 := fun h0 ↦ ne_zero_of_isIrreducible hirr
    ((D.plinthIdeal_eq_bot_iff hD).mp (by rw [hα_span, h0, Ideal.span_singleton_eq_bot]))
  rw [hα_span, Ideal.mem_span_singleton] at hh_pl; obtain ⟨c, rfl⟩ := hh_pl
  have hαc_ne : (α : MvPolynomial (Fin 3) k) * (c : MvPolynomial (Fin 3) k) ≠ 0 :=
    fun h0 ↦ hh_ne (Subtype.ext h0)
  have hα_adj : (α : MvPolynomial (Fin 3) k) ∈ Algebra.adjoin k {(p : MvPolynomial (Fin 3) k)} :=
    ((MvPolynomial.mul_mem_adjoin_coordinate_iff hp_coord
      (left_ne_zero_of_mul hαc_ne) (right_ne_zero_of_mul hαc_ne)).mp hh_adj).1
  let P : Polynomial k :=
    (MvPolynomial.adjoinCoordinateAlgEquiv hp_coord).symm ⟨(α : MvPolynomial (Fin 3) k), hα_adj⟩
  have hP_eval :
      Polynomial.aeval (p : MvPolynomial (Fin 3) k) P = (α : MvPolynomial (Fin 3) k) := by
    rw [← MvPolynomial.adjoinCoordinateAlgEquiv_apply hp_coord P]
    exact congr_arg Subtype.val
      ((MvPolynomial.adjoinCoordinateAlgEquiv hp_coord).apply_symm_apply _)
  have hmem : Polynomial.aeval (p : MvPolynomial (Fin 3) k) P ∈ D.kerSubalgebra :=
    hP_eval.symm ▸ α.2
  have hP_ne : P ≠ 0 := fun h0 ↦ hα_ne (Subtype.ext (by rw [← hP_eval, h0, map_zero]; rfl))
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra hlt; have hP_C := Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)
    have hc0_ne : P.coeff 0 ≠ 0 := fun hc0 ↦ hP_ne (by rw [hP_C, hc0, map_zero])
    have hα_unitA : IsUnit (α : MvPolynomial (Fin 3) k) := by
      rw [← hP_eval, hP_C, Polynomial.aeval_C]
      exact (IsUnit.mk0 (P.coeff 0) hc0_ne).map (algebraMap k _)
    have hα_unit : IsUnit α := (D.isUnit_kerSubalgebra_iff hD α).mpr hα_unitA
    exact hpl_ne (by rw [hα_span, Ideal.span_singleton_eq_top]; exact hα_unit)
  refine ⟨P, hmem, hP_ne, hP_deg, ?_⟩
  rw [hα_span]
  exact congr_arg (fun z : D.kerSubalgebra ↦ Ideal.span {z}) (Subtype.ext hP_eval.symm)

/-- **Kuroda-type coordinate-polynomial plinth generator** (triangularizable case): by
`Derivation.isPrincipal_plinthIdeal`, for any irreducible triangularizable `k`-derivation `D` on
`MvPolynomial (Fin 3) k` over a characteristic-zero field `k` with `D.plinthIdeal ≠ ⊤`,
`D.plinthIdeal` is generated by `Polynomial.aeval p P` for a coordinate `p : D.kerSubalgebra` and
a nonzero polynomial `P : Polynomial k` with `1 ≤ P.natDegree`. -/
@[megatheorem_corollary]
theorem IsTriangularizable.exists_isCoordinate_plinthIdeal_eq_span_aeval
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    ∃ (p : D.kerSubalgebra) (P : Polynomial k)
      (hmem : Polynomial.aeval (p : MvPolynomial (Fin 3) k) P ∈ D.kerSubalgebra),
      (p : MvPolynomial (Fin 3) k).IsCoordinate ∧ P ≠ 0 ∧ 1 ≤ P.natDegree ∧
        D.plinthIdeal = Ideal.span {⟨Polynomial.aeval (p : MvPolynomial (Fin 3) k) P, hmem⟩} := by
  obtain ⟨p, hp_coord, h, hh_ne, hh_pl, hh_adj⟩ :=
    htri.exists_isCoordinate_and_mem_plinthIdeal_adjoin hirr hpl_ne
  obtain ⟨P, hmem, hP_ne, hP_deg, hspan⟩ :=
    exists_plinthIdeal_eq_span_aeval_of_coordinate htri.isLocallyNilpotent hirr hpl_ne hp_coord
      hh_ne hh_pl hh_adj
  exact ⟨p, P, hmem, hp_coord, hP_ne, hP_deg, hspan⟩

/-- **Kuroda-type tame-coordinate-polynomial plinth generator** (tamely triangularizable case): by
`Derivation.isPrincipal_plinthIdeal`, for any irreducible tamely triangularizable `k`-derivation
`D` on `MvPolynomial (Fin 3) k` over a characteristic-zero field `k` with `D.plinthIdeal ≠ ⊤`,
`D.plinthIdeal` is generated by `Polynomial.aeval p P` for a tame coordinate `p : D.kerSubalgebra`
and a nonzero polynomial `P : Polynomial k` with `1 ≤ P.natDegree`. -/
@[megatheorem_corollary]
theorem IsTamelyTriangularizable.exists_isTameCoordinate_plinthIdeal_eq_span_aeval
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htame : D.IsTamelyTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    ∃ (p : D.kerSubalgebra) (P : Polynomial k)
      (hmem : Polynomial.aeval (p : MvPolynomial (Fin 3) k) P ∈ D.kerSubalgebra),
      (p : MvPolynomial (Fin 3) k).IsTameCoordinate ∧ P ≠ 0 ∧ 1 ≤ P.natDegree ∧
        D.plinthIdeal = Ideal.span {⟨Polynomial.aeval (p : MvPolynomial (Fin 3) k) P, hmem⟩} := by
  obtain ⟨p, hp_tame, h, hh_ne, hh_pl, hh_adj⟩ :=
    htame.exists_isTameCoordinate_and_mem_plinthIdeal_adjoin hirr hpl_ne
  obtain ⟨P, hmem, hP_ne, hP_deg, hspan⟩ :=
    exists_plinthIdeal_eq_span_aeval_of_coordinate htame.isLocallyNilpotent hirr hpl_ne
      hp_tame.isCoordinate hh_ne hh_pl hh_adj
  exact ⟨p, P, hmem, hp_tame, hP_ne, hP_deg, hspan⟩

/-- By `Derivation.isPrincipal_plinthIdeal`, over an algebraically closed field `k` of
characteristic zero, every irreducible triangularizable `k`-derivation `D` on
`MvPolynomial (Fin 3) k` with `D.plinthIdeal ≠ ⊤` satisfies `D.plinthIdeal ≤ Ideal.span {q}` for
a polynomial coordinate `q : D.kerSubalgebra`. -/
@[megatheorem_corollary]
theorem IsTriangularizable.exists_isCoordinate_plinthIdeal_le_span_of_isAlgClosed [IsAlgClosed k]
    {D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)}
    (htri : D.IsTriangularizable) (hirr : D.IsIrreducible) (hpl_ne : D.plinthIdeal ≠ ⊤) :
    ∃ q : D.kerSubalgebra, (q : MvPolynomial (Fin 3) k).IsCoordinate ∧
      D.plinthIdeal ≤ Ideal.span {q} := by
  obtain ⟨q, hq_prime, hpl_le⟩ :=
    exists_prime_plinthIdeal_le_span (ne_zero_of_isIrreducible hirr)
      htri.isLocallyNilpotent hpl_ne
  exact ⟨q, htri.isCoordinate_of_plinthIdeal_le_span_of_isAlgClosed hirr hpl_ne hq_prime hpl_le,
    hpl_le⟩
end KurodaPlinthUnderDaigleKaliman
end Derivation
/-! ### 4. Non-degenerate `[Nontrivial]` witnesses and sharpness counterexamples -/
namespace Algebra
/-- Non-degenerate `[Nontrivial]` positive witness for `Algebra.HasAffinePlaneFibers`:
`MvPolynomial (Fin 2) ℤ` over `ℤ`. -/
theorem exists_nontrivial_hasAffinePlaneFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), HasAffinePlaneFibers R B :=
  ⟨ℤ, MvPolynomial (Fin 2) ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hasAffinePlaneFibers_mvPolynomial_fin_two ℤ⟩

/-- Non-degenerate `[Nontrivial]` negative witness for `Algebra.HasAffinePlaneFibers`:
`MvPolynomial (Fin 1) ℤ` over `ℤ`. -/
theorem exists_nontrivial_not_hasAffinePlaneFibers :
    ∃ (R B : Type) (_ : CommRing R) (_ : Nontrivial R) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra R B), ¬ HasAffinePlaneFibers R B :=
  ⟨ℤ, MvPolynomial (Fin 1) ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_hasAffinePlaneFibers_mvPolynomial_fin_one ℤ⟩

/-- Active non-degenerate witness for `Algebra.SathayeAffinePlaneFibrationProperty`:
`MvPolynomial (Fin 2) (Polynomial ℚ)` over `Polynomial ℚ` is finitely generated and flat and
satisfies both the hypothesis and the conclusion. -/
theorem exists_nontrivial_sathayeAffinePlaneFibration_witness :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (B : Type) (_ : CommRing B) (_ : Nontrivial B)
      (_ : Algebra (Polynomial k) B) (_ : Algebra.FiniteType (Polynomial k) B)
      (_ : Module.Flat (Polynomial k) B),
      HasAffinePlaneFibers (Polynomial k) B ∧
        Nonempty (B ≃ₐ[Polynomial k] MvPolynomial (Fin 2) (Polynomial k)) :=
  ⟨ℚ, inferInstance, inferInstance, MvPolynomial (Fin 2) (Polynomial ℚ), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hasAffinePlaneFibers_mvPolynomial_fin_two (Polynomial ℚ), ⟨AlgEquiv.refl⟩⟩
end Algebra
namespace MvPolynomial
/-- Active non-degenerate witness for `MvPolynomial.ThreefoldAbhyankarMohSuzukiProperty`: `X 0 :
MvPolynomial (Fin 3) ℚ` is nonzero, has quotient isomorphic to `MvPolynomial (Fin 2) ℚ`, and is a
polynomial coordinate over `ℚ`. -/
theorem exists_nontrivial_threefoldAbhyankarMohSuzuki_witness :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (f : MvPolynomial (Fin 3) k),
      f ≠ 0 ∧ Nonempty ((MvPolynomial (Fin 3) k ⧸ Ideal.span {f}) ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
        f.IsCoordinate :=
  ⟨ℚ, inferInstance, inferInstance, X 0, X_ne_zero 0,
    (isCoordinate_X 0).nonempty_quotient_algEquiv, isCoordinate_X 0⟩
end MvPolynomial
namespace Derivation
/-- Active non-degenerate witness for `Derivation.isPrincipal_plinthIdeal` and nontrivial principal
plinth ideals: on `MvPolynomial (Fin 3) ℚ`, `X 1 • pderiv 0` is nonzero, locally nilpotent, and
has principal plinth ideal `≠ ⊥` and `≠ ⊤` generated by `X 1`. -/
theorem exists_nontrivial_daigleKalimanPlinthPrincipality_witness :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k)
      (D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k))
      (α : D.kerSubalgebra),
      D ≠ 0 ∧ D.IsLocallyNilpotent ∧ α ≠ 0 ∧ D.plinthIdeal ≠ ⊤ ∧
        D.plinthIdeal = Ideal.span {α} ∧ D.plinthIdeal.IsPrincipal := by
  let D : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 0
  have hX1_p0 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ∈
      (MvPolynomial.pderiv (0 : Fin 3) :
        Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)).kerSubalgebra := by
    rw [mem_kerSubalgebra_iff, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  have hD_lnp : D.IsLocallyNilpotent :=
    (smul_isLocallyNilpotent_iff _ (MvPolynomial.X_ne_zero 1)).mpr
      ⟨hX1_p0, isLocallyNilpotent_pderiv ℚ 0⟩
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0); simp [D, MvPolynomial.X_ne_zero] at h1
  have hX1_ker : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ∈ D.kerSubalgebra := by
    rw [mem_kerSubalgebra_iff]; simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  let α : D.kerSubalgebra := ⟨MvPolynomial.X 1, hX1_ker⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero 1 (congr_arg Subtype.val h0)
  have hspan : D.plinthIdeal = Ideal.span {α} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨g, hg⟩ := (D.mem_plinthIdeal_iff x).mp hx
      rw [Ideal.mem_span_singleton, D.dvd_kerSubalgebra_iff hD_lnp α x]
      exact ⟨MvPolynomial.pderiv 0 g, hg.symm⟩
    · rw [Ideal.span_singleton_le_iff_mem, D.mem_plinthIdeal_iff]
      exact ⟨MvPolynomial.X 0, by simp [D, α]⟩
  have hpl_ne_top : D.plinthIdeal ≠ ⊤ := fun htop ↦ by
    rw [hspan, Ideal.span_singleton_eq_top, D.isUnit_kerSubalgebra_iff hD_lnp] at htop
    have hu0 := htop.map (MvPolynomial.aeval (0 : Fin 3 → ℚ)).toRingHom; simp [α] at hu0
  exact ⟨ℚ, inferInstance, inferInstance, D, α, hD_ne, hD_lnp, hα_ne, hpl_ne_top, hspan,
    ⟨α, hspan⟩⟩

/-- Base case (under standard Lean axioms) for `Derivation.isPrincipal_plinthIdeal`: over every
commutative ring `R`,
the coordinate derivation `MvPolynomial.pderiv (0 : Fin 3)` has principal plinth ideal
`⊤ = Ideal.span {1}`. -/
theorem isPrincipal_plinthIdeal_pderiv_zero (R : Type*) [CommRing R] :
    (MvPolynomial.pderiv (0 : Fin 3) :
      Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R)).plinthIdeal.IsPrincipal := by
  refine ⟨1, ?_⟩
  change _ = Ideal.span {1}
  rw [Ideal.span_singleton_one]
  exact ((MvPolynomial.pderiv (0 : Fin 3) :
    Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R)).plinthIdeal_eq_top_iff).mpr
    ⟨MvPolynomial.X 0, MvPolynomial.pderiv_X_self 0⟩

private theorem isUnit_of_dvd_X_pow_of_ne {n : ℕ} {k : Type*} [Field k]
    {i j : Fin n} (hij : i ≠ j) {m : ℕ} {a : MvPolynomial (Fin n) k}
    (hi : a ∣ MvPolynomial.X i ^ m) (hj : a ∣ MvPolynomial.X j ^ m) :
    IsUnit a := by
  by_contra hnu
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero m (MvPolynomial.X_ne_zero i) (zero_dvd_iff.mp hi)
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu ha_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_Xi : q ∣ MvPolynomial.X i := hq_prime.dvd_of_dvd_pow (hq_dvd.trans hi)
  have hq_Xj : q ∣ MvPolynomial.X j := hq_prime.dvd_of_dvd_pow (hq_dvd.trans hj)
  obtain ⟨u, hu⟩ := hq_Xi
  have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ MvPolynomial.X_ne_zero i)
  have hdeg : q.totalDegree + u.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hq_irr.ne_zero hu_ne, ← hu,
      MvPolynomial.totalDegree_X]
  have hq_deg_ne : q.totalDegree ≠ 0 := by
    intro h0
    have hq_C := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hcoeff_ne : q.coeff 0 ≠ 0 := fun hc0 ↦ hq_irr.ne_zero (by rw [hq_C, hc0, map_zero])
    exact hq_irr.not_isUnit (by rw [hq_C]; exact (IsUnit.mk0 _ hcoeff_ne).map MvPolynomial.C)
  have hu_deg : u.totalDegree = 0 := by omega
  have hu_C := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg
  have hu_coeff_ne : u.coeff 0 ≠ 0 := fun hc0 ↦ hu_ne (by rw [hu_C, hc0, map_zero])
  have hu_unit : IsUnit u := by
    rw [hu_C]; exact (IsUnit.mk0 _ hu_coeff_ne).map MvPolynomial.C
  obtain ⟨u', hu'⟩ := hu_unit.exists_right_inv; obtain ⟨v, hv⟩ := hq_Xj
  have hXi_dvd_Xj : (MvPolynomial.X i : MvPolynomial (Fin n) k) ∣ MvPolynomial.X j :=
    ⟨u' * v, by rw [hu, mul_assoc, ← mul_assoc u, hu', one_mul, hv]⟩
  obtain ⟨w, hw⟩ := hXi_dvd_Xj
  have heval := congr_arg (MvPolynomial.aeval (fun t : Fin n ↦ if t = j then (1 : k) else 0)) hw
  simp [hij] at heval

private theorem not_isPrincipal_plinthIdeal_of_mem_X_pow {n : ℕ} {k : Type*} [Field k]
    {D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)}
    {i j : Fin n} (hij : i ≠ j) {m : ℕ}
    (hi_ker : (MvPolynomial.X i ^ m : MvPolynomial (Fin n) k) ∈ D.kerSubalgebra)
    (hj_ker : (MvPolynomial.X j ^ m : MvPolynomial (Fin n) k) ∈ D.kerSubalgebra)
    (hi_pl : (⟨MvPolynomial.X i ^ m, hi_ker⟩ : D.kerSubalgebra) ∈ D.plinthIdeal)
    (hj_pl : (⟨MvPolynomial.X j ^ m, hj_ker⟩ : D.kerSubalgebra) ∈ D.plinthIdeal)
    (h0 : ∀ f : MvPolynomial (Fin n) k, MvPolynomial.aeval (0 : Fin n → k) (D f) = 0) :
    ¬ D.plinthIdeal.IsPrincipal := by
  rintro ⟨α, hα⟩; change D.plinthIdeal = Ideal.span {α} at hα
  obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp (hα ▸ hi_pl)
  obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_singleton.mp (hα ▸ hj_pl)
  have hα_unit : IsUnit (α : MvPolynomial (Fin n) k) :=
    isUnit_of_dvd_X_pow_of_ne hij
      ⟨(c₁ : MvPolynomial (Fin n) k), congr_arg Subtype.val hc₁⟩
      ⟨(c₂ : MvPolynomial (Fin n) k), congr_arg Subtype.val hc₂⟩
  obtain ⟨r, hr_ne, hr_eq⟩ := exists_eq_C_of_isUnit_mvPolynomial hα_unit
  obtain ⟨f, hf⟩ := (D.mem_plinthIdeal_iff α).mp (hα ▸ Ideal.subset_span rfl)
  have heval := congr_arg (MvPolynomial.aeval (0 : Fin n → k)) (hf.trans hr_eq)
  rw [h0 f, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] at heval
  exact hr_ne heval.symm

/-- **Characteristic-`p` sharpness counterexample for `Derivation.isPrincipal_plinthIdeal`**: over
every field `k` of prime characteristic `p`, the `k`-derivation
`(X 1 ^ p) • pderiv 0 + (X 2 ^ p) • pderiv 1` on `MvPolynomial (Fin 3) k` is nonzero and locally
nilpotent, yet its plinth ideal is not principal (showing `[CharZero k]` cannot be dropped). -/
theorem not_isPrincipal_plinthIdeal_charP (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] :
    let D : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k) :=
      ((MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ p) • MvPolynomial.pderiv 0 +
        ((MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ^ p) • MvPolynomial.pderiv 1
    D ≠ 0 ∧ D.IsLocallyNilpotent ∧ ¬ D.plinthIdeal.IsPrincipal := by
  intro D
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hD_X0 : D (MvPolynomial.X 0) = MvPolynomial.X 1 ^ p := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  have hD_X1 : D (MvPolynomial.X 1) = MvPolynomial.X 2 ^ p := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
  have hD_X2 : D (MvPolynomial.X 2) = 0 := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hD_pow : ∀ f : MvPolynomial (Fin 3) k, D (f ^ p) = 0 := fun f ↦ by
    rw [D.leibniz_pow f p, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]
  refine ⟨fun h0 ↦ ?_, ?_, not_isPrincipal_plinthIdeal_of_mem_X_pow (by decide : (1 : Fin 3) ≠ 2)
    ((D.mem_kerSubalgebra_iff _).mpr (hD_pow _)) ((D.mem_kerSubalgebra_iff _).mpr (hD_pow _))
    ((D.mem_plinthIdeal_iff _).mpr ⟨MvPolynomial.X 0, hD_X0⟩)
    ((D.mem_plinthIdeal_iff _).mpr ⟨MvPolynomial.X 1, hD_X1⟩)
    (fun f ↦ by simp [D, zero_pow hp_ne])⟩
  · have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0); rw [hD_X0, zero_apply] at h1
    exact pow_ne_zero p (MvPolynomial.X_ne_zero 1) h1
  · rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]; intro i; fin_cases i
    · exact ⟨2, by simp [Function.iterate_succ_apply', hD_X0, hD_pow]⟩
    · exact ⟨2, by simp [Function.iterate_succ_apply', hD_X1, hD_pow]⟩
    · exact ⟨1, by simpa using hD_X2⟩

/-- **Dimension-four sharpness counterexample for `Derivation.isPrincipal_plinthIdeal`**: over every
field `k` (in particular over any characteristic-zero field such as `ℚ`), the `k`-derivation
`X 2 • pderiv 0 + X 3 • pderiv 1` on `MvPolynomial (Fin 4) k` is nonzero and locally nilpotent,
yet its plinth ideal is not principal (showing dimension `3` cannot be relaxed to `4`). -/
theorem not_isPrincipal_plinthIdeal_fin_four (k : Type*) [Field k] :
    let D : Derivation k (MvPolynomial (Fin 4) k) (MvPolynomial (Fin 4) k) :=
      (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) • MvPolynomial.pderiv 0 +
        (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) • MvPolynomial.pderiv 1
    D ≠ 0 ∧ D.IsLocallyNilpotent ∧ ¬ D.plinthIdeal.IsPrincipal := by
  intro D
  have hD_X0 : D (MvPolynomial.X 0) = MvPolynomial.X 2 := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1)]
  have hD_X1 : D (MvPolynomial.X 1) = MvPolynomial.X 3 := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0)]
  have hD_X2 : D (MvPolynomial.X 2) = 0 := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1)]
  have hD_X3 : D (MvPolynomial.X 3) = 0 := by
    simp [D, MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1)]
  refine ⟨fun h0 ↦ ?_, ?_, not_isPrincipal_plinthIdeal_of_mem_X_pow (by decide : (2 : Fin 4) ≠ 3)
    (m := 1) ((D.mem_kerSubalgebra_iff _).mpr (by simpa using hD_X2))
    ((D.mem_kerSubalgebra_iff _).mpr (by simpa using hD_X3))
    ((D.mem_plinthIdeal_iff _).mpr ⟨MvPolynomial.X 0, by simpa using hD_X0⟩)
    ((D.mem_plinthIdeal_iff _).mpr ⟨MvPolynomial.X 1, by simpa using hD_X1⟩)
    (fun f ↦ by simp [D])⟩
  · have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0); rw [hD_X0, zero_apply] at h1
    exact MvPolynomial.X_ne_zero 2 h1
  · rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]; intro i; fin_cases i
    · exact ⟨2, by simp [Function.iterate_succ_apply', hD_X0, hD_X2]⟩
    · exact ⟨2, by simp [Function.iterate_succ_apply', hD_X1, hD_X3]⟩
    · exact ⟨1, by simpa using hD_X2⟩
    · exact ⟨1, by simpa using hD_X3⟩
end Derivation
