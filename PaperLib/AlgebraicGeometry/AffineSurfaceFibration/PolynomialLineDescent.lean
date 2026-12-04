module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.CuspidalCone
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.ClassGroup
import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# Separable $\mathbb{A}^1$-Form Descent, Dutta's Theorem, and Coprime-Linear Curve Quotients

Galois descent for separable $\mathbb{A}^1$-forms over perfect fields and `Polynomial F` (Dutta's
Theorem), planar coordinate descent, explicit localization models for coprime-linear planar curve
quotients, and arbitrary-characteristic non-smoothness of the cuspidal cubic.

## Main declarations

- `Algebra.nonempty_algEquiv_polynomial_of_algebraicClosure_perfectField`,
  `Algebra.nonempty_algEquiv_polynomial_polynomial_of_algebraicClosure`
- `MvPolynomial.isCoordinate_fin_two_iff_isPolynomialAlgebra_adjoin`,
  `MvPolynomial.isPolynomialAlgebra_adjoin_of_algebraicClosure_perfectField`,
  `MvPolynomial.isCoordinate_of_isCoordinate_map_algebraicClosure_perfectField`
- `MvPolynomial.coprimeLinearQuotientAlgEquiv`,
  `MvPolynomial.IsCoprimeLinearizable.smooth_quotient`,
  `MvPolynomial.IsCoprimeLinearizable.isPrincipalIdealRing_quotient`,
  `MvPolynomial.IsCoprimeLinearizable.isDomain_quotient`,
  `MvPolynomial.IsCoprimeLinearizable.isDedekindDomain_quotient`,
  `MvPolynomial.IsCoprimeLinearizable.subsingleton_classGroup_quotient`,
  `MvPolynomial.IsCoprimeLinearizable.isPolynomialAlgebra_one_quotient_of_units_surjective`
- `MvPolynomial.jacobian_cuspidalCubic_ne_top`,
  `MvPolynomial.not_formallySmooth_quotient_cuspidalCubic`,
  `MvPolynomial.not_smooth_quotient_cuspidalCubic`
- `MvPolynomial.exists_coprimeLinear_quotient_witness_rat`,
  `MvPolynomial.exists_coprimeLinear_quotient_witness_zmod_two`,
  `MvPolynomial.exists_coordinate_descent_witness_zmod_two`,
  `MvPolynomial.exists_cuspidalCubic_not_smooth_witness_zmod_two`
-/

public section

open scoped TensorProduct

/-! ### Part 1: Separable $\mathbb{A}^1$-form descent over perfect fields and `Polynomial F` -/

namespace Algebra

section DescentHelpers

open Polynomial (C X)

private theorem eq_C_mul_X_add_C {D : Type*} [CommRing D] {p : Polynomial D}
    (hp : p.natDegree = 1) : p = C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n; match n with
  | 0 | 1 => simp
  | n + 2 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp

private theorem natDegree_and_isUnit_coeff_one {D : Type*} [CommRing D] [IsDomain D]
    (g : Polynomial D ≃ₐ[D] Polynomial D) : (g X).natDegree = 1 ∧ IsUnit ((g X).coeff 1) := by
  let p := g X; let q := g.symm X
  have hcomp : q.comp p = X := show Polynomial.aeval p q = X from
    (AlgHom.congr_fun (Polynomial.algHom_ext (by simp [p]) : g.toAlgHom = _).symm q).trans
      (g.apply_symm_apply X)
  have hdeg : q.natDegree * p.natDegree = 1 := by
    rw [← Polynomial.natDegree_comp, hcomp, Polynomial.natDegree_X]
  have hp1 := Nat.eq_one_of_mul_eq_one_left hdeg
  have h1 := congr_arg (fun r : Polynomial D ↦ r.coeff 1) hcomp
  rw [eq_C_mul_X_add_C (Nat.eq_one_of_mul_eq_one_right hdeg), Polynomial.add_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_comp,
    eq_C_mul_X_add_C hp1] at h1
  exact ⟨hp1, IsUnit.of_mul_eq_one_right _
    (by simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul] using h1)⟩

private theorem exists_finset_fixing_tensor {F K A : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing A] [Algebra F A] (t : K ⊗[F] A) :
    ∃ S : Finset K, ∀ σ : K ≃ₐ[F] K, (∀ c ∈ S, σ c = c) →
      TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) t = t := by
  classical
  induction t using _root_.TensorProduct.inductionOn with
  | tmul c _ => exact ⟨{c}, fun σ hσ ↦ by simp [hσ c (Finset.mem_singleton_self c)]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨S₁, h₁⟩ := ih₁; obtain ⟨S₂, h₂⟩ := ih₂
    exact ⟨S₁ ∪ S₂, fun σ hσ ↦ by
      rw [map_add, h₁ σ fun c hc ↦ hσ c (Finset.mem_union_left _ hc),
        h₂ σ fun c hc ↦ hσ c (Finset.mem_union_right _ hc)]⟩

private theorem isLocallyConstant_of_finset_fixed {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] {α : Type*} (f : (K ≃ₐ[F] K) → α) (S : Finset K)
    (hf : ∀ σ τ : K ≃ₐ[F] K, (∀ c ∈ S, (σ⁻¹ * τ) c = c) → f τ = f σ) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro σ
  have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral
  have hopen : IsOpen (⋂ c ∈ S, (fun τ : K ≃ₐ[F] K ↦ σ⁻¹ * τ) ⁻¹'
      (MulAction.stabilizer (K ≃ₐ[F] K) c : Set (K ≃ₐ[F] K))) := isOpen_biInter_finset fun c _ ↦
    (stabilizer_isOpen_of_isIntegral (K := F) (L := K) c).preimage
      (continuous_const.mul continuous_id)
  filter_upwards [hopen.mem_nhds (by
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      inv_mul_cancel]; exact fun _ _ ↦ rfl)] with τ hτ
  exact hf σ τ fun c hc ↦ by
    simpa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] using Set.mem_iInter₂.mp hτ c hc

private theorem exists_one_tmul_eq_of_fixed {F K A : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] [CommRing A] [Algebra F A] (t : K ⊗[F] A)
    (ht : ∀ σ : K ≃ₐ[F] K, TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) t = t) :
    ∃ z : A, (1 : K) ⊗ₜ[F] z = t := by
  classical
  let b := Module.Basis.ofVectorSpace F A; let bK := b.baseChange K
  have hrepr : ∀ (σ : K ≃ₐ[F] K) (u : K ⊗[F] A) (i),
      bK.repr (TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) u) i = σ (bK.repr u i) := by
    intro σ u i; induction u using _root_.TensorProduct.inductionOn with
    | tmul c a =>
      rw [show TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) (c ⊗ₜ[F] a) = (σ c) ⊗ₜ[F] a by
        simp]; dsimp only [bK]
      simp only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgEquiv.commutes]
    | add _ _ ih₁ ih₂ =>
      rw [map_add, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, map_add, ih₁, ih₂]
  choose r hr using fun i ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F)
    (bK.repr t i)).2 fun σ ↦ by rw [← hrepr σ t i, ht σ]
  refine ⟨∑ i ∈ (bK.repr t).support, r i • b i, bK.repr.injective ?_⟩; ext i
  have h1z : (1 : K) ⊗ₜ[F] (∑ j ∈ (bK.repr t).support, r j • b j) =
      ∑ j ∈ (bK.repr t).support, algebraMap F K (r j) • bK j := by
    simp only [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [bK]; rw [Module.Basis.baseChange_apply,
      algebraMap_smul]
  rw [h1z, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · exact hr i
  · exact (Finsupp.notMem_support_iff.mp hi).symm

private theorem bijective_of_baseChange_comp {F K M A B : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing M] [Algebra F M] [CommRing A] [Algebra F A] [CommRing B] [Algebra K B]
    (f : M →ₐ[F] A) (φ : (K ⊗[F] A) ≃ₐ[K] B) (eDom : B ≃ₐ[K] (K ⊗[F] M)) (eW : B ≃ₐ[K] B)
    (hcomp : (φ.toAlgHom.comp (TensorProduct.map (AlgHom.id K K) f)).comp eDom.toAlgHom =
      eW.toAlgHom) : Function.Bijective f := by
  let baseF := TensorProduct.map (AlgHom.id K K) f
  have hbij : Function.Bijective baseF := (Function.Bijective.of_comp_iff _ eDom.bijective).mp <|
    (φ.bijective.of_comp_iff' _).mp <| by
      rw [show (φ ∘ baseF ∘ eDom) = eW from funext fun p ↦ AlgHom.congr_fun hcomp p]
      exact eW.bijective
  have heq : (LinearMap.lTensor K f.toLinearMap : (K ⊗[F] M) → (K ⊗[F] A)) = baseF :=
    funext fun t ↦ by induction t using _root_.TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := F) (M := K)
    (f := f.toLinearMap)).mp (heq ▸ hbij)

private theorem tensor_congr_commutes {F K A B : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing A] [Algebra F A] [CommRing B] [Algebra K B] (φ : (K ⊗[F] A) ≃ₐ[K] B)
    (σ : K ≃ₐ[F] K) (c : K) :
    φ (TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) (φ.symm (algebraMap K B c))) =
      algebraMap K B (σ c) := by
  rw [show φ.symm (algebraMap K B c) = c ⊗ₜ[F] (1 : A) from φ.symm.commutes c,
    show TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) (c ⊗ₜ[F] (1 : A)) =
      (σ c) ⊗ₜ[F] (1 : A) by simp]
  exact φ.commutes (σ c)

private noncomputable def linearPolyEquiv {R : Type*} [CommRing R] (u : Rˣ) (v : R) :
    Polynomial R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (C ((u⁻¹ : Rˣ) : R) * X - C v)) (Polynomial.aeval (C (u : R) * (X + C v)))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        map_mul, map_add, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      rw [sub_add_cancel, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul])
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        map_sub, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, add_sub_cancel_right])

private noncomputable def polyPolyEquivMv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
  (MvPolynomial.finZeroPolynomialEquiv R 1).trans
    ((MvPolynomial.uniqueAlgEquiv (Polynomial R) (Fin 1)).restrictScalars R)

private noncomputable def tensorPolyPolyEquiv (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (K ⊗[F] Polynomial (Polynomial F)) ≃ₐ[K] Polynomial (Polynomial K) :=
  (TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) (polyPolyEquivMv F).symm).trans
    ((MvPolynomial.algebraTensorAlgEquiv F K).trans (polyPolyEquivMv K))

private theorem polyPolyEquivMv_X_one {R : Type*} [CommSemiring R] :
    polyPolyEquivMv R (MvPolynomial.X 1) = X := by
  rw [polyPolyEquivMv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finZeroPolynomialEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv]

private theorem tensorPolyPolyEquiv_symm_eq {F K : Type*} [Field F] [Field K] [Algebra F K] :
    (tensorPolyPolyEquiv F K).symm (C X) = (1 : K) ⊗ₜ[F] C X ∧
      (tensorPolyPolyEquiv F K).symm X = (1 : K) ⊗ₜ[F] X := by
  refine ⟨(tensorPolyPolyEquiv F K).injective ?_, (tensorPolyPolyEquiv F K).injective ?_⟩
  · rw [AlgEquiv.apply_symm_apply]; symm
    have h1 : (polyPolyEquivMv F).symm (C X) = MvPolynomial.X 0 :=
      (polyPolyEquivMv F).injective (by simp [polyPolyEquivMv])
    change polyPolyEquivMv K (MvPolynomial.algebraTensorAlgEquiv F K
      ((1 : K) ⊗ₜ[F] (polyPolyEquivMv F).symm (C X))) = C X
    rw [h1, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
    simp [polyPolyEquivMv]
  · rw [AlgEquiv.apply_symm_apply]; symm
    have h1 : (polyPolyEquivMv F).symm X = MvPolynomial.X 1 :=
      (polyPolyEquivMv F).injective (by rw [AlgEquiv.apply_symm_apply, polyPolyEquivMv_X_one])
    change polyPolyEquivMv K (MvPolynomial.algebraTensorAlgEquiv F K
      ((1 : K) ⊗ₜ[F] (polyPolyEquivMv F).symm X)) = X
    rw [h1, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X,
      polyPolyEquivMv_X_one]

/-- Unified Galois descent engine producing a descended affine-linear generator `w : A` for
`Polynomial BK` over any integral domain `BK` over `K = AlgebraicClosure F` whose units all come
from `Kˣ` and whose locally constant 1-cocycles are trivial. -/
private theorem exists_descended_linear_generator {F BK A : Type*} [Field F] [PerfectField F]
    [CommRing BK] [IsDomain BK] [Algebra (AlgebraicClosure F) BK] [Algebra F BK]
    [IsScalarTower F (AlgebraicClosure F) BK] [CommRing A] [Algebra F A]
    (φ : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F] Polynomial BK)
    (act : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (BK ≃ₐ[F] BK))
    (hψ_C : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (q : BK),
      φ (TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) (φ.symm (C q))) = C (act σ q))
    (hact_K : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (c : AlgebraicClosure F),
      act σ (algebraMap (AlgebraicClosure F) BK c) = algebraMap (AlgebraicClosure F) BK (σ c))
    (hunit : ∀ r : BK, IsUnit r → ∃ c : (AlgebraicClosure F)ˣ,
      r = algebraMap (AlgebraicClosure F) BK c)
    (hH1 : ∀ d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → BK, IsLocallyConstant d →
      (∀ σ τ, d (σ * τ) = act σ (d τ) + d σ) → ∃ v : BK, ∀ σ, act σ v - v = d σ) :
    ∃ (w : A) (u : (AlgebraicClosure F)ˣ) (v : BK), φ ((1 : AlgebraicClosure F) ⊗ₜ[F] w) =
      C (algebraMap (AlgebraicClosure F) BK ((u⁻¹ : (AlgebraicClosure F)ˣ) :
        AlgebraicClosure F)) * X - C v := by
  let K := AlgebraicClosure F; let ι := algebraMap K BK
  have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral; have : IsGalois F K := {}
  let σA (σ : K ≃ₐ[F] K) := TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A)
  let ψ (σ : K ≃ₐ[F] K) := (φ.restrictScalars F).symm.trans ((σA σ).trans (φ.restrictScalars F))
  have hψ_mul : ∀ (σ τ : K ≃ₐ[F] K) (p : Polynomial BK), ψ (σ * τ) p = ψ σ (ψ τ p) := by
    have hcm : ∀ (σ τ : K ≃ₐ[F] K) (t : K ⊗[F] A), σA (σ * τ) t = σA σ (σA τ t) := fun σ τ t ↦ by
      induction t using _root_.TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    exact fun σ τ p ↦ by
      change φ (σA (σ * τ) (φ.symm p)) = φ (σA σ (φ.symm (φ (σA τ (φ.symm p)))))
      rw [hcm, φ.symm_apply_apply]
  have hψC : ∀ (σ : K ≃ₐ[F] K) (q : BK), ψ σ (C q) = C (act σ q) := hψ_C
  have hdu : ∀ σ : K ≃ₐ[F] K, (ψ σ X).natDegree = 1 ∧ IsUnit ((ψ σ X).coeff 1) := fun σ ↦ by
    let mσ : Polynomial BK ≃ₐ[F] Polynomial BK := Polynomial.mapAlgEquiv (act σ)
    let g : Polynomial BK ≃ₐ[BK] Polynomial BK :=
      { (mσ.symm.trans (ψ σ)).toRingEquiv with
        commutes' := fun q ↦ by
          change ψ σ (mσ.symm (C q)) = C q
          rw [show mσ.symm (C q) = C ((act σ).symm q) from mσ.injective (by simp [mσ]),
            hψC, (act σ).apply_symm_apply] }
    rw [show ψ σ X = g X by
      change ψ σ X = ψ σ (mσ.symm X); rw [show mσ.symm X = X from mσ.injective (by simp [mσ])]]
    exact natDegree_and_isUnit_coeff_one g
  choose a ha using fun σ ↦ hunit _ (hdu σ).2
  let b : (K ≃ₐ[F] K) → BK := fun σ ↦ (ψ σ X).coeff 0
  have hψ_X : ∀ σ : K ≃ₐ[F] K, ψ σ X = C (ι (a σ : K)) * X + C (b σ) := fun σ ↦ by
    conv_lhs => rw [eq_C_mul_X_add_C (hdu σ).1, ha σ]
  obtain ⟨S₀, hS₀⟩ := exists_finset_fixing_tensor (φ.symm X)
  have hψ_eq : ∀ σ τ : K ≃ₐ[F] K, (∀ c ∈ S₀, (σ⁻¹ * τ) c = c) → ψ τ X = ψ σ X := fun σ τ hfix ↦ by
    have h1 : ψ (σ⁻¹ * τ) X = X := by
      change φ (σA (σ⁻¹ * τ) (φ.symm X)) = X; rw [hS₀ (σ⁻¹ * τ) hfix, φ.apply_symm_apply]
    conv_lhs => rw [show τ = σ * (σ⁻¹ * τ) by simp, hψ_mul, h1]
  have ha_lc : IsLocallyConstant a := isLocallyConstant_of_finset_fixed a S₀ fun σ τ hfix ↦
    Units.ext <| ι.injective <| by rw [← ha τ, ← ha σ, hψ_eq σ τ hfix]
  have ha_coc : groupCohomology.IsMulCocycle₁ a := fun σ τ ↦ Units.ext <| ι.injective <| by
    have hmul : ψ (σ * τ) X = C (ι (σ (a τ : K) * (a σ : K))) * X +
        C (ι (σ (a τ : K)) * b σ + act σ (b τ)) := by
      rw [hψ_mul, hψ_X τ, map_add, map_mul, hψC, hψC, hact_K, hψ_X σ, map_mul, map_add]
      simp only [map_mul]; ring
    simpa [AlgEquiv.smul_units_def, map_mul] using
      (congr_arg (fun p : Polynomial BK ↦ p.coeff 1) (hmul.symm.trans (hψ_X (σ * τ)))).symm
  obtain ⟨u, hu⟩ := TauCeti.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant ha_coc ha_lc
  let Y : Polynomial BK := C (ι ((u⁻¹ : Kˣ) : K)) * X
  let d : (K ≃ₐ[F] K) → BK := fun σ ↦ ι (σ (u : K))⁻¹ * b σ
  have hψ_Y : ∀ σ : K ≃ₐ[F] K, ψ σ Y = Y + C (d σ) := fun σ ↦ by
    have hσu : σ ((u⁻¹ : Kˣ) : K) = (σ (u : K))⁻¹ := by rw [Units.val_inv_eq_inv_val, map_inv₀]
    have hu_val : (a σ : K) = σ (u : K) / (u : K) := by
      simpa [AlgEquiv.smul_units_def] using (congr_arg Units.val (hu σ)).symm
    have hc : σ ((u⁻¹ : Kˣ) : K) * (a σ : K) = ((u⁻¹ : Kˣ) : K) := by
      rw [hσu, hu_val, Units.val_inv_eq_inv_val]
      field_simp [(map_ne_zero_iff σ σ.injective).mpr u.ne_zero, u.ne_zero]
    rw [show ψ σ Y = C (ι (σ ((u⁻¹ : Kˣ) : K))) * (C (ι (a σ : K)) * X + C (b σ)) by
      simp only [Y, map_mul, hψC, hψ_X]; rw [hact_K]]
    calc _ = C (ι (σ ((u⁻¹ : Kˣ) : K) * (a σ : K))) * X + C (ι (σ ((u⁻¹ : Kˣ) : K)) * b σ) := by
            simp only [map_mul]; ring
      _ = Y + C (d σ) := by rw [hc, hσu]
  have hd_mul : ∀ σ τ : K ≃ₐ[F] K, d (σ * τ) = act σ (d τ) + d σ := fun σ τ ↦
    Polynomial.C_injective <| add_left_cancel <|
      calc Y + C (d (σ * τ)) = ψ (σ * τ) Y := (hψ_Y (σ * τ)).symm
        _ = (Y + C (d σ)) + C (act σ (d τ)) := by rw [hψ_mul, hψ_Y τ, map_add, hψ_Y σ, hψC]
        _ = Y + C (act σ (d τ) + d σ) := by rw [map_add]; ring
  have hd_lc : IsLocallyConstant d := by
    classical
    refine isLocallyConstant_of_finset_fixed d (insert (u : K) S₀) fun σ τ hfix ↦ ?_
    have hτu : τ (u : K) = σ (u : K) := by
      simpa [AlgEquiv.mul_apply] using congr_arg σ (hfix (u : K) (Finset.mem_insert_self _ _))
    simp only [d, b, hτu, hψ_eq σ τ fun c hc ↦ hfix c (Finset.mem_insert_of_mem hc)]
  obtain ⟨v, hv⟩ := hH1 d hd_lc hd_mul
  obtain ⟨w, hw⟩ := exists_one_tmul_eq_of_fixed (φ.symm (Y - C v)) fun σ ↦ φ.injective <| by
    simpa [ψ, σA] using (show ψ σ (Y - C v) = Y - C v by
      rw [map_sub, hψ_Y, hψC, ← hv σ, map_sub]; ring)
  exact ⟨w, u, v, by rw [hw, φ.apply_symm_apply]⟩

end DescentHelpers

/-- **Separable Galois descent for $\mathbb{A}^1$-forms over a perfect field**: over any perfect
field `F`, every commutative `F`-algebra `A` whose base change to `AlgebraicClosure F` is
isomorphic to `Polynomial (AlgebraicClosure F)` is already isomorphic over `F` to `Polynomial F`. -/
theorem nonempty_algEquiv_polynomial_of_algebraicClosure_perfectField
    {F : Type*} [Field F] [PerfectField F] {A : Type*} [CommRing A] [Algebra F A]
    (φ : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F] Polynomial (AlgebraicClosure F)) :
    Nonempty (A ≃ₐ[F] Polynomial F) := by
  let K := AlgebraicClosure F
  have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral; have : IsGalois F K := {}
  obtain ⟨z, u, v, hφz⟩ := exists_descended_linear_generator φ (fun σ ↦ σ)
    (fun σ c ↦ tensor_congr_commutes φ σ c) (fun _ _ ↦ rfl) (fun _ hr ↦ ⟨hr.unit, rfl⟩)
    (fun d hlc hcoc ↦ by
      obtain ⟨v, hv⟩ := TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant hcoc hlc
      exact ⟨v, fun σ ↦ by simpa [AlgEquiv.smul_def] using hv σ⟩)
  let f : Polynomial F →ₐ[F] A := Polynomial.aeval z
  exact ⟨(AlgEquiv.ofBijective f <| bijective_of_baseChange_comp f φ (polyEquivTensor' F K)
    (linearPolyEquiv u v) (Polynomial.algHom_ext <| by
      change φ (TensorProduct.map (AlgHom.id K K) f ((polyEquivTensor' F K) Polynomial.X)) = _
      rw [show (polyEquivTensor' F K) Polynomial.X = (1 : K) ⊗ₜ[F] Polynomial.X by simp]
      simpa [f, linearPolyEquiv] using hφz)).symm⟩

/-- **Dutta's Theorem for separable $\mathbb{A}^1$-forms over `Polynomial F`**: over any perfect
field `F`, if a commutative `Polynomial F`-algebra `A` becomes isomorphic over `AlgebraicClosure F`
to `Polynomial (Polynomial (AlgebraicClosure F))` via an isomorphism sending `1 ⊗ X` to `C X`, then
`A` is isomorphic as a `Polynomial F`-algebra to `Polynomial (Polynomial F)`. -/
theorem nonempty_algEquiv_polynomial_polynomial_of_algebraicClosure
    {F : Type*} [Field F] [PerfectField F] {A : Type*} [CommRing A]
    [Algebra F A] [Algebra (Polynomial F) A] [IsScalarTower F (Polynomial F) A]
    (φ : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Polynomial (Polynomial (AlgebraicClosure F)))
    (hφX : φ ((1 : AlgebraicClosure F) ⊗ₜ[F] algebraMap (Polynomial F) A Polynomial.X) =
      Polynomial.C Polynomial.X) :
    Nonempty (A ≃ₐ[Polynomial F] Polynomial (Polynomial F)) := by
  let K := AlgebraicClosure F
  have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral; have : IsGalois F K := {}
  have hψ_CX : ∀ σ : K ≃ₐ[F] K, φ (TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A)
      (φ.symm (Polynomial.C Polynomial.X))) = Polynomial.C Polynomial.X := fun σ ↦ by
    rw [show φ.symm (Polynomial.C Polynomial.X) =
        (1 : K) ⊗ₜ[F] algebraMap (Polynomial F) A Polynomial.X by rw [← hφX, φ.symm_apply_apply],
      show TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A)
        ((1 : K) ⊗ₜ[F] algebraMap (Polynomial F) A Polynomial.X) =
        (1 : K) ⊗ₜ[F] algebraMap (Polynomial F) A Polynomial.X by simp, hφX]
  obtain ⟨w, u, v, hφw⟩ := exists_descended_linear_generator φ (fun σ ↦ Polynomial.mapAlgEquiv σ)
    (fun σ q ↦ by
      induction q using Polynomial.induction_on' with
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | monomial n c =>
        have hCC := tensor_congr_commutes φ σ c
        change φ (TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A)
          (φ.symm (Polynomial.C (Polynomial.C c)))) = Polynomial.C (Polynomial.C (σ c)) at hCC
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          map_mul, map_pow, map_mul, map_pow, hCC, hψ_CX]; simp)
    (fun σ c ↦ by simp [Polynomial.algebraMap_eq])
    (fun _ hr ↦ by rcases Polynomial.isUnit_iff.mp hr with ⟨c, hc, h⟩; exact ⟨hc.unit, h.symm⟩)
    (fun d hd_lc hd_mul ↦ by
      have hd_fin := hd_lc.range_finite
      let N : ℕ := hd_fin.toFinset.sup (fun p ↦ p.natDegree + 1)
      have hv_ex : ∀ k : ℕ, ∃ c : K, ∀ σ : K ≃ₐ[F] K, σ c - c = (d σ).coeff k := fun k ↦ by
        have hcoc : groupCohomology.IsCocycle₁ (fun σ : K ≃ₐ[F] K ↦ (d σ).coeff k) := fun σ τ ↦ by
          simpa [Polynomial.coeff_map, AlgEquiv.smul_def] using
            congr_arg (fun p : Polynomial K ↦ p.coeff k) (hd_mul σ τ)
        obtain ⟨c, hc⟩ := TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant hcoc
          (hd_lc.comp (fun p : Polynomial K ↦ p.coeff k))
        exact ⟨c, fun σ ↦ by simpa [AlgEquiv.smul_def] using hc σ⟩
      choose vc hvc using hv_ex
      refine ⟨∑ k ∈ Finset.range N, Polynomial.monomial k (vc k), fun σ ↦ ?_⟩; ext k
      change ((∑ i ∈ Finset.range N, Polynomial.monomial i (vc i)).map σ.toRingHom -
        ∑ i ∈ Finset.range N, Polynomial.monomial i (vc i)).coeff k = (d σ).coeff k
      rw [Polynomial.coeff_sub, Polynomial.coeff_map,
        show (∑ i ∈ Finset.range N, Polynomial.monomial i (vc i)).coeff k =
          if k < N then vc k else 0 by simp [Polynomial.coeff_monomial, Finsupp.single_apply]]
      split_ifs with hk
      · exact hvc k σ
      · rw [map_zero, sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt <| Nat.lt_of_succ_le <|
          (Finset.le_sup (f := fun p : Polynomial K ↦ p.natDegree + 1)
            (hd_fin.mem_toFinset.mpr (Set.mem_range_self σ))).trans (Nat.le_of_not_lt hk)])
  let f : Polynomial (Polynomial F) →ₐ[Polynomial F] A := Polynomial.aeval w
  let eW := (linearPolyEquiv (Units.map Polynomial.C.toMonoidHom u) v).restrictScalars K
  let base := TensorProduct.map (AlgHom.id K K) (f.restrictScalars F)
  let ePP := tensorPolyPolyEquiv F K
  have hbij := bijective_of_baseChange_comp (f.restrictScalars F) φ ePP.symm eW (by
    apply AlgHom.toRingHom_injective; apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext fun c ↦ by
          change φ (base (ePP.symm (algebraMap K _ c))) = eW (algebraMap K _ c)
          rw [ePP.symm.commutes, AlgHom.commutes, φ.commutes, eW.commutes]
      · change φ (base (ePP.symm (Polynomial.C Polynomial.X))) = eW (Polynomial.C Polynomial.X)
        rw [tensorPolyPolyEquiv_symm_eq.1]
        change φ ((1 : K) ⊗ₜ[F] f (Polynomial.C Polynomial.X)) = _
        rw [show f (Polynomial.C Polynomial.X) = algebraMap (Polynomial F) A Polynomial.X by
          simp [f], hφX]
        exact ((linearPolyEquiv (Units.map Polynomial.C.toMonoidHom u) v).commutes _).symm
    · change φ (base (ePP.symm Polynomial.X)) = eW Polynomial.X
      rw [tensorPolyPolyEquiv_symm_eq.2]
      change φ ((1 : K) ⊗ₜ[F] f Polynomial.X) = _
      rw [show f Polynomial.X = w by simp [f], hφw]
      simp [eW, linearPolyEquiv, Polynomial.algebraMap_eq])
  exact ⟨(AlgEquiv.ofBijective f hbij).symm⟩

end Algebra

namespace MvPolynomial

open PaperLib.MvPolynomial

section CoordinateDescentHelpers

private theorem not_isPrincipalIdealRing_mvPolynomial_fin_two (K : Type*) [Field K] :
    ¬ IsPrincipalIdealRing (MvPolynomial (Fin 2) K) := by
  intro hpir
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0, X 1}
  obtain ⟨g, hg⟩ := hpir.principal I; have hIeq : I = Ideal.span {g} := hg
  rcases Ideal.mem_span_singleton.mp (hIeq ▸ Ideal.subset_span (by simp) :
    X (0 : Fin 2) ∈ Ideal.span {g}) with ⟨p₀, hp₀⟩
  rcases Ideal.mem_span_singleton.mp (hIeq ▸ Ideal.subset_span (by simp) :
    X (1 : Fin 2) ∈ Ideal.span {g}) with ⟨p₁, hp₁⟩
  have hg_const : constantCoeff g = 0 :=
    (show I ≤ RingHom.ker (constantCoeff (σ := Fin 2) (R := K)) by
      rw [Ideal.span_le]; rintro q (rfl | rfl) <;> simp) (hIeq.symm ▸ Ideal.subset_span rfl)
  have hg_ne : g ≠ 0 := fun h0 ↦ X_ne_zero (0 : Fin 2) (by rw [hp₀, h0, zero_mul])
  have hp1_ne : p₁ ≠ 0 := fun h0 ↦ X_ne_zero (1 : Fin 2) (by rw [hp₁, h0, mul_zero])
  have hg_pos : g.totalDegree ≠ 0 := fun h0 ↦ hg_ne <| by
    rw [totalDegree_eq_zero_iff_eq_C.mp h0,
      show g.coeff 0 = 0 by simpa [constantCoeff_eq] using hg_const, map_zero]
  have hd1 : g.totalDegree + p₁.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain hg_ne hp1_ne, ← hp₁, totalDegree_X]
  have hp1_C : p₁ = C (p₁.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  let ev : MvPolynomial (Fin 2) K →ₐ[K] K := aeval (![(1 : K), 0])
  have h1 := congr_arg ev hp₀; have h2 := congr_arg ev hp₁
  simp only [ev, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 h2
  rw [hp1_C, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h2
  have hg_ev : ev g = 0 := (mul_eq_zero.mp h2.symm).resolve_right
    fun h0 ↦ hp1_ne (by rw [hp1_C, h0, map_zero])
  change 1 = ev g * ev p₀ at h1; rw [hg_ev, zero_mul] at h1; exact one_ne_zero h1

private theorem aeval_injective_of_totalDegree_pos {K ι : Type*} [Field K]
    {f : MvPolynomial ι K} (hf : 0 < f.totalDegree) :
    Function.Injective (Polynomial.aeval f : Polynomial K →ₐ[K] MvPolynomial ι K) := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hdeg : ∀ P : Polynomial K, P ≠ 0 → Polynomial.aeval f P ≠ 0 ∧
      (Polynomial.aeval f P).totalDegree = P.natDegree * f.totalDegree :=
    fun P ↦ Polynomial.recOnHorner P (fun h ↦ (h rfl).elim)
      (fun p a hp0 ha ih _ ↦ by
        rcases eq_or_ne p 0 with rfl | hp
        · simp [algebraMap_eq, ha]
        · obtain ⟨_, hd⟩ := ih hp
          have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero fun h0 ↦
            hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hp0, map_zero])
          have htd : (Polynomial.aeval f (p + Polynomial.C a)).totalDegree =
              p.natDegree * f.totalDegree := by
            rw [map_add, Polynomial.aeval_C, algebraMap_eq,
              totalDegree_add_eq_left_of_totalDegree_lt
                (by rw [totalDegree_C, hd]; exact Nat.mul_pos hp_pos hf), hd]
          exact ⟨fun h0 ↦ (Nat.mul_pos hp_pos hf).ne (by rwa [h0, totalDegree_zero] at htd),
            by rw [htd, Polynomial.natDegree_add_C]⟩)
      (fun p hp ih _ ↦ by
        obtain ⟨hp_ne, hd⟩ := ih hp
        exact ⟨by rw [map_mul, Polynomial.aeval_X]; exact mul_ne_zero hp_ne hf_ne, by
          rw [map_mul, Polynomial.aeval_X, totalDegree_mul_of_isDomain hp_ne hf_ne, hd,
            Polynomial.natDegree_mul_X hp, Nat.succ_mul]⟩)
  rw [injective_iff_map_eq_zero]; exact fun P hP ↦ by_contra fun hne ↦ (hdeg P hne).1 hP

private theorem adjoin_eq_bot {K ι : Type*} [Field K] {f : MvPolynomial ι K}
    (hf : f.totalDegree = 0) : Algebra.adjoin K ({f} : Set (MvPolynomial ι K)) = ⊥ := by
  rw [eq_bot_iff, Algebra.adjoin_le_iff]; rintro _ rfl
  rw [totalDegree_eq_zero_iff_eq_C.mp hf, ← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _

private noncomputable def adjoinEquivBot {K ι : Type*} [Field K] {f : MvPolynomial ι K}
    (hf : f.totalDegree = 0) : Algebra.adjoin K ({f} : Set (MvPolynomial ι K)) ≃ₐ[K] K :=
  (Subalgebra.equivOfEq _ _ (adjoin_eq_bot hf)).trans (Algebra.botEquiv K (MvPolynomial ι K))

private noncomputable def adjoinEquivPoly {K ι : Type*} [Field K] {f : MvPolynomial ι K}
    (hf : 0 < f.totalDegree) :
    Algebra.adjoin K ({f} : Set (MvPolynomial ι K)) ≃ₐ[K] Polynomial K :=
  ((AlgEquiv.ofInjective (Polynomial.aeval f) (aeval_injective_of_totalDegree_pos hf)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K f).symm)).symm

private theorem adjoinEquivPoly_self {K ι : Type*} [Field K] {f : MvPolynomial ι K}
    (hf : 0 < f.totalDegree) :
    adjoinEquivPoly hf ⟨f, Algebra.self_mem_adjoin_singleton K f⟩ = Polynomial.X :=
  (adjoinEquivPoly hf).symm.injective <| by
    rw [AlgEquiv.symm_apply_apply]; exact Subtype.ext (Polynomial.aeval_X f).symm

private theorem isPolyAlg_of_poly_equiv {F R A : Type*} [Field F] [CommRing R] [Algebra F R]
    [CommRing A] [Algebra F A] [Algebra R A] [IsScalarTower F R A] {S : Subalgebra F A}
    (eS : S ≃ₐ[F] R) (eP : A ≃ₐ[R] Polynomial R) (hs : ∀ s : S, algebraMap R A (eS s) = s.1) :
    Algebra.IsPolynomialAlgebra S 1 A := by
  let eRaw := ((eP.restrictScalars F).trans
    ((uniqueAlgEquiv R (Fin 1)).symm.restrictScalars F)).trans (mapAlgEquiv (Fin 1) eS.symm)
  refine ⟨{ eRaw with commutes' := fun s ↦ ?_ }⟩
  change map eS.symm.toRingHom ((uniqueAlgEquiv R (Fin 1)).symm (eP s.1)) = C s
  rw [← hs s, eP.commutes, (uniqueAlgEquiv R (Fin 1)).symm.commutes, algebraMap_eq, map_C]
  exact congr_arg C (eS.symm_apply_apply s)

end CoordinateDescentHelpers

/-- Over any field `K`, a bivariate polynomial `f ∈ K[X_0, X_1]` is a coordinate if and only if
`K[X_0, X_1]` is a univariate polynomial algebra over the subalgebra `K[f]`. -/
theorem isCoordinate_fin_two_iff_isPolynomialAlgebra_adjoin {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) :
    f.IsCoordinate ↔
      Algebra.IsPolynomialAlgebra (Algebra.adjoin K ({f} : Set (MvPolynomial (Fin 2) K))) 1
        (MvPolynomial (Fin 2) K) := by
  refine ⟨fun ⟨i₀, e, hf⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · subst hf; refine Algebra.isPolynomialAlgebra_adjoin_singleton_of_algEquiv e.symm _ ?_
    rw [e.symm_apply_apply,
      show (X i₀ : MvPolynomial (Fin 2) K) = ((1 : Kˣ) : K) • X i₀ + 0 by simp]
    exact isPolynomialAlgebra_adjoin_units_smul_X_add i₀ (1 : Kˣ) (by simp)
  · by_cases hdeg : f.totalDegree = 0
    · let ePoly := ((e.restrictScalars K).trans (mapAlgEquiv (Fin 1) (adjoinEquivBot hdeg))).trans
        (uniqueAlgEquiv K (Fin 1))
      exact (not_isPrincipalIdealRing_mvPolynomial_fin_two K
        (IsPrincipalIdealRing.of_surjective ePoly.symm.toRingHom ePoly.symm.surjective)).elim
    · have hfpos : 0 < f.totalDegree := Nat.pos_of_ne_zero hdeg
      let eSf := adjoinEquivPoly hfpos
      let e' := ((e.restrictScalars K).trans (mapAlgEquiv (Fin 1) eSf)).trans
        (finZeroPolynomialEquiv K 1).symm
      have he'f : e' f = X 0 := by
        let fSub : Algebra.adjoin K ({f} : Set (MvPolynomial (Fin 2) K)) :=
          ⟨f, Algebra.self_mem_adjoin_singleton K f⟩
        have hef : e f = C fSub := (e.commutes fSub).trans (by rw [algebraMap_eq])
        change (finZeroPolynomialEquiv K 1).symm (map eSf.toRingHom (e f)) = X 0
        rw [hef, map_C, show eSf.toRingHom fSub = Polynomial.X from adjoinEquivPoly_self hfpos,
          finZeroPolynomialEquiv_symm_C, Polynomial.aeval_X]
      exact ⟨0, e'.symm, by rw [← he'f, AlgEquiv.symm_apply_apply]⟩

/-- **Galois descent of relative univariate polynomiality**: over any perfect field `F` and any
index type `ι`, if `K[X_ι]` is a univariate polynomial algebra over `K[f_K]` where
`K = AlgebraicClosure F`, then `F[X_ι]` is already a univariate polynomial algebra over `F[f]`. -/
theorem isPolynomialAlgebra_adjoin_of_algebraicClosure_perfectField
    {F ι : Type*} [Field F] [PerfectField F] (f : MvPolynomial ι F)
    (h : Algebra.IsPolynomialAlgebra
      (Algebra.adjoin (AlgebraicClosure F)
        ({map (algebraMap F (AlgebraicClosure F)) f} :
          Set (MvPolynomial ι (AlgebraicClosure F))))
      1 (MvPolynomial ι (AlgebraicClosure F))) :
    Algebra.IsPolynomialAlgebra (Algebra.adjoin F ({f} : Set (MvPolynomial ι F))) 1
      (MvPolynomial ι F) := by
  let K := AlgebraicClosure F; let fK : MvPolynomial ι K := map (algebraMap F K) f
  have hfK_deg : fK.totalDegree = f.totalDegree := by
    simp only [fK, totalDegree, support_map_of_injective f (algebraMap F K).injective]
  rcases h with ⟨eK_rel⟩
  by_cases hdeg : f.totalDegree = 0
  · let φ := ((algebraTensorAlgEquiv F K).trans (eK_rel.restrictScalars K)).trans
      ((mapAlgEquiv (Fin 1) (adjoinEquivBot (hfK_deg.trans hdeg))).trans (uniqueAlgEquiv K (Fin 1)))
    obtain ⟨eF⟩ := Algebra.nonempty_algEquiv_polynomial_of_algebraicClosure_perfectField φ
    exact isPolyAlg_of_poly_equiv (adjoinEquivBot hdeg) eF fun s ↦ congr_arg Subtype.val
      ((Algebra.botEquiv F (MvPolynomial ι F)).injective (by rw [AlgEquiv.apply_symm_apply]; rfl) :
        (Algebra.botEquiv F (MvPolynomial ι F)).symm (adjoinEquivBot hdeg s) =
          ⟨s.1, adjoin_eq_bot hdeg ▸ s.2⟩)
  · have hfpos : 0 < f.totalDegree := Nat.pos_of_ne_zero hdeg
    let eSF := adjoinEquivPoly hfpos; let eSK := adjoinEquivPoly (hfK_deg ▸ hfpos)
    let : Algebra (Polynomial F) (MvPolynomial ι F) := (Polynomial.aeval f).toAlgebra
    have : IsScalarTower F (Polynomial F) (MvPolynomial ι F) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        change algebraMap F (MvPolynomial ι F) r = Polynomial.aeval f (Polynomial.C r); simp
    let φ : (K ⊗[F] MvPolynomial ι F) ≃ₐ[K] Polynomial (Polynomial K) :=
      ((algebraTensorAlgEquiv F K).trans (eK_rel.restrictScalars K)).trans
        ((mapAlgEquiv (Fin 1) eSK).trans
          ((uniqueAlgEquiv (Polynomial K) (Fin 1)).restrictScalars K))
    have hφX : φ ((1 : K) ⊗ₜ[F] algebraMap (Polynomial F) (MvPolynomial ι F) Polynomial.X) =
        Polynomial.C Polynomial.X := by
      let fKSub : Algebra.adjoin K ({fK} : Set (MvPolynomial ι K)) :=
        ⟨fK, Algebra.self_mem_adjoin_singleton K fK⟩
      have hax : algebraMap (Polynomial F) (MvPolynomial ι F) Polynomial.X = f :=
        Polynomial.aeval_X f
      have heK : eK_rel fK = C fKSub := (eK_rel.commutes fKSub).trans (by rw [algebraMap_eq])
      change uniqueAlgEquiv (Polynomial K) (Fin 1) (map eSK.toRingHom (eK_rel
        (algebraTensorAlgEquiv F K ((1 : K) ⊗ₜ[F]
          algebraMap (Polynomial F) (MvPolynomial ι F) Polynomial.X)))) =
        Polynomial.C Polynomial.X
      rw [hax, show algebraTensorAlgEquiv F K ((1 : K) ⊗ₜ[F] f) = fK by
        simp [fK, algebraTensorAlgEquiv_tmul], heK, map_C,
        show eSK.toRingHom fKSub = Polynomial.X from adjoinEquivPoly_self (hfK_deg ▸ hfpos)]; simp
    obtain ⟨ePoly⟩ := Algebra.nonempty_algEquiv_polynomial_polynomial_of_algebraicClosure φ hφX
    exact isPolyAlg_of_poly_equiv eSF ePoly fun s ↦ congr_arg Subtype.val (eSF.symm_apply_apply s)

/-- **Galois descent of planar coordinates over perfect fields**: over any perfect field `F`, if
`f ∈ F[X_0, X_1]` becomes a coordinate after base change to `AlgebraicClosure F`, then `f` is
already a coordinate of `F[X_0, X_1]`. -/
theorem isCoordinate_of_isCoordinate_map_algebraicClosure_perfectField
    {F : Type*} [Field F] [PerfectField F] {f : MvPolynomial (Fin 2) F}
    (hf : (map (algebraMap F (AlgebraicClosure F)) f).IsCoordinate) : f.IsCoordinate :=
  (isCoordinate_fin_two_iff_isPolynomialAlgebra_adjoin f).mpr <|
    isPolynomialAlgebra_adjoin_of_algebraicClosure_perfectField f <|
      (isCoordinate_fin_two_iff_isPolynomialAlgebra_adjoin _).mp hf

/-! ### Part 2: Coprime-linear planar curve quotients -/

section CoprimeLinearQuotient

private noncomputable abbrev clIdeal {R : Type*} [CommRing R] (a₀ a₁ : Polynomial R) :
    Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {(Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1 :
    MvPolynomial (Fin 2) R)}

private noncomputable def clMvMap {R : Type*} [CommRing R] (a₀ a₁ : Polynomial R) :
    MvPolynomial (Fin 2) R →ₐ[R] Localization.Away a₁ :=
  aeval ![IsScalarTower.toAlgHom R (Polynomial R) (Localization.Away a₁) Polynomial.X,
    -IsScalarTower.toAlgHom R (Polynomial R) (Localization.Away a₁) a₀ *
      IsLocalization.Away.invSelf a₁]

private theorem clMvMap_aeval {R : Type*} [CommRing R] (a₀ a₁ p : Polynomial R) :
    clMvMap a₀ a₁ (Polynomial.aeval (X 0) p) = algebraMap (Polynomial R) (Localization.Away a₁) p :=
  AlgHom.congr_fun (Polynomial.algHom_ext (show ((clMvMap a₀ a₁).comp (Polynomial.aeval (X 0)))
    Polynomial.X = IsScalarTower.toAlgHom R (Polynomial R) (Localization.Away a₁) Polynomial.X by
      simp [clMvMap])) p

private theorem clRel {R : Type*} [CommRing R] (a₀ a₁ : Polynomial R) :
    ((Ideal.Quotient.mkₐ R (clIdeal a₀ a₁)).comp (Polynomial.aeval (X 0))) a₀ +
      ((Ideal.Quotient.mkₐ R (clIdeal a₀ a₁)).comp (Polynomial.aeval (X 0))) a₁ *
        Ideal.Quotient.mk (clIdeal a₀ a₁) (X 1) = 0 := by
  have h0 : Ideal.Quotient.mk (clIdeal a₀ a₁)
      (Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simpa [map_add, map_mul] using h0

private theorem cl_isUnit {R : Type*} [CommRing R] {a₀ a₁ : Polynomial R} (hcop : IsCoprime a₀ a₁) :
    IsUnit (((Ideal.Quotient.mkₐ R (clIdeal a₀ a₁)).comp (Polynomial.aeval (X 0))) a₁) := by
  let pm := (Ideal.Quotient.mkₐ R (clIdeal a₀ a₁)).comp (Polynomial.aeval (X 0))
  rcases hcop with ⟨u, v, huv⟩
  have h1 := congr_arg pm huv; simp only [map_add, map_mul, map_one] at h1
  exact IsUnit.of_mul_eq_one_right (pm v - pm u * Ideal.Quotient.mk _ (X 1))
    (by linear_combination h1 - pm u * clRel a₀ a₁)

private noncomputable def clFwd {R : Type*} [CommRing R] (a₀ a₁ : Polynomial R) :
    (MvPolynomial (Fin 2) R ⧸ clIdeal a₀ a₁) →ₐ[R] Localization.Away a₁ :=
  Ideal.Quotient.liftₐ (clIdeal a₀ a₁) (clMvMap a₀ a₁) fun p hp ↦ by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    let ι := algebraMap (Polynomial R) (Localization.Away a₁)
    have hrel : clMvMap a₀ a₁
        (Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1) = 0 := by
      rw [map_add, map_mul, clMvMap_aeval, clMvMap_aeval,
        show clMvMap a₀ a₁ (X 1) = -ι a₀ * IsLocalization.Away.invSelf a₁ by simp [clMvMap, ι]]
      linear_combination -ι a₀ * IsLocalization.Away.mul_invSelf (S := Localization.Away a₁) a₁
    rw [map_mul, hrel, zero_mul]

private noncomputable def clBwd {R : Type*} [CommRing R] {a₀ a₁ : Polynomial R}
    (hcop : IsCoprime a₀ a₁) :
    Localization.Away a₁ →ₐ[R] (MvPolynomial (Fin 2) R ⧸ clIdeal a₀ a₁) :=
  IsLocalization.Away.liftAlgHom (S := Localization.Away a₁)
    (f := (Ideal.Quotient.mkₐ R (clIdeal a₀ a₁)).comp (Polynomial.aeval (X 0))) a₁ (cl_isUnit hcop)

/-- Explicit `R`-algebra isomorphism
`R[X_0, X_1] ⧸ (a₀(X_0) + a₁(X_0) X_1) ≃ₐ[R] Localization.Away a₁` for any coprime univariate
polynomials `a₀, a₁ : Polynomial R` over a commutative ring `R`. -/
noncomputable def coprimeLinearQuotientAlgEquiv {R : Type*} [CommRing R]
    {a₀ a₁ : Polynomial R} (hcop : IsCoprime a₀ a₁) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {(Polynomial.aeval (X 0) a₀ +
      Polynomial.aeval (X 0) a₁ * X 1 : MvPolynomial (Fin 2) R)}) ≃ₐ[R] Localization.Away a₁ :=
  AlgEquiv.ofAlgHom (clFwd a₀ a₁) (clBwd hcop)
    (by
      apply AlgHom.toRingHom_injective; apply IsLocalization.ringHom_ext (Submonoid.powers a₁)
      exact RingHom.ext fun p ↦ by
        change clFwd a₀ a₁ (clBwd hcop (algebraMap (Polynomial R) _ p)) = _
        rw [clBwd, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
        exact clMvMap_aeval a₀ a₁ p)
    (by
      let I := clIdeal a₀ a₁; let ι := algebraMap (Polynomial R) (Localization.Away a₁)
      let fwd := clFwd a₀ a₁; let bwd := clBwd hcop
      let pm := (Ideal.Quotient.mkₐ R I).comp (Polynomial.aeval (X 0)); have hu := cl_isUnit hcop
      apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · exact fun r ↦ by
          change bwd (fwd (algebraMap R _ r)) = algebraMap R _ r
          rw [fwd.commutes, bwd.commutes]
      · intro j; fin_cases j
        · change bwd (fwd (Ideal.Quotient.mk I (X 0))) = Ideal.Quotient.mk I (X 0)
          rw [show fwd (Ideal.Quotient.mk I (X 0)) = ι Polynomial.X by
            change clMvMap a₀ a₁ (X 0) = _; simp [clMvMap, ι]]
          change IsLocalization.Away.lift a₁ hu (ι Polynomial.X) = _
          rw [IsLocalization.Away.lift_eq]; simp; rfl
        · change bwd (fwd (Ideal.Quotient.mk I (X 1))) = Ideal.Quotient.mk I (X 1)
          apply hu.mul_left_cancel
          have hmul : ι a₁ * fwd (Ideal.Quotient.mk I (X 1)) = -ι a₀ := by
            rw [show fwd (Ideal.Quotient.mk I (X 1)) = -ι a₀ * IsLocalization.Away.invSelf a₁ by
              change clMvMap a₀ a₁ (X 1) = _; simp [clMvMap, ι]]
            have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away a₁) a₁
            linear_combination -ι a₀ * h1
          have hb : ∀ p, bwd (ι p) = pm p := fun p ↦ IsLocalization.Away.lift_eq a₁ hu p
          calc pm a₁ * bwd (fwd (Ideal.Quotient.mk I (X 1)))
              = bwd (ι a₁ * fwd (Ideal.Quotient.mk I (X 1))) := by rw [map_mul, hb]
            _ = -pm a₀ := by rw [hmul, map_neg, hb]
            _ = pm a₁ * Ideal.Quotient.mk I (X 1) :=
                  (eq_neg_of_add_eq_zero_right (clRel a₀ a₁)).symm)

@[simp, grind =]
theorem coprimeLinearQuotientAlgEquiv_mk_X_zero {R : Type*} [CommRing R]
    {a₀ a₁ : Polynomial R} (hcop : IsCoprime a₀ a₁) :
    coprimeLinearQuotientAlgEquiv hcop (Ideal.Quotient.mk (Ideal.span {(Polynomial.aeval (X 0) a₀ +
        Polynomial.aeval (X 0) a₁ * X 1 : MvPolynomial (Fin 2) R)}) (X 0)) =
      algebraMap (Polynomial R) (Localization.Away a₁) Polynomial.X := by
  change clMvMap a₀ a₁ (X 0) = _; simp [clMvMap]

@[simp, grind =]
theorem coprimeLinearQuotientAlgEquiv_mk_X_one {R : Type*} [CommRing R]
    {a₀ a₁ : Polynomial R} (hcop : IsCoprime a₀ a₁) :
    coprimeLinearQuotientAlgEquiv hcop (Ideal.Quotient.mk (Ideal.span {(Polynomial.aeval (X 0) a₀ +
        Polynomial.aeval (X 0) a₁ * X 1 : MvPolynomial (Fin 2) R)}) (X 1)) =
      -algebraMap (Polynomial R) (Localization.Away a₁) a₀ * IsLocalization.Away.invSelf a₁ := by
  change clMvMap a₀ a₁ (X 1) = _; simp [clMvMap]

/-- Inverse of `MvPolynomial.coprimeLinearQuotientAlgEquiv` on canonical polynomial elements
`algebraMap (Polynomial R) (Localization.Away a₁) p`. -/
theorem coprimeLinearQuotientAlgEquiv_symm_algebraMap {R : Type*} [CommRing R]
    {a₀ a₁ : Polynomial R} (hcop : IsCoprime a₀ a₁) (p : Polynomial R) :
    (coprimeLinearQuotientAlgEquiv hcop).symm (algebraMap (Polynomial R) (Localization.Away a₁) p) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.aeval (X 0) a₀ +
        Polynomial.aeval (X 0) a₁ * X 1 : MvPolynomial (Fin 2) R)}) (Polynomial.aeval (X 0) p) := by
  change clBwd hcop (algebraMap (Polynomial R) (Localization.Away a₁) p) = _
  rw [clBwd, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl

@[simp, grind =]
theorem coprimeLinearQuotientAlgEquiv_symm_algebraMap_X {R : Type*} [CommRing R]
    {a₀ a₁ : Polynomial R} (hcop : IsCoprime a₀ a₁) :
    (coprimeLinearQuotientAlgEquiv hcop).symm
        (algebraMap (Polynomial R) (Localization.Away a₁) Polynomial.X) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.aeval (X 0) a₀ +
        Polynomial.aeval (X 0) a₁ * X 1 : MvPolynomial (Fin 2) R)}) (X 0) := by
  rw [coprimeLinearQuotientAlgEquiv_symm_algebraMap, Polynomial.aeval_X]

private lemma nonempty_algEquiv_loc_of_isCoprimeLinearizable {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} (hf : IsCoprimeLinearizable f) :
    ∃ a₀ a₁ : Polynomial R, IsCoprime a₀ a₁ ∧ a₁ ≠ 0 ∧
      Nonempty ((MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) ≃ₐ[R] Localization.Away a₁) := by
  rcases hf with ⟨φ, a₀, a₁, ha₁, hcop, hφ⟩
  exact ⟨a₀, a₁, hcop, ha₁, ⟨(Ideal.quotientEquivAlg _ _ φ (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congr_arg (fun p ↦ Ideal.span {p}) hφ.symm)).trans
      (coprimeLinearQuotientAlgEquiv hcop)⟩⟩

/-- Over any commutative ring `R`, the quotient `R[X_0, X_1] ⧸ (f)` of any coprime-linearizable
polynomial `f` is a smooth `R`-algebra. -/
theorem IsCoprimeLinearizable.smooth_quotient {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} (hf : IsCoprimeLinearizable f) :
    Algebra.Smooth R (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) := by
  rcases nonempty_algEquiv_loc_of_isCoprimeLinearizable hf with ⟨_, a₁, _, _, ⟨e⟩⟩
  have : Algebra.Smooth R (Polynomial R) :=
    ⟨Algebra.FormallySmooth.polynomial R, Algebra.FinitePresentation.polynomial R R⟩
  have : Algebra.Smooth (Polynomial R) (Localization.Away a₁) :=
    Algebra.Smooth.of_isLocalization_Away a₁
  have : Algebra.Smooth R (Localization.Away a₁) :=
    Algebra.Smooth.comp R (Polynomial R) (Localization.Away a₁)
  exact Algebra.Smooth.of_equiv e.symm

/-- Over any field `K`, the quotient `K[X_0, X_1] ⧸ (f)` of any coprime-linearizable polynomial `f`
is a principal ideal ring. -/
theorem IsCoprimeLinearizable.isPrincipalIdealRing_quotient {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f) :
    IsPrincipalIdealRing (MvPolynomial (Fin 2) K ⧸ Ideal.span {f}) := by
  rcases nonempty_algEquiv_loc_of_isCoprimeLinearizable hf with ⟨_, a₁, _, _, ⟨e⟩⟩
  have : IsPrincipalIdealRing (Localization.Away a₁) := ⟨fun I ↦ by
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (I.under (Polynomial K))
    exact ⟨algebraMap (Polynomial K) (Localization.Away a₁) g, by
      rw [← IsLocalization.map_under (Submonoid.powers a₁) (Localization.Away a₁) I, hg,
        Ideal.map_span, Set.image_singleton]⟩⟩
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective

/-- Over any field `K`, the quotient `K[X_0, X_1] ⧸ (f)` of any non-unit coprime-linearizable
polynomial `f` is an integral domain. -/
theorem IsCoprimeLinearizable.isDomain_quotient {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f) (_hnu : ¬ IsUnit f) :
    IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {f}) := by
  rcases nonempty_algEquiv_loc_of_isCoprimeLinearizable hf with ⟨_, a₁, _, ha₁, ⟨e⟩⟩
  have : IsDomain (Localization.Away a₁) := IsLocalization.isDomain_localization <| by
    rintro x ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha₁)
  exact e.toMulEquiv.isDomain (Localization.Away a₁)

/-- Over any field `K`, the quotient `K[X_0, X_1] ⧸ (f)` of any non-unit coprime-linearizable
polynomial `f` is a Dedekind domain. -/
theorem IsCoprimeLinearizable.isDedekindDomain_quotient {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f) (hnu : ¬ IsUnit f) :
    IsDedekindDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {f}) := by
  have := IsCoprimeLinearizable.isDomain_quotient hf hnu
  have := IsCoprimeLinearizable.isPrincipalIdealRing_quotient hf
  exact inferInstance

/-- Over any field `K`, the ideal class group of `K[X_0, X_1] ⧸ (f)` is trivial for every non-unit
coprime-linearizable polynomial `f`. -/
theorem IsCoprimeLinearizable.subsingleton_classGroup_quotient {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f) (hnu : ¬ IsUnit f) :
    Subsingleton (@ClassGroup (MvPolynomial (Fin 2) K ⧸ Ideal.span {f}) _
      (IsCoprimeLinearizable.isDomain_quotient hf hnu)) := by
  have := IsCoprimeLinearizable.isDomain_quotient hf hnu
  have := IsCoprimeLinearizable.isPrincipalIdealRing_quotient hf
  exact inferInstance

/-- Over any field `K`, if `f ∈ K[X_0, X_1]` is non-unit coprime-linearizable and every unit of
`K[X_0, X_1] ⧸ (f)` comes from `Kˣ`, then `K[X_0, X_1] ⧸ (f) ≃ₐ[K] K^{[1]}`. -/
theorem IsCoprimeLinearizable.isPolynomialAlgebra_one_quotient_of_units_surjective
    {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K} (hf : IsCoprimeLinearizable f)
    (_hnu : ¬ IsUnit f) (hunits : Function.Surjective
      (Units.map (algebraMap K (MvPolynomial (Fin 2) K ⧸ Ideal.span {f})).toMonoidHom)) :
    Algebra.IsPolynomialAlgebra K 1 (MvPolynomial (Fin 2) K ⧸ Ideal.span {f}) := by
  rcases nonempty_algEquiv_loc_of_isCoprimeLinearizable hf with ⟨_, a₁, _, ha₁, ⟨e⟩⟩
  let ι := algebraMap (Polynomial K) (Localization.Away a₁)
  have huL : IsUnit (ι a₁) := IsLocalization.Away.algebraMap_isUnit a₁
  obtain ⟨c, hc⟩ := hunits (Units.map e.symm.toMonoidHom huL.unit)
  have hval : ι (Polynomial.C (c : K)) = ι a₁ := by
    have he := congr_arg e (show algebraMap K (MvPolynomial (Fin 2) K ⧸ Ideal.span {f}) (c : K) =
      e.symm (ι a₁) by simpa [huL.unit_spec] using congr_arg Units.val hc)
    rwa [e.commutes, e.apply_symm_apply] at he
  have hle : Submonoid.powers a₁ ≤ nonZeroDivisors (Polynomial K) := by
    rintro x ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha₁)
  have ha₁_u : IsUnit a₁ :=
    IsLocalization.injective (Localization.Away a₁) hle hval ▸ c.isUnit.map Polynomial.C
  exact ⟨(e.trans ((IsLocalization.atUnits (Polynomial K) (Submonoid.powers a₁)
    (S := Localization.Away a₁) (Submonoid.powers_le.mpr ha₁_u)).restrictScalars K).symm).trans
      (uniqueAlgEquiv K (Fin 1)).symm⟩

end CoprimeLinearQuotient

/-! ### Part 3: Arbitrary-characteristic non-smoothness of the cuspidal cubic -/

section CuspidalNonSmoothness

/-- Over every nontrivial commutative ring `R`, the Jacobian ideal
`(X_0^2 - X_1^3, ∂_0(X_0^2 - X_1^3), ∂_1(X_0^2 - X_1^3))` of the cuspidal cubic is proper. -/
theorem jacobian_cuspidalCubic_ne_top (R : Type*) [CommRing R] [Nontrivial R] :
    Ideal.span {cuspidalCubic R, pderiv 0 (cuspidalCubic R), pderiv 1 (cuspidalCubic R)} ≠ ⊤ := by
  intro htop
  have hle : Ideal.span {cuspidalCubic R, pderiv 0 (cuspidalCubic R), pderiv 1 (cuspidalCubic R)} ≤
      RingHom.ker (constantCoeff (σ := Fin 2) (R := R)) := by
    rw [Ideal.span_le]; rintro p (rfl | rfl | rfl)
    · exact constantCoeff_cuspidalCubic R
    · exact constantCoeff_pderiv_cuspidalCubic R 0
    · exact constantCoeff_pderiv_cuspidalCubic R 1
  have h1 : constantCoeff (1 : MvPolynomial (Fin 2) R) = 0 := hle (htop ▸ Submodule.mem_top)
  simp at h1

/-- Over every nontrivial commutative ring `R` of arbitrary characteristic (including char 2
and char 3), the cuspidal cubic coordinate ring `R[X_0, X_1] ⧸ (X_0^2 - X_1^3)` is not formally
smooth over `R`. -/
theorem not_formallySmooth_quotient_cuspidalCubic (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Algebra.FormallySmooth R (MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspidalCubic R}) := by
  intro hFS
  let J4 : Ideal (Polynomial R) := Ideal.span {Polynomial.X ^ 4}
  let B := Polynomial R ⧸ J4; let u : B := Ideal.Quotient.mk J4 Polynomial.X
  have hu4 : u ^ 4 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let I : Ideal B := Ideal.span {u ^ 2}
  have hI2 : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl, hu4,
      Ideal.span_singleton_eq_bot]
  let πI : B →ₐ[R] B ⧸ I := Ideal.Quotient.mkₐ R I
  have hπu2 : (πI u) ^ 2 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let Q := MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspidalCubic R}
  let ψBar : Q →ₐ[R] B ⧸ I :=
    Ideal.Quotient.liftₐ (Ideal.span {cuspidalCubic R}) (aeval ![πI u, 0]) fun p hp ↦ by
      rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
      rw [map_mul, cuspidalCubic_def, map_sub, map_pow, map_pow, aeval_X, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hπu2]; ring
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective R Q I hI2 ψBar
  let zB : B := ψ (Ideal.Quotient.mk _ (X 0)); let tB : B := ψ (Ideal.Quotient.mk _ (X 1))
  have hz_mod : πI (zB - u) = 0 := by
    rw [map_sub, show πI zB = ψBar (Ideal.Quotient.mk _ (X 0)) from
      AlgHom.congr_fun hψ (Ideal.Quotient.mk _ (X 0)),
      show ψBar (Ideal.Quotient.mk _ (X 0)) = πI u by change aeval ![πI u, 0] (X 0) = _; simp,
      sub_self]
  have ht_mod : πI tB = 0 := (AlgHom.congr_fun hψ (Ideal.Quotient.mk _ (X 1))).trans
    (by change aeval ![πI u, 0] (X 1) = 0; simp)
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz_mod) with ⟨bz, hbz⟩
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht_mod) with ⟨bt, hbt⟩
  have hrelB : zB ^ 2 - tB ^ 3 = 0 := by
    have hc0 : Ideal.Quotient.mk (Ideal.span {cuspidalCubic R}) (X 0 ^ 2 - X 1 ^ 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    calc zB ^ 2 - tB ^ 3 = ψ (Ideal.Quotient.mk (Ideal.span {cuspidalCubic R})
            (X 0 ^ 2 - X 1 ^ 3)) := by rw [map_sub, map_pow, map_pow]; simp [zB, tB]
      _ = 0 := by rw [hc0, map_zero]
  have hzB2 : u ^ 2 + 2 * bz * u ^ 3 = 0 := by
    have htB3 : tB ^ 3 = 0 := by rw [hbt]; linear_combination (u ^ 2 * bt ^ 3) * hu4
    have hz0 : zB ^ 2 = 0 := by rwa [htB3, sub_zero] at hrelB
    rw [eq_add_of_sub_eq' hbz] at hz0; linear_combination hz0 - bz ^ 2 * hu4
  obtain ⟨Pz, rfl⟩ := Ideal.Quotient.mk_surjective bz
  have hmemJ4 : Polynomial.X ^ 2 + 2 * Pz * Polynomial.X ^ 3 ∈ J4 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [u, map_add, map_mul, map_pow, map_ofNat] using hzB2
  rcases Ideal.mem_span_singleton.mp hmemJ4 with ⟨Qz, hQz⟩
  have hc2 := congr_arg (fun p : Polynomial R ↦ p.coeff 2) hQz
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
    Polynomial.coeff_mul_X_pow', ite_eq_right (by omega), add_zero,
    mul_comm (Polynomial.X ^ 4) Qz, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)] at hc2
  exact one_ne_zero hc2

/-- Over every nontrivial commutative ring `R` of arbitrary characteristic, the cuspidal cubic
coordinate ring `R[X_0, X_1] ⧸ (X_0^2 - X_1^3)` is not a smooth `R`-algebra. -/
theorem not_smooth_quotient_cuspidalCubic (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Algebra.Smooth R (MvPolynomial (Fin 2) R ⧸ Ideal.span {cuspidalCubic R}) :=
  fun hSm ↦ not_formallySmooth_quotient_cuspidalCubic R hSm.formallySmooth

end CuspidalNonSmoothness

/-! ### Part 4: Under standard Lean axioms, positive witnesses over `ℚ` and `ZMod 2` -/

section Witnesses

private theorem isCoprimeLinearizable_hyperbola (R : Type*) [CommRing R] [Nontrivial R] :
    IsCoprimeLinearizable (1 + X 0 * X 1 : MvPolynomial (Fin 2) R) :=
  ⟨AlgEquiv.refl, 1, Polynomial.X, Polynomial.X_ne_zero, isCoprime_one_left, by simp⟩

private theorem not_isUnit_hyperbola (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsUnit (1 + X 0 * X 1 : MvPolynomial (Fin 2) R) := by
  rintro ⟨u, hu⟩
  have h1 : eval (![(1 : R), -1]) ((1 + X 0 * X 1 : MvPolynomial (Fin 2) R) * u⁻¹) = 1 := by
    rw [← hu, Units.mul_inv, map_one]
  rw [map_mul] at h1; simp at h1

/-- Under standard Lean axioms, witness over `ℚ`: the hyperbola `1 + X_0 X_1 ∈ ℚ[X_0, X_1]` is a
non-unit
coprime-linearizable polynomial whose quotient is smooth, a Dedekind domain, a principal ideal ring,
and has trivial ideal class group. -/
theorem exists_coprimeLinear_quotient_witness_rat :
    ∃ f : MvPolynomial (Fin 2) ℚ, ∃ hf : IsCoprimeLinearizable f, ∃ hnu : ¬ IsUnit f,
      Algebra.Smooth ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}) ∧
      IsPrincipalIdealRing (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}) ∧
      IsDedekindDomain (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}) ∧
      Subsingleton (@ClassGroup (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}) _
        (IsCoprimeLinearizable.isDomain_quotient hf hnu)) := by
  have hf := isCoprimeLinearizable_hyperbola ℚ; have hnu := not_isUnit_hyperbola ℚ
  exact ⟨1 + X 0 * X 1, hf, hnu, IsCoprimeLinearizable.smooth_quotient hf,
    IsCoprimeLinearizable.isPrincipalIdealRing_quotient hf,
    IsCoprimeLinearizable.isDedekindDomain_quotient hf hnu,
    IsCoprimeLinearizable.subsingleton_classGroup_quotient hf hnu⟩

/-- Under standard Lean axioms, witness over the finite field `ZMod 2`: the hyperbola `1 + X_0
X_1` is a non-unit
coprime-linearizable polynomial whose quotient is smooth, a Dedekind domain, a principal ideal ring,
and has trivial ideal class group. -/
theorem exists_coprimeLinear_quotient_witness_zmod_two :
    ∃ f : MvPolynomial (Fin 2) (ZMod 2), IsCoprimeLinearizable f ∧ ¬ IsUnit f ∧
      Algebra.Smooth (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {f}) ∧
      IsPrincipalIdealRing (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {f}) ∧
      IsDedekindDomain (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {f}) ∧
      ∃ hdom : IsDomain (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {f}),
        Subsingleton (@ClassGroup (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {f}) _ hdom) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf := isCoprimeLinearizable_hyperbola (ZMod 2); have hnu := not_isUnit_hyperbola (ZMod 2)
  exact ⟨1 + X 0 * X 1, hf, hnu, IsCoprimeLinearizable.smooth_quotient hf,
    IsCoprimeLinearizable.isPrincipalIdealRing_quotient hf,
    IsCoprimeLinearizable.isDedekindDomain_quotient hf hnu,
    IsCoprimeLinearizable.isDomain_quotient hf hnu,
    IsCoprimeLinearizable.subsingleton_classGroup_quotient hf hnu⟩

/-- Under standard Lean axioms, positive-characteristic descent witness over the perfect finite
field `ZMod 2`: the
parabolic polynomial `X_0 + X_1^2` becomes a coordinate over `AlgebraicClosure (ZMod 2)` and
descends to a coordinate of `(ZMod 2)[X_0, X_1]` with relative univariate polynomiality. -/
theorem exists_coordinate_descent_witness_zmod_two :
    ∃ f : MvPolynomial (Fin 2) (ZMod 2), f ≠ X 0 ∧ f ≠ X 1 ∧ f.IsCoordinate ∧
      Algebra.IsPolynomialAlgebra
        (Algebra.adjoin (ZMod 2) ({f} : Set (MvPolynomial (Fin 2) (ZMod 2)))) 1
        (MvPolynomial (Fin 2) (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : MvPolynomial (Fin 2) (ZMod 2) := X 0 + X 1 ^ 2
  have hf_map : (map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) f).IsCoordinate :=
    ⟨0, elementaryAut (0 : Fin 2) (1 : (AlgebraicClosure (ZMod 2))ˣ) (X 1 ^ 2)
      (pow_mem (Algebra.subset_adjoin (Set.mem_image_of_mem _ (by decide : (1 : Fin 2) ≠ 0))) 2),
      by simp [f, elementaryAut_apply_X_self]⟩
  have hf := isCoordinate_of_isCoordinate_map_algebraicClosure_perfectField hf_map
  exact ⟨f, fun h0 ↦ by have h := congr_arg (eval ![0, 1]) h0; simp [f] at h,
    fun h1 ↦ by have h := congr_arg (eval ![1, 0]) h1; simp [f] at h,
    hf, (isCoordinate_fin_two_iff_isPolynomialAlgebra_adjoin f).mp hf⟩

/-- Under standard Lean axioms, characteristic-2 obstruction witness: over `ZMod 2`, the cuspidal
cubic has proper
Jacobian ideal and its coordinate ring is not smooth. -/
theorem exists_cuspidalCubic_not_smooth_witness_zmod_two :
    Ideal.span {cuspidalCubic (ZMod 2), pderiv 0 (cuspidalCubic (ZMod 2)),
      pderiv 1 (cuspidalCubic (ZMod 2))} ≠ ⊤ ∧
    ¬ Algebra.Smooth (ZMod 2)
      (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span {cuspidalCubic (ZMod 2)}) :=
  ⟨jacobian_cuspidalCubic_ne_top (ZMod 2), not_smooth_quotient_cuspidalCubic (ZMod 2)⟩

end Witnesses

end MvPolynomial
