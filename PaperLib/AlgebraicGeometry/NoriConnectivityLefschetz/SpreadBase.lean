module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Base-Change and Spreading-Out Primitives for Projective Schemes

This module develops the reusable base-change and spreading-out infrastructure used to descend
projective schemes, smoothness, and line bundles from a field `K` to a finitely generated
`ℤ`-subalgebra `R ⊆ K`:

* Base change of `Proj (R[X₀, …, Xₘ] ⧸ I)` along any ring homomorphism `R → S`, with its
  Cartesian square (`isPullback_projBaseChangeMap`) and functoriality across towers.
* Spreading out elements, equalities, units, and `AlgEquiv`s between finitely presented algebras
  from `K ⊗[R] A` to `R' ⊗[R] A` for a finitely generated `R' : Subalgebra ℤ K` with `R ≤ R'`.
* Scheme-level lifting of sections, section equalities, and units on finite families of affine
  opens of a `Proj` base-change family.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 1. Base Change of `Proj (R[X₀, …, Xₘ] ⧸ I)` -/

section ProjBaseChange

variable {R : Type u} [CommRing R] {m : ℕ}

lemma isHomogeneous_mvPolyMap {S : Type u} [CommRing S] [Algebra R S]
    {d : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p.IsHomogeneous d) : (MvPolynomial.map (algebraMap R S) p).IsHomogeneous d := by
  intro x hx
  rw [MvPolynomial.coeff_map] at hx
  exact hp fun h ↦ hx (by rw [h, map_zero])

/-- Base change of a homogeneous ideal `I ⊆ R[X₀, …, Xₘ]` along `R → S`. -/
@[expose] noncomputable def baseChangeHomIdeal
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) (S : Type u)
    [CommRing S] [Algebra R S] :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S) :=
  ⟨I.toIdeal.map (MvPolynomial.map (algebraMap R S)), by
    change Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S) _
    rw [Ideal.IsHomogeneous.iff_exists]
    obtain ⟨U, hU⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp I.isHomogeneous
    let f := MvPolynomial.map (σ := Fin (m + 1)) (algebraMap R S)
    let U' : Set (SetLike.homogeneousSubmonoid
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S)) :=
      (fun x : SetLike.homogeneousSubmonoid
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) ↦
        ⟨f x.1, by
          obtain ⟨d, hd⟩ := x.2
          exact ⟨d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
            (isHomogeneous_mvPolyMap ((MvPolynomial.mem_homogeneousSubmodule d x.1).mp hd))⟩⟩) '' U
    refine ⟨U', ?_⟩
    rw [hU, Ideal.map_span]
    congr 1; ext q; constructor
    · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
      obtain ⟨d, hd⟩ := x.2
      exact ⟨⟨f x.1, ⟨d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_mvPolyMap ((MvPolynomial.mem_homogeneousSubmodule d x.1).mp hd))⟩⟩,
        ⟨x, hxU, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxU, rfl⟩, rfl⟩⟩

@[simp]
lemma baseChangeHomIdeal_toIdeal {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    (baseChangeHomIdeal I S).toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap R S)) := rfl

private lemma homogeneousIdeal_ext_toIdeal {S : Type u} [CommRing S]
    {I₁ I₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S)}
    (h : I₁.toIdeal = I₂.toIdeal) : I₁ = I₂ :=
  SetLike.ext fun p ↦ SetLike.ext_iff.mp h p

lemma baseChangeHomIdeal_baseChangeHomIdeal {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    baseChangeHomIdeal (baseChangeHomIdeal I S) T = baseChangeHomIdeal I T := by
  apply homogeneousIdeal_ext_toIdeal
  simp only [baseChangeHomIdeal_toIdeal, Ideal.map_map]
  congr 1; ext r <;> simp [IsScalarTower.algebraMap_apply R S T]

/-- The graded ring homomorphism `R[X]/I →+*ᵍ S[X]/(I ⊗ S)`. -/
@[expose] noncomputable def baseChangeQuotientGradedHom
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) (S : Type u)
    [CommRing S] [Algebra R S] :
    I.quotientGrading →+*ᵍ (baseChangeHomIdeal I S).quotientGrading where
  toRingHom := Ideal.quotientMap (baseChangeHomIdeal I S).toIdeal
    (MvPolynomial.map (algebraMap R S)) Ideal.le_comap_map
  map_mem {d a} ha := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    change Ideal.Quotient.mk (baseChangeHomIdeal I S).toIdeal
      (MvPolynomial.map (algebraMap R S) p) ∈ (baseChangeHomIdeal I S).quotientGrading d
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (isHomogeneous_mvPolyMap ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp)))

lemma baseChangeQuotientGradedHom_mk {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (p : MvPolynomial (Fin (m + 1)) R) :
    baseChangeQuotientGradedHom I S (Ideal.Quotient.mk I.toIdeal p) =
      Ideal.Quotient.mk (baseChangeHomIdeal I S).toIdeal (MvPolynomial.map (algebraMap R S) p) :=
  rfl

lemma baseChangeQuotientGradedHom_algebraMap {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) (r : R) :
    baseChangeQuotientGradedHom I S (algebraMap R _ r) = algebraMap R _ r := by
  change baseChangeQuotientGradedHom I S (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
    Ideal.Quotient.mk (baseChangeHomIdeal I S).toIdeal (MvPolynomial.C (algebraMap R S r))
  rw [baseChangeQuotientGradedHom_mk, MvPolynomial.map_C]

/-- The canonical `S`-algebra equivalence `S ⊗[R] (R[X]/I) ≃ₐ[S] S[X]/(I ⊗ S)`. -/
noncomputable def tensorQuotientMvPolyEquiv
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) (S : Type u)
    [CommRing S] [Algebra R S] :
    S ⊗[R] (MvPolynomial (Fin (m + 1)) R ⧸ I.toIdeal) ≃ₐ[S]
      MvPolynomial (Fin (m + 1)) S ⧸ (baseChangeHomIdeal I S).toIdeal :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (MvPolynomial (Fin (m + 1)) R) S
      I.toIdeal).trans <|
    Ideal.quotientEquivAlg
      (I.toIdeal.map (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (B := MvPolynomial (Fin (m + 1)) R)).toRingHom)
      (baseChangeHomIdeal I S).toIdeal
      (MvPolynomial.algebraTensorAlgEquiv R S) (by
        rw [baseChangeHomIdeal_toIdeal, Ideal.map_map]; congr 1; ext r <;> simp)

lemma isBaseChange_baseChangeQuotientGradedHom {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    IsBaseChange S
      (AlgHom.mk (baseChangeQuotientGradedHom I S).toRingHom
        (baseChangeQuotientGradedHom_algebraMap (S := S) I)).toLinearMap := by
  refine IsBaseChange.of_equiv (tensorQuotientMvPolyEquiv I S).toLinearEquiv fun a ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (baseChangeHomIdeal I S).toIdeal
      (MvPolynomial.algebraTensorAlgEquiv R S (1 ⊗ₜ[R] p)) =
    Ideal.Quotient.mk (baseChangeHomIdeal I S).toIdeal (MvPolynomial.map (algebraMap R S) p)
  congr 1; rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

/-- The base-change morphism `Proj (S[X]/(I ⊗ S)) ⟶ Proj (R[X]/I)`. -/
noncomputable def projBaseChangeMap
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) (S : Type u)
    [CommRing S] [Algebra R S] :
    Proj (baseChangeHomIdeal I S).quotientGrading ⟶ Proj I.quotientGrading :=
  Proj.map (baseChangeQuotientGradedHom I S)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
      (baseChangeQuotientGradedHom_algebraMap (S := S) I)
      (isBaseChange_baseChangeQuotientGradedHom I))

variable {S T : Type u} [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

theorem projBaseChangeMap_eq
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    projBaseChangeMap I S =
      Proj.map (baseChangeQuotientGradedHom I S)
        (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
          (baseChangeQuotientGradedHom_algebraMap (S := S) I)
          (isBaseChange_baseChangeQuotientGradedHom I)) := by
  unfold projBaseChangeMap; rfl

/-- `Proj` base change forms a Cartesian square over `Spec S ⟶ Spec R`. -/
theorem isPullback_projBaseChangeMap
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    IsPullback (projBaseChangeMap I S)
      (Proj (baseChangeHomIdeal I S).quotientGrading ↘ Spec (.of S))
      (Proj I.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange _ _
    (baseChangeQuotientGradedHom_algebraMap (S := S) I)
    (isBaseChange_baseChangeQuotientGradedHom I)

@[simp]
theorem projBaseChangeMap_preimage_basicOpen
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (j : Fin (m + 1)) :
    projBaseChangeMap I S ⁻¹ᵁ
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j)) =
      Proj.basicOpen (baseChangeHomIdeal I S).quotientGrading
        (Ideal.Quotient.mk (baseChangeHomIdeal I S).toIdeal (MvPolynomial.X j)) := by
  simpa only [projBaseChangeMap, baseChangeQuotientGradedHom_mk, MvPolynomial.map_X] using
    Proj.map_preimage_basicOpen (baseChangeQuotientGradedHom I S)
      (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
        (baseChangeQuotientGradedHom_algebraMap (S := S) I)
        (isBaseChange_baseChangeQuotientGradedHom I))
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j))

/-- Variant of `projBaseChangeMap` targeting an explicit homogeneous ideal `J` equal to
`baseChangeHomIdeal I S`. -/
noncomputable def projBaseChangeMapOfEq
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S))
    (hJ : baseChangeHomIdeal I S = J) :
    Proj J.quotientGrading ⟶ Proj I.quotientGrading :=
  (eqToIso (congrArg (fun H ↦ Proj H.quotientGrading) hJ)).inv ≫ projBaseChangeMap I S

@[simp]
lemma projBaseChangeMapOfEq_refl
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    projBaseChangeMapOfEq I (baseChangeHomIdeal I S) rfl = projBaseChangeMap I S := by
  dsimp only [projBaseChangeMapOfEq]
  rw [eqToIso_refl, Iso.refl_inv, Category.id_comp]

theorem isPullback_projBaseChangeMapOfEq
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S))
    (hJ : baseChangeHomIdeal I S = J) :
    IsPullback (projBaseChangeMapOfEq I J hJ)
      (Proj J.quotientGrading ↘ Spec (.of S))
      (Proj I.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  subst hJ
  rw [projBaseChangeMapOfEq_refl]
  exact isPullback_projBaseChangeMap I

@[simp]
theorem projBaseChangeMapOfEq_preimage_basicOpen
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S))
    (hJ : baseChangeHomIdeal I S = J) (j : Fin (m + 1)) :
    projBaseChangeMapOfEq I J hJ ⁻¹ᵁ
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j)) =
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) := by
  subst hJ
  rw [projBaseChangeMapOfEq_refl]
  exact projBaseChangeMap_preimage_basicOpen I j

private lemma proj_map_eq_of_eq
    {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    {f g : 𝒜 →+*ᵍ ℬ} (hfg : f = g)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst hfg; rfl

private lemma eqToIso_inv_comp_projMap_eq
    {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {H₁ H₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) T)}
    (hH : H₁ = H₂)
    (f : 𝒜 →+*ᵍ H₁.quotientGrading) (g : 𝒜 →+*ᵍ H₂.quotientGrading)
    (hf : HomogeneousIdeal.irrelevant H₁.quotientGrading ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant H₂.quotientGrading ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
    (hfg : ∀ a, (hH ▸ f a : MvPolynomial (Fin (m + 1)) T ⧸ H₂.toIdeal) = g a) :
    (eqToIso (congrArg (fun K ↦ Proj K.quotientGrading) hH)).inv ≫ Proj.map f hf =
      Proj.map g hg := by
  subst hH
  rw [eqToIso_refl, Iso.refl_inv, Category.id_comp]
  exact proj_map_eq_of_eq (by ext a; exact hfg a) hf hg

private lemma eqRec_quotient_mk
    {H₁ H₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) T)}
    (hH : H₁ = H₂) (p : MvPolynomial (Fin (m + 1)) T) :
    (hH ▸ Ideal.Quotient.mk H₁.toIdeal p : MvPolynomial (Fin (m + 1)) T ⧸ H₂.toIdeal) =
      Ideal.Quotient.mk H₂.toIdeal p := by
  subst hH; rfl

theorem projBaseChangeMapOfEq_comp
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) S))
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) T))
    (hIJ : baseChangeHomIdeal I S = J) (hJH : baseChangeHomIdeal J T = H)
    (hIH : baseChangeHomIdeal I T = H) :
    projBaseChangeMapOfEq J H hJH ≫ projBaseChangeMapOfEq I J hIJ =
      projBaseChangeMapOfEq I H hIH := by
  subst hIJ
  subst hIH
  rw [projBaseChangeMapOfEq_refl, projBaseChangeMapOfEq_refl]
  dsimp only [projBaseChangeMapOfEq, projBaseChangeMap]
  rw [Category.assoc, ← Proj.map_comp]
  refine eqToIso_inv_comp_projMap_eq hJH _ _ _ _ fun a ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [GradedRingHom.comp_apply, baseChangeQuotientGradedHom_mk, MvPolynomial.map_map]
  rw [eqRec_quotient_mk]
  congr 1
  exact congrArg (fun f ↦ MvPolynomial.map f p)
    (RingHom.ext fun r ↦ (IsScalarTower.algebraMap_apply R S T r).symm)

theorem projBaseChangeMapOfEq_comp_projBaseChangeMap
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) T))
    (hIH : baseChangeHomIdeal I T = H)
    (hJH : baseChangeHomIdeal (baseChangeHomIdeal I S) T = H) :
    projBaseChangeMapOfEq (baseChangeHomIdeal I S) H hJH ≫ projBaseChangeMap I S =
      projBaseChangeMapOfEq I H hIH := by
  rw [← projBaseChangeMapOfEq_refl I]
  exact projBaseChangeMapOfEq_comp I (baseChangeHomIdeal I S) H rfl hJH hIH

/-- `Proj I.quotientGrading` is separated over `ℤ`, hence has affine diagonal, so the intersection
of any two affine opens is affine. -/
lemma isAffineHom_diagonal_proj
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)) :
    IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from (Proj I.quotientGrading))) := by
  have _ : IsSeparated (Limits.terminal.from (Proj I.quotientGrading)) := by
    rw [← Limits.terminal.comp_from (Proj I.quotientGrading ↘ Spec (.of R))]
    infer_instance
  infer_instance

end ProjBaseChange

/-! ### 2. Spreading Out Elements, Equalities, Units, and `AlgEquiv`s over `Subalgebra ℤ K` -/

section RingSpreading

variable {K : Type u} [Field K]

/-- For an integral domain `R` injecting into a field `K` and any `R`-module `M`, an element
`a ∈ M` maps to `0` in `K ⊗[R] M` if and only if some nonzero `r ∈ R` annihilates `a`. -/
lemma exists_ne_zero_smul_eq_zero_of_one_tmul_eq_zero {R M : Type u} [CommRing R] [IsDomain R]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) [AddCommGroup M] [Module R M]
    {a : M} (ha : (1 : K) ⊗ₜ[R] a = 0) :
    ∃ r : R, r ≠ 0 ∧ r • a = 0 := by
  let L := FractionRing R
  let iLK : L →+* K := IsFractionRing.lift hinj
  let _ : Algebra L K := iLK.toAlgebra
  have _ : IsScalarTower R L K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = iLK (algebraMap R L r)
    exact (IsFractionRing.lift_algebraMap hinj r).symm
  let e : K ⊗[L] (L ⊗[R] M) ≃ₗ[K] K ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R L K K M
  have h1 : (1 : K) ⊗ₜ[L] ((1 : L) ⊗ₜ[R] a) = 0 := by
    apply e.injective
    simp [e, ha]
  have hinjL : LinearMap.ker (Algebra.linearMap L K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap L K).injective
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap L K).exists_leftInverse_of_injective hinjL
  have hφ1 : φ (1 : K) = (1 : L) := by
    have h := LinearMap.congr_fun hφ (1 : L)
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply, map_one] using h
  have hL0 : (1 : L) ⊗ₜ[R] a = 0 := by
    have h2 := congrArg (fun z ↦ TensorProduct.lid L (L ⊗[R] M) (LinearMap.rTensor (L ⊗[R] M) φ z))
      h1
    simpa only [map_zero, LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul] using h2
  have hloc : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R L M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors R) L
  have h0 : TensorProduct.mk R L M 1 a = TensorProduct.mk R L M 1 0 := by
    simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using hL0
  obtain ⟨⟨r, hr⟩, hrm⟩ :=
    (IsLocalizedModule.eq_iff_exists (nonZeroDivisors R) (TensorProduct.mk R L M 1)).mp h0
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr,
    by simpa only [Submonoid.smul_def, smul_zero] using hrm⟩

private lemma subalgebra_fg_range_of_finiteType (R : Type u) [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R] : (IsScalarTower.toAlgHom ℤ R K).range.FG := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType ℤ R›.out
  refine ⟨s.image (algebraMap R K), ?_⟩
  have h1 : Algebra.adjoin ℤ ((s.image (algebraMap R K) : Finset K) : Set K) =
      (Algebra.adjoin ℤ (s : Set R)).map (IsScalarTower.toAlgHom ℤ R K) := by
    rw [Finset.coe_image, AlgHom.map_adjoin]
    rfl
  rw [h1, hs, Algebra.map_top]

/-- Package a finitely generated `ℤ`-subalgebra `S ≤ K` containing the image of `R → K` as an
abstract finite-type `ℤ`-algebra `R'` extending `R` inside `K`. -/
lemma exists_finiteType_of_subalgebra_le {R : Type u} [CommRing R] [Algebra R K]
    (S : Subalgebra ℤ K) (hS : S.FG)
    (hRS : (IsScalarTower.toAlgHom ℤ R K).range ≤ S) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ x : K, x ∈ S → ∃ y : R', algebraMap R' K y = x := by
  let f : R →+* S :=
    { toFun := fun r ↦ ⟨algebraMap R K r, hRS ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let _ : Algebra R S := f.toAlgebra
  have _ : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance,
    Subtype.val_injective, ⟨S.fg_top.mpr hS⟩, fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Join two finite-type `ℤ`-algebras `R₁, R₂` extending `R` inside `K` into a common finite-type
`ℤ`-algebra `R₃` inside `K`. -/
lemma exists_finiteType_join {R R₁ R₂ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂]
    [Algebra R R₁] [Algebra R₁ K] [Algebra R K] [IsScalarTower R R₁ K]
    [Algebra R R₂] [Algebra R₂ K] [IsScalarTower R R₂ K]
    [Algebra.FiniteType ℤ R₁] [Algebra.FiniteType ℤ R₂] :
    ∃ (R₃ : Type u) (_ : CommRing R₃) (_ : Algebra R R₃) (_ : Algebra R₁ R₃) (_ : Algebra R₂ R₃)
      (_ : Algebra R₃ K) (_ : IsScalarTower R R₁ R₃) (_ : IsScalarTower R R₂ R₃)
      (_ : IsScalarTower R R₃ K) (_ : IsScalarTower R₁ R₃ K) (_ : IsScalarTower R₂ R₃ K),
      Function.Injective (algebraMap R₃ K) ∧ Algebra.FiniteType ℤ R₃ := by
  let S₁ : Subalgebra ℤ K := (IsScalarTower.toAlgHom ℤ R₁ K).range
  let S₂ : Subalgebra ℤ K := (IsScalarTower.toAlgHom ℤ R₂ K).range
  let S₃ : Subalgebra ℤ K := S₁ ⊔ S₂
  have hS₃ : S₃.FG :=
    (subalgebra_fg_range_of_finiteType R₁).sup (subalgebra_fg_range_of_finiteType R₂)
  have h₁₃ : S₁ ≤ S₃ := le_sup_left
  have h₂₃ : S₂ ≤ S₃ := le_sup_right
  let f₁ : R₁ →+* S₃ :=
    { toFun := fun x ↦ ⟨algebraMap R₁ K x, h₁₃ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let f₂ : R₂ →+* S₃ :=
    { toFun := fun x ↦ ⟨algebraMap R₂ K x, h₂₃ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let fR : R →+* S₃ := f₁.comp (algebraMap R R₁)
  let _ : Algebra R S₃ := fR.toAlgebra
  let _ : Algebra R₁ S₃ := f₁.toAlgebra
  let _ : Algebra R₂ S₃ := f₂.toAlgebra
  have _ : IsScalarTower R R₁ S₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R R₂ S₃ := IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext <| by
    change algebraMap R₁ K (algebraMap R R₁ r) = algebraMap R₂ K (algebraMap R R₂ r)
    rw [← IsScalarTower.algebraMap_apply R R₁ K, ← IsScalarTower.algebraMap_apply R R₂ K]
  have _ : IsScalarTower R S₃ K := IsScalarTower.of_algebraMap_eq fun r ↦
    IsScalarTower.algebraMap_apply R R₁ K r
  have _ : IsScalarTower R₁ S₃ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R₂ S₃ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨S₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Subtype.val_injective, ⟨S₃.fg_top.mpr hS₃⟩⟩

private lemma exists_finiteType_join_subalgebra {R : Type u} [CommRing R] [Algebra R K]
    {ι : Type*} (R' : ι → Type u) [∀ i, CommRing (R' i)] [∀ i, Algebra R (R' i)]
    [∀ i, Algebra (R' i) K] [∀ i, IsScalarTower R (R' i) K]
    (A : Subalgebra ℤ K) (hA : A.FG)
    (hRA : (IsScalarTower.toAlgHom ℤ R K).range ≤ A)
    (hiA : ∀ i, (IsScalarTower.toAlgHom ℤ (R' i) K).range ≤ A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : ∀ i, Algebra (R' i) S)
      (_ : Algebra S K) (_ : ∀ i, IsScalarTower R (R' i) S)
      (_ : IsScalarTower R S K) (_ : ∀ i, IsScalarTower (R' i) S K),
      Function.Injective (algebraMap S K) ∧ Algebra.FiniteType ℤ S := by
  let fR : R →+* A :=
    { toFun := fun r ↦ ⟨algebraMap R K r, hRA ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let f (i : ι) : R' i →+* A :=
    { toFun := fun x ↦ ⟨algebraMap (R' i) K x, hiA i ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  let instR : Algebra R A := fR.toAlgebra
  let instRi : ∀ i, Algebra (R' i) A := fun i ↦ (f i).toAlgebra
  have hT1 : ∀ i, IsScalarTower R (R' i) A := fun i ↦
    IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply R (R' i) K r)
  have hT2 : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT3 : ∀ i, IsScalarTower (R' i) A K := fun i ↦ IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨A, inferInstance, instR, instRi, inferInstance, hT1, hT2, hT3,
    Subtype.val_injective, ⟨A.fg_top.mpr hA⟩⟩

/-- Join a finite family of finite-type `ℤ`-algebras extending `R` inside `K` into a single
finite-type `ℤ`-algebra `S` inside `K`. -/
lemma exists_finiteType_join_finite {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R] {ι : Type*} [Finite ι]
    (R' : ι → Type u) [∀ i, CommRing (R' i)] [∀ i, Algebra R (R' i)] [∀ i, Algebra (R' i) K]
    [∀ i, IsScalarTower R (R' i) K] [∀ i, Algebra.FiniteType ℤ (R' i)] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : ∀ i, Algebra (R' i) S)
      (_ : Algebra S K) (_ : ∀ i, IsScalarTower R (R' i) S)
      (_ : IsScalarTower R S K) (_ : ∀ i, IsScalarTower (R' i) S K),
      Function.Injective (algebraMap S K) ∧ Algebra.FiniteType ℤ S := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨sR, hsR⟩ := subalgebra_fg_range_of_finiteType (K := K) R
  have hRi (i : ι) : ∃ s : Finset K,
      Algebra.adjoin ℤ (s : Set K) = (IsScalarTower.toAlgHom ℤ (R' i) K).range :=
    subalgebra_fg_range_of_finiteType (K := K) (R' i)
  choose sRi hsRi using hRi
  let S : Finset K := sR ∪ Finset.univ.biUnion sRi
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ (S : Set K)
  have hRA : (IsScalarTower.toAlgHom ℤ R K).range ≤ A := by
    rw [← hsR]
    exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hiA (i : ι) : (IsScalarTower.toAlgHom ℤ (R' i) K).range ≤ A := by
    rw [← hsRi i]
    exact Algebra.adjoin_mono (Finset.coe_subset.mpr
      ((Finset.subset_biUnion_of_mem sRi (Finset.mem_univ i)).trans Finset.subset_union_right))
  exact exists_finiteType_join_subalgebra (K := K) (R := R) R' A ⟨S, rfl⟩ hRA hiA

/-- Lift a single element of `K ⊗[R] M` to `R' ⊗[R] M` for a finite-type `R'` over `R` in `K`. -/
lemma exists_finiteType_lift_tmul {R : Type u} [CommRing R] [Algebra R K] [Algebra.FiniteType ℤ R]
    {M : Type u} [AddCommGroup M] [Module R M] (x : K ⊗[R] M) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∃ x' : R' ⊗[R] M,
          LinearMap.rTensor M (IsScalarTower.toAlgHom R R' K).toLinearMap x' = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c m =>
    let S : Subalgebra ℤ K :=
      (IsScalarTower.toAlgHom ℤ R K).range ⊔ Algebra.adjoin ℤ ({c} : Set K)
    have hS : S.FG := (subalgebra_fg_range_of_finiteType R).sup
      (by simpa using Subalgebra.fg_adjoin_finset (R := ℤ) {c})
    have hcS : Algebra.adjoin ℤ ({c} : Set K) ≤ S := le_sup_right
    obtain ⟨R', _, _, _, _, hR'_inj, hR'_ft, hmem⟩ :=
      exists_finiteType_of_subalgebra_le (R := R) S hS le_sup_left
    obtain ⟨c', hc'⟩ := hmem c (hcS (Algebra.subset_adjoin (Set.mem_singleton c)))
    refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hR'_inj, hR'_ft,
      c' ⊗ₜ[R] m, ?_⟩
    simp [hc']
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨R₁, _, _, _, _, _, hR₁_ft, x₁', hx₁'⟩ := ih₁
    obtain ⟨R₂, _, _, _, _, _, hR₂_ft, x₂', hx₂'⟩ := ih₂
    obtain ⟨R₃, _, _, _, _, _, _, _, _, _, _, hR₃_inj, hR₃_ft⟩ :=
      exists_finiteType_join (K := K) (R := R) (R₁ := R₁) (R₂ := R₂)
    let i₁ : R₁ →ₗ[R] R₃ := (IsScalarTower.toAlgHom R R₁ R₃).toLinearMap
    let i₂ : R₂ →ₗ[R] R₃ := (IsScalarTower.toAlgHom R R₂ R₃).toLinearMap
    refine ⟨R₃, inferInstance, inferInstance, inferInstance, inferInstance, hR₃_inj, hR₃_ft,
      LinearMap.rTensor M i₁ x₁' + LinearMap.rTensor M i₂ x₂', ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hc₁ : (IsScalarTower.toAlgHom R R₃ K).toLinearMap.comp i₁ =
        (IsScalarTower.toAlgHom R R₁ K).toLinearMap := by
      ext r
      exact (IsScalarTower.algebraMap_apply R₁ R₃ K r).symm
    have hc₂ : (IsScalarTower.toAlgHom R R₃ K).toLinearMap.comp i₂ =
        (IsScalarTower.toAlgHom R R₂ K).toLinearMap := by
      ext r
      exact (IsScalarTower.algebraMap_apply R₂ R₃ K r).symm
    rw [hc₁, hc₂, hx₁', hx₂']

/-- Lift a finite family of elements in `K ⊗[R] (M i)` simultaneously to a single finite-type `R'`
over `R` inside `K`. -/
lemma exists_finiteType_lift_tmul_finite {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R] {ι : Type*} [Finite ι]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (x : ∀ i, K ⊗[R] M i) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i, ∃ x' : R' ⊗[R] M i,
          LinearMap.rTensor (M i) (IsScalarTower.toAlgHom R R' K).toLinearMap x' = x i := by
  have hsingle (i : ι) := exists_finiteType_lift_tmul (R := R) (x i)
  choose R_i c_i aR_i aK_i t_i _ ft_i x_i hx_i using hsingle
  obtain ⟨S, _, _, _, _, _, _, _, hS_inj, hS_ft⟩ :=
    exists_finiteType_join_finite (K := K) (R := R) R_i
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, hS_inj, hS_ft, fun i ↦ ?_⟩
  let inc : R_i i →ₗ[R] S := (IsScalarTower.toAlgHom R (R_i i) S).toLinearMap
  refine ⟨LinearMap.rTensor (M i) inc (x_i i), ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hc : (IsScalarTower.toAlgHom R S K).toLinearMap.comp inc =
      (IsScalarTower.toAlgHom R (R_i i) K).toLinearMap := by
    ext r
    exact (IsScalarTower.algebraMap_apply (R_i i) S K r).symm
  rw [hc, hx_i i]

/-- Annihilate a finite family of elements `a i ∈ M i` that map to `0` in `K ⊗[R] M i` by passing
to a finite-type `ℤ`-algebra `R'` extending `R` inside `K`. -/
lemma exists_finiteType_one_tmul_eq_zero_finite {R : Type u} [CommRing R] [Algebra R K]
    (hR_inj : Function.Injective (algebraMap R K)) [Algebra.FiniteType ℤ R]
    {ι : Type*} [Finite ι] {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (a : ∀ i, M i) (ha : ∀ i, (1 : K) ⊗ₜ[R] a i = 0) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i, (1 : R') ⊗ₜ[R] a i = 0 := by
  classical
  have _ : IsDomain R := Function.Injective.isDomain (algebraMap R K) hR_inj
  have hne (i : ι) := exists_ne_zero_smul_eq_zero_of_one_tmul_eq_zero
    (K := K) (R := R) hR_inj (ha i)
  choose r hr0 hrm using hne
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Finset K := Finset.univ.image fun i ↦ (algebraMap R K (r i))⁻¹
  let S : Subalgebra ℤ K :=
    (IsScalarTower.toAlgHom ℤ R K).range ⊔ Algebra.adjoin ℤ (s : Set K)
  have hS : S.FG :=
    (subalgebra_fg_range_of_finiteType R).sup (Subalgebra.fg_adjoin_finset s)
  have hsS : Algebra.adjoin ℤ (s : Set K) ≤ S := le_sup_right
  obtain ⟨R', _, _, _, _, hR'_inj, hR'_ft, hmem⟩ :=
    exists_finiteType_of_subalgebra_le (R := R) S hS le_sup_left
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hR'_inj, hR'_ft,
    fun i ↦ ?_⟩
  obtain ⟨rinv, hrinv⟩ := hmem (algebraMap R K (r i))⁻¹
    (hsS (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hrK : algebraMap R K (r i) ≠ 0 := (map_ne_zero_iff (algebraMap R K) hR_inj).mpr (hr0 i)
  have hmul : rinv * algebraMap R R' (r i) = 1 := hR'_inj <| by
    rw [map_mul, map_one, hrinv, ← IsScalarTower.algebraMap_apply R R' K, inv_mul_cancel₀ hrK]
  calc (1 : R') ⊗ₜ[R] a i
      = (rinv * algebraMap R R' (r i)) ⊗ₜ[R] a i := by rw [hmul]
    _ = (r i • rinv) ⊗ₜ[R] a i := by rw [Algebra.smul_def, mul_comm]
    _ = rinv ⊗ₜ[R] (r i • a i) := TensorProduct.smul_tmul _ _ _
    _ = 0 := by rw [hrm i, TensorProduct.tmul_zero]

private lemma one_tmul_algebraMap_eq
    {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B] (r : R) :
    (1 : S) ⊗ₜ[R] algebraMap R B r = algebraMap S (S ⊗[R] B) (algebraMap R S r) := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private lemma cancelBaseChange_one_tmul
    {R S T B : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing B]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R B]
    (z : S ⊗[R] B) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T B ((1 : T) ⊗ₜ[S] z) =
      Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B) z := by
  induction z using TensorProduct.inductionOn with
  | tmul r b =>
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb => simp [TensorProduct.tmul_add, map_add, ha, hb]

private lemma tensorMap_eq_zero_of_one_tmul_eq_zero
    {R S T B : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing B]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R B]
    {z : S ⊗[R] B} (hz : (1 : T) ⊗ₜ[S] z = 0) :
    Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B) z = 0 := by
  have h := congrArg (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T B) hz
  rwa [map_zero, cancelBaseChange_one_tmul] at h

private lemma one_tmul_eq_zero_of_tensorMap_eq_zero
    {R S T B : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing B]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R B]
    {z : S ⊗[R] B} (hz : Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B) z = 0) :
    (1 : T) ⊗ₜ[S] z = 0 := by
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T B).injective
  rw [map_zero, cancelBaseChange_one_tmul, hz]

private lemma tensorMap_comp_tensorMap
    {R S T U B : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing B]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra T U] [Algebra S U] [Algebra R U]
    [IsScalarTower S T U] [IsScalarTower R T U] [IsScalarTower R S U] [Algebra R B]
    (z : S ⊗[R] B) :
    Algebra.TensorProduct.map (Algebra.ofId T U) (AlgHom.id R B)
        (Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B) z) =
      Algebra.TensorProduct.map (Algebra.ofId S U) (AlgHom.id R B) z := by
  induction z using TensorProduct.inductionOn with
  | tmul s b => simp [Algebra.TensorProduct.map_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma exists_finiteType_algHom {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R] {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] [Algebra.FinitePresentation R B₁]
    (f : (K ⊗[R] B₁) →ₐ[K] (K ⊗[R] B₂)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∃ φ : (R' ⊗[R] B₁) →ₐ[R'] (R' ⊗[R] B₂),
          ∀ z : R' ⊗[R] B₁,
            Algebra.TensorProduct.map (Algebra.ofId R' K) (AlgHom.id R B₂) (φ z) =
              f (Algebra.TensorProduct.map (Algebra.ofId R' K) (AlgHom.id R B₁) z) := by
  classical
  obtain ⟨n, I, e₁, F, hF⟩ := Algebra.FinitePresentation.iff.mp ‹Algebra.FinitePresentation R B₁›
  let g : Fin n → B₁ := fun i ↦ e₁ (Ideal.Quotient.mk I (MvPolynomial.X i))
  obtain ⟨R₁, _, _, _, _, hR₁_inj, hR₁_ft, hlift⟩ := exists_finiteType_lift_tmul_finite (R := R)
    (M := fun _ : Fin n ↦ B₂) (fun i ↦ f (1 ⊗ₜ[R] g i))
  choose y hy using hlift
  let map₁K : R₁ ⊗[R] B₂ →ₐ[R₁] K ⊗[R] B₂ :=
    Algebra.TensorProduct.map (Algebra.ofId R₁ K) (AlgHom.id R B₂)
  have hmap₁K_eq (z : R₁ ⊗[R] B₂) :
      map₁K z = LinearMap.rTensor B₂ (IsScalarTower.toAlgHom R R₁ K).toLinearMap z := by
    induction z using TensorProduct.inductionOn with
    | tmul r b => rfl
    | add a b ha hb => simp [map_add, ha, hb]
  let φ₀ : MvPolynomial (Fin n) R₁ →ₐ[R₁] R₁ ⊗[R] B₂ := MvPolynomial.aeval y
  have hφ₀_K (p : MvPolynomial (Fin n) R) :
      map₁K (φ₀ (MvPolynomial.map (algebraMap R R₁) p)) =
        f (1 ⊗ₜ[R] e₁ (Ideal.Quotient.mk I p)) := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h1 : MvPolynomial.map (algebraMap R R₁) (MvPolynomial.C r) =
          algebraMap R₁ (MvPolynomial (Fin n) R₁) (algebraMap R R₁ r) := by
        rw [MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
      have hC : Ideal.Quotient.mk I (MvPolynomial.C r) = algebraMap R _ r := rfl
      rw [h1, AlgHom.commutes, AlgHom.commutes, hC, e₁.commutes, one_tmul_algebraMap_eq,
        AlgHom.commutes, IsScalarTower.algebraMap_apply R₁ K (K ⊗[R] B₂),
        ← IsScalarTower.algebraMap_apply R R₁ K]
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | mul_X p i hp =>
      have hstep : map₁K (φ₀ (MvPolynomial.map (algebraMap R R₁) (p * MvPolynomial.X i))) =
          map₁K (φ₀ (MvPolynomial.map (algebraMap R R₁) p)) * map₁K (y i) := by
        simp only [map_mul, MvPolynomial.map_X, φ₀, MvPolynomial.aeval_X]
      rw [hstep, hp, hmap₁K_eq, hy i, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp [g]
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, hrel⟩ :=
    exists_finiteType_one_tmul_eq_zero_finite (R := R₁) hR₁_inj
      (M := fun _ : F ↦ R₁ ⊗[R] B₂)
      (fun p ↦ φ₀ (MvPolynomial.map (algebraMap R R₁) p.1)) (fun ⟨p, hp⟩ ↦ by
        refine one_tmul_eq_zero_of_tensorMap_eq_zero ?_
        change map₁K (φ₀ (MvPolynomial.map (algebraMap R R₁) p)) = 0
        rw [hφ₀_K]
        have hpI : p ∈ I := hF ▸ Ideal.subset_span hp
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hpI, map_zero, TensorProduct.tmul_zero, map_zero])
  let _ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  have _ : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R R₂ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap R₂ K (algebraMap R₁ R₂ (algebraMap R R₁ r))
    rw [← IsScalarTower.algebraMap_apply R₁ R₂ K, ← IsScalarTower.algebraMap_apply R R₁ K]
  let map₁₂ : R₁ ⊗[R] B₂ →ₐ[R₁] R₂ ⊗[R] B₂ :=
    Algebra.TensorProduct.map (Algebra.ofId R₁ R₂) (AlgHom.id R B₂)
  let φ_poly : MvPolynomial (Fin n) R →ₐ[R] R₂ ⊗[R] B₂ :=
    ((map₁₂.comp φ₀).restrictScalars R).comp (MvPolynomial.mapAlgHom (Algebra.ofId R R₁))
  have hφ_ker : ∀ p ∈ I, φ_poly p = 0 := by
    intro p hp
    rw [← hF] at hp
    refine Submodule.span_induction (fun x hx ↦ ?_) (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    change map₁₂ (φ₀ (MvPolynomial.map (algebraMap R R₁) x)) = 0
    exact tensorMap_eq_zero_of_one_tmul_eq_zero (hrel ⟨x, hx⟩)
  let φ_B₁ : B₁ →ₐ[R] R₂ ⊗[R] B₂ := (Ideal.Quotient.liftₐ I φ_poly hφ_ker).comp e₁.symm.toAlgHom
  let φ : R₂ ⊗[R] B₁ →ₐ[R₂] R₂ ⊗[R] B₂ :=
    Algebra.TensorProduct.lift (Algebra.ofId R₂ (R₂ ⊗[R] B₂)) φ_B₁ fun _ _ ↦ Commute.all _ _
  refine ⟨R₂, inferInstance, inferInstance, inferInstance, inferInstance, hR₂_inj, hR₂_ft,
    φ, fun z ↦ ?_⟩
  let map₂K_B₂ := Algebra.TensorProduct.map (Algebra.ofId R₂ K) (AlgHom.id R B₂)
  let map₂K_B₁ := Algebra.TensorProduct.map (Algebra.ofId R₂ K) (AlgHom.id R B₁)
  induction z using TensorProduct.inductionOn with
  | tmul r b =>
    obtain ⟨p, rfl⟩ := (e₁.surjective.comp Ideal.Quotient.mk_surjective) b
    dsimp only [Function.comp_apply]
    have hφ_tmul : φ (r ⊗ₜ[R] e₁ (Ideal.Quotient.mk I p)) =
        (r ⊗ₜ[R] (1 : B₂)) * map₁₂ (φ₀ (MvPolynomial.map (algebraMap R R₁) p)) := by
      dsimp only [φ, φ_B₁]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
        Algebra.TensorProduct.algebraMap_apply, AlgHom.coe_comp, Function.comp_apply,
        AlgEquiv.coe_toAlgHom, e₁.symm_apply_apply]
      rfl
    rw [hφ_tmul, map_mul]
    have h2 : map₂K_B₂ (map₁₂ (φ₀ (MvPolynomial.map (algebraMap R R₁) p))) =
        f (1 ⊗ₜ[R] e₁ (Ideal.Quotient.mk I p)) := by
      dsimp only [map₂K_B₂, map₁₂]
      rw [tensorMap_comp_tensorMap]
      exact hφ₀_K p
    rw [h2]
    have h1 : map₂K_B₂ (r ⊗ₜ[R] (1 : B₂)) = algebraMap K (K ⊗[R] B₂) (algebraMap R₂ K r) := by
      simp [map₂K_B₂, Algebra.TensorProduct.algebraMap_apply]
    rw [h1, ← AlgHom.commutes f, ← map_mul]
    congr 1
    simp [Algebra.TensorProduct.algebraMap_apply]
  | add a b ha hb => simp [map_add, ha, hb]

private noncomputable def baseChangeTensorAlgHom
    {R S T B₁ B₂ : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing B₁] [CommRing B₂]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R B₁] [Algebra R B₂]
    (φ : (S ⊗[R] B₁) →ₐ[S] (S ⊗[R] B₂)) :
    (T ⊗[R] B₁) →ₐ[T] (T ⊗[R] B₂) :=
  Algebra.TensorProduct.lift (Algebra.ofId T (T ⊗[R] B₂))
    (((Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B₂)).restrictScalars R).comp
      ((φ.restrictScalars R).comp Algebra.TensorProduct.includeRight))
    fun _ _ ↦ Commute.all _ _

private lemma baseChangeTensorAlgHom_map
    {R S T B₁ B₂ : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing B₁] [CommRing B₂]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R B₁] [Algebra R B₂]
    (φ : (S ⊗[R] B₁) →ₐ[S] (S ⊗[R] B₂)) (z : S ⊗[R] B₁) :
    baseChangeTensorAlgHom (T := T) φ
        (Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B₁) z) =
      Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B₂) (φ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    have hφ : φ (s ⊗ₜ[R] b) = algebraMap S (S ⊗[R] B₂) s * φ (1 ⊗ₜ[R] b) := by
      rw [← AlgHom.commutes φ s, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self,
        RingHom.id_apply]
    rw [hφ]
    simp [baseChangeTensorAlgHom, Algebra.TensorProduct.algebraMap_apply]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma baseChangeTensorAlgHom_lift_compat
    {R S T U B₁ B₂ : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing B₁] [CommRing B₂]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra T U] [Algebra S U] [Algebra R U]
    [IsScalarTower S T U] [IsScalarTower R T U] [IsScalarTower R S U]
    [Algebra R B₁] [Algebra R B₂]
    (φ : (S ⊗[R] B₁) →ₐ[S] (S ⊗[R] B₂)) (f : (U ⊗[R] B₁) →ₐ[U] (U ⊗[R] B₂))
    (hφ : ∀ z : S ⊗[R] B₁,
      Algebra.TensorProduct.map (Algebra.ofId S U) (AlgHom.id R B₂) (φ z) =
        f (Algebra.TensorProduct.map (Algebra.ofId S U) (AlgHom.id R B₁) z))
    (z : T ⊗[R] B₁) :
    Algebra.TensorProduct.map (Algebra.ofId T U) (AlgHom.id R B₂)
        (baseChangeTensorAlgHom (T := T) φ z) =
      f (Algebra.TensorProduct.map (Algebra.ofId T U) (AlgHom.id R B₁) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t b =>
    have h1 : baseChangeTensorAlgHom (T := T) φ (t ⊗ₜ[R] b) =
        algebraMap T (T ⊗[R] B₂) t *
          Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B₂) (φ (1 ⊗ₜ[R] b)) := by
      simp [baseChangeTensorAlgHom, Algebra.TensorProduct.algebraMap_apply]
    rw [h1, map_mul, tensorMap_comp_tensorMap, hφ, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply]
    have h2 : Algebra.TensorProduct.map (Algebra.ofId T U) (AlgHom.id R B₂)
        (algebraMap T (T ⊗[R] B₂) t) = algebraMap U (U ⊗[R] B₂) (algebraMap T U t) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [h2, ← AlgHom.commutes f, ← map_mul]
    congr 1
    simp [Algebra.TensorProduct.algebraMap_apply]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma baseChangeTensorAlgHom_comp_eq_id
    {R S T U B₁ B₂ : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing B₁] [CommRing B₂]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra T U] [Algebra S U] [Algebra R U]
    [IsScalarTower S T U] [IsScalarTower R T U] [IsScalarTower R S U]
    [Algebra R B₁] [Algebra R B₂]
    (φ : (S ⊗[R] B₁) →ₐ[S] (S ⊗[R] B₂)) (ψ : (S ⊗[R] B₂) →ₐ[S] (S ⊗[R] B₁))
    (hT : baseChangeTensorAlgHom (T := T) (ψ.comp φ) =
      baseChangeTensorAlgHom (T := T) (AlgHom.id S (S ⊗[R] B₁))) :
    (baseChangeTensorAlgHom (T := U) ψ).comp (baseChangeTensorAlgHom (T := U) φ) =
      AlgHom.id U (U ⊗[R] B₁) := by
  apply Algebra.TensorProduct.ext (by ext)
  apply AlgHom.ext fun b ↦ ?_
  change baseChangeTensorAlgHom (T := U) ψ (baseChangeTensorAlgHom (T := U) φ ((1 : U) ⊗ₜ[R] b)) =
    (1 : U) ⊗ₜ[R] b
  have h1 : ((1 : U) ⊗ₜ[R] b) =
      Algebra.TensorProduct.map (Algebra.ofId S U) (AlgHom.id R B₁) ((1 : S) ⊗ₜ[R] b) := by
    simp
  conv_lhs => rw [h1]
  rw [baseChangeTensorAlgHom_map, baseChangeTensorAlgHom_map, ← tensorMap_comp_tensorMap (T := T)]
  have hstep := congrArg (fun F ↦ F ((1 : T) ⊗ₜ[R] b)) hT
  have hL : baseChangeTensorAlgHom (T := T) (ψ.comp φ) ((1 : T) ⊗ₜ[R] b) =
      Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id R B₁) (ψ (φ (1 ⊗ₜ[R] b))) := by
    simpa using baseChangeTensorAlgHom_map (T := T) (ψ.comp φ) ((1 : S) ⊗ₜ[R] b)
  have hR : baseChangeTensorAlgHom (T := T) (AlgHom.id S (S ⊗[R] B₁)) ((1 : T) ⊗ₜ[R] b) =
      (1 : T) ⊗ₜ[R] b := by
    simpa using baseChangeTensorAlgHom_map (T := T) (AlgHom.id S (S ⊗[R] B₁)) ((1 : S) ⊗ₜ[R] b)
  rw [hL, hR] at hstep
  rw [hstep]
  simp

private lemma exists_finiteType_algHom_eq {R R₁ : Type u} [CommRing R] [CommRing R₁]
    [Algebra R R₁] [Algebra R₁ K] [Algebra R K] [IsScalarTower R R₁ K]
    (hR₁_inj : Function.Injective (algebraMap R₁ K)) [Algebra.FiniteType ℤ R₁]
    {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] [Algebra R B₁] [Algebra R B₂]
    [Algebra.FiniteType R B₁]
    (φ ψ : (R₁ ⊗[R] B₁) →ₐ[R₁] (R₁ ⊗[R] B₂))
    (heq : ∀ z : R₁ ⊗[R] B₁,
      Algebra.TensorProduct.map (Algebra.ofId R₁ K) (AlgHom.id R B₂) (φ z) =
        Algebra.TensorProduct.map (Algebra.ofId R₁ K) (AlgHom.id R B₂) (ψ z)) :
    ∃ (R₂ : Type u) (_ : CommRing R₂) (_ : Algebra R₁ R₂) (_ : Algebra R R₂) (_ : Algebra R₂ K)
      (_ : IsScalarTower R R₁ R₂) (_ : IsScalarTower R₁ R₂ K) (_ : IsScalarTower R R₂ K),
      Function.Injective (algebraMap R₂ K) ∧ Algebra.FiniteType ℤ R₂ ∧
        baseChangeTensorAlgHom (T := R₂) φ = baseChangeTensorAlgHom (T := R₂) ψ := by
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType R B₁›.out
  obtain ⟨R₂, _, _, _, _, hR₂_inj, hR₂_ft, hvan⟩ :=
    exists_finiteType_one_tmul_eq_zero_finite (R := R₁) hR₁_inj
      (M := fun _ : s ↦ R₁ ⊗[R] B₂) (fun x ↦ φ (1 ⊗ₜ[R] x.1) - ψ (1 ⊗ₜ[R] x.1)) (fun x ↦ by
        refine one_tmul_eq_zero_of_tensorMap_eq_zero ?_
        rw [map_sub, heq, sub_self])
  let _ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  have _ : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R R₂ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap R₂ K (algebraMap R₁ R₂ (algebraMap R R₁ r))
    rw [← IsScalarTower.algebraMap_apply R₁ R₂ K, ← IsScalarTower.algebraMap_apply R R₁ K]
  refine ⟨R₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hR₂_inj, hR₂_ft, ?_⟩
  apply Algebra.TensorProduct.ext (by ext)
  apply AlgHom.ext fun b ↦ ?_
  have hb : b ∈ Algebra.adjoin R (s : Set B₁) := hs.symm ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ ?_)
    (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
    (fun x y _ _ hx hy ↦ by
      change baseChangeTensorAlgHom (T := R₂) φ (1 ⊗ₜ[R] x) =
        baseChangeTensorAlgHom (T := R₂) ψ (1 ⊗ₜ[R] x) at hx
      change baseChangeTensorAlgHom (T := R₂) φ (1 ⊗ₜ[R] y) =
        baseChangeTensorAlgHom (T := R₂) ψ (1 ⊗ₜ[R] y) at hy
      have hmul : (1 : R₂) ⊗ₜ[R] (x * y) = ((1 : R₂) ⊗ₜ[R] x) * ((1 : R₂) ⊗ₜ[R] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      change baseChangeTensorAlgHom (T := R₂) φ (1 ⊗ₜ[R] (x * y)) =
        baseChangeTensorAlgHom (T := R₂) ψ (1 ⊗ₜ[R] (x * y))
      rw [hmul, map_mul, map_mul, hx, hy]) hb
  · have h0 := tensorMap_eq_zero_of_one_tmul_eq_zero (hvan ⟨x, hx⟩)
    rw [map_sub, sub_eq_zero] at h0
    change baseChangeTensorAlgHom (T := R₂) φ ((1 : R₂) ⊗ₜ[R] x) =
      baseChangeTensorAlgHom (T := R₂) ψ ((1 : R₂) ⊗ₜ[R] x)
    have h1 : ((1 : R₂) ⊗ₜ[R] x) =
        Algebra.TensorProduct.map (Algebra.ofId R₁ R₂) (AlgHom.id R B₁) ((1 : R₁) ⊗ₜ[R] x) := by
      simp
    rw [h1, baseChangeTensorAlgHom_map, baseChangeTensorAlgHom_map, h0]
  · change baseChangeTensorAlgHom (T := R₂) φ (1 ⊗ₜ[R] algebraMap R B₁ r) =
      baseChangeTensorAlgHom (T := R₂) ψ (1 ⊗ₜ[R] algebraMap R B₁ r)
    rw [one_tmul_algebraMap_eq, AlgHom.commutes, AlgHom.commutes]

/-- **Spreading out `AlgEquiv`s**: if `B₁, B₂` are finitely presented `R`-algebras (for `R` of
finite type over `ℤ` in `K`) with a `K`-algebra equivalence `K ⊗[R] B₁ ≃ₐ[K] K ⊗[R] B₂`, then
there exists a finite-type `ℤ`-algebra `R'` extending `R` inside `K` such that
`R' ⊗[R] B₁ ≃ₐ[R'] R' ⊗[R] B₂`. -/
theorem exists_finiteType_algEquiv {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R] {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂]
    [Algebra.FinitePresentation R B₁] [Algebra.FinitePresentation R B₂]
    (e : (K ⊗[R] B₁) ≃ₐ[K] (K ⊗[R] B₂)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        Nonempty ((R' ⊗[R] B₁) ≃ₐ[R'] (R' ⊗[R] B₂)) := by
  obtain ⟨R₁a, _, _, _, _, _, _, φa, hφa⟩ := exists_finiteType_algHom (R := R) e.toAlgHom
  obtain ⟨R₁b, _, _, _, _, _, _, ψb, hψb⟩ := exists_finiteType_algHom (R := R) e.symm.toAlgHom
  obtain ⟨R₁, _, _, _, _, _, _, _, _, _, _, hR₁_inj, hR₁_ft⟩ :=
    exists_finiteType_join (K := K) (R := R) (R₁ := R₁a) (R₂ := R₁b)
  let φ₁ : (R₁ ⊗[R] B₁) →ₐ[R₁] (R₁ ⊗[R] B₂) := baseChangeTensorAlgHom (T := R₁) φa
  let ψ₁ : (R₁ ⊗[R] B₂) →ₐ[R₁] (R₁ ⊗[R] B₁) := baseChangeTensorAlgHom (T := R₁) ψb
  have hφ₁K (z : R₁ ⊗[R] B₁) :=
    baseChangeTensorAlgHom_lift_compat (T := R₁) φa e.toAlgHom hφa z
  have hψ₁K (z : R₁ ⊗[R] B₂) :=
    baseChangeTensorAlgHom_lift_compat (T := R₁) ψb e.symm.toAlgHom hψb z
  obtain ⟨R₂a, _, _, _, _, _, _, _, _, _, hleft_a⟩ := exists_finiteType_algHom_eq (R := R)
    (R₁ := R₁) hR₁_inj (ψ₁.comp φ₁) (AlgHom.id R₁ (R₁ ⊗[R] B₁)) (fun z ↦ by
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁, ψ₁]
      rw [hψ₁K, hφ₁K]
      exact e.symm_apply_apply _)
  obtain ⟨R₂b, _, _, _, _, _, _, _, _, _, hright_b⟩ := exists_finiteType_algHom_eq (R := R)
    (R₁ := R₁) hR₁_inj (φ₁.comp ψ₁) (AlgHom.id R₁ (R₁ ⊗[R] B₂)) (fun z ↦ by
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁, ψ₁]
      rw [hφ₁K, hψ₁K]
      exact e.apply_symm_apply _)
  obtain ⟨R₂, _, _, _, _, _, _, _, _, _, _, hR₂_inj, hR₂_ft⟩ :=
    exists_finiteType_join (K := K) (R := R₁) (R₁ := R₂a) (R₂ := R₂b)
  let _ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  have _ : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R R₂a R₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R₁ R₂ (algebraMap R R₁ r) = algebraMap R₂a R₂ (algebraMap R R₂a r)
    rw [IsScalarTower.algebraMap_apply R R₁ R₂a, ← IsScalarTower.algebraMap_apply R₁ R₂a R₂]
  have _ : IsScalarTower R R₂b R₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R₁ R₂ (algebraMap R R₁ r) = algebraMap R₂b R₂ (algebraMap R R₂b r)
    rw [IsScalarTower.algebraMap_apply R R₁ R₂b, ← IsScalarTower.algebraMap_apply R₁ R₂b R₂]
  have _ : IsScalarTower R R₂ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap R₂ K (algebraMap R₁ R₂ (algebraMap R R₁ r))
    rw [← IsScalarTower.algebraMap_apply R₁ R₂ K, ← IsScalarTower.algebraMap_apply R R₁ K]
  let φ₂ : (R₂ ⊗[R] B₁) →ₐ[R₂] (R₂ ⊗[R] B₂) := baseChangeTensorAlgHom (T := R₂) φ₁
  let ψ₂ : (R₂ ⊗[R] B₂) →ₐ[R₂] (R₂ ⊗[R] B₁) := baseChangeTensorAlgHom (T := R₂) ψ₁
  have hleft : ψ₂.comp φ₂ = AlgHom.id R₂ (R₂ ⊗[R] B₁) :=
    baseChangeTensorAlgHom_comp_eq_id (T := R₂a) (U := R₂) φ₁ ψ₁ hleft_a
  have hright : φ₂.comp ψ₂ = AlgHom.id R₂ (R₂ ⊗[R] B₂) :=
    baseChangeTensorAlgHom_comp_eq_id (T := R₂b) (U := R₂) ψ₁ φ₁ hright_b
  exact ⟨R₂, inferInstance, inferInstance, inferInstance, inferInstance, hR₂_inj, hR₂_ft,
    ⟨AlgEquiv.ofAlgHom φ₂ ψ₂ hright hleft⟩⟩

end RingSpreading

/-! ### 3. Section, Equality, and Unit Lifting on Affine Opens of a `Proj` Base-Change Family -/

section SchemeSectionSpreading

variable {K : Type u} [Field K] {m : ℕ}

/-- In a Cartesian square `Y ⟶ X` over `Spec S ⟶ Spec R`, sections on any affine open `W` of `X`
satisfy `S ⊗[R] Γ(X, W) ≃ₐ[S] Γ(Y, g ⁻¹ᵁ W)`. -/
noncomputable def affineOpenBaseChangeEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {W : X.Opens} (hW : IsAffineOpen W) :
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
    (S ⊗[R] Γ(X, W)) ≃ₐ[S] Γ(Y, g ⁻¹ᵁ W) :=
  let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := (g.app W).hom.toAlgebra
  let _ : Algebra R Γ(Y, g ⁻¹ᵁ W) :=
    ((g.app W).hom.comp (algebraMap R Γ(X, W))).toAlgebra
  have _ : IsScalarTower R Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R S Γ(Y, g ⁻¹ᵁ W) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g W H.toCommSq
  have _ : Algebra.IsPushout R S Γ(X, W) Γ(Y, g ⁻¹ᵁ W) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW)
  Algebra.IsPushout.equiv R S Γ(X, W) Γ(Y, g ⁻¹ᵁ W)

lemma affineOpenBaseChangeEquiv_tmul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {W : X.Opens} (hW : IsAffineOpen W) (s : S) (a : Γ(X, W)) :
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
    affineOpenBaseChangeEquiv H hW (s ⊗ₜ[R] a) =
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom s * (g.app W).hom a := by
  let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := (g.app W).hom.toAlgebra
  let _ : Algebra R Γ(Y, g ⁻¹ᵁ W) :=
    ((g.app W).hom.comp (algebraMap R Γ(X, W))).toAlgebra
  have _ : IsScalarTower R Γ(X, W) Γ(Y, g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R S Γ(Y, g ⁻¹ᵁ W) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g W H.toCommSq
  have _ : Algebra.IsPushout R S Γ(X, W) Γ(Y, g ⁻¹ᵁ W) :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW)
  exact Algebra.IsPushout.equiv_tmul R S Γ(X, W) Γ(Y, g ⁻¹ᵁ W) s a

private lemma appLE_of_eq {X Y : Scheme.{u}} {f g : Y ⟶ X} (h : f = g)
    (U : X.Opens) (V : Y.Opens) (hf : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V (h ▸ hf) := by
  subst h; rfl

private lemma one_tmul_sub_eq_zero_of_app_eq {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {W : X.Opens} (hW : IsAffineOpen W) {a b : Γ(X, W)}
    (hab : (g.app W).hom a = (g.app W).hom b) :
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    (1 : S) ⊗ₜ[R] (a - b) = 0 := by
  intro _
  let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  apply (affineOpenBaseChangeEquiv H hW).injective
  rw [map_zero, affineOpenBaseChangeEquiv_tmul H hW, map_one, one_mul, map_sub, hab, sub_self]

private lemma app_eq_of_one_tmul_sub_eq_zero {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {W : X.Opens} (hW : IsAffineOpen W) {a b : Γ(X, W)}
    (h0 : let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
      (1 : S) ⊗ₜ[R] (a - b) = 0) :
    (g.app W).hom a = (g.app W).hom b := by
  let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  have h1 := congrArg (affineOpenBaseChangeEquiv H hW) h0
  rw [map_zero, affineOpenBaseChangeEquiv_tmul H hW, map_one, one_mul, map_sub, sub_eq_zero] at h1
  exact h1

private lemma appLE_affineOpenBaseChangeEquiv_eq
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {X Y Z : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [Z.Over (Spec (.of T))]
    {g : Y ⟶ X} {f : Z ⟶ Y} {h : Z ⟶ X} (hcomp : f ≫ g = h)
    (Hg : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hf : IsPullback f (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom (algebraMap S T))))
    (Hh : IsPullback h (Z ↘ Spec (.of T)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))))
    {W : X.Opens} (hW : IsAffineOpen W)
    (hpre : h ⁻¹ᵁ W ≤ f ⁻¹ᵁ (g ⁻¹ᵁ W)) :
    let _ : Algebra R Γ(X, W) := ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
    let _ : Algebra S Γ(Y, g ⁻¹ᵁ W) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom.toAlgebra
    let _ : Algebra T Γ(Z, h ⁻¹ᵁ W) :=
      ((Z.baseRingToStructurePresheaf T).app (op (h ⁻¹ᵁ W))).hom.toAlgebra
    ∀ z : S ⊗[R] Γ(X, W),
      (f.appLE (g ⁻¹ᵁ W) (h ⁻¹ᵁ W) hpre).hom (affineOpenBaseChangeEquiv Hg hW z) =
        affineOpenBaseChangeEquiv Hh hW
          (LinearMap.rTensor Γ(X, W) (IsScalarTower.toAlgHom R S T).toLinearMap z) := by
  intro _ _ _ z
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    rw [affineOpenBaseChangeEquiv_tmul Hg hW s a, map_mul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      affineOpenBaseChangeEquiv_tmul Hh hW]
    congr 1
    · have h1 : (f.app (g ⁻¹ᵁ W)).hom
          (((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ W))).hom s) =
          ((Z.baseRingToStructurePresheaf T).app (op (f ⁻¹ᵁ (g ⁻¹ᵁ W)))).hom
            (algebraMap S T s) := by
        let _ : Algebra T Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) :=
          ((Z.baseRingToStructurePresheaf T).app (op (f ⁻¹ᵁ (g ⁻¹ᵁ W)))).hom.toAlgebra
        let _ : Algebra Γ(Y, g ⁻¹ᵁ W) Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) := (f.app (g ⁻¹ᵁ W)).hom.toAlgebra
        let _ : Algebra S Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) :=
          ((f.app (g ⁻¹ᵁ W)).hom.comp (algebraMap S _)).toAlgebra
        have _ : IsScalarTower S T Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) :=
          Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app f (g ⁻¹ᵁ W) Hf.toCommSq
        change algebraMap S Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) s =
          algebraMap T Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) (algebraMap S T s)
        exact IsScalarTower.algebraMap_apply S T Γ(Z, f ⁻¹ᵁ (g ⁻¹ᵁ W)) s
      have h2 := congrArg (fun φ ↦ φ.hom (algebraMap S T s))
        ((Z.baseRingToStructurePresheaf T).naturality (homOfLE hpre).op)
      change ((Z.baseRingToStructurePresheaf T).app (op (h ⁻¹ᵁ W))).hom (algebraMap S T s) =
        (Z.presheaf.map (homOfLE hpre).op).hom
          (((Z.baseRingToStructurePresheaf T).app (op (f ⁻¹ᵁ (g ⁻¹ᵁ W)))).hom
            (algebraMap S T s)) at h2
      change (Z.presheaf.map (homOfLE hpre).op).hom ((f.app (g ⁻¹ᵁ W)).hom _) = _
      rw [h1, ← h2]
    · have hle : g.app W ≫ f.appLE (g ⁻¹ᵁ W) (h ⁻¹ᵁ W) hpre = h.app W := by
        subst hcomp
        rw [← Scheme.Hom.appLE_eq_app (f := f ≫ g) (U := W),
          ← Scheme.Hom.appLE_eq_app (f := g) (U := W), Scheme.Hom.appLE_comp_appLE]
      exact congrArg (fun φ ↦ φ.hom a) hle
  | add u v hu hv => simp [map_add, hu, hv]

private lemma app_eq_of_hom_eq {X Y : Scheme.{u}} {f g : Y ⟶ X} (hfg : f = g) {U : X.Opens}
    {x y : Γ(X, U)} (hxy : (f.app U).hom x = (f.app U).hom y) :
    (g.app U).hom x = (g.app U).hom y := by
  subst hfg; exact hxy

private lemma projBaseChangeMapOfEq_app_eq {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra R₁ R₂]
    {I₁ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R₁)}
    {I₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R₂)}
    (h : baseChangeHomIdeal I₁ R₂ = I₂) {U : (Proj I₁.quotientGrading).Opens}
    {x y : Γ(Proj I₁.quotientGrading, U)}
    (hxy : ((projBaseChangeMap I₁ R₂).app U).hom x = ((projBaseChangeMap I₁ R₂).app U).hom y) :
    ((projBaseChangeMapOfEq I₁ I₂ h).app U).hom x =
      ((projBaseChangeMapOfEq I₁ I₂ h).app U).hom y := by
  subst h
  exact app_eq_of_hom_eq (projBaseChangeMapOfEq_refl I₁).symm hxy

private lemma exists_lift_sections_finite_of_isPullback {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R] {X_R X_K : Scheme.{u}}
    [X_R.Over (Spec (.of R))] [X_K.Over (Spec (.of K))] {pK : X_K ⟶ X_R}
    (HK : IsPullback pK (X_K ↘ Spec (.of K)) (X_R ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {ι : Type*} [Finite ι] (W : ι → X_R.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (s : ∀ i, Γ(X_K, pK ⁻¹ᵁ W i)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i,
          let _ : Algebra R Γ(X_R, W i) :=
            ((X_R.baseRingToStructurePresheaf R).app (op (W i))).hom.toAlgebra
          let _ : Algebra K Γ(X_K, pK ⁻¹ᵁ W i) :=
            ((X_K.baseRingToStructurePresheaf K).app (op (pK ⁻¹ᵁ W i))).hom.toAlgebra
          ∃ x' : R' ⊗[R] Γ(X_R, W i),
            LinearMap.rTensor Γ(X_R, W i) (IsScalarTower.toAlgHom R R' K).toLinearMap x' =
              (affineOpenBaseChangeEquiv HK (hW i)).symm (s i) := by
  let _ (i : ι) : Algebra R Γ(X_R, W i) :=
    ((X_R.baseRingToStructurePresheaf R).app (op (W i))).hom.toAlgebra
  let _ (i : ι) : Algebra K Γ(X_K, pK ⁻¹ᵁ W i) :=
    ((X_K.baseRingToStructurePresheaf K).app (op (pK ⁻¹ᵁ W i))).hom.toAlgebra
  exact exists_finiteType_lift_tmul_finite (R := R)
    (M := fun i ↦ Γ(X_R, W i)) (fun i ↦ (affineOpenBaseChangeEquiv HK (hW i)).symm (s i))

private lemma exists_eq_sections_finite_of_isPullback {R : Type u} [CommRing R] [Algebra R K]
    (hR_inj : Function.Injective (algebraMap R K)) [Algebra.FiniteType ℤ R]
    {X_R X_K : Scheme.{u}} [X_R.Over (Spec (.of R))] [X_K.Over (Spec (.of K))] {pK : X_K ⟶ X_R}
    (HK : IsPullback pK (X_K ↘ Spec (.of K)) (X_R ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {ι : Type*} [Finite ι] (W : ι → X_R.Opens) (hW : ∀ i, IsAffineOpen (W i))
    (a b : ∀ i, Γ(X_R, W i))
    (hab : ∀ i, (pK.app (W i)).hom (a i) = (pK.app (W i)).hom (b i)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i,
          let _ : Algebra R Γ(X_R, W i) :=
            ((X_R.baseRingToStructurePresheaf R).app (op (W i))).hom.toAlgebra
          (1 : R') ⊗ₜ[R] (a i - b i) = 0 := by
  let _ (i : ι) : Algebra R Γ(X_R, W i) :=
    ((X_R.baseRingToStructurePresheaf R).app (op (W i))).hom.toAlgebra
  exact exists_finiteType_one_tmul_eq_zero_finite (R := R) hR_inj
    (M := fun i ↦ Γ(X_R, W i)) (fun i ↦ a i - b i)
    (fun i ↦ one_tmul_sub_eq_zero_of_app_eq HK (hW i) (hab i))

/-- Preimage along a factored morphism `f ≫ g = h` without unfolding concrete schemes. -/
lemma preimage_eq_of_comp_eq {X Y Z : Scheme.{u}} {f : Z ⟶ Y} {g : Y ⟶ X} {h : Z ⟶ X}
    (hcomp : f ≫ g = h) (W : X.Opens) : h ⁻¹ᵁ W = f ⁻¹ᵁ (g ⁻¹ᵁ W) := by
  subst hcomp
  rfl

/-- Inclusion `h ⁻¹ᵁ W ≤ f ⁻¹ᵁ (g ⁻¹ᵁ W)` from `f ≫ g = h` without unfolding concrete schemes. -/
lemma preimage_le_of_comp_eq {X Y Z : Scheme.{u}} {f : Z ⟶ Y} {g : Y ⟶ X} {h : Z ⟶ X}
    (hcomp : f ≫ g = h) (W : X.Opens) : h ⁻¹ᵁ W ≤ f ⁻¹ᵁ (g ⁻¹ᵁ W) :=
  (preimage_eq_of_comp_eq hcomp W).le

private lemma exists_lift_section_of_isPullback
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [Algebra R K] [Algebra R' K]
    [IsScalarTower R R' K]
    {X_R X_R' X_K : Scheme.{u}} [X_R.Over (Spec (.of R))] [X_R'.Over (Spec (.of R'))]
    [X_K.Over (Spec (.of K))]
    {g : X_R' ⟶ X_R} {f : X_K ⟶ X_R'} {h : X_K ⟶ X_R}
    (hcomp : f ≫ g = h)
    (Hg : IsPullback g (X_R' ↘ Spec (.of R')) (X_R ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (Hf : IsPullback f (X_K ↘ Spec (.of K)) (X_R' ↘ Spec (.of R'))
      (Spec.map (CommRingCat.ofHom (algebraMap R' K))))
    (Hh : IsPullback h (X_K ↘ Spec (.of K)) (X_R ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {W : X_R.Opens} (hW : IsAffineOpen W) (s : Γ(X_K, h ⁻¹ᵁ W))
    (hlift :
      let _ : Algebra R Γ(X_R, W) :=
        ((X_R.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
      let _ : Algebra K Γ(X_K, h ⁻¹ᵁ W) :=
        ((X_K.baseRingToStructurePresheaf K).app (op (h ⁻¹ᵁ W))).hom.toAlgebra
      ∃ x' : R' ⊗[R] Γ(X_R, W),
        LinearMap.rTensor Γ(X_R, W) (IsScalarTower.toAlgHom R R' K).toLinearMap x' =
          (affineOpenBaseChangeEquiv Hh hW).symm s) :
    ∃ s' : Γ(X_R', g ⁻¹ᵁ W),
      (f.appLE (g ⁻¹ᵁ W) (h ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp W)).hom s' = s := by
  let _ : Algebra R Γ(X_R, W) :=
    ((X_R.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let _ : Algebra K Γ(X_K, h ⁻¹ᵁ W) :=
    ((X_K.baseRingToStructurePresheaf K).app (op (h ⁻¹ᵁ W))).hom.toAlgebra
  let _ : Algebra R' Γ(X_R', g ⁻¹ᵁ W) :=
    ((X_R'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W))).hom.toAlgebra
  obtain ⟨x', hx'⟩ := hlift
  refine ⟨affineOpenBaseChangeEquiv Hg hW x', ?_⟩
  have hpre := preimage_le_of_comp_eq hcomp W
  rw [appLE_affineOpenBaseChangeEquiv_eq hcomp Hg Hf Hh hW hpre x', hx']
  exact (affineOpenBaseChangeEquiv Hh hW).apply_symm_apply s

private lemma app_mul_eq_one_of_appLE_eq
    {X_R X_1 X_K : Scheme.{u}} {g1 : X_1 ⟶ X_R} {f1K : X_K ⟶ X_1} {pK : X_K ⟶ X_R}
    (hcomp : f1K ≫ g1 = pK) {W : X_R.Opens} {uVal uInv : Γ(X_K, pK ⁻¹ᵁ W)}
    (huv : uVal * uInv = 1) {a b : Γ(X_1, g1 ⁻¹ᵁ W)}
    (ha : (f1K.appLE (g1 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp W)).hom a = uVal)
    (hb : (f1K.appLE (g1 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp W)).hom b = uInv) :
    (f1K.app (g1 ⁻¹ᵁ W)).hom (a * b) = (f1K.app (g1 ⁻¹ᵁ W)).hom 1 := by
  have heqU : pK ⁻¹ᵁ W = f1K ⁻¹ᵁ (g1 ⁻¹ᵁ W) := preimage_eq_of_comp_eq hcomp W
  have hinj : Function.Injective (X_K.presheaf.map (homOfLE heqU.le).op).hom := by
    have h1 : ∀ {U₁ U₂ : X_K.Opens} (h : U₁ = U₂),
        Function.Injective (X_K.presheaf.map (homOfLE h.le).op).hom := by
      intro U₁ U₂ h
      subst h
      intro x y hxy
      have hid : X_K.presheaf.map (homOfLE (le_refl U₁)).op = 𝟙 _ := by
        rw [show homOfLE (le_refl U₁) = 𝟙 U₁ from Subsingleton.elim _ _, op_id, X_K.presheaf.map_id]
      simpa only [hid, CommRingCat.hom_id, RingHom.id_apply] using hxy
    exact h1 heqU
  apply hinj
  change (f1K.appLE (g1 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) heqU.le).hom (a * b) =
    (f1K.appLE (g1 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) heqU.le).hom 1
  rw [map_mul, map_one, ha, hb, huv]

private lemma exists_unit_lift_of_app_mul_eq_one
    {X_R X_1 X_2 X_K : Scheme.{u}}
    {g1 : X_1 ⟶ X_R} {g2 : X_2 ⟶ X_R} {f12 : X_2 ⟶ X_1}
    {f1K : X_K ⟶ X_1} {f2K : X_K ⟶ X_2} {pK : X_K ⟶ X_R}
    (hcomp₁K : f1K ≫ g1 = pK) (hcomp₁₂ : f12 ≫ g1 = g2)
    (hcomp₂K : f2K ≫ f12 = f1K) (hcomp₂ : f2K ≫ g2 = pK)
    {W : X_R.Opens} {uVal : Γ(X_K, pK ⁻¹ᵁ W)} {a b : Γ(X_1, g1 ⁻¹ᵁ W)}
    (ha : (f1K.appLE (g1 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp₁K W)).hom a = uVal)
    (hmul1 : (f12.app (g1 ⁻¹ᵁ W)).hom (a * b) = (f12.app (g1 ⁻¹ᵁ W)).hom 1) :
    ∃ (a2 b2 : Γ(X_2, g2 ⁻¹ᵁ W)), a2 * b2 = 1 ∧
      (f2K.appLE (g2 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp₂ W)).hom a2 = uVal := by
  have hopen : g2 ⁻¹ᵁ W ≤ f12 ⁻¹ᵁ (g1 ⁻¹ᵁ W) := preimage_le_of_comp_eq hcomp₁₂ W
  let a2 := (f12.appLE (g1 ⁻¹ᵁ W) (g2 ⁻¹ᵁ W) hopen).hom a
  let b2 := (f12.appLE (g1 ⁻¹ᵁ W) (g2 ⁻¹ᵁ W) hopen).hom b
  have hab2 : a2 * b2 = 1 := by
    dsimp only [a2, b2]
    rw [← map_mul]
    change (X_2.presheaf.map (homOfLE hopen).op).hom ((f12.app (g1 ⁻¹ᵁ W)).hom (a * b)) = 1
    rw [hmul1, map_one, map_one]
  refine ⟨a2, b2, hab2, ?_⟩
  have hle_comp :
      f12.appLE (g1 ⁻¹ᵁ W) (g2 ⁻¹ᵁ W) hopen ≫
        f2K.appLE (g2 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp₂ W) =
      f1K.appLE (g1 ⁻¹ᵁ W) (pK ⁻¹ᵁ W) (preimage_le_of_comp_eq hcomp₁K W) := by
    rw [Scheme.Hom.appLE_comp_appLE, appLE_of_eq hcomp₂K]
  have hval := congrArg (fun φ ↦ φ.hom a) hle_comp
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hval
  exact hval.trans ha

/-- Lift a finite family of sections on affine opens of `Proj I_R.quotientGrading` from the
`K`-fiber to a finite-type `ℤ`-algebra `R'` extending `R` inside `K`. -/
lemma exists_lift_sections_finite {R : Type u} [CommRing R] [Algebra R K] [Algebra.FiniteType ℤ R]
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    {ι : Type*} [Finite ι]
    (W : ι → (Proj I_R.quotientGrading).Opens) (hW : ∀ i, IsAffineOpen (W i))
    (s : ∀ i, Γ(Proj I_K.quotientGrading, projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W i)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i, ∃ s' : Γ(Proj (baseChangeHomIdeal I_R R').quotientGrading,
            projBaseChangeMap I_R R' ⁻¹ᵁ W i),
          ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R') I_K
              ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK)).appLE
            (projBaseChangeMap I_R R' ⁻¹ᵁ W i)
            (projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W i)
            (preimage_le_of_comp_eq
              (projBaseChangeMapOfEq_comp_projBaseChangeMap I_R I_K hIK
                ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK)) (W i))).hom s' =
            s i := by
  have HK := isPullback_projBaseChangeMapOfEq I_R I_K hIK
  obtain ⟨R', _, _, _, _, hR'_inj, hR'_ft, hlift⟩ :=
    exists_lift_sections_finite_of_isPullback (R := R) HK W hW s
  have hIK' : baseChangeHomIdeal (baseChangeHomIdeal I_R R') K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hR'_inj, hR'_ft,
    fun i ↦ ?_⟩
  exact exists_lift_section_of_isPullback (K := K) (R := R) (R' := R')
    (projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R') I_R I_K hIK hIK')
    (isPullback_projBaseChangeMap (S := R') I_R)
    (isPullback_projBaseChangeMapOfEq (baseChangeHomIdeal I_R R') I_K hIK')
    HK (hW i) (s i) (hlift i)

/-- Spread out a finite family of section equalities on affine opens of `Proj I_R.quotientGrading`
from the `K`-fiber to a finite-type `ℤ`-algebra `R'` extending `R` inside `K`. -/
lemma exists_eq_sections_finite {R : Type u} [CommRing R] [Algebra R K]
    (hR_inj : Function.Injective (algebraMap R K)) [Algebra.FiniteType ℤ R]
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    {ι : Type*} [Finite ι]
    (W : ι → (Proj I_R.quotientGrading).Opens) (hW : ∀ i, IsAffineOpen (W i))
    (a b : ∀ i, Γ(Proj I_R.quotientGrading, W i))
    (hab : ∀ i, (projBaseChangeMapOfEq I_R I_K hIK |>.app (W i)).hom (a i) =
      (projBaseChangeMapOfEq I_R I_K hIK |>.app (W i)).hom (b i)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i, (projBaseChangeMap I_R R' |>.app (W i)).hom (a i) =
          (projBaseChangeMap I_R R' |>.app (W i)).hom (b i) := by
  have HK := isPullback_projBaseChangeMapOfEq I_R I_K hIK
  obtain ⟨R', _, _, _, _, hR'_inj, hR'_ft, hvan⟩ :=
    exists_eq_sections_finite_of_isPullback (R := R) hR_inj HK W hW a b hab
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hR'_inj, hR'_ft,
    fun i ↦ ?_⟩
  exact app_eq_of_one_tmul_sub_eq_zero (isPullback_projBaseChangeMap (S := R') I_R) (hW i) (hvan i)

private lemma lift_tmul_of_tower {R R₁ R₂ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂]
    [Algebra R R₁] [Algebra R₁ R₂] [Algebra R R₂] [Algebra R K] [Algebra R₁ K] [Algebra R₂ K]
    [IsScalarTower R R₁ R₂] [IsScalarTower R₁ R₂ K] [IsScalarTower R R₁ K] [IsScalarTower R R₂ K]
    {M : Type u} [AddCommGroup M] {_ : Module R M} {y : K ⊗[R] M}
    (hx : ∃ x₁ : R₁ ⊗[R] M,
      LinearMap.rTensor M (IsScalarTower.toAlgHom R R₁ K).toLinearMap x₁ = y) :
    ∃ x₂ : R₂ ⊗[R] M,
      LinearMap.rTensor M (IsScalarTower.toAlgHom R R₂ K).toLinearMap x₂ = y := by
  obtain ⟨x₁, hx₁⟩ := hx
  refine ⟨LinearMap.rTensor M (IsScalarTower.toAlgHom R R₁ R₂).toLinearMap x₁, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hcomp :
      (IsScalarTower.toAlgHom R R₂ K).toLinearMap.comp
          (IsScalarTower.toAlgHom R R₁ R₂).toLinearMap =
        (IsScalarTower.toAlgHom R R₁ K).toLinearMap := by
    ext r
    exact (IsScalarTower.algebraMap_apply R₁ R₂ K r).symm
  rw [hcomp, hx₁]

/-- Continuation-passing eliminator for an existential finite-type subring extension inside `K`,
avoiding repeated motive re-elaboration against concrete `Proj` goals. -/
lemma elim_exists_ext {R : Type u} [CommRing R] [Algebra R K]
    {P : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R' K] [IsScalarTower R R' K],
      Prop}
    {Goal : Prop}
    (h : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧ P R')
    (k : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R' K] [IsScalarTower R R' K],
      Function.Injective (algebraMap R' K) → Algebra.FiniteType ℤ R' → P R' → Goal) :
    Goal := by
  obtain ⟨R', _, _, _, _, hinj, hft, hP⟩ := h
  exact k R' hinj hft hP

/-- Functorial map on existential finite-type subring extensions inside `K`. -/
lemma elim_exists_ext_map {R : Type u} [CommRing R] [Algebra R K]
    {P Q : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R' K] [IsScalarTower R R' K],
      Prop}
    (h : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧ P R')
    (f : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R' K] [IsScalarTower R R' K],
      P R' → Q R') :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧ Q R' := by
  obtain ⟨R', _, _, _, _, hinj, hft, hP⟩ := h
  exact ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, hinj, hft, f R' hP⟩

private lemma elim_exists_join {R R₁ R₂ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂]
    [Algebra R R₁] [Algebra R R₂] [Algebra R K] [Algebra R₁ K] [Algebra R₂ K]
    [IsScalarTower R R₁ K] [IsScalarTower R R₂ K]
    [Algebra.FiniteType ℤ R₁] [Algebra.FiniteType ℤ R₂] {Goal : Prop}
    (k : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R₁ R'] [Algebra R₂ R']
      [Algebra R' K] [IsScalarTower R R' K] [IsScalarTower R R₁ R'] [IsScalarTower R R₂ R']
      [IsScalarTower R₁ R' K] [IsScalarTower R₂ R' K],
      Function.Injective (algebraMap R' K) → Algebra.FiniteType ℤ R' → Goal) :
    Goal := by
  obtain ⟨R', _, _, _, _, _, _, _, _, _, _, hinj, hft⟩ :=
    exists_finiteType_join (K := K) (R := R) (R₁ := R₁) (R₂ := R₂)
  exact k R' hinj hft

private lemma exists_units_map_eq_of_mul_eq_one {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (u : Bˣ) (h : ∃ a b : A, a * b = 1 ∧ φ a = u.val) :
    ∃ u' : Aˣ, Units.map φ.toMonoidHom u' = u := by
  obtain ⟨a, b, hab, ha⟩ := h
  exact ⟨Units.mkOfMulEqOne a b hab, Units.ext ha⟩

private lemma exists_lift_unit_sections_finite {R : Type u} [CommRing R] [Algebra R K]
    [Algebra.FiniteType ℤ R]
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    {ι : Type*} [Finite ι]
    (W : ι → (Proj I_R.quotientGrading).Opens) (hW : ∀ i, IsAffineOpen (W i))
    (uVal uInv : ∀ i, Γ(Proj I_K.quotientGrading, projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W i))
    (huv : ∀ i, uVal i * uInv i = 1) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i, ∃ (a' b' : Γ(Proj (baseChangeHomIdeal I_R R').quotientGrading,
            projBaseChangeMap I_R R' ⁻¹ᵁ W i)),
          a' * b' = 1 ∧
          ((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R') I_K
              ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK)).appLE
            (projBaseChangeMap I_R R' ⁻¹ᵁ W i)
            (projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W i)
            (preimage_le_of_comp_eq
              (projBaseChangeMapOfEq_comp_projBaseChangeMap I_R I_K hIK
                ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK))
              (W i))).hom a' = uVal i := by
  have HK := isPullback_projBaseChangeMapOfEq I_R I_K hIK
  refine elim_exists_ext (exists_lift_sections_finite_of_isPullback (R := R) HK W hW uVal)
    fun R₁a _ _ _ _ _ _ hlift_a0 ↦ ?_
  refine elim_exists_ext (exists_lift_sections_finite_of_isPullback (R := R) HK W hW uInv)
    fun R₁b _ _ _ _ _ _ hlift_b0 ↦ ?_
  refine elim_exists_join (K := K) (R := R) (R₁ := R₁a) (R₂ := R₁b)
    fun R₁ _ _ _ _ _ _ _ _ _ _ hR₁_inj hR₁_ft ↦ ?_
  have hIK₁ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  have hcomp₁K := projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₁) I_R I_K hIK hIK₁
  have hlift_a (i : ι) := exists_lift_section_of_isPullback (K := K) (R := R) (R' := R₁)
    hcomp₁K (isPullback_projBaseChangeMap (S := R₁) I_R)
    (isPullback_projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁)
    HK (hW i) (uVal i) (lift_tmul_of_tower (R := R) (R₁ := R₁a) (R₂ := R₁) (hlift_a0 i))
  have hlift_b (i : ι) := exists_lift_section_of_isPullback (K := K) (R := R) (R' := R₁)
    hcomp₁K (isPullback_projBaseChangeMap (S := R₁) I_R)
    (isPullback_projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁)
    HK (hW i) (uInv i) (lift_tmul_of_tower (R := R) (R₁ := R₁b) (R₂ := R₁) (hlift_b0 i))
  choose a ha using hlift_a
  choose b hb using hlift_b
  let W1 : ι → (Proj (baseChangeHomIdeal I_R R₁).quotientGrading).Opens :=
    fun i ↦ projBaseChangeMap I_R R₁ ⁻¹ᵁ W i
  have hW1 (i : ι) : IsAffineOpen (W1 i) := by
    have : IsAffineHom (projBaseChangeMap I_R R₁) :=
      MorphismProperty.of_isPullback (isPullback_projBaseChangeMap (S := R₁) I_R).flip inferInstance
    exact (hW i).preimage (projBaseChangeMap I_R R₁)
  have hmulK (i : ι) :
      (projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁ |>.app (W1 i)).hom (a i * b i) =
        (projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) I_K hIK₁ |>.app (W1 i)).hom 1 :=
    app_mul_eq_one_of_appLE_eq hcomp₁K (huv i) (ha i) (hb i)
  refine elim_exists_ext (exists_eq_sections_finite (R := R₁) hR₁_inj
      (baseChangeHomIdeal I_R R₁) I_K hIK₁ W1 hW1 (fun i ↦ a i * b i) (fun _ ↦ 1) hmulK)
    fun R₂ _ _ _ _ hR₂_inj hR₂_ft heq₂ ↦ ?_
  let instRR₂ : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
  have hT12 : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT2K : IsScalarTower R R₂ K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = algebraMap R₂ K (algebraMap R₁ R₂ (algebraMap R R₁ r))
    rw [← IsScalarTower.algebraMap_apply R₁ R₂ K, ← IsScalarTower.algebraMap_apply R R₁ K]
  have h12 : baseChangeHomIdeal (baseChangeHomIdeal I_R R₁) R₂ = baseChangeHomIdeal I_R R₂ :=
    baseChangeHomIdeal_baseChangeHomIdeal I_R
  have hIK₂ : baseChangeHomIdeal (baseChangeHomIdeal I_R R₂) K = I_K :=
    (baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK
  have hcomp₁₂ :
      projBaseChangeMapOfEq (baseChangeHomIdeal I_R R₁) (baseChangeHomIdeal I_R R₂) h12 ≫
        projBaseChangeMap I_R R₁ = projBaseChangeMap I_R R₂ := by
    rw [projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₁) I_R (baseChangeHomIdeal I_R R₂)
      rfl h12, projBaseChangeMapOfEq_refl]
  have hcomp₂K :=
    projBaseChangeMapOfEq_comp (baseChangeHomIdeal I_R R₁) (baseChangeHomIdeal I_R R₂) I_K
      h12 hIK₂ hIK₁
  have hcomp₂ := projBaseChangeMapOfEq_comp_projBaseChangeMap (S := R₂) I_R I_K hIK hIK₂
  refine ⟨R₂, inferInstance, instRR₂, inferInstance, hT2K, hR₂_inj, hR₂_ft, fun i ↦ ?_⟩
  exact exists_unit_lift_of_app_mul_eq_one hcomp₁K hcomp₁₂ hcomp₂K hcomp₂ (ha i)
    (projBaseChangeMapOfEq_app_eq h12 (heq₂ i))

/-- Lift a finite family of invertible sections (units) on affine opens of
`Proj I_R.quotientGrading` from the `K`-fiber to a finite-type `ℤ`-algebra `R'` extending `R` inside
`K`. -/
lemma exists_lift_units_finite {R : Type u} [CommRing R] [Algebra R K] [Algebra.FiniteType ℤ R]
    (I_R : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (I_K : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hIK : baseChangeHomIdeal I_R K = I_K)
    {ι : Type*} [Finite ι]
    (W : ι → (Proj I_R.quotientGrading).Opens) (hW : ∀ i, IsAffineOpen (W i))
    (u : ∀ i, Γ(Proj I_K.quotientGrading, projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W i)ˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra R' K)
      (_ : IsScalarTower R R' K),
      Function.Injective (algebraMap R' K) ∧ Algebra.FiniteType ℤ R' ∧
        ∀ i, ∃ u' : Γ(Proj (baseChangeHomIdeal I_R R').quotientGrading,
            projBaseChangeMap I_R R' ⁻¹ᵁ W i)ˣ,
          Units.map (((projBaseChangeMapOfEq (baseChangeHomIdeal I_R R') I_K
              ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK)).appLE
            (projBaseChangeMap I_R R' ⁻¹ᵁ W i)
            (projBaseChangeMapOfEq I_R I_K hIK ⁻¹ᵁ W i)
            (preimage_le_of_comp_eq
              (projBaseChangeMapOfEq_comp_projBaseChangeMap I_R I_K hIK
                ((baseChangeHomIdeal_baseChangeHomIdeal I_R).trans hIK))
              (W i))).hom.toMonoidHom) u' = u i :=
  elim_exists_ext_map
    (exists_lift_unit_sections_finite (R := R) I_R I_K hIK W hW
      (fun i ↦ (u i).val) (fun i ↦ (u i).inv) (fun i ↦ (u i).val_inv))
    fun _ _ _ _ _ hlift i ↦ exists_units_map_eq_of_mul_eq_one _ (u i) (hlift i)

end SchemeSectionSpreading

end AlgebraicGeometry.NoriConnectivityLefschetz
