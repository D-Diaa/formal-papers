module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import TauCeti.RepresentationTheory.Pseudoreflection
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd
import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-!
# Vertex regularity of linear invariant quotient schemes

Given a linear representation `ρ : Representation K G V` of a group `G` on a vector space `V` over
a field `K` (without assuming `ρ` is faithful), the contragredient representation `ρ.dual` acts on
the graded polynomial algebra `Sym_K(V*)`, cutting out the invariant subalgebra
`A_ρ = ρ.dual.symmetricAlgebraInvariants`. This module constructs the affine invariant quotient
scheme `X_ρ = Spec(A_ρ)`, its origin augmentation `ε_ρ : A_ρ →ₐ[K] K`, maximal vertex ideal
`𝔪_ρ = ker(ε_ρ)`, and `K`-rational origin vertex `v_ρ ∈ X_ρ`, and characterizes regularity at `v_ρ`
in terms of the pseudoreflection subgroup `ρ.pseudoreflectionSubgroup` and the representation
kernel `ρ.ker`.

Allowing a nontrivial kernel `ρ.ker` is essential for moduli of polarized abelian varieties, where
the central inversion automorphism `[-1]_A` acts by `-id` on `T_0(A)` and hence trivially on the
polarized deformation space `Sym²_K T_0(A)`.

## Main declarations

* `Representation.invariantQuotientAugmentation`: the origin augmentation `A_ρ →ₐ[K] K` sending
  positive-degree invariants to `0`.
* `Representation.invariantQuotientVertexIdeal`: the vertex ideal `𝔪_ρ = ker(ε_ρ)`, proved equal to
  the contracted irrelevant ideal `S_+ ∩ A_ρ`
  (`Representation.invariantQuotientVertexIdeal_eq_under_irrelevant`), maximal
  (`Representation.isMaximal_invariantQuotientVertexIdeal`), and having residue field canonically
  isomorphic to `K` (`Representation.quotientInvariantQuotientVertexIdealRingEquiv`).
* `Representation.invariantQuotientScheme` and
  `Representation.invariantQuotientSchemeIsoAffineInvariantQuotient`: the affine quotient scheme
  `X_ρ = Spec(A_ρ)` and its canonical isomorphism with `TauCeti.AffineInvariantQuotient.quotient`.
* `Representation.invariantQuotientVertex`: the origin vertex `v_ρ ∈ X_ρ` defined by `ε_ρ`.
* `Representation.invariantQuotientVertex_mem_regularLocus_iff_isRegularLocalRing`,
  `Representation.ringKrullDim_localization_invariantQuotientVertexIdeal`, and
  `Representation.invariantQuotientVertex_mem_regularLocus_iff_finrank_cotangent`: stalk regularity,
  local Krull dimension `finrank K V`, and cotangent dimension criterion at `v_ρ`.
* `isRegularRing_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_sup_ker_eq_top`,
  `regularLocus_invariantQuotientScheme_eq_univ_of_pseudoreflectionSubgroup_sup_ker_eq_top`, and
  `invariantQuotientVertex_mem_regularLocus_of_pseudoreflectionSubgroup_sup_ker_eq_top` (in
  `Representation`): global Chevalley–Shephard–Todd regularity when `G ⧸ ρ.ker` is finite of
  invertible order and `ρ.pseudoreflectionSubgroup ⊔ ρ.ker = ⊤`.
* `Representation.invariantQuotientVertex_mem_regularLocus_iff`,
  `Representation.invariantQuotientVertex_notMem_regularLocus_iff`,
  `Representation.invariantQuotientVertex_mem_regularLocus_iff_of_injective`, and
  `invariantQuotientVertex_mem_regularLocus_iff_ker_eq_top_of_pseudoreflectionSubgroup_eq_bot`:
  characteristic-zero Pringsheim–Chevalley–Shephard–Todd vertex regularity and singularity criteria.
* `Representation.planarReflection`, `Representation.planarConeInversion`,
  `Representation.exists_invariantQuotientVertex_mem_regularLocus`, and
  `Representation.exists_invariantQuotientVertex_notMem_regularLocus`: faithful `ℤˣ`-actions on
  `ℚ × ℚ` witnessing both regular and singular quotient vertices.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open TauCeti.SymmetricAlgebra

namespace Representation

section QuotientAndVertex

variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable (ρ : Representation K G V)

/-- The origin augmentation `ε_ρ : Sym_K(V*)^G →ₐ[K] K` on the polynomial invariant subalgebra of a
linear representation `ρ`, obtained by restricting `SymmetricAlgebra.algebraMapInv` from
`Sym_K(V*)`. -/
@[expose]
noncomputable def invariantQuotientAugmentation :
    ρ.dual.symmetricAlgebraInvariants →ₐ[K] K :=
  (SymmetricAlgebra.algebraMapInv (R := K) (M := Module.Dual K V)).comp
    ρ.dual.symmetricAlgebraInvariants.val

/-- Defining formula for `Representation.invariantQuotientAugmentation` as the restriction of
`SymmetricAlgebra.algebraMapInv` to `ρ.dual.symmetricAlgebraInvariants`. -/
theorem invariantQuotientAugmentation_def :
    ρ.invariantQuotientAugmentation =
      (SymmetricAlgebra.algebraMapInv (R := K) (M := Module.Dual K V)).comp
        ρ.dual.symmetricAlgebraInvariants.val :=
  rfl

@[simp, grind =]
theorem invariantQuotientAugmentation_apply (f : ρ.dual.symmetricAlgebraInvariants) :
    ρ.invariantQuotientAugmentation f =
      SymmetricAlgebra.algebraMapInv (R := K) (M := Module.Dual K V)
        (f : SymmetricAlgebra K (Module.Dual K V)) :=
  rfl

/-- The origin augmentation `ε_ρ : Sym_K(V*)^G →ₐ[K] K` is surjective, since its composition with
the scalar inclusion `K → Sym_K(V*)^G` is the identity on `K`. -/
theorem invariantQuotientAugmentation_surjective :
    Function.Surjective ρ.invariantQuotientAugmentation :=
  fun c ↦ ⟨algebraMap K ρ.dual.symmetricAlgebraInvariants c,
    ρ.invariantQuotientAugmentation.commutes c⟩

/-- The origin vertex ideal `𝔪_ρ = ker(ε_ρ)` in `Sym_K(V*)^G`, consisting of invariant polynomials
with zero constant term. -/
@[expose]
noncomputable def invariantQuotientVertexIdeal :
    Ideal ρ.dual.symmetricAlgebraInvariants :=
  RingHom.ker (ρ.invariantQuotientAugmentation : ρ.dual.symmetricAlgebraInvariants →+* K)

/-- Defining formula for `Representation.invariantQuotientVertexIdeal` as the kernel of
`Representation.invariantQuotientAugmentation`. -/
theorem invariantQuotientVertexIdeal_def :
    ρ.invariantQuotientVertexIdeal =
      RingHom.ker (ρ.invariantQuotientAugmentation : ρ.dual.symmetricAlgebraInvariants →+* K) :=
  rfl

@[simp, grind =]
theorem mem_invariantQuotientVertexIdeal_iff {f : ρ.dual.symmetricAlgebraInvariants} :
    f ∈ ρ.invariantQuotientVertexIdeal ↔ ρ.invariantQuotientAugmentation f = 0 :=
  Iff.rfl

/-- The vertex ideal `𝔪_ρ` coincides with the contraction `S_+ ∩ A_ρ` of the homogeneous irrelevant
ideal of `Sym_K(V*)` to the invariant subalgebra `A_ρ = Sym_K(V*)^G`. -/
theorem invariantQuotientVertexIdeal_eq_under_irrelevant :
    ρ.invariantQuotientVertexIdeal =
      (HomogeneousIdeal.irrelevant
        (homogeneousSubmodule K (Module.Dual K V))).toIdeal.under
        ρ.dual.symmetricAlgebraInvariants := by
  ext f
  rw [mem_invariantQuotientVertexIdeal_iff, invariantQuotientAugmentation_apply, Ideal.mem_under]
  change SymmetricAlgebra.algebraMapInv (f : SymmetricAlgebra K (Module.Dual K V)) = 0 ↔
    (f : SymmetricAlgebra K (Module.Dual K V)) ∈
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule K (Module.Dual K V))).toIdeal
  rw [toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker]

/-- The vertex ideal `𝔪_ρ` is a maximal ideal of `Sym_K(V*)^G`, as the kernel of a surjective ring
homomorphism onto the field `K`. -/
instance isMaximal_invariantQuotientVertexIdeal :
    ρ.invariantQuotientVertexIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective
    (ρ.invariantQuotientAugmentation : ρ.dual.symmetricAlgebraInvariants →+* K)
    ρ.invariantQuotientAugmentation_surjective

/-- Canonical residue field isomorphism `(Sym_K(V*)^G ⧸ 𝔪_ρ) ≃+* K` induced by the origin
augmentation `ε_ρ` and scalar inclusion `K → Sym_K(V*)^G`. -/
@[expose]
noncomputable def quotientInvariantQuotientVertexIdealRingEquiv :
    (ρ.dual.symmetricAlgebraInvariants ⧸ ρ.invariantQuotientVertexIdeal) ≃+* K :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift ρ.invariantQuotientVertexIdeal
      (ρ.invariantQuotientAugmentation : ρ.dual.symmetricAlgebraInvariants →+* K) fun _ h ↦ h)
    ((Ideal.Quotient.mk ρ.invariantQuotientVertexIdeal).comp
      (algebraMap K ρ.dual.symmetricAlgebraInvariants))
    (by
      ext c
      exact ρ.invariantQuotientAugmentation.commutes c)
    (by
      ext f
      change Ideal.Quotient.mk ρ.invariantQuotientVertexIdeal
          (algebraMap K ρ.dual.symmetricAlgebraInvariants (ρ.invariantQuotientAugmentation f)) =
        Ideal.Quotient.mk ρ.invariantQuotientVertexIdeal f
      rw [Ideal.Quotient.eq, mem_invariantQuotientVertexIdeal_iff, map_sub,
        ρ.invariantQuotientAugmentation.commutes]
      exact sub_self (ρ.invariantQuotientAugmentation f))

@[simp, grind =]
theorem quotientInvariantQuotientVertexIdealRingEquiv_mk
    (f : ρ.dual.symmetricAlgebraInvariants) :
    ρ.quotientInvariantQuotientVertexIdealRingEquiv
      (Ideal.Quotient.mk ρ.invariantQuotientVertexIdeal f) =
      ρ.invariantQuotientAugmentation f :=
  rfl

@[simp, grind =]
theorem quotientInvariantQuotientVertexIdealRingEquiv_symm_apply (c : K) :
    ρ.quotientInvariantQuotientVertexIdealRingEquiv.symm c =
      Ideal.Quotient.mk ρ.invariantQuotientVertexIdeal
        (algebraMap K ρ.dual.symmetricAlgebraInvariants c) :=
  rfl

/-- The linear invariant quotient scheme `X_ρ = Spec(Sym_K(V*)^G)` attached to a representation
`ρ : Representation K G V`. -/
@[expose]
noncomputable def invariantQuotientScheme : Scheme.{u} :=
  Spec (CommRingCat.of ρ.dual.symmetricAlgebraInvariants)

/-- Defining equation for `Representation.invariantQuotientScheme`. -/
theorem invariantQuotientScheme_def :
    ρ.invariantQuotientScheme = Spec (CommRingCat.of ρ.dual.symmetricAlgebraInvariants) :=
  rfl

/-- Canonical scheme isomorphism between `ρ.invariantQuotientScheme` and the categorical affine
invariant quotient `TauCeti.AffineInvariantQuotient.quotient (Sym_K(V*)) G` for the contragredient
semiring action of `G` on `Sym_K(V*)`. -/
noncomputable def invariantQuotientSchemeIsoAffineInvariantQuotient :
    let := ρ.dual.symmetricAlgebraMulSemiringAction
    ρ.invariantQuotientScheme ≅
      TauCeti.AffineInvariantQuotient.quotient (SymmetricAlgebra K (Module.Dual K V)) G := by
  let := ρ.dual.symmetricAlgebraMulSemiringAction
  have := ρ.dual.smulCommClass_symmetricAlgebraMulSemiringAction
  have hfixed := ρ.dual.symmetricAlgebraInvariants_eq_fixedPoints
  let e : ρ.dual.symmetricAlgebraInvariants ≃+*
      FixedPoints.subring (SymmetricAlgebra K (Module.Dual K V)) G :=
    { toFun := fun f ↦ ⟨f.1, by
        have hf : f.1 ∈ FixedPoints.subalgebra K (SymmetricAlgebra K (Module.Dual K V)) G :=
          hfixed ▸ f.2
        exact hf⟩
      invFun := fun f ↦ ⟨f.1, by
        have hf : f.1 ∈ FixedPoints.subalgebra K (SymmetricAlgebra K (Module.Dual K V)) G := f.2
        exact hfixed.symm ▸ hf⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  exact Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

/-- The `K`-rational origin vertex `v_ρ ∈ X_ρ` cut out by the origin augmentation `ε_ρ`. -/
@[expose]
noncomputable def invariantQuotientVertex : ρ.invariantQuotientScheme :=
  AlgHom.kernelPoint ρ.invariantQuotientAugmentation

/-- Defining equation for `Representation.invariantQuotientVertex`. -/
theorem invariantQuotientVertex_def :
    ρ.invariantQuotientVertex = AlgHom.kernelPoint ρ.invariantQuotientAugmentation :=
  rfl

@[simp, grind =]
theorem invariantQuotientVertex_asIdeal :
    (ρ.invariantQuotientVertex : PrimeSpectrum ρ.dual.symmetricAlgebraInvariants).asIdeal =
      ρ.invariantQuotientVertexIdeal :=
  AlgHom.kernelPoint_asIdeal ρ.invariantQuotientAugmentation

private noncomputable def localizationAtPrimeEqRingEquiv {R : Type*} [CommRing R]
    (I J : Ideal R) [I.IsPrime] [J.IsPrime] (hIJ : I = J) :
    Localization.AtPrime I ≃+* Localization.AtPrime J :=
  Localization.localRingEquiv I J (RingEquiv.refl R) (by ext x; simp [hIJ])

/-- The origin vertex `v_ρ` lies in the regular locus of `X_ρ` if and only if the localized
invariant ring `(A_ρ)_{𝔪_ρ}` is a regular local ring. -/
theorem invariantQuotientVertex_mem_regularLocus_iff_isRegularLocalRing :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus ↔
      IsRegularLocalRing (Localization.AtPrime ρ.invariantQuotientVertexIdeal) := by
  let p : PrimeSpectrum (CommRingCat.of ρ.dual.symmetricAlgebraInvariants) :=
    ρ.invariantQuotientVertex
  let e := localizationAtPrimeEqRingEquiv p.asIdeal ρ.invariantQuotientVertexIdeal
    ρ.invariantQuotientVertex_asIdeal
  rw [Scheme.mem_regularLocus]
  exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff
    (CommRingCat.of ρ.dual.symmetricAlgebraInvariants) p).trans
      ⟨fun _ ↦ @IsRegularLocalRing.of_ringEquiv _ _ ‹_› _ _ e,
       fun _ ↦ @IsRegularLocalRing.of_ringEquiv _ _ ‹_› _ _ e.symm⟩

private noncomputable def localizationInvariantQuotientVertexIdealRingEquiv :
    Localization.AtPrime ρ.invariantQuotientVertexIdeal ≃+*
      Localization.AtPrime
        ((HomogeneousIdeal.irrelevant
          (homogeneousSubmodule K (Module.Dual K V))).toIdeal.under
          ρ.dual.symmetricAlgebraInvariants) :=
  localizationAtPrimeEqRingEquiv ρ.invariantQuotientVertexIdeal
    ((HomogeneousIdeal.irrelevant
      (homogeneousSubmodule K (Module.Dual K V))).toIdeal.under
      ρ.dual.symmetricAlgebraInvariants)
    ρ.invariantQuotientVertexIdeal_eq_under_irrelevant

end QuotientAndVertex

section FiniteStalkAndCotangent

variable {K G V : Type u} [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V)

/-- For a finite group `G` and finite-dimensional `K`-vector space `V`, the invariant polynomial
subalgebra `Sym_K(V*)^G` is Noetherian. -/
instance isNoetherianRing_symmetricAlgebraInvariants_dual :
    IsNoetherianRing ρ.dual.symmetricAlgebraInvariants :=
  Algebra.FiniteType.isNoetherianRing K ρ.dual.symmetricAlgebraInvariants

/-- For a finite group `G` and finite-dimensional `K`-vector space `V`, the localized invariant ring
`(Sym_K(V*)^G)_{𝔪_ρ}` at the vertex ideal is Noetherian. -/
instance isNoetherianRing_localization_invariantQuotientVertexIdeal :
    IsNoetherianRing (Localization.AtPrime ρ.invariantQuotientVertexIdeal) :=
  IsLocalization.isNoetherianRing ρ.invariantQuotientVertexIdeal.primeCompl
    (Localization.AtPrime ρ.invariantQuotientVertexIdeal) inferInstance

/-- For a finite group `G` acting on a finite-dimensional `K`-vector space `V`, the local ring of
`X_ρ` at the origin vertex `v_ρ` has Krull dimension `finrank K V`. -/
theorem ringKrullDim_localization_invariantQuotientVertexIdeal :
    ringKrullDim (Localization.AtPrime ρ.invariantQuotientVertexIdeal) =
      Module.finrank K V := by
  rw [ringKrullDim_eq_of_ringEquiv ρ.localizationInvariantQuotientVertexIdealRingEquiv,
    ρ.dual.ringKrullDim_atPrime_under_irrelevant, Subspace.dual_finrank_eq]

/-- For a finite group `G` acting on a finite-dimensional `K`-vector space `V`, the origin vertex
`v_ρ` lies in `X_ρ.regularLocus` if and only if the vertex cotangent space `𝔪_ρ / 𝔪_ρ²` has
dimension `finrank K V` over the residue field `A_ρ ⧸ 𝔪_ρ`. -/
theorem invariantQuotientVertex_mem_regularLocus_iff_finrank_cotangent :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus ↔
      Module.finrank (ρ.dual.symmetricAlgebraInvariants ⧸ ρ.invariantQuotientVertexIdeal)
        ρ.invariantQuotientVertexIdeal.Cotangent = Module.finrank K V := by
  rw [invariantQuotientVertex_mem_regularLocus_iff_isRegularLocalRing,
    Ideal.isRegularLocalRing_iff_finrank_cotangent ρ.invariantQuotientVertexIdeal,
    ρ.ringKrullDim_localization_invariantQuotientVertexIdeal]
  exact_mod_cast Iff.rfl

end FiniteStalkAndCotangent

section GlobalRegularity

variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V) [Finite (G ⧸ ρ.ker)]
  [Invertible (Nat.card (G ⧸ ρ.ker) : K)]

/-- When the effective quotient `G ⧸ ρ.ker` is finite of order invertible in `K` and `G` is
generated by its pseudoreflections together with `ρ.ker`, the invariant subalgebra `Sym_K(V*)^G` is
a regular Noetherian ring. -/
theorem isRegularRing_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_sup_ker_eq_top
    (hG : ρ.pseudoreflectionSubgroup ⊔ ρ.ker = ⊤) :
    IsRegularRing ρ.dual.symmetricAlgebraInvariants := by
  obtain ⟨f, _, hbij⟩ :=
  exists_bijective_aeval_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_sup_ker_eq_top
    ρ hG
  exact IsRegularRing.of_ringEquiv
    (AlgEquiv.ofBijective (MvPolynomial.aeval (R := K) f) hbij).toRingEquiv

/-- When the effective quotient `G ⧸ ρ.ker` is finite of order invertible in `K` and `G` is
generated by its pseudoreflections together with `ρ.ker`, every point of the quotient scheme `X_ρ`
is regular: `X_ρ.regularLocus = Set.univ`. -/
theorem regularLocus_invariantQuotientScheme_eq_univ_of_pseudoreflectionSubgroup_sup_ker_eq_top
    (hG : ρ.pseudoreflectionSubgroup ⊔ ρ.ker = ⊤) :
    ρ.invariantQuotientScheme.regularLocus = Set.univ := by
  have : IsRegularRing ρ.dual.symmetricAlgebraInvariants :=
    ρ.isRegularRing_symmetricAlgebraInvariants_dual_of_pseudoreflectionSubgroup_sup_ker_eq_top hG
  change (Spec (CommRingCat.of ρ.dual.symmetricAlgebraInvariants)).regularLocus = Set.univ
  rw [Scheme.regularLocus_Spec]
  exact TauCeti.Excellence.regularLocus_eq_univ ρ.dual.symmetricAlgebraInvariants

/-- When the effective quotient `G ⧸ ρ.ker` is finite of order invertible in `K` and `G` is
generated by its pseudoreflections together with `ρ.ker`, the origin vertex `v_ρ` lies in the
regular locus of `X_ρ`. -/
theorem invariantQuotientVertex_mem_regularLocus_of_pseudoreflectionSubgroup_sup_ker_eq_top
    (hG : ρ.pseudoreflectionSubgroup ⊔ ρ.ker = ⊤) :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus := by
  rw [ρ.regularLocus_invariantQuotientScheme_eq_univ_of_pseudoreflectionSubgroup_sup_ker_eq_top hG]
  exact Set.mem_univ _

end GlobalRegularity

section VertexSingularityCriterion

variable {K G V : Type u} [Field K] [CharZero K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V)

/-- Over a field `K` of characteristic zero, for a finite group `G` acting linearly on a
finite-dimensional `K`-vector space `V`, the origin vertex `v_ρ` lies in `X_ρ.regularLocus` if and
only if `G` is generated by the pseudoreflections of `ρ` together with `ρ.ker`. -/
theorem invariantQuotientVertex_mem_regularLocus_iff :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus ↔
      ρ.pseudoreflectionSubgroup ⊔ ρ.ker = ⊤ := by
  have : Finite (G ⧸ ρ.ker) := Finite.of_surjective _ (QuotientGroup.mk'_surjective ρ.ker)
  refine ⟨fun hv ↦ ?_, fun hG ↦ ?_⟩
  · have hRegV : IsRegularLocalRing (Localization.AtPrime ρ.invariantQuotientVertexIdeal) :=
      ρ.invariantQuotientVertex_mem_regularLocus_iff_isRegularLocalRing.mp hv
    have : IsRegularLocalRing (Localization.AtPrime
        ((HomogeneousIdeal.irrelevant
          (homogeneousSubmodule K (Module.Dual K V))).toIdeal.under
          ρ.dual.symmetricAlgebraInvariants)) :=
      @IsRegularLocalRing.of_ringEquiv _ _ hRegV _ _
        ρ.localizationInvariantQuotientVertexIdealRingEquiv
    obtain ⟨f, hf, hbij⟩ :=
      ρ.dual.exists_bijective_aeval_symmetricAlgebraInvariants_of_isRegularLocalRing
    obtain ⟨d, hd⟩ := Classical.axiomOfChoice hf
    clear hf
    have hfd : ∀ i, (f i : SymmetricAlgebra K (Module.Dual K V)) ∈
        homogeneousSubmodule K (Module.Dual K V) (d i) :=
      fun i ↦ (hd i).2
    clear hd
    have hinj : Function.Injective (ρ.ofQuotient ρ.ker) :=
      (ρ.injective_ofQuotient_iff ρ.ker).mpr rfl
    refine ρ.pseudoreflectionSubgroup_ofQuotient_ker_eq_top_iff.mp ?_
    revert f
    rw [← ρ.symmetricAlgebraInvariants_dual_ofQuotient ρ.ker]
    intro f hbij hfd
    exact pseudoreflectionSubgroup_eq_top_of_bijective_aeval_symmetricAlgebraInvariants_dual
      (ρ.ofQuotient ρ.ker) hinj hfd hbij
  · let : Invertible (Nat.card (G ⧸ ρ.ker) : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact ρ.invariantQuotientVertex_mem_regularLocus_of_pseudoreflectionSubgroup_sup_ker_eq_top hG

/-- Over a field `K` of characteristic zero, for a finite group `G` acting linearly on a
finite-dimensional `K`-vector space `V`, the origin vertex `v_ρ` lies in the singular locus
`(X_ρ.regularLocus)ᶜ` if and only if `ρ.pseudoreflectionSubgroup ⊔ ρ.ker ≠ ⊤`. -/
theorem invariantQuotientVertex_notMem_regularLocus_iff :
    ρ.invariantQuotientVertex ∉ ρ.invariantQuotientScheme.regularLocus ↔
      ρ.pseudoreflectionSubgroup ⊔ ρ.ker ≠ ⊤ :=
  ρ.invariantQuotientVertex_mem_regularLocus_iff.not

/-- For a faithful linear representation `ρ` of a finite group `G` on a finite-dimensional vector
space `V` over a characteristic-zero field `K`, the origin vertex `v_ρ` lies in `X_ρ.regularLocus`
if and only if `G` is generated by the pseudoreflections of `ρ`. -/
theorem invariantQuotientVertex_mem_regularLocus_iff_of_injective
    (hρ : Function.Injective ρ) :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus ↔
      ρ.pseudoreflectionSubgroup = ⊤ := by
  rw [ρ.invariantQuotientVertex_mem_regularLocus_iff, ρ.ker_eq_bot hρ, sup_bot_eq]

/-- For a pseudoreflection-free linear representation `ρ` of a finite group `G` on a
finite-dimensional vector space `V` over a characteristic-zero field `K`, the origin vertex `v_ρ`
lies in `X_ρ.regularLocus` if and only if every element of `G` acts as `LinearMap.id` on `V`. -/
theorem invariantQuotientVertex_mem_regularLocus_iff_ker_eq_top_of_pseudoreflectionSubgroup_eq_bot
    (hR : ρ.pseudoreflectionSubgroup = ⊥) :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus ↔
      ∀ g : G, ρ g = LinearMap.id := by
  rw [ρ.invariantQuotientVertex_mem_regularLocus_iff, hR, bot_sup_eq, Subgroup.eq_top_iff']
  exact forall_congr' fun g ↦ MonoidHom.mem_ker.trans (by rw [Module.End.one_eq_id])

/-- If `ρ` is both faithful and pseudoreflection-free over a characteristic-zero field `K`, with `G`
finite and `V` finite-dimensional, then `v_ρ ∈ X_ρ.regularLocus` if and only if `G` is trivial. -/
theorem invariantQuotientVertex_mem_regularLocus_iff_subsingleton
    (hρ : Function.Injective ρ) (hR : ρ.pseudoreflectionSubgroup = ⊥) :
    ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus ↔ Subsingleton G := by
  rw [ρ.invariantQuotientVertex_mem_regularLocus_iff_ker_eq_top_of_pseudoreflectionSubgroup_eq_bot
    hR]
  refine ⟨fun h ↦ ⟨fun g₁ g₂ ↦ hρ ?_⟩, fun h g ↦ ?_⟩
  · rw [h g₁, h g₂]
  · rw [Subsingleton.elim g 1, map_one, Module.End.one_eq_id]

end VertexSingularityCriterion

section Witnesses

/-- The reflection representation of `ℤˣ = {±1}` on `ℚ × ℚ`, acting by `u • (x, y) = (u • x, y)` so
that `-1` sends `(x, y)` to `(-x, y)`. -/
@[expose]
def planarReflection : Representation ℚ ℤˣ (ℚ × ℚ) where
  toFun u := (((u : ℤ) : ℚ) • LinearMap.id).prodMap LinearMap.id
  map_one' := by
    ext <;> simp
  map_mul' u v := by
    ext <;> simp

@[simp, grind =]
theorem planarReflection_apply (u : ℤˣ) (p : ℚ × ℚ) :
    planarReflection u p = (((u : ℤ) : ℚ) * p.1, p.2) :=
  rfl

/-- The planar reflection representation of `ℤˣ` on `ℚ × ℚ` is faithful. -/
theorem planarReflection_injective : Function.Injective planarReflection := by
  intro u v huv
  have h1 := congrArg Prod.fst (LinearMap.congr_fun huv (1, 0))
  simp only [planarReflection_apply, mul_one, Int.cast_inj] at h1
  exact Units.ext h1

private lemma fixedSubmodule_neg_id_rat :
    (-LinearMap.id : ℚ →ₗ[ℚ] ℚ).fixedSubmodule = ⊥ := by
  ext x
  simp only [LinearMap.mem_fixedSubmodule_iff, LinearMap.neg_apply, LinearMap.id_apply,
    Submodule.mem_bot, neg_eq_self]

private lemma fixedSubmodule_id_rat :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).fixedSubmodule = ⊤ := by
  ext x
  simp only [LinearMap.mem_fixedSubmodule_iff, LinearMap.id_apply, Submodule.mem_top]

/-- The reflection representation `planarReflection` on `ℚ × ℚ` is generated by pseudoreflections:
`-1 ∈ ℤˣ` fixes the line `{0} × ℚ` of codimension `1`. -/
theorem pseudoreflectionSubgroup_planarReflection :
    planarReflection.pseudoreflectionSubgroup = ⊤ := by
  have hmap : planarReflection (-1) = (-LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap LinearMap.id := by
    ext <;> simp
  have hker : (planarReflection (-1)).fixedSubmodule = LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) := by
    rw [hmap, LinearMap.fixedSubmodule_prodMap, fixedSubmodule_neg_id_rat, fixedSubmodule_id_rat]
    ext ⟨x, y⟩
    simp [Submodule.mem_prod]
  have hfin : Module.finrank ℚ ((ℚ × ℚ) ⧸ (planarReflection (-1)).fixedSubmodule) = 1 := by
    have hsurj : Function.Surjective (LinearMap.fst ℚ ℚ ℚ) := fun x ↦ ⟨(x, 0), rfl⟩
    let e : ((ℚ × ℚ) ⧸ (planarReflection (-1)).fixedSubmodule) ≃ₗ[ℚ] ℚ :=
      (Submodule.quotEquivOfEq _ _ hker).trans
        ((LinearMap.fst ℚ ℚ ℚ).quotKerEquivOfSurjective hsurj)
    rw [e.finrank_eq, Module.finrank_self]
  have hmem : (-1 : ℤˣ) ∈ planarReflection.pseudoreflectionSubgroup :=
    planarReflection.mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one hfin
  rw [Subgroup.eq_top_iff']
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_mem _
  · exact hmem

/-- The origin vertex of the quotient of `ℚ × ℚ` by `planarReflection` lies in the regular locus. -/
theorem planarReflection_invariantQuotientVertex_mem_regularLocus :
    planarReflection.invariantQuotientVertex ∈
      planarReflection.invariantQuotientScheme.regularLocus :=
  planarReflection.invariantQuotientVertex_mem_regularLocus_iff.mpr
    (by rw [pseudoreflectionSubgroup_planarReflection, top_sup_eq])

/-- The central-inversion (`A₁` quadric cone) representation of `ℤˣ = {±1}` on `ℚ × ℚ`, acting by
`u • (x, y) = (u • x, u • y)` so that `-1` sends `(x, y)` to `(-x, -y)`. -/
@[expose]
def planarConeInversion : Representation ℚ ℤˣ (ℚ × ℚ) where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := by
    ext <;> simp
  map_mul' u v := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    ext <;> simp <;> ring

@[simp, grind =]
theorem planarConeInversion_apply (u : ℤˣ) (p : ℚ × ℚ) :
    planarConeInversion u p = (((u : ℤ) : ℚ) * p.1, ((u : ℤ) : ℚ) * p.2) :=
  rfl

/-- The central-inversion representation `planarConeInversion` on `ℚ × ℚ` is faithful. -/
theorem planarConeInversion_injective : Function.Injective planarConeInversion := by
  intro u v huv
  have h1 := congrArg Prod.fst (LinearMap.congr_fun huv (1, 0))
  simp only [planarConeInversion_apply, mul_one, Int.cast_inj] at h1
  exact Units.ext h1

/-- The kernel of `planarConeInversion` is trivial. -/
theorem ker_planarConeInversion : planarConeInversion.ker = ⊥ :=
  planarConeInversion.ker_eq_bot planarConeInversion_injective

/-- The central-inversion representation `planarConeInversion` on `ℚ × ℚ` admits no
pseudoreflections: `1` has fixed-space codimension `0`, while `-1` fixes only `(0, 0)` of
codimension `2`. -/
theorem pseudoreflectionSubgroup_planarConeInversion :
    planarConeInversion.pseudoreflectionSubgroup = ⊥ := by
  refine le_bot_iff.mp (planarConeInversion.pseudoreflectionSubgroup_le_iff.mpr fun u hu ↦ ?_)
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact absurd rfl (planarConeInversion.ne_one_of_finrank_quotient_fixedSubmodule_eq_one hu)
  · have hbot : (planarConeInversion (-1)).fixedSubmodule = ⊥ := by
      ext ⟨x, y⟩
      simp only [LinearMap.mem_fixedSubmodule_iff, planarConeInversion_apply, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, Prod.mk.injEq, neg_eq_self,
        Submodule.mem_bot, Prod.mk_eq_zero]
    have hfin : Module.finrank ℚ ((ℚ × ℚ) ⧸ (planarConeInversion (-1)).fixedSubmodule) = 2 := by
      let e : ((ℚ × ℚ) ⧸ (planarConeInversion (-1)).fixedSubmodule) ≃ₗ[ℚ] ℚ × ℚ :=
        (Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
      rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega

/-- The origin vertex of the `A₁` quadric cone quotient `(ℚ × ℚ) / {±1}` lies outside the regular
locus (i.e., in the singular locus). -/
theorem planarConeInversion_invariantQuotientVertex_notMem_regularLocus :
    planarConeInversion.invariantQuotientVertex ∉
      planarConeInversion.invariantQuotientScheme.regularLocus := by
  rw [planarConeInversion.invariantQuotientVertex_mem_regularLocus_iff_subsingleton
    planarConeInversion_injective pseudoreflectionSubgroup_planarConeInversion]
  exact fun h ↦ absurd (Subsingleton.elim (1 : ℤˣ) (-1)) (by decide)

/-- Non-vacuity witness: there exists a faithful representation of `ℤˣ` on `ℚ × ℚ` whose invariant
quotient vertex lies in the regular locus. -/
theorem exists_invariantQuotientVertex_mem_regularLocus :
    ∃ ρ : Representation ℚ ℤˣ (ℚ × ℚ),
      Function.Injective ρ ∧
        ρ.invariantQuotientVertex ∈ ρ.invariantQuotientScheme.regularLocus :=
  ⟨planarReflection, planarReflection_injective,
    planarReflection_invariantQuotientVertex_mem_regularLocus⟩

/-- Non-tautology witness: there exists a faithful representation of `ℤˣ` on `ℚ × ℚ` whose invariant
quotient vertex does not lie in the regular locus. -/
theorem exists_invariantQuotientVertex_notMem_regularLocus :
    ∃ ρ : Representation ℚ ℤˣ (ℚ × ℚ),
      Function.Injective ρ ∧
        ρ.invariantQuotientVertex ∉ ρ.invariantQuotientScheme.regularLocus :=
  ⟨planarConeInversion, planarConeInversion_injective,
    planarConeInversion_invariantQuotientVertex_notMem_regularLocus⟩

end Witnesses

end Representation
