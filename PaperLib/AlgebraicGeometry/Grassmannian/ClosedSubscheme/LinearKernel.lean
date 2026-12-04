module

public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.RingTheory.FittingIdeal.Content

import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

-- Proof-only: expose `baseChangeMkQ` body for base change of `linearKerIdeal`.
import all Mathlib.RingTheory.Grassmannian

/-!
# Linear-Kernel Loci and Closed Sections from Projective Quotients

Let `R` be a commutative ring, let `M` be an `R`-module, let `P` be a projective `R`-module, let
`ψ : M →ₗ[R] P` be an `R`-linear map, and let `k : ℕ`. This module constructs:
- `Module.Grassmannian.linearKerIdeal ψ N`: the `1 × 1` minors (Ohm--Rush content) ideal of
  `N.toSubmodule.map (ψ.baseChange A) ≤ A ⊗[R] P`, commuting with scalar extension along any
  `R`-algebra homomorphism and vanishing if and only if
  `N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`.
- `Module.Grassmannian.schemeLinearKerLocus k ψ`: the glued quasi-coherent ideal sheaf on
  `scheme R M k` representing on affine `R`-schemes the subfunctor of points satisfying
  `N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`.
- When `P` is finitely generated projective of constant stalk rank `k` and `ψ` is surjective,
  `Module.Grassmannian.sectionOfSurjective ψ hψ hP : Spec (.of R) ⟶ scheme R M k` is a
  closed-immersion section factoring through the canonical isomorphism
  `linearKerSectionIso ψ hψ hP : Spec (.of R) ≅ (schemeLinearKerLocus k ψ).subscheme`, with
  kernel ideal sheaf `schemeLinearKerLocus k ψ`, accompanied by concrete `ℤ`-witnesses.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

* `Module.Grassmannian.linearKerIdeal`, `Module.Grassmannian.linearKerIdeal_def`,
  `Module.Grassmannian.linearKerIdeal_map`, `Module.Grassmannian.linearKerIdeal_eq_bot_iff`,
  `Module.Grassmannian.eq_ofSurjective_of_le_ker_baseChange`:
  Ohm--Rush content ideal, base-change naturality, vanishing criterion, and uniqueness for
  projective quotients of rank `k`.
* `Module.Grassmannian.schemeLinearKerLocus`, `Module.Grassmannian.schemeLinearKerLocus_def`,
  `Module.Grassmannian.schemeLinearKerLocus_le_ker_toSchemeHom_iff`,
  `Module.Grassmannian.schemeLinearKerLocusHomEquiv`,
  `Module.Grassmannian.schemeLinearKerLocusHomEquiv_apply_comp_subschemeι`,
  `Module.Grassmannian.toSchemeHom_schemeLinearKerLocusHomEquiv_symm_apply`:
  quasi-coherent ideal sheaf and affine universal property for `N ≤ ker(ψ_A)`.
* `Module.Grassmannian.sectionOfSurjective`, `Module.Grassmannian.sectionOfSurjective_def`,
  `Module.Grassmannian.sectionOfSurjective_toSpec`, `Module.Grassmannian.linearKerSectionIso`,
  `Module.Grassmannian.linearKerSectionIso_hom_subschemeι`,
  `Module.Grassmannian.isClosedImmersion_sectionOfSurjective`,
  `Module.Grassmannian.ker_sectionOfSurjective`:
  classifying section of a surjective map onto a rank-`k` finite projective module and its
  isomorphism onto `(schemeLinearKerLocus k ψ).subscheme`.
* `Module.Grassmannian.exists_linearKerIdeal_eq_bot_and_ne_bot_int`,
  `Module.Grassmannian.exists_ne_sectionOfSurjective_fin_two_int`:
  concrete `ℤ`-witnesses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module Scheme.IdealSheafData

namespace Module.Grassmannian

/-! ### Auxiliary uniqueness helper on affine covers -/

section Aux

universe u

private theorem inv_hom_of_unique_affine {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} {I : (scheme R M k).IdealSheafData} {s : Spec (.of R) ⟶ scheme R M k} (hIs : I ≤ s.ker)
    (huniq : ∀ {C : CommRingCat.{u}} (f : Spec C ⟶ scheme R M k) (φ : CommRingCat.of R ⟶ C),
      f ≫ toSpec R M k = Spec.map φ → I ≤ f.ker → f = Spec.map φ ≫ s) :
    (I.subschemeι ≫ toSpec R M k) ≫
        IsClosedImmersion.lift I.subschemeι s (I.ker_subschemeι.trans_le hIs) =
      𝟙 I.subscheme := by
  refine I.subscheme.affineCover.hom_ext _ _ fun i ↦ ?_
  let W := I.subscheme.affineCover.X i
  let h : Spec Γ(W, ⊤) ⟶ I.subscheme := W.isoSpec.inv ≫ I.subscheme.affineCover.f i
  let φ : CommRingCat.of R ⟶ Γ(W, ⊤) := Spec.preimage ((h ≫ I.subschemeι) ≫ toSpec R M k)
  have hφ : (h ≫ I.subschemeι) ≫ toSpec R M k = Spec.map φ := (Spec.map_preimage _).symm
  have hker : I ≤ (h ≫ I.subschemeι).ker :=
    I.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp h I.subschemeι)
  rw [← cancel_epi W.isoSpec.inv, ← cancel_mono I.subschemeι, Category.comp_id]
  calc
    (W.isoSpec.inv ≫ (I.subscheme.affineCover.f i ≫
        (I.subschemeι ≫ toSpec R M k) ≫
          IsClosedImmersion.lift I.subschemeι s (I.ker_subschemeι.trans_le hIs))) ≫ I.subschemeι
      = ((h ≫ I.subschemeι) ≫ toSpec R M k) ≫ s := by
        simp only [h, Category.assoc, IsClosedImmersion.lift_fac]
    _ = Spec.map φ ≫ s := by rw [hφ]
    _ = h ≫ I.subschemeι := (huniq (h ≫ I.subschemeι) φ hφ hker).symm
    _ = (W.isoSpec.inv ≫ I.subscheme.affineCover.f i) ≫ I.subschemeι := rfl

end Aux

/-! ### 1. Pointwise linear-kernel ideals -/

section LinearKerDef

universe u v₁ v₂ w

variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M]
  {P : Type v₂} [AddCommGroup P] [Module R P]
  {k : ℕ} {A : Type w} [CommRing A] [Algebra R A]

/-- For an `R`-linear map `ψ : M →ₗ[R] P` and a Grassmannian point `N ∈ G(k, A ⊗[R] M; A)`,
`linearKerIdeal ψ N : Ideal A` is the `1 × 1` minors (Ohm--Rush content) ideal of
`N.toSubmodule.map (ψ.baseChange A) ≤ A ⊗[R] P`. -/
noncomputable def linearKerIdeal (ψ : M →ₗ[R] P) (N : G(k, A ⊗[R] M; A)) : Ideal A :=
  (N.toSubmodule.map (ψ.baseChange A)).minorsIdeal 1

/-- Definitional expansion of `linearKerIdeal ψ N` as the `1 × 1` minors ideal of
`N.toSubmodule.map (ψ.baseChange A)`. -/
theorem linearKerIdeal_def (ψ : M →ₗ[R] P) (N : G(k, A ⊗[R] M; A)) :
    linearKerIdeal ψ N = (N.toSubmodule.map (ψ.baseChange A)).minorsIdeal 1 :=
  (rfl)

end LinearKerDef

section LinearKerPoints

universe u v₁ v₂ w

variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M]
  {P : Type v₂} [AddCommGroup P] [Module R P] [Module.Projective R P]
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- `linearKerIdeal ψ` commutes with scalar extension along any `R`-algebra homomorphism
`g : A →ₐ[R] B`. -/
@[simp, grind =]
theorem linearKerIdeal_map (g : A →ₐ[R] B) (ψ : M →ₗ[R] P) (N : G(k, A ⊗[R] M; A)) :
    linearKerIdeal ψ (map g N) = Ideal.map g (linearKerIdeal ψ N) := by
  algebraize [g.toRingHom]
  have hg : IsScalarTower.toAlgHom R A B = g := AlgHom.ext fun _ ↦ rfl
  rw [← hg]
  let j : A ⊗[R] P →ₗ[A] B ⊗[R] P :=
    (AlgebraTensorModule.cancelBaseChange R A B B P).toLinearMap.restrictScalars A ∘ₗ
      TensorProduct.mk A B (A ⊗[R] P) 1
  have hBC : IsBaseChange B j :=
    IsBaseChange.of_equiv (AlgebraTensorModule.cancelBaseChange R A B B P) fun _ ↦ rfl
  have himg : (map (IsScalarTower.toAlgHom R A B) N).toSubmodule.map (ψ.baseChange B) =
      Submodule.span B (j '' (N.toSubmodule.map (ψ.baseChange A) : Set (A ⊗[R] P))) := by
    rw [map_toAlgHom_toSubmodule, ker_baseChangeMkQ, Submodule.map_span, Submodule.map_coe,
      ← Set.image_comp, ← Set.image_comp]
    congr 2; apply funext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul a m => simp [j, Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  rw [linearKerIdeal_def, himg, hBC.minorsIdeal_one_span_image, linearKerIdeal_def]; rfl

/-- `linearKerIdeal ψ N` vanishes iff `N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`. -/
theorem linearKerIdeal_eq_bot_iff (ψ : M →ₗ[R] P) (N : G(k, A ⊗[R] M; A)) :
    linearKerIdeal ψ N = ⊥ ↔ N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A) := by
  rw [linearKerIdeal_def, ← le_bot_iff, Submodule.minorsIdeal_one_le_iff_le_smul_top,
    Submodule.bot_smul, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

/-- When `ψ : M →ₗ[R] P` is surjective onto a finitely generated projective `R`-module `P` of
constant stalk rank `k`, `ofSurjective (ψ.baseChange A) ...` is the unique point
`N ∈ G(k, A ⊗[R] M; A)` satisfying `N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`. -/
theorem eq_ofSurjective_of_le_ker_baseChange [Module.Finite R P] (ψ : M →ₗ[R] P)
    (hψ : Function.Surjective ψ) (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k)
    (N : G(k, A ⊗[R] M; A)) (hN : N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)) :
    N = ofSurjective (ψ.baseChange A) (LinearMap.baseChange_surjective A hψ)
      (fun p ↦ (Module.rankAtStalk_baseChange p).trans (hP _)) := by
  let φ : ((A ⊗[R] M) ⧸ N.toSubmodule) →ₗ[A] A ⊗[R] P :=
    Submodule.liftQ N.toSubmodule (ψ.baseChange A) hN
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, rfl⟩ := LinearMap.baseChange_surjective A hψ y
    exact ⟨N.toSubmodule.mkQ x, rfl⟩
  have hbij : Function.Bijective φ :=
    bijective_of_surjective_of_rankAtStalk_eq hφ_surj fun m _ ↦ by
      rw [N.rankAtStalk_eq, Module.rankAtStalk_baseChange, hP]
  ext x
  rw [toSubmodule_ofSurjective, LinearMap.mem_ker]
  exact ⟨fun hx ↦ hN hx, fun hx ↦
    (Submodule.Quotient.mk_eq_zero _).1 (hbij.1 (hx.trans (map_zero φ).symm))⟩

end LinearKerPoints

/-! ### 2. Linear-kernel closed subschemes and sections from projective quotients -/

section LinearKerScheme

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {P : Type*} [AddCommGroup P] [Module R P] [Module.Projective R P] {k : ℕ}

variable (k) in
/-- The quasi-coherent ideal sheaf `𝒥_{k, ψ}` on `scheme R M k` cutting out the closed subscheme
`W_Gr(k, ψ)` of points `N` satisfying `N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`. -/
noncomputable def schemeLinearKerLocus (ψ : M →ₗ[R] P) : (scheme R M k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := M) (k := k) (linearKerIdeal ψ)
    fun g N ↦ linearKerIdeal_map g ψ N

/-- Definitional expansion of `schemeLinearKerLocus` via `schemeIdealLocus`. -/
theorem schemeLinearKerLocus_def (ψ : M →ₗ[R] P) :
    schemeLinearKerLocus k ψ =
      schemeIdealLocus (R := R) (M := M) (k := k) (linearKerIdeal ψ)
        (fun g N ↦ linearKerIdeal_map g ψ N) :=
  (rfl)

/-- Universal property of `schemeLinearKerLocus k ψ`: a classifying morphism `toSchemeHom N`
factors through `(schemeLinearKerLocus k ψ).subscheme` if and only if
`N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`. -/
theorem schemeLinearKerLocus_le_ker_toSchemeHom_iff (ψ : M →ₗ[R] P)
    {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    schemeLinearKerLocus k ψ ≤ (toSchemeHom N).ker ↔
      N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A) :=
  (schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := M) (k := k)
    (linearKerIdeal ψ) (fun g N ↦ linearKerIdeal_map g ψ N) N).trans
    (linearKerIdeal_eq_bot_iff ψ N)

variable (k) in
/-- `(schemeLinearKerLocus k ψ).subscheme` represents on affine `R`-schemes the subfunctor of
Grassmannian points `N ∈ G(k, A ⊗[R] M; A)` satisfying
`N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)`. -/
noncomputable def schemeLinearKerLocusHomEquiv (ψ : M →ₗ[R] P) (A : Type u) [CommRing A]
    [Algebra R A] :
    {N : G(k, A ⊗[R] M; A) // N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)} ≃
      {h : Spec (.of A) ⟶ (schemeLinearKerLocus k ψ).subscheme //
        h ≫ (schemeLinearKerLocus k ψ).subschemeι ≫ toSpec R M k =
          Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (Equiv.subtypeEquivRight fun N ↦ (linearKerIdeal_eq_bot_iff ψ N).symm).trans
    (schemeIdealLocusHomEquiv (R := R) (M := M) (k := k)
      (linearKerIdeal ψ) (fun g N ↦ linearKerIdeal_map g ψ N) A)

/-- Composing the morphism attached to `N` by `schemeLinearKerLocusHomEquiv` with `subschemeι`
recovers `toSchemeHom N.1`. -/
@[reassoc (attr := simp)]
theorem schemeLinearKerLocusHomEquiv_apply_comp_subschemeι (ψ : M →ₗ[R] P)
    {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(k, A ⊗[R] M; A) // N.toSubmodule ≤ LinearMap.ker (ψ.baseChange A)}) :
    (schemeLinearKerLocusHomEquiv k ψ A N).1 ≫ (schemeLinearKerLocus k ψ).subschemeι =
      toSchemeHom N.1 :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := M) (k := k)
    (linearKerIdeal ψ) (fun g N ↦ linearKerIdeal_map g ψ N) _

/-- The classifying morphism of the point extracted by `(schemeLinearKerLocusHomEquiv k ψ A).symm h`
equals `h.1 ≫ subschemeι`. -/
@[simp]
theorem toSchemeHom_schemeLinearKerLocusHomEquiv_symm_apply (ψ : M →ₗ[R] P)
    {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ (schemeLinearKerLocus k ψ).subscheme //
      h ≫ (schemeLinearKerLocus k ψ).subschemeι ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeLinearKerLocusHomEquiv k ψ A).symm h).1 =
      h.1 ≫ (schemeLinearKerLocus k ψ).subschemeι :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := M) (k := k)
    (linearKerIdeal ψ) (fun g N ↦ linearKerIdeal_map g ψ N) h

section ClosedSection

variable [Module.Finite R P]

/-- Classifying section `Spec (.of R) ⟶ scheme R M k` associated to a surjective `R`-linear map
`ψ : M →ₗ[R] P` onto a finitely generated projective `R`-module `P` of constant stalk rank `k`,
corresponding to `ker(ψ_R) ∈ G(k, R ⊗[R] M; R)`. -/
noncomputable def sectionOfSurjective (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    Spec (.of R) ⟶ scheme R M k :=
  toSchemeHom (ofSurjective (ψ.baseChange R) (LinearMap.baseChange_surjective R hψ)
    (fun p ↦ (Module.rankAtStalk_baseChange p).trans (hP _)))

/-- Definitional expansion of `sectionOfSurjective` via `toSchemeHom` and `ofSurjective`. -/
theorem sectionOfSurjective_def (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    sectionOfSurjective ψ hψ hP =
      toSchemeHom (ofSurjective (ψ.baseChange R) (LinearMap.baseChange_surjective R hψ)
        (fun p ↦ (Module.rankAtStalk_baseChange p).trans (hP _))) :=
  (rfl)

/-- `sectionOfSurjective ψ hψ hP` is a section of the structure morphism `toSpec R M k`. -/
@[reassoc (attr := simp)]
theorem sectionOfSurjective_toSpec (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    sectionOfSurjective ψ hψ hP ≫ toSpec R M k = 𝟙 (Spec (.of R)) := by
  rw [sectionOfSurjective_def, toSchemeHom_toSpec]
  have hid : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := rfl
  rw [hid, Spec.map_id]

private theorem schemeLinearKerLocus_le_ker_sectionOfSurjective (ψ : M →ₗ[R] P)
    (hψ : Function.Surjective ψ) (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    schemeLinearKerLocus k ψ ≤ (sectionOfSurjective ψ hψ hP).ker := by
  rw [sectionOfSurjective_def, schemeLinearKerLocus_le_ker_toSchemeHom_iff,
    toSubmodule_ofSurjective]

private theorem eq_specMap_comp_sectionOfSurjective (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) {C : CommRingCat.{u}}
    (f : Spec C ⟶ scheme R M k) (φ : CommRingCat.of R ⟶ C)
    (hf : f ≫ toSpec R M k = Spec.map φ) (hker : schemeLinearKerLocus k ψ ≤ f.ker) :
    f = Spec.map φ ≫ sectionOfSurjective ψ hψ hP := by
  let : Algebra R C := φ.hom.toAlgebra
  have hφ : Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    change Spec.map φ = Spec.map (CommRingCat.ofHom φ.hom)
    rw [CommRingCat.ofHom_hom]
  obtain ⟨N, rfl⟩ := exists_toSchemeHom_eq f (hf.trans hφ)
  have hle : N.toSubmodule ≤ LinearMap.ker (ψ.baseChange C) :=
    (schemeLinearKerLocus_le_ker_toSchemeHom_iff ψ N).1 hker
  let N₀ := ofSurjective (ψ.baseChange R) (LinearMap.baseChange_surjective R hψ)
    (fun p ↦ (Module.rankAtStalk_baseChange p).trans (hP _))
  have hmap_le : (map (Algebra.ofId R C) N₀).toSubmodule ≤ LinearMap.ker (ψ.baseChange C) := by
    rw [← linearKerIdeal_eq_bot_iff, linearKerIdeal_map,
      (linearKerIdeal_eq_bot_iff ψ N₀).2 (by rw [toSubmodule_ofSurjective]), Ideal.map_bot]
  have hN_eq : N = map (Algebra.ofId R C) N₀ :=
    (eq_ofSurjective_of_le_ker_baseChange ψ hψ hP N hle).trans
      (eq_ofSurjective_of_le_ker_baseChange ψ hψ hP _ hmap_le).symm
  rw [hN_eq, toSchemeHom_map, sectionOfSurjective_def, hφ]; rfl

/-- Canonical scheme isomorphism `Spec (.of R) ≅ (schemeLinearKerLocus k ψ).subscheme` factoring
`sectionOfSurjective ψ hψ hP` when `ψ : M →ₗ[R] P` is surjective onto a finitely generated
projective `R`-module of constant stalk rank `k`. -/
noncomputable def linearKerSectionIso (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    Spec (.of R) ≅ (schemeLinearKerLocus k ψ).subscheme where
  hom := IsClosedImmersion.lift (schemeLinearKerLocus k ψ).subschemeι
    (sectionOfSurjective ψ hψ hP)
    ((schemeLinearKerLocus k ψ).ker_subschemeι.trans_le
      (schemeLinearKerLocus_le_ker_sectionOfSurjective ψ hψ hP))
  inv := (schemeLinearKerLocus k ψ).subschemeι ≫ toSpec R M k
  hom_inv_id := by
    rw [← Category.assoc, IsClosedImmersion.lift_fac, sectionOfSurjective_toSpec]
  inv_hom_id := inv_hom_of_unique_affine
    (schemeLinearKerLocus_le_ker_sectionOfSurjective ψ hψ hP)
    (eq_specMap_comp_sectionOfSurjective ψ hψ hP)

/-- Composing `(linearKerSectionIso ψ hψ hP).hom` with `(schemeLinearKerLocus k ψ).subschemeι`
recovers `sectionOfSurjective ψ hψ hP`. -/
@[reassoc (attr := simp)]
theorem linearKerSectionIso_hom_subschemeι (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    (linearKerSectionIso ψ hψ hP).hom ≫ (schemeLinearKerLocus k ψ).subschemeι =
      sectionOfSurjective ψ hψ hP :=
  IsClosedImmersion.lift_fac _ _ _

/-- `sectionOfSurjective ψ hψ hP` is a closed immersion of schemes. -/
instance isClosedImmersion_sectionOfSurjective (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    IsClosedImmersion (sectionOfSurjective ψ hψ hP) :=
  Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (sectionOfSurjective_toSpec ψ hψ hP)

/-- The kernel ideal sheaf of the closed-immersion section `sectionOfSurjective ψ hψ hP` equals
`schemeLinearKerLocus k ψ`. -/
@[simp]
theorem ker_sectionOfSurjective (ψ : M →ₗ[R] P) (hψ : Function.Surjective ψ)
    (hP : ∀ p : PrimeSpectrum R, Module.rankAtStalk P p = k) :
    (sectionOfSurjective ψ hψ hP).ker = schemeLinearKerLocus k ψ := by
  rw [← linearKerSectionIso_hom_subschemeι ψ hψ hP, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]

end ClosedSection

end LinearKerScheme

/-! ### 3. Concrete `[Nontrivial]` linear-kernel witnesses over `ℤ` -/

section IntWitnesses

private def projInt (i : Fin 2) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj i

private theorem projInt_surjective (i : Fin 2) : Function.Surjective (projInt i) := fun v ↦
  ⟨Pi.single i (v 0), by ext j; fin_cases j; simp [projInt]⟩

private noncomputable def pointOfChartInt (i : Fin 2) :=
  ((chartBaseChangeEquiv ℤ ℤ (fun _ : Fin 1 ↦ (Pi.single i 1 : Fin 2 → ℤ))).symm
    ⟨projInt i, fun j ↦ by fin_cases j; ext l; fin_cases l; simp [projInt]⟩).1

private theorem toSubmodule_pointOfChartInt (i : Fin 2) :
    (pointOfChartInt i).toSubmodule = LinearMap.ker ((projInt i).liftBaseChange ℤ) :=
  toSubmodule_chartBaseChangeEquiv_symm_apply _ _

private theorem ker_liftBaseChange_projInt (i : Fin 2) :
    LinearMap.ker ((projInt i).liftBaseChange ℤ) = LinearMap.ker ((projInt i).baseChange ℤ) := by
  have hcomp : (TensorProduct.lid ℤ (Fin 1 → ℤ)).toLinearMap ∘ₗ (projInt i).baseChange ℤ =
      (projInt i).liftBaseChange ℤ := by ext m j; simp
  rw [← hcomp, LinearEquiv.ker_comp]

/-- Over `ℤ`, the rank-`1` Grassmannian of `Fin 2 → ℤ` contains both a `ℤ`-point at which the
linear-kernel ideal of the projection onto coordinate `1` vanishes and a `ℤ`-point at which it is
nonzero. -/
theorem exists_linearKerIdeal_eq_bot_and_ne_bot_int :
    ∃ (ψ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)) (N₀ N₁ : _),
      Function.Surjective ψ ∧
        linearKerIdeal (A := ℤ) (k := 1) ψ N₀ = ⊥ ∧
        linearKerIdeal (A := ℤ) (k := 1) ψ N₁ ≠ ⊥ := by
  refine ⟨projInt 1, pointOfChartInt 1, pointOfChartInt 0, projInt_surjective 1, ?_, ?_⟩
  · rw [linearKerIdeal_eq_bot_iff, toSubmodule_pointOfChartInt, ker_liftBaseChange_projInt]
  · rw [ne_eq, linearKerIdeal_eq_bot_iff, toSubmodule_pointOfChartInt, ← ker_liftBaseChange_projInt]
    intro hle
    have hmem : (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ) ∈
        LinearMap.ker ((projInt 0).liftBaseChange ℤ) := by
      rw [LinearMap.mem_ker, LinearMap.liftBaseChange_tmul]
      have h0 : projInt 0 (Pi.single 1 1) = 0 := by ext j; fin_cases j; simp [projInt]
      rw [h0, smul_zero]
    have h1 := LinearMap.mem_ker.1 (hle hmem)
    rw [LinearMap.liftBaseChange_tmul] at h1
    have h10 := congrFun h1 0
    simp [projInt] at h10

/-- Over `ℤ`, the two coordinate projections `(Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)` induce distinct
closed-immersion sections `Spec (.of ℤ) ⟶ scheme ℤ (Fin 2 → ℤ) 1`. -/
theorem exists_ne_sectionOfSurjective_fin_two_int :
    ∃ (ψ₀ ψ₁ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ))
      (hψ₀ : Function.Surjective ψ₀) (hψ₁ : Function.Surjective ψ₁)
      (hP : ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk (Fin 1 → ℤ) p = 1),
      sectionOfSurjective ψ₀ hψ₀ hP ≠ sectionOfSurjective ψ₁ hψ₁ hP := by
  refine ⟨projInt 0, projInt 1, projInt_surjective 0, projInt_surjective 1,
    rankAtStalk_fin_fun 1, fun heq ↦ ?_⟩
  have hker := congrArg Scheme.Hom.ker heq
  rw [ker_sectionOfSurjective, ker_sectionOfSurjective] at hker
  have hle : schemeLinearKerLocus 1 (projInt 0) ≤ (toSchemeHom (pointOfChartInt 0)).ker := by
    rw [schemeLinearKerLocus_le_ker_toSchemeHom_iff, toSubmodule_pointOfChartInt,
      ker_liftBaseChange_projInt]
  rw [hker, schemeLinearKerLocus_le_ker_toSchemeHom_iff, toSubmodule_pointOfChartInt,
    ← ker_liftBaseChange_projInt] at hle
  have hmem : (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ) ∈
      LinearMap.ker ((projInt 0).liftBaseChange ℤ) := by
    rw [LinearMap.mem_ker, LinearMap.liftBaseChange_tmul]
    have h0 : projInt 0 (Pi.single 1 1) = 0 := by ext j; fin_cases j; simp [projInt]
    rw [h0, smul_zero]
  have h1 := LinearMap.mem_ker.1 (hle hmem)
  rw [LinearMap.liftBaseChange_tmul] at h1
  have h10 := congrFun h1 0
  simp [projInt] at h10

end IntWitnesses

end Module.Grassmannian
