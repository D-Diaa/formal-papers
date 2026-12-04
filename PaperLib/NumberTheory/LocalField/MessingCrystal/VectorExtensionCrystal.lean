module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.LinearAlgebra.Dual.FiniteProjective
public import PaperLib.NumberTheory.LocalField.MessingCrystal.DividedPowerThickening
public import PaperLib.NumberTheory.LocalField.MessingCrystal.BarsottiTateGroup

/-!
# Vector Group Hopf Algebras, Vector Extensions, and Messing Crystals

This module develops the Hopf-algebraic theory of vector group extensions over commutative rings
and defines locally free crystalline Dieudonné modules (Messing crystals) on the category of
fixed-base nilpotent divided-power thickenings.

## Main declarations

* `MessingCrystal.VectorGroupHopf`, `MessingCrystal.vectorGroupHopfMap`,
  `MessingCrystal.vectorGroupLieEquiv`: the coordinate Hopf algebra `Sym_R(M)` of a vector group
  and its abelian Lie algebra identification.
* `MessingCrystal.HopfVectorExtension`, `MessingCrystal.HopfVectorExtension.Splits`,
  `MessingCrystal.HopfVectorExtensionHom`, `MessingCrystal.IsUniversalVectorExtension`: exact
  vector group extensions of a commutative Hopf algebra, their morphisms, splitting, and
  universality predicate (with witness `MessingCrystal.exists_isUniversalVectorExtension_trivial`).
* `MessingCrystal.IsBaseChangeAlong`, `MessingCrystal.dualBaseChangeEquiv`: semilinear base-change
  predicates and explicit finite-projective dual base change.
* `MessingCrystal.PDCrystal`, `MessingCrystal.PDCrystalHom`,
  `MessingCrystal.instCategoryPDCrystal`: locally free crystals on `FixedBasePDThickening`
  with base-change transitions and morphisms.
* `MessingCrystal.PDCrystal.free`, `MessingCrystal.PDCrystal.directSum`,
  `MessingCrystal.PDCrystal.dual`, `MessingCrystal.PDCrystal.ordinaryCrystal`:
  standard crystal constructors including duals via finite-projective dual base change and the
  canonical ordinary Barsotti–Tate crystal.

## References

* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. I, III–IV.
-/

public section

noncomputable section

open CategoryTheory
open TauCeti
open scoped TensorProduct

namespace MessingCrystal

universe u v w

/-! ### 1. Vector Group Hopf Algebras -/

section VectorGroupHopf

/-- The coordinate Hopf algebra `Sym_R(M)` of the vector group associated to an `R`-module `M`. -/
abbrev VectorGroupHopf (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    Type (max u v) :=
  SymmetricAlgebra R M

/-- Functorial bialgebra homomorphism `Sym_R(M) →ₐc[R] Sym_R(N)` induced by an `R`-linear map
`f : M →ₗ[R] N`. -/
def vectorGroupHopfMap {R : Type u} {M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    VectorGroupHopf R M →ₐc[R] VectorGroupHopf R N :=
  BialgHom.ofAlgHom (SymmetricAlgebra.map R f)
    (by
      apply SymmetricAlgebra.algHom_ext
      ext x
      simp [SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι])
    (by
      apply SymmetricAlgebra.algHom_ext
      ext x
      change Algebra.TensorProduct.map (SymmetricAlgebra.map R f) (SymmetricAlgebra.map R f)
          (Bialgebra.comulAlgHom R (VectorGroupHopf R M) (SymmetricAlgebra.ι R M x)) =
        Bialgebra.comulAlgHom R (VectorGroupHopf R N)
          (SymmetricAlgebra.map R f (SymmetricAlgebra.ι R M x))
      simp only [Bialgebra.comulAlgHom_apply, SymmetricAlgebra.map_apply_ι,
        SymmetricAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul, map_one])

@[simp]
theorem vectorGroupHopfMap_apply_ι {R : Type u} {M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : M) :
    vectorGroupHopfMap f (SymmetricAlgebra.ι R M x) = SymmetricAlgebra.ι R N (f x) :=
  SymmetricAlgebra.map_apply_ι R f x

@[simp]
theorem vectorGroupHopfMap_id {R : Type u} {M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] :
    vectorGroupHopfMap (LinearMap.id : M →ₗ[R] M) = BialgHom.id R (VectorGroupHopf R M) := by
  apply BialgHom.coe_toAlgHom_injective
  exact SymmetricAlgebra.map_id R

/-- Covariant functoriality of `vectorGroupHopfMap` with respect to linear map composition. -/
theorem vectorGroupHopfMap_comp {R : Type u} {M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    vectorGroupHopfMap (g.comp f) = (vectorGroupHopfMap g).comp (vectorGroupHopfMap f) := by
  apply BialgHom.coe_toAlgHom_injective
  exact (SymmetricAlgebra.map_comp_map R f g).symm

/-- Canonical identification of the Lie algebra `Der_R(Sym_R(M), R_ε)` of a vector group with
the dual module `M →ₗ[R] R`. -/
def vectorGroupLieEquiv (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    Derivation R (VectorGroupHopf R M)
      (TauCeti.Bialgebra.CounitAlgebra R (VectorGroupHopf R M) R) ≃ₗ[R] (M →ₗ[R] R) :=
  TauCeti.AdditiveGroup.tangentLinearEquiv

@[simp]
theorem vectorGroupLieEquiv_apply {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M]
    (d : Derivation R (VectorGroupHopf R M)
      (TauCeti.Bialgebra.CounitAlgebra R (VectorGroupHopf R M) R)) (x : M) :
    vectorGroupLieEquiv R M d x =
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf R (VectorGroupHopf R M) R
        (d (SymmetricAlgebra.ι R M x)) :=
  TauCeti.AdditiveGroup.tangentLinearEquiv_apply d x

/-- The Lie bracket on derivations of a vector group vanishes identically. -/
theorem vectorGroup_bracket_eq_zero {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M]
    (d e : Derivation R (VectorGroupHopf R M)
      (TauCeti.Bialgebra.CounitAlgebra R (VectorGroupHopf R M) R)) :
    ⁅d, e⁆ = 0 :=
  TauCeti.AdditiveGroup.tangent_bracket_eq_zero d e

end VectorGroupHopf

/-! ### 2. Hopf Algebra Vector Extensions and Universality -/

section VectorExtensions

/-- A Hopf-algebraic vector extension `A →ₐc[R] H →ₐc[R] Sym_R(M)` representing an exact sequence
`1 → V(M) → Spec(H) → Spec(A) → 1` of commutative affine group schemes over `Spec(R)`. -/
structure HopfVectorExtension (R : Type u) (A : Type v) (M : Type w)
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M] where
  /-- Coordinate Hopf algebra of the extension group scheme. -/
  H : Type (max u v w)
  [commRingH : CommRing H]
  [hopfAlgebraH : HopfAlgebra R H]
  /-- Injection `A ↪ H` dual to the projection `Spec(H) ↠ Spec(A)`. -/
  incl : A →ₐc[R] H
  /-- Surjection `H ↠ Sym_R(M)` dual to the closed immersion `V(M) ↪ Spec(H)`. -/
  proj : H →ₐc[R] VectorGroupHopf R M
  /-- Injectivity of `incl`. -/
  incl_injective : Function.Injective incl
  /-- Surjectivity of `proj`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness of `V(M) ↪ Spec(H) ↠ Spec(A)`: `proj ∘ incl = η_S ∘ ε_A`. -/
  proj_comp_incl : proj.toAlgHom.comp incl.toAlgHom =
    (Algebra.ofId R (VectorGroupHopf R M)).comp (Bialgebra.counitAlgHom R A)
  /-- Scheme-theoretic exactness `ker(proj) = incl(I_A) · H`. -/
  ker_proj_eq_map_aug : RingHom.ker proj.toAlgHom.toRingHom =
    Ideal.map incl.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom)

attribute [instance] HopfVectorExtension.commRingH HopfVectorExtension.hopfAlgebraH

/-- A Hopf vector extension splits when `incl : A →ₐc[R] H` admits a bialgebra retraction. -/
@[expose]
def HopfVectorExtension.Splits {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    (E : HopfVectorExtension R A M) : Prop :=
  ∃ s : E.H →ₐc[R] A, s.comp E.incl = BialgHom.id R A

theorem HopfVectorExtension.splits_iff {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    (E : HopfVectorExtension R A M) :
    E.Splits ↔ ∃ s : E.H →ₐc[R] A, s.comp E.incl = BialgHom.id R A :=
  Iff.rfl

/-- A morphism between two Hopf vector extensions of the same Hopf algebra `A`. -/
@[ext]
structure HopfVectorExtensionHom {R : Type u} {A : Type v} {M₁ M₂ : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (E₁ : HopfVectorExtension R A M₁) (E₂ : HopfVectorExtension R A M₂) where
  /-- Underlying `R`-bialgebra homomorphism `E₁.H →ₐc[R] E₂.H`. -/
  toBialgHom : E₁.H →ₐc[R] E₂.H
  /-- Induced `R`-linear map `M₁ →ₗ[R] M₂` on the vector-group modules. -/
  toLinearMap : M₁ →ₗ[R] M₂
  /-- Compatibility with `A ↪ E_i.H`. -/
  comm_incl : toBialgHom.comp E₁.incl = E₂.incl
  /-- Compatibility with `E_i.H ↠ Sym_R(M_i)`. -/
  comm_proj : E₂.proj.comp toBialgHom = (vectorGroupHopfMap toLinearMap).comp E₁.proj

/-- A Hopf vector extension `E` of `A` is universal if every Hopf vector extension `E'` admits
a unique morphism `HopfVectorExtensionHom E' E` (dualizing `Spec(E.H) → Spec(E'.H)`). -/
@[expose]
def IsUniversalVectorExtension {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    (E : HopfVectorExtension R A M) : Prop :=
  ∀ {M' : Type w} [AddCommGroup M'] [Module R M'] (E' : HopfVectorExtension R A M'),
    ∃ f : HopfVectorExtensionHom E' E, ∀ g : HopfVectorExtensionHom E' E, g = f

theorem isUniversalVectorExtension_iff {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [HopfAlgebra R A] [AddCommGroup M] [Module R M]
    (E : HopfVectorExtension R A M) :
    IsUniversalVectorExtension E ↔
      ∀ {M' : Type w} [AddCommGroup M'] [Module R M'] (E' : HopfVectorExtension R A M'),
        ∃ f : HopfVectorExtensionHom E' E, ∀ g : HopfVectorExtensionHom E' E, g = f :=
  Iff.rfl

/-- The trivial group scheme `Spec(R)` (`A = R`) admits the canonical trivial universal vector
extension over any commutative ring `R`. -/
theorem exists_isUniversalVectorExtension_trivial (R : Type u) [CommRing R] :
    ∃ E : HopfVectorExtension R R PUnit.{w + 1}, IsUniversalVectorExtension E := by
  let e0 : R →ₐc[R] VectorGroupHopf R PUnit.{w + 1} := Bialgebra.unitBialgHom R _
  let p0 : VectorGroupHopf R PUnit.{w + 1} →ₐc[R] R := Bialgebra.counitBialgHom R _
  have hep0 : e0.comp p0 = BialgHom.id R (VectorGroupHopf R PUnit.{w + 1}) := by
    apply BialgHom.coe_toAlgHom_injective
    apply SymmetricAlgebra.algHom_ext
    ext x
    change e0 (p0 (SymmetricAlgebra.ι R PUnit.{w + 1} x)) = SymmetricAlgebra.ι R PUnit.{w + 1} x
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  let E : HopfVectorExtension R R PUnit.{w + 1} :=
    { H := VectorGroupHopf R PUnit.{w + 1}
      incl := e0
      proj := BialgHom.id R (VectorGroupHopf R PUnit.{w + 1})
      incl_injective := fun a b h ↦ by
        have ha : e0 a = algebraMap R _ a := e0.toAlgHom.commutes a
        have hb : e0 b = algebraMap R _ b := e0.toAlgHom.commutes b
        exact Bialgebra.algebraMap_injective (VectorGroupHopf R PUnit.{w + 1})
          (ha.symm.trans (h.trans hb))
      proj_surjective := Function.surjective_id
      proj_comp_incl := by
        apply AlgHom.ext; intro r
        change e0 r = algebraMap R _ (Bialgebra.counitAlgHom R R r)
        rw [Bialgebra.counitAlgHom_self]
        exact e0.toAlgHom.commutes r
      ker_proj_eq_map_aug := by
        have hk : RingHom.ker (Bialgebra.counitAlgHom R R).toRingHom = ⊥ := by
          ext r; simp [Bialgebra.counitAlgHom_self]
        rw [hk, Ideal.map_bot]
        ext x; simp }
  refine ⟨E, fun {M'} _ _ E' ↦ ?_⟩
  let f : HopfVectorExtensionHom E' E :=
    { toBialgHom := e0.comp (Bialgebra.counitBialgHom R E'.H)
      toLinearMap := 0
      comm_incl := BialgHom.ext_of_ring
      comm_proj := by
        have hc : (Bialgebra.counitBialgHom R (VectorGroupHopf R M')).comp E'.proj =
            Bialgebra.counitBialgHom R E'.H := Bialgebra.ext_to_ring _ _
        have hmap : vectorGroupHopfMap (0 : M' →ₗ[R] PUnit.{w + 1}) =
            e0.comp (Bialgebra.counitBialgHom R (VectorGroupHopf R M')) := by
          apply BialgHom.coe_toAlgHom_injective
          apply SymmetricAlgebra.algHom_ext
          ext y
          change vectorGroupHopfMap (0 : M' →ₗ[R] PUnit.{w + 1}) (SymmetricAlgebra.ι R M' y) =
            e0 (Bialgebra.counitAlgHom R (VectorGroupHopf R M') (SymmetricAlgebra.ι R M' y))
          rw [vectorGroupHopfMap_apply_ι, LinearMap.zero_apply, map_zero,
            SymmetricAlgebra.counitAlgHom_eq]
          change 0 = e0 (SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι R M' y))
          rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
        rw [hmap, BialgHom.comp_assoc, hc, BialgHom.id_comp] }
  refine ⟨f, fun g ↦ ?_⟩
  apply HopfVectorExtensionHom.ext
  · apply BialgHom.ext; intro x
    have h1 : p0.comp g.toBialgHom = Bialgebra.counitBialgHom R E'.H :=
      Bialgebra.ext_to_ring _ _
    have h2 : e0.comp (p0.comp g.toBialgHom) = e0.comp (Bialgebra.counitBialgHom R E'.H) :=
      congrArg (e0.comp ·) h1
    rw [← BialgHom.comp_assoc, hep0, BialgHom.id_comp] at h2
    exact BialgHom.congr_fun h2 x
  · ext x

end VectorExtensions

/-! ### 3. Semilinear Base Change and Messing Crystals -/

section MessingCrystals

/-- Given a ring homomorphism `φ : R →+* S`, `IsBaseChangeAlong φ α` asserts that the
`φ`-semilinear map `α : M →ₛₗ[φ] N` exhibits `N` as the scalar extension `S ⊗_R M`. -/
@[expose]
def IsBaseChangeAlong {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (φ : R →+* S) (α : M →ₛₗ[φ] N) : Prop :=
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = r • (s • n)
    rw [mul_smul]; rfl⟩
  IsBaseChange S ({ toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' } : M →ₗ[R] N)

/-- Canonical `S`-linear base-change isomorphism `S ⊗_R M ≃ₗ[S] N` from `IsBaseChangeAlong`. -/
def IsBaseChangeAlong.equiv {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α) :
    (let _ : Algebra R S := φ.toAlgebra; S ⊗[R] M ≃ₗ[S] N) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  exact IsBaseChange.equiv h

@[simp]
theorem IsBaseChangeAlong.equiv_tmul {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α) (s : S) (m : M) :
    (let _ : Algebra R S := φ.toAlgebra; h.equiv (s ⊗ₜ[R] m) = s • α m) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s' n ↦ by
    change (φ r * s') • n = φ r • (s' • n); rw [mul_smul]⟩
  exact IsBaseChange.equiv_tmul h s m

theorem isBaseChangeAlong_def {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (φ : R →+* S) (α : M →ₛₗ[φ] N) :
    IsBaseChangeAlong φ α =
      (let _ : Algebra R S := φ.toAlgebra
      let _ : Module R N := Module.compHom N φ
      have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
        change (φ r * s) • n = r • (s • n)
        rw [mul_smul]; rfl⟩
      IsBaseChange S ({ toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' } :
        M →ₗ[R] N)) :=
  rfl

/-- The canonical map `m ↦ 1 ⊗ₜ m` exhibits `S ⊗[R] M` as a base change along `φ : R →+* S`. -/
theorem isBaseChangeAlong_tensor {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (φ : R →+* S) :
    let _ : Algebra R S := φ.toAlgebra
    IsBaseChangeAlong φ
      ({ toFun := fun m : M ↦ (1 : S) ⊗ₜ[R] m
         map_add' := fun x y ↦ TensorProduct.tmul_add 1 x y
         map_smul' := fun r x ↦ by
           change (1 : S) ⊗ₜ[R] (r • x) = φ r • ((1 : S) ⊗ₜ[R] x)
           rw [TensorProduct.tmul_smul]
           exact (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm } :
        M →ₛₗ[φ] (S ⊗[R] M)) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R (S ⊗[R] M) := Module.compHom (S ⊗[R] M) φ
  have _ : IsScalarTower R S (S ⊗[R] M) := ⟨fun r s z ↦ by
    change (φ r * s) • z = φ r • (s • z); rw [mul_smul]⟩
  exact TensorProduct.isBaseChange R M S

/-- Precomposing a semilinear base-change map with an `R`-linear equivalence preserves
`IsBaseChangeAlong`. -/
theorem IsBaseChangeAlong.comp_equiv {R S M N P : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module R P]
    {φ : R →+* S} {α : P →ₛₗ[φ] N} (hα : IsBaseChangeAlong φ α) (e : M ≃ₗ[R] P) :
    IsBaseChangeAlong φ (α.comp e.toLinearMap) := by
  dsimp only [IsBaseChangeAlong] at hα ⊢
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α' : P →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have ibc : IsBaseChange S α' := hα
  refine IsBaseChange.of_lift_unique _ (fun Q _ mQR mQS _ g ↦ ?_)
  let g₁ : N →ₗ[S] Q := ibc.lift (g.comp e.symm.toLinearMap)
  refine ⟨g₁, ?_, ?_⟩
  · ext m
    exact (LinearMap.congr_fun (ibc.lift_comp (g.comp e.symm.toLinearMap)) (e m)).trans
      (congrArg g (e.symm_apply_apply m))
  · intro g' hg'
    apply ibc.algHom_ext; intro p
    have hp := LinearMap.congr_fun hg' (e.symm p)
    have hq := LinearMap.congr_fun (ibc.lift_comp (g.comp e.symm.toLinearMap)) p
    change g' (α (e (e.symm p))) = g (e.symm p) at hp
    rw [e.apply_symm_apply] at hp
    exact hp.trans hq.symm

/-- The identity linear map is a base change along `RingHom.id R`. -/
theorem isBaseChangeAlong_id {R M : Type*} [CommRing R] [AddCommGroup M] [instM : Module R M] :
    IsBaseChangeAlong (RingHom.id R) (LinearMap.id : M →ₗ[R] M) := by
  dsimp only [IsBaseChangeAlong]
  let _ : Algebra R R := (RingHom.id R).toAlgebra
  let _ : Module R M := Module.compHom M (RingHom.id R)
  have _ : IsScalarTower R R M := ⟨fun r s n ↦ by
    change (r * s) • n = r • (s • n); rw [mul_smul]⟩
  refine IsBaseChange.of_lift_unique _ (fun Q _ mQ₁ mQ₂ instTower g ↦ ?_)
  have hsmul : ∀ (r : R) (q : Q),
      @SMul.smul R Q mQ₂.toSMul r q = @SMul.smul R Q mQ₁.toSMul r q := fun r q ↦ by
    have h := instTower.1 r (1 : R) q
    have hr : r • (1 : R) = r := by change algebraMap R R r * 1 = r; exact mul_one r
    have hq1 : @SMul.smul R Q mQ₂.toSMul (1 : R) q = q := @one_smul R Q _ mQ₂.toMulAction q
    calc @SMul.smul R Q mQ₂.toSMul r q
        = @SMul.smul R Q mQ₂.toSMul (r • (1 : R)) q := by rw [hr]
      _ = @SMul.smul R Q mQ₁.toSMul r (@SMul.smul R Q mQ₂.toSMul (1 : R) q) := h
      _ = @SMul.smul R Q mQ₁.toSMul r q := by rw [hq1]
  refine ⟨{ toFun := g, map_add' := g.map_add', map_smul' := fun r x ↦ ?_ }, ?_, ?_⟩
  · exact (@LinearMap.map_smul R M Q _ _ _ instM mQ₁ g r x).trans (hsmul r (g x)).symm
  · exact DFunLike.coe_injective (funext fun _ ↦ rfl)
  · intro g' hg'
    exact DFunLike.coe_injective (funext fun x ↦ DFunLike.congr_fun hg' x)

/-- Composition of semilinear base-change maps is a base change along the composite ring map. -/
theorem isBaseChangeAlong_comp {R S T M N P : Type*}
    [CommRing R] [CommRing S] [CommRing T]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P]
    {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T} [RingHomCompTriple φ ψ χ]
    {α : M →ₛₗ[φ] N} {β : N →ₛₗ[ψ] P}
    (hα : IsBaseChangeAlong φ α) (hβ : IsBaseChangeAlong ψ β) :
    IsBaseChangeAlong χ (β.comp α) := by
  dsimp only [IsBaseChangeAlong] at hα hβ ⊢
  let _ : Algebra R T := χ.toAlgebra
  let _ : Module R P := Module.compHom P χ
  have _ : IsScalarTower R T P := ⟨fun r t p ↦ by
    change (χ r * t) • p = χ r • (t • p); rw [mul_smul]⟩
  refine IsBaseChange.of_lift_unique _ (fun Q _ mQR mQT hst g ↦ ?_)
  let _ : Algebra R S := φ.toAlgebra
  let _ : Algebra S T := ψ.toAlgebra
  have hcomp : ∀ r : R, ψ (φ r) = χ r :=
    fun r ↦ RingHom.congr_fun (RingHomCompTriple.comp_eq (σ₁₂ := φ) (σ₂₃ := ψ) (σ₁₃ := χ)) r
  have _ : IsScalarTower R S T := ⟨fun r s t ↦ by
    change ψ (φ r * s) * t = χ r * (ψ s * t)
    rw [map_mul, hcomp r, mul_assoc]⟩
  let _ : Module S Q := Module.compHom Q ψ
  have _ : IsScalarTower S T Q := ⟨fun s t q ↦ by
    change (ψ s * t) • q = ψ s • (t • q); rw [mul_smul]⟩
  have _ : IsScalarTower R S Q := ⟨fun r s q ↦ by
    change ψ (φ r * s) • q = r • (ψ s • q)
    rw [map_mul, mul_smul, hcomp r]
    change algebraMap R T r • (ψ s • q) = r • (ψ s • q)
    exact algebraMap_smul T r (ψ s • q)⟩
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let _ : Module S P := Module.compHom P ψ
  have _ : IsScalarTower S T P := ⟨fun s t p ↦ by
    change (ψ s * t) • p = ψ s • (t • p); rw [mul_smul]⟩
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  let β' : N →ₗ[S] P := { toFun := β, map_add' := β.map_add', map_smul' := β.map_smul' }
  have h1 : IsBaseChange S α' := hα
  have h2 : IsBaseChange T β' := hβ
  let g₁ : N →ₗ[S] Q := h1.lift g
  let g₂ : P →ₗ[T] Q := h2.lift g₁
  refine ⟨g₂, ?_, ?_⟩
  · apply LinearMap.ext; intro x
    have hb := LinearMap.congr_fun (h2.lift_comp g₁) (α x)
    have ha := LinearMap.congr_fun (h1.lift_comp g) x
    exact hb.trans ha
  · intro g' hg'
    apply h2.algHom_ext
    intro n
    have hg1 : (g'.restrictScalars S).comp β' = g₁ := by
      apply h1.algHom_ext
      intro m
      have hm := LinearMap.congr_fun hg' m
      have hl := LinearMap.congr_fun (h1.lift_comp g) m
      exact hm.trans hl.symm
    exact (LinearMap.congr_fun hg1 n).trans (LinearMap.congr_fun (h2.lift_comp g₁) n).symm

/-- For any finite projective `R`-module `M`, its `R`-linear dual `Module.Dual R M` is finitely
generated over `R`. -/
theorem dual_finite_of_finite_projective (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R (Module.Dual R M) := by
  obtain ⟨n, b, φ, hsum⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  let s : (Fin n → R) →ₗ[R] Module.Dual R M :=
    { toFun := fun c ↦ ∑ j : Fin n, c j • φ j
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  refine Module.Finite.of_surjective s fun ψ ↦ ⟨fun j ↦ ψ (b j), ?_⟩
  ext x
  simp only [s, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  calc ∑ j : Fin n, ψ (b j) * φ j x
      = ψ (∑ j : Fin n, φ j x • b j) := by simp [map_sum, mul_comm]
    _ = ψ x := congrArg ψ (hsum x)

/-- For any finite projective `R`-module `M`, its `R`-linear dual `Module.Dual R M` is projective
over `R`. -/
theorem dual_projective_of_finite_projective (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.Projective R (Module.Dual R M) := by
  obtain ⟨n, b, φ, hsum⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  let i : Module.Dual R M →ₗ[R] (Fin n → R) :=
    { toFun := fun ψ j ↦ ψ (b j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let s : (Fin n → R) →ₗ[R] Module.Dual R M :=
    { toFun := fun c ↦ ∑ j : Fin n, c j • φ j
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  refine Module.Projective.of_split i s ?_
  ext ψ x
  simp only [LinearMap.comp_apply, i, s, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe,
    id_eq, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc ∑ j : Fin n, ψ (b j) * φ j x
      = ψ (∑ j : Fin n, φ j x • b j) := by simp [map_sum, mul_comm]
    _ = ψ x := congrArg ψ (hsum x)

private def dualBaseChangeFwd {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α) :
    (let _ : Algebra R S := φ.toAlgebra; S ⊗[R] Module.Dual R M →ₗ[S] Module.Dual S N) :=
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have ibc : IsBaseChange S α' := h
  let fwdAux : S →ₗ[S] Module.Dual R M →ₗ[R] Module.Dual S N :=
    { toFun := fun s ↦
        { toFun := fun ψ ↦ s • ibc.toDual ψ
          map_add' := fun ψ₁ ψ₂ ↦ by simp [map_add, smul_add]
          map_smul' := fun r ψ ↦ by
            simp only [map_smul]
            ext n
            change (s • (r • ibc.toDual ψ)) n = (r • (s • ibc.toDual ψ)) n
            rw [smul_comm s r (ibc.toDual ψ)] }
      map_add' := fun s₁ s₂ ↦ by ext ψ n; simp [add_smul]
      map_smul' := fun s₁ s₂ ↦ by ext ψ n; simp [smul_smul] }
  TensorProduct.AlgebraTensorModule.lift fwdAux

private lemma dualBaseChangeFwd_tmul {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α)
    (s : S) (ψ : Module.Dual R M) (m : M) :
    (let _ : Algebra R S := φ.toAlgebra; dualBaseChangeFwd h (s ⊗ₜ[R] ψ) (α m) = s * φ (ψ m)) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s' n ↦ by
    change (φ r * s') • n = φ r • (s' • n); rw [mul_smul]⟩
  dsimp only [dualBaseChangeFwd]
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have ibc : IsBaseChange S α' := h
  change (s • ibc.toDual ψ) (α' m) = s * φ (ψ m)
  rw [LinearMap.smul_apply, IsBaseChange.toDual_comp_apply, smul_eq_mul]
  rfl

private lemma dualBaseChange_bijective {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α) :
    (let _ : Algebra R S := φ.toAlgebra; Function.Bijective (dualBaseChangeFwd h)) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have _ : IsScalarTower R S N := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α' : M →ₗ[R] N := { toFun := α, map_add' := α.map_add', map_smul' := α.map_smul' }
  have ibc : IsBaseChange S α' := h
  obtain ⟨n, b, β, hsum⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := M)
  let invFun : Module.Dual S N → S ⊗[R] Module.Dual R M :=
    fun η ↦ ∑ j : Fin n, (η (α (b j))) ⊗ₜ[R] β j
  refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun z ↦ ?_, fun η ↦ ?_⟩
  · induction z using TensorProduct.inductionOn with
    | tmul s ψ =>
      change (∑ j : Fin n, dualBaseChangeFwd h (s ⊗ₜ[R] ψ) (α (b j)) ⊗ₜ[R] β j) = s ⊗ₜ[R] ψ
      simp only [dualBaseChangeFwd_tmul]
      calc ∑ j : Fin n, (s * φ (ψ (b j))) ⊗ₜ[R] β j
          = ∑ j : Fin n, s ⊗ₜ[R] (ψ (b j) • β j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm s _]
            change (algebraMap R S (ψ (b j)) * s) ⊗ₜ[R] β j = s ⊗ₜ[R] (ψ (b j) • β j)
            rw [← Algebra.smul_def, TensorProduct.smul_tmul]
        _ = s ⊗ₜ[R] (∑ j : Fin n, ψ (b j) • β j) := by rw [← TensorProduct.tmul_sum]
        _ = s ⊗ₜ[R] ψ := by
            congr 1; ext m
            simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            calc ∑ j : Fin n, ψ (b j) * β j m
                = ψ (∑ j : Fin n, β j m • b j) := by simp [map_sum, mul_comm]
              _ = ψ m := congrArg ψ (hsum m)
    | add x y hx hy =>
      change invFun (dualBaseChangeFwd h (x + y)) = x + y
      simp only [map_add, invFun, LinearMap.add_apply, TensorProduct.add_tmul,
        Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  · apply ibc.algHom_ext
    intro m
    change dualBaseChangeFwd h (∑ j : Fin n, η (α (b j)) ⊗ₜ[R] β j) (α m) = η (α m)
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, dualBaseChangeFwd_tmul]
    calc ∑ j : Fin n, η (α (b j)) * φ (β j m)
        = ∑ j : Fin n, η (α (β j m • b j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm, α.map_smulₛₗ, LinearMap.map_smul, smul_eq_mul]
      _ = η (α (∑ j : Fin n, β j m • b j)) := by rw [← map_sum, ← map_sum]
      _ = η (α m) := congrArg η (congrArg α (hsum m))

/-- Explicit finite-projective dual base change isomorphism `S ⊗_R Dual R M ≃ₗ[S] Dual S N`
induced by a base change `α : M →ₛₗ[φ] N` for a finite projective `R`-module `M`. -/
def dualBaseChangeEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α) :
    (let _ : Algebra R S := φ.toAlgebra; S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S N) :=
  let _ : Algebra R S := φ.toAlgebra
  LinearEquiv.ofBijective (dualBaseChangeFwd h) (dualBaseChange_bijective h)

@[simp]
theorem dualBaseChangeEquiv_apply_tmul {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module S N]
    {φ : R →+* S} {α : M →ₛₗ[φ] N} (h : IsBaseChangeAlong φ α)
    (s : S) (ψ : Module.Dual R M) (m : M) :
    (let _ : Algebra R S := φ.toAlgebra
    dualBaseChangeEquiv h (s ⊗ₜ[R] ψ) (α m) = s * φ (ψ m)) := by
  let _ : Algebra R S := φ.toAlgebra
  exact dualBaseChangeFwd_tmul h s ψ m

/-- A Messing crystal (locally free crystalline module) over a fixed base `S₀` with nilpotent
divided-power base `(A, J, hJ)`: assigns a finite projective `T.S`-module `eval T` to every
`T : FixedBasePDThickening hJ S₀` together with functorial base-change transition maps. -/
structure PDCrystal {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
    (S₀ : Type w) [CommRing S₀] [Algebra A S₀] where
  /-- Module evaluated at a nilpotent PD thickening `T`. -/
  eval : FixedBasePDThickening.{u, v, w} hJ S₀ → Type v
  [addCommGroupEval : ∀ T, AddCommGroup (eval T)]
  [moduleEval : ∀ T, Module T.S (eval T)]
  [finiteEval : ∀ T, Module.Finite T.S (eval T)]
  [projectiveEval : ∀ T, Module.Projective T.S (eval T)]
  /-- Semilinear transition map along a thickening morphism `f : T₁ ⟶ T₂`. -/
  transition : ∀ {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀} (f : T₁ ⟶ T₂),
    eval T₁ →ₛₗ[f.toAlgHom.toRingHom] eval T₂
  /-- Identity morphism acts as the identity linear map. -/
  transition_id : ∀ T, transition (𝟙 T) = LinearMap.id
  /-- Compatibility with composition of thickening morphisms. -/
  transition_comp : ∀ {T₁ T₂ T₃ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃), transition (f ≫ g) = (transition g).comp (transition f)
  /-- Each transition exhibits `eval T₂` as the base change `T₂.S ⊗_{T₁.S} eval T₁`. -/
  isBaseChange : ∀ {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀} (f : T₁ ⟶ T₂),
    IsBaseChangeAlong f.toAlgHom.toRingHom (transition f)

attribute [instance] PDCrystal.addCommGroupEval PDCrystal.moduleEval
  PDCrystal.finiteEval PDCrystal.projectiveEval

/-- A morphism of Messing crystals over `(hJ, S₀)`, i.e. a natural family of `T.S`-linear maps
commuting with base-change transitions. -/
@[ext]
structure PDCrystalHom {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}
    {S₀ : Type w} [CommRing S₀] [Algebra A S₀]
    (𝒟₁ 𝒟₂ : PDCrystal.{u, v, w} hJ S₀) where
  /-- Component `T.S`-linear map at each thickening `T`. -/
  app : ∀ T : FixedBasePDThickening.{u, v, w} hJ S₀, 𝒟₁.eval T →ₗ[T.S] 𝒟₂.eval T
  /-- Naturality with respect to PD thickening morphisms `f : T₁ ⟶ T₂`. -/
  naturality : ∀ {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀} (f : T₁ ⟶ T₂)
    (x : 𝒟₁.eval T₁), app T₂ (𝒟₁.transition f x) = 𝒟₂.transition f (app T₁ x)

/-- Category structure on Messing crystals `PDCrystal hJ S₀`. -/
instance instCategoryPDCrystal {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
    (S₀ : Type w) [CommRing S₀] [Algebra A S₀] :
    Category (PDCrystal.{u, v, w} hJ S₀) where
  Hom := PDCrystalHom
  id 𝒟 := ⟨fun _ ↦ LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨fun T ↦ (g.app T).comp (f.app T), fun {T₁ T₂} u x ↦ by
    simp only [LinearMap.comp_apply, f.naturality, g.naturality]⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

namespace PDCrystal

variable {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
  (S₀ : Type w) [CommRing S₀] [Algebra A S₀]

/-- The canonical free Messing crystal of finite rank `n`, evaluating at `T ↦ (Fin n → T.S)`. -/
def free (n : ℕ) : PDCrystal.{u, v, w} hJ S₀ where
  eval T := Fin n → T.S
  transition f :=
    { toFun := fun x i ↦ f.toAlgHom (x i)
      map_add' := fun x y ↦ by ext i; exact map_add f.toAlgHom (x i) (y i)
      map_smul' := fun r x ↦ by ext i; exact map_mul f.toAlgHom r (x i) }
  transition_id T := by ext x i; rfl
  transition_comp f g := by ext x i; rfl
  isBaseChange {T₁ T₂} f := by
    dsimp only [IsBaseChangeAlong]
    let φ := f.toAlgHom.toRingHom
    let _ : Algebra T₁.S T₂.S := φ.toAlgebra
    let _ : Module T₁.S (Fin n → T₂.S) := Module.compHom (Fin n → T₂.S) φ
    have _ : IsScalarTower T₁.S T₂.S (Fin n → T₂.S) := ⟨fun r s x ↦ by
      ext i; change (φ r * s) * x i = φ r * (s * x i); exact mul_assoc _ _ _⟩
    refine IsBaseChange.of_lift_unique _ (fun Q _ mQ₁ mQ₂ _ g ↦ ?_)
    let g' : (Fin n → T₂.S) →ₗ[T₂.S] Q :=
      { toFun := fun x ↦ ∑ i : Fin n, x i • g (Pi.single i (1 : T₁.S))
        map_add' := fun x y ↦ by
          simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s x ↦ by
          simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
    refine ⟨g', ?_, ?_⟩
    · apply LinearMap.ext; intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : T₁.S) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.coe_mk,
        AddHom.coe_mk, g']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change f.toAlgHom (x i) • g (Pi.single i 1) = g (x i • Pi.single i 1)
      have hs : algebraMap T₁.S T₂.S (x i) = f.toAlgHom (x i) := rfl
      rw [← hs, algebraMap_smul]
      exact (g.map_smul (x i) (Pi.single i 1)).symm
    · intro h' hh'
      apply LinearMap.ext; intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : T₂.S) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, g']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      have hsingle : (Pi.single i (1 : T₂.S) : Fin n → T₂.S) =
          (fun j ↦ f.toAlgHom ((Pi.single i (1 : T₁.S) : Fin n → T₁.S) j)) := by
        ext j; by_cases hji : j = i <;> simp [hji]
      rw [hsingle]
      exact congrArg (x i • ·) (LinearMap.congr_fun hh' (Pi.single i (1 : T₁.S)))

@[simp]
theorem free_eval (n : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    (free hJ S₀ n).eval T = (Fin n → T.S) := by
  dsimp [free]

variable {hJ S₀}

/-- Direct sum `𝒟₁ ⊕ 𝒟₂` of two Messing crystals over `(hJ, S₀)`. -/
def directSum (𝒟₁ 𝒟₂ : PDCrystal.{u, v, w} hJ S₀) :
    PDCrystal.{u, v, w} hJ S₀ where
  eval T := 𝒟₁.eval T × 𝒟₂.eval T
  transition f :=
    { toFun := fun x ↦ (𝒟₁.transition f x.1, 𝒟₂.transition f x.2)
      map_add' := fun x y ↦
        Prod.ext ((𝒟₁.transition f).map_add' x.1 y.1) ((𝒟₂.transition f).map_add' x.2 y.2)
      map_smul' := fun r x ↦
        Prod.ext ((𝒟₁.transition f).map_smul' r x.1) ((𝒟₂.transition f).map_smul' r x.2) }
  transition_id T := by
    ext x
    · change (𝒟₁.transition (𝟙 T)) x.1 = x.1; rw [𝒟₁.transition_id]; rfl
    · change (𝒟₂.transition (𝟙 T)) x.2 = x.2; rw [𝒟₂.transition_id]; rfl
  transition_comp f g := by
    ext x
    · change (𝒟₁.transition (f ≫ g)) x.1 = (𝒟₁.transition g) ((𝒟₁.transition f) x.1)
      rw [𝒟₁.transition_comp]; rfl
    · change (𝒟₂.transition (f ≫ g)) x.2 = (𝒟₂.transition g) ((𝒟₂.transition f) x.2)
      rw [𝒟₂.transition_comp]; rfl
  isBaseChange {T₁ T₂} f := by
    dsimp only [IsBaseChangeAlong]
    let φ := f.toAlgHom.toRingHom
    let _ : Algebra T₁.S T₂.S := φ.toAlgebra
    let _ : Module T₁.S (𝒟₁.eval T₂ × 𝒟₂.eval T₂) :=
      Module.compHom (𝒟₁.eval T₂ × 𝒟₂.eval T₂) φ
    have _ : IsScalarTower T₁.S T₂.S (𝒟₁.eval T₂ × 𝒟₂.eval T₂) :=
      ⟨fun r s x ↦ Prod.ext (mul_smul (φ r) s x.1) (mul_smul (φ r) s x.2)⟩
    let _ : Module T₁.S (𝒟₁.eval T₂) := Module.compHom (𝒟₁.eval T₂) φ
    let _ : Module T₁.S (𝒟₂.eval T₂) := Module.compHom (𝒟₂.eval T₂) φ
    have _ : IsScalarTower T₁.S T₂.S (𝒟₁.eval T₂) := ⟨fun r s x ↦ by
      change (φ r * s) • x = φ r • (s • x); rw [mul_smul]⟩
    have _ : IsScalarTower T₁.S T₂.S (𝒟₂.eval T₂) := ⟨fun r s x ↦ by
      change (φ r * s) • x = φ r • (s • x); rw [mul_smul]⟩
    let α₁ : 𝒟₁.eval T₁ →ₗ[T₁.S] 𝒟₁.eval T₂ :=
      { toFun := 𝒟₁.transition f
        map_add' := (𝒟₁.transition f).map_add'
        map_smul' := (𝒟₁.transition f).map_smul' }
    let α₂ : 𝒟₂.eval T₁ →ₗ[T₁.S] 𝒟₂.eval T₂ :=
      { toFun := 𝒟₂.transition f
        map_add' := (𝒟₂.transition f).map_add'
        map_smul' := (𝒟₂.transition f).map_smul' }
    have h1 : IsBaseChange T₂.S α₁ := 𝒟₁.isBaseChange f
    have h2 : IsBaseChange T₂.S α₂ := 𝒟₂.isBaseChange f
    refine IsBaseChange.of_lift_unique _ (fun Q _ mQ₁ mQ₂ _ g ↦ ?_)
    let g₁ : 𝒟₁.eval T₁ →ₗ[T₁.S] Q := g.comp (LinearMap.inl T₁.S (𝒟₁.eval T₁) (𝒟₂.eval T₁))
    let g₂ : 𝒟₂.eval T₁ →ₗ[T₁.S] Q := g.comp (LinearMap.inr T₁.S (𝒟₁.eval T₁) (𝒟₂.eval T₁))
    let l₁ : 𝒟₁.eval T₂ →ₗ[T₂.S] Q := h1.lift g₁
    let l₂ : 𝒟₂.eval T₂ →ₗ[T₂.S] Q := h2.lift g₂
    refine ⟨l₁.coprod l₂, ?_, ?_⟩
    · apply LinearMap.ext; intro ⟨x₁, x₂⟩
      change l₁ (𝒟₁.transition f x₁) + l₂ (𝒟₂.transition f x₂) = g (x₁, x₂)
      have hl1 := LinearMap.congr_fun (h1.lift_comp g₁) x₁
      have hl2 := LinearMap.congr_fun (h2.lift_comp g₂) x₂
      change l₁ (𝒟₁.transition f x₁) = g (x₁, 0) at hl1
      change l₂ (𝒟₂.transition f x₂) = g (0, x₂) at hl2
      rw [hl1, hl2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    · intro l' hl'
      have hl1 : l'.comp (LinearMap.inl T₂.S (𝒟₁.eval T₂) (𝒟₂.eval T₂)) = l₁ := by
        apply h1.algHom_ext; intro x₁
        have hx := LinearMap.congr_fun hl' (x₁, 0)
        change l' (𝒟₁.transition f x₁, 𝒟₂.transition f 0) = g (x₁, 0) at hx
        have hl1' := LinearMap.congr_fun (h1.lift_comp g₁) x₁
        change l₁ (𝒟₁.transition f x₁) = g (x₁, 0) at hl1'
        change l' (𝒟₁.transition f x₁, 0) = l₁ (𝒟₁.transition f x₁)
        rw [map_zero] at hx
        exact hx.trans hl1'.symm
      have hl2 : l'.comp (LinearMap.inr T₂.S (𝒟₁.eval T₂) (𝒟₂.eval T₂)) = l₂ := by
        apply h2.algHom_ext; intro x₂
        have hx := LinearMap.congr_fun hl' (0, x₂)
        change l' (𝒟₁.transition f 0, 𝒟₂.transition f x₂) = g (0, x₂) at hx
        have hl2' := LinearMap.congr_fun (h2.lift_comp g₂) x₂
        change l₂ (𝒟₂.transition f x₂) = g (0, x₂) at hl2'
        change l' (0, 𝒟₂.transition f x₂) = l₂ (𝒟₂.transition f x₂)
        rw [map_zero] at hx
        exact hx.trans hl2'.symm
      apply LinearMap.ext; intro ⟨y₁, y₂⟩
      change l' (y₁, y₂) = l₁ y₁ + l₂ y₂
      rw [show (y₁, y₂) = (y₁, (0 : 𝒟₂.eval T₂)) + ((0 : 𝒟₁.eval T₂), y₂) from by simp,
        map_add]
      congr 1
      · exact LinearMap.congr_fun hl1 y₁
      · exact LinearMap.congr_fun hl2 y₂

@[simp]
theorem directSum_eval (𝒟₁ 𝒟₂ : PDCrystal.{u, v, w} hJ S₀)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    (𝒟₁.directSum 𝒟₂).eval T = (𝒟₁.eval T × 𝒟₂.eval T) := by
  dsimp [directSum]

private def dualTransition {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (𝒟 : PDCrystal.{u, v, w} hJ S₀) (f : T₁ ⟶ T₂) :
    Module.Dual T₁.S (𝒟.eval T₁) →ₛₗ[f.toAlgHom.toRingHom] Module.Dual T₂.S (𝒟.eval T₂) :=
  let φ := f.toAlgHom.toRingHom
  let _ : Algebra T₁.S T₂.S := φ.toAlgebra
  let _ : Module T₁.S (𝒟.eval T₂) := Module.compHom (𝒟.eval T₂) φ
  have _ : IsScalarTower T₁.S T₂.S (𝒟.eval T₂) := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α : 𝒟.eval T₁ →ₗ[T₁.S] 𝒟.eval T₂ :=
    { toFun := 𝒟.transition f
      map_add' := (𝒟.transition f).map_add'
      map_smul' := (𝒟.transition f).map_smul' }
  let ibc : IsBaseChange T₂.S α := 𝒟.isBaseChange f
  { toFun := ibc.toDual
    map_add' := ibc.toDual.map_add'
    map_smul' := ibc.toDual.map_smul' }

private lemma dualTransition_apply {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (𝒟 : PDCrystal.{u, v, w} hJ S₀) (f : T₁ ⟶ T₂)
    (ψ : Module.Dual T₁.S (𝒟.eval T₁)) (v : 𝒟.eval T₁) :
    dualTransition 𝒟 f ψ (𝒟.transition f v) = f.toAlgHom (ψ v) := by
  dsimp only [dualTransition]
  let φ := f.toAlgHom.toRingHom
  let _ : Algebra T₁.S T₂.S := φ.toAlgebra
  let _ : Module T₁.S (𝒟.eval T₂) := Module.compHom (𝒟.eval T₂) φ
  have _ : IsScalarTower T₁.S T₂.S (𝒟.eval T₂) := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α : 𝒟.eval T₁ →ₗ[T₁.S] 𝒟.eval T₂ :=
    { toFun := 𝒟.transition f
      map_add' := (𝒟.transition f).map_add'
      map_smul' := (𝒟.transition f).map_smul' }
  let ibc : IsBaseChange T₂.S α := 𝒟.isBaseChange f
  exact ibc.toDual_comp_apply ψ v

private lemma dual_transition_ext {T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀}
    (𝒟 : PDCrystal.{u, v, w} hJ S₀) (f : T₁ ⟶ T₂)
    {η₁ η₂ : Module.Dual T₂.S (𝒟.eval T₂)}
    (h : ∀ v : 𝒟.eval T₁, η₁ (𝒟.transition f v) = η₂ (𝒟.transition f v)) :
    η₁ = η₂ := by
  let φ := f.toAlgHom.toRingHom
  let _ : Algebra T₁.S T₂.S := φ.toAlgebra
  let _ : Module T₁.S (𝒟.eval T₂) := Module.compHom (𝒟.eval T₂) φ
  have _ : IsScalarTower T₁.S T₂.S (𝒟.eval T₂) := ⟨fun r s n ↦ by
    change (φ r * s) • n = φ r • (s • n); rw [mul_smul]⟩
  let α : 𝒟.eval T₁ →ₗ[T₁.S] 𝒟.eval T₂ :=
    { toFun := 𝒟.transition f
      map_add' := (𝒟.transition f).map_add'
      map_smul' := (𝒟.transition f).map_smul' }
  have ibc : IsBaseChange T₂.S α := 𝒟.isBaseChange f
  exact ibc.algHom_ext η₁ η₂ h

/-- Dual crystal `𝒟^∨`, evaluating at `T ↦ Module.Dual T.S (𝒟.eval T)` with transition maps
induced by finite-projective dual base change. -/
def dual (𝒟 : PDCrystal.{u, v, w} hJ S₀) : PDCrystal.{u, v, w} hJ S₀ where
  eval T := Module.Dual T.S (𝒟.eval T)
  finiteEval T := dual_finite_of_finite_projective T.S (𝒟.eval T)
  projectiveEval T := dual_projective_of_finite_projective T.S (𝒟.eval T)
  transition f := dualTransition 𝒟 f
  transition_id T := by
    apply LinearMap.ext; intro ψ
    refine dual_transition_ext 𝒟 (𝟙 T) fun v ↦ ?_
    rw [dualTransition_apply, 𝒟.transition_id]
    rfl
  transition_comp {T₁ T₂ T₃} f g := by
    apply LinearMap.ext; intro ψ
    refine dual_transition_ext 𝒟 (f ≫ g) fun v ↦ ?_
    rw [dualTransition_apply, LinearMap.comp_apply, 𝒟.transition_comp, LinearMap.comp_apply,
      dualTransition_apply, dualTransition_apply]
    rfl
  isBaseChange {T₁ T₂} f := by
    dsimp only [IsBaseChangeAlong]
    let φ := f.toAlgHom.toRingHom
    let _ : Algebra T₁.S T₂.S := φ.toAlgebra
    let _ : Module T₁.S (Module.Dual T₂.S (𝒟.eval T₂)) :=
      Module.compHom (Module.Dual T₂.S (𝒟.eval T₂)) φ
    have _ : IsScalarTower T₁.S T₂.S (Module.Dual T₂.S (𝒟.eval T₂)) := ⟨fun r s η ↦ by
      change (φ r * s) • η = φ r • (s • η); rw [mul_smul]⟩
    let e := dualBaseChangeEquiv (𝒟.isBaseChange f)
    refine IsBaseChange.of_equiv e fun ψ ↦ ?_
    refine dual_transition_ext 𝒟 f fun v ↦ ?_
    change e (1 ⊗ₜ[T₁.S] ψ) (𝒟.transition f v) = dualTransition 𝒟 f ψ (𝒟.transition f v)
    rw [dualTransition_apply, dualBaseChangeEquiv_apply_tmul (𝒟.isBaseChange f) 1 ψ v, one_mul]
    rfl

@[simp]
theorem dual_eval (𝒟 : PDCrystal.{u, v, w} hJ S₀)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    𝒟.dual.eval T = Module.Dual T.S (𝒟.eval T) := by
  dsimp [dual]

/-- Canonical `T.S`-linear equivalence `𝒟.dual.eval T ≃ₗ[T.S] Module.Dual T.S (𝒟.eval T)`. -/
def dualEvalEquiv (𝒟 : PDCrystal.{u, v, w} hJ S₀)
    (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    𝒟.dual.eval T ≃ₗ[T.S] Module.Dual T.S (𝒟.eval T) := by
  dsimp [dual]
  exact LinearEquiv.refl T.S (Module.Dual T.S (𝒟.eval T))

variable (hJ S₀)

/-- Canonical ordinary Barsotti–Tate crystal `𝒟_ord(d, c) = free(d) ⊕ free(c)` of multiplicative
dimension `d` and étale codimension `c` (total height `d + c`). -/
def ordinaryCrystal (d c : ℕ) : PDCrystal.{u, v, w} hJ S₀ :=
  (free hJ S₀ d).directSum (free hJ S₀ c)

@[simp]
theorem ordinaryCrystal_eval (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    (ordinaryCrystal hJ S₀ d c).eval T = ((Fin d → T.S) × (Fin c → T.S)) := by
  dsimp [ordinaryCrystal, directSum, free]

/-- Canonical `T.S`-linear equivalence
`(ordinaryCrystal hJ S₀ d c).eval T ≃ₗ[T.S] ((Fin d → T.S) × (Fin c → T.S))`. -/
def ordinaryCrystalEvalEquiv (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    (ordinaryCrystal hJ S₀ d c).eval T ≃ₗ[T.S] ((Fin d → T.S) × (Fin c → T.S)) := by
  dsimp [ordinaryCrystal, directSum, free]
  exact LinearEquiv.refl T.S ((Fin d → T.S) × (Fin c → T.S))

/-- Non-vacuity witness showing that the free, dual, and ordinary Messing crystal constructors
are inhabited and admit nontrivial crystals of arbitrary dimension and codimension over
any `(hJ, S₀)`. -/
theorem crystal_witness (d c : ℕ) (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    (ordinaryCrystal hJ S₀ d c).eval T = ((Fin d → T.S) × (Fin c → T.S)) ∧
    Module.Finite T.S ((ordinaryCrystal hJ S₀ d c).dual.eval T) :=
  ⟨ordinaryCrystal_eval hJ S₀ d c T, (ordinaryCrystal hJ S₀ d c).dual.finiteEval T⟩

end PDCrystal

end MessingCrystals

end MessingCrystal
