module

public import PaperLib.RingTheory.Dagger.OmegaSequence.Functoriality
public import Mathlib.RingTheory.Etale.Basic

/-!
# First Fundamental and Conormal Exact Sequences for Finite Differentials

This module establishes the two fundamental exact sequences for Grosse-Klönne's universally finite
differential module `TauCeti.Dagger.Omega`:

1. **First fundamental exact sequence**: for any commutative algebra tower `R → A → B`, the
   canonical `B`-linear map `Omega.toRelative R A B : Omega R B →ₗ[B] Omega A B` is surjective;
   when `B` is a `K`-dagger algebra over a complete ultrametric normed field `K`, the sequence
   `B ⊗[A] Omega K A → Omega K B → Omega A B → 0` is exact
   (`Omega.exact_mapBaseChange_toRelative`).
2. **Conormal exact sequence and smooth splitting**: for any Noetherian `R`-algebra `A` with
   `Omega R A` finite and any ideal `I : Ideal A`, the sequence
   `I.Cotangent → (A ⧸ I) ⊗[A] Omega R A → Omega R (A ⧸ I) → 0` is exact
   (`Omega.exact_kerCotangentToTensor_quotientMap`), and `Omega.kerCotangentToTensor` admits an
   `(A ⧸ I)`-linear retraction given an `R`-algebra section modulo `I ^ 2`
   (`Omega.cotangentRetractionOfSection`) or formal smoothness of `A ⧸ I`
   (`Omega.kerCotangentToTensor_injective_of_formallySmooth`), becoming bijective when `A ⧸ I` is
   formally étale (`Omega.kerCotangentToTensor_bijective_of_formallyEtale`).

## Main declarations

* `TauCeti.Dagger.Omega.toRelative`, `TauCeti.Dagger.Omega.toRelative_surjective`,
  `TauCeti.Dagger.Omega.toRelative_self`, `TauCeti.Dagger.Omega.toRelative_comp`,
  `TauCeti.Dagger.Omega.toRelative_comp_apply`
* `TauCeti.Dagger.Omega.finite_relative`, `TauCeti.Dagger.Omega.toRelative_comp_mapBaseChange`,
  `TauCeti.Dagger.Omega.ker_toRelative`, `TauCeti.Dagger.Omega.exact_mapBaseChange_toRelative`
* `TauCeti.Dagger.Omega.kerCotangentToTensor`, `TauCeti.Dagger.Omega.range_kerCotangentToTensor`,
  `TauCeti.Dagger.Omega.quotientMap_comp_kerCotangentToTensor`,
  `TauCeti.Dagger.Omega.exact_kerCotangentToTensor_quotientMap`
* `TauCeti.Dagger.Omega.cotangentRetractionOfSection`,
  `TauCeti.Dagger.Omega.exists_retraction_kerCotangentToTensor_of_section`,
  `TauCeti.Dagger.Omega.kerCotangentToTensor_injective_of_section`,
  `TauCeti.Dagger.Omega.exists_retraction_kerCotangentToTensor_of_formallySmooth`,
  `TauCeti.Dagger.Omega.kerCotangentToTensor_injective_of_formallySmooth`,
  `TauCeti.Dagger.Omega.kerCotangentToTensor_bijective_of_formallyEtale`
-/

public section

open TensorProduct

namespace TauCeti.Dagger.Omega

/-! ### First fundamental exact sequence -/

section ToRelativeGeneral

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Canonical surjective `B`-linear map `Omega R B →ₗ[B] Omega A B` descending
`KaehlerDifferential.map R A B B`. -/
noncomputable def toRelative : Omega R B →ₗ[B] Omega A B :=
  (ofKaehler R B).liftOfSurjective (ofKaehler_surjective R B)
    ⟨(ofKaehler A B).comp (KaehlerDifferential.map R A B B), fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      change ofKaehler A B (KaehlerDifferential.map R A B B x) = 0
      rw [ofKaehler_eq_zero_iff]
      intro N _
      let g : Ω[B⁄R] →ₗ[B] Ω[B⁄A] ⧸ N := N.mkQ.comp (KaehlerDifferential.map R A B B)
      have hg : Function.Surjective g :=
        N.mkQ_surjective.comp (KaehlerDifferential.map_surjective R A B)
      exact (Submodule.Quotient.mk_eq_zero N).mp <|
        (ofKaehler_eq_zero_iff.mp hx) (LinearMap.ker g)
          (Module.Finite.equiv (g.quotKerEquivOfSurjective hg).symm)⟩

/-- Action of `toRelative R A B` on images of Kähler differentials. -/
@[simp, grind =]
theorem toRelative_ofKaehler (x : Ω[B⁄R]) :
    toRelative R A B (ofKaehler R B x) = ofKaehler A B (KaehlerDifferential.map R A B B x) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Composition of `toRelative R A B` with `ofKaehler R B` factors through
`KaehlerDifferential.map R A B B`. -/
theorem toRelative_def :
    (toRelative R A B).comp (ofKaehler R B) =
      (ofKaehler A B).comp (KaehlerDifferential.map R A B B) :=
  LinearMap.ext (toRelative_ofKaehler R A B)

/-- `toRelative R A B` sends `d R B b` to `d A B b`. -/
@[simp, grind =]
theorem toRelative_d (b : B) : toRelative R A B (d R B b) = d A B b := by
  rw [← ofKaehler_D, toRelative_ofKaehler, KaehlerDifferential.map_D, Algebra.algebraMap_self,
    RingHom.id_apply, ofKaehler_D]

/-- `toRelative R A B` is surjective for every commutative algebra tower `R → A → B`. -/
theorem toRelative_surjective : Function.Surjective (toRelative R A B) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_d A B, Submodule.span_le]
  rintro _ ⟨b, rfl⟩; exact ⟨d R B b, toRelative_d R A B b⟩

end ToRelativeGeneral

/-- `toRelative R R B` is the identity `B`-linear map. -/
@[simp]
theorem toRelative_self (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    toRelative R R B = LinearMap.id :=
  hom_ext fun _ ↦ by simp

/-- Transitivity of `toRelative` across a four-ring scalar tower `R → A → B → C`. -/
theorem toRelative_comp (R A B C : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [IsScalarTower A B C] :
    (toRelative A B C).comp (toRelative R A C) = toRelative R B C :=
  hom_ext fun _ ↦ by simp

/-- Pointwise transitivity of `toRelative` across a four-ring scalar tower `R → A → B → C`. -/
@[simp, grind =]
theorem toRelative_comp_apply (R A B C : Type*) [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C]
    [Algebra B C] [IsScalarTower R A C] [IsScalarTower R B C] [IsScalarTower A B C]
    (ω : Omega R C) :
    toRelative A B C (toRelative R A C ω) = toRelative R B C ω :=
  LinearMap.congr_fun (toRelative_comp R A B C) ω

section FirstFundamentalDagger

open scoped TauCeti.Dagger.Omega.RestrictScalars

variable (K A B : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [IsDaggerAlgebra K B] [Algebra A B] [IsScalarTower K A B]

include K in
/-- For a `K`-algebra `A` and a `K`-dagger algebra `B` over `A`, `Omega A B` is finite over `B`. -/
theorem finite_relative : Module.Finite B (Omega A B) :=
  Module.Finite.of_surjective (toRelative K A B) (toRelative_surjective K A B)

/-- The composite `B ⊗[A] Omega K A → Omega K B → Omega A B` vanishes. -/
theorem toRelative_comp_mapBaseChange :
    (toRelative K A B).comp (mapBaseChange K A B) = 0 :=
  hom_ext_baseChange fun _ ↦ by simp

/-- Pointwise vanishing of `toRelative K A B` on the image of `mapBaseChange K A B`. -/
@[simp, grind =]
theorem toRelative_mapBaseChange_apply (z : B ⊗[A] Omega K A) :
    toRelative K A B (mapBaseChange K A B z) = 0 :=
  LinearMap.congr_fun (toRelative_comp_mapBaseChange K A B) z

/-- Exactness equality `ker (toRelative K A B) = range (mapBaseChange K A B)`. -/
theorem ker_toRelative :
    LinearMap.ker (toRelative K A B) = LinearMap.range (mapBaseChange K A B) := by
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (toRelative_comp_mapBaseChange K A B))
  set J := LinearMap.range (mapBaseChange K A B)
  have : IsNoetherianRing B := IsDaggerAlgebra.isNoetherianRing (K := K)
  have : IsNoetherian B (Omega K B ⧸ J) := isNoetherian_of_isNoetherianRing_of_finite B _
  let D₀ : Derivation K B (Omega K B ⧸ J) := J.mkQ.compDer (d K B)
  have hvanish (a : A) : D₀ (algebraMap A B a) = 0 :=
    (Submodule.Quotient.mk_eq_zero J).mpr ⟨1 ⊗ₜ[A] d K A a, by simp⟩
  let D₁ : Derivation A B (Omega K B ⧸ J) :=
    { toFun := D₀, map_add' := D₀.map_add, map_one_eq_zero' := D₀.map_one_eq_zero,
      leibniz' := D₀.leibniz,
      map_smul' := fun a b ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, D₀.leibniz, hvanish a, smul_zero, add_zero,
          IsScalarTower.algebraMap_smul] }
  have hsec : (lift D₁).comp (toRelative K A B) = J.mkQ := hom_ext fun b ↦ by simp [D₁, D₀]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  exact (Submodule.Quotient.mk_eq_zero J).mp <| by
    simpa only [LinearMap.comp_apply, hω, map_zero, Submodule.mkQ_apply] using
      (LinearMap.congr_fun hsec ω).symm

/-- **First fundamental exact sequence**: `B ⊗[A] Omega K A → Omega K B → Omega A B` is
exact. -/
theorem exact_mapBaseChange_toRelative :
    Function.Exact (mapBaseChange K A B) (toRelative K A B) :=
  LinearMap.exact_iff.mpr (ker_toRelative K A B)

end FirstFundamentalDagger

/-! ### Conormal exact sequence and smooth splitting -/

section Conormal

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A)

private noncomputable def kerToTensor : I →ₗ[A] (A ⧸ I) ⊗[A] Omega R A where
  toFun x := (1 : A ⧸ I) ⊗ₜ[A] d R A x.1
  map_add' x y := by simp [tmul_add]
  map_smul' a x := by
    simp only [SetLike.val_smul, smul_eq_mul, Derivation.leibniz, tmul_add, tmul_smul, smul_tmul']
    have hx0 : (x.1 : A) • (1 : A ⧸ I) = 0 := by
      rw [← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr x.2]
    rw [hx0, zero_tmul, add_zero, RingHom.id_apply]

/-- Conormal `(A ⧸ I)`-linear map `I.Cotangent →ₗ[A ⧸ I] (A ⧸ I) ⊗[A] Omega R A` sending
`I.toCotangent x` to `1 ⊗ₜ[A] d R A x`. -/
noncomputable def kerCotangentToTensor :
    I.Cotangent →ₗ[A ⧸ I] (A ⧸ I) ⊗[A] Omega R A := by
  let uA : I.Cotangent →ₗ[A] (A ⧸ I) ⊗[A] Omega R A :=
    Submodule.liftQ _ (kerToTensor R A I) <| by
      rw [Submodule.smul_eq_map₂]
      refine iSup_le_iff.mpr ?_
      simp only [Submodule.map_le_iff_le_comap, Subtype.forall]
      rintro x hx y -
      simp only [Submodule.mem_comap, LinearMap.lsmul_apply, LinearMap.mem_ker, map_smul,
        kerToTensor, LinearMap.coe_mk, AddHom.coe_mk, smul_tmul']
      have hx0 : x • (1 : A ⧸ I) = 0 := by
        rw [← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      rw [hx0, zero_tmul]
  exact
    { toFun := uA
      map_add' := uA.map_add
      map_smul' := fun b z ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul,
          uA.map_smul, IsScalarTower.algebraMap_smul] }

/-- Action of `kerCotangentToTensor R A I` on a cotangent class `I.toCotangent x`. -/
@[simp, grind =]
theorem kerCotangentToTensor_toCotangent (x : I) :
    kerCotangentToTensor R A I (I.toCotangent x) = (1 : A ⧸ I) ⊗ₜ[A] d R A x.1 :=
  (rfl)

/-- The image of `kerCotangentToTensor R A I` is `quotientRelations R A I`. -/
theorem range_kerCotangentToTensor :
    LinearMap.range (kerCotangentToTensor R A I) = quotientRelations R A I := by
  rw [quotientRelations_eq_span R A I (I : Set A) (Ideal.span_eq I)]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I z
    exact Submodule.subset_span ⟨x.1, x.2, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨I.toCotangent ⟨x, hx⟩, rfl⟩

section Exact

variable [IsNoetherianRing A] [Module.Finite A (Omega R A)]

/-- The composite `I / I² → (A ⧸ I) ⊗[A] Omega R A → Omega R (A ⧸ I)` vanishes. -/
theorem quotientMap_comp_kerCotangentToTensor :
    (quotientMap R A I).comp (kerCotangentToTensor R A I) = 0 := by
  rw [← LinearMap.range_le_ker_iff, range_kerCotangentToTensor, ker_quotientMap]

/-- Pointwise vanishing of `quotientMap R A I` on the image of `kerCotangentToTensor R A I`. -/
@[simp, grind =]
theorem quotientMap_kerCotangentToTensor_apply (z : I.Cotangent) :
    quotientMap R A I (kerCotangentToTensor R A I z) = 0 :=
  LinearMap.congr_fun (quotientMap_comp_kerCotangentToTensor R A I) z

/-- **Conormal exact sequence**: `I.Cotangent → (A ⧸ I) ⊗[A] Omega R A → Omega R (A ⧸ I)`
is exact. -/
theorem exact_kerCotangentToTensor_quotientMap :
    Function.Exact (kerCotangentToTensor R A I) (quotientMap R A I) := by
  rw [LinearMap.exact_iff, ker_quotientMap, range_kerCotangentToTensor]

end Exact

section Splitting

private theorem section_sub_mem_cotangentIdeal (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I))
    (a : A) :
    Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a) ∈ I.cotangentIdeal := by
  let q : (A ⧸ I ^ 2) →ₐ[R] (A ⧸ I) :=
    Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)
  have hqs : q (s (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk I a :=
    AlgHom.congr_fun hs (Ideal.Quotient.mk I a)
  have hq_sub : q (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a)) = 0 := by
    rw [map_sub, hqs, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk, sub_self]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a))
  rw [← hb] at hq_sub ⊢
  rw [Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hq_sub
  exact Ideal.mk_mem_cotangentIdeal.mpr hq_sub

private noncomputable def sectionToCotangentIdealDerivation (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I)) :
    Derivation R A I.cotangentIdeal where
  toFun a := ⟨Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a),
    section_sub_mem_cotangentIdeal R A I s hs a⟩
  map_add' a b := Subtype.ext <| by
    change Ideal.Quotient.mk (I ^ 2) (a + b) - s (Ideal.Quotient.mk I (a + b)) =
      (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a)) +
        (Ideal.Quotient.mk (I ^ 2) b - s (Ideal.Quotient.mk I b))
    rw [map_add, map_add, map_add, add_sub_add_comm]
  map_smul' r a := Subtype.ext <| by
    change Ideal.Quotient.mk (I ^ 2) (r • a) - s (Ideal.Quotient.mk I (r • a)) =
      r • (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a))
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, map_smul,
      map_smul s, smul_sub]
  map_one_eq_zero' := Subtype.ext <| by
    change Ideal.Quotient.mk (I ^ 2) 1 - s (Ideal.Quotient.mk I 1) = 0
    rw [map_one, map_one, map_one, sub_self]
  leibniz' a b := Subtype.ext <| by
    have hzero : (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a)) *
        (Ideal.Quotient.mk (I ^ 2) b - s (Ideal.Quotient.mk I b)) = 0 := by
      have hxy : (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a)) *
          (Ideal.Quotient.mk (I ^ 2) b - s (Ideal.Quotient.mk I b)) ∈ I.cotangentIdeal ^ 2 := by
        rw [pow_two I.cotangentIdeal]
        exact Ideal.mul_mem_mul (section_sub_mem_cotangentIdeal R A I s hs a)
          (section_sub_mem_cotangentIdeal R A I s hs b)
      exact ((Submodule.eq_bot_iff _).mp (Ideal.cotangentIdeal_square I)) _ hxy
    have hsmulA (c : A) (z : A ⧸ I ^ 2) : c • z = Ideal.Quotient.mk (I ^ 2) c * z := by
      rw [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def]
    change Ideal.Quotient.mk (I ^ 2) (a * b) - s (Ideal.Quotient.mk I (a * b)) =
      a • (Ideal.Quotient.mk (I ^ 2) b - s (Ideal.Quotient.mk I b)) +
        b • (Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a))
    rw [map_mul, map_mul, map_mul s, hsmulA, hsmulA]
    set u := Ideal.Quotient.mk (I ^ 2) a; set v := Ideal.Quotient.mk (I ^ 2) b
    set x := s (Ideal.Quotient.mk I a); set y := s (Ideal.Quotient.mk I b)
    calc u * v - x * y = u * (v - y) + v * (u - x) - (u - x) * (v - y) := by ring
      _ = u * (v - y) + v * (u - x) := by rw [hzero, sub_zero]

private theorem coe_sectionToCotangentIdealDerivation_apply (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I))
    (a : A) :
    (sectionToCotangentIdealDerivation R A I s hs a : A ⧸ I ^ 2) =
      Ideal.Quotient.mk (I ^ 2) a - s (Ideal.Quotient.mk I a) :=
  (rfl)

variable [IsNoetherianRing A]

/-- `(A ⧸ I)`-linear retraction of `kerCotangentToTensor R A I` induced by an `R`-algebra section
`s : A ⧸ I →ₐ[R] A ⧸ I ^ 2`. -/
noncomputable def cotangentRetractionOfSection (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I)) :
    ((A ⧸ I) ⊗[A] Omega R A) →ₗ[A ⧸ I] I.Cotangent :=
  have : Module.Finite A I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : Module.Finite A I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent (Ideal.toCotangent_surjective I)
  have : IsNoetherian A I.Cotangent := isNoetherian_of_isNoetherianRing_of_finite A I.Cotangent
  (lift (I.cotangentEquivIdeal.symm.toLinearMap.compDer
    (sectionToCotangentIdealDerivation R A I s hs))).liftBaseChange (A ⧸ I)

/-- `cotangentRetractionOfSection R A I s hs` is a left inverse to `kerCotangentToTensor R A I`. -/
@[simp, grind =]
theorem cotangentRetractionOfSection_comp_kerCotangentToTensor
    (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I)) :
    (cotangentRetractionOfSection R A I s hs).comp (kerCotangentToTensor R A I) = LinearMap.id := by
  have : Module.Finite A I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : Module.Finite A I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent (Ideal.toCotangent_surjective I)
  have : IsNoetherian A I.Cotangent := isNoetherian_of_isNoetherianRing_of_finite A I.Cotangent
  ext z
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I z
  rw [LinearMap.comp_apply, LinearMap.id_apply, kerCotangentToTensor_toCotangent]
  change (lift (I.cotangentEquivIdeal.symm.toLinearMap.compDer
    (sectionToCotangentIdealDerivation R A I s hs))).liftBaseChange (A ⧸ I)
      ((1 : A ⧸ I) ⊗ₜ[A] d R A x.1) = I.toCotangent x
  rw [LinearMap.liftBaseChange_tmul, one_smul, lift_d]
  change I.cotangentEquivIdeal.symm (sectionToCotangentIdealDerivation R A I s hs x.1) =
    I.toCotangent x
  rw [← I.cotangentEquivIdeal_symm_apply x.1 x.2]
  refine congrArg I.cotangentEquivIdeal.symm (Subtype.ext ?_)
  rw [coe_sectionToCotangentIdealDerivation_apply, Ideal.Quotient.eq_zero_iff_mem.mpr x.2,
    map_zero, sub_zero]
  rfl

/-- Pointwise left-inverse identity for `cotangentRetractionOfSection` and
`kerCotangentToTensor`. -/
@[simp, grind =]
theorem cotangentRetractionOfSection_kerCotangentToTensor_apply
    (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I))
    (z : I.Cotangent) :
    cotangentRetractionOfSection R A I s hs (kerCotangentToTensor R A I z) = z :=
  LinearMap.congr_fun (cotangentRetractionOfSection_comp_kerCotangentToTensor R A I s hs) z

/-- Existence of an `(A ⧸ I)`-linear retraction of `kerCotangentToTensor R A I` given a section
modulo `I ^ 2`. -/
theorem exists_retraction_kerCotangentToTensor_of_section
    (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I)) :
    ∃ r : ((A ⧸ I) ⊗[A] Omega R A) →ₗ[A ⧸ I] I.Cotangent,
      r.comp (kerCotangentToTensor R A I) = LinearMap.id :=
  ⟨cotangentRetractionOfSection R A I s hs,
    cotangentRetractionOfSection_comp_kerCotangentToTensor R A I s hs⟩

/-- Injectivity of `kerCotangentToTensor R A I` given an `R`-algebra section modulo `I ^ 2`. -/
theorem kerCotangentToTensor_injective_of_section
    (s : (A ⧸ I) →ₐ[R] (A ⧸ I ^ 2))
    (hs : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)).comp s =
      AlgHom.id R (A ⧸ I)) :
    Function.Injective (kerCotangentToTensor R A I) :=
  Function.LeftInverse.injective
    (cotangentRetractionOfSection_kerCotangentToTensor_apply R A I s hs)

/-- Formal smoothness of `A ⧸ I` over `R` splits `kerCotangentToTensor R A I` on the left. -/
theorem exists_retraction_kerCotangentToTensor_of_formallySmooth
    [Algebra.FormallySmooth R (A ⧸ I)] :
    ∃ r : ((A ⧸ I) ⊗[A] Omega R A) →ₗ[A ⧸ I] I.Cotangent,
      r.comp (kerCotangentToTensor R A I) = LinearMap.id := by
  let q : (A ⧸ I ^ 2) →ₐ[R] (A ⧸ I) :=
    Ideal.Quotient.factorₐ R (Ideal.pow_le_self two_ne_zero)
  have hsurj : Function.Surjective q :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_self two_ne_zero)
  have hker : RingHom.ker q.toRingHom = I.cotangentIdeal := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp [q, Ideal.mk_mem_cotangentIdeal, Ideal.Quotient.eq_zero_iff_mem]
  have hnil : IsNilpotent (RingHom.ker (q : (A ⧸ I ^ 2) →+* A ⧸ I)) :=
    ⟨2, (congrArg (· ^ 2) hker).trans (Ideal.cotangentIdeal_square I)⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R (A ⧸ I)) q hsurj hnil
  exact exists_retraction_kerCotangentToTensor_of_section R A I s
    (AlgHom.ext <| Algebra.FormallySmooth.liftOfSurjective_apply _ _ hsurj hnil)

/-- When `A ⧸ I` is formally smooth over `R`, `kerCotangentToTensor R A I` is injective. -/
theorem kerCotangentToTensor_injective_of_formallySmooth [Algebra.FormallySmooth R (A ⧸ I)] :
    Function.Injective (kerCotangentToTensor R A I) := by
  obtain ⟨r, hr⟩ := exists_retraction_kerCotangentToTensor_of_formallySmooth R A I
  exact Function.LeftInverse.injective (g := r) fun z ↦ LinearMap.congr_fun hr z

/-- When `A ⧸ I` is formally étale over `R`, `kerCotangentToTensor R A I` is bijective. -/
theorem kerCotangentToTensor_bijective_of_formallyEtale [Module.Finite A (Omega R A)]
    [Algebra.FormallyEtale R (A ⧸ I)] :
    Function.Bijective (kerCotangentToTensor R A I) :=
  ⟨kerCotangentToTensor_injective_of_formallySmooth R A I, fun z ↦
    (exact_kerCotangentToTensor_quotientMap R A I z).mp (Subsingleton.elim _ _)⟩

end Splitting

end Conormal

end TauCeti.Dagger.Omega
