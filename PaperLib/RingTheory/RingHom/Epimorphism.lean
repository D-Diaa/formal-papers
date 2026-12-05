module

public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Unramified

import Mathlib.RingTheory.Ideal.Int

/-!
# Epimorphisms of Commutative Rings and the Ferrand–Lazard Counterexample

This module develops epimorphisms of commutative semirings and commutative rings on top of
Mathlib's `Algebra.IsEpi` and `CommRingCat.epi_iff_epi`, together with Lazard's ternary zigzag
construction of a non-surjective integral epimorphism and concrete flat/non-flat witnesses.

## Main declarations

- `Algebra.IsEpi`: `of_isLocalization`, `ext`, `trans`, `of_tower_top`, `baseChange`.
- `RingHom`: `IsEpimorphism`, `isEpimorphism_def`, `isEpimorphism_algebraMap`,
  `isEpimorphism_iff_forall_one_tmul_eq`, `isEpimorphism_tfae`,
  `faithfullyFlat_and_isEpimorphism_iff_bijective`, `FaithfullyFlat.isEpimorphism_iff_bijective`,
  `not_isEpimorphism_rat_prod`, `isEpimorphism_away_fst_rat_prod`,
  `isEpimorphism_away_snd_rat_prod`, `isEpimorphism_algebraMap_int_rat`, `flat_algebraMap_int_rat`,
  `injective_algebraMap_int_rat`, `not_surjective_algebraMap_int_rat`,
  `not_isIntegral_algebraMap_int_rat`, `isEpimorphism_int_prod_away_two_zmod_two`,
  `bijective_comap_int_prod_away_two_zmod_two`, `not_surjective_int_prod_away_two_zmod_two`,
  `not_flat_int_prod_away_two_zmod_two`.
- `Algebra`: `isEpi_iff_bijective_lmul'`, `isEpi_iff_ker_lmul'_eq_bot`,
  `isEpi_iff_subsingleton_tensor_quotient`, `isEpi_tfae`, `FormallyUnramified.of_isEpi`;
  `CommRingCat.epi_ofHom_iff_isEpimorphism`.
- `FerrandLazard`: `ferrandLazardIdeal`, `FerrandLazardTarget`, `ferrandLazardX`, `ferrandLazardA`,
  `ferrandLazardB`, `ferrandLazardC`, `ferrandLazardSource`, `ferrandLazardHom`,
  `ferrandLazardHom_injective`, `ferrandLazardHom_isIntegral`, `ferrandLazardHom_isEpimorphism`,
  `ferrandLazardX_zero_notMem_source`, `not_surjective_ferrandLazardHom`.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors
open CategoryTheory

universe u v w

namespace Algebra.IsEpi

/-- Every localization of a commutative semiring `R` at a submonoid `M` is epimorphic over `R`. -/
theorem of_isLocalization {R : Type u} [CommSemiring R] (M : Submonoid R) (S : Type v)
    [CommSemiring S] [Algebra R S] [IsLocalization M S] : Algebra.IsEpi R S := by
  refine (Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr fun x ↦ ?_
  obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M x; dsimp only at hrm
  obtain ⟨u, hu⟩ := IsLocalization.map_units S m
  have hx : x = ↑u⁻¹ * algebraMap R S r :=
    (Units.mul_left_inj u).mp (by rw [mul_right_comm, Units.inv_mul, one_mul, hu, hrm])
  have hm : algebraMap R S m ⊗ₜ[R] x = (1 : S) ⊗ₜ[R] algebraMap R S r := by
    rw [Algebra.algebraMap_eq_smul_one (R := R) (A := S) m, _root_.TensorProduct.smul_tmul,
      Algebra.smul_def, mul_comm, hrm]
  calc (1 : S) ⊗ₜ[R] x = (↑u⁻¹ ⊗ₜ[R] (1 : S)) * (algebraMap R S m ⊗ₜ[R] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← hu, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ ⊗ₜ[R] (1 : S)) * (algebraMap R S r ⊗ₜ[R] (1 : S)) := by
        rw [hm, Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul]
    _ = x ⊗ₜ[R] (1 : S) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hx]

/-- The canonical localization `Localization M` of a commutative semiring `R` is epimorphic. -/
instance instLocalization {R : Type u} [CommSemiring R] (M : Submonoid R) :
    Algebra.IsEpi R (Localization M) := of_isLocalization M (Localization M)

/-- The localization `Localization.Away r` of a commutative semiring `R` is epimorphic. -/
instance instLocalizationAway {R : Type u} [CommSemiring R] (r : R) :
    Algebra.IsEpi R (Localization.Away r) :=
  of_isLocalization (Submonoid.powers r) (Localization.Away r)

/-- Right-cancellation of semiring homomorphisms out of an epimorphic commutative `R`-algebra. -/
theorem ext {R : Type u} {S : Type v} {U : Type w} [CommSemiring R] [CommSemiring S] [Semiring U]
    [Algebra R S] [Algebra.IsEpi R S] {h₁ h₂ : S →+* U}
    (h : h₁.comp (algebraMap R S) = h₂.comp (algebraMap R S)) : h₁ = h₂ := by
  let B : S →+ S →+ U :=
    { toFun s₁ := { toFun s₂ := h₁ s₁ * h₂ s₂, map_zero' := by rw [map_zero, mul_zero]
                    map_add' _ _ := by rw [map_add, mul_add] }
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp [add_mul] }
  have hB (r : R) (s₁ s₂ : S) : B (r • s₁) s₂ = B s₁ (r • s₂) := by
    dsimp [B]; have hr : h₁ (algebraMap R S r) = h₂ (algebraMap R S r) := RingHom.congr_fun h r
    rw [Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap R S r) s₁, map_mul, map_mul,
      mul_assoc, hr, ← mul_assoc]
  ext b; simpa [B] using (congrArg (TensorProduct.liftAddHom B hB)
    ((Algebra.isEpi_iff_forall_one_tmul_eq R S).mp inferInstance b)).symm

/-- Transitivity of `Algebra.IsEpi` along scalar towers of commutative semirings. -/
theorem trans (R : Type u) (S : Type v) (T : Type w) [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsEpi R S] [Algebra.IsEpi S T] : Algebra.IsEpi R T := by
  refine (Algebra.isEpi_iff_forall_one_tmul_eq R T).mpr fun t ↦ ?_
  let ι₁ : T →+* T ⊗[R] T := Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : T →+* T ⊗[R] T := (Algebra.TensorProduct.includeRight (R := R) (A := T)).toRingHom
  have hR : ι₁.comp (algebraMap R T) = ι₂.comp (algebraMap R T) := by
    ext r; change algebraMap R T r ⊗ₜ[R] (1 : T) = (1 : T) ⊗ₜ[R] algebraMap R T r
    rw [Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul]
  have hS : (ι₁.comp (algebraMap S T)).comp (algebraMap R S) =
      (ι₂.comp (algebraMap S T)).comp (algebraMap R S) := by
    simpa [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] using hR
  exact (RingHom.congr_fun (ext (ext hS)) t).symm

/-- Right-factor cancellation of `Algebra.IsEpi` along scalar towers of commutative semirings. -/
theorem of_tower_top (R : Type u) (S : Type v) (T : Type w) [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsEpi R T] : Algebra.IsEpi S T := by
  refine (Algebra.isEpi_iff_forall_one_tmul_eq S T).mpr fun t ↦ ?_
  let ψ : T ⊗[R] T →+* T ⊗[S] T :=
    Algebra.TensorProduct.mapRingHom (algebraMap R S) (RingHom.id T) (RingHom.id T)
      (by ext r; exact IsScalarTower.algebraMap_apply R S T r)
      (by ext r; exact IsScalarTower.algebraMap_apply R S T r)
  simpa [ψ] using congrArg ψ ((Algebra.isEpi_iff_forall_one_tmul_eq R T).mp inferInstance t)

/-- Cobase change preserves `Algebra.IsEpi` over commutative semirings. -/
instance baseChange {R : Type u} {S : Type v} {R' : Type w} [CommSemiring R] [CommSemiring S]
    [CommSemiring R'] [Algebra R S] [Algebra R R'] [Algebra.IsEpi R S] :
    Algebra.IsEpi R' (R' ⊗[R] S) := by
  refine (Algebra.isEpi_iff_forall_one_tmul_eq R' (R' ⊗[R] S)).mpr fun x ↦ ?_
  let e := Algebra.TensorProduct.cancelBaseChange R R' R' (R' ⊗[R] S) S
  apply e.injective; induction x using TensorProduct.inductionOn with
  | add _ _ hy hz => simp [TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, hy, hz]
  | tmul r' s =>
    have hs := (Algebra.isEpi_iff_forall_one_tmul_eq R S).mp inferInstance s
    have h1 : e ((1 : R' ⊗[R] S) ⊗ₜ[R'] (r' ⊗ₜ[R] s)) = (r' ⊗ₜ[R] (1 : S)) ⊗ₜ[R] s := by
      rw [Algebra.TensorProduct.cancelBaseChange_tmul]
      simp [Algebra.TensorProduct.one_def, Algebra.smul_def]
    have h2 : e ((r' ⊗ₜ[R] s) ⊗ₜ[R'] (1 : R' ⊗[R] S)) = (r' ⊗ₜ[R] s) ⊗ₜ[R] (1 : S) := by
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    rw [h1, h2]; exact (_root_.TensorProduct.assoc R R' S S).injective (by simp [hs])

end Algebra.IsEpi

namespace RingHom

/-- A homomorphism `f : R →+* S` of commutative semirings is an epimorphism if `S` is epimorphic
over `R` via `f.toAlgebra`. -/
@[algebraize RingHom.IsEpimorphism.toAlgebra]
def IsEpimorphism {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    Prop := @Algebra.IsEpi R S _ _ f.toAlgebra

theorem isEpimorphism_def {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : f.IsEpimorphism ↔ @Algebra.IsEpi R S _ _ f.toAlgebra := Iff.rfl

/-- Bridge from `RingHom.IsEpimorphism f` to `Algebra.IsEpi R S` for `f.toAlgebra`. -/
theorem IsEpimorphism.toAlgebra {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : f.IsEpimorphism) : @Algebra.IsEpi R S _ _ f.toAlgebra := hf

@[simp, grind =]
theorem isEpimorphism_algebraMap {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    [Algebra R S] : (algebraMap R S).IsEpimorphism ↔ Algebra.IsEpi R S := by
  rw [IsEpimorphism, toAlgebra_algebraMap]

/-- Elementwise tensor-square criterion `∀ b, 1 ⊗ₜ b = b ⊗ₜ 1` for `RingHom.IsEpimorphism`. -/
theorem isEpimorphism_iff_forall_one_tmul_eq {R : Type u} {S : Type v} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) :
    f.IsEpimorphism ↔ (let _ := f.toAlgebra; ∀ b : S, (1 : S) ⊗ₜ[R] b = b ⊗ₜ[R] 1) := by
  let _ := f.toAlgebra; exact Algebra.isEpi_iff_forall_one_tmul_eq R S

namespace IsEpimorphism

/-- The localization map `algebraMap R S` at any submonoid `M : Submonoid R` is an epimorphism. -/
theorem algebraMap_isLocalization {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] : (algebraMap R S).IsEpimorphism :=
  isEpimorphism_algebraMap.mpr (Algebra.IsEpi.of_isLocalization M S)

/-- Every surjective homomorphism of commutative semirings is an epimorphism. -/
theorem of_surjective {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Surjective f) : f.IsEpimorphism := by
  let _ := f.toAlgebra; exact Algebra.isEpi_of_surjective_algebraMap R S hf

/-- The identity homomorphism of any commutative semiring is an epimorphism. -/
theorem id (R : Type u) [CommSemiring R] : (RingHom.id R).IsEpimorphism :=
  of_surjective Function.surjective_id

/-- Every bijective homomorphism of commutative semirings is an epimorphism. -/
theorem of_bijective {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Bijective f) : f.IsEpimorphism := of_surjective hf.surjective

/-- Right-cancellation along an epimorphism of commutative semirings into any semiring `U`. -/
theorem ext {R : Type u} {S : Type v} {U : Type w} [CommSemiring R] [CommSemiring S] [Semiring U]
    {f : R →+* S} (hf : f.IsEpimorphism) {h₁ h₂ : S →+* U} (h : h₁.comp f = h₂.comp f) :
    h₁ = h₂ := by
  let _ := f.toAlgebra; have _ : Algebra.IsEpi R S := hf; exact Algebra.IsEpi.ext h

/-- Epimorphisms of commutative semirings are closed under composition across universes. -/
theorem comp {R : Type u} {S : Type v} {T : Type w} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] {g : S →+* T} {f : R →+* S} (hg : g.IsEpimorphism) (hf : f.IsEpimorphism) :
    (g.comp f).IsEpimorphism := by algebraize [f, g, g.comp f]; exact Algebra.IsEpi.trans R S T

/-- Right-factor cancellation: if `g.comp f` is an epimorphism, then `g` is an epimorphism. -/
theorem of_comp {R : Type u} {S : Type v} {T : Type w} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] {f : R →+* S} {g : S →+* T} (h : (g.comp f).IsEpimorphism) :
    g.IsEpimorphism := by algebraize [f, g, g.comp f]; exact Algebra.IsEpi.of_tower_top R S T

/-- `RingHom.IsEpimorphism` contains all identity ring homomorphisms. -/
theorem containsIdentities : ContainsIdentities.{u} IsEpimorphism := fun R _ ↦ id R

/-- `RingHom.IsEpimorphism` is stable under composition of commutative ring homomorphisms. -/
theorem stableUnderComposition : StableUnderComposition.{u} IsEpimorphism :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hg.comp hf

/-- `RingHom.IsEpimorphism` respects ring isomorphisms on either side. -/
theorem respectsIso : RespectsIso.{u} IsEpimorphism :=
  stableUnderComposition.respectsIso fun e ↦ of_bijective e.bijective

/-- `RingHom.IsEpimorphism` is stable under cobase change along pushouts of commutative rings. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange.{u} IsEpimorphism := by
  refine .mk respectsIso ?_; introv h; rw [isEpimorphism_algebraMap] at h ⊢; infer_instance

/-- `RingHom.IsEpimorphism` holds for all localization maps of commutative rings. -/
theorem holdsForLocalization : HoldsForLocalization.{u} IsEpimorphism :=
  fun _ _ _ _ _ M _ ↦ algebraMap_isLocalization M

/-- `RingHom.IsEpimorphism` holds for all localizations away from an element. -/
theorem holdsForLocalizationAway : HoldsForLocalizationAway.{u} IsEpimorphism :=
  holdsForLocalization.holdsForLocalizationAway

end IsEpimorphism

end RingHom

namespace Algebra

/-- A commutative `R`-algebra `S` is epimorphic iff `Algebra.TensorProduct.lmul' R` is bijective. -/
theorem isEpi_iff_bijective_lmul' (R : Type u) (S : Type v) [CommSemiring R] [CommSemiring S]
    [Algebra R S] :
    Algebra.IsEpi R S ↔ Function.Bijective (Algebra.TensorProduct.lmul' R (S := S)) := by
  have heq : (Algebra.TensorProduct.lmul' R (S := S) : S ⊗[R] S → S) =
      (_root_.TensorProduct.lift (LinearMap.mul R S) : S ⊗[R] S → S) := by
    ext x; change (Algebra.TensorProduct.lmul' R (S := S)).toLinearMap x = _
    rw [Algebra.TensorProduct.lmul'_toLinearMap]; rfl
  exact ⟨fun h ↦ ⟨by rw [heq]; exact h.injective_lift_mul, fun s ↦ ⟨s ⊗ₜ[R] 1, by simp⟩⟩,
    fun h ↦ ⟨by rw [← heq]; exact h.1⟩⟩

/-- Over commutative rings, `S` is epimorphic over `R` iff `ker (lmul' R).toRingHom = ⊥`. -/
theorem isEpi_iff_ker_lmul'_eq_bot (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] :
    Algebra.IsEpi R S ↔ RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom = ⊥ := by
  rw [isEpi_iff_bijective_lmul', ← RingHom.injective_iff_ker_eq_bot]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s ↦ ⟨s ⊗ₜ[R] 1, by simp⟩⟩⟩

/-- Over commutative rings, `S` is epimorphic over `R` iff `S ⊗[R] (S ⧸ range f)` vanishes. -/
theorem isEpi_iff_subsingleton_tensor_quotient (R : Type u) (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] : Algebra.IsEpi R S ↔
      Subsingleton (S ⊗[R] (S ⧸ LinearMap.range (Algebra.linearMap R S))) := by
  let e := _root_.TensorProduct.tensorQuotientEquiv (R := R) S
    (LinearMap.range (Algebra.linearMap R S))
  rw [isEpi_iff_forall_one_tmul_eq, e.subsingleton_congr, Submodule.Quotient.subsingleton_iff]
  refine ⟨fun h ↦ Submodule.eq_top_iff'.mpr fun z ↦ TensorProduct.inductionOn z
    (fun s₁ s₂ ↦ by
      have hz : s₁ ⊗ₜ[R] s₂ = (s₁ * s₂) ⊗ₜ[R] (1 : S) := by
        calc s₁ ⊗ₜ[R] s₂ = (s₁ ⊗ₜ[R] (1 : S)) * ((1 : S) ⊗ₜ[R] s₂) := by simp
          _ = (s₁ * s₂) ⊗ₜ[R] (1 : S) := by rw [h s₂]; simp
      rw [hz]; exact ⟨(s₁ * s₂) ⊗ₜ[R] ⟨1, ⟨1, map_one (algebraMap R S)⟩⟩, by simp⟩)
    (fun _ _ hx hy ↦ add_mem hx hy), fun h b ↦ ?_⟩
  obtain ⟨w, hw⟩ : (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S) ∈ LinearMap.range (_root_.TensorProduct.map
      (LinearMap.id : S →ₗ[R] S) (LinearMap.range (Algebra.linearMap R S)).subtype) := by
    rw [h]; trivial
  have hrange : ∀ u : S ⊗[R] LinearMap.range (Algebra.linearMap R S),
      ∃ c : S, _root_.TensorProduct.map (LinearMap.id : S →ₗ[R] S)
        (LinearMap.range (Algebra.linearMap R S)).subtype u = c ⊗ₜ[R] (1 : S) := by
    intro u; induction u using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      obtain ⟨c₁, hc₁⟩ := hx; obtain ⟨c₂, hc₂⟩ := hy
      exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, _root_.TensorProduct.add_tmul]⟩
    | tmul s y =>
      obtain ⟨r, hr⟩ := y.2; refine ⟨algebraMap R S r * s, ?_⟩
      change s ⊗ₜ[R] (y : S) = (algebraMap R S r * s) ⊗ₜ[R] (1 : S)
      rw [← hr, Algebra.linearMap_apply, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
        _root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul']
  obtain ⟨c, hc⟩ := hrange w
  have hEq : c ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S) := hc.symm.trans hw
  have hmul := congrArg (Algebra.TensorProduct.lmul' R (S := S)) hEq
  simp only [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, sub_self] at hmul
  rw [hmul, _root_.TensorProduct.zero_tmul] at hEq; exact sub_eq_zero.mp hEq.symm

/-- **Silver–Olivier Six-Way Characterization** (`Algebra` form). -/
theorem isEpi_tfae (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    List.TFAE
      [Algebra.IsEpi R S,
       ∀ (T : Type u) [CommRing T] (g₁ g₂ : S →+* T),
         g₁.comp (algebraMap R S) = g₂.comp (algebraMap R S) → g₁ = g₂,
       ∀ b : S, (1 : S) ⊗ₜ[R] b = b ⊗ₜ[R] 1,
       Function.Bijective (Algebra.TensorProduct.lmul' R (S := S)),
       RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom = ⊥,
       Subsingleton (S ⊗[R] (S ⧸ LinearMap.range (Algebra.linearMap R S)))] := by
  tfae_have 1 → 2 := fun _ _ _ _ _ h ↦ Algebra.IsEpi.ext h
  tfae_have 2 → 3 := fun h b ↦ by
    have hEq := h (S ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom
      (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom <| by
        ext r; change algebraMap R S r ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] algebraMap R S r
        rw [Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul]
    exact (RingHom.congr_fun hEq b).symm
  tfae_have 3 → 1 := (isEpi_iff_forall_one_tmul_eq R S).mpr
  tfae_have 1 ↔ 4 := isEpi_iff_bijective_lmul' R S
  tfae_have 1 ↔ 5 := isEpi_iff_ker_lmul'_eq_bot R S
  tfae_have 1 ↔ 6 := isEpi_iff_subsingleton_tensor_quotient R S
  tfae_finish

/-- Every epimorphic commutative `R`-algebra is formally unramified. -/
instance (priority := 100) FormallyUnramified.of_isEpi {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.IsEpi R S] : Algebra.FormallyUnramified R S := by
  rw [Algebra.formallyUnramified_iff]
  have hker : KaehlerDifferential.ideal R S = ⊥ :=
    (Algebra.isEpi_iff_ker_lmul'_eq_bot R S).mp inferInstance
  change Subsingleton (KaehlerDifferential.ideal R S).Cotangent
  rw [Ideal.cotangent_subsingleton_iff, hker]; exact IsIdempotentElem.zero

end Algebra

/-- Categorical epimorphisms in `CommRingCat` coincide with `RingHom.IsEpimorphism`. -/
@[simp]
theorem CommRingCat.epi_ofHom_iff_isEpimorphism {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : Epi (CommRingCat.ofHom f) ↔ f.IsEpimorphism := by
  let _ := f.toAlgebra; exact CommRingCat.epi_iff_epi

namespace RingHom

/-- **Silver–Olivier Six-Way Characterization** (`RingHom` form). -/
theorem isEpimorphism_tfae {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    List.TFAE
      [f.IsEpimorphism,
       ∀ (T : Type u) [CommRing T] (g₁ g₂ : S →+* T), g₁.comp f = g₂.comp f → g₁ = g₂,
       let _ := f.toAlgebra; ∀ b : S, (1 : S) ⊗ₜ[R] b = b ⊗ₜ[R] 1,
       let _ := f.toAlgebra; Function.Bijective (Algebra.TensorProduct.lmul' R (S := S)),
       let _ := f.toAlgebra; RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom = ⊥,
       let _ := f.toAlgebra;
         Subsingleton (S ⊗[R] (S ⧸ LinearMap.range (Algebra.linearMap R S)))] := by
  let _ := f.toAlgebra; exact Algebra.isEpi_tfae R S

/-- Every epimorphism of commutative rings is formally unramified across arbitrary universes. -/
theorem IsEpimorphism.formallyUnramified {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsEpimorphism) : f.FormallyUnramified := by
  let _ := f.toAlgebra; have _ : Algebra.IsEpi R S := hf; exact Algebra.FormallyUnramified.of_isEpi

namespace IsEpimorphism

/-- Every ring epimorphism out of a field is surjective. -/
theorem surjective_of_field {K : Type u} {S : Type v} [Field K] [CommRing S] {f : K →+* S}
    (hf : f.IsEpimorphism) : Function.Surjective f := by
  let _ := f.toAlgebra; have _ : Algebra.IsEpi K S := hf
  have hsub := (Algebra.isEpi_iff_subsingleton_tensor_quotient K S).mp inferInstance
  rcases subsingleton_or_nontrivial S with _ | _
  · exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K S)
      (by rw [LinearMap.ker_eq_bot]; exact f.injective)
    let ψ : S ⊗[K] (S ⧸ LinearMap.range (Algebra.linearMap K S)) →ₗ[K]
        S ⧸ LinearMap.range (Algebra.linearMap K S) :=
      (TensorProduct.lid K _).toLinearMap.comp (LinearMap.rTensor _ φ)
    have hQ : Subsingleton (S ⧸ LinearMap.range (Algebra.linearMap K S)) :=
      subsingleton_of_forall_eq 0 fun q ↦ by
        have hφ1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ (1 : K)
        have h1 : ψ ((1 : S) ⊗ₜ[K] q) = q := by simp [ψ, hφ1]
        rw [← h1, Subsingleton.elim ((1 : S) ⊗ₜ[K] q) 0, map_zero]
    rwa [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at hQ

/-- Every ring epimorphism whose source satisfies `IsField` is surjective. -/
theorem surjective_of_isField {K : Type u} {S : Type v} [CommRing K] [CommRing S]
    (hK : IsField K) {f : K →+* S} (hf : f.IsEpimorphism) : Function.Surjective f := by
  let _ : Field K := hK.toField; exact surjective_of_field hf

/-- Every ring epimorphism induces an injective map on `PrimeSpectrum`. -/
theorem comap_injective {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsEpimorphism) : Function.Injective (PrimeSpectrum.comap f) := by
  let _ := f.toAlgebra; have _ : Algebra.IsEpi R S := hf; intro q₁ q₂ hq
  let p := PrimeSpectrum.comap (algebraMap R S) q₁
  have hsurj : Function.Surjective (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)) :=
    surjective_of_field (isEpimorphism_algebraMap.mpr inferInstance)
  have _ : Subsingleton (PrimeSpectrum (p.asIdeal.Fiber S)) :=
    (PrimeSpectrum.comap_injective_of_surjective _ hsurj).subsingleton
  have hsubP : Subsingleton (PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p}) :=
    (PrimeSpectrum.preimageEquivFiber R S p).subsingleton
  exact congrArg Subtype.val (@Subsingleton.elim _ hsubP ⟨q₁, rfl⟩ ⟨q₂, hq.symm⟩)

/-- For an epimorphism `f : R →+* S` and prime ideals `p = q.comap f`, the induced residue-field
homomorphism `Ideal.ResidueField.map p q f h : p.ResidueField →+* q.ResidueField` is bijective. -/
theorem bijective_residueFieldMap {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsEpimorphism) (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (h : p = q.comap f) : Function.Bijective (Ideal.ResidueField.map p q f h) := by
  have hS : (algebraMap S q.ResidueField).IsEpimorphism :=
    (algebraMap_isLocalization (S ⧸ q)⁰).comp (of_surjective Ideal.Quotient.mk_surjective)
  have hcomp :
      ((Ideal.ResidueField.map p q f h).comp (algebraMap R p.ResidueField)).IsEpimorphism :=
    (show (Ideal.ResidueField.map p q f h).comp (algebraMap R p.ResidueField) =
      (algebraMap S q.ResidueField).comp f by
        ext r; exact Ideal.ResidueField.map_algebraMap p q f h r) ▸ hS.comp hf
  exact ⟨RingHom.injective _, surjective_of_field (of_comp hcomp)⟩

/-- `RingHom.IsEpimorphism` is preserved by arbitrary multiplicative localizations. -/
theorem localizationPreserves : LocalizationPreserves.{u} IsEpimorphism :=
  isStableUnderBaseChange.localizationPreserves

private theorem baseChange_tmul_sub_eq_zero (R R' S : Type u) [CommRing R] [CommRing R']
    [CommRing S] [Algebra R R'] [Algebra R S] [Algebra.IsEpi R' (R' ⊗[R] S)] (b : S) :
    (1 : R') ⊗ₜ[R] ((1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S)) = 0 := by
  let e1 : ((R' ⊗[R] S) ⊗[R'] (R' ⊗[R] S)) ≃ₐ[R] R' ⊗[R] (S ⊗[R] S) :=
    ((Algebra.TensorProduct.cancelBaseChange R R' R' (R' ⊗[R] S) S).restrictScalars R).trans
      (Algebra.TensorProduct.assoc R R R R' S S)
  have hb := (Algebra.isEpi_iff_forall_one_tmul_eq R' (R' ⊗[R] S)).mp inferInstance (1 ⊗ₜ[R] b)
  have he1 : e1 ((1 : R' ⊗[R] S) ⊗ₜ[R'] ((1 : R') ⊗ₜ[R] b) -
      ((1 : R') ⊗ₜ[R] b) ⊗ₜ[R'] (1 : R' ⊗[R] S)) =
      (1 : R') ⊗ₜ[R] ((1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S)) := by
    simp [e1, TensorProduct.tmul_sub, Algebra.TensorProduct.one_def]
  rw [← he1, sub_eq_zero.mpr hb, map_zero]

/-- `RingHom.IsEpimorphism` satisfies faithfully flat descent (`CodescendsAlong`). -/
theorem codescendsAlong_faithfullyFlat : CodescendsAlong.{u} IsEpimorphism FaithfullyFlat := by
  refine CodescendsAlong.mk _ respectsIso fun {R R' S} _ _ _ _ _ hff hepi ↦ ?_
  rw [faithfullyFlat_algebraMap_iff] at hff; rw [isEpimorphism_algebraMap] at hepi ⊢
  refine (Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr fun b ↦ sub_eq_zero.mp ?_
  rw [← Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := R) (M := S ⊗[R] S) (A := R')]
  exact baseChange_tmul_sub_eq_zero R R' S b

/-- `RingHom.IsEpimorphism` is local on the algebraic source (`OfLocalizationSpan`). -/
theorem ofLocalizationSpan : OfLocalizationSpan.{u} IsEpimorphism := by
  refine OfLocalizationSpan.mk _ respectsIso fun {R S} _ _ _ s hs hf ↦ ?_
  rw [isEpimorphism_algebraMap]; refine (Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr fun b ↦ ?_
  set x : S ⊗[R] S := (1 : S) ⊗ₜ[R] b - b ⊗ₜ[R] (1 : S)
  suffices hx : x ∈ (⊥ : Submodule R (S ⊗[R] S)) from sub_eq_zero.mp hx
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Submodule R (S ⊗[R] S)) s hs; intro r
  have _ : Algebra.IsEpi (Localization.Away (r : R)) (Localization.Away (r : R) ⊗[R] S) :=
    isEpimorphism_algebraMap.mp (hf r r.2)
  have h1 : TensorProduct.mk R (Localization.Away (r : R)) (S ⊗[R] S) 1 x =
      TensorProduct.mk R (Localization.Away (r : R)) (S ⊗[R] S) 1 0 := by
    simpa using baseChange_tmul_sub_eq_zero R (Localization.Away (r : R)) S b
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers (r : R))
    (TensorProduct.mk R (Localization.Away (r : R)) (S ⊗[R] S) 1)).mp h1
  rw [smul_zero, Submonoid.smul_def] at hn; exact ⟨n, hn⟩

end IsEpimorphism

/-- A homomorphism of commutative rings is both faithfully flat and an epimorphism iff bijective. -/
theorem faithfullyFlat_and_isEpimorphism_iff_bijective {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] {f : R →+* S} : (f.FaithfullyFlat ∧ f.IsEpimorphism) ↔ Function.Bijective f := by
  refine ⟨fun ⟨hff, hepi⟩ ↦ ?_, fun hbij ↦ ⟨.of_bijective hbij, .of_bijective hbij⟩⟩
  let _ := f.toAlgebra; have _ : Module.FaithfullyFlat R S := hff
  have _ : Algebra.IsEpi R S := hepi
  have hQ : Subsingleton (S ⧸ LinearMap.range (Algebra.linearMap R S)) :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R S).mp
      ((Algebra.isEpi_iff_subsingleton_tensor_quotient R S).mp inferInstance)
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at hQ
  exact ⟨hff.injective, hQ⟩

/-- A faithfully flat ring homomorphism is an epimorphism if and only if it is bijective. -/
theorem FaithfullyFlat.isEpimorphism_iff_bijective {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : f.FaithfullyFlat) : f.IsEpimorphism ↔ Function.Bijective f :=
  ⟨fun hepi ↦ faithfullyFlat_and_isEpimorphism_iff_bijective.mp ⟨hf, hepi⟩, .of_bijective⟩

/-- The diagonal inclusion `algebraMap ℚ (ℚ × ℚ)` is not an epimorphism of commutative rings. -/
theorem not_isEpimorphism_rat_prod : ¬ (algebraMap ℚ (ℚ × ℚ)).IsEpimorphism := fun h ↦
  one_ne_zero (RingHom.congr_fun (h.ext (h₁ := RingHom.fst ℚ ℚ) (h₂ := RingHom.snd ℚ ℚ)
    (by ext; rfl)) (1, 0))

/-- Localizing `ℚ × ℚ` away from `(1, 0)` makes `ℚ →+* ℚ × ℚ` an epimorphism. -/
theorem isEpimorphism_away_fst_rat_prod :
    ((algebraMap (ℚ × ℚ) (Localization.Away ((1, 0) : ℚ × ℚ))).comp
      (algebraMap ℚ (ℚ × ℚ))).IsEpimorphism := by
  let _ : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
  let e : ℚ ≃ₐ[ℚ × ℚ] Localization.Away ((1, 0) : ℚ × ℚ) :=
    IsLocalization.algEquiv (Submonoid.powers ((1, 0) : ℚ × ℚ)) ℚ _
  have heq : (algebraMap (ℚ × ℚ) (Localization.Away ((1, 0) : ℚ × ℚ))).comp
      (algebraMap ℚ (ℚ × ℚ)) = e.toRingEquiv.toRingHom := by
    ext q; exact (AlgEquiv.commutes e (q, q)).symm
  exact heq ▸ .of_bijective e.bijective

/-- Localizing `ℚ × ℚ` away from `(0, 1)` makes `ℚ →+* ℚ × ℚ` an epimorphism. -/
theorem isEpimorphism_away_snd_rat_prod :
    ((algebraMap (ℚ × ℚ) (Localization.Away ((0, 1) : ℚ × ℚ))).comp
      (algebraMap ℚ (ℚ × ℚ))).IsEpimorphism := by
  let _ : Algebra (ℚ × ℚ) ℚ := (RingHom.snd ℚ ℚ).toAlgebra
  let e : ℚ ≃ₐ[ℚ × ℚ] Localization.Away ((0, 1) : ℚ × ℚ) :=
    IsLocalization.algEquiv (Submonoid.powers ((0, 1) : ℚ × ℚ)) ℚ _
  have heq : (algebraMap (ℚ × ℚ) (Localization.Away ((0, 1) : ℚ × ℚ))).comp
      (algebraMap ℚ (ℚ × ℚ)) = e.toRingEquiv.toRingHom := by
    ext q; exact (AlgEquiv.commutes e (q, q)).symm
  exact heq ▸ .of_bijective e.bijective

/-- `RingHom.IsEpimorphism` is not local on the algebraic target (`¬ OfLocalizationSpanTarget`). -/
theorem IsEpimorphism.not_ofLocalizationSpanTarget :
    ¬ OfLocalizationSpanTarget.{0} RingHom.IsEpimorphism := by
  intro htarget
  refine not_isEpimorphism_rat_prod (htarget (algebraMap ℚ (ℚ × ℚ)) {(1, 0), (0, 1)} ?_ ?_)
  · rw [Ideal.eq_top_iff_one, show (1 : ℚ × ℚ) = (1, 0) + (0, 1) by ext <;> simp]
    exact add_mem (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro r; rcases r.2 with h1 | h2
    · change ((algebraMap (ℚ × ℚ) (Localization.Away (r : ℚ × ℚ))).comp _).IsEpimorphism
      rw [h1]; exact isEpimorphism_away_fst_rat_prod
    · change ((algebraMap (ℚ × ℚ) (Localization.Away (r : ℚ × ℚ))).comp _).IsEpimorphism
      rw [Set.mem_singleton_iff.mp h2]; exact isEpimorphism_away_snd_rat_prod

/-- `algebraMap ℤ ℚ` is an epimorphism of commutative rings. -/
theorem isEpimorphism_algebraMap_int_rat : (algebraMap ℤ ℚ).IsEpimorphism :=
  isEpimorphism_algebraMap.mpr inferInstance

/-- `algebraMap ℤ ℚ` is a flat ring homomorphism. -/
theorem flat_algebraMap_int_rat : (algebraMap ℤ ℚ).Flat :=
  flat_algebraMap_iff.mpr (IsLocalization.flat ℚ ℤ⁰)

/-- `algebraMap ℤ ℚ` is injective. -/
theorem injective_algebraMap_int_rat : Function.Injective (algebraMap ℤ ℚ) :=
  FaithfulSMul.algebraMap_injective ℤ ℚ

/-- `algebraMap ℤ ℚ` is not surjective (`1 / 2 ∉ range (algebraMap ℤ ℚ)`). -/
theorem not_surjective_algebraMap_int_rat : ¬ Function.Surjective (algebraMap ℤ ℚ) := by
  rintro hsurj; obtain ⟨n, hn⟩ := hsurj (1 / 2 : ℚ)
  have h2 : (n : ℚ) * 2 = 1 := by change algebraMap ℤ ℚ n * 2 = 1; rw [hn]; norm_num
  have : n * 2 = 1 := by exact_mod_cast h2
  omega

/-- `algebraMap ℤ ℚ` is not integral (`1 / 2` is not integral over `ℤ`). -/
theorem not_isIntegral_algebraMap_int_rat : ¬ (algebraMap ℤ ℚ).IsIntegral := by
  rintro hint; obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint (1 / 2 : ℚ))
  have h2 : (n : ℚ) * 2 = 1 := by change algebraMap ℤ ℚ n * 2 = 1; rw [hn]; norm_num
  have : n * 2 = 1 := by exact_mod_cast h2
  omega

private theorem isEpi_prod_of_isUnit_of_eq_zero {R S₁ S₂ : Type*} [CommSemiring R]
    [CommSemiring S₁] [CommSemiring S₂] [Algebra R S₁] [Algebra R S₂] [Algebra.IsEpi R S₁]
    [Algebra.IsEpi R S₂] (r : R) (h1 : IsUnit (algebraMap R S₁ r)) (h2 : algebraMap R S₂ r = 0) :
    Algebra.IsEpi R (S₁ × S₂) := by
  refine (Algebra.isEpi_iff_forall_one_tmul_eq R (S₁ × S₂)).mpr fun ⟨a, b⟩ ↦ ?_
  let f₁ := _root_.TensorProduct.map (LinearMap.inl R S₁ S₂) (LinearMap.inl R S₁ S₂)
  let f₂ := _root_.TensorProduct.map (LinearMap.inr R S₁ S₂) (LinearMap.inr R S₁ S₂)
  have ha : ((1 : S₁), (0 : S₂)) ⊗ₜ[R] (a, (0 : S₂)) = (a, (0 : S₂)) ⊗ₜ[R] (1, 0) := by
    simpa [f₁] using congrArg f₁ ((Algebra.isEpi_iff_forall_one_tmul_eq R S₁).mp inferInstance a)
  have hb : ((0 : S₁), (1 : S₂)) ⊗ₜ[R] ((0 : S₁), b) = (0, b) ⊗ₜ[R] (0, 1) := by
    simpa [f₂] using congrArg f₂ ((Algebra.isEpi_iff_forall_one_tmul_eq R S₂).mp inferInstance b)
  obtain ⟨u, hu⟩ := h1
  have hx (x : S₁) : ((x, (0 : S₂)) : S₁ × S₂) = r • (x * ↑u⁻¹, (0 : S₂)) := by
    ext <;> simp [Algebra.smul_def, ← hu, mul_left_comm]
  have hy (y : S₂) : r • ((0 : S₁), y) = 0 := by ext <;> simp [Algebra.smul_def, h2]
  have hc1 (x : S₁) (y : S₂) : ((x, (0 : S₂)) : S₁ × S₂) ⊗ₜ[R] ((0 : S₁), y) = 0 := by
    rw [hx x, _root_.TensorProduct.smul_tmul, hy y, TensorProduct.tmul_zero]
  have hc2 (x : S₁) (y : S₂) : ((0 : S₁), y) ⊗ₜ[R] ((x, (0 : S₂)) : S₁ × S₂) = 0 := by
    rw [hx x, ← _root_.TensorProduct.smul_tmul, hy y, _root_.TensorProduct.zero_tmul]
  rw [show (1 : S₁ × S₂) = (1, 0) + (0, 1) by ext <;> simp,
    show ((a, b) : S₁ × S₂) = (a, 0) + (0, b) by ext <;> simp]
  simp only [_root_.TensorProduct.add_tmul, TensorProduct.tmul_add, ha, hb, hc1, hc2,
    add_zero, zero_add]

/-- `algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)` is a ring epimorphism. -/
theorem isEpimorphism_int_prod_away_two_zmod_two :
    (algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)).IsEpimorphism := by
  have _ : Algebra.IsEpi ℤ (ZMod 2) :=
    Algebra.isEpi_of_surjective_algebraMap ℤ (ZMod 2) ZMod.intCast_surjective
  exact isEpimorphism_algebraMap.mpr (isEpi_prod_of_isUnit_of_eq_zero (2 : ℤ)
    (IsLocalization.map_units (Localization.Away (2 : ℤ)) ⟨2, Submonoid.mem_powers 2⟩)
    (by change (2 : ZMod 2) = 0; decide))

/-- `algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)` induces a bijection on `PrimeSpectrum`. -/
theorem bijective_comap_int_prod_away_two_zmod_two :
    Function.Bijective
      (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2))) := by
  refine ⟨isEpimorphism_int_prod_away_two_zmod_two.comap_injective, fun p ↦ ?_⟩
  by_cases h2 : (2 : ℤ) ∈ p.asIdeal
  · have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
    have hp_eq : Ideal.span {(2 : ℤ)} = p.asIdeal :=
      hmax.eq_of_le p.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem p.asIdeal).mpr h2)
    refine ⟨PrimeSpectrum.comap (RingHom.snd _ _) ⊥, PrimeSpectrum.ext ?_⟩
    rw [← hp_eq]; change Ideal.comap (Int.castRingHom (ZMod 2)) ⊥ = Ideal.span {(2 : ℤ)}
    ext x; simp [Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · have hdisj : Disjoint (Submonoid.powers (2 : ℤ) : Set ℤ) p.asIdeal := by
      rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact h2 (p.isPrime.mem_of_pow_mem k hk)
    let q₀ : Ideal (Localization.Away (2 : ℤ)) := Ideal.map (algebraMap ℤ _) p.asIdeal
    have hq₀ : q₀.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers (2 : ℤ)) _ p.asIdeal p.isPrime hdisj
    exact ⟨PrimeSpectrum.comap (RingHom.fst _ _) ⟨q₀, hq₀⟩, PrimeSpectrum.ext <|
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (2 : ℤ)) _ p.isPrime hdisj⟩

/-- `algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)` is not surjective. -/
theorem not_surjective_int_prod_away_two_zmod_two :
    ¬ Function.Surjective (algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)) := by
  rintro hsurj; obtain ⟨n, hn⟩ := hsurj (0, 1)
  have h1 : algebraMap ℤ (Localization.Away (2 : ℤ)) n =
      algebraMap ℤ (Localization.Away (2 : ℤ)) 0 := by simpa using congrArg Prod.fst hn
  have hle : Submonoid.powers (2 : ℤ) ≤ ℤ⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (by decide))
  have hn0 : n = 0 := IsLocalization.injective _ hle h1
  subst hn0; exact absurd (congrArg Prod.snd hn) (by decide)

/-- `algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)` is not flat. -/
theorem not_flat_int_prod_away_two_zmod_two :
    ¬ (algebraMap ℤ (Localization.Away (2 : ℤ) × ZMod 2)).Flat := fun hflat ↦
  not_surjective_int_prod_away_two_zmod_two
    ((FaithfullyFlat.isEpimorphism_iff_bijective (FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨hflat, bijective_comap_int_prod_away_two_zmod_two.surjective⟩)).mp
        isEpimorphism_int_prod_away_two_zmod_two).surjective

end RingHom

noncomputable section FerrandLazard

/-- Defining ideal `⟨X_i^2, X_n - X_{3n+1} X_{3n+2} X_{3n+3}⟩` of `FerrandLazardTarget k`. -/
def ferrandLazardIdeal (k : Type u) [CommRing k] : Ideal (MvPolynomial ℕ k) :=
  Ideal.span ({p | ∃ i : ℕ, p = MvPolynomial.X i ^ 2} ∪
    {p | ∃ n : ℕ, p = MvPolynomial.X n -
      MvPolynomial.X (3 * n + 1) * MvPolynomial.X (3 * n + 2) * MvPolynomial.X (3 * n + 3)})

theorem ferrandLazardIdeal_def (k : Type u) [CommRing k] :
    ferrandLazardIdeal k = Ideal.span ({p | ∃ i : ℕ, p = MvPolynomial.X i ^ 2} ∪
      {p | ∃ n : ℕ, p = MvPolynomial.X n -
        MvPolynomial.X (3 * n + 1) * MvPolynomial.X (3 * n + 2) * MvPolynomial.X (3 * n + 3)}) :=
  rfl

/-- Target `k`-algebra `MvPolynomial ℕ k ⧸ ferrandLazardIdeal k` of the Ferrand–Lazard witness. -/
abbrev FerrandLazardTarget (k : Type u) [CommRing k] : Type u :=
  MvPolynomial ℕ k ⧸ ferrandLazardIdeal k

/-- Residue class `x̄_i ∈ FerrandLazardTarget k` of the `i`-th indeterminate `X_i`. -/
def ferrandLazardX {k : Type u} [CommRing k] (i : ℕ) : FerrandLazardTarget k :=
  Ideal.Quotient.mk (ferrandLazardIdeal k) (MvPolynomial.X i)

theorem ferrandLazardX_def {k : Type u} [CommRing k] (i : ℕ) :
    ferrandLazardX (k := k) i = Ideal.Quotient.mk (ferrandLazardIdeal k) (MvPolynomial.X i) := rfl

@[simp, grind =]
theorem ferrandLazardX_sq {k : Type u} [CommRing k] (i : ℕ) :
    ferrandLazardX (k := k) i ^ 2 = 0 := by
  rw [ferrandLazardX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)

/-- Ternary factorization `x̄_n = x̄_{3n+1} x̄_{3n+2} x̄_{3n+3}` in `FerrandLazardTarget k`. -/
theorem ferrandLazardX_eq_mul {k : Type u} [CommRing k] (n : ℕ) :
    ferrandLazardX (k := k) n =
      ferrandLazardX (3 * n + 1) * ferrandLazardX (3 * n + 2) * ferrandLazardX (3 * n + 3) := by
  rw [← sub_eq_zero, ferrandLazardX, ferrandLazardX, ferrandLazardX, ferrandLazardX,
    ← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨n, rfl⟩)

/-- First generator family `a_n := x̄_{3n+1} x̄_{3n+2}` of `ferrandLazardSource k`. -/
def ferrandLazardA {k : Type u} [CommRing k] (n : ℕ) : FerrandLazardTarget k :=
  ferrandLazardX (3 * n + 1) * ferrandLazardX (3 * n + 2)

theorem ferrandLazardA_def {k : Type u} [CommRing k] (n : ℕ) :
    ferrandLazardA (k := k) n = ferrandLazardX (3 * n + 1) * ferrandLazardX (3 * n + 2) := rfl

/-- Second generator family `b_n := x̄_{3n+2}` of `ferrandLazardSource k`. -/
def ferrandLazardB {k : Type u} [CommRing k] (n : ℕ) : FerrandLazardTarget k :=
  ferrandLazardX (3 * n + 2)

theorem ferrandLazardB_def {k : Type u} [CommRing k] (n : ℕ) :
    ferrandLazardB (k := k) n = ferrandLazardX (3 * n + 2) := rfl

/-- Third generator family `c_n := x̄_{3n+2} x̄_{3n+3}` of `ferrandLazardSource k`. -/
def ferrandLazardC {k : Type u} [CommRing k] (n : ℕ) : FerrandLazardTarget k :=
  ferrandLazardX (3 * n + 2) * ferrandLazardX (3 * n + 3)

theorem ferrandLazardC_def {k : Type u} [CommRing k] (n : ℕ) :
    ferrandLazardC (k := k) n = ferrandLazardX (3 * n + 2) * ferrandLazardX (3 * n + 3) := rfl

/-- The `k`-subalgebra of `FerrandLazardTarget k` generated by `{a_n, b_n, c_n | n ∈ ℕ}`. -/
def ferrandLazardSource (k : Type u) [CommRing k] : Subalgebra k (FerrandLazardTarget k) :=
  Algebra.adjoin k (Set.range (ferrandLazardA (k := k)) ∪
    Set.range (ferrandLazardB (k := k)) ∪ Set.range (ferrandLazardC (k := k)))

theorem ferrandLazardSource_def (k : Type u) [CommRing k] :
    ferrandLazardSource k = Algebra.adjoin k (Set.range (ferrandLazardA (k := k)) ∪
      Set.range (ferrandLazardB (k := k)) ∪ Set.range (ferrandLazardC (k := k))) := rfl

/-- The Ferrand–Lazard subalgebra inclusion `ferrandLazardSource k →+* FerrandLazardTarget k`. -/
def ferrandLazardHom (k : Type u) [CommRing k] :
    ferrandLazardSource k →+* FerrandLazardTarget k := (ferrandLazardSource k).val.toRingHom

theorem ferrandLazardHom_def (k : Type u) [CommRing k] :
    ferrandLazardHom k = (ferrandLazardSource k).val.toRingHom := rfl

@[simp, grind =]
theorem ferrandLazardHom_apply {k : Type u} [CommRing k] (x : ferrandLazardSource k) :
    ferrandLazardHom k x = x.1 := rfl

/-- The Ferrand–Lazard homomorphism is injective. -/
theorem ferrandLazardHom_injective (k : Type u) [CommRing k] :
    Function.Injective (ferrandLazardHom k) := Subtype.val_injective

/-- The Ferrand–Lazard homomorphism is integral. -/
theorem ferrandLazardHom_isIntegral (k : Type u) [CommRing k] :
    (ferrandLazardHom k).IsIntegral := by
  let _ : Algebra (ferrandLazardSource k) (FerrandLazardTarget k) := (ferrandLazardHom k).toAlgebra
  have hX (i : ℕ) : IsIntegral (ferrandLazardSource k) (ferrandLazardX (k := k) i) :=
    ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, by simp⟩
  intro y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a =>
    change IsIntegral _ (ferrandLazardHom k (algebraMap k (ferrandLazardSource k) a))
    exact RingHom.isIntegralElem_map (ferrandLazardHom k)
  | add _ _ hf hg => rw [map_add]; exact hf.add _ hg
  | mul_X _ i hf => rw [map_mul]; exact hf.mul _ (hX i)

/-- The Ferrand–Lazard homomorphism is an epimorphism via Lazard's three-step tensor zigzag. -/
theorem ferrandLazardHom_isEpimorphism (k : Type u) [CommRing k] :
    (ferrandLazardHom k).IsEpimorphism := by
  let A := ferrandLazardSource k; let S := FerrandLazardTarget k
  let _ : Algebra A S := (ferrandLazardHom k).toAlgebra
  refine (Algebra.isEpi_iff_forall_one_tmul_eq A S).mpr ?_
  have hX (n : ℕ) : (1 : S) ⊗ₜ[A] ferrandLazardX n = ferrandLazardX n ⊗ₜ[A] (1 : S) := by
    let r₁ : A := ⟨ferrandLazardA n, Algebra.subset_adjoin (Or.inl (Or.inl ⟨n, rfl⟩))⟩
    let r₂ : A := ⟨ferrandLazardB n, Algebra.subset_adjoin (Or.inl (Or.inr ⟨n, rfl⟩))⟩
    let r₃ : A := ⟨ferrandLazardC n, Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩)⟩
    have hr₁ : (r₁ : S) * ferrandLazardX (3 * n + 3) = ferrandLazardX n :=
      (ferrandLazardX_eq_mul n).symm
    have hr₁₂ : (r₁ : S) * 1 = (r₂ : S) * ferrandLazardX (3 * n + 1) := by
      change ferrandLazardA n * 1 = ferrandLazardB n * ferrandLazardX (3 * n + 1)
      dsimp [ferrandLazardA, ferrandLazardB]; ring
    have hr₂₃ : (r₂ : S) * ferrandLazardX (3 * n + 3) = (r₃ : S) * 1 := by
      change ferrandLazardB n * ferrandLazardX (3 * n + 3) = ferrandLazardC n * 1
      dsimp [ferrandLazardB, ferrandLazardC]; ring
    have hr₃ : (r₃ : S) * ferrandLazardX (3 * n + 1) = ferrandLazardX n := by
      rw [ferrandLazardX_eq_mul n]; change ferrandLazardC n * ferrandLazardX (3 * n + 1) = _
      dsimp [ferrandLazardC]; ring
    calc (1 : S) ⊗ₜ[A] ferrandLazardX n
        = (1 : S) ⊗ₜ[A] (r₁ • ferrandLazardX (3 * n + 3)) := by rw [← hr₁]; rfl
      _ = (r₁ • (1 : S)) ⊗ₜ[A] ferrandLazardX (3 * n + 3) :=
          (_root_.TensorProduct.smul_tmul (R := A) _ _ _).symm
      _ = (r₂ • ferrandLazardX (3 * n + 1)) ⊗ₜ[A] ferrandLazardX (3 * n + 3) :=
          congrArg (· ⊗ₜ[A] ferrandLazardX (3 * n + 3)) hr₁₂
      _ = ferrandLazardX (3 * n + 1) ⊗ₜ[A] (r₂ • ferrandLazardX (3 * n + 3)) :=
          _root_.TensorProduct.smul_tmul (R := A) _ _ _
      _ = ferrandLazardX (3 * n + 1) ⊗ₜ[A] (r₃ • (1 : S)) :=
          congrArg (ferrandLazardX (3 * n + 1) ⊗ₜ[A] ·) hr₂₃
      _ = (r₃ • ferrandLazardX (3 * n + 1)) ⊗ₜ[A] (1 : S) :=
          (_root_.TensorProduct.smul_tmul (R := A) _ _ _).symm
      _ = ferrandLazardX n ⊗ₜ[A] (1 : S) := congrArg (· ⊗ₜ[A] (1 : S)) hr₃
  intro y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a =>
    let rA : A := algebraMap k A a
    have hC : Ideal.Quotient.mk (ferrandLazardIdeal k) (MvPolynomial.C a) = rA • (1 : S) := by
      change algebraMap k S a = (rA : S) * 1; rw [mul_one]; rfl
    rw [hC]; exact (_root_.TensorProduct.smul_tmul (R := A) rA (1 : S) (1 : S)).symm
  | add _ _ hf hg => simp [TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, hf, hg]
  | mul_X f i hf =>
    rw [map_mul]; change (1 : S) ⊗ₜ[A] (Ideal.Quotient.mk _ f * ferrandLazardX i) =
      (Ideal.Quotient.mk _ f * ferrandLazardX i) ⊗ₜ[A] (1 : S)
    calc (1 : S) ⊗ₜ[A] (Ideal.Quotient.mk _ f * ferrandLazardX i)
        = ((1 : S) ⊗ₜ[A] Ideal.Quotient.mk _ f) * ((1 : S) ⊗ₜ[A] ferrandLazardX i) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = (Ideal.Quotient.mk _ f ⊗ₜ[A] (1 : S)) * (ferrandLazardX i ⊗ₜ[A] (1 : S)) :=
            congrArg₂ (· * ·) hf (hX i)
      _ = (Ideal.Quotient.mk _ f * ferrandLazardX i) ⊗ₜ[A] (1 : S) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private def flAnc (s : ℕ → Fin 3) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 3 * flAnc s d + (s d).val + 1

private lemma flAnc_inj_depth (s : ℕ → Fin 3) {d₁ d₂ : ℕ} (h : flAnc s d₁ = flAnc s d₂) :
    d₁ = d₂ := by
  induction d₁ generalizing d₂ with
  | zero => cases d₂ <;> simp_all [flAnc]
  | succ d₁ ih =>
    cases d₂ with
    | zero => simp [flAnc] at h
    | succ d₂ =>
      simp only [flAnc] at h; have := (s d₁).isLt; have := (s d₂).isLt
      exact congrArg Nat.succ (ih (by omega))

private lemma exists_stream_for_node : ∀ i : ℕ, ∃ (s : ℕ → Fin 3) (d : ℕ), flAnc s d = i
  | 0 => ⟨fun _ ↦ 0, 0, rfl⟩
  | m + 1 => by
    have h_lt : m / 3 < m + 1 := Nat.div_lt_of_lt_mul (by omega)
    obtain ⟨s₀, d, hd⟩ := exists_stream_for_node (m / 3)
    let s : ℕ → Fin 3 := fun t ↦ if t = d then ⟨m % 3, Nat.mod_lt m (by omega)⟩ else s₀ t
    have hagree : ∀ t ≤ d, flAnc s t = flAnc s₀ t := fun t ht ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        have hne : t ≠ d := by omega
        simp [flAnc, ih (by omega), s, hne]
    exact ⟨s, d + 1, by simp only [flAnc, hagree d le_rfl, hd, s, ↓reduceIte]; omega⟩

private def flCover (e : ℕ →₀ ℕ) (s : ℕ → Fin 3) : ℕ :=
  e.sum fun i m ↦ @ite _ (∃ d, flAnc s d = i) (Classical.propDecidable _) m 0

private lemma flCover_add (e₁ e₂ : ℕ →₀ ℕ) (s : ℕ → Fin 3) :
    flCover (e₁ + e₂) s = flCover e₁ s + flCover e₂ s :=
  Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> rfl)

private lemma flCover_single (i m : ℕ) (s : ℕ → Fin 3) :
    flCover (Finsupp.single i m) s =
      @ite _ (∃ d, flAnc s d = i) (Classical.propDecidable _) m 0 :=
  Finsupp.sum_single_index (by split_ifs <;> rfl)

private lemma flCover_split (n : ℕ) (s : ℕ → Fin 3) :
    flCover (Finsupp.single n 1) s =
      flCover (Finsupp.single (3 * n + 1) 1 + Finsupp.single (3 * n + 2) 1 +
        Finsupp.single (3 * n + 3) 1) s := by
  have child_iff (c : Fin 3) :
      (∃ d, flAnc s d = 3 * n + c.val + 1) ↔ ∃ d, flAnc s d = n ∧ s d = c :=
    ⟨by rintro ⟨_ | d, hd⟩; · simp [flAnc] at hd
        · simp only [flAnc] at hd; have := (s d).isLt; have := c.isLt
          exact ⟨d, by omega, Fin.ext (by omega)⟩,
     fun ⟨d, hd, hc⟩ ↦ ⟨d + 1, by simp [flAnc, hd, hc]⟩⟩
  rw [flCover_add, flCover_add, flCover_single, flCover_single, flCover_single, flCover_single,
    show 3 * n + 1 = 3 * n + (0 : Fin 3).val + 1 from rfl,
    show 3 * n + 2 = 3 * n + (1 : Fin 3).val + 1 from rfl,
    show 3 * n + 3 = 3 * n + (2 : Fin 3).val + 1 from rfl,
    child_iff 0, child_iff 1, child_iff 2]
  by_cases hn : ∃ d, flAnc s d = n
  · rcases hn with ⟨d, rfl⟩; have hex : ∃ d', flAnc s d' = flAnc s d := ⟨d, rfl⟩
    have uniq (c : Fin 3) : (∃ d', flAnc s d' = flAnc s d ∧ s d' = c) ↔ s d = c :=
      ⟨fun ⟨d', hd', hc⟩ ↦ flAnc_inj_depth s hd' ▸ hc, fun hc ↦ ⟨d, rfl, hc⟩⟩
    simp only [hex, ↓reduceIte, uniq]; generalize s d = c; fin_cases c <;> decide
  · have hno (c : Fin 3) : ¬ ∃ d, flAnc s d = n ∧ s d = c := fun ⟨d, hd, _⟩ ↦ hn ⟨d, hd⟩
    simp [hn, hno]

private def flIsExactCover (e : ℕ →₀ ℕ) : Prop := ∀ s : ℕ → Fin 3, flCover e s = 1

private def flAvoid (e : ℕ →₀ ℕ) : ℕ → ℕ × Fin 3
  | 0 => (0, if e 1 = 0 then 0 else 2)
  | d + 1 =>
    let p := flAvoid e d; let a := 3 * p.1 + p.2.val + 1
    (a, if e (3 * a + 1) = 0 then 0 else 2)

private lemma not_flIsExactCover_of_good (e : ℕ →₀ ℕ) (he0 : e 0 = 0)
    (he_le : ∀ a : ℕ, e (3 * a + 1) + e (3 * a + 3) ≤ e (3 * a + 2)) :
    ¬ flIsExactCover e := fun hexact ↦ by
  have hle1 (i : ℕ) : e i ≤ 1 := by
    by_contra! hi; obtain ⟨s, d, hd⟩ := exists_stream_for_node i
    have hs := hexact s; have hex : ∃ d', flAnc s d' = i := ⟨d, hd⟩
    have hmem : i ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
    have hge : e i ≤ flCover e s := by
      unfold flCover Finsupp.sum
      refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ @ite _ (∃ d, flAnc s d = j)
        (Classical.propDecidable _) (e j) 0) (fun _ _ ↦ Nat.zero_le _) hmem)
      simp [hex]
    omega
  let s : ℕ → Fin 3 := fun d ↦ (flAvoid e d).2
  have hanc : ∀ d, flAnc s d = (flAvoid e d).1 := fun d ↦ by
    induction d with | zero => rfl | succ d ih => simp [flAnc, flAvoid, ih, s]
  have he_anc : ∀ d, e (flAnc s d) = 0 := fun d ↦ by
    induction d with
    | zero => exact he0
    | succ d _ =>
      have ha := he_le (flAnc s d); have hb := hle1 (3 * flAnc s d + 2)
      simp only [flAnc, show s d = if e (3 * flAnc s d + 1) = 0 then (0 : Fin 3) else 2 by
        rw [hanc]; cases d <;> rfl]
      split_ifs with h1; · exact h1
      · change e (3 * flAnc s d + 3) = 0; omega
  have h0 : flCover e s = 0 := Finset.sum_eq_zero fun i hi ↦ by
    dsimp only; split_ifs with hm
    · obtain ⟨d, rfl⟩ := hm; exact absurd (he_anc d) (Finsupp.mem_support_iff.mp hi)
    · rfl
  have h1 := hexact s; omega

private def flSigmaPre (k : Type u) [CommRing k] : MvPolynomial ℕ k →ₗ[k] k :=
  (Finsupp.lsum k fun (e : ℕ →₀ ℕ) ↦
    @ite _ (flIsExactCover e) (Classical.propDecidable _) (LinearMap.id (R := k) (M := k)) 0) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

private lemma flSigmaPre_monomial (k : Type u) [CommRing k] (e : ℕ →₀ ℕ) (c : k) :
    flSigmaPre k (MvPolynomial.monomial e c) =
      @ite k (flIsExactCover e) (Classical.propDecidable _) c 0 := by
  change ((Finsupp.lsum k fun (e' : ℕ →₀ ℕ) ↦
    @ite _ (flIsExactCover e') (Classical.propDecidable _) (LinearMap.id (R := k) (M := k)) 0)
      ((AddMonoidAlgebra.coeffLinearEquiv k) (MvPolynomial.monomial e c))) = _
  simp only [MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
  by_cases hp : flIsExactCover e <;> simp [hp]

private lemma flSigmaPre_vanishes_ideal (k : Type u) [CommRing k] :
    (ferrandLazardIdeal k).restrictScalars k ≤ LinearMap.ker (flSigmaPre k) := by
  have hmul : ∀ p ∈ ferrandLazardIdeal k, ∀ q : MvPolynomial ℕ k, flSigmaPre k (q * p) = 0 :=
    fun p hp ↦ Submodule.span_induction (fun _ hgen q ↦ MvPolynomial.induction_on' q
      (fun e c ↦ by
        rcases hgen with ⟨i, rfl⟩ | ⟨n, rfl⟩
        · have hnot : ¬ flIsExactCover (e + Finsupp.single i 2) := fun h ↦ by
            obtain ⟨s, d, hd⟩ := exists_stream_for_node i
            have hs := h s; have hex : ∃ d', flAnc s d' = i := ⟨d, hd⟩
            rw [flCover_add, flCover_single] at hs; simp only [hex, ↓reduceIte] at hs; omega
          have hX2 : MvPolynomial.monomial e c * (MvPolynomial.X i : MvPolynomial ℕ k) ^ 2 =
              MvPolynomial.monomial (e + Finsupp.single i 2) c := by
            rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
              ← Finsupp.single_add, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hX2, flSigmaPre_monomial]; simp [hnot]
        · rw [mul_sub, map_sub]
          have h1 : MvPolynomial.monomial e c * MvPolynomial.X n =
              MvPolynomial.monomial (e + Finsupp.single n 1) c := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          have h2 : MvPolynomial.monomial e c * (MvPolynomial.X (3 * n + 1) *
                MvPolynomial.X (3 * n + 2) * MvPolynomial.X (3 * n + 3)) =
              MvPolynomial.monomial (e + (Finsupp.single (3 * n + 1) 1 +
                Finsupp.single (3 * n + 2) 1 + Finsupp.single (3 * n + 3) 1)) c := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
              one_mul, mul_one]
          have hsplit : flIsExactCover (e + Finsupp.single n 1) ↔
              flIsExactCover (e + (Finsupp.single (3 * n + 1) 1 + Finsupp.single (3 * n + 2) 1 +
                Finsupp.single (3 * n + 3) 1)) := by
            simp only [flIsExactCover, flCover_add, flCover_split n]
          rw [h1, h2, flSigmaPre_monomial, flSigmaPre_monomial]
          by_cases hc : flIsExactCover (e + Finsupp.single n 1)
          · simp [hc, hsplit.mp hc]
          · simp [hc, mt hsplit.mpr hc])
      (fun _ _ hf hg ↦ by rw [add_mul, map_add, hf, hg, add_zero]))
      (fun _ ↦ by simp) (fun _ _ _ _ hx hy q ↦ by rw [mul_add, map_add, hx, hy, add_zero])
      (fun a _ _ hx q ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hx (q * a)) hp
  exact fun p hp ↦ LinearMap.mem_ker.mpr (by simpa using hmul p hp 1)

private def flGoodExp : AddSubmonoid (ℕ →₀ ℕ) where
  carrier := {e | e 0 = 0 ∧ ∀ a : ℕ, e (3 * a + 1) + e (3 * a + 3) ≤ e (3 * a + 2)}
  zero_mem' := ⟨rfl, fun _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨by simp [h₁.1, h₂.1], fun a ↦ by
    have ha₁ := h₁.2 a; have ha₂ := h₂.2 a; simp only [Finsupp.add_apply]; omega⟩

private lemma flGood_mem_of_pair (n i : ℕ) (hi : i = 3 * n + 1 ∨ i = 3 * n + 3) :
    Finsupp.single i 1 + Finsupp.single (3 * n + 2) 1 ∈ flGoodExp := by
  refine ⟨by simp only [Finsupp.add_apply]; rw [Finsupp.single_eq_of_ne (by omega),
    Finsupp.single_eq_of_ne (by omega), add_zero], fun a ↦ ?_⟩
  simp only [Finsupp.add_apply]
  rcases eq_or_ne a n with rfl | hne
  · rcases hi with rfl | rfl <;>
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega),
        Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
        Finsupp.single_eq_of_ne (by omega)] <;> omega
  · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]; omega

/-- Over any nontrivial commutative ring `k`, the root residue class `x̄_0` does not belong to
`ferrandLazardSource k`. -/
theorem ferrandLazardX_zero_notMem_source (k : Type u) [CommRing k] [Nontrivial k] :
    ferrandLazardX (k := k) 0 ∉ ferrandLazardSource k := by
  let M : Submonoid (MvPolynomial ℕ k) :=
    { carrier := {p | ∃ e ∈ flGoodExp, p = MvPolynomial.monomial e 1}
      one_mem' := ⟨0, flGoodExp.zero_mem, rfl⟩
      mul_mem' := fun ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩ ↦ ⟨e₁ + e₂, flGoodExp.add_mem he₁ he₂, by
        rw [h₁, h₂, MvPolynomial.monomial_mul_monomial, mul_one]⟩ }
  let S₀ : Set (MvPolynomial ℕ k) :=
    Set.range (fun n ↦ MvPolynomial.X (3 * n + 1) * MvPolynomial.X (3 * n + 2)) ∪
      Set.range (fun n ↦ MvPolynomial.X (3 * n + 2)) ∪
      Set.range (fun n ↦ MvPolynomial.X (3 * n + 2) * MvPolynomial.X (3 * n + 3))
  have hS₀ : S₀ ⊆ M := by
    rintro _ ((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · change _ * _ ∈ {p | ∃ e ∈ flGoodExp, p = MvPolynomial.monomial e 1}
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      exact ⟨_, flGood_mem_of_pair n _ (Or.inl rfl), rfl⟩
    · refine ⟨_, ⟨Finsupp.single_eq_of_ne (by omega), fun a ↦ ?_⟩, rfl⟩
      rcases eq_or_ne a n with rfl | hne
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega),
          Finsupp.single_eq_of_ne (by omega)]; omega
      · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
          Finsupp.single_eq_of_ne (by omega)]; omega
    · change _ * _ ∈ {p | ∃ e ∈ flGoodExp, p = MvPolynomial.monomial e 1}
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
      exact ⟨_, flGood_mem_of_pair n _ (Or.inr rfl), rfl⟩
  have himg : Ideal.Quotient.mkₐ k (ferrandLazardIdeal k) '' S₀ =
      Set.range (ferrandLazardA (k := k)) ∪ Set.range (ferrandLazardB (k := k)) ∪
        Set.range (ferrandLazardC (k := k)) := by
    simp only [S₀, Set.image_union, ← Set.range_comp]; ext
    simp [ferrandLazardA, ferrandLazardB, ferrandLazardC, ferrandLazardX]
  let σ : FerrandLazardTarget k →ₗ[k] k :=
    Submodule.liftQ ((ferrandLazardIdeal k).restrictScalars k) (flSigmaPre k)
      (flSigmaPre_vanishes_ideal k)
  intro hx0
  rw [ferrandLazardSource, ← himg, Algebra.adjoin_image] at hx0
  obtain ⟨p, hp, hp_eq⟩ := hx0
  have hpM : p ∈ Submodule.span k (M : Set (MvPolynomial ℕ k)) :=
    Submodule.span_mono (Submonoid.closure_le.mpr hS₀) (by rwa [← Algebra.adjoin_eq_span])
  have hsigma_p : flSigmaPre k p = 0 := Submodule.span_induction
    (fun _ ⟨e, he, h⟩ ↦ by
      rw [h, flSigmaPre_monomial]; simp [not_flIsExactCover_of_good e he.1 he.2])
    (map_zero _) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hpM
  have hsigma_x0 : σ (ferrandLazardX 0) = 1 := by
    change flSigmaPre k (MvPolynomial.X 0) = 1; rw [MvPolynomial.X, flSigmaPre_monomial]
    have hexact0 : flIsExactCover (Finsupp.single 0 1) := fun s ↦ by
      rw [flCover_single]; have hm : ∃ d, flAnc s d = 0 := ⟨0, rfl⟩; simp [hm]
    simp [hexact0]
  have hsigma_eq : σ (ferrandLazardX 0) = flSigmaPre k p := by rw [← hp_eq]; rfl
  exact one_ne_zero (hsigma_x0.symm.trans (hsigma_eq.trans hsigma_p))

/-- Over any nontrivial commutative ring `k`, `ferrandLazardHom k` is not surjective. -/
theorem not_surjective_ferrandLazardHom (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ Function.Surjective (ferrandLazardHom k) := fun hsurj ↦ by
  obtain ⟨x, hx⟩ := hsurj (ferrandLazardX 0)
  exact ferrandLazardX_zero_notMem_source k (hx ▸ x.2)

end FerrandLazard

