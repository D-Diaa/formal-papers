module

public import PaperLib.AlgebraicGeometry.Morphisms.SpreadingOut
public import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Unibranch
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Node.Unibranch

import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Separation Witnesses for Unibranch Schemes and Component Decompositions

This module exhibits three nontrivial Noetherian affine scheme witnesses separating the hypotheses
of the unibranch component-decomposition theory:

1. `Spec (ℤ × ℤ)`: nontrivial Noetherian regular (hence normal and geometrically unibranch) with `2`
   connected components, neither connected nor irreducible.
2. `Spec (TauCeti.NodeAlgebra ℚ 0)` (the split nodal curve `Spec ℚ[X, Y] / (X Y)`): nontrivial
   Noetherian reduced and connected, yet neither unibranch nor irreducible.
3. `Spec Polynomial.cuspidalSubalgebra` (the cuspidal cubic `Spec ℚ[t², t³]`): nontrivial
   `1`-dimensional Noetherian integral and geometrically unibranch, yet not normal.

## Main declarations

* `AlgebraicGeometry.Scheme.isNoetherian_Spec_int_prod`,
  `AlgebraicGeometry.Scheme.isRegular_Spec_int_prod`,
  `AlgebraicGeometry.Scheme.natCard_connectedComponents_Spec_int_prod`,
  `AlgebraicGeometry.Scheme.not_connectedSpace_Spec_int_prod`,
  `AlgebraicGeometry.Scheme.not_irreducibleSpace_Spec_int_prod`.
* `AlgebraicGeometry.Scheme.isNoetherian_Spec_nodeAlgebra_rat_zero`,
  `AlgebraicGeometry.Scheme.isReduced_Spec_nodeAlgebra_rat_zero`,
  `AlgebraicGeometry.Scheme.connectedSpace_Spec_nodeAlgebra_rat_zero`,
  `AlgebraicGeometry.Scheme.not_isUnibranch_Spec_nodeAlgebra_rat_zero`,
  `AlgebraicGeometry.Scheme.not_irreducibleSpace_Spec_nodeAlgebra_rat_zero`.
* `AlgebraicGeometry.Scheme.isNoetherian_Spec_cuspidalSubalgebra`,
  `AlgebraicGeometry.Scheme.isIntegral_Spec_cuspidalSubalgebra`,
  `AlgebraicGeometry.Scheme.topologicalKrullDim_Spec_cuspidalSubalgebra`,
  `AlgebraicGeometry.Scheme.isGeometricallyUnibranch_Spec_cuspidalSubalgebra`,
  `AlgebraicGeometry.Scheme.not_isNormalScheme_Spec_cuspidalSubalgebra`.
* `AlgebraicGeometry.Scheme.exists_nontrivial_isRegular_not_connectedSpace`,
  `AlgebraicGeometry.Scheme.exists_nontrivial_connectedSpace_not_isUnibranch`,
  `AlgebraicGeometry.Scheme.exists_nontrivial_isGeometricallyUnibranch_not_isNormalScheme`.
-/

public section

section CuspidalHelpers

open Polynomial

private lemma eval₂_isIntegral_mul_map {A B : Type*} [CommRing A] [CommRing B]
    (ι : A →+* B) (x : B) (a : A) (hx : ∃ P : Polynomial A, P.Monic ∧ P.eval₂ ι x = 0) :
    ∃ P : Polynomial A, P.Monic ∧ P.eval₂ ι (x * ι a) = 0 := by
  let := ι.toAlgebra; exact IsIntegral.mul hx isIntegral_algebraMap

private lemma isGeometricallyUnibranch_of_overring {A B : Type*}
    [CommRing A] [IsLocalRing A] [IsDomain A] [CommRing B] [IsLocalRing B] [IsDomain B]
    [IsIntegrallyClosed B] (ι : A →+* B) (hι : Function.Injective ι)
    (hint : ∀ b : B, ∃ P : Polynomial A, P.Monic ∧ P.eval₂ ι b = 0)
    (hfrac : ∀ b : B, ∃ a s : A, s ≠ 0 ∧ b * ι s = ι a)
    (hres : ∀ b : B, ∃ a : A, IsLocalRing.residue B (ι a) = IsLocalRing.residue B b) :
    IsLocalRing.IsGeometricallyUnibranch A := by
  let := ι.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hint⟩
  let K := FractionRing B
  have hK_inj : Function.Injective (algebraMap A K) := (IsFractionRing.injective B K).comp hι
  have : IsFractionRing A K := by
    refine ⟨fun s ↦ ((map_ne_zero_iff _ hK_inj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp s.2)).isUnit, fun z ↦ ?_,
      fun {x y} hxy ↦ ⟨1, by simpa using hK_inj hxy⟩⟩
    obtain ⟨⟨b₁, ⟨b₂, hb₂⟩⟩, hbz⟩ := IsLocalization.surj (nonZeroDivisors B) z
    obtain ⟨a₁, s₁, hs₁, hb₁⟩ := hfrac b₁
    obtain ⟨a₂, s₂, hs₂, hb₂_eq⟩ := hfrac b₂
    have ha₂_ne : a₂ ≠ 0 := fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hb₂ <|
      mul_right_cancel₀ ((map_ne_zero_iff ι hι).mpr hs₂) (by rw [zero_mul, hb₂_eq, h0, map_zero])
    refine ⟨⟨a₁ * s₂, ⟨a₂ * s₁, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero ha₂_ne hs₁)⟩⟩, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K]
    change z * algebraMap B K (ι (a₂ * s₁)) = algebraMap B K (ι (a₁ * s₂))
    rw [map_mul ι, map_mul ι, ← hb₂_eq, ← hb₁]; simp only [map_mul]
    calc z * (algebraMap B K b₂ * algebraMap B K (ι s₂) * algebraMap B K (ι s₁))
        = (z * algebraMap B K b₂) * algebraMap B K (ι s₁) * algebraMap B K (ι s₂) := by ring
      _ = _ := by rw [hbz]
  have : IsIntegralClosure B A K := IsIntegralClosure.of_isIntegrallyClosedIn
  let eBK : B ≃ₐ[A] integralClosure A K := IsIntegralClosure.equiv A B K (integralClosure A K)
  have hN : nilradical A = ⊥ := nilradical_eq_zero A
  have : (nilradical A).IsPrime := hN ▸ Ideal.isPrime_bot
  set Ared := A ⧸ nilradical A
  set L := FractionRing Ared
  let eRed : A ≃+* Ared := (RingEquiv.quotientBot A).symm.trans (Ideal.quotEquivOfEq hN.symm)
  have : IsFractionRing A L := by
    convert (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := L) eRed.symm).mp
      inferInstance
    exact Algebra.algebra_ext _ _ fun a ↦ IsScalarTower.algebraMap_apply A Ared L a
  have heq : (integralClosure Ared L).restrictScalars A = integralClosure A L :=
    Subalgebra.ext fun x ↦ ⟨fun hx ↦ isIntegral_trans x hx, fun hx ↦ hx.tower_top⟩
  let eBL_alg : B ≃ₐ[A] (integralClosure Ared L).restrictScalars A :=
    (eBK.trans ((FractionRing.algEquiv A K).symm.trans
      (FractionRing.algEquiv A L)).mapIntegralClosure).trans (Subalgebra.equivOfEq _ _ heq.symm)
  let eBL : B ≃+* integralClosure Ared L := eBL_alg.toRingEquiv
  have : IsLocalRing (integralClosure Ared L) := .of_surjective' eBL.toRingHom eBL.surjective
  refine { toIsUnibranch := ⟨inferInstance, this⟩, isPurelyInseparable := ?_ }
  have hsurj : Function.Surjective
      (algebraMap (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField (integralClosure Ared L))) := by
    intro κx
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective κx
    obtain ⟨b, rfl⟩ := eBL.surjective y
    obtain ⟨a, ha⟩ := hres b
    refine ⟨IsLocalRing.residue A a, ?_⟩
    change IsLocalRing.ResidueField.map (algebraMap A (integralClosure Ared L))
        (IsLocalRing.residue A a) =
      (IsLocalRing.ResidueField.mapEquiv eBL) (IsLocalRing.residue B b)
    rw [← ha, IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue]
    exact congrArg _ (eBL_alg.commutes a).symm
  exact ⟨.of_surjective (Algebra.ofId _ _) hsurj, fun x _ ↦ hsurj x⟩

private lemma mul_X_sq_mem_cuspidalSubalgebra (f : ℚ[X]) :
    f * X ^ 2 ∈ Polynomial.cuspidalSubalgebra := by
  rw [f.as_sum_support_C_mul_X_pow, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  have heq : C (f.coeff i) * X ^ i * X ^ 2 = C (f.coeff i) * X ^ (i + 2) := by ring
  rw [heq]
  exact Polynomial.cuspidalSubalgebra.mul_mem (Polynomial.cuspidalSubalgebra.algebraMap_mem _)
    (Polynomial.X_pow_mem_cuspidalSubalgebra (by omega))

private lemma mul_partner_mem_cuspidalSubalgebra (f : ℚ[X]) :
    f * (C (f.coeff 0) - C (f.coeff 1) * X) ∈ Polynomial.cuspidalSubalgebra := by
  rw [Polynomial.mem_cuspidalSubalgebra_iff, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]; simp; ring

private lemma isGeometricallyUnibranch_localization_cuspidalOrigin
    (p : Ideal Polynomial.cuspidalSubalgebra) [p.IsPrime]
    (hp : p = PaperLib.AlgebraicGeometry.Morphisms.cuspidalOriginPrime.asIdeal) :
    IsLocalRing.IsGeometricallyUnibranch (Localization.AtPrime p) := by
  let A := Localization.AtPrime p
  have : IsDomain A := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  let q₀ : Ideal ℚ[X] := RingHom.ker (evalRingHom (0 : ℚ))
  have hq₀_max : q₀.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (evalRingHom (0 : ℚ)) fun r ↦ ⟨C r, by simp⟩
  have : q₀.IsPrime := hq₀_max.isPrime
  let B := Localization.AtPrime q₀
  have : IsDomain B := IsLocalization.isDomain_localization q₀.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization _ _ q₀.primeCompl_le_nonZeroDivisors
  have hcomap : p.primeCompl ≤ q₀.primeCompl.comap cuspidalSubalgebra.val.toRingHom :=
    fun c hc hq ↦ hc <|
      hp ▸ PaperLib.AlgebraicGeometry.Morphisms.mem_asIdeal_cuspidalOriginPrime_iff.mpr hq
  let ι₀ : A →+* B := IsLocalization.map B cuspidalSubalgebra.val.toRingHom hcomap
  let ι : @RingHom A B CommRing.toCommSemiring.toSemiring.toNonAssocSemiring
      CommRing.toCommSemiring.toSemiring.toNonAssocSemiring :=
    { toFun := fun a ↦ ι₀ a, map_one' := ι₀.map_one, map_mul' := ι₀.map_mul,
      map_zero' := ι₀.map_zero, map_add' := ι₀.map_add }
  have hι_eq : ∀ c : cuspidalSubalgebra, ι (algebraMap _ A c) = algebraMap ℚ[X] B (c : ℚ[X]) :=
    fun c ↦ IsLocalization.map_eq hcomap c
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]; intro a ha
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj p.primeCompl a
    have hmap := congrArg ι hcs; rw [map_mul, ha, zero_mul, hι_eq] at hmap
    have hc0 : (c : ℚ[X]) = 0 :=
      IsLocalization.injective B q₀.primeCompl_le_nonZeroDivisors (by simpa using hmap.symm)
    have hc0' : c = 0 := Subtype.ext hc0
    exact (IsLocalization.map_units A s).mul_right_cancel (by rw [zero_mul, hcs, hc0', map_zero])
  have hint : ∀ b : B, ∃ P : Polynomial A, P.Monic ∧ P.eval₂ ι b = 0 := fun b ↦ by
    obtain ⟨⟨f, ⟨h, hh⟩⟩, hfh⟩ := IsLocalization.surj q₀.primeCompl b
    have hh0 : h.eval 0 ≠ 0 := hh
    let g : cuspidalSubalgebra :=
      ⟨h * (C (h.coeff 0) - C (h.coeff 1) * X), mul_partner_mem_cuspidalSubalgebra h⟩
    have hg_notMem : g ∉ p := by
      rw [hp, PaperLib.AlgebraicGeometry.Morphisms.mem_asIdeal_cuspidalOriginPrime_iff]
      change (h * (C (h.coeff 0) - C (h.coeff 1) * X)).eval 0 ≠ 0
      simp [coeff_zero_eq_eval_zero, hh0]
    let num_poly := f * (C (h.coeff 0) - C (h.coeff 1) * X)
    have hbeq : b * ι (algebraMap cuspidalSubalgebra A g) = algebraMap ℚ[X] B num_poly := by
      rw [hι_eq]; change b * algebraMap ℚ[X] B (h * _) = algebraMap ℚ[X] B (f * _)
      rw [map_mul, map_mul, ← mul_assoc]; exact congrArg (· * _) hfh
    have hg_unit : IsUnit (algebraMap cuspidalSubalgebra A g) :=
      IsLocalization.map_units A (⟨g, hg_notMem⟩ : p.primeCompl)
    have hb_prod : b = algebraMap ℚ[X] B num_poly * ι (↑hg_unit.unit⁻¹) :=
      (hg_unit.map ι).mul_right_cancel <| by
        rw [mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, mul_one, hbeq]
    rw [hb_prod]; refine eval₂_isIntegral_mul_map ι _ _ ?_
    obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := cuspidalSubalgebra) num_poly
    refine ⟨P.map (algebraMap cuspidalSubalgebra A), hPm.map _, ?_⟩
    have hcomp : ι.comp (algebraMap cuspidalSubalgebra A) =
        (algebraMap ℚ[X] B).comp (algebraMap cuspidalSubalgebra ℚ[X]) := RingHom.ext hι_eq
    rw [eval₂_map, hcomp, ← hom_eval₂]; simpa using congrArg (algebraMap ℚ[X] B) hP
  have hfrac : ∀ b : B, ∃ a s : A, s ≠ 0 ∧ b * ι s = ι a := fun b ↦ by
    obtain ⟨⟨f, ⟨h, hh⟩⟩, hfh⟩ := IsLocalization.surj q₀.primeCompl b
    let a₀ : cuspidalSubalgebra := ⟨f * X ^ 2, mul_X_sq_mem_cuspidalSubalgebra f⟩
    let s₀ : cuspidalSubalgebra := ⟨h * X ^ 2, mul_X_sq_mem_cuspidalSubalgebra h⟩
    have hs₀_ne : s₀ ≠ 0 := fun h0 ↦
      mul_ne_zero (fun hh0 ↦ hh (by simp [q₀, hh0])) (pow_ne_zero 2 X_ne_zero)
        (congrArg Subtype.val h0)
    refine ⟨algebraMap _ A a₀, algebraMap _ A s₀,
      (map_ne_zero_iff _ (IsLocalization.injective A p.primeCompl_le_nonZeroDivisors)).mpr hs₀_ne,
      ?_⟩
    rw [hι_eq, hι_eq]; change b * algebraMap ℚ[X] B (h * X ^ 2) = algebraMap ℚ[X] B (f * X ^ 2)
    rw [map_mul, map_mul, ← mul_assoc, hfh]
  have hres : ∀ b : B, ∃ a : A, IsLocalRing.residue B (ι a) = IsLocalRing.residue B b := fun b ↦ by
    obtain ⟨⟨f, ⟨h, hh⟩⟩, hfh⟩ := IsLocalization.surj q₀.primeCompl b
    have hh0 : h.eval 0 ≠ 0 := hh
    let r : ℚ := f.eval 0 / h.eval 0
    let a₀ : A := algebraMap _ A (algebraMap ℚ cuspidalSubalgebra r)
    have hres₀ (w : ℚ[X]) : IsLocalRing.residue B (algebraMap ℚ[X] B w) =
        IsLocalRing.residue B (algebraMap ℚ[X] B (C (w.eval 0))) := by
      have h1 := (IsLocalization.AtPrime.to_map_mem_maximal_iff B q₀ _).mpr
        (show w - C (w.eval 0) ∈ q₀ by simp [q₀])
      rwa [map_sub, ← Ideal.Quotient.eq] at h1
    have hu : IsLocalRing.residue B (algebraMap ℚ[X] B h) ≠ 0 :=
      ((IsLocalization.map_units B (⟨h, hh⟩ : q₀.primeCompl)).map (IsLocalRing.residue B)).ne_zero
    refine ⟨a₀, mul_right_cancel₀ hu <| Eq.symm ?_⟩
    rw [← map_mul, hfh, hres₀ f, hres₀ h, ← map_mul]
    have ha₀_eq : ι a₀ = algebraMap ℚ[X] B (C r) := by dsimp [a₀]; rw [hι_eq]; rfl
    rw [ha₀_eq, ← map_mul, ← C_mul, div_mul_cancel₀ _ hh0]
  exact isGeometricallyUnibranch_of_overring ι hι_inj hint hfrac hres

private lemma isGeometricallyUnibranch_localization_cuspidalSubalgebra
    (p : Ideal Polynomial.cuspidalSubalgebra) [p.IsPrime] :
    IsLocalRing.IsGeometricallyUnibranch (Localization.AtPrime p) := by
  by_cases hsq : PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen ∈ p
  · have hp_mem : (⟨p, ‹_›⟩ : PrimeSpectrum cuspidalSubalgebra) ∈
        PrimeSpectrum.zeroLocus
          ({PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen} : Set cuspidalSubalgebra) := by
      simpa using hsq
    rw [PaperLib.AlgebraicGeometry.Morphisms.zeroLocus_cuspidalSqGen,
      Set.mem_singleton_iff] at hp_mem
    exact isGeometricallyUnibranch_localization_cuspidalOrigin p
      (congrArg PrimeSpectrum.asIdeal hp_mem)
  · let A := Localization.AtPrime p
    have : IsDomain A := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    have hunit :
        IsUnit (algebraMap cuspidalSubalgebra A
          PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen) :=
      IsLocalization.map_units A
        (⟨PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen, hsq⟩ : p.primeCompl)
    let liftAway :
        Localization.Away PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen →ₐ[cuspidalSubalgebra]
          A :=
      { IsLocalization.Away.lift PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen hunit with
        commutes' := fun c ↦
          IsLocalization.Away.lift_eq PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen hunit c }
    let ψ : ℚ[X] →ₐ[cuspidalSubalgebra] A :=
      liftAway.comp PaperLib.AlgebraicGeometry.Morphisms.cuspidalAwayAlgHom
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]; intro f hf
      let g : cuspidalSubalgebra := ⟨f * X ^ 2, mul_X_sq_mem_cuspidalSubalgebra f⟩
      have hgA : algebraMap cuspidalSubalgebra A g = 0 := by
        have h1 := congrArg ψ
          (show (g : ℚ[X]) = f * (PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen : ℚ[X]) by
            simp [g])
        have hcomm : ψ (g : ℚ[X]) = algebraMap cuspidalSubalgebra A g := ψ.commutes g
        rwa [hcomm, map_mul, hf, zero_mul] at h1
      have hg0 : g = 0 :=
        IsLocalization.injective A p.primeCompl_le_nonZeroDivisors (by simpa using hgA)
      exact (mul_eq_zero.mp (congrArg Subtype.val hg0)).resolve_right (pow_ne_zero 2 X_ne_zero)
    let S' : Submonoid ℚ[X] :=
      Submonoid.map cuspidalSubalgebra.val.toRingHom.toMonoidHom p.primeCompl
    have hS'_nzd : S' ≤ nonZeroDivisors ℚ[X] := fun _ ⟨s, hs, h⟩ ↦ h ▸
      mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
        mem_nonZeroDivisors_iff_ne_zero.mp (p.primeCompl_le_nonZeroDivisors hs) (Subtype.ext h0)
    have : IsIntegrallyClosed (Localization S') := isIntegrallyClosed_of_isLocalization _ _ hS'_nzd
    have hψ_units : ∀ y : S', IsUnit (ψ.toRingHom y) := fun ⟨_, s, hs, h⟩ ↦ h ▸ by
      have hcomm : ψ (s : ℚ[X]) = algebraMap cuspidalSubalgebra A s := ψ.commutes s
      exact hcomm.symm ▸ IsLocalization.map_units A (⟨s, hs⟩ : p.primeCompl)
    let φ : Localization S' →+* A := IsLocalization.lift (M := S') hψ_units
    have hφ_inj : Function.Injective φ :=
      (IsLocalization.lift_injective_iff hψ_units).mpr fun x y ↦
        ⟨fun hxy ↦ congrArg _ (IsLocalization.injective (Localization S') hS'_nzd hxy),
          fun hxy ↦ congrArg _ (hψ_inj hxy)⟩
    have hφ_surj : Function.Surjective φ := fun a ↦ by
      obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj p.primeCompl a
      let s' : S' := ⟨(s : ℚ[X]), s.1, s.2, rfl⟩
      refine ⟨IsLocalization.mk' (Localization S') (c : ℚ[X]) s',
        (IsLocalization.map_units A s).mul_right_cancel ?_⟩
      have hs_eq : algebraMap cuspidalSubalgebra A s =
          φ (algebraMap ℚ[X] (Localization S') s') := by
        rw [IsLocalization.lift_eq]; exact (ψ.commutes s).symm
      have hc_eq : algebraMap cuspidalSubalgebra A c =
          φ (algebraMap ℚ[X] (Localization S') (c : ℚ[X])) := by
        rw [IsLocalization.lift_eq]; exact (ψ.commutes c).symm
      rw [hcs, hs_eq, hc_eq, ← map_mul, IsLocalization.mk'_spec]
    have : IsIntegrallyClosed A := .of_equiv (RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
    exact IsLocalRing.IsGeometricallyUnibranch.of_isIntegrallyClosed

end CuspidalHelpers

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

section Witnesses

/-- `Spec (ℤ × ℤ)` is a Noetherian scheme. -/
theorem isNoetherian_Spec_int_prod : IsNoetherian (Spec (.of (ℤ × ℤ))) := inferInstance

/-- `Spec (ℤ × ℤ)` is a regular scheme (hence normal, geometrically unibranch, and unibranch). -/
theorem isRegular_Spec_int_prod : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (ℤ × ℤ))) := by
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of ℤ)) := by
    refine TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one ?_
    change topologicalKrullDim (PrimeSpectrum ℤ) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact Ring.krullDimLE_iff.mp (inferInstanceAs (Ring.KrullDimLE 1 ℤ))
  have : TauCeti.AlgebraicGeometry.IsRegular (Spec (.of ℤ) ⨿ Spec (.of ℤ)) := by
    rw [TauCeti.AlgebraicGeometry.isRegular_iff_openCover
      (coprodOpenCover.{0, 0} (Spec (.of ℤ)) (Spec (.of ℤ)))]
    rintro (⟨⟩ | ⟨⟩) <;> simpa [coprodOpenCover]
  exact TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion (inv (coprodSpec ℤ ℤ))

/-- `Spec (ℤ × ℤ)` has exactly `2` connected components. -/
theorem natCard_connectedComponents_Spec_int_prod :
    Nat.card (ConnectedComponents (Spec (.of (ℤ × ℤ)))) = 2 := by
  change Nat.card (ConnectedComponents (PrimeSpectrum (ℤ × ℤ))) = 2
  let h : PrimeSpectrum (ℤ × ℤ) ≃ₜ PrimeSpectrum ℤ ⊕ PrimeSpectrum ℤ :=
    PrimeSpectrum.primeSpectrumProdHomeo
  let U : Bool → Set (PrimeSpectrum (ℤ × ℤ)) :=
    fun b ↦ if b then (h.symm ∘ Sum.inl) '' Set.univ else (h.symm ∘ Sum.inr) '' Set.univ
  refine (TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ (U := U) ?_ ?_ ?_ ?_).trans
    (by simp)
  · rintro (_ | _) <;> (dsimp [U]; rw [Set.image_univ, Set.range_comp])
    · exact h.symm.isClosed_image.mpr isClosed_range_inr
    · exact h.symm.isClosed_image.mpr isClosed_range_inl
  · rintro (_ | _) (_ | _) hne
    · exact (hne rfl).elim
    · simp only [U, Set.disjoint_iff_forall_ne]
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩ heq; exact Sum.inl_ne_inr (h.symm.injective heq).symm
    · simp only [U, Set.disjoint_iff_forall_ne]
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩ heq; exact Sum.inl_ne_inr (h.symm.injective heq)
    · exact (hne rfl).elim
  · ext x; simp only [U, Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hxy : h x with y | y
    · exact ⟨true, y, trivial, by change h.symm (Sum.inl y) = x; rw [← hxy, h.symm_apply_apply]⟩
    · exact ⟨false, y, trivial, by change h.symm (Sum.inr y) = x; rw [← hxy, h.symm_apply_apply]⟩
  · rintro (_ | _)
    · exact _root_.isConnected_univ.image _ (h.symm.continuous.comp continuous_inr).continuousOn
    · exact _root_.isConnected_univ.image _ (h.symm.continuous.comp continuous_inl).continuousOn

/-- `Spec (ℤ × ℤ)` is a nontrivial scheme. -/
scoped instance instNontrivialSpecIntProd : Nontrivial (Spec (.of (ℤ × ℤ))) :=
  ⟨PrimeSpectrum.primeSpectrumProdHomeo.symm (Sum.inl ⊥),
    PrimeSpectrum.primeSpectrumProdHomeo.symm (Sum.inr ⊥),
    fun h ↦ Sum.inl_ne_inr (PrimeSpectrum.primeSpectrumProdHomeo.symm.injective h)⟩

/-- `Spec (ℤ × ℤ)` is disconnected. -/
theorem not_connectedSpace_Spec_int_prod : ¬ ConnectedSpace (Spec (.of (ℤ × ℤ))) := by
  intro hconn; obtain ⟨x₀⟩ : Nonempty (Spec (.of (ℤ × ℤ))) := inferInstance
  have : Unique (ConnectedComponents (Spec (.of (ℤ × ℤ)))) :=
    uniqueOfSubsingleton (ConnectedComponents.mk x₀)
  have h1 : Nat.card (ConnectedComponents (Spec (.of (ℤ × ℤ)))) = 1 := Nat.card_unique
  have h2 := natCard_connectedComponents_Spec_int_prod; omega

/-- `Spec (ℤ × ℤ)` is not irreducible. -/
theorem not_irreducibleSpace_Spec_int_prod : ¬ IrreducibleSpace (Spec (.of (ℤ × ℤ))) :=
  fun hirr ↦ not_connectedSpace_Spec_int_prod (by have := hirr; infer_instance)

/-- The split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` over `ℚ` is a nontrivial scheme. -/
scoped instance instNontrivialSpecNodeAlgebraRatZero :
    Nontrivial (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  open Polynomial in
  let φ := (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom
  let π₁ : TauCeti.NodeAlgebra ℚ 0 →+* ℚ[X] := (RingHom.fst ℚ[X] ℚ[X]).comp φ
  let π₂ : TauCeti.NodeAlgebra ℚ 0 →+* ℚ[X] := (RingHom.snd ℚ[X] ℚ[X]).comp φ
  let p₁ : PrimeSpectrum (TauCeti.NodeAlgebra ℚ 0) := ⟨RingHom.ker π₁, RingHom.ker_isPrime π₁⟩
  let p₂ : PrimeSpectrum (TauCeti.NodeAlgebra ℚ 0) := ⟨RingHom.ker π₂, RingHom.ker_isPrime π₂⟩
  refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
  have hmem : TauCeti.NodeAlgebra.coord (0 : ℚ) 0 ∈ p₂.asIdeal := by
    change (TauCeti.NodeAlgebra.branchMap ℚ (TauCeti.NodeAlgebra.coord (0 : ℚ) 0)).2 = 0; simp
  rw [← h] at hmem; simp [p₁, π₁, φ] at hmem

/-- The split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` over `ℚ` is Noetherian. -/
theorem isNoetherian_Spec_nodeAlgebra_rat_zero :
    IsNoetherian (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  have := Algebra.FiniteType.isNoetherianRing ℚ (TauCeti.NodeAlgebra ℚ 0); infer_instance

/-- The split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` over `ℚ` is reduced. -/
theorem isReduced_Spec_nodeAlgebra_rat_zero :
    IsReduced (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  have hred : _root_.IsReduced (TauCeti.NodeAlgebra ℚ 0) :=
    ⟨fun z hz ↦ TauCeti.NodeAlgebra.branchMap_injective ℚ <|
      ((hz.map (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom).eq_zero).trans (map_zero _).symm⟩
  have : _root_.IsReduced (CommRingCat.of (TauCeti.NodeAlgebra ℚ 0)) := hred
  infer_instance

/-- The split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` over `ℚ` is connected. -/
theorem connectedSpace_Spec_nodeAlgebra_rat_zero :
    ConnectedSpace (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  open Polynomial in
  let B := TauCeti.NodeAlgebra ℚ 0
  let φ := (TauCeti.NodeAlgebra.branchMap ℚ).toRingHom
  have hsurj : Function.Surjective (PrimeSpectrum.comap φ) :=
    (TauCeti.NodeAlgebra.finite_branchMap ℚ).to_isIntegral.comap_surjective
      (TauCeti.NodeAlgebra.branchMap_injective ℚ)
  let π₁ : B →+* ℚ[X] := (RingHom.fst ℚ[X] ℚ[X]).comp φ
  let π₂ : B →+* ℚ[X] := (RingHom.snd ℚ[X] ℚ[X]).comp φ
  have hS (π : B →+* ℚ[X]) : _root_.IsConnected (Set.range (PrimeSpectrum.comap π)) := by
    rw [← Set.image_univ]
    exact _root_.isConnected_univ.image _ (PrimeSpectrum.continuous_comap π).continuousOn
  let q₀ : PrimeSpectrum ℚ[X] := ⟨RingHom.ker (evalRingHom (0 : ℚ)), RingHom.ker_isPrime _⟩
  let m₀ : PrimeSpectrum B := ⟨RingHom.ker (TauCeti.NodeAlgebra.origin ℚ).toRingHom, inferInstance⟩
  have hval (z : B) : ((TauCeti.NodeAlgebra.branchMap ℚ z).1.coeff 0 =
      TauCeti.NodeAlgebra.origin ℚ z) ∧ ((TauCeti.NodeAlgebra.branchMap ℚ z).2.coeff 0 =
      TauCeti.NodeAlgebra.origin ℚ z) := by
    simpa only [AlgHom.comp_apply, Algebra.ofId_apply, TauCeti.NodeAlgebra.branchValues_apply,
      Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Prod.mk.injEq] using
      AlgHom.congr_fun (TauCeti.NodeAlgebra.branchValues_comp_branchMap ℚ) z
  have hm₁ : PrimeSpectrum.comap π₁ q₀ = m₀ := PrimeSpectrum.ext <| Ideal.ext fun z ↦ by
    change eval 0 (TauCeti.NodeAlgebra.branchMap ℚ z).1 = 0 ↔ TauCeti.NodeAlgebra.origin ℚ z = 0
    rw [← coeff_zero_eq_eval_zero, (hval z).1]
  have hm₂ : PrimeSpectrum.comap π₂ q₀ = m₀ := PrimeSpectrum.ext <| Ideal.ext fun z ↦ by
    change eval 0 (TauCeti.NodeAlgebra.branchMap ℚ z).2 = 0 ↔ TauCeti.NodeAlgebra.origin ℚ z = 0
    rw [← coeff_zero_eq_eval_zero, (hval z).2]
  have hunion : Set.range (PrimeSpectrum.comap π₁) ∪ Set.range (PrimeSpectrum.comap π₂) =
      Set.univ := Set.eq_univ_of_forall fun p ↦ by
    obtain ⟨q, rfl⟩ := hsurj p
    obtain ⟨q' | q', hq'⟩ := PrimeSpectrum.primeSpectrumProdHomeo.symm.surjective q
    · exact Or.inl ⟨q', by rw [← hq']; ext z; simp [π₁, PrimeSpectrum.primeSpectrumProdHomeo,
        PrimeSpectrum.primeSpectrumProd_symm_inl]⟩
    · exact Or.inr ⟨q', by rw [← hq']; ext z; simp [π₂, PrimeSpectrum.primeSpectrumProdHomeo,
        PrimeSpectrum.primeSpectrumProd_symm_inr]⟩
  refine connectedSpace_iff_univ.mpr ?_
  change _root_.IsConnected (Set.univ : Set (PrimeSpectrum B)); rw [← hunion]
  exact _root_.IsConnected.union ⟨m₀, ⟨q₀, hm₁⟩, ⟨q₀, hm₂⟩⟩ (hS π₁) (hS π₂)

/-- The split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` over `ℚ` is not unibranch. -/
theorem not_isUnibranch_Spec_nodeAlgebra_rat_zero :
    ¬ IsUnibranch (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  rw [isUnibranch_Spec_iff]
  exact fun h ↦ TauCeti.NodeAlgebra.not_isUnibranch_localization_ker_origin ℚ
    (h (RingHom.ker (TauCeti.NodeAlgebra.origin ℚ).toRingHom))

/-- The split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` over `ℚ` is not irreducible. -/
theorem not_irreducibleSpace_Spec_nodeAlgebra_rat_zero :
    ¬ IrreducibleSpace (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := by
  intro hirr; have := isReduced_Spec_nodeAlgebra_rat_zero
  have : IsDomain (TauCeti.NodeAlgebra ℚ 0) :=
    (affine_isIntegral_iff (.of (TauCeti.NodeAlgebra ℚ 0))).mp
      (isIntegral_of_irreducibleSpace_of_isReduced _)
  rcases mul_eq_zero.mp (by simp : TauCeti.NodeAlgebra.coord (0 : ℚ) 0 *
      TauCeti.NodeAlgebra.coord (0 : ℚ) 1 = 0) with h0 | h1
  · simpa [Polynomial.X_ne_zero] using congrArg (Prod.fst ∘ TauCeti.NodeAlgebra.branchMap ℚ) h0
  · simpa [Polynomial.X_ne_zero] using congrArg (Prod.snd ∘ TauCeti.NodeAlgebra.branchMap ℚ) h1

/-- The cuspidal cubic `Spec Polynomial.cuspidalSubalgebra` (`Spec ℚ[t², t³]`) is Noetherian. -/
theorem isNoetherian_Spec_cuspidalSubalgebra :
    IsNoetherian (Spec (.of Polynomial.cuspidalSubalgebra)) := by
  have : Algebra.FiniteType ℚ Polynomial.cuspidalSubalgebra :=
    Polynomial.cuspidalSubalgebra_eq_adjoin ▸ Algebra.FiniteType.adjoin_of_finite (by simp)
  have := Algebra.FiniteType.isNoetherianRing ℚ Polynomial.cuspidalSubalgebra; infer_instance

/-- The cuspidal cubic `Spec Polynomial.cuspidalSubalgebra` is an integral scheme. -/
theorem isIntegral_Spec_cuspidalSubalgebra :
    IsIntegral (Spec (.of Polynomial.cuspidalSubalgebra)) :=
  (affine_isIntegral_iff (.of Polynomial.cuspidalSubalgebra)).mpr
    (inferInstanceAs (IsDomain Polynomial.cuspidalSubalgebra))

/-- The cuspidal cubic `Spec Polynomial.cuspidalSubalgebra` has Krull dimension `1`. -/
theorem topologicalKrullDim_Spec_cuspidalSubalgebra :
    topologicalKrullDim (Spec (.of Polynomial.cuspidalSubalgebra)) = 1 := by
  open Polynomial in
  change topologicalKrullDim (PrimeSpectrum Polynomial.cuspidalSubalgebra) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have : FaithfulSMul Polynomial.cuspidalSubalgebra ℚ[X] :=
    (faithfulSMul_iff_algebraMap_injective Polynomial.cuspidalSubalgebra ℚ[X]).mpr
      Subtype.val_injective
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    (R := Polynomial.cuspidalSubalgebra) (S := ℚ[X]),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- The cuspidal cubic `Spec Polynomial.cuspidalSubalgebra` is geometrically unibranch. -/
theorem isGeometricallyUnibranch_Spec_cuspidalSubalgebra :
    IsGeometricallyUnibranch (Spec (.of Polynomial.cuspidalSubalgebra)) :=
  (isGeometricallyUnibranch_Spec_iff (.of Polynomial.cuspidalSubalgebra)).mpr fun p _ ↦
    isGeometricallyUnibranch_localization_cuspidalSubalgebra p

/-- The cuspidal cubic `Spec Polynomial.cuspidalSubalgebra` is not a normal scheme. -/
theorem not_isNormalScheme_Spec_cuspidalSubalgebra :
    ¬ TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of Polynomial.cuspidalSubalgebra)) := by
  open Polynomial in
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff (.of Polynomial.cuspidalSubalgebra)]
  change ¬ IsIntegrallyClosed Polynomial.cuspidalSubalgebra; intro hIC
  let C := Polynomial.cuspidalSubalgebra; let K := FractionRing C
  have hsq_ne : algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective C K)).mpr
      PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen_ne_zero
  let t : K :=
    algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen /
      algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen
  have hrel :
      PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen ^ 2 =
        PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen ^ 3 := Subtype.ext (by simp; ring)
  have ht_sq : t ^ 2 = algebraMap C K PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen := by
    dsimp [t]; rw [div_pow, ← map_pow, hrel, map_pow]; field_simp [hsq_ne]
  have ht_int : _root_.IsIntegral C t :=
    ⟨X ^ 2 - Polynomial.C PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen, by monicity!,
      by simp [ht_sq]⟩
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff K).mp hIC ht_int
  have hmul :
      c * PaperLib.AlgebraicGeometry.Morphisms.cuspidalSqGen =
        PaperLib.AlgebraicGeometry.Morphisms.cuspidalCubeGen :=
    IsFractionRing.injective C K <| by rw [map_mul, hc]; exact div_mul_cancel₀ _ hsq_ne
  have hval : (c : ℚ[X]) * X ^ 2 = X * X ^ 2 := by
    simpa [pow_succ, mul_comm, mul_left_comm] using congrArg Subtype.val hmul
  exact X_notMem_cuspidalSubalgebra (mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero) hval ▸ c.2)

/-- Nontrivial Noetherian regular scheme (`Spec (ℤ × ℤ)`) with `2` connected components. -/
theorem exists_nontrivial_isRegular_not_connectedSpace :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsNoetherian X ∧ TauCeti.AlgebraicGeometry.IsRegular X ∧
      Nat.card (ConnectedComponents X) = 2 ∧ ¬ ConnectedSpace X ∧ ¬ IrreducibleSpace X :=
  ⟨Spec (.of (ℤ × ℤ)), inferInstance, isNoetherian_Spec_int_prod, isRegular_Spec_int_prod,
    natCard_connectedComponents_Spec_int_prod, not_connectedSpace_Spec_int_prod,
    not_irreducibleSpace_Spec_int_prod⟩

/-- Nontrivial Noetherian reduced connected scheme (`Spec (ℚ[X, Y] / (X Y))`) that is neither
unibranch nor irreducible. -/
theorem exists_nontrivial_connectedSpace_not_isUnibranch :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsNoetherian X ∧ IsReduced X ∧ ConnectedSpace X ∧
      ¬ IsUnibranch X ∧ ¬ IrreducibleSpace X :=
  ⟨Spec (.of (TauCeti.NodeAlgebra ℚ 0)), inferInstance, isNoetherian_Spec_nodeAlgebra_rat_zero,
    isReduced_Spec_nodeAlgebra_rat_zero, connectedSpace_Spec_nodeAlgebra_rat_zero,
    not_isUnibranch_Spec_nodeAlgebra_rat_zero, not_irreducibleSpace_Spec_nodeAlgebra_rat_zero⟩

/-- Nontrivial `1`-dimensional Noetherian integral scheme (`Spec ℚ[t², t³]`) that is geometrically
unibranch yet not normal. -/
theorem exists_nontrivial_isGeometricallyUnibranch_not_isNormalScheme :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsNoetherian X ∧ IsIntegral X ∧
      topologicalKrullDim X = 1 ∧ IsGeometricallyUnibranch X ∧
      ¬ TauCeti.AlgebraicGeometry.IsNormalScheme X :=
  ⟨Spec (.of Polynomial.cuspidalSubalgebra),
    PaperLib.AlgebraicGeometry.Morphisms.instNontrivialSpecCuspidalSubalgebra,
    isNoetherian_Spec_cuspidalSubalgebra, isIntegral_Spec_cuspidalSubalgebra,
    topologicalKrullDim_Spec_cuspidalSubalgebra, isGeometricallyUnibranch_Spec_cuspidalSubalgebra,
    not_isNormalScheme_Spec_cuspidalSubalgebra⟩

end Witnesses

end AlgebraicGeometry.Scheme
