/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialK1Trivial
public import PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearHomology
public import PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearTorsion
public import PaperLib.Algebra.KTheory.VasersteinStability.SurjectiveK2Stability
public import PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoChern

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction
import PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion
import PaperLib.Algebra.KTheory.GarlandSiegel.SchurHopfLift
import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift
import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.TameKernelLocalization
import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.LocalizationInvariance
import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.DedekindBoundary
import PaperLib.NumberTheory.Iwasawa.TameKernelSequence.SteinbergSymbolBridge
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Integral $K_2(\mathcal{O}_F)$ Hopf–Vaserstein Surjection, Discriminant Torsion Cap, and
Odd-Prime Chern Map

Synthesizes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the unconditional Hopf–Vaserstein degree-`2` transgression surjection
`H_2(SL_12(𝓞 F₀), ℤ) ↠ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))`,
universe-polymorphic tame-kernel
torsion descent, and weight-two discriminant log-cardinality bound plus odd-prime
`HasFactorialCoker 4`
étale Chern homomorphisms on `PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)`:

1. **Elementary Matrix Subgroup Identification and Unconditional `H_2(SL_12(𝓞 F₀), ℤ) ↠ K_2(𝓞 F₀)`
   Surjection (`mem_elemSubgroup_iff_toGL`, `elemSubgroup_eq_slElementarySubgroup`,
   `exists_surjective_elemH2_to_algebraicK2`, `exists_surjective_slTwelveH2_to_algebraicK2`)**:
   combines Vaserstein `sr ≤ 2` `K_2` stability, Hopf transgression, and full-level
   `elemSubgroup 12 (𝓞 F₀) = ⊤` (`SpecialK1Trivial.elemSubgroup_twelve_eq_top`).
2. **Universe-Polymorphic Tame-Kernel Torsion Descent and Integral $K_2(\mathcal{O}_{F_0})$
   Finiteness & Odd-Prime Chern Map (`tameKernel_torsion_of_tame_and_garland`,
   `integral_k2_finite_and_oddPrime_chern`)**:
   proves finiteness, the explicit single-exponential discriminant bound at weight `2`, and
   odd-prime
   `HasFactorialCoker 4` étale Chern homomorphisms from Quillen tame exactness and Garland
   congruence
   bar-homology torsionness.
-/

public noncomputable section

open PaperLib PaperLib.NumberTheory CategoryTheory IsDedekindDomain Matrix NumberField TauCeti
open IsDedekindDomain.HeightOneSpectrum Iwasawa Iwasawa.QuillenChernSurjection
open NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness
open NumberTheory.Iwasawa.TameKernelSequence
open NumberTheory.Iwasawa.TameKernelFinite.LocalizationInvariance
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.VasersteinStability.SurjectiveK2Stability
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoChern
open scoped BigOperators NumberField TensorProduct

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.IntegralK2Torsion

universe u

/-! ### 1. Rank-`12` to Weight-`2` Single-Exponential Discriminant Rescaling -/

/-- Exact algebraic identity rewriting the rank-`12` single-exponential discriminant bound into
weight `2` (`12 = 6 * 2`) (`\label{prop:bms-ikt-scale}`). -/
theorem exp_discr_twelve_eq_two (F₀ : Type u) [Field F₀] [NumberField F₀]
    (C : ℝ) (B : ℕ) :
    Real.exp (C * ((Module.finrank ℚ F₀ * 12 : ℕ) : ℝ) ^ B *
        Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) =
      Real.exp ((C * (6 : ℝ) ^ B) * ((Module.finrank ℚ F₀ * 2 : ℕ) : ℝ) ^ B *
        Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
  refine congrArg Real.exp
    (congrArg (· * Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) ?_)
  have h12 : ((Module.finrank ℚ F₀ * 12 : ℕ) : ℝ) =
      (6 : ℝ) * ((Module.finrank ℚ F₀ * 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h12, mul_pow]
  ring

/-! ### 2. Unconditional Hopf–Vaserstein Surjection `H_2(SL_12(𝓞 F₀), ℤ) ↠ K_2(𝓞 F₀)` -/

/-- Characterization of `elemSubgroup N R = (steinbergToSpecial N R).range` as the preimage of
`TauCeti.elementarySubgroup (Fin N) R` along `Matrix.SpecialLinearGroup.toGL`
(`\label{thm:bms-ikt-surj}`). -/
theorem mem_elemSubgroup_iff_toGL {N : ℕ} {R : Type u} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin N) R) :
    g ∈ elemSubgroup N R ↔ g.toGL ∈ TauCeti.elementarySubgroup (Fin N) R := by
  constructor
  · rintro ⟨x, rfl⟩
    let S : Subgroup (PureSteinberg N R) :=
      (TauCeti.elementarySubgroup (Fin N) R).comap
        (Matrix.SpecialLinearGroup.toGL.comp (steinbergToSpecial N R))
    refine QuotientGroup.induction_on x fun w ↦ ?_
    let W : Subgroup (FreeGroup (SteinbergGen N R)) :=
      S.comap (QuotientGroup.mk' (Subgroup.normalClosure (steinbergRels N R)))
    change w ∈ W
    refine FreeGroup.induction_on (motive := (· ∈ W)) w W.one_mem (fun gen ↦ ?_)
      (fun _ ih ↦ W.inv_mem ih) (fun _ _ h₁ h₂ ↦ W.mul_mem h₁ h₂)
    have hgen : steinbergToSpecial N R (PresentedGroup.of gen) =
        Matrix.SpecialLinearGroup.transvection gen.neIdx gen.val :=
      Subtype.ext (steinbergToSpecial_gen N R gen.neIdx gen.val)
    change (steinbergToSpecial N R (PresentedGroup.of gen)).toGL ∈
      TauCeti.elementarySubgroup (Fin N) R
    rw [hgen, TauCeti.toGL_transvection_eq_transvectionUnit]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup gen.neIdx gen.val
  · intro hg
    have hle : TauCeti.elementarySubgroup (Fin N) R ≤
        (elemSubgroup N R).map Matrix.SpecialLinearGroup.toGL := by
      refine TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦ ?_
      refine ⟨Matrix.SpecialLinearGroup.transvection hij r,
        ⟨steinbergGenOf N R hij r, Subtype.ext (steinbergToSpecial_gen N R hij r)⟩,
        TauCeti.toGL_transvection_eq_transvectionUnit hij r⟩
    obtain ⟨s, hs, hEq⟩ := hle hg
    exact Matrix.SpecialLinearGroup.toGL_injective hEq ▸ hs

/-- Identification between `elemSubgroup N R = (steinbergToSpecial N R).range` and
`Algebra.KTheory.SuslinLinearStability.slElementarySubgroup N R` inside
`Matrix.SpecialLinearGroup (Fin N) R` (`\label{thm:bms-ikt-surj}`). -/
theorem elemSubgroup_eq_slElementarySubgroup (N : ℕ) (R : Type u) [CommRing R] :
    elemSubgroup N R = Algebra.KTheory.SuslinLinearStability.slElementarySubgroup N R := by
  ext g
  rw [mem_elemSubgroup_iff_toGL,
    Algebra.KTheory.SuslinLinearStability.mem_slElementarySubgroup_iff_toGL]

/-- Unconditional Hopf–Vaserstein degree-`2` transgression surjection
`H_2(elemSubgroup 12 (𝓞 F₀), ℤ) ↠ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))` over
every number field
`F₀ : Type` (`\label{thm:bms-ikt-surj}`). -/
theorem exists_surjective_elemH2_to_algebraicK2 (F₀ : Type) [Field F₀] [NumberField F₀] :
    ∃ π :
        groupHomology (Rep.trivial ℤ (elemSubgroup 12 (𝓞 F₀)) ℤ) 2 →+
          Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)),
      Function.Surjective π := by
  have _ : Ring.HasStableRange 2 (𝓞 F₀) :=
    Algebra.KTheory.HomologyStability.hasStableRange_two_of_isDedekindDomain (𝓞 F₀)
  exact exists_surjective_subgroupH2_to_algebraicK2 12 (𝓞 F₀)
    (by omega : 3 ≤ 12) (elemSubgroup 12 (𝓞 F₀)) mem_elemSubgroup_iff_toGL

/-- **Unconditional Surjection `H_2(SL_12(𝓞 F₀), ℤ) ↠ Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))`**:
combines `exists_surjective_elemH2_to_algebraicK2` with Bass–Milnor–Serre elementary generation
`SpecialK1Trivial.elemSubgroup_twelve_eq_top` (`\label{thm:bms-ikt-surj}`). -/
theorem exists_surjective_slTwelveH2_to_algebraicK2 (F₀ : Type) [Field F₀] [NumberField F₀] :
    ∃ π :
        groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) (𝓞 F₀)) ℤ) 2 →+
          Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)),
      Function.Surjective π := by
  obtain ⟨πE, hSurjE⟩ := exists_surjective_elemH2_to_algebraicK2 F₀
  have hTop : elemSubgroup 12 (𝓞 F₀) = ⊤ :=
    SpecialK1Trivial.elemSubgroup_twelve_eq_top F₀
  let eTop : Matrix.SpecialLinearGroup (Fin 12) (𝓞 F₀) ≃* elemSubgroup 12 (𝓞 F₀) :=
    { toFun := fun g ↦ ⟨g, hTop ▸ Subgroup.mem_top g⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let isoH2 :
      groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) (𝓞 F₀)) ℤ) 2 ≅
        groupHomology (Rep.trivial ℤ (elemSubgroup 12 (𝓞 F₀)) ℤ) 2 :=
    groupHomology.mapIso eTop (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 2
  exact ⟨πE.comp isoH2.toLinearEquiv.toAddMonoidHom,
    hSurjE.comp isoH2.toLinearEquiv.surjective⟩

/-! ### 3. Tame-Kernel Torsion Descent and Integral $K_2(\mathcal{O}_{F_0})$ Finiteness & Chern
Map -/

private def k2RingEquiv {A : Type*} {B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Additive (AlgebraicK2 A) ≃+ Additive (AlgebraicK2 B) :=
  AddMonoidHom.toAddEquiv
    (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map e.toRingHom))
    (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map e.symm.toRingHom))
    (AddMonoidHom.ext fun z ↦ by
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
        RingHom.ext e.symm_apply_apply
      change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map e.symm.toRingHom
          (PaperLib.Algebra.KTheory.AlgebraicK2.map e.toRingHom (Additive.toMul z))) = z
      rw [AlgebraicK2.map_map, hcomp, AlgebraicK2.map_id]; rfl)
    (AddMonoidHom.ext fun z ↦ by
      have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id B :=
        RingHom.ext e.apply_symm_apply
      change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map e.toRingHom
          (PaperLib.Algebra.KTheory.AlgebraicK2.map e.symm.toRingHom (Additive.toMul z))) = z
      rw [AlgebraicK2.map_map, hcomp, AlgebraicK2.map_id]; rfl)

private theorem dvrAddVal_ringEquiv
    {A₁ A₂ F₁ F₂ : Type*} [CommRing A₁] [IsDomain A₁] [IsDiscreteValuationRing A₁]
    [CommRing A₂] [IsDomain A₂] [IsDiscreteValuationRing A₂]
    [Field F₁] [Algebra A₁ F₁] [IsFractionRing A₁ F₁]
    [Field F₂] [Algebra A₂ F₂] [IsFractionRing A₂ F₂]
    (eA : A₁ ≃+* A₂) (eF : F₁ ≃+* F₂)
    (he : ∀ r : A₁, algebraMap A₂ F₂ (eA r) = eF (algebraMap A₁ F₁ r)) (a : F₁ˣ) :
    TauCeti.dvrAddVal A₂ (Units.map eF.toMonoidHom a) = TauCeti.dvrAddVal A₁ a := by
  obtain ⟨ϖ₁, hϖ₁⟩ := IsDiscreteValuationRing.exists_irreducible A₁
  have hπ₁ : algebraMap A₁ F₁ ϖ₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap A₁ F₁) (IsFractionRing.injective A₁ F₁)).mpr hϖ₁.ne_zero
  have hϖ₂ : Irreducible (eA ϖ₁) := (MulEquiv.irreducible_iff eA.toMulEquiv).mpr hϖ₁
  have hπ₂ : algebraMap A₂ F₂ (eA ϖ₁) ≠ 0 := by
    rw [he ϖ₁]; exact (map_ne_zero_iff eF eF.injective).mpr hπ₁
  obtain ⟨α, u₁, ha_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ₁ a.ne_zero
  have ha₁ : a = Units.map (algebraMap A₁ F₁ : A₁ →* F₁) u₁ *
      Units.mk0 (algebraMap A₁ F₁ ϖ₁) hπ₁ ^ α :=
    Units.ext (by simpa [Units.smul_def, Algebra.smul_def] using ha_smul)
  let u₂ : A₂ˣ := Units.map (eA : A₁ →* A₂) u₁
  have hu_eq : Units.map (algebraMap A₂ F₂ : A₂ →* F₂) u₂ =
      Units.map eF.toMonoidHom (Units.map (algebraMap A₁ F₁ : A₁ →* F₁) u₁) :=
    Units.ext (he (u₁ : A₁))
  have hπ_eq : Units.mk0 (algebraMap A₂ F₂ (eA ϖ₁)) hπ₂ =
      Units.map eF.toMonoidHom (Units.mk0 (algebraMap A₁ F₁ ϖ₁) hπ₁) := Units.ext (he ϖ₁)
  have ha₂ : Units.map eF.toMonoidHom a =
      Units.map (algebraMap A₂ F₂ : A₂ →* F₂) u₂ *
        Units.mk0 (algebraMap A₂ F₂ (eA ϖ₁)) hπ₂ ^ α := by
    rw [hu_eq, hπ_eq, ← map_zpow, ← map_mul, ← ha₁]
  rw [TauCeti.dvrAddVal_eq_of_irreducible A₁ hϖ₁ hπ₁ u₁ α ha₁,
    TauCeti.dvrAddVal_eq_of_irreducible A₂ hϖ₂ hπ₂ u₂ α ha₂]

private theorem milnorKTameHom_ringEquiv
    {A₁ A₂ F₁ F₂ : Type*} [CommRing A₁] [IsDomain A₁] [IsDiscreteValuationRing A₁]
    [CommRing A₂] [IsDomain A₂] [IsDiscreteValuationRing A₂]
    [Field F₁] [Algebra A₁ F₁] [IsFractionRing A₁ F₁]
    [Field F₂] [Algebra A₂ F₂] [IsFractionRing A₂ F₂]
    (eA : A₁ ≃+* A₂) (eF : F₁ ≃+* F₂)
    (he : ∀ r : A₁, algebraMap A₂ F₂ (eA r) = eF (algebraMap A₁ F₁ r))
    (z : TauCeti.MilnorKGroup F₁ 2) :
    TauCeti.milnorKTameHom A₂ F₂ (SteinbergSymbolBridge.milnorKTwoMap eF.toRingHom z) =
      (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv eA).toMulEquiv).toAdditive
        (TauCeti.milnorKTameHom A₁ F₁ z) := by
  let lhs : TauCeti.MilnorKGroup F₁ 2 →+ Additive (IsLocalRing.ResidueField A₂)ˣ :=
    (TauCeti.milnorKTameHom A₂ F₂).comp (SteinbergSymbolBridge.milnorKTwoMap eF.toRingHom)
  let eRes := (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv eA).toMulEquiv).toAdditive
  let rhs : TauCeti.MilnorKGroup F₁ 2 →+ Additive (IsLocalRing.ResidueField A₂)ˣ :=
    eRes.toAddMonoidHom.comp (TauCeti.milnorKTameHom A₁ F₁)
  suffices hhom : lhs = rhs by exact DFunLike.congr_fun hhom z
  refine DedekindBoundary.milnorKGroupTwo_hom_ext fun a b ↦ ?_
  change TauCeti.milnorKTameHom A₂ F₂
      (SteinbergSymbolBridge.milnorKTwoMap eF.toRingHom (TauCeti.milnorSymbolTwo F₁ a b)) =
    (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv eA).toMulEquiv).toAdditive
      (TauCeti.milnorKTameHom A₁ F₁ (TauCeti.milnorSymbolTwo F₁ a b))
  rw [SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo,
    TauCeti.milnorKTameHom_milnorSymbolTwo, TauCeti.milnorKTameHom_milnorSymbolTwo]
  let a₂ : F₂ˣ := Units.map eF.toRingHom.toMonoidHom a
  let b₂ : F₂ˣ := Units.map eF.toRingHom.toMonoidHom b
  let u₁ : A₁ˣ := TauCeti.tameUnit A₁ F₁ a b
  let u₂ : A₂ˣ := Units.map (eA : A₁ →* A₂) u₁
  have hneg : Units.map eF.toMonoidHom (-1 : F₁ˣ) = (-1 : F₂ˣ) := Units.ext (by simp)
  have hu₂_map : Units.map (algebraMap A₂ F₂ : A₂ →* F₂) u₂ =
      (-1 : F₂ˣ) ^ (TauCeti.dvrAddVal A₂ a₂ * TauCeti.dvrAddVal A₂ b₂) *
        a₂ ^ TauCeti.dvrAddVal A₂ b₂ * b₂ ^ (-TauCeti.dvrAddVal A₂ a₂) := by
    have hu_eq : Units.map (algebraMap A₂ F₂ : A₂ →* F₂) u₂ =
        Units.map eF.toMonoidHom (Units.map (algebraMap A₁ F₁ : A₁ →* F₁) u₁) :=
      Units.ext (he (u₁ : A₁))
    rw [hu_eq, TauCeti.tameUnit_spec, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hneg,
      dvrAddVal_ringEquiv eA eF he a, dvrAddVal_ringEquiv eA eF he b]
  change Additive.ofMul (TauCeti.tameSymbol A₂ F₂ a₂ b₂) = _
  rw [TauCeti.tameSymbol_eq_of_units_map A₂ F₂ hu₂_map, TauCeti.tameSymbol_def]
  congr 1

private theorem comapPlace_primeCompl {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (w : HeightOneSpectrum B) :
    Submonoid.map e.toMonoidHom (comapHeightOneSpectrum e w).asIdeal.primeCompl =
      w.asIdeal.primeCompl := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∉ (comapHeightOneSpectrum e w).asIdeal at hx
    rw [comapHeightOneSpectrum_asIdeal, Ideal.mem_comap] at hx
    exact hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change e.symm y ∉ (comapHeightOneSpectrum e w).asIdeal
    rw [comapHeightOneSpectrum_asIdeal, Ideal.mem_comap]
    simpa [RingEquiv.toRingHom_eq_coe] using hy

private def comapLocEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (w : HeightOneSpectrum B) :
    Localization.AtPrime (comapHeightOneSpectrum e w).asIdeal ≃+* Localization.AtPrime w.asIdeal :=
  IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (comapHeightOneSpectrum e w).asIdeal)
    (Localization.AtPrime w.asIdeal) e (comapPlace_primeCompl e w)

private theorem comapLocEquiv_algebraMap
    {R₁ R₂ F₁ F₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [CommRing R₂] [IsDedekindDomain R₂]
    [Field F₁] [Algebra R₁ F₁] [IsFractionRing R₁ F₁]
    [Field F₂] [Algebra R₂ F₂] [IsFractionRing R₂ F₂]
    (eO : R₁ ≃+* R₂) (eF : F₁ ≃+* F₂)
    (he : ∀ r : R₁, algebraMap R₂ F₂ (eO r) = eF (algebraMap R₁ F₁ r))
    (w : HeightOneSpectrum R₂) (t : Localization.AtPrime (comapHeightOneSpectrum eO w).asIdeal) :
    algebraMap (Localization.AtPrime w.asIdeal) F₂ (comapLocEquiv eO w t) =
      eF (algebraMap (Localization.AtPrime (comapHeightOneSpectrum eO w).asIdeal) F₁ t) := by
  have hhom : (algebraMap (Localization.AtPrime w.asIdeal) F₂).comp (comapLocEquiv eO w).toRingHom =
      eF.toRingHom.comp
        (algebraMap (Localization.AtPrime (comapHeightOneSpectrum eO w).asIdeal) F₁) := by
    refine IsLocalization.ringHom_ext (comapHeightOneSpectrum eO w).asIdeal.primeCompl ?_
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    change algebraMap (Localization.AtPrime w.asIdeal) F₂
      (comapLocEquiv eO w (algebraMap R₁ _ r)) = _
    rw [comapLocEquiv, IsLocalization.ringEquivOfRingEquiv_eq (comapPlace_primeCompl eO w) r,
      ← IsScalarTower.algebraMap_apply R₂ (Localization.AtPrime w.asIdeal) F₂,
      ← IsScalarTower.algebraMap_apply R₁
        (Localization.AtPrime (comapHeightOneSpectrum eO w).asIdeal) F₁, he r]
  exact DFunLike.congr_fun hhom t

private theorem localTame_zero_iff_ringEquiv
    {R₁ R₂ F₁ F₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [CommRing R₂] [IsDedekindDomain R₂]
    [Field F₁] [Algebra R₁ F₁] [IsFractionRing R₁ F₁]
    [Field F₂] [Algebra R₂ F₂] [IsFractionRing R₂ F₂]
    (eO : R₁ ≃+* R₂) (eF : F₁ ≃+* F₂)
    (he : ∀ r : R₁, algebraMap R₂ F₂ (eO r) = eF (algebraMap R₁ F₁ r))
    (w : HeightOneSpectrum R₂) (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F₁)) :
    algebraicK2LocalTameHom R₂ F₂ w (k2RingEquiv eF z) = 0 ↔
      algebraicK2LocalTameHom R₁ F₁ (comapHeightOneSpectrum eO w) z = 0 := by
  let v := comapHeightOneSpectrum eO w
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
    algebraicK2LocalTameHom_eq_symm_heightOneTameHom]
  change (quotientUnitsEquivDvrResidueUnits R₂ w).symm
      (DedekindBoundary.heightOneTameHom R₂ F₂ w
        (algebraicK2FieldAddEquivMilnor F₂
          (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map eF.toRingHom) z))) = 0 ↔
    (quotientUnitsEquivDvrResidueUnits R₁ v).symm
      (DedekindBoundary.heightOneTameHom R₁ F₁ v (algebraicK2FieldAddEquivMilnor F₁ z)) = 0
  rw [map_eq_zero_iff _ (quotientUnitsEquivDvrResidueUnits R₂ w).symm.injective,
    map_eq_zero_iff _ (quotientUnitsEquivDvrResidueUnits R₁ v).symm.injective,
    algebraicK2FieldAddEquivMilnor_map, DedekindBoundary.heightOneTameHom_def,
    DedekindBoundary.heightOneTameHom_def,
    milnorKTameHom_ringEquiv (comapLocEquiv eO w) eF (comapLocEquiv_algebraMap eO eF he w)]
  let eResLoc :=
    (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv (comapLocEquiv eO w)).toMulEquiv).toAdditive
  exact map_eq_zero_iff eResLoc eResLoc.injective

private def tameKernelRingEquiv
    {R₁ R₂ F₁ F₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [CommRing R₂] [IsDedekindDomain R₂]
    [Field F₁] [Algebra R₁ F₁] [IsFractionRing R₁ F₁]
    [Field F₂] [Algebra R₂ F₂] [IsFractionRing R₂ F₂]
    (eO : R₁ ≃+* R₂) (eF : F₁ ≃+* F₂)
    (he : ∀ r : R₁, algebraMap R₂ F₂ (eO r) = eF (algebraMap R₁ F₁ r)) :
    algebraicK2TameKernel R₁ F₁ ≃+ algebraicK2TameKernel R₂ F₂ where
  toFun y := ⟨k2RingEquiv eF y.1, mem_algebraicK2TameKernel_iff.mpr fun w ↦
    (localTame_zero_iff_ringEquiv eO eF he w y.1).mpr (mem_algebraicK2TameKernel_iff.mp y.2 _)⟩
  invFun x := ⟨(k2RingEquiv eF).symm x.1, mem_algebraicK2TameKernel_iff.mpr fun v ↦ by
    let w := comapHeightOneSpectrum eO.symm v
    have hvw : comapHeightOneSpectrum eO w = v := by
      ext r
      rw [comapHeightOneSpectrum_asIdeal, Ideal.mem_comap, comapHeightOneSpectrum_asIdeal,
        Ideal.mem_comap]
      simp [RingEquiv.toRingHom_eq_coe]
    rw [← hvw]
    refine (localTame_zero_iff_ringEquiv eO eF he w ((k2RingEquiv eF).symm x.1)).mp ?_
    rw [(k2RingEquiv eF).apply_symm_apply]
    exact mem_algebraicK2TameKernel_iff.mp x.2 w⟩
  left_inv y := Subtype.ext ((k2RingEquiv eF).symm_apply_apply y.1)
  right_inv x := Subtype.ext ((k2RingEquiv eF).apply_symm_apply x.1)
  map_add' y₁ y₂ := Subtype.ext (map_add (k2RingEquiv eF) y₁.1 y₂.1)

private theorem base_tame_descent
    (hBass : ∀ (R : Type u) [CommRing R] [IsDedekindDomain R], HasBassStab R)
    (hBase : ∀ (F₀ : Type) [Field F₀] [NumberField F₀], HasBassStab (𝓞 F₀) →
      IsTameExact (𝓞 F₀) F₀ ∅ ∧ ∀ y : algebraicK2TameKernel (𝓞 F₀) F₀,
        y ∈ addTorsionSubgroup (algebraicK2TameKernel (𝓞 F₀) F₀))
    (F : Type u) [Field F] [NumberField F] :
    IsTameExact (𝓞 F) F ∅ ∧ ∀ x : algebraicK2TameKernel (𝓞 F) F,
      x ∈ addTorsionSubgroup (algebraicK2TameKernel (𝓞 F) F) := by
  have _ : Small.{0} F := small_of_injective (Module.finBasis ℚ F).repr.injective
  let F₀ : Type := Shrink.{0} F
  let eFAlg : F₀ ≃ₐ[ℚ] F := Shrink.algEquiv ℚ F
  let eF : F₀ ≃+* F := eFAlg.toRingEquiv
  have _ : FiniteDimensional ℚ F₀ := Module.Finite.equiv eFAlg.symm.toLinearEquiv
  have _ : CharZero F₀ := ⟨fun a b hab ↦ Nat.cast_injective (R := F) <| by
    rw [← map_natCast eF.toRingHom a, ← map_natCast eF.toRingHom b, hab]⟩
  have _ : NumberField F₀ := {}
  let eO : 𝓞 F₀ ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv eF
  have heOF : ∀ r : 𝓞 F₀, algebraMap (𝓞 F) F (eO r) = eF (algebraMap (𝓞 F₀) F₀ r) := fun _ ↦ rfl
  have hBass₀ : HasBassStab (𝓞 F₀) := by
    rw [hasBassStab_iff]; intro a b c htop₀
    have h1₀ : (1 : 𝓞 F₀) ∈ Ideal.span ({a, b, c} : Set (𝓞 F₀)) := by rw [htop₀]; trivial
    have htopF : Ideal.span ({eO a, eO b, eO c} : Set (𝓞 F)) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hmap := Ideal.mem_map_of_mem eO.toRingHom h1₀
      rw [Ideal.map_span, map_one, show eO.toRingHom '' ({a, b, c} : Set (𝓞 F₀)) =
        {eO a, eO b, eO c} by ext x; simp] at hmap; exact hmap
    obtain ⟨s', t', hstF⟩ := hBass (𝓞 F) (eO a) (eO b) (eO c) htopF
    refine ⟨eO.symm s', eO.symm t', ?_⟩
    rw [Ideal.eq_top_iff_one]
    have h1F : (1 : 𝓞 F) ∈ Ideal.span ({eO a + s' * eO c, eO b + t' * eO c} : Set (𝓞 F)) := by
      rw [hstF]; trivial
    have hmap := Ideal.mem_map_of_mem eO.symm.toRingHom h1F
    rw [Ideal.map_span, map_one] at hmap
    have hset : eO.symm.toRingHom '' ({eO a + s' * eO c, eO b + t' * eO c} : Set (𝓞 F)) =
        {a + eO.symm s' * c, b + eO.symm t' * c} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul,
        eO.symm_apply_apply, eq_comm]
    rwa [hset] at hmap
  obtain ⟨hEx₀, hTor₀⟩ := hBase F₀ hBass₀
  let eTK := tameKernelRingEquiv eO eF heOF
  have hSq : ∀ z₀ : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)),
      eTK (intTameHom (𝓞 F₀) F₀ z₀) = intTameHom (𝓞 F) F (k2RingEquiv eO z₀) := fun z₀ ↦ by
    apply Subtype.ext
    have hring : eF.toRingHom.comp (algebraMap (𝓞 F₀) F₀) =
        (algebraMap (𝓞 F) F).comp eO.toRingHom := RingHom.ext fun r ↦ (heOF r).symm
    change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map eF.toRingHom
        (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap (𝓞 F₀) F₀) (Additive.toMul z₀))) =
      Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap (𝓞 F) F)
        (PaperLib.Algebra.KTheory.AlgebraicK2.map eO.toRingHom (Additive.toMul z₀)))
    rw [AlgebraicK2.map_map, AlgebraicK2.map_map, hring]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isTameExact_empty_iff_bijective]
    have hBij₀ := (isTameExact_empty_iff_bijective (𝓞 F₀) F₀).mp hEx₀
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have h₁ := hSq ((k2RingEquiv eO).symm x₁); have h₂ := hSq ((k2RingEquiv eO).symm x₂)
      rw [(k2RingEquiv eO).apply_symm_apply] at h₁ h₂
      exact (k2RingEquiv eO).symm.injective (hBij₀.1 (eTK.injective ((h₁.trans hx).trans h₂.symm)))
    · obtain ⟨z₀, hz₀⟩ := hBij₀.2 (eTK.symm y)
      exact ⟨k2RingEquiv eO z₀, by rw [← hSq z₀, hz₀, eTK.apply_symm_apply]⟩
  · obtain ⟨n, hn, hy⟩ := hTor₀ (eTK.symm x)
    rw [mem_addTorsionSubgroup_iff]; refine ⟨n, hn, ?_⟩
    have hmap := congrArg eTK hy; rwa [map_nsmul, eTK.apply_symm_apply, map_zero] at hmap

/-- **Universe-Polymorphic Tame-Kernel Torsion Descent (`Type 0 → Type u`)**: lifts Quillen tame
localization exactness `hTame` and Garland congruence bar-homology torsionness `hGarland` from base
universe `Type 0` to `IsTameExact (𝓞 F) F ∅` and elementwise torsionness of
`algebraicK2TameKernel (𝓞 F) F` for every `F : Type u` (`\label{thm:bms-ikt-tame}`). -/
theorem tameKernel_torsion_of_tame_and_garland
    (hTame : ∀ (F₀ : Type) [Field F₀] [NumberField F₀], IsTameExact (𝓞 F₀) F₀ ∅)
    (hGarland :
      ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}, 12 ≤ N →
        ∀ c : BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))),
          c ∈ addTorsionSubgroup
            (BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀)))))
    (F : Type u) [Field F] [NumberField F] :
    IsTameExact (𝓞 F) F ∅ ∧
      ∀ x : QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F,
        x ∈ addTorsionSubgroup (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) := by
  refine base_tame_descent
    (fun R _ _ ↦ DedekindRowReduction.bass_stable_two R)
    (fun F₀ _ _ _ ↦ ?_) F
  have hEx₀ : IsTameExact (𝓞 F₀) F₀ ∅ := hTame F₀
  refine ⟨hEx₀, fun y ↦ ?_⟩
  let eQ := quillenTameEquiv hEx₀
  let z₀ : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) := eQ.symm y
  obtain ⟨N, hN12, k, hk⟩ :=
    PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift.exists_rank_tameKer_lift
      (𝓞 F₀) 12 z₀
  let φ := PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift.tameKerMap N (𝓞 F₀)
  have hConj :=
    PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift.tameKerMap_conj_invariant N (𝓞 F₀)
  obtain ⟨ψ, hRange⟩ :=
    PaperLib.Algebra.KTheory.GarlandSiegel.SchurHopfLift.exists_barHom_extension
      (𝓞 F₀) (by omega : 3 ≤ N) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))) φ hConj
  obtain ⟨cBar, hcBar⟩ := hRange k
  let H := (pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))
  have hFinIdx : H.FiniteIndex :=
    (PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion.finiteIndex_pureCongThree F₀ N).2
  have hcTor :=
    PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion.addTorsionSubgroup_of_finiteIndex
      (elemSubgroup N (𝓞 F₀)) H hFinIdx (hGarland F₀ hN12) cBar
  rw [mem_addTorsionSubgroup_iff] at hcTor ⊢
  obtain ⟨m, hm, hmc⟩ := hcTor
  refine ⟨m, hm, ?_⟩
  have hz_eq : ψ cBar = z₀ := hcBar.trans hk
  have hy_eq : eQ (ψ cBar) = y := by
    rw [hz_eq]
    exact eQ.apply_symm_apply y
  rw [← hy_eq, ← map_nsmul eQ, ← map_nsmul ψ, hmc, map_zero, map_zero]

/-- **Integral $K_2(\mathcal{O}_{F_0})$ Finiteness, Discriminant Bound, and Odd-Prime Étale Chern
Map**: establishes from Quillen tame localization exactness `hTame` and Garland congruence
bar-homology torsionness `hGarland` finiteness of `PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)`,
the explicit
weight-`2` single-exponential discriminant bound on `Real.log |K_2(𝓞 F₀)|`, and `HasFactorialCoker
4`
étale Chern homomorphisms across all odd primes `r ≠ 2` (`\label{thm:bms-ikt-main}`). -/
theorem integral_k2_finite_and_oddPrime_chern
    (hTame : ∀ (F₀ : Type) [Field F₀] [NumberField F₀], IsTameExact (𝓞 F₀) F₀ ∅)
    (hGarland :
      ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ}, 12 ≤ N →
        ∀ c : BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))),
          c ∈ addTorsionSubgroup
            (BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀)))))
    (F₀ : Type) [Field F₀] [NumberField F₀] :
    Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) ∧
      Real.log (Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) : ℝ) ≤
        Real.exp ((96 * (6 : ℝ) ^ 6) * ((Module.finrank ℚ F₀ * 2 : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) ∧
      ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 →
        ∃ ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) →+ MinLocusPadicH2 F₀ r 2,
          HasFactorialCoker 4 ch := by
  have hTorCong := hGarland F₀ (le_refl 12)
  have hTorSL :=
    (SpecialLinearTorsion.specialLinear_groupH2_torsion_of_congElem
      F₀ (by omega : 4 ≤ 12) hTorCong).2.2
  obtain ⟨hFinTorSL, hLogTorSL12⟩ := SpecialLinearHomology.specialLinear_voronoi_torsion_cap F₀
  rw [exp_discr_twelve_eq_two F₀ 96 6] at hLogTorSL12
  obtain ⟨π, hSurjπ⟩ := exists_surjective_slTwelveH2_to_algebraicK2 F₀
  obtain ⟨_, hFinAddK2, _, hLogLeTor⟩ :=
    SpecialLinearTorsion.finite_and_log_le_of_surjective_torsion_source
      hFinTorSL hTorSL hSurjπ
  have hFinK2 : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) :=
    @Finite.of_equiv _ _ hFinAddK2 Additive.toMul
  have hCardEq :
      Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) =
        Nat.card (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀))) :=
    Nat.card_congr Additive.ofMul
  have hLogK2 :
      Real.log (Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F₀)) : ℝ) ≤
        Real.exp ((96 * (6 : ℝ) ^ 6) * ((Module.finrank ℚ F₀ * 2 : ℕ) : ℝ) ^ 6 *
          Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ))) := by
    rw [hCardEq]
    exact hLogLeTor.trans hLogTorSL12
  refine ⟨hFinK2, hLogK2, fun r _ hr2 ↦ ?_⟩
  obtain ⟨_, ch, _, hCoker⟩ :=
    oddPrime_weightTwo_chern_of_isTameExact F₀ hFinK2 (hTame F₀) r hr2
  exact ⟨ch, hCoker⟩

/-! ### 4. Closed Ground Realization over `ℚ` -/

/-- Closed `0`-binder ground witness over `ℚ` exercising `exp_discr_twelve_eq_two`,
`exists_surjective_slTwelveH2_to_algebraicK2 ℚ`, and `Finite (PaperLib.Algebra.KTheory.AlgebraicK2
(𝓞 ℚ))`
(`\label{prop:bms-ikt-ground}`). -/
theorem ground_integral_k2_torsion :
    Real.exp (2 * ((Module.finrank ℚ ℚ * 12 : ℕ) : ℝ) ^ 3 *
        Real.log (2 * ((NumberField.discr ℚ).natAbs : ℝ))) =
      Real.exp ((2 * (6 : ℝ) ^ 3) * ((Module.finrank ℚ ℚ * 2 : ℕ) : ℝ) ^ 3 *
        Real.log (2 * ((NumberField.discr ℚ).natAbs : ℝ))) ∧
      (∃ π :
          groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 12) (𝓞 ℚ)) ℤ) 2 →+
            Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ)),
        Function.Surjective π) ∧
      Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ)) := by
  have hFinTameQ : Finite (QuillenChernSurjection.algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    Nat.finite_of_card_ne_zero (by
      rw [(QuillenChernSurjection.oddPrime_subsingleton_rat_tameKernel_completions
        3 (by norm_num) 1).1]
      norm_num)
  have hFinK2Q : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 ℚ)) :=
    (finite_card_fg_of_isTameExact isTameExact_ratInt_empty).1.mpr hFinTameQ
  exact ⟨exp_discr_twelve_eq_two ℚ 2 3, exists_surjective_slTwelveH2_to_algebraicK2 ℚ, hFinK2Q⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.IntegralK2Torsion

end
