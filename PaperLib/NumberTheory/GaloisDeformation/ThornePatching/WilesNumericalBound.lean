/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra
public import PaperLib.NumberTheory.ModularityLifting.Patching
public import PaperLib.RingTheory.Gorenstein.WiebeMatrix
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Kaehler.Conormal
import PaperLib.NumberTheory.ModularityLifting.DiamondPatching.PowerSeriesAugmentation
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
/-!
# Wiles–Lenstra–Diamond Numerical Criterion for Complete Intersections
Proves the Wiles–Lenstra–Diamond numerical and Fitting criteria over complete DVRs: conormal
isomorphism `Φ_R ≃ I_R/I_R²`, congruence module `C_0(T) ≃ 𝒪/η_T`, Wiebe socle descent, coset prime
avoidance, Lenstra complete-intersection approximation, and concrete `ℤ_[ℓ]` realization/sharpness.
-/
public section
noncomputable section
namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.WilesNumericalBound
universe u
open scoped BigOperators TensorProduct Pointwise Matrix nonZeroDivisors
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra
open NumberTheory.ModularityLifting.PowerSeriesAugmentation
open MvPowerSeries (C X coeff constantCoeff)
open IsLocalRing (maximalIdeal residue)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem lift liftₐ mkₐ)
open RingTheory.Sequence (IsRegular IsWeaklyRegular)
section KaehlerCotangent
variable {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T]
/-- Conormal isomorphism `I_π / I_π² ≃ₗ[𝒪] (𝒪 ⊗[R] Ω[R⁄𝒪])` for an augmented `𝒪`-algebra `R`. -/
@[expose] def augCotangentEquivKaehlerTensor [Algebra R 𝒪] [IsScalarTower 𝒪 R 𝒪] :
    (heckeAugIdeal (IsScalarTower.toAlgHom 𝒪 R 𝒪)).Cotangent ≃ₗ[𝒪] (𝒪 ⊗[R] Ω[R⁄𝒪]) :=
  LinearEquiv.ofBijective ((KaehlerDifferential.kerCotangentToTensor 𝒪 R 𝒪).restrictScalars 𝒪) <|
    KaehlerDifferential.kerCotangentToTensor_bijective_of_formallyEtale (R := 𝒪) (P := R) (S := 𝒪)
      fun a ↦ ⟨algebraMap 𝒪 R a, by simp [← IsScalarTower.algebraMap_apply]⟩
/-- Evaluation of `augCotangentEquivKaehlerTensor` on `Ideal.toCotangent`. -/
@[simp] theorem augCotangentEquivKaehlerTensor_toCotangent [Algebra R 𝒪] [IsScalarTower 𝒪 R 𝒪]
    (x : heckeAugIdeal (IsScalarTower.toAlgHom 𝒪 R 𝒪)) :
    augCotangentEquivKaehlerTensor ((heckeAugIdeal (IsScalarTower.toAlgHom 𝒪 R 𝒪)).toCotangent x) =
      (1 : 𝒪) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R x.1 := rfl
/-- Functorial `𝒪`-linear map `I_{π_T ∘ φ} / I_{π_T ∘ φ}² →ₗ[𝒪] I_{π_T} / I_{π_T}²`. -/
@[expose] def augCotangentMap (φ : R →ₐ[𝒪] T) (π_T : T →ₐ[𝒪] 𝒪) :
    (heckeAugIdeal (π_T.comp φ)).Cotangent →ₗ[𝒪] (heckeAugIdeal π_T).Cotangent :=
  let I_R := heckeAugIdeal (π_T.comp φ); let I_T := heckeAugIdeal π_T
  Submodule.liftQ ((I_R • ⊤ : Submodule R I_R).restrictScalars 𝒪)
    ((I_T.toCotangent.restrictScalars 𝒪).comp
      ({ toFun := fun x ↦ ⟨φ x.1, x.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _),
         map_smul' := fun a _ ↦ Subtype.ext (map_smul φ a _) } : I_R →ₗ[𝒪] I_T)) fun z hz ↦ by
      rw [Submodule.restrictScalars_mem] at hz; rw [LinearMap.mem_ker]
      refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_)
        (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      change I_T.toCotangent ⟨φ (r * y.1), _⟩ = 0; rw [Ideal.toCotangent_eq_zero]
      change φ (r * y.1) ∈ I_T ^ 2; rw [map_mul, pow_two]; exact Ideal.mul_mem_mul hr y.2
/-- Evaluation of `augCotangentMap` on `Ideal.toCotangent`. -/
@[simp] theorem augCotangentMap_toCotangent (φ : R →ₐ[𝒪] T) (π_T : T →ₐ[𝒪] 𝒪)
    (x : heckeAugIdeal (π_T.comp φ)) :
    augCotangentMap φ π_T ((heckeAugIdeal (π_T.comp φ)).toCotangent x) =
      (heckeAugIdeal π_T).toCotangent ⟨φ x.1, x.2⟩ := rfl
/-- Surjectivity of `φ : R ↠ T` implies surjectivity of `augCotangentMap φ π_T`. -/
theorem augCotangentMap_surjective {φ : R →ₐ[𝒪] T} (hφ : Function.Surjective φ)
    (π_T : T →ₐ[𝒪] 𝒪) : Function.Surjective (augCotangentMap φ π_T) := fun y ↦ by
  obtain ⟨u, rfl⟩ := (heckeAugIdeal π_T).toCotangent_surjective y; obtain ⟨r, hr⟩ := hφ u.1
  exact ⟨(heckeAugIdeal (π_T.comp φ)).toCotangent ⟨r, by change π_T (φ r) = 0; rw [hr]; exact u.2⟩,
    congrArg (heckeAugIdeal π_T).toCotangent (Subtype.ext hr)⟩
/-- For surjective `φ : R ↠ T`, `augCotangentMap φ π_T` is injective iff `ker φ ≤ I_R²`. -/
theorem ker_augCotangentMap_eq_bot_iff {φ : R →ₐ[𝒪] T} (hφ : Function.Surjective φ)
    (π_T : T →ₐ[𝒪] 𝒪) :
    LinearMap.ker (augCotangentMap φ π_T) = ⊥ ↔
      RingHom.ker φ.toRingHom ≤ heckeAugIdeal (π_T.comp φ) ^ 2 := by
  let I_R := heckeAugIdeal (π_T.comp φ); let I_T := heckeAugIdeal π_T; constructor
  · intro hker r hr; have hφr : φ r = 0 := hr
    exact (I_R.toCotangent_eq_zero ⟨r, by change π_T (φ r) = 0; rw [hφr, map_zero]⟩).mp <| by
      rw [← Submodule.mem_bot 𝒪, ← hker, LinearMap.mem_ker, augCotangentMap_toCotangent,
        Ideal.toCotangent_eq_zero]; change φ r ∈ I_T ^ 2; rw [hφr]; exact zero_mem _
  · intro hle; rw [Submodule.eq_bot_iff]; intro x hx
    obtain ⟨u, rfl⟩ := I_R.toCotangent_surjective x
    rw [LinearMap.mem_ker, augCotangentMap_toCotangent, Ideal.toCotangent_eq_zero] at hx
    have hmap_I : I_R.map φ.toRingHom = I_T := le_antisymm
      (Ideal.map_le_iff_le_comap.mpr fun _ h ↦ h)
      fun t ht ↦ by obtain ⟨r, rfl⟩ := hφ t; exact Ideal.mem_map_of_mem φ.toRingHom ht
    obtain ⟨w, hw, hwu⟩ := (Ideal.mem_map_iff_of_surjective φ.toRingHom hφ).mp
      (show φ u.1 ∈ (I_R ^ 2).map φ.toRingHom by rwa [Ideal.map_pow, hmap_I])
    exact (I_R.toCotangent_eq_zero u).mpr <| (sub_add_cancel u.1 w) ▸ Ideal.add_mem _ (hle (by
      change φ (u.1 - w) = 0; rw [map_sub, show φ w = φ u.1 from hwu, sub_self])) hw
end KaehlerCotangent
section CongruenceModuleSection
variable {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T]
/-- The congruence module `C_0(T) = T / (I_π + Ann_T(I_π))` attached to `(T, π)`. -/
abbrev CongruenceModule (π : T →ₐ[𝒪] 𝒪) := T ⧸ (heckeAugIdeal π ⊔ (heckeAugIdeal π).annihilator)
/-- Canonical `𝒪`-algebra isomorphism `CongruenceModule π ≃ₐ[𝒪] (𝒪 ⧸ η_T)`. -/
@[expose] def congruenceModuleEquivQuotEta (π : T →ₐ[𝒪] 𝒪) :
    CongruenceModule π ≃ₐ[𝒪] (𝒪 ⧸ hidaCongruenceIdeal π) := by
  let q := (mkₐ 𝒪 (hidaCongruenceIdeal π)).comp π
  have hπ_surj : Function.Surjective π := fun a ↦ ⟨algebraMap 𝒪 T a, π.commutes a⟩
  have hker : RingHom.ker q.toRingHom = heckeAugIdeal π ⊔ (heckeAugIdeal π).annihilator := by
    ext t; change mk (hidaCongruenceIdeal π) (π t) = 0 ↔ _
    rw [eq_zero_iff_mem, hidaCongruenceIdeal_eq_map,
      Ideal.mem_map_iff_of_surjective π.toRingHom hπ_surj]; constructor
    · rintro ⟨a, ha, hat⟩; exact (sub_add_cancel t a) ▸ Submodule.add_mem_sup
        (by change π (t - a) = 0; rw [map_sub, show π a = π t from hat, sub_self]) ha
    · intro ht; obtain ⟨i, hi, a, ha, rfl⟩ := Submodule.mem_sup.mp ht
      exact ⟨a, ha, by change π a = π (i + a); rw [map_add, show π i = 0 from hi, zero_add]⟩
  exact (Ideal.quotientEquivAlgOfEq 𝒪 hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (mk_surjective.comp hπ_surj))
/-- Evaluation of `congruenceModuleEquivQuotEta` on a quotient class. -/
theorem congruenceModuleEquivQuotEta_mk (π : T →ₐ[𝒪] 𝒪) (t : T) :
    congruenceModuleEquivQuotEta π (mk (heckeAugIdeal π ⊔ (heckeAugIdeal π).annihilator) t) =
      mk (hidaCongruenceIdeal π) (π t) := rfl
/-- Over any commutative ring `𝒪`, `Fitt_0(CongruenceModule π) = hidaCongruenceIdeal π`. -/
theorem fittingIdeal_zero_congruenceModule (π : T →ₐ[𝒪] 𝒪) [Module.Finite 𝒪 (CongruenceModule π)] :
    TauCeti.fittingIdeal 𝒪 (CongruenceModule π) 0 = hidaCongruenceIdeal π := by
  rw [TauCeti.fittingIdeal_congr (congruenceModuleEquivQuotEta π).toLinearEquiv 0,
    TauCeti.fittingIdeal_quotient_zero]
/-- Along surjective `φ : R ↠ T`, `hidaCongruenceIdeal (π_T.comp φ) ≤ hidaCongruenceIdeal π_T`. -/
theorem hidaCongruenceIdeal_le_of_surjective {φ : R →ₐ[𝒪] T} (hφ : Function.Surjective φ)
    (π_T : T →ₐ[𝒪] 𝒪) : hidaCongruenceIdeal (π_T.comp φ) ≤ hidaCongruenceIdeal π_T := by
  rw [hidaCongruenceIdeal_eq_map, hidaCongruenceIdeal_eq_map, Ideal.map_le_iff_le_comap]; intro r hr
  refine Ideal.mem_map_of_mem π_T.toRingHom (Submodule.mem_annihilator.mpr fun t ht ↦ ?_)
  obtain ⟨s, rfl⟩ := hφ t; change φ r * φ s = 0; rw [← map_mul]
  simpa only [smul_eq_mul, map_zero] using congrArg φ (Submodule.mem_annihilator.mp hr s ht)
/-- For torsion-free `T` over a domain `𝒪` with `η_T ≠ ⊥`, `I_π ⊓ Ann_T(I_π) = ⊥`. -/
theorem heckeAugIdeal_inf_annihilator_eq_bot [IsDomain 𝒪] [Module.IsTorsionFree 𝒪 T]
    (π : T →ₐ[𝒪] 𝒪) (hη : hidaCongruenceIdeal π ≠ ⊥) :
    heckeAugIdeal π ⊓ (heckeAugIdeal π).annihilator = ⊥ := by
  obtain ⟨a, ha_ann, hπa⟩ : ∃ a ∈ (heckeAugIdeal π).annihilator, π a ≠ 0 := by_contra fun h ↦ by
    push Not at h
    exact hη (by rw [hidaCongruenceIdeal_eq_map, Ideal.map_eq_bot_iff_le_ker]; exact h)
  rw [eq_bot_iff]; intro z hz; rw [Ideal.mem_bot]
  have haz : a * z = 0 := by
    simpa only [smul_eq_mul] using Submodule.mem_annihilator.mp ha_ann z hz.1
  have hdiff : (a - algebraMap 𝒪 T (π a)) * z = 0 := by
    simpa only [smul_eq_mul, mul_comm] using Submodule.mem_annihilator.mp hz.2 _ (by
      change π (a - algebraMap 𝒪 T (π a)) = 0
      rw [map_sub, π.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
  exact (IsRegular.of_ne_zero hπa).isSMulRegular ((show π a • z = 0 by
    rw [Algebra.smul_def]; linear_combination haz - hdiff).trans (smul_zero _).symm)
/-- Over a domain `𝒪` with `[Module.IsTorsionFree 𝒪 T]` and `η_T ≠ ⊥`, `Ann_T(I_π) ≃ₗ[𝒪] η_T`. -/
def annihilatorEquivHidaCongruence [IsDomain 𝒪] [Module.IsTorsionFree 𝒪 T]
    (π : T →ₐ[𝒪] 𝒪) (hη : hidaCongruenceIdeal π ≠ ⊥) :
    ((heckeAugIdeal π).annihilator.restrictScalars 𝒪) ≃ₗ[𝒪]
      (hidaCongruenceIdeal π : Submodule 𝒪 𝒪) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨π x.1, Ideal.mem_map_of_mem π.toRingHom x.2⟩
       map_add' := fun _ _ ↦ Subtype.ext (map_add π _ _)
       map_smul' := fun a _ ↦ Subtype.ext (map_smul π a _) } :
      ((heckeAugIdeal π).annihilator.restrictScalars 𝒪) →ₗ[𝒪] _)
    ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <| Ideal.mem_bot.mp <|
      heckeAugIdeal_inf_annihilator_eq_bot π hη ▸
        ⟨by change π (x.1 - y.1) = 0; rw [map_sub]
            exact sub_eq_zero.mpr (congrArg Subtype.val hxy),
          Ideal.sub_mem _ x.2 y.2⟩, fun b ↦ by
      obtain ⟨t, ht, hπt⟩ := (Ideal.mem_map_iff_of_surjective π.toRingHom
        (fun a ↦ ⟨algebraMap 𝒪 T a, π.commutes a⟩)).mp b.2; exact ⟨⟨t, ht⟩, Subtype.ext hπt⟩⟩
/-- Over a domain `𝒪`, any `t₀ ∈ Ann_T(I_π)` with `(π t₀) = η_T ≠ ⊥` is primitive (`t₀ ∉ ϖ T`). -/
theorem annihilator_not_mem_uniformizer_smul [IsDomain 𝒪] [Module.IsTorsionFree 𝒪 T]
    (π : T →ₐ[𝒪] 𝒪) (hη : hidaCongruenceIdeal π ≠ ⊥)
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {t₀ : T} (ht₀ : t₀ ∈ (heckeAugIdeal π).annihilator)
    (hgen : Ideal.span {π t₀} = hidaCongruenceIdeal π) : ¬ (∃ t : T, t₀ = ϖ • t) := by
  rintro ⟨t, rfl⟩
  have ht_ann : t ∈ (heckeAugIdeal π).annihilator := Submodule.mem_annihilator.mpr fun x hx ↦
    (IsRegular.of_ne_zero hϖ.ne_zero).isSMulRegular <| (show ϖ • (t • x) = 0 by
      have h1 : (ϖ • t) * x = 0 := Submodule.mem_annihilator.mp ht₀ x hx
      rwa [Algebra.smul_def, mul_assoc, ← Algebra.smul_def] at h1).trans (smul_zero ϖ).symm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (show π t ∈ Ideal.span {ϖ * π t} by
    rw [← smul_eq_mul, ← map_smul, hgen, hidaCongruenceIdeal_eq_map]
    exact Ideal.mem_map_of_mem π.toRingHom ht_ann)
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ (a := π t) (fun h0 ↦ hη <| by
    rw [← hgen, map_smul, smul_eq_mul, h0, mul_zero, Ideal.span_singleton_zero])
    (by linear_combination -hu)⟩)
end CongruenceModuleSection
section PresentedCompleteIntersection
variable {𝒪 : Type*} [CommRing 𝒪]
/-- Jacobian linear-part matrix `(∂f_i / ∂X_j(0))_{j, i}` of `c` power series in `c` variables. -/
@[expose] def powerSeriesJacobianMatrix {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪) :
    Matrix (Fin c) (Fin c) 𝒪 := Matrix.of fun j i ↦ coeff (Finsupp.single j 1) (f i)
private theorem ofList_ofFn_eq_span {R : Type*} [CommRing R] {c : ℕ} (f : Fin c → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
  rw [Ideal.ofList]; congr 1; ext; simp
private def coordDivX {R : Type*} [CommRing R] {c : ℕ} (j : Fin c) (g : MvPowerSeries (Fin c) R) :
    MvPowerSeries (Fin c) R := (exists_eq_C_constantCoeff_add_sum_X_mul g).choose j
private theorem eq_C_add_sum_coordDivX {R : Type*} [CommRing R] {c : ℕ}
    (g : MvPowerSeries (Fin c) R) : g = C (constantCoeff g) + ∑ j : Fin c, coordDivX j g * X j := by
  simpa only [coordDivX, mul_comm (X _)] using
    (exists_eq_C_constantCoeff_add_sum_X_mul g).choose_spec
private theorem eq_sum_coordDivX {R : Type*} [CommRing R] {c : ℕ} {g : MvPowerSeries (Fin c) R}
    (hg : constantCoeff g = 0) : g = ∑ j : Fin c, coordDivX j g * X j := by
  have h := eq_C_add_sum_coordDivX g; rwa [hg, map_zero, zero_add] at h
private theorem coeff_single_one_mul_X {R : Type*} [CommRing R] {c : ℕ}
    (u : MvPowerSeries (Fin c) R) (j k : Fin c) :
    coeff (Finsupp.single k 1) (u * X j) = if j = k then constantCoeff u else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one]
  rcases eq_or_ne j k with rfl | hjk
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [ite_eq_right, ite_eq_right hjk]; intro hle
    have h1 := hle j; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjk] at h1; omega
private theorem constantCoeff_coordDivX {R : Type*} [CommRing R] {c : ℕ} (j : Fin c)
    (g : MvPowerSeries (Fin c) R) :
    constantCoeff (coordDivX j g) = coeff (Finsupp.single j 1) g := by
  conv_rhs => rw [eq_C_add_sum_coordDivX g]
  rw [map_add, MvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
    zero_add, map_sum, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [coeff_single_one_mul_X, ite_eq_right hij]) (fun h ↦ (h (Finset.mem_univ j)).elim),
    coeff_single_one_mul_X, ite_eq_left rfl]
private theorem coeff_single_one_mul_of_right_zero {R : Type*} [CommRing R] {c : ℕ}
    (u h : MvPowerSeries (Fin c) R) (hh0 : constantCoeff h = 0) (k : Fin c) :
    coeff (Finsupp.single k 1) (u * h) = constantCoeff u * coeff (Finsupp.single k 1) h := by
  conv_lhs => rw [eq_sum_coordDivX hh0, Finset.mul_sum]
  rw [map_sum, Finset.sum_eq_single k (fun j _ hjk ↦ by
    rw [← mul_assoc, coeff_single_one_mul_X, ite_eq_right hjk])
    (fun habs ↦ (habs (Finset.mem_univ k)).elim), ← mul_assoc, coeff_single_one_mul_X,
    ite_eq_left rfl, map_mul, constantCoeff_coordDivX]
private theorem coeff_linear_comb_X {R : Type*} [CommRing R] {c : ℕ} (w : Fin c → R) (k : Fin c) :
    coeff (Finsupp.single k 1) (∑ j : Fin c, C (w j) * (X j : MvPowerSeries (Fin c) R)) = w k := by
  rw [map_sum, Finset.sum_eq_single k (fun j _ hjk ↦ by
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_X,
      ite_eq_right (fun hkj ↦ hjk hkj.symm), mul_zero]) (fun h ↦ (h (Finset.mem_univ k)).elim),
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_self_X, mul_one]
private theorem aug_apply_surj_eq_constantCoeff {R : Type*} [CommRing R] [Algebra 𝒪 R] {c : ℕ}
    (q : MvPowerSeries (Fin c) 𝒪 →ₐ[𝒪] R) (π : R →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π (q (X j)) = 0) (g : MvPowerSeries (Fin c) 𝒪) :
    π (q g) = constantCoeff g := by
  conv_lhs => rw [eq_C_add_sum_coordDivX g]
  rw [map_add, map_add, map_sum, map_sum, show π (q (C (constantCoeff g))) = constantCoeff g
      from by change π (q (algebraMap 𝒪 _ _)) = _; rw [q.commutes, π.commutes]; rfl,
    Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, map_mul, hπX j, mul_zero], add_zero]
private theorem mem_augIdeal_sq_of_linPart_eq_zero {R : Type*} [CommRing R] [Algebra 𝒪 R] {c : ℕ}
    (q : MvPowerSeries (Fin c) 𝒪 →ₐ[𝒪] R) (π : R →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π (q (X j)) = 0) {d : MvPowerSeries (Fin c) 𝒪} (hd0 : constantCoeff d = 0)
    (hdlin : ∀ j : Fin c, coeff (Finsupp.single j 1) d = 0) : q d ∈ heckeAugIdeal π ^ 2 := by
  rw [eq_sum_coordDivX hd0, map_sum, pow_two]
  exact Ideal.sum_mem _ fun j _ ↦ by
    rw [map_mul]; refine Ideal.mul_mem_mul ?_ (hπX j); change π (q (coordDivX j d)) = 0
    rw [aug_apply_surj_eq_constantCoeff q π hπX, constantCoeff_coordDivX]; exact hdlin j
/-- Surjective `q : 𝒪⟦X⟧ ↠ R` gives `I_π / I_π² ≃ₗ[𝒪] (Fin c → 𝒪) / lin(ker q)`. -/
def augCotangentEquivQuotLinPart {R : Type*} [CommRing R] [Algebra 𝒪 R] {c : ℕ}
    (q : MvPowerSeries (Fin c) 𝒪 →ₐ[𝒪] R) (hq : Function.Surjective q)
    (π : R →ₐ[𝒪] 𝒪) (hπX : ∀ j : Fin c, π (q (X j)) = 0) : (heckeAugIdeal π).Cotangent ≃ₗ[𝒪]
      ((Fin c → 𝒪) ⧸ ((RingHom.ker q.toRingHom).restrictScalars 𝒪).map
        (LinearMap.pi fun j : Fin c ↦ coeff (Finsupp.single j 1))) := by
  let S := MvPowerSeries (Fin c) 𝒪; let K := RingHom.ker q.toRingHom
  let I := heckeAugIdeal π
  let linPart : S →ₗ[𝒪] (Fin c → 𝒪) := LinearMap.pi fun j : Fin c ↦ coeff (Finsupp.single j 1)
  let N : Submodule 𝒪 (Fin c → 𝒪) := (K.restrictScalars 𝒪).map linPart
  let eQ := LinearMap.quotKerEquivOfSurjective q.toLinearMap hq
  let phiR : R →ₗ[𝒪] ((Fin c → 𝒪) ⧸ N) :=
    ((LinearMap.ker q.toLinearMap).liftQ (N.mkQ.comp linPart) fun g hg ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map.mpr ⟨g, show g ∈ K.restrictScalars 𝒪 from hg, rfl⟩).comp
      eQ.symm.toLinearMap
  have hphiR_q (g : S) : phiR (q g) = N.mkQ (linPart g) := by
    have hinv : eQ.symm (q g) = (LinearMap.ker q.toLinearMap).mkQ g :=
      eQ.injective (by rw [eQ.apply_symm_apply]; rfl)
    dsimp only [phiR]; rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv]; rfl
  let fwd : I.Cotangent →ₗ[𝒪] ((Fin c → 𝒪) ⧸ N) :=
    Submodule.liftQ ((I • ⊤ : Submodule R I).restrictScalars 𝒪)
      (phiR.comp (I.restrictScalars 𝒪).subtype) fun z hz ↦ by
        rw [Submodule.restrictScalars_mem] at hz; rw [LinearMap.mem_ker]
        refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_)
          (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        obtain ⟨u, rfl⟩ := hq r; obtain ⟨v, hv⟩ := hq y.1
        have hu0 : constantCoeff u = 0 := (aug_apply_surj_eq_constantCoeff q π hπX u) ▸ hr
        have hv0 : constantCoeff v = 0 :=
          (aug_apply_surj_eq_constantCoeff q π hπX v) ▸ (hv.symm ▸ y.2)
        change phiR (q u * y.1) = 0; rw [← hv, ← map_mul, hphiR_q,
          show linPart (u * v) = 0 from funext fun j ↦ by
            change coeff (Finsupp.single j 1) (u * v) = 0
            rw [coeff_single_one_mul_of_right_zero u v hv0 j, hu0, zero_mul], map_zero]
  let linComb : (Fin c → 𝒪) →ₗ[𝒪] S :=
    { toFun := fun w ↦ ∑ j : Fin c, C (w j) * X j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a w ↦ by
        rw [RingHom.id_apply, Algebra.smul_def (R := 𝒪) (A := S), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change C (a * w j) * X j = C a * (C (w j) * X j); rw [map_mul, mul_assoc] }
  have hlc0 (w : Fin c → 𝒪) : constantCoeff (linComb w) = 0 := by
    change constantCoeff (∑ j : Fin c, C (w j) * X j) = 0; rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, MvPowerSeries.constantCoeff_X, mul_zero]
  have hsub_sq (g : S) (hg0 : constantCoeff g = 0) : q (linComb (linPart g) - g) ∈ I ^ 2 :=
    mem_augIdeal_sq_of_linPart_eq_zero q π hπX (by rw [map_sub, hlc0, hg0, sub_zero])
      fun j ↦ by
        rw [map_sub]; change coeff (Finsupp.single j 1) (∑ k, C (linPart g k) * X k) - _ = 0
        rw [coeff_linear_comb_X]; exact sub_self _
  let bwd : ((Fin c → 𝒪) ⧸ N) →ₗ[𝒪] I.Cotangent := Submodule.liftQ N
    ((I.toCotangent.restrictScalars 𝒪).comp <|
      LinearMap.codRestrict (I.restrictScalars 𝒪) (q.toLinearMap.comp linComb) fun w ↦ by
        change π (q (linComb w)) = 0; rw [aug_apply_surj_eq_constantCoeff q π hπX, hlc0])
    fun w ⟨g, hg, hwg⟩ ↦ by
      subst hwg; rw [LinearMap.mem_ker]; change I.toCotangent _ = 0; rw [Ideal.toCotangent_eq_zero]
      change q (linComb (linPart g)) ∈ I ^ 2
      rw [show q (linComb (linPart g)) = q (linComb (linPart g) - g) by
        rw [map_sub, show q g = 0 from hg, sub_zero]]
      exact hsub_sq g (by
        rw [← aug_apply_surj_eq_constantCoeff q π hπX g, show q g = 0 from hg, map_zero])
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun y ↦ by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective N y; change phiR (q (linComb w)) = N.mkQ w
    rw [hphiR_q, show linPart (linComb w) = w from funext fun k ↦ coeff_linear_comb_X w k])
    (LinearMap.ext fun x ↦ ?_)
  obtain ⟨u, rfl⟩ := I.toCotangent_surjective x; obtain ⟨g, hg⟩ := hq u.1
  change bwd (phiR u.1) = I.toCotangent u; rw [← hg, hphiR_q, ← sub_eq_zero]
  change I.toCotangent _ - I.toCotangent u = 0; rw [← map_sub, Ideal.toCotangent_eq_zero]
  change q (linComb (linPart g)) - u.1 ∈ I ^ 2; rw [← hg, ← map_sub]
  exact hsub_sq g ((aug_apply_surj_eq_constantCoeff q π hπX g) ▸ (hg.symm ▸ u.2))
private def ciCotangentEquivCoker {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (π_A : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c, π_A (mk (Ideal.span (Set.range f)) (X j)) = 0) :
    (heckeAugIdeal π_A).Cotangent ≃ₗ[𝒪]
      ((Fin c → 𝒪) ⧸ LinearMap.range (powerSeriesJacobianMatrix f).mulVecLin) := by
  let J := Ideal.span (Set.range f)
  let linPart : MvPowerSeries (Fin c) 𝒪 →ₗ[𝒪] (Fin c → 𝒪) :=
    LinearMap.pi fun j : Fin c ↦ coeff (Finsupp.single j 1)
  have hJ0 : ∀ g ∈ J, constantCoeff g = 0 := fun g hg ↦
    (Ideal.span_le (I := RingHom.ker constantCoeff)).mpr (by rintro _ ⟨i, rfl⟩; exact hf0 i) hg
  have hmap : ((RingHom.ker (mkₐ 𝒪 J).toRingHom).restrictScalars 𝒪).map linPart =
      LinearMap.range (powerSeriesJacobianMatrix f).mulVecLin := by
    rw [show RingHom.ker (mkₐ 𝒪 J).toRingHom = J from Ideal.mk_ker]; refine le_antisymm ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb) (fun u x hx ih ↦ ?_) hg
      · subst hi; refine ⟨Pi.single i 1, funext fun j ↦ ?_⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
      · rw [show linPart (u • x) = constantCoeff u • linPart x from funext fun j ↦
          coeff_single_one_mul_of_right_zero u x (hJ0 x hx) j]; exact Submodule.smul_mem _ _ ih
    · rintro _ ⟨v, rfl⟩
      refine ⟨∑ i : Fin c, C (v i) * f i,
        Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩),
        funext fun j ↦ by
          change coeff (Finsupp.single j 1) (∑ i, C (v i) * f i) =
            ∑ i, powerSeriesJacobianMatrix f j i * v i
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [MvPowerSeries.coeff_C_mul, mul_comm]; rfl⟩
  exact (augCotangentEquivQuotLinPart (mkₐ 𝒪 J) mk_surjective π_A hπX).trans
    (Submodule.quotEquivOfEq _ _ hmap)
private theorem fittingIdeal_fin_zero {n : ℕ} (M : Fin n → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module 𝒪 (M i)] [∀ i, Module.Finite 𝒪 (M i)] :
    TauCeti.fittingIdeal 𝒪 (∀ i, M i) 0 = ∏ i : Fin n, TauCeti.fittingIdeal 𝒪 (M i) 0 := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top,
      TauCeti.fittingIdeal_zero_eq_top_iff]; infer_instance
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (fun i ↦ M i.succ)]
    let e : (∀ i : Fin (n + 1), M i) ≃ₗ[𝒪] M 0 × (∀ i : Fin n, M i.succ) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl), right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_prod_zero]
private theorem cramer_mem_ann_and_pi {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (π_A : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] 𝒪)
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0)
    (hπX : ∀ j : Fin c, π_A (mk (Ideal.span (Set.range f)) (X j)) = 0) :
    let J := Ideal.span (Set.range f); let δ := mk J (Matrix.of fun i j ↦ coordDivX j (f i)).det
    δ ∈ (heckeAugIdeal π_A).annihilator ∧ π_A δ = (powerSeriesJacobianMatrix f).det := by
  dsimp only; let J := Ideal.span (Set.range f)
  let B : Matrix (Fin c) (Fin c) (MvPowerSeries (Fin c) 𝒪) := Matrix.of fun i j ↦ coordDivX j (f i)
  let δ := mk J B.det; refine ⟨?_, ?_⟩
  · let BA := B.map (mk J); let xVec j := mk J (X j)
    have hBx : BA *ᵥ xVec = 0 := funext fun i ↦ by
      change ∑ j : Fin c, mk J (coordDivX j (f i)) * xVec j = 0
      rw [show (∑ j, mk J (coordDivX j (f i)) * xVec j) = mk J (f i) from by
        conv_rhs => rw [eq_sum_coordDivX (hf0 i)]
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_mul _ _ _).symm,
        eq_zero_iff_mem]; exact Ideal.subset_span ⟨i, rfl⟩
    have hδX (j : Fin c) : δ * xVec j = 0 := by
      have hadj := congr_fun (congr_arg (fun M ↦ M *ᵥ xVec) (Matrix.adjugate_mul BA)) j
      rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadj
      change (mk J B.det) * xVec j = 0; rw [RingHom.map_det]; exact hadj.symm
    rw [Submodule.mem_annihilator]; intro y hy; obtain ⟨g, rfl⟩ := mk_surjective y
    have hg0 : constantCoeff g = 0 :=
      (aug_apply_surj_eq_constantCoeff (mkₐ 𝒪 J) π_A hπX g).symm.trans hy
    rw [smul_eq_mul, eq_sum_coordDivX hg0, map_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_mul, ← mul_assoc, mul_comm δ, mul_assoc, hδX j, mul_zero]
  · change (π_A.toRingHom.comp (mk J)) B.det = _
    rw [RingHom.map_det (π_A.toRingHom.comp (mk J)) B,
      show (π_A.toRingHom.comp (mk J)).mapMatrix B =
        (powerSeriesJacobianMatrix f).transpose from Matrix.ext fun i j ↦ by
          change π_A (mkₐ 𝒪 J (coordDivX j (f i))) = coeff (Finsupp.single j 1) (f i)
          rw [aug_apply_surj_eq_constantCoeff (mkₐ 𝒪 J) π_A hπX,
            constantCoeff_coordDivX], Matrix.det_transpose]
private theorem det_le_hidaCongruence_of_surj {T : Type*} [CommRing T] [Algebra 𝒪 T] {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪) (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0)
    (ψ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] T)
    (hψ : Function.Surjective ψ) (π_T : T →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π_T (ψ (mk (Ideal.span (Set.range f)) (X j))) = 0) :
    Ideal.span {(powerSeriesJacobianMatrix f).det} ≤ hidaCongruenceIdeal π_T := by
  obtain ⟨hδ_ann, hπδ⟩ := cramer_mem_ann_and_pi f (π_T.comp ψ) hf0 hπX
  exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| by
    rw [← hπδ, hidaCongruenceIdeal_eq_map]
    exact Ideal.mem_map_of_mem (π_T.comp ψ).toRingHom hδ_ann)).trans
    (hidaCongruenceIdeal_le_of_surjective hψ π_T)
private theorem isLocalRing_quot_zero_const {R : Type*} [CommRing R] [IsLocalRing R] {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) R) (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0) :
    IsLocalRing (MvPowerSeries (Fin c) R ⧸ Ideal.span (Set.range f)) :=
  IsLocalRing.isLocalRing_quotient (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
    simpa only [← hi, SetLike.mem_coe, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, hf0 i]
      using zero_mem _)
private theorem mvPowerSeries_map_mk_surjective {c : ℕ} (I : Ideal 𝒪) :
    Function.Surjective (MvPowerSeries.map (mk I) :
      MvPowerSeries (Fin c) 𝒪 →+* MvPowerSeries (Fin c) (𝒪 ⧸ I)) := fun g ↦ by
  choose lift hlift using fun d ↦ mk_surjective (coeff d g)
  exact ⟨fun d ↦ lift d, MvPowerSeries.ext fun d ↦ hlift d⟩
private theorem ker_mvPowerSeries_map_span_singleton {c : ℕ} (ϖ : 𝒪) :
    RingHom.ker (MvPowerSeries.map (mk (Ideal.span {ϖ})) :
        MvPowerSeries (Fin c) 𝒪 →+* MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ})) =
      Ideal.span {C ϖ} := by
  ext g; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; constructor
  · intro hg
    choose q hq using fun d ↦ Ideal.mem_span_singleton.mp (eq_zero_iff_mem.mp <| by
      simpa only [MvPowerSeries.coeff_map, map_zero] using congrArg (coeff d) hg)
    let qs : MvPowerSeries (Fin c) 𝒪 := q
    exact ⟨qs, MvPowerSeries.ext fun d ↦ by rw [MvPowerSeries.coeff_C_mul]; exact hq d⟩
  · rintro ⟨u, rfl⟩; rw [map_mul, MvPowerSeries.map_C,
      eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ), map_zero, zero_mul]
@[instance_reducible]
private def quotientModAlgebra {R : Type*} [CommRing R] [Algebra 𝒪 R] (ϖ : 𝒪) :
    Algebra (𝒪 ⧸ Ideal.span {ϖ}) (R ⧸ Ideal.span {algebraMap 𝒪 R ϖ}) :=
  (lift (Ideal.span {ϖ}) ((mk (Ideal.span {algebraMap 𝒪 R ϖ})).comp (algebraMap 𝒪 R)) fun _ ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha; change mk _ (algebraMap 𝒪 R (ϖ * b)) = 0
    rw [map_mul, eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)).toAlgebra
private theorem finite_mod_span_singleton {R : Type*} [CommRing R] [Algebra 𝒪 R]
    [Module.Finite 𝒪 R] (ϖ : 𝒪) :
    let _ := quotientModAlgebra (𝒪 := 𝒪) (R := R) ϖ
    Module.Finite (𝒪 ⧸ Ideal.span {ϖ}) (R ⧸ Ideal.span {algebraMap 𝒪 R ϖ}) := by
  dsimp only; let _ := quotientModAlgebra (𝒪 := 𝒪) (R := R) ϖ
  have := IsScalarTower.of_algebraMap_eq (R := 𝒪) (S := 𝒪 ⧸ Ideal.span {ϖ})
    (A := R ⧸ Ideal.span {algebraMap 𝒪 R ϖ}) fun _ ↦ rfl
  have := Module.Finite.of_surjective (mkₐ 𝒪 (Ideal.span {algebraMap 𝒪 R ϖ})).toLinearMap
    mk_surjective
  exact Module.Finite.of_restrictScalars_finite 𝒪 _ _
private def modUniformizerHom {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪) (ϖ : 𝒪) :
    (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →+*
      (MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ}) ⧸
        Ideal.span (Set.range fun i ↦ MvPowerSeries.map (mk (Ideal.span {ϖ})) (f i))) :=
  let pk := mk (Ideal.span {ϖ}); let Jk := Ideal.span (Set.range fun i ↦ MvPowerSeries.map pk (f i))
  lift (Ideal.span (Set.range f)) ((mk Jk).comp (MvPowerSeries.map pk)) fun _ hx ↦
    eq_zero_iff_mem.mpr <| by
      dsimp only [Jk]
      rw [show (Set.range fun i ↦ MvPowerSeries.map pk (f i)) = MvPowerSeries.map pk '' Set.range f
        by rw [← Set.range_comp]; rfl, ← Ideal.map_span]
      exact Ideal.mem_map_of_mem (MvPowerSeries.map pk) hx
private theorem modUniformizerHom_surj_and_ker {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪) (ϖ : 𝒪) :
    Function.Surjective (modUniformizerHom f ϖ) ∧
      RingHom.ker (modUniformizerHom f ϖ) = Ideal.span {algebraMap 𝒪 _ ϖ} := by
  let J := Ideal.span (Set.range f); let pk := mk (Ideal.span {ϖ})
  have hmap_surj := mvPowerSeries_map_mk_surjective (c := c) (Ideal.span {ϖ})
  refine ⟨fun z ↦ by
    obtain ⟨g, rfl⟩ := mk_surjective z; obtain ⟨h, rfl⟩ := hmap_surj g; exact ⟨mk J h, rfl⟩, ?_⟩
  ext a; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; constructor
  · intro ha; obtain ⟨g, rfl⟩ := mk_surjective a
    obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hmap_surj).mp
      (by rw [Ideal.map_span, ← Set.range_comp]; exact eq_zero_iff_mem.mp ha :
        MvPowerSeries.map pk g ∈ J.map (MvPowerSeries.map pk))
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (show g - y ∈ Ideal.span {C ϖ} by
      rw [← ker_mvPowerSeries_map_span_singleton ϖ, RingHom.mem_ker, map_sub, hy_eq, sub_self])
    exact ⟨mk J u, by
      change mk J g = mk J (C ϖ) * mk J u; rw [← map_mul, Ideal.Quotient.eq, ← hu, sub_sub_cancel]
      exact hy⟩
  · rintro ⟨b, rfl⟩; rw [map_mul, show modUniformizerHom f ϖ (algebraMap 𝒪 _ ϖ) = 0 from by
      change mk _ (MvPowerSeries.map pk (C ϖ)) = 0
      rw [MvPowerSeries.map_C, eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ), map_zero,
        map_zero], zero_mul]
private def downIdeal {c : ℕ} (P : (Fin c →₀ ℕ) → Prop)
    (hdown : ∀ {d e : Fin c →₀ ℕ}, e ≤ d → P d → P e) (k : Type*) [CommRing k] :
    Ideal (MvPowerSeries (Fin c) k) where
  carrier := {h | ∀ d : Fin c →₀ ℕ, P d → coeff d h = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb d hd := by rw [map_add, ha d hd, hb d hd, add_zero]
  smul_mem' u {a} ha d hd := by
    change coeff d (u * a) = 0; rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    rw [ha ab.2 (hdown (fun j ↦ by
      have h := congr_fun (congr_arg DFunLike.coe hab) j; rw [Finsupp.add_apply] at h; omega) hd),
      mul_zero]
private def highDegIdeal (c r : ℕ) (k : Type*) [CommRing k] : Ideal (MvPowerSeries (Fin c) k) :=
  downIdeal (fun d ↦ ∀ j : Fin c, d j < r) (fun hle hd j ↦ lt_of_le_of_lt (hle j) (hd j)) k
private theorem X_pow_mem_highDegIdeal {c r : ℕ} {k : Type*} [CommRing k] (j : Fin c) :
    (X j : MvPowerSeries (Fin c) k) ^ r ∈ highDegIdeal c r k := fun d hd ↦ by
  rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
  intro heq; have := hd j; rw [heq, Finsupp.single_eq_same] at this; omega
private theorem det_sub_prod_pow_mem_highDegIdeal {c r : ℕ} (hr : 1 ≤ r)
    {k : Type*} [CommRing k] (M : Matrix (Fin c) (Fin c) (MvPowerSeries (Fin c) k))
    (hM : ∀ i : Fin c, ∑ j : Fin c, M i j * X j = (X i) ^ r) :
    M.det - ∏ i : Fin c, (X i : MvPowerSeries (Fin c) k) ^ (r - 1) ∈ highDegIdeal c r k := by
  let Sk := MvPowerSeries (Fin c) k
  let D : Matrix (Fin c) (Fin c) Sk := Matrix.diagonal fun i ↦ (X i) ^ (r - 1)
  have hD_mul (i : Fin c) : ∑ j : Fin c, D i j * X j = (X i) ^ r := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [D, Matrix.diagonal_apply_ne _ hji.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp [D, ← pow_succ, Nat.sub_add_cancel hr]
  let H (s : Finset (Fin c)) : Matrix (Fin c) (Fin c) Sk := fun i j ↦ if i ∈ s then D i j else M i j
  have hstep (s : Finset (Fin c)) (i : Fin c) (hi : i ∉ s) :
      (H s).det - (H (insert i s)).det ∈ highDegIdeal c r k := by
    let W := Matrix.updateRow (H s) i (fun j ↦ M i j - D i j)
    have hdet_eq : (H s).det - (H (insert i s)).det = W.det := by
      have hHs : H s = Matrix.updateRow (H s) i (M i) := Matrix.ext fun a _ ↦
        (eq_or_ne a i).elim (fun h ↦ by subst h; rw [Matrix.updateRow_self]; simp [H, hi])
          (by rw [Matrix.updateRow_ne ·])
      have hHins : H (insert i s) = Matrix.updateRow (H s) i (D i) := Matrix.ext fun a _ ↦
        (eq_or_ne a i).elim (fun h ↦ by subst h; rw [Matrix.updateRow_self]; simp [H])
          (fun h ↦ by rw [Matrix.updateRow_ne h]; simp [H, h])
      have hW_eq : W = Matrix.updateRow (H s) i (M i + (-1 : Sk) • D i) := Matrix.ext fun a _ ↦
        (eq_or_ne a i).elim (fun h ↦ by subst h; simp [W, sub_eq_add_neg]) (fun h ↦ by simp [W, h])
      rw [hW_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ← hHs, ← hHins]; ring
    let eraseI := downIdeal (fun d ↦ ∀ l : Fin c, l ≠ i → d l < r)
      (fun hle hd l hl ↦ lt_of_le_of_lt (hle l) (hd l hl)) k
    have hXW : X i * W.det ∈ eraseI := by
      have hadj := congr_fun (congr_arg (fun A ↦ Matrix.mulVec A X) (Matrix.adjugate_mul W)) i
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul, mul_comm] at hadj; rw [← hadj]
      change ∑ l : Fin c, W.adjugate i l * ∑ j : Fin c, W l j * X j ∈ eraseI
      refine Ideal.sum_mem eraseI fun l _ ↦ (eq_or_ne l i).elim (fun h ↦ by
        subst h; rw [show (∑ j, W l j * X j) = 0 from by
          simp_rw [show ∀ j, W l j = M l j - D l j from fun j ↦ by simp [W], sub_mul]
          rw [Finset.sum_sub_distrib, hM l, hD_mul l, sub_self], mul_zero]; exact zero_mem _)
        fun hli ↦ by
          have hrow : (∑ j, W l j * X j) = (X l) ^ r := by
            simp_rw [show ∀ j, W l j = H s l j from fun j ↦ by simp [W, hli]]
            exact (em (l ∈ s)).elim (fun h ↦ by simpa [H, h] using hD_mul l)
              (fun h ↦ by simpa [H, h] using hM l)
          rw [show (W.adjugate i l * ∑ j, W l j * X j) = W.adjugate i l * (X l) ^ r from
            congrArg _ hrow]
          refine Ideal.mul_mem_left eraseI _ fun d hd ↦ by
            rw [MvPowerSeries.coeff_X_pow, ite_eq_right]; intro heq
            have := hd l hli; rw [heq, Finsupp.single_eq_same] at this; omega
    rw [hdet_eq]; intro p hp
    rw [← show coeff (p + Finsupp.single i 1) (X i * W.det) = coeff p W.det from by
      rw [mul_comm, MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one,
        ite_eq_left le_add_self, add_tsub_cancel_right]]
    exact hXW _ fun l hl ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hl, add_zero]; exact hp l
  have hres : (H ∅).det - (H Finset.univ).det ∈ highDegIdeal c r k :=
    Finset.induction_on (Finset.univ : Finset (Fin c)) (by simp) fun i s hi ih ↦ by
      convert Ideal.add_mem _ ih (hstep s i hi) using 1; ring
  rwa [show H ∅ = M from Matrix.ext fun _ _ ↦ by simp [H],
    show H Finset.univ = D from Matrix.ext fun _ _ ↦ by simp [H], Matrix.det_diagonal] at hres
private theorem X_pow_mem_of_isArtinianRing {k : Type*} [Field k] {c : ℕ}
    {Jk : Ideal (MvPowerSeries (Fin c) k)} [IsLocalRing (MvPowerSeries (Fin c) k ⧸ Jk)]
    [IsArtinianRing (MvPowerSeries (Fin c) k ⧸ Jk)] :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ j : Fin c, (X j : MvPowerSeries (Fin c) k) ^ r ∈ Jk := by
  let Ak := MvPowerSeries (Fin c) k ⧸ Jk
  obtain ⟨n₀, hn₀⟩ : IsNilpotent (maximalIdeal Ak) :=
    Ring.KrullDimLE.nilradical_eq_maximalIdeal Ak ▸ IsArtinianRing.isNilpotent_nilradical Ak
  refine ⟨n₀ + 1, Nat.succ_le_succ (Nat.zero_le n₀), fun j ↦ eq_zero_iff_mem.mp ?_⟩
  have hXj : mk Jk (X j : MvPowerSeries (Fin c) k) ∈ maximalIdeal Ak :=
    (IsLocalRing.map_maximalIdeal_of_surjective (mk Jk) mk_surjective) ▸
      Ideal.mem_map_of_mem _ (MvPowerSeries.X_mem_maximalIdeal k j)
  have hpow := Ideal.pow_le_pow_right (Nat.le_succ n₀) (Ideal.pow_mem_pow hXj (n₀ + 1))
  rwa [hn₀, Ideal.zero_eq_bot, Ideal.mem_bot, ← map_pow] at hpow
section DVRPresented
variable [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
private theorem dvr_length_lt_top_and_fitting_of_isTorsion {M : Type*} [AddCommGroup M]
    [Module 𝒪 M] [Module.Finite 𝒪 M] (htor : Module.IsTorsion 𝒪 M) :
    Module.length 𝒪 M < ⊤ ∧ TauCeti.fittingIdeal 𝒪 M 0 =
        maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 M) := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let σ := Fintype.equivFin ι
  have hI (j) : 𝒪 ∙ q (σ.symm j) ^ k (σ.symm j) = maximalIdeal 𝒪 ^ k (σ.symm j) := by
    rw [Ideal.submodule_span_eq, (hq _).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi := (e.trans (DirectSum.linearEquivFunOnFintype 𝒪 ι _)).trans
    (LinearEquiv.piCongrLeft' 𝒪 (fun i ↦ 𝒪 ⧸ (𝒪 ∙ q i ^ k i)) σ)
  have hlen : Module.length 𝒪 M = ((∑ j, k (σ.symm j) : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(Submodule.quotEquivOfEq _ _ (hI j)).length_eq,
        IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  exact ⟨hlen ▸ ENat.natCast_lt_top _, by
    rw [hlen, ENat.toNat_natCast, TauCeti.fittingIdeal_congr ePi 0, fittingIdeal_fin_zero,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI j)) 0,
        TauCeti.fittingIdeal_quotient_zero]⟩
omit [IsDiscreteValuationRing 𝒪] in
private theorem isTorsion_of_fittingIdeal_zero_ne_bot {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    [Module.Finite 𝒪 M] (h : TauCeti.fittingIdeal 𝒪 M 0 ≠ ⊥) : Module.IsTorsion 𝒪 M := by
  obtain ⟨a, ha_mem, ha_ne⟩ : ∃ a ∈ TauCeti.fittingIdeal 𝒪 M 0, a ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; exact h (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
  exact fun x ↦ ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha_ne⟩,
    Module.mem_annihilator.mp (TauCeti.fittingIdeal_zero_le_annihilator ha_mem) x⟩
private theorem isTorsion_of_length_lt_top_dvr {M : Type*} [AddCommGroup M] [Module 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) : Module.IsTorsion 𝒪 M := fun x ↦ by_contra fun hntor ↦ by
  have hinj : Function.Injective (LinearMap.toSpanSingleton 𝒪 M x) := fun a b hab ↦
    by_contra fun hne ↦ hntor ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩,
      by change (a - b) • x = 0; rw [sub_smul, show a • x = b • x from hab, sub_self]⟩
  have htop : Module.length 𝒪 𝒪 = ⊤ := by_contra fun hne ↦ by
    set m := (Module.length 𝒪 𝒪).toNat with hm
    have hq := Module.length_le_of_surjective
      (maximalIdeal 𝒪 ^ (m + 1)).mkQ (Submodule.mkQ_surjective _)
    rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ← ENat.natCast_toNat hne, ← hm,
      ENat.natCast_le_natCast] at hq; omega
  exact (not_lt_of_ge (htop ▸ Module.length_le_of_injective _ hinj)) hlen
private theorem dvr_length_coker_eq_top_of_det_eq_zero {c : ℕ}
    (A : Matrix (Fin c) (Fin c) 𝒪) (hdet : A.det = 0) :
    Module.length 𝒪 ((Fin c → 𝒪) ⧸ LinearMap.range A.mulVecLin) = ⊤ := by_contra fun hne ↦ by
  have hfit := (dvr_length_lt_top_and_fitting_of_isTorsion
    (isTorsion_of_length_lt_top_dvr (lt_top_iff_ne_top.mpr hne))).2
  rw [Matrix.fittingIdeal_coker_zero_eq_span_det, hdet, Ideal.span_singleton_zero] at hfit
  exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field 𝒪) hfit.symm
private theorem dvr_length_quot_ne_bot_lt_top {I : Ideal 𝒪} (hI : I ≠ ⊥) :
    Module.length 𝒪 (𝒪 ⧸ I) < ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨d, hd⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  rw [(Submodule.quotEquivOfEq I (maximalIdeal 𝒪 ^ d) (by
    rw [hd, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow])).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]; exact ENat.natCast_lt_top d
private theorem wiebe_mod_uniformizer_socle {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0) {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    let pk := mk (Ideal.span {ϖ})
    let Jk := Ideal.span (Set.range fun i : Fin c ↦ MvPowerSeries.map pk (f i))
    let Ak := MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ}) ⧸ Jk
    let δ := mk (Ideal.span (Set.range f)) (Matrix.of fun i j ↦ coordDivX j (f i)).det
    ∃ (hLoc : IsLocalRing Ak), IsArtinianRing Ak ∧
      (@maximalIdeal Ak _ hLoc).socle Ak = Ideal.span {modUniformizerHom f ϖ δ} ∧
      ∃ r : ℕ, 1 ≤ r ∧ ∀ j : Fin c,
        (X j : MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ})) ^ r ∈ Jk := by
  classical
  dsimp only; let 𝔪 := Ideal.span {ϖ}; have := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let k := 𝒪 ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪; let pk : 𝒪 →+* k := mk 𝔪
  let Sk := MvPowerSeries (Fin c) k; let fk : Fin c → Sk := fun i ↦ MvPowerSeries.map pk (f i)
  let Jk := Ideal.span (Set.range fk); let Ak := Sk ⧸ Jk
  let B : Matrix (Fin c) (Fin c) (MvPowerSeries (Fin c) 𝒪) := Matrix.of fun i j ↦ coordDivX j (f i)
  let Bk : Matrix (Fin c) (Fin c) Sk := Matrix.of fun i j ↦ MvPowerSeries.map pk (coordDivX j (f i))
  have hBkX : Bk *ᵥ X = fk := funext fun i ↦ by
    change ∑ j, MvPowerSeries.map pk (coordDivX j (f i)) * X j = _
    conv_rhs => rw [show fk i = MvPowerSeries.map pk (f i) from rfl, eq_sum_coordDivX (hf0 i)]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, MvPowerSeries.map_X]
  let J := Ideal.span (Set.range f); let A := MvPowerSeries (Fin c) 𝒪 ⧸ J
  have : Module.Finite 𝒪 Ak := Module.Finite.of_surjective
    ({ toFun := modUniformizerHom f ϖ, map_add' := map_add _, map_smul' := fun a x ↦ by
        obtain ⟨g, rfl⟩ := mk_surjective x
        rw [RingHom.id_apply, Algebra.smul_def, show algebraMap 𝒪 A a = mk J (C a) from rfl,
          ← map_mul]
        exact congrArg (mk Jk) (MvPowerSeries.ext fun d ↦ by
          rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_C_mul, map_mul]; rfl) } :
      A →ₗ[𝒪] Ak) (modUniformizerHom_surj_and_ker f ϖ).1
  have : Module.Finite k Ak := Module.Finite.of_restrictScalars_finite 𝒪 k Ak
  have hLoc : IsLocalRing Ak := isLocalRing_quot_zero_const fk fun i ↦ by
    simpa only [fk, MvPowerSeries.constantCoeff_map, hf0 i] using map_zero pk
  have hArt : IsArtinianRing Ak := isArtinian_of_tower k inferInstance
  obtain ⟨r, hr, hXr⟩ := X_pow_mem_of_isArtinianRing (Jk := Jk)
  choose cRow hcRow using fun j : Fin c ↦ show ∃ cj : Fin c → Sk, ∑ i, cj i * fk i = (X j) ^ r by
    obtain ⟨cj, hcj⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hXr j)
    exact ⟨cj, by
      rw [← hcj, Finsupp.sum_fintype cj (fun i a ↦ a • fk i) fun _ ↦ zero_smul _ _]; rfl⟩
  let Ck : Matrix (Fin c) (Fin c) Sk := Matrix.of cRow
  have hCB (j : Fin c) : ∑ l : Fin c, (Ck * Bk) j l * X l = (X j) ^ r := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simpa only [Ck, Matrix.of_apply, ← Finset.mul_sum,
      show ∀ i, ∑ l, Bk i l * X l = fk i from congrFun hBkX] using hcRow j
  let dTop : Fin c →₀ ℕ := ∑ j : Fin c, Finsupp.single j (r - 1)
  have hdTop_lt (j : Fin c) : dTop j < r := by
    have hsum (s : Finset (Fin c)) : (∑ i ∈ s, Finsupp.single i (r - 1)) j =
        ∑ i ∈ s, (Finsupp.single i (r - 1)) j := Finset.induction_on s (by simp) fun a t hat ih ↦ by
      rw [Finset.sum_insert hat, Finsupp.add_apply, ih, Finset.sum_insert hat]
    rw [hsum, Finset.sum_eq_single j (fun _ _ h ↦ Finsupp.single_eq_of_ne h.symm)
      (fun h ↦ (h (Finset.mem_univ j)).elim), Finsupp.single_eq_same]; omega
  have htop_CB : coeff dTop (Ck.det * Bk.det) = (1 : k) := by
    have hfac (s : Finset (Fin c)) : (∏ j ∈ s, (X j : Sk) ^ (r - 1)) =
        MvPowerSeries.monomial (∑ j ∈ s, Finsupp.single j (r - 1)) (1 : k) :=
      Finset.induction_on s (by simp) fun j s hjs ih ↦ by
        rw [Finset.prod_insert hjs, Finset.sum_insert hjs, ih, MvPowerSeries.X_pow_eq,
          MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [← Matrix.det_mul, sub_eq_zero.mp ((map_sub (coeff dTop) (Ck * Bk).det
        (∏ i, (X i : Sk) ^ (r - 1))).symm.trans
        ((det_sub_prod_pow_mem_highDegIdeal hr (Ck * Bk) hCB) dTop hdTop_lt)),
      hfac Finset.univ, MvPowerSeries.coeff_monomial_same]
  have hCdet_fk (i : Fin c) : Ck.det * fk i ∈ highDegIdeal c r k := by
    have hadj := congr_fun (congr_arg (fun M ↦ Matrix.mulVec M fk) (Matrix.adjugate_mul Ck)) i
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      show Matrix.mulVec Ck fk = fun j ↦ (X j) ^ r from funext hcRow] at hadj
    rw [← hadj]; change ∑ j : Fin c, Ck.adjugate i j * (X j : Sk) ^ r ∈ highDegIdeal c r k
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (X_pow_mem_highDegIdeal (k := k) j)
  have hBk_not_mem : Bk.det ∉ Jk := fun hmem ↦ one_ne_zero <| htop_CB ▸
    (Submodule.span_induction (p := fun z _ ↦ Ck.det * z ∈ highDegIdeal c r k)
      (fun _ (h : _ ∈ Set.range fk) ↦ let ⟨i, hi⟩ := h; hi ▸ hCdet_fk i) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
      (fun u _ _ ih ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ u ih)
      (show Bk.det ∈ Ideal.span (Set.range fk) from hmem)) dTop hdTop_lt
  have hu := (MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin c)).symm
  have hdim_Sk : (maximalIdeal Sk).spanFinrank = c := by
    have := MvPowerSeries.isRegularLocalRing_fin c k
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Sk)
    rw [MvPowerSeries.ringKrullDim_fin_of_field k c] at h; exact_mod_cast h
  have hsoc_Bk : (maximalIdeal Ak).socle Ak = Ideal.span {mk Jk Bk.det} := by
    have hEqJk : Ideal.span (Set.range (Bk *ᵥ X)) = Jk := by rw [hBkX]
    have := IsLocalRing.isLocalRing_quotient_span_range_mulVec hu Bk
    rw [← IsLocalRing.map_socle_maximalIdeal_of_ringEquiv (Ideal.quotEquivOfEq hEqJk),
      IsLocalRing.wiebe_socle_eq_span_det_mulVec hdim_Sk X hu Bk (hEqJk.symm ▸ hBk_not_mem),
      Ideal.map_span, Set.image_singleton]; rfl
  exact ⟨hLoc, hArt, (show modUniformizerHom f ϖ (mk J B.det) = mk Jk Bk.det by
    change ((mk Jk).comp (MvPowerSeries.map pk)) B.det = _
    rw [RingHom.map_det, RingHom.map_det (mk Jk) Bk]; rfl) ▸ hsoc_Bk, ⟨r, hr, hXr⟩⟩
private theorem isRegular_ofFn_append_C_of_X_pow_mem_mod {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0) {ϖ : 𝒪} (hϖ : Irreducible ϖ) {r : ℕ}
    (hXr : ∀ j : Fin c, (X j : MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ})) ^ r ∈
      Ideal.span (Set.range fun i ↦ MvPowerSeries.map (mk (Ideal.span {ϖ})) (f i))) :
    IsRegular (MvPowerSeries (Fin c) 𝒪) (List.ofFn f ++ [C ϖ]) := by
  let S := MvPowerSeries (Fin c) 𝒪; let pk := mk (Ideal.span {ϖ})
  have : IsRegularLocalRing S := MvPowerSeries.isRegularLocalRing_fin c 𝒪
  refine (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := S)).isRegular_of_le_radical
    (fun x hx ↦ ?_) ?_ (by
      rw [Module.supportDim_self_eq_ringKrullDim, MvPowerSeries.ringKrullDim_fin_eq_add,
        IsDiscreteValuationRing.ringKrullDim_eq_one 𝒪, List.length_append, List.length_ofFn,
        List.length_singleton, Nat.cast_add, Nat.cast_one, add_comm])
  · rw [List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
    rcases hx with ⟨i, rfl⟩ | rfl
    · rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, hf0 i]; exact zero_mem _
    · rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, MvPowerSeries.constantCoeff_C,
        hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ
  · rw [MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X 𝒪 (Fin c)]; refine sup_le ?_ ?_
    · rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact Ideal.le_radical (Submodule.mem_sup_left (Ideal.ofList_append (List.ofFn f) [C ϖ] ▸
        Submodule.mem_sup_right (Ideal.subset_span (List.mem_singleton.mpr rfl))))
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; refine ⟨r, Submodule.mem_sup_left ?_⟩
      rw [Ideal.ofList_append, Ideal.ofList_singleton, ofList_ofFn_eq_span]
      obtain ⟨y, hy, hyX⟩ := (Ideal.mem_map_iff_of_surjective _
        (mvPowerSeries_map_mk_surjective (c := c) _)).mp
        (show MvPowerSeries.map pk ((X j : S) ^ r) ∈ (Ideal.span (Set.range f)).map
          (MvPowerSeries.map pk) by
            rw [map_pow, MvPowerSeries.map_X, Ideal.map_span, ← Set.range_comp]; exact hXr j)
      exact (add_sub_cancel y ((X j : S) ^ r)).symm ▸ Submodule.add_mem_sup hy
        (by rw [← ker_mvPowerSeries_map_span_singleton ϖ, RingHom.mem_ker, map_sub, hyX, sub_self])
/-- Over a DVR `𝒪`, finite free `A = 𝒪⟦X⟧ / (f)` (`f(0) = 0`) is a regular-sequence CI. -/
theorem isRegular_of_finite_free_quotient {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0) :
    IsRegular (MvPowerSeries (Fin c) 𝒪) (List.ofFn f) ∧ Algebra.IsPowerSeriesCompleteIntersection 𝒪
        (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨_, _, _, r, _, hXr⟩ := wiebe_mod_uniformizer_socle f hf0 hϖ
  have hreg := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, hf0 i]; exact zero_mem _).mpr
    ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).mp
      (isRegular_ofFn_append_C_of_X_pow_mem_mod f hf0 hϖ hXr).toIsWeaklyRegular).1
  exact ⟨hreg, ⟨inferInstance, inferInstance, c, f, hreg, ⟨AlgEquiv.refl⟩⟩⟩
private theorem bijective_of_cramer_not_mem_uniformizer_smul {T : Type*} [CommRing T] [Algebra 𝒪 T]
    [Module.Finite 𝒪 T] [Module.Free 𝒪 T] {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0)
    (ψ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] T)
    (hψ : Function.Surjective ψ) {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (hprim : ¬ (∃ t : T, ψ (mk (Ideal.span (Set.range f))
      ((Matrix.of fun i j ↦ coordDivX j (f i)).det)) = ϖ • t)) : Function.Bijective ψ := by
  classical
  let J := Ideal.span (Set.range f); let A := MvPowerSeries (Fin c) 𝒪 ⧸ J
  let δ : A := mk J (Matrix.of fun i j ↦ coordDivX j (f i)).det
  obtain ⟨_, _, hsoc, _⟩ := wiebe_mod_uniformizer_socle f hf0 hϖ
  have hkm := modUniformizerHom_surj_and_ker f ϖ; let psiA := modUniformizerHom f ϖ
  let Ak := MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ}) ⧸
    Ideal.span (Set.range fun i ↦ MvPowerSeries.map (mk (Ideal.span {ϖ})) (f i))
  let Tk := T ⧸ Ideal.span {algebraMap 𝒪 T ϖ}
  let eKer := RingHom.quotientKerEquivOfSurjective hkm.1
  let ψk : Ak →+* Tk := (lift (RingHom.ker psiA) ((mk (Ideal.span {algebraMap 𝒪 T ϖ})).comp
      ψ.toRingHom) fun a ha ↦ by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (hkm.2 ▸ ha)
        change mk _ (ψ (algebraMap 𝒪 A ϖ * b)) = 0; rw [map_mul, ψ.commutes, eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)).comp eKer.symm.toRingHom
  have hψk_psiA (a : A) : ψk (psiA a) = mk _ (ψ a) := by
    have hinv : eKer.symm (psiA a) = mk _ a := eKer.injective (by rw [eKer.apply_symm_apply]; rfl)
    dsimp only [ψk]; rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hinv]; rfl
  let _ : Algebra Ak Tk := ψk.toAlgebra
  have hψk_inj : Function.Injective ψk :=
    (LinearMap.injective_iff_socleMap_maximalIdeal_injective (Algebra.ofId Ak Tk).toLinearMap).mpr
      <| (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
        have hv2 : v.1 ∈ Ideal.span {psiA δ} := by rw [← hsoc]; exact v.2
        obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp hv2
        by_cases hc_max : c₀ ∈ maximalIdeal Ak
        · have hδs : psiA δ ∈ (maximalIdeal Ak).socle Ak := by
            rw [hsoc]; exact Ideal.mem_span_singleton_self _
          exact Subtype.ext <| by rw [hc₀, mul_comm]; exact hδs c₀ hc_max
        · obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hc_max
          have h0 : ψk (psiA δ) * ψk (u : Ak) = 0 := by
            rw [← map_mul, ← hc₀]; exact congrArg Subtype.val hv
          have hdet0 := congrArg (· * ψk (↑u⁻¹ : Ak)) h0
          simp only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, zero_mul,
            hψk_psiA] at hdet0
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (eq_zero_iff_mem.mp hdet0)
          exact (hprim ⟨t, by simpa only [Algebra.smul_def] using ht⟩).elim
  let K : Submodule 𝒪 A := (RingHom.ker ψ.toRingHom).restrictScalars 𝒪
  have hK_bot : K = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal 𝒪) K
    (IsNoetherian.noetherian K) (fun a ha ↦ by
      have hpsia : psiA a = 0 := hψk_inj <| by
        rw [hψk_psiA, show ψ a = 0 from ha, map_zero, map_zero]
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hkm.2 ▸ (show a ∈ RingHom.ker psiA from hpsia))
      have hb_eq : a = ϖ • b := by simpa only [Algebra.smul_def] using hb
      exact hb_eq ▸ Submodule.smul_mem_smul (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)
        ((IsRegular.of_ne_zero hϖ.ne_zero).isSMulRegular
          ((show ϖ • ψ b = 0 by rw [← map_smul, ← hb_eq]; exact ha).trans (smul_zero _).symm)))
    (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  exact ⟨fun a₁ a₂ h ↦ sub_eq_zero.mp ((Submodule.mem_bot 𝒪).mp (hK_bot ▸
    show a₁ - a₂ ∈ K from by change ψ (a₁ - a₂) = 0; rw [map_sub, h, sub_self])), hψ⟩
/-- **Presented Wiles–Lenstra Lower Bound**: `Fitt_0(I_A/I_A²) ≤ η_T` and `|𝒪/η_T| ≤ |I_A/I_A²|`. -/
theorem wiles_numerical_bound_of_ci_surjection {T : Type*} [CommRing T] [Algebra 𝒪 T]
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪) (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0)
    (ψ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] T)
    (hψ : Function.Surjective ψ) (π_T : T →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π_T (ψ (mk (Ideal.span (Set.range f)) (X j))) = 0) :
    ∃ (_ : Module.Finite 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ)))),
      TauCeti.fittingIdeal 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ))) 0 ≤
        hidaCongruenceIdeal π_T ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T) ≤
        Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ))) := by
  have hdet_le := det_le_hidaCongruence_of_surj f hf0 ψ hψ π_T hπX
  let eCoker := ciCotangentEquivCoker f (π_T.comp ψ) hf0 hπX
  have : Module.Finite 𝒪 (heckeAugIdeal (π_T.comp ψ)).Cotangent := Module.Finite.equiv eCoker.symm
  refine ⟨inferInstance, by rw [TauCeti.fittingIdeal_congr eCoker 0,
      Matrix.fittingIdeal_coker_zero_eq_span_det]; exact hdet_le, ?_⟩
  rw [eCoker.length_eq]
  by_cases hdet : (powerSeriesJacobianMatrix f).det = 0
  · rw [dvr_length_coker_eq_top_of_det_eq_zero _ hdet]; exact le_top
  · rw [dvr_length_quotient_range_mulVecLin _ hdet]
    exact dvr_ideal_le_iff_length_quot_ge.mp hdet_le
/-- **Presented Wiles–Lenstra Criterion**: `|I_A/I_A²| ≤ |𝒪/η_T|` (`η_T ≠ ⊥`) gives `A ≃ T`. -/
theorem wiles_numerical_criterion_of_ci_surjection {T : Type*} [CommRing T] [Algebra 𝒪 T]
    [Module.Finite 𝒪 T] [Module.Free 𝒪 T] {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0)
    (ψ : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] T)
    (hψ : Function.Surjective ψ) (π_T : T →ₐ[𝒪] 𝒪)
    (hπX : ∀ j : Fin c, π_T (ψ (mk (Ideal.span (Set.range f)) (X j))) = 0)
    (hη : hidaCongruenceIdeal π_T ≠ ⊥)
    (hbound : Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ))) ≤
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T)) :
    Function.Bijective ψ ∧ Algebra.IsPowerSeriesCompleteIntersection 𝒪 T ∧
      Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ))) =
        Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T) ∧
      ∃ (_ : Module.Finite 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ)))),
        TauCeti.fittingIdeal 𝒪 (Ideal.Cotangent (heckeAugIdeal (π_T.comp ψ))) 0 =
          hidaCongruenceIdeal π_T := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  let π_A := π_T.comp ψ; obtain ⟨hδ_ann, hπδ⟩ := cramer_mem_ann_and_pi f π_A hf0 hπX
  let eCoker := ciCotangentEquivCoker f π_A hf0 hπX
  have : Module.Finite 𝒪 (heckeAugIdeal π_A).Cotangent := Module.Finite.equiv eCoker.symm
  have hdet_ne : (powerSeriesJacobianMatrix f).det ≠ 0 := fun h0 ↦
    (not_lt_of_ge ((eCoker.length_eq.trans (dvr_length_coker_eq_top_of_det_eq_zero _ h0)) ▸ hbound))
      (dvr_length_quot_ne_bot_lt_top hη)
  have hlen_det : Module.length 𝒪 (heckeAugIdeal π_A).Cotangent =
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {(powerSeriesJacobianMatrix f).det}) :=
    eCoker.length_eq.trans (dvr_length_quotient_range_mulVecLin _ hdet_ne)
  have hdet_eq : Ideal.span {(powerSeriesJacobianMatrix f).det} = hidaCongruenceIdeal π_T :=
    le_antisymm (det_le_hidaCongruence_of_surj f hf0 ψ hψ π_T hπX)
      (dvr_ideal_le_iff_length_quot_ge.mpr (hlen_det ▸ hbound))
  let δ := mk (Ideal.span (Set.range f)) (Matrix.of fun i j ↦ coordDivX j (f i)).det
  have hprim := annihilator_not_mem_uniformizer_smul π_T hη hϖ
    (Submodule.mem_annihilator.mpr fun t ht ↦ by
      obtain ⟨a, rfl⟩ := hψ t; change ψ δ * ψ a = 0; rw [← map_mul]
      simpa only [smul_eq_mul, map_zero] using
        congrArg ψ (Submodule.mem_annihilator.mp hδ_ann a ht))
    (show Ideal.span {π_T (ψ δ)} = hidaCongruenceIdeal π_T by rw [← hdet_eq, ← hπδ]; rfl)
  have hbij := bijective_of_cramer_not_mem_uniformizer_smul f hf0 ψ hψ hϖ hprim
  refine ⟨hbij, @Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv 𝒪 _ _ _ _ _ _ _
    (isRegular_of_finite_free_quotient f hf0).2 (AlgEquiv.ofBijective ψ hbij),
    hlen_det.trans (congrArg (fun I : Ideal 𝒪 ↦ Module.length 𝒪 (𝒪 ⧸ I)) hdet_eq),
    inferInstance, by
      rw [TauCeti.fittingIdeal_congr eCoker 0, Matrix.fittingIdeal_coker_zero_eq_span_det, hdet_eq]⟩
end DVRPresented
end PresentedCompleteIntersection
section PresentationFreeCriterion
/-- **Coset Prime Avoidance**: if `∀ p ∈ S, ¬(x ∈ p ∧ I ≤ p)`, then `∃ y ∈ I, ∀ p ∈ S, x+y ∉ p`. -/
theorem exists_add_not_mem_biUnion_primes {R : Type*} [CommRing R]
    (S : Finset (Ideal R)) (hS : ∀ p ∈ S, p.IsPrime) (x : R) (I : Ideal R)
    (havoid : ∀ p ∈ S, ¬ (x ∈ p ∧ I ≤ p)) : ∃ y ∈ I, ∀ p ∈ S, x + y ∉ p := by
  classical
  let T : Finset (Ideal R) := S.filter fun p ↦ ∀ q ∈ S, p ≤ q → p = q
  have hcover : ∀ p ∈ S, ∃ q ∈ T, p ≤ q := fun p hp ↦ by
    obtain ⟨q, hq⟩ := (S.filter (p ≤ ·)).exists_maximal ⟨p, Finset.mem_filter.mpr ⟨hp, le_rfl⟩⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq.1).1, fun r hr hqr ↦
      le_antisymm hqr (hq.2 (Finset.mem_filter.mpr ⟨hr, (Finset.mem_filter.mp hq.1).2.trans hqr⟩)
        hqr)⟩, (Finset.mem_filter.mp hq.1).2⟩
  let T₁ := T.filter fun p ↦ x ∈ p; let T₂ := T.filter fun p ↦ x ∉ p
  by_cases hT₁ : T₁ = ∅
  · refine ⟨0, I.zero_mem, fun p hp hxp ↦ ?_⟩; obtain ⟨q, hqT, hpq⟩ := hcover p hp
    exact Finset.notMem_empty q (hT₁ ▸ Finset.mem_filter.mpr ⟨hqT, by simpa using hpq hxp⟩)
  · let J : Ideal R := I ⊓ T₂.inf id
    have hnot_sub : ¬ ((J : Set R) ⊆ ⋃ p ∈ (↑T₁ : Set (Ideal R)), (p : Set R)) := fun hsub ↦ by
      obtain ⟨p, hp, hJp⟩ := (Ideal.subset_union_prime (⊥ : Ideal R) (⊥ : Ideal R) (f := id)
        fun p hp _ _ ↦ hS p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).mp hsub
      have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1; have hprime := hS p hpS
      rcases hprime.mul_le.mp ((le_inf Ideal.mul_le_left (Finset.le_inf fun q hq ↦
        Ideal.mul_le_right.trans (Ideal.prod_le_inf.trans (Finset.inf_le (f := id) hq)))).trans
          hJp) with hIp | hprod
      · exact havoid p hpS ⟨(Finset.mem_filter.mp hp).2, hIp⟩
      · obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hprime).mp hprod
        exact (Finset.mem_filter.mp hq).2 (((Finset.mem_filter.mp
          (Finset.mem_filter.mp hq).1).2 p hpS hqp) ▸ (Finset.mem_filter.mp hp).2)
    obtain ⟨y, hyJ, hy_not⟩ := Set.not_subset.mp hnot_sub
    refine ⟨y, (Submodule.mem_inf.mp hyJ).1, fun p hp hmem ↦ ?_⟩
    obtain ⟨q, hqT, hpq⟩ := hcover p hp
    by_cases hxq : x ∈ q
    · exact hy_not (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hqT, hxq⟩)
        (by simpa [add_sub_cancel_left] using q.sub_mem (hpq hmem) hxq))
    · have hyq := (Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hqT, hxq⟩))
        (Submodule.mem_inf.mp hyJ).2
      exact hxq (by simpa [add_sub_cancel_right] using q.sub_mem (hpq hmem) hyq)
private theorem finite_of_isArtinianRing_of_residue_surj {k Ak : Type*} [Field k] [CommRing Ak]
    [IsLocalRing Ak] [IsArtinianRing Ak] [Algebra k Ak]
    (hres : Function.Surjective ((residue Ak).comp (algebraMap k Ak))) : Module.Finite k Ak := by
  classical
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal Ak) :=
    Ring.KrullDimLE.nilradical_eq_maximalIdeal Ak ▸ IsArtinianRing.isNilpotent_nilradical Ak
  have hind (m : ℕ) : ∃ s : Finset Ak, ∀ a : Ak,
      ∃ x ∈ Submodule.span k (s : Set Ak), a - x ∈ maximalIdeal Ak ^ m := by
    induction m with
    | zero => exact ⟨∅, fun _ ↦ ⟨0, zero_mem _, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩⟩
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih; obtain ⟨t, ht⟩ := IsNoetherian.noetherian (maximalIdeal Ak ^ m)
      refine ⟨s ∪ t, fun a ↦ ?_⟩; obtain ⟨x, hx, hax⟩ := hs a
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Submodule.span k (t : Set Ak),
          (a - x) - y ∈ maximalIdeal Ak ^ (m + 1) := Submodule.span_induction
        (p := fun z _ ↦ ∃ y ∈ Submodule.span k (t : Set Ak), z - y ∈ maximalIdeal Ak ^ (m + 1))
        (fun b hb ↦ ⟨b, Submodule.subset_span hb, by simp⟩) ⟨0, zero_mem _, by simp⟩
        (fun _ _ _ _ ⟨_, hy₁, h₁⟩ ⟨_, hy₂, h₂⟩ ↦
          ⟨_, add_mem hy₁ hy₂, by convert add_mem h₁ h₂ using 1; ring⟩)
        (fun r u hu ⟨y, hy, huy⟩ ↦ by
          obtain ⟨α, hα⟩ := hres (residue Ak r); refine ⟨α • y, Submodule.smul_mem _ α hy, ?_⟩
          have hd : r - algebraMap k Ak α ∈ maximalIdeal Ak :=
            (IsLocalRing.residue_eq_zero_iff _).mp (by
              rw [map_sub, ← RingHom.comp_apply, hα, sub_self])
          convert add_mem (pow_succ' (maximalIdeal Ak) m ▸ Ideal.mul_mem_mul hd (ht ▸ hu))
            (Ideal.mul_mem_left _ (algebraMap k Ak α) huy) using 1
          rw [smul_eq_mul, Algebra.smul_def]; ring)
        (ht ▸ hax)
      exact ⟨x + y, add_mem (Submodule.span_mono (by simp) hx) (Submodule.span_mono (by simp) hy),
        by rwa [show a - (x + y) = (a - x) - y by ring]⟩
  obtain ⟨s, hs⟩ := hind n; refine Module.finite_def.mpr ⟨s, Submodule.eq_top_iff'.mpr fun a ↦ ?_⟩
  obtain ⟨x, hx, hax⟩ := hs a; rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at hax
  exact hax ▸ hx
private theorem finite_cotangent_and_kaehler {𝒪 R : Type*} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [CommRing R] [Algebra 𝒪 R] [Module.Finite 𝒪 R] [Algebra R 𝒪] [IsScalarTower 𝒪 R 𝒪] :
    Module.Finite 𝒪 (heckeAugIdeal (IsScalarTower.toAlgHom 𝒪 R 𝒪)).Cotangent ∧
      Module.Finite 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) :=
  let π := IsScalarTower.toAlgHom 𝒪 R 𝒪
  have : Module.Finite 𝒪 (heckeAugIdeal π) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ((heckeAugIdeal π).restrictScalars 𝒪))
  have : Module.Finite 𝒪 (heckeAugIdeal π).Cotangent :=
    Module.Finite.of_surjective ((heckeAugIdeal π).toCotangent.restrictScalars 𝒪)
      (heckeAugIdeal π).toCotangent_surjective
  ⟨inferInstance, Module.Finite.equiv (augCotangentEquivKaehlerTensor (𝒪 := 𝒪) (R := R))⟩
private theorem isLocalHom_of_aug {𝒪 R : Type*} [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R]
    (π_R : R →ₐ[𝒪] 𝒪) : IsLocalHom (algebraMap 𝒪 R) := ⟨fun a ha ↦ by
  have h := ha.map π_R; rwa [π_R.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h⟩
section CompleteDVR
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
/-- Over a complete DVR `𝒪`, every finite local `(R, π_R)` admits a surjection `q : 𝒪⟦X⟧ ↠ R`. -/
theorem exists_mvPowerSeries_surjection_of_finite_local {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra 𝒪 R] [Module.Finite 𝒪 R] (π_R : R →ₐ[𝒪] 𝒪) :
    ∃ (c : ℕ) (q : MvPowerSeries (Fin c) 𝒪 →ₐ[𝒪] R),
      Function.Surjective q ∧ ∀ j : Fin c, π_R (q (X j)) = 0 := by
  have := IsNoetherianRing.of_finite 𝒪 R; have := IsAdicComplete.of_finite_of_isLocalRing 𝒪 R
  have := isLocalHom_of_aug π_R
  have hI_le_max : heckeAugIdeal π_R ≤ maximalIdeal R := fun r hr ↦ by_contra fun hnot ↦
    not_isUnit_zero ((show π_R r = 0 from hr) ▸ (IsLocalRing.notMem_maximalIdeal.mp hnot).map π_R)
  have hdiff (r : R) : r - algebraMap 𝒪 R (π_R r) ∈ heckeAugIdeal π_R := by
    change π_R (r - algebraMap 𝒪 R (π_R r)) = 0; rw [map_sub, π_R.commutes]; exact sub_self _
  have hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap 𝒪 R)) := fun y ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y; refine ⟨residue 𝒪 (π_R r), ?_⟩
    rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hI_le_max (neg_sub r _ ▸ neg_mem (hdiff r)))
  have : Module.Finite 𝒪 (heckeAugIdeal π_R) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ((heckeAugIdeal π_R).restrictScalars 𝒪))
  obtain ⟨c, g, hg⟩ := Module.Finite.exists_fin' 𝒪 (heckeAugIdeal π_R)
  let x : Fin c → R := fun j ↦ (g (Pi.single j 1)).1
  have hx_span : heckeAugIdeal π_R ≤ Ideal.span (Set.range x) := fun r hr ↦ by
    obtain ⟨v, hv⟩ := hg ⟨r, hr⟩
    rw [show r = ∑ j : Fin c, algebraMap 𝒪 R (v j) * x j from by
      conv_lhs => rw [show r = (g v).1 from (congrArg Subtype.val hv).symm,
        show v = ∑ j : Fin c, v j • Pi.single j (1 : 𝒪) from by ext k; simp [Pi.single_apply],
        map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; exact Algebra.smul_def _ _]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hgen : maximalIdeal R = Ideal.span (Set.range x) ⊔ maximalIdeal R ^ 2 ⊔
      (maximalIdeal 𝒪).map (algebraMap 𝒪 R) := le_antisymm (fun r hr ↦ (sub_add_cancel r _) ▸
    Submodule.add_mem_sup (Submodule.mem_sup_left (hx_span (hdiff r))) (Ideal.mem_map_of_mem _ <|
      by_contra fun hnot ↦ IsLocalRing.notMem_maximalIdeal.mpr
        ((IsLocalRing.notMem_maximalIdeal.mp hnot).map (algebraMap 𝒪 R))
        ((sub_sub_cancel r (algebraMap 𝒪 R (π_R r))) ▸ Ideal.sub_mem _ hr (hI_le_max (hdiff r)))))
    (sup_le (sup_le (Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hI_le_max (g _).2)
      (Ideal.pow_le_self (by decide))) (IsLocalRing.map_maximalIdeal_le _))
  obtain ⟨q, hq_surj, hqX⟩ := IsLocalRing.exists_surjective_mvPowerSeries_algHom_of_isAdicComplete
    hres x (fun j ↦ hI_le_max (g _).2) hgen
  exact ⟨c, q, hq_surj, fun j ↦ by rw [hqX j]; exact (g _).2⟩
private theorem finite_free_of_mod_uniformizer_isRegular {c : ℕ}
    (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    (hf0 : ∀ i : Fin c, constantCoeff (f i) = 0) {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (hreg_k : IsRegular (MvPowerSeries (Fin c) (𝒪 ⧸ Ideal.span {ϖ}))
      (List.ofFn fun i ↦ MvPowerSeries.map (mk (Ideal.span {ϖ})) (f i))) :
    Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) ∧
      Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) := by
  let 𝔪 := Ideal.span {ϖ}; have := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let k := 𝒪 ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪; let pk := mk 𝔪
  let S := MvPowerSeries (Fin c) 𝒪; let J := Ideal.span (Set.range f); let A := S ⧸ J
  let Sk := MvPowerSeries (Fin c) k; let fk : Fin c → Sk := fun i ↦ MvPowerSeries.map pk (f i)
  let Jk := Ideal.span (Set.range fk); let Ak := Sk ⧸ Jk
  have : IsLocalRing Ak := isLocalRing_quot_zero_const fk fun i ↦ by
    simpa only [fk, MvPowerSeries.constantCoeff_map, hf0 i] using map_zero pk
  have hdim_Sk : ringKrullDim Sk = (c : ℕ) := MvPowerSeries.ringKrullDim_fin_of_field k c
  have hsup_eq := Module.supportDim_add_length_eq_supportDim_of_isRegular (R := Sk) (M := Sk)
    (List.ofFn fk) hreg_k
  rw [List.length_ofFn, Module.supportDim_self_eq_ringKrullDim, hdim_Sk, Ideal.smul_eq_mul,
    Ideal.mul_top, ofList_ofFn_eq_span, Module.supportDim_quotient_eq_ringKrullDim] at hsup_eq
  have : IsArtinianRing Ak := isArtinianRing_iff_krullDimLE_zero.mpr <|
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr <| by
      obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (Module.supportDim_self_eq_ringKrullDim Ak ▸
        Module.supportDim_ne_bot_of_nontrivial Ak Ak)
      have hle := (ringKrullDim_le_of_surjective (mk Jk) mk_surjective).trans_eq hdim_Sk
      lift e to ℕ using fun htop ↦ not_lt_of_ge (htop ▸ he ▸ hle)
        (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top c))
      rw [← he] at hsup_eq ⊢; have hnat : e + c = c := by exact_mod_cast hsup_eq
      rw [show e = 0 by omega, Nat.cast_zero]; rfl
  have hfin_Ak : Module.Finite k Ak := finite_of_isArtinianRing_of_residue_surj fun y ↦ by
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y; obtain ⟨g, rfl⟩ := mk_surjective z
    refine ⟨constantCoeff g, sub_eq_zero.mp <| by
      rw [RingHom.comp_apply, ← map_sub]
      change residue Ak (mk Jk (C (constantCoeff g)) - mk Jk g) = 0
      rw [← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr <|
        (IsLocalRing.map_maximalIdeal_of_surjective (mk Jk) mk_surjective) ▸
          Ideal.mem_map_of_mem _ (by
            rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, IsLocalRing.maximalIdeal_eq_bot,
              Ideal.mem_bot, map_sub, MvPowerSeries.constantCoeff_C, sub_self])⟩
  have hkm := modUniformizerHom_surj_and_ker f ϖ; let psiA := modUniformizerHom f ϖ
  obtain ⟨d, genK, hgenK⟩ := Module.Finite.exists_fin' k Ak
  choose liftA hliftA using fun i : Fin d ↦ hkm.1 (genK (Pi.single i 1))
  let Φ : (Fin d → 𝒪) →ₗ[𝒪] A := ∑ i : Fin d, (LinearMap.proj i).smulRight (liftA i)
  have := isLocalRing_quot_zero_const f hf0; have := MvPowerSeries.isRegularLocalRing_fin c 𝒪
  have := IsLocalRing.isHausdorff_maximalIdeal_of_isNoetherianRing A
  have hHaus_A : IsHausdorff (maximalIdeal 𝒪) A := ⟨fun a ha ↦
    IsHausdorff.haus' (I := maximalIdeal A) a fun n ↦ by
      have han := SModEq.zero.mp (ha n)
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at han
      refine SModEq.zero.mpr (by
        rw [Ideal.smul_eq_mul, Ideal.mul_top]; refine Ideal.pow_right_mono ?_ n han
        rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.span_le,
          Set.singleton_subset_iff, ← IsLocalRing.map_maximalIdeal_of_surjective (mk J)
          mk_surjective]
        exact Ideal.mem_map_of_mem _ (by
          rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff]; change constantCoeff (C ϖ) ∈ _
          rw [MvPowerSeries.constantCoeff_C, hϖ.maximalIdeal_eq]
          exact Ideal.mem_span_singleton_self ϖ))⟩
  have hfin_A : Module.Finite 𝒪 A := Module.Finite.of_surjective Φ <|
    surjective_of_mkQ_comp_surjective (I := maximalIdeal 𝒪) (f := Φ) fun z ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z; obtain ⟨w, hw⟩ := hgenK (psiA a)
      choose v hv using fun i : Fin d ↦ mk_surjective (w i); refine ⟨v, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hϖ.maximalIdeal_eq, Ideal.map_span,
        Set.image_singleton, ← hkm.2, RingHom.mem_ker, map_sub, sub_eq_zero]
      simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      rw [map_sum, ← hw, show w = ∑ i : Fin d, w i • Pi.single i (1 : k) from by
        ext j; simp [Pi.single_apply], map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Algebra.smul_def, map_mul, show psiA (algebraMap 𝒪 A (v i)) = algebraMap k Ak (pk (v i))
          from by change mk Jk (MvPowerSeries.map pk (C _)) = _; rw [MvPowerSeries.map_C]; rfl,
          hv i, hliftA i, map_smul, Algebra.smul_def]
  obtain ⟨r, _, hXr⟩ := X_pow_mem_of_isArtinianRing (Jk := Jk)
  have hreg_Cϖ := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mp
    ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).mp
      (isRegular_ofFn_append_C_of_X_pow_mem_mod f hf0 hϖ hXr).toIsWeaklyRegular).2
  let eJ := Submodule.quotEquivOfEq _ _ (show Ideal.ofList (List.ofFn f) • (⊤ : Submodule S S) = J
    by rw [Ideal.smul_eq_mul, Ideal.mul_top, ofList_ofFn_eq_span])
  have hϖ_reg_A : IsSMulRegular A ϖ := fun a₁ a₂ h ↦ eJ.symm.injective <| hreg_Cϖ <| by
    have hsmul (x : A) : (C ϖ : S) • eJ.symm x = eJ.symm (ϖ • x) := eJ.injective <| by
      rw [map_smul, eJ.apply_symm_apply, eJ.apply_symm_apply, Algebra.smul_def, Algebra.smul_def]
      rfl
    change (C ϖ : S) • eJ.symm a₁ = (C ϖ : S) • eJ.symm a₂
    rw [hsmul a₁, hsmul a₂, show ϖ • a₁ = ϖ • a₂ from h]
  have htf_A : Module.IsTorsionFree 𝒪 A := ⟨fun {a} ha ↦ by
    have ha0 : a ≠ 0 := fun h0 ↦ one_ne_zero ((h0 ▸ ha).left (by simp))
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    exact (show IsSMulRegular A (u : 𝒪) from fun x y h ↦ by
      simpa [Units.smul_def, smul_smul] using congrArg (u⁻¹ • ·) h).mul (hϖ_reg_A.pow n)⟩
  exact ⟨hfin_A, Module.free_of_finite_type_torsion_free'⟩
/-- **Lenstra CI Approximation**: finite local `(R, π_R)` (`|I_R/I_R²| < ⊤`) lifts to a CI `A`. -/
theorem exists_completeIntersection_approximation {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra 𝒪 R] [Module.Finite 𝒪 R] (π_R : R →ₐ[𝒪] 𝒪)
    (hfin : Module.length 𝒪 (Ideal.Cotangent (heckeAugIdeal π_R)) < ⊤) :
    ∃ (c : ℕ) (f : Fin c → MvPowerSeries (Fin c) 𝒪)
      (_ : Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)))
      (_ : Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)))
      (ψ_R : (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)) →ₐ[𝒪] R),
      Function.Surjective ψ_R ∧ (∀ i : Fin c, constantCoeff (f i) = 0) ∧
      (∀ j : Fin c, π_R (ψ_R (mk (Ideal.span (Set.range f)) (X j))) = 0) ∧
      Function.Bijective (augCotangentMap ψ_R π_R) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨c, q_R, hq_surj, hqX⟩ := exists_mvPowerSeries_surjection_of_finite_local π_R
  let S := MvPowerSeries (Fin c) 𝒪; let K := RingHom.ker q_R.toRingHom
  let linPart : S →ₗ[𝒪] (Fin c → 𝒪) := LinearMap.pi fun j : Fin c ↦ coeff (Finsupp.single j 1)
  let N : Submodule 𝒪 (Fin c → 𝒪) := (K.restrictScalars 𝒪).map linPart
  have htor_quot : Module.IsTorsion 𝒪 ((Fin c → 𝒪) ⧸ N) := isTorsion_of_length_lt_top_dvr
    (by rwa [← (augCotangentEquivQuotLinPart q_R hq_surj π_R hqX).length_eq])
  have hrank_N : Module.finrank 𝒪 N = c := by
    refine le_antisymm (by simpa only [Module.finrank_fin_fun] using Submodule.finrank_le N) ?_
    choose a ha_ne ha_mem using fun j : Fin c ↦
      show ∃ a : 𝒪, a ≠ 0 ∧ a • Pi.single j (1 : 𝒪) ∈ N by
        obtain ⟨⟨a, ha⟩, hax⟩ := @htor_quot (Submodule.Quotient.mk (Pi.single j 1))
        exact ⟨a, nonZeroDivisors.ne_zero ha,
          (Submodule.Quotient.mk_eq_zero N).mp (Submodule.Quotient.mk_smul N a _ ▸ hax)⟩
    simpa only [Fintype.card_fin] using LinearIndependent.fintype_card_le_finrank
      (Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
        have hj := congr_fun (congrArg Subtype.val hg) j
        simp only [Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply, Finset.sum_apply,
          Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, ZeroMemClass.coe_zero, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_right (ha_ne j) :
          LinearIndependent 𝒪 (fun j : Fin c ↦ (⟨a j • Pi.single j 1, ha_mem j⟩ : N)))
  have : Module.Free 𝒪 N := Module.free_of_finite_type_torsion_free'
  let bN : Module.Basis (Fin c) 𝒪 N := (Module.finBasis 𝒪 N).reindex (finCongr hrank_N)
  choose g₀ hg₀_K hg₀_lin using fun i : Fin c ↦ (Submodule.mem_map.mp (bN i).2)
  let 𝔪 := Ideal.span {ϖ}; have : 𝔪.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let k := 𝒪 ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪; let pk := mk 𝔪
  let Sk := MvPowerSeries (Fin c) k; let red : S →+* Sk := MvPowerSeries.map pk
  have hred_surj := mvPowerSeries_map_mk_surjective (c := c) 𝔪
  let L₀ : Ideal S := K ⊓ MvPowerSeries.augIdeal 𝒪 c ^ 2; let Lk := L₀.map red
  have hmax_le_rad : maximalIdeal Sk ≤ Lk.radical := by
    let Rk := R ⧸ Ideal.span {algebraMap 𝒪 R ϖ}; let _ := quotientModAlgebra (𝒪 := 𝒪) (R := R) ϖ
    have := isLocalHom_of_aug π_R; have := finite_mod_span_singleton (R := R) ϖ
    have : IsLocalRing Rk := IsLocalRing.isLocalRing_quotient (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (IsLocalRing.map_maximalIdeal_le (algebraMap 𝒪 R)
        (Ideal.mem_map_of_mem _ (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)))))
    have : IsArtinianRing Rk := isArtinian_of_tower k inferInstance
    obtain ⟨m₀, hm₀⟩ : IsNilpotent (maximalIdeal Rk) :=
      Ring.KrullDimLE.nilradical_eq_maximalIdeal Rk ▸ IsArtinianRing.isNilpotent_nilradical Rk
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin c), Ideal.span_le]; rintro _ ⟨j, rfl⟩
    have hmk_max : mk (Ideal.span {algebraMap 𝒪 R ϖ}) (q_R (X j)) ∈ maximalIdeal Rk := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective
        (mk (Ideal.span {algebraMap 𝒪 R ϖ})) mk_surjective]
      exact Ideal.mem_map_of_mem _ (by_contra fun hnot ↦
        not_isUnit_zero (hqX j ▸ (IsLocalRing.notMem_maximalIdeal.mp hnot).map π_R))
    have hpow0 : mk (Ideal.span {algebraMap 𝒪 R ϖ}) (q_R ((X j) ^ (m₀ + 1))) = 0 := by
      rw [map_pow, map_pow]; have hp := Ideal.pow_le_pow_right (Nat.le_succ m₀)
        (Ideal.pow_mem_pow hmk_max (m₀ + 1)); rwa [hm₀, Ideal.zero_eq_bot, Ideal.mem_bot] at hp
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (eq_zero_iff_mem.mp hpow0)
    obtain ⟨u, hu⟩ := hq_surj t; let z : S := (X j) ^ (m₀ + 1) - C ϖ * u
    have hzK : z ∈ K := by
      change q_R z = 0
      rw [map_sub, map_mul, show q_R (C ϖ) = algebraMap 𝒪 R ϖ from q_R.commutes ϖ, hu, ht, sub_self]
    refine ⟨2 * (m₀ + 1), ?_⟩
    rw [← show red (z ^ 2) = (X j : Sk) ^ (2 * (m₀ + 1)) by
      rw [map_pow, map_sub, map_pow, MvPowerSeries.map_X, map_mul, MvPowerSeries.map_C,
        eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ), map_zero, zero_mul,
        sub_zero, ← pow_mul, mul_comm]]
    exact Ideal.mem_map_of_mem red ⟨by rw [sq]; exact Ideal.mul_mem_left K z hzK,
      Ideal.pow_mem_pow (MvPowerSeries.mem_augIdeal_iff.mpr <| by
        rw [← aug_apply_surj_eq_constantCoeff q_R π_R hqX z, show q_R z = 0 from hzK, map_zero]) 2⟩
  have : IsRegularLocalRing Sk := MvPowerSeries.isRegularLocalRing_fin c k
  have hCM_Sk : Module.IsCohenMacaulay Sk Sk := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hdim_Sk : ringKrullDim Sk = (c : ℕ) := MvPowerSeries.ringKrullDim_fin_of_field k c
  have hmem_max {s : S} (hs : s ∈ K) : red s ∈ maximalIdeal Sk := by
    rw [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, IsLocalRing.maximalIdeal_eq_bot,
      Ideal.mem_bot]; change constantCoeff (MvPowerSeries.map pk s) = 0
    rw [MvPowerSeries.constantCoeff_map, ← aug_apply_surj_eq_constantCoeff q_R π_R hqX,
      show q_R s = 0 from hs, map_zero, map_zero]
  have hind (m : ℕ) : ∀ (hmc : m ≤ c), ∃ pref : Fin m → S,
      (∀ i : Fin m, pref i - g₀ (Fin.castLE hmc i) ∈ L₀) ∧
      IsRegular Sk (List.ofFn fun i : Fin m ↦ red (pref i)) := by
    induction m with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, IsRegular.nil Sk Sk⟩
    | succ m ih =>
      intro hmc; obtain ⟨pref, hpref_L, hpref_reg⟩ := ih (Nat.le_of_succ_le hmc)
      let rs := List.ofFn fun i : Fin m ↦ red (pref i)
      let M_m := Sk ⧸ (Ideal.ofList rs • (⊤ : Submodule Sk Sk))
      have hM_CM := (Module.isCohenMacaulay_quotient_ofList_smul_iff rs hpref_reg).mpr hCM_Sk
      have hdim_M : Module.supportDim Sk M_m + (m : WithBot ℕ∞) = (c : WithBot ℕ∞) := by
        simpa only [rs, List.length_ofFn, Module.supportDim_self_eq_ringKrullDim, hdim_Sk] using
          Module.supportDim_add_length_eq_supportDim_of_isRegular (R := Sk) (M := Sk) rs hpref_reg
      have hAss_fin := associatedPrimes.finite Sk M_m
      obtain ⟨yk, hyk_Lk, hyk_avoid⟩ := exists_add_not_mem_biUnion_primes hAss_fin.toFinset
        (fun p hp ↦ (AssociatedPrimes.mem_iff.mp (hAss_fin.mem_toFinset.mp hp)).isPrime)
        (red (g₀ ⟨m, hmc⟩)) Lk fun p hp ⟨_, hLkp⟩ ↦ by
          have hp_ass := AssociatedPrimes.mem_iff.mp (hAss_fin.mem_toFinset.mp hp)
          have hp_eq : p = maximalIdeal Sk := le_antisymm
            (IsLocalRing.le_maximalIdeal hp_ass.isPrime.ne_top)
            (hmax_le_rad.trans ((Ideal.radical_mono hLkp).trans_eq hp_ass.isPrime.radical))
          have hdim_p := hM_CM.ringKrullDim_quotient_eq_supportDim hp_ass
          rw [hp_eq, @ringKrullDim_eq_zero_of_field _ (Ideal.Quotient.field _)] at hdim_p
          rw [← hdim_p, zero_add] at hdim_M; have hm_eq : m = c := by exact_mod_cast hdim_M
          omega
      obtain ⟨y, hyL₀, rfl⟩ := (Ideal.mem_map_iff_of_surjective red hred_surj).mp hyk_Lk
      let fm : S := g₀ ⟨m, hmc⟩ + y; let pref' : Fin (m + 1) → S := Fin.snoc pref fm
      have hpref'_L (i : Fin (m + 1)) : pref' i - g₀ (Fin.castLE hmc i) ∈ L₀ :=
        Fin.lastCases (by
          simp only [pref', fm, Fin.snoc_last,
            show Fin.castLE hmc (Fin.last m) = ⟨m, hmc⟩ from rfl, add_sub_cancel_left]; exact hyL₀)
          (fun j ↦ by simp only [pref', Fin.snoc_castSucc]; exact hpref_L j) i
      have hfm_reg : IsSMulRegular M_m (red fm) := by_contra fun hnot ↦ by
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp
          (by rw [biUnion_associatedPrimes_eq_compl_regular Sk M_m]; exact hnot :
            red fm ∈ ⋃ p ∈ associatedPrimes Sk M_m, (p : Set Sk))
        exact hyk_avoid p (hAss_fin.mem_toFinset.mpr hp)
          (by simpa only [fm, map_add, SetLike.mem_coe] using hxp)
      have hofFn_snoc : (List.ofFn fun i : Fin (m + 1) ↦ red (pref' i)) = rs ++ [red fm] :=
        List.ext_getElem (by simp [rs]) fun k _ hk2 ↦ by
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, rs]
          split_ifs with hk
          · simp [pref', Fin.snoc, hk]
          · obtain rfl : k = m := by simp [rs] at hk2; omega
            simp [pref', Fin.snoc]
      refine ⟨pref', hpref'_L, (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
          fun r hr ↦ by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
            exact hmem_max ((sub_add_cancel (pref' i) (g₀ (Fin.castLE hmc i))) ▸
              Ideal.add_mem K (hpref'_L i).1 (hg₀_K _))).mpr <|
        by rw [hofFn_snoc, RingTheory.Sequence.isWeaklyRegular_append_iff]
           exact ⟨hpref_reg.toIsWeaklyRegular,
             (RingTheory.Sequence.isWeaklyRegular_singleton_iff M_m (red fm)).mpr hfm_reg⟩⟩
  obtain ⟨f, hf_L₀, hf_reg_k⟩ := hind c le_rfl
  have hf_K (i : Fin c) : f i ∈ K :=
    (sub_add_cancel (f i) (g₀ i)) ▸ Ideal.add_mem K (hf_L₀ i).1 (hg₀_K i)
  have hf0 (i : Fin c) : constantCoeff (f i) = 0 := by
    rw [← aug_apply_surj_eq_constantCoeff q_R π_R hqX, show q_R (f i) = 0 from hf_K i, map_zero]
  obtain ⟨hfin_A, hfree_A⟩ := finite_free_of_mod_uniformizer_isRegular f hf0 hϖ hf_reg_k
  let J := Ideal.span (Set.range f)
  let ψ_R : (S ⧸ J) →ₐ[𝒪] R := liftₐ J q_R fun _ ha ↦
    (Ideal.span_le (I := K)).mpr (by rintro _ ⟨i, rfl⟩; exact hf_K i) ha
  have hψ_surj : Function.Surjective ψ_R := fun r ↦ let ⟨g, hg⟩ := hq_surj r; ⟨mk J g, hg⟩
  have hlin_sq : ∀ z ∈ MvPowerSeries.augIdeal 𝒪 c ^ 2, linPart z = 0 := fun z hz ↦ by
    rw [pow_two] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb ↦ funext fun j ↦ by
      change coeff (Finsupp.single j 1) (a * b) = 0
      rw [coeff_single_one_mul_of_right_zero a b (MvPowerSeries.mem_augIdeal_iff.mp hb) j,
        MvPowerSeries.mem_augIdeal_iff.mp ha, zero_mul])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
  have hlin_f (i : Fin c) : linPart (f i) = (bN i : Fin c → 𝒪) := by
    have h0 := hlin_sq _ (hf_L₀ i).2; rw [map_sub, sub_eq_zero] at h0; rw [h0]; exact hg₀_lin i
  have hker_le_sq : RingHom.ker ψ_R.toRingHom ≤ heckeAugIdeal (π_R.comp ψ_R) ^ 2 := fun a ha ↦ by
    obtain ⟨g, rfl⟩ := mk_surjective a; have hgK : g ∈ K := ha
    let w i := bN.repr ⟨linPart g, ⟨g, hgK, rfl⟩⟩ i; let g' : S := g - ∑ i : Fin c, C (w i) * f i
    have hsum_lin : linPart (∑ i : Fin c, C (w i) * f i) = linPart g := by
      rw [map_sum]
      simp_rw [show ∀ i : Fin c, linPart (C (w i) * f i) = w i • (bN i : Fin c → 𝒪) from fun i ↦
        funext fun k ↦ by rw [← hlin_f i]; exact MvPowerSeries.coeff_C_mul _ (f i) (w i)]
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (bN.sum_repr ⟨linPart g, ⟨g, hgK, rfl⟩⟩)
    rw [show mk J g = mk J g' from Ideal.Quotient.eq.mpr <| by
      rw [show g - g' = ∑ i : Fin c, C (w i) * f i by simp [g']]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)]
    refine mem_augIdeal_sq_of_linPart_eq_zero (mkₐ 𝒪 J) (π_R.comp ψ_R) hqX (by
      rw [map_sub, ← aug_apply_surj_eq_constantCoeff q_R π_R hqX, show q_R g = 0 from hgK, map_zero,
        zero_sub, neg_eq_zero, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hf0 i, mul_zero])
      fun j ↦ congr_fun (show linPart g' = 0 by rw [map_sub, hsum_lin, sub_self]) j
  exact ⟨c, f, hfin_A, hfree_A, ψ_R, hψ_surj, hf0, hqX,
    ⟨LinearMap.ker_eq_bot.mp ((ker_augCotangentMap_eq_bot_iff hψ_surj π_R).mpr hker_le_sq),
      augCotangentMap_surjective hψ_surj π_R⟩⟩
/-- **Wiles–Lenstra–Diamond Lower Bound**: `|𝒪/η_T| ≤ |Φ_R|`, `Fitt_0(Φ_R) ≤ η_T = Fitt_0(C_0)`. -/
theorem wiles_lenstra_diamond_lower_bound {R T : Type*} [CommRing R] [IsLocalRing R] [Algebra 𝒪 R]
    [Module.Finite 𝒪 R] [Algebra R 𝒪] [IsScalarTower 𝒪 R 𝒪] [CommRing T] [Algebra 𝒪 T]
    (φ : R →ₐ[𝒪] T) (hφ : Function.Surjective φ) (π_T : T →ₐ[𝒪] 𝒪)
    (hcomm : π_T.comp φ = IsScalarTower.toAlgHom 𝒪 R 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T) ≤ Module.length 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) ∧
      ∃ (_ : Module.Finite 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪])) (_ : Module.Finite 𝒪 (CongruenceModule π_T)),
        TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) 0 ≤ hidaCongruenceIdeal π_T ∧
        TauCeti.fittingIdeal 𝒪 (CongruenceModule π_T) 0 = hidaCongruenceIdeal π_T := by
  let π_R := IsScalarTower.toAlgHom 𝒪 R 𝒪; let eK := @augCotangentEquivKaehlerTensor 𝒪 R _ _ _ _ _
  obtain ⟨_, hfinK⟩ := finite_cotangent_and_kaehler (𝒪 := 𝒪) (R := R)
  have hfinC0 := Module.Finite.equiv (congruenceModuleEquivQuotEta π_T).symm.toLinearEquiv
  by_cases hlen : Module.length 𝒪 (heckeAugIdeal π_R).Cotangent < ⊤
  · obtain ⟨c, f, _, _, ψ_R, hψ_surj, hf0, hψX, hcot_bij⟩ :=
      exists_completeIntersection_approximation π_R hlen
    have hcomp_eq : π_T.comp (φ.comp ψ_R) = π_R.comp ψ_R :=
      AlgHom.ext fun _ ↦ AlgHom.congr_fun hcomm _
    obtain ⟨_, hfit_le, hlen_le⟩ := wiles_numerical_bound_of_ci_surjection f hf0 (φ.comp ψ_R)
      (hφ.comp hψ_surj) π_T (fun j ↦ by
        change (π_T.comp (φ.comp ψ_R)) _ = 0; rw [hcomp_eq]; exact hψX j)
    let eCot := LinearEquiv.ofBijective (augCotangentMap ψ_R π_R) hcot_bij
    have : Module.Finite 𝒪 (heckeAugIdeal (π_R.comp ψ_R)).Cotangent := Module.Finite.equiv eCot.symm
    let eI : (heckeAugIdeal (π_R.comp ψ_R)).Cotangent ≃ₗ[𝒪]
        (heckeAugIdeal (π_T.comp (φ.comp ψ_R))).Cotangent := by rw [hcomp_eq]
    exact ⟨by rw [eK.symm.length_eq, ← eCot.length_eq, ← hcomp_eq]; exact hlen_le, hfinK, hfinC0,
      by rw [TauCeti.fittingIdeal_congr eK.symm 0, ← TauCeti.fittingIdeal_congr eCot 0,
        TauCeti.fittingIdeal_congr eI 0]; exact hfit_le, fittingIdeal_zero_congruenceModule π_T⟩
  · have hbot : TauCeti.fittingIdeal 𝒪 (heckeAugIdeal π_R).Cotangent 0 = ⊥ := by_contra fun hne ↦
      hlen (dvr_length_lt_top_and_fitting_of_isTorsion
        (isTorsion_of_fittingIdeal_zero_ne_bot hne)).1
    exact ⟨by rw [eK.symm.length_eq, eq_top_iff.mpr (not_lt.mp hlen)]; exact le_top, hfinK, hfinC0,
      by rw [TauCeti.fittingIdeal_congr eK.symm 0, hbot]; exact bot_le,
      fittingIdeal_zero_congruenceModule π_T⟩
end CompleteDVR
section CompleteDVRSameUniverse
variable {𝒪 R T : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [CommRing R] [IsLocalRing R] [Algebra 𝒪 R]
  [Module.Finite 𝒪 R] [Algebra R 𝒪] [IsScalarTower 𝒪 R 𝒪] [CommRing T] [Algebra 𝒪 T]
  [Module.Finite 𝒪 T] [Module.Free 𝒪 T]
/-- **Wiles–Lenstra–Diamond Criterion**: `|Φ_R| ≤ |𝒪/η_T|` (`η_T ≠ ⊥`) implies `R ≃ T` CI. -/
theorem wiles_lenstra_diamond_numerical_criterion (φ : R →ₐ[𝒪] T) (hφ : Function.Surjective φ)
    (π_T : T →ₐ[𝒪] 𝒪) (hcomm : π_T.comp φ = IsScalarTower.toAlgHom 𝒪 R 𝒪)
    (hη : hidaCongruenceIdeal π_T ≠ ⊥)
    (hbound : Module.length 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) ≤ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T)) :
    Function.Bijective φ ∧ Algebra.IsPowerSeriesCompleteIntersection 𝒪 R ∧
      Algebra.IsPowerSeriesCompleteIntersection 𝒪 T ∧ IsLocalRing.IsCompleteIntersection R ∧
      (∀ [IsLocalRing T], IsLocalRing.IsCompleteIntersection T) ∧
      Module.length 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) = Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T) ∧
      ∃ (_ : Module.Finite 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪])) (_ : Module.Finite 𝒪 (CongruenceModule π_T)),
        TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) 0 = hidaCongruenceIdeal π_T ∧
        TauCeti.fittingIdeal 𝒪 (CongruenceModule π_T) 0 = hidaCongruenceIdeal π_T := by
  let π_R := IsScalarTower.toAlgHom 𝒪 R 𝒪; let eK := @augCotangentEquivKaehlerTensor 𝒪 R _ _ _ _ _
  have hcot_le : Module.length 𝒪 (heckeAugIdeal π_R).Cotangent ≤
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal π_T) := by rwa [← eK.symm.length_eq]
  obtain ⟨c, f, _, _, ψ_R, hψ_surj, hf0, hψX, hcot_bij⟩ :=
    exists_completeIntersection_approximation π_R
      (lt_of_le_of_lt hcot_le (dvr_length_quot_ne_bot_lt_top hη))
  have hcomp_eq : π_T.comp (φ.comp ψ_R) = π_R.comp ψ_R :=
    AlgHom.ext fun _ ↦ AlgHom.congr_fun hcomm _
  let eCot := LinearEquiv.ofBijective (augCotangentMap ψ_R π_R) hcot_bij
  obtain ⟨hφψ_bij, hCI_T, hlen_A, _, hfit_A⟩ := wiles_numerical_criterion_of_ci_surjection f hf0
    (φ.comp ψ_R) (hφ.comp hψ_surj) π_T
    (fun j ↦ by change (π_T.comp (φ.comp ψ_R)) _ = 0; rw [hcomp_eq]; exact hψX j) hη
    (by rw [hcomp_eq, eCot.length_eq]; exact hcot_le)
  have hφ_bij : Function.Bijective φ := ⟨fun r₁ r₂ h ↦ by
    obtain ⟨a₁, rfl⟩ := hψ_surj r₁; obtain ⟨a₂, rfl⟩ := hψ_surj r₂
    exact congrArg ψ_R (hφψ_bij.1 h), hφ⟩
  let eRT := AlgEquiv.ofBijective φ hφ_bij
  let eAR := AlgEquiv.ofBijective ψ_R ⟨Function.Injective.of_comp hφψ_bij.1, hψ_surj⟩
  have := IsAdicComplete.of_finite_of_isLocalRing 𝒪 R
  have := MvPowerSeries.isRegularLocalRing_fin c 𝒪
  have hLocCI_R : IsLocalRing.IsCompleteIntersection R :=
    ⟨IsNoetherianRing.of_finite 𝒪 R, MvPowerSeries (Fin c) 𝒪, inferInstance, inferInstance,
      List.ofFn f, (isRegular_of_finite_free_quotient f hf0).1,
      ⟨(AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm.toRingEquiv.trans
        (eAR.symm.toRingEquiv.trans (Ideal.quotEquivOfEq (ofList_ofFn_eq_span f).symm))⟩⟩
  obtain ⟨_, hfinK⟩ := finite_cotangent_and_kaehler (𝒪 := 𝒪) (R := R)
  have := Module.Finite.equiv eCot.symm
  let eI : (heckeAugIdeal (π_R.comp ψ_R)).Cotangent ≃ₗ[𝒪]
      (heckeAugIdeal (π_T.comp (φ.comp ψ_R))).Cotangent := by rw [hcomp_eq]
  refine ⟨hφ_bij,
    @Algebra.IsPowerSeriesCompleteIntersection.of_algEquiv 𝒪 T _ _ _ _ _ _ hCI_T eRT.symm,
    hCI_T, hLocCI_R, fun [IsLocalRing T] ↦ (RingEquiv.isCompleteIntersection_iff eRT.toRingEquiv).mp
      hLocCI_R, by rw [eK.symm.length_eq, ← eCot.length_eq, ← hcomp_eq]; exact hlen_A, hfinK,
    Module.Finite.equiv (congruenceModuleEquivQuotEta π_T).symm.toLinearEquiv,
    by rw [TauCeti.fittingIdeal_congr eK.symm 0, ← TauCeti.fittingIdeal_congr eCot 0,
      TauCeti.fittingIdeal_congr eI 0]; exact hfit_A, fittingIdeal_zero_congruenceModule π_T⟩
/-- **Fitting-Ideal Criterion**: `η_T ≠ ⊥` and `Fitt_0(C_0(T)) ≤ Fitt_0(Φ_R)` imply `R ≃ T` CI. -/
theorem wiles_lenstra_diamond_fitting_criterion (φ : R →ₐ[𝒪] T) (hφ : Function.Surjective φ)
    (π_T : T →ₐ[𝒪] 𝒪) (hcomm : π_T.comp φ = IsScalarTower.toAlgHom 𝒪 R 𝒪)
    (hη : hidaCongruenceIdeal π_T ≠ ⊥)
    [Module.Finite 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪])] [Module.Finite 𝒪 (CongruenceModule π_T)]
    (hfit_le : TauCeti.fittingIdeal 𝒪 (CongruenceModule π_T) 0 ≤
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) 0) :
    Function.Bijective φ ∧ Algebra.IsPowerSeriesCompleteIntersection 𝒪 R ∧
      Algebra.IsPowerSeriesCompleteIntersection 𝒪 T ∧ IsLocalRing.IsCompleteIntersection R ∧
      (∀ [IsLocalRing T], IsLocalRing.IsCompleteIntersection T) ∧
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[R] Ω[R⁄𝒪]) 0 = hidaCongruenceIdeal π_T := by
  rw [fittingIdeal_zero_congruenceModule π_T] at hfit_le
  obtain ⟨hlen_lt, hfit_pow⟩ := dvr_length_lt_top_and_fitting_of_isTorsion
    (isTorsion_of_fittingIdeal_zero_ne_bot fun h0 ↦ hη (le_bot_iff.mp (h0 ▸ hfit_le)))
  obtain ⟨hbij, hCI_R, hCI_T, hLocR, hLocT, _, _, _, hfit_eq, _⟩ :=
    wiles_lenstra_diamond_numerical_criterion φ hφ π_T hcomm hη (by
      have hq_le := dvr_ideal_le_iff_length_quot_ge.mp hfit_le
      rwa [hfit_pow, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
        ENat.natCast_toNat hlen_lt.ne] at hq_le)
  exact ⟨hbij, hCI_R, hCI_T, hLocR, hLocT, hfit_eq⟩
end CompleteDVRSameUniverse
end PresentationFreeCriterion
section RealizationAndSharpness
/-- **Rank-2 `ℤ_[ℓ]` CI Realization**: `ℤ_[ℓ]⟦X₀⟧/(X₀²-ℓ^d X₀)` has `η = (ℓ^d)` and `|Φ| = d`. -/
theorem padic_congruence_rankTwo_completeIntersection (ℓ : ℕ) [Fact ℓ.Prime] {d : ℕ} (hd : 1 ≤ d) :
    let f : Fin 1 → MvPowerSeries (Fin 1) ℤ_[ℓ] := fun _ ↦ X 0 ^ 2 - C ((ℓ : ℤ_[ℓ]) ^ d) * X 0
    let A := MvPowerSeries (Fin 1) ℤ_[ℓ] ⧸ Ideal.span (Set.range f)
    ∃ (_ : Module.Finite ℤ_[ℓ] A) (_ : Module.Free ℤ_[ℓ] A) (_ : IsLocalRing A)
      (π_A : A →ₐ[ℤ_[ℓ]] ℤ_[ℓ]), π_A (mk (Ideal.span (Set.range f)) (X 0)) = 0 ∧
      Algebra.IsPowerSeriesCompleteIntersection ℤ_[ℓ] A ∧
      hidaCongruenceIdeal π_A = Ideal.span {(ℓ : ℤ_[ℓ]) ^ d} ∧ hidaCongruenceIdeal π_A ≠ ⊥ ∧
      Module.length ℤ_[ℓ] (Ideal.Cotangent (heckeAugIdeal π_A)) = (d : ℕ∞) ∧
      Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ hidaCongruenceIdeal π_A) = (d : ℕ∞) ∧
      ∃ (_ : Module.Finite ℤ_[ℓ] (CongruenceModule π_A)),
        TauCeti.fittingIdeal ℤ_[ℓ] (CongruenceModule π_A) 0 = Ideal.span {(ℓ : ℤ_[ℓ]) ^ d} := by
  intro f A; let J := Ideal.span (Set.range f)
  have hℓ_irr : Irreducible (ℓ : ℤ_[ℓ]) := PadicInt.irreducible_p; let 𝔪 := Ideal.span {(ℓ : ℤ_[ℓ])}
  have : 𝔪.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hℓ_irr
  let k := ℤ_[ℓ] ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪; let pk := mk 𝔪
  have hf0 (i : Fin 1) : constantCoeff (f i) = 0 := by simp [f, sq]
  have hreg_k : IsRegular (MvPowerSeries (Fin 1) k)
      (List.ofFn fun i : Fin 1 ↦ MvPowerSeries.map pk (f i)) := by
    have hpkℓ : pk (ℓ : ℤ_[ℓ]) = 0 := eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [show (List.ofFn fun i : Fin 1 ↦ MvPowerSeries.map pk (f i)) =
        [(X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2] from by
      simp only [List.ofFn_succ, List.ofFn_zero, f, map_sub, map_pow, MvPowerSeries.map_X,
        map_mul, MvPowerSeries.map_C, hpkℓ, zero_pow (by omega : d ≠ 0), map_zero, zero_mul,
        sub_zero]]
    exact MvPowerSeries.isRegular_X_zero_sq k
  obtain ⟨hfinA, hfreeA⟩ := finite_free_of_mod_uniformizer_isRegular f hf0 hℓ_irr hreg_k
  let π_A : A →ₐ[ℤ_[ℓ]] ℤ_[ℓ] := liftₐ J (MvPowerSeries.augAlgHom ℤ_[ℓ] 1) fun _ ha ↦
    (Ideal.span_le (I := RingHom.ker (MvPowerSeries.augAlgHom ℤ_[ℓ] 1).toRingHom)).mpr
      (by rintro _ ⟨i, rfl⟩; exact hf0 i) ha
  have hπX_all (j : Fin 1) : π_A (mk J (X j)) = 0 := by
    fin_cases j; exact MvPowerSeries.constantCoeff_X 0
  have hdet_eq : (powerSeriesJacobianMatrix f).det = -((ℓ : ℤ_[ℓ]) ^ d) := by
    rw [Matrix.det_fin_one]
    change coeff (Finsupp.single (0 : Fin 1) 1) (X 0 ^ 2 - C ((ℓ : ℤ_[ℓ]) ^ d) * X 0) = _
    rw [map_sub, MvPowerSeries.coeff_X_pow,
      ite_eq_right (fun h ↦ by have := Finsupp.ext_iff.mp h 0; simp at this),
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_index_single_self_X, mul_one, zero_sub]
  have hη_eq : hidaCongruenceIdeal π_A = Ideal.span {(ℓ : ℤ_[ℓ]) ^ d} := by
    obtain ⟨hδ_ann, hπδ⟩ := cramer_mem_ann_and_pi f π_A hf0 hπX_all
    refine le_antisymm ?_ (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← Ideal.neg_mem_iff, ← hdet_eq,
        ← hπδ, hidaCongruenceIdeal_eq_map]; exact Ideal.mem_map_of_mem π_A.toRingHom hδ_ann)
    rw [hidaCongruenceIdeal_eq_map, Ideal.map_le_iff_le_comap]; intro a ha
    obtain ⟨g, rfl⟩ := mk_surjective a
    have hJ_span : J = Ideal.span {f 0} := by simp [J, f, Set.range_const]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hJ_span ▸ eq_zero_iff_mem.mp
      (show mk J (g * X 0) = 0 from by
        rw [map_mul]; exact Submodule.mem_annihilator.mp ha (mk J (X 0)) (hπX_all 0)))
    have hmul : (g - u * (X 0 - C ((ℓ : ℤ_[ℓ]) ^ d))) * X 0 = 0 := by
      rw [sub_mul, sub_eq_zero, hu]; dsimp only [f]; ring
    have hg_eq := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp
      (MvPowerSeries.X_mem_nonZeroDivisors (i := (0 : Fin 1)))).2 _ hmul)
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]; refine ⟨-(constantCoeff u), ?_⟩
    change constantCoeff g = _
    rw [hg_eq, map_mul, map_sub, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_C]; ring
  have hℓd_ne : (ℓ : ℤ_[ℓ]) ^ d ≠ 0 := pow_ne_zero d hℓ_irr.ne_zero
  have hlen_η : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ hidaCongruenceIdeal π_A) = (d : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq (hidaCongruenceIdeal π_A) (maximalIdeal ℤ_[ℓ] ^ d) (by
      rw [hη_eq, hℓ_irr.maximalIdeal_eq, Ideal.span_singleton_pow])).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  exact ⟨hfinA, hfreeA, isLocalRing_quot_zero_const f hf0, π_A, hπX_all 0,
    (isRegular_of_finite_free_quotient f hf0).2, hη_eq,
    by rw [hη_eq, ne_eq, Ideal.span_singleton_eq_bot]; exact hℓd_ne,
    by rw [(ciCotangentEquivCoker f π_A hf0 hπX_all).length_eq,
      dvr_length_quotient_range_mulVecLin _ (hdet_eq ▸ neg_ne_zero.mpr hℓd_ne), hdet_eq,
      Ideal.span_singleton_neg, ← hη_eq, hlen_η], hlen_η,
    Module.Finite.equiv (congruenceModuleEquivQuotEta π_A).symm.toLinearEquiv,
    by rw [fittingIdeal_zero_congruenceModule π_A, hη_eq]⟩
/-- **Gap-1 Sharpness**: `ℤ_[ℓ]⟦X₀⟧/(X₀²-ℓ X₀) ↠ ℤ_[ℓ]` has `|Φ_R| = 1 > 0` and fails. -/
theorem not_bijective_aug_of_strict_cotangent_bound (ℓ : ℕ) [Fact ℓ.Prime] :
    let f : Fin 1 → MvPowerSeries (Fin 1) ℤ_[ℓ] := fun _ ↦ X 0 ^ 2 - C (ℓ : ℤ_[ℓ]) * X 0
    let R := MvPowerSeries (Fin 1) ℤ_[ℓ] ⧸ Ideal.span (Set.range f)
    ∃ (_ : Module.Finite ℤ_[ℓ] R) (_ : IsLocalRing R) (φ : R →ₐ[ℤ_[ℓ]] ℤ_[ℓ]),
      Function.Surjective φ ∧
      Module.length ℤ_[ℓ] (Ideal.Cotangent (heckeAugIdeal ((AlgHom.id ℤ_[ℓ] ℤ_[ℓ]).comp φ))) = 1 ∧
      Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ hidaCongruenceIdeal (AlgHom.id ℤ_[ℓ] ℤ_[ℓ])) = 0 ∧
      ¬ Function.Bijective φ := by
  intro f R; have h1 := padic_congruence_rankTwo_completeIntersection ℓ (d := 1) le_rfl
  dsimp only at h1; have hpow : (fun _ : Fin 1 ↦ (X 0 : MvPowerSeries (Fin 1) ℤ_[ℓ]) ^ 2 -
      C ((ℓ : ℤ_[ℓ]) ^ 1) * X 0) = f := funext fun _ ↦ by simp [f]
  rw [hpow] at h1; obtain ⟨hfin, _, hloc, π_R, _, _, _, _, hcot_eq, _, _⟩ := h1
  rw [Nat.cast_one] at hcot_eq
  have hη_id : hidaCongruenceIdeal (AlgHom.id ℤ_[ℓ] ℤ_[ℓ]) = ⊤ := by
    rw [hidaCongruenceIdeal_eq_map, Ideal.eq_top_iff_one]
    exact Ideal.mem_map_of_mem _ (Submodule.mem_annihilator.mpr fun x hx ↦ by
      rw [show x = 0 from hx, smul_zero])
  refine ⟨hfin, hloc, π_R, fun a ↦ ⟨algebraMap ℤ_[ℓ] _ a, π_R.commutes a⟩,
    by rw [AlgHom.id_comp]; exact hcot_eq,
    by rw [hη_id, Module.length_eq_zero_iff]; exact Submodule.Quotient.subsingleton_iff.mpr rfl,
    fun hbij ↦ one_ne_zero <| hcot_eq ▸ Module.length_eq_zero_iff.mpr ⟨fun x y ↦ by
      obtain ⟨u, rfl⟩ := (heckeAugIdeal π_R).toCotangent_surjective x
      obtain ⟨v, rfl⟩ := (heckeAugIdeal π_R).toCotangent_surjective y
      exact congrArg _ (Subtype.ext (hbij.1 (u.2.trans v.2.symm)))⟩⟩
end RealizationAndSharpness
end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.WilesNumericalBound
end
