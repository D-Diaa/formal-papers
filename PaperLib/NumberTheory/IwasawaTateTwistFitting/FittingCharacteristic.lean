module

public import PaperLib.NumberTheory.IwasawaTateTwistFitting.AlgebraStructure
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.PseudoNullFree
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.Finiteness

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Fitting Ideals, Projective Dimension, Characteristic Ideals, and DVR Cardinality

Self-contained homological and arithmetic comparison (using standard Lean axioms) between
$\mathrm{Fitt}_0^A(M)$, $\mathrm{pd}_A(M)$, $\mathrm{char}_A(M)$, and finite-length cardinality
over discrete valuation rings:

1. **Torsion detection, height-one localization, and universal containment** (building on Fitting
   ideal functoriality from `TauCeti.RingTheory.FittingIdeal` and
   `PaperLib.NumberTheory.IwasawaTateTwistFitting.PseudoNullFree`):
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_ne_bot_iff_isTorsion`,
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_eq_bot_iff_not_isTorsion`,
   `NumberTheory.IwasawaTateTwistFitting.map_charIdeal_localization_atPrime`,
   `NumberTheory.IwasawaTateTwistFitting.map_fittingIdeal_zero_localization_atPrime`,
   `map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime`,
   `fittingIdeal_zero_localizedModule_atPrime_eq_map_charIdeal`,
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_le_charIdeal`,
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_le_span_singleton_iff_charIdeal_le`, and
   `isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution`.
2. **Projective dimension $\le 1$ and `NumberTheory.IwasawaTateTwistFitting.PseudoNullFree`**:
   `hasProjectiveDimensionLE_one_of_short_projective_resolution`,
   `NumberTheory.IwasawaTateTwistFitting.hasProjectiveDimensionLE_one_of_short_free_resolution`,
   `NumberTheory.IwasawaTateTwistFitting.hasProjectiveDimensionLE_one_of_pseudoNullFree`,
   `NumberTheory.IwasawaTateTwistFitting.pseudoNullFree_of_hasProjectiveDimensionLE_one`,
   `NumberTheory.IwasawaTateTwistFitting.hasProjectiveDimensionLE_one_iff_pseudoNullFree`,
   `NumberTheory.IwasawaTateTwistFitting.projectiveDimension_eq_two_of_not_pseudoNullFree`, and
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_eq_charIdeal_tfae`.
3. **Cornut–Vatsal factorization and $\mathcal{O}\llbracket X \rrbracket$ specialization**:
   `fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal`
   (via
   `NumberTheory.IwasawaTateTwistFitting.pseudoNullSubmodule`),
   `NumberTheory.IwasawaTateTwistFitting.exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal`,
   `NumberTheory.IwasawaTateTwistFitting.cornutVatsal_factorization`,
   `NumberTheory.IwasawaTateTwistFitting.fittZero_eq_charIdeal_powerSeries_iff`,
   `fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree_powerSeries`,
   `hasProjectiveDimensionLE_one_iff_pseudoNullFree_powerSeries`,
   and
   `hasProjectiveDimensionLE_one_and_fitt_eq_char_of_no_nontrivial_finite_submodule`.
4. **Exact DVR length and cardinality formula via $\mathrm{Fitt}_0$**:
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_dvr_eq_pow_maximalIdeal`,
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_dvr_eq_span_pow`,
   `NumberTheory.IwasawaTateTwistFitting.fittingIdeal_zero_dvr_ne_bot`,
   `NumberTheory.IwasawaTateTwistFitting.length_quotient_fittingIdeal_zero_dvr`,
   `NumberTheory.IwasawaTateTwistFitting.length_ne_top_iff_finite_and_isTorsion_dvr`,
   `NumberTheory.IwasawaTateTwistFitting.finite_of_isTorsion_of_dvr`,
   `NumberTheory.IwasawaTateTwistFitting.natCard_eq_natCard_residueField_pow_length_dvr`, and
   `NumberTheory.IwasawaTateTwistFitting.natCard_quotient_fittingIdeal_zero_dvr`.
5. **Concrete `[Nontrivial]` witnesses over $\mathbb{Z}_p\llbracket X \rrbracket$ and
   $\mathbb{Z}_p$**:
   `NumberTheory.IwasawaTateTwistFitting.padicPowerSeries_eisenstein_fittingCharacteristic_witness`,
   `NumberTheory.IwasawaTateTwistFitting.padicPowerSeries_pseudoNull_fittingCharacteristic_witness`,
   and
   `NumberTheory.IwasawaTateTwistFitting.padicInt_dvr_fitting_cardinality_witness`.
-/

public section

open CategoryTheory IsLocalRing PowerSeries
open scoped DirectSum Polynomial PowerSeries TensorProduct

namespace NumberTheory.IwasawaTateTwistFitting

universe u v

section TorsionDetection

variable {A : Type*} [CommRing A] [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over an integral domain $A$, the initial Fitting ideal $\mathrm{Fitt}_0^A(M)$ of a finitely
generated $A$-module $M$ vanishes if and only if $M$ is not torsion over $A$. -/
theorem fittingIdeal_zero_eq_bot_iff_not_isTorsion [Module.Finite A M] :
    TauCeti.fittingIdeal A M 0 = ⊥ ↔ ¬ Module.IsTorsion A M := by
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  rw [← Ideal.map_eq_bot_iff_of_injective hinj,
    TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank K 0,
    TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct K,
    ← Module.finrank_zero_iff (R := K), Nat.pos_iff_ne_zero]

/-- Over an integral domain $A$, the initial Fitting ideal $\mathrm{Fitt}_0^A(M)$ of a finitely
generated $A$-module $M$ is nonzero if and only if $M$ is torsion over $A$. -/
theorem fittingIdeal_zero_ne_bot_iff_isTorsion [Module.Finite A M] :
    TauCeti.fittingIdeal A M 0 ≠ ⊥ ↔ Module.IsTorsion A M := by
  rw [ne_eq, fittingIdeal_zero_eq_bot_iff_not_isTorsion, not_not]

end TorsionDetection

private lemma fittingIdeal_zero_eq_pow_maximalIdeal_dvr_aux {O N : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N] [Module.Finite O N]
    (hN : Module.IsTorsion O N) :
    ∃ d : ℕ, (d : ℕ∞) = Module.length O N ∧
      TauCeti.fittingIdeal O N 0 = maximalIdeal O ^ d := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen : Module.length O N = (∑ i : ι, k i : ℕ) := by
    rw [e.length_eq, (DirectSum.linearEquivFunOnFintype O ι _).length_eq,
      Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  refine ⟨∑ i : ι, k i, hlen.symm, ?_⟩
  rw [TauCeti.fittingIdeal_congr e 0, fittingIdeal_directSum_zero,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI i)) 0,
    TauCeti.fittingIdeal_quotient_zero]

section HeightOneStalks

/-- Over an arbitrary commutative ring $A$, extending $\mathrm{char}_A(M)$ to the localization
$A_{\mathfrak{p}}$ at a height-one prime $\mathfrak{p} \in \mathrm{Spec}(A)$ extracts the single
prime-power factor $\mathfrak{p}^{\mathrm{div}_A(M)(\mathfrak{p})} A_{\mathfrak{p}}$. -/
theorem map_charIdeal_localization_atPrime {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (TauCeti.Iwasawa.charIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (𝔭.asIdeal ^ TauCeti.Iwasawa.charDivisor A M 𝔭).map
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  classical
  let R := Localization.AtPrime 𝔭.asIdeal
  rw [TauCeti.Iwasawa.charIdeal_def,
    ← Finsupp.mul_prod_erase' (TauCeti.Iwasawa.charDivisor A M) 𝔭 _ fun _ ↦ pow_zero _,
    Ideal.map_mul]
  suffices htop :
      (((TauCeti.Iwasawa.charDivisor A M).erase 𝔭).prod fun 𝔮 n ↦ 𝔮.asIdeal ^ n).map
        (algebraMap A R) = ⊤ by
    rw [htop, Ideal.mul_top]
  have hmap := map_finsuppProd (Ideal.mapHom (algebraMap A R))
    ((TauCeti.Iwasawa.charDivisor A M).erase 𝔭) fun 𝔮 n ↦ 𝔮.asIdeal ^ n
  rw [← Ideal.mapHom_apply, hmap, Finsupp.prod, ← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun 𝔮 h𝔮 ↦ ?_
  rw [Finsupp.support_erase, Finset.mem_erase] at h𝔮
  have h𝔮_ht : 𝔮.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔮.2
      (TauCeti.Iwasawa.charDivisor_apply_of_height_ne_one hne)
  have hnotle : ¬ 𝔮.asIdeal ≤ 𝔭.asIdeal := fun hle ↦ by
    have : 𝔮.asIdeal.FiniteHeight := ⟨.inr (by simp [h𝔮_ht])⟩
    exact h𝔮.1
      (PrimeSpectrum.ext (𝔮.asIdeal.eq_of_le_of_height_le hle (h𝔭.trans h𝔮_ht.symm).le))
  obtain ⟨s, hs𝔮, hs𝔭⟩ := Set.not_subset.mp hnotle
  rw [Ideal.mapHom_apply, Ideal.map_pow]
  suffices hqtop : 𝔮.asIdeal.map (algebraMap A R) = ⊤ by
    rw [hqtop, ← Ideal.one_eq_top, one_pow]
  rw [Ideal.eq_top_iff_one]
  have hu : IsUnit (algebraMap A R s) :=
    IsLocalization.map_units R (⟨s, hs𝔭⟩ : 𝔭.asIdeal.primeCompl)
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp
    (by simpa only [mul_one] using Ideal.mem_map_of_mem (algebraMap A R) hs𝔮)

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Over a Noetherian integrally closed domain $A$, extending $\mathrm{Fitt}_0^A(M)$ of a finitely
generated torsion module $M$ to $A_{\mathfrak{p}}$ at a height-one prime $\mathfrak{p}$ yields
$\mathfrak{p}^{\mathrm{div}_A(M)(\mathfrak{p})} A_{\mathfrak{p}}$. -/
theorem map_fittingIdeal_zero_localization_atPrime (hM : Module.IsTorsion A M)
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (TauCeti.fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (𝔭.asIdeal ^ TauCeti.Iwasawa.charDivisor A M 𝔭).map
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  let R := Localization.AtPrime 𝔭.asIdeal
  let Mₚ := LocalizedModule 𝔭.asIdeal.primeCompl M
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 R
  have hbc : IsBaseChange R (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M) :=
    LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl M
  let : Module.Finite R Mₚ := Module.Finite.equiv hbc.equiv
  have hfit_loc :
      (TauCeti.fittingIdeal A M 0).map (algebraMap A R) = TauCeti.fittingIdeal R Mₚ 0 :=
    (hbc.fittingIdeal_eq_map 0).symm
  obtain ⟨d, hd_len, hd_fit⟩ :=
    fittingIdeal_zero_eq_pow_maximalIdeal_dvr_aux (O := R) (N := Mₚ)
      (hM.localizedModule 𝔭.asIdeal.primeCompl)
  have hd_eq : d = TauCeti.Iwasawa.charDivisor A M 𝔭 :=
    Nat.cast_inj (R := ℕ∞) |>.mp
      (hd_len.trans (TauCeti.Iwasawa.coe_charDivisor_apply hM h𝔭).symm)
  rw [hfit_loc, hd_fit, hd_eq, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]

/-- **Stalk equality at height-one primes**: over a Noetherian integrally closed domain $A$,
$\mathrm{Fitt}_0^A(M)$ and $\mathrm{char}_A(M)$ have identical extensions in $A_{\mathfrak{p}}$
at every height-one prime $\mathfrak{p}$ for any finitely generated torsion $A$-module $M$. -/
theorem map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime (hM : Module.IsTorsion A M)
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    (TauCeti.fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (TauCeti.Iwasawa.charIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) :=
  (map_fittingIdeal_zero_localization_atPrime hM h𝔭).trans
    (map_charIdeal_localization_atPrime h𝔭).symm

/-- **Localized Fitting ideal at height-one primes**: over a Noetherian integrally closed domain
$A$, for any finitely generated torsion $A$-module $M$ and height-one prime $\mathfrak{p}$,
$\mathrm{Fitt}_0^{A_{\mathfrak{p}}}(M_{\mathfrak{p}}) =
\mathrm{char}_A(M) \cdot A_{\mathfrak{p}}$. -/
theorem fittingIdeal_zero_localizedModule_atPrime_eq_map_charIdeal (hM : Module.IsTorsion A M)
    {𝔭 : PrimeSpectrum A} (h𝔭 : 𝔭.asIdeal.height = 1) :
    TauCeti.fittingIdeal (Localization.AtPrime 𝔭.asIdeal)
        (LocalizedModule 𝔭.asIdeal.primeCompl M) 0 =
      (TauCeti.Iwasawa.charIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  have hbc : IsBaseChange (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M) :=
    LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl M
  rw [hbc.fittingIdeal_eq_map 0, map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h𝔭]

end HeightOneStalks

section FactorialNoetherian

private lemma ideal_mul_ne_bot_of_domain {A : Type*} [CommRing A] [IsDomain A] {I J : Ideal A}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  intro hbot
  have hxy : x * y ∈ (⊥ : Ideal A) := hbot ▸ Ideal.mul_mem_mul hxI hyJ
  exact mul_ne_zero hx0 hy0 (Ideal.mem_bot.mp hxy)

private lemma ideal_pow_ne_bot_of_domain {A : Type*} [CommRing A] [IsDomain A] {I : Ideal A}
    (hI : I ≠ ⊥) : ∀ n : ℕ, I ^ n ≠ ⊥
  | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact top_ne_bot
  | n + 1 => by rw [pow_succ]; exact ideal_mul_ne_bot_of_domain (ideal_pow_ne_bot_of_domain hI n) hI

private lemma charIdeal_ne_bot {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M]
    [Module A M] : TauCeti.Iwasawa.charIdeal A M ≠ ⊥ := by
  classical
  rw [TauCeti.Iwasawa.charIdeal_def, Finsupp.prod]
  have hfactors : ∀ 𝔭 ∈ (TauCeti.Iwasawa.charDivisor A M).support,
      𝔭.asIdeal ^ TauCeti.Iwasawa.charDivisor A M 𝔭 ≠ ⊥ := fun 𝔭 h𝔭 ↦ by
    have hht : 𝔭.asIdeal.height = 1 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp h𝔭 (TauCeti.Iwasawa.charDivisor_apply_of_height_ne_one hne)
    exact ideal_pow_ne_bot_of_domain (𝔭.asIdeal.ne_bot_of_height_eq_one hht) _
  revert hfactors
  refine Finset.induction_on (TauCeti.Iwasawa.charDivisor A M).support
    (fun _ ↦ by rw [Finset.prod_empty, Ideal.one_eq_top]; exact top_ne_bot)
    fun 𝔭 s h𝔭 ih hs ↦ ?_
  rw [Finset.prod_insert h𝔭]
  exact ideal_mul_ne_bot_of_domain (hs 𝔭 (Finset.mem_insert_self 𝔭 s))
    (ih fun 𝔮 h𝔮 ↦ hs 𝔮 (Finset.mem_insert_of_mem h𝔮))

private lemma prime_pow_dvd_of_dvd_mul_left {A : Type*} [CommRing A] [IsDomain A] {p s x : A}
    (hp : Prime p) (hs : ¬ p ∣ s) : ∀ k : ℕ, p ^ k ∣ s * x → p ^ k ∣ x
  | 0, _ => by rw [pow_zero]; exact one_dvd x
  | k + 1, h => by
    obtain ⟨c, hc⟩ := h
    have hp_sx : p ∣ s * x := ⟨p ^ k * c, by rw [pow_succ'] at hc; linear_combination hc⟩
    obtain ⟨y, rfl⟩ := (hp.dvd_or_dvd hp_sx).resolve_left hs
    have hcancel : s * y = p ^ k * c :=
      mul_left_cancel₀ hp.ne_zero (by rw [pow_succ'] at hc; linear_combination hc)
    obtain ⟨z, rfl⟩ := prime_pow_dvd_of_dvd_mul_left hp hs k ⟨c, hcancel⟩
    exact ⟨z, by rw [pow_succ']; ring⟩

private lemma le_span_singleton_of_forall_prime_height_one_map_le {A : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] {I : Ideal A} {g : A}
    (hg : g ≠ 0)
    (hloc : ∀ 𝔭 : PrimeSpectrum A, 𝔭.asIdeal.height = 1 →
      I.map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) ≤
        (Ideal.span {g}).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))) :
    I ≤ Ideal.span {g} := by
  intro x hx; rw [Ideal.mem_span_singleton]
  induction g using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hg
  | h1 hu => exact hu.dvd
  | @hpr p k hp =>
    rcases eq_or_ne k 0 with rfl | _
    · rw [pow_zero]; exact one_dvd x
    · have hp₀ : p ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
      let 𝔭 : PrimeSpectrum A := ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
      have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
      have hxloc := hloc 𝔭
        (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hp₀ hp.not_isUnit)
        (Ideal.mem_map_of_mem _ hx)
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.asIdeal.primeCompl] at hxloc
      obtain ⟨s, hs, hsx⟩ := hxloc
      rw [Ideal.mem_span_singleton] at hsx
      exact prime_pow_dvd_of_dvd_mul_left hp
        (by simpa [𝔭, Ideal.mem_span_singleton] using hs) k hsx
  | @hcp u v huv ihu ihv =>
    exact huv.mul_dvd
      (ihu (left_ne_zero_of_mul hg) fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
        Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right u v)))
      (ihv (right_ne_zero_of_mul hg) fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
        Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left v u)))

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- **Universal inclusion over factorial Noetherian domains**: for every finitely generated torsion
module $M$ over a Noetherian unique factorization domain $A$,
$\mathrm{Fitt}_0^A(M) \le \mathrm{char}_A(M)$. -/
theorem fittingIdeal_zero_le_charIdeal (hM : Module.IsTorsion A M) :
    TauCeti.fittingIdeal A M 0 ≤ TauCeti.Iwasawa.charIdeal A M := by
  obtain ⟨f, hf⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := A) (M := M)).principal
  rw [Ideal.submodule_span_eq] at hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact charIdeal_ne_bot (A := A) (M := M) (by simpa using hf)
  rw [hf]
  refine le_span_singleton_of_forall_prime_height_one_map_le hf0 fun 𝔭 h𝔭 ↦ ?_
  rw [← hf, map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h𝔭]

/-- **Smallest principal-envelope characterization of $\mathrm{char}_A(M)$**: over a Noetherian
unique factorization domain $A$, for every finitely generated torsion $A$-module $M$ and every
$g \in A$, $\mathrm{Fitt}_0^A(M) \le (g)$ if and only if $\mathrm{char}_A(M) \le (g)$. -/
theorem fittingIdeal_zero_le_span_singleton_iff_charIdeal_le (hM : Module.IsTorsion A M) (g : A) :
    TauCeti.fittingIdeal A M 0 ≤ Ideal.span {g} ↔
      TauCeti.Iwasawa.charIdeal A M ≤ Ideal.span {g} := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ (fittingIdeal_zero_le_charIdeal hM).trans hle⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero, le_bot_iff] at hle
    exact (fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hM) hle
  refine le_span_singleton_of_forall_prime_height_one_map_le hg0 fun 𝔭 h𝔭 ↦ ?_
  rw [← map_fittingIdeal_zero_eq_map_charIdeal_localization_atPrime hM h𝔭]
  exact Ideal.map_mono hle

/-- **Square finite free presentations over factorial Noetherian domains**: if
$0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$ is exact, then $M$ is torsion over
$A$ and $\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M) = (\det \Phi)$. -/
theorem isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution {t : ℕ}
    {Φ : (Fin t → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    Module.IsTorsion A M ∧
      TauCeti.fittingIdeal A M 0 = TauCeti.Iwasawa.charIdeal A M ∧
      TauCeti.Iwasawa.charIdeal A M = Ideal.span {LinearMap.det Φ} := by
  have hfit : TauCeti.fittingIdeal A M 0 = Ideal.span {LinearMap.det Φ} :=
    Φ.fittingIdeal_zero_eq_span_det_of_ker_eq_range hπ (LinearMap.exact_iff.mp hΦπ)
  have hcol : (LinearMap.toMatrix' Φ).col = fun j ↦ Φ (Pi.basisFun A (Fin t) j) := by
    ext j i
    simp [LinearMap.toMatrix'_apply, Pi.basisFun_apply]
  have hli : LinearIndependent A (LinearMap.toMatrix' Φ).col := by
    rw [hcol]
    exact (Pi.basisFun A (Fin t)).linearIndependent.map' Φ (LinearMap.ker_eq_bot.mpr hΦ)
  have hdet0 : LinearMap.det Φ ≠ 0 := by
    rw [← LinearMap.det_toMatrix' Φ]
    exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hli)
  have hfit_ne : TauCeti.fittingIdeal A M 0 ≠ ⊥ := by
    rw [hfit, ne_eq, Ideal.span_singleton_eq_bot]
    exact hdet0
  have hM : Module.IsTorsion A M := fittingIdeal_zero_ne_bot_iff_isTorsion.mp hfit_ne
  have hchar_le : TauCeti.Iwasawa.charIdeal A M ≤ Ideal.span {LinearMap.det Φ} :=
    (fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hM (LinearMap.det Φ)).mp hfit.le
  have hfit_eq_char : TauCeti.fittingIdeal A M 0 = TauCeti.Iwasawa.charIdeal A M :=
    le_antisymm (fittingIdeal_zero_le_charIdeal hM) (hchar_le.trans hfit.symm.le)
  exact ⟨hM, hfit_eq_char, hfit_eq_char.symm.trans hfit⟩

end FactorialNoetherian

section ProjectiveDimension

/-- Any $A$-module $M$ admitting a length-one projective resolution
$0 \to F_1 \xrightarrow{\Phi} F_2 \xrightarrow{\pi} M \to 0$ with $F_1, F_2$ projective in the
same universe as $M$ has projective dimension at most $1$. -/
theorem hasProjectiveDimensionLE_one_of_short_projective_resolution {A : Type u} [CommRing A]
    {F₁ F₂ M : Type v} [AddCommGroup F₁] [Module A F₁] [Module.Projective A F₁]
    [AddCommGroup F₂] [Module A F₂] [Module.Projective A F₂]
    [AddCommGroup M] [Module A M]
    {Φ : F₁ →ₗ[A] F₂} {π : F₂ →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    HasProjectiveDimensionLE (ModuleCat.of A M) 1 := by
  let S : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.moduleCatMk Φ π hΦπ.linearMap_comp_eq_zero
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S hΦπ hΦ hπ
  have hP₁ : Projective S.X₁ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A F₁)
  have hP₂ : Projective S.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A F₂)
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- Any $A$-module $M$ admitting a length-one finite free resolution
$0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$ satisfies
`HasProjectiveDimensionLE (ModuleCat.of A M) 1`. -/
theorem hasProjectiveDimensionLE_one_of_short_free_resolution {A : Type u} [CommRing A]
    {M : Type v} [AddCommGroup M] [Module A M] [Small.{v} A] {s t : ℕ}
    {Φ : (Fin s → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    HasProjectiveDimensionLE (ModuleCat.of A M) 1 := by
  have hsmall : Small.{u} M := small_of_surjective hπ
  let e : Shrink.{u} M ≃ₗ[A] M := Shrink.linearEquiv A M
  let π' : (Fin t → A) →ₗ[A] Shrink.{u} M := e.symm.toLinearMap ∘ₗ π
  have hΦπ' : Function.Exact Φ π' := fun x ↦ by
    change e.symm (π x) = 0 ↔ x ∈ Set.range Φ
    rw [e.symm.map_eq_zero_iff]
    exact hΦπ x
  have hπ' : Function.Surjective π' := e.symm.surjective.comp hπ
  have : HasProjectiveDimensionLE (ModuleCat.of A (Shrink.{u} M)) 1 :=
    hasProjectiveDimensionLE_one_of_short_projective_resolution hΦ hΦπ' hπ'
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, v}
    (M := ModuleCat.of A (Shrink.{u} M)) (N := ModuleCat.of A M) e 1

section RegularLocalDimTwo

variable {A : Type u} [CommRing A] [IsRegularLocalRing A] {M : Type v}
  [AddCommGroup M] [Module A M]

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, every finitely generated pseudo-null-free
$A$-module $M$ has projective dimension at most $1$. -/
theorem hasProjectiveDimensionLE_one_of_pseudoNullFree [Small.{v} A] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) (hpn : PseudoNullFree A M) :
    HasProjectiveDimensionLE (ModuleCat.of A M) 1 := by
  have := hpn
  obtain ⟨s, t, Φ, π, hΦ, hΦπ, hπ⟩ :=
    exists_short_free_resolution_of_pseudoNullFree (M := M) hdim
  exact hasProjectiveDimensionLE_one_of_short_free_resolution hΦ hΦπ hπ

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, every finitely generated $A$-module $M$ of
projective dimension at most $1$ is pseudo-null-free. -/
theorem pseudoNullFree_of_hasProjectiveDimensionLE_one [Small.{v} A] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) (hpd : HasProjectiveDimensionLE (ModuleCat.of A M) 1) :
    PseudoNullFree A M := by
  have := hpd
  obtain ⟨t, π, hπ⟩ := Module.Finite.exists_fin' A M
  have hsmall : Small.{u} M := small_of_surjective hπ
  let e : Shrink.{u} M ≃ₗ[A] M := Shrink.linearEquiv A M
  let π' : (Fin t → A) →ₗ[A] Shrink.{u} M := e.symm.toLinearMap ∘ₗ π
  have hπ' : Function.Surjective π' := e.symm.surjective.comp hπ
  have : HasProjectiveDimensionLE (ModuleCat.of A (Shrink.{u} M)) 1 :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{v, u}
      (M := ModuleCat.of A M) (N := ModuleCat.of A (Shrink.{u} M)) e.symm 1
  have hker_pd : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker π')) 0 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hπ' 0).mp this
  have hker_cat_proj : Projective (ModuleCat.of A (LinearMap.ker π')) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr hker_pd
  have : Module.Projective A (LinearMap.ker π') :=
    (IsProjective.iff_projective (R := A) (LinearMap.ker π')).mpr hker_cat_proj
  have : Module.Finite A (LinearMap.ker π') :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Free A (LinearMap.ker π') := Module.free_of_projective_of_isLocalRing
  let s := Module.finrank A (LinearMap.ker π')
  let b : (Fin s → A) ≃ₗ[A] LinearMap.ker π' := (Module.finBasis A (LinearMap.ker π')).equivFun.symm
  let Φ : (Fin s → A) →ₗ[A] (Fin t → A) := (LinearMap.ker π').subtype ∘ₗ b.toLinearMap
  have hΦ : Function.Injective Φ := (LinearMap.ker π').subtype_injective.comp b.injective
  have hΦπ' : Function.Exact Φ π' := by
    rw [LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ b.range,
      Submodule.range_subtype]
  have : PseudoNullFree A (Shrink.{u} M) :=
    pseudoNullFree_of_short_free_resolution hdim hΦ hΦπ' hπ'
  exact (pseudoNullFree_iff_of_linearEquiv e).mp this

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, a finitely generated $A$-module $M$ has
projective dimension at most $1$ if and only if $M$ is pseudo-null-free. -/
theorem hasProjectiveDimensionLE_one_iff_pseudoNullFree [Small.{v} A] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) :
    HasProjectiveDimensionLE (ModuleCat.of A M) 1 ↔ PseudoNullFree A M :=
  ⟨pseudoNullFree_of_hasProjectiveDimensionLE_one hdim,
    hasProjectiveDimensionLE_one_of_pseudoNullFree hdim⟩

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, every finitely generated $A$-module $M$ that
is not pseudo-null-free has projective dimension equal to $2$. -/
theorem projectiveDimension_eq_two_of_not_pseudoNullFree [Small.{v} A] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) (hnpn : ¬ PseudoNullFree A M) :
    projectiveDimension (ModuleCat.of A M) = (2 : ℕ) := by
  have hle2 : HasProjectiveDimensionLE (ModuleCat.of A M) 2 :=
    TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_of_finite hdim (ModuleCat.of A M)
  have hnot1 : ¬ HasProjectiveDimensionLE (ModuleCat.of A M) 1 :=
    (hasProjectiveDimensionLE_one_iff_pseudoNullFree hdim).not.mpr hnpn
  have hle' : projectiveDimension (ModuleCat.of A M) ≤ (2 : ℕ) :=
    (projectiveDimension_le_iff _ 2).mpr hle2
  have hgt' : ¬ projectiveDimension (ModuleCat.of A M) ≤ (1 : ℕ) := by
    rwa [projectiveDimension_le_iff]
  induction hpd : projectiveDimension (ModuleCat.of A M) with
  | bot => exact absurd (hpd ▸ bot_le) hgt'
  | coe d =>
    induction d with
    | top =>
      rw [hpd] at hle'
      exact absurd hle' (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (2 : ℕ))))
    | coe n =>
      rw [hpd] at hle' hgt'
      have hle_n : n ≤ 2 := by simpa using WithBot.coe_le_coe.mp hle'
      have hgt_n : ¬ n ≤ 1 := fun hn ↦ hgt' (by simpa using hn)
      obtain rfl : n = 2 := by omega
      rfl

end RegularLocalDimTwo

end ProjectiveDimension

section CornutVatsalPowerSeries

private lemma annihilator_pow_le_fittingIdeal_of_surjective {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] {d : ℕ}
    {φ : (Fin d → R) →ₗ[R] N} (hφ : Function.Surjective φ) :
    Module.annihilator R N ^ d ≤ TauCeti.fittingIdeal R N 0 := by
  nontriviality R; classical
  let I := Module.annihilator R N
  have hspan (k : ℕ) :
      I ^ k ≤ Ideal.span {r : R | ∃ a : Fin k → R, (∀ i, a i ∈ I) ∧ ∏ i, a i = r} := by
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨Fin.elim0, fun i ↦ i.elim0, Fin.prod_univ_zero _⟩
    | succ k ih =>
      rw [pow_succ]; refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
      refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ Ideal.span _) ?_
        (by simp) (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Ideal.add_mem _ hu hv)
        (fun c _ _ hu ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hu) (ih hx)
      rintro _ ⟨a, ha, rfl⟩
      refine Ideal.subset_span
        ⟨Fin.snoc a y, Fin.lastCases (by simp [hy]) (fun j ↦ by simp [ha j]), ?_⟩
      rw [Fin.prod_univ_castSucc]; simp
  refine (hspan d).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, ha, rfl⟩
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ, Module.finrank_fin_fun, Nat.sub_zero]
  let f : Fin d → Module.Dual R (Fin d → R) := fun j ↦ LinearMap.proj j
  let v : Fin d → (Fin d → R) := fun i ↦ a i • Pi.single i 1
  have hv : ∀ i, v i ∈ LinearMap.ker φ := fun i ↦ by
    rw [LinearMap.mem_ker, map_smul]; exact Module.mem_annihilator.mp (ha i) (φ (Pi.single i 1))
  have hdet : (Matrix.of fun i j ↦ f j (v i)).det = ∏ i, a i := by
    have hmat : (Matrix.of fun i j ↦ f j (v i)) = Matrix.diagonal a := by
      ext i j
      simp only [Matrix.of_apply, f, v, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Matrix.diagonal_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    rw [hmat, Matrix.det_diagonal]
  exact hdet ▸ Submodule.det_mem_minorsIdeal f hv

/-- **Cornut–Vatsal Fitting–characteristic factorization in regular local dimension at most two**:
over a regular local ring $A$ with $\dim(A) \le 2$, for every finitely generated torsion
$A$-module $M$, $\mathrm{Fitt}_0^A(M) = \mathrm{Fitt}_0^A(M_{\mathrm{pn}}) \cdot
\mathrm{char}_A(M)$. -/
theorem fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal {A M : Type*} [CommRing A]
    [IsRegularLocalRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    TauCeti.fittingIdeal A M 0 =
      TauCeti.fittingIdeal A (pseudoNullSubmodule A M) 0 * TauCeti.Iwasawa.charIdeal A M := by
  have : UniqueFactorizationMonoid A := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  let P := pseudoNullSubmodule A M
  let Q := M ⧸ P
  have hQ_tors : Module.IsTorsion A Q := hM.of_surjective (Submodule.mkQ_surjective P)
  obtain ⟨t, Φ, π, hΦ, hΦπ, hπ⟩ :=
    exists_square_free_resolution_of_isTorsion_of_pseudoNullFree (M := Q) hdim hQ_tors
  obtain ⟨_, hQ_fit, -⟩ :=
    isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution hΦ hΦπ hπ
  have hchar : TauCeti.Iwasawa.charIdeal A Q = TauCeti.Iwasawa.charIdeal A M := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM (LinearMap.exact_subtype_mkQ P)
        P.subtype_injective (Submodule.mkQ_surjective P),
      (isPseudoNull_pseudoNullSubmodule (A := A) (M := M)).charIdeal_eq_top, Ideal.top_mul]
  rw [fittingIdeal_zero_eq_mul_of_exact_square P.subtype_injective
      (LinearMap.exact_subtype_mkQ P) (Submodule.mkQ_surjective P) Φ hπ
      (LinearMap.exact_iff.mp hΦπ), hQ_fit, hchar]

/-- **Maximal-ideal power sandwich in regular local dimension two**: over a regular local ring
$(A, \mathfrak{m})$ with $\dim(A) = 2$, for every finitely generated torsion $A$-module $M$,
there exists $k \in \mathbb{N}$ such that
$\mathfrak{m}^k \cdot \mathrm{char}_A(M) \le \mathrm{Fitt}_0^A(M) \le \mathrm{char}_A(M)$. -/
theorem exists_maximalIdeal_pow_mul_charIdeal_le_fittingIdeal {A M : Type*} [CommRing A]
    [IsRegularLocalRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hdim : ringKrullDim A = 2) (hM : Module.IsTorsion A M) :
    ∃ k : ℕ, maximalIdeal A ^ k * TauCeti.Iwasawa.charIdeal A M ≤ TauCeti.fittingIdeal A M 0 ∧
      TauCeti.fittingIdeal A M 0 ≤ TauCeti.Iwasawa.charIdeal A M := by
  have : UniqueFactorizationMonoid A :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim.le
  have hfac := fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal hdim.le hM
  have hpn : TauCeti.Iwasawa.IsPseudoNull A (pseudoNullSubmodule A M) :=
    isPseudoNull_pseudoNullSubmodule
  have hrad : maximalIdeal A ≤ (Module.annihilator A (pseudoNullSubmodule A M)).radical := by
    rw [Ideal.radical_eq_sInf]; refine le_sInf fun J ⟨hJ, hJp⟩ ↦ ?_
    have : J.IsPrime := hJp
    have hgt : 1 < J.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hpn) ⟨J, hJp⟩ hJ
    have hdim' : ringKrullDim A = (1 : ℕ) + 1 := by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hdim
    rw [(Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim').mp hgt]
  obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨d, φ, hφ⟩ := Module.Finite.exists_fin' A (pseudoNullSubmodule A M)
  refine ⟨r * d, ?_, fittingIdeal_zero_le_charIdeal hM⟩
  rw [hfac, pow_mul]
  exact Ideal.mul_mono_left
    ((Ideal.pow_right_mono hr d).trans (annihilator_pow_le_fittingIdeal_of_surjective hφ))

private lemma fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree {A M : Type*} [CommRing A]
    [IsRegularLocalRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    TauCeti.fittingIdeal A M 0 = TauCeti.Iwasawa.charIdeal A M ↔ PseudoNullFree A M := by
  have : UniqueFactorizationMonoid A := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  have hfac := fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal hdim hM
  refine ⟨fun heq ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := A) (M := M)).principal
    rw [Ideal.submodule_span_eq] at hf
    have hf0 : f ≠ 0 := fun h ↦
      charIdeal_ne_bot (A := A) (M := M) (by simpa [h] using hf)
    let I := TauCeti.fittingIdeal A (pseudoNullSubmodule A M) 0
    have hle : I * Ideal.span {f} ≤ Submodule.map (LinearMap.mulRight A f) I := by
      refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨a * c, I.mul_mem_right c ha, by change (a * c) * f = a * (f * c); ring⟩
    have hmem : f ∈ Submodule.map (LinearMap.mulRight A f) I := hle <| by
      change f ∈ I * Ideal.span {f}
      rw [← hf, ← hfac, heq, hf]; exact Ideal.mem_span_singleton_self f
    obtain ⟨a, ha, haf⟩ := Submodule.mem_map.mp hmem
    have ha1 : a = 1 := mul_right_cancel₀ hf0 (haf.trans (one_mul f).symm)
    have hsub : Subsingleton (pseudoNullSubmodule A M) :=
      TauCeti.fittingIdeal_zero_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr (ha1 ▸ ha))
    exact pseudoNullSubmodule_eq_bot_iff.mp (Submodule.subsingleton_iff_eq_bot.mp hsub)
  · have hsub : Subsingleton (pseudoNullSubmodule A M) :=
      Submodule.subsingleton_iff_eq_bot.mpr (pseudoNullSubmodule_eq_bot (A := A) (M := M))
    rw [hfac, TauCeti.fittingIdeal_zero_eq_top_iff.mpr hsub, Ideal.top_mul]

/-- **Five-way Fitting–characteristic–projective-dimension TFAE**: over a regular local ring $A$
with $\dim(A) \le 2$, for every finitely generated torsion $A$-module $M$, the following five
conditions are equivalent:
1. $M$ is pseudo-null-free over $A$ (`NumberTheory.IwasawaTateTwistFitting.PseudoNullFree A M`);
2. `HasProjectiveDimensionLE (ModuleCat.of A M) 1`;
3. $M$ admits an exact square finite free resolution
   $0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$;
4. $\mathrm{Fitt}_0^A(M) = \mathrm{char}_A(M)$;
5. $\mathrm{Fitt}_0^A(M)$ is principal. -/
theorem fittingIdeal_zero_eq_charIdeal_tfae {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {M : Type v} [AddCommGroup M] [Module A M] [Small.{v} A] [Module.Finite A M]
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) :
    List.TFAE
      [PseudoNullFree A M,
       HasProjectiveDimensionLE (ModuleCat.of A M) 1,
       ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
         Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π,
       TauCeti.fittingIdeal A M 0 = TauCeti.Iwasawa.charIdeal A M,
       (TauCeti.fittingIdeal A M 0).IsPrincipal] := by
  have : UniqueFactorizationMonoid A := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  tfae_have 1 ↔ 2 := (hasProjectiveDimensionLE_one_iff_pseudoNullFree hdim).symm
  tfae_have 1 → 3 := fun _ ↦
    exists_square_free_resolution_of_isTorsion_of_pseudoNullFree hdim hM
  tfae_have 3 → 4 := fun ⟨_, _, _, hΦ, hΦπ, hπ⟩ ↦
    (isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution hΦ hΦπ hπ).2.1
  tfae_have 4 → 5 := fun heq ↦ heq ▸ TauCeti.Iwasawa.charIdeal_isPrincipal
  tfae_have 5 → 4 := fun ⟨g, hg⟩ ↦ by
    rw [Ideal.submodule_span_eq] at hg
    exact le_antisymm (fittingIdeal_zero_le_charIdeal hM)
      (((fittingIdeal_zero_le_span_singleton_iff_charIdeal_le hM g).mp hg.le).trans hg.symm.le)
  tfae_have 4 ↔ 1 := fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree hdim hM
  tfae_finish

section PowerSeriesDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Cornut–Vatsal factorization over $\mathcal{O}\llbracket X \rrbracket$**: for a complete
discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and every finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$,
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{Fitt}_0^{\Lambda}(M_{\mathrm{pn}}) \cdot
(\varpi^{\mu(M)} F_M(X))$. -/
theorem cornutVatsal_factorization [IsAdicComplete (maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 =
      TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M) 0 *
        Ideal.span
          {C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} := by
  rw [fittingIdeal_zero_eq_fittingIdeal_maxPseudoNull_mul_charIdeal
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM,
    TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM]

/-- **Power-series Fitting–characteristic equality criterion**: over a complete discrete valuation
ring $\mathcal{O}$ with uniformizer $\varpi$, a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$ satisfies
$\mathrm{Fitt}_0^{\Lambda}(M) = (\varpi^{\mu(M)} F_M(X))$ if and only if $M$ is pseudo-null-free.
-/
theorem fittZero_eq_charIdeal_powerSeries_iff [IsAdicComplete (maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 =
        Ideal.span
          {C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} ↔
      PseudoNullFree O⟦X⟧ M := by
  rw [← TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM]
  exact fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM

/-- Over any discrete valuation ring $\mathcal{O}$, a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$ satisfies
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M)$ if and only if $M$ is pseudo-null-free.
-/
theorem fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree_powerSeries {M : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M ↔
      PseudoNullFree O⟦X⟧ M :=
  fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM

end PowerSeriesDVR

/-- Over $\Lambda = \mathcal{O}\llbracket X \rrbracket$ for a discrete valuation ring
$\mathcal{O}$, a finitely generated $\Lambda$-module $M$ has projective dimension at most $1$ if
and only if $M$ is pseudo-null-free. -/
theorem hasProjectiveDimensionLE_one_iff_pseudoNullFree_powerSeries {O : Type u} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {M : Type v} [AddCommGroup M] [Module O⟦X⟧ M]
    [Small.{v} O] [Module.Finite O⟦X⟧ M] :
    HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 ↔ PseudoNullFree O⟦X⟧ M := by
  have hsmall : Small.{v} O⟦X⟧ := by
    refine small_of_injective (f := fun f : O⟦X⟧ ↦ fun n ↦ PowerSeries.coeff n f) ?_
    exact fun f g hfg ↦ PowerSeries.ext (congrFun hfg)
  exact hasProjectiveDimensionLE_one_iff_pseudoNullFree
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le

/-- Over $\Lambda = \mathcal{O}\llbracket X \rrbracket$ for a discrete valuation ring
$\mathcal{O}$ with finite residue field, any finitely generated torsion $\Lambda$-module $M$ with
no nontrivial finite submodule satisfies $\mathrm{pd}_{\Lambda}(M) \le 1$ and
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M)$. -/
theorem hasProjectiveDimensionLE_one_and_fitt_eq_char_of_no_nontrivial_finite_submodule
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] {M : Type v} [AddCommGroup M] [Module O⟦X⟧ M]
    [Small.{v} O] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hfin : ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥) :
    HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 ∧
      TauCeti.fittingIdeal O⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M := by
  have : PseudoNullFree O⟦X⟧ M :=
    pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mpr hfin
  exact ⟨hasProjectiveDimensionLE_one_iff_pseudoNullFree_powerSeries.mpr this,
    (fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree_powerSeries hM).mpr this⟩

end CornutVatsalPowerSeries

section DVRFittingLength

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **DVR initial Fitting ideal power formula**: over a discrete valuation ring $\mathcal{O}$, the
initial Fitting ideal $\mathrm{Fitt}_0^{\mathcal{O}}(N)$ of any finitely generated torsion
$\mathcal{O}$-module $N$ equals $\mathfrak{m}_{\mathcal{O}}^{\ell_{\mathcal{O}}(N)}$ (and $N$
has finite Jordan–Hölder length). -/
theorem fittingIdeal_zero_dvr_eq_pow_maximalIdeal {N : Type*} [AddCommGroup N] [Module O N]
    [Module.Finite O N] (hN : Module.IsTorsion O N) :
    Module.length O N ≠ ⊤ ∧
      TauCeti.fittingIdeal O N 0 = maximalIdeal O ^ (Module.length O N).toNat := by
  obtain ⟨d, hd_len, hd_fit⟩ := fittingIdeal_zero_eq_pow_maximalIdeal_dvr_aux hN
  have hne : Module.length O N ≠ ⊤ := by
    rw [← hd_len]
    exact ENat.natCast_ne_top d
  have htoNat : (Module.length O N).toNat = d := by
    rw [← hd_len, ENat.toNat_natCast]
  exact ⟨hne, htoNat ▸ hd_fit⟩

/-- **DVR initial Fitting ideal principal generator**: over a discrete valuation ring $\mathcal{O}$
with uniformizer $\varpi$, $\mathrm{Fitt}_0^{\mathcal{O}}(N) = (\varpi^{\ell_{\mathcal{O}}(N)})$
for every finitely generated torsion $\mathcal{O}$-module $N$. -/
theorem fittingIdeal_zero_dvr_eq_span_pow {ϖ : O} (hϖ : Irreducible ϖ)
    {N : Type*} [AddCommGroup N] [Module O N] [Module.Finite O N] (hN : Module.IsTorsion O N) :
    TauCeti.fittingIdeal O N 0 = Ideal.span {ϖ ^ (Module.length O N).toNat} := by
  rw [(fittingIdeal_zero_dvr_eq_pow_maximalIdeal hN).2, hϖ.maximalIdeal_eq,
    Ideal.span_singleton_pow]

omit [IsDiscreteValuationRing O] in
/-- Over an integral domain $\mathcal{O}$, the initial Fitting ideal
$\mathrm{Fitt}_0^{\mathcal{O}}(N)$ of a finitely generated torsion $\mathcal{O}$-module $N$ is
nonzero. -/
theorem fittingIdeal_zero_dvr_ne_bot {N : Type*} [AddCommGroup N] [Module O N]
    [Module.Finite O N] (hN : Module.IsTorsion O N) :
    TauCeti.fittingIdeal O N 0 ≠ ⊥ :=
  fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hN

/-- **DVR Fitting–length identity**: over any discrete valuation ring $\mathcal{O}$ (with no
finiteness hypothesis on the residue field), every finitely generated torsion
$\mathcal{O}$-module $N$ satisfies
$\ell_{\mathcal{O}}(\mathcal{O} / \mathrm{Fitt}_0^{\mathcal{O}}(N)) = \ell_{\mathcal{O}}(N)$. -/
theorem length_quotient_fittingIdeal_zero_dvr {N : Type*} [AddCommGroup N] [Module O N]
    [Module.Finite O N] (hN : Module.IsTorsion O N) :
    Module.length O (O ⧸ TauCeti.fittingIdeal O N 0) = Module.length O N := by
  obtain ⟨d, hd_len, hd_fit⟩ := fittingIdeal_zero_eq_pow_maximalIdeal_dvr_aux hN
  rw [(Submodule.quotEquivOfEq _ _ hd_fit).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, hd_len]

/-- Over a discrete valuation ring $\mathcal{O}$, an $\mathcal{O}$-module $N$ has finite
Jordan–Hölder length if and only if $N$ is finitely generated and torsion over $\mathcal{O}$. -/
theorem length_ne_top_iff_finite_and_isTorsion_dvr {N : Type*} [AddCommGroup N] [Module O N] :
    Module.length O N ≠ ⊤ ↔ Module.Finite O N ∧ Module.IsTorsion O N := by
  refine ⟨fun hne ↦ ?_, fun ⟨_, hN⟩ ↦ (fittingIdeal_zero_dvr_eq_pow_maximalIdeal hN).1⟩
  have hfin_len : IsFiniteLength O N := Module.length_ne_top_iff.mp hne
  have : IsNoetherian O N := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin_len).1
  refine ⟨Module.finite_def.mpr (IsNoetherian.noetherian (⊤ : Submodule O N)), fun x ↦ ?_⟩
  by_contra hntors
  have hinj : Function.Injective (LinearMap.toSpanSingleton O N x) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    by_contra hr0
    exact hntors ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, by simpa using hr⟩
  have hle : Module.length O O ≤ Module.length O N :=
    Module.length_le_of_injective _ hinj
  have hO_top : Module.length O O = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    calc (n : ℕ∞)
      _ = Module.length O (O ⧸ maximalIdeal O ^ n) :=
          (IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O n).symm
      _ ≤ Module.length O O := Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)
  rw [hO_top, top_le_iff] at hle
  exact hne hle

/-- Over a discrete valuation ring $\mathcal{O}$ with finite residue field, every finitely
generated torsion $\mathcal{O}$-module $N$ is finite. -/
theorem finite_of_isTorsion_of_dvr [Finite (ResidueField O)] {N : Type*} [AddCommGroup N]
    [Module O N] [Module.Finite O N] (hN : Module.IsTorsion O N) :
    Finite N := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hfin_term (i : ι) : Finite (O ⧸ O ∙ q i ^ k i) := by
    have hcard_pos : 0 < Nat.card (O ⧸ maximalIdeal O ^ k i) := by
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      exact pow_pos Nat.card_pos _
    have : Finite (O ⧸ maximalIdeal O ^ k i) := Nat.finite_of_card_ne_zero hcard_pos.ne'
    exact Finite.of_equiv _ (Submodule.quotEquivOfEq _ _ (hI i)).toEquiv.symm
  let eqv : N ≃ ((i : ι) → O ⧸ (O ∙ q i ^ k i)) :=
    (e.trans (DirectSum.linearEquivFunOnFintype O ι (fun i ↦ O ⧸ (O ∙ q i ^ k i)))).toEquiv
  exact Finite.of_equiv _ eqv.symm

/-- Over a discrete valuation ring $\mathcal{O}$, any finitely generated torsion
$\mathcal{O}$-module $N$ has cardinality `|N| = |\kappa(\mathcal{O})|^{\ell_{\mathcal{O}}(N)}`. -/
theorem natCard_eq_natCard_residueField_pow_length_dvr {N : Type*}
    [AddCommGroup N] [Module O N] [Module.Finite O N] (hN : Module.IsTorsion O N) :
    Nat.card N = Nat.card (ResidueField O) ^ (Module.length O N).toNat := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen : Module.length O N = (∑ i : ι, k i : ℕ) := by
    rw [e.length_eq, (DirectSum.linearEquivFunOnFintype O ι _).length_eq,
      Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  have htoNat : (Module.length O N).toNat = ∑ i : ι, k i := by
    rw [hlen, ENat.toNat_natCast]
  let eqv : N ≃ ((i : ι) → O ⧸ (O ∙ q i ^ k i)) :=
    (e.trans (DirectSum.linearEquivFunOnFintype O ι (fun i ↦ O ⧸ (O ∙ q i ^ k i)))).toEquiv
  rw [htoNat, Nat.card_congr eqv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.card_congr (Submodule.quotEquivOfEq _ _ (hI i)).toEquiv,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-- **DVR Fitting–cardinality theorem**: over a discrete valuation ring $\mathcal{O}$ with finite
residue field, every finitely generated torsion $\mathcal{O}$-module $N$ is finite and satisfies
$|N| = |\mathcal{O} / \mathrm{Fitt}_0^{\mathcal{O}}(N)|$. -/
theorem natCard_quotient_fittingIdeal_zero_dvr [Finite (ResidueField O)] {N : Type*}
    [AddCommGroup N] [Module O N] [Module.Finite O N] (hN : Module.IsTorsion O N) :
    Finite N ∧ Nat.card N = Nat.card (O ⧸ TauCeti.fittingIdeal O N 0) := by
  refine ⟨finite_of_isTorsion_of_dvr hN, ?_⟩
  rw [natCard_eq_natCard_residueField_pow_length_dvr hN,
    (fittingIdeal_zero_dvr_eq_pow_maximalIdeal hN).2,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

end DVRFittingLength

section PadicWitnesses

/-- **Concrete `[Nontrivial]` Eisenstein witness over $\mathbb{Z}_p\llbracket X \rrbracket$**:
$M = \mathbb{Z}_p\llbracket X \rrbracket / (X^2 + p)$ is pseudo-null-free, contains no nontrivial
finite submodule, has projective dimension at most $1$, and satisfies
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M) = (X^2 + p)$ with $\mu = 0$ and
$\lambda = 2$. -/
theorem padicPowerSeries_eisenstein_fittingCharacteristic_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
    let M := Λ ⧸ Ideal.span {(P : Λ)}
    Nontrivial M ∧ Module.IsTorsion Λ M ∧ PseudoNullFree Λ M ∧
      (∀ N : Submodule Λ M, Finite N → N = ⊥) ∧
      HasProjectiveDimensionLE (ModuleCat.of Λ M) 1 ∧
      TauCeti.fittingIdeal Λ M 0 = TauCeti.Iwasawa.charIdeal Λ M ∧
      TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {(P : Λ)} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      TauCeti.Iwasawa.charPoly ℤ_[p] M = P ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 2 := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
  let M := Λ ⧸ Ideal.span {(P : Λ)}
  have : UniqueFactorizationMonoid Λ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := Λ)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hP_eis : P.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    have h0 : ((Polynomial.X ^ 2 + Polynomial.C (0 : ℤ_[p]) * Polynomial.X +
        Polynomial.C (p : ℤ_[p]) : ℤ_[p][X])).IsEisensteinAt (maximalIdeal ℤ_[p]) :=
      TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible (zero_mem _)
        PadicInt.irreducible_p (by decide)
    simpa [P] using h0
  have hq_deg : (Polynomial.C (p : ℤ_[p])).degree < (Polynomial.X ^ 2 : ℤ_[p][X]).degree := by
    nontriviality ℤ_[p]
    have hC : (Polynomial.C (p : ℤ_[p])).degree ≤ 0 := Polynomial.degree_C_le
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hC (by decide)
  have hP_monic : P.Monic := by
    simpa [P] using (Polynomial.monic_X_pow 2).add_of_left hq_deg
  have hP_dist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨hP_eis.isWeaklyEisensteinAt, hP_monic⟩
  have hP_deg2 : P.natDegree = 2 := by
    nontriviality ℤ_[p]
    have hq_nd :
        (Polynomial.C (p : ℤ_[p])).natDegree < (Polynomial.X ^ 2 : ℤ_[p][X]).natDegree := by
      simp
    simpa [P] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hq_nd
  have hP_irr : Irreducible P :=
    hP_eis.irreducible (maximalIdeal.isMaximal _).isPrime hP_monic.isPrimitive
      (by rw [hP_deg2]; decide)
  have hP_prime_coe : Prime (P : Λ) :=
    hP_dist.prime_coe_iff.mpr hP_irr.prime
  have hP_ne : (P : Λ) ≠ 0 := hP_prime_coe.ne_zero
  have hnt : Nontrivial M := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
    exact hP_prime_coe.not_isUnit
  have hM_tors : Module.IsTorsion Λ M :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hP_ne)
  have hfree : PseudoNullFree Λ M := by
    have h1 := pseudoNullFree_quotient_span_prime_pow hP_prime_coe 1
    rwa [pow_one] at h1
  have hfin : ∀ N : Submodule Λ M, Finite N → N = ⊥ :=
    pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mp hfree
  have hpd : HasProjectiveDimensionLE (ModuleCat.of Λ M) 1 :=
    hasProjectiveDimensionLE_one_of_pseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hfree
  have hchar : TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {(P : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hP_ne
  have hfit : TauCeti.fittingIdeal Λ M 0 = TauCeti.Iwasawa.charIdeal Λ M := by
    rw [TauCeti.fittingIdeal_quotient_zero, hchar]
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP_dist.monic
        (hle (Ideal.mem_span_singleton_self _))
  have hcharP : TauCeti.Iwasawa.charPoly ℤ_[p] M = P := by
    have h1 := TauCeti.Iwasawa.charPoly_quotient_span_pow hP_dist hP_irr 1
    have h2 : ((P ^ 1 : ℤ_[p][X]) : Λ) = (P : Λ) := by rw [pow_one]
    rwa [h2, pow_one] at h1
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 2 := by
    rw [TauCeti.Iwasawa.lambdaInvariant_def, hcharP, hP_deg2]
  exact ⟨hnt, hM_tors, hfree, hfin, hpd, hfit, hchar, hμ, hcharP, hlam⟩

/-- **Concrete `[Nontrivial]` pseudo-null witness over $\mathbb{Z}_p\llbracket X \rrbracket$**:
$M = \mathbb{Z}_p\llbracket X \rrbracket / (p, X)$ is pseudo-null, has projective dimension $2$
(not $\le 1$), and satisfies $\mathrm{Fitt}_0^{\Lambda}(M) = (p, X) < \top =
\mathrm{char}_{\Lambda}(M)$. -/
theorem padicPowerSeries_pseudoNull_fittingCharacteristic_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let M := Λ ⧸ Ideal.span {C (p : ℤ_[p]), X}
    Nontrivial M ∧ Module.IsTorsion Λ M ∧
      TauCeti.Iwasawa.IsPseudoNull Λ M ∧ ¬ PseudoNullFree Λ M ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M) 1 ∧
      HasProjectiveDimensionLE (ModuleCat.of Λ M) 2 ∧
      projectiveDimension (ModuleCat.of Λ M) = (2 : ℕ) ∧
      TauCeti.fittingIdeal Λ M 0 = Ideal.span {C (p : ℤ_[p]), X} ∧
      TauCeti.Iwasawa.charIdeal Λ M = ⊤ ∧
      TauCeti.fittingIdeal Λ M 0 < TauCeti.Iwasawa.charIdeal Λ M := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let M := Λ ⧸ Ideal.span {C (p : ℤ_[p]), X}
  have hnt : Nontrivial M := by
    rw [Ideal.Quotient.nontrivial_iff,
      ← TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p]
    exact (maximalIdeal.isMaximal Λ).ne_top
  have hpn : TauCeti.Iwasawa.IsPseudoNull Λ M :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have hM_tors : Module.IsTorsion Λ M := hpn.isTorsion
  have hnpn : ¬ PseudoNullFree Λ M := fun _ ↦ by
    have _ : Subsingleton M := subsingleton_of_isPseudoNull_of_pseudoNullFree hpn
    exact false_of_nontrivial_of_subsingleton M
  have hdim : ringKrullDim Λ ≤ 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hnot1 : ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M) 1 :=
    (hasProjectiveDimensionLE_one_iff_pseudoNullFree hdim).not.mpr hnpn
  have hle2 : HasProjectiveDimensionLE (ModuleCat.of Λ M) 2 :=
    TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_of_finite hdim (ModuleCat.of Λ M)
  have hpd2 : projectiveDimension (ModuleCat.of Λ M) = (2 : ℕ) :=
    projectiveDimension_eq_two_of_not_pseudoNullFree hdim hnpn
  have hfit : TauCeti.fittingIdeal Λ M 0 = Ideal.span {C (p : ℤ_[p]), X} :=
    TauCeti.fittingIdeal_quotient_zero _
  have hchar : TauCeti.Iwasawa.charIdeal Λ M = ⊤ := hpn.charIdeal_eq_top
  have hlt : TauCeti.fittingIdeal Λ M 0 < TauCeti.Iwasawa.charIdeal Λ M := by
    rw [hfit, hchar, ← TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p]
    exact lt_top_iff_ne_top.mpr (maximalIdeal.isMaximal Λ).ne_top
  exact ⟨hnt, hM_tors, hpn, hnpn, hnot1, hle2, hpd2, hfit, hchar, hlt⟩

/-- **Concrete `[Nontrivial]` DVR Fitting–cardinality witness over $\mathbb{Z}_p$**: for
$N = (\mathbb{Z}_p / (p^2)) \times (\mathbb{Z}_p / (p^3))$, $\mathrm{Fitt}_0^{\mathbb{Z}_p}(N) =
(p^5)$, $\ell_{\mathbb{Z}_p}(N) = 5$, and $|N| = p^5 = |\mathbb{Z}_p /
\mathrm{Fitt}_0^{\mathbb{Z}_p}(N)|$. -/
theorem padicInt_dvr_fitting_cardinality_witness (p : ℕ) [Fact p.Prime] :
    let N := (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 2}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3})
    Nontrivial N ∧ Module.IsTorsion ℤ_[p] N ∧
      TauCeti.fittingIdeal ℤ_[p] N 0 = Ideal.span {(p : ℤ_[p]) ^ 5} ∧
      Module.length ℤ_[p] N = 5 ∧
      Nat.card N = p ^ 5 ∧
      Nat.card (ℤ_[p] ⧸ TauCeti.fittingIdeal ℤ_[p] N 0) = p ^ 5 ∧
      Nat.card N = Nat.card (ℤ_[p] ⧸ TauCeti.fittingIdeal ℤ_[p] N 0) := by
  dsimp only
  let N₁ := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 2}
  let N₂ := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 3}
  let N := N₁ × N₂
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnt₁ : Nontrivial N₁ := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
      isUnit_pow_iff (by decide)]
    exact PadicInt.irreducible_p.not_isUnit
  have hnt : Nontrivial N := inferInstance
  have hN_tors : Module.IsTorsion ℤ_[p] N :=
    (Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 hp_ne))).prod
      (Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
        (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 3 hp_ne)))
  have hfit : TauCeti.fittingIdeal ℤ_[p] N 0 = Ideal.span {(p : ℤ_[p]) ^ 5} := by
    rw [TauCeti.fittingIdeal_prod_zero, TauCeti.fittingIdeal_quotient_zero,
      TauCeti.fittingIdeal_quotient_zero, Ideal.span_singleton_mul_span_singleton, ← pow_add]
  have hlen_quot : Module.length ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 5}) = 5 := by
    have hI : Ideal.span {(p : ℤ_[p]) ^ 5} = maximalIdeal ℤ_[p] ^ 5 := by
      rw [PadicInt.irreducible_p.maximalIdeal_eq, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ hI).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    norm_num
  have hlen : Module.length ℤ_[p] N = 5 := by
    rw [← length_quotient_fittingIdeal_zero_dvr hN_tors,
      (Submodule.quotEquivOfEq _ _ hfit).length_eq, hlen_quot]
  have hcard_quot : Nat.card (ℤ_[p] ⧸ TauCeti.fittingIdeal ℤ_[p] N 0) = p ^ 5 := by
    rw [Nat.card_congr (Submodule.quotEquivOfEq _ _ hfit).toEquiv,
      PadicInt.natCard_quotient_span (pow_ne_zero 5 hp_ne), PadicInt.valuation_pow,
      PadicInt.valuation_p, mul_one]
  have hcard_eq : Nat.card N = Nat.card (ℤ_[p] ⧸ TauCeti.fittingIdeal ℤ_[p] N 0) :=
    (natCard_quotient_fittingIdeal_zero_dvr hN_tors).2
  exact ⟨hnt, hN_tors, hfit, hlen, hcard_eq.trans hcard_quot, hcard_quot, hcard_eq⟩

end PadicWitnesses

end NumberTheory.IwasawaTateTwistFitting
