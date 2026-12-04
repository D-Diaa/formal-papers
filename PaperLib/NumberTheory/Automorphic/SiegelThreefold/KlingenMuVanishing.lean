/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Multiplicity
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.Summary
public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
import PaperLib.NumberTheory.Iwasawa.PoitouTate
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# DVR Base-Change and Twist Invariance of $\mu = 0$, Sinnott Rigidity, and Specialization Bounds

This module formalizes the canonical Ferrero–Washington–Sinnott $\mu = 0$ invariance principles,
analytic class-number equality upgrades, and specialized DVR length bounds over complete discrete
valuation rings $\mathcal{O}$ and Iwasawa algebras $\Lambda = \mathcal{O}\llbracket X \rrbracket$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **DVR Extension Base-Change Scaling of Weierstrass $(\mu, \lambda)$-Invariants**:
   For any DVR homomorphism $\varphi : R \to \mathcal{O}$ sending a uniformizer $\varpi_R$ to a
   nonzero element of $\mathfrak{m}_{\mathcal{O}}$ with ramification index
   $e = v_{\mathcal{O}}(\varphi(\varpi_R)) \ge 1$, base change of any power series
   $f \in R\llbracket X \rrbracket$ satisfies $\mu_{\mathcal{O}}(\varphi_* f) = e \cdot \mu_R(f)$
   and $\lambda_{\mathcal{O}}(\varphi_* f) = \lambda_R(f)$. In particular, for any mixed
   characteristic extension $\mathbb{Z}_\ell \to \mathcal{O}$ with uniformizer $\pi$ and
   $e = v_\pi(\ell) \ge 1$, $\mu(f) = 0 \iff \mu(f_{\mathcal{O}}) = 0$, faithfully transferring
   Ferrero–Washington vanishing (`Iwasawa.DigitMuVanishing`) from $\mathbb{Z}_\ell\llbracket X
   \rrbracket$ to $\mathcal{O}\llbracket X \rrbracket$.
2. **Cyclotomic Twisting Invariance of $(\mu, \lambda)$**:
   For any principal unit $u \in 1 + \mathfrak{m}_{\mathcal{O}}$ (including the image of any
   $u \in 1 + \ell \mathbb{Z}_\ell$), the $\Lambda$-automorphism $\tau_u : X \mapsto
   u (1 + X) - 1$ preserves both Weierstrass invariants $\mu(\tau_u f) = \mu(f)$ and
   $\lambda(\tau_u f) = \lambda(f)$ across all integer Tate twists $k \in \mathbb{Z}$ (in
   particular $k = 2m + 2$), preserving Ferrero–Washington $\mu = 0$ under all cyclotomic twists.
3. **Analytic Class-Number / Sinnott Equality Upgrade (Sum-of-$\lambda$ / $\mu = 0$ Rigidity)**:
   For any finite family $(g_i, f_i)_{i \in \iota}$ in $\mathcal{O}\llbracket X \rrbracket$
   satisfying $g_i \mid f_i$, $\mu(f_i) = 0$, and $\sum_i \lambda(f_i) \le \sum_i \lambda(g_i)$,
   deduces $\mu(g_i) = 0$, $\lambda(g_i) = \lambda(f_i)$, $\mathrm{Associated}\ g_i\ f_i$, and
   $(g_i) = (f_i)$ for every index $i$ simultaneously, together with distinguished-polynomial
   equality and the module-level characteristic-ideal upgrade
   $\mathrm{char}_\Lambda(X_i) = (f_i)$.
4. **Strict Finiteness and Sharp Length Bounds Under $\mu = 0$ Specialization**:
   For a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ and
   $f \in \mathrm{char}_\Lambda(M)$ with $f(u - 1) \neq 0$, proves strict finiteness (`Finite`
   and `Module.length 𝒪 < ⊤`) of $M / (X - (u - 1)) M$ and the sharp upper bound
   $\mathrm{length}_{\mathcal{O}}(M / (X - (u - 1)) M) \le \mathrm{emultiplicity}\ \pi\ (f(u - 1))$
   whenever $M[X - (u - 1)] = 0$ (which holds automatically when $M$ is pseudo-null-free or
   $\mathcal{O}$-torsion-free).
5. **Ground Realizations ($\ell = 11, m = 2$) and Sharpness Counterexamples**:
   Explicit $\mu = 0$ linear and quadratic Eisenstein distinguished realizations over
   $\mathbb{Z}_{11}\llbracket X \rrbracket$ at twist $u = (1 + 11)^{2m+2}$, together with
   sharpness counterexamples showing that $\mu \ge 1$ breaks $\lambda$-only comparison and
   produces exponential $11$-torsion growth, and that pseudo-null submodules obstruct the
   torsion-free specialization length bound.

## References

* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
* W. Sinnott, *On the $\mu$-invariant of the $\Gamma$-transform of a rational function*,
  Invent. Math. **75** (1984), 273–282.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer (1997).
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing PowerSeries
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion
open PaperLib.Iwasawa.LambdaTorsionFiniteness
open scoped BigOperators Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

attribute [local instance]
  instInhabitedTwistedModule instSubsingletonTwistedModule instNontrivialTwistedModule
  instAddCommMonoidTwistedModule instAddCommGroupTwistedModule instModuleBaseTwistedModule
  instSMulPowerSeriesTwistedModule instModulePowerSeriesTwistedModule
  instIsScalarTowerTwistedModule instModuleFiniteTwistedModule
  instRingHomInvPairTwist instRingHomInvPairTwistInv

/-! ### 1. DVR `emultiplicity` Bridge and Extension Base-Change Scaling of $(\mu, \lambda)$ -/

section DvrBaseChange

/-- Over any discrete valuation ring `𝒪` with uniformizer `π`, the extended multiplicity
`emultiplicity π a` equals the normalized additive valuation `IsDiscreteValuationRing.addVal 𝒪 a`
for every `a : 𝒪` (including `a = 0`, where both equal `⊤`). -/
theorem klingenMu_emultiplicity_eq_addVal {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {π : 𝒪} (hπ : Irreducible π) (a : 𝒪) :
    emultiplicity π a = IsDiscreteValuationRing.addVal 𝒪 a := by
  have hprime := Classical.choose_spec (IsDiscreteValuationRing.exists_prime 𝒪)
  have hassoc : Associated π (Classical.choose (IsDiscreteValuationRing.exists_prime 𝒪)) :=
    IsDiscreteValuationRing.associated_of_irreducible 𝒪 hπ hprime.irreducible
  rw [IsDiscreteValuationRing.addVal, multiplicity_addValuation_apply,
    emultiplicity_eq_of_associated_left hassoc]

private lemma enat_natCast_mul_top {e : ℕ} (he : 1 ≤ e) : (e : ℕ∞) * (⊤ : ℕ∞) = ⊤ :=
  WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))

private lemma enat_natCast_mul_strictMono {e : ℕ} (he : 1 ≤ e) {a b : ℕ∞} (hab : a < b) :
    (e : ℕ∞) * a < (e : ℕ∞) * b := by
  have ha_ne : a ≠ ⊤ := ne_top_of_lt hab
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha_ne
  rcases eq_or_ne b ⊤ with rfl | hb_ne
  · rw [enat_natCast_mul_top he, ← Nat.cast_mul]
    exact ENat.natCast_lt_top (e * m)
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb_ne
    rw [← Nat.cast_mul, ← Nat.cast_mul, ENat.natCast_lt_natCast]
    have hmn : m < n := ENat.natCast_lt_natCast.mp hab
    exact Nat.mul_lt_mul_of_pos_left hmn (by omega)

/-- **DVR valuation base-change scaling**: if `φ : R →+* 𝒪` maps a uniformizer `ϖ` of a DVR `R`
to a nonzero nonunit in a DVR `𝒪`, then `e = v_𝒪(φ ϖ) ≥ 1`, `φ` is injective, and
`addVal 𝒪 (φ a) = e * addVal R a` for every `a : R`. -/
theorem klingenMu_addVal_map_eq_ramification_mul {R 𝒪 : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (φ : R →+* 𝒪) {ϖ : R} (hϖ : Irreducible ϖ) (hφ_ne : φ ϖ ≠ 0)
    (hφ_mem : φ ϖ ∈ maximalIdeal 𝒪) :
    let e : ℕ := (IsDiscreteValuationRing.addVal 𝒪 (φ ϖ)).toNat
    1 ≤ e ∧
      (e : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪 (φ ϖ) ∧
      Function.Injective φ ∧
      ∀ a : R, IsDiscreteValuationRing.addVal 𝒪 (φ a) =
        (e : ℕ∞) * IsDiscreteValuationRing.addVal R a := by
  intro e
  have hval_ne_top : IsDiscreteValuationRing.addVal 𝒪 (φ ϖ) ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hφ_ne
  have he_coe : (e : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪 (φ ϖ) :=
    ENat.natCast_toNat hval_ne_top
  have h1_le : 1 ≤ e := by
    have hmem1 : φ ϖ ∈ maximalIdeal 𝒪 ^ 1 := by rwa [pow_one]
    rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, ← he_coe,
      Nat.cast_le] at hmem1
    exact hmem1
  have hinj : Function.Injective φ :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero φ hϖ hφ_ne
  refine ⟨h1_le, he_coe, hinj, fun a ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, IsDiscreteValuationRing.addVal_zero, IsDiscreteValuationRing.addVal_zero,
      enat_natCast_mul_top h1_le]
  · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    have hunit : IsDiscreteValuationRing.addVal 𝒪 (φ (u : R)) = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (u.isUnit.map φ)
    rw [map_mul, map_pow, IsDiscreteValuationRing.addVal_mul, hunit, zero_add,
      IsDiscreteValuationRing.addVal_pow, ← he_coe, nsmul_eq_mul,
      IsDiscreteValuationRing.addVal_def' u hϖ k, mul_comm]

/-- **Weierstrass $\mu$-invariant base-change scaling**: for any DVR homomorphism `φ : R →+* 𝒪`
sending a uniformizer `ϖ` of `R` to a nonzero element of `maximalIdeal 𝒪` with ramification index
`e = v_𝒪(φ ϖ) ≥ 1`, every power series `f : R⟦X⟧` satisfies
`(PowerSeries.map φ f).muInvariant = e * f.muInvariant`. -/
theorem klingenMu_powerSeries_muInvariant_map {R 𝒪 : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (φ : R →+* 𝒪) {ϖ : R} (hϖ : Irreducible ϖ) (hφ_ne : φ ϖ ≠ 0)
    (hφ_mem : φ ϖ ∈ maximalIdeal 𝒪) (f : R⟦X⟧) :
    (PowerSeries.map φ f).muInvariant =
      ((IsDiscreteValuationRing.addVal 𝒪 (φ ϖ)).toNat : ℕ∞) * f.muInvariant := by
  obtain ⟨h1_le, _, _, hval⟩ := klingenMu_addVal_map_eq_ramification_mul φ hϖ hφ_ne hφ_mem
  set e : ℕ := (IsDiscreteValuationRing.addVal 𝒪 (φ ϖ)).toNat
  rcases eq_or_ne f 0 with rfl | _
  · rw [map_zero, PowerSeries.muInvariant_zero, PowerSeries.muInvariant_zero,
      enat_natCast_mul_top h1_le]
  · refine le_antisymm ?_ ?_
    · have hle := (PowerSeries.map φ f).muInvariant_le_addVal_coeff f.lambdaInvariant
      rw [PowerSeries.coeff_map, hval, f.addVal_coeff_lambdaInvariant] at hle
      exact hle
    · refine PowerSeries.le_muInvariant_iff.mpr fun n ↦ ?_
      rw [PowerSeries.coeff_map, hval]
      rcases eq_or_lt_of_le (f.muInvariant_le_addVal_coeff n) with heq | hlt
      · rw [heq]
      · exact (enat_natCast_mul_strictMono h1_le hlt).le

/-- **Weierstrass $\lambda$-invariant base-change invariance**: under any DVR extension
`φ : R →+* 𝒪` with `φ ϖ ∈ maximalIdeal 𝒪 \ {0}`, every power series `f : R⟦X⟧` satisfies
`(PowerSeries.map φ f).lambdaInvariant = f.lambdaInvariant`. -/
theorem klingenMu_powerSeries_lambdaInvariant_map {R 𝒪 : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (φ : R →+* 𝒪) {ϖ : R} (hϖ : Irreducible ϖ) (hφ_ne : φ ϖ ≠ 0)
    (hφ_mem : φ ϖ ∈ maximalIdeal 𝒪) (f : R⟦X⟧) :
    (PowerSeries.map φ f).lambdaInvariant = f.lambdaInvariant := by
  obtain ⟨h1_le, _, _, hval⟩ := klingenMu_addVal_map_eq_ramification_mul φ hϖ hφ_ne hφ_mem
  rcases eq_or_ne f 0 with rfl | _
  · rw [map_zero, PowerSeries.lambdaInvariant_zero, PowerSeries.lambdaInvariant_zero]
  · refine PowerSeries.lambdaInvariant_eq_iff.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [PowerSeries.coeff_map, hval, f.addVal_coeff_lambdaInvariant,
        klingenMu_powerSeries_muInvariant_map φ hϖ hφ_ne hφ_mem f]
    · rw [PowerSeries.coeff_map, hval,
        klingenMu_powerSeries_muInvariant_map φ hϖ hφ_ne hφ_mem f]
      exact enat_natCast_mul_strictMono h1_le (PowerSeries.muInvariant_lt_addVal_coeff hi)

/-- **Module-theoretic `seriesMu` base-change scaling**: for nonzero `f : R⟦X⟧`,
`seriesMu 𝒪 (PowerSeries.map φ f) = e * seriesMu R f`. -/
theorem klingenMu_seriesMu_map {R 𝒪 : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (φ : R →+* 𝒪) {ϖ : R} (hϖ : Irreducible ϖ) (hφ_ne : φ ϖ ≠ 0)
    (hφ_mem : φ ϖ ∈ maximalIdeal 𝒪) {f : R⟦X⟧} (hf : f ≠ 0) :
    TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.map φ f) =
      (IsDiscreteValuationRing.addVal 𝒪 (φ ϖ)).toNat * TauCeti.Iwasawa.seriesMu R f := by
  obtain ⟨_, _, hinj, _⟩ := klingenMu_addVal_map_eq_ramification_mul φ hϖ hφ_ne hφ_mem
  have hmap_ne : PowerSeries.map φ f ≠ 0 := by
    intro h0
    apply hf
    ext n
    have hn := congrArg (PowerSeries.coeff n) h0
    rw [PowerSeries.coeff_map, map_zero] at hn
    exact hinj (hn.trans (map_zero φ).symm)
  apply ENat.natCast_inj.mp
  rw [TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hmap_ne,
    klingenMu_powerSeries_muInvariant_map φ hϖ hφ_ne hφ_mem f,
    ← TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf, Nat.cast_mul]

/-- Faithful transfer of `PowerSeries.muInvariant = 0` across any DVR extension `φ : R →+* 𝒪`. -/
theorem klingenMu_powerSeries_muInvariant_map_eq_zero_iff {R 𝒪 : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (φ : R →+* 𝒪) {ϖ : R} (hϖ : Irreducible ϖ) (hφ_ne : φ ϖ ≠ 0)
    (hφ_mem : φ ϖ ∈ maximalIdeal 𝒪) (f : R⟦X⟧) :
    (PowerSeries.map φ f).muInvariant = 0 ↔ f.muInvariant = 0 := by
  obtain ⟨h1_le, _, _, _⟩ := klingenMu_addVal_map_eq_ramification_mul φ hϖ hφ_ne hφ_mem
  rw [klingenMu_powerSeries_muInvariant_map φ hϖ hφ_ne hφ_mem f]
  have he0 : ((IsDiscreteValuationRing.addVal 𝒪 (φ ϖ)).toNat : ℕ∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left he0, fun h ↦ by rw [h, mul_zero]⟩

/-- Faithful transfer of `seriesMu = 0` for nonzero power series across any DVR extension
`φ : R →+* 𝒪`. -/
theorem klingenMu_seriesMu_map_eq_zero_iff {R 𝒪 : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (φ : R →+* 𝒪) {ϖ : R} (hϖ : Irreducible ϖ) (hφ_ne : φ ϖ ≠ 0)
    (hφ_mem : φ ϖ ∈ maximalIdeal 𝒪) {f : R⟦X⟧} (hf : f ≠ 0) :
    TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.map φ f) = 0 ↔ TauCeti.Iwasawa.seriesMu R f = 0 := by
  obtain ⟨h1_le, _, _, _⟩ := klingenMu_addVal_map_eq_ramification_mul φ hϖ hφ_ne hφ_mem
  rw [klingenMu_seriesMu_map φ hϖ hφ_ne hφ_mem hf, Nat.mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (by omega), fun h ↦ Or.inr h⟩

/-- **$\mathbb{Z}_\ell \to \mathcal{O}$ DVR base-change theorem**: for any extension of DVRs
`ℤ_[ℓ] → 𝒪` with uniformizer `π` (`e = v_π(ℓ) ≥ 1`), base change multiplies Weierstrass `μ` by
`e`, preserves `λ`, and faithfully transfers `μ = 0` between `ℤ_[ℓ]⟦X⟧` and `𝒪⟦X⟧`. -/
theorem klingenMu_padicBaseChange_mu_lambda {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] {π : 𝒪} (hπ : Irreducible π)
    (hℓ_ne : (ℓ : 𝒪) ≠ 0) (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪) :
    let e : ℕ := Iwasawa.ramificationIndex ℓ 𝒪
    1 ≤ e ∧
      (e : ℕ∞) = emultiplicity π (ℓ : 𝒪) ∧
      (∀ f : ℤ_[ℓ]⟦X⟧, (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) f).muInvariant =
        (e : ℕ∞) * f.muInvariant) ∧
      (∀ f : ℤ_[ℓ]⟦X⟧, (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) f).lambdaInvariant =
        f.lambdaInvariant) ∧
      (∀ {f : ℤ_[ℓ]⟦X⟧}, f ≠ 0 →
        TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) f) =
          e * TauCeti.Iwasawa.seriesMu ℤ_[ℓ] f) ∧
      (∀ {f : ℤ_[ℓ]⟦X⟧}, f ≠ 0 →
        (TauCeti.Iwasawa.seriesMu ℤ_[ℓ] f = 0 ↔
          TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) f) = 0)) := by
  intro e
  have hmap_ell : algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) = (ℓ : 𝒪) := map_natCast (algebraMap ℤ_[ℓ] 𝒪) ℓ
  have hne : algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ≠ 0 := hmap_ell.symm ▸ hℓ_ne
  have hmem : algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) ∈ maximalIdeal 𝒪 := hmap_ell.symm ▸ hℓ_mem
  have he_eq : e = (IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]))).toNat := by
    rw [hmap_ell]
    exact Iwasawa.ramificationIndex_def ℓ 𝒪
  obtain ⟨h1, hcoe, _, _⟩ :=
    klingenMu_addVal_map_eq_ramification_mul (algebraMap ℤ_[ℓ] 𝒪) PadicInt.irreducible_p hne hmem
  refine ⟨he_eq.symm ▸ h1, ?_, fun f ↦ ?_, fun f ↦ ?_, fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [he_eq, hcoe, hmap_ell, klingenMu_emultiplicity_eq_addVal hπ]
  · rw [he_eq]
    exact klingenMu_powerSeries_muInvariant_map (algebraMap ℤ_[ℓ] 𝒪)
      PadicInt.irreducible_p hne hmem f
  · exact klingenMu_powerSeries_lambdaInvariant_map (algebraMap ℤ_[ℓ] 𝒪)
      PadicInt.irreducible_p hne hmem f
  · rw [he_eq]
    exact klingenMu_seriesMu_map (algebraMap ℤ_[ℓ] 𝒪) PadicInt.irreducible_p hne hmem hf
  · exact (klingenMu_seriesMu_map_eq_zero_iff (algebraMap ℤ_[ℓ] 𝒪)
      PadicInt.irreducible_p hne hmem hf).symm

/-- **Ferrero–Washington $\mu = 0$ base-change transfer (prime conductor)**: for any odd prime
`ℓ ≠ 2`, odd character `χ` mod `1 * ℓ`, `c ≥ 2` coprime to `ℓ`, and DVR extension `ℤ_[ℓ] → 𝒪`,
the base-changed Stickelberger power series in `𝒪⟦X⟧` has `μ = 0`. -/
theorem klingenMu_ferreroWashington_baseChange_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hℓ_ne : (ℓ : 𝒪) ≠ 0) (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪)
    {χ : MulChar (ZMod (1 * ℓ)) ℤ_[ℓ]} (hχ_odd : χ (-1) = -1) {c : ℕ} (hc : Nat.Coprime c ℓ)
    (hc2 : 2 ≤ c) :
    let hℓZ : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    let F := Iwasawa.DigitMuVanishing.stickelbergerSeries hℓ2 hℓZ χ hc
    (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) F).muInvariant = 0 ∧
      TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) F) = 0 := by
  intro hℓZ F
  have hμZ : F.muInvariant = 0 :=
    Iwasawa.DigitMuVanishing.muInvariant_stickelbergerSeries_conductor_prime hℓ2 hℓZ hχ_odd hc hc2
  have hmap_ell : algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) = (ℓ : 𝒪) := map_natCast _ ℓ
  have hμO : (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) F).muInvariant = 0 :=
    (klingenMu_powerSeries_muInvariant_map_eq_zero_iff (algebraMap ℤ_[ℓ] 𝒪)
      PadicInt.irreducible_p (hmap_ell.symm ▸ hℓ_ne) (hmap_ell.symm ▸ hℓ_mem) F).mpr hμZ
  refine ⟨hμO, ?_⟩
  rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant, hμO, ENat.toNat_zero]

/-- **Ferrero–Washington $\mu = 0$ base-change transfer (composite conductor `d * ℓ`)**: for any
odd prime `ℓ ≠ 2`, `[NeZero d]` coprime to `ℓ`, odd character `χ` mod `d * ℓ` with nontrivial
tame part `charModD hd_cop χ ≠ 1`, and DVR extension `ℤ_[ℓ] → 𝒪`, the base-changed unregularized
Stickelberger series in `𝒪⟦X⟧` has `μ = 0`. -/
theorem klingenMu_ferreroWashington_baseChange_composite {ℓ d : ℕ} [Fact ℓ.Prime] [NeZero d]
    (hℓ2 : ℓ ≠ 2) (hd_cop : Nat.Coprime d ℓ) {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] (hℓ_ne : (ℓ : 𝒪) ≠ 0)
    (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪) {χ : MulChar (ZMod (d * ℓ)) ℤ_[ℓ]}
    (hχ_odd : χ (-1) = -1) (hχd : Iwasawa.DigitMuVanishing.charModD hd_cop χ ≠ 1) :
    let hℓZ : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    let F := Iwasawa.DigitMuVanishing.unregStickelbergerSeries hℓ2 hd_cop hℓZ hχd
    (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) F).muInvariant = 0 ∧
      TauCeti.Iwasawa.seriesMu 𝒪 (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) F) = 0 := by
  intro hℓZ F
  have hμZ : F.muInvariant = 0 :=
    Iwasawa.DigitMuVanishing.muInvariant_unregStickelbergerSeries_eq_zero
      hℓ2 hd_cop hℓZ hχ_odd hχd
  have hmap_ell : algebraMap ℤ_[ℓ] 𝒪 (ℓ : ℤ_[ℓ]) = (ℓ : 𝒪) := map_natCast _ ℓ
  have hμO : (PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪) F).muInvariant = 0 :=
    (klingenMu_powerSeries_muInvariant_map_eq_zero_iff (algebraMap ℤ_[ℓ] 𝒪)
      PadicInt.irreducible_p (hmap_ell.symm ▸ hℓ_ne) (hmap_ell.symm ▸ hℓ_mem) F).mpr hμZ
  refine ⟨hμO, ?_⟩
  rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant, hμO, ENat.toNat_zero]

end DvrBaseChange

/-! ### 2. Cyclotomic Twisting Invariance of Weierstrass $(\mu, \lambda)$-Invariants -/

section CyclotomicTwistInvariance

/-- Functorial pushforward of principal units `1 + 𝔪_R →* 1 + 𝔪_𝒪` along a ring homomorphism
carrying `maximalIdeal R` into `maximalIdeal 𝒪`. -/
@[expose]
def klingenMuMapPrincipalUnit {R 𝒪 : Type*} [CommRing R] [IsLocalRing R]
    [CommRing 𝒪] [IsLocalRing 𝒪] (φ : R →+* 𝒪)
    (hφ : ∀ x ∈ maximalIdeal R, φ x ∈ maximalIdeal 𝒪) :
    principalUnits R →* principalUnits 𝒪 where
  toFun u := ⟨Units.map φ.toMonoidHom u.1, by
    rw [mem_principalUnits_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← map_one φ, ← map_sub]
    exact hφ _ (coe_sub_one_mem_maximalIdeal u)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map φ.toMonoidHom)
  map_mul' u v := by
    apply Subtype.ext
    exact map_mul (Units.map φ.toMonoidHom) u.1 v.1

/-- Canonical lift of a `p`-adic principal unit `u ∈ 1 + ℓ ℤ_[ℓ]` to `principalUnits 𝒪` over any
local `ℤ_[ℓ]`-algebra `𝒪` with `(ℓ : 𝒪) ∈ maximalIdeal 𝒪`. -/
@[expose]
def klingenMuPadicPrincipalUnitToDvr {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪) :
    principalUnits ℤ_[ℓ] →* principalUnits 𝒪 :=
  klingenMuMapPrincipalUnit (algebraMap ℤ_[ℓ] 𝒪) fun x hx ↦ by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, map_natCast]
    exact Ideal.mul_mem_right _ (maximalIdeal 𝒪) hℓ_mem

@[simp]
theorem klingenMu_padicPrincipalUnitToDvr_coe {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪)
    (u : principalUnits ℤ_[ℓ]) :
    (((klingenMuPadicPrincipalUnitToDvr hℓ_mem u : 𝒪ˣ) : 𝒪)) =
      algebraMap ℤ_[ℓ] 𝒪 ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) :=
  rfl

/-- Canonical `𝒪⟦X⟧`-linear equivalence identifying the cyclic quotient by the twisted series
`τ_u(f)` with the twisted module `(𝒪⟦X⟧ ⧸ Ideal.span {f})⟨u⁻¹⟩`. -/
@[expose]
def klingenMuQuotientTwistEquiv {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] (u : principalUnits 𝒪) (f : 𝒪⟦X⟧) :
    (𝒪⟦X⟧ ⧸ Ideal.span {twistRingEquiv u.2 f}) ≃ₗ[𝒪⟦X⟧]
      TwistedModule 𝒪 u⁻¹ (𝒪⟦X⟧ ⧸ Ideal.span {f}) := by
  let φ : 𝒪⟦X⟧ →ₗ[𝒪⟦X⟧] TwistedModule 𝒪 u⁻¹ (𝒪⟦X⟧ ⧸ Ideal.span {f}) :=
    { toFun := fun g ↦ ⟨Ideal.Quotient.mk (Ideal.span {f}) (twistRingEquiv (u⁻¹).2 g)⟩
      map_add' := fun g₁ g₂ ↦ TwistedModule.ext (by rw [map_add, map_add]; rfl)
      map_smul' := fun a g ↦ TwistedModule.ext (by
        change Ideal.Quotient.mk (Ideal.span {f}) (twistRingEquiv (u⁻¹).2 (a * g)) =
          twistRingEquiv (u⁻¹).2 a •
            Ideal.Quotient.mk (Ideal.span {f}) (twistRingEquiv (u⁻¹).2 g)
        rw [map_mul]
        rfl) }
  have hker : LinearMap.ker φ = Ideal.span {twistRingEquiv u.2 f} := by
    ext g
    simp only [LinearMap.mem_ker, Ideal.mem_span_singleton]
    change (⟨Ideal.Quotient.mk (Ideal.span {f}) (twistRingEquiv (u⁻¹).2 g)⟩ :
        TwistedModule 𝒪 u⁻¹ (𝒪⟦X⟧ ⧸ Ideal.span {f})) = 0 ↔ _
    rw [TwistedModule.ext_iff, ofTwisted_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv u.2 q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨twistRingEquiv (u⁻¹).2 q, ?_⟩⟩
    · have h := congrArg (twistRingEquiv u.2) hq
      rw [map_mul, ← twistRingEquiv_symm u.2, RingEquiv.apply_symm_apply] at h
      exact h
    · have h := congrArg (twistRingEquiv (u⁻¹).2) hq
      rw [map_mul, ← twistRingEquiv_symm u.2, RingEquiv.symm_apply_apply] at h
      exact h
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective y.ofTwisted
    refine ⟨twistRingEquiv u.2 h, TwistedModule.ext ?_⟩
    change Ideal.Quotient.mk (Ideal.span {f}) (twistRingEquiv (u⁻¹).2 (twistRingEquiv u.2 h)) =
      y.ofTwisted
    rw [← twistRingEquiv_symm u.2, RingEquiv.symm_apply_apply, hh]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)

/-- **Twisting invariance of `seriesMu`**: over a complete DVR `𝒪`, `τ_u : X ↦ u(1 + X) - 1`
preserves `seriesMu 𝒪` for every principal unit `u ∈ 1 + 𝔪_𝒪`. -/
theorem klingenMu_seriesMu_twistRingEquiv {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {u : 𝒪ˣ}
    (hu : u ∈ principalUnits 𝒪) (f : 𝒪⟦X⟧) :
    TauCeti.Iwasawa.seriesMu 𝒪 (twistRingEquiv hu f) = TauCeti.Iwasawa.seriesMu 𝒪 f := by
  let u' : principalUnits 𝒪 := ⟨u, hu⟩
  rw [TauCeti.Iwasawa.seriesMu_def, TauCeti.Iwasawa.seriesMu_def,
    (klingenMuQuotientTwistEquiv u' f).muInvariant_eq, muInvariant_twistedModule]

/-- **Twisting invariance of `seriesLambda`**: over a complete DVR `𝒪`, `τ_u : X ↦ u(1 + X) - 1`
preserves `seriesLambda 𝒪` for every principal unit `u ∈ 1 + 𝔪_𝒪`. -/
theorem klingenMu_seriesLambda_twistRingEquiv {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {u : 𝒪ˣ}
    (hu : u ∈ principalUnits 𝒪) (f : 𝒪⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda 𝒪 (twistRingEquiv hu f) = TauCeti.Iwasawa.seriesLambda 𝒪 f := by
  let u' : principalUnits 𝒪 := ⟨u, hu⟩
  rw [TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.seriesLambda_def,
    (klingenMuQuotientTwistEquiv u' f).lambdaInvariant_eq, lambdaInvariant_twistedModule]

/-- **Twisting invariance of `PowerSeries.muInvariant`**: for every `u ∈ 1 + 𝔪_𝒪` and
`f : 𝒪⟦X⟧`, `(twistRingEquiv hu f).muInvariant = f.muInvariant`. -/
theorem klingenMu_powerSeries_muInvariant_twistRingEquiv {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {u : 𝒪ˣ}
    (hu : u ∈ principalUnits 𝒪) (f : 𝒪⟦X⟧) :
    (twistRingEquiv hu f).muInvariant = f.muInvariant := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero]
  · have htf : twistRingEquiv hu f ≠ 0 := by
      intro h0
      exact hf ((twistRingEquiv hu).injective (h0.trans (map_zero _).symm))
    rw [← TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant htf,
      ← TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf,
      klingenMu_seriesMu_twistRingEquiv hu f]

/-- **Twisting invariance of `PowerSeries.lambdaInvariant`**: for every `u ∈ 1 + 𝔪_𝒪` and
`f : 𝒪⟦X⟧`, `(twistRingEquiv hu f).lambdaInvariant = f.lambdaInvariant`. -/
theorem klingenMu_powerSeries_lambdaInvariant_twistRingEquiv {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] {u : 𝒪ˣ}
    (hu : u ∈ principalUnits 𝒪) (f : 𝒪⟦X⟧) :
    (twistRingEquiv hu f).lambdaInvariant = f.lambdaInvariant := by
  rw [← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
    ← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
    klingenMu_seriesLambda_twistRingEquiv hu f]

/-- **Iterated cyclotomic Tate-twist invariance**: for any `u ∈ principalUnits 𝒪` and any integer
twist `k : ℤ` (in particular `2 * m + 2`), `twistRingEquiv (u ^ k).2` preserves both Weierstrass
and module $(\mu, \lambda)$-invariants. -/
theorem klingenMu_twistRingEquiv_zpow_invariants {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] (u : principalUnits 𝒪)
    (k : ℤ) (f : 𝒪⟦X⟧) :
    (twistRingEquiv (u ^ k).2 f).muInvariant = f.muInvariant ∧
      (twistRingEquiv (u ^ k).2 f).lambdaInvariant = f.lambdaInvariant ∧
      TauCeti.Iwasawa.seriesMu 𝒪 (twistRingEquiv (u ^ k).2 f) = TauCeti.Iwasawa.seriesMu 𝒪 f ∧
      TauCeti.Iwasawa.seriesLambda 𝒪 (twistRingEquiv (u ^ k).2 f) =
        TauCeti.Iwasawa.seriesLambda 𝒪 f :=
  ⟨klingenMu_powerSeries_muInvariant_twistRingEquiv (u ^ k).2 f,
   klingenMu_powerSeries_lambdaInvariant_twistRingEquiv (u ^ k).2 f,
   klingenMu_seriesMu_twistRingEquiv (u ^ k).2 f,
   klingenMu_seriesLambda_twistRingEquiv (u ^ k).2 f⟩

/-- **Ferrero–Washington $\mu = 0$ invariance under DVR base change and cyclotomic Tate twists**
(prime conductor): for any odd prime `ℓ ≠ 2`, odd character `χ` mod `1 * ℓ`, `c ≥ 2` coprime to
`ℓ`, complete DVR `𝒪` over `ℤ_[ℓ]`, `u ∈ 1 + ℓ ℤ_[ℓ]`, and integer twist `k : ℤ` (e.g.,
`k = 2 * m + 2`), the twisted base-changed Stickelberger series in `𝒪⟦X⟧` has `μ = 0`. -/
theorem klingenMu_ferreroWashington_cyclotomicTwist_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hℓ_ne : (ℓ : 𝒪) ≠ 0) (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪)
    {χ : MulChar (ZMod (1 * ℓ)) ℤ_[ℓ]} (hχ_odd : χ (-1) = -1) {c : ℕ} (hc : Nat.Coprime c ℓ)
    (hc2 : 2 ≤ c) (u : principalUnits ℤ_[ℓ]) (k : ℤ) :
    let hℓZ : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    let u𝒪 : principalUnits 𝒪 := klingenMuPadicPrincipalUnitToDvr hℓ_mem u
    let F := PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪)
      (Iwasawa.DigitMuVanishing.stickelbergerSeries hℓ2 hℓZ χ hc)
    (twistRingEquiv (u𝒪 ^ k).2 F).muInvariant = 0 ∧
      TauCeti.Iwasawa.seriesMu 𝒪 (twistRingEquiv (u𝒪 ^ k).2 F) = 0 := by
  intro hℓZ u𝒪 F
  obtain ⟨hμF, hserF⟩ :=
    klingenMu_ferreroWashington_baseChange_prime hℓ2 hℓ_ne hℓ_mem hχ_odd hc hc2
  obtain ⟨hμt, _, hsert, _⟩ := klingenMu_twistRingEquiv_zpow_invariants u𝒪 k F
  exact ⟨hμt.trans hμF, hsert.trans hserF⟩

/-- **Ferrero–Washington $\mu = 0$ invariance under DVR base change and cyclotomic Tate twists**
(composite conductor `d * ℓ`): for any odd prime `ℓ ≠ 2`, `[NeZero d]` coprime to `ℓ`, odd
character `χ` mod `d * ℓ` with nontrivial tame part, complete DVR `𝒪` over `ℤ_[ℓ]`,
`u ∈ 1 + ℓ ℤ_[ℓ]`, and integer twist `k : ℤ` (e.g., `k = 2 * m + 2`), the twisted base-changed
unregularized Stickelberger series in `𝒪⟦X⟧` has `μ = 0`. -/
theorem klingenMu_ferreroWashington_cyclotomicTwist_composite {ℓ d : ℕ} [Fact ℓ.Prime] [NeZero d]
    (hℓ2 : ℓ ≠ 2) (hd_cop : Nat.Coprime d ℓ) {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hℓ_ne : (ℓ : 𝒪) ≠ 0) (hℓ_mem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪)
    {χ : MulChar (ZMod (d * ℓ)) ℤ_[ℓ]} (hχ_odd : χ (-1) = -1)
    (hχd : Iwasawa.DigitMuVanishing.charModD hd_cop χ ≠ 1) (u : principalUnits ℤ_[ℓ]) (k : ℤ) :
    let hℓZ : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    let u𝒪 : principalUnits 𝒪 := klingenMuPadicPrincipalUnitToDvr hℓ_mem u
    let F := PowerSeries.map (algebraMap ℤ_[ℓ] 𝒪)
      (Iwasawa.DigitMuVanishing.unregStickelbergerSeries hℓ2 hd_cop hℓZ hχd)
    (twistRingEquiv (u𝒪 ^ k).2 F).muInvariant = 0 ∧
      TauCeti.Iwasawa.seriesMu 𝒪 (twistRingEquiv (u𝒪 ^ k).2 F) = 0 := by
  intro hℓZ u𝒪 F
  obtain ⟨hμF, hserF⟩ :=
    klingenMu_ferreroWashington_baseChange_composite hℓ2 hd_cop hℓ_ne hℓ_mem hχ_odd hχd
  obtain ⟨hμt, _, hsert, _⟩ := klingenMu_twistRingEquiv_zpow_invariants u𝒪 k F
  exact ⟨hμt.trans hμF, hsert.trans hserF⟩

end CyclotomicTwistInvariance

/-! ### 3. Analytic Class-Number / Sinnott Equality Upgrade (Sum-of-$\lambda$ Rigidity) -/

section SinnottEqualityUpgrade

/-- **Sum-of-$\lambda$ / $\mu = 0$ Rigidity Lemma (`PowerSeries.muInvariant` form)**:
for a finite family `(g i, f i)` over a complete DVR `𝒪` satisfying `g i ∣ f i`,
`(f i).muInvariant = 0`, and `∑ i, (f i).lambdaInvariant ≤ ∑ i, (g i).lambdaInvariant`,
concludes `(g i).muInvariant = 0`, `(g i).lambdaInvariant = (f i).lambdaInvariant`,
`Associated (g i) (f i)`, and `Ideal.span {g i} = Ideal.span {f i}` for every `i` simultaneously.
-/
theorem klingenMu_sum_lambda_rigidity_muInvariant {𝒪 ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Fintype ι]
    {g f : ι → 𝒪⟦X⟧} (hdvd : ∀ i, g i ∣ f i) (hμf : ∀ i, (f i).muInvariant = 0)
    (hsum : ∑ i, (f i).lambdaInvariant ≤ ∑ i, (g i).lambdaInvariant) :
    ∀ i, (g i).muInvariant = 0 ∧
      (g i).lambdaInvariant = (f i).lambdaInvariant ∧
      Associated (g i) (f i) ∧
      Ideal.span {g i} = Ideal.span {f i} := by
  have hf_ne : ∀ i, f i ≠ 0 := fun i h0 ↦ by
    have h := hμf i
    rw [h0, PowerSeries.muInvariant_zero] at h
    exact WithTop.top_ne_zero h
  have hg_ne : ∀ i, g i ≠ 0 := fun i h0 ↦ by
    have hd := hdvd i
    rw [h0, zero_dvd_iff] at hd
    exact hf_ne i hd
  have hserμf : ∀ i, TauCeti.Iwasawa.seriesMu 𝒪 (f i) = 0 := fun i ↦ by
    rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant, hμf i, ENat.toNat_zero]
  have hserμg : ∀ i, TauCeti.Iwasawa.seriesMu 𝒪 (g i) = 0 := fun i ↦ by
    have hle := TauCeti.Iwasawa.seriesMu_le_of_dvd (hdvd i) (hf_ne i)
    rw [hserμf i] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hlam_le : ∀ i, (g i).lambdaInvariant ≤ (f i).lambdaInvariant := fun i ↦ by
    rw [← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
      ← TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant]
    exact TauCeti.Iwasawa.seriesLambda_le_of_dvd (hdvd i) (hf_ne i)
  have hsum_eq : ∑ i, (g i).lambdaInvariant = ∑ i, (f i).lambdaInvariant :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hlam_le i) hsum
  have hlam_eq : ∀ i, (g i).lambdaInvariant = (f i).lambdaInvariant := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hlam_le j)).mp hsum_eq i (Finset.mem_univ i)
  intro i
  have hμg : (g i).muInvariant = 0 := by
    rw [← TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant (hg_ne i), hserμg i,
      Nat.cast_zero]
  have hserlam_eq :
      TauCeti.Iwasawa.seriesLambda 𝒪 (g i) = TauCeti.Iwasawa.seriesLambda 𝒪 (f i) := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant, hlam_eq i]
  have hassoc : Associated (g i) (f i) :=
    TauCeti.Iwasawa.associated_of_dvd_of_seriesMu_eq_of_seriesLambda_eq
      (hdvd i) (hf_ne i) ((hserμg i).trans (hserμf i).symm) hserlam_eq
  exact ⟨hμg, hlam_eq i, hassoc, Ideal.span_singleton_eq_span_singleton.mpr hassoc⟩

/-- **Sum-of-$\lambda$ / $\mu = 0$ Rigidity Lemma (`seriesMu`/`seriesLambda` form)**:
for a finite family `(g i, f i)` of nonzero power series over a complete DVR `𝒪` with `g i ∣ f i`,
`seriesMu 𝒪 (f i) = 0`, and `∑ i, seriesLambda 𝒪 (f i) ≤ ∑ i, seriesLambda 𝒪 (g i)`, concludes
`seriesMu 𝒪 (g i) = 0`, `seriesLambda 𝒪 (g i) = seriesLambda 𝒪 (f i)`, `Associated (g i) (f i)`,
and `Ideal.span {g i} = Ideal.span {f i}` for every `i`. -/
theorem klingenMu_sum_lambda_rigidity_series {𝒪 ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Fintype ι]
    {g f : ι → 𝒪⟦X⟧} (hdvd : ∀ i, g i ∣ f i) (hf : ∀ i, f i ≠ 0)
    (hμf : ∀ i, TauCeti.Iwasawa.seriesMu 𝒪 (f i) = 0)
    (hsum : ∑ i, TauCeti.Iwasawa.seriesLambda 𝒪 (f i) ≤
      ∑ i, TauCeti.Iwasawa.seriesLambda 𝒪 (g i)) :
    ∀ i, TauCeti.Iwasawa.seriesMu 𝒪 (g i) = 0 ∧
      TauCeti.Iwasawa.seriesLambda 𝒪 (g i) = TauCeti.Iwasawa.seriesLambda 𝒪 (f i) ∧
      Associated (g i) (f i) ∧
      Ideal.span {g i} = Ideal.span {f i} := by
  have hμf' : ∀ i, (f i).muInvariant = 0 := fun i ↦ by
    rw [← TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant (hf i), hμf i, Nat.cast_zero]
  have hsum' : ∑ i, (f i).lambdaInvariant ≤ ∑ i, (g i).lambdaInvariant := by
    simpa only [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant] using hsum
  have hrig := klingenMu_sum_lambda_rigidity_muInvariant hdvd hμf' hsum'
  intro i
  obtain ⟨hμg, hlam, hassoc, hspan⟩ := hrig i
  refine ⟨?_, ?_, hassoc, hspan⟩
  · rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant, hμg, ENat.toNat_zero]
  · rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant, hlam]

/-- **Distinguished-polynomial sum-of-degree rigidity**: for finite families of distinguished
polynomials `P, Q : ι → 𝒪[X]` over a complete DVR `𝒪`, if `(P i : 𝒪⟦X⟧) ∣ (Q i : 𝒪⟦X⟧)` for all
`i` and `∑ i, (Q i).natDegree ≤ ∑ i, (P i).natDegree`, then `P i = Q i` and
`Ideal.span {(P i : 𝒪⟦X⟧)} = Ideal.span {(Q i : 𝒪⟦X⟧)}` for every `i`. -/
theorem klingenMu_distinguished_sum_deg_rigidity {𝒪 ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Fintype ι]
    {P Q : ι → 𝒪[X]} (hP : ∀ i, (P i).IsDistinguishedAt (maximalIdeal 𝒪))
    (hQ : ∀ i, (Q i).IsDistinguishedAt (maximalIdeal 𝒪))
    (hdvd : ∀ i, (P i : 𝒪⟦X⟧) ∣ (Q i : 𝒪⟦X⟧))
    (hsum : ∑ i, (Q i).natDegree ≤ ∑ i, (P i).natDegree) :
    ∀ i, P i = Q i ∧ Ideal.span {(P i : 𝒪⟦X⟧)} = Ideal.span {(Q i : 𝒪⟦X⟧)} := by
  have hWFP (i : ι) : ((P i : 𝒪⟦X⟧)).IsWeierstrassFactorization (P i) 1 :=
    ⟨hP i, isUnit_one, (mul_one _).symm⟩
  have hWFQ (i : ι) : ((Q i : 𝒪⟦X⟧)).IsWeierstrassFactorization (Q i) 1 :=
    ⟨hQ i, isUnit_one, (mul_one _).symm⟩
  have hμQ : ∀ i, ((Q i : 𝒪⟦X⟧)).muInvariant = 0 := fun i ↦ (hWFQ i).muInvariant_eq_zero
  have hlamP : ∀ i, ((P i : 𝒪⟦X⟧)).lambdaInvariant = (P i).natDegree :=
    fun i ↦ (hWFP i).natDegree_eq_lambdaInvariant.symm
  have hlamQ : ∀ i, ((Q i : 𝒪⟦X⟧)).lambdaInvariant = (Q i).natDegree :=
    fun i ↦ (hWFQ i).natDegree_eq_lambdaInvariant.symm
  have hsum' : ∑ i, ((Q i : 𝒪⟦X⟧)).lambdaInvariant ≤ ∑ i, ((P i : 𝒪⟦X⟧)).lambdaInvariant := by
    simpa only [hlamP, hlamQ] using hsum
  have hrig := klingenMu_sum_lambda_rigidity_muInvariant hdvd hμQ hsum'
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  intro i
  obtain ⟨_, _, ⟨u, hu⟩, hspan⟩ := hrig i
  have heq : PowerSeries.C (ϖ ^ 0) * (u : 𝒪⟦X⟧) * (P i : 𝒪⟦X⟧) =
      PowerSeries.C (ϖ ^ 0) * ((1 : 𝒪⟦X⟧ˣ) : 𝒪⟦X⟧) * (Q i : 𝒪⟦X⟧) := by
    rw [pow_zero, map_one, one_mul, one_mul, Units.val_one, one_mul, mul_comm, hu]
  exact ⟨((PowerSeries.C_pow_mul_unit_mul_inj hϖ (hP i) (hQ i)).mp heq).2.2, hspan⟩

/-- **Module-level Sinnott / Analytic Class-Number Upgrade**: for a finite family of finitely
generated torsion `𝒪⟦X⟧`-modules `M i` and power series `f i` with `(f i) ≤ char_Λ(M i)`,
`(f i).muInvariant = 0`, and `∑ i, (f i).lambdaInvariant ≤ ∑ i, lambdaInvariant 𝒪 (M i)`,
concludes `muInvariant 𝒪 (M i) = 0`, `lambdaInvariant 𝒪 (M i) = (f i).lambdaInvariant`, and
`charIdeal 𝒪⟦X⟧ (M i) = Ideal.span {f i}` for every `i` simultaneously. -/
theorem klingenMu_charIdeal_equality_upgrade_of_sum_lambda {𝒪 ι : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module 𝒪⟦X⟧ (M i)]
    (hM : ∀ i, Module.IsTorsion 𝒪⟦X⟧ (M i)) {f : ι → 𝒪⟦X⟧}
    (hle : ∀ i, Ideal.span {f i} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (M i))
    (hμf : ∀ i, (f i).muInvariant = 0)
    (hsum : ∑ i, (f i).lambdaInvariant ≤ ∑ i, TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i)) :
    ∀ i, TauCeti.Iwasawa.muInvariant 𝒪 (M i) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i) = (f i).lambdaInvariant ∧
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (M i) = Ideal.span {f i} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  let g : ι → 𝒪⟦X⟧ := fun i ↦
    PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant 𝒪 (M i)) *
      (TauCeti.Iwasawa.charPoly 𝒪 (M i) : 𝒪⟦X⟧)
  have hchar : ∀ i, TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (M i) = Ideal.span {g i} := fun i ↦
    TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ (hM i)
  have hdvd : ∀ i, g i ∣ f i := fun i ↦
    Ideal.span_singleton_le_span_singleton.mp (hchar i ▸ hle i)
  have hlamg : ∀ i, (g i).lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant 𝒪 (M i) := fun i ↦ by
    have hWF : ((TauCeti.Iwasawa.charPoly 𝒪 (M i) : 𝒪⟦X⟧)).IsWeierstrassFactorization
        (TauCeti.Iwasawa.charPoly 𝒪 (M i)) 1 :=
      ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly, isUnit_one, (mul_one _).symm⟩
    rw [PowerSeries.lambdaInvariant_C_mul (pow_ne_zero _ hϖ.ne_zero),
      ← hWF.natDegree_eq_lambdaInvariant, ← TauCeti.Iwasawa.lambdaInvariant_def]
  have hsum' : ∑ i, (f i).lambdaInvariant ≤ ∑ i, (g i).lambdaInvariant := by
    simpa only [hlamg] using hsum
  have hrig := klingenMu_sum_lambda_rigidity_muInvariant hdvd hμf hsum'
  intro i
  obtain ⟨hμg, hlam, _, hspan⟩ := hrig i
  have hWF : ((TauCeti.Iwasawa.charPoly 𝒪 (M i) : 𝒪⟦X⟧)).IsWeierstrassFactorization
      (TauCeti.Iwasawa.charPoly 𝒪 (M i)) 1 :=
    ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly, isUnit_one, (mul_one _).symm⟩
  have hμM : TauCeti.Iwasawa.muInvariant 𝒪 (M i) = 0 := by
    rw [PowerSeries.muInvariant_C_mul, hϖ.addVal_pow, hWF.muInvariant_eq_zero, add_zero,
      Nat.cast_eq_zero] at hμg
    exact hμg
  exact ⟨hμM, (hlamg i).symm.trans hlam, (hchar i).trans hspan⟩

end SinnottEqualityUpgrade

/-! ### 4. Strict Finiteness and Sharp Length Bounds Under $\mu = 0$ Specialization -/

section SpecializationBounds

/-- Principal unit `1 + c ∈ principalUnits 𝒪` associated to any `c ∈ maximalIdeal 𝒪`. -/
@[expose]
def klingenMuPrincipalUnitOfMemMaximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {c : 𝒪} (hc : c ∈ maximalIdeal 𝒪) : principalUnits 𝒪 :=
  ⟨(show IsUnit (1 + c) by
      rw [show (1 : 𝒪) + c = 1 - (-c) by ring]
      exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        ((IsLocalRing.mem_maximalIdeal _).mp ((maximalIdeal 𝒪).neg_mem hc))).unit,
    by
      rw [mem_principalUnits_iff, IsUnit.unit_spec, add_sub_cancel_left]
      exact hc⟩

@[simp]
theorem klingenMu_principalUnitOfMemMaximalIdeal_sub_one {𝒪 : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] {c : 𝒪} (hc : c ∈ maximalIdeal 𝒪) :
    (((klingenMuPrincipalUnitOfMemMaximalIdeal hc : 𝒪ˣ) : 𝒪)) - 1 = c := by
  simp [klingenMuPrincipalUnitOfMemMaximalIdeal]

/-- Over a local ring `𝒪`, the linear quotient `QuotSMulTop (X - C (u - 1)) M` is `𝒪`-linearly
equivalent to the twisted coinvariant quotient `QuotSMulTop (twistSeries (u⁻¹)) M`. -/
@[expose]
def klingenMuQuotSMulTopXSubCEquivTwist {𝒪 M : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    (u : principalUnits 𝒪) :
    QuotSMulTop (PowerSeries.X - PowerSeries.C (((u : 𝒪ˣ) : 𝒪) - 1)) M ≃ₗ[𝒪]
      QuotSMulTop (twistSeries (((u⁻¹ : principalUnits 𝒪) : 𝒪ˣ) : 𝒪)) M := by
  have heq : (PowerSeries.X - PowerSeries.C (((u : 𝒪ˣ) : 𝒪) - 1) : 𝒪⟦X⟧) •
        (⊤ : Submodule 𝒪⟦X⟧ M) =
      twistSeries (((u⁻¹ : principalUnits 𝒪) : 𝒪ˣ) : 𝒪) • (⊤ : Submodule 𝒪⟦X⟧ M) := by
    have htw := twistSeries_eq_C_mul_X_sub_C (u.1⁻¹)
    rw [inv_inv] at htw
    change _ = twistSeries ((u.1⁻¹ : 𝒪ˣ) : 𝒪) • (⊤ : Submodule 𝒪⟦X⟧ M)
    rw [htw]
    ext m
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨PowerSeries.C (u.1 : 𝒪) • x, ?_⟩,
      fun ⟨y, hy⟩ ↦ ⟨PowerSeries.C ((u.1⁻¹ : 𝒪ˣ) : 𝒪) • y, ?_⟩⟩
    · rw [← mul_smul, mul_assoc, mul_comm (PowerSeries.X - _), ← mul_assoc, ← map_mul,
        Units.inv_mul, map_one, one_mul, hx]
    · rw [← mul_smul, mul_comm (PowerSeries.X - _), hy]
  exact (Submodule.quotEquivOfEq _ _ heq).restrictScalars 𝒪

/-- Over a local ring `𝒪`, the `(X - C (u - 1))`-torsion submodule of `M` is `𝒪`-linearly
equivalent to the `twistSeries (u⁻¹)`-torsion submodule of `M`. -/
@[expose]
def klingenMuTorsionByXSubCEquivTwist {𝒪 M : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    (u : principalUnits 𝒪) :
    Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C (((u : 𝒪ˣ) : 𝒪) - 1)) ≃ₗ[𝒪]
      Submodule.torsionBy 𝒪⟦X⟧ M (twistSeries (((u⁻¹ : principalUnits 𝒪) : 𝒪ˣ) : 𝒪)) := by
  have htw := twistSeries_eq_C_mul_X_sub_C (u.1⁻¹)
  rw [inv_inv] at htw
  have heq : Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C (((u : 𝒪ˣ) : 𝒪) - 1)) =
      Submodule.torsionBy 𝒪⟦X⟧ M (twistSeries (((u⁻¹ : principalUnits 𝒪) : 𝒪ˣ) : 𝒪)) := by
    ext m
    simp only [Submodule.mem_torsionBy_iff]
    change (PowerSeries.X - PowerSeries.C ((u.1 : 𝒪) - 1)) • m = 0 ↔
      twistSeries ((u.1⁻¹ : 𝒪ˣ) : 𝒪) • m = 0
    rw [htw, mul_smul]
    refine ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ ?_⟩
    have hmul := congrArg (fun z : M ↦ PowerSeries.C (u.1 : 𝒪) • z) h
    rw [← mul_smul, ← map_mul, Units.mul_inv, map_one, one_smul, smul_zero] at hmul
    exact hmul
  exact (LinearEquiv.ofEq _ _ heq).restrictScalars 𝒪

private lemma annihilator_C_pow_of_isPseudoNull {𝒪 N : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup N] [Module 𝒪⟦X⟧ N]
    (hN : TauCeti.Iwasawa.IsPseudoNull 𝒪⟦X⟧ N) {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∃ t : ℕ, (PowerSeries.C (ϖ ^ t) : 𝒪⟦X⟧) ∈ Module.annihilator 𝒪⟦X⟧ N := by
  have _ := hN.finite
  have hdim : ringKrullDim 𝒪⟦X⟧ = (1 : ℕ) + 1 := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := 𝒪))
  have hrad : maximalIdeal 𝒪⟦X⟧ ≤ (Module.annihilator 𝒪⟦X⟧ N).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    have _ := hP_prime
    have hht : 1 < P.height :=
      (TauCeti.Iwasawa.isPseudoNull_iff_annihilator.mp hN) ⟨P, hP_prime⟩ hP_le
    rw [(Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hht]
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨t, ?_⟩
  rw [map_pow]
  exact ht (Ideal.pow_mem_pow
    (Iwasawa.mem_maximalIdeal_of_constantCoeff_mem
      (by rw [constantCoeff_C]; exact (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)) t)

/-- **$\mathcal{O}$-torsion-freeness implies pseudo-null-freeness and $\mu = 0$**: any finitely
generated torsion `𝒪⟦X⟧`-module `M` over a complete DVR `𝒪` that is `𝒪`-torsion-free has no
nonzero pseudo-null submodule (`IsPseudoNullFree`) and satisfies `muInvariant 𝒪 M = 0`. -/
theorem klingenMu_isPseudoNullFree_and_mu_zero_of_isTorsionFree_base {𝒪 M : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] [Module.IsTorsionFree 𝒪 M] (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant 𝒪 M = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hfree : TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M :=
    TauCeti.Iwasawa.isPseudoNullFree_iff.mpr fun N hN ↦ by
      obtain ⟨t, ht⟩ := annihilator_C_pow_of_isPseudoNull hN hϖ
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hx0 : (ϖ ^ t) • x = 0 := by
        have hm := Module.mem_annihilator.mp ht ⟨x, hx⟩
        have hval := congrArg Subtype.val hm
        change PowerSeries.C (ϖ ^ t) • x = 0 at hval
        rwa [← PowerSeries.algebraMap_eq, algebraMap_smul] at hval
      exact ((Module.isTorsionFree_iff_smul_eq_zero (R := 𝒪) (M := M)).mp inferInstance
        (ϖ ^ t) x hx0).resolve_left (pow_ne_zero t hϖ.ne_zero)
  refine ⟨hfree, ?_⟩
  obtain ⟨r, a, b, m, F, k, hm, hFk, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hE_tors : Module.IsTorsion 𝒪⟦X⟧ (TauCeti.Iwasawa.Elementary 𝒪 ϖ r m F k) := by
    intro y
    obtain ⟨c₁, hc₁⟩ := hf.isPseudoNull_coker.isTorsion (x := Submodule.Quotient.mk y)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc₁
    obtain ⟨x, hx⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := @hM x
    refine ⟨c₂ * c₁, ?_⟩
    rw [mul_smul, Submonoid.smul_def c₁, ← hx, Submonoid.smul_def, ← map_smul,
      ← Submonoid.smul_def, hc₂, map_zero]
  obtain ⟨ψ, hψ⟩ := hf.exists_reverse hE_tors
  rw [hf.muInvariant_eq_sum hϖ fun j ↦ (hFk j).1.monic]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exfalso
  let V := 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}
  let emb : V →ₗ[𝒪⟦X⟧] TauCeti.Iwasawa.Elementary 𝒪 ϖ r m F k :=
    LinearMap.inr 𝒪⟦X⟧ _ _ ∘ₗ LinearMap.inl 𝒪⟦X⟧ _ _ ∘ₗ
      LinearMap.single 𝒪⟦X⟧ (fun j : Fin a ↦ 𝒪⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m j)}) i
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h1 := congrArg Prod.fst (congrArg Prod.snd hxy)
    have h2 := congrFun h1 i
    simpa [emb] using h2
  have hcomp_zero : ∀ v : V, ψ (emb v) = 0 := fun v ↦ by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
    have hkill : PowerSeries.C (ϖ ^ m i) • Ideal.Quotient.mk
        (Ideal.span {PowerSeries.C (ϖ ^ m i)}) g = 0 := by
      change Ideal.Quotient.mk _ (PowerSeries.C (ϖ ^ m i) * g) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩)
    have h0 : (ϖ ^ m i) • ψ (emb (Ideal.Quotient.mk _ g)) = 0 := by
      rw [← algebraMap_smul 𝒪⟦X⟧ (ϖ ^ m i), PowerSeries.algebraMap_eq, ← map_smul,
        ← map_smul, hkill, map_zero, map_zero]
    exact ((Module.isTorsionFree_iff_smul_eq_zero (R := 𝒪) (M := M)).mp inferInstance
      (ϖ ^ m i) _ h0).resolve_left (pow_ne_zero (m i) hϖ.ne_zero)
  let embKer : V →ₗ[𝒪⟦X⟧] LinearMap.ker ψ :=
    LinearMap.codRestrict (LinearMap.ker ψ) emb (fun v ↦ LinearMap.mem_ker.mpr (hcomp_zero v))
  have hembKer_inj : Function.Injective embKer := fun x y hxy ↦
    hemb_inj (congrArg Subtype.val hxy)
  have hV_pn : TauCeti.Iwasawa.IsPseudoNull 𝒪⟦X⟧ V :=
    hψ.isPseudoNull_ker.of_injective embKer hembKer_inj
  have hV_mu0 : TauCeti.Iwasawa.muInvariant 𝒪 V = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_def]
    have hsub_t : TauCeti.Iwasawa.IsPseudoNull 𝒪⟦X⟧ (Submodule.torsion 𝒪⟦X⟧ V) :=
      hV_pn.of_injective _ (Submodule.torsion 𝒪⟦X⟧ V).injective_subtype
    rw [hsub_t.charDivisor_eq_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hV_mu : TauCeti.Iwasawa.muInvariant 𝒪 V = m i :=
    TauCeti.Iwasawa.muInvariant_quotient_span_C_pow hϖ (m i)
  exact hm i (hV_mu.symm.trans hV_mu0)

/-- **Unconditional strict finiteness and Euler-characteristic specialization bound**:
for any finitely generated torsion `𝒪⟦X⟧`-module `M` over a complete DVR `𝒪` with finite residue
field and uniformizer `π`, any principal unit `u : principalUnits 𝒪`, and any
`f ∈ charIdeal 𝒪⟦X⟧ M` with `f(u - 1) ≠ 0`, both the specialized quotient `M / (X - (u - 1)) M`
and its `(X - (u - 1))`-torsion are strictly finite (`Finite` and `Module.length 𝒪 < ⊤`), with
`length_𝒪(M / (X - (u - 1)) M) ≤ length_𝒪(M[X - (u - 1)]) + emultiplicity π (f(u - 1))`. -/
theorem klingenMu_specialization_finite_and_euler_bound {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Finite (ResidueField 𝒪)]
    {π : 𝒪} (hπ : Irreducible π) [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M]
    [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    (u : principalUnits 𝒪) {f : 𝒪⟦X⟧} (hf_mem : f ∈ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M)
    (hf_eval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f ≠ 0) :
    let α : 𝒪 := ((u : 𝒪ˣ) : 𝒪) - 1
    Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) < ⊤ ∧
      Finite (Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ≤
        Module.length 𝒪 (Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) +
          emultiplicity π (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f) := by
  intro α
  have : UniqueFactorizationMonoid 𝒪⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := 𝒪⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨g, hg⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := 𝒪⟦X⟧) (M := M)).principal
  rw [Ideal.submodule_span_eq] at hg
  have hdvd : g ∣ f := Ideal.mem_span_singleton.mp (hg ▸ hf_mem)
  obtain ⟨q, hq⟩ := hdvd
  have hgeval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) g ≠ 0 := fun h0 ↦ hf_eval <| by
    rw [hq, map_mul, h0, zero_mul]
  have hinv_neg : (u⁻¹ : principalUnits 𝒪) ^ (-1 : ℤ) = u := by
    rw [zpow_neg_one, inv_inv]
  have hinv_one : (u⁻¹ : principalUnits 𝒪) ^ (1 : ℤ) = u⁻¹ := zpow_one u⁻¹
  have hgeval' :
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal ((u⁻¹ : principalUnits 𝒪) ^ (-1 : ℤ))) g ≠
        0 := by
    rwa [evalAtMaximalIdeal_congr (congrArg (fun v : principalUnits 𝒪 ↦ ((v : 𝒪ˣ) : 𝒪) - 1)
      hinv_neg) _ (coe_sub_one_mem_maximalIdeal u) g]
  have htfae := tfae_coates_lichtenbaum_finiteness (u := u⁻¹) (k := (1 : ℤ)) hM hg
  have hfin_q_tw :
      Finite (QuotSMulTop (twistSeries ((((u⁻¹ : principalUnits 𝒪) ^ (1 : ℤ) :
        principalUnits 𝒪) : 𝒪ˣ) : 𝒪)) M) :=
    (htfae.out 1 6).mp hgeval'
  have hfin_t_tw :
      Finite (Submodule.torsionBy 𝒪⟦X⟧ M (twistSeries ((((u⁻¹ : principalUnits 𝒪) ^ (1 : ℤ) :
        principalUnits 𝒪) : 𝒪ˣ) : 𝒪))) :=
    (htfae.out 1 5).mp hgeval'
  have hlen_lt_tw :
      Module.length 𝒪 (QuotSMulTop (twistSeries ((((u⁻¹ : principalUnits 𝒪) ^ (1 : ℤ) :
        principalUnits 𝒪) : 𝒪ˣ) : 𝒪)) M) ≠ ⊤ :=
    (htfae.out 1 4).mp hgeval'
  have heuler := twisted_eulerChar_length_enat (u := u⁻¹) (k := (1 : ℤ)) hM hg hgeval'
  rw [hinv_one] at hfin_q_tw hfin_t_tw hlen_lt_tw heuler
  have heval_congr :
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal ((u⁻¹ : principalUnits 𝒪) ^ (-1 : ℤ))) g =
        evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) g :=
    evalAtMaximalIdeal_congr (congrArg (fun v : principalUnits 𝒪 ↦ ((v : 𝒪ˣ) : 𝒪) - 1) hinv_neg)
      _ (coe_sub_one_mem_maximalIdeal u) g
  rw [heval_congr] at heuler
  let eQ := klingenMuQuotSMulTopXSubCEquivTwist (M := M) u
  let eT := klingenMuTorsionByXSubCEquivTwist (M := M) u
  have hval_le : IsDiscreteValuationRing.addVal 𝒪
        (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) g) ≤
      emultiplicity π (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f) := by
    rw [klingenMu_emultiplicity_eq_addVal hπ, IsDiscreteValuationRing.addVal_le_iff_dvd]
    exact ⟨evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) q, by rw [hq, map_mul]⟩
  refine ⟨Finite.of_equiv _ eQ.symm.toEquiv, ?_, Finite.of_equiv _ eT.symm.toEquiv, ?_⟩
  · rw [eQ.length_eq]
    exact lt_top_iff_ne_top.mpr hlen_lt_tw
  · rw [eQ.length_eq, eT.length_eq, heuler]
    exact add_le_add le_rfl hval_le

/-- **Sharp specialization length bound under trivial `(X - (u - 1))`-torsion**:
when `M` is finitely generated torsion over `𝒪⟦X⟧`, `f ∈ charIdeal 𝒪⟦X⟧ M` with `f(u - 1) ≠ 0`,
and `Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M (X - C (u - 1)))`, the quotient
`M / (X - (u - 1)) M` is strictly finite (`Finite` and `Module.length 𝒪 < ⊤`) with exact upper
bound `Module.length 𝒪 (M / (X - (u - 1)) M) ≤ emultiplicity π (f(u - 1))`. -/
theorem klingenMu_specialization_length_le_emultiplicity_of_subsingleton_torsion {𝒪 M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    [Finite (ResidueField 𝒪)] {π : 𝒪} (hπ : Irreducible π) [AddCommGroup M] [Module 𝒪 M]
    [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) (u : principalUnits 𝒪)
    [Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M
      (PowerSeries.X - PowerSeries.C (((u : 𝒪ˣ) : 𝒪) - 1)))]
    {f : 𝒪⟦X⟧} (hf_mem : f ∈ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M)
    (hf_eval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f ≠ 0) :
    let α : 𝒪 := ((u : 𝒪ˣ) : 𝒪) - 1
    Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ≤
        emultiplicity π (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f) := by
  intro α
  obtain ⟨hfin, hlt, _, hle⟩ :=
    klingenMu_specialization_finite_and_euler_bound hπ hM u hf_mem hf_eval
  have hlen0 : Module.length 𝒪 (Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) =
      0 :=
    Module.length_eq_zero_iff.mpr inferInstance
  rw [hlen0, zero_add] at hle
  exact ⟨hfin, hlt, hle⟩

/-- **Sharp specialization length bound for pseudo-null-free torsion modules**:
if `M` is finitely generated, torsion, and pseudo-null-free over `𝒪⟦X⟧` and
`f ∈ charIdeal 𝒪⟦X⟧ M` with `f(u - 1) ≠ 0`, then `M[X - (u - 1)] = 0`, `M / (X - (u - 1)) M` is
strictly finite (`Finite` and `Module.length 𝒪 < ⊤`), and
`Module.length 𝒪 (M / (X - (u - 1)) M) ≤ emultiplicity π (f(u - 1))`. -/
theorem klingenMu_specialization_length_le_emultiplicity_of_isPseudoNullFree {𝒪 M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    [Finite (ResidueField 𝒪)] {π : 𝒪} (hπ : Irreducible π) [AddCommGroup M] [Module 𝒪 M]
    [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    (u : principalUnits 𝒪) {f : 𝒪⟦X⟧} (hf_mem : f ∈ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M)
    (hf_eval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f ≠ 0) :
    let α : 𝒪 := ((u : 𝒪ˣ) : 𝒪) - 1
    Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) ∧
      Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ≤
        emultiplicity π (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f) := by
  intro α
  have : UniqueFactorizationMonoid 𝒪⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := 𝒪⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨g, hg⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := 𝒪⟦X⟧) (M := M)).principal
  rw [Ideal.submodule_span_eq] at hg
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hg ▸ hf_mem)
  have hgeval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) g ≠ 0 := fun h0 ↦ hf_eval <| by
    rw [hq, map_mul, h0, zero_mul]
  have hinv_neg : (u⁻¹ : principalUnits 𝒪) ^ (-1 : ℤ) = u := by
    rw [zpow_neg_one, inv_inv]
  have hinv_one : (u⁻¹ : principalUnits 𝒪) ^ (1 : ℤ) = u⁻¹ := zpow_one u⁻¹
  have hgeval' :
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal ((u⁻¹ : principalUnits 𝒪) ^ (-1 : ℤ))) g ≠
        0 := by
    rwa [evalAtMaximalIdeal_congr (congrArg (fun v : principalUnits 𝒪 ↦ ((v : 𝒪ˣ) : 𝒪) - 1)
      hinv_neg) _ (coe_sub_one_mem_maximalIdeal u) g]
  have hpn_tw := isPseudoNull_torsionBy_twist (u := u⁻¹) (k := (1 : ℤ)) hM hg hgeval'
  rw [hinv_one] at hpn_tw
  have hsub_tw :
      Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M
        (twistSeries (((u⁻¹ : principalUnits 𝒪) : 𝒪ˣ) : 𝒪))) :=
    TauCeti.Iwasawa.subsingleton_of_isPseudoNull_of_isPseudoNullFree hpn_tw
  have hsub : Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C α)) :=
    (klingenMuTorsionByXSubCEquivTwist (M := M) u).toEquiv.subsingleton
  obtain ⟨hfin, hlt, hle⟩ :=
    klingenMu_specialization_length_le_emultiplicity_of_subsingleton_torsion hπ hM u hf_mem hf_eval
  exact ⟨hsub, hfin, hlt, hle⟩

/-- **Sharp $\mu = 0$ specialization length bound for $\mathcal{O}$-torsion-free Iwasawa modules**:
if `M` is finitely generated torsion over `𝒪⟦X⟧` and `𝒪`-torsion-free, then automatically
`muInvariant 𝒪 M = 0`, `M` is pseudo-null-free, and for any `f ∈ charIdeal 𝒪⟦X⟧ M` with
`f(u - 1) ≠ 0`, `M / (X - (u - 1)) M` is strictly finite with
`Module.length 𝒪 (M / (X - (u - 1)) M) ≤ emultiplicity π (f(u - 1))`. -/
theorem klingenMu_specialization_length_le_emultiplicity_of_isTorsionFree_base {𝒪 M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    [Finite (ResidueField 𝒪)] {π : 𝒪} (hπ : Irreducible π) [AddCommGroup M] [Module 𝒪 M]
    [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] [Module.IsTorsionFree 𝒪 M]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) (u : principalUnits 𝒪) {f : 𝒪⟦X⟧}
    (hf_mem : f ∈ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M)
    (hf_eval : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f ≠ 0) :
    let α : 𝒪 := ((u : 𝒪ˣ) : 𝒪) - 1
    TauCeti.Iwasawa.muInvariant 𝒪 M = 0 ∧
      Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ≤
        emultiplicity π (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f) := by
  intro α
  obtain ⟨hfree, hmu⟩ := klingenMu_isPseudoNullFree_and_mu_zero_of_isTorsionFree_base hM
  obtain ⟨_, hfin, hlt, hle⟩ :=
    klingenMu_specialization_length_le_emultiplicity_of_isPseudoNullFree hπ hM u hf_mem hf_eval
  exact ⟨hmu, hfin, hlt, hle⟩

/-- **Specialization length bound at an arbitrary maximal-ideal point `α ∈ maximalIdeal 𝒪`**:
convenient wrapper for `X - C α` with `hα : α ∈ maximalIdeal 𝒪` and trivial `(X - C α)`-torsion.
-/
theorem klingenMu_specialization_at_maximalIdeal {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Finite (ResidueField 𝒪)]
    {π : 𝒪} (hπ : Irreducible π) [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M]
    [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M)
    {α : 𝒪} (hα : α ∈ maximalIdeal 𝒪)
    [Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M (PowerSeries.X - PowerSeries.C α))]
    {f : 𝒪⟦X⟧} (hf_mem : f ∈ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M)
    (hf_eval : evalAtMaximalIdeal hα f ≠ 0) :
    Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) ≤
        emultiplicity π (evalAtMaximalIdeal hα f) := by
  let u : principalUnits 𝒪 := klingenMuPrincipalUnitOfMemMaximalIdeal hα
  have hu : ((u : 𝒪ˣ) : 𝒪) - 1 = α := klingenMu_principalUnitOfMemMaximalIdeal_sub_one hα
  have hsub : Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ M
      (PowerSeries.X - PowerSeries.C (((u : 𝒪ˣ) : 𝒪) - 1))) := by
    rwa [hu]
  have hev : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f ≠ 0 := by
    rwa [evalAtMaximalIdeal_congr hu _ hα f]
  obtain ⟨hfin, hlt, hle⟩ :=
    klingenMu_specialization_length_le_emultiplicity_of_subsingleton_torsion hπ hM u hf_mem hev
  rw [evalAtMaximalIdeal_congr hu _ hα f] at hle
  rw [hu] at hfin hlt hle
  exact ⟨hfin, hlt, hle⟩

end SpecializationBounds

/-! ### 5. Ground Realizations (`ℓ = 11, m = 2`) and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Local primality witness `Fact (Nat.Prime 11)` for ground realizations and sharpness. -/
local instance klingenMu_instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

private lemma padicEleven_irreducible : Irreducible (11 : ℤ_[11]) := by
  simpa only [Nat.cast_ofNat] using (PadicInt.irreducible_p (p := 11))

private lemma padicEleven_isUnit_nat {n : ℕ} (hcop : Nat.Coprime n 11) :
    IsUnit (n : ℤ_[11]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hcop.symm

private lemma padicEleven_emultiplicity_mul_unit {a : ℤ_[11]} (ha : IsUnit a) :
    emultiplicity (11 : ℤ_[11]) ((11 : ℤ_[11]) * a) = 1 := by
  rw [klingenMu_emultiplicity_eq_addVal padicEleven_irreducible,
    IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_uniformizer padicEleven_irreducible,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr ha, add_zero]

/-- **Ground realization at `ℓ = 11, m = 2` (`μ = 0` linear and quadratic distinguished series)**:
verifies twist invariance under `u = (1 + 11)^{2m+2} = (1 + 11)^6`, simultaneous Sinnott
sum-of-`λ` rigidity on the 2-component family `(f₁, f₂)`, and strict finiteness with exact
`emultiplicity` specialization bound `≤ 1` on both `ℤ_[11]⟦X⟧ / (X - 11)` (`λ = 1`) and the
Eisenstein quadratic `ℤ_[11]⟦X⟧ / (X² + 11 X + 11)` (`λ = 2`). -/
theorem klingenMu_ground_ell11_m2_linear_and_quadratic :
    let u : principalUnits ℤ_[11] := (padicOneAddP 11) ^ (2 * 2 + 2 : ℤ)
    let α : ℤ_[11] := ((u : ℤ_[11]ˣ) : ℤ_[11]) - 1
    let P₁ : ℤ_[11][X] := Polynomial.X - Polynomial.C (11 : ℤ_[11])
    let P₂ : ℤ_[11][X] :=
      Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X + Polynomial.C (11 : ℤ_[11])
    let f₁ : ℤ_[11]⟦X⟧ := (P₁ : ℤ_[11]⟦X⟧)
    let f₂ : ℤ_[11]⟦X⟧ := (P₂ : ℤ_[11]⟦X⟧)
    let M₁ := ℤ_[11]⟦X⟧ ⧸ Ideal.span {f₁}
    let M₂ := ℤ_[11]⟦X⟧ ⧸ Ideal.span {f₂}
    (f₁.muInvariant = 0 ∧ f₁.lambdaInvariant = 1) ∧
      (f₂.muInvariant = 0 ∧ f₂.lambdaInvariant = 2) ∧
      ((twistRingEquiv u.2 f₁).muInvariant = 0 ∧ (twistRingEquiv u.2 f₁).lambdaInvariant = 1) ∧
      ((twistRingEquiv u.2 f₂).muInvariant = 0 ∧ (twistRingEquiv u.2 f₂).lambdaInvariant = 2) ∧
      (Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) ∧
        Module.length ℤ_[11] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) < ⊤ ∧
        emultiplicity (11 : ℤ_[11]) (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₁) = 1 ∧
        Module.length ℤ_[11] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) ≤
          emultiplicity (11 : ℤ_[11])
            (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₁)) ∧
      (Finite (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) ∧
        Module.length ℤ_[11] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) < ⊤ ∧
        emultiplicity (11 : ℤ_[11]) (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₂) = 1 ∧
        Module.length ℤ_[11] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) ≤
          emultiplicity (11 : ℤ_[11])
            (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₂)) := by
  intro u α P₁ P₂ f₁ f₂ M₁ M₂
  have h11_mem : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have hP₁_mon : P₁.Monic := Polynomial.monic_X_sub_C (11 : ℤ_[11])
  have hP₁_deg : P₁.natDegree = 1 := Polynomial.natDegree_X_sub_C (11 : ℤ_[11])
  have hP₁_dist : P₁.IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, hP₁_mon⟩
    rw [hP₁_deg] at hk
    obtain rfl : k = 0 := by omega
    simp only [P₁, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_sub]
    exact (maximalIdeal ℤ_[11]).neg_mem h11_mem
  have hP₂_eis : P₂.IsEisensteinAt (maximalIdeal ℤ_[11]) :=
    TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible
      h11_mem PadicInt.irreducible_p le_rfl
  have hP₂_deg : P₂.natDegree = 2 := Polynomial.natDegree_X_pow_add_C_mul_X_add_C _ _ le_rfl
  have hP₂_mon : P₂.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP₂_deg]
    simp [P₂]
  have hP₂_dist : P₂.IsDistinguishedAt (maximalIdeal ℤ_[11]) :=
    ⟨hP₂_eis.isWeaklyEisensteinAt, hP₂_mon⟩
  have hWF₁ : f₁.IsWeierstrassFactorization P₁ 1 := ⟨hP₁_dist, isUnit_one, (mul_one _).symm⟩
  have hWF₂ : f₂.IsWeierstrassFactorization P₂ 1 := ⟨hP₂_dist, isUnit_one, (mul_one _).symm⟩
  have hμ₁ : f₁.muInvariant = 0 := hWF₁.muInvariant_eq_zero
  have hlam₁ : f₁.lambdaInvariant = 1 := hWF₁.natDegree_eq_lambdaInvariant.symm.trans hP₁_deg
  have hμ₂ : f₂.muInvariant = 0 := hWF₂.muInvariant_eq_zero
  have hlam₂ : f₂.lambdaInvariant = 2 := hWF₂.natDegree_eq_lambdaInvariant.symm.trans hP₂_deg
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ by
    rw [h0, PowerSeries.muInvariant_zero] at hμ₁
    exact WithTop.top_ne_zero hμ₁
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ by
    rw [h0, PowerSeries.muInvariant_zero] at hμ₂
    exact WithTop.top_ne_zero hμ₂
  have hα_val : α = ((2985983 : ℕ) : ℤ_[11]) := by
    have hu_val : ((u : ℤ_[11]ˣ) : ℤ_[11]) = (1 + (11 : ℤ_[11])) ^ (6 : ℕ) := by
      change ((((padicOneAddP 11 : ℤ_[11]ˣ) ^ (6 : ℤ) : ℤ_[11]ˣ) : ℤ_[11])) = _
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, coe_padicOneAddP, Nat.cast_ofNat]
    change ((u : ℤ_[11]ˣ) : ℤ_[11]) - 1 = _
    rw [hu_val]
    norm_num
  have hev₁_eq : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₁ =
      (11 : ℤ_[11]) * ((271452 : ℕ) : ℤ_[11]) := by
    rw [evalAtMaximalIdeal_coe, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    change α - (11 : ℤ_[11]) = _
    rw [hα_val]
    norm_num
  have hem₁ : emultiplicity (11 : ℤ_[11])
      (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₁) = 1 := by
    rw [hev₁_eq]
    exact padicEleven_emultiplicity_mul_unit (padicEleven_isUnit_nat (by decide))
  have hev₁_ne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₁ ≠ 0 := by
    intro h0
    rw [h0, klingenMu_emultiplicity_eq_addVal padicEleven_irreducible,
      IsDiscreteValuationRing.addVal_zero] at hem₁
    exact WithTop.top_ne_one hem₁
  have hev₂_eq : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₂ =
      (11 : ℤ_[11]) * ((810557029283 : ℕ) : ℤ_[11]) := by
    rw [evalAtMaximalIdeal_coe, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change α ^ 2 + (11 : ℤ_[11]) * α + (11 : ℤ_[11]) = _
    rw [hα_val]
    norm_num
  have hem₂ : emultiplicity (11 : ℤ_[11])
      (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₂) = 1 := by
    rw [hev₂_eq]
    exact padicEleven_emultiplicity_mul_unit (padicEleven_isUnit_nat (by decide))
  have hev₂_ne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal u) f₂ ≠ 0 := by
    intro h0
    rw [h0, klingenMu_emultiplicity_eq_addVal padicEleven_irreducible,
      IsDiscreteValuationRing.addVal_zero] at hem₂
    exact WithTop.top_ne_one hem₂
  have : UniqueFactorizationMonoid ℤ_[11]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[11]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hM₁_tors : Module.IsTorsion ℤ_[11]⟦X⟧ M₁ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f₁)
      (mem_nonZeroDivisors_of_ne_zero hf₁_ne)
  have hM₂_tors : Module.IsTorsion ℤ_[11]⟦X⟧ M₂ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f₂)
      (mem_nonZeroDivisors_of_ne_zero hf₂_ne)
  have hchar₁ : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M₁ = Ideal.span {f₁} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf₁_ne
  have hchar₂ : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M₂ = Ideal.span {f₂} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf₂_ne
  have hP₁_irr : Irreducible P₁ := by
    refine ⟨fun hu ↦ by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun p q hpq ↦ ?_⟩
    have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpq; exact hP₁_mon.ne_zero hpq
    have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpq; exact hP₁_mon.ne_zero hpq
    have hdeg : p.natDegree + q.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hP₁_deg]
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hpq, hP₁_mon.leadingCoeff]
    rcases (by omega : p.natDegree = 0 ∨ q.natDegree = 0) with hp | hq
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
      exact (isUnit_iff_exists_inv.mpr
        ⟨q.leadingCoeff, by simpa only [Polynomial.leadingCoeff, hp] using hlc⟩).map Polynomial.C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq]
      exact (isUnit_iff_exists_inv'.mpr
        ⟨p.leadingCoeff, by simpa only [Polynomial.leadingCoeff, hq] using hlc⟩).map Polynomial.C
  have hP₂_irr : Irreducible P₂ := hP₂_eis.irreducible (maximalIdeal.isMaximal _).isPrime
    hP₂_mon.isPrimitive (by rw [hP₂_deg]; norm_num)
  have hf₁_prime : Prime f₁ := hP₁_dist.prime_coe_iff.mpr hP₁_irr.prime
  have hf₂_prime : Prime f₂ := hP₂_dist.prime_coe_iff.mpr hP₂_irr.prime
  have : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[11]⟦X⟧ M₁ := by
    have h := TauCeti.Iwasawa.isPseudoNullFree_quotient_span_prime_pow hf₁_prime 1
    rwa [pow_one] at h
  have : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[11]⟦X⟧ M₂ := by
    have h := TauCeti.Iwasawa.isPseudoNullFree_quotient_span_prime_pow hf₂_prime 1
    rwa [pow_one] at h
  obtain ⟨_, hfin₁, hlt₁, hle₁⟩ :=
    klingenMu_specialization_length_le_emultiplicity_of_isPseudoNullFree
      PadicInt.irreducible_p hM₁_tors u (hchar₁.symm ▸ Ideal.mem_span_singleton_self f₁) hev₁_ne
  obtain ⟨_, hfin₂, hlt₂, hle₂⟩ :=
    klingenMu_specialization_length_le_emultiplicity_of_isPseudoNullFree
      PadicInt.irreducible_p hM₂_tors u (hchar₂.symm ▸ Ideal.mem_span_singleton_self f₂) hev₂_ne
  exact ⟨⟨hμ₁, hlam₁⟩, ⟨hμ₂, hlam₂⟩,
    ⟨(klingenMu_powerSeries_muInvariant_twistRingEquiv u.2 f₁).trans hμ₁,
     (klingenMu_powerSeries_lambdaInvariant_twistRingEquiv u.2 f₁).trans hlam₁⟩,
    ⟨(klingenMu_powerSeries_muInvariant_twistRingEquiv u.2 f₂).trans hμ₂,
     (klingenMu_powerSeries_lambdaInvariant_twistRingEquiv u.2 f₂).trans hlam₂⟩,
    ⟨hfin₁, hlt₁, hem₁, hle₁⟩, ⟨hfin₂, hlt₂, hem₂, hle₂⟩⟩

/-- **Sharpness counterexample 1 ($\mu \ge 1$ breaks $\lambda$-only comparison and causes
exponential $\pi$-torsion growth)**: over `ℤ_[11]⟦X⟧`, `g = X` divides `f = C 11 * X` with
`λ(f) = λ(g) = 1`, yet `¬ Associated g f` and `(g) ≠ (f)` because `μ(f) = 1 > 0`; meanwhile
`ℤ_[11]⟦X⟧ / (C 11)` has `μ = 1, λ = 0` and exponential `ω_n`-coinvariant growth
`v_{11}(|M / ω_n M|) = 11 ^ n`. -/
theorem klingenMu_sharpness_mu_pos_breaks_lambda_rigidity :
    let g : ℤ_[11]⟦X⟧ := PowerSeries.X
    let f : ℤ_[11]⟦X⟧ := PowerSeries.C (11 : ℤ_[11]) * PowerSeries.X
    let M := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11])}
    g ∣ f ∧ f ≠ 0 ∧ f.muInvariant = 1 ∧ g.muInvariant = 0 ∧
      f.lambdaInvariant = g.lambdaInvariant ∧
      ¬ Associated g f ∧ Ideal.span {g} ≠ Ideal.span {f} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[11] M = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] M = 0 ∧
      ∀ n : ℕ, padicValNat 11 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M)) =
        11 ^ n := by
  intro g f M
  have h11_ne : (11 : ℤ_[11]) ≠ 0 := PadicInt.irreducible_p.ne_zero
  have hdvd : g ∣ f := ⟨PowerSeries.C (11 : ℤ_[11]), mul_comm _ _⟩
  have hf_ne : f ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr h11_ne)
      PowerSeries.X_ne_zero
  have hX_dist : (Polynomial.X : ℤ_[11][X]).IsDistinguishedAt (maximalIdeal ℤ_[11]) :=
    ⟨⟨fun {k} hk ↦ by
        rw [Polynomial.natDegree_X] at hk
        obtain rfl : k = 0 := by omega
        simp⟩,
      Polynomial.monic_X⟩
  have hWFX : g.IsWeierstrassFactorization Polynomial.X 1 :=
    ⟨hX_dist, isUnit_one, by simp [g]⟩
  have hμg : g.muInvariant = 0 := hWFX.muInvariant_eq_zero
  have hμf : f.muInvariant = 1 := by
    rw [PowerSeries.muInvariant_C_mul,
      IsDiscreteValuationRing.addVal_uniformizer padicEleven_irreducible, hμg, add_zero]
  have hlam : f.lambdaInvariant = g.lambdaInvariant :=
    PowerSeries.lambdaInvariant_C_mul h11_ne g
  have hnot_assoc : ¬ Associated g f := fun hassoc ↦ by
    have hμeq : g.muInvariant = f.muInvariant := by
      obtain ⟨w, hw⟩ := hassoc
      rw [← hw, PowerSeries.muInvariant_mul, PowerSeries.muInvariant_eq_zero_of_isUnit w.isUnit,
        add_zero]
    rw [hμg, hμf] at hμeq
    exact zero_ne_one hμeq
  have hnot_span : Ideal.span {g} ≠ Ideal.span {f} :=
    mt Ideal.span_singleton_eq_span_singleton.mp hnot_assoc
  have hμM : TauCeti.Iwasawa.muInvariant ℤ_[11] M = 1 := by
    have h := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow padicEleven_irreducible 1
    rwa [pow_one] at h
  have hlamM : TauCeti.Iwasawa.lambdaInvariant ℤ_[11] M = 0 := by
    have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_C_pow padicEleven_irreducible 1
    rwa [pow_one] at h
  have hgrowth : ∀ n : ℕ,
      padicValNat 11 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 11 ℤ_[11] n) M)) = 11 ^ n := by
    obtain ⟨_, _, _, _, hgrow⟩ := Iwasawa.padicInt_vertical_growth_witness 11
    exact fun n ↦ by simpa only [Nat.cast_ofNat] using (hgrow n).2.2
  exact ⟨hdvd, hf_ne, hμf, hμg, hlam, hnot_assoc, hnot_span, hμM, hlamM, hgrowth⟩

/-- **Sharpness counterexample 2 (pseudo-null obstruction)**: for the finite pseudo-null module
`M_pn = ℤ_[11]⟦X⟧ / (C 11, X)`, one has `μ(M_pn) = 0`, `1 ∈ charIdeal ℤ_[11]⟦X⟧ M_pn`, and
`emultiplicity 11 1 = 0`, yet `Module.length ℤ_[11] (QuotSMulTop X M_pn) = 1 > 0`, demonstrating
that the trivial-torsion / pseudo-null-free condition is sharp. -/
theorem klingenMu_sharpness_pseudoNull_exceeds_emultiplicity :
    let M_pn := ℤ_[11]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X}
    TauCeti.Iwasawa.muInvariant ℤ_[11] M_pn = 0 ∧
      (1 : ℤ_[11]⟦X⟧) ∈ TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M_pn ∧
      emultiplicity (11 : ℤ_[11]) (1 : ℤ_[11]) = 0 ∧
      Module.length ℤ_[11] (QuotSMulTop (PowerSeries.X : ℤ_[11]⟦X⟧) M_pn) = 1 := by
  intro M_pn
  have hpn : TauCeti.Iwasawa.IsPseudoNull ℤ_[11]⟦X⟧ M_pn :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem
        (h𝔮 (Ideal.subset_span (by simp))) (h𝔮 (Ideal.subset_span (by simp)))
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[11] M_pn = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_def]
    have hsub : TauCeti.Iwasawa.IsPseudoNull ℤ_[11]⟦X⟧ (Submodule.torsion ℤ_[11]⟦X⟧ M_pn) :=
      hpn.of_injective _ (Submodule.torsion ℤ_[11]⟦X⟧ M_pn).injective_subtype
    rw [hsub.charDivisor_eq_zero, Finsupp.coe_zero, Pi.zero_apply]
  have h1_mem : (1 : ℤ_[11]⟦X⟧) ∈ TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M_pn := by
    rw [hpn.charIdeal_eq_top]
    exact Submodule.mem_top
  have hem : emultiplicity (11 : ℤ_[11]) (1 : ℤ_[11]) = 0 := by
    rw [klingenMu_emultiplicity_eq_addVal padicEleven_irreducible,
      IsDiscreteValuationRing.addVal_one]
  have hX_kill : (PowerSeries.X : ℤ_[11]⟦X⟧) • (⊤ : Submodule ℤ_[11]⟦X⟧ M_pn) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (PowerSeries.X * g) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right g _ (Ideal.subset_span (by simp)))
  let cc : ℤ_[11]⟦X⟧ →ₗ[ℤ_[11]] ℤ_[11] :=
    { toFun := PowerSeries.constantCoeff (R := ℤ_[11])
      map_add' := map_add _
      map_smul' := by simp }
  have hcc : ∀ g : ℤ_[11]⟦X⟧, cc g = PowerSeries.constantCoeff g := fun _ ↦ rfl
  let ev : ℤ_[11]⟦X⟧ →ₗ[ℤ_[11]] (ℤ_[11] ⧸ maximalIdeal ℤ_[11]) :=
    (maximalIdeal ℤ_[11]).mkQ ∘ₗ cc
  have hker_ev : LinearMap.ker ev =
      (Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X}).restrictScalars ℤ_[11] := by
    ext g
    simp only [ev, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, hcc,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, Nat.cast_ofNat]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hg ↦ ?_⟩
    · have hsub : g - PowerSeries.C (11 : ℤ_[11]) * PowerSeries.C c ∈
          Ideal.span {(PowerSeries.X : ℤ_[11]⟦X⟧)} := by
        rw [← PowerSeries.ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul,
          constantCoeff_C, constantCoeff_C, hc, sub_self]
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hsub
      have hdecomp : g = PowerSeries.C (11 : ℤ_[11]) * PowerSeries.C c + PowerSeries.X * k := by
        linear_combination hk
      rw [hdecomp]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · have hle : Ideal.span {PowerSeries.C (11 : ℤ_[11]), PowerSeries.X} ≤
          Ideal.comap (PowerSeries.constantCoeff (R := ℤ_[11])) (Ideal.span {(11 : ℤ_[11])}) := by
        rw [Ideal.span_le]
        rintro y (rfl | rfl)
        · rw [SetLike.mem_coe, Ideal.mem_comap, PowerSeries.constantCoeff_C]
          exact Ideal.mem_span_singleton_self (11 : ℤ_[11])
        · rw [SetLike.mem_coe, Ideal.mem_comap, PowerSeries.constantCoeff_X]
          exact Ideal.zero_mem _
      exact Ideal.mem_span_singleton.mp (hle hg)
  have hev_surj : Function.Surjective ev := fun z ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨PowerSeries.C a, ?_⟩
    change (maximalIdeal ℤ_[11]).mkQ (PowerSeries.constantCoeff (PowerSeries.C a)) = _
    rw [PowerSeries.constantCoeff_C]
    rfl
  let eM : M_pn ≃ₗ[ℤ_[11]] (ℤ_[11] ⧸ maximalIdeal ℤ_[11]) :=
    (Submodule.Quotient.restrictScalarsEquiv ℤ_[11] _).symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker_ev.symm).trans
        (LinearMap.quotKerEquivOfSurjective ev hev_surj)
  have hlen : Module.length ℤ_[11] (QuotSMulTop (PowerSeries.X : ℤ_[11]⟦X⟧) M_pn) = 1 := by
    let eQ : QuotSMulTop (PowerSeries.X : ℤ_[11]⟦X⟧) M_pn ≃ₗ[ℤ_[11]] M_pn :=
      (Submodule.quotEquivOfEqBot _ hX_kill).restrictScalars ℤ_[11]
    rw [eQ.length_eq, eM.length_eq]
    open PaperLib.NumberTheory.Automorphic.SymplecticGsp4 in
    exact DvrFittingTransfer.dvr_length_quot_maximalIdeal ℤ_[11]
  exact ⟨hμ, h1_mem, hem, hlen⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
