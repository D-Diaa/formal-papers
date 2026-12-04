module

public import PaperLib.Algebra.KTheory.AdamsProjector.ChernBridge
public import PaperLib.Algebra.KTheory.AdamsProjector.LagrangeIdempotents
public import PaperLib.Algebra.KTheory.AdamsProjector.PadicWeightSplitting
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.NumberTheory.Padics.Factorial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Cyclotomic Twist Periodicity and Mod-$\ell^m$ Adams Weight Projectors

Following C. Soulé (*Invent. Math.* **55** (1979), 251–295; *Canad. J. Math.* **37** (1985),
488–550; *J. Reine Angew. Math.* **517** (1999), 199–209, and **564** (2003), 235–236) and
C. Kratzer (*Comment. Math. Helv.* **55** (1980), 233–254), this module develops under standard
Lean axioms (`0` megatheorems) the Euler-totient periodicity of mod-$\ell^m$ Tate twists, continuous
Galois $H^1$ and $H^2$ weight-shift isomorphisms over $S$-ramified number-field Galois groups,
canonical level-$1$ prime-to-$\ell$ weight reduction, and the modular Adams projector and factorial
valuation bridges:

1. **Euler-totient exponent $(\ell - 1)\ell^{m-1}$ on `(ZMod (ℓ ^ m))ˣ` and periodicity**:
   proves that every unit in `(ZMod (ℓ ^ m))ˣ` ($m \ge 1$) has multiplicative order dividing
   `totientPeriod ℓ m = (ℓ - 1) * ℓ ^ (m - 1)`, so reducing any continuous $\ell$-adic character
   $\chi : G \toₜ* \mathbb{Z}_\ell^\times$ (such as `unramifiedOutsideCyclotomicChar ℓ F S hSℓ`)
   modulo $\ell^m$ is periodic in the twist exponent with period $(\ell - 1)\ell^{m-1}$, and proves
   level-$1$ sharpness whenever $(\ell - 1) \nmid (j - i)$.
2. **Equivariant `ModPowTateTwist` and continuous $H^1$ / $H^2$ twist-shift isomorphisms**:
   constructs `modTwistEquiv`, `firstTwistShiftEquiv`, `secondTwistShiftEquiv`, and the global
   $S_\ell$-ramified Galois isomorphism `souleShiftEquiv` on
   `ContCohomology.H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))` between weight $i$ and
   $i + k(\ell - 1)\ell^{m-1}$ ($\ell \ne 2$, $m \ge 1$), preserving finiteness and `Nat.card`.
3. **Upward large-weight shifting and canonical prime-to-$\ell$ weight reduction**:
   proves that every mod-$\ell^m$ twist ($\ell \ne 2$, $m \ge 1$) shifts above any prescribed bound,
   and constructs the canonical level-$1$ representative `reducedWeight ℓ i ∈ [2, ℓ]` ($\ell \ne 2$)
   inducing an $H^2(G, (\mathbb{Z}/\ell)(i))$ isomorphism while guaranteeing that
   `(reducedWeight ℓ i - 1)!` is a unit in both `ℤ_[ℓ]` and `ZMod (ℓ ^ r)` for all $r \ge 0$.
4. **Modular Adams weight projectors and Legendre factorial $\ell$-valuation bounds**:
   bridges `AdamsProjector` (`FactorialLocalization`, `LagrangeIdempotents`, `PadicWeightSplitting`)
   to `ZMod (ℓ ^ m)` in both the large-prime factorial regime ($N < \ell$) and the general
   primitive-root window regime (windows of width $\le \ell - 1$), together with Legendre's exact
   recurrence and strict linear bound $(\ell - 1) v_\ell(n!) < n$ ($n \ge 1$).

Paired 1-to-1
(`\label{sec:scs-tpc-main}`).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.KTheory.AdamsProjector.FactorialLocalization (PolynomialAdamsModule weightSubmodule
  factorialAdamsSplittingEquiv)
open PaperLib.KTheory.AdamsProjector.ChernBridge (exact_factorialWeightSubmodule_of_exact
  polyToModuleAction)
open PaperLib.KTheory.AdamsProjector.LagrangeIdempotents (PairwiseUnitNodes nodalPoly
  moduleEquivPiEigenspace)
open PaperLib.KTheory.AdamsProjector.PadicWeightSplitting (IsPrimitiveRootMultiplier
  IsModIncongruentWindow isUnit_factorial_padicInt_of_lt isUnit_pow_sub_pow_of_pairwise_not_modEq
  pairwise_not_modEq_Ico_window exists_lt_primitiveRoot_multiplier)
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.SouleChernStability.TwistPeriodicityChern

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG

universe u

/-! ### 1. Euler-Totient Period $(\ell - 1)\ell^{m-1}$ on `(ZMod (ℓ ^ m))ˣ` and Sharpness -/

section EulerTotientPeriod

/-- Euler-totient period `(ℓ - 1) * ℓ ^ (m - 1)` governing `(ZMod (ℓ ^ m))ˣ` for prime `ℓ` and
level `1 ≤ m` (`\label{def:scs-tpc-totient-period}`). -/
@[expose]
def totientPeriod (ℓ m : ℕ) : ℕ := (ℓ - 1) * ℓ ^ (m - 1)

/-- At level `m = 1`, `totientPeriod ℓ 1 = ℓ - 1` (`\label{def:scs-tpc-totient-period}`). -/
@[scoped simp]
theorem totientPeriod_one (ℓ : ℕ) : totientPeriod ℓ 1 = ℓ - 1 := by
  simp [totientPeriod]

/-- Identification `(ℓ ^ m).totient = totientPeriod ℓ m` for prime `ℓ` and `1 ≤ m`
(`\label{thm:scs-tpc-cyclotomic-period}`). -/
theorem totient_prime_pow_eq_period {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 1 ≤ m) :
    (ℓ ^ m).totient = totientPeriod ℓ m := by
  rw [Nat.totient_prime_pow hℓ (by omega : 0 < m), totientPeriod, mul_comm]

/-- Positivity `0 < totientPeriod ℓ m` for `2 ≤ ℓ` and `1 ≤ m`
(`\label{def:scs-tpc-totient-period}`). -/
theorem totientPeriod_pos {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (_hm : 1 ≤ m) :
    0 < totientPeriod ℓ m :=
  Nat.mul_pos (by omega) (pow_pos (by omega) (m - 1))

/-- For any prime `ℓ ≠ 2` and `1 ≤ m`, `2 ≤ totientPeriod ℓ m` and `totientPeriod ℓ m` is even
(`\label{def:scs-tpc-totient-period}`). -/
theorem two_le_and_even_totientPeriod {ℓ m : ℕ} (hℓp : ℓ.Prime) (hℓ : ℓ ≠ 2) (_hm : 1 ≤ m) :
    2 ≤ totientPeriod ℓ m ∧ Even (totientPeriod ℓ m) := by
  have hℓ3 : 3 ≤ ℓ := by
    have h2 := hℓp.two_le
    omega
  have hodd : Odd ℓ := hℓp.odd_of_ne_two hℓ
  obtain ⟨r, hr⟩ := hodd
  have heven : Even (ℓ - 1) := ⟨r, by omega⟩
  refine ⟨?_, heven.mul_right (ℓ ^ (m - 1))⟩
  have h1 : 1 ≤ ℓ ^ (m - 1) := Nat.one_le_pow (m - 1) ℓ (by omega)
  calc
    2 = 2 * 1 := by ring
    _ ≤ (ℓ - 1) * ℓ ^ (m - 1) := Nat.mul_le_mul (by omega) h1

/-- Every unit `u : (ZMod (ℓ ^ m))ˣ` (`ℓ` prime, `1 ≤ m`) satisfies `u ^ totientPeriod ℓ m = 1`
(`\label{thm:scs-tpc-cyclotomic-period}`). -/
theorem zmod_unit_pow_totientPeriod {ℓ m : ℕ} [hℓ : Fact ℓ.Prime] (hm : 1 ≤ m)
    (u : (ZMod (ℓ ^ m))ˣ) :
    u ^ totientPeriod ℓ m = 1 := by
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  have hcard : Fintype.card (ZMod (ℓ ^ m))ˣ = totientPeriod ℓ m :=
    (ZMod.card_units_eq_totient (ℓ ^ m)).trans (totient_prime_pow_eq_period hℓ.out hm)
  rw [← hcard]
  exact pow_card_eq_one

/-- Integer-exponent periodicity on `(ZMod (ℓ ^ m))ˣ`: if `totientPeriod ℓ m` divides `j - i` in
`ℤ` (`1 ≤ m`), then `u ^ i = u ^ j` for all `u : (ZMod (ℓ ^ m))ˣ`
(`\label{thm:scs-tpc-cyclotomic-period}`). -/
theorem zmod_unit_zpow_eq_of_period_dvd {ℓ m : ℕ} [Fact ℓ.Prime] (hm : 1 ≤ m) {i j : ℤ}
    (hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) (u : (ZMod (ℓ ^ m))ˣ) :
    u ^ i = u ^ j := by
  obtain ⟨q, hq⟩ := hdvd
  have hj : j = i + ((totientPeriod ℓ m : ℕ) : ℤ) * q := by omega
  rw [hj, zpow_add, zpow_mul, zpow_natCast, zmod_unit_pow_totientPeriod hm u, one_zpow, mul_one]

/-- Mod-`ℓ^m` periodicity of any continuous `ℓ`-adic character `χ : G →ₜ* ℤ_[ℓ]ˣ` (`1 ≤ m`):
when `((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)`, `(PadicInt.unitsToZModPow m).comp (charPow χ i)`
and `(PadicInt.unitsToZModPow m).comp (charPow χ j)` are equal
(`\label{thm:scs-tpc-cyclotomic-period}`). -/
theorem unitsToZModPow_comp_charPow_eq {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) {m : ℕ} (hm : 1 ≤ m) {i j : ℤ}
    (hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) :
    (PadicInt.unitsToZModPow m).comp (charPow χ i) =
      (PadicInt.unitsToZModPow m).comp (charPow χ j) := by
  ext1 g
  change PadicInt.unitsToZModPow m (charPow χ i g) = PadicInt.unitsToZModPow m (charPow χ j g)
  rw [charPow_apply, charPow_apply, map_zpow, map_zpow]
  exact zmod_unit_zpow_eq_of_period_dvd hm hdvd (PadicInt.unitsToZModPow m (χ g))

/-- Explicit `(ℓ - 1) * ℓ ^ (m - 1)` periodicity of `unramifiedOutsideCyclotomicChar ℓ F S hSℓ`
modulo `ℓ^m` (`1 ≤ m`) (`\label{thm:scs-tpc-cyclotomic-period}`). -/
theorem unramifiedCyclotomic_modPow_periodic (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) {m : ℕ} (hm : 1 ≤ m) (i k : ℤ) :
    (PadicInt.unitsToZModPow m).comp
        (charPow (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i) =
      (PadicInt.unitsToZModPow m).comp
        (charPow (unramifiedOutsideCyclotomicChar ℓ F S hSℓ)
          (i + k * ((totientPeriod ℓ m : ℕ) : ℤ))) :=
  unitsToZModPow_comp_charPow_eq (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) hm
    ⟨k, by ring⟩

/-- **Level-$1$ Periodicity Sharpness** (`\label{prop:scs-tpc-period-sharpness}`): for any prime
`ℓ` and integers `i, j` such that `((totientPeriod ℓ 1 : ℕ) : ℤ)` does not divide `j - i`, there
exists a unit `u : (ZMod ℓ)ˣ` with `u ^ i ≠ u ^ j`. -/
theorem exists_unit_zpow_ne_of_not_dvd_period {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {i j : ℤ}
    (hndvd : ¬ (((totientPeriod ℓ 1 : ℕ) : ℤ) ∣ (j - i))) :
    ∃ u : (ZMod ℓ)ˣ, u ^ i ≠ u ^ j := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units ℓ] at hu
  refine ⟨u, fun heq ↦ hndvd ?_⟩
  have hsub1 : u ^ (j - i) = 1 := by
    rw [zpow_sub, ← heq, mul_inv_cancel]
  have hdvd_ord : (orderOf u : ℤ) ∣ (j - i) := orderOf_dvd_iff_zpow_eq_one.mpr hsub1
  rwa [hu, ← totientPeriod_one ℓ] at hdvd_ord

end EulerTotientPeriod

/-! ### 2. Equivariant `ModPowTateTwist` and Continuous $H^1$ / $H^2$ Twist-Shift Isomorphisms -/

section CohomologyTwistShift

/-- Canonical `G`-equivariant additive isomorphism `ModPowTateTwist χ i m ≃+ ModPowTateTwist χ j m`
whenever `((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)` (`1 ≤ m`)
(`\label{def:scs-tpc-mod-twist-equiv}`). -/
@[expose]
def modTwistEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) {i j : ℤ} {m : ℕ} (_hm : 1 ≤ m)
    (_hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) :
    ModPowTateTwist χ i m ≃+ ModPowTateTwist χ j m where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Underlying residue preservation of `modTwistEquiv` (`\label{def:scs-tpc-mod-twist-equiv}`). -/
@[scoped simp]
theorem val_modTwistEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) {i j : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) (x : ModPowTateTwist χ i m) :
    (modTwistEquiv χ hm hdvd x).val = x.val := rfl

/-- `G`-equivariance of `modTwistEquiv` (`\label{def:scs-tpc-mod-twist-equiv}`). -/
theorem modTwistEquiv_smul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) {i j : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) (g : G) (x : ModPowTateTwist χ i m) :
    modTwistEquiv χ hm hdvd (g • x) = g • modTwistEquiv χ hm hdvd x := by
  apply ModPowTateTwist.ext
  rw [val_modTwistEquiv, ModPowTateTwist.smul_def, ModPowTateTwist.smul_def,
    ModPowTateTwist.val_padicSMul, ModPowTateTwist.val_padicSMul, val_modTwistEquiv,
    ← PadicInt.coe_unitsToZModPow_apply, ← PadicInt.coe_unitsToZModPow_apply]
  have heq := DFunLike.congr_fun (unitsToZModPow_comp_charPow_eq χ hm hdvd) g
  exact congrArg (fun u : (ZMod (ℓ ^ m))ˣ ↦ (u : ZMod (ℓ ^ m)) * x.val) heq

/-- Compatibility of `modTwistEquiv` with tower reductions `modPowReduce` (`1 ≤ m₁ ≤ m₂`)
(`\label{def:scs-tpc-mod-twist-equiv}`). -/
theorem modPowReduce_modTwistEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) {i j : ℤ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    (h₁₂ : m₁ ≤ m₂) (hdvd₂ : ((totientPeriod ℓ m₂ : ℕ) : ℤ) ∣ (j - i))
    (x : ModPowTateTwist χ i m₂) :
    modPowReduce χ j h₁₂ (modTwistEquiv χ (hm₁.trans h₁₂) hdvd₂ x) =
      modTwistEquiv χ hm₁
        (dvd_trans
          (Int.natCast_dvd_natCast.mpr
            (mul_dvd_mul_left (ℓ - 1) (pow_dvd_pow ℓ (Nat.sub_le_sub_right h₁₂ 1))))
          hdvd₂)
        (modPowReduce χ i h₁₂ x) :=
  ModPowTateTwist.ext rfl

/-- Continuous `H1` isomorphism induced by `modTwistEquiv` whenever `(ℓ - 1) * ℓ^(m - 1)` divides
`j - i` (`1 ≤ m`) (`\label{thm:scs-tpc-h2-shift}`). -/
def firstTwistShiftEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) {i j : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) :
    H1 G (ModPowTateTwist χ i m) ≃+ H1 G (ModPowTateTwist χ j m) :=
  explicitCoeff1Equiv G (ModPowTateTwist χ i m) (modTwistEquiv χ hm hdvd)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (modTwistEquiv_smul χ hm hdvd)

/-- Continuous `H2` isomorphism induced by `modTwistEquiv` whenever `(ℓ - 1) * ℓ^(m - 1)` divides
`j - i` (`1 ≤ m`) (`\label{thm:scs-tpc-h2-shift}`). -/
def secondTwistShiftEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) {i j : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdvd : ((totientPeriod ℓ m : ℕ) : ℤ) ∣ (j - i)) :
    H2 G (ModPowTateTwist χ i m) ≃+ H2 G (ModPowTateTwist χ j m) :=
  explicitCoeff2Equiv G (ModPowTateTwist χ i m) (modTwistEquiv χ hm hdvd)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (modTwistEquiv_smul χ hm hdvd)

/-- **Soulé Global Cyclotomic `H2` Twist-Shift Isomorphism** (`\label{thm:scs-tpc-h2-shift}`):
for every odd prime `ℓ ≠ 2`, number field `F`, level `1 ≤ m`, weight `i : ℤ`, and shift multiple
`k : ℤ`, continuous degree-$2$ Galois cohomology of
`unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ)` is canonically isomorphic at weights `i` and
`i + k * ((ℓ - 1) * ℓ ^ (m - 1))`. -/
def souleShiftEquiv (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : ℓ ≠ 2)
    (F : Type u) [Field F] [NumberField F] {m : ℕ} (hm : 1 ≤ m) (i k : ℤ) :
    H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
        i m) ≃+
    H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
        (i + k * (((ℓ - 1) * ℓ ^ (m - 1) : ℕ) : ℤ)) m) :=
  secondTwistShiftEquiv
    (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) hm
    ⟨k, by dsimp only [totientPeriod]; ring⟩

/-- Finiteness equivalence, `Nat.card` preservation, and zero-preservation across `souleShiftEquiv`
and general $S$-ramified Galois groups (`\label{thm:scs-tpc-h2-shift}`). -/
theorem souleShiftEquiv_card_and_finite (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (F : Type u) [Field F] [NumberField F] {m : ℕ} (hm : 1 ≤ m) (i k : ℤ) :
    (Finite (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
        (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
          i m)) ↔
      Finite (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
        (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
          (i + k * (((ℓ - 1) * ℓ ^ (m - 1) : ℕ) : ℤ)) m))) ∧
      Nat.card (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
        (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
          i m)) =
      Nat.card (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
        (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
          (i + k * (((ℓ - 1) * ℓ ^ (m - 1) : ℕ) : ℤ)) m)) ∧
      souleShiftEquiv ℓ hℓ F hm i k 0 = 0 :=
  ⟨(souleShiftEquiv ℓ hℓ F hm i k).toEquiv.finite_iff,
    Nat.card_congr (souleShiftEquiv ℓ hℓ F hm i k).toEquiv,
    (souleShiftEquiv ℓ hℓ F hm i k).map_zero⟩

end CohomologyTwistShift

/-! ### 3. Upward Weight Shifting and Canonical Prime-to-$\ell$ Level-$1$ Reduction -/

section CanonicalWeightReduction

/-- **Upward Large-Weight Shift Existence** (`\label{thm:scs-tpc-reduced-weight}`): for every odd
prime `ℓ ≠ 2`, level `1 ≤ m`, weight `i : ℤ`, and threshold `B : ℕ`, there exist `k, i' : ℕ` with
`B ≤ i'`, `(i' : ℤ) = i + (k : ℤ) * ((totientPeriod ℓ m : ℕ) : ℤ)`, and an additive isomorphism
`H2 G (ModPowTateTwist χ i m) ≃+ H2 G (ModPowTateTwist χ (i' : ℤ) m)`. -/
theorem exists_shifted_weight_above {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) {m : ℕ} (hm : 1 ≤ m) (i : ℤ) (B : ℕ) :
    ∃ k i' : ℕ, B ≤ i' ∧ (i' : ℤ) = i + (k : ℤ) * ((totientPeriod ℓ m : ℕ) : ℤ) ∧
      Nonempty (H2 G (ModPowTateTwist χ i m) ≃+ H2 G (ModPowTateTwist χ (i' : ℤ) m)) := by
  have hP2 : 2 ≤ totientPeriod ℓ m := (two_le_and_even_totientPeriod hℓp.out hℓ hm).1
  let k : ℕ := B + i.natAbs
  have hB_le : (B : ℤ) ≤ i + (k : ℤ) * ((totientPeriod ℓ m : ℕ) : ℤ) := by
    have hk1 : (k : ℤ) * 1 ≤ (k : ℤ) * ((totientPeriod ℓ m : ℕ) : ℤ) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg k)
    have habs : -((i.natAbs : ℕ) : ℤ) ≤ i := by
      cases i with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
        omega
      | negSucc n =>
        simp only [Int.natAbs_negSucc]
        omega
    have hk_eq : (k : ℤ) = (B : ℤ) + ((i.natAbs : ℕ) : ℤ) := Nat.cast_add B i.natAbs
    omega
  let z : ℤ := i + (k : ℤ) * ((totientPeriod ℓ m : ℕ) : ℤ)
  have hz_nonneg : 0 ≤ z := le_trans (Nat.cast_nonneg B) hB_le
  refine ⟨k, z.toNat, ?_, ?_, ?_⟩
  · exact (Int.le_toNat hz_nonneg).mpr hB_le
  · exact Int.toNat_of_nonneg hz_nonneg
  · refine ⟨secondTwistShiftEquiv χ hm ⟨k, ?_⟩⟩
    rw [Int.toNat_of_nonneg hz_nonneg]
    dsimp only [z]
    ring

/-- Canonical level-$1$ prime-reduced weight representative `((i - 2) mod (ℓ - 1)) + 2 ∈ [2, ℓ]`
for odd prime `ℓ ≠ 2` (`\label{def:scs-tpc-reduced-weight}`). -/
@[expose]
def reducedWeight (ℓ : ℕ) (i : ℤ) : ℕ :=
  ((i - 2) % ((ℓ - 1 : ℕ) : ℤ)).toNat + 2

/-- Interval bounds `2 ≤ reducedWeight ℓ i ≤ ℓ` and exact `(ℓ - 1)`-congruence for any odd prime
`ℓ ≠ 2` (`\label{thm:scs-tpc-reduced-weight}`). -/
theorem reducedWeight_bounds_and_dvd {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (i : ℤ) :
    2 ≤ reducedWeight ℓ i ∧ reducedWeight ℓ i ≤ ℓ ∧
      ((totientPeriod ℓ 1 : ℕ) : ℤ) ∣ ((reducedWeight ℓ i : ℤ) - i) := by
  have hℓ3 : 3 ≤ ℓ := by
    have h2 := hℓp.out.two_le
    omega
  let d : ℤ := ((ℓ - 1 : ℕ) : ℤ)
  have hd_eq : d = (ℓ : ℤ) - 1 := Nat.cast_sub (by omega)
  have hd_pos : 0 < d := by omega
  have hmod_nonneg : 0 ≤ (i - 2) % d := Int.emod_nonneg (i - 2) (ne_of_gt hd_pos)
  have hmod_lt : (i - 2) % d < d := Int.emod_lt_of_pos (i - 2) hd_pos
  have hcast : ((reducedWeight ℓ i : ℕ) : ℤ) = (i - 2) % d + 2 := by
    dsimp only [reducedWeight]
    push_cast
    rw [Int.toNat_of_nonneg hmod_nonneg]
  refine ⟨Nat.le_add_left 2 _, ?_, ?_⟩
  · have hle_z : ((reducedWeight ℓ i : ℕ) : ℤ) ≤ (ℓ : ℤ) := by omega
    exact_mod_cast hle_z
  · rw [totientPeriod_one]
    refine ⟨-((i - 2) / d), ?_⟩
    rw [hcast, Int.emod_def]
    dsimp only [d]
    ring

/-- **Level-$1$ Prime-to-$\ell$ Factorial Invertibility and $H^2$ Reduction**
(`\label{thm:scs-tpc-reduced-weight}`): for every odd prime `ℓ ≠ 2`, weight `i : ℤ`, and level
`r : ℕ`, `(reducedWeight ℓ i - 1)!` is a unit in both `ℤ_[ℓ]` and `ZMod (ℓ ^ r)`, and
`H2 G (ModPowTateTwist χ i 1)` is isomorphic to `H2 G (ModPowTateTwist χ (reducedWeight ℓ i) 1)`. -/
theorem isUnit_factorial_reducedWeight_and_equiv {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (r : ℕ) :
    IsUnit (((reducedWeight ℓ i - 1).factorial : ℤ_[ℓ])) ∧
      IsUnit (((reducedWeight ℓ i - 1).factorial : ZMod (ℓ ^ r))) ∧
      Nat.card (H2 G (ModPowTateTwist χ i 1)) =
        Nat.card (H2 G (ModPowTateTwist χ (reducedWeight ℓ i : ℤ) 1)) := by
  obtain ⟨h2, hle, hdvd⟩ := reducedWeight_bounds_and_dvd hℓ i
  have hlt : reducedWeight ℓ i - 1 < ℓ := by omega
  have hu_padic : IsUnit (((reducedWeight ℓ i - 1).factorial : ℤ_[ℓ])) :=
    isUnit_factorial_padicInt_of_lt hlt
  have hu_mod : IsUnit (((reducedWeight ℓ i - 1).factorial : ZMod (ℓ ^ r))) := by
    simpa only [map_natCast] using hu_padic.map (PadicInt.toZModPow r)
  exact ⟨hu_padic, hu_mod,
    Nat.card_congr (secondTwistShiftEquiv χ (le_refl 1) hdvd).toEquiv⟩

end CanonicalWeightReduction

/-! ### 4. Mod-$\ell^m$ Adams Projectors and Legendre Factorial $\ell$-Valuation Bounds -/

section ModularAdamsAndFactorialBounds

/-- In `ZMod (ℓ ^ m)` (`ℓ` prime, arbitrary `m : ℕ`), `(N.factorial : ZMod (ℓ ^ m))` is a unit
whenever `N < ℓ` (`\label{thm:scs-tpc-adams-bridge}`). -/
theorem isUnit_factorial_zmodPow_of_lt {ℓ N : ℕ} [Fact ℓ.Prime] (hN : N < ℓ) (m : ℕ) :
    IsUnit ((N.factorial : ZMod (ℓ ^ m))) := by
  simpa only [map_natCast] using (isUnit_factorial_padicInt_of_lt (ℓ := ℓ) hN).map
    (PadicInt.toZModPow m)

/-- **Regime I Mod-$\ell^m$ Kratzer–Soulé Factorial Adams Splitting** (`N < ℓ`)
(`\label{thm:scs-tpc-adams-bridge}`): every degree-`≤ N` `PolynomialAdamsModule` over
`ZMod (ℓ ^ m)` splits into its simultaneous Adams weight eigenspaces whenever `N < ℓ`. -/
def modFactorialSplitting {ℓ m N : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (hN : N < ℓ) (A : PolynomialAdamsModule (ZMod (ℓ ^ m)) N M) :
    M ≃ₗ[ZMod (ℓ ^ m)] ∀ j : Fin (N + 1), weightSubmodule A.psi j.val :=
  factorialAdamsSplittingEquiv (isUnit_factorial_zmodPow_of_lt hN m) A

/-- Exactness preservation on Adams weight eigenspaces over `ZMod (ℓ ^ m)` whenever `N < ℓ`
(`\label{thm:scs-tpc-adams-bridge}`). -/
theorem exact_modFactorial_weight {ℓ m N : ℕ} [Fact ℓ.Prime]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module (ZMod (ℓ ^ m)) M₁]
    [AddCommGroup M₂] [Module (ZMod (ℓ ^ m)) M₂] [AddCommGroup M₃] [Module (ZMod (ℓ ^ m)) M₃]
    (hN : N < ℓ) {A₁ : PolynomialAdamsModule (ZMod (ℓ ^ m)) N M₁}
    {A₂ : PolynomialAdamsModule (ZMod (ℓ ^ m)) N M₂}
    {A₃ : PolynomialAdamsModule (ZMod (ℓ ^ m)) N M₃}
    (f : PaperLib.KTheory.AdamsProjector.GradedAlgebraCompat.AdamsLinearHom
      (PaperLib.KTheory.AdamsProjector.ChernBridge.polyToModuleAction A₁)
      (PaperLib.KTheory.AdamsProjector.ChernBridge.polyToModuleAction A₂))
    (g : PaperLib.KTheory.AdamsProjector.GradedAlgebraCompat.AdamsLinearHom
      (PaperLib.KTheory.AdamsProjector.ChernBridge.polyToModuleAction A₂)
      (PaperLib.KTheory.AdamsProjector.ChernBridge.polyToModuleAction A₃))
    (hexact : Function.Exact f.toLinearMap g.toLinearMap) (j : Fin (N + 1)) :
    Function.Exact (f.restrictWeight j.val) (g.restrictWeight j.val) :=
  exact_factorialWeightSubmodule_of_exact (isUnit_factorial_zmodPow_of_lt hN m) f g hexact j

/-- Modular Adams power-node family `j ↦ (k₀ ^ j : ZMod (ℓ ^ m))`
(`\label{def:scs-tpc-mod-power-node}`). -/
@[expose]
def modPowerNode (ℓ m k₀ j : ℕ) : ZMod (ℓ ^ m) :=
  (k₀ : ZMod (ℓ ^ m)) ^ j

/-- **Regime II Mod-$\ell^m$ Primitive-Root Pairwise-Unit Nodes**
(`\label{thm:scs-tpc-adams-bridge}`): for any primitive-root multiplier `k₀` mod `ℓ` and any weight
window `W : Finset ℕ` pairwise incongruent mod `ℓ - 1` (in particular `Finset.Ico a (a + w)` with
`w ≤ ℓ - 1`), `modPowerNode ℓ m k₀` satisfies `PairwiseUnitNodes` in `ZMod (ℓ ^ m)` for all `m`. -/
theorem pairwiseUnitNodes_modPowerNode {ℓ k₀ : ℕ} [Fact ℓ.Prime]
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W)
    (m : ℕ) :
    PairwiseUnitNodes W (modPowerNode ℓ m k₀) := by
  have hpadic : PairwiseUnitNodes W (fun j : ℕ ↦ ((k₀ : ℤ_[ℓ]) ^ j)) :=
    PaperLib.KTheory.AdamsProjector.LagrangeIdempotents.pairwiseUnitNodes_iff.mpr fun i hi j hj
      hij ↦ isUnit_pow_sub_pow_of_pairwise_not_modEq hk₀ hW hj hi hij.symm
  have hcomp : (PadicInt.toZModPow m ∘ fun j : ℕ ↦ ((k₀ : ℤ_[ℓ]) ^ j)) = modPowerNode ℓ m k₀ :=
    funext fun j ↦ by simp [modPowerNode]
  exact hcomp ▸ hpadic.map (PadicInt.toZModPow m)

/-- **Regime II Mod-$\ell^m$ Window Eigenspace Splitting** (`\label{thm:scs-tpc-adams-bridge}`):
any `ZMod (ℓ ^ m)`-linear operator `T` annihilated by `nodalPoly W (modPowerNode ℓ m k₀)` on a
mod-`(ℓ - 1)`-incongruent window `W` splits `M` into its eigenspaces. -/
def modWindowSplitting {ℓ m k₀ : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod (ℓ ^ m)) M] (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {T : M →ₗ[ZMod (ℓ ^ m)] M}
    (hT : aeval T (nodalPoly W (modPowerNode ℓ m k₀)) = 0) :
    M ≃ₗ[ZMod (ℓ ^ m)] ∀ j : W, LinearMap.ker (T - modPowerNode ℓ m k₀ j.1 • LinearMap.id) :=
  moduleEquivPiEigenspace (pairwiseUnitNodes_modPowerNode hk₀ hW m) hT

/-- **Legendre's Exact Factorial $\ell$-Valuation Recurrence**
(`\label{thm:scs-tpc-legendre-bound}`): for every prime `ℓ` and `n : ℕ`,
`padicValNat ℓ n.factorial = n / ℓ + padicValNat ℓ (n / ℓ).factorial`. -/
theorem padicValNat_factorial_eq_div_add {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) :
    padicValNat ℓ n.factorial = n / ℓ + padicValNat ℓ (n / ℓ).factorial := by
  have h := TauCeti.padicValNat_factorial_eq_add_sum ℓ n 1
  rw [Finset.sum_range_one, zero_add, pow_one] at h
  omega

/-- **Strict Linear Legendre Bound on Factorial $\ell$-Valuation**
(`\label{thm:scs-tpc-legendre-bound}`): for every prime `ℓ` and every `1 ≤ n`,
`(ℓ - 1) * padicValNat ℓ n.factorial < n` and `padicValNat ℓ n.factorial < n`. -/
theorem mul_padicValNat_factorial_lt {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (ℓ - 1) * padicValNat ℓ n.factorial < n ∧ padicValNat ℓ n.factorial < n := by
  have hmain : ∀ m : ℕ, 1 ≤ m → (ℓ - 1) * padicValNat ℓ m.factorial < m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1
      rw [padicValNat_factorial_eq_div_add m]
      by_cases hq : m / ℓ = 0
      · have hv1 : padicValNat ℓ 1 = 0 :=
          (Nat.pow_eq_one.mp (mul_eq_one.mp (Nat.divMaxPow_mul_pow_padicValNat ℓ 1)).2).resolve_left
            hℓ.out.ne_one
        rw [hq, zero_add, Nat.factorial_zero, hv1, mul_zero]
        omega
      · have hq1 : 1 ≤ m / ℓ := Nat.pos_of_ne_zero hq
        have hq_lt : m / ℓ < m := Nat.div_lt_self (by omega) hℓ.out.one_lt
        have hih := ih (m / ℓ) hq_lt hq1
        have hmul_le : ℓ * (m / ℓ) ≤ m := Nat.mul_div_le m ℓ
        have h2 : 2 ≤ ℓ := hℓ.out.two_le
        calc
          (ℓ - 1) * (m / ℓ + padicValNat ℓ (m / ℓ).factorial)
            = (ℓ - 1) * (m / ℓ) + (ℓ - 1) * padicValNat ℓ (m / ℓ).factorial := by ring
          _ < (ℓ - 1) * (m / ℓ) + (m / ℓ) := Nat.add_lt_add_left hih _
          _ = ℓ * (m / ℓ) := by
              have : (ℓ - 1) + 1 = ℓ := by omega
              calc
                (ℓ - 1) * (m / ℓ) + m / ℓ = ((ℓ - 1) + 1) * (m / ℓ) := by ring
                _ = ℓ * (m / ℓ) := by rw [this]
          _ ≤ m := hmul_le
  have h1 := hmain n hn
  refine ⟨h1, ?_⟩
  have h2 : 1 ≤ ℓ - 1 := by
    have := hℓ.out.two_le
    omega
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h2) h1

end ModularAdamsAndFactorialBounds

/-! ### 5. Concrete $\ell = 3$ and $\ell = 5$ Producers -/

section ConcreteProducers

/-- Primality instance for `3` (`\label{prop:scs-tpc-producers}`). -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Primality instance for `5` (`\label{prop:scs-tpc-producers}`). -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Trivial polynomial Adams module of degree `0` over `ZMod 9`
(`\label{prop:scs-tpc-producers}`). -/
def modNineTrivialAdams : PolynomialAdamsModule (ZMod (3 ^ 2)) 0 (ZMod (3 ^ 2)) where
  psi _ := LinearMap.id
  psi_one := rfl
  psi_mul _ _ := rfl
  poly_sum x := ⟨fun _ ↦ x, fun {_} _ ↦ by simp⟩

/-- Joint concrete producer verification at `ℓ = 3` and `ℓ = 5` exercising `totientPeriod`,
`reducedWeight`, `modTwistEquiv`, `firstTwistShiftEquiv`, `secondTwistShiftEquiv`,
`souleShiftEquiv`, `modFactorialSplitting`, `modPowerNode`, and `modWindowSplitting`
(`\label{prop:scs-tpc-producers}`). -/
theorem concrete_periodicity_and_adams_producers :
    totientPeriod 3 2 = 6 ∧
      reducedWeight 5 10 = 2 ∧
      (modTwistEquiv (1 : PUnit →ₜ* ℤ_[3]ˣ) (i := 2) (j := 8) (by decide : 1 ≤ 2) ⟨1, by decide⟩
          (⟨1⟩ : ModPowTateTwist (1 : PUnit →ₜ* ℤ_[3]ˣ) 2 2)).val = 1 ∧
      firstTwistShiftEquiv (1 : PUnit →ₜ* ℤ_[3]ˣ) (by decide : 1 ≤ 2)
          (⟨1, by decide⟩ : ((totientPeriod 3 2 : ℕ) : ℤ) ∣ (8 - 2)) 0 = 0 ∧
      secondTwistShiftEquiv (1 : PUnit →ₜ* ℤ_[3]ˣ) (by decide : 1 ≤ 2)
          (⟨1, by decide⟩ : ((totientPeriod 3 2 : ℕ) : ℤ) ∣ (8 - 2)) 0 = 0 ∧
      souleShiftEquiv 3 (by decide : 3 ≠ 2) ℚ (le_refl 1) 2 1 0 = 0 ∧
      ((modFactorialSplitting (by decide : 0 < 3) modNineTrivialAdams (1 : ZMod (3 ^ 2))) 0).1 =
        1 ∧
      (let k₀ : ℕ := Classical.choose (exists_lt_primitiveRoot_multiplier (by decide : 2 < 5))
        let hk₀ : IsPrimitiveRootMultiplier 5 k₀ :=
          (Classical.choose_spec (exists_lt_primitiveRoot_multiplier (by decide : 2 < 5))).2
        let hW := pairwise_not_modEq_Ico_window 5 2 2 (by decide)
        let T : ZMod (5 ^ 1) →ₗ[ZMod (5 ^ 1)] ZMod (5 ^ 1) :=
          modPowerNode 5 1 k₀ 2 • LinearMap.id
        have hT : aeval T (nodalPoly (Finset.Ico 2 (2 + 2)) (modPowerNode 5 1 k₀)) = 0 :=
          LinearMap.ext fun x ↦ by
            have hx : T x = modPowerNode 5 1 k₀ 2 • x := rfl
            rw [PaperLib.KTheory.AdamsProjector.LagrangeIdempotents.aeval_apply_of_apply_eq_smul
                T hx,
              PaperLib.KTheory.AdamsProjector.LagrangeIdempotents.eval_nodalPoly_at_node
                (by decide : 2 ∈ Finset.Ico 2 (2 + 2)),
              zero_smul, LinearMap.zero_apply]
        ((modWindowSplitting hk₀ hW hT (1 : ZMod (5 ^ 1)))
          ⟨2, by decide⟩).1 = 1) := by
  refine ⟨by decide, by decide, rfl, map_zero _, map_zero _, map_zero _, ?_, ?_⟩
  · rw [modFactorialSplitting,
      PaperLib.KTheory.AdamsProjector.FactorialLocalization.coe_factorialAdamsSplittingEquiv_apply,
      PaperLib.KTheory.AdamsProjector.FactorialLocalization.factorialWeightProj_of_poly_sum
        _ modNineTrivialAdams (c := fun _ ↦ (1 : ZMod (3 ^ 2)))
        (fun {_} _ ↦ by simp [modNineTrivialAdams]) 0]
  · dsimp only
    rw [modWindowSplitting,
      PaperLib.KTheory.AdamsProjector.LagrangeIdempotents.coe_moduleEquivPiEigenspace_apply]
    exact PaperLib.KTheory.AdamsProjector.LagrangeIdempotents.endProjector_apply_of_eigenvec_self _
      (by decide : 2 ∈ Finset.Ico 2 (2 + 2)) rfl

end ConcreteProducers

end PaperLib.NumberTheory.Iwasawa.SouleChernStability.TwistPeriodicityChern
