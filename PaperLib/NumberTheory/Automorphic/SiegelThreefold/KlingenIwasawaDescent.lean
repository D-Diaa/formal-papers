/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerSinnott
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGaloisDescent
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPseudoNull
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.Extension
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Mazur–Greenberg Control Theorem and Cyclotomic Coinvariant Descent at Regular Even Twists

Establishes the Mazur–Greenberg control theorem, cyclotomic coinvariant descent at regular even
Tate twists $2m + 2 \ge 6$ with $(\ell - 1) \nmid 2m, 2m + 1, 2m + 2$, exact transfer of the
characteristic-ideal divisibility $(L_p) \le \mathrm{char}_\Lambda(X_\infty)$ to finite-level
DVR length bounds on odd-character isotypic quotients $H^2(G_{E,S}, \mathbb{Z}_\ell(2m+2))_\psi$,
concrete zero-hypothesis ground instances at $(\ell = 11, m = 2)$ and $(\ell = 19, m = 4)$, and
sharpness counterexamples, all proved strictly under standard Lean axioms:

1. **Regular Even Tate Twists and $H^0$ Non-Pole Vanishing**:
   defines `iwasawaDescIsRegularEvenTwist ℓ m`, proves $2m + 2 \ge 6$, $\ell \ge 7$, existence of
   $\ell$-adic units $u \in \mathbb{Z}_\ell^\times$ with $u^r - 1 \in \mathbb{Z}_\ell^\times$ for
   every $r \in \mathbb{Z}$ with $(\ell - 1) \nmid r$, and unconditional $H^0$-vanishing on
   `PadicTateTwist` and `DivisiblePadicTateTwist` for $G_{\mathbb{Q}}$, $G_{\mathbb{Q},S}$, and
   any $G_{E,S}$ with mod-$\ell$ cyclotomic surjectivity at all three twists
   $r \in \{2m, 2m + 1, 2m + 2\}$.
2. **Twisted $\Gamma$-Coinvariants and Cyclotomic Evaluation Factor
   $T - (\chi_{\mathrm{cyc}}(\gamma)^{2m+2} - 1)$**:
   proves the unit-scaled algebraic identification
   $u^{-(2m+2)}(1 + T) - 1 = u^{-(2m+2)}(T - (u^{2m+2} - 1))$, yielding canonical $\Lambda$-linear
   isomorphisms between twisted $\gamma$-coinvariants / $\gamma$-invariants and
   $X_\infty / (T - (\chi_{\mathrm{cyc}}(\gamma)^{2m+2} - 1)) X_\infty$ /
   $X_\infty[T - (\chi_{\mathrm{cyc}}(\gamma)^{2m+2} - 1)]$.
3. **Mazur–Greenberg Control & Odd-Character Isotypic Descent**:
   proves `iwasawaDesc_control_isotypic_length_bound`,
   `iwasawaDesc_control_isotypic_finite_card_dvd`, `iwasawaDesc_cm_oddIsotypic_control_descent`,
   `iwasawaDesc_cm_minus_part_total_length_bound`, and `iwasawaDesc_greenberg_control_master`,
   transferring $(L_p) \le \mathrm{char}_\Lambda(X_\infty)$ along the control surjection
   $\mathcal{O} \otimes_{\mathbb{Z}_\ell}
   (X_\infty / (T - (\chi_{\mathrm{cyc}}(\gamma)^{2m+2} - 1))) \twoheadrightarrow H^2_\psi$ to
   strict finiteness $\mathrm{length}_{\mathcal{O}}(H^2_\psi) < \infty$, exact Fitting inclusion
   $(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))) \le \mathrm{Fitt}_0^{\mathcal{O}}(H^2_\psi)$,
   pointwise annihilation, finite-level DVR length bound
   $\mathrm{length}_{\mathcal{O}}(H^2_\psi) \le v_\varpi(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p)))
   = v_\ell(\mathrm{ev}_f(L_p))$, cardinality divisibility, unit-value vanishing, and exact
   equality when control is bijective and $\mathrm{char}(X_\infty) = (L_p)$.
4. **Zero-Hypothesis Ground Instances and Sharpness Counterexamples**:
   verifies $(\ell = 11, m = 2)$ (`iwasawaDesc_ground_ell11_m2`) and $(\ell = 19, m = 4)$
   (`iwasawaDesc_ground_ell19_m4`) over both $\mathbb{Z}_\ell$ and the unramified quadratic DVR
   $\mathbb{Z}_\ell[i]$ (`BrumerSinnottGaussian`), and proves strict failure under either a
   nontrivial pseudo-null submodule (`iwasawaDesc_sharpness_pseudoNull_failure`) or a mod-$\ell$ /
   trivial-character $H^0$ pole or trivial zero (`iwasawaDesc_sharpness_h0_pole_failure`).

## References

* R. Greenberg, *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. **17**,
  Academic Press, 1989, pp. 97–137.
* B. Mazur, *Rational points of abelian varieties with values in towers of number fields*,
  Invent. Math. **18** (1972), 183–266.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math.
  **76** (1984), 179–330.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapters V, VIII, XI.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 10, 13.
-/

public section

noncomputable section

open CategoryTheory Abelian IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open NumberField PowerSeries Submodule
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.StickelbergerSoule
open scoped BigOperators NumberField Pointwise PowerSeries TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Regular Even Tate Twists and $H^0$ Non-Pole Vanishing -/

section RegularEvenTwistAndH0

/-- **Regular Even Tate Twist Condition**: a prime $\ell$ and weight parameter $m \in \mathbb{N}$
define a regular even Tate twist $2m + 2 \ge 6$ when $\ell \ge 5$ is prime, $m \ge 2$, and
$(\ell - 1)$ divides none of $2m$, $2m + 1$, or $2m + 2$. -/
@[expose]
def iwasawaDescIsRegularEvenTwist (ℓ m : ℕ) : Prop :=
  ℓ.Prime ∧ 5 ≤ ℓ ∧ 2 ≤ m ∧
    ¬ (ℓ - 1 ∣ 2 * m) ∧ ¬ (ℓ - 1 ∣ 2 * m + 1) ∧ ¬ (ℓ - 1 ∣ 2 * m + 2)

/-- Arithmetic consequences of `iwasawaDescIsRegularEvenTwist ℓ m`:
$2m + 2 \ge 6$, $\ell \ge 7$ (excluding $\ell = 5$ since $4$ divides one of $2m, 2m + 2$),
$\ell$ is odd, $2 \in \mathbb{Z}_\ell^\times$, and $(\ell - 1)$ does not divide $2m$, $2m + 1$,
or $2m + 2$ in $\mathbb{Z}$. -/
theorem iwasawaDesc_regularEvenTwist_bounds {ℓ m : ℕ}
    (hreg : iwasawaDescIsRegularEvenTwist ℓ m) :
    6 ≤ 2 * m + 2 ∧
      7 ≤ ℓ ∧
      Odd ℓ ∧
      ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ (2 * m : ℕ)) ∧
      ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ (2 * m + 1 : ℕ)) ∧
      ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ (2 * m + 2 : ℕ)) ∧
      let _ : Fact ℓ.Prime := ⟨hreg.1⟩
      IsUnit (2 : ℤ_[ℓ]) := by
  rcases hreg with ⟨hprime, h5, hm2, hd0, hd1, hd2⟩
  have h7 : 7 ≤ ℓ := by
    by_contra hlt
    have hcases : ℓ = 5 ∨ ℓ = 6 := by omega
    rcases hcases with rfl | rfl
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact hd0 ⟨k, by omega⟩
      · exact hd2 ⟨k + 1, by omega⟩
    · exact absurd hprime (by decide)
  have hodd : Odd ℓ := hprime.odd_of_ne_two (by omega)
  have h2u : let _ : Fact ℓ.Prime := ⟨hprime⟩; IsUnit (2 : ℤ_[ℓ]) := by
    let _ : Fact ℓ.Prime := ⟨hprime⟩
    have hnd2 : ¬ (ℓ ∣ 2) := fun hd ↦ by
      have hle := Nat.le_of_dvd (by norm_num) hd
      omega
    change IsUnit ((2 : ℕ) : ℤ_[ℓ])
    exact PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hnd2))
  refine ⟨by omega, h7, hodd, ?_, ?_, ?_, h2u⟩
  · exact fun h ↦ hd0 (Int.ofNat_dvd.mp h)
  · exact fun h ↦ hd1 (Int.ofNat_dvd.mp h)
  · exact fun h ↦ hd2 (Int.ofNat_dvd.mp h)

private lemma iwasawaDesc_toZMod_eq_zero_iff {ℓ : ℕ} [Fact ℓ.Prime] (x : ℤ_[ℓ]) :
    PadicInt.toZMod x = 0 ↔ (ℓ : ℤ_[ℓ]) ∣ x := by
  have hmax : maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).mp
      PadicInt.irreducible_p
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, hmax, Ideal.mem_span_singleton]

private lemma iwasawaDesc_isUnit_iff_toZMod_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] (x : ℤ_[ℓ]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- **Mod-$\ell$ Primitive-Root Witness for Non-Vanishing Tate Twists**:
for any prime $\ell$ and integer $r \in \mathbb{Z}$ with $(\ell - 1) \nmid r$, there exists a
unit $a \in (\mathbb{Z}/\ell\mathbb{Z})^\times$ with $a^r \ne 1$, and any lift
$u \in \mathbb{Z}_\ell^\times$ with $u \bmod \ell = a$ satisfies
$u^r - 1 \in \mathbb{Z}_\ell^\times$. -/
theorem iwasawaDesc_exists_mod_unit_pow_ne_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {r : ℤ}
    (hr : ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ r)) :
    ∃ a : (ZMod ℓ)ˣ, a ^ r ≠ 1 ∧
      ∀ u : ℤ_[ℓ]ˣ, Units.map PadicInt.toZMod.toMonoidHom u = a →
        IsUnit ((((u ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hord : orderOf a = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient ℓ, Nat.totient_prime hℓ.out]
  have hne : a ^ r ≠ 1 := by
    intro h1
    have hdvd : ((orderOf a : ℕ) : ℤ) ∣ r := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hord] at hdvd
    exact hr hdvd
  refine ⟨a, hne, fun u hu ↦ ?_⟩
  rw [iwasawaDesc_isUnit_iff_toZMod_ne_zero, map_sub, map_one]
  have hmap : PadicInt.toZMod (((u ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) =
      ((a ^ r : (ZMod ℓ)ˣ) : ZMod ℓ) := by
    have h1 : Units.map PadicInt.toZMod.toMonoidHom (u ^ r) = a ^ r := by
      rw [map_zpow, hu]
    exact congrArg (fun x : (ZMod ℓ)ˣ ↦ (x : ZMod ℓ)) h1
  rw [hmap]
  exact sub_ne_zero.mpr fun heq ↦ hne (Units.ext heq)

/-- Existence of a $\mathbb{Z}_\ell$-unit $u \in \mathbb{Z}_\ell^\times$ with
$u^r - 1 \in \mathbb{Z}_\ell^\times$ whenever $(\ell - 1) \nmid r$. -/
theorem iwasawaDesc_exists_padicUnit_pow_sub_one_isUnit {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {r : ℤ} (hr : ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ r)) :
    ∃ u : ℤ_[ℓ]ˣ, IsUnit ((((u ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) := by
  obtain ⟨a, _, hlift⟩ := iwasawaDesc_exists_mod_unit_pow_ne_one hr
  let u₀ : ℤ_[ℓ] := ((a : ZMod ℓ).val : ℤ_[ℓ])
  have hmod : PadicInt.toZMod u₀ = (a : ZMod ℓ) := by
    dsimp only [u₀]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hu₀ : IsUnit u₀ := by
    rw [iwasawaDesc_isUnit_iff_toZMod_ne_zero, hmod]
    exact a.ne_zero
  refine ⟨hu₀.unit, hlift hu₀.unit ?_⟩
  apply Units.ext
  change PadicInt.toZMod u₀ = (a : ZMod ℓ)
  exact hmod

/-- **General $H^0$ Non-Pole Vanishing on Integral and Divisible Tate Twists**:
for any topological group $G$, continuous character $\chi : G \toₜ* \mathbb{Z}_\ell^\times$, and
integer twist $r \in \mathbb{Z}$, if there exists $\sigma \in G$ with
$\chi(\sigma)^r - 1 \in \mathbb{Z}_\ell^\times$, then both degree-$0$ cohomology groups vanish:
$$H^0(G, \mathbb{Z}_\ell(r)) = 0 \qquad \text{and} \qquad
  H^0(G, (\mathbb{Q}_\ell / \mathbb{Z}_\ell)(r)) = 0.$$ -/
theorem iwasawaDesc_H0_tateTwist_subsingleton_of_unit_shift {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hσ : ∃ σ : G, IsUnit ((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)) :
    Subsingleton (TauCeti.ContCohomology.H0 G (PadicTateTwist χ r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 G (DivisiblePadicTateTwist χ r)) := by
  obtain ⟨σ, hu⟩ := hσ
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  constructor
  · refine subsingleton_iff.mpr fun x y ↦ ?_
    have hkill : ∀ z : TauCeti.ContCohomology.H0 G (PadicTateTwist χ r), z = 0 := by
      intro z
      apply Subtype.ext
      apply PadicTateTwist.ext
      have hfix : (σ • z.1).val = z.1.val :=
        congrArg PadicTateTwist.val ((FixedPoints.mem_addSubgroup G _ z.1).mp z.2 σ)
      have hsub : ((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) * z.1.val = 0 := by
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr hfix
      calc
        z.1.val = 1 * z.1.val := (one_mul _).symm
        _ = (v * ((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)) * z.1.val := by rw [hv]
        _ = v * (((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) * z.1.val) := mul_assoc _ _ _
        _ = 0 := by rw [hsub, mul_zero]
    rw [hkill x, hkill y]
  · refine subsingleton_iff.mpr fun x y ↦ ?_
    have hkill : ∀ z : TauCeti.ContCohomology.H0 G (DivisiblePadicTateTwist χ r), z = 0 := by
      intro z
      apply Subtype.ext
      apply DivisiblePadicTateTwist.ext
      have hfix : (σ • z.1).val = z.1.val :=
        congrArg DivisiblePadicTateTwist.val ((FixedPoints.mem_addSubgroup G _ z.1).mp z.2 σ)
      have hsub : ((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) • z.1.val = 0 := by
        rw [sub_smul, one_smul]
        exact sub_eq_zero.mpr hfix
      calc
        z.1.val = (1 : ℤ_[ℓ]) • z.1.val := (one_smul _ _).symm
        _ = (v * ((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1)) • z.1.val := by rw [hv]
        _ = v • (((((χ σ ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - 1) • z.1.val) := mul_smul _ _ _
        _ = 0 := by rw [hsub, smul_zero]
    rw [hkill x, hkill y]

/-- **$H^0$ Non-Pole Vanishing over $G_{E,S}$ under Mod-$\ell$ Cyclotomic Surjectivity**:
for any number field $E$, prime set $S \supseteq S_\ell$, regular even twist $(\ell, m)$, if
the mod-$\ell$ cyclotomic character on $G_{E,S}$ surjects onto
$(\mathbb{Z}/\ell\mathbb{Z})^\times$, then $H^0(G_{E,S}, \mathbb{Z}_\ell(r)) = 0$ and
$H^0(G_{E,S}, (\mathbb{Q}_\ell / \mathbb{Z}_\ell)(r)) = 0$ for all three twists
$r \in \{2m, 2m + 1, 2m + 2\}$. -/
theorem iwasawaDesc_H0_numberField_regularEvenTwist_vanishing {ℓ m : ℕ} [Fact ℓ.Prime]
    (hreg : iwasawaDescIsRegularEvenTwist ℓ m)
    (E : Type*) [Field E] [NumberField E] (S : Set (HeightOneSpectrum (𝓞 E)))
    (hSℓ : primesAboveSet E ℓ ⊆ S)
    (hsurj : Function.Surjective fun σ : unramifiedOutsideGaloisGroup E S ↦
      Units.map PadicInt.toZMod.toMonoidHom (unramifiedOutsideCyclotomicChar ℓ E S hSℓ σ)) :
    ∀ r ∈ ({(2 * m : ℤ), (2 * m + 1 : ℤ), (2 * m + 2 : ℤ)} : Finset ℤ),
      Subsingleton (TauCeti.ContCohomology.H0 (unramifiedOutsideGaloisGroup E S)
        (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (unramifiedOutsideGaloisGroup E S)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) r)) := by
  obtain ⟨_, _, _, hd0, hd1, hd2, _⟩ := iwasawaDesc_regularEvenTwist_bounds hreg
  intro r hr
  have hnd : ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ r) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact_mod_cast hd0
    · exact_mod_cast hd1
    · exact_mod_cast hd2
  obtain ⟨a, _, hlift⟩ := iwasawaDesc_exists_mod_unit_pow_ne_one hnd
  obtain ⟨σ, hσ⟩ := hsurj a
  exact iwasawaDesc_H0_tateTwist_subsingleton_of_unit_shift _ r ⟨σ, hlift _ hσ⟩

/-- **Unconditional $H^0$ Non-Pole Vanishing over $G_{\mathbb{Q}}$ and $G_{\mathbb{Q},S}$**:
at every regular even twist $(\ell, m)$ and every $S \supseteq S_\ell$, all three twists
$r \in \{2m, 2m + 1, 2m + 2\}$ have vanishing $H^0$ on both $\mathbb{Z}_\ell(r)$ and
$(\mathbb{Q}_\ell / \mathbb{Z}_\ell)(r)$ over both $G_{\mathbb{Q}}$ and $G_{\mathbb{Q},S}$. -/
theorem iwasawaDesc_H0_rat_regularEvenTwist_vanishing {ℓ m : ℕ} [Fact ℓ.Prime]
    (hreg : iwasawaDescIsRegularEvenTwist ℓ m)
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (hSℓ : primesAboveSet ℚ ℓ ⊆ S) :
    ∀ r ∈ ({(2 * m : ℤ), (2 * m + 1 : ℤ), (2 * m + 2 : ℤ)} : Finset ℤ),
      Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter ℓ ℚ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter ℓ ℚ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (unramifiedOutsideGaloisGroup ℚ S)
        (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ ℚ S hSℓ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (unramifiedOutsideGaloisGroup ℚ S)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ ℚ S hSℓ) r)) := by
  obtain ⟨_, _, _, hd0, hd1, hd2, _⟩ := iwasawaDesc_regularEvenTwist_bounds hreg
  intro r hr
  have hnd : ¬ (((ℓ - 1 : ℕ) : ℤ) ∣ r) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact_mod_cast hd0
    · exact_mod_cast hd1
    · exact_mod_cast hd2
  obtain ⟨u, hu⟩ := iwasawaDesc_exists_padicUnit_pow_sub_one_isUnit hnd
  obtain ⟨σ, hσ⟩ := TauCeti.surjective_localCyclotomicCharacter_rat ℓ u
  have hσ_cont : TauCeti.continuousLocalCyclotomicCharacter ℓ ℚ σ = u := by
    rw [TauCeti.continuousLocalCyclotomicCharacter_apply]
    exact hσ
  have hσ_S :
      unramifiedOutsideCyclotomicChar ℓ ℚ S hSℓ (unramifiedOutsideMk ℚ S σ) = u := by
    rw [unramifiedOutsideCyclotomicChar_mk]
    exact hσ
  obtain ⟨h1, h2⟩ := iwasawaDesc_H0_tateTwist_subsingleton_of_unit_shift
    (TauCeti.continuousLocalCyclotomicCharacter ℓ ℚ) r ⟨σ, by rwa [hσ_cont]⟩
  obtain ⟨h3, h4⟩ := iwasawaDesc_H0_tateTwist_subsingleton_of_unit_shift
    (unramifiedOutsideCyclotomicChar ℓ ℚ S hSℓ) r
    ⟨unramifiedOutsideMk ℚ S σ, by rwa [hσ_S]⟩
  exact ⟨h1, h2, h3, h4⟩

end RegularEvenTwistAndH0

/-! ### 2. Cyclotomic Evaluation Factor and Twisted $\Gamma$-Coinvariants -/

section CyclotomicCoinvariants

/-- Cyclotomic even-twist evaluation point $\chi_{\mathrm{cyc}}(\gamma)^{2m+2} - 1 \in
\mathbb{Z}_\ell$ for a continuous character $\chi : \Gamma \toₜ* \mathbb{Z}_\ell^\times$,
generator $\gamma \in \Gamma$, and weight parameter $m \in \mathbb{N}$. -/
@[expose]
def iwasawaDescCyclotomicTwistPoint {ℓ : ℕ} [Fact ℓ.Prime] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ) (m : ℕ) : ℤ_[ℓ] :=
  pseudoNullEvenTwistPoint (χ γ) m

/-- Cyclotomic even-twist evaluation series
$f_{\chi,\gamma,m}(T) = T - (\chi_{\mathrm{cyc}}(\gamma)^{2m+2} - 1) \in
\mathbb{Z}_\ell\llbracket T \rrbracket$. -/
@[expose]
def iwasawaDescCyclotomicTwistSeries {ℓ : ℕ} [Fact ℓ.Prime] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ) (m : ℕ) : ℤ_[ℓ]⟦X⟧ :=
  pseudoNullEvenTwistSeries (χ γ) m

/-- Twisted $\gamma$-action element
$u^{-(2m+2)}(1 + T) - 1 \in \mathbb{Z}_\ell\llbracket T \rrbracket$ corresponding to
$\gamma - 1$ acting on the $(-2m - 2)$-th cyclotomic Tate twist of an Iwasawa module. -/
@[expose]
def iwasawaDescTwistedGammaMinusOne {O : Type*} [CommRing O] (u : Oˣ) (m : ℕ) : O⟦X⟧ :=
  PowerSeries.C (((u⁻¹ : Oˣ) : O) ^ (2 * m + 2)) * (1 + PowerSeries.X) - 1

/-- At the identity $\gamma = 1 \in \Gamma$, the cyclotomic even-twist evaluation point is $0$. -/
@[simp]
theorem iwasawaDesc_cyclotomicTwistPoint_one {ℓ : ℕ} [Fact ℓ.Prime] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (m : ℕ) :
    iwasawaDescCyclotomicTwistPoint χ 1 m = 0 := by
  dsimp only [iwasawaDescCyclotomicTwistPoint]
  rw [map_one, pseudoNull_evenTwistPoint_one]

/-- At the identity $\gamma = 1 \in \Gamma$, the cyclotomic even-twist series is $T$. -/
@[simp]
theorem iwasawaDesc_cyclotomicTwistSeries_one {ℓ : ℕ} [Fact ℓ.Prime] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (m : ℕ) :
    iwasawaDescCyclotomicTwistSeries χ 1 m = PowerSeries.X := by
  dsimp only [iwasawaDescCyclotomicTwistSeries]
  rw [map_one, pseudoNull_evenTwistSeries_one]

/-- At the trivial unit $u = 1$, the twisted difference operator reduces to $T$. -/
@[simp]
theorem iwasawaDesc_twistedGammaMinusOne_one {O : Type*} [CommRing O] (m : ℕ) :
    iwasawaDescTwistedGammaMinusOne (1 : Oˣ) m = PowerSeries.X := by
  dsimp only [iwasawaDescTwistedGammaMinusOne]
  rw [inv_one, Units.val_one, one_pow, map_one, one_mul, add_sub_cancel_left]

/-- **Twisted $\Gamma$-Coinvariants and $\Gamma$-Invariants Identification**:
in $O\llbracket T \rrbracket$, the twisted difference operator $u^{-(2m+2)}(1 + T) - 1$ differs
from $T - (u^{2m+2} - 1)$ by the unit $C(u^{-(2m+2)})$. Hence for every
$O\llbracket T \rrbracket$-module $X_\infty$:
1. $u^{-(2m+2)}(1 + T) - 1 = C(u^{-(2m+2)}) \cdot (T - (u^{2m+2} - 1))$;
2. the twisted $\gamma$-invariants equal $X_\infty[T - (u^{2m+2} - 1)]$;
3. the twisted $\gamma$-coinvariants $X_\infty / (u^{-(2m+2)}(1 + T) - 1) X_\infty$ are canonically
   $O\llbracket T \rrbracket$-linearly isomorphic to $X_\infty / (T - (u^{2m+2} - 1)) X_\infty$. -/
theorem iwasawaDesc_twistedGamma_coinv_and_inv_equiv {O X_inf : Type*} [CommRing O]
    [AddCommGroup X_inf] [Module O⟦X⟧ X_inf] (u : Oˣ) (m : ℕ) :
    iwasawaDescTwistedGammaMinusOne u m =
        PowerSeries.C (((u⁻¹ : Oˣ) : O) ^ (2 * m + 2)) * pseudoNullEvenTwistSeries u m ∧
      Submodule.torsionBy O⟦X⟧ X_inf (iwasawaDescTwistedGammaMinusOne u m) =
        Submodule.torsionBy O⟦X⟧ X_inf (pseudoNullEvenTwistSeries u m) ∧
      Nonempty (QuotSMulTop (iwasawaDescTwistedGammaMinusOne u m) X_inf ≃ₗ[O⟦X⟧]
        QuotSMulTop (pseudoNullEvenTwistSeries u m) X_inf) := by
  let c : O⟦X⟧ := PowerSeries.C (((u⁻¹ : Oˣ) : O) ^ (2 * m + 2))
  let cinv : O⟦X⟧ := PowerSeries.C ((u : O) ^ (2 * m + 2))
  have hc_mul : cinv * c = 1 := by
    dsimp only [c, cinv]
    rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
  have hfac : iwasawaDescTwistedGammaMinusOne u m = c * pseudoNullEvenTwistSeries u m :=
    (pseudoNull_inv_pow_mul_evenTwistSeries u m).symm
  have htor : Submodule.torsionBy O⟦X⟧ X_inf (iwasawaDescTwistedGammaMinusOne u m) =
      Submodule.torsionBy O⟦X⟧ X_inf (pseudoNullEvenTwistSeries u m) := by
    ext x
    rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, hfac, mul_smul]
    constructor
    · intro h
      have h1 := congrArg (cinv • ·) h
      rwa [smul_zero, ← mul_smul, hc_mul, one_smul] at h1
    · intro h
      rw [h, smul_zero]
  have hsmul : (iwasawaDescTwistedGammaMinusOne u m) • (⊤ : Submodule O⟦X⟧ X_inf) =
      (pseudoNullEvenTwistSeries u m) • (⊤ : Submodule O⟦X⟧ X_inf) := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists, hfac]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨c • y, Submodule.mem_top, by rw [mul_comm, mul_smul]⟩
    · rintro ⟨y, -, rfl⟩
      refine ⟨cinv • y, Submodule.mem_top, ?_⟩
      rw [← mul_smul, mul_comm c, mul_assoc, mul_comm c, hc_mul, mul_one]
  exact ⟨hfac, htor, ⟨Submodule.quotEquivOfEq _ _ hsmul⟩⟩

end CyclotomicCoinvariants

/-! ### 3. Mazur–Greenberg Control Theorem and Odd-Character Isotypic Descent -/

section MazurGreenbergControl

/-- **Mazur–Greenberg Cyclotomic Coinvariant Descent & Length Transfer**:
for a prime $\ell$, weight $m \in \mathbb{N}$, unramified DVR extension $\mathcal{O}$ of
$\mathbb{Z}_\ell$, continuous character $\chi : \Gamma \toₜ* \mathbb{Z}_\ell^\times$ with
$\chi(\gamma) \in 1 + \ell\mathbb{Z}_\ell$, finitely generated torsion **pseudo-null-free**
$\mathbb{Z}_\ell\llbracket T \rrbracket$-module $X_\infty$, characteristic-ideal divisibility
$(L_p) \le \mathrm{char}_\Lambda(X_\infty)$ with nonvanishing specialization
$\mathrm{ev}_f(L_p) \ne 0$ at $f(T) = T - (\chi(\gamma)^{2m+2} - 1)$, and a surjective control
homomorphism
$$q_\psi : \mathcal{O} \otimes_{\mathbb{Z}_\ell} (X_\infty / f(T) X_\infty)
  \twoheadrightarrow H^2_\psi:$$
1. $H^2_\psi$ is finitely generated of strictly finite length
   $\mathrm{length}_{\mathcal{O}}(H^2_\psi) < \infty$;
2. the twisted $\Gamma$-invariants vanish ($X_\infty[f(T)] = 0$);
3. $(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))) \le
   \mathrm{Fitt}_0^{\mathcal{O}}(\mathcal{O} \otimes (X_\infty / f(T) X_\infty)) \le
   \mathrm{Fitt}_0^{\mathcal{O}}(H^2_\psi)$;
4. $\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))$ annihilates $H^2_\psi$;
5. $\mathrm{length}_{\mathcal{O}}(H^2_\psi) \le
   \mathrm{length}_{\mathcal{O}}(\mathcal{O} \otimes (X_\infty / f(T) X_\infty)) \le
   v_\varpi(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))) = v_\ell(\mathrm{ev}_f(L_p)) < \infty$;
6. if $\mathrm{ev}_f(L_p) \in \mathbb{Z}_\ell^\times$, then $H^2_\psi = 0$;
7. if $q_\psi$ is bijective and $\mathrm{char}_\Lambda(X_\infty) = (L_p)$, then exact equality
   $\mathrm{length}_{\mathcal{O}}(H^2_\psi) = v_\varpi(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p)))
   = v_\ell(\mathrm{ev}_f(L_p))$ holds. -/
theorem iwasawaDesc_control_isotypic_length_bound {ℓ : ℕ} [Fact ℓ.Prime]
    {Γ 𝒪 X_inf H2_ψ : Type*} [Group Γ] [TopologicalSpace Γ]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ)
    (hu : ‖(((χ γ : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ)
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf)
    {L_p : ℤ_[ℓ]⟦X⟧}
    (hdiv : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf)
    (hLp0 : Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m) ≠ 0)
    (q_ψ : (𝒪 ⊗[ℤ_[ℓ]]
      QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf) →ₗ[𝒪] H2_ψ)
    (hq_surj : Function.Surjective q_ψ) :
    let hα := (pseudoNull_padicEvenTwistPoint_norm_lt_one hu m).1
    let Q := QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf
    let _ : Module.Finite ℤ_[ℓ] Q := moduleFinite_quotSMulTop_X_sub_C hα
    let _ : Module.Finite 𝒪 H2_ψ := Module.Finite.of_surjective q_ψ hq_surj
    let evLp := Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m)
    Module.length 𝒪 H2_ψ < ⊤ ∧
      Subsingleton (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ X_inf
        (iwasawaDescCyclotomicTwistSeries χ γ m)) ∧
      Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp} ≤
        TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) 0 ∧
      Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp} ≤ TauCeti.fittingIdeal 𝒪 H2_ψ 0 ∧
      (∀ x : H2_ψ, algebraMap ℤ_[ℓ] 𝒪 evLp • x = 0) ∧
      Module.length 𝒪 H2_ψ ≤ Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) ≤
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) ∧
      Module.length 𝒪 H2_ψ ≤
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) ∧
      Module.length 𝒪 H2_ψ ≤ IsDiscreteValuationRing.addVal ℤ_[ℓ] evLp ∧
      (IsUnit evLp → Subsingleton H2_ψ ∧ Module.length 𝒪 H2_ψ = 0) ∧
      (Function.Bijective q_ψ →
        TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf = Ideal.span {L_p} →
        Module.length 𝒪 H2_ψ =
          IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) ∧
        Module.length 𝒪 H2_ψ = IsDiscreteValuationRing.addVal ℤ_[ℓ] evLp) := by
  dsimp only
  have hα : ‖((iwasawaDescCyclotomicTwistPoint χ γ m : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1 :=
    (pseudoNull_padicEvenTwistPoint_norm_lt_one hu m).1
  let α := iwasawaDescCyclotomicTwistPoint χ γ m
  let Q := QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf
  let evLp := Iwasawa.evalPadicPowerSeries L_p α
  have _ : Module.Finite ℤ_[ℓ] Q := moduleFinite_quotSMulTop_X_sub_C hα
  have _ : Module.Finite 𝒪 H2_ψ := Module.Finite.of_surjective q_ψ hq_surj
  obtain ⟨g, _, hchar, _⟩ :=
    (pseudoNull_fitting_eq_char_and_factorization hX).2.2.2 inferInstance
  have hLp_dvd : g ∣ L_p := by
    rw [← Ideal.span_singleton_le_span_singleton, ← hchar]
    exact hdiv
  obtain ⟨h, hh⟩ := hLp_dvd
  have hev_eq : evLp = Iwasawa.evalPadicPowerSeries g α * Iwasawa.evalPadicPowerSeries h α := by
    have h1 := congrArg (evalPadicRingHom α hα) hh
    rw [map_mul, evalPadicRingHom_apply, evalPadicRingHom_apply, evalPadicRingHom_apply] at h1
    exact h1
  have hg0 : Iwasawa.evalPadicPowerSeries g α ≠ 0 :=
    fun hg0' ↦ hLp0 (by rw [show Iwasawa.evalPadicPowerSeries L_p α = evLp from rfl, hev_eq,
      hg0', zero_mul])
  obtain ⟨_, htors, _, hfitO, hltO, _, _, _⟩ :=
    pseudoNull_padic_unramified_baseChange_coinvariant_length_eq hunr hu m hX hchar hg0
  obtain ⟨hinj, hval⟩ := pseudoNull_unramified_addVal_algebraMap hunr
  have hev_dvd :
      algebraMap ℤ_[ℓ] 𝒪 (Iwasawa.evalPadicPowerSeries g α) ∣
        algebraMap ℤ_[ℓ] 𝒪 evLp := by
    refine ⟨algebraMap ℤ_[ℓ] 𝒪 (Iwasawa.evalPadicPowerSeries h α), ?_⟩
    rw [hev_eq, map_mul]
  have hfitO' :
      TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) 0 =
        Ideal.span {algebraMap ℤ_[ℓ] 𝒪 (Iwasawa.evalPadicPowerSeries g α)} := hfitO
  have hfit_le_OQ :
      Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp} ≤
        TauCeti.fittingIdeal 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) 0 := by
    rw [hfitO', Ideal.span_singleton_le_span_singleton]
    exact hev_dvd
  have hfit_le_H2 :
      Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp} ≤ TauCeti.fittingIdeal 𝒪 H2_ψ 0 :=
    hfit_le_OQ.trans (TauCeti.fittingIdeal_le_of_surjective hq_surj 0)
  have hann : ∀ x : H2_ψ, algebraMap ℤ_[ℓ] 𝒪 evLp • x = 0 :=
    fun x ↦ Module.mem_annihilator.mp
      ((hfit_le_H2.trans TauCeti.fittingIdeal_zero_le_annihilator)
        (Ideal.mem_span_singleton_self _)) x
  have hlen_le_OQ : Module.length 𝒪 H2_ψ ≤ Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) :=
    Module.length_le_of_surjective q_ψ hq_surj
  have hltH2 : Module.length 𝒪 H2_ψ < ⊤ := lt_of_le_of_lt hlen_le_OQ hltO
  have hLpO_ne : algebraMap ℤ_[ℓ] 𝒪 evLp ≠ 0 := (map_ne_zero_iff _ hinj).mpr hLp0
  have hOQ_le_valO : Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) ≤
      IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) := by
    calc
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q)
          ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp}) :=
        (brumerSinnott_dvr_length_le_quot_of_le_fittingIdeal hfit_le_OQ).1
      _ = IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) :=
        (pseudoNull_dvr_length_quot_span_eq_addVal hLpO_ne).1
  have hH2_le_valO :
      Module.length 𝒪 H2_ψ ≤
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) :=
    hlen_le_OQ.trans hOQ_le_valO
  have hH2_le_valZ :
      Module.length 𝒪 H2_ψ ≤ IsDiscreteValuationRing.addVal ℤ_[ℓ] evLp := by
    rwa [← hval]
  refine ⟨hltH2, htors, hfit_le_OQ, hfit_le_H2, hann, hlen_le_OQ, hOQ_le_valO, hH2_le_valO,
    hH2_le_valZ, ?_, ?_⟩
  · intro hunit
    have hunitO : IsUnit (algebraMap ℤ_[ℓ] 𝒪 evLp) := hunit.map (algebraMap ℤ_[ℓ] 𝒪)
    obtain ⟨hsub, hlen0, _⟩ :=
      brumerSinnott_dvr_subsingleton_of_isUnit_le_fittingIdeal hunitO hfit_le_H2
    exact ⟨hsub, hlen0⟩
  · intro hbij hcharLp
    have hlen_eq : Module.length 𝒪 H2_ψ = Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] Q) :=
      (LinearEquiv.ofBijective q_ψ hbij).symm.length_eq
    obtain ⟨_, _, _, _, _, hlen_valO', hlen_valZ', _⟩ :=
      pseudoNull_padic_unramified_baseChange_coinvariant_length_eq hunr hu m hX hcharLp hLp0
    exact ⟨hlen_eq.trans hlen_valO', hlen_eq.trans hlen_valZ'⟩

/-- **Finite Cardinality Divisibility under Mazur–Greenberg Control**:
when the unramified DVR $\mathcal{O}$ has finite residue field, the cyclotomic coinvariant control
surjection forces `Finite H2_ψ` with
`Nat.card H2_ψ ∣ Nat.card (𝒪 ⧸ Ideal.span {ι_𝒪 (ev_f L_p)})`. -/
theorem iwasawaDesc_control_isotypic_finite_card_dvd {ℓ : ℕ} [Fact ℓ.Prime]
    {Γ 𝒪 X_inf H2_ψ : Type*} [Group Γ] [TopologicalSpace Γ]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ maximalIdeal 𝒪)] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ)
    (hu : ‖(((χ γ : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ)
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf)
    {L_p : ℤ_[ℓ]⟦X⟧}
    (hdiv : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf)
    (hLp0 : Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m) ≠ 0)
    (q_ψ : (𝒪 ⊗[ℤ_[ℓ]]
      QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf) →ₗ[𝒪] H2_ψ)
    (hq_surj : Function.Surjective q_ψ) :
    let evLp := Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m)
    Finite H2_ψ ∧
      Module.length 𝒪 H2_ψ < ⊤ ∧
      Nat.card H2_ψ ∣ Nat.card (𝒪 ⧸ Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp}) ∧
      Nat.card H2_ψ ≤ Nat.card (𝒪 ⧸ Ideal.span {algebraMap ℤ_[ℓ] 𝒪 evLp}) := by
  dsimp only
  have hα := (pseudoNull_padicEvenTwistPoint_norm_lt_one hu m).1
  have _ :
      Module.Finite ℤ_[ℓ] (QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have _ : Module.Finite 𝒪 H2_ψ := Module.Finite.of_surjective q_ψ hq_surj
  obtain ⟨_, _, _, hfit_le_H2, _⟩ :=
    iwasawaDesc_control_isotypic_length_bound hunr χ γ hu m hX hdiv hLp0 q_ψ hq_surj
  obtain ⟨hinj, _⟩ := pseudoNull_unramified_addVal_algebraMap hunr
  have hLpO_ne : algebraMap ℤ_[ℓ] 𝒪
      (Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m)) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hLp0
  exact brumerSinnott_dvr_finite_and_natCard_dvd_of_span_le_fittingIdeal hLpO_ne hfit_le_H2

/-- **CM Group Odd-Character Isotypic Projection & Control Descent**:
given a finite abelian CM group $(G, c)$ with $\ell \nmid 2|G|$, an unramified DVR extension
$\mathcal{O}$ of $\mathbb{Z}_\ell$, an $\mathcal{O}[G]$-module $H^2$ (modelling
$\mathcal{O} \otimes_{\mathbb{Z}_\ell} H^2(G_{E,S}, \mathbb{Z}_\ell(2m+2))$), an odd character
$\psi : G \to^\times \mathcal{O}^\times$ ($\psi(c) = -1$), and a control surjection
$q : \mathcal{O} \otimes_{\mathbb{Z}_\ell} (X_\infty / f(T) X_\infty) \twoheadrightarrow H^2$:
1. projection by the orthogonal character idempotent $e_\psi \in \mathcal{O}[G]$ surjects onto the
   odd-character isotypic quotient
   $H^2_\psi = \mathrm{charIsotypicSubmodule}\ \rho_{H^2}\ \psi \simeq_{\mathcal{O}}
   \mathcal{O} \otimes_{\mathcal{O}[G], \psi} H^2$;
2. the characteristic-ideal divisibility $(L_p) \le \mathrm{char}_\Lambda(X_\infty)$ transfers
   directly to $(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))) \le
   \mathrm{Fitt}_0^{\mathcal{O}}(H^2_\psi)$ and
   $\mathrm{length}_{\mathcal{O}}(H^2_\psi) \le
   v_\varpi(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))) = v_\ell(\mathrm{ev}_f(L_p)) < \infty$. -/
theorem iwasawaDesc_cm_oddIsotypic_control_descent {ℓ : ℕ} [Fact ℓ.Prime]
    {G Γ 𝒪 X_inf H2 : Type*} [CommGroup G] [Fintype G] [Group Γ] [TopologicalSpace Γ]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module (MonoidAlgebra 𝒪 G) H2] [Module 𝒪 H2]
    [IsScalarTower 𝒪 (MonoidAlgebra 𝒪 G) H2]
    (hnd : ¬ (ℓ ∣ 2 * Fintype.card G)) (ψ : G →* 𝒪ˣ)
    (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ)
    (hu : ‖(((χ γ : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ)
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf)
    {L_p : ℤ_[ℓ]⟦X⟧}
    (hdiv : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf)
    (hLp0 : Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m) ≠ 0)
    (q : (𝒪 ⊗[ℤ_[ℓ]]
      QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf) →ₗ[𝒪] H2)
    (hq_surj : Function.Surjective q) :
    let ρ := brumerSinnottRepOfGroupRingModule G 𝒪 H2
    let H2_ψ := charIsotypicSubmodule ρ ψ
    let evLp := Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m)
    (∃ q_ψ : (𝒪 ⊗[ℤ_[ℓ]]
        QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf) →ₗ[𝒪] H2_ψ,
      Function.Surjective q_ψ) ∧
      Module.length 𝒪 H2_ψ < ⊤ ∧
      (∀ x : H2_ψ, algebraMap ℤ_[ℓ] 𝒪 evLp • x = 0) ∧
      Module.length 𝒪 H2_ψ ≤
        IsDiscreteValuationRing.addVal 𝒪 (algebraMap ℤ_[ℓ] 𝒪 evLp) ∧
      Module.length 𝒪 H2_ψ ≤ IsDiscreteValuationRing.addVal ℤ_[ℓ] evLp := by
  dsimp only
  obtain ⟨_, hG⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd (G := G) (𝒪 := 𝒪) hnd
  let ρ := brumerSinnottRepOfGroupRingModule G 𝒪 H2
  let proj_ψ : H2 →ₗ[𝒪] charIsotypicSubmodule ρ ψ :=
    { toFun := fun x ↦
        ⟨brumerSinnottCharIdempotent hG ψ • x,
          brumerSinnott_charIdempotent_smul_mem hG ψ x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (smul_add _ x₁ x₂)
      map_smul' := fun r x ↦ Subtype.ext (by
        change brumerSinnottCharIdempotent hG ψ • (r • x) =
          r • (brumerSinnottCharIdempotent hG ψ • x)
        rw [← algebraMap_smul (MonoidAlgebra 𝒪 G) r x,
          ← algebraMap_smul (MonoidAlgebra 𝒪 G) r (brumerSinnottCharIdempotent hG ψ • x),
          smul_smul, smul_smul, mul_comm]) }
  have hproj_surj : Function.Surjective proj_ψ := fun y ↦
    ⟨y.1, Subtype.ext (brumerSinnott_charIdempotent_smul_of_mem hG ψ y.2)⟩
  let q_ψ := proj_ψ.comp q
  have hqψ_surj : Function.Surjective q_ψ := hproj_surj.comp hq_surj
  obtain ⟨hlt, _, _, _, hann, _, _, hleO, hleZ, _, _⟩ :=
    iwasawaDesc_control_isotypic_length_bound hunr χ γ hu m hX hdiv hLp0 q_ψ hqψ_surj
  exact ⟨⟨q_ψ, hqψ_surj⟩, hlt, hann, hleO, hleZ⟩

/-- **Total Odd-Character Minus-Part Descent Bound**:
for a finite abelian CM group $(G, c)$ with $c^2 = 1$, $c \ne 1$, $\ell \nmid 2|G|$, an unramified
finite free DVR extension $\mathcal{O}$ of $\mathbb{Z}_\ell$ splitting $G$, a minus-part
$\mathcal{O}[G]$-module $M_{\mathcal{O}}$ ($\rho(c) = -\mathrm{id}$) into which a
$\mathbb{Z}_\ell$-module $M$ injects, and per-character pseudo-null-free Iwasawa modules
$X_\infty^\psi$ with $(L_{p,\psi}) \le \mathrm{char}_\Lambda(X_\infty^\psi)$ surjecting onto
each odd component $M_{\mathcal{O},\psi}$ at $f(T) = T - (\chi(\gamma)^{2m+2} - 1)$:
$$\mathrm{length}_{\mathbb{Z}_\ell}(M) \le
  [\mathcal{O} : \mathbb{Z}_\ell] \cdot
  \sum_{\psi \in S_{\mathrm{odd}}} v_\ell(\mathrm{ev}_f(L_{p,\psi})) < \infty.$$ -/
theorem iwasawaDesc_cm_minus_part_total_length_bound {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {G Γ 𝒪 M M_𝒪 : Type*} [CommGroup G] [Fintype G] [Group Γ] [TopologicalSpace Γ]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup M] [Module ℤ_[ℓ] M]
    [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪]
    (c : G) (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪))
    (hnd : ¬ (ℓ ∣ 2 * Fintype.card G))
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G)
    (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) (hρc : ρ c = -LinearMap.id)
    (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ)
    (hu : ‖(((χ γ : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1) (m : ℕ)
    (X_inf : (G →* 𝒪ˣ) → Type*)
    [∀ ψ, AddCommGroup (X_inf ψ)]
    [∀ ψ, Module ℤ_[ℓ]⟦X⟧ (X_inf ψ)]
    [∀ ψ, Module.Finite ℤ_[ℓ]⟦X⟧ (X_inf ψ)]
    [∀ ψ, Module ℤ_[ℓ] (X_inf ψ)]
    [∀ ψ, IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ (X_inf ψ)]
    [∀ ψ, TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ (X_inf ψ)]
    (L_p : (G →* 𝒪ˣ) → ℤ_[ℓ]⟦X⟧)
    (hX : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 → Module.IsTorsion ℤ_[ℓ]⟦X⟧ (X_inf ψ))
    (hdiv : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
      Ideal.span {L_p ψ} ≤ TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ (X_inf ψ))
    (hLp0 : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
      Iwasawa.evalPadicPowerSeries (L_p ψ) (iwasawaDescCyclotomicTwistPoint χ γ m) ≠ 0)
    (hq : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
      ∃ q_ψ : (𝒪 ⊗[ℤ_[ℓ]]
          QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) (X_inf ψ)) →ₗ[𝒪]
        charIsotypicSubmodule ρ ψ, Function.Surjective q_ψ)
    (hinj : let _ : Module ℤ_[ℓ] M_𝒪 := Module.compHom M_𝒪 (algebraMap ℤ_[ℓ] 𝒪)
      ∃ ι : M →ₗ[ℤ_[ℓ]] M_𝒪, Function.Injective ι) :
    ∃ S_odd : Finset (G →* 𝒪ˣ),
      S_odd.card ≤ Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      Module.length ℤ_[ℓ] M < ⊤ ∧
      Module.length ℤ_[ℓ] M ≤
        (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
          ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal ℤ_[ℓ]
            (Iwasawa.evalPadicPowerSeries (L_p ψ) (iwasawaDescCyclotomicTwistPoint χ γ m)) := by
  have hne2 : ℓ ≠ 2 := fun h2 ↦ hnd (by rw [h2]; exact dvd_mul_right 2 _)
  have hndG : ¬ (ℓ ∣ Fintype.card G) := fun hd ↦ hnd (dvd_mul_of_dvd_right hd 2)
  obtain ⟨h2O, hGO⟩ := brumerSinnott_isUnit_two_and_card_of_not_dvd (G := G) (𝒪 := 𝒪) hnd
  obtain ⟨S_odd₀, _, hodd₀, ⟨e_iso⟩⟩ :=
    exists_odd_isotypic_linearEquiv c ρ h2O hGO hchars hc_sq hc_ne hρc
  have hlen_each : ∀ ψ ∈ S_odd₀,
      Module.length 𝒪 (charIsotypicSubmodule ρ ψ) < ⊤ ∧
      Module.length 𝒪 (charIsotypicSubmodule ρ ψ) ≤
        IsDiscreteValuationRing.addVal ℤ_[ℓ]
          (Iwasawa.evalPadicPowerSeries (L_p ψ) (iwasawaDescCyclotomicTwistPoint χ γ m)) := by
    intro ψ hψ
    have hψ_odd := hodd₀ ψ hψ
    obtain ⟨q_ψ, hq_surj⟩ := hq ψ hψ_odd
    obtain ⟨hlt, _, _, _, _, _, _, _, hleZ, _, _⟩ :=
      iwasawaDesc_control_isotypic_length_bound hunr χ γ hu m
        (hX ψ hψ_odd) (hdiv ψ hψ_odd) (hLp0 ψ hψ_odd) q_ψ hq_surj
    exact ⟨hlt, hleZ⟩
  have hlenM_lt : Module.length 𝒪 M_𝒪 < ⊤ := by
    classical
    rw [← e_iso.length_eq, Module.length_pi_of_fintype, Finset.univ_eq_attach,
      Finset.sum_attach S_odd₀ (fun ψ ↦ Module.length 𝒪 (charIsotypicSubmodule ρ ψ))]
    exact lt_top_iff_ne_top.mpr (WithTop.sum_ne_top.mpr fun ψ hψ ↦ (hlen_each ψ hψ).1.ne)
  obtain ⟨S_odd, hcard, hodd, hltM, hleM⟩ :=
    oddIsotypic_length_sum_bound c ρ hne2 hndG hchars hc_sq hc_ne hρc hlenM_lt hinj
  refine ⟨S_odd, hcard, hodd, hltM, le_trans hleM (mul_le_mul_of_nonneg_left ?_ zero_le)⟩
  refine Finset.sum_le_sum fun ψ hψ ↦ ?_
  have hψ_odd := hodd ψ hψ
  obtain ⟨q_ψ, hq_surj⟩ := hq ψ hψ_odd
  exact (iwasawaDesc_control_isotypic_length_bound hunr χ γ hu m
    (hX ψ hψ_odd) (hdiv ψ hψ_odd) (hLp0 ψ hψ_odd) q_ψ hq_surj).2.2.2.2.2.2.2.2.1

/-- **Integrated Greenberg-Adjoint & Mazur–Greenberg Control Master Theorem**:
unifies `KlingenGreenbergBase`, `KlingenPseudoNull`, and `KlingenIwasawaDescent`:
from Greenberg's $\mathrm{pd}_\Lambda(X_\infty) \le 1$ criterion, a regular even twist
$(\ell, m)$, $(L_p) \le \mathrm{char}_\Lambda(X_\infty)$ with $\mathrm{ev}_f(L_p) \ne 0$, and a
control surjection
$q_\psi : \mathcal{O} \otimes_{\mathbb{Z}_\ell} (X_\infty / f(T) X_\infty) \twoheadrightarrow
H^2_\psi$:
1. $H^0(G_{\mathbb{Q},S}, \mathbb{Z}_\ell(r)) = H^0(G_{\mathbb{Q},S},
   (\mathbb{Q}_\ell / \mathbb{Z}_\ell)(r)) = 0$ for $r \in \{2m, 2m + 1, 2m + 2\}$;
2. $X_\infty$ is pseudo-null-free, has $\mathrm{Ext}^2_\Lambda(X_\infty, \Lambda) = 0$,
   $\mathrm{Fitt}_0^\Lambda(X_\infty) = \mathrm{char}_\Lambda(X_\infty)$, and
   $X_\infty \simeq_\Lambda \alpha(\alpha(X_\infty))$;
3. $X_\infty[f(T)] = 0$, $(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p))) \le
   \mathrm{Fitt}_0^{\mathcal{O}}(H^2_\psi)$, and
   $\mathrm{length}_{\mathcal{O}}(H^2_\psi) \le v_\varpi(\iota_{\mathcal{O}}(\mathrm{ev}_f(L_p)))
   = v_\ell(\mathrm{ev}_f(L_p)) < \infty$. -/
theorem iwasawaDesc_greenberg_control_master {ℓ m : ℕ} [Fact ℓ.Prime]
    (hreg : iwasawaDescIsRegularEvenTwist ℓ m)
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) (hSℓ : primesAboveSet ℚ ℓ ⊆ S)
    {Γ 𝒪 X_inf H2_ψ : Type} [Group Γ] [TopologicalSpace Γ]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪)
    [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [AddCommGroup H2_ψ] [Module 𝒪 H2_ψ]
    (χ : Γ →ₜ* ℤ_[ℓ]ˣ) (γ : Γ)
    (hu : ‖(((χ γ : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1)
    (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of ℤ_[ℓ]⟦X⟧ X_inf) 1)
    {L_p : ℤ_[ℓ]⟦X⟧}
    (hdiv : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf)
    (hLp0 : Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m) ≠ 0)
    (q_ψ : (𝒪 ⊗[ℤ_[ℓ]]
      QuotSMulTop (iwasawaDescCyclotomicTwistSeries χ γ m) X_inf) →ₗ[𝒪] H2_ψ)
    (hq_surj : Function.Surjective q_ψ) :
    (∀ r ∈ ({(2 * m : ℤ), (2 * m + 1 : ℤ), (2 * m + 2 : ℤ)} : Finset ℤ),
      Subsingleton (TauCeti.ContCohomology.H0 (unramifiedOutsideGaloisGroup ℚ S)
        (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ ℚ S hSℓ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (unramifiedOutsideGaloisGroup ℚ S)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ ℚ S hSℓ) r))) ∧
      TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf ∧
      Subsingleton (Ext (ModuleCat.of ℤ_[ℓ]⟦X⟧ X_inf)
        (ModuleCat.of ℤ_[ℓ]⟦X⟧ ℤ_[ℓ]⟦X⟧) 2) ∧
      TauCeti.fittingIdeal ℤ_[ℓ]⟦X⟧ X_inf 0 =
        TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf ∧
      Nonempty (X_inf ≃ₗ[ℤ_[ℓ]⟦X⟧]
        greenbergBaseIwasawaAdjoint ℤ_[ℓ] (greenbergBaseIwasawaAdjoint ℤ_[ℓ] X_inf)) ∧
      Subsingleton (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ X_inf
        (iwasawaDescCyclotomicTwistSeries χ γ m)) ∧
      Module.length 𝒪 H2_ψ < ⊤ ∧
      Module.length 𝒪 H2_ψ ≤ IsDiscreteValuationRing.addVal 𝒪
        (algebraMap ℤ_[ℓ] 𝒪
          (Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m))) ∧
      Module.length 𝒪 H2_ψ ≤ IsDiscreteValuationRing.addVal ℤ_[ℓ]
        (Iwasawa.evalPadicPowerSeries L_p (iwasawaDescCyclotomicTwistPoint χ γ m)) := by
  have htfae := greenbergBase_padicInt_criterion_tfae (ℓ := ℓ) hX
  have hpnf : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf := (htfae.out 1 5).mpr hpd
  have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf := hpnf
  have hext2 : Subsingleton (Ext (ModuleCat.of ℤ_[ℓ]⟦X⟧ X_inf)
      (ModuleCat.of ℤ_[ℓ]⟦X⟧ ℤ_[ℓ]⟦X⟧) 2) :=
    (htfae.out 1 6).mp hpnf
  have hbid : Nonempty (X_inf ≃ₗ[ℤ_[ℓ]⟦X⟧]
      greenbergBaseIwasawaAdjoint ℤ_[ℓ] (greenbergBaseIwasawaAdjoint ℤ_[ℓ] X_inf)) :=
    (htfae.out 1 7).mp hpnf
  have hfit : TauCeti.fittingIdeal ℤ_[ℓ]⟦X⟧ X_inf 0 =
      TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf :=
    (pseudoNull_fitting_eq_char_and_factorization hX).2.2.1.mpr hpnf
  obtain ⟨hlt, htors, _, _, _, _, _, hleO, hleZ, _, _⟩ :=
    iwasawaDesc_control_isotypic_length_bound hunr χ γ hu m hX hdiv hLp0 q_ψ hq_surj
  refine ⟨fun r hr ↦ ?_, hpnf, hext2, hfit, hbid, htors, hlt, hleO, hleZ⟩
  obtain ⟨_, _, h3, h4⟩ := iwasawaDesc_H0_rat_regularEvenTwist_vanishing hreg S hSℓ r hr
  exact ⟨h3, h4⟩

end MazurGreenbergControl

/-! ### 4. Concrete Zero-Hypothesis Ground Instances ($\ell = 11, m = 2$ and $\ell = 19, m = 4$) -/

section GroundInstances

private lemma iwasawaDesc_one_add_prime_pow_expand {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) :
    ∃ c : ℤ_[ℓ], (1 + (ℓ : ℤ_[ℓ])) ^ n =
      1 + (n : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) + c * (ℓ : ℤ_[ℓ]) ^ 2 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(k : ℤ_[ℓ]) + c + c * (ℓ : ℤ_[ℓ]), ?_⟩
    rw [pow_succ, hc, Nat.cast_succ]
    ring

/-- **Exact Valuation of the Canonical Cyclotomic Evaluation Point**:
for every prime $\ell$ and $n \in \mathbb{N}$ with $\ell \nmid n$,
$$v_\ell\bigl((1 + \ell)^n - 1\bigr) = 1.$$ -/
theorem iwasawaDesc_addVal_one_add_prime_pow_sub_one {ℓ n : ℕ} [Fact ℓ.Prime]
    (hnd : ¬ (ℓ ∣ n)) :
    IsDiscreteValuationRing.addVal ℤ_[ℓ] ((1 + (ℓ : ℤ_[ℓ])) ^ n - 1) = 1 := by
  obtain ⟨c, hc⟩ := iwasawaDesc_one_add_prime_pow_expand (ℓ := ℓ) n
  have hfac :
      (1 + (ℓ : ℤ_[ℓ])) ^ n - 1 =
        ((n : ℤ_[ℓ]) + c * (ℓ : ℤ_[ℓ])) * (ℓ : ℤ_[ℓ]) ^ 1 := by
    rw [hc]
    ring
  have hu : IsUnit ((n : ℤ_[ℓ]) + c * (ℓ : ℤ_[ℓ])) := by
    rw [iwasawaDesc_isUnit_iff_toZMod_ne_zero, map_add, map_mul, map_natCast, map_natCast,
      ZMod.natCast_self, mul_zero, add_zero]
    exact mt (ZMod.natCast_eq_zero_iff n ℓ).mp hnd
  rw [hfac, ← hu.unit_spec,
    IsDiscreteValuationRing.addVal_def' hu.unit PadicInt.irreducible_p 1, Nat.cast_one]

private lemma iwasawaDesc_evalPadic_X {ℓ : ℕ} [Fact ℓ.Prime] {α : ℤ_[ℓ]}
    (hα : ‖(α : ℚ_[ℓ])‖ < 1) :
    Iwasawa.evalPadicPowerSeries (PowerSeries.X : ℤ_[ℓ]⟦X⟧) α = α := by
  have hmem : (PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧) ∈
      RingHom.ker (evalPadicRingHom α hα) := by
    rw [ker_evalPadicRingHom α hα]
    exact Ideal.mem_span_singleton_self _
  rw [RingHom.mem_ker, map_sub, evalPadicRingHom_apply, evalPadicRingHom_apply,
    Iwasawa.evalPadicPowerSeries_C, sub_eq_zero] at hmem
  exact hmem

private lemma iwasawaDesc_gaussian_isUnramified (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hmod4 : ℓ % 4 = 3) :
    let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) :=
      brumerSinnott_gaussian_isDvr hmod4
    pseudoNullIsUnramifiedDvrExt ℓ (BrumerSinnottGaussian ℓ) := by
  let _ : IsDomain (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDomain hmod4
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian ℓ) := brumerSinnott_gaussian_isDvr hmod4
  have hmax := (brumerSinnott_gaussian_unramified_and_finite hmod4).1
  refine (pseudoNull_isUnramifiedDvrExt_iff (ℓ := ℓ) (𝒪 := BrumerSinnottGaussian ℓ)).1.mpr ?_
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  exact hmax

private lemma iwasawaDesc_cyclic_quot_ground {ℓ m : ℕ} [Fact ℓ.Prime]
    (hnd : ¬ (ℓ ∣ 2 * m + 2)) {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunr : pseudoNullIsUnramifiedDvrExt ℓ 𝒪) :
    let Λ := ℤ_[ℓ]⟦X⟧
    let u := pseudoNullCanonicalPadicUnit ℓ
    let f := pseudoNullEvenTwistSeries u m
    let X₁ := Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}
    let X₂ := Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}
    let X_u := Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)}
    TauCeti.Iwasawa.IsPseudoNullFree Λ X₁ ∧
      Module.length ℤ_[ℓ] (QuotSMulTop f X₁) = 1 ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] QuotSMulTop f X₁) = 1 ∧
      Module.length ℤ_[ℓ] (QuotSMulTop f X₂) = 2 ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] QuotSMulTop f X₂) = 2 ∧
      Subsingleton (QuotSMulTop f X_u) ∧
      Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] QuotSMulTop f X_u) = 0 := by
  dsimp only
  let Λ := ℤ_[ℓ]⟦X⟧
  let u := pseudoNullCanonicalPadicUnit ℓ
  let α := pseudoNullEvenTwistPoint u m
  let f := pseudoNullEvenTwistSeries u m
  obtain ⟨hform, hα, _, hα_ne⟩ := pseudoNull_canonicalEvenTwistPoint_spec ℓ m
  have hu : ‖(((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ]) : ℚ_[ℓ])‖ < 1 := by
    have hval : (u : ℤ_[ℓ]) = 1 + (ℓ : ℤ_[ℓ]) :=
      IsUnit.unit_spec (pseudoNull_isUnit_one_add_prime ℓ)
    have hsub : (u : ℤ_[ℓ]) - 1 = (ℓ : ℤ_[ℓ]) := by rw [hval]; ring
    have hnorm : ‖((u : ℤ_[ℓ]) - 1 : ℤ_[ℓ])‖ < 1 := by
      rw [hsub, PadicInt.norm_lt_one_iff_dvd]
    rwa [← PadicInt.norm_def]
  have hvalα : IsDiscreteValuationRing.addVal ℤ_[ℓ] α = 1 := by
    rw [show α = (1 + (ℓ : ℤ_[ℓ])) ^ (2 * m + 2) - 1 from hform]
    exact iwasawaDesc_addVal_one_add_prime_pow_sub_one hnd
  have hevX : Iwasawa.evalPadicPowerSeries (PowerSeries.X : Λ) α = α :=
    iwasawaDesc_evalPadic_X hα
  -- X₁ = Λ / (X)
  have hX_ne : (PowerSeries.X : Λ) ≠ 0 := PowerSeries.X_ne_zero
  have hX₁_pnf : TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) :=
    isPseudoNullFree_quotient_span_singleton hX_ne
  have _ : TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) :=
    hX₁_pnf
  have hX₁_tors : Module.IsTorsion Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hX_ne)
  have hX₁_char : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) =
      Ideal.span {(PowerSeries.X : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hX_ne
  obtain ⟨_, _, _, _, _, _, hlen₁O, hlen₁_eq⟩ :=
    pseudoNull_padic_unramified_baseChange_coinvariant_length_eq hunr hu m hX₁_tors hX₁_char
      (by rwa [hevX])
  rw [hevX, hvalα] at hlen₁O
  have hlen₁Z :
      Module.length ℤ_[ℓ] (QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})) = 1 :=
    hlen₁_eq.symm.trans hlen₁O
  -- X₂ = Λ / (X^2)
  have hX2_ne : (PowerSeries.X : Λ) ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
  have _ : TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}) :=
    isPseudoNullFree_quotient_span_singleton hX2_ne
  have hX₂_tors : Module.IsTorsion Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hX2_ne)
  have hX₂_char : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2}) =
      Ideal.span {(PowerSeries.X : Λ) ^ 2} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hX2_ne
  have hevX2 : Iwasawa.evalPadicPowerSeries ((PowerSeries.X : Λ) ^ 2) α = α ^ 2 := by
    rw [← evalPadicRingHom_apply α hα, map_pow, evalPadicRingHom_apply, hevX]
  have hvalα2 : IsDiscreteValuationRing.addVal ℤ_[ℓ] (α ^ 2) = 2 := by
    rw [sq, AddValuation.map_mul, hvalα]
    rfl
  obtain ⟨_, _, _, _, _, _, hlen₂O, hlen₂_eq⟩ :=
    pseudoNull_padic_unramified_baseChange_coinvariant_length_eq hunr hu m hX₂_tors hX₂_char
      (by rw [hevX2]; exact pow_ne_zero 2 hα_ne)
  rw [hevX2, hvalα2] at hlen₂O
  have hlen₂Z :
      Module.length ℤ_[ℓ] (QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2})) = 2 :=
    hlen₂_eq.symm.trans hlen₂O
  -- X_u = Λ / (1 + X)
  have h1X_ne : (1 + PowerSeries.X : Λ) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.constantCoeff (R := ℤ_[ℓ])) h0
    rw [map_add, map_one, constantCoeff_X, add_zero, map_zero] at hc
    exact one_ne_zero hc
  have _ : TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)}) :=
    isPseudoNullFree_quotient_span_singleton h1X_ne
  have hXu_tors : Module.IsTorsion Λ (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero h1X_ne)
  have hXu_char : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)}) =
      Ideal.span {(1 + PowerSeries.X : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton h1X_ne
  have hev1X : Iwasawa.evalPadicPowerSeries (1 + PowerSeries.X : Λ) α =
      (1 + (ℓ : ℤ_[ℓ])) ^ (2 * m + 2) := by
    rw [← evalPadicRingHom_apply α hα, map_add, map_one, evalPadicRingHom_apply, hevX,
      show α = (1 + (ℓ : ℤ_[ℓ])) ^ (2 * m + 2) - 1 from hform]
    ring
  have h1X_unit : IsUnit (Iwasawa.evalPadicPowerSeries (1 + PowerSeries.X : Λ) α) := by
    rw [hev1X]
    exact (pseudoNull_isUnit_one_add_prime ℓ).pow (2 * m + 2)
  have _ : Module.Finite ℤ_[ℓ] (QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  obtain ⟨_, _, hfitQu, hfitOu, _, _, _, _⟩ :=
    pseudoNull_padic_unramified_baseChange_coinvariant_length_eq hunr hu m hXu_tors hXu_char
      h1X_unit.ne_zero
  have hsubZu : Subsingleton (QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) :=
    (brumerSinnott_dvr_subsingleton_of_isUnit_le_fittingIdeal h1X_unit hfitQu.ge).1
  have hlenOu :
      Module.length 𝒪
        (𝒪 ⊗[ℤ_[ℓ]] QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) = 0 :=
    (brumerSinnott_dvr_subsingleton_of_isUnit_le_fittingIdeal
      (h1X_unit.map (algebraMap ℤ_[ℓ] 𝒪)) hfitOu.ge).2.1
  exact ⟨hX₁_pnf, hlen₁Z, hlen₁O, hlen₂Z, hlen₂O, hsubZu, hlenOu⟩

/-- **Concrete Ground Instance $(\ell = 11, m = 2)$ ($2m + 2 = 6$, $10 \nmid 4, 5, 6$)**:
zero-hypothesis verification of `iwasawaDescIsRegularEvenTwist 11 2`, unconditional $H^0$
vanishing on $G_{\mathbb{Q}}$ for $r \in \{4, 5, 6\}$, exact valuation
$v_{11}((1 + 11)^6 - 1) = 1$, unramifiedness of $\mathcal{O}_{11} = \mathbb{Z}_{11}[i]$, and
exact coinvariant descent lengths $1, 2, 0$ on $\Lambda/(T)$, $\Lambda/(T^2)$, $\Lambda/(1 + T)$
over both $\mathbb{Z}_{11}$ and $\mathbb{Z}_{11}[i]$. -/
theorem iwasawaDesc_ground_ell11_m2 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
    let Λ := ℤ_[11]⟦X⟧
    let f := pseudoNullEvenTwistSeries (pseudoNullCanonicalPadicUnit 11) 2
    iwasawaDescIsRegularEvenTwist 11 2 ∧
      (∀ r ∈ ({(4 : ℤ), 5, 6} : Finset ℤ),
        Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
          (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) r)) ∧
        Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
          (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) r))) ∧
      IsDiscreteValuationRing.addVal ℤ_[11]
        (pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit 11) 2) = 1 ∧
      pseudoNullIsUnramifiedDvrExt 11 (BrumerSinnottGaussian 11) ∧
      Module.length ℤ_[11] (QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})) = 1 ∧
      Module.length (BrumerSinnottGaussian 11)
        (BrumerSinnottGaussian 11 ⊗[ℤ_[11]]
          QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})) = 1 ∧
      Module.length ℤ_[11] (QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2})) = 2 ∧
      Module.length (BrumerSinnottGaussian 11)
        (BrumerSinnottGaussian 11 ⊗[ℤ_[11]]
          QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2})) = 2 ∧
      Subsingleton (QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) ∧
      Module.length (BrumerSinnottGaussian 11)
        (BrumerSinnottGaussian 11 ⊗[ℤ_[11]]
          QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) = 0 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : IsDomain (BrumerSinnottGaussian 11) :=
    brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
    brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
  have hreg : iwasawaDescIsRegularEvenTwist 11 2 :=
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hH0 : ∀ r ∈ ({(4 : ℤ), 5, 6} : Finset ℤ),
      Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) r)) := by
    intro r hr
    obtain ⟨h1, h2, _, _⟩ := iwasawaDesc_H0_rat_regularEvenTwist_vanishing hreg
      (primesAboveSet ℚ 11) Set.Subset.rfl r (by simpa using hr)
    exact ⟨h1, h2⟩
  have hval : IsDiscreteValuationRing.addVal ℤ_[11]
      (pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit 11) 2) = 1 := by
    rw [(pseudoNull_canonicalEvenTwistPoint_spec 11 2).1]
    exact iwasawaDesc_addVal_one_add_prime_pow_sub_one (by norm_num)
  have hunr : pseudoNullIsUnramifiedDvrExt 11 (BrumerSinnottGaussian 11) :=
    iwasawaDesc_gaussian_isUnramified 11 (by norm_num)
  obtain ⟨_, h1Z, h1O, h2Z, h2O, huZ, huO⟩ :=
    iwasawaDesc_cyclic_quot_ground (ℓ := 11) (m := 2) (by norm_num) hunr
  exact ⟨hreg, hH0, hval, hunr, h1Z, h1O, h2Z, h2O, huZ, huO⟩

/-- **Concrete Ground Instance $(\ell = 19, m = 4)$ ($2m + 2 = 10$, $18 \nmid 8, 9, 10$)**:
zero-hypothesis verification of `iwasawaDescIsRegularEvenTwist 19 4`, unconditional $H^0$
vanishing on $G_{\mathbb{Q}}$ for $r \in \{8, 9, 10\}$, exact valuation
$v_{19}((1 + 19)^{10} - 1) = 1$, unramifiedness of $\mathcal{O}_{19} = \mathbb{Z}_{19}[i]$, and
exact coinvariant descent lengths $1, 2, 0$ on $\Lambda/(T)$, $\Lambda/(T^2)$, $\Lambda/(1 + T)$
over both $\mathbb{Z}_{19}$ and $\mathbb{Z}_{19}[i]$. -/
theorem iwasawaDesc_ground_ell19_m4 :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let _ : IsDomain (BrumerSinnottGaussian 19) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 19 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 19) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 19 % 4 = 3)
    let Λ := ℤ_[19]⟦X⟧
    let f := pseudoNullEvenTwistSeries (pseudoNullCanonicalPadicUnit 19) 4
    iwasawaDescIsRegularEvenTwist 19 4 ∧
      (∀ r ∈ ({(8 : ℤ), 9, 10} : Finset ℤ),
        Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
          (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 19 ℚ) r)) ∧
        Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
          (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 19 ℚ) r))) ∧
      IsDiscreteValuationRing.addVal ℤ_[19]
        (pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit 19) 4) = 1 ∧
      pseudoNullIsUnramifiedDvrExt 19 (BrumerSinnottGaussian 19) ∧
      Module.length ℤ_[19] (QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})) = 1 ∧
      Module.length (BrumerSinnottGaussian 19)
        (BrumerSinnottGaussian 19 ⊗[ℤ_[19]]
          QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)})) = 1 ∧
      Module.length ℤ_[19] (QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2})) = 2 ∧
      Module.length (BrumerSinnottGaussian 19)
        (BrumerSinnottGaussian 19 ⊗[ℤ_[19]]
          QuotSMulTop f (Λ ⧸ Ideal.span {(PowerSeries.X : Λ) ^ 2})) = 2 ∧
      Subsingleton (QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) ∧
      Module.length (BrumerSinnottGaussian 19)
        (BrumerSinnottGaussian 19 ⊗[ℤ_[19]]
          QuotSMulTop f (Λ ⧸ Ideal.span {(1 + PowerSeries.X : Λ)})) = 0 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  let _ : IsDomain (BrumerSinnottGaussian 19) :=
    brumerSinnott_gaussian_isDomain (by norm_num : 19 % 4 = 3)
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 19) :=
    brumerSinnott_gaussian_isDvr (by norm_num : 19 % 4 = 3)
  have hreg : iwasawaDescIsRegularEvenTwist 19 4 :=
    ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hH0 : ∀ r ∈ ({(8 : ℤ), 9, 10} : Finset ℤ),
      Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 19 ℚ) r)) ∧
      Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 19 ℚ) r)) := by
    intro r hr
    obtain ⟨h1, h2, _, _⟩ := iwasawaDesc_H0_rat_regularEvenTwist_vanishing hreg
      (primesAboveSet ℚ 19) Set.Subset.rfl r (by simpa using hr)
    exact ⟨h1, h2⟩
  have hval : IsDiscreteValuationRing.addVal ℤ_[19]
      (pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit 19) 4) = 1 := by
    rw [(pseudoNull_canonicalEvenTwistPoint_spec 19 4).1]
    exact iwasawaDesc_addVal_one_add_prime_pow_sub_one (by norm_num)
  have hunr : pseudoNullIsUnramifiedDvrExt 19 (BrumerSinnottGaussian 19) :=
    iwasawaDesc_gaussian_isUnramified 19 (by norm_num)
  obtain ⟨_, h1Z, h1O, h2Z, h2O, huZ, huO⟩ :=
    iwasawaDesc_cyclic_quot_ground (ℓ := 19) (m := 4) (by norm_num) hunr
  exact ⟨hreg, hH0, hval, hunr, h1Z, h1O, h2Z, h2O, huZ, huO⟩

end GroundInstances

/-! ### 5. Sharpness Counterexamples (Pseudo-Null Submodule & $H^0$-Pole / Trivial-Zero Failure) -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample 1 (Nontrivial Pseudo-Null Submodule Breaks Descent Length Bound)**:
at $(\ell = 11, m = 2)$, $M_{\mathrm{bad}} = (\Lambda / (T)) \times (\Lambda / (11, T))$ has
$\mathrm{char}_\Lambda(M_{\mathrm{bad}}) = (T)$ with $v_{11}(\mathrm{ev}_f(T)) = 1$, yet:
1. $M_{\mathrm{bad}}$ is NOT pseudo-null-free, has $\mathrm{Fitt}_0 < \mathrm{char}$, and
   $\mathrm{Ext}^2_\Lambda(M_{\mathrm{bad}}, \Lambda) \ne 0$;
2. $\mathrm{length}_{\mathbb{Z}_{11}}(M_{\mathrm{bad}} / f(T) M_{\mathrm{bad}}) = 2 > 1 =
   v_{11}(\mathrm{ev}_f(\mathrm{char}(M_{\mathrm{bad}})))$. -/
theorem iwasawaDesc_sharpness_pseudoNull_failure :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Λ := ℤ_[11]⟦X⟧
    let f := pseudoNullEvenTwistSeries (pseudoNullCanonicalPadicUnit 11) 2
    let M_bad := (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ×
      (Λ ⧸ Ideal.span {PowerSeries.C ((11 : ℕ) : ℤ_[11]), (PowerSeries.X : Λ)})
    TauCeti.Iwasawa.charIdeal Λ M_bad = Ideal.span {(PowerSeries.X : Λ)} ∧
      ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M_bad ∧
      TauCeti.fittingIdeal Λ M_bad 0 < TauCeti.Iwasawa.charIdeal Λ M_bad ∧
      ¬ Subsingleton (Ext (ModuleCat.of Λ M_bad) (ModuleCat.of Λ Λ) 2) ∧
      Module.length ℤ_[11] (QuotSMulTop f M_bad) = 2 ∧
      IsDiscreteValuationRing.addVal ℤ_[11]
          (Iwasawa.evalPadicPowerSeries (PowerSeries.X : Λ)
            (pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit 11) 2)) <
        Module.length ℤ_[11] (QuotSMulTop f M_bad) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Λ := ℤ_[11]⟦X⟧
  let u := pseudoNullCanonicalPadicUnit 11
  let α := pseudoNullEvenTwistPoint u 2
  let f := pseudoNullEvenTwistSeries u 2
  obtain ⟨hform, hα, _, hα_ne⟩ := pseudoNull_canonicalEvenTwistPoint_spec 11 2
  have hu : ‖(((u : ℤ_[11]) - 1 : ℤ_[11]) : ℚ_[11])‖ < 1 := by
    have hval : (u : ℤ_[11]) = 1 + ((11 : ℕ) : ℤ_[11]) :=
      IsUnit.unit_spec (pseudoNull_isUnit_one_add_prime 11)
    have hsub : (u : ℤ_[11]) - 1 = ((11 : ℕ) : ℤ_[11]) := by rw [hval]; ring
    have hnorm : ‖((u : ℤ_[11]) - 1 : ℤ_[11])‖ < 1 := by
      rw [hsub, PadicInt.norm_lt_one_iff_dvd]
    rwa [← PadicInt.norm_def]
  have hX_ne : (PowerSeries.X : Λ) ≠ 0 := PowerSeries.X_ne_zero
  have _ : TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) :=
    isPseudoNullFree_quotient_span_singleton hX_ne
  have hX₁_tors : Module.IsTorsion Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hX_ne)
  have hX₁_char : TauCeti.Iwasawa.charIdeal Λ (Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) =
      Ideal.span {(PowerSeries.X : Λ)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hX_ne
  have hevX : Iwasawa.evalPadicPowerSeries (PowerSeries.X : Λ) α = α :=
    iwasawaDesc_evalPadic_X hα
  have hvalα : IsDiscreteValuationRing.addVal ℤ_[11] α = 1 := by
    rw [show α = (1 + (11 : ℤ_[11])) ^ 6 - 1 from hform]
    exact iwasawaDesc_addVal_one_add_prime_pow_sub_one (by norm_num)
  obtain ⟨hcharM, hnot_pnf, hfit_lt, hlenM, hstrict⟩ :=
    pseudoNull_nonPseudoNullFree_strict_length_jump hu 2 hX₁_tors hX₁_char (by rwa [hevX])
  have hlen2 : Module.length ℤ_[11] (QuotSMulTop f
      ((Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ×
        (Λ ⧸ Ideal.span
          {PowerSeries.C ((11 : ℕ) : ℤ_[11]), (PowerSeries.X : Λ)}))) = 2 := by
    rw [hlenM, hevX, hvalα]
    rfl
  have hnot_ext2 : ¬ Subsingleton (Ext
      (ModuleCat.of Λ ((Λ ⧸ Ideal.span {(PowerSeries.X : Λ)}) ×
        (Λ ⧸ Ideal.span {PowerSeries.C ((11 : ℕ) : ℤ_[11]), (PowerSeries.X : Λ)})))
      (ModuleCat.of Λ Λ) 2) :=
    mt greenbergBase_ext_two_subsingleton_iff_isPseudoNullFree.mp hnot_pnf
  exact ⟨hcharM, hnot_pnf, hfit_lt, hnot_ext2, hlen2, hstrict⟩

/-- **Sharpness Counterexample 2 ($H^0$-Pole and Trivial-Zero Failures)**:
demonstrates all three failure modes when regularity, oddness, or coprimality is dropped:
1. **Mod-$\ell$ cyclotomic $H^0$ pole at $(\ell = 11, m = 4)$**: here $2m + 2 = 10 = 11 - 1$, so
   `¬ iwasawaDescIsRegularEvenTwist 11 4`, and $[1/11]$ spans a nonzero $G_{\mathbb{Q}}$-invariant
   in $H^0(G_{\mathbb{Q}}, (\mathbb{Q}_{11} / \mathbb{Z}_{11})(10))$
   (`¬ Subsingleton`);
2. **Trivial-character $H^0$ pole ($r = 0$)**: $H^0(G_{\mathbb{Q}}, \mathbb{Z}_{11}(0))$ is
   infinite and $H^0(G_{\mathbb{Q}}, (\mathbb{Q}_{11} / \mathbb{Z}_{11})(0))$ is nontrivial;
3. **Trivial-zero failure ($\mathrm{ev}_f(L_p) = 0$)**: for $X_{\mathrm{triv}} = \Lambda / (f)$ at
   $(\ell = 11, m = 2)$, $X_{\mathrm{triv}}$ is pseudo-null-free with
   $\mathrm{char}(X_{\mathrm{triv}}) = (f)$, yet $\mathrm{ev}_f(f) = 0$ and
   $\mathrm{length}_{\mathbb{Z}_{11}}(X_{\mathrm{triv}} / f X_{\mathrm{triv}}) = \top$. -/
theorem iwasawaDesc_sharpness_h0_pole_failure :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Λ := ℤ_[11]⟦X⟧
    let f := pseudoNullEvenTwistSeries (pseudoNullCanonicalPadicUnit 11) 2
    ¬ iwasawaDescIsRegularEvenTwist 11 4 ∧
      ¬ Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 10)) ∧
      Infinite (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0)) ∧
      ¬ Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
        (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0)) ∧
      TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {f}) ∧
      Iwasawa.evalPadicPowerSeries f
        (pseudoNullEvenTwistPoint (pseudoNullCanonicalPadicUnit 11) 2) = 0 ∧
      Module.length ℤ_[11] (QuotSMulTop f (Λ ⧸ Ideal.span {f})) = ⊤ := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Λ := ℤ_[11]⟦X⟧
  let u := pseudoNullCanonicalPadicUnit 11
  let α := pseudoNullEvenTwistPoint u 2
  let f := pseudoNullEvenTwistSeries u 2
  -- 1. Regularity fails at (11, 4) because 10 ∣ 10.
  have hnot_reg : ¬ iwasawaDescIsRegularEvenTwist 11 4 := fun h ↦
    h.2.2.2.2.2 ⟨1, by norm_num⟩
  -- Nonzero class [1/11] in H^0(G_ℚ, (ℚ_11 / ℤ_11)(10)).
  let q11 : ℚ_[11] := (((11 : ℕ) : ℚ_[11]))⁻¹
  have hq11_not_mem : q11 ∉ Submodule.span ℤ_[11] {(1 : ℚ_[11])} := by
    intro hmem
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hmem
    have hz' : (z : ℚ_[11]) = q11 := by
      change (z : ℚ_[11]) * 1 = q11 at hz
      rwa [mul_one] at hz
    have hnorm_le : ‖q11‖ ≤ 1 := by
      rw [← hz']
      exact z.norm_le_one
    have hnorm_q : ‖q11‖ = 11 := by
      dsimp only [q11]
      rw [norm_inv, Padic.norm_p, Nat.cast_ofNat, inv_inv]
    linarith
  let x10 : DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 10 :=
    ⟨Submodule.Quotient.mk q11⟩
  have hx10_ne : x10 ≠ 0 := fun h0 ↦
    hq11_not_mem ((Submodule.Quotient.mk_eq_zero _).mp (congrArg DivisiblePadicTateTwist.val h0))
  have hx10_mem : x10 ∈ TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
      (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 10) := by
    rw [FixedPoints.mem_addSubgroup]
    intro σ
    apply DivisiblePadicTateTwist.ext
    change (((TauCeti.continuousLocalCyclotomicCharacter 11 ℚ σ ^ (10 : ℤ) : ℤ_[11]ˣ) :
        ℤ_[11])) • (Submodule.Quotient.mk q11 : PadicQuotientZ 11) =
      Submodule.Quotient.mk q11
    let w : ℤ_[11]ˣ := TauCeti.continuousLocalCyclotomicCharacter 11 ℚ σ
    have hw_pow : (((w ^ (10 : ℤ) : ℤ_[11]ˣ) : ℤ_[11])) = (w : ℤ_[11]) ^ (10 : ℕ) := by
      change (((w ^ (10 : ℕ) : ℤ_[11]ˣ) : ℤ_[11])) = (w : ℤ_[11]) ^ (10 : ℕ)
      exact Units.val_pow_eq_pow_val w 10
    rw [show TauCeti.continuousLocalCyclotomicCharacter 11 ℚ σ = w from rfl, hw_pow]
    have hmod_ne : PadicInt.toZMod (w : ℤ_[11]) ≠ 0 :=
      (iwasawaDesc_isUnit_iff_toZMod_ne_zero _).mp w.isUnit
    have hfermat : PadicInt.toZMod ((w : ℤ_[11]) ^ 10 - 1) = 0 := by
      rw [map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hmod_ne, sub_self]
    obtain ⟨c, hc⟩ := (iwasawaDesc_toZMod_eq_zero_iff _).mp hfermat
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have hdiff : ((w : ℤ_[11]) ^ 10) • q11 - q11 = c • (1 : ℚ_[11]) := by
      have hsub_smul : ((w : ℤ_[11]) ^ 10) • q11 - q11 = ((w : ℤ_[11]) ^ 10 - 1) • q11 := by
        rw [sub_smul, one_smul]
      rw [hsub_smul, hc]
      change ((((11 : ℕ) : ℤ_[11]) * c : ℤ_[11]) : ℚ_[11]) *
          (((11 : ℕ) : ℚ_[11]))⁻¹ =
        (c : ℚ_[11]) * 1
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, mul_comm ((11 : ℕ) : ℚ_[11]), mul_assoc,
        mul_inv_cancel₀ (by norm_num : ((11 : ℕ) : ℚ_[11]) ≠ 0)]
    rw [hdiff]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hnot_sub10 : ¬ Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
      (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 10)) :=
    fun h ↦ hx10_ne (congrArg Subtype.val (@Subsingleton.elim _ h ⟨x10, hx10_mem⟩ 0))
  -- 2. Trivial character (r = 0): infinite H^0 on ℤ_11(0) and nonzero H^0 on (ℚ_11/ℤ_11)(0).
  have htriv_int : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (x : PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0), σ • x = x := by
    intro σ x
    apply PadicTateTwist.ext
    simp
  have hH0_0_inf : Infinite (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
      (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0)) := by
    refine Infinite.of_injective (fun n : ℕ ↦
        (⟨⟨(n : ℤ_[11])⟩,
          (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ ↦ htriv_int σ _⟩ :
          TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
            (PadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0)))
      fun m n hmn ↦ ?_
    have hval : (m : ℤ_[11]) = (n : ℤ_[11]) :=
      congrArg (fun z ↦ z.1.val) hmn
    exact Nat.cast_injective hval
  have htriv_div : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (x : DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0),
      σ • x = x := by
    intro σ x
    apply DivisiblePadicTateTwist.ext
    simp
  let x0 : DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0 :=
    ⟨Submodule.Quotient.mk q11⟩
  have hx0_ne : x0 ≠ 0 := fun h0 ↦
    hq11_not_mem ((Submodule.Quotient.mk_eq_zero _).mp (congrArg DivisiblePadicTateTwist.val h0))
  have hx0_mem : x0 ∈ TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
      (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0) :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ ↦ htriv_div σ x0
  have hnot_sub0 : ¬ Subsingleton (TauCeti.ContCohomology.H0 (Field.absoluteGaloisGroup ℚ)
      (DivisiblePadicTateTwist (TauCeti.continuousLocalCyclotomicCharacter 11 ℚ) 0)) :=
    fun h ↦ hx0_ne (congrArg Subtype.val (@Subsingleton.elim _ h ⟨x0, hx0_mem⟩ 0))
  -- 3. Trivial-zero sharpness: X_triv = Λ / (f) has ev_f(f) = 0 and infinite coinvariant length.
  obtain ⟨_, hα, _, _⟩ := pseudoNull_canonicalEvenTwistPoint_spec 11 2
  have hf_ne : f ≠ 0 := by
    have hu_mem : (u : ℤ_[11]) - 1 ∈ maximalIdeal ℤ_[11] := by
      have hval : (u : ℤ_[11]) = 1 + (11 : ℤ_[11]) :=
        IsUnit.unit_spec (pseudoNull_isUnit_one_add_prime 11)
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, hval]
      exact ⟨1, by ring⟩
    exact (pseudoNull_evenTwistPoly_distinguished hu_mem 2).2.2.2.1
  have htriv_pnf : TauCeti.Iwasawa.IsPseudoNullFree Λ (Λ ⧸ Ideal.span {f}) :=
    isPseudoNullFree_quotient_span_singleton hf_ne
  have hev_f0 : Iwasawa.evalPadicPowerSeries f α = 0 := by
    rw [← evalPadicRingHom_apply α hα, ← RingHom.mem_ker, ker_evalPadicRingHom α hα]
    exact Ideal.mem_span_singleton_self _
  have hf_kill : f • (⊤ : Submodule Λ (Λ ⧸ Ideal.span {f})) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (f * h) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right h _ (Ideal.mem_span_singleton_self f))
  have hlen_top : Module.length ℤ_[11] (QuotSMulTop f (Λ ⧸ Ideal.span {f})) = ⊤ := by
    rw [((Submodule.quotEquivOfEqBot _ hf_kill).restrictScalars ℤ_[11]).length_eq]
    have hsurj_ev : Function.Surjective (evalPadicRingHom α hα) := fun r ↦
      ⟨PowerSeries.C r, by rw [evalPadicRingHom_apply, Iwasawa.evalPadicPowerSeries_C]⟩
    let evLin : Λ →ₗ[ℤ_[11]] ℤ_[11] :=
      { toFun := evalPadicRingHom α hα
        map_add' := map_add _
        map_smul' := fun r g ↦ by
          rw [← algebraMap_smul Λ r g, PowerSeries.algebraMap_eq, smul_eq_mul, map_mul,
            evalPadicRingHom_apply, Iwasawa.evalPadicPowerSeries_C, RingHom.id_apply, smul_eq_mul] }
    have hker_ev : LinearMap.ker evLin = (Ideal.span {f}).restrictScalars ℤ_[11] := by
      ext g
      change evalPadicRingHom α hα g = 0 ↔ g ∈ Ideal.span {f}
      rw [← RingHom.mem_ker, ker_evalPadicRingHom α hα]
      rfl
    let eZ : (Λ ⧸ Ideal.span {f}) ≃ₗ[ℤ_[11]] ℤ_[11] :=
      (Submodule.Quotient.restrictScalarsEquiv ℤ_[11] _).symm.trans
        ((Submodule.quotEquivOfEq _ _ hker_ev.symm).trans
          (LinearMap.quotKerEquivOfSurjective evLin hsurj_ev))
    rw [eZ.length_eq]
    by_contra hne
    let k : ℕ := ENat.toNat (Module.length ℤ_[11] ℤ_[11]) + 1
    have hle : Module.length ℤ_[11] (ℤ_[11] ⧸ maximalIdeal ℤ_[11] ^ k) ≤
        Module.length ℤ_[11] ℤ_[11] :=
      Module.length_le_of_surjective (maximalIdeal ℤ_[11] ^ k).mkQ (Submodule.mkQ_surjective _)
    rw [dvr_length_quot_maximalIdeal_pow ℤ_[11] ℤ_[11] k, dvr_length_quot_maximalIdeal ℤ_[11],
      mul_one, ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
    omega
  exact ⟨hnot_reg, hnot_sub10, hH0_0_inf, hnot_sub0, htriv_pnf, hev_f0, hlen_top⟩

end SharpnessCounterexamples

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
