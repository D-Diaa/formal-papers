module

public import PaperLib.NumberTheory.EtaleCohomology.SouleChernSurjectivity.HigherTwistFiniteness
public import PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist.CyclotomicTateCohomology
public import PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist.VoronoiSteinbergPairing
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CohomologySynthesis
public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# Iwasawa $\Lambda$-Module Twist Coinvariant Finiteness and Odd-Prime Étale $H^2(\mathbb{Z}_p(j))$

Following J. Coates and S. Lichtenbaum (*Ann. of Math.* (2) **98** (1973), 498–550, §2 and
Theorem 2.4), J. Tate (*Invent. Math.* **36** (1976), 257–274, §2), and C. Soulé (*Invent. Math.*
**55** (1979), 251–295, §§II–III, Theorems 1 and 5), this module establishes under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Non-vanishing of $1 - \gamma \chi_{\mathrm{cyc}}^j(\gamma)$ in $\mathbb{Q}_p$ for odd primes
   $p \ne 2$ and weights $j \ge 2$**:
   Because $\Gamma = 1 + p\mathbb{Z}_p$ is torsion-free for every odd prime $p \ne 2$, every
   nontrivial principal unit $u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$ and weight $j \ge 2$
   satisfy $1 - u^j \ne 0$ in $\mathbb{Q}_p$ (`one_sub_principalUnit_pow_ne_zero_padic`) and more
   generally $1 - \zeta u^j \ne 0$ in $\mathbb{Q}_p$ for every finite-order eigenvalue $\zeta \in
   \mathbb{Q}_p$ with $\zeta^m = 1$, $m \ge 1$
   (`one_sub_torsionEigenvalue_mul_principalUnit_pow_ne_zero_padic`), implying non-vanishing of
   `evalAtMaximalIdeal` on every linear Iwasawa factor $(1 + X) - \zeta$
   (`padic_eval_cyclotomicEigenvalueSeries_ne_zero_of_oddPrime`).
2. **Iwasawa $\Lambda$-module torsion coinvariant finiteness and uniform mod-$p^n$ bounds**:
   Whenever a finitely generated torsion $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ has
   characteristic series $F$ whose twisted evaluation at $u^{-j} - 1$ is nonzero in $\mathbb{Q}_p$
   ($j \ge 2$), both $M / \theta_{u^j} M$ and $M[\theta_{u^j}]$ are finite and all finite-level
   quotients $(M / \theta_{u^j} M) / p^n$ are uniformly bounded by $\#(M / \theta_{u^j} M)$
   (`finite_and_modPow_bdd_of_padic_eval_ne_zero`), while the set of exceptional weights $j \ge 2$
   has cardinality at most $\lambda_{\mathbb{Z}_p}(M)$
   (`finite_positiveWeightExceptionalSet_of_oddPrime`).
3. **Odd-prime étale cohomology finiteness $H^2_{\mathrm{\'et}}(\mathcal{O}_F[1/p],
   \mathbb{Z}_p(j))$ ($j \ge 2$)**:
   Combining `oddPrime_cyclotomicTower_h2_bound`, `finite_and_modPow_bdd_of_padic_eval_ne_zero`,
   Tate's Milnor-sequence comparison `padicCohomologySuccLimEquiv`, and Soulé's Bockstein criterion
   `soule_finite_padicModule_of_bockstein_exact`, we prove finiteness and explicit Coates–Soulé
   cardinality bounds both for canonical continuous cohomology
   $H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^j))$ (`oddPrime_finite_padicTateCohomology_two`), for
   Bockstein-compatible finitely generated $\mathbb{Z}_p$-modules
   (`oddPrime_finite_bocksteinPadicModule_of_iwasawa`), and over the maximal $S_p$-ramified
   number-field Galois group $G_{F, S_p} = \pi_1^{\mathrm{\'et}}(\mathrm{Spec}\,\mathcal{O}_F[1/p])$
   (`oddPrime_finite_etaleCohomology_two_awayFromPrime`).
4. **Unconditional $\mathbb{Z}_p^2$ profinite witness, general-rank resolvent lattices, and
   dyadic/weight-$0$ sharpness**:
   Unconditional finiteness and order-$\le p$ bound for
   $H^2_{\mathrm{cont}}(\mathbb{Z}_p \times \mathbb{Z}_p, \mathbb{Z}_p(\chi^2))$ at odd $p \ne 2$,
   general-rank pure-data resolvent lattices `IwasawaTwistedLattice`, closed ground realizations in
   ranks $2$ and $3$, and dyadic $p = 2, j = 2$ vanishing sharpness $1 - (-1)^2 = 0$.

## Main declarations

* `Iwasawa.OddPrimeEtaleTwist.one_sub_principalUnit_pow_ne_zero_padic`,
  `Iwasawa.OddPrimeEtaleTwist.one_sub_torsionEigenvalue_mul_principalUnit_pow_ne_zero_padic`,
  `Iwasawa.OddPrimeEtaleTwist.cyclotomicEigenvalueSeries`,
  `Iwasawa.OddPrimeEtaleTwist.padic_eval_cyclotomicEigenvalueSeries_ne_zero_of_oddPrime`.
* `Iwasawa.OddPrimeEtaleTwist.finite_and_modPow_bdd_of_padic_eval_ne_zero`,
  `Iwasawa.OddPrimeEtaleTwist.positiveWeightExceptionalSet`,
  `Iwasawa.OddPrimeEtaleTwist.finite_positiveWeightExceptionalSet_of_oddPrime`.
* `Iwasawa.OddPrimeEtaleTwist.cyclotomicH1_nonempty_equiv_towerObj`,
  `Iwasawa.OddPrimeEtaleTwist.cyclotomicH2_nonempty_equiv_towerObj`,
  `Iwasawa.OddPrimeEtaleTwist.oddPrime_finite_padicTateCohomology_two`,
  `Iwasawa.OddPrimeEtaleTwist.oddPrime_finite_bocksteinPadicModule_of_iwasawa`,
  `Iwasawa.OddPrimeEtaleTwist.primesAbovePrime`,
  `Iwasawa.OddPrimeEtaleTwist.maxUnramifiedOutsideField`,
  `Iwasawa.OddPrimeEtaleTwist.etaleGaloisGroupAwayFrom`,
  `Iwasawa.OddPrimeEtaleTwist.oddPrime_finite_etaleCohomology_two_awayFromPrime`.
* `Iwasawa.OddPrimeEtaleTwist.padicAbelian_finite_h2_padic_weight_two`,
  `Iwasawa.OddPrimeEtaleTwist.IwasawaTwistedLattice`,
  `Iwasawa.OddPrimeEtaleTwist.IsAdmissibleIwasawaTwist`,
  `Iwasawa.OddPrimeEtaleTwist.threeAdicWeightTwoTwistedLattice`,
  `Iwasawa.OddPrimeEtaleTwist.fiveAdicWeightThreeTwistedLattice`,
  `Iwasawa.OddPrimeEtaleTwist.admissible_ground_iwasawaTwistedLattices`,
  `Iwasawa.OddPrimeEtaleTwist.dyadic_even_weight_vanishing_sharpness`.
-/

public section

noncomputable section

open CategoryTheory Opposite Function Submodule IsLocalRing PowerSeries
open IsDedekindDomain NumberField
open TauCeti TauCeti.ContCohomology
open PaperLib.Iwasawa.ProcyclicBase PaperLib.Iwasawa.ProcyclicDescent
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist PaperLib.Iwasawa.TateTwistTower
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.Iwasawa.CohomologySynthesis
open PaperLib.EtaleCohomology.SouleChernSurjectivity
open scoped NumberField Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist

universe u

/-! ### 1. Non-Vanishing of $1 - \gamma \chi_{\mathrm{cyc}}^j(\gamma)$ in $\mathbb{Q}_p$ -/

section NonVanishingInPadicField

/-- **Odd-prime non-vanishing of $1 - u^j$ in $\mathbb{Q}_p$**: for every odd prime $p \ne 2$,
weight $j \ge 2$, and nontrivial principal unit $u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$,
$1 - u^j \ne 0$ in $\mathbb{Q}_p$ (`\label{thm:opet-itf-padic-nonvanishing}`). -/
theorem one_sub_principalUnit_pow_ne_zero_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j : ℕ} (hj : 2 ≤ j) {u : ℤ_[p]ˣ} (hu : u ∈ unitsPrincipal p 1) (hu1 : u ≠ 1) :
    (1 : ℚ_[p]) - (((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  intro h0
  have hcoe_eq : (((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((1 : ℤ_[p]) : ℚ_[p]) := by
    simpa [PadicInt.coe_one] using (sub_eq_zero.mp h0).symm
  have hval_eq : ((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Subtype.val_injective hcoe_eq
  have hpow1 : u ^ j = 1 := Units.ext hval_eq
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨j, by omega, hpow1⟩
  exact not_isOfFinOrder_of_mem_unitsPrincipal (p := p) (f := 1) one_pos
    (fun h2 ↦ absurd h2 hp2) hu hu1 hfin

/-- **Odd-prime non-vanishing of $1 - \zeta u^j$ in $\mathbb{Q}_p$ for torsion eigenvalues**: for
every odd prime $p \ne 2$, weight $j \ge 2$, nontrivial principal unit
$u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$, and root of unity $\zeta \in \mathbb{Q}_p$ ($\zeta^m =
1$ with $1 \le m$, representing a finite-order $\gamma$-eigenvalue), $1 - \zeta u^j \ne 0$ in
$\mathbb{Q}_p$ (`\label{thm:opet-itf-padic-nonvanishing}`). -/
theorem one_sub_torsionEigenvalue_mul_principalUnit_pow_ne_zero_padic {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {j : ℕ} (hj : 2 ≤ j) {u : ℤ_[p]ˣ} (hu : u ∈ unitsPrincipal p 1) (hu1 : u ≠ 1)
    {ζ : ℚ_[p]} {m : ℕ} (hm : 1 ≤ m) (hζ : ζ ^ m = 1) :
    (1 : ℚ_[p]) - ζ * (((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  intro h0
  have hprod1 : ζ * (((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hpow_m : (ζ * (((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) ^ m = 1 := by
    rw [hprod1, one_pow]
  rw [mul_pow, hζ, one_mul] at hpow_m
  have hcoe_pow :
      ((((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) ^ m =
        (((u ^ (j * m) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    rw [← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, ← pow_mul]
  rw [hcoe_pow] at hpow_m
  have hjm : 2 ≤ j * m := by nlinarith
  exact one_sub_principalUnit_pow_ne_zero_padic hp2 hjm hu hu1 (by rw [hpow_m, sub_self])

/-- Linear Iwasawa eigenvalue series $(1 + X) - \zeta \in \mathbb{Z}_p\llbracket X \rrbracket$
associated to $\zeta \in \mathbb{Z}_p$ (`\label{thm:opet-itf-padic-nonvanishing}`). -/
@[expose]
def cyclotomicEigenvalueSeries {p : ℕ} [Fact p.Prime] (ζ : ℤ_[p]) : ℤ_[p]⟦X⟧ :=
  (1 + X) - PowerSeries.C ζ

/-- Evaluation of `cyclotomicEigenvalueSeries ζ` at $c \in \mathfrak{m}_{\mathbb{Z}_p}$ equals
$1 + c - \zeta$ (`\label{thm:opet-itf-padic-nonvanishing}`). -/
@[scoped simp]
theorem evalAtMaximalIdeal_cyclotomicEigenvalueSeries {p : ℕ} [Fact p.Prime] (ζ : ℤ_[p])
    {c : ℤ_[p]} (hc : c ∈ maximalIdeal ℤ_[p]) :
    evalAtMaximalIdeal hc (cyclotomicEigenvalueSeries ζ) = 1 + c - ζ := by
  simp [cyclotomicEigenvalueSeries]

/-- Non-vanishing in $\mathbb{Q}_p$ of `evalAtMaximalIdeal` on `cyclotomicEigenvalueSeries ζ` at
$u^{-j} - 1$ for any odd prime $p \ne 2$, weight $j \ge 2$, nontrivial $u \in 1 + p\mathbb{Z}_p$,
and root of unity $\zeta \in \mathbb{Z}_p$ ($\zeta^m = 1$, $m \ge 1$)
(`\label{thm:opet-itf-padic-nonvanishing}`). -/
theorem padic_eval_cyclotomicEigenvalueSeries_ne_zero_of_oddPrime {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {j : ℕ} (hj : 2 ≤ j) {u : principalUnits ℤ_[p]} (hu1 : u ≠ 1)
    {ζ : ℤ_[p]} {m : ℕ} (hm : 1 ≤ m) (hζ : ζ ^ m = 1) :
    ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ))))
        (cyclotomicEigenvalueSeries ζ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  intro h0
  have hev0 : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ))))
      (cyclotomicEigenvalueSeries ζ) = 0 :=
    Subtype.val_injective h0
  rw [evalAtMaximalIdeal_cyclotomicEigenvalueSeries] at hev0
  have huz : (((u ^ (-(j : ℤ)) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]) = ζ := by
    linear_combination hev0
  have hu_mem : (u : ℤ_[p]ˣ) ∈ unitsPrincipal p 1 :=
    principalUnits_padicInt_eq p ▸ u.2
  have hu_ne : (u : ℤ_[p]ˣ) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
  have hu_inf : ¬ IsOfFinOrder (u : ℤ_[p]ˣ) :=
    not_isOfFinOrder_of_mem_unitsPrincipal (p := p) (f := 1) one_pos
      (fun h2 ↦ absurd h2 hp2) hu_mem hu_ne
  have hpow1 : ((u : ℤ_[p]ˣ) ^ (-(j : ℤ))) ^ m = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hcoe : (((u : ℤ_[p]ˣ) ^ (-(j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) = ζ := by
      simpa [Subgroup.coe_zpow] using huz
    rw [hcoe, hζ]
  rw [← zpow_natCast, ← zpow_mul] at hpow1
  have hexp_ne : -(j : ℤ) * (m : ℤ) ≠ 0 := by
    have hj_pos : (0 : ℤ) < (j : ℤ) := by omega
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    nlinarith
  exact hu_inf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨-(j : ℤ) * (m : ℤ), hexp_ne, hpow1⟩)

end NonVanishingInPadicField

/-! ### 2. Iwasawa $\Lambda$-Module Torsion Coinvariant Finiteness & Mod-$p^n$ Bounds -/

section LambdaCoinvariantFiniteness

/-- **Iwasawa $\Lambda$-module twisted coinvariant finiteness from $\mathbb{Q}_p$-nonvanishing**:
for any prime $p$, principal unit $u \in \mathrm{principalUnits}\ \mathbb{Z}_p$, weight $j \ge 2$,
and finitely generated torsion $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with characteristic
series $F$ satisfying $(F(u^{-j} - 1) : \mathbb{Q}_p) \ne 0$, both $M / \theta_{u^j} M$ and
$M[\theta_{u^j}]$ are finite and every mod-$p^n$ quotient $(M / \theta_{u^j} M) / p^n$ has
cardinality at most $\#(M / \theta_{u^j} M)$ (`\label{thm:opet-itf-lambda-coinv}`). -/
theorem finite_and_modPow_bdd_of_padic_eval_ne_zero {p : ℕ} [Fact p.Prime]
    (u : principalUnits ℤ_[p]) {j : ℕ} (hj : 2 ≤ j)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {F : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {F})
    (hneQ : ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) F : ℤ_[p]) :
      ℚ_[p]) ≠ 0) :
    let θ := twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    j ≠ 0 ∧
      Finite (QuotSMulTop θ M) ∧
      Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ M θ) ∧
      ∀ n : ℕ, Nat.card (ModPowTwistedCoinvariants u (j : ℤ) M n) ≤
        Nat.card (QuotSMulTop θ M) := by
  intro θ
  dsimp only [θ]
  have hj0 : j ≠ 0 := by omega
  have hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) F ≠ 0 :=
    fun h0 ↦ hneQ (by rw [h0, PadicInt.coe_zero])
  have htfae := tfae_coates_lichtenbaum_finiteness u (j : ℤ) hM hchar
  have hFinQuot :
      Finite (QuotSMulTop (twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))
        M) :=
    (htfae.out 1 6).mp hne
  have hFinTors :
      Finite (Submodule.torsionBy ℤ_[p]⟦X⟧ M
        (twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))) :=
    (htfae.out 1 5).mp hne
  let ftQ :
      Fintype (QuotSMulTop (twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p]))
        M) :=
    @Fintype.ofFinite _ hFinQuot
  have hBdd : ∀ n : ℕ,
      Nat.card (ModPowTwistedCoinvariants u (j : ℤ) M n) ≤
        Nat.card (QuotSMulTop
          (twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M) :=
    fun n ↦ Nat.card_le_card_of_surjective _ (Submodule.mkQ_surjective _)
  exact ⟨hj0, hFinQuot, hFinTors, hBdd⟩

/-- Set of positive integer weights $j \ge 2$ at which the twisted Iwasawa coinvariant quotient
$M / \theta_{u^j} M$ fails to be finite (`\label{thm:opet-itf-lambda-coinv}`). -/
@[expose]
def positiveWeightExceptionalSet {p : ℕ} [Fact p.Prime] (u : principalUnits ℤ_[p])
    (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] : Set ℕ :=
  {j : ℕ | 2 ≤ j ∧
    ¬ Finite (QuotSMulTop
      (twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M)}

/-- **Finiteness and $\lambda$-invariant bound for exceptional weights $j \ge 2$** at any odd prime
$p \ne 2$ and nontrivial principal unit $u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$
(`\label{thm:opet-itf-lambda-coinv}`). -/
theorem finite_positiveWeightExceptionalSet_of_oddPrime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : principalUnits ℤ_[p]} (hu1 : u ≠ 1) {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    (positiveWeightExceptionalSet u M).Finite ∧
      (positiveWeightExceptionalSet u M).ncard ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := by
  obtain ⟨hFinZ, hLeZ⟩ := padicInt_finite_exceptionalTwistSet hp2 hu1 hM
  have hMaps : Set.MapsTo (Int.ofNat : ℕ → ℤ) (positiveWeightExceptionalSet u M)
      (exceptionalTwistSet u M) :=
    fun j hj ↦ hj.2
  have hInj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun _ _ h ↦ Int.ofNat.inj h
  have hFinN : (positiveWeightExceptionalSet u M).Finite :=
    hFinZ.preimage (hInj.injOn) |>.subset hMaps
  have hCardLe : (positiveWeightExceptionalSet u M).ncard ≤ (exceptionalTwistSet u M).ncard :=
    Set.ncard_le_ncard_of_injOn (Int.ofNat : ℕ → ℤ) hMaps hInj.injOn hFinZ
  exact ⟨hFinN, hCardLe.trans hLeZ⟩

end LambdaCoinvariantFiniteness

/-! ### 3. Odd-Prime Étale Cohomology Finiteness $H^2_{\mathrm{\'et}}(\mathcal{O}_F[1/p],
\mathbb{Z}_p(j))$ -/

section OddPrimeEtaleSynthesis

/-- Degree-$1$ comparison between explicit $H^1(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ and level
$n$ of `tateCohomologyTower χ r 1` (`\label{thm:opet-itf-padic-h2-finiteness}`). -/
theorem cyclotomicH1_nonempty_equiv_towerObj {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    Nonempty (H1 G (cyclotomicZModTwist χ r n) ≃+ ((tateCohomologyTower χ r 1).obj (op n))) := by
  let := ModPowTateTwist.instAddCommGroup χ r n
  let := ModPowTateTwist.instTopologicalSpace χ r n
  let := ModPowTateTwist.instDiscreteTopology χ r n
  let := ModPowTateTwist.instIsTopologicalAddGroup χ r n
  let := ModPowTateTwist.instSMulG χ r n
  let := ModPowTateTwist.instDistribMulActionG χ r n
  let := ModPowTateTwist.instContinuousSMulG χ r n
  let e1 : H1 G (ModPowTateTwist χ r n) ≃+ H1 G (cyclotomicZModTwist χ r n) :=
    explicitCoeff1Equiv G (ModPowTateTwist χ r n) (ModPowTateTwist.equivZModTwist χ r n)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (ModPowTateTwist.equivZModTwist_smul χ r n)
  let e2 : H1 G (ModPowTateTwist χ r n) ≃+ ((tateCohomologyTower χ r 1).obj (op n)) :=
    (explicitH1AddEquivContinuousCohomology G (ModPowTateTwist χ r n)).trans
      (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, u, u} ℤ_[p] _ _ G _ _ _
        (modPowTopRep χ r n) (ModPowTateTwist.instDiscreteTopology χ r n) 1)
  exact ⟨e1.symm.trans e2⟩

/-- Degree-$2$ comparison between explicit $H^2(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^r))$ and level
$n$ of `tateCohomologyTower χ r 2` over any compact topological group $G$
(`\label{thm:opet-itf-padic-h2-finiteness}`). -/
theorem cyclotomicH2_nonempty_equiv_towerObj {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    Nonempty (H2 G (cyclotomicZModTwist χ r n) ≃+ ((tateCohomologyTower χ r 2).obj (op n))) := by
  let := ModPowTateTwist.instAddCommGroup χ r n
  let := ModPowTateTwist.instTopologicalSpace χ r n
  let := ModPowTateTwist.instDiscreteTopology χ r n
  let := ModPowTateTwist.instIsTopologicalAddGroup χ r n
  let := ModPowTateTwist.instSMulG χ r n
  let := ModPowTateTwist.instDistribMulActionG χ r n
  let := ModPowTateTwist.instContinuousSMulG χ r n
  let e1 : H2 G (ModPowTateTwist χ r n) ≃+ H2 G (cyclotomicZModTwist χ r n) :=
    explicitCoeff2Equiv G (ModPowTateTwist χ r n) (ModPowTateTwist.equivZModTwist χ r n)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (ModPowTateTwist.equivZModTwist_smul χ r n)
  let e2 : H2 G (ModPowTateTwist χ r n) ≃+ ((tateCohomologyTower χ r 2).obj (op n)) :=
    (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ r n)).trans
      (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, u, u} ℤ_[p] _ _ G _ _ _
        (modPowTopRep χ r n) (ModPowTateTwist.instDiscreteTopology χ r n) 2)
  exact ⟨e1.symm.trans e2⟩

/-- **Odd-prime Iwasawa–Soulé finiteness of continuous $p$-adic Tate-twist cohomology
$H^2_{\mathrm{cont}}(G, \mathbb{Z}_p(\chi^j))$** (Soulé 1979, *Invent. Math.* **55**, §§II–III,
Theorem 5, and Coates–Lichtenbaum 1973, §2): for any odd prime $p \ne 2$, weight $j \ge 2$,
profinite
group $G$, character $\chi : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$, cyclotomic tower
$H_\infty \trianglelefteq H_1(\chi)$ with $H_1(\chi) / H_\infty \simeq_{\mathrm{t}*}
1 + p^{e + 1}\mathbb{Z}_p$, and finitely generated torsion $\Lambda$-module $X_\infty$ with
characteristic series $F$ satisfying $(F(u^{-j} - 1) : \mathbb{Q}_p) \ne 0$ that surjects levelwise
onto $H^1(H_\infty, M_n(j))_{\gamma_0}$ while $\#H^2(H_\infty, M_n(j))^{\gamma_0} \le C_2$ and
$H^1(G, M_n(j))$ is finite, continuous degree-$2$ cohomology $H^2_{\mathrm{cont}}(G,
\mathbb{Z}_p(\chi^j))$ is finite of cardinality at most $\#(X_\infty / \theta_{u^j} X_\infty) \cdot
C_2$ (`\label{thm:opet-itf-padic-h2-finiteness}`). -/
theorem oddPrime_finite_padicTateCohomology_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j : ℕ} (hj : 2 ≤ j) (e C₂ : ℕ)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (hFinH1 : ∀ n : ℕ, Finite (H1 G (cyclotomicZModTwist χ (j : ℤ) n)))
    (Hinf : Subgroup (modPrimeCyclotomicSubgroup χ)) [Hinf.Normal]
    [IsClosed (Hinf : Set (modPrimeCyclotomicSubgroup χ))]
    (ψ : (modPrimeCyclotomicSubgroup χ ⧸ Hinf) ≃ₜ* unitsPrincipal p (e + 1))
    (γ₀ : modPrimeCyclotomicSubgroup χ)
    (hγ₀ : (γ₀ : modPrimeCyclotomicSubgroup χ ⧸ Hinf) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 e)).symm (Multiplicative.ofAdd 1))
    (u : principalUnits ℤ_[p])
    {Xinf : Type*} [AddCommGroup Xinf] [Module ℤ_[p] Xinf] [Module ℤ_[p]⟦X⟧ Xinf]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ Xinf] [Module.Finite ℤ_[p]⟦X⟧ Xinf]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ Xinf) {F : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Xinf = Ideal.span {F})
    (hneQ : ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) F : ℤ_[p]) :
      ℚ_[p]) ≠ 0)
    (ctrl : ∀ n : ℕ, ModPowTwistedCoinvariants u (j : ℤ) Xinf n →+
      coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀))
    (hctrl : ∀ n : ℕ, Surjective (ctrl n))
    (hFinI : ∀ n : ℕ, Finite (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)))
    (hbddI : ∀ n : ℕ,
      Nat.card (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤ C₂) :
    let θ := twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    Finite (continuousCohomology.{0, u, u} 2 (padicTopRep χ (j : ℤ))) ∧
      Nat.card (continuousCohomology.{0, u, u} 2 (padicTopRep χ (j : ℤ))) ≤
        Nat.card (QuotSMulTop θ Xinf) * C₂ := by
  intro θ
  obtain ⟨_, hFinQuot, _, hModBdd⟩ :=
    finite_and_modPow_bdd_of_padic_eval_ne_zero u hj hTors hchar hneQ
  let ftQ : Fintype (QuotSMulTop θ Xinf) := @Fintype.ofFinite _ hFinQuot
  have hFinMod : ∀ n : ℕ, Finite (ModPowTwistedCoinvariants u (j : ℤ) Xinf n) :=
    fun n ↦ Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hFinC : ∀ n : ℕ,
      Finite (coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) :=
    fun n ↦ @Finite.of_surjective _ _ (hFinMod n) (ctrl n) (hctrl n)
  have hBddC : ∀ n : ℕ,
      Nat.card (coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤
        Nat.card (QuotSMulTop θ Xinf) := fun n ↦ by
    let ftM : Fintype (ModPowTwistedCoinvariants u (j : ℤ) Xinf n) :=
      @Fintype.ofFinite _ (hFinMod n)
    exact (Nat.card_le_card_of_surjective (ctrl n) (hctrl n)).trans (hModBdd n)
  have hLevelH2 : ∀ n : ℕ,
      Finite (((tateCohomologyTower χ (j : ℤ) 2).obj (op n))) ∧
        Nat.card (((tateCohomologyTower χ (j : ℤ) 2).obj (op n))) ≤
          Nat.card (QuotSMulTop θ Xinf) * C₂ := fun n ↦ by
    obtain ⟨_, hFin2, hLe2⟩ :=
      oddPrime_cyclotomicTower_h2_bound hp2 hj e n χ Hinf ψ γ₀ hγ₀ (hFinC n) (hFinI n)
    obtain ⟨e2⟩ := cyclotomicH2_nonempty_equiv_towerObj χ (j : ℤ) n
    have hFinObj : Finite (((tateCohomologyTower χ (j : ℤ) 2).obj (op n))) :=
      @Finite.of_equiv _ _ hFin2 e2.toEquiv
    have hCardEq : Nat.card (((tateCohomologyTower χ (j : ℤ) 2).obj (op n))) =
        Nat.card (H2 G (cyclotomicZModTwist χ (j : ℤ) n)) :=
      Nat.card_congr e2.symm.toEquiv
    exact ⟨hFinObj, (hCardEq.le.trans hLe2).trans (Nat.mul_le_mul (hBddC n) (hbddI n))⟩
  have hArt1 : ∀ n : ℕ, IsArtinian ℤ_[p] (((tateCohomologyTower χ (j : ℤ) 1).obj (op n))) :=
    fun n ↦ by
      obtain ⟨e1⟩ := cyclotomicH1_nonempty_equiv_towerObj χ (j : ℤ) n
      have hFin1 : Finite (((tateCohomologyTower χ (j : ℤ) 1).obj (op n))) :=
        @Finite.of_equiv _ _ (hFinH1 n) e1.toEquiv
      exact isArtinian_of_finite
  have hML : (tateCohomologyTower χ (j : ℤ) 1).IsMittagLeffler :=
    (tateCohomologyTower χ (j : ℤ) 1).isMittagLeffler_of_isArtinian
  have hLim1Sub : Subsingleton (tateCohomologyTower χ (j : ℤ) 1).limOne :=
    (tateCohomologyTower χ (j : ℤ) 1).subsingleton_limOne_of_isMittagLeffler hML
  let eLim := padicCohomologySuccLimEquiv χ (j : ℤ) 1 hLim1Sub
  obtain ⟨hFinLim, hCardLim⟩ :=
    finite_and_natCard_lim_le_of_bdd (tateCohomologyTower χ (j : ℤ) 2)
      (Nat.card (QuotSMulTop θ Xinf) * C₂) (fun n ↦ (hLevelH2 n).1) (fun n ↦ (hLevelH2 n).2)
  exact ⟨@Finite.of_equiv _ _ hFinLim eLim.symm.toEquiv,
    (Nat.card_congr eLim.toEquiv).le.trans hCardLim⟩

/-- **Bockstein companion finiteness for finitely generated $\mathbb{Z}_p$-modules**: any finitely
generated $\mathbb{Z}_p$-module $T$ (such as explicit $H^2(G, \mathbb{Z}_p(\chi^j))$ or twisted
Steinberg homology) equipped with exact mod-$p^n$ Bockstein homomorphisms into
$H^2(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^j))$ under the hypotheses of
`oddPrime_finite_padicTateCohomology_two` is finite of cardinality at most
$\#(X_\infty / \theta_{u^j} X_\infty) \cdot C_2$ (`\label{thm:opet-itf-padic-h2-finiteness}`). -/
theorem oddPrime_finite_bocksteinPadicModule_of_iwasawa {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j : ℕ} (hj : 2 ≤ j) (e C₂ : ℕ)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (Hinf : Subgroup (modPrimeCyclotomicSubgroup χ)) [Hinf.Normal]
    [IsClosed (Hinf : Set (modPrimeCyclotomicSubgroup χ))]
    (ψ : (modPrimeCyclotomicSubgroup χ ⧸ Hinf) ≃ₜ* unitsPrincipal p (e + 1))
    (γ₀ : modPrimeCyclotomicSubgroup χ)
    (hγ₀ : (γ₀ : modPrimeCyclotomicSubgroup χ ⧸ Hinf) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 e)).symm (Multiplicative.ofAdd 1))
    (u : principalUnits ℤ_[p])
    {Xinf : Type*} [AddCommGroup Xinf] [Module ℤ_[p] Xinf] [Module ℤ_[p]⟦X⟧ Xinf]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ Xinf] [Module.Finite ℤ_[p]⟦X⟧ Xinf]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ Xinf) {F : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Xinf = Ideal.span {F})
    (hneQ : ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) F : ℤ_[p]) :
      ℚ_[p]) ≠ 0)
    (ctrl : ∀ n : ℕ, ModPowTwistedCoinvariants u (j : ℤ) Xinf n →+
      coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀))
    (hctrl : ∀ n : ℕ, Surjective (ctrl n))
    (hFinI : ∀ n : ℕ, Finite (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)))
    (hbddI : ∀ n : ℕ,
      Nat.card (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤ C₂)
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T]
    (ρ : ∀ n : ℕ, T →+ H2 G (cyclotomicZModTwist χ (j : ℤ) n))
    (hex : ∀ n : ℕ, Function.Exact (nsmulAddMonoidHom (p ^ n) : T →+ T) (ρ n)) :
    let θ := twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    Finite T ∧ Nat.card T ≤ Nat.card (QuotSMulTop θ Xinf) * C₂ := by
  intro θ
  obtain ⟨_, hFinQuot, _, hModBdd⟩ :=
    finite_and_modPow_bdd_of_padic_eval_ne_zero u hj hTors hchar hneQ
  let ftQ : Fintype (QuotSMulTop θ Xinf) := @Fintype.ofFinite _ hFinQuot
  have hFinMod : ∀ n : ℕ, Finite (ModPowTwistedCoinvariants u (j : ℤ) Xinf n) :=
    fun n ↦ Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hFinC : ∀ n : ℕ,
      Finite (coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) :=
    fun n ↦ @Finite.of_surjective _ _ (hFinMod n) (ctrl n) (hctrl n)
  have hBddC : ∀ n : ℕ,
      Nat.card (coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤
        Nat.card (QuotSMulTop θ Xinf) := fun n ↦ by
    let ftM : Fintype (ModPowTwistedCoinvariants u (j : ℤ) Xinf n) :=
      @Fintype.ofFinite _ (hFinMod n)
    exact (Nat.card_le_card_of_surjective (ctrl n) (hctrl n)).trans (hModBdd n)
  have hFin2 : ∀ n : ℕ, Finite (H2 G (cyclotomicZModTwist χ (j : ℤ) n)) := fun n ↦
    (oddPrime_cyclotomicTower_h2_bound hp2 hj e n χ Hinf ψ γ₀ hγ₀ (hFinC n) (hFinI n)).2.1
  have hBdd2 : ∀ n : ℕ,
      Nat.card (H2 G (cyclotomicZModTwist χ (j : ℤ) n)) ≤
        Nat.card (QuotSMulTop θ Xinf) * C₂ := fun n ↦
    (oddPrime_cyclotomicTower_h2_bound hp2 hj e n χ Hinf ψ γ₀ hγ₀ (hFinC n) (hFinI n)).2.2.trans
      (Nat.mul_le_mul (hBddC n) (hbddI n))
  exact ⟨@soule_finite_padicModule_of_bockstein_exact p _ T _ _ _ _ _ hFin2 ρ hex _ hBdd2,
    @soule_natCard_padicModule_le_of_bockstein_exact p _ T _ _ _ _ _ hFin2 ρ hex _ hBdd2⟩

/-- Set $S_p$ of height-one prime ideals of $\mathcal{O}_F$ lying over a rational prime $p$
(`\label{cor:opet-itf-etale-away-from-p}`). -/
@[expose]
def primesAbovePrime (F : Type*) [Field F] (p : ℕ) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}

/-- Maximal algebraic subextension $F_S \subseteq \overline{F}$ unramified outside a set of
height-one primes $S \subseteq \mathrm{Spec}\,\mathcal{O}_F$
(`\label{cor:opet-itf-etale-away-from-p}`). -/
@[expose]
def maxUnramifiedOutsideField (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    IntermediateField F (AlgebraicClosure F) :=
  sSup {E : IntermediateField F (AlgebraicClosure F) |
    FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Normality of `maxUnramifiedOutsideField F S` over $F$
(`\label{cor:opet-itf-etale-away-from-p}`). -/
scoped instance instNormalMaxUnramifiedOutsideField (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F (maxUnramifiedOutsideField F S) := by
  let genSet : Set (IntermediateField F (AlgebraicClosure F)) :=
    {E | FiniteDimensional F E ∧ IsGalois F E ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  have heq : maxUnramifiedOutsideField F S = ⨆ E : genSet, E.1 := sSup_eq_iSup' genSet
  have hNorm (E : genSet) : Normal F E.1 := E.2.2.1.to_normal
  rw [heq]
  exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : genSet ↦ E.1)

/-- Galois property of `maxUnramifiedOutsideField F S` over any number field $F$
(`\label{cor:opet-itf-etale-away-from-p}`). -/
scoped instance instIsGaloisMaxUnramifiedOutsideField (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsGalois F (maxUnramifiedOutsideField F S) where
  to_isSeparable := Algebra.IsSeparable.of_integral F _
  to_normal := instNormalMaxUnramifiedOutsideField F S

/-- Profinite $S$-ramified Galois group $G_{F, S} := \mathrm{Gal}(F_S / F)$ (at $S = S_p$, the
étale fundamental group of $\mathrm{Spec}\,\mathcal{O}_F[1/p]$)
(`\label{cor:opet-itf-etale-away-from-p}`). -/
abbrev etaleGaloisGroupAwayFrom (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Type _ :=
  Gal(↥(maxUnramifiedOutsideField F S)/F)

/-- **Finiteness of odd-prime étale cohomology $H^2_{\mathrm{\'et}}(\mathcal{O}_F[1/p],
\mathbb{Z}_p(j))$** ($S = S_p$ or any $S \supseteq S_p$) for odd primes $p \ne 2$ and weights
$j \ge 2$ (`\label{cor:opet-itf-etale-away-from-p}`). -/
theorem oddPrime_finite_etaleCohomology_two_awayFromPrime (F : Type u) [Field F]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {j : ℕ} (hj : 2 ≤ j) (e C₂ : ℕ)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (χ : etaleGaloisGroupAwayFrom F S →ₜ* ℤ_[p]ˣ)
    (hFinH1 : ∀ n : ℕ,
      Finite (H1 (etaleGaloisGroupAwayFrom F S) (cyclotomicZModTwist χ (j : ℤ) n)))
    (Hinf : Subgroup (modPrimeCyclotomicSubgroup χ)) [Hinf.Normal]
    [IsClosed (Hinf : Set (modPrimeCyclotomicSubgroup χ))]
    (ψ : (modPrimeCyclotomicSubgroup χ ⧸ Hinf) ≃ₜ* unitsPrincipal p (e + 1))
    (γ₀ : modPrimeCyclotomicSubgroup χ)
    (hγ₀ : (γ₀ : modPrimeCyclotomicSubgroup χ ⧸ Hinf) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 e)).symm (Multiplicative.ofAdd 1))
    (u : principalUnits ℤ_[p])
    {Xinf : Type*} [AddCommGroup Xinf] [Module ℤ_[p] Xinf] [Module ℤ_[p]⟦X⟧ Xinf]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ Xinf] [Module.Finite ℤ_[p]⟦X⟧ Xinf]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ Xinf) {P : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Xinf = Ideal.span {P})
    (hneQ : ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) P : ℤ_[p]) :
      ℚ_[p]) ≠ 0)
    (ctrl : ∀ n : ℕ, ModPowTwistedCoinvariants u (j : ℤ) Xinf n →+
      coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀))
    (hctrl : ∀ n : ℕ, Surjective (ctrl n))
    (hFinI : ∀ n : ℕ, Finite (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)))
    (hbddI : ∀ n : ℕ,
      Nat.card (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤ C₂) :
    let θ := twistSeries (((u ^ (j : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    Finite (continuousCohomology.{0, u, u} 2 (padicTopRep χ (j : ℤ))) ∧
      Nat.card (continuousCohomology.{0, u, u} 2 (padicTopRep χ (j : ℤ))) ≤
        Nat.card (QuotSMulTop θ Xinf) * C₂ :=
  oddPrime_finite_padicTateCohomology_two hp2 hj e C₂ χ hFinH1 Hinf ψ γ₀ hγ₀ u hTors hchar hneQ
    ctrl hctrl hFinI hbddI

end OddPrimeEtaleSynthesis

/-! ### 4. Unconditional $\mathbb{Z}_p^2$ Witness, General-Rank Lattices, and Sharpness -/

section WitnessLatticesAndSharpness

/-- **Unconditional odd-prime finiteness and order bound on $\mathbb{Z}_p \times \mathbb{Z}_p$**:
for every odd prime $p \ne 2$, $H^2_{\mathrm{cont}}(\mathbb{Z}_p \times \mathbb{Z}_p,
\mathbb{Z}_p(\chi^2))$ (`continuousCohomology 2 (padicTopRep (padicAbelianChar p) 2)`) is finite of
cardinality at most $p$ (`\label{thm:opet-itf-witness-and-sharpness}`). -/
theorem padicAbelian_finite_h2_padic_weight_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Finite (continuousCohomology.{0, 0, 0} 2 (padicTopRep (padicAbelianChar p) 2)) ∧
      Nat.card (continuousCohomology.{0, 0, 0} 2 (padicTopRep (padicAbelianChar p) 2)) ≤ p := by
  let G := PadicAbelianTower p
  let N := padicAbelianBaseSubgroup p
  let χ := padicAbelianChar p
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.out.two_le
    omega
  have hClosedN : IsClosed (N : Set G) := isClosed_padicAbelianBaseSubgroup p
  have hArt1 : ∀ n : ℕ, IsArtinian ℤ_[p] (((tateCohomologyTower χ 2 1).obj (op n))) := fun n ↦ by
    let := ModPowTateTwist.instAddCommGroup χ 2 n
    let := ModPowTateTwist.instTopologicalSpace χ 2 n
    let := ModPowTateTwist.instDiscreteTopology χ 2 n
    let := ModPowTateTwist.instIsTopologicalAddGroup χ 2 n
    let := ModPowTateTwist.instSMulG χ 2 n
    let := ModPowTateTwist.instDistribMulActionG χ 2 n
    let := ModPowTateTwist.instContinuousSMulG χ 2 n
    have hFin1 : Finite (H1 G (ModPowTateTwist χ 2 n)) :=
      (padicAbelian_subsingleton_H2_and_finite_H1 p n).2
    let eH1 : H1 G (ModPowTateTwist χ 2 n) ≃+ ((tateCohomologyTower χ 2 1).obj (op n)) :=
      (explicitH1AddEquivContinuousCohomology G (ModPowTateTwist χ 2 n)).trans
        (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, 0, 0} ℤ_[p] _ _ G _ _ _
          (modPowTopRep χ 2 n) (ModPowTateTwist.instDiscreteTopology χ 2 n) 1)
    have hFinObj : Finite (((tateCohomologyTower χ 2 1).obj (op n))) :=
      @Finite.of_equiv _ _ hFin1 eH1.toEquiv
    exact isArtinian_of_finite
  have hML : (tateCohomologyTower χ 2 1).IsMittagLeffler :=
    (tateCohomologyTower χ 2 1).isMittagLeffler_of_isArtinian
  have hLim1Sub : Subsingleton (tateCohomologyTower χ 2 1).limOne :=
    (tateCohomologyTower χ 2 1).subsingleton_limOne_of_isMittagLeffler hML
  let eLim := padicCohomologySuccLimEquiv χ 2 1 hLim1Sub
  have hLevel2 : ∀ n : ℕ,
      Finite (((tateCohomologyTower χ 2 2).obj (op n))) ∧
        Nat.card (((tateCohomologyTower χ 2 2).obj (op n))) ≤ p := fun n ↦ by
    let := ModPowTateTwist.instAddCommGroup χ 2 n
    let := ModPowTateTwist.instTopologicalSpace χ 2 n
    let := ModPowTateTwist.instDiscreteTopology χ 2 n
    let := ModPowTateTwist.instIsTopologicalAddGroup χ 2 n
    let := ModPowTateTwist.instSMulG χ 2 n
    let := ModPowTateTwist.instDistribMulActionG χ 2 n
    let := ModPowTateTwist.instContinuousSMulG χ 2 n
    let := PaperLib.Iwasawa.ProcyclicDescent.instDistribMulActionQuotH1 N
      (M := ModPowTateTwist χ 2 n)
    let := PaperLib.Iwasawa.ProcyclicDescent.instDistribMulActionQuotH2 N
      (M := ModPowTateTwist χ 2 n)
    let eH2 : H2 G (ModPowTateTwist χ 2 n) ≃+ ((tateCohomologyTower χ 2 2).obj (op n)) :=
      (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ 2 n)).trans
        (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, 0, 0} ℤ_[p] _ _ G _ _ _
          (modPowTopRep χ 2 n) (ModPowTateTwist.instDiscreteTopology χ 2 n) 2)
    rcases eq_or_ne n 0 with rfl | hn0
    · let := ModPowTateTwist.instSubsingletonZero χ 2
      have hSubH2 : Subsingleton (H2 G (ModPowTateTwist χ 2 0)) :=
        subsingleton_H2_of_subsingleton_coefficients G (ModPowTateTwist χ 2 0)
      have hSubObj : Subsingleton (((tateCohomologyTower χ 2 2).obj (op 0))) :=
        eH2.symm.toEquiv.subsingleton
      exact ⟨Finite.of_subsingleton, (Nat.card_unique).le.trans hp.out.pos⟩
    · have hMp : IsAddPGroup p (ModPowTateTwist χ 2 n) :=
        fun x ↦ ⟨n, ModPowTateTwist.pow_nsmul_eq_zero χ 2 n x⟩
      obtain ⟨f, g, hf_inj, hfg_ex, _⟩ :=
        hochschildSerre_zpQuotient_shortExact N (padicAbelianQuotEquiv p) hMp
      have hSubInv := (padicAbelian_subsingleton_H2_and_finite_H1 p n).1
      have hf_surj : Surjective f := fun y ↦ (hfg_ex y).mp (hSubInv.elim (g y) 0)
      let eCoinv := padicAbelianCoinvariantsEquivZMod hp3 (Nat.pos_of_ne_zero hn0)
      let eTot := (eCoinv.symm.trans (AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩)).trans eH2
      have hNeP : NeZero p := ⟨hp.out.ne_zero⟩
      exact ⟨Finite.of_equiv (ZMod p) eTot.toEquiv,
        (Nat.card_congr eTot.symm.toEquiv).le.trans_eq (Nat.card_zmod p)⟩
  obtain ⟨hFinLim, hCardLim⟩ :=
    finite_and_natCard_lim_le_of_bdd (tateCohomologyTower χ 2 2) p
      (fun n ↦ (hLevel2 n).1) (fun n ↦ (hLevel2 n).2)
  exact ⟨@Finite.of_equiv _ _ hFinLim eLim.symm.toEquiv,
    (Nat.card_congr eLim.toEquiv).le.trans hCardLim⟩

/-- Pure-data general-rank Iwasawa resolvent lattice over $\mathbb{Z}_p^r$, carrying a principal or
cyclotomic unit `generatorUnit : ℤ_[p]ˣ`, nonnegative twist weight `weight : ℕ`, and base operator
matrix `charMatrix : Matrix (Fin r) (Fin r) ℤ_[p]` (`\label{def:opet-itf-twisted-lattice}`). -/
@[scoped ext]
structure IwasawaTwistedLattice (p : ℕ) [Fact p.Prime] (r : ℕ) : Type where
  /-- Cyclotomic unit $u = \chi(\gamma) \in \mathbb{Z}_p^\times$. -/
  generatorUnit : ℤ_[p]ˣ
  /-- Nonnegative integer twist weight $j \in \mathbb{N}$. -/
  weight : ℕ
  /-- Underlying $r \times r$ operator matrix $A \in M_r(\mathbb{Z}_p)$ of $\gamma$. -/
  charMatrix : Matrix (Fin r) (Fin r) ℤ_[p]

namespace IwasawaTwistedLattice

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

/-- Twisted resolvent matrix $I_r - u^j A \in M_r(\mathbb{Z}_p)$ modeling
$1 - \gamma \chi_{\mathrm{cyc}}^j(\gamma)$ (`\label{def:opet-itf-twisted-lattice}`). -/
@[expose]
def resolventMatrix (L : IwasawaTwistedLattice p r) : Matrix (Fin r) (Fin r) ℤ_[p] :=
  1 - (((L.generatorUnit ^ L.weight : ℤ_[p]ˣ) : ℤ_[p])) • L.charMatrix

/-- Entrywise evaluation of `IwasawaTwistedLattice.resolventMatrix`
(`\label{def:opet-itf-twisted-lattice}`). -/
@[scoped simp]
theorem resolventMatrix_apply (L : IwasawaTwistedLattice p r) (a b : Fin r) :
    L.resolventMatrix a b =
      (1 : Matrix (Fin r) (Fin r) ℤ_[p]) a b -
        (((L.generatorUnit ^ L.weight : ℤ_[p]ˣ) : ℤ_[p])) * L.charMatrix a b := by
  simp [resolventMatrix]

/-- Determinant of `L.resolventMatrix` viewed in $\mathbb{Q}_p$
(`\label{def:opet-itf-twisted-lattice}`). -/
@[expose]
def padicResolventDet (L : IwasawaTwistedLattice p r) : ℚ_[p] :=
  ((L.resolventMatrix.det : ℤ_[p]) : ℚ_[p])

end IwasawaTwistedLattice

/-- Admissibility predicate asserting $2 \le r$, $2 \le j$, $u \in (1 + p\mathbb{Z}_p) \setminus
\{1\}$, and non-vanishing of `L.padicResolventDet` in $\mathbb{Q}_p$
(`\label{def:opet-itf-twisted-lattice}`). -/
@[expose]
def IsAdmissibleIwasawaTwist {p : ℕ} [Fact p.Prime] {r : ℕ}
    (L : IwasawaTwistedLattice p r) : Prop :=
  2 ≤ r ∧ 2 ≤ L.weight ∧ L.generatorUnit ∈ unitsPrincipal p 1 ∧ L.generatorUnit ≠ 1 ∧
    L.padicResolventDet ≠ 0

/-- **Closed ground producer 1 (`p = 3`, rank `r = 2`, weight `j = 2`)**: $3$-adic rank-$2$
resolvent lattice with $u = 4 \in 1 + 3\mathbb{Z}_3$ and identity operator matrix
(`\label{def:opet-itf-twisted-lattice}`). -/
@[expose]
def threeAdicWeightTwoTwistedLattice : IwasawaTwistedLattice 3 2 where
  generatorUnit := principalUnitOneAddPrime 3
  weight := 2
  charMatrix := 1

/-- **Closed ground producer 2 (`p = 5`, rank `r = 3`, weight `j = 3`)**: $5$-adic rank-$3$
resolvent lattice with $u = 6 \in 1 + 5\mathbb{Z}_5$ and identity operator matrix
(`\label{def:opet-itf-twisted-lattice}`). -/
@[expose]
def fiveAdicWeightThreeTwistedLattice : IwasawaTwistedLattice 5 3 where
  generatorUnit := principalUnitOneAddPrime 5
  weight := 3
  charMatrix := 1

private theorem admissible_id_oneAddPrime (p r j : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 2 ≤ r) (hj : 2 ≤ j) :
    IsAdmissibleIwasawaTwist
      ({ generatorUnit := principalUnitOneAddPrime p
         weight := j
         charMatrix := 1 } : IwasawaTwistedLattice p r) := by
  let u := principalUnitOneAddPrime p
  have huMem : u ∈ unitsPrincipal p 1 := by
    rw [mem_unitsPrincipal_iff, pow_one, coe_principalUnitOneAddPrime, add_sub_cancel_left]
  have huNe1 : u ≠ 1 := by
    intro h1
    have hval := congrArg (fun x : ℤ_[p]ˣ ↦ (x : ℤ_[p])) h1
    rw [coe_principalUnitOneAddPrime, Units.val_one] at hval
    have hp0 : (p : ℤ_[p]) = 0 := by
      have hsub := congrArg (fun x : ℤ_[p] ↦ x - 1) hval
      simpa using hsub
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hp0
  have h1sub : (1 : ℚ_[p]) - (((u ^ j : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    one_sub_principalUnit_pow_ne_zero_padic hp2 hj huMem huNe1
  refine ⟨hr, hj, huMem, huNe1, ?_⟩
  let L0 : IwasawaTwistedLattice p r :=
    { generatorUnit := u
      weight := j
      charMatrix := 1 }
  have hRes : L0.resolventMatrix =
      ((1 : ℤ_[p]) - ((u ^ j : ℤ_[p]ˣ) : ℤ_[p])) • (1 : Matrix (Fin r) (Fin r) ℤ_[p]) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [L0, IwasawaTwistedLattice.resolventMatrix]
    · simp [L0, IwasawaTwistedLattice.resolventMatrix, Matrix.one_apply_ne hab]
  have hDet : L0.resolventMatrix.det = ((1 : ℤ_[p]) - ((u ^ j : ℤ_[p]ˣ) : ℤ_[p])) ^ r := by
    rw [hRes, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  change ((L0.resolventMatrix.det : ℤ_[p]) : ℚ_[p]) ≠ 0
  rw [hDet, PadicInt.coe_pow, PadicInt.coe_sub, PadicInt.coe_one]
  exact pow_ne_zero r h1sub

/-- Both closed ground realizations `threeAdicWeightTwoTwistedLattice` and
`fiveAdicWeightThreeTwistedLattice` satisfy `IsAdmissibleIwasawaTwist`, while weight $j = 0$ fails
(`\label{thm:opet-itf-witness-and-sharpness}`). -/
theorem admissible_ground_iwasawaTwistedLattices :
    IsAdmissibleIwasawaTwist threeAdicWeightTwoTwistedLattice ∧
      IsAdmissibleIwasawaTwist fiveAdicWeightThreeTwistedLattice ∧
      ¬ IsAdmissibleIwasawaTwist
        ({ generatorUnit := principalUnitOneAddPrime 3
           weight := 0
           charMatrix := 1 } : IwasawaTwistedLattice 3 2) :=
  ⟨admissible_id_oneAddPrime 3 2 2 (by decide) (by decide) (by decide),
    admissible_id_oneAddPrime 5 3 3 (by decide) (by decide) (by decide),
    fun h ↦ by
      have hj : 2 ≤ 0 := h.2.1
      omega⟩

/-- **Dyadic $p = 2$ sharpness of $1 - u^j \ne 0$**: at $p = 2$ and weight $j = 2$, the nontrivial
principal unit $u = -1 \in (1 + 2\mathbb{Z}_2) \setminus \{1\}$ satisfies
$1 - ((-1)^2 : \mathbb{Q}_2) = 0$ (`\label{thm:opet-itf-witness-and-sharpness}`). -/
theorem dyadic_even_weight_vanishing_sharpness :
    (-1 : ℤ_[2]ˣ) ∈ unitsPrincipal 2 1 ∧
      (-1 : ℤ_[2]ˣ) ≠ 1 ∧
      (1 : ℚ_[2]) - ((((-1 : ℤ_[2]ˣ) ^ (2 : ℕ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 0 := by
  have hFact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmem : (-1 : ℤ_[2]ˣ) ∈ unitsPrincipal 2 1 := by
    rw [mem_unitsPrincipal_iff, pow_one, Units.val_neg, Units.val_one]
    exact ⟨-1, by ring⟩
  have hne : (-1 : ℤ_[2]ˣ) ≠ 1 := fun h ↦ by
    have h0 : (-1 : ℤ_[2]) = 1 := congrArg Units.val h
    norm_num at h0
  refine ⟨hmem, hne, ?_⟩
  simp

end WitnessLatticesAndSharpness

end PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist
