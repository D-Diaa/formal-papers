module

public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicDescent
import Mathlib.Tactic.NormNum.Prime
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

/-!
# Odd-Prime Cyclotomic Tower Descent, $\Delta$-Vanishing, and $\Gamma$-Coinvariant Exactness

Following C. Soulé (*Invent. Math.* **55** (1979), 251–295, §§II.1–II.2, Proposition 2 and
Lemmes 1–3) and J. Coates and S. Lichtenbaum (*Ann. of Math.* (2) **98** (1973), 498–550, §§1–2),
this module establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the
two-stage Hochschild–Serre descent along the $\mathbb{Z}_p^\times$-cyclotomic tower of a profinite
group $G$ at any odd prime $p \ne 2$ and positive integer twist weight $j$:

1. **Odd-prime Teichmüller–logarithmic splitting of $\mathbb{Z}_p^\times$ and vanishing of
   $H^1(\Delta, -)$ and $H^2(\Delta, -)$**:
   For every odd prime $p \ne 2$, `oddPrimePadicUnitsDecomp` identifies
   $\mathbb{Z}_p^\times \simeq_{\mathrm{t}*} (\mathbb{Z}/p\mathbb{Z})^\times \times
   \mathrm{Multiplicative}\ \mathbb{Z}_p$, while `unitsPrincipal p 1` ($1 + p\mathbb{Z}_p$) is
   open, closed, normal of index $p - 1$ prime to $p^n$, and topologically isomorphic to
   $\mathbb{Z}_p$. For any finite group $\Delta$ of order prime to $p^n$ (in particular
   $\Delta = (\mathbb{Z}/p\mathbb{Z})^\times$) and any discrete $p^n$-torsion $\Delta$-module $M$,
   both $H^1(\Delta, M)$ and $H^2(\Delta, M)$ vanish (`subsingleton_h1_of_coprime_card`,
   `subsingleton_h2_of_coprime_card`, `subsingleton_h1_zmodUnits`, `subsingleton_h2_zmodUnits`).
2. **Prime-to-$p$ cyclotomic base descent ($G \to H_1 = \chi^{-1}(1 + p\mathbb{Z}_p)$)**:
   For any continuous character $\chi : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$ at an odd prime
   $p \ne 2$, `modPrimeCyclotomicSubgroup χ` is open and normal of index dividing $p - 1$. On every
   discrete twisted coefficient module $M_n(j) = (\mathbb{Z}/p^n\mathbb{Z})(\chi^j)$
   (`ZModTwist (χ ^ (j : ℤ)) n`), degree-one restriction identifies $H^1(G, M_n(j))$ with
   $H^1(H_1, M_n(j))^{G/H_1}$ and degree-two restriction embeds $H^2(G, M_n(j))$ injectively as a
   direct summand of $H^2(H_1, M_n(j))$, transferring finiteness and `Nat.card` divisibility.
3. **Hochschild–Serre coinvariant/invariant exact sequence for $\Gamma = 1 + p\mathbb{Z}_p$**:
   Along any closed normal subgroup $H_\infty \trianglelefteq H_1$ with continuous isomorphism
   $\psi : H_1 / H_\infty \xrightarrow{\sim} 1 + p^{e + 1}\mathbb{Z}_p$ (specializing at $e = 0$ to
   $\Gamma = 1 + p\mathbb{Z}_p$), conjugation on `H1` and `H2` yields the exact sequence
   $$0 \longrightarrow H^1(H_\infty, M_n(j))_\Gamma \longrightarrow H^2(H_1, M_n(j))
     \longrightarrow H^2(H_\infty, M_n(j))^\Gamma \longrightarrow 0,$$
   exact cardinality factorization, Weak-Leopoldt coinvariant isomorphism when
   $H^2(H_\infty, M_n(j))^\Gamma = 0$, and full two-step odd-prime cyclotomic tower bounds for
   $H^2(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^j))$ in weights $j \ge 2$.
4. **General-rank $\Gamma$-twist lattices, ground realizations, and dyadic/non-coprime sharpness**:
   Pure-data general-rank twisted $\Gamma$-operators (`CyclotomicGammaLattice`), closed ground
   realizations in ranks $2$ ($p = 3$, $j = 2$) and $3$ ($p = 5$, $j = 2$), non-resonance
   predicates, and sharpness when $p \mid |\Delta|$.

## Main declarations

* `Iwasawa.OddPrimeEtaleTwist.oddPrimePadicUnitsDecomp`,
  `Iwasawa.OddPrimeEtaleTwist.oddPrimePrincipalLogEquiv`,
  `Iwasawa.OddPrimeEtaleTwist.natCard_zmodUnits_eq_pred`,
  `Iwasawa.OddPrimeEtaleTwist.coprime_card_zmodUnits_pow`,
  `Iwasawa.OddPrimeEtaleTwist.subsingleton_h1_of_coprime_card`,
  `Iwasawa.OddPrimeEtaleTwist.subsingleton_h2_of_coprime_card`,
  `Iwasawa.OddPrimeEtaleTwist.subsingleton_h1_zmodUnits`,
  `Iwasawa.OddPrimeEtaleTwist.subsingleton_h2_zmodUnits`.
* `Iwasawa.OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup`,
  `Iwasawa.OddPrimeEtaleTwist.index_modPrimeCyclotomicSubgroup_dvd_pred`,
  `Iwasawa.OddPrimeEtaleTwist.coprime_index_modPrimeCyclotomicSubgroup_pow`,
  `Iwasawa.OddPrimeEtaleTwist.cyclotomicZModTwist`,
  `Iwasawa.OddPrimeEtaleTwist.bijective_resConj1_modPrimeCyclotomicSubgroup`,
  `Iwasawa.OddPrimeEtaleTwist.injective_res2_modPrimeCyclotomicSubgroup`,
  `Iwasawa.OddPrimeEtaleTwist.finite_h2_of_modPrimeCyclotomicSubgroup`,
  `Iwasawa.OddPrimeEtaleTwist.natCard_h2_dvd_modPrimeCyclotomicSubgroup`.
* `Iwasawa.OddPrimeEtaleTwist.conjEndH1`,
  `Iwasawa.OddPrimeEtaleTwist.conjEndH2`,
  `Iwasawa.OddPrimeEtaleTwist.principalUnitsLevelLogEquiv`,
  `Iwasawa.OddPrimeEtaleTwist.gammaPrincipalHochschildSerre_shortExact`,
  `Iwasawa.OddPrimeEtaleTwist.gammaHochschildSerre_one_shortExact`,
  `Iwasawa.OddPrimeEtaleTwist.gammaCoinvariantEquivH2OfSubsingleton`,
  `Iwasawa.OddPrimeEtaleTwist.oddPrime_cyclotomicTower_h2_bound`.
* `Iwasawa.OddPrimeEtaleTwist.CyclotomicGammaLattice`,
  `Iwasawa.OddPrimeEtaleTwist.IsNonResonantGammaTwist`,
  `Iwasawa.OddPrimeEtaleTwist.principalUnitOneAddPrime`,
  `Iwasawa.OddPrimeEtaleTwist.threeAdicRankTwoGammaLattice`,
  `Iwasawa.OddPrimeEtaleTwist.fiveAdicRankThreeGammaLattice`,
  `Iwasawa.OddPrimeEtaleTwist.nonResonant_ground_gammaLattices`,
  `Iwasawa.OddPrimeEtaleTwist.nontrivial_h2_real_dyadic_sharpness`.
-/

public section

noncomputable section

open Function Submodule TauCeti TauCeti.ContCohomology
open PaperLib.Iwasawa PaperLib.Iwasawa.ProcyclicBase PaperLib.Iwasawa.ProcyclicDescent
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity

namespace PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist

universe u v

/-! ### 1. Odd-Prime Splitting of $\mathbb{Z}_p^\times$ and $\Delta$-Vanishing -/

section OddPrimeUnitsAndDeltaVanishing

/-- For a prime $p$, the order of $\Delta_p = (\mathbb{Z}/p\mathbb{Z})^\times$ equals $p - 1$
(`\label{prop:opet-ctc-units-decomp}`). -/
theorem natCard_zmodUnits_eq_pred (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (ZMod p)ˣ = p - 1 := by
  have hNe : NeZero p := ⟨hp.out.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

/-- For every prime $p$ and exponent $n \in \mathbb{N}$, $|\Delta_p| = p - 1$ is coprime to $p^n$
(`\label{prop:opet-ctc-units-decomp}`). -/
theorem coprime_card_zmodUnits_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    Nat.Coprime (Nat.card (ZMod p)ˣ) (p ^ n) := by
  rw [natCard_zmodUnits_eq_pred p]
  refine Nat.Coprime.pow_right n (Nat.coprime_of_dvd' fun q hqp hqd1 hqdp ↦ ?_)
  rcases (Nat.dvd_prime hp.out).mp hqdp with rfl | rfl
  · exact dvd_rfl
  · have hsub : q ∣ q - (q - 1) := Nat.dvd_sub dvd_rfl hqd1
    have h1 : q - (q - 1) = 1 := by
      have hgt : 1 < q := hqp.one_lt
      omega
    rwa [h1] at hsub

/-- **Odd-prime Teichmüller–logarithmic decomposition of $\mathbb{Z}_p^\times$**: for every odd
prime $p \ne 2$, reduction modulo $p$ and the normalized $p$-adic logarithm define a topological
group isomorphism $\mathbb{Z}_p^\times \simeq_{\mathrm{t}*} (\mathbb{Z}/p\mathbb{Z})^\times \times
\mathrm{Multiplicative}\ \mathbb{Z}_p$ (`\label{prop:opet-ctc-units-decomp}`). -/
@[expose]
def oddPrimePadicUnitsDecomp (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ℤ_[p]ˣ ≃ₜ* (ZMod p)ˣ × Multiplicative ℤ_[p] :=
  let hpow : p ^ padicUnitsDepth p = p := by
    rw [padicUnitsDepth_of_ne_two hp2, pow_one]
  let eProd :
      (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p] ≃ₜ*
        (ZMod p)ˣ × Multiplicative ℤ_[p] :=
    ContinuousMulEquiv.mk
      (MulEquiv.prodCongr (Units.mapEquiv (ZMod.ringEquivCongr hpow).toMulEquiv)
        (MulEquiv.refl (Multiplicative ℤ_[p])))
      (continuous_of_discreteTopology.prodMap continuous_id)
      (continuous_of_discreteTopology.prodMap continuous_id)
  (padicIntUnitsEquivZModUnitsProd p).trans eProd

/-- First projection of `oddPrimePadicUnitsDecomp`: unit reduction modulo $p$
(`\label{prop:opet-ctc-units-decomp}`). -/
theorem oddPrimePadicUnitsDecomp_fst_val (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u : ℤ_[p]ˣ) :
    ((oddPrimePadicUnitsDecomp p hp2 u).1 : ZMod p) = PadicInt.toZMod (u : ℤ_[p]) := by
  have hpow : p ^ padicUnitsDepth p = p := by
    rw [padicUnitsDepth_of_ne_two hp2, pow_one]
  have hfst :
      ((oddPrimePadicUnitsDecomp p hp2 u).1 : ZMod p) =
        ZMod.ringEquivCongr hpow (PadicInt.toZModPow (padicUnitsDepth p) (u : ℤ_[p])) := by
    change ((Units.mapEquiv (ZMod.ringEquivCongr hpow).toMulEquiv
        (padicIntUnitsEquivZModUnitsProd p u).1 : (ZMod p)ˣ) : ZMod p) = _
    rw [padicIntUnitsEquivZModUnitsProd_apply_fst, Units.coe_mapEquiv,
      PadicInt.coe_unitsToZModPow_apply]
    rfl
  have hcast : ∀ (q m : ℕ) (hm : m = q) (z : ZMod m),
      ZMod.ringEquivCongr hm z = (ZMod.cast z : ZMod q) := by
    rintro q m rfl z
    cases m with
    | zero => simp [ZMod.ringEquivCongr]
    | succ k =>
      simp only [ZMod.cast_id', id_eq]
      rfl
  rw [hfst, hcast p (p ^ padicUnitsDepth p) hpow,
    PadicInt.cast_toZModPow_eq_toZMod (padicUnitsDepth_pos p).ne']

/-- **Normalized $p$-adic logarithm isomorphism on $\Gamma = 1 + p\mathbb{Z}_p$** for any odd prime
$p \ne 2$: `unitsPrincipal p 1 ≃ₜ* Multiplicative ℤ_[p]` (`\label{prop:opet-ctc-units-decomp}`). -/
@[expose]
def oddPrimePrincipalLogEquiv (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    unitsPrincipal p 1 ≃ₜ* Multiplicative ℤ_[p] :=
  let hdepth : 1 = padicUnitsDepth p := (padicUnitsDepth_of_ne_two hp2).symm
  let eSub : unitsPrincipal p 1 ≃* unitsPrincipal p (padicUnitsDepth p) :=
    { toFun := fun u ↦ ⟨u.1, hdepth ▸ u.2⟩
      invFun := fun v ↦ ⟨v.1, hdepth.symm ▸ v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hCont1 : Continuous eSub := Continuous.subtype_mk continuous_subtype_val _
  have hCont2 : Continuous eSub.symm := Continuous.subtype_mk continuous_subtype_val _
  (ContinuousMulEquiv.mk eSub hCont1 hCont2).trans (unitsPrincipalLogEquiv p)

/-- **Vanishing of $H^1(\Delta, M)$ on finite groups of order coprime to the torsion exponent**:
for any finite discrete topological group $\Delta$ and topological $\Delta$-module $M$ annihilated
by $e \in \mathbb{N}$ with $\gcd(|\Delta|, e) = 1$, $H^1(\Delta, M) = 0$
(`\label{thm:opet-ctc-delta-vanishing}`). -/
theorem subsingleton_h1_of_coprime_card {Δ : Type u} [Group Δ] [TopologicalSpace Δ]
    [DiscreteTopology Δ] [Finite Δ] {M : Type v} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction Δ M] [ContinuousSMul Δ M] {e : ℕ}
    (he : ∀ m : M, e • m = 0) (hcop : Nat.Coprime (Nat.card Δ) e) :
    Subsingleton (H1 Δ M) := by
  let U : Subgroup Δ := ⊥
  have hFinIdx : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hOpen : IsOpen (U : Set Δ) := isOpen_discrete _
  have hIdx : U.index = Nat.card Δ := Subgroup.index_bot
  have hcopU : Nat.Coprime U.index e := hIdx ▸ hcop
  have hinj : Injective (explicitRes1 Δ M U) :=
    explicitRes1_injective_of_coprime U hOpen he hcopU
  exact Function.Injective.subsingleton hinj

/-- **Vanishing of $H^2(\Delta, M)$ on finite groups of order coprime to the torsion exponent**:
for any finite discrete topological group $\Delta$ and topological $\Delta$-module $M$ annihilated
by $e \in \mathbb{N}$ with $\gcd(|\Delta|, e) = 1$, $H^2(\Delta, M) = 0$
(`\label{thm:opet-ctc-delta-vanishing}`). -/
theorem subsingleton_h2_of_coprime_card {Δ : Type u} [Group Δ] [TopologicalSpace Δ]
    [DiscreteTopology Δ] [Finite Δ] {M : Type v} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction Δ M] [ContinuousSMul Δ M] {e : ℕ}
    (he : ∀ m : M, e • m = 0) (hcop : Nat.Coprime (Nat.card Δ) e) :
    Subsingleton (H2 Δ M) := by
  let U : Subgroup Δ := ⊥
  have hFinIdx : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hOpen : IsOpen (U : Set Δ) := isOpen_discrete _
  have hIdx : U.index = Nat.card Δ := Subgroup.index_bot
  have hcopU : Nat.Coprime U.index e := hIdx ▸ hcop
  have hinj : Injective (explicitRes2 Δ M U) :=
    explicitRes2_injective_of_coprime U hOpen he hcopU
  exact Function.Injective.subsingleton hinj

/-- **Vanishing of $H^1(\Delta_p, M)$ on $\Delta_p = (\mathbb{Z}/p\mathbb{Z})^\times$** for every
prime $p$, level $n \in \mathbb{N}$, and topological $\Delta_p$-module $M$ killed by $p^n$
(`\label{thm:opet-ctc-delta-vanishing}`). -/
theorem subsingleton_h1_zmodUnits (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (ZMod p)ˣ M] [ContinuousSMul (ZMod p)ˣ M]
    (hkill : ∀ m : M, p ^ n • m = 0) :
    Subsingleton (H1 (ZMod p)ˣ M) := by
  have hNe : NeZero p := ⟨hp.out.ne_zero⟩
  exact subsingleton_h1_of_coprime_card hkill (coprime_card_zmodUnits_pow p n)

/-- **Vanishing of $H^2(\Delta_p, M)$ on $\Delta_p = (\mathbb{Z}/p\mathbb{Z})^\times$** (Soulé 1979,
§II.2) for every prime $p$, level $n \in \mathbb{N}$, and topological $\Delta_p$-module $M$ killed
by $p^n$ (`\label{thm:opet-ctc-delta-vanishing}`). -/
theorem subsingleton_h2_zmodUnits (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (ZMod p)ˣ M] [ContinuousSMul (ZMod p)ˣ M]
    (hkill : ∀ m : M, p ^ n • m = 0) :
    Subsingleton (H2 (ZMod p)ˣ M) := by
  have hNe : NeZero p := ⟨hp.out.ne_zero⟩
  exact subsingleton_h2_of_coprime_card hkill (coprime_card_zmodUnits_pow p n)

end OddPrimeUnitsAndDeltaVanishing

/-! ### 2. Prime-to-$p$ Cyclotomic Base Descent ($G \to H_1 = \chi^{-1}(1 + p\mathbb{Z}_p)$) -/

section ModPrimeCyclotomicDescent

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- Discrete mod-$p^n$ cyclotomic Tate-twist module $(\mathbb{Z}/p^n\mathbb{Z})(\chi^j)$ attached to
a continuous character $\chi : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$, integer weight
$j \in \mathbb{Z}$, and torsion level $n \in \mathbb{N}$ (`\label{def:opet-ctc-modp-subgroup}`). -/
abbrev cyclotomicZModTwist (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ) : Type u :=
  ZModTwist (χ ^ j) n

/-- Scalar evaluation of the $G$-action on `cyclotomicZModTwist χ j n`
(`\label{def:opet-ctc-modp-subgroup}`). -/
theorem val_smul_cyclotomicZModTwist (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ) (g : G)
    (x : cyclotomicZModTwist χ j n) :
    (g • x).val = PadicInt.toZModPow n (((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p])) * x.val := by
  rw [ZModTwist.val_smul, charScalar_apply, ContinuousMonoidHom.zpow_apply]

/-- The open normal subgroup $H_1(\chi) := \chi^{-1}(1 + p\mathbb{Z}_p) \trianglelefteq G$ cutting
out the prime-level cyclotomic subextension $F(\mu_p) / F$ of degree dividing $p - 1$
(`\label{def:opet-ctc-modp-subgroup}`). -/
@[expose]
def modPrimeCyclotomicSubgroup (χ : G →ₜ* ℤ_[p]ˣ) : Subgroup G :=
  (((PadicInt.unitsToZModPow (p := p) 1).comp χ).toMonoidHom).ker

/-- Membership in `modPrimeCyclotomicSubgroup χ` characterizes membership of $\chi(g)$ in
$1 + p\mathbb{Z}_p$ (`\label{def:opet-ctc-modp-subgroup}`). -/
@[scoped simp]
theorem mem_modPrimeCyclotomicSubgroup_iff (χ : G →ₜ* ℤ_[p]ˣ) {g : G} :
    g ∈ modPrimeCyclotomicSubgroup χ ↔ χ g ∈ unitsPrincipal p 1 := by
  simp [modPrimeCyclotomicSubgroup, unitsToZModPow_eq_one_iff]

/-- Normality of `modPrimeCyclotomicSubgroup χ` in $G$. -/
scoped instance instNormalModPrimeCyclotomicSubgroup (χ : G →ₜ* ℤ_[p]ˣ) :
    (modPrimeCyclotomicSubgroup χ).Normal :=
  MonoidHom.normal_ker _

/-- Openness of `modPrimeCyclotomicSubgroup χ` in $G$ (`\label{prop:opet-ctc-modp-descent}`). -/
theorem isOpen_modPrimeCyclotomicSubgroup (χ : G →ₜ* ℤ_[p]ˣ) :
    IsOpen (modPrimeCyclotomicSubgroup χ : Set G) := by
  have hEq : (modPrimeCyclotomicSubgroup χ : Set G) = χ ⁻¹' (unitsPrincipal p 1 : Set ℤ_[p]ˣ) := by
    ext g
    exact mem_modPrimeCyclotomicSubgroup_iff χ
  rw [hEq]
  exact (isOpen_unitsPrincipal p 1).preimage χ.continuous

/-- Closedness of `modPrimeCyclotomicSubgroup χ` in $G$ (`\label{prop:opet-ctc-modp-descent}`). -/
theorem isClosed_modPrimeCyclotomicSubgroup (χ : G →ₜ* ℤ_[p]ˣ) :
    IsClosed (modPrimeCyclotomicSubgroup χ : Set G) := by
  have hEq : (modPrimeCyclotomicSubgroup χ : Set G) = χ ⁻¹' (unitsPrincipal p 1 : Set ℤ_[p]ˣ) := by
    ext g
    exact mem_modPrimeCyclotomicSubgroup_iff χ
  rw [hEq]
  exact (isClosed_unitsPrincipal p 1).preimage χ.continuous

/-- The index $[G : H_1(\chi)]$ divides $p - 1$ (`\label{prop:opet-ctc-modp-descent}`). -/
theorem index_modPrimeCyclotomicSubgroup_dvd_pred (χ : G →ₜ* ℤ_[p]ˣ) :
    (modPrimeCyclotomicSubgroup χ).index ∣ p - 1 := by
  have hNe1 : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
  let φ : G →* (ZMod (p ^ 1))ˣ := ((PadicInt.unitsToZModPow (p := p) 1).comp χ).toMonoidHom
  have hcard : (modPrimeCyclotomicSubgroup χ).index = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hdvd : Nat.card φ.range ∣ Nat.card (ZMod (p ^ 1))ˣ :=
    Subgroup.card_subgroup_dvd_card φ.range
  have htot : Nat.card (ZMod (p ^ 1))ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp.out]
  rw [hcard]
  exact htot ▸ hdvd

/-- Finite-index instance on `modPrimeCyclotomicSubgroup χ`
(`\label{prop:opet-ctc-modp-descent}`). -/
scoped instance instFiniteIndexModPrimeCyclotomicSubgroup (χ : G →ₜ* ℤ_[p]ˣ) :
    (modPrimeCyclotomicSubgroup χ).FiniteIndex :=
  ⟨fun h0 ↦ by
    have hdvd := index_modPrimeCyclotomicSubgroup_dvd_pred χ
    rw [h0, zero_dvd_iff] at hdvd
    exact Nat.sub_ne_zero_of_lt hp.out.one_lt hdvd⟩

/-- For every $n \in \mathbb{N}$, $[G : H_1(\chi)]$ is coprime to $p^n$
(`\label{prop:opet-ctc-modp-descent}`). -/
theorem coprime_index_modPrimeCyclotomicSubgroup_pow (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) :
    Nat.Coprime (modPrimeCyclotomicSubgroup χ).index (p ^ n) := by
  have hcop : Nat.Coprime (p - 1) (p ^ n) := by
    rw [← natCard_zmodUnits_eq_pred p]
    exact coprime_card_zmodUnits_pow p n
  exact hcop.coprime_dvd_left (index_modPrimeCyclotomicSubgroup_dvd_pred χ)

/-- **Degree-one prime-to-$p$ cyclotomic descent**: restriction induces a bijection
$H^1(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^j)) \xrightarrow{\sim}
H^1(H_1(\chi), (\mathbb{Z}/p^n\mathbb{Z})(\chi^j))^{G / H_1(\chi)}$
(`\label{prop:opet-ctc-modp-descent}`). -/
theorem bijective_resConj1_modPrimeCyclotomicSubgroup [IsTopologicalGroup G]
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ) :
    Bijective (explicitResConj1 G (cyclotomicZModTwist χ j n) (modPrimeCyclotomicSubgroup χ)) :=
  explicitResConj1_bijective_of_coprime (modPrimeCyclotomicSubgroup χ)
    (isOpen_modPrimeCyclotomicSubgroup χ) (ZModTwist.pow_nsmul_eq_zero (χ ^ j) n)
    (coprime_index_modPrimeCyclotomicSubgroup_pow χ n)

/-- **Degree-two prime-to-$p$ cyclotomic injection**: restriction
$H^2(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^j)) \to H^2(H_1(\chi), (\mathbb{Z}/p^n\mathbb{Z})(\chi^j))$
is unconditionally injective (`\label{prop:opet-ctc-modp-descent}`). -/
theorem injective_res2_modPrimeCyclotomicSubgroup [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ) :
    Injective (explicitRes2 G (cyclotomicZModTwist χ j n) (modPrimeCyclotomicSubgroup χ)) :=
  explicitRes2_injective_of_coprime (modPrimeCyclotomicSubgroup χ)
    (isOpen_modPrimeCyclotomicSubgroup χ) (ZModTwist.pow_nsmul_eq_zero (χ ^ j) n)
    (coprime_index_modPrimeCyclotomicSubgroup_pow χ n)

/-- **Degree-two finiteness descent from $H_1(\chi)$ to $G$**
(`\label{prop:opet-ctc-modp-descent}`). -/
theorem finite_h2_of_modPrimeCyclotomicSubgroup [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ)
    (hfin : Finite (H2 (modPrimeCyclotomicSubgroup χ) (cyclotomicZModTwist χ j n))) :
    Finite (H2 G (cyclotomicZModTwist χ j n)) :=
  @finite_H2_of_coprime_open G _ _ _ _ _ _ _ _ _ (modPrimeCyclotomicSubgroup χ) (p ^ n) _
    (isOpen_modPrimeCyclotomicSubgroup χ) (ZModTwist.pow_nsmul_eq_zero (χ ^ j) n)
    (coprime_index_modPrimeCyclotomicSubgroup_pow χ n) hfin

/-- **Degree-two `Nat.card` divisibility from $H_1(\chi)$ to $G$**:
$\#H^2(G, M_n(j)) \mid \#H^2(H_1(\chi), M_n(j))$ (`\label{prop:opet-ctc-modp-descent}`). -/
theorem natCard_h2_dvd_modPrimeCyclotomicSubgroup [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (n : ℕ) :
    Nat.card (H2 G (cyclotomicZModTwist χ j n)) ∣
      Nat.card (H2 (modPrimeCyclotomicSubgroup χ) (cyclotomicZModTwist χ j n)) :=
  natCard_H2_dvd_of_coprime_open (modPrimeCyclotomicSubgroup χ)
    (isOpen_modPrimeCyclotomicSubgroup χ) (ZModTwist.pow_nsmul_eq_zero (χ ^ j) n)
    (coprime_index_modPrimeCyclotomicSubgroup_pow χ n)

end ModPrimeCyclotomicDescent

/-! ### 3. $\Gamma = 1 + p\mathbb{Z}_p$ Hochschild–Serre Coinvariant/Invariant Exact Sequence -/

section GammaHochschildSerre

/-- Degree-one conjugation endomorphism $(g)_* : H^1(H, M) \to_{\mathbb{Z}} H^1(H, M)$ for a normal
subgroup $H \trianglelefteq K$ and $g \in K$ (`\label{thm:opet-ctc-gamma-hs}`). -/
@[expose]
def conjEndH1 {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (H : Subgroup K) [H.Normal] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction K M] [ContinuousSMul K M] (g : K) :
    H1 H M →ₗ[ℤ] H1 H M :=
  (explicitConj1 H g).toIntLinearMap

/-- Degree-two conjugation endomorphism $(g)_* : H^2(H, M) \to_{\mathbb{Z}} H^2(H, M)$ for a normal
subgroup $H \trianglelefteq K$ and $g \in K$ (`\label{thm:opet-ctc-gamma-hs}`). -/
@[expose]
def conjEndH2 {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (H : Subgroup K) [H.Normal] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction K M] [ContinuousSMul K M] (g : K) :
    H2 H M →ₗ[ℤ] H2 H M :=
  (explicitConj2 H g).toIntLinearMap

/-- Topological group isomorphism $1 + p^{e + 1}\mathbb{Z}_p \simeq_{\mathrm{t}*}
\mathrm{Multiplicative}\ \mathbb{Z}_p$ at any positive principal-unit depth $e + 1$ for an odd prime
$p \ne 2$, obtained by dividing the level-$1$ $p$-adic logarithm by $p^e$
(`\label{thm:opet-ctc-gamma-hs}`). -/
@[expose]
def principalUnitsLevelLogEquiv (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ) :
    unitsPrincipal p (e + 1) ≃ₜ* Multiplicative ℤ_[p] := by
  let scaleMap : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ e)
  have hScaleCont : Continuous scaleMap := continuous_const.mul continuous_id
  have hScaleInj : Injective scaleMap :=
    mul_right_injective₀ (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hMem : ∀ z : ℤ_[p],
      (oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd (scaleMap z)) ∈
        (unitsPrincipal p (e + 1)).subgroupOf (unitsPrincipal p 1) := by
    intro z
    have hpow :
        (oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd (scaleMap z)) =
          ((oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd z)) ^ (p ^ e) := by
      apply (oddPrimePrincipalLogEquiv p hp2).injective
      rw [ContinuousMulEquiv.apply_symm_apply, map_pow, ContinuousMulEquiv.apply_symm_apply]
      change Multiplicative.ofAdd ((p : ℤ_[p]) ^ e * z) = (Multiplicative.ofAdd z) ^ (p ^ e)
      rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, smul_eq_mul]
    rw [Subgroup.mem_subgroupOf, hpow, Subgroup.coe_pow]
    have hmem1 := pow_pow_mem_unitsPrincipal (by omega : 1 ≤ 1)
      ((oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd z)).2 e
    rwa [Nat.add_comm 1 e] at hmem1
  have hSurj : ∀ u : unitsPrincipal p (e + 1),
      ∃ z : ℤ_[p],
        ((oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd (scaleMap z)) : ℤ_[p]ˣ) =
          (u : ℤ_[p]ˣ) := by
    intro u
    have hu1 : (u : ℤ_[p]ˣ) ∈ unitsPrincipal p 1 :=
      unitsPrincipal_antitone p (by omega : 1 ≤ e + 1) u.2
    let w : ℤ_[p] := (oddPrimePrincipalLogEquiv p hp2 ⟨u.1, hu1⟩).toAdd
    by_cases hw0 : w = 0
    · refine ⟨0, ?_⟩
      have hu_eq : (⟨u.1, hu1⟩ : unitsPrincipal p 1) = 1 := by
        apply (oddPrimePrincipalLogEquiv p hp2).injective
        rw [map_one]
        exact Multiplicative.toAdd.injective hw0
      have hu_val : (u : ℤ_[p]ˣ) = 1 := congrArg Subtype.val hu_eq
      rw [map_zero, ofAdd_zero, map_one, OneMemClass.coe_one, hu_val]
    · have hdiv : ((p : ℤ_[p]) ^ e) ∣ w := by
        by_contra hndvd
        obtain ⟨k, z0, hz0_unit, hw_eq⟩ :
            ∃ (k : ℕ) (z0 : ℤ_[p]), IsUnit z0 ∧ w = (p : ℤ_[p]) ^ k * z0 := by
          obtain ⟨k, u0, hu0⟩ :=
            IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw0 PadicInt.irreducible_p
          exact ⟨k, (u0 : ℤ_[p]), u0.isUnit, hu0.trans (mul_comm _ _)⟩
        have hk_lt : k < e := by
          by_contra hge
          exact hndvd ((pow_dvd_pow (p : ℤ_[p]) (not_lt.mp hge)).trans ⟨z0, hw_eq⟩)
        let v0 : unitsPrincipal p 1 :=
          (oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd z0)
        have hv0_not : (v0 : ℤ_[p]ˣ) ∉ unitsPrincipal p 2 := by
          intro hv2
          obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], z0 = (p : ℤ_[p]) * y := by
            have himg : Subgroup.map (powMonoidHom p) (unitsPrincipal p 1) =
                unitsPrincipal p 2 :=
              map_powMonoidHom_unitsPrincipal (p := p) (f := 1) (by omega)
                (fun h2 ↦ absurd h2 hp2)
            have hx_mem : (v0 : ℤ_[p]ˣ) ∈ Subgroup.map (powMonoidHom p) (unitsPrincipal p 1) :=
              himg.symm ▸ hv2
            obtain ⟨q, hq1, hqx⟩ := Subgroup.mem_map.mp hx_mem
            have hqv0 : (⟨q, hq1⟩ : unitsPrincipal p 1) ^ p = v0 := Subtype.ext hqx
            have hlog := congrArg (fun t ↦ (oddPrimePrincipalLogEquiv p hp2 t).toAdd) hqv0
            rw [map_pow, toAdd_pow, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd,
              ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_eq_mul] at hlog
            exact ⟨(oddPrimePrincipalLogEquiv p hp2 ⟨q, hq1⟩).toAdd, hlog.symm⟩
          exact PadicInt.p_nonunit (isUnit_of_dvd_unit ⟨y, hy⟩ hz0_unit)
        have hw_pow : (⟨u.1, hu1⟩ : unitsPrincipal p 1) = v0 ^ (p ^ k) := by
          apply (oddPrimePrincipalLogEquiv p hp2).injective
          rw [map_pow]
          change Multiplicative.ofAdd w = (oddPrimePrincipalLogEquiv p hp2 v0) ^ (p ^ k)
          rw [ContinuousMulEquiv.apply_symm_apply, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p],
            Nat.cast_pow, smul_eq_mul, ← hw_eq]
        have hnot_kp2 : (u : ℤ_[p]ˣ) ∉ unitsPrincipal p (1 + k + 1) := by
          have h1 := pow_pow_notMem_unitsPrincipal (p := p) (f := 1) (by omega)
            (fun h2 ↦ absurd h2 hp2) v0.2 hv0_not k
          have hcoe : (v0 : ℤ_[p]ˣ) ^ (p ^ k) = (u : ℤ_[p]ˣ) := by
            simpa [Subgroup.coe_pow] using congrArg Subtype.val hw_pow.symm
          rwa [hcoe] at h1
        exact hnot_kp2 (unitsPrincipal_antitone p (by omega : 1 + k + 1 ≤ e + 1) u.2)
      obtain ⟨z, hz_eq⟩ := hdiv
      refine ⟨z, ?_⟩
      have hsymm :
          (oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd (scaleMap z)) =
            ⟨u.1, hu1⟩ := by
        apply (oddPrimePrincipalLogEquiv p hp2).injective
        rw [ContinuousMulEquiv.apply_symm_apply]
        exact Multiplicative.toAdd.injective (hz_eq.symm)
      exact congrArg Subtype.val hsymm
  let homeoMult : ℤ_[p] ≃ₜ Multiplicative ℤ_[p] :=
    { toEquiv := Multiplicative.ofAdd
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  let invMap : Multiplicative ℤ_[p] →* unitsPrincipal p (e + 1) :=
    { toFun := fun m ↦
        ⟨((oddPrimePrincipalLogEquiv p hp2).symm
            (Multiplicative.ofAdd (scaleMap m.toAdd)) : ℤ_[p]ˣ),
          hMem m.toAdd⟩
      map_one' := Subtype.ext (by simp [scaleMap])
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        change (((oddPrimePrincipalLogEquiv p hp2).symm
            (Multiplicative.ofAdd (scaleMap (x * y).toAdd)) : unitsPrincipal p 1) : ℤ_[p]ˣ) =
          (((oddPrimePrincipalLogEquiv p hp2).symm
            (Multiplicative.ofAdd (scaleMap x.toAdd)) : unitsPrincipal p 1) : ℤ_[p]ˣ) *
          (((oddPrimePrincipalLogEquiv p hp2).symm
            (Multiplicative.ofAdd (scaleMap y.toAdd)) : unitsPrincipal p 1) : ℤ_[p]ˣ)
        rw [toAdd_mul, map_add, ofAdd_add, map_mul, Subgroup.coe_mul] }
  have hInvCont : Continuous invMap :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp ((oddPrimePrincipalLogEquiv p hp2).symm.continuous.comp
        (homeoMult.continuous.comp (hScaleCont.comp homeoMult.symm.continuous)))) _
  have hInvBij : Bijective invMap := by
    refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
    · have hval : ((invMap x : unitsPrincipal p (e + 1)) : ℤ_[p]ˣ) =
          ((invMap y : unitsPrincipal p (e + 1)) : ℤ_[p]ˣ) :=
        congrArg Subtype.val hxy
      have h1 : (oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd (scaleMap x.toAdd)) =
          (oddPrimePrincipalLogEquiv p hp2).symm (Multiplicative.ofAdd (scaleMap y.toAdd)) :=
        Subtype.ext hval
      exact Multiplicative.toAdd.injective
        (hScaleInj (Multiplicative.ofAdd.injective
          ((oddPrimePrincipalLogEquiv p hp2).symm.injective h1)))
    · obtain ⟨z, hz⟩ := hSurj u
      exact ⟨Multiplicative.ofAdd z, Subtype.ext hz⟩
  have hCompact : CompactSpace (Multiplicative ℤ_[p]) := homeoMult.compactSpace
  let eMul : Multiplicative ℤ_[p] ≃* unitsPrincipal p (e + 1) :=
    MulEquiv.ofBijective invMap hInvBij
  exact (ContinuousMulEquiv.mk eMul hInvCont
    (hInvCont.continuous_symm_of_equiv_compact_to_t2 (f := eMul.toEquiv))).symm

/-- **Hochschild–Serre coinvariant/invariant exact sequence along
$\Gamma_e = 1 + p^{e+1}\mathbb{Z}_p$**
(Soulé 1979, §II.2, Proposition 2): for an odd prime $p \ne 2$, a profinite group $K$, a closed
normal subgroup $N \trianglelefteq K$ with $K / N \simeq_{\mathrm{t}*} 1 + p^{e+1}\mathbb{Z}_p$, any
lift $\gamma_0 \in K$ of the topological generator of $K / N$, and any discrete $p$-primary torsion
$K$-module $M$, there is a short exact sequence
$$0 \longrightarrow H^1(N, M)_{\gamma_0} \longrightarrow H^2(K, M) \longrightarrow
  H^2(N, M)^{\gamma_0} \longrightarrow 0$$
(`\label{thm:opet-ctc-gamma-hs}`). -/
theorem gammaPrincipalHochschildSerre_shortExact {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ)
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [TotallyDisconnectedSpace K]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction K M] [ContinuousSMul K M]
    (N : Subgroup K) [N.Normal] [IsClosed (N : Set K)]
    (ψ : (K ⧸ N) ≃ₜ* unitsPrincipal p (e + 1)) (hM : IsAddPGroup p M)
    (γ₀ : K)
    (hγ₀ : (γ₀ : K ⧸ N) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 e)).symm (Multiplicative.ofAdd 1)) :
    ∃ (ι : coinvariants (conjEndH1 N M γ₀) →+ H2 K M)
      (π : H2 K M →+ invariants (conjEndH2 N M γ₀)),
      Injective ι ∧ Exact ι π ∧ Surjective π := by
  let κ : (K ⧸ N) ≃ₜ* Multiplicative ℤ_[p] := ψ.trans (principalUnitsLevelLogEquiv p hp2 e)
  let γ : K ⧸ N := κ.symm (Multiplicative.ofAdd 1)
  have hγ_eq : (γ₀ : K ⧸ N) = γ := hγ₀
  obtain ⟨f, g, hf_inj, hfg_ex, hg_surj⟩ := hochschildSerre_zpQuotient_shortExact N κ hM
  let d1 := discreteH1Equiv N M
  let d2 := discreteH2Equiv N M
  let endD1 : DiscreteH1 N M →ₗ[ℤ] DiscreteH1 N M :=
    @intSmulEnd (K ⧸ N) _ γ (DiscreteH1 N M) _ (ProcyclicDescent.instDistribMulActionQuotH1 N)
  let endD2 : DiscreteH2 N M →ₗ[ℤ] DiscreteH2 N M :=
    @intSmulEnd (K ⧸ N) _ γ (DiscreteH2 N M) _ (ProcyclicDescent.instDistribMulActionQuotH2 N)
  have hcomm1 : ∀ x : DiscreteH1 N M, d1 (endD1 x) = conjEndH1 N M γ₀ (d1 x) := by
    intro x
    change d1 ((@SMul.smul (K ⧸ N) (DiscreteH1 N M)
      (ProcyclicDescent.instDistribMulActionQuotH1 N).toSMul γ x)) = explicitConj1 N γ₀ (d1 x)
    rw [← hγ_eq]
    exact ProcyclicDescent.discreteH1_quot_smul_mk N γ₀ x
  have hcomm2 : ∀ x : DiscreteH2 N M, d2 (endD2 x) = conjEndH2 N M γ₀ (d2 x) := by
    intro x
    change d2 ((@SMul.smul (K ⧸ N) (DiscreteH2 N M)
      (ProcyclicDescent.instDistribMulActionQuotH2 N).toSMul γ x)) = explicitConj2 N γ₀ (d2 x)
    rw [← hγ_eq]
    exact ProcyclicDescent.discreteH2_quot_smul_mk N γ₀ x
  let d1Lin : DiscreteH1 N M ≃ₗ[ℤ] H1 N M := d1.toIntLinearEquiv
  let d2Lin : DiscreteH2 N M ≃ₗ[ℤ] H2 N M := d2.toIntLinearEquiv
  have hRange1 :
      Submodule.map d1Lin.toLinearMap (LinearMap.range (augMap endD1)) =
        LinearMap.range (augMap (conjEndH1 N M γ₀)) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, augMap_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      exact ⟨d1 x, by simp [d1Lin, hcomm1 x]⟩
    · rintro ⟨z, rfl⟩
      refine ⟨endD1 (d1.symm z) - d1.symm z, ⟨d1.symm z, rfl⟩, ?_⟩
      simp [d1Lin, hcomm1 (d1.symm z)]
  let eCoinv : coinvariants endD1 ≃+ coinvariants (conjEndH1 N M γ₀) :=
    (Submodule.Quotient.equiv _ _ d1Lin hRange1).toAddEquiv
  have hKer2 :
      Submodule.map d2Lin.toLinearMap (invariants endD2) = invariants (conjEndH2 N M γ₀) := by
    ext y
    simp only [Submodule.mem_map, mem_invariants_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      have hc := hcomm2 x
      rw [hx] at hc
      exact hc.symm
    · intro hy
      refine ⟨d2.symm y, d2.injective ?_, d2.apply_symm_apply y⟩
      rw [hcomm2 (d2.symm y), d2.apply_symm_apply, hy]
  let eInv : invariants endD2 ≃+ invariants (conjEndH2 N M γ₀) :=
    ((d2Lin.submoduleMap (invariants endD2)).trans (LinearEquiv.ofEq _ _ hKer2)).toAddEquiv
  refine ⟨f.comp eCoinv.symm.toAddMonoidHom, eInv.toAddMonoidHom.comp g,
    hf_inj.comp eCoinv.symm.injective, fun x ↦ ?_, eInv.surjective.comp hg_surj⟩
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff]
  rw [hfg_ex x]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨eCoinv u, by simpa using hu⟩, fun ⟨v, hv⟩ ↦ ⟨eCoinv.symm v, hv⟩⟩

/-- Depth-$1$ specialization to $\Gamma = 1 + p\mathbb{Z}_p$ (`unitsPrincipal p 1`) for an odd prime
$p \ne 2$ (`\label{thm:opet-ctc-gamma-hs}`). -/
theorem gammaHochschildSerre_one_shortExact {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [TotallyDisconnectedSpace K]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction K M] [ContinuousSMul K M]
    (N : Subgroup K) [N.Normal] [IsClosed (N : Set K)]
    (ψ : (K ⧸ N) ≃ₜ* unitsPrincipal p 1) (hM : IsAddPGroup p M)
    (γ₀ : K)
    (hγ₀ : (γ₀ : K ⧸ N) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 0)).symm (Multiplicative.ofAdd 1)) :
    ∃ (ι : coinvariants (conjEndH1 N M γ₀) →+ H2 K M)
      (π : H2 K M →+ invariants (conjEndH2 N M γ₀)),
      Injective ι ∧ Exact ι π ∧ Surjective π :=
  gammaPrincipalHochschildSerre_shortExact hp2 0 M N ψ hM γ₀ hγ₀

/-- **Unobstructed $\Gamma$-coinvariant isomorphism** when $H^2(N, M)^{\gamma_0} = 0$:
$H^1(N, M)_{\gamma_0} \simeq_+ H^2(K, M)$ (`\label{thm:opet-ctc-gamma-hs}`). -/
@[expose]
def gammaCoinvariantEquivH2OfSubsingleton {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ)
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [TotallyDisconnectedSpace K]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction K M] [ContinuousSMul K M]
    (N : Subgroup K) [N.Normal] [IsClosed (N : Set K)]
    (ψ : (K ⧸ N) ≃ₜ* unitsPrincipal p (e + 1)) (hM : IsAddPGroup p M)
    (γ₀ : K)
    (hγ₀ : (γ₀ : K ⧸ N) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 e)).symm (Multiplicative.ofAdd 1))
    (hSub : Subsingleton (invariants (conjEndH2 N M γ₀))) :
    coinvariants (conjEndH1 N M γ₀) ≃+ H2 K M := by
  let hex := Classical.choose_spec (gammaPrincipalHochschildSerre_shortExact hp2 e M N ψ hM γ₀ hγ₀)
  let ι := Classical.choose (gammaPrincipalHochschildSerre_shortExact hp2 e M N ψ hM γ₀ hγ₀)
  let π := Classical.choose hex
  have hspec := Classical.choose_spec hex
  refine AddEquiv.ofBijective ι ⟨hspec.1, fun y ↦ ?_⟩
  have hπ0 : π y = 0 := hSub.elim (π y) 0
  exact (hspec.2.1 y).mp hπ0

/-- **Two-step odd-prime $\mathbb{Z}_p^\times$-cyclotomic tower bound on $H^2(G, M_n(j))$**
(Soulé 1979, *Invent. Math.* **55**, §§II.1–II.2): for any odd prime $p \ne 2$, weight $j \ge 2$,
profinite group $G$, continuous character $\chi : G \to_{\mathrm{t}*} \mathbb{Z}_p^\times$, and
closed normal subgroup $H_\infty \trianglelefteq H_1(\chi)$ with
$H_1(\chi) / H_\infty \simeq_{\mathrm{t}*} 1 + p^{e + 1}\mathbb{Z}_p$, finiteness of
$H^1(H_\infty, M_n(j))_{\gamma_0}$ and $H^2(H_\infty, M_n(j))^{\gamma_0}$ implies finiteness of
$H^2(G, M_n(j))$ and bounds its cardinality by their product
(`\label{thm:opet-ctc-two-step-bound}`). -/
theorem oddPrime_cyclotomicTower_h2_bound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {j : ℕ} (hj : 2 ≤ j)
    (e n : ℕ) {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (Hinf : Subgroup (modPrimeCyclotomicSubgroup χ)) [Hinf.Normal]
    [IsClosed (Hinf : Set (modPrimeCyclotomicSubgroup χ))]
    (ψ : (modPrimeCyclotomicSubgroup χ ⧸ Hinf) ≃ₜ* unitsPrincipal p (e + 1))
    (γ₀ : modPrimeCyclotomicSubgroup χ)
    (hγ₀ : (γ₀ : modPrimeCyclotomicSubgroup χ ⧸ Hinf) =
      (ψ.trans (principalUnitsLevelLogEquiv p hp2 e)).symm (Multiplicative.ofAdd 1))
    (hFinC : Finite (coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)))
    (hFinI : Finite (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀))) :
    j ≠ 0 ∧
      Finite (H2 G (cyclotomicZModTwist χ (j : ℤ) n)) ∧
      Nat.card (H2 G (cyclotomicZModTwist χ (j : ℤ) n)) ≤
        Nat.card (coinvariants (conjEndH1 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) *
          Nat.card (invariants (conjEndH2 Hinf (cyclotomicZModTwist χ (j : ℤ) n) γ₀)) := by
  have hj0 : j ≠ 0 := by omega
  let H1G := modPrimeCyclotomicSubgroup χ
  let Mn := cyclotomicZModTwist χ (j : ℤ) n
  have hCompactH1 : CompactSpace H1G :=
    isCompact_iff_compactSpace.mp (isClosed_modPrimeCyclotomicSubgroup χ).isCompact
  have hPGrp : IsAddPGroup p Mn := ZModTwist.isAddPGroup (χ ^ (j : ℤ)) n
  obtain ⟨ι, π, hι_inj, h_ex, hπ_surj⟩ :=
    gammaPrincipalHochschildSerre_shortExact hp2 e Mn Hinf ψ hPGrp γ₀ hγ₀
  let ftC : Fintype (coinvariants (conjEndH1 Hinf Mn γ₀)) := Fintype.ofFinite _
  let ftI : Fintype (invariants (conjEndH2 Hinf Mn γ₀)) := Fintype.ofFinite _
  have hFinH1 : Finite (H2 H1G Mn) :=
    (AddGroup.fintypeOfKerLeRange ι π fun x hx ↦ (h_ex x).mp hx).finite
  have hFinG : Finite (H2 G Mn) := finite_h2_of_modPrimeCyclotomicSubgroup χ (j : ℤ) n hFinH1
  have hCardH1 :
      Nat.card (H2 H1G Mn) =
        Nat.card (coinvariants (conjEndH1 Hinf Mn γ₀)) *
          Nat.card (invariants (conjEndH2 Hinf Mn γ₀)) := by
    rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := π) hπ_surj,
      AddMonoidHom.exact_iff.mp h_ex]
    change Nat.card (Set.range ι) * Nat.card (invariants (conjEndH2 Hinf Mn γ₀)) = _
    rw [Nat.card_congr (Equiv.ofInjective ι hι_inj).symm]
  have hLe : Nat.card (H2 G Mn) ≤ Nat.card (H2 H1G Mn) :=
    Nat.le_of_dvd (@Nat.card_pos _ inferInstance hFinH1)
      (natCard_h2_dvd_modPrimeCyclotomicSubgroup χ (j : ℤ) n)
  exact ⟨hj0, hFinG, hLe.trans_eq hCardH1⟩

end GammaHochschildSerre

/-! ### 4. General-Rank $\Gamma$-Twist Lattices, Ground Realizations, and Sharpness -/

section GroundGammaLatticesAndSharpness

/-- Pure-data twisted $\Gamma$-operator on a rank-$r$ free $\mathbb{Z}_p$-lattice `(Fin r → ℤ_[p])`
carrying a cyclotomic unit `cyclotomicUnit : ℤ_[p]ˣ`, integer weight `twistWeight : ℕ`, and base
$\Gamma$-endomorphism `baseOperator` (`\label{def:opet-ctc-gamma-lattice}`). -/
@[scoped ext]
structure CyclotomicGammaLattice (p : ℕ) [Fact p.Prime] (r : ℕ) : Type where
  /-- Principal or cyclotomic unit $u = \chi(\gamma) \in \mathbb{Z}_p^\times$. -/
  cyclotomicUnit : ℤ_[p]ˣ
  /-- Nonnegative cyclotomic twist weight $j \in \mathbb{N}$. -/
  twistWeight : ℕ
  /-- Underlying untwisted $\mathbb{Z}_p$-linear $\Gamma$-endomorphism on $\mathbb{Z}_p^r$. -/
  baseOperator : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p])

namespace CyclotomicGammaLattice

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

/-- The $j$-twisted $\Gamma$-endomorphism $u^j \cdot T : \mathbb{Z}_p^r \to_{\mathbb{Z}_p}
\mathbb{Z}_p^r$ (`\label{def:opet-ctc-gamma-lattice}`). -/
@[expose]
def twistedOperator (L : CyclotomicGammaLattice p r) :
    (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  (((L.cyclotomicUnit ^ L.twistWeight : ℤ_[p]ˣ) : ℤ_[p])) • L.baseOperator

/-- Pointwise evaluation of `CyclotomicGammaLattice.twistedOperator`
(`\label{def:opet-ctc-gamma-lattice}`). -/
@[scoped simp]
theorem twistedOperator_apply (L : CyclotomicGammaLattice p r) (v : Fin r → ℤ_[p]) :
    L.twistedOperator v =
      (((L.cyclotomicUnit ^ L.twistWeight : ℤ_[p]ˣ) : ℤ_[p])) • L.baseOperator v :=
  rfl

/-- Shifted augmentation operator $u^j T - \mathrm{id}$ whose cokernel computes twisted
$\Gamma$-coinvariants (`\label{def:opet-ctc-gamma-lattice}`). -/
@[expose]
def twistedAugmentation (L : CyclotomicGammaLattice p r) :
    (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  L.twistedOperator - LinearMap.id

end CyclotomicGammaLattice

/-- Non-resonance predicate asserting $2 \le r$, $2 \le j$,
$u \in 1 + p\mathbb{Z}_p \setminus \{1\}$, and injectivity of `L.twistedAugmentation`
(`\label{def:opet-ctc-gamma-lattice}`). -/
@[expose]
def IsNonResonantGammaTwist {p : ℕ} [Fact p.Prime] {r : ℕ}
    (L : CyclotomicGammaLattice p r) : Prop :=
  2 ≤ r ∧ 2 ≤ L.twistWeight ∧ L.cyclotomicUnit ∈ unitsPrincipal p 1 ∧ L.cyclotomicUnit ≠ 1 ∧
    Injective L.twistedAugmentation

/-- Canonical principal unit $1 + p \in \mathbb{Z}_p^\times$ for any prime $p$
(`\label{def:opet-ctc-gamma-lattice}`). -/
@[expose]
def principalUnitOneAddPrime (p : ℕ) [hp : Fact p.Prime] : ℤ_[p]ˣ :=
  Units.oneSub (-(p : ℤ_[p])) <| by
    rw [norm_neg, PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)

/-- Underlying $\mathbb{Z}_p$-value of `principalUnitOneAddPrime p` equals $1 + p$
(`\label{def:opet-ctc-gamma-lattice}`). -/
@[scoped simp]
theorem coe_principalUnitOneAddPrime (p : ℕ) [Fact p.Prime] :
    ((principalUnitOneAddPrime p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := by
  simp [principalUnitOneAddPrime, sub_neg_eq_add]

/-- Scoped `Fact (Nat.Prime 5)` instance for closed $5$-adic ground realizations
(`\label{def:opet-ctc-gamma-lattice}`). -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **Closed ground producer 1 (`p = 3`, rank `r = 2`, weight `j = 2`)**: $3$-adic rank-$2$
cyclotomic $\Gamma$-lattice with $u = 1 + 3 = 4 \in 1 + 3\mathbb{Z}_3$ and identity base action
(`\label{def:opet-ctc-gamma-lattice}`). -/
@[expose]
def threeAdicRankTwoGammaLattice : CyclotomicGammaLattice 3 2 where
  cyclotomicUnit := principalUnitOneAddPrime 3
  twistWeight := 2
  baseOperator := LinearMap.id

/-- **Closed ground producer 2 (`p = 5`, rank `r = 3`, weight `j = 2`)**: $5$-adic rank-$3$
cyclotomic $\Gamma$-lattice with $u = 1 + 5 = 6 \in 1 + 5\mathbb{Z}_5$ and identity base action
(`\label{def:opet-ctc-gamma-lattice}`). -/
@[expose]
def fiveAdicRankThreeGammaLattice : CyclotomicGammaLattice 5 3 where
  cyclotomicUnit := principalUnitOneAddPrime 5
  twistWeight := 2
  baseOperator := LinearMap.id

private theorem nonResonant_id_oneAddPrime (p r j : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 2 ≤ r) (hj : 2 ≤ j) :
    IsNonResonantGammaTwist
      ({ cyclotomicUnit := principalUnitOneAddPrime p
         twistWeight := j
         baseOperator := LinearMap.id } : CyclotomicGammaLattice p r) := by
  have huMem : principalUnitOneAddPrime p ∈ unitsPrincipal p 1 := by
    rw [mem_unitsPrincipal_iff, pow_one, coe_principalUnitOneAddPrime, add_sub_cancel_left]
  have huNe1 : principalUnitOneAddPrime p ≠ 1 := by
    intro h1
    have hval := congrArg (fun u : ℤ_[p]ˣ ↦ (u : ℤ_[p])) h1
    rw [coe_principalUnitOneAddPrime, Units.val_one] at hval
    have hp0 : (p : ℤ_[p]) = 0 := by
      have hsub := congrArg (fun x : ℤ_[p] ↦ x - 1) hval
      simpa using hsub
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hp0
  have hPowNe1 : (((principalUnitOneAddPrime p ^ j : ℤ_[p]ˣ) : ℤ_[p]) - 1) ≠ 0 := by
    intro hsub0
    have hpow1 : principalUnitOneAddPrime p ^ j = 1 := Units.ext (sub_eq_zero.mp hsub0)
    have hfin : IsOfFinOrder (principalUnitOneAddPrime p) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨j, by omega, hpow1⟩
    exact not_isOfFinOrder_of_mem_unitsPrincipal (p := p) (f := 1) (by omega)
      (fun h2 ↦ absurd h2 hp2) huMem huNe1 hfin
  refine ⟨hr, hj, huMem, huNe1, fun v₁ v₂ hv ↦ funext fun i ↦ ?_⟩
  let L0 : CyclotomicGammaLattice p r :=
    { cyclotomicUnit := principalUnitOneAddPrime p
      twistWeight := j
      baseOperator := LinearMap.id }
  have hdiff : L0.twistedAugmentation (v₁ - v₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hv
  have hi : L0.twistedAugmentation (v₁ - v₂) i = 0 := congrFun hdiff i
  have hmul : ((((principalUnitOneAddPrime p ^ j : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (v₁ i - v₂ i)) = 0 := by
    simpa [L0, CyclotomicGammaLattice.twistedAugmentation,
      CyclotomicGammaLattice.twistedOperator, sub_mul] using hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hPowNe1)

/-- Both closed ground realizations `threeAdicRankTwoGammaLattice` ($p = 3, r = 2$) and
`fiveAdicRankThreeGammaLattice` ($p = 5, r = 3$) satisfy `IsNonResonantGammaTwist`, whereas weight
$j = 0$ fails `IsNonResonantGammaTwist` (`\label{thm:opet-ctc-ground-and-sharpness}`). -/
theorem nonResonant_ground_gammaLattices :
    IsNonResonantGammaTwist threeAdicRankTwoGammaLattice ∧
      IsNonResonantGammaTwist fiveAdicRankThreeGammaLattice ∧
      ¬ IsNonResonantGammaTwist
        ({ cyclotomicUnit := principalUnitOneAddPrime 3
           twistWeight := 0
           baseOperator := LinearMap.id } : CyclotomicGammaLattice 3 2) :=
  ⟨nonResonant_id_oneAddPrime 3 2 2 (by decide) (by decide) (by decide),
    nonResonant_id_oneAddPrime 5 3 2 (by decide) (by decide) (by decide),
    fun h ↦ by
      have hj : 2 ≤ 0 := h.2.1
      omega⟩

/-- **Sharpness of $\gcd(|\Delta|, p) = 1$ at $p = 2$**: on $\Delta = G_{\mathbb{R}} \simeq
\mathbb{Z}/2\mathbb{Z}$ of order $2$ with $2$-torsion module $\mu_2(\mathbb{C})$,
$H^2(G_{\mathbb{R}}, \mu_2) \ne 0$ and restriction to $\{1\}$ is not injective
(`\label{thm:opet-ctc-ground-and-sharpness}`). -/
theorem nontrivial_h2_real_dyadic_sharpness :
    Nontrivial (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)) ∧
      ¬ Injective
        (explicitRes2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)
          (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))) :=
  ⟨nontrivial_H2_real_kummerCoeff_two, not_injective_explicitRes2_real_kummerCoeff_two⟩

end GroundGammaLatticesAndSharpness

end PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist
