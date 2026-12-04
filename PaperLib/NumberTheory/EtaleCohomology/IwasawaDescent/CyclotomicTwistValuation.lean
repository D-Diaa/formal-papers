module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Substitution

import PaperLib.NumberTheory.Iwasawa.Nakayama
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.VerticalBlock
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Principal-Unit Twist Automorphisms, Cyclotomically Twisted Modules, and Valuation Laws

Over a complete discrete valuation ring $(\mathcal{O}, \mathfrak{m})$ with uniformizer $\varpi$,
every principal unit $v \in U^{(1)}(\mathcal{O}) = 1 + \mathfrak{m}$ determines an
$\mathcal{O}$-algebra automorphism $\tau_v : \mathcal{O}\llbracket X \rrbracket \simeq_{\mathcal{O}}
\mathcal{O}\llbracket X \rrbracket$ sending $X \mapsto v(1 + X) - 1$, and twisting scalar
multiplication along $\tau_v$ defines the cyclotomic twist functor $M \mapsto M^{(v)}$ (with integer
twists $M^{(u, i)} := M^{(u^i)}$). This module constructs $\tau_v$, $G^{[v]}$, and $M^{(v)}$, proves
non-torsion injectivity and $p$-adic valuation laws for principal units in $\mathbb{Z}_p^\times$,
establishes exact twist-invariance of $(\mu_{\mathcal{O}}(M), \lambda_{\mathcal{O}}(M))$ and of
vertical torsion blocks $\mathcal{O}\llbracket X \rrbracket / (\varpi^m)$, and provides concrete
ground producers and non-vacuity witnesses over $\mathbb{Z}_3\llbracket X \rrbracket$ and
$\mathbb{Z}_2\llbracket X \rrbracket$.

## Main declarations

* `EtaleCohomology.TowerDescent.principalUnits`,
  `EtaleCohomology.TowerDescent.padicPrincipalUnitOneAddPow`,
  `EtaleCohomology.TowerDescent.twistParam`, `EtaleCohomology.TowerDescent.adicEvalAlgHom`,
  `EtaleCohomology.TowerDescent.twistAlgEquiv`,
  `EtaleCohomology.TowerDescent.twistDistinguishedPoly`: principal units, canonical $p$-adic
  principal units $1 + p^k$, adic evaluation, wild twist $\mathcal{O}$-algebra equivalence, and
  normalized polynomial twist.
* `EtaleCohomology.TowerDescent.zpow_injective_of_mem_unitsPrincipal`,
  `EtaleCohomology.TowerDescent.zpow_injective_of_odd_mem_unitsPrincipal_one`,
  `EtaleCohomology.TowerDescent.zpow_injective_mem_unitsPrincipal_two`,
  `EtaleCohomology.TowerDescent.valuation_pow_prime_pow_sub_one_of_odd`: non-torsion injectivity and
  lifting-the-exponent $p$-adic valuation identities on principal units.
* `EtaleCohomology.TowerDescent.CyclotomicTwist`, `EtaleCohomology.TowerDescent.TateTwistModule`,
  `EtaleCohomology.TowerDescent.quotSMulTopCyclotomicTwistEquiv`,
  `EtaleCohomology.TowerDescent.cyclotomicTwistQuotientSpanEquiv`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_tateTwist_verticalBlock`: cyclotomically twisted
  module carrier, twisted coinvariant and cyclic-quotient equivalences, and vertical-block
  cardinality invariance.
* `EtaleCohomology.TowerDescent.padic3EisensteinTwistGen`,
  `EtaleCohomology.TowerDescent.padic2MixedTwistGen`,
  `EtaleCohomology.TowerDescent.padic3EisensteinTwistGen_ne_zero`,
  `EtaleCohomology.TowerDescent.padic2MixedTwistGen_ne_zero`: concrete ground producers and
  non-vacuity witnesses for `CyclotomicTwist`.
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

/-! ### 1. Principal Units, Non-Torsion Powers, and Valuation Identities in $\mathbb{Z}_p^\times$ -/

section PrincipalUnits

/-- The subgroup $U^{(1)}(\mathcal{O}) \le \mathcal{O}^\times$ of principal units of a local
commutative ring $\mathcal{O}$, defined as the kernel of reduction modulo $\mathfrak{m}$ on
units. -/
noncomputable def principalUnits (O : Type*) [CommRing O] [IsLocalRing O] : Subgroup Oˣ :=
  (Units.map (IsLocalRing.residue O).toMonoidHom).ker

/-- Membership $v \in U^{(1)}(\mathcal{O})$ holds iff $(v : \mathcal{O}) - 1 \in \mathfrak{m}$. -/
theorem mem_principalUnits_iff {O : Type*} [CommRing O] [IsLocalRing O] {v : Oˣ} :
    v ∈ principalUnits O ↔ (v : O) - 1 ∈ maximalIdeal O := by
  rw [principalUnits, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Units.val_one, ← sub_eq_zero, ← map_one (IsLocalRing.residue O),
    ← map_sub, IsLocalRing.residue_eq_zero_iff]

/-- Over $\mathbb{Z}_p$, `principalUnits ℤ_[p]` equals `TauCeti.unitsPrincipal p 1`. -/
theorem principalUnits_padicInt_eq (p : ℕ) [Fact p.Prime] :
    principalUnits ℤ_[p] = TauCeti.unitsPrincipal p 1 :=
  (TauCeti.unitsPrincipal_one_eq_ker_unitsMap_residue p).symm

/-- Canonical lift of $u \in 1 + p^f\mathbb{Z}_p$ ($f \ge 1$) into `principalUnits ℤ_[p]`. -/
noncomputable def ofPadicUnitsPrincipal {p : ℕ} [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f)
    (u : ℤ_[p]ˣ) (hu : u ∈ TauCeti.unitsPrincipal p f) : principalUnits ℤ_[p] :=
  ⟨u, principalUnits_padicInt_eq p ▸ TauCeti.unitsPrincipal_antitone p hf hu⟩

@[scoped simp]
theorem coe_ofPadicUnitsPrincipal {p : ℕ} [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f)
    (u : ℤ_[p]ˣ) (hu : u ∈ TauCeti.unitsPrincipal p f) :
    (ofPadicUnitsPrincipal hf u hu).1 = u :=
  (rfl)

/-- The canonical principal unit $1 + p^k \in U^{(1)}(\mathbb{Z}_p)$ for $k \ge 1$. -/
noncomputable def padicPrincipalUnitOneAddPow (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    principalUnits ℤ_[p] :=
  let u := TauCeti.unitsPrincipalMk (p := p) (f := k) (by omega)
    (v := 1 + (p : ℤ_[p]) ^ k) (by rw [add_sub_cancel_left])
  ofPadicUnitsPrincipal hk u.1 u.2

@[scoped simp]
theorem val_padicPrincipalUnitOneAddPow (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    (((padicPrincipalUnitOneAddPow p hk).1 : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ k := by
  simp [padicPrincipalUnitOneAddPow]

theorem padicPrincipalUnitOneAddPow_mem_unitsPrincipal (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) : (padicPrincipalUnitOneAddPow p hk).1 ∈ TauCeti.unitsPrincipal p k := by
  rw [TauCeti.mem_unitsPrincipal_iff, val_padicPrincipalUnitOneAddPow, add_sub_cancel_left]

theorem padicPrincipalUnitOneAddPow_notMem_succ (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) : (padicPrincipalUnitOneAddPow p hk).1 ∉ TauCeti.unitsPrincipal p (k + 1) := by
  rw [TauCeti.mem_unitsPrincipal_iff, val_padicPrincipalUnitOneAddPow, add_sub_cancel_left,
    pow_dvd_pow_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero) PadicInt.p_nonunit]
  omega

theorem padicPrincipalUnitOneAddPow_ne_one (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    (padicPrincipalUnitOneAddPow p hk).1 ≠ 1 := by
  intro h1
  apply padicPrincipalUnitOneAddPow_notMem_succ p hk
  rw [h1]
  exact (TauCeti.unitsPrincipal p (k + 1)).one_mem

private lemma pow_notMem_unitsPrincipal_succ_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {f : ℕ}
    (hf : 0 < f) {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p f)
    (hu' : u ∉ TauCeti.unitsPrincipal p (f + 1)) {m : ℕ} (hm : ¬ p ∣ m) :
    u ^ m ∉ TauCeti.unitsPrincipal p (f + 1) := by
  set K := TauCeti.unitsPrincipal p f
  set H := (TauCeti.unitsPrincipal p (f + 1)).subgroupOf K
  have hcard : Nat.card (K ⧸ H) = p := by
    rw [← Subgroup.index_eq_card]
    simpa [H, K, Subgroup.relIndex] using TauCeti.relIndex_unitsPrincipal p hf 1
  have hne : Nat.card (K ⧸ H) ≠ 0 := by
    rw [hcard]
    exact hp.out.ne_zero
  have hfin : Finite (K ⧸ H) := Nat.finite_of_card_ne_zero hne
  set g : K ⧸ H := QuotientGroup.mk ⟨u, hu⟩
  have hg1 : g ≠ 1 := by
    intro hg
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hg
    exact hu' hg
  have hord_dvd : orderOf g ∣ Nat.card (K ⧸ H) := orderOf_dvd_natCard g
  rw [hcard] at hord_dvd
  have hord : orderOf g = p :=
    (hp.out.eq_one_or_self_of_dvd _ hord_dvd).resolve_left (orderOf_eq_one_iff.not.mpr hg1)
  intro hmem
  have hgm : g ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact hmem
  exact hm (hord ▸ orderOf_dvd_of_pow_eq_one hgm)

/-- **Non-torsion injectivity of integer powers on $1 + p^{f_0}\mathbb{Z}_p$.** For $f_0 \ge 1$ with
($p = 2 \Rightarrow f_0 \ge 2$) and $u \in (1 + p^{f_0}\mathbb{Z}_p) \setminus \{1\}$, the map
$i \mapsto u^i$ from $\mathbb{Z}$ to $\mathbb{Z}_p^\times$ is injective. -/
theorem zpow_injective_of_mem_unitsPrincipal {p : ℕ} [hp : Fact p.Prime] {f₀ : ℕ}
    (hf₀ : 1 ≤ f₀) (hf₂ : p = 2 → 2 ≤ f₀) {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u ≠ 1) :
    Function.Injective (fun i : ℤ ↦ u ^ i) := by
  have hpow_ne_one : ∀ k : ℕ, k ≠ 0 → u ^ k ≠ 1 := by
    intro k hk hpow
    obtain ⟨f, huf, huf'⟩ := TauCeti.exists_mem_unitsPrincipal_and_notMem_succ hu1
    have hff₀ : f₀ ≤ f := by
      by_contra hlt
      exact huf' (TauCeti.unitsPrincipal_antitone p (by omega) hu)
    have hf_pos : 0 < f := by omega
    obtain ⟨r, m, hndvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.out.ne_one
    set w := u ^ m
    have hwf : w ∈ TauCeti.unitsPrincipal p f := Subgroup.pow_mem _ huf m
    have hwf' : w ∉ TauCeti.unitsPrincipal p (f + 1) :=
      pow_notMem_unitsPrincipal_succ_of_not_dvd hf_pos huf huf' hndvd
    have hw_pow : w ^ p ^ r ∉ TauCeti.unitsPrincipal p (f + r + 1) :=
      TauCeti.pow_pow_notMem_unitsPrincipal hf_pos (fun h2 ↦ (hf₂ h2).trans hff₀) hwf hwf' r
    have hw1 : w ^ p ^ r = 1 := by rw [← pow_mul, mul_comm, hpow]
    exact hw_pow (hw1 ▸ (TauCeti.unitsPrincipal p (f + r + 1)).one_mem)
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hzpow : u ^ (i - j) = 1 := by rw [zpow_sub, hij, mul_inv_cancel]
  rcases lt_trichotomy (i - j) 0 with hlt | hzero | hgt
  · have hcast : ((j - i).toNat : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
    have hpow1 : u ^ (j - i).toNat = 1 := by
      rw [← zpow_natCast, hcast, show j - i = -(i - j) by ring, zpow_neg, hzpow, inv_one]
    exact hpow_ne_one (j - i).toNat (by omega) hpow1
  · exact hne (sub_eq_zero.mp hzero)
  · have hcast : ((i - j).toNat : ℤ) = i - j := Int.toNat_of_nonneg (by omega)
    have hpow1 : u ^ (i - j).toNat = 1 := by rw [← zpow_natCast, hcast, hzpow]
    exact hpow_ne_one (i - j).toNat (by omega) hpow1

/-- For odd prime $p$ and $u \in (1 + p\mathbb{Z}_p) \setminus \{1\}$, $i \mapsto u^i$ is
injective on $\mathbb{Z}$. -/
theorem zpow_injective_of_odd_mem_unitsPrincipal_one {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (hu1 : u ≠ 1) :
    Function.Injective (fun i : ℤ ↦ u ^ i) :=
  zpow_injective_of_mem_unitsPrincipal le_rfl (fun h2 ↦ absurd (h2 ▸ hp) (by decide)) hu hu1

/-- For $p = 2$ and $u \in (1 + 4\mathbb{Z}_2) \setminus \{1\}$, $i \mapsto u^i$ is injective on
$\mathbb{Z}$. -/
theorem zpow_injective_mem_unitsPrincipal_two {u : ℤ_[2]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal 2 2) (hu1 : u ≠ 1) :
    Function.Injective (fun i : ℤ ↦ u ^ i) :=
  zpow_injective_of_mem_unitsPrincipal (by decide) (fun _ ↦ le_rfl) hu hu1

/-- **Lifting-the-exponent $p$-adic valuation law on principal units.** For odd prime $p$ and
$w \in \mathbb{Z}_p^\times$ of exact filtration level $f \ge 1$, every $n \in \mathbb{N}$ satisfies
$(w^{p^n} : \mathbb{Z}_p) - 1 \neq 0$, $v_p(w^{p^n} - 1) = f + n$, and
$\lvert \mathbb{Z}_p / (w^{p^n} - 1) \rvert = p^{f + n}$. -/
theorem valuation_pow_prime_pow_sub_one_of_odd {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p)
    {f : ℕ} (hf : 0 < f) {w : ℤ_[p]ˣ} (hw : w ∈ TauCeti.unitsPrincipal p f)
    (hw' : w ∉ TauCeti.unitsPrincipal p (f + 1)) (n : ℕ) :
    (((w ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) ≠ 0 ∧
      (((w ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1).valuation = f + n ∧
      Nat.card (ℤ_[p] ⧸ Ideal.span {(((w ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1)}) = p ^ (f + n) := by
  set x : ℤ_[p] := ((w ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1
  have hmem : w ^ p ^ n ∈ TauCeti.unitsPrincipal p (f + n) :=
    TauCeti.pow_pow_mem_unitsPrincipal hf hw n
  have hnotmem : w ^ p ^ n ∉ TauCeti.unitsPrincipal p (f + n + 1) :=
    TauCeti.pow_pow_notMem_unitsPrincipal hf (fun h2 ↦ absurd (h2 ▸ hodd) (by decide)) hw hw' n
  rw [TauCeti.mem_unitsPrincipal_iff] at hmem hnotmem
  have hx0 : x ≠ 0 := by
    intro h0
    apply hnotmem
    change (p : ℤ_[p]) ^ (f + n + 1) ∣ x
    rw [h0]
    exact dvd_zero _
  have hspan := PadicInt.span_singleton_eq_span_pow_valuation hx0
  have hdvd_val : (p : ℤ_[p]) ^ (f + n) ∣ (p : ℤ_[p]) ^ x.valuation := by
    have hx_mem : (p : ℤ_[p]) ^ x.valuation ∈ Ideal.span {x} :=
      hspan.symm ▸ Ideal.mem_span_singleton_self _
    exact hmem.trans (Ideal.mem_span_singleton.mp hx_mem)
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hle : f + n ≤ x.valuation :=
    (pow_dvd_pow_iff hp0 PadicInt.p_nonunit).mp hdvd_val
  have hnot_le : ¬ f + n + 1 ≤ x.valuation := by
    intro hge
    have hdvd2 : (p : ℤ_[p]) ^ (f + n + 1) ∣ x := by
      have hx_mem : x ∈ Ideal.span {(p : ℤ_[p]) ^ x.valuation} :=
        hspan ▸ Ideal.mem_span_singleton_self x
      rw [Ideal.mem_span_singleton] at hx_mem
      exact (pow_dvd_pow (p : ℤ_[p]) hge).trans hx_mem
    exact hnotmem hdvd2
  have hval : x.valuation = f + n := by omega
  refine ⟨hx0, hval, ?_⟩
  rw [PadicInt.natCard_quotient_span hx0, hval]

end PrincipalUnits

/-! ### 2. Adic Evaluation, Wild Twist Automorphisms, and Normalized Polynomial Twists -/

section TwistAutomorphism

/-- The formal power series $\theta_v(X) = v(1 + X) - 1$ over a commutative ring $\mathcal{O}$. -/
noncomputable def twistParam {O : Type*} [CommRing O] (v : O) : O⟦X⟧ :=
  PowerSeries.C v * (1 + PowerSeries.X) - 1

theorem twistParam_def {O : Type*} [CommRing O] (v : O) :
    twistParam v = PowerSeries.C v * (1 + PowerSeries.X) - 1 :=
  (rfl)

theorem twistParam_eq_C_sub_one_add {O : Type*} [CommRing O] (v : O) :
    twistParam v = PowerSeries.C (v - 1) + PowerSeries.C v * PowerSeries.X := by
  rw [twistParam_def, map_sub, map_one]
  ring

theorem one_add_twistParam {O : Type*} [CommRing O] (v : O) :
    1 + twistParam v = PowerSeries.C v * (1 + PowerSeries.X) := by
  rw [twistParam_def]
  ring

@[scoped simp]
theorem constantCoeff_twistParam {O : Type*} [CommRing O] (v : O) :
    PowerSeries.constantCoeff (twistParam v) = v - 1 := by
  rw [twistParam_def, map_sub, map_mul, map_add, map_one, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, add_zero, mul_one]

/-- When $v \in U^{(1)}(\mathcal{O})$, `twistParam (v.1 : O)` lies in $\mathfrak{M}$. -/
theorem twistParam_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (v : principalUnits O) : twistParam (v.1 : O) ∈ maximalIdeal O⟦X⟧ :=
  Iwasawa.mem_maximalIdeal_of_constantCoeff_mem
    ((constantCoeff_twistParam (v.1 : O)).symm ▸ mem_principalUnits_iff.mp v.2)

section AdicEval

section LevelMaps

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- Finite-level $\mathfrak{M}^n$-adic evaluation $\mathcal{O}$-algebra homomorphism sending
$X \mapsto g \bmod \mathfrak{M}^n$ for $g \in \mathfrak{M}$. -/
noncomputable def adicEvalLevelAlgHom {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧)
    (n : ℕ) : O⟦X⟧ →ₐ[O] O⟦X⟧ ⧸ maximalIdeal O⟦X⟧ ^ n :=
  let Q := O⟦X⟧ ⧸ maximalIdeal O⟦X⟧ ^ n
  let y : Q := Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) g
  have hy_pow : y ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hg n
  have hsub : PowerSeries.HasSubst (PowerSeries.C y : Q⟦X⟧) :=
    PowerSeries.HasSubst.C ⟨n, hy_pow⟩
  { toRingHom := (PowerSeries.constantCoeff (R := Q)).comp
      (PowerSeries.substAlgHom (R := O) hsub).toRingHom
    commutes' := fun r ↦ by
      change PowerSeries.constantCoeff
        (PowerSeries.substAlgHom (R := O) hsub (algebraMap O O⟦X⟧ r)) = algebraMap O Q r
      rw [AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }

private lemma adicEvalLevelAlgHom_eq_aeval_trunc {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧)
    (n : ℕ) (F : O⟦X⟧) :
    adicEvalLevelAlgHom hg n F =
      Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) (Polynomial.aeval g (F.trunc n)) := by
  let Q := O⟦X⟧ ⧸ maximalIdeal O⟦X⟧ ^ n
  let y : Q := Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) g
  have hy_pow : y ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hg n
  have hsub : PowerSeries.HasSubst (PowerSeries.C y : Q⟦X⟧) :=
    PowerSeries.HasSubst.C ⟨n, hy_pow⟩
  have happ : adicEvalLevelAlgHom hg n F =
      PowerSeries.constantCoeff (PowerSeries.substAlgHom (R := O) hsub F) := rfl
  rw [happ, PowerSeries.coe_substAlgHom, PowerSeries.subst_C_eq_C_aeval_trunc hy_pow F,
    PowerSeries.constantCoeff_C]
  exact Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ O (maximalIdeal O⟦X⟧ ^ n)) g (F.trunc n)

private lemma adicEvalLevelAlgHom_coe {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧)
    (n : ℕ) (P : O[X]) :
    adicEvalLevelAlgHom hg n (P : O⟦X⟧) =
      Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) (Polynomial.aeval g P) := by
  rw [PowerSeries.algHom_coe_eq_aeval]
  have hX : adicEvalLevelAlgHom hg n PowerSeries.X =
      Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) g := by
    let Q := O⟦X⟧ ⧸ maximalIdeal O⟦X⟧ ^ n
    let y : Q := Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) g
    have hy_pow : y ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hg n
    have hsub : PowerSeries.HasSubst (PowerSeries.C y : Q⟦X⟧) :=
      PowerSeries.HasSubst.C ⟨n, hy_pow⟩
    change PowerSeries.constantCoeff (PowerSeries.substAlgHom (R := O) hsub PowerSeries.X) = y
    rw [PowerSeries.substAlgHom_X, PowerSeries.constantCoeff_C]
  rw [hX]
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using
    Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ O (maximalIdeal O⟦X⟧ ^ n)) g P

lemma adicEvalLevelAlgHom_compat {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧)
    {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right hle)).comp
      (adicEvalLevelAlgHom hg n) = adicEvalLevelAlgHom hg m := by
  ext F
  rw [AlgHom.comp_apply]
  conv_lhs => rw [PowerSeries.eq_X_pow_mul_shift_add_trunc m F]
  rw [map_add, map_mul, map_pow, adicEvalLevelAlgHom_coe hg n (F.trunc m),
    adicEvalLevelAlgHom_eq_aeval_trunc hg m F]
  have hX : adicEvalLevelAlgHom hg n PowerSeries.X =
      Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) g := by
    simpa using adicEvalLevelAlgHom_coe hg n Polynomial.X
  rw [hX, map_add, map_mul, map_pow]
  have hfac_mk : ∀ z : O⟦X⟧,
      Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right hle)
        (Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) z) =
      Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ m) z := fun _ ↦ rfl
  rw [hfac_mk, hfac_mk]
  have hgm : (Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ m) g) ^ m = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hg m
  rw [hgm, zero_mul, zero_add]

end LevelMaps

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]

/-- The unique $\mathcal{O}$-algebra endomorphism of $\mathcal{O}\llbracket X \rrbracket$ sending
$X \mapsto g$ for $g \in \mathfrak{M}$, assembled across the $\mathfrak{M}$-adic tower. -/
noncomputable def adicEvalAlgHom {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧) :
    O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  ((AdicCompletion.ofAlgEquiv (maximalIdeal O⟦X⟧)).symm.toAlgHom.restrictScalars O).comp
    (AdicCompletion.liftAlgHom (maximalIdeal O⟦X⟧) (adicEvalLevelAlgHom hg)
      (fun hle ↦ adicEvalLevelAlgHom_compat hg hle))

private lemma mk_adicEvalAlgHom {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧) (n : ℕ) (F : O⟦X⟧) :
    Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n) (adicEvalAlgHom hg F) =
      adicEvalLevelAlgHom hg n F := by
  change Ideal.Quotient.mk (maximalIdeal O⟦X⟧ ^ n)
    ((AdicCompletion.ofAlgEquiv (maximalIdeal O⟦X⟧)).symm
      (AdicCompletion.liftAlgHom (maximalIdeal O⟦X⟧) (adicEvalLevelAlgHom hg)
        (fun hle ↦ adicEvalLevelAlgHom_compat hg hle) F)) = adicEvalLevelAlgHom hg n F
  rw [AdicCompletion.mk_ofAlgEquiv_symm, AdicCompletion.evalₐ_liftAlgHom]

@[scoped simp]
theorem adicEvalAlgHom_X {g : O⟦X⟧} (hg : g ∈ maximalIdeal O⟦X⟧) :
    adicEvalAlgHom hg PowerSeries.X = g := by
  apply sub_eq_zero.mp
  refine IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := maximalIdeal O⟦X⟧)) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, mk_adicEvalAlgHom]
  simpa using adicEvalLevelAlgHom_coe hg n Polynomial.X

/-- **Uniqueness of $\mathcal{O}$-algebra endomorphisms on $\mathcal{O}\llbracket X \rrbracket$.**
Two $\mathcal{O}$-algebra maps $\varphi, \psi : \mathcal{O}\llbracket X \rrbracket \to
\mathcal{O}\llbracket X \rrbracket$ sending $X$ to the same element of $\mathfrak{M}$ coincide. -/
theorem algHom_ext_of_map_X_mem_maximalIdeal {φ ψ : O⟦X⟧ →ₐ[O] O⟦X⟧}
    (hX : φ PowerSeries.X = ψ PowerSeries.X) (hm : φ PowerSeries.X ∈ maximalIdeal O⟦X⟧) :
    φ = ψ := by
  refine AlgHom.ext fun F ↦ sub_eq_zero.mp ?_
  refine IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := maximalIdeal O⟦X⟧)) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have hexp := PowerSeries.eq_X_pow_mul_shift_add_trunc n F
  have hφF : φ F = (φ PowerSeries.X) ^ n * φ (PowerSeries.mk fun k ↦ coeff (k + n) F) +
      Polynomial.aeval (φ PowerSeries.X) (F.trunc n) := by
    conv_lhs => rw [hexp]
    rw [map_add, map_mul, map_pow, PowerSeries.algHom_coe_eq_aeval]
  have hψF : ψ F = (φ PowerSeries.X) ^ n * ψ (PowerSeries.mk fun k ↦ coeff (k + n) F) +
      Polynomial.aeval (φ PowerSeries.X) (F.trunc n) := by
    conv_lhs => rw [hexp]
    rw [map_add, map_mul, map_pow, PowerSeries.algHom_coe_eq_aeval, hX]
  have hdiff : φ F - ψ F = (φ PowerSeries.X) ^ n *
      (φ (PowerSeries.mk fun k ↦ coeff (k + n) F) -
        ψ (PowerSeries.mk fun k ↦ coeff (k + n) F)) := by
    rw [hφF, hψF]
    ring
  rw [hdiff]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm n)

/-- Wild cyclotomic twist $\mathcal{O}$-algebra endomorphism $\tau_v$ sending
$X \mapsto v(1 + X) - 1$ for $v \in U^{(1)}(\mathcal{O})$. -/
noncomputable def twistAlgHom (v : principalUnits O) : O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  adicEvalAlgHom (twistParam_mem_maximalIdeal v)

@[scoped simp]
theorem twistAlgHom_X (v : principalUnits O) :
    twistAlgHom v PowerSeries.X = twistParam (v.1 : O) :=
  adicEvalAlgHom_X (twistParam_mem_maximalIdeal v)

@[scoped simp]
theorem twistAlgHom_one : twistAlgHom (1 : principalUnits O) = AlgHom.id O O⟦X⟧ := by
  refine algHom_ext_of_map_X_mem_maximalIdeal ?_
    (twistAlgHom_X (1 : principalUnits O) ▸ twistParam_mem_maximalIdeal (1 : principalUnits O))
  rw [twistAlgHom_X, AlgHom.id_apply, twistParam_def, Subgroup.coe_one, Units.val_one, map_one,
    one_mul, add_sub_cancel_left]

theorem twistAlgHom_mul (v₁ v₂ : principalUnits O) :
    (twistAlgHom v₁).comp (twistAlgHom v₂) = twistAlgHom (v₁ * v₂) := by
  have hC : twistAlgHom v₁ (PowerSeries.C (v₂.1 : O)) = PowerSeries.C (v₂.1 : O) :=
    (twistAlgHom v₁).commutes (v₂.1 : O)
  have hval : (twistAlgHom v₁).comp (twistAlgHom v₂) PowerSeries.X =
      twistParam (((v₁ * v₂).1 : O)) := by
    rw [AlgHom.comp_apply, twistAlgHom_X, twistParam_def, map_sub, map_mul, map_add, map_one,
      twistAlgHom_X, one_add_twistParam, hC, twistParam_def, Subgroup.coe_mul, Units.val_mul,
      map_mul]
    ring
  exact algHom_ext_of_map_X_mem_maximalIdeal (hval.trans (twistAlgHom_X (v₁ * v₂)).symm)
    (hval ▸ twistParam_mem_maximalIdeal (v₁ * v₂))

/-- Wild cyclotomic twist $\mathcal{O}$-algebra equivalence $\tau_v$ sending
$X \mapsto v(1 + X) - 1$, with inverse $\tau_{v^{-1}}$. -/
noncomputable def twistAlgEquiv (v : principalUnits O) : O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  AlgEquiv.ofAlgHom (twistAlgHom v) (twistAlgHom v⁻¹)
    (by rw [twistAlgHom_mul, mul_inv_cancel, twistAlgHom_one])
    (by rw [twistAlgHom_mul, inv_mul_cancel, twistAlgHom_one])

@[scoped simp]
theorem twistAlgEquiv_one : twistAlgEquiv (1 : principalUnits O) = AlgEquiv.refl :=
  AlgEquiv.ext fun F ↦ congrFun (congrArg DFunLike.coe twistAlgHom_one) F

@[scoped simp]
theorem twistAlgEquiv_one_apply (F : O⟦X⟧) :
    twistAlgEquiv (1 : principalUnits O) F = F := by
  rw [twistAlgEquiv_one]
  rfl

theorem twistAlgEquiv_mul (v₁ v₂ : principalUnits O) :
    (twistAlgEquiv v₂).trans (twistAlgEquiv v₁) = twistAlgEquiv (v₁ * v₂) :=
  AlgEquiv.ext fun F ↦ congrFun (congrArg DFunLike.coe (twistAlgHom_mul v₁ v₂)) F

@[scoped simp]
theorem twistAlgEquiv_apply_twistAlgEquiv (v₁ v₂ : principalUnits O) (F : O⟦X⟧) :
    twistAlgEquiv v₁ (twistAlgEquiv v₂ F) = twistAlgEquiv (v₁ * v₂) F :=
  congrArg (fun φ : O⟦X⟧ ≃ₐ[O] O⟦X⟧ ↦ φ F) (twistAlgEquiv_mul v₁ v₂)

@[scoped simp]
theorem twistAlgEquiv_symm (v : principalUnits O) :
    (twistAlgEquiv v).symm = twistAlgEquiv v⁻¹ :=
  AlgEquiv.ext fun _ ↦ rfl

@[scoped simp]
theorem twistAlgEquiv_inv_apply_self (v : principalUnits O) (F : O⟦X⟧) :
    twistAlgEquiv v⁻¹ (twistAlgEquiv v F) = F := by
  rw [twistAlgEquiv_apply_twistAlgEquiv, inv_mul_cancel, twistAlgEquiv_one_apply]

@[scoped simp]
theorem twistAlgEquiv_apply_inv_self (v : principalUnits O) (F : O⟦X⟧) :
    twistAlgEquiv v (twistAlgEquiv v⁻¹ F) = F := by
  rw [twistAlgEquiv_apply_twistAlgEquiv, mul_inv_cancel, twistAlgEquiv_one_apply]

/-- Integer-power iteration law `twistAlgEquiv (u ^ i) = (twistAlgEquiv u) ^ i`. -/
theorem twistAlgEquiv_zpow (u : principalUnits O) (i : ℤ) :
    twistAlgEquiv (u ^ i) = (twistAlgEquiv u) ^ i := by
  let hom : principalUnits O →* (O⟦X⟧ ≃ₐ[O] O⟦X⟧) :=
    { toFun := twistAlgEquiv
      map_one' := twistAlgEquiv_one
      map_mul' := fun v₁ v₂ ↦ (twistAlgEquiv_mul v₁ v₂).symm }
  exact hom.map_zpow u i

@[scoped simp]
theorem twistAlgEquiv_X (v : principalUnits O) :
    twistAlgEquiv v PowerSeries.X = twistParam (v.1 : O) :=
  twistAlgHom_X v

theorem twistAlgEquiv_one_add_X (v : principalUnits O) :
    twistAlgEquiv v (1 + PowerSeries.X) = PowerSeries.C (v.1 : O) * (1 + PowerSeries.X) := by
  rw [map_add, map_one, twistAlgEquiv_X, one_add_twistParam]

@[scoped simp]
theorem twistAlgEquiv_C (v : principalUnits O) (r : O) :
    twistAlgEquiv v (PowerSeries.C r) = PowerSeries.C r :=
  (twistAlgEquiv v).commutes r

theorem twistAlgEquiv_coe (v : principalUnits O) (P : O[X]) :
    twistAlgEquiv v (P : O⟦X⟧) =
      ((P.comp (Polynomial.C ((v.1 : O) - 1) + Polynomial.C (v.1 : O) * Polynomial.X) : O[X]) :
        O⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.coe_add, map_add, ihp, ihq, Polynomial.add_comp, Polynomial.coe_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, twistAlgEquiv_C, twistAlgEquiv_X,
      twistParam_eq_C_sub_one_add, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]

/-- Action of `twistAlgEquiv v` on $\omega_{p, n}(X) = (1 + X)^{p^n} - 1$:
$\tau_v(\omega_{p, n}) = v^{p^n}(1 + X)^{p^n} - 1$. -/
theorem twistAlgEquiv_omegaSeries (p : ℕ) (v : principalUnits O) (n : ℕ) :
    twistAlgEquiv v (Iwasawa.omegaSeries p O n) =
      PowerSeries.C ((v.1 : O) ^ p ^ n) * (1 + PowerSeries.X) ^ p ^ n - 1 := by
  rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_pow, map_one,
    twistAlgEquiv_one_add_X, mul_pow, ← map_pow]

theorem twistAlgEquiv_mem_nonZeroDivisors (v : principalUnits O) {a : O⟦X⟧}
    (ha : a ∈ nonZeroDivisors O⟦X⟧) : twistAlgEquiv v a ∈ nonZeroDivisors O⟦X⟧ := by
  rw [mem_nonZeroDivisors_iff] at ha ⊢
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h := congrArg (twistAlgEquiv v⁻¹) hz
    rw [map_mul, twistAlgEquiv_inv_apply_self, map_zero] at h
    exact (twistAlgEquiv v⁻¹).injective ((ha.1 _ h).trans (map_zero _).symm)
  · have h := congrArg (twistAlgEquiv v⁻¹) hz
    rw [map_mul, twistAlgEquiv_inv_apply_self, map_zero] at h
    exact (twistAlgEquiv v⁻¹).injective ((ha.2 _ h).trans (map_zero _).symm)

end AdicEval

section DistinguishedPolyTwist

/-- The normalized twisted polynomial
$G^{[v]}(X) := v^{-\deg G} G((v - 1) + v X) \in \mathcal{O}[X]$ for $v \in \mathcal{O}^\times$. -/
noncomputable def twistDistinguishedPoly {O : Type*} [CommRing O] (v : Oˣ) (G : O[X]) : O[X] :=
  Polynomial.C ((v⁻¹ : Oˣ) : O) ^ G.natDegree *
    G.comp (Polynomial.C ((v : O) - 1) + Polynomial.C (v : O) * Polynomial.X)

theorem twistDistinguishedPoly_def {O : Type*} [CommRing O] (v : Oˣ) (G : O[X]) :
    twistDistinguishedPoly v G =
      Polynomial.C ((v⁻¹ : Oˣ) : O) ^ G.natDegree *
        G.comp (Polynomial.C ((v : O) - 1) + Polynomial.C (v : O) * Polynomial.X) :=
  (rfl)

@[scoped simp]
theorem twistDistinguishedPoly_one {O : Type*} [CommRing O] (v : Oˣ) :
    twistDistinguishedPoly v 1 = 1 := by
  simp [twistDistinguishedPoly_def]

private lemma twistDistinguishedPoly_eq_comp_shift {O : Type*} [CommRing O] (v : Oˣ) (G : O[X]) :
    twistDistinguishedPoly v G =
      (Polynomial.C (((v⁻¹ : Oˣ) : O) ^ G.natDegree) *
        G.comp (Polynomial.C (v : O) * Polynomial.X)).comp
          (Polynomial.X + Polynomial.C (1 - ((v⁻¹ : Oˣ) : O))) := by
  have hlin : (Polynomial.C (v : O) * Polynomial.X).comp
      (Polynomial.X + Polynomial.C (1 - ((v⁻¹ : Oˣ) : O))) =
        Polynomial.C ((v : O) - 1) + Polynomial.C (v : O) * Polynomial.X := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, mul_add, ← Polynomial.C_mul,
      mul_sub, mul_one, Units.mul_inv]
    simp [add_comm]
  rw [twistDistinguishedPoly_def, ← Polynomial.C_pow, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.comp_assoc, hlin]

private lemma coeff_comp_C_mul_X {O : Type*} [CommRing O] (r : O) (G : O[X]) (k : ℕ) :
    (G.comp (Polynomial.C r * Polynomial.X)).coeff k = G.coeff k * r ^ k := by
  induction G using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihP, ihQ, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hnk
    · subst hnk
      rfl
    · rw [zero_mul]

private lemma monic_and_natDegree_rescaled {O : Type*} [CommRing O] [Nontrivial O] (v : Oˣ)
    {G : O[X]} (hG : G.Monic) :
    (Polynomial.C (((v⁻¹ : Oˣ) : O) ^ G.natDegree) *
      G.comp (Polynomial.C (v : O) * Polynomial.X)).Monic ∧
    (Polynomial.C (((v⁻¹ : Oˣ) : O) ^ G.natDegree) *
      G.comp (Polynomial.C (v : O) * Polynomial.X)).natDegree = G.natDegree := by
  set Q := Polynomial.C (((v⁻¹ : Oˣ) : O) ^ G.natDegree) *
    G.comp (Polynomial.C (v : O) * Polynomial.X)
  have hcoeff : ∀ k, Q.coeff k = ((v⁻¹ : Oˣ) : O) ^ G.natDegree * (G.coeff k * (v : O) ^ k) :=
    fun k ↦ by rw [Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
  have hgt : ∀ k > G.natDegree, Q.coeff k = 0 := fun k hk ↦ by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul, mul_zero]
  have hd : Q.coeff G.natDegree = 1 := by
    rw [hcoeff, hG.coeff_natDegree, one_mul, ← mul_pow, Units.inv_mul, one_pow]
  have hle : Q.natDegree ≤ G.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
  have hge : G.natDegree ≤ Q.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hd ▸ one_ne_zero)
  have hdeg : Q.natDegree = G.natDegree := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hd], hdeg⟩

/-- If $G \in \mathcal{O}[X]$ is monic, then `twistDistinguishedPoly v G` is monic. -/
theorem monic_twistDistinguishedPoly {O : Type*} [CommRing O] (v : Oˣ) {G : O[X]}
    (hG : G.Monic) : (twistDistinguishedPoly v G).Monic := by
  nontriviality O
  rw [twistDistinguishedPoly_eq_comp_shift]
  have hdeg_lin : (Polynomial.X + Polynomial.C (1 - ((v⁻¹ : Oˣ) : O))).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_add_C]
    exact one_ne_zero
  exact (monic_and_natDegree_rescaled v hG).1.comp (Polynomial.monic_X_add_C _) hdeg_lin

/-- Monic polynomials preserve `natDegree` under `twistDistinguishedPoly v`. -/
theorem natDegree_twistDistinguishedPoly {O : Type*} [CommRing O] (v : Oˣ) {G : O[X]}
    (hG : G.Monic) : (twistDistinguishedPoly v G).natDegree = G.natDegree := by
  nontriviality O
  set Q := Polynomial.C (((v⁻¹ : Oˣ) : O) ^ G.natDegree) *
    G.comp (Polynomial.C (v : O) * Polynomial.X)
  set c : O := 1 - ((v⁻¹ : Oˣ) : O)
  have hQdeg : Q.natDegree = G.natDegree := (monic_and_natDegree_rescaled v hG).2
  have hle : (Q.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ Q.natDegree := by
    have h1 := Polynomial.natDegree_comp_le (p := Q) (q := Polynomial.X + Polynomial.C c)
    rwa [Polynomial.natDegree_X_add_C, mul_one] at h1
  have hinv : (Q.comp (Polynomial.X + Polynomial.C c)).comp (Polynomial.X + Polynomial.C (-c)) =
      Q := by
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_assoc, ← Polynomial.C_add, neg_add_cancel, Polynomial.C_0, add_zero, Polynomial.comp_X]
  have hge : Q.natDegree ≤ (Q.comp (Polynomial.X + Polynomial.C c)).natDegree := by
    have h2 := Polynomial.natDegree_comp_le
      (p := Q.comp (Polynomial.X + Polynomial.C c)) (q := Polynomial.X + Polynomial.C (-c))
    rwa [hinv, Polynomial.natDegree_X_add_C, mul_one] at h2
  rw [twistDistinguishedPoly_eq_comp_shift, le_antisymm hle hge, hQdeg]

theorem twistDistinguishedPoly_mul {O : Type*} [CommRing O] (v : Oˣ) {F G : O[X]}
    (hF : F.Monic) (hG : G.Monic) :
    twistDistinguishedPoly v (F * G) =
      twistDistinguishedPoly v F * twistDistinguishedPoly v G := by
  rw [twistDistinguishedPoly_def, twistDistinguishedPoly_def, twistDistinguishedPoly_def,
    hF.natDegree_mul hG, pow_add, Polynomial.mul_comp]
  ring

theorem twistDistinguishedPoly_pow {O : Type*} [CommRing O] (v : Oˣ) {F : O[X]}
    (hF : F.Monic) (k : ℕ) :
    twistDistinguishedPoly v (F ^ k) = twistDistinguishedPoly v F ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, twistDistinguishedPoly_mul v (hF.pow k) hF, ih]

theorem twistDistinguishedPoly_prod {O ι : Type*} [CommRing O] (v : Oˣ) (s : Finset ι)
    (F : ι → O[X]) (hF : ∀ i ∈ s, (F i).Monic) :
    twistDistinguishedPoly v (∏ i ∈ s, F i) = ∏ i ∈ s, twistDistinguishedPoly v (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      twistDistinguishedPoly_mul v (hF a (Finset.mem_insert_self a s))
        (Polynomial.monic_prod_of_monic s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- **Preservation of Weierstrass distinguishedness under principal-unit twists.** -/
theorem isDistinguishedAt_twistDistinguishedPoly {O : Type*} [CommRing O] [IsLocalRing O]
    (v : principalUnits O) {G : O[X]} (hG : G.IsDistinguishedAt (maximalIdeal O)) :
    (twistDistinguishedPoly v.1 G).IsDistinguishedAt (maximalIdeal O) := by
  have hmon := monic_twistDistinguishedPoly v.1 hG.monic
  have hdeg := natDegree_twistDistinguishedPoly v.1 hG.monic
  refine ⟨⟨fun {k} hk ↦ ?_⟩, hmon⟩
  rw [hdeg] at hk
  let π := IsLocalRing.residue O
  rw [← IsLocalRing.residue_eq_zero_iff]
  have hv1 : π ((v.1 : O) - 1) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact mem_principalUnits_iff.mp v.2
  have hv_sub : π (v.1 : O) - 1 = 0 := by
    rw [← map_one π, ← map_sub]
    exact hv1
  have hv : π (v.1 : O) = 1 := sub_eq_zero.mp hv_sub
  have hvinv : π ((v.1⁻¹ : Oˣ) : O) = 1 := by
    have hmul : π ((v.1⁻¹ : Oˣ) : O) * π (v.1 : O) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rwa [hv, mul_one] at hmul
  have hmap_G : G.map π = Polynomial.X ^ G.natDegree := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    split_ifs with hj
    · subst hj
      rw [hG.monic.coeff_natDegree, map_one]
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · rw [IsLocalRing.residue_eq_zero_iff]
        exact hG.1.mem hlt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  have hmap_tot : (twistDistinguishedPoly v.1 G).map π = Polynomial.X ^ G.natDegree := by
    rw [twistDistinguishedPoly_def, ← Polynomial.C_pow, Polynomial.map_mul, Polynomial.map_C,
      map_pow, hvinv, one_pow, Polynomial.C_1, one_mul, Polynomial.map_comp, hmap_G,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, hv1, hv, Polynomial.C_0, zero_add, Polynomial.C_1, one_mul,
      Polynomial.X_pow_comp]
  have hc := congrArg (fun P : (ResidueField O)[X] ↦ P.coeff k) hmap_tot
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow] at hc
  split_ifs at hc with hkeq
  · exact absurd hkeq hk.ne
  · exact hc

private lemma affinePoly_comp_inv {O : Type*} [CommRing O] (v : Oˣ) :
    (Polynomial.C ((v : O) - 1) + Polynomial.C (v : O) * Polynomial.X).comp
      (Polynomial.C (((v⁻¹ : Oˣ) : O) - 1) +
        Polynomial.C ((v⁻¹ : Oˣ) : O) * Polynomial.X) = Polynomial.X := by
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
    Polynomial.X_comp, mul_add, ← mul_assoc]
  repeat rw [← Polynomial.C_mul]
  rw [Units.mul_inv, Polynomial.C_1, one_mul, ← add_assoc, ← Polynomial.C_add]
  have h0 : ((v : O) - 1) + (v : O) * (((v⁻¹ : Oˣ) : O) - 1) = 0 := by
    rw [mul_sub, mul_one, Units.mul_inv]
    ring
  rw [h0, Polynomial.C_0, zero_add]

private noncomputable def affinePolyRingEquiv {O : Type*} [CommRing O] (v : Oˣ) :
    O[X] ≃+* O[X] where
  toFun P := P.comp (Polynomial.C ((v : O) - 1) + Polynomial.C (v : O) * Polynomial.X)
  invFun P := P.comp (Polynomial.C (((v⁻¹ : Oˣ) : O) - 1) +
    Polynomial.C ((v⁻¹ : Oˣ) : O) * Polynomial.X)
  left_inv P := by
    change (P.comp _).comp _ = P
    rw [Polynomial.comp_assoc, affinePoly_comp_inv v, Polynomial.comp_X]
  right_inv P := by
    have hinv := affinePoly_comp_inv v⁻¹
    rw [inv_inv] at hinv
    change (P.comp _).comp _ = P
    rw [Polynomial.comp_assoc, hinv, Polynomial.comp_X]
  map_mul' _ _ := Polynomial.mul_comp _ _ _
  map_add' _ _ := Polynomial.add_comp

/-- If $G \in \mathcal{O}[X]$ is irreducible, then `twistDistinguishedPoly v G` is irreducible. -/
theorem irreducible_twistDistinguishedPoly {O : Type*} [CommRing O] (v : Oˣ) {G : O[X]}
    (hG : Irreducible G) : Irreducible (twistDistinguishedPoly v G) := by
  have hirr_comp : Irreducible
      (G.comp (Polynomial.C ((v : O) - 1) + Polynomial.C (v : O) * Polynomial.X)) :=
    (MulEquiv.irreducible_iff (affinePolyRingEquiv v).toMulEquiv).mpr hG
  have hu : IsUnit (Polynomial.C ((v⁻¹ : Oˣ) : O) ^ G.natDegree) :=
    (v⁻¹.isUnit.map Polynomial.C).pow G.natDegree
  rw [twistDistinguishedPoly_def]
  exact (associated_unit_mul_left _ _ hu).irreducible_iff.mpr hirr_comp

section CompletePolyIdeal

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]

theorem coe_twistDistinguishedPoly (v : principalUnits O) (G : O[X]) :
    ((twistDistinguishedPoly v.1 G : O[X]) : O⟦X⟧) =
      PowerSeries.C ((v.1⁻¹ : Oˣ) : O) ^ G.natDegree * twistAlgEquiv v (G : O⟦X⟧) := by
  rw [twistDistinguishedPoly_def, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
    twistAlgEquiv_coe]

/-- `twistDistinguishedPoly v.1 G` and `twistAlgEquiv v (G : O⟦X⟧)` span the same ideal. -/
theorem span_twistDistinguishedPoly (v : principalUnits O) (G : O[X]) :
    Ideal.span {((twistDistinguishedPoly v.1 G : O[X]) : O⟦X⟧)} =
      Ideal.span {twistAlgEquiv v (G : O⟦X⟧)} := by
  have hu : IsUnit (PowerSeries.C ((v.1⁻¹ : Oˣ) : O) ^ G.natDegree : O⟦X⟧) :=
    ((v.1⁻¹.isUnit).map PowerSeries.C).pow G.natDegree
  rw [coe_twistDistinguishedPoly, Ideal.span_singleton_mul_left_unit hu]

end CompletePolyIdeal

section DVRPowerSeriesInvariants

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- `twistAlgEquiv v` preserves the power-series $\mu$-invariant over a complete DVR. -/
theorem muInvariant_twistAlgEquiv (v : principalUnits O) (F : O⟦X⟧) :
    (twistAlgEquiv v F).muInvariant = F.muInvariant := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hdvd (k : ℕ) :
      (k : ℕ∞) ≤ (twistAlgEquiv v F).muInvariant ↔ (k : ℕ∞) ≤ F.muInvariant := by
    rw [← PowerSeries.C_pow_dvd_iff_le_muInvariant hπ,
      ← PowerSeries.C_pow_dvd_iff_le_muInvariant hπ]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistAlgEquiv v⁻¹ q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨twistAlgEquiv v q, ?_⟩⟩
    · have h := congrArg (twistAlgEquiv v⁻¹) hq
      rwa [twistAlgEquiv_inv_apply_self, map_mul, twistAlgEquiv_C] at h
    · have h := congrArg (twistAlgEquiv v) hq
      rwa [map_mul, twistAlgEquiv_C] at h
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · have hvF : twistAlgEquiv v F ≠ 0 :=
      (map_ne_zero_iff (twistAlgEquiv v) (twistAlgEquiv v).injective).mpr hF
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.muInvariant_eq_top_iff.not.mpr hF)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.muInvariant_eq_top_iff.not.mpr hvF)
    rw [← hn, ← hm]
    exact le_antisymm (hm ▸ (hdvd n).mp hn.le) (hn ▸ (hdvd m).mpr hm.le)

/-- `twistAlgEquiv v` preserves the power-series $\lambda$-invariant over a complete DVR. -/
theorem lambdaInvariant_twistAlgEquiv (v : principalUnits O) (F : O⟦X⟧) :
    (twistAlgEquiv v F).lambdaInvariant = F.lambdaInvariant := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, u, _, hPdeg, hPdist, rfl⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hπ hF
  have hπm : π ^ m ≠ 0 := pow_ne_zero m hπ.ne_zero
  set u' : O⟦X⟧ := twistAlgEquiv v (u : O⟦X⟧) * PowerSeries.C ((v.1 : O) ^ P.natDegree)
  have hu_tot : IsUnit u' :=
    (u.isUnit.map (twistAlgEquiv v)).mul ((v.1.isUnit.pow P.natDegree).map PowerSeries.C)
  have hP_tw : (twistDistinguishedPoly v.1 P).IsDistinguishedAt (maximalIdeal O) :=
    isDistinguishedAt_twistDistinguishedPoly v hPdist
  have hH : (((twistDistinguishedPoly v.1 P : O[X]) : O⟦X⟧) * u').IsWeierstrassFactorization
      (twistDistinguishedPoly v.1 P) u' :=
    ⟨hP_tw, hu_tot, rfl⟩
  have hprod : twistAlgEquiv v (PowerSeries.C (π ^ m) * (u : O⟦X⟧) * (P : O⟦X⟧)) =
      PowerSeries.C (π ^ m) * (((twistDistinguishedPoly v.1 P : O[X]) : O⟦X⟧) * u') := by
    rw [map_mul, map_mul, twistAlgEquiv_C, coe_twistDistinguishedPoly, ← map_pow]
    have hcancel : PowerSeries.C (((v.1⁻¹ : Oˣ) : O) ^ P.natDegree) *
        PowerSeries.C ((v.1 : O) ^ P.natDegree) = (1 : O⟦X⟧) := by
      rw [← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one]
    calc PowerSeries.C (π ^ m) * twistAlgEquiv v (u : O⟦X⟧) * twistAlgEquiv v (P : O⟦X⟧)
        = PowerSeries.C (π ^ m) * twistAlgEquiv v (u : O⟦X⟧) *
            ((PowerSeries.C (((v.1⁻¹ : Oˣ) : O) ^ P.natDegree) *
              PowerSeries.C ((v.1 : O) ^ P.natDegree)) * twistAlgEquiv v (P : O⟦X⟧)) := by
          rw [hcancel, one_mul]
      _ = _ := by
          dsimp only [u']
          ring
  rw [hprod, PowerSeries.lambdaInvariant_C_mul hπm, ← hH.natDegree_eq_lambdaInvariant,
    natDegree_twistDistinguishedPoly v.1 hPdist.monic, hPdeg]

end DVRPowerSeriesInvariants

end DistinguishedPolyTwist

end TwistAutomorphism

/-! ### 3. Cyclotomically Twisted Iwasawa Modules and Twist-Invariance of $(\mu, \lambda)$ -/

section CyclotomicTwistModule

/-- Cyclotomically twisted $\mathcal{O}\llbracket X \rrbracket$-module carrier $M^{(v)}$ attached to
$v \in U^{(1)}(\mathcal{O})$ and $M$, keeping the base $\mathcal{O}$-module while twisting the
$\mathcal{O}\llbracket X \rrbracket$-action through `twistAlgEquiv v`. -/
@[ext]
structure CyclotomicTwist {O : Type*} [CommRing O] [IsLocalRing O]
    (v : principalUnits O) (M : Type*) where
  /-- Extracts the underlying element of `M` from `CyclotomicTwist v M`. -/
  ofTwist : M

/-- Integer-power cyclotomic twist $M^{(u, i)} := M^{(u^i)}$ for $u \in U^{(1)}(\mathcal{O})$. -/
abbrev TateTwistModule {O : Type*} [CommRing O] [IsLocalRing O] (u : principalUnits O)
    (i : ℤ) (M : Type*) :=
  CyclotomicTwist (u ^ i) M

section CarrierInstances

variable {O : Type*} [CommRing O] [IsLocalRing O] (v : principalUnits O) (M : Type*)

instance instInhabitedCyclotomicTwist [Inhabited M] : Inhabited (CyclotomicTwist v M) :=
  ⟨⟨default⟩⟩

instance instSubsingletonCyclotomicTwist [Subsingleton M] : Subsingleton (CyclotomicTwist v M) :=
  ⟨fun x y ↦ CyclotomicTwist.ext (Subsingleton.elim x.ofTwist y.ofTwist)⟩

instance instNontrivialCyclotomicTwist [Nontrivial M] : Nontrivial (CyclotomicTwist v M) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne M
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg CyclotomicTwist.ofTwist h)⟩⟩

instance instAddCommMonoidCyclotomicTwist [AddCommMonoid M] :
    AddCommMonoid (CyclotomicTwist v M) where
  zero := ⟨0⟩
  add x y := ⟨x.ofTwist + y.ofTwist⟩
  nsmul n x := ⟨n • x.ofTwist⟩
  add_assoc _ _ _ := CyclotomicTwist.ext (add_assoc _ _ _)
  zero_add _ := CyclotomicTwist.ext (zero_add _)
  add_zero _ := CyclotomicTwist.ext (add_zero _)
  nsmul_zero _ := CyclotomicTwist.ext (zero_nsmul _)
  nsmul_succ _ _ := CyclotomicTwist.ext (succ_nsmul _ _)
  add_comm _ _ := CyclotomicTwist.ext (add_comm _ _)

instance instAddCommGroupCyclotomicTwist [AddCommGroup M] :
    AddCommGroup (CyclotomicTwist v M) where
  neg x := ⟨-x.ofTwist⟩
  sub x y := ⟨x.ofTwist - y.ofTwist⟩
  zsmul n x := ⟨n • x.ofTwist⟩
  sub_eq_add_neg _ _ := CyclotomicTwist.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := CyclotomicTwist.ext (zero_zsmul _)
  zsmul_succ' n x := CyclotomicTwist.ext (SubNegMonoid.zsmul_succ' n x.ofTwist)
  zsmul_neg' n x := CyclotomicTwist.ext (SubNegMonoid.zsmul_neg' n x.ofTwist)
  neg_add_cancel _ := CyclotomicTwist.ext (neg_add_cancel _)

instance instBaseModuleCyclotomicTwist [AddCommMonoid M] [Module O M] :
    Module O (CyclotomicTwist v M) where
  smul r x := ⟨r • x.ofTwist⟩
  one_smul x := CyclotomicTwist.ext (one_smul O x.ofTwist)
  mul_smul r s x := CyclotomicTwist.ext (mul_smul r s x.ofTwist)
  smul_zero r := CyclotomicTwist.ext (smul_zero r)
  smul_add r x y := CyclotomicTwist.ext (smul_add r x.ofTwist y.ofTwist)
  add_smul r s x := CyclotomicTwist.ext (add_smul r s x.ofTwist)
  zero_smul x := CyclotomicTwist.ext (zero_smul O x.ofTwist)

@[scoped simp]
theorem ofTwist_zero [AddCommMonoid M] : (0 : CyclotomicTwist v M).ofTwist = 0 :=
  (rfl)

/-- Canonical $\mathcal{O}$-linear equivalence $M \simeq_{\mathcal{O}} M^{(v)}$ on the underlying
base $\mathcal{O}$-modules. -/
def toCyclotomicTwist {M : Type*} [AddCommMonoid M] [Module O M] :
    M ≃ₗ[O] CyclotomicTwist v M where
  toFun m := ⟨m⟩
  invFun := CyclotomicTwist.ofTwist
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
theorem ofTwist_toCyclotomicTwist {M : Type*} [AddCommMonoid M] [Module O M] (m : M) :
    (toCyclotomicTwist v m).ofTwist = m :=
  (rfl)

@[scoped simp]
theorem toCyclotomicTwist_ofTwist {M : Type*} [AddCommMonoid M] [Module O M]
    (x : CyclotomicTwist v M) : toCyclotomicTwist v x.ofTwist = x :=
  (rfl)

instance instBaseModuleFiniteCyclotomicTwist {M : Type*} [AddCommMonoid M] [Module O M]
    [Module.Finite O M] : Module.Finite O (CyclotomicTwist v M) :=
  Module.Finite.equiv (toCyclotomicTwist v)

/-- `CyclotomicTwist v M` is finitely generated over $\mathcal{O}$ if and only if $M$ is. -/
theorem baseModuleFinite_cyclotomicTwist_iff {M : Type*} [AddCommMonoid M] [Module O M] :
    Module.Finite O (CyclotomicTwist v M) ↔ Module.Finite O M :=
  ⟨fun _ ↦ Module.Finite.equiv (toCyclotomicTwist v).symm, fun _ ↦ inferInstance⟩

end CarrierInstances

section CompleteModuleStructure

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (v : principalUnits O) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]

noncomputable instance instSMulPowerSeriesCyclotomicTwist :
    SMul O⟦X⟧ (CyclotomicTwist v M) where
  smul f x := ⟨twistAlgEquiv v f • x.ofTwist⟩

noncomputable instance instModulePowerSeriesCyclotomicTwist :
    Module O⟦X⟧ (CyclotomicTwist v M) where
  one_smul x := CyclotomicTwist.ext (by
    change twistAlgEquiv v 1 • x.ofTwist = x.ofTwist
    rw [map_one, one_smul])
  mul_smul f g x := CyclotomicTwist.ext (by
    change twistAlgEquiv v (f * g) • x.ofTwist =
      twistAlgEquiv v f • (twistAlgEquiv v g • x.ofTwist)
    rw [map_mul, mul_smul])
  smul_zero f := CyclotomicTwist.ext (smul_zero (twistAlgEquiv v f))
  smul_add f x y := CyclotomicTwist.ext (smul_add (twistAlgEquiv v f) x.ofTwist y.ofTwist)
  add_smul f g x := CyclotomicTwist.ext (by
    change twistAlgEquiv v (f + g) • x.ofTwist =
      twistAlgEquiv v f • x.ofTwist + twistAlgEquiv v g • x.ofTwist
    rw [map_add, add_smul])
  zero_smul x := CyclotomicTwist.ext (by
    change twistAlgEquiv v 0 • x.ofTwist = 0
    rw [map_zero, zero_smul])

instance instIsScalarTowerCyclotomicTwist [Module O M] [IsScalarTower O O⟦X⟧ M] :
    IsScalarTower O O⟦X⟧ (CyclotomicTwist v M) where
  smul_assoc r f x := CyclotomicTwist.ext (by
    change twistAlgEquiv v (r • f) • x.ofTwist = r • (twistAlgEquiv v f • x.ofTwist)
    rw [map_smul, smul_assoc])

@[scoped simp]
theorem ofTwist_smul {M' : Type*} [AddCommGroup M'] [Module O⟦X⟧ M'] (f : O⟦X⟧)
    (x : CyclotomicTwist v M') :
    (f • x).ofTwist = twistAlgEquiv v f • x.ofTwist :=
  (rfl)

/-- Inverse-pair witness between `twistAlgEquiv v` and `twistAlgEquiv v⁻¹` as ring maps. -/
theorem ringHomInvPair_twistAlgEquiv :
    RingHomInvPair (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧) (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧) :=
  RingHomInvPair.mk
    (RingHom.ext fun f ↦ twistAlgEquiv_inv_apply_self v f)
    (RingHom.ext fun f ↦ twistAlgEquiv_apply_inv_self v f)

/-- Symmetric inverse-pair witness between `twistAlgEquiv v⁻¹` and `twistAlgEquiv v`. -/
theorem ringHomInvPair_twistAlgEquiv_symm :
    RingHomInvPair (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧) (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧) :=
  RingHomInvPair.mk
    (RingHom.ext fun f ↦ twistAlgEquiv_apply_inv_self v f)
    (RingHom.ext fun f ↦ twistAlgEquiv_inv_apply_self v f)

/-- Unwrapping `CyclotomicTwist v M` as a `(twistAlgEquiv v)`-semilinear equivalence onto `M`. -/
noncomputable def ofTwistSemilinearEquiv :
    @LinearEquiv O⟦X⟧ O⟦X⟧ _ _ (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧)
      (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧) (ringHomInvPair_twistAlgEquiv v)
      (ringHomInvPair_twistAlgEquiv_symm v) (CyclotomicTwist v M) M
      inferInstance inferInstance inferInstance inferInstance :=
  @LinearEquiv.mk O⟦X⟧ O⟦X⟧ _ _ (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧)
    (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧) (ringHomInvPair_twistAlgEquiv v)
    (ringHomInvPair_twistAlgEquiv_symm v) (CyclotomicTwist v M) M
    inferInstance inferInstance inferInstance inferInstance
    { toFun := CyclotomicTwist.ofTwist, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun m ↦ ⟨m⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Transport of `CyclotomicTwist` along equality of principal units. -/
noncomputable def cyclotomicTwistCongr {v₁ v₂ : principalUnits O} (h : v₁ = v₂) :
    CyclotomicTwist v₁ M ≃ₗ[O⟦X⟧] CyclotomicTwist v₂ M where
  toFun x := ⟨x.ofTwist⟩
  invFun y := ⟨y.ofTwist⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' f x := CyclotomicTwist.ext (by
    subst h
    rfl)

/-- Twisting by $1 \in U^{(1)}(\mathcal{O})$ is $\mathcal{O}\llbracket X \rrbracket$-linearly
isomorphic to $M$. -/
noncomputable def cyclotomicTwistOneEquiv :
    CyclotomicTwist (1 : principalUnits O) M ≃ₗ[O⟦X⟧] M where
  toFun := CyclotomicTwist.ofTwist
  invFun m := ⟨m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' f x := by rw [ofTwist_smul, twistAlgEquiv_one_apply, RingHom.id_apply]

/-- Iterated twists compose via $(M^{(v_1)})^{(v_2)} \simeq_{\mathcal{O}\llbracket X \rrbracket}
M^{(v_1 v_2)}$. -/
noncomputable def cyclotomicTwistMulEquiv (v₁ v₂ : principalUnits O) :
    CyclotomicTwist v₂ (CyclotomicTwist v₁ M) ≃ₗ[O⟦X⟧] CyclotomicTwist (v₁ * v₂) M where
  toFun x := ⟨x.ofTwist.ofTwist⟩
  invFun y := ⟨⟨y.ofTwist⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' f x := CyclotomicTwist.ext (by
    change (twistAlgEquiv v₁ (twistAlgEquiv v₂ f)) • x.ofTwist.ofTwist =
      twistAlgEquiv (v₁ * v₂) f • x.ofTwist.ofTwist
    rw [twistAlgEquiv_apply_twistAlgEquiv])

/-- Functorial action of `CyclotomicTwist v` on $\mathcal{O}\llbracket X \rrbracket$-linear maps. -/
def cyclotomicTwistMap {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N] (f : M →ₗ[O⟦X⟧] N) :
    CyclotomicTwist v M →ₗ[O⟦X⟧] CyclotomicTwist v N where
  toFun x := ⟨f x.ofTwist⟩
  map_add' x y := CyclotomicTwist.ext (f.map_add x.ofTwist y.ofTwist)
  map_smul' g x := CyclotomicTwist.ext (f.map_smul (twistAlgEquiv v g) x.ofTwist)

/-- **Coinvariant identification for twisted modules:**
$M^{(v)} / g M^{(v)} \simeq_{\mathcal{O}} M / \tau_v(g) M$. -/
noncomputable def quotSMulTopCyclotomicTwistEquiv [Module O M] [IsScalarTower O O⟦X⟧ M]
    (g : O⟦X⟧) :
    QuotSMulTop g (CyclotomicTwist v M) ≃ₗ[O] QuotSMulTop (twistAlgEquiv v g) M := by
  let N₁ := g • (⊤ : Submodule O⟦X⟧ (CyclotomicTwist v M))
  let N₂ := (twistAlgEquiv v g) • (⊤ : Submodule O⟦X⟧ M)
  let toMap : QuotSMulTop g (CyclotomicTwist v M) →+ QuotSMulTop (twistAlgEquiv v g) M :=
    QuotientAddGroup.lift N₁.toAddSubgroup
      ((Submodule.mkQ N₂).toAddMonoidHom.comp
        { toFun := CyclotomicTwist.ofTwist, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      (fun x hx ↦ by
        rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists] at hx
        obtain ⟨y, _, hy⟩ := hx
        change Submodule.Quotient.mk (p := N₂) x.ofTwist = 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨y.ofTwist, Submodule.mem_top, congrArg CyclotomicTwist.ofTwist hy⟩)
  let invMap : QuotSMulTop (twistAlgEquiv v g) M →+ QuotSMulTop g (CyclotomicTwist v M) :=
    QuotientAddGroup.lift N₂.toAddSubgroup
      ((Submodule.mkQ N₁).toAddMonoidHom.comp
        { toFun := fun m ↦ (⟨m⟩ : CyclotomicTwist v M)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl })
      (fun m hm ↦ by
        rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists] at hm
        obtain ⟨y, _, hy⟩ := hm
        change Submodule.Quotient.mk (p := N₁) (⟨m⟩ : CyclotomicTwist v M) = 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨⟨y⟩, Submodule.mem_top, CyclotomicTwist.ext hy⟩)
  refine
    { toFun := toMap
      invFun := invMap
      left_inv := fun q ↦ by
        obtain ⟨⟨m⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      right_inv := fun q ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl
      map_add' := toMap.map_add
      map_smul' := fun r q ↦ by
        obtain ⟨⟨m⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rfl }

/-- **Twisted cyclotomic coinvariant equivalence:**
$M^{(u, i)} / \omega_{p, n} M^{(u, i)} \simeq_{\mathcal{O}} M / (u^{i p^n}(1 + X)^{p^n} - 1) M$. -/
noncomputable def quotSMulTopTateTwistOmegaEquiv (p : ℕ) (u : principalUnits O) (i : ℤ)
    [Module O M] [IsScalarTower O O⟦X⟧ M] (n : ℕ) :
    QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M) ≃ₗ[O]
      QuotSMulTop (PowerSeries.C ((((u ^ i).1 : O)) ^ p ^ n) * (1 + PowerSeries.X) ^ p ^ n - 1)
        M :=
  quotSMulTopCyclotomicTwistEquiv (u ^ i) M (Iwasawa.omegaSeries p O n) ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (by rw [twistAlgEquiv_omegaSeries])).restrictScalars O

/-- **Quotient-module twist isomorphism:**
$(\mathcal{O}\llbracket X \rrbracket / (F))^{(v)} \simeq_{\mathcal{O}\llbracket X \rrbracket}
\mathcal{O}\llbracket X \rrbracket / (\tau_{v^{-1}}(F))$. -/
noncomputable def cyclotomicTwistQuotientSpanEquiv (F : O⟦X⟧) :
    CyclotomicTwist v (O⟦X⟧ ⧸ Ideal.span {F}) ≃ₗ[O⟦X⟧]
      (O⟦X⟧ ⧸ Ideal.span {twistAlgEquiv v⁻¹ F}) := by
  let toMap : (O⟦X⟧ ⧸ Ideal.span {F}) →+ (O⟦X⟧ ⧸ Ideal.span {twistAlgEquiv v⁻¹ F}) :=
    QuotientAddGroup.lift (Ideal.span {F}).toAddSubgroup
      ((Ideal.Quotient.mk (Ideal.span {twistAlgEquiv v⁻¹ F})).toAddMonoidHom.comp
        (twistAlgEquiv v⁻¹).toAddMonoidHom)
      (fun h hh ↦ by
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hh
        obtain ⟨q, rfl⟩ := hh
        change Ideal.Quotient.mk _ (twistAlgEquiv v⁻¹ (F * q)) = 0
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨twistAlgEquiv v⁻¹ q, rfl⟩)
  let invMap : (O⟦X⟧ ⧸ Ideal.span {twistAlgEquiv v⁻¹ F}) →+ (O⟦X⟧ ⧸ Ideal.span {F}) :=
    QuotientAddGroup.lift (Ideal.span {twistAlgEquiv v⁻¹ F}).toAddSubgroup
      ((Ideal.Quotient.mk (Ideal.span {F})).toAddMonoidHom.comp
        (twistAlgEquiv v).toAddMonoidHom)
      (fun h hh ↦ by
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hh
        obtain ⟨q, rfl⟩ := hh
        change Ideal.Quotient.mk _ (twistAlgEquiv v (twistAlgEquiv v⁻¹ F * q)) = 0
        rw [map_mul, twistAlgEquiv_apply_inv_self, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        exact ⟨twistAlgEquiv v q, rfl⟩)
  refine
    { toFun := fun x ↦ toMap x.ofTwist
      invFun := fun y ↦ ⟨invMap y⟩
      left_inv := fun x ↦ by
        obtain ⟨h, hx⟩ := Ideal.Quotient.mk_surjective x.ofTwist
        apply CyclotomicTwist.ext
        change invMap (toMap x.ofTwist) = x.ofTwist
        rw [← hx]
        change Ideal.Quotient.mk _ (twistAlgEquiv v (twistAlgEquiv v⁻¹ h)) = _
        rw [twistAlgEquiv_apply_inv_self]
      right_inv := fun y ↦ by
        obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk _ (twistAlgEquiv v⁻¹ (twistAlgEquiv v h)) = _
        rw [twistAlgEquiv_inv_apply_self]
      map_add' := fun x y ↦ toMap.map_add x.ofTwist y.ofTwist
      map_smul' := fun g x ↦ by
        obtain ⟨h, hx⟩ := Ideal.Quotient.mk_surjective x.ofTwist
        rw [RingHom.id_apply, ofTwist_smul, ← hx]
        change Ideal.Quotient.mk _ (twistAlgEquiv v⁻¹ (twistAlgEquiv v g * h)) =
          g • Ideal.Quotient.mk _ (twistAlgEquiv v⁻¹ h)
        rw [map_mul, twistAlgEquiv_inv_apply_self, map_mul]
        rfl }

/-- **Level-$n$ coinvariant equivalence for twisted cyclic quotients.** Identifies
$(\mathcal{O}\llbracket X \rrbracket / (F))^{(u, i)} / \omega_{p, n}$ with
$(\mathcal{O}\llbracket X \rrbracket / (\tau_{u^{-i}}(F))) / \omega_{p, n}$. -/
noncomputable def quotSMulTopTateTwistQuotientSpanEquiv (p : ℕ) (u : principalUnits O) (i : ℤ)
    (F : O⟦X⟧) (n : ℕ) :
    QuotSMulTop (Iwasawa.omegaSeries p O n)
        (TateTwistModule u i (O⟦X⟧ ⧸ Ideal.span {F})) ≃ₗ[O⟦X⟧]
      QuotSMulTop (Iwasawa.omegaSeries p O n)
        (O⟦X⟧ ⧸ Ideal.span {twistAlgEquiv (u ^ (-i)) F}) :=
  QuotSMulTop.congr (Iwasawa.omegaSeries p O n)
    (cyclotomicTwistQuotientSpanEquiv (u ^ i) F ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by rw [zpow_neg]))

private theorem moduleFinite_cyclotomicTwist_of_finite [hM : Module.Finite O⟦X⟧ M] :
    Module.Finite O⟦X⟧ (CyclotomicTwist v M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  refine ⟨⟨s.image (fun m ↦ (⟨m⟩ : CyclotomicTwist v M)), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : x.ofTwist ∈ Submodule.span O⟦X⟧ (s : Set M) := hs ▸ Submodule.mem_top
  have hwrap : x = ⟨x.ofTwist⟩ := rfl
  rw [Finset.coe_image, hwrap]
  refine Submodule.span_induction (fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩)
    (Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun f m _ hm ↦ ?_) hx
  have hsmul : twistAlgEquiv v⁻¹ f • (⟨m⟩ : CyclotomicTwist v M) = ⟨f • m⟩ :=
    CyclotomicTwist.ext (by
      change twistAlgEquiv v (twistAlgEquiv v⁻¹ f) • m = f • m
      rw [twistAlgEquiv_apply_inv_self])
  rw [← hsmul]
  exact Submodule.smul_mem _ (twistAlgEquiv v⁻¹ f) hm

instance instModuleFinitePowerSeriesCyclotomicTwist [Module.Finite O⟦X⟧ M] :
    Module.Finite O⟦X⟧ (CyclotomicTwist v M) :=
  moduleFinite_cyclotomicTwist_of_finite v M

/-- `CyclotomicTwist v M` is finitely generated over $\mathcal{O}\llbracket X \rrbracket$ if and
only if $M$ is. -/
theorem moduleFinite_cyclotomicTwist_iff :
    Module.Finite O⟦X⟧ (CyclotomicTwist v M) ↔ Module.Finite O⟦X⟧ M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have h2 : Module.Finite O⟦X⟧ (CyclotomicTwist v⁻¹ (CyclotomicTwist v M)) :=
    @moduleFinite_cyclotomicTwist_of_finite O _ _ _ v⁻¹ _ _ _ h
  let heq : CyclotomicTwist v⁻¹ (CyclotomicTwist v M) ≃ₗ[O⟦X⟧] M :=
    cyclotomicTwistMulEquiv M v v⁻¹ ≪≫ₗ
      cyclotomicTwistCongr M (mul_inv_cancel v) ≪≫ₗ cyclotomicTwistOneEquiv M
  exact Module.Finite.equiv heq

/-- `CyclotomicTwist v` commutes with binary products of $\mathcal{O}\llbracket X \rrbracket$
modules. -/
noncomputable def cyclotomicTwistProdEquiv (M₁ M₂ : Type*) [AddCommGroup M₁] [Module O⟦X⟧ M₁]
    [AddCommGroup M₂] [Module O⟦X⟧ M₂] :
    CyclotomicTwist v (M₁ × M₂) ≃ₗ[O⟦X⟧] CyclotomicTwist v M₁ × CyclotomicTwist v M₂ :=
  { toFun := fun x ↦ (⟨x.ofTwist.1⟩, ⟨x.ofTwist.2⟩), invFun := fun y ↦ ⟨(y.1.ofTwist, y.2.ofTwist)⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- `CyclotomicTwist v` commutes with indexed products of $\mathcal{O}\llbracket X \rrbracket$
modules. -/
noncomputable def cyclotomicTwistPiEquiv {ι : Type*} (N : ι → Type*) [∀ i, AddCommGroup (N i)]
    [∀ i, Module O⟦X⟧ (N i)] :
    CyclotomicTwist v (∀ i, N i) ≃ₗ[O⟦X⟧] ∀ i, CyclotomicTwist v (N i) :=
  { toFun := fun x i ↦ ⟨x.ofTwist i⟩, invFun := fun y ↦ ⟨fun i ↦ (y i).ofTwist⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Annihilator transformation $\mathrm{Ann}(M^{(v)}) = \tau_v^{-1}(\mathrm{Ann}(M))$. -/
theorem annihilator_cyclotomicTwist :
    Module.annihilator O⟦X⟧ (CyclotomicTwist v M) =
      (Module.annihilator O⟦X⟧ M).comap (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧) := by
  ext f
  simp only [Module.mem_annihilator, Ideal.mem_comap]
  exact ⟨fun h m ↦ congrArg CyclotomicTwist.ofTwist (h ⟨m⟩),
    fun h x ↦ CyclotomicTwist.ext (h x.ofTwist)⟩

private theorem isTorsion_cyclotomicTwist_of_isTorsion (hM : Module.IsTorsion O⟦X⟧ M) :
    Module.IsTorsion O⟦X⟧ (CyclotomicTwist v M) := by
  intro x
  obtain ⟨⟨a, ha⟩, hax⟩ := @hM x.ofTwist
  refine ⟨⟨twistAlgEquiv v⁻¹ a, twistAlgEquiv_mem_nonZeroDivisors v⁻¹ ha⟩, CyclotomicTwist.ext ?_⟩
  change twistAlgEquiv v (twistAlgEquiv v⁻¹ a) • x.ofTwist = 0
  rw [twistAlgEquiv_apply_inv_self]
  simpa [Submonoid.smul_def] using hax

/-- `CyclotomicTwist v M` is $\mathcal{O}\llbracket X \rrbracket$-torsion if and only if $M$ is. -/
theorem isTorsion_cyclotomicTwist_iff :
    Module.IsTorsion O⟦X⟧ (CyclotomicTwist v M) ↔ Module.IsTorsion O⟦X⟧ M := by
  refine ⟨fun h ↦ ?_, isTorsion_cyclotomicTwist_of_isTorsion v M⟩
  have h2 := isTorsion_cyclotomicTwist_of_isTorsion v⁻¹ (CyclotomicTwist v M) h
  let heq : CyclotomicTwist v⁻¹ (CyclotomicTwist v M) ≃ₗ[O⟦X⟧] M :=
    cyclotomicTwistMulEquiv M v v⁻¹ ≪≫ₗ
      cyclotomicTwistCongr M (mul_inv_cancel v) ≪≫ₗ cyclotomicTwistOneEquiv M
  exact h2.of_surjective heq.surjective

/-- **Exact twist-invariance of vertical torsion blocks:**
$(\mathcal{O}\llbracket X \rrbracket / (\varpi^m))^{(v)} \simeq_{\mathcal{O}\llbracket X \rrbracket}
\mathcal{O}\llbracket X \rrbracket / (\varpi^m)$. -/
noncomputable def cyclotomicTwistVerticalBlockEquiv (ϖ : O) (m : ℕ) :
    CyclotomicTwist v (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)}) ≃ₗ[O⟦X⟧]
      (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)}) :=
  cyclotomicTwistQuotientSpanEquiv v (PowerSeries.C (ϖ ^ m)) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [twistAlgEquiv_C])

end CompleteModuleStructure

section VerticalBlockCardinality

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- **Vertical block twisted coinvariant cardinality over $\mathcal{O}\llbracket X \rrbracket$.** -/
theorem natCard_quotSMulTop_tateTwist_verticalBlock {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField O) p] {ϖ : O} (hϖ : Irreducible ϖ) (u : principalUnits O) (i : ℤ)
    (m n : ℕ) :
    Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n)
      (TateTwistModule u i (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)}))) =
        Nat.card (ResidueField O) ^ (m * p ^ n) := by
  have hpO : (p : O) ∈ maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  let eqv := QuotSMulTop.congr (Iwasawa.omegaSeries p O n)
    (cyclotomicTwistVerticalBlockEquiv (u ^ i) ϖ m)
  rw [Nat.card_congr eqv.toEquiv, Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one]
  exact TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one hϖ
    (Fact.out : p.Prime) hpO m n

/-- **Vertical block twisted coinvariant cardinality over $\mathbb{Z}_p$.** -/
theorem natCard_quotSMulTop_tateTwist_verticalBlock_padicInt (p : ℕ) [Fact p.Prime]
    (u : principalUnits ℤ_[p]) (i : ℤ) (m n : ℕ) :
    Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (TateTwistModule u i (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m)}))) =
        p ^ (m * p ^ n) := by
  rw [natCard_quotSMulTop_tateTwist_verticalBlock PadicInt.irreducible_p u i m n,
    PadicInt.card_residueField]

end VerticalBlockCardinality

/-! ### 4. Concrete Ground Producers and Non-Vacuity Witnesses for `CyclotomicTwist` -/

section GroundWitnesses

/-- Concrete ground producer 1: the twisted generator $\overline{1}$ in the $i$-th twist of
$\mathbb{Z}_3\llbracket X \rrbracket / (X^2 + 3X + 3)$ at $u = 4 \in U^{(1)}(\mathbb{Z}_3)$. -/
noncomputable def padic3EisensteinTwistGen (i : ℤ) :
    TateTwistModule (padicPrincipalUnitOneAddPow 3 le_rfl) i
      (ℤ_[3]⟦X⟧ ⧸ Ideal.span
        {((Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X +
            Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}) :=
  ⟨Ideal.Quotient.mk _ 1⟩

/-- Concrete ground producer 2: the twisted diagonal generator $(\overline{1}, \overline{1})$ in
the $i$-th twist of $(\mathbb{Z}_2\llbracket X \rrbracket / (2)) \times
(\mathbb{Z}_2\llbracket X \rrbracket / (X^2 + 2))$ at $u = 5 = 1 + 4 \in U^{(1)}(\mathbb{Z}_2)$. -/
noncomputable def padic2MixedTwistGen (i : ℤ) :
    TateTwistModule (padicPrincipalUnitOneAddPow 2 (by decide : 1 ≤ 2)) i
      ((ℤ_[2]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (2 : ℤ_[2])}) ×
       (ℤ_[2]⟦X⟧ ⧸ Ideal.span
        {((Polynomial.X ^ 2 + Polynomial.C (2 : ℤ_[2]) : ℤ_[2][X]) : ℤ_[2]⟦X⟧)})) :=
  ⟨(Ideal.Quotient.mk _ 1, Ideal.Quotient.mk _ 1)⟩

/-- Ground non-vacuity for `padic3EisensteinTwistGen`: for every $i \in \mathbb{Z}$,
`padic3EisensteinTwistGen i ≠ 0` in a nontrivial finitely generated $\mathbb{Z}_3$-module. -/
theorem padic3EisensteinTwistGen_ne_zero (i : ℤ) :
    let M₃ := ℤ_[3]⟦X⟧ ⧸ Ideal.span
      {((Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X +
          Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    let u₃ := padicPrincipalUnitOneAddPow 3 le_rfl
    padic3EisensteinTwistGen i ≠ 0 ∧
      Nontrivial (TateTwistModule u₃ i M₃) ∧
      Module.Finite ℤ_[3] (TateTwistModule u₃ i M₃) := by
  intro M₃ u₃
  set F : ℤ_[3][X] := Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X +
    Polynomial.C (3 : ℤ_[3])
  have hp3 : (3 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hE : F.IsEisensteinAt (maximalIdeal ℤ_[3]) :=
    TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible hp3 PadicInt.irreducible_p le_rfl
  have hdeg : F.natDegree = 2 := Polynomial.natDegree_X_pow_add_C_mul_X_add_C _ _ le_rfl
  have hmon : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [F]
  have hF : F.IsDistinguishedAt (maximalIdeal ℤ_[3]) := ⟨hE.isWeaklyEisensteinAt, hmon⟩
  have hH := hF.isWeierstrassFactorizationAt
  have hfin : Module.Finite ℤ_[3] M₃ := hH.finite_quotient
  have hfree : Module.Free ℤ_[3] M₃ := hH.free_quotient
  have hrank : Module.finrank ℤ_[3] M₃ = 2 := hH.finrank_quotient.trans hdeg
  have hnt : Nontrivial M₃ := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : Module.finrank ℤ_[3] M₃ = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hne : padic3EisensteinTwistGen i ≠ 0 := by
    intro h0
    exact zero_ne_one (congrArg CyclotomicTwist.ofTwist h0).symm
  exact ⟨hne, inferInstance, inferInstance⟩

/-- Ground non-vacuity for `padic2MixedTwistGen`: for every $i \in \mathbb{Z}$,
`padic2MixedTwistGen i ≠ 0` in a nontrivial twisted module whose vertical factor has level-$n$
coinvariant order $2^{2^n}$ for every $n \in \mathbb{N}$. -/
theorem padic2MixedTwistGen_ne_zero (i : ℤ) :
    let V₂ := ℤ_[2]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (2 : ℤ_[2])}
    let H₂ := ℤ_[2]⟦X⟧ ⧸ Ideal.span
      {((Polynomial.X ^ 2 + Polynomial.C (2 : ℤ_[2]) : ℤ_[2][X]) : ℤ_[2]⟦X⟧)}
    let u₂ := padicPrincipalUnitOneAddPow 2 (by decide : 1 ≤ 2)
    padic2MixedTwistGen i ≠ 0 ∧
      Nontrivial (TateTwistModule u₂ i (V₂ × H₂)) ∧
      ∀ n : ℕ,
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries 2 ℤ_[2] n) (TateTwistModule u₂ i V₂)) =
          2 ^ 2 ^ n := by
  intro V₂ H₂ u₂
  obtain ⟨hntV, _, _, _, _, _⟩ := Iwasawa.padicInt_quotient_C_p_mu_one_witness 2
  have hne : padic2MixedTwistGen i ≠ 0 := by
    intro h0
    exact zero_ne_one (congrArg (Prod.fst ∘ CyclotomicTwist.ofTwist) h0).symm
  refine ⟨hne, inferInstance, fun n ↦ ?_⟩
  have hcard := natCard_quotSMulTop_tateTwist_verticalBlock_padicInt 2 u₂ i 1 n
  rwa [pow_one, one_mul] at hcard

end GroundWitnesses

end CyclotomicTwistModule

end EtaleCohomology.TowerDescent
