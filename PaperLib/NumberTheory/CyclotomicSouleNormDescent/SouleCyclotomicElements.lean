module

public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.CircularUnitDistribution
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.CyclotomicGaloisDescent
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.KummerLogDerivative
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.SouleChernLifting
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.SouleNormClasses
public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.TateTwistCohomology

import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Soulé Cyclotomic Elements, Kubert Distribution Relations, and K-Theory Realization

This module serves as the primary entry point for Soulé's cyclotomic cohomology classes over
$\mathbb{Q}$ and cyclotomic towers, combining norm-compatible circular units, continuous
Tate-twist cohomology, Galois descent, Kummer logarithmic derivatives, and higher algebraic
$K$-theory étale Chern characters.

## Main Definitions and Theorems

* **Canonical Soulé cyclotomic elements**:
  - `souleCyclotomicElement`: the inverse-limit class in
    $H^1_{\mathrm{cont}}(G_{\mathbb{Q}}, \mathbb{Z}_p(i))$ associated to the norm-compatible
    system $\{1 - \zeta_{p^n}^a\}_{n \ge 1}$ (`Nat.Coprime a p`), with level projection
    `souleCyclotomicElement_level` and step compatibility `reduce_souleCyclotomicElement_succ`.
  - `souleRealCyclotomicElement`: the symmetrized real cyclotomic Soulé element associated to
    $\{(1 - \zeta_{p^n}^a)(1 - \zeta_{p^n}^{-a})\}_{n \ge 1}$, together with unconditional
    even-weight vanishing `souleRealCyclotomicElement_eq_zero_of_even` for odd primes `p`.
* **Galois equivariance and cyclotomic scaling**:
  - `souleCyclotomicElement_galoisAct` and `souleCyclotomicElement_scale`: for every `a` coprime
    to `p`, acting by a Galois automorphism with cyclotomic character `a` yields
    $c_i(a) = a^{1 - i} \cdot c_i(1)$ in $H^1_{\mathrm{cont}}(G_{\mathbb{Q}}, \mathbb{Z}_p(i))$.
* **Kubert distribution relations**:
  - `sum_souleClassLevel_kubert`: general finite-level Kubert distribution relation on
    `souleClassLevel` for any primitive $(dq)$-th root of unity in a cyclotomic layer over any
    field `K` with `NeZero (p : K)`.
  - `sum_souleClassLevel_kubert_tame`: tame-conductor Kubert distribution relation for
    $\eta_m \zeta_{p^n}$ with $m = d q$ prime to $p$.
  - `sum_souleCyclotomicElement_level_kubert_pow`: vertical $p^r$-distribution relation on
    level-$(n + r)$ projections of `souleCyclotomicElement`.
* **Étale Chern character realization**:
  - `souleCyclotomicElement_level_mem_chern_image`: at every level `n ≥ 1` and weight `i ≥ 1`,
    `(souleCyclotomicElement rs (i : ℤ) a ha).level n` lies in the image of `souleChernTransfer`
    applied to $K_1(\mathcal{O}_{F_n}[1/p])$ and a Bott element
    $\beta_n \in K_2(\mathcal{O}_{F_n}[1/p]; \mathbb{Z}/p^n\mathbb{Z})$ with
    $c_{1,0}(\beta_n) = \zeta_{p^n}$.
* **Concrete non-vacuity and sanity witnesses**:
  - `witness_soule_rat_p5_i3` (`p = 5`, `i = 3`, $B_2 / 2 \equiv 3 \not\equiv 0 \pmod{5}$),
  - `witness_soule_rat_p7_i3` (`p = 7`, `i = 3`, $B_4 / 4 \equiv 6 \not\equiv 0 \pmod{7}$),
  - `witness_soule_even_vanishing_p5_i2` (`p = 5`, `i = 2`),
  - `witness_soule_p2_i3` (`p = 2`, `i = 3`, Case A nonvanishing and Chern realization).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped NumberField BigOperators
open TauCeti TauCeti.ContCohomology

namespace NumberField.CyclotomicSoule

/-! ## Section 1: Canonical Soulé Cyclotomic Elements and Inverse-System Compatibility -/

section CanonicalElements

variable {p : ℕ} [Fact p.Prime]

/-- Canonical Soulé cyclotomic element in
`ContinuousH1ZpTwist (AbsoluteGaloisGroup ℚ) (absCyclotomicChar ℚ p) i` attached to the
norm-compatible cyclotomic unit system `{1 - ζ_{p^n}^a}_{n ≥ 1}` for `Nat.Coprime a p`. -/
noncomputable def souleCyclotomicElement (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) :
    ContinuousH1ZpTwist (AbsoluteGaloisGroup ℚ) (absCyclotomicChar ℚ p) i :=
  souleElement rs i (cyclotomicOneSubUnitSystem rs a ha)

/-- Definitional unfolding of `souleCyclotomicElement` in terms of `souleElement`. -/
theorem souleCyclotomicElement_def (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) :
    souleCyclotomicElement rs i a ha = souleElement rs i (cyclotomicOneSubUnitSystem rs a ha) := by
  rfl

/-- Level-`n` projection (`1 ≤ n`) of `souleCyclotomicElement` equals `souleClassLevel` of
`1 - ζ_{p^n}^a`. -/
@[simp] theorem souleCyclotomicElement_level (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    (souleCyclotomicElement rs i a ha).level n =
      souleClassLevel rs i n (cyclotomicOneSubUnit rs a ha n hn) := by
  rw [souleCyclotomicElement_def, souleElement_level _ _ _ n hn, cyclotomicOneSubUnitSystem_unit]

/-- Symmetrized real cyclotomic Soulé element attached to
`{(1 - ζ_{p^n}^a)(1 - ζ_{p^n}^{-a})}_{n ≥ 1}` for `Nat.Coprime a p`. -/
noncomputable def souleRealCyclotomicElement (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) :
    ContinuousH1ZpTwist (AbsoluteGaloisGroup ℚ) (absCyclotomicChar ℚ p) i :=
  souleElement rs i (realCyclotomicUnitSystem rs a ha)

/-- Definitional unfolding of `souleRealCyclotomicElement` in terms of `souleElement`. -/
theorem souleRealCyclotomicElement_def (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) :
    souleRealCyclotomicElement rs i a ha =
      souleElement rs i (realCyclotomicUnitSystem rs a ha) := by
  rfl

/-- Level-`n` projection (`1 ≤ n`) of `souleRealCyclotomicElement` equals `souleClassLevel` of
the symmetrized real cyclotomic unit `(1 - ζ_{p^n}^a)(1 - ζ_{p^n}^{-a})`. -/
@[simp] theorem souleRealCyclotomicElement_level (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    (souleRealCyclotomicElement rs i a ha).level n =
      souleClassLevel rs i n (realCyclotomicLayerUnit rs a ha n hn) := by
  rw [souleRealCyclotomicElement_def, souleElement_level _ _ _ n hn, realCyclotomicUnitSystem_unit]

/-- Exact field-norm compatibility of the circular units `1 - ζ_{p^n}^a` across every step
`n + 1 → n` (`1 ≤ n`) of the cyclotomic `ℤ_p`-tower over `ℚ`. -/
theorem cyclotomicOneSubUnit_norm_compat (rs : CyclotomicRootTower ℚ p) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    cyclotomicLayerNormUnits rs n
        (cyclotomicOneSubUnit rs a ha (n + 1) (Nat.le_succ_of_le hn)) =
      cyclotomicOneSubUnit rs a ha n hn := by
  simpa only [cyclotomicOneSubUnitSystem_unit] using
    (cyclotomicOneSubUnitSystem rs a ha).norm_compat n hn

/-- Exact inverse-system compatibility of `souleCyclotomicElement`: reducing the level-`(n + 1)`
cohomology class modulo `p ^ n` recovers the level-`n` class. -/
theorem reduce_souleCyclotomicElement_succ (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ)
    (ha : Nat.Coprime a p) (n : ℕ) :
    explicitCoeff1 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ p) i (n + 1))
        (ZModTwist.reduce (tateTwistChar (absCyclotomicChar ℚ p) i) (Nat.le_succ n))
        continuous_of_discreteTopology ((souleCyclotomicElement rs i a ha).level (n + 1)) =
      (souleCyclotomicElement rs i a ha).level n :=
  (souleCyclotomicElement rs i a ha).compat (Nat.le_succ n)

/-- **Even-weight vanishing for real cyclotomic Soulé elements**: for every odd prime `p`, every
even twist `i : ℤ`, and every `a` coprime to `p`, `souleRealCyclotomicElement rs i a ha = 0`. -/
theorem souleRealCyclotomicElement_eq_zero_of_even (hp2 : p ≠ 2) (rs : CyclotomicRootTower ℚ p)
    {i : ℤ} (hi : Even i) (a : ℕ) (ha : Nat.Coprime a p) :
    souleRealCyclotomicElement rs i a ha = 0 :=
  souleElement_realCyclotomicUnitSystem_eq_zero_of_even hp2 rs hi a ha

end CanonicalElements

/-! ## Section 2: Galois Equivariance and Cyclotomic Scaling -/

section GaloisScaling

variable {p : ℕ} [Fact p.Prime]

private theorem isUnit_natCast_padicInt {a : ℕ} (ha : Nat.Coprime a p) :
    IsUnit (a : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  rw [PadicInt.isUnit_iff]
  have hndvd : ¬ p ∣ a := (hp.coprime_iff_not_dvd).mp ha.symm
  have hval : multiplicity p a = 0 := multiplicity_eq_zero_of_not_dvd hndvd
  have ha0 : (a : ℚ_[p]) ≠ 0 := by
    intro h0
    have ha0' : a = 0 := Nat.cast_eq_zero.mp h0
    subst ha0'
    exact hndvd (dvd_zero p)
  change ‖((a : ℤ_[p]) : ℚ_[p])‖ = 1
  rw [PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation ha0]
  have hv : Padic.valuation (a : ℚ_[p]) = 0 := by
    rw [show (a : ℚ_[p]) = ((a : ℚ) : ℚ_[p]) by norm_cast,
      Padic.valuation_ratCast, padicValRat.of_nat, hval, Nat.cast_zero]
  rw [hv, neg_zero, zpow_zero]

/-- The canonical unit `(a : ℤ_[p])ˣ` associated to a natural number `a` coprime to `p`. -/
noncomputable def padicIntUnitOfCoprime {a : ℕ} (ha : Nat.Coprime a p) : ℤ_[p]ˣ :=
  (isUnit_natCast_padicInt ha).unit

@[simp] theorem coe_padicIntUnitOfCoprime {a : ℕ} (ha : Nat.Coprime a p) :
    (padicIntUnitOfCoprime ha : ℤ_[p]) = (a : ℤ_[p]) :=
  (isUnit_natCast_padicInt ha).unit_spec

private theorem exists_galois_absCyclotomicChar_eq (u : ℤ_[p]ˣ) :
    ∃ τ : AbsoluteGaloisGroup ℚ, absCyclotomicChar ℚ p τ = u := by
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
  exact ⟨absoluteGaloisGroupRestrictEquiv ℚ σ, by
    rw [absCyclotomicChar_apply, ContinuousMulEquiv.symm_apply_apply, hσ]⟩

private theorem zeta_pow_zmod_val (rs : CyclotomicRootTower ℚ p) (n b : ℕ) :
    (rs.zeta n : SeparableClosure ℚ) ^ (b : ZMod (p ^ n)).val =
      (rs.zeta n : SeparableClosure ℚ) ^ b := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have _ : NeZero (p ^ n) := ⟨hpos.ne'⟩
  have hpow : (rs.zeta n : SeparableClosure ℚ) ^ (p ^ n) = 1 :=
    (Units.val_pow_eq_pow_val (rs.zeta n) (p ^ n)).symm.trans
      (by rw [(rs.isPrimitiveRoot n).pow_eq_one, Units.val_one])
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod b (p ^ n), pow_add, pow_mul, hpow, one_pow, one_mul]

/-- If `τ ∈ G_ℚ` has cyclotomic character `b ∈ ℤ_pˣ`, then `τ` maps the norm-compatible unit
system `{1 - ζ_{p^n}^a}` to `{1 - ζ_{p^n}^{a * b}}`. -/
theorem galoisActUnitSystem_cyclotomicOneSubUnitSystem (rs : CyclotomicRootTower ℚ p)
    (a b : ℕ) (ha : Nat.Coprime a p) (hb : Nat.Coprime b p)
    (τ : AbsoluteGaloisGroup ℚ) (hτ : absCyclotomicChar ℚ p τ = padicIntUnitOfCoprime hb) :
    galoisActUnitSystem rs τ (cyclotomicOneSubUnitSystem rs a ha) =
      cyclotomicOneSubUnitSystem rs (a * b) (ha.mul_left hb) := by
  refine NormCompatibleUnitTower.ext fun n hn ↦ Units.ext (Subtype.ext ?_)
  rw [galoisActUnitSystem_unit, cyclotomicOneSubUnitSystem_unit, cyclotomicOneSubUnitSystem_unit]
  change ((cyclotomicLayerAut rs n τ (cyclotomicOneSubUnit rs a ha n hn : cyclotomicLayer rs n) :
    cyclotomicLayer rs n) : SeparableClosure ℚ) = _
  rw [coe_cyclotomicLayerAut, coe_cyclotomicOneSubUnit, coe_cyclotomicOneSubUnit,
    map_sub, map_one, map_pow, galois_act_zeta, charScalar_apply, hτ,
    coe_padicIntUnitOfCoprime, map_natCast, zeta_pow_zmod_val, ← pow_mul, mul_comm b a]

/-- **Galois equivariance of `souleCyclotomicElement`**: if `τ ∈ G_ℚ` has cyclotomic character
`b ∈ ℤ_pˣ`, then `souleCyclotomicElement rs i (a * b)` equals `χ(τ)^(1 - i)` times
`souleCyclotomicElement rs i a`. -/
theorem souleCyclotomicElement_galoisAct (rs : CyclotomicRootTower ℚ p) (i : ℤ)
    (a b : ℕ) (ha : Nat.Coprime a p) (hb : Nat.Coprime b p)
    (τ : AbsoluteGaloisGroup ℚ) (hτ : absCyclotomicChar ℚ p τ = padicIntUnitOfCoprime hb) :
    souleCyclotomicElement rs i (a * b) (ha.mul_left hb) =
      (((absCyclotomicChar ℚ p τ : ℤ_[p]ˣ) ^ (1 - i) : ℤ_[p]ˣ) : ℤ_[p]) •
        souleCyclotomicElement rs i a ha := by
  rw [souleCyclotomicElement_def, souleCyclotomicElement_def,
    ← galoisActUnitSystem_cyclotomicOneSubUnitSystem rs a b ha hb τ hτ,
    souleElement_galoisAct]

/-- **Multiplicative scaling relation on `souleCyclotomicElement`**: for `a, b` coprime to `p`,
`souleCyclotomicElement rs i (a * b)` scales `souleCyclotomicElement rs i a` by `b^(1 - i)`. -/
theorem souleCyclotomicElement_mul_scale (rs : CyclotomicRootTower ℚ p) (i : ℤ)
    (a b : ℕ) (ha : Nat.Coprime a p) (hb : Nat.Coprime b p) :
    souleCyclotomicElement rs i (a * b) (ha.mul_left hb) =
      ((padicIntUnitOfCoprime hb ^ (1 - i) : ℤ_[p]ˣ) : ℤ_[p]) •
        souleCyclotomicElement rs i a ha := by
  obtain ⟨τ, hτ⟩ := exists_galois_absCyclotomicChar_eq (padicIntUnitOfCoprime hb)
  simpa only [hτ] using souleCyclotomicElement_galoisAct rs i a b ha hb τ hτ

/-- **Canonical cyclotomic scaling theorem**: for every `a` coprime to `p`,
`souleCyclotomicElement rs i a ha = a^(1 - i) • souleCyclotomicElement rs i 1`. -/
theorem souleCyclotomicElement_scale (rs : CyclotomicRootTower ℚ p) (i : ℤ)
    (a : ℕ) (ha : Nat.Coprime a p) :
    souleCyclotomicElement rs i a ha =
      ((padicIntUnitOfCoprime ha ^ (1 - i) : ℤ_[p]ˣ) : ℤ_[p]) •
        souleCyclotomicElement rs i 1 (Nat.coprime_one_left p) := by
  have h := souleCyclotomicElement_mul_scale rs i 1 a (Nat.coprime_one_left p) ha
  simpa only [one_mul] using h

/-- Positive-weight integral form of cyclotomic scaling: for `1 ≤ i` and `Nat.Coprime a p`,
`(a : ℤ_[p]) ^ (i - 1) • souleCyclotomicElement rs i a ha = souleCyclotomicElement rs i 1`. -/
theorem pow_smul_souleCyclotomicElement (rs : CyclotomicRootTower ℚ p) (i : ℕ) (hi : 1 ≤ i)
    (a : ℕ) (ha : Nat.Coprime a p) :
    ((a : ℤ_[p]) ^ (i - 1)) • souleCyclotomicElement rs (i : ℤ) a ha =
      souleCyclotomicElement rs (i : ℤ) 1 (Nat.coprime_one_left p) := by
  rw [souleCyclotomicElement_scale rs (i : ℤ) a ha, smul_smul]
  have hexp : ((a : ℤ_[p]) ^ (i - 1)) *
      ((padicIntUnitOfCoprime ha ^ (1 - (i : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have hpow : ((a : ℤ_[p]) ^ (i - 1)) =
        ((padicIntUnitOfCoprime ha ^ ((i - 1 : ℕ) : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_padicIntUnitOfCoprime]
    rw [hpow, ← Units.val_mul, ← zpow_add]
    have hsum : ((i - 1 : ℕ) : ℤ) + (1 - (i : ℤ)) = 0 := by omega
    rw [hsum, zpow_zero, Units.val_one]
  rw [hexp, one_smul]

end GaloisScaling

/-! ## Section 3: Kubert Distribution Relations on Soulé Classes -/

section KubertDistribution

/-- Finite-product additivity of `souleClassLevel` over any base field `K` with `NeZero (p : K)`. -/
theorem souleClassLevel_prod {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) {ι : Type*} (s : Finset ι)
    (u : ι → (cyclotomicLayer rs n)ˣ) :
    souleClassLevel rs i n (∏ k ∈ s, u k) = ∑ k ∈ s, souleClassLevel rs i n (u k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, souleClassLevel_mul, ih]

/-- **General Kubert distribution relation on `souleClassLevel`**: if `ξ` is a primitive
`(d * q)`-th root of unity in `cyclotomicLayer rs n` (`d ≠ 0`, `q ≠ 0`) and `u k = 1 - ξ^(a + k*q)`,
`v = 1 - ξ^(d*a)` as units of `cyclotomicLayer rs n`, then
`∑ k : Fin d, souleClassLevel rs i n (u k) = souleClassLevel rs i n v`. -/
theorem sum_souleClassLevel_kubert {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n d q a : ℕ) (hd : d ≠ 0) (hq : q ≠ 0)
    {ξ : cyclotomicLayer rs n} (hξ : IsPrimitiveRoot ξ (d * q))
    (u : Fin d → (cyclotomicLayer rs n)ˣ) (v : (cyclotomicLayer rs n)ˣ)
    (hu : ∀ k : Fin d, (u k : cyclotomicLayer rs n) = 1 - ξ ^ (a + (k : ℕ) * q))
    (hv : (v : cyclotomicLayer rs n) = 1 - ξ ^ (d * a)) :
    ∑ k : Fin d, souleClassLevel rs i n (u k) = souleClassLevel rs i n v := by
  rw [← souleClassLevel_prod]
  congr 1
  apply Units.ext
  rw [hv]
  calc
    ((∏ k : Fin d, u k : (cyclotomicLayer rs n)ˣ) : cyclotomicLayer rs n)
        = ∏ k : Fin d, (u k : cyclotomicLayer rs n) :=
      map_prod (Units.coeHom (cyclotomicLayer rs n)) u Finset.univ
    _ = ∏ k : Fin d, (1 - ξ ^ (a + (k : ℕ) * q)) :=
      Finset.prod_congr rfl fun k _ ↦ hu k
    _ = 1 - ξ ^ (d * a) := prod_one_sub_pow_add_eq_one_sub_pow hξ hd hq a

/-- **Tame-conductor Kubert distribution relation on `souleClassLevel`**: if `η ∈ K` is a
primitive `(d * q)`-th root of unity with `¬ p ∣ (d * q)` (`d ≠ 0`, `q ≠ 0`), then
`ξ = η * ζ_{p^n}` is a primitive `(d * (q * p^n))`-th root of unity in `cyclotomicLayer rs n`,
and any circular units `u k = 1 - ξ^(a + k * q * p^n)` and `v = 1 - ξ^(d * a)` satisfy
`∑ k : Fin d, souleClassLevel rs i n (u k) = souleClassLevel rs i n v`. -/
theorem sum_souleClassLevel_kubert_tame {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [NeZero (p : K)] (rs : CyclotomicRootTower K p) (i : ℤ) (n d q a : ℕ)
    (hd : d ≠ 0) (hq : q ≠ 0) (hpm : ¬ p ∣ (d * q))
    {η : K} (hη : IsPrimitiveRoot η (d * q))
    (u : Fin d → (cyclotomicLayer rs n)ˣ) (v : (cyclotomicLayer rs n)ˣ)
    (hu : ∀ k : Fin d, (u k : cyclotomicLayer rs n) =
      1 - (algebraMap K (cyclotomicLayer rs n) η *
        ⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩) ^
          (a + (k : ℕ) * (q * p ^ n)))
    (hv : (v : cyclotomicLayer rs n) =
      1 - (algebraMap K (cyclotomicLayer rs n) η *
        ⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩) ^ (d * a)) :
    ∑ k : Fin d, souleClassLevel rs i n (u k) = souleClassLevel rs i n v := by
  have hp : p.Prime := Fact.out
  have hη' : IsPrimitiveRoot (algebraMap K (cyclotomicLayer rs n) η) (d * q) :=
    hη.map_of_injective (algebraMap K (cyclotomicLayer rs n)).injective
  have hζ_sep : IsPrimitiveRoot (rs.zeta n : SeparableClosure K) (p ^ n) :=
    (rs.isPrimitiveRoot n).map_of_injective (f := Units.coeHom (SeparableClosure K))
      Units.val_injective
  have hζ : IsPrimitiveRoot
      (⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩ :
        cyclotomicLayer rs n) (p ^ n) :=
    (IsPrimitiveRoot.map_iff_of_injective (cyclotomicLayer rs n).val.injective).mp hζ_sep
  have hcop : Nat.Coprime (d * q) (p ^ n) :=
    ((hp.coprime_iff_not_dvd).mpr hpm).symm.pow_right n
  have hξ : IsPrimitiveRoot
      (algebraMap K (cyclotomicLayer rs n) η *
        ⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩)
      (d * (q * p ^ n)) := by
    rw [← mul_assoc, IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [mul_pow, pow_mul, hη'.pow_eq_one, one_pow, one_mul, mul_comm (d * q), pow_mul,
        hζ.pow_eq_one, one_pow]
    · let η₀ : cyclotomicLayer rs n := algebraMap K (cyclotomicLayer rs n) η
      let ζ₀ : cyclotomicLayer rs n :=
        ⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩
      have h1 : η₀ ^ (l * p ^ n) = 1 := by
        have h := congrArg (· ^ (p ^ n)) hl
        rw [one_pow, ← pow_mul, mul_pow, pow_mul' ζ₀ l (p ^ n), hζ.pow_eq_one, one_pow,
          mul_one] at h
        exact h
      have h2 : ζ₀ ^ (l * (d * q)) = 1 := by
        have h := congrArg (· ^ (d * q)) hl
        rw [one_pow, ← pow_mul, mul_pow, pow_mul' η₀ l (d * q), hη'.pow_eq_one, one_pow,
          one_mul] at h
        exact h
      have hd1 : d * q ∣ l := hcop.dvd_of_dvd_mul_right (hη'.dvd_of_pow_eq_one _ h1)
      have hd2 : p ^ n ∣ l := hcop.symm.dvd_of_dvd_mul_right (hζ.dvd_of_pow_eq_one _ h2)
      exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  exact sum_souleClassLevel_kubert rs i n d (q * p ^ n) a hd
    (mul_ne_zero hq (pow_ne_zero n hp.ne_zero)) hξ u v hu hv

/-- Auxiliary coprimality preservation for vertical Kubert translates `a + k * p ^ n`. -/
theorem coprime_add_mul_pow_prime {p a n : ℕ} (ha : Nat.Coprime a p) (hn : 1 ≤ n) (k : ℕ) :
    Nat.Coprime (a + k * p ^ n) p := by
  have hdvd : p ∣ k * p ^ n := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k
  obtain ⟨m, hm⟩ := hdvd
  rw [hm]
  exact (Nat.coprime_add_mul_left_left a p m).mpr ha

/-- **Vertical `p^r`-Kubert distribution relation on `souleCyclotomicElement`**: at level `n + r`
(`1 ≤ n`), summing the level-`(n + r)` projections of `souleCyclotomicElement` over all `p^r`
translates `a + k * p^n` yields the level-`(n + r)` Soulé class of the lower-level circular unit
`1 - ζ_{p^n}^a` embedded into `cyclotomicLayer rs (n + r)`. -/
theorem sum_souleCyclotomicElement_level_kubert_pow {p : ℕ} [Fact p.Prime]
    (rs : CyclotomicRootTower ℚ p) (i : ℤ) (a : ℕ) (ha : Nat.Coprime a p)
    (n r : ℕ) (hn : 1 ≤ n) :
    ∑ k : Fin (p ^ r),
        (souleCyclotomicElement rs i (a + (k : ℕ) * p ^ n)
          (coprime_add_mul_pow_prime ha hn k)).level (n + r) =
      souleClassLevel rs i (n + r)
        (Units.map (IntermediateField.inclusion
          (cyclotomicLayer_mono rs (Nat.le_add_right n r))).toMonoidHom
          (cyclotomicOneSubUnit rs a ha n hn)) := by
  have hp : p.Prime := Fact.out
  have hnr : 1 ≤ n + r := Nat.le_add_right_of_le hn
  have hsum :
      ∑ k : Fin (p ^ r),
          (souleCyclotomicElement rs i (a + (k : ℕ) * p ^ n)
            (coprime_add_mul_pow_prime ha hn k)).level (n + r) =
        ∑ k : Fin (p ^ r),
          souleClassLevel rs i (n + r)
            (cyclotomicOneSubUnit rs (a + (k : ℕ) * p ^ n)
              (coprime_add_mul_pow_prime ha hn k) (n + r) hnr) :=
    Finset.sum_congr rfl fun k _ ↦ souleCyclotomicElement_level rs i _ _ (n + r) hnr
  rw [hsum]
  let ξ : cyclotomicLayer rs (n + r) :=
    ⟨(rs.zeta (n + r) : SeparableClosure ℚ), zeta_mem_cyclotomicLayer rs (n + r)⟩
  have hξ_sep : IsPrimitiveRoot (rs.zeta (n + r) : SeparableClosure ℚ) (p ^ r * p ^ n) := by
    rw [← pow_add, add_comm r n]
    exact (rs.isPrimitiveRoot (n + r)).map_of_injective (f := Units.coeHom (SeparableClosure ℚ))
      Units.val_injective
  have hξ : IsPrimitiveRoot ξ (p ^ r * p ^ n) :=
    (IsPrimitiveRoot.map_iff_of_injective (cyclotomicLayer rs (n + r)).val.injective).mp hξ_sep
  refine sum_souleClassLevel_kubert rs i (n + r) (p ^ r) (p ^ n) a
    (pow_ne_zero r hp.ne_zero) (pow_ne_zero n hp.ne_zero) hξ
    (fun k ↦ cyclotomicOneSubUnit rs (a + (k : ℕ) * p ^ n)
      (coprime_add_mul_pow_prime ha hn k) (n + r) hnr)
    (Units.map (IntermediateField.inclusion
      (cyclotomicLayer_mono rs (Nat.le_add_right n r))).toMonoidHom
      (cyclotomicOneSubUnit rs a ha n hn))
    (fun k ↦ Subtype.ext (by
      rw [coe_cyclotomicOneSubUnit]
      change _ = (cyclotomicLayer rs (n + r)).val (1 - ξ ^ (a + (k : ℕ) * p ^ n))
      rw [map_sub, map_one, map_pow]
      rfl))
    (Subtype.ext ?_)
  have hpow_r : (rs.zeta (n + r) : SeparableClosure ℚ) ^ (p ^ r) =
      (rs.zeta n : SeparableClosure ℚ) := by
    have hsub := rs.zeta_pow_sub (Nat.le_add_right n r)
    rw [Nat.add_sub_cancel_left] at hsub
    exact (Units.val_pow_eq_pow_val (rs.zeta (n + r)) (p ^ r)).symm.trans
      (congrArg Units.val hsub)
  change ((cyclotomicOneSubUnit rs a ha n hn : cyclotomicLayer rs n) : SeparableClosure ℚ) =
    (cyclotomicLayer rs (n + r)).val (1 - ξ ^ (p ^ r * a))
  rw [coe_cyclotomicOneSubUnit, map_sub, map_one, map_pow]
  change 1 - (rs.zeta n : SeparableClosure ℚ) ^ a =
    1 - (rs.zeta (n + r) : SeparableClosure ℚ) ^ (p ^ r * a)
  rw [pow_mul, hpow_r]

end KubertDistribution

/-! ## Section 4: K-Theory Étale Chern Character Image of Soulé Cyclotomic Elements -/

section ChernImage

variable {p : ℕ} [Fact p.Prime]

private theorem unitsMap_spLocToField_circularSpUnit (rs : CyclotomicRootTower ℚ p)
    {n a : ℕ} (hn : 1 ≤ n) (ha : Nat.Coprime a p) :
    Units.map (spLocToField (cyclotomicLayer rs n) p).toMonoidHom
        (circularSpUnit (Fact.out : p.Prime) hn (isPrimitiveRoot_zetaRingOfIntegers rs n) ha) =
      cyclotomicOneSubUnit rs a ha n hn := by
  apply Units.ext
  apply Subtype.ext
  change ((spLocToField (cyclotomicLayer rs n) p
    (circularSpUnit (Fact.out : p.Prime) hn (isPrimitiveRoot_zetaRingOfIntegers rs n) ha :
      Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))) :
        cyclotomicLayer rs n) : SeparableClosure ℚ) = _
  rw [coe_circularSpUnit, spLocToField_algebraMap, coe_cyclotomicOneSubUnit]
  simp only [map_sub, map_one, map_pow]
  change 1 - (((zetaRingOfIntegers rs n : cyclotomicLayer rs n) : SeparableClosure ℚ)) ^ a = _
  rw [coe_zetaRingOfIntegers]

/-- **Étale Chern character realization of Soulé cyclotomic elements**: for every prime `p`,
every weight `i ≥ 1`, every `a` coprime to `p`, every level `n ≥ 1`, and every compatible
`p`-power root system `rs` over `ℚ`, the level-`n` projection
`(souleCyclotomicElement rs (i : ℤ) a ha).level n` lies in the image of `souleChernTransfer`,
realized by a `K₁` class of `𝓞_{F_n}[1/p]` and a mod-`p^n` Bott element `β_K2` whose étale
Chern class `c_{1,0}(β_K2)` equals `tateTwistGen rs 1 n`. -/
theorem souleCyclotomicElement_level_mem_chern_image (rs : CyclotomicRootTower ℚ p)
    (i : ℕ) (hi : 1 ≤ i) (a : ℕ) (ha : Nat.Coprime a p) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ε_K1 : TauCeti.AlgebraicK1 (Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))))
      (β_K2 : K2Mod (Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))) (p ^ n)),
      Multiplicative.toAdd
          (k2ModEtaleChern10 rs n (spLocToField (cyclotomicLayer rs n) p) β_K2) =
        tateTwistGen rs 1 n ∧
      souleChernTransfer rs i hi n (spLocToField (cyclotomicLayer rs n) p) ε_K1 β_K2 =
        (souleCyclotomicElement rs (i : ℤ) a ha).level n := by
  let u := circularSpUnit (Fact.out : p.Prime) hn (isPrimitiveRoot_zetaRingOfIntegers rs n) ha
  let β := bottElement (Localization.Away ((p : ℕ) : 𝓞 (cyclotomicLayer rs n))) (p ^ n)
    (zetaSpLocUnit rs n) (zetaSpLocUnit_pow_eq_one rs n)
  refine ⟨TauCeti.AlgebraicK1.ofUnits _ u, β, ?_, ?_⟩
  · exact k2ModEtaleChern10_bottElement rs n (spLocToField (cyclotomicLayer rs n) p)
      (zetaSpLocUnit rs n) (zetaSpLocUnit_pow_eq_one rs n) (spLocToField_zetaSpLocUnit rs n)
  · rw [souleChernTransfer_ofUnits_bottElement rs i hi n
        (spLocToField (cyclotomicLayer rs n) p) u (zetaSpLocUnit rs n)
        (zetaSpLocUnit_pow_eq_one rs n) (spLocToField_zetaSpLocUnit rs n),
      unitsMap_spLocToField_circularSpUnit rs hn ha,
      souleCyclotomicElement_level rs (i : ℤ) a ha n hn]

end ChernImage

/-! ## Section 5: Concrete Instantiated Non-Vacuity and Sanity Witnesses -/

section ConcreteWitnesses

/-- **Concrete instantiated witness (`F = ℚ`, `p = 5`, `i = 3`)**:
`CyclotomicRootTower ℚ 5` is nonempty, `bernoulliDivModP 5 2 = 3 ≠ 0`, and for EVERY compatible
root system `rs : CyclotomicRootTower ℚ 5`, the canonical Soulé cyclotomic element
`s := souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 5)` satisfies:
1. exact norm compatibility of `1 - ζ_{5^n}` at all levels `n ≥ 1`,
2. nonvanishing at level `1` (`s.level 1 ≠ 0`),
3. mod-`5` Bernoulli evaluation `bernoulliDivModP 5 2 = 3 ≠ 0`,
4. strict infinite `ℤ_[5]`-order (`∀ c : ℤ_[5], c ≠ 0 → c • s ≠ 0`), and
5. K-theory étale Chern realization at every level `n ≥ 1` with `c_{1,0}(β_n) = ζ_{5^n}`. -/
theorem witness_soule_rat_p5_i3 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nonempty (CyclotomicRootTower ℚ 5) ∧
    ∀ rs : CyclotomicRootTower ℚ 5,
      let s := souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 5)
      (∀ n (hn : 1 ≤ n),
        cyclotomicLayerNormUnits rs n
            (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left 5) (n + 1) (Nat.le_succ_of_le hn)) =
          cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left 5) n hn) ∧
      s.level 1 ≠ 0 ∧
      (bernoulliDivModP 5 2 = 3 ∧ bernoulliDivModP 5 2 ≠ 0) ∧
      (∀ c : ℤ_[5], c ≠ 0 → c • s ≠ 0) ∧
      (∀ n, 1 ≤ n →
        ∃ (ε_K1 : TauCeti.AlgebraicK1
            (Localization.Away ((5 : ℕ) : 𝓞 (cyclotomicLayer rs n))))
          (β_K2 : K2Mod (Localization.Away ((5 : ℕ) : 𝓞 (cyclotomicLayer rs n))) (5 ^ n)),
          Multiplicative.toAdd
              (k2ModEtaleChern10 rs n (spLocToField (cyclotomicLayer rs n) 5) β_K2) =
            tateTwistGen rs 1 n ∧
          souleChernTransfer rs 3 (by decide) n (spLocToField (cyclotomicLayer rs n) 5) ε_K1 β_K2 =
            s.level n) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hB_eq : bernoulliDivModP 5 2 = 3 := witness_bernoulliDivModP_p5_k2.1
  have hB_ne : bernoulliDivModP 5 2 ≠ 0 := by
    rw [hB_eq]
    intro h0
    have hv := congrArg ZMod.val h0
    have h3 : (3 : ZMod 5).val = 3 := rfl
    have h0v : (0 : ZMod 5).val = 0 := rfl
    rw [h3, h0v] at hv
    omega
  refine ⟨CyclotomicRootTower.exists ℚ 5, fun rs ↦ ?_⟩
  refine ⟨fun n hn ↦ cyclotomicOneSubUnit_norm_compat rs 1 (Nat.coprime_one_left 5) n hn,
    ?_, ⟨hB_eq, hB_ne⟩, ?_, fun n hn ↦
      souleCyclotomicElement_level_mem_chern_image rs 3 (by decide) 1 (Nat.coprime_one_left 5)
        n hn⟩
  · rw [souleCyclotomicElement_level rs 3 1 (Nat.coprime_one_left 5) 1 le_rfl]
    exact souleClassLevel_one_sub_ne_zero_of_bernoulli (by decide) rs 3 (k := 2) (by decide)
      (by decide) ⟨1, by norm_num⟩ hB_ne
  · exact (souleElement_cyclotomicOneSub_infinite_order_of_bernoulli (by decide) rs
      ⟨1, by norm_num⟩ (k := 2) (by decide) (by decide) ⟨1, by norm_num⟩ hB_ne).2

/-- **Concrete instantiated witness (`F = ℚ`, `p = 7`, `i = 3`)**:
`CyclotomicRootTower ℚ 7` is nonempty, `bernoulliDivModP 7 4 = 6 ≠ 0`, and for EVERY compatible
root system `rs : CyclotomicRootTower ℚ 7`, the canonical Soulé cyclotomic element
`s := souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 7)` satisfies exact norm compatibility,
nonvanishing at level `1`, mod-`7` Bernoulli evaluation `bernoulliDivModP 7 4 = 6 ≠ 0`, strict
infinite `ℤ_[7]`-order, and K-theory étale Chern character realization at every level `n ≥ 1`. -/
theorem witness_soule_rat_p7_i3 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nonempty (CyclotomicRootTower ℚ 7) ∧
    ∀ rs : CyclotomicRootTower ℚ 7,
      let s := souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 7)
      (∀ n (hn : 1 ≤ n),
        cyclotomicLayerNormUnits rs n
            (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left 7) (n + 1) (Nat.le_succ_of_le hn)) =
          cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left 7) n hn) ∧
      s.level 1 ≠ 0 ∧
      (bernoulliDivModP 7 4 = 6 ∧ bernoulliDivModP 7 4 ≠ 0) ∧
      (∀ c : ℤ_[7], c ≠ 0 → c • s ≠ 0) ∧
      (∀ n, 1 ≤ n →
        ∃ (ε_K1 : TauCeti.AlgebraicK1
            (Localization.Away ((7 : ℕ) : 𝓞 (cyclotomicLayer rs n))))
          (β_K2 : K2Mod (Localization.Away ((7 : ℕ) : 𝓞 (cyclotomicLayer rs n))) (7 ^ n)),
          Multiplicative.toAdd
              (k2ModEtaleChern10 rs n (spLocToField (cyclotomicLayer rs n) 7) β_K2) =
            tateTwistGen rs 1 n ∧
          souleChernTransfer rs 3 (by decide) n (spLocToField (cyclotomicLayer rs n) 7) ε_K1 β_K2 =
            s.level n) := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hB_eq : bernoulliDivModP 7 4 = 6 := witness_bernoulliDivModP_p7_k4.1
  have hB_ne : bernoulliDivModP 7 4 ≠ 0 := by
    rw [hB_eq]
    intro h0
    have hv := congrArg ZMod.val h0
    have h6 : (6 : ZMod 7).val = 6 := rfl
    have h0v : (0 : ZMod 7).val = 0 := rfl
    rw [h6, h0v] at hv
    omega
  refine ⟨CyclotomicRootTower.exists ℚ 7, fun rs ↦ ?_⟩
  refine ⟨fun n hn ↦ cyclotomicOneSubUnit_norm_compat rs 1 (Nat.coprime_one_left 7) n hn,
    ?_, ⟨hB_eq, hB_ne⟩, ?_, fun n hn ↦
      souleCyclotomicElement_level_mem_chern_image rs 3 (by decide) 1 (Nat.coprime_one_left 7)
        n hn⟩
  · rw [souleCyclotomicElement_level rs 3 1 (Nat.coprime_one_left 7) 1 le_rfl]
    exact souleClassLevel_one_sub_ne_zero_of_bernoulli (by decide) rs 3 (k := 4) (by decide)
      (by decide) ⟨1, by norm_num⟩ hB_ne
  · exact (souleElement_cyclotomicOneSub_infinite_order_of_bernoulli (by decide) rs
      ⟨1, by norm_num⟩ (k := 4) (by decide) (by decide) ⟨1, by norm_num⟩ hB_ne).2

/-- **Concrete even-weight vanishing witness (`F = ℚ`, `p = 5`, `i = 2`)**:
`CyclotomicRootTower ℚ 5` is nonempty, and for every `rs : CyclotomicRootTower ℚ 5` the
symmetrized real cyclotomic Soulé element `souleRealCyclotomicElement rs 2 1` vanishes. -/
theorem witness_soule_even_vanishing_p5_i2 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nonempty (CyclotomicRootTower ℚ 5) ∧
    ∀ rs : CyclotomicRootTower ℚ 5,
      souleRealCyclotomicElement rs 2 1 (Nat.coprime_one_left 5) = 0 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨CyclotomicRootTower.exists ℚ 5, fun rs ↦
    souleRealCyclotomicElement_eq_zero_of_even (by decide) rs ⟨1, by norm_num⟩ 1
      (Nat.coprime_one_left 5)⟩

/-- **Concrete instantiated witness at the prime `p = 2` (`F = ℚ`, `p = 2`, `i = 3`)**:
`CyclotomicRootTower ℚ 2` is nonempty, and for EVERY compatible root system
`rs : CyclotomicRootTower ℚ 2`, the canonical Soulé cyclotomic element
`s := souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 2)` satisfies exact norm compatibility
across all levels `n ≥ 1`, level-`1` nonvanishing (`s.level 1 ≠ 0` and hence `s ≠ 0`, via Case A
`(2 - 1) ∣ (3 - 1)`), and K-theory étale Chern character realization at every level `n ≥ 1`. -/
theorem witness_soule_p2_i3 :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    Nonempty (CyclotomicRootTower ℚ 2) ∧
    ∀ rs : CyclotomicRootTower ℚ 2,
      let s := souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 2)
      (∀ n (hn : 1 ≤ n),
        cyclotomicLayerNormUnits rs n
            (cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left 2) (n + 1) (Nat.le_succ_of_le hn)) =
          cyclotomicOneSubUnit rs 1 (Nat.coprime_one_left 2) n hn) ∧
      s.level 1 ≠ 0 ∧
      s ≠ 0 ∧
      (∀ n, 1 ≤ n →
        ∃ (ε_K1 : TauCeti.AlgebraicK1
            (Localization.Away ((2 : ℕ) : 𝓞 (cyclotomicLayer rs n))))
          (β_K2 : K2Mod (Localization.Away ((2 : ℕ) : 𝓞 (cyclotomicLayer rs n))) (2 ^ n)),
          Multiplicative.toAdd
              (k2ModEtaleChern10 rs n (spLocToField (cyclotomicLayer rs n) 2) β_K2) =
            tateTwistGen rs 1 n ∧
          souleChernTransfer rs 3 (by decide) n (spLocToField (cyclotomicLayer rs n) 2) ε_K1 β_K2 =
            s.level n) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨CyclotomicRootTower.exists ℚ 2, fun rs ↦ ?_⟩
  have h1 : (souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 2)).level 1 ≠ 0 := by
    rw [souleCyclotomicElement_level rs 3 1 (Nat.coprime_one_left 2) 1 le_rfl]
    exact souleClassLevel_one_sub_ne_zero_of_dvd rs 3 ⟨2, by norm_num⟩
  have hs_ne : souleCyclotomicElement rs 3 1 (Nat.coprime_one_left 2) ≠ 0 := by
    intro h0
    apply h1
    simpa only [ContinuousH1ZpTwist.level_zero] using congrArg (fun x ↦ x.level 1) h0
  exact ⟨fun n hn ↦ cyclotomicOneSubUnit_norm_compat rs 1 (Nat.coprime_one_left 2) n hn,
    h1, hs_ne, fun n hn ↦
      souleCyclotomicElement_level_mem_chern_image rs 3 (by decide) 1 (Nat.coprime_one_left 2)
        n hn⟩

end ConcreteWitnesses

end NumberField.CyclotomicSoule
