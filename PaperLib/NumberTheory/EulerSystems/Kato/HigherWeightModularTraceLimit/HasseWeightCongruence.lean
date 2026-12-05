/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.EisensteinCongruence
public import PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.AdicTwistCarriers
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
public import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
public import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hasse-Invariant Power-Series Lifting and $p$-Adic Weight-Congruence Tower for Classical Newforms

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems), this
module establishes the unconditional Hasse-invariant $p$-adic weight-congruence tower for
classical $\mathrm{GL}_2$ cuspidal newforms of arbitrary weight $k \ge 2$ at every prime $p$:

1. **General $p$-Adic Binomial / Frobenius Lifting in Formal Power Series**
   (`pow_add_one_dvd_pow_sub_one`, `pow_add_dvd_pow_pow_sub_one`,
   `powerSeries_pow_pow_sub_one_coeff_dvd`, `powerSeries_mul_pow_pow_sub_coeff_dvd`):
   In any commutative ring $R$, if $p^r \mid (x - 1)$ with $r \ge 1$, then
   $p^{r + n} \mid (x^{p^n} - 1)$ for all $n \in \mathbb{N}$. Applied to formal power series
   $A \in R\llbracket q \rrbracket$ with $A \equiv 1 \pmod{p^r}$, this gives
   $A^{p^n} \equiv 1 \pmod{p^{r + n}}$ and $F \cdot A^{p^n} \equiv F \pmod{p^{r + n}}$ for every
   $F \in R\llbracket q \rrbracket$.
2. **Unconditional Holomorphic Hasse Lift $H_p \in M_{w_p}(\mathrm{SL}_2(\mathbb{Z}))$ for Every
   Prime $p$** (`hasseWeight`, `hasseLift`, `hasseLiftPow`, `pLocalRat`, `hasseSeriesLocal`,
   `hasseLiftPow_qExpansion_eq_map`, `hasseLiftPow_padicInt_dvd`, `hasseLiftPow_padic_norm_le`):
   Using $E_{p - 1}$ for $p \ge 5$ and $E_4$ for $p \in \{2, 3\}$ (via `EisensteinCongruence`),
   constructs the level-one holomorphic Hasse lift $H_p \in M_{w_p}(\mathrm{SL}_2(\mathbb{Z}))$
   with $p$-integral rational $q$-expansion satisfying $H_p \equiv 1 \pmod{p}$ and
   $H_p^{p^n} \equiv 1 \pmod{p^{n + 1}}$ (and $E_4^{2^n} \equiv 1 \pmod{2^{n + 4}}$ at $p = 2$).
3. **Hasse Weight-Congruence Tower for Classical Newforms ($k \ge 2$)**
   (`hasseRaisedCuspForm`, `hasseRaisedCuspForm_mem_cuspFormCharSpace`,
   `hasseRaisedCuspForm_qExpansion_congruence_mod_pow`,
   `hasseRaisedCuspForm_heckeT_congruence_mod_pow`,
   `hasseRaisedCuspForm_goodPrime_Up_congruence_mod_pow`):
   For every cuspidal newform $f \in S_k(\Gamma_1(N), \chi_f)$ ($k \ge 2$), prime $p$, and
   height-one prime $\mathfrak{p} \mid p$ of $\mathcal{O}_{K_f}$, the Hasse-raised cusp forms
   $f_n := f \cdot H_p^{p^n} \in S_{k + w_p p^n}(\Gamma_1(N), \chi_f)$ have exact coefficients in
   $K_f \cap \mathcal{O}_{K_f, \mathfrak{p}}$ satisfying:
   * $a_m(f_n) \equiv a_m(f) \pmod{p^{n + 1}}$ in $\mathcal{O}_{K_f, \mathfrak{p}}$ for all $m$;
   * $T_\ell(f_n) \equiv a_\ell(f) f_n \pmod{p^{n + 1}}$ on all $q$-expansion coefficients at every
     good prime $\ell \nmid N$ with $\ell \ne p$ (via Euler's theorem
     $\ell^{w_p p^n} \equiv 1 \pmod{p^{n + 1}}$);
   * $T_p(f_n) \equiv U_p(f) \pmod{p^{n + 1}}$ whenever $p \nmid N$.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup Finset HeckeRing.GL2 IsDedekindDomain Matrix.SpecialLinearGroup
open ModularForm NumberField TauCeti UpperHalfPlane
open scoped MatrixGroups ModularForm NumberField

namespace PaperLib.NumberTheory.EulerSystems.Kato.HigherWeightModularTraceLimit

/-! ### 1. General $p$-Adic Binomial / Frobenius Lifting in Rings and Power Series -/

section BinomialLifting

/-- **Single-step $p$-adic binomial lift**: in any commutative ring $R$, if $p^r \mid (x - 1)$
with $r \ge 1$, then $p^{r + 1} \mid (x^p - 1)$. Works uniformly for all $p \in \mathbb{N}$
(including $p = 2$). -/
theorem pow_add_one_dvd_pow_sub_one {R : Type*} [CommRing R] {p r : ℕ} (hr : 1 ≤ r)
    {x : R} (hx : (p : R) ^ r ∣ x - 1) :
    (p : R) ^ (r + 1) ∣ x ^ p - 1 := by
  obtain ⟨y, hy⟩ := hx
  have hx_eq : x = (p : R) ^ r * y + 1 := eq_add_of_sub_eq hy
  rw [hx_eq, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases j with _ | j
  · refine ⟨y, ?_⟩
    simp [Nat.choose_one_right, pow_succ]
    ring
  · have hle : r + 1 ≤ r * (j + 1 + 1) := by nlinarith
    have hdvd_pow : (p : R) ^ (r + 1) ∣ (p : R) ^ (r * (j + 1 + 1)) :=
      pow_dvd_pow (p : R) hle
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_pow _) _

/-- **Iterated $p$-adic binomial lift**: in any commutative ring $R$, if $p^r \mid (x - 1)$ with
$r \ge 1$, then $p^{r + n} \mid (x^{p^n} - 1)$ for every $n \in \mathbb{N}$. -/
theorem pow_add_dvd_pow_pow_sub_one {R : Type*} [CommRing R] {p r : ℕ} (hr : 1 ≤ r)
    {x : R} (hx : (p : R) ^ r ∣ x - 1) (n : ℕ) :
    (p : R) ^ (r + n) ∣ x ^ (p ^ n) - 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact pow_add_one_dvd_pow_sub_one (by omega) ih

/-- In `PowerSeries R`, constant divisibility `(PowerSeries.C c) ∣ F` is equivalent to
coefficientwise divisibility `∀ m, c ∣ F.coeff m`. -/
theorem powerSeries_C_dvd_iff {R : Type*} [CommRing R] {c : R} {F : PowerSeries R} :
    PowerSeries.C c ∣ F ↔ ∀ m : ℕ, c ∣ F.coeff m := by
  constructor
  · rintro ⟨G, rfl⟩ m
    rw [PowerSeries.coeff_C_mul]
    exact dvd_mul_right c _
  · intro h
    choose g hg using h
    refine ⟨PowerSeries.mk g, PowerSeries.ext fun m ↦ ?_⟩
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hg m

/-- **Power-series $p$-adic Frobenius lifting**: if $A \in R\llbracket q \rrbracket$ has constant
term $1$ and $p^r \mid A.\mathrm{coeff}\ m$ for all $m \ge 1$ ($r \ge 1$), then for every
$n \in \mathbb{N}$, $(A^{p^n}).\mathrm{coeff}\ 0 = 1$ and
$p^{r + n} \mid (A^{p^n}).\mathrm{coeff}\ m$ for all $m \ge 1$. -/
theorem powerSeries_pow_pow_sub_one_coeff_dvd {R : Type*} [CommRing R] {p r : ℕ} (hr : 1 ≤ r)
    {A : PowerSeries R} (h0 : A.coeff 0 = 1) (hm : ∀ m : ℕ, 1 ≤ m → (p : R) ^ r ∣ A.coeff m)
    (n : ℕ) :
    (A ^ (p ^ n)).coeff 0 = 1 ∧
      ∀ m : ℕ, 1 ≤ m → (p : R) ^ (r + n) ∣ (A ^ (p ^ n)).coeff m := by
  have hA_sub : ((p : PowerSeries R) ^ r) ∣ A - 1 := by
    have hC : ((p : PowerSeries R) ^ r) = PowerSeries.C ((p : R) ^ r) := by
      simp [map_pow, map_natCast]
    rw [hC, powerSeries_C_dvd_iff]
    intro m
    rcases m with _ | m
    · rw [map_sub, PowerSeries.coeff_one, h0]
      simp
    · rw [map_sub, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), sub_zero]
      exact hm (m + 1) (Nat.succ_pos m)
  have hpow := pow_add_dvd_pow_pow_sub_one hr hA_sub n
  have hC' : ((p : PowerSeries R) ^ (r + n)) = PowerSeries.C ((p : R) ^ (r + n)) := by
    simp [map_pow, map_natCast]
  rw [hC', powerSeries_C_dvd_iff] at hpow
  refine ⟨?_, fun m hm1 ↦ ?_⟩
  · have hcc : (A ^ (p ^ n)).coeff 0 = (A.coeff 0) ^ (p ^ n) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    rw [hcc, h0, one_pow]
  · have h1 := hpow m
    rw [map_sub, PowerSeries.coeff_one] at h1
    split_ifs at h1 with h
    · omega
    · rwa [sub_zero] at h1

/-- **Multiplicative $p$-adic congruence for power series**: under the hypotheses of
`powerSeries_pow_pow_sub_one_coeff_dvd`, multiplying any $F \in R\llbracket q \rrbracket$ by
$A^{p^n}$ preserves every $q$-expansion coefficient modulo $p^{r + n}$. -/
theorem powerSeries_mul_pow_pow_sub_coeff_dvd {R : Type*} [CommRing R] {p r : ℕ} (hr : 1 ≤ r)
    {A : PowerSeries R} (h0 : A.coeff 0 = 1) (hm : ∀ m : ℕ, 1 ≤ m → (p : R) ^ r ∣ A.coeff m)
    (F : PowerSeries R) (n m : ℕ) :
    (p : R) ^ (r + n) ∣ (F * A ^ (p ^ n)).coeff m - F.coeff m := by
  have hpow := powerSeries_pow_pow_sub_one_coeff_dvd hr h0 hm n
  have hC : PowerSeries.C ((p : R) ^ (r + n)) ∣ A ^ (p ^ n) - 1 := by
    rw [powerSeries_C_dvd_iff]
    intro j
    rcases j with _ | j
    · rw [map_sub, PowerSeries.coeff_one, hpow.1]
      simp
    · rw [map_sub, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)), sub_zero]
      exact hpow.2 (j + 1) (Nat.succ_pos j)
  have hmul : PowerSeries.C ((p : R) ^ (r + n)) ∣ F * A ^ (p ^ n) - F := by
    rw [show F * A ^ (p ^ n) - F = F * (A ^ (p ^ n) - 1) by ring]
    exact dvd_mul_of_dvd_right hC F
  simpa [map_sub] using powerSeries_C_dvd_iff.mp hmul m

end BinomialLifting

/-! ### 2. $p$-Local Rationals and Unconditional Holomorphic Hasse Lift $H_p$ -/

section HasseLift

/-- The subring $\mathbb{Z}_{(p)} \subset \mathbb{Q}$ of rational numbers whose reduced
denominator is not divisible by a prime $p$. -/
def pLocalRat (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb h := by
    rcases hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b)) with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' h := hp.not_dvd_one (by simpa using h)
  add_mem' {a b} ha hb h := by
    rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b)) with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' h := hp.not_dvd_one (by simpa using h)
  neg_mem' {a} ha h := ha (by simpa using h)

/-- Canonical inclusion $\mathbb{Z}_{(p)} \hookrightarrow \mathbb{C}$. -/
def pLocalRatToComplex (p : ℕ) (hp : p.Prime) : pLocalRat p hp →+* ℂ :=
  (Rat.castHom ℂ).comp (pLocalRat p hp).subtype

@[simp]
theorem pLocalRatToComplex_apply (p : ℕ) (hp : p.Prime) (x : pLocalRat p hp) :
    pLocalRatToComplex p hp x = (x.1 : ℂ) := rfl

/-- Every element of `pLocalRat p hp` has $p$-adic norm at most $1$ in $\mathbb{Q}_p$. -/
theorem norm_pLocalRat_padic_le_one (p : ℕ) [Fact p.Prime] (x : pLocalRat p Fact.out) :
    ‖(x.1 : ℚ_[p])‖ ≤ 1 := by
  have hden : ‖(x.1.den : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_natCast, PadicInt.norm_coe]
    exact PadicInt.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr x.2)
  have hnum : ‖(x.1.num : ℚ_[p])‖ ≤ 1 := by
    rw [← PadicInt.norm_intCast_eq_padic_norm]
    exact PadicInt.norm_le_one _
  have hq : (x.1 : ℚ_[p]) = (x.1.num : ℚ_[p]) / (x.1.den : ℚ_[p]) := by
    conv_lhs => rw [← Rat.num_div_den x.1]
    push_cast; rfl
  rw [hq, norm_div, hden, div_one]
  exact hnum

/-- Canonical ring homomorphism $\mathbb{Z}_{(p)} \to \mathbb{Z}_p$. -/
def pLocalRatToPadicInt (p : ℕ) [Fact p.Prime] : pLocalRat p Fact.out →+* ℤ_[p] where
  toFun x := Padic.lift (x.1 : ℚ_[p]) (norm_pLocalRat_padic_le_one p x)
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp]
theorem coe_pLocalRatToPadicInt (p : ℕ) [Fact p.Prime] (x : pLocalRat p Fact.out) :
    ((pLocalRatToPadicInt p x : ℤ_[p]) : ℚ_[p]) = (x.1 : ℚ_[p]) := rfl

/-- Canonical ring homomorphism $\mathbb{Z}_{(p)} \to \mathcal{O}_{K, \mathfrak{p}}$ for any
height-one prime $\mathfrak{p} \mid p$ of a number field $K$. -/
def pLocalRatToAdicInt (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    pLocalRat p Fact.out →+* 𝔭.adicCompletionIntegers K :=
  (PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭).comp (pLocalRatToPadicInt p)

/-- Divisibility criterion in `pLocalRat p hp`: if $p^e \mid q.\mathrm{num}$ in $\mathbb{Z}$, then
$(p : \mathbb{Z}_{(p)})^e \mid q$ in $\mathbb{Z}_{(p)}$. -/
theorem pow_dvd_pLocalRat_of_dvd_num {p e : ℕ} (hp : p.Prime) (x : pLocalRat p hp)
    (hnum : ((p ^ e : ℕ) : ℤ) ∣ x.1.num) :
    (p : pLocalRat p hp) ^ e ∣ x := by
  obtain ⟨t, ht⟩ := hnum
  let y : ℚ := (t : ℚ) / (x.1.den : ℚ)
  have hy_den : y.den ∣ x.1.den := by
    have hmul : (x.1.den : ℚ) * (y.num : ℚ) = (t : ℚ) * (y.den : ℚ) := by
      have h1 : (x.1.den : ℚ) * y = (t : ℚ) := by
        dsimp only [y]
        have hd : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
        field_simp [hd]
      calc (x.1.den : ℚ) * (y.num : ℚ)
          = (x.1.den : ℚ) * y * (y.den : ℚ) := by rw [mul_assoc, Rat.mul_den_eq_num]
        _ = (t : ℚ) * (y.den : ℚ) := by rw [h1]
    have hZ : (y.den : ℤ) ∣ (x.1.den : ℤ) * y.num :=
      ⟨t, by exact_mod_cast hmul.trans (mul_comm _ _)⟩
    have hN : y.den ∣ x.1.den * y.num.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hZ
    exact y.reduced.symm.dvd_of_dvd_mul_right hN
  have hy_mem : y ∈ pLocalRat p hp := fun hd ↦ x.2 (hd.trans hy_den)
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ?_⟩
  change x.1 = (p : ℚ) ^ e * y
  dsimp only [y]
  have hd : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
  conv_lhs => rw [← Rat.num_div_den x.1]
  rw [ht]
  push_cast
  field_simp [hd]

/-- Weight of the canonical level-one holomorphic Hasse lift: $p - 1$ for primes $p \ge 5$, and
$4$ for $p \in \{2, 3\}$ (using $E_4 \equiv 1 \pmod{240}$). -/
def hasseWeight (p : ℕ) : ℕ :=
  if 5 ≤ p then p - 1 else 4

theorem hasseWeight_def (p : ℕ) : hasseWeight p = if 5 ≤ p then p - 1 else 4 := rfl

@[simp] theorem hasseWeight_two : hasseWeight 2 = 4 := rfl

@[simp] theorem hasseWeight_three : hasseWeight 3 = 4 := rfl

@[simp] theorem hasseWeight_five : hasseWeight 5 = 4 := rfl

@[simp] theorem hasseWeight_seven : hasseWeight 7 = 6 := rfl

theorem hasseWeight_ge_four {p : ℕ} : 4 ≤ hasseWeight p := by
  unfold hasseWeight
  split_ifs <;> omega

theorem hasseWeight_pos {p : ℕ} : 0 < hasseWeight p := by
  have := hasseWeight_ge_four (p := p); omega

theorem hasseWeight_even {p : ℕ} (hp : p.Prime) : Even (hasseWeight p) := by
  unfold hasseWeight
  split_ifs with h5
  · exact Nat.Odd.sub_odd (hp.odd_of_ne_two (by omega)) odd_one
  · exact ⟨2, rfl⟩

theorem sub_one_dvd_hasseWeight {p : ℕ} (hp : p.Prime) : p - 1 ∣ hasseWeight p := by
  unfold hasseWeight
  split_ifs with h5
  · exact dvd_rfl
  · have hcases : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
      omega
    rcases hcases with rfl | rfl <;> decide

/-- The canonical level-one holomorphic Hasse lift $H_p \in M_{w_p}(\mathrm{SL}_2(\mathbb{Z}))$:
$E_{p - 1}$ for $p \ge 5$ and $E_4$ for $p \in \{2, 3\}$. -/
def hasseLift (p : ℕ) : ModularForm 𝒮ℒ (hasseWeight p : ℤ) :=
  ModularForm.E (by have := hasseWeight_ge_four (p := p); omega)

/-- The $p^n$-th power $H_p^{p^n} \in M_{w_p p^n}(\mathrm{SL}_2(\mathbb{Z}))$ of the holomorphic
Hasse lift. -/
def hasseLiftPow (p n : ℕ) : ModularForm 𝒮ℒ ((hasseWeight p * p ^ n : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring) ((hasseLift p).pow (p ^ n))

/-- The $q$-expansion of $H_p$ as a formal power series over $\mathbb{Z}_{(p)}$. -/
def hasseSeriesLocal (p : ℕ) (hp : p.Prime) : PowerSeries (pLocalRat p hp) :=
  PowerSeries.mk fun m ↦
    ⟨ModularForm.eisensteinCoeffRat (hasseWeight p) m,
      ModularForm.not_dvd_eisensteinCoeffRat_den_of_sub_one_dvd hp hasseWeight_pos
        (hasseWeight_even hp) (sub_one_dvd_hasseWeight hp) m⟩

@[simp]
theorem hasseSeriesLocal_coeff_zero (p : ℕ) (hp : p.Prime) :
    (hasseSeriesLocal p hp).coeff 0 = 1 := by
  rw [hasseSeriesLocal, PowerSeries.coeff_mk]
  exact Subtype.ext (ModularForm.eisensteinCoeffRat_zero (hasseWeight p))

theorem hasseSeriesLocal_coeff_dvd (p : ℕ) (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    (p : pLocalRat p hp) ∣ (hasseSeriesLocal p hp).coeff m := by
  have hnum : ((p ^ 1 : ℕ) : ℤ) ∣ ((hasseSeriesLocal p hp).coeff m).1.num := by
    rw [pow_one, hasseSeriesLocal, PowerSeries.coeff_mk]
    exact ModularForm.dvd_eisensteinCoeffRat_num_of_sub_one_dvd hp hasseWeight_pos
      (hasseWeight_even hp) (sub_one_dvd_hasseWeight hp) hm
  simpa using pow_dvd_pLocalRat_of_dvd_num (e := 1) hp ((hasseSeriesLocal p hp).coeff m) hnum

/-- At $p = 2$, the Hasse lift $H_2 = E_4$ satisfies the stronger congruence
$H_2 \equiv 1 \pmod{2^4}$ ($16 \mid 240$). -/
theorem hasseSeriesLocal_two_coeff_dvd {m : ℕ} (hm : 1 ≤ m) :
    (2 : pLocalRat 2 Nat.prime_two) ^ 4 ∣ (hasseSeriesLocal 2 Nat.prime_two).coeff m := by
  refine pow_dvd_pLocalRat_of_dvd_num (e := 4) Nat.prime_two _ ?_
  rw [hasseSeriesLocal, PowerSeries.coeff_mk]
  exact (show ((2 ^ 4 : ℕ) : ℤ) ∣ 240 by decide).trans
    (ModularForm.dvd_eisensteinCoeffRat_four_num hm)

/-- **Exact $q$-expansion identification for $H_p^{p^n}$**: the complex $q$-expansion of
`hasseLiftPow p n` equals the image of `(hasseSeriesLocal p hp) ^ (p ^ n)` under
$\mathbb{Z}_{(p)} \hookrightarrow \mathbb{C}$. -/
theorem hasseLiftPow_qExpansion_eq_map (p : ℕ) (hp : p.Prime) (n : ℕ) :
    qExpansion 1 (hasseLiftPow p n) =
      (hasseSeriesLocal p hp ^ (p ^ n)).map (pLocalRatToComplex p hp) := by
  have hbase : qExpansion 1 (hasseLift p) =
      (hasseSeriesLocal p hp).map (pLocalRatToComplex p hp) := by
    ext m
    rw [PowerSeries.coeff_map, hasseLift,
      ModularForm.qExpansion_E_coeff_eq_ratCast _ (hasseWeight_even hp) m,
      hasseSeriesLocal, PowerSeries.coeff_mk, pLocalRatToComplex_apply]
  rw [hasseLiftPow, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, hbase, map_pow]

/-- **Unconditional Hasse power-series congruence $H_p^{p^n} \equiv 1 \pmod{p^{n + 1}}$ in
$\mathbb{Z}_{(p)}\llbracket q \rrbracket$** (for every prime $p$ and every $n \in \mathbb{N}$). -/
theorem hasseSeriesLocal_pow_congruence (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (hasseSeriesLocal p hp ^ (p ^ n)).coeff 0 = 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        (p : pLocalRat p hp) ^ (n + 1) ∣ (hasseSeriesLocal p hp ^ (p ^ n)).coeff m := by
  have h := powerSeries_pow_pow_sub_one_coeff_dvd (p := p) (r := 1) le_rfl
    (hasseSeriesLocal_coeff_zero p hp)
    (fun m hm ↦ by simpa using hasseSeriesLocal_coeff_dvd p hp hm) n
  simpa [add_comm] using h

/-- **Stronger $2$-adic Hasse congruence $E_4^{2^n} \equiv 1 \pmod{2^{n + 4}}$ in
$\mathbb{Z}_{(2)}\llbracket q \rrbracket$**. -/
theorem hasseSeriesLocal_two_pow_congruence (n : ℕ) :
    (hasseSeriesLocal 2 Nat.prime_two ^ (2 ^ n)).coeff 0 = 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        (2 : pLocalRat 2 Nat.prime_two) ^ (n + 4) ∣
          (hasseSeriesLocal 2 Nat.prime_two ^ (2 ^ n)).coeff m := by
  have h := powerSeries_pow_pow_sub_one_coeff_dvd (p := 2) (r := 4) (by decide)
    (hasseSeriesLocal_coeff_zero 2 Nat.prime_two) (fun m hm ↦ hasseSeriesLocal_two_coeff_dvd hm) n
  simpa [add_comm] using h

/-- **$\mathbb{Z}_p$ and $\mathbb{Q}_p$ norm bounds for $H_p^{p^n} \equiv 1 \pmod{p^{n + 1}}$**:
for every prime $p$, $n \in \mathbb{N}$, and $m \ge 1$, $p^{n + 1}$ divides the $m$-th
coefficient of $H_p^{p^n}$ in $\mathbb{Z}_p$ and its $p$-adic norm is at most $p^{-(n + 1)}$. -/
theorem hasseLiftPow_padicInt_dvd_and_norm_le (p : ℕ) [Fact p.Prime] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (p : ℤ_[p]) ^ (n + 1) ∣
      ((hasseSeriesLocal p Fact.out ^ (p ^ n)).map (pLocalRatToPadicInt p)).coeff m ∧
    ‖(((hasseSeriesLocal p Fact.out ^ (p ^ n)).coeff m).1 : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hdvd_loc := (hasseSeriesLocal_pow_congruence p Fact.out n).2 m hm
  have hdvd_zp : (p : ℤ_[p]) ^ (n + 1) ∣
      pLocalRatToPadicInt p ((hasseSeriesLocal p Fact.out ^ (p ^ n)).coeff m) := by
    simpa [map_pow, map_natCast] using map_dvd (pLocalRatToPadicInt p) hdvd_loc
  refine ⟨by rwa [PowerSeries.coeff_map], ?_⟩
  rw [← coe_pLocalRatToPadicInt, PadicInt.norm_coe]
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  exact hdvd_zp

end HasseLift

/-! ### 3. Hasse Weight-Congruence Tower for Classical Newforms ($k \ge 2$) -/

section NewformHasseTower

/-- The $n$-th Hasse-raised cusp form $f_n := f \cdot H_p^{p^n} \in
S_{k + w_p p^n}(\Gamma_1(N))$ attached to a newform $f$ of weight $k$. -/
def hasseRaisedCuspForm {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ))
    (p n : ℕ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) ((k : ℤ) + ((hasseWeight p * p ^ n : ℕ) : ℤ)) :=
  f.toCuspForm.mulModularForm ((hasseLiftPow p n).restrict (Subgroup.map_le_range _ _))

/-- Pointwise evaluation of `hasseRaisedCuspForm`: $(f \cdot H_p^{p^n})(\tau) = f(\tau)
H_p(\tau)^{p^n}$. -/
@[simp]
theorem hasseRaisedCuspForm_apply {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ))
    (p n : ℕ) (τ : ℍ) :
    hasseRaisedCuspForm f p n τ = f.toCuspForm τ * hasseLiftPow p n τ := rfl

/-- Multiplying by the $\mathrm{SL}_2(\mathbb{Z})$-invariant form $H_p^{p^n}$ preserves the
nebentypus character $\chi_f$: $f \cdot H_p^{p^n} \in S_{k + w_p p^n}(\Gamma_1(N), \chi_f)$. -/
theorem hasseRaisedCuspForm_mem_cuspFormCharSpace {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (p n : ℕ) :
    hasseRaisedCuspForm f p n ∈
      cuspFormCharSpace ((k : ℤ) + ((hasseWeight p * p ^ n : ℕ) : ℤ)) f.χ := by
  rw [TauCeti.mem_cuspFormCharSpace_iff_nebentypus]
  intro g
  have hf_neb :=
    (TauCeti.mem_cuspFormCharSpace_iff_nebentypus (k : ℤ) f.χ f.toCuspForm).mp f.mem_charSpace g
  have hH_inv :
      (⇑(hasseLiftPow p n)) ∣[((hasseWeight p * p ^ n : ℕ) : ℤ)] mapGL ℝ (g : SL(2, ℤ)) =
        ⇑(hasseLiftPow p n) :=
    (hasseLiftPow p n).slash_action_eq' _ ⟨(g : SL(2, ℤ)), rfl⟩
  have hcoe : (⇑(hasseRaisedCuspForm f p n) : ℍ → ℂ) =
      (⇑f.toCuspForm : ℍ → ℂ) * (⇑(hasseLiftPow p n) : ℍ → ℂ) := by
    ext τ; rfl
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ (g : SL(2, ℤ))) : ℝ)| = 1 := by
    have hd : (Matrix.GeneralLinearGroup.det (mapGL ℝ (g : SL(2, ℤ))) : ℝ) = 1 := by
      change (mapGL ℝ (g : SL(2, ℤ))).1.det = 1
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      exact Matrix.SpecialLinearGroup.det_coe _
    rw [hd, abs_one]
  rw [hcoe, ModularForm.mul_slash, hf_neb, hH_inv, smul_mul_assoc, hdet, one_smul]

/-- The $q$-expansion of `hasseRaisedCuspForm f p n` is the formal power-series product
$q\text{-exp}(f) \cdot q\text{-exp}(H_p^{p^n})$. -/
theorem hasseRaisedCuspForm_qExpansion {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (p n : ℕ) :
    qExpansion 1 (hasseRaisedCuspForm f p n) =
      qExpansion 1 f.toCuspForm * qExpansion 1 (hasseLiftPow p n) := by
  have hcoe : (⇑((hasseLiftPow p n).restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 N))) :
      ℍ → ℂ) = ⇑(hasseLiftPow p n) := by
    ext τ; rfl
  rw [hasseRaisedCuspForm, CuspForm.coe_mulModularForm,
    ModularForm.qExpansion_mul_coe one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
      f.toCuspForm ((hasseLiftPow p n).restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 N))),
    hcoe]

/-- Formal $q$-expansion of a newform $f$ inside $\mathcal{O}_{K_f}\llbracket q \rrbracket$. -/
def newformSeriesInt {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) :
    PowerSeries (𝓞 (TauCeti.CoefficientField f)) :=
  PowerSeries.mk fun m ↦ Matrix.GeneralLinearGroup.newformCoeffInt f hk m

/-- Formal $q$-expansion of $f$ inside $\mathcal{O}_{K_f, \mathfrak{p}}\llbracket q \rrbracket$. -/
def newformSeriesAdicInt {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    PowerSeries (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :=
  (newformSeriesInt f hk).map
    (algebraMap (𝓞 (TauCeti.CoefficientField f))
      (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)))

/-- Exact $q$-expansion of $f_n = f \cdot H_p^{p^n}$ inside $K_f\llbracket q \rrbracket$. -/
def hasseRaisedSeriesCoeffField {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ))
    (hk : 2 ≤ k) (p : ℕ) (hp : p.Prime) (n : ℕ) :
    PowerSeries (TauCeti.CoefficientField f) :=
  (newformSeriesInt f hk).map (algebraMap (𝓞 (TauCeti.CoefficientField f))
      (TauCeti.CoefficientField f)) *
    (hasseSeriesLocal p hp ^ (p ^ n)).map
      ((algebraMap ℚ (TauCeti.CoefficientField f)).comp (pLocalRat p hp).subtype)

/-- Exact $q$-expansion of $f_n = f \cdot H_p^{p^n}$ inside
$\mathcal{O}_{K_f, \mathfrak{p}}\llbracket q \rrbracket$. -/
def hasseRaisedSeriesAdicInt (p : ℕ) [Fact p.Prime] {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hp𝔭 : (p : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔭.asIdeal) (n : ℕ) :
    PowerSeries (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) :=
  newformSeriesAdicInt f hk 𝔭 *
    (hasseSeriesLocal p Fact.out ^ (p ^ n)).map (pLocalRatToAdicInt p 𝔭 hp𝔭)

private lemma powerSeries_map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (F : PowerSeries A) :
    (F.map f).map g = F.map (g.comp f) :=
  PowerSeries.ext fun m ↦ by simp [PowerSeries.coeff_map]

/-- The complex $q$-expansion of `hasseRaisedCuspForm f p n` is the image of
`hasseRaisedSeriesCoeffField f hk p hp n` under $K_f \hookrightarrow \mathbb{C}$. -/
theorem hasseRaisedCuspForm_qExpansion_eq_map_coeffField {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (p : ℕ) (hp : p.Prime) (n : ℕ) :
    qExpansion 1 (hasseRaisedCuspForm f p n) =
      (hasseRaisedSeriesCoeffField f hk p hp n).map
        (algebraMap (TauCeti.CoefficientField f) ℂ) := by
  rw [hasseRaisedCuspForm_qExpansion, hasseLiftPow_qExpansion_eq_map p hp n,
    hasseRaisedSeriesCoeffField, map_mul, powerSeries_map_map, powerSeries_map_map]
  refine congrArg₂ (· * ·) ?_ ?_
  · ext m
    rw [PowerSeries.coeff_map, newformSeriesInt, PowerSeries.coeff_mk]
    exact (Matrix.GeneralLinearGroup.coe_newformCoeffInt f hk m).symm
  · ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp [pLocalRatToComplex]

/-- Compatibility of `pLocalRatToAdicInt` with the global embedding $K_f \hookrightarrow
K_{f, \mathfrak{p}}$: every $x \in \mathbb{Z}_{(p)}$ maps to the same element of
$K_{f, \mathfrak{p}}$ along $\mathbb{Z}_{(p)} \to \mathbb{Z}_p \to \mathcal{O}_{K_f, \mathfrak{p}}
\hookrightarrow K_{f, \mathfrak{p}}$ and along $\mathbb{Z}_{(p)} \hookrightarrow \mathbb{Q} \to
K_f \to K_{f, \mathfrak{p}}$. -/
theorem algebraMap_pLocalRatToAdicInt (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) (x : pLocalRat p Fact.out) :
    algebraMap (𝔭.adicCompletionIntegers K) (𝔭.adicCompletion K)
        (pLocalRatToAdicInt p 𝔭 hp𝔭 x) =
      algebraMap K (𝔭.adicCompletion K) (algebraMap ℚ K x.1) := by
  have hpadic : algebraMap (𝔭.adicCompletionIntegers K) (𝔭.adicCompletion K)
      (pLocalRatToAdicInt p 𝔭 hp𝔭 x) =
      PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭 (x.1 : ℚ_[p]) := by
    change (PaperLib.Iwasawa.padicIntToAdicCompletionIntegers p 𝔭 hp𝔭
      (pLocalRatToPadicInt p x) : 𝔭.adicCompletion K) = _
    rw [← PaperLib.Iwasawa.padicToAdicCompletion_coe, coe_pLocalRatToPadicInt]
  rw [hpadic]
  have hrat_eq : ∀ q : ℚ,
      PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭 (q : ℚ_[p]) =
        algebraMap K (𝔭.adicCompletion K) (algebraMap ℚ K q) := fun q ↦ by
    have h1 : PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭 (q : ℚ_[p]) =
        (q : 𝔭.adicCompletion K) :=
      map_ratCast (PaperLib.Iwasawa.padicToAdicCompletion p 𝔭 hp𝔭) q
    have h2 : algebraMap K (𝔭.adicCompletion K) (algebraMap ℚ K q) = (q : 𝔭.adicCompletion K) := by
      simp [map_ratCast]
    exact h1.trans h2.symm
  exact hrat_eq x.1

/-- The $\mathcal{O}_{K_f, \mathfrak{p}}$-series `hasseRaisedSeriesAdicInt` is the exact integral
realization of `hasseRaisedSeriesCoeffField` inside $K_{f, \mathfrak{p}}\llbracket q \rrbracket$. -/
theorem hasseRaisedSeriesAdicInt_map_eq (p : ℕ) [Fact p.Prime] {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hp𝔭 : (p : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔭.asIdeal) (n : ℕ) :
    (hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n).map
        (algebraMap (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
      (hasseRaisedSeriesCoeffField f hk p Fact.out n).map
        (algebraMap (TauCeti.CoefficientField f)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) := by
  rw [hasseRaisedSeriesAdicInt, hasseRaisedSeriesCoeffField, newformSeriesAdicInt,
    map_mul, map_mul, powerSeries_map_map, powerSeries_map_map, powerSeries_map_map,
    powerSeries_map_map]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.comp_apply, RingHom.comp_apply]
    rfl
  · refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.comp_apply]
    exact algebraMap_pLocalRatToAdicInt p 𝔭 hp𝔭 _

/-- **Hasse Weight-Congruence Tower $q$-Expansion Congruence mod $p^{n + 1}$**:
for every prime $p$, newform $f$ of weight $k \ge 2$, height-one prime $\mathfrak{p} \mid p$ of
$\mathcal{O}_{K_f}$, $n \in \mathbb{N}$, and $m \in \mathbb{N}$, the $m$-th coefficient of
$f_n = f \cdot H_p^{p^n}$ satisfies
$$a_m(f_n) \equiv a_m(f) \pmod{p^{n + 1}} \quad \text{in } \mathcal{O}_{K_f, \mathfrak{p}}.$$ -/
theorem hasseRaisedCuspForm_qExpansion_congruence_mod_pow (p : ℕ) [Fact p.Prime]
    {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hp𝔭 : (p : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔭.asIdeal) (n m : ℕ) :
    (p : 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)) ^ (n + 1) ∣
      (hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n).coeff m -
        algebraMap (𝓞 (TauCeti.CoefficientField f))
          (𝔭.adicCompletionIntegers (TauCeti.CoefficientField f))
          (Matrix.GeneralLinearGroup.newformCoeffInt f hk m) := by
  let O := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
  let A : PowerSeries O := (hasseSeriesLocal p Fact.out).map (pLocalRatToAdicInt p 𝔭 hp𝔭)
  have hA0 : A.coeff 0 = 1 := by
    rw [PowerSeries.coeff_map, hasseSeriesLocal_coeff_zero, map_one]
  have hAm : ∀ j : ℕ, 1 ≤ j → (p : O) ^ 1 ∣ A.coeff j := fun j hj ↦ by
    rw [pow_one, PowerSeries.coeff_map]
    simpa [map_natCast] using
      map_dvd (pLocalRatToAdicInt p 𝔭 hp𝔭) (hasseSeriesLocal_coeff_dvd p Fact.out hj)
  have hsub := powerSeries_mul_pow_pow_sub_coeff_dvd (p := p) (r := 1) le_rfl hA0 hAm
    (newformSeriesAdicInt f hk 𝔭) n m
  rw [add_comm] at hsub
  have hmul_eq : newformSeriesAdicInt f hk 𝔭 * A ^ (p ^ n) =
      hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n := by
    rw [hasseRaisedSeriesAdicInt]
    simp [A, map_pow]
  rw [hmul_eq] at hsub
  simpa [newformSeriesAdicInt, newformSeriesInt] using hsub

/-- **Euler Weight-Exponent Congruence**: for any prime $p$, $n \in \mathbb{N}$, and any prime
$\ell \ne p$, $p^{n + 1} \mid (\ell^{w_p p^n} - 1)$ in $\mathbb{Z}$. -/
theorem prime_pow_dvd_prime_pow_hasseWeight_sub_one {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (n : ℕ) :
    ((p ^ (n + 1) : ℕ) : ℤ) ∣ ((ℓ : ℤ) ^ (hasseWeight p * p ^ n) - 1) := by
  have hcop : Nat.Coprime ℓ (p ^ (n + 1)) :=
    ((Nat.coprime_primes hℓ hp).mpr hℓp).pow_right (n + 1)
  have htot : Nat.totient (p ^ (n + 1)) = p ^ n * (p - 1) :=
    Nat.totient_prime_pow hp (Nat.succ_pos n)
  obtain ⟨c, hc⟩ := sub_one_dvd_hasseWeight hp
  have heuler : ℓ ^ Nat.totient (p ^ (n + 1)) ≡ 1 [MOD p ^ (n + 1)] :=
    Nat.ModEq.pow_totient hcop
  have hpow_mod : ℓ ^ (hasseWeight p * p ^ n) ≡ 1 [MOD p ^ (n + 1)] := by
    have hexp : hasseWeight p * p ^ n = Nat.totient (p ^ (n + 1)) * c := by
      rw [htot, hc]; ring
    rw [hexp, pow_mul]
    simpa [one_pow] using heuler.pow c
  have hle : 1 ≤ ℓ ^ (hasseWeight p * p ^ n) :=
    Nat.one_le_pow _ _ hℓ.pos
  have hdvdN : p ^ (n + 1) ∣ ℓ ^ (hasseWeight p * p ^ n) - 1 :=
    (Nat.modEq_iff_dvd' hle).mp hpow_mod.symm
  have hcast : ((ℓ ^ (hasseWeight p * p ^ n) - 1 : ℕ) : ℤ) =
      (ℓ : ℤ) ^ (hasseWeight p * p ^ n) - 1 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  rw [← hcast]
  exact Int.natCast_dvd_natCast.mpr hdvdN

/-- Exact integral Hecke operator $T_\ell$-action on the $q$-expansion coefficients of
$f_n = f \cdot H_p^{p^n}$ at a good prime $\ell \nmid N$, written inside
$\mathcal{O}_{K_f, \mathfrak{p}}$. -/
def heckeTRaisedCoeffAdicInt (p : ℕ) [Fact p.Prime] {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hp𝔭 : (p : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔭.asIdeal)
    {ℓ : ℕ} (hℓN : Nat.Coprime ℓ N) (n m : ℕ) :
    𝔭.adicCompletionIntegers (TauCeti.CoefficientField f) :=
  let O := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
  let fn := hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n
  let χ_ℓ : O := algebraMap (𝓞 (TauCeti.CoefficientField f)) O
    (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hℓN))
  fn.coeff (ℓ * m) +
    if ℓ ∣ m then χ_ℓ * (ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) * fn.coeff (m / ℓ) else 0

/-- Identification of the complex $q$-expansion coefficients of
`heckeTCuspNat _ ℓ (hasseRaisedCuspForm f p n)` with `heckeTRaisedCoeffAdicInt` via the common
coefficient field $K_f$: both agree with the standard Hecke formula in $K_f$. -/
theorem qExpansion_coeff_heckeTCuspNat_hasseRaised {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (p n : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓN : Nat.Coprime ℓ N) (m : ℕ) :
    let k' : ℤ := (k : ℤ) + ((hasseWeight p * p ^ n : ℕ) : ℤ)
    (qExpansion 1 (heckeTCuspNat k' ℓ (_hn := ⟨hℓ.ne_zero⟩) (hasseRaisedCuspForm f p n))).coeff m =
      (qExpansion 1 (hasseRaisedCuspForm f p n)).coeff (ℓ * m) +
        if ℓ ∣ m then
          (f.χ (ZMod.unitOfCoprime ℓ hℓN) : ℂ) * (ℓ : ℂ) ^ (k' - 1) *
            (qExpansion 1 (hasseRaisedCuspForm f p n)).coeff (m / ℓ)
        else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  intro k'
  have hmem := (TauCeti.coe_mem_modFormCharSpace_iff k' f.χ (hasseRaisedCuspForm f p n)).mpr
    (hasseRaisedCuspForm_mem_cuspFormCharSpace f p n)
  have hrec :=
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
      k' hℓ hℓN f.χ hmem m
  rw [← heckeTNat_def] at hrec
  have hcoe : (⇑(heckeTCuspNat k' ℓ (hasseRaisedCuspForm f p n)) : ℍ → ℂ) =
      ⇑(heckeTNat k' ℓ
        (hasseRaisedCuspForm f p n : ModularForm ((Gamma1 N).map (mapGL ℝ)) k')) := by
    rw [coe_heckeTCuspNat, coe_heckeTNat]
    rfl
  rw [hcoe]
  exact hrec

/-- **Serre–Katz–Deligne–Serre Hecke Eigencongruence mod $p^{n + 1}$ at All Good Primes
$\ell \nmid Np$**:
for every prime $p$, weight $k \ge 2$ newform $f$, height-one prime $\mathfrak{p} \mid p$ of
$\mathcal{O}_{K_f}$, every prime $\ell \nmid N$ with $\ell \ne p$, and every $n, m \in \mathbb{N}$,
$$a_m(T_\ell f_n) \equiv a_\ell(f) \cdot a_m(f_n) \pmod{p^{n + 1}}
  \quad \text{in } \mathcal{O}_{K_f, \mathfrak{p}}.$$ -/
theorem hasseRaisedCuspForm_heckeT_congruence_mod_pow (p : ℕ) [Fact p.Prime]
    {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hp𝔭 : (p : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔭.asIdeal)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : Nat.Coprime ℓ N) (hℓp : ℓ ≠ p) (n m : ℕ) :
    let O := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
    let a_ℓ : O := algebraMap (𝓞 (TauCeti.CoefficientField f)) O
      (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ)
    (p : O) ^ (n + 1) ∣
      heckeTRaisedCoeffAdicInt p f hk 𝔭 hp𝔭 hℓN n m -
        a_ℓ * (hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n).coeff m := by
  let K := TauCeti.CoefficientField f
  let O := 𝔭.adicCompletionIntegers K
  let a : ℕ → O := fun j ↦
    algebraMap (𝓞 K) O (Matrix.GeneralLinearGroup.newformCoeffInt f hk j)
  let fn : ℕ → O := fun j ↦ (hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n).coeff j
  let χ_ℓ : O := algebraMap (𝓞 K) O
    (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hℓN))
  -- Exact Hecke recurrence for `f` itself in `O` (pulled back from `ℂ` via `𝓞 K ↪ ℂ`):
  have hf_rec : a (ℓ * m) + (if ℓ ∣ m then χ_ℓ * (ℓ : O) ^ (k - 1) * a (m / ℓ) else 0) =
      a ℓ * a m := by
    have hf_rec_O :
        Matrix.GeneralLinearGroup.newformCoeffInt f hk (ℓ * m) +
          (if ℓ ∣ m then
            Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hℓN) *
              (ℓ : 𝓞 K) ^ (k - 1) *
              Matrix.GeneralLinearGroup.newformCoeffInt f hk (m / ℓ)
          else 0) =
        Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ *
          Matrix.GeneralLinearGroup.newformCoeffInt f hk m := by
      let ι : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
      have hinj : Function.Injective ι :=
        (algebraMap K ℂ).injective.comp NumberField.RingOfIntegers.coe_injective
      apply hinj
      have hrecC :=
        qExpansion_coeff_prime_mul_of_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_smul
          (F := ⟨f.toCuspForm, f.mem_charSpace⟩) hℓ hℓN (f.isEigen ⟨ℓ, hℓ.pos⟩ hℓN) m
      have heig : f.eigenvalue ⟨ℓ, hℓ.pos⟩ hℓN = (qExpansion 1 f.toCuspForm).coeff ℓ :=
        (f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨ℓ, hℓ.pos⟩ hℓN).symm
      rw [heig] at hrecC
      have hk_cast : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
      have hlpow : ((ℓ : ℂ) ^ ((k : ℤ) - 1)) = (ℓ : ℂ) ^ (k - 1) := by
        rw [hk_cast, zpow_natCast]
      rw [hlpow] at hrecC
      have hι_coeff (r : ℕ) :
          ι (Matrix.GeneralLinearGroup.newformCoeffInt f hk r) =
            (qExpansion 1 f.toCuspForm).coeff r :=
        Matrix.GeneralLinearGroup.coe_newformCoeffInt f hk r
      have hι_char :
          ι (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hℓN)) =
            (f.χ (ZMod.unitOfCoprime ℓ hℓN) : ℂ) :=
        Matrix.GeneralLinearGroup.coe_newformCharInt f (ZMod.unitOfCoprime ℓ hℓN)
      split_ifs at hrecC ⊢
      · simp only [map_add, map_mul, map_pow, map_natCast, hι_coeff, hι_char]
        linear_combination hrecC
      · simp only [add_zero, map_mul, hι_coeff]
        linear_combination hrecC
    have hmap := congrArg (algebraMap (𝓞 K) O) hf_rec_O
    simpa [a, χ_ℓ, apply_ite, map_add, map_mul, map_pow, map_natCast, map_zero] using hmap
  -- Step 1: `fn j ≡ a j (mod p^{n+1})` for all `j`.
  have hcong (j : ℕ) : (p : O) ^ (n + 1) ∣ fn j - a j :=
    hasseRaisedCuspForm_qExpansion_congruence_mod_pow p f hk 𝔭 hp𝔭 n j
  -- Step 2: `ℓ ^ (k + w_p * p^n - 1) ≡ ℓ ^ (k - 1) (mod p^{n+1})` by Euler's theorem.
  have heuler_O : (p : O) ^ (n + 1) ∣ (ℓ : O) ^ (hasseWeight p * p ^ n) - 1 := by
    have hz := prime_pow_dvd_prime_pow_hasseWeight_sub_one (Fact.out : p.Prime) hℓ hℓp n
    simpa [map_pow, map_sub, map_one, map_natCast] using map_dvd (Int.castRingHom O) hz
  have hexp_eq : k + hasseWeight p * p ^ n - 1 = (k - 1) + hasseWeight p * p ^ n := by omega
  have hlpow_cong :
      (p : O) ^ (n + 1) ∣
        (ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) - (ℓ : O) ^ (k - 1) := by
    rw [hexp_eq, pow_add (ℓ : O),
      show (ℓ : O) ^ (k - 1) * (ℓ : O) ^ (hasseWeight p * p ^ n) - (ℓ : O) ^ (k - 1) =
        (ℓ : O) ^ (k - 1) * ((ℓ : O) ^ (hasseWeight p * p ^ n) - 1) by ring]
    exact dvd_mul_of_dvd_right heuler_O _
  -- Step 3: assemble the congruence.
  change (p : O) ^ (n + 1) ∣
    (fn (ℓ * m) +
      if ℓ ∣ m then χ_ℓ * (ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) * fn (m / ℓ) else 0) -
      a ℓ * fn m
  have hsplit :
      (fn (ℓ * m) +
        if ℓ ∣ m then χ_ℓ * (ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) * fn (m / ℓ) else 0) -
        a ℓ * fn m =
      (fn (ℓ * m) - a (ℓ * m)) +
      ((if ℓ ∣ m then χ_ℓ * (ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) * fn (m / ℓ) else 0) -
       (if ℓ ∣ m then χ_ℓ * (ℓ : O) ^ (k - 1) * a (m / ℓ) else 0)) -
      a ℓ * (fn m - a m) := by
    linear_combination hf_rec
  rw [hsplit]
  refine dvd_sub (dvd_add (hcong (ℓ * m)) ?_) (dvd_mul_of_dvd_right (hcong m) (a ℓ))
  split_ifs with hdiv
  · have hterm :
        χ_ℓ * (ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) * fn (m / ℓ) -
          χ_ℓ * (ℓ : O) ^ (k - 1) * a (m / ℓ) =
        χ_ℓ * ((ℓ : O) ^ (k + hasseWeight p * p ^ n - 1) - (ℓ : O) ^ (k - 1)) * fn (m / ℓ) +
        χ_ℓ * (ℓ : O) ^ (k - 1) * (fn (m / ℓ) - a (m / ℓ)) := by ring
    rw [hterm]
    exact dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hlpow_cong χ_ℓ) _)
      (dvd_mul_of_dvd_right (hcong (m / ℓ)) _)
  · simp

/-- **Good-prime $T_p / U_p$ congruence mod $p^{n + 1}$**: at a good prime $p \nmid N$, for every
weight $k \ge 2$ newform $f$ and every $n, m \in \mathbb{N}$, the weight-raised exponent satisfies
$n + 1 \le k + w_p p^n - 1$, so $T_p(f_n) \equiv U_p(f) \pmod{p^{n + 1}}$ on every $q$-expansion
coefficient. -/
theorem hasseRaisedCuspForm_goodPrime_Up_congruence_mod_pow (p : ℕ) [Fact p.Prime]
    {N k : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (hpN : Nat.Coprime p N)
    [NumberField (TauCeti.CoefficientField f)]
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (hp𝔭 : (p : 𝓞 (TauCeti.CoefficientField f)) ∈ 𝔭.asIdeal) (n m : ℕ) :
    let O := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
    (p : O) ^ (n + 1) ∣
      heckeTRaisedCoeffAdicInt p f hk 𝔭 hp𝔭 hpN n m -
        algebraMap (𝓞 (TauCeti.CoefficientField f)) O
          (Matrix.GeneralLinearGroup.newformCoeffInt f hk (p * m)) := by
  let O := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)
  have hpow_ge : n + 1 ≤ k + hasseWeight p * p ^ n - 1 := by
    have h2n : n + 1 ≤ 2 ^ n + 1 := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    have hpn : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n
    have hw : 4 ≤ hasseWeight p := hasseWeight_ge_four
    have hmul : 4 * p ^ n ≤ hasseWeight p * p ^ n := Nat.mul_le_mul_right (p ^ n) hw
    omega
  change (p : O) ^ (n + 1) ∣
    ((hasseRaisedSeriesAdicInt p f hk 𝔭 hp𝔭 n).coeff (p * m) +
      if p ∣ m then _ * (p : O) ^ (k + hasseWeight p * p ^ n - 1) * _ else 0) - _
  rw [add_sub_right_comm]
  refine dvd_add (hasseRaisedCuspForm_qExpansion_congruence_mod_pow p f hk 𝔭 hp𝔭 n (p * m)) ?_
  split_ifs
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : O) hpow_ge) _) _
  · exact dvd_zero _

end NewformHasseTower

/-! ### 4. Concrete Ground Witnesses ($p = 2, 3, 5, 7$) -/

section ConcreteWitnesses

/-- Concrete witness: for $p \in \{2, 3, 5, 7\}$ and any $n \in \mathbb{N}$, the $m$-th
($m \ge 1$) $q$-expansion coefficient of $H_p^{p^n}$ is divisible by $p^{n + 1}$ in
$\mathbb{Z}_p$ (and by $2^{n + 4}$ at $p = 2$). -/
theorem hasseLiftPow_concrete_witnesses (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (2 : pLocalRat 2 Nat.prime_two) ^ (n + 4) ∣
      (hasseSeriesLocal 2 Nat.prime_two ^ (2 ^ n)).coeff m ∧
    (3 : pLocalRat 3 Nat.prime_three) ^ (n + 1) ∣
      (hasseSeriesLocal 3 Nat.prime_three ^ (3 ^ n)).coeff m ∧
    (5 : pLocalRat 5 Nat.prime_five) ^ (n + 1) ∣
      (hasseSeriesLocal 5 Nat.prime_five ^ (5 ^ n)).coeff m ∧
    (7 : pLocalRat 7 Nat.prime_seven) ^ (n + 1) ∣
      (hasseSeriesLocal 7 Nat.prime_seven ^ (7 ^ n)).coeff m :=
  ⟨(hasseSeriesLocal_two_pow_congruence n).2 m hm,
   (hasseSeriesLocal_pow_congruence 3 Nat.prime_three n).2 m hm,
   (hasseSeriesLocal_pow_congruence 5 Nat.prime_five n).2 m hm,
   (hasseSeriesLocal_pow_congruence 7 Nat.prime_seven n).2 m hm⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.EulerSystems.Kato.HigherWeightModularTraceLimit

end
