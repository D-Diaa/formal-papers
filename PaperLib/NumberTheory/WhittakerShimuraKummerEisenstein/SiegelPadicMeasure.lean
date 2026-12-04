module

public import PaperLib.NumberTheory.Padics.TeichmullerQBracket
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.NumberTheory.Padics.Measure.Monoid
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.NumberTheory.Padics.Measure.CharacterIntegral
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.Measure.Norm
import TauCeti.NumberTheory.Padics.Measure.RootAveraging.Rational
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

/-!
# p-Adic Unit Measures, Universal Kummer Congruences, and Mazur Bernoulli Measures

This module develops universal mod-`p^m` Kummer congruences for arbitrary bounded `p`-adic measures
`μ : D(ℤ_[p]ˣ, ℤ_[p])` (including convolution products and arbitrary continuous character weights),
reuses `PadicInt.natUnitOfNotDvd` from `PaperLib.NumberTheory.Padics.TeichmullerQBracket`, and
constructs Mazur's regularized Bernoulli measure and its `ψ`-fixed unit numerator measure
`siegelBernoulliNumeratorMeasure` interpolating `(c^k - 1) (1 - p^(k - 1)) (-B_k / k)` on
`ℤ_[p]ˣ` (self-contained because `PaperLib.NumberTheory.Padics.KubotaLeopoldt` currently fails
upstream compilation on `origin/main` at `KubotaLeopoldt.lean:356-357` under Lean `v4.36.0`).

## Main declarations

* `SiegelEisenstein.unitsInvPowCharacter`: the continuous inverse power character `u ↦ (u⁻¹)^j`.
* `SiegelEisenstein.padicMeasure_kummer_congruence`,
  `SiegelEisenstein.padicMeasure_kummer_congruence_of_forall_dvd`,
  `SiegelEisenstein.padicMeasure_char_kummer_congruence`: universal mod-`p^m` Kummer congruences
  for `μ : D(ℤ_[p]ˣ, ℤ_[p])` on power characters and continuous character weights.
* `SiegelEisenstein.prod_padicMeasure_eval_unitsPowCharacter`,
  `SiegelEisenstein.prod_padicMeasure_kummer_congruence`: convolution product evaluation and
  inherited Kummer congruences in `D(ℤ_[p]ˣ, ℤ_[p])`.
* `SiegelEisenstein.mazurBernoulliQuotientMeasure`,
  `SiegelEisenstein.siegelBernoulliNumeratorMeasure`: Mazur's regularized Bernoulli measure and
  its `ψ`-fixed unit numerator measure interpolating `(c^k - 1) (1 - p^(k - 1)) (-B_k / k)`.
* `SiegelEisenstein.padicInt_kummer_bernoulli_congruence`: classical Kummer congruence for
  `(1 - p^(k - 1)) (-B_k / k)` in `ℤ_[p]`.

## Source correspondence

* B. Mazur, *Analyse p-adique*, Bourbaki Seminar (1972/73); G. Shimura, *Euler Products and
  Eisenstein Series*, CBMS 93, AMS, 1997.
-/

public noncomputable section

open PowerSeries TauCeti ContinuousMonoidHom PadicInt
open scoped AbstractMeasure PowerSeries.WithPiTopology

namespace SiegelEisenstein

section UniversalKummer

variable (p : ℕ) [Fact p.Prime]

/-- The continuous character `u ↦ (u⁻¹ : ℤ_[p]ˣ)^j` on `ℤ_[p]ˣ`, used to shift power-character
evaluation weights downward by `j`. -/
def unitsInvPowCharacter (j : ℕ) : ℤ_[p]ˣ →ₜ* ℤ_[p] where
  toFun u := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ j
  map_one' := by simp
  map_mul' u v := by
    simp only [_root_.mul_inv, Units.val_mul, mul_pow]
  continuous_toFun := ((Units.continuous_val.comp continuous_inv).pow j)

variable {p}

/-- Evaluation formula for `SiegelEisenstein.unitsInvPowCharacter`. -/
@[simp, grind =]
theorem unitsInvPowCharacter_apply (j : ℕ) (u : ℤ_[p]ˣ) :
    unitsInvPowCharacter p j u = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ j :=
  (rfl)

/-- At exponent `0`, `SiegelEisenstein.unitsInvPowCharacter p 0` is the trivial character `1`. -/
@[simp]
theorem unitsInvPowCharacter_zero :
    unitsInvPowCharacter p 0 = 1 := by
  ext u
  simp

/-- Pointwise multiplication by `unitsInvPowCharacter p j` shifts `unitsPowCharacter p k` down
by `j` when `j ≤ k`. -/
@[simp]
theorem unitsInvPowCharacter_mul_unitsPowCharacter {j k : ℕ} (hj : j ≤ k) :
    (unitsInvPowCharacter p j : C(ℤ_[p]ˣ, ℤ_[p])) *
        (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p])) =
      (PadicInt.unitsPowCharacter p (k - j) : C(ℤ_[p]ˣ, ℤ_[p])) := by
  refine ContinuousMap.ext fun u ↦ ?_
  simp only [ContinuousMap.mul_apply, ContinuousMap.coe_ofClass, unitsInvPowCharacter_apply,
    PadicInt.unitsPowCharacter_apply]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hj
  rw [hr, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
  have hu : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hu, one_pow, one_mul]

/-- Weighting a measure `μ : D(ℤ_[p]ˣ, ℤ_[p])` by `unitsInvPowCharacter p j` shifts its
`k`-th power-character integral to its `(k - j)`-th integral whenever `j ≤ k`. -/
theorem weight_unitsInvPowCharacter_apply_unitsPowCharacter (μ : D(ℤ_[p]ˣ, ℤ_[p]))
    {j k : ℕ} (hj : j ≤ k) :
    AbstractMeasure.weight (unitsInvPowCharacter p j : C(ℤ_[p]ˣ, ℤ_[p])) μ
        (PadicInt.unitsPowCharacter p k) =
      μ (PadicInt.unitsPowCharacter p (k - j)) := by
  rw [AbstractMeasure.weight_apply, unitsInvPowCharacter_mul_unitsPowCharacter hj]

/-- Euler's theorem in `ℤ_[p]ˣ`: `(p : ℤ_[p]) ^ m ∣ (x : ℤ_[p]) ^ (p ^ m).totient - 1`. -/
theorem padicInt_unit_pow_totient_sub_one_dvd (m : ℕ) (x : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ^ m ∣ (x : ℤ_[p]) ^ (p ^ m).totient - 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp_pos.ne'⟩
  rw [← PadicInt.toZModPow_eq_iff_dvd_sub m]
  let u : (ZMod (p ^ m))ˣ := Units.map (@PadicInt.toZModPow p _ m : ℤ_[p] →* ZMod (p ^ m)) x
  have hu : u ^ (p ^ m).totient = 1 := ZMod.pow_totient u
  have hu_val : ((u ^ (p ^ m).totient : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1 := by
    rw [hu, Units.val_one]
  simpa only [u, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass, map_pow,
    map_one] using hu_val.symm

/-- Congruence of `p`-adic unit powers modulo `p ^ m` whenever the exponents are congruent
modulo `(p ^ m).totient`. -/
theorem padicInt_unit_pow_sub_pow_dvd {m k k' : ℕ}
    (hmod : k ≡ k' [MOD (p ^ m).totient]) (x : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ^ m ∣ (x : ℤ_[p]) ^ k - (x : ℤ_[p]) ^ k' := by
  have hle : ∀ a b : ℕ, a ≤ b → a ≡ b [MOD (p ^ m).totient] →
      (p : ℤ_[p]) ^ m ∣ (x : ℤ_[p]) ^ a - (x : ℤ_[p]) ^ b := by
    intro a b hab hmod_ab
    have hdvd : (p ^ m).totient ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod_ab
    obtain ⟨r, hr⟩ := hdvd
    have hb : b = a + (p ^ m).totient * r := by omega
    rw [hb, pow_add, pow_mul]
    have hfac : (x : ℤ_[p]) ^ a - (x : ℤ_[p]) ^ a * ((x : ℤ_[p]) ^ (p ^ m).totient) ^ r =
        -((x : ℤ_[p]) ^ a * (((x : ℤ_[p]) ^ (p ^ m).totient) ^ r - 1 ^ r)) := by ring
    rw [hfac, dvd_neg]
    refine dvd_mul_of_dvd_right ?_ _
    exact dvd_trans (by simpa only [one_pow] using padicInt_unit_pow_totient_sub_one_dvd m x)
      (sub_dvd_pow_sub_pow ((x : ℤ_[p]) ^ (p ^ m).totient) 1 r)
  rcases le_total k k' with hkk' | hk'k
  · exact hle k k' hkk' hmod
  · simpa only [neg_sub] using (hle k' k hk'k hmod.symm).neg_right

/-- Universal `p`-adic Kummer congruence: every bounded `ℤ_[p]`-valued measure
`μ : D(ℤ_[p]ˣ, ℤ_[p])` satisfies `(p : ℤ_[p]) ^ m ∣ μ χ_k - μ χ_{k'}` whenever
`k ≡ k' [MOD (p ^ m).totient]`. -/
theorem padicMeasure_kummer_congruence (μ : D(ℤ_[p]ˣ, ℤ_[p]))
    {m k k' : ℕ} (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      μ (PadicInt.unitsPowCharacter p k) - μ (PadicInt.unitsPowCharacter p k') := by
  have hp_ne : (p : ℚ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let qQ : ℤ_[p]ˣ → ℚ_[p] := fun x ↦
    (((x : ℤ_[p]) ^ k - (x : ℤ_[p]) ^ k' : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ m
  have hval_cont : Continuous (fun x : ℤ_[p]ˣ ↦ (x : ℤ_[p])) := Units.continuous_val
  have hqQ_cont : Continuous qQ :=
    Continuous.div_const (PadicInt.isOpenEmbedding_coe.continuous.comp
      ((hval_cont.pow k).sub (hval_cont.pow k'))) _
  have hqQ_norm : ∀ x : ℤ_[p]ˣ, ‖qQ x‖ ≤ 1 := by
    intro x
    obtain ⟨w, hw⟩ := padicInt_unit_pow_sub_pow_dvd hmod x
    have hcoe : qQ x = (w : ℚ_[p]) := by
      simp only [qQ, hw, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
      exact mul_div_cancel_left₀ (w : ℚ_[p]) hp_ne
    rw [hcoe]
    exact w.norm_le_one
  let q : C(ℤ_[p]ˣ, ℤ_[p]) :=
    { toFun := fun x ↦ Padic.lift (qQ x) (hqQ_norm x)
      continuous_toFun :=
        PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
          (hqQ_cont.congr fun x ↦ (PadicInt.coe_lift (hqQ_norm x)).symm) }
  have hdiff :
      (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p])) -
          (PadicInt.unitsPowCharacter p k' : C(ℤ_[p]ˣ, ℤ_[p])) =
        (p : ℤ_[p]) ^ m • q := by
    refine ContinuousMap.ext fun x ↦ PadicInt.coe_inj.mp ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      PadicInt.unitsPowCharacter_apply,
      PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      q, ContinuousMap.coe_mk, PadicInt.coe_lift, qQ]
    field_simp [hp_ne]
  have hmap :
      μ (PadicInt.unitsPowCharacter p k) - μ (PadicInt.unitsPowCharacter p k') =
        (p : ℤ_[p]) ^ m * μ q := by
    rw [← map_sub, hdiff, map_smul, smul_eq_mul]
  exact ⟨μ q, hmap⟩

/-- Prime-power form of `SiegelEisenstein.padicMeasure_kummer_congruence` for `1 ≤ m`, with
modulus `p ^ (m - 1) * (p - 1)`. -/
theorem padicMeasure_kummer_congruence_prime_pow (μ : D(ℤ_[p]ˣ, ℤ_[p]))
    {m k k' : ℕ} (hm : 1 ≤ m) (hmod : k ≡ k' [MOD p ^ (m - 1) * (p - 1)]) :
    (p : ℤ_[p]) ^ m ∣
      μ (PadicInt.unitsPowCharacter p k) - μ (PadicInt.unitsPowCharacter p k') := by
  have htot : (p ^ m).totient = p ^ (m - 1) * (p - 1) :=
    Nat.totient_prime_pow Fact.out hm
  exact padicMeasure_kummer_congruence μ (htot ▸ hmod)

/-- Universal `p`-adic Kummer congruence with a fixed continuous weight `χ : C(ℤ_[p]ˣ, ℤ_[p])`. -/
theorem padicMeasure_twisted_kummer_congruence (μ : D(ℤ_[p]ˣ, ℤ_[p]))
    (χ : C(ℤ_[p]ˣ, ℤ_[p])) {m k k' : ℕ} (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      μ (χ * (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p]))) -
        μ (χ * (PadicInt.unitsPowCharacter p k' : C(ℤ_[p]ˣ, ℤ_[p]))) := by
  simpa only [AbstractMeasure.weight_apply] using
    padicMeasure_kummer_congruence (AbstractMeasure.weight χ μ) hmod

/-- Multiplicativity of convolution in `D(ℤ_[p]ˣ, ℤ_[p])` evaluated on
`PadicInt.unitsPowCharacter p k`. -/
theorem padicMeasure_mul_eval_unitsPowCharacter (μ ν : D(ℤ_[p]ˣ, ℤ_[p])) (k : ℕ) :
    (μ * ν) (PadicInt.unitsPowCharacter p k) =
      μ (PadicInt.unitsPowCharacter p k) * ν (PadicInt.unitsPowCharacter p k) := by
  rw [← ContinuousMonoidHom.characterIntegralAlgHom_apply, map_mul,
    ContinuousMonoidHom.characterIntegralAlgHom_apply,
    ContinuousMonoidHom.characterIntegralAlgHom_apply]

/-- Evaluation of a finite convolution product `∏ i ∈ s, μ i` in `D(ℤ_[p]ˣ, ℤ_[p])` on
`PadicInt.unitsPowCharacter p k`. -/
theorem prod_padicMeasure_eval_unitsPowCharacter {ι : Type*} (s : Finset ι)
    (μ : ι → D(ℤ_[p]ˣ, ℤ_[p])) (k : ℕ) :
    (∏ i ∈ s, μ i) (PadicInt.unitsPowCharacter p k) =
      ∏ i ∈ s, μ i (PadicInt.unitsPowCharacter p k) := by
  rw [← ContinuousMonoidHom.characterIntegralAlgHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ContinuousMonoidHom.characterIntegralAlgHom_apply _ _

/-- Inherited `p`-adic Kummer congruence for finite convolution products in `D(ℤ_[p]ˣ, ℤ_[p])`. -/
theorem prod_padicMeasure_kummer_congruence {ι : Type*} (s : Finset ι)
    (μ : ι → D(ℤ_[p]ˣ, ℤ_[p])) {m k k' : ℕ} (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      (∏ i ∈ s, μ i (PadicInt.unitsPowCharacter p k)) -
        (∏ i ∈ s, μ i (PadicInt.unitsPowCharacter p k')) := by
  rw [← prod_padicMeasure_eval_unitsPowCharacter s μ k,
    ← prod_padicMeasure_eval_unitsPowCharacter s μ k']
  exact padicMeasure_kummer_congruence (∏ i ∈ s, μ i) hmod

/-- Any bounded `p`-adic measure `μ : D(ℤ_[p]ˣ, ℤ_[p])` preserves pointwise congruences modulo
`(p : ℤ_[p]) ^ m` on `C(ℤ_[p]ˣ, ℤ_[p])`. -/
theorem padicMeasure_kummer_congruence_of_forall_dvd (μ : D(ℤ_[p]ˣ, ℤ_[p]))
    {m : ℕ} {f g : C(ℤ_[p]ˣ, ℤ_[p])} (hfg : ∀ x : ℤ_[p]ˣ, (p : ℤ_[p]) ^ m ∣ f x - g x) :
    (p : ℤ_[p]) ^ m ∣ μ f - μ g := by
  have hp_ne : (p : ℚ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let qQ : ℤ_[p]ˣ → ℚ_[p] := fun x ↦ ((f x - g x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ m
  have hqQ_cont : Continuous qQ :=
    Continuous.div_const
      (PadicInt.isOpenEmbedding_coe.continuous.comp (f.continuous.sub g.continuous)) _
  have hqQ_norm : ∀ x : ℤ_[p]ˣ, ‖qQ x‖ ≤ 1 := by
    intro x
    obtain ⟨w, hw⟩ := hfg x
    have hcoe : qQ x = (w : ℚ_[p]) := by
      simp only [qQ, hw, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
      exact mul_div_cancel_left₀ (w : ℚ_[p]) hp_ne
    rw [hcoe]
    exact w.norm_le_one
  let q : C(ℤ_[p]ˣ, ℤ_[p]) :=
    { toFun := fun x ↦ Padic.lift (qQ x) (hqQ_norm x)
      continuous_toFun :=
        PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
          (hqQ_cont.congr fun x ↦ (PadicInt.coe_lift (hqQ_norm x)).symm) }
  have hdiff : f - g = (p : ℤ_[p]) ^ m • q := by
    refine ContinuousMap.ext fun x ↦ PadicInt.coe_inj.mp ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      q, ContinuousMap.coe_mk, PadicInt.coe_lift, qQ]
    field_simp [hp_ne]
  have hmap : μ f - μ g = (p : ℤ_[p]) ^ m * μ q := by
    rw [← map_sub, hdiff, map_smul, smul_eq_mul]
  exact ⟨μ q, hmap⟩

/-- Uniform character-weight Kummer congruence for any `μ : D(ℤ_[p]ˣ, ℤ_[p])`:
whenever `χ(x) x^k ≡ χ'(x) x^{k'} (mod p^m)` for all `x ∈ ℤ_[p]ˣ`, we have
`(p : ℤ_[p]) ^ m ∣ μ(χ * x^k) - μ(χ' * x^{k'})`. -/
theorem padicMeasure_char_kummer_congruence (μ : D(ℤ_[p]ˣ, ℤ_[p]))
    {m k k' : ℕ} (χ χ' : C(ℤ_[p]ˣ, ℤ_[p]))
    (hmod : ∀ x : ℤ_[p]ˣ, (p : ℤ_[p]) ^ m ∣ χ x * (x : ℤ_[p]) ^ k - χ' x * (x : ℤ_[p]) ^ k') :
    (p : ℤ_[p]) ^ m ∣
      μ (χ * (PadicInt.unitsPowCharacter p k : C(ℤ_[p]ˣ, ℤ_[p]))) -
        μ (χ' * (PadicInt.unitsPowCharacter p k' : C(ℤ_[p]ˣ, ℤ_[p]))) :=
  padicMeasure_kummer_congruence_of_forall_dvd μ fun x ↦ by
    simpa [ContinuousMap.mul_apply, PadicInt.unitsPowCharacter_apply] using hmod x

end UniversalKummer

section MazurBernoulli

variable {p : ℕ} [Fact p.Prime]

-- Note: `PaperLib.NumberTheory.Padics.KubotaLeopoldt` fails upstream build on `origin/main`
-- at `KubotaLeopoldt.lean:356-357` under Lean `v4.36.0`, so these Mazur series/measures are
-- maintained locally here while reusing `PadicInt.natUnitOfNotDvd` from `TeichmullerQBracket`.

/-- The shifted binomial denominator series `D_c(X) = ∑_{n=0}^∞ (c choose (n + 1)) X^n` in
`ℤ_[p]⟦X⟧`, satisfying `X * D_c(X) = (1 + X)^c - 1` and `D_c(0) = c`. -/
def mazurQuotientSeries (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1)

/-- Definitional unfolding of `SiegelEisenstein.mazurQuotientSeries`. -/
theorem mazurQuotientSeries_def (c : ℤ_[p]ˣ) :
    mazurQuotientSeries c = PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1) :=
  (rfl)

/-- The `n`-th coefficient of `mazurQuotientSeries c` equals `Ring.choose (c : ℤ_[p]) (n + 1)`. -/
@[simp, grind =]
theorem coeff_mazurQuotientSeries (c : ℤ_[p]ˣ) (n : ℕ) :
    coeff n (mazurQuotientSeries c) = Ring.choose (c : ℤ_[p]) (n + 1) :=
  coeff_mk n _

/-- The constant coefficient of `mazurQuotientSeries c` equals `(c : ℤ_[p])`. -/
@[simp, grind =]
theorem constantCoeff_mazurQuotientSeries (c : ℤ_[p]ˣ) :
    constantCoeff (mazurQuotientSeries c) = (c : ℤ_[p]) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mazurQuotientSeries, zero_add,
    Ring.choose_one_right]

/-- Multiplying `mazurQuotientSeries c` by `X` equals `binomialSeries ℤ_[p] (c : ℤ_[p]) - 1`. -/
theorem mul_X_mazurQuotientSeries (c : ℤ_[p]ˣ) :
    X * mazurQuotientSeries c = binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- For `c : ℤ_[p]ˣ`, `mazurQuotientSeries c` has unit constant term `c` and is a unit in
`ℤ_[p]⟦X⟧`. -/
theorem isUnit_mazurQuotientSeries (c : ℤ_[p]ˣ) : IsUnit (mazurQuotientSeries c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mazurQuotientSeries]
  exact c.isUnit

/-- The shifted binomial remainder series `N_c(X) = ∑_{n=0}^∞ (c choose (n + 2)) X^n` in
`ℤ_[p]⟦X⟧`, satisfying `X * N_c(X) = D_c(X) - c`. -/
def mazurRemainderSeries (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 2)

/-- Definitional unfolding of `SiegelEisenstein.mazurRemainderSeries`. -/
theorem mazurRemainderSeries_def (c : ℤ_[p]ˣ) :
    mazurRemainderSeries c = PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 2) :=
  (rfl)

/-- The `n`-th coefficient of `mazurRemainderSeries c` equals
`Ring.choose (c : ℤ_[p]) (n + 2)`. -/
@[simp, grind =]
theorem coeff_mazurRemainderSeries (c : ℤ_[p]ˣ) (n : ℕ) :
    coeff n (mazurRemainderSeries c) = Ring.choose (c : ℤ_[p]) (n + 2) :=
  coeff_mk n _

/-- The constant coefficient of `mazurRemainderSeries c` equals `Ring.choose (c : ℤ_[p]) 2`. -/
@[simp, grind =]
theorem constantCoeff_mazurRemainderSeries (c : ℤ_[p]ˣ) :
    constantCoeff (mazurRemainderSeries c) = Ring.choose (c : ℤ_[p]) 2 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mazurRemainderSeries, zero_add]

/-- Multiplying `mazurRemainderSeries c` by `X` equals `D_c(X) - C c`. -/
theorem mul_X_mazurRemainderSeries (c : ℤ_[p]ˣ) :
    X * mazurRemainderSeries c = mazurQuotientSeries c - C (c : ℤ_[p]) := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- Mazur's regularized Bernoulli power series `F_c(X) = N_c(X) D_c(X)⁻¹ ∈ ℤ_[p]⟦X⟧`. -/
def mazurBernoulliQuotientSeries (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  mazurRemainderSeries c * ↑(isUnit_mazurQuotientSeries c).unit⁻¹

/-- Definitional unfolding of `SiegelEisenstein.mazurBernoulliQuotientSeries`. -/
theorem mazurBernoulliQuotientSeries_def (c : ℤ_[p]ˣ) :
    mazurBernoulliQuotientSeries c =
      mazurRemainderSeries c * ↑(isUnit_mazurQuotientSeries c).unit⁻¹ :=
  (rfl)

/-- Clearing the denominator of `mazurBernoulliQuotientSeries c` recovers
`mazurRemainderSeries c`. -/
theorem mazurQuotientSeries_mul_mazurBernoulliQuotientSeries (c : ℤ_[p]ˣ) :
    mazurQuotientSeries c * mazurBernoulliQuotientSeries c = mazurRemainderSeries c := by
  rw [mazurBernoulliQuotientSeries_def, mul_left_comm, IsUnit.mul_val_inv, mul_one]

/-- Fundamental identity `X * ((1 + X)^c - 1) * F_c(X) = (1 + X)^c - 1 - c X`. -/
theorem mul_binomialSeries_sub_one_mazurBernoulliQuotientSeries (c : ℤ_[p]ˣ) :
    X * (binomialSeries ℤ_[p] (c : ℤ_[p]) - 1) * mazurBernoulliQuotientSeries c =
      binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 - C (c : ℤ_[p]) * X := by
  calc
    X * (binomialSeries ℤ_[p] (c : ℤ_[p]) - 1) * mazurBernoulliQuotientSeries c
        = X * (X * (mazurQuotientSeries c * mazurBernoulliQuotientSeries c)) := by
      rw [← mul_X_mazurQuotientSeries]; ring
    _ = X * (X * mazurRemainderSeries c) := by
      rw [mazurQuotientSeries_mul_mazurBernoulliQuotientSeries]
    _ = X * (mazurQuotientSeries c - C (c : ℤ_[p])) := by rw [mul_X_mazurRemainderSeries]
    _ = binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 - C (c : ℤ_[p]) * X := by
      rw [mul_sub, mul_X_mazurQuotientSeries]; ring

/-- Mazur's regularized Bernoulli measure `μ_{1, c} ∈ D(ℤ_[p], ℤ_[p])` via the inverse
integral Amice transform. -/
def mazurBernoulliQuotientMeasure (c : ℤ_[p]ˣ) : D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.amiceTransformEquiv.symm (mazurBernoulliQuotientSeries c)

/-- Definitional unfolding of `SiegelEisenstein.mazurBernoulliQuotientMeasure`. -/
theorem mazurBernoulliQuotientMeasure_def (c : ℤ_[p]ˣ) :
    mazurBernoulliQuotientMeasure c =
      AbstractMeasure.amiceTransformEquiv.symm (mazurBernoulliQuotientSeries c) :=
  (rfl)

/-- The Amice transform of `mazurBernoulliQuotientMeasure c` is
`mazurBernoulliQuotientSeries c`. -/
@[simp, grind =]
theorem amiceTransform_mazurBernoulliQuotientMeasure (c : ℤ_[p]ˣ) :
    (mazurBernoulliQuotientMeasure c).amiceTransform = mazurBernoulliQuotientSeries c := by
  rw [mazurBernoulliQuotientMeasure_def, ← AbstractMeasure.amiceTransformEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Substitution of `exp ℚ_[p] - 1` into the mapped binomial series `(1 + X)^a` equals
`rescale a (exp ℚ_[p])`. -/
theorem subst_exp_sub_one_map_binomialSeries (a : ℤ_[p]) :
    (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (binomialSeries ℤ_[p] a)).subst
        (exp ℚ_[p] - 1) =
      rescale (a : ℚ_[p]) (exp ℚ_[p]) := by
  ext k
  have h := AbstractMeasure.ordinaryMoment_eq_factorial_coeff
    (AbstractMeasure.dirac ℤ_[p] a) k
  rw [AbstractMeasure.amiceTransform_dirac] at h
  have hleft : ((AbstractMeasure.dirac ℤ_[p] a (ContinuousMap.id ℤ_[p] ^ k) : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) ^ k := by simp
  rw [hleft] at h
  have hfact : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hfact
  rw [← h, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast,
    mul_comm (k.factorial : ℚ_[p]), mul_assoc, one_div_mul_cancel hfact, mul_one]

private lemma coeff_subst_exp_sub_one_mazurBernoulliQuotientSeries (c : ℤ_[p]ˣ) (k : ℕ) :
    coeff k ((PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
          (mazurBernoulliQuotientSeries c)).subst (exp ℚ_[p] - 1)) =
      (1 - ((c : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) /
        (k + 1).factorial := by
  have hs : HasSubst (exp ℚ_[p] - 1) := HasSubst.exp_sub_one
  have h1 := congrArg (fun S ↦ substAlgHom hs (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) S))
    (mul_binomialSeries_sub_one_mazurBernoulliQuotientSeries c)
  have hC : substAlgHom hs (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (C (c : ℤ_[p]))) =
      C ((c : ℤ_[p]) : ℚ_[p]) := by
    rw [map_C, PadicInt.algebraMap_apply, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  simp only [map_mul, map_sub, map_one, map_X, hC, coe_substAlgHom hs, subst_X hs,
    subst_exp_sub_one_map_binomialSeries] at h1
  set F : ℚ_[p]⟦X⟧ :=
    (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurBernoulliQuotientSeries c)).subst
      (exp ℚ_[p] - 1)
  set B := bernoulliPowerSeries ℚ_[p]
  set cQ : ℚ_[p] := ((c : ℤ_[p]) : ℚ_[p])
  have hB : B * (exp ℚ_[p] - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ_[p]
  have hBc : rescale cQ B * (rescale cQ (exp ℚ_[p]) - 1) = C cQ * X := by
    simpa [map_mul, map_sub, rescale_X] using congrArg (rescale cQ) hB
  have h2 : C cQ * (X * (X * F)) = C cQ * (X * (B - rescale cQ B)) := calc
    C cQ * (X * (X * F)) =
        (B * (exp ℚ_[p] - 1)) * (rescale cQ B * (rescale cQ (exp ℚ_[p]) - 1)) * F := by
      rw [hB, hBc]; ring
    _ = B * rescale cQ B * ((exp ℚ_[p] - 1) * (rescale cQ (exp ℚ_[p]) - 1) * F) := by ring
    _ = B * (rescale cQ B * (rescale cQ (exp ℚ_[p]) - 1)) -
        C cQ * (B * (exp ℚ_[p] - 1)) * rescale cQ B := by rw [h1]; ring
    _ = C cQ * (X * (B - rescale cQ B)) := by rw [hB, hBc]; ring
  have hcoeff := congrArg (coeff (k + 2)) h2
  simp only [coeff_C_mul, coeff_succ_X_mul, map_sub, coeff_rescale] at hcoeff
  have h3 := mul_left_cancel₀ (PadicInt.coe_ne_zero.mpr c.ne_zero) hcoeff
  change coeff k F = _
  rw [h3]
  simp only [B, bernoulliPowerSeries, coeff_mk, map_div₀, eq_ratCast, Rat.cast_natCast]
  ring

/-- Ordinary `k`-th moment of Mazur's Bernoulli measure `μ_{1, c}`:
`(μ_{1, c}(x^k) : ℚ_[p]) = (1 - c^(k + 1)) B_{k + 1} / (k + 1)`. -/
theorem mazurBernoulliQuotientMeasure_ordinaryMoment (c : ℤ_[p]ˣ) (k : ℕ) :
    (mazurBernoulliQuotientMeasure c (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - ((c : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) / (k + 1) := by
  rw [AbstractMeasure.ordinaryMoment_eq_factorial_coeff,
    amiceTransform_mazurBernoulliQuotientMeasure,
    coeff_subst_exp_sub_one_mazurBernoulliQuotientSeries, Nat.factorial_succ]
  have hfact : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp

private lemma shiftedNatChoosePoly_coe (m k : ℕ) :
    ((∑ n ∈ Finset.range m,
        Polynomial.C (m.choose (n + (k + 1)) : ℤ_[p]) * Polynomial.X ^ n :
        Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) =
      PowerSeries.mk fun n ↦ Ring.choose (m : ℤ_[p]) (n + (k + 1)) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_mk, Ring.choose_natCast, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Nonvanishing of `(1 + X)^m - 1` in `ℂ_[p]⟦X⟧` whenever `1 ≤ m`. -/
theorem one_add_X_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    ((1 + X : ℂ_[p]⟦X⟧) ^ m - 1) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  have hright : (1 + X : ℂ_[p]⟦X⟧) ^ m =
      (((1 : Polynomial ℂ_[p]) + Polynomial.X) ^ m : Polynomial ℂ_[p]) := by simp
  rw [map_sub, hright, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow,
    Nat.choose_one_right, coeff_one, ite_eq_right one_ne_zero, sub_zero, map_zero] at h1
  exact Nat.cast_ne_zero.mpr (by omega) h1

private lemma sum_inv_root_mul_sub_one {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ p)
    (Y : ℂ_[p]⟦X⟧)
    (hY : algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) (Y ^ p - 1) ≠ 0) :
    ∑ i : Fin p,
        1 / algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) (C (ξ ^ (i : ℕ)) * Y - 1) =
      (p : FractionRing (ℂ_[p]⟦X⟧)) /
        algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) (Y ^ p - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hgeom (i : Fin p) :
      (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) * (C (ξ ^ (i : ℕ)) * Y - 1) =
        Y ^ p - 1 := by
    rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
      hξ.pow_eq_one, one_pow, map_one, one_mul]
  let f := algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
  have hterm (i : Fin p) :
      1 / f (C (ξ ^ (i : ℕ)) * Y - 1) =
        f (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) / f (Y ^ p - 1) := by
    have hmul : f (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) *
        f (C (ξ ^ (i : ℕ)) * Y - 1) = f (Y ^ p - 1) := by rw [← map_mul, hgeom]
    rw [div_eq_div_iff (right_ne_zero_of_mul (hmul.symm ▸ hY)) hY, one_mul, hmul]
  have hsum_lhs : (∑ i : Fin p, 1 / f (C (ξ ^ (i : ℕ)) * Y - 1)) =
      (∑ i : Fin p, f (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) / f (Y ^ p - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_lhs, ← Finset.sum_div, ← map_sum]
  congr 1
  have hsum : (∑ i : Fin p, ∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) =
      (p : ℂ_[p]⟦X⟧) := by
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ Finset.range p, ∑ i : Fin p, (C (ξ ^ (i : ℕ)) * Y) ^ j) =
          ∑ j ∈ Finset.range p, C (∑ i : Fin p, (ξ ^ (i : ℕ)) ^ j) * Y ^ j :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [mul_pow, ← map_pow, ← Finset.sum_mul, ← map_sum]
      _ = ∑ j ∈ Finset.range p, (if j = 0 then (p : ℂ_[p]⟦X⟧) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsum_root :
            ∑ i : Fin p, (ξ ^ (i : ℕ)) ^ j = if p ∣ j then (p : ℂ_[p]) else 0 := by
          simpa only [← pow_mul, Nat.mul_comm] using hξ.sum_pow_pow_eq j
        rw [hsum_root]
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · simp [hj0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)]
      _ = (p : ℂ_[p]⟦X⟧) := by simp [hp_pos]
  rw [hsum, map_natCast]

private lemma psiSeries_mazurBernoulliQuotientSeries_of_val_eq_natCast
    {c : ℤ_[p]ˣ} {m : ℕ} (hm : 1 ≤ m) (hc : (c : ℤ_[p]) = m) :
    psiSeries p (mazurBernoulliQuotientSeries c) = mazurBernoulliQuotientSeries c := by
  let j : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hp : p.Prime := Fact.out
  have hcop : m.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (PadicInt.isUnit_natCast_iff.mp (hc ▸ c.isUnit))).symm
  let Q : Polynomial ℤ_[p] :=
    ∑ n ∈ Finset.range m, Polynomial.C (m.choose (n + 1) : ℤ_[p]) * Polynomial.X ^ n
  let P : Polynomial ℤ_[p] :=
    ∑ n ∈ Finset.range m, Polynomial.C (m.choose (n + 2) : ℤ_[p]) * Polynomial.X ^ n
  have hQ_coe : (Q : ℤ_[p]⟦X⟧) = mazurQuotientSeries c := by
    simpa only [Q, mazurQuotientSeries_def, hc, zero_add] using shiftedNatChoosePoly_coe m 0
  have hP_coe : (P : ℤ_[p]⟦X⟧) = mazurRemainderSeries c := by
    simpa only [P, mazurRemainderSeries_def, hc] using shiftedNatChoosePoly_coe m 1
  have hQ0 : IsUnit (Q.coeff 0) := by
    rw [← Polynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply, hQ_coe,
      constantCoeff_mazurQuotientSeries]
    exact c.isUnit
  have hQF : (Q : ℤ_[p]⟦X⟧) * mazurBernoulliQuotientSeries c = (P : ℤ_[p]⟦X⟧) := by
    rw [hQ_coe, hP_coe, mazurQuotientSeries_mul_mazurBernoulliQuotientSeries]
  have hXQ : Polynomial.X * Q = (1 + Polynomial.X) ^ m - 1 := by
    apply Polynomial.coe_injective
    push_cast
    rw [hQ_coe, mul_X_mazurQuotientSeries, hc, binomialSeries_nat]
  have hXP : Polynomial.X * P = Q - Polynomial.C (m : ℤ_[p]) := by
    apply Polynomial.coe_injective
    push_cast
    rw [hP_coe, hQ_coe, mul_X_mazurRemainderSeries, hc]
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  have havg :=
    hζ.mul_map_subst_psiSeries_eq_sum_div P Q hQ0 (mazurBernoulliQuotientSeries c) hQF
  set κ : ℤ_[p] →+* ℂ_[p]⟦X⟧ := C.comp j
  set ι : ℂ_[p]⟦X⟧ →+* FractionRing (ℂ_[p]⟦X⟧) :=
    algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
  have hYp : ι ((1 + X : ℂ_[p]⟦X⟧) ^ p - 1) ≠ 0 := by
    rw [← map_zero ι]
    exact (IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))).ne
      (one_add_X_pow_sub_one_ne_zero hp.one_lt.le)
  have hYmp : ι (((1 + X : ℂ_[p]⟦X⟧) ^ m) ^ p - 1) ≠ 0 := by
    rw [← pow_mul, ← map_zero ι]
    exact (IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))).ne
      (one_add_X_pow_sub_one_ne_zero (Nat.mul_pos hm hp.pos))
  have hterm (i : Fin p) :
      ι (P.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
          ι (Q.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) =
        1 / ι (C (ζ ^ (i : ℕ)) * (1 + X) - 1) -
          ι (C (m : ℂ_[p])) /
            ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) := by
    set T : ℂ_[p]⟦X⟧ := C (ζ ^ (i : ℕ)) * (1 + X) - 1
    have hTQ : T * Q.eval₂ κ T = C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1 := by
      have h := congrArg (Polynomial.eval₂ κ T) hXQ
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X] at h
      have h1T : 1 + T = C (ζ ^ (i : ℕ)) * (1 + X) := by simp [T]
      rw [h, h1T, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul]
    have hTP : T * P.eval₂ κ T = Q.eval₂ κ T - C (m : ℂ_[p]) := by
      simpa [κ, j, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C] using congrArg (Polynomial.eval₂ κ T) hXP
    have hTm_ne : ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) ≠ 0 := by
      have hgeom : (∑ k ∈ Finset.range p, (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m) ^ k) *
          (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) = ((1 + X) ^ m) ^ p - 1 := by
        rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
          (hζ.pow_of_coprime m hcop).pow_eq_one, one_pow, map_one, one_mul]
      have hmul : ι (∑ k ∈ Finset.range p, (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m) ^ k) *
          ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) = ι (((1 + X) ^ m) ^ p - 1) := by
        rw [← map_mul, hgeom]
      exact right_ne_zero_of_mul (hmul.symm ▸ hYmp)
    have hTQ_iota : ι T * ι (Q.eval₂ κ T) = ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) := by
      rw [← map_mul, hTQ]
    have hT_ne : ι T ≠ 0 := left_ne_zero_of_mul (hTQ_iota.symm ▸ hTm_ne)
    have hQ_ne : ι (Q.eval₂ κ T) ≠ 0 := right_ne_zero_of_mul (hTQ_iota.symm ▸ hTm_ne)
    have hTP_iota : ι T * ι (P.eval₂ κ T) = ι (Q.eval₂ κ T) - ι (C (m : ℂ_[p])) := by
      rw [← map_mul, hTP, map_sub]
    rw [← hTQ_iota, div_sub_div _ _ hT_ne (mul_ne_zero hT_ne hQ_ne),
      div_eq_div_iff hQ_ne (mul_ne_zero hT_ne (mul_ne_zero hT_ne hQ_ne))]
    calc
      ι (P.eval₂ κ T) * (ι T * (ι T * ι (Q.eval₂ κ T))) =
          (ι T * ι (P.eval₂ κ T)) * (ι T * ι (Q.eval₂ κ T)) := by ring
      _ = (ι (Q.eval₂ κ T) - ι (C (m : ℂ_[p]))) * (ι T * ι (Q.eval₂ κ T)) := by rw [hTP_iota]
      _ = (1 * (ι T * ι (Q.eval₂ κ T)) - ι T * ι (C (m : ℂ_[p]))) * ι (Q.eval₂ κ T) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, div_eq_mul_one_div (ι (C (m : ℂ_[p]))),
    ← Finset.mul_sum] at havg
  rw [sum_inv_root_mul_sub_one hζ (1 + X) hYp,
    sum_inv_root_mul_sub_one (hζ.pow_of_coprime m hcop) ((1 + X) ^ m) hYmp] at havg
  have hb : HasSubst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hF_rel := congrArg (fun S ↦ PowerSeries.map j (substAlgHom hb S))
    (mul_binomialSeries_sub_one_mazurBernoulliQuotientSeries c)
  have hC_sub : PowerSeries.map j ((C (m : ℤ_[p])).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1)) =
      C (m : ℂ_[p]) := by
    rw [← coe_substAlgHom hb, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, map_C, map_natCast]
  rw [hc, binomialSeries_nat] at hF_rel
  simp only [map_mul, map_sub, map_one, map_pow, map_add,
    coe_substAlgHom hb, subst_X hb, map_X, hC_sub] at hF_rel
  have h1X : (1 : ℂ_[p]⟦X⟧) + ((1 + X) ^ p - 1) = (1 + X) ^ p := by ring
  rw [h1X, ← pow_mul, mul_comm p m, pow_mul] at hF_rel
  have hF_iota :
      ι ((1 + X) ^ p - 1) * ι (((1 + X) ^ m) ^ p - 1) *
          ι (PowerSeries.map j ((mazurBernoulliQuotientSeries c).subst ((1 + X) ^ p - 1))) =
        ι (((1 + X) ^ m) ^ p - 1) - ι (C (m : ℂ_[p])) * ι ((1 + X) ^ p - 1) := by
    rw [← map_mul, ← map_mul, hF_rel, map_sub, map_mul]
  have hF_div :
      ι (PowerSeries.map j ((mazurBernoulliQuotientSeries c).subst ((1 + X) ^ p - 1))) =
        1 / ι ((1 + X) ^ p - 1) - ι (C (m : ℂ_[p])) / ι (((1 + X) ^ m) ^ p - 1) := by
    rw [div_sub_div _ _ hYp hYmp, eq_div_iff (mul_ne_zero hYp hYmp)]
    linear_combination hF_iota
  have havg2 :
      (p : FractionRing (ℂ_[p]⟦X⟧)) *
          ι (PowerSeries.map j
            ((psiSeries p (mazurBernoulliQuotientSeries c)).subst ((1 + X) ^ p - 1))) =
        (p : FractionRing (ℂ_[p]⟦X⟧)) *
          ι (PowerSeries.map j ((mazurBernoulliQuotientSeries c).subst ((1 + X) ^ p - 1))) := by
    rw [havg, hF_div]; ring
  have hp_ne : (p : FractionRing (ℂ_[p]⟦X⟧)) ≠ 0 := by
    intro hp0
    rw [← map_natCast ι, ← map_zero ι] at hp0
    have hp0' := IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) hp0
    have hp0'' : (p : ℂ_[p]) = 0 := by simpa using congrArg constantCoeff hp0'
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp0''
  have h2 := IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
    (mul_left_cancel₀ hp_ne havg2)
  have hj_inj : Function.Injective j :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp fun _ _ h ↦ PadicInt.coe_inj.mp h
  simpa only [psiSeries_phi] using congrArg (psiSeries p) (PowerSeries.map_injective j hj_inj h2)

private lemma continuous_mazurBernoulliQuotientSeries :
    Continuous (mazurBernoulliQuotientSeries (p := p)) := by
  have hval_inv : Continuous fun c : ℤ_[p]ˣ ↦ ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :=
    (PadicInt.continuous_inverse.comp Units.continuous_val).congr fun c ↦ Ring.inverse_unit c
  have hQ_coeff (d : ℕ) : Continuous fun c : ℤ_[p]ˣ ↦ coeff d (mazurQuotientSeries c) :=
    ((PadicInt.continuous_choose (d + 1)).comp Units.continuous_val).congr fun c ↦
      (coeff_mazurQuotientSeries c d).symm
  have hR_coeff (d : ℕ) : Continuous fun c : ℤ_[p]ˣ ↦ coeff d (mazurRemainderSeries c) :=
    ((PadicInt.continuous_choose (d + 2)).comp Units.continuous_val).congr fun c ↦
      (coeff_mazurRemainderSeries c d).symm
  have hinv_coeff : ∀ d, Continuous fun c : ℤ_[p]ˣ ↦
      coeff d (invOfUnit (mazurQuotientSeries c) c) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases eq_or_ne d 0 with rfl | hd
      · exact hval_inv.congr fun c ↦ by rw [coeff_invOfUnit, ite_eq_left rfl]
      · have hsum : Continuous fun c : ℤ_[p]ˣ ↦
            ∑ x ∈ Finset.antidiagonal d,
              if x.2 < d then
                coeff x.1 (mazurQuotientSeries c) *
                  coeff x.2 (invOfUnit (mazurQuotientSeries c) c)
              else 0 :=
          continuous_finsetSum _ fun x _ ↦ by
            split_ifs with hx
            · exact (hQ_coeff x.1).mul (ih x.2 hx)
            · exact continuous_const
        exact (hval_inv.neg.mul hsum).congr fun c ↦ by
          change -((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * _ = _; rw [coeff_invOfUnit, ite_eq_right hd]
  have heq (c : ℤ_[p]ˣ) :
      (↑(isUnit_mazurQuotientSeries c).unit⁻¹ : ℤ_[p]⟦X⟧) =
        invOfUnit (mazurQuotientSeries c) c :=
    (isUnit_mazurQuotientSeries c).mul_left_cancel <| by
      rw [IsUnit.mul_val_inv, mul_invOfUnit _ _ (constantCoeff_mazurQuotientSeries c)]
  refine continuous_iff_continuousAt.mpr fun c ↦
    (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun d ↦ ?_
  refine ((continuous_finsetSum (Finset.antidiagonal d) fun x _ ↦
    (hR_coeff x.1).mul (hinv_coeff x.2)).congr fun b ↦ ?_).continuousAt
  rw [mazurBernoulliQuotientSeries_def, heq, coeff_mul]; rfl

/-- Mazur's regularized Bernoulli series is fixed by Cartier's `ψ`-operator on `ℤ_[p]⟦X⟧`. -/
@[simp, grind =]
theorem psiSeries_mazurBernoulliQuotientSeries (c : ℤ_[p]ˣ) :
    psiSeries p (mazurBernoulliQuotientSeries c) = mazurBernoulliQuotientSeries c := by
  let u : ℕ → ℤ_[p]ˣ := fun n ↦
    have hpdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) - ((c : ℤ_[p]).appr (n + 1) : ℤ_[p]) :=
      (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (PadicInt.dvd_sub_appr (c : ℤ_[p]) (n + 1))
    have hu : IsUnit (((c : ℤ_[p]).appr (n + 1) : ℕ) : ℤ_[p]) := by
      by_contra hnu
      have hpa := PadicInt.not_isUnit_iff_dvd.mp hnu
      exact PadicInt.not_isUnit_iff_dvd.mpr (by simpa using dvd_add hpdvd hpa) c.isUnit
    hu.unit
  have hu_val (n : ℕ) : ((u n : ℤ_[p]) : ℤ_[p]) = ((c : ℤ_[p]).appr (n + 1) : ℤ_[p]) :=
    IsUnit.unit_spec _
  have hu_pos (n : ℕ) : 1 ≤ (c : ℤ_[p]).appr (n + 1) := by
    by_contra! h0
    have hval := hu_val n
    rw [show (c : ℤ_[p]).appr (n + 1) = 0 by omega, Nat.cast_zero] at hval
    exact (u n).ne_zero hval
  have htend : Filter.Tendsto u Filter.atTop (nhds c) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
    simpa [Function.comp_def, hu_val] using
      (PadicInt.tendsto_appr (c : ℤ_[p])).comp (Filter.tendsto_add_atTop_nat 1)
  have h1 : Filter.Tendsto (fun n ↦ psiSeries p (mazurBernoulliQuotientSeries (u n)))
      Filter.atTop (nhds (psiSeries p (mazurBernoulliQuotientSeries c))) :=
    (continuous_psiSeries.comp
      continuous_mazurBernoulliQuotientSeries).continuousAt.tendsto.comp htend
  have h2 : Filter.Tendsto (fun n ↦ mazurBernoulliQuotientSeries (u n)) Filter.atTop
      (nhds (mazurBernoulliQuotientSeries c)) :=
    continuous_mazurBernoulliQuotientSeries.continuousAt.tendsto.comp htend
  exact tendsto_nhds_unique (h1.congr fun n ↦
    psiSeries_mazurBernoulliQuotientSeries_of_val_eq_natCast (hu_pos n) (hu_val n)) h2

/-- Mazur's Bernoulli measure `μ_{1, c}` is fixed by Cartier's `ψ`-operator. -/
@[simp, grind =]
theorem psiMeasure_mazurBernoulliQuotientMeasure (c : ℤ_[p]ˣ) :
    AbstractMeasure.psiMeasure (mazurBernoulliQuotientMeasure c) =
      mazurBernoulliQuotientMeasure c := by
  apply AbstractMeasure.injective_amiceTransform
  rw [← psiSeries_amiceTransform, amiceTransform_mazurBernoulliQuotientMeasure,
    psiSeries_mazurBernoulliQuotientSeries]

/-- Evaluation of `phiMeasure μ` on `x^k` equals `p^k * μ(x^k)`. -/
theorem phiMeasure_ordinaryMoment (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    AbstractMeasure.phiMeasure μ (ContinuousMap.id ℤ_[p] ^ k) =
      (p : ℤ_[p]) ^ k * μ (ContinuousMap.id ℤ_[p] ^ k) := by
  rw [AbstractMeasure.phiMeasure_apply]
  have h : (ContinuousMap.id ℤ_[p] ^ k).comp (ContinuousMap.mulLeft (p : ℤ_[p])) =
      (p : ℤ_[p]) ^ k • (ContinuousMap.id ℤ_[p] ^ k) := by ext x; simp [mul_pow]
  rw [h, map_smul, smul_eq_mul]

/-- Evaluating `restrictUnits μ` on `unitsPowCharacter p k` equals evaluating
`unitRestriction μ` on `x^k`. -/
theorem restrictUnits_apply_unitsPowCharacter (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    AbstractMeasure.restrictUnits μ (PadicInt.unitsPowCharacter p k) =
      AbstractMeasure.unitRestriction μ (ContinuousMap.id ℤ_[p] ^ k) := by
  rw [← AbstractMeasure.map_unitsVal_restrictUnits, AbstractMeasure.map_apply]
  congr 1
  ext u
  simp

/-- Unit-restricted regularized Bernoulli measure
`μ_{1, c}^* = restrictUnits (inverseWeight μ_{1, c})` in `D(ℤ_[p]ˣ, ℤ_[p])`. -/
def siegelBernoulliNumeratorMeasure (c : ℤ_[p]ˣ) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  AbstractMeasure.restrictUnits (AbstractMeasure.inverseWeight (mazurBernoulliQuotientMeasure c))

/-- Definitional unfolding of `SiegelEisenstein.siegelBernoulliNumeratorMeasure`. -/
theorem siegelBernoulliNumeratorMeasure_def (c : ℤ_[p]ˣ) :
    siegelBernoulliNumeratorMeasure c =
      AbstractMeasure.restrictUnits
        (AbstractMeasure.inverseWeight (mazurBernoulliQuotientMeasure c)) :=
  (rfl)

/-- Evaluating `restrictUnits (inverseWeight μ)` on `unitsPowCharacter p k` (`1 ≤ k`) shifts the
exponent down by `1`. -/
theorem restrictUnits_inverseWeight_apply_unitsPowCharacter
    (μ : D(ℤ_[p], ℤ_[p])) {k : ℕ} (hk : 1 ≤ k) :
    AbstractMeasure.restrictUnits (AbstractMeasure.inverseWeight μ)
        (PadicInt.unitsPowCharacter p k) =
      AbstractMeasure.restrictUnits μ (PadicInt.unitsPowCharacter p (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.add_sub_cancel, restrictUnits_apply_unitsPowCharacter,
    restrictUnits_apply_unitsPowCharacter]
  have h1 : AbstractMeasure.unitRestriction (AbstractMeasure.inverseWeight μ) =
      AbstractMeasure.inverseWeight μ :=
    (AbstractMeasure.unitRestriction_eq_self_iff_restrictMultiples_eq_zero _).mpr
      (AbstractMeasure.restrictMultiples_inverseWeight μ)
  rw [h1, AbstractMeasure.inverseWeight_apply, AbstractMeasure.unitRestriction_apply]
  congr 1
  ext x
  by_cases hx : (p : ℤ_[p]) ∣ x
  · simp [hx]
  · lift x to ℤ_[p]ˣ using not_not.mp (mt PadicInt.not_isUnit_iff_dvd.mp hx)
    simp [hx, pow_succ', ← mul_assoc]

/-- Evaluation of `siegelBernoulliNumeratorMeasure c` on `PadicInt.unitsPowCharacter p k` (`1 ≤ k`)
yields `(c^k - 1) (1 - p^(k - 1)) (-B_k / k)` in `ℚ_[p]`. -/
theorem siegelBernoulliNumeratorMeasure_apply_unitsPowCharacter
    (c : ℤ_[p]ˣ) {k : ℕ} (hk : 1 ≤ k) :
    (siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k) : ℚ_[p]) =
      (((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k - 1)) *
        (-(bernoulli k : ℚ_[p]) / k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [siegelBernoulliNumeratorMeasure_def, restrictUnits_inverseWeight_apply_unitsPowCharacter _ hk,
    Nat.add_sub_cancel, restrictUnits_apply_unitsPowCharacter]
  have hunit :
      AbstractMeasure.unitRestriction (mazurBernoulliQuotientMeasure c) =
        mazurBernoulliQuotientMeasure c -
          AbstractMeasure.phiMeasure (mazurBernoulliQuotientMeasure c) := by
    rw [AbstractMeasure.unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      psiMeasure_mazurBernoulliQuotientMeasure]
  have hsub :
      (mazurBernoulliQuotientMeasure c -
          AbstractMeasure.phiMeasure (mazurBernoulliQuotientMeasure c))
          (ContinuousMap.id ℤ_[p] ^ m) =
        mazurBernoulliQuotientMeasure c (ContinuousMap.id ℤ_[p] ^ m) -
          AbstractMeasure.phiMeasure (mazurBernoulliQuotientMeasure c)
            (ContinuousMap.id ℤ_[p] ^ m) := by
    simp [← AbstractMeasure.coe_toCLMEquiv]
  rw [hunit, hsub, phiMeasure_ordinaryMoment]
  push_cast
  rw [mazurBernoulliQuotientMeasure_ordinaryMoment]
  ring

/-- `p`-adic Kummer congruence for `siegelBernoulliNumeratorMeasure c`. -/
theorem siegelBernoulliNumeratorMeasure_kummer (c : ℤ_[p]ˣ) {m k k' : ℕ}
    (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k) -
        siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k') :=
  padicMeasure_kummer_congruence (siegelBernoulliNumeratorMeasure c) hmod

/-- Whenever `(p - 1) ∤ k`, there exists a `p`-adic unit `c : ℤ_[p]ˣ` such that
`c^k - 1` is also a `p`-adic unit. -/
theorem exists_padicUnit_pow_sub_one_isUnit {k : ℕ} (hk_ndvd : ¬ (p - 1) ∣ k) :
    ∃ c : ℤ_[p]ˣ, IsUnit ((c : ℤ_[p]) ^ k - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgk : g ^ k ≠ 1 := by
    intro h
    exact hk_ndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h)
  let a : ℕ := (g : ZMod p).val
  have ha_zmod : (a : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have ha_ndvd : ¬ p ∣ a := by
    intro hpa
    have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
    rw [ha_zmod] at h0
    exact g.ne_zero h0
  let c : ℤ_[p]ˣ := PadicInt.natUnitOfNotDvd p a ha_ndvd
  refine ⟨c, ?_⟩
  by_contra hnu
  have hpdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) ^ k - 1 := PadicInt.not_isUnit_iff_dvd.mp hnu
  have hc_val : (c : ℤ_[p]) = (a : ℤ_[p]) := PadicInt.val_natUnitOfNotDvd a ha_ndvd
  rw [hc_val, ← Nat.cast_pow] at hpdvd
  have hpdvd_z : (p : ℤ) ∣ ((a ^ k : ℕ) : ℤ) - 1 := by
    have hpdvd' : (p : ℤ_[p]) ^ 1 ∣ ((((a ^ k : ℕ) : ℤ) - 1 : ℤ) : ℤ_[p]) := by
      simpa only [pow_one, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hpdvd
    simpa only [pow_one] using (PadicInt.pow_p_dvd_int_iff 1 ((((a ^ k : ℕ) : ℤ) - 1))).mp hpdvd'
  have hmodp : ((a ^ k : ℕ) : ZMod p) = 1 := by
    have h0 : ((((a ^ k : ℕ) : ℤ) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdvd_z
    push_cast at h0
    have h1 : ((a : ZMod p) ^ k) = 1 := sub_eq_zero.mp h0
    simpa only [Nat.cast_pow] using h1
  apply hgk
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha_zmod, ← Nat.cast_pow]
  exact hmodp

/-- Integrality of the Euler-removed Bernoulli value `(1 - p^(k - 1)) (-B_k / k)` whenever
`k ≥ 1` and `(p - 1) ∤ k`. -/
theorem norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one {k : ℕ} (hk : 1 ≤ k)
    (hk_ndvd : ¬ (p - 1) ∣ k) :
    ‖(1 - (p : ℚ_[p]) ^ (k - 1)) * (-(bernoulli k : ℚ_[p]) / k)‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_padicUnit_pow_sub_one_isUnit (p := p) hk_ndvd
  have hnorm_unit : ‖(((c : ℤ_[p]) ^ k - 1 : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp hc
  have heval := siegelBernoulliNumeratorMeasure_apply_unitsPowCharacter c hk
  have hle : ‖(siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k) : ℚ_[p])‖ ≤
      1 :=
    (siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k)).norm_le_one
  rw [heval, mul_assoc, norm_mul] at hle
  have hunit_q : ‖((c : ℤ_[p]) : ℚ_[p]) ^ k - 1‖ = 1 := by
    simpa only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one] using hnorm_unit
  rwa [hunit_q, one_mul] at hle

/-- Classical Kummer congruence for `L_p(1 - k) = (1 - p^(k - 1)) (-B_k / k)` in `ℤ_[p]`
derived directly from `siegelBernoulliNumeratorMeasure`. -/
theorem padicInt_kummer_bernoulli_congruence {m k k' : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hk' : 1 ≤ k') (hk_ndvd : ¬ (p - 1) ∣ k) (hmod : k ≡ k' [MOD (p ^ m).totient]) :
    (p : ℤ_[p]) ^ m ∣
      Padic.lift ((1 - (p : ℚ_[p]) ^ (k - 1)) * (-(bernoulli k : ℚ_[p]) / (k : ℚ_[p])))
          (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one hk hk_ndvd) -
        Padic.lift ((1 - (p : ℚ_[p]) ^ (k' - 1)) * (-(bernoulli k' : ℚ_[p]) / (k' : ℚ_[p])))
          (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one hk' (by
            have htot_dvd : p - 1 ∣ (p ^ m).totient := by
              rw [Nat.totient_prime_pow Fact.out hm]
              exact dvd_mul_left _ _
            intro hdvd
            exact hk_ndvd (hmod.symm.dvd_iff htot_dvd |>.mp hdvd))) := by
  have htot_dvd : p - 1 ∣ (p ^ m).totient := by
    rw [Nat.totient_prime_pow Fact.out hm]
    exact dvd_mul_left _ _
  have hk'_ndvd : ¬ (p - 1) ∣ k' := fun hdvd ↦
    hk_ndvd ((hmod.symm.dvd_iff htot_dvd).mp hdvd)
  obtain ⟨c, hc⟩ := exists_padicUnit_pow_sub_one_isUnit (p := p) hk_ndvd
  set z : ℤ_[p] :=
    Padic.lift ((1 - (p : ℚ_[p]) ^ (k - 1)) * (-(bernoulli k : ℚ_[p]) / (k : ℚ_[p])))
      (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one hk hk_ndvd)
  set z' : ℤ_[p] :=
    Padic.lift ((1 - (p : ℚ_[p]) ^ (k' - 1)) * (-(bernoulli k' : ℚ_[p]) / (k' : ℚ_[p])))
      (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one hk' hk'_ndvd)
  have hlhs : siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k) =
      ((c : ℤ_[p]) ^ k - 1) * z := by
    apply PadicInt.coe_inj.mp
    push_cast [z, PadicInt.coe_lift]
    rw [siegelBernoulliNumeratorMeasure_apply_unitsPowCharacter c hk]
    ring
  have hrhs : siegelBernoulliNumeratorMeasure c (PadicInt.unitsPowCharacter p k') =
      ((c : ℤ_[p]) ^ k' - 1) * z' := by
    apply PadicInt.coe_inj.mp
    push_cast [z', PadicInt.coe_lift]
    rw [siegelBernoulliNumeratorMeasure_apply_unitsPowCharacter c hk']
    ring
  have hmeas := siegelBernoulliNumeratorMeasure_kummer c hmod
  rw [hlhs, hrhs] at hmeas
  have hpow := (padicInt_unit_pow_sub_pow_dvd hmod c).mul_right z'
  have hid : ((c : ℤ_[p]) ^ k - 1) * (z - z') =
      (((c : ℤ_[p]) ^ k - 1) * z - ((c : ℤ_[p]) ^ k' - 1) * z') -
        ((c : ℤ_[p]) ^ k - (c : ℤ_[p]) ^ k') * z' := by ring
  have hdvd_prod : (p : ℤ_[p]) ^ m ∣ ((c : ℤ_[p]) ^ k - 1) * (z - z') := by
    rw [hid]
    exact dvd_sub hmeas hpow
  obtain ⟨w, hw⟩ := hdvd_prod
  obtain ⟨u, hu⟩ := hc
  refine ⟨u⁻¹ * w, ?_⟩
  calc
    z - z' = (u⁻¹ : ℤ_[p]ˣ) * (((c : ℤ_[p]) ^ k - 1) * (z - z')) := by
      rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = (u⁻¹ : ℤ_[p]ˣ) * ((p : ℤ_[p]) ^ m * w) := by rw [hw]
    _ = (p : ℤ_[p]) ^ m * ((u⁻¹ : ℤ_[p]ˣ) * w) := by ring

end MazurBernoulli

/-- Concrete non-degenerate Kummer witness at `p = 5`, `k = 2`, `k' = 22`:
`(1 - 5^(2 - 1)) (-B_2 / 2) = 1 / 3` satisfies `5^2 ∣ L_5(-1) - L_5(-21)`. -/
theorem padicInt_kummer_bernoulli_five_witness {p : ℕ} [Fact p.Prime] (hp : p = 5) :
    (1 - (p : ℚ_[p]) ^ (2 - 1)) * (-(bernoulli 2 : ℚ_[p]) / 2) = (1 / 3 : ℚ_[p]) ∧
      (p : ℤ_[p]) ^ 2 ∣
        Padic.lift ((1 - (p : ℚ_[p]) ^ (2 - 1)) * (-(bernoulli 2 : ℚ_[p]) / (2 : ℚ_[p])))
            (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one (by omega)
              (by subst hp; decide)) -
          Padic.lift ((1 - (p : ℚ_[p]) ^ (22 - 1)) * (-(bernoulli 22 : ℚ_[p]) / (22 : ℚ_[p])))
            (norm_one_sub_p_pow_mul_neg_bernoulli_div_le_one (by omega)
              (by subst hp; decide)) := by
  subst hp
  refine ⟨?_, padicInt_kummer_bernoulli_congruence (by omega) (by omega) (by omega)
    (by decide) (by decide)⟩
  rw [bernoulli_two]
  norm_num

end SiegelEisenstein
