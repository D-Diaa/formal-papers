/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.FerreroWashingtonBound
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Mazur–Wiles Iwasawa Main-Conjecture Equality and Generalized Bernoulli Valuations

1. **Kubota–Leopoldt odd-weight $1 + 2 e$ interpolation & Washington Theorem 7.10**: branch
   periodicity mod $(p - 1)/2$, $L_p(-2 e, \chi \omega_p^{1 + 2 e}) = (1 - \chi(p) p^{2 e})
   (-B_{1 + 2 e, \chi} / (1 + 2 e))$, unit Euler factor ($e \ge 1$), and interpolation of
   `kubotaLeopoldtIwasawaSeries`.
2. **Mazur–Wiles Main Conjecture & Bernoulli-twist length identity**:
   `iwasawaMainConjecture_charIdeal_eq_kubotaLeopoldt`, its upper-divisibility dual, coupling with
   `CyclotomicTowerControlBundle`, and `bernoulli_twist_valuation_eq_iwasawaLength`.
3. **Closed `0`-binder witnesses (nontrivial 2-branch `Fin 2` instantiation at $p = 5$, $\chi_4$)
   and five drop-one sharpness counterexamples**.

## References

* B. Ferrero and L. C. Washington, Ann. of Math. (2) **109** (1979), 377–395, MR0528968.
* B. Mazur and A. Wiles, Invent. Math. **76** (1984), 179–330, MR0742853; A. Wiles, Ann. of Math.
  (2) **131** (1990), 493–540, MR1053488; L. C. Washington, GTM **83**, ISBN 978-0-387-94762-4.
-/

public section

noncomputable section

open IsLocalRing Iwasawa Iwasawa.DigitMuVanishing NumberField PadicComplex PowerSeries
  PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
  PaperLib.Iwasawa.PlusShaGrowth.MuBase PaperLib.Iwasawa.PlusShaGrowth.MuVanishing
open scoped BigOperators NumberField Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

/-! ### 1. Kubota–Leopoldt Odd-Weight $1 + 2 e$ Interpolation and Washington Theorem 7.10 -/

section KubotaLeopoldtOddWeight

/-- Canonical ring embedding $\mathbb{Z}_p \hookrightarrow \mathbb{C}_p$. -/
@[expose] def padicIntToComplexHom (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

/-- Evaluation formula for `padicIntToComplexHom`. -/
@[simp] theorem padicIntToComplexHom_apply (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    padicIntToComplexHom p z = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := rfl

private lemma padicIntToComplexHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (padicIntToComplexHom p) :=
  (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective

/-- Odd-weight Teichmüller twist $\chi \omega_p^{1 + 2 e}$ of modulus
$N \cdot \mathrm{teichmullerConductor}(p)$. -/
@[expose] def oddWeightTeichmullerTwist (p : ℕ) [Fact p.Prime] {N : ℕ}
    (χ : DirichletCharacter ℂ_[p] N) (e : ℕ) :
    DirichletCharacter ℂ_[p] (N * teichmullerConductor p) :=
  DirichletCharacter.changeLevel (dvd_mul_right N (teichmullerConductor p)) χ *
    DirichletCharacter.changeLevel (dvd_mul_left (teichmullerConductor p) N)
      (teichmullerPow p (1 + 2 * (e : ℤ)))

/-- **Single-branch Teichmüller periodicity**: for odd $p \ne 2$, $\chi \omega_p^{1 + 2 e}$
depends only on $e \bmod (p - 1) / 2$. -/
theorem oddWeightTeichmullerTwist_eq_of_modEq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {N : ℕ} (χ : DirichletCharacter ℂ_[p] N) {e₁ e₂ : ℕ} (hmod : e₁ ≡ e₂ [MOD (p - 1) / 2]) :
    oddWeightTeichmullerTwist p χ e₁ = oddWeightTeichmullerTwist p χ e₂ := by
  have hφ : Nat.totient (teichmullerConductor p) = p - 1 := by
    rw [teichmullerConductor_of_ne_two hp2, Nat.totient_prime hp.out]
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by rcases hp.out.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
  have hmodZ : (1 + 2 * (e₁ : ℤ)) % (Nat.totient (teichmullerConductor p) : ℤ) =
      (1 + 2 * (e₂ : ℤ)) % (Nat.totient (teichmullerConductor p) : ℤ) := by
    rw [hφ]
    exact_mod_cast (h2m ▸ (hmod.mul_left' 2).add_left 1 : 1 + 2 * e₁ ≡ 1 + 2 * e₂ [MOD p - 1])
  simp only [oddWeightTeichmullerTwist, teichmullerPow_def, hmodZ]

private lemma changeLevel_neg_one {R : Type*} [CommRing R] {n m : ℕ}
    (hm : n ∣ m) (χ : DirichletCharacter R n) :
    DirichletCharacter.changeLevel hm χ (-1 : ZMod m) = χ (-1 : ZMod n) := by
  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) hm
    (IsCoprime.neg_left isCoprime_one_left)

private lemma oddWeightTeichmullerTwist_neg_one (p : ℕ) [Fact p.Prime] {N : ℕ}
    (χ : DirichletCharacter ℂ_[p] N) (e : ℕ) :
    oddWeightTeichmullerTwist p χ e (-1) = -χ (-1) := by
  rw [oddWeightTeichmullerTwist, MulChar.mul_apply, changeLevel_neg_one, changeLevel_neg_one,
    (teichmullerPow_odd_iff (p := p) (1 + 2 * (e : ℤ))).mpr ⟨(e : ℤ), by ring⟩]; ring

/-- For an odd $\chi$, every odd-weight twist $\chi \omega_p^{1 + 2 e}$ is even. -/
theorem oddWeightTeichmullerTwist_even_of_odd (p : ℕ) [Fact p.Prime] {N : ℕ}
    {χ : DirichletCharacter ℂ_[p] N} (hχ : χ.Odd) (e : ℕ) :
    (oddWeightTeichmullerTwist p χ e).Even := by
  rw [DirichletCharacter.Even, oddWeightTeichmullerTwist_neg_one, hχ]; ring

/-- For an even $\chi$, every odd-weight twist $\chi \omega_p^{1 + 2 e}$ is odd. -/
theorem oddWeightTeichmullerTwist_odd_of_even (p : ℕ) [Fact p.Prime] {N : ℕ}
    {χ : DirichletCharacter ℂ_[p] N} (hχ : χ.Even) (e : ℕ) :
    (oddWeightTeichmullerTwist p χ e).Odd := by
  rw [DirichletCharacter.Odd, oddWeightTeichmullerTwist_neg_one, hχ]

private lemma oddWeightTeichmullerTwist_mul_inv_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {N : ℕ} (χ : DirichletCharacter ℂ_[p] N) (e a : ℕ) (ha : ¬ p ∣ a) :
    oddWeightTeichmullerTwist p χ e (a : ZMod (N * teichmullerConductor p)) *
        (teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)))⁻¹ ^ (2 * e + 1) =
      χ (a : ZMod N) := by
  have hq : teichmullerConductor p = p := teichmullerConductor_of_ne_two hp2
  by_cases hcopN : Nat.Coprime a N
  · have hcop_q : Nat.Coprime a (teichmullerConductor p) :=
      hq.symm ▸ (hp.out.coprime_iff_not_dvd.mpr ha).symm
    have hcop_m := Nat.isCoprime_iff_coprime.mpr (hcopN.mul_right hcop_q)
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) (dvd_mul_right _ _) hcop_m
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd'
      (χ := teichmullerPow p (1 + 2 * (e : ℤ))) (dvd_mul_left _ _) hcop_m
    have h3 := teichmullerPow_apply_intCast (p := p) (1 + 2 * (e : ℤ))
      (fun hd ↦ ha (Int.ofNat_dvd.mp hd))
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a (teichmullerConductor p)).mpr hcop_q
    have hω_ne : teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) ≠ 0 :=
      hu ▸ MulChar.coe_toUnitHom (teichmullerDirichletChar p) u ▸ Units.ne_zero _
    rw [oddWeightTeichmullerTwist, MulChar.mul_apply]; simp only [Int.cast_natCast] at h1 h2 h3
    rw [h1, h2, h3, show (1 + 2 * (e : ℤ)) = ((2 * e + 1 : ℕ) : ℤ) by omega, zpow_natCast,
      mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, mul_one]
  · rw [MulChar.map_nonunit _ (by
        rw [ZMod.isUnit_iff_coprime]; exact fun hc ↦ hcopN hc.coprime_mul_right_right),
      zero_mul, MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]

private lemma sum_Icc_eq_generalizedBernoulli {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ_[p] N) (k : ℕ) (hk : 1 ≤ k) :
    (N : ℂ_[p]) ^ (k - 1) * ∑ a ∈ Finset.Icc 1 N, χ (a : ZMod N) *
        (((Polynomial.bernoulli k).eval ((a : ℚ) / (N : ℚ)) : ℚ) : ℂ_[p]) =
      χ.generalizedBernoulli k := by
  rw [DirichletCharacter.generalizedBernoulli_def, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
    zpow_natCast, map_pow, map_natCast]; congr 1
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      rw [Finset.mem_Icc] at ha₁ ha₂
      have hmod : a₁ % N = a₂ % N := by simpa [ZMod.val_natCast] using congrArg ZMod.val heq
      by_cases h1 : a₁ = N
      · subst h1; rw [Nat.mod_self] at hmod
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod.symm); omega
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne ha₁.2 h1)] at hmod
        by_cases h2 : a₂ = N
        · subst h2; rw [Nat.mod_self] at hmod; omega
        · rwa [Nat.mod_eq_of_lt (lt_of_le_of_ne ha₂.2 h2)] at hmod)
    (fun b _ ↦ by
      by_cases hb : b = 0
      · exact ⟨N, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (NeZero.ne N), le_rfl⟩,
          hb ▸ ZMod.natCast_self N⟩
      · exact ⟨b.val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦
          hb ((ZMod.val_eq_zero b).mp h0), b.val_lt.le⟩, ZMod.natCast_zmod_val b⟩)
    (fun a ha ↦ by
      rw [Finset.mem_Icc] at ha; by_cases hN : a = N
      · subst hN; simp
      · have hne0 : (a : ZMod N) ≠ 0 := fun h0 ↦ by
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a N).mp h0); omega
        simp [hne0, ZMod.val_natCast_of_lt (lt_of_le_of_ne ha.2 hN)])

private lemma sum_Icc_mul_bij {α : Type*} [AddCommMonoid α] {N m : ℕ} (hN : N ≠ 0) (f : ℕ → α) :
    (∑ a ∈ Finset.Icc 1 (N * m), f a) =
      ∑ b ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range m, f (b + r * N) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun a _ ↦ ((a - 1) % N + 1, (a - 1) / N))
    (fun a ha ↦ by
      rw [Finset.mem_Icc] at ha; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨Nat.succ_pos _, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩,
        (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hN)).mpr (by rw [Nat.mul_comm]; omega)⟩)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      rw [Finset.mem_Icc] at ha₁ ha₂
      have hm : (a₁ - 1) % N = (a₂ - 1) % N := by have := congrArg Prod.fst heq; omega
      have hd : (a₁ - 1) / N = (a₂ - 1) / N := congrArg Prod.snd heq
      have h1 := Nat.div_add_mod (a₁ - 1) N; have h2 := Nat.div_add_mod (a₂ - 1) N
      rw [hd, hm] at h1; omega)
    (fun ⟨b, r⟩ hbr ↦ by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hbr
      refine ⟨b + r * N, Finset.mem_Icc.mpr ⟨by omega, by
        have := Nat.mul_le_mul_right N hbr.2; nlinarith⟩, ?_⟩
      have hsub : b + r * N - 1 = (b - 1) + N * r := by rw [Nat.mul_comm r N]; omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b - 1 < N),
        Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hN),
        Nat.div_eq_of_lt (by omega : b - 1 < N), zero_add]; exact Prod.ext (by omega) rfl)
    (fun a ha ↦ by
      rw [Finset.mem_Icc] at ha; have := Nat.div_add_mod (a - 1) N; rw [Nat.mul_comm N] at this
      rw [show (a - 1) % N + 1 + (a - 1) / N * N = a by omega])

private lemma sum_Icc_filter_dvd_bij {α : Type*} [AddCommMonoid α] {M p : ℕ} (hp : 0 < p)
    (f : ℕ → α) : (∑ a ∈ (Finset.Icc 1 (M * p)).filter (fun a ↦ p ∣ a), f a) =
      ∑ b ∈ Finset.Icc 1 M, f (p * b) := Finset.sum_bij (fun a _ ↦ a / p)
  (fun a ha ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at ha; obtain ⟨b, rfl⟩ := ha.2
    rw [Nat.mul_div_cancel_left b hp, Finset.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩)
  (fun a₁ ha₁ a₂ ha₂ heq ↦ by
    obtain ⟨b₁, rfl⟩ := (Finset.mem_filter.mp ha₁).2
    obtain ⟨b₂, rfl⟩ := (Finset.mem_filter.mp ha₂).2
    rw [Nat.mul_div_cancel_left b₁ hp, Nat.mul_div_cancel_left b₂ hp] at heq; rw [heq])
  (fun b hb ↦ by
    rw [Finset.mem_Icc] at hb; exact ⟨p * b, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, dvd_mul_right p b⟩,
      Nat.mul_div_cancel_left b hp⟩)
  (fun a ha ↦ congrArg f (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm)

/-- **Kubota–Leopoldt Odd-Weight $1 + 2 e$ Interpolation Theorem** (Washington, Theorem 5.11):
$L_p(-2 e, \chi \omega_p^{1 + 2 e}) = (1 - \chi(p) p^{2 e})(-B_{1 + 2 e, \chi} / (1 + 2 e))$. -/
theorem padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ_[p] N) (e : ℕ) :
    PadicComplex.padicLFunction p (oddWeightTeichmullerTwist p χ e) (-(2 * e : ℂ_[p])) =
      (1 - χ (p : ZMod N) * (p : ℂ_[p]) ^ (2 * e)) *
        (-((1 + 2 * e : ℕ) : ℂ_[p])⁻¹ * χ.generalizedBernoulli (1 + 2 * e)) := by
  have hq := teichmullerConductor_of_ne_two hp2; have hN0 : N ≠ 0 := NeZero.ne N
  have hp0 : p ≠ 0 := hp.out.ne_zero; have hF0 : N * p ≠ 0 := mul_ne_zero hN0 hp0
  have _ : NeZero (N * teichmullerConductor p) := ⟨hq.symm ▸ hF0⟩
  rw [show (-(2 * e : ℂ_[p])) = 1 - ((2 * e + 1 : ℕ) : ℂ_[p]) by push_cast; ring,
    PadicComplex.padicLFunction_one_sub_natCast_succ (p := p) (oddWeightTeichmullerTwist p χ e)
      (F := N * p) (hq.symm ▸ dvd_mul_left p N) (hq.symm ▸ dvd_refl (N * p)) hF0 (2 * e)]
  let B (y : ℚ) : ℚ := (Polynomial.bernoulli (2 * e + 1)).eval y
  set g : ℕ → ℂ_[p] := fun a ↦ χ (a : ZMod N) * (B ((a : ℚ) / ((N * p : ℕ) : ℚ)) : ℂ_[p])
  rw [Finset.sum_congr rfl fun a ha ↦ by
      rw [oddWeightTeichmullerTwist_mul_inv_eq hp2 χ e a (Finset.mem_filter.mp ha).2]]
  have hsplit := eq_sub_of_add_eq'
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N * p)) (fun a ↦ p ∣ a) g)
  have hfull : ((N * p : ℕ) : ℂ_[p]) ^ (2 * e) * (∑ a ∈ Finset.Icc 1 (N * p), g a) =
      χ.generalizedBernoulli (2 * e + 1) := by
    rw [sum_Icc_mul_bij hN0 g, ← sum_Icc_eq_generalizedBernoulli χ (2 * e + 1) (by omega),
      show 2 * e + 1 - 1 = 2 * e from rfl, Nat.cast_mul, mul_pow, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hterm : ∀ r : ℕ, g (b + r * N) =
        χ (b : ZMod N) * (B (((b : ℚ) / (N : ℚ) + (r : ℚ)) / (p : ℚ)) : ℂ_[p]) := fun r ↦ by
      dsimp only [g, B]; rw [show ((b + r * N : ℕ) : ZMod N) = (b : ZMod N) by simp,
        show ((b + r * N : ℕ) : ℚ) / ((N * p : ℕ) : ℚ) =
          ((b : ℚ) / (N : ℚ) + (r : ℚ)) / (p : ℚ) by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hN0, Nat.cast_ne_zero.mpr hp0]]
    simp_rw [hterm, ← Finset.mul_sum]
    have hBmul := PadicComplex.bernoulli_mul_eq (2 * e + 1) p hp.out.pos ((b : ℚ) / (N : ℚ))
    have hBmul' : (p : ℚ) ^ (2 * e) * ∑ r ∈ Finset.range p,
        B (((b : ℚ) / (N : ℚ) + (r : ℚ)) / (p : ℚ)) = B ((b : ℚ) / (N : ℚ)) := by
      rw [pow_succ, mul_assoc] at hBmul
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp0) (by linarith)
    have hBc := congrArg (algebraMap ℚ ℂ_[p]) hBmul'
    simp only [map_mul, map_pow, map_natCast, map_sum, eq_ratCast] at hBc; rw [mul_left_comm, hBc]
  have hmult : ((N * p : ℕ) : ℂ_[p]) ^ (2 * e) *
        (∑ a ∈ (Finset.Icc 1 (N * p)).filter (fun a ↦ p ∣ a), g a) =
      χ (p : ZMod N) * (p : ℂ_[p]) ^ (2 * e) * χ.generalizedBernoulli (2 * e + 1) := by
    rw [sum_Icc_filter_dvd_bij hp.out.pos g,
      ← sum_Icc_eq_generalizedBernoulli χ (2 * e + 1) (by omega),
      show 2 * e + 1 - 1 = 2 * e from rfl]
    have hterm : ∀ b : ℕ, g (p * b) =
        χ (p : ZMod N) * (χ (b : ZMod N) * (B ((b : ℚ) / (N : ℚ)) : ℂ_[p])) := fun b ↦ by
      dsimp only [g, B]; rw [Nat.cast_mul, map_mul, show ((p * b : ℕ) : ℚ) / ((N * p : ℕ) : ℚ) =
        (b : ℚ) / (N : ℚ) by push_cast; rw [mul_comm (N : ℚ),
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp0)], mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, Nat.cast_mul, mul_pow]; ring
  rw [hsplit, mul_assoc, mul_sub, hfull, hmult, show 2 * e + 1 = 1 + 2 * e by omega]; ring

/-- **Euler factor unit lemma**: when $(p : \mathcal{O}) \in \mathfrak{m}_{\mathcal{O}}$ and
$e \ge 1$, $1 - c p^{2 e} \in \mathcal{O}^\times$. -/
theorem isUnit_eulerFactor_oddWeight {p : ℕ} {O : Type*} [CommRing O] [IsLocalRing O]
    (hp : (p : O) ∈ maximalIdeal O) (c : O) {e : ℕ} (he : 1 ≤ e) :
    IsUnit (1 - c * (p : O) ^ (2 * e)) := by
  exact IsLocalRing.notMem_maximalIdeal.mp fun hsub ↦
    (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one)
      (sub_add_cancel (1 : O) _ ▸ (maximalIdeal O).add_mem hsub
        (by rw [show 2 * e = (2 * e - 1) + 1 by omega, pow_succ]
            exact (maximalIdeal O).mul_mem_left c ((maximalIdeal O).mul_mem_left _ hp)))

/-- Standalone Kubota–Leopoldt odd-weight $1 + 2 e$ interpolation predicate at
$X = u^{1 + 2 e} - 1$ (Washington §15.4: $G_\theta(u^{1 - s} - 1) = L_p(s, \theta)$). -/
@[expose] def InterpolatesKubotaLeopoldtOddWeight (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (ι : O →+* ℂ_[p]) (u : principalUnits O)
    {N : ℕ} (χ : DirichletCharacter ℂ_[p] N) (e : ℕ) (G : O⟦X⟧) : Prop :=
  ι (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (1 + 2 * e : ℤ))) G) =
    PadicComplex.padicLFunction p (oddWeightTeichmullerTwist p χ e) (-(2 * e : ℂ_[p]))

private lemma exists_bernoulli_poly_approx_bound {p : ℕ} [Fact p.Prime] (k : ℕ) (x : ℚ) :
    ∃ C : ℝ, ∀ m : ℕ, m ≠ 0 → ‖(((∑ r ∈ Finset.range m, (x + (r : ℚ)) ^ k) / (m : ℚ) -
        (Polynomial.bernoulli k).eval x : ℚ) : ℂ_[p])‖ ≤ C * ‖(m : ℂ_[p])‖ := by
  let B (j : ℕ) (y : ℚ) : ℚ := (Polynomial.bernoulli j).eval y
  have htele : ∀ m : ℕ, ((k + 1 : ℕ) : ℚ) * (∑ r ∈ Finset.range m, (x + (r : ℚ)) ^ k) =
      B (k + 1) (x + (m : ℚ)) - B (k + 1) x := fun m ↦ by induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show x + (((m + 1 : ℕ) : ℚ)) = 1 + (x + m) by
        push_cast; ring, show B (k + 1) (1 + (x + m)) = (Polynomial.bernoulli (k + 1)).eval _ from
        rfl, Polynomial.bernoulli_eval_one_add]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  set Q : ℚ[X] := (Polynomial.bernoulli (k + 1)).comp (Polynomial.C x + Polynomial.X)
  set N : ℕ := max 2 (Q.natDegree + 1)
  have hQ0 : Q.coeff 0 = B (k + 1) x := by
    simp [Q, B, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  have hQ1 : Q.coeff 1 = ((k + 1 : ℕ) : ℚ) * B k x := by
    rw [show Q.coeff 1 = (Polynomial.derivative Q).eval 0 by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp,
      Polynomial.derivative_comp, Polynomial.derivative_bernoulli_add_one]
    simp [B, Polynomial.eval_comp]
  refine ⟨‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ *
    ∑ j ∈ Finset.range (N - 2), ‖((Q.coeff (j + 2) : ℚ) : ℂ_[p])‖, fun m hm ↦ ?_⟩
  have hQe := Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < N) (m : ℚ)
  rw [show N = (N - 2) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ'] at hQe
  have hQdiff : B (k + 1) (x + (m : ℚ)) - B (k + 1) x - ((k + 1 : ℕ) : ℚ) * B k x * (m : ℚ) =
      (m : ℚ) ^ 2 * ∑ j ∈ Finset.range (N - 2), Q.coeff (j + 2) * (m : ℚ) ^ j := by
    rw [show B (k + 1) (x + (m : ℚ)) = Q.eval (m : ℚ) by simp [Q, B, Polynomial.eval_comp], hQe,
      hQ0, show (0 : ℕ) + 1 = 1 from rfl, pow_one, hQ1, Finset.mul_sum, Finset.sum_congr rfl fun j
      _ ↦ show Q.coeff (j + 1 + 1) * (m : ℚ) ^ (j + 1 + 1) =
        (m : ℚ) ^ 2 * (Q.coeff (j + 2) * (m : ℚ) ^ j) from by rw [pow_succ, pow_succ]; ring]
    simp only [pow_zero, mul_one]; ring
  have hrat : (∑ r ∈ Finset.range m, (x + (r : ℚ)) ^ k) / (m : ℚ) - B k x = ((k + 1 : ℕ) : ℚ)⁻¹ *
      (m : ℚ) * ∑ j ∈ Finset.range (N - 2), Q.coeff (j + 2) * (m : ℚ) ^ j := by
    have hs := htele m
    field_simp [Nat.cast_ne_zero.mpr hm, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)] at hs ⊢
    linarith
  change ‖(((∑ r ∈ Finset.range m, (x + (r : ℚ)) ^ k) / (m : ℚ) - B k x : ℚ) : ℂ_[p])‖ ≤ _
  rw [hrat, Rat.cast_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_sum, norm_mul, norm_mul]
  have hsum_le : ‖∑ j ∈ Finset.range (N - 2), ((Q.coeff (j + 2) * (m : ℚ) ^ j : ℚ) : ℂ_[p])‖ ≤
      ∑ j ∈ Finset.range (N - 2), ‖((Q.coeff (j + 2) : ℚ) : ℂ_[p])‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
        exact PadicInt.norm_le_one (m : ℤ_[p]))))
  exact (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring)

private lemma eq_of_norm_sub_le_const_mul_inv_pow {p : ℕ} [hp : Fact p.Prime] {x y : ℂ_[p]}
    {C : ℝ} (h : ∀ n : ℕ, ‖x - y‖ ≤ C * (p : ℝ) ^ (-(n : ℤ))) : x = y := by
  by_contra hne; have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ‖x - y‖); have hle := h N
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp.out.pos) N)] at hle
  have hN_lt : (N : ℝ) < (p : ℝ) ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).trans_le (Nat.pow_le_pow_left hp.out.two_le N)
  linarith [(div_mul_cancel₀ C hpos.ne').symm.trans_lt
    ((mul_lt_mul_of_pos_right hN hpos).trans (mul_lt_mul_of_pos_right hN_lt hpos))]

/-- **Washington Theorem 7.10 (Single-Branch Kubota–Leopoldt Stickelberger Interpolation)**:
for odd $p \ne 2$, $\gcd(d, p) = 1$, odd $\chi : (\mathbb{Z}/d\mathbb{Z})^\times \to
\mathbb{Z}_p^\times$, and every $e \equiv e_0 \pmod{(p - 1) / 2}$,
$\iota_p(G_{\chi, e_0}((1 + p)^{1 + 2 e} - 1)) = L_p(-2 e, \chi \omega_p^{1 + 2 e})$. -/
theorem interpolatesKubotaLeopoldtOddWeight_kubotaLeopoldtIwasawaSeries {p d : ℕ}
    [hp : Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    (χ : MulChar (ZMod d) ℤ_[p]) (hχ_odd : χ (-1) = -1) (e₀ e : ℕ)
    (hmod : e ≡ e₀ [MOD (p - 1) / 2]) :
    InterpolatesKubotaLeopoldtOddWeight p (padicIntToComplexHom p) (padicOneAddP p)
      (χ.ringHomComp (padicIntToComplexHom p)) e
      (kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀) := by
  set χC : DirichletCharacter ℂ_[p] d := χ.ringHomComp (padicIntToComplexHom p)
  set G := kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀; set k : ℕ := 1 + 2 * e
  set E : ℤ_[p] := evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (padicOneAddP p ^ (k : ℤ))) G
  have hd0 : d ≠ 0 := NeZero.ne d; have hp0 : p ≠ 0 := hp.out.ne_zero
  have hk_ne : (k : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [InterpolatesKubotaLeopoldtOddWeight,
    padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli hp2 χC e]
  suffices hmain : -((k * d : ℕ) : ℂ_[p]) * padicIntToComplexHom p E =
      (d : ℂ_[p]) * ((1 - χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) * χC.generalizedBernoulli k) by
    rw [Nat.cast_mul] at hmain; apply mul_left_cancel₀ (mul_ne_zero hk_ne hd_ne)
    calc (k : ℂ_[p]) * (d : ℂ_[p]) * padicIntToComplexHom p E
        = -(-((k : ℂ_[p]) * (d : ℂ_[p])) * padicIntToComplexHom p E) := by ring
      _ = -(d : ℂ_[p]) * ((1 - χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) *
            χC.generalizedBernoulli k) := by rw [hmain]; ring
      _ = (k : ℂ_[p]) * (d : ℂ_[p]) * ((1 - χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) *
            (-(k : ℂ_[p])⁻¹ * χC.generalizedBernoulli k)) := by field_simp [hk_ne]
  choose C_a hC_a using fun a : ℕ ↦
    exists_bernoulli_poly_approx_bound (p := p) k ((a : ℚ) / (d : ℚ))
  let C_sum : ℝ := ∑ a ∈ Finset.Icc 1 d, max 0 (C_a a)
  let C_ber : ℝ := (1 + ‖(p : ℂ_[p]) ^ (2 * e)‖) * C_sum
  have hχ_norm : ∀ z : ZMod d, ‖χC z‖ ≤ 1 := fun z ↦ by
    change ‖algebraMap ℚ_[p] ℂ_[p] ((χ z : ℤ_[p]) : ℚ_[p])‖ ≤ 1
    rw [norm_algebraMap', PadicInt.norm_coe]; exact (χ z).norm_le_one
  have hp_norm_pow : ∀ m : ℕ, ‖((p ^ m : ℕ) : ℂ_[p])‖ = (p : ℝ) ^ (-(m : ℤ)) := fun m ↦ by
    rw [Nat.cast_pow, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
  have hd_norm : ‖(d : ℂ_[p])‖ ≤ 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact PadicInt.norm_le_one d
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ (by norm_num : (2 : ℤ_[p]) ≠ 0) (by
    have h := congrArg (fun f : MulChar (ZMod d) ℤ_[p] ↦ f (-1)) h1
    rw [hχ_odd, MulChar.one_apply isUnit_one.neg] at h; linear_combination -h)
  let fz (z : ℕ) : ℂ_[p] := χC (z : ZMod d) * (z : ℂ_[p]) ^ k
  have hfull_approx : ∀ m : ℕ, m ≠ 0 →
      ‖(m : ℂ_[p])⁻¹ * (∑ z ∈ Finset.Icc 1 (d * m), fz z) -
        (d : ℂ_[p]) * χC.generalizedBernoulli k‖ ≤ C_sum * ‖(m : ℂ_[p])‖ := fun m hm ↦ by
    have hm_ne : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hsplit : (m : ℂ_[p])⁻¹ * (∑ z ∈ Finset.Icc 1 (d * m), fz z) -
        (d : ℂ_[p]) * χC.generalizedBernoulli k =
        (d : ℂ_[p]) ^ k * ∑ a ∈ Finset.Icc 1 d, χC (a : ZMod d) *
          (((∑ r ∈ Finset.range m, ((a : ℚ) / (d : ℚ) + (r : ℚ)) ^ k) / (m : ℚ) -
            (Polynomial.bernoulli k).eval ((a : ℚ) / (d : ℚ)) : ℚ) : ℂ_[p]) := by
      rw [sum_Icc_mul_bij hd0, ← sum_Icc_eq_generalizedBernoulli χC k (by omega), ← mul_assoc,
        show (d : ℂ_[p]) * (d : ℂ_[p]) ^ (k - 1) = (d : ℂ_[p]) ^ k by
          rw [← pow_succ', show k - 1 + 1 = k by omega],
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner : ∑ r ∈ Finset.range m, fz (a + r * d) = χC (a : ZMod d) * (d : ℂ_[p]) ^ k *
          ((∑ r ∈ Finset.range m, ((a : ℚ) / (d : ℚ) + (r : ℚ)) ^ k : ℚ) : ℂ_[p]) := by
        rw [Rat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [fz]
        rw [show ((a + r * d : ℕ) : ZMod d) = (a : ZMod d) by simp,
          show ((a + r * d : ℕ) : ℂ_[p]) = (d : ℂ_[p]) *
            (((a : ℚ) / (d : ℚ) + (r : ℚ) : ℚ) : ℂ_[p]) by push_cast; field_simp [hd_ne],
          mul_pow, Rat.cast_pow]; ring
      rw [hinner, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]; field_simp [hm_ne]
    rw [hsplit, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ ↦ by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_norm _)).trans ((hC_a a m hm).trans
            (mul_le_mul_of_nonneg_right (le_max_right 0 (C_a a)) (norm_nonneg _))))
      (pow_nonneg (norm_nonneg _) k)).trans (mul_le_of_le_one_left (mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg _) hd_norm))
  refine eq_of_norm_sub_le_const_mul_inv_pow (p := p) (C := 1 + C_ber) fun n ↦ ?_
  set q : ℕ := p ^ (n + 1); have hq0 : q ≠ 0 := pow_ne_zero (n + 1) hp0
  have hq_ne : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hq_le : (p : ℝ) ^ (-(n + 1 : ℤ)) ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_neg, inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_right hp.out.pos (Nat.le_succ n)
  let gZ (z : ℕ) : ℤ_[p] := χ (z : ZMod d) * (z : ℤ_[p]) ^ k
  let v (u : (ZMod q)ˣ) : ℕ := (u : ZMod q).val
  set S_Z : ℤ_[p] := ∑ z ∈ (Finset.Icc 1 (d * q)).filter (fun z ↦ ¬ p ∣ z), gZ z
  set S_C : ℂ_[p] := ∑ z ∈ (Finset.Icc 1 (d * q)).filter (fun z ↦ ¬ p ∣ z), fz z
  have hS_bij : S_Z = ∑ u : (ZMod q)ˣ, ∑ j : Fin d, gZ (v u + j.val * q) := by
    have hpdvd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero n)
    have hlt : ∀ b ∈ (Finset.Icc 1 q).filter (fun b ↦ ¬ p ∣ b), b < q := fun b hb ↦
      lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
        fun h ↦ (Finset.mem_filter.mp hb).2 (h ▸ hpdvd)
    have hmul_sum : S_Z = ∑ b ∈ (Finset.Icc 1 q).filter (fun b ↦ ¬ p ∣ b),
        ∑ r ∈ Finset.range d, gZ (b + r * q) := by
      dsimp only [S_Z]; rw [Finset.sum_filter, Nat.mul_comm d q, sum_Icc_mul_bij hq0,
        Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hiff : ∀ r, (p ∣ b + r * q) ↔ p ∣ b := fun r ↦
        Nat.dvd_add_left (dvd_mul_of_dvd_right hpdvd r)
      by_cases hb : p ∣ b <;> simp [hb, hiff]
    rw [hmul_sum]
    refine Finset.sum_bij (fun b hb ↦ ZMod.unitOfCoprime b ((hp.out.coprime_iff_not_dvd.mpr
        (Finset.mem_filter.mp hb).2).symm.pow_right (n + 1))) (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ heq ↦ by
        simpa [v, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (hlt b₁ hb₁),
          ZMod.val_natCast_of_lt (hlt b₂ hb₂)] using congrArg v heq)
      (fun u _ ↦ by
        have hcop := (ZMod.isUnit_iff_coprime (v u) q).mp
          (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
        have hnd : ¬ p ∣ v u := fun h ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpdvd)
        exact ⟨v u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦
          hnd (h0 ▸ dvd_zero p), (u : ZMod q).val_lt.le⟩, hnd⟩,
          Units.ext (by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])⟩)
      (fun b hb ↦ by
        have hval : v (ZMod.unitOfCoprime b ((hp.out.coprime_iff_not_dvd.mpr
            (Finset.mem_filter.mp hb).2).symm.pow_right (n + 1))) = b := by
          dsimp only [v]; rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (hlt b hb)]
        simp_rw [hval]; exact (Fin.sum_univ_eq_sum_range (fun r ↦ gZ (b + r * q)) d).symm)
  have hbinom_dvd : ((q : ℤ_[p]) ^ 2) ∣ S_Z + (k : ℤ_[p]) * (q : ℤ_[p]) * ((d : ℤ_[p]) * E) := by
    have h0sum : ∀ s : ℕ, ∑ j : Fin d, χ ((s + j.val * q : ℕ) : ZMod d) = 0 := fun s ↦ by
      have hqu : IsUnit (q : ZMod d) := (ZMod.isUnit_iff_coprime q d).mpr (hd_cop.symm.pow_left _)
      rw [Fintype.sum_bijective (fun j : Fin d ↦ ((s + j.val * q : ℕ) : ZMod d))
        ⟨fun j₁ j₂ heq ↦ Fin.ext (by
          push_cast at heq; simpa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt]
            using congrArg ZMod.val (sub_eq_zero.mp (hqu.mul_right_eq_zero.mp
              (by linear_combination heq : (q : ZMod d) * ((j₁.val : ZMod d) - j₂.val) = 0)))),
         fun x ↦ ⟨⟨((x - (s : ZMod d)) * ((hqu.unit⁻¹ : (ZMod d)ˣ) : ZMod d)).val, ZMod.val_lt _⟩,
          by simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
            IsUnit.val_inv_mul, mul_one, add_sub_cancel]⟩⟩ _ _ fun _ ↦ rfl]
      exact MulChar.sum_eq_zero_of_ne_one hχ_ne1
    set T_Z : ℤ_[p] := ∑ u : (ZMod q)ˣ, ∑ j : Fin d, (j.val : ℤ_[p]) *
      χ ((v u + j.val * q : ℕ) : ZMod d) * (v u : ℤ_[p]) ^ (2 * e)
    have hpartA : ((q : ℤ_[p]) ^ 2) ∣ S_Z - (k : ℤ_[p]) * (q : ℤ_[p]) * T_Z := by
      have hbin : ∀ (s b : ℤ_[p]) (m : ℕ),
          b ^ 2 ∣ (s + b) ^ (m + 1) - s ^ (m + 1) - ((m + 1 : ℕ) : ℤ_[p]) * s ^ m * b :=
        fun s b m ↦ by induction m with
          | zero => simp
          | succ m ih =>
            rw [show (s + b) ^ (m + 2) - s ^ (m + 2) - ((m + 2 : ℕ) : ℤ_[p]) * s ^ (m + 1) * b =
                (s + b) * ((s + b) ^ (m + 1) - s ^ (m + 1) - ((m + 1 : ℕ) : ℤ_[p]) * s ^ m * b) +
                b ^ 2 * (((m + 1 : ℕ) : ℤ_[p]) * s ^ m) by push_cast; ring]
            exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)
      have hrew : S_Z - (k : ℤ_[p]) * (q : ℤ_[p]) * T_Z =
          ∑ u : (ZMod q)ˣ, ∑ j : Fin d, χ ((v u + j.val * q : ℕ) : ZMod d) *
            (((v u : ℤ_[p]) + (j.val : ℤ_[p]) * (q : ℤ_[p])) ^ k - (v u : ℤ_[p]) ^ k -
              (k : ℤ_[p]) * (v u : ℤ_[p]) ^ (2 * e) * ((j.val : ℤ_[p]) * (q : ℤ_[p]))) := by
        have hzero : ∑ u : (ZMod q)ˣ, ∑ j : Fin d,
            χ ((v u + j.val * q : ℕ) : ZMod d) * (v u : ℤ_[p]) ^ k = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by rw [← Finset.sum_mul, h0sum, zero_mul]
        rw [hS_bij]; dsimp only [T_Z, gZ]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; rw [hzero, sub_zero]; congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]; refine Finset.dvd_sum fun u _ ↦ Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right
        ((mul_pow (j.val : ℤ_[p]) (q : ℤ_[p]) 2 ▸ dvd_mul_left _ _).trans
          (show ((j.val : ℤ_[p]) * (q : ℤ_[p])) ^ 2 ∣ _ by
            simpa [k, add_comm 1 (2 * e)] using hbin (v u : ℤ_[p]) ((j.val : ℤ_[p]) * (q : ℤ_[p]))
              (2 * e))) _
    have hpartB : ((q : ℤ_[p]) ^ 2) ∣
        (k : ℤ_[p]) * (q : ℤ_[p]) * ((d : ℤ_[p]) * E) + (k : ℤ_[p]) * (q : ℤ_[p]) * T_Z := by
      rw [show (k : ℤ_[p]) * (q : ℤ_[p]) * ((d : ℤ_[p]) * E) + (k : ℤ_[p]) * (q : ℤ_[p]) * T_Z =
          (q : ℤ_[p]) * ((k : ℤ_[p]) * ((d : ℤ_[p]) * E + T_Z)) by ring, sq]
      refine mul_dvd_mul_left (q : ℤ_[p]) (dvd_mul_of_dvd_right ?_ _)
      rw [← Ideal.mem_span_singleton, show (q : ℤ_[p]) = (p : ℤ_[p]) ^ (n + 1) by simp [q],
        ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_add,
        toZModPow_mul_eval_kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀ e hmod n,
        map_neg, neg_add_cancel]
    simpa [sub_add_add_cancel, add_comm] using dvd_add hpartA hpartB
  have hdiff1 : ‖-((k * d : ℕ) : ℂ_[p]) * padicIntToComplexHom p E - (q : ℂ_[p])⁻¹ * S_C‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
    rcases hbinom_dvd with ⟨R, hR⟩; have hR' := congrArg (padicIntToComplexHom p) hR
    simp only [map_add, map_mul, map_pow, map_sum, map_natCast, S_Z, gZ] at hR'
    have hdiv : -((k * d : ℕ) : ℂ_[p]) * padicIntToComplexHom p E - (q : ℂ_[p])⁻¹ * S_C =
        -((q : ℂ_[p]) * padicIntToComplexHom p R) := by
      change _ - (q : ℂ_[p])⁻¹ * ∑ z ∈ (Finset.Icc 1 (d * q)).filter (fun z ↦ ¬ p ∣ z),
        padicIntToComplexHom p (χ (z : ZMod d)) * (z : ℂ_[p]) ^ k = _
      rw [Nat.cast_mul]; field_simp [hq_ne]; linear_combination -hR'
    rw [hdiv, norm_neg, norm_mul, padicIntToComplexHom_apply, norm_algebraMap', PadicInt.norm_coe,
      hp_norm_pow]; exact (mul_le_of_le_one_right (by positivity) R.norm_le_one).trans hq_le
  have hdiff2 : ‖(q : ℂ_[p])⁻¹ * S_C - (d : ℂ_[p]) *
      ((1 - χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) * χC.generalizedBernoulli k)‖ ≤
      C_ber * (p : ℝ) ^ (-(n : ℤ)) := by
    have hsplit : S_C = (∑ z ∈ Finset.Icc 1 (d * q), fz z) -
        (∑ z ∈ (Finset.Icc 1 (d * q)).filter (fun z ↦ p ∣ z), fz z) :=
      eq_sub_of_add_eq' (Finset.sum_filter_add_sum_filter_not _ _ _)
    set Fq : ℂ_[p] := (q : ℂ_[p])⁻¹ * ∑ z ∈ Finset.Icc 1 (d * q), fz z
    set Fpn : ℂ_[p] := ((p ^ n : ℕ) : ℂ_[p])⁻¹ * ∑ w ∈ Finset.Icc 1 (d * p ^ n), fz w
    have hmult : (q : ℂ_[p])⁻¹ * (∑ z ∈ (Finset.Icc 1 (d * q)).filter (fun z ↦ p ∣ z), fz z) =
        χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e) * Fpn := by
      rw [show d * q = (d * p ^ n) * p by simp only [q, pow_succ]; ring,
        sum_Icc_filter_dvd_bij hp.out.pos]
      simp_rw [show ∀ w : ℕ, fz (p * w) = χC (p : ZMod d) * (p : ℂ_[p]) ^ k * fz w from fun w ↦ by
        dsimp only [fz]; rw [Nat.cast_mul, map_mul, Nat.cast_mul, mul_pow]; ring, ← Finset.mul_sum]
      rw [show (q : ℂ_[p]) = ((p ^ n : ℕ) : ℂ_[p]) * (p : ℂ_[p]) by
        simp only [q, pow_succ, Nat.cast_mul], show (p : ℂ_[p]) ^ k =
        (p : ℂ_[p]) ^ (2 * e) * (p : ℂ_[p]) by rw [show k = 2 * e + 1 by omega, pow_succ]]
      dsimp only [Fpn]
      field_simp [Nat.cast_ne_zero.mpr hp0, Nat.cast_ne_zero.mpr (pow_ne_zero n hp0)]
    rw [hsplit, mul_sub, hmult, show Fq - χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e) * Fpn -
        (d : ℂ_[p]) * ((1 - χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) * χC.generalizedBernoulli k) =
        (Fq - (d : ℂ_[p]) * χC.generalizedBernoulli k) -
        (χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) *
          (Fpn - (d : ℂ_[p]) * χC.generalizedBernoulli k) by ring]
    have h1 := hfull_approx q hq0; rw [hp_norm_pow (n + 1)] at h1
    have h2 := hfull_approx (p ^ n) (pow_ne_zero n hp0); rw [hp_norm_pow n] at h2
    have h2' : ‖(χC (p : ZMod d) * (p : ℂ_[p]) ^ (2 * e)) *
          (Fpn - (d : ℂ_[p]) * χC.generalizedBernoulli k)‖ ≤
        ‖(p : ℂ_[p]) ^ (2 * e)‖ * (C_sum * (p : ℝ) ^ (-(n : ℤ))) := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hχ_norm _))
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    exact (norm_sub_le _ _).trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left hq_le
      (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _))) h2').trans_eq (by simp only [C_ber]; ring))
  exact (sub_add_sub_cancel (-((k * d : ℕ) : ℂ_[p]) * padicIntToComplexHom p E)
      ((q : ℂ_[p])⁻¹ * S_C) _ ▸ norm_add_le _ _).trans (by linarith)

end KubotaLeopoldtOddWeight

/-! ### 2. Mazur–Wiles Main-Conjecture Equality and Bernoulli-Twist Length Identity -/

section MainConjectureAndBernoulliLength

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

omit [Finite (ResidueField O)] in
private lemma quotient_span_char_and_invariants [CharZero O] [CharP (ResidueField O) p]
    {G : O⟦X⟧} (hG_ne : G ≠ 0)
    (hfinG : ∀ n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G}))) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {G}) = Ideal.span {G} ∧
      G.muInvariant = (TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {G}) : ℕ∞) ∧
      G.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {G}) := by
  have _ : UniqueFactorizationMonoid O⟦X⟧ := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hcharG := TauCeti.Iwasawa.charIdeal_quotient_span_singleton hG_ne
  exact ⟨hcharG, (mu_lambda_eq_of_charIdeal_eq_span
    (Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfinG) hcharG).2⟩

/-- **Mazur–Wiles Iwasawa Main-Conjecture Characteristic-Ideal Equality** (Mazur–Wiles 1984,
MR0742853; Wiles 1990, MR1053488; Washington GTM 83, §15.4). -/
theorem iwasawaMainConjecture_charIdeal_eq_kubotaLeopoldt [CharZero O] [CharP (ResidueField O) p]
    (hp2 : p ≠ 2) (ι : O →+* ℂ_[p]) (u : principalUnits O) {S : Type*} [Fintype S]
    (N : S → ℕ) [∀ i, NeZero (N i)] (χ : ∀ i, DirichletCharacter ℂ_[p] (N i)) (e₀ : S → ℕ)
    {M : S → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)]
    [∀ i, Module.Finite O⟦X⟧ (M i)]
    (G : S → O⟦X⟧) (hG_ne : ∀ i, G i ≠ 0)
    (hdiv : ∀ i, Ideal.span {G i} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ (M i))
    (hmuG : ∀ i, (G i).muInvariant = 0)
    (hfinM : ∀ i n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (M i)))
    (hfinG : ∀ i n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i})))
    {C : ℤ} {N₀ : ℕ}
    (hacnf : ∀ n ≥ N₀,
      |(∑ i : S, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (M i))) : ℤ)) -
        (∑ i : S, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n)
          (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ))| ≤ C)
    (hinterp : ∀ i (e : ℕ), e ≡ e₀ i [MOD (p - 1) / 2] →
      InterpolatesKubotaLeopoldtOddWeight p ι u (χ i) e (G i)) :
    ∀ i : S, TauCeti.Iwasawa.charIdeal O⟦X⟧ (M i) = Ideal.span {G i} ∧
      TauCeti.Iwasawa.muInvariant O (M i) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O (M i) = (G i).lambdaInvariant ∧
      Ideal.span {G i} = Ideal.span {(TauCeti.Iwasawa.charPoly O (M i) : O⟦X⟧)} ∧
      (∀ e : ℕ, e ≡ e₀ i [MOD (p - 1) / 2] →
        ι (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (1 + 2 * e : ℤ))) (G i)) =
          (1 - χ i (p : ZMod (N i)) * (p : ℂ_[p]) ^ (2 * e)) *
            (-((1 + 2 * e : ℕ) : ℂ_[p])⁻¹ * (χ i).generalizedBernoulli (1 + 2 * e))) ∧
      (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (M i) →
        TauCeti.fittingIdeal O⟦X⟧ (M i) 0 = Ideal.span {G i}) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hM_tors := fun i ↦ Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries (hfinM i)
  have hinvG := fun i ↦ quotient_span_char_and_invariants (hG_ne i) (hfinG i)
  have hterm_le : ∀ i, TauCeti.Iwasawa.muInvariant O (M i) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O (M i) ≤
        TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {G i}) := fun i ↦ by
    have hcharF := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ (hM_tors i)
    obtain ⟨_, hF_mu, hF_lam⟩ := mu_lambda_eq_of_charIdeal_eq_span (hM_tors i) hcharF
    have hdvd := hdiv i; rw [hcharF, Ideal.span_singleton_le_span_singleton] at hdvd
    obtain ⟨_, hmu_le, hlam_le⟩ := weierstrass_mu_lambda_le_of_dvd hdvd (hG_ne i)
    rw [hF_mu, hmuG i] at hmu_le; rw [hF_lam, (hinvG i).2.2] at hlam_le
    exact ⟨Nat.eq_zero_of_le_zero (Nat.cast_le.mp hmu_le), hlam_le⟩
  obtain ⟨_, hsum_lam⟩ := sum_mu_lambda_eq_of_bounded_valuation_diff hfinM hfinG hacnf
  have hlam_eq_all := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ (hterm_le i).2)).mp hsum_lam
  intro i; have hmuM := (hterm_le i).1
  have hlamM : TauCeti.Iwasawa.lambdaInvariant O (M i) = (G i).lambdaInvariant := by
    rw [hlam_eq_all i (Finset.mem_univ i), (hinvG i).2.2]
  have hcharM := charIdeal_eq_span_of_le_of_mu_lambda_eq (hM_tors i) (hG_ne i) (hdiv i)
    (by rw [hmuG i, hmuM]; rfl) hlamM.symm
  exact ⟨hcharM, hmuM, hlamM,
    by rw [← hcharM, TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ (hM_tors i), hmuM,
        pow_zero, map_one, one_mul],
    fun e he ↦ (hinterp i e he).trans
      (padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli hp2 (χ i) e),
    fun hpnf ↦ hcharM ▸ (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le (hM_tors i)).mpr hpnf⟩

/-- **Dual Mazur–Wiles / Ribet Upper-Divisibility Main-Conjecture Equality**. -/
theorem iwasawaMainConjecture_charIdeal_eq_of_upper_dvd [CharZero O] [CharP (ResidueField O) p]
    {S : Type*} [Fintype S] {M : S → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)]
    [∀ i, Module.Finite O⟦X⟧ (M i)] (G : S → O⟦X⟧) (hG_ne : ∀ i, G i ≠ 0)
    (hdiv : ∀ i, TauCeti.Iwasawa.charIdeal O⟦X⟧ (M i) ≤ Ideal.span {G i})
    (hmuM : ∀ i, TauCeti.Iwasawa.muInvariant O (M i) = 0)
    (hfinM : ∀ i n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (M i)))
    (hfinG : ∀ i n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G i})))
    {C : ℤ} {N₀ : ℕ}
    (hacnf : ∀ n ≥ N₀,
      |(∑ i : S, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (M i))) : ℤ)) -
        (∑ i : S, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n)
          (O⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ))| ≤ C) :
    ∀ i : S, TauCeti.Iwasawa.charIdeal O⟦X⟧ (M i) = Ideal.span {G i} ∧ (G i).muInvariant = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O (M i) = (G i).lambdaInvariant := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have htorsM := fun i ↦ Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries (hfinM i)
  have hinvG := fun i ↦ quotient_span_char_and_invariants (hG_ne i) (hfinG i)
  have hterm_ge : ∀ i, (G i).muInvariant = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {G i}) ≤
        TauCeti.Iwasawa.lambdaInvariant O (M i) := fun i ↦ by
    have hcharF := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ (htorsM i)
    obtain ⟨hF_ne, hF_mu, hF_lam⟩ := mu_lambda_eq_of_charIdeal_eq_span (htorsM i) hcharF
    have hdvd := hdiv i; rw [hcharF, Ideal.span_singleton_le_span_singleton] at hdvd
    obtain ⟨_, hmu_le, hlam_le⟩ := weierstrass_mu_lambda_le_of_dvd hdvd hF_ne
    rw [hF_mu, hmuM i] at hmu_le; rw [hF_lam, (hinvG i).2.2] at hlam_le
    exact ⟨le_antisymm hmu_le bot_le, hlam_le⟩
  obtain ⟨_, hsum_lam⟩ := sum_mu_lambda_eq_of_bounded_valuation_diff hfinM hfinG hacnf
  have hlam_eq_all := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ (hterm_ge i).2)).mp hsum_lam.symm
  intro i
  have hlamM : TauCeti.Iwasawa.lambdaInvariant O (M i) = (G i).lambdaInvariant := by
    rw [← hlam_eq_all i (Finset.mem_univ i), (hinvG i).2.2]
  exact ⟨charIdeal_eq_span_of_ge_of_mu_lambda_eq (htorsM i) (hdiv i)
    (by rw [(hterm_ge i).1, hmuM i]; rfl) hlamM, (hterm_ge i).1, hlamM⟩

/-- **Joint Ferrero–Washington Layer Bound and Main-Conjecture Equality on a Controlled Tower**. -/
theorem cyclotomicTower_mainConjecture_equality [CharZero O] [CharP (ResidueField O) p]
    {M M_amb : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb] {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module O (A n)] (D : CyclotomicTowerControlBundle p O M M_amb A) {C_ctrl : ℕ}
    (hamb : HasFiniteKernelAmbientMap D) (hμ_amb : TauCeti.Iwasawa.muInvariant O M_amb = 0)
    (hctrl : HasUniformLayerControl D C_ctrl) {G : O⟦X⟧} (hG_ne : G ≠ 0)
    (hdiv : TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ Ideal.span {G})
    (hfinG : ∀ n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (O⟦X⟧ ⧸ Ideal.span {G})))
    {C : ℤ} {N₀ : ℕ}
    (hacnf : ∀ n ≥ N₀, |(padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) -
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n)
        (O⟦X⟧ ⧸ Ideal.span {G}))) : ℤ)| ≤ C) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {G} ∧ TauCeti.Iwasawa.muInvariant O M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O M = G.lambdaInvariant ∧
      (∃ B : ℕ, ∀ n : ℕ, padicValNat p (Nat.card (A n)) ≤
        Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O * G.lambdaInvariant * n + B) ∧
      (∀ n : ℕ, Nat.card (QuotSMulTop D.uniformizer (A n)) ≤
        C_ctrl * Nat.card (ResidueField O) ^ modUniformizerRank O M) := by
  have _ := hamb.2.1
  obtain ⟨hμM, _, _, _, _, ⟨B, hB⟩, hmod⟩ := cyclotomicTower_layer_growth_bound D hamb hμ_amb hctrl
  obtain ⟨hchar, _, hlam⟩ := iwasawaMainConjecture_charIdeal_eq_of_upper_dvd (S := Unit)
    (M := fun _ ↦ M) (G := fun _ ↦ G) (fun _ ↦ hG_ne) (fun _ ↦ hdiv) (fun _ ↦ hμM)
    (fun _ ↦ hctrl.1) (fun _ ↦ hfinG) (C := C) (N₀ := N₀) (fun n hn ↦ by simpa using hacnf n hn) ()
  exact ⟨hchar, hμM, hlam, ⟨B, fun n ↦ hlam ▸ hB n⟩, fun n ↦ (hmod n).2⟩

/-- **Generalized Bernoulli Valuation = Twisted Iwasawa Coinvariant Length**: for
$\theta = u^{-(1 + 2 e)}(1 + X) - 1$ (generating $(X + 1 - u^{1 + 2 e})$) and $e \ge 1$,
$\mathrm{len}(M / \theta M) = \mathrm{len}(M[\theta]) + v_{\mathcal{O}}(L_{\mathrm{alg}})$,
with $M[\theta] = 0$ when $M$ is pseudo-null-free. -/
theorem bernoulli_twist_valuation_eq_iwasawaLength (hp2 : p ≠ 2)
    (hpO : (p : O) ∈ maximalIdeal O) {ι : O →+* ℂ_[p]} (hι : Function.Injective ι)
    (u : principalUnits O) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ_[p] N)
    {e : ℕ} (he : 1 ≤ e) {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    {G : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {G})
    (hinterp : InterpolatesKubotaLeopoldtOddWeight p ι u χ e G)
    {χp L_alg : O} (hχp : ι χp = χ (p : ZMod N))
    (hL : ι L_alg = -((1 + 2 * e : ℕ) : ℂ_[p])⁻¹ * χ.generalizedBernoulli (1 + 2 * e))
    (hL_ne : L_alg ≠ 0) :
    let θ : O⟦X⟧ := twistSeries (((u ^ (-(1 + 2 * e : ℤ)) : principalUnits O) : Oˣ) : O)
    IsUnit (1 - χp * (p : O) ^ (2 * e)) ∧
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (1 + 2 * e : ℤ))) G =
        (1 - χp * (p : O) ^ (2 * e)) * L_alg ∧
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (1 + 2 * e : ℤ))) G ≠ 0 ∧
      Finite (Submodule.torsionBy O⟦X⟧ M θ) ∧ Finite (QuotSMulTop θ M) ∧
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (Submodule.torsionBy O⟦X⟧ M θ) ∧
      (Module.length O (QuotSMulTop θ M)).toNat =
        (Module.length O (Submodule.torsionBy O⟦X⟧ M θ)).toNat +
          (IsDiscreteValuationRing.addVal O L_alg).toNat ∧
      Nat.card (QuotSMulTop θ M) = Nat.card (Submodule.torsionBy O⟦X⟧ M θ) *
        Nat.card (ResidueField O) ^ (IsDiscreteValuationRing.addVal O L_alg).toNat ∧
      (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M →
        (Module.length O (QuotSMulTop θ M)).toNat = (IsDiscreteValuationRing.addVal O L_alg).toNat ∧
        Nat.card (QuotSMulTop θ M) =
          Nat.card (ResidueField O) ^ (IsDiscreteValuationRing.addVal O L_alg).toNat) := by
  intro θ; have heuler_unit := isUnit_eulerFactor_oddWeight hpO χp he
  have heval_eq : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (1 + 2 * e : ℤ))) G =
      (1 - χp * (p : O) ^ (2 * e)) * L_alg := hι (by
    rw [hinterp, padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli hp2 χ e,
      map_mul, map_sub, map_one, map_mul, map_pow, map_natCast ι, hχp, hL])
  have heval_ne := heval_eq ▸ mul_ne_zero heuler_unit.ne_zero hL_ne
  let k : ℤ := -(1 + 2 * e : ℤ)
  have hcongr := evalAtMaximalIdeal_congr (by simp [k] :
    ((((u ^ (-k) : principalUnits O) : Oˣ) : O) - 1) =
      (((u ^ (1 + 2 * e : ℤ) : principalUnits O) : Oˣ) : O) - 1)
    (coe_sub_one_mem_maximalIdeal (u ^ (-k)))
    (coe_sub_one_mem_maximalIdeal (u ^ (1 + 2 * e : ℤ))) G
  have heval_ne' := hcongr.symm ▸ heval_ne
  have haddVal_eq : IsDiscreteValuationRing.addVal O
        (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) G) =
      IsDiscreteValuationRing.addVal O L_alg := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    rw [hcongr, heval_eq, IsDiscreteValuationRing.addVal_mul,
      show IsDiscreteValuationRing.addVal O (1 - χp * (p : O) ^ (2 * e)) = 0 by
        simpa using IsDiscreteValuationRing.addVal_def' heuler_unit.unit hϖ 0, zero_add]
  have htfae := tfae_coates_lichtenbaum_finiteness u k hM hchar
  have hpn_tors := isPseudoNull_torsionBy_twist u k hM hchar heval_ne'
  have hlen := haddVal_eq ▸ twisted_eulerChar_length_toNat u k hM hchar heval_ne'
  have hcard := haddVal_eq ▸ twisted_eulerChar_natCard u k hM hchar heval_ne'
  refine ⟨heuler_unit, heval_eq, heval_ne, (htfae.out 1 5).mp heval_ne',
    (htfae.out 1 6).mp heval_ne', hpn_tors, hlen, hcard, fun hpnf ↦ ?_⟩
  set T := Submodule.torsionBy O⟦X⟧ M θ
  have hbot : T = ⊥ := hpnf.eq_bot_of_isPseudoNull _ hpn_tors
  have hsub : Subsingleton T := ⟨fun a b ↦ Subtype.ext
    (((Submodule.eq_bot_iff _).mp hbot a.1 a.2).trans
      ((Submodule.eq_bot_iff _).mp hbot b.1 b.2).symm)⟩
  have _ : Unique T := uniqueOfSubsingleton 0
  rw [show Module.length O T = 0 from Module.length_eq_zero_iff.mpr hsub, ENat.toNat_zero, zero_add]
    at hlen
  rw [show Nat.card T = 1 from Nat.card_unique, one_mul] at hcard; exact ⟨hlen, hcard⟩

/-- **Rational `padicValRat` specialization over $\mathbb{Z}_p\llbracket X \rrbracket$**. -/
theorem bernoulli_twist_padicValRat_eq_iwasawaLength (hp2 : p ≠ 2) (u : principalUnits ℤ_[p])
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ_[p] N) {e : ℕ} (he : 1 ≤ e) {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M)
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M] {G : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {G})
    (hinterp : InterpolatesKubotaLeopoldtOddWeight p (padicIntToComplexHom p) u χ e G)
    {χp L_alg : ℤ_[p]} {L_rat : ℚ} (hχp : padicIntToComplexHom p χp = χ (p : ZMod N))
    (hL_rat : L_rat ≠ 0) (hL_coe : (L_alg : ℚ_[p]) = (L_rat : ℚ_[p]))
    (hL_eq : (L_rat : ℂ_[p]) =
      -((1 + 2 * e : ℕ) : ℂ_[p])⁻¹ * χ.generalizedBernoulli (1 + 2 * e)) :
    let θ : ℤ_[p]⟦X⟧ :=
      twistSeries (((u ^ (-(1 + 2 * e : ℤ)) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    ((Module.length ℤ_[p] (QuotSMulTop θ M)).toNat : ℤ) = padicValRat p L_rat ∧
      Nat.card (QuotSMulTop θ M) = p ^ (padicValRat p L_rat).toNat := by
  intro θ; have hL_ne : L_alg ≠ 0 := fun h0 ↦ hL_rat (by
    exact_mod_cast (by rw [← hL_coe, h0, PadicInt.coe_zero] : (L_rat : ℚ_[p]) = 0))
  obtain ⟨hlen, hcard⟩ := (bernoulli_twist_valuation_eq_iwasawaLength hp2
    (prime_mem_maximalIdeal_padicInt p) (padicIntToComplexHom_injective p) u χ he hM hchar hinterp
    hχp (by change algebraMap ℚ_[p] ℂ_[p] (L_alg : ℚ_[p]) = _; rw [hL_coe, map_ratCast, hL_eq])
    hL_ne).2.2.2.2.2.2.2.2 inferInstance
  have hval : ((IsDiscreteValuationRing.addVal ℤ_[p] L_alg).toNat : ℤ) = padicValRat p L_rat := by
    rw [IsDiscreteValuationRing.addVal_def L_alg (PadicInt.unitCoeff hL_ne)
        (PadicInt.irreducible_p (p := p)) L_alg.valuation (PadicInt.unitCoeff_spec hL_ne),
      ENat.toNat_natCast, ← PadicInt.valuation_coe, hL_coe, Padic.valuation_ratCast]
  have hcard_res : Nat.card (ResidueField ℤ_[p]) = p := by
    rw [Iwasawa.natCard_residueField_eq_pow_residueDegree p ℤ_[p],
      Iwasawa.residueDegree_padicInt, pow_one]
  exact ⟨by rw [hlen, hval], by rw [hcard, hcard_res,
    show (IsDiscreteValuationRing.addVal ℤ_[p] L_alg).toNat = (padicValRat p L_rat).toNat by omega]⟩

end MainConjectureAndBernoulliLength

/-! ### 3. Closed `0`-Binder Witnesses and Drop-One Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

/-- Primitive odd quadratic Dirichlet character $\chi_4 \pmod 4$ into $\mathbb{Q}$. -/
@[expose] def oddCharModFour : DirichletCharacter ℚ 4 := MulChar.ringHomComp ⟨⟨⟨fun a : ZMod 4 ↦
  if a = 1 then (1 : ℤ) else if a = 3 then -1 else 0, by decide⟩, fun a b ↦ by revert a b; decide⟩,
  fun a ha ↦ by fin_cases a <;> first | decide | exact absurd isUnit_one ha |
    exact absurd ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)) ha⟩ (Int.castRingHom ℚ)

/-- Primitive odd quadratic Dirichlet character $\chi_3 \pmod 3$ into $\mathbb{Q}$. -/
@[expose] def oddCharModThree : DirichletCharacter ℚ 3 := MulChar.ringHomComp ⟨⟨⟨fun a : ZMod 3 ↦
  if a = 1 then (1 : ℤ) else if a = 2 then -1 else 0, by decide⟩, fun a b ↦ by revert a b; decide⟩,
  fun a ha ↦ by fin_cases a <;> first | decide | exact absurd isUnit_one ha |
    exact absurd ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide)) ha⟩ (Int.castRingHom ℚ)

/-- Value $\chi_4(3) = -1$ of `oddCharModFour`. -/
@[simp] theorem oddCharModFour_apply_three : oddCharModFour 3 = -1 := by
  simp [oddCharModFour, show (3 : ZMod 4) ≠ 1 by decide]

/-- Value $\chi_3(2) = -1$ of `oddCharModThree`. -/
@[simp] theorem oddCharModThree_apply_two : oddCharModThree 2 = -1 := by
  simp [oddCharModThree, show (2 : ZMod 3) ≠ 1 by decide]

private lemma bernoulli_eval_three (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - (3 / 2 : ℚ) * x ^ 2 + (1 / 2 : ℚ) * x := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)]; ring

/-- Closed `0`-binder generalized Bernoulli evaluations for $\chi_4 \pmod 4$:
$B_{1, \chi_4} = -1 / 2$, $B_{3, \chi_4} = 3 / 2$, and $B_{5, \chi_4} = -25 / 2$. -/
theorem oddCharModFour_generalizedBernoulli_values :
    oddCharModFour.generalizedBernoulli 1 = -1 / 2 ∧
      oddCharModFour.generalizedBernoulli 3 = 3 / 2 ∧
      oddCharModFour.generalizedBernoulli 5 = -25 / 2 := by
  have hsum4 : ∀ f : ZMod 4 → ℚ, ∑ a : ZMod 4, oddCharModFour a * f a = f 1 - f 3 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, map_one, oddCharModFour_apply_three,
      show oddCharModFour 0 = 0 by simp [oddCharModFour, show (0 : ZMod 4) ≠ 1 by decide,
        show (0 : ZMod 4) ≠ 3 by decide],
      show oddCharModFour 2 = 0 by simp [oddCharModFour, show (2 : ZMod 4) ≠ 1 by decide,
        show (2 : ZMod 4) ≠ 3 by decide]]; ring
  have hv1 : ((1 : ZMod 4).val : ℚ) = 1 := rfl; have hv3 : ((3 : ZMod 4).val : ℚ) = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hne : oddCharModFour ≠ 1 := fun heq ↦ by
      have h := congrArg (fun f ↦ f (3 : ZMod 4)) heq
      rw [oddCharModFour_apply_three, show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) from rfl,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))] at h; norm_num at h
    rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one hne, hsum4, hv1, hv3]; norm_num
  · rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval oddCharModFour
      (by decide : 2 ≤ 3), hsum4]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, bernoulli_eval_three, hv1, hv3]; norm_num
  · have hP5 : ∀ x : ℚ, (Polynomial.bernoulli 5).eval x =
        x ^ 5 - (5 / 2 : ℚ) * x ^ 4 + (5 / 3 : ℚ) * x ^ 3 - (1 / 6 : ℚ) * x := fun x ↦ by
      rw [Polynomial.bernoulli_def]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
        Polynomial.eval_monomial]
      simp [bernoulli_zero, bernoulli_one, bernoulli_two,
        bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
        bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
        show bernoulli 4 = -1 / 30 by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
          bernoulli'_four], show Nat.choose 5 3 = 10 by decide]; ring
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval oddCharModFour
      (by decide : 2 ≤ 5), hsum4]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hP5, hv1, hv3]; norm_num

/-- Closed `0`-binder evaluation $B_{3, \chi_3} = 2 / 3$ ($v_5(-B_{3, \chi_3}/3) = 0$). -/
theorem oddCharModThree_generalizedBernoulli_three :
    oddCharModThree.generalizedBernoulli 3 = 2 / 3 := by
  have hv1 : ((1 : ZMod 3).val : ℚ) = 1 := rfl; have hv2 : ((2 : ZMod 3).val : ℚ) = 2 := rfl
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval oddCharModThree
    (by decide : 2 ≤ 3), show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show oddCharModThree 0 = 0 by simp [oddCharModThree, show (0 : ZMod 3) ≠ 1 by decide,
      show (0 : ZMod 3) ≠ 2 by decide]]
  simp only [map_one, oddCharModThree_apply_two, Algebra.algebraMap_self, RingHom.id_apply,
    bernoulli_eval_three, hv1, hv2]; norm_num

private abbrev linEis (p k : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  Polynomial.X - Polynomial.C ((k * p : ℕ) : ℤ_[p])

private lemma isDistinguishedAt_linEis (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (linEis p k).IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨⟨fun {n} hn ↦ by
  rw [Polynomial.natDegree_X_sub_C] at hn; obtain rfl := Nat.lt_one_iff.mp hn
  simp only [linEis, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    zero_sub, neg_mem_iff, Nat.cast_mul]
  exact (maximalIdeal ℤ_[p]).mul_mem_left _ (prime_mem_maximalIdeal_padicInt p)⟩,
  Polynomial.monic_X_sub_C _⟩

private lemma isPseudoNullFree_quotient_linEis (p : ℕ) [Fact p.Prime] (k : ℕ) :
    TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(linEis p k : ℤ_[p]⟦X⟧)}) :=
  (Submodule.quotEquivOfEq _ _ (by rw [pow_one])).isPseudoNullFree_iff.mp
    (TauCeti.Iwasawa.isPseudoNullFree_quotient_span_prime_pow
      ((isDistinguishedAt_linEis p k).prime_coe_iff.mpr (Polynomial.irreducible_X_sub_C _).prime) 1)

private lemma finite_omega_quotient_linEis {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) : Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(linEis p k : ℤ_[p]⟦X⟧)})) := by
  have H := (isDistinguishedAt_linEis p k).isWeierstrassFactorizationAt
  have hpos : 0 < (k * p + 1) ^ p ^ n - 1 := Nat.sub_pos_of_lt
    (Nat.one_lt_pow (pow_ne_zero n hp.out.ne_zero) (by have := Nat.mul_pos hk hp.out.pos; omega))
  refine (H.finite_quotSMulTop_iff _).mpr ?_
  rw [Iwasawa.omegaSeries_def, H.norm_mk_coe_eq_resultant, Iwasawa.omegaPoly_def,
    Polynomial.natDegree_X_sub_C, add_comm (1 : ℤ_[p][X]) Polynomial.X,
    Polynomial.resultant_X_sub_C_left _ _ _ le_rfl]
  simpa [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] using
    Nat.cast_ne_zero (R := ℤ_[p]).mpr hpos.ne'

private lemma mu_lambda_quotient_linEis (p : ℕ) [Fact p.Prime] (k : ℕ) :
    let F : ℤ_[p]⟦X⟧ := (linEis p k : ℤ_[p]⟦X⟧); let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}
    F ≠ 0 ∧ Module.IsTorsion ℤ_[p]⟦X⟧ M ∧ TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {F} ∧
      F.muInvariant = 0 ∧ F.lambdaInvariant = 1 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 := by
  intro F M; have hdist := isDistinguishedAt_linEis p k
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; rw [Polynomial.coeff_coe, map_zero] at h1
    simp [linEis] at h1
  have htors : Module.IsTorsion ℤ_[p]⟦X⟧ M := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨⟨F, mem_nonZeroDivisors_of_ne_zero hF_ne⟩,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
  have hchar := TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF_ne
  have hmuM : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hdist.monic
        (hle (Ideal.subset_span (Set.mem_singleton _)))
  have hlamM : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 := by
    have hpow := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist
      (Polynomial.irreducible_X_sub_C _) 1; rwa [pow_one, Polynomial.natDegree_X_sub_C] at hpow
  obtain ⟨_, hmuF, hlamF⟩ := mu_lambda_eq_of_charIdeal_eq_span htors hchar
  rw [hmuM] at hmuF; rw [hlamM] at hlamF; exact ⟨hF_ne, htors, hchar, hmuF, hlamF, hmuM, hlamM⟩

private lemma multiplicity_five_of_not_dvd {n : ℕ} (hn : ¬ 5 ∣ n) : multiplicity 5 n = 0 := by
  rw [← Nat.padicValNat_def, padicValNat, Nat.maxPowDvdDiv_of_not_dvd hn]

private lemma isUnit_intCast_padic {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : (z : ZMod p) ≠ 0) :
    IsUnit (z : ℤ_[p]) := IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ by
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast] at hmem; exact hz hmem

private lemma isUnit_of_evalAtMaximalIdeal_isUnit {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] {c : O} (hc : c ∈ maximalIdeal O) {F : O⟦X⟧}
    (hu : IsUnit (evalAtMaximalIdeal hc F)) : IsUnit F := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← IsLocalRing.notMem_maximalIdeal]; intro hmem
  obtain ⟨H, hH⟩ : (PowerSeries.X : O⟦X⟧) ∣ F - PowerSeries.C F.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hev := congrArg (evalAtMaximalIdeal hc) hH
  rw [map_sub, evalAtMaximalIdeal_C, map_mul, evalAtMaximalIdeal_X] at hev
  exact (IsLocalRing.notMem_maximalIdeal.mpr hu)
    (sub_add_cancel (evalAtMaximalIdeal hc F) F.constantCoeff ▸
      (maximalIdeal O).add_mem (hev ▸ (maximalIdeal O).mul_mem_right _ hc) hmem)

private noncomputable def quotSMulTopEquivOfIdealEq {R : Type*} [CommRing R] (r : R)
    {I J : Ideal R} (h : I = J) : QuotSMulTop r (R ⧸ I) ≃ₗ[R] QuotSMulTop r (R ⧸ J) :=
  LinearEquiv.ofLinearMap (QuotSMulTop.map r (Submodule.quotEquivOfEq I J h).toLinearMap)
    (QuotSMulTop.map r (Submodule.quotEquivOfEq I J h).symm.toLinearMap)
    (LinearMap.ext fun x ↦ Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' a fun _ ↦ rfl)
    (LinearMap.ext fun x ↦ Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' a fun _ ↦ rfl)

/-- **Closed `0`-Binder Witness 1 (2-Branch `Fin 2` Main-Conjecture Instantiation & Weight-$5$
Bernoulli Length at $p = 5$, $\chi_4$)**: $(G_0) = (X - 5)$ ($\lambda = 1$, $L_5(-4, \chi_4
\omega_5^5) = -1560$, length $1$, card $5$) and $G_1 \in \Lambda^\times$ ($\lambda = 0$). -/
theorem ground_mainConjecture_chi4_five_twoBranch_and_length :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let G : Fin 2 → ℤ_[5]⟦X⟧ := fun i ↦ kubotaLeopoldtIwasawaSeries (p := 5) (d := 4)
      (by decide) (by decide) (dyadicChiFour ℤ_[5]) (dyadicChiFour_neg_one ℤ_[5]) i.val
    let F_alg : Fin 2 → ℤ_[5]⟦X⟧ :=
      ![((Polynomial.X - Polynomial.C ((1 * 5 : ℕ) : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧), 1]
    let M : Fin 2 → Type := fun i ↦ ℤ_[5]⟦X⟧ ⧸ Ideal.span {F_alg i}
    let χ₄C : DirichletCharacter ℂ_[5] 4 := oddCharModFour.ringHomComp (algebraMap ℚ ℂ_[5])
    let θ₅ : ℤ_[5]⟦X⟧ := twistSeries
      ((((padicOneAddP 5 ^ (-(1 + 2 * 2 : ℤ)) : principalUnits ℤ_[5]) : ℤ_[5]ˣ) : ℤ_[5]))
    (∀ i : Fin 2,
      TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (M i) = Ideal.span {G i} ∧
      TauCeti.fittingIdeal ℤ_[5]⟦X⟧ (M i) 0 = Ideal.span {G i} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[5] (M i) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[5] (M i) = (G i).lambdaInvariant ∧
      (∀ e : ℕ, e ≡ i.val [MOD 2] →
        padicIntToComplexHom 5
          (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (padicOneAddP 5 ^ (1 + 2 * e : ℤ)))
            (G i)) =
          (1 - χ₄C (5 : ZMod 4) * (5 : ℂ_[5]) ^ (2 * e)) *
            (-((1 + 2 * e : ℕ) : ℂ_[5])⁻¹ * χ₄C.generalizedBernoulli (1 + 2 * e)))) ∧
      Ideal.span {G 0} = Ideal.span {F_alg 0} ∧ IsUnit (G 1) ∧
      (G 0).lambdaInvariant = 1 ∧ (G 1).lambdaInvariant = 0 ∧
      PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₄C 2) (-(4 : ℂ_[5])) = -1560 ∧
      (Module.length ℤ_[5] (QuotSMulTop θ₅ (M 0))).toNat = 1 ∧
      Nat.card (QuotSMulTop θ₅ (M 0)) = 5 ∧
      padicValRat 5 (-(oddCharModFour.generalizedBernoulli 5) / 5) = 1 := by
  intro _ G F_alg M χ₄C θ₅
  let ev (e : ℕ) :=
    evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (padicOneAddP 5 ^ (1 + 2 * e : ℤ)))
  have hχ₄_eq : (dyadicChiFour ℤ_[5]).ringHomComp (padicIntToComplexHom 5) = χ₄C := by
    ext u; fin_cases u
    · change padicIntToComplexHom 5 (dyadicChiFour ℤ_[5] 1) = algebraMap ℚ ℂ_[5] (oddCharModFour 1)
      simp
    · change padicIntToComplexHom 5 (dyadicChiFour ℤ_[5] 3) = algebraMap ℚ ℂ_[5] (oddCharModFour 3)
      rw [show (3 : ZMod 4) = (-1 : ZMod (4 * 1)) by decide, dyadicChiFour_neg_one, map_neg,
        map_one, show (-1 : ZMod (4 * 1)) = (3 : ZMod 4) by decide, oddCharModFour_apply_three,
        map_neg, map_one]
  have hinterp : ∀ (i : Fin 2) (e : ℕ), e ≡ i.val [MOD (5 - 1) / 2] →
      InterpolatesKubotaLeopoldtOddWeight 5 (padicIntToComplexHom 5) (padicOneAddP 5) χ₄C e
        (G i) := fun i e he ↦
    hχ₄_eq ▸ interpolatesKubotaLeopoldtOddWeight_kubotaLeopoldtIwasawaSeries (p := 5) (d := 4)
      (by decide) (by decide) (dyadicChiFour ℤ_[5]) (dyadicChiFour_neg_one ℤ_[5]) i.val e he
  have hχ5 : χ₄C ((5 : ℕ) : ZMod 4) = 1 := by rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, map_one]
  have hB3C : χ₄C.generalizedBernoulli 3 = (3 / 2 : ℂ_[5]) := by
    simpa [χ₄C, oddCharModFour_generalizedBernoulli_values.2.1] using
      (DirichletCharacter.map_generalizedBernoulli oddCharModFour (Algebra.ofId ℚ ℂ_[5]) 3).symm
  have hB5C : χ₄C.generalizedBernoulli 5 = (-25 / 2 : ℂ_[5]) := by
    simpa [χ₄C, oddCharModFour_generalizedBernoulli_values.2.2] using
      (DirichletCharacter.map_generalizedBernoulli oddCharModFour (Algebra.ofId ℚ ℂ_[5]) 5).symm
  have hL := fun e ↦ padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli (p := 5)
    (by decide) χ₄C e
  have hL0 : PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₄C 0) 0 = 0 := by
    have h := hL 0; rw [show -(2 * (0 : ℕ) : ℂ_[5]) = 0 by norm_num, hχ5] at h; rw [h]; norm_num
  have hL3 : PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₄C 1) (-2) = 12 := by
    have h := hL 1; rw [show -(2 * (1 : ℕ) : ℂ_[5]) = -2 by norm_num, hχ5, hB3C] at h; rw [h]
    norm_num
  have hL5 : PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₄C 2) (-4) = -1560 := by
    have h := hL 2; rw [show -(2 * (2 : ℕ) : ℂ_[5]) = -4 by norm_num, hχ5, hB5C] at h; rw [h]
    norm_num
  have hF0_eq : F_alg 0 = (PowerSeries.X - PowerSeries.C (5 : ℤ_[5]) : ℤ_[5]⟦X⟧) := by simp [F_alg]
  obtain ⟨U₀, hU₀⟩ : F_alg 0 ∣ G 0 := by
    rw [hF0_eq, show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) from rfl,
      X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero (prime_mem_maximalIdeal_padicInt 5)]
    refine padicIntToComplexHom_injective 5 ?_
    have hu1 : ((((padicOneAddP 5 ^ (1 + 2 * (0 : ℕ) : ℤ) : principalUnits ℤ_[5]) : ℤ_[5]ˣ) :
        ℤ_[5]) - 1) = (5 : ℤ_[5]) := by simp [coe_padicOneAddP]
    rw [map_zero, ← evalAtMaximalIdeal_congr hu1
      (coe_sub_one_mem_maximalIdeal (padicOneAddP 5 ^ (1 + 2 * (0 : ℕ) : ℤ)))
      (prime_mem_maximalIdeal_padicInt 5) (G 0)]
    simpa [InterpolatesKubotaLeopoldtOddWeight, hL0] using hinterp 0 0 (by decide)
  have hU₀_unit : IsUnit U₀ := by
    have hu5 : ((((padicOneAddP 5 ^ (1 + 2 * (2 : ℕ) : ℤ) : principalUnits ℤ_[5]) : ℤ_[5]ˣ) :
        ℤ_[5]) - 1) = (7775 : ℤ_[5]) := by
      change ((((padicOneAddP 5 : ℤ_[5]ˣ) ^ ((5 : ℕ) : ℤ)) : ℤ_[5]ˣ) : ℤ_[5]) - 1 = _
      rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_padicOneAddP]; norm_num
    have hG0_e2 : ev 2 (G 0) = (-1560 : ℤ_[5]) := padicIntToComplexHom_injective 5 (by
      have h2 := hinterp 0 2 (by decide)
      rw [InterpolatesKubotaLeopoldtOddWeight,
        show (-(2 * (2 : ℕ) : ℂ_[5])) = -(4 : ℂ_[5]) by norm_num, hL5] at h2
      rw [show padicIntToComplexHom 5 (ev 2 (G 0)) = -1560 from h2, map_neg, map_ofNat])
    have hev := congrArg (ev 2) hU₀
    rw [hG0_e2, map_mul, hF0_eq, map_sub, evalAtMaximalIdeal_X, evalAtMaximalIdeal_C, hu5] at hev
    exact isUnit_of_evalAtMaximalIdeal_isUnit _ (isUnit_of_mul_isUnit_right
      ((mul_left_cancel₀ (by norm_num : (5 : ℤ_[5]) ≠ 0) (by push_cast; linear_combination hev) :
        ((-312 : ℤ) : ℤ_[5]) = (1554 : ℤ_[5]) * ev 2 U₀) ▸
        isUnit_intCast_padic (p := 5) (z := -312) (by decide)))
  have hspan0 : Ideal.span {G 0} = Ideal.span {F_alg 0} :=
    Ideal.span_singleton_eq_span_singleton.mpr (hU₀ ▸ associated_mul_unit_right _ _ hU₀_unit).symm
  have hG1_unit : IsUnit (G 1) := isUnit_of_evalAtMaximalIdeal_isUnit _
    ((padicIntToComplexHom_injective 5 (by
      have h1 := hinterp 1 1 (by decide)
      rw [InterpolatesKubotaLeopoldtOddWeight,
        show (-(2 * (1 : ℕ) : ℂ_[5])) = -(2 : ℂ_[5]) by norm_num, hL3] at h1
      rw [show padicIntToComplexHom 5 (ev 1 (G 1)) = 12 from h1, map_intCast]; norm_num) :
        ev 1 (G 1) = ((12 : ℤ) : ℤ_[5])) ▸ isUnit_intCast_padic (p := 5) (z := 12) (by decide))
  have hspan1 : Ideal.span {G 1} = Ideal.span {F_alg 1} := by
    rw [Ideal.span_singleton_eq_top.mpr hG1_unit, show F_alg 1 = 1 from rfl,
      Ideal.span_singleton_one]
  have h0 := mu_lambda_quotient_linEis 5 1
  have hsub1 : Subsingleton (M 1) := Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
  have hpn1 : TauCeti.Iwasawa.IsPseudoNull ℤ_[5]⟦X⟧ (M 1) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mpr Finite.of_subsingleton
  have hchar1 : TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (M 1) = Ideal.span {F_alg 1} :=
    hpn1.charIdeal_eq_top.trans Ideal.span_singleton_one.symm
  have hspan_all : ∀ i : Fin 2, Ideal.span {G i} = Ideal.span {F_alg i} := fun i ↦ by
    fin_cases i <;> first | exact hspan0 | exact hspan1
  let ω (n : ℕ) := Iwasawa.omegaSeries 5 ℤ_[5] n
  have hfinM : ∀ (i : Fin 2) (n : ℕ), Finite (QuotSMulTop (ω n) (M i)) := fun i n ↦ by
    fin_cases i
    · exact finite_omega_quotient_linEis (p := 5) (k := 1) le_rfl n
    · have _ : Subsingleton (QuotSMulTop (ω n) (M 1)) :=
        Function.Surjective.subsingleton (Submodule.mkQ_surjective _); exact Finite.of_subsingleton
  have heqMG := fun (i : Fin 2) (n : ℕ) ↦ quotSMulTopEquivOfIdealEq (ω n) (hspan_all i).symm
  have hGμ := fun i : Fin 2 ↦ kubotaLeopoldtIwasawaSeries_muInvariant_eq_zero (p := 5) (d := 4)
    (by decide) (by decide) (dyadicChiFour ℤ_[5]) (dyadicChiFour_neg_one ℤ_[5]) i.val
  have hmc := iwasawaMainConjecture_charIdeal_eq_kubotaLeopoldt (p := 5) (by decide) (O := ℤ_[5])
    (padicIntToComplexHom 5) (padicOneAddP 5) (S := Fin 2) (fun _ ↦ 4) (fun _ ↦ χ₄C) (fun i ↦ i.val)
    (M := M) G (fun i ↦ (hGμ i).2)
    (fun i ↦ by rw [hspan_all i]; fin_cases i <;> first | exact h0.2.2.1.ge | exact hchar1.ge)
    (fun i ↦ (hGμ i).1) hfinM (fun i n ↦ Finite.of_equiv _ (heqMG i n).toEquiv) (C := 0) (N₀ := 0)
    (fun n _ ↦ by
      have heq : ∀ i : Fin 2, Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) (M i)) =
          Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) (ℤ_[5]⟦X⟧ ⧸ Ideal.span {G i})) :=
        fun i ↦ Nat.card_congr (heqMG i n).toEquiv
      simp [heq]) hinterp
  have hpnf : ∀ i : Fin 2, TauCeti.Iwasawa.IsPseudoNullFree ℤ_[5]⟦X⟧ (M i) := fun i ↦ by
    fin_cases i
    · exact isPseudoNullFree_quotient_linEis 5 1
    · exact ⟨fun S _ ↦ Submodule.ext fun x ↦ by simp [hsub1.elim x (0 : M 1)]⟩
  have hBrat : -(oddCharModFour.generalizedBernoulli 5) / 5 = (5 / 2 : ℚ) := by
    rw [oddCharModFour_generalizedBernoulli_values.2.2]; norm_num
  have hval5 : padicValRat 5 (-(oddCharModFour.generalizedBernoulli 5) / 5) = 1 := by
    rw [hBrat, padicValRat.div (by norm_num) (by norm_num),
      show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      show multiplicity 5 5 = 1 by nth_rw 2 [← pow_one 5]; simp,
      multiplicity_five_of_not_dvd (by decide)]; norm_num
  have h2u : IsUnit (2 : ℤ_[5]) := isUnit_intCast_padic (p := 5) (z := 2) (by decide)
  let L_alg : ℤ_[5] := (5 : ℤ_[5]) * ((h2u.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5])
  have hL_coe : (L_alg : ℚ_[5]) = ((5 / 2 : ℚ) : ℚ_[5]) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℚ_[5]) ≠ 0)
    rw [show (2 : ℚ_[5]) * (L_alg : ℚ_[5]) = ((2 * L_alg : ℤ_[5]) : ℚ_[5]) by push_cast; rfl,
      show (2 : ℤ_[5]) * L_alg = 5 by
        rw [show (2 : ℤ_[5]) * L_alg = 5 * ((2 : ℤ_[5]) * (h2u.unit⁻¹ : ℤ_[5]ˣ)) by
          dsimp only [L_alg]; ring, h2u.mul_val_inv, mul_one],
      show ((5 : ℤ_[5]) : ℚ_[5]) = 5 from map_ofNat PadicInt.Coe.ringHom 5]
    push_cast; ring
  have : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[5]⟦X⟧
      (ℤ_[5]⟦X⟧ ⧸ Ideal.span {(linEis 5 1 : ℤ_[5]⟦X⟧)}) := isPseudoNullFree_quotient_linEis 5 1
  obtain ⟨hlenZ, hcard⟩ := bernoulli_twist_padicValRat_eq_iwasawaLength (p := 5) (by decide)
    (padicOneAddP 5) χ₄C (e := 2) (by decide) h0.2.1
    (show TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (ℤ_[5]⟦X⟧ ⧸ Ideal.span {(linEis 5 1 : ℤ_[5]⟦X⟧)}) =
      Ideal.span {G 0} from (hmc 0).1) (hinterp 0 2 (by decide)) (χp := 1) (L_alg := L_alg)
    (L_rat := 5 / 2) (by rw [map_one, hχ5]) (by norm_num) hL_coe
    (by rw [show 1 + 2 * 2 = 5 from rfl, hB5C]; push_cast; ring)
  rw [← hBrat, hval5] at hlenZ hcard
  exact ⟨fun i ↦ ⟨(hmc i).1, (hmc i).2.2.2.2.2 (hpnf i), (hmc i).2.1, (hmc i).2.2.1,
      fun e he ↦ (hmc i).2.2.2.2.1 e he⟩, hspan0, hG1_unit,
    by rw [← (hmc 0).2.2.1]; exact h0.2.2.2.2.2.2,
    by rw [← (hmc 1).2.2.1]; exact hpn1.lambdaInvariant_eq_zero, hL5, by exact_mod_cast hlenZ,
    by rwa [show (5 : ℕ) ^ (1 : ℤ).toNat = 5 from rfl] at hcard, hval5⟩

/-- **Closed `0`-Binder Witness 2 (Regular Length-$0$ Witness, $p = 5$, $\chi_3$, $e = 1$)**:
$L_5(-2, \chi_3 \omega_5^3) = -52 / 9$, $v_5(-B_{3, \chi_3} / 3) = 0$, length $0$ on `PUnit.{1}`. -/
theorem ground_regular_chi3_five_weight3_length_zero :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let χ₃C : DirichletCharacter ℂ_[5] 3 := oddCharModThree.ringHomComp (algebraMap ℚ ℂ_[5])
    PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₃C 1) (-(2 : ℂ_[5])) =
        (-52 / 9 : ℂ_[5]) ∧
      padicValRat 5 (-(oddCharModThree.generalizedBernoulli 3) / 3) = 0 ∧
      (Module.length ℤ_[5] (QuotSMulTop (twistSeries
        ((((padicOneAddP 5 ^ (-(1 + 2 * 1 : ℤ)) : principalUnits ℤ_[5]) : ℤ_[5]ˣ) : ℤ_[5])))
        PUnit.{1})).toNat = 0 := by
  intro _ χ₃C
  have hB3C : χ₃C.generalizedBernoulli 3 = (2 / 3 : ℂ_[5]) := by
    simpa [χ₃C, oddCharModThree_generalizedBernoulli_three] using
      (DirichletCharacter.map_generalizedBernoulli oddCharModThree (Algebra.ofId ℚ ℂ_[5]) 3).symm
  have hχ5 : χ₃C ((5 : ℕ) : ZMod 3) = -1 := by
    change algebraMap ℚ ℂ_[5] (oddCharModThree ((5 : ℕ) : ZMod 3)) = -1
    rw [show ((5 : ℕ) : ZMod 3) = 2 by decide, oddCharModThree_apply_two, map_neg, map_one]
  refine ⟨?_, ?_, by rw [Module.length_eq_zero_iff.mpr
      (Function.Surjective.subsingleton (Submodule.mkQ_surjective _)), ENat.toNat_zero]⟩
  · have h := padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli (p := 5) (by decide) χ₃C 1
    rw [show (-(2 * (1 : ℕ) : ℂ_[5])) = -(2 : ℂ_[5]) by norm_num, hχ5, hB3C] at h; rw [h]; norm_num
  · rw [oddCharModThree_generalizedBernoulli_three,
      show -(2 / 3 : ℚ) / 3 = -(2 / 9 : ℚ) by norm_num, padicValRat.neg,
      padicValRat.div (by norm_num) (by norm_num), show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat, show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_five_of_not_dvd (by decide), multiplicity_five_of_not_dvd (by decide)]; norm_num

/-- **Drop-One Sharpness Counterexample 1 (Necessity of One-Sided Divisibility)**. -/
theorem sharpness_drop_oneSidedDivisibility_swapped_eigenspaces :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f₀ : ℤ_[5]⟦X⟧ :=
      ((Polynomial.X - Polynomial.C ((1 * 5 : ℕ) : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧)
    let f₁ : ℤ_[5]⟦X⟧ :=
      ((Polynomial.X - Polynomial.C ((2 * 5 : ℕ) : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧)
    let G : Fin 2 → ℤ_[5]⟦X⟧ := ![f₁, f₀]
    let M : Fin 2 → Type := fun i ↦ ℤ_[5]⟦X⟧ ⧸ Ideal.span {![f₀, f₁] i}
    (∀ i : Fin 2, (G i).muInvariant = 0) ∧
      (∀ n : ℕ,
        (∑ i : Fin 2, (padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n)
          (M i))) : ℤ)) =
        (∑ i : Fin 2, (padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n)
          (ℤ_[5]⟦X⟧ ⧸ Ideal.span {G i}))) : ℤ))) ∧
      (∀ i : Fin 2, TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (M i) ≠ Ideal.span {G i}) := by
  intro _ f₀ f₁ G M
  have h0 := mu_lambda_quotient_linEis 5 1; have h1 := mu_lambda_quotient_linEis 5 2
  have hneq_span : Ideal.span {f₀} ≠ Ideal.span {f₁} := fun heq ↦ by
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp heq
    have hc := congrArg PowerSeries.constantCoeff hu; have hc1 := congrArg (PowerSeries.coeff 1) hu
    have h0' : PowerSeries.constantCoeff f₀ = -5 := by simp [f₀]
    have hdiv5 : ((u : ℤ_[5]⟦X⟧).constantCoeff) = 2 := by
      rw [map_mul, h0', show PowerSeries.constantCoeff f₁ = -10 by simp [f₁]] at hc
      exact mul_left_cancel₀ (by norm_num : (-5 : ℤ_[5]) ≠ 0) (by linear_combination hc)
    rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))] at hc1
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, h0', hdiv5,
      show PowerSeries.coeff 1 f₀ = 1 by simp [f₀],
      show PowerSeries.coeff 1 f₁ = 1 by simp [f₁]] at hc1
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one)
      ((by linear_combination -hc1 : (5 : ℤ_[5]) * PowerSeries.coeff 1 (u : ℤ_[5]⟦X⟧) = 1) ▸
        (maximalIdeal ℤ_[5]).mul_mem_right _ (prime_mem_maximalIdeal_padicInt 5))
  refine ⟨fun i ↦ by fin_cases i <;> first | exact h1.2.2.2.1 | exact h0.2.2.2.1, fun n ↦ by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, M, G]
    exact add_comm _ _, ?_⟩
  intro i; fin_cases i
  · change TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (ℤ_[5]⟦X⟧ ⧸ Ideal.span {f₀}) ≠ Ideal.span {f₁}
    rw [h0.2.2.1]; exact hneq_span
  · change TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (ℤ_[5]⟦X⟧ ⧸ Ideal.span {f₁}) ≠ Ideal.span {f₀}
    rw [h1.2.2.1]; exact hneq_span.symm

/-- **Drop-One Sharpness Counterexample 2 (Necessity of ACNF Valuation Sum)**. -/
theorem sharpness_drop_acnfSum_strict_divisibility :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f : ℤ_[5]⟦X⟧ :=
      ((Polynomial.X - Polynomial.C ((1 * 5 : ℕ) : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧)
    let M := ℤ_[5]⟦X⟧ ⧸ Ideal.span {f}; let G : ℤ_[5]⟦X⟧ := f ^ 2
    Ideal.span {G} ≤ TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ M ∧ G.muInvariant = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M = 1 ∧ G.lambdaInvariant = 2 ∧
      TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ M ≠ Ideal.span {G} := by
  intro _ f M G; have h0 := mu_lambda_quotient_linEis 5 1
  have hlamG : G.lambdaInvariant = 2 := by
    rw [show G = f * f from sq f, PowerSeries.lambdaInvariant_mul h0.1 h0.1, h0.2.2.2.2.1]
  exact ⟨by rw [h0.2.2.1, Ideal.span_singleton_le_span_singleton]; exact dvd_pow_self f (by decide),
    by rw [show G = f * f from sq f, PowerSeries.muInvariant_mul, h0.2.2.2.1, zero_add],
    h0.2.2.2.2.2.2, hlamG, fun heq ↦ by
      have hlam := (mu_lambda_eq_of_charIdeal_eq_span h0.2.1 heq).2.2
      rw [hlamG, h0.2.2.2.2.2.2] at hlam; exact absurd hlam (by decide)⟩

/-- **Drop-One Sharpness Counterexample 3 (Necessity of $e \ge 1$ — Trivial Zero at $e = 0$)**. -/
theorem sharpness_drop_posWeight_trivialZero_eulerFactor :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let χ₄C : DirichletCharacter ℂ_[5] 4 := oddCharModFour.ringHomComp (algebraMap ℚ ℂ_[5])
    χ₄C ((5 : ℕ) : ZMod 4) = 1 ∧ 1 - χ₄C ((5 : ℕ) : ZMod 4) * ((5 : ℕ) : ℂ_[5]) ^ (2 * 0) = 0 ∧
      -(oddCharModFour.generalizedBernoulli 1) ≠ 0 ∧
      PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₄C 0) 0 = 0 := by
  intro _ χ₄C
  have hχ5 : χ₄C ((5 : ℕ) : ZMod 4) = 1 := by rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, map_one]
  have heuler0 : 1 - χ₄C ((5 : ℕ) : ZMod 4) * ((5 : ℕ) : ℂ_[5]) ^ (2 * 0) = 0 := by
    rw [hχ5]; norm_num
  exact ⟨hχ5, heuler0, by rw [oddCharModFour_generalizedBernoulli_values.1]; norm_num, by
    have h := padicLFunction_oddWeight_eq_euler_mul_generalizedBernoulli (p := 5) (by decide) χ₄C 0
    rw [show (-(2 * (0 : ℕ) : ℂ_[5])) = 0 by norm_num, heuler0, zero_mul] at h; exact h⟩

/-- **Drop-One Sharpness Counterexample 4 (Necessity of Odd Character Parity)**. -/
theorem sharpness_drop_oddParity_evenChar_vanishes :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let χ₁ : DirichletCharacter ℂ_[5] 1 := 1
    χ₁.Even ∧ (oddWeightTeichmullerTwist 5 χ₁ 1).Odd ∧
      PadicComplex.padicLFunction 5 (oddWeightTeichmullerTwist 5 χ₁ 1) (-(2 : ℂ_[5])) = 0 := by
  intro _ χ₁
  have heven : χ₁.Even := by
    rw [DirichletCharacter.Even, Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have hodd := oddWeightTeichmullerTwist_odd_of_even 5 heven 1
  have _ : NeZero (1 * teichmullerConductor 5) := ⟨by decide⟩
  exact ⟨heven, hodd, PadicComplex.padicLFunction_eq_zero_of_odd hodd (by
    rw [norm_neg, show (2 : ℂ_[5]) = 1 + 1 by norm_num]
    exact ((IsUltrametricDist.norm_add_le_max (1 : ℂ_[5]) 1).trans (by simp)).trans_lt
      one_lt_padicPowerRadius)⟩

/-- **Drop-One Sharpness Counterexample 5 (Necessity of `IsPseudoNullFree`)**: adding
$P = \mathbb{Z}_5\llbracket X \rrbracket / \mathfrak{m}$ to $M_0 = \Lambda / (X - 5)$ preserves
$\mathrm{char} = (X - 5)$ while raising $\theta_{-5}$-coinvariant length from $1$ to $2$. -/
theorem sharpness_drop_pseudoNullFree_extra_torsion_length :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let F₀ : ℤ_[5]⟦X⟧ :=
      ((Polynomial.X - Polynomial.C ((1 * 5 : ℕ) : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧)
    let M₀ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {F₀}; let P := ℤ_[5]⟦X⟧ ⧸ maximalIdeal ℤ_[5]⟦X⟧
    let θ₅ := twistSeries
      ((((padicOneAddP 5 ^ (-(1 + 2 * 2 : ℤ)) : principalUnits ℤ_[5]) : ℤ_[5]ˣ) : ℤ_[5]))
    TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (M₀ × P) = Ideal.span {F₀} ∧
      ¬ TauCeti.Iwasawa.IsPseudoNullFree ℤ_[5]⟦X⟧ (M₀ × P) ∧
      (Module.length ℤ_[5] (QuotSMulTop θ₅ (M₀ × P))).toNat = 2 ∧
      (Module.length ℤ_[5] (QuotSMulTop θ₅ (M₀ × P))).toNat ≠
        (padicValRat 5 (-(oddCharModFour.generalizedBernoulli 5) / 5)).toNat := by
  intro _ F₀ M₀ P θ₅; obtain ⟨_, htors0, hchar0, _, _, _, _⟩ := mu_lambda_quotient_linEis 5 1
  have hP_pn : TauCeti.Iwasawa.IsPseudoNull ℤ_[5]⟦X⟧ P :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun _ h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem
        (h𝔮 ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦
          (IsLocalRing.notMem_maximalIdeal.mpr (hu.map PowerSeries.constantCoeff))
            (by simpa using prime_mem_maximalIdeal_padicInt 5))))
        (h𝔮 ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦
          not_isUnit_zero (M₀ := ℤ_[5]) (by simpa using hu.map PowerSeries.constantCoeff))))
  have hP_nt : Nontrivial P :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal ℤ_[5]⟦X⟧).ne_top
  have htors_prod : Module.IsTorsion ℤ_[5]⟦X⟧ (M₀ × P) := fun ⟨a, b⟩ ↦ by
    have hP_tors := hP_pn.isTorsion
    obtain ⟨r₁, hr₁⟩ := @htors0 a; obtain ⟨r₂, hr₂⟩ := @hP_tors b
    refine ⟨r₁ * r₂, Prod.ext ?_ ?_⟩
    · change (r₁.1 * r₂.1) • a = 0; rw [mul_comm, mul_smul, show r₁.1 • a = 0 from hr₁, smul_zero]
    · change (r₁.1 * r₂.1) • b = 0; rw [mul_smul, show r₂.1 • b = 0 from hr₂, smul_zero]
  have hex_mp : Function.Exact (LinearMap.inl ℤ_[5]⟦X⟧ M₀ P) (LinearMap.snd ℤ_[5]⟦X⟧ M₀ P) :=
    fun ⟨a, b⟩ ↦ ⟨fun hb ↦ ⟨a, Prod.ext rfl hb.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩
  have hchar_prod : TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ (M₀ × P) = Ideal.span {F₀} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact htors_prod hex_mp
      LinearMap.inl_injective Prod.snd_surjective, hchar0, hP_pn.charIdeal_eq_top, Ideal.mul_top]
  have hnot_pnf : ¬ TauCeti.Iwasawa.IsPseudoNullFree ℤ_[5]⟦X⟧ (M₀ × P) := fun hpnf ↦ by
    let inr := LinearMap.inr ℤ_[5]⟦X⟧ M₀ P; obtain ⟨y, hy⟩ := exists_ne (0 : P)
    have hmem : (0, y) ∈ LinearMap.range inr := ⟨y, rfl⟩
    rw [hpnf.eq_bot_of_isPseudoNull _
      (hP_pn.of_surjective inr.rangeRestrict inr.surjective_rangeRestrict),
      Submodule.mem_bot] at hmem; exact hy (congrArg Prod.snd hmem)
  have hθ_mem : θ₅ ∈ maximalIdeal ℤ_[5]⟦X⟧ := twistSeries_mem_maximalIdeal
    (coe_sub_one_mem_maximalIdeal (padicOneAddP 5 ^ (-(1 + 2 * 2 : ℤ))))
  have hP_len : Module.length ℤ_[5] P = 1 := Module.length_eq_one_iff.mpr
    { eq_bot_or_eq_top := fun N ↦ (em (N = ⊥)).imp_right fun hne ↦ eq_top_iff.mpr fun y _ ↦ by
        obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        obtain ⟨fx, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨fy, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hcfx : IsUnit (PowerSeries.constantCoeff fx) :=
          (IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
            hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)).map PowerSeries.constantCoeff
        set c : ℤ_[5] := PowerSeries.constantCoeff fy * ((hcfx.unit⁻¹ : ℤ_[5]ˣ) : ℤ_[5])
        have hcf0 : PowerSeries.constantCoeff (fy - PowerSeries.C c * fx) = 0 := by
          rw [map_sub, map_mul, PowerSeries.constantCoeff_C]; simp [c, mul_assoc]
        have h := Ideal.Quotient.eq_zero_iff_mem.mpr (show fy - PowerSeries.C c * fx ∈
            maximalIdeal ℤ_[5]⟦X⟧ by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact fun hu ↦ not_isUnit_zero (hcf0 ▸ hu.map PowerSeries.constantCoeff))
        rw [map_sub, sub_eq_zero,
          show PowerSeries.C c * fx = c • fx from (Algebra.smul_def c fx).symm] at h
        rw [h.trans (Submodule.Quotient.mk_smul (maximalIdeal ℤ_[5]⟦X⟧) c fx)]
        exact N.smul_mem c hxN }
  have hlen_M0 : Module.length ℤ_[5] (QuotSMulTop θ₅ M₀) = 1 := by
    have ht : (Module.length ℤ_[5] (QuotSMulTop θ₅ M₀)).toNat = 1 :=
      ground_mainConjecture_chi4_five_twoBranch_and_length.2.2.2.2.2.2.1
    have hne : Module.length ℤ_[5] (QuotSMulTop θ₅ M₀) ≠ ⊤ := fun h ↦ by simp [h] at ht
    rw [← ENat.natCast_toNat hne, ht, Nat.cast_one]
  have hlen_QP : Module.length ℤ_[5] (QuotSMulTop θ₅ P) = 1 := by
    rw [((Submodule.quotEquivOfEqBot _ (eq_bot_iff.mpr fun y hy ↦ by
      rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy with ⟨z, -, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right f _ hθ_mem))).restrictScalars
      ℤ_[5]).length_eq, hP_len]
  have hlen_prod : Module.length ℤ_[5] (QuotSMulTop θ₅ (M₀ × P)) = 2 := by
    rw [Module.length_eq_add_of_exact
      ((QuotSMulTop.map θ₅ (LinearMap.inl ℤ_[5]⟦X⟧ M₀ P)).restrictScalars ℤ_[5])
      ((QuotSMulTop.map θ₅ (LinearMap.snd ℤ_[5]⟦X⟧ M₀ P)).restrictScalars ℤ_[5])
      (Function.LeftInverse.injective (g := QuotSMulTop.map θ₅ (LinearMap.fst ℤ_[5]⟦X⟧ M₀ P))
        fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl)
      (QuotSMulTop.map_surjective θ₅ Prod.snd_surjective)
      (quotSMulTop_map_exact θ₅ hex_mp Prod.snd_surjective), hlen_M0, hlen_QP]; rfl
  exact ⟨hchar_prod, hnot_pnf, by rw [hlen_prod]; rfl, by
    rw [hlen_prod, ground_mainConjecture_chi4_five_twoBranch_and_length.2.2.2.2.2.2.2.2]; decide⟩

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
