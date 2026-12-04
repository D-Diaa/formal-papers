/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.ZetaValues
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenKummerCong
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicMeas
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.DirichletCharacter.LValues
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Kubota–Leopoldt $p$-Adic $L$-Values, Nonvanishing, and Archimedean Bernoulli Bounds

Foundational textbook module underlying odd-character $p$-adic $L$-value divisibility and
coalescent modulus bounds, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Teichmüller Splitting & Kubota–Leopoldt $p$-Adic $L$-Function**: normalized $\ell$-adic
   valuation $v_\ell(x) = -\log \|x\| / \log \ell$, Teichmüller decomposition
   $\mathbb{Z}_\ell^\times \cong \mu_{\ell - 1} \times (1 + \ell\mathbb{Z}_\ell)$, continuous
   principal-unit exponentiation $u^s$ for $s \in \mathbb{Z}_\ell$, the Kubota–Leopoldt $p$-adic
   $L$-function $L_\ell(s, \psi \omega^a)$, exact negative-integer interpolation
   $L_\ell(1 - k, \psi \omega^a) = -(1 - \psi(\ell)\ell^{k - 1}) B_{k, \psi} / k$, and the exact
   odd-weight valuation identity
   $v_\ell(L_\ell(1 - (2m + 1), \psi \omega^{2m + 1})) = v_\ell(B_{2m + 1, \psi} / (2m + 1))$.
2. **Unconditional Odd-Weight Nonvanishing, Fourier–Stirling Bounds, & Integral Denominators**:
   level-raising Euler-factor formula for $B_{k, \chi}$, unconditional nonvanishing
   $B_{2m + 1, \psi} \neq 0$ for every odd character $\psi \bmod M$ ($m \ge 1$, or primitive at
   $m = 0$), Fourier–Stirling estimate $|B_k(x)| \le k! / 2^k$ ($k \ge 2$), Archimedean bound
   $\|B_{k, \chi}\| \le k! \, M^k / 2^k$, and integrality of $(n + 1)! \, B_n$ and
   $M (k + 1)! \, B_{k, \psi}$ over $\mathbb{Z}$.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 4 and 5.
* T. Kubota and H.-W. Leopoldt, *Eine $p$-adische Theorie der Zetawerte. I*, J. Reine Angew.
  Math. **214/215** (1964), 328–339.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Nat Polynomial Real

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Teichmüller Splitting, Kubota–Leopoldt $p$-Adic $L$-Values, and Exact Valuations -/

section KubotaLeopoldtAndValuation

private lemma bb_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private lemma bb_norm_ratCast_eq {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (q : ℚ) : ‖algebraMap ℚ K q‖ = ‖(q : ℚ_[ℓ])‖ := by
  have hcomp : algebraMap ℚ K q = algebraMap ℚ_[ℓ] K (q : ℚ_[ℓ]) := by
    have h := RingHom.congr_fun
      (Subsingleton.elim (algebraMap ℚ K) ((algebraMap ℚ_[ℓ] K).comp (algebraMap ℚ ℚ_[ℓ]))) q
    simp [eq_ratCast] at h ⊢
  rw [hcomp, norm_algebraMap']

private lemma bb_norm_dirichletChar_le_one {M : ℕ} [NeZero M] {K : Type*} [NormedField K]
    (χ : DirichletCharacter K M) (a : ZMod M) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : ‖χ (u : ZMod M)‖ ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one, norm_one]
    by_contra hgt
    linarith [one_lt_pow₀ (lt_of_not_ge hgt) (Nat.ne_of_gt (Fintype.card_pos (α := (ZMod M)ˣ)))]
  · rw [χ.map_nonunit hu, norm_zero]; norm_num

private lemma bb_norm_dirichletChar_eq_one_of_isUnit {M : ℕ} [NeZero M] {K : Type*} [NormedField K]
    (χ : DirichletCharacter K M) {a : ZMod M} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hle1 : ‖χ (u : ZMod M)‖ ≤ 1 := bb_norm_dirichletChar_le_one χ (u : ZMod M)
  have hle2 : ‖χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M)‖ ≤ 1 :=
    bb_norm_dirichletChar_le_one χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M)
  have hmul : ‖χ (u : ZMod M)‖ * ‖χ ((u⁻¹ : (ZMod M)ˣ) : ZMod M)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  linarith [mul_le_of_le_one_right (norm_nonneg (χ (u : ZMod M))) hle2]

private lemma bb_log_prime_pos {ℓ : ℕ} [Fact ℓ.Prime] : 0 < Real.log (ℓ : ℝ) :=
  Real.log_pos (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)

/-- The real-valued normalized $\ell$-adic valuation $v_\ell(x) = -\log \|x\| / \log \ell$ on a
normed field $K$ extending $\mathbb{Q}_\ell$. On nonzero rationals it equals `padicValRat ℓ`. -/
@[expose] def bernDivPadicVal (ℓ : ℕ) {K : Type*} [NormedField K] (x : K) : ℝ :=
  -Real.log ‖x‖ / Real.log (ℓ : ℝ)

/-- Explicit logarithmic characterization of `bernDivPadicVal`. -/
theorem bernDiv_padicVal_eq (ℓ : ℕ) {K : Type*} [NormedField K] (x : K) :
    bernDivPadicVal ℓ x = -Real.log ‖x‖ / Real.log (ℓ : ℝ) := rfl

/-- On every nonzero rational $q \in \mathbb{Q}^\times$, `bernDivPadicVal ℓ (q : ℚ_[ℓ])` equals
`padicValRat ℓ q`. -/
@[simp]
theorem bernDiv_padicVal_ratCast {ℓ : ℕ} [Fact ℓ.Prime] {q : ℚ} (hq : q ≠ 0) :
    bernDivPadicVal ℓ (q : ℚ_[ℓ]) = (padicValRat ℓ q : ℝ) := by
  have hlog : Real.log (ℓ : ℝ) ≠ 0 := bb_log_prime_pos.ne'
  rw [bernDivPadicVal, Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq),
    Padic.valuation_ratCast, Real.log_zpow, Int.cast_neg]; field_simp [hlog]

/-- Any nonzero element in the closed unit ball has nonnegative $\ell$-adic valuation. -/
theorem bernDiv_padicVal_nonneg_of_norm_le_one {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    {x : K} (hx : x ≠ 0) (hle : ‖x‖ ≤ 1) : 0 ≤ bernDivPadicVal ℓ x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hx).le hle)) bb_log_prime_pos.le

/-- `bernDivPadicVal ℓ` is additive on nonzero products. -/
theorem bernDiv_padicVal_mul {ℓ : ℕ} {K : Type*} [NormedField K]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    bernDivPadicVal ℓ (x * y) = bernDivPadicVal ℓ x + bernDivPadicVal ℓ y := by
  rw [bernDivPadicVal, bernDivPadicVal, bernDivPadicVal, norm_mul,
    Real.log_mul (norm_pos_iff.mpr hx).ne' (norm_pos_iff.mpr hy).ne']; ring

/-- The Teichmüller component $\omega_\ell(u) \in \mu_{\ell - 1}(\mathbb{Z}_\ell)$ from the
splitting $\mathbb{Z}_\ell^\times \cong \mu_{\ell - 1} \times (1 + \ell\mathbb{Z}_\ell)$. -/
@[expose] def bernDivTeichmuller (ℓ : ℕ) [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]ˣ :=
  ((TauCeti.padicIntUnitsEquivProd ℓ u).1 : ℤ_[ℓ]ˣ)

/-- The principal-unit diamond component $\langle u \rangle \in 1 + \ell\mathbb{Z}_\ell$ from the
Teichmüller splitting. -/
@[expose] def bernDivDiamond (ℓ : ℕ) [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) : TauCeti.unitsPrincipal ℓ 1 :=
  (TauCeti.padicIntUnitsEquivProd ℓ u).2

/-- Every $\ell$-adic unit factors as $u = \omega_\ell(u) \cdot \langle u \rangle$. -/
@[simp]
theorem bernDiv_teichmuller_mul_diamond {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) :
    bernDivTeichmuller ℓ u * (bernDivDiamond ℓ u : ℤ_[ℓ]ˣ) = u := by
  have h := (TauCeti.padicIntUnitsEquivProd ℓ).symm_apply_apply u
  rwa [TauCeti.padicIntUnitsEquivProd_symm_apply] at h

/-- The Teichmüller component is an $(\ell - 1)$-st root of unity in $\mathbb{Z}_\ell^\times$. -/
theorem bernDiv_teichmuller_pow_pred {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) :
    bernDivTeichmuller ℓ u ^ (ℓ - 1) = 1 :=
  (mem_rootsOfUnity (ℓ - 1) _).mp (TauCeti.padicIntUnitsEquivProd ℓ u).1.2

/-- The canonical unit in $\mathbb{Z}_\ell^\times$ determined by a natural number $a$ with
$\ell \nmid a$. -/
@[expose] def bernDivUnitOfNotDvd {ℓ a : ℕ} [Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) : ℤ_[ℓ]ˣ :=
  (PadicInt.isUnit_natCast_iff.mpr ha).unit

/-- The underlying $\ell$-adic integer of `bernDivUnitOfNotDvd ha` is `(a : ℤ_[ℓ])`. -/
@[simp]
theorem bernDiv_unitOfNotDvd_val {ℓ a : ℕ} [Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) :
    ((bernDivUnitOfNotDvd (ℓ := ℓ) ha : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (a : ℤ_[ℓ]) :=
  IsUnit.unit_spec (PadicInt.isUnit_natCast_iff.mpr ha)

/-- Continuous $\mathbb{Z}_\ell$-exponentiation $u^s = \lim_{n \to \infty} u^{s \bmod \ell^n}$
for a principal unit $u \in 1 + \ell\mathbb{Z}_\ell$ and $s \in \mathbb{Z}_\ell$. -/
@[expose] def bernDivPrincipalPow {ℓ : ℕ} [Fact ℓ.Prime]
    (u : TauCeti.unitsPrincipal ℓ 1) (s : ℤ_[ℓ]) : ℤ_[ℓ] :=
  limUnder atTop fun n : ℕ ↦ ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow n s).val

/-- The approximating powers $u^{s \bmod \ell^n}$ converge to `bernDivPrincipalPow u s` in
$\mathbb{Z}_\ell$. -/
theorem bernDiv_principalPow_tendsto {ℓ : ℕ} [Fact ℓ.Prime]
    (u : TauCeti.unitsPrincipal ℓ 1) (s : ℤ_[ℓ]) :
    Tendsto (fun n : ℕ ↦ ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow n s).val)
      atTop (nhds (bernDivPrincipalPow u s)) := by
  have hcauchy : CauchySeq fun n : ℕ ↦ ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow n s).val := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hℓ_gt1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hker : ((PadicInt.toZModPow n s).val : ℤ_[ℓ]) - s ∈
        RingHom.ker (PadicInt.toZModPow n) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    obtain ⟨e, he⟩ := hker
    have hmod : (((PadicInt.toZModPow n s).val : ℕ) : ZMod (ℓ ^ m)) =
        PadicInt.toZModPow m s := by
      have h0 : PadicInt.toZModPow m (((PadicInt.toZModPow n s).val : ℤ_[ℓ]) - s) = 0 := by
        rw [he, show (ℓ : ℤ_[ℓ]) ^ n = (ℓ : ℤ_[ℓ]) ^ m * (ℓ : ℤ_[ℓ]) ^ (n - m) by
          rw [← pow_add, Nat.add_sub_of_le hmn], mul_assoc, map_mul, ← Nat.cast_pow,
          map_natCast, ZMod.natCast_self, zero_mul]
      rwa [map_sub, map_natCast, sub_eq_zero] at h0
    have hdvd : ((ℓ ^ m : ℕ) : ℤ) ∣ ((PadicInt.toZModPow n s).val : ℤ) -
        ((PadicInt.toZModPow m s).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        hmod, ZMod.natCast_zmod_val, sub_self]
    have hle_val : (PadicInt.toZModPow m s).val ≤ (PadicInt.toZModPow n s).val := by
      by_contra hlt
      have hltmZ : ((PadicInt.toZModPow m s).val : ℤ) < ((ℓ ^ m : ℕ) : ℤ) := by
        exact_mod_cast ZMod.val_lt (PadicInt.toZModPow m s)
      have hpos : (0 : ℤ) < ((PadicInt.toZModPow m s).val : ℤ) -
          ((PadicInt.toZModPow n s).val : ℤ) := by omega
      have hdvd' : ((ℓ ^ m : ℕ) : ℤ) ∣ ((PadicInt.toZModPow m s).val : ℤ) -
          ((PadicInt.toZModPow n s).val : ℤ) := by rw [← neg_sub]; exact dvd_neg.mpr hdvd
      have hle := Int.le_of_dvd hpos hdvd'
      omega
    obtain ⟨q, hq⟩ : ℓ ^ m ∣ (PadicInt.toZModPow n s).val - (PadicInt.toZModPow m s).val :=
      Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub hle_val]; exact hdvd)
    have hpow_eq : ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow n s).val =
        ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow m s).val *
          (((u : ℤ_[ℓ]ˣ) ^ ℓ ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ q := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add, ← hq, Nat.add_sub_of_le hle_val]
    have hnorm_sub : ‖(((u : ℤ_[ℓ]ˣ) ^ ℓ ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ q - 1‖ ≤
        (ℓ : ℝ) ^ (-((1 + m : ℕ) : ℤ)) := by
      have hn1 := TauCeti.mem_unitsPrincipal_iff_norm.mp
        (Subgroup.pow_mem _ (TauCeti.pow_pow_mem_unitsPrincipal (by decide) u.2 m) q)
      rwa [Units.val_pow_eq_pow_val] at hn1
    rw [dist_eq_norm, norm_sub_rev, hpow_eq,
      show ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow m s).val *
          (((u : ℤ_[ℓ]ˣ) ^ ℓ ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ q -
        ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow m s).val =
        ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow m s).val *
          ((((u : ℤ_[ℓ]ˣ) ^ ℓ ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ q - 1) by ring, norm_mul]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
      hnorm_sub).trans_lt ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hℓ_gt1.le)
      (by omega : N ≤ 1 + m)).trans_lt hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [bernDivPrincipalPow, hL.limUnder_eq]

/-- On natural-number exponents $m \in \mathbb{N}$, `bernDivPrincipalPow u m = u ^ m`. -/
@[simp]
theorem bernDiv_principalPow_natCast {ℓ : ℕ} [Fact ℓ.Prime]
    (u : TauCeti.unitsPrincipal ℓ 1) (m : ℕ) :
    bernDivPrincipalPow u (m : ℤ_[ℓ]) = ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ m := by
  have hev : ∀ᶠ n in atTop,
      ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (PadicInt.toZModPow n (m : ℤ_[ℓ])).val =
        ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ m := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have hlt : m < ℓ ^ n :=
      (Nat.lt_pow_self (Fact.out : ℓ.Prime).one_lt).trans_le
        (Nat.pow_le_pow_right (Fact.out : ℓ.Prime).pos hn)
    rw [map_natCast, ZMod.val_natCast_of_lt hlt]
  exact tendsto_nhds_unique (bernDiv_principalPow_tendsto u (m : ℤ_[ℓ]))
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- **Kubota–Leopoldt $p$-Adic $L$-Function** $L_\ell(s, \psi \omega^a)$ for any prime $\ell$,
Dirichlet character $\psi \bmod M$, twist $a \in \mathbb{Z}$, and $s \in \mathbb{Z}_\ell$, defined
as $-\int_{\mathbb{Z}_\ell^\times} \omega_\ell(x)^{a - 1} \langle x \rangle^{-s} \, d\mu_\psi(x)$
via Riemann-sum limits against the twisted Bernoulli measure $\mu_\psi$. -/
@[expose] def bernDivKubotaLeopoldt {ℓ M : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[ℓ] K] (ψ : DirichletCharacter K M) (a : ℤ) (s : ℤ_[ℓ]) : K :=
  -limUnder atTop fun n : ℕ ↦
    ∑ u ∈ Finset.univ.filter (fun x : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ x.val),
      if hu : ℓ ∣ u.val then 0 else
        algebraMap ℚ_[ℓ] K
          ((((((bernDivTeichmuller ℓ (bernDivUnitOfNotDvd hu) ^ (a - 1) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
            bernDivPrincipalPow (bernDivDiamond ℓ (bernDivUnitOfNotDvd hu)) (-s) : ℤ_[ℓ]) :
            ℚ_[ℓ]))) *
          kummerCongTwistedMass ψ (n + 1) u

/-- **Kubota–Leopoldt Interpolation at Negative Integers**: for every prime $\ell$, nontrivial
$\psi \bmod M$ with $\gcd(M, \ell) = 1$, $k \ge 1$, and twist $a \in \mathbb{Z}$ with
$(\ell - 1) \mid (a - k)$ (in particular $a = k$),
$L_\ell(1 - k, \psi \omega^a) = -(1 - \psi(\ell) \ell^{k - 1}) B_{k, \psi} / k$. -/
theorem bernDiv_kubotaLeopoldt_eval_neg_int {ℓ M : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] {ψ : DirichletCharacter K M} (hψ : ψ ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {a : ℤ} (ha : ((ℓ - 1 : ℕ) : ℤ) ∣ a - (k : ℤ)) :
    bernDivKubotaLeopoldt ψ a (1 - (k : ℤ_[ℓ])) =
      -(kummerCongEulerFactor ψ ℓ k * ψ.generalizedBernoulli k / (k : K)) := by
  have hneg : -(1 - (k : ℤ_[ℓ])) = ((k - 1 : ℕ) : ℤ_[ℓ]) := by
    rw [neg_sub, Nat.cast_sub hk, Nat.cast_one]
  have hseq : ∀ n : ℕ,
      (∑ u ∈ Finset.univ.filter (fun x : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ x.val),
        if hu : ℓ ∣ u.val then 0 else
          algebraMap ℚ_[ℓ] K
            ((((((bernDivTeichmuller ℓ (bernDivUnitOfNotDvd hu) ^ (a - 1) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
              bernDivPrincipalPow (bernDivDiamond ℓ (bernDivUnitOfNotDvd hu))
                (-(1 - (k : ℤ_[ℓ]))) : ℤ_[ℓ]) : ℚ_[ℓ]))) *
            kummerCongTwistedMass ψ (n + 1) u) =
      ∑ u ∈ Finset.univ.filter (fun x : ZMod (ℓ ^ (n + 1)) ↦ ¬ ℓ ∣ x.val),
        (u.val : K) ^ (k - 1) * kummerCongTwistedMass ψ (n + 1) u := fun n ↦ by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hnd : ¬ ℓ ∣ u.val := (Finset.mem_filter.mp hu).2
    rw [dite_eq_right hnd, hneg, bernDiv_principalPow_natCast]
    obtain ⟨q, hq⟩ := ha
    have hteich : bernDivTeichmuller ℓ (bernDivUnitOfNotDvd hnd) ^ (a - 1) =
        bernDivTeichmuller ℓ (bernDivUnitOfNotDvd hnd) ^ (k - 1) := by
      rw [show a - 1 = ((k - 1 : ℕ) : ℤ) + ((ℓ - 1 : ℕ) : ℤ) * q by omega,
        zpow_add, zpow_mul, zpow_natCast, zpow_natCast, bernDiv_teichmuller_pow_pred,
        one_zpow, mul_one]
    rw [hteich, Units.val_pow_eq_pow_val, ← mul_pow, ← Units.val_mul,
      bernDiv_teichmuller_mul_diamond, bernDiv_unitOfNotDvd_val, PadicInt.coe_pow,
      PadicInt.coe_natCast, map_pow, map_natCast]
  rw [bernDivKubotaLeopoldt]; congr 1; simp_rw [hseq]
  exact (kummerCong_sieved_riemannSum_tendsto hM hψ hk).limUnder_eq

/-- **Exact $\ell$-Adic Valuation Identity for Odd-Weight Kubota–Leopoldt $L$-Values**: for any
prime $\ell$, nontrivial $\psi \bmod M$ with $\gcd(M, \ell) = 1$, $m \ge 1$, and
$(\ell - 1) \mid (a - (2m + 1))$ (in particular $a = 2m + 1$):
1. The Euler factor is an $\ell$-adic unit ($\|1 - \psi(\ell) \ell^{2m}\| = 1$);
2. $\|L_\ell(1 - (2m + 1), \psi \omega^a)\| = \|B_{2m + 1, \psi} / (2m + 1)\|$;
3. $v_\ell(L_\ell(1 - (2m + 1), \psi \omega^a)) = v_\ell(B_{2m + 1, \psi} / (2m + 1))$;
4. Whenever $B_{2m + 1, \psi} \neq 0$, $L_\ell(1 - (2m + 1), \psi \omega^a) \neq 0$ and
   $0 \le v_\ell(L_\ell(1 - (2m + 1), \psi \omega^a))$. -/
theorem bernDiv_kubotaLeopoldt_exact_valuation_odd {ℓ M m : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) (hm : 1 ≤ m) {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[ℓ] K] {ψ : DirichletCharacter K M} (hψ : ψ ≠ 1)
    {a : ℤ} (ha : ((ℓ - 1 : ℕ) : ℤ) ∣ a - ((2 * m + 1 : ℕ) : ℤ)) :
    ‖kummerCongEulerFactor ψ ℓ (2 * m + 1)‖ = 1 ∧
      ‖bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))‖ =
        ‖ψ.generalizedBernoulli (2 * m + 1) / ((2 * m + 1 : ℕ) : K)‖ ∧
      bernDivPadicVal ℓ (bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))) =
        bernDivPadicVal ℓ (ψ.generalizedBernoulli (2 * m + 1) / ((2 * m + 1 : ℕ) : K)) ∧
      (ψ.generalizedBernoulli (2 * m + 1) ≠ 0 →
        bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])) ≠ 0 ∧
        0 ≤ bernDivPadicVal ℓ (bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])))) := by
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hterm_lt : ‖-(ψ (ℓ : ZMod M) * (ℓ : K) ^ (2 * m))‖ < ‖(1 : K)‖ := by
    rw [norm_neg, norm_one, norm_mul, norm_pow,
      show (ℓ : K) = algebraMap ℚ K (ℓ : ℚ) by simp, bb_norm_ratCast_eq (ℓ := ℓ),
      Rat.cast_natCast, Padic.norm_p]
    exact (mul_le_of_le_one_left (by positivity) (bb_norm_dirichletChar_le_one ψ _)).trans_lt
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hℓ_gt1) (by omega))
  have heul : ‖kummerCongEulerFactor ψ ℓ (2 * m + 1)‖ = 1 := by
    rw [kummerCong_eulerFactor_apply, Nat.add_sub_cancel, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hterm_lt),
      max_eq_left hterm_lt.le, norm_one]
  have hnorm : ‖bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))‖ =
      ‖ψ.generalizedBernoulli (2 * m + 1) / ((2 * m + 1 : ℕ) : K)‖ := by
    rw [bernDiv_kubotaLeopoldt_eval_neg_int hM hψ (by omega) ha, norm_neg, mul_div_assoc,
      norm_mul, heul, one_mul]
  have hval : bernDivPadicVal ℓ (bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))) =
      bernDivPadicVal ℓ (ψ.generalizedBernoulli (2 * m + 1) / ((2 * m + 1 : ℕ) : K)) := by
    rw [bernDivPadicVal, bernDivPadicVal, hnorm]
  refine ⟨heul, hnorm, hval, fun hne ↦ ?_⟩
  have hLne : bernDivKubotaLeopoldt ψ a (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm, norm_ne_zero_iff]
    exact div_ne_zero hne (Nat.cast_ne_zero.mpr (by omega))
  exact ⟨hLne, bernDiv_padicVal_nonneg_of_norm_le_one hLne
    (hnorm ▸ kummerCong_carlitz_integrality_nontrivial hM hψ (by omega))⟩

end KubotaLeopoldtAndValuation

/-! ### 2. Unconditional Nonvanishing, Fourier–Stirling Estimates, and Denominator Clearing -/

section NonvanishingAndArchimedean

private lemma bb_zmod_sum_eq_range {N : ℕ} [NeZero N] {R : Type*} [AddCommMonoid R]
    (f : ZMod N → R) : ∑ a : ZMod N, f a = ∑ r ∈ Finset.range N, f (r : ZMod N) :=
  Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
    (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
    (fun r hr ↦ ⟨(r : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
    (fun a _ ↦ by rw [ZMod.natCast_zmod_val])

private lemma bb_sum_range_mul_reindex {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, f (i + j * m) =
      ∑ t ∈ Finset.range (m * n), f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm, mul_comm]

/-- **Level-Raising Formula for Generalized Bernoulli Numbers**: raising the level of a nontrivial
character $\chi \bmod N$ by a prime $q$ multiplies $B_{k, \chi}$ ($k \ge 2$) by $1$ if $q \mid N$
and by the Euler factor $1 - \chi(q) q^{k - 1}$ if $q \nmid N$. -/
theorem bernDiv_generalizedBernoulli_changeLevel_prime {N q k : ℕ} [NeZero N] [Fact q.Prime]
    [NeZero (N * q)] {K : Type*} [Field K] [CharZero K] {χ : DirichletCharacter K N} (hχ : χ ≠ 1)
    (hk : 2 ≤ k) :
    (χ.changeLevel (dvd_mul_right N q)).generalizedBernoulli k =
      (if q ∣ N then 1 else kummerCongEulerFactor χ q k) * χ.generalizedBernoulli k := by
  have hk1 : 1 ≤ k := by omega
  let F : ℕ → K := fun t ↦ ((N * q : ℕ) : K) ^ (k - 1) *
    χ.changeLevel (dvd_mul_right N q) (t : ZMod (N * q)) *
    algebraMap ℚ K ((Polynomial.bernoulli k).eval ((t : ℚ) / ((N * q : ℕ) : ℚ)))
  have htot : (χ.changeLevel (dvd_mul_right N q)).generalizedBernoulli k =
      ∑ a : ZMod (q ^ 1), ∑ r ∈ Finset.range N, F (a.val + r * q ^ 1) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ hk,
      Finset.mul_sum, bb_zmod_sum_eq_range]
    have h1 : ∑ t ∈ Finset.range (N * q),
          ((N * q : ℕ) : K) ^ (k - 1) * (χ.changeLevel (dvd_mul_right N q) (t : ZMod (N * q)) *
            algebraMap ℚ K ((Polynomial.bernoulli k).eval
              (((t : ZMod (N * q)).val : ℚ) / ((N * q : ℕ) : ℚ)))) =
        ∑ t ∈ Finset.range (N * q), F t :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp only [F, ZMod.val_natCast_of_lt (Finset.mem_range.mp ht), mul_assoc]
    rw [h1, mul_comm N q, show q * N = q ^ 1 * N by simp, ← bb_sum_range_mul_reindex (q ^ 1) N F,
      bb_zmod_sum_eq_range]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  rw [htot]
  by_cases hqN : q ∣ N
  · rw [ite_eq_left hqN, one_mul]
    have heq : ∀ (a : ZMod (q ^ 1)) (r : ℕ),
        χ.changeLevel (dvd_mul_right N q) ((a.val + r * q ^ 1 : ℕ) : ZMod (N * q)) =
          χ ((a.val + r * q ^ 1 : ℕ) : ZMod N) := fun a r ↦ by
      by_cases hc : Nat.Coprime (a.val + r * q ^ 1) N
      · exact DirichletCharacter.changeLevel_natCast_of_coprime _ _
          (hc.mul_right (hc.coprime_dvd_right hqN))
      · have hc' : ¬ Nat.Coprime (a.val + r * q ^ 1) (N * q) :=
          fun h ↦ hc h.coprime_mul_right_right
        rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]),
          MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    simp_rw [F, heq]
    have hlev := kummerCong_level_sum_generalizedBernoulli (ℓ := q) hχ hk1 1
    simpa only [pow_one] using hlev
  · rw [ite_eq_right hqN,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (q ^ 1) ↦ ¬ q ∣ x.val)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun x : ZMod (q ^ 1) ↦ ¬ ¬ q ∣ x.val),
        ∑ r ∈ Finset.range N, F (a.val + r * q ^ 1) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun r _ ↦ by
        have hd : q ∣ a.val + r * q ^ 1 :=
          dvd_add (not_not.mp (Finset.mem_filter.mp ha).2) (by rw [pow_one]; exact dvd_mul_left q r)
        have hnu : ¬ IsUnit ((a.val + r * q ^ 1 : ℕ) : ZMod (N * q)) := by
          rw [ZMod.isUnit_iff_coprime]; intro hc; exact (Fact.out : q.Prime).ne_one
            (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_mul_left q N)))
        simp only [F, MulChar.map_nonunit _ hnu, mul_zero, zero_mul]
    rw [h0, add_zero, Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun r _ ↦ by
      have hnd : ¬ q ∣ a.val + r * q ^ 1 := fun hd ↦ (Finset.mem_filter.mp ha).2
        ((Nat.dvd_add_left (by rw [pow_one]; exact dvd_mul_left q r)).mp hd)
      have hcopq : Nat.Coprime (a.val + r * q ^ 1) q :=
        ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hnd).symm
      change F (a.val + r * q ^ 1) =
        ((N * q ^ 1 : ℕ) : K) ^ (k - 1) * χ ((a.val + r * q ^ 1 : ℕ) : ZMod N) *
          algebraMap ℚ K ((Polynomial.bernoulli k).eval
            (((a.val + r * q ^ 1 : ℕ) : ℚ) / ((N * q ^ 1 : ℕ) : ℚ)))
      dsimp only [F]; rw [show N * q ^ 1 = N * q by simp]
      by_cases hcopN : Nat.Coprime (a.val + r * q ^ 1) N
      · rw [DirichletCharacter.changeLevel_natCast_of_coprime _ _ (hcopN.mul_right hcopq)]
      · have hnuN : ¬ IsUnit ((a.val + r * q ^ 1 : ℕ) : ZMod N) := by rwa [ZMod.isUnit_iff_coprime]
        have hnuNq : ¬ IsUnit ((a.val + r * q ^ 1 : ℕ) : ZMod (N * q)) := by
          rw [ZMod.isUnit_iff_coprime]; exact fun hc ↦ hcopN hc.coprime_mul_right_right
        rw [MulChar.map_nonunit _ hnuNq, MulChar.map_nonunit _ hnuN]]
    exact kummerCong_sieved_level_sum_generalizedBernoulli (ℓ := q) hχ hk1 0

private lemma bb_primitive_odd_generalizedBernoulli_ne_zero {N m : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.generalizedBernoulli (2 * m + 1) ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact DirichletCharacter.generalizedBernoulli_one_ne_zero χ hprim hodd
  · set k : ℕ := 2 * m + 1
    have hinv_odd : χ⁻¹ (-1) = -1 := by
      rw [MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]
    have hre : 1 < (k : ℂ).re := by simp [k]; omega
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun n ↦ χ⁻¹ (n : ZMod N)) (k : ℂ) n =
        χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ)) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, zero_zpow _ (by omega : -(k : ℤ) ≠ 0)]
      · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_natCast, ← zpow_natCast,
          ← zpow_neg]
    have hsum_pos : Summable fun n : ℕ ↦ χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ)) :=
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ⁻¹ hre).congr hterm_eq
    have hneg_term : ∀ n : ℕ,
        χ⁻¹ ((-(n : ℤ) : ℤ) : ZMod N) * ((-(n : ℤ) : ℤ) : ℂ) ^ (-(k : ℤ)) =
        χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ)) := fun n ↦ by
      rw [Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul, map_mul, hinv_odd, Int.cast_neg,
        Int.cast_natCast, neg_eq_neg_one_mul (n : ℂ), mul_zpow, zpow_neg, zpow_natCast,
        Odd.neg_one_pow ⟨m, rfl⟩, inv_neg, inv_one]; ring
    have hsum_int : Summable fun d : ℤ ↦ χ⁻¹ (d : ZMod N) * (d : ℂ) ^ (-(k : ℤ)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hsum_pos, hsum_pos.congr fun n ↦ (hneg_term n).symm⟩
    have hnat_neg := hsum_int.hasSum.nat_add_neg
    simp only [Int.cast_zero, zero_zpow _ (by omega : -(k : ℤ) ≠ 0), mul_zero, add_zero] at hnat_neg
    have h2 : HasSum (fun n : ℕ ↦ 2 * (χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ))))
        (∑' d : ℤ, χ⁻¹ (d : ZMod N) * (d : ℂ) ^ (-(k : ℤ))) :=
      hnat_neg.congr_fun fun n ↦ by
        rw [Int.cast_natCast, Int.cast_natCast, hneg_term n]; ring
    have hform := χ.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli hprim (by omega : 2 ≤ k)
    rw [← h2.tsum_eq, tsum_mul_left, ← show LSeries (fun n ↦ χ⁻¹ (n : ZMod N)) (k : ℂ) =
      ∑' n : ℕ, χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ)) by
        rw [LSeries]; exact tsum_congr hterm_eq] at hform
    intro hB0; rw [hB0, mul_zero] at hform
    exact mul_ne_zero (DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim
      (ZMod.isPrimitive_stdAddChar N))
      (mul_ne_zero (by norm_num) (DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ⁻¹ hre)) hform

/-- **Unconditional Nonvanishing of Odd-Weight Generalized Bernoulli Numbers**: for every field
$E$ of characteristic $0$ with a complex embedding $\sigma : E \toₐ[\mathbb{Q}] \mathbb{C}$,
every odd character $\psi \bmod M$, and every $m \ge 1$ (or $m = 0$ with $\sigma \circ \psi$
primitive), $B_{2m + 1, \psi} \neq 0$. -/
theorem bernDiv_generalizedBernoulli_odd_ne_zero {M m : ℕ} [NeZero M] {E : Type*} [Field E]
    [CharZero E] (σ : E →ₐ[ℚ] ℂ) {ψ : DirichletCharacter E M} (hodd : ψ.Odd)
    (hm_or : 1 ≤ m ∨ DirichletCharacter.IsPrimitive (ψ.ringHomComp σ.toRingHom)) :
    ψ.generalizedBernoulli (2 * m + 1) ≠ 0 := by
  intro h0
  let χ : DirichletCharacter ℂ M := ψ.ringHomComp σ.toRingHom
  have hC0 : χ.generalizedBernoulli (2 * m + 1) = 0 := by
    have hmap := DirichletCharacter.map_generalizedBernoulli ψ σ (2 * m + 1)
    change σ (ψ.generalizedBernoulli (2 * m + 1)) = χ.generalizedBernoulli (2 * m + 1) at hmap
    rw [← hmap, h0, map_zero]
  have hχ_odd : χ.Odd := by
    rw [DirichletCharacter.Odd]; change σ (ψ (-1)) = -1; rw [hodd, map_neg, map_one]
  rcases hm_or with hm1 | hprim
  · have haux : ∀ (d N : ℕ) [NeZero N] (χ₀ : DirichletCharacter ℂ N), d ≠ 0 →
        χ₀.IsPrimitive → χ₀.Odd →
        ∀ [NeZero (N * d)],
          (χ₀.changeLevel (dvd_mul_right N d)).generalizedBernoulli (2 * m + 1) ≠ 0 := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro N _ χ₀ hd hprim₀ hodd₀ _
        rcases eq_or_ne d 1 with rfl | hd1
        · have heq : ∀ (L : ℕ) [NeZero L] (hNL : N ∣ L), L = N →
              (χ₀.changeLevel hNL).generalizedBernoulli (2 * m + 1) =
                χ₀.generalizedBernoulli (2 * m + 1) := by intro L _ hNL hL; subst hL; simp
          rw [heq (N * 1) _ (Nat.mul_one N)]
          exact bb_primitive_odd_generalizedBernoulli_ne_zero hprim₀ hodd₀
        · obtain ⟨q, hq_prime, d', rfl⟩ := Nat.exists_prime_and_dvd hd1
          have _ : Fact q.Prime := ⟨hq_prime⟩
          have hd'_ne : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
          let _ : NeZero (N * d') := ⟨mul_ne_zero (NeZero.ne N) hd'_ne⟩
          let _ : NeZero (N * d' * q) := ⟨mul_ne_zero (NeZero.ne _) hq_prime.ne_zero⟩
          have hih := ih d' (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hd'_ne) hq_prime.one_lt)
            N χ₀ hd'_ne hprim₀ hodd₀
          let χ₁ : DirichletCharacter ℂ (N * d') := χ₀.changeLevel (dvd_mul_right N d')
          have hχ₁_ne : χ₁ ≠ 1 := fun h1 ↦ by
            have h := congrArg (fun f : DirichletCharacter ℂ (N * d') ↦ f (-1)) h1
            have hneg : χ₁ (-1) = -1 := by
              rw [show (-1 : ZMod (N * d')) = ((-1 : ℤ) : ZMod (N * d')) by simp,
                DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ (dvd_mul_right N d')
                  isCoprime_one_left.neg_left]
              rw [DirichletCharacter.Odd] at hodd₀; simpa using hodd₀
            rw [hneg, MulChar.one_apply isUnit_neg_one] at h; norm_num at h
          have heq_lev : ∀ (L : ℕ) [NeZero L], L = N * d' * q → ∀ (h1 : N ∣ L),
              (χ₀.changeLevel h1).generalizedBernoulli (2 * m + 1) =
                (χ₁.changeLevel (dvd_mul_right (N * d') q)).generalizedBernoulli (2 * m + 1) := by
            intro L _ hL h1; subst hL; congr 1
            exact (DirichletCharacter.changeLevel_trans χ₀ (dvd_mul_right N d')
              (dvd_mul_right (N * d') q))
          rw [heq_lev (N * (q * d')) (by ring) _,
            bernDiv_generalizedBernoulli_changeLevel_prime hχ₁_ne (by omega)]
          refine mul_ne_zero ?_ hih
          by_cases hqdiv : q ∣ N * d'
          · rw [ite_eq_left hqdiv]; exact one_ne_zero
          · rw [ite_eq_right hqdiv, kummerCong_eulerFactor_apply, Nat.add_sub_cancel]; intro hz
            have hnorm := congrArg norm (sub_eq_zero.mp hz).symm
            rw [norm_mul, norm_pow, norm_one, Complex.norm_natCast,
              bb_norm_dirichletChar_eq_one_of_isUnit χ₁
                ((ZMod.isUnit_iff_coprime q (N * d')).mpr (hq_prime.coprime_iff_not_dvd.mpr hqdiv)),
              one_mul] at hnorm
            linarith [one_lt_pow₀ (by exact_mod_cast hq_prime.one_lt : (1 : ℝ) < q)
              (by omega : 2 * m ≠ 0)]
    obtain ⟨d, hdM⟩ := χ.conductor_dvd_level
    have hf_ne : χ.conductor ≠ 0 := fun h0 ↦ NeZero.ne M (by rw [hdM, h0, zero_mul])
    have hd_ne : d ≠ 0 := fun h0 ↦ NeZero.ne M (by rw [hdM, h0, mul_zero])
    let _ : NeZero χ.conductor := ⟨hf_ne⟩
    let _ : NeZero (χ.conductor * d) := ⟨mul_ne_zero hf_ne hd_ne⟩
    have hodd₀ : χ.primitiveCharacter.Odd := by
      rw [DirichletCharacter.Odd, show (-1 : ZMod χ.conductor) = ((-1 : ℤ) : ZMod χ.conductor) by
        simp, DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ
        isCoprime_one_left.neg_left]
      rw [DirichletCharacter.Odd] at hχ_odd; simpa using hχ_odd
    have hne := haux d χ.conductor χ.primitiveCharacter hd_ne χ.primitiveCharacter_isPrimitive hodd₀
    have hsame : ∀ (L : ℕ) [NeZero L] (hL : L = χ.conductor * d) (χ' : DirichletCharacter ℂ L),
        χ.primitiveCharacter.changeLevel (hL ▸ dvd_mul_right χ.conductor d) = χ' →
        χ'.generalizedBernoulli (2 * m + 1) =
          (χ.primitiveCharacter.changeLevel (dvd_mul_right χ.conductor d)).generalizedBernoulli
            (2 * m + 1) := by intro L _ hL χ' hchg; subst hL; rw [← hchg]
    rw [hsame M hdM χ χ.changeLevel_primitiveCharacter] at hC0; exact hne hC0
  · exact bb_primitive_odd_generalizedBernoulli_ne_zero hprim hχ_odd hC0

/-- **Fourier–Stirling Archimedean Bound on Bernoulli Polynomials**: for every $k \ge 2$ and
$x \in [0, 1]$, $|B_k(x)| \le k! / 2^k$. -/
theorem bernDiv_bernoulliFun_fourier_bound {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliFun k x| ≤ (k.factorial : ℝ) / (2 : ℝ) ^ k := by
  have hsum := hasSum_one_div_nat_pow_mul_fourier hk hx
  have hbound : ∀ n : ℕ,
      ‖(1 : ℂ) / (n : ℂ) ^ k * (fourier n (x : UnitAddCircle) +
        (-1 : ℂ) ^ k * fourier (-n) (x : UnitAddCircle))‖ ≤
        2 * ((1 : ℝ) / (n : ℝ) ^ 2) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [zero_pow (by omega : k ≠ 0)]
    · have hfn : ∀ m : ℤ, ‖fourier m (x : UnitAddCircle)‖ = 1 := fun m ↦ by
        rw [fourier_coe_apply, Complex.ofReal_one, div_one,
          show (2 : ℂ) * ↑Real.pi * Complex.I * ↑m * ↑x =
            ↑((2 * Real.pi * (m : ℝ) * x : ℝ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have htri : ‖fourier n (x : UnitAddCircle) +
          (-1 : ℂ) ^ k * fourier (-n) (x : UnitAddCircle)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hfn, hfn]; norm_num
      have hinv : (1 : ℝ) / (n : ℝ) ^ k ≤ (1 : ℝ) / (n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hk)
      calc (1 : ℝ) / (n : ℝ) ^ k * ‖fourier n (x : UnitAddCircle) +
              (-1 : ℂ) ^ k * fourier (-n) (x : UnitAddCircle)‖
          ≤ (1 : ℝ) / (n : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 2 * ((1 : ℝ) / (n : ℝ) ^ k) := by ring
        _ ≤ 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hzeta2 : HasSum (fun n : ℕ ↦ 2 * ((1 : ℝ) / (n : ℝ) ^ 2)) (2 * (Real.pi ^ 2 / 6)) :=
    hasSum_zeta_two.mul_left 2
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hzeta2.summable
  have hnorm_sum : ‖-(2 * (Real.pi : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
      (bernoulliFun k x : ℂ)‖ ≤ 2 * (Real.pi ^ 2 / 6) := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm).trans
      ((hsumm.tsum_le_tsum hbound hzeta2.summable).trans_eq hzeta2.tsum_eq)
  rw [norm_mul, norm_div, norm_neg, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm_sum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hstep : |bernoulliFun k x| ≤ (Real.pi ^ 2 / 3) * (k.factorial : ℝ) / (2 * Real.pi) ^ k := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hnorm_sum hfac_pos.le
    rw [mul_right_comm, div_mul_cancel₀ _ hfac_pos.ne'] at hmul
    linarith [mul_comm ((2 * Real.pi) ^ k) |bernoulliFun k x|]
  refine hstep.trans ?_
  rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpi_ge : (Real.pi : ℝ) ^ 2 ≤ (Real.pi : ℝ) ^ k :=
    pow_le_pow_right₀ (by linarith [Real.two_le_pi]) hk
  have hmul_pi : (Real.pi : ℝ) ^ 2 * ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
      (Real.pi : ℝ) ^ k * ((2 : ℝ) ^ k * (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_right hpi_ge (by positivity)
  have hpi2_nn : (0 : ℝ) ≤ Real.pi ^ 2 * (k.factorial : ℝ) * (2 : ℝ) ^ k := by positivity
  linarith

/-- **Archimedean Bound on Generalized Bernoulli Numbers**: for every $k \ge 2$ and every
complex Dirichlet character $\chi \bmod M$, $\|B_{k, \chi}\| \le k! \, M^k / 2^k$. -/
theorem bernDiv_generalizedBernoulli_archimedean_bound {M k : ℕ} [NeZero M] (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ M) :
    ‖χ.generalizedBernoulli k‖ ≤ (k.factorial : ℝ) * (M : ℝ) ^ k / (2 : ℝ) ^ k := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ hk, norm_mul,
    norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ a : ZMod M, χ a *
      algebraMap ℚ ℂ ((Polynomial.bernoulli k).eval ((a.val : ℚ) / (M : ℚ)))‖ ≤
      (M : ℝ) * ((k.factorial : ℝ) / (2 : ℝ) ^ k) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a ∈ (Finset.univ : Finset (ZMod M)),
        ‖χ a * algebraMap ℚ ℂ ((Polynomial.bernoulli k).eval ((a.val : ℚ) / (M : ℚ)))‖ ≤
          (k.factorial : ℝ) / (2 : ℝ) ^ k := fun a _ ↦ by
      rw [norm_mul]
      have hreal : algebraMap ℚ ℂ ((Polynomial.bernoulli k).eval ((a.val : ℚ) / (M : ℚ))) =
          (bernoulliFun k ((a.val : ℝ) / (M : ℝ)) : ℂ) := by
        have hR : (((Polynomial.bernoulli k).eval ((a.val : ℚ) / (M : ℚ)) : ℚ) : ℝ) =
            bernoulliFun k ((a.val : ℝ) / (M : ℝ)) := by
          rw [bernoulliFun, Polynomial.bernoulli_def, Polynomial.map_sum]
          change ((Polynomial.evalRingHom ((a.val : ℚ) / (M : ℚ)) _ : ℚ) : ℝ) =
            Polynomial.evalRingHom ((a.val : ℝ) / (M : ℝ)) _
          rw [map_sum, Rat.cast_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.coe_evalRingHom,
            Polynomial.eval_monomial, Polynomial.eval_monomial]
          simp only [eq_ratCast]; push_cast; rfl
        rw [← hR, eq_ratCast]; exact_mod_cast rfl
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hIcc : ((a.val : ℝ) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M))).mpr
          (by exact_mod_cast (ZMod.val_lt a).le)⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) (bb_norm_dirichletChar_le_one χ a)).trans
        (bernDiv_bernoulliFun_fourier_bound hk hIcc)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [show (M : ℝ) ^ (k - 1) * ((M : ℝ) * ((k.factorial : ℝ) / (2 : ℝ) ^ k)) =
    (k.factorial : ℝ) * ((M : ℝ) ^ (k - 1) * (M : ℝ)) / (2 : ℝ) ^ k by ring,
    ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

/-- **Denominator Clearing for Ordinary Bernoulli Numbers**: for every $n \in \mathbb{N}$,
$(n + 1)! \, B_n$ is a rational integer (proved directly from the von Staudt–Clausen theorem). -/
theorem bernDiv_factorial_mul_bernoulli_isInt (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((n + 1).factorial : ℚ) * _root_.bernoulli n := by
  set q : ℚ := ((n + 1).factorial : ℚ) * _root_.bernoulli n
  have hden : q.den = 1 := by
    by_contra hne1
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have hnorm_le : ‖(q : ℚ_[p])‖ ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [q, _root_.bernoulli_zero]
      · rcases eq_or_ne n 1 with rfl | hn1
        · norm_num [q, _root_.bernoulli_one, Nat.factorial]
        · rcases Nat.even_or_odd n with hneven | hnodd
          · by_cases hple : p ≤ n + 1
            · obtain ⟨t, ht⟩ : p ∣ (n + 1).factorial := Nat.dvd_factorial hp_prime.pos hple
              have hq_eq : (q : ℚ_[p]) =
                  (t : ℚ_[p]) * (((p : ℚ) * _root_.bernoulli n : ℚ) : ℚ_[p]) := by
                simp only [q]; rw [ht, Nat.cast_mul]; push_cast; ring
              rw [hq_eq, norm_mul]
              exact bb_mul_le_one (by simpa using Padic.norm_int_le_one (p := p) (t : ℤ))
                (norm_nonneg _) (kummerCong_vonStaudtClausen_pole_exact (ℓ := p) hneven hn0).1
            · have hndvd : ¬ (p - 1) ∣ n := fun hd ↦ by
                have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd; omega
              have hBn : ‖(_root_.bernoulli n : ℚ_[p])‖ ≤ 1 := by
                rw [show (_root_.bernoulli n : ℚ_[p]) =
                  (n : ℚ_[p]) * ((_root_.bernoulli n / (n : ℚ) : ℚ) : ℚ_[p]) by
                    rw [Rat.cast_div, Rat.cast_natCast,
                      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn0)], norm_mul]
                exact bb_mul_le_one (by simpa using Padic.norm_int_le_one (p := p) (n : ℤ))
                  (norm_nonneg _) (kummerCong_vonStaudtClausen_integrality_trivial (ℓ := p)
                    (by omega) hndvd).1
              have hqf : (q : ℚ_[p]) =
                  (((n + 1).factorial : ℕ) : ℚ_[p]) * (_root_.bernoulli n : ℚ_[p]) := by
                simp only [q]; push_cast; rfl
              rw [hqf, norm_mul]
              exact bb_mul_le_one
                (by simpa using Padic.norm_int_le_one (p := p) ((n + 1).factorial : ℤ))
                (norm_nonneg _) hBn
          · rw [show q = 0 by simp [q, _root_.bernoulli_eq_zero_of_odd hnodd (by omega)],
              Rat.cast_zero, norm_zero]; norm_num
    have hnum_norm : ‖(q.num : ℚ_[p])‖ = 1 := by
      have habs : ‖(q.num.natAbs : ℚ_[p])‖ = 1 :=
        (Padic.norm_natCast_eq_one_iff (p := p)).mpr (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦
          hp_prime.ne_one (Nat.dvd_one.mp (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd hp_dvd)))
      rcases Int.natAbs_eq q.num with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast, habs]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg, habs]
    have hden_lt : ‖(q.den : ℚ_[p])‖ < 1 := by
      obtain ⟨r, hr⟩ := hp_dvd
      rw [hr, Nat.cast_mul, norm_mul, Padic.norm_p]
      exact (mul_le_of_le_one_right (by positivity)
        (by simpa using Padic.norm_int_le_one (p := p) (r : ℤ))).trans_lt
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt))
    have hgt1 : 1 < ‖(q : ℚ_[p])‖ := by
      rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div,
        hnum_norm, one_div]
      exact (one_lt_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz))).mpr hden_lt
    linarith
  exact ⟨q.num, by conv_rhs => rw [← Rat.num_div_den q, hden, Nat.cast_one, div_one]⟩

/-- **Algebraic Integrality of Scaled Generalized Bernoulli Numbers**: for any field $E$ of
characteristic $0$, any $\psi \bmod M$, and any $k \ge 1$, the scaled element
$M (k + 1)! B_{k, \psi} \in E$ is integral over $\mathbb{Z}$. -/
theorem bernDiv_scaled_generalizedBernoulli_isIntegral {M k : ℕ} [NeZero M] (hk : 1 ≤ k)
    {E : Type*} [Field E] [CharZero E] (ψ : DirichletCharacter E M) :
    IsIntegral ℤ ((M : E) * ((k + 1).factorial : E) * ψ.generalizedBernoulli k) := by
  have hchar_int : ∀ a : ZMod M, IsIntegral ℤ (ψ a) := fun a ↦ by
    by_cases hu : IsUnit a
    · obtain ⟨u, rfl⟩ := hu
      have hpow : (ψ (u : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      refine ⟨Polynomial.X ^ Fintype.card (ZMod M)ˣ - 1,
        Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt (Fintype.card_pos (α := (ZMod M)ˣ))), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
        hpow, sub_self]
    · rw [ψ.map_nonunit hu]; exact isIntegral_zero
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [DirichletCharacter.generalizedBernoulli_def,
    show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast, map_pow, map_natCast,
    ← mul_assoc, Finset.mul_sum]
  refine IsIntegral.sum _ fun a _ ↦ ?_
  set t : ℕ := if a = 0 then M else a.val
  have hpoly_int : ∃ z : ℤ, (z : ℚ) = ((k + 1).factorial : ℚ) * (M : ℚ) ^ k *
      (Polynomial.bernoulli k).eval ((t : ℚ) / (M : ℚ)) := by
    rw [Polynomial.bernoulli_def]
    change ∃ z : ℤ, (z : ℚ) = _ * Polynomial.evalRingHom _ (∑ _ ∈ _, _)
    rw [map_sum, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1), ∃ z : ℤ, (z : ℚ) =
        ((k + 1).factorial : ℚ) * (M : ℚ) ^ k *
          (Polynomial.evalRingHom ((t : ℚ) / (M : ℚ)))
            (Polynomial.monomial i (_root_.bernoulli (k - i) * ((k.choose i : ℕ) : ℚ))) := by
      intro i hi
      have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨b, hb⟩ := bernDiv_factorial_mul_bernoulli_isInt (k - i)
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (by omega : k - i + 1 ≤ k + 1)
      refine ⟨(c : ℤ) * b * (k.choose i : ℤ) * (t : ℤ) ^ i * (M : ℤ) ^ (k - i), ?_⟩
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, div_pow, hc, Nat.cast_mul,
        show (M : ℚ) ^ k = (M : ℚ) ^ i * (M : ℚ) ^ (k - i) by
          rw [← pow_add, Nat.add_sub_of_le hile]]
      push_cast; rw [hb]; field_simp [hMQ]
    choose f hf using hterm
    refine ⟨∑ i ∈ (Finset.range (k + 1)).attach, f i.1 i.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (k + 1))]
    exact Finset.sum_congr rfl fun i _ ↦ hf i.1 i.2
  obtain ⟨z, hz⟩ := hpoly_int
  have heq : (M : E) * ((k + 1).factorial : E) * (M : E) ^ (k - 1) *
      (ψ a * algebraMap ℚ E ((Polynomial.bernoulli k).eval ((t : ℚ) / (M : ℚ)))) =
      ψ a * algebraMap ℤ E z := by
    have hcast : algebraMap ℤ E z = algebraMap ℚ E (z : ℚ) := by simp
    rw [hcast, hz, map_mul (algebraMap ℚ E), map_mul (algebraMap ℚ E), map_pow (algebraMap ℚ E),
      map_natCast (algebraMap ℚ E), map_natCast (algebraMap ℚ E),
      show (M : E) ^ k = (M : E) * (M : E) ^ (k - 1) by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]]; ring
  rw [heq]; exact (hchar_int a).mul isIntegral_algebraMap

end NonvanishingAndArchimedean

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
