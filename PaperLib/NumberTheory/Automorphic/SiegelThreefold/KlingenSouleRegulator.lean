/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
public import PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.GlobalEulerPoincare
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.CircularUnitIwasawa
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.SouleCyclotomicIndex
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Soulé–Deligne Higher Cyclotomic Elements, Euler-System Norms, and Bloch–Kato Dual Exponential

Textbook formalization of Soulé–Deligne higher cyclotomic elements $c_{M, r}$ in continuous étale
cohomology $H^1_{\mathrm{cont}}(G_{E, S}, \mathbb{Z}_\ell(r))$ ($r = 2m + 2 \ge 6$), their
tame-prime Euler-system norm relations at primes $q \nmid M \ell$, and the Bloch–Kato /
Perrin-Riou / Coleman dual exponential regulator identity matching $c_{M, r}$ with the
odd-character Kubota–Leopoldt special value $L_\ell(1 - r, \omega^{1 - r} \psi)$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher Weights and Tame Euler Relations**: weight arithmetic $r = 2m + 2 \ge 6$, vertical
   norm compatibility of smoothed cyclotomic units across the cyclotomic $\mathbb{Z}_\ell$-tower,
   and exact tame-prime Euler-system distribution relations at primes $q \nmid N$.
2. **Soulé–Deligne Elements in Continuous Étale Cohomology**: unique projective-limit lift of
   norm-compatible mod-$\ell^n$ 1-cocycles into $Z^1_{\mathrm{cont}}(G, \mathbb{Z}_\ell(\chi^r))$,
   Euler-factor lifts $(1 - q^{r-1} \mathrm{Fr}_q^{-1})$, and Soulé–Iwasawa index descent.
3. **Odd-Character Twists and Mahler–Coleman Logarithmic Derivatives**: evenness, nontriviality,
   and vanishing sum of $\omega^{1-r}\psi$, iterated Mahler derivations $\partial^k((1+X)^a)$,
   and the Coates–Wiles Bernoulli formula for $\partial^{r-1}(\partial u_{a,c} / u_{a,c})|_{X=0}$.
4. **Bloch–Kato / Perrin-Riou Dual Exponential Regulator Relation**: regular Coleman–Perrin-Riou
   series $H_{\chi', M\ell}(X)$ and the unconditional exact identity
   $-\partial^{r-1}(H_{\chi', M\ell})|_{X=0} = L_\ell(1 - r, \omega^{1 - r} \psi)$, plus its DVR
   regulator colength bound.
5. **Ground Realizations ($\ell = 11, m = 2$; $\ell = 19, m = 4$) and Sharpness**: concrete
   evaluations with $\chi_{-4}, \chi_{-3}$ and sharp counterexamples (even $\psi$, wild $q = \ell$).

## References

* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  *Invent. Math.* **55** (1979), 251–295, doi:10.1007/BF01406843.
* S. Bloch and K. Kato, *$L$-functions and Tamagawa numbers of motives*, Progr. Math. **86**,
  Birkhäuser, 1990, 333–400.
* B. Perrin-Riou, *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  *Invent. Math.* **115** (1994), 81–161, doi:10.1007/BF01231755.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147**, Princeton Univ. Press, 2000, Ch. III.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
-/

public section

noncomputable section

open PowerSeries
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
open PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex
open PaperLib.NumberTheory.StickelbergerSoule
open PadicComplex
open scoped BigOperators Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Higher Weights, Cyclotomic-Tower Norm Compatibility, and Tame Euler Relations -/

section WeightAndCyclotomicNorms

/-- Higher Soulé cyclotomic weight `r = 2 * m + 2`. -/
@[expose] def souleRegWeight (m : ℕ) : ℕ :=
  2 * m + 2

/-- Cartier–Tate dual weight `1 - r = -(2 * m + 1)`. -/
@[expose] def souleRegDualWeight (m : ℕ) : ℤ :=
  1 - (souleRegWeight m : ℤ)

/-- Weight arithmetic for `m ≥ 2`: `r = 2m + 2 ≥ 6`, `Even r`, `1 - r = -(2m + 1)`, and
`Odd (1 - r)`. -/
theorem souleReg_weight_properties {m : ℕ} (hm : 2 ≤ m) :
    6 ≤ souleRegWeight m ∧
      Even (souleRegWeight m) ∧
      souleRegDualWeight m = -(2 * (m : ℤ) + 1) ∧
      Odd (souleRegDualWeight m) := by
  dsimp only [souleRegWeight, souleRegDualWeight]
  refine ⟨by omega, ⟨m + 1, by omega⟩, by push_cast; ring, ⟨-(m + 1 : ℤ), by push_cast; ring⟩⟩

/-- Smoothed cyclotomic unit factor `η_{a, c}(ζ) = ∑_{j < c} ζ^{a j}` at layer `n` of a
cyclotomic root tower `ζ : ℕ → A`. -/
@[expose] def souleRegCyclotomicUnit {A : Type*} [Semiring A] (ζ : ℕ → A) (n a c : ℕ) : A :=
  smoothedCyclotomicFactor (ζ n) a c

/-- Every smoothed cyclotomic element `η_{a, c}(ζ_n)` at level `M * ℓ ^ (n + 1)` with
`a, c` coprime to `M * ℓ ^ (n + 1)` is a unit in the integral domain `A`. -/
theorem souleReg_cyclotomicUnit_isUnit {A : Type*} [CommRing A] [IsDomain A]
    {M ℓ : ℕ} (hM : 1 ≤ M) (hℓ : ℓ.Prime) {ζ : ℕ → A}
    (hprim : ∀ n, IsPrimitiveRoot (ζ n) (M * ℓ ^ (n + 1)))
    {n a c : ℕ} (ha : a.Coprime (M * ℓ ^ (n + 1))) (hc : c.Coprime (M * ℓ ^ (n + 1))) :
    IsUnit (souleRegCyclotomicUnit ζ n a c) := by
  have hge2 : 2 ≤ M * ℓ ^ (n + 1) := by
    have hpow : 2 ≤ ℓ ^ (n + 1) :=
      calc 2 ≤ ℓ := hℓ.two_le
        _ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ (n + 1) := Nat.pow_le_pow_right hℓ.pos (Nat.succ_le_succ (Nat.zero_le n))
    nlinarith
  exact isUnit_smoothedCyclotomicFactor (hprim n) hge2 ha hc

/-- **Vertical cyclotomic `ℤ_ℓ`-tower norm compatibility**: across consecutive layers
`M * ℓ ^ (n + 2) → M * ℓ ^ (n + 1)` with `ζ (n + 1) ^ ℓ = ζ n`, smoothed cyclotomic units
satisfy `∏_{j < ℓ} η_{a + j M ℓ^{n+1}, c}(ζ_{n+1}) = η_{a, c}(ζ_n)`. -/
theorem souleReg_cyclotomicTower_norm_compat {A : Type*} [CommRing A] [IsDomain A]
    {M ℓ : ℕ} (hM : 1 ≤ M) (hℓ : ℓ.Prime) {ζ : ℕ → A}
    (hprim : ∀ n, IsPrimitiveRoot (ζ n) (M * ℓ ^ (n + 1)))
    (hstep : ∀ n, ζ (n + 1) ^ ℓ = ζ n)
    {n a c : ℕ} (ha : ¬ (M * ℓ ^ (n + 1) ∣ a)) (hc : c.Coprime ℓ) :
    ∏ j ∈ Finset.range ℓ,
        souleRegCyclotomicUnit ζ (n + 1) (a + M * ℓ ^ (n + 1) * j) c =
      souleRegCyclotomicUnit ζ n a c := by
  let T : CircularDistributionTower A := ⟨M * ℓ ^ (n + 1), ℓ, ζ (n + 1), ζ n⟩
  have hT : IsCompatibleRootTower T :=
    ⟨Nat.mul_pos hM (pow_pos hℓ.pos (n + 1)), hℓ.one_le,
      by simpa [T, show ℓ * (M * ℓ ^ (n + 1)) = M * ℓ ^ (n + 2) by rw [pow_succ']; ring]
        using hprim (n + 1), hstep n⟩
  exact smoothed_cyclotomic_tower_norm hT ha hc

private theorem existsUnique_dvd_add_mul_of_coprime {q N a : ℕ} (hq : 1 ≤ q)
    (hcop : q.Coprime N) :
    ∃! j ∈ Finset.range q, q ∣ (a + N * j) := by
  have _ : NeZero q := ⟨by omega⟩
  let uN : (ZMod q)ˣ := ZMod.unitOfCoprime N hcop.symm
  let invN : ZMod q := ((uN⁻¹ : (ZMod q)ˣ) : ZMod q)
  have hcast_eq : ∀ j : ℕ, q ∣ (a + N * j) ↔ (j : ZMod q) = -(a : ZMod q) * invN := fun j ↦ by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
      (ZMod.coe_unitOfCoprime N hcop.symm).symm]
    refine ⟨fun h0 ↦ ?_, fun hj ↦ ?_⟩
    · have h1 : (uN : ZMod q) * (j : ZMod q) = -(a : ZMod q) := eq_neg_of_add_eq_zero_right h0
      calc (j : ZMod q) = invN * ((uN : ZMod q) * (j : ZMod q)) := by
              rw [← mul_assoc, Units.inv_mul uN, one_mul]
        _ = -(a : ZMod q) * invN := by rw [h1, mul_comm]
    · rw [hj, show (uN : ZMod q) * (-(a : ZMod q) * invN) =
          -(a : ZMod q) * ((uN : ZMod q) * invN) by ring, Units.mul_inv uN, mul_one, add_neg_cancel]
  refine ⟨(-(a : ZMod q) * invN).val,
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), (hcast_eq _).mpr (ZMod.natCast_zmod_val _)⟩,
    fun j ⟨hj_mem, hj_dvd⟩ ↦ ?_⟩
  have hv := congrArg ZMod.val (((hcast_eq j).mp hj_dvd).trans (ZMod.natCast_zmod_val _).symm)
  rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj_mem),
    ZMod.val_natCast_of_lt (ZMod.val_lt _)] at hv

/-- **Tame-prime Euler-system distribution relation on circular numbers**: for a tame prime
`q ∤ N` (`N ≥ 1`), compatible roots `ζ_{qN}^q = ζ_N`, and Frobenius inverse `u_q` with
`u_q * q ≡ 1 [MOD N]`, removing the unique `q`-divisible index from the Bass–Sinnott norm yields
`(∏_{j < q, q ∤ a + N j} (1 - ζ_{qN}^{a + N j})) * (1 - ζ_N^{a u_q}) = 1 - ζ_N^a`. -/
theorem souleReg_tamePrime_circular_norm_relation {A : Type*} [CommRing A] [IsDomain A]
    {q N a u_q : ℕ} (hN : 1 ≤ N) (hq : q.Prime) (hcop : q.Coprime N)
    (huq : u_q * q ≡ 1 [MOD N]) {ζ_top ζ_bot : A}
    (hprim : IsPrimitiveRoot ζ_top (q * N)) (hpow : ζ_top ^ q = ζ_bot) :
    (∏ j ∈ (Finset.range q).filter (fun j ↦ ¬ q ∣ (a + N * j)),
        circularNumber ζ_top (a + N * j)) *
      circularNumber ζ_bot (a * u_q) = circularNumber ζ_bot a := by
  have hdist := bass_sinnott_circular_distribution
    (T := ⟨N, q, ζ_top, ζ_bot⟩) ⟨hN, hq.one_le, hprim, hpow⟩ a
  obtain ⟨j₀, ⟨hj₀_mem, ⟨b, hb⟩⟩, hj₀_uniq⟩ :=
    existsUnique_dvd_add_mul_of_coprime (a := a) hq.one_le hcop
  have hfilt : (Finset.range q).filter (fun j ↦ ¬ q ∣ (a + N * j)) = (Finset.range q).erase j₀ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hj, hnd⟩ ↦ ⟨fun h ↦ hnd (h ▸ ⟨b, hb⟩), hj⟩,
      fun ⟨hne, hj⟩ ↦ ⟨hj, fun hd ↦ hne (hj₀_uniq j ⟨hj, hd⟩)⟩⟩
  rw [hfilt]
  have hbot_pow : ζ_bot ^ N = 1 := by rw [← hpow, ← pow_mul]; exact hprim.pow_eq_one
  have hb_mod : b ≡ a * u_q [MOD N] := by
    have h1 : q * b ≡ a [MOD N] := by
      rw [← hb]; exact (Nat.modEq_iff_dvd.mpr ⟨(j₀ : ℤ), by push_cast; ring⟩).symm
    have h4 : 1 * b ≡ u_q * a [MOD N] :=
      (Nat.ModEq.mul_right b huq).symm.trans (by simpa [mul_assoc] using Nat.ModEq.mul_left u_q h1)
    simpa [one_mul, mul_comm] using h4
  have hcirc_eq : circularNumber ζ_top (a + N * j₀) = circularNumber ζ_bot (a * u_q) := by
    change 1 - ζ_top ^ (a + N * j₀) = 1 - ζ_bot ^ (a * u_q)
    congr 1
    rw [hb, pow_mul, hpow]
    have hmod_pow : ∀ k : ℕ, ζ_bot ^ k = ζ_bot ^ (k % N) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k N]
      rw [pow_add, pow_mul, hbot_pow, one_pow, one_mul]
    rw [hmod_pow b, hmod_pow (a * u_q), hb_mod]
  rw [← hcirc_eq, mul_comm,
    Finset.mul_prod_erase (Finset.range q) (fun j ↦ circularNumber ζ_top (a + N * j)) hj₀_mem]
  exact hdist

/-- **Tame-prime Euler-system norm relation on smoothed cyclotomic units**: for a tame prime
`q ∤ N` (`N ≥ 1`), `c` coprime to `q`, `N ∤ a`, and `u_q * q ≡ 1 [MOD N]`,
`(∏_{j < q, q ∤ a + N j} η_{a + N j, c}(ζ_{qN})) * η_{a u_q, c}(ζ_N) = η_{a, c}(ζ_N)`. -/
theorem souleReg_tamePrime_euler_norm_relation {A : Type*} [CommRing A] [IsDomain A]
    {q N a c u_q : ℕ} (hN : 1 ≤ N) (hq : q.Prime) (hcop : q.Coprime N)
    (ha : ¬ N ∣ a) (hc : c.Coprime q) (huq : u_q * q ≡ 1 [MOD N]) {ζ_top ζ_bot : A}
    (hprim : IsPrimitiveRoot ζ_top (q * N)) (hpow : ζ_top ^ q = ζ_bot) :
    (∏ j ∈ (Finset.range q).filter (fun j ↦ ¬ q ∣ (a + N * j)),
        smoothedCyclotomicFactor ζ_top (a + N * j) c) *
      smoothedCyclotomicFactor ζ_bot (a * u_q) c =
      smoothedCyclotomicFactor ζ_bot a c := by
  have hbot_prim : IsPrimitiveRoot ζ_bot N := by
    rw [← hpow]
    have hp := hprim.pow_of_dvd hq.ne_zero ⟨N, rfl⟩
    rwa [Nat.mul_div_cancel_left N hq.pos] at hp
  have hcirc_ne : circularNumber ζ_bot a ≠ 0 := fun h0 ↦
    ha ((hbot_prim.pow_eq_one_iff_dvd a).mp (sub_eq_zero.mp h0).symm)
  apply mul_left_cancel₀ hcirc_ne
  rw [circularNumber_mul_smoothedCyclotomicFactor]
  have hbase := souleReg_tamePrime_circular_norm_relation hN hq hcop huq hprim hpow (a := a)
  have hbase_c := souleReg_tamePrime_circular_norm_relation hN hq hcop huq hprim hpow (a := a * c)
  rw [← hbase]
  set S := (Finset.range q).filter (fun j ↦ ¬ q ∣ (a + N * j))
  have hmul :
      ((∏ j ∈ S, circularNumber ζ_top (a + N * j)) * circularNumber ζ_bot (a * u_q)) *
        ((∏ j ∈ S, smoothedCyclotomicFactor ζ_top (a + N * j) c) *
          smoothedCyclotomicFactor ζ_bot (a * u_q) c) =
      (∏ j ∈ S, circularNumber ζ_top ((a + N * j) * c)) * circularNumber ζ_bot (a * c * u_q) := by
    rw [show ((∏ j ∈ S, circularNumber ζ_top (a + N * j)) * circularNumber ζ_bot (a * u_q)) *
          ((∏ j ∈ S, smoothedCyclotomicFactor ζ_top (a + N * j) c) *
            smoothedCyclotomicFactor ζ_bot (a * u_q) c) =
          ((∏ j ∈ S, circularNumber ζ_top (a + N * j)) *
            (∏ j ∈ S, smoothedCyclotomicFactor ζ_top (a + N * j) c)) *
          (circularNumber ζ_bot (a * u_q) * smoothedCyclotomicFactor ζ_bot (a * u_q) c) by ring,
      ← Finset.prod_mul_distrib, circularNumber_mul_smoothedCyclotomicFactor,
      show a * u_q * c = a * c * u_q by ring]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ circularNumber_mul_smoothedCyclotomicFactor _ _ _
  rw [hmul, ← hbase_c]
  congr 1
  have _ : NeZero q := ⟨hq.ne_zero⟩
  let uc : (ZMod q)ˣ := ZMod.unitOfCoprime c hc
  let invc : ℕ := ((uc⁻¹ : (ZMod q)ˣ) : ZMod q).val
  have hinvc_spec : c * invc ≡ 1 [MOD q] := by
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one,
      (ZMod.coe_unitOfCoprime c hc).symm, ZMod.natCast_zmod_val, Units.mul_inv]
  have hinv_cancel : ∀ x : ℕ, ((x * invc) % q) * c ≡ x [MOD q] := fun x ↦
    (Nat.ModEq.mul_right c (Nat.mod_modEq _ q)).trans <| by
      rw [show x * invc * c = x * (c * invc) by ring]
      simpa using Nat.ModEq.mul_left x hinvc_spec
  refine Finset.prod_nbij' (fun j ↦ (j * c) % q) (fun k ↦ (k * invc) % q) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨Nat.mod_lt _ hq.pos, fun hdvd ↦ hj.2 ?_⟩
    have hcongr : (a + N * j) * c ≡ a * c + N * ((j * c) % q) [MOD q] := by
      rw [add_mul, mul_assoc]
      exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left N (Nat.mod_modEq _ q).symm)
    exact (hq.dvd_mul.mp (Nat.dvd_of_mod_eq_zero
      (by rw [hcongr, Nat.mod_eq_zero_of_dvd hdvd]))).resolve_right fun hqc ↦
      hq.not_dvd_one (hc.symm.dvd_of_dvd_mul_left (by simpa using hqc))
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨Nat.mod_lt _ hq.pos, fun hdvd ↦ hk.2 ?_⟩
    have hcongr : (a + N * ((k * invc) % q)) * c ≡ a * c + N * k [MOD q] := by
      rw [add_mul, mul_assoc]; exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left N (hinv_cancel k))
    exact Nat.dvd_of_mod_eq_zero
      (by rw [← hcongr, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd c)])
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
    have hm : ((j * c) % q) * invc ≡ j [MOD q] :=
      (Nat.ModEq.mul_right invc (Nat.mod_modEq _ q)).trans <| by
        rw [show j * c * invc = j * (c * invc) by ring]
        simpa using Nat.ModEq.mul_left j hinvc_spec
    exact Eq.trans hm (Nat.mod_eq_of_lt hj.1)
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
    exact Eq.trans (hinv_cancel k) (Nat.mod_eq_of_lt hk.1)
  · intro j _
    change 1 - ζ_top ^ ((a + N * j) * c) = 1 - ζ_top ^ (a * c + N * ((j * c) % q))
    congr 1
    have hmod_qN : (a + N * j) * c ≡ a * c + N * ((j * c) % q) [MOD q * N] := by
      have hexp : (a + N * j) * c = a * c + N * ((j * c) % q) + (q * N) * ((j * c) / q) := by
        have hjc := (Nat.div_add_mod (j * c) q).symm; linear_combination N * hjc
      rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]
    have hrem : ∀ k : ℕ, ζ_top ^ k = ζ_top ^ (k % (q * N)) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k (q * N)]
      rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
    rw [hrem ((a + N * j) * c), hrem (a * c + N * ((j * c) % q)), hmod_qN]

end WeightAndCyclotomicNorms

/-! ### 2. Soulé–Deligne Elements in Continuous Étale Cohomology `H¹(G_{E,S}, ℤ_ℓ(r))` -/

section SouleDeligneCohomology

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]

/-- Finite-level reduction homomorphism `(ℤ / ℓ^{n+1} ℤ)(χ^r) →+ (ℤ / ℓ^n ℤ)(χ^r)`. -/
@[expose] def souleRegModPowReduceCoeff (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    CharModPowTwist ℓ χ (n + 1) r →+ CharModPowTwist ℓ χ n r where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) x.val⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [map_add]

theorem souleReg_modPowReduceCoeff_smul (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) (g : G)
    (x : CharModPowTwist ℓ χ (n + 1) r) :
    souleRegModPowReduceCoeff χ r n (g • x) = g • souleRegModPowReduceCoeff χ r n x := by
  ext
  change ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
      (PadicInt.toZModPow (n + 1) ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val) =
    PadicInt.toZModPow n ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) x.val
  rw [map_mul]
  congr 1
  exact PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) _

/-- Canonical `ℓ`-adic-to-mod-`ℓ^n` reduction homomorphism
`ℤ_ℓ(χ^r) →+ (ℤ / ℓ^n ℤ)(χ^r)`. -/
@[expose] def souleRegPadicToModPowCoeff (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    CharPadicIntTwist ℓ χ r →+ CharModPowTwist ℓ χ n r where
  toFun x := ⟨PadicInt.toZModPow n x.val⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [map_add]

theorem souleReg_padicToModPowCoeff_smul (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) (g : G)
    (x : CharPadicIntTwist ℓ χ r) :
    souleRegPadicToModPowCoeff χ r n (g • x) = g • souleRegPadicToModPowCoeff χ r n x := by
  ext
  change PadicInt.toZModPow n (((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val) =
    PadicInt.toZModPow n ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * PadicInt.toZModPow n x.val
  exact map_mul (PadicInt.toZModPow n) _ _

theorem souleReg_padicToModPowCoeff_continuous (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Continuous (souleRegPadicToModPowCoeff χ r n) := by
  rw [continuous_discrete_rng]
  intro y
  have hpre : souleRegPadicToModPowCoeff χ r n ⁻¹' {y} =
      CharPadicIntTwist.val ⁻¹' (PadicInt.toZModPow n ⁻¹' {y.val}) := by
    ext x
    simp [souleRegPadicToModPowCoeff, CharModPowTwist.ext_iff]
  rw [hpre]
  exact ((isOpen_discrete {y.val}).preimage (PadicInt.continuous_toZModPow n)).preimage
    CharPadicIntTwist.continuous_val

/-- Finite-level degree-`1` continuous étale cohomology `H¹_cont(G, (ℤ/ℓ^n ℤ)(χ^r))`. -/
abbrev souleRegEtaleH1ModPow (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) : Type _ :=
  ContCohomology.H1 G (CharModPowTwist ℓ χ n r)

/-- Continuous `ℓ`-adic étale cohomology `H¹_cont(G, ℤ_ℓ(χ^r))`. -/
abbrev souleRegEtaleH1Padic (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) : Type _ :=
  ContCohomology.H1 G (CharPadicIntTwist ℓ χ r)

/-- Finite-level transition homomorphism
`H¹_cont(G, (ℤ/ℓ^{n+1} ℤ)(χ^r)) →+ H¹_cont(G, (ℤ/ℓ^n ℤ)(χ^r))`. -/
@[expose] def souleRegEtaleH1Transition (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    souleRegEtaleH1ModPow χ r (n + 1) →+ souleRegEtaleH1ModPow χ r n :=
  ContCohomology.explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
    (souleRegModPowReduceCoeff χ r n) continuous_of_discreteTopology
    (fun g x ↦ show souleRegModPowReduceCoeff χ r n ((ContinuousMonoidHom.id G) g • x) =
      g • souleRegModPowReduceCoeff χ r n x from souleReg_modPowReduceCoeff_smul χ r n g x)

/-- Canonical reduction map `H¹_cont(G, ℤ_ℓ(χ^r)) →+ H¹_cont(G, (ℤ/ℓ^n ℤ)(χ^r))`. -/
@[expose] def souleRegEtaleH1Proj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    souleRegEtaleH1Padic χ r →+ souleRegEtaleH1ModPow χ r n :=
  ContCohomology.explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
    (souleRegPadicToModPowCoeff χ r n) (souleReg_padicToModPowCoeff_continuous χ r n)
    (fun g x ↦ show souleRegPadicToModPowCoeff χ r n ((ContinuousMonoidHom.id G) g • x) =
      g • souleRegPadicToModPowCoeff χ r n x from souleReg_padicToModPowCoeff_smul χ r n g x)

/-- Projective-limit continuous étale cohomology `varprojlim_n H¹_cont(G, (ℤ/ℓ^n ℤ)(χ^r))`. -/
@[expose] def souleRegEtaleH1Lim (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    AddSubgroup (∀ n : ℕ, souleRegEtaleH1ModPow χ r n) where
  carrier := {c | ∀ n : ℕ, souleRegEtaleH1Transition χ r n (c (n + 1)) = c n}
  zero_mem' n := map_zero _
  add_mem' ha hb n := by rw [Pi.add_apply, Pi.add_apply, map_add, ha n, hb n]
  neg_mem' ha n := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, ha n]

/-- **Continuous 1-cocycle projective lift**: every norm-compatible family of continuous
1-cocycles `z_n ∈ Z¹_cont(G, (ℤ/ℓ^n ℤ)(χ^r))` lifts uniquely to `Z¹_cont(G, ℤ_ℓ(χ^r))`. -/
theorem souleReg_existsUnique_padicZ1_lift (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (z : ∀ n : ℕ, ContCohomology.Z1 G (CharModPowTwist ℓ χ n r))
    (hcompat : ∀ (n : ℕ) (g : G),
      souleRegModPowReduceCoeff χ r n ((z (n + 1)).1 g) = (z n).1 g) :
    ∃! Z : ContCohomology.Z1 G (CharPadicIntTwist ℓ χ r),
      ∀ (n : ℕ) (g : G), souleRegPadicToModPowCoeff χ r n (Z.1 g) = (z n).1 g := by
  have hcompat_le : ∀ (g : G) {m n : ℕ}, m ≤ n →
      (ZMod.cast (((z n).1 g).val) : ZMod (ℓ ^ m)) = ((z m).1 g).val := by
    intro g m n hmn
    induction hmn with
    | refl => exact ZMod.cast_id _ _
    | @step k hmk ih =>
      have hstep : (ZMod.cast (((z (k + 1)).1 g).val) : ZMod (ℓ ^ k)) = ((z k).1 g).val :=
        congrArg CharModPowTwist.val (hcompat k g)
      have hcomp := DFunLike.congr_fun
        (ZMod.castHom_comp (pow_dvd_pow ℓ hmk) (pow_dvd_pow ℓ (Nat.le_succ k)))
        (((z (k + 1)).1 g).val)
      change ZMod.castHom (pow_dvd_pow ℓ (le_trans hmk (Nat.le_succ k))) (ZMod (ℓ ^ m))
          (((z (k + 1)).1 g).val) = _
      rw [← hcomp, RingHom.comp_apply]
      change (ZMod.cast (ZMod.cast (((z (k + 1)).1 g).val) : ZMod (ℓ ^ k)) : ZMod (ℓ ^ m)) = _
      rw [hstep, ih]
  let zLim : G → PadicInt.inverseLimit ℓ := fun g ↦
    ⟨fun n ↦ ((z n).1 g).val, PadicInt.mem_inverseLimit_iff.mpr fun {_ _} hmn ↦ hcompat_le g hmn⟩
  have hzLim_cont : Continuous zLim :=
    (continuous_pi fun n ↦
      continuous_of_discreteTopology.comp (ContCohomology.mem_Z1_iff.mp (z n).2).1).subtype_mk _
  let f : G → ℤ_[ℓ] := fun g ↦ PadicInt.fromInverseLimit ℓ (zLim g)
  have hsymm : ∀ y : PadicInt.inverseLimit ℓ,
      (PadicInt.inverseLimitHomeomorph ℓ).symm y = PadicInt.fromInverseLimit ℓ y := fun y ↦ by
    apply (PadicInt.inverseLimitHomeomorph ℓ).injective
    rw [Homeomorph.apply_symm_apply]
    have h1 := congrArg (fun e : ℤ_[ℓ] ≃ PadicInt.inverseLimit ℓ ↦
      e (PadicInt.fromInverseLimit ℓ y)) (PadicInt.inverseLimitHomeomorph_toEquiv ℓ)
    have h2 : (PadicInt.inverseLimitRingEquiv ℓ) (PadicInt.fromInverseLimit ℓ y) = y := by
      rw [← PadicInt.inverseLimitRingEquiv_symm_apply ℓ y]
      exact (PadicInt.inverseLimitRingEquiv ℓ).apply_symm_apply y
    exact (h1.trans h2).symm
  have hf : ∀ (g : G) (n : ℕ), PadicInt.toZModPow n (f g) = ((z n).1 g).val := fun g n ↦
    (DFunLike.congr_fun (PadicInt.toZModPow_fromInverseLimit ℓ n) (zLim g)).trans
      (PadicInt.inverseLimit.proj_apply ℓ n (zLim g))
  have hf_cont : Continuous fun g : G ↦ (⟨f g⟩ : CharPadicIntTwist ℓ χ r) := by
    rw [CharPadicIntTwist.isInducing_val.continuous_iff]
    change Continuous f
    rw [show f = fun g ↦ (PadicInt.inverseLimitHomeomorph ℓ).symm (zLim g) from
      funext fun g ↦ (hsymm (zLim g)).symm]
    exact (PadicInt.inverseLimitHomeomorph ℓ).symm.continuous.comp hzLim_cont
  let fFun : G → CharPadicIntTwist ℓ χ r := fun g ↦ ⟨f g⟩
  have hf_cocyc : fFun ∈ ContCohomology.Z1 G (CharPadicIntTwist ℓ χ r) := by
    rw [ContCohomology.mem_Z1_iff]
    refine ⟨hf_cont, fun g h ↦ CharPadicIntTwist.ext <| PadicInt.ext_of_toZModPow.mp fun n ↦ ?_⟩
    have hz := congrArg CharModPowTwist.val ((ContCohomology.mem_Z1_iff.mp (z n).2).2 g h)
    simp only [CharModPowTwist.add_val, CharModPowTwist.smul_group_val] at hz
    change PadicInt.toZModPow n (f (g * h)) =
      PadicInt.toZModPow n (((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * f h + f g)
    rw [map_add, map_mul, hf (g * h) n, hf h n, hf g n]
    exact hz
  refine ⟨⟨fFun, hf_cocyc⟩, fun n g ↦ CharModPowTwist.ext (hf g n), fun Z' hZ' ↦ ?_⟩
  refine Subtype.ext (funext fun g ↦ CharPadicIntTwist.ext ?_)
  exact PadicInt.ext_of_toZModPow.mp fun n ↦ by
    rw [hf g n]; exact congrArg CharModPowTwist.val (hZ' n g)

/-- **Soulé–Deligne cyclotomic class `c_{M, r}` in continuous étale cohomology
`H¹_cont(G, ℤ_ℓ(χ^r))`**: class of the unique projective-limit `ℓ`-adic 1-cocycle lifting `z`. -/
@[expose] def souleRegSouleDeligneElem (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (z : ∀ n : ℕ, ContCohomology.Z1 G (CharModPowTwist ℓ χ n r))
    (hcompat : ∀ (n : ℕ) (g : G),
      souleRegModPowReduceCoeff χ r n ((z (n + 1)).1 g) = (z n).1 g) :
    souleRegEtaleH1Padic χ r :=
  ContCohomology.H1pi G (CharPadicIntTwist ℓ χ r)
    (souleReg_existsUnique_padicZ1_lift χ r z hcompat).exists.choose

/-- Projecting `souleRegSouleDeligneElem` to level `n` recovers the `n`-th class `[z n]`. -/
@[simp]
theorem souleReg_souleDeligneElem_proj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (z : ∀ n : ℕ, ContCohomology.Z1 G (CharModPowTwist ℓ χ n r))
    (hcompat : ∀ (n : ℕ) (g : G),
      souleRegModPowReduceCoeff χ r n ((z (n + 1)).1 g) = (z n).1 g) (n : ℕ) :
    souleRegEtaleH1Proj χ r n (souleRegSouleDeligneElem χ r z hcompat) =
      ContCohomology.H1pi G (CharModPowTwist ℓ χ n r) (z n) := by
  let Z := (souleReg_existsUnique_padicZ1_lift χ r z hcompat).exists.choose
  have hZ := (souleReg_existsUnique_padicZ1_lift χ r z hcompat).exists.choose_spec
  change souleRegEtaleH1Proj χ r n (ContCohomology.H1pi G _ Z) =
    ContCohomology.H1pi G _ (z n)
  refine (ContCohomology.explicitMap1_mk G _ G _ (ContinuousMonoidHom.id G)
    (souleRegPadicToModPowCoeff χ r n) (souleReg_padicToModPowCoeff_continuous χ r n)
    (fun g x ↦ show souleRegPadicToModPowCoeff χ r n ((ContinuousMonoidHom.id G) g • x) =
      g • souleRegPadicToModPowCoeff χ r n x from souleReg_padicToModPowCoeff_smul χ r n g x)
    Z).trans ?_
  refine congrArg (ContCohomology.H1pi G (CharModPowTwist ℓ χ n r))
    (Subtype.ext (funext fun g ↦ ?_))
  rw [ContCohomology.cocyclesMap1_apply]
  exact hZ n g

/-- Twisted Euler-system operator `1 - q^{r - 1} · Fr_q⁻¹` acting on a `ℤ_[ℓ]`-module equipped
with a tame Frobenius endomorphism `frobInv`. -/
@[expose] def souleRegEulerFactorEnd {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (q r : ℕ) (frobInv : M →ₗ[ℤ_[ℓ]] M) : M →ₗ[ℤ_[ℓ]] M :=
  LinearMap.id - ((q : ℤ_[ℓ]) ^ (r - 1)) • frobInv

@[simp]
theorem souleReg_eulerFactorEnd_apply {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (q r : ℕ) (frobInv : M →ₗ[ℤ_[ℓ]] M) (x : M) :
    souleRegEulerFactorEnd (ℓ := ℓ) q r frobInv x =
      x - ((q : ℤ_[ℓ]) ^ (r - 1)) • frobInv x := by
  rfl

/-- **Projective-limit lift of the tame-prime Euler-system norm relation**: if `cM` and `cMq`
are compatible families in `souleRegEtaleH1Lim` satisfying the twisted Euler norm relation
`Cor_{Mq/M}(c_{Mq, n}) = (1 - q^{r - 1} Fr_q⁻¹) · c_{M, n}` at every finite level `n`, then
the global projective-limit classes satisfy `Cor_{Mq/M}(c_{Mq}) = (1 - q^{r - 1} Fr_q⁻¹) · c_M`
at every level simultaneously. -/
theorem souleReg_twistedEulerNorm_lift (χ : G →ₜ* ℤ_[ℓ]ˣ) (m q : ℕ)
    (cM cMq : souleRegEtaleH1Lim χ (souleRegWeight m : ℤ))
    (corMod frobInvMod : ∀ n : ℕ,
      let _ : Module ℤ_[ℓ] (souleRegEtaleH1ModPow χ (souleRegWeight m : ℤ) n) :=
        moduleH1Discrete ℤ_[ℓ] G _
      souleRegEtaleH1ModPow χ (souleRegWeight m : ℤ) n →ₗ[ℤ_[ℓ]]
        souleRegEtaleH1ModPow χ (souleRegWeight m : ℤ) n)
    (heuler : ∀ n : ℕ,
      let _ : Module ℤ_[ℓ] (souleRegEtaleH1ModPow χ (souleRegWeight m : ℤ) n) :=
        moduleH1Discrete ℤ_[ℓ] G _
      corMod n (cMq.1 n) =
        souleRegEulerFactorEnd (ℓ := ℓ) q (souleRegWeight m) (frobInvMod n) (cM.1 n)) :
    ∀ n : ℕ,
      let _ : Module ℤ_[ℓ] (souleRegEtaleH1ModPow χ (souleRegWeight m : ℤ) n) :=
        moduleH1Discrete ℤ_[ℓ] G _
      corMod n (cMq.1 n) = cM.1 n - ((q : ℤ_[ℓ]) ^ (2 * m + 1)) • frobInvMod n (cM.1 n) := by
  intro n
  let _ : Module ℤ_[ℓ] (souleRegEtaleH1ModPow χ (souleRegWeight m : ℤ) n) :=
    moduleH1Discrete ℤ_[ℓ] G _
  have hexp : souleRegWeight m - 1 = 2 * m + 1 := by dsimp only [souleRegWeight]; omega
  have h := heuler n
  rwa [souleReg_eulerFactorEnd_apply, hexp] at h

/-- **Soulé–Iwasawa cyclotomic submodule descent**: for a finitely generated torsion
pseudo-null-free Iwasawa module `E / C` of cyclotomic units modulo circular units descending via
`0 → E_{τ_r} → H¹ → X_∞[τ_r] → 0` at `τ_r = X - C α` (`‖α‖ < 1`), whenever `char(E / C) = (f)`
and `f(α) ≠ 0`, `H¹ / C_Soule` is finite of exact `ℤ_ℓ`-length `addVal ℤ_[ℓ] (f(α))`. -/
theorem souleReg_souleSubmodule_index_from_iwasawa
    {E H1 X_inf : Type*} [AddCommGroup E] [Module ℤ_[ℓ]⟦X⟧ E] [Module ℤ_[ℓ] E]
    [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ E] [AddCommGroup H1] [Module ℤ_[ℓ] H1]
    [AddCommGroup X_inf] [Module ℤ_[ℓ]⟦X⟧ X_inf] [Module.Finite ℤ_[ℓ]⟦X⟧ X_inf]
    [Module ℤ_[ℓ] X_inf] [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ X_inf]
    (C : Submodule ℤ_[ℓ]⟦X⟧ E) [Module.Finite ℤ_[ℓ]⟦X⟧ (E ⧸ C)]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[ℓ]⟦X⟧ (E ⧸ C)]
    {α : ℤ_[ℓ]} (hα : ‖(α : ℚ_[ℓ])‖ < 1) {f : ℤ_[ℓ]⟦X⟧}
    {ι : QuotSMulTop (PowerSeries.X - PowerSeries.C α) E →ₗ[ℤ_[ℓ]] H1}
    {π : H1 →ₗ[ℤ_[ℓ]] Submodule.torsionBy ℤ_[ℓ]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    (hEC : Module.IsTorsion ℤ_[ℓ]⟦X⟧ (E ⧸ C)) (hX : Module.IsTorsion ℤ_[ℓ]⟦X⟧ X_inf)
    (hcharEC : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ (E ⧸ C) = Ideal.span {f})
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0) :
    Finite (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) ∧
      Module.length ℤ_[ℓ]
          (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) =
        IsDiscreteValuationRing.addVal ℤ_[ℓ] (Iwasawa.evalPadicPowerSeries f α) := by
  have hsubT : Subsingleton
      (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hX hcharX hα hfα
  have hsubEC : Subsingleton
      (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hEC hcharEC hα hfα
  obtain ⟨heq, -, _⟩ := twisted_eulerChar_length_enat_eq_addVal_eval hEC hcharEC hα hfα
  have hlen0 : Module.length ℤ_[ℓ]
      (Submodule.torsionBy ℤ_[ℓ]⟦X⟧ (E ⧸ C) (PowerSeries.X - PowerSeries.C α)) = 0 :=
    Module.length_eq_zero_iff.mpr hsubEC
  rw [hlen0, zero_add] at heq
  obtain ⟨_, hfinEC⟩ := twisted_finite_torsionBy_and_quotSMulTop hEC hcharEC hα hfα
  obtain ⟨hinj, hex, _⟩ := souleQuotient_shortExact (PowerSeries.X - PowerSeries.C α) C
    hι hιπ hπ
  have hbij : Function.Bijective (souleQuotientIncl (PowerSeries.X - PowerSeries.C α) C ι) :=
    ⟨hinj, fun q ↦ (hex q).mp (Subsingleton.elim _ _)⟩
  let e2 := LinearEquiv.ofBijective _ hbij
  exact ⟨Finite.of_equiv _ e2.toEquiv, e2.symm.length_eq.trans heq⟩

end SouleDeligneCohomology

/-! ### 3. Odd-Character Teichmüller Twists `ω^{1 - r} ψ` and Mahler–Coleman Derivations -/

section OddTwistAndMahler

/-- Odd-character Teichmüller twist `χ = ω^{1 - r} ψ` of modulus `M * ℓ` attached to an odd prime
`ℓ`, conductor `M` (`ℓ ∤ M`), even weight `r = 2m + 2`, and Dirichlet character `ψ` mod `M`. -/
@[expose] def souleRegTwistedOddChar (ℓ M : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (ψ : DirichletCharacter ℂ_[ℓ] M) (r : ℕ) :
    DirichletCharacter ℂ_[ℓ] (M * ℓ) :=
  have hd1 : teichmullerConductor ℓ ∣ M * ℓ := by
    rw [teichmullerConductor_of_ne_two hℓ2]; exact dvd_mul_left ℓ M
  (DirichletCharacter.changeLevel hd1 (teichmullerPow ℓ (1 - (r : ℤ)))) *
    DirichletCharacter.changeLevel (dvd_mul_right M ℓ) ψ

/-- Pointwise evaluation of `souleRegTwistedOddChar ℓ M hℓ2 ψ r` on any integer `a : ℕ`
coprime to `ℓ`. -/
theorem souleReg_twistedOddChar_apply {ℓ M : ℕ} [hp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (ψ : DirichletCharacter ℂ_[ℓ] M) (r a : ℕ) (ha : ¬ ℓ ∣ a) :
    souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod (M * ℓ)) =
      (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ))) ^ (1 - (r : ℤ)) *
        ψ (a : ZMod M) := by
  have hd1 : teichmullerConductor ℓ ∣ M * ℓ := by
    rw [teichmullerConductor_of_ne_two hℓ2]; exact dvd_mul_left ℓ M
  have hd2 : M ∣ M * ℓ := dvd_mul_right M ℓ
  rw [souleRegTwistedOddChar, MulChar.mul_apply]
  by_cases haM : a.Coprime M
  · have haMℓ : a.Coprime (M * ℓ) :=
      haM.mul_right (hp.out.coprime_iff_not_dvd.mpr ha).symm
    let u : (ZMod (M * ℓ))ˣ := ZMod.unitOfCoprime a haMℓ
    have hau : (a : ZMod (M * ℓ)) = (u : ZMod (M * ℓ)) := (ZMod.coe_unitOfCoprime a haMℓ).symm
    rw [hau, DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd1 u,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd2 u, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast hd1, ZMod.cast_natCast hd2]
    have ha_int : ¬ (ℓ : ℤ) ∣ (a : ℤ) := fun hd ↦ ha (Int.natCast_dvd_natCast.mp hd)
    have htp := teichmullerPow_apply_intCast (p := ℓ) (1 - (r : ℤ)) ha_int
    rw [Int.cast_natCast] at htp
    rw [htp]
  · have hnuM : ¬ IsUnit (a : ZMod M) := by rwa [ZMod.isUnit_iff_coprime]
    have hnuMℓ : ¬ IsUnit (a : ZMod (M * ℓ)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ haM hc.coprime_mul_right_right
    rw [MulChar.map_nonunit _ hnuMℓ, MulChar.map_nonunit _ hnuM, zero_mul, mul_zero]

/-- **Parity of `ω^{1 - r} ψ`**: for every odd prime `ℓ`, even weight `r = 2m + 2`, and odd
Dirichlet character `ψ`, the twisted character `souleRegTwistedOddChar ℓ M hℓ2 ψ r` is EVEN. -/
theorem souleReg_twistedOddChar_even {ℓ M : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {ψ : DirichletCharacter ℂ_[ℓ] M} (hodd : ψ.Odd) {r : ℕ} (hr : Even r) :
    (souleRegTwistedOddChar ℓ M hℓ2 ψ r).Even := by
  have hd1 : teichmullerConductor ℓ ∣ M * ℓ := by
    rw [teichmullerConductor_of_ne_two hℓ2]; exact dvd_mul_left ℓ M
  have hd2 : M ∣ M * ℓ := dvd_mul_right M ℓ
  have hodd_exp : Odd (1 - (r : ℤ)) := by
    obtain ⟨k, rfl⟩ := hr
    exact ⟨-(k : ℤ), by push_cast; ring⟩
  have hω_odd : (teichmullerPow ℓ (1 - (r : ℤ))).Odd :=
    (teichmullerPow_odd_iff (p := ℓ) (1 - (r : ℤ))).mpr hodd_exp
  have hneg : (-1 : ZMod (M * ℓ)) = ((-1 : (ZMod (M * ℓ))ˣ) : ZMod (M * ℓ)) := rfl
  rw [DirichletCharacter.Even, souleRegTwistedOddChar, MulChar.mul_apply, hneg,
    DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd1 (-1),
    DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd2 (-1),
    Units.val_neg, Units.val_one, ZMod.cast_neg hd1, ZMod.cast_one hd1,
    ZMod.cast_neg hd2, ZMod.cast_one hd2, hω_odd, hodd]
  ring

/-- **Strict non-triviality of `ω^{1 - r} ψ`**: for any odd prime `ℓ`, `M ≥ 1` with `ℓ ∤ M`,
even `r`, and any Dirichlet character `ψ` mod `M`, the twisted character `ω^{1 - r} ψ` is
nontrivial (`≠ 1`), because `(1, -1)` under CRT `(ZMod M) × (ZMod ℓ)` evaluates to `-1 ≠ 1`. -/
theorem souleReg_twistedOddChar_ne_one {ℓ M : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    [NeZero M] (hcop : M.Coprime ℓ) (ψ : DirichletCharacter ℂ_[ℓ] M)
    {r : ℕ} (hr : Even r) :
    souleRegTwistedOddChar ℓ M hℓ2 ψ r ≠ 1 := by
  have hq : teichmullerConductor ℓ = ℓ := teichmullerConductor_of_ne_two hℓ2
  have hd1 : teichmullerConductor ℓ ∣ M * ℓ := by rw [hq]; exact dvd_mul_left ℓ M
  have hd2 : M ∣ M * ℓ := dvd_mul_right M ℓ
  let e := ZMod.chineseRemainder hcop
  let x : ZMod (M * ℓ) := e.symm (1, -1)
  have hex : e x = (1, -1) := e.apply_symm_apply (1, -1)
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective x
  have hxM : (ZMod.cast x : ZMod M) = 1 := by
    rw [← hk, ZMod.cast_natCast hd2]
    have h1 := congrArg Prod.fst (hk ▸ hex)
    simpa [e] using h1
  have hxℓ : (ZMod.cast x : ZMod ℓ) = -1 := by
    rw [← hk, ZMod.cast_natCast (dvd_mul_left ℓ M)]
    have h2 := congrArg Prod.snd (hk ▸ hex)
    simpa [e] using h2
  have hx_unit : IsUnit x :=
    (Prod.isUnit_iff.mpr ⟨isUnit_one, isUnit_one.neg⟩).map e.symm.toRingHom
  obtain ⟨u, hu⟩ := hx_unit
  have hodd_exp : Odd (1 - (r : ℤ)) := by
    obtain ⟨k, rfl⟩ := hr
    exact ⟨-(k : ℤ), by push_cast; ring⟩
  have hω_odd : (teichmullerPow ℓ (1 - (r : ℤ))).Odd :=
    (teichmullerPow_odd_iff (p := ℓ) (1 - (r : ℤ))).mpr hodd_exp
  have hval : souleRegTwistedOddChar ℓ M hℓ2 ψ r x = -1 := by
    rw [souleRegTwistedOddChar, MulChar.mul_apply, ← hu,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd1 u,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd2 u, hu, hxM, map_one, mul_one]
    have hq_cast : (ZMod.cast x : ZMod (teichmullerConductor ℓ)) = -1 := by
      have : (k : ZMod (teichmullerConductor ℓ)) = -1 := by
        rw [← hk, ZMod.cast_natCast (dvd_mul_left ℓ M)] at hxℓ
        generalize teichmullerConductor ℓ = q at hq ⊢
        subst hq
        exact hxℓ
      rw [← hk, ZMod.cast_natCast hd1, this]
    rw [hq_cast]
    exact hω_odd
  intro h1
  have heq : (-1 : ℂ_[ℓ]) = 1 := by rw [← hval, h1, MulChar.one_apply ⟨u, hu⟩]
  exact two_ne_zero (show (2 : ℂ_[ℓ]) = 0 by linear_combination -heq)

/-- **Vanishing of the twisted character sum** (pole-freeness of the Bloch–Kato / Perrin-Riou
regulator series): for any odd prime `ℓ`, `M ≥ 1` with `M.Coprime ℓ`, odd character `ψ`, and
weight `r : ℕ`,
`∑_{a ∈ Icc 1 (M * ℓ), ¬ ℓ ∣ a} (ω^{1 - r} ψ)(a) * ω(a)^{-r} = 0`. -/
theorem souleReg_twistedOddChar_sum_coprime_eq_zero {ℓ M : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    [NeZero M] (hcop : M.Coprime ℓ) {ψ : DirichletCharacter ℂ_[ℓ] M} (hodd : ψ.Odd) (r : ℕ) :
    ∑ a ∈ (Finset.Icc 1 (M * ℓ)).filter (fun a ↦ ¬ ℓ ∣ a),
      souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod (M * ℓ)) *
        (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ)))⁻¹ ^ r = 0 := by
  have hq : teichmullerConductor ℓ = ℓ := teichmullerConductor_of_ne_two hℓ2
  let e := ZMod.chineseRemainder hcop
  let S := (Finset.Icc 1 (M * ℓ)).filter (fun a ↦ ¬ ℓ ∣ a)
  let T : Finset (ZMod M × ZMod ℓ) :=
    (Finset.univ : Finset (ZMod M)) ×ˢ ((Finset.univ : Finset (ZMod ℓ)).filter (fun b ↦ b ≠ 0))
  have hterm : ∀ a ∈ S,
      souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod (M * ℓ)) *
          (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ)))⁻¹ ^ r =
        ψ (a : ZMod M) *
          teichmullerPow ℓ (1 - 2 * (r : ℤ)) (a : ZMod (teichmullerConductor ℓ)) := fun a ha ↦ by
    have hnd : ¬ ℓ ∣ a := (Finset.mem_filter.mp ha).2
    have hnd_int : ¬ (ℓ : ℤ) ∣ (a : ℤ) := fun hd ↦ hnd (Int.natCast_dvd_natCast.mp hd)
    have hωne := teichmullerDirichletChar_ne_zero (p := ℓ) hnd_int
    rw [Int.cast_natCast] at hωne
    have htp := teichmullerPow_apply_intCast (p := ℓ) (1 - 2 * (r : ℤ)) hnd_int
    rw [Int.cast_natCast] at htp
    rw [souleReg_twistedOddChar_apply hℓ2 ψ r a hnd, htp,
      mul_right_comm, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ hωne,
      show 1 - (r : ℤ) + -(r : ℤ) = 1 - 2 * (r : ℤ) by ring, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hval_ne : ∀ p ∈ T, (e.symm p).val ≠ 0 := fun p hp h0 ↦ by
    have hp2 : p.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hzero := (ZMod.val_eq_zero _).mp h0
    have hpe : (e (e.symm p)).2 = 0 := by rw [hzero, map_zero]; rfl
    rw [e.apply_symm_apply] at hpe
    exact hp2 hpe
  have hbij : ∑ a ∈ S,
      ψ (a : ZMod M) * teichmullerPow ℓ (1 - 2 * (r : ℤ)) (a : ZMod (teichmullerConductor ℓ)) =
      ∑ p ∈ T, ψ p.1 * teichmullerPow ℓ (1 - 2 * (r : ℤ)) (hq.symm ▸ p.2) := by
    refine Finset.sum_nbij' (fun a ↦ e (a : ZMod (M * ℓ))) (fun p ↦ (e.symm p).val) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩⟩
      have h2 : (e (a : ZMod (M * ℓ))).2 = (a : ZMod ℓ) := by rw [map_natCast]; rfl
      rw [h2]
      exact fun h0 ↦ ha.2 ((ZMod.natCast_eq_zero_iff a ℓ).mp h0)
    · intro p hp
      have hp2 : p.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero (hval_ne p hp), le_of_lt (ZMod.val_lt _)⟩, fun hdvd ↦ hp2 ?_⟩
      have hsnd : (e ((e.symm p).val : ZMod (M * ℓ))).2 = p.2 := by
        rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
      have hsnd2 : (e ((e.symm p).val : ZMod (M * ℓ))).2 = ((e.symm p).val : ZMod ℓ) := by
        rw [map_natCast]; rfl
      rw [← hsnd, hsnd2]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      have hlt : a < M * ℓ := lt_of_le_of_ne ha.1.2 (fun h ↦ ha.2 (h ▸ dvd_mul_left ℓ M))
      rw [e.symm_apply_apply, ZMod.val_natCast_of_lt hlt]
    · intro p _
      rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
    · intro a _
      have h1 : (e (a : ZMod (M * ℓ))).1 = (a : ZMod M) := by simp [e]
      have h2 : (e (a : ZMod (M * ℓ))).2 = (a : ZMod ℓ) := by simp [e]
      rw [h1, h2]
      congr 2
      generalize teichmullerConductor ℓ = q at hq ⊢
      subst hq
      rfl
  rw [hbij, Finset.sum_product]
  have hsum_ψ : ∑ x : ZMod M, ψ x = 0 := by
    have hneg : ∑ x : ZMod M, ψ x = -(∑ x : ZMod M, ψ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun x ↦ ?_
      change ψ x = -ψ (-x)
      rw [show -x = (-1 : ZMod M) * x by ring, map_mul, hodd]; ring
    exact (mul_eq_zero.mp (show (2 : ℂ_[ℓ]) * ∑ x : ZMod M, ψ x = 0 by linear_combination hneg)
      ).resolve_left two_ne_zero
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hsum_ψ, zero_mul]

/-- Iterated Mahler / Coleman logarithmic derivative `∂^k f` where `∂ = (1 + X) d/dX`. -/
@[expose] def souleRegLogDerivOp {R : Type*} [CommSemiring R] (k : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  (PowerSeries.mahlerDerivation R)^[k] f

/-- Exact eigenvalue identity `∂ ((1 + X)^a) = a · (1 + X)^a` in `R⟦X⟧`. -/
theorem souleReg_mahlerDeriv_one_add_X_pow {R : Type*} [CommRing R] (a : ℕ) :
    PowerSeries.mahlerDerivation R ((1 + X : R⟦X⟧) ^ a) =
      PowerSeries.C (a : R) * (1 + X : R⟦X⟧) ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, map_add, PowerSeries.mahlerDerivation_X,
      show PowerSeries.mahlerDerivation R (1 : R⟦X⟧) = 0 from by
        rw [← map_one (PowerSeries.C (R := R)), PowerSeries.mahlerDerivation_C],
      zero_add, Nat.cast_add, Nat.cast_one, map_add, map_one]
    simp only [smul_eq_mul]
    ring

/-- Iterated Mahler eigenvalue identity `∂^k ((1 + X)^a) = a^k · (1 + X)^a` in `R⟦X⟧`. -/
theorem souleReg_iterate_mahlerDeriv_one_add_X_pow {R : Type*} [CommRing R] (k a : ℕ) :
    souleRegLogDerivOp k ((1 + X : R⟦X⟧) ^ a) =
      PowerSeries.C ((a : R) ^ k) * (1 + X : R⟦X⟧) ^ a := by
  induction k with
  | zero => simp [souleRegLogDerivOp]
  | succ k ih =>
    dsimp only [souleRegLogDerivOp] at ih ⊢
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz,
      PowerSeries.mahlerDerivation_C, smul_zero, add_zero,
      souleReg_mahlerDeriv_one_add_X_pow, smul_eq_mul, pow_succ, map_mul]
    ring

/-- Smoothed cyclotomic unit polynomial `u_{a, c}(X) = ∑_{j < c} (1 + X)^{a j}` in `R⟦X⟧`. -/
@[expose] def souleRegSmoothedUnitSeries {R : Type*} [CommRing R] (a c : ℕ) : R⟦X⟧ :=
  ∑ j ∈ Finset.range c, (1 + X : R⟦X⟧) ^ (a * j)

/-- Constant coefficient of `u_{a, c}(X)` is `c`. -/
@[simp]
theorem souleReg_constantCoeff_smoothedUnitSeries {R : Type*} [CommRing R] (a c : ℕ) :
    PowerSeries.constantCoeff (souleRegSmoothedUnitSeries (R := R) a c) = (c : R) := by
  simp [souleRegSmoothedUnitSeries, map_sum]

/-- Clearing identity `((1 + X)^a - 1) * u_{a, c}(X) = (1 + X)^{a c} - 1` in `R⟦X⟧`. -/
theorem souleReg_mul_smoothedUnitSeries {R : Type*} [CommRing R] (a c : ℕ) :
    ((1 + X : R⟦X⟧) ^ a - 1) * souleRegSmoothedUnitSeries (R := R) a c =
      (1 + X : R⟦X⟧) ^ (a * c) - 1 := by
  dsimp only [souleRegSmoothedUnitSeries]
  have hsum : ∑ j ∈ Finset.range c, (1 + X : R⟦X⟧) ^ (a * j) =
      ∑ j ∈ Finset.range c, ((1 + X : R⟦X⟧) ^ a) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ pow_mul _ a j
  rw [hsum, mul_comm, geom_sum_mul, ← pow_mul]

/-- Whenever `(c : R)` is a unit (in particular `ℓ ∤ c` in `ℤ_[ℓ]` or `c ≠ 0` in a char-`0`
field), `souleRegSmoothedUnitSeries a c` is a unit in `R⟦X⟧`. -/
theorem souleReg_isUnit_smoothedUnitSeries {R : Type*} [CommRing R] {a c : ℕ}
    (hc : IsUnit (c : R)) :
    IsUnit (souleRegSmoothedUnitSeries (R := R) a c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, souleReg_constantCoeff_smoothedUnitSeries]
  exact hc

/-- Coleman logarithmic derivative `L_{a, c} = ∂(u_{a, c}) / u_{a, c}` of a smoothed cyclotomic
unit in `A⟦X⟧` over a `ℚ`-algebra `A` (`c ≥ 1`). -/
@[expose] def souleRegSmoothedUnitLogDeriv {A : Type*} [CommRing A] [Algebra ℚ A]
    (a c : ℕ) (hc : c ≠ 0) : A⟦X⟧ :=
  let hu : IsUnit (souleRegSmoothedUnitSeries (R := A) a c) :=
    souleReg_isUnit_smoothedUnitSeries (by
      have hq : IsUnit (c : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hc)
      simpa using hq.map (algebraMap ℚ A))
  PowerSeries.mahlerDerivation A (souleRegSmoothedUnitSeries (R := A) a c) *
    ((hu.unit⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)

private theorem subst_one_add_X_pow_exp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A] (k : ℕ) :
    ((1 + X : A⟦X⟧) ^ k).subst (PowerSeries.exp A - 1) =
      PowerSeries.rescale (k : A) (PowerSeries.exp A) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp A - 1) := PowerSeries.HasSubst.exp_sub_one
  rw [← PowerSeries.coe_substAlgHom hsub, map_pow, map_add, map_one,
    PowerSeries.coe_substAlgHom hsub, PowerSeries.subst_X hsub, add_sub_cancel,
    PowerSeries.exp_pow_eq_rescale_exp]

private theorem rescale_exp_sub_one_ne_zero {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.rescale (k : A) (PowerSeries.exp A) - 1 ≠ 0 := fun h0 ↦ by
  have hc1 := congrArg (PowerSeries.coeff 1) h0
  simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    Nat.factorial_one, Nat.cast_one, pow_one,
    show (1 : ℕ) ≠ 0 by omega, ite_false, sub_zero, map_zero] at hc1
  exact (RingHom.injective (algebraMap ℚ A)).ne (Nat.cast_ne_zero.mpr hk) (by simpa using hc1)

private def bernoulliGenSeries (A : Type*) [CommRing A] [Algebra ℚ A] (t : ℚ) : A⟦X⟧ :=
  PowerSeries.map (algebraMap ℚ A)
    (PowerSeries.mk fun n ↦
      Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n))

private theorem bernoulliGenSeries_mul_exp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A]
    (t : ℚ) :
    bernoulliGenSeries A t * (PowerSeries.exp A - 1) =
      PowerSeries.X * PowerSeries.rescale (algebraMap ℚ A t) (PowerSeries.exp A) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ A)) (Polynomial.bernoulli_generating_function t)
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_exp] at h
  have hres : PowerSeries.map (algebraMap ℚ A) (PowerSeries.rescale t (PowerSeries.exp ℚ)) =
      PowerSeries.rescale (algebraMap ℚ A t) (PowerSeries.exp A) := by
    ext n
    simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_mul, map_pow]
  rw [hres] at h
  exact h

private theorem coeff_bernoulliGenSeries {A : Type*} [CommRing A] [Algebra ℚ A] (t : ℚ) (n : ℕ) :
    PowerSeries.coeff n (bernoulliGenSeries A t) =
      algebraMap ℚ A ((1 / (n.factorial : ℚ)) * (Polynomial.bernoulli n).eval t) := by
  rw [bernoulliGenSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  congr 1
  rw [Polynomial.aeval_def]
  change Polynomial.eval₂ (RingHom.id ℚ) t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) = _
  rw [Polynomial.eval₂_id, Polynomial.eval_smul, smul_eq_mul]

/-- **Coates–Wiles / Coleman logarithmic derivative Bernoulli formula**: for any `a ≥ 1`, `c ≥ 1`,
and `r ≥ 1` over a `ℚ`-algebra `A` (integral domain of characteristic `0`),
`∂^{r - 1}(∂ u_{a, c} / u_{a, c})|_{X = 0} = (c^r - 1) * a^r * B_r(1) / r`. -/
theorem souleReg_smoothedUnitLogDeriv_bernoulli {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] {a c r : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hr : 1 ≤ r) :
    PowerSeries.constantCoeff
        (souleRegLogDerivOp (r - 1) (souleRegSmoothedUnitLogDeriv (A := A) a c hc)) =
      ((c : A) ^ r - 1) * (a : A) ^ r *
        algebraMap ℚ A ((Polynomial.bernoulli r).eval 1 / (r : ℚ)) := by
  have hu : IsUnit (souleRegSmoothedUnitSeries (R := A) a c) :=
    souleReg_isUnit_smoothedUnitSeries (by
      simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hc) : IsUnit (c : ℚ)).map
        (algebraMap ℚ A))
  let L : A⟦X⟧ := souleRegSmoothedUnitLogDeriv (A := A) a c hc
  have huL : souleRegSmoothedUnitSeries (R := A) a c * L =
      PowerSeries.mahlerDerivation A (souleRegSmoothedUnitSeries (R := A) a c) := by
    dsimp only [L, souleRegSmoothedUnitLogDeriv]
    rw [mul_comm (PowerSeries.mahlerDerivation A _), ← mul_assoc, hu.mul_val_inv, one_mul]
  have hsub : PowerSeries.HasSubst (PowerSeries.exp A - 1) := PowerSeries.HasSubst.exp_sub_one
  have hsubst_u : (souleRegSmoothedUnitSeries (R := A) a c).subst (PowerSeries.exp A - 1) *
      (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) =
      PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1 := by
    have h := congrArg (PowerSeries.substAlgHom hsub)
      (souleReg_mul_smoothedUnitSeries (R := A) a c)
    simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
      subst_one_add_X_pow_exp_sub_one] at h
    rw [mul_comm] at h
    exact h
  have hder_res : ∀ k : ℕ,
      PowerSeries.derivative (PowerSeries.rescale (k : A) (PowerSeries.exp A)) =
        PowerSeries.C (k : A) * PowerSeries.rescale (k : A) (PowerSeries.exp A) := fun k ↦ by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp, pow_succ']
    have hrat : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [h1, h2]
    have hmap := congrArg (algebraMap ℚ A) hrat
    rw [map_mul, map_add, map_natCast, map_one] at hmap
    linear_combination (k : A) * (k : A) ^ n * hmap
  have hsubst_Du :
      (PowerSeries.mahlerDerivation A (souleRegSmoothedUnitSeries (R := A) a c)).subst
          (PowerSeries.exp A - 1) *
        (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) +
      (souleRegSmoothedUnitSeries (R := A) a c).subst (PowerSeries.exp A - 1) *
        (PowerSeries.C (a : A) * PowerSeries.rescale (a : A) (PowerSeries.exp A)) =
      PowerSeries.C ((a * c : ℕ) : A) *
        PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) := by
    have hd := congrArg (PowerSeries.derivative (R := A)) hsubst_u
    rw [Derivation.leibniz, map_sub, map_sub, PowerSeries.derivative_one, sub_zero, sub_zero,
      PowerSeries.derivative_subst_exp_sub_one, hder_res a, hder_res (a * c), add_comm] at hd
    simpa [smul_eq_mul, mul_comm] using hd
  have hsubst_uL :
      (souleRegSmoothedUnitSeries (R := A) a c).subst (PowerSeries.exp A - 1) *
        L.subst (PowerSeries.exp A - 1) =
      (PowerSeries.mahlerDerivation A (souleRegSmoothedUnitSeries (R := A) a c)).subst
        (PowerSeries.exp A - 1) := by
    have h := congrArg (PowerSeries.substAlgHom hsub) huL
    simpa only [map_mul, PowerSeries.coe_substAlgHom] using h
  have hG1_res : ∀ k : ℕ,
      PowerSeries.rescale (k : A) (bernoulliGenSeries A 1) *
        (PowerSeries.rescale (k : A) (PowerSeries.exp A) - 1) =
      PowerSeries.C (k : A) * PowerSeries.X *
        PowerSeries.rescale (k : A) (PowerSeries.exp A) := fun k ↦ by
    have h := congrArg (PowerSeries.rescale (k : A)) (bernoulliGenSeries_mul_exp_sub_one (A := A) 1)
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X, map_one,
      PowerSeries.rescale_one] at h
    simpa [mul_assoc] using h
  have hcancel_eq :
      (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) *
        (PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1) *
        (PowerSeries.X * L.subst (PowerSeries.exp A - 1)) =
      (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) *
        (PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1) *
        (PowerSeries.rescale ((a * c : ℕ) : A) (bernoulliGenSeries A 1) -
          PowerSeries.rescale (a : A) (bernoulliGenSeries A 1)) := by
    have h1 : (PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1) *
          L.subst (PowerSeries.exp A - 1) =
        (PowerSeries.mahlerDerivation A (souleRegSmoothedUnitSeries (R := A) a c)).subst
          (PowerSeries.exp A - 1) *
          (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) := by
      rw [← hsubst_u, ← hsubst_uL]; ring
    have hstepA :
        (PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1) *
          (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) *
          L.subst (PowerSeries.exp A - 1) =
        PowerSeries.C ((a * c : ℕ) : A) *
            PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) *
            (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) -
          PowerSeries.C (a : A) * PowerSeries.rescale (a : A) (PowerSeries.exp A) *
            (PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1) := by
      linear_combination (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) * h1 +
        (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) * hsubst_Du -
        PowerSeries.C (a : A) * PowerSeries.rescale (a : A) (PowerSeries.exp A) * hsubst_u
    linear_combination PowerSeries.X * hstepA -
      (PowerSeries.rescale (a : A) (PowerSeries.exp A) - 1) * hG1_res (a * c) +
      (PowerSeries.rescale ((a * c : ℕ) : A) (PowerSeries.exp A) - 1) * hG1_res a
  have hXL : PowerSeries.X * L.subst (PowerSeries.exp A - 1) =
      PowerSeries.rescale ((a * c : ℕ) : A) (bernoulliGenSeries A 1) -
        PowerSeries.rescale (a : A) (bernoulliGenSeries A 1) :=
    mul_left_cancel₀
      (mul_ne_zero (rescale_exp_sub_one_ne_zero ha)
        (rescale_exp_sub_one_ne_zero (Nat.mul_ne_zero ha hc))) hcancel_eq
  have hcr := congrArg (PowerSeries.coeff r) hXL
  have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hLHS_r : PowerSeries.coeff r (PowerSeries.X * L.subst (PowerSeries.exp A - 1)) =
      PowerSeries.coeff (r - 1) (L.subst (PowerSeries.exp A - 1)) := by
    conv_lhs => rw [← hr_eq]
    exact PowerSeries.coeff_succ_X_mul (r - 1) (L.subst (PowerSeries.exp A - 1))
  rw [hLHS_r, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    coeff_bernoulliGenSeries] at hcr
  change PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation A)^[r - 1] L) = _
  rw [PowerSeries.constantCoeff_iterate_mahlerDerivation L (r - 1), hcr]
  have hfac_eq : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
    conv_lhs => rw [← hr_eq, Nat.factorial_succ, hr_eq]
    push_cast; ring
  have hrat_eq : ((r - 1).factorial : A) *
      algebraMap ℚ A ((1 / (r.factorial : ℚ)) * (Polynomial.bernoulli r).eval 1) =
      algebraMap ℚ A ((Polynomial.bernoulli r).eval 1 / (r : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, hfac_eq]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1)),
      Nat.cast_ne_zero.mpr (show r ≠ 0 by omega)]
  rw [Nat.cast_mul, mul_pow, mul_sub]
  linear_combination ((c : A) ^ r - 1) * (a : A) ^ r * hrat_eq

end OddTwistAndMahler

/-! ### 4. Bloch–Kato / Perrin-Riou Dual Exponential Regulator Relation -/

section BlochKatoRegulator

/-- Twisted cyclotomic numerator power series
`N_{χ', M ℓ}(X) = ∑_{1 ≤ a ≤ M ℓ, ℓ ∤ a} (ω^{1 - r} ψ)(a) ω(a)^{-r} (1 + X)^a ∈ ℂ_[ℓ]⟦X⟧`. -/
@[expose] def souleRegPerrinRiouNumer (ℓ M : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (ψ : DirichletCharacter ℂ_[ℓ] M) (r : ℕ) : ℂ_[ℓ]⟦X⟧ :=
  ∑ a ∈ (Finset.Icc 1 (M * ℓ)).filter (fun a ↦ ¬ ℓ ∣ a),
    PowerSeries.C (souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod (M * ℓ)) *
      (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ)))⁻¹ ^ r) *
      (1 + X : ℂ_[ℓ]⟦X⟧) ^ a

/-- Constant coefficient of `souleRegPerrinRiouNumer` vanishes for every odd character `ψ`,
cancelling the simple pole of `(1 + X)^{M ℓ} - 1` at `X = 0`. -/
theorem souleReg_constantCoeff_perrinRiouNumer_eq_zero {ℓ M : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    [NeZero M] (hcop : M.Coprime ℓ) {ψ : DirichletCharacter ℂ_[ℓ] M} (hodd : ψ.Odd) (r : ℕ) :
    PowerSeries.constantCoeff (souleRegPerrinRiouNumer ℓ M hℓ2 ψ r) = 0 := by
  dsimp only [souleRegPerrinRiouNumer]
  rw [map_sum]
  have hsum :
      ∑ a ∈ (Finset.Icc 1 (M * ℓ)).filter (fun a ↦ ¬ ℓ ∣ a),
        PowerSeries.constantCoeff
          (PowerSeries.C (souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod (M * ℓ)) *
            (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ)))⁻¹ ^ r) *
            (1 + X : ℂ_[ℓ]⟦X⟧) ^ a) =
      ∑ a ∈ (Finset.Icc 1 (M * ℓ)).filter (fun a ↦ ¬ ℓ ∣ a),
        souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod (M * ℓ)) *
          (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ)))⁻¹ ^ r :=
    Finset.sum_congr rfl fun a _ ↦ by
      simp only [map_mul, PowerSeries.constantCoeff_C, map_pow, map_add, map_one,
        PowerSeries.constantCoeff_X, add_zero, one_pow, mul_one]
  rw [hsum]
  exact souleReg_twistedOddChar_sum_coprime_eq_zero hℓ2 hcop hodd r

/-- Cyclotomic denominator unit `U_F(X) = ∑_{j < F} (1 + X)^j ∈ ℂ_[ℓ]⟦X⟧` satisfying
`X * U_F(X) = (1 + X)^F - 1` and `constantCoeff U_F = F`. -/
@[expose] def souleRegCyclotomicDenomUnit (ℓ F : ℕ) [Fact ℓ.Prime] : ℂ_[ℓ]⟦X⟧ :=
  ∑ j ∈ Finset.range F, (1 + X : ℂ_[ℓ]⟦X⟧) ^ j

theorem souleReg_X_mul_cyclotomicDenomUnit (ℓ F : ℕ) [Fact ℓ.Prime] :
    (X : ℂ_[ℓ]⟦X⟧) * souleRegCyclotomicDenomUnit ℓ F = (1 + X : ℂ_[ℓ]⟦X⟧) ^ F - 1 := by
  dsimp only [souleRegCyclotomicDenomUnit]
  have h := geom_sum_mul (1 + X : ℂ_[ℓ]⟦X⟧) F
  rw [add_sub_cancel_left] at h
  rw [mul_comm, h]

theorem souleReg_isUnit_cyclotomicDenomUnit (ℓ : ℕ) [Fact ℓ.Prime] {F : ℕ} (hF : F ≠ 0) :
    IsUnit (souleRegCyclotomicDenomUnit ℓ F) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hc : PowerSeries.constantCoeff (souleRegCyclotomicDenomUnit ℓ F) = (F : ℂ_[ℓ]) := by
    simp [souleRegCyclotomicDenomUnit, map_sum]
  rw [hc]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hF)

/-- **Bloch–Kato / Perrin-Riou / Coleman regulator power series**
`H_{χ', M ℓ}(X) = (N_{χ', M ℓ}(X) / X) / U_{M ℓ}(X) ∈ ℂ_[ℓ]⟦X⟧`. -/
@[expose] def souleRegPerrinRiouSeries (ℓ M : ℕ) [hp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) [NeZero M]
    (ψ : DirichletCharacter ℂ_[ℓ] M) (r : ℕ) : ℂ_[ℓ]⟦X⟧ :=
  let hF : M * ℓ ≠ 0 := Nat.mul_ne_zero (NeZero.ne M) hp.out.ne_zero
  let hu := souleReg_isUnit_cyclotomicDenomUnit ℓ hF
  PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + 1) (souleRegPerrinRiouNumer ℓ M hℓ2 ψ r)) *
    ((hu.unit⁻¹ : ℂ_[ℓ]⟦X⟧ˣ) : ℂ_[ℓ]⟦X⟧)

/-- Exact functional equation `((1 + X)^{M ℓ} - 1) * H_{χ', M ℓ}(X) = N_{χ', M ℓ}(X)` for the
Perrin-Riou / Coleman regulator power series. -/
theorem souleReg_perrinRiouSeries_spec {ℓ M : ℕ} [hp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) [NeZero M]
    (hcop : M.Coprime ℓ) {ψ : DirichletCharacter ℂ_[ℓ] M} (hodd : ψ.Odd) (r : ℕ) :
    ((1 + X : ℂ_[ℓ]⟦X⟧) ^ (M * ℓ) - 1) * souleRegPerrinRiouSeries ℓ M hℓ2 ψ r =
      souleRegPerrinRiouNumer ℓ M hℓ2 ψ r := by
  have hF : M * ℓ ≠ 0 := Nat.mul_ne_zero (NeZero.ne M) hp.out.ne_zero
  let hu := souleReg_isUnit_cyclotomicDenomUnit ℓ hF
  have hshift : (X : ℂ_[ℓ]⟦X⟧) *
      PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + 1) (souleRegPerrinRiouNumer ℓ M hℓ2 ψ r)) =
      souleRegPerrinRiouNumer ℓ M hℓ2 ψ r := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        souleReg_constantCoeff_perrinRiouNumer_eq_zero hℓ2 hcop hodd r]
    | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hinv : souleRegCyclotomicDenomUnit ℓ (M * ℓ) *
      ((hu.unit⁻¹ : ℂ_[ℓ]⟦X⟧ˣ) : ℂ_[ℓ]⟦X⟧) = 1 := hu.mul_val_inv
  dsimp only [souleRegPerrinRiouSeries]
  rw [← souleReg_X_mul_cyclotomicDenomUnit ℓ (M * ℓ)]
  linear_combination souleRegCyclotomicDenomUnit ℓ (M * ℓ) *
    ((hu.unit⁻¹ : ℂ_[ℓ]⟦X⟧ˣ) : ℂ_[ℓ]⟦X⟧) * hshift +
    souleRegPerrinRiouNumer ℓ M hℓ2 ψ r * hinv

/-- **Bloch–Kato / Perrin-Riou dual exponential regulator evaluation** at weight `r`:
`exp^*_{BK}(c_{M, r})^\psi = -∂^{r - 1}(H_{χ', M ℓ})|_{X = 0} ∈ ℂ_[ℓ]`. -/
@[expose] def souleRegDualExpRegulator (ℓ M : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) [NeZero M]
    (ψ : DirichletCharacter ℂ_[ℓ] M) (r : ℕ) : ℂ_[ℓ] :=
  -PowerSeries.constantCoeff
    (souleRegLogDerivOp (r - 1) (souleRegPerrinRiouSeries ℓ M hℓ2 ψ r))

/-- **Bloch–Kato / Perrin-Riou Dual Exponential Regulator Theorem**: for every odd prime `ℓ`,
modulus `M ≥ 1` coprime to `ℓ`, odd Dirichlet character `ψ : DirichletCharacter ℂ_[ℓ] M`, and
weight `r = 2 * m + 2`, the dual exponential regulator evaluation coincides identically with
the Kubota–Leopoldt `ℓ`-adic special value `L_ℓ(1 - r, ω^{1 - r} ψ)`:
`souleRegDualExpRegulator ℓ M hℓ2 ψ (2m + 2) = L_ℓ(1 - (2m + 2), ω^{1 - (2m + 2)} ψ)`. -/
theorem souleReg_blochKato_dualExp_eq_padicLFunction {ℓ M : ℕ} [hp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    [NeZero M] (hcop : M.Coprime ℓ) {ψ : DirichletCharacter ℂ_[ℓ] M} (hodd : ψ.Odd) (m : ℕ) :
    souleRegDualExpRegulator ℓ M hℓ2 ψ (souleRegWeight m) =
      padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
        (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) := by
  set r : ℕ := souleRegWeight m
  set F : ℕ := M * ℓ
  have hr_eq : 2 * m + 1 + 1 = r := by dsimp only [r, souleRegWeight]
  have hr_sub : r - 1 = 2 * m + 1 := by omega
  have hF0 : F ≠ 0 := Nat.mul_ne_zero (NeZero.ne M) hp.out.ne_zero
  have hFq : teichmullerConductor ℓ ∣ F := by
    rw [teichmullerConductor_of_ne_two hℓ2]; exact dvd_mul_left ℓ M
  let H : ℂ_[ℓ]⟦X⟧ := souleRegPerrinRiouSeries ℓ M hℓ2 ψ r
  have hspec := souleReg_perrinRiouSeries_spec hℓ2 hcop hodd r
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℂ_[ℓ] - 1) := PowerSeries.HasSubst.exp_sub_one
  set S : Finset ℕ := (Finset.Icc 1 F).filter (fun a ↦ ¬ ℓ ∣ a)
  set w : ℕ → ℂ_[ℓ] := fun a ↦
    souleRegTwistedOddChar ℓ M hℓ2 ψ r (a : ZMod F) *
      (teichmullerDirichletChar ℓ (a : ZMod (teichmullerConductor ℓ)))⁻¹ ^ r
  have hsubst_spec :
      (PowerSeries.rescale (F : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) - 1) *
        H.subst (PowerSeries.exp ℂ_[ℓ] - 1) =
      ∑ a ∈ S, PowerSeries.C (w a) * PowerSeries.rescale (a : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) := by
    have h := congrArg (PowerSeries.substAlgHom hsub) hspec
    simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
      subst_one_add_X_pow_exp_sub_one] at h
    rw [h]
    dsimp only [souleRegPerrinRiouNumer]
    rw [← PowerSeries.coe_substAlgHom hsub, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_C,
      subst_one_add_X_pow_exp_sub_one]
    rfl
  have hG_res : ∀ a : ℕ,
      PowerSeries.rescale (F : ℂ_[ℓ]) (bernoulliGenSeries ℂ_[ℓ] ((a : ℚ) / (F : ℚ))) *
        (PowerSeries.rescale (F : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) - 1) =
      PowerSeries.C (F : ℂ_[ℓ]) * PowerSeries.X *
        PowerSeries.rescale (a : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) := fun a ↦ by
    have h := congrArg (PowerSeries.rescale (F : ℂ_[ℓ]))
      (bernoulliGenSeries_mul_exp_sub_one (A := ℂ_[ℓ]) ((a : ℚ) / (F : ℚ)))
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X, PowerSeries.rescale_rescale] at h
    have hmulF : algebraMap ℚ ℂ_[ℓ] ((a : ℚ) / (F : ℚ)) * (F : ℂ_[ℓ]) = (a : ℂ_[ℓ]) := by
      rw [map_div₀, map_natCast, map_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hF0)]
    rw [hmulF] at h
    simpa [mul_assoc] using h
  have hcancel :
      (PowerSeries.rescale (F : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) - 1) *
        (PowerSeries.C (F : ℂ_[ℓ]) * (PowerSeries.X * H.subst (PowerSeries.exp ℂ_[ℓ] - 1))) =
      (PowerSeries.rescale (F : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) - 1) *
        ∑ a ∈ S, PowerSeries.C (w a) *
          PowerSeries.rescale (F : ℂ_[ℓ]) (bernoulliGenSeries ℂ_[ℓ] ((a : ℚ) / (F : ℚ))) := by
    rw [Finset.mul_sum]
    have hRHS : ∑ a ∈ S,
        (PowerSeries.rescale (F : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) - 1) *
          (PowerSeries.C (w a) * PowerSeries.rescale (F : ℂ_[ℓ])
            (bernoulliGenSeries ℂ_[ℓ] ((a : ℚ) / (F : ℚ)))) =
        PowerSeries.C (F : ℂ_[ℓ]) * PowerSeries.X *
          ∑ a ∈ S, PowerSeries.C (w a) *
            PowerSeries.rescale (a : ℂ_[ℓ]) (PowerSeries.exp ℂ_[ℓ]) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      linear_combination PowerSeries.C (w a) * hG_res a
    rw [hRHS, ← hsubst_spec]; ring
  have hcr := congrArg (PowerSeries.coeff r)
    (mul_left_cancel₀ (rescale_exp_sub_one_ne_zero hF0) hcancel)
  rw [PowerSeries.coeff_C_mul, ← hr_eq, PowerSeries.coeff_succ_X_mul, hr_eq, map_sum] at hcr
  have hRHS_r : ∀ a ∈ S,
      PowerSeries.coeff r (PowerSeries.C (w a) * PowerSeries.rescale (F : ℂ_[ℓ])
          (bernoulliGenSeries ℂ_[ℓ] ((a : ℚ) / (F : ℚ)))) =
      w a * (F : ℂ_[ℓ]) ^ r * ((r.factorial : ℂ_[ℓ])⁻¹ *
        (((Polynomial.bernoulli r).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) := fun a _ ↦ by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_bernoulliGenSeries]
    simp only [one_div, map_mul, map_inv₀, map_natCast, eq_ratCast]
    ring
  rw [Finset.sum_congr rfl hRHS_r] at hcr
  have hF_ne : (F : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hF0
  have hr_ne : (r : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((2 * m + 1).factorial : ℂ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_eq : (r.factorial : ℂ_[ℓ]) = (r : ℂ_[ℓ]) * ((2 * m + 1).factorial : ℂ_[ℓ]) := by
    rw [← hr_eq, Nat.factorial_succ]; push_cast; ring
  have hpowF : (F : ℂ_[ℓ]) ^ r = (F : ℂ_[ℓ]) * (F : ℂ_[ℓ]) ^ (2 * m + 1) := by
    rw [← hr_eq, pow_succ']
  have hpadicL := padicLFunction_one_sub_natCast_succ (p := ℓ)
    (souleRegTwistedOddChar ℓ M hℓ2 ψ r) hFq dvd_rfl hF0 (2 * m + 1)
  rw [hr_eq] at hpadicL
  rw [hpadicL]
  dsimp only [souleRegDualExpRegulator, souleRegLogDerivOp]
  rw [hr_sub, PowerSeries.constantCoeff_iterate_mahlerDerivation H (2 * m + 1)]
  have hcoeff_eq : PowerSeries.coeff (2 * m + 1) (H.subst (PowerSeries.exp ℂ_[ℓ] - 1)) =
      (F : ℂ_[ℓ])⁻¹ * ∑ a ∈ S, w a * (F : ℂ_[ℓ]) ^ r *
        ((r.factorial : ℂ_[ℓ])⁻¹ *
          (((Polynomial.bernoulli r).eval ((a : ℚ) / (F : ℚ)) : ℚ) : ℂ_[ℓ])) := by
    rw [← hcr, inv_mul_cancel_left₀ hF_ne]
  rw [hcoeff_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hpowF, hfac_eq, mul_inv]
  field_simp [hF_ne, hr_ne, hfac_ne]
  dsimp only [w]
  rw [one_div]
  ring

/-- **DVR regulator-image colength bound**: over any DVR `𝒪`, if an `𝒪`-linear regulator map
`reg : H1 →ₗ[𝒪] 𝒪` carries the Soulé cyclotomic submodule `C_Soule ≤ H1` into `Ideal.span {L_val}`
(`L_val ≠ 0`) and induces an injective descent `(H1 ⧸ C_Soule) ↪ 𝒪 ⧸ Ideal.span {L_val}`, then
`Module.length 𝒪 (H1 ⧸ C_Soule) ≤ addVal 𝒪 L_val` and `Module.length 𝒪 (H1 ⧸ C_Soule) < ⊤`. -/
theorem souleReg_regulator_colength_le_addVal {𝒪 H1 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup H1] [Module 𝒪 H1]
    (C_Soule : Submodule 𝒪 H1) (reg : H1 →ₗ[𝒪] 𝒪) {L_val : 𝒪} (hL : L_val ≠ 0)
    (himg : C_Soule.map reg = Ideal.span {L_val})
    (hinj : Function.Injective reg) :
    Module.length 𝒪 (H1 ⧸ C_Soule) ≤ IsDiscreteValuationRing.addVal 𝒪 L_val ∧
      Module.length 𝒪 (H1 ⧸ C_Soule) < ⊤ := by
  let qMap : (H1 ⧸ C_Soule) →ₗ[𝒪] (𝒪 ⧸ Ideal.span {L_val}) :=
    Submodule.mapQ C_Soule (Ideal.span {L_val}) reg (by
      intro x hx
      rw [Submodule.mem_comap, ← himg]
      exact Submodule.mem_map_of_mem hx)
  have hq_inj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker] at hy
    change Submodule.Quotient.mk (reg x) = (0 : 𝒪 ⧸ Ideal.span {L_val}) at hy
    rw [Submodule.Quotient.mk_eq_zero, ← himg] at hy
    obtain ⟨c, hc, hce⟩ := Submodule.mem_map.mp hy
    have hxc : x = c := hinj hce.symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hxc ▸ hc)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hL hϖ
  have hI : Ideal.span {(u : 𝒪) * ϖ ^ k} = IsLocalRing.maximalIdeal 𝒪 ^ k := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  have hlen : Module.length 𝒪 (𝒪 ⧸ Ideal.span {(u : 𝒪) * ϖ ^ k}) = (k : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq _ _ hI).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal 𝒪 k]
  have hval : IsDiscreteValuationRing.addVal 𝒪 ((u : 𝒪) * ϖ ^ k) = (k : ℕ∞) :=
    IsDiscreteValuationRing.addVal_def' u hϖ k
  have hle : Module.length 𝒪 (H1 ⧸ C_Soule) ≤ (k : ℕ∞) :=
    hlen ▸ Module.length_le_of_injective qMap hq_inj
  exact ⟨hval ▸ hle, lt_of_le_of_lt hle (ENat.natCast_lt_top k)⟩

end BlochKatoRegulator

/-! ### 5. Concrete Ground Realizations (`ℓ = 11, m = 2`; `ℓ = 19, m = 4`) and Sharpness -/

section GroundAndSharpness

/-- Explicit odd quadratic Dirichlet character `χ_{-4}` modulo `4` valued in `ℂ_[ℓ]`. -/
@[expose] def souleRegChiNeg4 (ℓ : ℕ) [Fact ℓ.Prime] : DirichletCharacter ℂ_[ℓ] 4 :=
  MulChar.ofUnitHom
    { toFun := fun u ↦ if u = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have h4 : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide
        have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
        rcases h4 a with rfl | rfl <;> rcases h4 b with rfl | rfl <;> simp [hne] }

/-- `souleRegChiNeg4 ℓ` is an odd Dirichlet character (`χ_{-4}(-1) = -1`). -/
theorem souleReg_chiNeg4_odd (ℓ : ℕ) [Fact ℓ.Prime] : (souleRegChiNeg4 ℓ).Odd := by
  rw [DirichletCharacter.Odd]
  have hneg : (-1 : ZMod 4) = ((-1 : (ZMod 4)ˣ) : ZMod 4) := rfl
  rw [hneg, souleRegChiNeg4, MulChar.ofUnitHom_coe]
  have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
  simp [hne]

/-- Explicit odd quadratic Dirichlet character `χ_{-3}` modulo `3` valued in `ℂ_[ℓ]`. -/
@[expose] def souleRegChiNeg3 (ℓ : ℕ) [Fact ℓ.Prime] : DirichletCharacter ℂ_[ℓ] 3 :=
  MulChar.ofUnitHom
    { toFun := fun u ↦ if u = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have h3 : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
        have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
        rcases h3 a with rfl | rfl <;> rcases h3 b with rfl | rfl <;> simp [hne] }

/-- `souleRegChiNeg3 ℓ` is an odd Dirichlet character (`χ_{-3}(-1) = -1`). -/
theorem souleReg_chiNeg3_odd (ℓ : ℕ) [Fact ℓ.Prime] : (souleRegChiNeg3 ℓ).Odd := by
  rw [DirichletCharacter.Odd]
  have hneg : (-1 : ZMod 3) = ((-1 : (ZMod 3)ˣ) : ZMod 3) := rfl
  rw [hneg, souleRegChiNeg3, MulChar.ofUnitHom_coe]
  have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
  simp [hne]

private theorem souleReg_bernoulli_six : _root_.bernoulli 6 = (1 : ℚ) / 42 := by
  have hb3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have hb5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have hsum := _root_.sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, hb3, hb5,
    _root_.bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (4 : ℕ) ≠ 1),
    _root_.bernoulli'_four] at hsum
  norm_num [Nat.choose] at hsum; linarith

private theorem souleReg_bernoulli_ten : _root_.bernoulli 10 = (5 : ℚ) / 66 := by
  have hb3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have hb5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have hb7 : _root_.bernoulli 7 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by norm_num)
  have hb9 : _root_.bernoulli 9 = 0 := _root_.bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by norm_num)
  have hb6 := souleReg_bernoulli_six
  have hb8 : _root_.bernoulli 8 = -(1 : ℚ) / 30 := by
    have hsum := _root_.sum_bernoulli 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, hb3, hb5, hb6, hb7,
      _root_.bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (4 : ℕ) ≠ 1),
      _root_.bernoulli'_four] at hsum
    norm_num [Nat.choose] at hsum; linarith
  have hsum := _root_.sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, hb3, hb5, hb6, hb7, hb8, hb9,
    _root_.bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (4 : ℕ) ≠ 1),
    _root_.bernoulli'_four] at hsum
  norm_num [Nat.choose] at hsum; linarith

/-- **Ground realization at `ℓ = 11, m = 2` (`r = 6`, dual weight `-5`)**:
1. Weight `r = 6 ≥ 6`, dual weight `1 - r = -5`, and `bernoulli 6 = 1/42` (`11 ∤ 42`);
2. Both `ω^{-5} χ_{-4}` (mod `44`) and `ω^{-5} χ_{-3}` (mod `33`) are even, strictly nontrivial,
   and satisfy the exact Bloch–Kato / Perrin-Riou dual exponential regulator identity;
3. Concrete tame-prime Euler-system norm relation holds at `q = 3 ∤ 44` (`15 * 3 ≡ 1 [MOD 44]`)
   on `ℂ` primitive `132`-nd roots of unity;
4. Concrete smoothed cyclotomic logarithmic derivative at `a = 1, c = 2, r = 6` equals
   `(2^6 - 1) * (1 / 252) = 1 / 4` in `ℚ`. -/
theorem souleReg_ground_ell11_m2 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    souleRegWeight 2 = 6 ∧
      souleRegDualWeight 2 = -5 ∧
      _root_.bernoulli 6 = (1 : ℚ) / 42 ∧
      (souleRegTwistedOddChar 11 4 (by decide) (souleRegChiNeg4 11) 6).Even ∧
      souleRegTwistedOddChar 11 4 (by decide) (souleRegChiNeg4 11) 6 ≠ 1 ∧
      souleRegDualExpRegulator 11 4 (by decide) (souleRegChiNeg4 11) 6 =
        padicLFunction 11 (souleRegTwistedOddChar 11 4 (by decide) (souleRegChiNeg4 11) 6)
          (1 - (6 : ℂ_[11])) ∧
      souleRegDualExpRegulator 11 3 (by decide) (souleRegChiNeg3 11) 6 =
        padicLFunction 11 (souleRegTwistedOddChar 11 3 (by decide) (souleRegChiNeg3 11) 6)
          (1 - (6 : ℂ_[11])) ∧
      PowerSeries.constantCoeff
          (souleRegLogDerivOp 5 (souleRegSmoothedUnitLogDeriv (A := ℚ) 1 2 (by decide))) =
        (1 : ℚ) / 4 ∧
      (∀ (ζ : ℂ), IsPrimitiveRoot ζ (3 * 44) →
        (∏ j ∈ (Finset.range 3).filter (fun j ↦ ¬ 3 ∣ (1 + 44 * j)),
            smoothedCyclotomicFactor ζ (1 + 44 * j) 5) *
          smoothedCyclotomicFactor (ζ ^ 3) (1 * 15) 5 =
          smoothedCyclotomicFactor (ζ ^ 3) 1 5) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hB6 : _root_.bernoulli 6 = (1 : ℚ) / 42 := souleReg_bernoulli_six
  have hB6_eval1 : (Polynomial.bernoulli 6).eval (1 : ℚ) = (1 : ℚ) / 42 := by
    rw [Polynomial.bernoulli_eval_one, ← _root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), hB6]
  have hlog := souleReg_smoothedUnitLogDeriv_bernoulli (A := ℚ) (a := 1) (c := 2) (r := 6)
    (by decide) (by decide) (by decide)
  rw [hB6_eval1] at hlog
  refine ⟨rfl, rfl, hB6,
    souleReg_twistedOddChar_even (by decide) (souleReg_chiNeg4_odd 11) ⟨3, rfl⟩,
    souleReg_twistedOddChar_ne_one (by decide) (by decide) (souleRegChiNeg4 11) ⟨3, rfl⟩,
    souleReg_blochKato_dualExp_eq_padicLFunction (ℓ := 11) (M := 4) (by decide) (by decide)
      (souleReg_chiNeg4_odd 11) 2,
    souleReg_blochKato_dualExp_eq_padicLFunction (ℓ := 11) (M := 3) (by decide) (by decide)
      (souleReg_chiNeg3_odd 11) 2,
    hlog.trans (by norm_num),
    fun ζ hζ ↦ souleReg_tamePrime_euler_norm_relation (by omega) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) hζ rfl⟩

/-- **Ground realization at `ℓ = 19, m = 4` (`r = 10`, dual weight `-9`)**:
verifies weight `r = 10`, dual weight `-9`, `bernoulli 10 = 5/66`, evenness and nontriviality of
`ω^{-9} χ_{-4}` mod `76`, and the exact Bloch–Kato / Perrin-Riou dual exponential identity
matching `L_19(-9, ω^{-9} χ_{-4})`. -/
theorem souleReg_ground_ell19_m4 :
    let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    souleRegWeight 4 = 10 ∧
      souleRegDualWeight 4 = -9 ∧
      _root_.bernoulli 10 = (5 : ℚ) / 66 ∧
      (souleRegTwistedOddChar 19 4 (by decide) (souleRegChiNeg4 19) 10).Even ∧
      souleRegTwistedOddChar 19 4 (by decide) (souleRegChiNeg4 19) 10 ≠ 1 ∧
      souleRegDualExpRegulator 19 4 (by decide) (souleRegChiNeg4 19) 10 =
        padicLFunction 19 (souleRegTwistedOddChar 19 4 (by decide) (souleRegChiNeg4 19) 10)
          (1 - (10 : ℂ_[19])) := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine ⟨rfl, rfl, souleReg_bernoulli_ten,
    souleReg_twistedOddChar_even (by decide) (souleReg_chiNeg4_odd 19) ⟨5, rfl⟩,
    souleReg_twistedOddChar_ne_one (by decide) (by decide) (souleRegChiNeg4 19) ⟨5, rfl⟩,
    souleReg_blochKato_dualExp_eq_padicLFunction (ℓ := 19) (M := 4) (by decide) (by decide)
      (souleReg_chiNeg4_odd 19) 4⟩

/-- **Sharpness counterexamples (even-character vanishing and wild-prime Frobenius failure)**:
1. For every odd prime `ℓ`, `M ≥ 1`, EVEN character `ψ` mod `M`, and `m : ℕ`, the twist
   `ω^{1 - (2m+2)} ψ` is ODD, forcing `L_ℓ(1 - (2m+2), ω^{1 - (2m+2)} ψ) = 0` identically;
2. At the wild prime `q = ℓ` dividing `M * ℓ`, `¬ q.Coprime (M * ℓ)` and no integer inverse `u_q`
   with `u_q * q ≡ 1 [MOD M * ℓ]` exists, breaking the tame-prime Euler norm relation. -/
theorem souleReg_sharpness_evenChar_and_wildPrime {ℓ M : ℕ} [hp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    [NeZero M] {ψ : DirichletCharacter ℂ_[ℓ] M} (heven : ψ.Even) (m : ℕ) :
    (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m)).Odd ∧
      padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
          (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) = 0 ∧
      ¬ ℓ.Coprime (M * ℓ) ∧
      ¬ ∃ u : ℕ, u * ℓ ≡ 1 [MOD M * ℓ] := by
  have hd1 : teichmullerConductor ℓ ∣ M * ℓ := by
    rw [teichmullerConductor_of_ne_two hℓ2]; exact dvd_mul_left ℓ M
  have hd2 : M ∣ M * ℓ := dvd_mul_right M ℓ
  have hω_odd : (teichmullerPow ℓ (1 - ((souleRegWeight m : ℕ) : ℤ))).Odd :=
    (teichmullerPow_odd_iff (p := ℓ) _).mpr
      ⟨-(m + 1 : ℤ), by dsimp only [souleRegWeight]; push_cast; ring⟩
  have hneg : (-1 : ZMod (M * ℓ)) = ((-1 : (ZMod (M * ℓ))ˣ) : ZMod (M * ℓ)) := rfl
  have hχ_odd : (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m)).Odd := by
    rw [DirichletCharacter.Odd, souleRegTwistedOddChar, MulChar.mul_apply, hneg,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd1 (-1),
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd2 (-1),
      Units.val_neg, Units.val_one, ZMod.cast_neg hd1, ZMod.cast_one hd1,
      ZMod.cast_neg hd2, ZMod.cast_one hd2, hω_odd, heven, mul_one]
  have hnat : ∀ n : ℕ, ‖(n : ℂ_[ℓ])‖ ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  have hs_lt : ‖(1 : ℂ_[ℓ]) - ((souleRegWeight m : ℕ) : ℂ_[ℓ])‖ < padicPowerRadius ℓ := by
    rw [sub_eq_add_neg]
    exact ((IsUltrametricDist.norm_add_le_max (1 : ℂ_[ℓ]) _).trans
      (max_le (by simp) (by simpa [norm_neg] using hnat _))).trans_lt one_lt_padicPowerRadius
  have _ : NeZero (M * ℓ) := ⟨Nat.mul_ne_zero (NeZero.ne M) hp.out.ne_zero⟩
  have hnoinv : ¬ ∃ u : ℕ, u * ℓ ≡ 1 [MOD M * ℓ] := by
    rintro ⟨u, hu⟩
    have hd : ℓ ∣ (u * ℓ) % (M * ℓ) := (Nat.dvd_add_right
      (dvd_mul_of_dvd_left (dvd_mul_left ℓ M) _)).mp
        ((Nat.div_add_mod (u * ℓ) (M * ℓ)).symm ▸ dvd_mul_left ℓ u)
    rw [Nat.ModEq] at hu
    rw [hu, Nat.mod_eq_of_lt (by
      have := Nat.pos_of_ne_zero (NeZero.ne M); have := hp.out.two_le; nlinarith)] at hd
    exact hp.out.not_dvd_one hd
  exact ⟨hχ_odd, padicLFunction_eq_zero_of_odd hχ_odd hs_lt,
    fun hc ↦ hp.out.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_left ℓ M)), hnoinv⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end

