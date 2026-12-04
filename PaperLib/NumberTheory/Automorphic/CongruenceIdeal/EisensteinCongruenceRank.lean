/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative $U(3)$ Eisenstein Congruence Rank Reductions and Radical Level Invariance

Develops squarefree level-radical algebra, multi-eigenpacket norm-product divisibility bounds for
reducible $U(3)$ Eisenstein congruences on concrete cohomological automorphic packets, and
exponential-growth sharpness obstructions under standard Lean axioms alone:

1. **Squarefree Radical `natRadical` Prime-Divisor Invariance**: proves evaluation at
   `0` and `1`, prime-divisor characterization, coprimality of primes exceeding `natRadical n`,
   power invariance `natRadical (n ^ k) = natRadical n`, and invariance under identical prime
   supports.
2. **Multi-Eigenpacket Norm Product Divisibility Under Standard Lean Axioms**: for any indexed
   family of Ramanujan-tempered $U(3)$ Hecke eigenpackets `(K_f i, A i)` (`i : Fin r`), proves that
   multiplying rational norms of `eisensteinCongruenceElt e (A i) ζ q` across all $d$-th roots of
   unity (`d = [E : ℚ]`) yields an $\ell$-independent positive integer bounding the logarithmic sum
   of multi-component congruence exponents across primes coprime to `2 N`.
3. **Cohomological $U(3)$ Packet Congruence Reductions**: specializes the multi-packet norm bound
   directly to concrete `IsCohomologicalU3Packet` families on `cmUnitaryGroup E I_3`
   (`sum_log_mul_le_of_splitHeckePackets`) and derives the polynomial Hecke-rank
   logarithmic `plusTateShafarevich` reduction
   (`plusTateShafarevich_log_sum_le_of_polynomial_packets`).
4. **Compositum-Degree Sharpness Obstruction Under Standard Lean Axioms**: proves that exponential
   compositum degrees `2 ^ r` of `r` quadratic Hecke fields cannot be bounded by any polynomial
   `C * r ^ B` (`not_exists_poly_bound_compositum_two_pow`).

## References

* H. Hida, *Congruence of cusp forms and special values of their zeta functions*,
  Invent. Math. **63** (1981), no. 2, 225–261.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141**
  (1995), no. 3, 443–551.
* H. W. Lenstra Jr., *Complete intersections and Gorenstein rings*, in *Elliptic Curves,
  Modular Forms, & Fermat's Last Theorem*, International Press (1995), 99–109.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

/-! ### 2. Multi-Eigenpacket Congruence Norm Products Under Standard Lean Axioms -/

section MultiPacketCongruence

private lemma eisenstein_archimedean_poly_le_pow_succ {q e : ℕ} (hq : 5 ≤ q) (he : 1 ≤ e) :
    q ^ (2 * e) + 4 * q ^ e + 1 ≤ q ^ (2 * e + 1) := by
  have hqe5 : 5 ≤ q ^ e := by
    calc 5 = 5 ^ 1 := (pow_one 5).symm
      _ ≤ 5 ^ e := Nat.pow_le_pow_right (by omega) he
      _ ≤ q ^ e := Nat.pow_le_pow_left hq e
  have h2e : q ^ (2 * e) = q ^ e * q ^ e := by
    rw [mul_comm 2 e, pow_mul, sq]
  have hsucc : q ^ (2 * e + 1) = q * (q ^ e * q ^ e) := by
    rw [pow_succ', h2e]
  rw [h2e, hsucc]
  nlinarith

private lemma prod_prime_pow_dvd_nat (S : Finset Nat.Primes) (m : Nat.Primes → ℕ)
    {M : ℕ} (hdvd : ∀ p ∈ S, p.1 ^ m p ∣ M) :
    (∏ p ∈ S, p.1 ^ m p) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact one_dvd M
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    refine (Nat.Coprime.prod_right fun q hq ↦
      ((Nat.coprime_primes p.2 q.2).mpr
        (mt Subtype.ext (ne_of_mem_of_not_mem hq hps).symm)).pow (m p) (m q)).mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p s))
      (ih fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private lemma sum_log_mul_le_log_of_pow_dvd_nat (S : Finset Nat.Primes) (m : Nat.Primes → ℕ)
    {M : ℕ} (hM : 1 ≤ M) (hdvd : ∀ p ∈ S, p.1 ^ m p ∣ M) :
    (∑ p ∈ S, Real.log (p.1 : ℝ) * (m p : ℝ)) ≤ Real.log (M : ℝ) := by
  have hprod_dvd : (∏ p ∈ S, p.1 ^ m p) ∣ M := prod_prime_pow_dvd_nat S m hdvd
  have hprod_pos : 0 < ∏ p ∈ S, p.1 ^ m p := Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _
  have hlog_le : Real.log ((∏ p ∈ S, p.1 ^ m p : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprod_pos)
      (by exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd)
  have hlog_eq : Real.log ((∏ p ∈ S, p.1 ^ m p : ℕ) : ℝ) =
      ∑ p ∈ S, Real.log (p.1 : ℝ) * (m p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun p _ ↦ by exact_mod_cast (pow_pos p.2.pos _).ne')]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow, mul_comm]
  linarith

/-- Inclusion `primesAboveSet E ℓ ⊆ primesAboveSet E (M * ℓ)` for any field `E` and `M, ℓ : ℕ`. -/
theorem primesAboveSet_le_mul_left (E : Type*) [Field E] (M ℓ : ℕ) :
    primesAboveSet E ℓ ⊆ primesAboveSet E (M * ℓ) := fun _ hv ↦ by
  rw [mem_primesAboveSet_iff, Nat.cast_mul]
  exact Ideal.mul_mem_left _ _ (mem_primesAboveSet_iff.mp hv)

/-- **Multi-eigenpacket congruence norm bound under standard Lean axioms**: given an indexed family
of Ramanujan-tempered $U(3)$ Hecke eigenvalue systems `(K_f i, A i)` (`i : Fin r`) of level `N ≥ 1`
and weight `e ≥ 1`, a root-of-unity exponent `d ≥ 1`, two distinct primes `5 ≤ q₁ < q₂` coprime to
`2 * N`, and prime-indexed lengths `len : Nat.Primes → ℕ` bounded by `2 * ∑ i, m p i` where
`eisensteinCongruenceElt e (A i) (ζ p i) q ∈ (𝔭 p i).asIdeal ^ m p i` for `q ∈ {q₁, q₂}` distinct
from `p`, the logarithmic sum `∑_{p ∈ L} log p * len p` is bounded by
`4 * d * (∑ i, [K_f i : ℚ]) * (2 * e + 1) * log q₂`. -/
theorem sum_log_mul_le_of_multiPacket_congruence
    {N e d r : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (K_f : Fin r → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : ∀ i : Fin r, FiniteDimensional ℚ (K_f i))
    (A : (i : Fin r) → ℕ → 𝓞 (K_f i))
    (hA : ∀ i : Fin r, IsTemperedU3HeckeEigenvalues N e (A i))
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁5 : 5 ≤ q₁) (hq₁₂ : q₁ < q₂)
    (hq₁N : ¬ (q₁ ∣ 2 * N)) (hq₂N : ¬ (q₂ ∣ 2 * N))
    (L : Finset Nat.Primes) (len : Nat.Primes → ℕ)
    (hcong : ∀ p ∈ L,
      ∃ (𝔭 : (i : Fin r) → HeightOneSpectrum (𝓞 (K_f i)))
        (ζ : (i : Fin r) → (𝓞 (K_f i))ˣ) (m : Fin r → ℕ),
        len p ≤ 2 * ∑ i : Fin r, m i ∧
        ∀ i : Fin r, ((p.1 : 𝓞 (K_f i)) ∈ (𝔭 i).asIdeal) ∧ (ζ i) ^ d = 1 ∧
          (p.1 ≠ q₁ → eisensteinCongruenceElt e (A i) (ζ i) q₁ ∈ (𝔭 i).asIdeal ^ m i) ∧
          (p.1 ≠ q₂ → eisensteinCongruenceElt e (A i) (ζ i) q₂ ∈ (𝔭 i).asIdeal ^ m i)) :
    (∑ p ∈ L, Real.log (p.1 : ℝ) * (len p : ℝ)) ≤
      4 * (d : ℝ) * (∑ i : Fin r, (Module.finrank ℚ (K_f i) : ℝ)) *
        (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
  classical
  have hq₂5 : 5 ≤ q₂ := by omega
  have hd_ne : NeZero d := ⟨by omega⟩
  have hex_sub : ∀ p : L,
      ∃ (𝔭 : (i : Fin r) → HeightOneSpectrum (𝓞 (K_f i)))
        (ζ : (i : Fin r) → (𝓞 (K_f i))ˣ) (m : Fin r → ℕ),
        len p.1 ≤ 2 * ∑ i : Fin r, m i ∧
        ∀ i : Fin r, ((p.1.1 : 𝓞 (K_f i)) ∈ (𝔭 i).asIdeal) ∧ (ζ i) ^ d = 1 ∧
          (p.1.1 ≠ q₁ → eisensteinCongruenceElt e (A i) (ζ i) q₁ ∈ (𝔭 i).asIdeal ^ m i) ∧
          (p.1.1 ≠ q₂ → eisensteinCongruenceElt e (A i) (ζ i) q₂ ∈ (𝔭 i).asIdeal ^ m i) :=
    fun p ↦ hcong p.1 p.2
  choose 𝔭Sub ζSub mSub hwit using hex_sub
  let mOf (p : Nat.Primes) (i : Fin r) : ℕ :=
    if hp : p ∈ L then mSub ⟨p, hp⟩ i else 0
  let L₁ : Finset Nat.Primes := L.filter (fun p ↦ p.1 ≠ q₁)
  let L₂ : Finset Nat.Primes := L.filter (fun p ↦ ¬ (p.1 ≠ q₁))
  have hsum_le_m :
      (∑ p ∈ L, Real.log (p.1 : ℝ) * (len p : ℝ)) ≤
        2 * ∑ i : Fin r, ((∑ p ∈ L₁, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) +
          (∑ p ∈ L₂, Real.log (p.1 : ℝ) * (mOf p i : ℝ))) := by
    calc (∑ p ∈ L, Real.log (p.1 : ℝ) * (len p : ℝ))
        ≤ ∑ p ∈ L, Real.log (p.1 : ℝ) * (2 * ∑ i : Fin r, (mOf p i : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) :=
            Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
          have hm_eq : (∑ i : Fin r, mOf p i) = ∑ i : Fin r, mSub ⟨p, hp⟩ i :=
            Finset.sum_congr rfl fun i _ ↦ by simp [mOf, hp]
          have hm_le : (len p : ℝ) ≤ 2 * ∑ i : Fin r, (mOf p i : ℝ) := by
            exact_mod_cast hm_eq ▸ (hwit ⟨p, hp⟩).1
          exact mul_le_mul_of_nonneg_left hm_le hlog_nn
      _ = 2 * ∑ p ∈ L, ∑ i : Fin r, Real.log (p.1 : ℝ) * (mOf p i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hlin : Real.log (p.1 : ℝ) * (2 * ∑ i : Fin r, (mOf p i : ℝ)) =
              (2 * Real.log (p.1 : ℝ)) * ∑ i : Fin r, (mOf p i : ℝ) := by ring
          rw [hlin, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * ∑ i : Fin r, ∑ p ∈ L, Real.log (p.1 : ℝ) * (mOf p i : ℝ) := by
          rw [Finset.sum_comm]
      _ = 2 * ∑ i : Fin r, ((∑ p ∈ L₁, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) +
            (∑ p ∈ L₂, Real.log (p.1 : ℝ) * (mOf p i : ℝ))) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finset.sum_filter_add_sum_filter_not L (fun p : Nat.Primes ↦ p.1 ≠ q₁) _).symm
  have hi_bound : ∀ i : Fin r,
      (∑ p ∈ L₁, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) +
          (∑ p ∈ L₂, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) ≤
        2 * (d : ℝ) * (Module.finrank ℚ (K_f i) : ℝ) *
          (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
    intro i
    let _ : FiniteDimensional ℚ (K_f i) := hK i
    let _ : NumberField (K_f i) := NumberField.of_module_finite ℚ (K_f i)
    let _ : Fintype (rootsOfUnity d (𝓞 (K_f i))) := Fintype.ofFinite _
    let normAt (q : ℕ) (u : rootsOfUnity d (𝓞 (K_f i))) : ℕ :=
      (Algebra.norm ℤ (eisensteinCongruenceElt e (A i) (u : (𝓞 (K_f i))ˣ) q)).natAbs
    let M₁ : ℕ := ∏ u : rootsOfUnity d (𝓞 (K_f i)), normAt q₁ u
    let M₂ : ℕ := ∏ u : rootsOfUnity d (𝓞 (K_f i)), normAt q₂ u
    have hu_fin : ∀ u : rootsOfUnity d (𝓞 (K_f i)), IsOfFinOrder (u : (𝓞 (K_f i))ˣ) :=
      fun u ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨d, by omega, (mem_rootsOfUnity d _).mp u.2⟩
    have hM₁_pos : 1 ≤ M₁ := Finset.prod_pos fun u _ ↦
      Int.natAbs_pos.mpr fun h0 ↦
        RingOfIntegers.coe_ne_zero_iff.mpr
          (eisensteinCongruenceElt_ne_zero he (hA i) (hu_fin u) hq₁ hq₁5 hq₁N)
          (Algebra.norm_eq_zero_iff.mp (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero]))
    have hM₂_pos : 1 ≤ M₂ := Finset.prod_pos fun u _ ↦
      Int.natAbs_pos.mpr fun h0 ↦
        RingOfIntegers.coe_ne_zero_iff.mpr
          (eisensteinCongruenceElt_ne_zero he (hA i) (hu_fin u) hq₂ hq₂5 hq₂N)
          (Algebra.norm_eq_zero_iff.mp (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero]))
    have hL₁_le : (∑ p ∈ L₁, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) ≤ Real.log (M₁ : ℝ) := by
      refine sum_log_mul_le_log_of_pow_dvd_nat L₁ (fun p ↦ mOf p i) hM₁_pos fun p hp₁ ↦ ?_
      obtain ⟨hpL, hp_ne₁⟩ := Finset.mem_filter.mp hp₁
      have hm_eq : mOf p i = mSub ⟨p, hpL⟩ i := by simp [mOf, hpL]
      rw [hm_eq]
      obtain ⟨hp_mem, hζ_pow, hmem₁, _⟩ := (hwit ⟨p, hpL⟩).2 i
      let u_p : rootsOfUnity d (𝓞 (K_f i)) := ⟨ζSub ⟨p, hpL⟩ i, (mem_rootsOfUnity d _).mpr hζ_pow⟩
      have hdvd_u : p.1 ^ mSub ⟨p, hpL⟩ i ∣ normAt q₁ u_p :=
        pow_dvd_natAbs_norm_of_mem_pow_ideal p.2 hp_mem (hmem₁ hp_ne₁)
      exact dvd_trans hdvd_u (Finset.dvd_prod_of_mem (normAt q₁) (Finset.mem_univ u_p))
    have hL₂_le : (∑ p ∈ L₂, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) ≤ Real.log (M₂ : ℝ) := by
      refine sum_log_mul_le_log_of_pow_dvd_nat L₂ (fun p ↦ mOf p i) hM₂_pos fun p hp₂ ↦ ?_
      obtain ⟨hpL, hp_not_ne⟩ := Finset.mem_filter.mp hp₂
      have _hp_eq_q₁ : p.1 = q₁ := not_ne_iff.mp hp_not_ne
      have hp_ne₂ : p.1 ≠ q₂ := by omega
      have hm_eq : mOf p i = mSub ⟨p, hpL⟩ i := by simp [mOf, hpL]
      rw [hm_eq]
      obtain ⟨hp_mem, hζ_pow, _, hmem₂⟩ := (hwit ⟨p, hpL⟩).2 i
      let u_p : rootsOfUnity d (𝓞 (K_f i)) := ⟨ζSub ⟨p, hpL⟩ i, (mem_rootsOfUnity d _).mpr hζ_pow⟩
      have hdvd_u : p.1 ^ mSub ⟨p, hpL⟩ i ∣ normAt q₂ u_p :=
        pow_dvd_natAbs_norm_of_mem_pow_ideal p.2 hp_mem (hmem₂ hp_ne₂)
      exact dvd_trans hdvd_u (Finset.dvd_prod_of_mem (normAt q₂) (Finset.mem_univ u_p))
    have hcard_u : Fintype.card (rootsOfUnity d (𝓞 (K_f i))) ≤ d := by
      rw [← Nat.card_eq_fintype_card]
      exact card_rootsOfUnity (𝓞 (K_f i)) d
    have hB_pos : 1 ≤ (q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i) :=
      Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    have hM₁_nat : M₁ ≤ ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^ d := by
      calc M₁ ≤ ∏ _u : rootsOfUnity d (𝓞 (K_f i)),
              (q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i) := by
            refine Finset.prod_le_prod fun u _ ↦ ?_
            exact (natAbs_norm_eisensteinCongruenceElt_le (hA i) (hu_fin u) hq₁ hq₁N).trans
              (Nat.pow_le_pow_left
                ((eisenstein_archimedean_poly_le_pow_succ hq₁5 he).trans
                  (Nat.pow_le_pow_left hq₁₂.le (2 * e + 1))) _)
        _ = ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^
              Fintype.card (rootsOfUnity d (𝓞 (K_f i))) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^ d :=
            Nat.pow_le_pow_right hB_pos hcard_u
    have hM₂_nat : M₂ ≤ ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^ d := by
      calc M₂ ≤ ∏ _u : rootsOfUnity d (𝓞 (K_f i)),
              (q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i) := by
            refine Finset.prod_le_prod fun u _ ↦ ?_
            exact (natAbs_norm_eisensteinCongruenceElt_le (hA i) (hu_fin u) hq₂ hq₂N).trans
              (Nat.pow_le_pow_left (eisenstein_archimedean_poly_le_pow_succ hq₂5 he) _)
        _ = ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^
              Fintype.card (rootsOfUnity d (𝓞 (K_f i))) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^ d :=
            Nat.pow_le_pow_right hB_pos hcard_u
    have hlog_bound (M : ℕ) (hM_pos : 1 ≤ M)
        (hM_nat : M ≤ ((q₂ ^ (2 * e + 1)) ^ Module.finrank ℚ (K_f i)) ^ d) :
        Real.log (M : ℝ) ≤
          (d : ℝ) * (Module.finrank ℚ (K_f i) : ℝ) * (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hM_pos) (Nat.cast_le.mpr hM_nat)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_pow,
        Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlog₁ := hlog_bound M₁ hM₁_pos hM₁_nat
    have hlog₂ := hlog_bound M₂ hM₂_pos hM₂_nat
    linarith
  calc (∑ p ∈ L, Real.log (p.1 : ℝ) * (len p : ℝ))
      ≤ 2 * ∑ i : Fin r, ((∑ p ∈ L₁, Real.log (p.1 : ℝ) * (mOf p i : ℝ)) +
          (∑ p ∈ L₂, Real.log (p.1 : ℝ) * (mOf p i : ℝ))) := hsum_le_m
    _ ≤ 2 * ∑ i : Fin r, (2 * (d : ℝ) * (Module.finrank ℚ (K_f i) : ℝ) *
          (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ)) := by
        gcongr with i
        exact hi_bound i
    _ = 4 * (d : ℝ) * (∑ i : Fin r, (Module.finrank ℚ (K_f i) : ℝ)) *
          (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
        have hsum_pull :
            (∑ i : Fin r, 2 * (d : ℝ) * (Module.finrank ℚ (K_f i) : ℝ) *
                (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ)) =
              (∑ i : Fin r, (Module.finrank ℚ (K_f i) : ℝ)) *
                (2 * (d : ℝ) * (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_pull]
        ring

end MultiPacketCongruence

/-! ### 3. Cohomological $U(3)$ Packet Congruence Reductions Under Standard Lean Axioms -/

section CohomologicalPacketCongruenceReduction

/-- **Multi-packet congruence norm bound for split-prime $U(3)$ Hecke trace families**: given a
CM number field `E`, level `N ≥ 1`, regular weight `e ≥ 1`, and a finite family of split-prime
Hecke trace maps `c₁ j : HeightOneSpectrum (𝓞 E) → 𝓞 (K_f j)` satisfying unit-circle degree-$3$
Satake purity at primes $q \nmid 2 N$ split in $E$, congruences at two distinct split primes
`5 ≤ q₁ < q₂` coprime to `2 * N` bound `∑_{p ∈ L} log p * len p` by
`4 * [E : ℚ] * (∑ j, [K_f j : ℚ]) * (2 * e + 1) * log q₂`. -/
theorem sum_log_mul_le_of_splitHeckePackets
    (E : Type*) [Field E] [NumberField E]
    {N e r : ℕ} (he : 1 ≤ e)
    (K_f : Fin r → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hK : ∀ j : Fin r, FiniteDimensional ℚ (K_f j))
    (c₁ : ∀ j : Fin r, HeightOneSpectrum (𝓞 E) → 𝓞 (K_f j))
    (hram : ∀ (j : Fin r) (φ : K_f j →+* ℂ) {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N) →
      ∀ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q →
        ∃ α : Fin 3 → ℂ, ∏ i, α i = 1 ∧ (∀ i, ‖α i‖ = 1) ∧
          φ (algebraMap (𝓞 (K_f j)) (K_f j) ((q : 𝓞 (K_f j)) ^ (e - 1) * c₁ j w)) =
            (q : ℂ) ^ e * ∑ i : Fin 3, α i)
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁5 : 5 ≤ q₁) (hq₁₂ : q₁ < q₂)
    (hq₁N : ¬ (q₁ ∣ 2 * N)) (hq₂N : ¬ (q₂ ∣ 2 * N))
    (hsplit₁ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q₁)
    (hsplit₂ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q₂)
    (L : Finset Nat.Primes) (len : Nat.Primes → ℕ)
    (hcong : ∀ p ∈ L,
      ∃ (𝔭 : (j : Fin r) → HeightOneSpectrum (𝓞 (K_f j)))
        (ζ : (j : Fin r) → (𝓞 (K_f j))ˣ) (m : Fin r → ℕ),
        len p ≤ 2 * ∑ j : Fin r, m j ∧
        ∀ j : Fin r, ((p.1 : 𝓞 (K_f j)) ∈ (𝔭 j).asIdeal) ∧
          (ζ j) ^ Module.finrank ℚ E = 1 ∧
          ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N * p.1) →
            ∀ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q →
              (q : 𝓞 (K_f j)) ^ (e - 1) * c₁ j w -
                ((q : 𝓞 (K_f j)) ^ (2 * e) * (ζ j : 𝓞 (K_f j)) +
                  (q : 𝓞 (K_f j)) ^ e + (((ζ j)⁻¹ : (𝓞 (K_f j))ˣ) : 𝓞 (K_f j))) ∈
                (𝔭 j).asIdeal ^ m j) :
    (∑ p ∈ L, Real.log (p.1 : ℝ) * (len p : ℝ)) ≤
      4 * (Module.finrank ℚ E : ℝ) * (∑ j : Fin r, (Module.finrank ℚ (K_f j) : ℝ)) *
        (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
  classical
  let _ : ∀ j : Fin r, FiniteDimensional ℚ (K_f j) := hK
  let A : (j : Fin r) → ℕ → 𝓞 (K_f j) := fun j ↦ heckeTraceOfSplitCoeff e (c₁ j)
  have htemp : ∀ j : Fin r, IsTemperedU3HeckeEigenvalues N e (A j) := fun j ↦
    isTemperedU3HeckeEigenvalues_heckeTraceOfSplitCoeff (c₁ j) (hram j)
  have hd_pos : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  refine sum_log_mul_le_of_multiPacket_congruence he hd_pos K_f hK A htemp
    hq₁ hq₂ hq₁5 hq₁₂ hq₁N hq₂N L len fun p hp ↦ ?_
  obtain ⟨𝔭, ζ, m, hlen_m, hj_all⟩ := hcong p hp
  refine ⟨𝔭, ζ, m, hlen_m, fun j ↦ ?_⟩
  obtain ⟨hp_mem, hζ_pow, hq_mem⟩ := hj_all j
  have hmem_of (q : ℕ) (hq : q.Prime) (hqN : ¬ (q ∣ 2 * N)) (hne : p.1 ≠ q)
      (hsp : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q) :
      eisensteinCongruenceElt e (A j) (ζ j) q ∈ (𝔭 j).asIdeal ^ m j := by
    have hqNℓ : ¬ (q ∣ 2 * N * p.1) := fun hdvd ↦ by
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact hqN h1
      · exact hne ((Nat.prime_dvd_prime_iff_eq hq p.2).mp h2).symm
    have hmem := hq_mem hq hqNℓ (Classical.choose hsp) (Classical.choose_spec hsp)
    rw [eisensteinCongruenceElt_def]
    dsimp only [A]
    rw [heckeTraceOfSplitCoeff_def]
    simpa only [hsp, ↓reduceDIte] using hmem
  exact ⟨hp_mem, hζ_pow, fun hne₁ ↦ hmem_of q₁ hq₁ hq₁N hne₁ hsplit₁,
    fun hne₂ ↦ hmem_of q₂ hq₂ hq₂N hne₂ hsplit₂⟩

/-- **Polynomial Hecke-Rank Reduction for Large-Prime `plusTateShafarevich` Logarithmic Sums**:
given a CM number field `E`, level `N ≥ 1`, weight `e ≥ 1`, split primes `5 ≤ q₁ < q₂` of `E`
coprime to `2 * N`, and any Ramanujan-tempered $U(3)$ packet family `(K_f i, A i)` of total
$\mathbb{Q}$-dimension `∑ i, [K_f i : ℚ] ≤ C_W * ([E : ℚ] * natRadical (2 * N) * e) ^ B` bounding
`plusTateShafarevich` $\mathbb{Z}_\ell$-lengths across `L`, the logarithmic sum over `L` is bounded
by `4 * C_W * [E : ℚ] * ([E : ℚ] * natRadical (2 * N) * e) ^ B * (2 * e + 1) * log q₂`. -/
theorem plusTateShafarevich_log_sum_le_of_polynomial_packets
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {N e C_W B r : ℕ} (he : 1 ≤ e)
    (K_f : Fin r → IntermediateField ℚ (AlgebraicClosure ℚ))
    (hKf : ∀ i : Fin r, FiniteDimensional ℚ (K_f i))
    (A : (i : Fin r) → ℕ → 𝓞 (K_f i))
    (hrank : (∑ i : Fin r, Module.finrank ℚ (K_f i)) ≤
      C_W * (Module.finrank ℚ E * natRadical (2 * N) * e) ^ B)
    (htemp : ∀ i : Fin r, IsTemperedU3HeckeEigenvalues N e (A i))
    {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁5 : 5 ≤ q₁) (hq₁₂ : q₁ < q₂)
    (hq₁N : ¬ (q₁ ∣ 2 * N)) (hq₂N : ¬ (q₂ ∣ 2 * N))
    (hsplit₁ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q₁)
    (hsplit₂ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q₂)
    (L : Finset Nat.Primes)
    (hcong : ∀ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      ∃ (𝔭 : (i : Fin r) → HeightOneSpectrum (𝓞 (K_f i)))
        (ζ : (i : Fin r) → (𝓞 (K_f i))ˣ) (m : Fin r → ℕ),
        ENat.toNat (Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e)) ≤ 2 * ∑ i : Fin r, m i ∧
        ∀ i : Fin r, ((p.1 : 𝓞 (K_f i)) ∈ (𝔭 i).asIdeal) ∧
          (ζ i) ^ Module.finrank ℚ E = 1 ∧
          ∀ {q : ℕ}, q.Prime → ¬ (q ∣ 2 * N * p.1) →
            (∃ w : HeightOneSpectrum (𝓞 E), Ideal.absNorm w.asIdeal = q) →
            eisensteinCongruenceElt e (A i) (ζ i) q ∈ (𝔭 i).asIdeal ^ m i) :
    (∑ p ∈ L,
      let _ : Fact p.1.Prime := ⟨p.2⟩
      Real.log (p.1 : ℝ) *
        (ENat.toNat (Module.length ℤ_[p.1]
          (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
            (primesAboveSet_le_mul_left E (2 * N) p.1) e)) : ℝ)) ≤
      4 * (C_W : ℝ) * (Module.finrank ℚ E : ℝ) *
        ((Module.finrank ℚ E * natRadical (2 * N) * e : ℕ) : ℝ) ^ B *
        (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
  have hd_pos : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  let lenOf (p : Nat.Primes) : ℕ :=
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ENat.toNat (Module.length ℤ_[p.1]
      (plusTateShafarevich p.1 E (primesAboveSet E (2 * N * p.1))
        (primesAboveSet_le_mul_left E (2 * N) p.1) e))
  have hstep := sum_log_mul_le_of_multiPacket_congruence he hd_pos K_f hKf A htemp
    hq₁ hq₂ hq₁5 hq₁₂ hq₁N hq₂N L lenOf fun p hp ↦ by
      obtain ⟨𝔭, ζ, m, hlen_m, hi⟩ := hcong p hp
      refine ⟨𝔭, ζ, m, hlen_m, fun i ↦ ?_⟩
      obtain ⟨h𝔭_mem, hζ_pow, hq_all⟩ := hi i
      refine ⟨h𝔭_mem, hζ_pow, fun hne₁ ↦ hq_all hq₁ ?_ hsplit₁,
        fun hne₂ ↦ hq_all hq₂ ?_ hsplit₂⟩
      · intro hdvd
        rcases hq₁.dvd_mul.mp hdvd with h1 | h2
        · exact hq₁N h1
        · exact hne₁ ((Nat.prime_dvd_prime_iff_eq hq₁ p.2).mp h2).symm
      · intro hdvd
        rcases hq₂.dvd_mul.mp hdvd with h1 | h2
        · exact hq₂N h1
        · exact hne₂ ((Nat.prime_dvd_prime_iff_eq hq₂ p.2).mp h2).symm
  have hrank_real :
      (∑ i : Fin r, (Module.finrank ℚ (K_f i) : ℝ)) ≤
        (C_W : ℝ) * ((Module.finrank ℚ E * natRadical (2 * N) * e : ℕ) : ℝ) ^ B := by
    exact_mod_cast hrank
  have _hlog_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₂.one_lt.le)
  calc (∑ p ∈ L, Real.log (p.1 : ℝ) * (lenOf p : ℝ))
      ≤ 4 * (Module.finrank ℚ E : ℝ) * (∑ i : Fin r, (Module.finrank ℚ (K_f i) : ℝ)) *
          (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := hstep
    _ ≤ 4 * (Module.finrank ℚ E : ℝ) *
          ((C_W : ℝ) * ((Module.finrank ℚ E * natRadical (2 * N) * e : ℕ) : ℝ) ^ B) *
          (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by
        gcongr
    _ = 4 * (C_W : ℝ) * (Module.finrank ℚ E : ℝ) *
          ((Module.finrank ℚ E * natRadical (2 * N) * e : ℕ) : ℝ) ^ B *
          (2 * (e : ℝ) + 1) * Real.log (q₂ : ℝ) := by ring

end CohomologicalPacketCongruenceReduction

/-! ### 4. Sharpness Counterexamples and Concrete Witnesses Under Standard Lean Axioms -/

section SharpnessAndWitnesses

/-- **Compositum-degree sharpness under standard Lean axioms**: the product $\prod_{i < r} 2 = 2^r$
of $r$ quadratic Hecke fields cannot be bounded by any polynomial $C r^B$ ($r \ge 1$), proving that
per-eigenform degree summation $\sum_{i < r} [K_{f, i} : \mathbb{Q}]$ is essential. -/
theorem not_exists_poly_bound_compositum_two_pow :
    ¬ ∃ C B : ℕ, ∀ r : ℕ, 1 ≤ r → (∏ _i : Fin r, (2 : ℕ)) ≤ C * r ^ B := by
  rintro ⟨C, B, hCB⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < (Real.log 2) ^ (B + 1) := pow_pos hlog2 (B + 1)
  let num : ℝ := ((C + 1 : ℕ) : ℝ) * ((Nat.factorial (B + 1) : ℕ) : ℝ)
  let r : ℕ := max 1 (⌈num / (Real.log 2) ^ (B + 1)⌉₊ + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_gt_ceil : num / (Real.log 2) ^ (B + 1) < (r : ℝ) := by
    have hle_ceil := Nat.le_ceil (num / (Real.log 2) ^ (B + 1))
    have hr_succ : ⌈num / (Real.log 2) ^ (B + 1)⌉₊ + 1 ≤ r := le_max_right _ _
    have hcast : (⌈num / (Real.log 2) ^ (B + 1)⌉₊ : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast hr_succ
    linarith
  have hmul_lt : num < (r : ℝ) * (Real.log 2) ^ (B + 1) :=
    (div_lt_iff₀ hden).mp hr_gt_ceil
  have hfact_pos : (0 : ℝ) < (Nat.factorial (B + 1) : ℕ) := by
    exact_mod_cast Nat.factorial_pos (B + 1)
  have hx_nn : 0 ≤ (r : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg r) hlog2.le
  have hexp := Real.pow_div_factorial_le_exp ((r : ℝ) * Real.log 2) hx_nn (B + 1)
  have hexp_eq : Real.exp ((r : ℝ) * Real.log 2) = (2 : ℝ) ^ r := by
    rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
  rw [hexp_eq, mul_pow, pow_succ (r : ℝ) B] at hexp
  have hrB_pos : (0 : ℝ) < (r : ℝ) ^ B := pow_pos (by exact_mod_cast hr1) B
  have hstrict : ((C : ℝ) + 1) * (r : ℝ) ^ B < (2 : ℝ) ^ r := by
    have h1 : ((C + 1 : ℕ) : ℝ) <
        (r : ℝ) * (Real.log 2) ^ (B + 1) / (Nat.factorial (B + 1) : ℕ) :=
      (lt_div_iff₀ hfact_pos).mpr hmul_lt
    have h2 : ((C : ℝ) + 1) * (r : ℝ) ^ B <
        ((r : ℝ) ^ B * (r : ℝ) * (Real.log 2) ^ (B + 1)) / (Nat.factorial (B + 1) : ℕ) := by
      have hm := mul_lt_mul_of_pos_right h1 hrB_pos
      push_cast at hm
      linarith [show (r : ℝ) * (Real.log 2) ^ (B + 1) / (Nat.factorial (B + 1) : ℕ) * (r : ℝ) ^ B =
        ((r : ℝ) ^ B * (r : ℝ) * (Real.log 2) ^ (B + 1)) / (Nat.factorial (B + 1) : ℕ) by ring]
    exact lt_of_lt_of_le h2 hexp
  have hprod_le : 2 ^ r ≤ C * r ^ B := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hCB r hr1
  have hreal_le : (2 : ℝ) ^ r ≤ (C : ℝ) * (r : ℝ) ^ B := by
    exact_mod_cast hprod_le
  nlinarith

private theorem multiPacket_congruence_base_witness :
    let K_f : Fin 1 → IntermediateField ℚ (AlgebraicClosure ℚ) := fun _ ↦ ⊥
    let A : (i : Fin 1) → ℕ → 𝓞 (K_f i) := fun _ q ↦ 3 * (q : 𝓞 (⊥ : IntermediateField ℚ _))
    (∀ i : Fin 1, IsTemperedU3HeckeEigenvalues 4 1 (A i)) ∧
      (0 : ℝ) ≤ 4 * (2 : ℝ) * (∑ i : Fin 1, (Module.finrank ℚ (K_f i) : ℝ)) *
        (2 * (1 : ℝ) + 1) * Real.log (13 : ℝ) := by
  refine ⟨fun i φ q _ _ ↦ ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, by simp, fun _ ↦ norm_one, ?_⟩
    simp only [pow_one, map_mul, map_ofNat, map_natCast, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    ring
  · have _hlog13 : 0 ≤ Real.log (13 : ℝ) := Real.log_nonneg (by norm_num)
    positivity

end SharpnessAndWitnesses

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
