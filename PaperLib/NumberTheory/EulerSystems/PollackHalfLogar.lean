/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Pollack's Signed Half-Logarithms and Supersingular Iwasawa Splitting

For a weight-$2$ modular form with trivial Nebentypus at an odd prime $p$ satisfying $a_p = 0$, the
Hecke polynomial $X^2 + p = 0$ has opposite roots $\alpha$ and $\beta = -\alpha$ of $p$-adic
valuation $1/2$. Robert Pollack and Shinichi Kobayashi factored out even-level and odd-level
cyclotomic half-logarithms $\log_p^\pm(X)$ to split $(L_{p,\alpha}, L_{p,\beta})$ uniquely into
bounded signed Iwasawa series $(L_p^+, L_p^-)$.

## Main declarations

- **Signed cyclotomic products**: `evenLayerCount`, `oddLayerCount`, `cyclotomicStepPoly`,
  `tildePlusPoly`, `tildeMinusPoly`, `pollackPlusPoly`, `pollackMinusPoly`, `pollackPlusSeries`,
  `pollackMinusSeries`.
- **Supersingular Hecke symmetry**: `SupersingularHeckePair`, `IsSupersingularHeckePair`,
  `heckeAlpha`, `heckeBeta`, `heckeCharPoly`, `mttTrivialMultiplier`, `mttGammaLayerEval`.
- **Pollack's Theorem 5.1**: `HasCyclotomicParityVanishing`, `PollackSignedDecomposition`,
  `reconstructAlphaPoly`, `reconstructBetaPoly`, `IsPollackSplittingOf`,
  `extractPollackDecomposition`, `pollackSeriesEquiv`.
- **Ground realizations and sharpness**: `cyclotomicPrimitiveRoot`, `heckePairThree`,
  `heckePairFive`, `heckePairSeven`, `pollackDecompThree`, `pollackDecompFive`,
  `pollackDecompSeven`, and four `sharpness_*` obstruction theorems.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace PaperLib.NumberTheory.EulerSystems.PollackHalfLogar

/-! ### 1. Shifted Prime-Power Cyclotomic Polynomials and Signed Products -/

section CyclotomicSignedProducts

private theorem filter_Icc_succ_of_holds {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : P (n + 1)) :
    (Finset.Icc 1 (n + 1)).filter P = insert (n + 1) ((Finset.Icc 1 n).filter P) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  refine ⟨fun ⟨⟨h1, hle⟩, hm⟩ ↦ ?_, fun hm ↦ ?_⟩
  · exact (eq_or_lt_of_le hle).imp id fun hlt ↦ ⟨⟨h1, Nat.lt_succ_iff.mp hlt⟩, hm⟩
  · rcases hm with rfl | ⟨⟨h1, hle⟩, hm⟩
    · exact ⟨⟨Nat.succ_pos n, le_rfl⟩, h⟩
    · exact ⟨⟨h1, Nat.le_succ_of_le hle⟩, hm⟩

private theorem filter_Icc_succ_of_not_holds {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : ¬ P (n + 1)) :
    (Finset.Icc 1 (n + 1)).filter P = (Finset.Icc 1 n).filter P := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨h1, hle⟩, hm⟩ ↦ ⟨⟨h1, ?_⟩, hm⟩,
    fun ⟨⟨h1, hle⟩, hm⟩ ↦ ⟨⟨h1, Nat.le_succ_of_le hle⟩, hm⟩⟩
  exact (eq_or_lt_of_le hle).elim (fun heq ↦ absurd (heq ▸ hm) h) Nat.lt_succ_iff.mp

private theorem not_mem_filter_Icc_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    n + 1 ∉ (Finset.Icc 1 n).filter P := by simp

/-- Number $c^+(N) = \lfloor N / 2 \rfloor$ of even cyclotomic indices in $\{1, \dots, N\}$. -/
def evenLayerCount (N : ℕ) : ℕ := N / 2

/-- Number $c^-(N) = \lfloor (N + 1) / 2 \rfloor$ of odd cyclotomic indices in
$\{1, \dots, N\}$. -/
def oddLayerCount (N : ℕ) : ℕ := (N + 1) / 2

/-- The even and odd cyclotomic layer counts partition $\{1, \dots, N\}$ and satisfy the $h = 1/2$
half-logarithmic gauge bounds $2 c^+(N) \le N \le 2 c^+(N) + 1$ and $N \le 2 c^-(N) \le N + 1$. -/
theorem evenAndOddLayerCount_partition_and_gauge (N : ℕ) :
    evenLayerCount N + oddLayerCount N = N ∧
      2 * evenLayerCount N ≤ N ∧ N ≤ 2 * evenLayerCount N + 1 ∧
      N ≤ 2 * oddLayerCount N := by
  simp only [evenLayerCount, oddLayerCount]
  omega

/-- Cardinalities of the even and odd subsets of $\{1, \dots, N\}$ equal `evenLayerCount N` and
`oddLayerCount N`. -/
theorem card_filter_even_and_odd_Icc (N : ℕ) :
    ((Finset.Icc 1 N).filter Even).card = evenLayerCount N ∧
      ((Finset.Icc 1 N).filter Odd).card = oddLayerCount N := by
  induction N with
  | zero => simp [evenLayerCount, oddLayerCount]
  | succ n ih =>
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [filter_Icc_succ_of_holds he,
        Finset.card_insert_of_notMem (not_mem_filter_Icc_succ Even n),
        filter_Icc_succ_of_not_holds (Nat.not_odd_iff_even.mpr he), ih.1, ih.2]
      obtain ⟨k, hk⟩ := he
      simp only [evenLayerCount, oddLayerCount]
      omega
    · rw [filter_Icc_succ_of_not_holds (Nat.not_even_iff_odd.mpr ho),
        filter_Icc_succ_of_holds ho,
        Finset.card_insert_of_notMem (not_mem_filter_Icc_succ Odd n), ih.1, ih.2]
      obtain ⟨k, hk⟩ := ho
      simp only [evenLayerCount, oddLayerCount]
      omega

/-- Shifted prime-power cyclotomic polynomial $\Phi_{p^n}(1 + X) \in R[X]$ over a commutative
ring $R$. -/
noncomputable def cyclotomicStepPoly (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (Polynomial.cyclotomic (p ^ n) R).comp (Polynomial.X + 1)

/-- At level $0$, $\Phi_{p^0}(1 + X) = X$. -/
@[scoped simp]
theorem cyclotomicStepPoly_zero (p : ℕ) (R : Type*) [CommRing R] :
    cyclotomicStepPoly p R 0 = Polynomial.X := by
  simp [cyclotomicStepPoly]

private theorem map_cyclotomicStepPoly_any (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    (cyclotomicStepPoly p R n).map f = cyclotomicStepPoly p S n := by
  simp [cyclotomicStepPoly, Polynomial.map_comp]

private theorem monic_cyclotomicStepPoly_any (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    (cyclotomicStepPoly p R n).Monic := by
  have hX1 : (Polynomial.X + 1 : ℤ[X]) = Polynomial.X + Polynomial.C 1 := by simp
  have hmonZ : (cyclotomicStepPoly p ℤ n).Monic := by
    rw [cyclotomicStepPoly, hX1]
    exact (Polynomial.cyclotomic.monic (p ^ n) ℤ).comp (Polynomial.monic_X_add_C 1)
      (by rw [Polynomial.natDegree_X_add_C]
          decide)
  rw [← map_cyclotomicStepPoly_any p (Int.castRingHom R) n]
  exact hmonZ.map (Int.castRingHom R)

/-- Ring-homomorphism naturality, monicity, and degree $\varphi(p^n)$ of $\Phi_{p^n}(1 + X)$. -/
theorem monic_map_and_degree_cyclotomicStepPoly (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial R] (f : R →+* S) (n : ℕ) :
    (cyclotomicStepPoly p R n).Monic ∧
      (cyclotomicStepPoly p R n).map f = cyclotomicStepPoly p S n ∧
      (cyclotomicStepPoly p R n).degree = ((Nat.totient (p ^ n) : ℕ) : WithBot ℕ) := by
  refine ⟨monic_cyclotomicStepPoly_any p R n, map_cyclotomicStepPoly_any p f n, ?_⟩
  have hmonZ := monic_cyclotomicStepPoly_any p ℤ n
  have hX1 : (Polynomial.X + 1 : ℤ[X]) = Polynomial.X + Polynomial.C 1 := by simp
  rw [← map_cyclotomicStepPoly_any p (Int.castRingHom R) n, hmonZ.degree_map (Int.castRingHom R),
    Polynomial.degree_eq_natDegree hmonZ.ne_zero, cyclotomicStepPoly, hX1,
    Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_X_add_C,
    mul_one]

/-- Guarded geometric-sum expansion $\Phi_{p^n}(1 + X) = \sum_{j=0}^{p-1} (1 + X)^{j p^{n-1}}$ for
$n \ge 1$. -/
theorem cyclotomicStepPoly_eq_geom_sum (p : ℕ) [hp : Fact p.Prime] (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    cyclotomicStepPoly p R n =
      ∑ j ∈ Finset.range p, (1 + Polynomial.X : R[X]) ^ (j * p ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + k = k + 1 by omega, Nat.add_sub_cancel, cyclotomicStepPoly,
    Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out]
  simp [← pow_mul, add_comm, mul_comm]

/-- Evaluating $\Phi_{p^{n+1}}(1 + X)$ at $X = 0$ yields $p$. -/
@[scoped simp]
theorem eval_zero_cyclotomicStepPoly_succ (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    (n : ℕ) :
    Polynomial.eval 0 (cyclotomicStepPoly p R (n + 1)) = (p : R) := by
  simp [cyclotomicStepPoly, Polynomial.eval_comp, Polynomial.eval_one_cyclotomic_prime_pow]

/-- Constant-term evaluation $\Phi_{p^n}(1) = p$, constant-term divisibility by $p$, and
telescoping identity $((1 + X)^{p^{n-1}} - 1)\Phi_{p^n}(1 + X) = (1 + X)^{p^n} - 1$ for
$n \ge 1$. -/
theorem cyclotomicStepPoly_eval_zero_and_telescope (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.eval 0 (cyclotomicStepPoly p R n) = (p : R) ∧
      (p : R) ∣ (cyclotomicStepPoly p R n).coeff 0 ∧
      ((1 + Polynomial.X : R[X]) ^ (p ^ (n - 1)) - 1) * cyclotomicStepPoly p R n =
        (1 + Polynomial.X : R[X]) ^ (p ^ n) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + k = k + 1 by omega, Nat.add_sub_cancel, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_cyclotomicStepPoly_succ]
  refine ⟨rfl, dvd_rfl, ?_⟩
  have h := congr_arg (·.comp (Polynomial.X + 1 : R[X]))
    (Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one R p k)
  simpa [cyclotomicStepPoly, Polynomial.mul_comp, add_comm, mul_comm] using h

/-- Cyclotomic root evaluation of $\Phi_{p^n}(1 + X)$: vanishes at $\zeta - 1$ when $\zeta$ is a
primitive $p^n$-th root of unity in a domain $R$, and evaluates to $p$ whenever $\zeta^{p^m} = 1$
with $m < n$. -/
theorem eval_sub_one_cyclotomicStepPoly_roots (p : ℕ) [hp : Fact p.Prime]
    {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ} {ζ : R} :
    (IsPrimitiveRoot ζ (p ^ n) → Polynomial.eval (ζ - 1) (cyclotomicStepPoly p R n) = 0) ∧
      (m < n → ζ ^ (p ^ m) = 1 →
        Polynomial.eval (ζ - 1) (cyclotomicStepPoly p R n) = (p : R)) := by
  refine ⟨fun hζ ↦ ?_, fun hmn hpow0 ↦ ?_⟩
  · simpa [cyclotomicStepPoly, Polynomial.eval_comp] using
      hζ.isRoot_cyclotomic (pow_pos hp.out.pos n)
  · have hn1 : 1 ≤ n := by omega
    rw [cyclotomicStepPoly_eq_geom_sum p R hn1, ← Polynomial.coe_evalRingHom, map_sum]
    have hpow : ζ ^ (p ^ (n - 1)) = 1 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m ≤ n - 1 by omega)
      rw [hd, pow_add, pow_mul, hpow0, one_pow]
    have hterm : ∀ j ∈ Finset.range p,
        (Polynomial.evalRingHom (ζ - 1)) ((1 + Polynomial.X : R[X]) ^ (j * p ^ (n - 1))) = 1 := by
      intro j _
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, add_sub_cancel, mul_comm, pow_mul, hpow, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]

/-- Integral normalized even-level Pollack product
$\widetilde{G}_N^+(X) = \prod_{1 \le m \le N,\, 2 \mid m} \Phi_{p^m}(1 + X) \in R[X]$. -/
noncomputable def tildePlusPoly (p : ℕ) (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  ∏ m ∈ (Finset.Icc 1 N).filter Even, cyclotomicStepPoly p R m

/-- Integral normalized odd-level Pollack product
$\widetilde{G}_N^-(X) = \prod_{1 \le m \le N,\, 2 \nmid m} \Phi_{p^m}(1 + X) \in R[X]$. -/
noncomputable def tildeMinusPoly (p : ℕ) (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  ∏ m ∈ (Finset.Icc 1 N).filter Odd, cyclotomicStepPoly p R m

/-- Boundary value $\widetilde{G}_0^+(X) = 1$. -/
@[scoped simp]
theorem tildePlusPoly_zero (p : ℕ) (R : Type*) [CommRing R] : tildePlusPoly p R 0 = 1 := by
  simp [tildePlusPoly]

/-- Boundary value $\widetilde{G}_0^-(X) = 1$. -/
@[scoped simp]
theorem tildeMinusPoly_zero (p : ℕ) (R : Type*) [CommRing R] : tildeMinusPoly p R 0 = 1 := by
  simp [tildeMinusPoly]

private theorem tildePoly_succ_even (p : ℕ) (R : Type*) [CommRing R] {n : ℕ} (he : Even (n + 1)) :
    tildePlusPoly p R (n + 1) = tildePlusPoly p R n * cyclotomicStepPoly p R (n + 1) ∧
      tildeMinusPoly p R (n + 1) = tildeMinusPoly p R n :=
  ⟨by rw [tildePlusPoly, tildePlusPoly, filter_Icc_succ_of_holds he,
      Finset.prod_insert (not_mem_filter_Icc_succ Even n), mul_comm],
    by rw [tildeMinusPoly, tildeMinusPoly,
      filter_Icc_succ_of_not_holds (Nat.not_odd_iff_even.mpr he)]⟩

private theorem tildePoly_succ_odd (p : ℕ) (R : Type*) [CommRing R] {n : ℕ} (ho : Odd (n + 1)) :
    tildePlusPoly p R (n + 1) = tildePlusPoly p R n ∧
      tildeMinusPoly p R (n + 1) = tildeMinusPoly p R n * cyclotomicStepPoly p R (n + 1) :=
  ⟨by rw [tildePlusPoly, tildePlusPoly,
      filter_Icc_succ_of_not_holds (Nat.not_even_iff_odd.mpr ho)],
    by rw [tildeMinusPoly, tildeMinusPoly, filter_Icc_succ_of_holds ho,
      Finset.prod_insert (not_mem_filter_Icc_succ Odd n), mul_comm]⟩

/-- Monicity and ring-homomorphism naturality of $\widetilde{G}_N^+(X)$ and $\widetilde{G}_N^-(X)$
over any commutative ring $R$. -/
theorem monic_and_map_tildePoly (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (N : ℕ) :
    (tildePlusPoly p R N).Monic ∧ (tildeMinusPoly p R N).Monic ∧
      (tildePlusPoly p R N).map f = tildePlusPoly p S N ∧
      (tildeMinusPoly p R N).map f = tildeMinusPoly p S N :=
  ⟨Polynomial.monic_prod_of_monic _ _ fun m _ ↦ monic_cyclotomicStepPoly_any p R m,
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ monic_cyclotomicStepPoly_any p R m,
    by simp [tildePlusPoly, Polynomial.map_prod, map_cyclotomicStepPoly_any],
    by simp [tildeMinusPoly, Polynomial.map_prod, map_cyclotomicStepPoly_any]⟩

/-- Constant-term evaluations $\widetilde{G}_N^+(0) = p^{c^+(N)}$ and
$\widetilde{G}_N^-(0) = p^{c^-(N)}$ over any commutative ring $R$. -/
theorem eval_zero_tildePlusAndMinusPoly (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    (N : ℕ) :
    Polynomial.eval 0 (tildePlusPoly p R N) = (p : R) ^ evenLayerCount N ∧
      Polynomial.eval 0 (tildeMinusPoly p R N) = (p : R) ^ oddLayerCount N := by
  refine ⟨?_, ?_⟩
  · rw [tildePlusPoly, Polynomial.eval_prod]
    have ht : ∀ m ∈ (Finset.Icc 1 N).filter Even,
        Polynomial.eval 0 (cyclotomicStepPoly p R m) = (p : R) := fun m hm ↦
      (cyclotomicStepPoly_eval_zero_and_telescope p R
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1).1
    rw [Finset.prod_congr rfl ht, Finset.prod_const, (card_filter_even_and_odd_Icc N).1]
  · rw [tildeMinusPoly, Polynomial.eval_prod]
    have ht : ∀ m ∈ (Finset.Icc 1 N).filter Odd,
        Polynomial.eval 0 (cyclotomicStepPoly p R m) = (p : R) := fun m hm ↦
      (cyclotomicStepPoly_eval_zero_and_telescope p R
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1).1
    rw [Finset.prod_congr rfl ht, Finset.prod_const, (card_filter_even_and_odd_Icc N).2]

/-- Parity-interleaving factorization
$\widetilde{G}_N^+(X) \cdot \widetilde{G}_N^-(X) \cdot X = (1 + X)^{p^N} - 1$ over any commutative
ring $R$. -/
theorem tildePlusPoly_mul_tildeMinusPoly_mul_X (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    (N : ℕ) :
    tildePlusPoly p R N * tildeMinusPoly p R N * Polynomial.X =
      (1 + Polynomial.X : R[X]) ^ (p ^ N) - 1 := by
  induction N with
  | zero =>
    rw [tildePlusPoly_zero, tildeMinusPoly_zero, pow_zero, pow_one]
    ring
  | succ n ih =>
    have htel := (cyclotomicStepPoly_eval_zero_and_telescope p R (Nat.succ_pos n)).2.2
    rw [Nat.succ_sub_one] at htel
    rcases Nat.even_or_odd (n + 1) with he | ho
    · obtain ⟨hp1, hm1⟩ := tildePoly_succ_even p R he
      rw [hp1, hm1, show tildePlusPoly p R n * cyclotomicStepPoly p R (n + 1) *
        tildeMinusPoly p R n * Polynomial.X =
        (tildePlusPoly p R n * tildeMinusPoly p R n * Polynomial.X) *
          cyclotomicStepPoly p R (n + 1) by ring, ih, htel]
    · obtain ⟨hp1, hm1⟩ := tildePoly_succ_odd p R ho
      rw [hp1, hm1, show tildePlusPoly p R n *
        (tildeMinusPoly p R n * cyclotomicStepPoly p R (n + 1)) * Polynomial.X =
        (tildePlusPoly p R n * tildeMinusPoly p R n * Polynomial.X) *
          cyclotomicStepPoly p R (n + 1) by ring, ih, htel]

private theorem bezout_of_mul_eq_one_add_X_pow_sub_one {R : Type*} [CommRing R] {A B : R[X]}
    {M : ℕ} (hM : 1 ≤ M) (hAB : A * B = (1 + Polynomial.X) ^ M - 1) :
    A * ((1 + Polynomial.X) * Polynomial.derivative B - Polynomial.C (M : R) * B) +
      B * ((1 + Polynomial.X) * Polynomial.derivative A) = Polynomial.C (M : R) := by
  have hderiv := congr_arg ((1 + Polynomial.X : R[X]) * Polynomial.derivative ·) hAB
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    sub_zero, Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    zero_add, mul_one] at hderiv
  have hexp : (1 + Polynomial.X : R[X]) * (Polynomial.C (M : R) * (1 + Polynomial.X) ^ (M - 1)) =
      Polynomial.C (M : R) * (A * B + 1) := by
    rw [← eq_add_of_sub_eq hAB.symm]
    calc (1 + Polynomial.X : R[X]) * (Polynomial.C (M : R) * (1 + Polynomial.X) ^ (M - 1))
        = Polynomial.C (M : R) * ((1 + Polynomial.X) ^ 1 * (1 + Polynomial.X) ^ (M - 1)) := by
            ring
      _ = Polynomial.C (M : R) * (1 + Polynomial.X) ^ M := by
            rw [← pow_add, show 1 + (M - 1) = M by omega]
  rw [hexp] at hderiv
  linear_combination hderiv

/-- Whenever $p$ is invertible in $R$, the even and odd integral products $\widetilde{G}_N^+(X)$
and $\widetilde{G}_N^-(X)$ are coprime in $R[X]$. -/
theorem isCoprime_tildePlusPoly_tildeMinusPoly (p : ℕ) [hp : Fact p.Prime]
    {R : Type*} [CommRing R] (hu : IsUnit (p : R)) (N : ℕ) :
    IsCoprime (tildePlusPoly p R N) (tildeMinusPoly p R N) := by
  have hfact : tildePlusPoly p R N * (tildeMinusPoly p R N * Polynomial.X) =
      (1 + Polynomial.X : R[X]) ^ (p ^ N) - 1 := by
    rw [← mul_assoc, tildePlusPoly_mul_tildeMinusPoly_mul_X]
  have hbez := bezout_of_mul_eq_one_add_X_pow_sub_one (Nat.one_le_pow N p hp.out.pos) hfact
  have hpN : IsUnit (((p ^ N : ℕ) : R)) := by
    rw [Nat.cast_pow]
    exact hu.pow N
  obtain ⟨v, hv⟩ := hpN
  let u1 : R[X] :=
    (1 + Polynomial.X) * Polynomial.derivative (tildeMinusPoly p R N * Polynomial.X) -
      Polynomial.C ((p ^ N : ℕ) : R) * (tildeMinusPoly p R N * Polynomial.X)
  let u2 : R[X] := (1 + Polynomial.X) * Polynomial.derivative (tildePlusPoly p R N)
  refine ⟨u1 * Polynomial.C (↑v⁻¹ : R), Polynomial.X * u2 * Polynomial.C (↑v⁻¹ : R), ?_⟩
  rw [show u1 * Polynomial.C (↑v⁻¹ : R) * tildePlusPoly p R N +
        Polynomial.X * u2 * Polynomial.C (↑v⁻¹ : R) * tildeMinusPoly p R N =
      (tildePlusPoly p R N * u1 + tildeMinusPoly p R N * Polynomial.X * u2) *
        Polynomial.C (↑v⁻¹ : R) by ring,
    hbez, ← Polynomial.C_mul, ← hv, v.mul_inv, Polynomial.C_1]

/-- Pollack's truncated rational plus half-logarithm
$G_N^+(X) = \prod_{1 \le m \le N,\, 2 \mid m} p^{-1} \Phi_{p^m}(1 + X) \in K[X]$. -/
noncomputable def pollackPlusPoly (p : ℕ) (K : Type*) [Field K] (N : ℕ) : K[X] :=
  ∏ m ∈ (Finset.Icc 1 N).filter Even, Polynomial.C (p : K)⁻¹ * cyclotomicStepPoly p K m

/-- Pollack's truncated rational minus half-logarithm
$G_N^-(X) = \prod_{1 \le m \le N,\, 2 \nmid m} p^{-1} \Phi_{p^m}(1 + X) \in K[X]$. -/
noncomputable def pollackMinusPoly (p : ℕ) (K : Type*) [Field K] (N : ℕ) : K[X] :=
  ∏ m ∈ (Finset.Icc 1 N).filter Odd, Polynomial.C (p : K)⁻¹ * cyclotomicStepPoly p K m

/-- Formal power-series image of $G_N^+(X)$ in $K⟦X⟧$. -/
noncomputable def pollackPlusSeries (p : ℕ) (K : Type*) [Field K] (N : ℕ) : K⟦X⟧ :=
  ((pollackPlusPoly p K N : K[X]) : K⟦X⟧)

/-- Formal power-series image of $G_N^-(X)$ in $K⟦X⟧$. -/
noncomputable def pollackMinusSeries (p : ℕ) (K : Type*) [Field K] (N : ℕ) : K⟦X⟧ :=
  ((pollackMinusPoly p K N : K[X]) : K⟦X⟧)

/-- Scaling relation $G_N^\pm(X) = p^{-c^\pm(N)} \widetilde{G}_N^\pm(X)$ in $K[X]$. -/
theorem pollackPlusAndMinusPoly_eq_scale_tilde (p : ℕ) (K : Type*) [Field K] (N : ℕ) :
    pollackPlusPoly p K N = Polynomial.C (((p : K) ^ evenLayerCount N)⁻¹) * tildePlusPoly p K N ∧
      pollackMinusPoly p K N =
        Polynomial.C (((p : K) ^ oddLayerCount N)⁻¹) * tildeMinusPoly p K N :=
  ⟨by rw [pollackPlusPoly, tildePlusPoly, Finset.prod_mul_distrib, Finset.prod_const,
      (card_filter_even_and_odd_Icc N).1, ← map_pow, inv_pow],
    by rw [pollackMinusPoly, tildeMinusPoly, Finset.prod_mul_distrib, Finset.prod_const,
      (card_filter_even_and_odd_Icc N).2, ← map_pow, inv_pow]⟩

/-- Over a characteristic-zero field $K$, $G_N^+(0) = 1$. -/
@[scoped simp]
theorem eval_zero_pollackPlusPoly (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharZero K]
    (N : ℕ) : Polynomial.eval 0 (pollackPlusPoly p K N) = 1 := by
  rw [(pollackPlusAndMinusPoly_eq_scale_tilde p K N).1, Polynomial.eval_mul, Polynomial.eval_C,
    (eval_zero_tildePlusAndMinusPoly p K N).1,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))]

/-- Over a characteristic-zero field $K$, $G_N^-(0) = 1$. -/
@[scoped simp]
theorem eval_zero_pollackMinusPoly (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharZero K]
    (N : ℕ) : Polynomial.eval 0 (pollackMinusPoly p K N) = 1 := by
  rw [(pollackPlusAndMinusPoly_eq_scale_tilde p K N).2, Polynomial.eval_mul, Polynomial.eval_C,
    (eval_zero_tildePlusAndMinusPoly p K N).2,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))]

/-- Over a characteristic-zero field $K$, the formal series $G_N^+(X)$ has constant term $1$. -/
@[scoped simp]
theorem constantCoeff_pollackPlusSeries (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K]
    (N : ℕ) : PowerSeries.constantCoeff (pollackPlusSeries p K N) = 1 := by
  rw [pollackPlusSeries, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_pollackPlusPoly]

/-- Over a characteristic-zero field $K$, the formal series $G_N^-(X)$ has constant term $1$. -/
@[scoped simp]
theorem constantCoeff_pollackMinusSeries (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K]
    (N : ℕ) : PowerSeries.constantCoeff (pollackMinusSeries p K N) = 1 := by
  rw [pollackMinusSeries, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_pollackMinusPoly]

/-- Over a characteristic-zero field $K$, $G_N^\pm(X)$ are units in $K⟦X⟧$ and coprime in
$K[X]$. -/
theorem isUnit_pollackSeries_and_isCoprime_poly (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [CharZero K] (N : ℕ) :
    IsUnit (pollackPlusSeries p K N) ∧ IsUnit (pollackMinusSeries p K N) ∧
      IsCoprime (pollackPlusPoly p K N) (pollackMinusPoly p K N) := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨a, b, hab⟩ := isCoprime_tildePlusPoly_tildeMinusPoly p (IsUnit.mk0 (p : K) hp0) N
  obtain ⟨eqP, eqM⟩ := pollackPlusAndMinusPoly_eq_scale_tilde p K N
  refine ⟨PowerSeries.isUnit_iff_constantCoeff.mpr
      ((constantCoeff_pollackPlusSeries p K N).symm ▸ isUnit_one),
    PowerSeries.isUnit_iff_constantCoeff.mpr
      ((constantCoeff_pollackMinusSeries p K N).symm ▸ isUnit_one),
    Polynomial.C ((p : K) ^ evenLayerCount N) * a,
    Polynomial.C ((p : K) ^ oddLayerCount N) * b, ?_⟩
  have hP : Polynomial.C ((p : K) ^ evenLayerCount N) * pollackPlusPoly p K N =
      tildePlusPoly p K N := by
    rw [eqP, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero _ hp0),
      Polynomial.C_1, one_mul]
  have hM : Polynomial.C ((p : K) ^ oddLayerCount N) * pollackMinusPoly p K N =
      tildeMinusPoly p K N := by
    rw [eqM, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero _ hp0),
      Polynomial.C_1, one_mul]
  rw [show Polynomial.C ((p : K) ^ evenLayerCount N) * a * pollackPlusPoly p K N +
        Polynomial.C ((p : K) ^ oddLayerCount N) * b * pollackMinusPoly p K N =
      a * (Polynomial.C ((p : K) ^ evenLayerCount N) * pollackPlusPoly p K N) +
        b * (Polynomial.C ((p : K) ^ oddLayerCount N) * pollackMinusPoly p K N) by ring,
    hP, hM, hab]

/-- Disjoint cyclotomic zero sets at even and odd levels $1 \le m \le N$: at a primitive $p^m$-th
root $\zeta$, $G_N^+(\zeta - 1) = 0 \ne G_N^-(\zeta - 1)$ for $m$ even, while
$G_N^-(\zeta - 1) = 0 \ne G_N^+(\zeta - 1)$ for $m$ odd. -/
theorem eval_sub_one_pollackPoly_disjoint_parity (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [CharZero K] {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    (Even m → Polynomial.eval (ζ - 1) (pollackPlusPoly p K N) = 0 ∧
        Polynomial.eval (ζ - 1) (pollackMinusPoly p K N) ≠ 0) ∧
      (Odd m → Polynomial.eval (ζ - 1) (pollackMinusPoly p K N) = 0 ∧
        Polynomial.eval (ζ - 1) (pollackPlusPoly p K N) ≠ 0) := by
  obtain ⟨_, _, a, b, hab⟩ := isUnit_pollackSeries_and_isCoprime_poly p K N
  have hroot := (eval_sub_one_cyclotomicStepPoly_roots (m := 0) p).1 hζ
  refine ⟨fun hme ↦ ?_, fun hmo ↦ ?_⟩
  · have hzP : Polynomial.eval (ζ - 1) (pollackPlusPoly p K N) = 0 := by
      rw [(pollackPlusAndMinusPoly_eq_scale_tilde p K N).1, Polynomial.eval_mul, tildePlusPoly,
        Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hme⟩) hroot,
        mul_zero]
    refine ⟨hzP, fun hzM ↦ ?_⟩
    have hev := congr_arg (Polynomial.eval (ζ - 1)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hzP, hzM,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev
  · have hzM : Polynomial.eval (ζ - 1) (pollackMinusPoly p K N) = 0 := by
      rw [(pollackPlusAndMinusPoly_eq_scale_tilde p K N).2, Polynomial.eval_mul, tildeMinusPoly,
        Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hmo⟩) hroot,
        mul_zero]
    refine ⟨hzM, fun hzP ↦ ?_⟩
    have hev := congr_arg (Polynomial.eval (ζ - 1)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hzP, hzM,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev

/-- Rational $p$-adic half-logarithmic valuation law: the leading coefficients of $G_N^+(X)$ and
$G_N^-(X)$ over $\mathbb{Q}$ have $p$-adic valuations $-c^+(N)$ and $-c^-(N)$, and clearing
$p^{c^\pm(N)}$ lands in $\mathbb{Z}[X]$. -/
theorem padicValRat_leadingCoeff_pollackPlusAndMinusPoly (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    padicValRat p (pollackPlusPoly p ℚ N).leadingCoeff = -(evenLayerCount N : ℤ) ∧
      padicValRat p (pollackMinusPoly p ℚ N).leadingCoeff = -(oddLayerCount N : ℤ) ∧
      ∀ k : ℕ,
        (p : ℚ) ^ evenLayerCount N * (pollackPlusPoly p ℚ N).coeff k =
          ((tildePlusPoly p ℤ N).coeff k : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨eqP, eqM⟩ := pollackPlusAndMinusPoly_eq_scale_tilde p ℚ N
  obtain ⟨hmP, hmM, _, _⟩ := monic_and_map_tildePoly p (RingHom.id ℚ) N
  have hmapP := (monic_and_map_tildePoly p (Int.castRingHom ℚ) N).2.2.1
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [eqP, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmP.leadingCoeff, mul_one,
      padicValRat.inv, padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
  · rw [eqM, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmM.leadingCoeff, mul_one,
      padicValRat.inv, padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
  · rw [eqP, Polynomial.coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0),
      one_mul, ← hmapP, Polynomial.coeff_map, Int.coe_castRingHom]

end CyclotomicSignedProducts

/-! ### 2. Supersingular $a_p = 0$ Hecke Roots and Opposite-Sign Symmetry -/

section SupersingularHeckeSymmetry

/-- Concrete Hecke root pair $(p, \alpha, \beta)$ over $K$ with $\alpha, \beta \in K^\times$. -/
structure SupersingularHeckePair (K : Type*) [Field K] where
  /-- Rational prime $p$ at which the Euler factor is taken. -/
  prime : ℕ
  /-- First invertible Hecke root $\alpha \in K^\times$. -/
  alphaUnit : Kˣ
  /-- Second invertible Hecke root $\beta \in K^\times$. -/
  betaUnit : Kˣ

/-- Underlying field element $\alpha \in K$ of a `SupersingularHeckePair`. -/
def heckeAlpha {K : Type*} [Field K] (H : SupersingularHeckePair K) : K := (H.alphaUnit : K)

/-- Underlying field element $\beta \in K$ of a `SupersingularHeckePair`. -/
def heckeBeta {K : Type*} [Field K] (H : SupersingularHeckePair K) : K := (H.betaUnit : K)

/-- Weight-$2$, $a_p = 0$, trivial-Nebentypus Hecke polynomial $X^2 + p \in K[X]$. -/
noncomputable def heckeCharPoly {K : Type*} [Field K] (H : SupersingularHeckePair K) : K[X] :=
  Polynomial.X ^ 2 + Polynomial.C (H.prime : K)

/-- Supersingular condition at odd prime $p$: $\beta = -\alpha$ and $\alpha^2 + p = 0$. -/
def IsSupersingularHeckePair {K : Type*} [Field K] (H : SupersingularHeckePair K) : Prop :=
  Nat.Prime H.prime ∧ Odd H.prime ∧
    (H.betaUnit : K) = -(H.alphaUnit : K) ∧ (H.alphaUnit : K) ^ 2 + (H.prime : K) = 0

/-- Vieta laws $\alpha + \beta = 0$, $\alpha \beta = p$, and $(X - \alpha)(X - \beta) = X^2 + p$. -/
theorem supersingular_vieta_and_charPoly {K : Type*} [Field K] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) :
    heckeAlpha H + heckeBeta H = 0 ∧
      heckeAlpha H * heckeBeta H = (H.prime : K) ∧
      (Polynomial.X - Polynomial.C (heckeAlpha H)) *
          (Polynomial.X - Polynomial.C (heckeBeta H)) = heckeCharPoly H ∧
      Polynomial.eval (heckeAlpha H) (heckeCharPoly H) = 0 := by
  rcases hH with ⟨_, _, hbeta, hsq⟩
  have ha2 : (H.alphaUnit : K) ^ 2 = -(H.prime : K) := eq_neg_of_add_eq_zero_left hsq
  simp only [heckeAlpha, heckeBeta]
  refine ⟨by rw [hbeta, add_neg_cancel], by rw [hbeta, mul_neg, ← sq, ha2, neg_neg], ?_, ?_⟩
  · rw [heckeCharPoly, hbeta]
    have hpoly : (Polynomial.X - Polynomial.C (H.alphaUnit : K)) *
        (Polynomial.X - Polynomial.C (-(H.alphaUnit : K))) =
        Polynomial.X ^ 2 - Polynomial.C ((H.alphaUnit : K) ^ 2) := by
      simp only [map_neg, map_pow, sub_neg_eq_add]
      ring
    rw [hpoly, ha2, map_neg, sub_neg_eq_add]
  · simp [heckeCharPoly, hsq]

/-- Companion root evaluation $\mathrm{eval}_\beta(X^2 + p) = 0$ and square identity
$\beta^2 = -p$. -/
theorem eval_heckeBeta_heckeCharPoly {K : Type*} [Field K] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) :
    heckeBeta H ^ 2 = -(H.prime : K) ∧
      Polynomial.eval (heckeBeta H) (heckeCharPoly H) = 0 := by
  rcases hH with ⟨_, _, hbeta, hsq⟩
  have hb2 : heckeBeta H ^ 2 = -(H.prime : K) := by
    rw [heckeBeta, hbeta, neg_sq]
    exact eq_neg_of_add_eq_zero_left hsq
  exact ⟨hb2, by simp [heckeCharPoly, hb2]⟩

/-- Half-slope valuation law: for any additive valuation $v : K^\times \to \mathbb{Q}$ satisfying
$v(u w) = v(u) + v(w)$, $v(-1) = 0$, and $v(p) = 1$, a supersingular Hecke pair satisfies
$v(\alpha) = 1/2$, $v(\beta) = 1/2$, and $v(\alpha^{-n}) = -n/2$. -/
theorem supersingular_half_valuation_slope {K : Type*} [Field K] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) (pUnit : Kˣ) (hpUnit : (pUnit : K) = (H.prime : K))
    (v : Kˣ → ℚ) (hmul : ∀ x y : Kˣ, v (x * y) = v x + v y) (hneg : v (-1) = 0)
    (hpv : v pUnit = 1) (n : ℕ) :
    v H.alphaUnit = 1 / 2 ∧ v H.betaUnit = 1 / 2 ∧
      v (H.alphaUnit⁻¹ ^ n) = -(n : ℚ) / 2 := by
  rcases hH with ⟨_, _, hbeta, hsq⟩
  have hu_sq : H.alphaUnit * H.alphaUnit = -1 * pUnit := Units.ext (by
    push_cast
    rw [hpUnit, ← sq, eq_neg_of_add_eq_zero_left hsq, neg_one_mul])
  have h2a : v H.alphaUnit + v H.alphaUnit = 1 := by
    have hv_sq := congr_arg v hu_sq
    rw [hmul, hmul, hneg, hpv, zero_add] at hv_sq
    exact hv_sq
  have va : v H.alphaUnit = 1 / 2 := by linarith
  have hu_beta : H.betaUnit = -1 * H.alphaUnit := Units.ext (by
    push_cast
    rw [hbeta, neg_one_mul])
  have v1 : v 1 = 0 := by
    have h11 := hmul 1 1
    rw [one_mul] at h11
    linarith
  have vinv : v H.alphaUnit⁻¹ = -(1 / 2) := by
    have hinv := hmul H.alphaUnit H.alphaUnit⁻¹
    rw [mul_inv_cancel, v1, va] at hinv
    linarith
  refine ⟨va, by rw [hu_beta, hmul, hneg, va, zero_add], ?_⟩
  induction n with
  | zero => simp [v1]
  | succ m ih =>
    rw [pow_succ, hmul, ih, vinv]
    push_cast
    ring

/-- Even-exponent inverse-power symmetry: when $n$ is even, $\alpha^{-n} + \beta^{-n} =
2 \alpha^{-n}$ and $\alpha^{-n} - \beta^{-n} = 0$. -/
theorem supersingular_inv_pow_of_even {K : Type*} [Field K] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) {n : ℕ} (hn : Even n) :
    (heckeAlpha H)⁻¹ ^ n + (heckeBeta H)⁻¹ ^ n = 2 * (heckeAlpha H)⁻¹ ^ n ∧
      (heckeAlpha H)⁻¹ ^ n - (heckeBeta H)⁻¹ ^ n = 0 := by
  rcases hH with ⟨_, _, hbeta, _⟩
  obtain ⟨k, rfl⟩ := hn
  have hpow : (heckeBeta H)⁻¹ ^ (k + k) = (heckeAlpha H)⁻¹ ^ (k + k) := by
    rw [heckeBeta, heckeAlpha, hbeta, inv_neg, ← two_mul, pow_mul, neg_sq, ← pow_mul]
  rw [hpow]
  exact ⟨by ring, sub_self _⟩

/-- Odd-exponent inverse-power alternation: when $n$ is odd, $\alpha^{-n} + \beta^{-n} = 0$ and
$\alpha^{-n} - \beta^{-n} = 2 \alpha^{-n}$. -/
theorem supersingular_inv_pow_of_odd {K : Type*} [Field K] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) {n : ℕ} (hn : Odd n) :
    (heckeAlpha H)⁻¹ ^ n + (heckeBeta H)⁻¹ ^ n = 0 ∧
      (heckeAlpha H)⁻¹ ^ n - (heckeBeta H)⁻¹ ^ n = 2 * (heckeAlpha H)⁻¹ ^ n := by
  rcases hH with ⟨_, _, hbeta, _⟩
  obtain ⟨k, rfl⟩ := hn
  have hpow : (heckeBeta H)⁻¹ ^ (2 * k + 1) = -((heckeAlpha H)⁻¹ ^ (2 * k + 1)) := by
    rw [heckeBeta, heckeAlpha, hbeta, inv_neg, pow_add, pow_mul, neg_sq, pow_one,
      mul_neg, ← pow_mul, ← pow_succ]
  rw [hpow]
  exact ⟨add_neg_cancel _, by ring⟩

/-- Mazur-Tate-Teitelbaum Euler multiplier $(1 - u^{-1})^2$ at the trivial character ($X = 0$). -/
def mttTrivialMultiplier {K : Type*} [Field K] (u : Kˣ) : K := (1 - ((u : K))⁻¹) ^ 2

/-- Symmetric and antisymmetric combinations of the conductor-$0$ MTT multipliers:
$(1 - \alpha^{-1})^2 + (1 - \beta^{-1})^2 = 2 (1 - p^{-1})$ and
$(1 - \alpha^{-1})^2 - (1 - \beta^{-1})^2 = 2 \alpha \cdot (2 p^{-1})$. -/
theorem mttTrivialMultiplier_sum_and_diff {K : Type*} [Field K] [CharZero K]
    {H : SupersingularHeckePair K} (hH : IsSupersingularHeckePair H) :
    mttTrivialMultiplier H.alphaUnit + mttTrivialMultiplier H.betaUnit =
        2 * (1 - (H.prime : K)⁻¹) ∧
      mttTrivialMultiplier H.alphaUnit - mttTrivialMultiplier H.betaUnit =
        2 * heckeAlpha H * (2 * (H.prime : K)⁻¹) := by
  rcases hH with ⟨hp, _, hbeta, hsq⟩
  have hp0 : (H.prime : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ha0 : (H.alphaUnit : K) ≠ 0 := H.alphaUnit.ne_zero
  have ha2 : (H.alphaUnit : K) ^ 2 = -(H.prime : K) := eq_neg_of_add_eq_zero_left hsq
  have hainv2 : ((H.alphaUnit : K))⁻¹ ^ 2 = -(H.prime : K)⁻¹ := by rw [inv_pow, ha2, inv_neg]
  rw [mttTrivialMultiplier, mttTrivialMultiplier, hbeta, inv_neg, sub_neg_eq_add, heckeAlpha]
  refine ⟨?_, ?_⟩
  · calc (1 - ((H.alphaUnit : K))⁻¹) ^ 2 + (1 + ((H.alphaUnit : K))⁻¹) ^ 2
        = 2 * (1 + ((H.alphaUnit : K))⁻¹ ^ 2) := by ring
      _ = 2 * (1 - (H.prime : K)⁻¹) := by rw [hainv2, sub_eq_add_neg]
  · have hainv : ((H.alphaUnit : K))⁻¹ = -(H.alphaUnit : K) * (H.prime : K)⁻¹ := by
      field_simp [ha0, hp0]
      linear_combination hsq
    calc (1 - ((H.alphaUnit : K))⁻¹) ^ 2 - (1 + ((H.alphaUnit : K))⁻¹) ^ 2
        = -4 * ((H.alphaUnit : K))⁻¹ := by ring
      _ = 2 * (H.alphaUnit : K) * (2 * (H.prime : K)⁻¹) := by
            rw [hainv]
            ring

/-- Amice-Velu / Mazur-Tate-Teitelbaum interpolation value $\alpha^{-(r+1)} c_r$ at a character of
$\Gamma = 1 + p\mathbb{Z}_p$ of exact order $p^r$ ($r \ge 1$, Dirichlet conductor $p^{r+1}$). -/
def mttGammaLayerEval {K : Type*} [Field K] (u : Kˣ) (r : ℕ) (gaussAlgVal : K) : K :=
  ((u : K))⁻¹ ^ (r + 1) * gaussAlgVal

/-- Supersingular MTT parity vanishing law across $\Gamma$-layers: at odd $\Gamma$-level $r$ (even
conductor exponent $r + 1$), $L_\alpha$ and $L_\beta$ agree; at even $\Gamma$-level $r$ (odd
conductor exponent $r + 1$), $L_\alpha + L_\beta = 0$. -/
theorem mttGammaLayerEval_parity_vanishing {K : Type*} [Field K]
    {H : SupersingularHeckePair K} (hH : IsSupersingularHeckePair H) (r : ℕ) (c : K) :
    (Odd r → mttGammaLayerEval H.alphaUnit r c = mttGammaLayerEval H.betaUnit r c) ∧
      (Even r → mttGammaLayerEval H.alphaUnit r c + mttGammaLayerEval H.betaUnit r c = 0) := by
  refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
  · have hsub := (supersingular_inv_pow_of_even hH (Odd.add_one ho)).2
    rw [heckeAlpha, heckeBeta, sub_eq_zero] at hsub
    rw [mttGammaLayerEval, mttGammaLayerEval, hsub]
  · have hadd := (supersingular_inv_pow_of_odd hH (Even.add_one he)).1
    rw [heckeAlpha, heckeBeta] at hadd
    rw [mttGammaLayerEval, mttGammaLayerEval, ← add_mul, hadd, zero_mul]

end SupersingularHeckeSymmetry

/-! ### 3. Truncated Polynomial and Formal Power-Series Signed Decomposition -/

section PollackTheoremFiveOne

/-- Monic descent of shifted cyclotomic divisibility: over any commutative ring $R$ injecting into
a characteristic-zero field $E$ containing a primitive $p^N$-th root of unity, if $f \in R[X]$
vanishes at $\xi - 1$ for all primitive $p^m$-th roots $\xi \in E$ ($m \le N$), then
$\Phi_{p^m}(1 + X) \mid f$ in $R[X]$. -/
theorem cyclotomicStepPoly_dvd_of_aeval_sub_one_eq_zero (p : ℕ) [hp : Fact p.Prime]
    {R E : Type*} [CommRing R] [Field E] [Algebra R E]
    (hinj : Function.Injective (algebraMap R E)) {m N : ℕ} (hmN : m ≤ N)
    {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ N)) {f : R[X]}
    (hvan : ∀ ξ : E, IsPrimitiveRoot ξ (p ^ m) → Polynomial.aeval (ξ - 1) f = 0) :
    cyclotomicStepPoly p R m ∣ f := by
  have hζm : IsPrimitiveRoot (ζ ^ (p ^ (N - m))) (p ^ m) := by
    refine hζ.pow (pow_pos hp.out.pos N) ?_
    rw [← pow_add, show N - m + m = N by omega]
  let g : E[X] := (f.map (algebraMap R E)).comp (Polynomial.X - 1)
  have hdvd_lin : ∀ ξ ∈ primitiveRoots (p ^ m) E, (Polynomial.X - Polynomial.C ξ) ∣ g := by
    intro ξ hξ
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hvan ξ ((mem_primitiveRoots (pow_pos hp.out.pos m)).mp hξ)
  have hpair : (↑(primitiveRoots (p ^ m) E) : Set E).Pairwise
      (Function.onFun IsCoprime fun ξ : E ↦ Polynomial.X - Polynomial.C ξ) :=
    fun _ _ _ _ hxy ↦ (Polynomial.pairwise_coprime_X_sub_C Function.injective_id) hxy
  have hdvd_g : Polynomial.cyclotomic (p ^ m) E ∣ g := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζm]
    exact Finset.prod_dvd_of_coprime hpair hdvd_lin
  obtain ⟨q, hq⟩ := hdvd_g
  have hdvd_E : cyclotomicStepPoly p E m ∣ f.map (algebraMap R E) :=
    ⟨q.comp (Polynomial.X + 1), by
      have hc := congr_arg (·.comp (Polynomial.X + 1 : E[X])) hq
      simpa [g, cyclotomicStepPoly, Polynomial.comp_assoc, Polynomial.sub_comp,
        Polynomial.mul_comp] using hc⟩
  have hmon := monic_cyclotomicStepPoly_any p R m
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
  apply Polynomial.map_injective (algebraMap R E) hinj
  rw [Polynomial.map_zero, Polynomial.map_modByMonic (algebraMap R E) hmon,
    map_cyclotomicStepPoly_any]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cyclotomicStepPoly_any p E m)).mpr hdvd_E

private theorem pairwise_coprime_cyclotomicStepPoly (p : ℕ) [hp : Fact p.Prime]
    (E : Type*) [Field E] [CharZero E] (S : Finset ℕ) :
    (↑S : Set ℕ).Pairwise (Function.onFun IsCoprime fun m : ℕ ↦ cyclotomicStepPoly p E m) := by
  intro a _ b _ hab
  obtain ⟨u, v, huv⟩ :=
    Polynomial.cyclotomic.isCoprime_rat ((Nat.pow_right_injective hp.out.two_le).ne hab)
  have hm := congr_arg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ E)).comp (Polynomial.X + 1)) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_cyclotomic, Polynomial.map_one,
    Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] at hm
  exact ⟨(u.map (algebraMap ℚ E)).comp (Polynomial.X + 1),
    (v.map (algebraMap ℚ E)).comp (Polynomial.X + 1), by simpa [cyclotomicStepPoly] using hm⟩

private theorem prod_filter_dvd_of_roots (p : ℕ) [hp : Fact p.Prime] {P : ℕ → Prop}
    [DecidablePred P] {R E : Type*} [CommRing R] [Field E] [CharZero E] [Algebra R E]
    (hinj : Function.Injective (algebraMap R E)) {N : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ N)) {f : R[X]}
    (hvan : ∀ m : ℕ, 1 ≤ m → m ≤ N → P m →
      ∀ ξ : E, IsPrimitiveRoot ξ (p ^ m) → Polynomial.aeval (ξ - 1) f = 0) :
    (∏ m ∈ (Finset.Icc 1 N).filter P, cyclotomicStepPoly p R m) ∣ f := by
  let S := (Finset.Icc 1 N).filter P
  have hmonR : (∏ m ∈ S, cyclotomicStepPoly p R m).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ monic_cyclotomicStepPoly_any p R m
  have hmonE : (∏ m ∈ S, cyclotomicStepPoly p E m).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ monic_cyclotomicStepPoly_any p E m
  have hdvd_E : (∏ m ∈ S, cyclotomicStepPoly p E m) ∣ f.map (algebraMap R E) := by
    refine Finset.prod_dvd_of_coprime (pairwise_coprime_cyclotomicStepPoly p E S) fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hmI, hPm⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmN⟩
    exact cyclotomicStepPoly_dvd_of_aeval_sub_one_eq_zero p (RingHom.injective (algebraMap E E))
      hmN hζ fun ξ hξ ↦ by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        simpa [Polynomial.aeval_def] using hvan m hm1 hmN hPm ξ hξ
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonR]
  apply Polynomial.map_injective (algebraMap R E) hinj
  have hmap : (∏ m ∈ S, cyclotomicStepPoly p R m).map (algebraMap R E) =
      ∏ m ∈ S, cyclotomicStepPoly p E m := by
    simp [Polynomial.map_prod, map_cyclotomicStepPoly_any]
  rw [Polynomial.map_zero, Polynomial.map_modByMonic (algebraMap R E) hmonR, hmap]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hmonE).mpr hdvd_E

/-- Integral divisibility by $\widetilde{G}_N^+(X)$ and $\widetilde{G}_N^-(X)$ over any commutative
ring $R$ injecting into a characteristic-zero cyclotomic extension $E/R$. -/
theorem tildePlusAndMinusPoly_dvd_of_parity_roots (p : ℕ) [Fact p.Prime]
    {R E : Type*} [CommRing R] [Field E] [CharZero E] [Algebra R E]
    (hinj : Function.Injective (algebraMap R E)) {N : ℕ}
    {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ N)) {f g : R[X]}
    (hEven : ∀ m : ℕ, 1 ≤ m → m ≤ N → Even m →
      ∀ ξ : E, IsPrimitiveRoot ξ (p ^ m) → Polynomial.aeval (ξ - 1) f = 0)
    (hOdd : ∀ m : ℕ, 1 ≤ m → m ≤ N → Odd m →
      ∀ ξ : E, IsPrimitiveRoot ξ (p ^ m) → Polynomial.aeval (ξ - 1) g = 0) :
    tildePlusPoly p R N ∣ f ∧ tildeMinusPoly p R N ∣ g :=
  ⟨prod_filter_dvd_of_roots p hinj hζ hEven, prod_filter_dvd_of_roots p hinj hζ hOdd⟩

/-- Supersingular cyclotomic parity vanishing predicate up to truncation level $N$ in an extension
field $E/K$: $L_\alpha + L_\beta$ vanishes at $\xi - 1$ for even-order roots $\xi$ ($2 \mid m$),
and $L_\alpha - L_\beta$ vanishes at $\xi - 1$ for odd-order roots $\xi$ ($2 \nmid m$). -/
def HasCyclotomicParityVanishing {K : Type*} [Field K] (H : SupersingularHeckePair K)
    (N : ℕ) (E : Type*) [Field E] [Algebra K E] (Lα Lβ : K[X]) : Prop :=
  (∀ m : ℕ, 1 ≤ m → m ≤ N → Even m →
      ∀ ξ : E, IsPrimitiveRoot ξ (H.prime ^ m) →
        Polynomial.aeval (ξ - 1) Lα + Polynomial.aeval (ξ - 1) Lβ = 0) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ N → Odd m →
      ∀ ξ : E, IsPrimitiveRoot ξ (H.prime ^ m) →
        Polynomial.aeval (ξ - 1) Lα = Polynomial.aeval (ξ - 1) Lβ)

/-- Concrete level-$N$ Pollack signed decomposition over a field $K$. -/
structure PollackSignedDecomposition (K : Type*) [Field K] where
  /-- Underlying supersingular Hecke root pair $(p, \alpha, \beta)$. -/
  hecke : SupersingularHeckePair K
  /-- Cyclotomic truncation level $N$. -/
  level : ℕ
  /-- Signed plus polynomial component $L_N^+(X) \in K[X]$. -/
  plusPart : K[X]
  /-- Signed minus polynomial component $L_N^-(X) \in K[X]$. -/
  minusPart : K[X]

/-- Reconstructed $\alpha$-branch $L_N^+(X) G_N^+(X) + \alpha L_N^-(X) G_N^-(X) \in K[X]$. -/
noncomputable def reconstructAlphaPoly {K : Type*} [Field K]
    (D : PollackSignedDecomposition K) : K[X] :=
  D.plusPart * pollackPlusPoly D.hecke.prime K D.level +
    Polynomial.C (heckeAlpha D.hecke) * (D.minusPart * pollackMinusPoly D.hecke.prime K D.level)

/-- Reconstructed $\beta$-branch $L_N^+(X) G_N^+(X) - \alpha L_N^-(X) G_N^-(X) \in K[X]$. -/
noncomputable def reconstructBetaPoly {K : Type*} [Field K]
    (D : PollackSignedDecomposition K) : K[X] :=
  D.plusPart * pollackPlusPoly D.hecke.prime K D.level -
    Polynomial.C (heckeAlpha D.hecke) * (D.minusPart * pollackMinusPoly D.hecke.prime K D.level)

/-- Predicate stating that `D` is a supersingular Pollack splitting of $(L_\alpha, L_\beta)$. -/
def IsPollackSplittingOf {K : Type*} [Field K] (D : PollackSignedDecomposition K)
    (Lα Lβ : K[X]) : Prop :=
  IsSupersingularHeckePair D.hecke ∧ reconstructAlphaPoly D = Lα ∧ reconstructBetaPoly D = Lβ

/-- Pollack's explicit inversion formulas $L_N^+ G_N^+ = \frac{1}{2}(L_\alpha + L_\beta)$ and
$L_N^- G_N^- = (2\alpha)^{-1}(L_\alpha - L_\beta)$. -/
theorem pollack_inversion_formulas {K : Type*} [Field K] [CharZero K]
    {D : PollackSignedDecomposition K} {Lα Lβ : K[X]} (hD : IsPollackSplittingOf D Lα Lβ) :
    D.plusPart * pollackPlusPoly D.hecke.prime K D.level =
        Polynomial.C (2 : K)⁻¹ * (Lα + Lβ) ∧
      D.minusPart * pollackMinusPoly D.hecke.prime K D.level =
        Polynomial.C (2 * heckeAlpha D.hecke)⁻¹ * (Lα - Lβ) := by
  rcases hD with ⟨_, rfl, rfl⟩
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have ha : heckeAlpha D.hecke ≠ 0 := D.hecke.alphaUnit.ne_zero
  refine ⟨?_, ?_⟩
  · rw [show reconstructAlphaPoly D + reconstructBetaPoly D =
        Polynomial.C (2 : K) * (D.plusPart * pollackPlusPoly D.hecke.prime K D.level) by
        simp only [reconstructAlphaPoly, reconstructBetaPoly, map_ofNat]
        ring, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ h2, Polynomial.C_1, one_mul]
  · rw [show reconstructAlphaPoly D - reconstructBetaPoly D =
        Polynomial.C (2 * heckeAlpha D.hecke) *
          (D.minusPart * pollackMinusPoly D.hecke.prime K D.level) by
        simp only [reconstructAlphaPoly, reconstructBetaPoly, Polynomial.C_mul, map_ofNat]
        ring, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ (mul_ne_zero h2 ha), Polynomial.C_1, one_mul]

/-- Extraction of $(L_N^+, L_N^-)$ via monic division by $\widetilde{G}_N^\pm(X)$. -/
noncomputable def extractPollackDecomposition {K : Type*} [Field K]
    (H : SupersingularHeckePair K) (N : ℕ) (Lα Lβ : K[X]) : PollackSignedDecomposition K :=
  { hecke := H, level := N
    plusPart := Polynomial.C ((H.prime : K) ^ evenLayerCount N * (2 : K)⁻¹) *
      ((Lα + Lβ) /ₘ tildePlusPoly H.prime K N)
    minusPart := Polynomial.C ((H.prime : K) ^ oddLayerCount N * (2 * heckeAlpha H)⁻¹) *
      ((Lα - Lβ) /ₘ tildeMinusPoly H.prime K N) }

/-- Necessity of cyclotomic parity vanishing: every Pollack splitting `D` of $(L_\alpha, L_\beta)$
satisfies `HasCyclotomicParityVanishing` in any characteristic-zero extension $E/K$. -/
theorem hasCyclotomicParityVanishing_of_splitting {K E : Type*} [Field K]
    [Field E] [CharZero E] [Algebra K E] {D : PollackSignedDecomposition K} {Lα Lβ : K[X]}
    (hD : IsPollackSplittingOf D Lα Lβ) :
    HasCyclotomicParityVanishing D.hecke D.level E Lα Lβ := by
  rcases hD with ⟨hH, rfl, rfl⟩
  have hpFact : Fact D.hecke.prime.Prime := ⟨hH.1⟩
  obtain ⟨_, _, hmapTP, hmapTM⟩ := monic_and_map_tildePoly D.hecke.prime (algebraMap K E) D.level
  refine ⟨fun m hm1 hmN hme ξ hξ ↦ ?_, fun m hm1 hmN hmo ξ hξ ↦ ?_⟩
  · have hev := congr_arg (Polynomial.aeval (ξ - 1))
      (show reconstructAlphaPoly D + reconstructBetaPoly D =
        2 * (D.plusPart * pollackPlusPoly D.hecke.prime K D.level) by
        simp only [reconstructAlphaPoly, reconstructBetaPoly]
        ring)
    have hzP : Polynomial.aeval (ξ - 1) (pollackPlusPoly D.hecke.prime K D.level) = 0 := by
      have hz := ((eval_sub_one_pollackPoly_disjoint_parity D.hecke.prime hm1 hmN hξ).1 hme).1
      rw [(pollackPlusAndMinusPoly_eq_scale_tilde D.hecke.prime E D.level).1] at hz
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        (pollackPlusAndMinusPoly_eq_scale_tilde D.hecke.prime K D.level).1,
        Polynomial.map_mul, Polynomial.map_C, hmapTP]
      simpa using hz
    rw [map_add, map_mul, map_mul, hzP, mul_zero, mul_zero] at hev
    exact hev
  · apply sub_eq_zero.mp
    have hev := congr_arg (Polynomial.aeval (ξ - 1))
      (show reconstructAlphaPoly D - reconstructBetaPoly D =
        2 * Polynomial.C (heckeAlpha D.hecke) *
          (D.minusPart * pollackMinusPoly D.hecke.prime K D.level) by
        simp only [reconstructAlphaPoly, reconstructBetaPoly]
        ring)
    have hzM : Polynomial.aeval (ξ - 1) (pollackMinusPoly D.hecke.prime K D.level) = 0 := by
      have hz := ((eval_sub_one_pollackPoly_disjoint_parity D.hecke.prime hm1 hmN hξ).2 hmo).1
      rw [(pollackPlusAndMinusPoly_eq_scale_tilde D.hecke.prime E D.level).2] at hz
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        (pollackPlusAndMinusPoly_eq_scale_tilde D.hecke.prime K D.level).2,
        Polynomial.map_mul, Polynomial.map_C, hmapTM]
      simpa using hz
    rw [map_sub, map_mul, map_mul, map_mul, hzM, mul_zero, mul_zero] at hev
    exact hev

/-- Truncated polynomial splitting and exact divisibility at level $N$: if $(L_\alpha, L_\beta)$
in $K[X]$ satisfies `HasCyclotomicParityVanishing H N E Lα Lβ` where $E/K$ contains a primitive
$p^N$-th root of unity, then $\widetilde{G}_N^+ \mid (L_\alpha + L_\beta)$,
$\widetilde{G}_N^- \mid (L_\alpha - L_\beta)$, and `extractPollackDecomposition H N Lα Lβ` is a
level-$N$ polynomial Pollack splitting of $(L_\alpha, L_\beta)$. -/
theorem pollack_splitting_of_cyclotomicParityVanishing {K E : Type*} [Field K] [CharZero K]
    [Field E] [CharZero E] [Algebra K E] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) {N : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (H.prime ^ N))
    {Lα Lβ : K[X]} (hvan : HasCyclotomicParityVanishing H N E Lα Lβ) :
    tildePlusPoly H.prime K N ∣ (Lα + Lβ) ∧
      tildeMinusPoly H.prime K N ∣ (Lα - Lβ) ∧
      IsPollackSplittingOf (extractPollackDecomposition H N Lα Lβ) Lα Lβ := by
  have hpFact : Fact H.prime.Prime := ⟨hH.1⟩
  have hp0 : (H.prime : K) ≠ 0 := Nat.cast_ne_zero.mpr hH.1.ne_zero
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have ha0 : heckeAlpha H ≠ 0 := H.alphaUnit.ne_zero
  obtain ⟨hdvdP, hdvdM⟩ :=
    tildePlusAndMinusPoly_dvd_of_parity_roots H.prime (RingHom.injective (algebraMap K E)) hζ
      (fun m hm1 hmN hme ξ hξ ↦ (map_add _ _ _).trans (hvan.1 m hm1 hmN hme ξ hξ))
      (fun m hm1 hmN hmo ξ hξ ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr (hvan.2 m hm1 hmN hmo ξ hξ)))
  obtain ⟨hmP, hmM, _, _⟩ := monic_and_map_tildePoly H.prime (RingHom.id K) N
  have hdiv : ∀ {g q : K[X]}, g.Monic → g ∣ q → (q /ₘ g) * g = q := fun {g q} hg hd ↦ by
    have hdm := Polynomial.modByMonic_add_div q g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hd, zero_add, mul_comm] at hdm
    exact hdm
  obtain ⟨eqP, eqM⟩ := pollackPlusAndMinusPoly_eq_scale_tilde H.prime K N
  have hcP : Polynomial.C ((H.prime : K) ^ evenLayerCount N * (2 : K)⁻¹) *
      Polynomial.C (((H.prime : K) ^ evenLayerCount N)⁻¹) = Polynomial.C (2 : K)⁻¹ := by
    rw [← Polynomial.C_mul]
    congr 1
    field_simp [hp0, h2]
  have hcM : Polynomial.C (heckeAlpha H) *
      Polynomial.C ((H.prime : K) ^ oddLayerCount N * (2 * heckeAlpha H)⁻¹) *
      Polynomial.C (((H.prime : K) ^ oddLayerCount N)⁻¹) = Polynomial.C (2 : K)⁻¹ := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    field_simp [hp0, h2, ha0]
  have hprodP : (extractPollackDecomposition H N Lα Lβ).plusPart * pollackPlusPoly H.prime K N =
      Polynomial.C (2 : K)⁻¹ * (Lα + Lβ) := by
    dsimp [extractPollackDecomposition]
    rw [eqP, show Polynomial.C ((H.prime : K) ^ evenLayerCount N * (2 : K)⁻¹) *
        ((Lα + Lβ) /ₘ tildePlusPoly H.prime K N) *
        (Polynomial.C (((H.prime : K) ^ evenLayerCount N)⁻¹) * tildePlusPoly H.prime K N) =
      (Polynomial.C ((H.prime : K) ^ evenLayerCount N * (2 : K)⁻¹) *
        Polynomial.C (((H.prime : K) ^ evenLayerCount N)⁻¹)) *
        (((Lα + Lβ) /ₘ tildePlusPoly H.prime K N) * tildePlusPoly H.prime K N) by ring,
      hcP, hdiv hmP hdvdP]
  have hprodM : Polynomial.C (heckeAlpha H) *
        ((extractPollackDecomposition H N Lα Lβ).minusPart * pollackMinusPoly H.prime K N) =
      Polynomial.C (2 : K)⁻¹ * (Lα - Lβ) := by
    dsimp [extractPollackDecomposition]
    rw [eqM, show Polynomial.C (heckeAlpha H) *
        (Polynomial.C ((H.prime : K) ^ oddLayerCount N * (2 * heckeAlpha H)⁻¹) *
          ((Lα - Lβ) /ₘ tildeMinusPoly H.prime K N) *
          (Polynomial.C (((H.prime : K) ^ oddLayerCount N)⁻¹) * tildeMinusPoly H.prime K N)) =
      (Polynomial.C (heckeAlpha H) *
        Polynomial.C ((H.prime : K) ^ oddLayerCount N * (2 * heckeAlpha H)⁻¹) *
        Polynomial.C (((H.prime : K) ^ oddLayerCount N)⁻¹)) *
        (((Lα - Lβ) /ₘ tildeMinusPoly H.prime K N) * tildeMinusPoly H.prime K N) by ring,
      hcM, hdiv hmM hdvdM]
  have hC2 : Polynomial.C (2 : K)⁻¹ * Polynomial.C (2 : K) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ h2, Polynomial.C_1]
  refine ⟨hdvdP, hdvdM, hH, ?_, ?_⟩
  · change (extractPollackDecomposition H N Lα Lβ).plusPart * pollackPlusPoly H.prime K N +
        Polynomial.C (heckeAlpha H) *
          ((extractPollackDecomposition H N Lα Lβ).minusPart * pollackMinusPoly H.prime K N) = Lα
    rw [hprodP, hprodM, show Polynomial.C (2 : K)⁻¹ * (Lα + Lβ) +
        Polynomial.C (2 : K)⁻¹ * (Lα - Lβ) =
      (Polynomial.C (2 : K)⁻¹ * Polynomial.C (2 : K)) * Lα by
      simp only [map_ofNat]
      ring, hC2, one_mul]
  · change (extractPollackDecomposition H N Lα Lβ).plusPart * pollackPlusPoly H.prime K N -
        Polynomial.C (heckeAlpha H) *
          ((extractPollackDecomposition H N Lα Lβ).minusPart * pollackMinusPoly H.prime K N) = Lβ
    rw [hprodP, hprodM, show Polynomial.C (2 : K)⁻¹ * (Lα + Lβ) -
        Polynomial.C (2 : K)⁻¹ * (Lα - Lβ) =
      (Polynomial.C (2 : K)⁻¹ * Polynomial.C (2 : K)) * Lβ by
      simp only [map_ofNat]
      ring, hC2, one_mul]

/-- Uniqueness of Pollack's splitting over integral domains: in any integral domain $R$ where
$2 \ne 0$, $\alpha \ne 0$, and $g^+, g^- \ne 0$, the signed components $(q^+, q^-)$ are unique. -/
theorem pollack_domain_uniqueness {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {α gPlus gMinus q1p q1m q2p q2m : R} (hα : α ≠ 0) (hgP : gPlus ≠ 0) (hgM : gMinus ≠ 0)
    (hA : q1p * gPlus + α * (q1m * gMinus) = q2p * gPlus + α * (q2m * gMinus))
    (hB : q1p * gPlus - α * (q1m * gMinus) = q2p * gPlus - α * (q2m * gMinus)) :
    q1p = q2p ∧ q1m = q2m := by
  have hsum : (2 * gPlus) * (q1p - q2p) = 0 := by linear_combination hA + hB
  have hdiff : (2 * α * gMinus) * (q1m - q2m) = 0 := by linear_combination hA - hB
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left (mul_ne_zero h2 hgP)),
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero h2 hα) hgM))⟩

/-- Existence, uniqueness, and biconditional characterization of level-$N$ polynomial splittings:
a pair $(L_\alpha, L_\beta)$ in $K[X]$ admits a unique level-$N$ Pollack polynomial splitting if
and only if it satisfies `HasCyclotomicParityVanishing H N E Lα Lβ`. -/
theorem existsUnique_pollackSplitting_iff_parityVanishing {K E : Type*} [Field K] [CharZero K]
    [Field E] [CharZero E] [Algebra K E] {H : SupersingularHeckePair K}
    (hH : IsSupersingularHeckePair H) {N : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (H.prime ^ N))
    (Lα Lβ : K[X]) :
    (∃! P : K[X] × K[X],
        IsPollackSplittingOf { hecke := H, level := N, plusPart := P.1, minusPart := P.2 } Lα Lβ) ↔
      HasCyclotomicParityVanishing H N E Lα Lβ := by
  have hpFact : Fact H.prime.Prime := ⟨hH.1⟩
  have hgP0 : pollackPlusPoly H.prime K N ≠ 0 := fun h0 ↦ by
    have hev := eval_zero_pollackPlusPoly H.prime K N
    rw [h0, Polynomial.eval_zero] at hev
    exact zero_ne_one hev
  have hgM0 : pollackMinusPoly H.prime K N ≠ 0 := fun h0 ↦ by
    have hev := eval_zero_pollackMinusPoly H.prime K N
    rw [h0, Polynomial.eval_zero] at hev
    exact zero_ne_one hev
  refine ⟨fun ⟨⟨_, _⟩, hs, _⟩ ↦ hasCyclotomicParityVanishing_of_splitting hs, fun hvan ↦ ?_⟩
  have hex := (pollack_splitting_of_cyclotomicParityVanishing hH hζ hvan).2.2
  let D0 := extractPollackDecomposition H N Lα Lβ
  refine ⟨(D0.plusPart, D0.minusPart), hex, fun ⟨q1, q2⟩ hq ↦ ?_⟩
  have huniq := pollack_domain_uniqueness (R := K[X]) (by simp)
    (Polynomial.C_ne_zero.mpr H.alphaUnit.ne_zero) hgP0 hgM0
    (hq.2.1.trans hex.2.1.symm) (hq.2.2.trans hex.2.2.symm)
  exact Prod.ext huniq.1 huniq.2

/-- Formal $K$-linear equivalence on $K⟦X⟧ \times K⟦X⟧$ induced by a `SupersingularHeckePair`
and any pair of units `logPlus`, `logMinus` in $K⟦X⟧^\times$. -/
noncomputable def pollackSeriesEquiv {K : Type*} [Field K] [CharZero K]
    (H : SupersingularHeckePair K) (logPlus logMinus : K⟦X⟧ˣ) :
    (K⟦X⟧ × K⟦X⟧) ≃ₗ[K] (K⟦X⟧ × K⟦X⟧) where
  toFun P := (P.1 * (logPlus : K⟦X⟧) + heckeAlpha H • (P.2 * (logMinus : K⟦X⟧)),
    P.1 * (logPlus : K⟦X⟧) - heckeAlpha H • (P.2 * (logMinus : K⟦X⟧)))
  map_add' P Q := Prod.ext (by
      dsimp
      rw [add_mul, add_mul, smul_add]
      abel)
    (by
      dsimp
      rw [add_mul, add_mul, smul_add]
      abel)
  map_smul' c P := Prod.ext (by
      dsimp
      rw [smul_mul_assoc, smul_mul_assoc, smul_comm (heckeAlpha H) c, smul_add])
    (by
      dsimp
      rw [smul_mul_assoc, smul_mul_assoc, smul_comm (heckeAlpha H) c, smul_sub])
  invFun L := (((2 : K)⁻¹ • (L.1 + L.2)) * (↑logPlus⁻¹ : K⟦X⟧),
    ((2 * heckeAlpha H)⁻¹ • (L.1 - L.2)) * (↑logMinus⁻¹ : K⟦X⟧))
  left_inv P := Prod.ext
    (by change ((2 : K)⁻¹ • (_ + _)) * _ = P.1
        rw [show (P.1 * (logPlus : K⟦X⟧) + heckeAlpha H • (P.2 * (logMinus : K⟦X⟧))) +
            (P.1 * (logPlus : K⟦X⟧) - heckeAlpha H • (P.2 * (logMinus : K⟦X⟧))) =
          (2 : K) • (P.1 * (logPlus : K⟦X⟧)) by
          rw [two_smul]
          abel, inv_smul_smul₀ two_ne_zero, mul_assoc, Units.mul_inv, mul_one])
    (by
        have ha : heckeAlpha H ≠ 0 := H.alphaUnit.ne_zero
        change ((2 * heckeAlpha H)⁻¹ • (_ - _)) * _ = P.2
        rw [show (P.1 * (logPlus : K⟦X⟧) + heckeAlpha H • (P.2 * (logMinus : K⟦X⟧))) -
            (P.1 * (logPlus : K⟦X⟧) - heckeAlpha H • (P.2 * (logMinus : K⟦X⟧))) =
          (2 * heckeAlpha H) • (P.2 * (logMinus : K⟦X⟧)) by
          rw [mul_smul, two_smul]
          abel, inv_smul_smul₀ (mul_ne_zero two_ne_zero ha), mul_assoc, Units.mul_inv, mul_one])
  right_inv L := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have ha : heckeAlpha H ≠ 0 := H.alphaUnit.ne_zero
    have hA : (((2 : K)⁻¹ • (L.1 + L.2)) * (↑logPlus⁻¹ : K⟦X⟧)) * (logPlus : K⟦X⟧) =
        (2 : K)⁻¹ • (L.1 + L.2) := by rw [mul_assoc, Units.inv_mul, mul_one]
    have hB : heckeAlpha H •
          ((((2 * heckeAlpha H)⁻¹ • (L.1 - L.2)) * (↑logMinus⁻¹ : K⟦X⟧)) * (logMinus : K⟦X⟧)) =
        (2 : K)⁻¹ • (L.1 - L.2) := by
      rw [mul_assoc, Units.inv_mul, mul_one, smul_smul]
      congr 1
      field_simp [h2, ha]
    refine Prod.ext (by
        change _ + _ = L.1
        rw [hA, hB, ← smul_add, show (L.1 + L.2) + (L.1 - L.2) = (2 : K) • L.1 by
          rw [two_smul]
          abel, inv_smul_smul₀ h2])
      (by
        change _ - _ = L.2
        rw [hA, hB, ← smul_sub, show (L.1 + L.2) - (L.1 - L.2) = (2 : K) • L.2 by
          rw [two_smul]
          abel, inv_smul_smul₀ h2])

/-- Explicit round-trip and inversion identities for `pollackSeriesEquiv` on
$K⟦X⟧ \times K⟦X⟧$. -/
theorem pollackSeriesEquiv_apply_and_symm {K : Type*} [Field K] [CharZero K]
    (H : SupersingularHeckePair K) (logPlus logMinus : K⟦X⟧ˣ) (Lα Lβ : K⟦X⟧) :
    pollackSeriesEquiv H logPlus logMinus
        ((pollackSeriesEquiv H logPlus logMinus).symm (Lα, Lβ)) = (Lα, Lβ) ∧
      ((pollackSeriesEquiv H logPlus logMinus).symm (Lα, Lβ)).1 * (logPlus : K⟦X⟧) =
        (2 : K)⁻¹ • (Lα + Lβ) ∧
      ((pollackSeriesEquiv H logPlus logMinus).symm (Lα, Lβ)).2 * (logMinus : K⟦X⟧) =
        (2 * heckeAlpha H)⁻¹ • (Lα - Lβ) := by
  refine ⟨(pollackSeriesEquiv H logPlus logMinus).apply_symm_apply (Lα, Lβ), ?_, ?_⟩
  · change (((2 : K)⁻¹ • (Lα + Lβ)) * (↑logPlus⁻¹ : K⟦X⟧)) * (logPlus : K⟦X⟧) = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · change (((2 * heckeAlpha H)⁻¹ • (Lα - Lβ)) * (↑logMinus⁻¹ : K⟦X⟧)) * (logMinus : K⟦X⟧) = _
    rw [mul_assoc, Units.inv_mul, mul_one]

/-- Existence and uniqueness of the formal power-series splitting in $K⟦X⟧$ for any pair of formal
power series `logPlus`, `logMinus` with constant term $1$ (with no boundedness or analytic
half-logarithm hypothesis). -/
theorem existsUnique_pollack_series_splitting {K : Type*} [Field K] [CharZero K]
    (H : SupersingularHeckePair K) {logPlus logMinus : K⟦X⟧}
    (hcP : PowerSeries.constantCoeff logPlus = 1)
    (hcM : PowerSeries.constantCoeff logMinus = 1) (Lα Lβ : K⟦X⟧) :
    ∃! P : K⟦X⟧ × K⟦X⟧,
      Lα = P.1 * logPlus + PowerSeries.C (heckeAlpha H) * (P.2 * logMinus) ∧
        Lβ = P.1 * logPlus - PowerSeries.C (heckeAlpha H) * (P.2 * logMinus) := by
  let uP : K⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (hcP ▸ isUnit_one)).unit
  let uM : K⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (hcM ▸ isUnit_one)).unit
  have huP : (uP : K⟦X⟧) = logPlus := IsUnit.unit_spec _
  have huM : (uM : K⟦X⟧) = logMinus := IsUnit.unit_spec _
  let e := pollackSeriesEquiv H uP uM
  have hsmul : ∀ f : K⟦X⟧, heckeAlpha H • f = PowerSeries.C (heckeAlpha H) * f := fun f ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq]
  have he_fst : ∀ Q : K⟦X⟧ × K⟦X⟧,
      (e Q).1 = Q.1 * logPlus + PowerSeries.C (heckeAlpha H) * (Q.2 * logMinus) := fun Q ↦ by
    change Q.1 * (uP : K⟦X⟧) + heckeAlpha H • (Q.2 * (uM : K⟦X⟧)) = _
    rw [huP, huM, hsmul]
  have he_snd : ∀ Q : K⟦X⟧ × K⟦X⟧,
      (e Q).2 = Q.1 * logPlus - PowerSeries.C (heckeAlpha H) * (Q.2 * logMinus) := fun Q ↦ by
    change Q.1 * (uP : K⟦X⟧) - heckeAlpha H • (Q.2 * (uM : K⟦X⟧)) = _
    rw [huP, huM, hsmul]
  refine ⟨e.symm (Lα, Lβ), ?_, fun P hP ↦ ?_⟩
  · have happ := e.apply_symm_apply (Lα, Lβ)
    exact ⟨(congr_arg Prod.fst happ).symm.trans (he_fst _),
      (congr_arg Prod.snd happ).symm.trans (he_snd _)⟩
  · apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext ((he_fst P).trans hP.1.symm) ((he_snd P).trans hP.2.symm)

/-- Conductor-$0$ specialization formulas at $X = 0$ ($\mathrm{log}_p^\pm(0) = 1$): if
$(L_\alpha(0), L_\beta(0)) = ((1 - \alpha^{-1})^2 L^{\mathrm{alg}},
(1 - \beta^{-1})^2 L^{\mathrm{alg}})$, then Pollack's signed components evaluate at $X = 0$ to the
$\alpha$-independent rational multiples $L^+(0) = \frac{p - 1}{p} L^{\mathrm{alg}}$ and
$L^-(0) = \frac{2}{p} L^{\mathrm{alg}}$. -/
theorem pollack_conductor_zero_mtt_specialization {K : Type*} [Field K] [CharZero K]
    {H : SupersingularHeckePair K} (hH : IsSupersingularHeckePair H)
    {logPlus logMinus Lplus Lminus Lα Lβ : K⟦X⟧} (Lalg : K)
    (hcP : PowerSeries.constantCoeff logPlus = 1)
    (hcM : PowerSeries.constantCoeff logMinus = 1)
    (hA : Lα = Lplus * logPlus + PowerSeries.C (heckeAlpha H) * (Lminus * logMinus))
    (hB : Lβ = Lplus * logPlus - PowerSeries.C (heckeAlpha H) * (Lminus * logMinus))
    (hMttA : PowerSeries.constantCoeff Lα = mttTrivialMultiplier H.alphaUnit * Lalg)
    (hMttB : PowerSeries.constantCoeff Lβ = mttTrivialMultiplier H.betaUnit * Lalg) :
    PowerSeries.constantCoeff Lplus = (1 - (H.prime : K)⁻¹) * Lalg ∧
      PowerSeries.constantCoeff Lminus = 2 * (H.prime : K)⁻¹ * Lalg := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have ha0 : heckeAlpha H ≠ 0 := H.alphaUnit.ne_zero
  obtain ⟨hMsum, hMdiff⟩ := mttTrivialMultiplier_sum_and_diff hH
  have cA : PowerSeries.constantCoeff Lα =
      PowerSeries.constantCoeff Lplus + heckeAlpha H * PowerSeries.constantCoeff Lminus := by
    rw [hA, map_add, map_mul, map_mul, map_mul, PowerSeries.constantCoeff_C, hcP, hcM,
      mul_one, mul_one]
  have cB : PowerSeries.constantCoeff Lβ =
      PowerSeries.constantCoeff Lplus - heckeAlpha H * PowerSeries.constantCoeff Lminus := by
    rw [hB, map_sub, map_mul, map_mul, map_mul, PowerSeries.constantCoeff_C, hcP, hcM,
      mul_one, mul_one]
  have hsum : 2 * PowerSeries.constantCoeff Lplus = 2 * ((1 - (H.prime : K)⁻¹) * Lalg) := by
    have hs : PowerSeries.constantCoeff Lα + PowerSeries.constantCoeff Lβ =
        2 * PowerSeries.constantCoeff Lplus := by linear_combination cA + cB
    rw [← hs, hMttA, hMttB, ← add_mul, hMsum, mul_assoc]
  have hdiff : (2 * heckeAlpha H) * PowerSeries.constantCoeff Lminus =
      (2 * heckeAlpha H) * (2 * (H.prime : K)⁻¹ * Lalg) := by
    have hd : PowerSeries.constantCoeff Lα - PowerSeries.constantCoeff Lβ =
        (2 * heckeAlpha H) * PowerSeries.constantCoeff Lminus := by linear_combination cA - cB
    rw [← hd, hMttA, hMttB, ← sub_mul, hMdiff, mul_assoc]
  exact ⟨mul_left_cancel₀ h2 hsum, mul_left_cancel₀ (mul_ne_zero h2 ha0) hdiff⟩

end PollackTheoremFiveOne

end PaperLib.NumberTheory.EulerSystems.PollackHalfLogar
