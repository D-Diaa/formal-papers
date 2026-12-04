module

public import PaperLib.Combinatorics.IntegerTiling.Basic

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Periodic Integer Tilings: Cyclotomic Scaling, Subgroup Reduction, and Tijdeman's Dilation Theorem

This module develops the prime-power cyclotomic scaling calculus, the Coven–Meyerowitz subgroup
reduction theorem, and Tijdeman's dilation theorem for cyclic tilings $A \oplus B =
\mathbb{Z}/M\mathbb{Z}$, together with invariance of the Coven–Meyerowitz condition `(T2)` under
coprime prime dilation.

## Main declarations

* `Nat.cyclotomicScale`: the prime-scaling map $\tau_p(s) = p s$ if $p \mid s$ and $s$ otherwise,
  preserving primality of powers, coprimality, and pairwise coprime products.
* `Polynomial.cyclotomic_comp_X_pow_of_dvd`, `Polynomial.cyclotomic_comp_X_pow_of_not_dvd`,
  `Polynomial.cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff`,
  `Polynomial.cyclotomic_mul_dvd_comp_X_pow_iff`,
  `Polynomial.cyclotomic_mul_dvd_comp_X_pow_of_dvd`,
  `Polynomial.cyclotomic_dvd_comp_X_pow_iff_of_not_dvd`,
  `Polynomial.cyclotomic_mul_dvd_comp_X_pow_iff_of_not_dvd`: prime power-substitution identities
  and divisibility equivalences for cyclotomic polynomials.
* `ZMod.subgroupContract`, `ZMod.cosetSlice`,
  `ZMod.setMaskPoly_eq_comp_X_pow_subgroupContract`, `ZMod.setMaskPoly_eq_sum_cosetSlice`:
  contraction of subsets of $p\mathbb{Z}/M\mathbb{Z}$ to $\mathbb{Z}/(M/p)\mathbb{Z}$, mod-$p$
  coset slices, and their mask-polynomial decompositions.
* `ZMod.IsTiling.cosetSlice_of_subset_grid`, `ZMod.IsTiling.card_cosetSlice_of_subset_grid`,
  `ZMod.IsTiling.cyclotomic_prime_dvd_right_of_subset_grid`,
  `ZMod.IsTiling.prime_mem_primePowCyclotomicDivisors_right_of_subset_grid`,
  `ZMod.IsTiling.prime_notMem_primePowCyclotomicDivisors_left_of_subset_grid`,
  `ZMod.IsTiling.satisfiesT2_iff_subgroupContract`,
  `ZMod.IsTiling.satisfiesT2_of_subgroupContract_and_cosetSlice`: Coven–Meyerowitz subgroup
  reduction for cyclic tilings contained in a prime subgroup $p\mathbb{Z}/M\mathbb{Z}$.
* `ZMod.dilateSet`, `ZMod.dilateSetNat`, `ZMod.IsTiling.injOn_dilateSet_left`,
  `ZMod.IsTiling.card_dilateSet`, `ZMod.IsTiling.dilateSet_left`, `ZMod.IsTiling.dilateSet_right`,
  `ZMod.IsTiling.dilateSetNat_left`, `ZMod.IsTiling.card_dilateSetNat`: Tijdeman's dilation theorem
  on $\mathbb{Z}/M\mathbb{Z}$ for integers and natural numbers coprime to $|A|$.
* `ZMod.IsTiling.primePowCyclotomicDivisors_dilateSetNat_prime`,
  `ZMod.IsTiling.primePowCyclotomicDivisors_dilateSet_prime`,
  `ZMod.IsTiling.satisfiesT2_dilateSetNat_prime_iff`,
  `ZMod.IsTiling.satisfiesT2_dilateSet_prime_iff`: preservation of prime-power cyclotomic divisors
  and `(T2)` under dilation by a prime not dividing $|A|$.
* `ZMod.exists_dilateSet_isTiling_and_ne_zmod_twelve`,
  `ZMod.exists_dilateSet_not_isTiling_of_not_coprime_zmod_twelve`: concrete `[Nontrivial]`
  witnesses on `ZMod 12` for nontrivial Tijdeman dilation, subgroup reduction, and sharpness of the
  coprimality hypothesis.
-/

@[expose] public section

namespace Nat

section CyclotomicScale

/-- The prime cyclotomic scaling map $\tau_p(s)$, equal to $p s$ if $p \mid s$ and $s$
otherwise. -/
def cyclotomicScale (p s : ℕ) : ℕ :=
  if p ∣ s then p * s else s

theorem cyclotomicScale_def (p s : ℕ) :
    cyclotomicScale p s = if p ∣ s then p * s else s :=
  rfl

@[simp, grind =]
theorem cyclotomicScale_of_dvd {p s : ℕ} (h : p ∣ s) :
    cyclotomicScale p s = p * s :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

@[simp, grind =]
theorem cyclotomicScale_of_not_dvd {p s : ℕ} (h : ¬ p ∣ s) :
    cyclotomicScale p s = s :=
  ite_eq_right_iff.mpr fun hd ↦ absurd hd h

/-- Scaling `0` by `p` gives `0`. -/
@[grind =]
theorem cyclotomicScale_zero (p : ℕ) : cyclotomicScale p 0 = 0 := by
  simp

/-- For a prime $p$, `cyclotomicScale p 1 = 1`. -/
theorem cyclotomicScale_one {p : ℕ} (hp : p.Prime) : cyclotomicScale p 1 = 1 :=
  cyclotomicScale_of_not_dvd hp.not_dvd_one

/-- For positive $p$ and $s$, `cyclotomicScale p s` is positive. -/
theorem cyclotomicScale_pos {p s : ℕ} (hp : 0 < p) (hs : 0 < s) : 0 < cyclotomicScale p s := by
  by_cases h : p ∣ s
  · rw [cyclotomicScale_of_dvd h]; exact Nat.mul_pos hp hs
  · rw [cyclotomicScale_of_not_dvd h]; exact hs

/-- Every $s \in \mathbb{N}$ divides `cyclotomicScale p s`. -/
theorem dvd_cyclotomicScale (p s : ℕ) : s ∣ cyclotomicScale p s := by
  by_cases h : p ∣ s
  · rw [cyclotomicScale_of_dvd h]; exact dvd_mul_left s p
  · rw [cyclotomicScale_of_not_dvd h]

/-- For a prime $p$, `cyclotomicScale p` is multiplicative on coprime natural numbers. -/
theorem cyclotomicScale_mul_of_coprime {p a b : ℕ} (hp : p.Prime) (hcop : a.Coprime b) :
    cyclotomicScale p (a * b) = cyclotomicScale p a * cyclotomicScale p b := by
  by_cases ha : p ∣ a
  · have hb : ¬ p ∣ b := fun hb ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha hb)
    rw [cyclotomicScale_of_dvd (dvd_mul_of_dvd_left ha b), cyclotomicScale_of_dvd ha,
      cyclotomicScale_of_not_dvd hb, mul_assoc]
  · by_cases hb : p ∣ b
    · rw [cyclotomicScale_of_dvd (dvd_mul_of_dvd_right hb a), cyclotomicScale_of_not_dvd ha,
        cyclotomicScale_of_dvd hb]
      ring
    · have hab : ¬ p ∣ a * b := fun h ↦ (hp.dvd_mul.mp h).elim ha hb
      rw [cyclotomicScale_of_not_dvd hab, cyclotomicScale_of_not_dvd ha,
        cyclotomicScale_of_not_dvd hb]

/-- For a prime $p$, `cyclotomicScale p` commutes with finite products of pairwise coprime natural
numbers. -/
theorem cyclotomicScale_prod_of_pairwise_coprime {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) :
    cyclotomicScale p (∏ s ∈ S, s) = ∏ s ∈ S, cyclotomicScale p s := by
  classical
  induction S using Finset.induction with
  | empty => simpa using cyclotomicScale_one hp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_cop : a.Coprime (∏ s ∈ S, s) :=
      Nat.Coprime.prod_right fun s hs ↦
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hs) fun h ↦ ha (h ▸ hs)
    rw [cyclotomicScale_mul_of_coprime hp ha_cop,
      ih (hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)]

/-- For a prime $p$, `cyclotomicScale p` is injective on $\mathbb{N}$. -/
theorem cyclotomicScale_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (cyclotomicScale p) := by
  intro a b hab
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b
  · rw [cyclotomicScale_of_dvd ha, cyclotomicScale_of_dvd hb] at hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos hab
  · rw [cyclotomicScale_of_dvd ha, cyclotomicScale_of_not_dvd hb] at hab
    exact absurd (hab ▸ dvd_mul_right p a) hb
  · rw [cyclotomicScale_of_not_dvd ha, cyclotomicScale_of_dvd hb] at hab
    exact absurd (hab.symm ▸ dvd_mul_right p b) ha
  · rwa [cyclotomicScale_of_not_dvd ha, cyclotomicScale_of_not_dvd hb] at hab

/-- For a prime $p$, `p` is never in the image of `cyclotomicScale p`. -/
theorem cyclotomicScale_ne_prime {p s : ℕ} (hp : p.Prime) : cyclotomicScale p s ≠ p := by
  by_cases h : p ∣ s
  · rw [cyclotomicScale_of_dvd h]
    intro heq
    have hs1 : s = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using heq)
    exact hp.not_dvd_one (hs1 ▸ h)
  · rw [cyclotomicScale_of_not_dvd h]
    intro heq
    exact h (heq ▸ dvd_rfl)

/-- For a prime $p \mid M$, $\tau_p(s) \mid M$ if and only if $s \mid M / p$. -/
theorem cyclotomicScale_dvd_iff {p s M : ℕ} (hp : p.Prime) (hpM : p ∣ M) :
    cyclotomicScale p s ∣ M ↔ s ∣ M / p := by
  by_cases h : p ∣ s
  · rw [cyclotomicScale_of_dvd h]
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · have hd' : p * s ∣ p * (M / p) := by rwa [Nat.mul_div_cancel' hpM]
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hd'
    · rw [← Nat.mul_div_cancel' hpM]
      exact mul_dvd_mul_left p hd
  · rw [cyclotomicScale_of_not_dvd h]
    have hcop : s.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
    refine ⟨fun hd ↦ ?_, fun hd ↦ hd.trans (Nat.div_dvd_of_dvd hpM)⟩
    have hd' : s ∣ p * (M / p) := by rwa [Nat.mul_div_cancel' hpM]
    exact hcop.dvd_of_dvd_mul_left hd'

/-- For a prime $p$, `cyclotomicScale p` preserves prime powers. -/
theorem isPrimePow_cyclotomicScale {p s : ℕ} (hp : p.Prime) (hs : IsPrimePow s) :
    IsPrimePow (cyclotomicScale p s) := by
  by_cases h : p ∣ s
  · rw [cyclotomicScale_of_dvd h]
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
    have hpq : q = p := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)
    subst hpq
    rw [← pow_succ']
    exact hp.isPrimePow.pow (Nat.succ_ne_zero k)
  · rwa [cyclotomicScale_of_not_dvd h]

/-- For a prime $p$, `cyclotomicScale p` preserves coprimality. -/
theorem cyclotomicScale_coprime_of_coprime {p a b : ℕ} (hp : p.Prime) (hcop : a.Coprime b) :
    (cyclotomicScale p a).Coprime (cyclotomicScale p b) := by
  by_cases ha : p ∣ a
  · have hb : ¬ p ∣ b := fun hb ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha hb)
    rw [cyclotomicScale_of_dvd ha, cyclotomicScale_of_not_dvd hb]
    exact (hp.coprime_iff_not_dvd.mpr hb).mul_left hcop
  · by_cases hb : p ∣ b
    · rw [cyclotomicScale_of_not_dvd ha, cyclotomicScale_of_dvd hb]
      exact (hp.coprime_iff_not_dvd.mpr ha).symm.mul_right hcop
    · rwa [cyclotomicScale_of_not_dvd ha, cyclotomicScale_of_not_dvd hb]

end CyclotomicScale

end Nat

namespace Polynomial

section CyclotomicScaling

/-- If $p$ is prime and $p \mid s$, then $\Phi_s(X^p) = \Phi_{p s}(X)$ over any commutative
ring $R$. -/
theorem cyclotomic_comp_X_pow_of_dvd {p s : ℕ} (hp : p.Prime) (h : p ∣ s)
    (R : Type*) [CommRing R] :
    (cyclotomic s R).comp (X ^ p) = cyclotomic (p * s) R := by
  rw [← expand_eq_comp_X_pow, cyclotomic_expand_eq_cyclotomic hp h R, mul_comm]

/-- If $p$ is prime and $p \nmid s$, then $\Phi_s(X^p) = \Phi_s(X) \Phi_{p s}(X)$ over any
commutative ring $R$. -/
theorem cyclotomic_comp_X_pow_of_not_dvd {p s : ℕ} (hp : p.Prime) (h : ¬ p ∣ s)
    (R : Type*) [CommRing R] :
    (cyclotomic s R).comp (X ^ p) = cyclotomic s R * cyclotomic (p * s) R := by
  rw [← expand_eq_comp_X_pow, cyclotomic_expand_eq_cyclotomic_mul hp h R, mul_comm s p,
    mul_comm]

/-- Prime power-substitution cyclotomic scaling: for prime $p$, $s \ge 1$, and
$F \in \mathbb{Z}[X]$, $\Phi_{\tau_p(s)}(X) \mid F(X^p)$ in $\mathbb{Z}[X]$ if and only if
$\Phi_s(X) \mid F(X)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (F : Polynomial ℤ) :
    cyclotomic (Nat.cyclotomicScale p s) ℤ ∣ F.comp (X ^ p) ↔ cyclotomic s ℤ ∣ F := by
  set m := Nat.cyclotomicScale p s
  have hs_ne : s ≠ 0 := (Nat.pos_of_ne_zero (by lia)).ne'
  have hm_ne : m ≠ 0 := (Nat.cyclotomicScale_pos hp.pos (Nat.pos_of_ne_zero hs_ne)).ne'
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm_ne
  have hζp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m) ^ p) s := by
    by_cases h : p ∣ s
    · have hm_eq : m = p * s := Nat.cyclotomicScale_of_dvd h
      have hdiv : m / p = s := by rw [hm_eq, Nat.mul_div_cancel_left s hp.pos]
      simpa [hdiv] using hζ.pow_of_dvd hp.ne_zero (hm_eq ▸ dvd_mul_right p s)
    · have hm_eq : m = s := Nat.cyclotomicScale_of_not_dvd h
      have hζ' : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) s := hm_eq ▸ hζ
      exact hζ'.pow_of_prime hp h
  rw [← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hm_ne, aeval_comp, aeval_X_pow,
    hζp.aeval_eq_zero_iff_cyclotomic_int_dvd hs_ne]

/-- For prime $p$, $s \ge 1$, and $F \in \mathbb{Z}[X]$, $\Phi_{p s}(X) \mid F(X^p)$ in
$\mathbb{Z}[X]$ if and only if $\Phi_s(X) \mid F(X)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_mul_dvd_comp_X_pow_iff {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (F : Polynomial ℤ) :
    cyclotomic (p * s) ℤ ∣ F.comp (X ^ p) ↔ cyclotomic s ℤ ∣ F := by
  have hs_ne : s ≠ 0 := (Nat.pos_of_ne_zero (by lia)).ne'
  have hps_ne : p * s ≠ 0 := mul_ne_zero hp.ne_zero hs_ne
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p * s : ℕ))) (p * s) :=
    Complex.isPrimitiveRoot_exp (p * s) hps_ne
  have hζp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p * s : ℕ)) ^ p) s := by
    simpa [Nat.mul_div_cancel_left s hp.pos] using hζ.pow_of_dvd hp.ne_zero (dvd_mul_right p s)
  rw [← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hps_ne, aeval_comp, aeval_X_pow,
    hζp.aeval_eq_zero_iff_cyclotomic_int_dvd hs_ne]

/-- For prime $p$ and $F \in \mathbb{Z}[X]$, if $\Phi_s(X) \mid F(X)$, then
$\Phi_{p s}(X) \mid F(X^p)$. -/
theorem cyclotomic_mul_dvd_comp_X_pow_of_dvd {p s : ℕ} (hp : p.Prime) {F : Polynomial ℤ}
    (hF : cyclotomic s ℤ ∣ F) :
    cyclotomic (p * s) ℤ ∣ F.comp (X ^ p) := by
  obtain ⟨Q, rfl⟩ := hF
  rw [mul_comp]
  refine dvd_mul_of_dvd_left ?_ _
  by_cases h : p ∣ s
  · rw [cyclotomic_comp_X_pow_of_dvd hp h ℤ]
  · rw [cyclotomic_comp_X_pow_of_not_dvd hp h ℤ]
    exact dvd_mul_left _ _

/-- When $p$ is prime and $p \nmid s$, $\Phi_s(X) \mid F(X^p)$ if and only if
$\Phi_s(X) \mid F(X)$. -/
theorem cyclotomic_dvd_comp_X_pow_iff_of_not_dvd {p s : ℕ} (hp : p.Prime) (h : ¬ p ∣ s)
    (F : Polynomial ℤ) :
    cyclotomic s ℤ ∣ F.comp (X ^ p) ↔ cyclotomic s ℤ ∣ F := by
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h (h0 ▸ dvd_zero p)
  conv_lhs => rw [← Nat.cyclotomicScale_of_not_dvd h]
  exact cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hp hs F

/-- When $p$ is prime and $p \nmid s$, $\Phi_{p s}(X) \mid F(X^p)$ if and only if
$\Phi_s(X) \mid F(X)$. -/
theorem cyclotomic_mul_dvd_comp_X_pow_iff_of_not_dvd {p s : ℕ} (hp : p.Prime) (h : ¬ p ∣ s)
    (F : Polynomial ℤ) :
    cyclotomic (p * s) ℤ ∣ F.comp (X ^ p) ↔ cyclotomic s ℤ ∣ F := by
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h (h0 ▸ dvd_zero p)
  exact cyclotomic_mul_dvd_comp_X_pow_iff hp hs F

end CyclotomicScaling

end Polynomial

namespace ZMod

open Polynomial
open scoped Pointwise

private lemma neZero_div_of_dvd {M p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M) :
    NeZero (M / p) :=
  ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_mod {N : ℕ} (a : ℕ) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ a - X ^ (a % N) := by
  have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  conv_rhs => arg 1; rw [hdiv, pow_add, pow_mul]
  have hsub : ((X : Polynomial ℤ) ^ N) ^ (a / N) * X ^ (a % N) - X ^ (a % N) =
      (((X : Polynomial ℤ) ^ N) ^ (a / N) - 1 ^ (a / N)) * X ^ (a % N) := by rw [one_pow]; ring
  rw [hsub]
  exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ N) 1 (a / N)) _

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq {N : ℕ} {a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ a - X ^ b := by
  have hmod : a % N = b % N := by simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
  have h1 := X_pow_sub_one_dvd_X_pow_sub_X_pow_mod (N := N) a
  have h2 := X_pow_sub_one_dvd_X_pow_sub_X_pow_mod (N := N) b
  rw [hmod] at h1
  simpa using dvd_sub h1 h2

section SubgroupReduction

variable {M : ℕ}

/-- The subgroup contraction $A' = \{y \in \mathbb{Z}/(M/p)\mathbb{Z} : p \mathrm{val}(y) \bmod M
\in A\}$ of a subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def subgroupContract (p : ℕ) (A : Finset (ZMod M)) : Finset (ZMod (M / p)) :=
  ((Finset.range (M / p)).filter fun k ↦ ((p * k : ℕ) : ZMod M) ∈ A).image
    fun k : ℕ ↦ (k : ZMod (M / p))

theorem subgroupContract_def (p : ℕ) (A : Finset (ZMod M)) :
    subgroupContract p A =
      ((Finset.range (M / p)).filter fun k ↦ ((p * k : ℕ) : ZMod M) ∈ A).image
        fun k : ℕ ↦ (k : ZMod (M / p)) :=
  rfl

/-- The mod-$p$ coset slice $B_\nu = \{y \in \mathbb{Z}/(M/p)\mathbb{Z} :
(\nu + p \mathrm{val}(y)) \bmod M \in B\}$ of a subset $B \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def cosetSlice (p ν : ℕ) (B : Finset (ZMod M)) : Finset (ZMod (M / p)) :=
  ((Finset.range (M / p)).filter fun k ↦ ((ν + p * k : ℕ) : ZMod M) ∈ B).image
    fun k : ℕ ↦ (k : ZMod (M / p))

theorem cosetSlice_def (p ν : ℕ) (B : Finset (ZMod M)) :
    cosetSlice p ν B =
      ((Finset.range (M / p)).filter fun k ↦ ((ν + p * k : ℕ) : ZMod M) ∈ B).image
        fun k : ℕ ↦ (k : ZMod (M / p)) :=
  rfl

@[simp, grind =]
theorem cosetSlice_zero (p : ℕ) (A : Finset (ZMod M)) :
    cosetSlice p 0 A = subgroupContract p A := by
  simp [cosetSlice_def, subgroupContract_def]

@[simp, grind =]
theorem mem_cosetSlice_iff {p ν : ℕ} [NeZero (M / p)] {B : Finset (ZMod M)}
    {y : ZMod (M / p)} :
    y ∈ cosetSlice p ν B ↔ ((ν + p * y.val : ℕ) : ZMod M) ∈ B := by
  simp only [cosetSlice_def, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨k, ⟨hk, hkB⟩, hky⟩ ↦ ?_, fun hy ↦ ⟨y.val, ⟨val_lt y, hy⟩, natCast_zmod_val y⟩⟩
  have hval : y.val = k := by rw [← hky, val_natCast_of_lt hk]
  rwa [hval]

@[simp, grind =]
theorem mem_subgroupContract_iff {p : ℕ} [NeZero (M / p)] {A : Finset (ZMod M)}
    {y : ZMod (M / p)} :
    y ∈ subgroupContract p A ↔ ((p * y.val : ℕ) : ZMod M) ∈ A := by
  simpa using mem_cosetSlice_iff (p := p) (ν := 0) (B := A) (y := y)

/-- Filter characterization of `cosetSlice p ν B` over `Finset.univ : Finset (ZMod (M / p))`. -/
theorem cosetSlice_eq_filter {p ν : ℕ} [NeZero (M / p)] (B : Finset (ZMod M)) :
    cosetSlice p ν B =
      Finset.univ.filter fun y : ZMod (M / p) ↦ ((ν + p * y.val : ℕ) : ZMod M) ∈ B := by
  ext y
  simp [mem_cosetSlice_iff]

/-- Filter characterization of `subgroupContract p A` over `Finset.univ : Finset (ZMod (M / p))`. -/
theorem subgroupContract_eq_filter {p : ℕ} [NeZero (M / p)] (A : Finset (ZMod M)) :
    subgroupContract p A =
      Finset.univ.filter fun y : ZMod (M / p) ↦ ((p * y.val : ℕ) : ZMod M) ∈ A := by
  ext y
  simp [mem_subgroupContract_iff]

private lemma add_mul_val_lt {p ν : ℕ} (hpM : p ∣ M) (hν : ν < p)
    [NeZero (M / p)] (y : ZMod (M / p)) : ν + p * y.val < M := by
  calc ν + p * y.val < p + p * y.val := Nat.add_lt_add_right hν _
    _ = p * (y.val + 1) := by ring
    _ ≤ p * (M / p) := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (val_lt y))
    _ = M := Nat.mul_div_cancel' hpM

private lemma affineMap_injective {p ν : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hν : ν < p) [NeZero (M / p)] :
    Function.Injective fun y : ZMod (M / p) ↦ ((ν + p * y.val : ℕ) : ZMod M) := by
  intro y₁ y₂ heq
  have hval := congrArg ZMod.val heq
  rw [val_natCast_of_lt (add_mul_val_lt hpM hν y₁),
    val_natCast_of_lt (add_mul_val_lt hpM hν y₂)] at hval
  exact val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hval))

private lemma inter_grid_eq_image_cosetSlice [NeZero M] {p ν : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hν : ν < p) (B : Finset (ZMod M)) :
    B ∩ grid (ν : ZMod M) p =
      (cosetSlice p ν B).image fun y : ZMod (M / p) ↦ ((ν + p * y.val : ℕ) : ZMod M) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hν_lt_M : ν < M := hν.trans_le (Nat.le_of_dvd (NeZero.pos M) hpM)
  ext x
  simp only [Finset.mem_inter, mem_grid_iff_mod_eq hpM, val_natCast_of_lt hν_lt_M,
    Nat.mod_eq_of_lt hν, Finset.mem_image, mem_cosetSlice_iff]
  refine ⟨fun ⟨hxB, hxmod⟩ ↦ ?_, fun ⟨y, hyB, hyx⟩ ↦ ?_⟩
  · have hq_lt : x.val / p < M / p :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hpM]; exact val_lt x)
    refine ⟨((x.val / p : ℕ) : ZMod (M / p)), ?_, ?_⟩
    · have hdecomp : ν + p * ((x.val / p : ℕ) : ZMod (M / p)).val = x.val := by
        rw [val_natCast_of_lt hq_lt, add_comm, ← hxmod]
        exact Nat.div_add_mod x.val p
      rwa [hdecomp, natCast_zmod_val]
    · have hdecomp : ν + p * ((x.val / p : ℕ) : ZMod (M / p)).val = x.val := by
        rw [val_natCast_of_lt hq_lt, add_comm, ← hxmod]
        exact Nat.div_add_mod x.val p
      rw [hdecomp, natCast_zmod_val]
  · refine ⟨hyx ▸ hyB, ?_⟩
    rw [← hyx, val_natCast_of_lt (add_mul_val_lt hpM hν y), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hν]

/-- For prime $p \mid M$ and $\nu < p$, the cardinality of `cosetSlice p ν B` equals
$|B \cap \Lambda(\nu, p)|$. -/
theorem card_cosetSlice_eq_card_inter_grid [NeZero M] {p ν : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hν : ν < p) (B : Finset (ZMod M)) :
    (cosetSlice p ν B).card = (B ∩ grid (ν : ZMod M) p).card := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  rw [inter_grid_eq_image_cosetSlice hp hpM hν B,
    Finset.card_image_of_injective _ (affineMap_injective hp hpM hν)]

/-- If $p \mid M$ is prime and $A \subseteq p\mathbb{Z}/M\mathbb{Z}$, then the subgroup contraction
`subgroupContract p A` has the same cardinality as $A$. -/
theorem card_subgroupContract_of_subset_grid [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A : Finset (ZMod M)} (hA : A ⊆ grid 0 p) :
    (subgroupContract p A).card = A.card := by
  rw [← cosetSlice_zero, card_cosetSlice_eq_card_inter_grid hp hpM hp.pos A, Nat.cast_zero,
    Finset.inter_eq_left.mpr hA]

/-- For prime $p \mid M$ and $A \subseteq p\mathbb{Z}/M\mathbb{Z}$, the mask polynomial of $A$
equals $A'(X^p)$ where $A' = \mathrm{subgroupContract}\, p\, A$. -/
theorem setMaskPoly_eq_comp_X_pow_subgroupContract [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {A : Finset (ZMod M)} (hA : A ⊆ grid 0 p) :
    setMaskPoly A = (setMaskPoly (subgroupContract p A)).comp (X ^ p) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hA_eq : A = (subgroupContract p A).image
      fun y : ZMod (M / p) ↦ ((p * y.val : ℕ) : ZMod M) := by
    simpa [cosetSlice_zero, Finset.inter_eq_left.mpr hA] using
      inter_grid_eq_image_cosetSlice hp hpM hp.pos A
  conv_lhs => rw [hA_eq]
  rw [setMaskPoly_def, setMaskPoly_def, ← expand_eq_comp_X_pow, map_sum,
    Finset.sum_image (fun y₁ _ y₂ _ h ↦ by
      have := affineMap_injective hp hpM hp.pos (by simpa using h :
        ((0 + p * y₁.val : ℕ) : ZMod M) = ((0 + p * y₂.val : ℕ) : ZMod M))
      exact this)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hlt : p * y.val < M := by simpa using add_mul_val_lt hpM hp.pos y
  rw [val_natCast_of_lt hlt, map_pow, expand_X, ← pow_mul]

/-- Mod-$p$ coset-slice decomposition of the mask polynomial of any $B \subseteq
\mathbb{Z}/M\mathbb{Z}$ for prime $p \mid M$:
$B(X) = \sum_{\nu = 0}^{p - 1} X^\nu B_\nu(X^p)$. -/
theorem setMaskPoly_eq_sum_cosetSlice [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (B : Finset (ZMod M)) :
    setMaskPoly B =
      ∑ ν ∈ Finset.range p, X ^ ν * (setMaskPoly (cosetSlice p ν B)).comp (X ^ p) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hslice : ∀ ν ∈ Finset.range p,
      X ^ ν * (setMaskPoly (cosetSlice p ν B)).comp (X ^ p) =
        setMaskPoly (B ∩ grid (ν : ZMod M) p) := by
    intro ν hν
    rw [Finset.mem_range] at hν
    rw [inter_grid_eq_image_cosetSlice hp hpM hν B, setMaskPoly_def, setMaskPoly_def,
      ← expand_eq_comp_X_pow, map_sum, Finset.mul_sum,
      Finset.sum_image (fun y₁ _ y₂ _ h ↦ affineMap_injective hp hpM hν h)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [val_natCast_of_lt (add_mul_val_lt hpM hν y), map_pow, expand_X, ← pow_mul, ← pow_add]
  rw [Finset.sum_congr rfl hslice]
  have hB_biUnion : B = (Finset.range p).biUnion fun ν ↦ B ∩ grid (ν : ZMod M) p := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
    refine ⟨fun hx ↦ ⟨x.val % p, Nat.mod_lt _ hp.pos, hx, ?_⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hlt : x.val % p < M := (Nat.mod_lt _ hp.pos).trans_le (Nat.le_of_dvd (NeZero.pos M) hpM)
    rw [mem_grid_iff_mod_eq hpM, val_natCast_of_lt hlt, Nat.mod_mod]
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) fun ν ↦ B ∩ grid (ν : ZMod M) p := by
    intro ν₁ hν₁ ν₂ hν₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hν₁ hν₂
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (mem_grid_iff_mod_eq hpM).mp (Finset.mem_inter.mp hx₁).2
    have h2 := (mem_grid_iff_mod_eq hpM).mp (Finset.mem_inter.mp hx₂).2
    have hlt₁ : ν₁ < M := hν₁.trans_le (Nat.le_of_dvd (NeZero.pos M) hpM)
    have hlt₂ : ν₂ < M := hν₂.trans_le (Nat.le_of_dvd (NeZero.pos M) hpM)
    rw [val_natCast_of_lt hlt₁, Nat.mod_eq_of_lt hν₁] at h1
    rw [val_natCast_of_lt hlt₂, Nat.mod_eq_of_lt hν₂] at h2
    exact hne (h1.symm.trans h2)
  conv_lhs => rw [hB_biUnion]
  rw [setMaskPoly_def, Finset.sum_biUnion hdisj]
  rfl

/-- Coven–Meyerowitz subgroup reduction (part 1a): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with
$A \subseteq p\mathbb{Z}/M\mathbb{Z}$ for prime $p \mid M$, then $A' \oplus B_\nu =
\mathbb{Z}/(M/p)\mathbb{Z}$ for every $\nu < p$. -/
theorem IsTiling.cosetSlice_of_subset_grid [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) {ν : ℕ} (hν : ν < p) :
    IsTiling (subgroupContract p A) (cosetSlice p ν B) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hν_lt_M : ν < M := hν.trans_le (Nat.le_of_dvd (NeZero.pos M) hpM)
  rw [isTiling_iff_existsUnique] at h ⊢
  intro z
  set x : ZMod M := ((ν + p * z.val : ℕ) : ZMod M)
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ := h x
  rcases Finset.mem_product.mp hab with ⟨haA, hbB⟩
  have ha_mod : a.val % p = 0 := by
    simpa [mem_grid_iff_mod_eq hpM] using hA haA
  have hx_mod : x.val % p = ν := by
    rw [val_natCast_of_lt (add_mul_val_lt hpM hν z), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hν]
  have ha_cast : ZMod.castHom hpM (ZMod p) a = 0 := by
    rw [← natCast_val_eq_castHom hpM, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero ha_mod
  have hx_cast : ZMod.castHom hpM (ZMod p) x = (ν : ZMod p) := by
    rw [← natCast_val_eq_castHom hpM, ZMod.natCast_eq_natCast_iff, Nat.ModEq, hx_mod,
      Nat.mod_eq_of_lt hν]
  have hb_cast : ZMod.castHom hpM (ZMod p) b = (ν : ZMod p) := by
    have hmap := congrArg (ZMod.castHom hpM (ZMod p)) hsum
    rw [map_add, ha_cast, zero_add, hx_cast] at hmap
    exact hmap
  have hb_mod : b.val % p = ν := by
    rw [← natCast_val_eq_castHom hpM, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt hν] at hb_cast
    exact hb_cast
  have hqa_lt : a.val / p < M / p :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hpM]; exact val_lt a)
  have hqb_lt : b.val / p < M / p :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hpM]; exact val_lt b)
  set ya : ZMod (M / p) := ((a.val / p : ℕ) : ZMod (M / p))
  set yb : ZMod (M / p) := ((b.val / p : ℕ) : ZMod (M / p))
  have hya_eq : ((p * ya.val : ℕ) : ZMod M) = a := by
    have hdecomp : p * ya.val = a.val := by
      rw [val_natCast_of_lt hqa_lt, ← Nat.add_zero (p * (a.val / p)), ← ha_mod]
      exact Nat.div_add_mod a.val p
    rw [hdecomp, natCast_zmod_val]
  have hyb_eq : ((ν + p * yb.val : ℕ) : ZMod M) = b := by
    have hdecomp : ν + p * yb.val = b.val := by
      rw [val_natCast_of_lt hqb_lt, add_comm, ← hb_mod]
      exact Nat.div_add_mod b.val p
    rw [hdecomp, natCast_zmod_val]
  have hya_mem : ya ∈ subgroupContract p A := mem_subgroupContract_iff.mpr (hya_eq.symm ▸ haA)
  have hyb_mem : yb ∈ cosetSlice p ν B := mem_cosetSlice_iff.mpr (hyb_eq.symm ▸ hbB)
  have hsum_y : ya + yb = z := by
    have hM_eq : ((p * (ya.val + yb.val) : ℕ) : ZMod M) = ((p * z.val : ℕ) : ZMod M) := by
      have h1 : (ν : ZMod M) + ((p * (ya.val + yb.val) : ℕ) : ZMod M) =
          (ν : ZMod M) + ((p * z.val : ℕ) : ZMod M) := by
        calc (ν : ZMod M) + ((p * (ya.val + yb.val) : ℕ) : ZMod M)
            = ((p * ya.val : ℕ) : ZMod M) + ((ν + p * yb.val : ℕ) : ZMod M) := by
                push_cast; ring
          _ = a + b := by rw [hya_eq, hyb_eq]
          _ = x := hsum
          _ = (ν : ZMod M) + ((p * z.val : ℕ) : ZMod M) := by simp [x, Nat.cast_add]
      exact add_left_cancel h1
    rw [ZMod.natCast_eq_natCast_iff] at hM_eq
    have hM_mul : p * (M / p) = M := Nat.mul_div_cancel' hpM
    have hmod_div : ya.val + yb.val ≡ z.val [MOD M / p] := by
      have hM_eq' : (p * (ya.val + yb.val)) % (p * (M / p)) = (p * z.val) % (p * (M / p)) := by
        simpa [Nat.ModEq, hM_mul] using hM_eq
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hM_eq'
      exact Nat.eq_of_mul_eq_mul_left hp.pos hM_eq'
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_div
    simpa [Nat.cast_add] using hcast
  refine ⟨(ya, yb), ⟨Finset.mem_product.mpr ⟨hya_mem, hyb_mem⟩, hsum_y⟩, ?_⟩
  rintro ⟨y₁, y₂⟩ ⟨hy₁₂, hsum₁₂⟩
  rcases Finset.mem_product.mp hy₁₂ with ⟨hy₁, hy₂⟩
  have ha₁ : ((p * y₁.val : ℕ) : ZMod M) ∈ A := mem_subgroupContract_iff.mp hy₁
  have hb₂ : ((ν + p * y₂.val : ℕ) : ZMod M) ∈ B := mem_cosetSlice_iff.mp hy₂
  have hmod₁₂ : y₁.val + y₂.val ≡ z.val [MOD M / p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, natCast_zmod_val, natCast_zmod_val,
      natCast_zmod_val]
    exact hsum₁₂
  have hmod_mul : p * (y₁.val + y₂.val) ≡ p * z.val [MOD M] := by
    have hM_mul : p * (M / p) = M := Nat.mul_div_cancel' hpM
    have haux : ∀ a b : ℕ, a ≡ b [MOD M / p] → p * a ≡ p * b [MOD M] := fun a b hab ↦ by
      change (p * a) % M = (p * b) % M
      rw [← hM_mul, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (p * ·) hab
    exact haux _ _ hmod₁₂
  have hsum_ab : ((p * y₁.val : ℕ) : ZMod M) + ((ν + p * y₂.val : ℕ) : ZMod M) = x := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_mul
    calc ((p * y₁.val : ℕ) : ZMod M) + ((ν + p * y₂.val : ℕ) : ZMod M)
        = (ν : ZMod M) + ((p * (y₁.val + y₂.val) : ℕ) : ZMod M) := by push_cast; ring
      _ = (ν : ZMod M) + ((p * z.val : ℕ) : ZMod M) := by rw [hcast]
      _ = x := by simp [x, Nat.cast_add]
  have heq := huniq (((p * y₁.val : ℕ) : ZMod M), ((ν + p * y₂.val : ℕ) : ZMod M))
    ⟨Finset.mem_product.mpr ⟨ha₁, hb₂⟩, hsum_ab⟩
  rcases Prod.ext_iff.mp heq with ⟨heq1, heq2⟩
  have hy1_eq : y₁ = ya := affineMap_injective hp hpM hp.pos (by simpa [hya_eq] using heq1)
  have hy2_eq : y₂ = yb := affineMap_injective hp hpM hν (by simpa [hyb_eq] using heq2)
  exact Prod.ext hy1_eq hy2_eq

/-- Coven–Meyerowitz subgroup reduction (part 1b): each mod-$p$ coset slice $B_\nu$ has cardinality
$|B| / p$. -/
theorem IsTiling.card_cosetSlice_of_subset_grid [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) {ν : ℕ} (hν : ν < p) :
    (cosetSlice p ν B).card = B.card / p := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hν_til := h.cosetSlice_of_subset_grid hp hpM hA hν
  have hmul : A.card * (cosetSlice p ν B).card = M / p := by
    rw [← card_subgroupContract_of_subset_grid hp hpM hA]
    exact hν_til.card_mul_card
  have hpmul : A.card * (p * (cosetSlice p ν B).card) = A.card * B.card := by
    calc A.card * (p * (cosetSlice p ν B).card)
        = p * (A.card * (cosetSlice p ν B).card) := by ring
      _ = p * (M / p) := by rw [hmul]
      _ = M := Nat.mul_div_cancel' hpM
      _ = A.card * B.card := h.card_mul_card.symm
  have hBp : p * (cosetSlice p ν B).card = B.card :=
    Nat.eq_of_mul_eq_mul_left h.nonempty_left.card_pos hpmul
  rw [← hBp, Nat.mul_div_cancel_left _ hp.pos]

/-- Coven–Meyerowitz subgroup reduction (part 1c): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with
$A \subseteq p\mathbb{Z}/M\mathbb{Z}$ for prime $p \mid M$, then $\Phi_p(X) \mid B(X)$. -/
theorem IsTiling.cyclotomic_prime_dvd_right_of_subset_grid [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) :
    Polynomial.cyclotomic p ℤ ∣ setMaskPoly B := by
  have h1 : Polynomial.cyclotomic (p ^ 1) ℤ ∣ setMaskPoly B := by
    rw [cyclotomic_prime_pow_dvd_setMaskPoly_iff hp le_rfl (by simpa using hpM) B]
    intro x
    set ν := x.val % p
    have hν : ν < p := Nat.mod_lt _ hp.pos
    have hν_lt_M : ν < M := hν.trans_le (Nat.le_of_dvd (NeZero.pos M) hpM)
    have hplane1 : plane p 1 x = grid (ν : ZMod M) p := by
      rw [plane_def, pow_one]
      refine grid_eq_of_mem hpM ?_
      rw [mem_grid_iff_mod_eq hpM, val_natCast_of_lt hν_lt_M, Nat.mod_eq_of_lt hν]
    have hcard_slice := h.card_cosetSlice_of_subset_grid hp hpM hA hν
    have hdiv_B : p * (cosetSlice p ν B).card = B.card := by
      have : NeZero (M / p) := neZero_div_of_dvd hp hpM
      have hmul : A.card * (cosetSlice p ν B).card = M / p := by
        rw [← card_subgroupContract_of_subset_grid hp hpM hA]
        exact (h.cosetSlice_of_subset_grid hp hpM hA hν).card_mul_card
      refine Nat.eq_of_mul_eq_mul_left h.nonempty_left.card_pos ?_
      calc A.card * (p * (cosetSlice p ν B).card)
          = p * (A.card * (cosetSlice p ν B).card) := by ring
        _ = p * (M / p) := by rw [hmul]
        _ = M := Nat.mul_div_cancel' hpM
        _ = A.card * B.card := h.card_mul_card.symm
    rw [hplane1, Nat.sub_self, plane_zero, Finset.inter_univ,
      ← card_cosetSlice_eq_card_inter_grid hp hpM hν B, hdiv_B]
  simpa using h1

/-- Under the hypotheses of subgroup reduction, $p \in S_B$. -/
theorem IsTiling.prime_mem_primePowCyclotomicDivisors_right_of_subset_grid [NeZero M] {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) :
    p ∈ primePowCyclotomicDivisors B :=
  mem_primePowCyclotomicDivisors_iff.mpr
    ⟨hpM, hp.isPrimePow, h.cyclotomic_prime_dvd_right_of_subset_grid hp hpM hA⟩

/-- Under the hypotheses of subgroup reduction, $p \notin S_A$. -/
theorem IsTiling.prime_notMem_primePowCyclotomicDivisors_left_of_subset_grid [NeZero M] {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) :
    p ∉ primePowCyclotomicDivisors A :=
  Finset.disjoint_right.mp h.disjoint_primePowCyclotomicDivisors
    (h.prime_mem_primePowCyclotomicDivisors_right_of_subset_grid hp hpM hA)

private lemma exists_preimage_cyclotomicScale_of_isPrimePow {p r : ℕ} (hp : p.Prime)
    (hrP : IsPrimePow r) (hrp : r ≠ p) :
    ∃ r', IsPrimePow r' ∧ Nat.cyclotomicScale p r' = r := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff r).mp hrP
  by_cases hpq : p ∣ q ^ k
  · have heq : q = p := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)
    subst q
    have hk_ne1 : k ≠ 1 := fun h1 ↦ hrp (by rw [h1, pow_one])
    have hk1_pos : 0 < k - 1 := by lia
    refine ⟨p ^ (k - 1), hp.isPrimePow.pow hk1_pos.ne', ?_⟩
    rw [Nat.cyclotomicScale_of_dvd (dvd_pow_self p hk1_pos.ne'), ← pow_succ',
      Nat.sub_add_cancel (by lia)]
  · exact ⟨q ^ k, hq.isPrimePow.pow hk.ne', Nat.cyclotomicScale_of_not_dvd hpq⟩

private lemma cyclotomic_prod_dvd_comp_X_pow_of_satisfiesT2 {N p : ℕ} [NeZero N] (hp : p.Prime)
    {C : Finset (ZMod N)} (hC : SatisfiesT2 C) {S : Finset ℕ}
    (hS : S ⊆ (primePowCyclotomicDivisors C).image (Nat.cyclotomicScale p))
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hne : S.Nonempty) :
    Polynomial.cyclotomic (∏ s ∈ S, s) ℤ ∣ (setMaskPoly C).comp (X ^ p) := by
  classical
  set S' := (primePowCyclotomicDivisors C).filter fun s' ↦ Nat.cyclotomicScale p s' ∈ S
  have hS'_sub : S' ⊆ primePowCyclotomicDivisors C := Finset.filter_subset _ _
  have himage_eq : S'.image (Nat.cyclotomicScale p) = S := by
    ext s
    simp only [S', Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨s', ⟨_, hs'S⟩, hEq⟩ ↦ hEq ▸ hs'S, fun hsS ↦ ?_⟩
    rcases Finset.mem_image.mp (hS hsS) with ⟨s', hs'C, hEq⟩
    exact ⟨s', ⟨hs'C, hEq ▸ hsS⟩, hEq⟩
  have hcop' : (S' : Set ℕ).Pairwise Nat.Coprime := by
    intro x' hx' y' hy' hxy'
    have hxS : Nat.cyclotomicScale p x' ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).2
    have hyS : Nat.cyclotomicScale p y' ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy')).2
    have hne_img : Nat.cyclotomicScale p x' ≠ Nat.cyclotomicScale p y' := fun heq ↦
      hxy' (Nat.cyclotomicScale_injective hp heq)
    exact (hcop hxS hyS hne_img).coprime_dvd_left (Nat.dvd_cyclotomicScale p x')
      |>.coprime_dvd_right (Nat.dvd_cyclotomicScale p y')
  have hne' : S'.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    rw [← himage_eq] at hs
    rcases Finset.mem_image.mp hs with ⟨s', hs', _⟩
    exact ⟨s', hs'⟩
  have hprod_eq : ∏ s ∈ S, s = Nat.cyclotomicScale p (∏ s' ∈ S', s') := by
    rw [← himage_eq,
      Finset.prod_image (fun x _ y _ hxy ↦ Nat.cyclotomicScale_injective hp hxy),
      Nat.cyclotomicScale_prod_of_pairwise_coprime hp hcop']
  have hprod_pos : 1 ≤ ∏ s' ∈ S', s' :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s' hs' ↦
      (mem_primePowCyclotomicDivisors_iff.mp (hS'_sub hs')).2.1.ne_zero)
  have hdvd' := (satisfiesT2_iff.mp hC) S' hS'_sub hcop' hne'
  rw [hprod_eq]
  exact (Polynomial.cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hp hprod_pos _).mpr hdvd'

/-- Under subgroup reduction, $S_A = \tau_p(S_{A'})$. -/
theorem IsTiling.primePowCyclotomicDivisors_eq_image_cyclotomicScale [NeZero M] {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) :
    primePowCyclotomicDivisors A =
      (primePowCyclotomicDivisors (subgroupContract p A)).image (Nat.cyclotomicScale p) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hpolyA := setMaskPoly_eq_comp_X_pow_subgroupContract hp hpM hA
  ext s
  simp only [Finset.mem_image, mem_primePowCyclotomicDivisors_iff]
  refine ⟨fun ⟨hsM, hsP, hsdvd⟩ ↦ ?_, fun ⟨s', ⟨hs'M, hs'P, hs'dvd⟩, hs_eq⟩ ↦ ?_⟩
  · have hsp : s ≠ p := fun hEq ↦
      h.prime_notMem_primePowCyclotomicDivisors_left_of_subset_grid hp hpM hA
        (hEq ▸ mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hsP, hsdvd⟩)
    obtain ⟨s', hs'P, hs_eq⟩ := exists_preimage_cyclotomicScale_of_isPrimePow hp hsP hsp
    refine ⟨s', ⟨(Nat.cyclotomicScale_dvd_iff hp hpM).mp (hs_eq ▸ hsM), hs'P, ?_⟩, hs_eq⟩
    rw [hpolyA, ← hs_eq] at hsdvd
    exact (Polynomial.cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hp hs'P.one_lt.le _).mp hsdvd
  · subst hs_eq
    refine ⟨(Nat.cyclotomicScale_dvd_iff hp hpM).mpr hs'M,
      Nat.isPrimePow_cyclotomicScale hp hs'P, ?_⟩
    rw [hpolyA]
    exact (Polynomial.cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hp hs'P.one_lt.le _).mpr hs'dvd

/-- Coven–Meyerowitz subgroup reduction (part 2): $A$ satisfies `(T2)` if and only if
`subgroupContract p A` satisfies `(T2)`. -/
theorem IsTiling.satisfiesT2_iff_subgroupContract [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {A B : Finset (ZMod M)} (h : IsTiling A B) (hA : A ⊆ grid 0 p) :
    SatisfiesT2 A ↔ SatisfiesT2 (subgroupContract p A) := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hSA := h.primePowCyclotomicDivisors_eq_image_cyclotomicScale hp hpM hA
  have hpolyA := setMaskPoly_eq_comp_X_pow_subgroupContract hp hpM hA
  refine ⟨fun hT2 ↦ ?_, fun hT2' ↦ ?_⟩
  · rw [satisfiesT2_iff] at hT2 ⊢
    intro S' hS' hcop' hne'
    set S := S'.image (Nat.cyclotomicScale p)
    have hS_sub : S ⊆ primePowCyclotomicDivisors A := by
      rw [hSA]; exact Finset.image_subset_image hS'
    have hcop : (S : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
      exact Nat.cyclotomicScale_coprime_of_coprime hp
        (hcop' hx' hy' fun heq ↦ hxy (congrArg (Nat.cyclotomicScale p) heq))
    have hprod_eq : ∏ s ∈ S, s = Nat.cyclotomicScale p (∏ s' ∈ S', s') := by
      rw [Finset.prod_image (fun x _ y _ hxy ↦ Nat.cyclotomicScale_injective hp hxy),
        Nat.cyclotomicScale_prod_of_pairwise_coprime hp hcop']
    have hprod_pos : 1 ≤ ∏ s' ∈ S', s' :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun s' hs' ↦
        (mem_primePowCyclotomicDivisors_iff.mp (hS' hs')).2.1.ne_zero)
    have hdvd := hT2 S hS_sub hcop (hne'.image _)
    rw [hprod_eq, hpolyA] at hdvd
    exact (Polynomial.cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hp hprod_pos _).mp hdvd
  · rw [satisfiesT2_iff]
    intro S hS hcop hne
    rw [hpolyA]
    exact cyclotomic_prod_dvd_comp_X_pow_of_satisfiesT2 hp hT2' (hSA ▸ hS) hcop hne

/-- Coven–Meyerowitz subgroup reduction (part 3): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with
$A \subseteq p\mathbb{Z}/M\mathbb{Z}$ for prime $p \mid M$, and both $A'$ and every coset slice
$B_\nu$ ($0 \le \nu < p$) satisfy `(T2)`, then both $A$ and $B$ satisfy `(T2)`. -/
theorem IsTiling.satisfiesT2_of_subgroupContract_and_cosetSlice [NeZero M] {p : ℕ}
    (hp : p.Prime) (hpM : p ∣ M) {A B : Finset (ZMod M)} (h : IsTiling A B)
    (hA : A ⊆ grid 0 p) (hA' : SatisfiesT2 (subgroupContract p A))
    (hB' : ∀ ν < p, SatisfiesT2 (cosetSlice p ν B)) :
    SatisfiesT2 A ∧ SatisfiesT2 B := by
  have : NeZero (M / p) := neZero_div_of_dvd hp hpM
  have hT2_A : SatisfiesT2 A := (h.satisfiesT2_iff_subgroupContract hp hpM hA).mpr hA'
  refine ⟨hT2_A, ?_⟩
  have hSA := h.primePowCyclotomicDivisors_eq_image_cyclotomicScale hp hpM hA
  have hmem_Bν : ∀ {r : ℕ}, r ∈ primePowCyclotomicDivisors B → r ≠ p →
      ∃ r', Nat.cyclotomicScale p r' = r ∧
        ∀ ν < p, r' ∈ primePowCyclotomicDivisors (cosetSlice p ν B) := by
    intro r hrB hrp
    rcases mem_primePowCyclotomicDivisors_iff.mp hrB with ⟨hrM, hrP, _⟩
    obtain ⟨r', hr'P, hr_eq⟩ := exists_preimage_cyclotomicScale_of_isPrimePow hp hrP hrp
    have hr'M : r' ∣ M / p := (Nat.cyclotomicScale_dvd_iff hp hpM).mp (hr_eq ▸ hrM)
    have hr'_notA' : r' ∉ primePowCyclotomicDivisors (subgroupContract p A) := by
      intro hr'A'
      have hrA : r ∈ primePowCyclotomicDivisors A := by
        rw [hSA]; exact Finset.mem_image.mpr ⟨r', hr'A', hr_eq⟩
      exact Finset.disjoint_left.mp h.disjoint_primePowCyclotomicDivisors hrA hrB
    refine ⟨r', hr_eq, fun ν hν ↦ ?_⟩
    have hunion := (h.cosetSlice_of_subset_grid hp hpM hA hν).union_primePowCyclotomicDivisors
    have hr'_union : r' ∈ primePowCyclotomicDivisors (subgroupContract p A) ∪
        primePowCyclotomicDivisors (cosetSlice p ν B) := by
      rw [hunion, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hr'M, NeZero.ne (M / p)⟩, hr'P⟩
    exact (Finset.mem_union.mp hr'_union).resolve_left hr'_notA'
  rw [satisfiesT2_iff]
  intro S hS hcop hne
  classical
  by_cases hpS : p ∈ S
  · set S₁ := S.erase p
    rcases S₁.eq_empty_or_nonempty with hS1_empty | hS1_ne
    · have hS_eq : S = {p} := by
        ext s
        simp only [Finset.mem_singleton]
        refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ hpS⟩
        by_contra hne_p
        exact Finset.notMem_empty s (hS1_empty ▸ Finset.mem_erase.mpr ⟨hne_p, hs⟩)
      rw [hS_eq, Finset.prod_singleton]
      exact (mem_primePowCyclotomicDivisors_iff.mp (hS hpS)).2.2
    · have hprod_S : ∏ s ∈ S, s = p * ∏ s ∈ S₁, s :=
        (Finset.mul_prod_erase S id hpS).symm
      rw [hprod_S, setMaskPoly_eq_sum_cosetSlice hp hpM B]
      refine Finset.dvd_sum fun ν hν ↦ dvd_mul_of_dvd_right ?_ _
      have hν_lt : ν < p := Finset.mem_range.mp hν
      have hS1_sub : S₁ ⊆ primePowCyclotomicDivisors (cosetSlice p ν B) := by
        intro s hs
        rcases Finset.mem_erase.mp hs with ⟨hsp, hsS⟩
        have hcop_sp : Nat.Coprime s p := hcop hsS hpS hsp
        have hndvd : ¬ p ∣ s := fun hdiv ↦ hp.not_dvd_one (hcop_sp ▸ Nat.dvd_gcd hdiv dvd_rfl)
        obtain ⟨r', hr'_eq, hr'_mem⟩ := hmem_Bν (hS hsS) hsp
        have hr'_eq_s : r' = s := Nat.cyclotomicScale_injective hp
          (hr'_eq.trans (Nat.cyclotomicScale_of_not_dvd hndvd).symm)
        exact hr'_eq_s ▸ hr'_mem ν hν_lt
      have hcop1 : (S₁ : Set ℕ).Pairwise Nat.Coprime :=
        hcop.mono fun _ hx ↦ Finset.mem_of_mem_erase hx
      have hdvd_u : Polynomial.cyclotomic (∏ s ∈ S₁, s) ℤ ∣ setMaskPoly (cosetSlice p ν B) :=
        (satisfiesT2_iff.mp (hB' ν hν_lt)) S₁ hS1_sub hcop1 hS1_ne
      exact Polynomial.cyclotomic_mul_dvd_comp_X_pow_of_dvd hp hdvd_u
  · rw [setMaskPoly_eq_sum_cosetSlice hp hpM B]
    refine Finset.dvd_sum fun ν hν ↦ dvd_mul_of_dvd_right ?_ _
    have hν_lt : ν < p := Finset.mem_range.mp hν
    have hS_img : S ⊆ (primePowCyclotomicDivisors (cosetSlice p ν B)).image
        (Nat.cyclotomicScale p) := by
      intro s hs
      have hsp : s ≠ p := fun hEq ↦ hpS (hEq ▸ hs)
      obtain ⟨r', hr'_eq, hr'_mem⟩ := hmem_Bν (hS hs) hsp
      exact Finset.mem_image.mpr ⟨r', hr'_mem ν hν_lt, hr'_eq⟩
    exact cyclotomic_prod_dvd_comp_X_pow_of_satisfiesT2 hp (hB' ν hν_lt) hS_img hcop hne

end SubgroupReduction

section TijdemanDilation

variable {M : ℕ}

/-- The integer-dilated subset $r \cdot A = \{r a : a \in A\} \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def dilateSet (r : ℤ) (A : Finset (ZMod M)) : Finset (ZMod M) :=
  A.image fun a ↦ (r : ZMod M) * a

theorem dilateSet_def (r : ℤ) (A : Finset (ZMod M)) :
    dilateSet r A = A.image fun a ↦ (r : ZMod M) * a :=
  rfl

/-- The natural-number-dilated subset $r \cdot A = \{r a : a \in A\} \subseteq
\mathbb{Z}/M\mathbb{Z}$. -/
def dilateSetNat (r : ℕ) (A : Finset (ZMod M)) : Finset (ZMod M) :=
  A.image fun a ↦ (r : ZMod M) * a

theorem dilateSetNat_def (r : ℕ) (A : Finset (ZMod M)) :
    dilateSetNat r A = A.image fun a ↦ (r : ZMod M) * a :=
  rfl

/-- Integer dilation by a natural number agrees with natural-number dilation. -/
theorem dilateSet_natCast (r : ℕ) (A : Finset (ZMod M)) :
    dilateSet (r : ℤ) A = dilateSetNat r A := by
  simp [dilateSet_def, dilateSetNat_def]

@[simp, grind =]
theorem mem_dilateSet_iff {r : ℤ} {A : Finset (ZMod M)} {x : ZMod M} :
    x ∈ dilateSet r A ↔ ∃ a ∈ A, (r : ZMod M) * a = x := by
  simp [dilateSet_def]

@[simp, grind =]
theorem mem_dilateSetNat_iff {r : ℕ} {A : Finset (ZMod M)} {x : ZMod M} :
    x ∈ dilateSetNat r A ↔ ∃ a ∈ A, (r : ZMod M) * a = x := by
  simp [dilateSetNat_def]

@[simp, grind =]
theorem dilateSet_empty (r : ℤ) : dilateSet r (∅ : Finset (ZMod M)) = ∅ := by
  simp [dilateSet_def]

@[simp, grind =]
theorem dilateSetNat_empty (r : ℕ) : dilateSetNat r (∅ : Finset (ZMod M)) = ∅ := by
  simp [dilateSetNat_def]

@[simp, grind =]
theorem dilateSet_one (A : Finset (ZMod M)) : dilateSet 1 A = A := by
  ext x; simp

@[simp, grind =]
theorem dilateSetNat_one (A : Finset (ZMod M)) : dilateSetNat 1 A = A := by
  ext x; simp

/-- Integer dilation is associative with respect to multiplication. -/
theorem dilateSet_mul (r₁ r₂ : ℤ) (A : Finset (ZMod M)) :
    dilateSet (r₁ * r₂) A = dilateSet r₁ (dilateSet r₂ A) := by
  ext x
  simp only [mem_dilateSet_iff, Int.cast_mul, mul_assoc]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨(r₂ : ZMod M) * a, ⟨a, ha, rfl⟩, h⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Natural-number dilation is associative with respect to multiplication. -/
theorem dilateSetNat_mul (r₁ r₂ : ℕ) (A : Finset (ZMod M)) :
    dilateSetNat (r₁ * r₂) A = dilateSetNat r₁ (dilateSetNat r₂ A) := by
  ext x
  simp only [mem_dilateSetNat_iff, Nat.cast_mul, mul_assoc]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨(r₂ : ZMod M) * a, ⟨a, ha, rfl⟩, h⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Integer dilation depends only on the residue class of the multiplier modulo $M$. -/
theorem dilateSet_congr_mod {r₁ r₂ : ℤ} (h : (r₁ : ZMod M) = (r₂ : ZMod M))
    (A : Finset (ZMod M)) : dilateSet r₁ A = dilateSet r₂ A := by
  simp [dilateSet_def, h]

/-- Every element of $r \cdot A$ lies in the zero-based $r$-grid `grid 0 r`. -/
theorem dilateSetNat_subset_grid [NeZero M] (r : ℕ) (A : Finset (ZMod M)) :
    dilateSetNat r A ⊆ grid 0 r := by
  intro x hx
  rcases mem_dilateSetNat_iff.mp hx with ⟨a, _, rfl⟩
  exact mem_grid_iff.mpr ⟨a, by simp⟩

/-- If multiplication by $r \in \mathbb{N}$ is injective on $A \subseteq \mathbb{Z}/M\mathbb{Z}$,
then $A(X^r) \equiv (r \cdot A)(X) \pmod{X^M - 1}$ in $\mathbb{Z}[X]$. -/
theorem X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat [NeZero M] {r : ℕ}
    {A : Finset (ZMod M)} (hinj : Set.InjOn (fun a : ZMod M ↦ (r : ZMod M) * a) A) :
    (X ^ M - 1 : Polynomial ℤ) ∣ (setMaskPoly A).comp (X ^ r) - setMaskPoly (dilateSetNat r A) := by
  rw [setMaskPoly_def, setMaskPoly_def, dilateSetNat_def, ← expand_eq_comp_X_pow, map_sum,
    Finset.sum_image hinj, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ ↦ ?_
  rw [map_pow, expand_X, ← pow_mul]
  exact X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq (by simp [Nat.cast_mul])

private lemma poly_mul_geom_sum_sub_eval_one {R : Type*} [CommRing R] (M : ℕ) (P : Polynomial R) :
    (X ^ M - 1 : Polynomial R) ∣
      P * (∑ j ∈ Finset.range M, X ^ j) - C (P.eval 1) * (∑ j ∈ Finset.range M, X ^ j) := by
  have hroot : (P - C (P.eval 1)).IsRoot 1 := by simp [IsRoot.def]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  refine ⟨Q, ?_⟩
  calc P * (∑ j ∈ Finset.range M, X ^ j) - C (P.eval 1) * (∑ j ∈ Finset.range M, X ^ j)
      = (P - C (P.eval 1)) * (∑ j ∈ Finset.range M, X ^ j) := by ring
    _ = ((X - 1) * Q) * (∑ j ∈ Finset.range M, X ^ j) := by rw [hQ, map_one]
    _ = ((∑ j ∈ Finset.range M, X ^ j) * (X - 1)) * Q := by ring
    _ = (X ^ M - 1) * Q := by rw [geom_sum_mul]

private lemma tijdeman_prime_conv_mod_q [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    ∀ y : ZMod M,
      (weightConv (fun z ↦ ((A.filter fun a ↦ (q : ZMod M) * a = z).card : ℤ))
        (setWeight B) y : ZMod q) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let w : ZMod M → ℤ := fun z ↦ ((A.filter fun a ↦ (q : ZMod M) * a = z).card : ℤ)
  have hmask_w : maskPoly w = ∑ a ∈ A, (X : Polynomial ℤ) ^ ((q : ZMod M) * a).val := by
    rw [maskPoly_def]
    simp_rw [← C_mul_X_pow_eq_monomial]
    have hterm : ∀ z : ZMod M, C (w z) * (X : Polynomial ℤ) ^ z.val =
        ∑ a ∈ A with (q : ZMod M) * a = z, (X : Polynomial ℤ) ^ ((q : ZMod M) * a).val := by
      intro z
      have hcongr : (∑ a ∈ A with (q : ZMod M) * a = z,
            (X : Polynomial ℤ) ^ ((q : ZMod M) * a).val) =
          ∑ _a ∈ A with (q : ZMod M) * _a = z, (X : Polynomial ℤ) ^ z.val :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, map_natCast]
    simp_rw [hterm]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hcomp_mod_w : (X ^ M - 1 : Polynomial ℤ) ∣ (setMaskPoly A).comp (X ^ q) - maskPoly w := by
    rw [hmask_w, setMaskPoly_def, ← expand_eq_comp_X_pow, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ ↦ ?_
    rw [map_pow, expand_X, ← pow_mul]
    exact X_pow_sub_one_dvd_X_pow_sub_X_pow_of_zmod_eq (by simp [Nat.cast_mul])
  have hconv_mod : (X ^ M - 1 : Polynomial ℤ) ∣
      (setMaskPoly A).comp (X ^ q) * setMaskPoly B - maskPoly (weightConv w (setWeight B)) := by
    have h1 := dvd_mul_of_dvd_left hcomp_mod_w (setMaskPoly B)
    have h2 := X_pow_sub_one_dvd_maskPoly_mul_sub_weightConv w (setWeight B)
    rw [← setMaskPoly_eq_maskPoly] at h2
    have hadd := dvd_add h1 h2
    have hring : ((setMaskPoly A).comp (X ^ q) - maskPoly w) * setMaskPoly B +
        (maskPoly w * setMaskPoly B - maskPoly (weightConv w (setWeight B))) =
        (setMaskPoly A).comp (X ^ q) * setMaskPoly B - maskPoly (weightConv w (setWeight B)) := by
      ring
    rwa [hring] at hadd
  let φ : Polynomial ℤ →+* Polynomial (ZMod q) := Polynomial.mapRingHom (Int.castRingHom (ZMod q))
  set G : Polynomial (ZMod q) := ∑ j ∈ Finset.range M, X ^ j
  have hφ_XM : φ (X ^ M - 1) = (X ^ M - 1 : Polynomial (ZMod q)) := by simp [φ]
  have hφ_geom : φ (∑ j ∈ Finset.range M, (X : Polynomial ℤ) ^ j) = G := by simp [φ, G]
  have hφ_comp : φ ((setMaskPoly A).comp (X ^ q)) = (φ (setMaskPoly A)) ^ q := by
    rw [← expand_eq_comp_X_pow]
    change Polynomial.map (Int.castRingHom (ZMod q)) (expand ℤ q (setMaskPoly A)) = _
    rw [map_expand, ZMod.expand_card]
    rfl
  have hφ_til : (X ^ M - 1 : Polynomial (ZMod q)) ∣
      φ (setMaskPoly A) * φ (setMaskPoly B) - G := by
    have hd := map_dvd φ (isTiling_iff_setMaskPoly_mul_mod.mp h)
    rwa [hφ_XM, map_sub, map_mul, hφ_geom] at hd
  have hφ_conv : (X ^ M - 1 : Polynomial (ZMod q)) ∣
      (φ (setMaskPoly A)) ^ q * φ (setMaskPoly B) - φ (maskPoly (weightConv w (setWeight B))) := by
    have hd := map_dvd φ hconv_mod
    rwa [hφ_XM, map_sub, map_mul, hφ_comp] at hd
  set P : Polynomial (ZMod q) := (φ (setMaskPoly A)) ^ (q - 1)
  have hP_eval : P.eval 1 = 1 := by
    have hevalA : (φ (setMaskPoly A)).eval 1 = (A.card : ZMod q) := by
      change (Polynomial.map (Int.castRingHom (ZMod q)) (setMaskPoly A)).eval 1 = (A.card : ZMod q)
      rw [← map_one (Int.castRingHom (ZMod q)), eval_map_apply, eval_one_setMaskPoly]
      simp
    rw [eval_pow, hevalA]
    exact ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  have hPG_mod : (X ^ M - 1 : Polynomial (ZMod q)) ∣ P * G - G := by
    simpa [hP_eval] using poly_mul_geom_sum_sub_eval_one M P
  have hpow_split : (φ (setMaskPoly A)) ^ q = P * φ (setMaskPoly A) := by
    change (φ (setMaskPoly A)) ^ q = (φ (setMaskPoly A)) ^ (q - 1) * φ (setMaskPoly A)
    rw [← pow_succ, Nat.sub_add_cancel hq.one_le]
  have hpow_G : (X ^ M - 1 : Polynomial (ZMod q)) ∣
      (φ (setMaskPoly A)) ^ q * φ (setMaskPoly B) - G := by
    have hadd := dvd_add (dvd_mul_of_dvd_right hφ_til P) hPG_mod
    have hring : P * (φ (setMaskPoly A) * φ (setMaskPoly B) - G) + (P * G - G) =
        (φ (setMaskPoly A)) ^ q * φ (setMaskPoly B) - G := by
      rw [hpow_split]; ring
    rwa [hring] at hadd
  have hdiff_mod : (X ^ M - 1 : Polynomial (ZMod q)) ∣
      φ (maskPoly (weightConv w (setWeight B))) - G := by
    have hsub := dvd_sub hpow_G hφ_conv
    have hring : ((φ (setMaskPoly A)) ^ q * φ (setMaskPoly B) - G) -
        ((φ (setMaskPoly A)) ^ q * φ (setMaskPoly B) -
          φ (maskPoly (weightConv w (setWeight B)))) =
        φ (maskPoly (weightConv w (setWeight B))) - G := by
      ring
    rwa [hring] at hsub
  have hdiff_zero : φ (maskPoly (weightConv w (setWeight B))) - G = 0 := by
    by_contra hne
    have hdeg_lt : (φ (maskPoly (weightConv w (setWeight B))) - G).natDegree < M := by
      by_contra hle
      have hk : M ≤ (φ (maskPoly (weightConv w (setWeight B))) - G).natDegree := not_lt.mp hle
      have hcoeff0 : (φ (maskPoly (weightConv w (setWeight B))) - G).coeff
          (φ (maskPoly (weightConv w (setWeight B))) - G).natDegree = 0 := by
        rw [coeff_sub]
        have h1 : (φ (maskPoly (weightConv w (setWeight B)))).coeff
            (φ (maskPoly (weightConv w (setWeight B))) - G).natDegree = 0 := by
          change (Polynomial.map (Int.castRingHom (ZMod q))
            (maskPoly (weightConv w (setWeight B)))).coeff _ = 0
          rw [coeff_map, coeff_maskPoly_of_le _ hk, map_zero]
        have h2 : G.coeff (φ (maskPoly (weightConv w (setWeight B))) - G).natDegree = 0 := by
          simp only [G, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
          exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hk)
        rw [h1, h2, sub_self]
      exact leadingCoeff_ne_zero.mpr hne hcoeff0
    have hdeg_XM : (X ^ M - 1 : Polynomial (ZMod q)).natDegree = M := by
      simpa using natDegree_X_pow_sub_C (n := M) (a := (1 : ZMod q))
    have hdeg_le := natDegree_le_of_dvd hdiff_mod hne
    lia
  intro y
  have heq := sub_eq_zero.mp hdiff_zero
  have hc := congrArg (fun Q : Polynomial (ZMod q) ↦ Q.coeff y.val) heq
  have h1 : (φ (maskPoly (weightConv w (setWeight B)))).coeff y.val =
      (weightConv w (setWeight B) y : ZMod q) := by
    change (Polynomial.map (Int.castRingHom (ZMod q))
      (maskPoly (weightConv w (setWeight B)))).coeff y.val = _
    rw [coeff_map, coeff_maskPoly_val]
    rfl
  have h2 : G.coeff y.val = 1 := by
    simp only [G, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    exact ite_eq_left_iff.mpr fun hge ↦ absurd (val_lt y) hge
  rwa [h1, h2] at hc

private lemma tijdeman_prime_step [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    Set.InjOn (fun a : ZMod M ↦ (q : ZMod M) * a) A ∧ IsTiling (dilateSetNat q A) B := by
  have : Fact q.Prime := ⟨hq⟩
  let w : ZMod M → ℤ := fun z ↦ ((A.filter fun a ↦ (q : ZMod M) * a = z).card : ℤ)
  have hw_nonneg : ∀ z : ZMod M, 0 ≤ w z := fun _ ↦ Nat.cast_nonneg _
  have hw_sum : ∑ z : ZMod M, w z = (A.card : ℤ) := by
    have hnat : ∑ z : ZMod M, (A.filter fun a ↦ (q : ZMod M) * a = z).card = A.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ
        (fun a : ZMod M ↦ (q : ZMod M) * a)
    simpa [w] using congrArg (Nat.cast : ℕ → ℤ) hnat
  have hconv_mod_q := tijdeman_prime_conv_mod_q h hq hqA
  have hconv_ge_one : ∀ y : ZMod M, (1 : ℤ) ≤ weightConv w (setWeight B) y := by
    intro y
    have hnonneg : 0 ≤ weightConv w (setWeight B) y := by
      rw [weightConv_apply]
      refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_nonneg _) ?_
      rw [setWeight_apply]
      split_ifs <;> norm_num
    have hne0 : weightConv w (setWeight B) y ≠ 0 := by
      intro h0
      have h10 : (1 : ZMod q) = 0 := by
        rw [← hconv_mod_q y]
        change ((weightConv w (setWeight B) y : ℤ) : ZMod q) = 0
        rw [h0, Int.cast_zero]
      exact one_ne_zero h10
    lia
  have hconv_sum : ∑ y : ZMod M, weightConv w (setWeight B) y = ∑ _y : ZMod M, (1 : ℤ) := by
    calc ∑ y : ZMod M, weightConv w (setWeight B) y
        = ∑ y : ZMod M, ∑ b : ZMod M, w (y - b) * setWeight B b := by simp_rw [weightConv_apply]
      _ = ∑ b : ZMod M, ∑ y : ZMod M, w (y - b) * setWeight B b := Finset.sum_comm
      _ = ∑ b : ZMod M, (∑ x : ZMod M, w x) * setWeight B b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_equiv (Equiv.subRight b) (by simp) fun _ _ ↦ rfl
      _ = (∑ x : ZMod M, w x) * ∑ b : ZMod M, setWeight B b := by rw [← Finset.mul_sum]
      _ = (A.card : ℤ) * (B.card : ℤ) := by
          rw [hw_sum]
          congr 1
          simp_rw [setWeight_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, mul_one]
      _ = (M : ℤ) := by exact_mod_cast h.card_mul_card
      _ = ∑ _y : ZMod M, (1 : ℤ) := by simp [ZMod.card]
  have hconv_eq_one : ∀ y : ZMod M, weightConv w (setWeight B) y = 1 := fun y ↦
    ((Finset.sum_eq_sum_iff_of_le (fun z _ ↦ hconv_ge_one z)).mp hconv_sum.symm y
      (Finset.mem_univ y)).symm
  obtain ⟨b₀, hb₀⟩ := h.nonempty_right
  have hw_le_one : ∀ z : ZMod M, w z ≤ 1 := by
    intro z
    calc w z = w ((z + b₀) - b₀) * setWeight B b₀ := by simp [hb₀]
      _ ≤ ∑ b : ZMod M, w ((z + b₀) - b) * setWeight B b := by
          refine Finset.single_le_sum (f := fun b ↦ w ((z + b₀) - b) * setWeight B b) ?_
            (Finset.mem_univ b₀)
          intro b _
          refine mul_nonneg (hw_nonneg _) ?_
          rw [setWeight_apply]
          split_ifs <;> norm_num
      _ = weightConv w (setWeight B) (z + b₀) := (weightConv_apply w (setWeight B) (z + b₀)).symm
      _ = 1 := hconv_eq_one (z + b₀)
  have hinj : Set.InjOn (fun a : ZMod M ↦ (q : ZMod M) * a) A := by
    intro a₁ ha₁ a₂ ha₂ heq
    set z := (q : ZMod M) * a₁
    have hcard_le : (A.filter fun a ↦ (q : ZMod M) * a = z).card ≤ 1 := by
      have hz := hw_le_one z
      dsimp only [w] at hz
      exact_mod_cast hz
    exact Finset.card_le_one.mp hcard_le a₁ (Finset.mem_filter.mpr ⟨ha₁, rfl⟩)
      a₂ (Finset.mem_filter.mpr ⟨ha₂, heq.symm⟩)
  have hw_eq : w = setWeight (dilateSetNat q A) := by
    ext z
    rw [setWeight_apply]
    by_cases hz : z ∈ dilateSetNat q A
    · rw [ite_eq_left_iff.mpr fun hnz ↦ absurd hz hnz]
      rcases mem_dilateSetNat_iff.mp hz with ⟨a, ha, rfl⟩
      have hge1 : 1 ≤ (A.filter fun a' ↦ (q : ZMod M) * a' = (q : ZMod M) * a).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hle1 : (A.filter fun a' ↦ (q : ZMod M) * a' = (q : ZMod M) * a).card ≤ 1 := by
        have hz' := hw_le_one ((q : ZMod M) * a)
        dsimp only [w] at hz'
        exact_mod_cast hz'
      have h1 : (A.filter fun a' ↦ (q : ZMod M) * a' = (q : ZMod M) * a).card = 1 := by lia
      dsimp only [w]
      exact_mod_cast h1
    · rw [ite_eq_right_iff.mpr fun hmz ↦ absurd hmz hz]
      have hemp : (A.filter fun a ↦ (q : ZMod M) * a = z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha heq
        exact hz (mem_dilateSetNat_iff.mpr ⟨a, ha, heq⟩)
      simp [w, hemp]
  refine ⟨hinj, ?_⟩
  rw [isTiling_iff_weightConv_setWeight, ← hw_eq]
  ext y
  exact hconv_eq_one y

private lemma tijdeman_nat_aux [NeZero M] :
    ∀ r : ℕ, ∀ {A B : Finset (ZMod M)}, IsTiling A B → Nat.Coprime r A.card →
      Set.InjOn (fun a : ZMod M ↦ (r : ZMod M) * a) A ∧ IsTiling (dilateSetNat r A) B := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A B h hcop
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hcard1 : A.card = 1 := by simpa using hcop
      obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hdil : dilateSetNat 0 ({a₀} : Finset (ZMod M)) = (-a₀) +ᵥ ({a₀} : Finset (ZMod M)) := by
        ext x; simp [eq_comm]
      refine ⟨fun a₁ ha₁ a₂ ha₂ _ ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha₁ ha₂
        exact ha₁.trans ha₂.symm, ?_⟩
      rw [hdil]
      exact h.vadd_left (-a₀)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with rfl | hr_gt1
      · refine ⟨fun a₁ _ a₂ _ heq ↦ by simpa using heq, ?_⟩
        simpa using h
      · set q := r.minFac
        have hq : q.Prime := Nat.minFac_prime hr_gt1.ne'
        have hq_dvd : q ∣ r := Nat.minFac_dvd r
        have hlt : r / q < r := Nat.div_lt_self hr_pos hq.one_lt
        have hcop_div : Nat.Coprime (r / q) A.card :=
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hq_dvd)
        have hndvd_q : ¬ q ∣ A.card := fun hdiv ↦
          hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hq_dvd hdiv)
        obtain ⟨hinj1, htil1⟩ := ih (r / q) hlt h hcop_div
        have hcard1 : (dilateSetNat (r / q) A).card = A.card :=
          Finset.card_image_of_injOn hinj1
        have hndvd_q1 : ¬ q ∣ (dilateSetNat (r / q) A).card := hcard1 ▸ hndvd_q
        obtain ⟨hinj2, htil2⟩ := tijdeman_prime_step htil1 hq hndvd_q1
        have hr_eq : r = q * (r / q) := (Nat.mul_div_cancel' hq_dvd).symm
        have hdil_eq : dilateSetNat r A = dilateSetNat q (dilateSetNat (r / q) A) := by
          conv_lhs => rw [hr_eq]
          exact dilateSetNat_mul q (r / q) A
        refine ⟨?_, hdil_eq ▸ htil2⟩
        intro a₁ ha₁ a₂ ha₂ heq
        have heq' : (q : ZMod M) * ((r / q : ℕ) * a₁) = (q : ZMod M) * ((r / q : ℕ) * a₂) := by
          have hcast : (r : ZMod M) = (q : ZMod M) * ((r / q : ℕ) : ZMod M) := by
            conv_lhs => rw [hr_eq]; rw [Nat.cast_mul]
          simpa [hcast, mul_assoc] using heq
        have hmid := hinj2 (mem_dilateSetNat_iff.mpr ⟨a₁, ha₁, rfl⟩)
          (mem_dilateSetNat_iff.mpr ⟨a₂, ha₂, rfl⟩) heq'
        exact hinj1 ha₁ ha₂ hmid

/-- Tijdeman's dilation theorem (natural-number injectivity): if $A \oplus B =
\mathbb{Z}/M\mathbb{Z}$ and $\gcd(r, |A|) = 1$, then multiplication by $r$ is injective on $A$. -/
theorem IsTiling.injOn_dilateSetNat_left [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℕ} (hr : Nat.Coprime r A.card) :
    Set.InjOn (fun a : ZMod M ↦ (r : ZMod M) * a) A :=
  (tijdeman_nat_aux r h hr).1

/-- Tijdeman's dilation theorem (natural-number cardinality): if $A \oplus B =
\mathbb{Z}/M\mathbb{Z}$ and $\gcd(r, |A|) = 1$, then $|r \cdot A| = |A|$. -/
theorem IsTiling.card_dilateSetNat [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℕ} (hr : Nat.Coprime r A.card) :
    (dilateSetNat r A).card = A.card :=
  Finset.card_image_of_injOn (h.injOn_dilateSetNat_left hr)

/-- Tijdeman's dilation theorem (natural-number left dilation): if $A \oplus B =
\mathbb{Z}/M\mathbb{Z}$ and $\gcd(r, |A|) = 1$, then $(r \cdot A) \oplus B =
\mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.dilateSetNat_left [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℕ} (hr : Nat.Coprime r A.card) :
    IsTiling (dilateSetNat r A) B :=
  (tijdeman_nat_aux r h hr).2

/-- Tijdeman's dilation theorem (natural-number right dilation): if $A \oplus B =
\mathbb{Z}/M\mathbb{Z}$ and $\gcd(r, |B|) = 1$, then $A \oplus (r \cdot B) =
\mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.dilateSetNat_right [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℕ} (hr : Nat.Coprime r B.card) :
    IsTiling A (dilateSetNat r B) :=
  (h.symm.dilateSetNat_left hr).symm

private lemma exists_nat_mod_eq_and_coprime [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℤ} (hr : IsCoprime r (A.card : ℤ)) :
    ∃ r' : ℕ, (r' : ZMod M) = (r : ZMod M) ∧ Nat.Coprime r' A.card := by
  have hMpos : (0 : ℤ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hmod_nonneg : 0 ≤ r % (M : ℤ) := Int.emod_nonneg r hMpos.ne'
  set r' : ℕ := (r % (M : ℤ)).toNat
  have hr'_cast : (r' : ℤ) = r % (M : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  refine ⟨r', ?_, ?_⟩
  · have hcast : ((r' : ℤ) : ZMod M) = (r : ZMod M) := by
      rw [hr'_cast, ZMod.intCast_mod]
    simpa using hcast
  · rw [← Nat.isCoprime_iff_coprime]
    obtain ⟨u, v, huv⟩ := hr
    have hM_mul : (M : ℤ) = (A.card : ℤ) * (B.card : ℤ) := by exact_mod_cast h.card_mul_card.symm
    have hdiv : r = (M : ℤ) * (r / (M : ℤ)) + (r' : ℤ) := by
      rw [hr'_cast]; exact (Int.mul_ediv_add_emod r (M : ℤ)).symm
    refine ⟨u, u * ((B.card : ℤ) * (r / (M : ℤ))) + v, ?_⟩
    calc u * (r' : ℤ) + (u * ((B.card : ℤ) * (r / (M : ℤ))) + v) * (A.card : ℤ)
        = u * ((A.card : ℤ) * (B.card : ℤ) * (r / (M : ℤ)) + (r' : ℤ)) + v * (A.card : ℤ) := by
            ring
      _ = u * r + v * (A.card : ℤ) := by rw [← hM_mul, ← hdiv]
      _ = 1 := huv

/-- Tijdeman's dilation theorem (injectivity): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and
$r \in \mathbb{Z}$ is coprime to $|A|$, then multiplication by $r$ is injective on $A$. -/
theorem IsTiling.injOn_dilateSet_left [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℤ} (hr : IsCoprime r (A.card : ℤ)) :
    Set.InjOn (fun a : ZMod M ↦ (r : ZMod M) * a) A := by
  obtain ⟨r', hr'_mod, hr'_cop⟩ := exists_nat_mod_eq_and_coprime h hr
  simpa [hr'_mod] using h.injOn_dilateSetNat_left hr'_cop

/-- Tijdeman's dilation theorem (cardinality): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and
$r \in \mathbb{Z}$ is coprime to $|A|$, then $|r \cdot A| = |A|$. -/
theorem IsTiling.card_dilateSet [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℤ} (hr : IsCoprime r (A.card : ℤ)) :
    (dilateSet r A).card = A.card :=
  Finset.card_image_of_injOn (h.injOn_dilateSet_left hr)

/-- Tijdeman's dilation theorem (left dilation): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and
$r \in \mathbb{Z}$ is coprime to $|A|$, then $(r \cdot A) \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.dilateSet_left [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℤ} (hr : IsCoprime r (A.card : ℤ)) :
    IsTiling (dilateSet r A) B := by
  obtain ⟨r', hr'_mod, hr'_cop⟩ := exists_nat_mod_eq_and_coprime h hr
  have hcast : (r : ZMod M) = ((r' : ℤ) : ZMod M) := by simpa using hr'_mod.symm
  rw [dilateSet_congr_mod hcast, dilateSet_natCast]
  exact h.dilateSetNat_left hr'_cop

/-- Tijdeman's dilation theorem (right dilation): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and
$r \in \mathbb{Z}$ is coprime to $|B|$, then $A \oplus (r \cdot B) = \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.dilateSet_right [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {r : ℤ} (hr : IsCoprime r (B.card : ℤ)) :
    IsTiling A (dilateSet r B) :=
  (h.symm.dilateSet_left hr).symm

/-- For a cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and a prime $q \nmid |A|$,
$A(X^q) \equiv (q \cdot A)(X) \pmod{X^M - 1}$ in $\mathbb{Z}[X]$. -/
theorem IsTiling.X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSet_prime [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    (X ^ M - 1 : Polynomial ℤ) ∣
      (setMaskPoly A).comp (X ^ q) - setMaskPoly (dilateSet (q : ℤ) A) := by
  rw [dilateSet_natCast]
  exact X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat
    (h.injOn_dilateSetNat_left (hq.coprime_iff_not_dvd.mpr hqA))

private lemma not_dvd_of_mem_primePowCyclotomicDivisors_of_not_dvd_card [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {q s : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card)
    (hs : s ∈ primePowCyclotomicDivisors A) : ¬ q ∣ s := by
  intro hqs
  have hT1 := satisfiesT1_iff_nat.mp h.satisfiesT1_left
  have hsP : IsPrimePow s := (mem_primePowCyclotomicDivisors_iff.mp hs).2.1
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
  have hqp : p = q := (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqs)
  subst hqp
  have hmin : (p ^ k).minFac = p := hp.pow_minFac hk.ne'
  have hdvd : p ∣ A.card := by
    rw [hT1, ← hmin]
    exact Finset.dvd_prod_of_mem (fun t ↦ t.minFac) hs
  exact hqA hdvd

private lemma cyclotomic_dvd_setMaskPoly_dilateSetNat_prime_iff [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {q s : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card)
    (hsM : s ∣ M) (hqs : ¬ q ∣ s) :
    Polynomial.cyclotomic s ℤ ∣ setMaskPoly (dilateSetNat q A) ↔
      Polynomial.cyclotomic s ℤ ∣ setMaskPoly A := by
  have hdvd_XM : Polynomial.cyclotomic s ℤ ∣ X ^ M - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hsM, NeZero.ne M⟩)
  have hdiff : Polynomial.cyclotomic s ℤ ∣
      (setMaskPoly A).comp (X ^ q) - setMaskPoly (dilateSetNat q A) :=
    hdvd_XM.trans (X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat
      (h.injOn_dilateSetNat_left (hq.coprime_iff_not_dvd.mpr hqA)))
  have hiff_comp : Polynomial.cyclotomic s ℤ ∣ setMaskPoly (dilateSetNat q A) ↔
      Polynomial.cyclotomic s ℤ ∣ (setMaskPoly A).comp (X ^ q) :=
    ⟨fun hd ↦ by simpa using dvd_add hdiff hd, fun hd ↦ by simpa using dvd_sub hd hdiff⟩
  exact hiff_comp.trans (Polynomial.cyclotomic_dvd_comp_X_pow_iff_of_not_dvd hq hqs _)

/-- Dilating a cyclic tile $A$ by a prime $q \nmid |A|$ preserves its prime-power cyclotomic
divisor set $S_A$. -/
theorem IsTiling.primePowCyclotomicDivisors_dilateSetNat_prime [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    primePowCyclotomicDivisors (dilateSetNat q A) = primePowCyclotomicDivisors A := by
  have hcop : Nat.Coprime q A.card := hq.coprime_iff_not_dvd.mpr hqA
  have htil_q : IsTiling (dilateSetNat q A) B := h.dilateSetNat_left hcop
  have hcard_q : (dilateSetNat q A).card = A.card := h.card_dilateSetNat hcop
  ext s
  by_cases hqs : q ∣ s
  · have h1 : s ∉ primePowCyclotomicDivisors (dilateSetNat q A) := fun hs ↦
      not_dvd_of_mem_primePowCyclotomicDivisors_of_not_dvd_card htil_q hq (hcard_q ▸ hqA) hs hqs
    have h2 : s ∉ primePowCyclotomicDivisors A := fun hs ↦
      not_dvd_of_mem_primePowCyclotomicDivisors_of_not_dvd_card h hq hqA hs hqs
    exact iff_of_false h1 h2
  · simp only [mem_primePowCyclotomicDivisors_iff]
    exact and_congr_right fun hsM ↦ and_congr_right fun _ ↦
      cyclotomic_dvd_setMaskPoly_dilateSetNat_prime_iff h hq hqA hsM hqs

/-- Integer-cast variant: dilating a cyclic tile $A$ by a prime $q \nmid |A|$ preserves $S_A$. -/
theorem IsTiling.primePowCyclotomicDivisors_dilateSet_prime [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    primePowCyclotomicDivisors (dilateSet (q : ℤ) A) = primePowCyclotomicDivisors A := by
  rw [dilateSet_natCast]
  exact h.primePowCyclotomicDivisors_dilateSetNat_prime hq hqA

/-- Invariance of condition `(T2)` under coprime prime dilation (natural-number form): if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and $q$ is a prime not dividing $|A|$, then
$q \cdot A$ satisfies `(T2)` if and only if $A$ satisfies `(T2)`. -/
theorem IsTiling.satisfiesT2_dilateSetNat_prime_iff [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    SatisfiesT2 (dilateSetNat q A) ↔ SatisfiesT2 A := by
  rw [satisfiesT2_iff, satisfiesT2_iff, h.primePowCyclotomicDivisors_dilateSetNat_prime hq hqA]
  refine forall_congr' fun S ↦ imp_congr_right fun hS ↦ imp_congr_right fun hcop ↦
    imp_congr_right fun _ ↦ ?_
  have hprod_M : (∏ s ∈ S, s) ∣ M :=
    prod_dvd_of_pairwise_coprime hcop fun s hs ↦
      (mem_primePowCyclotomicDivisors_iff.mp (hS hs)).1
  have hnot_dvd : ¬ q ∣ ∏ s ∈ S, s :=
    hq.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun s hs ↦
      hq.coprime_iff_not_dvd.mpr
        (not_dvd_of_mem_primePowCyclotomicDivisors_of_not_dvd_card h hq hqA (hS hs)))
  exact cyclotomic_dvd_setMaskPoly_dilateSetNat_prime_iff h hq hqA hprod_M hnot_dvd

/-- Invariance of condition `(T2)` under coprime prime dilation (integer form): if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and $q$ is a prime not dividing $|A|$, then
$(q : \mathbb{Z}) \cdot A$ satisfies `(T2)` if and only if $A$ satisfies `(T2)`. -/
theorem IsTiling.satisfiesT2_dilateSet_prime_iff [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A.card) :
    SatisfiesT2 (dilateSet (q : ℤ) A) ↔ SatisfiesT2 A := by
  rw [dilateSet_natCast]
  exact h.satisfiesT2_dilateSetNat_prime_iff hq hqA

end TijdemanDilation

section Witnesses

/-- Concrete `[Nontrivial]` witness on `ZMod 12`: $A = \{0, 2\}$ and $B = \{0, 1, 4, 5, 8, 9\}$
tile `ZMod 12`, dilating $A$ by $r = 3$ produces a distinct tile $3 \cdot A = \{0, 6\} \ne A$
preserving `IsTiling` and `SatisfiesT2`, and subgroup reduction at $p = 2$ produces coset tilings
of `ZMod 6`. -/
theorem exists_dilateSet_isTiling_and_ne_zmod_twelve :
    ∃ A B : Finset (ZMod 12),
      IsTiling A B ∧ A ⊆ grid 0 2 ∧ dilateSet 3 A ≠ A ∧
      (dilateSet 3 A).card = A.card ∧ IsTiling (dilateSet 3 A) B ∧
      (SatisfiesT2 (dilateSet 3 A) ↔ SatisfiesT2 A) ∧
      ∀ ν < 2, IsTiling (subgroupContract 2 A) (cosetSlice 2 ν B) := by
  let A : Finset (ZMod 12) := {0, 2}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have htil : IsTiling A B := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide
  have hA_grid : A ⊆ grid 0 2 := by
    intro x hx
    have hx' : x = 0 ∨ x = 2 := by simpa [A] using hx
    rcases hx' with rfl | rfl
    · exact mem_grid_iff.mpr ⟨0, by simp⟩
    · exact mem_grid_iff.mpr ⟨1, by simp⟩
  have hne : dilateSet 3 A ≠ A := by decide
  have hcop : IsCoprime (3 : ℤ) (A.card : ℤ) := by
    have hc : A.card = 2 := by decide
    rw [hc]
    exact ⟨1, -1, by norm_num⟩
  have hndvd : ¬ 3 ∣ A.card := by decide
  refine ⟨A, B, htil, hA_grid, hne, htil.card_dilateSet hcop, htil.dilateSet_left hcop,
    htil.satisfiesT2_dilateSet_prime_iff Nat.prime_three hndvd,
    fun ν hν ↦ htil.cosetSlice_of_subset_grid Nat.prime_two ⟨6, rfl⟩ hA_grid hν⟩

/-- Concrete `[Nontrivial]` sharpness witness for Tijdeman's dilation theorem on `ZMod 12`:
for the tiling $A = \{0, 2\}$, $B = \{0, 1, 4, 5, 8, 9\}$ of `ZMod 12`, the non-coprime dilation
$r = 2$ preserves cardinality ($|2 \cdot A| = |A| = 2$) yet fails `IsTiling (dilateSet 2 A) B`. -/
theorem exists_dilateSet_not_isTiling_of_not_coprime_zmod_twelve :
    ∃ A B : Finset (ZMod 12),
      IsTiling A B ∧ ¬ IsCoprime (2 : ℤ) (A.card : ℤ) ∧
      (dilateSet 2 A).card = A.card ∧ ¬ IsTiling (dilateSet 2 A) B := by
  let A : Finset (ZMod 12) := {0, 2}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have htil : IsTiling A B := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide
  have hncop : ¬ IsCoprime (2 : ℤ) (A.card : ℤ) := by
    have hc : A.card = 2 := by decide
    rw [hc]
    rintro ⟨u, v, huv⟩
    lia
  have hcard : (dilateSet 2 A).card = A.card := by decide
  have hnot : ¬ IsTiling (dilateSet 2 A) B := by
    rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide
  exact ⟨A, B, htil, hncop, hcard, hnot⟩

end Witnesses

end ZMod
