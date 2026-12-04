module

public import PaperLib.RingTheory.RootsOfUnity.VanishingSum

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Prime-Power Denominator Sharing in Vanishing Root-of-Unity Sums

This module develops modular cyclotomic non-divisibility, prime divisibility of integer
coefficients in vanishing sums of roots of unity, least-common-multiple $p$-adic cofactor
valuations, and the resulting prime-power denominator-sharing theorems over characteristic-zero
fields and $\mathbb{C}$:

1. **Modular cyclotomic non-divisibility and primitive-root nonvanishing**: if $H \in \mathbb{Z}[X]$
   is monic of positive degree and a prime $q$ does not divide $B_0 \in \mathbb{Z}$, then reduction
   modulo $q$ forces $H \nmid B_0 + q Q$ in $\mathbb{Z}[X]$
   (`Polynomial.Monic.not_dvd_C_add_C_mul_of_prime_not_dvd`). In particular,
   $\Phi_g \nmid B_0 + q Q$ for $g > 0$
   (`Polynomial.not_cyclotomic_dvd_C_add_C_mul_of_prime_not_dvd`), and
   $B_0 + q Q(\varepsilon) \ne 0$ for any primitive $g$-th root of unity $\varepsilon$ in a
   characteristic-zero domain (`IsPrimitiveRoot.aeval_C_add_C_mul_ne_zero`,
   `IsPrimitiveRoot.dvd_of_aeval_C_add_C_mul_eq_zero`, `Complex.aeval_exp_C_add_C_mul_ne_zero`).
2. **Prime divisibility of coefficients in vanishing integer root-of-unity combinations**: if
   $B_0 + \sum_{n \in s} B_n \varepsilon^{\gamma_n} = 0$ with $q \mid B_n$ for all $n \in s$, then
   $q \mid B_0$ (`IsPrimitiveRoot.dvd_of_add_sum_intCast_mul_pow_eq_zero`). By cyclic generation of
   $g$-th roots of unity (`rootsOfUnity.exists_isPrimitiveRoot_dvd_of_pow_eq_one`), the same prime
   divisibility conclusion holds for any vanishing combination $\sum_{n \in s} B_n a_n = 0$ with
   $a_n^g = 1$ and $q \mid B_n$ for $n \ne k$
   (`IsPrimitiveRoot.dvd_coeff_of_sum_intCast_mul_pow_eq_zero`,
   `Complex.dvd_coeff_of_sum_intCast_mul_pow_eq_zero`).
3. **Least-common-multiple cofactors and prime-adic valuations**: positivity and exact division
   identities for $B = \mathrm{lcm}_{n \in s}\,e_n$ (`Nat.finset_lcm_pos`,
   `Nat.finset_lcm_div_mul_cancel`), prime-adic valuation monotonicity and equality at a maximizer
   (`Nat.padicValNat_finset_lcm_le`, `Nat.padicValNat_finset_lcm_eq_of_forall_le`,
   `Nat.padicValNat_finset_lcm_div_add`), non-divisibility $q \nmid B / e_k$ at a $v_q$-maximum
   (`Nat.not_dvd_finset_lcm_div_of_forall_padicValNat_le`), and divisibility $q \mid B / e_n$ below
   a maximum (`Nat.dvd_finset_lcm_div_of_padicValNat_lt`).
4. **Prime-power denominator sharing**: whenever $\sum_{n \in s} a_n / e_n = 0$ in a
   characteristic-zero field with positive integers $e_n$ and roots of unity $a_n$, any index
   $k \in s$ maximizing $v_q(e_n)$ is matched by another $k' \in s \setminus \{k\}$ with
   $v_q(e_{k'}) = v_q(e_k)$, and every prime power $q^l \mid e_k$ also divides some $e_{k'}$ with
   $k' \ne k$ (`IsPrimitiveRoot.exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero`,
   `IsPrimitiveRoot.exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero`,
   `IsPrimitiveRoot.exists_ne_prime_pow_dvd_of_forall_exists_pow_eq_one_of_sum_div_natCast_eq_zero`,
   and `Complex` specializations), accompanied by positive and sharpness witnesses.

## Main declarations

- `Polynomial.Monic.not_dvd_C_add_C_mul_of_prime_not_dvd`,
  `Polynomial.not_cyclotomic_dvd_C_add_C_mul_of_prime_not_dvd`,
  `IsPrimitiveRoot.aeval_C_add_C_mul_ne_zero`, `IsPrimitiveRoot.dvd_of_aeval_C_add_C_mul_eq_zero`,
  `Complex.aeval_exp_C_add_C_mul_ne_zero`: modular cyclotomic non-divisibility and nonvanishing.
- `IsPrimitiveRoot.dvd_of_add_sum_intCast_mul_pow_eq_zero`,
  `IsPrimitiveRoot.dvd_coeff_of_sum_intCast_mul_pow_eq_zero`,
  `Complex.dvd_coeff_of_sum_intCast_mul_pow_eq_zero`: prime divisibility of coefficients in
  vanishing integer combinations of roots of unity.
- `Nat.finset_lcm_pos`, `Nat.finset_lcm_div_mul_cancel`, `Nat.padicValNat_finset_lcm_le`,
  `Nat.padicValNat_finset_lcm_eq_of_forall_le`, `Nat.padicValNat_finset_lcm_div_add`,
  `Nat.not_dvd_finset_lcm_div_of_forall_padicValNat_le`,
  `Nat.dvd_finset_lcm_div_of_padicValNat_lt`: cofactor $p$-adic valuation helpers.
- `IsPrimitiveRoot.exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero`,
  `IsPrimitiveRoot.exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero`,
  `IsPrimitiveRoot.exists_ne_prime_pow_dvd_of_forall_exists_pow_eq_one_of_sum_div_natCast_eq_zero`,
  `Complex.exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero`,
  `Complex.exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero`,
  `Complex.exists_ne_prime_pow_dvd_of_forall_exists_pow_eq_one_of_sum_div_natCast_eq_zero`:
  prime-power denominator-sharing theorems.
-/

@[expose] public section

open scoped Polynomial

section ModularCyclotomicNonvanishing

namespace Polynomial

/-- If $H \in \mathbb{Z}[X]$ is monic of positive degree and a prime $q$ does not divide
$B_0 \in \mathbb{Z}$, then $H$ cannot divide $B_0 + q Q$ in $\mathbb{Z}[X]$ for any
$Q \in \mathbb{Z}[X]$. -/
theorem Monic.not_dvd_C_add_C_mul_of_prime_not_dvd {H : ℤ[X]} (hH : H.Monic)
    (hdeg : 0 < H.natDegree) {q : ℕ} (hq : q.Prime) {B₀ : ℤ} (hqB : ¬ (q : ℤ) ∣ B₀)
    (Q : ℤ[X]) : ¬ H ∣ C B₀ + C (q : ℤ) * Q := by
  intro hdvd
  let f : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hnt : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne_one
  have hB₀ : (B₀ : ZMod q) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B₀ q).not.mpr hqB
  have hq0 : f (q : ℤ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) q).mpr dvd_rfl
  have hmap_lhs : Polynomial.map f (C B₀ + C (q : ℤ) * Q) = C (B₀ : ZMod q) := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hq0,
      map_zero, zero_mul, add_zero]
    rfl
  have hdvd_mod : H.map f ∣ C (B₀ : ZMod q) := hmap_lhs ▸ Polynomial.map_dvd f hdvd
  have hlt : (C (B₀ : ZMod q)).natDegree < (H.map f).natDegree := by
    rw [natDegree_C, hH.natDegree_map f]
    exact hdeg
  exact (hH.map f).not_dvd_of_natDegree_lt (C_ne_zero.mpr hB₀) hlt hdvd_mod

/-- For $g > 0$, a prime $q$, and $B_0 \in \mathbb{Z}$ with $q \nmid B_0$, the $g$-th cyclotomic
polynomial $\Phi_g \in \mathbb{Z}[X]$ never divides $B_0 + q Q$ in $\mathbb{Z}[X]$. -/
theorem not_cyclotomic_dvd_C_add_C_mul_of_prime_not_dvd {g q : ℕ} (hg : 0 < g) (hq : q.Prime)
    {B₀ : ℤ} (hqB : ¬ (q : ℤ) ∣ B₀) (Q : ℤ[X]) :
    ¬ cyclotomic g ℤ ∣ C B₀ + C (q : ℤ) * Q := by
  have hdeg : 0 < (cyclotomic g ℤ).natDegree := by
    rw [natDegree_cyclotomic g ℤ]
    exact Nat.totient_pos.mpr hg
  exact (cyclotomic.monic g ℤ).not_dvd_C_add_C_mul_of_prime_not_dvd hdeg hq hqB Q

end Polynomial

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- For a primitive $g$-th root of unity $\varepsilon$ ($g > 0$) in a characteristic-zero integral
domain $R$, a prime $q$, and an integer $B_0$ with $q \nmid B_0$, $B_0 + q Q(\varepsilon) \ne 0$
for every $Q \in \mathbb{Z}[X]$. -/
theorem aeval_C_add_C_mul_ne_zero {g q : ℕ} {ε : R} (hε : IsPrimitiveRoot ε g) (hg : 0 < g)
    (hq : q.Prime) {B₀ : ℤ} (hqB : ¬ (q : ℤ) ∣ B₀) (Q : ℤ[X]) :
    Polynomial.aeval ε (Polynomial.C B₀ + Polynomial.C (q : ℤ) * Q) ≠ 0 := by
  intro hzero
  rw [hε.aeval_eq_zero_iff_cyclotomic_int_dvd hg.ne'] at hzero
  exact Polynomial.not_cyclotomic_dvd_C_add_C_mul_of_prime_not_dvd hg hq hqB Q hzero

/-- Contrapositive modular criterion: if $\varepsilon$ is a primitive $g$-th root of unity ($g > 0$)
in a characteristic-zero integral domain $R$, $q$ is prime, and $B_0 + q Q(\varepsilon) = 0$ for
some $Q \in \mathbb{Z}[X]$, then $q \mid B_0$. -/
theorem dvd_of_aeval_C_add_C_mul_eq_zero {g q : ℕ} {ε : R} (hε : IsPrimitiveRoot ε g)
    (hg : 0 < g) (hq : q.Prime) {B₀ : ℤ} (Q : ℤ[X])
    (hzero : Polynomial.aeval ε (Polynomial.C B₀ + Polynomial.C (q : ℤ) * Q) = 0) :
    (q : ℤ) ∣ B₀ := by
  by_contra hqB
  exact hε.aeval_C_add_C_mul_ne_zero hg hq hqB Q hzero

end IsPrimitiveRoot

namespace Complex

/-- Complex exponential specialization: for $g > 0$, a prime $q$, and $B_0 \in \mathbb{Z}$ with
$q \nmid B_0$, $(B_0 + q Q)(\exp(2 \pi i / g)) \ne 0$ for every $Q \in \mathbb{Z}[X]$. -/
theorem aeval_exp_C_add_C_mul_ne_zero {g q : ℕ} (hg : 0 < g) (hq : q.Prime) {B₀ : ℤ}
    (hqB : ¬ (q : ℤ) ∣ B₀) (Q : ℤ[X]) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / g))
      (Polynomial.C B₀ + Polynomial.C (q : ℤ) * Q) ≠ 0 :=
  (Complex.isPrimitiveRoot_exp g hg.ne').aeval_C_add_C_mul_ne_zero hg hq hqB Q

end Complex

end ModularCyclotomicNonvanishing

section PrimeDivisibilityOfCoefficients

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- If $\varepsilon$ is a primitive $g$-th root of unity ($g > 0$) in a characteristic-zero integral
domain $R$ and $B_0 + \sum_{n \in s} B_n \varepsilon^{\gamma_n} = 0$ with $q \mid B_n$ for all
$n \in s$ ($q$ prime), then $q \mid B_0$. -/
theorem dvd_of_add_sum_intCast_mul_pow_eq_zero {ι : Type*} {s : Finset ι} {g q : ℕ} {ε : R}
    (hε : IsPrimitiveRoot ε g) (hg : 0 < g) (hq : q.Prime) {B₀ : ℤ} {B : ι → ℤ} {γ : ι → ℕ}
    (hsum : (B₀ : R) + ∑ n ∈ s, (B n : R) * ε ^ γ n = 0)
    (hdiv : ∀ n ∈ s, (q : ℤ) ∣ B n) :
    (q : ℤ) ∣ B₀ := by
  let Q : ℤ[X] := ∑ n ∈ s, Polynomial.C (B n / (q : ℤ)) * Polynomial.X ^ γ n
  refine hε.dvd_of_aeval_C_add_C_mul_eq_zero hg hq Q ?_
  rw [map_add, Polynomial.aeval_C, eq_intCast, map_mul, Polynomial.aeval_C, eq_intCast,
    map_sum, Finset.mul_sum]
  have hcongr : ∑ n ∈ s, ((q : ℤ) : R) *
        Polynomial.aeval ε (Polynomial.C (B n / (q : ℤ)) * Polynomial.X ^ γ n) =
      ∑ n ∈ s, (B n : R) * ε ^ γ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X, ← mul_assoc,
      ← Int.cast_mul, Int.mul_ediv_cancel' (hdiv n hn)]
  rw [hcongr, hsum]

/-- If $\sum_{n \in s} B_n a_n = 0$ in a characteristic-zero integral domain $R$ where $a_n^g = 1$
($g > 0$) for all $n \in s$, $q$ is prime, and $q \mid B_n$ for every $n \in s \setminus \{k\}$
($k \in s$), then $q \mid B_k$. -/
theorem dvd_coeff_of_sum_intCast_mul_pow_eq_zero {ι : Type*} {s : Finset ι} {g : ℕ}
    (hg : 0 < g) {a : ι → R} (ha : ∀ n ∈ s, a n ^ g = 1) {B : ι → ℤ}
    (hsum : ∑ n ∈ s, (B n : R) * a n = 0) {q : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hdiv : ∀ n ∈ s, n ≠ k → (q : ℤ) ∣ B n) :
    (q : ℤ) ∣ B k := by
  classical
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one (ha k hk) hg.ne'
  have hu_pow : u ^ g = 1 :=
    Units.ext (by simp only [Units.val_pow_eq_pow_val, hu, ha k hk, Units.val_one])
  have hinv_pow : ((u⁻¹ : Rˣ) : R) ^ g = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hu_pow, inv_one, Units.val_one]
  have hmul : ∑ n ∈ s, (B n : R) * (a n * ((u⁻¹ : Rˣ) : R)) = 0 := by
    calc
      ∑ n ∈ s, (B n : R) * (a n * ((u⁻¹ : Rˣ) : R)) =
          (∑ n ∈ s, (B n : R) * a n) * ((u⁻¹ : Rˣ) : R) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      _ = 0 := by rw [hsum, zero_mul]
  rw [← Finset.add_sum_erase s (fun n ↦ (B n : R) * (a n * ((u⁻¹ : Rˣ) : R))) hk, ← hu,
    Units.mul_inv, mul_one] at hmul
  obtain ⟨d, hd_ne, _, ζ, hζ, hpow⟩ :=
    rootsOfUnity.exists_isPrimitiveRoot_dvd_of_pow_eq_one (R := R) hg.ne'
  have hpow_all : ∀ n : ι, ∃ i : ℕ, n ∈ s.erase k → ζ ^ i = a n * ((u⁻¹ : Rˣ) : R) := by
    intro n
    by_cases hn : n ∈ s.erase k
    · have hunit_pow : (a n * ((u⁻¹ : Rˣ) : R)) ^ g = 1 := by
        rw [mul_pow, ha n (Finset.mem_erase.mp hn).2, hinv_pow, mul_one]
      obtain ⟨i, _, hi⟩ := hpow (a n * ((u⁻¹ : Rˣ) : R)) hunit_pow
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose γ hγ using hpow_all
  have hcongr : ∑ n ∈ s.erase k, (B n : R) * (a n * ((u⁻¹ : Rˣ) : R)) =
      ∑ n ∈ s.erase k, (B n : R) * ζ ^ γ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hγ n hn]
  rw [hcongr] at hmul
  exact hζ.dvd_of_add_sum_intCast_mul_pow_eq_zero (Nat.pos_of_ne_zero hd_ne) hq hmul
    fun n hn ↦ hdiv n (Finset.mem_erase.mp hn).2 (Finset.mem_erase.mp hn).1

end IsPrimitiveRoot

namespace Complex

/-- Complex specialization of prime coefficient divisibility for vanishing integer linear
combinations of uniform-order roots of unity. -/
theorem dvd_coeff_of_sum_intCast_mul_pow_eq_zero {ι : Type*} {s : Finset ι} {g : ℕ}
    (hg : 0 < g) {a : ι → ℂ} (ha : ∀ n ∈ s, a n ^ g = 1) {B : ι → ℤ}
    (hsum : ∑ n ∈ s, (B n : ℂ) * a n = 0) {q : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hdiv : ∀ n ∈ s, n ≠ k → (q : ℤ) ∣ B n) :
    (q : ℤ) ∣ B k :=
  IsPrimitiveRoot.dvd_coeff_of_sum_intCast_mul_pow_eq_zero hg ha hsum hq hk hdiv

end Complex

end PrimeDivisibilityOfCoefficients

section FinsetLcmPadicValuation

namespace Nat

/-- If $e(n) > 0$ for every $n \in s$, then $\mathrm{lcm}_{n \in s}\,e(n) > 0$. -/
theorem finset_lcm_pos {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) : 0 < s.lcm e :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun n hn ↦ (he n hn).ne')

/-- For every $n \in s$, the cofactor $s.\mathrm{lcm}\,e / e(n)$ satisfies
$(s.\mathrm{lcm}\,e / e(n)) \cdot e(n) = s.\mathrm{lcm}\,e$. -/
theorem finset_lcm_div_mul_cancel {ι : Type*} {s : Finset ι} {e : ι → ℕ} {n : ι}
    (hn : n ∈ s) : (s.lcm e / e n) * e n = s.lcm e :=
  Nat.div_mul_cancel (Finset.dvd_lcm hn)

/-- Monotonicity of $p$-adic valuation into the finite least common multiple: for any $p \in
\mathbb{N}$ and $n \in s$, $v_p(e(n)) \le v_p(s.\mathrm{lcm}\,e)$ whenever all $e$ on $s$ are
positive. -/
theorem padicValNat_finset_lcm_le {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) (p : ℕ) {n : ι} (hn : n ∈ s) :
    padicValNat p (e n) ≤ padicValNat p (s.lcm e) := by
  rw [padicValNat_def, padicValNat_def]
  rcases eq_or_ne p 1 with rfl | hp1
  · simp only [multiplicity_one_left, le_refl]
  · have hfin : FiniteMultiplicity p (s.lcm e) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp1, finset_lcm_pos he⟩
    exact hfin.le_multiplicity_of_le_emultiplicity
      (multiplicity_le_emultiplicity.trans
        (emultiplicity_le_emultiplicity_of_dvd_right (Finset.dvd_lcm hn)))

/-- If $q$ is prime and $k \in s$ maximizes $v_q(e(n))$ over $n \in s$ (with all $e(n) > 0$), then
$v_q(s.\mathrm{lcm}\,e) = v_q(e(k))$. -/
theorem padicValNat_finset_lcm_eq_of_forall_le {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) {q : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hmax : ∀ n ∈ s, padicValNat q (e n) ≤ padicValNat q (e k)) :
    padicValNat q (s.lcm e) = padicValNat q (e k) := by
  have he_ne : ∀ n ∈ s, e n ≠ 0 := fun n hn ↦ (he n hn).ne'
  rw [padicValNat_def, ← Nat.factorization_def (s.lcm e) hq,
    Finset.factorization_lcm he_ne q]
  refine le_antisymm (Finset.sup_le fun n hn ↦ ?_) ?_
  · simpa only [Nat.factorization_def (e n) hq, ← padicValNat_def] using hmax n hn
  · simpa only [Nat.factorization_def (e k) hq, ← padicValNat_def] using
      Finset.le_sup (f := fun n ↦ (e n).factorization q) hk

/-- For any prime $q$, positive values $e$ on $s$, and $n \in s$,
$v_q(s.\mathrm{lcm}\,e / e(n)) + v_q(e(n)) = v_q(s.\mathrm{lcm}\,e)$. -/
theorem padicValNat_finset_lcm_div_add {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) {q : ℕ} (hq : q.Prime) {n : ι} (hn : n ∈ s) :
    padicValNat q (s.lcm e / e n) + padicValNat q (e n) = padicValNat q (s.lcm e) := by
  have hcancel : (s.lcm e / e n) * e n = s.lcm e := finset_lcm_div_mul_cancel (e := e) hn
  have hfin : FiniteMultiplicity q ((s.lcm e / e n) * e n) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, hcancel.symm ▸ finset_lcm_pos he⟩
  rw [padicValNat_def, padicValNat_def, padicValNat_def]
  nth_rw 2 [← hcancel]
  exact (multiplicity_mul hq.prime hfin).symm

/-- At a $q$-adic valuation maximizer $k \in s$ (with $q$ prime and all $e(n) > 0$), $q$ does not
divide the cofactor $s.\mathrm{lcm}\,e / e(k)$. -/
theorem not_dvd_finset_lcm_div_of_forall_padicValNat_le {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) {q : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hmax : ∀ n ∈ s, padicValNat q (e n) ≤ padicValNat q (e k)) :
    ¬ q ∣ s.lcm e / e k := by
  have hadd := padicValNat_finset_lcm_div_add he hq hk
  rw [padicValNat_finset_lcm_eq_of_forall_le he hq hk hmax] at hadd
  have hzero : multiplicity q (s.lcm e / e k) = 0 := by
    rw [← padicValNat_def]
    omega
  have hquot_pos : 0 < s.lcm e / e k :=
    Nat.div_pos (Nat.le_of_dvd (finset_lcm_pos he) (Finset.dvd_lcm hk)) (he k hk)
  have hfin : FiniteMultiplicity q (s.lcm e / e k) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, hquot_pos⟩
  rw [← dvd_iff_multiplicity_pos hfin, hzero]
  exact lt_irrefl 0

/-- If $v_q(e(n)) < v_q(e(k))$ for some $k, n \in s$ (with $q$ prime and all $e$ positive on $s$),
then $q \mid s.\mathrm{lcm}\,e / e(n)$. -/
theorem dvd_finset_lcm_div_of_padicValNat_lt {ι : Type*} {s : Finset ι} {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) {q : ℕ} (hq : q.Prime) {n k : ι} (hn : n ∈ s) (hk : k ∈ s)
    (hlt : padicValNat q (e n) < padicValNat q (e k)) :
    q ∣ s.lcm e / e n := by
  have hle := padicValNat_finset_lcm_le he q hk
  have hadd := padicValNat_finset_lcm_div_add he hq hn
  refine dvd_of_multiplicity_pos ?_
  rw [← padicValNat_def]
  omega

end Nat

end FinsetLcmPadicValuation

section PrimePowerDenominatorSharing

namespace IsPrimitiveRoot

/-- Maximal $q$-adic valuation sharing: in any characteristic-zero field $K$, if
$\sum_{n \in s} a_n / e_n = 0$ with $e_n > 0$ and $a_n^g = 1$ ($g > 0$) on $s$, and $k \in s$
maximizes $v_q(e_n)$ over $n \in s$ for a prime $q$, then there exists $k' \in s$ with $k' \ne k$
and $v_q(e_{k'}) = v_q(e_k)$. -/
theorem exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero {ι : Type*} {K : Type*} [Field K]
    [CharZero K] {s : Finset ι} {g : ℕ} (hg : 0 < g) {a : ι → K} (ha : ∀ n ∈ s, a n ^ g = 1)
    {e : ι → ℕ} (he : ∀ n ∈ s, 0 < e n) (hsum : ∑ n ∈ s, a n / (e n : K) = 0) {q : ℕ}
    (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hmax : ∀ n ∈ s, padicValNat q (e n) ≤ padicValNat q (e k)) :
    ∃ k' ∈ s, k' ≠ k ∧ padicValNat q (e k') = padicValNat q (e k) := by
  have he_ne : ∀ n ∈ s, (e n : K) ≠ 0 :=
    fun n hn ↦ Nat.cast_ne_zero.mpr (he n hn).ne'
  have hsum_int : ∑ n ∈ s, (((s.lcm e / e n : ℕ) : ℤ) : K) * a n = 0 := by
    have hmul : ((s.lcm e : ℕ) : K) * ∑ n ∈ s, a n / (e n : K) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans hmul
    have hcancel : ((s.lcm e / e n : ℕ) : K) * (e n : K) = ((s.lcm e : ℕ) : K) := by
      exact_mod_cast Nat.finset_lcm_div_mul_cancel (e := e) hn
    rw [Int.cast_natCast, ← hcancel, mul_assoc, mul_div_cancel₀ _ (he_ne n hn)]
  by_contra hnone
  push Not at hnone
  have hdiv : ∀ n ∈ s, n ≠ k → (q : ℤ) ∣ ((s.lcm e / e n : ℕ) : ℤ) := by
    intro n hn hne
    have hlt : padicValNat q (e n) < padicValNat q (e k) :=
      lt_of_le_of_ne (hmax n hn) (hnone n hn hne)
    exact Int.ofNat_dvd.mpr (Nat.dvd_finset_lcm_div_of_padicValNat_lt he hq hn hk hlt)
  have hkdvd := dvd_coeff_of_sum_intCast_mul_pow_eq_zero hg ha hsum_int hq hk hdiv
  exact Nat.not_dvd_finset_lcm_div_of_forall_padicValNat_le he hq hk hmax
    (Int.ofNat_dvd.mp hkdvd)

/-- Prime-power denominator sharing for uniform-order roots of unity over any characteristic-zero
field $K$: if $\sum_{n \in s} a_n / e_n = 0$ with $e_n > 0$ and $a_n^g = 1$ ($g > 0$) on $s$, $q$ is
prime, $k \in s$, and $q^l \mid e_k$, then there exists $k' \in s$ with $k' \ne k$ and
$q^l \mid e_{k'}$. -/
theorem exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero {ι : Type*} {K : Type*} [Field K]
    [CharZero K] {s : Finset ι} {g : ℕ} (hg : 0 < g) {a : ι → K} (ha : ∀ n ∈ s, a n ^ g = 1)
    {e : ι → ℕ} (he : ∀ n ∈ s, 0 < e n) (hsum : ∑ n ∈ s, a n / (e n : K) = 0) {q l : ℕ}
    (hq : q.Prime) {k : ι} (hk : k ∈ s) (hdvd : q ^ l ∣ e k) :
    ∃ k' ∈ s, k' ≠ k ∧ q ^ l ∣ e k' := by
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image s (fun n ↦ padicValNat q (e n)) ⟨k, hk⟩
  have hdvd_pow : ∀ {n : ι}, n ∈ s → padicValNat q (e k) ≤ padicValNat q (e n) →
      q ^ l ∣ e n := by
    intro n hn hle
    have hfin_k : FiniteMultiplicity q (e k) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, he k hk⟩
    have hfin_n : FiniteMultiplicity q (e n) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hq.ne_one, he n hn⟩
    rw [Nat.padicValNat_def, Nat.padicValNat_def] at hle
    have hle_k : l ≤ multiplicity q (e k) := hfin_k.pow_dvd_iff_le_multiplicity.mp hdvd
    exact hfin_n.pow_dvd_iff_le_multiplicity.mpr (hle_k.trans hle)
  rcases eq_or_ne m k with rfl | hm_ne
  · obtain ⟨k', hk'_mem, hk'_ne, hk'_val⟩ :=
      exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero hg ha he hsum hq hk hm_max
    exact ⟨k', hk'_mem, hk'_ne, hdvd_pow hk'_mem hk'_val.ge⟩
  · exact ⟨m, hm_mem, hm_ne, hdvd_pow hm_mem (hm_max k hk)⟩

/-- Prime-power denominator sharing for pointwise roots of unity over any characteristic-zero field
$K$: if $\sum_{n \in s} a_n / e_n = 0$ with $e_n > 0$ and $\exists g > 0,\; a_n^g = 1$ for each
$n \in s$, $q$ is prime, $k \in s$, and $q^l \mid e_k$, then there exists $k' \in s$ with $k' \ne k$
and $q^l \mid e_{k'}$. -/
theorem exists_ne_prime_pow_dvd_of_forall_exists_pow_eq_one_of_sum_div_natCast_eq_zero {ι : Type*}
    {K : Type*} [Field K] [CharZero K] {s : Finset ι} {a : ι → K}
    (ha : ∀ n ∈ s, ∃ g > 0, a n ^ g = 1) {e : ι → ℕ} (he : ∀ n ∈ s, 0 < e n)
    (hsum : ∑ n ∈ s, a n / (e n : K) = 0) {q l : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hdvd : q ^ l ∣ e k) :
    ∃ k' ∈ s, k' ≠ k ∧ q ^ l ∣ e k' := by
  classical
  have hg_all : ∀ n : ι, ∃ g > 0, n ∈ s → a n ^ g = 1 := fun n ↦ by
    by_cases hn : n ∈ s
    · obtain ⟨g, hg_pos, hpow⟩ := ha n hn
      exact ⟨g, hg_pos, fun _ ↦ hpow⟩
    · exact ⟨1, Nat.one_pos, fun hn' ↦ absurd hn' hn⟩
  choose g hg_pos hg_pow using hg_all
  have hG_pos : 0 < s.lcm g := Nat.finset_lcm_pos fun n _ ↦ hg_pos n
  have ha_pow : ∀ n ∈ s, a n ^ s.lcm g = 1 := fun n hn ↦ by
    obtain ⟨r, hr⟩ := Finset.dvd_lcm (f := g) hn
    rw [hr, pow_mul, hg_pow n hn, one_pow]
  exact exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero hG_pos ha_pow he hsum hq hk hdvd

end IsPrimitiveRoot

namespace Complex

/-- Complex specialization of maximal $q$-adic valuation sharing in vanishing rational sums of
uniform-order roots of unity. -/
theorem exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero {ι : Type*} {s : Finset ι} {g : ℕ}
    (hg : 0 < g) {a : ι → ℂ} (ha : ∀ n ∈ s, a n ^ g = 1) {e : ι → ℕ} (he : ∀ n ∈ s, 0 < e n)
    (hsum : ∑ n ∈ s, a n / (e n : ℂ) = 0) {q : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hmax : ∀ n ∈ s, padicValNat q (e n) ≤ padicValNat q (e k)) :
    ∃ k' ∈ s, k' ≠ k ∧ padicValNat q (e k') = padicValNat q (e k) :=
  IsPrimitiveRoot.exists_ne_padicValNat_eq_of_sum_div_natCast_eq_zero hg ha he hsum hq hk hmax

/-- Complex specialization of prime-power denominator sharing for uniform-order roots of unity. -/
theorem exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero {ι : Type*} {s : Finset ι} {g : ℕ}
    (hg : 0 < g) {a : ι → ℂ} (ha : ∀ n ∈ s, a n ^ g = 1) {e : ι → ℕ} (he : ∀ n ∈ s, 0 < e n)
    (hsum : ∑ n ∈ s, a n / (e n : ℂ) = 0) {q l : ℕ} (hq : q.Prime) {k : ι} (hk : k ∈ s)
    (hdvd : q ^ l ∣ e k) :
    ∃ k' ∈ s, k' ≠ k ∧ q ^ l ∣ e k' :=
  IsPrimitiveRoot.exists_ne_prime_pow_dvd_of_sum_div_natCast_eq_zero hg ha he hsum hq hk hdvd

/-- Complex specialization of prime-power denominator sharing for pointwise roots of unity. -/
theorem exists_ne_prime_pow_dvd_of_forall_exists_pow_eq_one_of_sum_div_natCast_eq_zero {ι : Type*}
    {s : Finset ι} {a : ι → ℂ} (ha : ∀ n ∈ s, ∃ g > 0, a n ^ g = 1) {e : ι → ℕ}
    (he : ∀ n ∈ s, 0 < e n) (hsum : ∑ n ∈ s, a n / (e n : ℂ) = 0) {q l : ℕ} (hq : q.Prime)
    {k : ι} (hk : k ∈ s) (hdvd : q ^ l ∣ e k) :
    ∃ k' ∈ s, k' ≠ k ∧ q ^ l ∣ e k' :=
  IsPrimitiveRoot.exists_ne_prime_pow_dvd_of_forall_exists_pow_eq_one_of_sum_div_natCast_eq_zero
    ha he hsum hq hk hdvd

end Complex

end PrimePowerDenominatorSharing

section NonVacuityAndSharpnessWitnesses

namespace Polynomial

/-- Sharpness of `0 < g` in `IsPrimitiveRoot.aeval_C_add_C_mul_ne_zero`: `1 / 2 ∈ ℚ` satisfies
`IsPrimitiveRoot (1 / 2) 0`, prime `q = 2` does not divide `1`, yet `(1 + 2 * (-X))(1 / 2) = 0`. -/
theorem exists_aeval_C_add_C_mul_eq_zero_of_order_zero :
    ∃ (ε : ℚ) (q : ℕ) (B₀ : ℤ) (Q : ℤ[X]),
      IsPrimitiveRoot ε 0 ∧ q.Prime ∧ ¬ (q : ℤ) ∣ B₀ ∧
      aeval ε (C B₀ + C (q : ℤ) * Q) = 0 := by
  refine ⟨(1 / 2 : ℚ), 2, 1, -X, ?_, Nat.prime_two, by decide, ?_⟩
  · refine ⟨pow_zero _, fun l hl ↦ ?_⟩
    by_cases hl0 : l = 0
    · simp only [hl0, dvd_refl]
    · have hlt : (1 / 2 : ℚ) ^ l < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hl0
      exact absurd hl (ne_of_lt hlt)
  · rw [map_add, map_mul, map_neg, aeval_C, aeval_C, aeval_X, eq_intCast, eq_intCast]
    norm_num

end Polynomial

namespace Complex

/-- Non-vacuity witness for denominator sharing: the identity $1 / 2 + (-1) / 2 = 0$ in
$\mathbb{C}$ satisfies all hypotheses with order $g = 2$ and exhibits a second index $k' \ne 0$
divisible by $2^1$. -/
theorem exists_sum_div_natCast_eq_zero_nontrivial :
    ∃ (e : Fin 2 → ℕ) (a : Fin 2 → ℂ),
      (∀ n : Fin 2, 0 < e n) ∧
      (∀ n : Fin 2, a n ^ 2 = 1) ∧
      (∑ n : Fin 2, a n / (e n : ℂ) = 0) ∧
      ∃ k' : Fin 2, k' ≠ 0 ∧ 2 ^ 1 ∣ e k' := by
  refine ⟨![2, 2], ![1, -1], ?_, ?_, ?_, 1, by decide, by decide⟩
  · intro n; fin_cases n <;> decide
  · intro n; fin_cases n <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num

/-- Arithmetic sharpness witness from $1 / 6 - 1 / 2 + 1 / 3 = 0$: even though all hypotheses of
denominator sharing hold at order $g = 2$ with $e_0 = 6 = 2 \cdot 3$, the denominator function $e$
is strictly injective (`e k` fails uniqueness across `s`), composite $q = 6$ is not shared by any
$k' \ne 0$, and the non-maximal valuation $v_3(e_1) = 0$ is not matched by any $k' \ne 1$. -/
theorem exists_composite_multiplicity_sum_div_eq_zero_injective :
    ∃ (e : Fin 3 → ℕ) (a : Fin 3 → ℂ),
      e 0 = 2 * 3 ∧
      (∀ k : Fin 3, 0 < e k ∧ e k ≤ e 0) ∧
      (∀ k : Fin 3, a k ^ 2 = 1) ∧
      (∑ k : Fin 3, a k / (e k : ℂ) = 0) ∧
      Function.Injective e ∧
      (∀ k' : Fin 3, k' ≠ 0 → ¬ 6 ∣ e k') ∧
      (∀ k' : Fin 3, k' ≠ 1 → padicValNat 3 (e k') ≠ padicValNat 3 (e 1)) := by
  refine ⟨![6, 2, 3], ![1, -1, 1], rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> decide
  · intro k; fin_cases k <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · intro k' hk'
    fin_cases k'
    · exact absurd rfl hk'
    · decide
    · decide
  · intro k' hk'
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    have hval1 : multiplicity 3 2 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    fin_cases k'
    · change multiplicity 3 6 ≠ multiplicity 3 2
      have hval0 : multiplicity 3 6 = 1 :=
        multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
      omega
    · exact absurd rfl hk'
    · change multiplicity 3 3 ≠ multiplicity 3 2
      have hval2 : multiplicity 3 3 = 1 := Nat.multiplicity_self (by decide)
      omega

/-- Sharpness of the vanishing-sum hypothesis: $1 / 2 + (-1) / 3 \ne 0$ satisfies all root-of-unity
and positivity hypotheses with $2^1 \mid e_0$, yet no $k' \ne 0$ satisfies $2^1 \mid e_{k'}$. -/
theorem exists_sum_div_natCast_ne_zero_unshared :
    ∃ (e : Fin 2 → ℕ) (a : Fin 2 → ℂ),
      (∀ n : Fin 2, 0 < e n) ∧
      (∀ n : Fin 2, a n ^ 2 = 1) ∧
      (∑ n : Fin 2, a n / (e n : ℂ) ≠ 0) ∧
      2 ^ 1 ∣ e 0 ∧
      ∀ k' : Fin 2, k' ≠ 0 → ¬ 2 ^ 1 ∣ e k' := by
  refine ⟨![2, 3], ![1, -1], ?_, ?_, ?_, by decide, ?_⟩
  · intro n; fin_cases n <;> decide
  · intro n; fin_cases n <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · intro k' hk'
    fin_cases k'
    · exact absurd rfl hk'
    · decide

/-- Boundary witness at $l = 0$: in $1 / 2 + (-1) / 2 = 0$, the prime $q = 3$ satisfies
$3^0 \mid e_0$ and $3^0 \mid e_1$ (as required when $l = 0$), while $v_3(e_0) = 0$ yields no prime
divisibility $3^1 \mid e_{k'}$. -/
theorem exists_zero_padicValNat_sum_div_natCast_eq_zero_unshared :
    ∃ (e : Fin 2 → ℕ) (a : Fin 2 → ℂ),
      (∀ n : Fin 2, 0 < e n) ∧
      (∀ n : Fin 2, a n ^ 2 = 1) ∧
      (∑ n : Fin 2, a n / (e n : ℂ) = 0) ∧
      3 ^ 0 ∣ e 0 ∧
      (∀ k' : Fin 2, ¬ 3 ^ 1 ∣ e k') := by
  refine ⟨![2, 2], ![1, -1], ?_, ?_, ?_, by decide, ?_⟩
  · intro n; fin_cases n <;> decide
  · intro n; fin_cases n <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · intro k'; fin_cases k' <;> decide

end Complex

namespace IsPrimitiveRoot

/-- Sharpness of `CharZero K`: over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, $1 / 3 + 1 / 5 = 1 + 1 = 0$
with $a_n^1 = 1$ and $3^1 \mid e_0$, yet no $k' \ne 0$ satisfies $3^1 \mid e_{k'}$. -/
theorem exists_sum_div_natCast_eq_zero_zmod_two_unshared :
    ∃ (K : Type) (_ : Field K) (e : Fin 2 → ℕ) (a : Fin 2 → K),
      (2 : K) = 0 ∧
      (∀ n : Fin 2, 0 < e n) ∧
      (∀ n : Fin 2, a n ^ 1 = 1) ∧
      (∑ n : Fin 2, a n / (e n : K) = 0) ∧
      3 ^ 1 ∣ e 0 ∧
      ∀ k' : Fin 2, k' ≠ 0 → ¬ 3 ^ 1 ∣ e k' := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ZMod 2, inferInstance, ![3, 5], fun _ ↦ 1, rfl, ?_, fun _ ↦ one_pow 1, ?_,
    by decide, ?_⟩
  · intro n; fin_cases n <;> decide
  · have h3 : ((3 : ℕ) : ZMod 2) = 1 := rfl
    have h5 : ((5 : ℕ) : ZMod 2) = 1 := rfl
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h3, h5, div_one]
    rfl
  · intro k' hk'
    fin_cases k'
    · exact absurd rfl hk'
    · decide

end IsPrimitiveRoot

end NonVacuityAndSharpnessWitnesses
