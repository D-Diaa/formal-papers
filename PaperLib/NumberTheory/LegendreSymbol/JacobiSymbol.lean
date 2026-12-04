module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Signed Jacobi Reciprocity and Complete Polynomial Jacobi Character Sums

This module extends `TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol` in two directions:

1. **Signed Jacobi reciprocity, prime-divisor squareness, and exponent periodicity** (`jacobiSym`):
   companion signed quadratic reciprocity laws for $d \equiv 3 \pmod 4$ and for products
   $g A \equiv 1 \pmod 4$, the local-to-global evaluation $J(x \mid n) = 1$ when $x$ reduces to a
   nonzero square modulo every prime divisor of $n$, and exponent period-$2$ stabilization
   $J(x \mid p)^{\alpha + 2} = J(x \mid p)^\alpha$ for $\alpha \ge 1$.
2. **Complete and prime-power polynomial Jacobi character sums** (`Polynomial`):
   for an arbitrary integer polynomial $P \in \mathbb{Z}[X]$, we define the complete Jacobi
   character sum $S_P(q) = \sum_{a = 1}^{q} J(P(a) \mid q)$ and the prime-power local factor
   $S_P(p, \alpha) = \sum_{a = 1}^{p^\alpha} J(P(a) \mid p)^\alpha$, establish residue-system shift
   invariance and the `ZMod q` sum representation, prove Chinese Remainder Theorem multiplicativity
   over coprime moduli and the prime-factorization product formula, and derive the prime-power
   valuation-parity recurrence $S_P(p, \alpha + 2) = p^2 S_P(p, \alpha)$ together with its odd and
   positive-even exponent reductions.

## Main declarations

- `jacobiSym.eq_mul_natAbs_of_emod_four_eq_three`: for $d \equiv 3 \pmod 4$ and odd $k$,
  $J(d \mid k) = \chi_4(k) J(k \mid |d|)$.
- `jacobiSym.eq_neg_natAbs_of_emod_four_eq_three`: for $d \equiv 3 \pmod 4$ and
  $k \equiv 3 \pmod 4$, $J(d \mid k) = -J(k \mid |d|)$.
- `jacobiSym.neg_of_mul_emod_four_eq_one`: for $g A \equiv 1 \pmod 4$,
  $J(-A \mid g) = J(g \mid |A|)$.
- `jacobiSym.eq_one_of_forall_prime_dvd`: if $x$ is a nonzero square in $\mathrm{ZMod}\,p$ for every
  prime $p \mid n$, then $J(x \mid n) = 1$.
- `jacobiSym.pow_add_two`: for $\alpha \ge 1$, $J(x \mid p)^{\alpha + 2} = J(x \mid p)^\alpha$.
- `Polynomial.completeJacobiSum`: complete Jacobi character sum
  $S_P(q) = \sum_{a = 1}^{q} J(P(a) \mid q)$ of $P \in \mathbb{Z}[X]$ modulo $q$.
- `Polynomial.primePowerJacobiSum`: prime-power Jacobi character sum factor
  $S_P(p, \alpha) = \sum_{a = 1}^{p^\alpha} J(P(a) \mid p)^\alpha$.
- `Polynomial.jacobiSym_eval_emod`: congruence invariance of $J(P(n) \mid q)$ in $n \bmod q$.
- `Polynomial.completeJacobiSum_eq_sum_zmod`: `ZMod q` summation formula for `P.completeJacobiSum q`
  when `NeZero q`.
- `Polynomial.completeJacobiSum_mul_of_coprime`: Chinese Remainder Theorem multiplicativity
  $S_P(q_1 q_2) = S_P(q_1) S_P(q_2)$ for coprime $q_1, q_2$.
- `Polynomial.completeJacobiSum_eq_prod_primeFactors`: prime-factorization decomposition of
  $S_P(q)$ into `primePowerJacobiSum` factors for $q \ne 0$.
- `Polynomial.primePowerJacobiSum_add_two`, `Polynomial.primePowerJacobiSum_two_mul_add_one`,
  `Polynomial.primePowerJacobiSum_two_mul_add_two`: prime-power valuation-parity recurrence and odd
  and positive-even exponent reductions.
-/

public section

open scoped Polynomial

section JacobiReciprocity

private lemma odd_of_mul_emod_four_eq_one {g : ℕ} {A : ℤ}
    (hmod : ((g : ℤ) * A) % 4 = 1) : Odd g := by
  have hg_emod : ((g : ℤ) % 4) * (A % 4) % 4 = 1 := by
    rw [← Int.mul_emod, hmod]
  have hg_cast : (g : ℤ) % 4 = ((g % 4 : ℕ) : ℤ) := Int.natCast_emod g 4
  refine Nat.odd_iff.mpr ?_
  have h4 : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [h] at hg_cast <;> rw [hg_cast] at hg_emod <;> omega

namespace jacobiSym

/-- Signed quadratic reciprocity for an integer numerator $d \equiv 3 \pmod 4$: for every odd
natural number $k$, $J(d \mid k) = \chi_4(k) \cdot J(k \mid |d|)$. -/
theorem eq_mul_natAbs_of_emod_four_eq_three {d : ℤ} {k : ℕ} (hd : d % 4 = 3) (hk : Odd k) :
    jacobiSym d k = ZMod.χ₄ k * jacobiSym k d.natAbs := by
  have hneg : (-d) % 4 = 1 := by omega
  nth_rw 1 [← neg_neg d]
  rw [jacobiSym.neg (-d) hk,
    TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one hneg hk, Int.natAbs_neg]

/-- If $d \in \mathbb{Z}$ satisfies $d \equiv 3 \pmod 4$ and $k \in \mathbb{N}$ satisfies
$k \equiv 3 \pmod 4$, then $J(d \mid k) = -J(k \mid |d|)$. -/
theorem eq_neg_natAbs_of_emod_four_eq_three {d : ℤ} {k : ℕ} (hd : d % 4 = 3) (hk : k % 4 = 3) :
    jacobiSym d k = -jacobiSym k d.natAbs := by
  have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
  rw [eq_mul_natAbs_of_emod_four_eq_three hd hk_odd, ZMod.χ₄_nat_three_mod_four hk, neg_one_mul]

/-- If $g \in \mathbb{N}$ and $A \in \mathbb{Z}$ satisfy $g A \equiv 1 \pmod 4$, then
$J(-A \mid g) = J(g \mid |A|)$. -/
theorem neg_of_mul_emod_four_eq_one {g : ℕ} {A : ℤ} (hmod : ((g : ℤ) * A) % 4 = 1) :
    jacobiSym (-A) g = jacobiSym g A.natAbs := by
  have hg : Odd g := odd_of_mul_emod_four_eq_one hmod
  have hg_emod : ((g : ℤ) % 4) * (A % 4) % 4 = 1 := by
    rw [← Int.mul_emod, hmod]
  have hg_cast : (g : ℤ) % 4 = ((g % 4 : ℕ) : ℤ) := Int.natCast_emod g 4
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hg) with hg1 | hg3
  · rw [hg1] at hg_cast
    rw [hg_cast] at hg_emod
    have hA1 : A % 4 = 1 := by omega
    rw [jacobiSym.neg A hg, ZMod.χ₄_nat_one_mod_four hg1, one_mul,
      TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one hA1 hg]
  · rw [hg3] at hg_cast
    rw [hg_cast] at hg_emod
    have hnegA1 : (-A) % 4 = 1 := by omega
    simpa only [Int.natAbs_neg] using
      TauCeti.jacobiSym_eq_jacobiSym_natAbs_of_emod_four_eq_one hnegA1 hg

/-- If an integer $x \in \mathbb{Z}$ reduces to a nonzero square modulo every prime divisor
$p \mid n$, then $J(x \mid n) = 1$. -/
theorem eq_one_of_forall_prime_dvd {n : ℕ} {x : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (x : ZMod p) ≠ 0 ∧ IsSquare (x : ZMod p)) :
    jacobiSym x n = 1 := by
  induction n using Nat.recOnMul with
  | zero => exact jacobiSym.zero_right x
  | one => exact jacobiSym.one_right x
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hne, hsq⟩ := h p hp dvd_rfl
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff p hne).mpr hsq
  | mul a b iha ihb =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [jacobiSym.mul_right' x ha hb,
      iha (fun p hp hd ↦ h p hp (hd.trans (dvd_mul_right a b))),
      ihb (fun p hp hd ↦ h p hp (hd.trans (dvd_mul_left b a))), mul_one]

/-- For $x \in \mathbb{Z}$, $p \in \mathbb{N}$, and $\alpha \ge 1$, increasing the exponent by $2$
preserves $J(x \mid p)^\alpha$. -/
theorem pow_add_two (x : ℤ) (p : ℕ) {α : ℕ} (hα : 1 ≤ α) :
    jacobiSym x p ^ (α + 2) = jacobiSym x p ^ α := by
  have hα0 : α ≠ 0 := by omega
  rcases jacobiSym.trichotomy x p with h | h | h
  · rw [h, zero_pow (by omega), zero_pow hα0]
  · rw [h, one_pow, one_pow]
  · rw [h, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one]

end jacobiSym

end JacobiReciprocity

section PolynomialJacobiSums

private lemma sum_Icc_one_eq_sum_range_of_emod_eq {M : Type*} [AddCommMonoid M] {q : ℕ}
    (hq : 0 < q) {g : ℤ → M} (hmod : ∀ a : ℤ, g (a % (q : ℤ)) = g a) :
    ∑ a ∈ Finset.Icc 1 q, g (a : ℤ) = ∑ a ∈ Finset.range q, g (a : ℤ) := by
  have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hq_not_mem : q ∉ Finset.Ico 1 q := by simp
  have h0_not_mem : 0 ∉ Finset.Ico 1 q := by simp
  rw [hIcc, hrange, Finset.sum_insert hq_not_mem, Finset.sum_insert h0_not_mem]
  congr 1
  rw [← hmod (q : ℤ), Int.emod_self, Nat.cast_zero]

private lemma eval_int_modEq (P : ℤ[X]) {a b q : ℤ} (hab : a ≡ b [ZMOD q]) :
    P.eval a ≡ P.eval b [ZMOD q] := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [Polynomial.eval_add]
    exact ihP.add ihQ
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact (hab.pow k).mul_left c

namespace Polynomial

/-- The complete Jacobi character sum
$S_P(q) = \sum_{a = 1}^{q} \left(\frac{P(a)}{q}\right)$ associated with an integer polynomial
$P \in \mathbb{Z}[X]$ and a modulus $q \in \mathbb{N}$. -/
noncomputable def completeJacobiSum (P : ℤ[X]) (q : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 q, jacobiSym (P.eval (a : ℤ)) q

/-- Explicit sum unfolding of `Polynomial.completeJacobiSum`. -/
theorem completeJacobiSum_def (P : ℤ[X]) (q : ℕ) :
    P.completeJacobiSum q = ∑ a ∈ Finset.Icc 1 q, jacobiSym (P.eval (a : ℤ)) q := by rfl

/-- At modulus $0$, the complete Jacobi sum `P.completeJacobiSum 0` is the empty sum $0$. -/
@[simp, grind =]
theorem completeJacobiSum_zero (P : ℤ[X]) : P.completeJacobiSum 0 = 0 := by
  simp [completeJacobiSum_def]

/-- At modulus $1$, the complete Jacobi sum `P.completeJacobiSum 1` equals $1$. -/
@[simp, grind =]
theorem completeJacobiSum_one (P : ℤ[X]) : P.completeJacobiSum 1 = 1 := by
  simp [completeJacobiSum_def]

/-- The prime-power Jacobi character sum local factor
$S_P(p, \alpha) = \sum_{a = 1}^{p^\alpha} \left(\frac{P(a)}{p}\right)^\alpha$ associated with an
integer polynomial $P \in \mathbb{Z}[X]$ and natural numbers $p, \alpha \in \mathbb{N}$. -/
noncomputable def primePowerJacobiSum (P : ℤ[X]) (p α : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 (p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α

/-- Explicit sum unfolding of `Polynomial.primePowerJacobiSum`. -/
theorem primePowerJacobiSum_def (P : ℤ[X]) (p α : ℕ) :
    P.primePowerJacobiSum p α =
      ∑ a ∈ Finset.Icc 1 (p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α := by rfl

/-- At exponent $0$, the prime-power Jacobi sum `P.primePowerJacobiSum p 0` equals $1$. -/
@[simp, grind =]
theorem primePowerJacobiSum_zero_right (P : ℤ[X]) (p : ℕ) : P.primePowerJacobiSum p 0 = 1 := by
  simp [primePowerJacobiSum_def]

/-- At exponent $1$, `P.primePowerJacobiSum p 1` coincides with `P.completeJacobiSum p`. -/
@[simp, grind =]
theorem primePowerJacobiSum_one_right (P : ℤ[X]) (p : ℕ) :
    P.primePowerJacobiSum p 1 = P.completeJacobiSum p := by
  simp [primePowerJacobiSum_def, completeJacobiSum_def]

/-- For every integer polynomial $P \in \mathbb{Z}[X]$ and all $p, \alpha \in \mathbb{N}$,
`P.completeJacobiSum (p ^ α)` coincides with `P.primePowerJacobiSum p α`. -/
theorem completeJacobiSum_pow (P : ℤ[X]) (p α : ℕ) :
    P.completeJacobiSum (p ^ α) = P.primePowerJacobiSum p α := by
  simp only [completeJacobiSum_def, primePowerJacobiSum_def, jacobiSym.pow_right]

/-- For every $P \in \mathbb{Z}[X]$, $n \in \mathbb{Z}$, and $q \in \mathbb{N}$, the Jacobi symbol
$J(P(n) \mid q)$ depends only on $n \bmod q$. -/
theorem jacobiSym_eval_emod (P : ℤ[X]) (n : ℤ) (q : ℕ) :
    jacobiSym (P.eval (n % (q : ℤ))) q = jacobiSym (P.eval n) q :=
  jacobiSym.mod_left' (eval_int_modEq P (Int.mod_modEq n q)).eq

/-- For every $P \in \mathbb{Z}[X]$ and every positive modulus $q > 0$,
`P.completeJacobiSum q` equals the sum over `Finset.range q`. -/
theorem completeJacobiSum_eq_sum_range (P : ℤ[X]) {q : ℕ} (hq : 0 < q) :
    P.completeJacobiSum q = ∑ a ∈ Finset.range q, jacobiSym (P.eval (a : ℤ)) q := by
  rw [completeJacobiSum_def]
  exact sum_Icc_one_eq_sum_range_of_emod_eq hq (g := fun a ↦ jacobiSym (P.eval a) q)
    (fun a ↦ P.jacobiSym_eval_emod a q)

/-- For every $P \in \mathbb{Z}[X]$ and every nonzero modulus $q$ (`[NeZero q]`),
`P.completeJacobiSum q` equals the sum over `ZMod q` evaluated at canonical representatives
`x.val`. -/
theorem completeJacobiSum_eq_sum_zmod (P : ℤ[X]) (q : ℕ) [NeZero q] :
    P.completeJacobiSum q = ∑ x : ZMod q, jacobiSym (P.eval (x.val : ℤ)) q := by
  rw [P.completeJacobiSum_eq_sum_range (NeZero.pos q)]
  refine (Finset.sum_bij (fun (x : ZMod q) _ ↦ x.val) ?_ ?_ ?_ ?_).symm
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x₁ _ x₂ _ hval
    exact ZMod.val_injective q hval
  · intro a ha
    exact ⟨(a : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩
  · intro _ _
    rfl

/-- For every $P \in \mathbb{Z}[X]$, $p > 0$, and $\alpha \in \mathbb{N}$,
`P.primePowerJacobiSum p α` equals the sum over `Finset.range (p ^ α)`. -/
theorem primePowerJacobiSum_eq_sum_range (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (α : ℕ) :
    P.primePowerJacobiSum p α =
      ∑ a ∈ Finset.range (p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α := by
  rw [← P.completeJacobiSum_pow, P.completeJacobiSum_eq_sum_range (pow_pos hp α)]
  simp only [jacobiSym.pow_right]

/-- Chinese Remainder Theorem multiplicativity: for every $P \in \mathbb{Z}[X]$ and coprime moduli
$q_1, q_2 \in \mathbb{N}$, $S_P(q_1 q_2) = S_P(q_1) S_P(q_2)$. -/
theorem completeJacobiSum_mul_of_coprime (P : ℤ[X]) {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂) :
    P.completeJacobiSum (q₁ * q₂) = P.completeJacobiSum q₁ * P.completeJacobiSum q₂ := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁0
  · simp
  rcases eq_or_ne q₂ 0 with rfl | hq₂0
  · simp
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero hq₁0
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero hq₂0
  rw [P.completeJacobiSum_eq_sum_range (Nat.mul_pos hq₁ hq₂),
    P.completeJacobiSum_eq_sum_range hq₁, P.completeJacobiSum_eq_sum_range hq₂,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun a _ ↦ (a % q₁, a % q₂)) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt a hq₁), Finset.mem_range.mpr (Nat.mod_lt a hq₂)⟩
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    rw [Prod.mk.injEq] at hab
    exact Nat.ModEq.eq_of_lt_of_lt
      ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hab.1, hab.2⟩) ha hb
  · rintro ⟨a₁, a₂⟩ hmem
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder hcop a₁ a₂
    refine ⟨k % (q₁ * q₂), Finset.mem_range.mpr (Nat.mod_lt k (Nat.mul_pos hq₁ hq₂)), ?_⟩
    have hm₁ : k % (q₁ * q₂) ≡ a₁ [MOD q₁] :=
      (Nat.mod_modEq k (q₁ * q₂)).of_mul_right q₂ |>.trans hk₁
    have hm₂ : k % (q₁ * q₂) ≡ a₂ [MOD q₂] :=
      (Nat.mod_modEq k (q₁ * q₂)).of_mul_left q₁ |>.trans hk₂
    rw [Nat.ModEq] at hm₁ hm₂
    rw [Prod.mk.injEq]
    exact ⟨hm₁.trans (Nat.mod_eq_of_lt hmem.1), hm₂.trans (Nat.mod_eq_of_lt hmem.2)⟩
  · intro a _
    dsimp only
    rw [jacobiSym.mul_right' _ hq₁0 hq₂0, Int.natCast_emod, Int.natCast_emod,
      P.jacobiSym_eval_emod, P.jacobiSym_eval_emod]

/-- Finite-product multiplicativity of `Polynomial.completeJacobiSum` over pairwise coprime
moduli. -/
theorem completeJacobiSum_prod_of_pairwise_coprime {ι : Type*} (P : ℤ[X]) (s : Finset ι)
    (f : ι → ℕ) (hcop : (s : Set ι).Pairwise fun i j ↦ (f i).Coprime (f j)) :
    P.completeJacobiSum (∏ i ∈ s, f i) = ∏ i ∈ s, P.completeJacobiSum (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hcop_is : (f i).Coprime (∏ j ∈ s, f j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (ne_of_mem_of_not_mem hj hi).symm
    have hcop_s : (s : Set ι).Pairwise fun j k ↦ (f j).Coprime (f k) :=
      hcop.mono fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hi, P.completeJacobiSum_mul_of_coprime hcop_is, ih hcop_s,
      Finset.prod_insert hi]

/-- Prime-power product decomposition: for every $P \in \mathbb{Z}[X]$ and every nonzero modulus
$q \ne 0$, $S_P(q) = \prod_{p \in q.\mathrm{primeFactors}} S_P(p, v_p(q))$. -/
theorem completeJacobiSum_eq_prod_primeFactors (P : ℤ[X]) {q : ℕ} (hq : q ≠ 0) :
    P.completeJacobiSum q =
      ∏ p ∈ q.primeFactors, P.primePowerJacobiSum p (q.factorization p) := by
  have hfac : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hq).symm
  conv_lhs => rw [hfac]
  rw [P.completeJacobiSum_prod_of_pairwise_coprime]
  · exact Finset.prod_congr rfl fun p _ ↦ P.completeJacobiSum_pow p (q.factorization p)
  · intro p hp r hr hpr
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp))
      (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hr)) |>.mpr hpr).pow _ _

/-- Prime-power valuation-step recurrence: for every $P \in \mathbb{Z}[X]$, $p > 0$, and
$\alpha \ge 1$, $S_P(p, \alpha + 2) = p^2 S_P(p, \alpha)$. -/
theorem primePowerJacobiSum_add_two (P : ℤ[X]) {p α : ℕ} (hp : 0 < p) (hα : 1 ≤ α) :
    P.primePowerJacobiSum p (α + 2) = (p : ℤ) ^ 2 * P.primePowerJacobiSum p α := by
  rw [P.primePowerJacobiSum_eq_sum_range hp (α + 2), P.primePowerJacobiSum_eq_sum_range hp α]
  have hpow : p ^ (α + 2) = p ^ 2 * p ^ α := by ring
  rw [hpow]
  have hper : ∀ m : ℕ,
      ∑ a ∈ Finset.range (m * p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α =
        (m : ℤ) * ∑ a ∈ Finset.range (p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hdvd : (p : ℤ) ∣ ((m * p ^ α : ℕ) : ℤ) := by
        push_cast
        exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
      rcases hdvd with ⟨c, hc⟩
      rw [← P.jacobiSym_eval_emod ↑(m * p ^ α + x) p, Nat.cast_add, hc, mul_comm (p : ℤ) c,
        add_comm, Int.add_mul_emod_self_right, P.jacobiSym_eval_emod]
  calc ∑ a ∈ Finset.range (p ^ 2 * p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ (α + 2)
    _ = ∑ a ∈ Finset.range (p ^ 2 * p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α :=
        Finset.sum_congr rfl fun a _ ↦ jacobiSym.pow_add_two _ p hα
    _ = ((p ^ 2 : ℕ) : ℤ) * ∑ a ∈ Finset.range (p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α :=
        hper (p ^ 2)
    _ = (p : ℤ) ^ 2 * ∑ a ∈ Finset.range (p ^ α), jacobiSym (P.eval (a : ℤ)) p ^ α := by
        push_cast; rfl

/-- Odd prime-power exponent reduction: for every $P \in \mathbb{Z}[X]$, $p > 0$, and
$\beta \in \mathbb{N}$, $S_P(p, 2\beta + 1) = p^{2\beta} S_P(p)$. -/
theorem primePowerJacobiSum_two_mul_add_one (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (β : ℕ) :
    P.primePowerJacobiSum p (2 * β + 1) = (p : ℤ) ^ (2 * β) * P.completeJacobiSum p := by
  induction β with
  | zero => simp
  | succ β ih =>
    have heq : 2 * (β + 1) + 1 = (2 * β + 1) + 2 := by omega
    rw [heq, P.primePowerJacobiSum_add_two hp (by omega), ih]
    ring

/-- Positive even prime-power exponent reduction: for every $P \in \mathbb{Z}[X]$, $p > 0$, and
$\beta \in \mathbb{N}$, $S_P(p, 2\beta + 2) = p^{2\beta} S_P(p, 2)$. -/
theorem primePowerJacobiSum_two_mul_add_two (P : ℤ[X]) {p : ℕ} (hp : 0 < p) (β : ℕ) :
    P.primePowerJacobiSum p (2 * β + 2) = (p : ℤ) ^ (2 * β) * P.primePowerJacobiSum p 2 := by
  induction β with
  | zero => simp
  | succ β ih =>
    have heq : 2 * (β + 1) + 2 = (2 * β + 2) + 2 := by omega
    rw [heq, P.primePowerJacobiSum_add_two hp (by omega), ih]
    ring

end Polynomial

end PolynomialJacobiSums
