module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial

/-!
# Greedy Sieve Construction of Prime-Free Blocks

This module formalizes the greedy residue-class fiber pigeonhole and Chinese Remainder Theorem
construction of prime-free blocks of consecutive integers of even length $L$.

## Main declarations

- `Nat.exists_primeFree_block_of_greedy_sieve`: greedy residue-class fiber pigeonhole and Chinese
  Remainder Theorem construction of prime-free blocks of even length $L$.
-/

public section

namespace Nat

private lemma prod_primes_dvd_of_forall_dvd {L : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ L) : (∏ p ∈ s, p) ∣ L := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s' hp ih =>
    rw [Finset.prod_insert hp]
    have hp_mem := hs p (Finset.mem_insert_self p s')
    have hs'_mem : ∀ q ∈ s', q.Prime ∧ q ∣ L := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s', q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq ↦
        (Nat.coprime_primes hp_mem.1 (hs'_mem q hq).1).mpr (by
          rintro rfl; exact hp hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_mem.2 (ih hs'_mem)

private lemma card_Ico_coprime_mul (k a : ℕ) :
    ((Finset.Ico 0 (k * a)).filter (fun x ↦ a.Coprime x)).card = k * a.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * a = k * a + a := by ring
    have hsplit : Finset.Ico 0 ((k + 1) * a) =
        Finset.Ico 0 (k * a) ∪ Finset.Ico (k * a) (k * a + a) := by
      rw [hmul, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
    have hdisj : Disjoint ((Finset.Ico 0 (k * a)).filter (fun x ↦ a.Coprime x))
        ((Finset.Ico (k * a) (k * a + a)).filter (fun x ↦ a.Coprime x)) :=
      Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 (k * a) (k * a + a))
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      Nat.filter_coprime_Ico_eq_totient, add_mul, one_mul]

private lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  ext p
  have hpos : ∏ q ∈ s, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero hpos]
  constructor
  · rintro ⟨hp, hdvd⟩
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq
    exact hpq_eq ▸ hq
  · intro hp
    exact ⟨hs p hp, Finset.dvd_prod_of_mem _ hp⟩

private lemma card_Icc_filter_not_dvd_of_dvd {L : ℕ} {D₂ : Finset ℕ}
    (hD₂ : ∀ p ∈ D₂, p.Prime ∧ p ∣ L) (hD₂_ne : D₂.Nonempty) :
    (((Finset.Icc 1 L).filter (fun x ↦ ∀ p ∈ D₂, ¬ p ∣ x)).card : ℝ) =
      (L : ℝ) * ∏ p ∈ D₂, (1 - 1 / (p : ℝ)) := by
  set M := ∏ p ∈ D₂, p
  have hML : M ∣ L := prod_primes_dvd_of_forall_dvd hD₂
  have hM2 : 2 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := hD₂_ne
    have h1 : ∀ q ∈ D₂, 1 ≤ q := fun q hq ↦ (hD₂ q hq).1.one_le
    exact (hD₂ p₀ hp₀).1.two_le.trans (Finset.single_le_prod h1 hp₀)
  have hM_pos : 0 < M := by omega
  have hL_eq : (L / M) * M = L := Nat.div_mul_cancel hML
  have hcop_iff : ∀ x : ℕ, M.Coprime x ↔ ∀ p ∈ D₂, ¬ p ∣ x := fun x ↦ by
    rw [Nat.coprime_prod_left_iff]
    exact forall₂_congr fun p hp ↦ (hD₂ p hp).1.coprime_iff_not_dvd
  have hfilter_eq : (Finset.Icc 1 L).filter (fun x ↦ ∀ p ∈ D₂, ¬ p ∣ x) =
      (Finset.Ico 0 L).filter (fun x ↦ M.Coprime x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, ← hcop_iff]
    constructor
    · rintro ⟨⟨hx1, hxL⟩, hcop⟩
      refine ⟨⟨by omega, ?_⟩, hcop⟩
      by_contra hge
      have hx_eq : x = L := by omega
      rw [hx_eq] at hcop
      have hM_dvd_gcd : M ∣ Nat.gcd M L := Nat.dvd_gcd dvd_rfl hML
      rw [hcop.gcd_eq_one] at hM_dvd_gcd
      exact absurd (Nat.le_of_dvd Nat.one_pos hM_dvd_gcd) (by omega)
    · rintro ⟨⟨_, hxL⟩, hcop⟩
      refine ⟨⟨?_, by omega⟩, hcop⟩
      by_contra h0
      have hx0 : x = 0 := by omega
      subst hx0
      rw [Nat.coprime_zero_right] at hcop
      omega
  have hcard : ((Finset.Icc 1 L).filter (fun x ↦ ∀ p ∈ D₂, ¬ p ∣ x)).card =
      (L / M) * M.totient := by
    rw [hfilter_eq]
    conv_lhs => rw [← hL_eq]
    exact card_Ico_coprime_mul (L / M) M
  have hQ : (((L / M) * M.totient : ℕ) : ℚ) =
      (L : ℚ) * ∏ p ∈ D₂, (1 - 1 / (p : ℚ)) := by
    rw [Nat.cast_mul, Nat.totient_eq_mul_prod_factors,
      primeFactors_prod_primes (fun p hp ↦ (hD₂ p hp).1)]
    have hLMQ : ((L / M : ℕ) : ℚ) * (M : ℚ) = (L : ℚ) := by exact_mod_cast hL_eq
    calc ((L / M : ℕ) : ℚ) * ((M : ℚ) * ∏ p ∈ D₂, (1 - (p : ℚ)⁻¹))
        = (((L / M : ℕ) : ℚ) * (M : ℚ)) * ∏ p ∈ D₂, (1 - 1 / (p : ℚ)) := by
          simp only [one_div]; ring
      _ = (L : ℚ) * ∏ p ∈ D₂, (1 - 1 / (p : ℚ)) := by rw [hLMQ]
  rw [hcard]
  have hR : (((L / M * M.totient : ℕ) : ℚ) : ℝ) =
      (((L : ℚ) * ∏ p ∈ D₂, (1 - 1 / (p : ℚ)) : ℚ) : ℝ) := congrArg Rat.cast hQ
  simpa [Rat.cast_prod] using hR

private lemma greedy_sieve_step {L p : ℕ} (hp : p.Prime) (hpL : ¬ p ∣ L) (S : Finset ℕ) :
    ∃ r < p, ((S.filter (fun x ↦ ¬ p ∣ L * r + x)).card : ℝ) ≤
      (S.card : ℝ) * (1 - 1 / (p : ℝ)) := by
  have hcop : p.Coprime L := hp.coprime_iff_not_dvd.mpr hpL
  have hex_uniq : ∀ x ∈ S, ∃! r ∈ Finset.range p, p ∣ L * r + x := by
    intro x _
    let k := (Nat.chineseRemainder hcop (p - x % p) 0 : ℕ)
    have hkL : L ∣ k := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder hcop (p - x % p) 0).prop.2
    have hkp : k ≡ p - x % p [MOD p] := (Nat.chineseRemainder hcop (p - x % p) 0).prop.1
    have hkq : L * (k / L) = k := Nat.mul_div_cancel' hkL
    let r := (k / L) % p
    have hr_lt : r < p := Nat.mod_lt _ hp.pos
    have hr_mod : L * r + x ≡ 0 [MOD p] := by
      have h1 : L * r ≡ L * (k / L) [MOD p] :=
        (Nat.ModEq.refl L).mul (Nat.mod_modEq (k / L) p)
      have h2 : L * r + x ≡ p - x % p + x [MOD p] :=
        (h1.trans (hkq.symm ▸ hkp)).add_right x
      have hx_mod : p - x % p + x ≡ 0 [MOD p] := by
        have hlt : x % p < p := Nat.mod_lt x hp.pos
        have heq : p - x % p + x = p + p * (x / p) := by
          have := Nat.div_add_mod x p
          omega
        rw [heq, Nat.modEq_zero_iff_dvd]
        exact ⟨1 + x / p, by ring⟩
      exact h2.trans hx_mod
    refine ⟨r, ⟨Finset.mem_range.mpr hr_lt, Nat.modEq_zero_iff_dvd.mp hr_mod⟩, ?_⟩
    rintro r' ⟨hr', hdvd'⟩
    have hr'_lt : r' < p := Finset.mem_range.mp hr'
    have hmod' : L * r' + x ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd'
    have hLmod : L * r' ≡ L * r [MOD p] :=
      Nat.ModEq.add_right_cancel' x (hmod'.trans hr_mod.symm)
    exact (Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hLmod).eq_of_lt_of_lt hr'_lt hr_lt
  have hsum : ∑ r ∈ Finset.range p, (S.filter (fun x ↦ p ∣ L * r + x)).card = S.card := by
    have hpart : S = (Finset.range p).biUnion (fun r ↦ S.filter (fun x ↦ p ∣ L * r + x)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨r, ⟨hr, hdvd⟩, _⟩ := hex_uniq x hx
        exact ⟨r, Finset.mem_range.mp hr, hx, hdvd⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun r ↦ S.filter (fun x ↦ p ∣ L * r + x)) := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      obtain ⟨r₀, _, huniq⟩ := hex_uniq x hx₁.1
      exact hne ((huniq r₁ ⟨hr₁, hx₁.2⟩).trans (huniq r₂ ⟨hr₂, hx₂.2⟩).symm)
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion hdisj]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hex_r : ∃ r ∈ Finset.range p,
      (S.card : ℝ) / (p : ℝ) ≤ ((S.filter (fun x ↦ p ∣ L * r + x)).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ r ∈ Finset.range p, ((S.filter (fun x ↦ p ∣ L * r + x)).card : ℝ)) <
        ∑ _r ∈ Finset.range p, (S.card : ℝ) / (p : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne_zero) hno
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp_pos.ne'] at hlt
    have hsumR : ∑ r ∈ Finset.range p, ((S.filter (fun x ↦ p ∣ L * r + x)).card : ℝ) =
        (S.card : ℝ) := by exact_mod_cast hsum
    linarith
  obtain ⟨r, hr_mem, hr_ge⟩ := hex_r
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
  have hcomp : (S.filter (fun x ↦ ¬ p ∣ L * r + x)).card +
      (S.filter (fun x ↦ p ∣ L * r + x)).card = S.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x ↦ p ∣ L * r + x)
  have hcompR : ((S.filter (fun x ↦ ¬ p ∣ L * r + x)).card : ℝ) =
      (S.card : ℝ) - ((S.filter (fun x ↦ p ∣ L * r + x)).card : ℝ) := by
    have : ((S.filter (fun x ↦ ¬ p ∣ L * r + x)).card : ℝ) +
        ((S.filter (fun x ↦ p ∣ L * r + x)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hcomp
    linarith
  rw [hcompR]
  linarith [show (S.card : ℝ) * (1 - 1 / (p : ℝ)) = (S.card : ℝ) - (S.card : ℝ) / (p : ℝ) by ring]

private lemma greedy_sieve_iter {L : ℕ} (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ L)
    (S₀ : Finset ℕ) :
    ∃ (S : Finset ℕ) (a : ℕ → ℕ),
      S ⊆ S₀ ∧
      (S.card : ℝ) ≤ (S₀.card : ℝ) * ∏ p ∈ T, (1 - 1 / (p : ℝ)) ∧
      ∀ x ∈ S₀, x ∉ S → ∃ p ∈ T, p ∣ L * a p + x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨S₀, fun _ ↦ 0, Finset.Subset.rfl, by simp, fun _ _ hx ↦ (hx ‹_›).elim⟩
  | @insert p T' hp ih =>
    have hp_mem := hT p (Finset.mem_insert_self p T')
    have hT'_mem : ∀ q ∈ T', q.Prime ∧ ¬ q ∣ L := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨S', a', hS'_sub, hS'_card, hS'_cov⟩ := ih hT'_mem
    obtain ⟨r, _, hr_le⟩ := greedy_sieve_step hp_mem.1 hp_mem.2 S'
    refine ⟨S'.filter (fun x ↦ ¬ p ∣ L * r + x), Function.update a' p r,
      (Finset.filter_subset _ _).trans hS'_sub, ?_, ?_⟩
    · rw [Finset.prod_insert hp]
      have hnonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_mem.1.two_le
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      calc ((S'.filter (fun x ↦ ¬ p ∣ L * r + x)).card : ℝ)
          ≤ (S'.card : ℝ) * (1 - 1 / (p : ℝ)) := hr_le
        _ ≤ ((S₀.card : ℝ) * ∏ q ∈ T', (1 - 1 / (q : ℝ))) * (1 - 1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hS'_card hnonneg
        _ = (S₀.card : ℝ) * ((1 - 1 / (p : ℝ)) * ∏ q ∈ T', (1 - 1 / (q : ℝ))) := by ring
    · intro x hxS₀ hx_nmem
      by_cases hxS' : x ∈ S'
      · have hdvd : p ∣ L * r + x := by
          by_contra hnd
          exact hx_nmem (Finset.mem_filter.mpr ⟨hxS', hnd⟩)
        exact ⟨p, Finset.mem_insert_self p T', by simpa [Function.update_self] using hdvd⟩
      · obtain ⟨q, hqT', hqdvd⟩ := hS'_cov x hxS₀ hxS'
        have hqp : q ≠ p := fun heq ↦ hp (heq ▸ hqT')
        exact ⟨q, Finset.mem_insert_of_mem hqT',
          by simpa [Function.update_of_ne hqp] using hqdvd⟩

private lemma infinite_prime_gt_not_dvd {N L : ℕ} (hL : L ≠ 0) :
    {q : ℕ | q.Prime ∧ N < q ∧ ¬ q ∣ L}.Infinite := by
  have hsub : {q : ℕ | q.Prime} \ ((Finset.range (N + 1) ∪ L.divisors : Finset ℕ) : Set ℕ) ⊆
      {q : ℕ | q.Prime ∧ N < q ∧ ¬ q ∣ L} := by
    intro q ⟨hq_pr, hq_nmem⟩
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_range,
      Nat.mem_divisors, not_or, not_and] at hq_nmem
    refine ⟨hq_pr, by omega, fun hdvd ↦ hq_nmem.2 hdvd hL⟩
  exact (Nat.infinite_setOfPred_prime.sdiff (Finset.finite_toSet _)).mono hsub

private lemma nth_prime_gt_not_dvd_eq_of_dvd_le {L N : ℕ} (hL : L ≠ 0)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ L → p ≤ N) (i : ℕ) :
    Nat.nth (fun q ↦ q.Prime ∧ N < q ∧ ¬ q ∣ L) i =
      Nat.nth Nat.Prime (N.primeCounting + i) := by
  have hpred : (fun q ↦ q.Prime ∧ N < q ∧ ¬ q ∣ L) = (fun q ↦ q.Prime ∧ N < q) := by
    ext q
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hd ↦ absurd (hdiv q h1 hd) (by omega)⟩⟩
  rw [hpred]
  have hinf : {q : ℕ | q.Prime ∧ N < q}.Infinite := hpred ▸ infinite_prime_gt_not_dvd hL
  set q := Nat.nth (fun q ↦ q.Prime ∧ N < q) i
  have hq : q.Prime ∧ N < q := Nat.nth_mem_of_infinite hinf i
  have hcount_lt : Nat.count (fun q ↦ q.Prime ∧ N < q) q = i := Nat.count_nth_of_infinite hinf i
  have hpart : (Finset.range q).filter Nat.Prime =
      (Finset.range (N + 1)).filter Nat.Prime ∪
        (Finset.range q).filter (fun p ↦ p.Prime ∧ N < p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · intro ⟨hpq, hp⟩
      by_cases hpN : p ≤ N
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨hpq, hp, by omega⟩
    · rintro (⟨hpN, hp⟩ | ⟨hpq, hp, _⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hpq, hp⟩
  have hdisj : Disjoint ((Finset.range (N + 1)).filter Nat.Prime)
      ((Finset.range q).filter (fun p ↦ p.Prime ∧ N < p)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    omega
  have hcnt : Nat.count Nat.Prime q = N.primeCounting + i := by
    rw [Nat.count_eq_card_filter_range, hpart, Finset.card_union_of_disjoint hdisj,
      ← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range, hcount_lt,
      ← Nat.primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]
  rw [← hcnt, Nat.nth_count hq.1]

/-- **Greedy sieve and CRT construction of prime-free blocks**: for any integers $L, N \ge 2$ with
$L$ even, there exist $n \in \mathbb{N}$ and a finite set $Q$ of primes $q > N$ with
$|Q| \le \lfloor L \prod_{p \le N} (1 - 1/p) \rfloor$ (and if every prime divisor of $L$ is at most
$N$, then every $q \in Q$ satisfies $q \le p_{\pi(N) + |Q| - 1}$), such that
$M = (\prod_{3 \le p \le N} p) (\prod_{q \in Q} q)$ satisfies $M \le n < 2M$ and every integer
$x \in [Ln + 1, L(n + 1)]$ is divisible by a prime $p \in \{r \le N : r \text{ prime}\} \cup Q$
with $p < x$, hence is composite. -/
theorem exists_primeFree_block_of_greedy_sieve {L N : ℕ} (hLe : Even L) (hL2 : 2 ≤ L)
    (hN2 : 2 ≤ N) :
    ∃ (n : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ N < q) ∧
      Q.card ≤ Nat.floor ((L : ℝ) *
        ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
      ((∀ p : ℕ, p.Prime → p ∣ L → p ≤ N) →
        ∀ q ∈ Q, q ≤ Nat.nth Nat.Prime (N.primeCounting + Q.card - 1)) ∧
      let M := (∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p) * ∏ q ∈ Q, q
      M ≤ n ∧ n < 2 * M ∧
      (∀ x ∈ Finset.Icc (L * n + 1) (L * (n + 1)),
        ∃ p ∈ (Finset.Icc 1 N).filter Nat.Prime ∪ Q, p < x ∧ p ∣ x) ∧
      (∀ x ∈ Finset.Icc (L * n + 1) (L * (n + 1)), ¬ x.Prime) := by
  have hL_ne : L ≠ 0 := by omega
  set P₃ := (Finset.Icc 3 N).filter Nat.Prime
  set D := P₃.filter (fun p ↦ p ∣ L)
  set U := P₃.filter (fun p ↦ ¬ p ∣ L)
  set D₂ := insert 2 D
  have hD₂ : ∀ p ∈ D₂, p.Prime ∧ p ∣ L := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpD
    · exact ⟨Nat.prime_two, even_iff_two_dvd.mp hLe⟩
    · have := Finset.mem_filter.mp hpD
      exact ⟨(Finset.mem_filter.mp this.1).2, this.2⟩
  have hU : ∀ p ∈ U, p.Prime ∧ ¬ p ∣ L := by
    intro p hp
    have := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp this.1).2, this.2⟩
  set S₀ := (Finset.Icc 1 L).filter (fun x ↦ ∀ p ∈ D₂, ¬ p ∣ x)
  have hS₀_card : (S₀.card : ℝ) = (L : ℝ) * ∏ p ∈ D₂, (1 - 1 / (p : ℝ)) :=
    card_Icc_filter_not_dvd_of_dvd hD₂ ⟨2, Finset.mem_insert_self 2 D⟩
  obtain ⟨S_fin, aU, hS_sub, hS_card, hS_cov⟩ := greedy_sieve_iter U hU S₀
  have hP₁_eq : (Finset.Icc 1 N).filter Nat.Prime = D₂ ∪ U := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, D₂, Finset.mem_insert, D, U, P₃]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hp2 : p = 2
      · exact Or.inl (Or.inl hp2)
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        by_cases hpd : p ∣ L
        · exact Or.inl (Or.inr ⟨⟨⟨hp3, h2⟩, hp⟩, hpd⟩)
        · exact Or.inr ⟨⟨⟨hp3, h2⟩, hp⟩, hpd⟩
    · rintro ((rfl | ⟨⟨⟨hp3, h2⟩, hp⟩, _⟩) | ⟨⟨⟨hp3, h2⟩, hp⟩, _⟩)
      · exact ⟨⟨by omega, hN2⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hD₂U_disj : Disjoint D₂ U := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := hD₂ p hp1
    have h2 := hU p hp2
    exact h2.2 h1.2
  have hk_bound : S_fin.card ≤ Nat.floor ((L : ℝ) *
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) := by
    rw [Nat.le_floor_iff]
    · calc (S_fin.card : ℝ)
          ≤ (S₀.card : ℝ) * ∏ p ∈ U, (1 - 1 / (p : ℝ)) := hS_card
        _ = (L : ℝ) * ((∏ p ∈ D₂, (1 - 1 / (p : ℝ))) * ∏ p ∈ U, (1 - 1 / (p : ℝ))) := by
            rw [hS₀_card, mul_assoc]
        _ = (L : ℝ) * ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
            rw [hP₁_eq, Finset.prod_union hD₂U_disj]
    · refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p hp ↦ ?_)
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
  set k := S_fin.card
  let q_fn : ℕ → ℕ := Nat.nth (fun q ↦ q.Prime ∧ N < q ∧ ¬ q ∣ L)
  have hinf : {q : ℕ | q.Prime ∧ N < q ∧ ¬ q ∣ L}.Infinite := infinite_prime_gt_not_dvd hL_ne
  have hq_inj : Function.Injective q_fn := Nat.nth_injective hinf
  have hq_prop : ∀ i, (q_fn i).Prime ∧ N < q_fn i ∧ ¬ q_fn i ∣ L := Nat.nth_mem_of_infinite hinf
  set Q := (Finset.range k).image q_fn
  have hQ_card : Q.card = k := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_range]
  have hQ_mem : ∀ q ∈ Q, q.Prime ∧ N < q := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(hq_prop i).1, (hq_prop i).2.1⟩
  have hQ_le_nth : (∀ p : ℕ, p.Prime → p ∣ L → p ≤ N) →
      ∀ q ∈ Q, q ≤ Nat.nth Nat.Prime (N.primeCounting + Q.card - 1) := by
    intro hdiv q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hi_lt : i < k := Finset.mem_range.mp hi
    dsimp only [q_fn]
    rw [nth_prime_gt_not_dvd_eq_of_dvd_le hL_ne hdiv i, hQ_card]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  let e_fin := S_fin.equivFin
  let aQ : ℕ → ℕ := fun q ↦
    if hq : q ∈ Q then
      let i := Classical.choose (Finset.mem_image.mp hq)
      let hi := Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp hq)).1
      let y := (e_fin.symm ⟨i, hi⟩ : ℕ)
      let hqp := hq_prop i
      let hcop := hqp.1.coprime_iff_not_dvd.mpr hqp.2.2
      ((Nat.chineseRemainder hcop (q_fn i - y % q_fn i) 0 : ℕ) / L) % q_fn i
    else 0
  let a : ℕ → ℕ := fun p ↦ if p ∈ Q then aQ p else if p ∈ U then aU p else 0
  have haQ_dvd : ∀ i (hi : i < k),
      q_fn i ∣ L * a (q_fn i) + (e_fin.symm ⟨i, hi⟩ : ℕ) := by
    intro i hi
    have hq_mem : q_fn i ∈ Q := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have ha_eq : a (q_fn i) = aQ (q_fn i) := ite_eq_left_iff.mpr fun h ↦ (h hq_mem).elim
    let i' := Classical.choose (Finset.mem_image.mp hq_mem)
    have hi'_spec := Classical.choose_spec (Finset.mem_image.mp hq_mem)
    have hii' : i' = i := hq_inj hi'_spec.2
    have haQ_eq : aQ (q_fn i) =
        ((Nat.chineseRemainder ((hq_prop i').1.coprime_iff_not_dvd.mpr (hq_prop i').2.2)
          (q_fn i' - (e_fin.symm ⟨i', Finset.mem_range.mp hi'_spec.1⟩ : ℕ) % q_fn i')
            0 : ℕ) / L) % q_fn i' := by
      dsimp only [aQ]
      split_ifs
      rfl
    rw [ha_eq, haQ_eq]
    have hy_eq : (e_fin.symm ⟨i', Finset.mem_range.mp hi'_spec.1⟩ : ℕ) =
        (e_fin.symm ⟨i, hi⟩ : ℕ) := by
      congr 2
      exact Fin.ext hii'
    rw [← hy_eq]
    rw (occs := .pos [1]) [← hi'_spec.2]
    set q := q_fn i'
    set y := (e_fin.symm ⟨i', Finset.mem_range.mp hi'_spec.1⟩ : ℕ)
    have hqp := hq_prop i'
    have hcop : q.Coprime L := hqp.1.coprime_iff_not_dvd.mpr hqp.2.2
    let cr := (Nat.chineseRemainder hcop (q - y % q) 0 : ℕ)
    have hcrL : L ∣ cr := Nat.modEq_zero_iff_dvd.mp
      (Nat.chineseRemainder hcop (q - y % q) 0).prop.2
    have hcrq : cr ≡ q - y % q [MOD q] :=
      (Nat.chineseRemainder hcop (q - y % q) 0).prop.1
    have hcr_eq : L * (cr / L) = cr := Nat.mul_div_cancel' hcrL
    have h1 : L * ((cr / L) % q) + y ≡ L * (cr / L) + y [MOD q] :=
      ((Nat.ModEq.refl L).mul (Nat.mod_modEq (cr / L) q)).add_right y
    have h2 : L * (cr / L) + y ≡ (q - y % q) + y [MOD q] :=
      (hcr_eq.symm ▸ hcrq).add_right y
    have h3 : (q - y % q) + y ≡ 0 [MOD q] := by
      have hlt : y % q < q := Nat.mod_lt y hqp.1.pos
      have heq : q - y % q + y = q + q * (y / q) := by
        have := Nat.div_add_mod y q; omega
      rw [heq, Nat.modEq_zero_iff_dvd]
      exact ⟨1 + y / q, by ring⟩
    exact Nat.modEq_zero_iff_dvd.mp ((h1.trans h2).trans h3)
  have hPQ_disj : Disjoint P₃ Q := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have hqN : N < p := (hQ_mem p hp2).2
    omega
  have hPQ_prime : ∀ p ∈ P₃ ∪ Q, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Finset.mem_filter.mp hp1).2
    · exact (hQ_mem p hp2).1
  have hPQ_ne : ∀ p ∈ P₃ ∪ Q, p ≠ 0 := fun p hp ↦ (hPQ_prime p hp).ne_zero
  have hPQ_pair : ((P₃ ∪ Q : Finset ℕ) : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (id p) (id q)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hPQ_prime p hp) (hPQ_prime q hq)).mpr hpq
  let cr_all := Nat.chineseRemainderOfFinset a id (P₃ ∪ Q) hPQ_ne hPQ_pair
  set n₀ := (cr_all : ℕ)
  set M := (∏ p ∈ P₃, p) * ∏ q ∈ Q, q
  have hM_eq : ∏ p ∈ P₃ ∪ Q, p = M := Finset.prod_union hPQ_disj
  have hn₀_lt : n₀ < M := by
    rw [← hM_eq]
    exact Nat.chineseRemainderOfFinset_lt_prod a id hPQ_ne hPQ_pair
  have hM_pos : 0 < M := by
    rw [← hM_eq]
    exact Finset.prod_pos fun p hp ↦ (hPQ_prime p hp).pos
  refine ⟨n₀ + M, Q, hQ_mem, by simpa [hQ_card] using hk_bound, hQ_le_nth, ?_⟩
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have hcov : ∀ x ∈ Finset.Icc (L * (n₀ + M) + 1) (L * (n₀ + M + 1)),
      ∃ p ∈ (Finset.Icc 1 N).filter Nat.Prime ∪ Q, p < x ∧ p ∣ x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    have hmul : L * (n₀ + M + 1) = L * (n₀ + M) + L := by ring
    set y := x - L * (n₀ + M)
    have hy_mem : y ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hx_eq : x = L * (n₀ + M) + y := by omega
    have hn_mod : ∀ p ∈ P₃ ∪ Q, (n₀ + M) ≡ a p [MOD p] := by
      intro p hp
      have hpM : p ∣ M := by
        rw [← hM_eq]
        exact Finset.dvd_prod_of_mem _ hp
      have hM0 : M ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpM
      have h0 := cr_all.prop p hp
      simpa using h0.add hM0
    have hp_lt_x : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime ∪ Q, p < x := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
        by_cases hN2' : N = 2
        · have : p ≤ 2 := hN2' ▸ hpN
          have : 1 ≤ n₀ + M := by omega
          have : 3 ≤ L * (n₀ + M) + 1 := by nlinarith
          omega
        · have hN3 : 2 < N := by omega
          have hprim_lt : N < _root_.primorial N := _root_.lt_primorial_self hN3
          have hprim_eq : _root_.primorial N = 2 * ∏ p ∈ P₃, p := by
            rw [_root_.primorial_eq_prod_primesLE, Nat.primesLE_eq_filter_Icc_one]
            have h2split : (Finset.Icc 1 N).filter Nat.Prime = insert 2 P₃ := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, P₃]
              constructor
              · rintro ⟨⟨hr1, hr2⟩, hrp⟩
                by_cases hr_two : r = 2
                · exact Or.inl hr_two
                · have := hrp.two_le; exact Or.inr ⟨⟨by omega, hr2⟩, hrp⟩
              · rintro (rfl | ⟨⟨hr1, hr2⟩, hrp⟩)
                · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
                · exact ⟨⟨by omega, hr2⟩, hrp⟩
            have h2nmem : 2 ∉ P₃ := by
              simp only [P₃, Finset.mem_filter, Finset.mem_Icc]; omega
            rw [h2split, Finset.prod_insert h2nmem]
          have hprod_le : ∏ p ∈ P₃, p ≤ M :=
            Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq ↦ (hQ_mem q hq).1.pos)
          have h2M_le : 2 * M ≤ L * (n₀ + M) := by
            calc 2 * M ≤ L * M := Nat.mul_le_mul_right M hL2
              _ ≤ L * (n₀ + M) := Nat.mul_le_mul_left L (by omega)
          omega
      · have hqM : p ∣ M :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp2) _
        have hq_le_M : p ≤ M := Nat.le_of_dvd hM_pos hqM
        have h2M_le : 2 * M ≤ L * (n₀ + M) := by
          calc 2 * M ≤ L * M := Nat.mul_le_mul_right M hL2
            _ ≤ L * (n₀ + M) := Nat.mul_le_mul_left L (by omega)
        omega
    by_cases hyS₀ : y ∈ S₀
    · by_cases hySfin : y ∈ S_fin
      · let i := (e_fin ⟨y, hySfin⟩).1
        have hi : i < k := (e_fin ⟨y, hySfin⟩).2
        have hy_eq : y = (e_fin.symm ⟨i, hi⟩ : ℕ) := by
          have h := congrArg Subtype.val (e_fin.symm_apply_apply ⟨y, hySfin⟩)
          exact h.symm
        have hqdvd : q_fn i ∣ L * a (q_fn i) + y := by
          rw [hy_eq]; exact haQ_dvd i hi
        have hq_mem_Q : q_fn i ∈ Q := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
        have hq_mem : q_fn i ∈ (Finset.Icc 1 N).filter Nat.Prime ∪ Q :=
          Finset.mem_union_right _ hq_mem_Q
        have hmod_x : L * (n₀ + M) + y ≡ L * a (q_fn i) + y [MOD q_fn i] :=
          ((Nat.ModEq.refl L).mul (hn_mod _ (Finset.mem_union_right _ hq_mem_Q))).add_right y
        have hqdvd_x : q_fn i ∣ x := by
          rw [hx_eq]
          exact (Nat.ModEq.dvd_iff hmod_x (dvd_refl _)).mpr hqdvd
        exact ⟨q_fn i, hq_mem, hp_lt_x _ hq_mem, hqdvd_x⟩
      · obtain ⟨p, hpU, hpdvd⟩ := hS_cov y hyS₀ hySfin
        have hpP₃ : p ∈ P₃ := (Finset.mem_filter.mp hpU).1
        have hpnQ : p ∉ Q := fun hq ↦ Finset.disjoint_left.mp hPQ_disj hpP₃ hq
        have ha_eq : a p = aU p := by simp [a, hpnQ, hpU]
        have hpdvd' : p ∣ L * a p + y := by rwa [ha_eq]
        have hmod_x : L * (n₀ + M) + y ≡ L * a p + y [MOD p] :=
          ((Nat.ModEq.refl L).mul (hn_mod _ (Finset.mem_union_left _ hpP₃))).add_right y
        have hpdvd_x : p ∣ x := by
          rw [hx_eq]
          exact (Nat.ModEq.dvd_iff hmod_x (dvd_refl _)).mpr hpdvd'
        have hp_mem : p ∈ (Finset.Icc 1 N).filter Nat.Prime ∪ Q := by
          rw [hP₁_eq]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hpU)
        exact ⟨p, hp_mem, hp_lt_x _ hp_mem, hpdvd_x⟩
    · have hexD₂ : ∃ p ∈ D₂, p ∣ y := by
        by_contra hno
        push Not at hno
        exact hyS₀ (Finset.mem_filter.mpr ⟨hy_mem, hno⟩)
      obtain ⟨p, hpD₂, hpdvd_y⟩ := hexD₂
      have hpL : p ∣ L := (hD₂ p hpD₂).2
      have hpdvd_x : p ∣ x := by
        rw [hx_eq]
        exact dvd_add (dvd_mul_of_dvd_left hpL _) hpdvd_y
      have hp_mem : p ∈ (Finset.Icc 1 N).filter Nat.Prime ∪ Q := by
        rw [hP₁_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hpD₂)
      exact ⟨p, hp_mem, hp_lt_x _ hp_mem, hpdvd_x⟩
  refine ⟨hcov, fun x hx ↦ ?_⟩
  obtain ⟨p, hp_mem, hplt, hpdvd⟩ := hcov x hx
  have hp_pr : p.Prime := by
    rcases Finset.mem_union.mp hp_mem with hp1 | hp2
    · exact (Finset.mem_filter.mp hp1).2
    · exact (hQ_mem p hp2).1
  exact Nat.not_prime_of_dvd_of_lt hpdvd hp_pr.two_le hplt

end Nat
