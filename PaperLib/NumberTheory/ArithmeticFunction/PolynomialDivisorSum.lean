module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Polynomial Divisor Sums and Landreau's Pointwise Bound

This module establishes the elementary analytic and modular ingredients behind van der Corput's
logarithmic-power upper bound for sums of the divisor-counting function $\tau(|P(n)|)$ along
integral polynomials $P \in \mathbb{Z}[X]$:

1. **Landreau's pointwise divisor bound (`Nat.exists_dvd_pow_le_card_divisors_le`)**: for every
   $m \ge 1$ and $k \ge 1$, there exists a divisor $d \mid m$ with $d^k \le m$ such that
   $$\tau(m) \le k^k \, \tau(d)^{k(k+1)}.$$
2. **Logarithmic divisor-power reciprocal moments (`Nat.sum_Icc_floor_card_divisors_pow_div_le`)**:
   for every $A \in \mathbb{N}$ and $X \ge 1$,
   $$\sum_{1 \le d \le \lfloor X \rfloor} \frac{\tau(d)^A}{d} \le (1 + \log X)^{2^A}.$$
3. **Separable modular root bounds (`Polynomial.card_roots_mod_le_of_separable`,
   `Polynomial.card_roots_range_mod_le_of_separable`)**: for every nonzero $Q \in \mathbb{Z}[X]$
   whose image in $\mathbb{Q}[X]$ is separable, there exists $C \ge 1$ depending only on $Q$ such
   that the modular root count $N_Q(d) = \#\{x \in \mathbb{Z}/d\mathbb{Z} : Q(x) \equiv 0 \pmod d\}$
   satisfies $N_Q(d) \le C \, \tau(d)^{\deg Q}$ for every $d \ge 1$.
4. **Van der Corput's bound (`Polynomial.exists_sum_Icc_card_divisors_eval_le`)**: for every
   $P \in \mathbb{Z}[X]$, there exists $C \in \mathbb{N}$ such that for all $H \ge 3$,
   $$\sum_{\substack{-H \le n \le H \\ P(n) \neq 0}} \tau(|P(n)|) \le H (\log H)^C.$$
5. **Concrete witnesses and sharpness (`Nat.exists_dvd_pow_le_card_divisors_le_witness_210`,
   `Polynomial.card_roots_mod_le_of_separable_witness_X_sq_add_one`,
   `Polynomial.sum_Icc_card_divisors_eval_X_sq_add_one_three`,
   `Polynomial.not_exists_sum_Icc_card_divisors_eval_le_one`,
   `Polynomial.not_exists_sum_Icc_card_divisors_eval_le_two`)**: explicit verification on composite
   and irreducible data together with sharpness of the threshold $H \ge 3$ at $H = 1$ and $H = 2$.

## Main declarations

* `Nat.exists_dvd_pow_le_card_divisors_le`: Landreau's pointwise divisor compression inequality.
* `Nat.sum_Icc_floor_card_divisors_pow_div_le`: harmonic-weighted divisor moment bound up to
  $\lfloor X \rfloor_+$.
* `Polynomial.eval_map_intCast_zmod_eq_zero_iff`: equivalence between modular polynomial vanishing
  in $\mathbb{Z}/d\mathbb{Z}$ and integer divisibility $d \mid Q(n)$.
* `Polynomial.card_roots_mod_le_of_separable`,
  `Polynomial.card_roots_range_mod_le_of_separable`: divisor-power upper bound on modular root
  counts of separable integral polynomials.
* `Polynomial.exists_sum_Icc_card_divisors_eval_le`: van der Corput's bound for sums of divisor
  counts at polynomial values over $[-H, H]$.
* `Nat.exists_dvd_pow_le_card_divisors_le_witness_210`,
  `Polynomial.card_roots_mod_le_of_separable_witness_X_sq_add_one`,
  `Polynomial.sum_Icc_card_divisors_eval_X_sq_add_one_three`,
  `Polynomial.not_exists_sum_Icc_card_divisors_eval_le_one`,
  `Polynomial.not_exists_sum_Icc_card_divisors_eval_le_two`: concrete witnesses and $H = 1, 2$
  sharpness counterexamples.
-/

@[expose] public section

namespace Nat

section Landreau

private lemma list_prod_le_of_forall₂ {L₁ L₂ : List ℕ} (h : List.Forall₂ (· ≤ ·) L₁ L₂) :
    L₁.prod ≤ L₂.prod := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simpa using Nat.mul_le_mul hab ih

private lemma take_prod_pow_le_prod_of_pairwise {a s : ℕ} {L : List ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hlen : a * s ≤ L.length) :
    (L.take s).prod ^ a ≤ L.prod := by
  induction a generalizing L with
  | zero =>
    rw [pow_zero]
    exact List.one_le_prod fun x hx ↦ hpos x hx
  | succ a ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [List.take_zero, List.prod_nil, one_pow]
      exact List.one_le_prod fun x hx ↦ hpos x hx
    · have hs_le : s ≤ L.length := by
        have : s ≤ a * s + s := Nat.le_add_left s (a * s)
        have hlen' : a * s + s ≤ L.length := by simpa [Nat.succ_mul] using hlen
        exact this.trans hlen'
      have hsplit : L.prod = (L.take s).prod * (L.drop s).prod := by
        conv_lhs => rw [← List.take_append_drop s L, List.prod_append]
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [zero_add, pow_one, hsplit]
        exact Nat.le_mul_of_pos_right _
          (List.one_le_prod fun x hx ↦ hpos x (List.mem_of_mem_drop hx))
      · have hdrop_len : a * s ≤ (L.drop s).length := by
          rw [List.length_drop, Nat.le_sub_iff_add_le hs_le]
          simpa [Nat.succ_mul] using hlen
        have hs_drop : s ≤ (L.drop s).length :=
          le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero ha0)) hdrop_len
        have ih_drop : ((L.drop s).take s).prod ^ a ≤ (L.drop s).prod :=
          ih (hsort.drop) (fun x hx ↦ hpos x (List.mem_of_mem_drop hx)) hdrop_len
        have htake_le : (L.take s).prod ≤ ((L.drop s).take s).prod := by
          have hlen1 : (L.take s).length = s := List.length_take_of_le hs_le
          have hlen2 : ((L.drop s).take s).length = s := List.length_take_of_le hs_drop
          refine list_prod_le_of_forall₂ (List.forall₂_iff_get.mpr ⟨hlen1.trans hlen2.symm, ?_⟩)
          intro i hi₁ _
          rw [hlen1] at hi₁
          have hsi : s + i < L.length := by rw [List.length_drop] at hs_drop; omega
          have hget := (List.pairwise_iff_getElem.mp hsort) i (s + i)
            (lt_of_lt_of_le hi₁ hs_le) hsi (by omega)
          simpa [List.get_eq_getElem, List.getElem_take, List.getElem_drop] using hget
        rw [pow_succ', hsplit]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left htake_le a).trans ih_drop)

private lemma coprime_prod_prime_pow_of_disjoint {S₁ S₂ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime) (hdisj : Disjoint S₁ S₂)
    (f g : ℕ → ℕ) :
    Nat.Coprime (∏ p ∈ S₁, p ^ f p) (∏ q ∈ S₂, q ^ g q) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
  have hne : p ≠ q := fun h ↦ Finset.disjoint_left.mp hdisj hp (h ▸ hq)
  exact ((Nat.coprime_primes (hS₁ p hp) (hS₂ q hq)).mpr hne).pow (f p) (g q)

private lemma card_divisors_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) :
    (∏ p ∈ S, p ^ f p).divisors.card = ∏ p ∈ S, (f p + 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ S, p ^ f p) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
      exact ((Nat.coprime_primes ha_p (hS' q hq)).mpr fun h ↦ ha (h ▸ hq)).pow (f a) (f q)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hcop.card_divisors_mul,
      Nat.divisors_prime_pow ha_p, Finset.card_map, Finset.card_range, ih hS']

/-- **Landreau's pointwise divisor bound**: for every `m ≥ 1` and `k ≥ 1`, there exists a
divisor `d ∣ m` with `d ^ k ≤ m` such that
`(m.divisors.card : ℝ) ≤ (k : ℝ) ^ k * (d.divisors.card : ℝ) ^ (k * (k + 1))`. -/
theorem exists_dvd_pow_le_card_divisors_le (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ d, d ∣ m ∧ d ^ k ≤ m ∧
      (m.divisors.card : ℝ) ≤ (k : ℝ) ^ k * (d.divisors.card : ℝ) ^ (k * (k + 1)) := by
  classical
  let S₁ : Finset ℕ := m.primeFactors.filter fun p ↦ k ≤ m.factorization p
  let S₂ : Finset ℕ := m.primeFactors.filter fun p ↦ m.factorization p < k
  have hS₁_p : ∀ p ∈ S₁, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hS₂_p : ∀ p ∈ S₂, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : S₁ ∪ S₂ = m.primeFactors := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hk_le : k ≤ m.factorization p
      · exact Or.inl ⟨h, hk_le⟩
      · exact Or.inr ⟨h, Nat.lt_of_not_le hk_le⟩
  let u : ℕ → ℕ := fun p ↦ p ^ m.factorization p
  have hu_inj : Set.InjOn u S₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁_m := (Finset.mem_filter.mp hp₁).1
    have hp₁_p : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_m
    have hp₂_p : p₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₂).1
    have he₁ : 0 < m.factorization p₁ :=
      hp₁_p.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp₁_m)
    have hdvd : p₁ ∣ p₂ ^ m.factorization p₂ := by
      dsimp only [u] at heq
      rw [← heq]
      exact dvd_pow_self p₁ he₁.ne'
    exact ((Nat.dvd_prime hp₂_p).mp (hp₁_p.dvd_of_dvd_pow hdvd)).resolve_left hp₁_p.ne_one
  let U : Finset ℕ := S₂.image u
  let L : List ℕ := U.sort (· ≤ ·)
  let r : ℕ := L.length
  let s : ℕ := r / k
  let T₂ : Finset ℕ := S₂.filter fun p ↦ u p ∈ L.take s
  let m₀ : ℕ := ∏ p ∈ S₁, p ^ (m.factorization p / k)
  let v : ℕ := ∏ p ∈ T₂, u p
  have hm_eq : m = (∏ p ∈ S₁, u p) * (∏ p ∈ S₂, u p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Finsupp.prod, m.support_factorization, ← hunion, Finset.prod_union hdisj]
  have hT₂_sub : T₂ ⊆ S₂ := Finset.filter_subset _ _
  have hT₂_p : ∀ p ∈ T₂, p.Prime := fun p hp ↦ hS₂_p p (hT₂_sub hp)
  have hcop : m₀.Coprime v :=
    coprime_prod_prime_pow_of_disjoint hS₁_p hT₂_p (hdisj.mono_right hT₂_sub) _ _
  have hm₀_dvd : m₀ ^ k ∣ ∏ p ∈ S₁, u p := by
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ u fun p _ ↦ ?_
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (Nat.div_mul_le_self (m.factorization p) k)
  have hm₀_dvd1 : m₀ ∣ ∏ p ∈ S₁, u p := (dvd_pow_self m₀ hk.ne').trans hm₀_dvd
  have hv_dvd : v ∣ ∏ p ∈ S₂, u p := by
    rw [← Finset.prod_sdiff hT₂_sub]; exact dvd_mul_left v _
  have hL_nodup : L.Nodup := U.sort_nodup (· ≤ ·)
  have hL_sort : L.Pairwise (· ≤ ·) := U.pairwise_sort (· ≤ ·)
  have hL_mem_U : ∀ x ∈ L, x ∈ U := fun x hx ↦ (U.mem_sort (· ≤ ·)).mp hx
  have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ by
    rcases Finset.mem_image.mp (hL_mem_U x hx) with ⟨p, hp, rfl⟩
    exact Nat.one_le_pow _ _ (hS₂_p p hp).pos
  have hT₂_img : T₂.image u = (L.take s).toFinset := by
    ext x
    simp only [T₂, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    refine ⟨fun ⟨p, ⟨_, hm⟩, heq⟩ ↦ heq ▸ hm, fun hx ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hL_mem_U x (List.mem_of_mem_take hx))
    exact ⟨p, ⟨hp, hx⟩, rfl⟩
  have hv_eq_take : v = (L.take s).prod := by
    have hnd : (L.take s).Nodup := hL_nodup.sublist (List.take_sublist s L)
    calc
      v = ∏ x ∈ T₂.image u, x := (Finset.prod_image (f := id) (hu_inj.mono hT₂_sub)).symm
      _ = ∏ x ∈ (L.take s).toFinset, x := by rw [hT₂_img]
      _ = (L.take s).prod := by simpa [List.map_id] using List.prod_toFinset id hnd
  have hU_eq_prod : ∏ p ∈ S₂, u p = L.prod := by
    have hto : U = L.toFinset := by ext x; simp [L]
    calc
      ∏ p ∈ S₂, u p = ∏ x ∈ U, x := (Finset.prod_image (f := id) hu_inj).symm
      _ = ∏ x ∈ L.toFinset, x := by rw [hto]
      _ = L.prod := by simpa [List.map_id] using List.prod_toFinset id hL_nodup
  have hv_pow_le : v ^ k ≤ ∏ p ∈ S₂, u p := by
    rw [hv_eq_take, hU_eq_prod]
    exact take_prod_pow_le_prod_of_pairwise hL_sort hL_pos (Nat.mul_div_le r k)
  refine ⟨m₀ * v, ?_, ?_, ?_⟩
  · rw [hm_eq]; exact mul_dvd_mul hm₀_dvd1 hv_dvd
  · rw [mul_pow, hm_eq]
    exact Nat.mul_le_mul (Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ pow_pos (hS₁_p p hp).pos _)
      hm₀_dvd) hv_pow_le
  · have hm_card : m.divisors.card =
        (∏ p ∈ S₁, (m.factorization p + 1)) * (∏ p ∈ S₂, (m.factorization p + 1)) := by
      rw [Nat.card_divisors hm.ne', ← hunion, Finset.prod_union hdisj]
    have hm₀_card : m₀.divisors.card = ∏ p ∈ S₁, (m.factorization p / k + 1) :=
      card_divisors_prod_prime_pow hS₁_p _
    have hv_card : v.divisors.card = ∏ p ∈ T₂, (m.factorization p + 1) :=
      card_divisors_prod_prime_pow hT₂_p _
    have hm₀_pos : 1 ≤ m₀.divisors.card := by
      rw [hm₀_card]; exact Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
    have hv_pos : 1 ≤ v.divisors.card := by
      rw [hv_card]; exact Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
    have hS₁_bd : ∏ p ∈ S₁, (m.factorization p + 1) ≤ m₀.divisors.card ^ (k * (k + 1)) := by
      have h1 : ∏ p ∈ S₁, (m.factorization p + 1) ≤ m₀.divisors.card ^ (k + 1) := by
        rw [hm₀_card, ← Finset.prod_pow]
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have hq_pos : 1 ≤ m.factorization p / k :=
          Nat.div_pos (Finset.mem_filter.mp hp).2 hk
        have hmod : m.factorization p < k * (m.factorization p / k + 1) := by
          have := Nat.div_add_mod (m.factorization p) k
          have := Nat.mod_lt (m.factorization p) hk
          nlinarith
        have hk_pow : k ≤ (m.factorization p / k + 1) ^ k :=
          le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) k)
        calc
          m.factorization p + 1 ≤ k * (m.factorization p / k + 1) := hmod
          _ ≤ (m.factorization p / k + 1) ^ k * (m.factorization p / k + 1) :=
            Nat.mul_le_mul_right _ hk_pow
          _ = (m.factorization p / k + 1) ^ (k + 1) := (pow_succ _ k).symm
      exact h1.trans (Nat.pow_le_pow_right hm₀_pos (Nat.le_mul_of_pos_left (k + 1) hk))
    have hS₂_bd : ∏ p ∈ S₂, (m.factorization p + 1) ≤ k ^ k * v.divisors.card ^ (k * (k + 1)) := by
      have hr_eq : S₂.card = r := by
        change S₂.card = L.length
        rw [Finset.length_sort, Finset.card_image_of_injOn hu_inj]
      have hs_eq : T₂.card = s := by
        have hnd : (L.take s).Nodup := hL_nodup.sublist (List.take_sublist s L)
        rw [← Finset.card_image_of_injOn (hu_inj.mono hT₂_sub), hT₂_img,
          List.toFinset_card_of_nodup hnd, List.length_take_of_le (Nat.div_le_self r k)]
      have h2s_le_v : 2 ^ s ≤ v.divisors.card := by
        rw [hv_card, ← hs_eq]
        calc
          2 ^ T₂.card = ∏ _p ∈ T₂, 2 := by simp
          _ ≤ ∏ p ∈ T₂, (m.factorization p + 1) := Finset.prod_le_prod fun p hp ↦ by
            have hp_m := (Finset.mem_filter.mp (hT₂_sub hp)).1
            have := (hT₂_p p hp).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp_m)
            omega
      have hr_bd : r ≤ k * s + k := by
        have hdiv : k * s + r % k = r := Nat.div_add_mod r k
        have hlt : r % k < k := Nat.mod_lt r hk
        omega
      have hkk : k ^ k ≤ 2 ^ (k * k) := by
        rw [mul_comm k k, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      have hS₂_1 : ∏ p ∈ S₂, (m.factorization p + 1) ≤ k ^ r := by
        rw [← hr_eq]
        calc
          ∏ p ∈ S₂, (m.factorization p + 1) ≤ ∏ _p ∈ S₂, k :=
            Finset.prod_le_prod fun p hp ↦ (Finset.mem_filter.mp hp).2
          _ = k ^ S₂.card := by simp
      calc
        ∏ p ∈ S₂, (m.factorization p + 1) ≤ k ^ r := hS₂_1
        _ ≤ k ^ (k * s + k) := Nat.pow_le_pow_right hk hr_bd
        _ = k ^ k * (k ^ k) ^ s := by rw [pow_add, pow_mul, mul_comm]
        _ ≤ k ^ k * (2 ^ (k * k)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkk s)
        _ = k ^ k * (2 ^ s) ^ (k * k) := by rw [← pow_mul, mul_comm (k * k) s, pow_mul]
        _ ≤ k ^ k * v.divisors.card ^ (k * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2s_le_v _)
        _ ≤ k ^ k * v.divisors.card ^ (k * (k + 1)) :=
          Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hv_pos (Nat.mul_le_mul_left k (Nat.le_succ k)))
    have hnat : m.divisors.card ≤ k ^ k * (m₀ * v).divisors.card ^ (k * (k + 1)) := by
      calc
        m.divisors.card
          = (∏ p ∈ S₁, (m.factorization p + 1)) * (∏ p ∈ S₂, (m.factorization p + 1)) :=
            hm_card
        _ ≤ m₀.divisors.card ^ (k * (k + 1)) * (k ^ k * v.divisors.card ^ (k * (k + 1))) :=
          Nat.mul_le_mul hS₁_bd hS₂_bd
        _ = k ^ k * (m₀ * v).divisors.card ^ (k * (k + 1)) := by
          rw [hcop.card_divisors_mul, mul_pow]; ring
    exact_mod_cast hnat

end Landreau

section HarmonicDivisorMoment

open scoped Pointwise in
private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private lemma sum_Icc_sum_divisors_real (M : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors, F a (d / a) =
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a), F a q := by
  have h1 : ∀ d ∈ Finset.Icc 1 M,
      ∑ a ∈ d.divisors, F a (d / a) =
        ∑ a ∈ Finset.Icc 1 M, if a ∣ d then F a (d / a) else 0 := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdM⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨had, _⟩ ↦
      ⟨⟨Nat.pos_of_dvd_of_pos had hd1, (Nat.le_of_dvd hd1 had).trans hdM⟩, had⟩,
      fun ⟨_, had⟩ ↦ ⟨had, by omega⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ ↦ d / a) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2) ha_pos,
      Nat.div_le_div_right hd.1.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter] at hd₁ hd₂
    rw [← Nat.mul_div_cancel' hd₁.2, heq, Nat.mul_div_cancel' hd₂.2]
  · intro q hq
    simp only [Finset.mem_Icc] at hq
    refine ⟨a * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hq.1,
      (Nat.mul_le_mul_left a hq.2).trans (Nat.mul_div_le M a)⟩, dvd_mul_right a q⟩,
      Nat.mul_div_cancel_left q ha_pos⟩

private lemma sum_Icc_card_divisors_pow_div_le_nat {M : ℕ} (hM : 1 ≤ M) (A : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) ^ A / (d : ℝ) ≤
      (1 + Real.log (M : ℝ)) ^ (2 ^ A) := by
  induction A generalizing M with
  | zero =>
    have hharm : ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) ^ 0 / (d : ℝ) = (harmonic M : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_congr rfl fun d _ ↦ by simp [one_div]
    rw [hharm, pow_zero, pow_one]
    exact harmonic_le_one_add_log M
  | succ A ih =>
    have h1 : ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) ^ (A + 1) / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors,
          ((a * (d / a)).divisors.card : ℝ) ^ A / ((a * (d / a) : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      calc
        (d.divisors.card : ℝ) ^ (A + 1) / (d : ℝ)
          = ∑ _a ∈ d.divisors, ((d.divisors.card : ℝ) ^ A / (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ a ∈ d.divisors,
              ((a * (d / a)).divisors.card : ℝ) ^ A / ((a * (d / a) : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
    rw [h1, sum_Icc_sum_divisors_real M (fun a q ↦
      ((a * q).divisors.card : ℝ) ^ A / ((a * q : ℕ) : ℝ))]
    calc
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
          ((a * q).divisors.card : ℝ) ^ A / ((a * q : ℕ) : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
            ((a.divisors.card : ℝ) ^ A / (a : ℝ)) * ((q.divisors.card : ℝ) ^ A / (q : ℝ)) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have hsub : ((a * q).divisors.card : ℝ) ^ A ≤
              (a.divisors.card : ℝ) ^ A * (q.divisors.card : ℝ) ^ A := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast card_divisors_mul_le a q) A
          calc
            ((a * q).divisors.card : ℝ) ^ A / ((a * q : ℕ) : ℝ)
              ≤ ((a.divisors.card : ℝ) ^ A * (q.divisors.card : ℝ) ^ A) /
                  ((a * q : ℕ) : ℝ) := by gcongr
            _ = ((a.divisors.card : ℝ) ^ A / (a : ℝ)) *
                  ((q.divisors.card : ℝ) ^ A / (q : ℝ)) := by push_cast; ring
      _ ≤ (∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) ^ A / (a : ℝ)) *
            (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ A / (q : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self M a)) fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ (1 + Real.log (M : ℝ)) ^ (2 ^ A) * (1 + Real.log (M : ℝ)) ^ (2 ^ A) :=
          mul_le_mul (ih hM) (ih hM) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (1 + Real.log (M : ℝ)) ^ (2 ^ (A + 1)) := by
          rw [← pow_add, _root_.pow_succ, mul_two]

/-- Logarithmic upper bound on the `A`-th divisor-power reciprocal moment up to `⌊X⌋₊`:
for every `A : ℕ` and every real `X ≥ 1`,
`∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d.divisors.card : ℝ) ^ A / (d : ℝ) ≤ (1 + Real.log X) ^ (2 ^ A)`. -/
theorem sum_Icc_floor_card_divisors_pow_div_le (A : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (d.divisors.card : ℝ) ^ A / (d : ℝ) ≤
      (1 + Real.log X) ^ (2 ^ A) := by
  have hfX : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr hX
  have hlog : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X :=
    Real.log_le_log (by positivity) (Nat.floor_le (zero_le_one.trans hX))
  have hnn : 0 ≤ 1 + Real.log (⌊X⌋₊ : ℝ) :=
    add_nonneg zero_le_one (Real.log_natCast_nonneg ⌊X⌋₊)
  exact (sum_Icc_card_divisors_pow_div_le_nat hfX A).trans
    (pow_le_pow_left₀ hnn (by linarith) _)

end HarmonicDivisorMoment

section LandreauWitness

/-- Concrete verification of Landreau's pointwise divisor bound at `m = 210` and `k = 2`. -/
theorem exists_dvd_pow_le_card_divisors_le_witness_210 :
    ∃ d, d ∣ 210 ∧ d ^ 2 ≤ 210 ∧
      ((210 : ℕ).divisors.card : ℝ) ≤ (2 : ℝ) ^ 2 * (d.divisors.card : ℝ) ^ (2 * (2 + 1)) :=
  exists_dvd_pow_le_card_divisors_le 210 2 (by norm_num) (by norm_num)

end LandreauWitness

end Nat

namespace Polynomial

section ModularRoots

private lemma exists_nat_mul_eq_map_int (f : ℚ[X]) :
    ∃ (k : ℕ) (g : ℤ[X]), 0 < k ∧ C (k : ℚ) * f = g.map (Int.castRingHom ℚ) := by
  let k : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hk_pos : 0 < k := Finset.prod_pos fun i _ ↦ (f.coeff i).pos
  let g : ℤ[X] := ∑ i ∈ f.support, monomial i (((k / (f.coeff i).den : ℕ) : ℤ) * (f.coeff i).num)
  refine ⟨k, g, hk_pos, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_map, eq_intCast]
  have hcoeff_g : g.coeff i = ∑ x ∈ f.support,
      (if x = i then ((k / (f.coeff x).den : ℕ) : ℤ) * (f.coeff x).num else 0) := by
    simp only [g, finsetSum_coeff, coeff_monomial_apply]
  rw [hcoeff_g]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hji)
        (fun hi' ↦ absurd hi hi'), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    push_cast
    have hdvd : (f.coeff i).den ∣ k := Finset.dvd_prod_of_mem _ hi
    have hmul_den : (((k / (f.coeff i).den : ℕ) : ℚ) * ((f.coeff i).den : ℚ)) = (k : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc
      (k : ℚ) * f.coeff i = ((k / (f.coeff i).den : ℕ) : ℚ) *
          (((f.coeff i).den : ℚ) * f.coeff i) := by rw [← mul_assoc, hmul_den]
      _ = ((k / (f.coeff i).den : ℕ) : ℚ) * ((f.coeff i).num : ℚ) := by
          rw [mul_comm ((f.coeff i).den : ℚ), Rat.mul_den_eq_num]
  · have hsum0 : (∑ x ∈ f.support, if x = i then
        ((k / (f.coeff x).den : ℕ) : ℤ) * (f.coeff x).num else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hx) hi
    rw [notMem_support_iff.mp hi, mul_zero, hsum0, Int.cast_zero]

private lemma exists_bezout_int_of_separable {Q : ℤ[X]}
    (hQ_sep : (Q.map (Int.castRingHom ℚ)).Separable) :
    ∃ (Δ : ℕ) (A B : ℤ[X]), 0 < Δ ∧ A * Q + B * derivative Q = C (Δ : ℤ) := by
  obtain ⟨a, b, hab⟩ := (separable_def' _).mp hQ_sep
  obtain ⟨k₁, A₁, hk₁, hA₁⟩ := exists_nat_mul_eq_map_int a
  obtain ⟨k₂, B₁, hk₂, hB₁⟩ := exists_nat_mul_eq_map_int b
  refine ⟨k₁ * k₂, C (k₂ : ℤ) * A₁, C (k₁ : ℤ) * B₁, Nat.mul_pos hk₁ hk₂, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map]
  rw [← hA₁, ← hB₁]
  simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul]
  calc
    C (k₂ : ℚ) * (C (k₁ : ℚ) * a) * Q.map (Int.castRingHom ℚ) +
        C (k₁ : ℚ) * (C (k₂ : ℚ) * b) * derivative (Q.map (Int.castRingHom ℚ))
      = C ((k₁ : ℚ) * (k₂ : ℚ)) *
          (a * Q.map (Int.castRingHom ℚ) + b * derivative (Q.map (Int.castRingHom ℚ))) := by
        rw [map_mul]; ring
    _ = C (((k₁ * k₂ : ℕ) : ℚ)) := by rw [hab, mul_one]; norm_cast

/-- Modular vanishing of an integral polynomial `Q` at `(n : ZMod d)` holds if and only if
`(d : ℤ) ∣ Q.eval n`. -/
lemma eval_map_intCast_zmod_eq_zero_iff (Q : ℤ[X]) (d : ℕ) (n : ℤ) :
    (Q.map (Int.castRingHom (ZMod d))).eval (n : ZMod d) = 0 ↔ (d : ℤ) ∣ Q.eval n := by
  rw [eval_intCast_map, Int.cast_id, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

private noncomputable def rootCount (Q : ℤ[X]) (d : ℕ) : ℕ :=
  Nat.card {x : ZMod d // (Q.map (Int.castRingHom (ZMod d))).eval x = 0}

private lemma rootCount_eq_filter_card (Q : ℤ[X]) (d : ℕ) [NeZero d] :
    rootCount Q d =
      ((Finset.univ : Finset (ZMod d)).filter
        fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0).card := by
  rw [rootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma ringHom_eval_map_intCast {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : ℤ[X]) (x : R) :
    (Q.map (Int.castRingHom S)).eval (φ x) = φ ((Q.map (Int.castRingHom R)).eval x) := by
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  rw [eval_map, eval_map, hom_eval₂, hcomp]

private lemma rootCount_mul_of_coprime (Q : ℤ[X]) {a b : ℕ} (hcop : a.Coprime b) :
    rootCount Q (a * b) = rootCount Q a * rootCount Q b := by
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  let φ₁ : ZMod (a * b) →+* ZMod a := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let φ₂ : ZMod (a * b) →+* ZMod b := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  have hequiv : {x : ZMod (a * b) // (Q.map (Int.castRingHom (ZMod (a * b)))).eval x = 0} ≃
      {y : ZMod a // (Q.map (Int.castRingHom (ZMod a))).eval y = 0} ×
        {z : ZMod b // (Q.map (Int.castRingHom (ZMod b))).eval z = 0} :=
    { toFun := fun x ↦
        (⟨φ₁ x.1, by rw [ringHom_eval_map_intCast φ₁ Q x.1, x.2, map_zero]⟩,
         ⟨φ₂ x.1, by rw [ringHom_eval_map_intCast φ₂ Q x.1, x.2, map_zero]⟩)
      invFun := fun yz ↦
        ⟨e.symm (yz.1.1, yz.2.1), by
          apply e.injective
          rw [map_zero]
          ext
          · change φ₁ ((Q.map (Int.castRingHom (ZMod (a * b)))).eval (e.symm (yz.1.1, yz.2.1))) = 0
            rw [← ringHom_eval_map_intCast φ₁ Q _]
            have h1 : φ₁ (e.symm (yz.1.1, yz.2.1)) = yz.1.1 := by simp [φ₁]
            rw [h1, yz.1.2]
          · change φ₂ ((Q.map (Int.castRingHom (ZMod (a * b)))).eval (e.symm (yz.1.1, yz.2.1))) = 0
            rw [← ringHom_eval_map_intCast φ₂ Q _]
            have h2 : φ₂ (e.symm (yz.1.1, yz.2.1)) = yz.2.1 := by simp [φ₂]
            rw [h2, yz.2.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun yz ↦ Prod.ext (Subtype.ext (by simp [φ₁])) (Subtype.ext (by simp [φ₂])) }
  rw [rootCount, rootCount, rootCount, Nat.card_congr hequiv, Nat.card_prod]

private lemma rootCount_eq_prod_primeFactors (Q : ℤ[X]) {d : ℕ} (hd : 0 < d) :
    rootCount Q d = ∏ p ∈ d.primeFactors, rootCount Q (p ^ d.factorization p) := by
  have hm : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      rootCount Q (∏ p ∈ S, p ^ d.factorization p) =
        ∏ p ∈ S, rootCount Q (p ^ d.factorization p) := by
    classical
    intro S hS
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty]
      rw [rootCount]
      have huniq : Unique {x : ZMod 1 // (Q.map (Int.castRingHom (ZMod 1))).eval x = 0} :=
        ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      exact Nat.card_unique
    | @insert a S ha ih =>
      have ha_p : a.Prime := hS a (Finset.mem_insert_self a S)
      have hS' : ∀ p ∈ S, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (a ^ d.factorization a) (∏ p ∈ S, p ^ d.factorization p) := by
        refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
        exact ((Nat.coprime_primes ha_p (hS' q hq)).mpr fun h ↦ ha (h ▸ hq)).pow _ _
      rw [Finset.prod_insert ha, Finset.prod_insert ha, rootCount_mul_of_coprime Q hcop, ih hS']
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  exact hm d.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma int_taylor_expansion (Q : ℤ[X]) (x₁ u : ℤ) :
    ∃ S : ℤ, Q.eval (x₁ + u) = Q.eval x₁ + u * Q.derivative.eval x₁ + u ^ 2 * S := by
  let T := Q.taylor x₁
  have hev' : Q.eval (x₁ + u) = T.eval u := by
    dsimp only [T]
    rw [taylor_apply, eval_comp, eval_add, eval_X, eval_C, add_comm]
  let S : ℤ := ∑ i ∈ (T.support.filter (2 ≤ ·)), T.coeff i * u ^ (i - 2)
  refine ⟨S, ?_⟩
  rw [hev', eval_eq_sum, sum_def]
  have hpart : T.support = (T.support.filter (· < 2)) ∪ (T.support.filter (2 ≤ ·)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro h
      exact (lt_or_ge i 2).imp (fun hi ↦ ⟨h, hi⟩) (fun hi ↦ ⟨h, hi⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (T.support.filter (· < 2)) (T.support.filter (2 ≤ ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hlow : ∑ i ∈ T.support.filter (· < 2), T.coeff i * u ^ i =
      Q.eval x₁ + u * Q.derivative.eval x₁ := by
    have hsub : T.support.filter (· < 2) ⊆ {0, 1} := fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [Finset.sum_subset hsub (fun i hi₁ hi₂ ↦ by
      have hi0 : i ∉ T.support := fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁
        exact hi₂ (Finset.mem_filter.mpr ⟨h, by rcases hi₁ with rfl | rfl <;> omega⟩)
      simp [notMem_support_iff.mp hi0]), Finset.sum_pair (by decide)]
    simp [T, taylor_coeff_zero, taylor_coeff_one, mul_comm]
  have hhigh : ∑ i ∈ T.support.filter (2 ≤ ·), T.coeff i * u ^ i = u ^ 2 * S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
    calc
      T.coeff i * u ^ i = T.coeff i * (u ^ 2 * u ^ (i - 2)) := by
        rw [← pow_add, Nat.add_sub_cancel' hi2]
      _ = u ^ 2 * (T.coeff i * u ^ (i - 2)) := by ring
  rw [hpart, Finset.sum_union hdisj, hlow, hhigh]

private lemma prime_pow_sub_dvd_of_taylor {Q A B : ℤ[X]} {Δ p e : ℕ}
    (hp : p.Prime) (hΔ : 0 < Δ) (hbez : A * Q + B * derivative Q = C (Δ : ℤ))
    (he : Δ.factorization p + 1 ≤ e) {x₁ x₂ : ℤ}
    (hx₁ : (p ^ e : ℤ) ∣ Q.eval x₁) (hx₂ : (p ^ e : ℤ) ∣ Q.eval x₂)
    (hcong : (p ^ (Δ.factorization p + 1) : ℤ) ∣ x₂ - x₁) :
    (p ^ (e - Δ.factorization p) : ℤ) ∣ x₂ - x₁ := by
  let v := Δ.factorization p
  set u := x₂ - x₁
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · simp [hu0]
  have hndvd_deriv : ¬ (p ^ (v + 1) : ℤ) ∣ Q.derivative.eval x₁ := by
    intro hd
    have hbez_ev : A.eval x₁ * Q.eval x₁ + B.eval x₁ * Q.derivative.eval x₁ = (Δ : ℤ) := by
      simpa using congrArg (eval x₁) hbez
    have hdvd_Δ : p ^ (v + 1) ∣ Δ := Int.ofNat_dvd.mp <| by
      rw [← hbez_ev]
      exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow (p : ℤ) he).trans hx₁) _)
        (dvd_mul_of_dvd_right hd _)
    have hle : v + 1 ≤ Δ.factorization p := (hp.pow_dvd_iff_le_factorization hΔ.ne').mp hdvd_Δ
    omega
  have hderiv_ne : Q.derivative.eval x₁ ≠ 0 := fun h0 ↦ hndvd_deriv (by simp [h0])
  let w := (Q.derivative.eval x₁).natAbs.factorization p
  have hw_le : w ≤ v := by
    by_contra hlt
    have hv1_le : v + 1 ≤ w := Nat.lt_of_not_le hlt
    exact hndvd_deriv (Int.ofNat_dvd_left.mpr ((pow_dvd_pow p hv1_le).trans
      (Nat.ordProj_dvd _ p)))
  let k := u.natAbs.factorization p
  have hu_nat_ne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu_ne
  have hk_ge : v + 1 ≤ k :=
    (hp.pow_dvd_iff_le_factorization hu_nat_ne).mp (Int.ofNat_dvd_left.mp hcong)
  obtain ⟨S, hS⟩ := int_taylor_expansion Q x₁ u
  have hx₂_eq : x₁ + u = x₂ := by simp [u]
  rw [hx₂_eq] at hS
  have hdvd_diff : (p ^ e : ℤ) ∣ u * Q.derivative.eval x₁ + u ^ 2 * S := by
    have hsub : Q.eval x₂ - Q.eval x₁ = u * Q.derivative.eval x₁ + u ^ 2 * S := by linarith
    rw [← hsub]
    exact dvd_sub hx₂ hx₁
  have he_le : e ≤ k + w := by
    by_contra hlt
    have hkw1 : k + w + 1 ≤ e := Nat.lt_of_not_le hlt
    have hdiv_all : (p ^ (k + w + 1) : ℤ) ∣ u * Q.derivative.eval x₁ + u ^ 2 * S :=
      (pow_dvd_pow (p : ℤ) hkw1).trans hdvd_diff
    have hp_u : p ^ k ∣ u.natAbs := Nat.ordProj_dvd _ p
    have hdiv_u2 : (p ^ (k + w + 1) : ℤ) ∣ u ^ 2 * S := by
      have h1 : (p ^ (k + w + 1) : ℤ) ∣ (p ^ (2 * k) : ℤ) := pow_dvd_pow (p : ℤ) (by omega)
      have h2 : (p ^ (2 * k) : ℤ) ∣ u ^ 2 := by
        rw [two_mul, pow_add, sq]
        exact mul_dvd_mul (Int.ofNat_dvd_left.mpr hp_u) (Int.ofNat_dvd_left.mpr hp_u)
      exact h1.trans (dvd_mul_of_dvd_left h2 S)
    have hnat_lin : p ^ (k + w + 1) ∣ (u * Q.derivative.eval x₁).natAbs :=
      Int.ofNat_dvd_left.mp ((dvd_add_left hdiv_u2).mp hdiv_all)
    have hprod_ne : (u * Q.derivative.eval x₁).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (mul_ne_zero hu_ne hderiv_ne)
    have hfac_le := (hp.pow_dvd_iff_le_factorization hprod_ne).mp hnat_lin
    rw [Int.natAbs_mul,
      Nat.factorization_mul hu_nat_ne (Int.natAbs_ne_zero.mpr hderiv_ne)] at hfac_le
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac_le
    omega
  exact Int.ofNat_dvd_left.mpr ((pow_dvd_pow p (by omega : e - v ≤ k)).trans (Nat.ordProj_dvd _ p))

private lemma zmod_eval_zero_iff_pow_dvd {Q : ℤ[X]} {p e : ℕ} [NeZero (p ^ e)] (x : ZMod (p ^ e)) :
    (Q.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0 ↔ (p ^ e : ℤ) ∣ Q.eval (x.val : ℤ) := by
  have hx : ((x.val : ℤ) : ZMod (p ^ e)) = x := by simp
  conv_lhs => rw [← hx]
  exact eval_map_intCast_zmod_eq_zero_iff Q (p ^ e) (x.val : ℤ)

private lemma rootCount_prime_pow_le_of_dvd {Q A B : ℤ[X]} {Δ p e : ℕ}
    (hp : p.Prime) (hΔ : 0 < Δ) (hbez : A * Q + B * derivative Q = C (Δ : ℤ)) :
    rootCount Q (p ^ e) ≤ p ^ (2 * Δ.factorization p + 1) := by
  let v := Δ.factorization p
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let _ : NeZero (p ^ (v + 1)) := ⟨pow_ne_zero (v + 1) hp.ne_zero⟩
  rw [rootCount_eq_filter_card]
  by_cases he : e ≤ v
  · calc
      ((Finset.univ : Finset (ZMod (p ^ e))).filter _).card
        ≤ (Finset.univ : Finset (ZMod (p ^ e))).card := Finset.card_filter_le _ _
      _ = p ^ e := ZMod.card (p ^ e)
      _ ≤ p ^ (2 * v + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  · have he_ge : v + 1 ≤ e := Nat.lt_of_not_le he
    let S := (Finset.univ : Finset (ZMod (p ^ e))).filter
      fun x ↦ (Q.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0
    let π : ZMod (p ^ e) → ZMod (p ^ (v + 1)) :=
      ZMod.castHom (Nat.pow_dvd_pow p he_ge) (ZMod (p ^ (v + 1)))
    have hfib : ∀ y ∈ S.image π, (S.filter (fun x ↦ π x = y)).card ≤ p ^ v := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x₁, hx₁, rfl⟩
      have hx₁_eval := (zmod_eval_zero_iff_pow_dvd x₁).mp (Finset.mem_filter.mp hx₁).2
      have hdvd_fib : ∀ x ∈ S.filter (fun z ↦ π z = π x₁), p ^ (e - v) ∣ (x - x₁).val := by
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hx_eval := (zmod_eval_zero_iff_pow_dvd x).mp (Finset.mem_filter.mp hxS).2
        have hcong : (p ^ (v + 1) : ℤ) ∣ (x.val : ℤ) - (x₁.val : ℤ) := by
          rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
            Int.cast_natCast, Int.cast_natCast]
          simpa [π, ZMod.castHom_apply] using sub_eq_zero.mpr (Finset.mem_filter.mp hx).2
        have hdvd := prime_pow_sub_dvd_of_taylor hp hΔ hbez he_ge hx₁_eval hx_eval hcong
        rw [← Int.natCast_pow] at hdvd
        have h0 : (((x.val : ℤ) - (x₁.val : ℤ) : ℤ) : ZMod (p ^ (e - v))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        let π₂ : ZMod (p ^ e) →+* ZMod (p ^ (e - v)) :=
          ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le e v)) (ZMod (p ^ (e - v)))
        have hπ₂_val : ∀ z : ZMod (p ^ e), π₂ z = (z.val : ZMod (p ^ (e - v))) := fun z ↦ by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          exact map_natCast π₂ z.val
        have hcast : ((x - x₁).val : ZMod (p ^ (e - v))) = 0 := by
          calc
            ((x - x₁).val : ZMod (p ^ (e - v))) = π₂ (x - x₁) := (hπ₂_val (x - x₁)).symm
            _ = π₂ x - π₂ x₁ := map_sub π₂ x x₁
            _ = (((x.val : ℤ) - (x₁.val : ℤ) : ℤ) : ZMod (p ^ (e - v))) := by
              rw [hπ₂_val x, hπ₂_val x₁, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            _ = 0 := h0
        exact (ZMod.natCast_eq_zero_iff (x - x₁).val (p ^ (e - v))).mp hcast
      let f : ZMod (p ^ e) → ℕ := fun x ↦ (x - x₁).val / p ^ (e - v)
      have hinj : Set.InjOn f (S.filter (fun x ↦ π x = π x₁)) := by
        intro a ha b hb hab
        have hval_eq : (a - x₁).val = (b - x₁).val := by
          calc
            (a - x₁).val = p ^ (e - v) * f a := (Nat.mul_div_cancel' (hdvd_fib a ha)).symm
            _ = p ^ (e - v) * f b := by rw [hab]
            _ = (b - x₁).val := Nat.mul_div_cancel' (hdvd_fib b hb)
        exact sub_left_inj.mp (by
          rw [← ZMod.natCast_zmod_val (a - x₁), ← ZMod.natCast_zmod_val (b - x₁), hval_eq])
      have himg_sub : (S.filter (fun x ↦ π x = π x₁)).image f ⊆ Finset.range (p ^ v) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
        refine Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos (e - v))).mpr ?_)
        have hmul : p ^ e = p ^ v * p ^ (e - v) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        simpa [← hmul] using ZMod.val_lt (x - x₁)
      calc
        (S.filter (fun x ↦ π x = π x₁)).card
          = ((S.filter (fun x ↦ π x = π x₁)).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ v)).card := Finset.card_le_card himg_sub
        _ = p ^ v := Finset.card_range _
    calc
      S.card ≤ p ^ v * (S.image π).card := Finset.card_le_mul_card_image S (p ^ v) hfib
      _ ≤ p ^ v * (Finset.univ : Finset (ZMod (p ^ (v + 1)))).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_univ _)
      _ = p ^ (2 * v + 1) := by
        rw [Finset.card_univ, ZMod.card, ← pow_add]; ring_nf

private lemma rootCount_prime_pow_le_natDegree {Q A B : ℤ[X]} {Δ p e : ℕ}
    (hp : p.Prime) (hΔ : 0 < Δ) (hbez : A * Q + B * derivative Q = C (Δ : ℤ))
    (hp_ndvd : ¬ p ∣ Δ) (he : 1 ≤ e) :
    rootCount Q (p ^ e) ≤ Q.natDegree := by
  have hv0 : Δ.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Fact p.Prime := ⟨hp⟩
  let π : ZMod (p ^ e) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt he)) (ZMod p)
  have hle_p : rootCount Q (p ^ e) ≤ rootCount Q p := by
    rw [rootCount_eq_filter_card, rootCount_eq_filter_card]
    refine Finset.card_le_card_of_injOn π (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [ringHom_eval_map_intCast π Q x, hx.2, map_zero]⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      have hcong : (p ^ (Δ.factorization p + 1) : ℤ) ∣ (x₂.val : ℤ) - (x₁.val : ℤ) := by
        rw [hv0, zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
        simpa [π, ZMod.castHom_apply] using sub_eq_zero.mpr heq.symm
      have hdvd := prime_pow_sub_dvd_of_taylor hp hΔ hbez (by rw [hv0]; exact he)
        ((zmod_eval_zero_iff_pow_dvd x₁).mp hx₁.2) ((zmod_eval_zero_iff_pow_dvd x₂).mp hx₂.2)
        hcong
      rw [hv0, Nat.sub_zero, ← Int.natCast_pow] at hdvd
      have heq_mod : (x₂.val : ZMod (p ^ e)) = (x₁.val : ZMod (p ^ e)) := by
        rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod (p ^ e)),
          ← Int.cast_natCast (R := ZMod (p ^ e)), ← Int.cast_sub,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hdvd
      simpa [ZMod.natCast_zmod_val] using heq_mod.symm
  have hQ_mod_ne : Q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hbez
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h0, mul_zero,
      ← derivative_map, h0, derivative_zero, mul_zero, add_zero, Polynomial.map_C,
      eq_intCast, Int.cast_natCast] at hmap
    have hcoeff := congrArg (fun f : (ZMod p)[X] ↦ f.coeff 0) hmap
    simp only [coeff_zero, coeff_C_zero] at hcoeff
    have hΔ0 : (Δ : ZMod p) = 0 := by simpa using hcoeff.symm
    exact hp_ndvd ((ZMod.natCast_eq_zero_iff Δ p).mp hΔ0)
  have hcard_p : rootCount Q p ≤ Q.natDegree := by
    rw [rootCount_eq_filter_card]
    have hsub : (Finset.univ : Finset (ZMod p)).filter
        (fun x ↦ (Q.map (Int.castRingHom (ZMod p))).eval x = 0) ⊆
        (Q.map (Int.castRingHom (ZMod p))).roots.toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hQ_mod_ne).mpr (Finset.mem_filter.mp hx).2)
    calc
      ((Finset.univ : Finset (ZMod p)).filter _).card
        ≤ (Q.map (Int.castRingHom (ZMod p))).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q.map (Int.castRingHom (ZMod p))).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Q.map (Int.castRingHom (ZMod p))).natDegree := card_roots' _
      _ ≤ Q.natDegree := natDegree_map_le
  exact hle_p.trans hcard_p

private lemma two_pow_card_primeFactors_le_card_divisors {a : ℕ} (ha : a ≠ 0) :
    2 ^ a.primeFactors.card ≤ a.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s ↦ ∏ p ∈ s, p)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨(Finset.prod_dvd_prod_of_subset s a.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd a), ha⟩
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    have h₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁ hp)
    have h₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂ hp)
    rw [← h₁, ← h₂]
    exact congrArg Nat.primeFactors h

/-- **Separable modular root bound (`ZMod d` form)**: for any nonzero `Q : ℤ[X]` whose
rationalization `Q.map (Int.castRingHom ℚ)` is separable, there exists `C ≥ 1` such that for
every `d ≥ 1` (`[NeZero d]`), the number of roots of `Q` in `ZMod d` is bounded by
`C * (d.divisors.card : ℝ) ^ Q.natDegree`. -/
theorem card_roots_mod_le_of_separable {Q : ℤ[X]} (hQ_ne : Q ≠ 0)
    (hQ_sep : (Q.map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) [NeZero d],
      (((Finset.univ : Finset (ZMod d)).filter
        fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0).card : ℝ) ≤
        C * (d.divisors.card : ℝ) ^ Q.natDegree := by
  rcases eq_or_ne Q.natDegree 0 with hg0 | hg_ne
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hg0
    have hc_ne : c ≠ 0 := fun h0 ↦ hQ_ne (hc ▸ h0 ▸ C_0)
    refine ⟨max 1 (c.natAbs : ℝ), le_max_left 1 _, fun d _ ↦ ?_⟩
    rw [hg0, pow_zero, mul_one]
    by_cases hd_dvd : (d : ℤ) ∣ c
    · have hd_le : d ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne)
        (Int.ofNat_dvd_left.mp hd_dvd)
      calc
        (((Finset.univ : Finset (ZMod d)).filter _).card : ℝ)
          ≤ ((Finset.univ : Finset (ZMod d)).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = (d : ℝ) := by simp [Finset.card_univ, ZMod.card]
        _ ≤ (c.natAbs : ℝ) := by exact_mod_cast hd_le
        _ ≤ max 1 (c.natAbs : ℝ) := le_max_right 1 _
    · have hempty : ((Finset.univ : Finset (ZMod d)).filter
          fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        rw [← hc, Polynomial.map_C, eval_C, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hd_dvd
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact le_trans zero_le_one (le_max_left 1 _)
  · obtain ⟨Δ, A, B, hΔ, hbez⟩ := exists_bezout_int_of_separable hQ_sep
    let C₀ : ℕ := ∏ p ∈ Δ.primeFactors, p ^ (2 * Δ.factorization p + 1)
    have hC₀_pos : 1 ≤ C₀ := Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    refine ⟨(C₀ : ℝ), by exact_mod_cast hC₀_pos, fun d _ ↦ ?_⟩
    have hd_pos : 0 < d := NeZero.pos d
    rw [← rootCount_eq_filter_card, rootCount_eq_prod_primeFactors Q hd_pos]
    let D₁ := d.primeFactors.filter (· ∣ Δ)
    let D₂ := d.primeFactors.filter (fun p ↦ ¬ p ∣ Δ)
    have hpart : d.primeFactors = D₁ ∪ D₂ := by
      ext p; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint D₁ D₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hprod₁ : ∏ p ∈ D₁, rootCount Q (p ^ d.factorization p) ≤ C₀ := by
      have hsub : D₁ ⊆ Δ.primeFactors := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp_d, hp_Δ⟩
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp_d, hp_Δ, hΔ.ne'⟩
      calc
        ∏ p ∈ D₁, rootCount Q (p ^ d.factorization p)
          ≤ ∏ p ∈ D₁, p ^ (2 * Δ.factorization p + 1) := Finset.prod_le_prod fun p hp ↦
            rootCount_prime_pow_le_of_dvd
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hΔ hbez
        _ ≤ ∏ p ∈ Δ.primeFactors, p ^ (2 * Δ.factorization p + 1) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
              Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hprod₂ : ∏ p ∈ D₂, rootCount Q (p ^ d.factorization p) ≤
        d.divisors.card ^ Q.natDegree := by
      calc
        ∏ p ∈ D₂, rootCount Q (p ^ d.factorization p)
          ≤ ∏ _p ∈ D₂, Q.natDegree := Finset.prod_le_prod fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hp_d, hp_ndvd⟩
            have hp_p := Nat.prime_of_mem_primeFactors hp_d
            exact rootCount_prime_pow_le_natDegree hp_p hΔ hbez hp_ndvd
              (hp_p.factorization_pos_of_dvd hd_pos.ne' (Nat.dvd_of_mem_primeFactors hp_d))
        _ = Q.natDegree ^ D₂.card := by simp
        _ ≤ (2 ^ Q.natDegree) ^ D₂.card := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ ≤ (2 ^ Q.natDegree) ^ d.primeFactors.card :=
            Nat.pow_le_pow_right (pow_pos (by decide) _)
              (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (2 ^ d.primeFactors.card) ^ Q.natDegree := by
            rw [← pow_mul, mul_comm Q.natDegree _, pow_mul]
        _ ≤ d.divisors.card ^ Q.natDegree :=
            Nat.pow_le_pow_left (two_pow_card_primeFactors_le_card_divisors hd_pos.ne') _
    have hnat : ∏ p ∈ d.primeFactors, rootCount Q (p ^ d.factorization p) ≤
        C₀ * d.divisors.card ^ Q.natDegree := by
      rw [hpart, Finset.prod_union hdisj]
      exact Nat.mul_le_mul hprod₁ hprod₂
    exact_mod_cast hnat

/-- **Separable modular root bound (`Finset.range d` form)**: for any nonzero `Q : ℤ[X]` whose
rationalization `Q.map (Int.castRingHom ℚ)` is separable, there exists `C ≥ 1` such that for
every `d ≥ 1`, `# {r ∈ [0, d) : d ∣ Q(r)} ≤ C * (d.divisors.card : ℝ) ^ Q.natDegree`. -/
theorem card_roots_range_mod_le_of_separable {Q : ℤ[X]} (hQ_ne : Q ≠ 0)
    (hQ_sep : (Q.map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
      (((Finset.range d).filter fun r : ℕ ↦ (d : ℤ) ∣ Q.eval (r : ℤ)).card : ℝ) ≤
        C * (d.divisors.card : ℝ) ^ Q.natDegree := by
  obtain ⟨C, hC, hbd⟩ := card_roots_mod_le_of_separable hQ_ne hQ_sep
  refine ⟨C, hC, fun d hd ↦ ?_⟩
  let _ : NeZero d := ⟨by omega⟩
  have hcard : ((Finset.range d).filter fun r : ℕ ↦ (d : ℤ) ∣ Q.eval (r : ℤ)).card =
      ((Finset.univ : Finset (ZMod d)).filter
        fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0).card := by
    refine Finset.card_bij (fun r _ ↦ (r : ZMod d)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨Finset.mem_univ _, by
        simpa using (eval_map_intCast_zmod_eq_zero_iff Q d (r : ℤ)).mpr hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < d := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < d := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      simpa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using congrArg ZMod.val heq
    · intro x hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
        ZMod.natCast_zmod_val x⟩
      have hx0 : (Q.map (Int.castRingHom (ZMod d))).eval ((x.val : ℤ) : ZMod d) = 0 := by
        simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2
      exact (eval_map_intCast_zmod_eq_zero_iff Q d (x.val : ℤ)).mp hx0
  rw [hcard]
  exact hbd d

end ModularRoots

section VanDerCorput

private lemma card_divisors_pow_le (a M : ℕ) :
    (a ^ M).divisors.card ≤ a.divisors.card ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, pow_succ]
    refine (Nat.divisors_mul _ _ ▸ Finset.card_mul_le).trans ?_
    exact Nat.mul_le_mul_right _ ih

private lemma card_Icc_filter_zmod_eq_le (H d : ℕ) (hd : 1 ≤ d) (x : ZMod d) :
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x)).card ≤
      (2 * H) / d + 1 := by
  let _ : NeZero d := ⟨by omega⟩
  let f : ℤ → ℕ := fun n ↦ (n + H).toNat / d
  have hinj : Set.InjOn f
      ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hmod_nat : ((n₁ + H).toNat : ZMod d) = ((n₂ + H).toNat : ZMod d) := by
      have h1 : ((n₁ + H).toNat : ZMod d) = ((n₁ + H : ℤ) : ZMod d) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      have h2 : ((n₂ + H).toNat : ZMod d) = ((n₂ + H : ℤ) : ZMod d) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [h1, h2]
      push_cast
      rw [hn₁.2, hn₂.2]
    have hrem : (n₁ + H).toNat % d = (n₂ + H).toNat % d := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val hmod_nat
    have hto : (n₁ + H).toNat = (n₂ + H).toNat := by
      calc
        (n₁ + H).toNat = d * f n₁ + (n₁ + H).toNat % d := (Nat.div_add_mod _ d).symm
        _ = d * f n₂ + (n₂ + H).toNat % d := by rw [heq, hrem]
        _ = (n₂ + H).toNat := Nat.div_add_mod _ d
    omega
  have himg : ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x)).image f ⊆
      Finset.range ((2 * H) / d + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  calc
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x)).card
      = (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter
          (fun n : ℤ ↦ (n : ZMod d) = x)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((2 * H) / d + 1)).card := Finset.card_le_card himg
    _ = (2 * H) / d + 1 := Finset.card_range _

private lemma card_Icc_filter_dvd_eval_le (Q : ℤ[X]) (H d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (d : ℤ) ∣ Q.eval n)).card ≤
      ((Finset.univ : Finset (ZMod d)).filter
        fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0).card * ((2 * H) / d + 1) := by
  let S := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (d : ℤ) ∣ Q.eval n)
  let R := (Finset.univ : Finset (ZMod d)).filter
    fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0
  have hsub : S ⊆ R.biUnion fun x ↦
      (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_biUnion.mpr ⟨(n : ZMod d),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eval_map_intCast_zmod_eq_zero_iff Q d n).mpr hn.2⟩,
      Finset.mem_filter.mpr ⟨hn.1, rfl⟩⟩
  calc
    S.card ≤ (R.biUnion fun x ↦
        (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x ∈ R, ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n : ℤ ↦ (n : ZMod d) = x)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ R, ((2 * H) / d + 1) :=
      Finset.sum_le_sum fun x _ ↦ card_Icc_filter_zmod_eq_le H d hd x
    _ = R.card * ((2 * H) / d + 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma exists_separable_reduction {P : ℤ[X]} (hP_deg : 1 ≤ P.natDegree) :
    ∃ (Q : ℤ[X]) (k_R M : ℕ), Q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
      (Q.map (Int.castRingHom ℚ)).Separable ∧ 0 < k_R ∧ 1 ≤ M ∧
      (∀ n : ℤ, P.eval n ≠ 0 → Q.eval n ≠ 0) ∧
      (∀ n : ℤ, P.eval n ∣ (k_R : ℤ) * Q.eval n ^ M) := by
  let P_rat : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_deg
  have hP_rat_ne : P_rat ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP_ne
  have hP_nunit : ¬ IsUnit P_rat := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg : P_rat.natDegree = P.natDegree := by
      dsimp only [P_rat]
      exact natDegree_map_eq_of_injective Int.cast_injective P
    omega
  let fac : Multiset ℚ[X] := UniqueFactorizationMonoid.normalizedFactors P_rat
  let s : Multiset ℚ[X] := fac.dedup
  let Q_rat : ℚ[X] := s.prod
  have hs_irr : ∀ f ∈ s, Irreducible f := fun f hf ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor f (Multiset.mem_dedup.mp hf)
  have hs_norm : ∀ f ∈ s, normalize f = f := fun f hf ↦
    UniqueFactorizationMonoid.normalize_normalized_factor f (Multiset.mem_dedup.mp hf)
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hfac0 : fac = 0 := Multiset.dedup_eq_zero.mp hs0
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hP_rat_ne
    change Associated fac.prod P_rat at hassoc
    rw [hfac0, Multiset.prod_zero] at hassoc
    exact hP_nunit (hassoc.isUnit_iff.mp isUnit_one)
  have hQ_rat_ne : Q_rat ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hs_irr 0 h0).ne_zero rfl
  have hQ_rat_fac : UniqueFactorizationMonoid.normalizedFactors Q_rat = s := by
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s hs_irr]
    exact (Multiset.map_congr rfl hs_norm).trans (Multiset.map_id s)
  have hQ_rat_sep : Q_rat.Separable := by
    refine PerfectField.separable_iff_squarefree.mpr ?_
    rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hQ_rat_ne, hQ_rat_fac]
    exact Multiset.nodup_dedup fac
  have hQ_rat_deg : 1 ≤ Q_rat.natDegree := by
    obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hs_ne
    exact Nat.succ_le_of_lt ((hs_irr f hf).natDegree_pos.trans_le
      (Polynomial.natDegree_le_of_dvd (Multiset.dvd_prod hf) hQ_rat_ne))
  have hQ_dvd_P : Q_rat ∣ P_rat := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hQ_rat_ne hP_rat_ne, hQ_rat_fac]
    exact Multiset.dedup_le fac
  let M : ℕ := max 1 fac.card
  have hP_dvd_QM : P_rat ∣ Q_rat ^ M := by
    have hmul_dvd : ∀ m : Multiset ℚ[X], (∀ f ∈ m, f ∣ Q_rat) → m.prod ∣ Q_rat ^ m.card := by
      intro m hm
      induction m using Multiset.induction with
      | empty => simp
      | @cons f m ih =>
        rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul (hm f (Multiset.mem_cons_self _ _))
          (ih fun g hg ↦ hm g (Multiset.mem_cons_of_mem hg))
    have hfac_dvd := hmul_dvd fac fun f hf ↦ Multiset.dvd_prod (Multiset.mem_dedup.mpr hf)
    exact ((UniqueFactorizationMonoid.prod_normalizedFactors hP_rat_ne).dvd_iff_dvd_left.mp
      hfac_dvd).trans (pow_dvd_pow Q_rat (le_max_right 1 fac.card))
  obtain ⟨k_Q, Q, hk_Q, hQ_map⟩ := exists_nat_mul_eq_map_int Q_rat
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h0' := hQ_map
    rw [h0, Polynomial.map_zero, mul_eq_zero] at h0'
    rcases h0' with hC | hQr
    · have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hC
      simp [hk_Q.ne'] at this
    · exact hQ_rat_ne hQr
  have hQ_deg : 1 ≤ Q.natDegree := by
    rw [← natDegree_map_eq_of_injective Int.cast_injective Q (f := Int.castRingHom ℚ),
      ← hQ_map, natDegree_C_mul (Nat.cast_ne_zero.mpr hk_Q.ne')]
    exact hQ_rat_deg
  have hQ_sep : (Q.map (Int.castRingHom ℚ)).Separable := by
    rw [← hQ_map]
    have hc_sep : (C (k_Q : ℚ)).Separable :=
      (separable_C (k_Q : ℚ)).mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hk_Q.ne'))
    have hc_cop : IsCoprime (C (k_Q : ℚ)) Q_rat :=
      ⟨C (k_Q : ℚ)⁻¹, 0, by
        rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_Q.ne'), C_1]⟩
    exact hc_sep.mul hQ_rat_sep hc_cop
  obtain ⟨T_rat, hPT⟩ := hQ_dvd_P
  obtain ⟨k_T, T, hk_T, hT_map⟩ := exists_nat_mul_eq_map_int T_rat
  have hQT : C ((k_T * k_Q : ℕ) : ℤ) * P = Q * T := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_mul, ← hQ_map, ← hT_map, Polynomial.map_C,
      eq_intCast, Int.cast_natCast, Nat.cast_mul]
    change C ((k_T : ℚ) * (k_Q : ℚ)) * P_rat = C (k_Q : ℚ) * Q_rat * (C (k_T : ℚ) * T_rat)
    rw [hPT, C_mul]
    ring
  obtain ⟨R_rat, hQR⟩ := hP_dvd_QM
  obtain ⟨k_R, R, hk_R, hR_map⟩ := exists_nat_mul_eq_map_int R_rat
  have hPR : C (k_R : ℤ) * Q ^ M = P * (C ((k_Q ^ M : ℕ) : ℤ) * R) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_mul,
      ← hQ_map, ← hR_map, Polynomial.map_C, Polynomial.map_C, eq_intCast, eq_intCast,
      Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, mul_pow, ← C_pow]
    change C (k_R : ℚ) * (C ((k_Q : ℚ) ^ M) * Q_rat ^ M) =
      P_rat * (C ((k_Q : ℚ) ^ M) * (C (k_R : ℚ) * R_rat))
    rw [hQR]
    ring
  refine ⟨Q, k_R, M, hQ_ne, hQ_deg, hQ_sep, hk_R, le_max_left 1 _, ?_, ?_⟩
  · intro n hn hQn
    have hev := congrArg (eval n) hQT
    simp only [eval_mul, eval_C, hQn, zero_mul, mul_eq_zero] at hev
    rcases hev with hk0 | hPn
    · exact absurd hk0 (Int.natCast_ne_zero.mpr (Nat.mul_pos hk_T hk_Q).ne')
    · exact hn hPn
  · intro n
    have hev := congrArg (eval n) hPR
    simp only [eval_mul, eval_pow, eval_C] at hev
    exact ⟨((k_Q ^ M : ℕ) : ℤ) * R.eval n, by simpa [mul_assoc] using hev⟩

private lemma eval_natAbs_le_coeff_sum_mul_pow (Q : ℤ[X]) (H : ℕ) (hH : 1 ≤ H)
    {n : ℤ} (hn : n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ)) :
    (Q.eval n).natAbs ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).natAbs) *
      H ^ Q.natDegree := by
  have hn_le : n.natAbs ≤ H := by rw [Finset.mem_Icc] at hn; omega
  rw [eval_eq_sum_range]
  calc
    (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * n ^ i).natAbs
      ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i * n ^ i).natAbs :=
        Int.natAbs_sum_le _ _
    _ = ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).natAbs * n.natAbs ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).natAbs * H ^ Q.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
        exact (Nat.pow_le_pow_left hn_le i).trans
          (Nat.pow_le_pow_right hH (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).natAbs) * H ^ Q.natDegree :=
        (Finset.sum_mul _ _ _).symm

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  simpa using Real.log_lt_log (Real.exp_pos 1) h1

private lemma exists_pow_log_three_ge (M : ℝ) : ∃ C : ℕ, M ≤ (Real.log 3) ^ C := by
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt M one_lt_log_three
  exact ⟨C, hC.le⟩

/-- **Van der Corput's bound**: for every integral polynomial `P : ℤ[X]`, there exists
`C : ℕ` such that for all `H : ℕ` with `3 ≤ H`,
$$\sum_{\substack{-H \le n \le H \\ P(n) \neq 0}} \tau(|P(n)|) \le H (\log H)^C.$$ -/
theorem exists_sum_Icc_card_divisors_eval_le (P : ℤ[X]) :
    ∃ C : ℕ, ∀ H : ℕ, 3 ≤ H →
      ∑ n ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n ↦ P.eval n ≠ 0),
        ((P.eval n).natAbs.divisors.card : ℝ) ≤ (H : ℝ) * (Real.log H) ^ C := by
  rcases eq_or_ne P 0 with rfl | hP_ne
  · exact ⟨0, fun H _ ↦ by simp⟩
  by_cases hP_deg : P.natDegree = 0
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hP_deg
    obtain ⟨C, hC⟩ := exists_pow_log_three_ge (3 * (c.natAbs.divisors.card : ℝ))
    refine ⟨C, fun H hH ↦ ?_⟩
    have hpow_ge : (Real.log 3) ^ C ≤ (Real.log (H : ℝ)) ^ C := pow_le_pow_left₀
      (le_trans zero_le_one one_lt_log_three.le)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hH)) C
    calc
      ∑ n ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n ↦ P.eval n ≠ 0),
          ((P.eval n).natAbs.divisors.card : ℝ)
        = ∑ n ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n ↦ P.eval n ≠ 0),
            (c.natAbs.divisors.card : ℝ) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← hc, eval_C]
      _ ≤ ∑ _n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (c.natAbs.divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) * (c.natAbs.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (H : ℝ)) * (c.natAbs.divisors.card : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [Int.card_Icc]
          have hcard : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by omega
          rw [hcard, Int.toNat_natCast]
          exact_mod_cast (by omega : 2 * H + 1 ≤ 3 * H)
      _ = (H : ℝ) * (3 * (c.natAbs.divisors.card : ℝ)) := by ring
      _ ≤ (H : ℝ) * (Real.log (H : ℝ)) ^ C :=
          mul_le_mul_of_nonneg_left (hC.trans hpow_ge) (Nat.cast_nonneg H)
  · have hP_deg_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_deg
    obtain ⟨Q, k_R, M, hQ_ne, hQ_deg, hQ_sep, hk_R, hM_pos, hQ_nz, hP_dvd⟩ :=
      exists_separable_reduction hP_deg_pos
    obtain ⟨C_Q, hC_Q_ge, hroot_bd⟩ := card_roots_mod_le_of_separable hQ_ne hQ_sep
    let g := Q.natDegree
    let B_Q : ℕ := ∑ i ∈ Finset.range (g + 1), (Q.coeff i).natAbs
    have hB_Q_pos : 1 ≤ B_Q := Nat.le_trans
      (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hQ_ne))
      (Finset.single_le_sum (f := fun i ↦ (Q.coeff i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self g)))
    let A : ℕ := M * (g * (g + 1))
    let K : ℕ := 2 ^ (A + g)
    let C₁ : ℝ := (k_R.divisors.card : ℝ) * ((g : ℝ) ^ g) ^ M
    let C_all : ℝ := C₁ * C_Q * (2 + (B_Q : ℝ)) * (2 + Real.log (B_Q : ℝ)) ^ K
    obtain ⟨C₀, hC₀⟩ := exists_pow_log_three_ge C_all
    refine ⟨K + C₀, fun H hH ↦ ?_⟩
    have hH1 : 1 ≤ H := by omega
    have hQ_bd : ∀ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (Q.eval n).natAbs ≤ (B_Q * H) ^ g :=
      fun n hn ↦ calc
        (Q.eval n).natAbs ≤ B_Q * H ^ g := eval_natAbs_le_coeff_sum_mul_pow Q H hH1 hn
        _ ≤ B_Q ^ g * H ^ g := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) B_Q)
        _ = (B_Q * H) ^ g := (mul_pow B_Q H g).symm
    let S := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n ↦ P.eval n ≠ 0)
    have hterm_exists : ∀ n ∈ S, ∃ d ∈ Finset.Icc 1 (B_Q * H),
        (d : ℤ) ∣ Q.eval n ∧
          ((P.eval n).natAbs.divisors.card : ℝ) ≤ C₁ * (d.divisors.card : ℝ) ^ A := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hQn_pos : 0 < (Q.eval n).natAbs := Int.natAbs_pos.mpr (hQ_nz n hn.2)
      obtain ⟨d, hd_dvd, hdk_le, htau_le⟩ :=
        Nat.exists_dvd_pow_le_card_divisors_le (Q.eval n).natAbs g hQn_pos hQ_deg
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hQn_pos
      have hd_le_BH : d ≤ B_Q * H := by
        by_contra hlt
        exact absurd (Nat.pow_lt_pow_left (Nat.lt_of_not_le hlt) (by omega))
          (Nat.not_lt.mpr (hdk_le.trans (hQ_bd n hn.1)))
      refine ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le_BH⟩, Int.ofNat_dvd_left.mpr hd_dvd, ?_⟩
      have hP_dvd_nat : (P.eval n).natAbs ∣ k_R * (Q.eval n).natAbs ^ M := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (hP_dvd n)
      have htau_P_le : (P.eval n).natAbs.divisors.card ≤
          k_R.divisors.card * (Q.eval n).natAbs.divisors.card ^ M := by
        calc
          (P.eval n).natAbs.divisors.card
            ≤ (k_R * (Q.eval n).natAbs ^ M).divisors.card := Finset.card_le_card
              (Nat.divisors_subset_of_dvd (Nat.mul_pos hk_R (pow_pos hQn_pos M)).ne' hP_dvd_nat)
          _ ≤ k_R.divisors.card * ((Q.eval n).natAbs ^ M).divisors.card :=
              Nat.divisors_mul _ _ ▸ Finset.card_mul_le
          _ ≤ k_R.divisors.card * (Q.eval n).natAbs.divisors.card ^ M :=
              Nat.mul_le_mul_left _ (card_divisors_pow_le _ M)
      have htau_M : ((Q.eval n).natAbs.divisors.card : ℝ) ^ M ≤
          ((g : ℝ) ^ g) ^ M * (d.divisors.card : ℝ) ^ A := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) htau_le M
        rw [mul_pow, ← pow_mul (d.divisors.card : ℝ)] at h
        refine h.trans_eq ?_
        congr 2
        simp only [A]
        ring
      calc
        ((P.eval n).natAbs.divisors.card : ℝ)
          ≤ (k_R.divisors.card : ℝ) * ((Q.eval n).natAbs.divisors.card : ℝ) ^ M := by
            exact_mod_cast htau_P_le
        _ ≤ (k_R.divisors.card : ℝ) * (((g : ℝ) ^ g) ^ M * (d.divisors.card : ℝ) ^ A) :=
            mul_le_mul_of_nonneg_left htau_M (Nat.cast_nonneg _)
        _ = C₁ * (d.divisors.card : ℝ) ^ A := by simp [C₁, mul_assoc]
    have hsum_step1 : ∑ n ∈ S, ((P.eval n).natAbs.divisors.card : ℝ) ≤
        C₁ * ∑ d ∈ Finset.Icc 1 (B_Q * H), (d.divisors.card : ℝ) ^ A *
          (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n ↦ (d : ℤ) ∣ Q.eval n)).card : ℝ) := by
      have hpoint : ∑ n ∈ S, ((P.eval n).natAbs.divisors.card : ℝ) ≤
          ∑ n ∈ S, C₁ * ∑ d ∈ Finset.Icc 1 (B_Q * H),
            (if (d : ℤ) ∣ Q.eval n then (d.divisors.card : ℝ) ^ A else 0) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨d, hd_mem, hd_dvd, hbd⟩ := hterm_exists n hn
        refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        simpa [hd_dvd] using Finset.single_le_sum
          (f := fun d' : ℕ ↦ if (d' : ℤ) ∣ Q.eval n then (d'.divisors.card : ℝ) ^ A else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) hd_mem
      calc
        ∑ n ∈ S, ((P.eval n).natAbs.divisors.card : ℝ)
          ≤ C₁ * ∑ n ∈ S, ∑ d ∈ Finset.Icc 1 (B_Q * H),
              (if (d : ℤ) ∣ Q.eval n then (d.divisors.card : ℝ) ^ A else 0) := by
            simpa [Finset.mul_sum] using hpoint
        _ ≤ C₁ * ∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ∑ d ∈ Finset.Icc 1 (B_Q * H),
              (if (d : ℤ) ∣ Q.eval n then (d.divisors.card : ℝ) ^ A else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                split_ifs <;> positivity) (by positivity)
        _ = C₁ * ∑ d ∈ Finset.Icc 1 (B_Q * H), (d.divisors.card : ℝ) ^ A *
              (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter
                (fun n ↦ (d : ℤ) ∣ Q.eval n)).card : ℝ) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum_step2 : ∑ d ∈ Finset.Icc 1 (B_Q * H), (d.divisors.card : ℝ) ^ A *
          (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun n ↦ (d : ℤ) ∣ Q.eval n)).card : ℝ) ≤
        C_Q * (2 + (B_Q : ℝ)) * (H : ℝ) *
          ∑ d ∈ Finset.Icc 1 (B_Q * H), (d.divisors.card : ℝ) ^ (A + g) / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_le : d ≤ B_Q * H := (Finset.mem_Icc.mp hd).2
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      let _ : NeZero d := ⟨by omega⟩
      have hdiv_real : (((2 * H) / d + 1 : ℕ) : ℝ) ≤ (2 + (B_Q : ℝ)) * (H : ℝ) / (d : ℝ) := by
        have hnat_div : ((2 * H / d : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (d : ℝ) :=
          (le_div_iff₀ hd_real_pos).mpr (by exact_mod_cast Nat.div_mul_le_self (2 * H) d)
        have h1_le : (1 : ℝ) ≤ (B_Q : ℝ) * (H : ℝ) / (d : ℝ) :=
          (le_div_iff₀ hd_real_pos).mpr (by
            rw [one_mul]
            exact_mod_cast hd_le)
        push_cast
        calc
          ((2 * H / d : ℕ) : ℝ) + 1 ≤ 2 * (H : ℝ) / (d : ℝ) + (B_Q : ℝ) * (H : ℝ) / (d : ℝ) :=
            add_le_add hnat_div h1_le
          _ = (2 + (B_Q : ℝ)) * (H : ℝ) / (d : ℝ) := by ring
      calc
        (d.divisors.card : ℝ) ^ A *
            (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter
              (fun n ↦ (d : ℤ) ∣ Q.eval n)).card : ℝ)
          ≤ (d.divisors.card : ℝ) ^ A *
              ((((Finset.univ : Finset (ZMod d)).filter
                  fun x ↦ (Q.map (Int.castRingHom (ZMod d))).eval x = 0).card : ℝ) *
                (((2 * H) / d + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
              (by exact_mod_cast card_Icc_filter_dvd_eval_le Q H d hd_pos) (by positivity)
        _ ≤ (d.divisors.card : ℝ) ^ A *
              ((C_Q * (d.divisors.card : ℝ) ^ g) * ((2 + (B_Q : ℝ)) * (H : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hroot_bd d) hdiv_real (by positivity) (by positivity)) (by positivity)
        _ = C_Q * (2 + (B_Q : ℝ)) * (H : ℝ) * ((d.divisors.card : ℝ) ^ (A + g) / (d : ℝ)) := by
            rw [pow_add]; ring
    have hmom : ∑ d ∈ Finset.Icc 1 (B_Q * H), (d.divisors.card : ℝ) ^ (A + g) / (d : ℝ) ≤
        (1 + Real.log ((B_Q * H : ℕ) : ℝ)) ^ K := by
      have hfloor : ⌊((B_Q * H : ℕ) : ℝ)⌋₊ = B_Q * H := Nat.floor_natCast _
      conv_lhs => rw [← hfloor]
      exact Nat.sum_Icc_floor_card_divisors_pow_div_le (A + g) (X := ((B_Q * H : ℕ) : ℝ))
        (by exact_mod_cast (by nlinarith : 1 ≤ B_Q * H))
    have hlog_H : 1 ≤ Real.log (H : ℝ) :=
      one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hH))
    have hlog_BH : 1 + Real.log ((B_Q * H : ℕ) : ℝ) ≤
        (2 + Real.log (B_Q : ℝ)) * Real.log (H : ℝ) := by
      have hBQ_pos : (0 : ℝ) < (B_Q : ℝ) := Nat.cast_pos.mpr hB_Q_pos
      have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
      have hBQ_log_nn : 0 ≤ Real.log (B_Q : ℝ) := Real.log_natCast_nonneg B_Q
      push_cast
      rw [Real.log_mul hBQ_pos.ne' hH_pos.ne']
      nlinarith
    have hlog_pow : (1 + Real.log ((B_Q * H : ℕ) : ℝ)) ^ K ≤
        (2 + Real.log (B_Q : ℝ)) ^ K * (Real.log (H : ℝ)) ^ K :=
      (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) hlog_BH K).trans_eq
        (mul_pow _ _ K)
    have hC₀_bd : C_all ≤ (Real.log (H : ℝ)) ^ C₀ :=
      hC₀.trans (pow_le_pow_left₀ (le_trans zero_le_one one_lt_log_three.le)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hH)) C₀)
    calc
      ∑ n ∈ S, ((P.eval n).natAbs.divisors.card : ℝ)
        ≤ C₁ * (C_Q * (2 + (B_Q : ℝ)) * (H : ℝ) *
            ∑ d ∈ Finset.Icc 1 (B_Q * H), (d.divisors.card : ℝ) ^ (A + g) / (d : ℝ)) :=
          hsum_step1.trans (mul_le_mul_of_nonneg_left hsum_step2 (by positivity))
      _ ≤ C₁ * (C_Q * (2 + (B_Q : ℝ)) * (H : ℝ) * (1 + Real.log ((B_Q * H : ℕ) : ℝ)) ^ K) := by
          gcongr
      _ ≤ C₁ * (C_Q * (2 + (B_Q : ℝ)) * (H : ℝ) *
            ((2 + Real.log (B_Q : ℝ)) ^ K * (Real.log (H : ℝ)) ^ K)) := by
          gcongr
      _ = (H : ℝ) * (C_all * (Real.log (H : ℝ)) ^ K) := by
          simp only [C_all]; ring
      _ ≤ (H : ℝ) * ((Real.log (H : ℝ)) ^ C₀ * (Real.log (H : ℝ)) ^ K) := by
          gcongr
      _ = (H : ℝ) * (Real.log (H : ℝ)) ^ (K + C₀) := by
          rw [← pow_add, add_comm C₀ K]

end VanDerCorput

section Witnesses

/-- Concrete witness instantiating `Polynomial.card_roots_mod_le_of_separable` on the
irreducible polynomial `Q = X ^ 2 + 1`, together with exact root counts modulo `5` and `25`. -/
theorem card_roots_mod_le_of_separable_witness_X_sq_add_one :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) [NeZero d],
      (((Finset.univ : Finset (ZMod d)).filter
        fun x ↦ ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod d))).eval x = 0).card : ℝ) ≤
        C * (d.divisors.card : ℝ) ^ (X ^ 2 + 1 : ℤ[X]).natDegree) ∧
    ((Finset.univ : Finset (ZMod 5)).filter
      fun x ↦ ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 5))).eval x = 0).card = 2 ∧
    ((Finset.univ : Finset (ZMod 25)).filter
      fun x ↦ ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 25))).eval x = 0).card = 2 := by
  have hne : (X ^ 2 + 1 : ℤ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
    simp at this
  have hsep : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [separable_def']
    refine ⟨1, C (-(1 : ℚ) / 2) * X, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      derivative_add, derivative_X_pow, derivative_one, add_zero]
    rw [one_mul, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have hc : C (-(1 : ℚ) / 2) + C (-(1 : ℚ) / 2) = -1 := by rw [← C_add]; norm_num
    calc
      X ^ 2 + 1 + C (-(1 : ℚ) / 2) * X * (C (2 : ℚ) * X)
        = X ^ 2 + 1 + (C (-(1 : ℚ) / 2) + C (-(1 : ℚ) / 2)) * X ^ 2 := by rw [C_ofNat]; ring
      _ = 1 := by rw [hc]; ring
  refine ⟨card_roots_mod_le_of_separable hne hsep, ?_, ?_⟩
  · have hev : ∀ x : ZMod 5,
        ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 5))).eval x = x ^ 2 + 1 := fun x ↦ by simp
    simp only [hev]; decide
  · have hev : ∀ x : ZMod 25,
        ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 25))).eval x = x ^ 2 + 1 := fun x ↦ by simp
    simp only [hev]; decide

/-- Concrete evaluation of the polynomial divisor sum for `P = X ^ 2 + 1` at `H = 3`, equal to
`τ(10) + τ(5) + τ(2) + τ(1) + τ(2) + τ(5) + τ(10) = 17`. -/
theorem sum_Icc_card_divisors_eval_X_sq_add_one_three :
    ∑ n ∈ (Finset.Icc (-3 : ℤ) 3).filter (fun n ↦ (X ^ 2 + 1 : ℤ[X]).eval n ≠ 0),
      (((X ^ 2 + 1 : ℤ[X]).eval n).natAbs.divisors.card : ℝ) = 17 := by
  have hev : ∀ n : ℤ, (X ^ 2 + 1 : ℤ[X]).eval n = n ^ 2 + 1 := fun n ↦ by simp
  simp only [hev]
  norm_cast

/-- Sharpness witness at `H = 1`: for `P = X + C 4`, the divisor sum over `[-1, 1]` equals `7`,
whereas `(1 : ℝ) * (Real.log 1) ^ C ≤ 1` for every `C : ℕ`. -/
theorem not_exists_sum_Icc_card_divisors_eval_le_one :
    ∃ P : ℤ[X], P ≠ 0 ∧ ∀ K : ℕ, ¬ (∑ n ∈ (Finset.Icc (-1 : ℤ) 1).filter (fun n ↦ P.eval n ≠ 0),
      ((P.eval n).natAbs.divisors.card : ℝ) ≤ (1 : ℝ) * (Real.log 1) ^ K) := by
  refine ⟨X + C 4, ?_, fun K hle ↦ ?_⟩
  · intro h0
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
    simp at this
  · have hsum : ∑ n ∈ (Finset.Icc (-1 : ℤ) 1).filter (fun n ↦ (X + C 4 : ℤ[X]).eval n ≠ 0),
        (((X + C 4 : ℤ[X]).eval n).natAbs.divisors.card : ℝ) = 7 := by
      have hev : ∀ n : ℤ, (X + C 4 : ℤ[X]).eval n = n + 4 := fun n ↦ by simp
      simp only [hev]
      norm_cast
    rw [hsum, Real.log_one] at hle
    rcases eq_or_ne K 0 with rfl | hK
    · norm_num at hle
    · rw [zero_pow hK, mul_zero] at hle; norm_num at hle

/-- Sharpness witness at `H = 2`: for `P = X + C 4`, the divisor sum over `[-2, 2]` equals `13`,
whereas `(2 : ℝ) * (Real.log 2) ^ C ≤ 2` for every `C : ℕ`. -/
theorem not_exists_sum_Icc_card_divisors_eval_le_two :
    ∃ P : ℤ[X], P ≠ 0 ∧ ∀ K : ℕ, ¬ (∑ n ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun n ↦ P.eval n ≠ 0),
      ((P.eval n).natAbs.divisors.card : ℝ) ≤ (2 : ℝ) * (Real.log 2) ^ K) := by
  refine ⟨X + C 4, ?_, fun K hle ↦ ?_⟩
  · intro h0
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
    simp at this
  · have hsum : ∑ n ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun n ↦ (X + C 4 : ℤ[X]).eval n ≠ 0),
        (((X + C 4 : ℤ[X]).eval n).natAbs.divisors.card : ℝ) = 13 := by
      have hev : ∀ n : ℤ, (X + C 4 : ℤ[X]).eval n = n + 4 := fun n ↦ by simp
      simp only [hev]
      norm_cast
    have hpow_le : (Real.log 2) ^ K ≤ 1 :=
      pow_le_one₀ (Real.log_nonneg (by norm_num)) (Real.log_two_lt_d9.le.trans (by norm_num))
    rw [hsum] at hle
    linarith

end Witnesses

end Polynomial
