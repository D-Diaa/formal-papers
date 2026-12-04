module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Shifted-Prime Divisor Reciprocal Bounds and Pollack's Divisibility Estimate

This module establishes reusable elementary and sieve-theoretic estimates for primes dividing
shifted integers $p + 1$, finite-product divisor factorization, ordered factorizations into
factors strictly greater than $1$, and Pollack's upper bounds on squarefree integers $V$ with
$d \mid \sigma_1(V)$:

- **Shifted-prime Brun--Titchmarsh reciprocal bound**: `Nat.sum_inv_primesLE_dvd_add_one_le`
  bounds $\sum_{p \le \lfloor Z \rfloor_+,\, w \mid p + 1} 1/p \le 111 (\log\log Z) / \varphi(w)$
  for $w \ge 1$ and $Z \ge e^e$, and `Nat.div_totient_le_exp_two_mul_cardFactors_div` bounds
  $w / \varphi(w) \le \exp(2 \Omega(w) / y)$ when every prime factor of $w \ne 0$ exceeds
  $y \ge 2$.
- **Divisor factorization over finite products**: `Nat.dvd_finset_prod_exists_factor` decomposes
  any divisor $d \mid \prod_{i \in S} a_i$ into factors $f_i \mid a_i$ with
  $\prod_{i \in S} f_i = d$.
- **Ordered factorizations into integers $> 1$**: `Nat.orderedGtOneFactorizations d`
  constructs the finite set of ordered lists $L$ with $\prod L = d$ and all entries $> 1$
  (empty at $d = 0$), together with `Nat.mem_orderedGtOneFactorizations`,
  `Nat.length_le_cardFactors_of_mem_orderedGtOneFactorizations`, and
  `Nat.card_orderedGtOneFactorizations_le` bounding its size by $\Omega(d)^{\Omega(d)}$ without
  squarefree assumptions.
- **Pollack's $d \mid \sigma_1(V)$ estimates**: `Nat.card_filter_squarefree_dvd_sigma_le` and
  `Nat.sum_inv_filter_squarefree_dvd_sigma_le` bound the count up to $Z \le X$ and the reciprocal
  sum up to $X \ge e^e$ of squarefree $V$ with $d \mid \sigma_1(V)$.

## Main declarations

- `Nat.sum_inv_primesLE_dvd_add_one_le`, `Nat.div_totient_le_exp_two_mul_cardFactors_div`
- `Nat.dvd_finset_prod_exists_factor`
- `Nat.orderedGtOneFactorizations`, `Nat.orderedGtOneFactorizations_def`,
  `Nat.orderedGtOneFactorizations_zero`, `Nat.orderedGtOneFactorizations_one`,
  `Nat.mem_orderedGtOneFactorizations`, `Nat.mem_orderedGtOneFactorizations_six`,
  `Nat.not_mem_orderedGtOneFactorizations_six`,
  `Nat.length_le_cardFactors_of_mem_orderedGtOneFactorizations`,
  `Nat.card_orderedGtOneFactorizations_le`
- `ArithmeticFunction.sigma_one_eq_prod_add_one_of_squarefree`
- `Nat.card_filter_squarefree_dvd_sigma_le`, `Nat.sum_inv_filter_squarefree_dvd_sigma_le`
-/

@[expose] public section

open Finset

namespace ArithmeticFunction

/-- For any squarefree natural number $V$, $\sigma_1(V) = \prod_{p \mid V} (p + 1)$. -/
theorem sigma_one_eq_prod_add_one_of_squarefree {V : ℕ} (hV : Squarefree V) :
    sigma 1 V = ∏ p ∈ V.primeFactors, (p + 1) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hV.ne_zero]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hfac : V.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hV hp_prime (Nat.dvd_of_mem_primeFactors hp)
  simp [hfac, Finset.sum_range_succ, Nat.add_comm]

end ArithmeticFunction

namespace Nat

/-! ### Shifted-prime Brun--Titchmarsh reciprocal and totient bounds -/

private lemma one_le_log_log_of_exp_exp_le {Z : ℝ} (hZ : Real.exp (Real.exp 1) ≤ Z) :
    1 ≤ Real.log (Real.log Z) := by
  have hlogZ : Real.exp 1 ≤ Real.log Z := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogZ

private lemma totient_le_sub_one {w : ℕ} (hw : 2 ≤ w) : w.totient ≤ w - 1 := by
  have hsub : (range w).filter (w.Coprime ·) ⊆ Ico 1 w := fun k hk ↦ by
    rcases mem_filter.mp hk with ⟨hk_range, hcop⟩
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hk0 ↦ ?_, mem_range.mp hk_range⟩
    rw [hk0, Nat.coprime_zero_right] at hcop
    omega
  simpa [Nat.totient_eq_card_coprime, Nat.card_Ico] using card_le_card hsub

/-- Brun--Titchmarsh reciprocal bound for primes $p \le \lfloor Z \rfloor_+$ with $w \mid p + 1$:
for every $w \ge 1$ and $Z \ge e^e$,
$\sum_{p \le \lfloor Z \rfloor_+,\, w \mid p + 1} \frac{1}{p} \le
\frac{111 \log \log Z}{\varphi(w)}$. -/
theorem sum_inv_primesLE_dvd_add_one_le {w : ℕ} (hw : 1 ≤ w) {Z : ℝ}
    (hZ : Real.exp (Real.exp 1) ≤ Z) :
    ∑ p ∈ (primesLE ⌊Z⌋₊).filter (fun p ↦ w ∣ p + 1), (1 / (p : ℝ)) ≤
      111 * Real.log (Real.log Z) / (w.totient : ℝ) := by
  have hll : 1 ≤ Real.log (Real.log Z) := one_le_log_log_of_exp_exp_le hZ
  have htp : (0 : ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have hZ_nn : 0 ≤ Z := (Real.exp_pos _).le.trans hZ
  let S := (primesLE ⌊Z⌋₊).filter (fun p ↦ w ∣ p + 1)
  rw [← sum_filter_add_sum_filter_not S (fun p ↦ w < p) (fun p ↦ 1 / (p : ℝ))]
  have hgt : (∑ p ∈ S.filter (fun p ↦ w < p), (1 / (p : ℝ))) ≤
      109 * Real.log (Real.log Z) / (w.totient : ℝ) := by
    have hsub : S.filter (fun p ↦ w < p) ⊆ (primesMod w (-1) Z).filter (fun p ↦ w < p) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hwp⟩
      rcases mem_filter.mp hpS with ⟨hpLE, hdvd⟩
      rcases mem_primesLE.mp hpLE with ⟨hpZ, hpr⟩
      have hmod : (p : ℤ) ≡ (-1 : ℤ) [ZMOD (w : ℤ)] :=
        Int.ModEq.symm <| Int.modEq_iff_dvd.mpr <| by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨k, ?_⟩
          have hkZ : (p : ℤ) + 1 = (w : ℤ) * (k : ℤ) := by exact_mod_cast hk
          linarith
      refine mem_filter.mpr ⟨mem_primesMod_iff.mpr ⟨hpr, ?_, hmod⟩, hwp⟩
      exact (Nat.le_floor_iff hZ_nn).mp hpZ
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    simpa [mul_div_assoc] using sum_inv_primesMod_gt_le hw (-1) hZ
  have hle : (∑ p ∈ S.filter (fun p ↦ ¬ w < p), (1 / (p : ℝ))) ≤
      2 * Real.log (Real.log Z) / (w.totient : ℝ) := by
    rcases eq_or_lt_of_le hw with rfl | hw2
    · have hemp : S.filter (fun p ↦ ¬ 1 < p) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        have hpr := prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
        have := hpr.two_le
        have := (mem_filter.mp hp).2
        omega
      rw [hemp, sum_empty]
      positivity
    · have hsub : S.filter (fun p ↦ ¬ w < p) ⊆ {w - 1} := fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpS, hnp⟩
        rcases mem_filter.mp hpS with ⟨hpLE, hdvd⟩
        have hpr := prime_of_mem_primesLE hpLE
        have hp2 := hpr.two_le
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
        have hk2 : k < 2 := by
          by_contra hkge
          have : 2 * w ≤ w * k := by nlinarith
          omega
        have hk_eq : k = 1 := by omega
        rw [hk_eq, mul_one] at hk
        exact mem_singleton.mpr (by omega)
      have hsum_le : (∑ p ∈ S.filter (fun p ↦ ¬ w < p), (1 / (p : ℝ))) ≤
          1 / ((w - 1 : ℕ) : ℝ) := by
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
        simp
      have htot_le : (w.totient : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by
        exact_mod_cast totient_le_sub_one hw2
      have hdiv_le : 1 / ((w - 1 : ℕ) : ℝ) ≤ 1 / (w.totient : ℝ) :=
        one_div_le_one_div_of_le htp htot_le
      have h1_le_2ll : (1 : ℝ) ≤ 2 * Real.log (Real.log Z) := by linarith
      exact hsum_le.trans (hdiv_le.trans (div_le_div_of_nonneg_right h1_le_2ll htp.le))
  exact (_root_.add_le_add hgt hle).trans_eq <| by ring

/-- For every nonzero natural number $w$ whose prime factors all exceed $y \ge 2$,
$\frac{w}{\varphi(w)} \le \exp\left(\frac{2\Omega(w)}{y}\right)$. -/
theorem div_totient_le_exp_two_mul_cardFactors_div {w : ℕ} (hw : w ≠ 0) {y : ℝ} (hy : 2 ≤ y)
    (hmin : ∀ p ∈ w.primeFactors, y < (p : ℝ)) :
    (w : ℝ) / (w.totient : ℝ) ≤ Real.exp (2 * (ArithmeticFunction.cardFactors w : ℝ) / y) := by
  have hy_pos : 0 < y := by linarith
  rw [div_totient_eq_prod_primeFactors hw]
  have hprod_le : ∏ p ∈ w.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ _p ∈ w.primeFactors, Real.exp (2 / y) := by
    refine prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
      have hp_gt : y < (p : ℝ) := hmin p hp
      have hp_pos : (0 : ℝ) < p := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
        field_simp [hp1_pos.ne']
        ring
      have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ hp1_pos hp_pos]
        linarith
      have h3 : 2 / (p : ℝ) ≤ 2 / y := div_le_div_of_nonneg_left (by norm_num) hy_pos hp_gt.le
      calc (p : ℝ) / ((p : ℝ) - 1)
          = 1 + 1 / ((p : ℝ) - 1) := h1
        _ ≤ 1 + 2 / y := by linarith
        _ = 2 / y + 1 := by ring
        _ ≤ Real.exp (2 / y) := Real.add_one_le_exp (2 / y)
  have hcard_le : w.primeFactors.card ≤ ArithmeticFunction.cardFactors w := by
    rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
    exact List.toFinset_card_le w.primeFactorsList
  have hexp_le : (Real.exp (2 / y)) ^ w.primeFactors.card ≤
      Real.exp (2 * (ArithmeticFunction.cardFactors w : ℝ) / y) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hcardR : (w.primeFactors.card : ℝ) ≤ ArithmeticFunction.cardFactors w := by
      exact_mod_cast hcard_le
    calc (w.primeFactors.card : ℝ) * (2 / y)
        ≤ (ArithmeticFunction.cardFactors w : ℝ) * (2 / y) := by gcongr
      _ = 2 * (ArithmeticFunction.cardFactors w : ℝ) / y := by ring
  rw [prod_const] at hprod_le
  exact hprod_le.trans hexp_le

/-! ### Divisor factorization over finite products -/

private lemma dvd_mul_exists {m n d : ℕ} (hd : d ∣ m * n) :
    ∃ d₁ d₂ : ℕ, d₁ ∣ m ∧ d₂ ∣ n ∧ d₁ * d₂ = d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rcases _root_.mul_eq_zero.mp (zero_dvd_iff.mp hd) with rfl | rfl
    · exact ⟨0, 1, dvd_rfl, one_dvd n, by simp⟩
    · exact ⟨1, 0, one_dvd m, dvd_rfl, by simp⟩
  · let g := d.gcd m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hd0)
    have hgd : g ∣ d := Nat.gcd_dvd_left d m
    have hgm : g ∣ m := Nat.gcd_dvd_right d m
    have hcop : (d / g).Coprime (m / g) :=
      Nat.coprime_div_gcd_div_gcd (m := d) (n := m) hg_pos
    have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hgd
    have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' hgm
    have hmul_dvd : g * (d / g) ∣ g * ((m / g) * n) := by
      rw [hd_eq, ← mul_assoc, hm_eq]
      exact hd
    have hd2_dvd : d / g ∣ (m / g) * n := (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
    exact ⟨g, d / g, hgm, hcop.dvd_of_dvd_mul_left hd2_dvd, hd_eq⟩

/-- Any divisor $d \mid \prod_{i \in S} a_i$ factors as $d = \prod_{i \in S} f_i$ with
$f_i \mid a_i$ for all $i \in S$. -/
theorem dvd_finset_prod_exists_factor {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    {d : ℕ} (hd : d ∣ ∏ i ∈ S, a i) :
    ∃ f : ι → ℕ, (∀ i ∈ S, f i ∣ a i) ∧ ∏ i ∈ S, f i = d := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty] at hd
    exact ⟨fun _ ↦ 1, fun _ h ↦ False.elim (notMem_empty _ h), (Nat.dvd_one.mp hd).symm⟩
  | @insert x S hx ih =>
    rw [prod_insert hx] at hd
    obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := dvd_mul_exists hd
    obtain ⟨f', hf'_dvd, hf'_prod⟩ := ih hd₂
    refine ⟨fun i ↦ if i = x then d₁ else f' i, fun i hi ↦ ?_, ?_⟩
    · rcases mem_insert.mp hi with rfl | hiS
      · simp [hd₁]
      · have hix : i ≠ x := fun h ↦ hx (h ▸ hiS)
        simp [hix, hf'_dvd i hiS]
    · rw [prod_insert hx]
      simp only [↓reduceIte]
      have hprod_eq : ∏ i ∈ S, (if i = x then d₁ else f' i) = ∏ i ∈ S, f' i :=
        prod_congr rfl fun i hiS ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hiS) hx
      rw [hprod_eq, hf'_prod, hmul]

/-! ### Ordered factorizations into integers greater than 1 -/

/-- Finite set of ordered factorizations of $d \ge 1$ into integers strictly greater than $1$
(empty when $d = 0$). -/
def orderedGtOneFactorizations (d : ℕ) : Finset (List ℕ) :=
  if d = 0 then ∅
  else
    let J := ArithmeticFunction.cardFactors d
    (univ : Finset (Fin J → Fin J)).image fun f ↦
      ((List.finRange J).filter
        (fun i ↦ (univ.filter fun j ↦ f j = i).Nonempty)).map
        (fun i ↦ ∏ j ∈ univ.filter (fun j ↦ f j = i),
          d.primeFactorsList[Fin.cast ArithmeticFunction.cardFactors_apply j])

/-- Definitional equation for `Nat.orderedGtOneFactorizations`. -/
theorem orderedGtOneFactorizations_def (d : ℕ) :
    orderedGtOneFactorizations d =
      if d = 0 then ∅
      else
        let J := ArithmeticFunction.cardFactors d
        (univ : Finset (Fin J → Fin J)).image fun f ↦
          ((List.finRange J).filter
            (fun i ↦ (univ.filter fun j ↦ f j = i).Nonempty)).map
            (fun i ↦ ∏ j ∈ univ.filter (fun j ↦ f j = i),
              d.primeFactorsList[Fin.cast ArithmeticFunction.cardFactors_apply j]) :=
  rfl

/-- At $d = 0$, `Nat.orderedGtOneFactorizations 0` is empty. -/
theorem orderedGtOneFactorizations_zero : orderedGtOneFactorizations 0 = ∅ := rfl

private lemma list_finRange_filter_lt {J k : ℕ} (hk : k ≤ J) :
    (List.finRange J).filter (fun i : Fin J ↦ i.1 < k) =
      (List.finRange k).map (Fin.castLE hk) := by
  refine List.map_injective_iff.mpr Fin.val_injective ?_
  have hval : (List.finRange J).map Fin.val = List.range J :=
    List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  have h1 : ((List.finRange J).filter (fun i : Fin J ↦ i.1 < k)).map Fin.val =
      (List.range J).filter (· < k) := by
    rw [show (fun i : Fin J ↦ decide (i.1 < k)) = (fun x : ℕ ↦ decide (x < k)) ∘ Fin.val from rfl,
      ← List.filter_map, hval]
  have h2 : ((List.finRange k).map (Fin.castLE hk)).map Fin.val = List.range k := by
    rw [List.map_map]
    simp [Function.comp_def]
  rw [h1, h2]
  clear h1 h2
  induction J with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hkm
    · exact List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (List.mem_range.mp ha)
    · rw [List.range_succ, List.filter_append]
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp hkm
      have hm_not : ¬ (m < k) := by omega
      simp [ih hk_le, hm_not]

private lemma length_le_card_of_pairwise_disjoint_nonempty {α : Type*} :
    ∀ (Bs : List (Finset α)) (S : Finset α),
      (∀ B ∈ Bs, B.Nonempty) → Bs.Pairwise Disjoint → (∀ B ∈ Bs, B ⊆ S) →
      Bs.length ≤ S.card
  | [], _, _, _, _ => Nat.zero_le _
  | B :: Bs, S, hne, hpw, hsub => by
    classical
    have hB_ne : B.Nonempty := hne B (List.mem_cons_self)
    have hB_sub : B ⊆ S := hsub B (List.mem_cons_self)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hIH := length_le_card_of_pairwise_disjoint_nonempty Bs (S \ B)
      (fun B' hB' ↦ hne B' (List.mem_cons_of_mem B hB'))
      hpw_cons.2
      (fun B' hB' x hx ↦ mem_sdiff.mpr ⟨hsub B' (List.mem_cons_of_mem B hB') hx,
        Finset.disjoint_right.mp (hpw_cons.1 B' hB') hx⟩)
    have hcard_sdiff : (S \ B).card = S.card - B.card := card_sdiff_of_subset hB_sub
    have hB_pos : 1 ≤ B.card := hB_ne.card_pos
    have hB_le : B.card ≤ S.card := card_le_card hB_sub
    rw [List.length_cons]
    omega

private lemma exists_partition_finsets_of_prod_eq {J : ℕ} (p : Fin J → ℕ)
    (hp : ∀ j, (p j).Prime) :
    ∀ (L : List ℕ) (S : Finset (Fin J)),
      L.prod = ∏ j ∈ S, p j → (∀ x ∈ L, 1 < x) →
      ∃ Bs : List (Finset (Fin J)),
        Bs.map (fun B ↦ ∏ j ∈ B, p j) = L ∧
        (∀ B ∈ Bs, B.Nonempty) ∧
        Bs.Pairwise Disjoint ∧
        (∀ j : Fin J, j ∈ S ↔ ∃ B ∈ Bs, j ∈ B) := by
  intro L
  induction L with
  | nil =>
    intro S hprod _
    have hS : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      have hdvd : p j ∣ ∏ k ∈ S, p k := dvd_prod_of_mem p hj
      rw [← hprod, List.prod_nil] at hdvd
      exact (hp j).ne_one (Nat.dvd_one.mp hdvd)
    subst hS
    exact ⟨[], rfl, fun _ h ↦ by simp at h, List.Pairwise.nil, fun j ↦ by simp⟩
  | cons x L' ih =>
    intro S hprod hgt
    rw [List.prod_cons] at hprod
    have hx_gt : 1 < x := hgt x (List.mem_cons_self)
    have hx_dvd : x ∣ ∏ j ∈ S, p j := ⟨L'.prod, hprod.symm⟩
    obtain ⟨f, hf_dvd, hf_prod⟩ := dvd_finset_prod_exists_factor S p hx_dvd
    let B := S.filter (fun j ↦ f j = p j)
    have hB_sub : B ⊆ S := filter_subset _ _
    have hf_one : ∀ j ∈ S \ B, f j = 1 := fun j hj ↦ by
      rcases mem_sdiff.mp hj with ⟨hjS, hjB⟩
      have hne : f j ≠ p j := fun heq ↦ hjB (mem_filter.mpr ⟨hjS, heq⟩)
      exact ((Nat.dvd_prime (hp j)).mp (hf_dvd j hjS)).resolve_right hne
    have hB_prod : ∏ j ∈ B, p j = x := by
      calc ∏ j ∈ B, p j
          = ∏ j ∈ B, f j := prod_congr rfl fun j hj ↦ (mem_filter.mp hj).2.symm
        _ = (∏ j ∈ S \ B, f j) * ∏ j ∈ B, f j := by
            rw [prod_eq_one hf_one, one_mul]
        _ = ∏ j ∈ S, f j := prod_sdiff hB_sub
        _ = x := hf_prod
    have hB_ne : B.Nonempty := by
      by_contra hB_emp
      rw [not_nonempty_iff_eq_empty.mp hB_emp, prod_empty] at hB_prod
      omega
    have hL'_prod : L'.prod = ∏ j ∈ S \ B, p j := by
      have hsplit : ∏ j ∈ S, p j = (∏ j ∈ S \ B, p j) * ∏ j ∈ B, p j := (prod_sdiff hB_sub).symm
      rw [hsplit, hB_prod, mul_comm _ x] at hprod
      exact Nat.mul_left_cancel (by omega) hprod
    obtain ⟨Bs', hBs'_map, hBs'_ne, hBs'_pw, hBs'_cov⟩ :=
      ih (S \ B) hL'_prod fun y hy ↦ hgt y (List.mem_cons_of_mem x hy)
    refine ⟨B :: Bs', ?_, ?_, ?_, ?_⟩
    · simp [hB_prod, hBs'_map]
    · intro B₀ hB₀
      rcases List.mem_cons.mp hB₀ with rfl | hB₀'
      · exact hB_ne
      · exact hBs'_ne B₀ hB₀'
    · refine List.pairwise_cons.mpr ⟨fun B' hB' ↦ disjoint_left.mpr fun j hjB hjB' ↦ ?_, hBs'_pw⟩
      have hj_sdiff : j ∈ S \ B := (hBs'_cov j).mpr ⟨B', hB', hjB'⟩
      exact (mem_sdiff.mp hj_sdiff).2 hjB
    · intro j
      constructor
      · intro hjS
        by_cases hjB : j ∈ B
        · exact ⟨B, List.mem_cons_self, hjB⟩
        · obtain ⟨B', hB', hjB'⟩ := (hBs'_cov j).mp (mem_sdiff.mpr ⟨hjS, hjB⟩)
          exact ⟨B', List.mem_cons_of_mem B hB', hjB'⟩
      · rintro ⟨B₀, hB₀, hjB₀⟩
        rcases List.mem_cons.mp hB₀ with rfl | hB₀'
        · exact hB_sub hjB₀
        · exact sdiff_subset ((hBs'_cov j).mpr ⟨B₀, hB₀', hjB₀⟩)

/-- Membership characterization of `Nat.orderedGtOneFactorizations d` for $d \ge 1$. -/
@[simp, grind =]
theorem mem_orderedGtOneFactorizations {d : ℕ} (hd : 1 ≤ d) {L : List ℕ} :
    L ∈ orderedGtOneFactorizations d ↔ L.prod = d ∧ ∀ x ∈ L, 1 < x := by
  classical
  have hd0 : d ≠ 0 := by omega
  let J := ArithmeticFunction.cardFactors d
  let p : Fin J → ℕ := fun j ↦
    d.primeFactorsList[Fin.cast ArithmeticFunction.cardFactors_apply j]
  have hp : ∀ j : Fin J, (p j).Prime := fun j ↦
    Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)
  have hprod_d : ∏ j : Fin J, p j = d := by
    have h1 : ∏ j : Fin J, p j =
        ∏ j : Fin d.primeFactorsList.length, d.primeFactorsList[j.1] :=
      Fintype.prod_equiv (Fin.castOrderIso ArithmeticFunction.cardFactors_apply).toEquiv _ _
        fun _ ↦ rfl
    rw [h1, Fin.prod_univ_getElem, Nat.prod_primeFactorsList hd0]
  simp only [orderedGtOneFactorizations_def, hd0, ↓reduceIte]
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    let fiber : Fin J → Finset (Fin J) := fun i ↦ univ.filter (fun j ↦ f j = i)
    let active := (List.finRange J).filter (fun i ↦ (fiber i).Nonempty)
    have hprod_L : (active.map (fun i ↦ ∏ j ∈ fiber i, p j)).prod = d := by
      have hnodup : active.Nodup := (List.nodup_finRange J).filter _
      have htoFinset : active.toFinset = univ.filter (fun i ↦ (fiber i).Nonempty) := by
        ext i
        simp [active]
      rw [← List.prod_toFinset _ hnodup, htoFinset]
      have hext : ∏ i ∈ univ.filter (fun i ↦ (fiber i).Nonempty), ∏ j ∈ fiber i, p j =
          ∏ i : Fin J, ∏ j ∈ fiber i, p j := by
        refine prod_subset (filter_subset _ _) fun i _ hi ↦ ?_
        have hne : ¬ (fiber i).Nonempty := fun h ↦ hi (mem_filter.mpr ⟨mem_univ i, h⟩)
        rw [not_nonempty_iff_eq_empty.mp hne, prod_empty]
      rw [hext]
      dsimp only [fiber]
      rw [Finset.prod_fiberwise univ f p, hprod_d]
    refine ⟨hprod_L, fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hne : (fiber i).Nonempty := by simpa [active] using hi
    rcases hne with ⟨j₀, hj₀⟩
    have hle : p j₀ ≤ ∏ j ∈ fiber i, p j :=
      single_le_prod (fun j _ ↦ (hp j).one_le) hj₀
    exact lt_of_lt_of_le (hp j₀).one_lt hle
  · rintro ⟨hprod, hgt⟩
    obtain ⟨Bs, hBs_map, hBs_ne, hBs_pw, hBs_cov⟩ :=
      exists_partition_finsets_of_prod_eq p hp L univ (by simpa [hprod_d]) hgt
    have hBs_le : Bs.length ≤ J := by
      simpa using length_le_card_of_pairwise_disjoint_nonempty Bs univ hBs_ne hBs_pw
        fun _ _ ↦ subset_univ _
    have hget : ∀ j : Fin J, ∃ r : Fin Bs.length, j ∈ Bs[r.1] := fun j ↦ by
      obtain ⟨B, hB, hjB⟩ := (hBs_cov j).mp (mem_univ j)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
      exact ⟨⟨k, hk⟩, hjB⟩
    let f₀ : Fin J → Fin Bs.length := fun j ↦ Classical.choose (hget j)
    let f : Fin J → Fin J := fun j ↦ Fin.castLE hBs_le (f₀ j)
    have hfiber : ∀ i : Fin J,
        univ.filter (fun j ↦ f j = i) =
          if hi : i.1 < Bs.length then Bs[i.1]'hi else ∅ := by
      intro i
      split_ifs with hi
      · ext j
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hij
          have hr : f₀ j = ⟨i.1, hi⟩ := Fin.ext (by simpa [f] using congr_arg Fin.val hij)
          have hj_mem : j ∈ Bs[(f₀ j).1] := Classical.choose_spec (hget j)
          simpa [hr] using hj_mem
        · intro hjB
          have hfj : j ∈ Bs[(f₀ j).1] := Classical.choose_spec (hget j)
          have hidx : (f₀ j).1 = i.1 := by
            by_contra hne
            have hdisj : Disjoint Bs[(f₀ j).1] Bs[i.1] := by
              rcases lt_or_gt_of_ne hne with hlt | hgt'
              · exact List.pairwise_iff_getElem.mp hBs_pw _ _ (f₀ j).2 hi hlt
              · exact (List.pairwise_iff_getElem.mp hBs_pw _ _ hi (f₀ j).2 hgt').symm
            exact Finset.disjoint_left.mp hdisj hfj hjB
          ext
          exact hidx
      · rw [eq_empty_iff_forall_notMem]
        intro j hj
        have hij := (mem_filter.mp hj).2
        have hj_lt : (f j).1 < Bs.length := (f₀ j).2
        rw [hij] at hj_lt
        exact hi hj_lt
    have hfilt : (List.finRange J).filter (fun i ↦ (univ.filter (fun j ↦ f j = i)).Nonempty) =
        (List.finRange Bs.length).map (Fin.castLE hBs_le) := by
      have hpred : (fun i : Fin J ↦ decide (univ.filter (fun j ↦ f j = i)).Nonempty) =
          (fun i : Fin J ↦ decide (i.1 < Bs.length)) := by
        funext i
        rw [hfiber i]
        split_ifs with hi
        · simp [hi, hBs_ne Bs[i.1] (List.getElem_mem hi)]
        · simp [hi]
      rw [hpred, list_finRange_filter_lt hBs_le]
    refine ⟨f, ?_⟩
    rw [hfilt, List.map_map]
    have hmap_eq :
        ((List.finRange Bs.length).map
          ((fun i ↦ ∏ j ∈ univ.filter (fun j ↦ f j = i), p j) ∘ Fin.castLE hBs_le)) =
          (List.finRange Bs.length).map (fun r ↦ ∏ j ∈ Bs[r.1], p j) := by
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, hfiber (Fin.castLE hBs_le r), Fin.val_castLE, r.2,
        ↓reduceDIte]
    rw [hmap_eq]
    have hBs_fin : (List.finRange Bs.length).map (fun r : Fin Bs.length ↦ Bs[r.1]) = Bs := by
      rw [← List.ofFn_eq_map, List.ofFn_getElem]
    calc ((List.finRange Bs.length).map (fun r : Fin Bs.length ↦ ∏ j ∈ Bs[r.1], p j))
        = ((List.finRange Bs.length).map (fun r : Fin Bs.length ↦ Bs[r.1])).map
            (fun B ↦ ∏ j ∈ B, p j) := by rw [List.map_map]; rfl
      _ = Bs.map (fun B ↦ ∏ j ∈ B, p j) := by rw [hBs_fin]
      _ = L := hBs_map

/-- At $d = 1$, `Nat.orderedGtOneFactorizations 1` is `{[]}`. -/
theorem orderedGtOneFactorizations_one : orderedGtOneFactorizations 1 = {[]} := by
  ext L
  rw [mem_orderedGtOneFactorizations le_rfl, mem_singleton]
  constructor
  · rintro ⟨hprod, hgt⟩
    cases L with
    | nil => rfl
    | cons x L' =>
      have hx : 1 < x := hgt x List.mem_cons_self
      have h1 : x ≤ x * L'.prod := Nat.le_mul_of_pos_right x (List.prod_pos fun y hy ↦ by
        exact lt_trans Nat.zero_lt_one (hgt y (List.mem_cons_of_mem x hy)))
      rw [← List.prod_cons, hprod] at h1
      omega
  · rintro rfl
    simp

/-- Concrete positive witness: `[2, 3] ∈ Nat.orderedGtOneFactorizations 6`. -/
theorem mem_orderedGtOneFactorizations_six : [2, 3] ∈ orderedGtOneFactorizations 6 := by
  rw [mem_orderedGtOneFactorizations (by decide)]
  decide

/-- Concrete negative witness: `[2] ∉ Nat.orderedGtOneFactorizations 6`. -/
theorem not_mem_orderedGtOneFactorizations_six : [2] ∉ orderedGtOneFactorizations 6 := by
  rw [mem_orderedGtOneFactorizations (by decide)]
  decide

/-- Any list $L \in \mathrm{orderedGtOneFactorizations}(d)$ has length at most $\Omega(d)$. -/
theorem length_le_cardFactors_of_mem_orderedGtOneFactorizations {d : ℕ} {L : List ℕ}
    (hL : L ∈ orderedGtOneFactorizations d) :
    L.length ≤ ArithmeticFunction.cardFactors d := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [orderedGtOneFactorizations_zero] at hL
  · simp only [orderedGtOneFactorizations_def, hd0, ↓reduceIte] at hL
    rcases mem_image.mp hL with ⟨f, _, rfl⟩
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)

/-- Upper bound on the number of ordered factorizations into factors $> 1$:
$|\mathrm{orderedGtOneFactorizations}(d)| \le \Omega(d)^{\Omega(d)}$ for all $d \ge 1$. -/
theorem card_orderedGtOneFactorizations_le {d : ℕ} (hd : 1 ≤ d) :
    (orderedGtOneFactorizations d).card ≤
      (ArithmeticFunction.cardFactors d) ^ (ArithmeticFunction.cardFactors d) := by
  have hd0 : d ≠ 0 := by omega
  simp only [orderedGtOneFactorizations_def, hd0, ↓reduceIte]
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_fin]

/-! ### Pollack's `d ∣ σ₁(V)` count and reciprocal-sum bounds -/

private lemma cardFactors_list_prod :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≠ 0) →
      ArithmeticFunction.cardFactors L.prod = (L.map ArithmeticFunction.cardFactors).sum
  | [], _ => by simp
  | x :: L, hx => by
    have hx0 : x ≠ 0 := hx x List.mem_cons_self
    have hL0 : L.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ hx 0 (List.mem_cons_of_mem x h0) rfl
    rw [List.prod_cons, ArithmeticFunction.cardFactors_mul hx0 hL0, List.map_cons, List.sum_cons,
      cardFactors_list_prod L fun y hy ↦ hx y (List.mem_cons_of_mem x hy)]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hdisj : ∑ b ∈ t a ∪ s.biUnion t, f b =
          (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t \ t a, f b := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_self_eq_union]
      rw [hdisj]
      exact add_le_add_right (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ hf _) _
    linarith

private lemma sum_orderedGtOneFactorizations_prod_inv_le {d : ℕ} (hd : 1 ≤ d) {y X : ℝ}
    (hy : 2 ≤ y) (hmin : ∀ p ∈ d.primeFactors, y < (p : ℝ)) (hX : Real.exp (Real.exp 1) ≤ X) :
    ∑ L ∈ orderedGtOneFactorizations d,
      ∑ qs ∈ Fintype.piFinset (fun i : Fin L.length ↦
        (primesLE ⌊X⌋₊).filter (fun p ↦ L[i] ∣ p + 1)),
        ∏ i : Fin L.length, (1 / (qs i : ℝ)) ≤
      (111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) *
        ((ArithmeticFunction.cardFactors d : ℝ) ^ (ArithmeticFunction.cardFactors d)) *
        Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ) := by
  have hll : 1 ≤ Real.log (Real.log X) := one_le_log_log_of_exp_exp_le hX
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let B : ℕ → Finset ℕ := fun w ↦ (primesLE ⌊X⌋₊).filter (fun p ↦ w ∣ p + 1)
  let C : ℝ := (111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) *
    Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hL_bd : ∀ L ∈ orderedGtOneFactorizations d,
      (∑ qs ∈ Fintype.piFinset (fun i : Fin L.length ↦ B (L[i])),
        ∏ i : Fin L.length, (1 / (qs i : ℝ))) ≤ C := fun L hL ↦ by
    obtain ⟨hL_prod, hL_gt⟩ := (mem_orderedGtOneFactorizations hd).mp hL
    have hL_len := length_le_cardFactors_of_mem_orderedGtOneFactorizations hL
    have hprod_sum : (∑ qs ∈ Fintype.piFinset (fun i : Fin L.length ↦ B (L[i])),
        ∏ i : Fin L.length, (1 / (qs i : ℝ))) =
        ∏ i : Fin L.length, ∑ p ∈ B (L[i]), (1 / (p : ℝ)) :=
      (prod_univ_sum (fun i : Fin L.length ↦ B (L[i])) (fun _ p ↦ 1 / (p : ℝ))).symm
    rw [hprod_sum]
    have hbt_prod : ∏ i : Fin L.length, ∑ p ∈ B (L[i]), (1 / (p : ℝ)) ≤
        ∏ i : Fin L.length, (111 * Real.log (Real.log X) / ((L[i]).totient : ℝ)) := by
      refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun i _ ↦ ?_
      have hwi : 1 ≤ L[i] := (hL_gt _ (List.getElem_mem i.2)).le
      exact sum_inv_primesLE_dvd_add_one_le hwi hX
    have hpow_le : (111 * Real.log (Real.log X)) ^ L.length ≤
        (111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) :=
      pow_right_mono₀ (by linarith) hL_len
    have hprod_Li : (∏ i : Fin L.length, (L[i] : ℝ)) = (d : ℝ) := by
      have : ∏ i : Fin L.length, L[i] = d := by
        simpa [Fin.prod_univ_getElem] using hL_prod
      exact_mod_cast this
    have htot_prod_pos : 0 < ∏ i : Fin L.length, ((L[i]).totient : ℝ) :=
      prod_pos fun i _ ↦ by
        exact_mod_cast Nat.totient_pos.mpr (hL_gt _ (List.getElem_mem i.2)).le
    have hexp_prod : ∏ i : Fin L.length, ((L[i] : ℝ) / ((L[i]).totient : ℝ)) ≤
        Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) := by
      have h1 : ∏ i : Fin L.length, ((L[i] : ℝ) / ((L[i]).totient : ℝ)) ≤
          ∏ i : Fin L.length, Real.exp (2 * (ArithmeticFunction.cardFactors (L[i]) : ℝ) / y) := by
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have hwi_gt : 1 < L[i] := hL_gt _ (List.getElem_mem i.2)
        have hwi_ne : L[i] ≠ 0 := by omega
        have hwi_dvd : L[i] ∣ d := hL_prod ▸ List.dvd_prod (List.getElem_mem i.2)
        refine div_totient_le_exp_two_mul_cardFactors_div hwi_ne hy fun p hp ↦ ?_
        exact hmin p (Nat.primeFactors_mono hwi_dvd (by omega) hp)
      have hsum_cf : (∑ i : Fin L.length, ArithmeticFunction.cardFactors (L[i])) =
          ArithmeticFunction.cardFactors d := by
        have hne : ∀ x ∈ L, x ≠ 0 := fun x hx ↦ (lt_trans zero_lt_one (hL_gt x hx)).ne'
        rw [← hL_prod, cardFactors_list_prod L hne, ← Fin.sum_univ_fun_getElem]
        simp [Fin.getElem_fin]
      have h2 : ∏ i : Fin L.length, Real.exp (2 * (ArithmeticFunction.cardFactors (L[i]) : ℝ) / y) =
          Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) := by
        rw [← Real.exp_sum]
        congr 1
        have hsumR : ∑ i : Fin L.length, (ArithmeticFunction.cardFactors (L[i]) : ℝ) =
            (ArithmeticFunction.cardFactors d : ℝ) := by
          exact_mod_cast hsum_cf
        calc ∑ i : Fin L.length, 2 * (ArithmeticFunction.cardFactors (L[i]) : ℝ) / y
            = (2 / y) * ∑ i : Fin L.length, (ArithmeticFunction.cardFactors (L[i]) : ℝ) := by
              rw [mul_sum]
              exact sum_congr rfl fun _ _ ↦ by ring
          _ = 2 * (ArithmeticFunction.cardFactors d : ℝ) / y := by
              rw [hsumR]
              ring
      exact h1.trans_eq h2
    have hinv_tot_le : (1 : ℝ) / ∏ i : Fin L.length, ((L[i]).totient : ℝ) ≤
        Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ) := by
      have heq : (1 : ℝ) / ∏ i : Fin L.length, ((L[i]).totient : ℝ) =
          (∏ i : Fin L.length, ((L[i] : ℝ) / ((L[i]).totient : ℝ))) / (d : ℝ) := by
        rw [prod_div_distrib, hprod_Li]
        field_simp [hd_pos.ne', htot_prod_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hexp_prod hd_pos.le
    calc ∏ i : Fin L.length, ∑ p ∈ B (L[i]), (1 / (p : ℝ))
        ≤ ∏ i : Fin L.length, (111 * Real.log (Real.log X) / ((L[i]).totient : ℝ)) := hbt_prod
      _ = (111 * Real.log (Real.log X)) ^ L.length *
            (1 / ∏ i : Fin L.length, ((L[i]).totient : ℝ)) := by
          rw [prod_div_distrib, prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_one_div]
      _ ≤ (111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) *
            (Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ)) :=
          mul_le_mul hpow_le hinv_tot_le (by positivity) (by positivity)
      _ = C := by dsimp [C]; ring
  calc ∑ L ∈ orderedGtOneFactorizations d,
        ∑ qs ∈ Fintype.piFinset (fun i : Fin L.length ↦ B (L[i])),
          ∏ i : Fin L.length, (1 / (qs i : ℝ))
      ≤ ∑ _L ∈ orderedGtOneFactorizations d, C := sum_le_sum hL_bd
    _ = ((orderedGtOneFactorizations d).card : ℝ) * C := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((ArithmeticFunction.cardFactors d : ℝ) ^ (ArithmeticFunction.cardFactors d)) * C := by
        gcongr
        exact_mod_cast card_orderedGtOneFactorizations_le hd
    _ = (111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) *
          ((ArithmeticFunction.cardFactors d : ℝ) ^ (ArithmeticFunction.cardFactors d)) *
          Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ) := by
        dsimp [C]; ring

private lemma exists_factorization_cover_of_mem_filter {d : ℕ} (hd : 1 ≤ d) {Z X : ℝ}
    (hZ : 0 ≤ Z) (hZX : Z ≤ X) {V : ℕ}
    (hV : V ∈ (Icc 1 ⌊Z⌋₊).filter (fun V ↦ Squarefree V ∧ d ∣ ArithmeticFunction.sigma 1 V)) :
    ∃ (L : List ℕ) (_hL : L ∈ orderedGtOneFactorizations d) (qs : Fin L.length → ℕ),
      (∀ i : Fin L.length, qs i ∈ (primesLE ⌊X⌋₊).filter (fun p ↦ L[i] ∣ p + 1)) ∧
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ ⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊ ∧
        u * ∏ i : Fin L.length, qs i = V := by
  classical
  rcases mem_filter.mp hV with ⟨hVIcc, hV_sq, hd_dvd⟩
  rcases mem_Icc.mp hVIcc with ⟨hV1, hVZ⟩
  rw [ArithmeticFunction.sigma_one_eq_prod_add_one_of_squarefree hV_sq] at hd_dvd
  obtain ⟨f, hf_dvd, hf_prod⟩ := dvd_finset_prod_exists_factor V.primeFactors (fun p ↦ p + 1) hd_dvd
  let P := V.primeFactors.filter (fun p ↦ 1 < f p)
  have hP_sub : P ⊆ V.primeFactors := filter_subset _ _
  have hf_one : ∀ p ∈ V.primeFactors \ P, f p = 1 := fun p hp ↦ by
    rcases mem_sdiff.mp hp with ⟨hpV, hpP⟩
    have hnot : ¬ (1 < f p) := fun h ↦ hpP (mem_filter.mpr ⟨hpV, h⟩)
    have hpos : 0 < f p := Nat.pos_of_dvd_of_pos (hf_dvd p hpV) (Nat.succ_pos p)
    omega
  have hfP_prod : ∏ p ∈ P, f p = d := by
    calc ∏ p ∈ P, f p
        = (∏ p ∈ V.primeFactors \ P, f p) * ∏ p ∈ P, f p := by
          rw [prod_eq_one hf_one, one_mul]
      _ = ∏ p ∈ V.primeFactors, f p := prod_sdiff hP_sub
      _ = d := hf_prod
  let ps := P.sort (· ≤ ·)
  have hps_nodup : ps.Nodup := Finset.sort_nodup _ _
  have hps_toFinset : ps.toFinset = P := Finset.sort_toFinset _ _
  let L := ps.map f
  have hL_prod : L.prod = d := by
    dsimp [L]
    rw [← List.prod_toFinset f hps_nodup, hps_toFinset, hfP_prod]
  have hL_gt : ∀ x ∈ L, 1 < x := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hpP : p ∈ P := (Finset.mem_sort (· ≤ ·)).mp hp
    exact (mem_filter.mp hpP).2
  have hL_mem : L ∈ orderedGtOneFactorizations d :=
    (mem_orderedGtOneFactorizations hd).mpr ⟨hL_prod, hL_gt⟩
  have hlen : L.length = ps.length := List.length_map f
  let qs : Fin L.length → ℕ := fun i ↦ ps[i.1]'(hlen ▸ i.2)
  have hqs_mem : ∀ i : Fin L.length,
      qs i ∈ (primesLE ⌊X⌋₊).filter (fun p ↦ L[i] ∣ p + 1) := fun i ↦ by
    have hpi_mem : qs i ∈ ps := List.getElem_mem _
    have hpi_P : qs i ∈ P := (Finset.mem_sort (· ≤ ·)).mp hpi_mem
    have hpi_V : qs i ∈ V.primeFactors := hP_sub hpi_P
    have hpi_prime : (qs i).Prime := Nat.prime_of_mem_primeFactors hpi_V
    have hpi_dvdV : qs i ∣ V := Nat.dvd_of_mem_primeFactors hpi_V
    have hpi_leX : qs i ≤ ⌊X⌋₊ :=
      ((Nat.le_of_dvd hV1 hpi_dvdV).trans hVZ).trans (Nat.floor_mono hZX)
    refine mem_filter.mpr ⟨mem_primesLE.mpr ⟨hpi_leX, hpi_prime⟩, ?_⟩
    have hLi : L[i.1] = f (qs i) := by simp [L, qs]
    rw [Fin.getElem_fin, hLi]
    exact hf_dvd (qs i) hpi_V
  let P_prod := ∏ i : Fin L.length, qs i
  have hP_prod_eq : P_prod = ∏ p ∈ P, p := by
    let heqv := Fin.castOrderIso hlen
    have h1 : P_prod = ∏ i : Fin ps.length, ps[i.1] :=
      Fintype.prod_equiv heqv.toEquiv _ _ fun _ ↦ rfl
    have hps_prod : ps.prod = ∏ p ∈ P, p := by
      simpa [hps_toFinset] using (List.prod_toFinset (fun p : ℕ ↦ p) hps_nodup).symm
    rw [h1, Fin.prod_univ_getElem, hps_prod]
  have hP_dvd_V : P_prod ∣ V := by
    rw [hP_prod_eq, ← Nat.prod_primeFactors_of_squarefree hV_sq]
    exact prod_dvd_prod_of_subset _ _ id hP_sub
  have hP_pos : 0 < P_prod := prod_pos fun i _ ↦
    (prime_of_mem_primesLE (mem_filter.mp (hqs_mem i)).1).pos
  let u := V / P_prod
  have hu_mul : u * P_prod = V := Nat.div_mul_cancel hP_dvd_V
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun hu0 ↦ by
    rw [hu0, zero_mul] at hu_mul
    omega
  have hP_posR : (0 : ℝ) < ∏ i : Fin L.length, (qs i : ℝ) := by exact_mod_cast hP_pos
  have hu_le : u ≤ ⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊ := by
    refine (Nat.le_floor_iff (div_nonneg hZ hP_posR.le)).mpr ?_
    rw [le_div_iff₀ hP_posR]
    have hV_leZ : (V : ℝ) ≤ Z := (Nat.le_floor_iff hZ).mp hVZ
    have hcast : (u : ℝ) * ∏ i : Fin L.length, (qs i : ℝ) = (V : ℝ) := by
      exact_mod_cast hu_mul
    rw [hcast]
    exact hV_leZ
  exact ⟨L, hL_mem, qs, hqs_mem, u, hu1, hu_le, hu_mul⟩

/-- Pollack's count bound for squarefree $V \le \lfloor Z \rfloor_+$ with $d \mid \sigma_1(V)$:
for $d \ge 1$ whose prime factors all exceed $y \ge 2$, and $0 \le Z \le X$ with $e^e \le X$,
$\#\{1 \le V \le \lfloor Z \rfloor_+ : \mu^2(V) = 1,\, d \mid \sigma_1(V)\}
\le Z \cdot \frac{(111 \log \log X)^{\Omega(d)} \Omega(d)^{\Omega(d)} \exp(2\Omega(d)/y)}{d}$. -/
theorem card_filter_squarefree_dvd_sigma_le {d : ℕ} (hd : 1 ≤ d) {y Z X : ℝ} (hy : 2 ≤ y)
    (hmin : ∀ p ∈ d.primeFactors, y < (p : ℝ)) (hZX : Z ≤ X) (hX : Real.exp (Real.exp 1) ≤ X)
    (hZ : 0 ≤ Z) :
    (((Icc 1 ⌊Z⌋₊).filter fun V ↦ Squarefree V ∧ d ∣ ArithmeticFunction.sigma 1 V).card : ℝ) ≤
      Z * ((111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) *
        ((ArithmeticFunction.cardFactors d : ℝ) ^ (ArithmeticFunction.cardFactors d)) *
        Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ)) := by
  classical
  let B : ℕ → Finset ℕ := fun w ↦ (primesLE ⌊X⌋₊).filter (fun p ↦ w ∣ p + 1)
  let Qs : (L : List ℕ) → Finset (Fin L.length → ℕ) :=
    fun L ↦ Fintype.piFinset (fun i : Fin L.length ↦ B (L[i]))
  let S := (Icc 1 ⌊Z⌋₊).filter fun V ↦ Squarefree V ∧ d ∣ ArithmeticFunction.sigma 1 V
  have hcov : S ⊆ (orderedGtOneFactorizations d).biUnion fun L ↦
      (Qs L).biUnion fun qs ↦
        (Icc 1 ⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊).image fun u ↦ u * ∏ i, qs i := by
    intro V hV
    obtain ⟨L, hL, qs, hqs, u, hu1, hu_le, hu_mul⟩ :=
      exists_factorization_cover_of_mem_filter hd hZ hZX hV
    refine mem_biUnion.mpr ⟨L, hL, mem_biUnion.mpr ⟨qs, Fintype.mem_piFinset.mpr hqs, ?_⟩⟩
    exact mem_image.mpr ⟨u, mem_Icc.mpr ⟨hu1, hu_le⟩, hu_mul⟩
  have hcard_le : (S.card : ℝ) ≤ ∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
      ((Icc 1 ⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊).card : ℝ) := by
    have hnat : S.card ≤ ∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
        (Icc 1 ⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊).card :=
      (card_le_card hcov).trans <| card_biUnion_le.trans <| sum_le_sum fun L _ ↦
        card_biUnion_le.trans <| sum_le_sum fun qs _ ↦ Finset.card_image_le
    exact_mod_cast hnat
  have hinner : ∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
      ((Icc 1 ⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊).card : ℝ) ≤
      Z * ∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
        ∏ i : Fin L.length, (1 / (qs i : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun L _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun qs hqs ↦ ?_
    have hqs_pos : 0 < ∏ i : Fin L.length, (qs i : ℝ) := prod_pos fun i _ ↦ by
      have hp := prime_of_mem_primesLE (mem_filter.mp (Fintype.mem_piFinset.mp hqs i)).1
      exact_mod_cast hp.pos
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc (⌊Z / ∏ i : Fin L.length, (qs i : ℝ)⌋₊ : ℝ)
        ≤ Z / ∏ i : Fin L.length, (qs i : ℝ) := Nat.floor_le (div_nonneg hZ hqs_pos.le)
      _ = Z * ∏ i : Fin L.length, (1 / (qs i : ℝ)) := by
          rw [prod_div_distrib, prod_const_one, div_eq_mul_one_div]
  exact hcard_le.trans <| hinner.trans <|
    mul_le_mul_of_nonneg_left (sum_orderedGtOneFactorizations_prod_inv_le hd hy hmin hX) hZ

/-- Pollack's reciprocal-sum bound for squarefree $V \le \lfloor X \rfloor_+$ with
$d \mid \sigma_1(V)$: for $d \ge 1$ whose prime factors all exceed $y \ge 2$, and $e^e \le X$,
$\sum_{\substack{1 \le V \le \lfloor X \rfloor_+ \\ \mu^2(V) = 1,\, d \mid \sigma_1(V)}} \frac{1}{V}
\le (\log X + 1) \cdot
\frac{(111 \log \log X)^{\Omega(d)} \Omega(d)^{\Omega(d)} \exp(2\Omega(d)/y)}{d}$. -/
theorem sum_inv_filter_squarefree_dvd_sigma_le {d : ℕ} (hd : 1 ≤ d) {y X : ℝ} (hy : 2 ≤ y)
    (hmin : ∀ p ∈ d.primeFactors, y < (p : ℝ)) (hX : Real.exp (Real.exp 1) ≤ X) :
    ∑ V ∈ (Icc 1 ⌊X⌋₊).filter (fun V ↦ Squarefree V ∧ d ∣ ArithmeticFunction.sigma 1 V),
        (1 / (V : ℝ)) ≤
      (Real.log X + 1) * ((111 * Real.log (Real.log X)) ^ (ArithmeticFunction.cardFactors d) *
        ((ArithmeticFunction.cardFactors d : ℝ) ^ (ArithmeticFunction.cardFactors d)) *
        Real.exp (2 * (ArithmeticFunction.cardFactors d : ℝ) / y) / (d : ℝ)) := by
  classical
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos (Real.exp 1)) hX
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp (Real.exp_pos 1).le).trans hX
  have hfX1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX_ge1)
  let B : ℕ → Finset ℕ := fun w ↦ (primesLE ⌊X⌋₊).filter (fun p ↦ w ∣ p + 1)
  let Qs : (L : List ℕ) → Finset (Fin L.length → ℕ) :=
    fun L ↦ Fintype.piFinset (fun i : Fin L.length ↦ B (L[i]))
  let S := (Icc 1 ⌊X⌋₊).filter fun V ↦ Squarefree V ∧ d ∣ ArithmeticFunction.sigma 1 V
  have hcov : S ⊆ (orderedGtOneFactorizations d).biUnion fun L ↦
      (Qs L).biUnion fun qs ↦ (Icc 1 ⌊X⌋₊).image fun u ↦ u * ∏ i, qs i := by
    intro V hV
    obtain ⟨L, hL, qs, hqs, u, hu1, _, hu_mul⟩ :=
      exists_factorization_cover_of_mem_filter hd hX_pos.le le_rfl hV
    have hu_leX : u ≤ ⌊X⌋₊ := by
      have hP_pos : 0 < ∏ i : Fin L.length, qs i := prod_pos fun i _ ↦
        (prime_of_mem_primesLE (mem_filter.mp (hqs i)).1).pos
      have hV_le : V ≤ ⌊X⌋₊ := (mem_Icc.mp (mem_filter.mp hV).1).2
      exact (Nat.le_mul_of_pos_right u hP_pos).trans (hu_mul.symm ▸ hV_le)
    refine mem_biUnion.mpr ⟨L, hL, mem_biUnion.mpr ⟨qs, Fintype.mem_piFinset.mpr hqs, ?_⟩⟩
    exact mem_image.mpr ⟨u, mem_Icc.mpr ⟨hu1, hu_leX⟩, hu_mul⟩
  have hsum_cov : (∑ V ∈ S, (1 / (V : ℝ))) ≤
      ∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
        ∑ u ∈ Icc 1 ⌊X⌋₊, (1 / ((u * ∏ i : Fin L.length, qs i : ℕ) : ℝ)) := by
    refine (sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ fun _ ↦ by positivity).trans (sum_le_sum fun L _ ↦ ?_)
    refine (sum_biUnion_le_of_nonneg _ _ fun _ ↦ by positivity).trans (sum_le_sum fun qs _ ↦ ?_)
    exact sum_image_le_of_nonneg fun _ _ ↦ by positivity
  have hfactor : (∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
      ∑ u ∈ Icc 1 ⌊X⌋₊, (1 / ((u * ∏ i : Fin L.length, qs i : ℕ) : ℝ))) =
      (∑ u ∈ Icc 1 ⌊X⌋₊, (u : ℝ)⁻¹) *
        ∑ L ∈ orderedGtOneFactorizations d, ∑ qs ∈ Qs L,
          ∏ i : Fin L.length, (1 / (qs i : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun L _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun qs _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    push_cast
    rw [prod_div_distrib, prod_const_one, one_div, one_div, mul_inv, mul_comm]
  have hharm : (∑ u ∈ Icc 1 ⌊X⌋₊, (u : ℝ)⁻¹) ≤ Real.log X + 1 := by
    have hle : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hfX1) (Nat.floor_le hX_pos.le)
    linarith [sum_Icc_inv_le_log_add_one hfX1]
  have hlogX_nn : 0 ≤ Real.log X + 1 := by
    have := Real.log_nonneg hX_ge1
    linarith
  exact hsum_cov.trans <| hfactor.symm ▸
    mul_le_mul hharm (sum_orderedGtOneFactorizations_prod_inv_le hd hy hmin hX)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity) hlogX_nn

end Nat
