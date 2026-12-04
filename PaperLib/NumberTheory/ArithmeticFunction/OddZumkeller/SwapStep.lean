module

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.Asymptotics

/-!
# Prime-Swap Divisor-Sum Bounds for Squarefree Integers

Combinatorial prime-swap bounds showing that for a squarefree integer $A$ and an excluded
divisor subset $D_1$, every remaining proper divisor $b \in (\mathcal{D}(A) \setminus \{A\})
\setminus D_1$ satisfies either $b \le 4 (2 Z_q)^3$ or $b \le \sum_{e \in B_1,\, e < b} e$
whenever $A$ has a sufficiently large pool $Q$ of prime factors in $[Z_q + 1, 2 Z_q]$ disjoint
from the prime factors of $D_1$.

## Main declarations

- `PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.exists_subset_prod_gt_le`:
  any finite set of naturals bounded by $M$ with product $> B \ge 1$ has a subset whose
  product lies in $(B, B M]$.
- `PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.primeSwap_divisor_bound`:
  canonical disjunction $b \le 4 (2 Z_q)^3 \lor b \le \sum_{e \in B_1,\, e < b} e$ for any
  prime pool $Q \subseteq [Z_q + 1, 2 Z_q]$ dividing $A$.
- `Nat.minimal_abundant_B_step`:
  legacy wrapper specializing `primeSwap_divisor_bound` to
  $Q_k = \mathcal{P} \cap [Z_q + 1, 2 Z_q]$ and the additive bound with $U_1 - L_1$.
-/

namespace PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller

open Finset

section SwapStep

/-- Given a finite set `I` of natural numbers bounded by `M` whose product exceeds `B ≥ 1`,
there exists a subset `I₀ ⊆ I` whose product lies in `(B, B * M]`. -/
public theorem exists_subset_prod_gt_le {I : Finset ℕ} {B M : ℕ}
    (hB : 1 ≤ B) (hI_le : ∀ p ∈ I, p ≤ M) (hprod : B < ∏ p ∈ I, p) :
    ∃ I₀ : Finset ℕ, I₀ ⊆ I ∧ B < ∏ p ∈ I₀, p ∧ ∏ p ∈ I₀, p ≤ B * M := by
  classical
  have hex : ∃ n : ℕ, ∃ J : Finset ℕ, J ⊆ I ∧ J.card = n ∧ B < ∏ p ∈ J, p :=
    ⟨I.card, I, Subset.rfl, rfl, hprod⟩
  let m := Nat.find hex
  obtain ⟨J, hJI, hJcard, hJprod⟩ := Nat.find_spec hex
  refine ⟨J, hJI, hJprod, ?_⟩
  rcases eq_empty_or_nonempty J with rfl | ⟨q, hq⟩
  · simp at hJprod; omega
  · have hJpos : 0 < J.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hlt : (J.erase q).card < m := by
      rw [card_erase_of_mem hq]; dsimp only [m] at *; omega
    have hleB : ∏ p ∈ J.erase q, p ≤ B := by
      by_contra hgt; push Not at hgt
      exact Nat.find_min hex hlt ⟨J.erase q, (erase_subset q J).trans hJI, rfl, hgt⟩
    have hmul : q * ∏ p ∈ J.erase q, p = ∏ p ∈ J, p := Finset.mul_prod_erase J id hq
    rw [← hmul]
    calc q * ∏ p ∈ J.erase q, p ≤ M * B := Nat.mul_le_mul (hI_le q (hJI hq)) hleB
      _ = B * M := mul_comm M B

/-- Distinct subsets of size `2` of primes yield distinct products. -/
private theorem prod_powersetCard_two_injOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (S.powersetCard 2 : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  rcases mem_powersetCard.mp (mem_coe.mp hT₁) with ⟨hT₁S, _⟩
  rcases mem_powersetCard.mp (mem_coe.mp hT₂) with ⟨hT₂S, _⟩
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hp_pr : p.Prime := hS p (hT₁S hp)
    have hp_dvd : p ∣ ∏ q ∈ T₂, q := by rw [← heq]; exact Finset.dvd_prod_of_mem id hp
    rcases (Prime.dvd_finsetProd_iff hp_pr.prime _).mp hp_dvd with ⟨q, hqT₂, hpq⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hS q (hT₂S hqT₂))).mp hpq]
  · intro hp
    have hp_pr : p.Prime := hS p (hT₂S hp)
    have hp_dvd : p ∣ ∏ q ∈ T₁, q := by rw [heq]; exact Finset.dvd_prod_of_mem id hp
    rcases (Prime.dvd_finsetProd_iff hp_pr.prime _).mp hp_dvd with ⟨q, hqT₁, hpq⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hS q (hT₁S hqT₁))).mp hpq]

private theorem choose_two_mul_four_ge {m : ℕ} (hm : 3 ≤ m) : m * m ≤ 4 * (m.choose 2) := by
  rw [Nat.choose_two_right]
  have h2dvd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  have h4 : 4 * (m * (m - 1) / 2) = 2 * (m * (m - 1)) := by
    have := Nat.mul_div_cancel' h2dvd; omega
  rw [h4]
  have hsub : m * m - m = m * (m - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hm_le : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
  omega

private theorem primeSwap_case2 {A P Pf Z_q b : ℕ} {B Q : Finset ℕ}
    (hA_sq : Squarefree A) (hb_pos : 0 < b) (hb_div : b ∣ A)
    (hb_lt_A : b < A) (hA_pf_lo : ∀ q ∈ A.primeFactors, P ≤ q)
    (hA_pf_le : ∀ q ∈ A.primeFactors, q ≤ Pf)
    (hQ_pr : ∀ q ∈ Q, q.Prime) (hQ_lo : ∀ q ∈ Q, Z_q + 1 ≤ q)
    (hQ_hi : ∀ q ∈ Q, q ≤ 2 * Z_q)
    (hmem_B : ∀ e : ℕ, e ∣ A → e < b → (∃ q ∈ Q, q ∣ e) → e ∈ B.filter (· < b))
    (hZq_pos : 0 < Z_q) (hPf_le_sq : Pf ≤ Z_q ^ 2)
    (hQ_card_2 : 64 * Z_q ^ 2 ≤ Q.card ^ 2 * P)
    (hQin_ge3 : 3 ≤ (Q ∩ b.primeFactors).card)
    (hQin_ge : Q.card ≤ 2 * (Q ∩ b.primeFactors).card) :
    b ≤ ∑ e ∈ B.filter (· < b), e := by
  let Q_in := Q ∩ b.primeFactors
  change 3 ≤ Q_in.card at hQin_ge3
  change Q.card ≤ 2 * Q_in.card at hQin_ge
  have hex_pr : ∃ p_r : ℕ, p_r ∈ A.primeFactors ∧ p_r ∉ b.primeFactors := by
    by_contra hnone; push Not at hnone
    have hA_dvd_b : A ∣ b := by
      rw [← Nat.prod_primeFactors_of_squarefree hA_sq]
      exact Finset.prod_primes_dvd b (fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).prime)
        fun q hq ↦ Nat.dvd_of_mem_primeFactors (hnone q hq)
    have := Nat.le_of_dvd hb_pos hA_dvd_b; omega
  rcases hex_pr with ⟨p_r, hp_rA, hp_rb⟩
  have hp_r_pr : p_r.Prime := Nat.prime_of_mem_primeFactors hp_rA
  have hp_r_ge_P : P ≤ p_r := hA_pf_lo p_r hp_rA
  have hp_r_le_Pf : p_r ≤ Pf := hA_pf_le p_r hp_rA
  have hp_r_ndvd : ¬ p_r ∣ b := fun hdvd ↦
    hp_rb (Nat.mem_primeFactors.mpr ⟨hp_r_pr, hdvd, hb_pos.ne'⟩)
  let pairs := Q_in.powersetCard 2
  let f_swap : Finset ℕ → ℕ := fun T ↦ (b / (∏ p ∈ T, p)) * p_r
  have hprod_dvd_of : ∀ {T : Finset ℕ}, T ⊆ Q_in → (∏ p ∈ T, p) ∣ b := fun hTin ↦
    Finset.prod_primes_dvd b
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors (inter_subset_right (hTin hp))).prime)
      fun p hp ↦ Nat.dvd_of_mem_primeFactors (inter_subset_right (hTin hp))
  have hf_inj : Set.InjOn f_swap (pairs : Set (Finset ℕ)) := fun T₁ hT₁ T₂ hT₂ heq ↦ by
    dsimp only [f_swap] at heq
    rcases mem_powersetCard.mp (mem_coe.mp hT₁) with ⟨hT₁in, _⟩
    rcases mem_powersetCard.mp (mem_coe.mp hT₂) with ⟨hT₂in, _⟩
    have h1 := hprod_dvd_of hT₁in; have h2 := hprod_dvd_of hT₂in
    have hc1 : b / ∏ p ∈ T₁, p = b / ∏ p ∈ T₂, p := Nat.eq_of_mul_eq_mul_right hp_r_pr.pos heq
    have hc2 : (b / ∏ p ∈ T₁, p) * ∏ p ∈ T₁, p = (b / ∏ p ∈ T₁, p) * ∏ p ∈ T₂, p := by
      calc (b / ∏ p ∈ T₁, p) * ∏ p ∈ T₁, p = b := Nat.div_mul_cancel h1
        _ = (b / ∏ p ∈ T₂, p) * ∏ p ∈ T₂, p := (Nat.div_mul_cancel h2).symm
        _ = (b / ∏ p ∈ T₁, p) * ∏ p ∈ T₂, p := by rw [← hc1]
    have hq_pos : 0 < b / ∏ p ∈ T₁, p := Nat.div_pos (Nat.le_of_dvd hb_pos h1)
      (prod_pos fun p hp ↦ (hQ_pr p (inter_subset_left (hT₁in hp))).pos)
    exact prod_powersetCard_two_injOn (fun p hp ↦ hQ_pr p (inter_subset_left hp))
      hT₁ hT₂ (Nat.eq_of_mul_eq_mul_left hq_pos hc2)
  have hf_mem : ∀ T ∈ pairs, f_swap T ∈ B.filter (· < b) := fun T hT ↦ by
    rcases mem_powersetCard.mp hT with ⟨hTin, hTc⟩
    have hprod_dvd := hprod_dvd_of hTin
    have hprod_pos : 0 < ∏ p ∈ T, p :=
      prod_pos fun p hp ↦ (hQ_pr p (inter_subset_left (hTin hp))).pos
    have hprod_gt : Z_q ^ 2 < ∏ p ∈ T, p := by
      have h1 : ∏ _p ∈ T, (Z_q + 1) ≤ ∏ p ∈ T, p :=
        Finset.prod_le_prod fun p hp ↦ hQ_lo p (inter_subset_left (hTin hp))
      rw [prod_const, hTc] at h1
      have h2 : Z_q ^ 2 < (Z_q + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self Z_q) (by decide)
      exact h2.trans_le h1
    have hf_lt : f_swap T < b := by
      dsimp only [f_swap]
      calc (b / ∏ p ∈ T, p) * p_r < (b / ∏ p ∈ T, p) * ∏ p ∈ T, p := Nat.mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (hp_r_le_Pf.trans hPf_le_sq) hprod_gt)
            (Nat.div_pos (Nat.le_of_dvd hb_pos hprod_dvd) hprod_pos)
        _ = b := Nat.div_mul_cancel hprod_dvd
    have hf_dvd : f_swap T ∣ A := by
      have hdiv1 : (b / ∏ p ∈ T, p) ∣ b := Nat.div_dvd_of_dvd hprod_dvd
      have hcop : Nat.Coprime (b / ∏ p ∈ T, p) p_r :=
        (hp_r_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ hp_r_ndvd (hdvd.trans hdiv1)).symm
      exact hcop.mul_dvd_of_dvd_of_dvd (hdiv1.trans hb_div) (Nat.dvd_of_mem_primeFactors hp_rA)
    have hex_q : ∃ q ∈ Q, q ∣ f_swap T := by
      have hcard_pos : 0 < (Q_in \ T).card := by rw [card_sdiff_of_subset hTin, hTc]; omega
      rcases Finset.card_pos.mp hcard_pos with ⟨q, hq⟩
      rcases mem_sdiff.mp hq with ⟨hqin, hqnT⟩
      have hqQ : q ∈ Q := inter_subset_left hqin
      have hqb : q ∣ b := Nat.dvd_of_mem_primeFactors (inter_subset_right hqin)
      have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
        (hQ_pr q hqQ).coprime_iff_not_dvd.mpr fun hdvd ↦ by
          rcases (Prime.dvd_finsetProd_iff (hQ_pr q hqQ).prime _).mp hdvd with ⟨p, hpT, hqp⟩
          exact hqnT ((Nat.prime_dvd_prime_iff_eq (hQ_pr q hqQ)
            (hQ_pr p (inter_subset_left (hTin hpT)))).mp hqp ▸ hpT)
      have hq_div : q ∣ b / ∏ p ∈ T, p :=
        hcop.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel hprod_dvd])
      exact ⟨q, hqQ, hq_div.trans (dvd_mul_right _ p_r)⟩
    exact hmem_B (f_swap T) hf_dvd hf_lt hex_q
  have hsum_ge : pairs.card * (b * p_r) ≤ (∑ e ∈ pairs.image f_swap, e) * (4 * Z_q ^ 2) := by
    rw [sum_image hf_inj, sum_mul]
    calc pairs.card * (b * p_r) = ∑ _T ∈ pairs, (b * p_r) := (Finset.sum_const _).symm
      _ ≤ ∑ T ∈ pairs, f_swap T * (4 * Z_q ^ 2) := Finset.sum_le_sum fun T hT ↦ by
          rcases mem_powersetCard.mp hT with ⟨hTin, hTc⟩
          have hprod_le : ∏ p ∈ T, p ≤ 4 * Z_q ^ 2 := by
            calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, (2 * Z_q) :=
                  Finset.prod_le_prod fun p hp ↦ hQ_hi p (inter_subset_left (hTin hp))
              _ = (2 * Z_q) ^ 2 := by rw [prod_const, hTc]
              _ = 4 * Z_q ^ 2 := by ring
          calc b * p_r = ((b / ∏ p ∈ T, p) * ∏ p ∈ T, p) * p_r :=
                by rw [Nat.div_mul_cancel (hprod_dvd_of hTin)]
            _ = f_swap T * ∏ p ∈ T, p := by dsimp only [f_swap]; ring
            _ ≤ f_swap T * (4 * Z_q ^ 2) := Nat.mul_le_mul_left _ hprod_le
  have hcoeff : 4 * Z_q ^ 2 ≤ pairs.card * p_r := by
    have h1 : Q.card ^ 2 ≤ 16 * pairs.card := by
      rw [card_powersetCard, sq]; have := choose_two_mul_four_ge hQin_ge3; nlinarith
    have h2 : 64 * Z_q ^ 2 ≤ 16 * pairs.card * P := hQ_card_2.trans (Nat.mul_le_mul_right P h1)
    have h3 : 16 * pairs.card * P ≤ 16 * (pairs.card * p_r) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left pairs.card hp_r_ge_P)
    omega
  have hmul : b * (4 * Z_q ^ 2) ≤ (∑ e ∈ pairs.image f_swap, e) * (4 * Z_q ^ 2) :=
    calc b * (4 * Z_q ^ 2) ≤ b * (pairs.card * p_r) := Nat.mul_le_mul_left b hcoeff
      _ = pairs.card * (b * p_r) := by ring
      _ ≤ (∑ e ∈ pairs.image f_swap, e) * (4 * Z_q ^ 2) := hsum_ge
  exact (Nat.le_of_mul_le_mul_right hmul (by positivity)).trans
    (sum_le_sum_of_subset (Finset.image_subset_iff.mpr hf_mem))

private theorem primeSwap_case1a {A Pf Z_q b p_m : ℕ} {B Q : Finset ℕ}
    (hb_pos : 0 < b) (hb_div : b ∣ A) (hpm_mem : p_m ∈ b.primeFactors)
    (hpm_gt : 2 * Z_q < p_m) (hpm_le_Pf : p_m ≤ Pf)
    (hQ_pr : ∀ q ∈ Q, q.Prime) (hQ_lo : ∀ q ∈ Q, Z_q + 1 ≤ q)
    (hQ_hi : ∀ q ∈ Q, q ≤ 2 * Z_q) (hQ_mem_A : ∀ q ∈ Q, q ∈ A.primeFactors)
    (hmem_B : ∀ e : ℕ, e ∣ A → e < b → (∃ q ∈ Q, q ∣ e) → e ∈ B.filter (· < b))
    (hQ_card_1 : 2 * Pf ≤ Q.card * Z_q)
    (hQout_ge : Q.card ≤ 2 * (Q \ b.primeFactors).card) :
    b ≤ ∑ e ∈ B.filter (· < b), e := by
  let Q_out := Q \ b.primeFactors
  change Q.card ≤ 2 * Q_out.card at hQout_ge
  have hp_m_pr : p_m.Prime := Nat.prime_of_mem_primeFactors hpm_mem
  have hp_m_dvd : p_m ∣ b := Nat.dvd_of_mem_primeFactors hpm_mem
  let f_swap : ℕ → ℕ := fun p ↦ (b / p_m) * p
  have hq_pos : 0 < b / p_m := Nat.div_pos (Nat.le_of_dvd hb_pos hp_m_dvd) hp_m_pr.pos
  have hf_inj : Set.InjOn f_swap (Q_out : Set ℕ) := fun _ _ _ _ heq ↦
    Nat.eq_of_mul_eq_mul_left hq_pos heq
  have hf_mem : ∀ p ∈ Q_out, f_swap p ∈ B.filter (· < b) := fun p hp ↦ by
    rcases mem_sdiff.mp hp with ⟨hpQ, hpnb⟩
    have hp_pr : p.Prime := hQ_pr p hpQ
    have hf_lt : f_swap p < b :=
      (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (hQ_hi p hpQ) hpm_gt) hq_pos).trans_eq
        (Nat.div_mul_cancel hp_m_dvd)
    have hdiv1 : b / p_m ∣ b := Nat.div_dvd_of_dvd hp_m_dvd
    have hp_ndvd : ¬ p ∣ b := fun hdvd ↦
      hpnb (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hb_pos.ne'⟩)
    have hcop : Nat.Coprime (b / p_m) p :=
      (hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ hp_ndvd (hdvd.trans hdiv1)).symm
    have hf_dvd : f_swap p ∣ A := hcop.mul_dvd_of_dvd_of_dvd
      (hdiv1.trans hb_div) (Nat.dvd_of_mem_primeFactors (hQ_mem_A p hpQ))
    exact hmem_B (f_swap p) hf_dvd hf_lt ⟨p, hpQ, dvd_mul_left p _⟩
  have hsum_ge : Q_out.card * (b * Z_q) ≤ (∑ e ∈ Q_out.image f_swap, e) * Pf := by
    rw [sum_image hf_inj, sum_mul]
    calc Q_out.card * (b * Z_q) = ∑ _p ∈ Q_out, (b * Z_q) := (Finset.sum_const _).symm
      _ ≤ ∑ p ∈ Q_out, f_swap p * Pf := Finset.sum_le_sum fun p hp ↦ by
          have hpQ : p ∈ Q := (mem_sdiff.mp hp).1
          calc b * Z_q = ((b / p_m) * p_m) * Z_q := by rw [Nat.div_mul_cancel hp_m_dvd]
            _ = ((b / p_m) * Z_q) * p_m := by ring
            _ ≤ ((b / p_m) * p) * p_m := Nat.mul_le_mul_right p_m
                (Nat.mul_le_mul_left _ (by have := hQ_lo p hpQ; omega))
            _ ≤ f_swap p * Pf := Nat.mul_le_mul_left _ hpm_le_Pf
  have hcoeff : Pf ≤ Q_out.card * Z_q := by nlinarith
  have hPf_pos : 0 < Pf := lt_of_lt_of_le (by omega) hpm_le_Pf
  have hmul : b * Pf ≤ (∑ e ∈ Q_out.image f_swap, e) * Pf :=
    calc b * Pf ≤ b * (Q_out.card * Z_q) := Nat.mul_le_mul_left b hcoeff
      _ = Q_out.card * (b * Z_q) := by ring
      _ ≤ (∑ e ∈ Q_out.image f_swap, e) * Pf := hsum_ge
  exact (Nat.le_of_mul_le_mul_right hmul hPf_pos).trans
    (sum_le_sum_of_subset (Finset.image_subset_iff.mpr hf_mem))

private theorem primeSwap_case1b {A Z_q b : ℕ} {B Q : Finset ℕ}
    (hA_sq : Squarefree A) (hb_pos : 0 < b) (hb_div : b ∣ A)
    (hb_gt : 4 * (2 * Z_q) ^ 3 < b) (hb_pf_le : ∀ p ∈ b.primeFactors, p ≤ 2 * Z_q)
    (hQ_pr : ∀ q ∈ Q, q.Prime) (hQ_lo : ∀ q ∈ Q, Z_q + 1 ≤ q)
    (hQ_hi : ∀ q ∈ Q, q ≤ 2 * Z_q) (hQ_mem_A : ∀ q ∈ Q, q ∈ A.primeFactors)
    (hmem_B : ∀ e : ℕ, e ∣ A → e < b → (∃ q ∈ Q, q ∣ e) → e ∈ B.filter (· < b))
    (hZq_pos : 0 < Z_q) (hQ_card_3 : 128 * Z_q ≤ Q.card ^ 2)
    (hQout_ge3 : 3 ≤ (Q \ b.primeFactors).card)
    (hQout_ge : Q.card ≤ 2 * (Q \ b.primeFactors).card) :
    b ≤ ∑ e ∈ B.filter (· < b), e := by
  let Q_out := Q \ b.primeFactors
  change 3 ≤ Q_out.card at hQout_ge3
  change Q.card ≤ 2 * Q_out.card at hQout_ge
  have hb_eq_prod : ∏ p ∈ b.primeFactors, p = b :=
    Nat.prod_primeFactors_of_squarefree (hA_sq.squarefree_of_dvd hb_div)
  have hB_lt : (2 * Z_q) ^ 2 < ∏ p ∈ b.primeFactors, p := by
    rw [hb_eq_prod]
    have h1 : (2 * Z_q) ^ 2 ≤ 4 * (2 * Z_q) ^ 3 := by
      calc (2 * Z_q) ^ 2 = (2 * Z_q) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (2 * Z_q) ^ 2 * (4 * (2 * Z_q)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (2 * Z_q) ^ 3 := by ring
    exact h1.trans_lt hb_gt
  obtain ⟨I₀, hI₀_sub, hD_gt, hD_le⟩ := exists_subset_prod_gt_le
    (B := (2 * Z_q) ^ 2) (M := 2 * Z_q) (Nat.succ_le_of_lt (by positivity)) hb_pf_le hB_lt
  set D : ℕ := ∏ p ∈ I₀, p
  have hD_dvd_b : D ∣ b :=
    Finset.prod_primes_dvd b (fun p hp ↦ (Nat.prime_of_mem_primeFactors (hI₀_sub hp)).prime)
      fun p hp ↦ Nat.dvd_of_mem_primeFactors (hI₀_sub hp)
  have hD_pos : 0 < D := prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hI₀_sub hp)).pos
  have hq_pos : 0 < b / D := Nat.div_pos (Nat.le_of_dvd hb_pos hD_dvd_b) hD_pos
  let pairs := Q_out.powersetCard 2
  let f_swap : Finset ℕ → ℕ := fun T ↦ (b / D) * ∏ p ∈ T, p
  have hf_inj : Set.InjOn f_swap (pairs : Set (Finset ℕ)) := fun T₁ hT₁ T₂ hT₂ heq ↦
    prod_powersetCard_two_injOn (fun p hp ↦ hQ_pr p (sdiff_subset hp)) hT₁ hT₂
      (Nat.eq_of_mul_eq_mul_left hq_pos heq)
  have hf_mem : ∀ T ∈ pairs, f_swap T ∈ B.filter (· < b) := fun T hT ↦ by
    rcases mem_powersetCard.mp hT with ⟨hTout, hTc⟩
    have hprod_le : ∏ p ∈ T, p ≤ (2 * Z_q) ^ 2 := by
      calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, (2 * Z_q) :=
            Finset.prod_le_prod fun p hp ↦ hQ_hi p (sdiff_subset (hTout hp))
        _ = (2 * Z_q) ^ 2 := by rw [prod_const, hTc]
    have hf_lt : f_swap T < b :=
      (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hprod_le hD_gt) hq_pos).trans_eq
        (Nat.div_mul_cancel hD_dvd_b)
    have hdiv1 : b / D ∣ b := Nat.div_dvd_of_dvd hD_dvd_b
    have hcop : Nat.Coprime (b / D) (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp ↦ by
      rcases mem_sdiff.mp (hTout hp) with ⟨hpQ, hpnb⟩
      have hp_pr : p.Prime := hQ_pr p hpQ
      have hp_ndvd : ¬ p ∣ b := fun hdvd ↦
        hpnb (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hb_pos.ne'⟩)
      exact (hp_pr.coprime_iff_not_dvd.mpr fun hdvd ↦ hp_ndvd (hdvd.trans hdiv1)).symm
    have hprod_dvd_A : (∏ p ∈ T, p) ∣ A :=
      Finset.prod_primes_dvd A (fun p hp ↦ (hQ_pr p (sdiff_subset (hTout hp))).prime)
        fun p hp ↦ Nat.dvd_of_mem_primeFactors (hQ_mem_A p (sdiff_subset (hTout hp)))
    rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨q, hqT⟩
    exact hmem_B (f_swap T) (hcop.mul_dvd_of_dvd_of_dvd (hdiv1.trans hb_div) hprod_dvd_A) hf_lt
      ⟨q, sdiff_subset (hTout hqT), (Finset.dvd_prod_of_mem id hqT).trans (dvd_mul_left _ _)⟩
  have hD_le' : D ≤ 8 * Z_q ^ 3 := by
    have : (2 * Z_q) ^ 2 * (2 * Z_q) = 8 * Z_q ^ 3 := by ring
    omega
  have hsum_ge :
      pairs.card * (b * Z_q ^ 2) ≤ (∑ e ∈ pairs.image f_swap, e) * (8 * Z_q ^ 3) := by
    rw [sum_image hf_inj, sum_mul]
    calc pairs.card * (b * Z_q ^ 2) = ∑ _T ∈ pairs, (b * Z_q ^ 2) := (Finset.sum_const _).symm
      _ ≤ ∑ T ∈ pairs, f_swap T * (8 * Z_q ^ 3) := Finset.sum_le_sum fun T hT ↦ by
          rcases mem_powersetCard.mp hT with ⟨hTout, hTc⟩
          have hprod_ge : Z_q ^ 2 ≤ ∏ p ∈ T, p := by
            have h1 : ∏ _p ∈ T, Z_q ≤ ∏ p ∈ T, p := Finset.prod_le_prod fun p hp ↦ by
              have := hQ_lo p (sdiff_subset (hTout hp)); omega
            rwa [prod_const, hTc] at h1
          calc b * Z_q ^ 2 = ((b / D) * D) * Z_q ^ 2 := by rw [Nat.div_mul_cancel hD_dvd_b]
            _ = ((b / D) * Z_q ^ 2) * D := by ring
            _ ≤ ((b / D) * ∏ p ∈ T, p) * D :=
                Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ hprod_ge)
            _ ≤ f_swap T * (8 * Z_q ^ 3) := Nat.mul_le_mul_left _ hD_le'
  have hcoeff : 8 * Z_q ^ 3 ≤ pairs.card * Z_q ^ 2 := by
    have h1 : Q.card ^ 2 ≤ 16 * pairs.card := by
      rw [card_powersetCard, sq]; have := choose_two_mul_four_ge hQout_ge3; nlinarith
    have h2 : 8 * Z_q ≤ pairs.card := by omega
    calc 8 * Z_q ^ 3 = (8 * Z_q) * Z_q ^ 2 := by ring
      _ ≤ pairs.card * Z_q ^ 2 := Nat.mul_le_mul_right (Z_q ^ 2) h2
  have hmul : b * (8 * Z_q ^ 3) ≤ (∑ e ∈ pairs.image f_swap, e) * (8 * Z_q ^ 3) :=
    calc b * (8 * Z_q ^ 3) ≤ b * (pairs.card * Z_q ^ 2) := Nat.mul_le_mul_left b hcoeff
      _ = pairs.card * (b * Z_q ^ 2) := by ring
      _ ≤ (∑ e ∈ pairs.image f_swap, e) * (8 * Z_q ^ 3) := hsum_ge
  exact (Nat.le_of_mul_le_mul_right hmul (by positivity)).trans
    (sum_le_sum_of_subset (Finset.image_subset_iff.mpr hf_mem))

/-- Prime-swap divisor-sum bound for a squarefree integer `A` and excluded proper-divisor
subset `D₁`: if `Q` is a sufficiently large set of prime factors of `A` lying in
`[Z_q + 1, 2 * Z_q]` that are disjoint from the prime factors of elements of `D₁`, then every
remaining proper divisor `b ∈ B₁ = (A.divisors.erase A) \ D₁` satisfies either
`b ≤ 4 * (2 * Z_q) ^ 3` or `b ≤ ∑ e ∈ B₁.filter (· < b), e`. -/
public theorem primeSwap_divisor_bound {A P Pf Z_q : ℕ} {D₁ B₁ Q : Finset ℕ}
    (hA_sq : Squarefree A)
    (hB₁_def : B₁ = (A.divisors.erase A) \ D₁)
    (hA_pf_lo : ∀ q ∈ A.primeFactors, P ≤ q)
    (hA_pf_le : ∀ q ∈ A.primeFactors, q ≤ Pf)
    (hD₁_disj : ∀ d ∈ D₁, ∀ q ∈ Q, q ∉ d.primeFactors)
    (hQ_pr : ∀ q ∈ Q, q.Prime)
    (hQ_lo : ∀ q ∈ Q, Z_q + 1 ≤ q)
    (hQ_hi : ∀ q ∈ Q, q ≤ 2 * Z_q)
    (hQ_mem_A : ∀ q ∈ Q, q ∈ A.primeFactors)
    (hZq_pos : 0 < Z_q)
    (hPf_le_sq : Pf ≤ Z_q ^ 2)
    (hQ_card_1 : 2 * Pf ≤ Q.card * Z_q)
    (hQ_card_2 : 64 * Z_q ^ 2 ≤ Q.card ^ 2 * P)
    (hQ_card_3 : 128 * Z_q ≤ Q.card ^ 2) :
    ∀ b ∈ B₁, b ≤ 4 * (2 * Z_q) ^ 3 ∨ b ≤ ∑ e ∈ B₁.filter (· < b), e := by
  intro b hb
  by_cases hb_small : b ≤ 4 * (2 * Z_q) ^ 3
  · exact Or.inl hb_small
  push Not at hb_small
  refine Or.inr ?_
  have hA_pos : 0 < A := Nat.pos_of_ne_zero hA_sq.ne_zero
  have hQ_card_ge : 6 ≤ Q.card := by
    by_contra hlt; push Not at hlt
    have : Q.card ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hb_erase : b ∈ A.divisors.erase A := (mem_sdiff.mp (hB₁_def ▸ hb)).1
  have hb_ne_A : b ≠ A := (mem_erase.mp hb_erase).1
  have hb_div : b ∣ A := Nat.dvd_of_mem_divisors (mem_erase.mp hb_erase).2
  have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_div hA_pos
  have hb_lt_A : b < A := lt_of_le_of_ne (Nat.le_of_dvd hA_pos hb_div) hb_ne_A
  have hb_pf_le_Pf : ∀ q ∈ b.primeFactors, q ≤ Pf := fun q hq ↦
    hA_pf_le q (Nat.primeFactors_mono hb_div hA_pos.ne' hq)
  have hmem_B₁ : ∀ e : ℕ, e ∣ A → e < b → (∃ q ∈ Q, q ∣ e) → e ∈ B₁.filter (· < b) := by
    intro e he_dvd he_lt ⟨q, hqQ, hqe⟩
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hA_pos
    have he_not_D₁ : e ∉ D₁ := fun heD ↦
      hD₁_disj e heD q hqQ (Nat.mem_primeFactors.mpr ⟨hQ_pr q hqQ, hqe, he_pos.ne'⟩)
    exact mem_filter.mpr ⟨hB₁_def ▸ mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨ne_of_lt (he_lt.trans hb_lt_A), Nat.mem_divisors.mpr ⟨he_dvd, hA_pos.ne'⟩⟩,
      he_not_D₁⟩, he_lt⟩
  have hQ_split : Q.card = (Q ∩ b.primeFactors).card + (Q \ b.primeFactors).card :=
    (Finset.card_inter_add_card_sdiff Q b.primeFactors).symm
  rcases le_or_gt (Q \ b.primeFactors).card (Q ∩ b.primeFactors).card with hcase2 | hcase1
  · exact primeSwap_case2 hA_sq hb_pos hb_div hb_lt_A hA_pf_lo hA_pf_le hQ_pr
      hQ_lo hQ_hi hmem_B₁ hZq_pos hPf_le_sq hQ_card_2 (by omega) (by omega)
  · by_cases hex_big : ∃ p_m ∈ b.primeFactors, 2 * Z_q < p_m
    · rcases hex_big with ⟨p_m, hp_mb, hp_m_gt⟩
      exact primeSwap_case1a hb_pos hb_div hp_mb hp_m_gt (hb_pf_le_Pf p_m hp_mb)
        hQ_pr hQ_lo hQ_hi hQ_mem_A hmem_B₁ hQ_card_1 (by omega)
    · push Not at hex_big
      exact primeSwap_case1b hA_sq hb_pos hb_div hb_small hex_big hQ_pr hQ_lo hQ_hi
        hQ_mem_A hmem_B₁ hZq_pos hQ_card_3 (by omega) (by omega)

end SwapStep

end PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller

namespace Nat

open Finset

/-- Legacy wrapper for
`PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.primeSwap_divisor_bound`, specializing
`Q_k = primesInIcc (Z_q + 1) (2 * Z_q)` and combining the two disjuncts into
`b ≤ (U₁ - L₁) + ∑ e ∈ B₁ with e < b, e + 1`. -/
public theorem minimal_abundant_B_step {A_k P Pf X Z_q U₁ L₁ : ℕ}
    {D₁ B₁ Q_k : Finset ℕ}
    (hA_sq : Squarefree A_k) (hA_pos : 0 < A_k)
    (hB₁_def : B₁ = (A_k.divisors.erase A_k) \ D₁)
    (hA_pf_lo : ∀ q ∈ A_k.primeFactors, P ≤ q)
    (hA_pf_le : ∀ q ∈ A_k.primeFactors, q ≤ Pf)
    (hD₁_pf : ∀ d ∈ D₁, ∀ q ∈ d.primeFactors, q ≤ 2 * X)
    (hQ_def : Q_k = primesInIcc (Z_q + 1) (2 * Z_q))
    (hQ_mem_A : ∀ q ∈ Q_k, q ∈ A_k.primeFactors)
    (h2X_lt_Zq : 2 * X < Z_q + 1)
    (hZq_ge : 16 ≤ Z_q)
    (hPf_le_sq : Pf ≤ Z_q ^ 2)
    (hQ_card_1 : 2 * Pf ≤ Q_k.card * Z_q)
    (hQ_card_2 : 64 * Z_q ^ 2 ≤ Q_k.card * Q_k.card * P)
    (hQ_card_3 : 128 * Z_q ^ 3 ≤ Q_k.card * Q_k.card * Z_q ^ 2)
    (hQ_card_ge : 6 ≤ Q_k.card)
    (hW₁_gt : 4 * (2 * Z_q) ^ 3 ≤ U₁ - L₁) :
    ∀ b ∈ B₁, b ≤ (U₁ - L₁) + (∑ e ∈ B₁.filter (· < b), e) + 1 := by
  have _ := hA_pos
  have _ := hQ_card_ge
  have hZq_pos : 0 < Z_q := by omega
  have hQ_pr : ∀ q ∈ Q_k, q.Prime := fun q hq ↦ (mem_primesInIcc.mp (hQ_def ▸ hq)).2.2
  have hQ_lo : ∀ q ∈ Q_k, Z_q + 1 ≤ q := fun q hq ↦ (mem_primesInIcc.mp (hQ_def ▸ hq)).1
  have hQ_hi : ∀ q ∈ Q_k, q ≤ 2 * Z_q := fun q hq ↦ (mem_primesInIcc.mp (hQ_def ▸ hq)).2.1
  have hD₁_disj : ∀ d ∈ D₁, ∀ q ∈ Q_k, q ∉ d.primeFactors := fun d hd q hq hqd ↦ by
    have h1 := hD₁_pf d hd q hqd
    have h2 := hQ_lo q hq
    omega
  have hQ_card_2' : 64 * Z_q ^ 2 ≤ Q_k.card ^ 2 * P := by simpa [sq] using hQ_card_2
  have hQ_card_3' : 128 * Z_q ≤ Q_k.card ^ 2 := by
    have hmul : 128 * Z_q * Z_q ^ 2 ≤ Q_k.card ^ 2 * Z_q ^ 2 := by
      calc 128 * Z_q * Z_q ^ 2 = 128 * Z_q ^ 3 := by ring
        _ ≤ Q_k.card * Q_k.card * Z_q ^ 2 := hQ_card_3
        _ = Q_k.card ^ 2 * Z_q ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  intro b hb
  rcases PaperLib.NumberTheory.ArithmeticFunction.OddZumkeller.primeSwap_divisor_bound
    hA_sq hB₁_def hA_pf_lo hA_pf_le hD₁_disj hQ_pr hQ_lo hQ_hi hQ_mem_A
    hZq_pos hPf_le_sq hQ_card_1 hQ_card_2' hQ_card_3' b hb with hsmall | hsum
  · omega
  · omega

end Nat
