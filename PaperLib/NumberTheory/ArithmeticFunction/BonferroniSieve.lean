module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import PaperLib.NumberTheory.Sieve.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.NumberTheory.ArithmeticFunction.CarmichaelNormalOrder
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.Sieve.MultiplicativeUpperBound
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal

/-!
# Inclusion-Exclusion Sieve and Variance Bounds for Prime Divisors of Carmichael's Function

This module develops the sieve-theoretic core of the Erdős–Pomerance–Schmutz (1991) two-term
asymptotic for $\log(n / \lambda(n))$:

1. **Elementary Bonferroni inclusion-exclusion sieve**: for any finite set $\mathcal{P}$ of primes
   not exceeding $z \ge 1$, any $N \ge 1$, and any $k \in \mathbb{N}$ satisfying
   $6 \sum_{p \in \mathcal{P}} 1 / p \le 2 k$,
   $$\left|\frac{1}{N} \#\{1 \le n \le N : \forall p \in \mathcal{P},\; p \nmid n\}
     - \prod_{p \in \mathcal{P}} \left(1 - \frac{1}{p}\right)\right|
     \le \left(\frac{1}{2}\right)^{2k} + \frac{z^{2k + 1}}{N}.$$
2. **Uniform Halberstam–Richert upper bound for $q \nmid \lambda(n)$**: combining the
   multiplicative upper bound of `PaperLib.NumberTheory.Sieve.MultiplicativeUpperBound`, Mertens'
   third theorem, and the Siegel–Walfisz reciprocal sum in progressions yields a uniform constant
   $C > 0$ such that for all $N > e^e$ and all primes $q \le \log N$,
   $$\frac{1}{N} \#\{1 \le n \le N : q \nmid \lambda(n)\}
     \le \frac{1}{\sqrt{N}} + C \exp\!\left(-\frac{\log \log N}{q - 1}\right).$$
3. **Windowed mean, $L^1$-truncation, and $L^2$-variance bounds** on the indicator sum
   $W_0(n) = \sum_{y_1 < q \le y_2} \mathbf{1}_{q \nmid \lambda(n)} \log q$ and its small-prime
   sifted surrogate $\widetilde{W}(n) = \sum_{y_1 < q \le y_2} \mathbf{1}_{\forall p \in
   \mathcal{P}_q(z),\, p \nmid n} \log q$, together with the $L^1$-negligibility of small primes
   $q \le y_1 = L_2 / (4 \log L_3)$.

## References

- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
- H. Halberstam and H.-E. Richert (1974), *Sieve Methods*, Academic Press, London.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.Nat

/-! ### Part 1: Elementary Bonferroni Inclusion-Exclusion Sieve -/

private lemma floor_natCast_div (N d : ℕ) : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    refine (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg N) hd0.le)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self N d
    · rw [div_lt_iff₀ hd0]
      have h : N < (N / d + 1) * d := by
        have h1 := Nat.div_add_mod N d
        have h2 := Nat.mod_lt N (Nat.pos_of_ne_zero hd)
        nlinarith
      exact_mod_cast h

private lemma sum_range_neg_one_pow_mul_choose (a r : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose a j : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (a - 1) r : ℝ) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hch : Nat.choose a (m + 1) = Nat.choose (a - 1) m + Nat.choose (a - 1) (m + 1) := by
      cases a with
      | zero => omega
      | succ b => simp [Nat.choose_succ_succ]
    rw [hch, Nat.cast_add, pow_succ]
    ring

private lemma primeFactors_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha : a.Prime := hS a (mem_cons_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hS p (mem_cons_of_mem hp)
    have hprod_ne : ∏ p ∈ s, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hs p hp).ne_zero
    rw [prod_cons, Nat.primeFactors_mul ha.ne_zero hprod_ne, ha.primeFactors, ih hs]
    ext x; simp

private lemma prod_dvd_iff_subset_filter_dvd {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hSP : S ⊆ P) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ S ⊆ P.filter (· ∣ n) := by
  constructor
  · intro hdvd p hp
    exact mem_filter.mpr ⟨hSP hp, (dvd_prod_of_mem _ hp).trans hdvd⟩
  · intro hsub
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hSP hp)
    have hS_dvd : ∀ p ∈ S, p ∣ n := fun p hp ↦ (mem_filter.mp (hsub hp)).2
    clear hSP hsub
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [prod_cons]
      have ha : a.Prime := hS_pr a (mem_cons_self a s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hS_pr p (mem_cons_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp ↦
          (Nat.coprime_primes ha (hs_pr p hp)).mpr fun heq ↦ has (heq ▸ hp)
      exact hcop.mul_dvd_of_dvd_of_dvd (hS_dvd a (mem_cons_self a s))
        (ih hs_pr fun p hp ↦ hS_dvd p (mem_cons_of_mem hp))

private lemma sum_powerset_card_le_indicator_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n r : ℕ) :
    (∑ S ∈ P.powerset.filter (·.card ≤ r),
        (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose (P.filter (· ∣ n)).card j : ℝ) := by
  let A := P.filter (· ∣ n)
  have h1 : (∑ S ∈ P.powerset.filter (·.card ≤ r),
      (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) =
      ∑ S ∈ A.powerset.filter (·.card ≤ r), (-1 : ℝ) ^ S.card := by
    have hrew : (∑ S ∈ P.powerset.filter (·.card ≤ r),
        (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) =
        ∑ S ∈ (P.powerset.filter (·.card ≤ r)).filter (fun S ↦ (∏ p ∈ S, p) ∣ n),
          (-1 : ℝ) ^ S.card := by
      rw [sum_filter (s := P.powerset.filter (·.card ≤ r))]
      exact sum_congr rfl fun S _ ↦ by by_cases h : (∏ p ∈ S, p) ∣ n <;> simp [h]
    rw [hrew]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSP, hcard⟩, hdvd⟩
      exact ⟨(prod_dvd_iff_subset_filter_dvd hP hSP n).mp hdvd, hcard⟩
    · rintro ⟨hSA, hcard⟩
      have hSP : S ⊆ P := hSA.trans (filter_subset _ _)
      exact ⟨⟨hSP, hcard⟩, (prod_dvd_iff_subset_filter_dvd hP hSP n).mpr hSA⟩
  rw [h1]
  have hpart : A.powerset.filter (·.card ≤ r) =
      (range (r + 1)).biUnion (fun j ↦ A.powersetCard j) := by
    ext S; simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hSA, hle⟩; exact ⟨S.card, by omega, hSA, rfl⟩
    · rintro ⟨j, hj, hSA, hcard⟩; exact ⟨hSA, by omega⟩
  rw [hpart, sum_biUnion]
  · refine sum_congr rfl fun j _ ↦ ?_
    calc ∑ S ∈ A.powersetCard j, (-1 : ℝ) ^ S.card
        = ∑ _S ∈ A.powersetCard j, (-1 : ℝ) ^ j :=
          sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2]
      _ = (-1 : ℝ) ^ j * (Nat.choose A.card j : ℝ) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun S hSi hSj ↦
      hij ((mem_powersetCard.mp hSi).2.symm.trans (mem_powersetCard.mp hSj).2)

private lemma sum_powerset_card_le_indicator_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n k : ℕ) :
    (∑ S ∈ P.powerset.filter (·.card ≤ 2 * k + 1),
        (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) ≤
      (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) ∧
    (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      ∑ S ∈ P.powerset.filter (·.card ≤ 2 * k),
        (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0 := by
  rw [sum_powerset_card_le_indicator_eq hP n (2 * k + 1),
    sum_powerset_card_le_indicator_eq hP n (2 * k)]
  by_cases hA : (P.filter (· ∣ n)).card = 0
  · have hno : ∀ p ∈ P, ¬ p ∣ n := by
      intro p hp hd
      have : p ∈ P.filter (· ∣ n) := mem_filter.mpr ⟨hp, hd⟩
      rw [card_eq_zero] at hA; rw [hA] at this; exact notMem_empty p this
    have hite : (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hno h
    rw [hite, hA]
    have hsum : ∀ r : ℕ, ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
      intro r; induction r with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, Nat.choose_zero_succ]; simp
    exact ⟨le_of_eq (hsum (2 * k + 1)), le_of_eq (hsum (2 * k)).symm⟩
  · have hA1 : 1 ≤ (P.filter (· ∣ n)).card := Nat.one_le_iff_ne_zero.mpr hA
    have hnot : ¬ ∀ p ∈ P, ¬ p ∣ n := by
      intro hall
      have hemp : P.filter (· ∣ n) = ∅ := filter_eq_empty_iff.mpr hall
      rw [hemp, card_empty] at hA; exact hA rfl
    simp only [hnot, ↓reduceIte]
    rw [sum_range_neg_one_pow_mul_choose _ (2 * k + 1) hA1,
      sum_range_neg_one_pow_mul_choose _ (2 * k) hA1]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hodd, heven]
    have hnn1 : (0 : ℝ) ≤ (Nat.choose ((P.filter (· ∣ n)).card - 1) (2 * k + 1) : ℝ) :=
      Nat.cast_nonneg _
    exact ⟨by linarith,
      by linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose ((P.filter (· ∣ n)).card - 1) (2 * k))]⟩

private lemma card_powerset_filter_le_pow {P : Finset ℕ} {z : ℝ} (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) (r : ℕ) :
    ((P.powerset.filter (·.card ≤ r)).card : ℝ) ≤ z ^ r := by
  let emb : Finset ℕ → ℕ := fun S ↦ ∏ p ∈ S, p
  have hinj : Set.InjOn emb (P.powerset.filter (·.card ≤ r) : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : ∀ p ∈ S₁, p.Prime := fun p hp ↦
      (hP p (mem_powerset.mp (mem_filter.mp hS₁).1 hp)).1
    have h2 : ∀ p ∈ S₂, p.Prime := fun p hp ↦
      (hP p (mem_powerset.mp (mem_filter.mp hS₂).1 hp)).1
    rw [← primeFactors_prod_of_primes h1, ← primeFactors_prod_of_primes h2]
    exact congrArg Nat.primeFactors heq
  have hmaps : (P.powerset.filter (·.card ≤ r)).image emb ⊆ Icc 1 (⌊z⌋₊ ^ r) := by
    intro d hd; rcases mem_image.mp hd with ⟨S, hS, rfl⟩
    rcases mem_filter.mp hS with ⟨hSP, hcard⟩
    have h1 : 1 ≤ ∏ p ∈ S, p :=
      Finset.one_le_prod fun p hp ↦ (hP p (mem_powerset.mp hSP hp)).1.pos
    have hle : ∏ p ∈ S, p ≤ ⌊z⌋₊ ^ r := by
      calc ∏ p ∈ S, p ≤ ∏ _p ∈ S, ⌊z⌋₊ :=
            Finset.prod_le_prod fun p hp ↦ Nat.le_floor (hP p (mem_powerset.mp hSP hp)).2
        _ = ⌊z⌋₊ ^ S.card := by simp
        _ ≤ ⌊z⌋₊ ^ r := Nat.pow_le_pow_right (Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ z)) hcard
    exact mem_Icc.mpr ⟨h1, hle⟩
  have hcard_nat : (P.powerset.filter (·.card ≤ r)).card ≤ ⌊z⌋₊ ^ r := by
    calc (P.powerset.filter (·.card ≤ r)).card
        = ((P.powerset.filter (·.card ≤ r)).image emb).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 (⌊z⌋₊ ^ r)).card := card_le_card hmaps
      _ = ⌊z⌋₊ ^ r := by simp
  calc ((P.powerset.filter (·.card ≤ r)).card : ℝ)
      ≤ ((⌊z⌋₊ ^ r : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (⌊z⌋₊ : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ z ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) r

private lemma sum_powersetCard_inv_prod_le {P : Finset ℕ} (_hP : ∀ p ∈ P, 1 ≤ p) (j : ℕ) :
    ∑ S ∈ P.powersetCard j, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ j / (Nat.factorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ m ih =>
    let Sm := ∑ S ∈ P.powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)
    let Sm1 := ∑ T ∈ P.powersetCard (m + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)
    let Λ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    have hstep : ((m + 1 : ℕ) : ℝ) * Sm1 ≤ Sm * Λ := by
      have hlhs : ((m + 1 : ℕ) : ℝ) * Sm1 =
          ∑ T ∈ P.powersetCard (m + 1), ∑ p ∈ T, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
        dsimp only [Sm1]; rw [mul_sum]
        refine sum_congr rfl fun T hT ↦ ?_
        rw [sum_const, (mem_powersetCard.mp hT).2, nsmul_eq_mul]
      have hrhs : Sm * Λ =
          ∑ x ∈ (P.powersetCard m) ×ˢ P,
            ((1 : ℝ) / ((∏ q ∈ x.1, q : ℕ) : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        dsimp only [Sm, Λ]; rw [sum_mul_sum, sum_product]
      let Dom := (P.powersetCard (m + 1)).sigma fun T ↦ T
      let φ : (Σ _ : Finset ℕ, ℕ) → Finset ℕ × ℕ := fun x ↦ (x.1.erase x.2, x.2)
      have hinj : ∀ x₁ ∈ Dom, ∀ x₂ ∈ Dom, φ x₁ = φ x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        rcases mem_sigma.mp hx₁ with ⟨_, hp₁⟩
        rcases mem_sigma.mp hx₂ with ⟨_, hp₂⟩
        have h2 : x₁.2 = x₂.2 := congrArg Prod.snd heq
        have h1 : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := congrArg Prod.fst heq
        have hset : x₁.1 = x₂.1 := by
          rw [← insert_erase hp₁, ← insert_erase hp₂, h1, h2]
        rcases x₁ with ⟨T₁, p₁⟩; rcases x₂ with ⟨T₂, p₂⟩
        dsimp only at hset h2; subst hset; subst h2; rfl
      have hmaps : Dom.image φ ⊆ (P.powersetCard m) ×ˢ P := by
        intro y hy; rcases mem_image.mp hy with ⟨⟨T, p⟩, hTp, rfl⟩
        rcases mem_sigma.mp hTp with ⟨hT, hpT⟩
        rcases mem_powersetCard.mp hT with ⟨hTP, hcard⟩
        refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset p T).trans hTP, ?_⟩, hTP hpT⟩
        rw [card_erase_of_mem hpT, hcard, Nat.add_sub_cancel]
      have hval : ∀ x ∈ Dom, (1 : ℝ) / ((∏ q ∈ x.1, q : ℕ) : ℝ) =
          ((1 : ℝ) / ((∏ q ∈ (φ x).1, q : ℕ) : ℝ)) * ((1 : ℝ) / ((φ x).2 : ℝ)) := by
        intro ⟨T, p⟩ hTp
        rcases mem_sigma.mp hTp with ⟨_, hpT⟩
        dsimp only [φ]
        rw [← Finset.mul_prod_erase T (fun q ↦ q) hpT, Nat.cast_mul]
        ring
      rw [hlhs, hrhs]
      calc ∑ T ∈ P.powersetCard (m + 1), ∑ p ∈ T, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)
          = ∑ x ∈ Dom, (1 : ℝ) / ((∏ q ∈ x.1, q : ℕ) : ℝ) :=
            (sum_sigma (P.powersetCard (m + 1)) (fun T ↦ T)
              (fun x ↦ (1 : ℝ) / ((∏ q ∈ x.1, q : ℕ) : ℝ))).symm
        _ = ∑ x ∈ Dom, ((1 : ℝ) / ((∏ q ∈ (φ x).1, q : ℕ) : ℝ)) * ((1 : ℝ) / ((φ x).2 : ℝ)) :=
            sum_congr rfl hval
        _ = ∑ y ∈ Dom.image φ, ((1 : ℝ) / ((∏ q ∈ y.1, q : ℕ) : ℝ)) * ((1 : ℝ) / (y.2 : ℝ)) :=
            (sum_image (f := fun y : Finset ℕ × ℕ ↦
              ((1 : ℝ) / ((∏ q ∈ y.1, q : ℕ) : ℝ)) * ((1 : ℝ) / (y.2 : ℝ))) hinj).symm
        _ ≤ ∑ y ∈ (P.powersetCard m) ×ˢ P,
              ((1 : ℝ) / ((∏ q ∈ y.1, q : ℕ) : ℝ)) * ((1 : ℝ) / (y.2 : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hΛ_nn : 0 ≤ Λ := sum_nonneg fun _ _ ↦ by positivity
    calc Sm1 ≤ (Sm * Λ) / ((m + 1 : ℕ) : ℝ) := (le_div_iff₀' hm1_pos).mpr hstep
      _ ≤ ((Λ ^ m / (Nat.factorial m : ℝ)) * Λ) / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih hΛ_nn) hm1_pos.le
      _ = Λ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

private lemma prod_one_sub_inv_eq_sum_powerset (P : Finset ℕ) :
    ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, ih, powerset_insert, sum_union]
    · rw [sum_image (fun S₁ hS₁ S₂ hS₂ h ↦ by
        have h1 : a ∉ S₁ := fun ha ↦ has (mem_powerset.mp hS₁ ha)
        have h2 : a ∉ S₂ := fun ha ↦ has (mem_powerset.mp hS₂ ha)
        have := congrArg (·.erase a) h
        simpa [erase_insert h1, erase_insert h2] using this)]
      have hterm : ∀ S ∈ s.powerset,
          (-1 : ℝ) ^ (insert a S).card / ((∏ p ∈ insert a S, p : ℕ) : ℝ) =
            -((1 : ℝ) / (a : ℝ)) * ((-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
        intro S hS
        have haS : a ∉ S := fun ha ↦ has (mem_powerset.mp hS ha)
        rw [card_insert_of_notMem haS, prod_insert haS, Nat.cast_mul, pow_succ]
        ring
      rw [sum_congr rfl hterm, ← mul_sum]; ring
    · exact disjoint_left.mpr fun T hT1 hT2 ↦ by
        rcases mem_image.mp hT2 with ⟨S, _, rfl⟩
        exact has (mem_powerset.mp hT1 (mem_insert_self a S))

private lemma abs_sum_powerset_card_le_sub_prod_le {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p)
    {r : ℕ} (hr : 6 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ (r : ℝ)) :
    |(∑ S ∈ P.powerset.filter (·.card ≤ r),
        (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) -
        ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))| ≤ (1 / 2 : ℝ) ^ r := by
  rw [prod_one_sub_inv_eq_sum_powerset,
    ← sum_filter_add_sum_filter_not P.powerset (fun S ↦ S.card ≤ r),
    show (∑ S ∈ P.powerset.filter (·.card ≤ r), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) -
        ((∑ S ∈ P.powerset.filter (·.card ≤ r), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) +
          ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ r),
            (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) =
      -(∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ r),
        (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) by ring, abs_neg]
  let Λ : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hΛ_nn : 0 ≤ Λ := sum_nonneg fun _ _ ↦ by positivity
  have hpart : P.powerset.filter (fun S ↦ ¬ S.card ≤ r) =
      (Icc (r + 1) P.card).biUnion (fun j ↦ P.powersetCard j) := by
    ext S; simp only [mem_filter, mem_powerset, not_le, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hSP, hgt⟩; exact ⟨S.card, ⟨hgt, card_le_card hSP⟩, hSP, rfl⟩
    · rintro ⟨j, ⟨hj1, _⟩, hSP, hcard⟩; exact ⟨hSP, by omega⟩
  have hterm_bd : ∀ j : ℕ, r + 1 ≤ j → Λ ^ j / (Nat.factorial j : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hfac : ((j : ℝ) ^ j) / (Nat.factorial j : ℝ) ≤ Real.exp (j : ℝ) :=
      Real.pow_div_factorial_le_exp (j : ℝ) hj_pos.le j
    have hinv_fac : 1 / (Nat.factorial j : ℝ) ≤ (Real.exp 1 / (j : ℝ)) ^ j := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hfac
      linarith
    have he6 : Real.exp 1 * Λ / (j : ℝ) ≤ 1 / 2 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [div_le_iff₀ hj_pos]
      have hrj : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : r ≤ j)
      nlinarith
    calc Λ ^ j / (Nat.factorial j : ℝ)
        = Λ ^ j * (1 / (Nat.factorial j : ℝ)) := by ring
      _ ≤ Λ ^ j * (Real.exp 1 / (j : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_left hinv_fac (pow_nonneg hΛ_nn j)
      _ = (Real.exp 1 * Λ / (j : ℝ)) ^ j := by rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) he6 j
  calc |∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ r),
          (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)|
      ≤ ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ r),
          |(-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)| := abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ P.powerset.filter (fun S ↦ ¬ S.card ≤ r),
          (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
        refine sum_congr rfl fun S _ ↦ ?_
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    _ = ∑ j ∈ Icc (r + 1) P.card,
          ∑ S ∈ P.powersetCard j, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
        rw [hpart, sum_biUnion]
        intro i _ j _ hij
        exact disjoint_left.mpr fun S hSi hSj ↦
          hij ((mem_powersetCard.mp hSi).2.symm.trans (mem_powersetCard.mp hSj).2)
    _ ≤ ∑ j ∈ Icc (r + 1) P.card, (1 / 2 : ℝ) ^ j :=
        sum_le_sum fun j hj ↦ (sum_powersetCard_inv_prod_le hP j).trans
          (hterm_bd j (mem_Icc.mp hj).1)
    _ ≤ (1 / 2 : ℝ) ^ r := by
        by_cases hle : r + 1 ≤ P.card
        · have hgeom : ∀ m : ℕ, ∑ t ∈ range m, (1 / 2 : ℝ) ^ (r + 1 + t) ≤ (1 / 2 : ℝ) ^ r := by
            intro m; induction m with
            | zero => simp
            | succ s ih =>
              have hval : ∑ t ∈ range (s + 1), (1 / 2 : ℝ) ^ (r + 1 + t) =
                  (1 / 2 : ℝ) ^ r - (1 / 2 : ℝ) ^ (r + 1 + s) := by
                clear ih; induction s with
                | zero => simp [pow_succ]; ring
                | succ u ihu =>
                  rw [sum_range_succ, ihu, show r + 1 + (u + 1) = (r + 1 + u) + 1 by omega,
                    pow_succ]; ring
              rw [hval]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1 + s) by positivity]
          have hbij : ∑ j ∈ Icc (r + 1) P.card, (1 / 2 : ℝ) ^ j =
              ∑ t ∈ range (P.card - r), (1 / 2 : ℝ) ^ (r + 1 + t) := by
            refine sum_bij (fun j _ ↦ j - (r + 1)) (fun j hj ↦ ?_)
              (fun j₁ hj₁ j₂ hj₂ h ↦ by
                have := (mem_Icc.mp hj₁).1; have := (mem_Icc.mp hj₂).1; omega)
              (fun t ht ↦ ⟨r + 1 + t, mem_Icc.mpr ⟨by omega, by
                have := mem_range.mp ht; omega⟩, by omega⟩)
              (fun j hj ↦ by have := (mem_Icc.mp hj).1; congr 1; omega)
            have := mem_Icc.mp hj; exact mem_range.mpr (by omega)
          rw [hbij]; exact hgeom (P.card - r)
        · rw [Icc_eq_empty (by omega), sum_empty]; positivity

/-- **Elementary Bonferroni inclusion-exclusion sieve**: for $N \ge 1$, $z \ge 1$, a finite set
$\mathcal{P}$ of primes $\le z$, and $k \in \mathbb{N}$ satisfying
$6 \sum_{p \in \mathcal{P}} 1 / p \le 2 k$,
$$\left|\frac{1}{N} \#\{1 \le n \le N : \forall p \in \mathcal{P},\; p \nmid n\}
  - \prod_{p \in \mathcal{P}} \left(1 - \frac{1}{p}\right)\right|
  \le \left(\frac{1}{2}\right)^{2k} + \frac{z^{2k + 1}}{N}.$$ -/
theorem abs_card_Icc_no_prime_dvd_div_sub_prod_le {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 1 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) {k : ℕ}
    (hk : 6 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ ((2 * k : ℕ) : ℝ)) :
    |(((Icc 1 N).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) / (N : ℝ) -
        ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))| ≤
      (1 / 2 : ℝ) ^ (2 * k) + z ^ (2 * k + 1) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP p hp).1
  have hP_pos : ∀ p ∈ P, 1 ≤ p := fun p hp ↦ (hP p hp).1.pos
  have hsum_eval : ∀ r : ℕ,
      |((∑ n ∈ Icc 1 N, ∑ S ∈ P.powerset.filter (·.card ≤ r),
          (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) / (N : ℝ)) -
        (∑ S ∈ P.powerset.filter (·.card ≤ r),
          (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ))| ≤ z ^ r / (N : ℝ) := by
    intro r
    rw [sum_comm]
    have hinner : ∀ S ∈ P.powerset.filter (·.card ≤ r),
        (∑ n ∈ Icc 1 N, (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) =
          (-1 : ℝ) ^ S.card * (((N / (∏ p ∈ S, p) : ℕ) : ℝ)) := by
      intro S hS
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hd1 : 1 ≤ ∏ p ∈ S, p :=
        Finset.one_le_prod fun p hp ↦ (hP_pr p (mem_powerset.mp (mem_filter.mp hS).1 hp)).pos
      have hcard : ((Icc 1 N).filter (∏ p ∈ S, p ∣ ·)).card = N / (∏ p ∈ S, p) := by
        let d := ∏ p ∈ S, p
        have hbi : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
          ext m; simp only [mem_filter, mem_Icc, mem_image]
          constructor
          · rintro ⟨⟨hm1, hmN⟩, ⟨t, rfl⟩⟩
            refine ⟨t, ⟨?_, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hmN)⟩, rfl⟩
            by_contra ht0; simp only [not_le, Nat.lt_one_iff] at ht0; subst ht0; omega
          · rintro ⟨t, ⟨ht1, htdiv⟩, rfl⟩
            exact ⟨⟨Nat.mul_pos hd1 ht1, mul_comm t d ▸ (Nat.le_div_iff_mul_le hd1).mp htdiv⟩,
              dvd_mul_right d t⟩
        rw [hbi, card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
          Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast hcard
    rw [sum_congr rfl hinner, sum_div, ← sum_sub_distrib]
    have hpt : ∀ S ∈ P.powerset.filter (·.card ≤ r),
        |(-1 : ℝ) ^ S.card * ((N / (∏ p ∈ S, p) : ℕ) : ℝ) / (N : ℝ) -
            (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)| ≤ 1 / (N : ℝ) := by
      intro S hS
      let d := ∏ p ∈ S, p
      have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp ↦
        (hP_pr p (mem_powerset.mp (mem_filter.mp hS).1 hp)).pos
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      rw [show (-1 : ℝ) ^ S.card * ((N / d : ℕ) : ℝ) / (N : ℝ) -
          (-1 : ℝ) ^ S.card / (d : ℝ) =
        (-1 : ℝ) ^ S.card * (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) / (N : ℝ) by
          field_simp [hN_pos.ne', hd_pos.ne'],
        abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hN_pos]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have hfl_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [← floor_natCast_div]; exact Nat.floor_le (by positivity)
      have hlt_fl : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
        rw [← floor_natCast_div]; linarith [Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ))]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hlt_fl
    calc _ ≤ ∑ _S ∈ P.powerset.filter (·.card ≤ r), (1 : ℝ) / (N : ℝ) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)
      _ = ((P.powerset.filter (·.card ≤ r)).card : ℝ) / (N : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ z ^ r / (N : ℝ) :=
          div_le_div_of_nonneg_right (card_powerset_filter_le_pow hz hP r) hN_pos.le
  have hcard_eq : (((Icc 1 N).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) =
      ∑ n ∈ Icc 1 N, if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hlo : (∑ n ∈ Icc 1 N, ∑ S ∈ P.powerset.filter (·.card ≤ 2 * k + 1),
        (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) / (N : ℝ) ≤
      (((Icc 1 N).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) / (N : ℝ) := by
    rw [hcard_eq]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun n _ ↦ (sum_powerset_card_le_indicator_bounds hP_pr n k).1) hN_pos.le
  have hhi : (((Icc 1 N).filter (fun n ↦ ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) / (N : ℝ) ≤
      (∑ n ∈ Icc 1 N, ∑ S ∈ P.powerset.filter (·.card ≤ 2 * k),
        (-1 : ℝ) ^ S.card * if (∏ p ∈ S, p) ∣ n then 1 else 0) / (N : ℝ) := by
    rw [hcard_eq]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun n _ ↦ (sum_powerset_card_le_indicator_bounds hP_pr n k).2) hN_pos.le
  have hhk1 : 6 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ ((2 * k + 1 : ℕ) : ℝ) :=
    hk.trans (by exact_mod_cast Nat.le_succ (2 * k))
  have hmain_even := abs_sum_powerset_card_le_sub_prod_le hP_pos hk
  have hmain_odd := abs_sum_powerset_card_le_sub_prod_le hP_pos hhk1
  have heval_even := hsum_eval (2 * k)
  have heval_odd := hsum_eval (2 * k + 1)
  have hhalf_le : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)
  have hz_le : z ^ (2 * k) / (N : ℝ) ≤ z ^ (2 * k + 1) / (N : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hz (Nat.le_succ _)) hN_pos.le
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp heval_odd).1, (abs_le.mp hmain_odd).1],
    by linarith [(abs_le.mp heval_even).2, (abs_le.mp hmain_even).2]⟩

end PaperLib.Nat

/-! ### Part 2: Uniform Halberstam–Richert Upper Bound for $q \nmid \lambda(n)$ -/

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

/-- Uniform Halberstam–Richert upper bound for the density of integers $1 \le n \le N$ with
$q \nmid \lambda(n)$: there exists $C > 0$ such that for all $N > e^e$ and every prime
$q \le \log N$,
$\frac{1}{N} \#\{1 \le n \le N : q \nmid \lambda(n)\}
\le \frac{1}{\sqrt{N}} + C \exp(-\frac{\log \log N}{q - 1})$. -/
theorem exists_card_Icc_not_dvd_carmichael_le :
    ∃ C > 0, ∀ N : ℕ, Real.exp (Real.exp 1) < (N : ℝ) →
      ∀ q : ℕ, q.Prime → (q : ℝ) ≤ Real.log (N : ℝ) →
        (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ) / (N : ℝ) ≤
          1 / Real.sqrt (N : ℝ) +
            C * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1)) := by
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le 1 one_pos
  obtain ⟨C_m, hC_m, hMert⟩ := EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le
  let M_mert : ℝ := Real.exp Real.eulerMascheroniConstant + C_m / Real.log 2
  let C : ℝ := 2 * (Real.log 4 + 4) * M_mert * Real.exp (2 * C_sw)
  have hC_pos : 0 < C := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hM_pos : 0 < M_mert := by
      dsimp only [M_mert]; have := Real.log_pos one_lt_two; positivity
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun N hNee q hq hq_le ↦ ?_⟩
  have hN_gt3 : (3 : ℝ) ≤ (N : ℝ) := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
      linarith [Real.add_one_le_exp (Real.exp 1)]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  -- Indicator f(n) = 1 iff no prime p ∣ n has q ∣ p - 1
  let f : ℕ → ℝ := fun n ↦ if ∀ p ∈ n.primeFactors, ¬ q ∣ p - 1 then 1 else 0
  have hf1 : f 1 = 1 := by simp [f]
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_le : ∀ n, f n ≤ 1 := fun n ↦ by dsimp [f]; split_ifs <;> norm_num
  have hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) ≤ f m * f n := fun m n hm hn ↦ by
    dsimp only [f]
    by_cases hmn : ∀ p ∈ (m * n).primeFactors, ¬ q ∣ p - 1
    · have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      rw [Nat.primeFactors_mul hm0 hn0] at hmn
      have hm' : ∀ p ∈ m.primeFactors, ¬ q ∣ p - 1 := fun p hp ↦ hmn p (mem_union_left _ hp)
      have hn' : ∀ p ∈ n.primeFactors, ¬ q ∣ p - 1 := fun p hp ↦ hmn p (mem_union_right _ hp)
      rw [Nat.primeFactors_mul hm0 hn0]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hn' h)]
      norm_num
    · simp only [hmn, ↓reduceIte]; split_ifs <;> norm_num
  have hcard_le_sum : (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ) ≤
      ∑ n ∈ Icc 1 N, f n := by
    have hflt : (Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n) ⊆
        (Icc 1 N).filter (fun n ↦ ∀ p ∈ n.primeFactors, ¬ q ∣ p - 1) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnIcc, hndvd⟩
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hnIcc).1; omega
      refine mem_filter.mpr ⟨hnIcc, fun p hp hqp ↦ hndvd ?_⟩
      have hiff := prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one hn0 hq (Or.inr rfl) le_rfl
      rw [pow_one] at hiff
      exact hiff.mpr (Or.inr ⟨p, hp, hqp⟩)
    calc (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ)
        ≤ (((Icc 1 N).filter (fun n ↦ ∀ p ∈ n.primeFactors, ¬ q ∣ p - 1)).card : ℝ) := by
          exact_mod_cast card_le_card hflt
      _ = ∑ n ∈ Icc 1 N, f n := by
          dsimp only [f]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hhr := Nat.sum_Icc_le_sqrt_add_mul_prod_inv_sub hf1 hf0 hf_le hsub hN_gt3
  rw [Nat.floor_natCast] at hhr
  -- Split the Euler product over primes ≤ N into all primes and primes ≡ 1 (mod q)
  have hprod_split :
      (∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹) =
        (∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))) *
          ∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ)) := by
    have hsub_P : Nat.primesCongrOne q (N : ℝ) ⊆ Nat.primesLE N := fun p hp ↦ by
      rcases Nat.mem_primesCongrOne_iff_le_floor.mp hp with ⟨hpr, hle, _⟩
      rw [Nat.floor_natCast] at hle
      exact Nat.mem_primesLE.mpr ⟨hle, hpr⟩
    have h1 : ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹ =
        ∏ p ∈ (Nat.primesLE N).filter (fun p ↦ p ∉ Nat.primesCongrOne q (N : ℝ)),
          ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← prod_filter_mul_prod_filter_not (Nat.primesLE N)
        (fun p ↦ p ∉ Nat.primesCongrOne q (N : ℝ))]
      have hsec : ∏ p ∈ (Nat.primesLE N).filter (fun p ↦ ¬ p ∉ Nat.primesCongrOne q (N : ℝ)),
          (1 - f p / (p : ℝ))⁻¹ = 1 := by
        refine prod_eq_one fun p hp ↦ ?_
        have hmem : p ∈ Nat.primesCongrOne q (N : ℝ) := not_not.mp (mem_filter.mp hp).2
        have hpr := (Nat.mem_primesCongrOne_iff.mp hmem).1
        have hqp : q ∣ p - 1 :=
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
            (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, (Nat.mem_primesCongrOne_iff.mp hmem).2.2⟩)).2
        have hfp : f p = 0 := by
          dsimp only [f]; rw [ite_eq_right_iff]; intro hall
          exact False.elim (hall p (by simp [hpr.primeFactors]) hqp)
        simp [hfp]
      rw [hsec, mul_one]
      refine prod_congr rfl fun p hp ↦ ?_
      rcases mem_filter.mp hp with ⟨hpP, hnot⟩
      have hpr := (Nat.mem_primesLE.mp hpP).2
      have hleN := (Nat.mem_primesLE.mp hpP).1
      have hfp : f p = 1 := by
        dsimp only [f]; rw [ite_eq_left_iff]; intro hnotall
        exfalso; apply hnotall; intro r hr hqr
        have hrp : r = p := by simpa [hpr.primeFactors] using hr
        subst hrp
        apply hnot
        exact Nat.mem_primesCongrOne_iff_le_floor.mpr ⟨hpr, by rwa [Nat.floor_natCast],
          (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hqr⟩).modEq⟩
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      rw [hfp]; field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    have h2 : (∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))) =
        (∏ p ∈ (Nat.primesLE N).filter (fun p ↦ p ∉ Nat.primesCongrOne q (N : ℝ)),
          ((p : ℝ) / ((p : ℝ) - 1))) *
        ∏ p ∈ Nat.primesCongrOne q (N : ℝ), ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← prod_filter_mul_prod_filter_not (Nat.primesLE N)
        (fun p ↦ p ∉ Nat.primesCongrOne q (N : ℝ))]
      congr 1; refine prod_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [mem_filter, not_not]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub_P h, h⟩⟩
    have hinv : (∏ p ∈ Nat.primesCongrOne q (N : ℝ), ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ))) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    rw [h1, h2, mul_assoc, hinv, mul_one]
  -- Bound Mertens product / log N ≤ M_mert
  have hmert_bd : (∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log (N : ℝ) ≤
      M_mert := by
    have hset : (Icc 1 ⌊(N : ℝ)⌋₊).filter Nat.Prime = Nat.primesLE N := by
      ext p; simp only [mem_filter, mem_Icc, Nat.floor_natCast, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hpN⟩, hpr⟩ ↦ ⟨hpN, hpr⟩, fun ⟨hpN, hpr⟩ ↦ ⟨⟨hpr.pos, hpN⟩, hpr⟩⟩
    have hm := hMert (N : ℝ) (by linarith)
    rw [hset] at hm
    have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two (by linarith)
    have hdiv : C_m / Real.log (N : ℝ) ≤ C_m / Real.log 2 :=
      div_le_div_of_nonneg_left hC_m.le (Real.log_pos one_lt_two) hlog2
    dsimp only [M_mert]
    linarith [(abs_le.mp hm).2]
  -- Bound ∏_{p ∈ primesCongrOne q N} (1 - 1/p) ≤ exp(-L₂/(q-1) + 2*C_sw)
  have hcong_bd : ∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ)) ≤
      Real.exp (2 * C_sw) * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1)) := by
    have hexp_prod : ∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ)) ≤
        Real.exp (-(∑ p ∈ Nat.primesCongrOne q (N : ℝ), 1 / (p : ℝ))) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
        have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    have hsw := hSW q hq.pos (N : ℝ) hNee.le (by simpa [Real.rpow_one] using hq_le)
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one] at hsw
    have h1log : (1 + Real.log (q : ℝ)) / ((q : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hq1_pos]
      have hlogq : Real.log (q : ℝ) ≤ (q : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hsum_lo : Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1) - 2 * C_sw ≤
        ∑ p ∈ Nat.primesCongrOne q (N : ℝ), 1 / (p : ℝ) := by
      have hlo := (abs_le.mp hsw).1
      have herr : C_sw * (1 + Real.log (q : ℝ)) / ((q : ℝ) - 1) ≤ 2 * C_sw := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1log hC_sw.le |>.trans_eq (by ring)
      linarith
    calc ∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ))
        ≤ Real.exp (-(∑ p ∈ Nat.primesCongrOne q (N : ℝ), 1 / (p : ℝ))) := hexp_prod
      _ ≤ Real.exp (2 * C_sw + -Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = Real.exp (2 * C_sw) * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1)) :=
          Real.exp_add _ _
  -- Combine all factors and divide by N
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hprod_nn : 0 ≤ ∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ)) :=
    prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hdiv : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
      linarith
  have htotal : (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ) ≤
      Real.sqrt (N : ℝ) +
        (N : ℝ) * (C * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1))) := by
    calc (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ)
        ≤ Real.sqrt (N : ℝ) + (2 * (Real.log 4 + 4) * (N : ℝ) / Real.log (N : ℝ)) *
            ∏ p ∈ Nat.primesLE N, (1 - f p / (p : ℝ))⁻¹ := hcard_le_sum.trans hhr
      _ = Real.sqrt (N : ℝ) + (N : ℝ) * (2 * (Real.log 4 + 4) *
            ((∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log (N : ℝ)) *
            ∏ p ∈ Nat.primesCongrOne q (N : ℝ), (1 - 1 / (p : ℝ))) := by
          rw [hprod_split]; ring
      _ ≤ Real.sqrt (N : ℝ) + (N : ℝ) * (2 * (Real.log 4 + 4) * M_mert *
            (Real.exp (2 * C_sw) * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1)))) := by
          gcongr
      _ = Real.sqrt (N : ℝ) +
            (N : ℝ) * (C * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1))) := by
          dsimp only [C]; ring
  rw [div_le_iff₀ hN_pos]
  calc (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ)
      ≤ Real.sqrt (N : ℝ) +
          (N : ℝ) * (C * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1))) := htotal
    _ = (1 / Real.sqrt (N : ℝ) +
          C * Real.exp (-Real.log (Real.log (N : ℝ)) / ((q : ℝ) - 1))) * (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        field_simp [hsq]; ring_nf; rw [Real.sq_sqrt hN_pos.le]

end PaperLib.ArithmeticFunction
