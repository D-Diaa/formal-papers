module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeightsCore1

@[expose] public section

namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights

open scoped ArithmeticFunction.Moebius

/-!
# Admissible Tuples and Multidimensional Selberg Sieve Diagonalization

This module develops the foundational algebraic and arithmetic machinery of the
multidimensional Selberg sieve for admissible `k`-tuples:

1. **Admissible `k`-tuples and the `W`-trick**: characterization of admissibility via residue
   classes modulo primes, primorials, and Chinese Remainder Theorem construction of a residue
   class `v₀ (mod W)` ensuring coprimality with `W` and pairwise coprimality of the shifted
   values `n + h i`.
2. **Multidimensional Selberg sieve weights**: divisor tuples `(d₁, ..., dₖ)` with squarefree
   product `< R` coprime to `W`, and squared linear sieve weights.
3. **Möbius change of variables and diagonalization**: exact bijective Möbius transforms
   `lambdaToMobius` and `mobiusToLambda`, exact diagonalization of both the `S₁` and `S₂`
   multidimensional quadratic forms, and the exact linear relation between the `S₂` and `S₁`
   transformed variables.
4. **Error-term reduction**: exact decomposition of `S₁` and `S₂` into main terms and error
   sums over squarefree moduli `q < W * R ^ 2`, reducing the prime-sum error to prime
   distribution in arithmetic progressions at level of distribution `θ = 1/2`.
-/

/-! ### Section 1: Admissible Tuples and the W-Trick -/

private lemma card_Ioc_modEq_sub_div_le_one (N X M a : ℕ) (hM : 0 < M) :
    |(((Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD M])).card : ℝ) -
        (X : ℝ) / (M : ℝ)| ≤ 1 := by
  have hblock : ∀ K : ℕ,
      ((Finset.Ioc K (K + M)).filter (fun n => n ≡ a [MOD M])).card = 1 := by
    intro K
    let r := (a % M + M - (K + 1) % M) % M
    let n₀ := K + 1 + r
    have hr_lt : r < M := Nat.mod_lt _ hM
    have hK1_lt : (K + 1) % M < M := Nat.mod_lt _ hM
    have hn₀_mod : n₀ ≡ a [MOD M] := by
      change (K + 1 + (a % M + M - (K + 1) % M) % M) % M = a % M
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
      have hsum : (K + 1) % M + (a % M + M - (K + 1) % M) = a % M + M := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_mod]
    have hn₀_mem : n₀ ∈ (Finset.Ioc K (K + M)).filter (fun n => n ≡ a [MOD M]) := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hn₀_mod⟩
    rw [Finset.card_eq_one]
    refine ⟨n₀, Finset.ext fun n => ?_⟩
    rw [Finset.mem_singleton]
    refine ⟨fun hn => ?_, fun hn => hn ▸ hn₀_mem⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    have hmod_eq : n % M = n₀ % M := hn.2.trans hn₀_mod.symm
    have hd1 : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
    have hd2 : n₀ = M * (n₀ / M) + n₀ % M := (Nat.div_add_mod n₀ M).symm
    have hdiv_eq : n / M = n₀ / M := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : M * (n / M) + M ≤ M * (n₀ / M) := by
          have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hlt)
          linarith
        omega
      · have hle : M * (n₀ / M) + M ≤ M * (n / M) := by
          have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hgt)
          linarith
        omega
    rw [hd1, hd2, hdiv_eq, hmod_eq]
  have hmult : ∀ q : ℕ,
      ((Finset.Ioc N (N + q * M)).filter (fun n => n ≡ a [MOD M])).card = q := by
    intro q
    induction q with
    | zero =>
      simp
    | succ q ih =>
      have hsplit : Finset.Ioc N (N + (q + 1) * M) =
          Finset.Ioc N (N + q * M) ∪ Finset.Ioc (N + q * M) (N + q * M + M) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Ioc]
        have hmul : (q + 1) * M = q * M + M := Nat.succ_mul q M
        omega
      have hdisj : Disjoint (Finset.Ioc N (N + q * M))
          (Finset.Ioc (N + q * M) (N + q * M + M)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ioc] at hx1 hx2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih, hblock (N + q * M)]
  have hlo_nat : X / M ≤ ((Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD M])).card := by
    rw [← hmult (X / M)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Ioc_subset_Ioc_right
    have := Nat.div_mul_le_self X M
    omega
  have hhi_nat : ((Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD M])).card ≤ X / M + 1 := by
    rw [← hmult (X / M + 1)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Ioc_subset_Ioc_right
    have hdm : M * (X / M) + X % M = X := Nat.div_add_mod X M
    have hrem : X % M < M := Nat.mod_lt X hM
    have hmul : (X / M + 1) * M = M * (X / M) + M := by ring
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlo_real : ((X / M : ℕ) : ℝ) ≤
      (((Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD M])).card : ℝ) := by
    exact_mod_cast hlo_nat
  have hhi_real : (((Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD M])).card : ℝ) ≤
      ((X / M : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi_nat
  have hdiv_lo : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast Nat.div_mul_le_self X M
  have hdiv_hi : (X : ℝ) / (M : ℝ) ≤ ((X / M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hM_pos]
    have hdm : M * (X / M) + X % M = X := Nat.div_add_mod X M
    have hrem : X % M < M := Nat.mod_lt X hM
    have hnat : X ≤ (X / M + 1) * M := by
      have hmul : (X / M + 1) * M = M * (X / M) + M := by ring
      omega
    exact_mod_cast hnat
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_unique_modEq_system {k W v₀ : ℕ} {h q : Fin k → ℕ}
    (_hW : 0 < W) (hq_pos : ∀ i, 0 < q i) (hqW : ∀ i, Nat.Coprime (q i) W)
    (hq_pair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    ∃ a : ℕ, ∀ n : ℕ,
      (n ≡ v₀ [MOD W] ∧ ∀ i : Fin k, q i ∣ n + h i) ↔
        n ≡ a [MOD W * ∏ i : Fin k, q i] := by
  let r : Fin k → ℕ := fun i => q i - h i % q i
  have hri : ∀ i, q i ∣ r i + h i := fun i => by
    refine ⟨1 + h i / q i, ?_⟩
    dsimp [r]
    have h1 := Nat.div_add_mod (h i) (q i)
    have h2 : h i % q i ≤ q i := le_of_lt (Nat.mod_lt _ (hq_pos i))
    rw [Nat.mul_add, mul_one]
    omega
  have hdvd_iff : ∀ (n : ℕ) (i : Fin k), q i ∣ n + h i ↔ n ≡ r i [MOD q i] := fun n i => by
    have h0 : r i + h i ≡ 0 [MOD q i] := Nat.modEq_zero_iff_dvd.mpr (hri i)
    constructor
    · intro hdiv
      have h1 : n + h i ≡ r i + h i [MOD q i] :=
        (Nat.modEq_zero_iff_dvd.mpr hdiv).trans h0.symm
      exact Nat.ModEq.add_right_cancel' (h i) h1
    · intro hmod
      exact Nat.modEq_zero_iff_dvd.mp ((hmod.add_right (h i)).trans h0)
  let crtQ := Nat.chineseRemainderOfFinset r q Finset.univ
    (fun i _ => (hq_pos i).ne')
    (fun i _ j _ hij => hq_pair hij)
  have hcop : Nat.Coprime W (∏ i : Fin k, q i) :=
    Nat.Coprime.prod_right fun i _ => (hqW i).symm
  let crt := Nat.chineseRemainder hcop v₀ crtQ.1
  have hprod_modEq : ∀ (s : Finset (Fin k)) (a b : ℕ),
      (∀ i ∈ s, a ≡ b [MOD q i]) → a ≡ b [MOD ∏ i ∈ s, q i] := by
    intro s a b
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      simp [Nat.modEq_one]
    | cons j s hj ih =>
      intro h
      rw [Finset.prod_cons]
      have hcop_j : Nat.Coprime (q j) (∏ i ∈ s, q i) :=
        Nat.Coprime.prod_right fun i hi => hq_pair (fun heq => hj (heq ▸ hi))
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_j).mp
        ⟨h j (Finset.mem_cons_self j s), ih fun i hi => h i (Finset.mem_cons_of_mem hi)⟩
  refine ⟨crt.1, fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · rintro ⟨hnW, hnq⟩
    refine ⟨hnW.trans crt.2.1.symm, hprod_modEq Finset.univ n crt.1 fun i _ => ?_⟩
    have h1 : n ≡ r i [MOD q i] := (hdvd_iff n i).mp (hnq i)
    have h2 : crt.1 ≡ crtQ.1 [MOD q i] :=
      crt.2.2.of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    have h3 : crtQ.1 ≡ r i [MOD q i] := crtQ.2 i (Finset.mem_univ i)
    exact h1.trans (h3.symm.trans h2.symm)
  · rintro ⟨hnW, hnq⟩
    refine ⟨hnW.trans crt.2.1, fun i => (hdvd_iff n i).mpr ?_⟩
    have h1 : n ≡ crt.1 [MOD q i] :=
      hnq.of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    have h2 : crt.1 ≡ crtQ.1 [MOD q i] :=
      crt.2.2.of_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    have h3 : crtQ.1 ≡ r i [MOD q i] := crtQ.2 i (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)

/-- **Exact error bound for `S₁`**: under the `W`-trick hypotheses, `sieveSumS1` equals
`(X / W) * quadFormS1Coprime` up to an error bounded by `(∑ d ∈ S, |lam d|)^2`. -/
theorem abs_sieveSumS1_sub_main_le {k W v₀ N X R : ℕ} {h : Fin k → ℕ}
    (hW : 0 < W) (hv : ∀ i : Fin k, Nat.Coprime (v₀ + h i) W)
    (hdiff : ∀ i j : Fin k, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Nat.dist (h i) (h j) → p ∣ W)
    (lam : (Fin k → ℕ) → ℝ) :
    |sieveSumS1 h W v₀ N X (validDivisorTuples k W R) lam -
        ((X : ℝ) / (W : ℝ)) * quadFormS1Coprime (validDivisorTuples k W R) lam| ≤
      (∑ d ∈ validDivisorTuples k W R, |lam d|) ^ 2 := by
  set S := validDivisorTuples k W R
  set I := (Finset.Ioc N (N + X)).filter (fun n => n ≡ v₀ [MOD W])
  have hs1 : sieveSumS1 h W v₀ N X S lam =
      ∑ d ∈ S, ∑ e ∈ S,
        lam d * lam e *
          ((I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) := by
    unfold sieveSumS1 sieveWeight
    calc
      ∑ n ∈ I, (∑ d ∈ S with ∀ i : Fin k, d i ∣ n + h i, lam d) ^ 2
        = ∑ n ∈ I, ∑ d ∈ S, ∑ e ∈ S,
            if ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i then lam d * lam e else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_mul_sum]
          simp only [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : ∀ i : Fin k, d i ∣ n + h i
          · rw [ite_eq_left hd]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [Nat.lcm_dvd_iff, hd, true_and]
          · rw [ite_eq_right hd]
            symm
            refine Finset.sum_eq_zero fun e _ => ?_
            rw [ite_eq_right]
            intro hdiv
            exact hd fun i => (Nat.lcm_dvd_iff.mp (hdiv i)).1
      _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ I,
            if ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i then lam d * lam e else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ d ∈ S, ∑ e ∈ S,
            lam d * lam e *
              ((I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain : ((X : ℝ) / (W : ℝ)) * quadFormS1Coprime S lam =
      ∑ d ∈ S, ∑ e ∈ S,
        if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
          lam d * lam e *
            ((X : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d i) (e i) : ℕ) : ℝ))
        else 0 := by
    unfold quadFormS1Coprime
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · push_cast
      ring
    · ring
  rw [hs1, hmain, ← Finset.sum_sub_distrib]
  have hsub : ∀ d ∈ S,
      (∑ e ∈ S, lam d * lam e *
          ((I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ)) -
      (∑ e ∈ S, if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
          lam d * lam e *
            ((X : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d i) (e i) : ℕ) : ℝ))
        else 0) =
      ∑ e ∈ S,
        if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
          lam d * lam e *
            (((I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
              (X : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d i) (e i) : ℕ) : ℝ))
        else 0 := by
    intro d _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with hC
    · ring
    · suffices hcard : (I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card = 0 by
        simp [hcard]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn hdiv
      have hnW : n ≡ v₀ [MOD W] := (Finset.mem_filter.mp hn).2
      have hpair := (wTrick_coprime_and_pairwise_coprime h W v₀ n hv hnW hdiff).2
      apply hC
      intro i j hij
      have hdi : d i ∣ n + h i := (Nat.lcm_dvd_iff.mp (hdiv i)).1
      have hej : e j ∣ n + h j := (Nat.lcm_dvd_iff.mp (hdiv j)).2
      exact ((hpair hij).coprime_dvd_left hdi).coprime_dvd_right hej
  rw [Finset.sum_congr rfl hsub]
  calc
    |∑ d ∈ S, ∑ e ∈ S,
        if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
          lam d * lam e *
            (((I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
              (X : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d i) (e i) : ℕ) : ℝ))
        else 0|
      ≤ ∑ d ∈ S, |∑ e ∈ S,
          if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
            lam d * lam e *
              (((I.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
                (X : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d i) (e i) : ℕ) : ℝ))
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, |lam d| * |lam e| := by
        refine Finset.sum_le_sum fun d hd => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
        split_ifs with hC
        · rw [abs_mul, abs_mul]
          have hd' := (mem_validDivisorTuples_iff k W R d).mp hd
          have he' := (mem_validDivisorTuples_iff k W R e).mp he
          have hd_pos : ∀ i : Fin k, 0 < d i := by
            intro i
            refine Nat.pos_of_ne_zero fun h0 => hd'.2.1.ne_zero ?_
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0
          have he_pos : ∀ i : Fin k, 0 < e i := by
            intro i
            refine Nat.pos_of_ne_zero fun h0 => he'.2.1.ne_zero ?_
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0
          let q : Fin k → ℕ := fun i => Nat.lcm (d i) (e i)
          have hq_pos : ∀ i : Fin k, 0 < q i := fun i => Nat.lcm_pos (hd_pos i) (he_pos i)
          have hqW : ∀ i : Fin k, Nat.Coprime (q i) W := by
            intro i
            have hdW : Nat.Coprime (d i) W :=
              hd'.2.2.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
            have heW : Nat.Coprime (e i) W :=
              he'.2.2.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
            exact (hdW.mul_left heW).coprime_dvd_left
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          have hq_pair : Pairwise (fun i j : Fin k => Nat.Coprime (q i) (q j)) := by
            intro i j hij
            have hdd : Nat.Coprime (d i) (d j) := ((squarefree_prod_iff d).mp hd'.2.1).2 hij
            have hee : Nat.Coprime (e i) (e j) := ((squarefree_prod_iff e).mp he'.2.1).2 hij
            have hde : Nat.Coprime (d i) (e j) := hC i j hij
            have hed : Nat.Coprime (e i) (d j) := (hC j i hij.symm).symm
            have hmul : Nat.Coprime (d i * e i) (d j * e j) :=
              (hdd.mul_right hde).mul_left (hed.mul_right hee)
            exact (hmul.coprime_dvd_left
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).coprime_dvd_right
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          obtain ⟨a, ha⟩ := exists_unique_modEq_system (h := h) (v₀ := v₀) hW hq_pos hqW hq_pair
          have hfilter : I.filter (fun n => ∀ i : Fin k, q i ∣ n + h i) =
              (Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD W * ∏ i : Fin k, q i]) := by
            ext n
            simp only [I, Finset.mem_filter, and_assoc]
            exact and_congr_right fun _ => ha n
          rw [hfilter]
          have hM : 0 < W * ∏ i : Fin k, q i :=
            Nat.mul_pos hW (Finset.prod_pos fun i _ => hq_pos i)
          have hle := card_Ioc_modEq_sub_div_le_one N X (W * ∏ i : Fin k, q i) a hM
          calc
            |lam d| * |lam e| *
                |(((Finset.Ioc N (N + X)).filter (fun n => n ≡ a [MOD W * ∏ i : Fin k,
                    q i])).card : ℝ) -
                  (X : ℝ) / ((W * ∏ i : Fin k, q i : ℕ) : ℝ)|
              ≤ |lam d| * |lam e| * 1 :=
                mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = |lam d| * |lam e| := mul_one _
        · rw [abs_zero]
          exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ = (∑ d ∈ S, |lam d|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- The count of primes `p ∈ (N, N + X]` with `p ≡ a [MOD q]`. -/
def primeProgCount (N X q a : ℕ) : ℕ :=
  ((Finset.Ioc N (N + X)).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card

/-- The maximal prime-progression discrepancy modulo `q` over reduced residue classes `a`,
relative to a reference prime count `M_P`. -/
noncomputable def primeProgMaxError (N X : ℕ) (M_P : ℝ) (q : ℕ) : ℝ :=
  if hq : 0 < q then
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
      ⟨1 % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 hq), by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with h1 | hq2
        · rw [← h1]; simp
        · rw [Nat.mod_eq_of_lt hq2]; exact Nat.coprime_one_left q⟩⟩
      (fun a => |(primeProgCount N X q a : ℝ) - M_P / (q.totient : ℝ)|)
  else 0

private lemma abs_primeProgCount_sub_le_maxError {N X q a : ℕ} (M_P : ℝ)
    (hq : 0 < q) (ha : Nat.Coprime a q) :
    |(primeProgCount N X q a : ℝ) - M_P / (q.totient : ℝ)| ≤
      primeProgMaxError N X M_P q := by
  have hcount : primeProgCount N X q a = primeProgCount N X q (a % q) := by
    unfold primeProgCount
    congr 1
    apply Finset.filter_congr
    intro p _
    simp only [Nat.ModEq, Nat.mod_mod]
  rw [hcount, primeProgMaxError, dite_eq_left hq]
  refine Finset.le_sup' (f := fun b => |(primeProgCount N X q b : ℝ) - M_P / (q.totient : ℝ)|) ?_
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt a hq), (Nat.gcd_rec q a).symm.trans ha.symm⟩

/-- The `m`-th prime-weighted sieve sum `S₂^(m)` over `n ∈ (N, N + X]` with `n ≡ v₀ [MOD W]`
and `n + h m` prime. -/
def sieveSumS2 {k : ℕ} (h : Fin k → ℕ) (m : Fin k) (W v₀ N X : ℕ) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc N (N + X)).filter (fun n => n ≡ v₀ [MOD W] ∧ (n + h m).Prime),
    sieveWeight h S lam n

/-- The cross-coprime `m`-th prime-weighted quadratic form. -/
noncomputable def quadFormS2Coprime {k : ℕ} (m : Fin k) (S : Finset (Fin k → ℕ))
    (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ S with d m = 1, ∑ e ∈ S with e m = 1,
    if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
      lam d * lam e / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))
    else 0

private lemma sieveSumS2_expand {k W v₀ N X R : ℕ} {h : Fin k → ℕ} (m : Fin k)
    (hv : ∀ i : Fin k, Nat.Coprime (v₀ + h i) W)
    (hdiff : ∀ i j : Fin k, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Nat.dist (h i) (h j) → p ∣ W)
    (hNR : R ≤ N + 1) (lam : (Fin k → ℕ) → ℝ) :
    sieveSumS2 h m W v₀ N X (validDivisorTuples k W R) lam =
      ∑ d ∈ validDivisorTuples k W R with d m = 1,
        ∑ e ∈ validDivisorTuples k W R with e m = 1,
          if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
            lam d * lam e *
              (((Finset.Ioc N (N + X)).filter fun n =>
                n ≡ v₀ [MOD W] ∧ (n + h m).Prime ∧
                  ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i).card : ℝ)
          else 0 := by
  classical
  set S := validDivisorTuples k W R
  set S' := S.filter (fun d => d m = 1)
  set I := (Finset.Ioc N (N + X)).filter (fun n => n ≡ v₀ [MOD W] ∧ (n + h m).Prime)
  have hS_filter : ∀ n ∈ I,
      (S.filter fun d => ∀ i : Fin k, d i ∣ n + h i) =
        (S'.filter fun d => ∀ i : Fin k, d i ∣ n + h i) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, _, hprime⟩
    have hn_gt : N < n := (Finset.mem_Ioc.mp hnIoc).1
    ext d
    simp only [S', Finset.mem_filter]
    constructor
    · rintro ⟨hdS, hdvd⟩
      refine ⟨⟨hdS, ?_⟩, hdvd⟩
      rcases (mem_validDivisorTuples_iff k W R d).mp hdS with ⟨hprod_lt, hsq, _⟩
      have hdm_le : d m ≤ ∏ i : Fin k, d i :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero)
          (Finset.dvd_prod_of_mem d (Finset.mem_univ m))
      have hdm_lt : d m < n + h m := by omega
      rcases hprime.eq_one_or_self_of_dvd (d m) (hdvd m) with h1 | hself
      · exact h1
      · omega
    · rintro ⟨⟨hdS, _⟩, hdvd⟩
      exact ⟨hdS, hdvd⟩
  calc
    sieveSumS2 h m W v₀ N X S lam
      = ∑ n ∈ I, (∑ d ∈ S' with ∀ i : Fin k, d i ∣ n + h i, lam d) ^ 2 := by
        unfold sieveSumS2 sieveWeight
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hS_filter n hn]
    _ = ∑ n ∈ I, ∑ d ∈ S', ∑ e ∈ S',
          if ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i then lam d * lam e else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases hd : ∀ i : Fin k, d i ∣ n + h i
        · by_cases he : ∀ i : Fin k, e i ∣ n + h i
          · have hlcm : ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i :=
              fun i => Nat.lcm_dvd (hd i) (he i)
            simp [hd, he, hlcm]
          · have hlcm : ¬ ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i :=
              fun h' => he fun i => (Nat.dvd_lcm_right (d i) (e i)).trans (h' i)
            simp [hd, he, hlcm]
        · have hlcm : ¬ ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i :=
            fun h' => hd fun i => (Nat.dvd_lcm_left (d i) (e i)).trans (h' i)
          simp [hd, hlcm]
    _ = ∑ d ∈ S', ∑ e ∈ S',
          if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
            lam d * lam e *
              (((Finset.Ioc N (N + X)).filter fun n =>
                n ≡ v₀ [MOD W] ∧ (n + h m).Prime ∧
                  ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i).card : ℝ)
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        split_ifs with hcop
        · congr 3
          ext n
          simp [I, and_assoc]
        · have hempty : (I.filter fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro n hn
            rcases Finset.mem_filter.mp hn with ⟨hnI, hlcm⟩
            rcases Finset.mem_filter.mp hnI with ⟨_, hnMod, _⟩
            have hpair := (wTrick_coprime_and_pairwise_coprime h W v₀ n hv hnMod hdiff).2
            apply hcop
            intro i j hij
            have hdi : d i ∣ n + h i := (Nat.dvd_lcm_left (d i) (e i)).trans (hlcm i)
            have hej : e j ∣ n + h j := (Nat.dvd_lcm_right (d j) (e j)).trans (hlcm j)
            exact ((hpair hij).coprime_dvd_left hdi).coprime_dvd_right hej
          simp [hempty]

/-- **Exact reduction of the `S₂^(m)` error term to level of distribution `θ = 1/2`**:
under the `W`-trick hypotheses and `R ≤ N + 1`, the discrepancy between `sieveSumS2` and its
main term `(M_P / φ(W)) * quadFormS2Coprime` is bounded by a weighted sum of
`primeProgMaxError (N + h m) X M_P q` over squarefree moduli `q < W * R ^ 2`. In particular,
when `W * R ^ 2 ≤ Q` (e.g. `Q = X^(1/2)`), every modulus lies in the Bombieri–Vinogradov
range `q < Q`. -/
theorem abs_sieveSumS2_sub_main_le {k W v₀ N X R : ℕ} {h : Fin k → ℕ} (m : Fin k)
    (hW : Squarefree W) (hv : ∀ i : Fin k, Nat.Coprime (v₀ + h i) W)
    (hdiff : ∀ i j : Fin k, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ Nat.dist (h i) (h j) → p ∣ W)
    (hNR : R ≤ N + 1) (M_P : ℝ) (lam : (Fin k → ℕ) → ℝ) :
    |sieveSumS2 h m W v₀ N X (validDivisorTuples k W R) lam -
        (M_P / (W.totient : ℝ)) * quadFormS2Coprime m (validDivisorTuples k W R) lam| ≤
      ∑ q ∈ (Finset.range (W * R ^ 2)).filter Squarefree,
        (∑ d ∈ validDivisorTuples k W R with d m = 1,
          ∑ e ∈ validDivisorTuples k W R with e m = 1,
            if (∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)) ∧
                W * ∏ i : Fin k, Nat.lcm (d i) (e i) = q then
              |lam d * lam e|
            else 0) *
        primeProgMaxError (N + h m) X M_P q := by
  have hW_pos : 0 < W := Nat.pos_of_ne_zero hW.ne_zero
  rw [sieveSumS2_expand m hv hdiff hNR lam, quadFormS2Coprime]
  set S := validDivisorTuples k W R
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ S with d m = 1, ∑ e ∈ S with e m = 1,
        ((if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
            lam d * lam e *
              (((Finset.Ioc N (N + X)).filter fun n =>
                n ≡ v₀ [MOD W] ∧ (n + h m).Prime ∧
                  ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ n + h i).card : ℝ)
          else 0) -
          M_P / (W.totient : ℝ) *
            (if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
              lam d * lam e / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))
            else 0))|
      ≤ ∑ d ∈ S with d m = 1, ∑ e ∈ S with e m = 1,
          if ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j) then
            |lam d * lam e| *
              primeProgMaxError (N + h m) X M_P (W * ∏ i : Fin k, Nat.lcm (d i) (e i))
          else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
        by_cases hcop : ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)
        · simp only [ite_eq_left hcop]
          have hd_mem := (mem_validDivisorTuples_iff k W R d).mp (Finset.mem_filter.mp hd).1
          have he_mem := (mem_validDivisorTuples_iff k W R e).mp (Finset.mem_filter.mp he).1
          have hdm : d m = 1 := (Finset.mem_filter.mp hd).2
          have hem : e m = 1 := (Finset.mem_filter.mp he).2
          have ⟨hd_sq, hd_pair⟩ := (squarefree_prod_iff d).mp hd_mem.2.1
          have ⟨he_sq, he_pair⟩ := (squarefree_prod_iff e).mp he_mem.2.1
          set q : Fin k → ℕ := fun i => Nat.lcm (d i) (e i)
          set Q : ℕ := W * ∏ i : Fin k, q i
          have hq_pos : ∀ i, 0 < q i := fun i =>
            Nat.lcm_pos (Nat.pos_of_ne_zero (hd_sq i).ne_zero)
              (Nat.pos_of_ne_zero (he_sq i).ne_zero)
          have hqW : ∀ i, Nat.Coprime (q i) W := fun i => by
            have hdW : Nat.Coprime (d i) W :=
              hd_mem.2.2.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
            have heW : Nat.Coprime (e i) W :=
              he_mem.2.2.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
            exact (hdW.mul_left heW).coprime_dvd_left
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          have hq_pair : Pairwise (fun i j => Nat.Coprime (q i) (q j)) := by
            intro i j hij
            have h1 : Nat.Coprime (d i * e i) (d j * e j) :=
              ((hd_pair hij).mul_right (hcop i j hij)).mul_left
                ((hcop j i hij.symm).symm.mul_right (he_pair hij))
            exact (h1.coprime_dvd_left
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).coprime_dvd_right
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          obtain ⟨a, ha⟩ := exists_unique_modEq_system (h := h) hW_pos hq_pos hqW hq_pair
          have hQ_pos : 0 < Q := Nat.mul_pos hW_pos (Finset.prod_pos fun i _ => hq_pos i)
          have hcard :
              ((Finset.Ioc N (N + X)).filter fun n =>
                  n ≡ v₀ [MOD W] ∧ (n + h m).Prime ∧ ∀ i : Fin k, q i ∣ n + h i).card =
                primeProgCount (N + h m) X Q (a + h m) := by
            unfold primeProgCount
            refine Finset.card_bij (fun n _ => n + h m) ?_ ?_ ?_
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
              refine ⟨⟨by omega, by omega⟩, hn.2.2.1, ?_⟩
              exact ((ha n).mp ⟨hn.2.1, hn.2.2.2⟩).add_right (h m)
            · intro n₁ _ n₂ _ heq
              omega
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
              refine ⟨p - h m, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_Ioc]
              have hsub : p - h m + h m = p := by omega
              have hmod : p - h m ≡ a [MOD Q] := by
                have h1 : p - h m + h m ≡ a + h m [MOD Q] := by rw [hsub]; exact hp.2.2
                exact Nat.ModEq.add_right_cancel' (h m) h1
              have hsys := (ha (p - h m)).mpr hmod
              exact ⟨⟨by omega, by omega⟩, hsys.1, by rw [hsub]; exact hp.2.1, hsys.2⟩
          have ha_sys := (ha a).mpr rfl
          have hcopW : Nat.Coprime (a + h m) W := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
              ha_sys.1.add_right (h m), ← Nat.gcd_rec, Nat.gcd_comm]
            exact (hv m).gcd_eq_one
          have hcopq : ∀ i, Nat.Coprime (a + h m) (q i) := by
            intro i
            by_cases him : i = m
            · subst him
              simp [q, hdm, hem]
            · rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
              have hp1 : p ∣ a + h m := hpdvd.trans (Nat.gcd_dvd_left _ _)
              have hp2 : p ∣ q i := hpdvd.trans (Nat.gcd_dvd_right _ _)
              have hp3 : p ∣ a + h i := hp2.trans (ha_sys.2 i)
              have hp_dist : p ∣ Nat.dist (h i) (h m) := by
                rcases le_total (h i) (h m) with hle | hle
                · rw [Nat.dist_eq_sub_of_le hle]
                  have heq : h m - h i = (a + h m) - (a + h i) := by omega
                  rw [heq]
                  exact Nat.dvd_sub hp1 hp3
                · rw [Nat.dist_eq_sub_of_le_right hle]
                  have heq : h i - h m = (a + h i) - (a + h m) := by omega
                  rw [heq]
                  exact Nat.dvd_sub hp3 hp1
              have hpW : p ∣ W := hdiff i m him p hp hp_dist
              exact hp.not_dvd_one ((hqW i).gcd_eq_one ▸ Nat.dvd_gcd hp2 hpW)
          have hcopQ : Nat.Coprime (a + h m) Q :=
            hcopW.mul_right (Nat.Coprime.prod_right fun i _ => hcopq i)
          have htot_prod : ∀ s : Finset (Fin k),
              (∏ i ∈ s, q i).totient = ∏ i ∈ s, (q i).totient := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s his ih =>
              rw [Finset.prod_insert his, Finset.prod_insert his, Nat.totient_mul, ih]
              exact Nat.Coprime.prod_right fun j hj => hq_pair (fun hji => his (hji ▸ hj))
          have htotQ : (Q.totient : ℝ) = (W.totient : ℝ) * ∏ i : Fin k, ((q i).totient : ℝ) := by
            have hW_cop : Nat.Coprime W (∏ i : Fin k, q i) :=
              Nat.Coprime.prod_right fun i _ => (hqW i).symm
            have h1 : Q.totient = W.totient * ∏ i : Fin k, (q i).totient := by
              rw [Nat.totient_mul hW_cop, htot_prod Finset.univ]
            rw [h1, Nat.cast_mul, Nat.cast_prod]
          have hrewrite :
              lam d * lam e *
                  (((Finset.Ioc N (N + X)).filter fun n =>
                    n ≡ v₀ [MOD W] ∧ (n + h m).Prime ∧
                      ∀ i : Fin k, q i ∣ n + h i).card : ℝ) -
                M_P / (W.totient : ℝ) *
                  (lam d * lam e / (∏ i : Fin k, ((q i).totient : ℝ))) =
                (lam d * lam e) *
                  ((primeProgCount (N + h m) X Q (a + h m) : ℝ) - M_P / (Q.totient : ℝ)) := by
            rw [hcard, htotQ]
            ring
          rw [hrewrite, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_primeProgCount_sub_le_maxError M_P hQ_pos hcopQ) (abs_nonneg _)
        · simp only [ite_eq_right hcop, mul_zero, sub_self, abs_zero, le_refl]
    _ = ∑ q ∈ (Finset.range (W * R ^ 2)).filter Squarefree,
          (∑ d ∈ S with d m = 1,
            ∑ e ∈ S with e m = 1,
              if (∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)) ∧
                  W * ∏ i : Fin k, Nat.lcm (d i) (e i) = q then
                |lam d * lam e|
              else 0) *
          primeProgMaxError (N + h m) X M_P q := by
        symm
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        by_cases hcop : ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)
        · simp only [eq_true hcop, true_and, ↓reduceIte]
          have hd_mem := (mem_validDivisorTuples_iff k W R d).mp (Finset.mem_filter.mp hd).1
          have he_mem := (mem_validDivisorTuples_iff k W R e).mp (Finset.mem_filter.mp he).1
          have ⟨hd_sq, hd_pair⟩ := (squarefree_prod_iff d).mp hd_mem.2.1
          have ⟨he_sq, he_pair⟩ := (squarefree_prod_iff e).mp he_mem.2.1
          set Q : ℕ := W * ∏ i : Fin k, Nat.lcm (d i) (e i)
          have hQ_lt : Q < W * R ^ 2 := by
            have hprod_le :
                ∏ i : Fin k, Nat.lcm (d i) (e i) ≤ (∏ i : Fin k, d i) * (∏ i : Fin k, e i) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_le_prod fun i _ =>
                Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (hd_sq i).ne_zero)
                  (Nat.pos_of_ne_zero (he_sq i).ne_zero))
                  (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
            have hmul_lt : (∏ i : Fin k, d i) * (∏ i : Fin k, e i) < R ^ 2 := by
              rw [sq]
              exact Nat.mul_lt_mul'' hd_mem.1 he_mem.1
            exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hprod_le hmul_lt) hW_pos
          have hQ_sq : Squarefree Q := by
            have hlcm_sq : ∀ i, Squarefree (Nat.lcm (d i) (e i)) := fun i => by
              rw [Nat.squarefree_iff_prime_squarefree]
              intro p hp hp2
              have hne : Nat.lcm (d i) (e i) ≠ 0 :=
                Nat.lcm_ne_zero (hd_sq i).ne_zero (he_sq i).ne_zero
              have h2le : 2 ≤ (Nat.lcm (d i) (e i)).factorization p := by
                rw [← hp.pow_dvd_iff_le_factorization hne, sq]
                exact hp2
              rw [Nat.factorization_lcm (hd_sq i).ne_zero (he_sq i).ne_zero,
                Finsupp.sup_apply, le_sup_iff] at h2le
              rcases h2le with hle | hle
              · rw [← hp.pow_dvd_iff_le_factorization (hd_sq i).ne_zero, sq] at hle
                exact (Nat.squarefree_iff_prime_squarefree.mp (hd_sq i) p hp) hle
              · rw [← hp.pow_dvd_iff_le_factorization (he_sq i).ne_zero, sq] at hle
                exact (Nat.squarefree_iff_prime_squarefree.mp (he_sq i) p hp) hle
            have hq_pair :
                Pairwise (fun i j => Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j))) := by
              intro i j hij
              have h1 : Nat.Coprime (d i * e i) (d j * e j) :=
                ((hd_pair hij).mul_right (hcop i j hij)).mul_left
                  ((hcop j i hij.symm).symm.mul_right (he_pair hij))
              exact (h1.coprime_dvd_left
                (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).coprime_dvd_right
                (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
            have hprod_sq : Squarefree (∏ i : Fin k, Nat.lcm (d i) (e i)) :=
              (squarefree_prod_iff _).mpr ⟨hlcm_sq, hq_pair⟩
            have hW_cop : Nat.Coprime W (∏ i : Fin k, Nat.lcm (d i) (e i)) := by
              refine Nat.Coprime.prod_right fun i _ => ?_
              have hdW : Nat.Coprime (d i) W :=
                hd_mem.2.2.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
              have heW : Nat.Coprime (e i) W :=
                he_mem.2.2.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
              exact ((hdW.mul_left heW).coprime_dvd_left
                (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).symm
            exact (Nat.squarefree_mul hW_cop).mpr ⟨hW, hprod_sq⟩
          have hQ_mem : Q ∈ (Finset.range (W * R ^ 2)).filter Squarefree :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hQ_lt, hQ_sq⟩
          rw [Finset.sum_ite_eq ((Finset.range (W * R ^ 2)).filter Squarefree) Q]
          simp [hQ_mem]
        · simp only [eq_false hcop, false_and, ↓reduceIte, Finset.sum_const_zero]

end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights
