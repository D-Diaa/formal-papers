module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bipartite Blow-Up Lift for Odd Cycles

This module proves unconditionally under standard Lean axioms the bipartite `K_{t + 1, t + 1}`
supersaturation lift used in the odd-cycle polynomial removal threshold proof: given a graph `G`
on `Fin n` containing at least `δ₀ n^s` labelled copies of `C_s` (`s ≥ 3`), averaging over
`(s - 2)`-vertex prefixes and applying a power-mean binomial supersaturation bound twice produces
polynomially many labelled copies of `C_{s + 2t}` for every `t ≥ 0`.

## Main declarations

* `PaperLib.SimpleGraph.labelledCopyCount_cycleGraph_lift`:
  lifts a dense count `δ₀ n^s` of labelled copies of `C_s` (`s ≥ 3`) to at least
  `((δ₀ / 2)^((t + 1)^2 + 1) / (2^(t + 2) (t + 1)!)^(t + 2)) n^(s + 2t)` labelled copies of
  `C_{s + 2t}`.

## References

* L. Gishboliner, Z. Jin, B. Sudakov, *The minimum degree removal lemma thresholds*,
  J. Combin. Theory Ser. B **166** (2024), 203–221, Section 2.
* T. Kővári, V. T. Sós, P. Turán, *On a problem of K. Zarankiewicz*,
  Colloq. Math. **3** (1954), 50–57.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section BipartiteLift

private lemma cycleGraph_adj_iff_consec_lift {s : ℕ} (hs : 3 ≤ s) {a b : Fin s} :
    (cycleGraph s).Adj a b ↔
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨
        (a.1 = 0 ∧ b.1 = s - 1) ∨ (b.1 = 0 ∧ a.1 = s - 1) := by
  have : NeZero s := ⟨by omega⟩
  rw [cycleGraph_adj']
  have hsub : ∀ u v : Fin s, (u - v).1 = 1 ↔ u.1 = v.1 + 1 ∨ (v.1 = s - 1 ∧ u.1 = 0) := by
    intro u v
    by_cases hle : v ≤ u
    · rw [Fin.sub_val_of_le hle]
      have hv_le : v.1 ≤ u.1 := hle
      constructor <;> intro h <;> omega
    · have hlt : u < v := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hlt]
      have hu_lt : u.1 < v.1 := hlt
      constructor <;> intro h <;> omega
  rw [hsub a b, hsub b a]
  tauto

private lemma pow_le_two_mul_add_choose (m q : ℕ) :
    (m : ℝ) ^ q ≤ (2 * (q : ℝ)) ^ q + (2 ^ q * (q.factorial : ℝ)) * (m.choose q : ℝ) := by
  by_cases hm : m < 2 * q
  · have h1 : (m : ℝ) ^ q ≤ (2 * (q : ℝ)) ^ q :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm.le) q
    linarith [show (0 : ℝ) ≤ (2 ^ q * (q.factorial : ℝ)) * (m.choose q : ℝ) by positivity]
  · have hge : 2 * q ≤ m := le_of_not_gt hm
    have hnat : m ^ q ≤ 2 ^ q * (q.factorial * m.choose q) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      calc
        m ^ q = ∏ _j ∈ Finset.range q, m := by simp
        _ ≤ ∏ j ∈ Finset.range q, (2 * (m - j)) := by
            refine Finset.prod_le_prod fun j hj ↦ ?_
            have hj_lt : j < q := Finset.mem_range.mp hj
            omega
        _ = 2 ^ q * ∏ j ∈ Finset.range q, (m - j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hR : (m : ℝ) ^ q ≤ (2 ^ q * (q.factorial : ℝ)) * (m.choose q : ℝ) := by
      have hcast : ((m ^ q : ℕ) : ℝ) ≤ ((2 ^ q * (q.factorial * m.choose q) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    linarith [show (0 : ℝ) ≤ (2 * (q : ℝ)) ^ q by positivity]

private lemma sum_choose_ge_of_sum_ge {ι : Type*} (I : Finset ι) (d : ι → ℕ) {q : ℕ}
    (hq : 1 ≤ q) (hI : 0 < #I)
    (hsum : 4 * (q : ℝ) * (#I : ℝ) ≤ ∑ i ∈ I, (d i : ℝ)) :
    (∑ i ∈ I, (d i : ℝ)) ^ q / ((2 ^ (q + 1) * (q.factorial : ℝ)) * (#I : ℝ) ^ (q - 1)) ≤
      ∑ i ∈ I, ((d i).choose q : ℝ) := by
  have hI_pos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr hI
  let S : ℝ := ∑ i ∈ I, (d i : ℝ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hpm : S ^ q / (#I : ℝ) ^ (q - 1) ≤ ∑ i ∈ I, (d i : ℝ) ^ q := by
    have hmean := Real.pow_arith_mean_le_arith_mean_pow I (fun _ ↦ (1 : ℝ) / (#I : ℝ))
      (fun i ↦ (d i : ℝ)) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hI_pos.ne'])
      (fun _ _ ↦ Nat.cast_nonneg _) q
    simp_rw [← Finset.mul_sum] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean hI_pos.le
    have hlhs : (#I : ℝ) * ((1 / (#I : ℝ)) * S) ^ q = S ^ q / (#I : ℝ) ^ (q - 1) := by
      rw [mul_pow, one_div_pow]
      have hIq : (#I : ℝ) ^ q = (#I : ℝ) * (#I : ℝ) ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by omega, pow_add, pow_one]
      rw [hIq]
      field_simp [hI_pos.ne']
    have hrhs : (#I : ℝ) * (1 / (#I : ℝ) * ∑ i ∈ I, (d i : ℝ) ^ q) =
        ∑ i ∈ I, (d i : ℝ) ^ q := by
      field_simp [hI_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hpt : ∑ i ∈ I, (d i : ℝ) ^ q ≤
      (#I : ℝ) * (2 * (q : ℝ)) ^ q +
        (2 ^ q * (q.factorial : ℝ)) * ∑ i ∈ I, ((d i).choose q : ℝ) := by
    calc
      ∑ i ∈ I, (d i : ℝ) ^ q
        ≤ ∑ i ∈ I, ((2 * (q : ℝ)) ^ q + (2 ^ q * (q.factorial : ℝ)) * ((d i).choose q : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ pow_le_two_mul_add_choose (d i) q
      _ = (#I : ℝ) * (2 * (q : ℝ)) ^ q +
            (2 ^ q * (q.factorial : ℝ)) * ∑ i ∈ I, ((d i).choose q : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hsmall : (#I : ℝ) * (2 * (q : ℝ)) ^ q ≤ (1 / 2) * (S ^ q / (#I : ℝ) ^ (q - 1)) := by
    have hpow : (2 * (q : ℝ) * (#I : ℝ)) ^ q ≤ (1 / 2) * S ^ q := by
      have h1 : (4 * (q : ℝ) * (#I : ℝ)) ^ q ≤ S ^ q :=
        pow_le_pow_left₀ (by positivity) hsum q
      have hhalf : (1 / 2 : ℝ) ^ q ≤ 1 / 2 := by
        have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hq
        simpa using h
      calc
        (2 * (q : ℝ) * (#I : ℝ)) ^ q = (1 / 2 : ℝ) ^ q * (4 * (q : ℝ) * (#I : ℝ)) ^ q := by
          rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) * (4 * (q : ℝ) * (#I : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ ≤ (1 / 2 : ℝ) * S ^ q := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hpow (pow_nonneg hI_pos.le (q - 1))
    have hlhs : (2 * (q : ℝ) * (#I : ℝ)) ^ q / (#I : ℝ) ^ (q - 1) =
        (#I : ℝ) * (2 * (q : ℝ)) ^ q := by
      rw [mul_pow]
      have hIq : (#I : ℝ) ^ q = (#I : ℝ) * (#I : ℝ) ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by omega, pow_add, pow_one]
      rw [hIq]
      field_simp [hI_pos.ne']
    rw [hlhs, mul_div_assoc] at hdiv
    exact hdiv
  have hdiff : (1 / 2) * (S ^ q / (#I : ℝ) ^ (q - 1)) ≤
      (2 ^ q * (q.factorial : ℝ)) * ∑ i ∈ I, ((d i).choose q : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (2 ^ (q + 1) * (q.factorial : ℝ)) * (#I : ℝ) ^ (q - 1) := by
    have : 0 < q.factorial := Nat.factorial_pos q
    positivity
  rw [div_le_iff₀ hden_pos]
  have h2 : (1 / 2) * (S ^ q / (#I : ℝ) ^ (q - 1)) * (2 * (#I : ℝ) ^ (q - 1)) = S ^ q := by
    field_simp [hI_pos.ne']
  have hmul :=
    mul_le_mul_of_nonneg_right hdiff (show (0 : ℝ) ≤ 2 * (#I : ℝ) ^ (q - 1) by positivity)
  rw [h2] at hmul
  calc
    S ^ q ≤ (2 ^ q * (q.factorial : ℝ)) * (∑ i ∈ I, ((d i).choose q : ℝ)) *
        (2 * (#I : ℝ) ^ (q - 1)) := hmul
    _ = (∑ i ∈ I, ((d i).choose q : ℝ)) *
        ((2 ^ (q + 1) * (q.factorial : ℝ)) * (#I : ℝ) ^ (q - 1)) := by
        rw [pow_succ]; ring

private lemma card_bipartite_pairs_ge {n q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 < α)
    (E : Finset (Fin n × Fin n)) (hE : α * (n : ℝ) ^ 2 ≤ (#E : ℝ))
    (hn1 : 4 * (q : ℝ) ≤ α * (n : ℝ))
    (hn2 : 4 * (q : ℝ) * (2 ^ (q + 1) * (q.factorial : ℝ)) ≤ α ^ q * (n : ℝ)) :
    let P := Finset.powersetCard q (Finset.univ : Finset (Fin n))
    let K := (P ×ˢ P).filter fun ab ↦ ab.1 ×ˢ ab.2 ⊆ E
    (α ^ (q ^ 2) / (2 ^ (q + 1) * (q.factorial : ℝ)) ^ (q + 1)) * (n : ℝ) ^ (2 * q) ≤
      (#K : ℝ) := by
  classical
  intro P K
  let Cq : ℝ := 2 ^ (q + 1) * (q.factorial : ℝ)
  have hCq_pos : 0 < Cq := by
    have : 0 < q.factorial := Nat.factorial_pos q
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hq_pos : (0 : ℝ) < 4 * (q : ℝ) := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      positivity
    nlinarith
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp hn_pos
  let N_out : Fin n → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun b : Fin n ↦ (a, b) ∈ E
  have hsum1 : ∑ a : Fin n, #(N_out a) = #E := by
    have h1 : E = Finset.univ.biUnion fun a : Fin n ↦ (N_out a).image fun b ↦ (a, b) := by
      ext ⟨a, b⟩
      simp [N_out]
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (Finset.card_image_of_injective (f := fun b : Fin n ↦ (a, b)) (N_out a)
        fun b₁ b₂ h ↦ (Prod.mk.inj h).2).symm
    · intro a₁ _ a₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hsum1_lb : α * (n : ℝ) ^ 2 ≤ ∑ a : Fin n, (#(N_out a) : ℝ) := by
    rw [← Nat.cast_sum, hsum1]; exact hE
  have hcond1 : 4 * (q : ℝ) * (#(Finset.univ : Finset (Fin n)) : ℝ) ≤
      ∑ a : Fin n, (#(N_out a) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : 4 * (q : ℝ) * (n : ℝ) ≤ α * (n : ℝ) ^ 2 := by nlinarith
    exact h1.trans hsum1_lb
  have hstep1 : (α ^ q / Cq) * (n : ℝ) ^ (q + 1) ≤
      ∑ a : Fin n, ((#(N_out a)).choose q : ℝ) := by
    have hraw := sum_choose_ge_of_sum_ge (Finset.univ : Finset (Fin n)) (fun a ↦ #(N_out a))
      hq (by simpa using hn_nat_pos) hcond1
    rw [Finset.card_univ, Fintype.card_fin] at hraw
    have hlb : (α ^ q / Cq) * (n : ℝ) ^ (q + 1) ≤
        (∑ a : Fin n, (#(N_out a) : ℝ)) ^ q / (Cq * (n : ℝ) ^ (q - 1)) := by
      have hpow : (α * (n : ℝ) ^ 2) ^ q ≤ (∑ a : Fin n, (#(N_out a) : ℝ)) ^ q :=
        pow_le_pow_left₀ (by positivity) hsum1_lb q
      have hdiv := div_le_div_of_nonneg_right hpow
        (show (0 : ℝ) ≤ Cq * (n : ℝ) ^ (q - 1) by positivity)
      have heq : (α * (n : ℝ) ^ 2) ^ q / (Cq * (n : ℝ) ^ (q - 1)) =
          (α ^ q / Cq) * (n : ℝ) ^ (q + 1) := by
        rw [mul_pow, ← pow_mul]
        have hnpow : (n : ℝ) ^ (2 * q) = (n : ℝ) ^ (q + 1) * (n : ℝ) ^ (q - 1) := by
          rw [← pow_add, show q + 1 + (q - 1) = 2 * q by omega]
        rw [hnpow]
        field_simp [hCq_pos.ne', hn_pos.ne']
      exact heq ▸ hdiv
    exact hlb.trans hraw
  let N_in : Finset (Fin n) → Finset (Fin n) := fun B ↦
    Finset.univ.filter fun a : Fin n ↦ B ⊆ N_out a
  have hdbl : ∑ a : Fin n, (#(N_out a)).choose q = ∑ B ∈ P, #(N_in B) := by
    have hlhs : ∀ a : Fin n, (#(N_out a)).choose q =
        ∑ B ∈ P, if B ⊆ N_out a then 1 else 0 := fun a ↦ by
      rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_powersetCard q (N_out a)]
      congr 1
      ext B
      simp [P, Finset.mem_powersetCard, and_comm]
    have hrhs : ∀ B ∈ P, #(N_in B) = ∑ a : Fin n, if B ⊆ N_out a then 1 else 0 := fun B _ ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B hB ↦ (hrhs B hB).symm
  have hP_pos : 0 < #P := by
    by_contra h0
    have hP0 : #P = 0 := by omega
    have hP_emp : P = ∅ := Finset.card_eq_zero.mp hP0
    have hsum0 : (∑ a : Fin n, ((#(N_out a)).choose q : ℝ)) = 0 := by
      rw [← Nat.cast_sum, hdbl, hP_emp, Finset.sum_empty, Nat.cast_zero]
    linarith [show (0 : ℝ) < (α ^ q / Cq) * (n : ℝ) ^ (q + 1) by positivity]
  have hP_le : (#P : ℝ) ≤ (n : ℝ) ^ q := by
    have hnat : #P ≤ n ^ q := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc
        n.choose q ≤ q.factorial * n.choose q :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos q)
        _ = n.descFactorial q := (Nat.descFactorial_eq_factorial_mul_choose n q).symm
        _ ≤ n ^ q := Nat.descFactorial_le_pow n q
    exact_mod_cast hnat
  have hsum2_lb : (α ^ q / Cq) * (n : ℝ) ^ (q + 1) ≤ ∑ B ∈ P, (#(N_in B) : ℝ) := by
    rw [← Nat.cast_sum, ← hdbl, Nat.cast_sum]; exact hstep1
  have hcond2 : 4 * (q : ℝ) * (#P : ℝ) ≤ ∑ B ∈ P, (#(N_in B) : ℝ) := by
    have h1 : 4 * (q : ℝ) * (#P : ℝ) ≤ 4 * (q : ℝ) * (n : ℝ) ^ q :=
      mul_le_mul_of_nonneg_left hP_le (by positivity)
    have h2 : 4 * (q : ℝ) * (n : ℝ) ^ q ≤ (α ^ q / Cq) * (n : ℝ) ^ (q + 1) := by
      rw [pow_succ, ← mul_assoc, mul_comm ((α ^ q / Cq) * (n : ℝ) ^ q) (n : ℝ), ← mul_assoc]
      have h3 : 4 * (q : ℝ) ≤ (n : ℝ) * (α ^ q / Cq) := by
        rw [mul_div_assoc', le_div_iff₀ hCq_pos]; linarith
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    exact h1.trans (h2.trans hsum2_lb)
  have hstep2 := sum_choose_ge_of_sum_ge P (fun B ↦ #(N_in B)) hq hP_pos hcond2
  have hK_eq : #K = ∑ B ∈ P, (#(N_in B)).choose q := by
    have h1 : K = P.biUnion fun B ↦ (Finset.powersetCard q (N_in B)).image fun A ↦ (A, B) := by
      ext ⟨A, B⟩
      simp only [K, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_powersetCard, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hAP, hBP⟩, hAB⟩
        refine ⟨B, hBP, A, ⟨fun a ha ↦ ?_, (Finset.mem_powersetCard.mp hAP).2⟩, rfl, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun b hb ↦ ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hAB (Finset.mk_mem_product ha hb)⟩
      · rintro ⟨B', hB'P, A', ⟨hA'sub, hA'card⟩, rfl, rfl⟩
        refine ⟨⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA'card⟩, hB'P⟩, ?_⟩
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact (Finset.mem_filter.mp ((Finset.mem_filter.mp (hA'sub ha)).2 hb)).2
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_powersetCard]
    · intro B₁ _ B₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨A, B⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
  rw [hK_eq, Nat.cast_sum]
  have hP_posR : (0 : ℝ) < (#P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hden_le : Cq * (#P : ℝ) ^ (q - 1) ≤ Cq * ((n : ℝ) ^ q) ^ (q - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP_posR.le hP_le (q - 1)) hCq_pos.le
  have hnum_ge : ((α ^ q / Cq) * (n : ℝ) ^ (q + 1)) ^ q ≤
      (∑ B ∈ P, (#(N_in B) : ℝ)) ^ q :=
    pow_le_pow_left₀ (by positivity) hsum2_lb q
  have halg : (α ^ (q ^ 2) / Cq ^ (q + 1)) * (n : ℝ) ^ (2 * q) =
      ((α ^ q / Cq) * (n : ℝ) ^ (q + 1)) ^ q / (Cq * ((n : ℝ) ^ q) ^ (q - 1)) := by
    conv_rhs => rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hqq : q * q = q ^ 2 := (sq q).symm
    have hnpow : (n : ℝ) ^ ((q + 1) * q) = (n : ℝ) ^ (2 * q) * (n : ℝ) ^ (q * (q - 1)) := by
      rw [← pow_add]
      congr 1
      have h1 : 2 * q + q * (q - 1) = (q + 1) * q := by
        zify [hq]
        ring
      exact h1.symm
    rw [hqq, hnpow, pow_succ]
    field_simp [hCq_pos.ne', hn_pos.ne']
    ring
  rw [halg]
  calc
    ((α ^ q / Cq) * (n : ℝ) ^ (q + 1)) ^ q / (Cq * ((n : ℝ) ^ q) ^ (q - 1))
      ≤ ((α ^ q / Cq) * (n : ℝ) ^ (q + 1)) ^ q / (Cq * (#P : ℝ) ^ (q - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ ≤ (∑ B ∈ P, (#(N_in B) : ℝ)) ^ q / (Cq * (#P : ℝ) ^ (q - 1)) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
    _ ≤ ∑ B ∈ P, ((#(N_in B)).choose q : ℝ) := hstep2

/-- **Bipartite `K_{t + 1, t + 1}` supersaturation lift for cycles**: if `G` on `Fin n` contains at
least `δ₀ n^s` labelled copies of `cycleGraph s` (`s ≥ 3`) and `n` is sufficiently large relative
to `t` and `δ₀`, then `G` contains at least
`((δ₀ / 2)^((t + 1)^2 + 1) / (2^(t + 2) (t + 1)!)^(t + 2)) n^(s + 2t)` labelled copies of
`cycleGraph (s + 2 * t)`. -/
theorem labelledCopyCount_cycleGraph_lift {n s t : ℕ} (hs : 3 ≤ s)
    (G : SimpleGraph (Fin n))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcnt : δ₀ * (n : ℝ) ^ s ≤ (G.labelledCopyCount (cycleGraph s) : ℝ))
    (hn1 : 4 * ((t + 1 : ℕ) : ℝ) ≤ (δ₀ / 2) * (n : ℝ))
    (hn2 : 4 * ((t + 1 : ℕ) : ℝ) * (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ≤
      (δ₀ / 2) ^ (t + 1) * (n : ℝ)) :
    ((δ₀ / 2) ^ ((t + 1) ^ 2 + 1) / (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2)) *
        (n : ℝ) ^ (s + 2 * t) ≤
      (G.labelledCopyCount (cycleGraph (s + 2 * t)) : ℝ) := by
  classical
  let q := t + 1
  let ℓ := s + 2 * t
  have hℓ3 : 3 ≤ ℓ := by omega
  have hq1 : 1 ≤ q := Nat.succ_pos t
  let Pref := Fin (s - 2) → Fin n
  let IsValidPref : Pref → Prop := fun p ↦
    Function.Injective p ∧
      ∀ j (hj : j + 1 < s - 2), G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩)
  let E_of : Pref → Finset (Fin n × Fin n) := fun p ↦
    Finset.univ.filter fun ab : Fin n × Fin n ↦
      ab.1 ≠ ab.2 ∧ (∀ j, p j ≠ ab.1) ∧ (∀ j, p j ≠ ab.2) ∧
      G.Adj (p ⟨s - 3, by omega⟩) ab.1 ∧ G.Adj ab.1 ab.2 ∧ G.Adj ab.2 (p ⟨0, by omega⟩)
  let P_val : Finset Pref := Finset.univ.filter IsValidPref
  have hsum_E : G.labelledCopyCount (cycleGraph s) ≤ ∑ p ∈ P_val, #(E_of p) := by
    let S_pair := P_val.biUnion fun p ↦ (E_of p).image fun ab ↦ (p, ab)
    have hcard_S : #S_pair = ∑ p ∈ P_val, #(E_of p) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro p₁ _ p₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro ⟨p, ab⟩ h1 h2
        obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [← hcard_S, labelledCopyCount]
    let toPair : (cycleGraph s).Copy G → {x // x ∈ S_pair} := fun φ ↦
      let p : Pref := fun j ↦ φ ⟨j.1, by omega⟩
      let ab : Fin n × Fin n := (φ ⟨s - 2, by omega⟩, φ ⟨s - 1, by omega⟩)
      ⟨(p, ab), Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj (φ.injective h)), fun j hj ↦
          φ.toHom.map_adj ((cycleGraph_adj_iff_consec_lift hs).mpr (Or.inl rfl))⟩⟩,
        Finset.mem_image.mpr ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ by have := Fin.mk.inj (φ.injective h); omega,
          fun j h ↦ by have := Fin.mk.inj (φ.injective h); omega,
          fun j h ↦ by have := Fin.mk.inj (φ.injective h); omega,
          φ.toHom.map_adj ((cycleGraph_adj_iff_consec_lift hs).mpr (Or.inl (by dsimp; omega))),
          φ.toHom.map_adj ((cycleGraph_adj_iff_consec_lift hs).mpr (Or.inl (by dsimp; omega))),
          φ.toHom.map_adj
            ((cycleGraph_adj_iff_consec_lift hs).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩,
          rfl⟩⟩⟩
    have hinj : Function.Injective toPair := fun φ₁ φ₂ heq ↦ by
      have hp : (toPair φ₁).1.1 = (toPair φ₂).1.1 := congrArg (fun z ↦ z.1.1) heq
      have hab : (toPair φ₁).1.2 = (toPair φ₂).1.2 := congrArg (fun z ↦ z.1.2) heq
      refine Copy.ext fun j ↦ ?_
      have hj_lt : j.1 < s := j.2
      by_cases hj : j.1 < s - 2
      · exact congrFun hp ⟨j.1, hj⟩
      · by_cases hj2 : j.1 = s - 2
        · have hj_eq : j = ⟨s - 2, by omega⟩ := Fin.ext hj2
          rw [hj_eq]
          exact congrArg Prod.fst hab
        · have hj_eq : j = ⟨s - 1, by omega⟩ := Fin.ext (show j.1 = s - 1 by omega)
          rw [hj_eq]
          exact congrArg Prod.snd hab
    have hle : Fintype.card ((cycleGraph s).Copy G) ≤ #S_pair := by
      rw [← Fintype.card_coe S_pair]
      exact Fintype.card_le_of_injective toPair hinj
    convert hle
  let GoodP : Finset Pref := P_val.filter fun p ↦ (δ₀ / 2) * (n : ℝ) ^ 2 ≤ (#(E_of p) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hq_pos : (0 : ℝ) < 4 * ((t + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hGoodP_card : (δ₀ / 2) * (n : ℝ) ^ (s - 2) ≤ (#GoodP : ℝ) := by
    have hP_card : (#P_val : ℝ) ≤ (n : ℝ) ^ (s - 2) := by
      have hnat : #P_val ≤ n ^ (s - 2) := by
        calc
          #P_val ≤ Fintype.card Pref := Finset.card_le_univ _
          _ = n ^ (s - 2) := by simp [Pref]
      exact_mod_cast hnat
    have hsum_ub : ∑ p ∈ P_val, (#(E_of p) : ℝ) ≤
        (#GoodP : ℝ) * (n : ℝ) ^ 2 + (#P_val : ℝ) * ((δ₀ / 2) * (n : ℝ) ^ 2) := by
      have hpt : ∀ p ∈ P_val, (#(E_of p) : ℝ) ≤
          (if p ∈ GoodP then (n : ℝ) ^ 2 else 0) + (δ₀ / 2) * (n : ℝ) ^ 2 := fun p hp ↦ by
        by_cases hg : p ∈ GoodP
        · simp only [hg, ↓reduceIte]
          have hle : #(E_of p) ≤ n ^ 2 := by
            calc
              #(E_of p) ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
              _ = n ^ 2 := by simp [sq]
          have hleR : (#(E_of p) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
          linarith [show (0 : ℝ) ≤ (δ₀ / 2) * (n : ℝ) ^ 2 by positivity]
        · simp only [hg, ↓reduceIte, zero_add]
          exact le_of_not_ge (fun hge ↦ hg (Finset.mem_filter.mpr ⟨hp, hge⟩))
      calc
        ∑ p ∈ P_val, (#(E_of p) : ℝ)
          ≤ ∑ p ∈ P_val, ((if p ∈ GoodP then (n : ℝ) ^ 2 else 0) + (δ₀ / 2) * (n : ℝ) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (∑ p ∈ P_val, if p ∈ GoodP then (n : ℝ) ^ 2 else 0) +
              (#P_val : ℝ) * ((δ₀ / 2) * (n : ℝ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (#GoodP : ℝ) * (n : ℝ) ^ 2 + (#P_val : ℝ) * ((δ₀ / 2) * (n : ℝ) ^ 2) := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul]
    have hsum_lb : δ₀ * (n : ℝ) ^ s ≤ ∑ p ∈ P_val, (#(E_of p) : ℝ) :=
      hcnt.trans (by exact_mod_cast hsum_E)
    have hns : (n : ℝ) ^ s = (n : ℝ) ^ (s - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ s)]
    have hP_term : (#P_val : ℝ) * ((δ₀ / 2) * (n : ℝ) ^ 2) ≤ (δ₀ / 2) * (n : ℝ) ^ s := by
      rw [hns]
      have := mul_le_mul_of_nonneg_right hP_card
        (show (0 : ℝ) ≤ (δ₀ / 2) * (n : ℝ) ^ 2 by positivity)
      linarith
    have hmul : ((δ₀ / 2) * (n : ℝ) ^ (s - 2)) * (n : ℝ) ^ 2 ≤ (#GoodP : ℝ) * (n : ℝ) ^ 2 := by
      rw [hns] at hsum_lb hP_term
      linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hn_pos 2)
  let Pq := Finset.powersetCard q (Finset.univ : Finset (Fin n))
  let K_of : Pref → Finset (Finset (Fin n) × Finset (Fin n)) := fun p ↦
    (Pq ×ˢ Pq).filter fun ab ↦ ab.1 ×ˢ ab.2 ⊆ E_of p
  let AllTriples := GoodP.biUnion fun p ↦ (K_of p).image fun ab ↦ (p, ab)
  have hcard_All : #AllTriples = ∑ p ∈ GoodP, #(K_of p) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro p₁ _ p₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      rintro ⟨p, ab⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hmk_cycle : ∀ x ∈ AllTriples, ∃ φ : (cycleGraph ℓ).Copy G,
      (∀ j : Fin (s - 2), φ ⟨j.1, by omega⟩ = x.1 j) ∧
      Finset.univ.image (fun u : Fin q ↦ φ ⟨s - 2 + 2 * u.1, by omega⟩) = x.2.1 ∧
      Finset.univ.image (fun u : Fin q ↦ φ ⟨s - 2 + 2 * u.1 + 1, by omega⟩) = x.2.2 := by
    intro ⟨p, A, B⟩ hmem
    obtain ⟨p', hp', hAB⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨⟨A', B'⟩, hK, heq⟩ := Finset.mem_image.mp hAB
    obtain ⟨hp_eq, hABeq⟩ := Prod.mk.inj heq
    obtain ⟨hA_eq, hB_eq⟩ := Prod.mk.inj hABeq
    subst p' A' B'
    have hp_val : IsValidPref p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
    obtain ⟨hAB_Pq, hAB_E⟩ := Finset.mem_filter.mp hK
    obtain ⟨hA_Pq, hB_Pq⟩ := Finset.mem_product.mp hAB_Pq
    have hA_card : #A = q := (Finset.mem_powersetCard.mp hA_Pq).2
    have hB_card : #B = q := (Finset.mem_powersetCard.mp hB_Pq).2
    let eA : Fin q ↪o Fin n := A.orderEmbOfFin hA_card
    let eB : Fin q ↪o Fin n := B.orderEmbOfFin hB_card
    have heA_mem : ∀ u : Fin q, eA u ∈ A := fun u ↦ A.orderEmbOfFin_mem hA_card u
    have heB_mem : ∀ u : Fin q, eB u ∈ B := fun u ↦ B.orderEmbOfFin_mem hB_card u
    have hpair_E : ∀ u v : Fin q, (eA u, eB v) ∈ E_of p := fun u v ↦
      hAB_E (Finset.mk_mem_product (heA_mem u) (heB_mem v))
    have hA_disj_B : ∀ u v : Fin q, eA u ≠ eB v := fun u v ↦
      (Finset.mem_filter.mp (hpair_E u v)).2.1
    have hp_disj_A : ∀ j u, p j ≠ eA u := fun j u ↦
      (Finset.mem_filter.mp (hpair_E u ⟨0, by omega⟩)).2.2.1 j
    have hp_disj_B : ∀ j v, p j ≠ eB v := fun j v ↦
      (Finset.mem_filter.mp (hpair_E ⟨0, by omega⟩ v)).2.2.2.1 j
    let g : Fin ℓ → Fin n := fun j ↦
      if hj : j.1 < s - 2 then p ⟨j.1, hj⟩
      else if (j.1 - (s - 2)) % 2 = 0 then eA ⟨(j.1 - (s - 2)) / 2, by omega⟩
      else eB ⟨(j.1 - (s - 2)) / 2, by omega⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦ by
      dsimp [g] at heq
      split_ifs at heq with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (Fin.mk.inj (hp_val.1 heq))
      · exact (hp_disj_A _ _ heq).elim
      · exact (hp_disj_B _ _ heq).elim
      · exact (hp_disj_A _ _ heq.symm).elim
      · have hdiv := Fin.mk.inj (eA.injective heq)
        exact Fin.ext (by omega)
      · exact (hA_disj_B _ _ heq).elim
      · exact (hp_disj_B _ _ heq.symm).elim
      · exact (hA_disj_B _ _ heq.symm).elim
      · have hdiv := Fin.mk.inj (eB.injective heq)
        exact Fin.ext (by omega)
    have hg_step : ∀ j : ℕ, (hj : j + 1 < ℓ) → G.Adj (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩) := by
      intro j hj
      by_cases hlt : j + 1 < s - 2
      · have hlt0 : j < s - 2 := by omega
        simp only [g, hlt0, hlt, ↓reduceDIte]
        exact hp_val.2 j hlt
      · by_cases heq : j + 1 = s - 2
        · have hlt0 : j < s - 2 := by omega
          have hnot : ¬ j + 1 < s - 2 := by omega
          have hmod0 : (j + 1 - (s - 2)) % 2 = 0 := by omega
          simp only [g, hlt0, hnot, ↓reduceDIte, hmod0, ↓reduceIte]
          have h1 : (⟨j, hlt0⟩ : Fin (s - 2)) = ⟨s - 3, by omega⟩ :=
            Fin.ext (show j = s - 3 by omega)
          have h2 : (⟨(j + 1 - (s - 2)) / 2, by omega⟩ : Fin q) = ⟨0, by omega⟩ :=
            Fin.ext (show (j + 1 - (s - 2)) / 2 = 0 by omega)
          rw [h1, h2]
          exact (Finset.mem_filter.mp (hpair_E ⟨0, by omega⟩ ⟨0, by omega⟩)).2.2.2.2.1
        · have hnot0 : ¬ j < s - 2 := by omega
          have hnot1 : ¬ j + 1 < s - 2 := by omega
          by_cases hmod : (j - (s - 2)) % 2 = 0
          · have hmod1 : (j + 1 - (s - 2)) % 2 ≠ 0 := by omega
            simp only [g, hnot0, hnot1, ↓reduceDIte, hmod, hmod1, ↓reduceIte]
            have hdiv : (j + 1 - (s - 2)) / 2 = (j - (s - 2)) / 2 := by omega
            have h2 : (⟨(j + 1 - (s - 2)) / 2, by omega⟩ : Fin q) =
                ⟨(j - (s - 2)) / 2, by omega⟩ := Fin.ext hdiv
            rw [h2]
            exact (Finset.mem_filter.mp
              (hpair_E ⟨(j - (s - 2)) / 2, by omega⟩ ⟨(j - (s - 2)) / 2, by omega⟩)).2.2.2.2.2.1
          · have hmod1 : (j + 1 - (s - 2)) % 2 = 0 := by omega
            simp only [g, hnot0, hnot1, ↓reduceDIte, hmod, hmod1, ↓reduceIte]
            exact G.adj_symm (Finset.mem_filter.mp
              (hpair_E ⟨(j + 1 - (s - 2)) / 2, by omega⟩
                ⟨(j - (s - 2)) / 2, by omega⟩)).2.2.2.2.2.1
    have hg_close : G.Adj (g ⟨ℓ - 1, by omega⟩) (g ⟨0, by omega⟩) := by
      have h0 : 0 < s - 2 := by omega
      have hL : ¬ ℓ - 1 < s - 2 := by omega
      have hmodL : (ℓ - 1 - (s - 2)) % 2 ≠ 0 := by omega
      simp only [g, h0, hL, ↓reduceDIte, hmodL, ↓reduceIte]
      exact (Finset.mem_filter.mp
        (hpair_E ⟨0, by omega⟩ ⟨(ℓ - 1 - (s - 2)) / 2, by omega⟩)).2.2.2.2.2.2
    let φ : (cycleGraph ℓ).Copy G :=
      { toHom :=
          { toFun := g
            map_rel' := fun {a b} hab ↦ by
              rw [cycleGraph_adj_iff_consec_lift hℓ3] at hab
              rcases hab with h | h | ⟨ha, hb⟩ | ⟨hb, ha⟩
              · have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext h
                rw [hb_eq]
                exact hg_step a.1 (by omega)
              · have ha_eq : a = ⟨b.1 + 1, by omega⟩ := Fin.ext h
                rw [ha_eq]
                exact G.adj_symm (hg_step b.1 (by omega))
              · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha
                have hb_eq : b = ⟨ℓ - 1, by omega⟩ := Fin.ext hb
                rw [ha_eq, hb_eq]
                exact G.adj_symm hg_close
              · have ha_eq : a = ⟨ℓ - 1, by omega⟩ := Fin.ext ha
                have hb_eq : b = ⟨0, by omega⟩ := Fin.ext hb
                rw [ha_eq, hb_eq]
                exact hg_close }
        injective' := hg_inj }
    refine ⟨φ, fun j ↦ by simp [φ, g, j.2], ?_, ?_⟩
    · ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hval : ∀ u : Fin q, φ ⟨s - 2 + 2 * u.1, by omega⟩ = eA u := fun u ↦ by
        have hnot : ¬ s - 2 + 2 * u.1 < s - 2 := by omega
        have hmod : (s - 2 + 2 * u.1 - (s - 2)) % 2 = 0 := by omega
        change g ⟨s - 2 + 2 * u.1, by omega⟩ = eA u
        dsimp only [g]
        simp only [hnot, ↓reduceDIte, hmod, ↓reduceIte]
        congr 1; exact Fin.ext (show (s - 2 + 2 * u.1 - (s - 2)) / 2 = u.1 by omega)
      simp_rw [hval]
      rw [← Finset.mem_coe, ← A.range_orderEmbOfFin hA_card]
      rfl
    · ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hval : ∀ u : Fin q, φ ⟨s - 2 + 2 * u.1 + 1, by omega⟩ = eB u := fun u ↦ by
        have hnot : ¬ s - 2 + 2 * u.1 + 1 < s - 2 := by omega
        have hmod : (s - 2 + 2 * u.1 + 1 - (s - 2)) % 2 ≠ 0 := by omega
        change g ⟨s - 2 + 2 * u.1 + 1, by omega⟩ = eB u
        dsimp only [g]
        simp only [hnot, ↓reduceDIte, hmod, ↓reduceIte]
        congr 1; exact Fin.ext (show (s - 2 + 2 * u.1 + 1 - (s - 2)) / 2 = u.1 by omega)
      simp_rw [hval]
      rw [← Finset.mem_coe, ← B.range_orderEmbOfFin hB_card]
      rfl
  have hAll_le_lab : #AllTriples ≤ G.labelledCopyCount (cycleGraph ℓ) := by
    let toCyc : {x // x ∈ AllTriples} → (cycleGraph ℓ).Copy G := fun x ↦
      (hmk_cycle x.1 x.2).choose
    have hinj : Function.Injective toCyc := fun x₁ x₂ heq ↦ by
      have h1 := (hmk_cycle x₁.1 x₁.2).choose_spec
      have h2 := (hmk_cycle x₂.1 x₂.2).choose_spec
      have hp : x₁.1.1 = x₂.1.1 := funext fun j ↦ by
        rw [← h1.1 j, ← h2.1 j]; exact congrArg (fun φ : (cycleGraph ℓ).Copy G ↦ φ _) heq
      have hA : x₁.1.2.1 = x₂.1.2.1 := by
        rw [← h1.2.1, ← h2.2.1]
        congr 1; funext u; exact congrArg (fun φ : (cycleGraph ℓ).Copy G ↦ φ _) heq
      have hB : x₁.1.2.2 = x₂.1.2.2 := by
        rw [← h1.2.2, ← h2.2.2]
        congr 1; funext u; exact congrArg (fun φ : (cycleGraph ℓ).Copy G ↦ φ _) heq
      exact Subtype.ext (Prod.ext hp (Prod.ext hA hB))
    rw [labelledCopyCount]
    have hle : #AllTriples ≤ Fintype.card ((cycleGraph ℓ).Copy G) := by
      rw [← Fintype.card_coe AllTriples]
      exact Fintype.card_le_of_injective toCyc hinj
    convert hle
  have hAll_R : ∑ p ∈ GoodP, (#(K_of p) : ℝ) ≤ (G.labelledCopyCount (cycleGraph ℓ) : ℝ) := by
    rw [← Nat.cast_sum, ← hcard_All]; exact_mod_cast hAll_le_lab
  have hfor_p : ∀ p ∈ GoodP,
      ((δ₀ / 2) ^ (q ^ 2) / (2 ^ (q + 1) * (q.factorial : ℝ)) ^ (q + 1)) * (n : ℝ) ^ (2 * q) ≤
        (#(K_of p) : ℝ) := fun p hp ↦
    card_bipartite_pairs_ge hq1 (by positivity) (E_of p) (Finset.mem_filter.mp hp).2 hn1 hn2
  have hnpow : (n : ℝ) ^ (s - 2) * (n : ℝ) ^ (2 * q) = (n : ℝ) ^ ℓ := by
    rw [← pow_add]; congr 1; dsimp [q, ℓ]; omega
  calc
    ((δ₀ / 2) ^ ((t + 1) ^ 2 + 1) / (2 ^ (t + 2) * ((t + 1).factorial : ℝ)) ^ (t + 2)) *
        (n : ℝ) ^ ℓ
      = ((δ₀ / 2) * (n : ℝ) ^ (s - 2)) *
          (((δ₀ / 2) ^ (q ^ 2) / (2 ^ (q + 1) * (q.factorial : ℝ)) ^ (q + 1)) *
            (n : ℝ) ^ (2 * q)) := by
        rw [← hnpow, pow_succ]
        dsimp [q]
        ring
    _ ≤ (#GoodP : ℝ) *
          (((δ₀ / 2) ^ (q ^ 2) / (2 ^ (q + 1) * (q.factorial : ℝ)) ^ (q + 1)) *
            (n : ℝ) ^ (2 * q)) := mul_le_mul_of_nonneg_right hGoodP_card (by positivity)
    _ = ∑ _p ∈ GoodP, (((δ₀ / 2) ^ (q ^ 2) / (2 ^ (q + 1) * (q.factorial : ℝ)) ^ (q + 1)) *
          (n : ℝ) ^ (2 * q)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ GoodP, (#(K_of p) : ℝ) := Finset.sum_le_sum hfor_p
    _ ≤ (G.labelledCopyCount (cycleGraph ℓ) : ℝ) := hAll_R

end BipartiteLift

end SimpleGraph
end PaperLib
