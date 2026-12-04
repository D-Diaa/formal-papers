module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.DyadicCompression
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.GraphIteration
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.SinglePrimeSplits

/-!
# Tail Scores, Doubly-Bad Edge Bounds, and Small-Prime Tree Compression

This module establishes the three structural compression ingredients connecting maximal bipartite
GCD graphs to dyadic leaf bounds in the Koukoulopoulos–Maynard proof of the Duffin–Schaeffer
conjecture:

1. `kmTailScore` and `badTailVerts_mass_le`: Markov + dyadic-tail bound showing that vertices
   whose non-dominant prime reciprocals exceed $t/4$ carry double-exponentially small mass.
2. `badBoth_edgeMass_le`: bound showing that doubly non-dominant edges across all primes
   $p \ge 10^{200}$ carry at most $1/10$ of the total edge mass of a maximal GCD graph.
3. `tinyLeaves` and `tinyLeaves_rpow_sum_le`: inductive small-prime valuation splitting over
   a list of primes $< 10^{200}$ preserving the $\ell^{3/5}$ compression weight.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.kmTailScore`
- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.tinyLeaves`

## Main results

- `GCDGraphCore.badTailVerts_mass_le`
- `GCDGraphCore.sum_rpow_neg_nine_eighths_le`
- `GCDGraphCore.badBoth_edgeMass_le`
- `GCDGraphCore.tinyLeaves_rpow_sum_le`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-! ### Section 1: Tail Score and Non-Dominant Vertex Mass Bound -/

/-- Prime-reciprocal tail score measuring how much `v` deviates from the dominant valuation
function `r₀` across primes in `R`. -/
@[expose] noncomputable def kmTailScore (R : Finset ℕ) (r₀ : ℕ → ℕ) (v : ℕ) : ℝ :=
  ∑ p ∈ R with padicValNat p v ≠ r₀ p, (1 : ℝ) / (p : ℝ)

lemma kmTailScore_eq (R : Finset ℕ) (r₀ : ℕ → ℕ) (v : ℕ) :
    kmTailScore R r₀ v = ∑ p ∈ R with padicValNat p v ≠ r₀ p, (1 : ℝ) / (p : ℝ) :=
  rfl

lemma kmTailScore_nonneg (R : Finset ℕ) (r₀ : ℕ → ℕ) (v : ℕ) :
    0 ≤ kmTailScore R r₀ v := by
  rw [kmTailScore_eq]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma rpow_neg_le_of_le' {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hab hs)

/-- Markov + $p^{-6/5}$ tail bound for vertices with `t / 4 < kmTailScore R r₀ v`. -/
theorem badTailVerts_mass_le (V : Finset ℕ) {μ : ℕ → ℝ} (hμ : ∀ v ∈ V, 0 ≤ μ v)
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ 10 ^ 200 ≤ p) (r₀ : ℕ → ℕ)
    (hconc : ∀ p ∈ R,
      ∑ v ∈ V with padicValNat p v ≠ r₀ p, μ v ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v)
    {Z t : ℝ} (ht : 0 < t) (hZ : 2 ≤ Z)
    (hZ_sum : ∑ p ∈ R.filter (fun (p : ℕ) ↦ (p : ℝ) < Z), (1 : ℝ) / (p : ℝ) ≤ t / 8) :
    ∑ v ∈ V with t / 4 < kmTailScore R r₀ v, μ v ≤
      (2097152 / t) * Z ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v := by
  classical
  let Vbad := V.filter (fun v ↦ t / 4 < kmTailScore R r₀ v)
  let Rhi := R.filter (fun (p : ℕ) ↦ Z ≤ (p : ℝ))
  have hscore_hi : ∀ v ∈ Vbad,
      t / 8 ≤ ∑ p ∈ Rhi with padicValNat p v ≠ r₀ p, (1 : ℝ) / (p : ℝ) := by
    intro v hv
    have hv_gt := (Finset.mem_filter.mp hv).2
    have hsplit : kmTailScore R r₀ v =
        (∑ p ∈ R.filter (fun (p : ℕ) ↦ (p : ℝ) < Z ∧ padicValNat p v ≠ r₀ p),
          (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ Rhi with padicValNat p v ≠ r₀ p, (1 : ℝ) / (p : ℝ)) := by
      rw [kmTailScore_eq, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [Rhi, Finset.mem_union, Finset.mem_filter]
        by_cases hpR : p ∈ R <;> by_cases hne : padicValNat p v ≠ r₀ p
        · simp [hpR, hne, lt_or_ge]
        · simp [hpR, hne]
        · simp [hpR]
        · simp [hpR]
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Rhi, Finset.mem_filter] at hp1 hp2
        linarith
    have hlo_le :
        (∑ p ∈ R.filter (fun (p : ℕ) ↦ (p : ℝ) < Z ∧ padicValNat p v ≠ r₀ p),
            (1 : ℝ) / (p : ℝ)) ≤
          t / 8 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)).trans hZ_sum
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    linarith
  have hmarkov :
      (t / 8) * ∑ v ∈ Vbad, μ v ≤
        ∑ p ∈ Rhi, (1 : ℝ) / (p : ℝ) * ∑ v ∈ V with padicValNat p v ≠ r₀ p, μ v := by
    calc (t / 8) * ∑ v ∈ Vbad, μ v
        = ∑ v ∈ Vbad, μ v * (t / 8) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ v ∈ Vbad, μ v * ∑ p ∈ Rhi with padicValNat p v ≠ r₀ p, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
            (hscore_hi v hv) (hμ v (Finset.mem_filter.mp hv).1)
      _ ≤ ∑ v ∈ V, μ v * ∑ p ∈ Rhi with padicValNat p v ≠ r₀ p, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦
            mul_nonneg (hμ v ‹_›) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = ∑ v ∈ V, ∑ p ∈ Rhi,
            if padicValNat p v ≠ r₀ p then μ v * ((1 : ℝ) / (p : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ p ∈ Rhi, ∑ v ∈ V,
            if padicValNat p v ≠ r₀ p then μ v * ((1 : ℝ) / (p : ℝ)) else 0 := Finset.sum_comm
      _ = ∑ p ∈ Rhi, (1 : ℝ) / (p : ℝ) * ∑ v ∈ V with padicValNat p v ≠ r₀ p, μ v := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
  have hP0 : 1 ≤ Nat.ceil Z := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hRhi_ge : ∀ p ∈ Rhi, Nat.ceil Z ≤ p := fun p hp ↦
    Nat.ceil_le.mpr (Finset.mem_filter.mp hp).2
  have h65 := sum_rpow_neg_six_fifths_le Rhi hP0 hRhi_ge
  have hZ_pos : 0 < Z := by linarith
  have hceil_le : (Nat.ceil Z : ℝ) ^ (-(1 / 5 : ℝ)) ≤ Z ^ (-(1 / 5 : ℝ)) :=
    rpow_neg_le_of_le' hZ_pos (Nat.le_ceil Z) (by norm_num)
  have hterm_p : ∀ p ∈ Rhi,
      (1 : ℝ) / (p : ℝ) * ∑ v ∈ V with padicValNat p v ≠ r₀ p, μ v ≤
        (32768 * Z ^ (-(11 / 20 : ℝ)) * ∑ v ∈ V, μ v) * (p : ℝ) ^ (-(6 / 5 : ℝ)) := by
    intro p hp
    have hpR := (Finset.mem_filter.mp hp).1
    have hpZ := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hR p hpR).1.pos
    have hV_nn : 0 ≤ ∑ v ∈ V, μ v := Finset.sum_nonneg hμ
    have h1p : (1 : ℝ) / (p : ℝ) * ((32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v) =
        32768 * (p : ℝ) ^ (-(11 / 20 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ)) * ∑ v ∈ V, μ v := by
      have hpow : (1 : ℝ) / (p : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) =
          (p : ℝ) ^ (-(11 / 20 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        congr 1; norm_num
      calc (1 : ℝ) / (p : ℝ) * ((32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v)
          = 32768 * ((1 : ℝ) / (p : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))) * ∑ v ∈ V, μ v := by ring
        _ = 32768 * ((p : ℝ) ^ (-(11 / 20 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ))) *
              ∑ v ∈ V, μ v := by rw [hpow]
        _ = _ := by ring
    have hp11 : (p : ℝ) ^ (-(11 / 20 : ℝ)) ≤ Z ^ (-(11 / 20 : ℝ)) :=
      rpow_neg_le_of_le' hZ_pos hpZ (by norm_num)
    calc (1 : ℝ) / (p : ℝ) * ∑ v ∈ V with padicValNat p v ≠ r₀ p, μ v
        ≤ (1 : ℝ) / (p : ℝ) * ((32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v) :=
          mul_le_mul_of_nonneg_left (hconc p hpR) (by positivity)
      _ = 32768 * (p : ℝ) ^ (-(11 / 20 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ)) * ∑ v ∈ V, μ v := h1p
      _ ≤ 32768 * Z ^ (-(11 / 20 : ℝ)) * (p : ℝ) ^ (-(6 / 5 : ℝ)) * ∑ v ∈ V, μ v := by
          gcongr
      _ = (32768 * Z ^ (-(11 / 20 : ℝ)) * ∑ v ∈ V, μ v) * (p : ℝ) ^ (-(6 / 5 : ℝ)) := by ring
  have hsum_all :
      (t / 8) * ∑ v ∈ Vbad, μ v ≤
        262144 * Z ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v := by
    have hV_nn : 0 ≤ ∑ v ∈ V, μ v := Finset.sum_nonneg hμ
    calc (t / 8) * ∑ v ∈ Vbad, μ v
        ≤ ∑ p ∈ Rhi, (32768 * Z ^ (-(11 / 20 : ℝ)) * ∑ v ∈ V, μ v) *
            (p : ℝ) ^ (-(6 / 5 : ℝ)) := hmarkov.trans (Finset.sum_le_sum hterm_p)
      _ = (32768 * Z ^ (-(11 / 20 : ℝ)) * ∑ v ∈ V, μ v) *
            ∑ p ∈ Rhi, (p : ℝ) ^ (-(6 / 5 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (32768 * Z ^ (-(11 / 20 : ℝ)) * ∑ v ∈ V, μ v) * (8 * Z ^ (-(1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h65.trans (mul_le_mul_of_nonneg_left hceil_le (by norm_num)))
            (by positivity)
      _ = 262144 * (Z ^ (-(11 / 20 : ℝ)) * Z ^ (-(1 / 5 : ℝ))) * ∑ v ∈ V, μ v := by ring
      _ = 262144 * Z ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v := by
          rw [← Real.rpow_add hZ_pos]; norm_num
  have ht8 : 0 < t / 8 := by positivity
  calc ∑ v ∈ Vbad, μ v
      = (t / 8)⁻¹ * ((t / 8) * ∑ v ∈ Vbad, μ v) := by field_simp [ht8.ne']
    _ ≤ (t / 8)⁻¹ * (262144 * Z ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v) :=
        mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr ht8.le)
    _ = (2097152 / t) * Z ^ (-(3 / 4 : ℝ)) * ∑ v ∈ V, μ v := by ring

/-! ### Section 2: Dyadic $p^{-9/8}$ Tail and Doubly-Bad Edge Mass Bound -/

private lemma sum_biUnion_le_of_nonneg' {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h_ui := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h_inter_nn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
      Finset.sum_nonneg fun a ha ↦ hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
    have h_s : ∑ a ∈ s.biUnion t, f a ≤ ∑ j ∈ s, ∑ a ∈ t j, f a :=
      ih fun j hj a ha ↦ hf j (Finset.mem_insert_of_mem hj) a ha
    linarith

/-- Finitary dyadic-block tail bound for $p^{-9/8}$: if every `p ∈ S` satisfies `P₀ ≤ p` with
`1 ≤ P₀`, then `∑ p ∈ S, (p : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 16 * (P₀ : ℝ) ^ (-(1 / 8 : ℝ))`. -/
theorem sum_rpow_neg_nine_eighths_le (S : Finset ℕ) {P₀ : ℕ} (hP₀ : 1 ≤ P₀)
    (hS : ∀ p ∈ S, P₀ ≤ p) :
    ∑ p ∈ S, (p : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 16 * (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) := by
  by_cases hSne : S.Nonempty
  · let M : ℕ := S.sup id
    let K : ℕ := M + 1
    have hK_bd : M < 2 ^ K * P₀ := by
      have h2K : M < 2 ^ K := lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.lt_pow_self (by norm_num)).le
      exact lt_of_lt_of_le h2K (Nat.le_mul_of_pos_right _ hP₀)
    have hsub : S ⊆ (Finset.range K).biUnion
        (fun k ↦ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀)) := by
      intro p hp
      have hp_lo : P₀ ≤ p := hS p hp
      have hp_hi : p ≤ M := Finset.le_sup (f := id) hp
      let q : ℕ := p / P₀
      have hq_pos : 1 ≤ q := Nat.div_pos hp_lo hP₀
      let k : ℕ := Nat.log 2 q
      have hk_lo : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hk_hi : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have hp_lo' : 2 ^ k * P₀ ≤ p :=
        (Nat.mul_le_mul_right P₀ hk_lo).trans (Nat.div_mul_le_self p P₀)
      have hp_hi' : p < 2 ^ (k + 1) * P₀ := by
        have h1 : p < (q + 1) * P₀ := by
          rw [add_mul, one_mul]
          exact Nat.lt_div_mul_add hP₀
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right P₀ hk_hi)
      have hk_lt : k < K := by
        have h2k_lt : 2 ^ k < 2 ^ K := by
          have : 2 ^ k * P₀ < 2 ^ K * P₀ := lt_of_le_of_lt hp_lo' (lt_of_le_of_lt hp_hi hK_bd)
          exact Nat.lt_of_mul_lt_mul_right this
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2k_lt
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_Ico.mpr ⟨hp_lo', hp_hi'⟩⟩
    have hsum1 : ∑ p ∈ S, (p : ℝ) ^ (-(9 / 8 : ℝ)) ≤
        ∑ k ∈ Finset.range K,
          ∑ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀), (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ?_
      exact sum_biUnion_le_of_nonneg' _ _ _ fun _ _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hblock : ∀ k : ℕ,
        ∑ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀), (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤
          (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) * ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ k := by
      intro k
      have hk_pos : (0 : ℝ) < ((2 ^ k * P₀ : ℕ) : ℝ) := by positivity
      have hterm : ∀ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀),
          (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤ ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := fun n hn ↦
        rpow_neg_le_of_le' hk_pos (by exact_mod_cast (Finset.mem_Ico.mp hn).1) (by norm_num)
      have hcard : (Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀)).card = 2 ^ k * P₀ := by
        rw [Nat.card_Ico, pow_succ', two_mul, add_mul, Nat.add_sub_cancel_left]
      calc
        ∑ n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀), (n : ℝ) ^ (-(9 / 8 : ℝ))
            ≤ ∑ _n ∈ Finset.Ico (2 ^ k * P₀) (2 ^ (k + 1) * P₀),
                ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := Finset.sum_le_sum hterm
        _ = ((2 ^ k * P₀ : ℕ) : ℝ) * ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ((2 ^ k * P₀ : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one ((2 ^ k * P₀ : ℕ) : ℝ)]
              rw [← Real.rpow_add hk_pos]; norm_num
        _ = (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) * ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ k := by
              push_cast
              rw [Real.mul_rpow (pow_nonneg (by norm_num) k) (Nat.cast_nonneg P₀),
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 8 : ℝ))) k, ← Real.rpow_mul (by norm_num)]
              ring_nf
    have hr_lt : (2 : ℝ) ^ (-(1 / 8 : ℝ)) < 15 / 16 := by
      have h1516 : ((16 / 15 : ℝ) ^ (8 : ℕ)) < (2 : ℝ) := by norm_num
      have hpow := Real.rpow_lt_rpow (by positivity) h1516 (by norm_num : (0 : ℝ) < 1 / 8)
      have hl : ((16 / 15 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 16 / 15 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hl] at hpow
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 15 / 16) (by norm_num; linarith)
    let r : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 16 := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1]
      have hnum : 1 - r ^ K ≤ 1 := by linarith [pow_nonneg hr_pos.le K]
      have hden : (1 / 16 : ℝ) ≤ 1 - r := by linarith
      calc
        (1 - r ^ K) / (1 - r) ≤ 1 / (1 - r) := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ 1 / (1 / 16) := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
        _ = 16 := by norm_num
    have hP₀_nn : 0 ≤ (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg P₀) _
    calc
      ∑ p ∈ S, (p : ℝ) ^ (-(9 / 8 : ℝ))
          ≤ ∑ k ∈ Finset.range K, (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) * r ^ k :=
            hsum1.trans (Finset.sum_le_sum fun k _ ↦ hblock k)
      _ = (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) * ∑ k ∈ Finset.range K, r ^ k := by rw [← Finset.mul_sum]
      _ ≤ (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) * 16 := mul_le_mul_of_nonneg_left hgeom hP₀_nn
      _ = 16 * (P₀ : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg P₀) _)

/-- Doubly non-dominant edge mass bound on a maximal bipartite GCD graph `G`: across all
primes `p ≥ 10 ^ 200` not in `G.primes`, edges with `v_p(v) ≠ k₀ p` and `v_p(w) ≠ k₀ p`
contribute at most `1 / 10` of `G.edgeMass`. -/
theorem badBoth_edgeMass_le (G : BipartiteGCDGraph) (δ₀ : ℝ)
    (hδ₀ : 0 ≤ δ₀) (hG : 0 < G.barrierQuality δ₀)
    (hmax : ∀ (p k l : ℕ) (hp : p.Prime) (hp_not : p ∉ G.primes), p ∈ G.primePool →
      (G.subGraphAt p k l hp hp_not).barrierQuality δ₀ < G.barrierQuality δ₀)
    (k₀ : ℕ → ℕ)
    (hk₀ : ∀ p ∈ (G.primePool \ G.primes).filter (fun p ↦ 10 ^ 200 ≤ p),
      1 - (∑ v ∈ G.leftVerts with padicValNat p v = k₀ p, G.weight v) / G.leftMass ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      1 - (∑ w ∈ G.rightVerts with padicValNat p w = k₀ p, G.weight w) / G.rightMass ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))) :
    let P_free := (G.primePool \ G.primes).filter (fun p ↦ 10 ^ 200 ≤ p)
    ∑ e ∈ G.edges.filter (fun e ↦ ∃ p ∈ P_free,
        padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p),
      G.weight e.1 * G.weight e.2 ≤ (1 / 10 : ℝ) * G.edgeMass := by
  classical
  intro P_free
  obtain ⟨hδ_gt, hLM_pos, hRM_pos⟩ := (G.barrierQuality_pos_iff δ₀).mp hG
  have hG_denom_pos : 0 < G.leftMass * G.rightMass := mul_pos hLM_pos hRM_pos
  have hδ_pos : 0 < G.edgeDensity := lt_of_le_of_lt (by linarith) hδ_gt
  have hEM_pos : 0 < G.edgeMass := by
    rw [← G.edgeDensity_mul_mass hLM_pos hRM_pos]
    exact mul_pos hδ_pos hG_denom_pos
  have hper_p : ∀ p ∈ P_free,
      ∑ e ∈ G.edges with padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p,
        G.weight e.1 * G.weight e.2 ≤
        (10 ^ 10 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) * G.edgeMass := fun p hp_in ↦ by
    have hp_sdiff := (Finset.mem_filter.mp hp_in).1
    have hp_10 : 10 ^ 200 ≤ p := (Finset.mem_filter.mp hp_in).2
    have hp_pool : p ∈ G.primePool := (Finset.mem_sdiff.mp hp_sdiff).1
    have hp_not : p ∉ G.primes := (Finset.mem_sdiff.mp hp_sdiff).2
    have hp : p.Prime := G.prime_of_mem_primePool hp_pool
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hconc := hk₀ p hp_in
    let α : ℕ → ℝ := fun k ↦
      (∑ v ∈ G.leftVerts with padicValNat p v = k, G.weight v) / G.leftMass
    let β : ℕ → ℝ := fun l ↦
      (∑ w ∈ G.rightVerts with padicValNat p w = l, G.weight w) / G.rightMass
    have hα_nn : ∀ k, 0 ≤ α k := fun k ↦
      div_nonneg (Finset.sum_nonneg fun v _ ↦ G.weight_nonneg v) hLM_pos.le
    have hβ_nn : ∀ l, 0 ≤ β l := fun l ↦
      div_nonneg (Finset.sum_nonneg fun w _ ↦ G.weight_nonneg w) hRM_pos.le
    let S_vals := G.leftVerts.image (padicValNat p) ∪ G.rightVerts.image (padicValNat p)
    have hα_sum : ∑ k ∈ S_vals, α k = 1 := by
      have hpart :
          ∑ k ∈ S_vals, ∑ v ∈ G.leftVerts with padicValNat p v = k, G.weight v = G.leftMass :=
        Finset.sum_fiberwise_of_maps_to (g := padicValNat p)
          (fun v hv ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)) G.weight
      dsimp only [α]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hpart, mul_inv_cancel₀ hLM_pos.ne']
    have hβ_sum : ∑ l ∈ S_vals, β l = 1 := by
      have hpart :
          ∑ l ∈ S_vals, ∑ w ∈ G.rightVerts with padicValNat p w = l, G.weight w = G.rightMass :=
        Finset.sum_fiberwise_of_maps_to (g := padicValNat p)
          (fun w hw ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)) G.weight
      dsimp only [β]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hpart, mul_inv_cancel₀ hRM_pos.ne']
    let S' := S_vals.erase (k₀ p)
    let ε : ℝ := (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))
    have hε_nn : 0 ≤ ε := by positivity
    have hα_S' : ∑ k ∈ S', α k ≤ ε := by
      have hsub : ∑ k ∈ S', α k ≤ 1 - α (k₀ p) := by
        by_cases hk : k₀ p ∈ S_vals
        · have := Finset.add_sum_erase S_vals α hk
          rw [hα_sum] at this
          linarith
        · have hnot : S' = S_vals := Finset.erase_eq_of_notMem hk
          have h0 : α (k₀ p) = 0 := by
            have hfilt : G.leftVerts.filter (fun v ↦ padicValNat p v = k₀ p) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro v hv
              exact hk (Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩))
            simp [α, hfilt]
          rw [hnot, hα_sum, h0, sub_zero]
      exact hsub.trans hconc.1
    have hβ_S' : ∑ l ∈ S', β l ≤ ε := by
      have hsub : ∑ l ∈ S', β l ≤ 1 - β (k₀ p) := by
        by_cases hk : k₀ p ∈ S_vals
        · have := Finset.add_sum_erase S_vals β hk
          rw [hβ_sum] at this
          linarith
        · have hnot : S' = S_vals := Finset.erase_eq_of_notMem hk
          have h0 : β (k₀ p) = 0 := by
            have hfilt : G.rightVerts.filter (fun w ↦ padicValNat p w = k₀ p) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              exact hk (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩))
            simp [β, hfilt]
          rw [hnot, hβ_sum, h0, sub_zero]
      exact hsub.trans hconc.2
    let M : ℝ := G.edgeDensity - δ₀ / 2
    have hM_pos : 0 < M := sub_pos.mpr hδ_gt
    have hM_le : M ≤ G.edgeDensity := by dsimp only [M]; linarith
    let t : ℕ → ℕ → ℝ := fun k l ↦
      max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) / M
    have ht_nn : ∀ k l, 0 ≤ t k l := fun k l ↦ div_nonneg (le_max_left _ _) hM_pos.le
    have hterm_rpow : ∀ k l,
        α k * β l * t k l ≤
          (α k * β l) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
      intro k l
      have hsub_lt := hmax p k l hp hp_not hp_pool
      have hsub_bq :
          (G.subGraphAt p k l hp hp_not).barrierQuality δ₀ =
            max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) ^ 4 *
              (α k * G.leftMass) * (β l * G.rightMass) *
              ((p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) * G.valDiffPenalty) := by
        have hLM_sub : (G.subGraphAt p k l hp hp_not).leftMass = α k * G.leftMass := by
          dsimp only [α]
          rw [BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.subGraphAt_leftVerts,
            BipartiteGCDGraph.subGraphAt_weight]
          exact (div_mul_cancel₀ _ hLM_pos.ne').symm
        have hRM_sub : (G.subGraphAt p k l hp hp_not).rightMass = β l * G.rightMass := by
          dsimp only [β]
          rw [BipartiteGCDGraph.rightMass_eq, BipartiteGCDGraph.subGraphAt_rightVerts,
            BipartiteGCDGraph.subGraphAt_weight]
          exact (div_mul_cancel₀ _ hRM_pos.ne').symm
        rw [BipartiteGCDGraph.barrierQuality_eq, hLM_sub, hRM_sub,
          G.valDiffPenalty_subGraphAt p k l hp hp_not]
      have hG_bq :
          G.barrierQuality δ₀ = M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty := by
        rw [BipartiteGCDGraph.barrierQuality_eq]
        simp [M, max_eq_right hM_pos.le]
      rw [hsub_bq, hG_bq] at hsub_lt
      have hden : 0 < M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty :=
        mul_pos (mul_pos (mul_pos (pow_pos hM_pos 4) hLM_pos) hRM_pos) G.valDiffPenalty_pos
      have ht_bound : t k l ^ 4 * α k * β l *
          (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) ≤ 1 := by
        have hdiv := (div_le_one hden).mpr hsub_lt.le
        have hLHS :
            t k l ^ 4 * α k * β l * (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) =
            (max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) ^ 4 *
              (α k * G.leftMass) * (β l * G.rightMass) *
              ((p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) * G.valDiffPenalty)) /
              (M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty) := by
          simp only [t, div_pow]
          field_simp [hM_pos.ne', hLM_pos.ne', hRM_pos.ne', G.valDiffPenalty_pos.ne']
        exact hLHS.symm ▸ hdiv
      by_cases hab0 : α k * β l = 0
      · have h0 : α k * β l * t k l = 0 := by rw [hab0, zero_mul]
        rw [h0, hab0, Real.zero_rpow (by norm_num), zero_mul]
      · have hab_pos : 0 < α k * β l :=
          lt_of_le_of_ne (mul_nonneg (hα_nn k) (hβ_nn l)) (Ne.symm hab0)
        have h4 : (α k * β l * t k l) ^ 4 ≤
            ((α k * β l) ^ (3 / 4 : ℝ) *
              (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|)) ^ 4 := by
          have hinv : (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) *
              (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) = 1 := by
            rw [← Real.rpow_add hp_pos]; simp
          calc (α k * β l * t k l) ^ 4
              = (α k * β l) ^ 3 * (t k l ^ 4 * α k * β l) * 1 := by ring
            _ = (α k * β l) ^ 3 * (t k l ^ 4 * α k * β l *
                  (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|)) *
                  (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
                rw [← hinv]; ring
            _ ≤ (α k * β l) ^ 3 * 1 * (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
                gcongr
            _ = ((α k * β l) ^ (3 / 4 : ℝ) *
                  (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|)) ^ 4 := by
                have hA : ((α k * β l) ^ (3 / 4 : ℝ)) ^ 4 = (α k * β l) ^ 3 := by
                  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hab_pos.le]; norm_num
                have hB : ((p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|)) ^ 4 =
                    (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
                  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]; ring_nf
                conv_rhs => rw [mul_pow, hA, hB]
                ring
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
    have hα_S'_up : ∀ k ∈ S', α k ≤ ε := fun k hk ↦
      (Finset.single_le_sum (fun i _ ↦ hα_nn i) hk).trans hα_S'
    have hβ_S'_up : ∀ l ∈ S', β l ≤ ε := fun l hl ↦
      (Finset.single_le_sum (fun i _ ↦ hβ_nn i) hl).trans hβ_S'
    have hdiag_S' : ∑ k ∈ S', α k * β k * t k k ≤ Real.sqrt ε * ε := by
      calc ∑ k ∈ S', α k * β k * t k k
          ≤ ∑ k ∈ S', (α k * β k) ^ (3 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            simpa using hterm_rpow k k
        _ = ∑ k ∈ S', (α k * β k) ^ (1 / 4 : ℝ) * Real.sqrt (α k * β k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.sqrt_eq_rpow,
              ← Real.rpow_add' (mul_nonneg (hα_nn k) (hβ_nn k)) (by norm_num)]
            congr 2; norm_num
        _ ≤ ∑ k ∈ S', Real.sqrt ε * Real.sqrt (α k * β k) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hsq : α k * β k ≤ ε ^ 2 := by
              calc α k * β k ≤ ε * ε := mul_le_mul (hα_S'_up k hk) (hβ_S'_up k hk) (hβ_nn k) hε_nn
                _ = ε ^ 2 := by ring
            calc (α k * β k) ^ (1 / 4 : ℝ)
                ≤ (ε ^ 2) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (mul_nonneg (hα_nn k) (hβ_nn k)) hsq (by norm_num)
              _ = Real.sqrt ε := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_nn]; norm_num
        _ = Real.sqrt ε * ∑ k ∈ S', Real.sqrt (α k * β k) := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt ε * (Real.sqrt (∑ k ∈ S', α k) * Real.sqrt (∑ k ∈ S', β k)) :=
            mul_le_mul_of_nonneg_left
              (sum_rpow_half_mul_le S' (fun k _ ↦ hα_nn k) (fun k _ ↦ hβ_nn k))
              (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ε * (Real.sqrt ε * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hα_S')
              (Real.sqrt_le_sqrt hβ_S') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
        _ = Real.sqrt ε * ε := by
            rw [← mul_assoc (Real.sqrt ε), Real.mul_self_sqrt hε_nn, mul_comm ε]
    have hp_rpow_le : (p : ℝ) ^ (-(3 / 16 : ℝ)) ≤ 1 / 4 := by
      have hp16 : (16 : ℝ) ^ (16 : ℕ) ≤ (p : ℝ) := by
        have : 16 ^ 16 ≤ 10 ^ 200 := by norm_num
        exact_mod_cast this.trans hp_10
      have h16 : ((16 : ℝ) ^ (16 : ℕ)) ^ (-(3 / 16 : ℝ)) ≤ 1 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (rpow_neg_le_of_le' (by positivity) hp16 (by norm_num)).trans h16
    have hoff_S' :
        ∑ k ∈ S', ∑ l ∈ S'.filter (fun l ↦ l ≠ k), α k * β l * t k l ≤ Real.sqrt ε * ε := by
      by_cases hS'ne : S'.Nonempty
      · let M_idx := S'.max' hS'ne
        have hsub_off := sum_offdiag_split_le S' M_idx (fun x hx ↦ Finset.le_max' S' x hx)
          (fun k l ↦ mul_nonneg (mul_nonneg (hα_nn k) (hβ_nn l)) (ht_nn k l))
        let r : ℝ := (p : ℝ) ^ (-(3 / 16 : ℝ))
        have hslice_up : ∀ d ∈ Finset.Icc 1 M_idx,
            (∑ k ∈ S'.filter (fun k ↦ k + d ∈ S'), α k * β (k + d) * t k (k + d)) ≤
              r ^ d * (Real.sqrt ε * ε) := fun d _ ↦ by
          have hsum_a : ∑ k ∈ S'.filter (fun k ↦ k + d ∈ S'), α k ≤ ε :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ hα_nn _)).trans hα_S'
          have hsum_b : ∑ k ∈ S'.filter (fun k ↦ k + d ∈ S'), β (k + d) ≤ ε := by
            calc _ = ∑ l ∈ (S'.filter (fun k ↦ k + d ∈ S')).image (fun k ↦ k + d), β l := by
                    rw [Finset.sum_image]; intro k₁ _ k₂ _ heq; dsimp only at heq; omega
              _ ≤ ∑ l ∈ S', β l := Finset.sum_le_sum_of_subset_of_nonneg
                    (fun l hl ↦ by
                      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
                      exact (Finset.mem_filter.mp hk).2)
                    (fun _ _ _ ↦ hβ_nn _)
              _ ≤ ε := hβ_S'
          refine sum_shift_slice_le (S'.filter (fun k ↦ k + d ∈ S'))
            (a := α) (b := fun k ↦ β (k + d)) (τ := fun k ↦ α k * β (k + d) * t k (k + d))
            (d := d) hp_pos hε_nn hα_nn (fun k ↦ hβ_nn (k + d)) hsum_a hsum_b
            (fun k hk ↦ by
              calc α k * β (k + d) ≤ ε * ε := mul_le_mul
                    (hα_S'_up k (Finset.mem_filter.mp hk).1)
                    (hβ_S'_up (k + d) (Finset.mem_filter.mp hk).2) (hβ_nn _) hε_nn
                _ = ε ^ 2 := by ring)
            fun k _ ↦ by
              have habs : |((k : ℝ) - ((k + d : ℕ) : ℝ))| = (d : ℝ) := by
                push_cast; rw [show (k : ℝ) - ((k : ℝ) + d) = -(d : ℝ) by ring, abs_neg,
                  abs_of_nonneg (Nat.cast_nonneg d)]
              simpa only [habs] using hterm_rpow k (k + d)
        have hslice_dn : ∀ d ∈ Finset.Icc 1 M_idx,
            (∑ l ∈ S'.filter (fun l ↦ l + d ∈ S'), α (l + d) * β l * t (l + d) l) ≤
              r ^ d * (Real.sqrt ε * ε) := fun d _ ↦ by
          have hsum_a : ∑ l ∈ S'.filter (fun l ↦ l + d ∈ S'), α (l + d) ≤ ε := by
            calc _ = ∑ k ∈ (S'.filter (fun l ↦ l + d ∈ S')).image (fun l ↦ l + d), α k := by
                    rw [Finset.sum_image]; intro l₁ _ l₂ _ heq; dsimp only at heq; omega
              _ ≤ ∑ k ∈ S', α k := Finset.sum_le_sum_of_subset_of_nonneg
                    (fun k hk ↦ by
                      obtain ⟨l, hl_in, hl_eq⟩ := Finset.mem_image.mp hk
                      exact hl_eq ▸ (Finset.mem_filter.mp hl_in).2)
                    (fun _ _ _ ↦ hα_nn _)
              _ ≤ ε := hα_S'
          have hsum_b : ∑ l ∈ S'.filter (fun l ↦ l + d ∈ S'), β l ≤ ε :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ hβ_nn _)).trans hβ_S'
          refine sum_shift_slice_le (S'.filter (fun l ↦ l + d ∈ S'))
            (a := fun l ↦ α (l + d)) (b := β) (τ := fun l ↦ α (l + d) * β l * t (l + d) l)
            (d := d) hp_pos hε_nn (fun l ↦ hα_nn (l + d)) hβ_nn hsum_a hsum_b
            (fun l hl ↦ by
              calc α (l + d) * β l ≤ ε * ε := mul_le_mul
                    (hα_S'_up (l + d) (Finset.mem_filter.mp hl).2)
                    (hβ_S'_up l (Finset.mem_filter.mp hl).1) (hβ_nn l) hε_nn
                _ = ε ^ 2 := by ring)
            fun l _ ↦ by
              have habs : |(((l + d : ℕ) : ℝ) - (l : ℝ))| = (d : ℝ) := by
                push_cast; rw [show ((l : ℝ) + d) - (l : ℝ) = (d : ℝ) by ring,
                  abs_of_nonneg (Nat.cast_nonneg d)]
              simpa only [habs] using hterm_rpow (l + d) l
        have hgeom : ∑ d ∈ Finset.Icc 1 M_idx, r ^ d ≤ 2 * r :=
          geom_tail_sum_le (by positivity) (by linarith only [hp_rpow_le]) _
            (fun d hd ↦ (Finset.mem_Icc.mp hd).1)
        calc _ ≤ (∑ d ∈ Finset.Icc 1 M_idx, r ^ d * (Real.sqrt ε * ε)) +
                (∑ d ∈ Finset.Icc 1 M_idx, r ^ d * (Real.sqrt ε * ε)) :=
                hsub_off.trans
                  (add_le_add (Finset.sum_le_sum hslice_up) (Finset.sum_le_sum hslice_dn))
          _ = 2 * (∑ d ∈ Finset.Icc 1 M_idx, r ^ d) * (Real.sqrt ε * ε) := by
                rw [← Finset.sum_mul]; ring
          _ ≤ 2 * (2 * r) * (Real.sqrt ε * ε) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by norm_num))
                  (mul_nonneg (Real.sqrt_nonneg _) hε_nn)
          _ ≤ Real.sqrt ε * ε := by
                have h4r : 2 * (2 * r) ≤ 1 := by linarith only [hp_rpow_le]
                exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hε_nn) h4r
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS'ne, Finset.sum_empty]
        exact mul_nonneg (Real.sqrt_nonneg _) hε_nn
    have ht_sum_S' : ∑ k ∈ S', ∑ l ∈ S', α k * β l * t k l ≤ 2 * Real.sqrt ε * ε := by
      have hsplit : (∑ k ∈ S', ∑ l ∈ S', α k * β l * t k l) =
          (∑ k ∈ S', α k * β k * t k k) +
          (∑ k ∈ S', ∑ l ∈ S'.filter (fun l ↦ l ≠ k), α k * β l * t k l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_erase_add S' (fun l ↦ α k * β l * t k l) hk, add_comm]
        congr 1
        refine Finset.sum_congr
          (by ext l; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]) fun _ _ ↦ rfl
      rw [hsplit]
      linarith [hdiag_S', hoff_S']
    have hedge_sum_S' :
        (∑ e ∈ G.edges with padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p,
          G.weight e.1 * G.weight e.2) =
          ∑ k ∈ S', ∑ l ∈ S', (G.subGraphAt p k l hp hp_not).edgeMass := by
      let Ebad := G.edges.filter (fun e ↦ padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p)
      have hbij : Ebad = S'.biUnion (fun k ↦ S'.biUnion (fun l ↦
          (G.subGraphAt p k l hp hp_not).edges)) := by
        ext ⟨v, w⟩
        simp only [Ebad, S', Finset.mem_biUnion, BipartiteGCDGraph.subGraphAt_edges,
          Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hvw, hv_ne, hw_ne⟩
          have hmem := G.edges_mem ⟨v, w⟩ hvw
          exact ⟨padicValNat p v, ⟨hv_ne, Finset.mem_union_left _
              (Finset.mem_image_of_mem _ hmem.1)⟩,
            padicValNat p w, ⟨hw_ne, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hmem.2)⟩,
            hvw, rfl, rfl⟩
        · rintro ⟨k, ⟨hk_ne, _⟩, l, ⟨hl_ne, _⟩, hvw, hvk, hwl⟩
          exact ⟨hvw, hvk ▸ hk_ne, hwl ▸ hl_ne⟩
      have hdisj1 : (S' : Set ℕ).PairwiseDisjoint (fun k ↦ S'.biUnion (fun l ↦
          (G.subGraphAt p k l hp hp_not).edges)) := by
        intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨v, w⟩ h1 h2 ↦ ?_
        simp only [Finset.mem_biUnion, BipartiteGCDGraph.subGraphAt_edges,
          Finset.mem_filter] at h1 h2
        obtain ⟨_, _, _, hk₁, _⟩ := h1
        obtain ⟨_, _, _, hk₂, _⟩ := h2
        exact hne (hk₁.symm.trans hk₂)
      have hdisj2 : ∀ k ∈ S', (S' : Set ℕ).PairwiseDisjoint (fun l ↦
          (G.subGraphAt p k l hp hp_not).edges) := by
        intro k _ l₁ _ l₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨v, w⟩ h1 h2 ↦ ?_
        simp only [BipartiteGCDGraph.subGraphAt_edges, Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.symm.trans h2.2.2)
      change ∑ e ∈ Ebad, G.weight e.1 * G.weight e.2 = _
      rw [hbij, Finset.sum_biUnion hdisj1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_biUnion (hdisj2 k hk)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [BipartiteGCDGraph.edgeMass_eq, BipartiteGCDGraph.subGraphAt_weight]
    have hsub_em : ∀ k l,
        (G.subGraphAt p k l hp hp_not).edgeMass ≤
          (G.leftMass * G.rightMass) * (α k * β l * (δ₀ / 2 + M * t k l)) := fun k l ↦ by
      let H := G.subGraphAt p k l hp hp_not
      have hL0 : H.leftMass = α k * G.leftMass := by
        dsimp only [H, α]
        rw [BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.subGraphAt_leftVerts,
          BipartiteGCDGraph.subGraphAt_weight]
        exact (div_mul_cancel₀ _ hLM_pos.ne').symm
      have hR0 : H.rightMass = β l * G.rightMass := by
        dsimp only [H, β]
        rw [BipartiteGCDGraph.rightMass_eq, BipartiteGCDGraph.subGraphAt_rightVerts,
          BipartiteGCDGraph.subGraphAt_weight]
        exact (div_mul_cancel₀ _ hRM_pos.ne').symm
      have hH_ed : H.edgeDensity ≤ δ₀ / 2 + M * t k l := by
        have hmax_le : H.edgeDensity - δ₀ / 2 ≤ max 0 (H.edgeDensity - δ₀ / 2) := le_max_right _ _
        have hMt : M * t k l = max 0 (H.edgeDensity - δ₀ / 2) := by
          dsimp only [t]
          exact mul_div_cancel₀ _ hM_pos.ne'
        linarith
      calc H.edgeMass
          ≤ H.edgeDensity * (H.leftMass * H.rightMass) := by
            rcases eq_or_lt_of_le (mul_nonneg H.leftMass_nonneg H.rightMass_nonneg) with h0 | hpos
            · have hEM0 := H.edgeMass_le_leftMass_mul_rightMass
              rw [← h0] at hEM0 ⊢
              rw [mul_zero]
              exact hEM0
            · exact (H.edgeDensity_mul_mass (by
                by_contra hle
                have := le_antisymm (not_lt.mp hle) H.leftMass_nonneg
                rw [this, zero_mul] at hpos; exact hpos.false)
                (by
                by_contra hle
                have := le_antisymm (not_lt.mp hle) H.rightMass_nonneg
                rw [this, mul_zero] at hpos; exact hpos.false)).symm.le
        _ ≤ (δ₀ / 2 + M * t k l) * (H.leftMass * H.rightMass) :=
            mul_le_mul_of_nonneg_right hH_ed (mul_nonneg H.leftMass_nonneg H.rightMass_nonneg)
        _ = (G.leftMass * G.rightMass) * (α k * β l * (δ₀ / 2 + M * t k l)) := by
            rw [hL0, hR0]; ring
    have hsum_dens :
        ∑ k ∈ S', ∑ l ∈ S', α k * β l * (δ₀ / 2 + M * t k l) ≤
          G.edgeDensity * (10 ^ 10 * (p : ℝ) ^ (-(9 / 8 : ℝ))) := by
      have h1 : (∑ k ∈ S', ∑ l ∈ S', α k * β l * (δ₀ / 2 + M * t k l)) =
          (δ₀ / 2) * ((∑ k ∈ S', α k) * (∑ l ∈ S', β l)) +
            M * ∑ k ∈ S', ∑ l ∈ S', α k * β l * t k l := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hε_sq : ε ^ 2 ≤ (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
        have hp_38 : (32768 : ℝ) ^ 2 * (p : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 := by
          have hp_ge : (10 : ℝ) ^ (200 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hp_10
          have hmono := rpow_neg_le_of_le' (by positivity) hp_ge (by norm_num : (0 : ℝ) ≤ 3 / 8)
          have heq : ((10 : ℝ) ^ (200 : ℕ)) ^ (-(3 / 8 : ℝ)) = (10 : ℝ) ^ (-75 : ℝ) := by
            rw [← Real.rpow_natCast (10 : ℝ) 200, ← Real.rpow_mul (by norm_num)]; norm_num
          have h10 : (10 : ℝ) ^ (-75 : ℝ) ≤ 1 / 32768 ^ 2 := by
            rw [show (-75 : ℝ) = ((-75 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            norm_num
          have := hmono.trans (heq ▸ h10)
          nlinarith
        have hpow_eq : ε ^ 2 = ((32768 : ℝ) ^ 2 * (p : ℝ) ^ (-(3 / 8 : ℝ))) *
            (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
          dsimp only [ε]
          rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-(3 / 4 : ℝ))) 2,
            ← Real.rpow_mul hp_pos.le]
          have hadd : (p : ℝ) ^ (-(3 / 8 : ℝ)) * (p : ℝ) ^ (-(9 / 8 : ℝ)) =
              (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hp_pos]; norm_num
          calc (32768 : ℝ) ^ 2 * (p : ℝ) ^ (-(3 / 4 : ℝ) * 2)
              = (32768 : ℝ) ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
            _ = _ := by rw [← hadd]; ring
        rw [hpow_eq]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) hp_38
      have h2ε : 2 * Real.sqrt ε * ε ≤ (10 ^ 10 - 1 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
        have hsqrt_ε : Real.sqrt ε * ε = (32768 : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
          dsimp only [ε]
          rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hp_pos.le _),
            ← Real.rpow_mul hp_pos.le]
          calc ((32768 : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ) * (1 / 2 : ℝ))) *
                ((32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)))
              = ((32768 : ℝ) ^ (1 / 2 : ℝ) * (32768 : ℝ) ^ (1 : ℝ)) *
                  ((p : ℝ) ^ (-(3 / 8 : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ))) := by
                rw [Real.rpow_one, show -(3 / 4 : ℝ) * (1 / 2 : ℝ) = -(3 / 8 : ℝ) by norm_num]
                ring
            _ = (32768 : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 32768), ← Real.rpow_add hp_pos]
                norm_num
        have h32768 : 2 * (32768 : ℝ) ^ (3 / 2 : ℝ) ≤ (10 ^ 10 - 1 : ℝ) := by
          have h1 : (32768 : ℝ) ^ (3 / 2 : ℝ) ≤ (32768 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
          linarith
        calc 2 * Real.sqrt ε * ε
            = 2 * (Real.sqrt ε * ε) := by ring
          _ = 2 * (32768 : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) := by rw [hsqrt_ε]; ring
          _ ≤ (10 ^ 10 - 1 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h32768 (Real.rpow_nonneg hp_pos.le _)
      have hprod_S' : (∑ k ∈ S', α k) * (∑ l ∈ S', β l) ≤ ε ^ 2 := by
        rw [sq]
        exact mul_le_mul hα_S' hβ_S' (Finset.sum_nonneg fun _ _ ↦ hβ_nn _) hε_nn
      calc ∑ k ∈ S', ∑ l ∈ S', α k * β l * (δ₀ / 2 + M * t k l)
          = (δ₀ / 2) * ((∑ k ∈ S', α k) * (∑ l ∈ S', β l)) +
              M * ∑ k ∈ S', ∑ l ∈ S', α k * β l * t k l := h1
        _ ≤ G.edgeDensity * ε ^ 2 + G.edgeDensity * (2 * Real.sqrt ε * ε) :=
            add_le_add (mul_le_mul hδ_gt.le hprod_S'
                (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hα_nn _)
                  (Finset.sum_nonneg fun _ _ ↦ hβ_nn _)) hδ_pos.le)
              (mul_le_mul hM_le ht_sum_S' (Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (hα_nn _) (hβ_nn _))
                  (ht_nn _ _)) hδ_pos.le)
        _ ≤ G.edgeDensity * (p : ℝ) ^ (-(9 / 8 : ℝ)) +
              G.edgeDensity * ((10 ^ 10 - 1 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left hε_sq hδ_pos.le)
              (mul_le_mul_of_nonneg_left h2ε hδ_pos.le)
        _ = G.edgeDensity * (10 ^ 10 * (p : ℝ) ^ (-(9 / 8 : ℝ))) := by ring
    calc ∑ e ∈ G.edges with padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p,
            G.weight e.1 * G.weight e.2
        = ∑ k ∈ S', ∑ l ∈ S', (G.subGraphAt p k l hp hp_not).edgeMass := hedge_sum_S'
      _ ≤ ∑ k ∈ S', ∑ l ∈ S',
            (G.leftMass * G.rightMass) * (α k * β l * (δ₀ / 2 + M * t k l)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hsub_em k l
      _ = (G.leftMass * G.rightMass) *
            ∑ k ∈ S', ∑ l ∈ S', α k * β l * (δ₀ / 2 + M * t k l) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (G.leftMass * G.rightMass) * (G.edgeDensity * (10 ^ 10 * (p : ℝ) ^ (-(9 / 8 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_dens hG_denom_pos.le
      _ = (10 ^ 10 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) * G.edgeMass := by
          rw [← G.edgeDensity_mul_mass hLM_pos hRM_pos]; ring
  have hcov :
      G.edges.filter (fun e ↦ ∃ p ∈ P_free,
          padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p) ⊆
        P_free.biUnion (fun p ↦
          G.edges.filter (fun e ↦ padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p)) := by
    intro e he
    obtain ⟨heG, p, hp, h1, h2⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨heG, h1, h2⟩⟩
  have h98 := sum_rpow_neg_nine_eighths_le P_free (by norm_num : 1 ≤ 10 ^ 200)
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hconst : (10 ^ 10 : ℝ) * (16 * ((10 ^ 200 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) ≤ 1 / 10 := by
    have heq : ((10 ^ 200 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = (10 : ℝ) ^ (-25 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) 200,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [heq, show (-25 : ℝ) = ((-25 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  calc ∑ e ∈ G.edges.filter (fun e ↦ ∃ p ∈ P_free,
          padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p),
          G.weight e.1 * G.weight e.2
      ≤ ∑ e ∈ P_free.biUnion (fun p ↦
          G.edges.filter (fun e ↦ padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p)),
          G.weight e.1 * G.weight e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun e _ _ ↦
          mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)
    _ ≤ ∑ p ∈ P_free, ∑ e ∈ G.edges with padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p,
          G.weight e.1 * G.weight e.2 :=
        sum_biUnion_le_of_nonneg' _ _ _ fun _ _ e _ ↦
          mul_nonneg (G.weight_nonneg e.1) (G.weight_nonneg e.2)
    _ ≤ ∑ p ∈ P_free, (10 ^ 10 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) * G.edgeMass :=
        Finset.sum_le_sum hper_p
    _ = (10 ^ 10 : ℝ) * G.edgeMass * ∑ p ∈ P_free, (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (10 ^ 10 : ℝ) * G.edgeMass * (16 * ((10 ^ 200 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left h98 (by positivity)
    _ = ((10 ^ 10 : ℝ) * (16 * ((10 ^ 200 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)))) * G.edgeMass := by ring
    _ ≤ (1 / 10 : ℝ) * G.edgeMass := mul_le_mul_of_nonneg_right hconst hEM_pos.le

/-! ### Section 3: Small-Prime Inductive Valuation Splitting -/

/-- Recursive small-prime valuation splitting over a list `ps` of primes, yielding leaf tuples
`(V_L, W_L, f_L, f_R)` with fixed `p`-adic valuations `f_L p` on `V_L` and `f_R p` on `W_L`
for every `p ∈ ps`. -/
@[expose] noncomputable def tinyLeaves (V W : Finset ℕ) : List ℕ →
    List (Finset ℕ × Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ))
  | [] => [(V, W, fun _ ↦ 0, fun _ ↦ 0)]
  | p :: ps =>
      (V.image (padicValNat p)).toList.flatMap fun a ↦
        (W.image (padicValNat p)).toList.flatMap fun b ↦
          (tinyLeaves (V.filter (fun v ↦ padicValNat p v = a))
            (W.filter (fun w ↦ padicValNat p w = b)) ps).map fun L ↦
              (L.1, L.2.1, Function.update L.2.2.1 p a, Function.update L.2.2.2 p b)

lemma tinyLeaves_subset {V W : Finset ℕ} {ps : List ℕ}
    {L : Finset ℕ × Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ)} (hL : L ∈ tinyLeaves V W ps) :
    L.1 ⊆ V ∧ L.2.1 ⊆ W := by
  induction ps generalizing V W L with
  | nil =>
    simp only [tinyLeaves, List.mem_singleton] at hL
    subst hL
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | cons p ps ih =>
    simp only [tinyLeaves, List.mem_flatMap, List.mem_map] at hL
    obtain ⟨a, _, b, _, L', hL', rfl⟩ := hL
    obtain ⟨h1, h2⟩ := ih hL'
    exact ⟨h1.trans (Finset.filter_subset _ _), h2.trans (Finset.filter_subset _ _)⟩

lemma tinyLeaves_mem_exists {V W : Finset ℕ} {ps : List ℕ}
    {v w : ℕ} (hv : v ∈ V) (hw : w ∈ W) :
    ∃ L ∈ tinyLeaves V W ps, v ∈ L.1 ∧ w ∈ L.2.1 := by
  induction ps generalizing V W with
  | nil =>
    exact ⟨(V, W, fun _ ↦ 0, fun _ ↦ 0), by simp [tinyLeaves], hv, hw⟩
  | cons p ps ih =>
    let a := padicValNat p v
    let b := padicValNat p w
    have hv' : v ∈ V.filter (fun x ↦ padicValNat p x = a) := Finset.mem_filter.mpr ⟨hv, rfl⟩
    have hw' : w ∈ W.filter (fun y ↦ padicValNat p y = b) := Finset.mem_filter.mpr ⟨hw, rfl⟩
    obtain ⟨L', hL', hvL', hwL'⟩ := ih hv' hw'
    refine ⟨(L'.1, L'.2.1, Function.update L'.2.2.1 p a, Function.update L'.2.2.2 p b), ?_,
      hvL', hwL'⟩
    simp only [tinyLeaves, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_image]
    exact ⟨a, ⟨v, hv, rfl⟩, b, ⟨w, hw, rfl⟩, L', hL', rfl⟩

lemma tinyLeaves_val_const {V W : Finset ℕ} {ps : List ℕ}
    {L : Finset ℕ × Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ)} (hL : L ∈ tinyLeaves V W ps) :
    (∀ q ∈ ps, (∀ v ∈ L.1, padicValNat q v = L.2.2.1 q) ∧
      (∀ w ∈ L.2.1, padicValNat q w = L.2.2.2 q)) ∧
    (∀ q ∉ ps, L.2.2.1 q = 0 ∧ L.2.2.2 q = 0) := by
  induction ps generalizing V W L with
  | nil =>
    simp only [tinyLeaves, List.mem_singleton] at hL
    subst hL
    exact ⟨fun _ h ↦ absurd h (List.not_mem_nil), fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | cons p ps ih =>
    simp only [tinyLeaves, List.mem_flatMap, List.mem_map] at hL
    obtain ⟨a, _, b, _, L', hL', rfl⟩ := hL
    obtain ⟨hsub1, hsub2⟩ := tinyLeaves_subset hL'
    obtain ⟨hconst', hzero'⟩ := ih hL'
    dsimp only
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · constructor
        · intro v hv
          rw [Function.update_self]
          exact (Finset.mem_filter.mp (hsub1 hv)).2
        · intro w hw
          rw [Function.update_self]
          exact (Finset.mem_filter.mp (hsub2 hw)).2
      · by_cases hqp : q = p
        · subst hqp
          constructor
          · intro v hv; rw [Function.update_self]; exact (Finset.mem_filter.mp (hsub1 hv)).2
          · intro w hw; rw [Function.update_self]; exact (Finset.mem_filter.mp (hsub2 hw)).2
        · rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
          exact hconst' q hq'
    · intro q hq
      have hqp : q ≠ p := fun h ↦ hq (h ▸ List.mem_cons_self)
      have hq' : q ∉ ps := fun h ↦ hq (List.mem_cons_of_mem p h)
      rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
      exact hzero' q hq'

/-- Inductive small-prime $\ell^{3/5}$ tree-compression inequality over `tinyLeaves V W ps`. -/
theorem tinyLeaves_rpow_sum_le (V W : Finset ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hps : ∀ p ∈ ps, 2 ≤ p) {μ ν : ℕ → ℝ} (hμ : ∀ v ∈ V, 0 ≤ μ v) (hν : ∀ w ∈ W, 0 ≤ ν w) :
    ((tinyLeaves V W ps).map fun L ↦
      (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
        ∏ p ∈ ps.toFinset, (p : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 p : ℝ) - (L.2.2.2 p : ℝ))|)).sum ≤
      (∏ p ∈ ps.toFinset, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ)))) *
        ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ)) := by
  induction ps generalizing V W with
  | nil =>
    simp [tinyLeaves]
  | cons p ps ih =>
    have hp_not : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hps_nd : ps.Nodup := (List.nodup_cons.mp hnd).2
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 2 ≤ q := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    have htoF : (p :: ps).toFinset = insert p ps.toFinset := List.toFinset_cons
    have hp_notF : p ∉ ps.toFinset := by simpa using hp_not
    let Va : ℕ → Finset ℕ := fun a ↦ V.filter (fun v ↦ padicValNat p v = a)
    let Wb : ℕ → Finset ℕ := fun b ↦ W.filter (fun w ↦ padicValNat p w = b)
    let A := V.image (padicValNat p)
    let B := W.image (padicValNat p)
    let x : ℕ → ℝ := fun a ↦ ∑ v ∈ Va a, μ v
    let y : ℕ → ℝ := fun b ↦ ∑ w ∈ Wb b, ν w
    have hx_nn : ∀ a ∈ A, 0 ≤ x a := fun a _ ↦
      Finset.sum_nonneg fun v hv ↦ hμ v (Finset.filter_subset _ _ hv)
    have hy_nn : ∀ b ∈ B, 0 ≤ y b := fun b _ ↦
      Finset.sum_nonneg fun w hw ↦ hν w (Finset.filter_subset _ _ hw)
    have hx_sum : ∑ a ∈ A, x a = ∑ v ∈ V, μ v :=
      Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem _ hv) μ
    have hy_sum : ∑ b ∈ B, y b = ∑ w ∈ W, ν w :=
      Finset.sum_fiberwise_of_maps_to (fun w hw ↦ Finset.mem_image_of_mem _ hw) ν
    have hC_nn : 0 ≤ ∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ))) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have hterm_ab : ∀ a ∈ A, ∀ b ∈ B,
        ((tinyLeaves (Va a) (Wb b) ps).map fun L ↦
          (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
            ∏ q ∈ (p :: ps).toFinset, (q : ℝ) ^ (-(7 / 20 : ℝ) *
              |((Function.update L.2.2.1 p a q : ℝ) - (Function.update L.2.2.2 p b q : ℝ))|)).sum ≤
          (∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
            ((x a * y b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) := by
      intro a _ b _
      have hih := ih (Va a) (Wb b) hps_nd hps' (fun v hv ↦ hμ v (Finset.filter_subset _ _ hv))
        (fun w hw ↦ hν w (Finset.filter_subset _ _ hw))
      have hp_fac : (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) =
          (p : ℝ) ^ (-(7 / 20 : ℝ) * |((a : ℝ) - (b : ℝ))|) := by
        congr 2; push_cast; rfl
      have hmap_eq :
          ((tinyLeaves (Va a) (Wb b) ps).map fun L ↦
            (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
              ∏ q ∈ (p :: ps).toFinset, (q : ℝ) ^ (-(7 / 20 : ℝ) *
                |((Function.update L.2.2.1 p a q : ℝ) - (Function.update L.2.2.2 p b q : ℝ))|)) =
          ((tinyLeaves (Va a) (Wb b) ps).map fun L ↦
            ((∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
              ∏ q ∈ ps.toFinset,
                (q : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 q : ℝ) - (L.2.2.2 q : ℝ))|)) *
              (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) := by
        refine List.map_congr_left fun L _ ↦ ?_
        rw [htoF, Finset.prod_insert hp_notF, Function.update_self, Function.update_self, ← hp_fac]
        have hprod_ps :
            ∏ q ∈ ps.toFinset, (q : ℝ) ^ (-(7 / 20 : ℝ) *
              |((Function.update L.2.2.1 p a q : ℝ) - (Function.update L.2.2.2 p b q : ℝ))|) =
            ∏ q ∈ ps.toFinset, (q : ℝ) ^ (-(7 / 20 : ℝ) *
              |((L.2.2.1 q : ℝ) - (L.2.2.2 q : ℝ))|) := by
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqp : q ≠ p := fun h ↦ hp_notF (h ▸ hq)
          rw [Function.update_of_ne hqp, Function.update_of_ne hqp]
        rw [hprod_ps]
        ring
      rw [hmap_eq, List.sum_map_mul_right]
      have hp_nn : 0 ≤ (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) :=
        Real.rpow_nonneg (Nat.cast_nonneg p) _
      calc _ ≤ ((∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
                ((x a) ^ (3 / 5 : ℝ) * (y b) ^ (3 / 5 : ℝ))) *
              (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) :=
            mul_le_mul_of_nonneg_right hih hp_nn
        _ = (∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
              ((x a * y b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) := by
            rw [Real.mul_rpow (hx_nn a ‹_›) (hy_nn b ‹_›)]; ring
    have htiny := single_prime_split_tiny_bound hp2 A B hx_nn hy_nn
    have hflatMap_sum : ∀ (l : List ℕ) (f : ℕ → List ℝ),
        (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons hd tl ih_l => simp [List.flatMap_cons, List.sum_append, ih_l]
    have hmap_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (s.toList.map f).sum = ∑ x ∈ s, f x := by
      intro s f
      have h : s.toList.toFinset = s := by ext; simp
      rw [← List.sum_toFinset f s.nodup_toList, h]
    have hflat :
        ((tinyLeaves V W (p :: ps)).map fun L ↦
          (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
            ∏ q ∈ (p :: ps).toFinset,
              (q : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 q : ℝ) - (L.2.2.2 q : ℝ))|)).sum =
        ∑ a ∈ A, ∑ b ∈ B,
          ((tinyLeaves (Va a) (Wb b) ps).map fun L ↦
            (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
              ∏ q ∈ (p :: ps).toFinset, (q : ℝ) ^ (-(7 / 20 : ℝ) *
                |((Function.update L.2.2.1 p a q : ℝ) -
                  (Function.update L.2.2.2 p b q : ℝ))|)).sum := by
      simp only [tinyLeaves, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hflatMap_sum A.toList, hmap_sum A]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hflatMap_sum B.toList, hmap_sum B]
    rw [hflat]
    calc ∑ a ∈ A, ∑ b ∈ B,
          ((tinyLeaves (Va a) (Wb b) ps).map fun L ↦
            (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, ν w) ^ (3 / 5 : ℝ) *
              ∏ q ∈ (p :: ps).toFinset, (q : ℝ) ^ (-(7 / 20 : ℝ) *
                |((Function.update L.2.2.1 p a q : ℝ) - (Function.update L.2.2.2 p b q : ℝ))|)).sum
        ≤ ∑ a ∈ A, ∑ b ∈ B, (∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
            ((x a * y b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) :=
          Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm_ab a ha b hb
      _ = (∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
            ∑ a ∈ A, ∑ b ∈ B, (x a * y b) ^ (3 / 5 : ℝ) *
              (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (∏ q ∈ ps.toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
            ((1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) *
              ((∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left htiny hC_nn
      _ = (∏ q ∈ (p :: ps).toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
            ((∑ v ∈ V, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W, ν w) ^ (3 / 5 : ℝ)) := by
          rw [htoF, Finset.prod_insert hp_notF, hx_sum, hy_sum]; ring

/-! ### Section 4: Non-Degenerate Witness -/

section Witnesses

example : kmTailScore {2} (fun _ ↦ 0) 1 = 0 := by
  have h2 : padicValNat 2 1 = 0 :=
    padicValNat_eq_zero_of_not_mem_primeFactors Nat.prime_two le_rfl (by simp)
  rw [kmTailScore_eq, Finset.sum_filter, Finset.sum_singleton]
  simp [h2]

example : ∃ p : ℕ, p.Prime ∧ 10 ^ 200 ≤ p ∧
    ∑ _v ∈ ({2, 3} : Finset ℕ) with (1 : ℝ) / 4 < kmTailScore {p} (fun _ ↦ 0) _v, (1 : ℝ) ≤
      ((2097152 : ℝ) / 1) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * ∑ _v ∈ ({2, 3} : Finset ℕ), (1 : ℝ) := by
  obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (10 ^ 200)
  refine ⟨p, hp_pr, hp_ge, badTailVerts_mass_le {2, 3} (fun _ _ ↦ zero_le_one) {p}
    (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact ⟨hp_pr, hp_ge⟩) (fun _ ↦ 0)
    (fun q hq ↦ ?_) zero_lt_one (by exact_mod_cast (by norm_num : 2 ≤ 10 ^ 200).trans hp_ge) ?_⟩
  · rw [Finset.mem_singleton.mp hq]
    have hfilt : ({2, 3} : Finset ℕ).filter (fun v ↦ padicValNat p v ≠ 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hv23, hne⟩ := Finset.mem_filter.mp hv
      have hv_pos : 0 < v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv23
        rcases hv23 with rfl | rfl <;> omega
      have hv_lt : v < p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv23
        rcases hv23 with rfl | rfl <;> omega
      exact hne (by
        simpa [padicValNat] using
          multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hv_pos hv_lt))
    rw [hfilt, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg p) _))
      (Finset.sum_nonneg fun _ _ ↦ zero_le_one)
  · have hfilt : ({p} : Finset ℕ).filter (fun q : ℕ ↦ (q : ℝ) < (p : ℝ)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      rw [Finset.mem_singleton.mp hq1] at hq2
      exact lt_irrefl _ hq2
    rw [hfilt, Finset.sum_empty]; norm_num

example : ((tinyLeaves ({2, 3} : Finset ℕ) ({2, 3} : Finset ℕ) [2, 3]).map fun L ↦
    (∑ _v ∈ L.1, (1 : ℝ)) ^ (3 / 5 : ℝ) * (∑ _w ∈ L.2.1, (1 : ℝ)) ^ (3 / 5 : ℝ) *
      ∏ q ∈ ([2, 3] : List ℕ).toFinset,
        (q : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 q : ℝ) - (L.2.2.2 q : ℝ))|)).sum ≤
    (∏ q ∈ ([2, 3] : List ℕ).toFinset, (1 + 10 * (q : ℝ) ^ (-(7 / 20 : ℝ)))) *
      ((∑ _v ∈ ({2, 3} : Finset ℕ), (1 : ℝ)) ^ (3 / 5 : ℝ) *
       (∑ _w ∈ ({2, 3} : Finset ℕ), (1 : ℝ)) ^ (3 / 5 : ℝ)) :=
  tinyLeaves_rpow_sum_le {2, 3} {2, 3} [2, 3] (by decide)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> norm_num)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)

example : ∃ G : BipartiteGCDGraph, 0 < G.barrierQuality 0 ∧
    let P_free := (G.primePool \ G.primes).filter (fun p ↦ 10 ^ 200 ≤ p)
    ∑ e ∈ G.edges.filter (fun e ↦ ∃ p ∈ P_free,
        padicValNat p e.1 ≠ 0 ∧ padicValNat p e.2 ≠ 0),
      G.weight e.1 * G.weight e.2 ≤ (1 / 10 : ℝ) * G.edgeMass := by
  let G₀ := mkGCDGraph (fun _ ↦ 1) (fun _ ↦ zero_le_one) {2, 3} {2, 3}
    (by decide) (by decide) {(2, 2), (3, 3)} (by decide)
  have hG₀_pos : 0 < G₀.barrierQuality 0 := by
    rw [BipartiteGCDGraph.barrierQuality_eq, BipartiteGCDGraph.edgeDensity_eq,
      BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.rightMass_eq,
      BipartiteGCDGraph.edgeMass_eq, valDiffPenalty_mkGCDGraph]
    simp [G₀]
  obtain ⟨G, hG_sub, _, _, hG_pos, hmax⟩ := exists_maximal_barrierQuality_subgraph G₀ 0 hG₀_pos
  refine ⟨G, hG_pos, badBoth_edgeMass_le G 0 le_rfl hG_pos hmax (fun _ ↦ 0) fun p hp ↦ ?_⟩
  have hp_10 := (Finset.mem_filter.mp hp).2
  have hle : ∀ u ∈ G.leftVerts ∪ G.rightVerts, u ≤ 3 := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with huL | huR
    · have hu0 := hG_sub.2.1 huL
      simp only [G₀, mkGCDGraph_leftVerts, Finset.mem_insert, Finset.mem_singleton] at hu0
      rcases hu0 with rfl | rfl <;> norm_num
    · have hu0 := hG_sub.2.2.1 huR
      simp only [G₀, mkGCDGraph_rightVerts, Finset.mem_insert, Finset.mem_singleton] at hu0
      rcases hu0 with rfl | rfl <;> norm_num
  have hL : ∑ v ∈ G.leftVerts with padicValNat p v = 0, G.weight v = G.leftMass := by
    rw [BipartiteGCDGraph.leftMass_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvlt : v < p := (hle v (Finset.mem_union_left _ hv)).trans_lt (by omega)
    simp [padicValNat,
      multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (G.left_pos v hv) hvlt)]
  have hR : ∑ w ∈ G.rightVerts with padicValNat p w = 0, G.weight w = G.rightMass := by
    rw [BipartiteGCDGraph.rightMass_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwlt : w < p := (hle w (Finset.mem_union_right _ hw)).trans_lt (by omega)
    simp [padicValNat,
      multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (G.right_pos w hw) hwlt)]
  obtain ⟨_, hLM, hRM⟩ := (G.barrierQuality_pos_iff 0).mp hG_pos
  rw [hL, hR, div_self hLM.ne', div_self hRM.ne', sub_self]
  exact ⟨by positivity, by positivity⟩

end Witnesses

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
