module

public import CslibFrontier.Logics.Propositional.DNF
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.MonotoneDNFOps

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PaperLib.Computability.QueryComplexity.FrequencyDualTruncation
import PaperLib.Computability.QueryComplexity.FrequencySymmetrization
import PaperLib.Computability.QueryComplexity.SurjectivityLower
import PaperLib.Computability.QueryComplexity.ThresholdGridDual

/-!
# Single-Stage Approximate Degree Boosting for Monotone DNFs

This module implements the single-stage approximate degree boosting step from Sherstov's lower
bound for polynomial-size, constant-width DNF formulas at large error, combining the block
threshold-$3$ dual, both-sided Sherstov reweighting, high-weight truncation, base-$B$ unary
frequency symmetrization, and LP strong duality.

## Main definitions

* `PaperLib.QueryComplexity.boostBlockLen`, `boostWeightCutoff`, `boostBase`, `boostDim`:
  explicit parameters of one DNF boosting step.

## Main results

* `PaperLib.QueryComplexity.sherstov_dnf_boost_step`: single-stage boosting theorem taking a
  monotone $k$-DNF $g$ with a normalized dual of pure high degree $> d_{\mathrm{out}}$ and error
  $< \eta_{\mathrm{out}}$, and producing a monotone $(3tk)$-DNF $g'$ on `boostDim t N` variables
  with a normalized dual of pure high degree $> D'$ satisfying
  $(256 D')^3 \ge d_{\mathrm{out}}^2 N L$ and error $\le \varepsilon_{\mathrm{new}}$.

## References

* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Cslib.Logic.PL Polynomial

namespace PaperLib.QueryComplexity

/-! ### Block inner dual and Sherstov polynomial lower bound -/

private lemma sherstovWeightPoly_lower_of_prob {N k : ℕ} (hk : Even k) (q : Fin N → ℝ)
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) :
    (Nat.factorial k : ℝ) * ∏ v : Fin N, (1 - q v) ≤
      sherstovWeightPoly k (fun v => 1 - 2 * q v) := by
  let w : Fin N → Bool → ℝ := fun v b => if b then q v else 1 - q v
  have hw_prob : ∀ v, ∑ b : Bool, w v b = 1 := fun v => by simp [w]
  have hmean : ∀ v, ∑ b : Bool, w v b * signVal b = 1 - 2 * q v := fun v => by
    simp [w, signVal]; ring
  have hexp := sherstovWeightPoly_expect_prob (k := k) w hw_prob (fun _ b => signVal b)
  simp_rw [hmean] at hexp
  rw [← hexp]
  obtain ⟨hsw_nn, _, hsw_one, _⟩ := sherstovWeightPoly_spec (m := N) hk
  have hterm_nn : ∀ y : BitString N,
      0 ≤ (∏ v : Fin N, w v (y v)) * sherstovWeightPoly k (fun v => signVal (y v)) := fun y =>
    mul_nonneg (Finset.prod_nonneg fun v _ => by
      cases y v <;> simp [w] <;> linarith [hq0 v, hq1 v])
      (hsw_nn _ fun v => by cases y v <;> simp)
  have hsingle := Finset.single_le_sum (f := fun y : BitString N =>
      (∏ v : Fin N, w v (y v)) * sherstovWeightPoly k (fun v => signVal (y v)))
    (fun y _ => hterm_nn y) (Finset.mem_univ (fun _ : Fin N => false))
  have hval : (∏ v : Fin N, w v false) * sherstovWeightPoly k (fun _ : Fin N => signVal false) =
      (Nat.factorial k : ℝ) * ∏ v : Fin N, (1 - q v) := by
    simp only [w, Bool.false_eq_true, ↓reduceIte, signVal_false, hsw_one, mul_comm]
  linarith

private lemma blockFamilyBDual_spec {L c_B d_in : ℕ} (hL : 1 ≤ L) (hc : 100 * 3 ^ 2 ≤ c_B)
    (hd : 1 ≤ d_in) :
    let T := c_B * d_in ^ 2
    let lam : Fin (T + 1) → ℝ := fun t => familyBDual 3 c_B d_in t.1
    let ω_blk : (Fin L → Fin (T + 1)) → ℝ := fun u =>
      (1 / 2 : ℝ) * ((∏ q : Fin L, signedComponent lam false (u q)) -
        (∏ q : Fin L, signedComponent lam true (u q)))
    let h_blk : (Fin L → Fin (T + 1)) → Bool := fun u => decide (∃ q : Fin L, 3 ≤ (u q).1)
    let mu : ℝ := 1 / (4 * (c_B : ℝ) * (d_in : ℝ))
    (∑ u, |ω_blk u| = 1) ∧
    (mvPureHighDegree ω_blk (d_in + 2)) ∧
    (∀ u, signedComponent ω_blk false u = ∏ q : Fin L, signedComponent lam false (u q)) ∧
    (∀ u, signedComponent ω_blk true u = ∏ q : Fin L, signedComponent lam true (u q)) ∧
    (∑ u, signedComponent ω_blk false u * (if h_blk u = true then (1 : ℝ) else 0) ≤
      9 * (L : ℝ) / (c_B : ℝ) ^ 3) ∧
    (∑ u, signedComponent ω_blk true u * (if h_blk u = false then (1 : ℝ) else 0) ≤
      (7 / 8 : ℝ) ^ L) ∧
    (∀ b_sign : Bool, ∑ u, signedComponent ω_blk b_sign u * Real.exp (mu * (mvWeight u : ℝ)) ≤
      Real.exp ((18 / 5 : ℝ) * (L : ℝ) * mu)) := by
  intro T lam ω_blk h_blk mu
  set S_in := familyBSupport 3 c_B d_in
  set lam_nat := familyBDual 3 c_B d_in
  obtain ⟨hlam_l1, hlam_orth, hlam_err, hlam_hit, hlam_mgf_pos, hlam_mgf_neg⟩ :=
    familyBDual_spec (r := 3) (c := c_B) (d := d_in) (by omega) hc hd
  have hS_sub : S_in ⊆ Finset.range (T + 1) := familyBSupport_subset_range (by omega) hd
  have hlam_zero : ∀ t, t ∉ S_in → lam_nat t = 0 := fun t ht =>
    familyBDual_eq_zero_of_not_mem 3 c_B d_in t ht
  have hlam_l1_fin : ∑ t : Fin (T + 1), |lam t| = 1 := by
    rw [fin_sum_of_support_subset hS_sub (fun t => |lam_nat t|)
      (fun t ht => by simp [hlam_zero t ht])]
    exact hlam_l1
  have hlam_orth_fin : ∀ u : Polynomial ℝ, u.natDegree ≤ d_in + 2 →
      ∑ t : Fin (T + 1), lam t * u.eval (t.1 : ℝ) = 0 := fun u hu => by
    rw [fin_sum_of_support_subset hS_sub (fun t => lam_nat t * u.eval (t : ℝ))
      (fun t ht => by simp [hlam_zero t ht])]
    exact hlam_orth u (by omega)
  have hlam_bal_fin : ∑ t : Fin (T + 1), lam t = 0 := by simpa using hlam_orth_fin 1 (by simp)
  have hdisj : ∀ u : Fin L → Fin (T + 1),
      (∏ q : Fin L, signedComponent lam false (u q)) *
        (∏ q : Fin L, signedComponent lam true (u q)) = 0 := fun u => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin L))
      (signedComponent_mul_disjoint lam (by decide) _)
  have habs_eq : ∀ u : Fin L → Fin (T + 1),
      |ω_blk u| = (1 / 2 : ℝ) * ((∏ q : Fin L, signedComponent lam false (u q)) +
        (∏ q : Fin L, signedComponent lam true (u q))) := fun u => by
    set a := ∏ q : Fin L, signedComponent lam false (u q)
    set b := ∏ q : Fin L, signedComponent lam true (u q)
    have ha : 0 ≤ a := Finset.prod_nonneg fun q _ => signedComponent_nonneg _ _ _
    have hb : 0 ≤ b := Finset.prod_nonneg fun q _ => signedComponent_nonneg _ _ _
    have hω_eq : ω_blk u = (1 / 2 : ℝ) * (a - b) := rfl
    rcases mul_eq_zero.mp (hdisj u) with ha0 | hb0
    · change a = 0 at ha0
      rw [hω_eq, ha0, zero_sub, zero_add, abs_mul, abs_neg, abs_of_nonneg hb]
      norm_num
    · change b = 0 at hb0
      rw [hω_eq, hb0, sub_zero, add_zero, abs_mul, abs_of_nonneg ha]
      norm_num
  have hsc_f : ∀ u, signedComponent ω_blk false u = ∏ q : Fin L, signedComponent lam false (u q) :=
    fun u => by
      rw [signedComponent_eq, habs_eq u, signVal_false, one_mul]
      simp only [ω_blk]; ring
  have hsc_t : ∀ u, signedComponent ω_blk true u = ∏ q : Fin L, signedComponent lam true (u q) :=
    fun u => by
      rw [signedComponent_eq, habs_eq u, signVal_true, neg_one_mul]
      simp only [ω_blk]; ring
  have hprod_sum1 : ∀ b_sign : Bool,
      ∑ u : Fin L → Fin (T + 1), ∏ q : Fin L, signedComponent lam b_sign (u q) = 1 := by
    intro b_sign
    rw [← Fintype.prod_sum (fun (_ : Fin L) t => signedComponent lam b_sign t)]
    exact Finset.prod_eq_one fun _ _ => sum_signedComponent hlam_l1_fin hlam_bal_fin b_sign
  have hω_l1 : ∑ u, |ω_blk u| = 1 := by
    simp_rw [habs_eq, ← Finset.mul_sum, Finset.sum_add_distrib, hprod_sum1]
    norm_num
  have hω_phd : mvPureHighDegree ω_blk (d_in + 2) := by
    rw [mvPureHighDegree_iff_monomial]
    intro d hd
    have hsplit : ∑ u : Fin L → Fin (T + 1), ω_blk u * ∏ q : Fin L, ((u q).1 : ℝ) ^ (d q) =
        (1 / 2 : ℝ) *
          ((∏ q : Fin L, ∑ t : Fin (T + 1), signedComponent lam false t * (t.1 : ℝ) ^ (d q)) -
           (∏ q : Fin L, ∑ t : Fin (T + 1), signedComponent lam true t * (t.1 : ℝ) ^ (d q))) := by
      have hstep : ∀ u : Fin L → Fin (T + 1),
          ω_blk u * ∏ q : Fin L, ((u q).1 : ℝ) ^ (d q) =
            (1 / 2 : ℝ) * ((∏ q : Fin L, signedComponent lam false (u q) * ((u q).1 : ℝ) ^ (d q)) -
              (∏ q : Fin L, signedComponent lam true (u q) * ((u q).1 : ℝ) ^ (d q))) := fun u => by
        simp only [ω_blk, Finset.prod_mul_distrib]; ring
      simp_rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [← Fintype.prod_sum (fun q t => signedComponent lam false t * (t.1 : ℝ) ^ (d q)),
        ← Fintype.prod_sum (fun q t => signedComponent lam true t * (t.1 : ℝ) ^ (d q))]
    rw [hsplit]
    have heq_q : ∀ q : Fin L,
        ∑ t : Fin (T + 1), signedComponent lam false t * (t.1 : ℝ) ^ (d q) =
        ∑ t : Fin (T + 1), signedComponent lam true t * (t.1 : ℝ) ^ (d q) := by
      intro q
      have hdq : d q ≤ d_in + 2 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)).trans hd
      have h0 : ∑ t : Fin (T + 1), lam t * (t.1 : ℝ) ^ (d q) = 0 := by
        simpa using hlam_orth_fin (X ^ d q) (by simp [hdq])
      have hdiff : (∑ t : Fin (T + 1), signedComponent lam false t * (t.1 : ℝ) ^ (d q)) -
            (∑ t : Fin (T + 1), signedComponent lam true t * (t.1 : ℝ) ^ (d q)) =
          2 * ∑ t : Fin (T + 1), lam t * (t.1 : ℝ) ^ (d q) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [signedComponent_eq, signVal_false, signVal_true]; ring
      linarith
    rw [Finset.prod_congr rfl fun q _ => heq_q q, sub_self, mul_zero]
  have hηp_le : ∑ t : Fin (T + 1), signedComponent lam false t * (if 3 ≤ t.1 then (1 : ℝ) else 0) ≤
      9 / (c_B : ℝ) ^ 3 := by
    rw [signedComponent_pos_sum_eq hS_sub hlam_zero (fun t => if 3 ≤ t then (1 : ℝ) else 0)]
    have hfilt_eq : ∑ t ∈ S_in with 0 < lam_nat t, lam_nat t * (if 3 ≤ t then (1 : ℝ) else 0) =
        ∑ t ∈ S_in with 3 ≤ t ∧ 0 < lam_nat t, lam_nat t := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S_in.filter fun t => 0 < lam_nat t) (fun t => 3 ≤ t)]
      have h0 : ∑ t ∈ (S_in.filter fun t => 0 < lam_nat t).filter (fun t => ¬ 3 ≤ t),
          lam_nat t * (if 3 ≤ t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [h0, add_zero]
      have hf : (S_in.filter fun t => 0 < lam_nat t).filter (fun t => 3 ≤ t) =
          S_in.filter (fun t => 3 ≤ t ∧ 0 < lam_nat t) := by
        ext t; simp only [Finset.mem_filter]; tauto
      rw [hf]; exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2.1]
    rw [hfilt_eq]
    have h9 : (12 * ((Nat.factorial 3 : ℕ) : ℝ) / (2 : ℝ) ^ 3) / (c_B : ℝ) ^ 3 =
        9 / (c_B : ℝ) ^ 3 := by norm_num [Nat.factorial]
    exact h9 ▸ hlam_err
  have hηm_ge : (1 / 8 : ℝ) ≤
      ∑ t : Fin (T + 1), signedComponent lam true t * (if 3 ≤ t.1 then (1 : ℝ) else 0) := by
    rw [signedComponent_neg_sum_eq hS_sub hlam_zero (fun t => if 3 ≤ t then (1 : ℝ) else 0)]
    have hfilt_eq : ∑ t ∈ S_in with lam_nat t < 0, |lam_nat t| * (if 3 ≤ t then (1 : ℝ) else 0) =
        ∑ t ∈ S_in with 3 ≤ t ∧ lam_nat t < 0, |lam_nat t| := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S_in.filter fun t => lam_nat t < 0) (fun t => 3 ≤ t)]
      have h0 : ∑ t ∈ (S_in.filter fun t => lam_nat t < 0).filter (fun t => ¬ 3 ≤ t),
          |lam_nat t| * (if 3 ≤ t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [h0, add_zero]
      have hf : (S_in.filter fun t => lam_nat t < 0).filter (fun t => 3 ≤ t) =
          S_in.filter (fun t => 3 ≤ t ∧ lam_nat t < 0) := by
        ext t; simp only [Finset.mem_filter]; tauto
      rw [hf]; exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2.1]
    rw [hfilt_eq]
    simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using hlam_hit
  have hε0 : ∑ u, signedComponent ω_blk false u * (if h_blk u = true then (1 : ℝ) else 0) ≤
      9 * (L : ℝ) / (c_B : ℝ) ^ 3 := by
    have hpt : ∀ u : Fin L → Fin (T + 1),
        (if h_blk u = true then (1 : ℝ) else 0) ≤
          ∑ q : Fin L, if 3 ≤ (u q).1 then (1 : ℝ) else 0 := by
      intro u
      by_cases hu : h_blk u = true
      · simp only [hu, ↓reduceIte]
        obtain ⟨q₀, hq₀⟩ := of_decide_eq_true hu
        have h1 := Finset.single_le_sum (f := fun q : Fin L => if 3 ≤ (u q).1 then (1 : ℝ) else 0)
          (fun q _ => by split_ifs <;> norm_num) (Finset.mem_univ q₀)
        simpa [hq₀] using h1
      · simp only [hu]
        exact Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
    calc ∑ u, signedComponent ω_blk false u * (if h_blk u = true then (1 : ℝ) else 0)
        ≤ ∑ u, (∏ q : Fin L, signedComponent lam false (u q)) *
            ∑ q : Fin L, (if 3 ≤ (u q).1 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => by
            rw [hsc_f u]
            exact mul_le_mul_of_nonneg_left (hpt u)
              (Finset.prod_nonneg fun q _ => signedComponent_nonneg _ _ _)
      _ = ∑ q₀ : Fin L, ∑ u : Fin L → Fin (T + 1),
            (∏ q : Fin L, signedComponent lam false (u q)) *
              (if 3 ≤ (u q₀).1 then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ _q₀ : Fin L, ∑ t : Fin (T + 1),
            signedComponent lam false t * (if 3 ≤ t.1 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun q₀ _ => ?_
          have hstep : ∀ u : Fin L → Fin (T + 1),
              (∏ q : Fin L, signedComponent lam false (u q)) *
                (if 3 ≤ (u q₀).1 then (1 : ℝ) else 0) =
                ∏ q : Fin L, (signedComponent lam false (u q) *
                  if q = q₀ then (if 3 ≤ (u q).1 then (1 : ℝ) else 0) else 1) := fun u => by
            rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ q₀
              (fun q => if 3 ≤ (u q).1 then (1 : ℝ) else 0)]
            simp
          simp_rw [hstep]
          rw [← Fintype.prod_sum (fun q t => signedComponent lam false t *
            if q = q₀ then (if 3 ≤ t.1 then (1 : ℝ) else 0) else 1),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
          have hrest : ∏ q ∈ Finset.univ.erase q₀, ∑ t : Fin (T + 1),
                signedComponent lam false t *
                  (if q = q₀ then (if 3 ≤ t.1 then (1 : ℝ) else 0) else 1) = 1 :=
            Finset.prod_eq_one fun q hq => by
              simp only [Finset.ne_of_mem_erase hq, ↓reduceIte, mul_one]
              exact sum_signedComponent hlam_l1_fin hlam_bal_fin false
          rw [hrest, mul_one]; simp
      _ ≤ ∑ _q₀ : Fin L, (9 / (c_B : ℝ) ^ 3) := Finset.sum_le_sum fun _ _ => hηp_le
      _ = 9 * (L : ℝ) / (c_B : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hε1 : ∑ u, signedComponent ω_blk true u * (if h_blk u = false then (1 : ℝ) else 0) ≤
      (7 / 8 : ℝ) ^ L := by
    have hstep : ∀ u : Fin L → Fin (T + 1),
        signedComponent ω_blk true u * (if h_blk u = false then (1 : ℝ) else 0) =
          ∏ q : Fin L, (signedComponent lam true (u q) * if (u q).1 < 3 then (1 : ℝ) else 0) := by
      intro u
      rw [hsc_t u, Finset.prod_mul_distrib]
      by_cases hu : h_blk u = false
      · have hall : ∀ q : Fin L, (u q).1 < 3 := by
          intro q
          have hnot : ¬ ∃ q' : Fin L, 3 ≤ (u q').1 := of_decide_eq_false hu
          push Not at hnot; exact hnot q
        rw [ite_eq_left_iff.mpr fun h => absurd hu h, mul_one]
        have h1 : (∏ q : Fin L, if (u q).1 < 3 then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun q _ => by simp [hall q]
        rw [h1, mul_one]
      · have htr : h_blk u = true := Bool.eq_true_of_not_eq_false hu
        obtain ⟨q₀, hq₀⟩ := of_decide_eq_true htr
        have hnot : ¬ (u q₀).1 < 3 := by omega
        rw [ite_eq_right_iff.mpr fun h => absurd h hu, mul_zero]
        have h0 : (∏ q : Fin L, if (u q).1 < 3 then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hnot])
        rw [h0, mul_zero]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (_ : Fin L) t =>
      signedComponent lam true t * if t.1 < 3 then (1 : ℝ) else 0)]
    have hcoord_le :
        ∑ t : Fin (T + 1), signedComponent lam true t * (if t.1 < 3 then (1 : ℝ) else 0) ≤
          7 / 8 := by
      have hsum :
          (∑ t : Fin (T + 1), signedComponent lam true t * (if t.1 < 3 then (1 : ℝ) else 0)) +
          (∑ t : Fin (T + 1), signedComponent lam true t * (if 3 ≤ t.1 then (1 : ℝ) else 0)) =
            1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ t : Fin (T + 1), (signedComponent lam true t * (if t.1 < 3 then (1 : ℝ) else 0) +
              signedComponent lam true t * (if 3 ≤ t.1 then (1 : ℝ) else 0))
            = ∑ t : Fin (T + 1), signedComponent lam true t :=
              Finset.sum_congr rfl fun t _ => by
                by_cases h3 : t.1 < 3
                · have hnot : ¬ 3 ≤ t.1 := by omega
                  simp [h3, hnot]
                · have hge : 3 ≤ t.1 := by omega
                  simp [h3, hge]
          _ = 1 := sum_signedComponent hlam_l1_fin hlam_bal_fin true
      linarith
    calc ∏ _q : Fin L, ∑ t : Fin (T + 1),
            signedComponent lam true t * (if t.1 < 3 then (1 : ℝ) else 0)
        ≤ ∏ _q : Fin L, (7 / 8 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun t _ =>
            mul_nonneg (signedComponent_nonneg _ _ _) (by split_ifs <;> norm_num))
            (fun _ _ => hcoord_le)
      _ = (7 / 8 : ℝ) ^ L := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmgf : ∀ b_sign : Bool,
      ∑ u, signedComponent ω_blk b_sign u * Real.exp (mu * (mvWeight u : ℝ)) ≤
        Real.exp ((18 / 5 : ℝ) * (L : ℝ) * mu) := by
    intro b_sign
    have hsc_b : ∀ u, signedComponent ω_blk b_sign u =
        ∏ q : Fin L, signedComponent lam b_sign (u q) := by
      cases b_sign
      · exact hsc_f
      · exact hsc_t
    simp_rw [hsc_b]
    rw [sum_prod_exp_mvWeight]
    have hcoord : ∑ t : Fin (T + 1), signedComponent lam b_sign t * Real.exp (mu * (t.1 : ℝ)) ≤
        Real.exp ((18 / 5 : ℝ) * mu) := by
      have h18 : (6 / 5 : ℝ) * ((3 : ℕ) : ℝ) * mu = (18 / 5 : ℝ) * mu := by push_cast; ring
      cases b_sign
      · rw [signedComponent_pos_sum_eq hS_sub hlam_zero (fun t => Real.exp (mu * (t : ℝ)))]
        exact h18 ▸ hlam_mgf_pos
      · rw [signedComponent_neg_sum_eq hS_sub hlam_zero (fun t => Real.exp (mu * (t : ℝ)))]
        exact h18 ▸ hlam_mgf_neg
    calc ∏ _q : Fin L, ∑ t : Fin (T + 1),
            signedComponent lam b_sign t * Real.exp (mu * (t.1 : ℝ))
        ≤ ∏ _q : Fin L, Real.exp ((18 / 5 : ℝ) * mu) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun t _ =>
            mul_nonneg (signedComponent_nonneg _ _ _) (Real.exp_nonneg _))
            (fun _ _ => hcoord)
      _ = Real.exp ((18 / 5 : ℝ) * (L : ℝ) * mu) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  exact ⟨hω_l1, hω_phd, hsc_f, hsc_t, hε0, hε1, hmgf⟩

/-! ### Explicit parameters and single-stage DNF boosting theorem -/

/-- Block width `L(N) = 8 (⌈log₂ N⌉ + 16)` in one DNF boosting step. -/
def boostBlockLen (N : ℕ) : ℕ :=
  8 * (Nat.clog 2 N + 16)

/-- Frequency weight cutoff `W_max(N) = 8 N L(N)` in one DNF boosting step. -/
def boostWeightCutoff (N : ℕ) : ℕ :=
  8 * N * boostBlockLen N

/-- Base-`B` alphabet size `2 ^ ⌈⌈log₂(N L(N) + 1)⌉ / t⌉` for `t`-digit unary encoding. -/
def boostBase (t N : ℕ) : ℕ :=
  2 ^ ((Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) / t)

/-- Output variable count `N'(t, N) = W_max(N) * (t * B(t, N))` after one DNF boosting step. -/
def boostDim (t N : ℕ) : ℕ :=
  boostWeightCutoff N * (t * boostBase t N)

lemma boostBlockLen_eq (N : ℕ) : boostBlockLen N = 8 * (Nat.clog 2 N + 16) := by rfl

lemma boostWeightCutoff_eq (N : ℕ) : boostWeightCutoff N = 8 * N * boostBlockLen N := by rfl

lemma boostBase_eq (t N : ℕ) :
    boostBase t N = 2 ^ ((Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) / t) := by rfl

lemma boostDim_eq (t N : ℕ) :
    boostDim t N = boostWeightCutoff N * (t * boostBase t N) := by rfl

@[simp]
lemma boostBlockLen_zero : boostBlockLen 0 = 128 := by
  rw [boostBlockLen_eq]; simp

@[simp]
lemma boostWeightCutoff_zero : boostWeightCutoff 0 = 0 := by
  rw [boostWeightCutoff_eq]; simp

@[simp]
lemma boostDim_zero (t : ℕ) : boostDim t 0 = 0 := by
  rw [boostDim_eq, boostWeightCutoff_zero, zero_mul]

@[gcongr]
lemma boostBlockLen_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : boostBlockLen N₁ ≤ boostBlockLen N₂ := by
  simp only [boostBlockLen_eq]
  exact Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.clog_mono_right 2 h) 16)

@[gcongr]
lemma boostWeightCutoff_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    boostWeightCutoff N₁ ≤ boostWeightCutoff N₂ := by
  simp only [boostWeightCutoff_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h) (boostBlockLen_mono h)

lemma one_le_boostBase (t N : ℕ) : 1 ≤ boostBase t N := by
  rw [boostBase_eq]; exact Nat.one_le_two_pow

lemma le_boostBase_pow {t N : ℕ} (ht : 1 ≤ t) :
    N * boostBlockLen N + 1 ≤ (boostBase t N) ^ t := by
  rw [boostBase_eq, ← pow_mul]
  have h1 : Nat.clog 2 (N * boostBlockLen N + 1) ≤
      ((Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) / t) * t := by
    have hdiv := Nat.div_add_mod (Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) t
    have hmod := Nat.mod_lt (Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) (show 0 < t by omega)
    have hcomm : ((Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) / t) * t =
        t * ((Nat.clog 2 (N * boostBlockLen N + 1) + t - 1) / t) := Nat.mul_comm _ _
    omega
  exact (Nat.le_pow_clog (by norm_num : 1 < 2) _).trans (Nat.pow_le_pow_right (by norm_num) h1)

lemma boostBlockLen_le_self {N : ℕ} (hN : 2 ^ 10 ≤ N) : boostBlockLen N ≤ N := by
  rw [boostBlockLen_eq]
  set u := Nat.clog 2 N
  have hu10 : 10 ≤ u := by
    have h1 : Nat.clog 2 (2 ^ 10) ≤ u := Nat.clog_mono_right 2 hN
    simpa [Nat.clog_pow 2 10 (by norm_num)] using h1
  have hpow_lt : 2 ^ (u - 1) < N := by
    have h2 : u - 1 < u := by omega
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp h2
  have hind : ∀ m : ℕ, 10 ≤ m → 8 * (m + 16) ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm10 : 10 ≤ m
      · have h1 := ih hm10
        have h2 : 2 ^ (m - 1) ≥ 8 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
        omega
      · have : m = 9 := by omega
        subst this; norm_num
  exact (hind u hu10).trans hpow_lt.le

/-! ### Helpers: Sherstov normalization ratio and abstract block-composed dual assembly -/

private lemma dnfBoost_sherstov_kappa {N d_out ell : ℕ} {η_max : ℝ}
    (hη_max_nn : 0 ≤ η_max) (hη_max_half : η_max ≤ 1 / 2)
    (h4_2ell1 : d_out ≤ 4 * (2 * ell + 1))
    (hNη_ratio : Real.exp 1 * (N : ℝ) * η_max ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ)) :
    let Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - η_max) ^ N
    1 ≤ sherstovWeightPoly (2 * ell) (fun _ : Fin N => 1 - 2 * η_max) / Z ∧
    sherstovWeightPoly (2 * ell) (fun _ : Fin N => 1 - 2 * η_max) / Z ≤
      1 + (1 / 2 : ℝ) ^ d_out := by
  intro Z
  have h1mη_pos : 0 < (1 - η_max) ^ N := pow_pos (by linarith) N
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1mη_pos
  have h1mη_ge : Real.exp (-(2 * (N : ℝ) * η_max)) ≤ (1 - η_max) ^ N := by
    have h1 := exp_neg_two_mul_le_one_sub hη_max_nn hη_max_half
    calc Real.exp (-(2 * (N : ℝ) * η_max)) = (Real.exp (-2 * η_max)) ^ N := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - η_max) ^ N := pow_le_pow_left₀ (Real.exp_nonneg _) h1 N
  obtain ⟨_, _, _, hsw_const⟩ := sherstovWeightPoly_spec (m := N) (k := 2 * ell) (even_two_mul ell)
  obtain ⟨hlo, hhi⟩ := hsw_const η_max hη_max_nn (by linarith)
  constructor
  · rw [le_div_iff₀ hZ_pos, one_mul]; exact hlo
  · have hchoose_le : η_max ^ (2 * ell + 1) * (Nat.choose N (2 * ell + 1) : ℝ) ≤
        (Real.exp 1 * (N : ℝ) * η_max / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) := by
      have hch : (Nat.choose N (2 * ell + 1) : ℝ) ≤
          (N : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ) := by
        have hdesc : (Nat.choose N (2 * ell + 1) : ℝ) * ((2 * ell + 1).factorial : ℝ) =
            (N.descFactorial (2 * ell + 1) : ℝ) := by
          have := Nat.descFactorial_eq_factorial_mul_choose N (2 * ell + 1)
          exact_mod_cast (by linarith : Nat.choose N (2 * ell + 1) * (2 * ell + 1).factorial =
            N.descFactorial (2 * ell + 1))
        have hle : (N.descFactorial (2 * ell + 1) : ℝ) ≤ (N : ℝ) ^ (2 * ell + 1) := by
          exact_mod_cast Nat.descFactorial_le_pow N (2 * ell + 1)
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]; linarith
      have hfac : ((2 * ell + 1 : ℕ) : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ) ≤
          (Real.exp 1) ^ (2 * ell + 1) := by
        have h1 := Real.pow_div_factorial_le_exp ((2 * ell + 1 : ℕ) : ℝ)
          (Nat.cast_nonneg _) (2 * ell + 1)
        rwa [show Real.exp ((2 * ell + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (2 * ell + 1) by
          rw [← Real.exp_nat_mul, mul_one]] at h1
      have hne : ((2 * ell + 1 : ℕ) : ℝ) ^ (2 * ell + 1) ≠ 0 := by positivity
      calc η_max ^ (2 * ell + 1) * (Nat.choose N (2 * ell + 1) : ℝ)
          ≤ η_max ^ (2 * ell + 1) * ((N : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hch (pow_nonneg hη_max_nn _)
        _ = ((N : ℝ) * η_max / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) *
              (((2 * ell + 1 : ℕ) : ℝ) ^ (2 * ell + 1) / ((2 * ell + 1).factorial : ℝ)) := by
            rw [div_pow, mul_pow]; field_simp [hne]
        _ ≤ ((N : ℝ) * η_max / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) *
              (Real.exp 1) ^ (2 * ell + 1) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (Real.exp 1 * (N : ℝ) * η_max / ((2 * ell + 1 : ℕ) : ℝ)) ^ (2 * ell + 1) := by
            rw [← mul_pow]; congr 1; ring
    have herr_le : η_max ^ (2 * ell + 1) / (1 - η_max) ^ N * (Nat.choose N (2 * ell + 1) : ℝ) ≤
        (1 / 2 : ℝ) ^ d_out := by
      have hrat : Real.exp 1 * (N : ℝ) * η_max / ((2 * ell + 1 : ℕ) : ℝ) ≤ 1 / 1000 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; linarith
      have hinv_le : ((1 - η_max) ^ N)⁻¹ ≤ (Real.exp 1) ^ (2 * ell + 1) := by
        have h2N : 2 * (N : ℝ) * η_max ≤ ((2 * ell + 1 : ℕ) : ℝ) := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 2 * (N : ℝ) * η_max ≤ Real.exp 1 * (N : ℝ) * η_max :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg N)) hη_max_nn
          linarith
        calc ((1 - η_max) ^ N)⁻¹ ≤ (Real.exp (-(2 * (N : ℝ) * η_max)))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) h1mη_ge
          _ = Real.exp (2 * (N : ℝ) * η_max) := by rw [Real.exp_neg, inv_inv]
          _ ≤ Real.exp ((2 * ell + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr h2N
          _ = (Real.exp 1) ^ (2 * ell + 1) := by rw [← Real.exp_nat_mul, mul_one]
      have he3 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
      calc η_max ^ (2 * ell + 1) / (1 - η_max) ^ N * (Nat.choose N (2 * ell + 1) : ℝ)
          = (η_max ^ (2 * ell + 1) * (Nat.choose N (2 * ell + 1) : ℝ)) * ((1 - η_max) ^ N)⁻¹ := by
            ring
        _ ≤ (1 / 1000 : ℝ) ^ (2 * ell + 1) * (Real.exp 1) ^ (2 * ell + 1) :=
            mul_le_mul (hchoose_le.trans (pow_le_pow_left₀ (by positivity) hrat _))
              hinv_le (inv_nonneg.mpr h1mη_pos.le) (by positivity)
        _ = (Real.exp 1 / 1000) ^ (2 * ell + 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ ((1 / 2 : ℝ) ^ 4) ^ (2 * ell + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (1 / 2 : ℝ) ^ (4 * (2 * ell + 1)) := by rw [← pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ d_out := pow_le_pow_of_le_one (by norm_num) (by norm_num) h4_2ell1
    rw [div_le_iff₀ hZ_pos, mul_comm (1 + (1 / 2 : ℝ) ^ d_out) Z]
    change sherstovWeightPoly (2 * ell) (fun _ : Fin N => 1 - 2 * η_max) ≤
      Z * (1 + η_max ^ (2 * ell + 1) / (1 - η_max) ^ N * (Nat.choose N (2 * ell + 1) : ℝ)) at hhi
    exact hhi.trans (mul_le_mul_of_nonneg_left
      (show 1 + η_max ^ (2 * ell + 1) / (1 - η_max) ^ N * (Nat.choose N (2 * ell + 1) : ℝ) ≤
        1 + (1 / 2 : ℝ) ^ d_out by linarith) hZ_pos.le)

private lemma dnfBoost_dual_assembly {N L W_max T d_out ell d_in D' : ℕ}
    {η_out ε_new ε_0 ε_1 mu : ℝ} {g : DNF (Fin N)} {ψ : BitString N → ℝ}
    {ω_blk : (Fin L → Fin (T + 1)) → ℝ}
    (h2ell_le : 2 * ell ≤ d_out) (h4_2ell1 : d_out ≤ 4 * (2 * ell + 1))
    (hD'_eq : D' = (d_out + 1 - 2 * ell) * (d_in + 3) - 1)
    (hD'_pos : 1 ≤ D') (hDW : 2 * D' ≤ W_max) (hW_ge : 8 * (N * L) ≤ W_max)
    (hψ_l1 : l1Norm ψ = 1) (hψ_phd : PureHighDegree ψ d_out)
    (hη_nn : 0 ≤ η_out) (hψ_corr : 1 - η_out < innerSum ψ (fun y => signVal (g.eval y)))
    (hε_lo : η_out + 4 * (1 / 2 : ℝ) ^ d_out ≤ ε_new) (hε_hi : ε_new ≤ 1)
    (hω_l1 : ∑ u, |ω_blk u| = 1) (hω_phd : mvPureHighDegree ω_blk (d_in + 2))
    (hω_bal : ∑ u, ω_blk u = 0)
    (hε0_eq : ε_0 = ∑ u, signedComponent ω_blk false u *
      (if decide (∃ q : Fin L, 3 ≤ (u q).1) = true then (1 : ℝ) else 0))
    (hε1_eq : ε_1 = ∑ u, signedComponent ω_blk true u *
      (if decide (∃ q : Fin L, 3 ≤ (u q).1) = false then (1 : ℝ) else 0))
    (hε0_nn : 0 ≤ ε_0) (hε1_nn : 0 ≤ ε_1)
    (hη_max_le : max ε_0 ε_1 ≤ 1 / 9000)
    (hNη_ratio : Real.exp 1 * (N : ℝ) * max ε_0 ε_1 ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ))
    (hmu_pos : 0 < mu)
    (hω_mgf : ∀ b_sign : Bool,
      ∑ u, signedComponent ω_blk b_sign u * Real.exp (mu * (mvWeight u : ℝ)) ≤
        Real.exp ((18 / 5 : ℝ) * (L : ℝ) * mu))
    (hstep : 3 * (D' : ℝ) / (W_max : ℝ) ≤ (mu / 2) / 2)
    (herr_bound :
      2 * (((N + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - max ε_0 ε_1) ^ N) * ((N * L * T + 1 : ℕ) : ℝ) *
        Real.exp (-((mu / 2) / 2) * (W_max : ℝ)) ≤ (1 / 2 : ℝ) ^ d_out) :
    ∃ Φ : (Fin (N * L) → Fin (T + 1)) → ℝ,
      (∀ w, W_max < mvWeight w → Φ w = 0) ∧
      mvPureHighDegree Φ D' ∧
      (1 - ε_new) * (∑ w, |Φ w|) <
        ∑ w, Φ w *
          signVal (g.eval fun v => decide (∃ q : Fin L, 3 ≤ (w (finProdFinEquiv (v, q))).1)) := by
  let h_blk : (Fin L → Fin (T + 1)) → Bool := fun u => decide (∃ q : Fin L, 3 ≤ (u q).1)
  set η_max : ℝ := max ε_0 ε_1
  have hη_max_nn : 0 ≤ η_max := le_trans hε0_nn (le_max_left _ _)
  have h1mη_pos : 0 < (1 - η_max) ^ N := pow_pos (by linarith) N
  let ε_b : Bool → ℝ := fun b => if b then ε_1 else ε_0
  let q_b : Bool → ℝ := fun b => (η_max - ε_b b) / (1 - ε_b b)
  have hεb_bd : ∀ b, 0 ≤ ε_b b ∧ ε_b b ≤ η_max := fun b => by
    cases b <;> simp only [ε_b, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨hε0_nn, le_max_left _ _⟩
    · exact ⟨hε1_nn, le_max_right _ _⟩
  have hqb_bd : ∀ b, 0 ≤ q_b b ∧ q_b b ≤ 1 / 2 := fun b => by
    have h1 := hεb_bd b
    have hden : 1 / 2 ≤ 1 - ε_b b := by linarith
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  have hprod_1m : ∀ b, (1 - ε_b b) * (1 - q_b b) = 1 - η_max := fun b => by
    have hne : 1 - ε_b b ≠ 0 := by linarith [(hεb_bd b).2]
    simp only [q_b]; field_simp [hne]; ring
  let α : Bool → (Fin L → Fin (T + 1)) → ℝ := fun b u =>
    if h_blk u = b then 1 - 2 * q_b b else -1
  have hα_bd : ∀ b u, -1 ≤ α b u ∧ α b u ≤ 1 := fun b u => by
    simp only [α]; split_ifs
    · constructor <;> linarith [(hqb_bd b).1, (hqb_bd b).2]
    · norm_num
  have hgood_prob : ∀ b,
      ∑ u : Fin L → Fin (T + 1), signedComponent ω_blk b u * (if h_blk u = b then (1 : ℝ) else 0) =
        1 - ε_b b := by
    intro b
    have hsum1 : ∑ u : Fin L → Fin (T + 1), signedComponent ω_blk b u = 1 :=
      sum_signedComponent hω_l1 hω_bal b
    have hcomp : (∑ u, signedComponent ω_blk b u * (if h_blk u = b then (1 : ℝ) else 0)) +
          ε_b b = 1 := by
      cases b
      · calc (∑ u, signedComponent ω_blk false u * (if h_blk u = false then (1 : ℝ) else 0)) +
              ε_b false
            = ∑ u, signedComponent ω_blk false u := by
              simp only [ε_b, Bool.false_eq_true, ↓reduceIte, hε0_eq, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => by
                by_cases h : decide (∃ q : Fin L, 3 ≤ (u q).1) = true <;> simp [h_blk, h]
          _ = 1 := hsum1
      · calc (∑ u, signedComponent ω_blk true u * (if h_blk u = true then (1 : ℝ) else 0)) +
              ε_b true
            = ∑ u, signedComponent ω_blk true u := by
              simp only [ε_b, ↓reduceIte, hε1_eq, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => by
                by_cases h : decide (∃ q : Fin L, 3 ≤ (u q).1) = true <;> simp [h_blk, h]
          _ = 1 := hsum1
    linarith
  have hα_mean : ∀ b, ∑ u : Fin L → Fin (T + 1), signedComponent ω_blk b u * α b u =
      1 - 2 * η_max := by
    intro b
    have hrew : ∀ u : Fin L → Fin (T + 1),
        signedComponent ω_blk b u * α b u =
          signedComponent ω_blk b u * (if h_blk u = b then (1 : ℝ) else 0) * (2 - 2 * q_b b) -
            signedComponent ω_blk b u := fun u => by
      simp only [α]; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hgood_prob b]
    rw [sum_signedComponent hω_l1 hω_bal b]
    have h1 := hprod_1m b
    linarith
  obtain ⟨hsw_nn, hsw_pt, _, _⟩ :=
    sherstovWeightPoly_spec (m := N) (k := 2 * ell) (even_two_mul ell)
  set Z : ℝ := (Nat.factorial (2 * ell) : ℝ) * (1 - η_max) ^ N
  have hZ_pos : 0 < Z := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1mη_pos
  set δ_sw : ℝ := (1 / 2 : ℝ) ^ d_out
  set κ : ℝ := sherstovWeightPoly (2 * ell) (fun _ : Fin N => 1 - 2 * η_max) / Z
  have hκ_bd : 1 ≤ κ ∧ κ ≤ 1 + δ_sw :=
    dnfBoost_sherstov_kappa hη_max_nn (by linarith) h4_2ell1 hNη_ratio
  let blk : (Fin (N * L) → Fin (T + 1)) → Fin N → Fin L → Fin (T + 1) :=
    fun w v q => w (finProdFinEquiv (v, q))
  let blockEquiv : (Fin (N * L) → Fin (T + 1)) ≃ (Fin N → Fin L → Fin (T + 1)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have hblk_eq : ∀ w, blockEquiv w = blk w := fun w => by funext v q; simp [blockEquiv, blk]
  let Φ₀ : (Fin (N * L) → Fin (T + 1)) → ℝ := fun w =>
    Z⁻¹ * ∑ y : BitString N, ψ y * (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
      sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))
  have hΦ₀_phd : mvPureHighDegree Φ₀ D' := by
    have h := mvPureHighDegree_sherstovReweight (N := N) (L := L) (T := T) h2ell_le ψ hψ_phd
      ω_blk hω_phd α
    rw [← hD'_eq] at h
    exact mvPureHighDegree_smul Z⁻¹ h
  have hslice_mass : ∀ y : BitString N,
      Z⁻¹ * ∑ w : Fin (N * L) → Fin (T + 1),
        (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
          sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) = κ := by
    intro y
    have heq := Fintype.sum_equiv blockEquiv
      (fun w : Fin (N * L) → Fin (T + 1) =>
        (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
          sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)))
      (fun W : Fin N → Fin L → Fin (T + 1) =>
        (∏ v : Fin N, signedComponent ω_blk (y v) (W v)) *
          sherstovWeightPoly (2 * ell) (fun v => α (y v) (W v)))
      (fun w => by simp [hblk_eq w])
    rw [heq, sherstovWeightPoly_expect_prob (fun v u => signedComponent ω_blk (y v) u)
      (fun v => sum_signedComponent hω_l1 hω_bal (y v)) (fun v u => α (y v) u)]
    simp_rw [hα_mean]; simp only [κ]; ring
  have hΦ₀_l1 : ∑ w : Fin (N * L) → Fin (T + 1), |Φ₀ w| ≤ κ := by
    calc ∑ w, |Φ₀ w|
        ≤ ∑ w, Z⁻¹ * ∑ y : BitString N, |ψ y| *
            ((∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (inv_nonneg.mpr hZ_pos.le)
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun v _ => signedComponent_nonneg _ _ _),
            abs_of_nonneg (hsw_nn _ fun v => hα_bd _ _), mul_assoc]
      _ = ∑ y : BitString N, |ψ y| * (Z⁻¹ * ∑ w,
            (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ y : BitString N, |ψ y| * κ := Finset.sum_congr rfl fun y _ => by rw [hslice_mass y]
      _ = κ := by rw [← Finset.sum_mul, ← l1Norm_eq_sum, hψ_l1, one_mul]
  let F : (Fin (N * L) → Fin (T + 1)) → Bool := fun w =>
    g.eval fun v => decide (∃ q : Fin L, 3 ≤ (w (finProdFinEquiv (v, q))).1)
  have hΦ₀_corr : κ * (1 - η_out) - 2 * δ_sw <
      ∑ w : Fin (N * L) → Fin (T + 1), Φ₀ w * signVal (F w) := by
    have hslice_err : ∀ y : BitString N,
        |Z⁻¹ * (∑ w : Fin (N * L) → Fin (T + 1),
            (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) * signVal (F w)) -
          κ * signVal (g.eval y)| ≤ 2 * δ_sw := by
      intro y
      let Good : Finset (Fin (N * L) → Fin (T + 1)) :=
        Finset.univ.filter fun w => ∀ v : Fin N, h_blk (blk w v) = y v
      set S_good := Z⁻¹ * ∑ w ∈ Good,
        (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
          sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))
      set S_bad := Z⁻¹ * ∑ w ∈ Finset.univ \ Good,
        (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
          sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))
      have htot_split : S_good + S_bad = κ := by
        rw [← hslice_mass y]
        simp only [S_good, S_bad, ← mul_add]
        congr 1
        exact Finset.sum_add_sum_compl Good _
      have hSgood_ge1 : 1 ≤ S_good := by
        simp only [S_good]
        have hconst_sw : ∀ w ∈ Good,
            sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) =
              sherstovWeightPoly (2 * ell) (fun v => 1 - 2 * q_b (y v)) := fun w hw => by
          congr 1; funext v
          have hv := (Finset.mem_filter.mp hw).2 v
          simp [α, hv]
        have hsum_good : ∑ w ∈ Good,
              (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
                sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) =
            (∏ v : Fin N, (1 - ε_b (y v))) *
              sherstovWeightPoly (2 * ell) (fun v => 1 - 2 * q_b (y v)) := by
          rw [Finset.sum_congr rfl fun w hw => by rw [hconst_sw w hw], ← Finset.sum_mul]
          congr 1
          rw [Finset.sum_filter]
          have hrew := Fintype.sum_equiv blockEquiv
            (fun w : Fin (N * L) → Fin (T + 1) =>
              if ∀ v : Fin N, h_blk (blk w v) = y v then
                ∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)
              else 0)
            (fun W : Fin N → Fin L → Fin (T + 1) =>
              ∏ v : Fin N, (signedComponent ω_blk (y v) (W v) *
                if h_blk (W v) = y v then (1 : ℝ) else 0))
            (fun w => by
              simp only [hblk_eq w, Finset.prod_mul_distrib]
              by_cases hw : ∀ v : Fin N, h_blk (blk w v) = y v
              · rw [ite_eq_left_iff.mpr fun h => absurd hw h]
                have h1 : (∏ v : Fin N, if h_blk (blk w v) = y v then (1 : ℝ) else 0) = 1 :=
                  Finset.prod_eq_one fun v _ => by simp [hw v]
                rw [h1, mul_one]
              · rw [ite_eq_right_iff.mpr fun h => absurd h hw]
                push Not at hw; obtain ⟨v₀, hv₀⟩ := hw
                have h0 : (∏ v : Fin N, if h_blk (blk w v) = y v then (1 : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])
                rw [h0, mul_zero])
          rw [hrew, ← Fintype.prod_sum (fun v u => signedComponent ω_blk (y v) u *
            if h_blk u = y v then (1 : ℝ) else 0)]
          exact Finset.prod_congr rfl fun v _ => hgood_prob (y v)
        rw [hsum_good]
        have hsw_lo := sherstovWeightPoly_lower_of_prob (even_two_mul ell) (fun v => q_b (y v))
          (fun v => (hqb_bd _).1) (fun v => (hqb_bd _).2.trans (by norm_num))
        have hmul_lo : Z ≤ (∏ v : Fin N, (1 - ε_b (y v))) *
            sherstovWeightPoly (2 * ell) (fun v => 1 - 2 * q_b (y v)) := by
          calc Z = (Nat.factorial (2 * ell) : ℝ) *
                ∏ v : Fin N, ((1 - ε_b (y v)) * (1 - q_b (y v))) := by
                simp only [Z, hprod_1m, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = (∏ v : Fin N, (1 - ε_b (y v))) *
                  ((Nat.factorial (2 * ell) : ℝ) * ∏ v : Fin N, (1 - q_b (y v))) := by
                rw [Finset.prod_mul_distrib]; ring
            _ ≤ (∏ v : Fin N, (1 - ε_b (y v))) *
                  sherstovWeightPoly (2 * ell) (fun v => 1 - 2 * q_b (y v)) :=
                mul_le_mul_of_nonneg_left hsw_lo
                  (Finset.prod_nonneg fun v _ => by linarith [(hεb_bd (y v)).2])
        calc (1 : ℝ) = Z⁻¹ * Z := (inv_mul_cancel₀ hZ_pos.ne').symm
          _ ≤ Z⁻¹ * _ := mul_le_mul_of_nonneg_left hmul_lo (inv_nonneg.mpr hZ_pos.le)
      have hSbad_le : S_bad ≤ δ_sw := by linarith [hκ_bd.2]
      have hdiff_eq : Z⁻¹ * (∑ w : Fin (N * L) → Fin (T + 1),
            (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) * signVal (F w)) -
            κ * signVal (g.eval y) =
          Z⁻¹ * ∑ w ∈ Finset.univ \ Good,
            (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) *
                (signVal (F w) - signVal (g.eval y)) := by
        rw [← hslice_mass y]
        have h1 : Z⁻¹ * (∑ w, (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) * signVal (F w)) -
            Z⁻¹ * (∑ w, (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))) * signVal (g.eval y) =
            Z⁻¹ * ∑ w, (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) *
                (signVal (F w) - signVal (g.eval y)) := by
          rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun w _ => by ring
        rw [h1, ← Finset.sum_add_sum_compl Good]
        have hgood0 : ∑ w ∈ Good,
            (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) *
                (signVal (F w) - signVal (g.eval y)) = 0 :=
          Finset.sum_eq_zero fun w hw => by
            have hFw : F w = g.eval y := by
              simp only [F]; congr 1; funext v; exact (Finset.mem_filter.mp hw).2 v
            rw [hFw, sub_self, mul_zero]
        rw [hgood0, zero_add]; rfl
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
      calc Z⁻¹ * |∑ w ∈ Finset.univ \ Good, _|
          ≤ Z⁻¹ * ∑ w ∈ Finset.univ \ Good,
              |(∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
                sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) *
                  (signVal (F w) - signVal (g.eval y))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hZ_pos.le)
        _ ≤ Z⁻¹ * ∑ w ∈ Finset.univ \ Good,
              (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
                sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) * 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_)
              (inv_nonneg.mpr hZ_pos.le)
            rw [abs_mul, abs_of_nonneg (mul_nonneg
              (Finset.prod_nonneg fun v _ => signedComponent_nonneg _ _ _)
              (hsw_nn _ fun v => hα_bd _ _))]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
              (Finset.prod_nonneg fun v _ => signedComponent_nonneg _ _ _)
              (hsw_nn _ fun v => hα_bd _ _))
            cases F w <;> cases g.eval y <;> norm_num
        _ = 2 * S_bad := by rw [← Finset.sum_mul]; simp only [S_bad]; ring
        _ ≤ 2 * δ_sw := by linarith
    have hdiff_tot : |∑ w, Φ₀ w * signVal (F w) -
          κ * innerSum ψ (fun y => signVal (g.eval y))| ≤ 2 * δ_sw := by
      have hrew : ∑ w, Φ₀ w * signVal (F w) - κ * innerSum ψ (fun y => signVal (g.eval y)) =
          ∑ y : BitString N, ψ y * (Z⁻¹ * (∑ w,
            (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
              sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) * signVal (F w)) -
            κ * signVal (g.eval y)) := by
        simp only [Φ₀, innerSum_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_sub]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : ∑ x : Fin (N * L) → Fin (T + 1),
              Z⁻¹ * (ψ y * (∏ v : Fin N, signedComponent ω_blk (y v) (blk x v)) *
                sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk x v))) * signVal (F x) =
            ψ y * (Z⁻¹ * ∑ w : Fin (N * L) → Fin (T + 1),
              (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
                sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) * signVal (F w)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [h1, Finset.mul_sum, Finset.mul_sum, mul_left_comm κ (ψ y)]
      rw [hrew]
      calc |∑ y : BitString N, ψ y * _|
          ≤ ∑ y : BitString N, |ψ y * _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : BitString N, |ψ y| * |_| := Finset.sum_congr rfl fun y _ => abs_mul _ _
        _ ≤ ∑ y : BitString N, |ψ y| * (2 * δ_sw) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hslice_err y) (abs_nonneg _)
        _ = l1Norm ψ * (2 * δ_sw) := by rw [← Finset.sum_mul, l1Norm_eq_sum]
        _ = 2 * δ_sw := by rw [hψ_l1, one_mul]
    have hκ_pos : 0 < κ := by linarith [hκ_bd.1]
    have hmul := mul_lt_mul_of_pos_left hψ_corr hκ_pos
    linarith [(abs_le.mp hdiff_tot).1]
  set γ : ℝ := mu / 2
  set A : ℝ := ((N + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - η_max) ^ N
  have hγ_nn : 0 ≤ γ := by positivity
  have hA_nn : 0 ≤ A := by positivity
  have htail : ∀ W : ℕ, W_max < W →
      ∑ w : Fin (N * L) → Fin (T + 1) with mvWeight w = W, |Φ₀ w| ≤
        A * Real.exp (-γ * (W : ℝ)) := by
    intro W hW
    have hmgf_y : ∀ y : BitString N,
        ∑ w : Fin (N * L) → Fin (T + 1),
          (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
            Real.exp (mu * (mvWeight w : ℝ)) ≤
          Real.exp ((18 / 5 : ℝ) * ((N * L : ℕ) : ℝ) * mu) := by
      intro y
      have heq := Fintype.sum_equiv blockEquiv
        (fun w : Fin (N * L) → Fin (T + 1) =>
          (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
            Real.exp (mu * (mvWeight w : ℝ)))
        (fun W' : Fin N → Fin L → Fin (T + 1) =>
          ∏ v : Fin N, (signedComponent ω_blk (y v) (W' v) *
            Real.exp (mu * (mvWeight (W' v) : ℝ))))
        (fun w => by
          have hwt : mvWeight w = ∑ v : Fin N, mvWeight (blk w v) := by
            simp only [mvWeight_eq_sum, blk]
            rw [← Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
          rw [hwt, Nat.cast_sum, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
          simp [hblk_eq w])
      rw [heq, ← Fintype.prod_sum (fun v u => signedComponent ω_blk (y v) u *
        Real.exp (mu * (mvWeight u : ℝ)))]
      calc ∏ v : Fin N, ∑ u, signedComponent ω_blk (y v) u * Real.exp (mu * (mvWeight u : ℝ))
          ≤ ∏ _v : Fin N, Real.exp ((18 / 5 : ℝ) * (L : ℝ) * mu) :=
            Finset.prod_le_prod₀
              (fun v _ => Finset.sum_nonneg fun u _ =>
                mul_nonneg (signedComponent_nonneg _ _ _) (Real.exp_nonneg _))
              (fun v _ => hω_mgf (y v))
        _ = Real.exp ((18 / 5 : ℝ) * ((N * L : ℕ) : ℝ) * mu) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
    have hmarkov_y : ∀ y : BitString N,
        ∑ w with mvWeight w = W, ∏ v : Fin N, signedComponent ω_blk (y v) (blk w v) ≤
          Real.exp (-γ * (W : ℝ)) := by
      intro y
      have hm := mvWeight_markov_tail (W := W) (μ := mu)
        (fun w => ∏ v : Fin N, signedComponent ω_blk (y v) (blk w v))
        (fun w => Finset.prod_nonneg fun v _ => signedComponent_nonneg _ _ _)
      have h1 := hm.trans (mul_le_mul_of_nonneg_left (hmgf_y y) (Real.exp_nonneg _))
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have h8MW : 8 * ((N * L : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 8 * (N * L) ≤ W)
      have h2 : mu * ((18 / 5 : ℝ) * ((N * L : ℕ) : ℝ)) ≤ mu * ((W : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hmu_pos.le
      simp only [γ]; linarith
    have hpt_A : ∀ (y : BitString N) (w : Fin (N * L) → Fin (T + 1)),
        Z⁻¹ * sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v)) ≤ A := by
      intro y w
      have h1 := hsw_pt (fun v => α (y v) (blk w v)) (fun v => hα_bd _ _)
      have hfac_ne : (Nat.factorial (2 * ell) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc Z⁻¹ * sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))
          ≤ Z⁻¹ * ((Nat.factorial (2 * ell) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (2 * ell)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hZ_pos.le)
        _ = A := by simp only [Z, A]; field_simp [hfac_ne, h1mη_pos.ne']
    calc ∑ w with mvWeight w = W, |Φ₀ w|
        ≤ ∑ w with mvWeight w = W, ∑ y : BitString N,
            |ψ y| * (A * ∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
          refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hZ_pos.le)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun v _ => signedComponent_nonneg _ _ _),
            abs_of_nonneg (hsw_nn _ fun v => hα_bd _ _)]
          have h1 := hpt_A y w
          have h2 : Z⁻¹ * (|ψ y| * (∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) *
                sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))) =
              |ψ y| * ((Z⁻¹ * sherstovWeightPoly (2 * ell) (fun v => α (y v) (blk w v))) *
                ∏ v : Fin N, signedComponent ω_blk (y v) (blk w v)) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
            (Finset.prod_nonneg fun v _ => signedComponent_nonneg _ _ _)) (abs_nonneg _)
      _ = A * ∑ y : BitString N, |ψ y| *
            ∑ w with mvWeight w = W, ∏ v : Fin N, signedComponent ω_blk (y v) (blk w v) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ A * ∑ y : BitString N, |ψ y| * Real.exp (-γ * (W : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmarkov_y y) (abs_nonneg _))
            hA_nn
      _ = A * Real.exp (-γ * (W : ℝ)) := by
          rw [← Finset.sum_mul, ← l1Norm_eq_sum, hψ_l1, one_mul]
  obtain ⟨Φ, hΦ_supp, hΦ_phd, hΦ_err⟩ :=
    truncate_frequency_dual hD'_pos hDW hA_nn hγ_nn hstep Φ₀ hΦ₀_phd htail
  have hΦ_err_small : ∑ w, |Φ w - Φ₀ w| ≤ δ_sw := hΦ_err.trans herr_bound
  have hΦ_l1 : ∑ w, |Φ w| ≤ κ + δ_sw := by
    have htri : ∑ w, |Φ w| ≤ ∑ w, |Φ₀ w| + ∑ w, |Φ w - Φ₀ w| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have := abs_add_le (Φ₀ w) (Φ w - Φ₀ w)
      simpa [add_sub_cancel] using this
    linarith
  have hΦ_corr : κ * (1 - η_out) - 3 * δ_sw < ∑ w, Φ w * signVal (F w) := by
    have hdiff : |∑ w, Φ w * signVal (F w) - ∑ w, Φ₀ w * signVal (F w)| ≤ δ_sw := by
      have hrew : ∑ w, Φ w * signVal (F w) - ∑ w, Φ₀ w * signVal (F w) =
          ∑ w, (Φ w - Φ₀ w) * signVal (F w) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
      rw [hrew]
      calc |∑ w, (Φ w - Φ₀ w) * signVal (F w)|
          ≤ ∑ w, |(Φ w - Φ₀ w) * signVal (F w)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w, |Φ w - Φ₀ w| := Finset.sum_congr rfl fun w _ => by simp [abs_mul]
        _ ≤ δ_sw := hΦ_err_small
    linarith [(abs_le.mp hdiff).1]
  have hcorr_gt : (1 - ε_new) * (∑ w, |Φ w|) < ∑ w, Φ w * signVal (F w) := by
    have hε_nn : 0 ≤ 1 - ε_new := by linarith
    have h1 : (1 - ε_new) * (∑ w, |Φ w|) ≤ (1 - ε_new) * (κ + δ_sw) :=
      mul_le_mul_of_nonneg_left hΦ_l1 hε_nn
    have h2 : (1 - ε_new) * (κ + δ_sw) ≤ κ * (1 - η_out) - 3 * δ_sw := by
      have hδnn : 0 ≤ δ_sw := by positivity
      have hε_pos : 0 ≤ ε_new := by linarith
      have ha : (1 - ε_new) * δ_sw ≤ δ_sw := by
        have : 0 ≤ ε_new * δ_sw := mul_nonneg hε_pos hδnn
        linarith
      have hb : 4 * δ_sw ≤ κ * (ε_new - η_out) := by
        calc 4 * δ_sw = 1 * (4 * δ_sw) := (one_mul _).symm
          _ ≤ κ * (4 * δ_sw) := mul_le_mul_of_nonneg_right hκ_bd.1 (by linarith)
          _ ≤ κ * (ε_new - η_out) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith [hκ_bd.1])
      linarith
    linarith
  exact ⟨Φ, hΦ_supp, hΦ_phd, hcorr_gt⟩

/-- **Single-stage DNF approximate degree boosting theorem**:
given a monotone `k`-DNF `g` on `Fin N` and a normalized dual `ψ` of pure high degree `> d_out`
with error `< η_out`, constructs a monotone `(3 t k)`-DNF `g'` on `Fin (boostDim t N)` and a
normalized dual `ψ'` of pure high degree `> D'` with `(256 D')^3 ≥ d_out^2 * N * boostBlockLen N`
and error `< ε_new` whenever `η_out + 4 * 2^(-d_out) ≤ ε_new`. -/
theorem sherstov_dnf_boost_step {t N k d_out : ℕ} {η_out ε_new : ℝ}
    (ht : 4 ≤ t) (hN : 2 ^ 10 ≤ N) (hd_lo : 4 ≤ d_out) (hd_hi : d_out ≤ N)
    (hm_lo : 10 ≤ Nat.log 2 (N * boostBlockLen N / d_out) / 3)
    (hm_gap : 5 * Nat.clog 2 N + 6 ≤ 2 ^ (Nat.log 2 (N * boostBlockLen N / d_out) / 3 - 2))
    {g : DNF (Fin N)} (hmono : IsMonotoneDNF g) (hg_w : ∀ u ∈ g, u.length ≤ k)
    {ψ : BitString N → ℝ} (hψ_l1 : l1Norm ψ = 1) (hψ_phd : PureHighDegree ψ d_out)
    (hη_nn : 0 ≤ η_out) (hψ_corr : 1 - η_out < innerSum ψ (fun y => signVal (g.eval y)))
    (hε_lo : η_out + 4 * (1 / 2 : ℝ) ^ d_out ≤ ε_new) (hε_hi : ε_new ≤ 1) :
    ∃ (g' : DNF (Fin (boostDim t N))) (D' : ℕ) (ψ' : BitString (boostDim t N) → ℝ),
      IsMonotoneDNF g' ∧
      g'.length ≤ g.length * (boostBlockLen N * (boostWeightCutoff N) ^ 3) ^ k ∧
      (∀ u ∈ g', u.length ≤ k * (3 * t)) ∧
      d_out ^ 2 * (N * boostBlockLen N) ≤ (256 * D') ^ 3 ∧
      l1Norm ψ' = 1 ∧
      PureHighDegree ψ' D' ∧
      1 - ε_new < innerSum ψ' (fun x => signVal (g'.eval x)) := by
  set L := boostBlockLen N
  set W_max := boostWeightCutoff N
  set B := boostBase t N
  set M := N * L
  set m := Nat.log 2 (M / d_out) / 3
  set c_B := 2 ^ (m + 7)
  set d_in := 2 ^ (m - 6)
  set T := c_B * d_in ^ 2
  set ell := d_out / 4
  have hB1 : 1 ≤ B := one_le_boostBase t N
  have hM_le_Bt : M + 1 ≤ B ^ t := le_boostBase_pow (by omega)
  have hL_ge : 128 ≤ L := by simp only [L, boostBlockLen_eq]; omega
  have hL_le_N : L ≤ N := boostBlockLen_le_self hN
  have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
  have hW_eq : W_max = 8 * M := by simp only [W_max, boostWeightCutoff_eq, M, L]; ring
  have h3m_le : 2 ^ (3 * m) ≤ M / d_out :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ 3)).trans
      (Nat.pow_log_le_self 2 (by
        have hleM : d_out ≤ M := hd_hi.trans (Nat.le_mul_of_pos_right N (by omega))
        have hpos : 0 < M / d_out := Nat.div_pos hleM (by omega)
        omega))
  have hM_lt_3m3 : M < d_out * 2 ^ (3 * m + 3) := by
    have hlog_lt : Nat.log 2 (M / d_out) < 3 * m + 3 := by
      have hdiv := Nat.div_add_mod (Nat.log 2 (M / d_out)) 3
      have hmod := Nat.mod_lt (Nat.log 2 (M / d_out)) (show 0 < 3 by norm_num)
      omega
    have hq_lt : M / d_out < 2 ^ (3 * m + 3) :=
      (Nat.lt_pow_succ_log_self (by norm_num) (M / d_out)).trans_le
        (Nat.pow_le_pow_right (by norm_num) hlog_lt)
    have hdiv_eq := Nat.div_add_mod M d_out
    have hmod_lt := Nat.mod_lt M (show 0 < d_out by omega)
    have hmul : d_out * (M / d_out) + d_out ≤ d_out * 2 ^ (3 * m + 3) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left d_out hq_lt
    omega
  have hc_ge : 100 * 3 ^ 2 ≤ c_B := by
    calc 100 * 3 ^ 2 ≤ 2 ^ 17 := by norm_num
      _ ≤ 2 ^ (m + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd_in_ge : 16 ≤ d_in := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (m - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2ell_le : 2 * ell ≤ d_out := by omega
  have h3_2ell1 : d_out ≤ 3 * (2 * ell + 1) := by omega
  have h4_2ell1 : d_out ≤ 4 * (2 * ell + 1) := by omega
  -- Construct boosted monotone DNF `g'`
  let h_dnf : Fin N → DNF (Fin (W_max * (t * B))) := blockThr3DNF hB1 W_max t N L
  let g_raw : DNF (Fin (W_max * (t * B))) := substMonotoneDNF g h_dnf
  have hg'_mono : IsMonotoneDNF g_raw :=
    isMonotoneDNF_substMonotoneDNF fun v => isMonotoneDNF_blockThr3DNF hB1 W_max t N L v
  have hg'_len : g_raw.length ≤ g.length * (L * W_max ^ 3) ^ k :=
    length_substMonotoneDNF_le (Nat.mul_pos (by omega) (pow_pos (by omega : 0 < W_max) 3)) hg_w
      fun v => length_blockThr3DNF_le hB1 W_max t N L v
  have hg'_width : ∀ u ∈ g_raw, u.length ≤ k * (3 * t) :=
    width_substMonotoneDNF_le hg_w fun v => width_blockThr3DNF_le hB1 W_max t N L v
  -- Block inner dual `ω_blk` on `Fin L → Fin (T + 1)`
  let lam : Fin (T + 1) → ℝ := fun t_idx => familyBDual 3 c_B d_in t_idx.1
  let ω_blk : (Fin L → Fin (T + 1)) → ℝ := fun u =>
    (1 / 2 : ℝ) * ((∏ q : Fin L, signedComponent lam false (u q)) -
      (∏ q : Fin L, signedComponent lam true (u q)))
  let h_blk : (Fin L → Fin (T + 1)) → Bool := fun u => decide (∃ q : Fin L, 3 ≤ (u q).1)
  set mu : ℝ := 1 / (4 * (c_B : ℝ) * (d_in : ℝ))
  set mu : ℝ := 1 / (4 * (c_B : ℝ) * (d_in : ℝ))
  obtain ⟨hω_l1, hω_phd, _, _, hε0_le, hε1_le, hω_mgf⟩ :=
    blockFamilyBDual_spec (L := L) (c_B := c_B) (d_in := d_in) (by omega) hc_ge (by omega)
  have hω_l1' : ∑ u, |ω_blk u| = 1 := hω_l1
  have hω_phd' : mvPureHighDegree ω_blk (d_in + 2) := hω_phd
  have hω_bal : ∑ u : Fin L → Fin (T + 1), ω_blk u = 0 := by
    have h0 := (mvPureHighDegree_iff_monomial ω_blk).mp hω_phd' 0 (by simp)
    simpa using h0
  set ε_0 : ℝ := ∑ u, signedComponent ω_blk false u * (if h_blk u = true then (1 : ℝ) else 0)
  set ε_1 : ℝ := ∑ u, signedComponent ω_blk true u * (if h_blk u = false then (1 : ℝ) else 0)
  set η_max : ℝ := max ε_0 ε_1
  have hε0_nn : 0 ≤ ε_0 := Finset.sum_nonneg fun u _ =>
    mul_nonneg (signedComponent_nonneg _ _ _) (by split_ifs <;> norm_num)
  have hε1_nn : 0 ≤ ε_1 := Finset.sum_nonneg fun u _ =>
    mul_nonneg (signedComponent_nonneg _ _ _) (by split_ifs <;> norm_num)
  have hη_max_nn : 0 ≤ η_max := le_trans hε0_nn (le_max_left _ _)
  have h9000_ε0 : 9000 * (N : ℝ) * ε_0 ≤ (d_out : ℝ) := by
    have hcb3 : (262144 : ℝ) * (M : ℝ) ≤ (d_out : ℝ) * (c_B : ℝ) ^ 3 := by
      have hnat : 262144 * M ≤ d_out * c_B ^ 3 := by
        have h1 : c_B ^ 3 = 262144 * 2 ^ (3 * m + 3) := by
          simp only [c_B, ← pow_mul]
          rw [show 262144 = 2 ^ 18 by norm_num, ← pow_add]; congr 1; omega
        rw [h1]
        calc 262144 * M ≤ 262144 * (d_out * 2 ^ (3 * m + 3)) :=
              Nat.mul_le_mul_left _ hM_lt_3m3.le
          _ = d_out * (262144 * 2 ^ (3 * m + 3)) := by ring
      exact_mod_cast hnat
    have h1 : 9000 * (N : ℝ) * ε_0 ≤ 81000 * (M : ℝ) / (c_B : ℝ) ^ 3 := by
      calc 9000 * (N : ℝ) * ε_0 ≤ 9000 * (N : ℝ) * (9 * (L : ℝ) / (c_B : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hε0_le (by positivity)
        _ = 81000 * (M : ℝ) / (c_B : ℝ) ^ 3 := by simp only [M, Nat.cast_mul]; ring
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hMnn : (81000 : ℝ) * (M : ℝ) ≤ 262144 * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg M)
    linarith [hMnn, hcb3]
  have h9000_ε1 : 9000 * (N : ℝ) * ε_1 ≤ (d_out : ℝ) := by
    have h78 : (7 / 8 : ℝ) ^ L ≤ 1 / (65536 * (N : ℝ)) := by
      have h8 : (7 / 8 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
      have hpow : (7 / 8 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 N + 16) := by
        calc (7 / 8 : ℝ) ^ L = ((7 / 8 : ℝ) ^ 8) ^ (Nat.clog 2 N + 16) := by
              simp only [L, boostBlockLen_eq, ← pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 N + 16) := pow_le_pow_left₀ (by norm_num) h8 _
      have hN_le : 65536 * (N : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 N + 16) := by
        have hnat : 65536 * N ≤ 2 ^ (Nat.clog 2 N + 16) := by
          rw [pow_add, show 2 ^ 16 = 65536 by norm_num, mul_comm (2 ^ Nat.clog 2 N) 65536]
          exact Nat.mul_le_mul_left 65536 (Nat.le_pow_clog (by norm_num : 1 < 2) N)
        exact_mod_cast hnat
      refine hpow.trans ?_
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact hN_le
    have h1 : 9000 * (N : ℝ) * ε_1 ≤ 9000 / 65536 := by
      calc 9000 * (N : ℝ) * ε_1 ≤ 9000 * (N : ℝ) * (1 / (65536 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (hε1_le.trans h78) (by positivity)
        _ = 9000 / 65536 := by
            have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hNne]
    have hd1 : (1 : ℝ) ≤ (d_out : ℝ) := by exact_mod_cast (by omega : 1 ≤ d_out)
    linarith
  have h9000_η : 9000 * (N : ℝ) * η_max ≤ (d_out : ℝ) := by
    simp only [η_max]; rcases max_choice ε_0 ε_1 with h | h <;> rw [h]
    · exact h9000_ε0
    · exact h9000_ε1
  have hη_max_le : η_max ≤ 1 / 9000 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdN : (d_out : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd_hi
    have h1 : (N : ℝ) * (9000 * η_max) ≤ (N : ℝ) * 1 := by linarith [h9000_η, hdN]
    have h2 : 9000 * η_max ≤ 1 := le_of_mul_le_mul_left h1 hNpos
    linarith
  have hNη_ratio : Real.exp 1 * (N : ℝ) * η_max ≤ (1 / 1000 : ℝ) * ((2 * ell + 1 : ℕ) : ℝ) := by
    have he3 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
    have h3e : (d_out : ℝ) ≤ 3 * ((2 * ell + 1 : ℕ) : ℝ) := by exact_mod_cast h3_2ell1
    have h1 : Real.exp 1 * (N : ℝ) * η_max ≤ 3 * (N : ℝ) * η_max :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he3 (Nat.cast_nonneg N)) hη_max_nn
    linarith
  have h1mη_pos : 0 < (1 - η_max) ^ N := pow_pos (by linarith) N
  have h1mη_ge : Real.exp (-(2 * (N : ℝ) * η_max)) ≤ (1 - η_max) ^ N := by
    have h1 := exp_neg_two_mul_le_one_sub hη_max_nn (by linarith)
    calc Real.exp (-(2 * (N : ℝ) * η_max)) = (Real.exp (-2 * η_max)) ^ N := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - η_max) ^ N := pow_le_pow_left₀ (Real.exp_nonneg _) h1 N
  set D' := (d_out + 1 - 2 * ell) * (d_in + 3) - 1
  have hD'_pos : 1 ≤ D' := by
    have h1 : 2 ≤ d_out + 1 - 2 * ell := by omega
    have h2 : 4 ≤ d_in + 3 := by omega
    have := Nat.mul_le_mul h1 h2; omega
  have hD'_cube : d_out ^ 2 * M ≤ (256 * D') ^ 3 := by
    have h2D : d_out * d_in ≤ 2 * D' := by
      have h1 : d_out + 1 ≤ 2 * (d_out + 1 - 2 * ell) := by omega
      have h2 := Nat.mul_le_mul h1 (show d_in + 3 ≤ d_in + 3 from le_rfl)
      have h3 : d_out * d_in + 2 ≤ (d_out + 1) * (d_in + 3) := by
        rw [add_mul, mul_add, one_mul]; omega
      have h4 : 2 * (d_out + 1 - 2 * ell) * (d_in + 3) =
          2 * ((d_out + 1 - 2 * ell) * (d_in + 3)) := by ring
      have h5 : 1 ≤ (d_out + 1 - 2 * ell) * (d_in + 3) := Nat.mul_pos (by omega) (by omega)
      omega
    have h256 : 2 * d_out * 2 ^ m ≤ 256 * D' := by
      have hpow : 128 * d_in = 2 * 2 ^ m := by
        simp only [d_in]
        rw [show 128 = 2 ^ 7 by norm_num, ← pow_add, show 2 * 2 ^ m = 2 ^ (m + 1) by
          rw [pow_succ']]
        congr 1; omega
      calc 2 * d_out * 2 ^ m = d_out * (128 * d_in) := by rw [hpow]; ring
        _ = 128 * (d_out * d_in) := by ring
        _ ≤ 128 * (2 * D') := Nat.mul_le_mul_left 128 h2D
        _ = 256 * D' := by ring
    calc d_out ^ 2 * M ≤ d_out ^ 2 * (d_out * 2 ^ (3 * m + 3)) :=
          Nat.mul_le_mul_left _ hM_lt_3m3.le
      _ = (2 * d_out * 2 ^ m) ^ 3 := by rw [pow_add, mul_comm 3 m, pow_mul]; ring
      _ ≤ (256 * D') ^ 3 := Nat.pow_le_pow_left h256 3
  have hD'_le : D' ≤ 2 * d_out * d_in := by
    have h1 : d_out + 1 - 2 * ell ≤ d_out := by omega
    have h2 : d_in + 3 ≤ 2 * d_in := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : d_out * (2 * d_in) = 2 * d_out * d_in := by ring
    simp only [D']; omega
  have hstep_nat : 3 * D' * (16 * c_B * d_in) ≤ W_max := by
    have hpow : c_B * d_in ^ 2 = 2 ^ (3 * m - 5) := by
      simp only [c_B, d_in, ← pow_mul, ← pow_add]; congr 1; omega
    have hmul : 3 * D' * (16 * c_B * d_in) ≤ 96 * d_out * (c_B * d_in ^ 2) := by
      have : 3 * D' ≤ 6 * d_out * d_in := by
        calc 3 * D' ≤ 3 * (2 * d_out * d_in) := Nat.mul_le_mul_left 3 hD'_le
          _ = 6 * d_out * d_in := by ring
      calc 3 * D' * (16 * c_B * d_in) ≤ (6 * d_out * d_in) * (16 * c_B * d_in) :=
            Nat.mul_le_mul_right _ this
        _ = 96 * d_out * (c_B * d_in ^ 2) := by ring
    rw [hpow] at hmul
    have h3m_eq : 32 * 2 ^ (3 * m - 5) = 2 ^ (3 * m) := by
      rw [show 32 = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    have hle_M : d_out * 2 ^ (3 * m) ≤ M :=
      (Nat.mul_le_mul_left d_out h3m_le).trans (Nat.mul_div_le M d_out)
    have h3M : 96 * d_out * 2 ^ (3 * m - 5) ≤ 3 * M := by
      calc 96 * d_out * 2 ^ (3 * m - 5) = 3 * (d_out * (32 * 2 ^ (3 * m - 5))) := by ring
        _ = 3 * (d_out * 2 ^ (3 * m)) := by rw [h3m_eq]
        _ ≤ 3 * M := Nat.mul_le_mul_left 3 hle_M
    omega
  have hDW : 2 * D' ≤ W_max := by
    have h1 : 1 ≤ 16 * c_B * d_in := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
    have h2 : 2 * D' ≤ 3 * D' * (16 * c_B * d_in) :=
      (show 2 * D' ≤ 3 * D' by omega).trans (Nat.le_mul_of_pos_right _ h1)
    exact h2.trans hstep_nat
  have hstep : 3 * (D' : ℝ) / (W_max : ℝ) ≤ (mu / 2) / 2 := by
    have hWpos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : 3 * (D' : ℝ) * (16 * (c_B : ℝ) * (d_in : ℝ)) ≤ (W_max : ℝ) := by
      exact_mod_cast hstep_nat
    have hγeq : (mu / 2) / 2 = 1 / (16 * (c_B : ℝ) * (d_in : ℝ)) := by simp only [mu]; ring
    rw [hγeq, div_le_div_iff₀ hWpos (by positivity)]
    linarith
  have herr_bound :
      2 * (((N + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - η_max) ^ N) * ((M * T + 1 : ℕ) : ℝ) *
        Real.exp (-((mu / 2) / 2) * (W_max : ℝ)) ≤ (1 / 2 : ℝ) ^ d_out := by
    have hA_exp : ((N + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - η_max) ^ N ≤
        Real.exp (((Nat.clog 2 N + 2) * d_out : ℕ) : ℝ) := by
      have hNp1 : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 N + 1) := by
        have h1 : N + 1 ≤ 2 * N := by omega
        have h2 : 2 * N ≤ 2 ^ (Nat.clog 2 N + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num : 1 < 2) N)
        exact_mod_cast h1.trans h2
      have hnum : ((N + 1 : ℕ) : ℝ) ^ (2 * ell) ≤
          Real.exp (((Nat.clog 2 N + 1) * d_out : ℕ) : ℝ) := by
        calc ((N + 1 : ℕ) : ℝ) ^ (2 * ell)
            ≤ ((2 : ℝ) ^ (Nat.clog 2 N + 1)) ^ (2 * ell) := pow_le_pow_left₀ (by positivity) hNp1 _
          _ = (2 : ℝ) ^ ((Nat.clog 2 N + 1) * (2 * ell)) := by rw [← pow_mul]
          _ ≤ (2 : ℝ) ^ ((Nat.clog 2 N + 1) * d_out) :=
              pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h2ell_le)
          _ ≤ Real.exp (((Nat.clog 2 N + 1) * d_out : ℕ) : ℝ) := two_pow_le_exp_nat _
      have hden : ((1 - η_max) ^ N)⁻¹ ≤ Real.exp (d_out : ℝ) := by
        calc ((1 - η_max) ^ N)⁻¹ ≤ (Real.exp (-(2 * (N : ℝ) * η_max)))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) h1mη_ge
          _ = Real.exp (2 * (N : ℝ) * η_max) := by rw [Real.exp_neg, inv_inv]
          _ ≤ Real.exp (d_out : ℝ) := Real.exp_le_exp.mpr (by linarith)
      have hexp_eq : (((Nat.clog 2 N + 2) * d_out : ℕ) : ℝ) =
          (((Nat.clog 2 N + 1) * d_out : ℕ) : ℝ) + (d_out : ℝ) := by push_cast; ring
      rw [hexp_eq, Real.exp_add, div_eq_mul_inv]
      exact mul_le_mul hnum hden (inv_nonneg.mpr h1mη_pos.le) (Real.exp_nonneg _)
    have hMT_exp : 2 * ((M * T + 1 : ℕ) : ℝ) ≤ Real.exp ((4 * Nat.clog 2 N + 2 : ℕ) : ℝ) := by
      have hT_le_M : T ≤ M := by
        have h1 : T = 2 ^ (3 * m - 5) := by
          simp only [T, c_B, d_in, ← pow_mul, ← pow_add]; congr 1; omega
        rw [h1]
        exact (Nat.pow_le_pow_right (by norm_num) (by omega : 3 * m - 5 ≤ 3 * m)).trans
          (h3m_le.trans (Nat.div_le_self M d_out))
      have hM_le_N2 : M ≤ N ^ 2 := by
        calc M = N * L := rfl
          _ ≤ N * N := Nat.mul_le_mul_left N hL_le_N
          _ = N ^ 2 := by ring
      have hprod : 2 * (M * T + 1) ≤ 2 ^ (4 * Nat.clog 2 N + 2) := by
        have hMT : M * T + 1 ≤ 2 * N ^ 4 := by
          have h1 : M * T ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul hM_le_N2 (hT_le_M.trans hM_le_N2)
          have h2 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N (by omega)
          have h3 : N ^ 2 * N ^ 2 = N ^ 4 := by ring
          omega
        have hN4 : N ^ 4 ≤ 2 ^ (4 * Nat.clog 2 N) := by
          rw [mul_comm 4, pow_mul]
          exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) N) 4
        calc 2 * (M * T + 1) ≤ 2 * (2 * N ^ 4) := Nat.mul_le_mul_left 2 hMT
          _ = 4 * N ^ 4 := by ring
          _ ≤ 4 * 2 ^ (4 * Nat.clog 2 N) := Nat.mul_le_mul_left 4 hN4
          _ = 2 ^ (4 * Nat.clog 2 N + 2) := by rw [pow_add, show 2 ^ 2 = 4 by norm_num, mul_comm]
      have hcast : 2 * ((M * T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * Nat.clog 2 N + 2) := by
        exact_mod_cast hprod
      exact hcast.trans (two_pow_le_exp_nat _)
    have hγW_ge : ((d_out * 2 ^ (m - 2) : ℕ) : ℝ) ≤ ((mu / 2) / 2) * (W_max : ℝ) := by
      have hγeq : (mu / 2) / 2 = 1 / (16 * (c_B : ℝ) * (d_in : ℝ)) := by simp only [mu]; ring
      rw [hγeq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hnat : d_out * 2 ^ (m - 2) * (16 * c_B * d_in) ≤ W_max := by
        have hpow : 2 ^ (m - 2) * (16 * c_B * d_in) = 8 * 2 ^ (3 * m) := by
          simp only [c_B, d_in]
          rw [show 16 = 2 ^ 4 by norm_num, show 8 = 2 ^ 3 by norm_num]
          simp only [← pow_add]; congr 1; omega
        have hle_M : d_out * 2 ^ (3 * m) ≤ M :=
          (Nat.mul_le_mul_left d_out h3m_le).trans (Nat.mul_div_le M d_out)
        calc d_out * 2 ^ (m - 2) * (16 * c_B * d_in)
            = d_out * (2 ^ (m - 2) * (16 * c_B * d_in)) := by ring
          _ = 8 * (d_out * 2 ^ (3 * m)) := by rw [hpow]; ring
          _ ≤ 8 * M := Nat.mul_le_mul_left 8 hle_M
          _ = W_max := hW_eq.symm
      exact_mod_cast hnat
    have hgap : (((Nat.clog 2 N + 2) * d_out : ℕ) : ℝ) + ((4 * Nat.clog 2 N + 2 : ℕ) : ℝ) +
        (d_out : ℝ) ≤ ((mu / 2) / 2) * (W_max : ℝ) := by
      refine le_trans ?_ hγW_ge
      have hnat : (Nat.clog 2 N + 2) * d_out + (4 * Nat.clog 2 N + 2) + d_out ≤
          d_out * 2 ^ (m - 2) := by
        have h1 : 4 * Nat.clog 2 N + 2 ≤ (4 * Nat.clog 2 N + 2) * d_out :=
          Nat.le_mul_of_pos_right _ (by omega)
        have h2 : (5 * Nat.clog 2 N + 6) * d_out ≤ d_out * 2 ^ (m - 2) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left d_out hm_gap
        have h3 : (5 * Nat.clog 2 N + 6) * d_out =
            (Nat.clog 2 N + 2) * d_out + (4 * Nat.clog 2 N + 2) * d_out + 2 * d_out := by ring
        omega
      have hcast : (((Nat.clog 2 N + 2) * d_out + (4 * Nat.clog 2 N + 2) + d_out : ℕ) : ℝ) ≤
          ((d_out * 2 ^ (m - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    calc 2 * (((N + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - η_max) ^ N) * ((M * T + 1 : ℕ) : ℝ) *
          Real.exp (-((mu / 2) / 2) * (W_max : ℝ))
        = (((N + 1 : ℕ) : ℝ) ^ (2 * ell) / (1 - η_max) ^ N) * (2 * ((M * T + 1 : ℕ) : ℝ)) *
            Real.exp (-((mu / 2) / 2) * (W_max : ℝ)) := by ring
      _ ≤ Real.exp (((Nat.clog 2 N + 2) * d_out : ℕ) : ℝ) *
            Real.exp ((4 * Nat.clog 2 N + 2 : ℕ) : ℝ) *
            Real.exp (-((mu / 2) / 2) * (W_max : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA_exp hMT_exp (by positivity) (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ = Real.exp ((((Nat.clog 2 N + 2) * d_out : ℕ) : ℝ) +
            ((4 * Nat.clog 2 N + 2 : ℕ) : ℝ) - ((mu / 2) / 2) * (W_max : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(d_out : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ((2 : ℝ) ^ d_out)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (two_pow_le_exp_nat d_out)
      _ = (1 / 2 : ℝ) ^ d_out := by rw [one_div_pow, one_div]
  obtain ⟨Φ, hΦ_supp, hΦ_phd, hcorr_gt⟩ :=
    dnfBoost_dual_assembly h2ell_le h4_2ell1 rfl hD'_pos hDW (by omega) hψ_l1 hψ_phd hη_nn
      hψ_corr hε_lo hε_hi hω_l1' hω_phd' hω_bal rfl rfl hε0_nn hε1_nn hη_max_le hNη_ratio
      (by positivity) hω_mgf hstep herr_bound
  -- Deduce `D' < signApproxDegree (1 - ε_new) (fun x => g_raw.eval x)` and extract dual `ψ'`
  let F_freq : (Fin M → ℕ) → Bool := fun w =>
    g.eval fun v => decide (∃ q : Fin L, 3 ≤ w (finProdFinEquiv (v, q)))
  have hε_nn : 0 ≤ 1 - ε_new := by linarith
  have hD'_lt : D' < signApproxDegree (1 - ε_new) (fun x => g_raw.eval x) := by
    by_contra hle; push Not at hle
    obtain ⟨p, hp_deg, hp_err⟩ :=
      exists_mem_lowDegree_signApproxDegree hε_nn (fun x => g_raw.eval x)
    have happrox_enc : ∀ f : Fin W_max → Fin (M + 1),
        |p (encTuple (baseBCode hB1 t M) f) -
          signVal (F_freq (fun r : Fin M => tupleFreq f r.castSucc))| ≤ 1 - ε_new := by
      intro f
      have hev : g_raw.eval (encTuple (baseBCode hB1 t M) f) =
          F_freq (fun r : Fin M => tupleFreq f r.castSucc) := by
        simp only [g_raw, F_freq, eval_substMonotoneDNF hmono h_dnf]
        exact congrArg (fun b => g.eval b)
          (funext fun v => eval_blockThr3DNF_encTuple hB1 hM_le_Bt v f)
      simpa only [hev] using hp_err (encTuple (baseBCode hB1 t M) f)
    obtain ⟨Q, hQ_deg, hQ_err⟩ :=
      baseBUnary_mvPoly_of_lowDegree (T := T) hB1 F_freq (lowDegree_mono hle hp_deg) happrox_enc
    exact mvDual_contradicts_mvApprox hΦ_supp hΦ_phd hQ_deg hQ_err hcorr_gt
  obtain ⟨ψ', hψ'_phd, hψ'_l1, hψ'_corr⟩ :=
    (lt_signApproxDegree_iff hε_nn (fun x => g_raw.eval x)).mp hD'_lt
  exact ⟨g_raw, D', ψ', hg'_mono, hg'_len, hg'_width, hD'_cube, hψ'_l1, hψ'_phd, hψ'_corr⟩

end PaperLib.QueryComplexity
