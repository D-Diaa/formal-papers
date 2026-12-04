module

public import PaperLib.NumberTheory.MultipleZeta.ZetaStarOrder
public import PaperLib.NumberTheory.MultipleZeta.HeightOneIdentity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.PiLex
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Constant-Sequence Evaluations, Order Reversal, and Bijection for Infinite MZSVs

This module builds on `PaperLib.NumberTheory.MultipleZeta.ZetaStarOrder` and
`PaperLib.NumberTheory.MultipleZeta.HeightOneIdentity` to establish the constant-sequence
evaluations, strict lexicographic order reversal, and bijection onto $(1, +\infty)$ for infinite
multiple zeta-star values under standard Lean axioms:
* series expansion and telescoping product limit $F_m(s) \to A_s = \eta(\{s\}^\infty)$ for
  $s \ge 2$, strict inequality $F_m(s) < A_s$ for all $m \in \mathbb{N}$, exact evaluation
  $A_2 = 2$, sharp upper bound $A_s - 1 < (2^{s-1} - 1)^{-1}$ for $s \ge 3$, strict monotonicity
  $A_{s+1} < A_s$ for $s \ge 2$, and spine evaluation
  $U_r = \eta(2, \{1\}^r, 2, \{1\}^\infty) = (r + 2)\,\zeta(r + 3) \to +\infty$;
* strict finite-prefix lower bound $\zeta^\star(P) < \eta(P, k)$, pointwise comparison, tail
  bracketing by constant sequences, and strict lexicographic order reversal $\eta(k) < \eta(k')$
  at the first differing coordinate $k'_r < k_r$;
* strict positivity $1 < \eta(k)$ for all $k \in \mathcal{T}$, greedy construction proving
  surjectivity onto $(1, +\infty)$, and the canonical equivalence
  `MultipleZeta.infMultipleZetaStarEquiv` between $\mathcal{T}$ and $(1, +\infty)$.

## Main declarations

- `MultipleZeta.hasSum_infMultipleZetaStar_constSeq`,
  `MultipleZeta.tendsto_tailProdFactor_constSeq`, `MultipleZeta.tailProdFactor_lt_constSeq`,
  `MultipleZeta.infMultipleZetaStar_constSeq_two`,
  `MultipleZeta.one_lt_infMultipleZetaStar_constSeq`,
  `MultipleZeta.infMultipleZetaStar_constSeq_le_two`,
  `MultipleZeta.infMultipleZetaStar_constSeq_sub_one_lt`,
  `MultipleZeta.strictAnti_infMultipleZetaStar_constSeq`,
  `MultipleZeta.infMultipleZetaStar_spine_eq`,
  `MultipleZeta.tendsto_infMultipleZetaStar_spine_atTop`: constant-sequence evaluations $A_s$
  and spine divergence $U_r \to +\infty$
- `MultipleZeta.multipleZetaStar_lt_infMultipleZetaStar`,
  `MultipleZeta.infMultipleZetaStar_le_of_forall_le`,
  `MultipleZeta.infMultipleZetaStar_lt_of_firstDiff`,
  `MultipleZeta.infMultipleZetaStar_prepend_lt_of_lt`,
  `MultipleZeta.infMultipleZetaStar_prepend_le_constSeq`,
  `MultipleZeta.infMultipleZetaStar_constSeq_le_prepend`,
  `MultipleZeta.strictAntiOn_infMultipleZetaStar`,
  `MultipleZeta.strictAntiOn_infMultipleZetaStar_lex`,
  `MultipleZeta.injOn_infMultipleZetaStar`: prefix-tail bounds and strict lexicographic order
  reversal on $\mathcal{T}$
- `MultipleZeta.one_lt_infMultipleZetaStar`, `MultipleZeta.surjOn_infMultipleZetaStar_Ioi`,
  `MultipleZeta.bijOn_infMultipleZetaStar_Ioi`, `MultipleZeta.infMultipleZetaStarEquiv`,
  `MultipleZeta.infMultipleZetaStarEquiv_apply`,
  `MultipleZeta.infMultipleZetaStarEquiv_symm_apply`: bijection
  $\eta : \mathcal{T} \xrightarrow{\sim} (1, +\infty)$
-/

@[expose] public section

namespace MultipleZeta

open Filter
open scoped Topology

/-! ### Constant-Sequence Evaluations and Spine Divergence -/

section ConstantSequenceAndSpine

private lemma prependSeq_singleton_constSeq (s : ℕ) :
    prependSeq [s] (constSeq s) = constSeq s := by
  ext n
  rcases n with _ | n
  · rw [prependSeq_of_lt _ (by simp)]
    rfl
  · rw [prependSeq_of_le _ (by simp)]
    rfl

/-- Tail series representation for constant sequences $\{s\}^\infty$ ($s \ge 2$):
$A_s = \sum_{m=1}^\infty F_m(s)\,m^{-s}$. -/
theorem hasSum_infMultipleZetaStar_constSeq {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun m : ℕ ↦ tailProdFactor (m + 1) s / ((m + 1 : ℝ) ^ s))
      (infMultipleZetaStar (constSeq s)) := by
  have h := hasSum_infMultipleZetaStar_tail (P := []) (i := s) (s := s)
    (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h) (by omega) (by omega) (fun _ ↦ hs)
    (fun h ↦ by omega)
  rw [List.nil_append, prependSeq_singleton_constSeq] at h
  refine h.congr_fun fun m ↦ ?_
  rw [prefixTailSum_nil, one_div, mul_comm, div_eq_mul_inv]

private lemma sum_range_tailProdFactor_div_pow {s : ℕ} (hs : 1 ≤ s) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), tailProdFactor (m + 1) s / ((m + 1 : ℝ) ^ s)) =
      tailProdFactor (N + 1) s := by
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_add, tailProdFactor_one, one_pow, div_one]
  have hsub : (∑ m ∈ Finset.range N,
      tailProdFactor (m + 1 + 1) s / (((m + 1 : ℕ) : ℝ) + 1) ^ s) =
      ∑ m ∈ Finset.range N, (tailProdFactor (m + 1 + 1) s - tailProdFactor (m + 1) s) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h := tailProdFactor_sub_pred (m := m + 2) (by omega) hs
    rw [show m + 2 - 1 = m + 1 by omega] at h
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [show m + 1 + 1 = m + 2 by omega, ← hcast, h]
  rw [hsub, Finset.sum_range_sub (fun m ↦ tailProdFactor (m + 1) s) N, tailProdFactor_one]
  ring

/-- Convergence of the finite tail products $F_m(s) \to A_s$ as $m \to \infty$ for $s \ge 2$. -/
theorem tendsto_tailProdFactor_constSeq {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (fun m : ℕ ↦ tailProdFactor m s) atTop
      (𝓝 (infMultipleZetaStar (constSeq s))) := by
  have hsum := (hasSum_infMultipleZetaStar_constSeq hs).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hcongr : (fun N : ℕ ↦
      ∑ m ∈ Finset.range (N + 1), tailProdFactor (m + 1) s / ((m + 1 : ℝ) ^ s)) =
      fun N : ℕ ↦ tailProdFactor (N + 1) s :=
    funext (sum_range_tailProdFactor_div_pow (by omega))
  rw [Function.comp_def, hcongr] at hsum
  exact (tendsto_add_atTop_iff_nat 1).mp hsum

/-- For every $s \ge 2$ and every $m \in \mathbb{N}$, $F_m(s) < A_s$. -/
theorem tailProdFactor_lt_constSeq {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    tailProdFactor m s < infMultipleZetaStar (constSeq s) := by
  have hs1 : 1 ≤ s := by omega
  have hmono := tailProdFactor_monotone hs1
  have htend := tendsto_tailProdFactor_constSeq hs
  let k := max m 1
  have hmk : tailProdFactor m s ≤ tailProdFactor k s := hmono (le_max_left m 1)
  have hk1 : 1 ≤ k := le_max_right m 1
  have hstep : tailProdFactor k s < tailProdFactor (k + 1) s := by
    have hsub := tailProdFactor_sub_pred (m := k + 1) (by omega) hs1
    rw [Nat.add_sub_cancel] at hsub
    push_cast at hsub
    have hpos : 0 < tailProdFactor (k + 1) s / ((k + 1 : ℝ) ^ s) := by
      have hf1 : 1 ≤ tailProdFactor (k + 1) s := one_le_tailProdFactor (k + 1) hs1
      have hden : 0 < ((k + 1 : ℝ) ^ s) := by positivity
      exact div_pos (by linarith) hden
    linarith
  have hle : tailProdFactor (k + 1) s ≤ infMultipleZetaStar (constSeq s) :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨k + 1, fun j hj ↦ hmono hj⟩)
  exact lt_of_le_of_lt hmk (lt_of_lt_of_le hstep hle)

/-- Exact evaluation $A_2 = \eta(\{2\}^\infty) = 2$. -/
theorem infMultipleZetaStar_constSeq_two :
    infMultipleZetaStar (constSeq 2) = 2 := by
  have h1 := tendsto_tailProdFactor_constSeq (by omega : 2 ≤ 2)
  have h2 : Tendsto (fun m : ℕ ↦ (2 * m : ℝ) / (m + 1)) atTop (𝓝 2) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (2 : ℝ) - (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub
        (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun m ↦ by
            dsimp only [Function.comp_apply]
            push_cast
            rfl)
    rw [sub_zero] at hdiv
    refine hdiv.congr fun m ↦ ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring
  have h1' : Tendsto (fun m : ℕ ↦ (2 * m : ℝ) / (m + 1)) atTop
      (𝓝 (infMultipleZetaStar (constSeq 2))) :=
    h1.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ tailProdFactor_eq_two_mul_div hm⟩)
  exact tendsto_nhds_unique h1' h2

/-- Strict lower bound $1 < A_s$ for every integer $s \ge 2$. -/
theorem one_lt_infMultipleZetaStar_constSeq {s : ℕ} (hs : 2 ≤ s) :
    1 < infMultipleZetaStar (constSeq s) := by
  simpa only [tailProdFactor_zero] using tailProdFactor_lt_constSeq hs 0

/-- Uniform upper bound $A_s \le 2$ for every integer $s \ge 2$. -/
theorem infMultipleZetaStar_constSeq_le_two {s : ℕ} (hs : 2 ≤ s) :
    infMultipleZetaStar (constSeq s) ≤ 2 := by
  refine le_of_tendsto (tendsto_tailProdFactor_constSeq hs)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have h1 := tailProdFactor_le hm hs
  set c : ℕ := 2 ^ (s - 1) - 1
  have hc1 : 1 ≤ c := by
    dsimp [c]
    have h2 : 2 ≤ 2 ^ (s - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc_real : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (c : ℝ) * m + 1 := by positivity
  refine h1.trans ((div_le_iff₀ hden).mpr ?_)
  push_cast
  nlinarith

private lemma pow_succ_ge_linear (n t : ℕ) (hn : 2 ≤ n) :
    ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * (n - 1) + 1 ≤ (n : ℝ) ^ (t + 1) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hpow2 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    have hpow2' : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := pow_succ' 2 (t + 1)
    have hc_eq : ((2 ^ (t + 2) - 1 : ℕ) : ℝ) =
        2 * ((2 ^ (t + 1) - 1 : ℕ) : ℝ) + 1 := by
      have hnat : 2 ^ (t + 2) - 1 = 2 * (2 ^ (t + 1) - 1) + 1 := by omega
      exact_mod_cast hnat
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hc0 : (0 : ℝ) ≤ ((2 ^ (t + 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep : (n : ℝ) ^ (t + 2) = (n : ℝ) ^ (t + 1) * n := pow_succ (n : ℝ) (t + 1)
    rw [hc_eq, hstep]
    set c : ℝ := ((2 ^ (t + 1) - 1 : ℕ) : ℝ)
    set x : ℝ := (n : ℝ)
    have hdiff : 0 ≤ c * (x - 1) * (x - 2) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) (by linarith)
    calc
      (2 * c + 1) * (x - 1) + 1
          ≤ (2 * c + 1) * (x - 1) + 1 + c * (x - 1) * (x - 2) := le_add_of_nonneg_right hdiff
      _ = (c * (x - 1) + 1) * x := by ring
      _ ≤ x ^ (t + 1) * x := mul_le_mul_of_nonneg_right ih (by linarith)

private lemma two_mul_pow_sub_one_add_one_lt_three_pow (t : ℕ) :
    ((2 ^ (t + 2) - 1 : ℕ) : ℝ) * 2 + 1 < (3 : ℝ) ^ (t + 2) := by
  have hnat : 2 * (2 ^ (t + 2) - 1) + 1 < 3 ^ (t + 2) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      have hpow2 : 1 ≤ 2 ^ (t + 2) := Nat.one_le_two_pow
      have hpow3 : 1 ≤ 3 ^ (t + 2) := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ' 2 (t + 2), pow_succ' 3 (t + 2)]
      omega
  have hreal : ((2 * (2 ^ (t + 2) - 1) + 1 : ℕ) : ℝ) < ((3 ^ (t + 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

private lemma tailProdFactor_step_le_of_linear {k s c : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s)
    (hc : 1 ≤ c) (hlin : (c : ℝ) * k + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ (s - 1)) :
    (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ ≤
      (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k) := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc_real : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hkn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpow_eq : ((k + 1 : ℕ) : ℝ) ^ s = ((k + 1 : ℕ) : ℝ) ^ (s - 1) * ((k + 1 : ℕ) : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hden1 : 0 < ((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1) := by positivity
  have hprod_le : ((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ s := by
    rw [hpow_eq, mul_comm ((k + 1 : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_right hlin hkn.le
  have hinv_le : (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ :=
    inv_anti₀ hden1 hprod_le
  have hsub_ge : 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ ≤
      1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ :=
    sub_le_sub_left hinv_le 1
  have hsub_eq : 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ =
      ((c : ℝ) * (k + 1) + 1) * k / (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) := by
    rw [inv_eq_one_div, one_sub_div hden1.ne', div_eq_div_iff hden1.ne' hden1.ne']
    push_cast
    ring
  have hsub_pos : 0 < 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ := by
    rw [hsub_eq]
    positivity
  calc
    (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹
        ≤ (1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹)⁻¹ := inv_anti₀ hsub_pos hsub_ge
    _ = (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k) := by
          rw [hsub_eq, inv_div]

private lemma tailProdFactor_step_lt_of_linear {k s c : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s)
    (hc : 1 ≤ c) (hlin : (c : ℝ) * k + 1 < ((k + 1 : ℕ) : ℝ) ^ (s - 1)) :
    (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ <
      (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k) := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc_real : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hkn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpow_eq : ((k + 1 : ℕ) : ℝ) ^ s = ((k + 1 : ℕ) : ℝ) ^ (s - 1) * ((k + 1 : ℕ) : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hden1 : 0 < ((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1) := by positivity
  have hprod_lt : ((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1) < ((k + 1 : ℕ) : ℝ) ^ s := by
    rw [hpow_eq, mul_comm ((k + 1 : ℕ) : ℝ)]
    exact mul_lt_mul_of_pos_right hlin hkn
  have hinv_lt : (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ < (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ :=
    inv_strictAnti₀ hden1 hprod_lt
  have hsub_gt : 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ <
      1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹ :=
    sub_lt_sub_left hinv_lt 1
  have hsub_eq : 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ =
      ((c : ℝ) * (k + 1) + 1) * k / (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) := by
    rw [inv_eq_one_div, one_sub_div hden1.ne', div_eq_div_iff hden1.ne' hden1.ne']
    push_cast
    ring
  have hsub_pos : 0 < 1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹ := by
    rw [hsub_eq]
    positivity
  calc
    (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹
        < (1 - (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1))⁻¹)⁻¹ :=
          inv_strictAnti₀ hsub_pos hsub_gt
    _ = (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * k + 1)) / (((c : ℝ) * (k + 1) + 1) * k) := by
          rw [hsub_eq, inv_div]

/-- Sharp upper bound $A_s - 1 < (2^{s-1} - 1)^{-1}$ for every integer $s \ge 3$. -/
theorem infMultipleZetaStar_constSeq_sub_one_lt {s : ℕ} (hs : 3 ≤ s) :
    infMultipleZetaStar (constSeq s) - 1 < ((2 ^ (s - 1) - 1 : ℕ) : ℝ)⁻¹ := by
  set c : ℕ := 2 ^ (s - 1) - 1
  have hc1 : 1 ≤ c := by
    dsimp [c]
    have h2 : 2 ≤ 2 ^ (s - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc1
  let U : ℕ → ℝ := fun m ↦ ((c + 1 : ℕ) : ℝ) * m / ((c : ℝ) * m + 1)
  have hU_pos : ∀ m ≥ 1, 0 < U m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [U]
    positivity
  have hF2 : tailProdFactor 2 s ≤ U 2 := tailProdFactor_le (by omega : 1 ≤ 2) (by omega)
  have hlin2 : (c : ℝ) * (2 : ℕ) + 1 < ((2 + 1 : ℕ) : ℝ) ^ (s - 1) := by
    obtain ⟨t, ht⟩ : ∃ t, s - 1 = t + 2 := ⟨s - 3, by omega⟩
    have hlt := two_mul_pow_sub_one_add_one_lt_three_pow t
    simpa [c, ht] using hlt
  have hfac2 := tailProdFactor_step_lt_of_linear (k := 2) (s := s) (c := c) (by omega)
    (by omega) hc1 hlin2
  have hF3_lt : tailProdFactor 3 s < U 3 := by
    rw [tailProdFactor_succ (by omega : 1 ≤ 2) s]
    have hfac2_nonneg : 0 ≤ (1 - (((2 + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ := by
      have hpow : (1 : ℝ) < ((2 + 1 : ℕ) : ℝ) ^ s :=
        one_lt_pow₀ (by norm_num) (by omega)
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hpow).le)
    have hmul := mul_lt_mul' hF2 hfac2 hfac2_nonneg (hU_pos 2 (by omega))
    refine hmul.trans_eq ?_
    dsimp [U]
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring
  set θ : ℝ := tailProdFactor 3 s / U 3
  have hθ_pos : 0 < θ :=
    div_pos (lt_of_lt_of_le zero_lt_one (one_le_tailProdFactor 3 (by omega))) (hU_pos 3 (by omega))
  have hθ_lt : θ < 1 := (div_lt_one (hU_pos 3 (by omega))).mpr hF3_lt
  have hFm_le : ∀ m ≥ 3, tailProdFactor m s ≤ θ * U m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      dsimp [θ]
      rw [div_mul_cancel₀ _ (hU_pos 3 (by omega)).ne']
    | succ k hk ih =>
      rw [tailProdFactor_succ (by omega : 1 ≤ k) s]
      have hlin : (c : ℝ) * k + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ (s - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, s - 1 = t + 1 := ⟨s - 2, by omega⟩
        have hle := pow_succ_ge_linear (k + 1) t (by omega)
        simpa [c, ht, Nat.cast_add, Nat.cast_one] using hle
      have hfac := tailProdFactor_step_le_of_linear (k := k) (s := s) (c := c) (by omega)
        (by omega) hc1 hlin
      have hfac_nonneg : 0 ≤ (1 - (((k + 1 : ℕ) : ℝ) ^ s)⁻¹)⁻¹ := by
        have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
        have hpow : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s := one_lt_pow₀ (by linarith) (by omega)
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hpow).le)
      have hmul := mul_le_mul ih hfac hfac_nonneg (mul_pos hθ_pos (hU_pos k (by omega))).le
      refine hmul.trans_eq ?_
      dsimp [U]
      rw [mul_assoc, div_mul_div_comm]
      congr 1
      rw [div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      ring
  have htendU : Tendsto U atTop (𝓝 (((c + 1 : ℕ) : ℝ) / (c : ℝ))) := by
    have hdiv : Tendsto (fun m : ℕ ↦ ((c + 1 : ℕ) : ℝ) / ((c : ℝ) + 1 / (m : ℝ))) atTop
        (𝓝 (((c + 1 : ℕ) : ℝ) / ((c : ℝ) + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1))
        (by simp [hc_pos.ne'])
    rw [add_zero] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [U]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp [hm_pos.ne']
  have hlim : infMultipleZetaStar (constSeq s) ≤ θ * (((c + 1 : ℕ) : ℝ) / (c : ℝ)) :=
    le_of_tendsto_of_tendsto (tendsto_tailProdFactor_constSeq (by omega))
      (htendU.const_mul θ) (eventually_atTop.mpr ⟨3, hFm_le⟩)
  have hratio_pos : 0 < ((c + 1 : ℕ) : ℝ) / (c : ℝ) := by positivity
  have hstrict : θ * (((c + 1 : ℕ) : ℝ) / (c : ℝ)) < ((c + 1 : ℕ) : ℝ) / (c : ℝ) := by
    simpa using mul_lt_mul_of_pos_right hθ_lt hratio_pos
  have hratio_eq : ((c + 1 : ℕ) : ℝ) / (c : ℝ) = 1 + (c : ℝ)⁻¹ := by
    push_cast
    field_simp [hc_pos.ne']
  linarith

/-- Strict antitonicity of $s \mapsto A_s = \eta(\{s\}^\infty)$ for $s \ge 2$. -/
theorem strictAnti_infMultipleZetaStar_constSeq :
    StrictAnti (fun s : ℕ ↦ infMultipleZetaStar (constSeq (s + 2))) := by
  refine strictAnti_nat_of_succ_lt fun s ↦ ?_
  set s' : ℕ := s + 2
  have hs' : 2 ≤ s' := by omega
  set q : ℝ := (1 - ((2 : ℝ) ^ (s' + 1))⁻¹) / (1 - ((2 : ℝ) ^ s')⁻¹)
  have h1_s' : (1 : ℝ) < (2 : ℝ) ^ s' := one_lt_pow₀ (by norm_num) (by omega)
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ s')⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1_s')
  have h2pow : (2 : ℝ) ^ s' < (2 : ℝ) ^ (s' + 1) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self s')
  have hnum_gt : 1 - ((2 : ℝ) ^ s')⁻¹ < 1 - ((2 : ℝ) ^ (s' + 1))⁻¹ :=
    sub_lt_sub_left (inv_strictAnti₀ (by positivity) h2pow) 1
  have hq1 : 1 < q := (one_lt_div hden_pos).mpr hnum_gt
  have hq_le : ∀ m ≥ 2, q * tailProdFactor m (s' + 1) ≤ tailProdFactor m s' := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [tailProdFactor_succ le_rfl s', tailProdFactor_succ le_rfl (s' + 1),
        tailProdFactor_one, tailProdFactor_one, one_mul, one_mul]
      have h1_s'' : (1 : ℝ) < (2 : ℝ) ^ (s' + 1) := one_lt_pow₀ (by norm_num) (by omega)
      have hnum_ne : 1 - ((2 : ℝ) ^ (s' + 1))⁻¹ ≠ 0 :=
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1_s'')).ne'
      dsimp [q]
      field_simp [hden_pos.ne', hnum_ne]
      rfl
    | succ k hk ih =>
      rw [tailProdFactor_succ (by omega : 1 ≤ k) s',
        tailProdFactor_succ (by omega : 1 ≤ k) (s' + 1), ← mul_assoc]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      have hpow_le : ((k + 1 : ℕ) : ℝ) ^ s' ≤ ((k + 1 : ℕ) : ℝ) ^ (s' + 1) :=
        pow_le_pow_right₀ hk1 (Nat.le_succ s')
      have h1_k : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s' := one_lt_pow₀ (by linarith) (by omega)
      have hsub_pos : 0 < 1 - (((k + 1 : ℕ) : ℝ) ^ s')⁻¹ :=
        sub_pos.mpr (inv_lt_one_of_one_lt₀ h1_k)
      have hsub_le : 1 - (((k + 1 : ℕ) : ℝ) ^ s')⁻¹ ≤
          1 - (((k + 1 : ℕ) : ℝ) ^ (s' + 1))⁻¹ :=
        sub_le_sub_left (inv_anti₀ (by positivity) hpow_le) 1
      have hfac_le : (1 - (((k + 1 : ℕ) : ℝ) ^ (s' + 1))⁻¹)⁻¹ ≤
          (1 - (((k + 1 : ℕ) : ℝ) ^ s')⁻¹)⁻¹ :=
        inv_anti₀ hsub_pos hsub_le
      have hfac_nonneg : 0 ≤ (1 - (((k + 1 : ℕ) : ℝ) ^ (s' + 1))⁻¹)⁻¹ :=
        inv_nonneg.mpr (hsub_pos.le.trans hsub_le)
      exact mul_le_mul ih hfac_le hfac_nonneg (tailProdFactor_nonneg k s')
  have hlim : q * infMultipleZetaStar (constSeq (s' + 1)) ≤ infMultipleZetaStar (constSeq s') :=
    le_of_tendsto_of_tendsto
      ((tendsto_tailProdFactor_constSeq (by omega : 2 ≤ s' + 1)).const_mul q)
      (tendsto_tailProdFactor_constSeq hs') (eventually_atTop.mpr ⟨2, hq_le⟩)
  have hA_pos : 0 < infMultipleZetaStar (constSeq (s' + 1)) :=
    zero_lt_one.trans (one_lt_infMultipleZetaStar_constSeq (by omega))
  have hlt : infMultipleZetaStar (constSeq (s' + 1)) <
      q * infMultipleZetaStar (constSeq (s' + 1)) := by
    simpa using mul_lt_mul_of_pos_right hq1 hA_pos
  exact lt_of_lt_of_le hlt hlim

/-- Evaluation of the spine sequence $U_r = \eta(2, \{1\}^r, 2, \{1\}^\infty)$ via the height-one
multiple zeta star identity: $U_r = (r + 2)\,\zeta(r + 3)$. -/
theorem infMultipleZetaStar_spine_eq (r : ℕ) :
    infMultipleZetaStar (prependSeq (spinePrefix r ++ [2]) (constSeq 1)) =
      ((r + 2 : ℕ) : ℝ) * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (r + 3)) := by
  have h1 := infMultipleZetaStar_prepend_succ_const_one (P := spinePrefix r) (i := 1)
    (fun _ hx ↦ mem_spinePrefix_one_le hx) (fun _ ↦ by simp) le_rfl
    (fun h ↦ absurd h (spinePrefix_ne_nil r))
  rw [h1, ← spinePrefix_succ r, spinePrefix_def, multipleZetaStar_two_cons_replicate (r + 1)]

/-- Divergence $U_r \to +\infty$ along the spine sequence as $r \to \infty$. -/
theorem tendsto_infMultipleZetaStar_spine_atTop :
    Tendsto (fun r : ℕ ↦ infMultipleZetaStar (prependSeq (spinePrefix r ++ [2]) (constSeq 1)))
      atTop atTop := by
  have hlin : Tendsto (fun r : ℕ ↦ ((r + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  refine tendsto_atTop_mono (fun r ↦ ?_) hlin
  rw [infMultipleZetaStar_spine_eq r]
  have hzeta := (one_lt_tsum_inv_pow (by omega : 2 ≤ r + 3)).le
  exact le_mul_of_one_le_right (Nat.cast_nonneg (r + 2)) hzeta

end ConstantSequenceAndSpine

/-! ### Prefix-Tail Comparisons and Strict Lexicographic Order Reversal -/

section OrderReversal

/-- Strict finite-prefix lower bound: for any nonempty finite prefix $P$ and tail $k$ such that
$(P, k) \in \mathcal{T}$, $\zeta^\star(P) < \eta(P, k)$. -/
theorem multipleZetaStar_lt_infMultipleZetaStar {P : List ℕ} {k : ℕ → ℕ}
    (hP : P ≠ []) (hk : IsAdmissibleInfIndex (prependSeq P k)) :
    multipleZetaStar P < infMultipleZetaStar (prependSeq P k) := by
  set r : ℕ := P.length
  have hr : 0 < r := List.length_pos_of_ne_nil hP
  have hP1 : ∀ x ∈ P, 1 ≤ x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← prependSeq_of_lt k hi]
    exact hk.1 i
  have hP0 : 2 ≤ P[0]'hr := by
    rw [← prependSeq_of_lt k hr]
    exact hk.2.1
  have hk0 : 1 ≤ k 0 := by
    have h := hk.1 r
    rw [prependSeq_of_le k le_rfl, Nat.sub_self] at h
    exact h
  have hlt := multipleZetaStar_lt_append_singleton hP hP0 hP1 hk0
  have htrunc_succ : (List.ofFn fun i : Fin (r + 1) ↦ prependSeq P k i) = P ++ [k 0] := by
    refine List.ext_getElem (by simp [r]) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_ofFn]
    by_cases hi : i < r
    · have hi' : i < P.length := by simpa [r] using hi
      rw [List.getElem_append_left hi']
      exact prependSeq_of_lt k hi
    · have hir : i = r := by simp [r] at hi1; omega
      subst hir
      have hle_r : P.length ≤ r := le_rfl
      rw [List.getElem_append_right hle_r]
      dsimp [r]
      simp only [Nat.sub_self, List.getElem_singleton]
      simp
  rw [← htrunc_succ] at hlt
  have hmono := monotone_multipleZetaStar_trunc hk.1 hk.2.1
  have htend := tendsto_multipleZetaStar_of_isAdmissibleInfIndex hk
  have hle : multipleZetaStar (List.ofFn fun i : Fin (r + 1) ↦ prependSeq P k i) ≤
      infMultipleZetaStar (prependSeq P k) :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨r + 1, fun N hN ↦ hmono hN⟩)
  exact lt_of_lt_of_le hlt hle

/-- Pointwise exponent comparison for infinite multiple zeta-star values: if $k, k' \in \mathcal{T}$
satisfy $k'_j \le k_j$ for all $j \in \mathbb{N}$, then $\eta(k) \le \eta(k')$. -/
theorem infMultipleZetaStar_le_of_forall_le {k k' : ℕ → ℕ}
    (hk : IsAdmissibleInfIndex k) (hk' : IsAdmissibleInfIndex k')
    (hle : ∀ j, k' j ≤ k j) :
    infMultipleZetaStar k ≤ infMultipleZetaStar k' := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_multipleZetaStar_of_isAdmissibleInfIndex hk)
    (tendsto_multipleZetaStar_of_isAdmissibleInfIndex hk') fun r ↦ ?_
  refine multipleZetaStar_le_of_forall_le (by simp)
    (fun x hx ↦ by
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact hk'.1 i)
    (fun h ↦ by
      have hr : 0 < r := by
        by_contra! hr0
        have : r = 0 := by omega
        subst this
        simp at h
      simpa using hk'.2.1)
    fun i h1 h2 ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hle i

/-- Strict lexicographic order reversal on $\mathcal{T}$: if $k, k' \in \mathcal{T}$ agree on all
indices $j < r$ and satisfy $k'_r < k_r$, then $\eta(k) < \eta(k')$. -/
theorem infMultipleZetaStar_lt_of_firstDiff {k k' : ℕ → ℕ}
    (hk : IsAdmissibleInfIndex k) (hk' : IsAdmissibleInfIndex k')
    (r : ℕ) (hprefix : ∀ j < r, k j = k' j) (hdiff : k' r < k r) :
    infMultipleZetaStar k < infMultipleZetaStar k' := by
  let P : List ℕ := List.ofFn fun j : Fin r ↦ k j
  let i : ℕ := k r
  let i' : ℕ := k' r
  have hP1 : ∀ x ∈ P, 1 ≤ x := fun x hx ↦ by
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨j, rfl⟩
    exact hk.1 j
  have hP0 : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h) := fun h ↦ by
    have hr : 0 < r := by
      by_contra! hr0
      have : r = 0 := by omega
      subst this
      simp [P] at h
    simpa [P] using hk.2.1
  have hi'1 : 1 ≤ i' := hk'.1 r
  have hi2 : 2 ≤ i := by omega
  have hPi' : P = [] → 2 ≤ i - 1 := fun hP ↦ by
    have hr : r = 0 := by simpa [P] using congr_arg List.length hP
    have hk'0 : 2 ≤ i' := by simpa [i', hr] using hk'.2.1
    omega
  have hk_adm1 : IsAdmissibleInfIndex (prependSeq (P ++ [i]) (constSeq 1)) :=
    isAdmissibleInfIndex_prependSeq_snoc_constSeq P i 1 hP1 hP0 (by omega) le_rfl
      (fun h ↦ by have := hPi' h; omega)
      (fun _ ↦ ⟨fun h ↦ by have := hPi' h; omega, fun _ _ ↦ by omega⟩)
  have hk_eq : k = prependSeq (P ++ [i]) (fun j ↦ k (r + 1 + j)) := by
    ext j
    by_cases hj : j < r
    · have hj' : j < (P ++ [i]).length := by simp [P]; omega
      have hjP : j < P.length := by simpa [P] using hj
      rw [prependSeq_of_lt _ hj', List.getElem_append_left hjP]
      simp [P]
    · by_cases hjr : j = r
      · subst hjr
        have hj' : j < (P ++ [i]).length := by simp [P]
        rw [prependSeq_of_lt _ hj', List.getElem_append_right (by simp [P])]
        simp [P, i]
      · have hj' : (P ++ [i]).length ≤ j := by simp [P]; omega
        rw [prependSeq_of_le _ hj']
        simp only [List.length_append, List.length_singleton, List.length_ofFn, P]
        congr 1
        omega
  have hk'_eq : k' = prependSeq (P ++ [i']) (fun j ↦ k' (r + 1 + j)) := by
    ext j
    by_cases hj : j < r
    · have hj' : j < (P ++ [i']).length := by simp [P]; omega
      have hjP : j < P.length := by simpa [P] using hj
      rw [prependSeq_of_lt _ hj', List.getElem_append_left hjP]
      simp [P, hprefix j hj]
    · by_cases hjr : j = r
      · subst hjr
        have hj' : j < (P ++ [i']).length := by simp [P]
        rw [prependSeq_of_lt _ hj', List.getElem_append_right (by simp [P])]
        simp [P, i']
      · have hj' : (P ++ [i']).length ≤ j := by simp [P]; omega
        rw [prependSeq_of_le _ hj']
        simp only [List.length_append, List.length_singleton, List.length_ofFn, P]
        congr 1
        omega
  have hle1 : infMultipleZetaStar k ≤ infMultipleZetaStar (prependSeq (P ++ [i]) (constSeq 1)) := by
    refine infMultipleZetaStar_le_of_forall_le hk hk_adm1 fun j ↦ ?_
    rw [hk_eq]
    by_cases hj : j < (P ++ [i]).length
    · rw [prependSeq_of_lt _ hj, prependSeq_of_lt _ hj]
    · rw [prependSeq_of_le _ (not_lt.mp hj), prependSeq_of_le _ (not_lt.mp hj), constSeq_apply]
      exact hk.1 _
  have heq2 : infMultipleZetaStar (prependSeq (P ++ [i]) (constSeq 1)) =
      multipleZetaStar (P ++ [i - 1]) := by
    have hi_eq : (i - 1) + 1 = i := by omega
    rw [← hi_eq]
    exact infMultipleZetaStar_prepend_succ_const_one hP1 hP0 (by omega : 1 ≤ i - 1) hPi'
  have hle3 : multipleZetaStar (P ++ [i - 1]) ≤ multipleZetaStar (P ++ [i']) := by
    refine multipleZetaStar_le_of_forall_le (by simp)
      (fun x hx ↦ (List.mem_append.mp hx).elim (hP1 x)
        (fun h ↦ by rw [List.mem_singleton.mp h]; exact hi'1))
      (fun h ↦ by
        by_cases hP : P = []
        · have hr0 : r = 0 := by simpa [P] using congr_arg List.length hP
          simp only [hP, List.nil_append, List.getElem_singleton]
          simpa [i', hr0] using hk'.2.1
        · rw [List.getElem_append_left (List.length_pos_of_ne_nil hP)]
          exact hP0 hP)
      fun idx h1 h2 ↦ ?_
    by_cases hidx : idx < P.length
    · rw [List.getElem_append_left hidx, List.getElem_append_left hidx]
    · have hidx_eq : idx = P.length := by simp at h1; omega
      subst hidx_eq
      rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
      omega
  have hlt4 : multipleZetaStar (P ++ [i']) < infMultipleZetaStar k' := by
    have hk'_adm : IsAdmissibleInfIndex (prependSeq (P ++ [i']) (fun j ↦ k' (r + 1 + j))) :=
      hk'_eq ▸ hk'
    have hlt := multipleZetaStar_lt_infMultipleZetaStar (by simp : P ++ [i'] ≠ []) hk'_adm
    rwa [← hk'_eq] at hlt
  exact lt_of_le_of_lt (hle1.trans (heq2.le.trans hle3)) hlt4

/-- Prefix-pivot comparison on $\mathcal{T}$: if $(P, i, k), (P, i', k') \in \mathcal{T}$ with
$i' < i$, then $\eta(P, i, k) < \eta(P, i', k')$. -/
theorem infMultipleZetaStar_prepend_lt_of_lt {P : List ℕ} {i i' : ℕ} {k k' : ℕ → ℕ}
    (hk : IsAdmissibleInfIndex (prependSeq (P ++ [i]) k))
    (hk' : IsAdmissibleInfIndex (prependSeq (P ++ [i']) k'))
    (hii : i' < i) :
    infMultipleZetaStar (prependSeq (P ++ [i]) k) <
      infMultipleZetaStar (prependSeq (P ++ [i']) k') := by
  refine infMultipleZetaStar_lt_of_firstDiff hk hk' P.length (fun j hj ↦ ?_) ?_
  · have hj1 : j < (P ++ [i]).length := by simp; omega
    have hj2 : j < (P ++ [i']).length := by simp; omega
    rw [prependSeq_of_lt _ hj1, prependSeq_of_lt _ hj2,
      List.getElem_append_left hj, List.getElem_append_left hj]
  · have hr1 : P.length < (P ++ [i]).length := by simp
    have hr2 : P.length < (P ++ [i']).length := by simp
    rw [prependSeq_of_lt _ hr1, prependSeq_of_lt _ hr2,
      List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
    simpa using hii

/-- Constant-tail lower bound: if $(P, i, k) \in \mathcal{T}$ and $k_j \le q$ for all $j$ with
$q \ge 2$, then $\eta(P, i, \{q\}^\infty) \le \eta(P, i, k)$. -/
theorem infMultipleZetaStar_prepend_le_constSeq {P : List ℕ} {i q : ℕ} {k : ℕ → ℕ}
    (hk : IsAdmissibleInfIndex (prependSeq (P ++ [i]) k))
    (hq : 2 ≤ q) (hle : ∀ j, k j ≤ q) :
    infMultipleZetaStar (prependSeq (P ++ [i]) (constSeq q)) ≤
      infMultipleZetaStar (prependSeq (P ++ [i]) k) := by
  have hq_adm : IsAdmissibleInfIndex (prependSeq (P ++ [i]) (constSeq q)) := by
    refine ⟨fun j ↦ ?_, ?_, fun ⟨_, h1⟩ ↦ ?_⟩
    · by_cases hj : j < (P ++ [i]).length
      · rw [prependSeq_of_lt _ hj, ← prependSeq_of_lt k hj]
        exact hk.1 j
      · rw [prependSeq_of_le _ (not_lt.mp hj), constSeq_apply]
        omega
    · rw [prependSeq_of_lt _ (by simp), ← prependSeq_of_lt k (by simp)]
      exact hk.2.1
    · have h := h1 (P ++ [i]).length (by simp)
      rw [prependSeq_of_le _ le_rfl, constSeq_apply] at h
      omega
  refine infMultipleZetaStar_le_of_forall_le hq_adm hk fun j ↦ ?_
  by_cases hj : j < (P ++ [i]).length
  · rw [prependSeq_of_lt _ hj, prependSeq_of_lt _ hj]
  · rw [prependSeq_of_le _ (not_lt.mp hj), prependSeq_of_le _ (not_lt.mp hj), constSeq_apply]
    exact hle _

/-- Constant-tail upper bound: if $(P, i, k), (P, i, \{p\}^\infty) \in \mathcal{T}$ and
$p \le k_j$ for all $j$, then $\eta(P, i, k) \le \eta(P, i, \{p\}^\infty)$. -/
theorem infMultipleZetaStar_constSeq_le_prepend {P : List ℕ} {i p : ℕ} {k : ℕ → ℕ}
    (hk : IsAdmissibleInfIndex (prependSeq (P ++ [i]) k))
    (hp : IsAdmissibleInfIndex (prependSeq (P ++ [i]) (constSeq p)))
    (hle : ∀ j, p ≤ k j) :
    infMultipleZetaStar (prependSeq (P ++ [i]) k) ≤
      infMultipleZetaStar (prependSeq (P ++ [i]) (constSeq p)) := by
  refine infMultipleZetaStar_le_of_forall_le hk hp fun j ↦ ?_
  by_cases hj : j < (P ++ [i]).length
  · rw [prependSeq_of_lt _ hj, prependSeq_of_lt _ hj]
  · rw [prependSeq_of_le _ (not_lt.mp hj), prependSeq_of_le _ (not_lt.mp hj), constSeq_apply]
    exact hle _

/-- Strict antitonicity of $\eta$ on $\mathcal{T}$ with respect to the pointwise partial order on
$\mathbb{N} \to \mathbb{N}$. -/
theorem strictAntiOn_infMultipleZetaStar :
    StrictAntiOn infMultipleZetaStar {k | IsAdmissibleInfIndex k} := by
  intro a ha b hb hab
  have hex : ∃ j, a j < b j := (Pi.lt_def.mp hab).2
  let r := Nat.find hex
  have hdiff : a r < b r := Nat.find_spec hex
  have hprefix : ∀ j < r, b j = a j := fun j hj ↦ by
    have hle : a j ≤ b j := (Pi.lt_def.mp hab).1 j
    have hnot : ¬ (a j < b j) := Nat.find_min hex hj
    omega
  exact infMultipleZetaStar_lt_of_firstDiff hb ha r hprefix hdiff

/-- Strict antitonicity of $\eta$ on $\mathcal{T}$ with respect to the lexicographic linear order
`Lex (ℕ → ℕ)`. -/
theorem strictAntiOn_infMultipleZetaStar_lex :
    StrictAntiOn (fun k : Lex (ℕ → ℕ) ↦ infMultipleZetaStar (ofLex k))
      {k | IsAdmissibleInfIndex (ofLex k)} := by
  intro a ha b hb hab
  rcases hab with ⟨r, hprefix, hdiff⟩
  exact infMultipleZetaStar_lt_of_firstDiff hb ha r (fun j hj ↦ (hprefix j hj).symm) hdiff

/-- Injectivity of $\eta$ on the set $\mathcal{T}$ of admissible infinite index sequences. -/
theorem injOn_infMultipleZetaStar :
    Set.InjOn infMultipleZetaStar {k | IsAdmissibleInfIndex k} := by
  intro k₁ hk₁ k₂ hk₂ heq
  by_contra hne
  have hex : ∃ j, k₁ j ≠ k₂ j := Function.ne_iff.mp hne
  let r := Nat.find hex
  have hr : k₁ r ≠ k₂ r := Nat.find_spec hex
  have hprefix : ∀ j < r, k₁ j = k₂ j := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  rcases Nat.lt_trichotomy (k₁ r) (k₂ r) with hlt | hEq | hgt
  · exact (infMultipleZetaStar_lt_of_firstDiff hk₂ hk₁ r
      (fun j hj ↦ (hprefix j hj).symm) hlt).ne' heq
  · exact hr hEq
  · exact (infMultipleZetaStar_lt_of_firstDiff hk₁ hk₂ r hprefix hgt).ne heq

end OrderReversal

/-! ### Positivity, Surjectivity, and Bijection onto $(1, +\infty)$ -/

section BijectionOntoIoi

/-- Every admissible infinite index sequence $k \in \mathcal{T}$ satisfies $1 < \eta(k)$. -/
theorem one_lt_infMultipleZetaStar {k : ℕ → ℕ} (hk : IsAdmissibleInfIndex k) :
    1 < infMultipleZetaStar k := by
  have hk_eq : k = prependSeq [k 0] (fun j ↦ k (j + 1)) := by
    ext j
    rcases j with _ | j
    · rw [prependSeq_of_lt _ (by simp)]
      rfl
    · rw [prependSeq_of_le _ (by simp)]
      rfl
  have hk' : IsAdmissibleInfIndex (prependSeq [k 0] (fun j ↦ k (j + 1))) := hk_eq ▸ hk
  have hlt := multipleZetaStar_lt_infMultipleZetaStar (by simp : [k 0] ≠ []) hk'
  rw [← hk_eq] at hlt
  have h1 : 1 ≤ multipleZetaStar [k 0] :=
    one_le_multipleZetaStar (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hk.1 0)
      (fun _ ↦ by simpa using hk.2.1)
  exact lt_of_le_of_lt h1 hlt

private lemma summable_one_div_succ_pow_bijection {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s)) := by
  have h := ((Real.summable_nat_pow_inv (p := s)).mpr (by omega)).comp_injective
    (add_left_injective 1)
  simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using h

private lemma tsum_inv_add_two_sq_le_one :
    (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
  have hsum := summable_one_div_succ_pow_bijection le_rfl
  have hsplit := hsum.tsum_eq_zero_add
  simp only [CharP.cast_eq_zero, zero_add, one_pow, div_one] at hsplit
  have hlt := tsum_inv_sq_lt_five_div_three
  have heq : (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) =
      (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2)) - 1 := by
    rw [hsplit]
    push_cast
    ring
  linarith

private lemma exists_two_le_multipleZetaStar_singleton_le {x : ℝ} (hx : 1 < x) :
    ∃ a : ℕ, 2 ≤ a ∧ multipleZetaStar [a] ≤ x := by
  have htend : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp htend (x - 1) (by linarith)
  have ht' := ht t le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht'
  refine ⟨t + 2, by omega, ?_⟩
  rw [multipleZetaStar_singleton]
  have hsum := summable_one_div_succ_pow_bijection (by omega : 2 ≤ t + 2)
  rw [hsum.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_add, one_pow, div_one]
  have hsum2 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (summable_one_div_succ_pow_bijection le_rfl)
    refine h.congr fun n ↦ ?_
    push_cast
    ring_nf
  have hterm : ∀ n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (t + 2) ≤
      (1 / 2 : ℝ) ^ t * (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := fun n ↦ by
    have hbase : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      linarith
    have hpow : (2 : ℝ) ^ t ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ t :=
      pow_le_pow_left₀ (by norm_num) hbase t
    have hpow_eq : (((n + 1 : ℕ) : ℝ) + 1) ^ (t + 2) =
        (((n + 1 : ℕ) : ℝ) + 1) ^ t * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      ring
    rw [hpow_eq, one_div, mul_inv, one_div, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpow) (by positivity)
  have htsum_le : (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (t + 2)) ≤ (1 / 2 : ℝ) ^ t := by
    have h1 := ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum
      (fun n ↦ by simpa [Nat.cast_add, Nat.cast_one] using hterm n)
      (hsum2.mul_left ((1 / 2 : ℝ) ^ t))
    rw [tsum_mul_left] at h1
    have h2 : (1 / 2 : ℝ) ^ t * (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        (1 / 2 : ℝ) ^ t * 1 :=
      mul_le_mul_of_nonneg_left tsum_inv_add_two_sq_le_one (by positivity)
    simpa [Nat.cast_add, Nat.cast_one] using h1.trans h2
  linarith

private lemma exists_pos_multipleZetaStar_append_le {P : List ℕ} (hPne : P ≠ [])
    (hP0 : 2 ≤ P[0]'(List.length_pos_of_ne_nil hPne)) (hP1 : ∀ z ∈ P, 1 ≤ z)
    {x : ℝ} (hPx : multipleZetaStar P < x) :
    ∃ b : ℕ, 1 ≤ b ∧ multipleZetaStar (P ++ [b]) ≤ x := by
  have hP0' : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h) := fun _ ↦ hP0
  have hP_pos : 0 < multipleZetaStar P :=
    lt_of_lt_of_le zero_lt_one (one_le_multipleZetaStar hP1 hP0')
  have htend : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp htend
    ((x - multipleZetaStar P) / multipleZetaStar P) (div_pos (by linarith) hP_pos)
  have ht' := ht t le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht'
  refine ⟨t + 2, by omega, ?_⟩
  have hbase_eq := multipleZetaStar_append_singleton_append P (t + 2) [] hP1 hP0'
  simp only [List.append_nil, boundedTailSum_nil, mul_one] at hbase_eq
  rw [hbase_eq]
  have hsum := summable_prefixTailSum_append_of_pos hP1 hP0' (j := t + 2) (by omega)
    (fun h ↦ absurd h hPne) (m := 1) le_rfl
  have hsplit := hsum.tsum_eq_zero_add
  simp only [Nat.add_zero, Nat.cast_one, one_pow, div_one, prefixTailSum_one] at hsplit
  have hcongr : (∑' m : ℕ, prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ (t + 2))) =
      multipleZetaStar P + ∑' m : ℕ, prefixTailSum P (1 + (m + 1)) /
        (((1 + (m + 1) : ℕ) : ℝ) ^ (t + 2)) := by
    convert hsplit using 1
    exact tsum_congr fun m ↦ by rw [Nat.add_comm 1 m]; push_cast; rfl
  rw [hcongr]
  have hsum2 : Summable (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (summable_one_div_succ_pow_bijection le_rfl)
    refine h.congr fun n ↦ ?_
    push_cast
    ring_nf
  have hterm : ∀ m : ℕ,
      prefixTailSum P (1 + (m + 1)) / (((1 + (m + 1) : ℕ) : ℝ) ^ (t + 2)) ≤
        (multipleZetaStar P * (1 / 2 : ℝ) ^ t) * (1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := fun m ↦ by
    have hanti : prefixTailSum P (1 + (m + 1)) ≤ multipleZetaStar P := by
      rw [← prefixTailSum_one P]
      exact prefixTailSum_antitone hP1 hP0' (by omega)
    have hbase : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      linarith
    have hpow : (2 : ℝ) ^ t ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ t :=
      pow_le_pow_left₀ (by norm_num) hbase t
    have hcast_eq : (((1 + (m + 1) : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast_eq, div_eq_mul_inv]
    have hinv_le : ((((m + 1 : ℕ) : ℝ) + 1) ^ (t + 2))⁻¹ ≤
        (1 / 2 : ℝ) ^ t * (1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
      have hpow_eq : (((m + 1 : ℕ) : ℝ) + 1) ^ (t + 2) =
          (((m + 1 : ℕ) : ℝ) + 1) ^ t * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        ring
      rw [hpow_eq, mul_inv, one_div, one_div, inv_pow]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpow) (by positivity)
    calc
      prefixTailSum P (1 + (m + 1)) * ((((m + 1 : ℕ) : ℝ) + 1) ^ (t + 2))⁻¹
          ≤ multipleZetaStar P * ((((m + 1 : ℕ) : ℝ) + 1) ^ (t + 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hanti (by positivity)
      _ ≤ multipleZetaStar P * ((1 / 2 : ℝ) ^ t * (1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv_le hP_pos.le
      _ = (multipleZetaStar P * (1 / 2 : ℝ) ^ t) * (1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
            ring
  have hsum_shift : Summable (fun m : ℕ ↦
      prefixTailSum P (1 + (m + 1)) / (((1 + (m + 1) : ℕ) : ℝ) ^ (t + 2))) := by
    have h := (summable_nat_add_iff 1).mpr hsum
    refine h.congr fun m ↦ ?_
    rw [Nat.add_comm m 1]
  have htail_le : (∑' m : ℕ, prefixTailSum P (1 + (m + 1)) /
      (((1 + (m + 1) : ℕ) : ℝ) ^ (t + 2))) ≤ multipleZetaStar P * (1 / 2 : ℝ) ^ t := by
    have h1 := hsum_shift.tsum_le_tsum hterm (hsum2.mul_left (multipleZetaStar P * (1 / 2 : ℝ) ^ t))
    rw [tsum_mul_left] at h1
    have h2 : (multipleZetaStar P * (1 / 2 : ℝ) ^ t) *
        (∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        (multipleZetaStar P * (1 / 2 : ℝ) ^ t) * 1 :=
      mul_le_mul_of_nonneg_left tsum_inv_add_two_sq_le_one (by positivity)
    simpa using h1.trans h2
  have hmul_lt : multipleZetaStar P * (1 / 2 : ℝ) ^ t < x - multipleZetaStar P := by
    have h := mul_lt_mul_of_pos_left ht' hP_pos
    rwa [mul_div_cancel₀ _ hP_pos.ne'] at h
  linarith

private lemma multipleZetaStar_append_singleton_sub_le {P : List ℕ} (hPne : P ≠ [])
    (hP0 : 2 ≤ P[0]'(List.length_pos_of_ne_nil hPne)) (hP1 : ∀ z ∈ P, 1 ≤ z)
    {j₀ : ℕ} (hj₀ : j₀ < P.length) (hnot : (j₀ = 0 ∧ 3 ≤ P[0]) ∨ (1 ≤ j₀ ∧ 2 ≤ P[j₀]))
    {b : ℕ} (hb : 1 ≤ b) :
    multipleZetaStar (P ++ [b]) ≤
      multipleZetaStar P + (3 / 4 : ℝ) ^ (P.length - j₀ - 1) := by
  have hP0' : ∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h) := fun _ ↦ hP0
  have hbase_eq := multipleZetaStar_append_singleton_append P b [] hP1 hP0'
  simp only [List.append_nil, boundedTailSum_nil, mul_one] at hbase_eq
  rw [hbase_eq]
  have hsum := summable_prefixTailSum_append_of_pos hP1 hP0' hb (fun h ↦ absurd h hPne)
    (m := 1) le_rfl
  have hsplit := hsum.tsum_eq_zero_add
  simp only [Nat.add_zero, Nat.cast_one, one_pow, div_one, prefixTailSum_one] at hsplit
  have hcongr : (∑' m : ℕ, prefixTailSum P (m + 1) / ((m + 1 : ℝ) ^ b)) =
      multipleZetaStar P + ∑' m : ℕ, prefixTailSum P (1 + (m + 1)) /
        (((1 + (m + 1) : ℕ) : ℝ) ^ b) := by
    convert hsplit using 1
    exact tsum_congr fun m ↦ by rw [Nat.add_comm 1 m]; push_cast; rfl
  rw [hcongr]
  have htel := hasSum_one_div_sub_mul 2 le_rfl
  have hterm : ∀ m : ℕ,
      prefixTailSum P (1 + (m + 1)) / (((1 + (m + 1) : ℕ) : ℝ) ^ b) ≤
        (3 / 4 : ℝ) ^ (P.length - j₀ - 1) *
          (1 / (((2 + m - 1 : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ))) := fun m ↦ by
    have hpt := prefixTailSum_le_three_quarters_pow hPne hP0 hP1 hj₀ hnot
      (m := 1 + (m + 1)) (by omega)
    have hm1 : (1 : ℝ) ≤ ((1 + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 1 + (m + 1))
    have hpow1 : (1 : ℝ) ≤ ((1 + (m + 1) : ℕ) : ℝ) ^ b := one_le_pow₀ hm1
    have hcast_eq : (((1 + (m + 1) : ℕ) : ℝ) * (((1 + (m + 1) : ℕ) : ℝ) - 1)) =
        ((2 + m - 1 : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) := by
      have hsub : ((2 + m - 1 : ℕ) : ℝ) = ((1 + (m + 1) : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        push_cast
        ring
      rw [hsub]
      push_cast
      ring
    rw [hcast_eq] at hpt
    have hden_pos : 0 < ((2 + m - 1 : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    calc
      prefixTailSum P (1 + (m + 1)) / (((1 + (m + 1) : ℕ) : ℝ) ^ b)
          ≤ ((3 / 4 : ℝ) ^ (P.length - j₀ - 1) /
              (((2 + m - 1 : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ))) /
              (((1 + (m + 1) : ℕ) : ℝ) ^ b) :=
            div_le_div_of_nonneg_right hpt (by positivity)
      _ ≤ ((3 / 4 : ℝ) ^ (P.length - j₀ - 1) /
              (((2 + m - 1 : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ))) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hpow1
      _ = (3 / 4 : ℝ) ^ (P.length - j₀ - 1) *
            (1 / (((2 + m - 1 : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ))) := by
            ring
  have hsum_shift : Summable (fun m : ℕ ↦
      prefixTailSum P (1 + (m + 1)) / (((1 + (m + 1) : ℕ) : ℝ) ^ b)) := by
    have h := (summable_nat_add_iff 1).mpr hsum
    refine h.congr fun m ↦ ?_
    rw [Nat.add_comm m 1]
  have htail_le := hsum_shift.tsum_le_tsum hterm
    (htel.summable.mul_left ((3 / 4 : ℝ) ^ (P.length - j₀ - 1)))
  rw [tsum_mul_left, htel.tsum_eq] at htail_le
  have htel_val : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
  rw [htel_val, mul_one] at htail_le
  linarith

private def GreedyPrefixInv (x : ℝ) (P : List ℕ) : Prop :=
  P ≠ [] ∧ (∀ h : P ≠ [], 2 ≤ P[0]'(List.length_pos_of_ne_nil h)) ∧ (∀ z ∈ P, 1 ≤ z) ∧
    multipleZetaStar P < x ∧
    (P = spinePrefix (P.length - 1) ∨
      x < infMultipleZetaStar (prependSeq P (constSeq 1)))

private lemma greedy_step_or_exact {x : ℝ} {P : List ℕ} (hP : GreedyPrefixInv x P) :
    (∃ b : ℕ, 1 ≤ b ∧ multipleZetaStar (P ++ [b]) = x) ∨
      (∃ b : ℕ, GreedyPrefixInv x (P ++ [b])) := by
  by_cases hexact : ∃ b : ℕ, 1 ≤ b ∧ multipleZetaStar (P ++ [b]) = x
  · exact Or.inl hexact
  · refine Or.inr ?_
    obtain ⟨b₀, hb₀1, hb₀le⟩ :=
      exists_pos_multipleZetaStar_append_le hP.1 (hP.2.1 hP.1) hP.2.2.1 hP.2.2.2.1
    let Q : ℕ → Prop := fun t ↦ multipleZetaStar (P ++ [t + 1]) ≤ x
    have hQ : ∃ t, Q t := ⟨b₀ - 1, by simpa [Q, Nat.sub_add_cancel hb₀1] using hb₀le⟩
    classical
    let t₀ := Nat.find hQ
    let b := t₀ + 1
    have hble : multipleZetaStar (P ++ [b]) ≤ x := Nat.find_spec hQ
    have hbne : multipleZetaStar (P ++ [b]) ≠ x := fun h ↦ hexact ⟨b, by omega, h⟩
    have hblt : multipleZetaStar (P ++ [b]) < x := lt_of_le_of_ne hble hbne
    refine ⟨b, by simp, fun h ↦ ?_, fun z hz ↦ ?_, hblt, ?_⟩
    · rw [List.getElem_append_left (List.length_pos_of_ne_nil hP.1)]
      exact hP.2.1 hP.1
    · rcases List.mem_append.mp hz with hzP | hzb
      · exact hP.2.2.1 z hzP
      · rw [List.mem_singleton.mp hzb]
        omega
    · cases ht₀ : t₀ with
      | zero =>
        have hb1 : b = 1 := by simp [b, ht₀]
        rw [hb1]
        rcases hP.2.2.2.2 with hsp | hgt
        · refine Or.inl ?_
          have hlen1 : (P.length - 1) + 1 = P.length := Nat.sub_add_cancel
            (List.length_pos_of_ne_nil hP.1)
          have hlen2 : (P ++ [1]).length - 1 = P.length := by simp
          rw [hlen2, ← hlen1, spinePrefix_succ, ← hsp]
        · refine Or.inr ?_
          rw [prependSeq_append, prependSeq_singleton_constSeq]
          exact hgt
      | succ t' =>
        have hb_eq : b = t' + 2 := by simp [b, ht₀]
        have hmin : ¬ Q t' := Nat.find_min hQ (by omega : t' < t₀)
        dsimp only [Q] at hmin
        push Not at hmin
        have hend := infMultipleZetaStar_prepend_succ_const_one hP.2.2.1 hP.2.1
          (by omega : 1 ≤ t' + 1) (fun h ↦ absurd h hP.1)
        rw [hb_eq]
        exact Or.inr (hend.symm ▸ hmin)

private noncomputable def greedyChain (x : ℝ) (a : ℕ) (hinit : GreedyPrefixInv x [a])
    (hnext : ∀ P : List ℕ, GreedyPrefixInv x P → ∃ b : ℕ, GreedyPrefixInv x (P ++ [b])) :
    (r : ℕ) → {P : List ℕ // GreedyPrefixInv x P ∧ P.length = r + 1}
  | 0 => ⟨[a], hinit, rfl⟩
  | r + 1 =>
    let cur := greedyChain x a hinit hnext r
    let b := Classical.choose (hnext cur.1 cur.2.1)
    ⟨cur.1 ++ [b], Classical.choose_spec (hnext cur.1 cur.2.1), by simp [cur.2.2]⟩

private lemma exists_admissible_of_greedy_chain {x : ℝ}
    (pref : ℕ → List ℕ)
    (hinv : ∀ r : ℕ, GreedyPrefixInv x (pref r))
    (hlen : ∀ r : ℕ, (pref r).length = r + 1)
    (hstep : ∀ r : ℕ, ∃ b : ℕ, pref (r + 1) = pref r ++ [b]) :
    ∃ k : ℕ → ℕ, IsAdmissibleInfIndex k ∧ infMultipleZetaStar k = x := by
  let k : ℕ → ℕ := fun j ↦ (pref j)[j]'(by rw [hlen j]; exact Nat.lt_succ_self j)
  have hcoh : ∀ (r j : ℕ) (hjr : j ≤ r),
      (pref r)[j]'(by rw [hlen r]; omega) = k j := by
    intro r
    induction r with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rfl
    | succ m ih =>
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hjm
      · rfl
      · obtain ⟨b, hb⟩ := hstep m
        have hlen_b : (pref m ++ [b]).length = m + 2 := by simp [hlen m]
        have hget : (pref (m + 1))[j]'(by rw [hlen (m + 1)]; omega) =
            (pref m ++ [b])[j]'(by rw [hlen_b]; omega) := by
          congr 1
        rw [hget, List.getElem_append_left (by rw [hlen m]; exact hjm)]
        exact ih j (by omega)
  have hlist : ∀ r : ℕ, (List.ofFn fun j : Fin (r + 1) ↦ k j) = pref r := by
    intro r
    refine List.ext_getElem (by simp [hlen r]) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_ofFn]
    exact (hcoh r j (by simp at hj1; omega)).symm
  have hk1 : ∀ j, 1 ≤ k j := fun j ↦
    (hinv j).2.2.1 _ (List.getElem_mem (by rw [hlen j]; exact Nat.lt_succ_self j))
  have hk0 : 2 ≤ k 0 := (hinv 0).2.1 (hinv 0).1
  have hnot_spine : ¬ (k 0 = 2 ∧ ∀ j ≥ 1, k j = 1) := by
    rintro ⟨hk0_eq, hk1_eq⟩
    obtain ⟨N, hN⟩ := exists_nat_gt x
    set r : ℕ := N + 1
    have hsp_eq : pref r = spinePrefix r := by
      refine List.ext_getElem (by rw [hlen r, spinePrefix_length]) fun j hj1 hj2 ↦ ?_
      rcases j with _ | j'
      · rw [hcoh r 0 (Nat.zero_le r)]
        simpa using hk0_eq
      · rw [hcoh r (j' + 1) (by rw [hlen r] at hj1; omega),
          spinePrefix_getElem_succ r (by rw [spinePrefix_length] at hj2; omega)]
        exact hk1_eq (j' + 1) (by omega)
    have hlt := (hinv r).2.2.2.1
    rw [hsp_eq, spinePrefix_def, multipleZetaStar_two_cons_replicate r] at hlt
    have hzeta := one_lt_tsum_inv_pow (by omega : 2 ≤ r + 2)
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((r + 1 : ℕ) : ℝ) <
        ((r + 1 : ℕ) : ℝ) * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (r + 2)) := by
      simpa using mul_lt_mul_of_pos_left hzeta hr_pos
    have h2 : (N : ℝ) < ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N < r + 1)
    linarith
  have hk : IsAdmissibleInfIndex k := ⟨hk1, hk0, hnot_spine⟩
  have htend := (tendsto_multipleZetaStar_of_isAdmissibleInfIndex hk).comp (tendsto_add_atTop_nat 1)
  have htend_pref : Tendsto (fun r : ℕ ↦ multipleZetaStar (pref r)) atTop
      (𝓝 (infMultipleZetaStar k)) := by
    refine htend.congr fun r ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hlist r]
  have hle_x : infMultipleZetaStar k ≤ x :=
    le_of_tendsto htend_pref (Eventually.of_forall fun r ↦ (hinv r).2.2.2.1.le)
  have hex_nonsp : ∃ j₀ : ℕ, (j₀ = 0 ∧ 3 ≤ k 0) ∨ (1 ≤ j₀ ∧ 2 ≤ k j₀) := by
    by_cases hk0_3 : 3 ≤ k 0
    · exact ⟨0, Or.inl ⟨rfl, hk0_3⟩⟩
    · have hk0_2 : k 0 = 2 := by omega
      have hex : ∃ j ≥ 1, k j ≠ 1 := by
        by_contra! hall
        exact hnot_spine ⟨hk0_2, hall⟩
      obtain ⟨j, hj1, hjne⟩ := hex
      have hkj2 : 2 ≤ k j := by have := hk1 j; omega
      exact ⟨j, Or.inr ⟨hj1, hkj2⟩⟩
  obtain ⟨j₀, hj₀_spec⟩ := hex_nonsp
  have hpref_gt : ∀ r ≥ j₀, x < infMultipleZetaStar (prependSeq (pref r) (constSeq 1)) := by
    intro r hr
    rcases (hinv r).2.2.2.2 with hsp | hgt
    · exfalso
      have hlen_sub : (pref r).length - 1 = r := by rw [hlen r]; omega
      rw [hlen_sub] at hsp
      rcases hj₀_spec with ⟨rfl, h3⟩ | ⟨h1, h2⟩
      · have h0 : (pref r)[0]'(by rw [hlen r]; omega) = (spinePrefix r)[0] := by congr 1
        rw [spinePrefix_getElem_zero, hcoh r 0 (Nat.zero_le r)] at h0
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j₀ = j' + 1 := ⟨j₀ - 1, by omega⟩
        have hj' : (pref r)[j' + 1]'(by rw [hlen r]; omega) =
            (spinePrefix r)[j' + 1]'(by simp; omega) := by
          congr 1
        rw [spinePrefix_getElem_succ r (by omega), hcoh r (j' + 1) hr] at hj'
        omega
    · exact hgt
  have hx_le : x ≤ infMultipleZetaStar k := by
    by_cases hevent : ∃ R ≥ j₀, ∀ j ≥ R, k j = 1
    · obtain ⟨R, hRj₀, hR1⟩ := hevent
      have hseq_eq : prependSeq (pref R) (constSeq 1) = k := by
        ext j
        by_cases hj : j < (pref R).length
        · rw [prependSeq_of_lt _ hj]
          exact hcoh R j (by rw [hlen R] at hj; omega)
        · rw [prependSeq_of_le _ (not_lt.mp hj), constSeq_apply]
          rw [hlen R] at hj
          exact (hR1 j (by omega)).symm
      have hlt := hpref_gt R hRj₀
      rw [hseq_eq] at hlt
      exact hlt.le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hgeom : Tendsto (fun r : ℕ ↦ (3 / 4 : ℝ) ^ (r - j₀ - 1)) atTop (𝓝 0) := by
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (by norm_num : (3 / 4 : ℝ) < 1)
        exact h0.comp ((tendsto_sub_atTop_nat 1).comp (tendsto_sub_atTop_nat j₀))
      have hsum_tend := (htend_pref.comp (tendsto_sub_atTop_nat 1)).add hgeom
      rw [add_zero] at hsum_tend
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsum_tend ε hε
      have hex_ge : ∃ r ≥ max M (j₀ + 1), k r ≠ 1 := by
        by_contra! hall
        exact hevent ⟨max M (j₀ + 1), le_trans (by omega) (le_max_right M (j₀ + 1)), hall⟩
      obtain ⟨r, hr_ge, hkr_ne⟩ := hex_ge
      have hMr : M ≤ r := le_trans (le_max_left M (j₀ + 1)) hr_ge
      have hjr : j₀ + 1 ≤ r := le_trans (le_max_right M (j₀ + 1)) hr_ge
      have hkr2 : 2 ≤ k r := by have := hk1 r; omega
      obtain ⟨b, hb⟩ := hstep (r - 1)
      have hr_eq : (r - 1) + 1 = r := by omega
      rw [hr_eq] at hb
      have hb_eq : b = k r := by
        have hlen_prev : (pref (r - 1)).length = r := by rw [hlen (r - 1)]; omega
        have hlen_b : (pref (r - 1) ++ [b]).length = r + 1 := by simp [hlen_prev]
        have hget : (pref r)[r]'(by rw [hlen r]; exact Nat.lt_succ_self r) =
            (pref (r - 1) ++ [b])[r]'(by rw [hlen_b]; exact Nat.lt_succ_self r) := by
          congr 1
        rw [hcoh r r le_rfl, List.getElem_append_right (by omega)] at hget
        simp only [hlen_prev, Nat.sub_self, List.getElem_singleton] at hget
        exact hget.symm
      have hlt_x := hpref_gt r (by omega)
      rw [hb, hb_eq] at hlt_x
      have hend := infMultipleZetaStar_prepend_succ_const_one (hinv (r - 1)).2.2.1
        (hinv (r - 1)).2.1 (by omega : 1 ≤ k r - 1) (fun h ↦ absurd h (hinv (r - 1)).1)
      have hkr_sub : (k r - 1) + 1 = k r := by omega
      rw [hkr_sub] at hend
      rw [hend] at hlt_x
      have hj₀_prev : j₀ < (pref (r - 1)).length := by rw [hlen (r - 1)]; omega
      have hnot_prev : (j₀ = 0 ∧ 3 ≤ (pref (r - 1))[0]'(by rw [hlen (r - 1)]; omega)) ∨
          (1 ≤ j₀ ∧ 2 ≤ (pref (r - 1))[j₀]'hj₀_prev) := by
        rcases hj₀_spec with ⟨rfl, h3⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨rfl, ?_⟩
          rw [hcoh (r - 1) 0 (Nat.zero_le _)]
          exact h3
        · refine Or.inr ⟨h1, ?_⟩
          rw [hcoh (r - 1) j₀ (by omega)]
          exact h2
      have hsub_le := multipleZetaStar_append_singleton_sub_le (hinv (r - 1)).1
        ((hinv (r - 1)).2.1 (hinv (r - 1)).1) (hinv (r - 1)).2.2.1 hj₀_prev hnot_prev
        (by omega : 1 ≤ k r - 1)
      rw [hlen (r - 1), hr_eq] at hsub_le
      have hdist := hM r hMr
      rw [Real.dist_eq, abs_lt] at hdist
      dsimp only [Function.comp_apply] at hdist
      linarith
  exact ⟨k, hk, le_antisymm hle_x hx_le⟩

/-- Surjectivity of $\eta : \mathcal{T} \to (1, +\infty)$. -/
theorem surjOn_infMultipleZetaStar_Ioi :
    Set.SurjOn infMultipleZetaStar {k | IsAdmissibleInfIndex k} (Set.Ioi 1) := by
  intro x hx
  rw [Set.mem_Ioi] at hx
  by_cases hbase_eq : ∃ a : ℕ, 2 ≤ a ∧ multipleZetaStar [a] = x
  · obtain ⟨a, ha2, haeq⟩ := hbase_eq
    refine ⟨prependSeq [a + 1] (constSeq 1), ?_, ?_⟩
    · exact isAdmissibleInfIndex_prependSeq_snoc_constSeq [] (a + 1) 1
        (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h) (by omega) le_rfl (fun _ ↦ by omega)
        (fun _ ↦ ⟨fun _ ↦ by omega, fun _ h ↦ absurd h (by simp)⟩)
    · have hend := infMultipleZetaStar_prepend_succ_const_one (P := []) (i := a)
        (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ ha2)
      rw [List.nil_append] at hend
      exact hend.trans haeq
  · obtain ⟨a₀, ha₀2, ha₀le⟩ := exists_two_le_multipleZetaStar_singleton_le hx
    let P₀ : ℕ → Prop := fun t ↦ multipleZetaStar [t + 2] ≤ x
    have hP₀ : ∃ t, P₀ t := ⟨a₀ - 2, by simpa [P₀, Nat.sub_add_cancel ha₀2] using ha₀le⟩
    classical
    let t₀ := Nat.find hP₀
    let a := t₀ + 2
    have hale : multipleZetaStar [a] ≤ x := Nat.find_spec hP₀
    have hane : multipleZetaStar [a] ≠ x := fun h ↦ hbase_eq ⟨a, by omega, h⟩
    have halt : multipleZetaStar [a] < x := lt_of_le_of_ne hale hane
    have hinit : GreedyPrefixInv x [a] := by
      refine ⟨by simp, fun _ ↦ by simpa using (by omega : 2 ≤ a),
        fun z hz ↦ by rw [List.mem_singleton.mp hz]; omega, halt, ?_⟩
      cases ht₀ : t₀ with
      | zero =>
        have ha2 : a = 2 := by simp [a, ht₀]
        rw [ha2]
        exact Or.inl rfl
      | succ t' =>
        have ha_eq : a = t' + 3 := by simp [a, ht₀]
        have hmin : ¬ P₀ t' := Nat.find_min hP₀ (by omega : t' < t₀)
        dsimp only [P₀] at hmin
        push Not at hmin
        have hend := infMultipleZetaStar_prepend_succ_const_one (P := []) (i := t' + 2)
          (fun _ h ↦ nomatch h) (fun h ↦ absurd rfl h) (by omega) (fun _ ↦ by omega)
        rw [ha_eq]
        exact Or.inr (by simpa using hend.symm ▸ hmin)
    by_cases hend_eq : ∃ P : List ℕ, GreedyPrefixInv x P ∧
        ∃ b : ℕ, 1 ≤ b ∧ multipleZetaStar (P ++ [b]) = x
    · obtain ⟨P, hP, b, hb1, hbeq⟩ := hend_eq
      refine ⟨prependSeq (P ++ [b + 1]) (constSeq 1), ?_, ?_⟩
      · exact isAdmissibleInfIndex_prependSeq_snoc_constSeq P (b + 1) 1
          hP.2.2.1 hP.2.1 (by omega) le_rfl (fun h ↦ absurd h hP.1)
          (fun _ ↦ ⟨fun h ↦ absurd h hP.1, fun _ _ ↦ by omega⟩)
      · have hend := infMultipleZetaStar_prepend_succ_const_one hP.2.2.1 hP.2.1 hb1
          (fun h ↦ absurd h hP.1)
        exact hend.trans hbeq
    · have hnext : ∀ P : List ℕ, GreedyPrefixInv x P → ∃ b : ℕ, GreedyPrefixInv x (P ++ [b]) :=
        fun P hP ↦ (greedy_step_or_exact hP).resolve_left fun hex ↦ hend_eq ⟨P, hP, hex⟩
      let pref := greedyChain x a hinit hnext
      exact exists_admissible_of_greedy_chain (fun r ↦ (pref r).1) (fun r ↦ (pref r).2.1)
        (fun r ↦ (pref r).2.2) (fun r ↦ ⟨_, rfl⟩)

/-- Bijectivity of $\eta : \mathcal{T} \to (1, +\infty)$. -/
theorem bijOn_infMultipleZetaStar_Ioi :
    Set.BijOn infMultipleZetaStar {k | IsAdmissibleInfIndex k} (Set.Ioi 1) :=
  ⟨fun _ hk ↦ one_lt_infMultipleZetaStar hk, injOn_infMultipleZetaStar,
    surjOn_infMultipleZetaStar_Ioi⟩

/-- Canonical equivalence $\eta : \mathcal{T} \xrightarrow{\sim} (1, +\infty)$ between admissible
infinite index sequences and real numbers greater than $1$. -/
noncomputable def infMultipleZetaStarEquiv :
    {k : ℕ → ℕ // IsAdmissibleInfIndex k} ≃ Set.Ioi (1 : ℝ) :=
  bijOn_infMultipleZetaStar_Ioi.equiv infMultipleZetaStar

/-- Evaluating `MultipleZeta.infMultipleZetaStarEquiv` returns
`MultipleZeta.infMultipleZetaStar`. -/
@[simp, grind =]
theorem infMultipleZetaStarEquiv_apply (k : {k : ℕ → ℕ // IsAdmissibleInfIndex k}) :
    (infMultipleZetaStarEquiv k : ℝ) = infMultipleZetaStar k.1 :=
  rfl

/-- Applying `MultipleZeta.infMultipleZetaStar` to the inverse of
`MultipleZeta.infMultipleZetaStarEquiv` recovers the target real number. -/
@[simp, grind =]
theorem infMultipleZetaStarEquiv_symm_apply (y : Set.Ioi (1 : ℝ)) :
    infMultipleZetaStar (infMultipleZetaStarEquiv.symm y).1 = y.1 := by
  change (infMultipleZetaStarEquiv (infMultipleZetaStarEquiv.symm y) : ℝ) = y.1
  rw [Equiv.apply_symm_apply]

end BijectionOntoIoi

end MultipleZeta
