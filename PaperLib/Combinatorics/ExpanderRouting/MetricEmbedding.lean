module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Matoušek's $\ell_1$ Poincaré Inequality and Bourgain's Metric-Distortion Cut-Metric Bounds

This module develops the metric-embedding and cut-metric bridge from $\beta$-edge-expansion to
multicommodity shortest-path bounds on canonical finite `PseudoMetricSpace` and `SimpleGraph V`
carriers:

1. **Product Bernoulli subset sampling and Bourgain's dyadic distortion bound**:
   `Metric.bernSubsetProb`, `Metric.bernSubsetExpect`, coordinate factorization, disjoint
   hitting-avoidance probability, and Bourgain's finite-pseudometric distortion bound
   $\frac{1}{24} d(u, v) \le \sum_{t=0}^{\lfloor \log_2 |V| \rfloor}
   \mathbb{E}_{S \sim \mathrm{Bern}(2^{-(t+1)})}[|d(u, S) - d(v, S)|]$.
2. **Discrete coarea and Matoušek's $\ell_1$ Poincaré inequality**: `SimpleGraph.edgeAbsDiff`
   and `SimpleGraph.prefixFinset`, the discrete coarea identity, explicit-median and existential
   $\ell_1$ Poincaré inequalities on $\beta$-edge-expanders, and the partial-matching $\ell_1$
   bound $\sum_{(u, v) \in M} |g(u) - g(v)| \le \frac{1}{\beta} \sum_{e \in E} |g(x) - g(y)|$.
3. **Weighted shortest simple-path pseudometric and expander cut-metric inequalities**:
   `SimpleGraph.weightedPathDist`, `SimpleGraph.weightedSubsetDist`, attainment, pseudometric
   axioms, `PseudoMetricSpace` packaging, $1$-Lipschitzness of subset distances, and the
   partial-matching ($\frac{96 \ln |V|}{\beta}$) and all-pairs ($\frac{192 |V| \ln |V|}{\beta}$)
   expander cut-metric inequalities.

## Main declarations

- **Bernoulli subset sampling and Bourgain distortion**: `Metric.bernSubsetProb`,
  `Metric.bernSubsetProb_def`, `Metric.bernSubsetProb_eq_prod`, `Metric.bernSubsetProb_nonneg`,
  `Metric.sum_bernSubsetProb_eq_one`, `Metric.sum_bernSubsetProb_disjoint`,
  `Metric.sum_bernSubsetProb_inter_nonempty_disjoint`, `Metric.bernSubsetExpect`,
  `Metric.bernSubsetExpect_def`, `Metric.bernSubsetExpect_nonneg`, `Metric.bernSubsetExpect_mono`,
  `Metric.bernSubsetExpect_const`, `Metric.bernSubsetExpect_sum`,
  `Metric.one_div_twentyFour_mul_dist_le_sum_bernSubsetExpect`.
- **Discrete coarea and $\ell_1$ Poincaré**: `SimpleGraph.edgeAbsDiff`,
  `SimpleGraph.edgeAbsDiff_def`, `SimpleGraph.edgeAbsDiff_mk`, `SimpleGraph.edgeAbsDiff_nonneg`,
  `SimpleGraph.prefixFinset`, `SimpleGraph.prefixFinset_def`, `SimpleGraph.mem_prefixFinset`,
  `SimpleGraph.card_prefixFinset`, `SimpleGraph.sum_edgeAbsDiff_eq_sum_edgeBoundaryFinset`,
  `SimpleGraph.IsEdgeExpander.median_l1_poincare`,
  `SimpleGraph.IsEdgeExpander.exists_median_l1_poincare`,
  `SimpleGraph.IsEdgeExpander.sum_partialMatching_abs_sub_le`.
- **Weighted shortest simple-path pseudometric**: `SimpleGraph.weightedPathDist`,
  `SimpleGraph.weightedPathDist_def`, `SimpleGraph.Path.sum_map_edges_eq_sum_toFinset`,
  `SimpleGraph.weightedPathDist_le_sum_map_edges`,
  `SimpleGraph.Reachable.exists_path_weightedPathDist_eq`,
  `SimpleGraph.Connected.exists_path_weightedPathDist_eq`, `SimpleGraph.weightedPathDist_nonneg`,
  `SimpleGraph.weightedPathDist_self`, `SimpleGraph.weightedPathDist_comm`,
  `SimpleGraph.Connected.weightedPathDist_triangle`, `SimpleGraph.weightedPathDist_le_of_adj`,
  `SimpleGraph.Connected.weightedPseudoMetricSpace`,
  `SimpleGraph.Connected.weightedPseudoMetricSpace_dist`, `SimpleGraph.weightedSubsetDist`,
  `SimpleGraph.weightedSubsetDist_def`, `SimpleGraph.weightedSubsetDist_empty`,
  `SimpleGraph.weightedSubsetDist_eq_inf'`, `SimpleGraph.weightedSubsetDist_nonneg`,
  `SimpleGraph.weightedSubsetDist_le_of_mem`, `SimpleGraph.Connected.weightedSubsetDist_eq_infDist`,
  `SimpleGraph.abs_weightedSubsetDist_sub_le_weightedPathDist`,
  `SimpleGraph.abs_weightedSubsetDist_sub_le_of_adj`.
- **Expander cut-metric inequalities**:
  `SimpleGraph.IsEdgeExpander.sum_partialMatching_weightedPathDist_le`,
  `SimpleGraph.IsEdgeExpander.sum_allPairs_weightedPathDist_le`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Metric

/-! ### 1. Product Bernoulli Subset Sampling and Bourgain's Dyadic Distortion Bound -/

section BernoulliSubsets

/-- Under the product $\mathrm{Bern}(p)$ distribution on subsets of a finite type `V`, the
probability weight assigned to `S : Finset V` is `p ^ #S * (1 - p) ^ (Fintype.card V - #S)`. -/
noncomputable def bernSubsetProb {V : Type*} [Fintype V] (p : ℝ) (S : Finset V) : ℝ :=
  p ^ #S * (1 - p) ^ (Fintype.card V - #S)

/-- Definitional expansion of `Metric.bernSubsetProb`. -/
theorem bernSubsetProb_def {V : Type*} [Fintype V] (p : ℝ) (S : Finset V) :
    bernSubsetProb p S = p ^ #S * (1 - p) ^ (Fintype.card V - #S) := rfl

/-- Coordinatewise product representation of `Metric.bernSubsetProb`. -/
theorem bernSubsetProb_eq_prod {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (S : Finset V) :
    bernSubsetProb p S = ∏ x : V, if x ∈ S then p else 1 - p := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hmem : (univ.filter fun x : V ↦ x ∈ S) = S := by ext x; simp
  have hnotmem : (univ.filter fun x : V ↦ x ∉ S) = Sᶜ := by ext x; simp
  rw [hmem, hnotmem, Finset.card_compl, bernSubsetProb_def]

/-- For `p ∈ [0, 1]`, every subset `S : Finset V` has nonnegative `bernSubsetProb`. -/
theorem bernSubsetProb_nonneg {V : Type*} [Fintype V] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset V) : 0 ≤ bernSubsetProb p S :=
  mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

private def finsetEquivBoolFun (V : Type*) [Fintype V] [DecidableEq V] : Finset V ≃ (V → Bool) where
  toFun S x := decide (x ∈ S)
  invFun b := univ.filter fun x ↦ b x = true
  left_inv S := by ext x; simp
  right_inv b := by funext x; simp

private lemma sum_finset_prod_decide {V : Type*} [Fintype V] [DecidableEq V]
    (φ : V → Bool → ℝ) :
    (∑ S : Finset V, ∏ x : V, φ x (decide (x ∈ S))) = ∏ x : V, (φ x true + φ x false) := by
  refine (Equiv.sum_comp (finsetEquivBoolFun V) fun b ↦ ∏ x : V, φ x (b x)).trans ?_
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun x _ ↦ Fintype.sum_bool (φ x)

/-- Total mass of `Metric.bernSubsetProb` over all `S : Finset V` equals `1`. -/
@[simp, grind =]
theorem sum_bernSubsetProb_eq_one {V : Type*} [Fintype V] (p : ℝ) :
    ∑ S : Finset V, bernSubsetProb p S = 1 := by
  classical
  have hprod : ∀ S : Finset V,
      bernSubsetProb p S = ∏ x : V, (if decide (x ∈ S) then p else 1 - p) := fun S ↦ by
    rw [bernSubsetProb_eq_prod]
    exact Finset.prod_congr rfl fun x _ ↦ by simp
  simp_rw [hprod]
  rw [sum_finset_prod_decide fun (_ : V) (b : Bool) ↦ if b then p else 1 - p]
  simp

/-- Avoidance probability under `Metric.bernSubsetProb` for `Disjoint S B`. -/
theorem sum_bernSubsetProb_disjoint {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ)
    (B : Finset V) :
    (∑ S : Finset V with Disjoint S B, bernSubsetProb p S) = (1 - p) ^ #B := by
  let φ : V → Bool → ℝ := fun x b ↦
    if x ∈ B then (if b then 0 else 1 - p) else (if b then p else 1 - p)
  have hterm : ∀ S : Finset V, (if Disjoint S B then bernSubsetProb p S else 0) =
      ∏ x : V, φ x (decide (x ∈ S)) := fun S ↦ by
    by_cases hdisj : Disjoint S B
    · simp only [hdisj, ↓reduceIte, bernSubsetProb_eq_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hxB : x ∈ B
      · simp [φ, hxB, Finset.disjoint_right.mp hdisj hxB]
      · simp [φ, hxB]
    · simp only [hdisj, ↓reduceIte]
      obtain ⟨x₀, hx₀S, hx₀B⟩ := Finset.not_disjoint_iff.mp hdisj
      exact (Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [φ, hx₀B, hx₀S])).symm
  rw [Finset.sum_filter]
  simp_rw [hterm]
  rw [sum_finset_prod_decide φ]
  have hsum : ∀ x : V, φ x true + φ x false = if x ∈ B then 1 - p else 1 := fun x ↦ by
    by_cases hxB : x ∈ B <;> simp [φ, hxB]
  simp_rw [hsum]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hB : (univ.filter fun x : V ↦ x ∈ B) = B := by ext x; simp
  rw [hB]

/-- Hitting-and-avoidance probability for disjoint sets `A` and `B` under `bernSubsetProb`. -/
theorem sum_bernSubsetProb_inter_nonempty_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) {A B : Finset V} (hAB : Disjoint A B) :
    (∑ S : Finset V with (S ∩ A).Nonempty ∧ Disjoint S B, bernSubsetProb p S) =
      (1 - (1 - p) ^ #A) * (1 - p) ^ #B := by
  have hpart : ∀ S : Finset V, (if Disjoint S B then bernSubsetProb p S else 0) =
      (if (S ∩ A).Nonempty ∧ Disjoint S B then bernSubsetProb p S else 0) +
        (if Disjoint S (A ∪ B) then bernSubsetProb p S else 0) := fun S ↦ by
    have h1 : (S ∩ A).Nonempty ↔ ¬ Disjoint S A := Finset.not_disjoint_iff_nonempty_inter.symm
    have h2 : Disjoint S (A ∪ B) ↔ Disjoint S A ∧ Disjoint S B := Finset.disjoint_union_right
    by_cases hSB : Disjoint S B <;> by_cases hSA : Disjoint S A <;> simp [h1, h2, hSB, hSA]
  have hsum := Finset.sum_congr (rfl : (univ : Finset (Finset V)) = univ) fun S _ ↦ hpart S
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    sum_bernSubsetProb_disjoint p B, sum_bernSubsetProb_disjoint p (A ∪ B),
    Finset.card_union_of_disjoint hAB, pow_add] at hsum
  linarith

/-- Expectation of `f : Finset V → ℝ` under the product $\mathrm{Bern}(p)$ subset distribution. -/
noncomputable def bernSubsetExpect {V : Type*} [Fintype V] (p : ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ S : Finset V, bernSubsetProb p S * f S

/-- Definitional expansion of `Metric.bernSubsetExpect`. -/
theorem bernSubsetExpect_def {V : Type*} [Fintype V] (p : ℝ) (f : Finset V → ℝ) :
    bernSubsetExpect p f = ∑ S : Finset V, bernSubsetProb p S * f S := rfl

/-- Nonnegativity of `Metric.bernSubsetExpect` for `p ∈ [0, 1]` and pointwise nonnegative `f`. -/
theorem bernSubsetExpect_nonneg {V : Type*} [Fintype V] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {f : Finset V → ℝ} (hf : ∀ S, 0 ≤ f S) : 0 ≤ bernSubsetExpect p f :=
  Finset.sum_nonneg fun S _ ↦ mul_nonneg (bernSubsetProb_nonneg hp₀ hp₁ S) (hf S)

/-- Monotonicity of `Metric.bernSubsetExpect` for `p ∈ [0, 1]`. -/
theorem bernSubsetExpect_mono {V : Type*} [Fintype V] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {f g : Finset V → ℝ} (hfg : ∀ S, f S ≤ g S) : bernSubsetExpect p f ≤ bernSubsetExpect p g :=
  Finset.sum_le_sum fun S _ ↦
    mul_le_mul_of_nonneg_left (hfg S) (bernSubsetProb_nonneg hp₀ hp₁ S)

/-- Expectation of a constant function under `Metric.bernSubsetExpect`. -/
@[simp]
theorem bernSubsetExpect_const {V : Type*} [Fintype V] (p c : ℝ) :
    bernSubsetExpect p (fun (_ : Finset V) ↦ c) = c := by
  rw [bernSubsetExpect_def, ← Finset.sum_mul, sum_bernSubsetProb_eq_one (V := V) p, one_mul]

/-- Finite-sum linearity of `Metric.bernSubsetExpect`. -/
theorem bernSubsetExpect_sum {V ι : Type*} [Fintype V] (p : ℝ) (s : Finset ι)
    (g : ι → Finset V → ℝ) :
    bernSubsetExpect p (fun S ↦ ∑ i ∈ s, g i S) = ∑ i ∈ s, bernSubsetExpect p (g i) := by
  simp_rw [bernSubsetExpect_def, Finset.mul_sum]; exact Finset.sum_comm

private lemma one_div_twelve_le_dyadic_hit_avoid {t a b : ℕ} (ha : 2 ^ t ≤ a)
    (hb : b < 2 ^ (t + 1)) :
    (1 / 12 : ℝ) ≤
      (1 - (1 - ((1 : ℝ) / 2) ^ (t + 1)) ^ a) * (1 - ((1 : ℝ) / 2) ^ (t + 1)) ^ b := by
  let p : ℝ := ((1 : ℝ) / 2) ^ (t + 1)
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [pow_succ]
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1) (n := t)]
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have h1p_le1 : 1 - p ≤ 1 := by linarith
  have h2t_mul_p : ((2 ^ t : ℕ) : ℝ) * p = 1 / 2 := by
    dsimp only [p]; rw [pow_succ, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]; norm_num
  have hexp_neg_half : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have hexp1 : (9 : ℝ) / 4 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_neg1 : Real.exp (-1) < 4 / 9 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have hmul : (Real.exp (-1 / 2)) ^ 2 = Real.exp (-1) := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2), hmul]
  have hhit : (1 / 3 : ℝ) ≤ 1 - (1 - p) ^ a := by
    have hpow_a : (1 - p) ^ a ≤ (1 - p) ^ (2 ^ t) := pow_le_pow_of_le_one h1p_nn h1p_le1 ha
    have h1p_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow_exp : (1 - p) ^ (2 ^ t) ≤ Real.exp (-1 / 2) :=
      (pow_le_pow_left₀ h1p_nn h1p_exp (2 ^ t)).trans_eq
        (by rw [← Real.exp_nat_mul]; ring_nf; rw [h2t_mul_p]; ring_nf)
    linarith
  have havoid : (1 / 4 : ℝ) ≤ (1 - p) ^ b := by
    have hbern : (1 / 2 : ℝ) ≤ (1 - p) ^ (2 ^ t) := by
      have h := one_add_mul_le_pow (a := -p) (by linarith) (2 ^ t)
      rw [sub_eq_add_neg]; linarith [h, h2t_mul_p]
    have hpow2 : (1 - p) ^ (2 ^ (t + 1)) = ((1 - p) ^ (2 ^ t)) ^ 2 := by rw [pow_succ, pow_mul]
    exact (by rw [hpow2]; nlinarith : (1 / 4 : ℝ) ≤ (1 - p) ^ (2 ^ (t + 1))).trans
      (pow_le_pow_of_le_one h1p_nn h1p_le1 hb.le)
  exact (by norm_num : (1 / 12 : ℝ) = (1 / 3) * (1 / 4)).trans_le
    (mul_le_mul hhit havoid (by norm_num) (by linarith))

private lemma single_scale_bourgain_step {V : Type*} [PseudoMetricSpace V] [Fintype V]
    {x y : V} {r₀ r₁ : ℝ} {t : ℕ} (hr : r₀ < r₁) (hsum : r₀ + r₁ ≤ dist x y)
    {A B : Finset V} (hA_sub : ∀ z ∈ A, dist y z ≤ r₀)
    (hB_iff : ∀ z : V, z ∈ B ↔ dist x z < r₁)
    (hA : 2 ^ t ≤ #A) (hB : #B < 2 ^ (t + 1)) :
    (1 / 12 : ℝ) * (r₁ - r₀) ≤
      bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
        (fun S : Finset V ↦ |infDist x (S : Set V) - infDist y (S : Set V)|) := by
  classical
  let p : ℝ := ((1 : ℝ) / 2) ^ (t + 1)
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
    have htri : dist x y ≤ dist x z + dist y z := by rw [dist_comm y z]; exact dist_triangle x z y
    linarith [hA_sub z hzA, (hB_iff z).mp hzB]
  let E : Finset (Finset V) := univ.filter fun S : Finset V ↦ (S ∩ A).Nonempty ∧ Disjoint S B
  have hsep : ∀ S ∈ E, r₁ - r₀ ≤ |infDist x (S : Set V) - infDist y (S : Set V)| := fun S hSE ↦ by
    obtain ⟨⟨z, hzSA⟩, hSB⟩ := (Finset.mem_filter.mp hSE).2
    obtain ⟨hzS, hzA⟩ := Finset.mem_inter.mp hzSA
    have hy_le : infDist y (S : Set V) ≤ r₀ :=
      (infDist_le_dist_of_mem (Finset.mem_coe.mpr hzS)).trans (hA_sub z hzA)
    have hx_ge : r₁ ≤ infDist x (S : Set V) :=
      (le_infDist ⟨z, Finset.mem_coe.mpr hzS⟩).mpr fun s hsS ↦
        not_lt.mp fun hlt ↦ Finset.disjoint_left.mp hSB (Finset.mem_coe.mp hsS) ((hB_iff s).mpr hlt)
    exact (by linarith : r₁ - r₀ ≤ infDist x (S : Set V) - infDist y (S : Set V)).trans
      (le_abs_self _)
  calc
    (1 / 12 : ℝ) * (r₁ - r₀)
      ≤ ((1 - (1 - p) ^ #A) * (1 - p) ^ #B) * (r₁ - r₀) :=
        mul_le_mul_of_nonneg_right (one_div_twelve_le_dyadic_hit_avoid hA hB) (by linarith)
    _ = ∑ S ∈ E, bernSubsetProb p S * (r₁ - r₀) := by
        rw [← sum_bernSubsetProb_inter_nonempty_disjoint p hAB, Finset.sum_mul]
    _ ≤ ∑ S ∈ E, bernSubsetProb p S * |infDist x (S : Set V) - infDist y (S : Set V)| :=
        Finset.sum_le_sum fun S hSE ↦
          mul_le_mul_of_nonneg_left (hsep S hSE) (bernSubsetProb_nonneg hp₀ hp₁ S)
    _ ≤ bernSubsetExpect p
          (fun S : Finset V ↦ |infDist x (S : Set V) - infDist y (S : Set V)|) := by
        rw [bernSubsetExpect_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun S _ _ ↦
          mul_nonneg (bernSubsetProb_nonneg hp₀ hp₁ S) (abs_nonneg _)

/-- **Bourgain's Dyadic Subset-Sampling Distortion Bound**: in any finite pseudometric space `V`,
for all `u v : V`, `(1 / 24) * dist u v` is bounded above by the sum over dyadic scales
`t ∈ Finset.Iic (Nat.log 2 (Fintype.card V))` of the product $\mathrm{Bern}(2^{-(t+1)})$
expectation of `|infDist u S - infDist v S|`. -/
theorem one_div_twentyFour_mul_dist_le_sum_bernSubsetExpect
    {V : Type*} [PseudoMetricSpace V] [Fintype V] (u v : V) :
    (1 / 24 : ℝ) * dist u v ≤
      ∑ t ∈ Finset.Iic (Nat.log 2 (Fintype.card V)),
        bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
          (fun S : Finset V ↦ |infDist u (S : Set V) - infDist v (S : Set V)|) := by
  classical
  by_cases hD : dist u v ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hD).trans
      (Finset.sum_nonneg fun t _ ↦ bernSubsetExpect_nonneg (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) fun _ ↦ abs_nonneg _)
  · push Not at hD
    let D : ℝ := dist u v
    let T : ℕ := Nat.log 2 (Fintype.card V)
    let openB : V → ℝ → Finset V := fun x r ↦ univ.filter fun z : V ↦ dist x z < r
    let closedB : V → ℝ → Finset V := fun x r ↦ univ.filter fun z : V ↦ dist x z ≤ r
    let R : ℕ → Set ℝ := fun t ↦
      {r : ℝ | 0 ≤ r ∧ r ≤ D / 2 ∧ #(openB u r) < 2 ^ t ∧ #(openB v r) < 2 ^ t}
    have h0_mem : ∀ t : ℕ, (0 : ℝ) ∈ R t := fun t ↦ by
      have hempty : ∀ x : V, openB x 0 = ∅ := fun x ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
          not_lt_of_ge dist_nonneg (Finset.mem_filter.mp hz).2
      refine ⟨le_rfl, by linarith, ?_, ?_⟩ <;> simp [hempty]
    have hNe : ∀ t : ℕ, (R t).Nonempty := fun t ↦ ⟨0, h0_mem t⟩
    have hBdd : ∀ t : ℕ, BddAbove (R t) := fun t ↦ ⟨D / 2, fun _ hr ↦ hr.2.1⟩
    let rTilde : ℕ → ℝ := fun t ↦ sSup (R t)
    have hr_nonneg : ∀ t : ℕ, 0 ≤ rTilde t := fun t ↦ le_csSup (hBdd t) (h0_mem t)
    have hr_le_half : ∀ t : ℕ, rTilde t ≤ D / 2 := fun t ↦ csSup_le (hNe t) fun _ hr ↦ hr.2.1
    have hr0 : rTilde 0 = 0 := by
      refine le_antisymm (csSup_le (hNe 0) fun r hr ↦ ?_) (hr_nonneg 0)
      by_contra hpos; push Not at hpos
      have hcard : 1 ≤ #(openB u r) :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨mem_univ u, by simpa using hpos⟩⟩
      have hlt : #(openB u r) < 1 := by simpa using hr.2.2.1
      omega
    have hrT1 : rTilde (T + 1) = D / 2 := by
      refine le_antisymm (hr_le_half (T + 1)) (le_csSup (hBdd (T + 1)) ?_)
      have hn_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)
      exact ⟨by linarith, le_rfl, (Finset.card_le_univ _).trans_lt hn_lt,
        (Finset.card_le_univ _).trans_lt hn_lt⟩
    have hopen_lt : ∀ (t : ℕ) (x : V), x = u ∨ x = v → #(openB x (rTilde t)) < 2 ^ t :=
      fun t x hx ↦ by
        by_cases hne : (openB x (rTilde t)).Nonempty
        · obtain ⟨z₀, hz₀, hrstar_eq⟩ := Finset.exists_mem_eq_sup' hne (dist x)
          have hrstar_lt : (openB x (rTilde t)).sup' hne (dist x) < rTilde t :=
            hrstar_eq.trans_lt (Finset.mem_filter.mp hz₀).2
          obtain ⟨r', hr'R, hr'gt⟩ := (lt_csSup_iff (hBdd t) (hNe t)).mp hrstar_lt
          have hsub : openB x (rTilde t) ⊆ openB x r' := fun z hz ↦
            Finset.mem_filter.mpr ⟨mem_univ z, (Finset.le_sup' (dist x) hz).trans_lt hr'gt⟩
          rcases hx with rfl | rfl
          · exact (Finset.card_le_card hsub).trans_lt hr'R.2.2.1
          · exact (Finset.card_le_card hsub).trans_lt hr'R.2.2.2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.two_pow_pos t
    have hclosed_ge : ∀ t : ℕ, rTilde t < D / 2 →
        2 ^ t ≤ #(closedB u (rTilde t)) ∨ 2 ^ t ≤ #(closedB v (rTilde t)) := fun t hlt ↦ by
      by_contra hboth; push Not at hboth
      let U : Finset ℝ :=
        ((univ.image (dist u)) ∪ (univ.image (dist v))).filter fun d ↦ rTilde t < d
      let r' : ℝ := if hU : U.Nonempty then min (D / 2) (U.min' hU) else D / 2
      have hr'_gt : rTilde t < r' := by
        dsimp only [r']; split_ifs with hU
        · exact lt_min hlt (Finset.mem_filter.mp (Finset.min'_mem U hU)).2
        · exact hlt
      have hr'_le : r' ≤ D / 2 := by dsimp only [r']; split_ifs with hU <;> simp
      have hsub_x : ∀ x : V, x = u ∨ x = v → openB x r' ⊆ closedB x (rTilde t) :=
        fun x hx z hz ↦ Finset.mem_filter.mpr ⟨mem_univ z, not_lt.mp fun hgt ↦ by
          have hz_lt : dist x z < r' := (Finset.mem_filter.mp hz).2
          have hzU : dist x z ∈ U := Finset.mem_filter.mpr ⟨by
            rcases hx with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ z))
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ z)), hgt⟩
          have hUne : U.Nonempty := ⟨dist x z, hzU⟩
          have hr'_eq : r' = min (D / 2) (U.min' hUne) := by simp [r', hUne]
          linarith [hr'_eq ▸ min_le_right (D / 2) (U.min' hUne), Finset.min'_le U _ hzU]⟩
      exact not_le_of_gt hr'_gt (le_csSup (hBdd t) ⟨(hr_nonneg t).trans hr'_gt.le, hr'_le,
        (Finset.card_le_card (hsub_x u (Or.inl rfl))).trans_lt hboth.1,
        (Finset.card_le_card (hsub_x v (Or.inr rfl))).trans_lt hboth.2⟩)
    have hstep : ∀ t : ℕ, (1 / 12 : ℝ) * (rTilde (t + 1) - rTilde t) ≤
        bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
          (fun S : Finset V ↦ |infDist u (S : Set V) - infDist v (S : Set V)|) := fun t ↦ by
      by_cases hle : rTilde (t + 1) ≤ rTilde t
      · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)).trans
          (bernSubsetExpect_nonneg (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
            fun _ ↦ abs_nonneg _)
      · push Not at hle
        rcases hclosed_ge t (hle.trans_le (hr_le_half (t + 1))) with hu_ge | hv_ge
        · rw [← show bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
              (fun S : Finset V ↦ |infDist v (S : Set V) - infDist u (S : Set V)|) =
              bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
              (fun S : Finset V ↦ |infDist u (S : Set V) - infDist v (S : Set V)|) by
            simp_rw [abs_sub_comm]]
          exact single_scale_bourgain_step hle (by rw [dist_comm]; linarith [hr_le_half (t + 1)])
            (fun z hz ↦ (Finset.mem_filter.mp hz).2) (fun z ↦ by simp [openB])
            hu_ge (hopen_lt (t + 1) v (Or.inr rfl))
        · exact single_scale_bourgain_step hle (by linarith [hr_le_half (t + 1)])
            (fun z hz ↦ (Finset.mem_filter.mp hz).2) (fun z ↦ by simp [openB])
            hv_ge (hopen_lt (t + 1) u (Or.inl rfl))
    rw [show Finset.Iic T = Finset.range (T + 1) by ext t; simp]
    refine (by rw [← Finset.mul_sum, Finset.sum_range_sub, hrT1, hr0]; ring :
      (1 / 24 : ℝ) * D = ∑ t ∈ Finset.range (T + 1),
        (1 / 12 : ℝ) * (rTilde (t + 1) - rTilde t)).trans_le (Finset.sum_le_sum fun t _ ↦ hstep t)

end BernoulliSubsets

end Metric

namespace SimpleGraph

export Metric (bernSubsetProb bernSubsetProb_def bernSubsetProb_eq_prod bernSubsetProb_nonneg
  sum_bernSubsetProb_eq_one sum_bernSubsetProb_disjoint sum_bernSubsetProb_inter_nonempty_disjoint
  bernSubsetExpect bernSubsetExpect_def bernSubsetExpect_nonneg bernSubsetExpect_mono
  bernSubsetExpect_const bernSubsetExpect_sum
  one_div_twentyFour_mul_dist_le_sum_bernSubsetExpect)

/-! ### 2. Discrete Coarea Formula and Matoušek's $\ell_1$ Poincaré Inequality -/

section MatousekPoincare

/-- Absolute difference `|g x - g y|` of a vertex potential `g : V → ℝ` lifted to `Sym2 V`. -/
noncomputable def edgeAbsDiff {V : Type*} (g : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y ↦ |g x - g y|, fun x y ↦ abs_sub_comm (g x) (g y)⟩ e

/-- Definitional expansion of `SimpleGraph.edgeAbsDiff`. -/
theorem edgeAbsDiff_def {V : Type*} (g : V → ℝ) (e : Sym2 V) :
    edgeAbsDiff g e =
      Sym2.lift ⟨fun x y ↦ |g x - g y|, fun x y ↦ abs_sub_comm (g x) (g y)⟩ e := rfl

/-- Evaluation of `SimpleGraph.edgeAbsDiff` on a displayed pair `s(x, y)`. -/
@[simp, grind =]
theorem edgeAbsDiff_mk {V : Type*} (g : V → ℝ) (x y : V) :
    edgeAbsDiff g s(x, y) = |g x - g y| := rfl

/-- `SimpleGraph.edgeAbsDiff` is nonnegative on every `e : Sym2 V`. -/
theorem edgeAbsDiff_nonneg {V : Type*} (g : V → ℝ) (e : Sym2 V) : 0 ≤ edgeAbsDiff g e := by
  induction e using Sym2.inductionOn with | _ x y => exact abs_nonneg _

/-- Prefix `{v_0, …, v_k}` of size `k.1 + 1` along `v : Fin (Fintype.card V) ≃ V`. -/
def prefixFinset {V : Type*} [Fintype V] (v : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V - 1)) : Finset V :=
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 ≤ k.1).map v.toEmbedding

/-- Definitional expansion of `SimpleGraph.prefixFinset`. -/
theorem prefixFinset_def {V : Type*} [Fintype V] (v : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V - 1)) :
    prefixFinset v k =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 ≤ k.1).map v.toEmbedding := rfl

/-- Membership characterization for `SimpleGraph.prefixFinset`. -/
@[simp, grind =]
theorem mem_prefixFinset {V : Type*} [Fintype V] (v : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V - 1)) (x : V) : x ∈ prefixFinset v k ↔ (v.symm x).1 ≤ k.1 := by
  rw [prefixFinset_def, Finset.mem_map]
  refine ⟨?_, fun hx ↦ ⟨v.symm x, Finset.mem_filter.mpr ⟨mem_univ _, hx⟩, v.apply_symm_apply x⟩⟩
  rintro ⟨i, hi, rfl⟩; simpa using (Finset.mem_filter.mp hi).2

private lemma card_fin_filter_le {n k : ℕ} (hk : k < n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 ≤ k) = k + 1 := by
  rw [show #(Finset.univ.filter fun i : Fin n ↦ i.1 ≤ k) = #(Finset.range (k + 1)) from
    Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦
        ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, Finset.mem_filter.mpr ⟨mem_univ _,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩,
    Finset.card_range]

/-- Cardinality of `SimpleGraph.prefixFinset`: `#(prefixFinset v k) = k.1 + 1`. -/
@[simp, grind =]
theorem card_prefixFinset {V : Type*} [Fintype V] (v : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V - 1)) : #(prefixFinset v k) = k.1 + 1 := by
  rw [prefixFinset_def, Finset.card_map]; exact card_fin_filter_le (by omega)

private lemma sum_fin_interval_sub {n : ℕ} (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (∑ k : Fin (n - 1),
      if a ≤ k.1 ∧ k.1 < b then f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩ else 0) =
      f ⟨b, hb⟩ - f ⟨a, lt_of_le_of_lt hab hb⟩ := by
  let g : ℕ → ℝ := fun m ↦ if hm : m < n then f ⟨m, hm⟩ else 0
  have hterm : (∑ k : Fin (n - 1),
        if a ≤ k.1 ∧ k.1 < b then f ⟨k.1 + 1, by omega⟩ - f ⟨k.1, by omega⟩ else 0) =
      ∑ m ∈ Finset.Ico a b, (g (m + 1) - g m) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := (Finset.mem_Ico.mp hm).2; omega⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩) fun k _ ↦ ?_
    have hk_lt1 : k.1 + 1 < n := by omega
    have hk_lt0 : k.1 < n := by omega
    simp only [g, hk_lt1, hk_lt0, ↓reduceDIte]
  have hsplit := Finset.sum_range_add_sum_Ico (fun m ↦ g (m + 1) - g m) hab
  rw [Finset.sum_range_sub, Finset.sum_range_sub] at hsplit
  have ha_lt : a < n := lt_of_le_of_lt hab hb
  rw [hterm, show ∑ m ∈ Finset.Ico a b, (g (m + 1) - g m) = g b - g a by linarith]
  simp only [g, hb, ha_lt, ↓reduceDIte]

/-- **Discrete Coarea Identity**: for any finite simple graph `G`, function `g : V → ℝ`, and
monotone vertex enumeration `v : Fin (Fintype.card V) ≃ V`, `∑ e ∈ G.edgeFinset, edgeAbsDiff g e`
equals `∑ k, (g (v_{k+1}) - g (v_k)) * #(G.edgeBoundaryFinset (prefixFinset v k))`. -/
theorem sum_edgeAbsDiff_eq_sum_edgeBoundaryFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℝ) (v : Fin (Fintype.card V) ≃ V)
    (hv : ∀ i j : Fin (Fintype.card V), i ≤ j → g (v i) ≤ g (v j)) :
    ∑ e ∈ G.edgeFinset, edgeAbsDiff g e =
      ∑ k : Fin (Fintype.card V - 1),
        (g (v ⟨k.1 + 1, by omega⟩) - g (v ⟨k.1, by omega⟩)) *
          (#(G.edgeBoundaryFinset (prefixFinset v k)) : ℝ) := by
  have hedge : ∀ e ∈ G.edgeFinset, edgeAbsDiff g e =
      ∑ k : Fin (Fintype.card V - 1), if e ∈ G.edgeBoundaryFinset (prefixFinset v k) then
        g (v ⟨k.1 + 1, by omega⟩) - g (v ⟨k.1, by omega⟩) else 0 := fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeFinset.mp he
      have hne : v.symm x ≠ v.symm y := fun h ↦ hadj.ne (v.symm.injective h)
      have hordered : ∀ {a b : Fin (Fintype.card V)}, G.Adj (v a) (v b) → a < b →
          edgeAbsDiff g s(v a, v b) = ∑ k : Fin (Fintype.card V - 1),
            if s(v a, v b) ∈ G.edgeBoundaryFinset (prefixFinset v k) then
              g (v ⟨k.1 + 1, by omega⟩) - g (v ⟨k.1, by omega⟩) else 0 := fun {a b} hab hlt ↦ by
        have hmem_iff : ∀ k : Fin (Fintype.card V - 1),
            s(v a, v b) ∈ G.edgeBoundaryFinset (prefixFinset v k) ↔ a.1 ≤ k.1 ∧ k.1 < b.1 :=
          fun k ↦ by
            rw [sym2_mem_edgeBoundaryFinset_iff, mem_prefixFinset, mem_prefixFinset,
              v.symm_apply_apply, v.symm_apply_apply]
            have hab_val : a.1 < b.1 := hlt
            exact ⟨fun ⟨_, hcross⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨hab, Or.inl ⟨h1, by omega⟩⟩⟩
        rw [edgeAbsDiff_mk, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hv a b hlt.le))]
        simp_rw [hmem_iff]
        exact (sum_fin_interval_sub (fun i ↦ g (v i)) hlt.le b.2).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa only [v.apply_symm_apply] using
          hordered (by simpa only [v.apply_symm_apply] using hadj) hlt
      · rw [show s(x, y) = s(v (v.symm y), v (v.symm x)) by simp [Sym2.eq_swap]]
        exact hordered (by simpa only [v.apply_symm_apply] using hadj.symm) hgt
  rw [Finset.sum_congr rfl hedge, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfilt : (G.edgeFinset.filter fun e ↦ e ∈ G.edgeBoundaryFinset (prefixFinset v k)) =
      G.edgeBoundaryFinset (prefixFinset v k) := by
    ext e; simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeBoundaryFinset_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  rw [hfilt]

/-- **Matoušek's Median $\ell_1$ Poincaré Inequality (explicit monotone enumeration)**: on a finite
nonempty `β`-edge-expander `G`, evaluating at the median `g (v ⟨Fintype.card V / 2, _⟩)` of any
monotone enumeration `v` of `g` satisfies
`β * ∑ x : V, |g x - μ| ≤ ∑ e ∈ G.edgeFinset, edgeAbsDiff g e`. -/
theorem IsEdgeExpander.median_l1_poincare {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β) (g : V → ℝ)
    (v : Fin (Fintype.card V) ≃ V)
    (hv : ∀ i j : Fin (Fintype.card V), i ≤ j → g (v i) ≤ g (v j)) :
    β * ∑ x : V, |g x - g (v ⟨Fintype.card V / 2,
        Nat.div_lt_self Fintype.card_pos (by decide)⟩)| ≤
      ∑ e ∈ G.edgeFinset, edgeAbsDiff g e := by
  let n : ℕ := Fintype.card V
  let m : Fin n := ⟨n / 2, Nat.div_lt_self Fintype.card_pos (by decide)⟩
  let d : Fin (n - 1) → ℝ := fun k ↦ g (v ⟨k.1 + 1, by omega⟩) - g (v ⟨k.1, by omega⟩)
  have hd_nn : ∀ k : Fin (n - 1), 0 ≤ d k := fun k ↦
    sub_nonneg.mpr (hv ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_succ _)))
  have hcut : ∀ k : Fin (n - 1),
      β * (if k.1 < m.1 then ((k.1 + 1 : ℕ) : ℝ) else ((n - 1 - k.1 : ℕ) : ℝ)) ≤
        (#(G.edgeBoundaryFinset (prefixFinset v k)) : ℝ) := fun k ↦ by
    split_ifs with hkm
    · have hcard : #(prefixFinset v k) = k.1 + 1 := card_prefixFinset v k
      have hkm' : k.1 + 1 ≤ n / 2 := hkm
      simpa only [hcard] using (isEdgeExpander_iff.mp hexp) (prefixFinset v k)
        (by omega) (by omega)
    · have hcard_compl : #((prefixFinset v k)ᶜ) = n - 1 - k.1 := by
        rw [Finset.card_compl, card_prefixFinset]; dsimp only [n]; omega
      have hkm' : n / 2 ≤ k.1 := not_lt.mp hkm
      simpa only [hcard_compl, edgeBoundaryFinset_compl] using
        (isEdgeExpander_iff.mp hexp) (prefixFinset v k)ᶜ (by omega) (by omega)
  have hsum_x : ∑ x : V, |g x - g (v m)| = ∑ k : Fin (n - 1),
      d k * (if k.1 < m.1 then ((k.1 + 1 : ℕ) : ℝ) else ((n - 1 - k.1 : ℕ) : ℝ)) := by
    rw [← Equiv.sum_comp v (fun x ↦ |g x - g (v m)|)]
    have hpt : ∀ i : Fin n, |g (v i) - g (v m)| = ∑ k : Fin (n - 1),
        if (i.1 ≤ k.1 ∧ k.1 < m.1) ∨ (m.1 ≤ k.1 ∧ k.1 < i.1) then d k else 0 := fun i ↦ by
      rcases le_or_gt i m with him | hmi
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hv i m him))]
        have hcond : ∀ k : Fin (n - 1),
            ((i.1 ≤ k.1 ∧ k.1 < m.1) ∨ (m.1 ≤ k.1 ∧ k.1 < i.1)) ↔ i.1 ≤ k.1 ∧ k.1 < m.1 :=
          fun k ↦ by have : i.1 ≤ m.1 := him; omega
        simp_rw [hcond]; exact (sum_fin_interval_sub (fun j ↦ g (v j)) him m.2).symm
      · rw [abs_of_nonneg (sub_nonneg.mpr (hv m i hmi.le))]
        have hcond : ∀ k : Fin (n - 1),
            ((i.1 ≤ k.1 ∧ k.1 < m.1) ∨ (m.1 ≤ k.1 ∧ k.1 < i.1)) ↔ m.1 ≤ k.1 ∧ k.1 < i.1 :=
          fun k ↦ by have : m.1 < i.1 := hmi; omega
        simp_rw [hcond]; exact (sum_fin_interval_sub (fun j ↦ g (v j)) hmi.le i.2).symm
    simp_rw [hpt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
    split_ifs with hkm
    · have hfilt : (univ.filter fun i : Fin n ↦
          (i.1 ≤ k.1 ∧ k.1 < m.1) ∨ (m.1 ≤ k.1 ∧ k.1 < i.1)) =
          univ.filter fun i : Fin n ↦ i.1 ≤ k.1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, card_fin_filter_le (by omega)]
    · have hfilt : (univ.filter fun i : Fin n ↦
          (i.1 ≤ k.1 ∧ k.1 < m.1) ∨ (m.1 ≤ k.1 ∧ k.1 < i.1)) =
          (univ.filter fun i : Fin n ↦ i.1 ≤ k.1)ᶜ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]; omega
      rw [hfilt, Finset.card_compl, Fintype.card_fin, card_fin_filter_le (by omega)]
      exact_mod_cast (by omega : n - (k.1 + 1) = n - 1 - k.1)
  rw [hsum_x, Finset.mul_sum, sum_edgeAbsDiff_eq_sum_edgeBoundaryFinset G g v hv]
  exact Finset.sum_le_sum fun k _ ↦ by linarith [mul_le_mul_of_nonneg_left (hcut k) (hd_nn k)]

/-- **Matoušek's Median $\ell_1$ Poincaré Inequality**: on any finite nonempty `β`-edge-expander
`G`, every `g : V → ℝ` admits `μ : ℝ` with
`β * ∑ x : V, |g x - μ| ≤ ∑ e ∈ G.edgeFinset, edgeAbsDiff g e`. -/
theorem IsEdgeExpander.exists_median_l1_poincare {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (g : V → ℝ) :
    ∃ μ : ℝ, β * ∑ x : V, |g x - μ| ≤ ∑ e ∈ G.edgeFinset, edgeAbsDiff g e := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  exact ⟨_, hexp.median_l1_poincare g ((Tuple.sort (g ∘ e₀)).trans e₀)
    fun _ _ hij ↦ Tuple.monotone_sort (g ∘ e₀) hij⟩

/-- **Partial-Matching $\ell_1$ Inequality**: on a finite nonempty `β`-edge-expander `G` with
`0 < β`, for every partial matching `M` on `V` and every `g : V → ℝ`,
`∑ p ∈ M, |g p.1 - g p.2| ≤ (1 / β) * ∑ e ∈ G.edgeFinset, edgeAbsDiff g e`. -/
theorem IsEdgeExpander.sum_partialMatching_abs_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) {M : Finset (V × V)} (hM : IsPartialMatching M) (g : V → ℝ) :
    ∑ p ∈ M, |g p.1 - g p.2| ≤ (1 / β) * ∑ e ∈ G.edgeFinset, edgeAbsDiff g e := by
  obtain ⟨μ, hμ⟩ := hexp.exists_median_l1_poincare g
  have hfiber : ∀ π : V × V → V,
      ∑ p ∈ M, |g (π p) - μ| = ∑ x : V, (#(M.filter fun p ↦ π p = x) : ℝ) * |g x - μ| := fun π ↦ by
    rw [show (∑ p ∈ M, |g (π p) - μ|) = ∑ p ∈ M, ∑ x : V, if π p = x then |g x - μ| else 0 from
      Finset.sum_congr rfl fun p _ ↦ by simp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hmatch_le : ∑ p ∈ M, |g p.1 - g p.2| ≤ ∑ x : V, |g x - μ| := by
    calc
      ∑ p ∈ M, |g p.1 - g p.2| ≤ (∑ p ∈ M, |g p.1 - μ|) + ∑ p ∈ M, |g p.2 - μ| := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p _ ↦ ?_
        have htri := abs_add_le (g p.1 - μ) (μ - g p.2)
        rwa [sub_add_sub_cancel, abs_sub_comm μ (g p.2)] at htri
      _ = ∑ x : V, ((#(M.filter fun p ↦ p.1 = x) : ℝ) + (#(M.filter fun p ↦ p.2 = x) : ℝ)) *
            |g x - μ| := by
        rw [hfiber Prod.fst, hfiber Prod.snd, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ (add_mul _ _ _).symm
      _ ≤ ∑ x : V, |g x - μ| := Finset.sum_le_sum fun x _ ↦ by
        have hx : (#(M.filter fun p ↦ p.1 = x) : ℝ) + (#(M.filter fun p ↦ p.2 = x) : ℝ) ≤ 1 := by
          exact_mod_cast (isPartialMatching_iff M).mp hM x
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  exact hmatch_le.trans (((le_div_iff₀' hβ).mpr hμ).trans_eq (by ring))

end MatousekPoincare

/-! ### 3. Weighted Shortest Simple-Path Pseudometric and Subset Distances -/

section WeightedPathDist

/-- The *weighted shortest simple-path distance* `G.weightedPathDist w u v` between vertices
`u, v : V` in `G`, defined as `⨅ P : G.Path u v, (P.1.edges.map w).sum`. -/
noncomputable def weightedPathDist {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    ℝ :=
  ⨅ P : G.Path u v, (P.1.edges.map w).sum

/-- Definitional expansion of `SimpleGraph.weightedPathDist`. -/
theorem weightedPathDist_def {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    G.weightedPathDist w u v = ⨅ P : G.Path u v, (P.1.edges.map w).sum := rfl

/-- Because the edges of any simple path `P : G.Path u v` are duplicate-free,
`(P.1.edges.map w).sum` equals `∑ e ∈ P.1.edges.toFinset, w e`. -/
theorem Path.sum_map_edges_eq_sum_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Path u v) (w : Sym2 V → ℝ) :
    (P.1.edges.map w).sum = ∑ e ∈ P.1.edges.toFinset, w e :=
  (List.sum_toFinset w P.2.isTrail.edges_nodup).symm

private lemma finite_path {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  classical cases nonempty_fintype V; infer_instance

/-- On a finite vertex set, `G.weightedPathDist w u v` bounds the `w`-weight of every `P` below. -/
theorem weightedPathDist_le_sum_map_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {u v : V} (P : G.Path u v) :
    G.weightedPathDist w u v ≤ (P.1.edges.map w).sum := by
  have : Finite (G.Path u v) := finite_path G u v
  exact ciInf_le (Set.finite_range _).bddBelow P

/-- Whenever `v` is reachable from `u` in a finite graph `G`, `G.weightedPathDist w u v` is
attained by a simple path `P : G.Path u v`. -/
theorem Reachable.exists_path_weightedPathDist_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hreach : G.Reachable u v) (w : Sym2 V → ℝ) :
    ∃ P : G.Path u v, (P.1.edges.map w).sum = G.weightedPathDist w u v := by
  classical
  cases nonempty_fintype V
  obtain ⟨W⟩ := hreach
  let P₀ : G.Path u v := ⟨W.bypass, W.bypass_isPath⟩
  have : Nonempty (G.Path u v) := ⟨P₀⟩
  obtain ⟨P, -, hP⟩ := Finset.exists_min_image Finset.univ
    (fun Q : G.Path u v ↦ (Q.1.edges.map w).sum) ⟨P₀, Finset.mem_univ P₀⟩
  refine ⟨P, le_antisymm ?_ (weightedPathDist_le_sum_map_edges w P)⟩
  rw [weightedPathDist_def]; exact le_ciInf fun Q ↦ hP Q (Finset.mem_univ Q)

/-- On any finite connected simple graph `G`, `G.weightedPathDist w u v` is attained by a simple
path `P : G.Path u v` for all `u, v : V`. -/
theorem Connected.exists_path_weightedPathDist_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (w : Sym2 V → ℝ) (u v : V) :
    ∃ P : G.Path u v, (P.1.edges.map w).sum = G.weightedPathDist w u v :=
  (hconn u v).exists_path_weightedPathDist_eq w

/-- Nonnegative edge weights induce nonnegative `weightedPathDist`. -/
theorem weightedPathDist_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (u v : V) :
    0 ≤ G.weightedPathDist w u v := by
  rw [weightedPathDist_def]
  refine Real.iInf_nonneg fun P ↦ List.sum_nonneg fun r hr ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact hw e (G.mem_edgeFinset.mpr (P.1.edges_subset_edgeSet he))

/-- The weighted shortest simple-path distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem weightedPathDist_self {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) :
    G.weightedPathDist w u u = 0 := by
  let _ : Unique (G.Path u u) := ⟨⟨Path.nil⟩, fun P ↦ P.loop_eq⟩
  rw [weightedPathDist_def, ciInf_unique, (default : G.Path u u).loop_eq]; simp

/-- Symmetry of `SimpleGraph.weightedPathDist`. -/
theorem weightedPathDist_comm {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    G.weightedPathDist w u v = G.weightedPathDist w v u := by
  let revEquiv : G.Path u v ≃ G.Path v u :=
    ⟨Path.reverse, Path.reverse, fun P ↦ Subtype.ext P.1.reverse_reverse,
      fun P ↦ Subtype.ext P.1.reverse_reverse⟩
  rw [weightedPathDist_def, weightedPathDist_def]
  refine revEquiv.iInf_congr fun P ↦ ?_
  change (P.1.reverse.edges.map w).sum = (P.1.edges.map w).sum
  rw [Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- Triangle inequality for `SimpleGraph.weightedPathDist` on a finite connected simple graph with
nonnegative edge weights, proved via walk concatenation and loop erasure (`Walk.bypass`). -/
theorem Connected.weightedPathDist_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (u v z : V) :
    G.weightedPathDist w u z ≤ G.weightedPathDist w u v + G.weightedPathDist w v z := by
  classical
  obtain ⟨P₁, hP₁⟩ := hconn.exists_path_weightedPathDist_eq w u v
  obtain ⟨P₂, hP₂⟩ := hconn.exists_path_weightedPathDist_eq w v z
  let W : G.Walk u z := P₁.1.append P₂.1
  have hsub_sum : (W.bypass.edges.map w).sum ≤ (W.edges.map w).sum := by
    refine (W.edges_bypass_sublist_edges.map w).sum_le_sum fun r hr ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact hw e (G.mem_edgeFinset.mpr (W.edges_subset_edgeSet he))
  calc
    G.weightedPathDist w u z ≤ (W.bypass.edges.map w).sum :=
      weightedPathDist_le_sum_map_edges w ⟨W.bypass, W.bypass_isPath⟩
    _ ≤ (W.edges.map w).sum := hsub_sum
    _ = G.weightedPathDist w u v + G.weightedPathDist w v z := by
        dsimp only [W]; rw [Walk.edges_append, List.map_append, List.sum_append, hP₁, hP₂]

/-- Every edge `{x, y}` of a finite simple graph `G` has `G.weightedPathDist w x y ≤ w s(x, y)`. -/
theorem weightedPathDist_le_of_adj {V : Type*} [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {x y : V} (hadj : G.Adj x y) : G.weightedPathDist w x y ≤ w s(x, y) := by
  simpa [Path.singleton] using weightedPathDist_le_sum_map_edges w (Path.singleton hadj)

/-- Canonical `PseudoMetricSpace` on `V` induced by a connected graph `G` and weights `w ≥ 0`. -/
@[instance_reducible]
noncomputable def Connected.weightedPseudoMetricSpace {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) : PseudoMetricSpace V where
  dist := G.weightedPathDist w
  dist_self := G.weightedPathDist_self w
  dist_comm := G.weightedPathDist_comm w
  dist_triangle := hconn.weightedPathDist_triangle hw

/-- The distance function of `Connected.weightedPseudoMetricSpace` equals `G.weightedPathDist w`. -/
theorem Connected.weightedPseudoMetricSpace_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (u v : V) :
    @Dist.dist V (hconn.weightedPseudoMetricSpace hw).toDist u v = G.weightedPathDist w u v := rfl

/-- Subset-distance `d_w(x, S)` associated to `SimpleGraph.weightedPathDist` (`0` when `S = ∅`). -/
noncomputable def weightedSubsetDist {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) (x : V) : ℝ :=
  ⨅ s : S, G.weightedPathDist w x s

/-- Definitional expansion of `SimpleGraph.weightedSubsetDist`. -/
theorem weightedSubsetDist_def {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) (x : V) :
    G.weightedSubsetDist w S x = ⨅ s : S, G.weightedPathDist w x s := rfl

/-- Subset distance to the empty vertex subset `∅` vanishes identically. -/
@[simp, grind =]
theorem weightedSubsetDist_empty {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (x : V) :
    G.weightedSubsetDist w ∅ x = 0 := by simp [weightedSubsetDist_def]

/-- For nonempty `S : Finset V`, `G.weightedSubsetDist w S x` equals `S.inf' hS _`. -/
theorem weightedSubsetDist_eq_inf' {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {S : Finset V} (hS : S.Nonempty) (x : V) :
    G.weightedSubsetDist w S x = S.inf' hS (G.weightedPathDist w x) := by
  obtain ⟨s₀, hs₀⟩ := hS
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have hBdd : BddBelow (Set.range fun s : S ↦ G.weightedPathDist w x s) :=
    (Set.finite_range _).bddBelow
  exact le_antisymm (Finset.le_inf' ⟨s₀, hs₀⟩ _ fun s hs ↦ ciInf_le hBdd (⟨s, hs⟩ : S))
    (le_ciInf fun s ↦ Finset.inf'_le _ s.2)

/-- Nonnegative edge weights induce nonnegative `weightedSubsetDist`. -/
theorem weightedSubsetDist_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (S : Finset V) (x : V) : 0 ≤ G.weightedSubsetDist w S x := by
  rw [weightedSubsetDist_def]; exact Real.iInf_nonneg fun s ↦ weightedPathDist_nonneg hw x s

/-- Pointwise upper bound `G.weightedSubsetDist w S x ≤ G.weightedPathDist w x s` for `s ∈ S`. -/
theorem weightedSubsetDist_le_of_mem {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {S : Finset V} {s : V} (hs : s ∈ S) (x : V) :
    G.weightedSubsetDist w S x ≤ G.weightedPathDist w x s :=
  ciInf_le (Set.finite_range (fun y : S ↦ G.weightedPathDist w x y)).bddBelow (⟨s, hs⟩ : S)

/-- Bridge identifying `G.weightedSubsetDist w S x` with `Metric.infDist x (S : Set V)` in
`hconn.weightedPseudoMetricSpace hw`. -/
theorem Connected.weightedSubsetDist_eq_infDist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (S : Finset V) (x : V) :
    G.weightedSubsetDist w S x =
      @Metric.infDist V (hconn.weightedPseudoMetricSpace hw) x (S : Set V) := by
  let _ : PseudoMetricSpace V := hconn.weightedPseudoMetricSpace hw
  rw [Metric.infDist_eq_iInf, weightedSubsetDist_def]; rfl

/-- Subset distances `G.weightedSubsetDist w S` are `1`-Lipschitz with respect to
`G.weightedPathDist w` on any finite connected simple graph with nonnegative edge weights. -/
theorem abs_weightedSubsetDist_sub_le_weightedPathDist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (S : Finset V) (x y : V) :
    |G.weightedSubsetDist w S x - G.weightedSubsetDist w S y| ≤ G.weightedPathDist w x y := by
  let _ : PseudoMetricSpace V := hconn.weightedPseudoMetricSpace hw
  rw [hconn.weightedSubsetDist_eq_infDist hw S x, hconn.weightedSubsetDist_eq_infDist hw S y,
    abs_sub_le_iff]
  have hxy := @Metric.infDist_le_infDist_add_dist V _ (S : Set V) x y
  have hyx := @Metric.infDist_le_infDist_add_dist V _ (S : Set V) y x
  change Metric.infDist x (S : Set V) ≤ Metric.infDist y (S : Set V) + G.weightedPathDist w x y
    at hxy
  change Metric.infDist y (S : Set V) ≤ Metric.infDist x (S : Set V) + G.weightedPathDist w y x
    at hyx
  rw [G.weightedPathDist_comm w y x] at hyx
  exact ⟨by linarith, by linarith⟩

/-- Edge `1`-Lipschitzness of `G.weightedSubsetDist w S`: for every edge `{x, y}` of `G`,
`|G.weightedSubsetDist w S x - G.weightedSubsetDist w S y| ≤ w s(x, y)`. -/
theorem abs_weightedSubsetDist_sub_le_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) (S : Finset V) {x y : V} (hadj : G.Adj x y) :
    |G.weightedSubsetDist w S x - G.weightedSubsetDist w S y| ≤ w s(x, y) :=
  (abs_weightedSubsetDist_sub_le_weightedPathDist hconn hw S x y).trans
    (weightedPathDist_le_of_adj w hadj)

end WeightedPathDist

/-! ### 4. Expander Cut-Metric Inequalities -/

section ExpanderCutMetric

/-- **Expander Partial-Matching Cut-Metric Inequality**: on any finite `β`-edge-expander `G` with
`0 < β` and `2 ≤ Fintype.card V`, for every nonnegative edge-weight function `w` and every partial
matching `M` on `V`,
`∑ p ∈ M, G.weightedPathDist w p.1 p.2 ≤ (96 * Real.log |V| / β) * ∑ e ∈ G.edgeFinset, w e`. -/
theorem IsEdgeExpander.sum_partialMatching_weightedPathDist_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {M : Finset (V × V)} (hM : IsPartialMatching M) :
    ∑ p ∈ M, G.weightedPathDist w p.1 p.2 ≤
      (96 * Real.log (Fintype.card V : ℝ) / β) * ∑ e ∈ G.edgeFinset, w e := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := hexp.connected hβ
  let T : ℕ := Nat.log 2 (Fintype.card V)
  have hbourgain_M : (1 / 24 : ℝ) * ∑ p ∈ M, G.weightedPathDist w p.1 p.2 ≤
      ∑ t ∈ Finset.Iic T, bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
        (fun S ↦ ∑ p ∈ M, |G.weightedSubsetDist w S p.1 - G.weightedSubsetDist w S p.2|) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p _ ↦
      @Metric.one_div_twentyFour_mul_dist_le_sum_bernSubsetExpect V
        (hconn.weightedPseudoMetricSpace hw) _ p.1 p.2).trans_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← bernSubsetExpect_sum]
    refine congrArg (bernSubsetExpect _) (funext fun S ↦ Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [← hconn.weightedSubsetDist_eq_infDist hw S p.1,
      ← hconn.weightedSubsetDist_eq_infDist hw S p.2]
  have hdet_S : ∀ S : Finset V,
      ∑ p ∈ M, |G.weightedSubsetDist w S p.1 - G.weightedSubsetDist w S p.2| ≤
        (1 / β) * ∑ e ∈ G.edgeFinset, w e := fun S ↦ by
    refine (hexp.sum_partialMatching_abs_sub_le hβ hM (G.weightedSubsetDist w S)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (Sym2.ind fun x y he ↦
        abs_weightedSubsetDist_sub_le_of_adj hconn hw S (G.mem_edgeFinset.mp he)))
        (one_div_nonneg.mpr hβ.le))
  have hscales : ((T + 1 : ℕ) : ℝ) ≤ 4 * Real.log (Fintype.card V : ℝ) := by
    have hpow_le : (2 : ℝ) ^ T ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : Fintype.card V ≠ 0)
    have hlog_pow : (T : ℝ) * Real.log 2 ≤ Real.log (Fintype.card V : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le
    have hlog2_le := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hn : (2 : ℝ) ≤ (Fintype.card V : ℝ))
    have hT_le : (T : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) := by nlinarith [half_le_log_two]
    push_cast; linarith [half_le_log_two]
  have hsum_scales : ∑ t ∈ Finset.Iic T, bernSubsetExpect (((1 : ℝ) / 2) ^ (t + 1))
        (fun S ↦ ∑ p ∈ M, |G.weightedSubsetDist w S p.1 - G.weightedSubsetDist w S p.2|) ≤
      (4 * Real.log (Fintype.card V : ℝ)) * ((1 / β) * ∑ e ∈ G.edgeFinset, w e) := by
    refine (Finset.sum_le_sum fun t _ ↦
      (bernSubsetExpect_mono (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        hdet_S).trans_eq (bernSubsetExpect_const _ _)).trans ?_
    rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hscales
      (mul_nonneg (one_div_nonneg.mpr hβ.le) (Finset.sum_nonneg hw))
  have hcomb := hbourgain_M.trans hsum_scales
  exact (by linarith : ∑ p ∈ M, G.weightedPathDist w p.1 p.2 ≤
    24 * ((4 * Real.log (Fintype.card V : ℝ)) * ((1 / β) * ∑ e ∈ G.edgeFinset, w e))).trans_eq
    (by ring)

/-- **Expander All-Pairs Cut-Metric Inequality**: on any finite `β`-edge-expander `G` with `0 < β`
and `2 ≤ Fintype.card V`, for every nonnegative edge-weight function `w`,
`∑ u : V, ∑ v : V, G.weightedPathDist w u v ≤ (192 * |V| * Real.log |V| / β) * ∑ e ∈ E, w e`. -/
theorem IsEdgeExpander.sum_allPairs_weightedPathDist_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∑ u : V, ∑ v : V, G.weightedPathDist w u v ≤
      (192 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / β) *
        ∑ e ∈ G.edgeFinset, w e := by
  let n : ℕ := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let W : (b : Bool) → (c : Fin n) → finAntiDiagMatching eV b c → ℝ :=
    fun _ _ p ↦ G.weightedPathDist w p.1.1 p.1.2
  have hcover := sum_offDiag_finAntiDiagMatching_real_le eV W
    fun _ _ p ↦ weightedPathDist_nonneg hw p.1.1 p.1.2
  have hlhs : ∑ u : V, ∑ v : V, G.weightedPathDist w u v =
      ∑ x : V × V, if h : x.1 = x.2 then (0 : ℝ)
        else W (decide (eV x.1 < eV x.2)) (eV x.1 + eV x.2)
          ⟨x, mem_finAntiDiagMatching_of_ne eV h⟩ := by
    rw [← Fintype.sum_prod_type (fun x : V × V ↦ G.weightedPathDist w x.1 x.2)]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    dsimp only; split_ifs with h
    · subst h; exact G.weightedPathDist_self w u
    · rfl
  rw [hlhs]; refine hcover.trans ?_
  let B : ℝ := (96 * Real.log (n : ℝ) / β) * ∑ e ∈ G.edgeFinset, w e
  have hslice : ∀ (b : Bool) (c : Fin n),
      (∑ p : finAntiDiagMatching eV b c, W b c p) ≤ B := fun b c ↦ by
    rw [Finset.sum_coe_sort (finAntiDiagMatching eV b c) (fun p ↦ G.weightedPathDist w p.1 p.2)]
    exact hexp.sum_partialMatching_weightedPathDist_le hβ hn w hw
      (isPartialMatching_finAntiDiagMatching eV b c)
  refine (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦ hslice b c).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, B, n]
  ring

end ExpanderCutMetric

end SimpleGraph
