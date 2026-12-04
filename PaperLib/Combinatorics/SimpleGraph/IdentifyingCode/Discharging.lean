module

public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Bounded-Transfer Discharging, Tile Partitions, and the Share Lower Bound

This module develops the bounded-transfer discharging method, exact density formulas for
bounded-diameter uniform tile partitions, and the Karpovsky–Chakrabarty–Levitin share lower bound
for identifying codes on slow-growth simple graphs (both finite and infinite):

1. **Discharging final charge and finite-ball cancellation**: `SimpleGraph.dischargingFinalCharge`,
   its reduction to a finite metric-ball sum under bounded transfer range, and the deterministic
   annular boundary estimate bounding the discrepancy between summed final charges on $N_r[w]$ and
   $|C \cap N_r[w]|$ by $2 M (\Delta + 1)^d (|N_r[w]| - |N_{r - d}[w]|)$.
2. **Bounded-transfer discharging theorem**: asymptotic vanishing of average charge transfer across
   metric-ball boundaries under `SimpleGraph.HasSlowGrowth` and bounded maximum degree, yielding
   one-sided (`SimpleGraph.HasSlowGrowth.le_codeDensity_of_discharging`,
   `SimpleGraph.HasSlowGrowth.codeDensity_le_of_discharging`), two-sided
   (`SimpleGraph.HasSlowGrowth.codeDensity_mem_Icc_of_discharging`), scaled initial-charge
   (`SimpleGraph.HasSlowGrowth.div_le_codeDensity_of_scaled_discharging`), and rational-weight
   (`SimpleGraph.HasSlowGrowth.rat_codeDensity_mem_Icc_of_discharging`) global bounds on
   `SimpleGraph.codeDensity`.
3. **Bounded-diameter tile partitions**:
   `SimpleGraph.HasSlowGrowth.codeDensity_eq_of_tile_partition` and
   `SimpleGraph.HasSlowGrowth.tendsto_ballDensityRatio_of_tile_partition`, proving that if a
   bounded-degree slow-growth graph admits a partition into pairwise disjoint tiles of diameter at
   most `d`, uniform finite size `m ≥ 1`, and uniform code intersection `a`, then all metric-ball
   density ratios converge to `a / m` and `G.codeDensity C = a / m`.
4. **Universal share lower bound**:
   `SimpleGraph.HasSlowGrowth.two_div_add_two_le_codeDensity_of_isIdentifyingCode` and its
   `minIdCodeDensity` and `IsRegularOfDegree` corollaries, proving `2 / (Δ + 2) ≤ G.codeDensity C`
   for every identifying code `C` on a slow-growth graph of maximum degree at most `Δ`.
5. **Sharpness witness on the 6-cycle**: `SimpleGraph.isIdentifyingCode_cycleGraph_six_even`,
   `SimpleGraph.codeDensity_cycleGraph_six_even`, and `SimpleGraph.minIdCodeDensity_cycleGraph_six`,
   showing that on `cycleGraph 6` (`Δ = 2`) the universal lower bound `2 / (2 + 2) = 1 / 2` is
   attained by the identifying code `{0, 2, 4}`.

## Main declarations

* `SimpleGraph.dischargingFinalCharge`,
  `SimpleGraph.HasSlowGrowth.dischargingFinalCharge_eq_sum_closedBall`,
  `SimpleGraph.HasSlowGrowth.abs_sum_dischargingFinalCharge_sub_ncard_le`.
* `SimpleGraph.HasSlowGrowth.tendsto_avg_dischargingFinalCharge_sub_ballDensityRatio`,
  `SimpleGraph.HasSlowGrowth.le_codeDensity_of_discharging`,
  `SimpleGraph.HasSlowGrowth.codeDensity_le_of_discharging`,
  `SimpleGraph.HasSlowGrowth.codeDensity_mem_Icc_of_discharging`,
  `SimpleGraph.HasSlowGrowth.div_le_codeDensity_of_scaled_discharging`,
  `SimpleGraph.HasSlowGrowth.rat_codeDensity_mem_Icc_of_discharging`.
* `SimpleGraph.HasSlowGrowth.tendsto_ballDensityRatio_of_tile_partition`,
  `SimpleGraph.HasSlowGrowth.codeDensity_eq_of_tile_partition`.
* `SimpleGraph.HasSlowGrowth.two_div_add_two_le_codeDensity_of_isIdentifyingCode`,
  `SimpleGraph.HasSlowGrowth.two_div_add_two_le_minIdCodeDensity`,
  `SimpleGraph.HasSlowGrowth.two_div_add_two_le_codeDensity_of_isRegularOfDegree`,
  `SimpleGraph.HasSlowGrowth.two_div_add_two_le_minIdCodeDensity_of_isRegularOfDegree`,
  `SimpleGraph.isIdentifyingCode_cycleGraph_six_even`,
  `SimpleGraph.codeDensity_cycleGraph_six_even`,
  `SimpleGraph.minIdCodeDensity_cycleGraph_six`.
-/

open Function

namespace SimpleGraph

/-! ### 1. Discharging Final Charge and Finite-Ball Cancellation -/

section FinalCharge

variable {V : Type*}

/-- The **discharging final charge** at vertex `v : V` produced from an initial charge
`init : V → ℝ` and a pairwise charge-transfer rule `f : V → V → ℝ`:
$\mathrm{chg}(v) = \mathrm{init}(v) + \sum_{u \in V} (f(u, v) - f(v, u))$. -/
@[expose]
public noncomputable def dischargingFinalCharge (init : V → ℝ) (f : V → V → ℝ) (v : V) : ℝ :=
  init v + ∑' u : V, (f u v - f v u)

/-- Definitional expansion of `SimpleGraph.dischargingFinalCharge`. -/
public theorem dischargingFinalCharge_def (init : V → ℝ) (f : V → V → ℝ) (v : V) :
    dischargingFinalCharge init f v = init v + ∑' u : V, (f u v - f v u) := rfl

@[simp, grind =]
public theorem dischargingFinalCharge_zero_right (init : V → ℝ) (v : V) :
    dischargingFinalCharge init 0 v = init v := by simp [dischargingFinalCharge_def]

@[simp, grind =]
public theorem dischargingFinalCharge_zero_left (f : V → V → ℝ) (v : V) :
    dischargingFinalCharge 0 f v = ∑' u : V, (f u v - f v u) := by simp [dischargingFinalCharge_def]

/-- `SimpleGraph.dischargingFinalCharge` commutes with left multiplication by a real scalar. -/
public theorem dischargingFinalCharge_const_mul (c : ℝ) (init : V → ℝ) (f : V → V → ℝ) (v : V) :
    dischargingFinalCharge (fun u ↦ c * init u) (fun u w ↦ c * f u w) v =
      c * dischargingFinalCharge init f v := by
  rw [dischargingFinalCharge_def, dischargingFinalCharge_def, mul_add, ← tsum_mul_left]
  exact congrArg (c * init v + ·) (tsum_congr fun _ ↦ by ring)

/-- `SimpleGraph.dischargingFinalCharge` commutes with division by a real constant. -/
public theorem dischargingFinalCharge_div_const (c : ℝ) (init : V → ℝ) (f : V → V → ℝ) (v : V) :
    dischargingFinalCharge (fun u ↦ init u / c) (fun u w ↦ f u w / c) v =
      dischargingFinalCharge init f v / c := by
  simpa only [div_eq_inv_mul] using dischargingFinalCharge_const_mul c⁻¹ init f v

private lemma mem_closedBallSet_iff_dist_le {G : SimpleGraph V} (hconn : G.Connected)
    (v u : V) (r : ℕ) : u ∈ G.closedBallSet v r ↔ G.dist v u ≤ r := by
  rw [mem_closedBallSet, ← (hconn v u).coe_dist_eq_edist, Nat.cast_le]

private lemma f_sub_eq_zero_of_notMem_closedBall {G : SimpleGraph V} (hsg : G.HasSlowGrowth)
    {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    {v u : V} (hu : u ∉ (hsg.finite_closedBallSet v d).toFinset) : f u v - f v u = 0 := by
  rw [Set.Finite.mem_toFinset, mem_closedBallSet_iff_dist_le hsg.connected, not_le] at hu
  have huv : d < G.dist u v := by rwa [G.dist_comm]
  rw [hf_dist u v huv, hf_dist v u hu, sub_self]

/-- On a slow-growth graph, whenever `f u v = 0` for `G.dist u v > d`, the infinite sum in
`dischargingFinalCharge` reduces to the finite sum over
`(hsg.finite_closedBallSet v d).toFinset`. -/
public theorem HasSlowGrowth.dischargingFinalCharge_eq_sum_closedBall {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) {init : V → ℝ} {f : V → V → ℝ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0) (v : V) :
    dischargingFinalCharge init f v =
      init v + ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u) := by
  rw [dischargingFinalCharge_def,
    tsum_eq_sum fun _ hu ↦ f_sub_eq_zero_of_notMem_closedBall hsg hf_dist hu]

/-- Incoming-minus-outgoing finite-ball decomposition of `dischargingFinalCharge` under bounded
transfer distance `d` on a slow-growth graph. -/
public theorem HasSlowGrowth.dischargingFinalCharge_eq_add_sum_sub_sum {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) {init : V → ℝ} {f : V → V → ℝ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0) (v : V) :
    dischargingFinalCharge init f v =
      init v + ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, f u v -
        ∑ w ∈ (hsg.finite_closedBallSet v d).toFinset, f v w := by
  rw [hsg.dischargingFinalCharge_eq_sum_closedBall hf_dist, Finset.sum_sub_distrib, add_sub_assoc]

private lemma sum_indicator_one_closedBall {G : SimpleGraph V} (hsg : G.HasSlowGrowth)
    (C : Set V) (w : V) (r : ℕ) :
    ∑ v ∈ (hsg.finite_closedBallSet w r).toFinset, Set.indicator C (1 : V → ℝ) v =
      ((C ∩ G.closedBallSet w r).ncard : ℝ) := by
  classical
  let B := (hsg.finite_closedBallSet w r).toFinset
  have hcoe : ((B.filter (· ∈ C) : Finset V) : Set V) = C ∩ G.closedBallSet w r := by
    ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [Set.Finite.mem_toFinset, and_comm]
  rw [← Finset.sum_filter_add_sum_filter_not B (· ∈ C),
    Finset.sum_congr rfl fun v hv ↦
      (Set.indicator_of_mem (Finset.mem_filter.mp hv).2 (1 : V → ℝ)).trans (Pi.one_apply v),
    Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hv).2 (1 : V → ℝ),
    add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, ← hcoe, Set.ncard_coe_finset]

/-- Deterministic finite-ball boundary bound for bounded-range discharging: on any slow-growth
graph of maximum degree at most `Δ`, if `f` vanishes beyond distance `d` and satisfies
`|f u v| ≤ M`, then for every `w : V` and `r ≥ d`, the discrepancy between the sum of final charges
over $N_r[w]$ and $|C \cap N_r[w]|$ is at most
$2 M (\Delta + 1)^d (|N_r[w]| - |N_{r - d}[w]|)$. -/
public theorem HasSlowGrowth.abs_sum_dischargingFinalCharge_sub_ncard_le {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    {M : ℝ} (hf_bdd : ∀ u v : V, |f u v| ≤ M) (w : V) {r : ℕ} (hr : d ≤ r) :
    |(hsg.finite_closedBallSet w r).toFinset.sum
        (dischargingFinalCharge (Set.indicator C 1) f) -
      ((C ∩ G.closedBallSet w r).ncard : ℝ)| ≤
      2 * M * ((Δ + 1) ^ d : ℝ) *
        (((G.closedBallSet w r).ncard : ℝ) - ((G.closedBallSet w (r - d)).ncard : ℝ)) := by
  classical
  have hM : 0 ≤ M := (abs_nonneg (f w w)).trans (hf_bdd w w)
  let Br := (hsg.finite_closedBallSet w r).toFinset
  let Brd := (hsg.finite_closedBallSet w (r - d)).toFinset
  let Nd : V → Finset V := fun v ↦ (hsg.finite_closedBallSet v d).toFinset
  let g : V → V → ℝ := fun u v ↦ f u v - f v u
  have hrewrite : Br.sum (dischargingFinalCharge (Set.indicator C 1) f) -
      ((C ∩ G.closedBallSet w r).ncard : ℝ) = ∑ v ∈ Br \ Brd, ∑ u ∈ Nd v \ Br, g u v := by
    have hexp : Br.sum (dischargingFinalCharge (Set.indicator C 1) f) =
        (∑ v ∈ Br, Set.indicator C (1 : V → ℝ) v) + ∑ v ∈ Br, ∑ u ∈ Nd v, g u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hsg.dischargingFinalCharge_eq_sum_closedBall hf_dist v
    rw [hexp, sum_indicator_one_closedBall hsg, add_sub_cancel_left]
    have hsplit : ∀ v ∈ Br,
        ∑ u ∈ Nd v, g u v = (∑ u ∈ Br, g u v) + ∑ u ∈ Nd v \ Br, g u v := fun v _ ↦ by
      have hunion :=
        Finset.sum_union (f := fun u ↦ g u v) (Finset.disjoint_sdiff_inter (Nd v) Br)
      rw [Finset.sdiff_union_inter] at hunion
      rw [hunion, add_comm]
      congr 1
      refine Finset.sum_subset Finset.inter_subset_right fun u huBr hun ↦ ?_
      exact f_sub_eq_zero_of_notMem_closedBall hsg hf_dist
        fun h ↦ hun (Finset.mem_inter.mpr ⟨h, huBr⟩)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hint_zero : ∑ v ∈ Br, ∑ u ∈ Br, g u v = 0 := by
      simp only [g, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Br) (t := Br) (f := fun v u ↦ f u v), sub_self]
    rw [hint_zero, zero_add]
    refine (Finset.sum_subset Finset.sdiff_subset fun v hvBr hvnot ↦ ?_).symm
    have hvBrd : v ∈ Brd := by by_contra h; exact hvnot (Finset.mem_sdiff.mpr ⟨hvBr, h⟩)
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rcases Finset.mem_sdiff.mp hu with ⟨huNd, huNotBr⟩
    refine absurd ?_ huNotBr
    rw [Set.Finite.mem_toFinset, mem_closedBallSet] at hvBrd huNd ⊢
    calc G.edist w u ≤ G.edist w v + G.edist v u := G.edist_triangle
      _ ≤ (r - d : ℕ) + (d : ℕ) := add_le_add hvBrd huNd
      _ = (r : ℕ) := by exact_mod_cast Nat.sub_add_cancel hr
  rw [hrewrite]
  have hterm : ∀ v ∈ Br \ Brd,
      |∑ u ∈ Nd v \ Br, g u v| ≤ 2 * M * ((Δ + 1) ^ d : ℝ) := fun v _ ↦ by
    have h2 : ∑ u ∈ Nd v \ Br, |g u v| ≤ ∑ _u ∈ Nd v \ Br, (2 * M) :=
      Finset.sum_le_sum fun u _ ↦ (abs_sub _ _).trans
        ((add_le_add (hf_bdd u v) (hf_bdd v u)).trans_eq (two_mul M).symm)
    have hcard_le : ((Nd v \ Br).card : ℝ) ≤ ((Δ + 1) ^ d : ℝ) := by
      have hc1 : (Nd v \ Br).card ≤ (Nd v).card := Finset.card_le_card Finset.sdiff_subset
      have hc2 : (Nd v).card = (G.closedBallSet v d).ncard :=
        (Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet v d)).symm
      exact_mod_cast hc1.trans (hc2.trans_le (ncard_closedBallSet_le_of_degree_le hΔ v d).2)
    calc |∑ u ∈ Nd v \ Br, g u v| ≤ ∑ _u ∈ Nd v \ Br, (2 * M) :=
          (Finset.abs_sum_le_sum_abs _ _).trans h2
      _ = ((Nd v \ Br).card : ℝ) * (2 * M) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Δ + 1) ^ d : ℝ) * (2 * M) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * M * ((Δ + 1) ^ d : ℝ) := mul_comm _ _
  have hsub_Brd : Brd ⊆ Br := fun z hz ↦ by
    rw [Set.Finite.mem_toFinset] at hz ⊢
    exact G.closedBallSet_mono w (Nat.sub_le r d) hz
  have hsdiff_card : ((Br \ Brd).card : ℝ) =
      ((G.closedBallSet w r).ncard : ℝ) - ((G.closedBallSet w (r - d)).ncard : ℝ) := by
    have hadd : (Br \ Brd).card + Brd.card = Br.card := by
      simpa only [Finset.inter_eq_right.mpr hsub_Brd] using Finset.card_sdiff_add_card_inter Br Brd
    have hadd_r : ((Br \ Brd).card : ℝ) + (Brd.card : ℝ) = (Br.card : ℝ) := by exact_mod_cast hadd
    rw [← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w r),
      ← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w (r - d))] at hadd_r
    linarith
  calc |∑ v ∈ Br \ Brd, ∑ u ∈ Nd v \ Br, g u v|
      ≤ ∑ v ∈ Br \ Brd, |∑ u ∈ Nd v \ Br, g u v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Br \ Brd, (2 * M * ((Δ + 1) ^ d : ℝ)) := Finset.sum_le_sum hterm
    _ = ((Br \ Brd).card : ℝ) * (2 * M * ((Δ + 1) ^ d : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * M * ((Δ + 1) ^ d : ℝ) *
        (((G.closedBallSet w r).ncard : ℝ) - ((G.closedBallSet w (r - d)).ncard : ℝ)) := by
        rw [hsdiff_card, mul_comm]

/-- Normalized ball-average discrepancy bound for bounded-range discharging: for every `w : V` and
`r ≥ d`, the difference between the average final charge on $N_r[w]$ and `G.ballDensityRatio C w r`
is bounded in absolute value by $2 M (\Delta + 1)^d (1 - |N_{r - d}[w]| / |N_r[w]|)$. -/
public theorem HasSlowGrowth.abs_avg_dischargingFinalCharge_sub_ballDensityRatio_le
    {G : SimpleGraph V} (hsg : G.HasSlowGrowth) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    {M : ℝ} (hf_bdd : ∀ u v : V, |f u v| ≤ M) (w : V) {r : ℕ} (hr : d ≤ r) :
    |((hsg.finite_closedBallSet w r).toFinset.sum
        (dischargingFinalCharge (Set.indicator C 1) f)) /
        ((G.closedBallSet w r).ncard : ℝ) - G.ballDensityRatio C w r| ≤
      2 * M * ((Δ + 1) ^ d : ℝ) *
        (1 - ((G.closedBallSet w (r - d)).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ)) := by
  have hpos : (0 : ℝ) < ((G.closedBallSet w r).ncard : ℝ) :=
    Nat.cast_pos.mpr (hsg.ncard_closedBallSet_pos w r)
  rw [ballDensityRatio_def, ← sub_div, abs_div, abs_of_pos hpos]
  calc |(hsg.finite_closedBallSet w r).toFinset.sum
          (dischargingFinalCharge (Set.indicator C 1) f) -
        ((C ∩ G.closedBallSet w r).ncard : ℝ)| / ((G.closedBallSet w r).ncard : ℝ)
      ≤ (2 * M * ((Δ + 1) ^ d : ℝ) *
          (((G.closedBallSet w r).ncard : ℝ) - ((G.closedBallSet w (r - d)).ncard : ℝ))) /
          ((G.closedBallSet w r).ncard : ℝ) :=
        div_le_div_of_nonneg_right
          (hsg.abs_sum_dischargingFinalCharge_sub_ncard_le hΔ hf_dist hf_bdd w hr) hpos.le
    _ = 2 * M * ((Δ + 1) ^ d : ℝ) *
          (1 - ((G.closedBallSet w (r - d)).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ)) := by
        rw [mul_div_assoc, sub_div, div_self hpos.ne']

end FinalCharge

/-! ### 2. Bounded-Transfer Discharging Theorem -/

section DischargingTheorem

variable {V : Type*}

private lemma isBoundedUnder_ge_ballDensityRatio (G : SimpleGraph V) (C : Set V) (w : V) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (G.ballDensityRatio C w) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (G.ballDensityRatio_nonneg C w))⟩

private lemma isCoboundedUnder_ge_ballDensityRatio (G : SimpleGraph V) (C : Set V) (w : V) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (G.ballDensityRatio C w) :=
  ⟨1, fun _ ha ↦ let ⟨r, hr⟩ := (Filter.eventually_map.mp ha).exists
    hr.trans (G.ballDensityRatio_le_one C w r)⟩

/-- On a slow-growth graph of bounded maximum degree, the difference between the average
discharging final charge on $N_r[w]$ and `G.ballDensityRatio C w r` tends to `0` as `r → ∞`
whenever the transfer rule `f` is uniformly bounded and vanishes beyond distance `d`. -/
public theorem HasSlowGrowth.tendsto_avg_dischargingFinalCharge_sub_ballDensityRatio
    {G : SimpleGraph V} (hsg : G.HasSlowGrowth)
    (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M) (w : V) :
    Filter.Tendsto
      (fun r : ℕ ↦
        ((hsg.finite_closedBallSet w r).toFinset.sum
            (dischargingFinalCharge (Set.indicator C 1) f)) /
          ((G.closedBallSet w r).ncard : ℝ) - G.ballDensityRatio C w r)
      Filter.atTop (nhds 0) := by
  obtain ⟨Δ, hΔ⟩ := hΔ
  obtain ⟨M, hf_bdd⟩ := hf_bdd
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsub1 : Filter.Tendsto
      (fun r : ℕ ↦ 2 * M * ((Δ + 1) ^ d : ℝ) *
        (1 - ((G.closedBallSet w (r - d)).ncard : ℝ) / ((G.closedBallSet w r).ncard : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsg.tendsto_closedBallSet_sub_nat w d)
    rw [sub_self] at hlim
    simpa only [mul_zero] using hlim.const_mul (2 * M * ((Δ + 1) ^ d : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsub1
  refine Filter.eventually_atTop.mpr ⟨d, fun r hr ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact hsg.abs_avg_dischargingFinalCharge_sub_ballDensityRatio_le hΔ hf_dist hf_bdd w hr

/-- One-sided `liminf` lower bound from bounded-transfer discharging: if `q` bounds every vertex's
final charge from below, then `q ≤ Filter.liminf (G.ballDensityRatio C w) Filter.atTop` at every
vertex `w : V`. -/
public theorem HasSlowGrowth.le_liminf_ballDensityRatio_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M)
    {q : ℝ} (hchg : ∀ v : V, q ≤ dischargingFinalCharge (Set.indicator C 1) f v) (w : V) :
    q ≤ Filter.liminf (G.ballDensityRatio C w) Filter.atTop := by
  let δ : ℕ → ℝ := fun r ↦
    ((hsg.finite_closedBallSet w r).toFinset.sum (dischargingFinalCharge (Set.indicator C 1) f)) /
      ((G.closedBallSet w r).ncard : ℝ) - G.ballDensityRatio C w r
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) :=
    hsg.tendsto_avg_dischargingFinalCharge_sub_ballDensityRatio hΔ (C := C) hf_dist hf_bdd w
  have havg_ge : ∀ r : ℕ, q - δ r ≤ G.ballDensityRatio C w r := fun r ↦ by
    have hpos : (0 : ℝ) < ((G.closedBallSet w r).ncard : ℝ) :=
      Nat.cast_pos.mpr (hsg.ncard_closedBallSet_pos w r)
    have hsum : ((hsg.finite_closedBallSet w r).toFinset.card : ℝ) * q ≤
        (hsg.finite_closedBallSet w r).toFinset.sum
          (dischargingFinalCharge (Set.indicator C 1) f) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun v _ ↦ hchg v
    rw [← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w r)] at hsum
    have hq_le : q ≤ ((hsg.finite_closedBallSet w r).toFinset.sum
        (dischargingFinalCharge (Set.indicator C 1) f)) / ((G.closedBallSet w r).ncard : ℝ) :=
      (le_div_iff₀ hpos).mpr (by linarith)
    dsimp only [δ]; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : q - ε ≤ Filter.liminf (G.ballDensityRatio C w) Filter.atTop := by
    refine Filter.le_liminf_of_le (isCoboundedUnder_ge_ballDensityRatio G C w) ?_
    filter_upwards [hδ.eventually (Iio_mem_nhds hε)] with r hr
    linarith [havg_ge r]
  linarith

/-- One-sided global lower bound from bounded-transfer discharging: on a slow-growth graph of
bounded maximum degree, if `q ≤ dischargingFinalCharge (Set.indicator C 1) f v` at every vertex
`v : V`, then `q ≤ G.codeDensity C`. -/
public theorem HasSlowGrowth.le_codeDensity_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M)
    {q : ℝ} (hchg : ∀ v : V, q ≤ dischargingFinalCharge (Set.indicator C 1) f v) :
    q ≤ G.codeDensity C := by
  obtain ⟨w⟩ := hsg.connected.nonempty
  rw [hsg.codeDensity_eq_vertexDensity C w, vertexDensity_def]
  exact (hsg.le_liminf_ballDensityRatio_of_discharging hΔ hf_dist hf_bdd hchg w).trans
    (Filter.liminf_le_limsup (G.isBoundedUnder_ballDensityRatio C w)
      (isBoundedUnder_ge_ballDensityRatio G C w))

/-- One-sided global upper bound from bounded-transfer discharging: on a slow-growth graph of
bounded maximum degree, if `dischargingFinalCharge (Set.indicator C 1) f v ≤ q'` at every vertex
`v : V`, then `G.codeDensity C ≤ q'`. -/
public theorem HasSlowGrowth.codeDensity_le_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M)
    {q' : ℝ} (hchg : ∀ v : V, dischargingFinalCharge (Set.indicator C 1) f v ≤ q') :
    G.codeDensity C ≤ q' := by
  obtain ⟨w⟩ := hsg.connected.nonempty
  rw [hsg.codeDensity_eq_vertexDensity C w, vertexDensity_def]
  let δ : ℕ → ℝ := fun r ↦
    ((hsg.finite_closedBallSet w r).toFinset.sum (dischargingFinalCharge (Set.indicator C 1) f)) /
      ((G.closedBallSet w r).ncard : ℝ) - G.ballDensityRatio C w r
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) :=
    hsg.tendsto_avg_dischargingFinalCharge_sub_ballDensityRatio hΔ (C := C) hf_dist hf_bdd w
  have havg_le : ∀ r : ℕ, G.ballDensityRatio C w r ≤ q' - δ r := fun r ↦ by
    have hpos : (0 : ℝ) < ((G.closedBallSet w r).ncard : ℝ) :=
      Nat.cast_pos.mpr (hsg.ncard_closedBallSet_pos w r)
    have hsum : (hsg.finite_closedBallSet w r).toFinset.sum
        (dischargingFinalCharge (Set.indicator C 1) f) ≤
        ((hsg.finite_closedBallSet w r).toFinset.card : ℝ) * q' := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun v _ ↦ hchg v
    rw [← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w r)] at hsum
    have hle_q' : ((hsg.finite_closedBallSet w r).toFinset.sum
        (dischargingFinalCharge (Set.indicator C 1) f)) / ((G.closedBallSet w r).ncard : ℝ) ≤ q' :=
      (div_le_iff₀ hpos).mpr (by linarith)
    dsimp only [δ]; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine Filter.limsup_le_of_le (G.isCoboundedUnder_ballDensityRatio C w) ?_
  filter_upwards [hδ.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))] with r hr
  linarith [havg_le r]

/-- **Bounded-transfer discharging theorem** on bounded-degree slow-growth graphs: if a bounded
charge-transfer rule `f` vanishing beyond distance `d` leaves every vertex with final charge in
`[q, q']`, then `q ≤ G.codeDensity C ∧ G.codeDensity C ≤ q'`. -/
public theorem HasSlowGrowth.codeDensity_mem_Icc_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M) {q q' : ℝ}
    (hchg : ∀ v : V, q ≤ dischargingFinalCharge (Set.indicator C 1) f v ∧
      dischargingFinalCharge (Set.indicator C 1) f v ≤ q') :
    q ≤ G.codeDensity C ∧ G.codeDensity C ≤ q' :=
  ⟨hsg.le_codeDensity_of_discharging hΔ hf_dist hf_bdd fun v ↦ (hchg v).1,
    hsg.codeDensity_le_of_discharging hΔ hf_dist hf_bdd fun v ↦ (hchg v).2⟩

/-- When a bounded-range discharging rule leaves every vertex with constant final charge `q`, the
metric-ball density ratios `G.ballDensityRatio C w r` converge to `q` as `r → ∞` at every
`w : V`. -/
public theorem HasSlowGrowth.tendsto_ballDensityRatio_of_discharging_eq {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℝ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M)
    {q : ℝ} (hchg : ∀ v : V, dischargingFinalCharge (Set.indicator C 1) f v = q) (w : V) :
    Filter.Tendsto (G.ballDensityRatio C w) Filter.atTop (nhds q) := by
  have hδ :=
    hsg.tendsto_avg_dischargingFinalCharge_sub_ballDensityRatio hΔ (C := C) hf_dist hf_bdd w
  have havg : ∀ r : ℕ,
      ((hsg.finite_closedBallSet w r).toFinset.sum (dischargingFinalCharge (Set.indicator C 1) f)) /
        ((G.closedBallSet w r).ncard : ℝ) = q := fun r ↦ by
    have hpos : ((G.closedBallSet w r).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hsg.ncard_closedBallSet_pos w r).ne'
    rw [Finset.sum_congr rfl fun v _ ↦ hchg v, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w r), mul_div_cancel_left₀ q hpos]
  have hsub := (tendsto_const_nhds (x := q)).sub hδ
  rw [sub_zero] at hsub
  exact hsub.congr fun r ↦ by rw [havg r, sub_sub_cancel]

private lemma dischargingFinalCharge_scaled_indicator {C : Set V} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (f : V → V → ℝ) (v : V) :
    dischargingFinalCharge (Set.indicator C 1) (fun u w ↦ f u w / c₀) v =
      dischargingFinalCharge (Set.indicator C (fun _ ↦ c₀)) f v / c₀ := by
  have hinit : (Set.indicator C (1 : V → ℝ)) = fun u ↦ Set.indicator C (fun _ ↦ c₀) u / c₀ := by
    ext u; by_cases hu : u ∈ C <;> simp [hu, div_self hc₀]
  rw [hinit, dischargingFinalCharge_div_const]

/-- Scaled initial-charge discharging lower bound: if every codeword in `C` starts with charge
`c₀ > 0` (non-codewords with `0`) and a bounded transfer rule `f` of range `d` leaves every vertex
with final charge at least `q`, then `q / c₀ ≤ G.codeDensity C`. -/
public theorem HasSlowGrowth.div_le_codeDensity_of_scaled_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {c₀ : ℝ} (hc₀ : 0 < c₀) {f : V → V → ℝ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M) {q : ℝ}
    (hchg : ∀ v : V, q ≤ dischargingFinalCharge (Set.indicator C (fun _ ↦ c₀)) f v) :
    q / c₀ ≤ G.codeDensity C := by
  obtain ⟨M, hf_bdd⟩ := hf_bdd
  refine hsg.le_codeDensity_of_discharging hΔ (f := fun u w ↦ f u w / c₀) (d := d)
    (fun u v huv ↦ by simp [hf_dist u v huv]) ⟨M / c₀, fun u v ↦ by
      rw [abs_div, abs_of_pos hc₀]; exact div_le_div_of_nonneg_right (hf_bdd u v) hc₀.le⟩ fun v ↦ ?_
  rw [dischargingFinalCharge_scaled_indicator hc₀.ne' f v]
  exact div_le_div_of_nonneg_right (hchg v) hc₀.le

/-- Scaled initial-charge discharging upper bound: if every codeword in `C` starts with charge
`c₀ > 0` and a bounded transfer rule `f` of range `d` leaves every vertex with final charge at most
`q'`, then `G.codeDensity C ≤ q' / c₀`. -/
public theorem HasSlowGrowth.codeDensity_le_div_of_scaled_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {c₀ : ℝ} (hc₀ : 0 < c₀) {f : V → V → ℝ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M) {q' : ℝ}
    (hchg : ∀ v : V, dischargingFinalCharge (Set.indicator C (fun _ ↦ c₀)) f v ≤ q') :
    G.codeDensity C ≤ q' / c₀ := by
  obtain ⟨M, hf_bdd⟩ := hf_bdd
  refine hsg.codeDensity_le_of_discharging hΔ (f := fun u w ↦ f u w / c₀) (d := d)
    (fun u v huv ↦ by simp [hf_dist u v huv]) ⟨M / c₀, fun u v ↦ by
      rw [abs_div, abs_of_pos hc₀]; exact div_le_div_of_nonneg_right (hf_bdd u v) hc₀.le⟩ fun v ↦ ?_
  rw [dischargingFinalCharge_scaled_indicator hc₀.ne' f v]
  exact div_le_div_of_nonneg_right (hchg v) hc₀.le

/-- Two-sided scaled initial-charge discharging theorem: if `c₀ > 0` and every vertex receives
scaled final charge in `[q, q']`, then `q / c₀ ≤ G.codeDensity C ∧ G.codeDensity C ≤ q' / c₀`. -/
public theorem HasSlowGrowth.codeDensity_mem_Icc_of_scaled_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {c₀ : ℝ} (hc₀ : 0 < c₀) {f : V → V → ℝ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℝ, ∀ u v : V, |f u v| ≤ M) {q q' : ℝ}
    (hchg : ∀ v : V, q ≤ dischargingFinalCharge (Set.indicator C (fun _ ↦ c₀)) f v ∧
      dischargingFinalCharge (Set.indicator C (fun _ ↦ c₀)) f v ≤ q') :
    q / c₀ ≤ G.codeDensity C ∧ G.codeDensity C ≤ q' / c₀ :=
  ⟨hsg.div_le_codeDensity_of_scaled_discharging hΔ hc₀ hf_dist hf_bdd fun v ↦ (hchg v).1,
    hsg.codeDensity_le_div_of_scaled_discharging hΔ hc₀ hf_dist hf_bdd fun v ↦ (hchg v).2⟩

/-- Evaluation of `dischargingFinalCharge` for a rational transfer rule `f : V → V → ℚ` of range `d`
as the real cast of the rational finite-ball charge sum. -/
public theorem HasSlowGrowth.dischargingFinalCharge_ratCast {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) {C : Set V} {f : V → V → ℚ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0) (v : V) :
    dischargingFinalCharge (Set.indicator C 1) (fun u w ↦ (f u w : ℝ)) v =
      ((Set.indicator C (1 : V → ℚ) v +
        ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u) : ℚ) : ℝ) := by
  have hf_r : ∀ u w : V, d < G.dist u w → (f u w : ℝ) = 0 := fun u w h ↦ by simp [hf_dist u w h]
  rw [hsg.dischargingFinalCharge_eq_sum_closedBall hf_r v]
  have hind : Set.indicator C (1 : V → ℝ) v = ((Set.indicator C (1 : V → ℚ) v : ℚ) : ℝ) := by
    by_cases hv : v ∈ C <;> simp [hv]
  rw [hind]; push_cast; rfl

/-- One-sided rational-weight discharging lower bound on `G.codeDensity C`. -/
public theorem HasSlowGrowth.rat_le_codeDensity_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℚ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℚ, ∀ u v : V, |f u v| ≤ M) {q : ℚ}
    (hchg : ∀ v : V,
      q ≤ Set.indicator C 1 v + ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u)) :
    (q : ℝ) ≤ G.codeDensity C := by
  obtain ⟨M, hf_bdd⟩ := hf_bdd
  refine hsg.le_codeDensity_of_discharging hΔ (f := fun u w ↦ (f u w : ℝ)) (d := d)
    (fun u v huv ↦ by simp [hf_dist u v huv]) ⟨(M : ℝ), fun u v ↦ by exact_mod_cast hf_bdd u v⟩
    fun v ↦ (Rat.cast_le.mpr (hchg v)).trans_eq (hsg.dischargingFinalCharge_ratCast hf_dist v).symm

/-- One-sided rational-weight discharging upper bound on `G.codeDensity C`. -/
public theorem HasSlowGrowth.rat_codeDensity_le_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℚ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℚ, ∀ u v : V, |f u v| ≤ M) {q' : ℚ}
    (hchg : ∀ v : V,
      Set.indicator C 1 v + ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u) ≤ q') :
    G.codeDensity C ≤ (q' : ℝ) := by
  obtain ⟨M, hf_bdd⟩ := hf_bdd
  refine hsg.codeDensity_le_of_discharging hΔ (f := fun u w ↦ (f u w : ℝ)) (d := d)
    (fun u v huv ↦ by simp [hf_dist u v huv]) ⟨(M : ℝ), fun u v ↦ by exact_mod_cast hf_bdd u v⟩
    fun v ↦ (hsg.dischargingFinalCharge_ratCast hf_dist v).trans_le (Rat.cast_le.mpr (hchg v))

/-- Rational specialization of the bounded-transfer discharging theorem for `f : V → V → ℚ` and
bounds `q, q' : ℚ`. -/
public theorem HasSlowGrowth.rat_codeDensity_mem_Icc_of_discharging {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {f : V → V → ℚ} {d : ℕ} (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    (hf_bdd : ∃ M : ℚ, ∀ u v : V, |f u v| ≤ M) {q q' : ℚ}
    (hchg : ∀ v : V,
      q ≤ Set.indicator C 1 v + ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u) ∧
        Set.indicator C 1 v + ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u) ≤ q') :
    (q : ℝ) ≤ G.codeDensity C ∧ G.codeDensity C ≤ (q' : ℝ) :=
  ⟨hsg.rat_le_codeDensity_of_discharging hΔ hf_dist hf_bdd fun v ↦ (hchg v).1,
    hsg.rat_codeDensity_le_of_discharging hΔ hf_dist hf_bdd fun v ↦ (hchg v).2⟩

end DischargingTheorem

/-! ### 3. Exact Density from Bounded-Diameter Tile Partitions -/

section TilePartition

variable {V : Type*}

private noncomputable def tilePartitionTransfer {I : Type*} (T : I → Set V)
    (hcov : (⋃ i, T i) = Set.univ) (C : Set V) (m : ℕ) (u v : V) : ℝ := by
  classical
  let idx : V → I := fun x ↦ (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose
  exact if u ∈ C ∧ v ∈ T (idx u) then (1 : ℝ) / (m : ℝ) else 0

private lemma tilePartitionTransfer_props {G : SimpleGraph V} (hsg : G.HasSlowGrowth)
    {I : Type*} {T : I → Set V} (hdisj : Pairwise (Disjoint on T))
    (hcov : (⋃ i, T i) = Set.univ) {C : Set V} {d m a : ℕ} (hm : 1 ≤ m)
    (hdiam : ∀ i, ∀ u ∈ T i, ∀ v ∈ T i, G.dist u v ≤ d)
    (hcard : ∀ i, (T i).Finite ∧ (T i).ncard = m)
    (hinter : ∀ i, (C ∩ T i).ncard = a) :
    (∀ u v : V, d < G.dist u v → tilePartitionTransfer T hcov C m u v = 0) ∧
      (∀ u v : V, |tilePartitionTransfer T hcov C m u v| ≤ 1) ∧
      (∀ v : V,
        dischargingFinalCharge (Set.indicator C 1) (tilePartitionTransfer T hcov C m) v =
          (a : ℝ) / (m : ℝ)) := by
  classical
  let idx : V → I := fun x ↦ (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose
  have hidx_mem : ∀ x : V, x ∈ T (idx x) := fun x ↦
    (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose_spec
  have hidx_eq_of_mem : ∀ {x : V} {i : I}, x ∈ T i → idx x = i := fun hx ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hidx_mem _) hx
  have hf_eq : ∀ u v : V, tilePartitionTransfer T hcov C m u v =
      if u ∈ C ∧ v ∈ T (idx u) then (1 : ℝ) / (m : ℝ) else 0 := fun _ _ ↦ rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_le : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
  have hf_dist : ∀ u v : V, d < G.dist u v → tilePartitionTransfer T hcov C m u v = 0 := by
    intro u v huv
    rw [hf_eq]
    split_ifs with h
    · exact absurd (hdiam (idx u) u (hidx_mem u) v h.2) (not_le.mpr huv)
    · rfl
  have hf_bdd : ∀ u v : V, |tilePartitionTransfer T hcov C m u v| ≤ 1 := by
    intro u v
    rw [hf_eq]
    split_ifs
    · rw [abs_of_pos (div_pos one_pos hm_pos)]; exact hm_le
    · simp
  refine ⟨hf_dist, hf_bdd, fun v ↦ ?_⟩
  rw [hsg.dischargingFinalCharge_eq_add_sum_sub_sum hf_dist v]
  let i := idx v
  let Bd := (hsg.finite_closedBallSet v d).toFinset
  have hTi_sub_Bd : ((hcard i).1).toFinset ⊆ Bd := fun u hu ↦ by
    rw [Set.Finite.mem_toFinset] at hu ⊢
    exact (mem_closedBallSet_iff_dist_le hsg.connected v u d).mpr (hdiam i v (hidx_mem v) u hu)
  have hin : ∑ u ∈ Bd, tilePartitionTransfer T hcov C m u v = (a : ℝ) / (m : ℝ) := by
    let hfin_inter : (C ∩ T i).Finite := (hcard i).1.subset Set.inter_subset_right
    have hsub_inter : hfin_inter.toFinset ⊆ Bd := fun u hu ↦
      hTi_sub_Bd (((hcard i).1).mem_toFinset.mpr (hfin_inter.mem_toFinset.mp hu).2)
    have hsum_sub : ∑ u ∈ Bd, tilePartitionTransfer T hcov C m u v =
        ∑ u ∈ hfin_inter.toFinset, tilePartitionTransfer T hcov C m u v := by
      refine (Finset.sum_subset hsub_inter fun u _ hunot ↦ ?_).symm
      rw [hf_eq]
      split_ifs with h
      · have hi_eq : idx u = i := (hidx_eq_of_mem h.2).symm
        exact absurd (hfin_inter.mem_toFinset.mpr ⟨h.1, hi_eq ▸ hidx_mem u⟩) hunot
      · rfl
    have hsum_val : ∑ u ∈ hfin_inter.toFinset, tilePartitionTransfer T hcov C m u v =
        ∑ _u ∈ hfin_inter.toFinset, ((1 : ℝ) / (m : ℝ)) :=
      Finset.sum_congr rfl fun u hu ↦ by
        rcases hfin_inter.mem_toFinset.mp hu with ⟨huC, huT⟩
        have hv_mem : v ∈ T (idx u) := (hidx_eq_of_mem huT).symm ▸ hidx_mem v
        rw [hf_eq]; simp only [huC, hv_mem, and_self, ↓reduceIte]
    rw [hsum_sub, hsum_val, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfin_inter, hinter i, mul_one_div]
  have hout :
      ∑ w ∈ Bd, tilePartitionTransfer T hcov C m v w = Set.indicator C (1 : V → ℝ) v := by
    by_cases hvC : v ∈ C
    · have hsum_sub : ∑ w ∈ Bd, tilePartitionTransfer T hcov C m v w =
          ∑ w ∈ ((hcard i).1).toFinset, tilePartitionTransfer T hcov C m v w := by
        refine (Finset.sum_subset hTi_sub_Bd fun w _ hwnot ↦ ?_).symm
        rw [hf_eq]
        split_ifs with h
        · exact absurd (((hcard i).1).mem_toFinset.mpr h.2) hwnot
        · rfl
      have hsum_val : ∑ w ∈ ((hcard i).1).toFinset, tilePartitionTransfer T hcov C m v w =
          ∑ _w ∈ ((hcard i).1).toFinset, ((1 : ℝ) / (m : ℝ)) :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hw_mem : w ∈ T (idx v) := ((hcard i).1).mem_toFinset.mp hw
          rw [hf_eq]; simp only [hvC, hw_mem, and_self, ↓reduceIte]
      rw [hsum_sub, hsum_val, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ (hcard i).1, (hcard i).2, mul_one_div,
        div_self hm_pos.ne', Set.indicator_of_mem hvC, Pi.one_apply]
    · rw [Set.indicator_of_notMem hvC]
      exact Finset.sum_eq_zero fun w _ ↦ by rw [hf_eq]; simp only [hvC, false_and, ↓reduceIte]
  rw [hin, hout, add_sub_cancel_left]

/-- On a slow-growth graph of bounded maximum degree, if `(T i)` partitions `V` into pairwise
disjoint finite tiles of diameter at most `d`, cardinality `m ≥ 1`, and intersection size `a` with
`C`, then for every vertex `w : V`, `G.ballDensityRatio C w r → a / m` as `r → ∞`. -/
public theorem HasSlowGrowth.tendsto_ballDensityRatio_of_tile_partition {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {I : Type*} {T : I → Set V}
    (hdisj : Pairwise (Disjoint on T)) (hcov : (⋃ i, T i) = Set.univ) {d m a : ℕ} (hm : 1 ≤ m)
    (hdiam : ∀ i, ∀ u ∈ T i, ∀ v ∈ T i, G.dist u v ≤ d)
    (hcard : ∀ i, (T i).Finite ∧ (T i).ncard = m)
    (hinter : ∀ i, (C ∩ T i).ncard = a) (w : V) :
    Filter.Tendsto (G.ballDensityRatio C w) Filter.atTop (nhds ((a : ℝ) / (m : ℝ))) := by
  obtain ⟨hf_dist, hf_bdd, hchg⟩ :=
    tilePartitionTransfer_props hsg hdisj hcov hm hdiam hcard hinter
  exact hsg.tendsto_ballDensityRatio_of_discharging_eq hΔ hf_dist ⟨1, hf_bdd⟩ hchg w

/-- Under the hypotheses of `HasSlowGrowth.tendsto_ballDensityRatio_of_tile_partition`, the vertex
density `G.vertexDensity C w` at every vertex `w : V` equals `a / m`. -/
public theorem HasSlowGrowth.vertexDensity_eq_of_tile_partition {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {I : Type*} {T : I → Set V}
    (hdisj : Pairwise (Disjoint on T)) (hcov : (⋃ i, T i) = Set.univ) {d m a : ℕ} (hm : 1 ≤ m)
    (hdiam : ∀ i, ∀ u ∈ T i, ∀ v ∈ T i, G.dist u v ≤ d)
    (hcard : ∀ i, (T i).Finite ∧ (T i).ncard = m)
    (hinter : ∀ i, (C ∩ T i).ncard = a) (w : V) :
    G.vertexDensity C w = (a : ℝ) / (m : ℝ) := by
  rw [vertexDensity_def]
  exact (hsg.tendsto_ballDensityRatio_of_tile_partition hΔ hdisj hcov hm hdiam hcard hinter
    w).limsup_eq

/-- **Exact density from bounded-diameter tile partitions**: on a slow-growth graph of bounded
maximum degree, if `(T i)` partitions `V` into pairwise disjoint finite tiles of diameter at most
`d`, cardinality `m ≥ 1`, and intersection size `a` with `C`, then
`G.codeDensity C = (a : ℝ) / (m : ℝ)`. -/
public theorem HasSlowGrowth.codeDensity_eq_of_tile_partition {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) (hΔ : ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {C : Set V} {I : Type*} {T : I → Set V}
    (hdisj : Pairwise (Disjoint on T)) (hcov : (⋃ i, T i) = Set.univ) {d m a : ℕ} (hm : 1 ≤ m)
    (hdiam : ∀ i, ∀ u ∈ T i, ∀ v ∈ T i, G.dist u v ≤ d)
    (hcard : ∀ i, (T i).Finite ∧ (T i).ncard = m)
    (hinter : ∀ i, (C ∩ T i).ncard = a) :
    G.codeDensity C = (a : ℝ) / (m : ℝ) := by
  obtain ⟨w⟩ := hsg.connected.nonempty
  rw [hsg.codeDensity_eq_vertexDensity C w]
  exact hsg.vertexDensity_eq_of_tile_partition hΔ hdisj hcov hm hdiam hcard hinter w

end TilePartition

/-! ### 4. Universal Share Lower Bound for Identifying Codes -/

section ShareBound

variable {V : Type*}

private noncomputable def scaledShareTransfer (G : SimpleGraph V) (C : Set V) (u v : V) : ℝ := by
  classical
  exact if u ∈ G.identifyingSet C v then (if G.identifyingSet C v = {u} then 2 else 1) else 0

/-- **Universal share lower bound for identifying codes**: on any slow-growth simple graph `G`
whose vertex degrees are bounded by `Δ : ℕ`, every identifying code `C` of `G` satisfies
`(2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.codeDensity C`. -/
public theorem HasSlowGrowth.two_div_add_two_le_codeDensity_of_isIdentifyingCode
    {G : SimpleGraph V} (hsg : G.HasSlowGrowth) {Δ : ℕ}
    (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ) {C : Set V} (hid : G.IsIdentifyingCode C) :
    (2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.codeDensity C := by
  classical
  let S : V → V → ℝ := scaledShareTransfer G C
  have hS_def : ∀ u v : V, S u v =
      if u ∈ G.identifyingSet C v then (if G.identifyingSet C v = {u} then 2 else 1) else 0 :=
    fun _ _ ↦ rfl
  have hS_nonneg : ∀ u v : V, 0 ≤ S u v := fun u v ↦ by rw [hS_def]; split_ifs <;> norm_num
  have hS_bdd : ∀ u v : V, |S u v| ≤ 2 := fun u v ↦ by
    rw [abs_of_nonneg (hS_nonneg u v), hS_def]; split_ifs <;> norm_num
  have hS_dist : ∀ u v : V, 1 < G.dist u v → S u v = 0 := fun u v huv ↦ by
    have hnot : ¬ u ∈ G.identifyingSet C v := fun huI ↦ by
      rcases (G.mem_identifyingSet C v u).mp huI with ⟨rfl | hadj, _⟩
      · simp at huv
      · have hed : (G.dist u v : ℕ∞) = ((1 : ℕ) : ℕ∞) :=
          (hsg.connected u v).coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr hadj.symm)
        have hd1 : G.dist u v = 1 := ENat.natCast_inj.mp hed
        omega
    rw [hS_def]; simp only [hnot, ↓reduceIte]
  refine hsg.div_le_codeDensity_of_scaled_discharging ⟨Δ, hΔ⟩ (by positivity) hS_dist ⟨2, hS_bdd⟩
    fun v ↦ ?_
  rw [hsg.dischargingFinalCharge_eq_add_sum_sub_sum hS_dist v]
  let B₁ := (hsg.finite_closedBallSet v 1).toFinset
  have hmem_B₁ : ∀ u : V, u ∈ B₁ ↔ u = v ∨ G.Adj v u := fun u ↦ by
    rw [Set.Finite.mem_toFinset, closedBallSet_one, Set.mem_insert_iff, mem_neighborSet]
  have hin : (2 : ℝ) ≤ ∑ u ∈ B₁, S u v := by
    obtain ⟨u₀, hu₀⟩ := hid.identifyingSet_nonempty v
    have hu₀_B₁ : u₀ ∈ B₁ := (hmem_B₁ u₀).mpr ((G.mem_identifyingSet C v u₀).mp hu₀).1
    by_cases hsing : G.identifyingSet C v = {u₀}
    · have hge := Finset.single_le_sum (fun u _ ↦ hS_nonneg u v) hu₀_B₁
      have hval : S u₀ v = 2 := by
        rw [hS_def]; simp only [hsing, Set.mem_singleton_iff, ↓reduceIte]
      linarith
    · have hex : ∃ u₁ ∈ G.identifyingSet C v, u₁ ≠ u₀ := by
        by_contra! hall
        exact hsing (Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_singleton_iff.mpr (hall x hx),
          fun hx ↦ (Set.mem_singleton_iff.mp hx).symm ▸ hu₀⟩)
      obtain ⟨u₁, hu₁, hu₁_ne⟩ := hex
      have hu₁_B₁ : u₁ ∈ B₁ := (hmem_B₁ u₁).mpr ((G.mem_identifyingSet C v u₁).mp hu₁).1
      have hnot_u₁ : G.identifyingSet C v ≠ {u₁} := fun h ↦
        hu₁_ne (Set.mem_singleton_iff.mp (h ▸ hu₀)).symm
      have hpair := Finset.add_le_sum (fun u _ ↦ hS_nonneg u v) hu₀_B₁ hu₁_B₁ hu₁_ne.symm
      have hv₀ : S u₀ v = 1 := by rw [hS_def]; simp only [hu₀, hsing, ↓reduceIte]
      have hv₁ : S u₁ v = 1 := by rw [hS_def]; simp only [hu₁, hnot_u₁, ↓reduceIte]
      linarith
  by_cases hvC : v ∈ C
  · have hout : ∑ w ∈ B₁, S v w ≤ (Δ : ℝ) + 2 := by
      have hdecomp : ∀ w ∈ B₁,
          S v w = (1 : ℝ) + (if G.identifyingSet C w = {v} then (1 : ℝ) else 0) := fun w hw ↦ by
        have hvI : v ∈ G.identifyingSet C w := (G.mem_identifyingSet C w v).mpr
          ⟨((hmem_B₁ w).mp hw).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm), hvC⟩
        rw [hS_def]; simp only [hvI, ↓reduceIte]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
      have hcard_B₁ : ∑ _w ∈ B₁, (1 : ℝ) ≤ (Δ : ℝ) + 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet v 1)]
        have hb := (ncard_closedBallSet_le_of_degree_le hΔ v 1).2
        rw [pow_one] at hb
        exact_mod_cast hb
      have hcard_uniq : ∑ w ∈ B₁, (if G.identifyingSet C w = {v} then (1 : ℝ) else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle1 : (B₁.filter fun w ↦ G.identifyingSet C w = {v}).card ≤ 1 :=
          Finset.card_le_one.mpr fun _ hw₁ _ hw₂ ↦ hid.injective_identifyingSet
            ((Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm)
        exact_mod_cast hle1
      linarith
    have hinit : Set.indicator C (fun _ ↦ (Δ : ℝ) + 2) v = (Δ : ℝ) + 2 :=
      Set.indicator_of_mem hvC _
    linarith
  · have hout : ∑ w ∈ B₁, S v w = 0 := Finset.sum_eq_zero fun w _ ↦ by
      have hvnot : v ∉ G.identifyingSet C w :=
        fun hvI ↦ hvC ((G.mem_identifyingSet C w v).mp hvI).2
      rw [hS_def]; simp only [hvnot, ↓reduceIte]
    have hinit : Set.indicator C (fun _ ↦ (Δ : ℝ) + 2) v = 0 := Set.indicator_of_notMem hvC _
    linarith

/-- On a closed-twin-free slow-growth graph whose vertex degrees are bounded by `Δ : ℕ`, the minimum
identifying-code density satisfies `(2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.minIdCodeDensity`. -/
public theorem HasSlowGrowth.two_div_add_two_le_minIdCodeDensity {G : SimpleGraph V}
    (hsg : G.HasSlowGrowth) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    (htf : G.IsClosedTwinFree) : (2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.minIdCodeDensity :=
  le_minIdCodeDensity_of_forall htf fun _ hC ↦
    hsg.two_div_add_two_le_codeDensity_of_isIdentifyingCode hΔ hC

private lemma encard_neighborSet_le_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (v : V) : (G.neighborSet v).encard ≤ Δ := by
  have hfin : (G.neighborSet v).Finite := Set.toFinite (G.neighborSet v)
  rw [← hfin.cast_ncard_eq, Nat.cast_le, ← G.coe_neighborFinset v, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree, hreg.degree_eq v]

/-- On a locally finite `Δ`-regular slow-growth graph, every identifying code `C` satisfies
`(2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.codeDensity C`. -/
public theorem HasSlowGrowth.two_div_add_two_le_codeDensity_of_isRegularOfDegree
    {G : SimpleGraph V} [G.LocallyFinite] (hsg : G.HasSlowGrowth) {Δ : ℕ}
    (hreg : G.IsRegularOfDegree Δ) {C : Set V} (hid : G.IsIdentifyingCode C) :
    (2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.codeDensity C :=
  hsg.two_div_add_two_le_codeDensity_of_isIdentifyingCode
    (encard_neighborSet_le_of_isRegularOfDegree hreg) hid

/-- On a locally finite closed-twin-free `Δ`-regular slow-growth graph, the minimum
identifying-code density satisfies `(2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.minIdCodeDensity`. -/
public theorem HasSlowGrowth.two_div_add_two_le_minIdCodeDensity_of_isRegularOfDegree
    {G : SimpleGraph V} [G.LocallyFinite] (hsg : G.HasSlowGrowth)
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (htf : G.IsClosedTwinFree) :
    (2 : ℝ) / ((Δ : ℝ) + 2) ≤ G.minIdCodeDensity :=
  hsg.two_div_add_two_le_minIdCodeDensity (encard_neighborSet_le_of_isRegularOfDegree hreg) htf

end ShareBound

/-! ### 5. Concrete Sharpness Witness on `cycleGraph 6` -/

section CycleSixWitness

/-- The `6`-vertex cycle graph `cycleGraph 6` has slow growth. -/
public theorem hasSlowGrowth_cycleGraph_six : (cycleGraph 6).HasSlowGrowth :=
  (connected_cycleGraph_add_one (n := 5)).hasSlowGrowth_of_finite

/-- The `6`-vertex cycle graph `cycleGraph 6` is `2`-regular. -/
public theorem isRegularOfDegree_cycleGraph_six : (cycleGraph 6).IsRegularOfDegree 2 :=
  fun _ ↦ cycleGraph_degree_three_le

/-- The alternating triple `{0, 2, 4}` is an identifying code of `cycleGraph 6`. -/
public theorem isIdentifyingCode_cycleGraph_six_even :
    (cycleGraph 6).IsIdentifyingCode ({0, 2, 4} : Set (Fin 6)) := by
  refine ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩
  · have hcov : ∀ v : Fin 6, ∃ w : Fin 6,
        (w = v ∨ (cycleGraph 6).Adj v w) ∧ (w = 0 ∨ w = 2 ∨ w = 4) := by decide
    obtain ⟨w, hw1, hw2⟩ := hcov v
    exact ⟨w, (mem_identifyingSet _ _ _ _).mpr ⟨hw1, by simpa using hw2⟩⟩
  · have hsep : ∀ u v : Fin 6,
        ((0 = u ∨ (cycleGraph 6).Adj u 0) ↔ (0 = v ∨ (cycleGraph 6).Adj v 0)) →
        ((2 = u ∨ (cycleGraph 6).Adj u 2) ↔ (2 = v ∨ (cycleGraph 6).Adj v 2)) →
        ((4 = u ∨ (cycleGraph 6).Adj u 4) ↔ (4 = v ∨ (cycleGraph 6).Adj v 4)) →
        u = v := by decide
    have hmem : ∀ w : Fin 6, w ∈ ({0, 2, 4} : Set (Fin 6)) →
        ((w = u ∨ (cycleGraph 6).Adj u w) ↔ (w = v ∨ (cycleGraph 6).Adj v w)) := fun w hw ↦ by
      simpa only [mem_identifyingSet, hw, and_true] using Set.ext_iff.mp heq w
    exact hsep u v (hmem 0 (by simp)) (hmem 2 (by simp)) (hmem 4 (by simp))

/-- The `6`-vertex cycle graph `cycleGraph 6` is closed-twin-free. -/
public theorem isClosedTwinFree_cycleGraph_six : (cycleGraph 6).IsClosedTwinFree :=
  isIdentifyingCode_cycleGraph_six_even.isClosedTwinFree

/-- The identifying code `{0, 2, 4}` on `cycleGraph 6` has exact code density `1 / 2`, attaining
the universal share lower bound `2 / (2 + 2) = 1 / 2`. -/
public theorem codeDensity_cycleGraph_six_even :
    (cycleGraph 6).codeDensity ({0, 2, 4} : Set (Fin 6)) = 1 / 2 := by
  rw [(connected_cycleGraph_add_one (n := 5)).codeDensity_of_finite]
  have hC : (({0, 2, 4} : Set (Fin 6))).ncard = 3 := by
    have hcoe : (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) = {0, 2, 4} := by simp
    rw [← hcoe, Set.ncard_coe_finset]
    decide
  have hU : (Set.univ : Set (Fin 6)).ncard = 6 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hC, hU]
  norm_num

/-- The `6`-vertex cycle graph `cycleGraph 6` has minimum identifying-code density `1 / 2`,
establishing sharpness of `HasSlowGrowth.two_div_add_two_le_minIdCodeDensity_of_isRegularOfDegree`
at `Δ = 2`. -/
public theorem minIdCodeDensity_cycleGraph_six : (cycleGraph 6).minIdCodeDensity = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · exact ((cycleGraph 6).minIdCodeDensity_le_of_isIdentifyingCode
      isIdentifyingCode_cycleGraph_six_even).trans_eq codeDensity_cycleGraph_six_even
  · have hshare :=
      hasSlowGrowth_cycleGraph_six.two_div_add_two_le_minIdCodeDensity_of_isRegularOfDegree
        isRegularOfDegree_cycleGraph_six isClosedTwinFree_cycleGraph_six
    linarith

/-- Sharpness witness on the nontrivial vertex type `Fin 6`: `cycleGraph 6` is a closed-twin-free,
`2`-regular, slow-growth graph on which `{0, 2, 4}` is an identifying code attaining the universal
share bound `(2 : ℝ) / ((2 : ℝ) + 2) = 1 / 2`. -/
public theorem sharp_share_bound_cycleGraph_six :
    Nontrivial (Fin 6) ∧ (cycleGraph 6).HasSlowGrowth ∧ (cycleGraph 6).IsRegularOfDegree 2 ∧
      (cycleGraph 6).IsClosedTwinFree ∧
      (cycleGraph 6).IsIdentifyingCode ({0, 2, 4} : Set (Fin 6)) ∧
      (cycleGraph 6).codeDensity ({0, 2, 4} : Set (Fin 6)) = (2 : ℝ) / ((2 : ℝ) + 2) ∧
      (cycleGraph 6).minIdCodeDensity = (2 : ℝ) / ((2 : ℝ) + 2) := by
  refine ⟨inferInstance, hasSlowGrowth_cycleGraph_six, isRegularOfDegree_cycleGraph_six,
    isClosedTwinFree_cycleGraph_six, isIdentifyingCode_cycleGraph_six_even, ?_, ?_⟩
  · rw [codeDensity_cycleGraph_six_even]; norm_num
  · rw [minIdCodeDensity_cycleGraph_six]; norm_num

end CycleSixWitness

end SimpleGraph
