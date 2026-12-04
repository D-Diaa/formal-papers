module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Topology.MetricSpace.SeparatedSet
import Mathlib.Topology.MetricSpace.CoveringNumbers
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Weighted Hausdorff Content, Dyadic-Shell Comparison, and Product Inequality

This module formalizes the $s$-dimensional weighted Hausdorff content
`MeasureTheory.weightedHausdorffContent` on arbitrary metric spaces, establishes its foundational
covering, monotonicity, and countable subadditivity properties, proves Howroyd's dyadic-shell
comparison showing that vanishing $s$-dimensional weighted Hausdorff content ($s \ge 0$) forces
vanishing $t$-dimensional Hausdorff measure for all $t > s$, and proves the weighted content
product inequality $\mathcal{H}^s_w(E) \, \mathcal{H}^u_w(F) \le \mathcal{H}^{s + u}_w(E \times F)$.

## Main declarations

- `MeasureTheory.weightedHausdorffContent`, `MeasureTheory.weightedHausdorffContent_def`:
  $s$-dimensional weighted Hausdorff content $\mathcal{H}^s_w(E) \in [0, \infty]$ via countable
  closed-ball covers with weights summing to at least $1$ on $E$.
- `MeasureTheory.weightedHausdorffContent_empty`, `MeasureTheory.weightedHausdorffContent_mono`,
  `MeasureTheory.weightedHausdorffContent_le_of_cover`,
  `MeasureTheory.exists_cover_of_weightedHausdorffContent_lt`,
  `MeasureTheory.weightedHausdorffContent_iUnion_le`,
  `MeasureTheory.weightedHausdorffContent_le_hausdorffMeasure`: basic API, countable
  subadditivity, and upper bound by classical Hausdorff measure.
- `MeasureTheory.hausdorffMeasure_eq_zero_of_weightedHausdorffContent_eq_zero`,
  `MeasureTheory.dimH_le_of_weightedHausdorffContent_eq_zero`,
  `MeasureTheory.weightedHausdorffContent_ne_zero_of_lt_dimH`: dyadic-shell comparison via
  maximal $(2 \cdot 2^{-k})$-separated subsets of dyadic shells with threshold
  $\frac{1}{2(k + 1)(k + 2)}$, and Hausdorff dimension threshold consequences.
- `MeasureTheory.weightedHausdorffContent_prod_le`: product inequality
  $\mathcal{H}^s_w(E) \, \mathcal{H}^u_w(F) \le \mathcal{H}^{s + u}_w(E \times F)$.
- `MeasureTheory.one_half_le_weightedHausdorffContent_Icc_zero_one`,
  `MeasureTheory.weightedHausdorffContent_singleton_eq_zero`: positive and vanishing witnesses on
  $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Definition and Foundational API -/

section BasicAPI

variable {X : Type*} [MetricSpace X]

/-- The $s$-dimensional weighted Hausdorff content $\mathcal{H}^s_w(E) \in [0, \infty]$ of a
subset $E \subseteq X$ of a metric space, defined as the infimum of
$\sum_{i=0}^\infty w_i r_i^s$ over countable families of closed balls $\overline{B}(x_i, r_i)$
with $0 < r_i \le 1$ and weights $w_i \in [0, \infty]$ satisfying
$1 \le \sum_{i : z \in \overline{B}(x_i, r_i)} w_i$ for every $z \in E$ (and $0$ when
$E = \emptyset$). -/
noncomputable def weightedHausdorffContent (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨆ (_ : E.Nonempty),
    ⨅ (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ) (_ : ∀ i, 0 < r i ∧ r i ≤ 1)
      (_ : ∀ z ∈ E, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z),
      ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s)

/-- Definitional unfolding of `MeasureTheory.weightedHausdorffContent`. -/
theorem weightedHausdorffContent_def (s : ℝ) (E : Set X) :
    weightedHausdorffContent s E =
      ⨆ (_ : E.Nonempty),
        ⨅ (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ) (_ : ∀ i, 0 < r i ∧ r i ≤ 1)
          (_ : ∀ z ∈ E, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z),
          ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) :=
  rfl

/-- The weighted Hausdorff content of the empty set is $0$. -/
@[simp]
theorem weightedHausdorffContent_empty (s : ℝ) :
    weightedHausdorffContent s (∅ : Set X) = 0 := by
  simp [weightedHausdorffContent]

private theorem weightedHausdorffContent_eq_iInf_of_nonempty {s : ℝ} {E : Set X}
    (hE : E.Nonempty) :
    weightedHausdorffContent s E =
      ⨅ (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ) (_ : ∀ i, 0 < r i ∧ r i ≤ 1)
        (_ : ∀ z ∈ E, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z),
        ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) :=
  iSup_pos hE

/-- Any weighted closed-ball cover of $E$ with radii in $(0, 1]$ bounds
`MeasureTheory.weightedHausdorffContent s E` from above. -/
theorem weightedHausdorffContent_le_of_cover {s : ℝ} {E : Set X}
    (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ 1)
    (hcov : ∀ z ∈ E, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z) :
    weightedHausdorffContent s E ≤ ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  · rw [weightedHausdorffContent_eq_iInf_of_nonempty hE]
    exact iInf_le_of_le w <| iInf_le_of_le x <| iInf_le_of_le r <|
      iInf_le_of_le hr <| iInf_le _ hcov

/-- Strict upper bound extraction for `MeasureTheory.weightedHausdorffContent` on nonempty sets. -/
theorem exists_cover_of_weightedHausdorffContent_lt {s : ℝ} {E : Set X} (hE : E.Nonempty)
    {B : ℝ≥0∞} (hB : weightedHausdorffContent s E < B) :
    ∃ (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      (∀ z ∈ E, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z) ∧
      (∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s)) < B := by
  rw [weightedHausdorffContent_eq_iInf_of_nonempty hE] at hB
  simp only [iInf_lt_iff, exists_prop] at hB
  rcases hB with ⟨w, x, r, hr, hcov, hsum⟩
  exact ⟨w, x, r, hr, hcov, hsum⟩

/-- Monotonicity of `MeasureTheory.weightedHausdorffContent` under set inclusion. -/
@[gcongr, mono]
theorem weightedHausdorffContent_mono {s : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    weightedHausdorffContent s E ≤ weightedHausdorffContent s F := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  · have hF : F.Nonempty := hE.mono hEF
    rw [weightedHausdorffContent_eq_iInf_of_nonempty hE,
      weightedHausdorffContent_eq_iInf_of_nonempty hF]
    exact iInf_mono fun w ↦ iInf_mono fun x ↦ iInf_mono fun r ↦ iInf_mono fun _ ↦
      le_iInf fun hcov ↦ iInf_le _ fun z hz ↦ hcov z (hEF hz)

private lemma tsum_one_half_pow :
    (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) = 2 := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp_rw [h12, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)), tsum_geometric_two]
  norm_num

private lemma tsum_one_half_pow_add_one :
    (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n by ext n; rw [pow_succ']]
  rw [ENNReal.tsum_mul_left, tsum_one_half_pow, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma tsum_one_half_pow_add_two :
    (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 2)) = 1 / 2 := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 2)) =
      fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) by ext n; rw [pow_succ']]
  rw [ENNReal.tsum_mul_left, tsum_one_half_pow_add_one, mul_one]

private lemma enreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k : ℕ, f k) = (∑ k ∈ Finset.range m, f k) + ∑' k : ℕ, f (k + m) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [tsum_eq_zero_add' CompleteLattice.summable, ih fun k ↦ f (k + 1),
      Finset.sum_range_succ', add_left_comm]
    simp_rw [add_assoc]

/-- Countable subadditivity of `MeasureTheory.weightedHausdorffContent`. -/
theorem weightedHausdorffContent_iUnion_le (s : ℝ) (E : ℕ → Set X) :
    weightedHausdorffContent s (⋃ n, E n) ≤ ∑' n, weightedHausdorffContent s (E n) := by
  rcases (⋃ n, E n).eq_empty_or_nonempty with h_empty | h_ne
  · simp [h_empty]
  rcases h_ne with ⟨x₀, _⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hlt_top : ∀ n : ℕ, weightedHausdorffContent s (E n) < ⊤ := fun n ↦
    lt_of_le_of_lt (le_tsum (fun m ↦ weightedHausdorffContent s (E m)) n) htop.lt_top
  have hex : ∀ n : ℕ, ∃ (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ),
      (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      (∀ z ∈ E n, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z) ∧
      (∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s)) ≤
        weightedHausdorffContent s (E n) + (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    rcases (E n).eq_empty_or_nonempty with hEn_empty | hEn_ne
    · refine ⟨fun _ ↦ 0, fun _ ↦ x₀, fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, le_rfl⟩,
        fun z hz ↦ by simp [hEn_empty] at hz, by simp⟩
    · have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
        ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne')
          (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 1 / 2) (n + 1)).ne'
      obtain ⟨w, x, r, hr, hcov, hsum⟩ := exists_cover_of_weightedHausdorffContent_lt hEn_ne
        (ENNReal.lt_add_right (hlt_top n).ne hpos.ne')
      exact ⟨w, x, r, hr, hcov, hsum.le⟩
  choose w x r hr hcov hsum using hex
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  refine (weightedHausdorffContent_le_of_cover
    (fun k ↦ w (e.symm k).1 (e.symm k).2)
    (fun k ↦ x (e.symm k).1 (e.symm k).2)
    (fun k ↦ r (e.symm k).1 (e.symm k).2)
    (fun k ↦ hr (e.symm k).1 (e.symm k).2) fun z hz ↦ ?_).trans ?_
  · rcases mem_iUnion.mp hz with ⟨n, hzn⟩
    calc (1 : ℝ≥0∞)
        ≤ ∑' i : ℕ, (closedBall (x n i) (r n i)).indicator (fun _ ↦ w n i) z := hcov n z hzn
      _ ≤ ∑' m : ℕ, ∑' i : ℕ, (closedBall (x m i) (r m i)).indicator (fun _ ↦ w m i) z :=
          le_tsum (fun m ↦ ∑' i : ℕ, (closedBall (x m i) (r m i)).indicator (fun _ ↦ w m i) z) n
      _ = ∑' p : ℕ × ℕ, (closedBall (x p.1 p.2) (r p.1 p.2)).indicator (fun _ ↦ w p.1 p.2) z :=
          (tsum_prod' (f := fun p : ℕ × ℕ ↦
            (closedBall (x p.1 p.2) (r p.1 p.2)).indicator (fun _ ↦ w p.1 p.2) z)).symm
      _ = ∑' k : ℕ, (closedBall (x (e.symm k).1 (e.symm k).2)
            (r (e.symm k).1 (e.symm k).2)).indicator (fun _ ↦ w (e.symm k).1 (e.symm k).2) z :=
          (Equiv.tsum_eq e.symm fun p : ℕ × ℕ ↦
            (closedBall (x p.1 p.2) (r p.1 p.2)).indicator (fun _ ↦ w p.1 p.2) z).symm
  · calc (∑' k : ℕ, w (e.symm k).1 (e.symm k).2 *
            ENNReal.ofReal (r (e.symm k).1 (e.symm k).2 ^ s))
        = ∑' p : ℕ × ℕ, w p.1 p.2 * ENNReal.ofReal (r p.1 p.2 ^ s) :=
            Equiv.tsum_eq e.symm fun p : ℕ × ℕ ↦ w p.1 p.2 * ENNReal.ofReal (r p.1 p.2 ^ s)
      _ = ∑' n : ℕ, ∑' i : ℕ, w n i * ENNReal.ofReal (r n i ^ s) :=
            tsum_prod'
      _ ≤ ∑' n : ℕ,
            (weightedHausdorffContent s (E n) + (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1)) :=
            tsum_le_tsum hsum
      _ = (∑' n : ℕ, weightedHausdorffContent s (E n)) +
            ∑' n : ℕ, (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
            tsum_add
      _ ≤ (∑' n : ℕ, weightedHausdorffContent s (E n)) + (ε : ℝ≥0∞) := by
            gcongr
            rw [ENNReal.tsum_mul_left, tsum_one_half_pow_add_one, mul_one]

/-- Comparison with classical Hausdorff measure: for any $s \ge 0$,
$\mathcal{H}^s_w(E) \le \mathcal{H}^s(E)$. -/
theorem weightedHausdorffContent_le_hausdorffMeasure [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} (hs : 0 ≤ s) (E : Set X) :
    weightedHausdorffContent s E ≤ μH[s] E := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  rcases hE with ⟨x₀, _⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hle_half : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ (1 / 2 : ℝ≥0∞)),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) < μH[s] E + (ε : ℝ≥0∞) / 2 := by
    have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right htop.ne hpos.ne')
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun r (_ : 0 < r) ↦
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) (1 / 2 : ℝ≥0∞) (by norm_num)
  simp only [iInf_lt_iff, exists_prop] at hle_half
  rcases hle_half with ⟨t, ht_cov, ht_diam, _⟩
  have hstep : ∀ n : ℕ, ∃ (w : ℝ≥0∞) (x : X) (r : ℝ),
      (0 < r ∧ r ≤ 1) ∧ (∀ z ∈ t n, z ∈ closedBall x r ∧ 1 ≤ w) ∧
      w * ENNReal.ofReal (r ^ s) ≤
        (⨆ _ : (t n).Nonempty, ediam (t n) ^ s) + (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 2) := by
    intro n
    rcases (t n).eq_empty_or_nonempty with htn_empty | htn_ne
    · exact ⟨0, x₀, 1, ⟨zero_lt_one, le_rfl⟩, fun z hz ↦ by simp [htn_empty] at hz, by simp⟩
    · obtain ⟨xn, hxn⟩ := htn_ne
      have hne_tn : (t n).Nonempty := ⟨xn, hxn⟩
      have hdiam_ne_top : ediam (t n) ≠ ⊤ :=
        ((ht_diam n).trans_lt (by norm_num : (1 / 2 : ℝ≥0∞) < ⊤)).ne
      have hbdd : Bornology.IsBounded (t n) := isBounded_iff_ediam_ne_top.mpr hdiam_ne_top
      have hdiam_le : diam (t n) ≤ 1 / 2 := by
        rw [Metric.diam, show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0∞)).toReal by norm_num]
        exact ENNReal.toReal_mono (by norm_num) (ht_diam n)
      by_cases hdiam_pos : 0 < diam (t n)
      · refine ⟨1, xn, diam (t n), ⟨hdiam_pos, hdiam_le.trans (by norm_num)⟩,
          fun z hz ↦ ⟨Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hbdd hz hxn),
            le_rfl⟩, ?_⟩
        rw [one_mul, iSup_pos hne_tn, Metric.diam,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs,
          ENNReal.ofReal_toReal hdiam_ne_top]
        exact le_self_add
      · push Not at hdiam_pos
        have hdiam_zero : diam (t n) = 0 := le_antisymm hdiam_pos Metric.diam_nonneg
        have hediam_zero : ediam (t n) = 0 := by
          rw [← ENNReal.ofReal_toReal hdiam_ne_top, ← Metric.diam, hdiam_zero, ENNReal.ofReal_zero]
        have hsub_ball : ∀ {r : ℝ}, 0 < r → ∀ z ∈ t n, z ∈ closedBall xn r := by
          intro r hr z hz
          rw [Metric.mem_closedBall]
          have hdz := Metric.dist_le_diam_of_mem hbdd hz hxn
          linarith
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · refine ⟨1, xn, 1 / 2, ⟨by norm_num, by norm_num⟩,
            fun z hz ↦ ⟨hsub_ball (by norm_num) z hz, le_rfl⟩, ?_⟩
          rw [one_mul, iSup_pos hne_tn, hediam_zero]
          simp
        · have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h1 : Tendsto (fun r : ℝ ↦ r ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa [Real.zero_rpow hs_pos.ne'] using
                ((Real.continuous_rpow_const hs).continuousAt (x := 0)).tendsto.mono_left
                  nhdsWithin_le_nhds
            simpa [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp h1
          have hpos_err : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 2) :=
            ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne')
              (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 1 / 2) (n + 2)).ne'
          obtain ⟨r, hr_lt, hr_pos, hr_le⟩ :=
            ((hlim.eventually (eventually_lt_nhds hpos_err)).and
              (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
          refine ⟨1, xn, r, ⟨hr_pos, hr_le.le⟩,
            fun z hz ↦ ⟨hsub_ball hr_pos z hz, le_rfl⟩, ?_⟩
          rw [one_mul, iSup_pos hne_tn, hediam_zero, ENNReal.zero_rpow_of_pos hs_pos, zero_add]
          exact hr_lt.le
  choose w x r hr hcov hsum using hstep
  refine (weightedHausdorffContent_le_of_cover w x r hr fun z hz ↦ ?_).trans ?_
  · rcases mem_iUnion.mp (ht_cov hz) with ⟨n, hzn⟩
    obtain ⟨hzb, hw1⟩ := hcov n z hzn
    calc (1 : ℝ≥0∞)
        ≤ (closedBall (x n) (r n)).indicator (fun _ ↦ w n) z := by
            rwa [Set.indicator_of_mem hzb]
      _ ≤ ∑' m : ℕ, (closedBall (x m) (r m)).indicator (fun _ ↦ w m) z :=
          le_tsum (fun m ↦ (closedBall (x m) (r m)).indicator (fun _ ↦ w m) z) n
  · calc (∑' n : ℕ, w n * ENNReal.ofReal (r n ^ s))
        ≤ ∑' n : ℕ, ((⨆ _ : (t n).Nonempty, ediam (t n) ^ s) +
            (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 2)) := tsum_le_tsum hsum
      _ = (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) +
            ∑' n : ℕ, (ε : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 2) := tsum_add
      _ ≤ (μH[s] E + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 := by
            gcongr
            rw [ENNReal.tsum_mul_left, tsum_one_half_pow_add_two, one_div, ← div_eq_mul_inv]
      _ = μH[s] E + (ε : ℝ≥0∞) := by
            rw [add_assoc, ENNReal.add_halves]

end BasicAPI

/-! ### Dyadic-Shell Comparison and Hausdorff Dimension Threshold -/

section DyadicShellComparison

variable {X : Type*} [MetricSpace X]

private lemma sum_range_shellThreshold_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k + 1) * (k + 2)) =
      1 / 2 - 1 / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    field_simp
    ring

private lemma tsum_shellThreshold_le :
    (∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / (2 * (k + 1) * (k + 2)))) ≤ 1 / 2 := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity), sum_range_shellThreshold_le,
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))

private lemma exists_shell_index {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ k := by
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1) |>.eventually (gt_mem_nhds hr0) |>.exists
  classical
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases h : k with
  | zero => simpa using hr1
  | succ m =>
    have hlt : m < k := h ▸ Nat.lt_succ_self m
    exact not_lt.mp (Nat.find_min hex hlt)

private lemma exists_const_shell_decay {s t : ℝ} (hst : s < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (2 : ℝ) ^ (2 * t + s) *
        ((1 / 2 : ℝ) ^ (t - s)) ^ k ≤ C := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hbase_lt : (1 / 2 : ℝ) ^ (t - s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hts
  have hbase_pos : 0 ≤ (1 / 2 : ℝ) ^ (t - s) := by positivity
  let f : ℕ → ℝ := fun k ↦
    (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (2 : ℝ) ^ (2 * t + s) *
      ((1 / 2 : ℝ) ^ (t - s)) ^ k
  have htend : Tendsto f atTop (𝓝 0) := by
    have hpoly : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (t - s)) ^ k)
        atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hbase_pos hbase_lt
    have hdom : ∀ᶠ k : ℕ in atTop, f k ≤
        (12 * (2 : ℝ) ^ (2 * t + s)) * (((k : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (t - s)) ^ k) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hquad : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 12 * (k : ℝ) ^ 2 := by
        nlinarith
      dsimp [f]
      have hpos1 : 0 < (2 : ℝ) ^ (2 * t + s) := by positivity
      have hpos2 : 0 < ((1 / 2 : ℝ) ^ (t - s)) ^ k := by positivity
      calc (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (2 : ℝ) ^ (2 * t + s) *
            ((1 / 2 : ℝ) ^ (t - s)) ^ k
          ≤ (12 * (k : ℝ) ^ 2) * (2 : ℝ) ^ (2 * t + s) * ((1 / 2 : ℝ) ^ (t - s)) ^ k := by
              gcongr
        _ = (12 * (2 : ℝ) ^ (2 * t + s)) * (((k : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (t - s)) ^ k) := by
              ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hpoly.const_mul (12 * (2 : ℝ) ^ (2 * t + s)))
      (Eventually.of_forall fun k ↦ by dsimp [f]; positivity) hdom
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨1, zero_lt_one, fun k ↦ (hN k (Nat.zero_le k)).le⟩
  · have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩
    let C : ℝ := max 1 ((Finset.range N).sup' hne f)
    refine ⟨C, zero_lt_one.trans_le (le_max_left 1 _), fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact (Finset.le_sup' f (Finset.mem_range.mpr hk)).trans (le_max_right 1 _)
    · exact (hN k (not_lt.mp hk)).le.trans (le_max_left 1 _)

private lemma exists_shell_cover_of_weighted_lt
    {s t C : ℝ} (hs : 0 ≤ s) (hst : s < t) (hC_pos : 0 < C)
    (hC_bd : ∀ k : ℕ, (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (2 : ℝ) ^ (2 * t + s) *
      ((1 / 2 : ℝ) ^ (t - s)) ^ k ≤ C)
    (m₀ : ℕ) (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ)
    (shell : ℕ → ℕ)
    (hshell_spec : ∀ i, (1 / 2 : ℝ) ^ (shell i + 1) < r i ∧ r i ≤ (1 / 2 : ℝ) ^ (shell i))
    {η : ℝ≥0∞} (hη1 : η ≤ 1)
    (hsum : (∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s)) < η) :
    ∃ S : ℕ → Finset X,
      (∀ k : ℕ, {z : X | ENNReal.ofReal ((1 : ℝ) / (2 * (k + 1) * (k + 2))) ≤
          ∑' i : ℕ, if shell i = k then
            (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0} ⊆
        ⋃ y ∈ S k, closedBall y (2 * (1 / 2 : ℝ) ^ k)) ∧
      (∑' k : ℕ, ((S (k + m₀)).card : ℝ≥0∞) *
          ENNReal.ofReal (2 * (2 * (1 / 2 : ℝ) ^ (k + m₀))) ^ t) ≤
        ENNReal.ofReal C * η := by
  classical
  have ht : 0 < t := lt_of_le_of_lt hs hst
  let C_enn : ℝ≥0∞ := ENNReal.ofReal C
  let thr : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 : ℝ) / (2 * (k + 1) * (k + 2)))
  have hthr_pos : ∀ k, 0 < thr k := fun k ↦ ENNReal.ofReal_pos.mpr (by positivity)
  let Ek : ℕ → Set X := fun k ↦
    {z : X | thr k ≤ ∑' i : ℕ, if shell i = k then
      (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0}
  let ρ : ℕ → ℝ≥0 := fun k ↦ ⟨2 * (1 / 2 : ℝ) ^ k, by positivity⟩
  have hfin_bound : ∀ (k : ℕ) (F : Finset X), (F : Set X) ⊆ Ek k → IsSeparated (ρ k) (F : Set X) →
      (F.card : ℝ≥0∞) * thr k * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)) ≤
        ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 := by
    intro k F hF hsep
    have hdisj_ball : ∀ i : ℕ, shell i = k →
        (∑ y ∈ F, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) y) ≤ w i := by
      intro i hsi
      by_cases hex_y : ∃ y ∈ F, y ∈ closedBall (x i) (r i)
      · obtain ⟨y₀, hy₀F, hy₀b⟩ := hex_y
        have huniq : ∀ y ∈ F, y ∈ closedBall (x i) (r i) → y = y₀ := by
          intro y hyF hyb
          by_contra hne
          have hρk : (ρ k : ℝ) = 2 * (1 / 2 : ℝ) ^ k := rfl
          have hle_dist : dist y y₀ ≤ (ρ k : ℝ) := by
            have hri : r i ≤ (1 / 2 : ℝ) ^ k := hsi ▸ (hshell_spec i).2
            calc dist y y₀ ≤ dist y (x i) + dist (x i) y₀ := dist_triangle y (x i) y₀
              _ = dist y (x i) + dist y₀ (x i) := by rw [dist_comm (x i) y₀]
              _ ≤ r i + r i := add_le_add (mem_closedBall.mp hyb) (mem_closedBall.mp hy₀b)
              _ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := add_le_add hri hri
              _ = (ρ k : ℝ) := by rw [hρk]; ring
          have hed : edist y y₀ ≤ (ρ k : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact (edist_le_ofReal (by positivity)).mpr hle_dist
          exact (hsep hyF hy₀F hne).not_ge hed
        rw [Finset.sum_eq_single y₀
          (fun y hyF hyne ↦ Set.indicator_of_notMem (fun hyb ↦ hyne (huniq y hyF hyb)) _)
          (fun hy0 ↦ absurd hy₀F hy0), Set.indicator_of_mem hy₀b]
      · push Not at hex_y
        calc (∑ y ∈ F, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) y)
            = (0 : ℝ≥0∞) := Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem (hex_y y hy) _
          _ ≤ w i := by simp
    have hswap : ∀ G : Finset X, (∑ y ∈ G, ∑' i : ℕ, if shell i = k then
          (closedBall (x i) (r i)).indicator (fun _ ↦ w i) y else 0) =
        ∑' i : ℕ, ∑ y ∈ G, if shell i = k then
          (closedBall (x i) (r i)).indicator (fun _ ↦ w i) y else 0 := by
      intro G
      induction G using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [tsum_add, ih]
    have hsum_F : (F.card : ℝ≥0∞) * thr k ≤
        ∑' i : ℕ, if shell i = k then w i else 0 := calc
      (F.card : ℝ≥0∞) * thr k
          = ∑ _ ∈ F, thr k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ F, ∑' i : ℕ, if shell i = k then
            (closedBall (x i) (r i)).indicator (fun _ ↦ w i) y else 0 :=
          Finset.sum_le_sum fun y hyF ↦ hF hyF
      _ = ∑' i : ℕ, ∑ y ∈ F, if shell i = k then
            (closedBall (x i) (r i)).indicator (fun _ ↦ w i) y else 0 := hswap F
      _ ≤ ∑' i : ℕ, if shell i = k then w i else 0 := by
          refine tsum_le_tsum fun i ↦ ?_
          by_cases hsi : shell i = k
          · simp only [hsi, ↓reduceIte]
            exact hdisj_ball i hsi
          · simp [hsi]
    calc (F.card : ℝ≥0∞) * thr k * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s))
        ≤ (∑' i : ℕ, if shell i = k then w i else 0) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)) := by gcongr
      _ = ∑' i : ℕ, (if shell i = k then w i else 0) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)) := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 := by
          refine tsum_le_tsum fun i ↦ ?_
          by_cases hsi : shell i = k
          · simp only [hsi, ↓reduceIte]
            gcongr
            have hr_gt : (1 / 2 : ℝ) ^ (k + 1) < r i := hsi ▸ (hshell_spec i).1
            calc (1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)
                = ((1 / 2 : ℝ) ^ (k + 1)) ^ s := by
                    rw [← Real.rpow_natCast (1 / 2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num)]
              _ ≤ r i ^ s := Real.rpow_le_rpow (by positivity) hr_gt.le hs
          · simp [hsi]
  have hshell_bound : ∀ k : ℕ, ∃ S : Finset X,
      (Ek k ⊆ ⋃ y ∈ S, closedBall y (ρ k : ℝ)) ∧
      (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ k : ℝ)) ^ t ≤
        C_enn * ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 := by
    intro k
    have hpack_ne_top : packingNumber (ρ k) (Ek k) ≠ ⊤ := by
      by_contra htop
      let a_k : ℝ≥0∞ := thr k * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s))
      have ha_pos : 0 < a_k :=
        ENNReal.mul_pos (hthr_pos k).ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt ha_pos.ne' (ENNReal.one_ne_top)
      have hlt_pack : (N : ℕ∞) < packingNumber (ρ k) (Ek k) := htop ▸ ENat.natCast_lt_top N
      simp only [packingNumber, lt_iSup_iff, exists_prop] at hlt_pack
      rcases hlt_pack with ⟨D, hDE, hDsep, hDcard⟩
      have hex_sub : ∃ F₀ : Finset X, (F₀ : Set X) ⊆ D ∧ F₀.card = N := by
        by_cases hDfin : D.Finite
        · rw [← hDfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hDcard
          obtain ⟨F₀, hF₀sub, hF₀card⟩ :=
            Finset.exists_subset_card_eq (Nat.le_of_lt (Nat.cast_lt.mp hDcard))
          exact ⟨F₀, (Finset.coe_subset.mpr hF₀sub).trans hDfin.coe_toFinset.subset, hF₀card⟩
        · exact (Set.Infinite.exists_subset_card_eq hDfin N)
      obtain ⟨F₀, hF₀D, hF₀card⟩ := hex_sub
      have hbd := hfin_bound k F₀ (hF₀D.trans hDE) (hDsep.mono hF₀D)
      have hle_sum : (∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0) ≤ η :=
        (tsum_le_tsum fun i ↦ by split_ifs <;> simp).trans hsum.le
      have hle1 : (1 : ℝ≥0∞) < 1 := calc
        (1 : ℝ≥0∞) < (N : ℝ≥0∞) * a_k := hN
        _ = (F₀.card : ℝ≥0∞) * thr k * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)) := by
            rw [hF₀card, mul_assoc]
        _ ≤ η := hbd.trans hle_sum
        _ ≤ 1 := hη1
      exact lt_irrefl _ hle1
    let Sk := maximalSeparatedSet (ρ k) (Ek k)
    have hSk_sub : Sk ⊆ Ek k := maximalSeparatedSet_subset
    have hSk_sep : IsSeparated (ρ k) Sk := isSeparated_maximalSeparatedSet
    have hSk_fin : Sk.Finite :=
      Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hpack_ne_top ▸ hpack_ne_top)
    have hSk_cov : IsCover (ρ k) (Ek k) Sk := isCover_maximalSeparatedSet hpack_ne_top
    refine ⟨hSk_fin.toFinset, fun z hz ↦ ?_, ?_⟩
    · obtain ⟨y, hySk, hyz⟩ := hSk_cov hz
      refine mem_iUnion₂.mpr ⟨y, hSk_fin.mem_toFinset.mpr hySk, mem_closedBall.mpr ?_⟩
      simpa [edist_dist] using hyz
    · have hbd := hfin_bound k hSk_fin.toFinset
        (by simpa using hSk_sub) (by simpa using hSk_sep)
      have hfactor : ENNReal.ofReal (2 * (ρ k : ℝ)) ^ t ≤
          C_enn * (thr k * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s))) := by
        have hpos_pow : 0 < (1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s) := by positivity
        have hpos_thr : 0 < (1 : ℝ) / (2 * (k + 1) * (k + 2)) := by positivity
        have hpos_rad : 0 < 2 * (2 * (1 / 2 : ℝ) ^ k) := by positivity
        have hρk_eq : (ρ k : ℝ) = 2 * (1 / 2 : ℝ) ^ k := rfl
        dsimp [C_enn, thr]
        rw [hρk_eq, ENNReal.ofReal_rpow_of_pos hpos_rad,
          ← ENNReal.ofReal_mul hpos_thr.le, ← ENNReal.ofReal_mul hC_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h22 : ((2 : ℝ) ^ (2 : ℕ)) ^ t = (2 : ℝ) ^ (2 * t) := by
          rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
        have hpow_eq : (2 * (2 * (1 / 2 : ℝ) ^ k)) ^ t =
            (2 : ℝ) ^ (2 * t) * ((1 / 2 : ℝ) ^ t) ^ k := by
          rw [show (2 : ℝ) * (2 * (1 / 2 : ℝ) ^ k) = (2 : ℝ) ^ (2 : ℕ) * (1 / 2 : ℝ) ^ k by ring,
            Real.mul_rpow (by positivity) (by positivity), h22,
            ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            mul_comm (k : ℝ) t, Real.rpow_mul (by norm_num) t (k : ℝ), Real.rpow_natCast]
        have hhalf_s : (1 / 2 : ℝ) ^ s = (2 : ℝ) ^ (-s) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        have hpow_s_eq : (1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s) =
            (2 : ℝ) ^ (-s) * ((1 / 2 : ℝ) ^ s) ^ k := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            Real.rpow_add (by norm_num), mul_comm (k : ℝ) s,
            Real.rpow_mul (by norm_num) s (k : ℝ), Real.rpow_natCast, hhalf_s, mul_comm]
        have hdiv_pow : ((1 / 2 : ℝ) ^ t) ^ k / ((1 / 2 : ℝ) ^ s) ^ k =
            ((1 / 2 : ℝ) ^ (t - s)) ^ k := by
          rw [← div_pow, ← Real.rpow_sub (by norm_num)]
        have h2sub : (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (-s) = (2 : ℝ) ^ (2 * t + s) := by
          rw [← Real.rpow_sub (by norm_num), sub_neg_eq_add]
        have hprod_pos : 0 < ((1 : ℝ) / (2 * (k + 1) * (k + 2))) *
            (1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s) := mul_pos hpos_thr hpos_pow
        rw [← div_le_iff₀ hprod_pos]
        have hident : (2 * (2 * (1 / 2 : ℝ) ^ k)) ^ t /
              (((1 : ℝ) / (2 * (k + 1) * (k + 2))) * (1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)) =
            (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (2 : ℝ) ^ (2 * t + s) *
              ((1 / 2 : ℝ) ^ (t - s)) ^ k := by
          calc (2 * (2 * (1 / 2 : ℝ) ^ k)) ^ t /
                (((1 : ℝ) / (2 * (k + 1) * (k + 2))) * (1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s))
              = (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
                  ((2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (-s)) *
                  (((1 / 2 : ℝ) ^ t) ^ k / ((1 / 2 : ℝ) ^ s) ^ k) := by
                  rw [hpow_eq, hpow_s_eq]
                  simp only [inv_inv, div_eq_mul_inv, mul_inv]
                  ring
            _ = (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * (2 : ℝ) ^ (2 * t + s) *
                  ((1 / 2 : ℝ) ^ (t - s)) ^ k := by
                  rw [h2sub, hdiv_pow]
        exact hident ▸ hC_bd k
      calc (hSk_fin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ k : ℝ)) ^ t
          ≤ (hSk_fin.toFinset.card : ℝ≥0∞) *
              (C_enn * (thr k * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s)))) := by gcongr
        _ = C_enn * ((hSk_fin.toFinset.card : ℝ≥0∞) * thr k *
              ENNReal.ofReal ((1 / 2 : ℝ) ^ ((k + 1 : ℕ) * s))) := by ring
        _ ≤ C_enn * ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 := by
              gcongr
  choose S hS_cov hS_sum using hshell_bound
  refine ⟨S, hS_cov, ?_⟩
  have hcomm : (∑' k : ℕ, ∑' i : ℕ,
      if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0) =
      ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) := by
    rw [tsum_comm]
    refine tsum_congr fun i ↦ ?_
    rw [tsum_eq_single (shell i) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm]
    simp
  have hsplit : (∑' k : ℕ, ∑' i : ℕ,
      if shell i = k + m₀ then w i * ENNReal.ofReal (r i ^ s) else 0) ≤
      ∑' k : ℕ, ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 :=
    tsum_comp_le_tsum_of_injective (add_left_injective m₀)
      fun k ↦ ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0
  calc (∑' k : ℕ, ((S (k + m₀)).card : ℝ≥0∞) *
          ENNReal.ofReal (2 * (2 * (1 / 2 : ℝ) ^ (k + m₀))) ^ t)
      ≤ ∑' k : ℕ, C_enn *
          ∑' i : ℕ, if shell i = k + m₀ then w i * ENNReal.ofReal (r i ^ s) else 0 :=
          tsum_le_tsum fun k ↦ hS_sum (k + m₀)
    _ = C_enn * ∑' k : ℕ,
          ∑' i : ℕ, if shell i = k + m₀ then w i * ENNReal.ofReal (r i ^ s) else 0 :=
          ENNReal.tsum_mul_left
    _ ≤ C_enn * ∑' k : ℕ,
          ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 := by gcongr
    _ = C_enn * ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) := by rw [hcomm]
    _ ≤ C_enn * η := by gcongr

private lemma subset_iUnion_dyadicShell
    {s : ℝ} (hs : 0 ≤ s) (m₀ : ℕ) {E : Set X}
    (w : ℕ → ℝ≥0∞) (x : ℕ → X) (r : ℕ → ℝ)
    (shell : ℕ → ℕ)
    (hshell_spec : ∀ i, (1 / 2 : ℝ) ^ (shell i + 1) < r i ∧ r i ≤ (1 / 2 : ℝ) ^ (shell i))
    (hcov : ∀ z ∈ E, 1 ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z)
    (hsum : (∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s)) ≤
      (1 / 4 : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ ((m₀ : ℝ) * s))) :
    E ⊆ ⋃ k : ℕ, {z : X | ENNReal.ofReal ((1 : ℝ) / (2 * ((k + m₀) + 1) * ((k + m₀) + 2))) ≤
      ∑' i : ℕ, if shell i = k + m₀ then
        (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0} := by
  classical
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ ((m₀ : ℝ) * s))
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by positivity)
  have hc₀_ne_top : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  let thr : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 : ℝ) / (2 * (k + 1) * (k + 2)))
  intro z hz
  by_contra hz_not
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hz_not
  have hlt_thr : ∀ k ≥ m₀,
      (∑' i : ℕ, if shell i = k then
        (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) < thr k := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hj := hz_not j
    dsimp [thr]
    push_cast
    exact hj
  have hlow_part : (∑ k ∈ Finset.range m₀,
      ∑' i : ℕ, if shell i = k then
        (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) ≤ 1 / 4 := by
    have hterm : ∀ k ∈ Finset.range m₀,
        (∑' i : ℕ, if shell i = k then
          (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) * c₀ ≤
          ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 := by
      intro k hk
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun i ↦ ?_
      by_cases hsi : shell i = k
      · simp only [hsi, ↓reduceIte]
        by_cases hzb : z ∈ closedBall (x i) (r i)
        · rw [Set.indicator_of_mem hzb]
          gcongr
          have hkm : k + 1 ≤ m₀ := Finset.mem_range.mp hk
          have hr_gt : (1 / 2 : ℝ) ^ m₀ < r i := lt_of_le_of_lt
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm) (hsi ▸ (hshell_spec i).1)
          dsimp [c₀]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 / 2 : ℝ) ^ ((m₀ : ℝ) * s)
              = ((1 / 2 : ℝ) ^ m₀) ^ s := by
                  rw [← Real.rpow_natCast (1 / 2 : ℝ) m₀, ← Real.rpow_mul (by norm_num)]
            _ ≤ r i ^ s := Real.rpow_le_rpow (by positivity) hr_gt.le hs
        · simp [hzb]
      · simp [hsi]
    have hcomm_ws : (∑' k : ℕ, ∑' i : ℕ,
        if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0) =
        ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) := by
      rw [tsum_comm]
      refine tsum_congr fun i ↦ ?_
      rw [tsum_eq_single (shell i) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm]
      simp
    have hsum_low : (∑ k ∈ Finset.range m₀,
        ∑' i : ℕ, if shell i = k then
          (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) * c₀ ≤
          (1 / 4 : ℝ≥0∞) * c₀ := calc
      (∑ k ∈ Finset.range m₀,
          ∑' i : ℕ, if shell i = k then
            (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) * c₀
          = ∑ k ∈ Finset.range m₀,
              (∑' i : ℕ, if shell i = k then
                (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) * c₀ :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range m₀,
            ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' k : ℕ,
            ∑' i : ℕ, if shell i = k then w i * ENNReal.ofReal (r i ^ s) else 0 :=
          sum_le_tsum (Finset.range m₀)
      _ = ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ s) := hcomm_ws
      _ ≤ (1 / 4 : ℝ≥0∞) * c₀ := hsum
    exact (ENNReal.mul_le_mul_iff_left hc₀_pos.ne' hc₀_ne_top).mp hsum_low
  have hhigh_part : (∑' k : ℕ,
      ∑' i : ℕ, if shell i = k + m₀ then
        (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0) ≤
        1 / 2 := by
    have hle_sum : (∑' k : ℕ, thr (k + m₀)) ≤ ∑' k : ℕ, thr k :=
      tsum_comp_le_tsum_of_injective (add_left_injective m₀) thr
    calc (∑' k : ℕ,
            ∑' i : ℕ, if shell i = k + m₀ then
              (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0)
        ≤ ∑' k : ℕ, thr (k + m₀) :=
            tsum_le_tsum fun k ↦ (hlt_thr (k + m₀) (Nat.le_add_left m₀ k)).le
      _ ≤ ∑' k : ℕ, thr k := hle_sum
      _ ≤ 1 / 2 := tsum_shellThreshold_le
  have htotal :
      (∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z) ≤ 3 / 4 := by
    let h : ℕ → ℝ≥0∞ := fun k ↦
      ∑' i : ℕ, if shell i = k then (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z else 0
    have hcomm_z : (∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z) =
        ∑' k : ℕ, h k := by
      dsimp [h]
      rw [tsum_comm]
      refine tsum_congr fun i ↦ ?_
      rw [tsum_eq_single (shell i) fun k hk ↦
        ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hk.symm]
      simp
    rw [hcomm_z, enreal_sum_add_tsum_nat_add h m₀]
    calc (∑ k ∈ Finset.range m₀, h k) + ∑' k : ℕ, h (k + m₀)
        ≤ 1 / 4 + 1 / 2 := add_le_add hlow_part hhigh_part
      _ = 3 / 4 := by
          rw [← ENNReal.toReal_eq_toReal_iff'
            (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
              ENNReal.div_ne_top (by norm_num) (by norm_num)⟩)
            (ENNReal.div_ne_top (by norm_num) (by norm_num)),
            ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
              (ENNReal.div_ne_top (by norm_num) (by norm_num))]
          simp; norm_num
  have h1_le := (hcov z hz).trans htotal
  have h1_lt : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
      ENNReal.one_ne_top]
    simp; norm_num
  exact h1_lt.not_ge h1_le

/-- **Dyadic-Shell Comparison Theorem**: if $0 \le s < t$ and $\mathcal{H}^s_w(E) = 0$, then the
$t$-dimensional Hausdorff measure satisfies $\mathcal{H}^t(E) = 0$. -/
theorem hausdorffMeasure_eq_zero_of_weightedHausdorffContent_eq_zero
    [MeasurableSpace X] [BorelSpace X] {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {E : Set X} (hE : weightedHausdorffContent s E = 0) :
    μH[t] E = 0 := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact measure_empty
  refine le_antisymm
    (TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_)
    zero_le
  obtain ⟨m₀, hm₀⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually
      (gt_mem_nhds (half_pos hδ)) |>.exists
  have hm₀_le : 2 * (1 / 2 : ℝ) ^ m₀ ≤ δ := by linarith
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_const_shell_decay hst
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ ((m₀ : ℝ) * s))
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by positivity)
  let C_enn : ℝ≥0∞ := ENNReal.ofReal C
  have hC_enn_pos : 0 < C_enn := ENNReal.ofReal_pos.mpr hC_pos
  have hC_enn_ne_top : C_enn ≠ ⊤ := ENNReal.ofReal_ne_top
  let η : ℝ≥0∞ := min ((1 / 4 : ℝ≥0∞) * c₀) (min (ε / C_enn) 1)
  have hη_pos : 0 < η := lt_min (ENNReal.mul_pos (by norm_num) hc₀_pos.ne')
    (lt_min (ENNReal.div_pos hε.ne' hC_enn_ne_top) zero_lt_one)
  obtain ⟨w, x, r, hr, hcov, hsum⟩ :=
    exists_cover_of_weightedHausdorffContent_lt hE_ne (hE ▸ hη_pos)
  choose shell hshell_spec using fun i ↦ exists_shell_index (hr i).1 (hr i).2
  have hE_sub_union := subset_iUnion_dyadicShell hs m₀ w x r shell hshell_spec hcov
    (hsum.le.trans (min_le_left _ _))
  obtain ⟨S, hS_cov, hS_sum⟩ := exists_shell_cover_of_weighted_lt hs hst hC_pos hC_bd m₀
    w x r shell hshell_spec ((min_le_right _ _).trans (min_le_right _ _)) hsum
  refine ⟨Σ k : ℕ, (S (k + m₀) : Type _), inferInstance,
    fun p ↦ p.2.1, fun p ↦ 2 * (1 / 2 : ℝ) ^ (p.1 + m₀), fun p ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have hle_m : (1 / 2 : ℝ) ^ (p.1 + m₀) ≤ (1 / 2 : ℝ) ^ m₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m₀ p.1)
    linarith
  · rcases mem_iUnion.mp (hE_sub_union hz) with ⟨k, hzk⟩
    rw [← Nat.cast_add] at hzk
    rcases mem_iUnion₂.mp (hS_cov (k + m₀) hzk) with ⟨y, hyS, hyz⟩
    exact mem_iUnion.mpr ⟨⟨k, ⟨y, hyS⟩⟩, hyz⟩
  · calc (∑' p : Σ k : ℕ, (S (k + m₀) : Type _),
            ENNReal.ofReal (2 * (2 * (1 / 2 : ℝ) ^ (p.1 + m₀))) ^ t)
        = ∑' k : ℕ, ∑' _ : (S (k + m₀) : Type _),
            ENNReal.ofReal (2 * (2 * (1 / 2 : ℝ) ^ (k + m₀))) ^ t :=
            tsum_sigma' fun p : Σ k : ℕ, (S (k + m₀) : Type _) ↦
              ENNReal.ofReal (2 * (2 * (1 / 2 : ℝ) ^ (p.1 + m₀))) ^ t
      _ = ∑' k : ℕ, ((S (k + m₀)).card : ℝ≥0∞) *
            ENNReal.ofReal (2 * (2 * (1 / 2 : ℝ) ^ (k + m₀))) ^ t := by
            refine tsum_congr fun k ↦ ?_
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ C_enn * η := hS_sum
      _ ≤ C_enn * (ε / C_enn) :=
            mul_le_mul_right ((min_le_right _ _).trans (min_le_left _ _)) _
      _ = ε := ENNReal.mul_div_cancel hC_enn_pos.ne' hC_enn_ne_top
      _ ≤ 0 + ε := by rw [zero_add]

private lemma dimH_le_of_weightedHausdorffContent_eq_zero_borel
    [MeasurableSpace X] [BorelSpace X] {s : ℝ≥0}
    {E : Set X} (hE : weightedHausdorffContent (s : ℝ) E = 0) :
    dimH E ≤ s := by
  refine le_of_forall_gt_imp_ge_of_dense fun B hB ↦ ?_
  rcases eq_or_ne B ⊤ with rfl | hBtop
  · exact le_top
  obtain ⟨d, hsd, hdB⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hB
  have hzero : μH[(d : ℝ)] E = 0 :=
    hausdorffMeasure_eq_zero_of_weightedHausdorffContent_eq_zero
      s.coe_nonneg (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hsd)) hE
  have hne_top : μH[(d : ℝ)] E ≠ ⊤ := by rw [hzero]; exact ENNReal.zero_ne_top
  exact (dimH_le_of_hausdorffMeasure_ne_top hne_top).trans hdB.le

/-- Vanishing $s$-dimensional weighted Hausdorff content ($s \ge 0$) forces
$\dim_{\mathrm{H}}(E) \le s$. -/
theorem dimH_le_of_weightedHausdorffContent_eq_zero {s : ℝ≥0} {E : Set X}
    (hE : weightedHausdorffContent (s : ℝ) E = 0) :
    dimH E ≤ s := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact dimH_le_of_weightedHausdorffContent_eq_zero_borel hE

/-- Contrapositive of `MeasureTheory.dimH_le_of_weightedHausdorffContent_eq_zero`: any $s \ge 0$
strictly below $\dim_{\mathrm{H}}(E)$ has strictly positive $s$-dimensional weighted Hausdorff
content. -/
theorem weightedHausdorffContent_ne_zero_of_lt_dimH {s : ℝ≥0} {E : Set X}
    (hs : (s : ℝ≥0∞) < dimH E) :
    weightedHausdorffContent (s : ℝ) E ≠ 0 :=
  fun hzero ↦ hs.not_ge (dimH_le_of_weightedHausdorffContent_eq_zero hzero)

end DyadicShellComparison

/-! ### Weighted Content Product Inequality -/

section ProductInequality

/-- **Weighted Content Product Inequality**: for all subsets $E \subseteq X$ and $F \subseteq Y$
of metric spaces and all $s, u \in \mathbb{R}$,
$\mathcal{H}^s_w(E) \, \mathcal{H}^u_w(F) \le \mathcal{H}^{s + u}_w(E \times F)$. -/
theorem weightedHausdorffContent_prod_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (s u : ℝ) (E : Set X) (F : Set Y) :
    weightedHausdorffContent s E * weightedHausdorffContent u F ≤
      weightedHausdorffContent (s + u) (E ×ˢ F) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  have hEF : (E ×ˢ F).Nonempty := hE.prod hF
  refine le_of_forall_gt_imp_ge_of_dense fun B hB ↦ ?_
  obtain ⟨w, p, r, hr, hcov, hsum⟩ := exists_cover_of_weightedHausdorffContent_lt hEF hB
  have hmul_c : ∀ c : ℝ≥0, 0 < c → (c : ℝ≥0∞) ≤ weightedHausdorffContent u F →
      weightedHausdorffContent s E * (c : ℝ≥0∞) ≤ B := by
    intro c hc_pos hc_le
    have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
    have hc_ne_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hslice : ∀ x ∈ E, (c : ℝ≥0∞) ≤
        ∑' i : ℕ, (closedBall (p i).1 (r i)).indicator
          (fun _ ↦ w i * ENNReal.ofReal (r i ^ u)) x := by
      intro x hx
      refine hc_le.trans ((weightedHausdorffContent_le_of_cover
        (fun i ↦ (closedBall (p i).1 (r i)).indicator (fun _ ↦ w i) x)
        (fun i ↦ (p i).2) r hr fun y hy ↦ ?_).trans_eq ?_)
      · refine (hcov (x, y) ⟨hx, hy⟩).trans_eq (tsum_congr fun i ↦ ?_)
        have hmem_iff : (x, y) ∈ closedBall (p i) (r i) ↔
            x ∈ closedBall (p i).1 (r i) ∧ y ∈ closedBall (p i).2 (r i) := by
          simp only [mem_closedBall, Prod.dist_eq, max_le_iff]
        by_cases hxi : x ∈ closedBall (p i).1 (r i) <;>
          by_cases hyi : y ∈ closedBall (p i).2 (r i)
        · rw [Set.indicator_of_mem (hmem_iff.mpr ⟨hxi, hyi⟩),
            Set.indicator_of_mem hyi, Set.indicator_of_mem hxi]
        · rw [Set.indicator_of_notMem (fun h ↦ hyi (hmem_iff.mp h).2),
            Set.indicator_of_notMem hyi]
        · rw [Set.indicator_of_notMem (fun h ↦ hxi (hmem_iff.mp h).1),
            Set.indicator_of_mem hyi, Set.indicator_of_notMem hxi]
        · rw [Set.indicator_of_notMem (fun h ↦ hxi (hmem_iff.mp h).1),
            Set.indicator_of_notMem hyi]
      · refine tsum_congr fun i ↦ ?_
        by_cases hxi : x ∈ closedBall (p i).1 (r i)
        · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi]
        · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi, zero_mul]
    let w' : ℕ → ℝ≥0∞ := fun i ↦ (w i * ENNReal.ofReal (r i ^ u)) / (c : ℝ≥0∞)
    have hcov' : ∀ x ∈ E,
        1 ≤ ∑' i : ℕ, (closedBall (p i).1 (r i)).indicator (fun _ ↦ w' i) x := by
      intro x hx
      calc (1 : ℝ≥0∞)
          = (c : ℝ≥0∞) / (c : ℝ≥0∞) := (ENNReal.div_self hc_ne0 hc_ne_top).symm
        _ ≤ (∑' i : ℕ, (closedBall (p i).1 (r i)).indicator
              (fun _ ↦ w i * ENNReal.ofReal (r i ^ u)) x) / (c : ℝ≥0∞) :=
            ENNReal.div_le_div_right (hslice x hx) _
        _ = ∑' i : ℕ, ((closedBall (p i).1 (r i)).indicator
              (fun _ ↦ w i * ENNReal.ofReal (r i ^ u)) x) / (c : ℝ≥0∞) := by
            simp_rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
        _ = ∑' i : ℕ, (closedBall (p i).1 (r i)).indicator (fun _ ↦ w' i) x := by
            refine tsum_congr fun i ↦ ?_
            by_cases hxi : x ∈ closedBall (p i).1 (r i)
            · rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi]
            · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi, ENNReal.zero_div]
    have hE_le : weightedHausdorffContent s E ≤
        (∑' i : ℕ, w i * ENNReal.ofReal (r i ^ (s + u))) / (c : ℝ≥0∞) := by
      calc weightedHausdorffContent s E
          ≤ ∑' i : ℕ, w' i * ENNReal.ofReal (r i ^ s) :=
              weightedHausdorffContent_le_of_cover w' (fun i ↦ (p i).1) r hr hcov'
        _ = ∑' i : ℕ, (c : ℝ≥0∞)⁻¹ * (w i * ENNReal.ofReal (r i ^ (s + u))) := by
              refine tsum_congr fun i ↦ ?_
              have hri_pos : 0 < r i := (hr i).1
              rw [Real.rpow_add hri_pos,
                ENNReal.ofReal_mul (Real.rpow_nonneg hri_pos.le s)]
              dsimp [w']
              rw [ENNReal.div_eq_inv_mul]
              ring
        _ = (∑' i : ℕ, w i * ENNReal.ofReal (r i ^ (s + u))) / (c : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_left, ENNReal.div_eq_inv_mul]
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl hc_ne_top)]
    exact hE_le.trans (ENNReal.div_le_div_right hsum.le _)
  set M := weightedHausdorffContent u F
  rcases eq_or_ne M 0 with hM0 | hM0
  · simp [hM0]
  rcases eq_or_ne M ⊤ with hMtop | hMtop
  · have htop_eq : (⊤ : ℝ≥0∞) = ⨆ c : ℝ≥0, (c : ℝ≥0∞) :=
      (ENNReal.iSup_coe_eq_top.mpr
        (not_bddAbove_iff.mpr fun x ↦ ⟨x + 1, Set.mem_range_self _, lt_add_one x⟩)).symm
    rw [hMtop, htop_eq, ENNReal.mul_iSup]
    refine iSup_le fun c ↦ ?_
    rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc
    · have hc_eq : c = 0 := NNReal.coe_eq_zero.mp hc0.symm
      subst hc_eq
      simp
    · exact hmul_c c hc (hMtop ▸ le_top)
  · have hc_pos : 0 < M.toNNReal := ENNReal.toNNReal_pos hM0 hMtop
    have hc_eq : (M.toNNReal : ℝ≥0∞) = M := ENNReal.coe_toNNReal hMtop
    rw [← hc_eq]
    exact hmul_c M.toNNReal hc_pos hc_eq.le

end ProductInequality

/-! ### Positive and Vanishing Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Positive witness: on $[0, 1] \subseteq \mathbb{R}$,
$\frac{1}{2} \le \mathcal{H}^1_w([0, 1]) \le 1$. -/
theorem one_half_le_weightedHausdorffContent_Icc_zero_one :
    (1 / 2 : ℝ≥0∞) ≤ weightedHausdorffContent 1 (Icc (0 : ℝ) 1) ∧
      weightedHausdorffContent 1 (Icc (0 : ℝ) 1) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [weightedHausdorffContent_eq_iInf_of_nonempty ⟨0, left_mem_Icc.mpr zero_le_one⟩]
    refine le_iInf fun w ↦ le_iInf fun x ↦ le_iInf fun r ↦ le_iInf fun hr ↦
      le_iInf fun hcov ↦ ?_
    have hint : (1 : ℝ≥0∞) ≤ 2 * ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ (1 : ℝ)) := calc
      (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
      _ = ∫⁻ _ in Icc (0 : ℝ) 1, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ z in Icc (0 : ℝ) 1,
            ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z :=
          setLIntegral_mono' measurableSet_Icc hcov
      _ = ∑' i : ℕ, ∫⁻ z in Icc (0 : ℝ) 1,
            (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z :=
          lintegral_tsum fun i ↦ Measurable.aemeasurable
            (measurable_const.indicator measurableSet_closedBall)
      _ ≤ ∑' i : ℕ, w i * ENNReal.ofReal (2 * r i) := by
          refine tsum_le_tsum fun i ↦ ?_
          rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
            Measure.restrict_restrict measurableSet_closedBall, Measure.restrict_apply_univ]
          gcongr
          calc volume (closedBall (x i) (r i) ∩ Icc (0 : ℝ) 1)
              ≤ volume (closedBall (x i) (r i)) := measure_mono inter_subset_left
            _ = ENNReal.ofReal (2 * r i) := Real.volume_closedBall (x i) (r i)
      _ = 2 * ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ (1 : ℝ)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i ↦ ?_
          rw [Real.rpow_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
    calc (1 / 2 : ℝ≥0∞)
        = (1 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by rw [one_mul, one_div]
      _ ≤ ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ (1 : ℝ)) := by
          rw [ENNReal.mul_inv_le_iff (by norm_num) (by norm_num), mul_comm]
          exact hint
  · calc weightedHausdorffContent 1 (Icc (0 : ℝ) 1)
        ≤ μH[1] (Icc (0 : ℝ) 1) := weightedHausdorffContent_le_hausdorffMeasure zero_le_one _
      _ = 1 := by simp

/-- Vanishing witness: for every $s > 0$, any singleton $\{x\} \subseteq X$ satisfies
$\mathcal{H}^s_w(\{x\}) = 0$. -/
theorem weightedHausdorffContent_singleton_eq_zero {X : Type*} [MetricSpace X]
    {s : ℝ} (hs : 0 < s) (x : X) :
    weightedHausdorffContent s ({x} : Set X) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hs.ne'] using
        ((Real.continuous_rpow_const hs.le).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  obtain ⟨r, hr_lt, hr_pos, hr_le⟩ :=
    ((hlim.eventually (eventually_lt_nhds (ENNReal.coe_pos.mpr hε))).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  let w : ℕ → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 0
  refine (weightedHausdorffContent_le_of_cover w (fun _ ↦ x) (fun _ ↦ r)
    (fun _ ↦ ⟨hr_pos, hr_le.le⟩) fun z hz ↦ ?_).trans ?_
  · rw [mem_singleton_iff.mp hz]
    calc (1 : ℝ≥0∞)
        = (closedBall x r).indicator (fun _ ↦ w 0) x := by
            rw [Set.indicator_of_mem (mem_closedBall_self hr_pos.le)]
            simp [w]
      _ ≤ ∑' i : ℕ, (closedBall x r).indicator (fun _ ↦ w i) x :=
          le_tsum (fun i ↦ (closedBall x r).indicator (fun _ ↦ w i) x) 0
  · rw [tsum_eq_single 0 fun i hi ↦ by simp [w, hi]]
    simp only [w, ↓reduceIte, one_mul, zero_add]
    exact hr_lt.le

end Witnesses

end MeasureTheory
