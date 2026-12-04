module

public import PaperLib.Topology.MetricSpace.LowerDimension

import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Intermediate Dimension Profile Class and Larman's Inequality

This module establishes three foundational pillars underlying the theory of intermediate dimensions
and their attainable dimension profiles:

1. **Local lower-scaling Frostman covering sum bounds**: Whenever $s' = 0$ on a nonempty subset
   $F \subseteq X$ of a pseudometric space, or $0 < s'$ and
   $\mathrm{ofReal}(s') < \dim_{\mathrm{L}}(F)$, there exists a uniform constant
   $c_{\mathrm{L}} > 0$ such that for every $x \in F$, every local radius $\eta \in (0, 1)$, every
   cutoff $r_{\min} \in (0, \eta]$, and every finite cover $\mathcal{U}$ of $F \cap B(x, \eta)$ by
   sets of extended diameter at most $\eta$,
   $$c_{\mathrm{L}} \le \sum_{u \in \mathcal{U}}
     \left(\frac{\max(\mathrm{diam}(u), r_{\min})}{\eta}\right)^{s'}.$$
2. **Larman's compact lower-dimension inequality**: Every compact subset $K \subseteq X$ of a metric
   space satisfies $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$, proved via separated packing
   trees and strictly nested self-similar Hausdorff dimension lower bounds.
3. **Banaji--Rutar profile class $\mathcal{H}(\lambda, \alpha)$ and two-scale Möbius equivalence**:
   Formalizes `Metric.banajiRutarBound`, `Metric.IsIntermediateDimProfile`, and
   `Metric.intermediateDimProfileSet`, proving the equivalence between the upper right Dini
   differential inequality
   $$\limsup_{\varepsilon \to 0^+} \frac{h(\theta + \varepsilon) - h(\theta)}{\varepsilon}
     \le \frac{(h(\theta) - \lambda)(\alpha - h(\theta))}{(\alpha - \lambda)\theta}$$
   on $(0, 1)$ (together with continuity on $(0, 1]$) and the two-scale Möbius bounds across all
   $0 < \theta \le \varphi \le 1$, alongside constant, extremal Möbius, and negative linear
   witnesses.

## Main declarations

- `Metric.local_cover_rpow_sum_zero_ge_one`, `Metric.exists_local_cover_rpow_sum_ge_of_zero`,
  `Metric.HasLowerDimScaling.exists_local_cover_rpow_sum_ge`,
  `Metric.exists_local_cover_rpow_sum_ge_of_pos_lt_lowerDim`,
  `Metric.exists_local_cover_rpow_sum_ge_of_lt_lowerDim`: local multi-scale Frostman covering sum
  lower bounds from lower scaling and $\dim_{\mathrm{L}}(F)$.
- `Metric.HasLowerDimScaling.le_dimH_of_isCompact`, `IsCompact.lowerDim_le_dimH`: Larman's
  inequality $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$ on compact metric sets.
- `Metric.banajiRutarBound`, `Metric.banajiRutarBound_def`, `Metric.banajiRutarBound_den_pos`,
  `Metric.banajiRutarBound_mem_Icc`, `Metric.banajiRutarBound_le_iff_le_banajiRutarBound`,
  `Metric.banajiRutarBound_mono_value`, `Metric.banajiRutarBound_mono_theta`,
  `Metric.banajiRutarBound_anti_phi`, `Metric.banajiRutarBound_trans`: two-scale Banaji--Rutar
  Möbius bound and its order, boundary, inversion, and flow-composition laws.
- `Metric.IsIntermediateDimProfile`, `Metric.intermediateDimProfileSet`,
  `Metric.isIntermediateDimProfile_self_iff`,
  `Metric.isIntermediateDimProfile_iff_banajiRutarBound`,
  `Metric.isIntermediateDimProfile_iff_upper_banajiRutarBound`,
  `Metric.IsIntermediateDimProfile.banajiRutarBound_le`,
  `Metric.IsIntermediateDimProfile.le_banajiRutarBound`,
  `Metric.IsIntermediateDimProfile.eq_lam_of_eq_lam`,
  `Metric.IsIntermediateDimProfile.eq_alpha_of_eq_alpha`: Banaji--Rutar profile class
  $\mathcal{H}(\lambda, \alpha)$, degenerate collapse, and exact two-scale Möbius equivalences.
- `Metric.isIntermediateDimProfile_const`, `Metric.isIntermediateDimProfile_const_iff`,
  `Metric.isIntermediateDimProfile_banajiRutarBound`,
  `Metric.isIntermediateDimProfile_moebius_witness`,
  `Metric.not_isIntermediateDimProfile_id`, `Metric.id_notMem_intermediateDimProfileSet`:
  positive and negative witnesses in $\mathcal{H}(\lambda, \alpha)$.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Local Lower-Scaling Frostman Covering Sum Bound -/

section LocalFrostmanBound

private lemma inv_rpow_mul_rpow_eq {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (x⁻¹) ^ a * x ^ b = (x⁻¹) ^ (a - b) := by
  have h1 : x ^ b = (x⁻¹) ^ (-b) := by
    rw [Real.rpow_neg (inv_nonneg.mpr hx.le), Real.inv_rpow hx.le, inv_inv]
  rw [h1, ← Real.rpow_add (inv_pos.mpr hx), sub_eq_add_neg]

private lemma exists_nnreal_lt_and_le_inv_rpow {δ : ℝ} (hδ : 0 < δ) {p : ℝ} (hp : 0 < p) (B : ℝ) :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ (ε₀ : ℝ) < δ ∧ B ≤ ((ε₀ : ℝ)⁻¹) ^ p := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually_gt_atTop B)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt δ⁻¹
  let n : ℕ := max (max N₁ N₂) 2
  have hn_pos : 0 < n := by omega
  let ε₀ : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hε₀_coe : (ε₀ : ℝ) = (n : ℝ)⁻¹ := NNReal.coe_inv (n : ℝ≥0)
  have hε₀_lt : (ε₀ : ℝ) < δ := by
    rw [hε₀_coe]
    exact (inv_lt_comm₀ hδ (by positivity)).mp
      (hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans (le_max_left _ 2)))
  have hpow : B ≤ ((ε₀ : ℝ)⁻¹) ^ p := by
    rw [hε₀_coe, inv_inv]
    exact (hN₁ n ((le_max_left N₁ N₂).trans (le_max_left _ 2))).le
  exact ⟨ε₀, inv_pos.mpr (Nat.cast_pos.mpr hn_pos), hε₀_lt, hpow⟩

variable {X : Type*} [PseudoMetricSpace X]

private lemma mul_lt_dist_of_isSeparated {ε ρ : ℝ≥0} {S : Set X}
    (hsep : IsSeparated (ε * ρ) S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    (ε : ℝ) * (ρ : ℝ) < dist x y := by
  have hed : ((ε : ℝ≥0∞) * (ρ : ℝ≥0∞)) < edist x y := hsep hx hy hne
  rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, edist_dist] at hed
  simpa [NNReal.coe_mul] using
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).mp hed

private lemma local_cover_rpow_sum_ge_ind {F : Set X} {c s₀ : ℝ≥0}
    (hF : HasLowerDimScaling c s₀ F) {s' : ℝ} (hs'0 : 0 < s') {ε₀ : ℝ≥0} (hε₀_pos : 0 < ε₀)
    (hε₀_half : (ε₀ : ℝ) < 1 / 2)
    (hgain : (1 : ℝ) ≤ (c : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ) * ((ε₀ : ℝ) / 8) ^ s') :
    ∀ (k : ℕ) {z : X}, z ∈ F → ∀ {ρ r_min : ℝ}, 0 < ρ → ρ < 1 → 0 < r_min →
      ((ε₀ : ℝ) / 8) ^ k * ρ ≤ r_min → ∀ {U : Finset (Set X)},
        F ∩ ball z ρ ⊆ ⋃ u ∈ U, u → (∀ u ∈ U, ediam u ≠ ⊤) →
        ((ε₀ : ℝ) / 8) ^ s' ≤ ∑ u ∈ U, (max (diam u) r_min / ρ) ^ s' := by
  classical
  let q : ℝ := (ε₀ : ℝ) / 8
  have hε₀_r : (0 : ℝ) < ε₀ := hε₀_pos
  have hq_pos : 0 < q := by positivity
  have hq_lt_16 : q < 1 / 16 := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by linarith
  intro k
  induction k with
  | zero =>
    intro z hz ρ r_min hρ0 _ hr0 hcut U hcov _
    simp only [pow_zero, one_mul] at hcut
    rcases mem_iUnion₂.mp (hcov ⟨hz, mem_ball_self hρ0⟩) with ⟨u₀, hu₀U, _⟩
    have hnonneg : ∀ u ∈ U, 0 ≤ (max (diam u) r_min / ρ) ^ s' := fun u _ ↦
      Real.rpow_nonneg (div_nonneg (hr0.le.trans (le_max_right _ _)) hρ0.le) s'
    have h1_pow : (1 : ℝ) ≤ (max (diam u₀) r_min / ρ) ^ s' := by
      simpa using Real.rpow_le_rpow zero_le_one
        ((one_le_div hρ0).mpr (hcut.trans (le_max_right _ _))) hs'0.le
    exact (Real.rpow_le_one hq_pos.le hq_lt1.le hs'0.le).trans
      (h1_pow.trans (Finset.single_le_sum hnonneg hu₀U))
  | succ k ih =>
    intro z hz ρ r_min hρ0 hρ1 hr0 hcut U hcov hfin
    have hnonneg : ∀ u ∈ U, 0 ≤ (max (diam u) r_min / ρ) ^ s' := fun u _ ↦
      Real.rpow_nonneg (div_nonneg (hr0.le.trans (le_max_right _ _)) hρ0.le) s'
    by_cases hbig : ∃ u₀ ∈ U, q * ρ ≤ diam u₀
    · rcases hbig with ⟨u₀, hu₀U, hdiam_ge⟩
      exact (Real.rpow_le_rpow hq_pos.le
        ((le_div_iff₀ hρ0).mpr (hdiam_ge.trans (le_max_left _ _))) hs'0.le).trans
        (Finset.single_le_sum hnonneg hu₀U)
    · push Not at hbig
      let ρ_half : ℝ≥0 := Real.toNNReal (ρ / 2)
      have hρ_coe : (ρ_half : ℝ) = ρ / 2 := Real.coe_toNNReal _ (by positivity)
      have hρ_pos : 0 < ρ_half := NNReal.coe_pos.mp (hρ_coe ▸ half_pos hρ0)
      have hρ_lt1 : ρ_half < 1 := by rw [← NNReal.coe_lt_coe, hρ_coe, NNReal.coe_one]; linarith
      have hε₀_lt1 : ε₀ < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; linarith
      obtain ⟨P, hP_sub, hP_sep, hP_card⟩ :=
        hF.exists_separated_subset hz hε₀_pos hε₀_lt1 hρ_pos hρ_lt1
      let Uy : X → Finset (Set X) := fun y ↦ U.filter fun u ↦ (u ∩ ball y (q * ρ)).Nonempty
      have hdisj : (P : Set X).PairwiseDisjoint Uy := by
        intro y₁ hy₁ y₂ hy₂ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        rcases (Finset.mem_filter.mp hu₁).2 with ⟨w₁, hw₁u, hw₁b⟩
        rcases (Finset.mem_filter.mp hu₂).2 with ⟨w₂, hw₂u, hw₂b⟩
        have huU : u ∈ U := (Finset.mem_filter.mp hu₁).1
        have hw_dist : dist w₁ w₂ ≤ diam u :=
          dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr (hfin u huU)) hw₁u hw₂u
        have hsep_dist := mul_lt_dist_of_isSeparated hP_sep hy₁ hy₂ hne
        rw [hρ_coe, show (ε₀ : ℝ) * (ρ / 2) = 4 * q * ρ by dsimp [q]; ring] at hsep_dist
        have hd₁ : dist y₁ w₁ < q * ρ := dist_comm w₁ y₁ ▸ mem_ball.mp hw₁b
        have hd₂ : dist w₂ y₂ < q * ρ := mem_ball.mp hw₂b
        have hqρ_pos : 0 < q * ρ := mul_pos hq_pos hρ0
        linarith [hbig u huU, dist_triangle4 y₁ w₁ w₂ y₂]
      have hy_sum : ∀ y ∈ P, q ^ s' * q ^ s' ≤ ∑ u ∈ Uy y, (max (diam u) r_min / ρ) ^ s' := by
        intro y hyP
        rcases hP_sub hyP with ⟨hyF, hy_ball⟩
        rw [hρ_coe, mem_ball] at hy_ball
        have hball_sub : ball y (q * ρ) ⊆ ball z ρ := fun w hw ↦ by
          rw [mem_ball] at hw ⊢
          have : q * ρ < ρ / 2 := by nlinarith
          linarith [dist_triangle w y z]
        have hcov_y : F ∩ ball y (q * ρ) ⊆ ⋃ u ∈ Uy y, u := fun w ⟨hwF, hwb⟩ ↦ by
          rcases mem_iUnion₂.mp (hcov ⟨hwF, hball_sub hwb⟩) with ⟨u, huU, hwu⟩
          exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨w, hwu, hwb⟩⟩, hwu⟩
        have hfin_y : ∀ u ∈ Uy y, ediam u ≠ ⊤ := fun u hu ↦ hfin u (Finset.mem_filter.mp hu).1
        have hcut_y : q ^ k * (q * ρ) ≤ r_min := by
          simpa [pow_succ, mul_assoc] using hcut
        have hih := ih hyF (mul_pos hq_pos hρ0) (by nlinarith) hr0 hcut_y hcov_y hfin_y
        have hterm_eq : ∀ u ∈ Uy y, (max (diam u) r_min / (q * ρ)) ^ s' =
            (max (diam u) r_min / ρ) ^ s' / q ^ s' := fun u _ ↦ by
          rw [div_mul_eq_div_div_swap,
            Real.div_rpow (div_nonneg (hr0.le.trans (le_max_right _ _)) hρ0.le) hq_pos.le]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div] at hih
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hq_pos s')).mp hih
      have hcard_real : (c : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ) ≤ (P.card : ℝ) := by
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hP_card
        simpa using hP_card
      have hP_gain : (1 : ℝ) ≤ (P.card : ℝ) * q ^ s' :=
        hgain.trans (mul_le_mul_of_nonneg_right hcard_real (Real.rpow_pos_of_pos hq_pos s').le)
      calc q ^ s'
          ≤ ((P.card : ℝ) * q ^ s') * q ^ s' := by
            nlinarith [Real.rpow_pos_of_pos hq_pos s']
        _ = ∑ _y ∈ P, (q ^ s' * q ^ s') := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ y ∈ P, ∑ u ∈ Uy y, (max (diam u) r_min / ρ) ^ s' := Finset.sum_le_sum hy_sum
        _ = ∑ u ∈ P.biUnion Uy, (max (diam u) r_min / ρ) ^ s' := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ u ∈ U, (max (diam u) r_min / ρ) ^ s' :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ U)
              fun u hu _ ↦ hnonneg u hu

/-- At exponent $s' = 0$, every finite cover $\mathcal{U}$ of $F \cap B(x, \eta)$ around a point
$x \in F$ with $\eta > 0$ is nonempty and therefore satisfies
$1 \le \sum_{u \in \mathcal{U}} (\max(\mathrm{diam}(u), r_{\min}) / \eta)^0$. -/
theorem local_cover_rpow_sum_zero_ge_one {F : Set X} {x : X} (hx : x ∈ F) {η : ℝ} (hη : 0 < η)
    (r_min : ℝ) {U : Finset (Set X)} (hcov : F ∩ ball x η ⊆ ⋃ u ∈ U, u) :
    (1 : ℝ) ≤ ∑ u ∈ U, (max (diam u) r_min / η) ^ (0 : ℝ) := by
  rcases mem_iUnion₂.mp (hcov ⟨hx, mem_ball_self hη⟩) with ⟨u₀, hu₀, _⟩
  simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.one_le_cast]
  exact Finset.Nonempty.card_pos ⟨u₀, hu₀⟩

/-- Exponent-$0$ companion to `Metric.exists_local_cover_rpow_sum_ge_of_lt_lowerDim`: when
$s' = 0$ and $F$ is nonempty, $c_{\mathrm{L}} = 1$ uniformly lower-bounds the $0$-power covering
sum across all local balls and scale cutoffs. -/
theorem exists_local_cover_rpow_sum_ge_of_zero {F : Set X} {s' : ℝ} (hs' : s' = 0)
    (hF : F.Nonempty) :
    ∃ c_L : ℝ, 0 < c_L ∧
      ∀ x ∈ F, ∀ η : ℝ, 0 < η ∧ η < 1 → ∀ r_min : ℝ, 0 < r_min ∧ r_min ≤ η →
        ∀ U : Finset (Set X), F ∩ ball x η ⊆ ⋃ u ∈ U, u →
          (∀ u ∈ U, ediam u ≤ ENNReal.ofReal η) →
          c_L ≤ ∑ u ∈ U, (max (diam u) r_min / η) ^ s' := by
  subst hs'
  rcases hF with ⟨_, _⟩
  exact ⟨1, zero_lt_one, fun _ hx η hη r_min _ _ hcov _ ↦
    local_cover_rpow_sum_zero_ge_one hx hη.1 r_min hcov⟩

/-- Quantitative local Frostman covering sum lower bound from `Metric.HasLowerDimScaling`: if $F$
satisfies $(c, s_0)$-lower scaling and $0 < s' < s_0$, there exists $c_{\mathrm{L}} > 0$ depending
only on $(c, s_0, s')$ such that every finite cover $\mathcal{U}$ of $F \cap B(x, \eta)$
($x \in F$, $0 < \eta < 1$) by sets of extended diameter at most $\eta$ satisfies
$c_{\mathrm{L}} \le \sum_{u \in \mathcal{U}} (\max(\mathrm{diam}(u), r_{\min}) / \eta)^{s'}$ for
every $r_{\min} \in (0, \eta]$. -/
theorem HasLowerDimScaling.exists_local_cover_rpow_sum_ge {F : Set X} {c s₀ : ℝ≥0}
    (hF : HasLowerDimScaling c s₀ F) {s' : ℝ} (hs'0 : 0 < s') (hs' : s' < (s₀ : ℝ)) :
    ∃ c_L : ℝ, 0 < c_L ∧
      ∀ x ∈ F, ∀ η : ℝ, 0 < η ∧ η < 1 → ∀ r_min : ℝ, 0 < r_min ∧ r_min ≤ η →
        ∀ U : Finset (Set X), F ∩ ball x η ⊆ ⋃ u ∈ U, u →
          (∀ u ∈ U, ediam u ≤ ENNReal.ofReal η) →
          c_L ≤ ∑ u ∈ U, (max (diam u) r_min / η) ^ s' := by
  have hc_pos : (0 : ℝ) < c := (hasLowerDimScaling_iff.mp hF).2.1
  obtain ⟨ε₀, hε₀_pos, hε₀_half, hpow⟩ := exists_nnreal_lt_and_le_inv_rpow
    (by norm_num : (0 : ℝ) < 1 / 2) (sub_pos.mpr hs') ((8 : ℝ) ^ s' / (c : ℝ))
  have hε₀_r : (0 : ℝ) < ε₀ := hε₀_pos
  have hgain : (1 : ℝ) ≤ (c : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ) * ((ε₀ : ℝ) / 8) ^ s' := by
    have hid : (c : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ) * ((ε₀ : ℝ) / 8) ^ s' =
        ((c : ℝ) / (8 : ℝ) ^ s') * ((ε₀ : ℝ)⁻¹) ^ ((s₀ : ℝ) - s') := by
      rw [Real.div_rpow hε₀_r.le (by norm_num) s', ← inv_rpow_mul_rpow_eq hε₀_r]; ring
    have hden : 0 < (8 : ℝ) ^ s' := Real.rpow_pos_of_pos (by norm_num) s'
    have hm := mul_le_mul_of_nonneg_left hpow (div_pos hc_pos hden).le
    rw [hid]
    rwa [show ((c : ℝ) / (8 : ℝ) ^ s') * ((8 : ℝ) ^ s' / (c : ℝ)) = 1 by
      field_simp [hc_pos.ne', hden.ne']] at hm
  let q : ℝ := (ε₀ : ℝ) / 8
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  refine ⟨q ^ s', Real.rpow_pos_of_pos hq_pos s', fun x hx η hη r_min hr U hcov hdiam ↦ ?_⟩
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).eventually
    (gt_mem_nhds (div_pos hr.1 hη.1))).exists
  exact local_cover_rpow_sum_ge_ind hF hs'0 hε₀_pos hε₀_half hgain k hx hη.1 hη.2 hr.1
    ((lt_div_iff₀ hη.1).mp hk).le hcov
    (fun u hu ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam u hu))

/-- Local Frostman covering sum lower bound for strictly positive exponents
$0 < s'$ with $\mathrm{ofReal}(s') < \dim_{\mathrm{L}}(F)$. -/
theorem exists_local_cover_rpow_sum_ge_of_pos_lt_lowerDim {F : Set X} {s' : ℝ}
    (hs'0 : 0 < s') (hs' : ENNReal.ofReal s' < lowerDim F) :
    ∃ c_L : ℝ, 0 < c_L ∧
      ∀ x ∈ F, ∀ η : ℝ, 0 < η ∧ η < 1 → ∀ r_min : ℝ, 0 < r_min ∧ r_min ≤ η →
        ∀ U : Finset (Set X), F ∩ ball x η ⊆ ⋃ u ∈ U, u →
          (∀ u ∈ U, ediam u ≤ ENNReal.ofReal η) →
          c_L ≤ ∑ u ∈ U, (max (diam u) r_min / η) ^ s' := by
  obtain ⟨s₀, hlt, c, hF⟩ := exists_hasLowerDimScaling_of_lt_lowerDim hs'
  rw [← ENNReal.ofReal_coe_nnreal] at hlt
  exact hF.exists_local_cover_rpow_sum_ge hs'0
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs'0.le).mp hlt)

/-- **Local Lower-Scaling Frostman Covering Sum Bound**: Whenever $s' = 0$ and $F$ is nonempty, or
$0 < s'$ and $\mathrm{ofReal}(s') < \dim_{\mathrm{L}}(F)$, there exists a uniform constant
$c_{\mathrm{L}} > 0$ such that for every $x \in F$, every $\eta \in (0, 1)$, every
$r_{\min} \in (0, \eta]$, and every finite cover $\mathcal{U}$ of $F \cap B(x, \eta)$ satisfying
$\mathrm{ediam}(u) \le \mathrm{ofReal}(\eta)$ for all $u \in \mathcal{U}$,
$$c_{\mathrm{L}} \le \sum_{u \in \mathcal{U}}
  \left(\frac{\max(\mathrm{diam}(u), r_{\min})}{\eta}\right)^{s'}.$$ -/
theorem exists_local_cover_rpow_sum_ge_of_lt_lowerDim {F : Set X} {s' : ℝ}
    (hs' : (s' = 0 ∧ F.Nonempty) ∨ (0 < s' ∧ ENNReal.ofReal s' < lowerDim F)) :
    ∃ c_L : ℝ, 0 < c_L ∧
      ∀ x ∈ F, ∀ η : ℝ, 0 < η ∧ η < 1 → ∀ r_min : ℝ, 0 < r_min ∧ r_min ≤ η →
        ∀ U : Finset (Set X), F ∩ ball x η ⊆ ⋃ u ∈ U, u →
          (∀ u ∈ U, ediam u ≤ ENNReal.ofReal η) →
          c_L ≤ ∑ u ∈ U, (max (diam u) r_min / η) ^ s' := by
  rcases hs' with ⟨hs0, hF⟩ | ⟨hs0, hlt⟩
  · exact exists_local_cover_rpow_sum_ge_of_zero hs0 hF
  · exact exists_local_cover_rpow_sum_ge_of_pos_lt_lowerDim hs0 hlt

end LocalFrostmanBound

/-! ### Larman's Compact Lower-Dimension Inequality -/

section LarmanCompactLowerDim

variable {X : Type*} [MetricSpace X]

private lemma exists_diam_inter_closedBall_gt {K : Set X} {c₀ s₀ : ℝ≥0}
    (hscale : HasLowerDimScaling c₀ s₀ K) (hs₀ : 0 < s₀) :
    ∃ ε₁ : ℝ≥0, 0 < ε₁ ∧ (ε₁ : ℝ) < 1 / 2 ∧
      ∀ z ∈ K, ∀ r : ℝ, 0 < r → r < 1 → (ε₁ : ℝ) * r < diam (K ∩ closedBall z r) := by
  have hc₀_pos : (0 : ℝ) < c₀ := (hasLowerDimScaling_iff.mp hscale).2.1
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hpow⟩ := exists_nnreal_lt_and_le_inv_rpow
    (by norm_num : (0 : ℝ) < 1 / 2) (NNReal.coe_pos.mpr hs₀) (2 / (c₀ : ℝ))
  refine ⟨ε₁, hε₁_pos, hε₁_half, fun z hz r hr0 hr1 ↦ ?_⟩
  let ρ : ℝ≥0 := Real.toNNReal r
  have hρ_coe : (ρ : ℝ) = r := Real.coe_toNNReal r hr0.le
  have hρ_pos : 0 < ρ := NNReal.coe_pos.mp (hρ_coe ▸ hr0)
  have hρ_lt1 : ρ < 1 := by rw [← NNReal.coe_lt_coe, hρ_coe, NNReal.coe_one]; exact hr1
  have hε₁_lt1 : ε₁ < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; linarith
  obtain ⟨P, hP_sub, hP_sep, hP_card⟩ :=
    hscale.exists_separated_subset hz hε₁_pos hε₁_lt1 hρ_pos hρ_lt1
  have h2_le_real : (2 : ℝ) ≤ (P.card : ℝ) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hP_card
    have hm := mul_le_mul_of_nonneg_left hpow hc₀_pos.le
    rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hm
    exact hm.trans (by simpa using hP_card)
  have h2_nat : 2 ≤ P.card := by exact_mod_cast h2_le_real
  obtain ⟨a, haP, b, hbP, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hsep_dist : (ε₁ : ℝ) * r < dist a b := by
    simpa [hρ_coe] using mul_lt_dist_of_isSeparated hP_sep haP hbP hab
  have hsub_cb : (P : Set X) ⊆ K ∩ closedBall z r :=
    hP_sub.trans (inter_subset_inter_right K (hρ_coe ▸ ball_subset_closedBall))
  exact hsep_dist.trans_le
    (dist_le_diam_of_mem (isBounded_closedBall.subset inter_subset_right)
      (hsub_cb haP) (hsub_cb hbP))

/-- Extracts the scale step $q \in (0, 1)$ and local separated packings for Larman's self-similar
tree construction. -/
private lemma exists_larman_scale_and_packings {K : Set X} {c₀ s₀ s' : ℝ≥0}
    (hscale : HasLowerDimScaling c₀ s₀ K) (hs'0 : 0 < s') (hs' : s' < s₀) :
    ∃ (ε₁ : ℝ≥0) (q : ℝ), 0 < ε₁ ∧ 0 < q ∧ q < 1 / 2 ∧ 2 * q ≤ (ε₁ : ℝ) ∧
      (∀ z ∈ K, ∀ r : ℝ, 0 < r → r < 1 → (ε₁ : ℝ) * r < diam (K ∩ closedBall z r)) ∧
      ∃ P_of : { p : X × ℕ // p.1 ∈ K } → Finset X,
        (∀ α, (P_of α).Nonempty) ∧
        (∀ α, (P_of α : Set X) ⊆ K ∩ ball α.1.1 (q ^ α.1.2 * (1 / 2) / 2)) ∧
        (∀ α, ∀ y₁ ∈ P_of α, ∀ y₂ ∈ P_of α, y₁ ≠ y₂ →
          4 * q * (q ^ α.1.2 * (1 / 2)) < dist y₁ y₂) ∧
        (∀ α, (2 : ℝ) ^ (s' : ℝ) ≤ ((P_of α).card : ℝ) * ((ε₁ : ℝ) * q) ^ (s' : ℝ)) := by
  have hc₀_pos : (0 : ℝ) < c₀ := (hasLowerDimScaling_iff.mp hscale).2.1
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hdiam_gt⟩ :=
    exists_diam_inter_closedBall_gt hscale (hs'0.trans hs')
  have hε₁_r : (0 : ℝ) < ε₁ := hε₁_pos
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hpow⟩ := exists_nnreal_lt_and_le_inv_rpow
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < 4 * (ε₁ : ℝ)))
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs'))
    ((2 : ℝ) ^ (s' : ℝ) / ((c₀ : ℝ) * ((ε₁ : ℝ) / 8) ^ (s' : ℝ)))
  have hε₀_r : (0 : ℝ) < ε₀ := hε₀_pos
  have hε₀_half : (ε₀ : ℝ) < 1 / 2 := hε₀_lt.trans_le (min_le_left _ _)
  have hε₀_le_4ε₁ : (ε₀ : ℝ) ≤ 4 * (ε₁ : ℝ) := hε₀_lt.le.trans (min_le_right _ _)
  have hε₀_lt1 : ε₀ < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; linarith
  let q : ℝ := (ε₀ : ℝ) / 8
  have hq_pos : 0 < q := by positivity
  have hq_half : q < 1 / 2 := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by linarith
  have hcoef : (2 : ℝ) ^ (s' : ℝ) ≤
      ((c₀ : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ)) * ((ε₁ : ℝ) * q) ^ (s' : ℝ) := by
    have hmul_pow : ((ε₁ : ℝ) * q) ^ (s' : ℝ) =
        ((ε₁ : ℝ) / 8) ^ (s' : ℝ) * (ε₀ : ℝ) ^ (s' : ℝ) := by
      rw [show (ε₁ : ℝ) * q = ((ε₁ : ℝ) / 8) * (ε₀ : ℝ) by dsimp [q]; ring,
        Real.mul_rpow (by positivity) hε₀_r.le]
    have hid : ((c₀ : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ)) * ((ε₁ : ℝ) * q) ^ (s' : ℝ) =
        ((c₀ : ℝ) * ((ε₁ : ℝ) / 8) ^ (s' : ℝ)) * ((ε₀ : ℝ)⁻¹) ^ ((s₀ : ℝ) - (s' : ℝ)) := by
      rw [hmul_pow, ← inv_rpow_mul_rpow_eq hε₀_r]; ring
    have hpos_den : 0 < (c₀ : ℝ) * ((ε₁ : ℝ) / 8) ^ (s' : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hpow hpos_den.le
    rw [hid]; rwa [mul_div_cancel₀ _ hpos_den.ne'] at hm
  let J := { p : X × ℕ // p.1 ∈ K }
  let rad : J → ℝ := fun α ↦ q ^ α.1.2 * (1 / 2)
  have hpack : ∀ α : J, ∃ P : Finset X, (P : Set X) ⊆ K ∩ ball α.1.1 (rad α / 2) ∧
      (∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ → 4 * q * rad α < dist y₁ y₂) ∧
      (c₀ : ℝ) * ((ε₀ : ℝ)⁻¹) ^ (s₀ : ℝ) ≤ (P.card : ℝ) := fun α ↦ by
    have hrad_pos : 0 < rad α := mul_pos (pow_pos hq_pos _) (by norm_num)
    have hrad_le : rad α ≤ 1 / 2 := by
      dsimp [rad]; linarith [pow_le_one₀ hq_pos.le hq_lt1.le (n := α.1.2)]
    let ρ_nn : ℝ≥0 := Real.toNNReal (rad α / 2)
    have hρ_coe : (ρ_nn : ℝ) = rad α / 2 := Real.coe_toNNReal _ (by positivity)
    have hρ_pos : 0 < ρ_nn := NNReal.coe_pos.mp (hρ_coe ▸ half_pos hrad_pos)
    have hρ_lt1 : ρ_nn < 1 := by rw [← NNReal.coe_lt_coe, hρ_coe, NNReal.coe_one]; linarith
    obtain ⟨P, hP_sub, hP_sep, hP_card⟩ :=
      hscale.exists_separated_subset α.2 hε₀_pos hε₀_lt1 hρ_pos hρ_lt1
    refine ⟨P, by simpa [hρ_coe] using hP_sub, fun y₁ hy₁ y₂ hy₂ hne ↦ ?_, ?_⟩
    · have hd := mul_lt_dist_of_isSeparated hP_sep hy₁ hy₂ hne
      rwa [hρ_coe, show (ε₀ : ℝ) * (rad α / 2) = 4 * q * rad α by dsimp [q]; ring] at hd
    · rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hP_card
      simpa using hP_card
  let P_of : J → Finset X := fun α ↦ (hpack α).choose
  have hgain_α : ∀ α : J, (2 : ℝ) ^ (s' : ℝ) ≤ ((P_of α).card : ℝ) * ((ε₁ : ℝ) * q) ^ (s' : ℝ) :=
    fun α ↦ hcoef.trans (mul_le_mul_of_nonneg_right (hpack α).choose_spec.2.2 (by positivity))
  have hP_ne : ∀ α : J, (P_of α).Nonempty := fun α ↦ by
    have hpow_le1 : ((ε₁ : ℝ) * q) ^ (s' : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) (by nlinarith) s'.coe_nonneg
    have h1_le : (1 : ℝ) ≤ ((P_of α).card : ℝ) :=
      ((Real.one_le_rpow one_le_two s'.coe_nonneg).trans (hgain_α α)).trans
        ((mul_le_mul_of_nonneg_left hpow_le1 (Nat.cast_nonneg _)).trans_eq (mul_one _))
    exact Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (by exact_mod_cast h1_le))
  exact ⟨ε₁, q, hε₁_pos, hq_pos, hq_half, by dsimp [q]; linarith, hdiam_gt, P_of, hP_ne,
    fun α ↦ (hpack α).choose_spec.1, fun α ↦ (hpack α).choose_spec.2.1, hgain_α⟩

private lemma le_dimH_of_hasLowerDimScaling_of_lt {K : Set X} (hK : IsCompact K)
    {c₀ s₀ s' : ℝ≥0} (hscale : HasLowerDimScaling c₀ s₀ K) (hs'0 : 0 < s') (hs' : s' < s₀) :
    (s' : ℝ≥0∞) ≤ dimH K := by
  classical
  obtain ⟨x₀, hx₀⟩ := (hasLowerDimScaling_iff.mp hscale).1
  obtain ⟨ε₁, q, hε₁_pos, hq_pos, hq_half, h2q_le_ε₁, hdiam_gt, P_of, hP_ne, hP_sub, hP_sep,
    hgain⟩ := exists_larman_scale_and_packings hscale hs'0 hs'
  have hq_lt1 : q < 1 := by linarith
  have hε₁_r : (0 : ℝ) < ε₁ := hε₁_pos
  let J : Type _ := { p : X × ℕ // p.1 ∈ K }
  have : Nonempty J := ⟨⟨(x₀, 0), hx₀⟩⟩
  let rad : J → ℝ := fun α ↦ q ^ α.1.2 * (1 / 2)
  have hrad_pos : ∀ α : J, 0 < rad α := fun α ↦ mul_pos (pow_pos hq_pos _) (by norm_num)
  have hrad_lt1 : ∀ α : J, rad α < 1 := fun α ↦ by
    dsimp [rad]; linarith [pow_le_one₀ hq_pos.le hq_lt1.le (n := α.1.2)]
  let B : J → Set X := fun α ↦ K ∩ closedBall α.1.1 (rad α)
  have hB_diam_le : ∀ α : J, diam (B α) ≤ 2 * rad α := fun α ↦
    (diam_mono inter_subset_right isBounded_closedBall).trans (diam_closedBall (hrad_pos α).le)
  have hB_diam_gt : ∀ α : J, (ε₁ : ℝ) * rad α < diam (B α) := fun α ↦
    hdiam_gt α.1.1 α.2 (rad α) (hrad_pos α) (hrad_lt1 α)
  let childEmb : (α : J) → { y // y ∈ P_of α } ↪ J := fun α ↦
    { toFun := fun y ↦ ⟨(y.1, α.1.2 + 1), (hP_sub α y.2).1⟩
      inj' := fun _ _ heq ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj heq)).1 }
  have hrad_child : ∀ (α : J) (y : { y // y ∈ P_of α }), rad (childEmb α y) = q * rad α :=
    fun α _ ↦ by change q ^ (α.1.2 + 1) * (1 / 2) = q * (q ^ α.1.2 * (1 / 2)); rw [pow_succ']; ring
  let childFinset : J → Finset J := fun α ↦ (P_of α).attach.map (childEmb α)
  let σ : J → Set J := fun α ↦ (childFinset α : Set J)
  have hsn : MeasureTheory.IsStrictlyNestedSelfSimilar σ B := by
    rw [MeasureTheory.isStrictlyNestedSelfSimilar_iff]
    refine ⟨fun α ↦ ⟨(childFinset α).finite_toSet,
        let ⟨y, hy⟩ := hP_ne α
        ⟨childEmb α ⟨y, hy⟩, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_attach _ _))⟩⟩,
      fun α ↦ ⟨⟨α.1.1, α.2, mem_closedBall_self (hrad_pos α).le⟩,
        hK.inter_right isClosed_closedBall⟩,
      fun α β hβ ↦ ?_, fun αseq hadm ↦ ?_⟩
    · obtain ⟨⟨y, hyP⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hβ)
      have hy_ball : dist y α.1.1 < rad α / 2 := mem_ball.mp (hP_sub α hyP).2
      refine ⟨fun w ⟨hwK, hw_cb⟩ ↦ ⟨hwK, ?_⟩, ?_⟩
      · have hw_dist : dist w y ≤ q * rad α := hrad_child α ⟨y, hyP⟩ ▸ mem_closedBall.mp hw_cb
        rw [mem_closedBall]
        have : q * rad α ≤ rad α / 2 := by nlinarith [hrad_pos α]
        linarith [dist_triangle w y α.1.1]
      · calc diam (B (childEmb α ⟨y, hyP⟩))
            ≤ 2 * rad (childEmb α ⟨y, hyP⟩) := hB_diam_le _
          _ = (2 * q) * rad α := by rw [hrad_child]; ring
          _ ≤ (ε₁ : ℝ) * rad α := mul_le_mul_of_nonneg_right h2q_le_ε₁ (hrad_pos α).le
          _ < diam (B α) := hB_diam_gt α
    · rw [MeasureTheory.isAdmissibleSeq_iff] at hadm
      have hdepth : ∀ k : ℕ, (αseq k).1.2 = (αseq 0).1.2 + k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨⟨_, _⟩, _, heq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp (hadm k))
          have hstep : (αseq (k + 1)).1.2 = (αseq k).1.2 + 1 := by rw [← heq]; rfl
          omega
      refine squeeze_zero (fun _ ↦ diam_nonneg) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1)
      calc diam (B (αseq k))
          ≤ 2 * rad (αseq k) := hB_diam_le _
        _ = q ^ (αseq 0).1.2 * q ^ k := by dsimp [rad]; rw [hdepth k, pow_add]; ring
        _ ≤ 1 * q ^ k := mul_le_mul_of_nonneg_right
            (pow_le_one₀ hq_pos.le hq_lt1.le) (pow_nonneg hq_pos.le k)
        _ = q ^ k := one_mul _
  have hsub : MeasureTheory.nestedLimitSet σ B ⊆ K := fun θ hθ ↦ by
    obtain ⟨αseq, _, hI⟩ := MeasureTheory.mem_nestedLimitSet_iff.mp hθ
    have hθ_in : θ ∈ ⋂ k, B (αseq k) := by rw [hI]; exact mem_singleton θ
    exact (mem_iInter.mp hθ_in 0).1
  have hsep : ∀ α : J, ∀ β ∈ σ α,
      ({γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ q * diam (B α)}.ncard : ℝ) ≤ 0 := by
    intro α β hβ
    suffices {γ ∈ σ α | γ ≠ β ∧ ∃ x ∈ B β, ∃ y ∈ B γ, dist x y ≤ q * diam (B α)} = ∅ by
      rw [this, ncard_empty, Nat.cast_zero]
    ext γ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hγ, hne, x, hxB, y, hyB, hdist⟩
    obtain ⟨⟨y_β, hy_βP⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hβ)
    obtain ⟨⟨y_γ, hy_γP⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hγ)
    have hsep_y : 4 * q * rad α < dist y_β y_γ :=
      hP_sep α y_β hy_βP y_γ hy_γP fun h ↦ hne (by subst h; rfl)
    have hx_cb : dist y_β x ≤ q * rad α :=
      dist_comm x y_β ▸ (hrad_child α ⟨y_β, hy_βP⟩ ▸ mem_closedBall.mp hxB.2)
    have hy_cb : dist y y_γ ≤ q * rad α := hrad_child α ⟨y_γ, hy_γP⟩ ▸ mem_closedBall.mp hyB.2
    have hq_diam : q * diam (B α) ≤ 2 * q * rad α := by
      nlinarith [mul_le_mul_of_nonneg_left (hB_diam_le α) hq_pos.le]
    have hqr_pos : 0 < q * rad α := mul_pos hq_pos (hrad_pos α)
    linarith [dist_triangle y_β x y, dist_triangle y_β y y_γ]
  have hbranch : ∀ α : J, ((0 : ℝ) + 1) * diam (B α) ^ (s' : ℝ) ≤
      ∑ β ∈ (hsn.1 α).1.toFinset, diam (B β) ^ (s' : ℝ) := fun α ↦ by
    have htoFinset : (hsn.1 α).1.toFinset = childFinset α := by ext β; simp [σ]
    rw [htoFinset, zero_add, one_mul]
    have hchild_ge : ∀ β ∈ childFinset α,
        ((ε₁ : ℝ) * q) ^ (s' : ℝ) * rad α ^ (s' : ℝ) ≤ diam (B β) ^ (s' : ℝ) := fun β hβ ↦ by
      obtain ⟨⟨y, hyP⟩, _, rfl⟩ := Finset.mem_map.mp hβ
      have hgt := hB_diam_gt (childEmb α ⟨y, hyP⟩)
      rw [hrad_child α ⟨y, hyP⟩] at hgt
      rw [← Real.mul_rpow (by positivity) (hrad_pos α).le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) s'.coe_nonneg
    calc diam (B α) ^ (s' : ℝ)
        ≤ (2 * rad α) ^ (s' : ℝ) := Real.rpow_le_rpow diam_nonneg (hB_diam_le α) s'.coe_nonneg
      _ = (2 : ℝ) ^ (s' : ℝ) * rad α ^ (s' : ℝ) := Real.mul_rpow zero_le_two (hrad_pos α).le
      _ ≤ (((P_of α).card : ℝ) * ((ε₁ : ℝ) * q) ^ (s' : ℝ)) * rad α ^ (s' : ℝ) :=
          mul_le_mul_of_nonneg_right (hgain α) (Real.rpow_pos_of_pos (hrad_pos α) _).le
      _ = ∑ _β ∈ childFinset α, (((ε₁ : ℝ) * q) ^ (s' : ℝ) * rad α ^ (s' : ℝ)) := by
          simp [childFinset, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ β ∈ childFinset α, diam (B β) ^ (s' : ℝ) := Finset.sum_le_sum hchild_ge
  exact MeasureTheory.le_dimH_of_isStrictlyNestedSelfSimilar hsn hsub ⟨hq_pos, hq_lt1⟩ hsep hbranch

/-- If a compact subset $K \subseteq X$ of a metric space satisfies $(c, s)$-lower scaling, then
$s \le \dim_{\mathrm{H}}(K)$. -/
theorem HasLowerDimScaling.le_dimH_of_isCompact {K : Set X} {c s : ℝ≥0}
    (h : HasLowerDimScaling c s K) (hK : IsCompact K) :
    (s : ℝ≥0∞) ≤ dimH K := by
  rcases eq_zero_or_pos s with rfl | hs_pos
  · exact zero_le
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    by_cases hδs : s ≤ δ
    · exact (ENNReal.coe_le_coe.mpr hδs).trans le_add_self
    · push Not at hδs
      let s' : ℝ≥0 := max (s - δ) (s / 2)
      have hs'_pos : 0 < s' := (half_pos hs_pos).trans_le (le_max_right _ _)
      have hs'_lt : s' < s := max_lt (tsub_lt_self hs_pos hδ) (NNReal.half_lt_self hs_pos.ne')
      have hs_le : (s : ℝ≥0∞) ≤ (s' : ℝ≥0∞) + (δ : ℝ≥0∞) := by
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact (tsub_add_cancel_of_le hδs.le).symm.trans_le (by gcongr; exact le_max_left _ _)
      have hdim := le_dimH_of_hasLowerDimScaling_of_lt hK h hs'_pos hs'_lt
      exact hs_le.trans (by gcongr)

/-- **Larman's Compact Lower-Dimension Inequality**: Every compact subset $K \subseteq X$ of a
metric space satisfies $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$. -/
private theorem _root_.IsCompact.lowerDim_le_dimH {K : Set X} (hK : IsCompact K) :
    lowerDim K ≤ dimH K := by
  rw [lowerDim_def]
  exact iSup₂_le fun _ ⟨_, h⟩ ↦ h.le_dimH_of_isCompact hK

end LarmanCompactLowerDim

/-! ### Banaji--Rutar Two-Scale Möbius Bound -/

section BanajiRutarBound

/-- The two-scale Banaji--Rutar Möbius bound
$$\mathrm{banajiRutarBound}(\lambda, \alpha, \theta, \varphi, y) =
  \frac{\theta \alpha (y - \lambda) + \varphi \lambda (\alpha - y)}
       {\theta (y - \lambda) + \varphi (\alpha - y)},$$
governing the relative change of intermediate dimension profiles between scales $\theta$ and
$\varphi$ within $[\lambda, \alpha]$. -/
noncomputable def banajiRutarBound (lam alpha θ φ y : ℝ) : ℝ :=
  (θ * alpha * (y - lam) + φ * lam * (alpha - y)) / (θ * (y - lam) + φ * (alpha - y))

/-- Definitional unfolding of `Metric.banajiRutarBound`. -/
theorem banajiRutarBound_def (lam alpha θ φ y : ℝ) :
    banajiRutarBound lam alpha θ φ y =
      (θ * alpha * (y - lam) + φ * lam * (alpha - y)) / (θ * (y - lam) + φ * (alpha - y)) :=
  rfl

/-- Strict positivity of the denominator $\theta (y - \lambda) + \varphi (\alpha - y)$ whenever
$\lambda < \alpha$, $\theta > 0$, $\varphi > 0$, and $y \in [\lambda, \alpha]$. -/
theorem banajiRutarBound_den_pos {lam alpha θ φ y : ℝ} (hla : lam < alpha) (hθ : 0 < θ)
    (hφ : 0 < φ) (hy : y ∈ Icc lam alpha) :
    0 < θ * (y - lam) + φ * (alpha - y) := by
  have hm : 0 < min θ φ * (alpha - lam) := mul_pos (lt_min hθ hφ) (sub_pos.mpr hla)
  have hle1 : min θ φ * (y - lam) ≤ θ * (y - lam) :=
    mul_le_mul_of_nonneg_right (min_le_left θ φ) (sub_nonneg.mpr hy.1)
  have hle2 : min θ φ * (alpha - y) ≤ φ * (alpha - y) :=
    mul_le_mul_of_nonneg_right (min_le_right θ φ) (sub_nonneg.mpr hy.2)
  linarith

@[simp, grind =]
theorem banajiRutarBound_self_scale {lam alpha θ : ℝ} (hθ : θ ≠ 0) (hla : lam ≠ alpha) (y : ℝ) :
    banajiRutarBound lam alpha θ θ y = y := by
  rw [banajiRutarBound_def]
  have hne : alpha - lam ≠ 0 := sub_ne_zero.mpr hla.symm
  field_simp [hθ, hne]
  ring

@[simp, grind =]
theorem banajiRutarBound_eval_left {lam alpha φ : ℝ} (hφ : φ ≠ 0) (hla : lam ≠ alpha) (θ : ℝ) :
    banajiRutarBound lam alpha θ φ lam = lam := by
  rw [banajiRutarBound_def]
  have hne : alpha - lam ≠ 0 := sub_ne_zero.mpr hla.symm
  field_simp [hφ, hne]
  ring

@[simp, grind =]
theorem banajiRutarBound_eval_right {lam alpha θ : ℝ} (hθ : θ ≠ 0) (hla : lam ≠ alpha) (φ : ℝ) :
    banajiRutarBound lam alpha θ φ alpha = alpha := by
  rw [banajiRutarBound_def]
  have hne : alpha - lam ≠ 0 := sub_ne_zero.mpr hla.symm
  field_simp [hθ, hne]
  ring

@[simp, grind =]
theorem banajiRutarBound_zero_left {lam alpha φ y : ℝ} (hφ : φ ≠ 0) (hy : y ≠ alpha) :
    banajiRutarBound lam alpha 0 φ y = lam := by
  rw [banajiRutarBound_def]
  have hne : alpha - y ≠ 0 := sub_ne_zero.mpr hy.symm
  field_simp [hφ, hne]
  ring

/-- Specialization of `Metric.banajiRutarBound` to $\lambda = 0$. -/
theorem banajiRutarBound_zero_lam (alpha θ φ y : ℝ) :
    banajiRutarBound 0 alpha θ φ y = (θ * alpha * y) / (θ * y + φ * (alpha - y)) := by
  simp [banajiRutarBound_def]

private lemma banajiRutarBound_sub_lam {lam alpha θ φ y : ℝ}
    (hden : θ * (y - lam) + φ * (alpha - y) ≠ 0) :
    banajiRutarBound lam alpha θ φ y - lam =
      θ * (alpha - lam) * (y - lam) / (θ * (y - lam) + φ * (alpha - y)) := by
  rw [banajiRutarBound_def]; field_simp [hden]; ring

private lemma alpha_sub_banajiRutarBound {lam alpha θ φ y : ℝ}
    (hden : θ * (y - lam) + φ * (alpha - y) ≠ 0) :
    alpha - banajiRutarBound lam alpha θ φ y =
      φ * (alpha - lam) * (alpha - y) / (θ * (y - lam) + φ * (alpha - y)) := by
  rw [banajiRutarBound_def]; field_simp [hden]; ring

/-- `Metric.banajiRutarBound` maps $y \in [\lambda, \alpha]$ into $[\lambda, \alpha]$ whenever
$\lambda < \alpha$, $\theta > 0$, and $\varphi > 0$. -/
theorem banajiRutarBound_mem_Icc {lam alpha θ φ y : ℝ} (hla : lam < alpha) (hθ : 0 < θ)
    (hφ : 0 < φ) (hy : y ∈ Icc lam alpha) :
    banajiRutarBound lam alpha θ φ y ∈ Icc lam alpha := by
  have hden := banajiRutarBound_den_pos hla hθ hφ hy
  have h1 : 0 ≤ banajiRutarBound lam alpha θ φ y - lam := by
    rw [banajiRutarBound_sub_lam hden.ne']
    exact div_nonneg (mul_nonneg (mul_nonneg hθ.le (sub_pos.mpr hla).le) (sub_nonneg.mpr hy.1))
      hden.le
  have h2 : 0 ≤ alpha - banajiRutarBound lam alpha θ φ y := by
    rw [alpha_sub_banajiRutarBound hden.ne']
    exact div_nonneg (mul_nonneg (mul_nonneg hφ.le (sub_pos.mpr hla).le) (sub_nonneg.mpr hy.2))
      hden.le
  exact ⟨by linarith, by linarith⟩

private lemma banajiRutarBound_le_iff_cross_mul {lam alpha θ φ x y : ℝ} (hla : lam < alpha)
    (hθ : 0 < θ) (hφ : 0 < φ) (hy : y ∈ Icc lam alpha) :
    banajiRutarBound lam alpha θ φ y ≤ x ↔
      θ * (y - lam) * (alpha - x) ≤ φ * (x - lam) * (alpha - y) := by
  rw [banajiRutarBound_def, div_le_iff₀ (banajiRutarBound_den_pos hla hθ hφ hy)]
  constructor <;> intro h <;> linarith [show
    x * (θ * (y - lam) + φ * (alpha - y)) - (θ * alpha * (y - lam) + φ * lam * (alpha - y)) =
      φ * (x - lam) * (alpha - y) - θ * (y - lam) * (alpha - x) by ring]

private lemma le_banajiRutarBound_iff_cross_mul {lam alpha θ φ x y : ℝ} (hla : lam < alpha)
    (hθ : 0 < θ) (hφ : 0 < φ) (hx : x ∈ Icc lam alpha) :
    y ≤ banajiRutarBound lam alpha φ θ x ↔
      θ * (y - lam) * (alpha - x) ≤ φ * (x - lam) * (alpha - y) := by
  rw [banajiRutarBound_def, le_div_iff₀ (banajiRutarBound_den_pos hla hφ hθ hx)]
  constructor <;> intro h <;> linarith [show
    (φ * alpha * (x - lam) + θ * lam * (alpha - x)) - y * (φ * (x - lam) + θ * (alpha - x)) =
      φ * (x - lam) * (alpha - y) - θ * (y - lam) * (alpha - x) by ring]

/-- **Möbius Inversion Symmetry**: For $\lambda < \alpha$, $\theta, \varphi > 0$, and
$x, y \in [\lambda, \alpha]$, the lower bound
$\mathrm{banajiRutarBound}(\lambda, \alpha, \theta, \varphi, y) \le x$ holds if and only if the
dual upper bound $y \le \mathrm{banajiRutarBound}(\lambda, \alpha, \varphi, \theta, x)$ holds. -/
theorem banajiRutarBound_le_iff_le_banajiRutarBound {lam alpha θ φ x y : ℝ} (hla : lam < alpha)
    (hθ : 0 < θ) (hφ : 0 < φ) (hx : x ∈ Icc lam alpha) (hy : y ∈ Icc lam alpha) :
    banajiRutarBound lam alpha θ φ y ≤ x ↔ y ≤ banajiRutarBound lam alpha φ θ x :=
  (banajiRutarBound_le_iff_cross_mul hla hθ hφ hy).trans
    (le_banajiRutarBound_iff_cross_mul hla hθ hφ hx).symm

/-- Monotonicity of `Metric.banajiRutarBound` in the value argument $y \in [\lambda, \alpha]$. -/
theorem banajiRutarBound_mono_value {lam alpha θ φ y₁ y₂ : ℝ} (hla : lam < alpha) (hθ : 0 < θ)
    (hφ : 0 < φ) (hy₁ : y₁ ∈ Icc lam alpha) (hy₂ : y₂ ∈ Icc lam alpha) (hy : y₁ ≤ y₂) :
    banajiRutarBound lam alpha θ φ y₁ ≤ banajiRutarBound lam alpha θ φ y₂ := by
  rw [banajiRutarBound_def, banajiRutarBound_def,
    div_le_div_iff₀ (banajiRutarBound_den_pos hla hθ hφ hy₁)
      (banajiRutarBound_den_pos hla hθ hφ hy₂)]
  have hnonneg : 0 ≤ θ * φ * (alpha - lam) ^ 2 * (y₂ - y₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hθ.le hφ.le) (sq_nonneg _)) (sub_nonneg.mpr hy)
  linarith [show
    (θ * alpha * (y₂ - lam) + φ * lam * (alpha - y₂)) * (θ * (y₁ - lam) + φ * (alpha - y₁)) -
    (θ * alpha * (y₁ - lam) + φ * lam * (alpha - y₁)) * (θ * (y₂ - lam) + φ * (alpha - y₂)) =
    θ * φ * (alpha - lam) ^ 2 * (y₂ - y₁) by ring]

/-- Monotonicity of `Metric.banajiRutarBound` in the first scale parameter $\theta > 0$. -/
theorem banajiRutarBound_mono_theta {lam alpha θ₁ θ₂ φ y : ℝ} (hla : lam < alpha) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hφ : 0 < φ) (hy : y ∈ Icc lam alpha) (hθ : θ₁ ≤ θ₂) :
    banajiRutarBound lam alpha θ₁ φ y ≤ banajiRutarBound lam alpha θ₂ φ y := by
  rw [banajiRutarBound_def, banajiRutarBound_def,
    div_le_div_iff₀ (banajiRutarBound_den_pos hla hθ₁ hφ hy)
      (banajiRutarBound_den_pos hla hθ₂ hφ hy)]
  have hnonneg : 0 ≤ φ * (alpha - lam) * (y - lam) * (alpha - y) * (θ₂ - θ₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hφ.le (sub_pos.mpr hla).le)
      (sub_nonneg.mpr hy.1)) (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hθ)
  linarith [show
    (θ₂ * alpha * (y - lam) + φ * lam * (alpha - y)) * (θ₁ * (y - lam) + φ * (alpha - y)) -
    (θ₁ * alpha * (y - lam) + φ * lam * (alpha - y)) * (θ₂ * (y - lam) + φ * (alpha - y)) =
    φ * (alpha - lam) * (y - lam) * (alpha - y) * (θ₂ - θ₁) by ring]

/-- Antitonicity of `Metric.banajiRutarBound` in the second scale parameter $\varphi > 0$. -/
theorem banajiRutarBound_anti_phi {lam alpha θ φ₁ φ₂ y : ℝ} (hla : lam < alpha) (hθ : 0 < θ)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hy : y ∈ Icc lam alpha) (hφ : φ₁ ≤ φ₂) :
    banajiRutarBound lam alpha θ φ₂ y ≤ banajiRutarBound lam alpha θ φ₁ y := by
  rw [banajiRutarBound_def, banajiRutarBound_def,
    div_le_div_iff₀ (banajiRutarBound_den_pos hla hθ hφ₂ hy)
      (banajiRutarBound_den_pos hla hθ hφ₁ hy)]
  have hnonneg : 0 ≤ θ * (alpha - lam) * (y - lam) * (alpha - y) * (φ₂ - φ₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ.le (sub_pos.mpr hla).le)
      (sub_nonneg.mpr hy.1)) (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hφ)
  linarith [show
    (θ * alpha * (y - lam) + φ₁ * lam * (alpha - y)) * (θ * (y - lam) + φ₂ * (alpha - y)) -
    (θ * alpha * (y - lam) + φ₂ * lam * (alpha - y)) * (θ * (y - lam) + φ₁ * (alpha - y)) =
    θ * (alpha - lam) * (y - lam) * (alpha - y) * (φ₂ - φ₁) by ring]

/-- **Möbius Flow Composition Law**: Composing `Metric.banajiRutarBound` from scale $\varphi$ to
$\psi$ and then from $\psi$ to $\theta$ equals the direct bound from $\varphi$ to $\theta$. -/
theorem banajiRutarBound_trans {lam alpha θ ψ φ y : ℝ} (hla : lam < alpha) (hθ : 0 < θ)
    (hψ : 0 < ψ) (hφ : 0 < φ) (hy : y ∈ Icc lam alpha) :
    banajiRutarBound lam alpha θ ψ (banajiRutarBound lam alpha ψ φ y) =
      banajiRutarBound lam alpha θ φ y := by
  have hd_ψφ := banajiRutarBound_den_pos hla hψ hφ hy
  have hd_θφ := banajiRutarBound_den_pos hla hθ hφ hy
  rw [banajiRutarBound_def lam alpha θ ψ, banajiRutarBound_sub_lam hd_ψφ.ne',
    alpha_sub_banajiRutarBound hd_ψφ.ne', banajiRutarBound_def]
  have hψ_ne : ψ ≠ 0 := hψ.ne'
  have hla_ne : alpha - lam ≠ 0 := (sub_pos.mpr hla).ne'
  field_simp [hd_ψφ.ne', hd_θφ.ne', hψ_ne, hla_ne]

end BanajiRutarBound

/-! ### Banaji--Rutar Profile Class and Two-Scale Möbius Equivalence -/

section IntermediateDimProfile

/-- **Banaji--Rutar Intermediate Dimension Profile Class $\mathcal{H}(\lambda, \alpha)$**:
A function $h : \mathbb{R} \to \mathbb{R}$ belongs to the intermediate dimension profile class for
parameters $0 \le \lambda \le \alpha$ if $h([0, 1]) \subseteq [\lambda, \alpha]$, $h$ is
nondecreasing on $[0, 1]$ and continuous on $(0, 1]$, and when $\lambda < \alpha$ its upper right
Dini derivative on $(0, 1)$ satisfies
$$\limsup_{\varepsilon \to 0^+} \frac{h(\theta + \varepsilon) - h(\theta)}{\varepsilon}
  \le \frac{(h(\theta) - \lambda)(\alpha - h(\theta))}{(\alpha - \lambda)\theta}.$$ -/
def IsIntermediateDimProfile (lam alpha : ℝ) (h : ℝ → ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ alpha ∧ (∀ θ ∈ Icc 0 1, h θ ∈ Icc lam alpha) ∧
    MonotoneOn h (Icc 0 1) ∧ ContinuousOn h (Ioc 0 1) ∧
    (lam < alpha → ∀ θ ∈ Ioo 0 1,
      Filter.limsup (fun ε : ℝ ↦ (((h (θ + ε) - h θ) / ε : ℝ) : EReal)) (𝓝[>] 0) ≤
        (((h θ - lam) * (alpha - h θ)) / ((alpha - lam) * θ) : ℝ))

/-- The set $\mathcal{H}(\lambda, \alpha) = \{h : \mathbb{R} \to \mathbb{R} \mid
\mathrm{IsIntermediateDimProfile}\;\lambda\;\alpha\;h\}$ of Banaji--Rutar intermediate dimension
profiles. -/
def intermediateDimProfileSet (lam alpha : ℝ) : Set (ℝ → ℝ) :=
  {h | IsIntermediateDimProfile lam alpha h}

/-- Definitional unfolding of `Metric.IsIntermediateDimProfile`. -/
theorem isIntermediateDimProfile_def (lam alpha : ℝ) (h : ℝ → ℝ) :
    IsIntermediateDimProfile lam alpha h =
      (0 ≤ lam ∧ lam ≤ alpha ∧ (∀ θ ∈ Icc 0 1, h θ ∈ Icc lam alpha) ∧
        MonotoneOn h (Icc 0 1) ∧ ContinuousOn h (Ioc 0 1) ∧
        (lam < alpha → ∀ θ ∈ Ioo 0 1,
          Filter.limsup (fun ε : ℝ ↦ (((h (θ + ε) - h θ) / ε : ℝ) : EReal)) (𝓝[>] 0) ≤
            (((h θ - lam) * (alpha - h θ)) / ((alpha - lam) * θ) : ℝ))) :=
  rfl

/-- Logical characterization of `Metric.IsIntermediateDimProfile`. -/
@[grind =]
theorem isIntermediateDimProfile_iff {lam alpha : ℝ} {h : ℝ → ℝ} :
    IsIntermediateDimProfile lam alpha h ↔
      0 ≤ lam ∧ lam ≤ alpha ∧ (∀ θ ∈ Icc 0 1, h θ ∈ Icc lam alpha) ∧
        MonotoneOn h (Icc 0 1) ∧ ContinuousOn h (Ioc 0 1) ∧
        (lam < alpha → ∀ θ ∈ Ioo 0 1,
          Filter.limsup (fun ε : ℝ ↦ (((h (θ + ε) - h θ) / ε : ℝ) : EReal)) (𝓝[>] 0) ≤
            (((h θ - lam) * (alpha - h θ)) / ((alpha - lam) * θ) : ℝ)) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.intermediateDimProfileSet`. -/
theorem intermediateDimProfileSet_def (lam alpha : ℝ) :
    intermediateDimProfileSet lam alpha = {h | IsIntermediateDimProfile lam alpha h} :=
  rfl

@[simp, grind =]
theorem mem_intermediateDimProfileSet_iff {lam alpha : ℝ} {h : ℝ → ℝ} :
    h ∈ intermediateDimProfileSet lam alpha ↔ IsIntermediateDimProfile lam alpha h :=
  Iff.rfl

/-- Nonnegativity of the lower endpoint $\lambda$ of an intermediate dimension profile. -/
theorem IsIntermediateDimProfile.lam_nonneg {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) : 0 ≤ lam := hh.1

/-- Ordering $\lambda \le \alpha$ of the endpoints of an intermediate dimension profile. -/
theorem IsIntermediateDimProfile.lam_le_alpha {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) : lam ≤ alpha := hh.2.1

/-- Every profile $h \in \mathcal{H}(\lambda, \alpha)$ maps $[0, 1]$ into $[\lambda, \alpha]$. -/
theorem IsIntermediateDimProfile.mem_Icc {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    h θ ∈ Icc lam alpha := hh.2.2.1 θ hθ

/-- Monotonicity of an intermediate dimension profile on $[0, 1]$. -/
theorem IsIntermediateDimProfile.monotoneOn {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) : MonotoneOn h (Icc 0 1) := hh.2.2.2.1

/-- Continuity of an intermediate dimension profile on $(0, 1]$. -/
theorem IsIntermediateDimProfile.continuousOn {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) : ContinuousOn h (Ioc 0 1) := hh.2.2.2.2.1

/-- Upper right Dini derivative bound on $(0, 1)$ for an intermediate dimension profile with
$\lambda < \alpha$. -/
theorem IsIntermediateDimProfile.limsup_dini_le {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) (hla : lam < alpha) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Filter.limsup (fun ε : ℝ ↦ (((h (θ + ε) - h θ) / ε : ℝ) : EReal)) (𝓝[>] 0) ≤
      (((h θ - lam) * (alpha - h θ)) / ((alpha - lam) * θ) : ℝ) :=
  hh.2.2.2.2.2 hla θ hθ

/-- Degenerate collapse of $\mathcal{H}(\lambda, \lambda)$ for $\lambda \ge 0$: a function belongs
to $\mathcal{H}(\lambda, \lambda)$ if and only if it equals $\lambda$ everywhere on $[0, 1]$. -/
@[simp, grind =]
theorem isIntermediateDimProfile_self_iff {lam : ℝ} (hlam : 0 ≤ lam) {h : ℝ → ℝ} :
    IsIntermediateDimProfile lam lam h ↔ ∀ θ ∈ Icc 0 1, h θ = lam := by
  rw [isIntermediateDimProfile_iff]
  refine ⟨fun ⟨_, _, hrange, _, _, _⟩ θ hθ ↦ le_antisymm (hrange θ hθ).2 (hrange θ hθ).1,
    fun hconst ↦ ⟨hlam, le_rfl, fun θ hθ ↦ ⟨(hconst θ hθ).ge, (hconst θ hθ).le⟩,
      fun a ha b hb _ ↦ by rw [hconst a ha, hconst b hb],
      continuousOn_const.congr (fun θ hθ ↦ hconst θ (Ioc_subset_Icc_self hθ)),
      fun hlt ↦ False.elim (lt_irrefl lam hlt)⟩⟩

/-- Derivative and strict interior positivity of the $(1 + \varepsilon)$-perturbed Möbius barrier
$B(x) = \frac{\alpha p_0 (x / \theta)^{1 + \varepsilon} + \lambda q_0}
             {p_0 (x / \theta)^{1 + \varepsilon} + q_0}$ for $x > 0$. -/
private lemma perturbed_moebius_deriv_and_pos {lam alpha θ p₀ q₀ ε x : ℝ}
    (hla : lam < alpha) (hθ0 : 0 < θ) (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (hε : 0 < ε) (hx : 0 < x) :
    let B : ℝ → ℝ := fun z ↦
      (alpha * p₀ * (z / θ) ^ (1 + ε) + lam * q₀) / (p₀ * (z / θ) ^ (1 + ε) + q₀)
    HasDerivAt B ((1 + ε) * ((B x - lam) * (alpha - B x)) / ((alpha - lam) * x)) x ∧
      0 < ((B x - lam) * (alpha - B x)) / ((alpha - lam) * x) := by
  intro B
  let u : ℝ → ℝ := fun z ↦ (z / θ) ^ (1 + ε)
  have hux : 0 < u x := Real.rpow_pos_of_pos (div_pos hx hθ0) (1 + ε)
  have hd_pos : 0 < p₀ * u x + q₀ := add_pos (mul_pos hp₀ hux) hq₀
  have hu_deriv : HasDerivAt u (((1 + ε) / x) * u x) x := by
    have hd2 := ((hasDerivAt_id x).div_const θ).rpow_const (p := 1 + ε) (Or.inr (by linarith))
    have hval : (1 / θ) * (1 + ε) * (x / θ) ^ (1 + ε - 1) = ((1 + ε) / x) * u x := by
      have hpow_split : u x = (x / θ) ^ ε * (x / θ) := by
        dsimp [u]; rw [add_comm (1 : ℝ) ε, Real.rpow_add_one (div_pos hx hθ0).ne']
      rw [show 1 + ε - 1 = ε by ring, hpow_split]
      field_simp [hx.ne', hθ0.ne']
    exact hval ▸ hd2
  have hnum_d : HasDerivAt (fun z ↦ alpha * p₀ * u z + lam * q₀)
      (alpha * p₀ * (((1 + ε) / x) * u x)) x := by
    simpa using (hu_deriv.const_mul (alpha * p₀)).add_const (lam * q₀)
  have hden_d : HasDerivAt (fun z ↦ p₀ * u z + q₀) (p₀ * (((1 + ε) / x) * u x)) x := by
    simpa using (hu_deriv.const_mul p₀).add_const q₀
  have hB_sub : B x - lam = (alpha - lam) * p₀ * u x / (p₀ * u x + q₀) := by
    change (alpha * p₀ * u x + lam * q₀) / (p₀ * u x + q₀) - lam = _; field_simp [hd_pos.ne']; ring
  have ha_sub : alpha - B x = (alpha - lam) * q₀ / (p₀ * u x + q₀) := by
    change alpha - (alpha * p₀ * u x + lam * q₀) / (p₀ * u x + q₀) = _
    field_simp [hd_pos.ne']; ring
  have hla0 : 0 < alpha - lam := sub_pos.mpr hla
  refine ⟨?_, ?_⟩
  · have hval_B' :
        (alpha * p₀ * ((1 + ε) / x * u x) * (p₀ * u x + q₀) -
          (alpha * p₀ * u x + lam * q₀) * (p₀ * ((1 + ε) / x * u x))) /
          (p₀ * u x + q₀) ^ 2 =
        (1 + ε) * ((B x - lam) * (alpha - B x)) / ((alpha - lam) * x) := by
      rw [hB_sub, ha_sub]
      field_simp [hd_pos.ne', hx.ne', hla0.ne']
      ring
    exact hval_B' ▸ (hnum_d.div hden_d hd_pos.ne')
  · rw [hB_sub, ha_sub]
    positivity

private lemma le_banajiRutarBound_of_lt_lt_one {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) (hla : lam < alpha) {θ b : ℝ}
    (hθ0 : 0 < θ) (hθb : θ < b) (hb1 : b < 1) :
    h b ≤ banajiRutarBound lam alpha b θ (h θ) := by
  have hb0 : 0 < b := hθ0.trans hθb
  have hhθ := hh.mem_Icc ⟨hθ0.le, (hθb.trans hb1).le⟩
  rcases hhθ.2.eq_or_lt with hhθ_eq | hhθ_lt
  · rw [hhθ_eq, banajiRutarBound_eval_right hb0.ne' hla.ne]
    exact (hh.mem_Icc ⟨hb0.le, hb1.le⟩).2
  · have h_pert : ∀ y₀ ∈ Ioo (h θ) alpha, ∀ ε : ℝ, 0 < ε →
        h b ≤ (alpha * (y₀ - lam) * (b / θ) ^ (1 + ε) + lam * (alpha - y₀)) /
          ((y₀ - lam) * (b / θ) ^ (1 + ε) + (alpha - y₀)) := by
      intro y₀ hy₀ ε hε
      let p₀ : ℝ := y₀ - lam
      let q₀ : ℝ := alpha - y₀
      have hp₀ : 0 < p₀ := sub_pos.mpr (hhθ.1.trans_lt hy₀.1)
      have hq₀ : 0 < q₀ := sub_pos.mpr hy₀.2
      let B : ℝ → ℝ := fun z ↦
        (alpha * p₀ * (z / θ) ^ (1 + ε) + lam * q₀) / (p₀ * (z / θ) ^ (1 + ε) + q₀)
      let f' : ℝ → ℝ := fun x ↦ ((h x - lam) * (alpha - h x)) / ((alpha - lam) * x)
      let B' : ℝ → ℝ := fun x ↦ (1 + ε) * ((B x - lam) * (alpha - B x)) / ((alpha - lam) * x)
      have hBd : ∀ {x : ℝ}, 0 < x →
          HasDerivAt B (B' x) x ∧ 0 < ((B x - lam) * (alpha - B x)) / ((alpha - lam) * x) :=
        fun hx ↦ perturbed_moebius_deriv_and_pos hla hθ0 hp₀ hq₀ hε hx
      have hf_slope : ∀ x ∈ Ico θ b, ∀ r, f' x < r → ∃ᶠ z in 𝓝[>] x, slope h x z < r := by
        intro x hx r hfr
        have hlim_lt : Filter.limsup (fun δ : ℝ ↦ (((h (x + δ) - h x) / δ : ℝ) : EReal))
            (𝓝[>] 0) < (r : EReal) :=
          (hh.limsup_dini_le hla ⟨hθ0.trans_le hx.1, hx.2.trans hb1⟩).trans_lt
            (EReal.coe_lt_coe_iff.mpr hfr)
        have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0, (h (x + δ) - h x) / δ < r :=
          (eventually_lt_of_limsup_lt hlim_lt).mono fun _ hlt ↦ EReal.coe_lt_coe_iff.mp hlt
        have htend_sub : Tendsto (fun z : ℝ ↦ z - x) (𝓝[>] x) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.sub continuous_const).tendsto x).mono_left inf_le_left |>.trans_eq
              (by simp))
            (eventually_nhdsWithin_of_forall fun _ hz ↦ sub_pos.mpr hz)
        exact ((htend_sub.eventually hev_δ).mono fun z hz ↦ by
          simpa [slope_def_field, add_sub_cancel] using hz).frequently
      have ha_le : h θ ≤ B θ := by
        have hBθ : B θ = y₀ := by
          dsimp [B, p₀, q₀]
          rw [div_self hθ0.ne', Real.one_rpow]
          have hla_ne : alpha - lam ≠ 0 := (sub_pos.mpr hla).ne'
          field_simp [hla_ne]
          ring
        exact hBθ ▸ hy₀.1.le
      have hbound : ∀ x ∈ Ico θ b, h x = B x → f' x < B' x := by
        intro x hx heq
        have hpos := (hBd (hθ0.trans_le hx.1)).2
        have hf'_eq : f' x = ((B x - lam) * (alpha - B x)) / ((alpha - lam) * x) := by
          dsimp [f']; rw [heq]
        have hB'_eq : B' x = (1 + ε) * f' x := by dsimp [B']; rw [hf'_eq]; ring
        rw [hB'_eq]; nlinarith
      exact image_le_of_liminf_slope_right_lt_deriv_boundary'
        (hh.continuousOn.mono fun x hx ↦ ⟨hθ0.trans_le hx.1, hx.2.trans hb1.le⟩) hf_slope ha_le
        (fun x hx ↦ (hBd (hθ0.trans_le hx.1)).1.continuousAt.continuousWithinAt)
        (fun x hx ↦ (hBd (hθ0.trans_le hx.1)).1.hasDerivWithinAt) hbound ⟨hθb.le, le_rfl⟩
    have h_y₀ : ∀ y₀ ∈ Ioo (h θ) alpha, h b ≤ banajiRutarBound lam alpha b θ y₀ := by
      intro y₀ hy₀
      have hratio_pos : 0 < b / θ := div_pos hb0 hθ0
      have hpow0 : ContinuousAt (fun ε : ℝ ↦ (b / θ) ^ (1 + ε)) 0 :=
        (Real.continuousAt_const_rpow hratio_pos.ne').comp
          (continuous_const.add continuous_id).continuousAt
      have hden0_pos : 0 < (y₀ - lam) * (b / θ) + (alpha - y₀) :=
        add_pos (mul_pos (sub_pos.mpr (hhθ.1.trans_lt hy₀.1)) hratio_pos) (sub_pos.mpr hy₀.2)
      have hcont_B0 : ContinuousAt
          (fun ε : ℝ ↦ (alpha * (y₀ - lam) * (b / θ) ^ (1 + ε) + lam * (alpha - y₀)) /
            ((y₀ - lam) * (b / θ) ^ (1 + ε) + (alpha - y₀))) 0 :=
        ContinuousAt.div ((continuousAt_const.mul hpow0).add continuousAt_const)
          ((continuousAt_const.mul hpow0).add continuousAt_const)
          (by simpa [add_zero, Real.rpow_one] using hden0_pos.ne')
      have hval : (alpha * (y₀ - lam) * (b / θ) ^ (1 + (0 : ℝ)) + lam * (alpha - y₀)) /
          ((y₀ - lam) * (b / θ) ^ (1 + (0 : ℝ)) + (alpha - y₀)) =
            banajiRutarBound lam alpha b θ y₀ := by
        rw [add_zero, Real.rpow_one, banajiRutarBound_def]
        have hd_bθ := banajiRutarBound_den_pos hla hb0 hθ0 ⟨(hhθ.1.trans_lt hy₀.1).le, hy₀.2.le⟩
        field_simp [hθ0.ne', hden0_pos.ne', hd_bθ.ne']
      exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (hval ▸ hcont_B0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (eventually_nhdsWithin_of_forall fun ε hε ↦ h_pert y₀ hy₀ ε hε)
    have hd_lim := banajiRutarBound_den_pos hla hb0 hθ0 hhθ
    have hcont_y : ContinuousAt (fun y ↦ banajiRutarBound lam alpha b θ y) (h θ) := by
      simp only [banajiRutarBound_def]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hd_lim.ne'
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (hcont_y.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT hhθ_lt) fun y₀ hy₀ ↦ h_y₀ y₀ hy₀)

/-- Every profile $h \in \mathcal{H}(\lambda, \alpha)$ with $\lambda < \alpha$ satisfies the upper
two-scale Möbius bound
$h(\varphi) \le \mathrm{banajiRutarBound}(\lambda, \alpha, \varphi, \theta, h(\theta))$ across all
$0 < \theta \le \varphi \le 1$. -/
theorem IsIntermediateDimProfile.le_banajiRutarBound {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) (hla : lam < alpha) {θ φ : ℝ}
    (hθ : θ ∈ Ioc 0 1) (hφ : φ ∈ Ioc 0 1) (hθφ : θ ≤ φ) :
    h φ ≤ banajiRutarBound lam alpha φ θ (h θ) := by
  rcases hθφ.eq_or_lt with rfl | hlt
  · rw [banajiRutarBound_self_scale hθ.1.ne' hla.ne]
  · rcases hφ.2.lt_or_eq with hφ_lt1 | rfl
    · exact le_banajiRutarBound_of_lt_lt_one hh hla hθ.1 hlt hφ_lt1
    · have hd_1 := banajiRutarBound_den_pos hla zero_lt_one hθ.1
        (hh.mem_Icc (Ioc_subset_Icc_self hθ))
      have hcont_b : ContinuousAt (fun b ↦ banajiRutarBound lam alpha b θ (h θ)) 1 := by
        simp only [banajiRutarBound_def]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) hd_1.ne'
      have htend_h : Tendsto h (𝓝[<] 1) (𝓝 (h 1)) :=
        (hh.continuousOn 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self))
      exact le_of_tendsto_of_tendsto htend_h
        (hcont_b.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsLT hlt) fun b hb ↦
          le_banajiRutarBound_of_lt_lt_one hh hla hθ.1 hb.1 hb.2)

/-- Every profile $h \in \mathcal{H}(\lambda, \alpha)$ with $\lambda < \alpha$ satisfies the lower
two-scale Möbius bound
$\mathrm{banajiRutarBound}(\lambda, \alpha, \theta, \varphi, h(\varphi)) \le h(\theta)$ across all
$0 < \theta \le \varphi \le 1$. -/
theorem IsIntermediateDimProfile.banajiRutarBound_le {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) (hla : lam < alpha) {θ φ : ℝ}
    (hθ : θ ∈ Ioc 0 1) (hφ : φ ∈ Ioc 0 1) (hθφ : θ ≤ φ) :
    banajiRutarBound lam alpha θ φ (h φ) ≤ h θ :=
  (banajiRutarBound_le_iff_le_banajiRutarBound hla hθ.1 hφ.1
    (hh.mem_Icc (Ioc_subset_Icc_self hθ)) (hh.mem_Icc (Ioc_subset_Icc_self hφ))).mpr
      (hh.le_banajiRutarBound hla hθ hφ hθφ)

/-- **Banaji--Rutar Two-Scale Möbius Profile Equivalence (Lower-Bound Form)**:
For $0 \le \lambda < \alpha$, a function $h : \mathbb{R} \to \mathbb{R}$ belongs to the
intermediate dimension profile class $\mathcal{H}(\lambda, \alpha)$ if and only if
$h([0, 1]) \subseteq [\lambda, \alpha]$, $h$ is nondecreasing on $[0, 1]$, and
$$\mathrm{banajiRutarBound}(\lambda, \alpha, \theta, \varphi, h(\varphi)) \le h(\theta)$$
for all $\theta, \varphi \in (0, 1]$ with $\theta \le \varphi$. -/
theorem isIntermediateDimProfile_iff_banajiRutarBound {lam alpha : ℝ} (hlam : 0 ≤ lam)
    (hla : lam < alpha) {h : ℝ → ℝ} :
    IsIntermediateDimProfile lam alpha h ↔
      (∀ θ ∈ Icc 0 1, h θ ∈ Icc lam alpha) ∧ MonotoneOn h (Icc 0 1) ∧
        (∀ θ ∈ Ioc 0 1, ∀ φ ∈ Ioc 0 1, θ ≤ φ →
          banajiRutarBound lam alpha θ φ (h φ) ≤ h θ) := by
  refine ⟨fun hh ↦ ⟨fun _ hθ ↦ hh.mem_Icc hθ, hh.monotoneOn,
    fun _ hθ _ hφ hθφ ↦ hh.banajiRutarBound_le hla hθ hφ hθφ⟩, ?_⟩
  rintro ⟨hrange, hmono, hmoeb⟩
  have hdiff_bound : ∀ {θ φ : ℝ}, θ ∈ Ioc 0 1 → φ ∈ Ioc 0 1 → θ ≤ φ →
      h φ - h θ ≤ ((h θ - lam) * (alpha - h φ)) / ((alpha - lam) * θ) * (φ - θ) := by
    intro θ φ hθ hφ hθφ
    have hcross := (banajiRutarBound_le_iff_cross_mul hla hθ.1 hφ.1
      (hrange φ (Ioc_subset_Icc_self hφ))).mp (hmoeb θ hθ φ hφ hθφ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (sub_pos.mpr hla) hθ.1)]
    linarith [show θ * (alpha - lam) * (h φ - h θ) =
      θ * (h φ - lam) * (alpha - h θ) - θ * (h θ - lam) * (alpha - h φ) by ring]
  have hlip_local : ∀ {δ t₁ t₂ : ℝ}, 0 < δ → t₁ ∈ Icc δ 1 → t₂ ∈ Icc δ 1 →
      |h t₁ - h t₂| ≤ ((alpha - lam) / δ) * |t₁ - t₂| := by
    intro δ t₁ t₂ hδ ht₁ ht₂
    have step : ∀ {a b : ℝ}, a ∈ Icc δ 1 → b ∈ Icc δ 1 → a ≤ b →
        |h a - h b| ≤ ((alpha - lam) / δ) * |a - b| := by
      intro a b ha hb hab
      have ha_Icc : a ∈ Icc 0 1 := ⟨(hδ.trans_le ha.1).le, ha.2⟩
      have hb_Icc : b ∈ Icc 0 1 := ⟨(hδ.trans_le hb.1).le, hb.2⟩
      have hnum_le : (h a - lam) * (alpha - h b) ≤ (alpha - lam) * (alpha - lam) :=
        mul_le_mul (sub_le_sub_right (hrange a ha_Icc).2 lam)
          (sub_le_sub_left (hrange b hb_Icc).1 alpha)
          (sub_nonneg.mpr (hrange b hb_Icc).2) (sub_pos.mpr hla).le
      have hla_pos : 0 < alpha - lam := sub_pos.mpr hla
      have hquot_le : ((h a - lam) * (alpha - h b)) / ((alpha - lam) * a) ≤ (alpha - lam) / δ :=
        ((div_le_div_of_nonneg_right hnum_le (mul_pos hla_pos (hδ.trans_le ha.1)).le).trans_eq
          (mul_div_mul_left (alpha - lam) a hla_pos.ne')).trans
          (div_le_div_of_nonneg_left hla_pos.le hδ ha.1)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono ha_Icc hb_Icc hab)),
        abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (hdiff_bound ⟨hδ.trans_le ha.1, ha.2⟩ ⟨hδ.trans_le hb.1, hb.2⟩ hab).trans
        (mul_le_mul_of_nonneg_right hquot_le (sub_nonneg.mpr hab))
    rcases le_total t₁ t₂ with h12 | h21
    · exact step ht₁ ht₂ h12
    · rw [abs_sub_comm (h t₁), abs_sub_comm t₁]; exact step ht₂ ht₁ h21
  have hcont : ContinuousOn h (Ioc 0 1) := by
    intro θ₀ hθ₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ₀ : ℝ := θ₀ / 2
    have hδ₀ : 0 < δ₀ := half_pos hθ₀.1
    let L : ℝ := (alpha - lam) / δ₀
    have hL : 0 < L := div_pos (sub_pos.mpr hla) hδ₀
    refine ⟨min δ₀ (ε / (L + 1)), lt_min hδ₀ (div_pos hε (by positivity)), fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have ht_ge : δ₀ ≤ t := by
      have := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
      dsimp [δ₀] at this ⊢; linarith
    have hlip := hlip_local hδ₀ ⟨ht_ge, ht.2⟩ ⟨by dsimp [δ₀]; linarith [hθ₀.1], hθ₀.2⟩
    have hmul : L * |t - θ₀| < (L + 1) * (ε / (L + 1)) :=
      mul_lt_mul'' (by linarith) (hdist.trans_le (min_le_right _ _)) hL.le (abs_nonneg _)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    exact hlip.trans_lt hmul
  have hdini : ∀ θ ∈ Ioo 0 1,
      Filter.limsup (fun ε : ℝ ↦ (((h (θ + ε) - h θ) / ε : ℝ) : EReal)) (𝓝[>] 0) ≤
        (((h θ - lam) * (alpha - h θ)) / ((alpha - lam) * θ) : ℝ) := by
    intro θ hθ
    refine limsup_le_of_le (h := eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hθ.2))
      fun ε hε ↦ EReal.coe_le_coe_iff.mpr ?_)
    have hθ_Ioc : θ ∈ Ioc 0 1 := ⟨hθ.1, hθ.2.le⟩
    have hθε_Ioc : θ + ε ∈ Ioc 0 1 := ⟨by linarith [hθ.1, hε.1], by linarith [hε.2]⟩
    have hd := hdiff_bound hθ_Ioc hθε_Ioc (by linarith [hε.1])
    rw [add_sub_cancel_left] at hd
    have hmono_ε : h θ ≤ h (θ + ε) :=
      hmono (Ioc_subset_Icc_self hθ_Ioc) (Ioc_subset_Icc_self hθε_Ioc) (by linarith [hε.1])
    exact ((div_le_iff₀ hε.1).mpr hd).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hmono_ε alpha)
        (sub_nonneg.mpr (hrange θ (Ioo_subset_Icc_self hθ)).1))
      (mul_pos (sub_pos.mpr hla) hθ.1).le)
  exact ⟨hlam, hla.le, hrange, hmono, hcont, fun _ ↦ hdini⟩

/-- **Banaji--Rutar Two-Scale Möbius Profile Equivalence (Upper-Bound Form)**:
For $0 \le \lambda < \alpha$, $h \in \mathcal{H}(\lambda, \alpha)$ if and only if
$h([0, 1]) \subseteq [\lambda, \alpha]$, $h$ is nondecreasing on $[0, 1]$, and
$$h(\varphi) \le \frac{\varphi \alpha (h(\theta) - \lambda) + \theta \lambda (\alpha - h(\theta))}
                      {\varphi (h(\theta) - \lambda) + \theta (\alpha - h(\theta))}$$
for all $\theta, \varphi \in (0, 1]$ with $\theta \le \varphi$. -/
theorem isIntermediateDimProfile_iff_upper_banajiRutarBound {lam alpha : ℝ} (hlam : 0 ≤ lam)
    (hla : lam < alpha) {h : ℝ → ℝ} :
    IsIntermediateDimProfile lam alpha h ↔
      (∀ θ ∈ Icc 0 1, h θ ∈ Icc lam alpha) ∧ MonotoneOn h (Icc 0 1) ∧
        (∀ θ ∈ Ioc 0 1, ∀ φ ∈ Ioc 0 1, θ ≤ φ →
          h φ ≤ (φ * alpha * (h θ - lam) + θ * lam * (alpha - h θ)) /
            (φ * (h θ - lam) + θ * (alpha - h θ))) := by
  rw [isIntermediateDimProfile_iff_banajiRutarBound hlam hla]
  refine and_congr_right fun hrange ↦ and_congr_right fun _ ↦
    forall₂_congr fun θ hθ ↦ forall₂_congr fun φ hφ ↦ imp_congr_right fun _ ↦ ?_
  rw [← banajiRutarBound_def]
  exact banajiRutarBound_le_iff_le_banajiRutarBound hla hθ.1 hφ.1
    (hrange θ (Ioc_subset_Icc_self hθ)) (hrange φ (Ioc_subset_Icc_self hφ))

/-- Endpoint rigidity at $\lambda$: if $h \in \mathcal{H}(\lambda, \alpha)$ attains the lower bound
$h(\theta_0) = \lambda$ at some $\theta_0 \in (0, 1]$, then $h(\theta) = \lambda$ across all
$\theta \in (0, 1]$. -/
theorem IsIntermediateDimProfile.eq_lam_of_eq_lam {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioc 0 1)
    (heq : h θ₀ = lam) : ∀ θ ∈ Ioc 0 1, h θ = lam := by
  intro θ hθ
  rcases hh.lam_le_alpha.eq_or_lt with rfl | hla
  · exact (isIntermediateDimProfile_self_iff hh.lam_nonneg).mp hh θ (Ioc_subset_Icc_self hθ)
  · rcases le_total θ θ₀ with hle | hge
    · exact le_antisymm
        ((hh.monotoneOn (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hθ₀) hle).trans_eq heq)
        (hh.mem_Icc (Ioc_subset_Icc_self hθ)).1
    · have hup := hh.le_banajiRutarBound hla hθ₀ hθ hge
      rw [heq, banajiRutarBound_eval_left hθ₀.1.ne' hla.ne] at hup
      exact le_antisymm hup (hh.mem_Icc (Ioc_subset_Icc_self hθ)).1

/-- Endpoint rigidity at $\alpha$: if $h \in \mathcal{H}(\lambda, \alpha)$ attains the upper bound
$h(\theta_0) = \alpha$ at some $\theta_0 \in (0, 1]$, then $h(\theta) = \alpha$ across all
$\theta \in (0, 1]$. -/
theorem IsIntermediateDimProfile.eq_alpha_of_eq_alpha {lam alpha : ℝ} {h : ℝ → ℝ}
    (hh : IsIntermediateDimProfile lam alpha h) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioc 0 1)
    (heq : h θ₀ = alpha) : ∀ θ ∈ Ioc 0 1, h θ = alpha := by
  intro θ hθ
  rcases hh.lam_le_alpha.eq_or_lt with rfl | hla
  · exact (isIntermediateDimProfile_self_iff hh.lam_nonneg).mp hh θ (Ioc_subset_Icc_self hθ)
  · rcases le_total θ₀ θ with hle | hge
    · exact le_antisymm (hh.mem_Icc (Ioc_subset_Icc_self hθ)).2
        (heq.symm.trans_le (hh.monotoneOn (Ioc_subset_Icc_self hθ₀) (Ioc_subset_Icc_self hθ) hle))
    · have hlo := hh.banajiRutarBound_le hla hθ hθ₀ hge
      rw [heq, banajiRutarBound_eval_right hθ.1.ne' hla.ne] at hlo
      exact le_antisymm (hh.mem_Icc (Ioc_subset_Icc_self hθ)).2 hlo

end IntermediateDimProfile

/-! ### Benchmark Positive and Negative Witnesses -/

section ProfileWitnesses

/-- Constant functions taking values in $[\lambda, \alpha]$ belong to $\mathcal{H}(\lambda, \alpha)$
for every $0 \le \lambda \le \alpha$. -/
theorem isIntermediateDimProfile_const {lam alpha c : ℝ} (hlam : 0 ≤ lam)
    (hc : c ∈ Icc lam alpha) :
    IsIntermediateDimProfile lam alpha (fun _ ↦ c) := by
  rcases (hc.1.trans hc.2).eq_or_lt with rfl | hlt
  · exact (isIntermediateDimProfile_self_iff hlam).mpr fun _ _ ↦ le_antisymm hc.2 hc.1
  · rw [isIntermediateDimProfile_iff_banajiRutarBound hlam hlt]
    refine ⟨fun _ _ ↦ hc, monotoneOn_const, fun θ hθ φ hφ hθφ ↦ ?_⟩
    rw [banajiRutarBound_le_iff_cross_mul hlt hθ.1 hφ.1 hc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2)]

/-- Characterization of constant functions in $\mathcal{H}(\lambda, \alpha)$. -/
theorem isIntermediateDimProfile_const_iff {lam alpha c : ℝ} :
    IsIntermediateDimProfile lam alpha (fun _ ↦ c) ↔ 0 ≤ lam ∧ c ∈ Icc lam alpha :=
  ⟨fun hh ↦ ⟨hh.lam_nonneg, hh.mem_Icc ⟨le_rfl, zero_le_one⟩⟩,
    fun ⟨hlam, hc⟩ ↦ isIntermediateDimProfile_const hlam hc⟩

/-- Extremal Möbius profiles: for $0 \le \lambda < \alpha$, $\varphi_0 > 0$, and
$y_0 \in [\lambda, \alpha)$, the curve
$\theta \mapsto \mathrm{banajiRutarBound}(\lambda, \alpha, \theta, \varphi_0, y_0)$ belongs to
$\mathcal{H}(\lambda, \alpha)$. -/
theorem isIntermediateDimProfile_banajiRutarBound {lam alpha φ₀ y₀ : ℝ} (hlam : 0 ≤ lam)
    (hla : lam < alpha) (hφ₀ : 0 < φ₀) (hy₀ : y₀ ∈ Ico lam alpha) :
    IsIntermediateDimProfile lam alpha (fun θ ↦ banajiRutarBound lam alpha θ φ₀ y₀) := by
  have hy₀_Icc : y₀ ∈ Icc lam alpha := Ico_subset_Icc_self hy₀
  rw [isIntermediateDimProfile_iff_banajiRutarBound hlam hla]
  refine ⟨fun θ hθ ↦ ?_, fun θ₁ hθ₁ θ₂ hθ₂ h12 ↦ ?_, fun θ hθ φ hφ _ ↦ ?_⟩
  · rcases hθ.1.eq_or_lt with rfl | hθ_pos
    · rw [banajiRutarBound_zero_left hφ₀.ne' hy₀.2.ne]; exact ⟨le_rfl, hla.le⟩
    · exact banajiRutarBound_mem_Icc hla hθ_pos hφ₀ hy₀_Icc
  · dsimp only
    rcases hθ₁.1.eq_or_lt with rfl | hθ₁_pos
    · rw [banajiRutarBound_zero_left hφ₀.ne' hy₀.2.ne]
      rcases hθ₂.1.eq_or_lt with rfl | hθ₂_pos
      · rw [banajiRutarBound_zero_left hφ₀.ne' hy₀.2.ne]
      · exact (banajiRutarBound_mem_Icc hla hθ₂_pos hφ₀ hy₀_Icc).1
    · exact banajiRutarBound_mono_theta hla hθ₁_pos (hθ₁_pos.trans_le h12) hφ₀ hy₀_Icc h12
  · rw [banajiRutarBound_trans hla hθ.1 hφ.1 hφ₀ hy₀_Icc]

/-- **Extremal Möbius Witness**: The non-constant rational profile
$\theta \mapsto \theta / (1 + \theta)$ belongs to $\mathcal{H}(0, 1)$, realizing the extremal
Banaji--Rutar bound $\mathrm{banajiRutarBound}(0, 1, \theta, 1, 1/2)$. -/
theorem isIntermediateDimProfile_moebius_witness :
    IsIntermediateDimProfile 0 1 (fun θ ↦ θ / (1 + θ)) := by
  have hbase : IsIntermediateDimProfile 0 1 (fun θ ↦ banajiRutarBound 0 1 θ 1 (1 / 2)) :=
    isIntermediateDimProfile_banajiRutarBound le_rfl zero_lt_one zero_lt_one
      ⟨by norm_num, by norm_num⟩
  rw [isIntermediateDimProfile_iff_banajiRutarBound le_rfl zero_lt_one] at hbase ⊢
  have heq : ∀ θ : ℝ, 0 ≤ θ → banajiRutarBound 0 1 θ 1 (1 / 2) = θ / (1 + θ) := fun θ hθ ↦ by
    rw [banajiRutarBound_def]
    have hne : 1 + θ ≠ 0 := by linarith
    field_simp [hne]; ring
  rcases hbase with ⟨hrange, hmono, hmoeb⟩
  refine ⟨fun θ hθ ↦ heq θ hθ.1 ▸ hrange θ hθ, fun θ₁ hθ₁ θ₂ hθ₂ h12 ↦ ?_,
    fun θ hθ φ hφ hθφ ↦ ?_⟩
  · dsimp only; rw [← heq θ₁ hθ₁.1, ← heq θ₂ hθ₂.1]; exact hmono hθ₁ hθ₂ h12
  · rw [← heq θ hθ.1.le, ← heq φ hφ.1.le]; exact hmoeb θ hθ φ hφ hθφ

/-- **Negative Linear Witness**: The identity function $\theta \mapsto \theta$ does not belong to
$\mathcal{H}(0, 1)$, since attaining $h(1) = 1$ violates endpoint rigidity at $\theta = 1/2$. -/
theorem not_isIntermediateDimProfile_id :
    ¬ IsIntermediateDimProfile 0 1 (fun θ ↦ θ) := by
  intro hh
  have heq := hh.eq_alpha_of_eq_alpha (θ₀ := 1) ⟨zero_lt_one, le_rfl⟩ rfl (1 / 2)
    ⟨by norm_num, by norm_num⟩
  norm_num at heq

/-- Set-membership form of the negative witness:
$(\theta \mapsto \theta) \notin \mathcal{H}(0, 1)$. -/
theorem id_notMem_intermediateDimProfileSet :
    (fun θ : ℝ ↦ θ) ∉ intermediateDimProfileSet 0 1 :=
  not_isIntermediateDimProfile_id

end ProfileWitnesses

end Metric
