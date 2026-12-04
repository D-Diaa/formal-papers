/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability

/-!
# Euclidean Interparticle Distance Pushforward Measures and Radial Densities

This module develops the measure-theoretic pushforward and Radon–Nikodým disintegration of the
Euclidean interparticle distance map $(x, y) \mapsto \|x - y\|$ on
$\mathbb{R}^d \times \mathbb{R}^d$ for $d \ge 1$ and its six-coordinate specialization on
$\mathbb{R}^6$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.pairEuclideanDist`: the Euclidean interparticle distance $\|x - y\|$ on
  `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.
- `PaperLib.MeasureTheory.pairDistanceDensity`: the real-valued Radon–Nikodým radial density of
  `(volume[|V]).map pairEuclideanDist` with respect to one-dimensional Lebesgue measure.
- `PaperLib.MeasureTheory.splitEuclideanPair`, `PaperLib.MeasureTheory.splitEuclideanPair6`:
  volume-preserving measurable splitting between $\mathbb{R}^{d+d}$ and
  $\mathbb{R}^d \times \mathbb{R}^d$ (and $\mathbb{R}^6 \simeq \mathbb{R}^3 \times \mathbb{R}^3$).
- `PaperLib.MeasureTheory.pairEuclideanDist6`, `PaperLib.MeasureTheory.pairDistanceDensity6`:
  six-coordinate pair distance and radial distance density on $\mathbb{R}^6$.

## Main results

- `PaperLib.MeasureTheory.integral_cond`,
  `PaperLib.MeasureTheory.setIntegral_eq_measure_mul_integral_cond`,
  `PaperLib.MeasureTheory.setIntegral_eq_volume_mul_integral_cond`: Bochner integral scaling for
  Mathlib's conditional measure `ProbabilityTheory.cond`.
- `PaperLib.MeasureTheory.volume_euclideanShell_le`,
  `PaperLib.MeasureTheory.volume_preimage_norm_null`,
  `PaperLib.MeasureTheory.volume_preimage_pairEuclideanDist_null`,
  `PaperLib.MeasureTheory.absCont_map_pairEuclideanDist_cond`: spherical shell volume bound,
  null-set pullback under Euclidean norm and pair distance for $d \ge 1$, and absolute continuity of
  the distance pushforward with respect to one-dimensional Lebesgue measure.
- `PaperLib.MeasureTheory.map_pairEuclideanDist_eq_withDensity`,
  `PaperLib.MeasureTheory.setIntegral_comp_pairEuclideanDist_eq`,
  `PaperLib.MeasureTheory.setIntegral_comp_pairEuclideanDist_eq_Icc`,
  `PaperLib.MeasureTheory.integral_pairDistanceDensity_Ioi_eq_one`,
  `PaperLib.MeasureTheory.integral_pairDistanceDensity_Icc_eq_one`: Radon–Nikodým density
  representation, one-dimensional integral reduction over $(0, \infty)$ and $[0, R_{\max}]$, and
  unit-mass normalization.
- `PaperLib.MeasureTheory.pairDistanceDensity_smul_ae`,
  `PaperLib.MeasureTheory.pairDistanceDensity6_smul_ae`: homothety scaling law under spatial
  dilations $c > 0$.
- `PaperLib.MeasureTheory.volume_preserving_splitEuclideanPair`,
  `PaperLib.MeasureTheory.absCont_map_pairEuclideanDist6_cond`,
  `PaperLib.MeasureTheory.map_pairEuclideanDist6_eq_withDensity`,
  `PaperLib.MeasureTheory.setIntegral_comp_pairEuclideanDist6_eq`,
  `PaperLib.MeasureTheory.setIntegral_comp_pairEuclideanDist6_eq_Icc`,
  `PaperLib.MeasureTheory.integral_pairDistanceDensity6_Ioi_eq_one`,
  `PaperLib.MeasureTheory.integral_pairDistanceDensity6_Icc_eq_one`: six-coordinate distance
  pushforward, density, and integral reduction theorems.
- `PaperLib.MeasureTheory.not_absCont_map_pairEuclideanDist_fin_zero`: sharpness counterexample
  showing that absolute continuity fails in dimension $d = 0$.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  Cambridge, 1995, ISBN `0-521-46576-1`, doi:10.1017/cbo9780511623813.
- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd ed., Cambridge University
  Press, Cambridge, 2004, doi:10.1017/cbo9780511617331.

## Tags

distance pushforward, radial density, Radon–Nikodým, spherical shell, Euclidean space
-/

public section

open Filter _root_.MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### Euclidean Pair Distance and Conditional Set Integral Scaling -/

/-- The Euclidean interparticle distance $\|x - y\|$ between two points in $\mathbb{R}^d$. -/
@[expose] def pairEuclideanDist {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  dist p.1 p.2

/-- Coordinate-pair evaluation of `pairEuclideanDist`. -/
@[simp, grind =]
theorem pairEuclideanDist_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    pairEuclideanDist (x, y) = dist x y := rfl

/-- Interparticle Euclidean distance is nonnegative. -/
theorem pairEuclideanDist_nonneg {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : 0 ≤ pairEuclideanDist p :=
  dist_nonneg

/-- Interparticle Euclidean distance is symmetric in the two particles. -/
theorem pairEuclideanDist_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    pairEuclideanDist (x, y) = pairEuclideanDist (y, x) := dist_comm x y

/-- Homogeneity of `pairEuclideanDist` under simultaneous scaling. -/
theorem pairEuclideanDist_smul {d : ℕ} (c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    pairEuclideanDist (c • p.1, c • p.2) = |c| * pairEuclideanDist p := by
  change dist (c • p.1) (c • p.2) = |c| * dist p.1 p.2
  rw [dist_smul₀, Real.norm_eq_abs]

/-- Positive homogeneity of `pairEuclideanDist` under nonnegative scaling. -/
theorem pairEuclideanDist_smul_of_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    pairEuclideanDist (c • p.1, c • p.2) = c * pairEuclideanDist p := by
  rw [pairEuclideanDist_smul, abs_of_nonneg hc]

/-- `pairEuclideanDist` is continuous on $\mathbb{R}^d \times \mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_pairEuclideanDist {d : ℕ} : Continuous (pairEuclideanDist (d := d)) :=
  continuous_dist

/-- `pairEuclideanDist` is Borel measurable on $\mathbb{R}^d \times \mathbb{R}^d$. -/
@[fun_prop]
theorem measurable_pairEuclideanDist {d : ℕ} : Measurable (pairEuclideanDist (d := d)) :=
  continuous_pairEuclideanDist.measurable

/-- Bochner integral with respect to the conditional measure `μ[|V]`. -/
theorem integral_cond {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (V : Set α) (f : α → ℝ) :
    ∫ x, f x ∂(μ[|V]) = (μ V).toReal⁻¹ * ∫ x in V, f x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- Expressing a set integral over $V$ with respect to $\mu$ via `μ[|V]`. -/
theorem setIntegral_eq_measure_mul_integral_cond {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {V : Set α} (h0 : μ V ≠ 0) (htop : μ V ≠ ⊤) (f : α → ℝ) :
    ∫ x in V, f x ∂μ = (μ V).toReal * ∫ x, f x ∂(μ[|V]) := by
  have hpos : (μ V).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
  rw [integral_cond, mul_inv_cancel_left₀ hpos]

/-- Expressing a Lebesgue set integral over $V$ via `volume[|V]`. -/
theorem setIntegral_eq_volume_mul_integral_cond {α : Type*} [MeasureSpace α]
    {V : Set α} (h0 : volume V ≠ 0) (htop : volume V ≠ ⊤) (f : α → ℝ) :
    ∫ x in V, f x ∂volume = (volume V).toReal * ∫ x, f x ∂(volume[|V]) :=
  setIntegral_eq_measure_mul_integral_cond h0 htop f

/-! ### Shell Volume Bound and Absolute Continuity of Distance Pushforward -/

/-- Volume upper bound for a Euclidean spherical shell $B(0, b) \setminus B(0, a)$ in
$\mathbb{R}^d$ ($d \ge 1$) with $0 \le a \le b \le R$. -/
theorem volume_euclideanShell_le {d : ℕ} (hd : 1 ≤ d) {a b R : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) ≤
      ENNReal.ofReal (d * R ^ (d - 1) * (√Real.pi ^ d / Real.Gamma (d / 2 + 1))) *
        ENNReal.ofReal (b - a) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a ⊆ Metric.ball 0 b :=
    Metric.ball_subset_ball hab
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball, Fintype.card_fin]
  set C : ℝ := √Real.pi ^ d / Real.Gamma (d / 2 + 1)
  have hC : 0 ≤ C := by positivity
  have hb : 0 ≤ b := ha.trans hab
  have hR : 0 ≤ R := hb.trans hbR
  rw [← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_mul]
  have hpow : b ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * (b - a) := by
    rw [← geom_sum₂_mul b a d, ← geom_sum₂_self R d]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (sub_nonneg.mpr hab)
    exact mul_le_mul (pow_le_pow_left₀ hb hbR _)
      (pow_le_pow_left₀ ha (hab.trans hbR) _) (by positivity) (by positivity)
  calc
    (b ^ d - a ^ d) * C
      ≤ ((d : ℝ) * R ^ (d - 1) * (b - a)) * C := mul_le_mul_of_nonneg_right hpow hC
    _ = (d : ℝ) * R ^ (d - 1) * C * (b - a) := by ring

private lemma preimage_norm_Ioo_subset_shell (d : ℕ) (a b : ℝ) :
    {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ Set.Ioo a b} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a := by
  intro w hw
  rw [Set.mem_ofPred_eq, Set.mem_Ioo] at hw
  rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_ball, dist_zero_right]
  exact ⟨hw.2, not_lt_of_gt hw.1⟩

private lemma open_component_eq_Ioo_of_subset_Ioo {U A : Set ℝ} {R : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioo 0 (R + 1))
    {x : ℝ} (hx : x ∈ U) (hA : A = connectedComponentIn U x) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ R + 1 ∧ A = Set.Ioo a b := by
  subst hA
  have hxA : x ∈ connectedComponentIn U x := mem_connectedComponentIn hx
  have hAIoo : connectedComponentIn U x ⊆ Set.Ioo 0 (R + 1) :=
    (connectedComponentIn_subset U x).trans hU_sub
  have hA_open : IsOpen (connectedComponentIn U x) := hU_open.connectedComponentIn
  have hA_pre : IsPreconnected (connectedComponentIn U x) := isPreconnected_connectedComponentIn
  have h_bddB : BddBelow (connectedComponentIn U x) := ⟨0, fun y hy ↦ (hAIoo hy).1.le⟩
  have h_bddA : BddAbove (connectedComponentIn U x) := ⟨R + 1, fun y hy ↦ (hAIoo hy).2.le⟩
  set a := sInf (connectedComponentIn U x)
  set b := sSup (connectedComponentIn U x)
  have ha0 : 0 ≤ a := le_csInf ⟨x, hxA⟩ fun y hy ↦ (hAIoo hy).1.le
  have hbR : b ≤ R + 1 := csSup_le ⟨x, hxA⟩ fun y hy ↦ (hAIoo hy).2.le
  have hsub1 : connectedComponentIn U x ⊆ Set.Ioo a b := by
    intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA_open y hy
    have hy1 : y - δ / 2 ∈ connectedComponentIn U x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hy2 : y + δ / 2 ∈ connectedComponentIn U x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    exact ⟨lt_of_le_of_lt (csInf_le h_bddB hy1) (sub_lt_self y (half_pos hδ)),
      lt_of_lt_of_le (lt_add_of_pos_right y (half_pos hδ)) (le_csSup h_bddA hy2)⟩
  have hsub2 : Set.Ioo a b ⊆ connectedComponentIn U x := by
    intro z hz
    obtain ⟨u, hu, huz⟩ := exists_lt_of_csInf_lt ⟨x, hxA⟩ hz.1
    obtain ⟨v, hv, hzv⟩ := exists_lt_of_lt_csSup ⟨x, hxA⟩ hz.2
    exact hA_pre.ordConnected.out hu hv ⟨huz.le, hzv.le⟩
  have hx_mem : x ∈ Set.Ioo a b := hsub1 hxA
  exact ⟨a, b, ha0, hx_mem.1.le.trans hx_mem.2.le, hbR, Subset.antisymm hsub1 hsub2⟩

private lemma volume_preimage_norm_null_on_Ioo {d : ℕ} (hd : 1 ≤ d)
    {N : Set ℝ} (hN : volume N = 0) (R : ℕ) :
    volume {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ N ∩ Set.Ioo 0 ((R : ℝ) + 1)} = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  -- Step 1: Cover `M = N ∩ (0, R + 1)` by an open set `U ⊆ (0, R + 1)` of small measure.
  set M : Set ℝ := N ∩ Set.Ioo 0 ((R : ℝ) + 1)
  have hM : volume M = 0 := measure_mono_null Set.inter_subset_left hN
  set K : ℝ≥0∞ :=
    ENNReal.ofReal (d * ((R : ℝ) + 1) ^ (d - 1) * (√Real.pi ^ d / Real.Gamma (d / 2 + 1)))
  set δ : ℝ≥0∞ := if K = 0 then 1 else ε / K
  have hδ : 0 < δ := by
    by_cases hK : K = 0
    · simp [δ, hK]
    · simp only [δ, hK, ↓reduceIte]
      exact ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  obtain ⟨U₀, hMU₀, hU₀_open, hU₀_lt⟩ := M.exists_isOpen_lt_of_lt δ (by rw [hM]; exact hδ)
  set U : Set ℝ := U₀ ∩ Set.Ioo 0 ((R : ℝ) + 1)
  have hMU : M ⊆ U := Set.subset_inter hMU₀ Set.inter_subset_right
  have hU_open : IsOpen U := hU₀_open.inter isOpen_Ioo
  have hU_sub : U ⊆ Set.Ioo 0 ((R : ℝ) + 1) := Set.inter_subset_right
  have hU_lt : volume U < δ := (measure_mono Set.inter_subset_left).trans_lt hU₀_lt
  -- Step 2: Decompose `U` into countably many pairwise disjoint open interval components.
  set ℱ : Set (Set ℝ) := (fun x : ℝ ↦ connectedComponentIn U x) '' U
  have hℱ_disj : ℱ.PairwiseDisjoint id := by
    rintro A ⟨x, _, rfl⟩ B ⟨y, _, rfl⟩ hAB
    exact Set.disjoint_left.mpr fun z hzx hzy ↦
      hAB ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  have hℱ_open : ∀ A ∈ ℱ, IsOpen A := by rintro A ⟨x, _, rfl⟩; exact hU_open.connectedComponentIn
  have hℱ_ne : ∀ A ∈ ℱ, A.Nonempty := by
    rintro A ⟨x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hℱ_count : ℱ.Countable := hℱ_disj.countable_of_isOpen hℱ_open hℱ_ne
  have hU_eq : U = ⋃ A ∈ ℱ, id A := by
    ext x
    rw [Set.mem_iUnion₂]
    exact ⟨fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩,
      fun ⟨_, ⟨y, _, rfl⟩, hxA⟩ ↦ connectedComponentIn_subset U y hxA⟩
  have hvolU : volume U = ∑' A : ℱ, volume (A : Set ℝ) := by
    conv_lhs => rw [hU_eq]
    rw [measure_biUnion hℱ_count hℱ_disj fun A hA ↦ (hℱ_open A hA).measurableSet]
    rfl
  -- Step 3: Bound each component's spherical shell preimage and sum over `ℱ`.
  have hpre_sub : {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ M} ⊆
      ⋃ A : ℱ, {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ (A : Set ℝ)} := by
    intro w hw
    obtain ⟨A, hA, hwA⟩ := (Set.mem_iUnion₂).mp (hU_eq ▸ hMU hw)
    exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hwA⟩
  have h_shell : ∀ A : ℱ,
      volume {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ (A : Set ℝ)} ≤ K * volume (A : Set ℝ) := by
    rintro ⟨_, x, hx, rfl⟩
    change volume {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ connectedComponentIn U x} ≤
      K * volume (connectedComponentIn U x)
    obtain ⟨a, b, ha0, hab, hbR, hIoo⟩ := open_component_eq_Ioo_of_subset_Ioo hU_open hU_sub hx rfl
    rw [hIoo, Real.volume_Ioo]
    exact (measure_mono (preimage_norm_Ioo_subset_shell d a b)).trans
      (volume_euclideanShell_le hd ha0 hab hbR)
  have : Countable ℱ := hℱ_count.to_subtype
  calc
    volume {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ M}
      ≤ volume (⋃ A : ℱ, {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ (A : Set ℝ)}) :=
        measure_mono hpre_sub
    _ ≤ ∑' A : ℱ, volume {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ (A : Set ℝ)} :=
        measure_iUnion_le _
    _ ≤ ∑' A : ℱ, K * volume (A : Set ℝ) := tsum_le_tsum h_shell
    _ = K * ∑' A : ℱ, volume (A : Set ℝ) := ENNReal.tsum_mul_left
    _ = K * volume U := by rw [← hvolU]
    _ ≤ K * δ := by gcongr
    _ ≤ ε := by
        by_cases hK : K = 0
        · simp [hK]
        · simp only [δ, hK, ↓reduceIte]
          rw [ENNReal.mul_div_cancel hK ENNReal.ofReal_ne_top]

/-- The Euclidean norm pulls back Lebesgue-null sets in $\mathbb{R}$ to Lebesgue-null sets in
$\mathbb{R}^d$ for $d \ge 1$. -/
theorem volume_preimage_norm_null {d : ℕ} (hd : 1 ≤ d) {N : Set ℝ} (hN : volume N = 0) :
    volume {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ N} = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hsub : {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ N} ⊆
      ({0} : Set (EuclideanSpace ℝ (Fin d))) ∪
        ⋃ R : ℕ, {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ N ∩ Set.Ioo 0 ((R : ℝ) + 1)} := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Or.inl (Set.mem_singleton 0)
    · right
      obtain ⟨R, hR⟩ := exists_nat_gt ‖w‖
      exact Set.mem_iUnion.mpr ⟨R, hw, norm_pos_iff.mpr hw0, hR.trans (lt_add_one _)⟩
  refine measure_mono_null hsub (measure_union_null (measure_singleton 0) ?_)
  exact measure_iUnion_null fun R ↦ volume_preimage_norm_null_on_Ioo hd hN R

/-- For $d \ge 1$, the interparticle distance map pulls back Lebesgue-null sets in $\mathbb{R}$
to Lebesgue-null sets in $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem volume_preimage_pairEuclideanDist_null {d : ℕ} (hd : 1 ≤ d)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ∈ N} = 0 := by
  obtain ⟨M, hNM, hM_meas, hM_vol⟩ := exists_measurable_superset_of_null hN
  have hsub : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ∈ N} ⊆
      pairEuclideanDist ⁻¹' M := fun p hp ↦ hNM hp
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurable_pairEuclideanDist hM_meas)]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (pairEuclideanDist ⁻¹' M) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) ⁻¹' {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ M} := by
    ext y
    simp only [Set.mem_preimage, pairEuclideanDist_apply, dist_comm x y, dist_eq_norm,
      Set.mem_ofPred_eq]
  dsimp only
  rw [hpre]
  simp_rw [sub_eq_add_neg]
  rw [measure_preimage_add_right volume (-x) {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ∈ M}]
  exact volume_preimage_norm_null hd hM_vol

/-- For $d \ge 1$, the pushforward of `volume[|V]` under `pairEuclideanDist` is
absolutely continuous with respect to one-dimensional Lebesgue measure on $\mathbb{R}$. -/
theorem absCont_map_pairEuclideanDist_cond {d : ℕ} (hd : 1 ≤ d)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (volume[|V]).map pairEuclideanDist ≪ (volume : Measure ℝ) := by
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_vol ↦ ?_
  rw [Measure.map_apply measurable_pairEuclideanDist hN_meas,
    ProbabilityTheory.cond_apply' (measurable_pairEuclideanDist hN_meas)]
  have hinter : volume (V ∩ pairEuclideanDist ⁻¹' N) = 0 :=
    measure_mono_null Set.inter_subset_right (volume_preimage_pairEuclideanDist_null hd hN_vol)
  rw [hinter, mul_zero]

/-! ### Radial Distance Density and One-Dimensional Integral Reduction -/

/-- The Radon–Nikodým probability density of the Euclidean pair distance on $V$ with respect to
one-dimensional Lebesgue measure. -/
@[expose] def pairDistanceDensity {d : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ → ℝ :=
  fun r ↦ ((Measure.map pairEuclideanDist (volume[|V])).rnDeriv volume r).toReal

/-- Pointwise evaluation of `pairDistanceDensity`. -/
theorem pairDistanceDensity_apply {d : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    pairDistanceDensity V r =
      ((Measure.map pairEuclideanDist (volume[|V])).rnDeriv
        volume r).toReal := rfl

/-- `pairDistanceDensity` is everywhere nonnegative. -/
theorem pairDistanceDensity_nonneg {d : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    0 ≤ pairDistanceDensity V r :=
  ENNReal.toReal_nonneg

/-- `pairDistanceDensity V` is Borel measurable. -/
@[fun_prop]
theorem measurable_pairDistanceDensity {d : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Measurable (pairDistanceDensity V) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- For $d \ge 1$, the pushforward of `volume[|V]` under `pairEuclideanDist` equals
`volume.withDensity (fun r ↦ ENNReal.ofReal (pairDistanceDensity V r))`. -/
theorem map_pairEuclideanDist_eq_withDensity {d : ℕ} (hd : 1 ≤ d)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (volume[|V]).map pairEuclideanDist =
      volume.withDensity (fun r ↦ ENNReal.ofReal (pairDistanceDensity V r)) := by
  set μ : Measure ℝ := (volume[|V]).map pairEuclideanDist
  have h_ac : μ ≪ (volume : Measure ℝ) := absCont_map_pairEuclideanDist_cond hd V
  have hae : (fun r ↦ ENNReal.ofReal (pairDistanceDensity V r)) =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [Measure.rnDeriv_ne_top μ volume] with r hr
    rw [pairDistanceDensity_apply]
    exact ENNReal.ofReal_toReal hr
  rw [withDensity_congr_ae hae]
  exact (Measure.withDensity_rnDeriv_eq μ volume h_ac).symm

private lemma pairDistanceDensity_ae_zero_of_map_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {s : Set ℝ} (hs : MeasurableSet s)
    (hmap : (volume[|V]).map pairEuclideanDist s = 0) :
    ∀ᵐ r ∂(volume.restrict s), pairDistanceDensity V r = 0 := by
  have h_eq : volume.withDensity (fun r ↦ ENNReal.ofReal (pairDistanceDensity V r)) s = 0 := by
    rw [← map_pairEuclideanDist_eq_withDensity hd V]
    exact hmap
  rw [withDensity_apply _ hs] at h_eq
  rw [lintegral_eq_zero_iff (measurable_pairDistanceDensity V).ennreal_ofReal] at h_eq
  filter_upwards [h_eq] with r hr
  exact (ENNReal.ofReal_eq_zero.mp hr).antisymm (pairDistanceDensity_nonneg V r)

private lemma map_pairEuclideanDist_Iic_zero {d : ℕ} (hd : 1 ≤ d)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (volume[|V]).map pairEuclideanDist (Set.Iic 0) = 0 := by
  rw [Measure.map_apply measurable_pairEuclideanDist measurableSet_Iic,
    ProbabilityTheory.cond_apply' (measurable_pairEuclideanDist measurableSet_Iic)]
  have hsub : V ∩ (pairEuclideanDist ⁻¹' Set.Iic 0) ⊆
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ∈ ({0} : Set ℝ)} := by
    rintro p ⟨_, hp⟩
    exact le_antisymm hp dist_nonneg
  have hnull : volume (V ∩ (pairEuclideanDist ⁻¹' Set.Iic 0)) = 0 :=
    measure_mono_null hsub (volume_preimage_pairEuclideanDist_null hd Real.volume_singleton)
  rw [hnull, mul_zero]

private lemma setIntegral_eq_integral_of_ae_compl_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hcompl : ∀ᵐ r ∂(volume.restrict sᶜ), f r = 0) :
    ∫ r, f r ∂volume = ∫ r in s, f r ∂volume := by
  have h_compl_zero : ∫ r in sᶜ, f r ∂volume = 0 := integral_eq_zero_of_ae hcompl
  by_cases hint : Integrable f volume
  · have h_add := integral_add_compl hs hint
    rw [h_compl_zero, add_zero] at h_add
    exact h_add.symm
  · have h_not_int : ¬ IntegrableOn f s volume := by
      intro hint_s
      have hint_c : IntegrableOn f sᶜ volume :=
        (integrableOn_congr_fun_ae hcompl).mpr integrableOn_zero
      have hint_u : IntegrableOn f (s ∪ sᶜ) volume := hint_s.union hint_c
      rw [Set.union_compl_self, integrableOn_univ] at hint_u
      exact hint hint_u
    rw [integral_undef hint, integral_undef h_not_int]

private lemma setIntegral_pairEuclideanDist_eq_full {d : ℕ} (hd : 1 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ p in V, h (pairEuclideanDist p) ∂volume =
      (volume V).toReal * ∫ r, h r * pairDistanceDensity V r ∂volume := by
  rw [setIntegral_eq_volume_mul_integral_cond hV0 hVtop]
  congr 1
  rw [← integral_map measurable_pairEuclideanDist.aemeasurable
    hh.stronglyMeasurable.aestronglyMeasurable,
    ← integral_toReal_rnDeriv_mul (absCont_map_pairEuclideanDist_cond hd V)]
  congr 1
  ext r
  rw [mul_comm, pairDistanceDensity_apply]

/-- One-dimensional integral reduction over $(0, \infty)$ for measurable functions of the Euclidean
interparticle distance on $V \subset \mathbb{R}^d \times \mathbb{R}^d$ ($d \ge 1$) with
$0 < \mathrm{vol}(V) < \infty$. -/
theorem setIntegral_comp_pairEuclideanDist_eq {d : ℕ} (hd : 1 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ p in V, h (pairEuclideanDist p) ∂volume =
      (volume V).toReal * ∫ r in Set.Ioi (0 : ℝ), h r * pairDistanceDensity V r ∂volume := by
  rw [setIntegral_pairEuclideanDist_eq_full hd hV0 hVtop hh]
  congr 1
  refine setIntegral_eq_integral_of_ae_compl_zero measurableSet_Ioi ?_
  rw [Set.compl_Ioi]
  filter_upwards [pairDistanceDensity_ae_zero_of_map_eq_zero hd V measurableSet_Iic
    (map_pairEuclideanDist_Iic_zero hd V)] with r hr
  rw [hr, mul_zero]

/-- One-dimensional integral reduction over $[0, R_{\max}]$ when $\mathrm{dist}(x, y) \le R_{\max}$
for all $(x, y) \in V$. -/
theorem setIntegral_comp_pairEuclideanDist_eq_Icc {d : ℕ} (hd : 1 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤)
    {Rmax : ℝ} (hR : ∀ p ∈ V, pairEuclideanDist p ≤ Rmax)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ p in V, h (pairEuclideanDist p) ∂volume =
      (volume V).toReal * ∫ r in Set.Icc (0 : ℝ) Rmax, h r * pairDistanceDensity V r ∂volume := by
  rw [setIntegral_pairEuclideanDist_eq_full hd hV0 hVtop hh]
  congr 1
  have h_Ioi_map : (volume[|V]).map pairEuclideanDist (Set.Ioi Rmax) = 0 := by
    rw [Measure.map_apply measurable_pairEuclideanDist measurableSet_Ioi,
      ProbabilityTheory.cond_apply' (measurable_pairEuclideanDist measurableSet_Ioi)]
    have hempty : V ∩ (pairEuclideanDist ⁻¹' Set.Ioi Rmax) = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hV hp
      exact not_lt_of_ge (hR p hV) hp
    rw [hempty, measure_empty, mul_zero]
  have h_ae_Ioi := pairDistanceDensity_ae_zero_of_map_eq_zero hd V measurableSet_Ioi h_Ioi_map
  have h_ae_Iio := ae_restrict_of_ae_restrict_of_subset Set.Iio_subset_Iic_self
    (pairDistanceDensity_ae_zero_of_map_eq_zero hd V measurableSet_Iic
      (map_pairEuclideanDist_Iic_zero hd V))
  refine setIntegral_eq_integral_of_ae_compl_zero measurableSet_Icc ?_
  have hcompl : (Set.Icc (0 : ℝ) Rmax)ᶜ = Set.Iio (0 : ℝ) ∪ Set.Ioi Rmax := by
    ext r
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    rcases lt_or_ge r 0 with hr | hr
    · simp [hr, not_le.mpr hr]
    · simp [hr, not_lt.mpr hr]
  rw [hcompl, ae_restrict_union_iff]
  exact ⟨by filter_upwards [h_ae_Iio] with r hr; rw [hr, mul_zero],
    by filter_upwards [h_ae_Ioi] with r hr; rw [hr, mul_zero]⟩

/-- Unit-mass normalization of `pairDistanceDensity V` over $(0, \infty)$. -/
theorem integral_pairDistanceDensity_Ioi_eq_one {d : ℕ} (hd : 1 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤) :
    ∫ r in Set.Ioi (0 : ℝ), pairDistanceDensity V r ∂volume = 1 := by
  have h := setIntegral_comp_pairEuclideanDist_eq hd hV0 hVtop
    (h := fun _ ↦ (1 : ℝ)) measurable_const
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hV0, hVtop⟩)
    (h.symm.trans (mul_one _).symm)

/-- Unit-mass normalization of `pairDistanceDensity V` over $[0, R_{\max}]$ when
$\mathrm{dist}(x, y) \le R_{\max}$ on $V$. -/
theorem integral_pairDistanceDensity_Icc_eq_one {d : ℕ} (hd : 1 ≤ d)
    {V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤)
    {Rmax : ℝ} (hR : ∀ p ∈ V, pairEuclideanDist p ≤ Rmax) :
    ∫ r in Set.Icc (0 : ℝ) Rmax, pairDistanceDensity V r ∂volume = 1 := by
  have h := setIntegral_comp_pairEuclideanDist_eq_Icc hd hV0 hVtop hR
    (h := fun _ ↦ (1 : ℝ)) measurable_const
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hV0, hVtop⟩)
    (h.symm.trans (mul_one _).symm)

private lemma inter_preimage_eq_preimage_inter_image {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (V : Set α) (s : Set β) :
    V ∩ (f ⁻¹' s) = f ⁻¹' ((f '' V) ∩ s) := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨h2, h1⟩ ↦ ⟨⟨p, h2, rfl⟩, h1⟩, fun ⟨⟨_, h2, h3⟩, h1⟩ ↦ ⟨hf h3 ▸ h2, h1⟩⟩

private lemma cond_smul_image {d : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 < c) :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))[|
        Prod.map (c • ·) (c • ·) '' V] =
      (volume[|V]).map (Prod.map (c • ·) (c • ·)) := by
  let E := EuclideanSpace ℝ (Fin d)
  set e1 : E ≃ᵐ E := (Homeomorph.smul (isUnit_iff_ne_zero.2 hc.ne').unit).toMeasurableEquiv
  set e : (E × E) ≃ᵐ (E × E) := e1.prodCongr e1
  have he_coe : (e : E × E → E × E) = Prod.map (c • ·) (c • ·) := rfl
  have hmap_e1 : Measure.map e1 (volume : Measure E) =
      ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • (volume : Measure E) :=
    Measure.map_addHaar_smul volume hc.ne'
  set α : ℝ≥0∞ := ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹|
  have hα0 : α ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr
    (inv_ne_zero (pow_ne_zero _ hc.ne')))).ne'
  have hαtop : α ≠ ⊤ := ENNReal.ofReal_ne_top
  set β : ℝ≥0∞ := α * α
  have hβ0 : β ≠ 0 := mul_ne_zero hα0 hα0
  have hβtop : β ≠ ⊤ := ENNReal.mul_ne_top hαtop hαtop
  have hmap_e : Measure.map e (volume : Measure (E × E)) = β • volume := by
    rw [Measure.volume_eq_prod]
    change Measure.map (Prod.map e1 e1) (volume.prod volume) = β • (volume.prod volume)
    rw [← Measure.map_prod_map volume volume e1.measurable e1.measurable, hmap_e1,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hvol_pre : ∀ s : Set (E × E), volume (e ⁻¹' s) = β * volume s := fun s ↦ by
    rw [← e.map_apply s, hmap_e, smul_apply, smul_eq_mul]
  have hvol_img : volume (e '' V) = β⁻¹ * volume V := by
    have h1 : volume V = volume (e ⁻¹' (e '' V)) := by rw [e.preimage_image]
    rw [hvol_pre] at h1
    rw [h1, ← mul_assoc, ENNReal.inv_mul_cancel hβ0 hβtop, one_mul]
  rw [← he_coe]
  ext s hs
  rw [e.map_apply s, ProbabilityTheory.cond_apply' hs,
    ProbabilityTheory.cond_apply' (e.measurable hs), hvol_img,
    inter_preimage_eq_preimage_inter_image e.injective V s,
    Set.inter_comm (e '' V) s, hvol_pre,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hβtop))
      (Or.inl (ENNReal.inv_ne_top.mpr hβ0)), inv_inv]
  ring

/-- Homothety scaling law for `pairDistanceDensity` under dilation $(x, y) \mapsto (cx, cy)$ with
$c > 0$. -/
theorem pairDistanceDensity_smul_ae {d : ℕ} (hd : 1 ≤ d)
    (V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 < c) :
    pairDistanceDensity (Prod.map (c • ·) (c • ·) '' V) =ᵐ[volume]
      fun r ↦ c⁻¹ * pairDistanceDensity V (c⁻¹ * r) := by
  -- Step 1: Push the uniform measure on `T '' V` forward to a radial dilation of the pushforward.
  let E := EuclideanSpace ℝ (Fin d)
  let T : (E × E) → (E × E) := Prod.map (c • ·) (c • ·)
  have hT_meas : Measurable T := (measurable_const_smul c).prodMap (measurable_const_smul c)
  have h_comp : pairEuclideanDist ∘ T = (c * ·) ∘ pairEuclideanDist := by
    ext p; exact pairEuclideanDist_smul_of_nonneg hc.le p
  have h_push : (volume[|T '' V]).map pairEuclideanDist =
      ((volume[|V]).map pairEuclideanDist).map (c * ·) := by
    rw [cond_smul_image V hc, Measure.map_map measurable_pairEuclideanDist hT_meas, h_comp,
      ← Measure.map_map (measurable_const_mul c) measurable_pairEuclideanDist]
  -- Step 2: Express the dilated pushforward as a Lebesgue density via change of variables `u = cr`.
  set mc : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hmc_coe : (mc : ℝ → ℝ) = (c * ·) := rfl
  have hmc_symm : (mc.symm : ℝ → ℝ) = (c⁻¹ * ·) := rfl
  have h_map_vol : Measure.map mc (volume : Measure ℝ) = ENNReal.ofReal c⁻¹ • volume := by
    simpa [mc, smul_eq_mul, abs_of_pos hc] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  set g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (pairDistanceDensity V r)
  set h : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (c⁻¹ * pairDistanceDensity V (c⁻¹ * r))
  have hh_meas : Measurable h :=
    (((measurable_pairDistanceDensity V).comp
      (measurable_const_mul c⁻¹)).const_mul c⁻¹).ennreal_ofReal
  have h_with : (volume[|T '' V]).map pairEuclideanDist =
      volume.withDensity h := by
    rw [h_push, map_pairEuclideanDist_eq_withDensity hd V]
    ext A hA
    rw [← hmc_coe, mc.map_apply A, withDensity_apply _ (mc.measurable hA),
      withDensity_apply _ hA, ← lintegral_indicator (mc.measurable hA)]
    have hind : (mc ⁻¹' A).indicator g = fun x ↦ A.indicator (g ∘ mc.symm) (mc x) := by
      ext x
      by_cases hx : mc x ∈ A <;> simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [hind, ← mc.measurableEmbedding.lintegral_map (A.indicator (g ∘ mc.symm)),
      h_map_vol, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ (((measurable_pairDistanceDensity V).ennreal_ofReal.comp
        mc.symm.measurable).indicator hA)]
    have h_ind_eq : (fun y ↦ ENNReal.ofReal c⁻¹ * A.indicator (g ∘ mc.symm) y) =
        A.indicator h := by
      ext y
      by_cases hy : y ∈ A <;> simp [hy, hmc_symm, g, h, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    rw [h_ind_eq, lintegral_indicator hA]
  -- Step 3: Recover a.e. equality of Radon–Nikodým densities.
  have h_rn : ((volume[|T '' V]).map pairEuclideanDist).rnDeriv volume =ᵐ[volume] h := by
    rw [h_with]; exact Measure.rnDeriv_withDensity volume hh_meas
  filter_upwards [h_rn] with r hr
  rw [pairDistanceDensity_apply]
  change (((volume[|T '' V]).map pairEuclideanDist).rnDeriv volume r).toReal = _
  rw [hr]
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc.le) (pairDistanceDensity_nonneg V _))

/-! ### Six-Coordinate Bridge, Unit-Cube Witness, and Zero-Dimension Sharpness -/

/-- Volume-preserving measurable splitting between $\mathbb{R}^{d+d}$ and
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose] def splitEuclideanPair (d : ℕ) :
    (Fin (d + d) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (d + d) ↦ ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ))).trans
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

/-- Forward coordinate formula for `splitEuclideanPair`. -/
@[simp, grind =]
theorem splitEuclideanPair_apply (d : ℕ) (x : Fin (d + d) → ℝ) :
    splitEuclideanPair d x =
      (WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.castAdd d i)),
        WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.natAdd d i))) := by
  ext i <;> rfl

/-- Inverse `Fin.append` formula for `splitEuclideanPair`. -/
@[simp, grind =]
theorem splitEuclideanPair_symm_apply (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (splitEuclideanPair d).symm p = Fin.append p.1.ofLp p.2.ofLp := by
  rw [(splitEuclideanPair d).symm_apply_eq, splitEuclideanPair_apply]
  ext i <;> simp only [Fin.append_left, Fin.append_right]

/-- `splitEuclideanPair d` preserves Lebesgue measure on $\mathbb{R}^{d+d}$. -/
theorem volume_preserving_splitEuclideanPair (d : ℕ) :
    MeasurePreserving (splitEuclideanPair d) volume volume := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + d) ↦ ℝ) finSumFinEquiv).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_toLp (Fin d)).prod (PiLp.volume_preserving_toLp (Fin d))
  exact h3.comp (h2.comp h1)

/-- Volume-preserving measurable splitting between $\mathbb{R}^6$ and
$\mathbb{R}^3 \times \mathbb{R}^3$. -/
abbrev splitEuclideanPair6 :
    (Fin 6 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  splitEuclideanPair 3

/-- Euclidean interparticle distance on $\mathbb{R}^6 \cong \mathbb{R}^3 \times \mathbb{R}^3$. -/
@[expose] def pairEuclideanDist6 (x : Fin 6 → ℝ) : ℝ := pairEuclideanDist (splitEuclideanPair6 x)

/-- Coordinate-splitting evaluation of `pairEuclideanDist6` via `WithLp.equiv 2 (Fin 3 → ℝ)`. -/
theorem pairEuclideanDist6_apply (x : Fin 6 → ℝ) :
    pairEuclideanDist6 x =
      dist ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i : Fin 3 ↦ x (Fin.castAdd 3 i)))
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i : Fin 3 ↦ x (Fin.natAdd 3 i))) := rfl

/-- Squared Euclidean interparticle distance in coordinates $(x_0, x_1, x_2, x_3, x_4, x_5)$. -/
theorem pairEuclideanDist6_sq (x : Fin 6 → ℝ) :
    pairEuclideanDist6 x ^ 2 = (x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2 + (x 2 - x 5) ^ 2 := by
  change pairEuclideanDist (splitEuclideanPair6 x) ^ 2 = _
  rw [splitEuclideanPair_apply, pairEuclideanDist_apply,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  rfl

/-- `pairEuclideanDist6` is Borel measurable on $\mathbb{R}^6$. -/
@[fun_prop]
theorem measurable_pairEuclideanDist6 : Measurable pairEuclideanDist6 :=
  measurable_pairEuclideanDist.comp splitEuclideanPair6.measurable

/-- Radial distance density of $V \subset \mathbb{R}^6$ via the $\mathbb{R}^3 \times \mathbb{R}^3$
splitting. -/
@[expose] def pairDistanceDensity6 (V : Set (Fin 6 → ℝ)) : ℝ → ℝ :=
  pairDistanceDensity (splitEuclideanPair6 '' V)

/-- Pointwise evaluation of `pairDistanceDensity6`. -/
theorem pairDistanceDensity6_apply (V : Set (Fin 6 → ℝ)) (r : ℝ) :
    pairDistanceDensity6 V r = pairDistanceDensity (splitEuclideanPair6 '' V) r := rfl

/-- `pairDistanceDensity6` is everywhere nonnegative. -/
theorem pairDistanceDensity6_nonneg (V : Set (Fin 6 → ℝ)) (r : ℝ) : 0 ≤ pairDistanceDensity6 V r :=
  pairDistanceDensity_nonneg _ _

/-- `pairDistanceDensity6 V` is Borel measurable. -/
@[fun_prop]
theorem measurable_pairDistanceDensity6 (V : Set (Fin 6 → ℝ)) :
    Measurable (pairDistanceDensity6 V) := measurable_pairDistanceDensity _

private lemma map_equiv_cond {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (V : Set α) :
    (μ[|V]).map e = ν[|e '' V] := by
  have himg_eq : e '' V = e.symm ⁻¹' V := e.toEquiv.image_eq_preimage_symm V
  have hvol_img : ν (e '' V) = μ V := by
    rw [himg_eq]
    exact (he.symm e).measure_preimage_emb e.symm.measurableEmbedding V
  ext s hs
  rw [e.map_apply s, ProbabilityTheory.cond_apply' hs,
    ProbabilityTheory.cond_apply' (e.measurable hs), hvol_img,
    inter_preimage_eq_preimage_inter_image e.injective V s,
    Set.inter_comm (e '' V) s,
    he.measure_preimage_emb e.measurableEmbedding (s ∩ (e '' V))]

private lemma volume_image_splitEuclideanPair6 (V : Set (Fin 6 → ℝ)) :
    volume (splitEuclideanPair6 '' V) = volume V := by
  have himg : splitEuclideanPair6 '' V = splitEuclideanPair6.symm ⁻¹' V :=
    (splitEuclideanPair 3).toEquiv.image_eq_preimage_symm V
  rw [himg]
  exact ((volume_preserving_splitEuclideanPair 3).symm splitEuclideanPair6).measure_preimage_emb
    splitEuclideanPair6.symm.measurableEmbedding V

private lemma map_pairEuclideanDist6_eq (V : Set (Fin 6 → ℝ)) :
    (volume[|V]).map pairEuclideanDist6 =
      (volume[|splitEuclideanPair6 '' V]).map pairEuclideanDist := by
  have hcomp : pairEuclideanDist6 = pairEuclideanDist ∘ splitEuclideanPair6 := rfl
  rw [hcomp, ← Measure.map_map measurable_pairEuclideanDist splitEuclideanPair6.measurable,
    map_equiv_cond splitEuclideanPair6 (volume_preserving_splitEuclideanPair 3) V]

/-- Absolute continuity of the interparticle distance pushforward for subsets of $\mathbb{R}^6$. -/
theorem absCont_map_pairEuclideanDist6_cond (V : Set (Fin 6 → ℝ)) :
    (volume[|V]).map pairEuclideanDist6 ≪ (volume : Measure ℝ) := by
  rw [map_pairEuclideanDist6_eq]
  exact absCont_map_pairEuclideanDist_cond (by omega) (splitEuclideanPair6 '' V)

/-- Density representation of the interparticle distance pushforward on $\mathbb{R}^6$. -/
theorem map_pairEuclideanDist6_eq_withDensity (V : Set (Fin 6 → ℝ)) :
    (volume[|V]).map pairEuclideanDist6 =
      volume.withDensity (fun r ↦ ENNReal.ofReal (pairDistanceDensity6 V r)) := by
  rw [map_pairEuclideanDist6_eq]
  exact map_pairEuclideanDist_eq_withDensity (by omega) (splitEuclideanPair6 '' V)

/-- One-dimensional integral reduction over $(0, \infty)$ for measurable functions of
`pairEuclideanDist6` on $V \subset \mathbb{R}^6$. -/
theorem setIntegral_comp_pairEuclideanDist6_eq {V : Set (Fin 6 → ℝ)}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x in V, h (pairEuclideanDist6 x) ∂volume =
      (volume V).toReal * ∫ r in Set.Ioi (0 : ℝ), h r * pairDistanceDensity6 V r ∂volume := by
  have hvol := volume_image_splitEuclideanPair6 V
  have hred := setIntegral_comp_pairEuclideanDist_eq (d := 3) (by omega)
    (hvol ▸ hV0) (hvol ▸ hVtop) hh
  rw [hvol] at hred
  change _ = (volume V).toReal * ∫ r in Set.Ioi (0 : ℝ), h r *
      pairDistanceDensity (splitEuclideanPair6 '' V) r ∂volume
  rw [← hred, (volume_preserving_splitEuclideanPair 3).setIntegral_image_emb
      splitEuclideanPair6.measurableEmbedding (fun p ↦ h (pairEuclideanDist p)) V]
  rfl

/-- One-dimensional integral reduction over $[0, R_{\max}]$ for measurable functions of
`pairEuclideanDist6` on $V \subset \mathbb{R}^6$. -/
theorem setIntegral_comp_pairEuclideanDist6_eq_Icc {V : Set (Fin 6 → ℝ)}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤)
    {Rmax : ℝ} (hR : ∀ x ∈ V, pairEuclideanDist6 x ≤ Rmax)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x in V, h (pairEuclideanDist6 x) ∂volume =
      (volume V).toReal * ∫ r in Set.Icc (0 : ℝ) Rmax, h r * pairDistanceDensity6 V r ∂volume := by
  have hvol := volume_image_splitEuclideanPair6 V
  have hR' : ∀ p ∈ splitEuclideanPair6 '' V, pairEuclideanDist p ≤ Rmax := by
    rintro p ⟨x, hx, rfl⟩
    exact hR x hx
  have hred := setIntegral_comp_pairEuclideanDist_eq_Icc (d := 3) (by omega)
    (hvol ▸ hV0) (hvol ▸ hVtop) hR' hh
  rw [hvol] at hred
  change _ = (volume V).toReal * ∫ r in Set.Icc (0 : ℝ) Rmax, h r *
      pairDistanceDensity (splitEuclideanPair6 '' V) r ∂volume
  rw [← hred, (volume_preserving_splitEuclideanPair 3).setIntegral_image_emb
      splitEuclideanPair6.measurableEmbedding (fun p ↦ h (pairEuclideanDist p)) V]
  rfl

/-- Unit-mass normalization of `pairDistanceDensity6 V` over $(0, \infty)$. -/
theorem integral_pairDistanceDensity6_Ioi_eq_one {V : Set (Fin 6 → ℝ)}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤) :
    ∫ r in Set.Ioi (0 : ℝ), pairDistanceDensity6 V r ∂volume = 1 := by
  have h := setIntegral_comp_pairEuclideanDist6_eq hV0 hVtop
    (h := fun _ ↦ (1 : ℝ)) measurable_const
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hV0, hVtop⟩)
    (h.symm.trans (mul_one _).symm)

/-- Unit-mass normalization of `pairDistanceDensity6 V` over $[0, R_{\max}]$. -/
theorem integral_pairDistanceDensity6_Icc_eq_one {V : Set (Fin 6 → ℝ)}
    (hV0 : volume V ≠ 0) (hVtop : volume V ≠ ⊤)
    {Rmax : ℝ} (hR : ∀ x ∈ V, pairEuclideanDist6 x ≤ Rmax) :
    ∫ r in Set.Icc (0 : ℝ) Rmax, pairDistanceDensity6 V r ∂volume = 1 := by
  have h := setIntegral_comp_pairEuclideanDist6_eq_Icc hV0 hVtop hR
    (h := fun _ ↦ (1 : ℝ)) measurable_const
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hV0, hVtop⟩)
    (h.symm.trans (mul_one _).symm)

/-- Homothety scaling law for `pairDistanceDensity6` under dilation $x \mapsto c x$ ($c > 0$). -/
theorem pairDistanceDensity6_smul_ae (V : Set (Fin 6 → ℝ)) {c : ℝ} (hc : 0 < c) :
    pairDistanceDensity6 ((c • ·) '' V) =ᵐ[volume]
      fun r ↦ c⁻¹ * pairDistanceDensity6 V (c⁻¹ * r) := by
  have himg : splitEuclideanPair6 '' ((c • ·) '' V) =
      Prod.map (c • ·) (c • ·) '' (splitEuclideanPair6 '' V) := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, hxy⟩, rfl⟩
      exact ⟨splitEuclideanPair6 x, ⟨x, hx, rfl⟩, by rw [← hxy]; ext i <;> rfl⟩
    · rintro ⟨_, ⟨x, hx, hxq⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, by rw [← hxq]; ext i <;> rfl⟩
  change pairDistanceDensity (splitEuclideanPair6 '' ((c • ·) '' V)) =ᵐ[volume] _
  rw [himg]
  exact pairDistanceDensity_smul_ae (by omega) (splitEuclideanPair6 '' V) hc

private def unitCubePair3 : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)) ×ˢ
    (WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1))

private lemma volume_unitCubePair3 : volume unitCubePair3 = 1 := by
  have hcube : volume (WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) :
      Set (EuclideanSpace ℝ (Fin 3))) = 1 := by
    rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp
  change volume (_ ×ˢ _) = 1
  rw [Measure.volume_eq_prod, Measure.prod_prod, hcube, one_mul]

private lemma pairEuclideanDist_unitCubePair3_le :
    ∀ p ∈ unitCubePair3, pairEuclideanDist p ≤ √3 := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [pairEuclideanDist_apply, EuclideanSpace.dist_eq]
  calc
    √(∑ i : Fin 3, dist (x i) (y i) ^ 2)
      ≤ √(∑ _ : Fin 3, (1 : ℝ)) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hxi : x i ∈ Set.Icc (0 : ℝ) 1 := hx i trivial
          have hyi : y i ∈ Set.Icc (0 : ℝ) 1 := hy i trivial
          rw [Real.dist_eq, sq_abs]
          have h1 : -1 ≤ x i - y i := by linarith [hxi.1, hyi.2]
          have h2 : x i - y i ≤ 1 := by linarith [hxi.2, hyi.1]
          nlinarith
    _ = √3 := by simp

example :
    ∫ r in Set.Icc (0 : ℝ) (√3), pairDistanceDensity unitCubePair3 r ∂volume = 1 :=
  integral_pairDistanceDensity_Icc_eq_one (d := 3) (by omega)
    (by simp [volume_unitCubePair3]) (by simp [volume_unitCubePair3])
    pairEuclideanDist_unitCubePair3_le

/-- Sharpness counterexample in dimension $d = 0$: on
`EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)`, `pairEuclideanDist` is identically $0$, so
the pushforward of `volume[|Set.univ]` is a Dirac mass at $0$ and fails absolute continuity with
respect to one-dimensional Lebesgue measure. -/
theorem not_absCont_map_pairEuclideanDist_fin_zero :
    ¬ (((volume : Measure (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)))[|Set.univ]).map
        pairEuclideanDist ≪ (volume : Measure ℝ)) := by
  intro habs
  have hmap0 := habs (Real.volume_singleton (a := 0))
  have huniv :
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [volume_euclideanSpace_eq_dirac (Fin 0)]
  have hunif :
      (volume : Measure (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)))[|Set.univ] =
        volume := by
    rw [ProbabilityTheory.cond, huniv, inv_one, one_smul, Measure.restrict_univ]
  rw [hunif, Measure.map_apply measurable_pairEuclideanDist (measurableSet_singleton 0)] at hmap0
  have hpre : (pairEuclideanDist (d := 0)) ⁻¹' {0} = Set.univ := by
    ext p
    change dist p.1 p.2 ∈ ({0} : Set ℝ) ↔ p ∈ Set.univ
    simp [Subsingleton.elim p.1 0, Subsingleton.elim p.2 0]
  rw [hpre, huniv] at hmap0
  exact one_ne_zero hmap0

end

end PaperLib.MeasureTheory
