module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Steering Sequences, Subset Browder Demiclosedness, and Cyclic Halpern--Bauschke Convergence

This module develops steering-sequence analysis, subset-domain weak closedness and Browder
demiclosedness on closed convex subsets of real inner product spaces, cyclic compositions and
cyclic Halpern (HLWB) iterations, and Bauschke's strong convergence theorem to the nearest-point
projection onto the common fixed-point locus, together with its single-operator Halpern--Wittmann
specialization on closed convex subsets:

- **Steering sequences**: `IsSteeringSeq`, its complete characterization and infinite-product
  divergence criterion `not_summable_iff_tendsto_prod_one_sub_zero` on $[0, 1)$, shifted
  variation summability `IsSteeringSeq.summable_abs_sub_add`, the canonical harmonic sequence
  `isSteeringSeq_one_div_succ`, and non-steering witnesses (`not_isSteeringSeq_zero`,
  `not_isSteeringSeq_one`).
- **Subset-domain weak closedness and Browder demiclosedness**: weak sequential closedness of
  norm-closed convex sets (`mem_of_tendsto_toWeakSpace_of_isClosed_convex`), Browder's
  demiclosedness principle on closed convex subsets (`browder_demiclosed_on`), and the
  zero-residual fixed-point specialization
  `mem_fixedPointsOn_of_tendsto_toWeakSpace_of_tendsto_sub_zero`.
- **Cyclic composition and cyclic Halpern iteration**: `cyclicCompose`, `cyclicHalpernIter`,
  invariant-domain and nonexpansiveness preservation (`mapsTo_cyclicCompose`,
  `isNonexpansiveOn_cyclicCompose`, `cyclicHalpernIter_mem`), and the $m = 1$ bridge to
  `MonotoneOperator.halpernIter` (`cyclicHalpernIter_one_eq_halpernIter`).
- **Strong convergence theorems**: Bauschke's cyclic Halpern--Bauschke theorem on closed convex
  subsets (`tendsto_cyclicHalpernIter_nearestPointProj_on`), its single-operator
  Halpern--Wittmann specialization (`tendsto_halpernIter_nearestPointProj_on`), and a concrete
  two-operator cyclic clamping witness on $\mathbb{R}$
  (`tendsto_cyclicHalpernIter_proj_Icc_witness`).

## Main declarations

- `IsSteeringSeq`, `isSteeringSeq_def`, `isSteeringSeq_iff`, `IsSteeringSeq.nonneg`,
  `IsSteeringSeq.le_one`, `IsSteeringSeq.tendsto_zero`, `IsSteeringSeq.not_summable`,
  `IsSteeringSeq.summable_abs_sub`, `IsSteeringSeq.tendsto_sum_atTop`,
  `IsSteeringSeq.tendsto_prod_one_sub_zero`, `not_summable_iff_tendsto_prod_one_sub_zero`,
  `IsSteeringSeq.summable_abs_sub_add`, `isSteeringSeq_one_div_succ`, `not_isSteeringSeq_zero`,
  `not_isSteeringSeq_one`
- `mem_of_tendsto_toWeakSpace_of_isClosed_convex`, `browder_demiclosed_on`,
  `mem_fixedPointsOn_of_tendsto_toWeakSpace_of_tendsto_sub_zero`
- `cyclicCompose`, `cyclicCompose_def`, `cyclicCompose_zero`, `cyclicCompose_succ`,
  `cyclicCompose_mod_left`, `mapsTo_cyclicCompose`, `isNonexpansiveOn_cyclicCompose`
- `cyclicHalpernIter`, `cyclicHalpernIter_def`, `cyclicHalpernIter_zero`,
  `cyclicHalpernIter_succ`, `cyclicHalpernIter_mem`, `cyclicHalpernIter_one_eq_halpernIter`,
  `cyclicCompose_sub_iter_norm_le`
- `tendsto_cyclicHalpernIter_nearestPointProj_on`, `tendsto_halpernIter_nearestPointProj_on`,
  `tendsto_cyclicHalpernIter_proj_Icc_witness`
-/

@[expose] public section

open Bornology Filter Finset Set Topology
open scoped InnerProductSpace

section SteeringSequences

/-- A real sequence $(\lambda_k)_{k \in \mathbb{N}}$ is a *steering sequence* if
$\lambda_k \in [0, 1]$ for all $k$, $\lambda_k \to 0$, $\sum_{k=0}^\infty \lambda_k = \infty$,
and $\sum_{k=0}^\infty |\lambda_{k+1} - \lambda_k| < \infty$. -/
def IsSteeringSeq (lam : ℕ → ℝ) : Prop :=
  (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
    Filter.Tendsto lam Filter.atTop (nhds 0) ∧
    ¬ Summable lam ∧
    Summable (fun k ↦ |lam (k + 1) - lam k|)

/-- Definitional equality for `IsSteeringSeq`. -/
theorem isSteeringSeq_def (lam : ℕ → ℝ) :
    IsSteeringSeq lam =
      ((∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        ¬ Summable lam ∧
        Summable (fun k ↦ |lam (k + 1) - lam k|)) := rfl

/-- Unfolding characterization of `IsSteeringSeq`. -/
@[simp, grind =]
theorem isSteeringSeq_iff {lam : ℕ → ℝ} :
    IsSteeringSeq lam ↔
      (∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        ¬ Summable lam ∧
        Summable (fun k ↦ |lam (k + 1) - lam k|) := Iff.rfl

/-- Every term of a steering sequence is nonnegative. -/
theorem IsSteeringSeq.nonneg {lam : ℕ → ℝ} (h : IsSteeringSeq lam) (k : ℕ) : 0 ≤ lam k :=
  (h.1 k).1

/-- Every term of a steering sequence is at most $1$. -/
theorem IsSteeringSeq.le_one {lam : ℕ → ℝ} (h : IsSteeringSeq lam) (k : ℕ) : lam k ≤ 1 :=
  (h.1 k).2

/-- A steering sequence converges to $0$. -/
theorem IsSteeringSeq.tendsto_zero {lam : ℕ → ℝ} (h : IsSteeringSeq lam) :
    Filter.Tendsto lam Filter.atTop (nhds 0) :=
  h.2.1

/-- A steering sequence is not summable. -/
theorem IsSteeringSeq.not_summable {lam : ℕ → ℝ} (h : IsSteeringSeq lam) : ¬ Summable lam :=
  h.2.2.1

/-- Successive differences of a steering sequence have summable absolute values. -/
theorem IsSteeringSeq.summable_abs_sub {lam : ℕ → ℝ} (h : IsSteeringSeq lam) :
    Summable (fun k ↦ |lam (k + 1) - lam k|) :=
  h.2.2.2

/-- Partial sums of a steering sequence diverge to $+\infty$. -/
theorem IsSteeringSeq.tendsto_sum_atTop {lam : ℕ → ℝ} (h : IsSteeringSeq lam) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, lam k) Filter.atTop Filter.atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg h.nonneg).mp h.not_summable

private lemma tendsto_prod_one_sub_zero_of_mem_Icc_of_not_summable {lam : ℕ → ℝ}
    (hIcc : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1) (hnsum : ¬ Summable lam) :
    Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - lam k)) Filter.atTop (nhds 0) := by
  have hsum_top : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, lam k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hIcc k).1).mp hnsum
  have hexp_zero :
      Filter.Tendsto (fun n ↦ Real.exp (-∑ k ∈ Finset.range n, lam k)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
  refine squeeze_zero (fun n ↦ Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hIcc k).2)
    (fun n ↦ ?_) hexp_zero
  calc ∏ k ∈ Finset.range n, (1 - lam k)
      ≤ ∏ k ∈ Finset.range n, Real.exp (-lam k) :=
        Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (hIcc k).2) fun k _ ↦ by
          simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-lam k)
    _ = Real.exp (∑ k ∈ Finset.range n, -lam k) := (Real.exp_sum _ _).symm
    _ = Real.exp (-∑ k ∈ Finset.range n, lam k) := by rw [Finset.sum_neg_distrib]

/-- For any steering sequence $(\lambda_k)$, the infinite product
$\prod_{k=0}^{n-1} (1 - \lambda_k)$ converges to $0$. -/
theorem IsSteeringSeq.tendsto_prod_one_sub_zero {lam : ℕ → ℝ} (h : IsSteeringSeq lam) :
    Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - lam k)) Filter.atTop (nhds 0) :=
  tendsto_prod_one_sub_zero_of_mem_Icc_of_not_summable h.1 h.not_summable

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
  have hexp_neg_one : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2
  have hcomb : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (-1 : ℝ) = -2 * x := by
    simp only [smul_eq_mul]; ring
  rw [hcomb, Real.exp_zero] at hconv
  simp only [smul_eq_mul] at hconv
  nlinarith

/-- For a sequence $\lambda : \mathbb{N} \to [0, 1)$ with $\lambda_k \to 0$, divergence of the
series $\sum_{k=0}^\infty \lambda_k$ is equivalent to convergence of the partial products
$\prod_{k=0}^{n-1} (1 - \lambda_k)$ to $0$. -/
theorem not_summable_iff_tendsto_prod_one_sub_zero {lam : ℕ → ℝ}
    (hIco : ∀ k, lam k ∈ Set.Ico (0 : ℝ) 1)
    (hzero : Filter.Tendsto lam Filter.atTop (nhds 0)) :
    ¬ Summable lam ↔
      Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - lam k)) Filter.atTop (nhds 0) := by
  refine ⟨fun hnsum ↦ tendsto_prod_one_sub_zero_of_mem_Icc_of_not_summable
    (fun k ↦ ⟨(hIco k).1, (hIco k).2.le⟩) hnsum, fun hprod hsum ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 (1 / 2) (by norm_num))
  let c₀ : ℝ := ∏ k ∈ Finset.range N, (1 - lam k)
  have hc₀_pos : 0 < c₀ := Finset.prod_pos fun k _ ↦ sub_pos.mpr (hIco k).2
  let S : ℝ := ∑' k, lam k
  have hlower : ∀ n ≥ N, c₀ * Real.exp (-2 * S) ≤ ∏ k ∈ Finset.range n, (1 - lam k) := fun n hn ↦ by
    have hsplit : ∏ k ∈ Finset.range n, (1 - lam k) =
        c₀ * ∏ i ∈ Finset.range (n - N), (1 - lam (N + i)) := by
      rw [← Finset.prod_range_add (fun k ↦ 1 - lam k) N (n - N), Nat.add_sub_of_le hn]
    have hexp_prod :
        Real.exp (-2 * ∑ i ∈ Finset.range (n - N), lam (N + i)) ≤
          ∏ i ∈ Finset.range (n - N), (1 - lam (N + i)) := by
      calc Real.exp (-2 * ∑ i ∈ Finset.range (n - N), lam (N + i))
          = Real.exp (∑ i ∈ Finset.range (n - N), (-2 * lam (N + i))) := by
              rw [Finset.mul_sum]
        _ = ∏ i ∈ Finset.range (n - N), Real.exp (-2 * lam (N + i)) := Real.exp_sum _ _
        _ ≤ ∏ i ∈ Finset.range (n - N), (1 - lam (N + i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
              exp_neg_two_mul_le_one_sub (hIco (N + i)).1
                (hN (N + i) (Nat.le_add_right N i)).le
    have hsum_le : ∑ i ∈ Finset.range (n - N), lam (N + i) ≤ S := by
      have h1 : ∑ i ∈ Finset.range (n - N), lam (N + i) ≤ ∑ k ∈ Finset.range n, lam k := by
        have hpart := Finset.sum_range_add lam N (n - N)
        rw [Nat.add_sub_of_le hn] at hpart
        have hpref_nn : 0 ≤ ∑ k ∈ Finset.range N, lam k :=
          Finset.sum_nonneg fun k _ ↦ (hIco k).1
        linarith
      exact h1.trans (hsum.sum_le_tsum (Finset.range n) fun k _ ↦ (hIco k).1)
    have hexp_le : Real.exp (-2 * S) ≤ Real.exp (-2 * ∑ i ∈ Finset.range (n - N), lam (N + i)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (hexp_le.trans hexp_prod) hc₀_pos.le
  have hle_zero : c₀ * Real.exp (-2 * S) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hprod
      (eventually_atTop.mpr ⟨N, hlower⟩)
  have hpos : 0 < c₀ * Real.exp (-2 * S) := mul_pos hc₀_pos (Real.exp_pos _)
  linarith

/-- For every fixed shift $m \in \mathbb{N}$, a steering sequence satisfies
$\sum_{k=0}^\infty |\lambda_{k+m} - \lambda_k| < \infty$. -/
theorem IsSteeringSeq.summable_abs_sub_add {lam : ℕ → ℝ} (h : IsSteeringSeq lam) (m : ℕ) :
    Summable (fun k ↦ |lam (k + m) - lam k|) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : Summable (fun k ↦ |lam (k + m + 1) - lam (k + m)|) := by
      simpa only [add_comm m _, add_assoc] using (summable_nat_add_iff m).mpr h.summable_abs_sub
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hshift.add ih)
    simpa only [add_assoc] using abs_sub_le (lam (k + m + 1)) (lam (k + m)) (lam k)

/-- The canonical harmonic sequence $\lambda_k = 1 / (k + 1)$ is a steering sequence. -/
theorem isSteeringSeq_one_div_succ : IsSteeringSeq (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  refine ⟨fun k ↦ ⟨by positivity, ?_⟩, tendsto_one_div_add_atTop_nhds_zero_nat, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have heq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) = fun k ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := by
      ext k; simp [one_div]
    rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1]
    exact Real.not_summable_natCast_inv
  · have hinv2 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
      have hp := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num))
      simpa only [Nat.cast_add, Nat.cast_one] using hp
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hinv2
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hsub : 1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / ((k : ℝ) + 1) =
        -(1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      push_cast; field_simp; ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The constant zero sequence is not a steering sequence. -/
theorem not_isSteeringSeq_zero : ¬ IsSteeringSeq (fun _ : ℕ ↦ (0 : ℝ)) := fun h ↦
  h.not_summable summable_zero

/-- The constant one sequence is not a steering sequence. -/
theorem not_isSteeringSeq_one : ¬ IsSteeringSeq (fun _ : ℕ ↦ (1 : ℝ)) := fun h ↦ by
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_zero
  norm_num at h10

end SteeringSequences

section WeakClosedAndBrowderOn

/-- Every norm-closed convex subset of a real normed space is weakly sequentially closed. -/
theorem mem_of_tendsto_toWeakSpace_of_isClosed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {x : ℕ → E} (hx_mem : ∀ n, x n ∈ D) {xStar : E}
    (hx_weak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop
      (nhds (toWeakSpace ℝ E xStar))) :
    xStar ∈ D := by
  by_contra hx_notMem
  obtain ⟨f, u, hfxStar, hfu⟩ := geometric_hahn_banach_point_closed hD_conv hD_closed hx_notMem
  have hfx : Filter.Tendsto (fun n ↦ f (x n)) atTop (nhds (f xStar)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) f
  have hle : u ≤ f xStar :=
    ge_of_tendsto hfx (Eventually.of_forall fun n ↦ (hfu (x n) (hx_mem n)).le)
  linarith

/-- **Subset-domain Browder demiclosedness principle**: if $D \subseteq H$ is closed and convex
in a real inner product space $H$, $S : H \to H$ is nonexpansive on $D$, $(x_n) \subset D$
converges weakly to $x^*$, and $x_n - S(x_n) \to y$ strongly, then $x^* \in D$ and
$x^* - S(x^*) = y$. -/
theorem browder_demiclosed_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {S : H → H} (hS : IsNonexpansiveOn D S)
    {x : ℕ → H} (hx_mem : ∀ n, x n ∈ D) {xStar y : H}
    (hx_weak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) Filter.atTop
      (nhds (toWeakSpace ℝ H xStar)))
    (hy : Filter.Tendsto (fun n ↦ x n - S (x n)) Filter.atTop (nhds y)) :
    xStar ∈ D ∧ xStar - S xStar = y := by
  have hxStar_mem : xStar ∈ D :=
    mem_of_tendsto_toWeakSpace_of_isClosed_convex hD_closed hD_conv hx_mem hx_weak
  refine ⟨hxStar_mem, ?_⟩
  let S' : H → H := fun u ↦ S u + y
  have hS'_bound : ∀ n : ℕ, ‖S' (x n) - S' xStar‖ ≤ ‖x n - xStar‖ := fun n ↦ by
    have hsub : S' (x n) - S' xStar = S (x n) - S xStar := by dsimp only [S']; abel
    rw [hsub]
    exact hS (hx_mem n) hxStar_mem
  let r : ℕ → H := fun n ↦ x n - S' (x n)
  have hr : Filter.Tendsto (fun n ↦ ‖r n‖) atTop (nhds 0) := by
    have hr_sub : ∀ n, r n = (x n - S (x n)) - y := fun n ↦ by dsimp only [r, S']; abel
    simp_rw [hr_sub]; simpa using (hy.sub (tendsto_const_nhds (x := y))).norm
  have hstep : ∀ n : ℕ, ‖xStar - S' xStar‖ ^ 2 ≤
      ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - xStar‖ - 2 * ⟪x n - xStar, xStar - S' xStar⟫_ℝ := fun n ↦ by
    have h1 : x n - S' xStar = r n + (S' (x n) - S' xStar) := by dsimp only [r]; abel
    have hupper : ‖x n - S' xStar‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - xStar‖ + ‖x n - xStar‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
      have hcs : ⟪r n, S' (x n) - S' xStar⟫_ℝ ≤ ‖r n‖ * ‖x n - xStar‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hS'_bound n) (norm_nonneg _))
      have hnsq : ‖S' (x n) - S' xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hS'_bound n) 2
      linarith
    have h2 : x n - S' xStar = (x n - xStar) + (xStar - S' xStar) := by abel
    have hlower : ‖x n - S' xStar‖ ^ 2 =
        ‖x n - xStar‖ ^ 2 + 2 * ⟪x n - xStar, xStar - S' xStar⟫_ℝ + ‖xStar - S' xStar‖ ^ 2 := by
      rw [h2, norm_add_sq_real]
    linarith
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C + ‖xStar‖
  have hbound : ∀ n : ℕ, ‖x n - xStar‖ ≤ M := fun n ↦ by
    calc ‖x n - xStar‖ ≤ ‖x n‖ + ‖xStar‖ := norm_sub_le (x n) xStar
      _ ≤ C + ‖xStar‖ := add_le_add_left (hC (x n) (Set.mem_range_self n)) _
      _ ≤ M := add_le_add_left (le_max_right 0 C) _
  have hinner : Filter.Tendsto (fun n ↦ ⟪x n - xStar, xStar - S' xStar⟫_ℝ) atTop (nhds 0) := by
    let f : StrongDual ℝ H := innerSL ℝ (xStar - S' xStar)
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) f
    have hsub : Filter.Tendsto (fun n ↦ f (x n) - f xStar) atTop (nhds 0) := by
      simpa using hf.sub (tendsto_const_nhds (x := f xStar))
    refine hsub.congr fun n ↦ ?_
    change ⟪xStar - S' xStar, x n⟫_ℝ - ⟪xStar - S' xStar, xStar⟫_ℝ =
      ⟪x n - xStar, xStar - S' xStar⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hprod : Filter.Tendsto (fun n ↦ 2 * ‖r n‖ * ‖x n - xStar‖) atTop (nhds 0) :=
    squeeze_zero (g := fun n ↦ 2 * ‖r n‖ * M) (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hbound n) (by positivity))
      (by simpa using (hr.const_mul 2).mul_const M)
  have hrhs : Filter.Tendsto
      (fun n ↦ ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - xStar‖ - 2 * ⟪x n - xStar, xStar - S' xStar⟫_ℝ)
      atTop (nhds 0) := by
    simpa using ((hr.pow 2).add hprod).sub (hinner.const_mul 2)
  have hsq_le : ‖xStar - S' xStar‖ ^ 2 ≤ 0 := ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have hzero : xStar - S' xStar = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (xStar - S' xStar)])
  dsimp only [S'] at hzero
  exact eq_of_sub_eq_zero (by rw [← sub_sub] at hzero; exact hzero)

/-- Fixed-point specialization of `browder_demiclosed_on`: if $D \subseteq H$ is closed and
convex, $S$ is nonexpansive on $D$, $(x_n) \subset D$ converges weakly to $x^*$, and
$x_n - S(x_n) \to 0$ strongly, then $x^* \in D \cap \mathrm{Fix}(S)$. -/
theorem mem_fixedPointsOn_of_tendsto_toWeakSpace_of_tendsto_sub_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Set H} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {S : H → H} (hS : IsNonexpansiveOn D S)
    {x : ℕ → H} (hx_mem : ∀ n, x n ∈ D) {xStar : H}
    (hx_weak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) Filter.atTop
      (nhds (toWeakSpace ℝ H xStar)))
    (hres : Filter.Tendsto (fun n ↦ x n - S (x n)) Filter.atTop (nhds 0)) :
    xStar ∈ fixedPointsOn D S := by
  obtain ⟨hxD, hfix⟩ := browder_demiclosed_on hD_closed hD_conv hS hx_mem hx_weak hres
  exact mem_fixedPointsOn_iff.mpr ⟨hxD, (sub_eq_zero.mp hfix).symm⟩

end WeakClosedAndBrowderOn

section CyclicCompositionAndIter

/-- Cyclic composition of an $m$-tuple of maps $T : \mathrm{Fin}\, m \to \alpha \to \alpha$
starting at offset $r \in \mathbb{N}$ and applying $n$ operators:
$\mathcal{C}_T(r, 0) = \mathrm{id}$ and
$\mathcal{C}_T(r, n + 1)(x) = T_{(r + n) \bmod m}(\mathcal{C}_T(r, n)(x))$. -/
def cyclicCompose {α : Type*} {m : ℕ} [NeZero m] (T : Fin m → α → α) (r : ℕ) : ℕ → α → α
  | 0 => id
  | n + 1 => fun x ↦ T ⟨(r + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩ (cyclicCompose T r n x)

/-- Stepwise definitional equation for `cyclicCompose`. -/
theorem cyclicCompose_def {α : Type*} {m : ℕ} [NeZero m] (T : Fin m → α → α) (r : ℕ) :
    ∀ n : ℕ, cyclicCompose T r n =
      match n with
      | 0 => id
      | k + 1 => fun x ↦ T ⟨(r + k) % m, Nat.mod_lt _ (NeZero.pos m)⟩ (cyclicCompose T r k x)
  | 0 => rfl
  | _ + 1 => rfl

/-- Zero-step cyclic composition is the identity map. -/
@[simp, grind =]
theorem cyclicCompose_zero {α : Type*} {m : ℕ} [NeZero m] (T : Fin m → α → α) (r : ℕ) :
    cyclicCompose T r 0 = id := rfl

/-- Recursive step formula for `cyclicCompose`. -/
@[simp, grind =]
theorem cyclicCompose_succ {α : Type*} {m : ℕ} [NeZero m] (T : Fin m → α → α)
    (r n : ℕ) (x : α) :
    cyclicCompose T r (n + 1) x =
      T ⟨(r + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩ (cyclicCompose T r n x) := rfl

/-- Periodicity of `cyclicCompose` in its starting offset $r$ modulo $m$. -/
theorem cyclicCompose_mod_left {α : Type*} {m : ℕ} [NeZero m] (T : Fin m → α → α) (r n : ℕ) :
    cyclicCompose T (r % m) n = cyclicCompose T r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [cyclicCompose_succ, ih, Nat.mod_add_mod]

/-- If every $T_i$ maps $D$ into $D$, then `cyclicCompose T r n` maps $D$ into $D$. -/
theorem mapsTo_cyclicCompose {α : Type*} {m : ℕ} [NeZero m] {T : Fin m → α → α} {D : Set α}
    (hT : ∀ i, Set.MapsTo (T i) D D) (r n : ℕ) :
    Set.MapsTo (cyclicCompose T r n) D D := by
  induction n with
  | zero => exact Set.mapsTo_id D
  | succ n ih => exact fun _ hx ↦ hT _ (ih hx)

/-- If every $T_i$ maps $D$ into $D$ and is nonexpansive on $D$, then `cyclicCompose T r n` is
nonexpansive on $D$. -/
theorem isNonexpansiveOn_cyclicCompose {E : Type*} [NormedAddCommGroup E] {m : ℕ} [NeZero m]
    {T : Fin m → E → E} {D : Set E} (hMaps : ∀ i, Set.MapsTo (T i) D D)
    (hNE : ∀ i, IsNonexpansiveOn D (T i)) (r n : ℕ) :
    IsNonexpansiveOn D (cyclicCompose T r n) := by
  induction n with
  | zero => exact fun _ _ _ _ ↦ le_rfl
  | succ n ih =>
    intro x hx y hy
    exact (hNE _ (mapsTo_cyclicCompose hMaps r n hx)
      (mapsTo_cyclicCompose hMaps r n hy)).trans (ih hx hy)

/-- Cyclic Halpern (HLWB) iteration for an $m$-tuple of operators
$T : \mathrm{Fin}\, m \to F \to F$, anchor $u \in F$, weight sequence
$\lambda : \mathbb{N} \to \mathbb{R}$, and initial point $x_0 \in F$:
$x_{k+1} = \lambda_k u + (1 - \lambda_k) T_{k \bmod m}(x_k)$. -/
def cyclicHalpernIter {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} [NeZero m]
    (T : Fin m → F → F) (u : F) (lam : ℕ → ℝ) (x₀ : F) : ℕ → F
  | 0 => x₀
  | k + 1 =>
    lam k • u + (1 - lam k) • T ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
      (cyclicHalpernIter T u lam x₀ k)

/-- Stepwise definitional equation for `cyclicHalpernIter`. -/
theorem cyclicHalpernIter_def {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} [NeZero m]
    (T : Fin m → F → F) (u : F) (lam : ℕ → ℝ) (x₀ : F) :
    ∀ k : ℕ, cyclicHalpernIter T u lam x₀ k =
      match k with
      | 0 => x₀
      | j + 1 => lam j • u + (1 - lam j) • T ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩
        (cyclicHalpernIter T u lam x₀ j)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `cyclicHalpernIter` at index $0$. -/
@[simp, grind =]
theorem cyclicHalpernIter_zero {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} [NeZero m]
    (T : Fin m → F → F) (u : F) (lam : ℕ → ℝ) (x₀ : F) :
    cyclicHalpernIter T u lam x₀ 0 = x₀ := rfl

/-- Recursive step of `cyclicHalpernIter` at index $k + 1$. -/
@[simp, grind =]
theorem cyclicHalpernIter_succ {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} [NeZero m]
    (T : Fin m → F → F) (u : F) (lam : ℕ → ℝ) (x₀ : F) (k : ℕ) :
    cyclicHalpernIter T u lam x₀ (k + 1) =
      lam k • u + (1 - lam k) • T ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
        (cyclicHalpernIter T u lam x₀ k) := rfl

/-- Every iterate of `cyclicHalpernIter` remains in a convex $T$-invariant set $D$ whenever
$u, x_0 \in D$ and $\lambda_k \in [0, 1]$. -/
theorem cyclicHalpernIter_mem {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ} [NeZero m]
    {D : Set F} (hD : Convex ℝ D) {T : Fin m → F → F} (hMaps : ∀ i, Set.MapsTo (T i) D D)
    {u : F} (hu : u ∈ D) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1)
    {x₀ : F} (hx₀ : x₀ ∈ D) (k : ℕ) :
    cyclicHalpernIter T u lam x₀ k ∈ D := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [cyclicHalpernIter_succ]
    exact hD hu (hMaps _ ih) (hlam k).1 (sub_nonneg.mpr (hlam k).2) (add_sub_cancel (lam k) 1)

/-- For a single operator ($m = 1$), `cyclicHalpernIter` coincides with
`MonotoneOperator.halpernIter`. -/
theorem cyclicHalpernIter_one_eq_halpernIter {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : Fin 1 → F → F) (u : F) (lam : ℕ → ℝ) (x₀ : F) :
    cyclicHalpernIter T u lam x₀ = MonotoneOperator.halpernIter (T 0) u lam x₀ := by
  ext k
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : (⟨k % 1, Nat.mod_lt k (NeZero.pos 1)⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one k)
    rw [cyclicHalpernIter_succ, MonotoneOperator.halpernIter_succ, ih, hk0]

end CyclicCompositionAndIter

section HalpernBauschkeConvergence

private lemma cyclicCompose_apply_eq_self {α : Type*} {m : ℕ} [NeZero m] {T : Fin m → α → α}
    {p : α} (hp : ∀ i : Fin m, T i p = p) (r n : ℕ) :
    cyclicCompose T r n p = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cyclicCompose_succ, ih, hp]

/-- Cyclic composition tracking estimate: over $n$ consecutive steps from $k$, the cyclic Halpern
iterate $x_{k+n}$ remains within $2 R \sum_{j=0}^{n-1} \lambda_{k+j}$ of
$\mathcal{C}_T(k, n)(x_k)$. -/
theorem cyclicCompose_sub_iter_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {m : ℕ} [NeZero m] {T : Fin m → H → H}
    (hMaps : ∀ i, Set.MapsTo (T i) D D) (hNE : ∀ i, IsNonexpansiveOn D (T i))
    {u x₀ p : H} {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1)
    (hx_mem : ∀ k, cyclicHalpernIter T u lam x₀ k ∈ D)
    (hp_mem : p ∈ ⋂ i : Fin m, fixedPointsOn D (T i))
    {R : ℝ} (hx_bd : ∀ k, ‖cyclicHalpernIter T u lam x₀ k - p‖ ≤ R) (hu_bd : ‖u - p‖ ≤ R) :
    ∀ n k : ℕ, ‖cyclicHalpernIter T u lam x₀ (k + n) -
        cyclicCompose T k n (cyclicHalpernIter T u lam x₀ k)‖ ≤
      2 * R * ∑ j ∈ Finset.range n, lam (k + j) := by
  intro n
  induction n with
  | zero =>
    intro k
    simp
  | succ n ih =>
    intro k
    let x := cyclicHalpernIter T u lam x₀
    let idx : Fin m := ⟨(k + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    have hidx_fp : T idx p = p := (Set.mem_iInter.mp hp_mem idx).2.eq
    have hpD : p ∈ D := (Set.mem_iInter.mp hp_mem idx).1
    have hcomp_fp : cyclicCompose T k n p = p :=
      cyclicCompose_apply_eq_self (fun i ↦ (Set.mem_iInter.mp hp_mem i).2.eq) k n
    have hcomp_mem : cyclicCompose T k n (x k) ∈ D := mapsTo_cyclicCompose hMaps k n (hx_mem k)
    have hcomp_bd : ‖cyclicCompose T k n (x k) - p‖ ≤ R := by
      calc ‖cyclicCompose T k n (x k) - p‖
          = ‖cyclicCompose T k n (x k) - cyclicCompose T k n p‖ := by rw [hcomp_fp]
        _ ≤ ‖x k - p‖ := isNonexpansiveOn_cyclicCompose hMaps hNE k n (hx_mem k) hpD
        _ ≤ R := hx_bd k
    have hT_bd : ‖u - T idx (cyclicCompose T k n (x k))‖ ≤ 2 * R := by
      calc ‖u - T idx (cyclicCompose T k n (x k))‖
          = ‖(u - p) - (T idx (cyclicCompose T k n (x k)) - T idx p)‖ := by
            rw [hidx_fp]; congr 1; abel
        _ ≤ ‖u - p‖ + ‖T idx (cyclicCompose T k n (x k)) - T idx p‖ := norm_sub_le _ _
        _ ≤ R + ‖cyclicCompose T k n (x k) - p‖ :=
            add_le_add hu_bd (hNE idx hcomp_mem hpD)
        _ ≤ R + R := add_le_add le_rfl hcomp_bd
        _ = 2 * R := by ring
    have hsplit : x (k + (n + 1)) - cyclicCompose T k (n + 1) (x k) =
        lam (k + n) • (u - T idx (cyclicCompose T k n (x k))) +
          (1 - lam (k + n)) • (T idx (x (k + n)) - T idx (cyclicCompose T k n (x k))) := by
      dsimp only [x, idx]
      rw [← Nat.add_assoc, cyclicHalpernIter_succ, cyclicCompose_succ]
      module
    have h1m_nn : 0 ≤ 1 - lam (k + n) := sub_nonneg.mpr (hlam (k + n)).2
    have h1m_le : 1 - lam (k + n) ≤ 1 := sub_le_self 1 (hlam (k + n)).1
    have hNE_step : ‖T idx (x (k + n)) - T idx (cyclicCompose T k n (x k))‖ ≤
        ‖x (k + n) - cyclicCompose T k n (x k)‖ :=
      hNE idx (hx_mem (k + n)) hcomp_mem
    calc ‖x (k + (n + 1)) - cyclicCompose T k (n + 1) (x k)‖
        ≤ ‖lam (k + n) • (u - T idx (cyclicCompose T k n (x k)))‖ +
            ‖(1 - lam (k + n)) • (T idx (x (k + n)) - T idx (cyclicCompose T k n (x k)))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = lam (k + n) * ‖u - T idx (cyclicCompose T k n (x k))‖ +
            (1 - lam (k + n)) * ‖T idx (x (k + n)) - T idx (cyclicCompose T k n (x k))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hlam (k + n)).1,
            Real.norm_of_nonneg h1m_nn]
      _ ≤ lam (k + n) * (2 * R) + 1 * ‖x (k + n) - cyclicCompose T k n (x k)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hT_bd (hlam (k + n)).1)
            (mul_le_mul h1m_le hNE_step (norm_nonneg _) zero_le_one)
      _ ≤ 2 * R * lam (k + n) + 2 * R * ∑ j ∈ Finset.range n, lam (k + j) := by
          rw [one_mul]; linarith [ih k]
      _ = 2 * R * ∑ j ∈ Finset.range (n + 1), lam (k + j) := by
          rw [Finset.sum_range_succ]; ring

private lemma tendsto_sum_range_add_zero {lam : ℕ → ℝ}
    (hlam : Filter.Tendsto lam Filter.atTop (nhds 0)) (m : ℕ) :
    Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range m, lam (k + j)) Filter.atTop (nhds 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Finset.sum_range_succ, Function.comp_def, add_zero] using
      ih.add (hlam.comp (tendsto_add_atTop_nat m))

private lemma cyclicHalpernIter_sub_fixedPt_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {m : ℕ} [NeZero m] {T : Fin m → H → H}
    (hNE : ∀ i, IsNonexpansiveOn D (T i)) {u x₀ p : H} {lam : ℕ → ℝ} (hlam : IsSteeringSeq lam)
    (hx_mem : ∀ k, cyclicHalpernIter T u lam x₀ k ∈ D)
    (hp_mem : p ∈ ⋂ i : Fin m, fixedPointsOn D (T i)) (k : ℕ) :
    ‖cyclicHalpernIter T u lam x₀ k - p‖ ≤ max ‖x₀ - p‖ ‖u - p‖ := by
  let x := cyclicHalpernIter T u lam x₀
  set R : ℝ := max ‖x₀ - p‖ ‖u - p‖
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    let idx : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
    have hp_fp : T idx p = p := (Set.mem_iInter.mp hp_mem idx).2.eq
    have hpD : p ∈ D := (Set.mem_iInter.mp hp_mem idx).1
    have hsub : x (k + 1) - p = lam k • (u - p) + (1 - lam k) • (T idx (x k) - p) := by
      dsimp only [x, idx]
      rw [cyclicHalpernIter_succ]
      module
    have hT_le : ‖T idx (x k) - p‖ ≤ ‖x k - p‖ := by
      nth_rw 1 [← hp_fp]
      exact hNE idx (hx_mem k) hpD
    calc ‖x (k + 1) - p‖
        ≤ ‖lam k • (u - p)‖ + ‖(1 - lam k) • (T idx (x k) - p)‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ = lam k * ‖u - p‖ + (1 - lam k) * ‖T idx (x k) - p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hlam.nonneg k),
            Real.norm_of_nonneg (sub_nonneg.mpr (hlam.le_one k))]
      _ ≤ lam k * R + (1 - lam k) * R :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (hlam.nonneg k))
            (mul_le_mul_of_nonneg_left (hT_le.trans ih) (sub_nonneg.mpr (hlam.le_one k)))
      _ = R := by ring

private lemma tendsto_cyclicHalpernIter_add_sub_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {m : ℕ} [NeZero m] {T : Fin m → H → H}
    (hNE : ∀ i, IsNonexpansiveOn D (T i)) {u x₀ p : H} {lam : ℕ → ℝ} (hlam : IsSteeringSeq lam)
    (hx_mem : ∀ k, cyclicHalpernIter T u lam x₀ k ∈ D)
    (hp_mem : p ∈ ⋂ i : Fin m, fixedPointsOn D (T i))
    {R : ℝ} (hx_bd : ∀ k, ‖cyclicHalpernIter T u lam x₀ k - p‖ ≤ R) (hu_bd : ‖u - p‖ ≤ R) :
    Filter.Tendsto
      (fun k ↦ ‖cyclicHalpernIter T u lam x₀ (k + m) - cyclicHalpernIter T u lam x₀ k‖)
      Filter.atTop (nhds 0) := by
  let x := cyclicHalpernIter T u lam x₀
  have hrec : ∀ k, ‖x (k + 1 + m) - x (k + 1)‖ ≤
      (1 - lam (k + m)) * ‖x (k + m) - x k‖ + lam (k + m) * 0 +
        2 * R * |lam (k + m) - lam k| := fun k ↦ by
    let idx : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
    have hidx_m : (⟨(k + m) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = idx :=
      Fin.ext (Nat.add_mod_right k m)
    have hdecomp : x (k + 1 + m) - x (k + 1) =
        (1 - lam (k + m)) • (T idx (x (k + m)) - T idx (x k)) +
          (lam (k + m) - lam k) • (u - T idx (x k)) := by
      dsimp only [x]
      rw [Nat.add_right_comm k 1 m, cyclicHalpernIter_succ, cyclicHalpernIter_succ, hidx_m]
      module
    have hT_lip : ‖T idx (x (k + m)) - T idx (x k)‖ ≤ ‖x (k + m) - x k‖ :=
      hNE idx (hx_mem (k + m)) (hx_mem k)
    have hp_fp : T idx p = p := (Set.mem_iInter.mp hp_mem idx).2.eq
    have hpD : p ∈ D := (Set.mem_iInter.mp hp_mem idx).1
    have huTk_bd : ‖u - T idx (x k)‖ ≤ 2 * R := by
      calc ‖u - T idx (x k)‖ = ‖(u - p) - (T idx (x k) - T idx p)‖ := by
            rw [hp_fp]; congr 1; abel
        _ ≤ ‖u - p‖ + ‖T idx (x k) - T idx p‖ := norm_sub_le _ _
        _ ≤ R + ‖x k - p‖ := add_le_add hu_bd (hNE idx (hx_mem k) hpD)
        _ ≤ R + R := add_le_add le_rfl (hx_bd k)
        _ = 2 * R := by ring
    calc ‖x (k + 1 + m) - x (k + 1)‖
        ≤ ‖(1 - lam (k + m)) • (T idx (x (k + m)) - T idx (x k))‖ +
            ‖(lam (k + m) - lam k) • (u - T idx (x k))‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = (1 - lam (k + m)) * ‖T idx (x (k + m)) - T idx (x k)‖ +
            |lam (k + m) - lam k| * ‖u - T idx (x k)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hlam.le_one _)),
            Real.norm_eq_abs]
      _ ≤ (1 - lam (k + m)) * ‖x (k + m) - x k‖ + |lam (k + m) - lam k| * (2 * R) :=
          add_le_add (mul_le_mul_of_nonneg_left hT_lip (sub_nonneg.mpr (hlam.le_one _)))
            (mul_le_mul_of_nonneg_left huTk_bd (abs_nonneg _))
      _ = (1 - lam (k + m)) * ‖x (k + m) - x k‖ + lam (k + m) * 0 +
            2 * R * |lam (k + m) - lam k| := by ring
  have hshift_div : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, lam (k + m)) atTop atTop := by
    have hnsum : ¬ Summable (fun k ↦ lam (k + m)) := by
      rw [summable_nat_add_iff m]
      exact hlam.not_summable
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ hlam.nonneg (k + m)).mp hnsum
  exact xu_tendsto_zero_of_summable_add (U := fun k ↦ ‖x (k + m) - x k‖)
    (θ := fun k ↦ lam (k + m)) (ε := fun _ ↦ 0) (γ := fun k ↦ 2 * R * |lam (k + m) - lam k|)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦ hlam.nonneg (k + m))
    (Eventually.of_forall fun k ↦ hlam.le_one (k + m))
    (Eventually.of_forall hrec)
    hshift_div (fun _ hδ ↦ Eventually.of_forall fun _ ↦ hδ.le)
    (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg zero_le_two ((norm_nonneg _).trans hu_bd))
      (abs_nonneg _))
    ((hlam.summable_abs_sub_add m).mul_left (2 * R))

private lemma tendsto_cyclicHalpernIter_sub_cyclicCompose_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {m : ℕ} [NeZero m] {T : Fin m → H → H}
    (hMaps : ∀ i, Set.MapsTo (T i) D D) (hNE : ∀ i, IsNonexpansiveOn D (T i))
    {u x₀ p : H} {lam : ℕ → ℝ} (hlam : IsSteeringSeq lam)
    (hx_mem : ∀ k, cyclicHalpernIter T u lam x₀ k ∈ D)
    (hp_mem : p ∈ ⋂ i : Fin m, fixedPointsOn D (T i))
    {R : ℝ} (hx_bd : ∀ k, ‖cyclicHalpernIter T u lam x₀ k - p‖ ≤ R) (hu_bd : ‖u - p‖ ≤ R) :
    Filter.Tendsto
      (fun k ↦ ‖cyclicHalpernIter T u lam x₀ k -
        cyclicCompose T (k % m) m (cyclicHalpernIter T u lam x₀ k)‖)
      Filter.atTop (nhds 0) := by
  let x := cyclicHalpernIter T u lam x₀
  have hshift_zero := tendsto_cyclicHalpernIter_add_sub_zero hNE hlam hx_mem hp_mem hx_bd hu_bd
  have hcomp_zero : Filter.Tendsto
      (fun k ↦ ‖x (k + m) - cyclicCompose T k m (x k)‖) atTop (nhds 0) := by
    have hsum_zero : Filter.Tendsto
        (fun k ↦ 2 * R * ∑ j ∈ Finset.range m, lam (k + j)) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_sum_range_add_zero hlam.tendsto_zero m).const_mul (2 * R)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ cyclicCompose_sub_iter_norm_le hMaps hNE hlam.1 hx_mem hp_mem hx_bd hu_bd m k)
      hsum_zero
  have htri : ∀ k, ‖x k - cyclicCompose T (k % m) m (x k)‖ ≤
      ‖x (k + m) - x k‖ + ‖x (k + m) - cyclicCompose T k m (x k)‖ := fun k ↦ by
    rw [cyclicCompose_mod_left]
    calc ‖x k - cyclicCompose T k m (x k)‖
        = ‖(x k - x (k + m)) + (x (k + m) - cyclicCompose T k m (x k))‖ := by abel_nf
      _ ≤ ‖x k - x (k + m)‖ + ‖x (k + m) - cyclicCompose T k m (x k)‖ := norm_add_le _ _
      _ = ‖x (k + m) - x k‖ + ‖x (k + m) - cyclicCompose T k m (x k)‖ := by rw [norm_sub_rev]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) htri
    (by simpa only [add_zero] using hshift_zero.add hcomp_zero)

private lemma limsup_inner_cyclicHalpernIter_le_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {m : ℕ} [NeZero m] {T : Fin m → H → H}
    (hMaps : ∀ i, Set.MapsTo (T i) D D) (hNE : ∀ i, IsNonexpansiveOn D (T i))
    (hCycle : ∀ r : Fin m,
      fixedPointsOn D (cyclicCompose T r.val m) = ⋂ i : Fin m, fixedPointsOn D (T i))
    {u x₀ p : H} {lam : ℕ → ℝ} (hx_mem : ∀ k, cyclicHalpernIter T u lam x₀ k ∈ D)
    (hp_vi : ∀ q ∈ ⋂ i : Fin m, fixedPointsOn D (T i), ⟪u - p, q - p⟫_ℝ ≤ 0)
    {R : ℝ} (hx_bd : ∀ k, ‖cyclicHalpernIter T u lam x₀ k - p‖ ≤ R)
    (hrange_bd : Bornology.IsBounded (Set.range (cyclicHalpernIter T u lam x₀)))
    (hcycle_zero : Filter.Tendsto
      (fun k ↦ ‖cyclicHalpernIter T u lam x₀ k -
        cyclicCompose T (k % m) m (cyclicHalpernIter T u lam x₀ k)‖)
      Filter.atTop (nhds 0)) :
    limsup (fun k ↦ ⟪u - p, cyclicHalpernIter T u lam x₀ (k + 1) - p⟫_ℝ) Filter.atTop ≤ 0 := by
  let F : Set H := ⋂ i : Fin m, fixedPointsOn D (T i)
  let x : ℕ → H := cyclicHalpernIter T u lam x₀
  let s : ℕ → ℝ := fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hrange_bd
  have hle_of_eps : ∀ ε > 0, limsup s atTop ≤ ε := fun ε hε ↦ by
    have hfreq : ∃ᶠ k in atTop, limsup s atTop - ε < s k :=
      frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun k ↦ by
          have habs := (abs_real_inner_le_norm (u - p) (x (k + 1) - p)).trans
            (mul_le_mul_of_nonneg_left (hx_bd (k + 1)) (norm_nonneg _))
          exact neg_le_of_abs_le habs)) (by linarith)
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    let modIdx : ℕ → Fin m := fun n ↦ ⟨(φ n + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    obtain ⟨r, hr_inf⟩ := Finite.exists_infinite_fiber modIdx
    have hr_freq : ∃ᶠ n in atTop, modIdx n = r :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hr_inf)
    obtain ⟨σ, hσ_mono, hσ_eq⟩ := extraction_of_frequently_atTop hr_freq
    obtain ⟨z, ψ, hψ_mono, hz_weak⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun n ↦ x (φ (σ n) + 1)) fun n ↦ mem_range_self _
    let kSeq : ℕ → ℕ := fun n ↦ φ (σ (ψ n)) + 1
    have hkSeq_mono : StrictMono kSeq :=
      (hφ_mono.comp (hσ_mono.comp hψ_mono)).add_const 1
    have hkSeq_mod : ∀ n, kSeq n % m = r.val := fun n ↦
      congrArg Fin.val (hσ_eq (ψ n))
    have hres_sub : Filter.Tendsto (fun n ↦ x (kSeq n) - cyclicCompose T r.val m (x (kSeq n)))
        atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hcomp_lim := hcycle_zero.comp hkSeq_mono.tendsto_atTop
      refine hcomp_lim.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [hkSeq_mod n]
    have hz_fix_r : z ∈ fixedPointsOn D (cyclicCompose T r.val m) :=
      mem_fixedPointsOn_of_tendsto_toWeakSpace_of_tendsto_sub_zero hD_closed hD_conv
        (isNonexpansiveOn_cyclicCompose hMaps hNE r.val m) (fun n ↦ hx_mem (kSeq n))
        hz_weak hres_sub
    have hz_memF : z ∈ F := by
      dsimp only [F]
      rw [← hCycle r]
      exact hz_fix_r
    have hs_sub : Filter.Tendsto (fun n ↦ s (φ (σ (ψ n)))) atTop (nhds ⟪u - p, z - p⟫_ℝ) := by
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak)
        (innerSL ℝ (u - p))
      simpa only [s, innerSL_apply_apply, inner_sub_right] using heval.sub_const ⟪u - p, p⟫_ℝ
    have hle_z : limsup s atTop - ε ≤ ⟪u - p, z - p⟫_ℝ :=
      ge_of_tendsto hs_sub (Eventually.of_forall fun n ↦ (hφ_lt (σ (ψ n))).le)
    linarith [hp_vi z hz_memF]
  change limsup s atTop ≤ 0
  exact le_of_forall_pos_le_add fun ε hε ↦ by simpa only [zero_add] using hle_of_eps ε hε

/-- **Bauschke's cyclic Halpern (HLWB) strong convergence theorem**: let $D \subseteq H$ be a
closed convex subset of a real Hilbert space $H$, let $T : \mathrm{Fin}\, m \to H \to H$ be a
family of $D$-invariant $D$-nonexpansive operators with nonempty common fixed-point locus
$F = \bigcap_{i} (D \cap \mathrm{Fix}(T_i))$ satisfying the cyclic-composition fixed-point
identity $D \cap \mathrm{Fix}(\mathcal{C}_T(r, m)) = F$ for every $r \in \mathrm{Fin}\, m$, and
let $(\lambda_k)$ be a steering sequence. Then for all $u, x_0 \in D$, the cyclic Halpern
iteration `cyclicHalpernIter T u lam x₀` converges strongly to the nearest-point projection
$\pi_F(u)$. -/
theorem tendsto_cyclicHalpernIter_nearestPointProj_on {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {m : ℕ} [NeZero m] {T : Fin m → H → H}
    (hMaps : ∀ i, Set.MapsTo (T i) D D) (hNE : ∀ i, IsNonexpansiveOn D (T i))
    (hF_ne : (⋂ i : Fin m, fixedPointsOn D (T i)).Nonempty)
    (hCycle : ∀ r : Fin m,
      fixedPointsOn D (cyclicCompose T r.val m) = ⋂ i : Fin m, fixedPointsOn D (T i))
    {lam : ℕ → ℝ} (hlam : IsSteeringSeq lam) {u x₀ : H} (hu : u ∈ D) (hx₀ : x₀ ∈ D) :
    Filter.Tendsto (cyclicHalpernIter T u lam x₀) Filter.atTop
      (nhds (Metric.nearestPointProj (⋂ i : Fin m, fixedPointsOn D (T i)) u)) := by
  let F : Set H := ⋂ i : Fin m, fixedPointsOn D (T i)
  let x : ℕ → H := cyclicHalpernIter T u lam x₀
  have hF_closed : IsClosed F :=
    isClosed_iInter fun i ↦ (hNE i).isClosed_fixedPointsOn hD_closed
  have hF_conv : Convex ℝ F :=
    convex_iInter fun i ↦ (hNE i).convex_fixedPointsOn hD_conv
  set p : H := Metric.nearestPointProj F u
  have hp_mem : p ∈ F :=
    Metric.nearestPointProj_mem_of_mem_unpSet <| by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hF_ne hF_closed hF_conv]; trivial
  have hp_vi : ∀ q ∈ F, ⟪u - p, q - p⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hF_ne hF_closed hF_conv u).2
  have hx_mem : ∀ k, x k ∈ D := cyclicHalpernIter_mem hD_conv hMaps hu hlam.1 hx₀
  set R : ℝ := max ‖x₀ - p‖ ‖u - p‖
  have hx_bd : ∀ k, ‖x k - p‖ ≤ R := cyclicHalpernIter_sub_fixedPt_le hNE hlam hx_mem hp_mem
  have hrange_bd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R + ‖p‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc ‖x k‖ = ‖(x k - p) + p‖ := by abel_nf
      _ ≤ ‖x k - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ R + ‖p‖ := add_le_add_left (hx_bd k) _
  have hcycle_zero := tendsto_cyclicHalpernIter_sub_cyclicCompose_zero hMaps hNE hlam hx_mem
    hp_mem hx_bd (le_max_right _ _)
  let s : ℕ → ℝ := fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ
  have hs_limsup_le : limsup s atTop ≤ 0 :=
    limsup_inner_cyclicHalpernIter_le_zero hD_closed hD_conv hMaps hNE hCycle hx_mem hp_vi
      hx_bd hrange_bd hcycle_zero
  have hrec_sq : ∀ k, ‖x (k + 1) - p‖ ^ 2 ≤
      (1 - lam k) * ‖x k - p‖ ^ 2 + lam k * (2 * s k) := fun k ↦ by
    let idx : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
    have hp_fp : T idx p = p := (Set.mem_iInter.mp hp_mem idx).2.eq
    have hpD : p ∈ D := (Set.mem_iInter.mp hp_mem idx).1
    have hsplit : (1 - lam k) • (T idx (x k) - p) = (x (k + 1) - p) - lam k • (u - p) := by
      dsimp only [x, idx]
      rw [cyclicHalpernIter_succ]
      module
    have hexp : ‖(1 - lam k) • (T idx (x k) - p)‖ ^ 2 =
        ‖x (k + 1) - p‖ ^ 2 - 2 * lam k * s k + lam k ^ 2 * ‖u - p‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm (u - p) (x (k + 1) - p), norm_smul,
        Real.norm_of_nonneg (hlam.nonneg k), mul_pow]
      dsimp only [s]; ring
    have hT_sq : ‖(1 - lam k) • (T idx (x k) - p)‖ ^ 2 ≤ (1 - lam k) * ‖x k - p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hlam.le_one k)), mul_pow]
      have h1 : (1 - lam k) ^ 2 ≤ 1 - lam k := by nlinarith [hlam.nonneg k, hlam.le_one k]
      have h2 : ‖T idx (x k) - p‖ ^ 2 ≤ ‖x k - p‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by
          nth_rw 1 [← hp_fp]
          exact hNE idx (hx_mem k) hpD) 2
      calc (1 - lam k) ^ 2 * ‖T idx (x k) - p‖ ^ 2
          ≤ (1 - lam k) * ‖T idx (x k) - p‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ (1 - lam k) * ‖x k - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (hlam.le_one k))
    have hsq_nn : 0 ≤ lam k ^ 2 * ‖u - p‖ ^ 2 := by positivity
    linarith
  have h2s_ev : ∀ δ > 0, ∀ᶠ k in atTop, 2 * s k ≤ δ := fun δ hδ ↦ by
    have hs_bdd : IsBoundedUnder (· ≤ ·) atTop s :=
      isBoundedUnder_of ⟨‖u - p‖ * R, fun k ↦
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hx_bd (k + 1)) (norm_nonneg _))⟩
    have hev : ∀ᶠ k in atTop, s k < δ / 2 :=
      eventually_lt_of_limsup_lt (hs_limsup_le.trans_lt (half_pos hδ)) hs_bdd
    exact hev.mono fun k hk ↦ by linarith
  have hnorm_sq_zero : Filter.Tendsto (fun k ↦ ‖x k - p‖ ^ 2) atTop (nhds 0) :=
    xu_tendsto_zero_of_eventually_mul
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hlam.nonneg)
      (Eventually.of_forall hlam.le_one)
      (Eventually.of_forall hrec_sq) hlam.tendsto_sum_atTop h2s_ev
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_zero

/-- **Halpern--Wittmann strong convergence on closed convex subsets**: if $D \subseteq H$ is
closed and convex in a real Hilbert space $H$, $S : H \to H$ maps $D$ into $D$ and is
nonexpansive on $D$ with nonempty fixed-point locus $D \cap \mathrm{Fix}(S)$, and $(\lambda_k)$
is a steering sequence, then for all $u, x_0 \in D$ the Halpern iteration
`MonotoneOperator.halpernIter S u lam x₀` converges strongly to
$\pi_{D \cap \mathrm{Fix}(S)}(u)$. -/
theorem tendsto_halpernIter_nearestPointProj_on {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {S : H → H} (hMaps : Set.MapsTo S D D) (hNE : IsNonexpansiveOn D S)
    (hF_ne : (fixedPointsOn D S).Nonempty)
    {lam : ℕ → ℝ} (hlam : IsSteeringSeq lam) {u x₀ : H} (hu : u ∈ D) (hx₀ : x₀ ∈ D) :
    Filter.Tendsto (MonotoneOperator.halpernIter S u lam x₀) Filter.atTop
      (nhds (Metric.nearestPointProj (fixedPointsOn D S) u)) := by
  let T : Fin 1 → H → H := fun _ ↦ S
  have hInter : (⋂ i : Fin 1, fixedPointsOn D (T i)) = fixedPointsOn D S := by
    dsimp only [T]
    exact Set.iInter_const _
  have hCycle : ∀ r : Fin 1,
      fixedPointsOn D (cyclicCompose T r.val 1) = ⋂ i : Fin 1, fixedPointsOn D (T i) := by
    intro r
    have heq : cyclicCompose T r.val 1 = S := by
      funext x
      simp only [cyclicCompose_succ, cyclicCompose_zero, id_eq, T]
    rw [heq, hInter]
  have hconv := tendsto_cyclicHalpernIter_nearestPointProj_on hD_closed hD_conv
    (fun _ ↦ hMaps) (fun _ ↦ hNE) (by rwa [hInter]) hCycle hlam hu hx₀
  rw [hInter, cyclicHalpernIter_one_eq_halpernIter] at hconv
  exact hconv

/-- Concrete two-operator cyclic clamping witness on $\mathbb{R}$: for $T_0(x) = \max(x, 0)$ and
$T_1(x) = \min(x, 1)$ with common fixed-point set $[0, 1]$, anchor $u = 2$, initial point
$x_0 = -3$, and steering sequence $\lambda_k = 1 / (k + 1)$, the cyclic Halpern iteration
converges to $\pi_{[0, 1]}(2) = 1$. -/
theorem tendsto_cyclicHalpernIter_proj_Icc_witness :
    let T : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then max x 0 else min x 1
    Filter.Tendsto (cyclicHalpernIter T 2 (fun k ↦ 1 / ((k : ℝ) + 1)) (-3))
      Filter.atTop (nhds 1) := by
  intro T
  have hNE : ∀ i : Fin 2, IsNonexpansiveOn Set.univ (T i) := fun i x _ y _ ↦ by
    fin_cases i
    · dsimp only [T]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
        simp [hx, hy, abs_le] <;> constructor <;>
        linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]
    · dsimp only [T]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
        simp [hx, hy, abs_le] <;> constructor <;>
        linarith [le_abs_self (x - y), neg_le_abs (x - y), abs_nonneg (x - y)]
  have hInter : (⋂ i : Fin 2, fixedPointsOn Set.univ (T i)) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iInter, mem_fixedPointsOn_iff, Set.mem_univ, true_and,
      Function.IsFixedPt, Set.mem_Icc]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ i ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1
      simp only [T, ↓reduceIte, Fin.reduceEq, max_eq_left_iff, min_eq_left_iff] at h0 h1
      exact ⟨h0, h1⟩
    · fin_cases i
      · simp [T, hx0]
      · simp [T, hx1]
  have h00 : (⟨(0 + 0) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 0 := rfl
  have h01 : (⟨(0 + 1) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 1 := rfl
  have h10 : (⟨(1 + 0) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 1 := rfl
  have h11 : (⟨(1 + 1) % 2, Nat.mod_lt _ (NeZero.pos 2)⟩ : Fin 2) = 0 := rfl
  have hCycle : ∀ r : Fin 2,
      fixedPointsOn Set.univ (cyclicCompose T r.val 2) =
        ⋂ i : Fin 2, fixedPointsOn Set.univ (T i) := by
    intro r
    rw [hInter]; ext x
    simp only [mem_fixedPointsOn_iff, Set.mem_univ, true_and, Function.IsFixedPt, Set.mem_Icc]
    fin_cases r
    · simp only [cyclicCompose_succ, cyclicCompose_zero, id_eq, h00, h01, T, ↓reduceIte,
        Fin.reduceEq]
      refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ ↦ by rw [max_eq_left hx0, min_eq_left hx1]⟩
      rcases le_total x 0 with hx0 | hx0
      · rw [max_eq_right hx0] at h; norm_num at h; subst h; norm_num
      · rw [max_eq_left hx0] at h; exact ⟨hx0, min_eq_left_iff.mp h⟩
    · simp only [cyclicCompose_succ, cyclicCompose_zero, id_eq, h10, h11, T, ↓reduceIte,
        Fin.reduceEq]
      refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ ↦ by rw [min_eq_left hx1, max_eq_left hx0]⟩
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_left hx1] at h; exact ⟨max_eq_left_iff.mp h, hx1⟩
      · rw [min_eq_right hx1] at h; norm_num at h; subst h; norm_num
  have hF_ne : (⋂ i : Fin 2, fixedPointsOn Set.univ (T i)).Nonempty :=
    ⟨0, by rw [hInter]; norm_num⟩
  have hconv := tendsto_cyclicHalpernIter_nearestPointProj_on isClosed_univ convex_univ
    (fun _ ↦ Set.mapsTo_univ _ _) hNE hF_ne hCycle isSteeringSeq_one_div_succ
    (Set.mem_univ (2 : ℝ)) (Set.mem_univ (-3 : ℝ))
  have hproj : Metric.nearestPointProj (⋂ i : Fin 2, fixedPointsOn Set.univ (T i)) 2 = 1 := by
    rw [hInter]
    have hunp : (2 : ℝ) ∈ Metric.unpSet (Set.Icc (0 : ℝ) 1) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1)]
      trivial
    have hmem : (1 : ℝ) ∈ Metric.metricProjSet (Set.Icc (0 : ℝ) 1) 2 := by
      rw [Metric.mem_metricProjSet_iff_norm]
      refine ⟨by norm_num, fun q ⟨_, hq1⟩ ↦ ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        abs_of_nonneg (by linarith)]
      linarith
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm
  rwa [hproj] at hconv

end HalpernBauschkeConvergence
