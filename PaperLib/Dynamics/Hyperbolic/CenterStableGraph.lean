module

public import PaperLib.Dynamics.Hyperbolic.SpectralSplitting
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Vanderbauwhede–Iooss Center-Stable Graph Theorem

This module proves the global `C¹` center-stable graph theorem for small globally Lipschitz `C¹`
perturbations of linear automorphisms via the Vanderbauwhede–Iooss two-weight Perron contraction
on `ℕ →ᵇ (X × Y)`, first for split Banach-space products and then for arbitrary finite-dimensional
real linear automorphisms using the Schur-adapted spectral splitting of
`PaperLib.Dynamics.Hyperbolic.SpectralSplitting`.

## Main declarations

- `Dynamics.centerStableWeightOne`, `Dynamics.centerStableWeightTwo`,
  `Dynamics.centerStableSplitThreshold`, `Dynamics.exists_splitCenterStableGraph`:
  intermediate growth weights `1 + δ < μ₁ < μ₂ < α⁻¹`, explicit small-derivative threshold, and
  the Banach-space split-product `C¹` center-stable graph theorem.
- `Dynamics.graphSliceHomeomorph`, `Dynamics.isEmbeddedSubmanifold_graph_of_contDiff`:
  global slice homeomorphism flattening a continuous graph across a continuous linear splitting
  and embedded submanifold structure of `C^r` graphs.
- `Dynamics.exists_global_centerStableGraph`: global finite-dimensional `C¹` center-stable graph
  and embedded submanifold theorem of dimension `Dynamics.centerStableRootCount`.
- `Dynamics.nonlinearCenterStableGraph_witness`: concrete nonlinear `C¹` center-stable submanifold
  witness on `ℝ × ℝ` with a unit-modulus center eigenvalue and strictly unstable eigenvalue.
-/

public section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Manifold NNReal Topology

namespace Dynamics

/-! ### Section 1: Vanderbauwhede–Iooss weights and split-product Banach Perron contraction -/

section SplitWeights

/-- Lower exponential weight `μ₁ = (2 * (1 + δ) + α⁻¹) / 3` separating `1 + δ` from `α⁻¹`. -/
@[expose] noncomputable def centerStableWeightOne (δ α : ℝ) : ℝ := (2 * (1 + δ) + α⁻¹) / 3

/-- Definitional formula for `Dynamics.centerStableWeightOne`. -/
theorem centerStableWeightOne_def (δ α : ℝ) :
    centerStableWeightOne δ α = (2 * (1 + δ) + α⁻¹) / 3 := rfl

/-- Upper exponential weight `μ₂ = ((1 + δ) + 2 * α⁻¹) / 3` separating `μ₁` from `α⁻¹`. -/
@[expose] noncomputable def centerStableWeightTwo (δ α : ℝ) : ℝ := ((1 + δ) + 2 * α⁻¹) / 3

/-- Definitional formula for `Dynamics.centerStableWeightTwo`. -/
theorem centerStableWeightTwo_def (δ α : ℝ) :
    centerStableWeightTwo δ α = ((1 + δ) + 2 * α⁻¹) / 3 := rfl

/-- Small-derivative threshold guaranteeing `(1 / 3)`-contraction of the Perron operator at both
weights `μ₁` and `μ₂`. -/
@[expose] noncomputable def centerStableSplitThreshold (δ α : ℝ) : ℝ :=
  min ((centerStableWeightOne δ α - (1 + δ)) / 3) ((1 - α * centerStableWeightTwo δ α) / (3 * α))

/-- Definitional formula for `Dynamics.centerStableSplitThreshold`. -/
theorem centerStableSplitThreshold_def (δ α : ℝ) :
    centerStableSplitThreshold δ α =
      min ((centerStableWeightOne δ α - (1 + δ)) / 3)
        ((1 - α * centerStableWeightTwo δ α) / (3 * α)) := rfl

private lemma weight_bounds {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hαδ : α * (1 + δ) < 1) :
    1 < 1 + δ ∧ 1 + δ < centerStableWeightOne δ α ∧
      centerStableWeightOne δ α < centerStableWeightTwo δ α ∧
      centerStableWeightTwo δ α < α⁻¹ ∧ α * centerStableWeightTwo δ α < 1 := by
  have hlt : 1 + δ < α⁻¹ := by rw [← one_div]; exact (lt_div_iff₀' hα).mpr hαδ
  dsimp only [centerStableWeightOne, centerStableWeightTwo]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hmul : α * (((1 + δ) + 2 * α⁻¹) / 3) = (α * (1 + δ) + 2) / 3 := by
    field_simp [hα.ne']
  linarith

/-- Strict positivity of `Dynamics.centerStableSplitThreshold` when `0 < δ`, `0 < α`, and
`α * (1 + δ) < 1`. -/
theorem centerStableSplitThreshold_pos {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hαδ : α * (1 + δ) < 1) : 0 < centerStableSplitThreshold δ α := by
  obtain ⟨_, h1, _, _, h5⟩ := weight_bounds hδ hα hαδ
  rw [centerStableSplitThreshold_def, lt_min_iff]
  exact ⟨div_pos (sub_pos.mpr h1) (by norm_num),
    div_pos (sub_pos.mpr h5) (mul_pos (by norm_num) hα)⟩

end SplitWeights

section SplitPerron

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma norm_pow_apply_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (hL : ∀ v : V, ‖L v‖ ≤ c * ‖v‖) (k : ℕ) (v : V) :
    ‖(L ^ k) v‖ ≤ c ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ']
    exact (hL _).trans ((mul_le_mul_of_nonneg_left ih hc).trans_eq (mul_assoc _ _ _).symm)

private lemma finite_geom_weight_sum_le {δ μ : ℝ} (hδ : 0 < δ) (hμ : 1 + δ < μ) (n : ℕ) :
    ∑ k ∈ Finset.range n, μ⁻¹ ^ (n - k) * (1 + δ) ^ (n - 1 - k) ≤ 1 / (μ - (1 + δ)) := by
  have hμ_pos : 0 < μ := by linarith
  have hsub_pos : 0 < μ - (1 + δ) := sub_pos.mpr hμ
  let r : ℝ := (1 + δ) / μ
  have hr_nonneg : 0 ≤ r := div_nonneg (by positivity) hμ_pos.le
  have h1r_pos : 0 < 1 - r := sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)
  have hterm : ∀ k ∈ Finset.range n,
      μ⁻¹ ^ (n - k) * (1 + δ) ^ (n - 1 - k) = μ⁻¹ * r ^ (n - 1 - k) := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ']
    dsimp only [r]
    rw [div_pow, inv_eq_one_div, one_div_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_reflect (fun j ↦ μ⁻¹ * r ^ j) n,
    ← Finset.mul_sum]
  have hsum_le : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) :=
    (le_div_iff₀' h1r_pos).mpr (by linarith [geom_sum_mul_neg r n, pow_nonneg hr_nonneg n])
  calc μ⁻¹ * ∑ j ∈ Finset.range n, r ^ j
      ≤ μ⁻¹ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hμ_pos.le)
    _ = 1 / (μ - (1 + δ)) := by
        dsimp only [r]; field_simp [hμ_pos.ne', hsub_pos.ne', h1r_pos.ne']

private noncomputable def perronFactor (δ α μ : ℝ) : ℝ :=
  max (1 / (μ - (1 + δ))) (α / (1 - α * μ))

private lemma perronFactor_nonneg {δ μ : ℝ} (α : ℝ) (hμ1 : 1 + δ < μ) :
    0 ≤ perronFactor δ α μ :=
  le_max_of_le_left (div_nonneg zero_le_one (sub_pos.mpr hμ1).le)

omit [NormedSpace ℝ X] [CompleteSpace X] [CompleteSpace Y] in
private lemma unstableTerm_norm_le (B : Y ≃L[ℝ] Y) {α μ : ℝ} (hα : 0 < α)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ_pos : 0 < μ) {q : ℕ → X × Y} {C : ℝ}
    (hq : ∀ k : ℕ, ‖q k‖ ≤ C * μ ^ k) (n m : ℕ) :
    ‖μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q (n + m)).2‖ ≤ C * α * (α * μ) ^ m := by
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) n)]
  have hb1 := norm_pow_apply_le (B.symm : Y →L[ℝ] Y) hα.le hB (m + 1) (q (n + m)).2
  have hb2 : ‖(q (n + m)).2‖ ≤ C * μ ^ (n + m) := (norm_snd_le (q (n + m))).trans (hq (n + m))
  have hμn : μ⁻¹ ^ n * μ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hμ_pos.ne', one_pow]
  calc μ⁻¹ ^ n * ‖((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q (n + m)).2‖
      ≤ μ⁻¹ ^ n * (α ^ (m + 1) * (C * μ ^ (n + m))) :=
        mul_le_mul_of_nonneg_left
          (hb1.trans (mul_le_mul_of_nonneg_left hb2 (pow_nonneg hα.le _))) (by positivity)
    _ = C * α * (α ^ m * μ ^ m) * (μ⁻¹ ^ n * μ ^ n) := by rw [pow_add μ n m, pow_succ α m]; ring
    _ = C * α * (α * μ) ^ m := by rw [hμn, mul_one, mul_pow]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma perronUnstableSummable (B : Y ≃L[ℝ] Y) {α μ : ℝ} (hα : 0 < α)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ_pos : 0 < μ) (hαμ : α * μ < 1)
    {q : ℕ → X × Y} {C : ℝ} (hq : ∀ k : ℕ, ‖q k‖ ≤ C * μ ^ k) (n : ℕ) :
    Summable (fun m : ℕ ↦ μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q (n + m)).2) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hα.le hμ_pos.le) hαμ).mul_left (C * α))
    (unstableTerm_norm_le B hα hB hμ_pos hq n)

private noncomputable def perronSeries (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) (μ : ℝ)
    (q : ℕ → X × Y) (n : ℕ) : X × Y :=
  (∑ k ∈ Finset.range n, μ⁻¹ ^ n • (A ^ (n - 1 - k)) (q k).1,
   - ∑' m : ℕ, μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q (n + m)).2)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_perronSeries_le (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ1 : 1 + δ < μ) (hαμ : α * μ < 1)
    {q : ℕ → X × Y} {C : ℝ} (hC : 0 ≤ C) (hq : ∀ k : ℕ, ‖q k‖ ≤ C * μ ^ k) (n : ℕ) :
    ‖perronSeries A B μ q n‖ ≤ perronFactor δ α μ * C := by
  have hμ_pos : 0 < μ := by linarith
  rw [perronSeries, Prod.norm_def, max_le_iff]
  constructor
  · have h1 : ∀ k ∈ Finset.range n, ‖μ⁻¹ ^ n • (A ^ (n - 1 - k)) (q k).1‖ ≤
        C * (μ⁻¹ ^ (n - k) * (1 + δ) ^ (n - 1 - k)) := fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) n)]
      have ha1 := norm_pow_apply_le A (by positivity) hA (n - 1 - k) (q k).1
      have ha2 : ‖(q k).1‖ ≤ C * μ ^ k := (norm_fst_le (q k)).trans (hq k)
      have hc : μ⁻¹ ^ k * μ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hμ_pos.ne', one_pow]
      calc μ⁻¹ ^ n * ‖(A ^ (n - 1 - k)) (q k).1‖
          ≤ μ⁻¹ ^ n * ((1 + δ) ^ (n - 1 - k) * (C * μ ^ k)) :=
            mul_le_mul_of_nonneg_left
              (ha1.trans (mul_le_mul_of_nonneg_left ha2 (by positivity))) (by positivity)
        _ = C * (μ⁻¹ ^ (n - k) * (1 + δ) ^ (n - 1 - k)) * (μ⁻¹ ^ k * μ ^ k) := by
            rw [show μ⁻¹ ^ n = μ⁻¹ ^ (n - k) * μ⁻¹ ^ k by
              rw [← pow_add, Nat.sub_add_cancel hkn.le]]; ring
        _ = C * (μ⁻¹ ^ (n - k) * (1 + δ) ^ (n - 1 - k)) := by rw [hc, mul_one]
    calc ‖∑ k ∈ Finset.range n, μ⁻¹ ^ n • (A ^ (n - 1 - k)) (q k).1‖
        ≤ ∑ k ∈ Finset.range n, ‖μ⁻¹ ^ n • (A ^ (n - 1 - k)) (q k).1‖ := norm_sum_le _ _
      _ ≤ C * ∑ k ∈ Finset.range n, μ⁻¹ ^ (n - k) * (1 + δ) ^ (n - 1 - k) :=
          (Finset.sum_le_sum h1).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ perronFactor δ α μ * C := by
          rw [mul_comm]
          exact mul_le_mul (finite_geom_weight_sum_le hδ hμ1 n |>.trans (le_max_left _ _))
            le_rfl hC (perronFactor_nonneg α hμ1)
  · rw [norm_neg]
    have hr0 : 0 ≤ α * μ := mul_nonneg hα.le hμ_pos.le
    have hgeom := summable_geometric_of_lt_one hr0 hαμ
    have ht := unstableTerm_norm_le B hα hB hμ_pos hq n
    have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht (hgeom.mul_left _)
    calc ‖∑' m : ℕ, μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q (n + m)).2‖
        ≤ ∑' m : ℕ, C * α * (α * μ) ^ m :=
          (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum ht (hgeom.mul_left _))
      _ = (α / (1 - α * μ)) * C := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hαμ]; ring
      _ ≤ perronFactor δ α μ * C := mul_le_mul_of_nonneg_right (le_max_right _ _) hC

omit [CompleteSpace X] in
private lemma perronSeries_sub (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {α μ : ℝ}
    (hα : 0 < α) (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ_pos : 0 < μ) (hαμ : α * μ < 1)
    {q₁ q₂ : ℕ → X × Y} {C₁ C₂ : ℝ} (hq₁ : ∀ k, ‖q₁ k‖ ≤ C₁ * μ ^ k)
    (hq₂ : ∀ k, ‖q₂ k‖ ≤ C₂ * μ ^ k) (n : ℕ) :
    perronSeries A B μ q₁ n - perronSeries A B μ q₂ n =
      perronSeries A B μ (fun k ↦ q₁ k - q₂ k) n := by
  have hs₁ := perronUnstableSummable B hα hB hμ_pos hαμ hq₁ n
  have hs₂ := perronUnstableSummable B hα hB hμ_pos hαμ hq₂ n
  refine Prod.ext ?_ ?_
  · dsimp only [perronSeries, Prod.fst_sub]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, ← map_sub]
  · dsimp only [perronSeries, Prod.snd_sub]
    have hsub_term : (fun m : ℕ ↦ μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q₁ (n + m)).2 -
        μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q₂ (n + m)).2) =
        fun m : ℕ ↦ μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (q₁ (n + m) - q₂ (n + m)).2 := by
      ext m; rw [← smul_sub, ← map_sub]; rfl
    rw [neg_sub_neg, ← neg_sub (∑' m, _), ← hs₁.tsum_sub hs₂, hsub_term]
    rfl

omit [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
private lemma perronHead_norm_le (A : X →L[ℝ] X) {δ μ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖) (hμ1 : 1 + δ < μ) (x₀ : X) (n : ℕ) :
    ‖(μ⁻¹ ^ n • (A ^ n) x₀, (0 : Y))‖ ≤ ‖x₀‖ := by
  have hμ_pos : 0 < μ := by linarith
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) n)]
  calc μ⁻¹ ^ n * ‖(A ^ n) x₀‖
      ≤ ((1 + δ) / μ) ^ n * ‖x₀‖ :=
        (mul_le_mul_of_nonneg_left (norm_pow_apply_le A (by positivity) hA n x₀)
          (by positivity)).trans_eq (by rw [div_eq_mul_inv, mul_comm (1 + δ), mul_pow, mul_assoc])
    _ ≤ ‖x₀‖ := (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by positivity) ((div_le_one hμ_pos).mpr hμ1.le))
        (norm_nonneg x₀)).trans_eq (one_mul _)

private noncomputable def perronHeadCLM
    (A : X →L[ℝ] X) {δ μ : ℝ} (hδ : 0 < δ) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hμ1 : 1 + δ < μ) : X →L[ℝ] (ℕ →ᵇ (X × Y)) :=
  LinearMap.mkContinuous
    { toFun := fun x₀ ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n : ℕ ↦ (μ⁻¹ ^ n • (A ^ n) x₀, (0 : Y))) ‖x₀‖
        (perronHead_norm_le A hδ hA hμ1 x₀)
      map_add' := fun x₁ x₂ ↦ BoundedContinuousFunction.ext fun n ↦ Prod.ext (by
        simp only [FunLike.coe_add, Pi.add_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, Prod.fst_add, map_add,
          smul_add]) (by simp)
      map_smul' := fun c x₀ ↦ BoundedContinuousFunction.ext fun n ↦ Prod.ext (by
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, Prod.smul_fst, map_smul]
        exact smul_comm _ _ _) (by simp) }
    1 fun x₀ ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x₀)).mpr
        (perronHead_norm_le A hδ hA hμ1 x₀)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_perronHeadCLM_le (A : X →L[ℝ] X) {δ μ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖) (hμ1 : 1 + δ < μ) :
    ‖perronHeadCLM (Y := Y) A hδ hA hμ1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun x₀ ↦ by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg x₀)).mpr
      (perronHead_norm_le A hδ hA hμ1 x₀)

private lemma perronFactor_mul_le_third {δ α μ ε : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hαδ : α * (1 + δ) < 1) (hμ_low : centerStableWeightOne δ α ≤ μ)
    (hμ_high : μ ≤ centerStableWeightTwo δ α) (hε0 : 0 ≤ ε)
    (hε : ε ≤ centerStableSplitThreshold δ α) : perronFactor δ α μ * ε ≤ 1 / 3 := by
  obtain ⟨_, h1, _, _, h5⟩ := weight_bounds hδ hα hαδ
  have hμ1 : 1 + δ < μ := h1.trans_le hμ_low
  have hαμ : α * μ < 1 := (mul_le_mul_of_nonneg_left hμ_high hα.le).trans_lt h5
  rw [perronFactor, max_mul_of_nonneg _ _ hε0, max_le_iff]
  have hε1 : ε ≤ (centerStableWeightOne δ α - (1 + δ)) / 3 := hε.trans (min_le_left _ _)
  have hε2 : ε ≤ (1 - α * centerStableWeightTwo δ α) / (3 * α) := hε.trans (min_le_right _ _)
  refine ⟨by rw [one_div_mul_eq_div, div_le_iff₀ (sub_pos.mpr hμ1)]; linarith, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hαμ)]
  have hmul : α * ε ≤ (1 - α * centerStableWeightTwo δ α) / 3 := by
    have := mul_le_mul_of_nonneg_left hε2 hα.le
    rwa [show α * ((1 - α * centerStableWeightTwo δ α) / (3 * α)) =
      (1 - α * centerStableWeightTwo δ α) / 3 by field_simp [hα.ne']] at this
  linarith [mul_le_mul_of_nonneg_left hμ_high hα.le]

private lemma norm_sub_le_of_fderiv_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} (hg : Differentiable ℝ g)
    {ε : ℝ} (hε : ∀ z : V, ‖fderiv ℝ g z‖ ≤ ε) (z₁ z₂ : V) :
    ‖g z₁ - g z₂‖ ≤ ε * ‖z₁ - z₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg z) (fun z _ ↦ hε z)
    (mem_univ z₂) (mem_univ z₁)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_g_smul_le {g : X × Y → X × Y} (hg_diff : Differentiable ℝ g) (hg0 : g 0 = 0)
    {ε μ : ℝ} (hε0 : 0 ≤ ε) (hμ_pos : 0 < μ) (hg_bd : ∀ w, ‖fderiv ℝ g w‖ ≤ ε)
    (u : ℕ →ᵇ (X × Y)) (k : ℕ) : ‖g (μ ^ k • u k)‖ ≤ (ε * ‖u‖) * μ ^ k := by
  have h1 := norm_sub_le_of_fderiv_le hg_diff hg_bd (μ ^ k • u k) 0
  rw [hg0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_pos.le k)] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm k) (pow_nonneg hμ_pos.le k)) hε0).trans_eq
    (by ring))

private noncomputable def perronMap (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ ε : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ1 : 1 + δ < μ) (hαμ : α * μ < 1)
    {g : X × Y → X × Y} (hg_diff : Differentiable ℝ g) (hg0 : g 0 = 0) (hε0 : 0 ≤ ε)
    (hg_bd : ∀ w, ‖fderiv ℝ g w‖ ≤ ε) (x₀ : X) (u : ℕ →ᵇ (X × Y)) : ℕ →ᵇ (X × Y) :=
  perronHeadCLM (Y := Y) A hδ hA hμ1 x₀ +
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (perronSeries A B μ (fun k ↦ g (μ ^ k • u k)))
      (perronFactor δ α μ * (ε * ‖u‖))
      (norm_perronSeries_le A B hδ hα hA hB hμ1 hαμ (mul_nonneg hε0 (norm_nonneg u))
        (norm_g_smul_le hg_diff hg0 hε0 (by linarith) hg_bd u))

omit [CompleteSpace X] in
private lemma contractingWith_perronMap (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ ε : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hαδ : α * (1 + δ) < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖) (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖)
    (hμ_low : centerStableWeightOne δ α ≤ μ) (hμ_high : μ ≤ centerStableWeightTwo δ α)
    {g : X × Y → X × Y} (hg_diff : Differentiable ℝ g) (hg0 : g 0 = 0) (hε0 : 0 ≤ ε)
    (hε : ε ≤ centerStableSplitThreshold δ α) (hg_bd : ∀ w, ‖fderiv ℝ g w‖ ≤ ε) (x₀ : X) :
    have hwb := weight_bounds hδ hα hαδ
    ContractingWith (1 / 3 : ℝ≥0)
      (perronMap A B hδ hα hA hB (hwb.2.1.trans_le hμ_low)
        ((mul_le_mul_of_nonneg_left hμ_high hα.le).trans_lt hwb.2.2.2.2)
        hg_diff hg0 hε0 hg_bd x₀) := by
  intro hwb
  have hμ1 : 1 + δ < μ := hwb.2.1.trans_le hμ_low
  have hαμ : α * μ < 1 := (mul_le_mul_of_nonneg_left hμ_high hα.le).trans_lt hwb.2.2.2.2
  have hμ_pos : 0 < μ := by linarith
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  rw [dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n ↦ ?_
  have hq_diff : ∀ k : ℕ,
      ‖g (μ ^ k • u k) - g (μ ^ k • v k)‖ ≤ (ε * dist u v) * μ ^ k := fun k ↦ by
    have h1 := norm_sub_le_of_fderiv_le hg_diff hg_bd (μ ^ k • u k) (μ ^ k • v k)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_pos.le k)] at h1
    have h2 : ‖u k - v k‖ ≤ dist u v := by rw [← dist_eq_norm]; exact u.dist_coe_le_dist k
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg hμ_pos.le k)) hε0).trans_eq (by ring))
  change ‖(perronMap A B hδ hα hA hB hμ1 hαμ hg_diff hg0 hε0 hg_bd x₀ u) n -
      (perronMap A B hδ hα hA hB hμ1 hαμ hg_diff hg0 hε0 hg_bd x₀ v) n‖ ≤
    ((1 / 3 : ℝ≥0) : ℝ) * dist u v
  simp only [perronMap, FunLike.coe_add, Pi.add_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
  rw [add_sub_add_left_eq_sub, perronSeries_sub A B hα hB hμ_pos hαμ
    (norm_g_smul_le hg_diff hg0 hε0 hμ_pos hg_bd u)
    (norm_g_smul_le hg_diff hg0 hε0 hμ_pos hg_bd v) n]
  calc ‖perronSeries A B μ (fun k ↦ g (μ ^ k • u k) - g (μ ^ k • v k)) n‖
      ≤ (perronFactor δ α μ * ε) * dist u v :=
        (norm_perronSeries_le A B hδ hα hA hB hμ1 hαμ (mul_nonneg hε0 dist_nonneg) hq_diff n
          ).trans_eq (mul_assoc _ _ _).symm
    _ ≤ ((1 / 3 : ℝ≥0) : ℝ) * dist u v :=
        (mul_le_mul_of_nonneg_right (perronFactor_mul_le_third hδ hα hαδ hμ_low hμ_high hε0 hε)
          dist_nonneg).trans_eq (by norm_num)

omit [CompleteSpace X] in
private lemma orbit_of_perronFixedPt (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ ε : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ1 : 1 + δ < μ) (hαμ : α * μ < 1)
    {g : X × Y → X × Y} (hg_diff : Differentiable ℝ g) (hg0 : g 0 = 0) (hε0 : 0 ≤ ε)
    (hg_bd : ∀ w, ‖fderiv ℝ g w‖ ≤ ε) {x₀ : X} {u : ℕ →ᵇ (X × Y)}
    (hfix : perronMap A B hδ hα hA hB hμ1 hαμ hg_diff hg0 hε0 hg_bd x₀ u = u) :
    let z : ℕ → X × Y := fun n ↦ μ ^ n • u n
    z 0 = (x₀, (u 0).2) ∧
      ∀ n : ℕ, z (n + 1) = (A (z n).1 + (g (z n)).1, B (z n).2 + (g (z n)).2) := by
  intro z
  have hμ_pos : 0 < μ := by linarith
  have hq := norm_g_smul_le hg_diff hg0 hε0 hμ_pos hg_bd u
  have hu_eq : ∀ n : ℕ, u n = (μ⁻¹ ^ n • (A ^ n) x₀, (0 : Y)) +
      perronSeries A B μ (fun k ↦ g (z k)) n := fun n ↦ by
    simpa only [perronMap, perronHeadCLM, FunLike.coe_add, Pi.add_apply,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, z]
      using (DFunLike.congr_fun hfix n).symm
  have hz_eq : ∀ n : ℕ, z n =
      ((A ^ n) x₀ + ∑ k ∈ Finset.range n, (A ^ (n - 1 - k)) (g (z k)).1,
       - ∑' m : ℕ, ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (n + m))).2) := fun n ↦ by
    have hμn : μ ^ n * μ⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hμ_pos.ne', one_pow]
    change μ ^ n • u n = _; rw [hu_eq n, smul_add]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_add, perronSeries, Finset.smul_sum, smul_smul, hμn,
        one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, perronSeries, smul_neg, smul_zero, zero_add]
      congr 1
      have hsum := perronUnstableSummable B hα hB hμ_pos hαμ hq n
      let S : Y →L[ℝ] Y := μ ^ n • ContinuousLinearMap.id ℝ Y
      have hS := (hsum.hasSum.map S S.continuous).tsum_eq.symm
      simpa only [S, smul_apply, ContinuousLinearMap.id_apply, smul_smul, hμn, one_smul,
        Function.comp_apply, z] using hS
  refine ⟨?_, fun n ↦ Prod.ext ?_ ?_⟩
  · have h0 := congrArg Prod.fst (hu_eq 0)
    simp only [pow_zero, one_smul, one_apply_eq_self, Prod.fst_add, perronSeries,
      Finset.range_zero, Finset.sum_empty, add_zero] at h0
    dsimp only [z]; rw [pow_zero, one_smul]; exact Prod.ext h0 rfl
  · rw [congrArg Prod.fst (hz_eq (n + 1)), congrArg Prod.fst (hz_eq n)]; dsimp only
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_apply_eq_self, map_add, map_sum, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    have hsum_eq : ∑ x ∈ Finset.range n, A ((A ^ (n - 1 - x)) (g (z x)).1) =
        ∑ x ∈ Finset.range n, (A ^ (n - x)) (g (z x)).1 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.mp hk
        rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
    rw [← hsum_eq, add_assoc]
  · have hs_u : ∀ m_idx : ℕ, Summable
        (fun m : ℕ ↦ ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (m_idx + m))).2) := fun m_idx ↦ by
      have h1 := perronUnstableSummable B hα hB hμ_pos hαμ hq m_idx
      let S : Y →L[ℝ] Y := μ ^ m_idx • ContinuousLinearMap.id ℝ Y
      have hμn : μ ^ m_idx * μ⁻¹ ^ m_idx = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hμ_pos.ne', one_pow]
      simpa only [S, smul_apply, ContinuousLinearMap.id_apply, smul_smul, hμn, one_smul,
        Function.comp_def, z] using (h1.hasSum.map S S.continuous).summable
    rw [congrArg Prod.snd (hz_eq (n + 1)), congrArg Prod.snd (hz_eq n)]; dsimp only
    rw [(hs_u n).tsum_eq_zero_add, zero_add, pow_one, add_zero]
    have htail : (∑' i : ℕ, ((B.symm : Y →L[ℝ] Y) ^ (i + 1 + 1)) (g (z (n + (i + 1)))).2) =
        B.symm (∑' m : ℕ, ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (n + 1 + m))).2) := by
      have h1 := ((hs_u (n + 1)).hasSum.map (B.symm : Y →L[ℝ] Y)
        (B.symm : Y →L[ℝ] Y).continuous).tsum_eq
      refine (tsum_congr fun m ↦ ?_).trans h1
      change ((B.symm : Y →L[ℝ] Y) ^ (m + 1 + 1)) (g (z (n + (m + 1)))).2 =
        B.symm (((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (n + 1 + m))).2)
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        show n + (m + 1) = n + 1 + m by omega]; rfl
    rw [htail, ContinuousLinearEquiv.coe_coe, neg_add_rev, map_add, map_neg, B.apply_symm_apply,
      map_neg, B.apply_symm_apply]
    abel

omit [CompleteSpace X] in
private lemma perronFixedPt_of_expBounded_orbit (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ ε : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ1 : 1 + δ < μ) (hαμ : α * μ < 1)
    {g : X × Y → X × Y} (hg_diff : Differentiable ℝ g) (hg0 : g 0 = 0) (hε0 : 0 ≤ ε)
    (hg_bd : ∀ w, ‖fderiv ℝ g w‖ ≤ ε) {z : ℕ → X × Y}
    (hstep : ∀ n : ℕ, z (n + 1) = (A (z n).1 + (g (z n)).1, B (z n).2 + (g (z n)).2))
    {C : ℝ} (hbdd : ∀ n : ℕ, ‖μ⁻¹ ^ n • z n‖ ≤ C) :
    let u : ℕ →ᵇ (X × Y) :=
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n ↦ μ⁻¹ ^ n • z n) C hbdd
    perronMap A B hδ hα hA hB hμ1 hαμ hg_diff hg0 hε0 hg_bd (z 0).1 u = u := by
  intro u
  have hμ_pos : 0 < μ := by linarith
  have hrec : ∀ k : ℕ, μ ^ k • u k = z k := fun k ↦ by
    dsimp only [u, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hμ_pos.ne', one_pow, one_smul]
  have hzn_norm : ∀ k : ℕ, ‖z k‖ ≤ C * μ ^ k := fun k ↦ by
    rw [← hrec k, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_pos.le k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd k) (pow_nonneg hμ_pos.le k)
  have hfst : ∀ n : ℕ, (z n).1 =
      (A ^ n) (z 0).1 + ∑ k ∈ Finset.range n, (A ^ (n - 1 - k)) (g (z k)).1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep n]; dsimp only
      rw [ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        one_apply_eq_self, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hsum_eq : ∑ x ∈ Finset.range n, A ((A ^ (n - 1 - x)) (g (z x)).1) =
          ∑ x ∈ Finset.range n, (A ^ (n - x)) (g (z x)).1 := Finset.sum_congr rfl fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.mp hk
        rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
      rw [← hsum_eq, add_assoc]
  have hsnd_fin : ∀ (n M : ℕ), (z n).2 =
      ((B.symm : Y →L[ℝ] Y) ^ M) (z (n + M)).2 -
        ∑ m ∈ Finset.range M, ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (n + m))).2 := fun n M ↦ by
    have hB_pow : ∀ (k : ℕ) (y : Y),
        ((B.symm : Y →L[ℝ] Y) ^ k) (B.symm y) = ((B.symm : Y →L[ℝ] Y) ^ (k + 1)) y := fun k y ↦ by
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; rfl
    induction M with
    | zero => simp
    | succ M ih =>
      have hstep_nm : (z (n + M)).2 = B.symm (z (n + M + 1)).2 - B.symm (g (z (n + M))).2 :=
        B.injective (by
          rw [map_sub, B.apply_symm_apply, B.apply_symm_apply, congrArg Prod.snd (hstep (n + M))]
          dsimp only; abel)
      rw [ih, hstep_nm, map_sub, Finset.sum_range_succ, show n + (M + 1) = n + M + 1 by omega,
        hB_pow, hB_pow]
      abel
  refine BoundedContinuousFunction.ext fun n ↦ ?_
  simp only [perronMap, perronHeadCLM, FunLike.coe_add, Pi.add_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, hrec]
  refine Prod.ext ?_ ?_
  · change (μ⁻¹ ^ n • (A ^ n) (z 0).1) + (perronSeries A B μ (fun k ↦ g (z k)) n).1 = (u n).1
    dsimp only [perronSeries, u, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      Prod.smul_fst]
    rw [hfst n, smul_add, Finset.smul_sum]
  · change (0 : Y) + (perronSeries A B μ (fun k ↦ g (z k)) n).2 = (u n).2
    dsimp only [perronSeries, u, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      Prod.smul_snd]
    have hq : ∀ k : ℕ, ‖g (z k)‖ ≤ (ε * C) * μ ^ k := fun k ↦ by
      have h1 := norm_sub_le_of_fderiv_le hg_diff hg_bd (z k) 0
      rw [hg0, sub_zero, sub_zero] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hzn_norm k) hε0).trans_eq (by ring))
    have hsum := perronUnstableSummable B hα hB hμ_pos hαμ hq n
    have hrem : Tendsto (fun M : ℕ ↦
        μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ M) (z (n + M)).2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun M : ℕ ↦ C * (α * μ) ^ M) (fun M ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) n)]
        have hb1 := norm_pow_apply_le (B.symm : Y →L[ℝ] Y) hα.le hB M (z (n + M)).2
        have hb2 : ‖(z (n + M)).2‖ ≤ C * μ ^ (n + M) :=
          (norm_snd_le (z (n + M))).trans (hzn_norm (n + M))
        have hμn : μ⁻¹ ^ n * μ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hμ_pos.ne', one_pow]
        calc μ⁻¹ ^ n * ‖((B.symm : Y →L[ℝ] Y) ^ M) (z (n + M)).2‖
            ≤ μ⁻¹ ^ n * (α ^ M * (C * μ ^ (n + M))) :=
              mul_le_mul_of_nonneg_left
                (hb1.trans (mul_le_mul_of_nonneg_left hb2 (pow_nonneg hα.le M))) (by positivity)
          _ = C * (α ^ M * μ ^ M) * (μ⁻¹ ^ n * μ ^ n) := by rw [pow_add μ n M]; ring
          _ = C * (α * μ) ^ M := by rw [hμn, mul_one, mul_pow]
      · simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hα.le hμ_pos.le) hαμ).const_mul C
    have hconst : Tendsto (fun M : ℕ ↦
        μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ M) (z (n + M)).2 -
          ∑ m ∈ Finset.range M, μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (n + m))).2)
        atTop (𝓝 (μ⁻¹ ^ n • (z n).2)) := by
      have heq : (fun M : ℕ ↦
          μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ M) (z (n + M)).2 -
            ∑ m ∈ Finset.range M, μ⁻¹ ^ n • ((B.symm : Y →L[ℝ] Y) ^ (m + 1)) (g (z (n + m))).2) =
          fun _ : ℕ ↦ μ⁻¹ ^ n • (z n).2 := by
        ext M; rw [hsnd_fin n M, smul_sub, Finset.smul_sum]
      rw [heq]; exact tendsto_const_nhds
    have hres := tendsto_nhds_unique (hrem.sub hsum.hasSum.tendsto_sum_nat) hconst
    rw [zero_sub] at hres; rw [zero_add, hres]

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma perronLinearTerm_norm_le {μ M : ℝ} (hμ_pos : 0 < μ) (hM : 0 ≤ M)
    (D : ℕ → ((X × Y) →L[ℝ] (X × Y))) (hD : ∀ k, ‖D k‖ ≤ M) (w : ℕ →ᵇ (X × Y)) (k : ℕ) :
    ‖D k (μ ^ k • w k)‖ ≤ (M * ‖w‖) * μ ^ k := by
  rw [map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_pos.le k)]
  exact (mul_le_mul_of_nonneg_left (((D k).le_opNorm (w k)).trans
    (mul_le_mul (hD k) (w.norm_coe_le_norm k) (norm_nonneg _) hM))
    (pow_nonneg hμ_pos.le k)).trans_eq (by ring)

private noncomputable def perronLinearCLM (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ1 : 1 + δ < μ) (hαμ : α * μ < 1)
    (D : ℕ → ((X × Y) →L[ℝ] (X × Y))) {M : ℝ} (hM : 0 ≤ M) (hD : ∀ k, ‖D k‖ ≤ M) :
    (ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y)) :=
  have hμ_pos : 0 < μ := by linarith
  have hq := perronLinearTerm_norm_le hμ_pos hM D hD
  LinearMap.mkContinuous
    { toFun := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (perronSeries A B μ (fun k ↦ D k (μ ^ k • w k)))
        (perronFactor δ α μ * (M * ‖w‖))
        (norm_perronSeries_le A B hδ hα hA hB hμ1 hαμ (mul_nonneg hM (norm_nonneg w)) (hq w))
      map_add' := fun w₁ w₂ ↦ BoundedContinuousFunction.ext fun n ↦ by
        have hsub := perronSeries_sub A B hα hB hμ_pos hαμ (hq (w₁ + w₂)) (hq w₂) n
        have hdiff : (fun k ↦ D k (μ ^ k • (w₁ + w₂) k) - D k (μ ^ k • w₂ k)) =
            fun k ↦ D k (μ ^ k • w₁ k) := by
          ext k <;> simp only [FunLike.coe_add, Pi.add_apply, smul_add, map_add,
            add_sub_cancel_right]
        rw [hdiff] at hsub
        exact eq_add_of_sub_eq hsub
      map_smul' := fun c w ↦ BoundedContinuousFunction.ext fun n ↦ by
        simp only [RingHom.id_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
          FunLike.coe_smul, Pi.smul_apply, smul_comm (μ ^ _) c]
        refine Prod.ext ?_ ?_
        · dsimp only [perronSeries, Prod.smul_fst]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [map_smul, Prod.smul_fst, map_smul, smul_comm]
        · dsimp only [perronSeries, Prod.smul_snd]; rw [smul_neg]; congr 1
          have hs := perronUnstableSummable B hα hB hμ_pos hαμ (hq w) n
          let S : Y →L[ℝ] Y := c • ContinuousLinearMap.id ℝ Y
          exact (tsum_congr fun m ↦ by
            rw [map_smul, Prod.smul_snd, map_smul, smul_comm]; rfl).trans
            (hs.hasSum.map S S.continuous).tsum_eq }
    (perronFactor δ α μ * M) fun w ↦ by
      rw [mul_assoc]
      exact (BoundedContinuousFunction.norm_le
        (mul_nonneg (perronFactor_nonneg α hμ1) (mul_nonneg hM (norm_nonneg w)))).mpr
        (norm_perronSeries_le A B hδ hα hA hB hμ1 hαμ (mul_nonneg hM (norm_nonneg w)) (hq w))

omit [CompleteSpace X] in
private lemma norm_perronLinearCLM_le (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α μ : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖)
    (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖) (hμ1 : 1 + δ < μ) (hαμ : α * μ < 1)
    (D : ℕ → ((X × Y) →L[ℝ] (X × Y))) {M : ℝ} (hM : 0 ≤ M) (hD : ∀ k, ‖D k‖ ≤ M) :
    ‖perronLinearCLM A B hδ hα hA hB hμ1 hαμ D hM hD‖ ≤ perronFactor δ α μ * M :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (perronFactor_nonneg α hμ1) hM) fun w ↦ by
    rw [mul_assoc]
    exact (BoundedContinuousFunction.norm_le (mul_nonneg (perronFactor_nonneg α hμ1)
      (mul_nonneg hM (norm_nonneg w)))).mpr
      (norm_perronSeries_le A B hδ hα hA hB hμ1 hαμ (mul_nonneg hM (norm_nonneg w))
        (perronLinearTerm_norm_le (by linarith) hM D hD w))

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma contractingWith_affinePerron
    (A₀ : X →L[ℝ] (ℕ →ᵇ (X × Y))) (L : (ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y)))
    (hL : ‖L‖ ≤ 1 / 3) (dx : X) : ContractingWith (1 / 3 : ℝ≥0) (fun w ↦ A₀ dx + L w) :=
  ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    exact (L.le_opNorm (w₁ - w₂)).trans
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (by norm_num))⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_le_three_halves_sub
    (L : (ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y))) (hL : ‖L‖ ≤ 1 / 3) (v : ℕ →ᵇ (X × Y)) :
    ‖v‖ ≤ (3 / 2 : ℝ) * ‖v - L v‖ := by
  have h1 : ‖v‖ - ‖L v‖ ≤ ‖v - L v‖ := norm_sub_norm_le v (L v)
  have h2 : ‖L v‖ ≤ (1 / 3) * ‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  linarith

private noncomputable def solvePerronLinearCLM
    (A₀ : X →L[ℝ] (ℕ →ᵇ (X × Y))) (L : (ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y)))
    (hL : ‖L‖ ≤ 1 / 3) : X →L[ℝ] (ℕ →ᵇ (X × Y)) :=
  have hcontr := contractingWith_affinePerron A₀ L hL
  have hfix : ∀ dx : X,
      A₀ dx + L ((hcontr dx).fixedPoint (fun w ↦ A₀ dx + L w)) =
        (hcontr dx).fixedPoint (fun w ↦ A₀ dx + L w) :=
    fun dx ↦ (hcontr dx).fixedPoint_isFixedPt.eq
  LinearMap.mkContinuous
    { toFun := fun dx ↦ (hcontr dx).fixedPoint (fun w ↦ A₀ dx + L w)
      map_add' := fun x₁ x₂ ↦ ((hcontr (x₁ + x₂)).fixedPoint_unique <| by
        dsimp only [Function.IsFixedPt]
        rw [map_add, map_add, add_add_add_comm, hfix x₁, hfix x₂]).symm
      map_smul' := fun c dx ↦ ((hcontr (c • dx)).fixedPoint_unique <| by
        dsimp only [Function.IsFixedPt, RingHom.id_apply]
        have h := congrArg (c • ·) (hfix dx)
        rw [smul_add, ← map_smul, ← map_smul] at h
        exact h).symm }
    ((3 / 2 : ℝ) * ‖A₀‖) fun dx ↦ (norm_le_three_halves_sub L hL _).trans (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [sub_eq_of_eq_add (hfix dx).symm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A₀.le_opNorm dx) (by norm_num))

private lemma solvePerronLinearCLM_fixed
    (A₀ : X →L[ℝ] (ℕ →ᵇ (X × Y))) (L : (ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y)))
    (hL : ‖L‖ ≤ 1 / 3) (dx : X) :
    A₀ dx + L (solvePerronLinearCLM A₀ L hL dx) = solvePerronLinearCLM A₀ L hL dx :=
  (contractingWith_affinePerron A₀ L hL dx).fixedPoint_isFixedPt.eq

private lemma solvePerronLinearCLM_norm_le
    (A₀ : X →L[ℝ] (ℕ →ᵇ (X × Y))) (L : (ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y)))
    (hL : ‖L‖ ≤ 1 / 3) : ‖solvePerronLinearCLM A₀ L hL‖ ≤ (3 / 2 : ℝ) * ‖A₀‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dx ↦
    (norm_le_three_halves_sub L hL _).trans (by
      rw [sub_eq_of_eq_add (solvePerronLinearCLM_fixed A₀ L hL dx).symm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A₀.le_opNorm dx) (by norm_num))

/-- **Vanderbauwhede–Iooss Split-Product Banach `C¹` Center-Stable Graph Theorem.**
Given a center-stable bounded linear operator `A : X →L[ℝ] X` (`‖A x‖ ≤ (1 + δ) * ‖x‖`) and an
unstable linear automorphism `B : Y ≃L[ℝ] Y` (`‖B⁻¹ y‖ ≤ α * ‖y‖`) on real Banach spaces `X, Y`
with `0 < δ`, `0 < α`, and `α * (1 + δ) < 1`, every `C¹` perturbation `g : X × Y → X × Y`
with `g 0 = 0` and `‖fderiv ℝ g w‖ ≤ centerStableSplitThreshold δ α` admits a `C¹` center-stable
graph `h : X → Y` characterized by `μ₁`-exponentially bounded forward orbits. -/
theorem exists_splitCenterStableGraph (A : X →L[ℝ] X) (B : Y ≃L[ℝ] Y) {δ α : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hαδ : α * (1 + δ) < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖) (hB : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖)
    {g : X × Y → X × Y} (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0)
    (hg_bd : ∀ w : X × Y, ‖fderiv ℝ g w‖ ≤ centerStableSplitThreshold δ α) :
    let F : X × Y → X × Y := fun z ↦ (A z.1 + (g z).1, B z.2 + (g z).2)
    let μ₁ : ℝ := centerStableWeightOne δ α
    ∃ h : X → Y,
      ContDiff ℝ 1 h ∧
      h 0 = 0 ∧
      (fderiv ℝ g 0 = 0 → fderiv ℝ h 0 = 0) ∧
      (∀ z : X × Y, z.2 = h z.1 ↔ BddAbove (Set.range fun n : ℕ ↦ μ₁⁻¹ ^ n * ‖F^[n] z‖)) ∧
      (∀ z : X × Y, z.2 = h z.1 → (F z).2 = h (F z).1) ∧
      (∀ z : X × Y, BddAbove (Set.range fun n : ℕ ↦ ‖F^[n] z‖) → z.2 = h z.1) := by
  intro F μ₁
  let μ₂ : ℝ := centerStableWeightTwo δ α
  let ε : ℝ := centerStableSplitThreshold δ α
  obtain ⟨_, (hμ₁_gt : 1 + δ < μ₁), (hμ₁_lt_μ₂ : μ₁ < μ₂), _, (hαμ₂ : α * μ₂ < 1)⟩ :=
    weight_bounds hδ hα hαδ
  have hμ₂_gt : 1 + δ < μ₂ := hμ₁_gt.trans hμ₁_lt_μ₂
  have hμ₁_pos : 0 < μ₁ := by linarith
  have hμ₂_pos : 0 < μ₂ := by linarith
  have hαμ₁ : α * μ₁ < 1 := (mul_lt_mul_of_pos_left hμ₁_lt_μ₂ hα).trans hαμ₂
  have hε0 : 0 ≤ ε := (centerStableSplitThreshold_pos hδ hα hαδ).le
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  let Ψ₁ := perronMap A B hδ hα hA hB hμ₁_gt hαμ₁ hg_diff hg0 hε0 hg_bd
  let Ψ₂ := perronMap A B hδ hα hA hB hμ₂_gt hαμ₂ hg_diff hg0 hε0 hg_bd
  have hc₁ : ∀ x₀, ContractingWith (1 / 3 : ℝ≥0) (Ψ₁ x₀) :=
    contractingWith_perronMap A B hδ hα hαδ hA hB le_rfl hμ₁_lt_μ₂.le hg_diff hg0 hε0 le_rfl hg_bd
  have hc₂ : ∀ x₀, ContractingWith (1 / 3 : ℝ≥0) (Ψ₂ x₀) :=
    contractingWith_perronMap A B hδ hα hαδ hA hB hμ₁_lt_μ₂.le le_rfl hg_diff hg0 hε0 le_rfl hg_bd
  let u₁ : X → (ℕ →ᵇ (X × Y)) := fun x₀ ↦ (hc₁ x₀).fixedPoint (Ψ₁ x₀)
  let u₂ : X → (ℕ →ᵇ (X × Y)) := fun x₀ ↦ (hc₂ x₀).fixedPoint (Ψ₂ x₀)
  have hu₁_fix : ∀ x₀, Ψ₁ x₀ (u₁ x₀) = u₁ x₀ := fun x₀ ↦ (hc₁ x₀).fixedPoint_isFixedPt
  have hu₂_fix : ∀ x₀, Ψ₂ x₀ (u₂ x₀) = u₂ x₀ := fun x₀ ↦ (hc₂ x₀).fixedPoint_isFixedPt
  have hu₁_lip : ∀ x₁ x₂ : X, ‖u₁ x₁ - u₁ x₂‖ ≤ (3 / 2 : ℝ) * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    have hd := (hc₁ x₁).fixedPoint_lipschitz_in_map (hc₁ x₂) (C := ‖x₁ - x₂‖) fun w ↦ by
      rw [dist_eq_norm]; dsimp only [Ψ₁, perronMap]; rw [add_sub_add_right_eq_sub, ← map_sub]
      exact ((perronHeadCLM (Y := Y) A hδ hA hμ₁_gt).le_opNorm (x₁ - x₂)).trans <|
        (mul_le_mul_of_nonneg_right (norm_perronHeadCLM_le A hδ hA hμ₁_gt)
          (norm_nonneg _)).trans_eq (one_mul _)
    rw [dist_eq_norm] at hd; exact hd.trans_eq (by norm_num; ring)
  have hu₂_compat : ∀ (x₀ : X) (n : ℕ), u₂ x₀ n = (μ₁ / μ₂) ^ n • u₁ x₀ n := fun x₀ n ↦ by
    obtain ⟨h0, hstep⟩ := orbit_of_perronFixedPt A B hδ hα hA hB hμ₁_gt hαμ₁
      hg_diff hg0 hε0 hg_bd (hu₁_fix x₀)
    have hbd : ∀ k : ℕ, ‖μ₂⁻¹ ^ k • (μ₁ ^ k • u₁ x₀ k)‖ ≤ ‖u₁ x₀‖ := fun k ↦ by
      rw [smul_smul, ← mul_pow, inv_mul_eq_div, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (div_nonneg hμ₁_pos.le hμ₂_pos.le) k)]
      exact (mul_le_mul (pow_le_one₀ (div_nonneg hμ₁_pos.le hμ₂_pos.le)
        ((div_le_one hμ₂_pos).mpr hμ₁_lt_μ₂.le)) ((u₁ x₀).norm_coe_le_norm k) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have hfix2 := perronFixedPt_of_expBounded_orbit A B hδ hα hA hB hμ₂_gt hαμ₂
      hg_diff hg0 hε0 hg_bd hstep hbd
    rw [congrArg Prod.fst h0] at hfix2
    simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, smul_smul, ← mul_pow,
      inv_mul_eq_div] using DFunLike.congr_fun ((hc₂ x₀).fixedPoint_unique hfix2).symm n
  let z_orb : X → ℕ → X × Y := fun x₀ k ↦ μ₁ ^ k • u₁ x₀ k
  have hz_orb_eq₂ : ∀ (x₀ : X) (k : ℕ), μ₂ ^ k • u₂ x₀ k = z_orb x₀ k := fun x₀ k ↦ by
    rw [hu₂_compat x₀ k, smul_smul, ← mul_pow, mul_div_cancel₀ _ hμ₂_pos.ne']
  have hz_orb_lip : ∀ (x₁ x₂ : X) (k : ℕ),
      ‖z_orb x₁ k - z_orb x₂ k‖ ≤ (3 / 2 : ℝ) * μ₁ ^ k * ‖x₁ - x₂‖ := fun x₁ x₂ k ↦ by
    dsimp only [z_orb]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ₁_pos.le k)]
    exact (mul_le_mul_of_nonneg_left (((u₁ x₁ - u₁ x₂).norm_coe_le_norm k).trans (hu₁_lip x₁ x₂))
      (pow_nonneg hμ₁_pos.le k)).trans_eq (by ring)
  let Dg : X → ℕ → ((X × Y) →L[ℝ] (X × Y)) := fun x₀ k ↦ fderiv ℝ g (z_orb x₀ k)
  let L₁ : X → ((ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y))) := fun x₀ ↦
    perronLinearCLM A B hδ hα hA hB hμ₁_gt hαμ₁ (Dg x₀) hε0 fun _ ↦ hg_bd _
  let L₂ : X → ((ℕ →ᵇ (X × Y)) →L[ℝ] (ℕ →ᵇ (X × Y))) := fun x₀ ↦
    perronLinearCLM A B hδ hα hA hB hμ₂_gt hαμ₂ (Dg x₀) hε0 fun _ ↦ hg_bd _
  have hL₁_bd : ∀ x₀, ‖L₁ x₀‖ ≤ 1 / 3 := fun x₀ ↦
    (norm_perronLinearCLM_le A B hδ hα hA hB hμ₁_gt hαμ₁ (Dg x₀) hε0 _).trans
      (perronFactor_mul_le_third hδ hα hαδ le_rfl hμ₁_lt_μ₂.le hε0 le_rfl)
  have hL₂_bd : ∀ x₀, ‖L₂ x₀‖ ≤ 1 / 3 := fun x₀ ↦
    (norm_perronLinearCLM_le A B hδ hα hA hB hμ₂_gt hαμ₂ (Dg x₀) hε0 _).trans
      (perronFactor_mul_le_third hδ hα hαδ hμ₁_lt_μ₂.le le_rfl hε0 le_rfl)
  let A₀₁ := perronHeadCLM (Y := Y) A hδ hA hμ₁_gt
  let A₀₂ := perronHeadCLM (Y := Y) A hδ hA hμ₂_gt
  let D_u₁ : X → (X →L[ℝ] (ℕ →ᵇ (X × Y))) := fun x₀ ↦ solvePerronLinearCLM A₀₁ (L₁ x₀) (hL₁_bd x₀)
  let D_u₂ : X → (X →L[ℝ] (ℕ →ᵇ (X × Y))) := fun x₀ ↦ solvePerronLinearCLM A₀₂ (L₂ x₀) (hL₂_bd x₀)
  have hD_u₁_norm : ∀ (x₀ dx : X), ‖D_u₁ x₀ dx‖ ≤ (3 / 2 : ℝ) * ‖dx‖ := fun x₀ dx ↦
    ((D_u₁ x₀).le_opNorm dx).trans <| (mul_le_mul_of_nonneg_right
      ((solvePerronLinearCLM_norm_le A₀₁ (L₁ x₀) (hL₁_bd x₀)).trans
        (mul_le_mul_of_nonneg_left (norm_perronHeadCLM_le A hδ hA hμ₁_gt) (by norm_num)))
      (norm_nonneg dx)).trans_eq (by ring)
  have hr_pos : 0 ≤ μ₁ / μ₂ := div_nonneg hμ₁_pos.le hμ₂_pos.le
  have hr_lt : μ₁ / μ₂ < 1 := (div_lt_one hμ₂_pos).mpr hμ₁_lt_μ₂
  have hD_compat : ∀ (x₀ dx : X) (n : ℕ), D_u₂ x₀ dx n = (μ₁ / μ₂) ^ n • D_u₁ x₀ dx n := by
    intro x₀ dx n
    have hbd : ∀ k : ℕ, ‖(μ₁ / μ₂) ^ k • D_u₁ x₀ dx k‖ ≤ ‖D_u₁ x₀ dx‖ := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr_pos k)]
      exact (mul_le_mul (pow_le_one₀ hr_pos hr_lt.le) ((D_u₁ x₀ dx).norm_coe_le_norm k)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    let w : ℕ →ᵇ (X × Y) := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun k ↦ (μ₁ / μ₂) ^ k • D_u₁ x₀ dx k) ‖D_u₁ x₀ dx‖ hbd
    have hw_fix : A₀₂ dx + L₂ x₀ w = w := BoundedContinuousFunction.ext fun k ↦ by
      have hk1 := DFunLike.congr_fun (solvePerronLinearCLM_fixed A₀₁ (L₁ x₀) (hL₁_bd x₀) dx) k
      have h_in : ∀ j : ℕ, μ₂ ^ j • ((μ₁ / μ₂) ^ j • D_u₁ x₀ dx j) = μ₁ ^ j • D_u₁ x₀ dx j :=
        fun j ↦ by rw [smul_smul, ← mul_pow, mul_div_cancel₀ _ hμ₂_pos.ne']
      have hk1' : ((μ₁ / μ₂) ^ k : ℝ) • (A₀₁ dx + L₁ x₀ (D_u₁ x₀ dx)) k =
          (μ₁ / μ₂) ^ k • D_u₁ x₀ dx k := congrArg ((μ₁ / μ₂) ^ k • ·) hk1
      dsimp only [w, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      rw [← hk1']
      dsimp only [A₀₁, A₀₂, L₁, L₂, perronHeadCLM, perronLinearCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      simp only [FunLike.coe_add, Pi.add_apply,
        BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      rw [show (fun j ↦ Dg x₀ j (μ₂ ^ j • ((μ₁ / μ₂) ^ j • D_u₁ x₀ dx j))) =
          fun j ↦ Dg x₀ j (μ₁ ^ j • D_u₁ x₀ dx j) from
        funext fun j ↦ congrArg (Dg x₀ j) (h_in j), smul_add]
      have hscal : (μ₁ / μ₂) ^ k * μ₁⁻¹ ^ k = μ₂⁻¹ ^ k := by
        rw [← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hμ₁_pos.ne', one_div]
      refine Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, perronSeries, Finset.smul_sum,
        smul_smul, hscal]) ?_
      simp only [Prod.snd_add, Prod.smul_snd, perronSeries, smul_neg, smul_zero, zero_add]
      congr 1
      have hq1 : ∀ j : ℕ, ‖Dg x₀ j (μ₁ ^ j • D_u₁ x₀ dx j)‖ ≤
          (ε * ‖D_u₁ x₀ dx‖) * μ₁ ^ j := fun j ↦ by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ₁_pos.le j)]
        have hb := ((Dg x₀ j).le_opNorm (D_u₁ x₀ dx j)).trans
          (mul_le_mul (hg_bd _) ((D_u₁ x₀ dx).norm_coe_le_norm j) (norm_nonneg _) hε0)
        exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hμ₁_pos.le j)).trans_eq (by ring)
      have hs1 := perronUnstableSummable B hα hB hμ₁_pos hαμ₁ hq1 k
      let S : Y →L[ℝ] Y := (μ₁ / μ₂) ^ k • ContinuousLinearMap.id ℝ Y
      have hmap := (hs1.hasSum.map S S.continuous).tsum_eq
      dsimp only [S] at hmap
      simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hmap
      rw [← hmap]
      exact tsum_congr fun m ↦ by rw [smul_smul, hscal]
    have hcontr2 := contractingWith_affinePerron A₀₂ (L₂ x₀) (hL₂_bd x₀) dx
    exact DFunLike.congr_fun
      ((hcontr2.fixedPoint_unique (solvePerronLinearCLM_fixed A₀₂ (L₂ x₀) (hL₂_bd x₀) dx)).trans
        (hcontr2.fixedPoint_unique hw_fix).symm) n
  have hinv₂ := fun x₀ ↦ norm_le_three_halves_sub (L₂ x₀) (hL₂_bd x₀)
  have hz_cont : ∀ j : ℕ, Continuous (fun x : X ↦ z_orb x j) := fun j ↦
    (lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal ((3 / 2 : ℝ) * μ₁ ^ j) (by positivity)]
      exact hz_orb_lip x₁ x₂ j).continuous
  have hD_cont : Continuous D_u₂ := by
    rw [continuous_iff_continuousAt]; intro x₀; dsimp only [ContinuousAt]
    rw [Metric.tendsto_nhds]; intro η hη
    have hlimN : Tendsto (fun N : ℕ ↦
        (3 / 2 : ℝ) * perronFactor δ α μ₂ * (3 * ε * (μ₁ / μ₂) ^ N)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos hr_lt).const_mul
        (3 * ε) |>.const_mul ((3 / 2 : ℝ) * perronFactor δ α μ₂)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp hlimN).2 (η / 2) (half_pos hη))
    have hsum_cont : ∀ M : ℕ, Tendsto (fun x : X ↦
        ∑ j ∈ Finset.range M, ‖Dg x₀ j - Dg x j‖) (𝓝 x₀) (𝓝 0) := fun M ↦ by
      induction M with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact tendsto_const_nhds
      | succ k ih =>
        have hc : Continuous (fun x : X ↦ Dg x k) :=
          (hg.continuous_fderiv one_ne_zero).comp (hz_cont k)
        have hk : Tendsto (fun x : X ↦ ‖Dg x₀ k - Dg x k‖) (𝓝 x₀) (𝓝 0) := by
          simpa only [sub_self, norm_zero] using
            ((tendsto_const_nhds (x := Dg x₀ k)).sub (hc.continuousAt (x := x₀))).norm
        simpa only [Finset.sum_range_succ, add_zero] using ih.add hk
    have hfin_ev : ∀ᶠ x in 𝓝 x₀, (3 / 2 : ℝ) * perronFactor δ α μ₂ *
        ((3 / 2 : ℝ) * ∑ j ∈ Finset.range N, ‖Dg x₀ j - Dg x j‖) < η / 2 := by
      have h0 := (hsum_cont N).const_mul (3 / 2 : ℝ) |>.const_mul
        ((3 / 2 : ℝ) * perronFactor δ α μ₂)
      rw [mul_zero, mul_zero] at h0; exact (tendsto_order.mp h0).2 (η / 2) (half_pos hη)
    refine hfin_ev.mono fun x hx ↦ ?_
    rw [dist_comm, dist_eq_norm]
    let M_x : ℝ := (3 / 2 : ℝ) * (∑ j ∈ Finset.range N, ‖Dg x₀ j - Dg x j‖) +
      3 * ε * (μ₁ / μ₂) ^ N
    have hM_x_nonneg : 0 ≤ M_x := add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)
    have hop_le : ‖D_u₂ x₀ - D_u₂ x‖ ≤ (3 / 2 : ℝ) * perronFactor δ α μ₂ * M_x := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
        (mul_nonneg (by norm_num) (perronFactor_nonneg α hμ₂_gt)) hM_x_nonneg) fun dx ↦ ?_
      let w := D_u₂ x₀ dx - D_u₂ x dx
      have hw_eq : w - L₂ x w = (L₂ x₀ - L₂ x) (D_u₂ x₀ dx) := by
        have hf0 := solvePerronLinearCLM_fixed A₀₂ (L₂ x₀) (hL₂_bd x₀) dx
        have hfx := solvePerronLinearCLM_fixed A₀₂ (L₂ x) (hL₂_bd x) dx
        dsimp only [w]; rw [sub_apply, map_sub]
        calc (D_u₂ x₀ dx - D_u₂ x dx) - (L₂ x (D_u₂ x₀ dx) - L₂ x (D_u₂ x dx))
            = (D_u₂ x₀ dx - (D_u₂ x dx - L₂ x (D_u₂ x dx))) - L₂ x (D_u₂ x₀ dx) := by abel
          _ = (D_u₂ x₀ dx - A₀₂ dx) - L₂ x (D_u₂ x₀ dx) := by rw [sub_eq_of_eq_add hfx.symm]
          _ = L₂ x₀ (D_u₂ x₀ dx) - L₂ x (D_u₂ x₀ dx) := by rw [sub_eq_of_eq_add' hf0.symm]
      have hq_d : ∀ (y : X) (k : ℕ),
          ‖Dg y k (μ₂ ^ k • D_u₂ x₀ dx k)‖ ≤ (ε * ‖D_u₂ x₀ dx‖) * μ₂ ^ k := fun y k ↦ by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ₂_pos.le k)]
        exact (mul_le_mul_of_nonneg_left (((Dg y k).le_opNorm _).trans
          (mul_le_mul (hg_bd _) ((D_u₂ x₀ dx).norm_coe_le_norm k) (norm_nonneg _) hε0))
          (pow_nonneg hμ₂_pos.le k)).trans_eq (by ring)
      have hq_diff : ∀ k : ℕ,
          ‖Dg x₀ k (μ₂ ^ k • D_u₂ x₀ dx k) - Dg x k (μ₂ ^ k • D_u₂ x₀ dx k)‖ ≤
            (M_x * ‖dx‖) * μ₂ ^ k := fun k ↦ by
        rw [← sub_apply, map_smul, hD_compat x₀ dx k, map_smul, norm_smul,
          Real.norm_of_nonneg (pow_nonneg hμ₂_pos.le k), norm_smul,
          Real.norm_of_nonneg (pow_nonneg hr_pos k), mul_comm (μ₂ ^ k)]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hμ₂_pos.le k)
        have hdu : ‖D_u₁ x₀ dx k‖ ≤ (3 / 2 : ℝ) * ‖dx‖ :=
          ((D_u₁ x₀ dx).norm_coe_le_norm k).trans (hD_u₁_norm x₀ dx)
        by_cases hk : k < N
        · have hle_sum : ‖Dg x₀ k - Dg x k‖ ≤ ∑ j ∈ Finset.range N, ‖Dg x₀ j - Dg x j‖ :=
            Finset.single_le_sum (f := fun j ↦ ‖Dg x₀ j - Dg x j‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
          calc (μ₁ / μ₂) ^ k * ‖(Dg x₀ k - Dg x k) (D_u₁ x₀ dx k)‖
              ≤ 1 * (‖Dg x₀ k - Dg x k‖ * ((3 / 2 : ℝ) * ‖dx‖)) :=
                mul_le_mul (pow_le_one₀ hr_pos hr_lt.le) (((Dg x₀ k - Dg x k).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))) (norm_nonneg _) zero_le_one
            _ ≤ (∑ j ∈ Finset.range N, ‖Dg x₀ j - Dg x j‖) * ((3 / 2 : ℝ) * ‖dx‖) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right hle_sum (by positivity)
            _ ≤ M_x * ‖dx‖ := by
                dsimp only [M_x]; linarith [show 0 ≤ 3 * ε * (μ₁ / μ₂) ^ N * ‖dx‖ by positivity]
        · have h2eps : ‖Dg x₀ k - Dg x k‖ ≤ 2 * ε :=
            (norm_sub_le _ _).trans (by linarith [hg_bd (z_orb x₀ k), hg_bd (z_orb x k)])
          calc (μ₁ / μ₂) ^ k * ‖(Dg x₀ k - Dg x k) (D_u₁ x₀ dx k)‖
              ≤ (μ₁ / μ₂) ^ N * ((2 * ε) * ((3 / 2 : ℝ) * ‖dx‖)) :=
                mul_le_mul (pow_le_pow_of_le_one hr_pos hr_lt.le (le_of_not_gt hk))
                  (((Dg x₀ k - Dg x k).le_opNorm _).trans
                    (mul_le_mul h2eps hdu (norm_nonneg _) (by positivity)))
                  (norm_nonneg _) (pow_nonneg hr_pos N)
            _ ≤ M_x * ‖dx‖ := by
                dsimp only [M_x]
                linarith [show 0 ≤ (3 / 2 : ℝ) * (∑ j ∈ Finset.range N,
                  ‖Dg x₀ j - Dg x j‖) * ‖dx‖ by positivity]
      have hrhs_bd : ‖(L₂ x₀ - L₂ x) (D_u₂ x₀ dx)‖ ≤ perronFactor δ α μ₂ * (M_x * ‖dx‖) := by
        refine (BoundedContinuousFunction.norm_le (mul_nonneg (perronFactor_nonneg α hμ₂_gt)
          (mul_nonneg hM_x_nonneg (norm_nonneg dx)))).mpr fun n ↦ ?_
        simp only [L₂, perronLinearCLM, sub_apply, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk,
          BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
        rw [perronSeries_sub A B hα hB hμ₂_pos hαμ₂ (hq_d x₀) (hq_d x) n]
        exact norm_perronSeries_le A B hδ hα hA hB hμ₂_gt hαμ₂
          (mul_nonneg hM_x_nonneg (norm_nonneg dx)) hq_diff n
      exact (hinv₂ x w).trans (by
        rw [hw_eq]; exact (mul_le_mul_of_nonneg_left hrhs_bd (by norm_num)).trans_eq (by ring))
    have hsplit : (3 / 2 : ℝ) * perronFactor δ α μ₂ * M_x < η := by
      dsimp only [M_x]; linarith [hN N le_rfl]
    exact hop_le.trans_lt hsplit
  have hu₂_fderiv : ∀ x₀ : X, HasFDerivAt u₂ (D_u₂ x₀) x₀ := fun x₀ ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro η hη
    let K : ℝ := (3 / 2 : ℝ) * perronFactor δ α μ₂ + 1
    have hK_pos : 0 < K := by have := perronFactor_nonneg α hμ₂_gt (δ := δ); positivity
    let η' : ℝ := (2 / 3 : ℝ) * (η / K)
    have hη'_pos : 0 < η' := by positivity
    have hlimN : Tendsto (fun N : ℕ ↦ K * (3 * ε * (μ₁ / μ₂) ^ N)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos hr_lt).const_mul (3 * ε) |>.const_mul K
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlimN).2 η hη)
    have hex_ρ : ∀ j : ℕ, ∃ ρ_j > 0, ∀ w ∈ ball (z_orb x₀ j) ρ_j,
        ‖fderiv ℝ g w - Dg x₀ j‖ ≤ η' := fun j ↦ by
      obtain ⟨ρ_j, hρ_j, hball_j⟩ := Metric.continuousAt_iff.mp
        ((hg.continuous_fderiv one_ne_zero).continuousAt (x := z_orb x₀ j)) η' hη'_pos
      exact ⟨ρ_j, hρ_j, fun w hw ↦ by
        rw [← dist_eq_norm]; exact (hball_j (mem_ball.mp hw)).le⟩
    choose ρ_fn hρ_pos hρ_bd using hex_ρ
    have hev_fin : ∀ᶠ dx in 𝓝 (0 : X),
        ∀ j ∈ Finset.range N, z_orb (x₀ + dx) j ∈ ball (z_orb x₀ j) (ρ_fn j) := by
      rw [Finset.eventually_all]
      intro j _
      have hz_dx : ContinuousAt (fun dx : X ↦ z_orb (x₀ + dx) j) 0 :=
        (hz_cont j).continuousAt.comp (continuousAt_const.add continuousAt_id)
      simpa only [add_zero, ← Metric.mem_ball] using
        Metric.tendsto_nhds.mp hz_dx (ρ_fn j) (hρ_pos j)
    refine hev_fin.mono fun dx hdx ↦ ?_
    let r_dx := u₂ (x₀ + dx) - u₂ x₀ - D_u₂ x₀ dx
    let C_η : ℝ := max ((3 / 2 : ℝ) * η') (3 * ε * (μ₁ / μ₂) ^ N)
    have hC_η_nonneg : 0 ≤ C_η := le_max_of_le_left (by positivity)
    have hr_eq : ∀ n : ℕ, (r_dx - L₂ x₀ r_dx) n =
        perronSeries A B μ₂ (fun k ↦ g (z_orb (x₀ + dx) k) - g (z_orb x₀ k) -
          Dg x₀ k (z_orb (x₀ + dx) k - z_orb x₀ k)) n := fun n ↦ by
      have hlin : r_dx - L₂ x₀ r_dx =
          (u₂ (x₀ + dx) - A₀₂ (x₀ + dx)) - (u₂ x₀ - A₀₂ x₀) - L₂ x₀ (u₂ (x₀ + dx) - u₂ x₀) := by
        dsimp only [r_dx]
        have hd_eq : D_u₂ x₀ dx - L₂ x₀ (D_u₂ x₀ dx) = A₀₂ dx :=
          sub_eq_of_eq_add (solvePerronLinearCLM_fixed A₀₂ (L₂ x₀) (hL₂_bd x₀) dx).symm
        rw [map_sub, map_sub, map_add A₀₂ x₀ dx, ← hd_eq]
        abel
      rw [DFunLike.congr_fun hlin n]
      have hp_eq : ∀ y : X, (u₂ y - A₀₂ y) n = perronSeries A B μ₂ (fun k ↦ g (z_orb y k)) n :=
        fun y ↦ by
          simpa only [Ψ₂, perronMap, A₀₂, add_sub_cancel_left,
            BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, hz_orb_eq₂] using
            DFunLike.congr_fun (sub_eq_of_eq_add' (hu₂_fix y).symm) n
      have hpL : L₂ x₀ (u₂ (x₀ + dx) - u₂ x₀) n =
          perronSeries A B μ₂ (fun k ↦ Dg x₀ k (z_orb (x₀ + dx) k - z_orb x₀ k)) n := by
        dsimp only [L₂, perronLinearCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
        exact congrArg (fun f ↦ perronSeries A B μ₂ f n) <| funext fun k ↦ by
          rw [FunLike.coe_sub, Pi.sub_apply, smul_sub, hz_orb_eq₂, hz_orb_eq₂]
      have hqg : ∀ (y : X) (k : ℕ), ‖g (z_orb y k)‖ ≤ (ε * ‖u₂ y‖) * μ₂ ^ k := fun y k ↦ by
        simpa only [hz_orb_eq₂] using norm_g_smul_le hg_diff hg0 hε0 hμ₂_pos hg_bd (u₂ y) k
      have hqL : ∀ k, ‖Dg x₀ k (z_orb (x₀ + dx) k - z_orb x₀ k)‖ ≤
          (ε * ‖u₂ (x₀ + dx) - u₂ x₀‖) * μ₂ ^ k := fun k ↦ by
        rw [← hz_orb_eq₂, ← hz_orb_eq₂, ← smul_sub, map_smul, norm_smul,
          Real.norm_of_nonneg (pow_nonneg hμ₂_pos.le k)]
        exact (mul_le_mul_of_nonneg_left (((Dg x₀ k).le_opNorm _).trans
          (mul_le_mul (hg_bd _) ((u₂ (x₀ + dx) - u₂ x₀).norm_coe_le_norm k) (norm_nonneg _) hε0))
          (pow_nonneg hμ₂_pos.le k)).trans_eq (by ring)
      have hqg_diff : ∀ k, ‖g (z_orb (x₀ + dx) k) - g (z_orb x₀ k)‖ ≤
          (ε * (‖u₂ (x₀ + dx)‖ + ‖u₂ x₀‖)) * μ₂ ^ k := fun k ↦
        (norm_sub_le _ _).trans ((add_le_add (hqg (x₀ + dx) k) (hqg x₀ k)).trans_eq (by ring))
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply,
        hp_eq (x₀ + dx), hp_eq x₀, hpL,
        perronSeries_sub A B hα hB hμ₂_pos hαμ₂ (hqg (x₀ + dx)) (hqg x₀) n,
        perronSeries_sub A B hα hB hμ₂_pos hαμ₂ hqg_diff hqL n]
    have hq_rem : ∀ k : ℕ, ‖g (z_orb (x₀ + dx) k) - g (z_orb x₀ k) -
        Dg x₀ k (z_orb (x₀ + dx) k - z_orb x₀ k)‖ ≤ (C_η * ‖dx‖) * μ₂ ^ k := fun k ↦ by
      have hdz : ‖z_orb (x₀ + dx) k - z_orb x₀ k‖ ≤ (3 / 2 : ℝ) * μ₁ ^ k * ‖dx‖ := by
        simpa only [add_sub_cancel_left] using hz_orb_lip (x₀ + dx) x₀ k
      have hpow : μ₁ ^ k = (μ₁ / μ₂) ^ k * μ₂ ^ k := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hμ₂_pos.ne')]
      by_cases hk : k < N
      · have hmvt := (convex_ball (z_orb x₀ k) (ρ_fn k)).norm_image_sub_le_of_norm_fderiv_le'
          (fun w _ ↦ hg_diff w) (fun w hw ↦ hρ_bd k w hw)
          (mem_ball_self (hρ_pos k)) (hdx k (Finset.mem_range.mpr hk))
        have h1 : η' * ((3 / 2 : ℝ) * μ₁ ^ k * ‖dx‖) ≤ ((3 / 2 : ℝ) * η' * ‖dx‖) * μ₂ ^ k := by
          rw [hpow, show η' * ((3 / 2 : ℝ) * ((μ₁ / μ₂) ^ k * μ₂ ^ k) * ‖dx‖) =
              ((3 / 2 : ℝ) * η' * ‖dx‖ * (μ₁ / μ₂) ^ k) * μ₂ ^ k by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr_pos hr_lt.le))
            (pow_nonneg hμ₂_pos.le k)
        exact hmvt.trans ((mul_le_mul_of_nonneg_left hdz hη'_pos.le).trans
          (h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg dx))
            (pow_nonneg hμ₂_pos.le k))))
      · have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le' (C := 2 * ε)
          (fun w _ ↦ hg_diff w)
          (fun w _ ↦ (norm_sub_le _ _).trans (by linarith [hg_bd w, hg_bd (z_orb x₀ k)]))
          (mem_univ (z_orb x₀ k)) (mem_univ (z_orb (x₀ + dx) k))
        have h1 : (2 * ε) * ((3 / 2 : ℝ) * μ₁ ^ k * ‖dx‖) ≤
            (3 * ε * (μ₁ / μ₂) ^ N * ‖dx‖) * μ₂ ^ k := by
          rw [hpow, show (2 * ε) * ((3 / 2 : ℝ) * ((μ₁ / μ₂) ^ k * μ₂ ^ k) * ‖dx‖) =
              (3 * ε * (μ₁ / μ₂) ^ k * ‖dx‖) * μ₂ ^ k by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos hr_lt.le (le_of_not_gt hk))
              (by positivity)) (norm_nonneg dx)) (pow_nonneg hμ₂_pos.le k)
        exact hmvt.trans ((mul_le_mul_of_nonneg_left hdz (by positivity)).trans
          (h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg dx))
            (pow_nonneg hμ₂_pos.le k))))
    have hrem_bd : ‖r_dx - L₂ x₀ r_dx‖ ≤ perronFactor δ α μ₂ * (C_η * ‖dx‖) :=
      (BoundedContinuousFunction.norm_le (mul_nonneg (perronFactor_nonneg α hμ₂_gt)
        (mul_nonneg hC_η_nonneg (norm_nonneg dx)))).mpr fun n ↦ by
        rw [hr_eq n]
        exact norm_perronSeries_le A B hδ hα hA hB hμ₂_gt hαμ₂
          (mul_nonneg hC_η_nonneg (norm_nonneg dx)) hq_rem n
    have hC_le : ((3 / 2 : ℝ) * perronFactor δ α μ₂) * C_η ≤ η := by
      have hk_le : (3 / 2 : ℝ) * perronFactor δ α μ₂ ≤ K := by dsimp only [K]; linarith
      have h1 : ((3 / 2 : ℝ) * perronFactor δ α μ₂) * ((3 / 2 : ℝ) * η') ≤ η := calc
        ((3 / 2 : ℝ) * perronFactor δ α μ₂) * ((3 / 2 : ℝ) * ((2 / 3 : ℝ) * (η / K)))
            = ((3 / 2 : ℝ) * perronFactor δ α μ₂) * (η / K) := by ring
          _ ≤ K * (η / K) := mul_le_mul_of_nonneg_right hk_le (div_nonneg hη.le hK_pos.le)
          _ = η := mul_div_cancel₀ η hK_pos.ne'
      have h2 := (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans (hN N le_rfl).le
      dsimp only [C_η]
      rw [mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) (perronFactor_nonneg α hμ₂_gt))]
      exact max_le h1 h2
    calc ‖r_dx‖
        ≤ (3 / 2 : ℝ) * (perronFactor δ α μ₂ * (C_η * ‖dx‖)) :=
          (hinv₂ x₀ r_dx).trans (mul_le_mul_of_nonneg_left hrem_bd (by norm_num))
      _ = (((3 / 2 : ℝ) * perronFactor δ α μ₂) * C_η) * ‖dx‖ := by ring
      _ ≤ η * ‖dx‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg dx)
  have hu₂_cd : ContDiff ℝ 1 u₂ := contDiff_one_iff_hasFDerivAt.mpr ⟨D_u₂, hD_cont, hu₂_fderiv⟩
  let proj₀ : (ℕ →ᵇ (X × Y)) →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ X Y).comp (BoundedContinuousFunction.evalCLM ℝ (0 : ℕ))
  let h : X → Y := fun x₀ ↦ proj₀ (u₂ x₀)
  have hh_eq_u₁ : ∀ x₀ : X, h x₀ = (u₁ x₀ 0).2 := fun x₀ ↦ by
    change (u₂ x₀ 0).2 = (u₁ x₀ 0).2; rw [hu₂_compat x₀ 0, pow_zero, one_smul]
  have hu₁_zero : u₁ 0 = 0 :=
    ((hc₁ 0).fixedPoint_unique <| BoundedContinuousFunction.ext fun n ↦ by
      dsimp only [Ψ₁, perronMap, perronHeadCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [FunLike.coe_add, Pi.add_apply,
        BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
        BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
        FunLike.coe_zero, Pi.zero_apply]
      refine Prod.ext ?_ ?_ <;> simp [perronSeries, hg0]).symm
  have hchar : ∀ z : X × Y,
      z.2 = h z.1 ↔ BddAbove (Set.range fun n : ℕ ↦ μ₁⁻¹ ^ n * ‖F^[n] z‖) := fun z ↦ by
    constructor
    · intro hz
      obtain ⟨h0, hstep⟩ := orbit_of_perronFixedPt A B hδ hα hA hB hμ₁_gt hαμ₁
        hg_diff hg0 hε0 hg_bd (hu₁_fix z.1)
      dsimp only at h0 hstep
      have h0' : μ₁ ^ 0 • u₁ z.1 0 = z := by rw [h0, ← hh_eq_u₁ z.1, ← hz]
      have hit : ∀ n : ℕ, F^[n] z = μ₁ ^ n • u₁ z.1 n := fun n ↦ by
        induction n with
        | zero => exact h0'.symm
        | succ n ih => rw [Function.iterate_succ_apply', ih, hstep n]
      refine ⟨‖u₁ z.1‖, ?_⟩
      rintro _ ⟨n, rfl⟩; dsimp only
      rw [hit n, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ₁_pos.le n), ← mul_assoc,
        ← mul_pow, inv_mul_cancel₀ hμ₁_pos.ne', one_pow, one_mul]
      exact (u₁ z.1).norm_coe_le_norm n
    · rintro ⟨C, hC⟩
      let C' := max C 0
      have hstep : ∀ n : ℕ, F^[n + 1] z = (A (F^[n] z).1 + (g (F^[n] z)).1,
          B (F^[n] z).2 + (g (F^[n] z)).2) := fun n ↦ Function.iterate_succ_apply' F n z
      have hbdd : ∀ n : ℕ, ‖μ₁⁻¹ ^ n • F^[n] z‖ ≤ C' := fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ₁_pos.le) n)]
        exact (hC (mem_range_self n)).trans (le_max_left _ _)
      have hfix := perronFixedPt_of_expBounded_orbit A B hδ hα hA hB hμ₁_gt hαμ₁
        hg_diff hg0 hε0 hg_bd hstep hbdd
      rw [Function.iterate_zero_apply] at hfix
      have heq : u₁ z.1 = _ := ((hc₁ z.1).fixedPoint_unique hfix).symm
      rw [hh_eq_u₁ z.1, heq]
      simp [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
  refine ⟨h, proj₀.contDiff.comp hu₂_cd, ?_, fun hdg0 ↦ ?_, hchar, fun z hz ↦ ?_, fun z hbdd ↦ ?_⟩
  · rw [hh_eq_u₁ 0, hu₁_zero]; rfl
  · have hhf : HasFDerivAt h (proj₀.comp (D_u₂ 0)) 0 := proj₀.hasFDerivAt.comp 0 (hu₂_fderiv 0)
    rw [hhf.fderiv]
    have hL0 : L₂ 0 = 0 := by
      have hDg0 : ∀ k, Dg 0 k = 0 := fun k ↦ by
        dsimp only [Dg, z_orb]; rw [hu₁_zero, FunLike.coe_zero, Pi.zero_apply, smul_zero, hdg0]
      refine ContinuousLinearMap.ext fun w ↦ BoundedContinuousFunction.ext fun n ↦ ?_
      dsimp only [L₂, perronLinearCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, zero_apply,
        FunLike.coe_zero, Pi.zero_apply]
      refine Prod.ext ?_ ?_ <;> simp [perronSeries, hDg0]
    ext dx
    have hdu0 : D_u₂ 0 dx = A₀₂ dx := by
      have hf : A₀₂ dx + (L₂ 0) (D_u₂ 0 dx) = D_u₂ 0 dx :=
        solvePerronLinearCLM_fixed A₀₂ (L₂ 0) (hL₂_bd 0) dx
      rw [hL0, zero_apply, add_zero] at hf; exact hf.symm
    simp only [ContinuousLinearMap.comp_apply, zero_apply, hdu0, proj₀,
      BoundedContinuousFunction.evalCLM_apply, A₀₂, perronHeadCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
      ContinuousLinearMap.coe_snd']
  · obtain ⟨C, hC⟩ := (hchar z).mp hz
    refine (hchar (F z)).mpr ⟨μ₁ * max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩; change μ₁⁻¹ ^ n * ‖F^[n] (F z)‖ ≤ μ₁ * max C 0
    rw [← Function.iterate_succ_apply F n z]
    have h1 : μ₁⁻¹ ^ (n + 1) * ‖F^[n + 1] z‖ ≤ max C 0 :=
      (hC (mem_range_self (n + 1))).trans (le_max_left _ _)
    calc μ₁⁻¹ ^ n * ‖F^[n + 1] z‖
        = μ₁ * (μ₁⁻¹ ^ (n + 1) * ‖F^[n + 1] z‖) := by
          rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ₁_pos.ne', one_mul]
      _ ≤ μ₁ * max C 0 := mul_le_mul_of_nonneg_left h1 hμ₁_pos.le
  · obtain ⟨C, hC⟩ := hbdd
    refine (hchar z).mpr ⟨max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hμ_inv_le : μ₁⁻¹ ^ n ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr hμ₁_pos.le) (inv_le_one_of_one_le₀ (by linarith))
    exact (mul_le_mul hμ_inv_le ((hC (mem_range_self n)).trans (le_max_left _ _))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end SplitPerron

/-! ### Section 2: Global `C^r` graph slice homeomorphism and embedded submanifold -/

section GraphSubmanifold

/-- Global slice homeomorphism `E ≃ₜ F × G` flattening the graph `{z : E | (e z).2 = h (e z).1}`
across a continuous linear splitting `e : E ≃L[ℝ] F × G` onto `F × {0}`. -/
@[expose] def graphSliceHomeomorph {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F × G) (h : F → G) (hh : Continuous h) : E ≃ₜ F × G where
  toFun z := ((e z).1, (e z).2 - h (e z).1)
  invFun p := e.symm (p.1, p.2 + h p.1)
  left_inv z := by simp only [sub_add_cancel, Prod.mk.eta, e.symm_apply_apply]
  right_inv p := by simp only [e.apply_symm_apply, add_sub_cancel_right, Prod.mk.eta]
  continuous_toFun := (continuous_fst.comp e.continuous).prodMk
    ((continuous_snd.comp e.continuous).sub (hh.comp (continuous_fst.comp e.continuous)))
  continuous_invFun := e.symm.continuous.comp
    (continuous_fst.prodMk (continuous_snd.add (hh.comp continuous_fst)))

@[simp, grind =]
theorem graphSliceHomeomorph_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F × G) (h : F → G) (hh : Continuous h) (z : E) :
    graphSliceHomeomorph e h hh z = ((e z).1, (e z).2 - h (e z).1) := rfl

@[simp, grind =]
theorem graphSliceHomeomorph_symm_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F × G) (h : F → G) (hh : Continuous h) (p : F × G) :
    (graphSliceHomeomorph e h hh).symm p = e.symm (p.1, p.2 + h p.1) := rfl

/-- The graph `{z : E | (e z).2 = h (e z).1}` of a `C^r` map `h : F → G` across a continuous
linear equivalence `e : E ≃L[ℝ] F × G` into finite-dimensional real normed spaces `F, G` is a
`C^r` embedded submanifold of `E` of dimension `finrank ℝ F`. -/
theorem isEmbeddedSubmanifold_graph_of_contDiff {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (e : E ≃L[ℝ] F × G) {r : ℕ∞ω} {h : F → G} (hh : ContDiff ℝ r h) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ F)
      {z : E | (e z).2 = h (e z).1} := by
  have hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E := by
    rw [← Module.finrank_prod, e.toLinearEquiv.finrank_eq]
  let φ := (graphSliceHomeomorph e h hh.continuous).toOpenPartialHomeomorph
  have hcd_fwd : ContDiff ℝ r (graphSliceHomeomorph e h hh.continuous) :=
    (contDiff_fst.comp e.contDiff).prodMk
      ((contDiff_snd.comp e.contDiff).sub (hh.comp (contDiff_fst.comp e.contDiff)))
  have hcd_inv : ContDiff ℝ r (graphSliceHomeomorph e h hh.continuous).symm :=
    e.symm.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add (hh.comp contDiff_fst)))
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := F) (G := G) rfl hdim fun y _ ↦
    ⟨φ, trivial, TauCeti.isSliceChart_iff.mpr fun z _ ↦ ?_,
      hcd_fwd.contMDiff.contMDiffOn, hcd_inv.contMDiff.contMDiffOn⟩
  simp only [φ, Homeomorph.toOpenPartialHomeomorph_apply, graphSliceHomeomorph_apply,
    mem_ofPred_eq, mem_prod, mem_univ, mem_singleton_iff, true_and, sub_eq_zero]

end GraphSubmanifold

/-! ### Section 3: Global finite-dimensional `C¹` center-stable graph theorem -/

section GlobalFiniteDim

section AdaptedNorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private structure RealNormBundle where
  normFn : AddGroupNorm V
  map_smul_eq : ∀ (c : ℝ) (v : V), normFn (c • v) = |c| * normFn v

private structure AdaptedNormCopy (_ : RealNormBundle (V := V)) where
  ofVal ::
  val : V

private instance instAdaptedZero (ν : RealNormBundle (V := V)) : Zero (AdaptedNormCopy ν) := ⟨⟨0⟩⟩

private instance instAdaptedAdd (ν : RealNormBundle (V := V)) :
    Add (AdaptedNormCopy ν) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance instAdaptedNeg (ν : RealNormBundle (V := V)) :
    Neg (AdaptedNormCopy ν) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance instAdaptedSub (ν : RealNormBundle (V := V)) :
    Sub (AdaptedNormCopy ν) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance instAdaptedNSMul (ν : RealNormBundle (V := V)) :
    SMul ℕ (AdaptedNormCopy ν) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

private instance instAdaptedZSMul (ν : RealNormBundle (V := V)) :
    SMul ℤ (AdaptedNormCopy ν) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

private instance instAdaptedRSMul (ν : RealNormBundle (V := V)) :
    SMul ℝ (AdaptedNormCopy ν) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private instance instAdaptedAddCommGroup (ν : RealNormBundle (V := V)) :
    AddCommGroup (AdaptedNormCopy ν) :=
  Function.Injective.addCommGroup AdaptedNormCopy.val
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def adaptedAddGroupNorm (ν : RealNormBundle (V := V)) :
    AddGroupNorm (AdaptedNormCopy ν) where
  toFun x := ν.normFn x.val
  map_zero' := ν.normFn.map_zero'
  add_le' x y := ν.normFn.add_le' x.val y.val
  neg' x := ν.normFn.neg' x.val
  eq_zero_of_map_eq_zero' x hx := by
    cases x; exact congrArg AdaptedNormCopy.ofVal (ν.normFn.eq_zero_of_map_eq_zero' _ hx)

private noncomputable instance instAdaptedNormedAddCommGroup (ν : RealNormBundle (V := V)) :
    NormedAddCommGroup (AdaptedNormCopy ν) := (adaptedAddGroupNorm ν).toNormedAddCommGroup

private instance instAdaptedModule (ν : RealNormBundle (V := V)) :
    Module ℝ (AdaptedNormCopy ν) :=
  Function.Injective.module ℝ
    { toFun := AdaptedNormCopy.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun x y h ↦ by cases x; cases y; cases h; rfl) (fun _ _ ↦ rfl)

private noncomputable instance instAdaptedNormedSpace (ν : RealNormBundle (V := V)) :
    NormedSpace ℝ (AdaptedNormCopy ν) where
  norm_smul_le c x := by
    change ν.normFn (c • x.val) ≤ ‖c‖ * ν.normFn x.val
    rw [Real.norm_eq_abs, ν.map_smul_eq]

private def adaptedLinearEquiv (ν : RealNormBundle (V := V)) : V ≃ₗ[ℝ] AdaptedNormCopy ν where
  toFun v := ⟨v⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by rw [RingHom.id_apply]; rfl

private instance instAdaptedFiniteDimensional [Module.Finite ℝ V] (ν : RealNormBundle (V := V)) :
    FiniteDimensional ℝ (AdaptedNormCopy ν) := Module.Finite.equiv (adaptedLinearEquiv ν)

end AdaptedNorm

/-- **Global Finite-Dimensional `C¹` Center-Stable Graph and Submanifold Theorem.**
For any finite-dimensional real normed space `E` and topological linear automorphism
`T : E ≃L[ℝ] E`, there exist a `T`-commuting continuous linear idempotent `P : E →L[ℝ] E` onto the
center-stable subspace (`finrank = centerStableRootCount T`) and a threshold `ε > 0` such that
every `C¹` perturbation `g : E → E` with `g 0 = 0` and `∀ z, ‖fderiv ℝ g z‖ ≤ ε` admits a global
`C¹` center-stable graph `h` whose graph `W = {z : E | (e z).2 = h (e z).1}` is a
forward-invariant `C¹` embedded submanifold of dimension `centerStableRootCount T` containing `0`
and all bounded forward orbits of `T + g`. -/
theorem exists_global_centerStableGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E ≃L[ℝ] E) :
    ∃ (P : E →L[ℝ] E) (hP : IsIdempotentElem P),
      Commute (T : E →L[ℝ] E) P ∧
      Module.finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) =
        centerStableRootCount (T : E →ₗ[ℝ] E) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : E → E,
        ContDiff ℝ 1 g → g 0 = 0 → (∀ z : E, ‖fderiv ℝ g z‖ ≤ ε) →
        ∃ (h : LinearMap.range (P : E →ₗ[ℝ] E) →
            LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)) (μ₁ : ℝ),
          let e := idempotentSplittingCLE P hP
          let F : E → E := fun z ↦ T z + g z
          let W : Set E := {z : E | (e z).2 = h (e z).1}
          1 < μ₁ ∧
          ContDiff ℝ 1 h ∧
          h 0 = 0 ∧
          (fderiv ℝ g 0 = 0 → fderiv ℝ h 0 = 0) ∧
          W = Set.range (fun x ↦ e.symm (x, h x)) ∧
          0 ∈ W ∧
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) 1 (centerStableRootCount (T : E →ₗ[ℝ] E)) W ∧
          (∀ z ∈ W, F z ∈ W) ∧
          (∀ z : E, z ∈ W ↔ BddAbove (Set.range fun n : ℕ ↦ μ₁⁻¹ ^ n * ‖F^[n] z‖)) ∧
          (∀ z : E, BddAbove (Set.range fun n : ℕ ↦ ‖F^[n] z‖) → z ∈ W) := by
  obtain ⟨P, hP, hTP, N_cs, _, N_u, _, δ, α, hδ, hα, _, hαδ, hdim, hsm_cs, hsm_u,
      hT_cs, hT_u⟩ := exists_centerStableUnstableAdaptedNorms T
  let E_cs := LinearMap.range (P : E →ₗ[ℝ] E)
  let E_u := LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E)
  let ν_cs : RealNormBundle (V := E_cs) := ⟨N_cs, hsm_cs⟩
  let ν_u : RealNormBundle (V := E_u) := ⟨N_u, hsm_u⟩
  let X := AdaptedNormCopy ν_cs
  let Y := AdaptedNormCopy ν_u
  let e_cs : E_cs ≃L[ℝ] X := (adaptedLinearEquiv ν_cs).toContinuousLinearEquiv
  let e_u : E_u ≃L[ℝ] Y := (adaptedLinearEquiv ν_u).toContinuousLinearEquiv
  let e := idempotentSplittingCLE P hP
  let Φ : E ≃L[ℝ] X × Y := e.trans (e_cs.prodCongr e_u)
  have hT1P : Commute (T : E →L[ℝ] E) (1 - P) := Commute.sub_right (Commute.one_right _) hTP
  let T_cs := restrictIdempotentCLM (T : E →L[ℝ] E) P hTP
  let T_u := restrictIdempotentCLE T (1 - P) hT1P
  let A : X →L[ℝ] X := (e_cs : E_cs →L[ℝ] X).comp (T_cs.comp (e_cs.symm : X →L[ℝ] E_cs))
  let B : Y ≃L[ℝ] Y := e_u.symm.trans (T_u.trans e_u)
  have hA_bd : ∀ x : X, ‖A x‖ ≤ (1 + δ) * ‖x‖ := fun x ↦ by
    change N_cs (T_cs x.val) ≤ (1 + δ) * N_cs x.val; exact hT_cs x.val
  have hB_bd : ∀ y : Y, ‖B.symm y‖ ≤ α * ‖y‖ := fun y ↦ by
    change N_u (T_u.symm y.val) ≤ α * N_u y.val; exact hT_u y.val
  have hT_split : ∀ z : E, Φ (T z) = (A (Φ z).1, B (Φ z).2) := fun z ↦ by
    simp only [Φ, e, e_cs, e_u, A, B, T_cs, T_u, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      idempotentSplittingCLE_apply]
    exact Prod.ext (congrArg e_cs (Subtype.ext (DFunLike.congr_fun hTP.eq z).symm))
      (congrArg e_u (Subtype.ext (DFunLike.congr_fun hT1P.eq z).symm))
  let ε₀ : ℝ := centerStableSplitThreshold δ α
  have hε₀ : 0 < ε₀ := centerStableSplitThreshold_pos hδ hα hαδ
  let K : ℝ := ‖(Φ : E →L[ℝ] X × Y)‖ * ‖(Φ.symm : X × Y →L[ℝ] E)‖ + 1
  have hK : 0 < K := by positivity
  refine ⟨P, hP, hTP, hdim, ε₀ / K, div_pos hε₀ hK, fun g hg hg0 hg_bd ↦ ?_⟩
  let g' : X × Y → X × Y := fun w ↦ Φ (g (Φ.symm w))
  have hg' : ContDiff ℝ 1 g' := Φ.contDiff.comp (hg.comp Φ.symm.contDiff)
  have hg'0 : g' 0 = 0 := by simp [g', hg0]
  have hg'_fderiv : ∀ w : X × Y, fderiv ℝ g' w =
      (Φ : E →L[ℝ] X × Y).comp
        ((fderiv ℝ g (Φ.symm w)).comp (Φ.symm : X × Y →L[ℝ] E)) := fun w ↦
    (Φ.hasFDerivAt.comp w (((hg.differentiable one_ne_zero) (Φ.symm w)).hasFDerivAt.comp w
      Φ.symm.hasFDerivAt)).fderiv
  have hg'_bd : ∀ w : X × Y, ‖fderiv ℝ g' w‖ ≤ ε₀ := fun w ↦ by
    rw [hg'_fderiv w]
    have h1 := ((Φ : E →L[ℝ] X × Y).opNorm_comp_le
        ((fderiv ℝ g (Φ.symm w)).comp (Φ.symm : X × Y →L[ℝ] E))).trans
      (mul_le_mul_of_nonneg_left
        ((fderiv ℝ g (Φ.symm w)).opNorm_comp_le (Φ.symm : X × Y →L[ℝ] E)) (norm_nonneg _))
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hg_bd (Φ.symm w)) (norm_nonneg (Φ.symm : X × Y →L[ℝ] E)))
      (norm_nonneg (Φ : E →L[ℝ] X × Y))
    have hleK : ‖(Φ : E →L[ℝ] X × Y)‖ * ‖(Φ.symm : X × Y →L[ℝ] E)‖ ≤ K := by dsimp [K]; linarith
    calc ‖(Φ : E →L[ℝ] X × Y).comp ((fderiv ℝ g (Φ.symm w)).comp (Φ.symm : X × Y →L[ℝ] E))‖
        ≤ ‖(Φ : E →L[ℝ] X × Y)‖ * (‖fderiv ℝ g (Φ.symm w)‖ * ‖(Φ.symm : X × Y →L[ℝ] E)‖) := h1
      _ ≤ K * (ε₀ / K) := by
          nlinarith [hm, mul_le_mul_of_nonneg_right hleK (div_pos hε₀ hK).le]
      _ = ε₀ := mul_div_cancel₀ ε₀ hK.ne'
  obtain ⟨h', hh'_cd, hh'0, hh'_fderiv0, hh'_char, hh'_inv, hh'_bdd⟩ :=
    exists_splitCenterStableGraph A B hδ hα hαδ hA_bd hB_bd hg' hg'0 hg'_bd
  let μ₁ : ℝ := centerStableWeightOne δ α
  have hμ₁_gt1 : 1 < μ₁ := (weight_bounds hδ hα hαδ).1.trans (weight_bounds hδ hα hαδ).2.1
  let h : E_cs → E_u := fun x ↦ e_u.symm (h' (e_cs x))
  let F : E → E := fun z ↦ T z + g z
  let F' : X × Y → X × Y := fun w ↦ (A w.1 + (g' w).1, B w.2 + (g' w).2)
  have hF_conj : ∀ z : E, Φ (F z) = F' (Φ z) := fun z ↦ by
    dsimp only [F, F', g']; rw [map_add, Φ.symm_apply_apply, hT_split z]; rfl
  have hF_iter : ∀ (n : ℕ) (z : E), Φ (F^[n] z) = F'^[n] (Φ z) := fun n z ↦ by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hF_conj]
  have hW_iff : ∀ z : E, (e z).2 = h (e z).1 ↔ (Φ z).2 = h' (Φ z).1 := fun z ↦ by
    dsimp only [h, Φ, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    exact ⟨fun hz ↦ by rw [hz, e_u.apply_symm_apply],
      fun hz ↦ e_u.injective (by rw [e_u.apply_symm_apply]; exact hz)⟩
  refine ⟨h, μ₁, hμ₁_gt1, e_u.symm.contDiff.comp (hh'_cd.comp e_cs.contDiff),
    by simp only [h, map_zero, hh'0], fun hdg0 ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdg'0 : fderiv ℝ g' 0 = 0 := by
      rw [hg'_fderiv 0, map_zero, hdg0, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero]
    have h1 := ((hh'_cd.differentiable one_ne_zero (e_cs 0)).hasFDerivAt).comp 0
      (e_cs : E_cs →L[ℝ] X).hasFDerivAt
    have hdh : HasFDerivAt h ((e_u.symm : Y →L[ℝ] E_u).comp
        ((fderiv ℝ h' 0).comp (e_cs : E_cs →L[ℝ] X))) 0 := by
      rw [map_zero] at h1; exact (e_u.symm : Y →L[ℝ] E_u).hasFDerivAt.comp 0 h1
    rw [hdh.fderiv, hh'_fderiv0 hdg'0, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  · ext z; refine ⟨fun hz ↦ ⟨(e z).1, e.symm_apply_eq.mpr (Prod.ext rfl hz.symm)⟩, ?_⟩
    rintro ⟨x, rfl⟩
    change (e (e.symm (x, h x))).2 = h (e (e.symm (x, h x))).1; rw [e.apply_symm_apply]
  · change (e 0).2 = h (e 0).1; simp only [h, map_zero, Prod.snd_zero, Prod.fst_zero, hh'0]
  · rw [← hdim]
    exact isEmbeddedSubmanifold_graph_of_contDiff e
      (e_u.symm.contDiff.comp (hh'_cd.comp e_cs.contDiff))
  · intro z hz; change (e (F z)).2 = h (e (F z)).1
    rw [hW_iff, hF_conj]; exact hh'_inv (Φ z) ((hW_iff z).mp hz)
  · intro z
    change (e z).2 = h (e z).1 ↔ _; rw [hW_iff, hh'_char (Φ z)]
    constructor
    · rintro ⟨C, hC⟩; refine ⟨‖(Φ.symm : X × Y →L[ℝ] E)‖ * max C 0, ?_⟩
      rintro _ ⟨n, rfl⟩; change μ₁⁻¹ ^ n * ‖F^[n] z‖ ≤ _
      rw [← Φ.symm_apply_apply (F^[n] z), hF_iter n z]
      refine (mul_le_mul_of_nonneg_left ((Φ.symm : X × Y →L[ℝ] E).le_opNorm _)
        (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((hC (Set.mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg _)
    · rintro ⟨C, hC⟩; refine ⟨‖(Φ : E →L[ℝ] X × Y)‖ * max C 0, ?_⟩
      rintro _ ⟨n, rfl⟩; change μ₁⁻¹ ^ n * ‖F'^[n] (Φ z)‖ ≤ _
      rw [← hF_iter n z]
      refine (mul_le_mul_of_nonneg_left ((Φ : E →L[ℝ] X × Y).le_opNorm _)
        (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((hC (Set.mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg _)
  · intro z ⟨C, hC⟩
    change (e z).2 = h (e z).1; rw [hW_iff]
    refine hh'_bdd (Φ z) ⟨‖(Φ : E →L[ℝ] X × Y)‖ * max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩; change ‖F'^[n] (Φ z)‖ ≤ ‖(Φ : E →L[ℝ] X × Y)‖ * max C 0; rw [← hF_iter n z]
    exact ((Φ : E →L[ℝ] X × Y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hC (Set.mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg _))

end GlobalFiniteDim

section Witness

/-- Concrete nonlinear `C¹` center-stable submanifold witness on `ℝ × ℝ` for
`(x, y) ↦ (x, 2 y + (ε / 2) * (1 - cos x))`: the center-stable graph `h : ℝ → ℝ` is `C¹`,
nonlinear (`h ≠ 0`), tangent to `ℝ × {0}` at `(0, 0)`, forward-invariant, and defines a
1-dimensional `C¹` embedded submanifold of `ℝ × ℝ`. -/
theorem nonlinearCenterStableGraph_witness :
    let ε : ℝ := centerStableSplitThreshold (1 / 4) (1 / 2)
    let F : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, 2 * z.2 + (ε / 2) * (1 - Real.cos z.1))
    0 < ε ∧
    ∃ (h : ℝ → ℝ) (W : Set (ℝ × ℝ)),
      ContDiff ℝ 1 h ∧
      h 0 = 0 ∧
      fderiv ℝ h 0 = 0 ∧
      h ≠ 0 ∧
      W = {z : ℝ × ℝ | z.2 = h z.1} ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) 1 1 W ∧
      (∀ z ∈ W, F z ∈ W) := by
  intro ε F
  let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (fun y ↦ by change (2 : ℝ)⁻¹ * ((2 : ℝ) * y) = y; ring)
    (fun y ↦ by change (2 : ℝ) * ((2 : ℝ)⁻¹ * y) = y; ring)
  let δ : ℝ := 1 / 4; let α : ℝ := 1 / 2
  have ⟨hδ, hα, hαδ⟩ : 0 < δ ∧ 0 < α ∧ α * (1 + δ) < 1 := by norm_num
  have hA : ∀ x : ℝ, ‖A x‖ ≤ (1 + δ) * ‖x‖ := fun x ↦ by
    dsimp only [A, δ, ContinuousLinearMap.id_apply]; nlinarith [norm_nonneg x]
  have hB : ∀ y : ℝ, ‖B.symm y‖ ≤ α * ‖y‖ := fun y ↦ by
    change ‖(2 : ℝ)⁻¹ * y‖ ≤ α * ‖y‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; dsimp [α]; norm_num
  have hε : 0 < ε := centerStableSplitThreshold_pos hδ hα hαδ
  let φ : ℝ → ℝ := fun x ↦ (ε / 2) * (1 - Real.cos x)
  let g : ℝ × ℝ → ℝ × ℝ := fun z ↦ (0, φ z.1)
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)
  have hg_cd : ContDiff ℝ 1 g := contDiff_const.prodMk (hφ_cd.comp contDiff_fst)
  have hg0 : g 0 = 0 := by simp [g, φ]
  have hg_fderiv : ∀ z : ℝ × ℝ, fderiv ℝ g z =
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod
        ((ε / 2 * Real.sin z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) := fun z ↦ by
    have h1 : HasDerivAt φ (ε / 2 * Real.sin z.1) z.1 := by
      simpa [φ] using
        ((hasDerivAt_const z.1 (1 : ℝ)).sub (Real.hasDerivAt_cos z.1)).const_mul (ε / 2)
    have h2 := h1.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine ((hasFDerivAt_const (0 : ℝ) z).prodMk h2).fderiv.trans ?_
    congr 1; refine ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul, mul_comm]
  have hg_bd : ∀ z : ℝ × ℝ, ‖fderiv ℝ g z‖ ≤ ε := fun z ↦ by
    rw [hg_fderiv z]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, zero_apply, norm_zero,
      max_eq_right (norm_nonneg _), smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (half_pos hε)]
    have hsin : |Real.sin z.1| ≤ 1 := Real.abs_sin_le_one z.1
    have hw1 : |w.1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_fst_le w
    calc (ε / 2) * |Real.sin z.1| * |w.1|
        ≤ (ε / 2) * 1 * ‖w‖ := mul_le_mul (mul_le_mul_of_nonneg_left hsin (half_pos hε).le) hw1
          (abs_nonneg _) (by positivity)
      _ ≤ ε * ‖w‖ := by nlinarith [hε, norm_nonneg w]
  obtain ⟨h, hh_cd, hh0, hh_fd0, _, hh_inv, _⟩ :=
    exists_splitCenterStableGraph A B hδ hα hαδ hA hB hg_cd hg0 hg_bd
  have hdg0 : fderiv ℝ g 0 = 0 := by rw [hg_fderiv 0]; ext <;> simp
  have hne : h ≠ 0 := fun hzero ↦ by
    have hin := hh_inv (1, h 1) rfl
    have hcos : Real.cos 1 < 1 :=
      (Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one).trans_eq Real.cos_zero
    have heq : (2 : ℝ) * h 1 + (ε / 2) * (1 - Real.cos 1) = h (A 1 + 0) := by
      simpa [A, B, g, φ] using hin
    rw [hzero] at heq; dsimp [Pi.zero_apply] at heq; nlinarith
  have hsub := isEmbeddedSubmanifold_graph_of_contDiff
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) hh_cd
  rw [Module.finrank_self] at hsub
  have hF_eq : ∀ z : ℝ × ℝ, F z = (A z.1 + (g z).1, B z.2 + (g z).2) := fun z ↦
    Prod.ext (by simp [F, A, g]) (by simp [F, B, g, φ, smul_eq_mul])
  exact ⟨hε, h, {z : ℝ × ℝ | z.2 = h z.1}, hh_cd, hh0, hh_fd0 hdg0, hne, rfl, hsub,
    fun z hz ↦ by rw [hF_eq z]; exact hh_inv z hz⟩

end Witness

end Dynamics
