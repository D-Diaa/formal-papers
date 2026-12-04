/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

import PaperLib.Geometry.Riemannian.SaloffCoste.DistanceCutoff

/-!
# Smooth Compactly Supported Distance Approximations on Complete Riemannian Manifolds

On a complete boundaryless smooth Riemannian manifold `(M, g)`, Hopf–Rinow properness
(`TauCeti.Manifold.properSpace_of_completeSpace`, publicly re-exported from
`TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing`) yields second-countability and
separability. Combining this with sharp smooth radial cutoffs
(`TauCeti.Manifold.exists_smooth_radial_bump_ball_sharp`) and gradient–Lipschitz equivalence
(`TauCeti.Manifold.lipschitzWith_of_norm_mgradient_le`), we construct smooth compactly supported
bounded `1`-Lipschitz functions approximating the Riemannian distance arbitrarily closely between
any two points, and assemble a single countable sequence `φ : ℕ → M → ℝ` of such test functions
whose pointwise supremum recovers the Riemannian metric globally:
`dist x y = ⨆ k, |φ k x - φ k y|`.

## Main declarations

* `TauCeti.Manifold.secondCountableTopology_of_completeSpace`: a complete boundaryless smooth
  Riemannian manifold is second-countable.
* `TauCeti.Manifold.separableSpace_of_completeSpace`: a complete boundaryless smooth Riemannian
  manifold is separable.
* `TauCeti.Manifold.exists_smooth_compactSupport_lipschitzOne_sub_le`: for any center `o : M`,
  radii `r₁ < r₂`, and tolerance `ε > 0`, constructs a `C^∞` compactly supported bounded
  `1`-Lipschitz function taking values in `[0, (r₂ - r₁) / (1 + ε)]`, equal to
  `(r₂ - r₁) / (1 + ε)` on `Metric.closedBall o r₁` and vanishing outside `Metric.ball o r₂`.
* `TauCeti.Manifold.exists_smooth_compactSupport_lipschitzOne_dist_sub_lt`: for any `x y : M` and
  `δ > 0`, constructs a `C^∞` compactly supported bounded `1`-Lipschitz function with
  `dist x y - δ < |f x - f y|`.
* `TauCeti.Manifold.exists_seq_smooth_compactSupport_lipschitzOne_dist_eq_iSup`: constructs a
  countable sequence `φ : ℕ → M → ℝ` of `C^∞` compactly supported bounded `1`-Lipschitz functions
  satisfying `dist x y = ⨆ k, |φ k x - φ k y|` for all `x y : M`.
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold NNReal

namespace TauCeti.Manifold

/-! ### 1. Second-countability and separability from completeness -/

section TopologicalConsequences

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
include I in
/-- A complete boundaryless smooth Riemannian manifold is second-countable, as it is proper by
Hopf–Rinow (`properSpace_of_completeSpace`). The model `I` cannot be inferred from the conclusion,
so it is an explicit argument. -/
theorem secondCountableTopology_of_completeSpace : SecondCountableTopology M := by
  have : ProperSpace M := properSpace_of_completeSpace I
  infer_instance

variable (I) in
include I in
/-- A complete boundaryless smooth Riemannian manifold is separable, as it is proper and hence
second-countable. The model `I` cannot be inferred from the conclusion, so it is an explicit
argument. -/
theorem separableSpace_of_completeSpace : TopologicalSpace.SeparableSpace M := by
  have : SecondCountableTopology M := secondCountableTopology_of_completeSpace I
  infer_instance

end TopologicalConsequences

/-! ### 2. Smooth compactly supported `1`-Lipschitz distance approximations -/

section DistanceApproximation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Smooth compactly supported `1`-Lipschitz radial plateau function.**
On a complete boundaryless smooth Riemannian manifold, for any center `o : M`, radii `r₁ < r₂`,
and tolerance `ε > 0`, there exists a smooth compactly supported bounded `1`-Lipschitz function
`f : M → ℝ` taking values in `[0, (r₂ - r₁) / (1 + ε)]`, equal to `(r₂ - r₁) / (1 + ε)` on
`Metric.closedBall o r₁`, and vanishing outside `Metric.ball o r₂`. -/
theorem exists_smooth_compactSupport_lipschitzOne_sub_le (o : M) {r₁ r₂ ε : ℝ}
    (hr₁₂ : r₁ < r₂) (hε : 0 < ε) :
    ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f ∧
      HasCompactSupport f ∧
      LipschitzWith 1 f ∧
      Bornology.IsBounded (Set.range f) ∧
      (∀ x ∈ Metric.closedBall o r₁, f x = (r₂ - r₁) / (1 + ε)) ∧
      (∀ x ∉ Metric.ball o r₂, f x = 0) ∧
      ∀ x, 0 ≤ f x ∧ f x ≤ (r₂ - r₁) / (1 + ε) := by
  obtain ⟨η, hη_smooth, hη_comp, hη01, hη_one, hη_supp, hη_grad⟩ :=
    exists_smooth_radial_bump_ball_sharp (I := I) o hr₁₂ hε
  let c : ℝ := (r₂ - r₁) / (1 + ε)
  have hgap : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have h1ε : 0 < 1 + ε := by linarith
  have hc_pos : 0 < c := div_pos hgap h1ε
  let f : M → ℝ := c • η
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f :=
    (contDiff_const.mul contDiff_id).contMDiff.comp hη_smooth
  have hf_comp : HasCompactSupport f := hη_comp.smul_left
  have hf_grad : ∀ x, ‖mgradient I f x‖ ≤ (1 : ℝ≥0) := fun x ↦ by
    change ‖mgradient I (c • η) x‖ ≤ 1
    rw [mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖mgradient I η x‖
        ≤ c * ((1 + ε) / (r₂ - r₁)) := mul_le_mul_of_nonneg_left (hη_grad x) hc_pos.le
      _ = 1 := by
          dsimp only [c]
          field_simp [hgap.ne', h1ε.ne']
  have hf_lip : LipschitzWith 1 f :=
    lipschitzWith_of_norm_mgradient_le (hf_smooth.of_le (by simp)) hf_grad
  have hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ c := fun x ↦ by
    change 0 ≤ c * η x ∧ c * η x ≤ c
    exact ⟨mul_nonneg hc_pos.le (hη01 x).1, by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hη01 x).2 hc_pos.le⟩
  have hf_bdd : Bornology.IsBounded (Set.range f) :=
    isCompact_Icc.isBounded.subset fun _ ⟨x, hx⟩ ↦ hx ▸ hf_bounds x
  refine ⟨f, hf_smooth, hf_comp, hf_lip, hf_bdd, ?_, ?_, hf_bounds⟩
  · intro x hx
    change c * η x = c
    rw [hη_one x hx, mul_one]
  · intro x hx
    have hη0 : η x = 0 := by
      by_contra hne
      exact hx (hη_supp (subset_tsupport η hne))
    change c * η x = 0
    rw [hη0, mul_zero]

/-- **Pointwise smooth compactly supported `1`-Lipschitz distance approximation.**
On a complete boundaryless smooth Riemannian manifold, for any two points `x y : M` and any
tolerance `δ > 0`, there exists a smooth compactly supported bounded `1`-Lipschitz function
`f : M → ℝ` such that `dist x y - δ < |f x - f y|`. -/
theorem exists_smooth_compactSupport_lipschitzOne_dist_sub_lt (x y : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f ∧
      HasCompactSupport f ∧
      LipschitzWith 1 f ∧
      Bornology.IsBounded (Set.range f) ∧
      dist x y - δ < |f x - f y| := by
  by_cases hxy : x = y
  · refine ⟨0, contMDiff_const, HasCompactSupport.zero,
      (LipschitzWith.const (0 : ℝ)).weaken zero_le_one,
      (Bornology.isBounded_singleton (x := (0 : ℝ))).subset Set.range_const_subset, ?_⟩
    simp [hxy, hδ]
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    let ε : ℝ := δ / dist x y
    have hε : 0 < ε := div_pos hδ hd
    obtain ⟨f, hf_smooth, hf_comp, hf_lip, hf_bdd, hf_ball, hf_out, -⟩ :=
      exists_smooth_compactSupport_lipschitzOne_sub_le (I := I) x hd hε
    refine ⟨f, hf_smooth, hf_comp, hf_lip, hf_bdd, ?_⟩
    have hfx : f x = dist x y / (1 + ε) := by
      simpa only [sub_zero] using hf_ball x (Metric.mem_closedBall_self le_rfl)
    have hfy : f y = 0 := hf_out y (by simp [Metric.mem_ball, dist_comm])
    have h1ε : 0 < 1 + ε := by linarith
    rw [hfx, hfy, sub_zero, abs_of_pos (div_pos hd h1ε), lt_div_iff₀ h1ε]
    have hdε : dist x y * ε = δ := mul_div_cancel₀ δ hd.ne'
    have hδε : 0 < δ * ε := mul_pos hδ hε
    linarith

/-- **Global distance recovery by a countable family of smooth compactly supported `1`-Lipschitz
functions.**
On a complete boundaryless smooth Riemannian manifold, there exists a sequence `φ : ℕ → M → ℝ`
of `C^∞` compactly supported bounded `1`-Lipschitz functions such that for every pair of points
`x y : M`, the sequence `k ↦ |φ k x - φ k y|` is bounded above and
`dist x y = ⨆ k, |φ k x - φ k y|`. -/
theorem exists_seq_smooth_compactSupport_lipschitzOne_dist_eq_iSup :
    ∃ φ : ℕ → M → ℝ,
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (φ k)) ∧
      (∀ k, HasCompactSupport (φ k)) ∧
      (∀ k, LipschitzWith 1 (φ k)) ∧
      (∀ k, Bornology.IsBounded (Set.range (φ k))) ∧
      ∀ x y : M,
        BddAbove (Set.range fun k ↦ |φ k x - φ k y|) ∧
          dist x y = ⨆ k, |φ k x - φ k y| := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ contMDiff_const, fun _ ↦ HasCompactSupport.zero,
      fun _ ↦ (LipschitzWith.const (0 : ℝ)).weaken zero_le_one,
      fun _ ↦ (Bornology.isBounded_singleton (x := (0 : ℝ))).subset Set.range_const_subset,
      fun x ↦ IsEmpty.elim hM x⟩
  · have : TopologicalSpace.SeparableSpace M := separableSpace_of_completeSpace I
    obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq M
    have hchoose : ∀ p : ℕ × ℕ × ℕ,
        ∃ f : M → ℝ,
          ContMDiff I 𝓘(ℝ) ∞ f ∧
          HasCompactSupport f ∧
          LipschitzWith 1 f ∧
          Bornology.IsBounded (Set.range f) ∧
          dist (u p.1) (u p.2.1) - 1 / ((p.2.2 : ℝ) + 1) < |f (u p.1) - f (u p.2.1)| :=
      fun p ↦ exists_smooth_compactSupport_lipschitzOne_dist_sub_lt (I := I)
        (u p.1) (u p.2.1) (by positivity)
    choose ψ hψ_smooth hψ_comp hψ_lip hψ_bdd hψ_approx using hchoose
    obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
    let φ : ℕ → M → ℝ := fun k ↦ ψ (e k)
    refine ⟨φ, fun k ↦ hψ_smooth (e k), fun k ↦ hψ_comp (e k), fun k ↦ hψ_lip (e k),
      fun k ↦ hψ_bdd (e k), fun x y ↦ ?_⟩
    have hle : ∀ k, |φ k x - φ k y| ≤ dist x y := fun k ↦ by
      have h := (hψ_lip (e k)).dist_le_mul x y
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h
    have hbdd : BddAbove (Set.range fun k ↦ |φ k x - φ k y|) :=
      ⟨dist x y, Set.forall_mem_range.mpr hle⟩
    refine ⟨hbdd, le_antisymm ?_ (ciSup_le hle)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε5 : 0 < ε / 5 := by linarith
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu_dense x (ε / 5) hε5
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hu_dense y (ε / 5) hε5
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε5
    obtain ⟨k, hk⟩ := he_surj (i, j, n)
    have hφk : φ k = ψ (i, j, n) := by simp [φ, hk]
    have happrox : dist (u i) (u j) - 1 / ((n : ℝ) + 1) < |φ k (u i) - φ k (u j)| := by
      rw [hφk]; exact hψ_approx (i, j, n)
    have hlip_x : |φ k (u i) - φ k x| < ε / 5 := by
      have h := (hψ_lip (e k)).dist_le_mul (u i) x
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at h
      exact h.trans_lt hi
    have hlip_y : |φ k y - φ k (u j)| < ε / 5 := by
      have h := (hψ_lip (e k)).dist_le_mul y (u j)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans_lt hj
    have htri_M : dist x y ≤ dist x (u i) + dist (u i) (u j) + dist (u j) y := by
      linarith [dist_triangle x (u i) (u j), dist_triangle x (u j) y]
    have htri_R : |φ k (u i) - φ k (u j)| ≤
        |φ k (u i) - φ k x| + |φ k x - φ k y| + |φ k y - φ k (u j)| := by
      have h1 : φ k (u i) - φ k (u j) =
          (φ k (u i) - φ k x) + (φ k x - φ k y) + (φ k y - φ k (u j)) := by ring
      rw [h1]
      linarith [abs_add_le (φ k (u i) - φ k x + (φ k x - φ k y)) (φ k y - φ k (u j)),
        abs_add_le (φ k (u i) - φ k x) (φ k x - φ k y)]
    have hsup : |φ k x - φ k y| ≤ ⨆ m, |φ m x - φ m y| := le_ciSup hbdd k
    rw [dist_comm (u j) y] at htri_M
    linarith

end DistanceApproximation

end TauCeti.Manifold
