/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.DomainNeumannLinear
public import PaperLib.Analysis.PDE.Chemotaxis.DriftComparison
public import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Parabolic Hölder Nemytskii Composition and Clamped Chemotaxis Forcing Bounds

This module constructs `C²_b` Nemytskii operators on `HolderSpace`, proves the expanded divergence
identity for quasilinear chemotaxis fluxes and the `(b - a) ^ (1 / 4)` zero-initial-trace parabolic
interpolation bound, defines the `ParabolicC2HolderSpace (1 / 2)` slab solution predicate
`IsClampedChemotaxisSlabSol`, and establishes global and local-Lipschitz Hölder bounds for the
expanded clamped chemotaxis forcing operator `clampedUForcing`.

## Main definitions and results

* `PaperLib.Analysis.PDE.prodHolder`, `PaperLib.Analysis.PDE.compC2Holder`: pairing and `C²_b`
  Nemytskii composition on `HolderSpace` with local Lipschitz difference bounds.
* `PaperLib.Analysis.PDE.divVec_chemotaxis_flux`,
  `PaperLib.Analysis.PDE.norm_zeroInit_lowerHolder_le`: expanded chemotaxis flux divergence and
  `(b - a) ^ (1 / 4)` lower-order Hölder interpolation for zero-initial-trace maps.
* `PaperLib.Analysis.PDE.IsClampedChemotaxisSlabSol`: parabolic `C^{2 + 1/2, 1 + 1/4}` solution
  predicate for smoothly clamped chemotaxis systems on `closure Ω × [a, b]`.
* `PaperLib.Analysis.PDE.clampedUForcing`, `PaperLib.Analysis.PDE.clampedUForcing_apply`,
  `PaperLib.Analysis.PDE.norm_clampedUForcing_le`,
  `PaperLib.Analysis.PDE.norm_clampedUForcing_sub_le`: Hölder forcing operator for the clamped
  cell-density equation, pointwise equivalence with `-div(u Φ̃(v) ∇v) + f̃(u, v)`, and norm /
  local-Lipschitz bounds.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser, 1995.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter Metric Set Topology InnerProductSpace TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BigOperators BoundedContinuousFunction ContDiff Gradient Laplacian NNReal

/-! ### `C²_b` Nemytskii composition on `HolderSpace` -/

section C2Nemytskii

private lemma holderWith_of_dist_le_aux {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f := fun x y ↦ by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- Pair two scalar `HolderSpace α X ℝ` maps into `HolderSpace α X (ℝ × ℝ)`. -/
def prodHolder {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (u v : HolderSpace α X ℝ) : HolderSpace α X (ℝ × ℝ) :=
  let bcf : X →ᵇ (ℝ × ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (u x, v x))
      (u.continuous.prodMk v.continuous)
      (‖u.toBoundedContinuousFunction‖ + ‖v.toBoundedContinuousFunction‖)
      fun x ↦ by
        have hu_le : ‖u x‖ ≤ ‖u.toBoundedContinuousFunction‖ + ‖v.toBoundedContinuousFunction‖ :=
          (HolderSpace.toBoundedContinuousFunction_apply u x ▸
            u.toBoundedContinuousFunction.norm_coe_le_norm x).trans
            (le_add_of_nonneg_right (norm_nonneg v.toBoundedContinuousFunction))
        have hv_le : ‖v x‖ ≤ ‖u.toBoundedContinuousFunction‖ + ‖v.toBoundedContinuousFunction‖ :=
          (HolderSpace.toBoundedContinuousFunction_apply v x ▸
            v.toBoundedContinuousFunction.norm_coe_le_norm x).trans
            (le_add_of_nonneg_left (norm_nonneg u.toBoundedContinuousFunction))
        rw [Prod.norm_def]
        exact max_le hu_le hv_le
  have hhol : HolderWith
      (nnHolderNorm α (u : X → ℝ) + nnHolderNorm α (v : X → ℝ)) α (bcf : X → ℝ × ℝ) := by
    refine holderWith_of_dist_le_aux fun x y ↦ ?_
    dsimp only [bcf]
    rw [Prod.dist_eq, NNReal.coe_add, add_mul]
    exact max_le
      ((u.holderWith.dist_le x y).trans (le_add_of_nonneg_right (by positivity)))
      ((v.holderWith.dist_le x y).trans (le_add_of_nonneg_left (by positivity)))
  HolderSpace.ofBoundedContinuousFunction bcf hhol.memHolder

/-- Pointwise evaluation of `prodHolder`. -/
@[simp] theorem prodHolder_apply {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (u v : HolderSpace α X ℝ) (x : X) :
    prodHolder u v x = (u x, v x) :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Norm bound `‖prodHolder u v‖ ≤ ‖u‖ + ‖v‖`. -/
theorem norm_prodHolder_le {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (u v : HolderSpace α X ℝ) :
    ‖prodHolder u v‖ ≤ ‖u‖ + ‖v‖ := by
  have hb : ‖(prodHolder u v).toBoundedContinuousFunction‖ ≤
      ‖u.toBoundedContinuousFunction‖ + ‖v.toBoundedContinuousFunction‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ by
      have hu_le : ‖u x‖ ≤ ‖u.toBoundedContinuousFunction‖ + ‖v.toBoundedContinuousFunction‖ :=
        (HolderSpace.toBoundedContinuousFunction_apply u x ▸
          u.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          (le_add_of_nonneg_right (norm_nonneg v.toBoundedContinuousFunction))
      have hv_le : ‖v x‖ ≤ ‖u.toBoundedContinuousFunction‖ + ‖v.toBoundedContinuousFunction‖ :=
        (HolderSpace.toBoundedContinuousFunction_apply v x ▸
          v.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          (le_add_of_nonneg_left (norm_nonneg u.toBoundedContinuousFunction))
      rw [HolderSpace.toBoundedContinuousFunction_apply, prodHolder_apply, Prod.norm_def]
      exact max_le hu_le hv_le
  have hhol : HolderWith (nnHolderNorm α (u : X → ℝ) + nnHolderNorm α (v : X → ℝ)) α
      ((prodHolder u v).toBoundedContinuousFunction : X → ℝ × ℝ) := by
    refine holderWith_of_dist_le_aux fun x y ↦ ?_
    simp only [HolderSpace.toBoundedContinuousFunction_apply, prodHolder_apply, Prod.dist_eq,
      NNReal.coe_add, add_mul]
    exact max_le
      ((u.holderWith.dist_le x y).trans (le_add_of_nonneg_right (by positivity)))
      ((v.holderWith.dist_le x y).trans (le_add_of_nonneg_left (by positivity)))
  have hs : (nnHolderNorm α
      ((prodHolder u v).toBoundedContinuousFunction : X → ℝ × ℝ) : ℝ) ≤
      (nnHolderNorm α (u : X → ℝ) : ℝ) + (nnHolderNorm α (v : X → ℝ) : ℝ) := by
    exact_mod_cast hhol.nnholderNorm_le
  rw [HolderSpace.norm_def, HolderSpace.norm_def u, HolderSpace.norm_def v,
    HolderSpace.coe_toBoundedContinuousFunction u, HolderSpace.coe_toBoundedContinuousFunction v]
  linarith

/-- Subtraction compatibility for `prodHolder`. -/
theorem prodHolder_sub {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (u₁ v₁ u₂ v₂ : HolderSpace α X ℝ) :
    prodHolder u₁ v₁ - prodHolder u₂ v₂ = prodHolder (u₁ - u₂) (v₁ - v₂) :=
  HolderSpace.ext fun x ↦ Prod.ext (by simp) (by simp)

/-- Uniform bound, global Lipschitz bound, and second-difference estimate for `H ∈ C²_b(V, ℝ)`. -/
theorem c2_lip_and_second_diff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : V → ℝ} (hH : ContDiff ℝ 2 H) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ k ≤ 2, ∀ z : V, ‖iteratedFDeriv ℝ k H z‖ ≤ K) :
    (∀ z : V, |H z| ≤ K) ∧
    LipschitzWith ⟨K, hK_nn⟩ H ∧
    (∀ a₁ b₁ a₂ b₂ : V,
      |(H a₁ - H b₁) - (H a₂ - H b₂)| ≤
        K * ‖a₁ - b₁‖ * ‖b₁ - b₂‖ + K * ‖(a₁ - b₁) - (a₂ - b₂)‖) := by
  have hbdd0 : ∀ z : V, |H z| ≤ K := fun z ↦ by
    simpa [Real.norm_eq_abs] using
      (TauCeti.nonneg_and_norm_le_of_norm_iteratedFDeriv_le (N := 2) hK).2 z
  have hfd1 : ∀ z : V, ‖fderiv ℝ H z‖ ≤ K := fun z ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one H z,
      LinearIsometryEquiv.norm_map]
    exact hK 1 (by omega) z
  have hlipH : LipschitzWith ⟨K, hK_nn⟩ H :=
    lipschitzWith_of_nnNorm_fderiv_le (hH.differentiable (by norm_num)) fun z ↦ by
      exact_mod_cast hfd1 z
  have hfd2 : ∀ z : V, ‖fderiv ℝ (fderiv ℝ H) z‖ ≤ K := fun z ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two H z,
      LinearIsometryEquiv.norm_map]
    exact hK 2 (by omega) z
  have hlip_dH : LipschitzWith ⟨K, hK_nn⟩ (fderiv ℝ H) :=
    lipschitzWith_of_nnNorm_fderiv_le
      ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) fun z ↦ by
        exact_mod_cast hfd2 z
  refine ⟨hbdd0, hlipH, fun a₁ b₁ a₂ b₂ ↦ ?_⟩
  set δ₁ : V := a₁ - b₁
  set δ₂ : V := a₂ - b₂
  let g : V → ℝ := fun z ↦ H (z + δ₁) - H z
  have hH_d : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hg_fd : ∀ z : V, HasFDerivAt g (fderiv ℝ H (z + δ₁) - fderiv ℝ H z) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ H (w + δ₁)) (fderiv ℝ H (z + δ₁)) z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (hH_d (z + δ₁)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const δ₁)
    exact h1.sub (hH_d z).hasFDerivAt
  have hg_d : Differentiable ℝ g := fun z ↦ (hg_fd z).differentiableAt
  have hg_norm : ∀ z : V, ‖fderiv ℝ g z‖ ≤ K * ‖δ₁‖ := fun z ↦ by
    rw [(hg_fd z).fderiv, ← dist_eq_norm]
    have h : dist (fderiv ℝ H (z + δ₁)) (fderiv ℝ H z) ≤ K * dist (z + δ₁) z :=
      hlip_dH.dist_le_mul (z + δ₁) z
    rw [dist_eq_norm (z + δ₁) z, add_sub_cancel_left] at h
    exact h
  have hlip_g : LipschitzWith ⟨K * ‖δ₁‖, mul_nonneg hK_nn (norm_nonneg _)⟩ g :=
    lipschitzWith_of_nnNorm_fderiv_le hg_d fun z ↦ by exact_mod_cast hg_norm z
  have hg_diff : |g b₁ - g b₂| ≤ K * ‖δ₁‖ * ‖b₁ - b₂‖ := by
    have h : dist (g b₁) (g b₂) ≤ (K * ‖δ₁‖) * dist b₁ b₂ := hlip_g.dist_le_mul b₁ b₂
    rwa [Real.dist_eq, dist_eq_norm] at h
  have hH_rem : |H (b₂ + δ₁) - H (b₂ + δ₂)| ≤ K * ‖δ₁ - δ₂‖ := by
    have h : dist (H (b₂ + δ₁)) (H (b₂ + δ₂)) ≤ K * dist (b₂ + δ₁) (b₂ + δ₂) :=
      hlipH.dist_le_mul (b₂ + δ₁) (b₂ + δ₂)
    rwa [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub] at h
  have hsplit : (H a₁ - H b₁) - (H a₂ - H b₂) =
      (g b₁ - g b₂) + (H (b₂ + δ₁) - H (b₂ + δ₂)) := by
    dsimp only [g, δ₁, δ₂]
    rw [add_sub_cancel, add_sub_cancel]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hg_diff hH_rem)

/-- Nemytskii composition `w ↦ H ∘ w` on `HolderSpace α X V` for `H ∈ C²_b(V, ℝ)`. -/
def compC2Holder {X V : Type*} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ≥0} {H : V → ℝ} (hH : ContDiff ℝ 2 H) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ k ≤ 2, ∀ z : V, ‖iteratedFDeriv ℝ k H z‖ ≤ K)
    (w : HolderSpace α X V) : HolderSpace α X ℝ :=
  let hc2 := c2_lip_and_second_diff hH hK_nn hK
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  let bcf : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ H (w x))
      (hc2.2.1.continuous.comp w.continuous) K
      fun x ↦ by simpa [Real.norm_eq_abs] using hc2.1 (w x)
  have hhol : HolderWith (Knn * nnHolderNorm α (w : X → V)) α (bcf : X → ℝ) := by
    refine holderWith_of_dist_le_aux fun x y ↦ ?_
    have h1 : dist (bcf x) (bcf y) ≤ K * dist (w x) (w y) :=
      hc2.2.1.dist_le_mul (w x) (w y)
    calc dist (bcf x) (bcf y) ≤ K * dist (w x) (w y) := h1
      _ ≤ K * ((nnHolderNorm α (w : X → V) : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (w.holderWith.dist_le x y) hK_nn
      _ = ((Knn * nnHolderNorm α (w : X → V) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_mul, show (Knn : ℝ) = K from rfl, mul_assoc]
  HolderSpace.ofBoundedContinuousFunction bcf hhol.memHolder

/-- Pointwise evaluation of `compC2Holder`. -/
@[simp] theorem compC2Holder_apply {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {α : ℝ≥0} {H : V → ℝ} (hH : ContDiff ℝ 2 H) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ k ≤ 2, ∀ z : V, ‖iteratedFDeriv ℝ k H z‖ ≤ K)
    (w : HolderSpace α X V) (x : X) :
    compC2Holder hH hK_nn hK w x = H (w x) :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Global `HolderSpace` norm bound `‖compC2Holder ... w‖ ≤ K * (1 + ‖w‖)`. -/
theorem norm_compC2Holder_le {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {α : ℝ≥0} {H : V → ℝ} (hH : ContDiff ℝ 2 H) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ k ≤ 2, ∀ z : V, ‖iteratedFDeriv ℝ k H z‖ ≤ K)
    (w : HolderSpace α X V) :
    ‖compC2Holder hH hK_nn hK w‖ ≤ K * (1 + ‖w‖) := by
  obtain ⟨hbdd0, hlipH, -⟩ := c2_lip_and_second_diff hH hK_nn hK
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  have hb : ‖(compC2Holder hH hK_nn hK w).toBoundedContinuousFunction‖ ≤ K :=
    (BoundedContinuousFunction.norm_le hK_nn).mpr fun x ↦ by
      simpa [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using hbdd0 (w x)
  have hhol : HolderWith (Knn * nnHolderNorm α (w : X → V)) α
      ((compC2Holder hH hK_nn hK w).toBoundedContinuousFunction : X → ℝ) := by
    refine holderWith_of_dist_le_aux fun x y ↦ ?_
    have h1 : dist (H (w x)) (H (w y)) ≤ K * dist (w x) (w y) :=
      hlipH.dist_le_mul (w x) (w y)
    calc dist ((compC2Holder hH hK_nn hK w).toBoundedContinuousFunction x)
          ((compC2Holder hH hK_nn hK w).toBoundedContinuousFunction y)
        ≤ K * dist (w x) (w y) := by simpa using h1
      _ ≤ K * ((nnHolderNorm α (w : X → V) : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (w.holderWith.dist_le x y) hK_nn
      _ = ((Knn * nnHolderNorm α (w : X → V) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_mul, show (Knn : ℝ) = K from rfl, mul_assoc]
  have hs : (nnHolderNorm α
      ((compC2Holder hH hK_nn hK w).toBoundedContinuousFunction : X → ℝ) : ℝ) ≤
      K * (nnHolderNorm α (w : X → V) : ℝ) := by
    have h := NNReal.coe_le_coe.mpr hhol.nnholderNorm_le
    rwa [NNReal.coe_mul, show (Knn : ℝ) = K from rfl] at h
  have hw : (nnHolderNorm α (w : X → V) : ℝ) ≤ ‖w‖ := by
    rw [← HolderSpace.coe_toBoundedContinuousFunction]
    exact w.nnHolderNorm_le
  rw [HolderSpace.norm_def]
  nlinarith [mul_le_mul_of_nonneg_left hw hK_nn]

/-- Local Lipschitz difference bound for `compC2Holder` in `HolderSpace`:
`‖compC2Holder H w₁ - compC2Holder H w₂‖ ≤ K * (1 + ‖w₂‖) * ‖w₁ - w₂‖`. -/
theorem norm_compC2Holder_sub_le {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {α : ℝ≥0} {H : V → ℝ} (hH : ContDiff ℝ 2 H) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ k ≤ 2, ∀ z : V, ‖iteratedFDeriv ℝ k H z‖ ≤ K)
    (w₁ w₂ : HolderSpace α X V) :
    ‖compC2Holder hH hK_nn hK w₁ - compC2Holder hH hK_nn hK w₂‖ ≤
      K * (1 + ‖w₂‖) * ‖w₁ - w₂‖ := by
  obtain ⟨-, hlipH, hsec⟩ := c2_lip_and_second_diff hH hK_nn hK
  set d := w₁ - w₂
  set M_d : ℝ := ‖d.toBoundedContinuousFunction‖
  have hMd_nn : 0 ≤ M_d := norm_nonneg _
  have hd_pt : ∀ x : X, ‖w₁ x - w₂ x‖ ≤ M_d := fun x ↦ by
    have h := d.toBoundedContinuousFunction.norm_coe_le_norm x
    rwa [HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.sub_apply] at h
  have hb : ‖(compC2Holder hH hK_nn hK w₁ -
      compC2Holder hH hK_nn hK w₂).toBoundedContinuousFunction‖ ≤ K * M_d :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hK_nn hMd_nn)).mpr fun x ↦ by
      have h1 : dist (H (w₁ x)) (H (w₂ x)) ≤ K * dist (w₁ x) (w₂ x) :=
        hlipH.dist_le_mul (w₁ x) (w₂ x)
      simp only [HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.sub_apply,
        compC2Holder_apply, Real.norm_eq_abs]
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hd_pt x) hK_nn)
  let C_hol : ℝ :=
    K * M_d * (nnHolderNorm α (w₂ : X → V) : ℝ) + K * (nnHolderNorm α (d : X → V) : ℝ)
  have hChol_nn : 0 ≤ C_hol := by positivity
  let Cnn : ℝ≥0 := ⟨C_hol, hChol_nn⟩
  have hhol : HolderWith Cnn α
      ((compC2Holder hH hK_nn hK w₁ -
        compC2Holder hH hK_nn hK w₂).toBoundedContinuousFunction : X → ℝ) := by
    refine holderWith_of_dist_le_aux fun x y ↦ ?_
    simp only [HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.sub_apply,
      compC2Holder_apply, Real.dist_eq]
    rw [show (Cnn : ℝ) = C_hol from rfl]
    have h1 := hsec (w₁ x) (w₂ x) (w₁ y) (w₂ y)
    have h2 : ‖w₂ x - w₂ y‖ ≤ (nnHolderNorm α (w₂ : X → V) : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using w₂.holderWith.dist_le x y
    have h3 : ‖(w₁ x - w₂ x) - (w₁ y - w₂ y)‖ ≤
        (nnHolderNorm α (d : X → V) : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [d, dist_eq_norm] using d.holderWith.dist_le x y
    have hm1 : K * ‖w₁ x - w₂ x‖ * ‖w₂ x - w₂ y‖ ≤
        (K * M_d * (nnHolderNorm α (w₂ : X → V) : ℝ)) * dist x y ^ (α : ℝ) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hd_pt x) hK_nn) h2 (norm_nonneg _)
        (mul_nonneg hK_nn hMd_nn)).trans_eq (by ring)
    have hm2 : K * ‖(w₁ x - w₂ x) - (w₁ y - w₂ y)‖ ≤
        (K * (nnHolderNorm α (d : X → V) : ℝ)) * dist x y ^ (α : ℝ) :=
      (mul_le_mul_of_nonneg_left h3 hK_nn).trans_eq (by ring)
    dsimp only [C_hol]
    rw [add_mul]
    linarith only [h1, hm1, hm2]
  have hs : (nnHolderNorm α
      ((compC2Holder hH hK_nn hK w₁ -
        compC2Holder hH hK_nn hK w₂).toBoundedContinuousFunction : X → ℝ) : ℝ) ≤ C_hol :=
    NNReal.coe_le_coe.mpr hhol.nnholderNorm_le
  have hw2_le : (nnHolderNorm α (w₂ : X → V) : ℝ) ≤ ‖w₂‖ := by
    rw [← HolderSpace.coe_toBoundedContinuousFunction]
    exact w₂.nnHolderNorm_le
  have h_w2_md : K * M_d * (nnHolderNorm α (w₂ : X → V) : ℝ) ≤ K * ‖w₂‖ * M_d :=
    (mul_le_mul_of_nonneg_left hw2_le (mul_nonneg hK_nn hMd_nn)).trans_eq (by ring)
  have h_extra : 0 ≤ K * ‖w₂‖ * (nnHolderNorm α (d : X → V) : ℝ) :=
    mul_nonneg (mul_nonneg hK_nn (norm_nonneg w₂)) (NNReal.coe_nonneg _)
  have h_rhs : K * (1 + ‖w₂‖) * (M_d + (nnHolderNorm α (d : X → V) : ℝ)) =
      K * M_d + K * (nnHolderNorm α (d : X → V) : ℝ) + K * ‖w₂‖ * M_d +
        K * ‖w₂‖ * (nnHolderNorm α (d : X → V) : ℝ) := by ring
  rw [HolderSpace.norm_def, HolderSpace.norm_def d, HolderSpace.coe_toBoundedContinuousFunction d]
  dsimp only [C_hol] at hs
  linarith only [hb, hs, h_w2_md, h_extra, h_rhs]

/-- If `Ψ ∈ C³_b(ℝ, ℝ)` has iterated derivatives `≤ K` up to order `3`, then `deriv Ψ ∈ C²_b(ℝ, ℝ)`
with iterated derivatives `≤ K` up to order `2`. -/
theorem deriv_contDiff2_and_bound {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 3 Ψ) {K : ℝ}
    (hK : ∀ k ≤ 3, ∀ s : ℝ, ‖iteratedFDeriv ℝ k Ψ s‖ ≤ K) :
    ContDiff ℝ 2 (deriv Ψ) ∧ ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv Ψ) s‖ ≤ K := by
  let L₁ : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hL₁_norm : ‖L₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
      dsimp only [L₁]
      simpa using T.le_opNorm (1 : ℝ)
  have hderiv_eq : deriv Ψ = L₁ ∘ fderiv ℝ Ψ := funext fun s ↦ by simp [L₁]
  have hfd_cd : ContDiff ℝ 2 (fderiv ℝ Ψ) := hΨ.fderiv_right (m := 2) (by norm_num)
  refine ⟨hderiv_eq ▸ L₁.contDiff.comp hfd_cd, fun k hk s ↦ ?_⟩
  rw [hderiv_eq, L₁.iteratedFDeriv_comp_left hfd_cd.contDiffAt (by exact_mod_cast hk)]
  have h1 := (L₁.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k (fderiv ℝ Ψ) s)).trans
    (mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ k (fderiv ℝ Ψ) s)) hL₁_norm)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans (hK (k + 1) (by omega) s)

end C2Nemytskii

/-! ### Expanded chemotaxis flux divergence and zero-initial-trace interpolation -/

section FluxAndInterpolation

/-- Expanded divergence identity for the chemotaxis flux `(u * Φ(v)) • ∇v` on `ℝⁿ`. -/
theorem divVec_chemotaxis_flux {n : ℕ} {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.divVec (fun y ↦ (u y * Φ (v y)) • gradient v y) x =
      Φ (v x) * inner ℝ (gradient u x) (gradient v x) +
        u x * deriv Φ (v x) * ‖gradient v x‖ ^ 2 +
        u x * Φ (v x) * Laplacian.laplacian v x := by
  have hu_d : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
  have hv_d : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hΦ_fd : HasFDerivAt Φ
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Φ (v x))) (v x) :=
    (hΦ.differentiable (by norm_num) (v x)).hasDerivAt.hasFDerivAt
  have hΦv_fd : HasFDerivAt (fun y ↦ Φ (v y)) (deriv Φ (v x) • fderiv ℝ v x) x :=
    (hΦ_fd.comp x hv_d.hasFDerivAt).congr_fderiv (by ext w; simp [mul_comm])
  have hf_fd : HasFDerivAt (fun y ↦ u y * Φ (v y))
      (Φ (v x) • fderiv ℝ u x + (u x * deriv Φ (v x)) • fderiv ℝ v x) x :=
    (hu_d.hasFDerivAt.mul hΦv_fd).congr_fderiv (by ext w; simp; ring)
  have hgr_f : gradient (fun y ↦ u y * Φ (v y)) x =
      Φ (v x) • gradient u x + (u x * deriv Φ (v x)) • gradient v x := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ x) = _
    rw [hf_fd.fderiv, map_add, map_smul, map_smul]; rfl
  have hgrad_v_d : DifferentiableAt ℝ (gradient v) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hv.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num) x
  rw [TauCeti.PDE.divVec_smul_fun hf_fd.differentiableAt hgrad_v_d,
    TauCeti.PDE.divVec_gradient_eq_laplacian hv.contDiffAt, hgr_f, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **Zero-initial-trace parabolic interpolation**: for `0 < b - a ≤ 1`, any
`w ∈ ParabolicC2HolderSpace (1 / 2)` vanishing on the entire initial slice `t = a` satisfies
`‖valueL w‖ ≤ (b - a) * ‖w‖` and
`‖valueHolderL w‖ + ‖spatialFDerivHolderL w‖ ≤ 24 * (b - a) ^ (1 / 4 : ℝ) * ‖w‖`. -/
theorem norm_zeroInit_lowerHolder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} (h_le1 : b - a ≤ 1)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E ℝ hab)
    (hw0 : ∀ x : E, w (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = 0) :
    ‖valueL w‖ ≤ (b - a) * ‖w‖ ∧
    ‖valueHolderL (by norm_num) w‖ + ‖spatialFDerivHolderL (by norm_num) w‖ ≤
      24 * (b - a) ^ (1 / 4 : ℝ) * ‖w‖ := by
  set h : ℝ := b - a
  have hh_pos : 0 < h := sub_pos.mpr hab
  have hval_le : ‖valueL w‖ ≤ h * ‖w‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hh_pos.le (norm_nonneg w))).mpr fun p ↦ ?_
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    let f' : ℝ → ℝ := fun r ↦
      if hr : r ∈ Icc a b then timeDerivL w (slabMk x ⟨r, hr⟩) else 0
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := timeExtension hab.le w x) (f' := f') (C := ‖w‖) (s := Icc a (t : ℝ))
      (fun r hr ↦ by
        have hr_ab : r ∈ Icc a b := ⟨hr.1, hr.2.trans t.2.2⟩
        dsimp only [f']
        rw [dite_eq_left hr_ab]
        exact (w.hasTimeDerivWithinAt x ⟨r, hr_ab⟩).mono (Icc_subset_Icc_right t.2.2))
      (fun r hr ↦ by
        have hr_ab : r ∈ Icc a b := ⟨hr.1, hr.2.trans t.2.2⟩
        dsimp only [f']
        rw [dite_eq_left hr_ab, ← HolderSpace.toBoundedContinuousFunction_apply]
        have htd : ‖(timeDerivL w).toBoundedContinuousFunction‖ ≤ ‖timeDerivL w‖ := by
          rw [HolderSpace.norm_def]
          linarith only [NNReal.coe_nonneg
            (nnHolderNorm (1 / 2 : ℝ≥0) ((timeDerivL w).toBoundedContinuousFunction : _ → ℝ))]
        exact ((timeDerivL w).toBoundedContinuousFunction.norm_coe_le_norm _).trans
          (htd.trans (norm_timeDerivL_le w)))
      (convex_Icc a (t : ℝ)) ⟨le_rfl, t.2.1⟩ ⟨t.2.1, le_rfl⟩
    have hgt : timeExtension hab.le w x t = w (slabMk x t) := by
      rw [timeExtension_def]; dsimp only; rw [projIcc_of_mem hab.le t.2]
    have hga : timeExtension hab.le w x a = 0 := by
      rw [timeExtension_def]; dsimp only
      rw [projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]
      exact hw0 x
    rw [hgt, hga, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.1)] at hmvt
    have hsub : (t : ℝ) - a ≤ h := sub_le_sub_right t.2.2 a
    rw [valueL_apply, Real.norm_eq_abs]
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hsub (norm_nonneg w)).trans_eq (mul_comm _ _))
  refine ⟨hval_le, ?_⟩
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  set ε : ℝ := h ^ (1 / 2 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hh_pos _
  have hε_le1 : ε ≤ 1 := Real.rpow_le_one hh_pos.le h_le1 (by norm_num)
  have hint := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα w hε_pos hε_le1
  have hp1 : ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = h ^ (1 / 4 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hh_pos.le]
    congr 1; norm_num
  have hp2 : ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * h = h ^ (1 / 4 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hh_pos.le, ← Real.rpow_add_one hh_pos.ne']
    congr 1; norm_num
  have h17 : 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * ‖valueL w‖ ≤
      17 * h ^ (1 / 4 : ℝ) * ‖w‖ := by
    have hm := mul_le_mul_of_nonneg_left hval_le
      (by positivity : 0 ≤ 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))))
    calc 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * ‖valueL w‖
        ≤ 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * (h * ‖w‖) := hm
      _ = 17 * (ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * h) * ‖w‖ := by ring
      _ = 17 * h ^ (1 / 4 : ℝ) * ‖w‖ := by rw [hp2]
  rw [hp1] at hint
  linarith

end FluxAndInterpolation

/-! ### Clamped chemotaxis slab predicate and expanded forcing operator -/

section ClampedForcing

variable {n : ℕ}

/-- Parabolic `C^{2 + 1/2, 1 + 1/4}` solution predicate on `closure Ω × [a, b]` for the smoothly
clamped quasilinear chemotaxis system with clamp parameters `(B_u, η, B_v)`. -/
@[expose] def IsClampedChemotaxisSlabSol (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d₁ d₂ α B_u η B_v : ℝ) (Φ : ℝ → ℝ) (f g : ℝ → ℝ → ℝ) {a b : ℝ} {hab : a < b}
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) : Prop :=
  (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω → 0 ≤ u p) ∧
  (∀ t : Icc a b, ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
    inner ℝ (gradient (fun z ↦ u (slabMk z t)) y) ν = 0 ∧
    inner ℝ (gradient (fun z ↦ v (slabMk z t)) y) ν = 0) ∧
  (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
      timeDerivL u p - d₁ * Δ (fun z ↦ u (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space =
        -TauCeti.PDE.divVec (fun y ↦
            (u (slabMk y (slabTime p)) * clampPhi Φ η B_v (v (slabMk y (slabTime p)))) •
              gradient (fun z ↦ v (slabMk z (slabTime p))) y)
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space +
          clampF f B_u η B_v (u p) (v p)) ∧
  (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
      timeDerivL v p - d₂ * Δ (fun z ↦ v (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space + α * v p =
        clampG g B_u η B_v (u p) (v p))

private abbrev ParC2 (n : ℕ) {a b : ℝ} (hab : a < b) :=
  ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab

private abbrev SlabH (n : ℕ) (a b : ℝ) :=
  HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ

private lemma inner_gradient_spatialSlice {n : ℕ} {a b : ℝ} {hab : a < b}
    (u v : ParC2 n hab) (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (fun z ↦ u (slabMk z t)) x) (gradient (fun z ↦ v (slabMk z t)) x) =
      ∑ i : Fin n, partialDerivHolderL (by norm_num) i u (slabMk x t) *
        partialDerivHolderL (by norm_num) i v (slabMk x t) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← e.sum_inner_mul_inner (gradient (fun z ↦ u (slabMk z t)) x)
    (gradient (fun z ↦ v (slabMk z t)) x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : e i = EuclideanSpace.single i (1 : ℝ) := EuclideanSpace.basisFun_apply (Fin n) ℝ i
  have hu_i : inner ℝ (gradient (fun z ↦ u (slabMk z t)) x) (e i) =
      partialDerivHolderL (by norm_num) i u (slabMk x t) := by
    rw [he, inner_gradient_left, u.fderiv_eq t x, partialDerivHolderL_apply]
  have hv_i : inner ℝ (e i) (gradient (fun z ↦ v (slabMk z t)) x) =
      partialDerivHolderL (by norm_num) i v (slabMk x t) := by
    rw [real_inner_comm, he, inner_gradient_left, v.fderiv_eq t x,
      partialDerivHolderL_apply]
  rw [hu_i, hv_i]

/-- Spatial slice Laplacian of `u ∈ ParabolicC2HolderSpace (1 / 2)` agrees with
`laplacianHolderL`. -/
theorem laplacian_spatialSlice_eq_laplacianHolderL {n : ℕ} {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun z ↦ u (slabMk z t)) x =
      laplacianHolderL (by norm_num) u (slabMk x t) := by
  have hΔ := euclideanParabolicOperatorL_one_apply (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u (slabMk x t)
  simp only [euclideanParabolicOperatorL_apply, laplacianHolderL_apply,
    HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, space_slabMk, slabTime_slabMk] at hΔ ⊢
  linarith

/-- Expanded Hölder forcing `-Φ̃(v) ⟨∇u, ∇v⟩ - u Φ̃'(v) |∇v|² - u Φ̃(v) Δv + f̃(u, v)` on
`HolderSpace (1 / 2) (slab a b) ℝ`. -/
def clampedUForcing {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B_u η B_v K : ℝ}
    (hPhi : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hK_nn : 0 ≤ K)
    (hK_Phi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} {hab : a < b}
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
  let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let uH := valueHolderL hα u
  let vH := valueHolderL hα v
  let phiV := compC2Holder hPhi hK_nn hK_Phi vH
  let dphiV := compC2Holder hDPhi hK_nn hK_DPhi vH
  let gradDot : SlabH n a b := ∑ i : Fin n,
    mulHolderL (partialDerivHolderL hα i u)
      (partialDerivHolderL hα i v)
  let gradSq : SlabH n a b := ∑ i : Fin n,
    mulHolderL (partialDerivHolderL hα i v)
      (partialDerivHolderL hα i v);
  -(mulHolderL phiV gradDot +
      mulHolderL (mulHolderL uH dphiV) gradSq +
      mulHolderL (mulHolderL uH phiV) (laplacianHolderL hα v)) +
    compC2Holder hF hK_nn hK_F (prodHolder uH vH)

/-- Pointwise identity relating `clampedUForcing` to `-divVec((u Φ̃(v)) • ∇v) + f̃(u, v)`. -/
theorem clampedUForcing_apply {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B_u η B_v K : ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hK_nn : 0 ≤ K)
    (hK_Phi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} {hab : a < b}
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    clampedUForcing hPhi hDPhi hF hK_nn hK_Phi hK_DPhi hK_F u v p =
      -TauCeti.PDE.divVec (fun y ↦
          (u (slabMk y (slabTime p)) * clampPhi Φ η B_v (v (slabMk y (slabTime p)))) •
            gradient (fun z ↦ v (slabMk z (slabTime p))) y)
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space +
        clampF f B_u η B_v (u p) (v p) := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp only [space_slabMk, slabTime_slabMk]
  rw [divVec_chemotaxis_flux (hPhi3.of_le (by norm_num))
      ((u.contDiff_spatialSlice t).of_le one_le_two) (v.contDiff_spatialSlice t) x,
    inner_gradient_spatialSlice u v t x, ← real_inner_self_eq_norm_sq,
    inner_gradient_spatialSlice v v t x, laplacian_spatialSlice_eq_laplacianHolderL v t x]
  dsimp only [clampedUForcing]
  simp only [HolderSpace.add_apply, HolderSpace.neg_apply, HolderSpace.sum_apply,
    mulHolderL_apply, compC2Holder_apply, prodHolder_apply, valueHolderL_apply]
  rfl

/-- Polynomial `HolderSpace (1 / 2)` norm bound on `clampedUForcing u v` in terms of lower-order
Hölder norms of `u` and the full `ParabolicC2HolderSpace` norm of `v`. -/
theorem norm_clampedUForcing_le {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B_u η B_v K : ℝ}
    (hPhi : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hK_pos : 0 < K)
    (hK_Phi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} {hab : a < b}
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {R_u : ℝ} (hRu_nn : 0 ≤ R_u)
    (hu_low : ‖valueHolderL (by norm_num) u‖ + ‖spatialFDerivHolderL (by norm_num) u‖ ≤ R_u) :
    ‖clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u v‖ ≤
      K * (3 * (n : ℝ) + 1) * (1 + R_u) * (1 + 24 * ‖v‖) ^ 3 := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  set uH := valueHolderL hα u
  set vH := valueHolderL hα v
  set V := 1 + 24 * ‖v‖
  have hV_ge1 : 1 ≤ V := by dsimp [V]; linarith [norm_nonneg v]
  have hv_low := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα v
  have hvH_le : ‖vH‖ ≤ 24 * ‖v‖ := by linarith [hv_low, norm_nonneg (spatialFDerivHolderL hα v)]
  have hvDx_le : ‖spatialFDerivHolderL hα v‖ ≤ 24 * ‖v‖ := by linarith [hv_low, norm_nonneg vH]
  have huH_le : ‖uH‖ ≤ R_u := by linarith [hu_low, norm_nonneg (spatialFDerivHolderL hα u)]
  have huDx_le : ‖spatialFDerivHolderL hα u‖ ≤ R_u := by linarith [hu_low, norm_nonneg uH]
  have hphi_le : ‖compC2Holder hPhi hK_pos.le hK_Phi vH‖ ≤ K * V :=
    (norm_compC2Holder_le hPhi hK_pos.le hK_Phi vH).trans
      (mul_le_mul_of_nonneg_left (by dsimp [V]; linarith) hK_pos.le)
  have hdphi_le : ‖compC2Holder hDPhi hK_pos.le hK_DPhi vH‖ ≤ K * V :=
    (norm_compC2Holder_le hDPhi hK_pos.le hK_DPhi vH).trans
      (mul_le_mul_of_nonneg_left (by dsimp [V]; linarith) hK_pos.le)
  have hdot_le : ‖∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
      (partialDerivHolderL hα i v)‖ ≤ (n : ℝ) * R_u * V := by
    calc _ ≤ ∑ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i u)
            (partialDerivHolderL hα i v)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, R_u * V := Finset.sum_le_sum fun i _ ↦
          (norm_mulHolderL_apply_le _ _).trans
            (mul_le_mul ((norm_partialDerivHolderL_apply_le hα i u).trans huDx_le)
              ((norm_partialDerivHolderL_apply_le hα i v).trans
                (hvDx_le.trans (by dsimp [V]; linarith)))
              (norm_nonneg _) hRu_nn)
      _ = (n : ℝ) * R_u * V := by simp [mul_assoc]
  have hsq_le : ‖∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
      (partialDerivHolderL hα i v)‖ ≤ (n : ℝ) * V ^ 2 := by
    calc _ ≤ ∑ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i v)
            (partialDerivHolderL hα i v)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, V * V := Finset.sum_le_sum fun i _ ↦
          (norm_mulHolderL_apply_le _ _).trans
            (mul_le_mul
              ((norm_partialDerivHolderL_apply_le hα i v).trans
                (hvDx_le.trans (by dsimp [V]; linarith)))
              ((norm_partialDerivHolderL_apply_le hα i v).trans
                (hvDx_le.trans (by dsimp [V]; linarith)))
              (norm_nonneg _) (by positivity))
      _ = (n : ℝ) * V ^ 2 := by simp [sq]
  have hlap_le : ‖laplacianHolderL hα v‖ ≤ (n : ℝ) * V :=
    (norm_laplacianHolderL_apply_le hα v).trans
      (mul_le_mul_of_nonneg_left (by dsimp [V]; linarith [norm_nonneg v]) (Nat.cast_nonneg n))
  have hT1 : ‖mulHolderL (compC2Holder hPhi hK_pos.le hK_Phi vH)
      (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v))‖ ≤ K * (n : ℝ) * R_u * V ^ 2 := by
    calc _ ≤ (K * V) * ((n : ℝ) * R_u * V) :=
          (norm_mulHolderL_apply_le _ _).trans
            (mul_le_mul hphi_le hdot_le (norm_nonneg _) (by positivity))
      _ = K * (n : ℝ) * R_u * V ^ 2 := by ring
  have hT2 : ‖mulHolderL
      (mulHolderL uH (compC2Holder hDPhi hK_pos.le hK_DPhi vH))
      (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
        (partialDerivHolderL hα i v))‖ ≤ K * (n : ℝ) * R_u * V ^ 3 := by
    have h_inner : ‖mulHolderL uH (compC2Holder hDPhi hK_pos.le hK_DPhi vH)‖ ≤
        R_u * (K * V) :=
      (norm_mulHolderL_apply_le _ _).trans
        (mul_le_mul huH_le hdphi_le (norm_nonneg _) hRu_nn)
    calc _ ≤ (R_u * (K * V)) * ((n : ℝ) * V ^ 2) :=
          (norm_mulHolderL_apply_le _ _).trans
            (mul_le_mul h_inner hsq_le (norm_nonneg _) (by positivity))
      _ = K * (n : ℝ) * R_u * V ^ 3 := by ring
  have hT3 : ‖mulHolderL
      (mulHolderL uH (compC2Holder hPhi hK_pos.le hK_Phi vH))
      (laplacianHolderL hα v)‖ ≤ K * (n : ℝ) * R_u * V ^ 2 := by
    have h_inner : ‖mulHolderL uH (compC2Holder hPhi hK_pos.le hK_Phi vH)‖ ≤
        R_u * (K * V) :=
      (norm_mulHolderL_apply_le _ _).trans
        (mul_le_mul huH_le hphi_le (norm_nonneg _) hRu_nn)
    calc _ ≤ (R_u * (K * V)) * ((n : ℝ) * V) :=
          (norm_mulHolderL_apply_le _ _).trans
            (mul_le_mul h_inner hlap_le (norm_nonneg _) (by positivity))
      _ = K * (n : ℝ) * R_u * V ^ 2 := by ring
  have hTF : ‖compC2Holder hF hK_pos.le hK_F (prodHolder uH vH)‖ ≤ K * (1 + R_u) * V := by
    have hp := (norm_prodHolder_le uH vH).trans (add_le_add huH_le hvH_le)
    have hp1 : 1 + ‖prodHolder uH vH‖ ≤ R_u + V := by dsimp [V]; linarith only [hp]
    have h1 := (norm_compC2Holder_le hF hK_pos.le hK_F (prodHolder uH vH)).trans
      (mul_le_mul_of_nonneg_left hp1 hK_pos.le)
    have hRu_V : K * R_u ≤ K * R_u * V :=
      le_mul_of_one_le_right (mul_nonneg hK_pos.le hRu_nn) hV_ge1
    have h_exp : K * (1 + R_u) * V = K * V + K * R_u * V := by ring
    linarith only [h1, hRu_V, h_exp]
  have htri1 := norm_add_le
    (-(mulHolderL (compC2Holder hPhi hK_pos.le hK_Phi vH)
        (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
          (partialDerivHolderL hα i v)) +
      mulHolderL (mulHolderL uH (compC2Holder hDPhi hK_pos.le hK_DPhi vH))
        (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
          (partialDerivHolderL hα i v)) +
      mulHolderL (mulHolderL uH (compC2Holder hPhi hK_pos.le hK_Phi vH))
        (laplacianHolderL hα v)))
    (compC2Holder hF hK_pos.le hK_F (prodHolder uH vH))
  rw [norm_neg] at htri1
  have htri2 := norm_add_le
    (mulHolderL (compC2Holder hPhi hK_pos.le hK_Phi vH)
      (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v)) +
      mulHolderL (mulHolderL uH (compC2Holder hDPhi hK_pos.le hK_DPhi vH))
        (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
          (partialDerivHolderL hα i v)))
    (mulHolderL (mulHolderL uH (compC2Holder hPhi hK_pos.le hK_Phi vH))
      (laplacianHolderL hα v))
  have htri3 := norm_add_le
    (mulHolderL (compC2Holder hPhi hK_pos.le hK_Phi vH)
      (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v)))
    (mulHolderL (mulHolderL uH (compC2Holder hDPhi hK_pos.le hK_DPhi vH))
      (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
        (partialDerivHolderL hα i v)))
  have hV2_le_V3 : V ^ 2 ≤ V ^ 3 := by nlinarith only [hV_ge1, sq_nonneg V]
  have hV1_le_V3 : V ≤ V ^ 3 := by nlinarith only [hV_ge1, sq_nonneg V]
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb1 : K * (n : ℝ) * R_u * V ^ 2 ≤ K * (n : ℝ) * R_u * V ^ 3 :=
    mul_le_mul_of_nonneg_left hV2_le_V3 (by positivity)
  have hbF : K * (1 + R_u) * V ≤ K * (1 + R_u) * V ^ 3 :=
    mul_le_mul_of_nonneg_left hV1_le_V3 (by positivity)
  have hsum_raw : ‖clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u v‖ ≤
      (K * (n : ℝ) * R_u * V ^ 2 + K * (n : ℝ) * R_u * V ^ 3 + K * (n : ℝ) * R_u * V ^ 2) +
        K * (1 + R_u) * V := by
    dsimp only [clampedUForcing]
    exact htri1.trans
      (add_le_add (htri2.trans (add_le_add (htri3.trans (add_le_add hT1 hT2)) hT3)) hTF)
  have hRu_V3 : 0 ≤ K * (n : ℝ) * V ^ 3 := by positivity
  have hrhs_eq : K * (3 * (n : ℝ) + 1) * (1 + R_u) * V ^ 3 =
      3 * (K * (n : ℝ) * V ^ 3) + 3 * (K * (n : ℝ) * R_u * V ^ 3) + K * (1 + R_u) * V ^ 3 := by ring
  linarith only [hsum_raw, hb1, hbF, hRu_V3, hrhs_eq]

private lemma mulHolderL_sub_norm_le {n : ℕ} {a b : ℝ} (a₁ b₁ a₂ b₂ : SlabH n a b) :
    ‖mulHolderL a₁ b₁ - mulHolderL a₂ b₂‖ ≤
      ‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ := by
  have heq : mulHolderL a₁ b₁ - mulHolderL a₂ b₂ =
      mulHolderL (a₁ - a₂) b₁ + mulHolderL a₂ (b₁ - b₂) :=
    HolderSpace.ext fun p ↦ by
      simp only [HolderSpace.sub_apply, HolderSpace.add_apply, mulHolderL_apply]
      ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_mulHolderL_apply_le _ _) (norm_mulHolderL_apply_le _ _))

private lemma norm_gradDot_and_sq_sub_le {n : ℕ} {a b : ℝ} {hab : a < b}
    (hα : (1 / 2 : ℝ≥0) ≤ 1) (u₁ v₁ u₂ v₂ : ParC2 n hab) {B U_diff : ℝ}
    (hB_ge1 : 1 ≤ B) (hU_nn : 0 ≤ U_diff)
    (hu₁_dx : ‖spatialFDerivHolderL hα u₁‖ ≤ B) (hv₁_dx : ‖spatialFDerivHolderL hα v₁‖ ≤ B)
    (hu₂_dx : ‖spatialFDerivHolderL hα u₂‖ ≤ B) (hv₂_dx : ‖spatialFDerivHolderL hα v₂‖ ≤ B)
    (hdu_dx : ‖spatialFDerivHolderL hα (u₁ - u₂)‖ ≤ U_diff)
    (hdv_dx : ‖spatialFDerivHolderL hα (v₁ - v₂)‖ ≤ 24 * U_diff) :
    let dot₁ : SlabH n a b := ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i u₁)
        (partialDerivHolderL hα i v₁)
    let dot₂ : SlabH n a b := ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i u₂)
        (partialDerivHolderL hα i v₂)
    let sq₁ : SlabH n a b := ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i v₁)
        (partialDerivHolderL hα i v₁)
    let sq₂ : SlabH n a b := ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i v₂)
        (partialDerivHolderL hα i v₂)
    ‖dot₁‖ ≤ (n : ℝ) * B ^ 2 ∧ ‖dot₁ - dot₂‖ ≤ 25 * (n : ℝ) * B * U_diff ∧
    ‖sq₁‖ ≤ (n : ℝ) * B ^ 2 ∧ ‖sq₁ - sq₂‖ ≤ 48 * (n : ℝ) * B * U_diff := by
  intro dot₁ dot₂ sq₁ sq₂
  have hB_nn : 0 ≤ B := zero_le_one.trans hB_ge1
  have hdot₁_bd : ‖dot₁‖ ≤ (n : ℝ) * B ^ 2 := by
    calc ‖dot₁‖ ≤ ∑ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i u₁)
            (partialDerivHolderL hα i v₁)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, B * B := Finset.sum_le_sum fun i _ ↦
          (norm_mulHolderL_apply_le _ _).trans (mul_le_mul
            ((norm_partialDerivHolderL_apply_le hα i u₁).trans hu₁_dx)
            ((norm_partialDerivHolderL_apply_le hα i v₁).trans hv₁_dx)
            (norm_nonneg _) hB_nn)
      _ = (n : ℝ) * B ^ 2 := by simp [sq]
  have hdot_sub : ‖dot₁ - dot₂‖ ≤ 25 * (n : ℝ) * B * U_diff := by
    dsimp only [dot₁, dot₂]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i u₁)
              (partialDerivHolderL hα i v₁) -
            mulHolderL (partialDerivHolderL hα i u₂)
              (partialDerivHolderL hα i v₂)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (U_diff * B + B * (24 * U_diff)) := Finset.sum_le_sum fun i _ ↦ by
          refine (mulHolderL_sub_norm_le _ _ _ _).trans (add_le_add ?_ ?_)
          · rw [← map_sub]
            exact mul_le_mul
              ((norm_partialDerivHolderL_apply_le hα i (u₁ - u₂)).trans hdu_dx)
              ((norm_partialDerivHolderL_apply_le hα i v₁).trans hv₁_dx)
              (norm_nonneg _) hU_nn
          · rw [← map_sub]
            exact mul_le_mul
              ((norm_partialDerivHolderL_apply_le hα i u₂).trans hu₂_dx)
              ((norm_partialDerivHolderL_apply_le hα i (v₁ - v₂)).trans hdv_dx)
              (norm_nonneg _) hB_nn
      _ = 25 * (n : ℝ) * B * U_diff := by simp; ring
  have hsq₁_bd : ‖sq₁‖ ≤ (n : ℝ) * B ^ 2 := by
    calc ‖sq₁‖ ≤ ∑ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i v₁)
            (partialDerivHolderL hα i v₁)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, B * B := Finset.sum_le_sum fun i _ ↦
          (norm_mulHolderL_apply_le _ _).trans (mul_le_mul
            ((norm_partialDerivHolderL_apply_le hα i v₁).trans hv₁_dx)
            ((norm_partialDerivHolderL_apply_le hα i v₁).trans hv₁_dx)
            (norm_nonneg _) hB_nn)
      _ = (n : ℝ) * B ^ 2 := by simp [sq]
  have hsq_sub : ‖sq₁ - sq₂‖ ≤ 48 * (n : ℝ) * B * U_diff := by
    dsimp only [sq₁, sq₂]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i v₁)
              (partialDerivHolderL hα i v₁) -
            mulHolderL (partialDerivHolderL hα i v₂)
              (partialDerivHolderL hα i v₂)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ((24 * U_diff) * B + B * (24 * U_diff)) := Finset.sum_le_sum fun i _ ↦ by
          refine (mulHolderL_sub_norm_le _ _ _ _).trans (add_le_add ?_ ?_)
          · rw [← map_sub]
            exact mul_le_mul
              ((norm_partialDerivHolderL_apply_le hα i (v₁ - v₂)).trans hdv_dx)
              ((norm_partialDerivHolderL_apply_le hα i v₁).trans hv₁_dx)
              (norm_nonneg _) (by positivity)
          · rw [← map_sub]
            exact mul_le_mul
              ((norm_partialDerivHolderL_apply_le hα i v₂).trans hv₂_dx)
              ((norm_partialDerivHolderL_apply_le hα i (v₁ - v₂)).trans hdv_dx)
              (norm_nonneg _) hB_nn
      _ = 48 * (n : ℝ) * B * U_diff := by simp; ring
  exact ⟨hdot₁_bd, hdot_sub, hsq₁_bd, hsq_sub⟩

private lemma norm_neg_sum3_add_sub_le {G : Type*} [SeminormedAddCommGroup G]
    (a₁ b₁ c₁ f₁ a₂ b₂ c₂ f₂ : G) :
    ‖(-(a₁ + b₁ + c₁) + f₁) - (-(a₂ + b₂ + c₂) + f₂)‖ ≤
      ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ + ‖f₁ - f₂‖ := by
  have heq : (-(a₁ + b₁ + c₁) + f₁) - (-(a₂ + b₂ + c₂) + f₂) =
      (-(a₁ - a₂) + -(b₁ - b₂)) + (-(c₁ - c₂) + (f₁ - f₂)) := by abel
  rw [heq]
  have h1 := norm_add_le (-(a₁ - a₂) + -(b₁ - b₂)) (-(c₁ - c₂) + (f₁ - f₂))
  have h2 := norm_add_le (-(a₁ - a₂)) (-(b₁ - b₂))
  have h3 := norm_add_le (-(c₁ - c₂)) (f₁ - f₂)
  rw [norm_neg, norm_neg] at h2
  rw [norm_neg] at h3
  linarith only [h1, h2, h3]

private lemma norm_clamped_phi_sub_le {n : ℕ} {a b : ℝ} {Ψ : ℝ → ℝ} {K B U_diff : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hK_pos : 0 < K)
    (hK_Ψ : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k Ψ s‖ ≤ K)
    (hB_ge1 : 1 ≤ B) (vH₁ vH₂ : SlabH n a b)
    (hv₁ : ‖vH₁‖ ≤ B) (hv₂ : ‖vH₂‖ ≤ B) (hdv : ‖vH₁ - vH₂‖ ≤ 24 * U_diff) :
    ‖compC2Holder hΨ hK_pos.le hK_Ψ vH₁‖ ≤ 2 * K * B ∧
    ‖compC2Holder hΨ hK_pos.le hK_Ψ vH₂‖ ≤ 2 * K * B ∧
    ‖compC2Holder hΨ hK_pos.le hK_Ψ vH₁ - compC2Holder hΨ hK_pos.le hK_Ψ vH₂‖ ≤
      48 * K * B * U_diff := by
  have h1 : ‖compC2Holder hΨ hK_pos.le hK_Ψ vH₁‖ ≤ 2 * K * B :=
    (norm_compC2Holder_le hΨ hK_pos.le hK_Ψ vH₁).trans (by nlinarith only [hv₁, hB_ge1, hK_pos])
  have h2 : ‖compC2Holder hΨ hK_pos.le hK_Ψ vH₂‖ ≤ 2 * K * B :=
    (norm_compC2Holder_le hΨ hK_pos.le hK_Ψ vH₂).trans (by nlinarith only [hv₂, hB_ge1, hK_pos])
  have h2KB : K * (1 + ‖vH₂‖) ≤ 2 * K * B := by nlinarith only [hv₂, hB_ge1, hK_pos]
  have hsub : ‖compC2Holder hΨ hK_pos.le hK_Ψ vH₁ - compC2Holder hΨ hK_pos.le hK_Ψ vH₂‖ ≤
      48 * K * B * U_diff :=
    (norm_compC2Holder_sub_le hΨ hK_pos.le hK_Ψ vH₁ vH₂).trans
      ((mul_le_mul h2KB hdv (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact ⟨h1, h2, hsub⟩

private lemma norm_clamped_flux_terms_sub_le {n : ℕ} {a b : ℝ} {K B U_diff : ℝ}
    (hK_pos : 0 < K) (hB_ge1 : 1 ≤ B) (hU_nn : 0 ≤ U_diff)
    (uH₁ uH₂ phi₁ phi₂ dphi₁ dphi₂ dot₁ dot₂ sq₁ sq₂ lap₁ lap₂ : SlabH n a b)
    (hu₂ : ‖uH₂‖ ≤ B) (hdu : ‖uH₁ - uH₂‖ ≤ U_diff)
    (hphi₁ : ‖phi₁‖ ≤ 2 * K * B) (hphi₂ : ‖phi₂‖ ≤ 2 * K * B)
    (hphi_sub : ‖phi₁ - phi₂‖ ≤ 48 * K * B * U_diff)
    (hdphi₁ : ‖dphi₁‖ ≤ 2 * K * B) (hdphi₂ : ‖dphi₂‖ ≤ 2 * K * B)
    (hdphi_sub : ‖dphi₁ - dphi₂‖ ≤ 48 * K * B * U_diff)
    (hdot₁ : ‖dot₁‖ ≤ (n : ℝ) * B ^ 2) (hdot_sub : ‖dot₁ - dot₂‖ ≤ 25 * (n : ℝ) * B * U_diff)
    (hsq₁ : ‖sq₁‖ ≤ (n : ℝ) * B ^ 2) (hsq_sub : ‖sq₁ - sq₂‖ ≤ 48 * (n : ℝ) * B * U_diff)
    (hlap₁ : ‖lap₁‖ ≤ (n : ℝ) * B) (hlap_sub : ‖lap₁ - lap₂‖ ≤ (n : ℝ) * U_diff) :
    ‖mulHolderL phi₁ dot₁ - mulHolderL phi₂ dot₂‖ +
      ‖mulHolderL (mulHolderL uH₁ dphi₁) sq₁ -
        mulHolderL (mulHolderL uH₂ dphi₂) sq₂‖ +
      ‖mulHolderL (mulHolderL uH₁ phi₁) lap₁ -
        mulHolderL (mulHolderL uH₂ phi₂) lap₂‖ ≤
      296 * K * (n : ℝ) * B ^ 4 * U_diff := by
  have hB2_le4 : B ^ 2 ≤ B ^ 4 := by
    have h1 : 1 ≤ B ^ 2 := by nlinarith only [hB_ge1]
    nlinarith only [h1, sq_nonneg (B ^ 2)]
  have hB3_le4 : B ^ 3 ≤ B ^ 4 := by
    have h0 : 0 ≤ B ^ 3 := by positivity
    nlinarith only [h0, hB_ge1]
  have hmB : K * B * U_diff ≤ K * B ^ 2 * U_diff :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [hB_ge1]) hK_pos.le) hU_nn
  have hm2 : K * (n : ℝ) * U_diff * B ^ 2 ≤ K * (n : ℝ) * U_diff * B ^ 4 :=
    mul_le_mul_of_nonneg_left hB2_le4 (by positivity)
  have hm3 : K * (n : ℝ) * U_diff * B ^ 3 ≤ K * (n : ℝ) * U_diff * B ^ 4 :=
    mul_le_mul_of_nonneg_left hB3_le4 (by positivity)
  have hT1 : ‖mulHolderL phi₁ dot₁ - mulHolderL phi₂ dot₂‖ ≤
      98 * K * (n : ℝ) * B ^ 4 * U_diff := by
    have h1 := (mulHolderL_sub_norm_le phi₁ dot₁ phi₂ dot₂).trans (add_le_add
      (mul_le_mul hphi_sub hdot₁ (norm_nonneg _) (by positivity))
      (mul_le_mul hphi₂ hdot_sub (norm_nonneg _) (by positivity)))
    exact h1.trans (by linarith only [hm2, hm3])
  have h_udphi_sub : ‖mulHolderL uH₁ dphi₁ - mulHolderL uH₂ dphi₂‖ ≤
      50 * K * B ^ 2 * U_diff :=
    ((mulHolderL_sub_norm_le uH₁ dphi₁ uH₂ dphi₂).trans (add_le_add
      (mul_le_mul hdu hdphi₁ (norm_nonneg _) hU_nn)
      (mul_le_mul hu₂ hdphi_sub (norm_nonneg _) (by positivity)))).trans (by linarith only [hmB])
  have h_udphi₂ : ‖mulHolderL uH₂ dphi₂‖ ≤ 2 * K * B ^ 2 :=
    (norm_mulHolderL_apply_le _ _).trans
      ((mul_le_mul hu₂ hdphi₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hT2 : ‖mulHolderL (mulHolderL uH₁ dphi₁) sq₁ -
      mulHolderL (mulHolderL uH₂ dphi₂) sq₂‖ ≤
      146 * K * (n : ℝ) * B ^ 4 * U_diff := by
    have h1 := (mulHolderL_sub_norm_le _ sq₁ _ sq₂).trans (add_le_add
      (mul_le_mul h_udphi_sub hsq₁ (norm_nonneg _) (by positivity))
      (mul_le_mul h_udphi₂ hsq_sub (norm_nonneg _) (by positivity)))
    exact h1.trans (by linarith only [hm3])
  have h_uphi_sub : ‖mulHolderL uH₁ phi₁ - mulHolderL uH₂ phi₂‖ ≤
      50 * K * B ^ 2 * U_diff :=
    ((mulHolderL_sub_norm_le uH₁ phi₁ uH₂ phi₂).trans (add_le_add
      (mul_le_mul hdu hphi₁ (norm_nonneg _) hU_nn)
      (mul_le_mul hu₂ hphi_sub (norm_nonneg _) (by positivity)))).trans (by linarith only [hmB])
  have h_uphi₂ : ‖mulHolderL uH₂ phi₂‖ ≤ 2 * K * B ^ 2 :=
    (norm_mulHolderL_apply_le _ _).trans
      ((mul_le_mul hu₂ hphi₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hT3 : ‖mulHolderL (mulHolderL uH₁ phi₁) lap₁ -
      mulHolderL (mulHolderL uH₂ phi₂) lap₂‖ ≤
      52 * K * (n : ℝ) * B ^ 4 * U_diff := by
    have h1 := (mulHolderL_sub_norm_le _ lap₁ _ lap₂).trans (add_le_add
      (mul_le_mul h_uphi_sub hlap₁ (norm_nonneg _) (by positivity))
      (mul_le_mul h_uphi₂ hlap_sub (norm_nonneg _) (by positivity)))
    exact h1.trans (by linarith only [hm2, hm3])
  linarith only [hT1, hT2, hT3]

/-- Local Lipschitz difference estimate for `clampedUForcing` on balls in
`ParabolicC2HolderSpace (1 / 2)`, controlled by lower-order norms of `u₁ - u₂` and the full norm
of `v₁ - v₂`. -/
theorem norm_clampedUForcing_sub_le {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B_u η B_v K : ℝ}
    (hPhi : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hK_pos : 0 < K)
    (hK_Phi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} {hab : a < b}
    (u₁ v₁ u₂ v₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {M : ℝ} (hM_pos : 0 < M)
    (hu₁ : ‖u₁‖ ≤ M) (hv₁ : ‖v₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) (hv₂ : ‖v₂‖ ≤ M) :
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    ‖clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u₁ v₁ -
      clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u₂ v₂‖ ≤
      300 * K * ((n : ℝ) + 1) * (1 + 48 * M) ^ 4 *
        (‖valueHolderL hα (u₁ - u₂)‖ + ‖spatialFDerivHolderL hα (u₁ - u₂)‖ + ‖v₁ - v₂‖) := by
  intro hα
  set B := 1 + 48 * M
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith
  have hlow_le : ∀ w : ParC2 n hab, ‖w‖ ≤ M →
      ‖valueHolderL hα w‖ ≤ B ∧ ‖spatialFDerivHolderL hα w‖ ≤ B := fun w hw ↦ by
    have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα w
    exact ⟨by dsimp [B]; linarith [norm_nonneg (spatialFDerivHolderL hα w)],
           by dsimp [B]; linarith [norm_nonneg (valueHolderL hα w)]⟩
  obtain ⟨_, hu₁_dx⟩ := hlow_le u₁ hu₁
  obtain ⟨hv₁_v, hv₁_dx⟩ := hlow_le v₁ hv₁
  obtain ⟨hu₂_v, hu₂_dx⟩ := hlow_le u₂ hu₂
  obtain ⟨hv₂_v, hv₂_dx⟩ := hlow_le v₂ hv₂
  set U_diff := ‖valueHolderL hα (u₁ - u₂)‖ + ‖spatialFDerivHolderL hα (u₁ - u₂)‖ + ‖v₁ - v₂‖
  have hU_nn : 0 ≤ U_diff := by positivity
  have hdu_v : ‖valueHolderL hα u₁ - valueHolderL hα u₂‖ ≤ U_diff := by
    rw [← map_sub]; dsimp [U_diff]
    linarith [norm_nonneg (spatialFDerivHolderL hα (u₁ - u₂)), norm_nonneg (v₁ - v₂)]
  have hdu_dx : ‖spatialFDerivHolderL hα (u₁ - u₂)‖ ≤ U_diff := by
    dsimp [U_diff]; linarith [norm_nonneg (valueHolderL hα (u₁ - u₂)), norm_nonneg (v₁ - v₂)]
  have hdv_all := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα (v₁ - v₂)
  have hdv_v : ‖valueHolderL hα v₁ - valueHolderL hα v₂‖ ≤ 24 * U_diff := by
    rw [← map_sub]; dsimp [U_diff]
    linarith [hdv_all, norm_nonneg (spatialFDerivHolderL hα (v₁ - v₂)),
      norm_nonneg (valueHolderL hα (u₁ - u₂)), norm_nonneg (spatialFDerivHolderL hα (u₁ - u₂))]
  have hdv_dx : ‖spatialFDerivHolderL hα (v₁ - v₂)‖ ≤ 24 * U_diff := by
    dsimp [U_diff]
    linarith [hdv_all, norm_nonneg (valueHolderL hα (v₁ - v₂)),
      norm_nonneg (valueHolderL hα (u₁ - u₂)), norm_nonneg (spatialFDerivHolderL hα (u₁ - u₂))]
  obtain ⟨hphi₁_bd, hphi₂_bd, hphi_sub⟩ := norm_clamped_phi_sub_le hPhi hK_pos hK_Phi hB_ge1
    (valueHolderL hα v₁) (valueHolderL hα v₂) hv₁_v hv₂_v hdv_v
  obtain ⟨hdphi₁_bd, hdphi₂_bd, hdphi_sub⟩ := norm_clamped_phi_sub_le hDPhi hK_pos hK_DPhi hB_ge1
    (valueHolderL hα v₁) (valueHolderL hα v₂) hv₁_v hv₂_v hdv_v
  obtain ⟨hdot₁_bd, hdot_sub, hsq₁_bd, hsq_sub⟩ :=
    norm_gradDot_and_sq_sub_le hα u₁ v₁ u₂ v₂ hB_ge1 hU_nn
      hu₁_dx hv₁_dx hu₂_dx hv₂_dx hdu_dx hdv_dx
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlap₁_bd : ‖laplacianHolderL hα v₁‖ ≤ (n : ℝ) * B :=
    (norm_laplacianHolderL_apply_le hα v₁).trans
      (mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) hn_nn)
  have hlap_sub : ‖laplacianHolderL hα v₁ - laplacianHolderL hα v₂‖ ≤
      (n : ℝ) * U_diff := by
    rw [← map_sub]
    have hdv_le : ‖v₁ - v₂‖ ≤ U_diff := by
      dsimp only [U_diff]
      linarith only [norm_nonneg (valueHolderL hα (u₁ - u₂)),
        norm_nonneg (spatialFDerivHolderL hα (u₁ - u₂))]
    exact (norm_laplacianHolderL_apply_le hα (v₁ - v₂)).trans
      (mul_le_mul_of_nonneg_left hdv_le hn_nn)
  have hflux := norm_clamped_flux_terms_sub_le hK_pos hB_ge1 hU_nn
    (valueHolderL hα u₁) (valueHolderL hα u₂)
    (compC2Holder hPhi hK_pos.le hK_Phi (valueHolderL hα v₁))
    (compC2Holder hPhi hK_pos.le hK_Phi (valueHolderL hα v₂))
    (compC2Holder hDPhi hK_pos.le hK_DPhi (valueHolderL hα v₁))
    (compC2Holder hDPhi hK_pos.le hK_DPhi (valueHolderL hα v₂))
    _ _ _ _ _ _
    hu₂_v hdu_v hphi₁_bd hphi₂_bd hphi_sub hdphi₁_bd hdphi₂_bd hdphi_sub
    hdot₁_bd hdot_sub hsq₁_bd hsq_sub hlap₁_bd hlap_sub
  have hTF_sub : ‖compC2Holder hF hK_pos.le hK_F
        (prodHolder (valueHolderL hα u₁) (valueHolderL hα v₁)) -
      compC2Holder hF hK_pos.le hK_F
        (prodHolder (valueHolderL hα u₂) (valueHolderL hα v₂))‖ ≤
      75 * K * B ^ 4 * U_diff := by
    have h1 := norm_compC2Holder_sub_le hF hK_pos.le hK_F
      (prodHolder (valueHolderL hα u₁) (valueHolderL hα v₁))
      (prodHolder (valueHolderL hα u₂) (valueHolderL hα v₂))
    have hp2 : 1 + ‖prodHolder (valueHolderL hα u₂) (valueHolderL hα v₂)‖ ≤ 3 * B := by
      have hp := (norm_prodHolder_le (valueHolderL hα u₂) (valueHolderL hα v₂)).trans
        (add_le_add hu₂_v hv₂_v)
      linarith only [hp, hB_ge1]
    have hp_sub : ‖prodHolder (valueHolderL hα u₁) (valueHolderL hα v₁) -
        prodHolder (valueHolderL hα u₂) (valueHolderL hα v₂)‖ ≤ 25 * U_diff := by
      rw [prodHolder_sub]
      exact (norm_prodHolder_le _ _).trans (by linarith only [hdu_v, hdv_v])
    have hB1_le4 : B ≤ B ^ 4 := by
      have h2 : 1 ≤ B ^ 2 := by nlinarith only [hB_ge1]
      have h3 : 1 ≤ B ^ 3 := by nlinarith only [h2, hB_ge1]
      nlinarith only [h3, hB_ge1]
    have hm1 : K * U_diff * B ≤ K * U_diff * B ^ 4 :=
      mul_le_mul_of_nonneg_left hB1_le4 (by positivity)
    have h2 : ‖compC2Holder hF hK_pos.le hK_F
          (prodHolder (valueHolderL hα u₁) (valueHolderL hα v₁)) -
        compC2Holder hF hK_pos.le hK_F
          (prodHolder (valueHolderL hα u₂) (valueHolderL hα v₂))‖ ≤
        75 * K * B * U_diff :=
      (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp2 hK_pos.le) hp_sub
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    exact h2.trans (by linarith only [hm1])
  have hsplit : ‖clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u₁ v₁ -
      clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u₂ v₂‖ ≤
      296 * K * (n : ℝ) * B ^ 4 * U_diff + 75 * K * B ^ 4 * U_diff := by
    dsimp only [clampedUForcing]
    exact (norm_neg_sum3_add_sub_le _ _ _ _ _ _ _ _).trans (add_le_add hflux hTF_sub)
  have hKBU_nn : 0 ≤ K * B ^ 4 * U_diff := by positivity
  have hKnBU_nn : 0 ≤ K * (n : ℝ) * B ^ 4 * U_diff := by positivity
  linarith only [hsplit, hKBU_nn, hKnBU_nn]

end ClampedForcing

end PaperLib.Analysis.PDE

end
