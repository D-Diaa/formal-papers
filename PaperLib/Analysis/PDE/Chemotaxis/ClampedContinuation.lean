/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.SmoothClampedPicard
public import PaperLib.Analysis.PDE.ParabolicHolderCommutator

/-!
# Sublinear Schauder Absorption and Finite-Horizon Clamped Continuation

This module establishes slab-length-free sublinear parabolic Schauder bounds for smoothly clamped
chemotaxis systems and proves global finite-horizon `[0, T]` classical continuation from domain
`C⁰` bounds on `closure Ω` alone.

## Main results

* `PaperLib.Analysis.PDE.norm_mulHolderL_le_bcf`: sharp Leibniz `HolderSpace` product bound
  separating `L^∞` and Hölder norms.
* `PaperLib.Analysis.PDE.norm_valueHolderL_le_rpow_quarter`: slab-length-free `(1 + ‖u‖) ^ (1 / 4)`
  bound on `‖valueHolderL (1 / 2) u‖` from `‖valueL u‖ ≤ B₀`.
* `PaperLib.Analysis.PDE.norm_clampedUForcing_sublinear_le`: sublinear `S ^ (7 / 8)` bound for
  `clampedUForcing u v` when `1 + ‖u‖ ≤ S`, `‖valueL u‖, ‖valueL v‖ ≤ B₀`, and
  `‖v‖ ≤ A * S ^ (1 / 4)`.
* `PaperLib.Analysis.PDE.rpow_seven_eighths_young`: Young absorption for exponent `7 / 8`.
* `PaperLib.Analysis.PDE.clamped_pde_on_closure_of_eq`: transfer of clamped chemotaxis PDE forcing
  along domain-agreeing `ParabolicC2HolderSpace` extensions.
* `PaperLib.Analysis.PDE.exists_clamped_chemotaxis_sol_of_domain_bound`: finite-horizon `[0, T]`
  classical solvability of the smoothly clamped chemotaxis system from domain `C⁰` bounds alone.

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
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Gradient Laplacian NNReal

/-! ### Sharp `HolderSpace` Leibniz bound and slab-length-free sublinear interpolation -/

section SublinearInterpolation

private lemma holderWith_of_dist_le_cont {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f := fun x y ↦ by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- Sharp Leibniz product bound in `HolderSpace α X ℝ`:
`‖mulHolderL a f‖ ≤ ‖a‖_∞ * ‖f‖ + ‖f‖_∞ * ‖a‖`. -/
theorem norm_mulHolderL_le_bcf {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (a f : HolderSpace α X ℝ) :
    ‖mulHolderL a f‖ ≤
      ‖a.toBoundedContinuousFunction‖ * ‖f‖ + ‖f.toBoundedContinuousFunction‖ * ‖a‖ := by
  set Ma : ℝ := ‖a.toBoundedContinuousFunction‖
  set Mf : ℝ := ‖f.toBoundedContinuousFunction‖
  set Ha : ℝ≥0 := nnHolderNorm α (a : X → ℝ)
  set Hf : ℝ≥0 := nnHolderNorm α (f : X → ℝ)
  have hMa_nn : 0 ≤ Ma := norm_nonneg _
  have hMf_nn : 0 ≤ Mf := norm_nonneg _
  have ha_pt : ∀ x : X, |a x| ≤ Ma := fun x ↦ by
    simpa [Real.norm_eq_abs] using a.toBoundedContinuousFunction.norm_coe_le_norm x
  have hf_pt : ∀ x : X, |f x| ≤ Mf := fun x ↦ by
    simpa [Real.norm_eq_abs] using f.toBoundedContinuousFunction.norm_coe_le_norm x
  let C_hol : ℝ≥0 := ⟨Mf, hMf_nn⟩ * Ha + ⟨Ma, hMa_nn⟩ * Hf
  have hC_coe : (C_hol : ℝ) = Mf * (Ha : ℝ) + Ma * (Hf : ℝ) := rfl
  have hhol : HolderWith C_hol α (mulHolderL a f : X → ℝ) := by
    refine holderWith_of_dist_le_cont fun x y ↦ ?_
    rw [mulHolderL_apply, mulHolderL_apply, Real.dist_eq, hC_coe, add_mul]
    have hsplit : a x * f x - a y * f y = (a x - a y) * f x + a y * (f x - f y) := by ring
    have h1 : |(a x - a y) * f x| ≤ Mf * ((Ha : ℝ) * dist x y ^ (α : ℝ)) := by
      rw [abs_mul, mul_comm Mf]
      have h1a : |(a x - a y)| * |f x| ≤ ((Ha : ℝ) * dist x y ^ (α : ℝ)) * Mf :=
        mul_le_mul (by simpa [Real.dist_eq] using a.holderWith.dist_le x y) (hf_pt x)
          (abs_nonneg _) (by positivity)
      linarith only [h1a]
    have h2 : |a y * (f x - f y)| ≤ Ma * ((Hf : ℝ) * dist x y ^ (α : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (ha_pt y) (by simpa [Real.dist_eq] using f.holderWith.dist_le x y)
        (abs_nonneg _) hMa_nn
    have h1' : Mf * ((Ha : ℝ) * dist x y ^ (α : ℝ)) = Mf * (Ha : ℝ) * dist x y ^ (α : ℝ) := by ring
    have h2' : Ma * ((Hf : ℝ) * dist x y ^ (α : ℝ)) = Ma * (Hf : ℝ) * dist x y ^ (α : ℝ) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, h1', h2'])
  have hraw := HolderSpace.norm_le_of_norm_le_of_holderWith (M := Ma * Mf)
    (mul_nonneg hMa_nn hMf_nn) (fun x ↦ by
      rw [mulHolderL_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ha_pt x) (hf_pt x) (abs_nonneg _) hMa_nn) hhol
  rw [hC_coe] at hraw
  have ha_mul : Mf * ‖a‖ = Mf * Ma + Mf * (Ha : ℝ) := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]; ring
  have hf_mul : Ma * ‖f‖ = Ma * Mf + Ma * (Hf : ℝ) := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]; ring
  have hprod_nn : 0 ≤ Ma * Mf := mul_nonneg hMa_nn hMf_nn
  linarith only [hraw, ha_mul, hf_mul, hprod_nn]

private lemma nnHolderNorm_valueL_scale_free {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
    (hα : (1 / 2 : ℝ≥0) ≤ 1) (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E F hab)
    {ε : ℝ} (hε : 0 < ε) :
    (nnHolderNorm (1 / 2 : ℝ≥0) (valueL u : slab (E := E) a b → F) : ℝ) ≤
      ‖spatialFDerivL u‖ * ε ^ (1 / 2 : ℝ) +
        ‖(timeDerivL u).toBoundedContinuousFunction‖ * ε ^ (3 / 2 : ℝ) +
        4 * ‖valueL u‖ * ε ^ (-(1 / 2 : ℝ)) := by
  have hx : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (fun z ↦ timeExtension hab.le u z t)
      (timeExtension hab.le (spatialFDerivL u) y t) y := fun t ht y ↦ by
    simpa [timeExtension_def, projIcc_of_mem hab.le ht] using u.hasSpatialFDerivAt ⟨t, ht⟩ y
  have ht : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (timeExtension hab.le u y)
      (timeExtension hab.le (timeDerivL u) y t) (Icc a b) t := fun y t ht ↦ by
    simpa [timeExtension_def, projIcc_of_mem hab.le ht] using u.hasTimeDerivWithinAt y ⟨t, ht⟩
  have hS := spaceEHolderNorm_one_le_of_hasFDerivAt hx (C := ‖spatialFDerivL u‖₊) fun y t _ ↦ by
    rw [timeExtension_def, coe_nnNorm]; exact (spatialFDerivL u).norm_coe_le_norm _
  have hT := timeEHolderNorm_one_le_of_hasDerivWithinAt ht
    (C := ‖(timeDerivL u).toBoundedContinuousFunction‖₊) fun y t _ ↦ by
      simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply, coe_nnNorm]
        using (timeDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _
  rw [timeExtension_space_slabTime] at hS hT
  lift ε to ℝ≥0 using hε.le
  have hε0 : (0 : ℝ≥0) < ε := NNReal.coe_pos.1 hε
  have hquarter_le1 : (1 / 2 : ℝ≥0) / 2 ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le hS hT
    (D := 2 * ‖valueL u‖₊) (fun p q ↦ by simpa using (valueL u).dist_le_two_norm p q)
    hα hquarter_le1 hε0 (pow_pos hε0 2)
  rw [← (memHolder_valueL hα u).coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at h
  push_cast at h
  have hsq : ∀ r : ℝ, ((ε : ℝ) ^ 2) ^ r = (ε : ℝ) ^ (2 * r) := fun r ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg ε)]; norm_num
  have e1 : (ε : ℝ) ^ ((1 : ℝ) - 1 / 2) = (ε : ℝ) ^ (1 / 2 : ℝ) := by congr 1; norm_num
  have e3 : ((ε : ℝ) ^ 2) ^ ((1 : ℝ) - 1 / 2 / 2) = (ε : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hsq]; congr 1; norm_num
  have e4 : ((ε : ℝ) ^ 2) ^ (-((1 : ℝ) / 2 / 2)) = (ε : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hsq]; congr 1; norm_num
  rw [e1, e3, e4] at h
  linarith only [h]

private lemma mul_self_rpow_eq {x r : ℝ} (hx : 0 < x) : x * x ^ r = x ^ (1 + r) := by
  have h := (Real.rpow_add hx 1 r).symm
  rwa [Real.rpow_one] at h

private lemma rpow_mul_self_eq {x r : ℝ} (hx : 0 < x) : x ^ r * x = x ^ (r + 1) := by
  have h := (Real.rpow_add hx r 1).symm
  rwa [Real.rpow_one] at h

/-- **Slab-length-free `(1 + ‖u‖) ^ (1 / 4)` interpolation bound** for `valueHolderL (1 / 2) u`
under a uniform `L^∞` bound `‖valueL u‖ ≤ B₀`. -/
theorem norm_valueHolderL_le_rpow_quarter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E F hab) {B₀ : ℝ} (hB₀ : ‖valueL u‖ ≤ B₀) :
    ‖valueHolderL (by norm_num) u‖ ≤ (2 + 7 * B₀) * (1 + ‖u‖) ^ (1 / 4 : ℝ) := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg _).trans hB₀
  set S : ℝ := 1 + ‖u‖
  have hS_pos : 0 < S := by dsimp [S]; linarith [norm_nonneg u]
  have hS_ge1 : 1 ≤ S := by dsimp [S]; linarith [norm_nonneg u]
  set ε : ℝ := S ^ (-(1 / 2 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hS_pos _
  have hsemi := nnHolderNorm_valueL_scale_free hα u hε_pos
  have hDx := u.norm_spatialFDerivL_le hε_pos
  have hM₂ : ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ ≤ S := by
    have h1 : ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ ≤
        ‖spatialSecondFDerivL u‖ := by
      rw [HolderSpace.norm_def]; exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    have h2 := norm_spatialSecondFDerivL_add_norm_timeDerivL_le u
    have h3 := norm_nonneg (timeDerivL u)
    dsimp [S]; linarith only [h1, h2, h3]
  have hMₜ : ‖(timeDerivL u).toBoundedContinuousFunction‖ ≤ S := by
    have h1 : ‖(timeDerivL u).toBoundedContinuousFunction‖ ≤ ‖timeDerivL u‖ := by
      rw [HolderSpace.norm_def]; exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    have h2 := norm_timeDerivL_le u
    dsimp [S]; linarith only [h1, h2]
  have hp_32 : ε ^ (3 / 2 : ℝ) = S ^ (-(3 / 4 : ℝ)) := by
    dsimp only [ε]; rw [← Real.rpow_mul hS_pos.le]; congr 1; norm_num
  have hp_neg : ε ^ (-(1 / 2 : ℝ)) = S ^ (1 / 4 : ℝ) := by
    dsimp only [ε]; rw [← Real.rpow_mul hS_pos.le]; congr 1; norm_num
  have hS_prod1 : S * S ^ (-(3 / 4 : ℝ)) = S ^ (1 / 4 : ℝ) := by
    rw [mul_self_rpow_eq hS_pos]; congr 1; norm_num
  have hDx_mul : ‖spatialFDerivL u‖ * ε ^ (1 / 2 : ℝ) ≤
      (2 * B₀ + 1) * S ^ (1 / 4 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hDx (Real.rpow_nonneg hε_pos.le (1 / 2 : ℝ))
    have hrew : (2 * ‖valueL u‖ / ε +
        ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ε) * ε ^ (1 / 2 : ℝ) =
        2 * ‖valueL u‖ * (ε⁻¹ * ε ^ (1 / 2 : ℝ)) +
          ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * (ε * ε ^ (1 / 2 : ℝ)) := by
      field_simp
    have he_inv : ε⁻¹ * ε ^ (1 / 2 : ℝ) = S ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε_pos,
        show (-1 : ℝ) + 1 / 2 = -(1 / 2) by norm_num, hp_neg]
    have he_pos : ε * ε ^ (1 / 2 : ℝ) = S ^ (-(3 / 4 : ℝ)) := by
      rw [mul_self_rpow_eq hε_pos, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hp_32]
    rw [hrew, he_inv, he_pos] at hm
    have hb1 : 2 * ‖valueL u‖ * S ^ (1 / 4 : ℝ) ≤ 2 * B₀ * S ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hB₀]) (by positivity)
    have hb2 : ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * S ^ (-(3 / 4 : ℝ)) ≤
        S ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_right hM₂ (by positivity)).trans_eq hS_prod1
    linarith only [hm, hb1, hb2]
  have hDt_mul : ‖(timeDerivL u).toBoundedContinuousFunction‖ * ε ^ (3 / 2 : ℝ) ≤
      S ^ (1 / 4 : ℝ) := by
    rw [hp_32]
    exact (mul_le_mul_of_nonneg_right hMₜ (by positivity)).trans_eq hS_prod1
  have hval_mul : 4 * ‖valueL u‖ * ε ^ (-(1 / 2 : ℝ)) ≤ 4 * B₀ * S ^ (1 / 4 : ℝ) := by
    rw [hp_neg]
    exact mul_le_mul_of_nonneg_right (by linarith only [hB₀]) (by positivity)
  have hB₀_q : ‖valueL u‖ ≤ B₀ * S ^ (1 / 4 : ℝ) :=
    hB₀.trans (le_mul_of_one_le_right hB₀_nn (Real.one_le_rpow hS_ge1 (by norm_num)))
  rw [HolderSpace.norm_def, toBoundedContinuousFunction_valueHolderL]
  linarith only [hsemi, hDx_mul, hDt_mul, hval_mul, hB₀_q]

private lemma norm_spatialFDerivL_sublinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E F hab)
    {B₀ R : ℝ} (hR_pos : 0 < R)
    (hw_val : ‖valueL w‖ ≤ B₀) (hw_norm : ‖w‖ ≤ R) :
    ‖spatialFDerivL w‖ ≤ (1 + 2 * B₀) * R ^ (1 / 2 : ℝ) := by
  set ε : ℝ := R ^ (-(1 / 2 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hR_pos _
  have hDx := w.norm_spatialFDerivL_le hε_pos
  have hM₂ : ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ ≤ R := by
    have h1 : ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ ≤
        ‖spatialSecondFDerivL w‖ := by
      rw [HolderSpace.norm_def]; exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    have h2 := norm_spatialSecondFDerivL_add_norm_timeDerivL_le w
    have h3 := norm_nonneg (timeDerivL w)
    linarith only [h1, h2, h3, hw_norm]
  have hdiv : 2 * ‖valueL w‖ / ε ≤ 2 * B₀ * R ^ (1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, show ε⁻¹ = R ^ (1 / 2 : ℝ) by
      dsimp only [ε]; rw [← Real.rpow_neg hR_pos.le, neg_neg]]
    exact mul_le_mul_of_nonneg_right (by linarith only [hw_val]) (by positivity)
  have hmul : ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ * ε ≤ R ^ (1 / 2 : ℝ) := by
    calc ‖(spatialSecondFDerivL w).toBoundedContinuousFunction‖ * ε
        ≤ R * R ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hM₂ hε_pos.le
      _ = R ^ (1 / 2 : ℝ) := by rw [mul_self_rpow_eq hR_pos]; congr 1; norm_num
  linarith only [hDx, hdiv, hmul]

private lemma norm_partialDerivHolderL_bcf_le {n : ℕ} {a b : ℝ} {hab : a < b}
    (hα : (1 / 2 : ℝ≥0) ≤ 1) (i : Fin n)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖(partialDerivHolderL hα i w).toBoundedContinuousFunction‖ ≤
      ‖spatialFDerivL w‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_
  rw [HolderSpace.toBoundedContinuousFunction_apply, partialDerivHolderL_apply]
  have h1 := (spatialFDerivL w p).le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have hns : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [← EuclideanSpace.basisFun_apply (Fin n) ℝ i]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  rw [hns, mul_one] at h1
  exact h1.trans ((spatialFDerivL w).norm_coe_le_norm p)

private lemma norm_compC2Holder_bcf_le {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {α : ℝ≥0} {H : V → ℝ} (hH : ContDiff ℝ 2 H) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ k ≤ 2, ∀ z : V, ‖iteratedFDeriv ℝ k H z‖ ≤ K) (w : HolderSpace α X V) :
    ‖(compC2Holder hH hK_nn hK w).toBoundedContinuousFunction‖ ≤ K :=
  (BoundedContinuousFunction.norm_le hK_nn).mpr fun x ↦ by
    simpa [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using
      (c2_lip_and_second_diff hH hK_nn hK).1 (w x)

private lemma clampedUForcing_eq_expanded {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B_u η B_v K : ℝ}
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
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    let uH := valueHolderL hα u
    let vH := valueHolderL hα v
    let phiV := compC2Holder hPhi hK_nn hK_Phi vH
    let dphiV := compC2Holder hDPhi hK_nn hK_DPhi vH
    clampedUForcing hPhi hDPhi hF hK_nn hK_Phi hK_DPhi hK_F u v =
      -(mulHolderL phiV
          (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
            (partialDerivHolderL hα i v)) +
        mulHolderL (mulHolderL uH dphiV)
          (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
            (partialDerivHolderL hα i v)) +
        mulHolderL (mulHolderL uH phiV)
          (laplacianHolderL hα v)) +
      compC2Holder hF hK_nn hK_F (prodHolder uH vH) := by
  intro hα uH vH phiV dphiV
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  let eB := EuclideanSpace.basisFun (Fin n) ℝ
  have hinner : ∀ w₁ w₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab,
      inner ℝ (gradient (fun z ↦ w₁ (slabMk z t)) x) (gradient (fun z ↦ w₂ (slabMk z t)) x) =
        ∑ i : Fin n, partialDerivHolderL hα i w₁ (slabMk x t) *
          partialDerivHolderL hα i w₂ (slabMk x t) := fun w₁ w₂ ↦ by
    rw [← eB.sum_inner_mul_inner (gradient (fun z ↦ w₁ (slabMk z t)) x)
      (gradient (fun z ↦ w₂ (slabMk z t)) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : eB i = EuclideanSpace.single i (1 : ℝ) := EuclideanSpace.basisFun_apply (Fin n) ℝ i
    rw [he, inner_gradient_left, ← real_inner_comm (EuclideanSpace.single i (1 : ℝ)),
      inner_gradient_left, w₁.fderiv_eq t x, w₂.fderiv_eq t x,
      ← partialDerivHolderL_apply hα, ← partialDerivHolderL_apply hα]
  rw [clampedUForcing_apply hPhi3 hPhi hDPhi hF hK_nn hK_Phi hK_DPhi hK_F u v (slabMk x t)]
  rw [space_slabMk, slabTime_slabMk,
    divVec_chemotaxis_flux (hPhi3.of_le (by norm_num))
      ((u.contDiff_spatialSlice t).of_le one_le_two) (v.contDiff_spatialSlice t) x,
    hinner u v, ← real_inner_self_eq_norm_sq, hinner v v,
    laplacian_spatialSlice_eq_laplacianHolderL v t x]
  have hp_phi : phiV (slabMk x t) = clampPhi Φ η B_v (v (slabMk x t)) := by
    dsimp only [phiV, vH]; rw [compC2Holder_apply, valueHolderL_apply]
  have hp_dphi : dphiV (slabMk x t) = deriv (clampPhi Φ η B_v) (v (slabMk x t)) := by
    dsimp only [dphiV, vH]; rw [compC2Holder_apply, valueHolderL_apply]
  have hp_u : uH (slabMk x t) = u (slabMk x t) := by
    dsimp only [uH]; rw [valueHolderL_apply]
  have hp_F : compC2Holder hF hK_nn hK_F (prodHolder uH vH) (slabMk x t) =
      clampF f B_u η B_v (u (slabMk x t)) (v (slabMk x t)) := by
    dsimp only [uH, vH]; rw [compC2Holder_apply, prodHolder_apply,
      valueHolderL_apply, valueHolderL_apply]; rfl
  rw [HolderSpace.add_apply, HolderSpace.neg_apply, HolderSpace.add_apply, HolderSpace.add_apply,
    mulHolderL_apply, mulHolderL_apply, mulHolderL_apply,
    mulHolderL_apply, mulHolderL_apply,
    HolderSpace.sum_apply, HolderSpace.sum_apply, hp_phi, hp_dphi, hp_u, hp_F]
  have hsum1 : (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v) (slabMk x t)) =
      ∑ i : Fin n, partialDerivHolderL hα i u (slabMk x t) *
        partialDerivHolderL hα i v (slabMk x t) :=
    Finset.sum_congr rfl fun i _ ↦ mulHolderL_apply _ _ _
  have hsum2 : (∑ i : Fin n, mulHolderL (partialDerivHolderL hα i v)
        (partialDerivHolderL hα i v) (slabMk x t)) =
      ∑ i : Fin n, partialDerivHolderL hα i v (slabMk x t) *
        partialDerivHolderL hα i v (slabMk x t) :=
    Finset.sum_congr rfl fun i _ ↦ mulHolderL_apply _ _ _
  rw [hsum1, hsum2]

private lemma lower_sublinear_bounds {n : ℕ} {a b : ℝ} {hab : a < b}
    (hα : (1 / 2 : ℝ≥0) ≤ 1)
    (u v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    {B₀ A S : ℝ} (hB₀_nn : 0 ≤ B₀) (hA_ge1 : 1 ≤ A) (hu_S : 1 + ‖u‖ ≤ S)
    (hu_val : ‖valueL u‖ ≤ B₀) (hv_val : ‖valueL v‖ ≤ B₀)
    (hv_norm : ‖v‖ ≤ A * S ^ (1 / 4 : ℝ)) :
    ‖valueHolderL hα u‖ ≤ 7 * (1 + B₀) * S ^ (1 / 4 : ℝ) ∧
    ‖valueHolderL hα v‖ ≤ 24 * A * S ^ (1 / 4 : ℝ) ∧
    ‖spatialFDerivHolderL hα u‖ ≤ 17 * (1 + B₀) * S ^ (3 / 4 : ℝ) ∧
    ‖spatialFDerivHolderL hα v‖ ≤ 24 * A * S ^ (1 / 4 : ℝ) ∧
    ‖spatialFDerivL u‖ ≤ 2 * (1 + B₀) * S ^ (1 / 2 : ℝ) ∧
    ‖spatialFDerivL v‖ ≤ 2 * (1 + B₀) * A * S ^ (1 / 8 : ℝ) := by
  have hS_ge1 : 1 ≤ S := (by linarith [norm_nonneg u] : 1 ≤ 1 + ‖u‖).trans hu_S
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hu1_pos : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  set B₁ : ℝ := 1 + B₀
  have hu_q : (1 + ‖u‖) ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hu1_pos.le hu_S (by norm_num)
  have huH_n : ‖valueHolderL hα u‖ ≤ 7 * B₁ * S ^ (1 / 4 : ℝ) :=
    (norm_valueHolderL_le_rpow_quarter u hu_val).trans
      (mul_le_mul (by dsimp [B₁]; linarith only [hB₀_nn]) hu_q (by positivity) (by positivity))
  have hvH_n : ‖valueHolderL hα v‖ ≤ 24 * A * S ^ (1 / 4 : ℝ) :=
    (norm_valueHolderL_le_mul hα v).trans (by linarith only [hv_norm])
  have huDxH_n : ‖spatialFDerivHolderL hα u‖ ≤ 17 * B₁ * S ^ (3 / 4 : ℝ) := by
    set ε := S ^ (-(1 / 2 : ℝ))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hS_pos _
    have hε_le1 : ε ≤ 1 := by
      dsimp only [ε]; rw [Real.rpow_neg hS_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hS_ge1 (by norm_num))
    have hint := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα u hε_pos hε_le1
    have hp1 : ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = S ^ (-(1 / 4 : ℝ)) := by
      dsimp only [ε]; rw [← Real.rpow_mul hS_pos.le]; congr 1; norm_num
    have hp2 : ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) = S ^ (3 / 4 : ℝ) := by
      dsimp only [ε]; rw [← Real.rpow_mul hS_pos.le]; congr 1; norm_num
    have hS1 : S ^ (-(1 / 4 : ℝ)) * ‖u‖ ≤ S ^ (3 / 4 : ℝ) := by
      have hu_le : ‖u‖ ≤ S := by linarith only [hu_S]
      refine (mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq ?_
      rw [rpow_mul_self_eq hS_pos]; congr 1; norm_num
    rw [hp1, hp2] at hint
    have hb2 : 17 * S ^ (3 / 4 : ℝ) * ‖valueL u‖ ≤ 17 * B₀ * S ^ (3 / 4 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hu_val (by positivity : 0 ≤ 17 * S ^ (3 / 4 : ℝ))
      linarith only [hm]
    have hb1 : 7 * S ^ (-(1 / 4 : ℝ)) * ‖u‖ ≤ 7 * S ^ (3 / 4 : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS1 (by norm_num)
    have hnn := norm_nonneg (valueHolderL hα u)
    have h7_17 : 7 * S ^ (3 / 4 : ℝ) + 17 * B₀ * S ^ (3 / 4 : ℝ) ≤
        17 * B₁ * S ^ (3 / 4 : ℝ) := by
      have hpos : 0 < S ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hS_pos _
      dsimp only [B₁]; nlinarith only [hpos]
    linarith only [hint, hb1, hb2, hnn, h7_17]
  have hvDxH_n : ‖spatialFDerivHolderL hα v‖ ≤ 24 * A * S ^ (1 / 4 : ℝ) :=
    (norm_spatialFDerivHolderL_le_mul hα v).trans (by linarith only [hv_norm])
  have huDx_sup : ‖spatialFDerivL u‖ ≤ 2 * B₁ * S ^ (1 / 2 : ℝ) :=
    (norm_spatialFDerivL_sublinear u hS_pos hu_val (by linarith only [hu_S])).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B₁]; linarith) (by positivity))
  have hvDx_sup : ‖spatialFDerivL v‖ ≤ 2 * B₁ * A * S ^ (1 / 8 : ℝ) := by
    have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
    have hvR_pos : 0 < A * S ^ (1 / 4 : ℝ) := by positivity
    have h1 := norm_spatialFDerivL_sublinear v hvR_pos hv_val hv_norm
    rw [Real.mul_rpow hA_pos.le (by positivity), ← Real.rpow_mul hS_pos.le,
      show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num] at h1
    have hAsq : A ^ (1 / 2 : ℝ) ≤ A := by
      conv_rhs => rw [← Real.rpow_one A]
      exact Real.rpow_le_rpow_of_exponent_le hA_ge1 (by norm_num)
    have hm : (1 + 2 * B₀) * (A ^ (1 / 2 : ℝ) * S ^ (1 / 8 : ℝ)) ≤
        2 * B₁ * (A * S ^ (1 / 8 : ℝ)) :=
      mul_le_mul (by dsimp [B₁]; linarith : 1 + 2 * B₀ ≤ 2 * B₁)
        (mul_le_mul_of_nonneg_right hAsq (Real.rpow_nonneg hS_pos.le _))
        (mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hS_pos.le _))
        (by dsimp [B₁]; positivity)
    exact h1.trans (hm.trans_eq (by ring))
  exact ⟨huH_n, hvH_n, huDxH_n, hvDxH_n, huDx_sup, hvDx_sup⟩

/-- **Sublinear `S ^ (7 / 8)` bound on `clampedUForcing u v`**: when `1 + ‖u‖ ≤ S`,
`‖valueL u‖ ≤ B₀`, `‖valueL v‖ ≤ B₀`, and `‖v‖ ≤ A * S ^ (1 / 4)` (`1 ≤ A`), the full
`HolderSpace (1 / 2)` norm of `clampedUForcing u v` grows at most like `A ^ 3 * S ^ (7 / 8)` with
constants independent of the slab `[a, b]`. -/
theorem norm_clampedUForcing_sublinear_le {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B_u η B_v K : ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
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
    {B₀ A S : ℝ} (hB₀_nn : 0 ≤ B₀) (hA_ge1 : 1 ≤ A) (hu_S : 1 + ‖u‖ ≤ S)
    (hu_val : ‖valueL u‖ ≤ B₀) (hv_val : ‖valueL v‖ ≤ B₀)
    (hv_norm : ‖v‖ ≤ A * S ^ (1 / 4 : ℝ)) :
    ‖clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u v‖ ≤
      30000 * K * (1 + K) * ((n : ℝ) + 1) * (1 + B₀) ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hS_ge1 : 1 ≤ S := (by linarith [norm_nonneg u] : 1 ≤ 1 + ‖u‖).trans hu_S
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  set B₁ : ℝ := 1 + B₀
  have hB₁_ge1 : 1 ≤ B₁ := by dsimp [B₁]; linarith
  have hA2 : A ≤ A ^ 2 := by nlinarith only [hA_ge1]
  have hA3 : A ^ 2 ≤ A ^ 3 := by nlinarith only [hA_ge1, hA2]
  have hA13 : A ≤ A ^ 3 := hA2.trans hA3
  obtain ⟨huH_raw, hvH_raw, huDxH_n, hvDxH_n, huDx_sup, hvDx_sup⟩ :=
    lower_sublinear_bounds hα u v hB₀_nn hA_ge1 hu_S hu_val hv_val hv_norm
  obtain ⟨uH, huH_def⟩ : ∃ x, x = valueHolderL hα u := ⟨_, rfl⟩
  obtain ⟨vH, hvH_def⟩ : ∃ x, x = valueHolderL hα v := ⟨_, rfl⟩
  obtain ⟨phiV, hphi_def⟩ : ∃ x, x = compC2Holder hPhi hK_pos.le hK_Phi vH := ⟨_, rfl⟩
  obtain ⟨dphiV, hdphi_def⟩ : ∃ x, x = compC2Holder hDPhi hK_pos.le hK_DPhi vH := ⟨_, rfl⟩
  have huH_n : ‖uH‖ ≤ 7 * B₁ * S ^ (1 / 4 : ℝ) := by
    rw [congrArg Norm.norm huH_def]; exact huH_raw
  have hvH_n : ‖vH‖ ≤ 24 * A * S ^ (1 / 4 : ℝ) := by
    rw [congrArg Norm.norm hvH_def]; exact hvH_raw
  have hAS1 : 1 ≤ A * S ^ (1 / 4 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hA_ge1 (Real.one_le_rpow hS_ge1 (by norm_num))
  have h1vH : 1 + ‖vH‖ ≤ 25 * A * S ^ (1 / 4 : ℝ) := by linarith only [hvH_n, hAS1]
  have hB1_sq : B₁ ≤ B₁ ^ 2 := by nlinarith only [hB₁_ge1]
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  have hphi_n : ‖phiV‖ ≤ 25 * K * A * S ^ (1 / 4 : ℝ) := by
    rw [congrArg Norm.norm hphi_def]
    have hm := mul_le_mul_of_nonneg_left h1vH hK_pos.le
    exact (norm_compC2Holder_le hPhi hK_pos.le hK_Phi vH).trans (hm.trans_eq (by ring))
  have hdphi_n : ‖dphiV‖ ≤ 25 * K * A * S ^ (1 / 4 : ℝ) := by
    rw [congrArg Norm.norm hdphi_def]
    have hm := mul_le_mul_of_nonneg_left h1vH hK_pos.le
    exact (norm_compC2Holder_le hDPhi hK_pos.le hK_DPhi vH).trans (hm.trans_eq (by ring))
  have hphi_bcf : ‖phiV.toBoundedContinuousFunction‖ ≤ K := by
    rw [congrArg HolderSpace.toBoundedContinuousFunction hphi_def]
    exact norm_compC2Holder_bcf_le hPhi hK_pos.le hK_Phi vH
  have hdphi_bcf : ‖dphiV.toBoundedContinuousFunction‖ ≤ K := by
    rw [congrArg HolderSpace.toBoundedContinuousFunction hdphi_def]
    exact norm_compC2Holder_bcf_le hDPhi hK_pos.le hK_DPhi vH
  have huH_bcf : ‖uH.toBoundedContinuousFunction‖ ≤ B₁ := by
    rw [congrArg HolderSpace.toBoundedContinuousFunction huH_def,
      toBoundedContinuousFunction_valueHolderL]
    dsimp [B₁]; linarith only [hu_val]
  obtain ⟨gradDot, hgdot_def⟩ : ∃ x, x = ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v) := ⟨_, rfl⟩
  obtain ⟨gradSq, hgsq_def⟩ : ∃ x, x = ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i v)
        (partialDerivHolderL hα i v) := ⟨_, rfl⟩
  have hgdot_n : ‖gradDot‖ ≤ 82 * (n : ℝ) * B₁ ^ 2 * A * S ^ (7 / 8 : ℝ) := by
    rw [congrArg Norm.norm hgdot_def]
    have hterm : ∀ i : Fin n, ‖mulHolderL (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v)‖ ≤ 82 * B₁ ^ 2 * A * S ^ (7 / 8 : ℝ) := fun i ↦ by
      have h1 := norm_mulHolderL_le_bcf (partialDerivHolderL hα i u)
        (partialDerivHolderL hα i v)
      have ha1 := (norm_partialDerivHolderL_bcf_le hα i u).trans huDx_sup
      have hb1 := (norm_partialDerivHolderL_apply_le hα i v).trans hvDxH_n
      have ha2 := (norm_partialDerivHolderL_bcf_le hα i v).trans hvDx_sup
      have hb2 := (norm_partialDerivHolderL_apply_le hα i u).trans huDxH_n
      have hm1 : ‖(partialDerivHolderL hα i u).toBoundedContinuousFunction‖ *
          ‖partialDerivHolderL hα i v‖ ≤ 48 * B₁ ^ 2 * A * S ^ (7 / 8 : ℝ) := by
        have hp : (2 * B₁ * S ^ (1 / 2 : ℝ)) * (24 * A * S ^ (1 / 4 : ℝ)) =
            48 * B₁ * A * S ^ (3 / 4 : ℝ) := by
          rw [show (2 * B₁ * S ^ (1 / 2 : ℝ)) * (24 * A * S ^ (1 / 4 : ℝ)) =
            48 * B₁ * A * (S ^ (1 / 2 : ℝ) * S ^ (1 / 4 : ℝ)) by ring,
            ← Real.rpow_add hS_pos]; congr 1; norm_num
        have hle := (mul_le_mul ha1 hb1 (norm_nonneg _) (by positivity)).trans_eq hp
        have hcoef : 48 * B₁ * A ≤ 48 * B₁ ^ 2 * A := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB1_sq (by norm_num : (0 : ℝ) ≤ 48)) hA_pos.le
          linarith only [this]
        exact hle.trans (mul_le_mul hcoef
          (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)) (by positivity) (by positivity))
      have hm2 : ‖(partialDerivHolderL hα i v).toBoundedContinuousFunction‖ *
          ‖partialDerivHolderL hα i u‖ ≤ 34 * B₁ ^ 2 * A * S ^ (7 / 8 : ℝ) := by
        have hp : (2 * B₁ * A * S ^ (1 / 8 : ℝ)) * (17 * B₁ * S ^ (3 / 4 : ℝ)) =
            34 * B₁ ^ 2 * A * S ^ (7 / 8 : ℝ) := by
          rw [show (2 * B₁ * A * S ^ (1 / 8 : ℝ)) * (17 * B₁ * S ^ (3 / 4 : ℝ)) =
            34 * B₁ ^ 2 * A * (S ^ (1 / 8 : ℝ) * S ^ (3 / 4 : ℝ)) by ring,
            ← Real.rpow_add hS_pos]; congr 1; norm_num
        exact (mul_le_mul ha2 hb2 (norm_nonneg _) (by positivity)).trans_eq hp
      linarith only [h1, hm1, hm2]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hgdot_bcf : ‖gradDot.toBoundedContinuousFunction‖ ≤
      4 * (n : ℝ) * B₁ ^ 2 * A * S ^ (5 / 8 : ℝ) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, congrArg (fun g ↦ g p) hgdot_def,
      HolderSpace.sum_apply]
    have hterm : ∀ i : Fin n,
        ‖mulHolderL (partialDerivHolderL hα i u)
          (partialDerivHolderL hα i v) p‖ ≤
          4 * B₁ ^ 2 * A * S ^ (5 / 8 : ℝ) := fun i ↦ by
      rw [mulHolderL_apply, norm_mul]
      have hi_u : ‖partialDerivHolderL hα i u p‖ ≤ 2 * B₁ * S ^ (1 / 2 : ℝ) := by
        rw [← HolderSpace.toBoundedContinuousFunction_apply]
        exact ((partialDerivHolderL hα i u).toBoundedContinuousFunction.norm_coe_le_norm
          p).trans ((norm_partialDerivHolderL_bcf_le hα i u).trans huDx_sup)
      have hi_v : ‖partialDerivHolderL hα i v p‖ ≤ 2 * B₁ * A * S ^ (1 / 8 : ℝ) := by
        rw [← HolderSpace.toBoundedContinuousFunction_apply]
        exact ((partialDerivHolderL hα i v).toBoundedContinuousFunction.norm_coe_le_norm
          p).trans ((norm_partialDerivHolderL_bcf_le hα i v).trans hvDx_sup)
      refine (mul_le_mul hi_u hi_v (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show (2 * B₁ * S ^ (1 / 2 : ℝ)) * (2 * B₁ * A * S ^ (1 / 8 : ℝ)) =
        4 * B₁ ^ 2 * A * (S ^ (1 / 2 : ℝ) * S ^ (1 / 8 : ℝ)) by ring, ← Real.rpow_add hS_pos]
      congr 1; norm_num
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hT1 : ‖mulHolderL phiV gradDot‖ ≤
      182 * K * (n : ℝ) * B₁ ^ 2 * A ^ 2 * S ^ (7 / 8 : ℝ) := by
    have h1 := norm_mulHolderL_le_bcf phiV gradDot
    have hm1 := mul_le_mul hphi_bcf hgdot_n (norm_nonneg _) hK_pos.le
    have hm2 : ‖gradDot.toBoundedContinuousFunction‖ * ‖phiV‖ ≤
        100 * K * (n : ℝ) * B₁ ^ 2 * A ^ 2 * S ^ (7 / 8 : ℝ) :=
      (mul_le_mul hgdot_bcf hphi_n (norm_nonneg _) (by positivity)).trans_eq (by
        rw [show (4 * (n : ℝ) * B₁ ^ 2 * A * S ^ (5 / 8 : ℝ)) * (25 * K * A * S ^ (1 / 4 : ℝ)) =
          100 * K * (n : ℝ) * B₁ ^ 2 * A ^ 2 * (S ^ (5 / 8 : ℝ) * S ^ (1 / 4 : ℝ)) by ring,
          ← Real.rpow_add hS_pos]; congr 1; norm_num)
    have hm1' : K * (82 * (n : ℝ) * B₁ ^ 2 * A * S ^ (7 / 8 : ℝ)) ≤
        82 * K * (n : ℝ) * B₁ ^ 2 * A ^ 2 * S ^ (7 / 8 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA2
        (by positivity : 0 ≤ 82 * K * (n : ℝ) * B₁ ^ 2 * S ^ (7 / 8 : ℝ))
      linarith only [this]
    linarith only [h1, hm1, hm1', hm2]
  have h_udphi : ‖mulHolderL uH dphiV‖ ≤ 32 * K * B₁ * A * S ^ (1 / 4 : ℝ) := by
    have h1 := norm_mulHolderL_le_bcf uH dphiV
    have hm1 := mul_le_mul huH_bcf hdphi_n (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul hdphi_bcf huH_n (norm_nonneg _) hK_pos.le
    have hA_mul : K * (7 * B₁ * S ^ (1 / 4 : ℝ)) ≤ 7 * K * B₁ * A * S ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA_ge1
        (by positivity : 0 ≤ 7 * K * B₁ * S ^ (1 / 4 : ℝ))
      linarith only [this]
    linarith only [h1, hm1, hm2, hA_mul]
  have h_uphi : ‖mulHolderL uH phiV‖ ≤ 32 * K * B₁ * A * S ^ (1 / 4 : ℝ) := by
    have h1 := norm_mulHolderL_le_bcf uH phiV
    have hm1 := mul_le_mul huH_bcf hphi_n (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul hphi_bcf huH_n (norm_nonneg _) hK_pos.le
    have hA_mul : K * (7 * B₁ * S ^ (1 / 4 : ℝ)) ≤ 7 * K * B₁ * A * S ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA_ge1
        (by positivity : 0 ≤ 7 * K * B₁ * S ^ (1 / 4 : ℝ))
      linarith only [this]
    linarith only [h1, hm1, hm2, hA_mul]
  have hgsq_n : ‖gradSq‖ ≤ 576 * (n : ℝ) * A ^ 2 * S ^ (1 / 2 : ℝ) := by
    rw [congrArg Norm.norm hgsq_def]
    have hterm : ∀ i : Fin n,
        ‖mulHolderL (partialDerivHolderL hα i v)
          (partialDerivHolderL hα i v)‖ ≤
          576 * A ^ 2 * S ^ (1 / 2 : ℝ) := fun i ↦ by
      have hi := (norm_partialDerivHolderL_apply_le hα i v).trans hvDxH_n
      refine ((norm_mulHolderL_apply_le _ _).trans
        (mul_le_mul hi hi (norm_nonneg _) (by positivity))).trans_eq ?_
      rw [show (24 * A * S ^ (1 / 4 : ℝ)) * (24 * A * S ^ (1 / 4 : ℝ)) =
        576 * A ^ 2 * (S ^ (1 / 4 : ℝ) * S ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hS_pos]
      congr 1; norm_num
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hT2 : ‖mulHolderL (mulHolderL uH dphiV) gradSq‖ ≤
      18432 * K * (n : ℝ) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by
    have hp : ‖mulHolderL (mulHolderL uH dphiV) gradSq‖ ≤
        18432 * K * (n : ℝ) * B₁ * A ^ 3 * S ^ (3 / 4 : ℝ) :=
      ((norm_mulHolderL_apply_le _ _).trans
        (mul_le_mul h_udphi hgsq_n (norm_nonneg _) (by positivity))).trans_eq (by
          rw [show (32 * K * B₁ * A * S ^ (1 / 4 : ℝ)) *
              (576 * (n : ℝ) * A ^ 2 * S ^ (1 / 2 : ℝ)) =
            18432 * K * (n : ℝ) * B₁ * A ^ 3 * (S ^ (1 / 4 : ℝ) * S ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hS_pos]; congr 1; norm_num)
    have hcoef : 18432 * K * (n : ℝ) * B₁ * A ^ 3 ≤
        18432 * K * (n : ℝ) * B₁ ^ 2 * A ^ 3 := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB1_sq (by positivity : 0 ≤ 18432 * K * (n : ℝ)))
        (by positivity : 0 ≤ A ^ 3)
      linarith only [this]
    exact hp.trans (mul_le_mul hcoef
      (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)) (by positivity) (by positivity))
  have hT3 : ‖mulHolderL (mulHolderL uH phiV)
      (laplacianHolderL hα v)‖ ≤
      32 * K * (n : ℝ) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by
    have hlap := (norm_laplacianHolderL_apply_le hα v).trans
      (mul_le_mul_of_nonneg_left hv_norm (Nat.cast_nonneg n))
    have hp : ‖mulHolderL (mulHolderL uH phiV)
        (laplacianHolderL hα v)‖ ≤
        32 * K * (n : ℝ) * B₁ * A ^ 2 * S ^ (1 / 2 : ℝ) :=
      ((norm_mulHolderL_apply_le _ _).trans
        (mul_le_mul h_uphi hlap (norm_nonneg _) (by positivity))).trans_eq (by
          rw [show (32 * K * B₁ * A * S ^ (1 / 4 : ℝ)) * ((n : ℝ) * (A * S ^ (1 / 4 : ℝ))) =
            32 * K * (n : ℝ) * B₁ * A ^ 2 * (S ^ (1 / 4 : ℝ) * S ^ (1 / 4 : ℝ)) by ring,
            ← Real.rpow_add hS_pos]; congr 1; norm_num)
    have hcoeff : 32 * K * (n : ℝ) * B₁ * A ^ 2 ≤ 32 * K * (n : ℝ) * B₁ ^ 2 * A ^ 3 := by
      have hBA : B₁ * A ^ 2 ≤ B₁ ^ 2 * A ^ 3 :=
        mul_le_mul hB1_sq hA3 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left hBA (by positivity : 0 ≤ 32 * K * (n : ℝ))
      linarith only [this]
    exact hp.trans (mul_le_mul hcoeff
      (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)) (by positivity) (by positivity))
  have hTF : ‖compC2Holder hF hK_pos.le hK_F (prodHolder uH vH)‖ ≤
      32 * K * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by
    have hp := (norm_prodHolder_le uH vH).trans (add_le_add huH_n hvH_n)
    have hsum : 1 + (7 * B₁ * S ^ (1 / 4 : ℝ) + 24 * A * S ^ (1 / 4 : ℝ)) ≤
        32 * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by
      have hs1 : (1 : ℝ) ≤ B₁ ^ 2 * A ^ 3 * S ^ (1 / 4 : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB₁_ge1) (one_le_pow₀ hA_ge1))
          (Real.one_le_rpow hS_ge1 (by norm_num))
      have hs2 : B₁ ≤ B₁ ^ 2 * A ^ 3 :=
        (mul_one B₁).symm.trans_le (mul_le_mul hB1_sq (one_le_pow₀ hA_ge1)
          zero_le_one (by positivity))
      have hs3 : A ≤ B₁ ^ 2 * A ^ 3 :=
        (one_mul A).symm.trans_le (mul_le_mul (one_le_pow₀ hB₁_ge1) hA13
          hA_pos.le (by positivity))
      have h_q : 1 + (7 * B₁ * S ^ (1 / 4 : ℝ) + 24 * A * S ^ (1 / 4 : ℝ)) ≤
          32 * B₁ ^ 2 * A ^ 3 * S ^ (1 / 4 : ℝ) := by
        have hm2 := mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ 7 * S ^ (1 / 4 : ℝ))
        have hm3 := mul_le_mul_of_nonneg_right hs3 (by positivity : 0 ≤ 24 * S ^ (1 / 4 : ℝ))
        linarith only [hs1, hm2, hm3]
      exact h_q.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hS_ge1 (by norm_num)) (by positivity))
    have hm := mul_le_mul_of_nonneg_left ((add_le_add le_rfl hp).trans hsum) hK_pos.le
    exact (norm_compC2Holder_le hF hK_pos.le hK_F _).trans (hm.trans_eq (by ring))
  have hexp := clampedUForcing_eq_expanded hPhi3 hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F u v
  dsimp only at hexp
  rw [← huH_def, ← hvH_def, ← hphi_def, ← hdphi_def, ← hgdot_def, ← hgsq_def] at hexp
  rw [congrArg Norm.norm hexp]
  have htri := (norm_add_le _ _).trans (add_le_add
    ((norm_neg _).trans_le ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3))) hTF)
  have hA2_3 : K * (n : ℝ) * B₁ ^ 2 * A ^ 2 * S ^ (7 / 8 : ℝ) ≤
      K * (n : ℝ) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hA3
      (by positivity : 0 ≤ K * (n : ℝ) * B₁ ^ 2 * S ^ (7 / 8 : ℝ))
    linarith only [this]
  have h_pos1 : 0 ≤ K * (n : ℝ) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by positivity
  have h_pos2 : 0 ≤ K * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by positivity
  have h_posK : 0 ≤ K ^ 2 * ((n : ℝ) + 1) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) := by positivity
  have hrhs_eq : 30000 * K * (1 + K) * ((n : ℝ) + 1) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ) =
      30000 * (K * (n : ℝ) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ)) +
        30000 * (K * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ)) +
        30000 * (K ^ 2 * ((n : ℝ) + 1) * B₁ ^ 2 * A ^ 3 * S ^ (7 / 8 : ℝ)) := by ring
  linarith only [htri, hA2_3, h_pos1, h_pos2, h_posK, hrhs_eq]

/-- Elementary Young absorption for exponent `7 / 8`: `Q * S ^ (7 / 8) ≤ (1 / 2) * S + (2 * Q) ^ 8`
for all `0 ≤ Q` and `0 < S`. -/
theorem rpow_seven_eighths_young {Q S : ℝ} (hQ : 0 ≤ Q) (hS : 0 < S) :
    Q * S ^ (7 / 8 : ℝ) ≤ (1 / 2) * S + (2 * Q) ^ 8 := by
  have hsplit : S ^ (1 / 8 : ℝ) * S ^ (7 / 8 : ℝ) = S := by
    rw [← Real.rpow_add hS, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one]
  by_cases hle : 2 * Q ≤ S ^ (1 / 8 : ℝ)
  · have hm := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hS.le (7 / 8 : ℝ))
    rw [hsplit] at hm
    have hpow_nn : 0 ≤ (2 * Q) ^ 8 := pow_nonneg (by positivity) 8
    linarith only [hm, hpow_nn]
  · have hlt : S ^ (1 / 8 : ℝ) ≤ 2 * Q := le_of_not_ge hle
    have hp7 : S ^ (7 / 8 : ℝ) ≤ (2 * Q) ^ 7 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hS.le (1 / 8 : ℝ)) hlt 7
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hS.le,
        show (1 / 8 : ℝ) * (7 : ℕ) = 7 / 8 by norm_num] at h1
    have hm := mul_le_mul_of_nonneg_left hp7 hQ
    have hle2 : Q * (2 * Q) ^ 7 ≤ (2 * Q) ^ 8 := by
      have : 0 ≤ Q * (2 * Q) ^ 7 := by positivity
      have heq : (2 * Q) ^ 8 = 2 * (Q * (2 * Q) ^ 7) := by ring
      linarith only [this, heq]
    linarith only [hm, hle2, hS]

end SublinearInterpolation

/-! ### Finite-horizon `[0, T]` continuation under domain `C⁰` bounds -/

section ClampedContinuation

local notation "ParC2" n:arg hab:arg =>
  ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab

local notation "Ck2" n:arg =>
  CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ

private lemma pde_u_glue_eq {dt₁ dt₂ d₁ lap₁ lap₂ div₁ div₂ f₁ f₂ : ℝ}
    (hp : dt₂ - d₁ * lap₂ = -div₂ + f₂) (hdt : dt₁ = dt₂) (hlap : lap₁ = lap₂)
    (hdiv : div₁ = div₂) (hf : f₁ = f₂) : dt₁ - d₁ * lap₁ = -div₁ + f₁ := by
  rw [hdt, hlap, hdiv, hf, hp]

private lemma pde_v_glue_eq {dt₁ dt₂ d₂ lap₁ lap₂ α v₁ v₂ g₁ g₂ : ℝ}
    (hp : dt₂ - d₂ * lap₂ + α * v₂ = g₂) (hdt : dt₁ = dt₂) (hlap : lap₁ = lap₂)
    (hv : v₁ = v₂) (hg : g₁ = g₂) : dt₁ - d₂ * lap₁ + α * v₁ = g₁ := by
  rw [hdt, hlap, hv, hg, hp]

private lemma restrictL_glue_right_aux {n : ℕ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParC2 n hab) (u₂ : ParC2 n hbc)
    (hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    restrictL hab.le le_rfl hbc (TauCeti.PDE.glueParabolicC2 hab hbc u₁ u₂ hval hdt) = u₂ := by
  ext p
  rw [restrictL_apply]
  have h1 : inclusion (slab_subset_slab hab.le le_rfl) p =
      slabMk (p : ParabolicSpaceTime _).space
        ⟨(slabTime p : ℝ), hab.le.trans (slabTime p).2.1, (slabTime p).2.2⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk])
      (by simp [time_slabMk, coe_slabTime]))
  rw [h1, TauCeti.PDE.glueParabolicC2_apply_right hab hbc u₁ u₂ hval hdt, slabMk_space_slabTime]

private lemma restrictL_glue_left_aux {n : ℕ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParC2 n hab) (u₂ : ParC2 n hbc)
    (hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    restrictL le_rfl hbc.le hab (TauCeti.PDE.glueParabolicC2 hab hbc u₁ u₂ hval hdt) = u₁ := by
  ext p
  rw [restrictL_apply]
  have h1 : inclusion (slab_subset_slab le_rfl hbc.le) p =
      slabMk (p : ParabolicSpaceTime _).space
        ⟨(slabTime p : ℝ), (slabTime p).2.1, (slabTime p).2.2.trans hbc.le⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk])
      (by simp [time_slabMk, coe_slabTime]))
  rw [h1, TauCeti.PDE.glueParabolicC2_apply_left hab hbc u₁ u₂ hval hdt, slabMk_space_slabTime]

private lemma timeDerivL_glue_left_aux {n : ℕ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParC2 n hab) (u₂ : ParC2 n hbc)
    (hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc a b) :
    timeDerivL (TauCeti.PDE.glueParabolicC2 hab hbc u₁ u₂ hval hdt)
        (slabMk x ⟨(t : ℝ), t.2.1, t.2.2.trans hbc.le⟩) =
      timeDerivL u₁ (slabMk x t) := by
  have hr := congrArg (fun w ↦ timeDerivL w (slabMk x t))
    (restrictL_glue_left_aux hab hbc u₁ u₂ hval hdt)
  rw [timeDerivL_restrictL] at hr
  have hincl : inclusion (slab_subset_slab le_rfl hbc.le) (slabMk x t) =
      slabMk x ⟨(t : ℝ), t.2.1, t.2.2.trans hbc.le⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [time_slabMk]))
  rwa [hincl] at hr

private lemma timeDerivL_glue_right_aux {n : ℕ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParC2 n hab) (u₂ : ParC2 n hbc)
    (hval : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc b c) :
    timeDerivL (TauCeti.PDE.glueParabolicC2 hab hbc u₁ u₂ hval hdt)
        (slabMk x ⟨(t : ℝ), hab.le.trans t.2.1, t.2.2⟩) =
      timeDerivL u₂ (slabMk x t) := by
  have hr := congrArg (fun w ↦ timeDerivL w (slabMk x t))
    (restrictL_glue_right_aux hab hbc u₁ u₂ hval hdt)
  rw [timeDerivL_restrictL] at hr
  have hincl : inclusion (slab_subset_slab hab.le le_rfl) (slabMk x t) =
      slabMk x ⟨(t : ℝ), hab.le.trans t.2.1, t.2.2⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [time_slabMk]))
  rwa [hincl] at hr

private lemma isClampedChemotaxisSlabSol_of_slice_witness {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d₁ d₂ α B_u η B_v : ℝ}
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ} {a b : ℝ} {hab : a < b}
    (U V : ParC2 n hab)
    (hwit : ∀ t : Icc a b, ∃ (a' b' : ℝ) (hab' : a' < b')
      (u' v' : ParC2 n hab') (t' : Icc a' b'),
      IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u' v' ∧
      ((fun z ↦ U (slabMk z t)) = fun z ↦ u' (slabMk z t')) ∧
      ((fun z ↦ V (slabMk z t)) = fun z ↦ v' (slabMk z t')) ∧
      (∀ x, timeDerivL U (slabMk x t) = timeDerivL u' (slabMk x t')) ∧
      (∀ x, timeDerivL V (slabMk x t) = timeDerivL v' (slabMk x t'))) :
    IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V := by
  refine ⟨fun p hp ↦ ?_, fun t y hy ν hν ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    obtain ⟨_, _, _, u', _, t', hsol, hfU, -, -, -⟩ := hwit t
    rw [congrFun hfU x]
    exact hsol.1 (slabMk x t') (by rw [space_slabMk]; exact hp)
  · obtain ⟨_, _, _, u', v', t', hsol, hfU, hfV, -, -⟩ := hwit t
    rw [hfU, hfV]; exact hsol.2.1 t' y hy ν hν
  · obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    rw [space_slabMk, slabTime_slabMk]
    obtain ⟨_, _, _, u', v', t', hsol, hfU, hfV, hdtU, -⟩ := hwit t
    have hflux : (fun y ↦ (U (slabMk y t) * clampPhi Φ η B_v (V (slabMk y t))) •
        gradient (fun z ↦ V (slabMk z t)) y) =
        fun y ↦ (u' (slabMk y t') * clampPhi Φ η B_v (v' (slabMk y t'))) •
          gradient (fun z ↦ v' (slabMk z t')) y := by
      funext y; rw [congrFun hfU y, congrFun hfV y, hfV]
    have hp' := hsol.2.2.1 (slabMk x t') (by rw [space_slabMk]; exact hp)
    rw [space_slabMk, slabTime_slabMk] at hp'
    exact pde_u_glue_eq hp' (hdtU x) (by rw [hfU])
      (congrArg (fun F ↦ TauCeti.PDE.divVec F x) hflux)
      (congrArg₂ (clampF f B_u η B_v) (congrFun hfU x) (congrFun hfV x))
  · obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    rw [space_slabMk, slabTime_slabMk]
    obtain ⟨_, _, _, u', v', t', hsol, hfU, hfV, -, hdtV⟩ := hwit t
    have hp' := hsol.2.2.2 (slabMk x t') (by rw [space_slabMk]; exact hp)
    rw [space_slabMk, slabTime_slabMk] at hp'
    exact pde_v_glue_eq hp' (hdtV x) (by rw [hfV]) (congrFun hfV x)
      (congrArg₂ (clampG g B_u η B_v) (congrFun hfU x) (congrFun hfV x))

private lemma isClampedChemotaxisSlabSol_glue {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d₁ d₂ α B_u η B_v : ℝ}
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ v₁ : ParC2 n hab) (u₂ v₂ : ParC2 n hbc)
    (hsol₁ : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u₁ v₁)
    (hsol₂ : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u₂ v₂)
    (hvalU : ∀ x, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdtU : ∀ x, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hvalV : ∀ x, v₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      v₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdtV : ∀ x, timeDerivL v₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL v₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g
      (TauCeti.PDE.glueParabolicC2 hab hbc u₁ u₂ hvalU hdtU)
      (TauCeti.PDE.glueParabolicC2 hab hbc v₁ v₂ hvalV hdtV) := by
  refine isClampedChemotaxisSlabSol_of_slice_witness _ _ fun t ↦ ?_
  by_cases ht : (t : ℝ) ≤ b
  · let t₁ : Icc a b := ⟨(t : ℝ), t.2.1, ht⟩
    exact ⟨a, b, hab, u₁, v₁, t₁, hsol₁,
      funext fun z ↦ TauCeti.PDE.glueParabolicC2_apply_left hab hbc u₁ u₂ hvalU hdtU z t₁,
      funext fun z ↦ TauCeti.PDE.glueParabolicC2_apply_left hab hbc v₁ v₂ hvalV hdtV z t₁,
      fun x ↦ timeDerivL_glue_left_aux hab hbc u₁ u₂ hvalU hdtU x t₁,
      fun x ↦ timeDerivL_glue_left_aux hab hbc v₁ v₂ hvalV hdtV x t₁⟩
  · let t₂ : Icc b c := ⟨(t : ℝ), le_of_not_ge ht, t.2.2⟩
    exact ⟨b, c, hbc, u₂, v₂, t₂, hsol₂,
      funext fun z ↦ TauCeti.PDE.glueParabolicC2_apply_right hab hbc u₁ u₂ hvalU hdtU z t₂,
      funext fun z ↦ TauCeti.PDE.glueParabolicC2_apply_right hab hbc v₁ v₂ hvalV hdtV z t₂,
      fun x ↦ timeDerivL_glue_right_aux hab hbc u₁ u₂ hvalU hdtU x t₂,
      fun x ↦ timeDerivL_glue_right_aux hab hbc v₁ v₂ hvalV hdtV x t₂⟩

/-- Restriction of a `IsClampedChemotaxisSlabSol` pair to a subslab `[a', b'] ⊆ [a, b]`. -/
theorem isClampedChemotaxisSlabSol_restrict {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d₁ d₂ α B_u η B_v : ℝ}
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ} {a b a' b' : ℝ} {hab : a < b}
    (ha : a ≤ a') (hb : b' ≤ b) (hab' : a' < b')
    (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V) :
    IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g
      (restrictL ha hb hab' U) (restrictL ha hb hab' V) := by
  have hincl : ∀ (z : EuclideanSpace ℝ (Fin n)) (t : Icc a' b'),
      inclusion (slab_subset_slab ha hb) (slabMk z t) =
        slabMk z ⟨(t : ℝ), ha.trans t.2.1, t.2.2.trans hb⟩ := fun z t ↦
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp))
  refine isClampedChemotaxisSlabSol_of_slice_witness _ _ fun t ↦
    ⟨a, b, hab, U, V, ⟨(t : ℝ), ha.trans t.2.1, t.2.2.trans hb⟩, hsol,
      funext fun z ↦ by rw [restrictL_apply, hincl],
      funext fun z ↦ by rw [restrictL_apply, hincl],
      fun x ↦ by rw [timeDerivL_restrictL, hincl],
      fun x ↦ by rw [timeDerivL_restrictL, hincl]⟩

private lemma divVec_congr_nhds {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (h : F =ᶠ[𝓝 y] G) :
    TauCeti.PDE.divVec F y = TauCeti.PDE.divVec G y := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ), h.fderiv_eq]

private lemma seam_grad_lap_eq_on_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {a b c : ℝ} {hab : a < b} {hbc : b < c}
    {tR : Icc a b} {tL : Icc b c}
    {w₁ : ParC2 n hab} {w₂ : ParC2 n hbc}
    (hw : ∀ z ∈ closure Ω, w₁ (slabMk z tR) = w₂ (slabMk z tL)) :
    (∀ z ∈ Ω, gradient (fun x ↦ w₁ (slabMk x tR)) z = gradient (fun x ↦ w₂ (slabMk x tL)) z) ∧
    (∀ y ∈ Ω, Δ (fun x ↦ w₁ (slabMk x tR)) y = Δ (fun x ↦ w₂ (slabMk x tL)) y) := by
  have hgr : ∀ z ∈ Ω, gradient (fun x ↦ w₁ (slabMk x tR)) z =
      gradient (fun x ↦ w₂ (slabMk x tL)) z := fun z hz ↦ by
    have hev : (fun x ↦ w₁ (slabMk x tR)) =ᶠ[𝓝 z] fun x ↦ w₂ (slabMk x tL) := by
      filter_upwards [hΩ_open.mem_nhds hz] with x hx; exact hw x (subset_closure hx)
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ z) = _
    rw [hev.fderiv_eq]; rfl
  refine ⟨hgr, fun y hy ↦ ?_⟩
  rw [← TauCeti.PDE.divVec_gradient_eq_laplacian (w₁.contDiff_spatialSlice tR).contDiffAt,
    ← TauCeti.PDE.divVec_gradient_eq_laplacian (w₂.contDiff_spatialSlice tL).contDiffAt]
  refine divVec_congr_nhds ?_
  filter_upwards [hΩ_open.mem_nhds hy] with z hz; exact hgr z hz

private lemma continuous_timeDerivL_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E ℝ hab) (t : Icc a b) :
    Continuous fun y : E ↦ timeDerivL w (slabMk y t) :=
  (timeDerivL w).continuous.comp (continuous_slabMk.comp (continuous_id.prodMk continuous_const))

private lemma eq_of_sub_eq {a₁ a₂ x y : ℝ} (h₁ : a₁ - x = y) (h₂ : a₂ - x = y) : a₁ = a₂ := by
  linarith

private lemma eq_of_sub_add_eq {a₁ a₂ x z y : ℝ} (h₁ : a₁ - x + z = y) (h₂ : a₂ - x + z = y) :
    a₁ = a₂ := by linarith

private lemma seam_u_eqOn_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {d₁ d₂ α B_u η B_v : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {a b c : ℝ} {hab : a < b} {hbc : b < c}
    {u₁ v₁ : ParC2 n hab} {u₂ v₂ : ParC2 n hbc}
    (hsol₁ : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u₁ v₁)
    (hsol₂ : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u₂ v₂)
    (hvalU_cl : ∀ y ∈ closure Ω,
      u₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) = u₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hvalV_cl : ∀ y ∈ closure Ω,
      v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) = v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hlapU : ∀ y ∈ Ω, Δ (fun x ↦ u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩)) y =
      Δ (fun x ↦ u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) y)
    (hgradV : ∀ z ∈ Ω, gradient (fun x ↦ v₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩)) z =
      gradient (fun x ↦ v₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) z) :
    EqOn (fun y ↦ timeDerivL u₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩))
      (fun y ↦ timeDerivL u₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) Ω := fun y hy ↦ by
  let tR : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  let tL : Icc b c := ⟨b, left_mem_Icc.mpr hbc.le⟩
  have hy_cl : y ∈ closure Ω := subset_closure hy
  have hp₁ := hsol₁.2.2.1 (slabMk y tR) (by rw [space_slabMk]; exact hy_cl)
  have hp₂ := hsol₂.2.2.1 (slabMk y tL) (by rw [space_slabMk]; exact hy_cl)
  rw [space_slabMk, slabTime_slabMk] at hp₁
  rw [space_slabMk, slabTime_slabMk] at hp₂
  have hdiv : TauCeti.PDE.divVec (fun z ↦
        (u₁ (slabMk z tR) * clampPhi Φ η B_v (v₁ (slabMk z tR))) •
          gradient (fun x ↦ v₁ (slabMk x tR)) z) y =
      TauCeti.PDE.divVec (fun z ↦
        (u₂ (slabMk z tL) * clampPhi Φ η B_v (v₂ (slabMk z tL))) •
          gradient (fun x ↦ v₂ (slabMk x tL)) z) y := by
    refine divVec_congr_nhds ?_
    filter_upwards [hΩ_open.mem_nhds hy] with z hz
    rw [hvalU_cl z (subset_closure hz), hvalV_cl z (subset_closure hz), hgradV z hz]
  rw [hlapU y hy, hdiv, hvalU_cl y hy_cl, hvalV_cl y hy_cl] at hp₁
  exact eq_of_sub_eq hp₁ hp₂

private lemma seam_timeDerivL_eq_on_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ v₁ : ParC2 n hab) (u₂ v₂ : ParC2 n hbc)
    (hsol₁ : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u₁ v₁)
    (hsol₂ : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u₂ v₂)
    (hvalU_cl : ∀ y ∈ closure Ω,
      u₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) = u₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hvalV_cl : ∀ y ∈ closure Ω,
      v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) = v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    (∀ y ∈ closure Ω,
      timeDerivL u₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
        timeDerivL u₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) ∧
    (∀ y ∈ closure Ω,
      timeDerivL v₁ (slabMk y ⟨b, right_mem_Icc.mpr hab.le⟩) =
        timeDerivL v₂ (slabMk y ⟨b, left_mem_Icc.mpr hbc.le⟩)) := by
  let tR : Icc a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  let tL : Icc b c := ⟨b, left_mem_Icc.mpr hbc.le⟩
  obtain ⟨_, hlapU⟩ := seam_grad_lap_eq_on_open hΩ.isOpen hvalU_cl
  obtain ⟨hgradV, hlapV⟩ := seam_grad_lap_eq_on_open hΩ.isOpen hvalV_cl
  have hU_Ω := seam_u_eqOn_open hΩ.isOpen hsol₁ hsol₂ hvalU_cl hvalV_cl hlapU hgradV
  have hV_Ω : EqOn (fun y ↦ timeDerivL v₁ (slabMk y tR))
      (fun y ↦ timeDerivL v₂ (slabMk y tL)) Ω := fun y hy ↦ by
    have hy_cl : y ∈ closure Ω := subset_closure hy
    have hp₁ := hsol₁.2.2.2 (slabMk y tR) (by rw [space_slabMk]; exact hy_cl)
    have hp₂ := hsol₂.2.2.2 (slabMk y tL) (by rw [space_slabMk]; exact hy_cl)
    rw [space_slabMk, slabTime_slabMk] at hp₁
    rw [space_slabMk, slabTime_slabMk] at hp₂
    rw [hlapV y hy, hvalU_cl y hy_cl, hvalV_cl y hy_cl] at hp₁
    exact eq_of_sub_add_eq hp₁ hp₂
  exact ⟨fun y hy ↦ hU_Ω.closure (continuous_timeDerivL_slice u₁ tR)
           (continuous_timeDerivL_slice u₂ tL) hy,
         fun y hy ↦ hV_Ω.closure (continuous_timeDerivL_slice v₁ tR)
           (continuous_timeDerivL_slice v₂ tL) hy⟩

/-- Transfer the clamped chemotaxis PDE forcing on `closure Ω` to ambient `HolderSpace` forcing
built from any `ParabolicC2HolderSpace (1 / 2)` extensions `(U_c, V_c)` agreeing with `(U, V)` on
`closure Ω`. -/
theorem clamped_pde_on_closure_of_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v K : ℝ} {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi2 : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hK_pos : 0 < K)
    (hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K)
    (hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K)
    {a b : ℝ} {hab : a < b}
    (U V U_c V_c : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hsol : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V)
    (hUc_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → U_c p = U p)
    (hVc_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω → V_c p = V p) :
    let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL V p - d₂ * Δ (fun z ↦ V (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + α * V p =
        compC2Holder hG_cd hK_pos.le hK_G
          (prodHolder (valueHolderL hα U_c) (valueHolderL hα V_c)) p) ∧
    (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) a b,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
      timeDerivL U p - d₁ * Δ (fun z ↦ U (slabMk z (slabTime p)))
        (p : ParabolicSpaceTime _).space + 0 * U p =
        clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_c V_c p) := by
  intro hα
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have h1 := hsol.2.2.2 p hp
    have h2 : compC2Holder hG_cd hK_pos.le hK_G
        (prodHolder (valueHolderL hα U_c) (valueHolderL hα V_c)) p =
        clampG g B_u η B_v (U p) (V p) := by
      rw [compC2Holder_apply, prodHolder_apply, valueHolderL_apply, valueHolderL_apply,
        hUc_on p hp, hVc_on p hp]; rfl
    exact h1.trans h2.symm
  · obtain ⟨y, t, rfl⟩ : ∃ y t, slabMk y t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    obtain ⟨F_c, hFc_def⟩ : ∃ fH, fH =
        clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_c V_c := ⟨_, rfl⟩
    have heq_Ω : EqOn (fun x ↦ clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le
        hK_Phi2 hK_DPhi2 hK_F U V (slabMk x t)) (fun x ↦ F_c (slabMk x t)) Ω := fun x hx ↦ by
      dsimp only
      rw [congrArg (fun w ↦ w (slabMk x t)) hFc_def,
        clampedUForcing_apply hPhi3 hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U V,
        clampedUForcing_apply hPhi3 hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_c V_c]
      simp only [space_slabMk, slabTime_slabMk]
      have hgrV : ∀ z ∈ Ω, gradient (fun q ↦ V (slabMk q t)) z =
          gradient (fun q ↦ V_c (slabMk q t)) z := fun z hz ↦ by
        have hev : (fun q ↦ V (slabMk q t)) =ᶠ[𝓝 z] fun q ↦ V_c (slabMk q t) := by
          filter_upwards [hΩ.isOpen.mem_nhds hz] with q hq
          exact (hVc_on (slabMk q t) (by simpa [space_slabMk] using subset_closure hq)).symm
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ z) = _
        rw [hev.fderiv_eq]; rfl
      have hd_eq : TauCeti.PDE.divVec (fun q ↦ (U (slabMk q t) *
            clampPhi Φ η B_v (V (slabMk q t))) • gradient (fun r ↦ V (slabMk r t)) q) x =
          TauCeti.PDE.divVec (fun q ↦ (U_c (slabMk q t) *
            clampPhi Φ η B_v (V_c (slabMk q t))) • gradient (fun r ↦ V_c (slabMk r t)) q) x := by
        refine divVec_congr_nhds ?_
        filter_upwards [hΩ.isOpen.mem_nhds hx] with q hq
        have hq_cl : (slabMk q t : ParabolicSpaceTime _).space ∈ closure Ω := by
          simpa [space_slabMk] using subset_closure hq
        rw [hUc_on _ hq_cl, hVc_on _ hq_cl, hgrV q hq]
      have hx_cl : (slabMk x t : ParabolicSpaceTime _).space ∈ closure Ω := by
        simpa [space_slabMk] using subset_closure hx
      rw [hd_eq, hUc_on _ hx_cl, hVc_on _ hx_cl]
    have hcontL : Continuous fun x ↦ clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le
        hK_Phi2 hK_DPhi2 hK_F U V (slabMk x t) :=
      (clampedUForcing _ _ _ _ _ _ _ U V).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
    have hcontR : Continuous fun x ↦ F_c (slabMk x t) :=
      F_c.continuous.comp (continuous_slabMk.comp (continuous_id.prodMk continuous_const))
    have hF_pt := (heq_Ω.closure hcontL hcontR hp).trans
      (congrArg (fun w ↦ w (slabMk y t)) hFc_def)
    have hp1 := hsol.2.2.1 (slabMk y t) (by rwa [space_slabMk])
    have hp2 := clampedUForcing_apply hPhi3 hPhi2 hDPhi2 hF_cd hK_pos.le
      hK_Phi2 hK_DPhi2 hK_F U V (slabMk y t)
    rw [zero_mul, add_zero, hp1]; exact hp2.symm.trans hF_pt

private lemma sublinear_apriori_absorption {n : ℕ} {Φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {B_u η B_v C_sch K M_init B_dom : ℝ}
    (hC_pos : 0 < C_sch) (hK_pos : 0 < K) (hM_nn : 0 ≤ M_init) (hB_dom : 0 ≤ B_dom)
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hPhi : ContDiff ℝ 2 (clampPhi Φ η B_v))
    (hDPhi : ContDiff ℝ 2 (deriv (clampPhi Φ η B_v)))
    (hF : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hK_Phi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_DPhi : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (deriv (clampPhi Φ η B_v)) s‖ ≤ K)
    (hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K) :
    ∃ M_ap > 0, ∀ {a b : ℝ} (hab : a < b) (U_c V_c : ParC2 n hab),
      ‖valueL U_c‖ ≤ C_sch * B_dom → ‖valueL V_c‖ ≤ C_sch * B_dom →
      ‖V_c‖ ≤ C_sch * (K * (1 + ‖valueHolderL (by norm_num) U_c‖ +
        ‖valueHolderL (by norm_num) V_c‖) + M_init + B_dom) →
      ‖U_c‖ ≤ C_sch * (‖clampedUForcing hPhi hDPhi hF hK_pos.le hK_Phi hK_DPhi hK_F U_c V_c‖ +
        M_init + B_dom) →
      ‖U_c‖ ≤ M_ap ∧ ‖V_c‖ ≤ M_ap := by
  let B₀ : ℝ := C_sch * B_dom
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg hC_pos.le hB_dom
  obtain ⟨Q_v, hQv_def⟩ : ∃ x : ℝ, x = C_sch * K * (2 + 7 * B₀) := ⟨_, rfl⟩
  have hQv_nn : 0 ≤ Q_v := by rw [hQv_def]; positivity
  obtain ⟨A_v, hAv_def⟩ : ∃ x : ℝ,
      x = 2 * (1 + C_sch * (K + M_init + B_dom) + (1 / 2) * Q_v ^ 2 + Q_v) := ⟨_, rfl⟩
  have hAv_ge1 : 1 ≤ A_v := by
    have h : 0 ≤ C_sch * (K + M_init + B_dom) + (1 / 2) * Q_v ^ 2 + Q_v := by positivity
    rw [hAv_def]; linarith only [h]
  have hAv_nn : 0 ≤ A_v := zero_le_one.trans hAv_ge1
  obtain ⟨Q_u, hQu_def⟩ : ∃ x : ℝ,
      x = C_sch * (30000 * K * (1 + K) * ((n : ℝ) + 1) * (1 + B₀) ^ 2 * A_v ^ 3) := ⟨_, rfl⟩
  have hQu_nn : 0 ≤ Q_u := by rw [hQu_def]; positivity
  obtain ⟨A₀, hA₀_def⟩ : ∃ x : ℝ, x = 1 + C_sch * (M_init + B_dom) := ⟨_, rfl⟩
  have hA₀_pos : 0 < A₀ := by rw [hA₀_def]; positivity
  obtain ⟨S_max, hSmax_def⟩ : ∃ x : ℝ, x = 2 * A₀ + 2 * (2 * Q_u) ^ 8 := ⟨_, rfl⟩
  have hSmax_pos : 0 < S_max := by rw [hSmax_def]; positivity
  obtain ⟨M_ap, hMap_def⟩ : ∃ x : ℝ, x = S_max + A_v * S_max ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hMap_pos : 0 < M_ap := by rw [hMap_def]; positivity
  refine ⟨M_ap, hMap_pos, fun {a b} hab U_c V_c hUv hVv hVn hUn ↦ ?_⟩
  set S : ℝ := 1 + ‖U_c‖
  have hS_pos : 0 < S := by dsimp [S]; linarith [norm_nonneg U_c]
  have hS_ge1 : 1 ≤ S := by dsimp [S]; linarith [norm_nonneg U_c]
  set T_v : ℝ := 1 + ‖V_c‖
  have hTv_ge1 : 1 ≤ T_v := by dsimp [T_v]; linarith [norm_nonneg V_c]
  have huH := norm_valueHolderL_le_rpow_quarter U_c hUv
  have hvH : ‖valueHolderL (by norm_num) V_c‖ ≤ (2 + 7 * B₀) * Real.sqrt T_v :=
    (norm_valueHolderL_le_rpow_quarter V_c hVv).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hTv_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans_eq
        (Real.sqrt_eq_rpow T_v).symm) (by positivity))
  have hV_sub : ‖V_c‖ ≤ A_v * S ^ (1 / 4 : ℝ) := by
    have hsq : Q_v * Real.sqrt T_v ≤ (1 / 2) * T_v + (1 / 2) * Q_v ^ 2 := by
      have h0 : 0 ≤ (Real.sqrt T_v - Q_v) ^ 2 := sq_nonneg _
      have hsqT : Real.sqrt T_v ^ 2 = T_v := Real.sq_sqrt (zero_le_one.trans hTv_ge1)
      nlinarith only [h0, hsqT]
    have hCK_u : C_sch * K * ‖valueHolderL (by norm_num) U_c‖ ≤ Q_v * S ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left huH (by positivity)).trans_eq (by rw [hQv_def]; ring)
    have hCK_v : C_sch * K * ‖valueHolderL (by norm_num) V_c‖ ≤
        (1 / 2) * T_v + (1 / 2) * Q_v ^ 2 :=
      ((mul_le_mul_of_nonneg_left hvH (by positivity)).trans_eq (by rw [hQv_def]; ring)).trans hsq
    have hTv_ineq : T_v ≤ (1 / 2) * T_v +
        (1 + C_sch * (K + M_init + B_dom) + (1 / 2) * Q_v ^ 2 + Q_v * S ^ (1 / 4 : ℝ)) := by
      have hexp : C_sch * (K * (1 + ‖valueHolderL (by norm_num) U_c‖ +
          ‖valueHolderL (by norm_num) V_c‖) + M_init + B_dom) =
          C_sch * (K + M_init + B_dom) + C_sch * K * ‖valueHolderL (by norm_num) U_c‖ +
            C_sch * K * ‖valueHolderL (by norm_num) V_c‖ := by ring
      dsimp only [T_v]
      linarith only [hVn, hexp, hCK_u, hCK_v]
    have h1_le : (1 : ℝ) ≤ S ^ (1 / 4 : ℝ) := Real.one_le_rpow hS_ge1 (by norm_num)
    have hconst_q : 1 + C_sch * (K + M_init + B_dom) + (1 / 2) * Q_v ^ 2 ≤
        (1 + C_sch * (K + M_init + B_dom) + (1 / 2) * Q_v ^ 2) * S ^ (1 / 4 : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1_le
    have hv_le_Tv : ‖V_c‖ ≤ T_v := by dsimp [T_v]; linarith
    rw [hAv_def]
    linarith only [hv_le_Tv, hTv_ineq, hconst_q]
  have hFu := norm_clampedUForcing_sublinear_le hPhi3 hPhi hDPhi hF hK_pos hK_Phi hK_DPhi hK_F
    U_c V_c hB₀_nn hAv_ge1 le_rfl hUv hVv hV_sub
  have hS_ineq : S ≤ A₀ + Q_u * S ^ (7 / 8 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hFu hC_pos.le
    dsimp only [S]
    rw [hA₀_def, hQu_def]
    linarith only [hUn, hm]
  have hyoung := rpow_seven_eighths_young hQu_nn hS_pos
  have hS_le : S ≤ S_max := by rw [hSmax_def]; linarith only [hS_ineq, hyoung]
  have hU_le : ‖U_c‖ ≤ M_ap := by
    have hnn : 0 ≤ A_v * S_max ^ (1 / 4 : ℝ) :=
      mul_nonneg hAv_nn (Real.rpow_nonneg hSmax_pos.le _)
    dsimp only [S] at hS_le
    rw [hMap_def]; linarith only [hS_le, hnn]
  have hV_le : ‖V_c‖ ≤ M_ap := by
    have hpow : S ^ (1 / 4 : ℝ) ≤ S_max ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hS_pos.le hS_le (by norm_num)
    have hm := hV_sub.trans (mul_le_mul_of_nonneg_left hpow hAv_nn)
    rw [hMap_def]; linarith only [hm, hSmax_pos.le]
  exact ⟨hU_le, hV_le⟩

/-- **Finite-horizon `[0, T]` classical solvability for smoothly clamped chemotaxis under domain
`C⁰` bounds**: if every clamped solution on `[0, T₁] ⊆ [0, T]` satisfies `|U|, |V| ≤ B_dom` on
`closure Ω`, then a global `ParabolicC2HolderSpace (1 / 2)` clamped solution exists across
`[0, T]`. -/
theorem exists_clamped_chemotaxis_sol_of_domain_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v)
    (u₀ v₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ)
    (hu₀_nn : ∀ y ∈ closure Ω, 0 ≤ u₀ y)
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient u₀ y) ν = 0)
    (hv₀_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
      inner ℝ (gradient v₀ y) ν = 0)
    {T B_dom : ℝ} (hT : 0 < T) (hB_dom : 0 ≤ B_dom)
    (h_dom_bdd : ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T →
      ∀ (U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT₁),
        IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V →
        (∀ y ∈ closure Ω,
          U (slabMk y ⟨0, left_mem_Icc.mpr hT₁.le⟩) = u₀ y ∧
          V (slabMk y ⟨0, left_mem_Icc.mpr hT₁.le⟩) = v₀ y) →
        ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T₁,
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
            |U p| ≤ B_dom ∧ |V p| ≤ B_dom) :
    ∃ U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT,
      IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V ∧
      ∀ y ∈ closure Ω,
        U (slabMk y ⟨0, left_mem_Icc.mpr hT.le⟩) = u₀ y ∧
        V (slabMk y ⟨0, left_mem_Icc.mpr hT.le⟩) = v₀ y := by
  obtain ⟨canU, canV, hSeamU, hSeamV, hshort⟩ :=
    exists_clamped_chemotaxis_shortTime_canonical hn hΩ hd₁ hd₂ hα_nn hΦ hf hg hf_nn hg_nn
      hBu hη hBv
  obtain ⟨C_schU, canU', hCU_pos, -, hCanU', -, -, -⟩ :=
    exists_domainNeumann_canonical_schauder hn hΩ hd₁ 0
  obtain ⟨C_schV, canV', hCV_pos, -, hCanV', -, -, -⟩ :=
    exists_domainNeumann_canonical_schauder hn hΩ hd₂ α
  obtain ⟨K, hK_pos, hPhi3, hF_cd, hG_cd, -, -, -, -, hK_Phi3, hK_FG⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  have hPhi2 : ContDiff ℝ 2 (clampPhi Φ η B_v) := hPhi3.of_le (by norm_num)
  have hK_Phi2 : ∀ k ≤ 2, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K :=
    fun k hk s ↦ hK_Phi3 k (by omega) s
  obtain ⟨hDPhi2, hK_DPhi2⟩ := deriv_contDiff2_and_bound hPhi3 hK_Phi3
  have hK_F : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K :=
    fun k hk p ↦ (hK_FG k hk p).1
  have hK_G : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K :=
    fun k hk p ↦ (hK_FG k hk p).2
  let C_sch : ℝ := max C_schU C_schV
  have hCsch_pos : 0 < C_sch := lt_max_of_lt_left hCU_pos
  let M_init : ℝ := max ‖u₀‖ ‖v₀‖
  have hMinit_nn : 0 ≤ M_init := le_max_of_le_left (norm_nonneg u₀)
  obtain ⟨M_ap, hMap_pos, hMap_bd⟩ := sublinear_apriori_absorption (n := n) hCsch_pos hK_pos
    hMinit_nn hB_dom hPhi3 hPhi2 hDPhi2 hF_cd hK_Phi2 hK_DPhi2 hK_F
  let R_init : ℝ := max M_init (max M_ap 1)
  have hR_pos : 0 < R_init := lt_max_of_lt_right (lt_max_of_lt_right zero_lt_one)
  obtain ⟨τ, hτ_pos, hStep⟩ := hshort R_init hR_pos
  let N : ℕ := Nat.ceil (T / τ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := T / N
  have hδ_pos : 0 < δ := div_pos hT hN_posR
  have hδ_le_τ : δ ≤ τ := by
    have hlt : T / τ < N := by dsimp [N]; push_cast; linarith [Nat.le_ceil (T / τ)]
    rw [div_lt_iff₀ hτ_pos] at hlt
    exact (div_le_iff₀ hN_posR).mpr (by linarith)
  let tG : ℕ → ℝ
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℝ) * δ
  have htG_eq : ∀ k : ℕ, tG k = (k : ℝ) * δ := by rintro (_ | k) <;> simp [tG]
  have htG_nonneg : ∀ k : ℕ, 0 ≤ tG k := fun k ↦ by rw [htG_eq k]; positivity
  have htG_pos : ∀ m : ℕ, 0 < tG (m + 1) := fun m ↦ by
    rw [htG_eq (m + 1)]; exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hδ_pos
  have htG_step : ∀ m : ℕ, tG m < tG (m + 1) ∧ tG (m + 1) - tG m ≤ τ := fun m ↦ by
    rw [htG_eq m, htG_eq (m + 1)]; push_cast; exact ⟨by linarith, by linarith⟩
  have htG_le_T : ∀ k ≤ N, tG k ≤ T := fun k hk ↦ by
    rw [htG_eq k]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ_pos.le).trans_eq
      (mul_div_cancel₀ T hN_posR.ne')
  have hind : ∀ m : ℕ, m < N →
      ∃ (U V : ParC2 n (htG_pos m)) (u_l v_l : ParC2 n (htG_step m).1)
        (hu_l_bc : _) (hv_l_bc : _),
        IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V ∧
        (∀ y ∈ closure Ω,
          U (slabMk y ⟨0, left_mem_Icc.mpr (htG_pos m).le⟩) = u₀ y ∧
          V (slabMk y ⟨0, left_mem_Icc.mpr (htG_pos m).le⟩) = v₀ y) ∧
        restrictL (htG_nonneg m) le_rfl (htG_step m).1 U = u_l ∧
        restrictL (htG_nonneg m) le_rfl (htG_step m).1 V = v_l ∧
        canU (htG_step m).1 u_l hu_l_bc = u_l ∧
        canV (htG_step m).1 v_l hv_l_bc = v_l := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨u, v, hu_bc, hv_bc, hsol, hinit, hcan_u, hcan_v⟩ :=
        hStep (htG_step 0).1 (htG_step 0).2 u₀ v₀ hu₀_nn hu₀_bc hv₀_bc
          ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _))
      exact ⟨u, v, u, v, hu_bc, hv_bc, hsol, hinit, restrictL_self u, restrictL_self v,
        hcan_u, hcan_v⟩
    | succ j ih =>
      intro hj1N
      have hjN : j < N := Nat.lt_of_succ_lt hj1N
      obtain ⟨U₁, V₁, u_prev, v_prev, hu_prev_bc, hv_prev_bc, hsol₁, hinit₁,
        hrest_u, hrest_v, hcan_u_prev, hcan_v_prev⟩ := ih hjN
      have h0_j1 : 0 < tG (j + 1) := htG_pos j
      have hj1_le_T : tG (j + 1) ≤ T := htG_le_T (j + 1) hjN
      let t_midR : Icc 0 (tG (j + 1)) := ⟨tG (j + 1), right_mem_Icc.mpr h0_j1.le⟩
      have hu₁_bc := fun t y hy ν hν ↦ (hsol₁.2.1 t y hy ν hν).1
      have hv₁_bc := fun t y hy ν hν ↦ (hsol₁.2.1 t y hy ν hν).2
      obtain ⟨U_c, hUc_def⟩ : ∃ x, x = canU' h0_j1 U₁ hu₁_bc := ⟨_, rfl⟩
      obtain ⟨V_c, hVc_def⟩ : ∃ x, x = canV' h0_j1 V₁ hv₁_bc := ⟨_, rfl⟩
      have hdom₁ := h_dom_bdd h0_j1 hj1_le_T U₁ V₁ hsol₁ hinit₁
      obtain ⟨hUc_eq, hUc_bc, -, hUc_bd, hUc_val⟩ := hCanU' h0_j1 U₁ hu₁_bc
      obtain ⟨hVc_eq, hVc_bc, -, hVc_bd, hVc_val⟩ := hCanV' h0_j1 V₁ hv₁_bc
      have hUc_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 (tG (j + 1)),
          (p : ParabolicSpaceTime _).space ∈ closure Ω → U_c p = U₁ p := fun p hp ↦
        (congrArg (fun w ↦ w p) hUc_def).trans (hUc_eq p hp)
      have hVc_on : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 (tG (j + 1)),
          (p : ParabolicSpaceTime _).space ∈ closure Ω → V_c p = V₁ p := fun p hp ↦
        (congrArg (fun w ↦ w p) hVc_def).trans (hVc_eq p hp)
      have hα_half : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
      obtain ⟨hV₁_Gc, hU₁_Fc⟩ := clamped_pde_on_closure_of_eq hΩ hPhi3 hPhi2 hDPhi2 hF_cd hG_cd
        hK_pos hK_Phi2 hK_DPhi2 hK_F hK_G U₁ V₁ U_c V_c hsol₁ hUc_on hVc_on
      have hVc_norm_sch : ‖V_c‖ ≤ C_sch * (K * (1 + ‖valueHolderL hα_half U_c‖ +
          ‖valueHolderL hα_half V_c‖) + M_init + B_dom) := by
        have h1 : ‖V_c‖ ≤ C_schV * (‖compC2Holder hG_cd hK_pos.le hK_G
            (prodHolder (valueHolderL hα_half U_c) (valueHolderL hα_half V_c))‖ + ‖v₀‖ + B_dom) :=
          by
          rw [congrArg Norm.norm hVc_def]
          exact hVc_bd _ v₀ hV₁_Gc hv₀_bc (fun y hy ↦ (hinit₁ y hy).2) B_dom hB_dom
            fun p hp ↦ (hdom₁ p hp).2
        have hp := norm_prodHolder_le (valueHolderL hα_half U_c) (valueHolderL hα_half V_c)
        have h1p : 1 + ‖prodHolder (valueHolderL hα_half U_c) (valueHolderL hα_half V_c)‖ ≤
            1 + ‖valueHolderL hα_half U_c‖ + ‖valueHolderL hα_half V_c‖ := by linarith only [hp]
        have hG_n := (norm_compC2Holder_le hG_cd hK_pos.le hK_G _).trans
          (mul_le_mul_of_nonneg_left h1p hK_pos.le)
        exact h1.trans (mul_le_mul (le_max_right C_schU C_schV)
          (by linarith only [hG_n, le_max_right ‖u₀‖ ‖v₀‖]) (by positivity) hCsch_pos.le)
      have hUc_norm_sch : ‖U_c‖ ≤ C_sch *
          (‖clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_c V_c‖ +
            M_init + B_dom) := by
        have h1 : ‖U_c‖ ≤ C_schU *
            (‖clampedUForcing hPhi2 hDPhi2 hF_cd hK_pos.le hK_Phi2 hK_DPhi2 hK_F U_c V_c‖ +
              ‖u₀‖ + B_dom) := by
          rw [congrArg Norm.norm hUc_def]
          exact hUc_bd _ u₀ hU₁_Fc hu₀_bc (fun y hy ↦ (hinit₁ y hy).1) B_dom hB_dom
            fun p hp ↦ (hdom₁ p hp).1
        exact h1.trans (mul_le_mul (le_max_left C_schU C_schV)
          (by linarith only [le_max_left ‖u₀‖ ‖v₀‖]) (by positivity) hCsch_pos.le)
      have hUc_v : ‖valueL U_c‖ ≤ C_sch * B_dom := by
        rw [congrArg (fun w ↦ ‖valueL w‖) hUc_def]
        exact (hUc_val B_dom hB_dom fun p hp ↦ (hdom₁ p hp).1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hB_dom)
      have hVc_v : ‖valueL V_c‖ ≤ C_sch * B_dom := by
        rw [congrArg (fun w ↦ ‖valueL w‖) hVc_def]
        exact (hVc_val B_dom hB_dom fun p hp ↦ (hdom₁ p hp).2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hB_dom)
      obtain ⟨hu_c_ap, hv_c_ap⟩ := hMap_bd h0_j1 U_c V_c hUc_v hVc_v hVc_norm_sch hUc_norm_sch
      obtain ⟨u_mid, humid_def⟩ : ∃ x : Ck2 n, x = U_c.spatialTrace t_midR := ⟨_, rfl⟩
      obtain ⟨v_mid, hvmid_def⟩ : ∃ x : Ck2 n, x = V_c.spatialTrace t_midR := ⟨_, rfl⟩
      have hu_mid_ap : ‖u_mid‖ ≤ M_ap := by
        rw [congrArg Norm.norm humid_def]; exact (U_c.norm_spatialTrace_le t_midR).trans hu_c_ap
      have hv_mid_ap : ‖v_mid‖ ≤ M_ap := by
        rw [congrArg Norm.norm hvmid_def]; exact (V_c.norm_spatialTrace_le t_midR).trans hv_c_ap
      have hu_mid_nn : ∀ y ∈ closure Ω, 0 ≤ u_mid y := fun y hy ↦ by
        have hp_cl : (slabMk y t_midR : ParabolicSpaceTime _).space ∈ closure Ω := by
          simpa [space_slabMk] using hy
        rw [congrArg (fun w ↦ w y) humid_def, spatialTrace_apply, hUc_on _ hp_cl]
        exact hsol₁.1 (slabMk y t_midR) hp_cl
      have hu_mid_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient u_mid y) ν = 0 := fun y hy ν hν ↦ by
        rw [congrArg (fun w : Ck2 n ↦ ⇑w) humid_def, coe_spatialTrace,
          show (fun z ↦ U_c (slabMk z t_midR)) = fun z ↦ canU' h0_j1 U₁ hu₁_bc (slabMk z t_midR)
            from funext fun z ↦ congrArg (fun w ↦ w (slabMk z t_midR)) hUc_def]
        exact hUc_bc t_midR y hy ν hν
      have hv_mid_bc : ∀ y ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν y →
          inner ℝ (gradient v_mid y) ν = 0 := fun y hy ν hν ↦ by
        rw [congrArg (fun w : Ck2 n ↦ ⇑w) hvmid_def, coe_spatialTrace,
          show (fun z ↦ V_c (slabMk z t_midR)) = fun z ↦ canV' h0_j1 V₁ hv₁_bc (slabMk z t_midR)
            from funext fun z ↦ congrArg (fun w ↦ w (slabMk z t_midR)) hVc_def]
        exact hVc_bc t_midR y hy ν hν
      have h_step : tG (j + 1) < tG (j + 2) := (htG_step (j + 1)).1
      obtain ⟨u₂, v₂, hu₂_bc, hv₂_bc, hsol₂, hinit₂, hcan_u₂, hcan_v₂⟩ :=
        hStep h_step (htG_step (j + 1)).2 u_mid v_mid hu_mid_nn hu_mid_bc hv_mid_bc
          (hu_mid_ap.trans ((le_max_left _ _).trans (le_max_right _ _)))
          (hv_mid_ap.trans ((le_max_left _ _).trans (le_max_right _ _)))
      have h_jm : tG j < tG (j + 1) := (htG_step j).1
      let t_prevR : Icc (tG j) (tG (j + 1)) := ⟨tG (j + 1), right_mem_Icc.mpr h_jm.le⟩
      let t_nextL : Icc (tG (j + 1)) (tG (j + 2)) := ⟨tG (j + 1), left_mem_Icc.mpr h_step.le⟩
      have hincl_mid : ∀ x : EuclideanSpace ℝ (Fin n),
          inclusion (slab_subset_slab (htG_nonneg j) le_rfl) (slabMk x t_prevR) =
            slabMk x t_midR := fun x ↦
        Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp [t_prevR, t_midR]))
      have hprev_val_U : ∀ x, u_prev (slabMk x t_prevR) = U₁ (slabMk x t_midR) := fun x ↦ by
        rw [← hrest_u, restrictL_apply, hincl_mid]
      have hprev_val_V : ∀ x, v_prev (slabMk x t_prevR) = V₁ (slabMk x t_midR) := fun x ↦ by
        rw [← hrest_v, restrictL_apply, hincl_mid]
      have hprev_dt_U : ∀ x,
          timeDerivL u_prev (slabMk x t_prevR) = timeDerivL U₁ (slabMk x t_midR) := fun x ↦ by
        rw [← hrest_u, timeDerivL_restrictL, hincl_mid]
      have hprev_dt_V : ∀ x,
          timeDerivL v_prev (slabMk x t_prevR) = timeDerivL V₁ (slabMk x t_midR) := fun x ↦ by
        rw [← hrest_v, timeDerivL_restrictL, hincl_mid]
      have hvalU_cl : ∀ y ∈ closure Ω,
          u_prev (slabMk y t_prevR) = u₂ (slabMk y t_nextL) := fun y hy ↦ by
        rw [hprev_val_U, (hinit₂ y hy).1, congrArg (fun w ↦ w y) humid_def, spatialTrace_apply,
          hUc_on _ (by simpa [space_slabMk] using hy)]
      have hvalV_cl : ∀ y ∈ closure Ω,
          v_prev (slabMk y t_prevR) = v₂ (slabMk y t_nextL) := fun y hy ↦ by
        rw [hprev_val_V, (hinit₂ y hy).2, congrArg (fun w ↦ w y) hvmid_def, spatialTrace_apply,
          hVc_on _ (by simpa [space_slabMk] using hy)]
      have hsol_prev : IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g u_prev v_prev := by
        rw [← hrest_u, ← hrest_v]
        exact isClampedChemotaxisSlabSol_restrict (htG_nonneg j) le_rfl h_jm U₁ V₁ hsol₁
      obtain ⟨hdtU_cl, hdtV_cl⟩ := seam_timeDerivL_eq_on_closure hΩ h_jm h_step
        u_prev v_prev u₂ v₂ hsol_prev hsol₂ hvalU_cl hvalV_cl
      have hseamU_all := hSeamU h_jm h_step u_prev u₂ hu_prev_bc hu₂_bc hvalU_cl hdtU_cl
      have hseamV_all := hSeamV h_jm h_step v_prev v₂ hv_prev_bc hv₂_bc hvalV_cl hdtV_cl
      rw [hcan_u_prev, hcan_u₂] at hseamU_all; rw [hcan_v_prev, hcan_v₂] at hseamV_all
      have hvalU_all : ∀ x, U₁ (slabMk x t_midR) = u₂ (slabMk x t_nextL) := fun x ↦ by
        rw [← hprev_val_U, hseamU_all.1 x]
      have hdtU_all : ∀ x, timeDerivL U₁ (slabMk x t_midR) = timeDerivL u₂ (slabMk x t_nextL) :=
        fun x ↦ by rw [← hprev_dt_U, hseamU_all.2 x]
      have hvalV_all : ∀ x, V₁ (slabMk x t_midR) = v₂ (slabMk x t_nextL) := fun x ↦ by
        rw [← hprev_val_V, hseamV_all.1 x]
      have hdtV_all : ∀ x, timeDerivL V₁ (slabMk x t_midR) = timeDerivL v₂ (slabMk x t_nextL) :=
        fun x ↦ by rw [← hprev_dt_V, hseamV_all.2 x]
      obtain ⟨U_gl, hUgl_def⟩ : ∃ x,
          x = TauCeti.PDE.glueParabolicC2 h0_j1 h_step U₁ u₂ hvalU_all hdtU_all := ⟨_, rfl⟩
      obtain ⟨V_gl, hVgl_def⟩ : ∃ x,
          x = TauCeti.PDE.glueParabolicC2 h0_j1 h_step V₁ v₂ hvalV_all hdtV_all := ⟨_, rfl⟩
      refine ⟨U_gl, V_gl, u₂, v₂, hu₂_bc, hv₂_bc,
        by rw [hUgl_def, hVgl_def]
           exact isClampedChemotaxisSlabSol_glue h0_j1 h_step U₁ V₁ u₂ v₂ hsol₁ hsol₂
             hvalU_all hdtU_all hvalV_all hdtV_all,
        fun y hy ↦ ?_,
        by rw [hUgl_def]; exact restrictL_glue_right_aux h0_j1 h_step U₁ u₂ hvalU_all hdtU_all,
        by rw [hVgl_def]; exact restrictL_glue_right_aux h0_j1 h_step V₁ v₂ hvalV_all hdtV_all,
        hcan_u₂, hcan_v₂⟩
      have hU0 := (congrArg (fun w ↦ w (slabMk y ⟨0, left_mem_Icc.mpr (htG_pos (j + 1)).le⟩))
        hUgl_def).trans (TauCeti.PDE.glueParabolicC2_apply_left h0_j1 h_step U₁ u₂ hvalU_all
          hdtU_all y ⟨0, left_mem_Icc.mpr h0_j1.le⟩)
      have hV0 := (congrArg (fun w ↦ w (slabMk y ⟨0, left_mem_Icc.mpr (htG_pos (j + 1)).le⟩))
        hVgl_def).trans (TauCeti.PDE.glueParabolicC2_apply_left h0_j1 h_step V₁ v₂ hvalV_all
          hdtV_all y ⟨0, left_mem_Icc.mpr h0_j1.le⟩)
      exact ⟨hU0.trans (hinit₁ y hy).1, hV0.trans (hinit₁ y hy).2⟩
  obtain ⟨U_f, V_f, -, -, -, -, hsol_f, hinit_f, -, -, -, -⟩ :=
    hind (Nat.ceil (T / τ)) (Nat.lt_succ_self _)
  have htN_eq : tG N = T := by rw [htG_eq N]; exact mul_div_cancel₀ T hN_posR.ne'
  refine ⟨restrictL le_rfl htN_eq.ge hT U_f, restrictL le_rfl htN_eq.ge hT V_f,
    isClampedChemotaxisSlabSol_restrict le_rfl htN_eq.ge hT U_f V_f hsol_f,
    fun y hy ↦ ?_⟩
  rw [restrictL_apply, restrictL_apply]
  have hincl0 : inclusion (slab_subset_slab le_rfl htN_eq.ge)
      (slabMk y ⟨0, left_mem_Icc.mpr hT.le⟩) =
      slabMk y ⟨0, left_mem_Icc.mpr (htG_pos (Nat.ceil (T / τ))).le⟩ :=
    Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp))
  rw [hincl0]; exact hinit_f y hy

end ClampedContinuation

end PaperLib.Analysis.PDE

end
