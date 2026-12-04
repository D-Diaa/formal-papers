/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.WhitneyCubes

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth Discrete Whitney Partition of Unity

Constructs the globally `C^∞` partition of unity `whitneyWeight` adapted to the discrete
Whitney covering `whitneyCubes d Ω`, with uniform `C^N` derivative bounds
`‖D^k η_Q(x)‖ ≤ C(n, N) * L(Q)^{-k}`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Metric Set Finset

namespace PaperLib


section SmoothWeights

/-- Fixed 1D smooth bump: `= 1` on `[-1/2, 1/2]`, `= 0` outside `(-5/8, 5/8)`. -/
private noncomputable def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 5 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Wider 1D smooth bump: `= 1` on `[-5/8, 5/8]`, `= 0` outside `(-3/4, 3/4)`. -/
private noncomputable def bumpWide1D : ContDiffBump (0 : ℝ) where
  rIn := 5 / 8
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- 1D smooth bump around `0` (`= 1` on `[-1/2, 1/2]`, `= 0` outside `(-3/4, 3/4)`) for `ψ_inv`. -/
private noncomputable def bumpZero1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Globally `C^∞` function on `ℝ` equal to `t⁻¹` for all `t ≥ 1` (in fact `t ≥ 3/4`). -/
private noncomputable def smoothInv (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0 else (1 - bumpZero1D t) * t⁻¹

private lemma smoothInv_eq_inv {t : ℝ} (ht : 3 / 4 ≤ t) : smoothInv t = t⁻¹ := by
  have hzero : bumpZero1D t = 0 :=
    bumpZero1D.zero_of_le_dist (by
      change (3 / 4 : ℝ) ≤ dist t 0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact ht)
  unfold smoothInv
  split_ifs with h
  · linarith
  · simp [hzero]

private lemma contDiff_smoothInv : ContDiff ℝ (⊤ : ℕ∞) smoothInv := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 1 / 2
  · have hev : smoothInv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      unfold smoothInv
      split_ifs with hu4
      · rfl
      · have hone : bumpZero1D u = 1 := bumpZero1D.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          change |u| ≤ 1 / 2
          rw [abs_le]; exact ⟨by linarith, by linarith⟩)
        simp [hone]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at ht
    have hev : smoothInv =ᶠ[𝓝 t] fun u ↦ (1 - bumpZero1D u) * u⁻¹ := by
      filter_upwards [lt_mem_nhds (by linarith : (1 / 4 : ℝ) < t)] with u hu
      unfold smoothInv
      split_ifs with hu4
      · linarith
      · rfl
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (1 - bumpZero1D u) * u⁻¹) t :=
      (contDiffAt_const.sub bumpZero1D.contDiff.contDiffAt).mul
        (contDiffAt_id.inv (by change t ≠ 0; linarith))
    exact hcd.congr_of_eventuallyEq hev

/-- Tensor-product smooth bump on `ℝ^n`: `= 1` on `[-1/2, 1/2]^n`, `= 0` outside `(-5/8, 5/8)^n`. -/
private noncomputable def bumpProd (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ l : Fin n, bump1D (x.ofLp l)

/-- Wider tensor-product bump: `= 1` on `[-5/8, 5/8]^n`, `= 0` outside `(-3/4, 3/4)^n`. -/
private noncomputable def bumpWideProd (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ l : Fin n, bumpWide1D (x.ofLp l)

private lemma contDiff_bumpProd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bumpProd n) :=
  contDiff_prod fun l _ ↦
    bump1D.contDiff.comp (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma contDiff_bumpWideProd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bumpWideProd n) :=
  contDiff_prod fun l _ ↦
    bumpWide1D.contDiff.comp (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma bumpProd_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ bumpProd n x :=
  Finset.prod_nonneg fun _ _ ↦ bump1D.nonneg

private lemma bumpProd_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : bumpProd n x ≤ 1 :=
  (Finset.prod_induction (fun l ↦ bump1D (x.ofLp l)) (fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ ⟨bump1D.nonneg, bump1D.le_one⟩).2

private lemma bumpWideProd_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ bumpWideProd n x :=
  Finset.prod_nonneg fun _ _ ↦ bumpWide1D.nonneg

private lemma bumpWideProd_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : bumpWideProd n x ≤ 1 :=
  (Finset.prod_induction (fun l ↦ bumpWide1D (x.ofLp l)) (fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ ⟨bumpWide1D.nonneg, bumpWide1D.le_one⟩).2

private lemma bumpProd_eq_one_of_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ l : Fin n, |x.ofLp l| ≤ 1 / 2) : bumpProd n x = 1 :=
  Finset.prod_eq_one fun l _ ↦ bump1D.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx l)

private lemma bumpProd_eq_zero_of_ge {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {l : Fin n}
    (hl : 5 / 8 ≤ |x.ofLp l|) : bumpProd n x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ l)
    (bump1D.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hl))

private lemma bumpWideProd_eq_one_of_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ l : Fin n, |x.ofLp l| ≤ 5 / 8) : bumpWideProd n x = 1 :=
  Finset.prod_eq_one fun l _ ↦ bumpWide1D.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx l)

private lemma bumpWideProd_eq_zero_of_ge {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {l : Fin n}
    (hl : 3 / 4 ≤ |x.ofLp l|) : bumpWideProd n x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ l)
    (bumpWide1D.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hl))

public section

/-- Rescaled raw bump `ζ_Q(x) = bumpProd ((L_Q)⁻¹ • (x - c_Q))`. -/
noncomputable def rawBump {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bumpProd n ((dyadicSide d Q.2 : ℝ)⁻¹ • (x - dyadicCenter d Q.1 Q.2))

/-- Rescaled wider bump `ζ̃_Q(x) = bumpWideProd ((L_Q)⁻¹ • (x - c_Q))`. -/
noncomputable def rawWideBump {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bumpWideProd n ((dyadicSide d Q.2 : ℝ)⁻¹ • (x - dyadicCenter d Q.1 Q.2))

/-- Globally `≥ 1` finite-sum denominator for `whitneyWeight d Ω Q`. -/
noncomputable def whitneyDenom {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' x) + (1 - rawWideBump d Q x)

/-- Smooth Whitney partition-of-unity weight `η_Q(x) = ζ_Q(x) / whitneyDenom d Ω Q x`. -/
noncomputable def whitneyWeight {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rawBump d Q x * smoothInv (whitneyDenom d Ω Q x)

end

private lemma rawBump_nonneg {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rawBump d Q x := bumpProd_nonneg n _

private lemma rawBump_le_one {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : rawBump d Q x ≤ 1 := bumpProd_le_one n _

private lemma rawBump_eq_one_of_le {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
      (1 / 2 : ℝ) * (dyadicSide d Q.2 : ℝ)) : rawBump d Q x = 1 := by
  refine bumpProd_eq_one_of_le fun l ↦ ?_
  have hL : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div, abs_div,
    abs_of_pos hL]
  exact (div_le_iff₀ hL).mpr (hx l)

private lemma rawBump_eq_zero_of_ge {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    {x : EuclideanSpace ℝ (Fin n)} {l : Fin n}
    (hl : (5 / 8 : ℝ) * (dyadicSide d Q.2 : ℝ) ≤
      |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l|) : rawBump d Q x = 0 := by
  refine bumpProd_eq_zero_of_ge (l := l) ?_
  have hL : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div, abs_div,
    abs_of_pos hL]
  exact (le_div_iff₀ hL).mpr hl

private lemma coord_lt_of_rawBump_ne_zero {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (h : rawBump d Q x ≠ 0) (l : Fin n) :
    |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| < (5 / 8 : ℝ) * (dyadicSide d Q.2 : ℝ) := by
  by_contra hge; push Not at hge
  exact h (rawBump_eq_zero_of_ge d Q hge)

private lemma rawWideBump_eq_one_of_le {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
      (5 / 8 : ℝ) * (dyadicSide d Q.2 : ℝ)) : rawWideBump d Q x = 1 := by
  refine bumpWideProd_eq_one_of_le fun l ↦ ?_
  have hL : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div, abs_div,
    abs_of_pos hL]
  exact (div_le_iff₀ hL).mpr (hx l)

private lemma rawWideBump_eq_zero_of_ge {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ)
    {x : EuclideanSpace ℝ (Fin n)} {l : Fin n}
    (hl : (3 / 4 : ℝ) * (dyadicSide d Q.2 : ℝ) ≤
      |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l|) : rawWideBump d Q x = 0 := by
  refine bumpWideProd_eq_zero_of_ge (l := l) ?_
  have hL : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div, abs_div,
    abs_of_pos hL]
  exact (le_div_iff₀ hL).mpr hl

public theorem one_le_whitneyDenom {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q)
    (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ whitneyDenom d Ω Q x := by
  unfold whitneyDenom
  by_cases hwide : ∀ l : Fin n, |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
      (3 / 4 : ℝ) * (dyadicSide d Q.2 : ℝ)
  · obtain ⟨Qx, hQx_mem, hQx_bd⟩ := exists_cube_containing_point d Ω x
    have hQx_in : Qx ∈ allNeighborCubes d Ω Q :=
      mem_allNeighborCubes_of_dilates_meet hn d Ω hQ hQx_mem hwide fun l ↦
        (hQx_bd l).trans (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Qx.2 : ℝ) by positivity])
    have h1 : 1 ≤ ∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' x := by
      calc
        (1 : ℝ) = rawBump d Qx x := (rawBump_eq_one_of_le d Qx hQx_bd).symm
        _ ≤ ∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' x :=
            Finset.single_le_sum (f := fun Q' ↦ rawBump d Q' x)
              (fun Q' _ ↦ rawBump_nonneg d Q' x) hQx_in
    have h2 : 0 ≤ 1 - rawWideBump d Q x := sub_nonneg.mpr (bumpWideProd_le_one n _)
    linarith
  · push Not at hwide
    obtain ⟨l, hl⟩ := hwide
    have hz : rawWideBump d Q x = 0 := rawWideBump_eq_zero_of_ge d Q hl.le
    have hsum : 0 ≤ ∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' x :=
      Finset.sum_nonneg fun _ _ ↦ rawBump_nonneg d _ x
    linarith

public theorem whitneyDenom_le {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    whitneyDenom d Ω Q x ≤ 3 * (11 : ℝ) ^ n + 1 := by
  unfold whitneyDenom
  have hsum : ∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' x ≤ 3 * (11 : ℝ) ^ n := by
    calc
      ∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' x
        ≤ ∑ _Q' ∈ allNeighborCubes d Ω Q, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ rawBump_le_one d _ x
      _ = ((allNeighborCubes d Ω Q).card : ℝ) := by simp
      _ ≤ 3 * (11 : ℝ) ^ n := by exact_mod_cast card_allNeighborCubes_le d Ω Q
  have h2 : 1 - rawWideBump d Q x ≤ 1 := by
    have hnn : 0 ≤ rawWideBump d Q x := bumpWideProd_nonneg n _
    linarith
  linarith

public theorem whitneyWeight_nonneg {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ whitneyWeight d Ω Q x := by
  unfold whitneyWeight
  have hd := one_le_whitneyDenom hn d Ω (Or.inl hQ) x
  rw [smoothInv_eq_inv (by linarith)]
  exact mul_nonneg (rawBump_nonneg d Q x) (inv_nonneg.mpr (by linarith))

public theorem whitneyWeight_le_one {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω) (x : EuclideanSpace ℝ (Fin n)) :
    whitneyWeight d Ω Q x ≤ 1 := by
  unfold whitneyWeight
  have hd := one_le_whitneyDenom hn d Ω (Or.inl hQ) x
  rw [smoothInv_eq_inv (by linarith)]
  calc
    rawBump d Q x * (whitneyDenom d Ω Q x)⁻¹ ≤ 1 * 1 :=
      mul_le_mul (rawBump_le_one d Q x) (inv_le_one_of_one_le₀ hd) (by positivity) zero_le_one
    _ = 1 := one_mul 1

public theorem whitneyWeight_eq_zero_of_ge {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) {x : EuclideanSpace ℝ (Fin n)} {l : Fin n}
    (hl : (5 / 8 : ℝ) * (dyadicSide d Q.2 : ℝ) ≤
      |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l|) : whitneyWeight d Ω Q x = 0 := by
  unfold whitneyWeight; rw [rawBump_eq_zero_of_ge d Q hl, zero_mul]

public theorem coord_lt_of_whitneyWeight_ne_zero {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) {x : EuclideanSpace ℝ (Fin n)} (h : whitneyWeight d Ω Q x ≠ 0)
    (l : Fin n) :
    |x.ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| < (5 / 8 : ℝ) * (dyadicSide d Q.2 : ℝ) := by
  have hraw : rawBump d Q x ≠ 0 := fun hz ↦ h (by simp [whitneyWeight, hz])
  exact coord_lt_of_rawBump_ne_zero d Q hraw l

public theorem mem_supportCube_of_whitneyWeight_ne_zero {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) {j : Fin n → ℤ}
    (h : whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) ≠ 0) :
    j ∈ supportCube d Q := by
  rw [supportCube_def, MeasureTheory.mem_discreteSymmCube_iff_abs]
  intro l
  have hlt := coord_lt_of_whitneyWeight_ne_zero d Ω Q h l
  rw [MeasureTheory.latticeToEuclid_apply, dyadicCenter_apply] at hlt
  have hL_even : 2 * (dyadicSide d Q.2 / 2) = dyadicSide d Q.2 := dyadicSide_even d Q.2
  have hhalf : ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) / 2 := by
    have : (2 : ℝ) * ((dyadicSide d Q.2 / 2 : ℕ) : ℝ) = (dyadicSide d Q.2 : ℝ) := by
      exact_mod_cast hL_even
    linarith
  have habs := abs_le.mp hlt.le
  have hL_pos : (0 : ℝ) < (dyadicSide d Q.2 : ℝ) := by
    exact_mod_cast (by linarith [dyadicSide_pos d Q.2])
  have h1 : -(dyadicSide d Q.2 : ℝ) ≤ (j l : ℝ) - (supportCenter d Q l : ℝ) := by
    simp only [supportCenter_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, hhalf]; linarith
  have h2 : (j l : ℝ) - (supportCenter d Q l : ℝ) ≤ (dyadicSide d Q.2 : ℝ) := by
    simp only [supportCenter_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, hhalf]; linarith
  rw [abs_le]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

public theorem dyadicCube_subset_supportCube {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) :
    dyadicCube d Q.1 Q.2 ⊆ supportCube d Q := by
  intro j hj
  rw [mem_dyadicCube_iff] at hj
  rw [supportCube_def, MeasureTheory.mem_discreteSymmCube_iff_abs]
  intro l
  have hjl := hj l
  have hL_even : 2 * (dyadicSide d Q.2 / 2) = dyadicSide d Q.2 := dyadicSide_even d Q.2
  rw [supportCenter_apply, abs_le]
  have hL_ev : 2 * ((dyadicSide d Q.2 / 2 : ℕ) : ℤ) = (dyadicSide d Q.2 : ℤ) := by
    exact_mod_cast hL_even
  constructor <;> linarith

public theorem whitneyWeight_ge_on_dyadicCube {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q : (Fin n → ℤ) × ℕ} (hQ : Q ∈ whitneyCubes d Ω)
    {j : Fin n → ℤ} (hj : j ∈ dyadicCube d Q.1 Q.2) :
    (3 * (11 : ℝ) ^ n + 1)⁻¹ ≤ whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) := by
  unfold whitneyWeight
  have hbd : ∀ l : Fin n,
      |(MeasureTheory.latticeToEuclid j).ofLp l - (dyadicCenter d Q.1 Q.2).ofLp l| ≤
        (1 / 2 : ℝ) * (dyadicSide d Q.2 : ℝ) := fun l ↦ by
    have hjl := (mem_dyadicCube_iff d Q.1 Q.2 j).mp hj l
    rw [MeasureTheory.latticeToEuclid_apply, dyadicCenter_apply, abs_le]
    have h1 : (Q.1 l : ℝ) * (dyadicSide d Q.2 : ℝ) ≤ (j l : ℝ) := by exact_mod_cast hjl.1
    have h2 : (j l : ℝ) < ((Q.1 l : ℝ) + 1) * (dyadicSide d Q.2 : ℝ) := by exact_mod_cast hjl.2
    constructor <;> linarith
  have hraw : rawBump d Q (MeasureTheory.latticeToEuclid j) = 1 := rawBump_eq_one_of_le d Q hbd
  have hd_ge := one_le_whitneyDenom hn d Ω (Or.inl hQ) (MeasureTheory.latticeToEuclid j)
  have hd_le := whitneyDenom_le d Ω Q (MeasureTheory.latticeToEuclid j)
  rw [hraw, one_mul, smoothInv_eq_inv (by linarith)]
  exact inv_anti₀ (by linarith) hd_le

/-- All cubes `Q` with `rawBump d Q x ≠ 0` share the same denominator `whitneyDenom d Ω Q x`. -/
private lemma whitneyDenom_eq_of_rawBump_ne_zero {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {Q₁ Q₂ : (Fin n → ℤ) × ℕ}
    (hQ₁ : Q₁ ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q₁)
    (hQ₂ : Q₂ ∈ whitneyCubes d Ω ∨ isExtCube d Ω Q₂)
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : rawBump d Q₁ x ≠ 0) (h₂ : rawBump d Q₂ x ≠ 0) :
    whitneyDenom d Ω Q₁ x = whitneyDenom d Ω Q₂ x := by
  have hx₁ : ∀ l, |x.ofLp l - (dyadicCenter d Q₁.1 Q₁.2).ofLp l| ≤
      (5 / 8 : ℝ) * (dyadicSide d Q₁.2 : ℝ) := fun l ↦ (coord_lt_of_rawBump_ne_zero d Q₁ h₁ l).le
  have hx₂ : ∀ l, |x.ofLp l - (dyadicCenter d Q₂.1 Q₂.2).ofLp l| ≤
      (5 / 8 : ℝ) * (dyadicSide d Q₂.2 : ℝ) := fun l ↦ (coord_lt_of_rawBump_ne_zero d Q₂ h₂ l).le
  unfold whitneyDenom
  rw [rawWideBump_eq_one_of_le d Q₁ hx₁, rawWideBump_eq_one_of_le d Q₂ hx₂, sub_self, add_zero,
    add_zero]
  have hsub : ∀ R₁ R₂ : (Fin n → ℤ) × ℕ,
      (R₁ ∈ whitneyCubes d Ω ∨ isExtCube d Ω R₁) →
      (R₂ ∈ whitneyCubes d Ω ∨ isExtCube d Ω R₂) →
      (∀ l, |x.ofLp l - (dyadicCenter d R₂.1 R₂.2).ofLp l| ≤
        (5 / 8 : ℝ) * (dyadicSide d R₂.2 : ℝ)) →
      ∀ Q' ∈ allNeighborCubes d Ω R₁, rawBump d Q' x ≠ 0 → Q' ∈ allNeighborCubes d Ω R₂ := by
    intro R₁ R₂ _ hR₂ hxR₂ Q' hQ' hne
    have hQ'_mem := mem_allNeighborCubes_imp d Ω hQ'
    exact mem_allNeighborCubes_of_dilates_meet hn d Ω hR₂ hQ'_mem
      (fun l ↦ (hxR₂ l).trans (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d R₂.2 : ℝ) by positivity]))
      (fun l ↦ (coord_lt_of_rawBump_ne_zero d Q' hne l).le.trans
        (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Q'.2 : ℝ) by positivity]))
  have hs1 : ∑ Q' ∈ allNeighborCubes d Ω Q₁, rawBump d Q' x =
      ∑ Q' ∈ (allNeighborCubes d Ω Q₁) ∩ (allNeighborCubes d Ω Q₂), rawBump d Q' x := by
    refine (Finset.sum_subset Finset.inter_subset_left fun Q' hQ' hnot ↦ ?_).symm
    by_contra hne
    exact hnot (Finset.mem_inter.mpr ⟨hQ', hsub Q₁ Q₂ hQ₁ hQ₂ hx₂ Q' hQ' hne⟩)
  have hs2 : ∑ Q' ∈ allNeighborCubes d Ω Q₂, rawBump d Q' x =
      ∑ Q' ∈ (allNeighborCubes d Ω Q₁) ∩ (allNeighborCubes d Ω Q₂), rawBump d Q' x := by
    refine (Finset.sum_subset Finset.inter_subset_right fun Q' hQ' hnot ↦ ?_).symm
    by_contra hne
    exact hnot (Finset.mem_inter.mpr ⟨hsub Q₂ Q₁ hQ₂ hQ₁ hx₁ Q' hQ' hne, hQ'⟩)
  rw [hs1, hs2]

public theorem sum_whitneyWeight_le_one {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ Q ∈ whitneyCubes d Ω, whitneyWeight d Ω Q x ≤ 1 := by
  obtain ⟨Qx, hQx_mem, hQx_bd⟩ := exists_cube_containing_point d Ω x
  have hQx_raw : rawBump d Qx x = 1 := rawBump_eq_one_of_le d Qx hQx_bd
  have hQx_ne : rawBump d Qx x ≠ 0 := by rw [hQx_raw]; exact one_ne_zero
  have hd_ge := one_le_whitneyDenom hn d Ω hQx_mem x
  have hrew : ∀ Q ∈ whitneyCubes d Ω,
      whitneyWeight d Ω Q x = rawBump d Q x * (whitneyDenom d Ω Qx x)⁻¹ := fun Q hQ ↦ by
    by_cases hr : rawBump d Q x = 0
    · simp [whitneyWeight, hr]
    · unfold whitneyWeight
      rw [whitneyDenom_eq_of_rawBump_ne_zero hn d Ω (Or.inl hQ) hQx_mem hr hQx_ne,
        smoothInv_eq_inv (by linarith)]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
  have hnum_le : ∑ Q ∈ whitneyCubes d Ω, rawBump d Q x ≤ whitneyDenom d Ω Qx x := by
    have hsub : ∑ Q ∈ whitneyCubes d Ω, rawBump d Q x ≤
        ∑ Q' ∈ allNeighborCubes d Ω Qx, rawBump d Q' x := by
      have h1 : ∑ Q ∈ whitneyCubes d Ω, rawBump d Q x =
          ∑ Q ∈ (whitneyCubes d Ω) ∩ (allNeighborCubes d Ω Qx), rawBump d Q x := by
        refine (Finset.sum_subset Finset.inter_subset_left fun Q hQ hnot ↦ ?_).symm
        by_contra hne
        refine hnot (Finset.mem_inter.mpr ⟨hQ,
          mem_allNeighborCubes_of_dilates_meet hn d Ω hQx_mem (Or.inl hQ)
            (fun l ↦ (hQx_bd l).trans
              (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Qx.2 : ℝ) by positivity]))
            (fun l ↦ (coord_lt_of_rawBump_ne_zero d Q hne l).le.trans
              (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) by positivity]))⟩)
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ rawBump_nonneg d _ x
    have h2 : 0 ≤ 1 - rawWideBump d Qx x := sub_nonneg.mpr (bumpWideProd_le_one n _)
    unfold whitneyDenom; linarith
  exact (mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr (by linarith))).trans_eq
    (mul_inv_cancel₀ (by linarith))

public theorem sum_whitneyWeight_eq_one_of_mem {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) {j : Fin n → ℤ} (hj : j ∈ Ω) :
    ∑ Q ∈ whitneyCubes d Ω, whitneyWeight d Ω Q (MeasureTheory.latticeToEuclid j) = 1 := by
  let x := MeasureTheory.latticeToEuclid j
  obtain ⟨Qx, hQx_mem, hQx_bd⟩ := exists_cube_containing_point d Ω x
  have hQx_raw : rawBump d Qx x = 1 := rawBump_eq_one_of_le d Qx hQx_bd
  have hQx_ne : rawBump d Qx x ≠ 0 := by rw [hQx_raw]; exact one_ne_zero
  have hd_ge := one_le_whitneyDenom hn d Ω hQx_mem x
  have hno_ext : ∀ Q' : (Fin n → ℤ) × ℕ, isExtCube d Ω Q' → rawBump d Q' x = 0 := by
    intro Q' hE
    have hE' := (isExtCube_iff d Ω Q').mp hE
    have hnot_sym : Q'.1 ∉ MeasureTheory.discreteSymmCube (gridIndex d j) 1 := fun hmem ↦
      hE'.2 (mem_bufferedBase_of_mem_symm d hj hmem)
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hnot_sym
    push Not at hnot_sym
    obtain ⟨l, hl⟩ := hnot_sym
    refine rawBump_eq_zero_of_ge d Q' (l := l) ?_
    have hj_in := (mem_dyadicCube_iff d (gridIndex d j) 0 j).mp (mem_dyadicCube_gridIndex d j) l
    have hside0 : (dyadicSide d 0 : ℤ) = (baseScale d : ℤ) := by rw [dyadicSide_zero]
    rw [hside0] at hj_in
    have hQ'2 : (dyadicSide d Q'.2 : ℝ) = (baseScale d : ℝ) := by rw [hE'.1, dyadicSide_zero]
    have hL0_pos : (0 : ℝ) < (baseScale d : ℝ) := by exact_mod_cast (by linarith [baseScale_pos d])
    have hj_r : ((gridIndex d j l : ℝ)) * (baseScale d : ℝ) ≤ (j l : ℝ) ∧
        (j l : ℝ) < ((gridIndex d j l : ℝ) + 1) * (baseScale d : ℝ) := by
      constructor <;> exact_mod_cast (by first | exact hj_in.1 | exact hj_in.2)
    have hge2 : (2 : ℤ) ≤ |Q'.1 l - gridIndex d j l| := by omega
    have hge2_r : (2 : ℝ) ≤ |(Q'.1 l : ℝ) - (gridIndex d j l : ℝ)| := by exact_mod_cast hge2
    rw [MeasureTheory.latticeToEuclid_apply, dyadicCenter_apply, hQ'2]
    rcases le_or_gt 0 ((Q'.1 l : ℝ) - (gridIndex d j l : ℝ)) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hge2_r
      have h1 : (5 / 8 : ℝ) * (baseScale d : ℝ) ≤
          ((Q'.1 l : ℝ) * (baseScale d : ℝ) + (baseScale d : ℝ) / 2) - (j l : ℝ) := by nlinarith
      rw [abs_sub_comm]
      exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hneg] at hge2_r
      have h1 : (5 / 8 : ℝ) * (baseScale d : ℝ) ≤
          (j l : ℝ) - ((Q'.1 l : ℝ) * (baseScale d : ℝ) + (baseScale d : ℝ) / 2) := by nlinarith
      exact h1.trans (le_abs_self _)
  have hrew : ∀ Q ∈ whitneyCubes d Ω,
      whitneyWeight d Ω Q x = rawBump d Q x * (whitneyDenom d Ω Qx x)⁻¹ := fun Q hQ ↦ by
    by_cases hr : rawBump d Q x = 0
    · simp [whitneyWeight, hr]
    · unfold whitneyWeight
      rw [whitneyDenom_eq_of_rawBump_ne_zero hn d Ω (Or.inl hQ) hQx_mem hr hQx_ne,
        smoothInv_eq_inv (by linarith)]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
  have hnum_eq : ∑ Q ∈ whitneyCubes d Ω, rawBump d Q x = whitneyDenom d Ω Qx x := by
    unfold whitneyDenom
    rw [rawWideBump_eq_one_of_le d Qx (fun l ↦ (hQx_bd l).trans
      (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Qx.2 : ℝ) by positivity])), sub_self, add_zero]
    have h1 : ∑ Q ∈ whitneyCubes d Ω, rawBump d Q x =
        ∑ Q ∈ (whitneyCubes d Ω) ∩ (allNeighborCubes d Ω Qx), rawBump d Q x := by
      refine (Finset.sum_subset Finset.inter_subset_left fun Q hQ hnot ↦ ?_).symm
      by_contra hne
      refine hnot (Finset.mem_inter.mpr ⟨hQ,
        mem_allNeighborCubes_of_dilates_meet hn d Ω hQx_mem (Or.inl hQ)
          (fun l ↦ (hQx_bd l).trans
            (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Qx.2 : ℝ) by positivity]))
          (fun l ↦ (coord_lt_of_rawBump_ne_zero d Q hne l).le.trans
            (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) by positivity]))⟩)
    have h2 : ∑ Q' ∈ allNeighborCubes d Ω Qx, rawBump d Q' x =
        ∑ Q' ∈ (whitneyCubes d Ω) ∩ (allNeighborCubes d Ω Qx), rawBump d Q' x := by
      refine (Finset.sum_subset Finset.inter_subset_right fun Q' hQ' hnot ↦ ?_).symm
      rcases mem_allNeighborCubes_imp d Ω hQ' with hW | hE
      · exact False.elim (hnot (Finset.mem_inter.mpr ⟨hW, hQ'⟩))
      · exact hno_ext Q' hE
    rw [h1, h2]
  rw [hnum_eq, mul_inv_cancel₀ (by linarith)]

public theorem card_whitneyWeight_support_le {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (Ω : Finset (Fin n → ℤ)) (x : EuclideanSpace ℝ (Fin n)) :
    ((whitneyCubes d Ω).filter fun Q ↦ whitneyWeight d Ω Q x ≠ 0).card ≤ 3 * 11 ^ n := by
  obtain ⟨Qx, hQx_mem, hQx_bd⟩ := exists_cube_containing_point d Ω x
  have hsub : (whitneyCubes d Ω).filter (fun Q ↦ whitneyWeight d Ω Q x ≠ 0) ⊆
      allNeighborCubes d Ω Qx := by
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQW, hne⟩
    exact mem_allNeighborCubes_of_dilates_meet hn d Ω hQx_mem (Or.inl hQW)
      (fun l ↦ (hQx_bd l).trans
        (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Qx.2 : ℝ) by positivity]))
      (fun l ↦ (coord_lt_of_whitneyWeight_ne_zero d Ω Q hne l).le.trans
        (by nlinarith [show (0 : ℝ) ≤ (dyadicSide d Q.2 : ℝ) by positivity]))
  exact (Finset.card_le_card hsub).trans (card_allNeighborCubes_le d Ω Qx)

/-! #### Uniform `C^N` derivative bounds on `whitneyWeight` -/

private lemma exists_norm_iteratedFDeriv_bumpProd_le (n N : ℕ) :
    ∃ B > (0 : ℝ), ∀ k ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (bumpProd n) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ k (bumpWideProd n) x‖ ≤ B := by
  have hcomp_sup : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x : EuclideanSpace ℝ (Fin n), 2 * √(n : ℝ) + 1 ≤ ‖x‖ → f x = 0) →
      ∃ M > (0 : ℝ), ∀ k ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
    intro f hf hsupp
    let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (2 * √(n : ℝ) + 2)
    have hK_cpt : IsCompact K := isCompact_closedBall 0 _
    have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    have hbd_k : ∀ k : ℕ, ∃ Mk > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ k f x‖ ≤ Mk := fun k ↦ by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖iteratedFDeriv ℝ k f x‖) :=
        (hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).norm
      obtain ⟨x₀, _, hx₀⟩ := hK_cpt.exists_isMaxOn hK_ne hcont.continuousOn
      refine ⟨‖iteratedFDeriv ℝ k f x₀‖ + 1, by positivity, fun x ↦ ?_⟩
      by_cases hx : x ∈ K
      · have hle : ‖iteratedFDeriv ℝ k f x‖ ≤ ‖iteratedFDeriv ℝ k f x₀‖ := hx₀ hx
        linarith
      · have hnorm_gt : 2 * √(n : ℝ) + 2 < ‖x‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
        have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
            (by linarith : 2 * √(n : ℝ) + 1 < ‖x‖)] with y hy
          exact hsupp y hy.le
        have hzero : iteratedFDeriv ℝ k f x = 0 := by
          rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
          rcases k with _ | k
          · ext m; simp
          · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        rw [hzero, norm_zero]; positivity
    choose Mk hMk_pos hMk using hbd_k
    refine ⟨(∑ k ∈ Finset.range (N + 1), Mk k) + 1,
      by
        have hnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), Mk k :=
          Finset.sum_nonneg fun k _ ↦ (hMk_pos k).le
        linarith, fun k hk x ↦ ?_⟩
    have hle : Mk k ≤ ∑ j ∈ Finset.range (N + 1), Mk j :=
      Finset.single_le_sum (fun j _ ↦ (hMk_pos j).le) (Finset.mem_range.mpr (by omega))
    linarith [hMk k x]
  have hsupp1 : ∀ x : EuclideanSpace ℝ (Fin n), 2 * √(n : ℝ) + 1 ≤ ‖x‖ → bumpProd n x = 0 := by
    intro x hx
    by_contra hne
    have hcoord : ∀ l : Fin n, |x.ofLp l| ≤ 1 := fun l ↦ by
      by_contra hgt; push Not at hgt
      exact hne (bumpProd_eq_zero_of_ge (l := l) (by linarith))
    have hnorm : ‖x‖ ≤ √(n : ℝ) := by
      rw [← sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        ∑ l : Fin n, ‖x.ofLp l‖ ^ 2 ≤ ∑ _l : Fin n, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
          rw [Real.norm_eq_abs]; nlinarith [hcoord l, abs_nonneg (x.ofLp l)]
        _ = (n : ℝ) := by simp
    linarith [Real.sqrt_nonneg (n : ℝ)]
  have hsupp2 : ∀ x : EuclideanSpace ℝ (Fin n), 2 * √(n : ℝ) + 1 ≤ ‖x‖ → bumpWideProd n x = 0 := by
    intro x hx
    by_contra hne
    have hcoord : ∀ l : Fin n, |x.ofLp l| ≤ 1 := fun l ↦ by
      by_contra hgt; push Not at hgt
      exact hne (bumpWideProd_eq_zero_of_ge (l := l) (by linarith))
    have hnorm : ‖x‖ ≤ √(n : ℝ) := by
      rw [← sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        ∑ l : Fin n, ‖x.ofLp l‖ ^ 2 ≤ ∑ _l : Fin n, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
          rw [Real.norm_eq_abs]; nlinarith [hcoord l, abs_nonneg (x.ofLp l)]
        _ = (n : ℝ) := by simp
    linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hcomp_sup (bumpProd n) (contDiff_bumpProd n) hsupp1
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := hcomp_sup (bumpWideProd n) (contDiff_bumpWideProd n) hsupp2
  exact ⟨max M₁ M₂, lt_max_of_lt_left hM₁_pos, fun k hk x ↦
    ⟨(hM₁ k hk x).trans (le_max_left _ _), (hM₂ k hk x).trans (le_max_right _ _)⟩⟩

private lemma contDiff_rawBump {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (rawBump d Q) := by
  unfold rawBump
  have haff : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (dyadicSide d Q.2 : ℝ)⁻¹ • (x - dyadicCenter d Q.1 Q.2)) :=
    (contDiff_const (c := (dyadicSide d Q.2 : ℝ)⁻¹)).smul (contDiff_id.sub contDiff_const)
  exact (contDiff_bumpProd n).comp haff

private lemma contDiff_rawWideBump {n : ℕ} (d : ℕ) (Q : (Fin n → ℤ) × ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (rawWideBump d Q) := by
  unfold rawWideBump
  have haff : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (dyadicSide d Q.2 : ℝ)⁻¹ • (x - dyadicCenter d Q.1 Q.2)) :=
    (contDiff_const (c := (dyadicSide d Q.2 : ℝ)⁻¹)).smul (contDiff_id.sub contDiff_const)
  exact (contDiff_bumpWideProd n).comp haff

private lemma norm_iteratedFDeriv_rawBump_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (d : ℕ) (Q : (Fin n → ℤ) × ℕ) (k : ℕ)
    (hB_bd : ∀ y : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (bumpProd n) y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (rawBump d Q) x‖ ≤ B * (dyadicSide d Q.2 : ℝ) ^ (-(k : ℝ)) := by
  let L : ℝ := (dyadicSide d Q.2 : ℝ)
  have hL_pos : 0 < L := by
    dsimp only [L]; exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let sh : EuclideanSpace ℝ (Fin n) := -(L⁻¹ • dyadicCenter d Q.1 Q.2)
  have hrew : rawBump d Q = (fun z ↦ bumpProd n (z + sh)) ∘ S := by
    funext w; simp [rawBump, S, sh, L, sub_eq_add_neg]
  have hcd_sh : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) ↦ bumpProd n (z + sh)) :=
    (contDiff_bumpProd n).comp (contDiff_id.add contDiff_const)
  rw [hrew, S.iteratedFDeriv_comp_right hcd_sh x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right k sh (S x)]
  have hop := (iteratedFDeriv ℝ k (bumpProd n) (S x + sh)).norm_compContinuousLinearMap_le
    (fun _ : Fin k ↦ S)
  have hS_norm : ‖S‖ ≤ L⁻¹ := by
    dsimp only [S]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hprod : ∏ _i : Fin k, ‖S‖ ≤ L ^ (-(k : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      ‖S‖ ^ k ≤ (L⁻¹) ^ k := pow_le_pow_left₀ (norm_nonneg _) hS_norm k
      _ = L ^ (-(k : ℝ)) := by rw [inv_pow, ← Real.rpow_natCast L k, Real.rpow_neg hL_pos.le]
  exact hop.trans (mul_le_mul (hB_bd _) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB)

private lemma norm_iteratedFDeriv_rawWideBump_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (d : ℕ) (Q : (Fin n → ℤ) × ℕ) (k : ℕ)
    (hB_bd : ∀ y : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (bumpWideProd n) y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (rawWideBump d Q) x‖ ≤ B * (dyadicSide d Q.2 : ℝ) ^ (-(k : ℝ)) := by
  let L : ℝ := (dyadicSide d Q.2 : ℝ)
  have hL_pos : 0 < L := by
    dsimp only [L]; exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let sh : EuclideanSpace ℝ (Fin n) := -(L⁻¹ • dyadicCenter d Q.1 Q.2)
  have hrew : rawWideBump d Q = (fun z ↦ bumpWideProd n (z + sh)) ∘ S := by
    funext w; simp [rawWideBump, S, sh, L, sub_eq_add_neg]
  have hcd_sh : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin n) ↦ bumpWideProd n (z + sh)) :=
    (contDiff_bumpWideProd n).comp (contDiff_id.add contDiff_const)
  rw [hrew, S.iteratedFDeriv_comp_right hcd_sh x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right k sh (S x)]
  have hop := (iteratedFDeriv ℝ k (bumpWideProd n) (S x + sh)).norm_compContinuousLinearMap_le
    (fun _ : Fin k ↦ S)
  have hS_norm : ‖S‖ ≤ L⁻¹ := by
    dsimp only [S]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hprod : ∏ _i : Fin k, ‖S‖ ≤ L ^ (-(k : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      ‖S‖ ^ k ≤ (L⁻¹) ^ k := pow_le_pow_left₀ (norm_nonneg _) hS_norm k
      _ = L ^ (-(k : ℝ)) := by rw [inv_pow, ← Real.rpow_natCast L k, Real.rpow_neg hL_pos.le]
  exact hop.trans (mul_le_mul (hB_bd _) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB)

/-- Every `whitneyWeight d Ω Q` is `C^∞` on `ℝ^n`. -/
@[fun_prop]
public theorem contDiff_whitneyWeight {n : ℕ} (d : ℕ) (Ω : Finset (Fin n → ℤ))
    (Q : (Fin n → ℤ) × ℕ) : ContDiff ℝ (⊤ : ℕ∞) (whitneyWeight d Ω Q) := by
  have hden : ContDiff ℝ (⊤ : ℕ∞) (whitneyDenom d Ω Q) :=
    (ContDiff.sum fun Q' _ ↦ contDiff_rawBump d Q').add
      (contDiff_const.sub (contDiff_rawWideBump d Q))
  exact (contDiff_rawBump d Q).mul (contDiff_smoothInv.comp hden)

/-- Uniform `C^N` derivative bound `‖D^k (whitneyWeight d Ω Q) x‖ ≤ C * L(Q)^{-k}` for all
`k ≤ N`, `Ω`, `Q ∈ W(Ω)`, and `x ∈ ℝ^n`. -/
public theorem exists_norm_iteratedFDeriv_whitneyWeight_le (n N : ℕ) (hn : 1 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (d : ℕ) (Ω : Finset (Fin n → ℤ)) (Q : (Fin n → ℤ) × ℕ),
      Q ∈ whitneyCubes d Ω → ∀ k ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ k (whitneyWeight d Ω Q) x‖ ≤
          C * (dyadicSide d Q.2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_norm_iteratedFDeriv_bumpProd_le n N
  let Kinv : Set ℝ := Set.Icc 1 (3 * (11 : ℝ) ^ n + 1)
  have hKinv_cpt : IsCompact Kinv := isCompact_Icc
  have hKinv_ne : Kinv.Nonempty := ⟨1, ⟨le_rfl, by
    have h1 : (0 : ℝ) ≤ 3 * (11 : ℝ) ^ n := by positivity
    linarith⟩⟩
  have hinv_k : ∀ i : ℕ, ∃ Mi > (0 : ℝ), ∀ t ∈ Kinv, ‖iteratedFDeriv ℝ i smoothInv t‖ ≤ Mi :=
    fun i ↦ by
      have hcont : Continuous (fun t : ℝ ↦ ‖iteratedFDeriv ℝ i smoothInv t‖) :=
        (contDiff_smoothInv.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).norm
      obtain ⟨t₀, _, ht₀⟩ := hKinv_cpt.exists_isMaxOn hKinv_ne hcont.continuousOn
      exact ⟨‖iteratedFDeriv ℝ i smoothInv t₀‖ + 1, by positivity, fun t ht ↦ by
        have hle : ‖iteratedFDeriv ℝ i smoothInv t‖ ≤ ‖iteratedFDeriv ℝ i smoothInv t₀‖ := ht₀ ht
        linarith⟩
  choose Mi hMi_pos hMi using hinv_k
  let Cinv : ℝ := (∑ i ∈ Finset.range (N + 1), Mi i) + 1
  have hCinv_pos : 0 < Cinv := by
    have hnn : (0 : ℝ) ≤ ∑ i ∈ Finset.range (N + 1), Mi i :=
      Finset.sum_nonneg fun i _ ↦ (hMi_pos i).le
    linarith
  have hCinv_bd : ∀ i ≤ N, ∀ t ∈ Kinv, ‖iteratedFDeriv ℝ i smoothInv t‖ ≤ Cinv := fun i hi t ht ↦ by
    have hle : Mi i ≤ ∑ j ∈ Finset.range (N + 1), Mi j :=
      Finset.single_le_sum (fun j _ ↦ (hMi_pos j).le) (Finset.mem_range.mpr (by omega))
    linarith [hMi i t ht]
  let Mden : ℝ := (3 * (11 : ℝ) ^ n + 1) * (B * 2 ^ N) + 1
  have hMden_ge1 : 1 ≤ Mden := by
    have : 0 ≤ (3 * (11 : ℝ) ^ n + 1) * (B * 2 ^ N) := by positivity
    linarith
  let C : ℝ := (2 : ℝ) ^ N * B * ((N.factorial : ℝ) * Cinv * Mden ^ N) + 1
  refine ⟨C, by positivity, fun d Ω Q hQ k hk x ↦ ?_⟩
  let L : ℝ := (dyadicSide d Q.2 : ℝ)
  have hL_pos : 0 < L := by
    dsimp only [L]; exact_mod_cast (by linarith [dyadicSide_pos d Q.2] : 0 < dyadicSide d Q.2)
  have hden_cd : ContDiff ℝ (⊤ : ℕ∞) (whitneyDenom d Ω Q) :=
    (ContDiff.sum fun Q' _ ↦ contDiff_rawBump d Q').add
      (contDiff_const.sub (contDiff_rawWideBump d Q))
  have hden_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i (whitneyDenom d Ω Q) x‖ ≤ (Mden * L⁻¹) ^ i := fun i hi1 hiN ↦ by
    have hsplit : whitneyDenom d Ω Q =
        (∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q') +
        ((fun _ ↦ (1 : ℝ)) + (fun y ↦ -rawWideBump d Q y)) := by
      funext y; simp [whitneyDenom, sub_eq_add_neg, Finset.sum_apply]
    rw [hsplit]
    have hcd1 : ContDiffAt ℝ (i : ℕ) (∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q') x := by
      have : (∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q') =
          fun y ↦ ∑ Q' ∈ allNeighborCubes d Ω Q, rawBump d Q' y := by
        funext y; simp [Finset.sum_apply]
      rw [this]
      exact (ContDiff.sum fun Q' _ ↦ contDiff_rawBump d Q').contDiffAt.of_le
        (by exact_mod_cast le_top)
    have hcd2 : ContDiffAt ℝ (i : ℕ) ((fun _ ↦ (1 : ℝ)) + (fun y ↦ -rawWideBump d Q y)) x :=
      (contDiff_const.add (contDiff_rawWideBump d Q).neg).contDiffAt.of_le
        (by exact_mod_cast le_top)
    rw [iteratedFDeriv_add_apply hcd1 hcd2,
      iteratedFDeriv_add_apply contDiffAt_const
        ((contDiff_rawWideBump d Q).neg.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, zero_add,
      show (fun y ↦ -rawWideBump d Q y) = -rawWideBump d Q from rfl,
      iteratedFDeriv_neg_apply,
      iteratedFDeriv_sum_apply fun Q' _ ↦ (contDiff_rawBump d Q').contDiffAt.of_le
        (by exact_mod_cast le_top)]
    have hQ'_bd : ∀ Q' ∈ allNeighborCubes d Ω Q,
        ‖iteratedFDeriv ℝ i (rawBump d Q') x‖ ≤ B * 2 ^ N * L ^ (-(i : ℝ)) := fun Q' hQ' ↦ by
      have hL'_ge : L / 2 ≤ (dyadicSide d Q'.2 : ℝ) := by
        have hr : L ≤ 2 * (dyadicSide d Q'.2 : ℝ) := by
          dsimp only [L]
          exact_mod_cast dyadicSide_le_two_mul_of_mem_allNeighborCubes d Ω hQ'
        linarith
      have hb1 := norm_iteratedFDeriv_rawBump_le hB_pos.le d Q' i (fun y ↦ (hB i hiN y).1) x
      have hpow_le : (dyadicSide d Q'.2 : ℝ) ^ (-(i : ℝ)) ≤ 2 ^ N * L ^ (-(i : ℝ)) := by
        have h1 : (dyadicSide d Q'.2 : ℝ) ^ (-(i : ℝ)) ≤ (L / 2) ^ (-(i : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hL'_ge (neg_nonpos.mpr (Nat.cast_nonneg i))
        have h2 : (L / 2) ^ (-(i : ℝ)) = (2 : ℝ) ^ i * L ^ (-(i : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (by norm_num),
            ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
            show (-1 : ℝ) * -(i : ℝ) = (i : ℝ) by ring, Real.rpow_natCast, mul_comm]
        have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hiN
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2i (Real.rpow_nonneg hL_pos.le _))
      calc
        ‖iteratedFDeriv ℝ i (rawBump d Q') x‖
          ≤ B * (dyadicSide d Q'.2 : ℝ) ^ (-(i : ℝ)) := hb1
        _ ≤ B * (2 ^ N * L ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left hpow_le hB_pos.le
        _ = B * 2 ^ N * L ^ (-(i : ℝ)) := by ring
    have hwide_bd : ‖iteratedFDeriv ℝ i (rawWideBump d Q) x‖ ≤ B * 2 ^ N * L ^ (-(i : ℝ)) := by
      have hb2 := norm_iteratedFDeriv_rawWideBump_le hB_pos.le d Q i (fun y ↦ (hB i hiN y).2) x
      have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      calc
        ‖iteratedFDeriv ℝ i (rawWideBump d Q) x‖
          ≤ B * L ^ (-(i : ℝ)) := hb2
        _ ≤ B * 2 ^ N * L ^ (-(i : ℝ)) := by
            have hnn : 0 ≤ B * L ^ (-(i : ℝ)) := by positivity
            nlinarith
    have hcard_r : ((allNeighborCubes d Ω Q).card : ℝ) ≤ 3 * (11 : ℝ) ^ n := by
      exact_mod_cast card_allNeighborCubes_le d Ω Q
    have hpow_eq : (Mden * L⁻¹) ^ i = Mden ^ i * L ^ (-(i : ℝ)) := by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast L i, Real.rpow_neg hL_pos.le]
    have hMi : Mden ≤ Mden ^ i := by
      simpa using pow_le_pow_right₀ hMden_ge1 hi1
    calc
      ‖(∑ Q' ∈ allNeighborCubes d Ω Q, iteratedFDeriv ℝ i (rawBump d Q') x) +
          -iteratedFDeriv ℝ i (rawWideBump d Q) x‖
        ≤ ‖∑ Q' ∈ allNeighborCubes d Ω Q, iteratedFDeriv ℝ i (rawBump d Q') x‖ +
            ‖-iteratedFDeriv ℝ i (rawWideBump d Q) x‖ := norm_add_le _ _
      _ ≤ (∑ Q' ∈ allNeighborCubes d Ω Q, ‖iteratedFDeriv ℝ i (rawBump d Q') x‖) +
            ‖iteratedFDeriv ℝ i (rawWideBump d Q) x‖ := by
          rw [norm_neg]; exact add_le_add (norm_sum_le _ _) le_rfl
      _ ≤ (∑ _Q' ∈ allNeighborCubes d Ω Q, B * 2 ^ N * L ^ (-(i : ℝ))) +
            B * 2 ^ N * L ^ (-(i : ℝ)) :=
          add_le_add (Finset.sum_le_sum hQ'_bd) hwide_bd
      _ = (((allNeighborCubes d Ω Q).card : ℝ) + 1) * (B * 2 ^ N) * L ^ (-(i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (3 * (11 : ℝ) ^ n + 1) * (B * 2 ^ N) * L ^ (-(i : ℝ)) := by gcongr
      _ ≤ Mden ^ i * L ^ (-(i : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
          dsimp only [Mden] at hMi ⊢; linarith
      _ = (Mden * L⁻¹) ^ i := hpow_eq.symm
  have hcomp_bd : ∀ j ≤ N, ‖iteratedFDeriv ℝ j (smoothInv ∘ whitneyDenom d Ω Q) x‖ ≤
      (N.factorial : ℝ) * Cinv * Mden ^ N * L ^ (-(j : ℝ)) := fun j hj ↦ by
    have h1 := norm_iteratedFDeriv_comp_le contDiff_smoothInv hden_cd
      (n := j) (by exact_mod_cast le_top) x
      (C := Cinv) (D := Mden * L⁻¹)
      (fun i hi ↦ hCinv_bd i (hi.trans hj) (whitneyDenom d Ω Q x)
        ⟨one_le_whitneyDenom hn d Ω (Or.inl hQ) x, whitneyDenom_le d Ω Q x⟩)
      (fun i hi1 hij ↦ hden_deriv i hi1 (hij.trans hj))
    have hfac : (j.factorial : ℝ) ≤ (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hj
    have hMpow : Mden ^ j ≤ Mden ^ N := pow_le_pow_right₀ hMden_ge1 hj
    have hpow : (Mden * L⁻¹) ^ j = Mden ^ j * L ^ (-(j : ℝ)) := by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast L j, Real.rpow_neg hL_pos.le]
    rw [hpow] at h1
    calc
      ‖iteratedFDeriv ℝ j (smoothInv ∘ whitneyDenom d Ω Q) x‖
        ≤ (j.factorial : ℝ) * Cinv * (Mden ^ j * L ^ (-(j : ℝ))) := h1
      _ ≤ (N.factorial : ℝ) * Cinv * (Mden ^ N * L ^ (-(j : ℝ))) := by gcongr
      _ = (N.factorial : ℝ) * Cinv * Mden ^ N * L ^ (-(j : ℝ)) := by ring
  have hmul := norm_iteratedFDeriv_mul_le (contDiff_rawBump d Q)
    (contDiff_smoothInv.comp hden_cd) x (n := k) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (fun y ↦ rawBump d Q y * (smoothInv ∘ whitneyDenom d Ω Q) y) x‖ ≤ _
  refine hmul.trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (rawBump d Q) x‖ *
        ‖iteratedFDeriv ℝ (k - i) (smoothInv ∘ whitneyDenom d Ω Q) x‖ ≤
      (k.choose i : ℝ) * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) * L ^ (-(k : ℝ)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hraw_i : ‖iteratedFDeriv ℝ i (rawBump d Q) x‖ ≤ B * L ^ (-(i : ℝ)) :=
      norm_iteratedFDeriv_rawBump_le hB_pos.le d Q i (fun y ↦ (hB i (hik.trans hk) y).1) x
    have hcmp_i := hcomp_bd (k - i) (by omega)
    have hpow_add : L ^ (-(i : ℝ)) * L ^ (-((k - i : ℕ) : ℝ)) = L ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add hL_pos]; congr 1
      have : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hik
      linarith
    calc
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (rawBump d Q) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (smoothInv ∘ whitneyDenom d Ω Q) x‖
        ≤ (k.choose i : ℝ) * (B * L ^ (-(i : ℝ))) *
            ((N.factorial : ℝ) * Cinv * Mden ^ N * L ^ (-((k - i : ℕ) : ℝ))) := by gcongr
      _ = (k.choose i : ℝ) * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) *
            (L ^ (-(i : ℝ)) * L ^ (-((k - i : ℕ) : ℝ))) := by ring
      _ = (k.choose i : ℝ) * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) * L ^ (-(k : ℝ)) := by
          rw [hpow_add]
  calc
    ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (rawBump d Q) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (smoothInv ∘ whitneyDenom d Ω Q) x‖
      ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) * L ^ (-(k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
          (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) * L ^ (-(k : ℝ)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 : ℝ) ^ k * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) * L ^ (-(k : ℝ)) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ C * L ^ (-(k : ℝ)) := by
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk
        have hC_ge : (2 : ℝ) ^ k * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) ≤ C := by
          dsimp only [C]
          have : (2 : ℝ) ^ k * (B * ((N.factorial : ℝ) * Cinv * Mden ^ N)) ≤
              (2 : ℝ) ^ N * B * ((N.factorial : ℝ) * Cinv * Mden ^ N) := by
            have hnn : 0 ≤ B * ((N.factorial : ℝ) * Cinv * Mden ^ N) := by positivity
            nlinarith
          linarith
        exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hL_pos.le _)

end SmoothWeights

/-! ### 3. Uniform Weighted Polynomial Projection `whitneyPolyProj` -/

end PaperLib
