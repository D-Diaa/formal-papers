/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.AdditiveGaussianChannel
public import PaperLib.Optimization.Waterfilling

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import PaperLib.Analysis.Matrix.Fischer
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Vector AWGN Water-Filling Capacity and End-to-End MMSE Bounds

This module develops the spectral water-filling capacity, operational Gaussian achievability, AM–GM
capacity bounds, and end-to-end vector MMSE trace bounds for additive Gaussian noise channels
`Y = X + W` on `EuclideanSpace ℝ ι`:

1. **Vector AWGN Water-Filling Capacity and Achievability**:
   Defines `awgnWaterLevel`, `awgnWaterfillingPower`, `awgnChannelCapacity` (nats), and
   `awgnChannelCapacityBits` (bits), and proves the determinant log-ratio water-filling bound,
   operational capacity inequality and Gaussian achievability, AM–GM capacity bounds (with equality
   for `SigmaW = σw ^ 2 • 1`), and the end-to-end vector MMSE trace bound.
2. **Concrete `Fin 2` Witness**:
   Isotropic-noise witness achieving exact equality in the AM–GM and MMSE trace bounds.

## Main definitions

* `PaperLib.InformationTheory.awgnWaterLevel`: optimal water level `ν` for noise covariance
  `SigmaW` and power budget `P_pow`.
* `PaperLib.InformationTheory.awgnWaterfillingPower`: optimal eigenmode power allocation
  `max (ν - eigenvalues i) 0`.
* `PaperLib.InformationTheory.awgnChannelCapacity`,
  `PaperLib.InformationTheory.awgnChannelCapacityBits`: vector AWGN channel capacity in nats and
  in bits.

## Main results

* `PaperLib.InformationTheory.awgnChannelCapacity_nonneg`,
  `PaperLib.InformationTheory.awgnChannelCapacity_nonpos`,
  `PaperLib.InformationTheory.awgnChannelCapacity_zero`,
  `PaperLib.InformationTheory.awgnChannelCapacity_pos_iff`,
  `PaperLib.InformationTheory.awgnChannelCapacity_smul_one`: basic properties and isotropic
  closed form for vector AWGN channel capacity.
* `PaperLib.InformationTheory.half_log_det_add_div_le_awgnChannelCapacity`,
  `PaperLib.InformationTheory.mutualInfoRV_add_gaussian_le_awgnChannelCapacity`,
  `PaperLib.InformationTheory.exists_multivariateGaussian_achieves_awgnChannelCapacity`,
  `PaperLib.InformationTheory.exists_rv_achieves_awgnChannelCapacity`: spectral water-filling
  determinant bound, operational capacity bound, and Gaussian achievability.
* `PaperLib.InformationTheory.amgm_awgnChannelCapacity_le_exp`,
  `PaperLib.InformationTheory.amgm_awgnChannelCapacityBits_le_rpow`,
  `PaperLib.InformationTheory.amgm_awgnChannelCapacity_eq_of_smul_one`: AM–GM capacity lower
  bounds and isotropic equality.
* `PaperLib.InformationTheory.trace_covMatrix_condExp_le_awgn_mmse_bound`,
  `PaperLib.InformationTheory.trace_covMatrix_condExp_le_awgn_mmse_bound_of_comp`: end-to-end
  vector MMSE trace bounds across an additive Gaussian channel.
* `PaperLib.InformationTheory.exists_awgn_isotropic_mmse_equality_witness_fin2`: two-dimensional
  isotropic-equality witness.

## References

* C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal **27**
  (1948), no. 3, 379–423, doi:10.1002/j.1538-7305.1948.tb01338.x.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
-/

public section

namespace PaperLib.InformationTheory

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open _root_.InformationTheory
  (det_covMatrix_sub_ge_of_mutualInfoRV_le memLp_condExp_comap mutualInfoRV
    mutualInfoRV_add_gaussian_eq_of_isGaussian mutualInfoRV_add_gaussian_le mutualInfoRV_comp_le
    mutualInfoRV_prod_add_gaussian_le trace_covMatrix_condExp_add_trace_covMatrix_sub)
open _root_.Optimization
  (existsUnique_waterLevel isMaxOn_waterfillingAlloc_log sum_waterfillingAlloc
    waterLevelTotal waterLevelTotal_def waterfillingAlloc waterfillingAlloc_apply)
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

private lemma geom_mean_univ_le_arith_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i : ι, f i) ^ (1 / (Fintype.card ι : ℝ)) ≤ (∑ i : ι, f i) / (Fintype.card ι : ℝ) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι ↦ (1 : ℝ)) f
    (fun _ _ ↦ zero_le_one) (by simp [n, hn]) (fun i _ ↦ hf i)
  have hsum_w : ∑ _i : ι, (1 : ℝ) = n := by simp [n]
  rwa [show (∏ i : ι, f i ^ (1 : ℝ)) ^ (∑ _i : ι, (1 : ℝ))⁻¹ = (∏ i : ι, f i) ^ (1 / n) by
      simp [hsum_w, one_div],
    show (∑ i : ι, (1 : ℝ) * f i) / (∑ _i : ι, (1 : ℝ)) = (∑ i : ι, f i) / n by
      simp [hsum_w]] at hamgm

private lemma spectral_diag_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (SigmaW SigmaX : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef) :
    let U : Matrix ι ι ℝ := (hSigmaW.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    let ev : ι → ℝ := hSigmaW.isHermitian.eigenvalues
    SigmaW = U * Matrix.diagonal ev * star U ∧ SigmaW.det = ∏ i : ι, ev i ∧
      (SigmaX + SigmaW).det = (star U * SigmaX * U + Matrix.diagonal ev).det := by
  intro U ev
  have hmul_U : star U * U = 1 := Unitary.coe_star_mul_self hSigmaW.isHermitian.eigenvectorUnitary
  have hspec : SigmaW = U * Matrix.diagonal ev * star U := by
    simpa [U, ev] using hSigmaW.isHermitian.spectral_theorem
  have hdetW : SigmaW.det = ∏ i : ι, ev i := by
    simpa [ev] using hSigmaW.isHermitian.det_eq_prod_eigenvalues
  have hdetU : (star U).det * U.det = 1 := by rw [← Matrix.det_mul, hmul_U, Matrix.det_one]
  have hconj : star U * (SigmaX + SigmaW) * U = star U * SigmaX * U + Matrix.diagonal ev := by
    rw [hspec, Matrix.mul_add, Matrix.add_mul]
    calc star U * SigmaX * U + star U * (U * Matrix.diagonal ev * star U) * U
        = star U * SigmaX * U + (star U * U) * Matrix.diagonal ev * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = star U * SigmaX * U + Matrix.diagonal ev := by
          rw [hmul_U, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hspec, hdetW, ?_⟩
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul]

private lemma trace_covMatrix_map_le_of_integral_norm_sq_le {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX2 : MemLp X 2 P) {P_pow : ℝ}
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_pow) :
    (TauCeti.covMatrix (P.map X)).trace ≤ P_pow := by
  have hXm : AEMeasurable X P := hX2.aestronglyMeasurable.aemeasurable
  have hmapX : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX2
  have hmom := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (P.map X) hmapX 0
  simp only [sub_zero] at hmom
  have hint_eq : ∫ x, ‖x‖ ^ 2 ∂(P.map X) = ∫ ω, ‖X ω‖ ^ 2 ∂P :=
    integral_map hXm (by fun_prop)
  linarith [sq_nonneg ‖∫ x, x ∂(P.map X)‖]

/-! ### 1. Vector AWGN Water-Filling Capacity, Achievability, and MMSE Trace Bound -/

universe u

section WaterfillingCapacity

section WaterLevel

variable {ι : Type u} [Finite ι] [Nonempty ι]

private lemma exists_awgn_lam (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : 0 < P_pow) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ [Fintype ι] [DecidableEq ι],
      waterLevelTotal (fun _ : ι ↦ 1)
        (fun i ↦ (hSigmaW.isHermitian.eigenvalues i)⁻¹) Finset.univ lam = P_pow := by
  let instF := Fintype.ofFinite ι; let instD := Classical.decEq ι
  obtain ⟨lam, ⟨hlam, htot⟩, _⟩ := existsUnique_waterLevel
    Finset.univ_nonempty (fun _ _ ↦ zero_lt_one)
    (fun i _ ↦ inv_pos.mpr (hSigmaW.eigenvalues_pos i)) hP
  refine ⟨lam, hlam, fun [Fintype ι] [DecidableEq ι] ↦ ?_⟩; convert htot

/-- Optimal water level `ν` for a vector AWGN channel with noise covariance `SigmaW`
(`SigmaW.PosDef`) and power budget `P_pow`: `lam⁻¹` where `lam > 0` solves the water-filling total
power equation when `0 < P_pow`, and `0` when `P_pow ≤ 0`. -/
noncomputable def awgnWaterLevel (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) : ℝ :=
  if hP : 0 < P_pow then
    (Classical.choose (exists_awgn_lam SigmaW hSigmaW hP))⁻¹
  else 0

/-- Vanishing of `awgnWaterLevel` for nonpositive power budgets (`P_pow ≤ 0`). -/
lemma awgnWaterLevel_nonpos (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef) {P_pow : ℝ}
    (hP : P_pow ≤ 0) : awgnWaterLevel SigmaW hSigmaW P_pow = 0 := by
  rw [awgnWaterLevel]; split_ifs with h
  · exact absurd h (not_lt.mpr hP)
  · rfl

/-- Positivity of `awgnWaterLevel` for strictly positive power budgets (`0 < P_pow`). -/
lemma awgnWaterLevel_pos (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef) {P_pow : ℝ}
    (hP : 0 < P_pow) : 0 < awgnWaterLevel SigmaW hSigmaW P_pow := by
  rw [awgnWaterLevel]; split_ifs
  exact inv_pos.mpr (Classical.choose_spec (exists_awgn_lam SigmaW hSigmaW hP)).1

end WaterLevel

section WaterfillingDefs

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Optimal eigenmode power allocation `max (ν - eigenvalues i) 0` for a vector AWGN channel
with noise covariance `SigmaW` and total power budget `P_pow` (`0` when `P_pow ≤ 0`). -/
@[expose] noncomputable def awgnWaterfillingPower (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) : ι → ℝ :=
  if 0 < P_pow then
    fun i ↦ max (have : Nonempty ι := ⟨i⟩; awgnWaterLevel SigmaW hSigmaW P_pow -
      hSigmaW.isHermitian.eigenvalues i) 0
  else 0

/-- Definitional unfolding of `awgnWaterfillingPower`. -/
lemma awgnWaterfillingPower_def (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) :
    awgnWaterfillingPower SigmaW hSigmaW P_pow =
      if 0 < P_pow then
        fun i ↦ max (have : Nonempty ι := ⟨i⟩; awgnWaterLevel SigmaW hSigmaW P_pow -
          hSigmaW.isHermitian.eigenvalues i) 0
      else 0 := rfl

/-- Vanishing of `awgnWaterfillingPower` for nonpositive power budgets (`P_pow ≤ 0`). -/
lemma awgnWaterfillingPower_nonpos (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : P_pow ≤ 0) : awgnWaterfillingPower SigmaW hSigmaW P_pow = 0 := by
  rw [awgnWaterfillingPower]; split_ifs with h
  · exact absurd h (not_lt.mpr hP)
  · rfl

/-- Vector AWGN channel capacity (in nats) under noise covariance `SigmaW` and budget `P_pow`:
`∑ i : ι, 2⁻¹ * Real.log (1 + awgnWaterfillingPower SigmaW hSigmaW P_pow i /
hSigmaW.isHermitian.eigenvalues i)`. -/
@[expose] noncomputable def awgnChannelCapacity (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) : ℝ :=
  ∑ i : ι, 2⁻¹ * Real.log
    (1 + awgnWaterfillingPower SigmaW hSigmaW P_pow i / hSigmaW.isHermitian.eigenvalues i)

/-- Definitional unfolding of `awgnChannelCapacity`. -/
lemma awgnChannelCapacity_def (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef) (P_pow : ℝ) :
    awgnChannelCapacity SigmaW hSigmaW P_pow =
      ∑ i : ι, 2⁻¹ * Real.log (1 + awgnWaterfillingPower SigmaW hSigmaW P_pow i /
        hSigmaW.isHermitian.eigenvalues i) := rfl

/-- Vector AWGN channel capacity in bits (base-2 logarithm). -/
@[expose]
noncomputable def awgnChannelCapacityBits (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) : ℝ :=
  ∑ i : ι, 2⁻¹ * Real.logb 2
    (1 + awgnWaterfillingPower SigmaW hSigmaW P_pow i / hSigmaW.isHermitian.eigenvalues i)

/-- Definitional unfolding of `awgnChannelCapacityBits`. -/
lemma awgnChannelCapacityBits_def (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) :
    awgnChannelCapacityBits SigmaW hSigmaW P_pow =
      ∑ i : ι, 2⁻¹ * Real.logb 2 (1 + awgnWaterfillingPower SigmaW hSigmaW P_pow i /
        hSigmaW.isHermitian.eigenvalues i) := rfl

/-- Conversion between bit and nat formulations of vector AWGN channel capacity. -/
lemma awgnChannelCapacityBits_eq_div_log_two (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) :
    awgnChannelCapacityBits SigmaW hSigmaW P_pow =
      awgnChannelCapacity SigmaW hSigmaW P_pow / Real.log 2 := by
  simp only [awgnChannelCapacityBits_def, awgnChannelCapacity_def, Real.logb, mul_div_assoc',
    ← Finset.sum_div]

/-- Vanishing of `awgnChannelCapacity` for nonpositive power budgets (`P_pow ≤ 0`). -/
theorem awgnChannelCapacity_nonpos (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : P_pow ≤ 0) : awgnChannelCapacity SigmaW hSigmaW P_pow = 0 := by
  rw [awgnChannelCapacity_def, awgnWaterfillingPower_nonpos SigmaW hSigmaW hP]; simp

/-- Vanishing of `awgnChannelCapacity` at zero power budget (`P_pow = 0`). -/
@[simp, grind =]
theorem awgnChannelCapacity_zero (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef) :
    awgnChannelCapacity SigmaW hSigmaW 0 = 0 :=
  awgnChannelCapacity_nonpos SigmaW hSigmaW le_rfl

end WaterfillingDefs

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma awgnWaterLevel_pos_spec (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : 0 < P_pow) :
    0 < awgnWaterLevel SigmaW hSigmaW P_pow ∧
      waterLevelTotal (fun _ : ι ↦ 1)
        (fun i ↦ (hSigmaW.isHermitian.eigenvalues i)⁻¹) Finset.univ
        (awgnWaterLevel SigmaW hSigmaW P_pow)⁻¹ = P_pow := by
  have hspec := Classical.choose_spec (exists_awgn_lam SigmaW hSigmaW hP)
  have hν : awgnWaterLevel SigmaW hSigmaW P_pow =
      (Classical.choose (exists_awgn_lam SigmaW hSigmaW hP))⁻¹ := by
    rw [awgnWaterLevel]; split_ifs; rfl
  rw [hν, inv_inv]; exact ⟨inv_pos.mpr hspec.1, hspec.2⟩

private lemma eq_awgnWaterLevel_of_waterLevelTotal (SigmaW : Matrix ι ι ℝ)
    (hSigmaW : SigmaW.PosDef) {P_pow ν : ℝ} (hP : 0 < P_pow) (hν : 0 < ν)
    (htot : waterLevelTotal (fun _ : ι ↦ 1)
      (fun i ↦ (hSigmaW.isHermitian.eigenvalues i)⁻¹) Finset.univ ν⁻¹ = P_pow) :
    ν = awgnWaterLevel SigmaW hSigmaW P_pow := by
  have hU := existsUnique_waterLevel (ι := ι) Finset.univ_nonempty
    (fun _ _ ↦ zero_lt_one) (fun i _ ↦ inv_pos.mpr (hSigmaW.eigenvalues_pos i)) hP
  have hspec := awgnWaterLevel_pos_spec SigmaW hSigmaW hP
  exact inv_injective (hU.unique ⟨inv_pos.mpr hν, htot⟩ ⟨inv_pos.mpr hspec.1, hspec.2⟩)

/-- Pointwise evaluation of `awgnWaterfillingPower` across all eigenmodes and power budgets. -/
@[simp, grind =]
lemma awgnWaterfillingPower_apply (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) (i : ι) :
    awgnWaterfillingPower SigmaW hSigmaW P_pow i =
      max (awgnWaterLevel SigmaW hSigmaW P_pow - hSigmaW.isHermitian.eigenvalues i) 0 := by
  rw [awgnWaterfillingPower_def]; split_ifs with hP
  · rfl
  · rw [Pi.zero_apply, awgnWaterLevel_nonpos SigmaW hSigmaW (not_lt.mp hP), zero_sub,
      max_eq_right (neg_nonpos.mpr (hSigmaW.eigenvalues_pos i).le)]

/-- Nonnegativity of each coordinate of `awgnWaterfillingPower`. -/
theorem awgnWaterfillingPower_nonneg (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) (i : ι) : 0 ≤ awgnWaterfillingPower SigmaW hSigmaW P_pow i := by
  rw [awgnWaterfillingPower_apply]; exact le_max_right _ _

private lemma awgnWaterfillingPower_eq_waterfillingAlloc (SigmaW : Matrix ι ι ℝ)
    (hSigmaW : SigmaW.PosDef) (P_pow : ℝ) :
    awgnWaterfillingPower SigmaW hSigmaW P_pow =
      waterfillingAlloc (fun _ : ι ↦ 1)
        (fun i ↦ (hSigmaW.isHermitian.eigenvalues i)⁻¹)
        (awgnWaterLevel SigmaW hSigmaW P_pow)⁻¹ := by
  ext i
  simp only [awgnWaterfillingPower_apply, waterfillingAlloc_apply, one_div, inv_inv, max_comm]

/-- Total allocated power across all eigenmodes equals `P_pow` for every `0 ≤ P_pow`. -/
theorem sum_awgnWaterfillingPower (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : 0 ≤ P_pow) :
    ∑ i : ι, awgnWaterfillingPower SigmaW hSigmaW P_pow i = P_pow := by
  rcases hP.eq_or_lt with rfl | hP_pos
  · simp [awgnWaterLevel_nonpos SigmaW hSigmaW le_rfl,
      max_eq_right (neg_nonpos.mpr (hSigmaW.eigenvalues_pos _).le)]
  · rw [awgnWaterfillingPower_eq_waterfillingAlloc SigmaW hSigmaW P_pow, sum_waterfillingAlloc]
    exact (awgnWaterLevel_pos_spec SigmaW hSigmaW hP_pos).2

/-- Nonnegativity of `awgnChannelCapacity`. -/
theorem awgnChannelCapacity_nonneg (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) : 0 ≤ awgnChannelCapacity SigmaW hSigmaW P_pow := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (Real.log_nonneg ?_)
  linarith [div_nonneg (awgnWaterfillingPower_nonneg SigmaW hSigmaW P_pow i)
    (hSigmaW.eigenvalues_pos i).le]

/-- Strict positivity characterization:
`0 < awgnChannelCapacity SigmaW hSigmaW P_pow ↔ 0 < P_pow`. -/
theorem awgnChannelCapacity_pos_iff (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    (P_pow : ℝ) : 0 < awgnChannelCapacity SigmaW hSigmaW P_pow ↔ 0 < P_pow := by
  constructor
  · intro hpos; by_contra hle
    rw [awgnChannelCapacity_nonpos SigmaW hSigmaW (not_lt.mp hle)] at hpos; exact lt_irrefl 0 hpos
  · intro hP
    have hsum := sum_awgnWaterfillingPower SigmaW hSigmaW hP.le
    have hex : ∃ i : ι, 0 < awgnWaterfillingPower SigmaW hSigmaW P_pow i := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hno i]
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (by positivity) (Real.log_nonneg ?_))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (by positivity) (Real.log_pos ?_)⟩
    · linarith [div_nonneg (awgnWaterfillingPower_nonneg SigmaW hSigmaW P_pow i)
        (hSigmaW.eigenvalues_pos i).le]
    · linarith [div_pos hi₀ (hSigmaW.eigenvalues_pos i₀)]

omit [Nonempty ι] in
private lemma eigenvalues_smul_one {σw : ℝ}
    (hSigmaW : (σw ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) (i : ι) :
    hSigmaW.isHermitian.eigenvalues i = σw ^ 2 := by
  let v := hSigmaW.isHermitian.eigenvectorBasis i
  have hv_ne : v ≠ 0 := hSigmaW.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
  have h1 : (σw ^ 2 • (1 : Matrix ι ι ℝ)).toEuclideanLin v =
      (hSigmaW.isHermitian.eigenvalues i) • v :=
    hSigmaW.isHermitian.toEuclideanLin_eigenvectorBasis i
  have h2 : (σw ^ 2 • (1 : Matrix ι ι ℝ)).toEuclideanLin v = (σw ^ 2) • v := by simp
  exact smul_left_injective ℝ hv_ne (h1.symm.trans h2)

/-- Closed-form capacity of an isotropic vector AWGN channel `SigmaW = σw ^ 2 • 1` (`0 < σw`,
`0 ≤ P_pow`): `(Fintype.card ι : ℝ) / 2 * Real.log (1 + P_pow / (Fintype.card ι * σw ^ 2))`. -/
theorem awgnChannelCapacity_smul_one {σw P_pow : ℝ} (hσw : 0 < σw) (hP : 0 ≤ P_pow)
    (hSigmaW : (σw ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) :
    awgnChannelCapacity (σw ^ 2 • (1 : Matrix ι ι ℝ)) hSigmaW P_pow =
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + P_pow / ((Fintype.card ι : ℝ) * σw ^ 2)) := by
  have hev : ∀ i : ι, hSigmaW.isHermitian.eigenvalues i = σw ^ 2 := eigenvalues_smul_one hSigmaW
  rcases hP.eq_or_lt with rfl | hP_pos
  · simp [awgnChannelCapacity_zero]
  · set n : ℝ := (Fintype.card ι : ℝ)
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set ν₀ : ℝ := σw ^ 2 + P_pow / n
    have hν₀_pos : 0 < ν₀ := by positivity
    have hsub : ν₀ - σw ^ 2 = P_pow / n := by dsimp only [ν₀]; ring
    have htot₀ : waterLevelTotal (fun _ : ι ↦ 1)
        (fun i ↦ (hSigmaW.isHermitian.eigenvalues i)⁻¹) Finset.univ ν₀⁻¹ = P_pow := by
      rw [waterLevelTotal_def]
      have hterm : ∀ i : ι,
          max 0 (1 / ν₀⁻¹ - 1 / (hSigmaW.isHermitian.eigenvalues i)⁻¹) = P_pow / n := fun i ↦ by
        rw [hev i, one_div, inv_inv, one_div, inv_inv, hsub]
        exact max_eq_right (div_nonneg hP_pos.le hn.le)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ P_pow hn.ne'
    have hlevel := eq_awgnWaterLevel_of_waterLevelTotal _ hSigmaW hP_pos hν₀_pos htot₀
    have hp : ∀ i : ι,
        awgnWaterfillingPower (σw ^ 2 • (1 : Matrix ι ι ℝ)) hSigmaW P_pow i = P_pow / n :=
      fun i ↦ by
        rw [awgnWaterfillingPower_apply, ← hlevel, hev i, hsub]
        exact max_eq_left (div_nonneg hP_pos.le hn.le)
    rw [awgnChannelCapacity_def]
    have hterm_log : ∀ i : ι,
        2⁻¹ * Real.log (1 + awgnWaterfillingPower (σw ^ 2 • (1 : Matrix ι ι ℝ)) hSigmaW P_pow i /
          hSigmaW.isHermitian.eigenvalues i) =
        2⁻¹ * Real.log (1 + P_pow / (n * σw ^ 2)) := fun i ↦ by rw [hp i, hev i, div_div]
    simp_rw [hterm_log, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Determinant log-ratio water-filling bound**: for any positive-semidefinite covariance matrix
`SigmaX` with `SigmaX.trace ≤ P_pow`,
`2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) ≤ awgnChannelCapacity SigmaW hSigmaW P_pow`. -/
theorem half_log_det_add_div_le_awgnChannelCapacity {SigmaW SigmaX : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) (hSigmaX : SigmaX.PosSemidef) {P_pow : ℝ}
    (htr : SigmaX.trace ≤ P_pow) :
    2⁻¹ * Real.log ((SigmaX + SigmaW).det / SigmaW.det) ≤
      awgnChannelCapacity SigmaW hSigmaW P_pow := by
  -- Step 1: Rotate `SigmaX` into the eigenbasis of `SigmaW` and extract diagonal power shares.
  let U : Matrix ι ι ℝ := (hSigmaW.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hSigmaW.isHermitian.eigenvalues
  obtain ⟨_, hdetW, hdet_sum⟩ := spectral_diag_det SigmaW SigmaX hSigmaW
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hSigmaW.isHermitian.eigenvectorUnitary
  let Xtilde : Matrix ι ι ℝ := star U * SigmaX * U
  have hU_tr : (star U)ᵀ = U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  have hXtilde : Xtilde.PosSemidef := by
    simpa [Xtilde, hU_tr] using hSigmaX.mul_mul_conjTranspose_same (star U)
  let p : ι → ℝ := Matrix.diag Xtilde
  have hp_nonneg : ∀ i : ι, 0 ≤ p i := fun i ↦ hXtilde.diag_nonneg
  have hp_sum : ∑ i : ι, p i ≤ P_pow := by
    have htr_eq : ∑ i : ι, p i = SigmaX.trace := by
      change Xtilde.trace = SigmaX.trace
      rw [show Xtilde = star U * SigmaX * U from rfl, Matrix.trace_mul_cycle, hU_mul,
        Matrix.one_mul]
    exact htr_eq ▸ htr
  have hP_nonneg : 0 ≤ P_pow := (Finset.sum_nonneg fun i _ ↦ hp_nonneg i).trans hp_sum
  -- Step 2: Apply Hadamard–Fischer to bound the determinant ratio by the diagonal log-product.
  have hSigmaXW : (SigmaX + SigmaW).PosDef := hSigmaW.posSemidef_add hSigmaX
  have hsum_psd : (Xtilde + Matrix.diagonal ev).PosSemidef :=
    hXtilde.add (Matrix.PosSemidef.diagonal fun i ↦ (hSigmaW.eigenvalues_pos i).le)
  have hhad : (SigmaX + SigmaW).det ≤ ∏ i : ι, (p i + ev i) := by
    rw [hdet_sum]
    exact hsum_psd.det_le_prod_diag_of_fischer.trans_eq
      (Finset.prod_congr rfl fun i _ ↦ by simp [p])
  have hdiv_prod : (∏ i : ι, (p i + ev i)) / ∏ i : ι, ev i = ∏ i : ι, (1 + (ev i)⁻¹ * p i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hevi : ev i ≠ 0 := (hSigmaW.eigenvalues_pos i).ne'
    dsimp only [ev] at hevi ⊢; field_simp [hevi]; ring
  have hratio_le : (SigmaX + SigmaW).det / SigmaW.det ≤ ∏ i : ι, (1 + (ev i)⁻¹ * p i) := by
    rw [hdetW, ← hdiv_prod]
    exact div_le_div_of_nonneg_right hhad (Finset.prod_pos fun i _ ↦ hSigmaW.eigenvalues_pos i).le
  have hpos_terms : ∀ i : ι, 0 < 1 + (ev i)⁻¹ * p i := fun i ↦ by
    linarith [mul_nonneg (inv_nonneg.mpr (hSigmaW.eigenvalues_pos i).le) (hp_nonneg i)]
  have hlog_le : Real.log ((SigmaX + SigmaW).det / SigmaW.det) ≤
      ∑ i : ι, Real.log (1 + (ev i)⁻¹ * p i) :=
    (Real.log_le_log (div_pos hSigmaXW.det_pos hSigmaW.det_pos) hratio_le).trans_eq
      (Real.log_prod fun i _ ↦ (hpos_terms i).ne')
  -- Step 3: Maximize over the simplex using weighted water-filling optimality.
  rcases hP_nonneg.eq_or_lt with rfl | hP_pos
  · have hp0 : ∀ i : ι, p i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp_nonneg j).mp
        (le_antisymm hp_sum (Finset.sum_nonneg fun j _ ↦ hp_nonneg j)) i (Finset.mem_univ i)
    have hlog0 : ∑ i : ι, Real.log (1 + (ev i)⁻¹ * p i) = 0 := by simp [hp0]
    rw [awgnChannelCapacity_zero]; nlinarith
  · have hspec := awgnWaterLevel_pos_spec SigmaW hSigmaW hP_pos
    have hmax := isMaxOn_waterfillingAlloc_log (w := fun _ : ι ↦ 1)
      (g := fun i ↦ (ev i)⁻¹) (s := Finset.univ) (P := P_pow)
      (lam := (awgnWaterLevel SigmaW hSigmaW P_pow)⁻¹) (fun _ _ ↦ zero_lt_one)
      (fun i _ ↦ inv_pos.mpr (hSigmaW.eigenvalues_pos i)) (inv_pos.mpr hspec.1) hspec.2
    have hwf := hmax ⟨fun k _ ↦ hp_nonneg k, hp_sum⟩
    dsimp only at hwf; simp only [one_mul] at hwf
    have hwf_eq : ∑ x : ι, Real.log (1 + (ev x)⁻¹ *
        waterfillingAlloc (fun _ : ι ↦ 1) (fun i ↦ (ev i)⁻¹)
          (awgnWaterLevel SigmaW hSigmaW P_pow)⁻¹ x) =
        ∑ i : ι, Real.log (1 + awgnWaterfillingPower SigmaW hSigmaW P_pow i / ev i) := by
      rw [← awgnWaterfillingPower_eq_waterfillingAlloc SigmaW hSigmaW P_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [div_eq_inv_mul]
    rw [hwf_eq] at hwf; rw [awgnChannelCapacity_def, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hlog_le.trans hwf) (by positivity)

/-- **Operational vector AWGN channel capacity bound**: for any independent square-integrable input
`X` satisfying `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_pow` (`0 ≤ P_pow`) and zero-mean Gaussian noise
`W ~ N(0, SigmaW)` (`SigmaW.PosDef`),
`I_P(X; X + W) ≤ ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_pow)`. -/
theorem mutualInfoRV_add_gaussian_le_awgnChannelCapacity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W : Ω → EuclideanSpace ℝ ι}
    (hindep : IndepFun X W P) (hX2 : MemLp X 2 P) {SigmaW : Matrix ι ι ℝ}
    (hSigmaW : SigmaW.PosDef) (hW : P.map W = multivariateGaussian 0 SigmaW) {P_pow : ℝ}
    (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_pow) :
    mutualInfoRV X (fun ω ↦ X ω + W ω) P ≤
      ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_pow) := by
  have hmapX : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX2.aestronglyMeasurable.aemeasurable).2 hX2
  exact (mutualInfoRV_add_gaussian_le hindep hX2 hSigmaW hW).trans (ENNReal.ofReal_le_ofReal
    (half_log_det_add_div_le_awgnChannelCapacity hSigmaW
      (TauCeti.posSemidef_covMatrix (P.map X) hmapX)
      (trace_covMatrix_map_le_of_integral_norm_sq_le hX2 hpow)))

/-- **Operational Gaussian capacity achievability (input law)**: for every `0 ≤ P_pow`, there exists
a centered multivariate Gaussian probability measure `μX` on `EuclideanSpace ℝ ι` with second moment
`∫ x, ‖x‖ ^ 2 ∂μX = P_pow` achieving
`2⁻¹ * Real.log ((TauCeti.covMatrix μX + SigmaW).det / SigmaW.det) =
awgnChannelCapacity SigmaW hSigmaW P_pow`. -/
theorem exists_multivariateGaussian_achieves_awgnChannelCapacity (SigmaW : Matrix ι ι ℝ)
    (hSigmaW : SigmaW.PosDef) {P_pow : ℝ} (hP : 0 ≤ P_pow) :
    ∃ (μX : Measure (EuclideanSpace ℝ ι)) (SigmaX : Matrix ι ι ℝ),
      SigmaX.PosSemidef ∧ μX = multivariateGaussian 0 SigmaX ∧
      (∫ x, ‖x‖ ^ 2 ∂μX = P_pow) ∧
      2⁻¹ * Real.log ((TauCeti.covMatrix μX + SigmaW).det / SigmaW.det) =
        awgnChannelCapacity SigmaW hSigmaW P_pow := by
  let U : Matrix ι ι ℝ := (hSigmaW.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hSigmaW.isHermitian.eigenvalues
  let p : ι → ℝ := awgnWaterfillingPower SigmaW hSigmaW P_pow
  let SigmaX : Matrix ι ι ℝ := U * Matrix.diagonal p * star U
  have hU_tr' : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hSigmaX : SigmaX.PosSemidef := by
    have hD : (Matrix.diagonal p).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ awgnWaterfillingPower_nonneg SigmaW hSigmaW P_pow i
    simpa [SigmaX, hU_tr'] using hD.mul_mul_conjTranspose_same U
  let μX : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 SigmaX
  have hmul_U : star U * U = 1 := Unitary.coe_star_mul_self hSigmaW.isHermitian.eigenvectorUnitary
  obtain ⟨_, hdetW, hdet_sum0⟩ := spectral_diag_det SigmaW SigmaX hSigmaW
  have htraceX : SigmaX.trace = P_pow := by
    dsimp only [SigmaX]
    rw [Matrix.trace_mul_cycle, hmul_U, Matrix.one_mul, Matrix.trace_diagonal]
    exact sum_awgnWaterfillingPower SigmaW hSigmaW hP
  have hcov : TauCeti.covMatrix μX = SigmaX := covMatrix_multivariateGaussian 0 hSigmaX
  have hmom2 : ∫ x, ‖x‖ ^ 2 ∂μX = P_pow := by
    have h1 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      μX IsGaussian.memLp_two_id 0
    simp only [sub_zero, μX, integral_id_multivariateGaussian, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
    rw [h1, hcov, htraceX]
  have hdet_sum : (SigmaX + SigmaW).det = ∏ i : ι, (p i + ev i) := by
    have hconj : star U * SigmaX * U = Matrix.diagonal p := by
      calc star U * (U * Matrix.diagonal p * star U) * U
          = (star U * U) * Matrix.diagonal p * (star U * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal p := by rw [hmul_U, Matrix.one_mul, Matrix.mul_one]
    rw [hdet_sum0, hconj, show Matrix.diagonal p + Matrix.diagonal ev =
      Matrix.diagonal (fun i ↦ p i + ev i) by ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.det_diagonal]
  have hratio : (SigmaX + SigmaW).det / SigmaW.det = ∏ i : ι, (1 + p i / ev i) := by
    rw [hdet_sum, hdetW, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hevi : ev i ≠ 0 := (hSigmaW.eigenvalues_pos i).ne'
    dsimp only [ev] at hevi ⊢; field_simp [hevi]; ring
  have hpos_terms : ∀ i : ι, 0 < 1 + p i / ev i := fun i ↦ by
    linarith [div_nonneg (awgnWaterfillingPower_nonneg SigmaW hSigmaW P_pow i)
      (hSigmaW.eigenvalues_pos i).le]
  refine ⟨μX, SigmaX, hSigmaX, rfl, hmom2, ?_⟩
  rw [hcov, hratio, Real.log_prod fun i _ ↦ (hpos_terms i).ne', Finset.mul_sum]; rfl

/-- **Operational Gaussian capacity achievability (channel random variables)**: for every
`0 ≤ P_pow`, there exist independent centered Gaussian random vectors `X, W` on a probability
space satisfying `P.map X = multivariateGaussian 0 SigmaX` (`SigmaX.PosSemidef`),
`P.map W = multivariateGaussian 0 SigmaW`, `∫ ω, ‖X ω‖ ^ 2 ∂P = P_pow`, and
`mutualInfoRV X (fun ω ↦ X ω + W ω) P =`
`ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_pow)`. -/
theorem exists_rv_achieves_awgnChannelCapacity (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : 0 ≤ P_pow) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W : Ω → EuclideanSpace ℝ ι),
      IndepFun X W P ∧ MemLp X 2 P ∧
      (∃ SigmaX : Matrix ι ι ℝ, SigmaX.PosSemidef ∧ P.map X = multivariateGaussian 0 SigmaX) ∧
      P.map W = multivariateGaussian 0 SigmaW ∧
      (∫ ω, ‖X ω‖ ^ 2 ∂P = P_pow) ∧
      mutualInfoRV X (fun ω ↦ X ω + W ω) P =
        ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_pow) := by
  obtain ⟨μX, SigmaX, hSigmaX, hμX_eq, hmom2, hcap⟩ :=
    exists_multivariateGaussian_achieves_awgnChannelCapacity SigmaW hSigmaW hP
  have : IsProbabilityMeasure μX := hμX_eq ▸ inferInstance
  let Ω := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  let P : Measure Ω := μX.prod (multivariateGaussian 0 SigmaW)
  have hindep : IndepFun (Prod.fst : Ω → EuclideanSpace ℝ ι) Prod.snd P :=
    indepFun_prod (μ := μX) (ν := multivariateGaussian 0 SigmaW)
      (measurable_id : Measurable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) measurable_id
  have hmapX : P.map Prod.fst = μX := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmapW : P.map Prod.snd = multivariateGaussian 0 SigmaW := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hX2 : MemLp (Prod.fst : Ω → EuclideanSpace ℝ ι) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (hmapX ▸ hμX_eq ▸ IsGaussian.memLp_two_id)
  have hpow : ∫ ω, ‖(Prod.fst : Ω → EuclideanSpace ℝ ι) ω‖ ^ 2 ∂P = P_pow := by
    rw [← hmom2, ← hmapX]
    exact (integral_map measurable_fst.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hmi : mutualInfoRV (Prod.fst : Ω → EuclideanSpace ℝ ι) (fun ω ↦ ω.1 + ω.2) P =
      ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_pow) := by
    rw [mutualInfoRV_add_gaussian_eq_of_isGaussian hindep hX2 hSigmaX (hmapX.trans hμX_eq)
      hSigmaW hmapW, show SigmaX = TauCeti.covMatrix μX by
        rw [hμX_eq, covMatrix_multivariateGaussian 0 hSigmaX], hcap]
  exact ⟨Ω, inferInstance, P, inferInstance, Prod.fst, Prod.snd, hindep, hX2,
    ⟨SigmaX, hSigmaX, hmapX.trans hμX_eq⟩, hmapW, hpow, hmi⟩

/-- **AM–GM lower bound on normalized channel capacity (natural base)**: for `0 ≤ P_pow`,
`SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) /
(P_pow / (Fintype.card ι : ℝ) + SigmaW.trace / (Fintype.card ι : ℝ)) ≤
Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_pow / (Fintype.card ι : ℝ))`. -/
theorem amgm_awgnChannelCapacity_le_exp (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : 0 ≤ P_pow) :
    SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) /
        (P_pow / (Fintype.card ι : ℝ) + SigmaW.trace / (Fintype.card ι : ℝ)) ≤
      Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_pow / (Fintype.card ι : ℝ)) := by
  let ev : ι → ℝ := hSigmaW.isHermitian.eigenvalues
  let p : ι → ℝ := awgnWaterfillingPower SigmaW hSigmaW P_pow
  let n : ℝ := (Fintype.card ι : ℝ)
  have hp_nn : ∀ i : ι, 0 ≤ p i := awgnWaterfillingPower_nonneg SigmaW hSigmaW P_pow
  have hev_pos : ∀ i : ι, 0 < ev i := hSigmaW.eigenvalues_pos
  have ha_pos : ∀ i : ι, 0 < p i + ev i := fun i ↦ add_pos_of_nonneg_of_pos (hp_nn i) (hev_pos i)
  have hamgm := geom_mean_univ_le_arith_mean (fun i ↦ p i + ev i) fun i ↦ (ha_pos i).le
  have htrW : ∑ i : ι, ev i = SigmaW.trace := by
    simpa [ev] using hSigmaW.isHermitian.trace_eq_sum_eigenvalues.symm
  rw [show (∑ i : ι, (p i + ev i)) / (Fintype.card ι : ℝ) =
      P_pow / (Fintype.card ι : ℝ) + SigmaW.trace / (Fintype.card ι : ℝ) by
    rw [Finset.sum_add_distrib, sum_awgnWaterfillingPower SigmaW hSigmaW hP,
      htrW, add_div]] at hamgm
  have hdetW : SigmaW.det = ∏ i : ι, ev i := by
    simpa [ev] using hSigmaW.isHermitian.det_eq_prod_eigenvalues
  have hprod_pos : 0 < ∏ i : ι, (p i + ev i) := Finset.prod_pos fun i _ ↦ ha_pos i
  have hdetW_pos : 0 < SigmaW.det := hSigmaW.det_pos
  have hexp_eq : Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_pow / n) =
      SigmaW.det ^ (1 / n) / (∏ i : ι, (p i + ev i)) ^ (1 / n) := by
    have hlog_sum : -2 * awgnChannelCapacity SigmaW hSigmaW P_pow / n =
        (1 / n) * ∑ i : ι, Real.log (ev i / (p i + ev i)) := by
      rw [mul_div_right_comm, awgnChannelCapacity_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hevi : ev i ≠ 0 := (hev_pos i).ne'
      rw [show 1 + p i / ev i = (p i + ev i) / ev i by field_simp [hevi]; ring,
        Real.log_div (ha_pos i).ne' hevi, Real.log_div hevi (ha_pos i).ne']; ring
    have hlog_prod : ∑ i : ι, Real.log (ev i / (p i + ev i)) =
        Real.log (SigmaW.det / ∏ i : ι, (p i + ev i)) := by
      rw [← Real.log_prod fun i _ ↦ (div_pos (hev_pos i) (ha_pos i)).ne',
        Finset.prod_div_distrib, hdetW]
    rw [hlog_sum, hlog_prod, ← Real.log_rpow (div_pos hdetW_pos hprod_pos),
      Real.exp_log (Real.rpow_pos_of_pos (div_pos hdetW_pos hprod_pos) _),
      Real.div_rpow hdetW_pos.le hprod_pos.le]
  rw [hexp_eq]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hdetW_pos.le _)
    (Real.rpow_pos_of_pos hprod_pos _) hamgm

/-- **AM–GM lower bound on normalized channel capacity (base 2)**: for `0 ≤ P_pow`,
`SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) /
(P_pow / (Fintype.card ι : ℝ) + SigmaW.trace / (Fintype.card ι : ℝ)) ≤
(2 : ℝ) ^ (-2 * awgnChannelCapacityBits SigmaW hSigmaW P_pow / (Fintype.card ι : ℝ))`. -/
theorem amgm_awgnChannelCapacityBits_le_rpow (SigmaW : Matrix ι ι ℝ) (hSigmaW : SigmaW.PosDef)
    {P_pow : ℝ} (hP : 0 ≤ P_pow) :
    SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) /
        (P_pow / (Fintype.card ι : ℝ) + SigmaW.trace / (Fintype.card ι : ℝ)) ≤
      (2 : ℝ) ^ (-2 * awgnChannelCapacityBits SigmaW hSigmaW P_pow / (Fintype.card ι : ℝ)) := by
  have hrpow :
      (2 : ℝ) ^ (-2 * awgnChannelCapacityBits SigmaW hSigmaW P_pow / (Fintype.card ι : ℝ)) =
        Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_pow / (Fintype.card ι : ℝ)) := by
    rw [awgnChannelCapacityBits_eq_div_log_two, Real.rpow_def_of_pos two_pos]
    congr 1; have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hlog2]
  rw [hrpow]; exact amgm_awgnChannelCapacity_le_exp SigmaW hSigmaW hP

/-- Exact equality in the AM–GM capacity bound when the noise covariance is isotropic
(`SigmaW = σw ^ 2 • 1` with `0 < σw`). -/
theorem amgm_awgnChannelCapacity_eq_of_smul_one {σw P_pow : ℝ} (hσw : 0 < σw) (hP : 0 ≤ P_pow)
    (hSigmaW : (σw ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) :
    Real.exp (-2 * awgnChannelCapacity (σw ^ 2 • (1 : Matrix ι ι ℝ)) hSigmaW P_pow /
        (Fintype.card ι : ℝ)) =
      (σw ^ 2 • (1 : Matrix ι ι ℝ)).det ^ (1 / (Fintype.card ι : ℝ)) /
        (P_pow / (Fintype.card ι : ℝ) +
          (σw ^ 2 • (1 : Matrix ι ι ℝ)).trace / (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [awgnChannelCapacity_smul_one hσw hP hSigmaW]
  have hexp_lhs : Real.exp (-2 * (n / 2 * Real.log (1 + P_pow / (n * σw ^ 2))) / n) =
      (1 + P_pow / (n * σw ^ 2))⁻¹ := by
    rw [show -2 * (n / 2 * Real.log (1 + P_pow / (n * σw ^ 2))) / n =
        -Real.log (1 + P_pow / (n * σw ^ 2)) by field_simp [hn.ne'],
      Real.exp_neg, Real.exp_log (by positivity)]
  have hdet_rhs : (σw ^ 2 • (1 : Matrix ι ι ℝ)).det ^ (1 / n) = σw ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    change (σw ^ 2) ^ (n * (1 / n)) = σw ^ 2
    rw [mul_one_div_cancel hn.ne', Real.rpow_one]
  have htrace_rhs : (σw ^ 2 • (1 : Matrix ι ι ℝ)).trace / n = σw ^ 2 := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_div_cancel_right₀ (σw ^ 2) hn.ne']
  rw [hexp_lhs, hdet_rhs, htrace_rhs]; field_simp [hn.ne', hσw.ne']; ring

/-- **End-to-end vector MMSE trace bound across an additive Gaussian channel**: for a zero-mean
Gaussian source `M ~ N(0, SigmaM)` (`SigmaM.PosDef`), channel input `X` (`MemLp X 2 P`,
`∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_tx`), independent Gaussian noise `W ~ N(0, SigmaW)` (`SigmaW.PosDef`,
`IndepFun (fun ω ↦ (M ω, X ω)) W P`), and measurable receiver map
`dec : EuclideanSpace ℝ ι → β`, the conditional expectation
`U = P[M | MeasurableSpace.comap (fun ω ↦ dec (X ω + W ω)) inferInstance]` satisfies
`(TauCeti.covMatrix (P.map U)).trace ≤ SigmaM.trace - (Fintype.card ι : ℝ) ^ 2 *
SigmaM.det ^ (1 / (Fintype.card ι : ℝ)) * SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) /
(P_tx + SigmaW.trace)`. -/
theorem trace_covMatrix_condExp_le_awgn_mmse_bound {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {M X W : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) (hX_meas : Measurable X)
    (hW_meas : Measurable W) (hX2 : MemLp X 2 P) {SigmaM SigmaW : Matrix ι ι ℝ}
    (hSigmaM : SigmaM.PosDef) (hSigmaW : SigmaW.PosDef)
    (hM : P.map M = multivariateGaussian 0 SigmaM)
    (hW : P.map W = multivariateGaussian 0 SigmaW)
    (hindep : IndepFun (fun ω ↦ (M ω, X ω)) W P) {dec : EuclideanSpace ℝ ι → β}
    (hdec : Measurable dec) {P_tx : ℝ} (hpow : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ P_tx) :
    let Y := fun ω ↦ dec (X ω + W ω)
    let U := P[M | MeasurableSpace.comap Y inferInstance]
    (TauCeti.covMatrix (P.map U)).trace ≤
      SigmaM.trace - (Fintype.card ι : ℝ) ^ 2 * SigmaM.det ^ (1 / (Fintype.card ι : ℝ)) *
        SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) / (P_tx + SigmaW.trace) := by
  intro Y U
  -- Step 1: Bound the mutual information `I(M; Y)` by channel capacity `C(SigmaW, P_tx)`.
  have hP_tx_nn : 0 ≤ P_tx := (integral_nonneg fun _ ↦ sq_nonneg _).trans hpow
  have hY_meas : Measurable Y := hdec.comp (hX_meas.add hW_meas)
  have hmapX : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX2.aestronglyMeasurable.aemeasurable).2 hX2
  have hmi_prod :
      mutualInfoRV (fun ω ↦ (M ω, X ω)) (fun ω ↦ X ω + W ω) P ≤
        ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_tx) :=
    (mutualInfoRV_prod_add_gaussian_le hM_meas hX_meas hX2 hSigmaW hW hindep).trans
      (ENNReal.ofReal_le_ofReal (half_log_det_add_div_le_awgnChannelCapacity hSigmaW
        (TauCeti.posSemidef_covMatrix (P.map X) hmapX)
        (trace_covMatrix_map_le_of_integral_norm_sq_le hX2 hpow)))
  have hmi_le : mutualInfoRV M Y P ≤ ENNReal.ofReal (awgnChannelCapacity SigmaW hSigmaW P_tx) :=
    (mutualInfoRV_comp_le (hM_meas.prodMk hX_meas).aemeasurable
      (hX_meas.add hW_meas).aemeasurable measurable_fst hdec).trans hmi_prod
  -- Step 2: Apply Donsker–Varadhan, AM–GM capacity bound, and Hadamard–Fischer to `SigmaE`.
  have hU_meas : Measurable[MeasurableSpace.comap Y inferInstance] U :=
    stronglyMeasurable_condExp.measurable
  have hU2 : MemLp U 2 P := memLp_condExp_comap hM_meas hM Y
  let E : Ω → EuclideanSpace ℝ ι := fun ω ↦ M ω - U ω
  have hE_meas : Measurable E := hM_meas.sub (hU_meas.mono hY_meas.comap_le le_rfl)
  have hM2 : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mp
      (hM ▸ IsGaussian.memLp_two_id)
  have hmapE : MemLp id 2 (P.map E) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hE_meas.aemeasurable).2 (hM2.sub hU2)
  let SigmaE := TauCeti.covMatrix (P.map E)
  have hSigmaE : SigmaE.PosSemidef := TauCeti.posSemidef_covMatrix (P.map E) hmapE
  have hdv := det_covMatrix_sub_ge_of_mutualInfoRV_le hM_meas hSigmaM hM hY_meas hU_meas hU2
    (awgnChannelCapacity_nonneg SigmaW hSigmaW P_tx) hmi_le
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hdetE_nn : 0 ≤ SigmaE.det :=
    le_trans (mul_nonneg hSigmaM.det_pos.le (Real.exp_pos _).le) hdv
  have hrpow_dv :
      SigmaM.det ^ (1 / n) * Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_tx / n) ≤
        SigmaE.det ^ (1 / n) := by
    have h1 := Real.rpow_le_rpow (mul_nonneg hSigmaM.det_pos.le (Real.exp_pos _).le) hdv
      (div_nonneg zero_le_one hn.le)
    rw [Real.mul_rpow hSigmaM.det_pos.le (Real.exp_pos _).le, ← Real.exp_mul,
      show (-2 * awgnChannelCapacity SigmaW hSigmaW P_tx) * (1 / n) =
        -2 * awgnChannelCapacity SigmaW hSigmaW P_tx / n by ring] at h1
    exact h1
  have hcomb1 : SigmaM.det ^ (1 / n) * SigmaW.det ^ (1 / n) / (P_tx / n + SigmaW.trace / n) ≤
      SigmaE.det ^ (1 / n) := by
    have hmul := mul_le_mul_of_nonneg_left (amgm_awgnChannelCapacity_le_exp SigmaW hSigmaW hP_tx_nn)
      (Real.rpow_nonneg hSigmaM.det_pos.le (1 / n))
    rw [← mul_div_assoc] at hmul; exact hmul.trans hrpow_dv
  have hhad_amgm : SigmaE.det ^ (1 / n) ≤ SigmaE.trace / n :=
    (Real.rpow_le_rpow hdetE_nn hSigmaE.det_le_prod_diag_of_fischer
      (div_nonneg zero_le_one hn.le)).trans
      (geom_mean_univ_le_arith_mean (fun i ↦ SigmaE i i) fun _ ↦ hSigmaE.diag_nonneg)
  -- Step 3: Recover the trace lower bound on `SigmaE` and subtract from `SigmaM.trace`.
  have hchain := hcomb1.trans hhad_amgm
  have htraceE_ge : n ^ 2 * SigmaM.det ^ (1 / n) * SigmaW.det ^ (1 / n) / (P_tx + SigmaW.trace) ≤
      SigmaE.trace := by
    have hden_pos : 0 < P_tx + SigmaW.trace := add_pos_of_nonneg_of_pos hP_tx_nn hSigmaW.trace_pos
    rw [show SigmaM.det ^ (1 / n) * SigmaW.det ^ (1 / n) / (P_tx / n + SigmaW.trace / n) =
      n * SigmaM.det ^ (1 / n) * SigmaW.det ^ (1 / n) / (P_tx + SigmaW.trace) by
        field_simp [hn.ne', hden_pos.ne']] at hchain
    have hmul_n := mul_le_mul_of_nonneg_left hchain hn.le
    rw [show n * (n * SigmaM.det ^ (1 / n) * SigmaW.det ^ (1 / n) / (P_tx + SigmaW.trace)) =
        n ^ 2 * SigmaM.det ^ (1 / n) * SigmaW.det ^ (1 / n) / (P_tx + SigmaW.trace) by ring,
      mul_div_cancel₀ _ hn.ne'] at hmul_n
    exact hmul_n
  have hdecomp := trace_covMatrix_condExp_add_trace_covMatrix_sub hM_meas hSigmaM hM hY_meas
  dsimp only at hdecomp
  change (TauCeti.covMatrix (P.map U)).trace + SigmaE.trace = SigmaM.trace at hdecomp
  linarith

/-- Deterministic-encoder specialization of `trace_covMatrix_condExp_le_awgn_mmse_bound` for
`X = enc ∘ M` and direct channel observation `Y = fun ω ↦ enc (M ω) + W ω`. -/
theorem trace_covMatrix_condExp_le_awgn_mmse_bound_of_comp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M W : Ω → EuclideanSpace ℝ ι} (hM_meas : Measurable M) (hW_meas : Measurable W)
    {enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (henc : Measurable enc)
    (hX2 : MemLp (enc ∘ M) 2 P) {SigmaM SigmaW : Matrix ι ι ℝ} (hSigmaM : SigmaM.PosDef)
    (hSigmaW : SigmaW.PosDef) (hM : P.map M = multivariateGaussian 0 SigmaM)
    (hW : P.map W = multivariateGaussian 0 SigmaW) (hindep : IndepFun M W P)
    {P_tx : ℝ} (hpow : ∫ ω, ‖enc (M ω)‖ ^ 2 ∂P ≤ P_tx) :
    let Y := fun ω ↦ enc (M ω) + W ω
    let U := P[M | MeasurableSpace.comap Y inferInstance]
    (TauCeti.covMatrix (P.map U)).trace ≤
      SigmaM.trace - (Fintype.card ι : ℝ) ^ 2 * SigmaM.det ^ (1 / (Fintype.card ι : ℝ)) *
        SigmaW.det ^ (1 / (Fintype.card ι : ℝ)) / (P_tx + SigmaW.trace) :=
  trace_covMatrix_condExp_le_awgn_mmse_bound hM_meas (henc.comp hM_meas) hW_meas hX2 hSigmaM
    hSigmaW hM hW (hindep.comp (measurable_id.prodMk henc) measurable_id) measurable_id hpow

end WaterfillingCapacity

/-! ### 2. Concrete `Fin 2` Witness -/

section FinTwoWitnesses

private lemma map_toEuclideanLin_stdGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ)).map
        (fun ω ↦ A.toEuclideanLin ω) =
      multivariateGaussian 0 (A * (1 : Matrix κ κ ℝ) * A.transpose) := by
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ κ) Matrix.PosSemidef.one A 0
  simp only [add_zero, map_zero] at h1
  rw [multivariateGaussian_zero_one, ← multivariateGaussian_zero_one, h1]

/-- **Concrete `Fin 2` isotropic-noise witness achieving exact equality in AM–GM and MMSE trace
bounds**: on `Ω = EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)` with standard Gaussian law `P = N(0, I₄)`,
splitting coordinates into source `M ~ N(0, I₂)` and noise `W ~ N(0, I₂)` with uncoded transmission
`X = M` (power `P_tx = 2`) and `Y = X + W` yields conditional expectation
`U = P[M | σ(Y)] =ᵐ 2⁻¹ • Y` with `(TauCeti.covMatrix (P.map U)).trace = 1`, attaining exact
equality in `amgm_awgnChannelCapacity_le_exp` (`1 / 2 = 1 / 2`) and
`trace_covMatrix_condExp_le_awgn_mmse_bound` (`1 = 1`). -/
theorem exists_awgn_isotropic_mmse_equality_witness_fin2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M X W : Ω → EuclideanSpace ℝ (Fin 2)) (SigmaM SigmaW : Matrix (Fin 2) (Fin 2) ℝ)
      (_ : SigmaM.PosDef) (hSigmaW : SigmaW.PosDef) (P_tx : ℝ),
      0 < P_tx ∧ P_tx = 2 ∧ SigmaM = 1 ∧ SigmaW = 1 ∧ X = M ∧
      Measurable M ∧ Measurable X ∧ Measurable W ∧ MemLp X 2 P ∧
      P.map M = multivariateGaussian 0 SigmaM ∧ P.map W = multivariateGaussian 0 SigmaW ∧
      IndepFun (fun ω ↦ (M ω, X ω)) W P ∧
      (∫ ω, ‖X ω‖ ^ 2 ∂P = P_tx) ∧
      Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_tx / (Fintype.card (Fin 2) : ℝ)) =
        2⁻¹ ∧
      Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW P_tx / (Fintype.card (Fin 2) : ℝ)) =
        SigmaW.det ^ (1 / (Fintype.card (Fin 2) : ℝ)) /
          (P_tx / (Fintype.card (Fin 2) : ℝ) + SigmaW.trace / (Fintype.card (Fin 2) : ℝ)) ∧
      (TauCeti.covMatrix (P.map (P[M | MeasurableSpace.comap (fun ω ↦ X ω + W ω)
        inferInstance]))).trace = 1 ∧
      (TauCeti.covMatrix (P.map (P[M | MeasurableSpace.comap (fun ω ↦ X ω + W ω)
        inferInstance]))).trace =
        SigmaM.trace - (Fintype.card (Fin 2) : ℝ) ^ 2 *
          SigmaM.det ^ (1 / (Fintype.card (Fin 2) : ℝ)) *
          SigmaW.det ^ (1 / (Fintype.card (Fin 2) : ℝ)) / (P_tx + SigmaW.trace) := by
  -- Step 1: Build independent `M, W ~ N(0, I₂)` by splitting `N(0, I₄)` coordinates.
  let Ω := EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)
  let P : Measure Ω := multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
  let A : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i j ↦ Sum.elim (fun k ↦ if i = k then (1 : ℝ) else 0) (fun _ ↦ 0) j
  let B : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.of fun i j ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ if i = k then (1 : ℝ) else 0) j
  let M : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ A.toEuclideanLin ω
  let W : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ B.toEuclideanLin ω
  have hM_meas : Measurable M := by fun_prop
  have hW_meas : Measurable W := by fun_prop
  let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := 1
  let SigmaW : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hSigmaM : SigmaM.PosDef := Matrix.PosDef.one
  have hSigmaW : SigmaW.PosDef := Matrix.PosDef.one
  have hAA : A * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * A.transpose = SigmaM := by
    rw [Matrix.mul_one]; ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [A, SigmaM, Fintype.sum_sum_type]
  have hBB : B * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * B.transpose = SigmaW := by
    rw [Matrix.mul_one]; ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [B, SigmaW, Fintype.sum_sum_type]
  have hAB : A * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) * B.transpose = 0 := by
    rw [Matrix.mul_one]; ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp [A, B, Fintype.sum_sum_type]
  have hM_map : P.map M = multivariateGaussian 0 SigmaM :=
    (map_toEuclideanLin_stdGaussian A).trans (by rw [hAA])
  have hW_map : P.map W = multivariateGaussian 0 SigmaW :=
    (map_toEuclideanLin_stdGaussian B).trans (by rw [hBB])
  have hX2 : MemLp M 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mp
      (hM_map ▸ IsGaussian.memLp_two_id)
  have hind_MW : IndepFun M W P :=
    (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff
      (0 : Ω) Matrix.PosSemidef.one A B).mpr hAB
  have hindep : IndepFun (fun ω ↦ (M ω, M ω)) W P :=
    hind_MW.comp (measurable_id.prodMk measurable_id) measurable_id
  -- Step 2: Check uncoded power `P_tx = 2` and isotropic AM–GM equality (`2⁻¹ = 2⁻¹`).
  have hpow : ∫ ω, ‖M ω‖ ^ 2 ∂P = 2 := by
    have h1 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) SigmaM)
      IsGaussian.memLp_two_id 0
    simp only [sub_zero, integral_id_multivariateGaussian, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one, SigmaM, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat] at h1
    rw [← h1, ← hM_map]
    exact (integral_map hM_meas.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hamgm_eq :
      Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW 2 / (Fintype.card (Fin 2) : ℝ)) =
      SigmaW.det ^ (1 / (Fintype.card (Fin 2) : ℝ)) /
        (2 / (Fintype.card (Fin 2) : ℝ) + SigmaW.trace / (Fintype.card (Fin 2) : ℝ)) := by
    have hSigmaW1 : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
      simpa [SigmaW] using hSigmaW
    have h2 := amgm_awgnChannelCapacity_eq_of_smul_one one_pos (by norm_num : (0 : ℝ) ≤ 2) hSigmaW1
    convert h2 using 2 <;> simp [SigmaW]
  have hamgm_half :
      Real.exp (-2 * awgnChannelCapacity SigmaW hSigmaW 2 / (Fintype.card (Fin 2) : ℝ)) = 2⁻¹ := by
    refine hamgm_eq.trans ?_
    simp only [SigmaW, Matrix.det_one, Real.one_rpow, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat]
    norm_num
  -- Step 3: Prove `M - W` is independent of `Y = M + W`, giving `P[M | σ(Y)] =ᵐ 2⁻¹ • Y`.
  let Y : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ M ω + W ω
  have hY_meas : Measurable Y := by fun_prop
  have hdiff_eq : M - W = fun ω ↦ (A - B).toEuclideanLin ω := by
    ext ω i; simp [M, W, Matrix.toLpLin_apply]
  have hsum_eq : Y = fun ω ↦ (A + B).toEuclideanLin ω := by
    ext ω i; simp [Y, M, W, Matrix.toLpLin_apply]
  have hAB_orth : (A - B) * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
      (A + B).transpose = 0 := by
    rw [Matrix.mul_one]; ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B, Fintype.sum_sum_type]
  have hind_diff : IndepFun (M - W) Y P := by
    rw [hdiff_eq, hsum_eq]
    exact (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff
      (0 : Ω) Matrix.PosSemidef.one (A - B) (A + B)).mpr hAB_orth
  have hM_int : Integrable M P :=
    (integrable_map_measure aestronglyMeasurable_id hM_meas.aemeasurable).mp
      (hM_map ▸ IsGaussian.integrable_id)
  have hW_int : Integrable W P :=
    (integrable_map_measure aestronglyMeasurable_id hW_meas.aemeasurable).mp
      (hW_map ▸ IsGaussian.integrable_id)
  have hmean_diff : ∫ ω, (M - W) ω ∂P = 0 := by
    have hEM : ∫ ω, M ω ∂P = 0 := by
      simpa [hM_map] using (integral_map (μ := P) hM_meas.aemeasurable aestronglyMeasurable_id).symm
    have hEW : ∫ ω, W ω ∂P = 0 := by
      simpa [hW_map] using (integral_map (μ := P) hW_meas.aemeasurable aestronglyMeasurable_id).symm
    exact (integral_sub hM_int hW_int).trans (by rw [hEM, hEW, sub_self])
  have hcond_diff : P[M - W | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    have h1 := condExp_indep_eq
      (Measurable.comap_le (by fun_prop : Measurable (M - W))) hY_meas.comap_le
      (Measurable.stronglyMeasurable (comap_measurable (M - W))) hind_diff
    filter_upwards [h1] with ω hω; rw [hω, hmean_diff]; rfl
  have hM_split : M = (2⁻¹ : ℝ) • (M + W) + (2⁻¹ : ℝ) • (M - W) := by
    ext ω i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply]; ring
  have hcond_Y : P[(2⁻¹ : ℝ) • (M + W) | MeasurableSpace.comap Y inferInstance] =
      (2⁻¹ : ℝ) • (M + W) :=
    condExp_of_stronglyMeasurable hY_meas.comap_le
      ((Measurable.stronglyMeasurable (comap_measurable Y)).const_smul (2⁻¹ : ℝ))
      ((hM_int.add hW_int).smul _)
  have hU_ae : P[M | MeasurableSpace.comap Y inferInstance] =ᵐ[P] (2⁻¹ : ℝ) • Y := by
    rw [hM_split]
    filter_upwards [condExp_add ((hM_int.add hW_int).smul (2⁻¹ : ℝ))
      ((hM_int.sub hW_int).smul (2⁻¹ : ℝ)) (MeasurableSpace.comap Y inferInstance),
      condExp_smul (2⁻¹ : ℝ) (M - W) (MeasurableSpace.comap Y inferInstance),
      hcond_diff] with ω hadd hsmul h0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hadd hsmul h0 ⊢
    rw [hadd, hcond_Y, hsmul, h0, smul_zero, add_zero]; rfl
  -- Step 4: Compute `P.map U = N(0, 2⁻¹ • I₂)` and verify MMSE trace equality `1 = 1`.
  have hmap_U : P.map (P[M | MeasurableSpace.comap Y inferInstance]) =
      multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Measure.map_congr hU_ae]
    have hY_map : P.map Y = (P.map (fun ω ↦ (M ω, W ω))).map (fun p ↦ p.1 + p.2) :=
      (AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        (hM_meas.aemeasurable.prodMk hW_meas.aemeasurable)).symm
    have hY_law : P.map Y = multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hY_map, hind_MW.map_prod_eq_prod_map_map hM_meas.aemeasurable hW_meas.aemeasurable,
        ← Measure.conv, hM_map, hW_map, multivariateGaussian_conv_multivariateGaussian 0 0
          Matrix.PosSemidef.one Matrix.PosSemidef.one, add_zero, two_smul]
    have hsmul_map : P.map ((2⁻¹ : ℝ) • Y) = (P.map Y).map (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2)) + (2⁻¹ : ℝ) • z) := by
      rw [Measure.map_map (by fun_prop) hY_meas]; congr 1; ext ω; simp
    rw [hsmul_map, hY_law, map_add_smul_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)) 0 (2⁻¹ : ℝ)]
    simp only [smul_zero, add_zero, smul_smul]; norm_num
  have hpsd_half : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have htrace_lhs :
      (TauCeti.covMatrix (P.map (P[M | MeasurableSpace.comap Y inferInstance]))).trace = 1 := by
    rw [hmap_U, covMatrix_multivariateGaussian 0 hpsd_half, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  have htrace_rhs : SigmaM.trace - (Fintype.card (Fin 2) : ℝ) ^ 2 *
      SigmaM.det ^ (1 / (Fintype.card (Fin 2) : ℝ)) *
      SigmaW.det ^ (1 / (Fintype.card (Fin 2) : ℝ)) / (2 + SigmaW.trace) = 1 := by
    simp only [SigmaM, SigmaW, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one,
      Real.one_rpow]
    norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, M, M, W, SigmaM, SigmaW, hSigmaM, hSigmaW, 2,
    by norm_num, rfl, rfl, rfl, rfl, hM_meas, hM_meas, hW_meas, hX2, hM_map, hW_map, hindep, hpow,
    hamgm_half, hamgm_eq, htrace_lhs, htrace_lhs.trans htrace_rhs.symm⟩

end FinTwoWitnesses

end PaperLib.InformationTheory
