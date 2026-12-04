module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.PeriodicModel
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Periodic Collar Bounds and Exact Weyl Counting on Cubes

Establishes small-volume periodic collar bounds and exact Weyl singular-value asymptotics on open
cubes $Q^\circ_{c, L} \subseteq \mathbb{R}^d$ ($d \ge 1$, $\tau > 0$) for homogeneous operator
multipliers (`exists_collar_weakSchattenENorm_periodicCubeOperatorCLM_le` and
`periodicCubeAsymptotics_cutoffHomog`).

## Main declarations

- `MeasureTheory.Lp.exists_collar_weakSchattenENorm_periodicCubeOperatorCLM_le`
- `MeasureTheory.Lp.periodicCubeAsymptotics_cutoffHomog`
-/

public section
noncomputable section
open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ContDiff ENNReal
  FourierTransform InnerProduct InnerProductSpace lp NNReal Pointwise RealInnerProductSpace
  SchwartzMap Topology

namespace MeasureTheory.Lp

section PeriodicCube

private theorem inner_compLpL_toSpanSingleton {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v₁ v₂ : E) (f₁ f₂ : Lp ℂ 2 μ) :
    ⟪(toSpanSingleton ℂ v₁).compLpL 2 μ f₁, (toSpanSingleton ℂ v₂).compLpL 2 μ f₂⟫_ℂ =
      ⟪v₁, v₂⟫_ℂ * ⟪f₁, f₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [(toSpanSingleton ℂ v₁).coeFn_compLpL f₁,
    (toSpanSingleton ℂ v₂).coeFn_compLpL f₂] with x hx1 hx2
  rw [hx1, hx2, toSpanSingleton_apply, toSpanSingleton_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply]; ring

private theorem eq_of_forall_cubeFourierBasis {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {T₁ T₂ : Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) →L[ℂ] G}
    (h : ∀ k : Fin d → ℤ, T₁ (cubeFourierBasis c hL k) = T₂ (cubeFourierBasis c hL k)) :
    T₁ = T₂ := by
  ext1 f; have h1 := ((cubeFourierBasis c hL).hasSum_repr f).mapL T₁
  have h2 := ((cubeFourierBasis c hL).hasSum_repr f).mapL T₂
  have hcongr : (fun k ↦ T₁ ((cubeFourierBasis c hL).repr f k • cubeFourierBasis c hL k)) =
      (fun k ↦ T₂ ((cubeFourierBasis c hL).repr f k • cubeFourierBasis c hL k)) :=
    funext fun k ↦ by simp only [map_smul, h]
  rw [hcongr] at h1; exact h1.unique h2

private theorem exists_scalar_periodic_cwikel_le
    {d : ℕ} {s : ℝ} (hs_pos : 0 < s) (h2s_lt_d : 2 * s < (d : ℝ))
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S), volume S ≠ ⊤ →
        (indicatorMulCLM (F := ℂ) S hS ∘L
          (extendByZeroComapₗᵢ ℂ volume
            (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL
            (mkBoundedSeq (fun k ↦ (((1 + ‖intLatticePoint k‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
              (C := 1) fun k ↦ by
                rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                exact Real.rpow_le_one_of_one_le_of_nonpos
                  (by nlinarith [sq_nonneg ‖intLatticePoint k‖])
                  (by linarith))).weakSchattenENorm ((d : ℝ) / s) ≤
          ENNReal.ofReal (C₁ * (volume.real S) ^ (s / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.cast_pos.mp hd_pos)⟩
  let p₁ : ℝ := (d : ℝ) / s
  have hp₁_pos : 0 < p₁ := div_pos hd_pos hs_pos
  set I_unit : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖y‖ ^ (-2 * s)
  have hI_nonneg : 0 ≤ I_unit := setIntegral_nonneg measurableSet_ball fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  let K_box : ℝ := (2 * (1 + (d : ℝ))) ^ s * ((2 + √(d : ℝ)) ^ ((d : ℝ) - 2 * s) * I_unit + 1)
  have hK_box_pos : 0 < K_box := by positivity
  have hsum_le_R : ∀ {R : ℝ}, 1 ≤ R → ∀ F : Finset (Fin d → ℤ),
      (∀ k ∈ F, ‖intLatticePoint k‖ ≤ R) →
      ∑ k ∈ F, (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s) ≤ K_box * R ^ ((d : ℝ) - 2 * s) := by
    intro R hR F hF
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    let uCube : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      {x | ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}
    have hu_meas : ∀ k, MeasurableSet (uCube k) := fun k ↦ by
      have h : uCube k = ⋂ i : Fin d,
          (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := by
        ext x; simp [uCube]
      rw [h]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
    have hu_disj : ∀ k₁ k₂ : Fin d → ℤ, k₁ ≠ k₂ → Disjoint (uCube k₁) (uCube k₂) :=
      fun k₁ k₂ hne ↦ by
        rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
        have h1 : k₁ i < k₂ i + 1 := by exact_mod_cast lt_of_le_of_lt (hx₁ i).1 (hx₂ i).2
        have h2 : k₂ i < k₁ i + 1 := by exact_mod_cast lt_of_le_of_lt (hx₂ i).1 (hx₁ i).2
        omega
    have hu_vol : ∀ k, volume.real (uCube k) = 1 := fun k ↦ by
      have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' uCube k =
          Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := by
        ext y; simp [uCube]
      rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        (hu_meas k).nullMeasurableSet, hpre, volume_pi_pi]
      simp [Real.volume_Ico]
    have hu_sub : ∀ k ∈ F, uCube k ⊆ ball 0 ((2 + √(d : ℝ)) * R) := fun k hk x hx ↦ by
      have hdist : ‖x - intLatticePoint k‖ ≤ √(d : ℝ) := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ)) fun i _ ↦ ?_)
          |>.trans_eq (by simp))
        have h0 : 0 ≤ x i - (k i : ℝ) := sub_nonneg.mpr (hx i).1
        rw [PiLp.sub_apply, intLatticePoint_apply, Real.norm_of_nonneg h0]
        nlinarith [(hx i).2]
      rw [mem_ball_zero_iff]
      calc ‖x‖ ≤ ‖intLatticePoint k‖ + ‖x - intLatticePoint k‖ := by
            simpa using norm_add_le (intLatticePoint k) (x - intLatticePoint k)
        _ ≤ R + √(d : ℝ) := add_le_add (hF k hk) hdist
        _ < (2 + √(d : ℝ)) * R := by nlinarith [Real.sqrt_nonneg (d : ℝ)]
    set R' : ℝ := (2 + √(d : ℝ)) * R
    have hR'_pos : 0 < R' := by positivity
    have hint_R' : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-2 * s))
        (ball 0 R') volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
    have hae_ne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ≠ 0 := by
      rw [eventually_iff, mem_ae_iff, show {x : EuclideanSpace ℝ (Fin d) | x ≠ 0}ᶜ = {0} by
        ext x; simp]
      exact measure_singleton 0
    have hterm_int : ∀ k ∈ F, (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s) ≤
        (2 * (1 + (d : ℝ))) ^ s * ∫ x in uCube k, ‖x‖ ^ (-2 * s) := fun k hk ↦ by
      have hu_fin : volume (uCube k) ≠ ⊤ :=
        lt_of_le_of_lt (measure_mono (hu_sub k hk)) isBounded_ball.measure_lt_top |>.ne
      calc (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s)
          = ∫ _x in uCube k, (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s) := by
              rw [setIntegral_const, hu_vol k, one_smul]
        _ ≤ ∫ x in uCube k, (2 * (1 + (d : ℝ))) ^ s * ‖x‖ ^ (-2 * s) := by
              refine setIntegral_mono_ae_restrict (integrableOn_const (hs := hu_fin))
                ((hint_R'.mono_set (hu_sub k hk)).const_mul _) ?_
              change ∀ᵐ x ∂volume.restrict (uCube k), _
              rw [ae_restrict_iff' (hu_meas k)]
              filter_upwards [hae_ne0] with x hx0 hxu
              have hdist : ‖x - intLatticePoint k‖ ^ 2 ≤ (d : ℝ) := by
                rw [EuclideanSpace.real_norm_sq_eq]
                refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq
                  (by simp)
                rw [PiLp.sub_apply, intLatticePoint_apply]
                nlinarith [(hxu i).1, (hxu i).2]
              have hx_sq : ‖x‖ ^ 2 ≤ 2 * (1 + (d : ℝ)) * (1 + ‖intLatticePoint k‖ ^ 2) := by
                have htri : ‖x‖ ≤ ‖intLatticePoint k‖ + ‖x - intLatticePoint k‖ := by
                  simpa using norm_add_le (intLatticePoint k) (x - intLatticePoint k)
                nlinarith [pow_le_pow_left₀ (norm_nonneg x) htri 2, sq_nonneg ‖intLatticePoint k‖,
                  sq_nonneg (‖intLatticePoint k‖ - ‖x - intLatticePoint k‖)]
              have hrp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hx0)) hx_sq
                (neg_nonpos.mpr hs_pos.le)
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖x‖ 2,
                ← Real.rpow_mul (norm_nonneg x),
                show ((2 : ℕ) : ℝ) * (-s) = -2 * s by push_cast; ring] at hrp
              have hmul := mul_le_mul_of_nonneg_left hrp
                (Real.rpow_nonneg (by positivity : 0 ≤ 2 * (1 + (d : ℝ))) s)
              rwa [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
                one_mul] at hmul
        _ = (2 * (1 + (d : ℝ))) ^ s * ∫ x in uCube k, ‖x‖ ^ (-2 * s) :=
              integral_const_mul _ _
    have hscale_ball : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R', ‖x‖ ^ (-2 * s) =
        (R') ^ ((d : ℝ) - 2 * s) * I_unit := by
      rw [← integral_indicator measurableSet_ball]
      have hcomp := Measure.integral_comp_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        ((ball (0 : EuclideanSpace ℝ (Fin d)) R').indicator (fun x ↦ ‖x‖ ^ (-2 * s)))
        R' (hR := hR'_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
      have hcomp' : (∫ x : EuclideanSpace ℝ (Fin d),
          (ball 0 R').indicator (fun z ↦ ‖z‖ ^ (-2 * s)) x) =
          (R') ^ d * ∫ x : EuclideanSpace ℝ (Fin d),
            (ball 0 R').indicator (fun z ↦ ‖z‖ ^ (-2 * s)) (R' • x) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hR'_pos.ne'), one_mul]
      have hcongr : (∫ x : EuclideanSpace ℝ (Fin d),
          (ball 0 R').indicator (fun z ↦ ‖z‖ ^ (-2 * s)) (R' • x)) =
          ∫ x : EuclideanSpace ℝ (Fin d),
            (R') ^ (-2 * s) * (ball 0 1).indicator (fun z ↦ ‖z‖ ^ (-2 * s)) x := by
        refine integral_congr_ae (hae_ne0.mono fun x hx0 ↦ ?_)
        dsimp only
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        by_cases hx1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
        · have hxR' : R' • x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R' := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR'_pos.le]
            exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx1) hR'_pos).trans_eq (mul_one _)
          rw [Set.indicator_of_mem hxR', Set.indicator_of_mem hx1, norm_smul,
            Real.norm_of_nonneg hR'_pos.le, Real.mul_rpow hR'_pos.le hx_pos.le]
        · have hxR' : R' • x ∉ ball (0 : EuclideanSpace ℝ (Fin d)) R' := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR'_pos.le, not_lt]
            nlinarith [not_lt.mp (mem_ball_zero_iff.not.mp hx1)]
          simp [hxR', hx1]
      rw [hcomp', hcongr, integral_const_mul, integral_indicator measurableSet_ball,
        ← mul_assoc, ← Real.rpow_natCast R' d, ← Real.rpow_add hR'_pos]
      congr 2; ring
    calc ∑ k ∈ F, (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s)
        ≤ ∑ k ∈ F, (2 * (1 + (d : ℝ))) ^ s * ∫ x in uCube k, ‖x‖ ^ (-2 * s) :=
          Finset.sum_le_sum hterm_int
      _ = (2 * (1 + (d : ℝ))) ^ s * ∫ x in ⋃ k ∈ F, uCube k, ‖x‖ ^ (-2 * s) := by
          rw [← Finset.mul_sum, integral_biUnion_finset F (fun k _ ↦ hu_meas k)
            (fun _ _ _ _ hne ↦ hu_disj _ _ hne) fun k hk ↦ hint_R'.mono_set (hu_sub k hk)]
      _ ≤ (2 * (1 + (d : ℝ))) ^ s * ∫ x in ball 0 R', ‖x‖ ^ (-2 * s) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_R'
            (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (.of_forall (iUnion₂_subset hu_sub))) (by positivity)
      _ = (2 * (1 + (d : ℝ))) ^ s * ((2 + √(d : ℝ)) ^ ((d : ℝ) - 2 * s) * I_unit) *
            R ^ ((d : ℝ) - 2 * s) := by
          rw [hscale_ball]; dsimp [R']; rw [Real.mul_rpow (by positivity) hR_pos.le]; ring
      _ ≤ K_box * R ^ ((d : ℝ) - 2 * s) :=
          mul_le_mul_of_nonneg_right
            (by dsimp [K_box]; linarith [Real.rpow_pos_of_pos (by positivity :
              0 < 2 * (1 + (d : ℝ))) s]) (Real.rpow_nonneg hR_pos.le _)
  let C₁ : ℝ := 2 + √(L ^ (-(d : ℝ)) * K_box)
  refine ⟨C₁, by positivity, fun {S} hS hS_fin ↦ ?_⟩
  set w_seq := mkBoundedSeq (fun k : Fin d → ℤ ↦
    (((1 + ‖intLatticePoint k‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (C := 1) (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith [sq_nonneg ‖intLatticePoint k‖]) (by linarith))
  set T_per := indicatorMulCLM (F := ℂ) S hS ∘L
    (extendByZeroComapₗᵢ ℂ volume (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
    periodicFourierMultiplierCLM c hL w_seq
  rw [ContinuousLinearMap.weakSchattenENorm_of_pos hp₁_pos, iSup_le_iff]
  intro n
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hinv_p1 : 1 / p₁ = s / (d : ℝ) := one_div_div _ _
  rw [show (((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p₁) * (T_per.singularValue n : ℝ≥0∞)) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * (T_per.singularValue n : ℝ)) by
    rw [hinv_p1, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hn_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hvol0 : volume.real S = 0
  · have hS_ae0 : volume S = 0 := (measureReal_eq_zero_iff (h := hS_fin)).mp hvol0
    have hT0 : T_per = 0 := by
      dsimp only [T_per]
      rw [indicatorMulCLM_of_measure_eq_zero hS hS_ae0, zero_comp]
    rw [hT0, ContinuousLinearMap.zero_singularValue, NNReal.coe_zero, mul_zero, hvol0,
      Real.zero_rpow (div_pos hs_pos hd_pos).ne', mul_zero]
  have hvol_pos : 0 < volume.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol0)
  by_cases hcase : ((n + 1 : ℕ) : ℝ) ≤ volume.real S
  · have hnorm_le1 : (T_per.singularValue n : ℝ) ≤ 1 := by
      refine (NNReal.coe_le_coe.mpr (T_per.singularValue_le_nnnorm n)).trans ?_
      rw [coe_nnNorm]
      refine (opNorm_comp_le _ _).trans ?_
      have h1 : ‖indicatorMulCLM (μ := volume) (F := ℂ) S hS‖ ≤ 1 := norm_indicatorMulCLM_le hS
      have h2 : ‖(extendByZeroComapₗᵢ ℂ volume
          (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL w_seq‖ ≤ 1 := by
        refine (opNorm_comp_le _ _).trans ?_
        have he1 := (extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2)
          (measurableSet_openEuclideanCube c L)).norm_toContinuousLinearMap_le
        have he2 := (norm_periodicFourierMultiplierCLM_le c hL w_seq).trans
          (norm_mkBoundedSeq_le _ zero_le_one _)
        exact (mul_le_mul he1 he2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hrp := Real.rpow_le_rpow hn_pos.le hcase (div_nonneg hs_pos.le hd_pos.le)
    have hC1_ge : 1 ≤ C₁ := by
      dsimp [C₁]
      linarith [Real.sqrt_nonneg (L ^ (-(d : ℝ)) * K_box)]
    calc ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * (T_per.singularValue n : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hnorm_le1 (Real.rpow_nonneg hn_pos.le _)
      _ ≤ 1 * (volume.real S) ^ (s / (d : ℝ)) := by linarith
      _ ≤ C₁ * (volume.real S) ^ (s / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hC1_ge (Real.rpow_nonneg hvol_pos.le _)
  · push Not at hcase
    set R : ℝ := (((n + 1 : ℕ) : ℝ) / volume.real S) ^ (1 / (d : ℝ))
    have hR_ge1 : 1 ≤ R := Real.one_le_rpow ((one_le_div hvol_pos).mpr hcase.le) (by positivity)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
    classical
    let F_R : Finset (Fin d → ℤ) :=
      (latticeBox d ⌈R⌉₊).filter fun k ↦ ‖intLatticePoint k‖ ≤ R
    have hmem_FR : ∀ k : Fin d → ℤ, k ∈ F_R ↔ ‖intLatticePoint k‖ ≤ R := fun k ↦ by
      simp only [F_R, Finset.mem_filter, mem_latticeBox, and_iff_right_iff_imp]
      intro hk i
      have hle_i : |(k i : ℝ)| ≤ ‖intLatticePoint k‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intLatticePoint k) i
      exact_mod_cast (hle_i.trans hk).trans (Nat.le_ceil R)
    set w_lo := mkBoundedSeq (fun k : Fin d → ℤ ↦ if k ∈ F_R then w_seq k else 0)
      (C := 1) fun k ↦ by
        split_ifs
        · rw [mkBoundedSeq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by nlinarith [sq_nonneg ‖intLatticePoint k‖]) (by linarith)
        · simp
    set w_hi := mkBoundedSeq (fun k : Fin d → ℤ ↦ if k ∈ F_R then 0 else w_seq k)
      (C := R ^ (-s)) fun k ↦ by
        split_ifs with hk
        · rw [_root_.norm_zero]; exact Real.rpow_nonneg hR_pos.le _
        · have hgt : R < ‖intLatticePoint k‖ := not_le.mp ((hmem_FR k).not.mp hk)
          rw [mkBoundedSeq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s / 2)
              ≤ (R ^ 2) ^ (-s / 2) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR_pos)
                  (by nlinarith [pow_le_pow_left₀ hR_pos.le hgt.le 2]) (by linarith)
            _ = R ^ (-s) := by
                rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; congr 1; push_cast; ring
    have hw_add : w_seq = w_lo + w_hi := by
      ext k; simp only [lp.coeFn_add, Pi.add_apply, w_lo, w_hi, mkBoundedSeq_apply]
      by_cases hk : k ∈ F_R <;> simp [hk]
    set E_ext := (extendByZeroComapₗᵢ (E := ℂ) (p := 2) ℂ volume
      (measurableSet_openEuclideanCube c L)).toContinuousLinearMap
    set T_lo := indicatorMulCLM (F := ℂ) S hS ∘L E_ext ∘L periodicFourierMultiplierCLM c hL w_lo
    set T_hi := indicatorMulCLM (F := ℂ) S hS ∘L E_ext ∘L periodicFourierMultiplierCLM c hL w_hi
    have hT_split : T_per = T_lo + T_hi :=
      eq_of_forall_cubeFourierBasis c hL fun k ↦ by
        simp only [T_per, T_lo, T_hi, E_ext, comp_apply, add_apply,
          periodicFourierMultiplierCLM_cubeFourierBasis, hw_add, lp.coeFn_add, Pi.add_apply,
          add_smul, map_add]
    have hsv_add : (T_per.singularValue n : ℝ) ≤ (T_lo.singularValue n : ℝ) + ‖T_hi‖ := by
      have h1 := NNReal.coe_le_coe.mpr (T_lo.singularValue_add_index_le T_hi n 0)
      simpa [hT_split, ContinuousLinearMap.singularValue_zero] using h1
    have hThi_norm : ‖T_hi‖ ≤ R ^ (-s) := by
      refine (opNorm_comp_le _ _).trans ?_
      have h1 : ‖indicatorMulCLM (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (F := ℂ) S hS‖ ≤ 1 :=
        norm_indicatorMulCLM_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (F := ℂ) hS
      have h2 : ‖E_ext ∘L periodicFourierMultiplierCLM c hL w_hi‖ ≤ R ^ (-s) := by
        refine (opNorm_comp_le _ _).trans ?_
        have he1 := (extendByZeroComapₗᵢ (E := ℂ) (p := 2) ℂ volume
          (measurableSet_openEuclideanCube c L)).norm_toContinuousLinearMap_le
        have he2 := (norm_periodicFourierMultiplierCLM_le c hL w_hi).trans
          (norm_mkBoundedSeq_le _ (Real.rpow_nonneg hR_pos.le _) _)
        exact (mul_le_mul he1 he2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hTlo_sv_sq : ((n + 1 : ℕ) : ℝ) * (T_lo.singularValue n : ℝ) ^ 2 ≤
        L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s) := by
      have hb_mode : ∀ k : Fin d → ℤ,
          ‖T_lo (cubeFourierBasis c hL k)‖ ^ 2 ≤
            if k ∈ F_R then
              L ^ (-(d : ℝ)) * volume.real S * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s)
            else 0 := fun k ↦ by
        simp only [T_lo, comp_apply, periodicFourierMultiplierCLM_cubeFourierBasis,
          w_lo, mkBoundedSeq_apply]
        by_cases hk : k ∈ F_R
        · simp only [hk, ↓reduceIte, map_smul, norm_smul, mul_pow]
          have hw_sq : ‖w_seq k‖ ^ 2 = (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s) := by
            rw [mkBoundedSeq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          have hmode_norm : ‖indicatorMulCLM (F := ℂ) S hS
              (E_ext (cubeFourierBasis c hL k))‖ ^ 2 ≤ L ^ (-(d : ℝ)) * volume.real S := by
            have hE_eq : E_ext (cubeFourierBasis c hL k) = cubeFourierLp c hL k :=
              (cubeFourierLp_def c hL k).symm
            rw [hE_eq]
            have hcf_norm : ∀ x, ‖cubeFourierFun c L k x‖ = L ^ (-(d : ℝ) / 2) := fun x ↦ by
              rw [cubeFourierFun_def, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
              have hexp : 2 * Real.pi * Complex.I / L *
                  ∑ j : Fin d, (k j : ℂ) * ((x j - c j : ℝ) : ℂ) =
                  (((2 * Real.pi / L * ∑ j : Fin d, (k j : ℝ) * (x j - c j)) : ℝ) : ℂ) *
                    Complex.I := by
                push_cast; ring
              rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
            have hae : (indicatorMulCLM (F := ℂ) S hS (cubeFourierLp c hL k) :
                EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
                S.indicator ((openEuclideanCube c L).indicator (cubeFourierFun c L k)) := by
              filter_upwards [coeFn_indicatorMulCLM (F := ℂ) hS (cubeFourierLp c hL k),
                coeFn_cubeFourierLp c hL k] with x hx1 hx2
              rw [hx1]; by_cases hxS : x ∈ S <;> simp [hxS, hx2]
            have hlint : ∫⁻ x, ‖indicatorMulCLM (F := ℂ) S hS (cubeFourierLp c hL k) x‖ₑ ^ 2
                ∂volume ≤ ENNReal.ofReal (L ^ (-(d : ℝ))) * volume S := by
              refine (lintegral_congr_ae (hae.mono fun x hx ↦ by rw [hx])).trans_le
                ((lintegral_mono fun x ↦ ?_).trans_eq (lintegral_indicator_const hS _))
              by_cases hxS : x ∈ S
              · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
                by_cases hxQ : x ∈ openEuclideanCube c L
                · rw [Set.indicator_of_mem hxQ, ← ofReal_norm, hcf_norm x,
                    ← ENNReal.ofReal_pow (Real.rpow_nonneg hL.le _),
                    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le]
                  exact le_of_eq (by congr 2; push_cast; ring)
                · simp [hxQ]
              · simp [hxS]
            have hnorm_sq : ‖indicatorMulCLM (F := ℂ) S hS (cubeFourierLp c hL k)‖ ^ 2 =
                (∫⁻ x, ‖indicatorMulCLM (F := ℂ) S hS (cubeFourierLp c hL k) x‖ₑ ^ 2
                  ∂volume).toReal := by
              rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, one_div,
                ← Real.rpow_natCast _ 2, ← ENNReal.toReal_rpow,
                ← Real.rpow_mul ENNReal.toReal_nonneg,
                show (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
              congr 2; ext x; rw [← ENNReal.rpow_natCast _ 2]; norm_cast
            exact (hnorm_sq.trans_le
              (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_fin) hlint))
              |>.trans_eq (by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le _),
                  measureReal_def])
          rw [hw_sq, mul_comm]
          exact mul_le_mul_of_nonneg_right hmode_norm (by positivity)
        · simp only [hk, ↓reduceIte, zero_smul, map_zero, _root_.norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
      have hhs_energy : T_lo.hilbertSchmidtEnergy (cubeFourierBasis c hL) ≤
          ENNReal.ofReal (L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s)) := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
        calc ∑' k : Fin d → ℤ, ‖T_lo (cubeFourierBasis c hL k)‖ₑ ^ 2
            ≤ ∑' k : Fin d → ℤ, ENNReal.ofReal
                (if k ∈ F_R then L ^ (-(d : ℝ)) * volume.real S *
                  (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s) else 0) :=
              tsum_le_tsum fun k ↦ by
                rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (hb_mode k)
          _ = ∑ k ∈ F_R, ENNReal.ofReal
                (L ^ (-(d : ℝ)) * volume.real S * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s)) := by
              rw [tsum_eq_sum (s := F_R) fun k hk ↦ by
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ENNReal.ofReal_zero]]
              exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          _ = ENNReal.ofReal (L ^ (-(d : ℝ)) * volume.real S *
                ∑ k ∈ F_R, (1 + ‖intLatticePoint k‖ ^ 2) ^ (-s)) := by
              rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
          _ ≤ ENNReal.ofReal (L ^ (-(d : ℝ)) * volume.real S *
                (K_box * R ^ ((d : ℝ) - 2 * s))) :=
              ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left
                  (hsum_le_R hR_ge1 F_R fun k hk ↦ (hmem_FR k).mp hk) (by positivity))
          _ = ENNReal.ofReal (L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s)) := by
              congr 1; ring
      have hsv_enn : (((n + 1 : ℕ) : ℝ≥0∞) * (T_lo.singularValue n : ℝ≥0∞) ^ 2) ≤
          ENNReal.ofReal (L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s)) := by
        calc (((n + 1 : ℕ) : ℝ≥0∞) * (T_lo.singularValue n : ℝ≥0∞) ^ 2)
            = ∑ _j ∈ Finset.range (n + 1), (T_lo.singularValue n : ℝ≥0∞) ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range (n + 1), (T_lo.singularValue j : ℝ≥0∞) ^ 2 :=
                Finset.sum_le_sum fun j hj ↦ pow_le_pow_left'
                  (ENNReal.coe_le_coe.mpr
                    (T_lo.antitone_singularValue (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) 2
          _ ≤ ∑' j : ℕ, (T_lo.singularValue j : ℝ≥0∞) ^ 2 := sum_le_tsum (Finset.range (n + 1))
          _ ≤ T_lo.hilbertSchmidtEnergy (cubeFourierBasis c hL) :=
                T_lo.tsum_singularValue_sq_le_hilbertSchmidtEnergy (cubeFourierBasis c hL)
          _ ≤ ENNReal.ofReal (L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s)) :=
                hhs_energy
      have hlhs : (((n + 1 : ℕ) : ℝ≥0∞) * (T_lo.singularValue n : ℝ≥0∞) ^ 2) =
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (T_lo.singularValue n : ℝ) ^ 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      rw [hlhs] at hsv_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsv_enn
    have hR_pow_s : ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * R ^ (-s) =
        (volume.real S) ^ (s / (d : ℝ)) := by
      dsimp [R]
      rw [← Real.rpow_mul (by positivity), show (1 / (d : ℝ)) * (-s) = -(s / (d : ℝ)) by ring,
        Real.rpow_neg (by positivity), Real.div_rpow hn_pos.le hvol_pos.le, inv_div,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos _).ne']
    have hR_hs : L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s) /
        ((n + 1 : ℕ) : ℝ) =
        (L ^ (-(d : ℝ)) * K_box) * (volume.real S) ^ (2 * s / (d : ℝ)) *
          ((n + 1 : ℕ) : ℝ) ^ (-2 * s / (d : ℝ)) := by
      dsimp [R]
      rw [← Real.rpow_mul (by positivity),
        show (1 / (d : ℝ)) * ((d : ℝ) - 2 * s) = 1 - 2 * s / (d : ℝ) by
          field_simp [hd_pos.ne'],
        Real.div_rpow hn_pos.le hvol_pos.le,
        Real.rpow_sub hn_pos, Real.rpow_sub hvol_pos, Real.rpow_one, Real.rpow_one,
        show (((n + 1 : ℕ) : ℝ) ^ (-2 * s / (d : ℝ))) =
          (((n + 1 : ℕ) : ℝ) ^ (2 * s / (d : ℝ)))⁻¹ by
          rw [show -2 * s / (d : ℝ) = -(2 * s / (d : ℝ)) by ring, Real.rpow_neg hn_pos.le]]
      have hv1 : (volume.real S) ^ (2 * s / (d : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hvol_pos _).ne'
      have hn1 : ((n + 1 : ℕ) : ℝ) ^ (2 * s / (d : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hvol_pos.ne', hn_pos.ne', hv1, hn1]
    have hTlo_sv : (T_lo.singularValue n : ℝ) ≤
        √(L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s) /
          ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq (NNReal.coe_nonneg (T_lo.singularValue n))]
      exact Real.sqrt_le_sqrt ((le_div_iff₀' hn_pos).mpr hTlo_sv_sq)
    have hTlo_prod : ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * (T_lo.singularValue n : ℝ) ≤
        √(L ^ (-(d : ℝ)) * K_box) * (volume.real S) ^ (s / (d : ℝ)) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * (T_lo.singularValue n : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) *
              √(L ^ (-(d : ℝ)) * volume.real S * K_box * R ^ ((d : ℝ) - 2 * s) /
                ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hTlo_sv (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) *
              (√(L ^ (-(d : ℝ)) * K_box) * (volume.real S) ^ (s / (d : ℝ)) *
                ((n + 1 : ℕ) : ℝ) ^ (-(s / (d : ℝ)))) := by
            rw [hR_hs, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_eq_rpow ((volume.real S) ^ _), Real.sqrt_eq_rpow (((n + 1 : ℕ) : ℝ) ^ _),
              ← Real.rpow_mul hvol_pos.le, ← Real.rpow_mul hn_pos.le,
              show 2 * s / (d : ℝ) * (1 / 2) = s / (d : ℝ) by ring,
              show -2 * s / (d : ℝ) * (1 / 2) = -(s / (d : ℝ)) by ring]
        _ = √(L ^ (-(d : ℝ)) * K_box) * (volume.real S) ^ (s / (d : ℝ)) := by
            rw [mul_comm (((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ))), mul_assoc,
              ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * (T_per.singularValue n : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * ((T_lo.singularValue n : ℝ) + ‖T_hi‖) :=
          mul_le_mul_of_nonneg_left hsv_add (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * (T_lo.singularValue n : ℝ) +
            ((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)) * ‖T_hi‖ := mul_add ..
      _ ≤ √(L ^ (-(d : ℝ)) * K_box) * (volume.real S) ^ (s / (d : ℝ)) +
            (volume.real S) ^ (s / (d : ℝ)) :=
          add_le_add hTlo_prod ((mul_le_mul_of_nonneg_left hThi_norm (by positivity)).trans_eq
            hR_pow_s)
      _ ≤ C₁ * (volume.real S) ^ (s / (d : ℝ)) := by
          rw [← add_one_mul]
          exact mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith)
            (Real.rpow_nonneg hvol_pos.le _)

private theorem exists_scalar_periodic_decay_le
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {B : ℝ}, 0 ≤ B → ∀ (σ : ℓ^∞(Fin d → ℤ, ℂ)),
        (∀ k : Fin d → ℤ, ‖σ k‖ ≤ B * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-α / 2)) →
        (periodicFourierMultiplierCLM c hL σ).weakSchattenENorm ((d : ℝ) / α) ≤
          ENNReal.ofReal (C₂ * B) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  let p₂ : ℝ := (d : ℝ) / α
  have hp₂_pos : 0 < p₂ := div_pos hd_pos hα
  refine ⟨(6 : ℝ) ^ α + 1, by positivity, fun {B} hB σ hσ ↦ ?_⟩
  rw [ContinuousLinearMap.weakSchattenENorm_of_pos hp₂_pos, iSup_le_iff]
  intro n
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hinv_p2 : 1 / p₂ = α / (d : ℝ) := one_div_div _ _
  rw [show (((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p₂) *
        ((periodicFourierMultiplierCLM c hL σ).singularValue n : ℝ≥0∞)) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (α / (d : ℝ)) *
        ((periodicFourierMultiplierCLM c hL σ).singularValue n : ℝ)) by
    rw [hinv_p2, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hn_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hsv0 : ((periodicFourierMultiplierCLM c hL σ).singularValue 0 : ℝ) ≤ B := by
      rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]
      refine (norm_periodicFourierMultiplierCLM_le c hL σ).trans (lp.norm_le_of_forall_le hB
        fun k ↦ (hσ k).trans ?_)
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos
          (by nlinarith [sq_nonneg ‖intLatticePoint k‖]) (by linarith)) hB).trans_eq (mul_one B)
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, one_mul]
    have h6_ge : (1 : ℝ) ≤ (6 : ℝ) ^ α + 1 := by
      linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 6) α]
    calc ((periodicFourierMultiplierCLM c hL σ).singularValue 0 : ℝ)
        ≤ 1 * B := by linarith
      _ ≤ ((6 : ℝ) ^ α + 1) * B := mul_le_mul_of_nonneg_right h6_ge hB
  · have hn_ge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hS_ne : Set.Nonempty {R : ℕ | (2 * R + 1) ^ d ≤ n} := ⟨0, by simp [hn_ge1]⟩
    have hS_bdd : BddAbove {R : ℕ | (2 * R + 1) ^ d ≤ n} := ⟨n, fun R hR ↦ by
      have := (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hd) (2 * R + 1)).trans hR
      omega⟩
    let R : ℕ := sSup {R : ℕ | (2 * R + 1) ^ d ≤ n}
    have hR_le : (2 * R + 1) ^ d ≤ n := Nat.sSup_mem hS_ne hS_bdd
    have hR_gt : n < (2 * (R + 1) + 1) ^ d := by
      by_contra hle; push Not at hle
      exact (Nat.lt_succ_self R).not_ge (le_csSup hS_bdd hle)
    classical
    set P_trunc := (cubeFourierBasis c hL).repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      lp.diagonalTruncation (p := 2) σ (latticeBox d R) ∘L
      (cubeFourierBasis c hL).repr.toLinearIsometry.toContinuousLinearMap
    have hrank : P_trunc.rank ≤ (n : Cardinal) := by
      refine ((LinearMap.rank_comp_le_right _ _).trans
        ((LinearMap.rank_comp_le_left _ _).trans
          (lp.rank_diagonalTruncation_le (p := 2) σ (latticeBox d R)))).trans ?_
      rw [card_latticeBox]
      exact_mod_cast hR_le
    have htail : ∀ k ∉ latticeBox d R, ‖σ k‖ ≤ B * ((R + 1 : ℕ) : ℝ) ^ (-α) :=
      fun k hk ↦ by
        rw [mem_latticeBox, not_forall] at hk
        obtain ⟨i, hi⟩ := hk
        push Not at hi
        have hi_ge : ((R + 1 : ℕ) : ℝ) ≤ ‖intLatticePoint k‖ := by
          have h1 : ((R + 1 : ℕ) : ℝ) ≤ |(k i : ℝ)| := by
            exact_mod_cast (by omega : (R : ℤ) + 1 ≤ |k i|)
          exact h1.trans
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intLatticePoint k) i)
        have hR1_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos R)
        calc ‖σ k‖ ≤ B * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-α / 2) := hσ k
          _ ≤ B * (((R + 1 : ℕ) : ℝ) ^ 2) ^ (-α / 2) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR1_pos)
                  (by nlinarith [pow_le_pow_left₀ hR1_pos.le hi_ge 2]) (by linarith)) hB
          _ = B * ((R + 1 : ℕ) : ℝ) ^ (-α) := by
              congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR1_pos.le]
              congr 1; push_cast; ring
    have hsv_le : ((periodicFourierMultiplierCLM c hL σ).singularValue n : ℝ) ≤
        B * ((R + 1 : ℕ) : ℝ) ^ (-α) := by
      refine (NNReal.coe_le_coe.mpr
        ((periodicFourierMultiplierCLM c hL σ).singularValue_le_nnnorm_sub hrank)).trans ?_
      rw [coe_nnNorm]
      have hsub : periodicFourierMultiplierCLM c hL σ - P_trunc =
          (cubeFourierBasis c hL).repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
            (lp.diagonalCLM (p := 2) σ - lp.diagonalTruncation (p := 2) σ (latticeBox d R)) ∘L
            (cubeFourierBasis c hL).repr.toLinearIsometry.toContinuousLinearMap :=
        eq_of_forall_cubeFourierBasis c hL fun k ↦ by
          simp only [sub_apply, periodicFourierMultiplierCLM_cubeFourierBasis, P_trunc,
            comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, HilbertBasis.repr_self,
            lp.diagonalCLM_single, lp.diagonalTruncation_single, mul_one]
          have hsingle : lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (σ k) =
              σ k • lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k 1 := by
            rw [← lp.single_smul, smul_eq_mul, mul_one]
          by_cases hk : k ∈ latticeBox d R
          · simp only [hk, ↓reduceIte, sub_self, map_zero]
            rw [hsingle, map_smul, HilbertBasis.repr_symm_single, sub_self]
          · simp only [hk, ↓reduceIte, map_zero, sub_zero]
            rw [hsingle, map_smul, HilbertBasis.repr_symm_single]
      rw [hsub]
      have hl1 := (cubeFourierBasis c hL).repr.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      have hl2 := (cubeFourierBasis c hL).repr.toLinearIsometry.norm_toContinuousLinearMap_le
      have hmid := lp.norm_diagonalCLM_sub_diagonalTruncation_le (p := 2) σ (latticeBox d R)
        (mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)) htail
      exact (opNorm_comp_le _ _).trans ((mul_le_mul hl1 ((opNorm_comp_le _ _).trans
        ((mul_le_mul hmid hl2 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (6 * ((R + 1 : ℕ) : ℝ)) ^ d := by
      have hnat : n + 1 ≤ (2 * (R + 1) + 1) ^ d := Nat.succ_le_of_lt hR_gt
      exact (by exact_mod_cast hnat : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (R + 1) + 1 : ℕ) : ℝ) ^ d).trans
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d)
    have hrp_n : ((n + 1 : ℕ) : ℝ) ^ (α / (d : ℝ)) ≤
        (6 : ℝ) ^ α * ((R + 1 : ℕ) : ℝ) ^ α := by
      calc ((n + 1 : ℕ) : ℝ) ^ (α / (d : ℝ))
          ≤ ((6 * ((R + 1 : ℕ) : ℝ)) ^ d) ^ (α / (d : ℝ)) :=
            Real.rpow_le_rpow hn_pos.le hn1_le (div_nonneg hα.le hd_pos.le)
        _ = (6 * ((R + 1 : ℕ) : ℝ)) ^ α := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
              mul_div_cancel₀ _ hd_pos.ne']
        _ = (6 : ℝ) ^ α * ((R + 1 : ℕ) : ℝ) ^ α :=
            Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
    have hR1_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos R)
    calc ((n + 1 : ℕ) : ℝ) ^ (α / (d : ℝ)) *
            ((periodicFourierMultiplierCLM c hL σ).singularValue n : ℝ)
        ≤ ((6 : ℝ) ^ α * ((R + 1 : ℕ) : ℝ) ^ α) *
            (B * ((R + 1 : ℕ) : ℝ) ^ (-α)) :=
          mul_le_mul hrp_n hsv_le (by positivity) (by positivity)
      _ = (6 : ℝ) ^ α * B *
            (((R + 1 : ℕ) : ℝ) ^ α * ((R + 1 : ℕ) : ℝ) ^ (-α)) := by ring
      _ = (6 : ℝ) ^ α * B := by
          rw [← Real.rpow_add hR1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ ((6 : ℝ) ^ α + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB

private theorem exists_scalar_periodic_collar_le
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    ∃ C_sc : ℝ, 0 < C_sc ∧
      ∀ {C₀ M₀ : ℝ}, 0 ≤ C₀ → 0 ≤ M₀ → ∀ (σ : ℓ^∞(Fin d → ℤ, ℂ)),
        ‖σ 0‖ ≤ C₀ → (∀ k, k ≠ 0 → ‖σ k‖ ≤ M₀ * ‖intLatticePoint k‖ ^ (-τ)) →
        ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S), volume S ≠ ⊤ →
        (indicatorMulCLM (F := ℂ) S hS ∘L
          (extendByZeroComapₗᵢ ℂ volume
            (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL σ).weakSchattenENorm ((d : ℝ) / τ) ≤
          ENNReal.ofReal (C_sc * (C₀ + M₀) *
            (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  let s : ℝ := min (τ / 2) ((d : ℝ) / 4)
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have h2s_lt_d : 2 * s < (d : ℝ) := by linarith [min_le_right (τ / 2) ((d : ℝ) / 4)]
  have hτ_sub_pos : 0 < τ - s := by linarith [min_le_left (τ / 2) ((d : ℝ) / 4)]
  have hp_inv : 1 / ((d : ℝ) / τ) = 1 / ((d : ℝ) / s) + 1 / ((d : ℝ) / (τ - s)) := by
    field_simp [hd_pos.ne']; ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_scalar_periodic_cwikel_le hs_pos h2s_lt_d c hL
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_scalar_periodic_decay_le hd hτ_sub_pos c hL
  refine ⟨(2 : ℝ) ^ (1 / ((d : ℝ) / τ)) * C₁ * C₂ * 2 ^ (τ / 2), by positivity,
    fun {C₀ M₀} hC₀ hM₀ σ hσ₀ hσ_hi {S} hS hS_fin ↦ ?_⟩
  have hσ_jap : ∀ k : Fin d → ℤ,
      ‖σ k‖ ≤ 2 ^ (τ / 2) * (C₀ + M₀) * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-τ / 2) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      rw [intLatticePoint_zero, _root_.norm_zero, sq, mul_zero, add_zero, Real.one_rpow, mul_one]
      exact hσ₀.trans ((by linarith : C₀ ≤ 1 * (C₀ + M₀)).trans
        (mul_le_mul_of_nonneg_right (Real.one_le_rpow one_le_two (by positivity)) (by positivity)))
    · obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.mp hk0
      have hk_ge1 : 1 ≤ ‖intLatticePoint k‖ :=
        (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intLatticePoint k) i)
      have hk_pos : 0 < ‖intLatticePoint k‖ := zero_lt_one.trans_le hk_ge1
      have hjap : ‖intLatticePoint k‖ ^ (-τ) ≤
          2 ^ (τ / 2) * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-τ / 2) := by
        have hrp := Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [pow_le_pow_left₀ zero_le_one hk_ge1 2] :
            1 + ‖intLatticePoint k‖ ^ 2 ≤ 2 * ‖intLatticePoint k‖ ^ 2)
          (by linarith : -τ / 2 ≤ 0)
        have hrhs : (2 * ‖intLatticePoint k‖ ^ 2) ^ (-τ / 2) =
            (2 : ℝ) ^ (-τ / 2) * ‖intLatticePoint k‖ ^ (-τ) := by
          rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hk_pos.le, show ((2 : ℕ) : ℝ) * (-τ / 2) = -τ by push_cast; ring]
        rw [hrhs] at hrp
        have hmul := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg two_pos.le (τ / 2))
        rwa [← mul_assoc, ← Real.rpow_add two_pos, show τ / 2 + -τ / 2 = 0 by ring,
          Real.rpow_zero, one_mul] at hmul
      exact (hσ_hi k hk0).trans <| (mul_le_mul_of_nonneg_left hjap hM₀).trans <|
        (by ring : M₀ * (2 ^ (τ / 2) * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-τ / 2)) =
          2 ^ (τ / 2) * M₀ * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-τ / 2)).le.trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₀) (by positivity))
            (by positivity)
  have hq_decay : ∀ k : Fin d → ℤ,
      ‖(((1 + ‖intLatticePoint k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * σ k‖ ≤
        2 ^ (τ / 2) * (C₀ + M₀) * (1 + ‖intLatticePoint k‖ ^ 2) ^ (-(τ - s) / 2) := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hσ_jap k) (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add (by positivity)]; congr 2; ring)
  set w_seq := mkBoundedSeq (fun k : Fin d → ℤ ↦
    (((1 + ‖intLatticePoint k‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (C := 1) (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith [sq_nonneg ‖intLatticePoint k‖]) (by linarith))
  set q_seq := mkBoundedSeq (fun k : Fin d → ℤ ↦
    (((1 + ‖intLatticePoint k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * σ k)
    (C := 2 ^ (τ / 2) * (C₀ + M₀)) (fun k ↦ (hq_decay k).trans <|
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos
          (by nlinarith [sq_nonneg ‖intLatticePoint k‖]) (by linarith))
        (by positivity)).trans_eq (mul_one _))
  have hfactor : periodicFourierMultiplierCLM c hL σ =
      periodicFourierMultiplierCLM c hL w_seq ∘L periodicFourierMultiplierCLM c hL q_seq :=
    eq_of_forall_cubeFourierBasis c hL fun k ↦ by
      have hsc : σ k =
          ((((1 + ‖intLatticePoint k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * σ k) *
            (((1 + ‖intLatticePoint k‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
        calc σ k = ((((1 + ‖intLatticePoint k‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (((1 + ‖intLatticePoint k‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) * σ k := by
              rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
                show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
          _ = _ := by ring
      simp only [comp_apply, periodicFourierMultiplierCLM_cubeFourierBasis, map_smul, smul_smul,
        w_seq, q_seq, mkBoundedSeq_apply]
      exact congrArg (· • cubeFourierBasis c hL k) hsc
  have h2_eq : ((2 : ℝ≥0∞) ^ (1 / ((d : ℝ) / τ))) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / ((d : ℝ) / τ))) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc (indicatorMulCLM (F := ℂ) S hS ∘L
          (extendByZeroComapₗᵢ ℂ volume
            (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL σ).weakSchattenENorm ((d : ℝ) / τ)
      = ((indicatorMulCLM (F := ℂ) S hS ∘L
          (extendByZeroComapₗᵢ ℂ volume
            (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL w_seq) ∘L
          periodicFourierMultiplierCLM c hL q_seq).weakSchattenENorm ((d : ℝ) / τ) := by
        rw [hfactor]; rfl
    _ ≤ ((2 : ℝ≥0∞) ^ (1 / ((d : ℝ) / τ))) *
          (indicatorMulCLM (F := ℂ) S hS ∘L
            (extendByZeroComapₗᵢ ℂ volume
              (measurableSet_openEuclideanCube c L)).toContinuousLinearMap ∘L
            periodicFourierMultiplierCLM c hL w_seq).weakSchattenENorm ((d : ℝ) / s) *
          (periodicFourierMultiplierCLM c hL q_seq).weakSchattenENorm ((d : ℝ) / (τ - s)) :=
        ContinuousLinearMap.weakSchattenENorm_comp_le_mul
          hp_pos (div_pos hd_pos hs_pos) (div_pos hd_pos hτ_sub_pos) hp_inv _ _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / ((d : ℝ) / τ))) *
          ENNReal.ofReal (C₁ * (volume.real S) ^ (s / (d : ℝ))) *
          ENNReal.ofReal (C₂ * (2 ^ (τ / 2) * (C₀ + M₀))) := by
        rw [h2_eq]
        exact mul_le_mul' (mul_le_mul_right (hC₁ hS hS_fin) _)
          (hC₂ (by positivity) q_seq hq_decay)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [s]; ring

/-- **Periodic collar weak-Schatten bound** ($d \ge 1$, $\tau > 0$): for any cube $Q^\circ_{c, L}$
($L > 0$) and bounded lattice symbol $M$ with high-frequency decay $O(\|k\|^{-\tau})$,
$\|\mathbf{1}_S \circ P_{c, L, M}\|_{d / \tau, \infty} \le
C_L (C_0 + M_0) (\mathrm{vol}\;S)^{\min(\tau / 2, d / 4) / d}$. -/
theorem exists_collar_weakSchattenENorm_periodicCubeOperatorCLM_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ {C₀ M₀ : ℝ}, 0 ≤ C₀ → 0 ≤ M₀ →
        ∀ (M : (Fin d → ℤ) → H₁ →L[ℂ] H₂) (hM : ∀ k, ‖M k‖ ≤ C₀),
        (∀ k, k ≠ 0 → ‖M k‖ ≤ M₀ * ‖intLatticePoint k‖ ^ (-τ)) →
        ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S), volume S ≠ ⊤ →
        (indicatorMulCLM (F := H₂) S hS ∘L periodicCubeOperatorCLM c hL M hM).weakSchattenENorm
          ((d : ℝ) / τ) ≤
          ENNReal.ofReal (C_per * (C₀ + M₀) *
            (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  obtain ⟨C_sc, hC_sc_pos, hC_sc⟩ := exists_scalar_periodic_collar_le hd hτ c hL
  let N_card : ℕ := Module.finrank ℂ H₁ * Module.finrank ℂ H₂
  let K_sum : ℝ := ((N_card + 1 : ℕ) : ℝ) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))
  have hK_pos : 0 < K_sum := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K_sum * C_sc, by positivity, fun {C₀ M₀} hC₀ hM₀ M hM hM_hi {S} hS hS_fin ↦ ?_⟩
  let hQ := measurableSet_openEuclideanCube c L
  let b₁ := stdOrthonormalBasis ℂ H₁; let b₂ := stdOrthonormalBasis ℂ H₂
  have hM_entry : ∀ (i : Fin (Module.finrank ℂ H₁)) (j : Fin (Module.finrank ℂ H₂))
      (k : Fin d → ℤ), ‖⟪b₂ j, (M k) (b₁ i)⟫_ℂ‖ ≤ ‖M k‖ := fun i j k ↦
    (norm_inner_le_norm _ _).trans <| by
      rw [b₂.norm_eq_one j, one_mul]
      exact ((M k).le_opNorm _).trans_eq (by rw [b₁.norm_eq_one i, mul_one])
  let σEntry (p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂)) : ℓ^∞(Fin d → ℤ, ℂ) :=
    mkBoundedSeq (fun k ↦ ⟪b₂ p.2, (M k) (b₁ p.1)⟫_ℂ) (C := max C₀ 0) fun k ↦
      (hM_entry p.1 p.2 k).trans ((hM k).trans (le_max_left C₀ 0))
  let termOp (p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂)) :
      Lp H₁ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp H₂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (toSpanSingleton ℂ (b₂ p.2)).compLpL 2 volume ∘L
      (indicatorMulCLM (F := ℂ) S hS ∘L
        (extendByZeroComapₗᵢ ℂ volume hQ).toContinuousLinearMap ∘L
        periodicFourierMultiplierCLM c hL (σEntry p)) ∘L
      (restrictComapCLM ℂ volume 2 hQ ∘L (innerSL ℂ (b₁ p.1)).compLpL 2 volume)
  have hexp_sum : indicatorMulCLM (F := H₂) S hS ∘L periodicCubeOperatorCLM c hL M hM =
      ∑ p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂), termOp p := by
    rw [periodicCubeOperatorCLM_def, Fintype.sum_prod_type]
    ext1 u
    simp only [comp_apply, sum_apply, map_sum, termOp, σEntry, b₁, b₂]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    set g := (extendByZeroComapₗᵢ ℂ volume hQ).toContinuousLinearMap
      (periodicFourierMultiplierCLM c hL
        (mkBoundedSeq (fun k ↦ ⟪stdOrthonormalBasis ℂ H₂ j,
          (M k) (stdOrthonormalBasis ℂ H₁ i)⟫_ℂ) (C := max C₀ 0) fun k ↦
            (hM_entry i j k).trans ((hM k).trans (le_max_left C₀ 0)))
        (restrictComapCLM ℂ volume 2 hQ
          ((innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2 volume u)))
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorMulCLM (F := H₂) hS
        ((toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).compLpL 2 volume g),
      (toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).coeFn_compLpL g,
      (toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).coeFn_compLpL
        (indicatorMulCLM (F := ℂ) S hS g),
      coeFn_indicatorMulCLM (F := ℂ) hS g] with x h1 h2 h3 h4
    rw [h1, h3, h4]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]
  rw [hexp_sum]
  set B_entry : ℝ := C_sc * (C₀ + M₀) *
    (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))
  have hentry : ∀ p, (termOp p).weakSchattenENorm ((d : ℝ) / τ) ≤ ENNReal.ofReal B_entry :=
    fun p ↦ by
      have hnorm_left : ‖(toSpanSingleton ℂ (b₂ p.2)).compLpL 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ₑ ≤ 1 := by
        rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
        exact (ContinuousLinearMap.norm_compLpL_le _).trans
          ((ContinuousLinearMap.norm_toSpanSingleton _).trans_le (b₂.norm_eq_one p.2).le)
      have hnorm_right : ‖restrictComapCLM ℂ volume 2 hQ ∘L
          (innerSL ℂ (b₁ p.1)).compLpL 2 volume‖ₑ ≤ 1 := by
        rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
        refine (opNorm_comp_le _ _).trans ?_
        have h1 : ‖restrictComapCLM (E := ℂ) ℂ volume 2 hQ‖ ≤ 1 := norm_restrictComapCLM_le hQ
        have h2 : ‖(innerSL ℂ (b₁ p.1)).compLpL 2
            (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ≤ 1 :=
          (ContinuousLinearMap.norm_compLpL_le _).trans
            ((innerSL_apply_norm ℂ (b₁ p.1)).trans_le (b₁.norm_eq_one p.1).le)
        exact (mul_le_mul h1 h2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have hcomp := ContinuousLinearMap.weakSchattenENorm_comp_comp_le hp_pos
        ((toSpanSingleton ℂ (b₂ p.2)).compLpL 2 volume)
        (indicatorMulCLM (F := ℂ) S hS ∘L
          (extendByZeroComapₗᵢ ℂ volume hQ).toContinuousLinearMap ∘L
          periodicFourierMultiplierCLM c hL (σEntry p))
        (restrictComapCLM ℂ volume 2 hQ ∘L (innerSL ℂ (b₁ p.1)).compLpL 2 volume)
      refine (hcomp.trans ?_).trans
        (hC_sc hC₀ hM₀ (σEntry p) ((hM_entry p.1 p.2 0).trans (hM 0))
          (fun k hk ↦ (hM_entry p.1 p.2 k).trans (hM_hi k hk)) hS hS_fin)
      exact (mul_le_mul' (mul_le_mul_left hnorm_left _) hnorm_right).trans_eq
        (by rw [one_mul, mul_one])
  have hp1_pos : 0 < (d : ℝ) / τ + 1 := add_pos hp_pos zero_lt_one
  have hr_pos : 0 < ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1) := div_pos hp_pos hp1_pos
  have hrinv_pos : 0 < (((d : ℝ) / τ) + 1) / ((d : ℝ) / τ) := div_pos hp1_pos hp_pos
  have hcancel : (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) *
      ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ)) = 1 := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  have hsum_rpow : (∑ p, termOp p).weakSchattenENorm
      ((d : ℝ) / τ) ^ (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) ≤
      ((N_card + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B_entry ^
        (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) := by
    calc _ ≤ ∑ p ∈ Finset.univ, (termOp p).weakSchattenENorm ((d : ℝ) / τ) ^
              (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) :=
          ContinuousLinearMap.weakSchattenENorm_sum_rpow_le hp_pos Finset.univ termOp
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂))),
            ENNReal.ofReal B_entry ^ (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) :=
          Finset.sum_le_sum fun p _ ↦ ENNReal.rpow_le_rpow (hentry p) hr_pos.le
      _ ≤ ((N_card + 1 : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal B_entry ^ (((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin]
          gcongr; exact Nat.cast_le.mpr (Nat.le_succ N_card)
  have hrpow := ENNReal.rpow_le_rpow hsum_rpow hrinv_pos.le
  rw [← ENNReal.rpow_mul, hcancel, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hrinv_pos.le, ← ENNReal.rpow_mul, hcancel,
    ENNReal.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  have hK_coe : (((N_card + 1 : ℕ) : ℝ≥0∞) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))) =
      ENNReal.ofReal K_sum := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < ((N_card + 1 : ℕ) : ℝ)),
      ENNReal.ofReal_natCast]
  rw [hK_coe, ← ENNReal.ofReal_mul hK_pos.le]
  exact congrArg ENNReal.ofReal (by dsimp [B_entry]; ring)

/-- **Exact Weyl singular-value asymptotics for the periodic cube model** (`main.tex` Sect. 3 /
Birman–Solomyak periodic reduction): for constant fiber maps $A_0 \in \mathcal{L}(H_1, M_1)$,
$B_0 \in \mathcal{L}(M_2, H_2)$ and smooth $(-\tau)$-homogeneous symbol $X_\infty : \mathbb{R}^d
\setminus \{0\} \to \mathcal{L}(M_1, M_2)$ ($d \ge 1$, $\tau > 0$), the periodic cube operator
$P_{c, L}$ with lattice symbol $k \mapsto B_0 \circ b((2\pi / L) \cdot k) \circ A_0$ belongs to
$\mathcal{S}_{d / \tau, \infty}$ and satisfies
$$\Lambda_{d / \tau}(P_{c, L})^{d / \tau} = \lambda_{d / \tau}(P_{c, L})^{d / \tau} =
  \frac{L^d}{(2\pi)^d} \sum_{j = 0}^{\dim H_1 - 1}
    \mathrm{vol}\bigl\{\xi \in \mathbb{R}^d :
      \sigma_j\bigl(B_0 \circ X_\infty(\xi) \circ A_0\bigr) > 1\bigr\}.$$ -/
theorem periodicCubeAsymptotics_cutoffHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (A₀ : H₁ →L[ℂ] M₁) (B₀ : M₂ →L[ℂ] H₂)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    ∃ (C_b : ℝ) (hM_b : ∀ k : Fin d → ℤ,
        ‖B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀‖ ≤
          C_b),
      let P := periodicCubeOperatorCLM c hL
        (fun k ↦ B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom
          ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀) hM_b
      P.MemWeakSchatten ((d : ℝ) / τ) ∧
      P.limsupWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) =
        L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) |
            ((B₀ ∘L X_inf ξ ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} ∧
      P.liminfWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) =
        L ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) |
            ((B₀ ∘L X_inf ξ ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  obtain ⟨C_freq, hCf_nn, hCf_jap, hCf_bdd⟩ :=
    exists_norm_cutoffHomogFreq_le hτ X_inf hX_cd hX_hom
  let C_b : ℝ := ‖B₀‖ * C_freq * ‖A₀‖
  have hCb_nn : 0 ≤ C_b := by positivity
  let M_lat : (Fin d → ℤ) → H₁ →L[ℂ] H₂ := fun k ↦
    B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀
  have hM_b : ∀ k, ‖M_lat k‖ ≤ C_b := fun k ↦ (opNorm_comp_le B₀ _).trans
    ((mul_le_mul_of_nonneg_left ((opNorm_comp_le _ A₀).trans
      (mul_le_mul_of_nonneg_right (hCf_bdd _) (norm_nonneg A₀))) (norm_nonneg B₀)).trans_eq
      (by dsimp [C_b]; ring))
  let P := periodicCubeOperatorCLM c hL M_lat hM_b
  have hM_hi : ∀ k : Fin d → ℤ, k ≠ 0 →
      ‖M_lat k‖ ≤ (‖B₀‖ * C_freq * (2 * Real.pi / L) ^ (-τ) * ‖A₀‖) *
        ‖intLatticePoint k‖ ^ (-τ) := fun k hk ↦ by
    have hk0 : intLatticePoint k ≠ 0 := by rwa [ne_eq, intLatticePoint_eq_zero_iff]
    have hk_pos : 0 < ‖intLatticePoint k‖ := norm_pos_iff.mpr hk0
    have hsc_pos : 0 < 2 * Real.pi / L := div_pos Real.two_pi_pos hL
    have hjap : (1 + ‖(2 * Real.pi / L) • intLatticePoint k‖ ^ 2) ^ (-τ / 2) ≤
        (2 * Real.pi / L) ^ (-τ) * ‖intLatticePoint k‖ ^ (-τ) := by
      have hpos_sq : 0 < ‖(2 * Real.pi / L) • intLatticePoint k‖ ^ 2 :=
        sq_pos_of_pos (by rw [norm_smul, Real.norm_of_nonneg hsc_pos.le]; positivity)
      refine (Real.rpow_le_rpow_of_nonpos hpos_sq (by linarith) (by linarith : -τ / 2 ≤ 0)).trans_eq
        ?_
      rw [norm_smul, Real.norm_of_nonneg hsc_pos.le,
        ← Real.rpow_natCast (2 * Real.pi / L * ‖intLatticePoint k‖) 2,
        ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (-τ / 2) = -τ by push_cast; ring,
        Real.mul_rpow hsc_pos.le hk_pos.le]
    dsimp only [M_lat]
    calc ‖B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀‖
        ≤ ‖B₀‖ * ‖cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k)‖ *
            ‖A₀‖ := ((opNorm_comp_le B₀ _).trans
              (mul_le_mul_of_nonneg_left (opNorm_comp_le _ A₀) (norm_nonneg B₀))).trans_eq (by ring)
      _ ≤ ‖B₀‖ * (C_freq * (1 + ‖(2 * Real.pi / L) • intLatticePoint k‖ ^ 2) ^ (-τ / 2)) * ‖A₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCf_jap _) (norm_nonneg B₀)) (norm_nonneg A₀)
      _ ≤ ‖B₀‖ * (C_freq * ((2 * Real.pi / L) ^ (-τ) * ‖intLatticePoint k‖ ^ (-τ))) * ‖A₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hjap hCf_nn) (norm_nonneg B₀)) (norm_nonneg A₀)
      _ = _ := by ring
  obtain ⟨C_per, _, hC_per⟩ :=
    exists_collar_weakSchattenENorm_periodicCubeOperatorCLM_le (H₁ := H₁) (H₂ := H₂) hd hτ c hL
  let hQ := measurableSet_openEuclideanCube c L
  have hP_ind : indicatorMulCLM (F := H₂) (openEuclideanCube c L) hQ ∘L P = P := by
    have hboth : indicatorMulCLM (F := H₂) (openEuclideanCube c L) hQ ∘L P ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube c L) hQ = P :=
      indicatorMulCLM_comp_periodicCubeOperatorCLM_comp c hL M_lat hM_b
    calc indicatorMulCLM (openEuclideanCube c L) hQ ∘L P
        = (indicatorMulCLM (openEuclideanCube c L) hQ ∘L
            indicatorMulCLM (openEuclideanCube c L) hQ) ∘L
            (P ∘L indicatorMulCLM (openEuclideanCube c L) hQ) := by
              conv_lhs => rw [← hboth]
              simp only [comp_assoc]
      _ = P := by rw [indicatorMulCLM_comp_self]; exact hboth
  have hP_ws : P.MemWeakSchatten ((d : ℝ) / τ) := by
    rw [ContinuousLinearMap.memWeakSchatten_iff_weakSchattenENorm_lt_top, ← hP_ind]
    exact lt_of_le_of_lt (hC_per hCb_nn (by positivity) M_lat hM_b hM_hi hQ
      (isBounded_openEuclideanCube c L).measure_lt_top.ne) ENNReal.ofReal_lt_top
  let μQ := volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))
  let E_in : Lp H₁ 2 μQ →ₗᵢ[ℂ] Lp H₁ 2 volume := extendByZeroComapₗᵢ ℂ volume hQ
  let R_in : Lp H₁ 2 volume →L[ℂ] Lp H₁ 2 μQ := restrictComapCLM ℂ volume 2 hQ
  have hP_factor : P = (P ∘L E_in.toContinuousLinearMap) ∘L R_in := by
    ext1 u
    have hsupp : ((indicatorMulCLM (F := H₁) (openEuclideanCube c L) hQ u : Lp H₁ 2 volume) :
        EuclideanSpace ℝ (Fin d) → H₁) =ᵐ[volume.restrict (openEuclideanCube c L)ᶜ] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hQ.compl]
      filter_upwards [coeFn_indicatorMulCLM hQ u] with x hx hxnot
      rw [hx, Set.indicator_of_notMem hxnot, Pi.zero_apply]
    have hER : E_in (R_in (indicatorMulCLM (openEuclideanCube c L) hQ u)) =
        indicatorMulCLM (openEuclideanCube c L) hQ u :=
      extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero (𝕜 := ℂ) hQ hsupp
    have hR_ind : R_in (indicatorMulCLM (openEuclideanCube c L) hQ u) = R_in u := by
      refine Lp.ext ?_
      filter_upwards [coeFn_restrictComapCLM (𝕜 := ℂ) hQ
          (indicatorMulCLM (openEuclideanCube c L) hQ u), coeFn_restrictComapCLM (𝕜 := ℂ) hQ u,
        (ae_restrict_iff_subtype hQ).mp (ae_restrict_of_ae (coeFn_indicatorMulCLM hQ u))]
        with x h1 h2 h3
      rw [h1, h2, Function.comp_apply, Function.comp_apply, h3, Set.indicator_of_mem x.2]
    calc P u = (indicatorMulCLM (openEuclideanCube c L) hQ ∘L P ∘L
          indicatorMulCLM (openEuclideanCube c L) hQ) u := by
            rw [indicatorMulCLM_comp_periodicCubeOperatorCLM_comp]
      _ = P (indicatorMulCLM (openEuclideanCube c L) hQ u) := by
            simp only [comp_apply]; rw [← comp_apply (indicatorMulCLM _ _), hP_ind]
      _ = P (E_in (R_in u)) := by rw [← hR_ind]; exact congrArg P hER.symm
  set P₀ : Lp H₁ 2 μQ →L[ℂ] Lp H₂ 2 volume := P ∘L E_in.toContinuousLinearMap
  let v_basis : (Fin d → ℤ) × Fin (Module.finrank ℂ H₁) → Lp H₁ 2 μQ := fun kj ↦
    (toSpanSingleton ℂ ((M_lat kj.1 : H₁ →ₗ[ℂ] H₂).rightSingularBasis kj.2)).compLpL 2 μQ
      (cubeFourierBasis c hL kj.1)
  have hv_ortho : Orthonormal ℂ v_basis := by
    rw [orthonormal_iff_ite]; rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    dsimp only [v_basis]; rw [inner_compLpL_toSpanSingleton]
    rcases eq_or_ne k₁ k₂ with rfl | hk_ne
    · rw [inner_self_eq_norm_sq_to_K, (cubeFourierBasis c hL).orthonormal.1 k₁,
        orthonormal_iff_ite.mp ((M_lat k₁ : H₁ →ₗ[ℂ] H₂).rightSingularBasis).orthonormal]
      simp [Prod.ext_iff]
    · rw [(cubeFourierBasis c hL).orthonormal.2 hk_ne, mul_zero]; simp [Prod.ext_iff, hk_ne]
  have hv_total : (Submodule.span ℂ (Set.range v_basis))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hcoord_zero : ∀ w : H₁, (innerSL ℂ w).compLpL 2 μQ f = 0 := fun w ↦ by
      refine (cubeFourierBasis c hL).repr.injective ?_
      rw [map_zero]; ext k; rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      have hw_repr := ((M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis).sum_repr' w
      have h_pair : ∀ u : H₁,
          ⟪cubeFourierBasis c hL k, (innerSL ℂ u).compLpL 2 μQ f⟫_ℂ =
            ⟪(toSpanSingleton ℂ u).compLpL 2 μQ (cubeFourierBasis c hL k), f⟫_ℂ := fun u ↦ by
        rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(innerSL ℂ u).coeFn_compLpL f,
          (toSpanSingleton ℂ u).coeFn_compLpL (cubeFourierBasis c hL k)] with x hx1 hx2
        rw [hx1, hx2, innerSL_apply_apply, toSpanSingleton_apply, inner_smul_left,
          RCLike.inner_apply, mul_comm]
      rw [h_pair w, ← hw_repr]
      let w_sum : H₁ := ∑ j : Fin (Module.finrank ℂ H₁),
        ⟪(M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j, w⟫_ℂ •
          (M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j
      have hsum_u : (toSpanSingleton ℂ w_sum).compLpL 2 μQ (cubeFourierBasis c hL k) =
          ∑ j : Fin (Module.finrank ℂ H₁),
            ⟪(M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j, w⟫_ℂ • v_basis (k, j) := by
        refine Lp.ext ?_
        filter_upwards [(toSpanSingleton ℂ w_sum).coeFn_compLpL (cubeFourierBasis c hL k),
          Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin (Module.finrank ℂ H₁) ↦
            ⟪(M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j, w⟫_ℂ • v_basis (k, j)),
          eventually_all.mpr fun j : Fin (Module.finrank ℂ H₁) ↦
            Lp.coeFn_smul (⟪(M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j, w⟫_ℂ) (v_basis (k, j)),
          eventually_all.mpr fun j : Fin (Module.finrank ℂ H₁) ↦
            (toSpanSingleton ℂ
              ((M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j)).coeFn_compLpL
              (cubeFourierBasis c hL k)] with x hx0 hsum hsmul hspan
        rw [hx0, hsum, toSpanSingleton_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hsmul j, Pi.smul_apply, hspan j, toSpanSingleton_apply, smul_comm]
      rw [hsum_u, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_left, (Submodule.mem_orthogonal _ f).mp hf (v_basis (k, j))
        (Submodule.subset_span (Set.mem_range_self (k, j))), mul_zero]
    rw [TauCeti.eq_sum_basis_compLpL (stdOrthonormalBasis ℂ H₁).toBasis f]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcoord_eq : ((stdOrthonormalBasis ℂ H₁).toBasis.coord i).toContinuousLinearMap =
        innerSL ℂ (stdOrthonormalBasis ℂ H₁ i) := by ext v; simp
    rw [hcoord_eq, hcoord_zero, map_zero]
  let B_hilb : HilbertBasis ((Fin d → ℤ) × Fin (Module.finrank ℂ H₁)) ℂ (Lp H₁ 2 μQ) :=
    HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_total
  have hB_apply : ∀ kj, B_hilb kj = v_basis kj :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _)
  have hP₀_apply : ∀ (k : Fin d → ℤ) (j : Fin (Module.finrank ℂ H₁)),
      P₀ (B_hilb (k, j)) =
        (toSpanSingleton ℂ (M_lat k ((M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j))).compLpL 2
          volume (cubeFourierLp c hL k) := fun k j ↦ by
    rw [hB_apply]
    have hE_v : E_in (v_basis (k, j)) =
        (toSpanSingleton ℂ ((M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j)).compLpL 2 volume
          (cubeFourierLp c hL k) := by
      have hsub : ∀ᵐ x ∂volume, x ∈ openEuclideanCube c L →
          Function.extend ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))
            (⇑(v_basis (k, j))) 0 x =
          cubeFourierFun c L k x • (M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j := by
        rw [← ae_restrict_iff' hQ, ae_restrict_iff_subtype hQ]
        filter_upwards [(toSpanSingleton ℂ
            ((M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j)).coeFn_compLpL
              (cubeFourierBasis c hL k),
          coeFn_cubeFourierBasis c hL k] with x hx1 hx2
        rw [Subtype.coe_injective.extend_apply _ _ x, hx1, toSpanSingleton_apply, hx2]
      refine Lp.ext ?_
      filter_upwards [coeFn_extendByZeroComapₗᵢ (𝕜 := ℂ) hQ (v_basis (k, j)),
        (toSpanSingleton ℂ ((M_lat k : H₁ →ₗ[ℂ] H₂).rightSingularBasis j)).coeFn_compLpL
          (cubeFourierLp c hL k),
        coeFn_cubeFourierLp c hL k, hsub] with x hx_ext hx_span hx_mode hx_on
      rw [hx_ext, hx_span, toSpanSingleton_apply, hx_mode]
      by_cases hxQ : x ∈ openEuclideanCube c L
      · rw [Set.indicator_of_mem hxQ, hx_on hxQ]
      · rw [Set.indicator_of_notMem hxQ, zero_smul,
          Function.extend_apply' _ _ _ (fun ⟨z, hz⟩ ↦ hxQ (hz ▸ z.2)), Pi.zero_apply]
    simp only [P₀, comp_apply, LinearIsometry.coe_toContinuousLinearMap, hE_v]
    exact periodicCubeOperatorCLM_toSpanSingleton_cubeFourierLp c hL M_lat hM_b _ k
  have hP₀_orth : Pairwise fun kj₁ kj₂ ↦ ⟪P₀ (B_hilb kj₁), P₀ (B_hilb kj₂)⟫_ℂ = 0 := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
    rw [hP₀_apply, hP₀_apply, inner_compLpL_toSpanSingleton]
    rcases eq_or_ne k₁ k₂ with rfl | hk_ne
    · have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
      have hinner_zero : ⟪(M_lat k₁ : H₁ →ₗ[ℂ] H₂)
          ((M_lat k₁ : H₁ →ₗ[ℂ] H₂).rightSingularBasis j₁),
          (M_lat k₁ : H₁ →ₗ[ℂ] H₂)
            ((M_lat k₁ : H₁ →ₗ[ℂ] H₂).rightSingularBasis j₂)⟫_ℂ = 0 := by
        rw [LinearMap.inner_apply_rightSingularBasis,
          orthonormal_iff_ite.mp ((M_lat k₁ : H₁ →ₗ[ℂ] H₂).rightSingularBasis).orthonormal]
        simp [hj_ne]
      change ⟪(M_lat k₁ : H₁ →ₗ[ℂ] H₂) _, (M_lat k₁ : H₁ →ₗ[ℂ] H₂) _⟫_ℂ * _ = 0
      rw [hinner_zero, zero_mul]
    · rw [(orthonormal_cubeFourierLp c hL).2 hk_ne, mul_zero]
  have hP₀_norm : ∀ (k : Fin d → ℤ) (j : Fin (Module.finrank ℂ H₁)),
      ‖P₀ (B_hilb (k, j))‖ = (M_lat k : H₁ →ₗ[ℂ] H₂).singularValues j := fun k j ↦ by
    rw [hP₀_apply]
    have hnorm_span : ∀ (w : H₂) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        ‖(toSpanSingleton ℂ w).compLpL 2 volume f‖ = ‖w‖ * ‖f‖ := fun w f ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ ‖w‖ * ‖f‖)]
      congr 1
      have h := congrArg Complex.re (inner_compLpL_toSpanSingleton w w f f)
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h
      norm_cast at h
      linarith [mul_pow ‖w‖ ‖f‖ 2]
    rw [hnorm_span, (orthonormal_cubeFourierLp c hL).1 k, mul_one]
    exact LinearMap.norm_apply_rightSingularBasis (M_lat k : H₁ →ₗ[ℂ] H₂) j
  have hsv_P_P₀ : ∀ n : ℕ, (P.singularValue n : ℝ) = (P₀.singularValue n : ℝ) := fun n ↦ by
    refine le_antisymm ?_ ?_
    · have h1 := NNReal.coe_le_coe.mpr (P₀.singularValue_comp_le_right R_in n)
      rw [← hP_factor, NNReal.coe_mul, coe_nnNorm] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (norm_restrictComapCLM_le hQ)
        (P₀.singularValue n).coe_nonneg).trans_eq (mul_one _))
    · have h1 := NNReal.coe_le_coe.mpr (P.singularValue_comp_le_right E_in.toContinuousLinearMap n)
      rw [NNReal.coe_mul, coe_nnNorm] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left E_in.norm_toContinuousLinearMap_le
        (P.singularValue n).coe_nonneg).trans_eq (mul_one _))
  have hcount_eq : ∀ t : ℝ, P.singularValueCount t = P₀.singularValueCount t := fun t ↦ by
    simp only [ContinuousLinearMap.singularValueCount_def, hsv_P_P₀]
  let g_hom : Fin (Module.finrank ℂ H₁) → EuclideanSpace ℝ (Fin d) → ℝ := fun j ξ ↦
    ((B₀ ∘L X_inf ξ ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j
  have hg_cont : ∀ j, ContinuousOn (g_hom j) {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := fun j ξ hξ ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    have hcont_op : ContinuousWithinAt (fun η ↦ B₀ ∘L X_inf η ∘L A₀) {0}ᶜ ξ :=
      ((ContinuousLinearMap.compL ℂ H₁ M₂ H₂ B₀).comp
        ((ContinuousLinearMap.compL ℂ H₁ M₁ M₂).flip A₀)).continuous.continuousAt
        |>.comp_continuousWithinAt (hX_cd.continuousOn ξ hξ)
    filter_upwards [hcont_op.eventually (Metric.ball_mem_nhds _ hε)] with η hη
    rw [Real.dist_eq]
    have hsub : ((B₀ ∘L X_inf η ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂) -
        ((B₀ ∘L X_inf ξ ∘L A₀ : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂) =
        (((B₀ ∘L X_inf η ∘L A₀) - (B₀ ∘L X_inf ξ ∘L A₀) : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂) := rfl
    have hnorm_eq : ‖LinearMap.toContinuousLinearMap
        ((((B₀ ∘L X_inf η ∘L A₀) - (B₀ ∘L X_inf ξ ∘L A₀) : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂))‖ =
        ‖(B₀ ∘L X_inf η ∘L A₀) - (B₀ ∘L X_inf ξ ∘L A₀)‖ := by congr 1
    have hlt_op : ‖(B₀ ∘L X_inf η ∘L A₀) - (B₀ ∘L X_inf ξ ∘L A₀)‖ < ε := by
      rwa [← dist_eq_norm_sub]
    exact (LinearMap.abs_singularValues_sub_singularValues_le _ _ j).trans_lt
      (by rwa [hsub, hnorm_eq])
  have hg_hom : ∀ j (t : ℝ), 0 < t → ∀ ξ ≠ 0, g_hom j (t • ξ) = t ^ (-τ) * g_hom j ξ :=
    fun j t ht ξ hξ ↦ by
      dsimp only [g_hom]
      have hsc : B₀ ∘L X_inf (t • ξ) ∘L A₀ = (t ^ (-τ) : ℝ) • (B₀ ∘L X_inf ξ ∘L A₀) := by
        ext v; simp [hX_hom t ht ξ hξ]
      rw [hsc, ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
        ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
        show ((t ^ (-τ) : ℝ) • (B₀ ∘L X_inf ξ ∘L A₀)) =
          ((t ^ (-τ) : ℝ) : ℂ) • (B₀ ∘L X_inf ξ ∘L A₀) from by ext v; simp,
        ContinuousLinearMap.singularValue_smul, NNReal.coe_mul, coe_nnNorm,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  let g_lat : Fin (Module.finrank ℂ H₁) → EuclideanSpace ℝ (Fin d) → ℝ := fun j ξ ↦
    g_hom j ((2 * Real.pi / L) • ξ)
  have hsc_pos : 0 < 2 * Real.pi / L := div_pos Real.two_pi_pos hL
  have hglat_cont : ∀ j, ContinuousOn (g_lat j) {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := fun j ↦
    (hg_cont j).comp (continuous_id.const_smul (2 * Real.pi / L)).continuousOn
      fun ξ hξ ↦ smul_ne_zero hsc_pos.ne' hξ
  have hglat_hom : ∀ j (t : ℝ), 0 < t → ∀ ξ ≠ 0, g_lat j (t • ξ) = t ^ (-τ) * g_lat j ξ :=
    fun j t ht ξ hξ ↦ by
      dsimp only [g_lat]; rw [smul_comm, hg_hom j t ht _ (smul_ne_zero hsc_pos.ne' hξ)]
  have hvol_glat : ∀ j, volume.real {ξ : EuclideanSpace ℝ (Fin d) | g_lat j ξ > 1} =
      L ^ d / (2 * Real.pi) ^ d *
        volume.real {ξ : EuclideanSpace ℝ (Fin d) | g_hom j ξ > 1} := fun j ↦ by
    have hpre : {ξ : EuclideanSpace ℝ (Fin d) | g_lat j ξ > 1} =
        (L / (2 * Real.pi)) • {ξ : EuclideanSpace ℝ (Fin d) | g_hom j ξ > 1} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, g_lat]
      have h1 : (L / (2 * Real.pi)) * (2 * Real.pi / L) = 1 := by
        field_simp [hL.ne', Real.pi_pos.ne']
      have h2 : (2 * Real.pi / L) * (L / (2 * Real.pi)) = 1 := by
        field_simp [hL.ne', Real.pi_pos.ne']
      exact ⟨fun h ↦ ⟨(2 * Real.pi / L) • ξ, h, by rw [smul_smul, h1, one_smul]⟩,
        fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, smul_smul, h2, one_smul]⟩
    rw [hpre, measureReal_def,
      Measure.addHaar_smul_of_nonneg volume (div_pos hL Real.two_pi_pos).le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (div_pos hL Real.two_pi_pos).le d),
      div_pow, measureReal_def]
  let K_exc : Set (Fin d → ℤ) := {k | ‖(2 * Real.pi / L) • intLatticePoint k‖ < 2}
  have hK_exc_fin : K_exc.Finite := by
    let R_k : ℤ := ⌈L / Real.pi⌉ + 1
    refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-R_k) R_k).subset fun k hk i _ ↦ ?_
    have h1 : 2 * Real.pi / L * |(k i : ℝ)| < 2 := by
      have hi : |(k i : ℝ)| ≤ ‖intLatticePoint k‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intLatticePoint k) i
      exact (mul_le_mul_of_nonneg_left hi hsc_pos.le).trans_lt
        (by simpa [K_exc, norm_smul, Real.norm_of_nonneg hsc_pos.le] using hk)
    have h2 : |(k i : ℝ)| < L / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; have hmul := mul_lt_mul_of_pos_left h1 hL
      have heq : L * (2 * Real.pi / L * |(k i : ℝ)|) = 2 * (|(k i : ℝ)| * Real.pi) := by
        field_simp [hL.ne']
      linarith
    have h3 : |(k i : ℝ)| ≤ (R_k : ℝ) :=
      h2.le.trans (by dsimp [R_k]; push_cast; linarith [Int.le_ceil (L / Real.pi)])
    exact ⟨by exact_mod_cast (abs_le.mp h3).1, by exact_mod_cast (abs_le.mp h3).2⟩
  have hM_lat_eq_of_notMem : ∀ {k : Fin d → ℤ}, k ∉ K_exc →
      M_lat k = B₀ ∘L X_inf ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀ := fun hk_exc ↦
    congrArg (fun T ↦ B₀ ∘L T ∘L A₀)
      (cutoffHomogFreq_of_two_le_norm X_inf hX_cd hX_hom (not_lt.mp hk_exc))
  let N_exc : ℕ := hK_exc_fin.toFinset.card * Module.finrank ℂ H₁
  set RHS : ℝ := L ^ d / (2 * Real.pi) ^ d *
    ∑ j : Fin (Module.finrank ℂ H₁), volume.real {ξ : EuclideanSpace ℝ (Fin d) | g_hom j ξ > 1}
  have hRHS_nn : 0 ≤ RHS :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have htend_count : Tendsto (fun t : ℝ ↦
      t ^ ((d : ℝ) / τ) * ((P.singularValueCount t).toNat : ℝ)) (𝓝[>] 0) (𝓝 RHS) := by
    have hweyl_sum : Tendsto (fun t : ℝ ↦ ∑ j : Fin (Module.finrank ℂ H₁),
          t ^ ((d : ℝ) / τ) *
            ((Set.ncard {k : Fin d → ℤ | k ≠ 0 ∧ g_lat j (intLatticePoint k) > t} : ℕ) : ℝ))
        (𝓝[>] 0) (𝓝 RHS) := by
      have hsum_eq : RHS = ∑ j : Fin (Module.finrank ℂ H₁),
          volume.real {ξ : EuclideanSpace ℝ (Fin d) | g_lat j ξ > 1} := by
        simp_rw [hvol_glat, ← Finset.mul_sum]; rfl
      rw [hsum_eq]; refine tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_rpow_div_mul_ncard_intLatticePoint_homog_gt hτ (hglat_cont j) (hglat_hom j)
    have hfin_j : ∀ {t : ℝ}, 0 < t → ∀ j : Fin (Module.finrank ℂ H₁),
        {k : Fin d → ℤ | k ≠ 0 ∧ g_lat j (intLatticePoint k) > t}.Finite := fun {t} ht j ↦ by
      obtain ⟨R_j, hR_j⟩ :=
        (isBounded_homog_gt_one hτ (hglat_cont j) (hglat_hom j)).subset_closedBall 0
      set S_t : ℝ := t ^ (-1 / τ) * max R_j 0 + 1
      let B_int : ℤ := ⌈S_t⌉
      refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-B_int) B_int).subset
        fun k ⟨hk0, hgt⟩ i _ ↦ ?_
      have hkp0 : intLatticePoint k ≠ 0 := by rwa [ne_eq, intLatticePoint_eq_zero_iff]
      have hsc_1 : (t ^ (1 / τ)) • intLatticePoint k ∈
          {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0 ∧ g_lat j ξ > 1} := by
        refine ⟨smul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hkp0, ?_⟩
        rw [hglat_hom j _ (Real.rpow_pos_of_pos ht _) _ hkp0, ← Real.rpow_mul ht.le,
          show (1 / τ) * (-τ) = -1 by field_simp [hτ.ne'], Real.rpow_neg_one]
        exact (one_lt_inv_mul₀ ht).mpr hgt
      have hnorm_le : ‖(t ^ (1 / τ)) • intLatticePoint k‖ ≤ R_j := by
        simpa [mem_closedBall_zero_iff] using hR_j hsc_1
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hnorm_le
      have hk_le : ‖intLatticePoint k‖ ≤ S_t := by
        have h1 := mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg ht.le (-1 / τ))
        rw [← mul_assoc, ← Real.rpow_add ht, show -1 / τ + 1 / τ = 0 by ring,
          Real.rpow_zero, one_mul] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (le_max_left R_j 0)
          (Real.rpow_nonneg ht.le _)).trans (by dsimp [S_t]; linarith))
      have hi1 : |(k i : ℝ)| ≤ ‖intLatticePoint k‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intLatticePoint k) i
      have hi : |(k i : ℝ)| ≤ (B_int : ℝ) := (hi1.trans hk_le).trans (Int.le_ceil S_t)
      exact ⟨by exact_mod_cast (abs_le.mp hi).1, by exact_mod_cast (abs_le.mp hi).2⟩
    have hfin_super_all : ∀ {t : ℝ}, 0 < t →
        {kj : (Fin d → ℤ) × Fin (Module.finrank ℂ H₁) | t < ‖P₀ (B_hilb kj)‖}.Finite :=
      fun {t} ht ↦ by
        refine Set.Finite.subset ((hK_exc_fin.prod finite_univ).union
          (finite_iUnion fun j ↦ (hfin_j ht j).image fun k ↦ (k, j))) fun ⟨k, j⟩ hkj ↦ ?_
        by_cases hk_exc : k ∈ K_exc
        · exact Or.inl ⟨hk_exc, mem_univ j⟩
        · refine Or.inr (mem_iUnion.mpr ⟨j, k, ⟨fun hk0 ↦ hk_exc ?_, ?_⟩, rfl⟩)
          · subst hk0; simp [K_exc]
          · simpa [hP₀_norm, hM_lat_eq_of_notMem hk_exc, g_lat, g_hom] using hkj
    have hP_cnt_eq : ∀ {t : ℝ} (ht : 0 < t),
        P.singularValueCount t = ((hfin_super_all ht).toFinset.card : ℕ∞) := fun {t} ht ↦ by
      have hdr : ∀ n, (P₀.singularValue n : ℝ) =
          TauCeti.decreasingRearrangement (fun kj ↦ ‖P₀ (B_hilb kj)‖) n :=
        B_hilb.singularValue_eq_decreasingRearrangement hP₀_orth
      have hset_sv : {n : ℕ | t < (P₀.singularValue n : ℝ)} =
          (Finset.range (hfin_super_all ht).toFinset.card : Set ℕ) := by
        rw [Finset.coe_range]; simp_rw [hdr]
        exact TauCeti.setOf_lt_decreasingRearrangement ht.le (hfin_super_all ht)
      rw [hcount_eq t, ContinuousLinearMap.singularValueCount_def, hset_sv,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    have hdiff_bdd : ∀ {t : ℝ}, 0 < t →
        |((P.singularValueCount t).toNat : ℝ) - ∑ j : Fin (Module.finrank ℂ H₁),
            ((Set.ncard {k : Fin d → ℤ | k ≠ 0 ∧ g_lat j (intLatticePoint k) > t} : ℕ) : ℝ)| ≤
          (N_exc : ℝ) := fun {t} ht ↦ by
      classical
      rw [hP_cnt_eq ht, ENat.toNat_natCast]
      let F_exc : Finset ((Fin d → ℤ) × Fin (Module.finrank ℂ H₁)) :=
        hK_exc_fin.toFinset ×ˢ Finset.univ
      have hF_exc_card : F_exc.card = N_exc := by simp [F_exc, N_exc, Finset.card_product]
      let F_weyl : Finset ((Fin d → ℤ) × Fin (Module.finrank ℂ H₁)) :=
        Finset.univ.biUnion fun j : Fin (Module.finrank ℂ H₁) ↦
          (hfin_j ht j).toFinset.map ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      have hF_weyl_mem : ∀ kj : (Fin d → ℤ) × Fin (Module.finrank ℂ H₁),
          kj ∈ F_weyl ↔ kj.1 ≠ 0 ∧ g_lat kj.2 (intLatticePoint kj.1) > t := fun ⟨k, j⟩ ↦ by
        simp only [F_weyl, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun ⟨j', k', hk', heq⟩ ↦ (Prod.mk.inj heq).2 ▸ (Prod.mk.inj heq).1 ▸ hk',
          fun hk ↦ ⟨j, k, hk, rfl⟩⟩
      have hF_weyl_card : (F_weyl.card : ℝ) = ∑ j : Fin (Module.finrank ℂ H₁),
          ((Set.ncard {k : Fin d → ℤ | k ≠ 0 ∧ g_lat j (intLatticePoint k) > t} : ℕ) : ℝ) := by
        have hdisj_u : ((Finset.univ : Finset (Fin (Module.finrank ℂ H₁))) : Set _).PairwiseDisjoint
            (fun j ↦ (hfin_j ht j).toFinset.map ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩) :=
          fun j₁ _ j₂ _ hne ↦ by
            rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
            simp only [Finset.mem_map] at hp₁ hp₂
            obtain ⟨k₁, _, rfl⟩ := hp₁; obtain ⟨k₂, _, heq⟩ := hp₂
            exact hne (Prod.mk.inj heq).2.symm
        rw [Finset.card_biUnion hdisj_u, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (hfin_j ht j)]
      rw [← hF_weyl_card]
      have hsub1 : (hfin_super_all ht).toFinset ⊆ F_weyl ∪ F_exc := fun ⟨k, j⟩ hkj ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hkj
        by_cases hk_exc : k ∈ K_exc
        · exact Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset hK_exc_fin).mpr hk_exc,
              Finset.mem_univ j⟩)
        · refine Finset.mem_union_left _ ((hF_weyl_mem (k, j)).mpr ⟨fun hk0 ↦ hk_exc ?_, ?_⟩)
          · subst hk0; simp [K_exc]
          · simpa [hP₀_norm, hM_lat_eq_of_notMem hk_exc, g_lat, g_hom] using hkj
      have hsub2 : F_weyl ⊆ (hfin_super_all ht).toFinset ∪ F_exc := fun ⟨k, j⟩ hkj ↦ by
        obtain ⟨_, hgt⟩ := (hF_weyl_mem (k, j)).mp hkj
        by_cases hk_exc : k ∈ K_exc
        · exact Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset hK_exc_fin).mpr hk_exc,
              Finset.mem_univ j⟩)
        · refine Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_)
          simpa [hP₀_norm, hM_lat_eq_of_notMem hk_exc, g_lat, g_hom] using hgt
      have hc1 : (((hfin_super_all ht).toFinset.card : ℕ) : ℝ) ≤ (F_weyl.card : ℝ) + N_exc := by
        exact_mod_cast (Finset.card_le_card hsub1).trans
          ((Finset.card_union_le _ _).trans_eq (by rw [hF_exc_card]))
      have hc2 : (F_weyl.card : ℝ) ≤ (((hfin_super_all ht).toFinset.card : ℕ) : ℝ) + N_exc := by
        exact_mod_cast (Finset.card_le_card hsub2).trans
          ((Finset.card_union_le _ _).trans_eq (by rw [hF_exc_card]))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have herr_zero : Tendsto (fun t : ℝ ↦ t ^ ((d : ℝ) / τ) * (N_exc : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ ((d : ℝ) / τ)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hp_pos.ne'] using
          (Real.continuousAt_rpow_const 0 ((d : ℝ) / τ) (Or.inr hp_pos.le)).tendsto
      simpa [zero_mul] using (h0.mono_left nhdsWithin_le_nhds).mul_const (N_exc : ℝ)
    have hsub_zero : Tendsto (fun t : ℝ ↦
        t ^ ((d : ℝ) / τ) * ((P.singularValueCount t).toNat : ℝ) -
          ∑ j : Fin (Module.finrank ℂ H₁), t ^ ((d : ℝ) / τ) *
            ((Set.ncard {k : Fin d → ℤ | k ≠ 0 ∧ g_lat j (intLatticePoint k) > t} : ℕ) : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ herr_zero
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht
      rw [← Finset.mul_sum, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      exact mul_le_mul_of_nonneg_left (hdiff_bdd ht) (Real.rpow_nonneg ht.le _)
    simpa [add_zero] using hsub_zero.add hweyl_sum
  let p : ℝ := (d : ℝ) / τ
  have hmap_pos : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (NNReal.continuous_coe.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ NNReal.coe_pos.mpr ht)
  have htend_enn : Tendsto
      (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (P.singularValueCount (t : ℝ) : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal RHS)) := by
    refine ((ENNReal.continuous_ofReal.tendsto RHS).comp (htend_count.comp hmap_pos)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have hcnt_fin : P.singularValueCount (t : ℝ) ≠ ⊤ := fun htop ↦ by
      have hlt := P.rpow_mul_singularValueCount_le_weakSchattenENorm_rpow hp_pos t
      rw [htop, ENat.toENNReal_top,
        ENNReal.mul_top (by simp [ht_ne, ENNReal.rpow_eq_zero_iff]), top_le_iff] at hlt
      exact (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hP_ws.weakSchattenENorm_ne_top).ne hlt
    change ENNReal.ofReal ((t : ℝ) ^ p * ((P.singularValueCount (t : ℝ)).toNat : ℝ)) =
      (t : ℝ≥0∞) ^ p * (P.singularValueCount (t : ℝ) : ℝ≥0∞)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg t.coe_nonneg p),
      ← ENNReal.ofReal_rpow_of_pos ht_pos, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.natCast_toNat hcnt_fin]
  have hls_enn : P.limsupWeakSchattenENorm p ^ p = ENNReal.ofReal RHS :=
    (P.limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount hp_pos).trans htend_enn.limsup_eq
  have hli_enn : P.liminfWeakSchattenENorm p ^ p = ENNReal.ofReal RHS :=
    (P.liminfWeakSchattenENorm_rpow_eq_liminf_singularValueCount hp_pos).trans htend_enn.liminf_eq
  refine ⟨C_b, hM_b, hP_ws, ?_, ?_⟩
  · change P.limsupWeakSchatten p ^ p = RHS
    rw [ContinuousLinearMap.limsupWeakSchatten_def, ENNReal.toReal_rpow, hls_enn,
      ENNReal.toReal_ofReal hRHS_nn]
  · change P.liminfWeakSchatten p ^ p = RHS
    rw [ContinuousLinearMap.liminfWeakSchatten_def, ENNReal.toReal_rpow, hli_enn,
      ENNReal.toReal_ofReal hRHS_nn]

end PeriodicCube

end MeasureTheory.Lp

end
