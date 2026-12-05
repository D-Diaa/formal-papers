/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CircleHankel

import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Nehari's Theorem and Best $H^\infty(\mathbb{T})$ Approximation

Nehari's shift-intertwining characterization of circle Hankel operators and best
$H^\infty(\mathbb{T})$ approximation distance formula
$\|H_\psi\| = \mathrm{dist}(\psi, H^\infty(\mathbb{T}))$ on `TauCeti.HardySpace`
($H^2(\mathbb{T})$ on `UnitAddCircle`).

## Main declarations

- `AddCircle.exists_circleHankel_eq_and_norm_eq_of_intertwine`,
  `AddCircle.exists_circleHankel_eq_iff_intertwine`,
  `AddCircle.exists_classicalHankel_eq_and_norm_eq_of_intertwine`,
  `AddCircle.exists_classicalHankel_eq_iff_intertwine`: Nehari's theorem characterizing operators
  intertwining `TauCeti.hardyShift` and its adjoint, with exact norm preservation.
- `AddCircle.exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_circleHankel`,
  `AddCircle.bddBelow_image_norm_sub_hardyMultiplierAlgebra`,
  `AddCircle.norm_circleHankel_eq_sInf_norm_sub`, `AddCircle.norm_circleHankel_eq_ciInf_norm_sub`:
  attainment and formula $\|H_\psi\| = \mathrm{dist}(\psi, H^\infty(\mathbb{T}))$.
- `AddCircle.norm_circleHankel_fourierLp_neg_one`,
  `AddCircle.circleHankel_fourierLp_neg_one_ne_zero`,
  `AddCircle.hardyShift_comp_hardyShift_ne_adjoint_comp`,
  `AddCircle.not_exists_circleHankel_eq_hardyShift`: concrete examples for $e_{-1}$ and the
  forward shift `TauCeti.hardyShift`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace AddCircle

/-! ### Nehari's Theorem and Best $H^\infty(\mathbb{T})$ Approximation -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L1T := Lp ℂ 1 μT

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

section NehariTheorem

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private def tildeHardy (x : TauCeti.HardySpace) : TauCeti.HardySpace :=
  ⟨tildeLp 2 (x : L2T), (TauCeti.mem_hardySubmodule_iff _).mpr fun n hn ↦ by
    rw [fourierCoeff_tildeLp, TauCeti.HardySpace.fourierCoeff_eq_zero x hn, star_zero]⟩

private lemma hardyBasis_repr_tildeHardy (x : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (tildeHardy x) n = star (TauCeti.hardyBasis.repr x n) := by
  rw [TauCeti.hardyBasis_repr, tildeHardy, fourierCoeff_tildeLp, ← TauCeti.hardyBasis_repr]

private lemma tildeHardy_tildeHardy (x : TauCeti.HardySpace) : tildeHardy (tildeHardy x) = x :=
  Subtype.ext (tildeLp_tildeLp 2 (x : L2T))

private lemma norm_tildeHardy (x : TauCeti.HardySpace) : ‖tildeHardy x‖ = ‖x‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe x]; exact norm_tildeLp 2 (x : L2T)

private lemma tildeHardy_hardyBasis (n : ℕ) :
    tildeHardy (TauCeti.hardyBasis n) = TauCeti.hardyBasis n :=
  TauCeti.hardyBasis.repr.injective <| by
    ext k
    rw [hardyBasis_repr_tildeHardy, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp

private lemma inner_tildeHardy_tildeHardy (x y : TauCeti.HardySpace) :
    ⟪tildeHardy x, tildeHardy y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [← TauCeti.hardyBasis.repr.inner_map_map, ← TauCeti.hardyBasis.repr.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun k ↦ by
    simp only [hardyBasis_repr_tildeHardy, RCLike.inner_apply, RCLike.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma inner_tildeHardy_left (x y : TauCeti.HardySpace) :
    ⟪tildeHardy x, y⟫_ℂ = ⟪tildeHardy y, x⟫_ℂ := by
  rw [← tildeHardy_tildeHardy y, inner_tildeHardy_tildeHardy, tildeHardy_tildeHardy]

private lemma inner_hardyBasis_intertwine_eq {X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (hX : X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X)
    (i j : ℕ) :
    ⟪TauCeti.hardyBasis i, X (TauCeti.hardyBasis j)⟫_ℂ =
      ⟪TauCeti.hardyBasis (i + j), X (TauCeti.hardyBasis 0)⟫_ℂ := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    have hstep : ⟪TauCeti.hardyBasis i, X (TauCeti.hardyBasis (j + 1))⟫_ℂ =
        ⟪TauCeti.hardyBasis (i + 1), X (TauCeti.hardyBasis j)⟫_ℂ := by
      rw [← TauCeti.hardyShift_hardyBasis j,
        ← ContinuousLinearMap.comp_apply X TauCeti.hardyShift, hX,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        TauCeti.hardyShift_hardyBasis]
    rw [hstep, ih (i + 1), add_right_comm, add_assoc]

private lemma inner_tildeHardy_apply_zero_toeplitz {X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (hX : X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X)
    {a₁ : LinfT} (ha₁ : a₁ ∈ TauCeti.hardyMultiplierAlgebra) (f₂ : TauCeti.HardySpace) :
    ⟪tildeHardy (X (TauCeti.hardyBasis 0)), TauCeti.toeplitz a₁ f₂⟫_ℂ =
      ⟪tildeHardy (TauCeti.toeplitz a₁ (TauCeti.hardyBasis 0)), X f₂⟫_ℂ := by
  set v₀ := tildeHardy (X (TauCeti.hardyBasis 0))
  set f₁ := TauCeti.toeplitz a₁ (TauCeti.hardyBasis 0)
  let L₁ : TauCeti.HardySpace →L[ℂ] ℂ := (innerSL ℂ v₀).comp (TauCeti.toeplitz a₁)
  let L₂ : TauCeti.HardySpace →L[ℂ] ℂ := (innerSL ℂ (tildeHardy f₁)).comp X
  suffices hL : L₁ = L₂ from DFunLike.congr_fun hL f₂
  apply ContinuousLinearMap.ext_on (s := Set.range TauCeti.hardyBasis) (by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, TauCeti.hardyBasis.dense_span]
    rfl)
  rintro _ ⟨j, rfl⟩
  change ⟪v₀, TauCeti.toeplitz a₁ (TauCeti.hardyBasis j)⟫_ℂ =
    ⟪tildeHardy f₁, X (TauCeti.hardyBasis j)⟫_ℂ
  have ha₁_j : TauCeti.toeplitz a₁ (TauCeti.hardyBasis j) = (TauCeti.hardyShift ^ j) f₁ := by
    have hj_mem : fourierLp (T := 1) ∞ (j : ℤ) ∈ TauCeti.hardyMultiplierAlgebra :=
      (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff j).mpr (Int.natCast_nonneg j)
    rw [show TauCeti.hardyBasis j =
          TauCeti.toeplitz (fourierLp (T := 1) ∞ (j : ℤ)) (TauCeti.hardyBasis 0) by simp,
      ← ContinuousLinearMap.comp_apply,
      TauCeti.toeplitz_comp_of_analytic a₁ _ ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp hj_mem),
      mul_comm,
      ← TauCeti.toeplitz_comp_of_analytic _ a₁ ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp ha₁),
      ContinuousLinearMap.comp_apply, ← TauCeti.hardyShift_pow]
  have hadj_pow : (ContinuousLinearMap.adjoint (TauCeti.hardyShift ^ j)) v₀ =
      tildeHardy (X (TauCeti.hardyBasis j)) := TauCeti.hardyBasis.repr.injective <| by
    ext k
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.adjoint_inner_right, TauCeti.hardyShift_pow_hardyBasis,
      ← inner_conj_symm (TauCeti.hardyBasis (j + k)) v₀, inner_tildeHardy_left,
      tildeHardy_hardyBasis,
      ← inner_conj_symm (TauCeti.hardyBasis k) (tildeHardy (X (TauCeti.hardyBasis j))),
      inner_tildeHardy_left, tildeHardy_hardyBasis, inner_hardyBasis_intertwine_eq hX k j,
      add_comm]
  rw [ha₁_j, ← ContinuousLinearMap.adjoint_inner_left, hadj_pow, inner_tildeHardy_left]

private lemma exists_multiplier_of_bounded_holomorphic {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ B) :
    ∃ a₀ : LinfT, a₀ ∈ TauCeti.hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz a₀ (TauCeti.hardyBasis 0)).diskFunction w = h w := by
  let H : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.toHInftyBanachAlg ⟨hh, B, hB0, hB⟩
  have hmem : MemLp (Complex.radialBoundaryValue H) ∞ μT := memLp_top_of_bound
    (haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty H).aestronglyMeasurable)
    ‖H‖ (Eventually.of_forall (Complex.norm_radialBoundaryValue_le_norm H))
  let a₀ := hmem.toLp (Complex.radialBoundaryValue H)
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend H).1
    (fun w _ ↦ Complex.norm_bcfZeroExtend_le_norm H w)
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := a₀) (by
      filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty H, hmem.coeFn_toLp]
        with t ⟨L, hL⟩ ha
      rw [ha, hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp tendsto_radialSeq_nhdsLT)
  refine ⟨a₀, hspec.1, fun w hw ↦ (hspec.2 w hw).trans ?_⟩
  rw [Complex.bcfZeroExtend_of_mem _ hw]
  exact Complex.coe_toHInftyBanachAlg_apply ⟨hh, B, hB0, hB⟩ ⟨w, hw⟩

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    ((TauCeti.toeplitz a (TauCeti.hardyBasis 0) : TauCeti.HardySpace) : L2T) =ᵐ[μT]
      (a : UnitAddCircle → ℂ) := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards
    [Lp.multiplicationOperator_ae a ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
      coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
    smul_eq_mul, mul_one]

private lemma exists_outer_sqrt {G : TauCeti.HardySpace} (hG : TauCeti.IsOuterHardy G) {M : ℝ}
    (hGM : ∀ᵐ t ∂μT, ‖(G : L2T) t‖ ≤ M) :
    ∃ a₀ : LinfT, a₀ ∈ TauCeti.hardyMultiplierAlgebra ∧
      TauCeti.toeplitz a₀ (TauCeti.toeplitz a₀ (TauCeti.hardyBasis 0)) = G ∧
      ‖TauCeti.toeplitz a₀ (TauCeti.hardyBasis 0)‖ ^ 2 =
        ∫ t : UnitAddCircle, ‖(G : L2T) t‖ ∂μT := by
  have hG_disk_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖G.diskFunction w‖ ≤ M := fun w hw ↦ by
    rw [G.diskFunction_eq_integral_poissonKernel hw]
    have hpk_cont : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
        (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
        (continuous_subtype_val.comp AddCircle.continuous_toCircle)
        fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    have hpk_nn : ∀ s : UnitAddCircle, 0 ≤ poissonKernel 0 w (toC s) := fun _ ↦
      TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hw).le)
    have hpk_int : Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s)) μT :=
      hpk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpk_one : ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂μT = 1 := by
      have h :=
        AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
      simp only [Complex.ofReal_one, one_mul, add_zero] at h
      exact h.trans (TauCeti.circleAverage_poissonKernel (by simpa using hw))
    calc
      ‖∫ s : UnitAddCircle, poissonKernel 0 w (toC s) • (G : L2T) s ∂μT‖
          ≤ ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * M ∂μT :=
        norm_integral_le_of_norm_le (hpk_int.mul_const M) (hGM.mono fun s hs ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hpk_nn s)]
          exact mul_le_mul_of_nonneg_left hs (hpk_nn s))
      _ = M := by rw [integral_mul_const, hpk_one, one_mul]
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have hG_nz : (0 : ℂ) ∉ G.diskFunction '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, hw0⟩
    exact hG.diskFunction_ne_zero hw hw0
  obtain ⟨h, hhd, hheq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball
    G.differentiableOn_diskFunction hG_nz (by norm_num : (2 : ℕ) ≠ 0)
  have hh_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖h w‖ ≤ √M := fun w hw ↦ by
    have hhw : h w ^ 2 = G.diskFunction w := hheq hw
    rw [← Real.sqrt_sq (norm_nonneg (h w))]
    exact Real.sqrt_le_sqrt (by rw [← norm_pow, hhw]; exact hG_disk_le w hw)
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := exists_multiplier_of_bounded_holomorphic hhd
    (Real.sqrt_nonneg M) hh_le
  set g₀ := TauCeti.toeplitz a₀ (TauCeti.hardyBasis 0)
  have hg₀_sq : TauCeti.toeplitz a₀ g₀ = G := by
    rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro w hw
    have hhw : h w ^ 2 = G.diskFunction w := hheq hw
    rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hw),
      TauCeti.diskFunction_toeplitz_apply ha₀_mem g₀ (mem_ball_zero_iff.mp hw),
      ha₀_eq w hw, ← sq, hhw, Pi.zero_apply, sub_self]
  refine ⟨a₀, ha₀_mem, hg₀_sq, ?_⟩
  rw [← Submodule.norm_coe g₀, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coe_toeplitz_hardyBasis_zero_ae ha₀_mem,
    hg₀_sq ▸ TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha₀_mem g₀ ▸
      Lp.multiplicationOperator_ae a₀ (g₀ : L2T)] with t ht₁ ht₂
  rw [ht₂, ht₁, smul_eq_mul, norm_mul, sq]

private lemma polynomial_pairing_bound {X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (hX : X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X)
    (N : ℕ) (a : ℕ → ℂ) :
    ‖∑ m ∈ Finset.range N, a m * ⟪TauCeti.hardyBasis m, X (TauCeti.hardyBasis 0)⟫_ℂ‖ ≤
      ‖X‖ * ‖∑ m ∈ Finset.range N, a m • fourierLp (T := 1) 1 ((m : ℤ) + 1)‖ := by
  set P₂ : TauCeti.HardySpace := ∑ m ∈ Finset.range N, a m • TauCeti.hardyBasis m
  set P_C : C(UnitAddCircle, ℂ) := ∑ m ∈ Finset.range N, a m • fourier (T := 1) (m : ℤ)
  set q : L1T := ∑ m ∈ Finset.range N, a m • fourierLp (T := 1) 1 ((m : ℤ) + 1)
  set v₀ := tildeHardy (X (TauCeti.hardyBasis 0))
  have hsum_eq :
      ∑ m ∈ Finset.range N, a m * ⟪TauCeti.hardyBasis m, X (TauCeti.hardyBasis 0)⟫_ℂ =
        ⟪v₀, P₂⟫_ℂ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace), inner_tildeHardy_left,
      tildeHardy_hardyBasis]
  rw [hsum_eq]
  by_cases hP0 : P₂ = 0
  · rw [hP0, inner_zero_right, norm_zero]; positivity
  have hP₂_toLp : (P₂ : L2T) = ContinuousMap.toLp 2 μT ℂ P_C := by
    change TauCeti.hardySubmodule.subtypeL P₂ = ContinuousMap.toLp 2 μT ℂ P_C
    dsimp only [P₂, P_C]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, TauCeti.hardySubmodule.subtypeL_apply, TauCeti.coe_hardyBasis,
      coe_fourierBasis]
  have hP₂_ae : (P₂ : L2T) =ᵐ[μT] ⇑P_C :=
    hP₂_toLp ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT P_C
  have hq_toLp : q = ContinuousMap.toLp 1 μT ℂ (fourier (T := 1) 1 * P_C) := by
    simp only [q, P_C, fourierLp, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← map_smul]; congr 1; ext t
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [add_comm (m : ℤ) 1, fourier_add]; ring
  have hq_norm : ‖q‖ = ∫ t : UnitAddCircle, ‖(P₂ : L2T) t‖ ∂μT := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hq_toLp ▸ ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μT
      (fourier (T := 1) 1 * P_C), hP₂_ae] with t ht₁ ht₂
    rw [ht₁, ht₂, ContinuousMap.mul_apply, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  obtain ⟨b, s, G, hb, hs, hG, hfac⟩ := TauCeti.exists_canonical_factorization hP0
  have hbs_in : TauCeti.IsInnerMultiplier (b * s) := hb.isInnerMultiplier.mul hs.isInnerMultiplier
  have hfac' : P₂ = TauCeti.toeplitz (b * s) G := by
    rw [hfac, ← ContinuousLinearMap.comp_apply,
      TauCeti.toeplitz_comp_of_analytic b s
        ((TauCeti.mem_hardyMultiplierAlgebra_iff s).mp
          hs.isInnerMultiplier.mem_hardyMultiplierAlgebra)]
  have hPG_norm_ae : ∀ᵐ t ∂μT, ‖(G : L2T) t‖ = ‖(P₂ : L2T) t‖ := by
    have hcoe := hfac' ▸ TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
      hbs_in.mem_hardyMultiplierAlgebra G
    filter_upwards [hcoe ▸ Lp.multiplicationOperator_ae (b * s) (G : L2T),
      hbs_in.ae_norm_eq_one] with t ht h1
    rw [ht, norm_smul, h1, one_mul]
  have hG_bound : ∀ᵐ t ∂μT, ‖(G : L2T) t‖ ≤ ‖P_C‖ := by
    filter_upwards [hPG_norm_ae, hP₂_ae] with t ht₁ ht₂
    rw [ht₁, ht₂]; exact ContinuousMap.norm_coe_le_norm P_C t
  obtain ⟨a₀, ha₀_mem, hg₀_sq, hg₀_norm_sq⟩ := exists_outer_sqrt hG hG_bound
  set g₀ := TauCeti.toeplitz a₀ (TauCeti.hardyBasis 0)
  set a₁ : LinfT := b * s * a₀
  have ha₁_mem : a₁ ∈ TauCeti.hardyMultiplierAlgebra :=
    mul_mem hbs_in.mem_hardyMultiplierAlgebra ha₀_mem
  have hP₂_a₁ : P₂ = TauCeti.toeplitz a₁ g₀ := by
    rw [hfac', ← hg₀_sq, ← ContinuousLinearMap.comp_apply,
      TauCeti.toeplitz_comp_of_analytic (b * s) a₀
        ((TauCeti.mem_hardyMultiplierAlgebra_iff a₀).mp ha₀_mem)]
  set f₁ := TauCeti.toeplitz a₁ (TauCeti.hardyBasis 0)
  have hf₁_eq : f₁ = TauCeti.toeplitz (b * s) g₀ := by
    dsimp only [f₁, a₁, g₀]
    rw [← ContinuousLinearMap.comp_apply,
      TauCeti.toeplitz_comp_of_analytic (b * s) a₀
        ((TauCeti.mem_hardyMultiplierAlgebra_iff a₀).mp ha₀_mem)]
  have hf₁_norm : ‖f₁‖ = ‖g₀‖ := by
    rw [hf₁_eq, TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hbs_in]
  have hG_int : ∫ t : UnitAddCircle, ‖(G : L2T) t‖ ∂μT = ‖q‖ :=
    hq_norm ▸ integral_congr_ae hPG_norm_ae
  calc
    ‖⟪v₀, P₂⟫_ℂ‖ = ‖⟪tildeHardy f₁, X g₀⟫_ℂ‖ := by
      rw [hP₂_a₁, inner_tildeHardy_apply_zero_toeplitz hX ha₁_mem g₀]
    _ ≤ ‖tildeHardy f₁‖ * ‖X g₀‖ := norm_inner_le_norm _ _
    _ ≤ ‖f₁‖ * (‖X‖ * ‖g₀‖) := by
      rw [norm_tildeHardy]; exact mul_le_mul_of_nonneg_left (X.le_opNorm g₀) (norm_nonneg _)
    _ = ‖X‖ * ‖g₀‖ ^ 2 := by rw [hf₁_norm]; ring
    _ = ‖X‖ * ‖q‖ := by rw [hg₀_norm_sq, hG_int]

private lemma fourierCoeff_L1_add (f g : L1T) (k : ℤ) :
    fourierCoeff (f + g : L1T) k = fourierCoeff f k + fourierCoeff g k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_add f g), fourierCoeff, fourierCoeff, fourierCoeff,
    ← integral_add (((Lp.memLp f).integrable le_rfl).fourier_smul (-k))
      (((Lp.memLp g).integrable le_rfl).fourier_smul (-k))]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, smul_add])

private lemma fourierCoeff_L1_smul (c : ℂ) (f : L1T) (k : ℤ) :
    fourierCoeff (c • f : L1T) k = c * fourierCoeff f k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff, fourierCoeff, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [smul_eq_mul]; ring)

/-- **Nehari's Theorem (norm-preserving symbol existence).** Every bounded linear operator
$X : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ satisfying $X S = S^\dagger X$ is equal to
`circleHankel φ` for some symbol $\phi \in L^\infty(\mathbb{T})$ with $\|\phi\|_\infty = \|X\|$. -/
theorem exists_circleHankel_eq_and_norm_eq_of_intertwine
    {X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (hX : X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X) :
    ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), circleHankel φ = X ∧ ‖φ‖ = ‖X‖ := by
  set c : ℕ → ℂ := fun m ↦ ⟪TauCeti.hardyBasis m, X (TauCeti.hardyBasis 0)⟫_ℂ
  let e₁ : ℕ → L1T := fun m ↦ fourierLp (T := 1) 1 ((m : ℤ) + 1)
  let S₁ : Submodule ℂ L1T := Submodule.span ℂ (Set.range e₁)
  have hfin_rep : ∀ q ∈ S₁, ∃ (N : ℕ) (a : ℕ → ℂ),
      q = ∑ m ∈ Finset.range N, a m • e₁ m := fun q hq ↦ by
    induction hq using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨k, rfl⟩ := hx
      refine ⟨k + 1, fun m ↦ if m = k then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk])
        (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk)]; simp
    | zero => exact ⟨0, fun _ ↦ 0, by simp⟩
    | add _ _ _ _ hx hy =>
      rcases hx with ⟨N₁, a₁, rfl⟩; rcases hy with ⟨N₂, a₂, rfl⟩
      refine ⟨max N₁ N₂,
        fun m ↦ (if m < N₁ then a₁ m else 0) + (if m < N₂ then a₂ m else 0), ?_⟩
      simp_rw [add_smul, Finset.sum_add_distrib]; congr 1
      · rw [← Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂))
          (fun m _ hm ↦ by simp [Finset.mem_range.not.mp hm])]
        exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
      · rw [← Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂))
          (fun m _ hm ↦ by simp [Finset.mem_range.not.mp hm])]
        exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
    | smul α _ _ hx =>
      rcases hx with ⟨N, a, rfl⟩
      refine ⟨N, fun m ↦ α * a m, ?_⟩
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ (mul_smul α (a m) (e₁ m)).symm
  have hfc_fin (N : ℕ) (a : ℕ → ℂ) (k : ℕ) :
      fourierCoeff (∑ m ∈ Finset.range N, a m • e₁ m : L1T) ((k : ℤ) + 1) =
        if k < N then a k else 0 := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, not_lt_zero, ↓reduceIte]
      rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 μT)]; simp [fourierCoeff]
    | succ N ih =>
      rw [Finset.sum_range_succ, fourierCoeff_L1_add, ih, fourierCoeff_L1_smul,
        TauCeti.fourierCoeff_fourierLp]
      by_cases hkN : k = N
      · subst hkN; simp
      · rw [ite_eq_right (by omega : ¬ (((k : ℤ) + 1) = ((N : ℤ) + 1))), mul_zero, add_zero]
        split_ifs with h1 h2 <;> first | rfl | omega
  have hsumm (q : S₁) : Summable (fun m : ℕ ↦ fourierCoeff (q : L1T) ((m : ℤ) + 1) * c m) := by
    obtain ⟨N, a, hq_eq⟩ := hfin_rep q.1 q.2
    refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_
    rw [hq_eq, hfc_fin, ite_eq_right (Finset.mem_range.not.mp hm), zero_mul]
  let Λ₀_lin : S₁ →ₗ[ℂ] ℂ :=
    { toFun q := ∑' m : ℕ, fourierCoeff (q : L1T) ((m : ℤ) + 1) * c m
      map_add' q₁ q₂ := by
        rw [← (hsumm q₁).tsum_add (hsumm q₂)]
        exact tsum_congr fun m ↦ by rw [Submodule.coe_add, fourierCoeff_L1_add, add_mul]
      map_smul' α q := by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, fourierCoeff_L1_smul, mul_assoc,
          tsum_mul_left, smul_eq_mul] }
  have hΛ₀_fin (N : ℕ) (a : ℕ → ℂ) (hmem : (∑ m ∈ Finset.range N, a m • e₁ m : L1T) ∈ S₁) :
      Λ₀_lin ⟨∑ m ∈ Finset.range N, a m • e₁ m, hmem⟩ = ∑ m ∈ Finset.range N, a m * c m := by
    change
      (∑' m : ℕ, fourierCoeff (∑ k ∈ Finset.range N, a k • e₁ k : L1T) ((m : ℤ) + 1) * c m) = _
    rw [tsum_eq_sum (s := Finset.range N) fun m hm ↦ by
      rw [hfc_fin, ite_eq_right (Finset.mem_range.not.mp hm), zero_mul]]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [hfc_fin, ite_eq_left (Finset.mem_range.mp hm)]
  have hΛ₀_bound : ∀ q : S₁, ‖Λ₀_lin q‖ ≤ ‖X‖ * ‖q‖ := fun q ↦ by
    obtain ⟨N, a, hq_eq⟩ := hfin_rep q.1 q.2
    have hq_sub : q = ⟨∑ m ∈ Finset.range N, a m • e₁ m, hq_eq ▸ q.2⟩ := Subtype.ext hq_eq
    rw [hq_sub, hΛ₀_fin]; exact polynomial_pairing_bound hX N a
  let Λ₀ : StrongDual ℂ S₁ := LinearMap.mkContinuous Λ₀_lin ‖X‖ hΛ₀_bound
  have hΛ₀_norm : ‖Λ₀‖ ≤ ‖X‖ := LinearMap.mkContinuous_norm_le Λ₀_lin (norm_nonneg X) hΛ₀_bound
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq S₁ Λ₀
  let φ : LinfT := (Lp.dualOneEquiv ℂ μT).symm Λ
  have hφ_norm_le : ‖φ‖ ≤ ‖X‖ := by rw [LinearIsometryEquiv.norm_map, hΛ_norm]; exact hΛ₀_norm
  have hφ_coeff (m : ℕ) : fourierCoeff φ (-((m : ℤ) + 1)) = c m := by
    have hm_mem : e₁ m ∈ S₁ := Submodule.subset_span ⟨m, rfl⟩
    have hΛ_e : Λ (e₁ m) = c m := by
      rw [hΛ_ext ⟨e₁ m, hm_mem⟩]
      change (∑' k : ℕ, fourierCoeff (e₁ m) ((k : ℤ) + 1) * c k) = c m
      rw [tsum_eq_single m fun k hk ↦ by
        dsimp only [e₁]; rw [TauCeti.fourierCoeff_fourierLp, ite_eq_right (by omega), zero_mul]]
      dsimp only [e₁]; rw [TauCeti.fourierCoeff_fourierLp, ite_eq_left rfl, one_mul]
    rw [← hΛ_e, ← Lp.integral_dualOneEquiv_symm_mul Λ (e₁ m), fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 1) 1 ((m : ℤ) + 1)] with t ht
    change fourier (T := 1) (- -((m : ℤ) + 1)) t • φ t = φ t * e₁ m t
    rw [neg_neg, ht, smul_eq_mul, mul_comm]
  have hHX : circleHankel φ = X := by
    apply TauCeti.hardyBasis.ext_inner_apply TauCeti.hardyBasis; intro i j
    rw [inner_hardyBasis_circleHankel_hardyBasis,
      show -((i : ℤ) + j + 1) = -(((i + j : ℕ) : ℤ) + 1) by push_cast; ring,
      hφ_coeff (i + j), inner_hardyBasis_intertwine_eq hX i j]
  exact ⟨φ, hHX, le_antisymm hφ_norm_le (hHX ▸ norm_circleHankel_le φ)⟩

/-- **Nehari's Theorem (shift-intertwining characterization).** A bounded linear operator
$X : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ is a circle Hankel operator `circleHankel φ` for some
$\phi \in L^\infty(\mathbb{T})$ if and only if $X S = S^\dagger X$. -/
theorem exists_circleHankel_eq_iff_intertwine (X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), circleHankel φ = X) ↔
      X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ circleHankel_comp_hardyShift φ,
   fun hX ↦ let ⟨φ, hφ, _⟩ := exists_circleHankel_eq_and_norm_eq_of_intertwine hX; ⟨φ, hφ⟩⟩

/-- Norm-preserving Nehari theorem for `TauCeti.classicalHankel`. -/
theorem exists_classicalHankel_eq_and_norm_eq_of_intertwine
    {X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (hX : X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X) :
    ∃ a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      TauCeti.classicalHankel a = X ∧ ‖a‖ = ‖X‖ := by
  obtain ⟨φ, hφ, hnorm⟩ := exists_circleHankel_eq_and_norm_eq_of_intertwine hX
  exact ⟨conjArgLp ∞ φ, (circleHankel_eq_classicalHankel φ).symm.trans hφ,
    (norm_conjArgLp ∞ φ).trans hnorm⟩

/-- Shift-intertwining characterization of `TauCeti.classicalHankel` operators on
`TauCeti.HardySpace`. -/
theorem exists_classicalHankel_eq_iff_intertwine (X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (∃ a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), TauCeti.classicalHankel a = X) ↔
      X ∘L TauCeti.hardyShift = ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L X := by
  refine ⟨?_, fun hX ↦ let ⟨a, ha, _⟩ := exists_classicalHankel_eq_and_norm_eq_of_intertwine hX
    ⟨a, ha⟩⟩
  rintro ⟨a, rfl⟩
  rw [classicalHankel_eq_circleHankel]
  exact circleHankel_comp_hardyShift _

/-- **Existence of best $H^\infty(\mathbb{T})$ approximation.** For every
$\psi \in L^\infty(\mathbb{T})$, there exists $h \in H^\infty(\mathbb{T})$ such that
$\|\psi - h\|_\infty = \|H_\psi\|$. -/
theorem exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_circleHankel
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ∃ h ∈ TauCeti.hardyMultiplierAlgebra, ‖ψ - h‖ = ‖circleHankel ψ‖ := by
  obtain ⟨φ, hφ, hnorm⟩ :=
    exists_circleHankel_eq_and_norm_eq_of_intertwine (circleHankel_comp_hardyShift ψ)
  refine ⟨ψ - φ, (circleHankel_eq_iff ψ φ).mp hφ.symm, ?_⟩
  rw [sub_sub_cancel, hnorm]

/-- The set of distances $\|\psi - h\|_\infty$ ($h \in H^\infty(\mathbb{T})$) is bounded below. -/
theorem bddBelow_image_norm_sub_hardyMultiplierAlgebra
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    BddBelow ((fun h : TauCeti.hardyMultiplierAlgebra ↦
      ‖ψ - (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖) '' Set.univ) :=
  ⟨0, fun _ ⟨_, _, h_eq⟩ ↦ h_eq ▸ norm_nonneg _⟩

/-- **Nehari distance formula (`sInf` form).** For every $\psi \in L^\infty(\mathbb{T})$, the
operator norm of `circleHankel ψ` equals the $L^\infty$ distance from $\psi$ to
`TauCeti.hardyMultiplierAlgebra`. -/
theorem norm_circleHankel_eq_sInf_norm_sub (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖circleHankel ψ‖ =
      sInf ((fun h : TauCeti.hardyMultiplierAlgebra ↦
        ‖ψ - (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖) '' Set.univ) := by
  set S := (fun h : TauCeti.hardyMultiplierAlgebra ↦
    ‖ψ - (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖) '' Set.univ
  have hne : S.Nonempty := ⟨‖ψ - (0 : TauCeti.hardyMultiplierAlgebra)‖, ⟨0, mem_univ _, rfl⟩⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨h, -, rfl⟩
    have heq : circleHankel ψ = circleHankel (ψ - (h : LinfT)) := by
      rw [circleHankel_eq_iff, sub_sub_self]; exact h.2
    exact heq ▸ norm_circleHankel_le _
  · obtain ⟨h, hh_mem, hh_eq⟩ := exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_circleHankel ψ
    exact hh_eq ▸ csInf_le (bddBelow_image_norm_sub_hardyMultiplierAlgebra ψ)
      ⟨⟨h, hh_mem⟩, mem_univ _, rfl⟩

/-- **Nehari distance formula (`⨅` form).** For every $\psi \in L^\infty(\mathbb{T})$,
$\|H_\psi\| = \inf_{h \in H^\infty(\mathbb{T})} \|\psi - h\|_\infty$. -/
theorem norm_circleHankel_eq_ciInf_norm_sub (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖circleHankel ψ‖ =
      ⨅ h : TauCeti.hardyMultiplierAlgebra,
        ‖ψ - (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ := by
  rw [norm_circleHankel_eq_sInf_norm_sub, Set.image_univ, sInf_range]

/-! ### Concrete examples -/

/-- The circle Hankel operator of $e_{-1}$ has operator norm $1$. -/
theorem norm_circleHankel_fourierLp_neg_one :
    ‖circleHankel (fourierLp (T := 1) ∞ (-1))‖ = 1 := by
  refine le_antisymm ((norm_circleHankel_le _).trans <| Lp.norm_top_le_of_ae_bound zero_le_one <|
    (TauCeti.ae_norm_fourierLp_eq_one ∞ (-1)).mono fun _ ht ↦ ht.le) ?_
  have hentry :
      ⟪TauCeti.hardyBasis 0,
        circleHankel (fourierLp (T := 1) ∞ (-1)) (TauCeti.hardyBasis 0)⟫_ℂ = 1 := by
    rw [inner_hardyBasis_circleHankel_hardyBasis, TauCeti.fourierCoeff_fourierLp]; simp
  have hle := (norm_inner_le_norm (𝕜 := ℂ) (TauCeti.hardyBasis 0)
    (circleHankel (fourierLp (T := 1) ∞ (-1)) (TauCeti.hardyBasis 0))).trans
    (mul_le_mul_of_nonneg_left ((circleHankel (fourierLp (T := 1) ∞ (-1))).le_opNorm
      (TauCeti.hardyBasis 0)) (norm_nonneg _))
  rwa [hentry, norm_one, TauCeti.hardyBasis.orthonormal.1 0, one_mul, mul_one] at hle

/-- The circle Hankel operator with symbol $e_{-1}$ is nonzero. -/
theorem circleHankel_fourierLp_neg_one_ne_zero :
    circleHankel (fourierLp (T := 1) ∞ (-1)) ≠ 0 := fun h ↦ by
  have hval := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
    ⟪TauCeti.hardyBasis 0, T (TauCeti.hardyBasis 0)⟫_ℂ) h
  simp only [zero_apply, inner_zero_right, inner_hardyBasis_circleHankel_hardyBasis,
    TauCeti.fourierCoeff_fourierLp] at hval
  norm_num at hval

/-- The forward shift $S$ fails the Hankel intertwining identity: $S^2 \ne S^\dagger S$. -/
theorem hardyShift_comp_hardyShift_ne_adjoint_comp :
    TauCeti.hardyShift ∘L TauCeti.hardyShift ≠
      ContinuousLinearMap.adjoint TauCeti.hardyShift ∘L TauCeti.hardyShift := fun h ↦ by
  have hval := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
    ⟪TauCeti.hardyBasis 0, T (TauCeti.hardyBasis 0)⟫_ℂ) h
  simp only [ContinuousLinearMap.comp_apply, TauCeti.hardyShift_hardyBasis,
    ContinuousLinearMap.adjoint_inner_right] at hval
  have h02 : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 2⟫_ℂ = 0 :=
    (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 2).trans (by simp)
  have h11 : ⟪TauCeti.hardyBasis 1, TauCeti.hardyBasis 1⟫_ℂ = 1 :=
    (orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 1 1).trans (by simp)
  exact zero_ne_one (h02 ▸ h11 ▸ hval)

/-- The forward shift `TauCeti.hardyShift` is not in the range of `AddCircle.circleHankel`. -/
theorem not_exists_circleHankel_eq_hardyShift :
    ¬ ∃ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), circleHankel φ = TauCeti.hardyShift :=
  mt (exists_circleHankel_eq_iff_intertwine _).mp hardyShift_comp_hardyShift_ne_adjoint_comp

end NehariTheorem

end AddCircle
