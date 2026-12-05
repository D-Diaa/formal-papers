/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.WhitenedGramCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Explicit Whitened Frame Bost–Arakelov Slope-Loss Bounds and Ground Realizations

Abstract and Hermitian whitened-frame Bost–Arakelov evaluation slope-loss theorems at real and
complex archimedean places (eliminating diagonal Gram defect via Gram whitening from
`WhitenedGramCore`), together with concrete non-isometric ground realizations over `ℚ` and `ℚ(i)`
and drop-one-hypothesis sharpness counterexamples under standard Lean axioms.

## References
* J.-B. Bost, *Sém. Bourbaki* 795, Astérisque **237** (1996); *Publ. Math. IHÉS* **93** (2001).
* D. R. Grayson, *Comment. Math. Helv.* **59** (1984); U. Stuhler, *Arch. Math.* **27** (1976).
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013.
-/
noncomputable section
public section

open Finset IsDedekindDomain LinearMap MeasureTheory Module NumberField NumberField.InfinitePlace
open Real
open Module.Finite (of_isFullLattice)
open FiniteDimensional (completeSpace)
open Submodule (IsArakelovDegree arakelovSlope arakelovSlope_def
  arakelovSlope_le_maximalArakelovSlope maximalArakelovSlope quotientArakelovDegree
  quotientArakelovSlope quotientArakelovSlope_def finrank_quotient_add_finrank
  finrank_add_finrank_orthogonal finrank_sup_add_finrank_inf_eq one_le_finrank_iff
  orthogonal_orthogonal starProjection_apply_eq_zero_iff mem_comap comap_equiv_eq_map_symm
  equivMapOfInjective eq_of_le_of_finrank_eq add_mem_sup mem_bot)
open scoped Pointwise RealInnerProductSpace InnerProductSpace TensorProduct nonZeroDivisors
namespace PaperLib.AlgebraicGeometry.Hermitian
open HermitianMetric (mem_quotientRealSub_iff mem_quotientComplexSub_iff finrank_quotientRealSub
  finrank_quotientComplexSub orthSum_realCore_inner orthSum_complexCore_inner scale_realCore_inner
  scale_complexCore_inner)
open HermitianLattice (muHat_def muMax_def muMax_of_rank_one normMuHat_def normMuMax_def
  arakelovDeg_orthSum arakelovDeg_trivial arakelovDeg_scaleMetric arakelovHeight_def
  arakelovHeight_eq_finrank_mul_htMap arakelovSlope_subspaceDegree_top orthSum_metric
  orthSum_lattice scaleMetric_metric scaleMetric_lattice realFiberCLM_apply complexFiberCLM_apply
  opNormAt_le_of_bound opNormAt_pos_of_ne_zero)
/-! ### Section 1: Explicit Whitened Frame Bost–Arakelov Slope-Loss Bounds -/
section AbstractWhitenedBost
variable {𝕜 K W : Type*} [RCLike 𝕜] [DivisionRing K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] (degW : Submodule K W → ℝ) [IsArakelovDegree degW] {ι : Type*}
  [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)] (degV : ∀ i, Submodule K (V i) → ℝ)
  [∀ i, IsArakelovDegree (degV i)] (B : ∀ i, V i →ₗ[K] W) (h : ι → ℝ) {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] {Hsp : ι → Type*}
  [∀ i, NormedAddCommGroup (Hsp i)] [∀ i, InnerProductSpace 𝕜 (Hsp i)]
  [∀ i, FiniteDimensional 𝕜 (Hsp i)] (T : ∀ i, Hsp i →ₗ[𝕜] F)
  (Mmap : Submodule K W → Submodule 𝕜 F) (s u δ : ℝ) (hN : 0 < finrank K W)
  (hR : 0 < ∑ i : ι, (finrank K (V i) : ℝ)) (hdimF : finrank 𝕜 F = finrank K W)
  (hdimH : ∀ i, finrank 𝕜 (Hsp i) = finrank K (V i)) (hdimM : ∀ M, finrank 𝕜 (Mmap M) = finrank K M)
  (hdimQ : ∀ M i, have _ : CompleteSpace (Mmap M)ᗮ := completeSpace 𝕜 _
    finrank 𝕜 (LinearMap.range ((Mmap M)ᗮ.starProjection.toLinearMap ∘ₗ T i)) =
      finrank K (V i ⧸ ker (M.mkQ.comp (B i))))
  (hbost : ∀ i (M : Submodule K W), M < ⊤ → ker (M.mkQ.comp (B i)) < ⊤ →
    quotientArakelovSlope (degV i) (ker (M.mkQ.comp (B i))) ⊤ - h i ≤
      maximalArakelovSlope (quotientArakelovDegree degW M) ⊤)
  (hmean : s ≤ (∑ i : ι, (finrank K (V i) : ℝ) * (arakelovSlope (degV i) ⊤ - h i)) /
    (∑ i : ι, (finrank K (V i) : ℝ))) (hu : 0 ≤ u)
  (hspread : ∀ i, 0 < finrank K (V i) → maximalArakelovSlope (degV i) ⊤ - h i ≤ s + u)
  (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
include hN hR hdimF hdimH hdimM hdimQ hbost hmean hu hspread hδ0 hδ1
/-- **Abstract Whitened Frame Threshold Corank Bound** on exposed defects. -/
theorem abstract_whitened_frame_bost_threshold_corank_le (τ η : ℝ) (hτ : 0 < τ) (hη0 : 0 ≤ η)
    (hinj : ∀ i, Function.Injective (T i))
    (hδ : spanOrthComplShare T (Mmap (hnSlopeSubspace degW s τ)) ≤ δ)
    (hη : gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2) :
    (finrank K W : ℝ) - (finrank K (hnSlopeSubspace degW s τ) : ℝ) ≤
      (1 - δ)⁻¹ * (η + 4 * (u / (u + τ))) * (finrank K W : ℝ) := by
  let M := hnSlopeSubspace degW s τ
  have hQ : (∑ i : ι, (finrank K (V i ⧸ ker (M.mkQ.comp (B i))) : ℝ)) ≤
      (u / (u + τ)) * ∑ i : ι, (finrank K (V i) : ℝ) := by
    by_cases hM : M = ⊤
    · rw [sum_eq_zero fun i _ ↦ by
        have hk : ker (M.mkQ.comp (B i)) = ⊤ := eq_top_iff.mpr fun _ _ ↦ by simp [hM]
        have := finrank_quotient_add_finrank (⊤ : Submodule K (V i)); rw [finrank_top] at this
        rw [hk, show finrank K (V i ⧸ (⊤ : Submodule K (V i))) = 0 by omega, Nat.cast_zero]]
      exact mul_nonneg (div_nonneg hu (by linarith)) hR.le
    · exact (div_le_iff₀ hR).mp (markov_quotientRank_share_le degV h
        (fun i ↦ ker (M.mkQ.comp (B i))) s u τ hR hmean hu hspread hτ fun i hi ↦
          (hbost i M (lt_top_iff_ne_top.mpr hM) hi).trans
            (maximalArakelovSlope_quotient_hnSlopeSubspace_lt _ s τ (lt_top_iff_ne_top.mpr hM)).le)
  simpa only [hdimF, hdimM M] using whitened_frame_corank_le T (Mmap M) (α := u / (u + τ))
    (hdimF.symm ▸ hN) hinj hδ0 hδ1 hη0 (div_nonneg hu (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith)) hδ hη (by simp_rw [hdimQ M, hdimH]; exact hQ)

/-- **Abstract Whitened Frame Bost–Arakelov Evaluation Slope Bound** on exposed defects. -/
theorem abstract_whitened_frame_bost_slope_ge (H η : ℝ) (hH : canonicalSlopeHorizon degW s ≤ H)
    (hη0 : 0 ≤ η) (hinj : ∀ i, Function.Injective (T i))
    (hδ : ∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T (Mmap (hnSlopeSubspace degW s τ)) ≤ δ)
    (hη : gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2) :
    s - frameSlopeLoss u H δ η 0 ≤ arakelovSlope degW ⊤ := by
  have hH0 : 0 ≤ H := (le_max_left _ _).trans hH
  let g : ℝ → ℝ := fun τ ↦ (1 - δ)⁻¹ * (η + 4 * (u / (u + τ))) * (finrank K W : ℝ)
  have hint_u : IntervalIntegrable (fun τ : ℝ ↦ u / (u + τ)) volume 0 H :=
    hu.eq_or_lt.elim (fun h0 ↦ by subst h0; simp) fun hp ↦ (continuousOn_const.div
      (continuousOn_const.add continuousOn_id) fun τ hτ ↦ by
        rw [Set.uIcc_of_le hH0] at hτ; dsimp; linarith [hp, hτ.1]).intervalIntegrable
  have hmono : ∫ τ in (0 : ℝ)..H, ((finrank K W : ℝ) - (finrank K (hnSlopeSubspace degW s τ) : ℝ)) ≤
      ∫ τ in (0 : ℝ)..H, g τ := by
    rw [intervalIntegral.integral_of_le hH0, intervalIntegral.integral_of_le hH0]
    exact setIntegral_mono_on (intervalIntegrable_hnCorank degW s H).1
      (((intervalIntegrable_const.add (hint_u.const_mul 4)).const_mul (1 - δ)⁻¹).mul_const _).1
      measurableSet_Ioc fun τ hτ ↦ abstract_whitened_frame_bost_threshold_corank_le degW degV B h T
        Mmap s u δ hN hR hdimF hdimH hdimM hdimQ hbost hmean hu hspread hδ0 hδ1 τ η hτ.1 hη0 hinj
        (hδ τ hτ.1 hτ.2) hη
  have hval : ∫ τ in (0 : ℝ)..H, g τ = (finrank K W : ℝ) * frameSlopeLoss u H δ η 0 := by
    simp only [g, frameSlopeLoss_def, sqrt_zero, mul_zero, add_zero,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_u.const_mul 4),
      intervalIntegral.integral_const_mul, integral_u_div_add_eq hu hH0,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN)).mp
    ((hnLayerCake_le_integral degW s H hH).trans (hmono.trans_eq hval)); linarith

/-- **Gram-Coercive Abstract Whitened Bost–Arakelov Slope Bound** on unwhitened defects. -/
theorem abstract_whitened_frame_bost_slope_ge_of_lower_bound (H c η₀ : ℝ)
    (hH : canonicalSlopeHorizon degW s ≤ H) (hc : 0 < c) (hη₀ : 0 ≤ η₀)
    (hlow : ∀ i (x : Hsp i), c * ‖x‖ ^ 2 ≤ ‖T i x‖ ^ 2)
    (hδ : ∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T (Mmap (hnSlopeSubspace degW s τ)) ≤ δ)
    (hη₀_le : gramOffDiagDefectSq T ≤ η₀ ^ 2) :
    s - frameSlopeLoss u H δ (c⁻¹ * η₀) 0 ≤ arakelovSlope degW ⊤ :=
  abstract_whitened_frame_bost_slope_ge degW degV B h T Mmap s u δ hN hR hdimF hdimH hdimM hdimQ
    hbost hmean hu hspread hδ0 hδ1 H (c⁻¹ * η₀) hH (mul_nonneg (inv_nonneg.mpr hc.le) hη₀)
    (fun i ↦ injective_of_gram_lower_bound (T i) hc (hlow i)) hδ
    ((gramOffDiagDefectSq_whitenFrame_le T hc hlow).trans
      (mul_pow c⁻¹ η₀ 2 ▸ mul_le_mul_of_nonneg_left hη₀_le (sq_nonneg _)))
end AbstractWhitenedBost
section HermitianWhitenedBost
variable {K W : Type*} [Field K] [NumberField K] [AddCommGroup W] [Module K W]
  [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
private lemma frameSlopeLoss_scale_pos {d : ℝ} (hd : 0 < d) (u H δ η : ℝ) :
    frameSlopeLoss (d * u) (d * H) δ η 0 = d * frameSlopeLoss u H δ η 0 := by
  simp only [frameSlopeLoss_def, sqrt_zero, mul_zero, add_zero]
  by_cases hu : u = 0
  · subst hu; simp; ring
  · rw [mul_div_mul_left H u hd.ne']; ring

private lemma herm_bost_quot_transfer {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V) (F : HermitianLattice K W) (B : V →ₗ[K] W)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ v ∈ E.lattice, B v ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
    {hB : ℝ} (hh : E.arakelovHeight F B (FractionalIdeal.absNorm
        (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ hB)
    {M : Submodule K W} (_hM : M < ⊤) (hker : ker (M.mkQ.comp B) < ⊤) :
    let _ : Module.Finite K V := of_isFullLattice E.lattice
    let _ : Module.Finite K W := of_isFullLattice F.lattice
    quotientArakelovSlope E.subspaceDegree (ker (M.mkQ.comp B)) ⊤ - hB ≤
      maximalArakelovSlope (quotientArakelovDegree F.subspaceDegree M) ⊤ := by
  have _ : Module.Finite K V := of_isFullLattice E.lattice
  have _ : Module.Finite K W := of_isFullLattice F.lattice
  dsimp only; have hb := E.bost_subspaceDegree_quotient_le F B I hint ⊤ M
  rw [top_inf_eq, F.subspaceDegree_quotient_eq_quotientArakelovDegree M] at hb
  let Q : Submodule K (W ⧸ M) := ((⊤ : Submodule K V).map B).map M.mkQ
  have hQ_eq : Q = LinearMap.range (M.mkQ.comp B) := by ext; simp [Q]
  have hQ_ne : Q ≠ ⊥ := fun h0 ↦ hker.ne (eq_top_iff.mpr fun v _ ↦ by
    rw [mem_ker]; exact (mem_bot K).mp (h0 ▸ hQ_eq ▸ ⟨v, rfl⟩))
  have hrk : (finrank K Q : ℝ) = (finrank K (⊤ : Submodule K V) : ℝ) -
      (finrank K (ker (M.mkQ.comp B)) : ℝ) := by
    have := finrank_range_add_finrank_ker (M.mkQ.comp B); rw [hQ_eq, finrank_top]
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have hp : (0 : ℝ) < (finrank K Q : ℝ) := Nat.cast_pos.mpr (one_le_finrank_iff.mpr hQ_ne)
  exact (by rw [quotientArakelovSlope_def, arakelovSlope_def, ← hrk, sub_le_iff_le_add,
      div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']; nlinarith :
    quotientArakelovSlope E.subspaceDegree (ker (M.mkQ.comp B)) ⊤ - hB ≤
      arakelovSlope (quotientArakelovDegree F.subspaceDegree M) Q).trans
    (arakelovSlope_le_maximalArakelovSlope hQ_ne le_top)

omit [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] in
private lemma finrank_orthProj_fiber {𝕜 V : Type*} [RCLike 𝕜] (φ : K →+* 𝕜) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {HV FW : Type*} [NormedAddCommGroup HV]
    [InnerProductSpace 𝕜 HV] [FiniteDimensional 𝕜 HV] [NormedAddCommGroup FW]
    [InnerProductSpace 𝕜 FW] [FiniteDimensional 𝕜 FW] (eV : HV ≃ₗ[𝕜] PlaceFiber φ V)
    (T : HV →ₗ[𝕜] FW) (M : Submodule K W) (B : V →ₗ[K] W) (S : Submodule 𝕜 FW)
    (hS : ∀ x : HV, T x ∈ S ↔ placeFiberMap φ M.mkQ (placeFiberMap φ B (eV x)) = 0) :
    have _ : CompleteSpace Sᗮ := completeSpace 𝕜 _
    finrank 𝕜 (LinearMap.range (Sᗮ.starProjection.toLinearMap ∘ₗ T)) =
      finrank K (V ⧸ ker (M.mkQ.comp B)) := by
  have _ := completeSpace 𝕜 S; have _ := completeSpace 𝕜 Sᗮ; let f := M.mkQ.comp B; let Kf := ker f
  let fb := (LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap
  have hkpf : finrank 𝕜 (ker (placeFiberMap φ f)) = finrank K Kf := by
    rw [show ker (placeFiberMap φ f) = LinearMap.range (placeFiberMap φ Kf.subtype) by
        rw [← ker_placeFiberMap_mkQ φ Kf]; ext z
        rw [mem_ker, mem_ker, show f = fb.comp Kf.mkQ by ext; rfl, placeFiberMap_comp,
          LinearMap.comp_apply]
        exact ⟨fun h ↦ placeFiberMap_injective φ (show Function.Injective fb from
          (Submodule.subtype_injective _).comp f.quotKerEquivRange.injective)
          (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩,
      finrank_range_of_inj (placeFiberMap_injective φ Kf.subtype_injective), finrank_placeFiber]
  have hk : finrank 𝕜 (ker (Sᗮ.starProjection.toLinearMap ∘ₗ T)) =
      finrank K (ker (M.mkQ.comp B)) := by
    rw [show ker (Sᗮ.starProjection.toLinearMap ∘ₗ T) =
        (ker (placeFiberMap φ f)).comap eV.toLinearMap by
          ext x; rw [mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
            starProjection_apply_eq_zero_iff, orthogonal_orthogonal, hS, mem_comap, mem_ker,
            placeFiberMap_comp, LinearMap.comp_apply]; rfl,
      comap_equiv_eq_map_symm eV, (equivMapOfInjective _ eV.symm.injective _).symm.finrank_eq, hkpf]
  have := finrank_range_add_finrank_ker (Sᗮ.starProjection.toLinearMap ∘ₗ T)
  have := finrank_quotient_add_finrank (ker (M.mkQ.comp B))
  rw [hk, eV.finrank_eq, finrank_placeFiber] at *; omega
variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, Module (𝓞 K) (V i)] [∀ i, IsScalarTower (𝓞 K) K (V i)] (E : ∀ i, HermitianLattice K (V i))
  (F : HermitianLattice K W) (B : ∀ i, V i →ₗ[K] W) (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  (hint : ∀ i, ∀ v ∈ (E i).lattice,
    B i v ∈ (I i : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • F.lattice)
section HermitianMuHat
variable (h : ι → ℝ) (hh : ∀ i, (E i).arakelovHeight F (B i)
    (FractionalIdeal.absNorm (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i) (s u_cap H : ℝ)
  (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
  (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).muHat - h i)) / (∑ i : ι, ((E i).rank : ℝ)))
  (hcap : ∀ i, 0 < (E i).rank → (E i).muMax - h i ≤ u_cap) (hH : F.slopeHorizon s ≤ H)
include hint h hh hN hR hmean hcap hH
private lemma herm_whitened_bost_core {𝕜 FW : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    [NormedAddCommGroup FW] [InnerProductSpace 𝕜 FW] [FiniteDimensional 𝕜 FW] {HV : ι → Type*}
    [∀ i, NormedAddCommGroup (HV i)] [∀ i, InnerProductSpace 𝕜 (HV i)]
    [∀ i, FiniteDimensional 𝕜 (HV i)] (eF : FW ≃ₗ[𝕜] PlaceFiber φ W)
    (eV : ∀ i, HV i ≃ₗ[𝕜] PlaceFiber φ (V i)) (T : ∀ i, HV i →ₗ[𝕜] FW)
    (Mmap : Submodule K W → Submodule 𝕜 FW)
    (hM_rk : let _ : Module.Finite K W := of_isFullLattice F.lattice
      ∀ M, finrank 𝕜 (Mmap M) = finrank K M)
    (hS : ∀ M i x, T i x ∈ Mmap M ↔ placeFiberMap φ M.mkQ (placeFiberMap φ (B i) (eV i x)) = 0)
    (δ η : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (hinj : ∀ i, Function.Injective (T i))
    (hδ : ∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T (Mmap (F.hnHorizonSubspace s τ)) ≤ δ)
    (hη : gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2) :
    s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0 ≤ F.muHat := by
  have _ : Module.Finite K W := of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
  rw [← F.arakelovSlope_subspaceDegree_top]
  exact abstract_whitened_frame_bost_slope_ge F.subspaceDegree (fun i ↦ (E i).subspaceDegree) B h
    T Mmap s (slopeHorizonSpread u_cap s) δ (F.rank_def ▸ hN)
    (by simpa [HermitianLattice.rank_def] using hR) (eF.finrank_eq.trans (finrank_placeFiber _))
    (fun i ↦ (eV i).finrank_eq.trans (finrank_placeFiber _)) hM_rk
    (fun M i ↦ finrank_orthProj_fiber φ (eV i) (T i) M (B i) (Mmap M) (hS M i))
    (fun i _ hM hker ↦ herm_bost_quot_transfer (E i) F (B i) (I i) (hint i) (hh i) hM hker)
    (by simpa [HermitianLattice.rank_def, arakelovSlope_subspaceDegree_top] using hmean)
    (slopeHorizonSpread_nonneg u_cap s) (fun i hi ↦ by
      have hsp : u_cap ≤ s + slopeHorizonSpread u_cap s := by
        rw [slopeHorizonSpread_def]; linarith [le_max_right (0 : ℝ) (u_cap - s)]
      simpa [muMax_def] using (hcap i (by rwa [HermitianLattice.rank_def])).trans hsp)
    hδ0 hδ1 H η (by rwa [← F.slopeHorizon_eq_canonical s]) hη0 hinj hδ hη
section RealPlaceMuHat
variable (w : {w : InfinitePlace K // w.IsReal})
section RealPlaceDelta
variable (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
include hδ0 hδ1
section RealPlaceWhitenedHyp
variable (η : ℝ) (hη0 : 0 ≤ η)
  (hframe : let _ : Module.Finite K W := of_isFullLattice F.lattice
    let _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
    let T := fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap
    (∀ i, Function.Injective (T i)) ∧ (∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T
      (F.metric.quotientRealSub (F.hnHorizonSubspace s τ) w) ≤ δ) ∧
    gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2)
include hη0 hframe
/-- **Hermitian Whitened-Frame Bost–Arakelov Bound (Real Place)** eliminating `e = 0`. -/
theorem hermitian_whitened_frame_bost_slope_loss_of_isReal :
    s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0 ≤ F.muHat := by
  have _ : Module.Finite K W := of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
  exact herm_whitened_bost_core E F B I hint h hh s u_cap H hN hR hmean hcap hH
    (w.1.embedding_of_isReal w.2) (ArchRealFiber.linearEquiv F.metric w)
    (fun i ↦ ArchRealFiber.linearEquiv (E i).metric w) _ (F.metric.quotientRealSub · w)
    (fun M ↦ finrank_quotientRealSub F.metric M w) (fun M i x ↦ by
      rw [mem_quotientRealSub_iff, ArchRealFiber.linearEquiv_apply, ContinuousLinearMap.coe_coe,
        realFiberCLM_apply]) δ η hδ0 hδ1 hη0 hframe.1 hframe.2.1 hframe.2.2

/-- **Monotone Trade-Off Corollary (Real Place)** in `(u', H', δ', η', e')` (`0 ≤ e'`). -/
theorem hermitian_whitened_frame_bost_slope_loss_mono_tradeoff_of_isReal (u' H' δ' η' e' : ℝ)
    (hu : slopeHorizonSpread u_cap s ≤ u') (hH' : H ≤ H') (hδ : δ ≤ δ') (hδ' : δ' < 1)
    (hη : η ≤ η') (he' : 0 ≤ e') : s - frameSlopeLoss u' H' δ' η' e' ≤ F.muHat := by
  linarith [hermitian_whitened_frame_bost_slope_loss_of_isReal E F B I hint h hh s u_cap H hN hR
    hmean hcap hH w δ hδ0 hδ1 η hη0 hframe, frameSlopeLoss_mono (slopeHorizonSpread_nonneg u_cap s)
    hu ((le_max_left 0 _).trans hH) hH' hδ hδ' hη0 hη he']
end RealPlaceWhitenedHyp
/-- **Gram-Coercive Hermitian Whitened-Frame Bost Bound (Real Place)** on unwhitened defects. -/
theorem hermitian_whitened_frame_bost_slope_loss_of_isReal_of_lower_bound (c η₀ : ℝ) (hc : 0 < c)
    (hη₀ : 0 ≤ η₀)
    (hframe : let _ : Module.Finite K W := of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
      let T := fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap
      (∀ i x, c * ‖x‖ ^ 2 ≤ ‖T i x‖ ^ 2) ∧ (∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T
        (F.metric.quotientRealSub (F.hnHorizonSubspace s τ) w) ≤ δ) ∧
      gramOffDiagDefectSq T ≤ η₀ ^ 2) :
    s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ (c⁻¹ * η₀) 0 ≤ F.muHat := by
  have _ : Module.Finite K W := of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
  exact hermitian_whitened_frame_bost_slope_loss_of_isReal E F B I hint h hh s u_cap H hN hR hmean
    hcap hH w δ hδ0 hδ1 (c⁻¹ * η₀) (mul_nonneg (inv_nonneg.mpr hc.le) hη₀)
    ⟨fun i ↦ injective_of_gram_lower_bound _ hc (hframe.1 i), hframe.2.1,
      (gramOffDiagDefectSq_whitenFrame_le _ hc hframe.1).trans
        (mul_pow c⁻¹ η₀ 2 ▸ mul_le_mul_of_nonneg_left hframe.2.2 (sq_nonneg _))⟩
end RealPlaceDelta
/-- **Exact Zero-Defect Whitened Limiting Case (Real Place)**: $s \le \widehat{\mu}(F)$. -/
theorem hermitian_whitened_frame_bost_slope_loss_of_isReal_zero_defects (hu : u_cap ≤ s)
    (hframe : let _ : Module.Finite K W := of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
      let T := fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap
      (∀ i, Function.Injective (T i)) ∧ (∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T
        (F.metric.quotientRealSub (F.hnHorizonSubspace s τ) w) ≤ 0) ∧
      gramOffDiagDefectSq (whitenFrame T) ≤ 0) : s ≤ F.muHat := by
  have h1 := hermitian_whitened_frame_bost_slope_loss_of_isReal E F B I hint h hh s u_cap H hN hR
    hmean hcap hH w 0 le_rfl zero_lt_one 0 le_rfl ⟨hframe.1, hframe.2.1, by simpa using hframe.2.2⟩
  rwa [(slopeHorizonSpread_eq_zero_iff u_cap s).mpr hu, frameSlopeLoss_exact_orthonormal,
    sub_zero] at h1
end RealPlaceMuHat
section ComplexPlaceMuHat
variable (w : {w : InfinitePlace K // w.IsComplex}) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
include hδ0 hδ1
/-- **Hermitian Whitened-Frame Bost–Arakelov Bound (Complex Place)** eliminating `e = 0`. -/
theorem hermitian_whitened_frame_bost_slope_loss_of_isComplex (η : ℝ) (hη0 : 0 ≤ η)
    (hframe : let _ : Module.Finite K W := of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
      let T := fun i ↦ ((E i).complexFiberCLM F (B i) w).toLinearMap
      (∀ i, Function.Injective (T i)) ∧ (∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T
        (F.metric.quotientComplexSub (F.hnHorizonSubspace s τ) w) ≤ δ) ∧
      gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2) :
    s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0 ≤ F.muHat := by
  have _ : Module.Finite K W := of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
  exact herm_whitened_bost_core E F B I hint h hh s u_cap H hN hR hmean hcap hH w.1.embedding
    (ArchComplexFiber.linearEquiv F.metric w) (fun i ↦ ArchComplexFiber.linearEquiv (E i).metric w)
    _ (F.metric.quotientComplexSub · w) (fun M ↦ finrank_quotientComplexSub F.metric M w)
    (fun M i x ↦ by rw [mem_quotientComplexSub_iff, ArchComplexFiber.linearEquiv_apply,
      ContinuousLinearMap.coe_coe, complexFiberCLM_apply]) δ η hδ0 hδ1 hη0 hframe.1 hframe.2.1
    hframe.2.2

/-- **Gram-Coercive Hermitian Whitened-Frame Bost Bound (Complex Place)** on unwhitened defects. -/
theorem hermitian_whitened_frame_bost_slope_loss_of_isComplex_of_lower_bound (c η₀ : ℝ) (hc : 0 < c)
    (hη₀ : 0 ≤ η₀)
    (hframe : let _ : Module.Finite K W := of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
      let T := fun i ↦ ((E i).complexFiberCLM F (B i) w).toLinearMap
      (∀ i x, c * ‖x‖ ^ 2 ≤ ‖T i x‖ ^ 2) ∧ (∀ τ, 0 < τ → τ ≤ H → spanOrthComplShare T
        (F.metric.quotientComplexSub (F.hnHorizonSubspace s τ) w) ≤ δ) ∧
      gramOffDiagDefectSq T ≤ η₀ ^ 2) :
    s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ (c⁻¹ * η₀) 0 ≤ F.muHat := by
  have _ : Module.Finite K W := of_isFullLattice F.lattice
  have _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
  exact hermitian_whitened_frame_bost_slope_loss_of_isComplex E F B I hint h hh s u_cap H hN hR
    hmean hcap hH w δ hδ0 hδ1 (c⁻¹ * η₀) (mul_nonneg (inv_nonneg.mpr hc.le) hη₀)
    ⟨fun i ↦ injective_of_gram_lower_bound _ hc (hframe.1 i), hframe.2.1,
      (gramOffDiagDefectSq_whitenFrame_le _ hc hframe.1).trans
        (mul_pow c⁻¹ η₀ 2 ▸ mul_le_mul_of_nonneg_left hframe.2.2 (sq_nonneg _))⟩
end ComplexPlaceMuHat
end HermitianMuHat
include hint in
/-- **Field-Normalized Hermitian Whitened-Frame Bost–Arakelov Slope-Loss Bound (Real Place)**. -/
theorem hermitian_whitened_frame_bost_normMuHat_loss_of_isReal (h : ι → ℝ)
    (hh : ∀ i, (E i).htMap F (B i) (FractionalIdeal.absNorm
      (I i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h i) (w : {w : InfinitePlace K // w.IsReal})
    (s u_cap H δ η : ℝ) (hN : 0 < F.rank) (hR : 0 < ∑ i : ι, ((E i).rank : ℝ))
    (hmean : s ≤ (∑ i : ι, ((E i).rank : ℝ) * ((E i).normMuHat - h i)) /
      (∑ i : ι, ((E i).rank : ℝ)))
    (hcap : ∀ i, 0 < (E i).rank → (E i).normMuMax - h i ≤ u_cap) (hH : F.normSlopeHorizon s ≤ H)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η)
    (hframe : let _ : Module.Finite K W := of_isFullLattice F.lattice
      let _ (i) : Module.Finite K (V i) := of_isFullLattice (E i).lattice
      let T := fun i ↦ ((E i).realFiberCLM F (B i) w).toLinearMap
      (∀ i, Function.Injective (T i)) ∧ (∀ τ, 0 < τ → τ ≤ (finrank ℚ K : ℝ) * H →
        spanOrthComplShare T (F.metric.quotientRealSub
          (F.hnHorizonSubspace ((finrank ℚ K : ℝ) * s) τ) w) ≤ δ) ∧
      gramOffDiagDefectSq (whitenFrame T) ≤ η ^ 2) :
    s - frameSlopeLoss (slopeHorizonSpread u_cap s) H δ η 0 ≤ F.normMuHat := by
  let d : ℝ := finrank ℚ K; have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  have h1 := hermitian_whitened_frame_bost_slope_loss_of_isReal E F B I hint (fun i ↦ d * h i)
    (fun i ↦ by
      rw [arakelovHeight_eq_finrank_mul_htMap]; exact mul_le_mul_of_nonneg_left (hh i) hd.le)
    (d * s) (d * u_cap) (d * H) hN hR
    (by have hm := mul_le_mul_of_nonneg_left hmean hd.le; rw [mul_div_assoc', mul_sum] at hm
        refine hm.trans (le_of_eq (congrArg (· / _) (sum_congr rfl fun i _ ↦ ?_)))
        rw [normMuHat_def, one_div]; dsimp only [d]; have hd' : (finrank ℚ K : ℝ) ≠ 0 := hd.ne'
        field_simp [hd'])
    (fun i hi ↦ by
      have hc := mul_le_mul_of_nonneg_left (hcap i hi) hd.le; rw [normMuMax_def, one_div] at hc
      linarith [show d * (d⁻¹ * (E i).muMax - h i) = (E i).muMax - d * h i by field_simp [hd.ne']])
    (by rw [F.slopeHorizon_mul_finrank s]; exact mul_le_mul_of_nonneg_left hH hd.le)
    w δ hδ0 hδ1 η hη0 hframe
  rw [show slopeHorizonSpread (d * u_cap) (d * s) = d * slopeHorizonSpread u_cap s by
      rw [slopeHorizonSpread_def, slopeHorizonSpread_def, mul_max_of_nonneg _ _ hd.le, mul_zero,
        mul_sub],
    frameSlopeLoss_scale_pos hd, ← mul_sub] at h1
  rw [normMuHat_def, one_div, le_inv_mul_iff₀ hd]; exact h1
end HermitianWhitenedBost
/-! ### Section 2: Concrete Ground Realizations and Drop-One Sharpness Counterexamples -/
section RealizationHelpers
private lemma norm_sq_of_inner_mul {𝕜 A B : Type*} [RCLike 𝕜] [NormedAddCommGroup A]
    [InnerProductSpace 𝕜 A] [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] (T : A →ₗ[𝕜] B) (a : ℝ)
    (h : ∀ x y, inner 𝕜 (T x) (T y) = (a : 𝕜) * inner 𝕜 x y) (x : A) : ‖T x‖ ^ 2 = a * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜), h, RCLike.mul_re,
    RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

private lemma core_zero_l {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (y : F) : c.inner 0 y = 0 := by simpa using c.smul_left 0 y 0

private lemma core_zero_r {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (x : F) : c.inner x 0 = 0 := by
  have h := congrArg (starRingEnd 𝕜) (c.conj_inner_symm 0 x)
  rwa [core_zero_l, map_zero, starRingEnd_self_apply] at h

private lemma twoBlock_defects {𝕜 H F : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (T : Bool → (H →ₗ[𝕜] F)) (a₁ a₂ b : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hrH : finrank 𝕜 H = 1) (hrF : finrank 𝕜 F = 2)
    (hself : ∀ s x y, inner 𝕜 (T s x) (T s y) = ((cond s a₁ a₂ : ℝ) : 𝕜) * inner 𝕜 x y)
    (hcross : ∀ x y, inner 𝕜 (T true x) (T false y) = (b : 𝕜) * inner 𝕜 x y) :
    (∀ s x, min a₁ a₂ * ‖x‖ ^ 2 ≤ ‖T s x‖ ^ 2) ∧
      gramDiagDefect T = ((a₁ - 1) ^ 2 + (a₂ - 1) ^ 2) / 2 ∧ gramOffDiagDefectSq T = b ^ 2 ∧
      gramDiagDefect (whitenFrame T) = 0 ∧
      gramOffDiagDefectSq (whitenFrame T) = b ^ 2 / (a₁ * a₂) := by
  classical
  have hhs : ∀ r : ℝ, hsNormSq ((r : 𝕜) • (LinearMap.id : H →ₗ[𝕜] H)) = r ^ 2 := fun r ↦ by
    let eb := stdOrthonormalBasis 𝕜 H; rw [hsNormSq_eq_sum_norm_sq eb]
    simp only [LinearMap.smul_apply, id_apply, norm_smul, RCLike.norm_ofReal, eb.orthonormal.1,
      mul_one, sq_abs, sum_const, card_univ, Fintype.card_fin, hrH, one_nsmul]
  have hlow : ∀ s x, min a₁ a₂ * ‖x‖ ^ 2 ≤ ‖T s x‖ ^ 2 := fun s x ↦ by
    rw [norm_sq_of_inner_mul (T s) (cond s a₁ a₂) (hself s) x]
    exact mul_le_mul_of_nonneg_right
      (by cases s <;> [exact min_le_right _ _; exact min_le_left _ _]) (sq_nonneg _)
  have hgr : ∀ s, gramOp (T s) - LinearMap.id = ((cond s a₁ a₂ - 1 : ℝ) : 𝕜) • LinearMap.id :=
    fun s ↦ LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ by
      rw [LinearMap.sub_apply, gramOp_def, LinearMap.comp_apply, id_apply, inner_sub_right,
        adjoint_inner_right, hself, LinearMap.smul_apply, id_apply, inner_smul_right,
        RCLike.ofReal_sub, RCLike.ofReal_one, sub_mul, one_mul]
  have htf : (T true).adjoint ∘ₗ T false = (b : 𝕜) • LinearMap.id := LinearMap.ext fun y ↦
    ext_inner_left 𝕜 fun x ↦ by
      rw [LinearMap.comp_apply, adjoint_inner_right, LinearMap.smul_apply, id_apply,
        inner_smul_right, hcross]
  have hinv : ∀ s (hs : 0 < cond s a₁ a₂),
      gramInvSqrt (T s) = (((sqrt (cond s a₁ a₂))⁻¹ : ℝ) : 𝕜) • LinearMap.id :=
    fun s hs ↦ gramInvSqrt_of_gramOp_eq_smul (T s) hs (hself s)
  have hwtf : (whitenFrame T true).adjoint ∘ₗ whitenFrame T false =
      ((b / (sqrt a₁ * sqrt a₂) : ℝ) : 𝕜) • LinearMap.id := by
    rw [whitenFrame_def, whitenFrame_def, whitenMap_def, whitenMap_def, adjoint_comp,
      gramInvSqrt_adjoint,
      hinv true ha₁, hinv false ha₂]; refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun htf ((((sqrt a₂)⁻¹ : ℝ) : 𝕜) • x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, id_apply, Bool.cond_true,
      Bool.cond_false] at hx ⊢
    rw [hx, smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]; congr 2
    field_simp [(sqrt_pos.mpr ha₁).ne', (sqrt_pos.mpr ha₂).ne']
  have hoff : ∀ U : Bool → (H →ₗ[𝕜] F), gramOffDiagDefectSq U = hsNormSq ((U true).adjoint ∘ₗ
      U false) := fun U ↦ by
    rw [gramOffDiagDefectSq_eq_sum, Fintype.sum_bool,
      sum_eq_single false (fun j _ h ↦ absurd (by cases j <;> simp_all) h) (by simp),
      sum_eq_single true (fun j _ h ↦ absurd (by cases j <;> simp_all) h) (by simp),
      show hsNormSq ((U false).adjoint ∘ₗ U true) = hsNormSq ((U true).adjoint ∘ₗ U false) by
        rw [← hsNormSq_adjoint, adjoint_comp, adjoint_adjoint], hrF]; ring
  exact ⟨hlow, by rw [gramDiagDefect_def, Fintype.sum_bool, hgr true, hgr false, Bool.cond_true,
      Bool.cond_false, hhs, hhs, hrF]; norm_num, by rw [hoff, htf, hhs],
    gramDiagDefect_whitenFrame_of_injective T fun s ↦
      injective_of_gram_lower_bound (T s) (lt_min ha₁ ha₂) (hlow s),
    by rw [hoff, hwtf, hhs, div_pow, mul_pow, sq_sqrt ha₁.le, sq_sqrt ha₂.le]⟩

private abbrev sF (K : Type*) [Field K] [NumberField K] :=
  (HermitianLattice.trivial K).orthSum (HermitianLattice.trivial K)

private abbrev sE (K : Type*) [Field K] [NumberField K] : HermitianLattice K K :=
  (HermitianLattice.trivial K).scaleMetric (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)

private abbrev sB (K : Type*) [Field K] (b : Bool) : K →ₗ[K] K × K :=
  cond b (inl K K K) (inr K K K)
section NumberFieldHelpers
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K] in
private lemma mem_one_smul_lat {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (L : Submodule (𝓞 K) V) {x : V} (hx : x ∈ L) :
    x ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • L := by
  rw [Units.val_one]; simpa only [one_smul] using Submodule.smul_mem_smul
    ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨1, map_one (algebraMap (𝓞 K) K)⟩) hx

private lemma arakelovHeight_one_le_of_inner {V W : Type*} [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (E : HermitianLattice K V) (F : HermitianLattice K W) (B : V →ₗ[K] W)
    (hB : B ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ u x y, inner ℝ (E.realFiberCLM F B u x) (E.realFiberCLM F B u y) = c ^ 2 * inner ℝ x y)
    (hC : ∀ u x y, inner ℂ (E.complexFiberCLM F B u x) (E.complexFiberCLM F B u y) =
      ((c ^ 2 : ℝ) : ℂ) * inner ℂ x y) : E.arakelovHeight F B (FractionalIdeal.absNorm
      ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
      (finrank ℚ K : ℝ) * log c := by
  rw [arakelovHeight_def, Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, log_one,
    sub_zero]
  have hsm : (∑ u : InfinitePlace K, (u.mult : ℝ)) = (finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  have hn := opNormAt_le_of_bound E F B (c := fun _ ↦ c) (fun _ ↦ hc)
    (fun u x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp (by
      rw [mul_pow]; exact (norm_sq_of_inner_mul (E.realFiberCLM F B u).toLinearMap _ (hR u) x).le))
    (fun u x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp (by
      rw [mul_pow]
      exact (norm_sq_of_inner_mul (E.complexFiberCLM F B u).toLinearMap _ (hC u) x).le))
  exact (sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
    (log_le_log (opNormAt_pos_of_ne_zero E F hB u) (hn u)) (Nat.cast_nonneg _)).trans_eq
    (by rw [← sum_mul, hsm])

private lemma pfp_inl {V₁ V₂ 𝕜 : Type*} [RCLike 𝕜] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (φ : K →+* 𝕜) (z : PlaceFiber φ V₁) :
    placeFiberProd φ (placeFiberMap φ (inl K V₁ V₂) z) = (z, 0) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [placeFiberMap_tmul, placeFiberProd_tmul] | add _ _ ha hb => simp [ha, hb]

private lemma pfp_inr {V₁ V₂ 𝕜 : Type*} [RCLike 𝕜] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (φ : K →+* 𝕜) (z : PlaceFiber φ V₂) :
    placeFiberProd φ (placeFiberMap φ (inr K V₁ V₂) z) = (0, z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [placeFiberMap_tmul, placeFiberProd_tmul] | add _ _ ha hb => simp [ha, hb]

private lemma scaled_rankTwo_inner_real (w : {w : InfinitePlace K // w.IsReal}) :
    let T := fun b ↦ ((sE K).realFiberCLM (sF K) (sB K b) w).toLinearMap
    (∀ b x y, inner ℝ (T b x) (T b y) = cond b (4 : ℝ) 4 * inner ℝ x y) ∧
      (∀ x y, inner ℝ (T true x) (T false y) = (0 : ℝ) * inner ℝ x y) ∧
      (⨆ b : Bool, LinearMap.range (T b)) = ⊤ := by
  intro T
  have hst : ∀ s t x y, inner ℝ (T s x) (T t y) =
      cond s (cond t (4 : ℝ) 0) (cond t 0 4) * inner ℝ x y := fun s t ⟨x⟩ ⟨y⟩ ↦ by
    cases s <;> cases t <;> {
      dsimp only [T, sE, sF, sB, Bool.cond_true, Bool.cond_false]
      simp only [ContinuousLinearMap.coe_coe, realFiberCLM_apply, zero_mul]
      rw [ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner]
      first
        | (rw [ArchRealFiber.inner_of_eq, scaleMetric_metric, scale_realCore_inner, pfp_inr,
            pfp_inr, core_zero_l, zero_add]; ring)
        | (rw [ArchRealFiber.inner_of_eq, scaleMetric_metric, scale_realCore_inner, pfp_inl,
            pfp_inl, core_zero_l, add_zero]; ring)
        | rw [pfp_inl, pfp_inr, core_zero_r, core_zero_l, add_zero] }
  refine ⟨fun b x y ↦ by cases b <;> exact hst _ _ x y, hst true false, by
    rw [iSup_bool_eq]; refine eq_top_iff.mpr fun ⟨z⟩ _ ↦ ?_
    rw [show (ArchRealFiber.of z : ArchRealFiber (sF K).metric w) =
      T true ⟨(placeFiberProd _ z).1⟩ + T false ⟨(placeFiberProd _ z).2⟩ from
        ArchRealFiber.ext ((placeFiberProd _).injective (by
          change _ = placeFiberProd _ ((T true _).val + (T false _).val)
          simp [T, sB, realFiberCLM_apply, map_add, pfp_inl, pfp_inr]))]
    exact add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩⟩

private lemma scaled_rankTwo_inner_complex (w : {w : InfinitePlace K // w.IsComplex}) :
    let T := fun b ↦ ((sE K).complexFiberCLM (sF K) (sB K b) w).toLinearMap
    (∀ b x y, inner ℂ (T b x) (T b y) = ((cond b (4 : ℝ) 4 : ℝ) : ℂ) * inner ℂ x y) ∧
      (∀ x y, inner ℂ (T true x) (T false y) = ((0 : ℝ) : ℂ) * inner ℂ x y) ∧
      (⨆ b : Bool, LinearMap.range (T b)) = ⊤ := by
  intro T
  have hst : ∀ s t x y, inner ℂ (T s x) (T t y) =
      ((cond s (cond t (4 : ℝ) 0) (cond t 0 4) : ℝ) : ℂ) * inner ℂ x y := fun s t ⟨x⟩ ⟨y⟩ ↦ by
    cases s <;> cases t <;> {
      dsimp only [T, sE, sF, sB, Bool.cond_true, Bool.cond_false]
      simp only [ContinuousLinearMap.coe_coe, complexFiberCLM_apply, Complex.ofReal_zero, zero_mul]
      rw [ArchComplexFiber.inner_of_eq, orthSum_metric, orthSum_complexCore_inner]
      first
        | (rw [ArchComplexFiber.inner_of_eq, scaleMetric_metric, scale_complexCore_inner, pfp_inr,
            pfp_inr, core_zero_l, zero_add]; push_cast; ring)
        | (rw [ArchComplexFiber.inner_of_eq, scaleMetric_metric, scale_complexCore_inner, pfp_inl,
            pfp_inl, core_zero_l, add_zero]; push_cast; ring)
        | rw [pfp_inl, pfp_inr, core_zero_r, core_zero_l, add_zero] }
  refine ⟨fun b x y ↦ by cases b <;> exact hst _ _ x y, hst true false, by
    rw [iSup_bool_eq]; refine eq_top_iff.mpr fun ⟨z⟩ _ ↦ ?_
    rw [show (ArchComplexFiber.of z : ArchComplexFiber (sF K).metric w) =
      T true ⟨(placeFiberProd _ z).1⟩ + T false ⟨(placeFiberProd _ z).2⟩ from
        ArchComplexFiber.ext ((placeFiberProd _).injective (by
          change _ = placeFiberProd _ ((T true _).val + (T false _).val)
          simp [T, sB, complexFiberCLM_apply, map_add, pfp_inl, pfp_inr]))]
    exact add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩⟩

private lemma scaled_rankTwo_bost_hyp :
    let h : Bool → ℝ := fun _ ↦ (finrank ℚ K : ℝ) * log 2
    (∀ b, ∀ v ∈ (sE K).lattice, sB K b v ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • (sF K).lattice) ∧
      (∀ b, (sE K).arakelovHeight (sF K) (sB K b) (FractionalIdeal.absNorm
        ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ h b) ∧
      0 < (sF K).rank ∧ 0 < ∑ _b : Bool, ((sE K).rank : ℝ) ∧
      (0 : ℝ) ≤ (∑ b : Bool, ((sE K).rank : ℝ) * ((sE K).muHat - h b)) /
        (∑ _b : Bool, ((sE K).rank : ℝ)) ∧ (∀ b, 0 < (sE K).rank → (sE K).muMax - h b ≤ 0) := by
  intro h; have hrkE : (sE K).rank = 1 := by rw [HermitianLattice.rank_def, finrank_self]
  have hsm : (∑ u : InfinitePlace K, (u.mult : ℝ)) = (finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  have hdegE : (sE K).arakelovDeg = (finrank ℚ K : ℝ) * log 2 := by
    dsimp only [sE]; rw [arakelovDeg_scaleMetric, arakelovDeg_trivial,
      show (HermitianLattice.trivial K).rank = 1 by rw [HermitianLattice.rank_def, finrank_self],
      Nat.cast_one, one_mul, ← sum_mul, hsm]; simp [one_div, log_inv]
  have hmuE : (sE K).muHat = (finrank ℚ K : ℝ) * log 2 ∧ (sE K).muMax = (finrank ℚ K : ℝ) * log 2 :=
    ⟨by rw [muHat_def, hdegE, hrkE, Nat.cast_one, div_one], by rw [muMax_of_rank_one _ hrkE, hdegE]⟩
  have h4 : ∀ b, ((2 : ℝ) ^ 2 : ℝ) = cond b 4 4 := fun b ↦ by cases b <;> norm_num
  refine ⟨fun b v hv ↦ mem_one_smul_lat _ (by cases b <;>
      simpa [sE, sB, sF, scaleMetric_lattice, orthSum_lattice] using hv),
    fun b ↦ arakelovHeight_one_le_of_inner (sE K) (sF K) (sB K b)
      (fun h0 ↦ by have := LinearMap.congr_fun h0 (1 : K); cases b <;> simp [sB] at this)
      (c := 2) (by norm_num) (fun u x y ↦ by rw [h4 b]; exact (scaled_rankTwo_inner_real u).1 b x y)
      (fun u x y ↦ by rw [h4 b]; exact (scaled_rankTwo_inner_complex u).1 b x y),
    by rw [(sF K).rank_def, finrank_prod, finrank_self]; norm_num,
    by simp only [Fintype.sum_bool, hrkE]; norm_num,
    by simp only [Fintype.sum_bool, hrkE, hmuE.1, h]; norm_num,
    fun _ _ ↦ by simp only [hmuE.2, h, sub_self, le_rfl]⟩

private lemma sF_finish (h0 : 0 ≤ (sF K).muHat) :
    (sF K).rank = 2 ∧ (sF K).muHat = 0 ∧ (sF K).normMuHat = 0 ∧
      0 - frameSlopeLoss (slopeHorizonSpread 0 0) ((sF K).slopeHorizon 0) 0 0 0 = (sF K).muHat := by
  have hmu : (sF K).muHat = 0 := le_antisymm
    (by rw [muHat_def, arakelovDeg_orthSum, arakelovDeg_trivial, add_zero, zero_div]) h0
  exact ⟨by rw [(sF K).rank_def, finrank_prod, finrank_self], hmu,
    by rw [normMuHat_def, hmu, mul_zero],
    by rw [hmu, (slopeHorizonSpread_eq_zero_iff 0 0).mpr le_rfl,
      frameSlopeLoss_exact_orthonormal, sub_zero]⟩
end NumberFieldHelpers
end RealizationHelpers
/-- **(Realization 1 — Non-Isometric Rank-2 Scaled Frame over `ℚ`)**: `r = 1/2` (`e = 9 → 0`). -/
theorem whitened_scaled_rankTwo_rat_tight (w : InfinitePlace ℚ) :
    let E0 := HermitianLattice.trivial ℚ; let F := E0.orthSum E0
    let E : Bool → HermitianLattice ℚ ℚ :=
      fun _ ↦ E0.scaleMetric (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    let B : Bool → (ℚ →ₗ[ℚ] ℚ × ℚ) := fun b ↦ cond b (inl ℚ ℚ ℚ) (inr ℚ ℚ ℚ)
    let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
    let T : ∀ b : Bool, ArchRealFiber (E b).metric wR →ₗ[ℝ] ArchRealFiber F.metric wR :=
      fun b ↦ ((E b).realFiberCLM F (B b) wR).toLinearMap
    F.rank = 2 ∧ F.muHat = 0 ∧ F.normMuHat = 0 ∧ gramDiagDefect T = 9 ∧
      gramDiagDefect (whitenFrame T) = 0 ∧ gramOffDiagDefectSq (whitenFrame T) = 0 ∧
      (∀ M, spanOrthComplShare (whitenFrame T) M = 0) ∧
      0 - frameSlopeLoss (slopeHorizonSpread 0 0) (F.slopeHorizon 0) 0 0 0 = F.muHat := by
  intro E0 F E B wR T; obtain ⟨hself, horth, hspan⟩ := scaled_rankTwo_inner_real wR
  obtain ⟨hlow, hd, ho, hdw, how⟩ := twoBlock_defects T 4 4 0 (by norm_num) (by norm_num)
    (by rw [(ArchRealFiber.linearEquiv (sE ℚ).metric wR).finrank_eq, finrank_placeFiber,
      finrank_self])
    (by rw [(ArchRealFiber.linearEquiv F.metric wR).finrank_eq, finrank_placeFiber, finrank_prod,
      finrank_self]) hself horth
  obtain ⟨hint, hh, hN, hR, hmean, hcap⟩ := scaled_rankTwo_bost_hyp (K := ℚ)
  have htight := hermitian_whitened_frame_bost_slope_loss_of_isReal_of_lower_bound E F B
    (fun _ ↦ 1) hint _ hh 0 0 (F.slopeHorizon 0) hN hR hmean hcap le_rfl wR 0 le_rfl zero_lt_one
    4 0 (by norm_num) le_rfl ⟨by simpa only [min_self] using hlow,
      fun _ _ _ ↦ (spanOrthComplShare_eq_zero_of_span_eq_top T hspan _).le, by simpa using ho.le⟩
  rw [mul_zero, (slopeHorizonSpread_eq_zero_iff 0 0).mpr le_rfl, frameSlopeLoss_exact_orthonormal,
    sub_zero] at htight
  obtain ⟨r, m, n, eq0⟩ := sF_finish htight
  exact ⟨r, m, n, by rw [hd]; norm_num, hdw, by rw [how]; norm_num,
    fun M ↦ by rw [spanOrthComplShare_whitenFrame,
      spanOrthComplShare_eq_zero_of_span_eq_top T hspan], eq0⟩

/-- **(Realization 2 — Non-Isometric Rank-2 Scaled Frame over `ℚ(i)`)**: `r = 1/2` (`e = 9 → 0`). -/
theorem whitened_scaled_rankTwo_gaussian_tight
    (w : {w : InfinitePlace (CyclotomicField 4 ℚ) // w.IsComplex}) :
    let K := CyclotomicField 4 ℚ; let E0 := HermitianLattice.trivial K; let F := E0.orthSum E0
    let E : Bool → HermitianLattice K K :=
      fun _ ↦ E0.scaleMetric (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    let B : Bool → (K →ₗ[K] K × K) := fun b ↦ cond b (inl K K K) (inr K K K)
    let T : ∀ b : Bool, ArchComplexFiber (E b).metric w →ₗ[ℂ] ArchComplexFiber F.metric w :=
      fun b ↦ ((E b).complexFiberCLM F (B b) w).toLinearMap
    F.rank = 2 ∧ F.muHat = 0 ∧ F.normMuHat = 0 ∧ gramDiagDefect T = 9 ∧
      gramDiagDefect (whitenFrame T) = 0 ∧ gramOffDiagDefectSq (whitenFrame T) = 0 ∧
      (∀ M, spanOrthComplShare (whitenFrame T) M = 0) ∧
      0 - frameSlopeLoss (slopeHorizonSpread 0 0) (F.slopeHorizon 0) 0 0 0 = F.muHat := by
  intro K E0 F E B T; obtain ⟨hself, horth, hspan⟩ := scaled_rankTwo_inner_complex w
  obtain ⟨hlow, hd, ho, hdw, how⟩ := twoBlock_defects T 4 4 0 (by norm_num) (by norm_num)
    (by rw [(ArchComplexFiber.linearEquiv (sE K).metric w).finrank_eq, finrank_placeFiber,
      finrank_self])
    (by rw [(ArchComplexFiber.linearEquiv F.metric w).finrank_eq, finrank_placeFiber, finrank_prod,
      finrank_self]) hself horth
  obtain ⟨hint, hh, hN, hR, hmean, hcap⟩ := scaled_rankTwo_bost_hyp (K := K)
  have htight := hermitian_whitened_frame_bost_slope_loss_of_isComplex_of_lower_bound E F B
    (fun _ ↦ 1) hint _ hh 0 0 (F.slopeHorizon 0) hN hR hmean hcap le_rfl w 0 le_rfl zero_lt_one
    4 0 (by norm_num) le_rfl ⟨by simpa only [min_self] using hlow,
      fun _ _ _ ↦ (spanOrthComplShare_eq_zero_of_span_eq_top T hspan _).le, by simpa using ho.le⟩
  rw [mul_zero, (slopeHorizonSpread_eq_zero_iff 0 0).mpr le_rfl, frameSlopeLoss_exact_orthonormal,
    sub_zero] at htight
  obtain ⟨r, m, n, eq0⟩ := sF_finish htight
  exact ⟨r, m, n, by rw [hd]; norm_num, hdw, by rw [how]; norm_num,
    fun M ↦ by rw [spanOrthComplShare_whitenFrame,
      spanOrthComplShare_eq_zero_of_span_eq_top T hspan], eq0⟩

/-- **(Realization 3 — Non-Orthogonal `SL₂(ℤ)` Shear Frame over `ℚ`)**: `(1,0), (1,1)`. -/
theorem whitened_perturbed_rankTwo_realization (w : InfinitePlace ℚ) :
    let E0 := HermitianLattice.trivial ℚ; let F := E0.orthSum E0
    let E : Bool → HermitianLattice ℚ ℚ := fun _ ↦ E0
    let B : Bool → (ℚ →ₗ[ℚ] ℚ × ℚ) := fun s ↦ cond s (inl ℚ ℚ ℚ) (inl ℚ ℚ ℚ + inr ℚ ℚ ℚ)
    let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
    let T : ∀ s : Bool, ArchRealFiber (E s).metric wR →ₗ[ℝ] ArchRealFiber F.metric wR :=
      fun s ↦ ((E s).realFiberCLM F (B s) wR).toLinearMap
    let s₀ : ℝ := -log (sqrt 2) / 2
    (∀ s x, (1 : ℝ) * ‖x‖ ^ 2 ≤ ‖T s x‖ ^ 2) ∧ gramDiagDefect T = 1 / 2 ∧
      gramOffDiagDefectSq T = 1 ∧ gramDiagDefect (whitenFrame T) = 0 ∧
      gramOffDiagDefectSq (whitenFrame T) = 1 / 2 ∧
      (∀ M, spanOrthComplShare (whitenFrame T) M = 0) ∧
      s₀ - frameSlopeLoss (slopeHorizonSpread 0 s₀) (F.slopeHorizon s₀) 0 (1⁻¹ * 1) 0 ≤
        F.muHat := by
  intro E0 F E B wR T s₀
  have hadd : ∀ (u : {u : InfinitePlace ℚ // u.IsReal}) (f g : ℚ →ₗ[ℚ] ℚ × ℚ) z,
      placeFiberMap (u.1.embedding_of_isReal u.2) (f + g) z = placeFiberMap _ f z +
        placeFiberMap _ g z := fun u f g z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [placeFiberMap_tmul, TensorProduct.tmul_add]
    | add _ _ ha hb => simp [map_add, ha, hb]; abel
  have hin : ∀ (u : {u : InfinitePlace ℚ // u.IsReal}) s t x y,
      inner ℝ ((E s).realFiberCLM F (B s) u x) ((E t).realFiberCLM F (B t) u y) =
        cond s (1 : ℝ) (cond t 1 2) * inner ℝ x y := fun u s t ⟨x⟩ ⟨y⟩ ↦ by
    have hE0 := fun a b ↦ (ArchRealFiber.inner_of_eq E0.metric u a b).symm
    cases s <;> cases t <;> {
      dsimp only [E, B, F, Bool.cond_true, Bool.cond_false]; simp only [realFiberCLM_apply]
      rw [ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner]
      simp only [hadd, map_add, pfp_inl, pfp_inr, Prod.fst_add, Prod.snd_add, add_zero, zero_add,
        core_zero_l, core_zero_r, ← hE0]; ring }
  obtain ⟨hlow, hd, ho, hdw, how⟩ := twoBlock_defects T 1 2 1 (by norm_num) (by norm_num)
    (by rw [(ArchRealFiber.linearEquiv E0.metric wR).finrank_eq, finrank_placeFiber, finrank_self])
    (by rw [(ArchRealFiber.linearEquiv F.metric wR).finrank_eq, finrank_placeFiber, finrank_prod,
      finrank_self])
    (fun s x y ↦ (hin wR s s x y).trans (by cases s <;> rfl))
    (fun x y ↦ hin wR true false x y)
  have hlow1 : ∀ s x, (1 : ℝ) * ‖x‖ ^ 2 ≤ ‖T s x‖ ^ 2 := fun s x ↦ by
    simpa only [show min (1 : ℝ) 2 = 1 by norm_num] using hlow s x
  have hspan : (⨆ s : Bool, LinearMap.range (T s)) = ⊤ := by
    rw [iSup_bool_eq]; refine eq_top_iff.mpr fun ⟨z⟩ _ ↦ ?_
    let p := placeFiberProd (wR.1.embedding_of_isReal wR.2) z
    rw [show (ArchRealFiber.of z : ArchRealFiber F.metric wR) =
      T true ⟨p.1 - p.2⟩ + T false ⟨p.2⟩ from ArchRealFiber.ext ((placeFiberProd _).injective (by
        change p = placeFiberProd _ ((T true _).val + (T false _).val)
        simp [T, E, B, realFiberCLM_apply, hadd, map_add, pfp_inl, pfp_inr]))]
    exact add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  let h : Bool → ℝ := fun s ↦ cond s 0 (log (sqrt 2))
  have hh : ∀ s, (E s).arakelovHeight F (B s) (FractionalIdeal.absNorm
      ((1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : ℝ) ≤ h s := fun s ↦ by
    have hc : 0 ≤ cond s (1 : ℝ) (sqrt 2) := by
      cases s <;> simp only [Bool.cond_true, Bool.cond_false] <;> positivity
    have h1 := arakelovHeight_one_le_of_inner (E s) F (B s)
      (fun h0 ↦ by have := LinearMap.congr_fun h0 (1 : ℚ); cases s <;> simp [B] at this) hc
      (fun u x y ↦ by rw [hin u s s x y]; cases s <;> simp [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
      (fun u _ _ ↦ absurd u.2 (not_isComplex_iff_isReal.mpr (rat_infinitePlace_isReal u.1)))
    rw [finrank_self, Nat.cast_one, one_mul] at h1; cases s <;> simpa [h] using h1
  have hrkE : ∀ s, (E s).rank = 1 := fun _ ↦ by rw [HermitianLattice.rank_def, finrank_self]
  have hbost := hermitian_whitened_frame_bost_slope_loss_of_isReal_of_lower_bound E F B (fun _ ↦ 1)
    (fun s v hv ↦ mem_one_smul_lat _ (by cases s <;> simpa [F, B, orthSum_lattice] using hv)) h hh
    s₀ 0 (F.slopeHorizon s₀) (by rw [F.rank_def, finrank_prod, finrank_self]; norm_num)
    (by simp [hrkE]) (by simp [E, E0, HermitianLattice.rank_def, finrank_self, muHat_def,
      arakelovDeg_trivial, h, s₀]) (fun s _ ↦ by
      rw [muMax_of_rank_one _ (hrkE s), show (E s).arakelovDeg = 0 from arakelovDeg_trivial ℚ]
      cases s <;> simp [h, log_nonneg (le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2))])
    le_rfl wR 0 le_rfl zero_lt_one 1 1 zero_lt_one zero_le_one
    ⟨hlow1, fun _ _ _ ↦ (spanOrthComplShare_eq_zero_of_span_eq_top T hspan _).le,
      by simpa using ho.le⟩
  exact ⟨hlow1, by rw [hd]; norm_num, by rw [ho]; norm_num, hdw, by rw [how]; norm_num,
    fun M ↦ by rw [spanOrthComplShare_whitenFrame,
      spanOrthComplShare_eq_zero_of_span_eq_top T hspan], hbost⟩

/-- **(Drop-One Sharpness 1 — Gram Positive-Definiteness Cannot Be Dropped)**. -/
theorem drop_gramPosDef_whitened_sharpness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let B : (Fin 17 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
    let degW : Submodule (ZMod 2) (ZMod 2) → ℝ := fun _ ↦ 0
    let degV : Submodule (ZMod 2) (Fin 17 → ZMod 2) → ℝ :=
      fun S ↦ (finrank (ZMod 2) (S ⊓ ker B : Submodule (ZMod 2) (Fin 17 → ZMod 2)) : ℝ)
    let T : Unit → (EuclideanSpace ℝ (Fin 17) →ₗ[ℝ] ℝ) :=
      fun _ ↦ (LinearMap.proj (0 : Fin 17)).comp (WithLp.linearEquiv 2 ℝ (Fin 17 → ℝ)).toLinearMap
    let s : ℝ := 16 / 17; let u : ℝ := 1 / 17; let H : ℝ := 16 / 17
    IsArakelovDegree degW ∧ IsArakelovDegree degV ∧ arakelovSlope degW ⊤ = 0 ∧
      arakelovSlope degV ⊤ = s ∧ ker (T ()) ≠ ⊥ ∧ gramDiagDefect (whitenFrame T) = 16 ∧
      gramOffDiagDefectSq T = 0 ∧ (∀ M, spanOrthComplShare T M = 0) ∧
      arakelovSlope degW ⊤ < s - frameSlopeLoss u H 0 0 0 := by
  intro _ B degW degV T s u H
  have hkerB : finrank (ZMod 2) (ker B) = 16 := by
    have h1 := finrank_range_add_finrank_ker B
    rw [range_eq_top.mpr (fun q ↦ ⟨fun _ ↦ q, rfl⟩), finrank_top, finrank_self,
      Module.finrank_fin_fun] at h1; omega
  have hT_surj : Function.Surjective (T ()) :=
    fun r ↦ ⟨(WithLp.equiv 2 (Fin 17 → ℝ)).symm (fun _ ↦ r), rfl⟩
  have hkerT : finrank ℝ (ker (T ())) = 16 := by
    have h1 := finrank_range_add_finrank_ker (T ())
    rw [range_eq_top.mpr hT_surj, finrank_top, finrank_self, finrank_euclideanSpace_fin] at h1
    omega
  have hlog17 : log 17 < 4 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have hp := pow_le_pow_left₀ (by norm_num) (by linarith : (5 / 2 : ℝ) ≤ exp 1) 4
    rw [← exp_nat_mul] at hp
    exact (log_lt_iff_lt_exp (by norm_num)).mpr (by norm_num at hp; linarith)
  refine ⟨⟨rfl, fun _ _ ↦ by norm_num [degW], fun _ ↦ Set.toFinite _⟩,
    ⟨by simp [degV], fun U₁ U₂ ↦ by
      have h1 := Submodule.finrank_mono (sup_le (inf_le_inf_right (ker B) le_sup_left)
        (inf_le_inf_right (ker B) le_sup_right) :
        (U₁ ⊓ ker B) ⊔ (U₂ ⊓ ker B) ≤ (U₁ ⊔ U₂) ⊓ ker B)
      have h2 := finrank_sup_add_finrank_inf_eq (U₁ ⊓ ker B) (U₂ ⊓ ker B)
      rw [show (U₁ ⊓ ker B) ⊓ (U₂ ⊓ ker B) = (U₁ ⊓ U₂) ⊓ ker B by
        ext; simp [and_assoc, and_left_comm]] at h2
      dsimp only [degV]; exact_mod_cast (by omega : _), fun _ ↦ Set.toFinite _⟩,
    by simp [arakelovSlope_def, degW],
    by rw [arakelovSlope_def]; dsimp only [degV, s]; rw [top_inf_eq, hkerB, finrank_top,
        Module.finrank_fin_fun]; norm_num,
    one_le_finrank_iff.mp (by omega), by simp [gramDiagDefect_whitenFrame_eq_ker, hkerT],
    by simp [gramOffDiagDefectSq_eq_sum],
    spanOrthComplShare_eq_zero_of_span_eq_top T (by rw [iSup_unique, range_eq_top.mpr hT_surj]), ?_⟩
  rw [show arakelovSlope degW ⊤ = 0 by simp [arakelovSlope_def, degW], frameSlopeLoss_zero_defects,
    show 1 + H / u = 17 by norm_num [H, u]]; dsimp only [s, u]; linarith

/-- **(Drop-One Sharpness 2 — `δ < 1` Cannot Be Dropped Even After Whitening)** over `ℚ`. -/
theorem drop_orthComplShare_whitened_sharpness_rat (w : InfinitePlace ℚ) (B : ℝ) :
    ∃ (r₂ : ℝ) (hr₂ : 0 < r₂),
      let E0 := HermitianLattice.trivial ℚ; let B0 : ℚ →ₗ[ℚ] ℚ × ℚ := inl ℚ ℚ ℚ
      let F := E0.orthSum (E0.scaleMetric (fun _ ↦ r₂) (fun _ ↦ hr₂))
      let wR : {w : InfinitePlace ℚ // w.IsReal} := ⟨w, rat_infinitePlace_isReal w⟩
      let T : Unit → (ArchRealFiber E0.metric wR →ₗ[ℝ] ArchRealFiber F.metric wR) :=
        fun _ ↦ (E0.realFiberCLM F B0 wR).toLinearMap
      (∀ x, (1 : ℝ) * ‖x‖ ^ 2 ≤ ‖T () x‖ ^ 2) ∧ gramDiagDefect (whitenFrame T) = 0 ∧
        gramOffDiagDefectSq (whitenFrame T) = 0 ∧ spanOrthComplShare (whitenFrame T)
          (F.metric.quotientRealSub (LinearMap.range (inl ℚ ℚ ℚ)) wR) = 1 ∧ F.muHat < B := by
  obtain ⟨r₂, hr₂, _, _, _, _, hmu⟩ := drop_spanning_sharpness_rat w B
  refine ⟨r₂, hr₂, ?_⟩; intro E0 B0 F wR T
  have hlow : ∀ x : ArchRealFiber E0.metric wR, (1 : ℝ) * ‖x‖ ^ 2 ≤ ‖T () x‖ ^ 2 := fun ⟨xv⟩ ↦ by
    rw [one_mul, norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
      RCLike.re_to_real, show T () ⟨xv⟩ = E0.realFiberCLM F B0 wR ⟨xv⟩ from rfl, realFiberCLM_apply,
      ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq, orthSum_metric, orthSum_realCore_inner,
      pfp_inl, core_zero_l, add_zero]
  have hinj : Function.Injective (T ()) := injective_of_gram_lower_bound (T ()) zero_lt_one hlow
  let Msub := F.metric.quotientRealSub (LinearMap.range (inl ℚ ℚ ℚ)) wR
  have hU_eq : (⨆ i : Unit, LinearMap.range (T i)) = Msub := by
    rw [iSup_unique]; refine eq_of_le_of_finrank_eq (by
      rintro _ ⟨x, rfl⟩; rw [mem_quotientRealSub_iff, show T default x = E0.realFiberCLM F B0 wR x
        from rfl, realFiberCLM_apply]
      change placeFiberMap _ (LinearMap.range (inl ℚ ℚ ℚ)).mkQ (placeFiberMap _ B0 x.val) = 0
      rw [← LinearMap.comp_apply, ← placeFiberMap_comp, show (LinearMap.range (inl ℚ ℚ ℚ)).mkQ.comp
        B0 = 0 from LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩,
        placeFiberMap_zero, LinearMap.zero_apply]) ?_
    rw [finrank_range_of_inj hinj, (ArchRealFiber.linearEquiv E0.metric wR).finrank_eq,
      finrank_placeFiber, finrank_quotientRealSub, finrank_range_of_inj inl_injective]
  have hδ1 : spanOrthComplShare T Msub = 1 := by
    have h1 := finrank_add_finrank_orthogonal Msub
    rw [(ArchRealFiber.linearEquiv F.metric wR).finrank_eq, finrank_placeFiber, finrank_prod,
      finrank_self, finrank_quotientRealSub, finrank_range_of_inj inl_injective, finrank_self] at h1
    exact spanOrthComplShare_eq_one_of_span_eq T Msub hU_eq (by omega)
  exact ⟨hlow, gramDiagDefect_whitenFrame_of_injective T fun _ ↦ hinj,
    by simp [gramOffDiagDefectSq_eq_sum], (spanOrthComplShare_whitenFrame T Msub).trans hδ1, hmu⟩

/-- **(Drop-One Sharpness 3 — Exactness of `c⁻²` in Whitened Off-Diagonal Defect Scaling)**. -/
theorem whitened_offDiag_scaling_exact_sharpness {c : ℝ} (hc : 0 < c) :
    let v₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![sqrt c, 0]
    let v₂ : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![sqrt c * (3 / 5), sqrt c * (4 / 5)]
    let T : Bool → (ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun b ↦ smulRight LinearMap.id (cond b v₁ v₂)
    (∀ b x, c * ‖x‖ ^ 2 ≤ ‖T b x‖ ^ 2) ∧ gramOffDiagDefectSq T = (9 / 25 : ℝ) * c ^ 2 ∧
      gramOffDiagDefectSq (whitenFrame T) = 9 / 25 ∧
      gramOffDiagDefectSq (whitenFrame T) = c⁻¹ ^ 2 * gramOffDiagDefectSq T := by
  intro v₁ v₂ T; have hsq : sqrt c * sqrt c = c := mul_self_sqrt hc.le
  have hdot : ∀ u₁ u₂ w₁ w₂ : ℝ, inner ℝ ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u₁, u₂])
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w₁, w₂]) = u₁ * w₁ + u₂ * w₂ := fun _ _ _ _ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
  obtain ⟨hlow, _, ho, _, how⟩ := twoBlock_defects T c c ((3 / 5 : ℝ) * c) hc hc (finrank_self ℝ)
    finrank_euclideanSpace_fin
    (fun s x y ↦ by cases s <;> simp only [T, v₁, v₂, smulRight_apply, id_apply, Bool.cond_true,
      Bool.cond_false, inner_smul_left, inner_smul_right, hdot, RCLike.inner_apply, conj_trivial,
      RCLike.ofReal_real_eq_id, id_eq] <;> linear_combination (y * x) * hsq)
    (fun x y ↦ by
      simp only [T, v₁, v₂, smulRight_apply, id_apply, Bool.cond_true, Bool.cond_false,
        inner_smul_left, inner_smul_right, hdot, RCLike.inner_apply, conj_trivial,
        RCLike.ofReal_real_eq_id, id_eq]
      linear_combination ((3 / 5 : ℝ) * y * x) * hsq)
  have h2 : gramOffDiagDefectSq T = (9 / 25 : ℝ) * c ^ 2 := by rw [ho]; ring
  have h3 : gramOffDiagDefectSq (whitenFrame T) = 9 / 25 := by rw [how]; field_simp [hc.ne']; ring
  exact ⟨by simpa only [min_self] using hlow, h2, h3, by rw [h3, h2]; field_simp [hc.ne']⟩

/-- **(Drop-One Sharpness 4 — Slope Horizon Truncation Sharpness)** on `diagRankTwo ℚ (1/2) 2`. -/
theorem drop_horizon_whitened_sharpness_rat :
    let F := diagRankTwo ℚ (1 / 2) 2 (by norm_num) (by norm_num)
    let s : ℝ := log 2; let H : ℝ := log 2 / 2
    F.slopeHorizon s = 2 * log 2 ∧ H < F.slopeHorizon s ∧ F.hnThresholdSubspace (-log 2) = ⊤ ∧
      F.hnThresholdSubspace (2 * log 2) = ⊥ ∧
      ∫ τ in (0 : ℝ)..H, ((F.rank : ℝ) - (finrank ℚ (F.hnHorizonSubspace s τ) : ℝ)) <
        (F.rank : ℝ) * (s - F.muHat) := by
  intro F s H; obtain ⟨_, hsub, _, _, _, hint_lt⟩ := drop_horizon_sharpness_rat
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hrk : 0 < F.rank := by rw [rank_diagRankTwo]; norm_num
  have hhor : F.slopeHorizon s = 2 * log 2 := by
    rw [HermitianLattice.slopeHorizon_def, hsub, max_eq_right (by linarith)]
  exact ⟨hhor, by dsimp only [H]; linarith,
    F.hnThresholdSubspace_eq_top_of_le_muMin hrk (by
      rw [muMin_diagRankTwo_of_lt ℚ _ _ (by norm_num), finrank_self, Nat.cast_one]; linarith),
    F.hnThresholdSubspace_eq_bot_of_muMax_lt hrk (by
      rw [muMax_diagRankTwo_of_lt ℚ _ _ (by norm_num), finrank_self, Nat.cast_one, one_div,
        log_inv]; linarith), hint_lt⟩
end PaperLib.AlgebraicGeometry.Hermitian
