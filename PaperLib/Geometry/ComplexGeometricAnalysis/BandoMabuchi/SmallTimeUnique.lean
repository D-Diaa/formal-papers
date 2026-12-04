/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.UniformC0

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.CalabiThirdOrder
import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderAlgebra
import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.MongeAmpereOp
import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SchauderEstimate
import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.VerticalPositivity
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Small-Time Uniqueness Along Aubin's Continuity Path

Proves that on a compact connected Hausdorff Kähler–Einstein(1) manifold `(M, σ₁)` of complex
dimension `n ≥ 1`, there exists `δ > 0` depending only on `(M, σ₁, B_J)` such that every smooth
solution `φ` of the Aubin continuity equation `(σ₁ + i∂∂̄ φ)^n = exp(-t φ) σ₁^n` with
`0 < t < δ` and `J_{σ₁}(0, φ) ≤ B_J` must vanish identically (`φ = 0`).

The proof argues by contradiction via uniform `C⁰` (`UniformC0`) and `C^{2,3/4}`
(`CalabiThirdOrder`) a priori estimates, compact embedding `C^{2,3/4} ↪ C^{2,1/2} ↪ C^{2,1/4}`
(`HolderAlgebra`), energy coercivity (`VerticalPositivity`) to force the limit `u_* = 0`,
renormalization `w_k = u_k / ‖u_k‖` with `volRatioSqQuot` and `expDiv` to obtain
`Δ_{σ₁} w_k → 0` in `C^{0,1/2}`, global Schauder estimates (`SchauderEstimate`), and harmonic
constancy + sign crossing to contradict `‖w_k‖ = 1`.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section SmallTimeUnique

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### 1. Integration by parts and constancy on `KahlerSpace hσ₁` -/

private theorem integral_norm_sq_mgradient_eq_neg_integral_mul_kahlerLaplacian [CompactSpace M]
    [T2Space M] [FiniteDimensional ℝ E] {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 w) :
    ∫ y : KahlerSpace hσ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) (w ∘ WithMetric.ofWithMetric) y‖ ^ 2 ∂kahlerVolume hσ₁ =
      -∫ y : KahlerSpace hσ₁,
        w y.ofWithMetric * kahlerLaplacian hσ₁ w y.ofWithMetric ∂kahlerVolume hσ₁ := by
  have : T2Space (KahlerSpace hσ₁) :=
    (WithMetric.homeomorph hσ₁.toContMDiffRiemannianMetric).isEmbedding.t2Space
  have hw' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (w ∘ WithMetric.ofWithMetric : KahlerSpace hσ₁ → ℝ) :=
    hw.comp WithMetric.contMDiff_ofWithMetric
  have h := Manifold.integral_mul_laplaceBeltrami (I := 𝓘(ℝ, E)) (M := KahlerSpace hσ₁)
    (hw'.of_le one_le_two) (HasCompactSupport.of_compactSpace _) hw'
  have hlap : ∀ y : KahlerSpace hσ₁,
      Manifold.laplaceBeltrami 𝓘(ℝ, E) (w ∘ WithMetric.ofWithMetric) y =
        kahlerLaplacian hσ₁ w y.ofWithMetric := fun y ↦ by
    rcases y with ⟨y₀⟩; rfl
  simp_rw [Function.comp_apply, hlap, real_inner_self_eq_norm_sq] at h
  linarith

private theorem eq_const_of_integral_norm_sq_mgradient_eq_zero [CompactSpace M] [ConnectedSpace M]
    [FiniteDimensional ℝ E] {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 w)
    (hzero : ∫ y : KahlerSpace hσ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) (w ∘ WithMetric.ofWithMetric) y‖ ^ 2 ∂kahlerVolume hσ₁ = 0) :
    ∃ c : ℝ, ∀ x : M, w x = c := by
  have hmg_cont : Continuous (fun y : KahlerSpace hσ₁ ↦
      ‖Manifold.mgradient 𝓘(ℝ, E) (w ∘ WithMetric.ofWithMetric) y‖ ^ 2) :=
    Manifold.continuous_norm_sq_mgradient
      ((hw.comp WithMetric.contMDiff_ofWithMetric).of_le one_le_two)
  have hint_int : Integrable (fun y : KahlerSpace hσ₁ ↦
      ‖Manifold.mgradient 𝓘(ℝ, E) (w ∘ WithMetric.ofWithMetric) y‖ ^ 2) (kahlerVolume hσ₁) :=
    hmg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero_all : ∀ y : KahlerSpace hσ₁,
      ‖Manifold.mgradient 𝓘(ℝ, E) (w ∘ WithMetric.ofWithMetric) y‖ ^ 2 = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_int).mp hzero
    exact fun y ↦ congrFun (Measure.eq_of_ae_eq hae hmg_cont continuous_const) y
  have hmf_zero : ∀ x : M, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) w x = 0 := fun x ↦ by
    set x' : KahlerSpace hσ₁ := WithMetric.toWithMetric hσ₁.toContMDiffRiemannianMetric x
    have h0 := sq_eq_zero_iff.mp (hzero_all x')
    rw [norm_eq_zero, Manifold.mgradient_eq_zero_iff] at h0
    ext v
    let v' : TangentSpace 𝓘(ℝ, E) x' := v
    have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x' →L[ℝ] ℝ ↦ L v') h0
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at hv
    exact hv
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  refine ⟨w x₀, fun x ↦ ?_⟩
  exact ((hw.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero
    hmf_zero).apply_eq_of_preconnectedSpace x x₀

private theorem eq_zero_of_const_of_sign_crossing [CompactSpace M]
    {f : ℕ → M → ℝ} {c : ℝ}
    (hlim : Tendsto (fun k ↦ c0Norm (fun x ↦ f k x - c)) atTop (𝓝 0))
    (hcont : ∀ k, Continuous (f k))
    (hcross : ∀ k, (∃ x₁ : M, f k x₁ ≤ 0) ∧ (∃ x₂ : M, 0 ≤ f k x₂)) :
    c = 0 := by
  have hle : ∀ k, c ≤ c0Norm (fun x ↦ f k x - c) := fun k ↦ by
    obtain ⟨x₁, hx₁⟩ := (hcross k).1
    have h1 : |f k x₁ - c| ≤ c0Norm (fun x ↦ f k x - c) :=
      abs_le_c0Norm_of_continuous ((hcont k).sub continuous_const) x₁
    have h2 : c - f k x₁ ≤ |f k x₁ - c| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hge : ∀ k, -c ≤ c0Norm (fun x ↦ f k x - c) := fun k ↦ by
    obtain ⟨x₂, hx₂⟩ := (hcross k).2
    have h1 : |f k x₂ - c| ≤ c0Norm (fun x ↦ f k x - c) :=
      abs_le_c0Norm_of_continuous ((hcont k).sub continuous_const) x₂
    have h2 : f k x₂ - c ≤ |f k x₂ - c| := le_abs_self _
    linarith
  have hc_le : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)
  have hc_ge : -c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
  linarith

private theorem integral_norm_sq_mgradient_le_archimedeanAubinI_zero [CompactSpace M] [T2Space M]
    [FiniteDimensional ℝ E] {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E) {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ₁.kahlerPotentials) :
    (2 * ((m + 1 : ℕ) : ℝ))⁻¹ *
        ∫ x : KahlerSpace hσ₁,
          ‖Manifold.mgradient 𝓘(ℝ, E) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂kahlerVolume hσ₁ ≤
      σ₁.archimedeanAubinI hm 0 φ := by
  have h0_mem : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ₁.kahlerPotentials :=
    (hσ₁.isKahler_perturbedForm_iff 0).mp (by rwa [SmoothTwoForm.perturbedForm_zero])
  have hle : (2 * ((m + 1 : ℕ) : ℝ))⁻¹ *
        ∫ x : KahlerSpace ((hσ₁.isKahler_perturbedForm_iff 0).mpr h0_mem),
          ‖Manifold.mgradient 𝓘(ℝ, E)
            (((0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) - φ) ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂kahlerVolume ((hσ₁.isKahler_perturbedForm_iff 0).mpr h0_mem) ≤
      σ₁.archimedeanAubinI hm 0 φ :=
    integral_norm_sq_kahlerGradient_le_archimedeanAubinI hσ₁ hm h0_mem hφ
  have haux : ∀ (τ : SmoothTwoForm 𝓘(ℝ, E) M) (hτ : τ.IsKahler E), τ = σ₁ →
      ∫ x : KahlerSpace hτ,
          ‖Manifold.mgradient 𝓘(ℝ, E)
            (((0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) - φ) ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂kahlerVolume hτ =
        ∫ x : KahlerSpace hσ₁,
          ‖Manifold.mgradient 𝓘(ℝ, E) (φ ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂kahlerVolume hσ₁ := by
    rintro _ hτ rfl
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hfun : (((0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) - φ) ∘ WithMetric.ofWithMetric :
        KahlerSpace hσ₁ → ℝ) = -(φ ∘ WithMetric.ofWithMetric) := by
      funext y; simp
    rw [hfun, Manifold.mgradient_neg, norm_neg]
  rwa [haux (σ₁.perturbedForm 0) ((hσ₁.isKahler_perturbedForm_iff 0).mpr h0_mem)
    (SmoothTwoForm.perturbedForm_zero σ₁)] at hle

/-! ### 2. Quantitative Lipschitz bound on `volRatioSqQuot s w - kahlerLaplaceCLM w` -/

private theorem norm_prod_holder_le {ι X : Type*} [MetricSpace X] {α : ℝ≥0}
    (s : Finset ι) (f : ι → HolderSpace α X ℝ) :
    ‖∏ a ∈ s, f a‖ ≤ max 1 ‖(1 : HolderSpace α X ℝ)‖ * ∏ a ∈ s, ‖f a‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc ‖f a * ∏ b ∈ s, f b‖
          ≤ ‖f a‖ * ‖∏ b ∈ s, f b‖ := norm_mul_le _ _
        _ ≤ ‖f a‖ * (max 1 ‖(1 : HolderSpace α X ℝ)‖ * ∏ b ∈ s, ‖f b‖) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = max 1 ‖(1 : HolderSpace α X ℝ)‖ * (‖f a‖ * ∏ b ∈ s, ‖f b‖) := by ring

private theorem abs_pow_sub_zero_pow_le {s : ℝ} (hs : |s| ≤ 1) (k : ℕ) :
    |s ^ k - (0 : ℝ) ^ k| ≤ |s| := by
  cases k with
  | zero => simp
  | succ m =>
      rw [zero_pow (Nat.succ_ne_zero m), sub_zero, abs_pow]
      exact pow_le_of_le_one (abs_nonneg s) hs (Nat.succ_ne_zero m)

private theorem exists_volRatioSqQuot_sub_kahlerLaplaceCLM_le [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (w : ManifoldC2Alpha A α),
      |s| ≤ 1 → ‖w‖ ≤ 1 →
      ‖volRatioSqQuot hσ₁ A hα1 s w - kahlerLaplaceCLM hσ₁ A hα1 w‖ ≤ C * |s| := by
  let M1 (i : Fin A.N) : ℝ := max 1 ‖(1 : HolderSpace α ↥(A.innerClosedBall i) ℝ)‖
  let Ci (i : Fin A.N) : ℝ :=
    ‖chartInvDetGramHolder hσ₁ A hα1 i‖ *
      ∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
        ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
          (M1 i * ∏ a ∈ S, ‖chartKahlerGramHolder hσ₁ A hα1 i (q a) a‖) *
            (M1 i * ∏ a ∈ Finset.univ \ S, ‖chartLeviEntryCLM A α i (q a) a‖)
  let C : ℝ := (∑ i : Fin A.N, Ci i) + 1
  have hCi_nn (i : Fin A.N) : 0 ≤ Ci i := by
    refine mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun S _ ↦
      mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i : Fin A.N, Ci i := Finset.sum_nonneg fun i _ ↦ hCi_nn i
    linarith
  refine ⟨C, hC_pos, fun s w hs hw ↦ ?_⟩
  rw [← volRatioSqQuot_zero hσ₁ A hα1 w]
  refine (ManifoldC0Alpha.norm_le_iff (mul_nonneg hC_pos.le (abs_nonneg s))).2 fun i ↦ ?_
  have hchart_sub : (volRatioSqQuot hσ₁ A hα1 s w - volRatioSqQuot hσ₁ A hα1 0 w).chartVal i =
      chartVolRatioSqQuot hσ₁ A hα1 i s w - chartVolRatioSqQuot hσ₁ A hα1 i 0 w := rfl
  rw [hchart_sub]
  have hdiff : chartVolRatioSqQuot hσ₁ A hα1 i s w - chartVolRatioSqQuot hσ₁ A hα1 i 0 w =
      chartInvDetGramHolder hσ₁ A hα1 i *
        ∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign q : ℤ) : ℝ) •
            ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
              (s ^ ((Finset.univ \ S).card - 1) - (0 : ℝ) ^ ((Finset.univ \ S).card - 1)) •
                ((∏ a ∈ S, chartKahlerGramHolder hσ₁ A hα1 i (q a) a) *
                  (∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w)) := by
    change chartInvDetGramHolder hσ₁ A hα1 i *
        (∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign q : ℤ) : ℝ) •
            ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
              s ^ ((Finset.univ \ S).card - 1) •
                ((∏ a ∈ S, chartKahlerGramHolder hσ₁ A hα1 i (q a) a) *
                  (∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w))) -
      chartInvDetGramHolder hσ₁ A hα1 i *
        (∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign q : ℤ) : ℝ) •
            ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
              (0 : ℝ) ^ ((Finset.univ \ S).card - 1) •
                ((∏ a ∈ S, chartKahlerGramHolder hσ₁ A hα1 i (q a) a) *
                  (∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w))) = _
    simp only [← mul_sub, ← Finset.sum_sub_distrib, ← smul_sub, ← sub_smul]
  rw [hdiff]
  have hterm_le (q : Equiv.Perm (Fin (Module.finrank ℝ E)))
      (S : Finset (Fin (Module.finrank ℝ E))) :
      ‖(s ^ ((Finset.univ \ S).card - 1) - (0 : ℝ) ^ ((Finset.univ \ S).card - 1)) •
          ((∏ a ∈ S, chartKahlerGramHolder hσ₁ A hα1 i (q a) a) *
            (∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w))‖ ≤
        |s| * ((M1 i * ∏ a ∈ S, ‖chartKahlerGramHolder hσ₁ A hα1 i (q a) a‖) *
          (M1 i * ∏ a ∈ Finset.univ \ S, ‖chartLeviEntryCLM A α i (q a) a‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hpow := abs_pow_sub_zero_pow_le hs ((Finset.univ \ S).card - 1)
    have hG := norm_prod_holder_le S (fun a ↦ chartKahlerGramHolder hσ₁ A hα1 i (q a) a)
    have hL1 := norm_prod_holder_le (Finset.univ \ S) (fun a ↦ chartLeviEntryCLM A α i (q a) a w)
    have hL2 : ∏ a ∈ Finset.univ \ S, ‖chartLeviEntryCLM A α i (q a) a w‖ ≤
        ∏ a ∈ Finset.univ \ S, ‖chartLeviEntryCLM A α i (q a) a‖ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦
        ((chartLeviEntryCLM A α i (q a) a).le_opNorm w).trans
          (mul_le_of_le_one_right (norm_nonneg _) hw)
    have hL : ‖∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w‖ ≤
        M1 i * ∏ a ∈ Finset.univ \ S, ‖chartLeviEntryCLM A α i (q a) a‖ :=
      hL1.trans (mul_le_mul_of_nonneg_left hL2 (le_trans zero_le_one (le_max_left _ _)))
    have hprod_le := (norm_mul_le _ _).trans (mul_le_mul hG hL (norm_nonneg _)
      (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
    exact mul_le_mul hpow hprod_le (norm_nonneg _) (abs_nonneg s)
  have hsum_le : ‖∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
        ((Equiv.Perm.sign q : ℤ) : ℝ) •
          ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
            (s ^ ((Finset.univ \ S).card - 1) - (0 : ℝ) ^ ((Finset.univ \ S).card - 1)) •
              ((∏ a ∈ S, chartKahlerGramHolder hσ₁ A hα1 i (q a) a) *
                (∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w))‖ ≤
      |s| * ∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
        ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
          (M1 i * ∏ a ∈ S, ‖chartKahlerGramHolder hσ₁ A hα1 i (q a) a‖) *
            (M1 i * ∏ a ∈ Finset.univ \ S, ‖chartLeviEntryCLM A α i (q a) a‖) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hsign : |((Equiv.Perm.sign q : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ hterm_le q S)
  have hCi_le : Ci i ≤ C :=
    (Finset.single_le_sum (fun j _ ↦ hCi_nn j) (Finset.mem_univ i)).trans
      (by dsimp only [C]; linarith)
  calc ‖chartInvDetGramHolder hσ₁ A hα1 i * _‖
      ≤ ‖chartInvDetGramHolder hσ₁ A hα1 i‖ * _ := norm_mul_le _ _
    _ ≤ ‖chartInvDetGramHolder hσ₁ A hα1 i‖ * (|s| * _) :=
        mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ = Ci i * |s| := by dsimp only [Ci]; ring
    _ ≤ C * |s| := mul_le_mul_of_nonneg_right hCi_le (abs_nonneg s)

/-! ### 3. Convergence of quadratic energy along a `C^{2,α}`-convergent sequence -/

private theorem tendsto_integral_mul_kahlerLaplacian_of_tendsto_c2Alpha [CompactSpace M]
    [FiniteDimensional ℝ E] {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {u : ℕ → ManifoldC2Alpha A α} {u_lim : ManifoldC2Alpha A α}
    (hu : Tendsto u atTop (𝓝 u_lim)) :
    Tendsto
      (fun k ↦ ∫ y : KahlerSpace hσ₁,
        u k y.ofWithMetric * kahlerLaplacian hσ₁ (u k) y.ofWithMetric ∂kahlerVolume hσ₁)
      atTop
      (𝓝 (∫ y : KahlerSpace hσ₁,
        u_lim y.ofWithMetric * kahlerLaplacian hσ₁ u_lim y.ofWithMetric ∂kahlerVolume hσ₁)) := by
  let _ := kahlerRiemannianBundle hσ₁
  let _ := kahlerContMDiffRiemannianBundle hσ₁
  have hlap_eq (v : ManifoldC2Alpha A α) (x : M) :
      kahlerLaplacian hσ₁ v x = kahlerLaplaceCLM hσ₁ A hα1 v x := by
    change kahlerLaplacian hσ₁ v x = laplaceBeltramiCLM A α hα1 v x
    rw [laplaceBeltramiCLM_apply]
    exact kahlerLaplacian_eq_laplaceBeltrami hσ₁ (v.contMDiff_two x)
  have hlap_lim : Tendsto (fun k ↦ kahlerLaplaceCLM hσ₁ A hα1 (u k)) atTop
      (𝓝 (kahlerLaplaceCLM hσ₁ A hα1 u_lim)) :=
    (kahlerLaplaceCLM hσ₁ A hα1).continuous.tendsto u_lim |>.comp hu
  set V := (kahlerVolume hσ₁).real univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hbound : ∀ k,
      |∫ y : KahlerSpace hσ₁,
          u k y.ofWithMetric * kahlerLaplacian hσ₁ (u k) y.ofWithMetric ∂kahlerVolume hσ₁ -
        ∫ y : KahlerSpace hσ₁,
          u_lim y.ofWithMetric * kahlerLaplacian hσ₁ u_lim y.ofWithMetric ∂kahlerVolume hσ₁| ≤
        (‖u k‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ +
          ‖u k - u_lim‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 u_lim‖) * V := fun k ↦ by
    have hint (v : ManifoldC2Alpha A α) : Integrable (fun y : KahlerSpace hσ₁ ↦
        v y.ofWithMetric * kahlerLaplacian hσ₁ v y.ofWithMetric) (kahlerVolume hσ₁) := by
      have hcont : Continuous (fun y : KahlerSpace hσ₁ ↦
          v y.ofWithMetric * kahlerLaplaceCLM hσ₁ A hα1 v y.ofWithMetric) :=
        (v.contMDiff_two.continuous.comp WithMetric.continuous_ofWithMetric).mul
          ((kahlerLaplaceCLM hσ₁ A hα1 v).continuous.comp WithMetric.continuous_ofWithMetric)
      simpa only [← hlap_eq] using
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (hint (u k)) (hint u_lim), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt (y : KahlerSpace hσ₁) :
        ‖u k y.ofWithMetric * kahlerLaplacian hσ₁ (u k) y.ofWithMetric -
            u_lim y.ofWithMetric * kahlerLaplacian hσ₁ u_lim y.ofWithMetric‖ ≤
          ‖u k‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ +
            ‖u k - u_lim‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ := by
      rw [hlap_eq, hlap_eq, Real.norm_eq_abs]
      set x := y.ofWithMetric
      have hsplit : u k x * kahlerLaplaceCLM hσ₁ A hα1 (u k) x -
            u_lim x * kahlerLaplaceCLM hσ₁ A hα1 u_lim x =
          u k x * (kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim) x +
            (u k - u_lim) x * kahlerLaplaceCLM hσ₁ A hα1 u_lim x := by
        rw [ManifoldC0Alpha.sub_apply, ManifoldC2Alpha.sub_apply]; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |u k x| ≤ ‖u k‖ :=
        (abs_le_c0Norm_of_continuous (u k).contMDiff_two.continuous x).trans (u k).c0Norm_le_norm
      have h2 : |(kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim) x| ≤
          ‖kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ :=
        (abs_le_c0Norm_of_continuous (ManifoldC0Alpha.continuous _) x).trans
          (ManifoldC0Alpha.c0Norm_le_norm _)
      have h3 : |(u k - u_lim) x| ≤ ‖u k - u_lim‖ :=
        (abs_le_c0Norm_of_continuous (u k - u_lim).contMDiff_two.continuous x).trans
          (u k - u_lim).c0Norm_le_norm
      have h4 : |kahlerLaplaceCLM hσ₁ A hα1 u_lim x| ≤ ‖kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ :=
        (abs_le_c0Norm_of_continuous (kahlerLaplaceCLM hσ₁ A hα1 u_lim).continuous x).trans
          (ManifoldC0Alpha.c0Norm_le_norm _)
      exact add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _))
    calc ∫ y : KahlerSpace hσ₁,
            ‖u k y.ofWithMetric * kahlerLaplacian hσ₁ (u k) y.ofWithMetric -
              u_lim y.ofWithMetric * kahlerLaplacian hσ₁ u_lim y.ofWithMetric‖ ∂kahlerVolume hσ₁
        ≤ ∫ _ : KahlerSpace hσ₁,
            (‖u k‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ +
              ‖u k - u_lim‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 u_lim‖) ∂kahlerVolume hσ₁ :=
          integral_mono (((hint (u k)).sub (hint u_lim)).norm) (integrable_const _) hpt
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hrhs_lim : Tendsto (fun k ↦
      (‖u k‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim‖ +
        ‖u k - u_lim‖ * ‖kahlerLaplaceCLM hσ₁ A hα1 u_lim‖) * V) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖u_lim‖) := hu.norm
    have h2 : Tendsto (fun k ↦
        ‖kahlerLaplaceCLM hσ₁ A hα1 (u k) - kahlerLaplaceCLM hσ₁ A hα1 u_lim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlap_lim
    have h3 : Tendsto (fun k ↦ ‖u k - u_lim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu
    simpa only [mul_zero, zero_mul, add_zero] using
      ((h1.mul h2).add (h3.mul tendsto_const_nhds)).mul tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrhs_lim) ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hN' := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hV_nn)] at hN'
  exact (hbound k).trans_lt hN'

/-! ### 4. Step 2 renormalization: `kahlerLaplaceCLM w_k → 0` in `C^{0,α}` -/

private theorem tendsto_kahlerLaplaceCLM_renormalized [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {t : ℕ → ℝ} (ht_lim : Tendsto t atTop (𝓝 0))
    {φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ : ∀ k, (σ₁.perturbedForm (φ k)).IsKahler E)
    (hMA : ∀ k x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ k)) hn x = Real.exp (-t k * φ k x))
    (hφ_ne : ∀ k, φ k ≠ 0)
    (hu_lim : Tendsto (fun k ↦ ManifoldC2Alpha.ofSmooth A α hα1 (φ k)) atTop (𝓝 0)) :
    let u (k : ℕ) : ManifoldC2Alpha A α := ManifoldC2Alpha.ofSmooth A α hα1 (φ k)
    let w (k : ℕ) : ManifoldC2Alpha A α := ‖u k‖⁻¹ • u k
    Tendsto (fun k ↦ kahlerLaplaceCLM hσ₁ A hα1 (w k)) atTop (𝓝 0) := by
  intro u w
  have hs_pos (k : ℕ) : 0 < ‖u k‖ := by
    rw [norm_pos_iff]
    intro hu0
    apply hφ_ne k
    ext x
    have hx := congrArg (fun f : ManifoldC2Alpha A α ↦ f x) hu0
    rw [ManifoldC2Alpha.ofSmooth_apply, ManifoldC2Alpha.zero_apply] at hx
    exact hx
  have hw_norm (k : ℕ) : ‖w k‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hs_pos k), inv_mul_cancel₀ (hs_pos k).ne']
  have hs_lim : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hu_lim.norm
  have hquot_eq (k : ℕ) :
      volRatioSqQuot hσ₁ A hα1 ‖u k‖ (w k) =
        (-2 * t k) • (ManifoldC2Alpha.toC0Alpha A α hα1 (w k) *
          ManifoldC0Alpha.expDiv
            ((-2 * t k * ‖u k‖) • ManifoldC2Alpha.toC0Alpha A α hα1 (w k))) := by
    have hcont0 : contOp hσ₁ A hα1 (t k, u k) = 0 :=
      (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1 (t k) (hτ k)).2 (hMA k)
    have hu_eq : u k = ‖u k‖ • w k := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hs_pos k).ne', one_smul]
    have heq : volRatioSqOp hσ₁ A hα1 (‖u k‖ • w k) =
        ManifoldC0Alpha.exp ((-2 * t k) • ManifoldC2Alpha.toC0Alpha A α hα1 (‖u k‖ • w k)) := by
      rw [← hu_eq]
      exact sub_eq_zero.mp hcont0
    rw [volRatioSqOp_smul_eq, map_smul, smul_smul] at heq
    have hexp := ManifoldC0Alpha.mul_expDiv
      ((-2 * t k * ‖u k‖) • ManifoldC2Alpha.toC0Alpha A α hα1 (w k))
    have heq2 : (1 : ManifoldC0Alpha A α) + ‖u k‖ • volRatioSqQuot hσ₁ A hα1 ‖u k‖ (w k) =
        1 + ‖u k‖ • ((-2 * t k) • (ManifoldC2Alpha.toC0Alpha A α hα1 (w k) *
          ManifoldC0Alpha.expDiv
            ((-2 * t k * ‖u k‖) • ManifoldC2Alpha.toC0Alpha A α hα1 (w k)))) := by
      rw [heq, ← sub_add_cancel (ManifoldC0Alpha.exp _) 1, ← hexp, add_comm,
        ManifoldC0Alpha.smul_mul_assoc', smul_smul]
      congr 2
      rw [mul_comm]
    exact smul_right_injective _ (hs_pos k).ne' (add_left_cancel heq2)
  have hquot_lim : Tendsto (fun k ↦ volRatioSqQuot hσ₁ A hα1 ‖u k‖ (w k)) atTop (𝓝 0) := by
    let C0 := ‖ManifoldC2Alpha.toC0Alpha A α hα1‖
    have htoC0_le (k : ℕ) : ‖ManifoldC2Alpha.toC0Alpha A α hα1 (w k)‖ ≤ C0 := by
      simpa only [hw_norm k, mul_one] using (ManifoldC2Alpha.toC0Alpha A α hα1).le_opNorm (w k)
    have hz_lim : Tendsto (fun k ↦
        (-2 * t k * ‖u k‖) • ManifoldC2Alpha.toC0Alpha A α hα1 (w k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hhi : Tendsto (fun k ↦ |-2 * t k * ‖u k‖| * C0) atTop (𝓝 0) := by
        simpa only [mul_zero, abs_zero, zero_mul] using
          (((tendsto_const_nhds.mul ht_lim).mul hs_lim).abs).mul tendsto_const_nhds
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hhi
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (htoC0_le k) (abs_nonneg _)
    have hexpDiv_lim : Tendsto (fun k ↦
        ‖ManifoldC0Alpha.expDiv ((-2 * t k * ‖u k‖) • ManifoldC2Alpha.toC0Alpha A α hα1 (w k))‖)
        atTop (𝓝 ‖(1 : ManifoldC0Alpha A α)‖) := by
      rw [← ManifoldC0Alpha.expDiv_zero (A := A) (α := α)]
      exact ((ManifoldC0Alpha.contDiff_expDiv (n := (0 : ℕ))).continuous.tendsto 0 |>.comp
        hz_lim).norm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hhi : Tendsto (fun k ↦ |-2 * t k| * (C0 *
        ‖ManifoldC0Alpha.expDiv ((-2 * t k * ‖u k‖) • ManifoldC2Alpha.toC0Alpha A α hα1 (w k))‖))
        atTop (𝓝 0) := by
      simpa only [mul_zero, abs_zero, zero_mul] using
        ((tendsto_const_nhds.mul ht_lim).abs).mul (tendsto_const_nhds.mul hexpDiv_lim)
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hhi
    rw [hquot_eq k, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (ManifoldC0Alpha.norm_mul_le' _ _).trans
      (mul_le_mul_of_nonneg_right (htoC0_le k) (norm_nonneg _))
  obtain ⟨Cq, hCq, hLip⟩ := exists_volRatioSqQuot_sub_kahlerLaplaceCLM_le hσ₁ A hα1
  have hdiff_lim : Tendsto (fun k ↦
      volRatioSqQuot hσ₁ A hα1 ‖u k‖ (w k) - kahlerLaplaceCLM hσ₁ A hα1 (w k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hev : ∀ᶠ k in atTop,
        ‖volRatioSqQuot hσ₁ A hα1 ‖u k‖ (w k) - kahlerLaplaceCLM hσ₁ A hα1 (w k)‖ ≤ Cq * ‖u k‖ := by
      filter_upwards [hs_lim.eventually (gt_mem_nhds zero_lt_one)] with k hk
      have h1 := hLip ‖u k‖ (w k) (by rw [abs_of_pos (hs_pos k)]; exact hk.le) (hw_norm k).le
      rwa [abs_of_pos (hs_pos k)] at h1
    have hhi : Tendsto (fun k ↦ Cq * ‖u k‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hs_lim
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hhi
  have hsub := hquot_lim.sub hdiff_lim
  simpa only [sub_sub_cancel, sub_zero] using hsub

/-! ### 5. Main small-time uniqueness theorem -/

/-- **Small-time uniqueness along Aubin's continuity path** (Bando–Mabuchi):
on a compact connected Hausdorff Kähler–Einstein(1) manifold `(M, σ₁)` of complex dimension `n ≥ 1`,
there exists `δ > 0` depending only on `(M, σ₁, B_J)` such that every smooth solution `φ` of
`(σ₁ + i∂∂̄ φ)^n = exp(-t φ) σ₁^n` with `0 < t < δ` and `J_{σ₁}(0, φ) ≤ B_J` vanishes identically.
-/
theorem exists_eq_zero_of_continuity_mongeAmpere_small_t
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (hKE₁ : PaperLib.Geometry.Complex.IsKahlerEinstein hσ₁ 1) (B_J : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t : ℝ), 0 < t → t < δ →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          (σ₁.perturbedForm φ).IsKahler E →
          (∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) →
          σ₁.archimedeanAubinJ hn 0 φ ≤ B_J →
          φ = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ₁
  let _ := kahlerContMDiffRiemannianBundle hσ₁
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  obtain ⟨A⟩ := exists_precompactAtlas (E := E) (M := M)
  -- Proof by contradiction.
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ (t : ℝ) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      0 < t ∧ t < ((k : ℝ) + 2)⁻¹ ∧
      (σ₁.perturbedForm φ).IsKahler E ∧
      (∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x)) ∧
      σ₁.archimedeanAubinJ hn 0 φ ≤ B_J ∧ φ ≠ 0 := fun k ↦ by
    obtain ⟨t, ht0, htlt, φ, hτ, hMA, hJ, hne⟩ := hno ((k : ℝ) + 2)⁻¹ (by positivity)
    exact ⟨t, φ, ht0, htlt, hτ, hMA, hJ, hne⟩
  choose t₀ φ₀ ht₀_pos ht₀_lt hτ₀ hMA₀ hJ₀ hφ₀_ne using hex
  have ht₀_le1 (k : ℕ) : t₀ k ≤ 1 :=
    (ht₀_lt k).le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  -- Uniform `C⁰` bound and `C^{2,3/4}` bound along the contradicting sequence.
  obtain ⟨B₀, hB₀, hC0⟩ :=
    exists_uniform_c0_bound_of_continuity_mongeAmpere hσ₁ hn hn1 hKE₁ B_J
  let α₀ : ℝ≥0 := (1 : ℝ≥0) / 4
  let α₁ : ℝ≥0 := (1 : ℝ≥0) / 2
  let α₂ : ℝ≥0 := (3 : ℝ≥0) / 4
  have hα₀_pos : (0 : ℝ≥0) < α₀ := by norm_num [α₀]
  have hα₁_pos : (0 : ℝ≥0) < α₁ := by norm_num [α₁]
  have hα₂_pos : (0 : ℝ≥0) < α₂ := by norm_num [α₂]
  have hα₀₁ : α₀ < α₁ := by norm_num [α₀, α₁]
  have hα₁₂ : α₁ < α₂ := by norm_num [α₁, α₂]
  have hα₀_lt1 : α₀ < 1 := by norm_num [α₀]
  have hα₁_lt1 : α₁ < 1 := by norm_num [α₁]
  have hα₂_lt1 : α₂ < 1 := by norm_num [α₂]
  obtain ⟨C₂, _, hC2⟩ := exists_c2Alpha_bound_of_continuity_mongeAmpere hσ₁ hn hKE₁
    (fun _ _ _ ↦ rfl) A hα₂_pos hα₂_lt1 B₀
  have hbd₂ (k : ℕ) : ‖ManifoldC2Alpha.ofSmooth A α₂ hα₂_lt1.le (φ₀ k)‖ ≤ C₂ :=
    hC2 (t₀ k) (ht₀_pos k).le (ht₀_le1 k) (φ₀ k) (hτ₀ k)
      (hC0 (t₀ k) (ht₀_pos k) (ht₀_le1 k) (φ₀ k) (hτ₀ k) (hMA₀ k) (hJ₀ k)) (hMA₀ k)
  -- Step 1: Compact embedding `C^{2,3/4} ↪ C^{2,1/2}` gives a convergent subsequence `u k → u_*`.
  obtain ⟨u_lim, ψ₁, hψ₁, hu_lim⟩ :=
    exists_tendsto_of_bounded_c2Alpha A hα₁₂ hbd₂
  let t (k : ℕ) : ℝ := t₀ (ψ₁ k)
  let φ (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₀ (ψ₁ k)
  let u (k : ℕ) : ManifoldC2Alpha A α₁ := ManifoldC2Alpha.ofSmooth A α₁ hα₁_lt1.le (φ k)
  have hu_lim' : Tendsto u atTop (𝓝 u_lim) := by
    have heq : (fun k ↦ c2AlphaInclusion A hα₁₂.le
        (ManifoldC2Alpha.ofSmooth A α₂ hα₂_lt1.le (φ₀ (ψ₁ k)))) = u :=
      funext fun k ↦ c2AlphaInclusion_ofSmooth A hα₁₂.le hα₂_lt1.le (φ₀ (ψ₁ k))
    rwa [heq] at hu_lim
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hhi0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using h.comp (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun k ↦ (ht₀_pos (ψ₁ k)).le) (fun k ↦ (ht₀_lt (ψ₁ k)).le)
      (hhi0.comp hψ₁.tendsto_atTop)
  -- Show `u_lim = 0` via energy coercivity `∫ ‖∇ φ_k‖² ≤ 2 n I(0, φ_k) → 0` + sign crossing.
  have hI_lim : Tendsto (fun k ↦ σ₁.archimedeanAubinI hn 0 (φ k)) atTop (𝓝 0) := by
    set V := (kahlerVolume hσ₁).real univ
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    have hI_nn (k : ℕ) : 0 ≤ σ₁.archimedeanAubinI hn 0 (φ k) :=
      SmoothTwoForm.archimedeanAubinI_nonneg hσ₁.isClosed hσ₁.invariant hn
        (isArchimedeanVerticallySemipositive_kahlerPotentials hσ₁ hn)
        ((hσ₁.isKahler_perturbedForm_iff 0).mp (by rwa [SmoothTwoForm.perturbedForm_zero]))
        ((hσ₁.isKahler_perturbedForm_iff (φ k)).mp (hτ₀ (ψ₁ k)))
    have hI_le (k : ℕ) : σ₁.archimedeanAubinI hn 0 (φ k) ≤
        B₀ * (Real.exp (t k * B₀) - 1) * V := by
      rw [archimedeanAubinI_zero_eq_sub_integral hσ₁ hn (φ k) (hτ₀ (ψ₁ k)),
        integral_withMetric_eq_integral_volumeRatioFun_mul hσ₁ (hτ₀ (ψ₁ k)) hn
          (φ k).contMDiff.continuous]
      have hφ_int : Integrable (fun y : KahlerSpace hσ₁ ↦ φ k y.ofWithMetric)
          (kahlerVolume hσ₁) :=
        ((φ k).contMDiff.continuous.comp
          WithMetric.continuous_ofWithMetric).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hvr_int : Integrable (fun y : KahlerSpace hσ₁ ↦
          volumeRatioFun σ₁ (σ₁.perturbedForm (φ k)) hn y.ofWithMetric * φ k y.ofWithMetric)
          (kahlerVolume hσ₁) :=
        ((contMDiff_volumeRatioFun hσ₁ (hτ₀ (ψ₁ k)) hn).continuous.mul
          (φ k).contMDiff.continuous |>.comp
          WithMetric.continuous_ofWithMetric).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hφ_int hvr_int]
      have hpt (y : KahlerSpace hσ₁) :
          φ k y.ofWithMetric -
              volumeRatioFun σ₁ (σ₁.perturbedForm (φ k)) hn y.ofWithMetric * φ k y.ofWithMetric ≤
            B₀ * (Real.exp (t k * B₀) - 1) := by
        rw [hMA₀ (ψ₁ k) y.ofWithMetric]
        have habs := hC0 (t k) (ht₀_pos (ψ₁ k)) (ht₀_le1 (ψ₁ k)) (φ k) (hτ₀ (ψ₁ k))
          (hMA₀ (ψ₁ k)) (hJ₀ (ψ₁ k)) y.ofWithMetric
        have h1 : |1 - Real.exp (-t k * φ k y.ofWithMetric)| ≤ Real.exp (t k * B₀) - 1 := by
          have htpos := (ht₀_pos (ψ₁ k)).le
          have hlo : -t k * B₀ ≤ -t k * φ k y.ofWithMetric := by
            have := (abs_le.mp habs).2; nlinarith
          have hhi : -t k * φ k y.ofWithMetric ≤ t k * B₀ := by
            have := (abs_le.mp habs).1; nlinarith
          have hexp_hi : Real.exp (-t k * φ k y.ofWithMetric) ≤ Real.exp (t k * B₀) :=
            Real.exp_le_exp.mpr hhi
          have hexp_lo : 1 - Real.exp (-t k * B₀) ≤ Real.exp (t k * B₀) - 1 := by
            have hprod : Real.exp (-t k * B₀) * Real.exp (t k * B₀) = 1 := by
              rw [← Real.exp_add, show -t k * B₀ + t k * B₀ = 0 by ring, Real.exp_zero]
            have hge1 : 1 ≤ Real.exp (t k * B₀) :=
              Real.one_le_exp (mul_nonneg htpos hB₀.le)
            have hle1 : Real.exp (-t k * B₀) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            nlinarith [Real.exp_pos (-t k * B₀)]
          rw [abs_le]
          constructor
          · linarith
          · linarith [Real.exp_le_exp.mpr hlo]
        have hfact :
            φ k y.ofWithMetric - Real.exp (-t k * φ k y.ofWithMetric) * φ k y.ofWithMetric =
              φ k y.ofWithMetric * (1 - Real.exp (-t k * φ k y.ofWithMetric)) := by ring
        rw [hfact]
        exact (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_mul habs h1 (abs_nonneg _) hB₀.le
      calc ∫ y : KahlerSpace hσ₁,
              (φ k y.ofWithMetric -
                volumeRatioFun σ₁ (σ₁.perturbedForm (φ k)) hn y.ofWithMetric * φ k y.ofWithMetric)
              ∂kahlerVolume hσ₁
          ≤ ∫ _ : KahlerSpace hσ₁, (B₀ * (Real.exp (t k * B₀) - 1)) ∂kahlerVolume hσ₁ :=
            integral_mono (hφ_int.sub hvr_int) (integrable_const _) hpt
        _ = B₀ * (Real.exp (t k * B₀) - 1) * V := by rw [integral_const, smul_eq_mul, mul_comm]
    have hhi : Tendsto (fun k ↦ B₀ * (Real.exp (t k * B₀) - 1) * V) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦ t k * B₀) atTop (𝓝 0) := by
        simpa only [zero_mul] using ht_lim.mul (tendsto_const_nhds (x := B₀))
      have hexp : Tendsto (fun k ↦ Real.exp (t k * B₀) - 1) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.exp_zero, sub_self] using
          ((Real.continuous_exp.tendsto 0).comp hmul).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [mul_zero, zero_mul] using
        (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
    exact squeeze_zero hI_nn hI_le hhi
  have hgrad_lim : Tendsto (fun k ↦ ∫ y : KahlerSpace hσ₁,
      ‖Manifold.mgradient 𝓘(ℝ, E) (φ k ∘ WithMetric.ofWithMetric) y‖ ^ 2 ∂kahlerVolume hσ₁)
      atTop (𝓝 0) := by
    have hhi : Tendsto (fun k ↦ 2 * ((m + 1 : ℕ) : ℝ) * σ₁.archimedeanAubinI hn 0 (φ k))
        atTop (𝓝 0) := by simpa only [mul_zero] using tendsto_const_nhds.mul hI_lim
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hhi
    have h1 := integral_norm_sq_mgradient_le_archimedeanAubinI_zero hσ₁ hn
      ((hσ₁.isKahler_perturbedForm_iff (φ k)).mp (hτ₀ (ψ₁ k)))
    have hpos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
  have hgrad_lim2 : Tendsto (fun k ↦ ∫ y : KahlerSpace hσ₁,
      ‖Manifold.mgradient 𝓘(ℝ, E) (φ k ∘ WithMetric.ofWithMetric) y‖ ^ 2 ∂kahlerVolume hσ₁)
      atTop (𝓝 (∫ y : KahlerSpace hσ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) (u_lim ∘ WithMetric.ofWithMetric) y‖ ^ 2
        ∂kahlerVolume hσ₁)) := by
    have heq_k (k : ℕ) : ∫ y : KahlerSpace hσ₁,
          ‖Manifold.mgradient 𝓘(ℝ, E) (φ k ∘ WithMetric.ofWithMetric) y‖ ^ 2 ∂kahlerVolume hσ₁ =
        -∫ y : KahlerSpace hσ₁,
          u k y.ofWithMetric * kahlerLaplacian hσ₁ (u k) y.ofWithMetric ∂kahlerVolume hσ₁ := by
      have hfn : (u k : M → ℝ) = (φ k : M → ℝ) :=
        funext fun x ↦ ManifoldC2Alpha.ofSmooth_apply A α₁ hα₁_lt1.le (φ k) x
      rw [hfn]
      exact integral_norm_sq_mgradient_eq_neg_integral_mul_kahlerLaplacian hσ₁
        ((φ k).contMDiff.of_le (by simp))
    simp_rw [heq_k]
    rw [integral_norm_sq_mgradient_eq_neg_integral_mul_kahlerLaplacian hσ₁ u_lim.contMDiff_two]
    exact (tendsto_integral_mul_kahlerLaplacian_of_tendsto_c2Alpha hσ₁ A hα₁_lt1.le hu_lim').neg
  have hu_const : ∃ c : ℝ, ∀ x : M, u_lim x = c :=
    eq_const_of_integral_norm_sq_mgradient_eq_zero hσ₁ u_lim.contMDiff_two
      (tendsto_nhds_unique hgrad_lim2 hgrad_lim)
  obtain ⟨c_u, hc_u⟩ := hu_const
  have hc_u_zero : c_u = 0 := by
    refine eq_zero_of_const_of_sign_crossing (f := fun k x ↦ φ k x) ?_
      (fun k ↦ (φ k).contMDiff.continuous)
      (fun k ↦ exists_le_zero_and_exists_ge_zero_of_continuity_mongeAmpere hσ₁ hn
        (ht₀_pos (ψ₁ k)) (φ k) (hτ₀ (ψ₁ k)) (hMA₀ (ψ₁ k)))
    refine squeeze_zero (fun _ ↦ c0Norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim')
    have hfun : (fun x : M ↦ φ k x - c_u) = ((u k - u_lim : ManifoldC2Alpha A α₁) : M → ℝ) := by
      funext x
      change φ k x - c_u = (u k - u_lim) x
      rw [ManifoldC2Alpha.sub_apply, ManifoldC2Alpha.ofSmooth_apply, hc_u x]
    rw [hfun]
    exact (u k - u_lim).c0Norm_le_norm
  have hu_lim_eq0 : u_lim = 0 := ManifoldC2Alpha.ext fun x ↦ by
    rw [hc_u x, hc_u_zero, ManifoldC2Alpha.zero_apply]
  rw [hu_lim_eq0] at hu_lim'
  -- Step 2: Renormalize `w k := ‖u k‖⁻¹ • u k` and obtain `kahlerLaplaceCLM w k → 0` in `C^{0,α₁}`.
  let w (k : ℕ) : ManifoldC2Alpha A α₁ := ‖u k‖⁻¹ • u k
  have hs_pos (k : ℕ) : 0 < ‖u k‖ := by
    rw [norm_pos_iff]
    intro hu0
    apply hφ₀_ne (ψ₁ k)
    ext x
    have hx := congrArg (fun f : ManifoldC2Alpha A α₁ ↦ f x) hu0
    rw [ManifoldC2Alpha.ofSmooth_apply, ManifoldC2Alpha.zero_apply] at hx
    exact hx
  have hw_norm (k : ℕ) : ‖w k‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hs_pos k), inv_mul_cancel₀ (hs_pos k).ne']
  have hlap_w_lim : Tendsto (fun k ↦ kahlerLaplaceCLM hσ₁ A hα₁_lt1.le (w k)) atTop (𝓝 0) :=
    tendsto_kahlerLaplaceCLM_renormalized hσ₁ hn A hα₁_lt1.le ht_lim
      (fun k ↦ hτ₀ (ψ₁ k)) (fun k ↦ hMA₀ (ψ₁ k)) (fun k ↦ hφ₀_ne (ψ₁ k)) hu_lim'
  -- Step 3: Compact embedding `C^{2,1/2} ↪ C^{2,1/4}`, harmonic constancy, Schauder contradiction.
  obtain ⟨w_lim, ψ₂, hψ₂, hw_lim⟩ :=
    exists_tendsto_of_bounded_c2Alpha A hα₀₁ (R := 1) (fun k ↦ (hw_norm k).le)
  have hlap_wlim_zero : ∀ x : M, kahlerLaplacian hσ₁ w_lim x = 0 := fun x ↦ by
    have h1 : Tendsto (fun k ↦ kahlerLaplaceCLM hσ₁ A hα₀_lt1.le
        (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k))) x) atTop
        (𝓝 (kahlerLaplaceCLM hσ₁ A hα₀_lt1.le w_lim x)) :=
      ((ManifoldC0Alpha.evalCLM x).continuous.comp
        (kahlerLaplaceCLM hσ₁ A hα₀_lt1.le).continuous).tendsto w_lim |>.comp hw_lim
    have h2 : Tendsto (fun k ↦ kahlerLaplaceCLM hσ₁ A hα₁_lt1.le (w (ψ₂ k)) x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ManifoldC0Alpha.evalCLM_apply, map_zero] using
        ((ManifoldC0Alpha.evalCLM x).continuous.tendsto 0).comp
          (hlap_w_lim.comp hψ₂.tendsto_atTop)
    have hsame (k : ℕ) :
        kahlerLaplaceCLM hσ₁ A hα₀_lt1.le (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k))) x =
          kahlerLaplaceCLM hσ₁ A hα₁_lt1.le (w (ψ₂ k)) x := by
      change laplaceBeltramiCLM A α₀ hα₀_lt1.le (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k))) x =
        laplaceBeltramiCLM A α₁ hα₁_lt1.le (w (ψ₂ k)) x
      rw [laplaceBeltramiCLM_apply, laplaceBeltramiCLM_apply]
      have hfn : (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) : M → ℝ) = (w (ψ₂ k) : M → ℝ) :=
        funext fun z ↦ c2AlphaInclusion_apply A hα₀₁.le (w (ψ₂ k)) z
      rw [hfn]
    simp_rw [hsame] at h1
    have h0 : laplaceBeltramiCLM A α₀ hα₀_lt1.le w_lim x = 0 := tendsto_nhds_unique h1 h2
    rw [kahlerLaplacian_eq_laplaceBeltrami hσ₁ (w_lim.contMDiff_two x)]
    rwa [laplaceBeltramiCLM_apply] at h0
  have hw_const : ∃ c : ℝ, ∀ x : M, w_lim x = c := by
    refine eq_const_of_integral_norm_sq_mgradient_eq_zero hσ₁ w_lim.contMDiff_two ?_
    rw [integral_norm_sq_mgradient_eq_neg_integral_mul_kahlerLaplacian hσ₁ w_lim.contMDiff_two]
    simp_rw [hlap_wlim_zero, mul_zero, integral_zero, neg_zero]
  obtain ⟨c_w, hc_w⟩ := hw_const
  have hw_cross (k : ℕ) : (∃ x₁ : M, w (ψ₂ k) x₁ ≤ 0) ∧ (∃ x₂ : M, 0 ≤ w (ψ₂ k) x₂) := by
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ :=
      exists_le_zero_and_exists_ge_zero_of_continuity_mongeAmpere hσ₁ hn
        (ht₀_pos (ψ₁ (ψ₂ k))) (φ (ψ₂ k)) (hτ₀ (ψ₁ (ψ₂ k))) (hMA₀ (ψ₁ (ψ₂ k)))
    have hinv_nn : 0 ≤ ‖u (ψ₂ k)‖⁻¹ := inv_nonneg.mpr (hs_pos (ψ₂ k)).le
    refine ⟨⟨x₁, ?_⟩, ⟨x₂, ?_⟩⟩
    · change ‖u (ψ₂ k)‖⁻¹ * u (ψ₂ k) x₁ ≤ 0
      rw [ManifoldC2Alpha.ofSmooth_apply]
      exact mul_nonpos_of_nonneg_of_nonpos hinv_nn hx₁
    · change 0 ≤ ‖u (ψ₂ k)‖⁻¹ * u (ψ₂ k) x₂
      rw [ManifoldC2Alpha.ofSmooth_apply]
      exact mul_nonneg hinv_nn hx₂
  have hc_w_zero : c_w = 0 := by
    refine eq_zero_of_const_of_sign_crossing (f := fun k x ↦ w (ψ₂ k) x) ?_
      (fun k ↦ (w (ψ₂ k)).contMDiff_two.continuous) hw_cross
    refine squeeze_zero (fun _ ↦ c0Norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim)
    have hfun : (fun x : M ↦ w (ψ₂ k) x - c_w) =
        ((c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) - w_lim : ManifoldC2Alpha A α₀) : M → ℝ) := by
      funext x
      change w (ψ₂ k) x - c_w = (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) - w_lim) x
      rw [ManifoldC2Alpha.sub_apply, c2AlphaInclusion_apply, hc_w x]
    rw [hfun]
    exact (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) - w_lim).c0Norm_le_norm
  have hc0_w_lim : Tendsto (fun k ↦ c0Norm (w (ψ₂ k) : M → ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ c0Norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim)
    have hfun : (w (ψ₂ k) : M → ℝ) =
        ((c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) - w_lim : ManifoldC2Alpha A α₀) : M → ℝ) := by
      funext x
      change w (ψ₂ k) x = (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) - w_lim) x
      rw [ManifoldC2Alpha.sub_apply, c2AlphaInclusion_apply, hc_w x, hc_w_zero, sub_zero]
    rw [hfun]
    exact (c2AlphaInclusion A hα₀₁.le (w (ψ₂ k)) - w_lim).c0Norm_le_norm
  -- Global Schauder contradicts `‖w (ψ₂ k)‖ = 1`.
  obtain ⟨C_sch, hC_sch, hSchauder⟩ := exists_global_schauder_estimate A hα₁_pos hα₁_lt1
  have h1_le (k : ℕ) : (1 : ℝ) ≤
      C_sch * (‖kahlerLaplaceCLM hσ₁ A hα₁_lt1.le (w (ψ₂ k))‖ + c0Norm (w (ψ₂ k) : M → ℝ)) := by
    rw [← hw_norm (ψ₂ k)]
    exact hSchauder (w (ψ₂ k))
  have hsch_lim : Tendsto (fun k ↦
      C_sch * (‖kahlerLaplaceCLM hσ₁ A hα₁_lt1.le (w (ψ₂ k))‖ + c0Norm (w (ψ₂ k) : M → ℝ)))
      atTop (𝓝 0) := by
    have hlap_norm : Tendsto (fun k ↦ ‖kahlerLaplaceCLM hσ₁ A hα₁_lt1.le (w (ψ₂ k))‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (hlap_w_lim.comp hψ₂.tendsto_atTop).norm
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (hlap_norm.add hc0_w_lim)
  have h1_le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hsch_lim (Eventually.of_forall h1_le)
  linarith

end SmallTimeUnique

end BandoMabuchi
end TauCeti
