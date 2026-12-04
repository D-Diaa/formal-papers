/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SchauderEstimate

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smooth Approximation in `C^{0,α}` and Arzelà–Ascoli Compactness in `C^{2,α}`

Under standard Lean axioms, approximation and compactness tools on a compact smooth manifold `M`
equipped with a
`PrecompactAtlas E M`:
1. `exists_smooth_approx_c0Alpha`: every `f : ManifoldC0Alpha A α` (`0 < α ≤ 1`) is the uniform
   `C⁰` limit of smooth functions `f_k ∈ C^∞(M)` with bounded `ManifoldC0Alpha A α` norm.
2. `ManifoldC2Alpha.ofHigherHolder`: continuous linear inclusion
   `ManifoldC2Alpha A α' →L[ℝ] ManifoldC2Alpha A α` for `α ≤ α'`.
3. `exists_subseq_c2_tendsto_of_bounded_c2Alpha`: Arzelà–Ascoli extraction of a `C²`-convergent
   subsequence from any bounded sequence in `ManifoldC2Alpha A α` (`0 < α`), with limit in
   `ManifoldC2Alpha A α` satisfying the same norm bound.
4. `exists_subseq_tendsto_c2Alpha_of_bounded`: for `0 < α < α'`, every bounded sequence in
   `ManifoldC2Alpha A α'` has a subsequence converging in `ManifoldC2Alpha A α` norm.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Manifold NNReal Topology

namespace TauCeti
namespace BandoMabuchi

/-- Helper constructing a global `HolderWith` bound from a real-valued `dist` inequality. -/
theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {L α : ℝ≥0} {f : X → Y}
    (h : ∀ x y : X, dist (f x) (f y) ≤ (L : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith L α f :=
  holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ h x y)

/-- Helper bounding `(nnHolderNorm α f : ℝ)` from a pointwise `dist` inequality. -/
theorem nnHolderNorm_coe_le_of_forall {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α : ℝ≥0} {f : X → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ)) :
    (nnHolderNorm α f : ℝ) ≤ C := by
  have h1 : HolderWith C.toNNReal α f := holderWith_of_dist_le fun x y ↦ by
    rw [Real.coe_toNNReal C hC]; exact h x y
  have h2 : nnHolderNorm α f ≤ C.toNNReal :=
    ENNReal.coe_le_coe.1 (coe_nnHolderNorm_le_eHolderNorm.trans h1.eHolderNorm_le)
  exact (by exact_mod_cast h2 : (nnHolderNorm α f : ℝ) ≤ (C.toNNReal : ℝ)).trans_eq
    (Real.coe_toNNReal C hC)

/-- Helper bounding `‖f.toBoundedContinuousFunction‖` by `‖f‖`. -/
theorem bcf_norm_le_holderNorm {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} (f : HolderSpace α X F) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ := by
  rw [HolderSpace.norm_def]
  linarith [NNReal.coe_nonneg (nnHolderNorm α (f.toBoundedContinuousFunction : X → F))]

theorem nnHolderNorm_le_holderNorm {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} (f : HolderSpace α X F) :
    (nnHolderNorm α (f.toBoundedContinuousFunction : X → F) : ℝ) ≤ ‖f‖ := by
  rw [HolderSpace.norm_def]
  linarith [norm_nonneg f.toBoundedContinuousFunction]

theorem dist_le_holderNorm_mul_rpow {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ≥0} (f : HolderSpace α X F) (x y : X) :
    dist (f.toBoundedContinuousFunction x) (f.toBoundedContinuousFunction y) ≤
      (nnHolderNorm α (f.toBoundedContinuousFunction : X → F) : ℝ) * dist x y ^ (α : ℝ) :=
  f.memHolder.holderWith.dist_le x y

section SmoothApproximation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Smooth mollification on `EuclideanSpace ℝ (Fin d)` preserves global `α`-Hölder constants and
converges uniformly at rate `ε^α`. -/
private theorem exists_mollified_approx_euclidean {d : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) {g : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0} (hg : HolderWith L α g)
    {K : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hδ : 0 < δ)
    (hsupp : tsupport g ⊆ K) :
    ∀ k : ℕ, ∃ h : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ h ∧
      tsupport h ⊆ cthickening (δ / (2 * (k + 1 : ℝ))) K ∧
      HolderWith L α h ∧
      ∀ x, |h x - g x| ≤ (L : ℝ) * (δ / (2 * (k + 1 : ℝ))) ^ (α : ℝ) := by
  intro k
  let E' := EuclideanSpace ℝ (Fin d)
  let r : ℝ := δ / (2 * (k + 1 : ℝ))
  have hr : 0 < r := div_pos hδ (by positivity)
  let b : ContDiffBump (0 : E') := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let η : E' → ℝ := b.normed volume
  have hη_cd : ContDiff ℝ ∞ η := b.contDiff_normed
  have hη_cpt : HasCompactSupport η := b.hasCompactSupport_normed
  have hη_nn : ∀ y, 0 ≤ η y := fun y ↦ b.nonneg_normed y
  have hη_int : ∫ y, η y = 1 := b.integral_normed
  have hη_supp : tsupport η ⊆ closedBall 0 r := by
    rw [show η = b.normed volume from rfl, b.tsupport_normed_eq (μ := volume)]
  have hg_cont : Continuous g := hg.continuous hα0
  have hloc : LocallyIntegrable g volume := hg_cont.locallyIntegrable
  let h : E' → ℝ := g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η
  have hh_cd : ContDiff ℝ ∞ h := hη_cpt.contDiff_convolution_right _ hloc hη_cd
  have hh_eq : ∀ x, h x = ∫ y, g (x - y) * η y := fun x ↦ by
    have hflip := congr_fun
      (convolution_flip (L := ContinuousLinearMap.mul ℝ ℝ) (f := g) (g := η) (μ := volume)) x
    simp only [h] at hflip ⊢
    rw [← hflip, convolution_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm])
  have hh_supp : tsupport h ⊆ cthickening r K := by
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_cthickening
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine mem_cthickening_iff.2
      ((Metric.infEDist_le_edist_of_mem (hsupp (subset_closure hx))).trans ?_)
    rw [edist_dist]
    dsimp only
    rw [dist_self_add_left]
    have hyb : ‖y‖ ≤ r := by
      simpa [mem_closedBall_zero_iff] using hη_supp (subset_closure hy)
    exact ENNReal.ofReal_le_ofReal hyb
  have hint_shift : ∀ x : E', Integrable (fun y : E' ↦ g (x - y) * η y) volume := fun x ↦
    ((hg_cont.comp (continuous_const.sub continuous_id)).mul
      hη_cd.continuous).integrable_of_hasCompactSupport hη_cpt.mul_left
  have hh_hol : HolderWith L α h := holderWith_of_dist_le fun x₁ x₂ ↦ by
    rw [Real.dist_eq, hh_eq x₁, hh_eq x₂, ← integral_sub (hint_shift x₁) (hint_shift x₂)]
    have hsub : (fun y ↦ g (x₁ - y) * η y - g (x₂ - y) * η y) =
        fun y ↦ (g (x₁ - y) - g (x₂ - y)) * η y := by funext y; ring
    rw [hsub]
    calc |∫ y, (g (x₁ - y) - g (x₂ - y)) * η y|
        ≤ ∫ y, |(g (x₁ - y) - g (x₂ - y)) * η y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ((L : ℝ) * dist x₁ x₂ ^ (α : ℝ)) * η y := by
          refine integral_mono
            (((hg_cont.comp (continuous_const.sub continuous_id)).sub
              (hg_cont.comp (continuous_const.sub continuous_id))).mul hη_cd.continuous |>.abs
                |>.integrable_of_hasCompactSupport hη_cpt.mul_left.norm)
            (b.integrable_normed.const_mul _) fun y ↦ ?_
          rw [abs_mul, abs_of_nonneg (hη_nn y)]
          refine mul_le_mul_of_nonneg_right ?_ (hη_nn y)
          simpa only [Real.dist_eq, dist_sub_right] using hg.dist_le (x₁ - y) (x₂ - y)
      _ = (L : ℝ) * dist x₁ x₂ ^ (α : ℝ) := by rw [integral_const_mul, hη_int, mul_one]
  have hh_approx : ∀ x, |h x - g x| ≤ (L : ℝ) * r ^ (α : ℝ) := fun x ↦ by
    have hgx : g x = ∫ y, g x * η y := by rw [integral_const_mul, hη_int, mul_one]
    rw [hh_eq x, hgx, ← integral_sub (hint_shift x) (b.integrable_normed.const_mul (g x))]
    have hsub : (fun y ↦ g (x - y) * η y - g x * η y) =
        fun y ↦ (g (x - y) - g x) * η y := by funext y; ring
    rw [hsub]
    calc |∫ y, (g (x - y) - g x) * η y|
        ≤ ∫ y, |(g (x - y) - g x) * η y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ((L : ℝ) * r ^ (α : ℝ)) * η y := by
          refine integral_mono
            ((((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
              hη_cd.continuous).abs.integrable_of_hasCompactSupport hη_cpt.mul_left.norm)
            (b.integrable_normed.const_mul _) fun y ↦ ?_
          by_cases hy : y ∈ tsupport η
          · rw [abs_mul, abs_of_nonneg (hη_nn y)]
            refine mul_le_mul_of_nonneg_right ?_ (hη_nn y)
            have hd : dist (x - y) x ≤ r := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              simpa [mem_closedBall_zero_iff] using hη_supp hy
            have h1 : |g (x - y) - g x| ≤ (L : ℝ) * dist (x - y) x ^ (α : ℝ) := by
              simpa only [Real.dist_eq] using hg.dist_le (x - y) x
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg hd α.coe_nonneg) L.coe_nonneg)
          · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, abs_zero, mul_zero]
      _ = (L : ℝ) * r ^ (α : ℝ) := by rw [integral_const_mul, hη_int, mul_one]
  exact ⟨h, hh_cd, hh_supp, hh_hol, hh_approx⟩

/-- **Smooth approximation of `C^{0,α}(M)` functions**: for every `f : ManifoldC0Alpha A α`
(`0 < α ≤ 1`), there exist `B : ℝ` and `fseq : ℕ → C^∞(M, ℝ)` uniformly bounded in `C^{0,α}`
with `c0Norm (fseq k - f) → 0`. -/
theorem exists_smooth_approx_c0Alpha [CompactSpace M] [T2Space M]
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (f : ManifoldC0Alpha A α) :
    ∃ (B : ℝ) (fseq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      (∀ k, ‖ManifoldC0Alpha.ofSmooth A α hα1 (fseq k)‖ ≤ B) ∧
      Tendsto (fun k ↦ c0Norm (fun x ↦ fseq k x - f x)) atTop (𝓝 0) := by
  by_cases hN0 : A.N = 0
  · let z0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ 0, contMDiff_const⟩
    refine ⟨0, fun _ : ℕ ↦ z0, fun _ ↦ ?_, ?_⟩
    · refine (ManifoldC0Alpha.norm_le_iff le_rfl).2 fun i ↦ Fin.elim0 (hN0 ▸ i)
    · have h0 : (fun _ : ℕ ↦ c0Norm (fun x : M ↦ z0 x - f x)) = fun _ ↦ 0 :=
        funext fun _ ↦ le_antisymm (c0Norm_le_of_forall_abs_le le_rfl fun x ↦
          Fin.elim0 (hN0 ▸ A.chartIndex x)) (c0Norm_nonneg _)
      rw [h0]; exact tendsto_const_nhds
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have _ : Subsingleton E := Module.finrank_zero_iff.1 hdim0
    have hf_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f : M → ℝ) := fun x ↦ by
      have heq_src : {x} = (chartAt E x).source := Set.Subset.antisymm
        (Set.singleton_subset_iff.2 (mem_chart_source E x))
        (fun y hy ↦ (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _))
      have hopen : IsOpen ({x} : Set M) := by rw [heq_src]; exact (chartAt E x).open_source
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun y hy ↦ congr_arg f hy)
    let fS : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf_sm⟩
    refine ⟨‖f‖, fun _ ↦ fS, fun _ ↦ ?_, ?_⟩
    · have heq : ManifoldC0Alpha.ofSmooth A α hα1 fS = f :=
        ManifoldC0Alpha.ext fun x ↦ ManifoldC0Alpha.ofSmooth_apply A α hα1 fS x
      rw [heq]
    · have h0 : (fun _ : ℕ ↦ c0Norm (fun x : M ↦ fS x - f x)) = fun _ ↦ 0 :=
        funext fun _ ↦ le_antisymm (c0Norm_le_of_forall_abs_le le_rfl fun x ↦ by
          change |f x - f x| ≤ 0; simp) (c0Norm_nonneg _)
      rw [h0]; exact tendsto_const_nhds
  let d : ℕ := Module.finrank ℝ E
  let E' := EuclideanSpace ℝ (Fin d)
  let Φ : E' ≃L[ℝ] E :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv (Module.finBasis ℝ E)
      (Equiv.refl (Fin d))).toContinuousLinearEquiv
  have hΦ_pos : 0 < ‖(Φ : E' →L[ℝ] E)‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have h1 : Φ (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hdim0⟩ 1) = 0 := by
      simpa using congr_arg (fun L : E' →L[ℝ] E ↦ L _) h0
    have h2 := Φ.injective (h1.trans (map_zero Φ).symm)
    have h3 := congr_arg (fun v : E' ↦ v.ofLp ⟨0, Nat.pos_of_ne_zero hdim0⟩) h2
    simp at h3
  have hchi : ∀ i : Fin A.N, ∃ χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, 0 ≤ χ x) ∧
      (∀ x ∈ (A.chart i).source, A.chart i x ∈ A.innerClosedBall i → χ x = 1) ∧
      tsupport (χ : M → ℝ) ⊆
        (A.chart i).symm '' ball (A.center i) ((3 / 2 : ℝ) * A.rad i) := by
    intro i
    let K_in : Set E' := Φ ⁻¹' (A.innerClosedBall i)
    let U_out : Set E' := Φ ⁻¹' (ball (A.center i) ((3 / 2 : ℝ) * A.rad i))
    have hKin_comp : IsCompact K_in := by
      have heq : K_in = Φ.symm '' A.innerClosedBall i := by
        ext ξ; constructor
        · intro h; exact ⟨Φ ξ, h, Φ.symm_apply_apply ξ⟩
        · rintro ⟨y, hy, rfl⟩; simpa only [K_in, mem_preimage, Φ.apply_symm_apply] using hy
      rw [heq]
      exact (isCompact_closedBall (A.center i) (A.rad i)).image Φ.symm.continuous
    have hUout_open : IsOpen U_out := isOpen_ball.preimage Φ.continuous
    have hKin_sub : K_in ⊆ U_out := fun ξ hξ ↦
      closedBall_subset_ball (by linarith [A.rad_pos i]) hξ
    obtain ⟨ζ, hζ_cd, hζ_01, hζ_1, hζ_cpt, hζ_supp⟩ :=
      hKin_comp.exists_contDiff_cutoff hUout_open hKin_sub
    have hcomp_cd : ContDiff ℝ ∞ (fun y : E ↦ ζ (Φ.symm y)) := hζ_cd.comp Φ.symm.contDiff
    have hcomp_cpt : HasCompactSupport (fun y : E ↦ ζ (Φ.symm y)) :=
      hζ_cpt.comp_homeomorph Φ.symm.toHomeomorph
    have hcomp_supp : tsupport (fun y : E ↦ ζ (Φ.symm y)) ⊆ (A.chart i).target :=
      fun y hy ↦ by
      have hmem := tsupport_comp_subset_preimage ζ Φ.symm.continuous hy
      have h32 : y ∈ ball (A.center i) ((3 / 2 : ℝ) * A.rad i) := by
        simpa [U_out] using hζ_supp hmem
      exact A.closedBall_two_subset_target i
        (ball_subset_closedBall (ball_subset_ball (by linarith [A.rad_pos i]) h32))
    obtain ⟨χFun, hχ_cd, _, hχ_supp, hχ_eq⟩ :=
      TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq hcomp_cd hcomp_cpt hcomp_supp
    have hχ_nn : ∀ x, 0 ≤ χFun x := fun x ↦ by
      by_cases hx : x ∈ tsupport χFun
      · obtain ⟨y, hy, rfl⟩ := hχ_supp hx
        rw [hχ_eq y (hcomp_supp hy)]; exact (hζ_01 (mem_range_self _)).1
      · rw [image_eq_zero_of_notMem_tsupport hx]
    have hχ_one : ∀ x ∈ (A.chart i).source,
        A.chart i x ∈ A.innerClosedBall i → χFun x = 1 := by
      intro x hxs hxb
      have h1 := hχ_eq (A.chart i x) ((A.chart i).map_source hxs)
      rw [(A.chart i).left_inv hxs] at h1
      rw [h1]
      exact interior_subset (hζ_1 (by simpa [K_in] using hxb))
    have hχ_supp_32 : tsupport χFun ⊆
        (A.chart i).symm '' ball (A.center i) ((3 / 2 : ℝ) * A.rad i) := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hχ_supp hx
      have hmem := tsupport_comp_subset_preimage ζ Φ.symm.continuous hy
      exact ⟨y, by simpa [U_out] using hζ_supp hmem, rfl⟩
    exact ⟨⟨χFun, hχ_cd⟩, hχ_nn, hχ_one, hχ_supp_32⟩
  choose χ hχ_nn hχ_one hχ_supp using hchi
  let sumχ : M → ℝ := fun x ↦ ∑ i : Fin A.N, χ i x
  have hsumχ_ge : ∀ x : M, 1 ≤ sumχ x := fun x ↦ by
    have h1 : χ (A.chartIndex x) x = 1 :=
      hχ_one (A.chartIndex x) x (A.mem_source_chartIndex x) (A.mem_innerClosedBall_chartIndex x)
    rw [← h1]
    exact Finset.single_le_sum (fun i _ ↦ hχ_nn i x) (Finset.mem_univ _)
  have hsumχ_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ sumχ :=
    ContMDiff.sum fun i _ ↦ (χ i).contMDiff
  let ρ : Fin A.N → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun i ↦
    ⟨fun x ↦ χ i x / sumχ x, by
      have hinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ (sumχ x)⁻¹) := fun x ↦
        (contDiffAt_inv ℝ (lt_of_lt_of_le zero_lt_one (hsumχ_ge x)).ne').contMDiffAt.comp x
          (hsumχ_cd x)
      exact ((χ i).contMDiff.mul hinv).congr fun x ↦ (div_eq_mul_inv (χ i x) (sumχ x)).symm⟩
  have hρ_sum : ∀ x : M, ∑ i : Fin A.N, ρ i x = 1 := fun x ↦ by
    change ∑ i : Fin A.N, χ i x / sumχ x = 1
    rw [← Finset.sum_div, div_self (lt_of_lt_of_le zero_lt_one (hsumχ_ge x)).ne']
  have hρ_supp : ∀ i : Fin A.N,
      tsupport (ρ i : M → ℝ) ⊆
        (A.chart i).symm '' ball (A.center i) ((3 / 2 : ℝ) * A.rad i) :=
    fun i ↦ by
      have hsub : tsupport (ρ i : M → ℝ) ⊆ tsupport (χ i : M → ℝ) := by
        have heq : (ρ i : M → ℝ) = fun x ↦ χ i x * (sumχ x)⁻¹ := by
          funext x; exact div_eq_mul_inv (χ i x) (sumχ x)
        rw [heq]; exact tsupport_mul_subset_left
      exact hsub.trans (hχ_supp i)
  have hpiece : ∀ i : Fin A.N,
      ∃ (Bi : ℝ) (gi_seq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      (∀ k, ‖ManifoldC0Alpha.ofSmooth A α hα1 (gi_seq k)‖ ≤ Bi) ∧
      Tendsto (fun k ↦ c0Norm (fun x ↦ gi_seq k x - ρ i x * f x)) atTop (𝓝 0) := by
    intro i
    obtain ⟨Kf, hKf⟩ := ManifoldC0Alpha.exists_holderOnWith_outerClosedBall A hα1 i
    have hf_hol := hKf f
    have hρ_chart : ContDiffOn ℝ ∞ (fun y : E ↦ ρ i ((A.chart i).symm y))
        (A.chart i).target :=
      contMDiffOn_iff_contDiffOn.mp ((ρ i).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)))
    let gE : E → ℝ := Set.indicator (A.chart i).target
      (fun y ↦ ρ i ((A.chart i).symm y) * f ((A.chart i).symm y))
    have hgE_supp : tsupport gE ⊆ closedBall (A.center i) ((3 / 2 : ℝ) * A.rad i) := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
      have hyt : y ∈ (A.chart i).target := by
        by_contra hnt; exact hy (Set.indicator_of_notMem hnt _)
      have hρne : ρ i ((A.chart i).symm y) ≠ 0 := fun h0 ↦
        hy (by simp only [gE, Set.indicator_of_mem hyt, h0, zero_mul])
      obtain ⟨y', hy', hEq⟩ := hρ_supp i (subset_tsupport _ hρne)
      have hy't : y' ∈ (A.chart i).target := A.closedBall_two_subset_target i
        (ball_subset_closedBall (ball_subset_ball (by linarith [A.rad_pos i]) hy'))
      have hyeq : y' = y := by
        have := congr_arg (A.chart i) hEq
        rwa [(A.chart i).right_inv hy't, (A.chart i).right_inv hyt] at this
      rw [← hyeq]; exact ball_subset_closedBall hy'
    have hgE_hol_outer : ∃ L0 : ℝ≥0, HolderOnWith L0 α gE (A.outerClosedBall i) := by
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall (A.center i) (2 * A.rad i))
        |>.exists_bound_of_continuousOn
        ((hρ_chart.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target _) (by simp)).mono
          (A.closedBall_two_subset_target i))
      have hlip : LipschitzOnWith M1.toNNReal (fun y ↦ ρ i ((A.chart i).symm y))
          (A.outerClosedBall i) :=
        (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun y hy ↦ (hρ_chart.contDiffAt ((isOpen_extChartAt_target _).mem_nhds
            (A.closedBall_two_subset_target i hy))).differentiableAt (by simp))
          fun y hy ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm]
            exact (hM1 y hy).trans (Real.le_coe_toNNReal _)
      have hdiam : ∀ y ∈ A.outerClosedBall i, ∀ z ∈ A.outerClosedBall i,
          dist y z ≤ 4 * A.rad i := fun y hy z hz ↦ by
        linarith [mem_closedBall.1 hy, mem_closedBall.1 hz, dist_triangle_right y z (A.center i)]
      let Lρ : ℝ≥0 := M1.toNNReal * (4 * A.rad i).toNNReal ^ (1 - (α : ℝ))
      have hLρ : HolderOnWith Lρ α (fun y ↦ ρ i ((A.chart i).symm y)) (A.outerClosedBall i) :=
        HolderOnWith.of_dist_le fun y hy z hz ↦ by
          by_cases hyz : y = z
          · subst hyz; rw [dist_self]; positivity
          · have hpos : 0 < dist y z := dist_pos.2 hyz
            have hpow : dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            have h2 : dist y z ^ (1 - (α : ℝ)) ≤ (4 * A.rad i) ^ (1 - (α : ℝ)) :=
              Real.rpow_le_rpow dist_nonneg (hdiam y hy z hz)
                (sub_nonneg.2 (by exact_mod_cast hα1))
            have hcoe : ((4 * A.rad i).toNNReal : ℝ) = 4 * A.rad i :=
              Real.coe_toNNReal _ (by linarith [A.rad_pos i])
            have hlip' : dist (ρ i ((A.chart i).symm y)) (ρ i ((A.chart i).symm z)) ≤
                (M1.toNNReal : ℝ) * dist y z := by
              simpa only [NNReal.coe_mul] using hlip.dist_le_mul y hy z hz
            calc dist (ρ i ((A.chart i).symm y)) (ρ i ((A.chart i).symm z))
                ≤ (M1.toNNReal : ℝ) * dist y z := hlip'
              _ = (M1.toNNReal : ℝ) * (dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) := by
                  exact congr_arg ((M1.toNNReal : ℝ) * ·) hpow
              _ ≤ (M1.toNNReal : ℝ) *
                    ((4 * A.rad i) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) := by gcongr
              _ = (Lρ : ℝ) * dist y z ^ (α : ℝ) := by
                  simp only [Lρ, NNReal.coe_mul, NNReal.coe_rpow, hcoe]; ring
      obtain ⟨Mρ, hMρ⟩ := (isCompact_closedBall (A.center i) (2 * A.rad i))
        |>.exists_bound_of_continuousOn
        (hρ_chart.continuousOn.mono (A.closedBall_two_subset_target i))
      have hMρ_nn : ∀ y ∈ A.outerClosedBall i,
          |ρ i ((A.chart i).symm y)| ≤ Mρ.toNNReal := fun y hy ↦ by
        have h1 : |ρ i ((A.chart i).symm y)| ≤ Mρ := by simpa [Real.norm_eq_abs] using hMρ y hy
        exact h1.trans (Real.le_coe_toNNReal _)
      refine ⟨Mρ.toNNReal * (Kf * ‖f‖₊) + ‖f‖₊ * Lρ,
        HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have hyt := A.closedBall_two_subset_target i hy
      have hzt := A.closedBall_two_subset_target i hz
      simp only [gE, Set.indicator_of_mem hyt, Set.indicator_of_mem hzt, Real.dist_eq]
      have hsplit : ρ i ((A.chart i).symm y) * f ((A.chart i).symm y) -
          ρ i ((A.chart i).symm z) * f ((A.chart i).symm z) =
          ρ i ((A.chart i).symm y) * (f ((A.chart i).symm y) - f ((A.chart i).symm z)) +
          (ρ i ((A.chart i).symm y) - ρ i ((A.chart i).symm z)) *
            f ((A.chart i).symm z) := by ring
      rw [hsplit]
      have h1 : |f ((A.chart i).symm y) - f ((A.chart i).symm z)| ≤
          ((Kf * ‖f‖₊ : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by
        have hd := hf_hol.dist_le hy hz
        simpa only [Function.comp_apply, Real.dist_eq, NNReal.coe_mul, coe_nnNorm] using hd
      have h2 : |ρ i ((A.chart i).symm y) - ρ i ((A.chart i).symm z)| ≤
          (Lρ : ℝ) * dist y z ^ (α : ℝ) := by
        simpa [Real.dist_eq] using hLρ.dist_le hy hz
      calc |ρ i ((A.chart i).symm y) * (f ((A.chart i).symm y) - f ((A.chart i).symm z)) +
              (ρ i ((A.chart i).symm y) - ρ i ((A.chart i).symm z)) * f ((A.chart i).symm z)|
          ≤ |ρ i ((A.chart i).symm y)| * |f ((A.chart i).symm y) - f ((A.chart i).symm z)| +
            |ρ i ((A.chart i).symm y) - ρ i ((A.chart i).symm z)| * |f ((A.chart i).symm z)| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ Mρ.toNNReal * (((Kf * ‖f‖₊ : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ)) +
            ((Lρ : ℝ) * dist y z ^ (α : ℝ)) * ‖f‖₊ := by
              gcongr
              · exact hMρ_nn y hy
              · exact f.abs_apply_le_norm _
        _ = _ := by push_cast; ring
    obtain ⟨L0, hL0⟩ := hgE_hol_outer
    obtain ⟨M0_r, hM0_r⟩ := (isCompact_closedBall (A.center i) (2 * A.rad i))
      |>.exists_bound_of_continuousOn
      (hL0.continuousOn hα0)
    let M0 : ℝ≥0 := M0_r.toNNReal
    have hM0 : ∀ y : E, |gE y| ≤ M0 := fun y ↦ by
      by_cases hy : y ∈ A.outerClosedBall i
      · have h1 : |gE y| ≤ M0_r := by simpa [Real.norm_eq_abs] using hM0_r y hy
        exact h1.trans (Real.le_coe_toNNReal _)
      · have h0 : gE y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hy (closedBall_subset_closedBall (by linarith [A.rad_pos i]) (hgE_supp h))
        rw [h0, abs_zero]; exact NNReal.coe_nonneg _
    let Lg : ℝ≥0 := max L0 (M0 / ((A.rad i / 2).toNNReal ^ (α : ℝ)))
    have hbd_far : ∀ y z : E, y ∈ tsupport gE → z ∉ A.outerClosedBall i →
        |gE y| ≤ (Lg : ℝ) * dist y z ^ (α : ℝ) := fun y z hys hz ↦ by
      have hdist : A.rad i / 2 ≤ dist y z := by
        have h1 : dist y (A.center i) ≤ (3 / 2 : ℝ) * A.rad i := mem_closedBall.1 (hgE_supp hys)
        have h2 : 2 * A.rad i < dist z (A.center i) := not_le.1 (mt mem_closedBall.2 hz)
        linarith [dist_triangle z y (A.center i), dist_comm y z]
      have hpow : (A.rad i / 2) ^ (α : ℝ) ≤ dist y z ^ (α : ℝ) :=
        Real.rpow_le_rpow (by linarith [A.rad_pos i]) hdist α.coe_nonneg
      have hpos : 0 < (A.rad i / 2) ^ (α : ℝ) :=
        Real.rpow_pos_of_pos (by linarith [A.rad_pos i]) _
      have hcoe : ((A.rad i / 2).toNNReal : ℝ) = A.rad i / 2 :=
        Real.coe_toNNReal _ (by linarith [A.rad_pos i])
      calc |gE y| ≤ (M0 : ℝ) := hM0 y
        _ = (M0 : ℝ) / (A.rad i / 2) ^ (α : ℝ) * (A.rad i / 2) ^ (α : ℝ) := by
            rw [div_mul_cancel₀ _ hpos.ne']
        _ ≤ (M0 : ℝ) / (A.rad i / 2) ^ (α : ℝ) * dist y z ^ (α : ℝ) := by gcongr
        _ ≤ (Lg : ℝ) * dist y z ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : ((M0 / ((A.rad i / 2).toNNReal ^ (α : ℝ)) : ℝ≥0) : ℝ) ≤ Lg := by
              exact_mod_cast le_max_right L0 _
            simpa [hcoe] using hle
    have hgE_global : HolderWith Lg α gE := holderWith_of_dist_le fun y z ↦ by
      by_cases hy : y ∈ A.outerClosedBall i
      · by_cases hz : z ∈ A.outerClosedBall i
        · exact (hL0.dist_le hy hz).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left L0 _) (by positivity))
        · have hz0 : gE z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hz (closedBall_subset_closedBall (by linarith [A.rad_pos i]) (hgE_supp h))
          by_cases hys : y ∈ tsupport gE
          · rw [Real.dist_eq, hz0, sub_zero]; exact hbd_far y z hys hz
          · rw [image_eq_zero_of_notMem_tsupport hys, hz0, dist_self]; positivity
      · have hy0 : gE y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hy (closedBall_subset_closedBall (by linarith [A.rad_pos i]) (hgE_supp h))
        by_cases hzs : z ∈ tsupport gE
        · rw [Real.dist_eq, hy0, zero_sub, abs_neg, dist_comm]; exact hbd_far z y hzs hy
        · rw [hy0, image_eq_zero_of_notMem_tsupport hzs, dist_self]; positivity
    let g' : E' → ℝ := gE ∘ Φ
    let L' : ℝ≥0 := Lg * ‖(Φ : E' →L[ℝ] E)‖₊ ^ (α : ℝ)
    have hg'_hol : HolderWith L' α g' := holderWith_of_dist_le fun ξ₁ ξ₂ ↦ by
      have h2 : dist (Φ ξ₁) (Φ ξ₂) ≤ ‖(Φ : E' →L[ℝ] E)‖ * dist ξ₁ ξ₂ := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact (Φ : E' →L[ℝ] E).le_opNorm _
      have h3 : dist (Φ ξ₁) (Φ ξ₂) ^ (α : ℝ) ≤
          ‖(Φ : E' →L[ℝ] E)‖ ^ (α : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
        rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
        exact Real.rpow_le_rpow dist_nonneg h2 α.coe_nonneg
      calc dist (g' ξ₁) (g' ξ₂) ≤ (Lg : ℝ) * dist (Φ ξ₁) (Φ ξ₂) ^ (α : ℝ) :=
            hgE_global.dist_le (Φ ξ₁) (Φ ξ₂)
        _ ≤ (Lg : ℝ) * (‖(Φ : E' →L[ℝ] E)‖ ^ (α : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ)) := by
              gcongr
        _ = (L' : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ) := by push_cast [L']; ring
    let K' : Set E' := Φ ⁻¹' closedBall (A.center i) ((3 / 2 : ℝ) * A.rad i)
    have hg'_supp : tsupport g' ⊆ K' := fun ξ hξ ↦
      hgE_supp (tsupport_comp_subset_preimage gE Φ.continuous hξ)
    let δ : ℝ := (A.rad i / 4) / ‖(Φ : E' →L[ℝ] E)‖
    have hδ : 0 < δ := div_pos (by linarith [A.rad_pos i]) hΦ_pos
    choose hseq hh_cd hh_supp hh_hol hh_approx using
      exists_mollified_approx_euclidean hα0 hg'_hol hδ hg'_supp
    have hpush : ∀ k : ℕ, ∃ gM : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        tsupport (gM : M → ℝ) ⊆
          (A.chart i).symm '' closedBall (A.center i) ((7 / 4 : ℝ) * A.rad i) ∧
        (∀ y ∈ (A.chart i).target, gM ((A.chart i).symm y) = hseq k (Φ.symm y)) := by
      intro k
      have hcd_k : ContDiff ℝ ∞ (fun y : E ↦ hseq k (Φ.symm y)) :=
        (hh_cd k).comp Φ.symm.contDiff
      have hK'_comp : IsCompact K' := by
        have heq : K' = Φ.symm '' closedBall (A.center i) ((3 / 2 : ℝ) * A.rad i) := by
          ext ξ; constructor
          · intro h; exact ⟨Φ ξ, h, Φ.symm_apply_apply ξ⟩
          · rintro ⟨y, hy, rfl⟩; simpa only [K', mem_preimage, Φ.apply_symm_apply] using hy
        rw [heq]
        exact (isCompact_closedBall _ _).image Φ.symm.continuous
      have hK'_ne : K'.Nonempty := ⟨Φ.symm (A.center i), by
        change Φ (Φ.symm (A.center i)) ∈ closedBall (A.center i) ((3 / 2 : ℝ) * A.rad i)
        rw [Φ.apply_symm_apply]; exact mem_closedBall_self (by linarith [A.rad_pos i])⟩
      have hct_sub : cthickening (δ / (2 * (k + 1 : ℝ))) K' ⊆
          Φ ⁻¹' closedBall (A.center i) ((7 / 4 : ℝ) * A.rad i) := fun ξ hξ ↦ by
        have hinf : Metric.infDist ξ K' ≤ δ / (2 * (k + 1 : ℝ)) := by
          rw [Metric.infDist,
            ← ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / (2 * (k + 1 : ℝ)))]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.1 hξ)
        obtain ⟨ζ, hζK, hdist⟩ := hK'_comp.exists_infDist_eq_dist hK'_ne ξ
        have hstep : dist (Φ ξ) (Φ ζ) ≤ A.rad i / 4 := by
          calc dist (Φ ξ) (Φ ζ) ≤ ‖(Φ : E' →L[ℝ] E)‖ * dist ξ ζ := by
                rw [dist_eq_norm, dist_eq_norm, ← map_sub]
                exact (Φ : E' →L[ℝ] E).le_opNorm _
            _ ≤ ‖(Φ : E' →L[ℝ] E)‖ * (δ / (2 * (k + 1 : ℝ))) := by
                rw [← hdist]; exact mul_le_mul_of_nonneg_left hinf (norm_nonneg _)
            _ ≤ ‖(Φ : E' →L[ℝ] E)‖ * δ :=
                mul_le_mul_of_nonneg_left (div_le_self hδ.le (by linarith)) (norm_nonneg _)
            _ = A.rad i / 4 := mul_div_cancel₀ _ hΦ_pos.ne'
        have hζb : dist (Φ ζ) (A.center i) ≤ (3 / 2 : ℝ) * A.rad i := mem_closedBall.1 hζK
        change dist (Φ ξ) (A.center i) ≤ (7 / 4 : ℝ) * A.rad i
        linarith [dist_triangle (Φ ξ) (Φ ζ) (A.center i)]
      have hsupp_E : tsupport (fun y : E ↦ hseq k (Φ.symm y)) ⊆
          closedBall (A.center i) ((7 / 4 : ℝ) * A.rad i) := fun y hy ↦ by
        have h1 :=
          hct_sub (hh_supp k (tsupport_comp_subset_preimage (hseq k) Φ.symm.continuous hy))
        simpa [Φ.apply_symm_apply] using h1
      have hcpt_E : HasCompactSupport (fun y : E ↦ hseq k (Φ.symm y)) :=
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp_E
      have hsupp_t : tsupport (fun y : E ↦ hseq k (Φ.symm y)) ⊆ (A.chart i).target :=
        hsupp_E.trans ((closedBall_subset_closedBall (by linarith [A.rad_pos i])).trans
          (A.closedBall_two_subset_target i))
      obtain ⟨gFun, hg_cd, _, hg_supp, hg_eq⟩ :=
        TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq hcd_k hcpt_E hsupp_t
      exact ⟨⟨gFun, hg_cd⟩, hg_supp.trans (Set.image_mono hsupp_E), hg_eq⟩
    choose gi_seq hgi_supp hgi_eq using hpush
    have hconv :
        Tendsto (fun k ↦ c0Norm (fun x ↦ gi_seq k x - ρ i x * f x)) atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ, c0Norm (fun x ↦ gi_seq k x - ρ i x * f x) ≤
          (L' : ℝ) * (δ / (2 * (k + 1 : ℝ))) ^ (α : ℝ) := fun k ↦ by
        refine c0Norm_le_of_forall_abs_le (by positivity) fun x ↦ ?_
        by_cases hxs : x ∈ (A.chart i).source
        · have hyt : A.chart i x ∈ (A.chart i).target := (A.chart i).map_source hxs
          have h1 := hgi_eq k (A.chart i x) hyt
          have hli : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv hxs
          rw [hli] at h1
          have h2 : g' (Φ.symm (A.chart i x)) = ρ i x * f x := by
            change Set.indicator (A.chart i).target
              (fun y ↦ ρ i ((A.chart i).symm y) * f ((A.chart i).symm y))
              (Φ (Φ.symm (A.chart i x))) = ρ i x * f x
            rw [Φ.apply_symm_apply, Set.indicator_of_mem hyt, hli]
          rw [h1, ← h2]
          exact hh_approx k (Φ.symm (A.chart i x))
        · have h1 : gi_seq k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
            obtain ⟨y, hy, rfl⟩ := hgi_supp k h
            exact hxs ((A.chart i).map_target (A.closedBall_two_subset_target i
              (closedBall_subset_closedBall (by linarith [A.rad_pos i]) hy)))
          have h2 : ρ i x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
            obtain ⟨y, hy, rfl⟩ := hρ_supp i h
            exact hxs ((A.chart i).map_target (A.closedBall_two_subset_target i
              (ball_subset_closedBall (ball_subset_ball (by linarith [A.rad_pos i]) hy))))
          rw [h1, h2, zero_mul, sub_zero, abs_zero]; positivity
      refine squeeze_zero (fun _ ↦ c0Norm_nonneg _) hbound ?_
      have ht0 : Tendsto (fun k : ℕ ↦ δ / (2 * (k + 1 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by positivity : (0 : ℝ) < 2))
        simpa only [div_eq_mul_inv, mul_zero] using h1.const_mul δ
      have htp :
          Tendsto (fun k : ℕ ↦ (δ / (2 * (k + 1 : ℝ))) ^ (α : ℝ)) atTop (𝓝 0) := by
        have h := ((Real.continuous_rpow_const α.coe_nonneg).tendsto 0).comp ht0
        rwa [Real.zero_rpow (by exact_mod_cast hα0.ne')] at h
      simpa only [mul_zero] using htp.const_mul (L' : ℝ)
    -- Uniform `C^{0,α}` norm bound across ALL charts `j : Fin A.N`.
    have hnorm_j : ∀ j : Fin A.N, ∃ Bj : ℝ, ∀ k : ℕ,
        ‖(ManifoldC0Alpha.ofSmooth A α hα1 (gi_seq k)).chartVal j‖ ≤ Bj := by
      intro j
      let K_i : Set M := (A.chart i).symm '' closedBall (A.center i) ((7 / 4 : ℝ) * A.rad i)
      let K_j : Set M := (A.chart j).symm '' A.innerClosedBall j
      have hKi_sub : closedBall (A.center i) ((7 / 4 : ℝ) * A.rad i) ⊆ (A.chart i).target :=
        (closedBall_subset_closedBall (by linarith [A.rad_pos i])).trans
          (A.closedBall_two_subset_target i)
      have hKi_comp : IsCompact K_i :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extChartAt_symm (A.pt i)).mono hKi_sub)
      have hKj_comp : IsCompact K_j :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extChartAt_symm (A.pt j)).mono (A.innerClosedBall_subset_target j))
      let M_gi : ℝ := (M0 : ℝ) + (L' : ℝ) * δ ^ (α : ℝ)
      have hgi_c0 : ∀ k (x : M), |gi_seq k x| ≤ M_gi := fun k x ↦ by
        by_cases hxs : x ∈ (A.chart i).source
        · have hyt := (A.chart i).map_source hxs
          have h1 := hgi_eq k (A.chart i x) hyt
          rw [(A.chart i).left_inv hxs] at h1
          have h2 := hh_approx k (Φ.symm (A.chart i x))
          have h3 : |g' (Φ.symm (A.chart i x))| ≤ M0 := by
            simpa only [g', Function.comp_apply, Φ.apply_symm_apply] using hM0 (A.chart i x)
          have h4 : (δ / (2 * (k + 1 : ℝ))) ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
            Real.rpow_le_rpow (by positivity) (div_le_self hδ.le (by linarith)) α.coe_nonneg
          have h5 : |hseq k (Φ.symm (A.chart i x))| ≤ |g' (Φ.symm (A.chart i x))| +
              |hseq k (Φ.symm (A.chart i x)) - g' (Φ.symm (A.chart i x))| := by
            simpa using abs_add_le (g' (Φ.symm (A.chart i x)))
              (hseq k (Φ.symm (A.chart i x)) - g' (Φ.symm (A.chart i x)))
          rw [h1]; nlinarith [mul_le_mul_of_nonneg_left h4 L'.coe_nonneg]
        · have h1 : gi_seq k x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
            obtain ⟨y, hy, rfl⟩ := hgi_supp k h
            exact hxs ((A.chart i).map_target (hKi_sub hy))
          rw [h1, abs_zero]; positivity
      let S_ov : Set E := A.chart j '' (K_j ∩ K_i)
      by_cases hSov : S_ov.Nonempty
      · let U_tr : Set E := (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source
        have hUtr_open : IsOpen U_tr :=
          (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt j)).isOpen_inter_preimage
            (isOpen_extChartAt_target (A.pt j))
            (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (A.pt i))
        have hSov_comp : IsCompact S_ov :=
          (hKj_comp.inter_right hKi_comp.isClosed).image_of_continuousOn
            ((continuousOn_extChartAt _).mono fun x hx ↦ by
              obtain ⟨y, hy, rfl⟩ := hx.1
              exact (A.chart j).map_target (A.innerClosedBall_subset_target j hy))
        have hSov_sub : S_ov ⊆ U_tr := by
          rintro y ⟨x, ⟨⟨y0, hy0, rfl⟩, ⟨z0, hz0, hEq⟩⟩, hyx⟩
          have hy0t := A.innerClosedBall_subset_target j hy0
          rw [(A.chart j).right_inv hy0t] at hyx; subst hyx
          refine ⟨hy0t, ?_⟩
          change (A.chart j).symm y0 ∈ (A.chart i).source
          rw [← hEq]; exact (A.chart i).map_target (hKi_sub hz0)
        have hball_tr : ∀ y : E, ∃ r > 0, ∃ Ltr : ℝ≥0,
            y ∈ S_ov → closedBall y r ⊆ U_tr ∧
              LipschitzOnWith Ltr ((A.chart i) ∘ (A.chart j).symm) (closedBall y r) := by
          intro y
          by_cases hy : y ∈ S_ov
          · obtain ⟨r, hr, hru⟩ :=
              nhds_basis_closedBall.mem_iff.1 (hUtr_open.mem_nhds (hSov_sub hy))
            have htr_cd : ContDiffOn ℝ ∞ ((A.chart i) ∘ (A.chart j).symm) U_tr :=
              contMDiffOn_iff_contDiffOn.mp
                ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := A.pt i)).comp
                  ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt j)).mono inter_subset_left)
                  (fun z hz ↦ by
                    change (A.chart j).symm z ∈ (chartAt E (A.pt i)).source
                    rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact hz.2))
            obtain ⟨Mtr, hMtr⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn
              ((htr_cd.continuousOn_fderiv_of_isOpen hUtr_open (by simp)).mono hru)
            refine ⟨r, hr, Mtr.toNNReal, fun _ ↦ ⟨hru,
              (convex_closedBall y r).lipschitzOnWith_of_nnNorm_fderiv_le
                (fun z hz ↦
                  (htr_cd.contDiffAt (hUtr_open.mem_nhds (hru hz))).differentiableAt (by simp))
                fun z hz ↦ by
                  rw [← NNReal.coe_le_coe, coe_nnNorm]
                  exact (hMtr z hz).trans (Real.le_coe_toNNReal _)⟩⟩
          · exact ⟨1, zero_lt_one, 0, fun h ↦ absurd h hy⟩
        choose r_tr hr_tr L_tr htr_prop using hball_tr
        obtain ⟨s_set, hs_sub_set, hs_fin, hs_cov_set⟩ := hSov_comp.elim_finite_subcover_image
          (c := fun y ↦ ball y (r_tr y / 2))
          (fun y _ ↦ isOpen_ball)
          (fun y hy ↦ Set.mem_biUnion hy (mem_ball_self (half_pos (hr_tr y))))
        let s_fin : Finset E := hs_fin.toFinset
        have hs_sub : ∀ y ∈ s_fin, y ∈ S_ov :=
          fun y hy ↦ hs_sub_set (hs_fin.mem_toFinset.1 hy)
        have hs_cov : S_ov ⊆ ⋃ y ∈ s_fin, ball y (r_tr y / 2) := fun y hy ↦ by
          obtain ⟨y₀, hy₀s, hay₀⟩ := Set.mem_iUnion₂.1 (hs_cov_set hy)
          exact Set.mem_iUnion₂.2 ⟨y₀, hs_fin.mem_toFinset.2 hy₀s, hay₀⟩
        have hs_ne : s_fin.Nonempty := by
          obtain ⟨y, hy⟩ := hSov
          obtain ⟨y₀, hy₀s, _⟩ := Set.mem_iUnion₂.1 (hs_cov hy)
          exact ⟨y₀, hy₀s⟩
        let ρ_min : ℝ := s_fin.inf' hs_ne (fun y ↦ r_tr y / 2)
        have hρmin_pos : 0 < ρ_min :=
          (Finset.lt_inf'_iff hs_ne).2 fun y _ ↦ half_pos (hr_tr y)
        let L_max : ℝ≥0 := s_fin.sup' hs_ne L_tr
        let C_hol : ℝ := max (2 * M_gi / ρ_min ^ (α : ℝ))
          ((L' : ℝ) * (‖(Φ.symm : E →L[ℝ] E')‖ * (L_max : ℝ)) ^ (α : ℝ))
        refine ⟨M_gi + C_hol, fun k ↦ ?_⟩
        rw [HolderSpace.norm_def]
        have hval_eval : ∀ y : ↥(A.innerClosedBall j),
            HolderSpace.toBoundedContinuousFunction
              ((ManifoldC0Alpha.ofSmooth A α hα1 (gi_seq k)).chartVal j) y =
              gi_seq k ((A.chart j).symm y.1) := fun y ↦ by
          rw [HolderSpace.toBoundedContinuousFunction_apply, ManifoldC0Alpha.chartVal_apply,
            ManifoldC0Alpha.ofSmooth_apply]
        refine add_le_add ?_ ?_
        · refine BoundedContinuousFunction.norm_le (by positivity) |>.2 fun y ↦ ?_
          rw [hval_eval y, Real.norm_eq_abs]; exact hgi_c0 k ((A.chart j).symm y.1)
        · refine nnHolderNorm_coe_le_of_forall (by positivity) fun y z ↦ ?_
          rw [hval_eval y, hval_eval z, Real.dist_eq]
          change |gi_seq k ((A.chart j).symm y.1) - gi_seq k ((A.chart j).symm z.1)| ≤
            C_hol * dist y.1 z.1 ^ (α : ℝ)
          by_cases hfar : ρ_min ≤ dist y.1 z.1
          · have hpow : ρ_min ^ (α : ℝ) ≤ dist y.1 z.1 ^ (α : ℝ) :=
              Real.rpow_le_rpow hρmin_pos.le hfar α.coe_nonneg
            have hpos : 0 < ρ_min ^ (α : ℝ) := Real.rpow_pos_of_pos hρmin_pos _
            have habs : |gi_seq k ((A.chart j).symm y.1) - gi_seq k ((A.chart j).symm z.1)| ≤
                2 * M_gi := by
              have h1 := hgi_c0 k ((A.chart j).symm y.1)
              have h2 := hgi_c0 k ((A.chart j).symm z.1)
              linarith [abs_sub (gi_seq k ((A.chart j).symm y.1)) (gi_seq k ((A.chart j).symm z.1))]
            calc |gi_seq k ((A.chart j).symm y.1) - gi_seq k ((A.chart j).symm z.1)|
                ≤ 2 * M_gi := habs
              _ = (2 * M_gi / ρ_min ^ (α : ℝ)) * ρ_min ^ (α : ℝ) := by
                  rw [div_mul_cancel₀ _ hpos.ne']
              _ ≤ (2 * M_gi / ρ_min ^ (α : ℝ)) * dist y.1 z.1 ^ (α : ℝ) := by gcongr
              _ ≤ C_hol * dist y.1 z.1 ^ (α : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · push Not at hfar
            have hmem_ov : ∀ w : ↥(A.innerClosedBall j),
                gi_seq k ((A.chart j).symm w.1) ≠ 0 → w.1 ∈ S_ov := fun w hw ↦ by
              have hKi : (A.chart j).symm w.1 ∈ K_i := hgi_supp k (subset_tsupport _ hw)
              have hKj : (A.chart j).symm w.1 ∈ K_j := ⟨w.1, w.2, rfl⟩
              exact ⟨(A.chart j).symm w.1, ⟨hKj, hKi⟩,
                (A.chart j).right_inv (A.innerClosedBall_subset_target j w.2)⟩
            have hclose_pair : ∀ (a b : ↥(A.innerClosedBall j)),
                a.1 ∈ S_ov → dist a.1 b.1 < ρ_min →
                |gi_seq k ((A.chart j).symm a.1) - gi_seq k ((A.chart j).symm b.1)| ≤
                  C_hol * dist a.1 b.1 ^ (α : ℝ) := by
              intro a b ha hab
              obtain ⟨y₀, hy₀s, hay₀⟩ := Set.mem_iUnion₂.1 (hs_cov ha)
              have hρ_le : ρ_min ≤ r_tr y₀ / 2 := Finset.inf'_le (fun y ↦ r_tr y / 2) hy₀s
              have hL_le : L_tr y₀ ≤ L_max := Finset.le_sup' L_tr hy₀s
              have hru_y₀ := (htr_prop y₀ (hs_sub y₀ hy₀s)).1
              have hL_y₀ := (htr_prop y₀ (hs_sub y₀ hy₀s)).2
              have ha_cb : a.1 ∈ closedBall y₀ (r_tr y₀) :=
                ball_subset_closedBall (ball_subset_ball (by linarith [hr_tr y₀]) hay₀)
              have hb_cb : b.1 ∈ closedBall y₀ (r_tr y₀) := by
                rw [mem_closedBall]
                have h1 : dist a.1 y₀ < r_tr y₀ / 2 := mem_ball.1 hay₀
                linarith [dist_triangle b.1 a.1 y₀, dist_comm a.1 b.1]
              have ha_src : (A.chart j).symm a.1 ∈ (A.chart i).source := (hru_y₀ ha_cb).2
              have hb_src : (A.chart j).symm b.1 ∈ (A.chart i).source := (hru_y₀ hb_cb).2
              have hga : gi_seq k ((A.chart j).symm a.1) =
                  hseq k (Φ.symm (A.chart i ((A.chart j).symm a.1))) := by
                have h1 :=
                  hgi_eq k (A.chart i ((A.chart j).symm a.1)) ((A.chart i).map_source ha_src)
                rwa [(A.chart i).left_inv ha_src] at h1
              have hgb : gi_seq k ((A.chart j).symm b.1) =
                  hseq k (Φ.symm (A.chart i ((A.chart j).symm b.1))) := by
                have h1 :=
                  hgi_eq k (A.chart i ((A.chart j).symm b.1)) ((A.chart i).map_source hb_src)
                rwa [(A.chart i).left_inv hb_src] at h1
              rw [hga, hgb]
              have hd1 : dist (Φ.symm (A.chart i ((A.chart j).symm a.1)))
                  (Φ.symm (A.chart i ((A.chart j).symm b.1))) ≤
                  ‖(Φ.symm : E →L[ℝ] E')‖ * ((L_max : ℝ) * dist a.1 b.1) := by
                have h1 : dist (Φ.symm (A.chart i ((A.chart j).symm a.1)))
                    (Φ.symm (A.chart i ((A.chart j).symm b.1))) ≤
                    ‖(Φ.symm : E →L[ℝ] E')‖ *
                      dist (A.chart i ((A.chart j).symm a.1))
                        (A.chart i ((A.chart j).symm b.1)) := by
                  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
                  exact (Φ.symm : E →L[ℝ] E').le_opNorm _
                have h2 := hL_y₀.dist_le_mul a.1 ha_cb b.1 hb_cb
                have h3 : (L_tr y₀ : ℝ) * dist a.1 b.1 ≤ (L_max : ℝ) * dist a.1 b.1 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hL_le) dist_nonneg
                exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _))
              have hd2 : dist (Φ.symm (A.chart i ((A.chart j).symm a.1)))
                  (Φ.symm (A.chart i ((A.chart j).symm b.1))) ^ (α : ℝ) ≤
                  (‖(Φ.symm : E →L[ℝ] E')‖ * (L_max : ℝ)) ^ (α : ℝ) *
                    dist a.1 b.1 ^ (α : ℝ) := by
                rw [← Real.mul_rpow (by positivity) dist_nonneg]
                have hm := mul_assoc ‖(Φ.symm : E →L[ℝ] E')‖ (L_max : ℝ) (dist a.1 b.1)
                exact Real.rpow_le_rpow dist_nonneg (by linarith)
                  α.coe_nonneg
              calc |hseq k (Φ.symm (A.chart i ((A.chart j).symm a.1))) -
                      hseq k (Φ.symm (A.chart i ((A.chart j).symm b.1)))|
                  ≤ (L' : ℝ) * dist (Φ.symm (A.chart i ((A.chart j).symm a.1)))
                      (Φ.symm (A.chart i ((A.chart j).symm b.1))) ^ (α : ℝ) := by
                    simpa [Real.dist_eq] using (hh_hol k).dist_le _ _
                _ ≤ (L' : ℝ) *
                      ((‖(Φ.symm : E →L[ℝ] E')‖ * (L_max : ℝ)) ^ (α : ℝ) *
                        dist a.1 b.1 ^ (α : ℝ)) := by gcongr
                _ ≤ C_hol * dist a.1 b.1 ^ (α : ℝ) := by
                    rw [← mul_assoc]
                    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
            by_cases hy0 : gi_seq k ((A.chart j).symm y.1) = 0
            · by_cases hz0 : gi_seq k ((A.chart j).symm z.1) = 0
              · rw [hy0, hz0, sub_self, abs_zero]; positivity
              · rw [abs_sub_comm, dist_comm]
                exact hclose_pair z y (hmem_ov z hz0) (by rwa [dist_comm])
            · exact hclose_pair y z (hmem_ov y hy0) hfar
      · refine ⟨0, fun k ↦ ?_⟩
        have hzero : (ManifoldC0Alpha.ofSmooth A α hα1 (gi_seq k)).chartVal j = 0 := by
          ext y
          rw [ManifoldC0Alpha.chartVal_apply, ManifoldC0Alpha.ofSmooth_apply]
          change gi_seq k ((A.chart j).symm y.1) = 0
          by_contra hne
          have hKi : (A.chart j).symm y.1 ∈ K_i := hgi_supp k (subset_tsupport _ hne)
          have hKj : (A.chart j).symm y.1 ∈ K_j := ⟨y.1, y.2, rfl⟩
          exact hSov ⟨y.1, ⟨(A.chart j).symm y.1, ⟨hKj, hKi⟩,
            (A.chart j).right_inv (A.innerClosedBall_subset_target j y.2)⟩⟩
        rw [hzero, norm_zero]
    choose Bj hBj using hnorm_j
    have hne : (Finset.univ : Finset (Fin A.N)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
    let Bi : ℝ := max 0 (Finset.univ.sup' hne Bj)
    refine ⟨Bi, gi_seq, fun k ↦ ?_, hconv⟩
    refine (ManifoldC0Alpha.norm_le_iff (le_max_left _ _)).2 fun j ↦
      (hBj j k).trans ((Finset.le_sup' Bj (Finset.mem_univ j)).trans (le_max_right _ _))
  choose Bi gi_seq hBi hconv_i using hpiece
  let fseq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦
    ⟨fun x ↦ ∑ i : Fin A.N, gi_seq i k x, ContMDiff.sum fun i _ ↦ (gi_seq i k).contMDiff⟩
  refine ⟨∑ i : Fin A.N, Bi i, fseq, fun k ↦ ?_, ?_⟩
  · have hsum_map : ManifoldC0Alpha.ofSmooth A α hα1 (fseq k) =
        ∑ i : Fin A.N, ManifoldC0Alpha.ofSmooth A α hα1 (gi_seq i k) := by
      have haux : ∀ s : Finset (Fin A.N),
          ∀ x : M, (∑ i ∈ s, ManifoldC0Alpha.ofSmooth A α hα1 (gi_seq i k)) x =
            ∑ i ∈ s, gi_seq i k x := fun s x ↦ by
        induction s using Finset.cons_induction with
        | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]; rfl
        | cons a s has ih =>
            rw [Finset.sum_cons, Finset.sum_cons, ManifoldC0Alpha.add_apply,
              ManifoldC0Alpha.ofSmooth_apply, ih]
      apply ManifoldC0Alpha.ext; intro x
      rw [ManifoldC0Alpha.ofSmooth_apply, haux Finset.univ x]; rfl
    rw [hsum_map]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hBi i k)
  · have hbound : ∀ k : ℕ, c0Norm (fun x ↦ fseq k x - f x) ≤
        ∑ i : Fin A.N, c0Norm (fun x ↦ gi_seq i k x - ρ i x * f x) := fun k ↦ by
      refine c0Norm_le_of_forall_abs_le (Finset.sum_nonneg fun _ _ ↦ c0Norm_nonneg _) fun x ↦ ?_
      have hsplit : fseq k x - f x = ∑ i : Fin A.N, (gi_seq i k x - ρ i x * f x) := by
        have hf1 : fseq k x = ∑ i : Fin A.N, gi_seq i k x := rfl
        have hf2 : f x = ∑ i : Fin A.N, ρ i x * f x := by
          rw [← Finset.sum_mul, hρ_sum x, one_mul]
        rw [hf1, Finset.sum_sub_distrib, ← hf2]
      rw [hsplit]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_le_c0Norm_of_continuous
          ((map_continuous (gi_seq i k)).sub ((map_continuous (ρ i)).mul f.continuous)) x)
    refine squeeze_zero (fun _ ↦ c0Norm_nonneg _) hbound ?_
    have hsum_t : ∀ s : Finset (Fin A.N),
        Tendsto (fun k ↦ ∑ i ∈ s, c0Norm (fun x ↦ gi_seq i k x - ρ i x * f x))
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
          simpa only [Finset.sum_cons, add_zero] using (hconv_i a).add ih
    exact hsum_t Finset.univ

end SmoothApproximation

/-! ### Part 2: Higher-to-lower Hölder inclusion and Arzelà–Ascoli compactness in `C^{2,α}` -/

section C2AlphaCompactness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Changing a `HolderSpace α' K F` function to `HolderSpace α K F` for `α ≤ α'` on a bounded
metric space `K`. -/
def holderSpaceOfLe {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α α' : ℝ≥0} (hα : α ≤ α') {D : ℝ} (_hD : 0 ≤ D)
    (hdiam : ∀ x y : X, dist x y ≤ D) :
    HolderSpace α' X F →L[ℝ] HolderSpace α X F := by
  let C : ℝ := max 1 (D ^ ((α' : ℝ) - (α : ℝ)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hrpow_le : ∀ x y : X,
      dist x y ^ (α' : ℝ) ≤ C * dist x y ^ (α : ℝ) := fun x y ↦ by
    by_cases hxy : dist x y = 0
    · rw [hxy]
      by_cases hα'0 : (α' : ℝ) = 0
      · have hα0 : (α : ℝ) = 0 :=
          le_antisymm (le_trans (by exact_mod_cast hα) hα'0.le) α.coe_nonneg
        rw [hα'0, hα0, Real.rpow_zero, mul_one]; exact hC1
      · rw [Real.zero_rpow hα'0]; positivity
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      have hsplit : dist x y ^ (α' : ℝ) =
          dist x y ^ ((α' : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [← Real.rpow_add hpos, sub_add_cancel]
      have hpow : dist x y ^ ((α' : ℝ) - (α : ℝ)) ≤ C :=
        (Real.rpow_le_rpow dist_nonneg (hdiam x y) (sub_nonneg.2 (by exact_mod_cast hα))).trans
          (le_max_right _ _)
      rw [hsplit]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hhol : ∀ f : HolderSpace α' X F,
      MemHolder α (f.toBoundedContinuousFunction : X → F) := fun f ↦ by
    refine ⟨nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) * C.toNNReal,
      holderWith_of_dist_le fun x y ↦ ?_⟩
    have hcoe : (C.toNNReal : ℝ) = C := Real.coe_toNNReal C hC0
    calc dist (f.toBoundedContinuousFunction x) (f.toBoundedContinuousFunction y)
        ≤ (nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) : ℝ) *
            dist x y ^ (α' : ℝ) := dist_le_holderNorm_mul_rpow f x y
      _ ≤ (nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) : ℝ) *
            (C * dist x y ^ (α : ℝ)) := by gcongr; exact hrpow_le x y
      _ = ((nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) * C.toNNReal : ℝ≥0) : ℝ)
            *
            dist x y ^ (α : ℝ) := by push_cast; rw [hcoe]; ring
  refine LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction (hhol f)
      map_add' f g := by
        apply HolderSpace.ext; intro x
        simp only [← HolderSpace.toBoundedContinuousFunction_apply,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
          HolderSpace.toBoundedContinuousFunction_add, add_apply]
      map_smul' c f := by
        apply HolderSpace.ext; intro x
        simp only [RingHom.id_apply, ← HolderSpace.toBoundedContinuousFunction_apply,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
          HolderSpace.toBoundedContinuousFunction_smul, smul_apply] }
    C fun f ↦ ?_
  rw [HolderSpace.norm_def, HolderSpace.norm_def]
  have h1 : ‖f.toBoundedContinuousFunction‖ ≤ C * ‖f.toBoundedContinuousFunction‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hC1
  have h2 : (nnHolderNorm α (f.toBoundedContinuousFunction : X → F) : ℝ) ≤
      C * (nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) : ℝ) := by
    refine nnHolderNorm_coe_le_of_forall (by positivity) fun x y ↦ ?_
    calc dist (f.toBoundedContinuousFunction x) (f.toBoundedContinuousFunction y)
        ≤ (nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) : ℝ) *
            dist x y ^ (α' : ℝ) := dist_le_holderNorm_mul_rpow f x y
      _ ≤ (nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) : ℝ) *
            (C * dist x y ^ (α : ℝ)) := by gcongr; exact hrpow_le x y
      _ = C * (nnHolderNorm α' (f.toBoundedContinuousFunction : X → F) : ℝ) *
            dist x y ^ (α : ℝ) := by ring
  have hto : (HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
      (hhol f)).toBoundedContinuousFunction = f.toBoundedContinuousFunction :=
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _
  change ‖(HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
      (hhol f)).toBoundedContinuousFunction‖ +
    (nnHolderNorm α ((HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
      (hhol f)).toBoundedContinuousFunction : X → F) : ℝ) ≤ _
  rw [hto]; linarith

@[simp]
theorem holderSpaceOfLe_toBCF {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α α' : ℝ≥0} (hα : α ≤ α') {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x y : X, dist x y ≤ D) (f : HolderSpace α' X F) :
    (holderSpaceOfLe hα hD hdiam f).toBoundedContinuousFunction = f.toBoundedContinuousFunction :=
  HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _

@[simp]
theorem holderSpaceOfLe_apply {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α α' : ℝ≥0} (hα : α ≤ α') {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x y : X, dist x y ≤ D) (f : HolderSpace α' X F) (x : X) :
    holderSpaceOfLe hα hD hdiam f x = f x := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply,
    ← HolderSpace.toBoundedContinuousFunction_apply, holderSpaceOfLe_toBCF]

omit [FiniteDimensional ℝ E] in
/-- Continuous inclusion `ManifoldC2Alpha A α' →L[ℝ] ManifoldC2Alpha A α` for `α ≤ α'`. -/
def ManifoldC2Alpha.ofHigherHolder (A : PrecompactAtlas E M) {α α' : ℝ≥0} (hα : α ≤ α') :
    ManifoldC2Alpha A α' →L[ℝ] ManifoldC2Alpha A α := by
  let hdiam : ∀ (i : Fin A.N) (x y : ↥(A.innerClosedBall i)), dist x y ≤ 2 * A.rad i :=
    fun i x y ↦ by
      change dist x.1 y.1 ≤ 2 * A.rad i
      linarith [mem_closedBall.1 x.2, mem_closedBall.1 y.2,
        dist_triangle_right x.1 y.1 (A.center i)]
  let emb : ∀ i : Fin A.N,
      HolderSpace α' ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ]
        HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) :=
    fun i ↦ holderSpaceOfLe hα (by linarith [A.rad_pos i]) (hdiam i)
  let Cnn : ℝ≥0 := Finset.univ.sup fun i : Fin A.N ↦ ‖emb i‖₊
  let C : ℝ := max 1 (Cnn : ℝ)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine LinearMap.mkContinuous
    { toFun u := ⟨fun i ↦ (u.1 i |>.1, u.1 i |>.2.1, emb i (u.1 i |>.2.2)),
        ⟨u.2.1, u.2.2.1, fun i y hy ↦ by
          have heq : emb i (u.1 i |>.2.2) ⟨y, ball_subset_closedBall hy⟩ =
              (u.1 i |>.2.2) ⟨y, ball_subset_closedBall hy⟩ :=
            holderSpaceOfLe_apply hα _ (hdiam i) (u.1 i |>.2.2) _
          simpa only [heq] using u.2.2.2 i y hy⟩⟩
      map_add' u v := by
        apply Subtype.ext; funext i
        exact Prod.ext rfl (Prod.ext rfl (map_add (emb i) _ _))
      map_smul' c u := by
        apply Subtype.ext; funext i
        exact Prod.ext rfl (Prod.ext rfl (map_smul (emb i) c (u.1 i |>.2.2))) }
    C fun u ↦ ?_
  have hCu : 0 ≤ C * ‖u‖ := mul_nonneg (zero_le_one.trans hC1) (norm_nonneg u)
  refine (ManifoldC2Alpha.norm_le_iff hCu).2 fun i ↦ ?_
  refine ⟨(u.norm_chartVal_le i).trans (le_mul_of_one_le_left (norm_nonneg u) hC1),
    (u.norm_chartFDeriv_le i).trans (le_mul_of_one_le_left (norm_nonneg u) hC1), ?_⟩
  have h1 : ‖emb i (u.chartSecondFDeriv i)‖ ≤ ‖emb i‖ * ‖u.chartSecondFDeriv i‖ :=
    (emb i).le_opNorm _
  have h2 : ‖emb i‖ ≤ C := by
    have hle : ‖emb i‖₊ ≤ Cnn :=
      Finset.le_sup (f := fun j : Fin A.N ↦ ‖emb j‖₊) (Finset.mem_univ i)
    exact (by exact_mod_cast hle : ‖emb i‖ ≤ (Cnn : ℝ)).trans (le_max_right _ _)
  calc ‖emb i (u.chartSecondFDeriv i)‖ ≤ ‖emb i‖ * ‖u.chartSecondFDeriv i‖ := h1
    _ ≤ C * ‖u‖ := mul_le_mul h2 (u.norm_chartSecondFDeriv_le i) (norm_nonneg _)
        (zero_le_one.trans hC1)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem ManifoldC2Alpha.ofHigherHolder_chartVal (A : PrecompactAtlas E M) {α α' : ℝ≥0}
    (hα : α ≤ α') (u : ManifoldC2Alpha A α') (i : Fin A.N) :
    (ManifoldC2Alpha.ofHigherHolder A hα u).chartVal i = u.chartVal i := by
  rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem ManifoldC2Alpha.ofHigherHolder_chartFDeriv (A : PrecompactAtlas E M) {α α' : ℝ≥0}
    (hα : α ≤ α') (u : ManifoldC2Alpha A α') (i : Fin A.N) :
    (ManifoldC2Alpha.ofHigherHolder A hα u).chartFDeriv i = u.chartFDeriv i := by
  rfl

omit [FiniteDimensional ℝ E] in
theorem ManifoldC2Alpha.ofHigherHolder_apply (A : PrecompactAtlas E M) {α α' : ℝ≥0}
    (hα : α ≤ α') (u : ManifoldC2Alpha A α') (x : M) :
    ManifoldC2Alpha.ofHigherHolder A hα u x = u x := by
  rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem ManifoldC2Alpha.ofHigherHolder_chartSecondFDeriv_toBCF (A : PrecompactAtlas E M)
    {α α' : ℝ≥0} (hα : α ≤ α') (u : ManifoldC2Alpha A α') (i : Fin A.N) :
    ((ManifoldC2Alpha.ofHigherHolder A hα u).chartSecondFDeriv i).toBoundedContinuousFunction =
      (u.chartSecondFDeriv i).toBoundedContinuousFunction :=
  HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _

/-- Generic Arzelà–Ascoli compactness of a uniformly bounded and `α`-Hölder sequence of
bounded continuous functions from a compact metric space into a finite-dimensional normed space. -/
private theorem isCompact_closure_range_of_holder {X F : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {α : ℝ≥0}
    (hα : 0 < α)
    {B : ℝ} {f : ℕ → (X →ᵇ F)}
    (hbd : ∀ k x, ‖f k x‖ ≤ B)
    (hhol : ∀ k x y, dist (f k x) (f k y) ≤ B * dist x y ^ (α : ℝ)) :
    IsCompact (closure (range f)) := by
  refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : F) B)
    (isCompact_closedBall 0 B) (range f) (fun g x hg ↦ ?_) ?_
  · rcases hg with ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]; exact hbd k x
  · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ B * t ^ (α : ℝ)) ?_ _ ?_
    · have hαne : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
      have h1 := ((Real.continuous_rpow_const α.coe_nonneg).tendsto 0).const_mul B
      simpa only [Real.zero_rpow hαne, mul_zero] using h1
    · rintro x y ⟨g, k, rfl⟩
      exact hhol k x y

/-- **Arzelà–Ascoli `C²`-subsequence extraction in `ManifoldC2Alpha A α`**:
every bounded sequence `u : ℕ → ManifoldC2Alpha A α` (`0 < α`, `‖u k‖ ≤ B`) has a strictly
increasing subsequence `φ` and a limit `uLim : ManifoldC2Alpha A α` with `‖uLim‖ ≤ B`
whose three chart jet components `(u, Du, D²u)`
converge uniformly on `A.innerClosedBall i` to those of `uLim`. -/
theorem exists_subseq_c2_tendsto_of_bounded_c2Alpha (A : PrecompactAtlas E M)
    {α : ℝ≥0} (hα0 : 0 < α) (u : ℕ → ManifoldC2Alpha A α) {B : ℝ}
    (hB : ∀ k, ‖u k‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (uLim : ManifoldC2Alpha A α), StrictMono φ ∧ ‖uLim‖ ≤ B ∧
      ∀ i : Fin A.N,
        Tendsto (fun k ↦ (u (φ k)).chartVal i) atTop (𝓝 (uLim.chartVal i)) ∧
        Tendsto (fun k ↦ (u (φ k)).chartFDeriv i) atTop (𝓝 (uLim.chartFDeriv i)) ∧
        Tendsto (fun k ↦ ((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction) atTop
          (𝓝 ((uLim.chartSecondFDeriv i).toBoundedContinuousFunction)) := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  let Jet (i : Fin A.N) :=
    (↥(A.innerClosedBall i) →ᵇ ℝ) ×
    (↥(A.innerClosedBall i) →ᵇ (E →L[ℝ] ℝ)) ×
    (↥(A.innerClosedBall i) →ᵇ (E →L[ℝ] E →L[ℝ] ℝ))
  let toJet : ManifoldC2Alpha A α → Π i : Fin A.N, Jet i :=
    fun v i ↦ (v.chartVal i, v.chartFDeriv i, (v.chartSecondFDeriv i).toBoundedContinuousFunction)
  have hcomp_i : ∀ i : Fin A.N,
      IsCompact (closure (range fun k ↦ (u k).chartVal i)) ∧
      IsCompact (closure (range fun k ↦ (u k).chartFDeriv i)) ∧
      IsCompact (closure (range fun k ↦
        ((u k).chartSecondFDeriv i).toBoundedContinuousFunction)) := by
    intro i
    have hval_lip : ∀ k (x y : ↥(A.innerClosedBall i)),
        dist ((u k).chartVal i x) ((u k).chartVal i y) ≤
          B * dist x y ^ ((1 : ℝ≥0) : ℝ) := fun k x y ↦ by
      rw [NNReal.coe_one, Real.rpow_one]
      have hlip_ball : LipschitzOnWith B.toNNReal
          (extendZero (A.innerClosedBall i) ((u k).1 i |>.1)) (ball (A.center i) (A.rad i)) :=
        (convex_ball (A.center i) (A.rad i)).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz ↦ ((u k).2.2.1 i z hz).differentiableAt)
          fun z hz ↦ by
            rw [((u k).2.2.1 i z hz).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
            exact (((u k).chartFDeriv i).norm_coe_le_norm ⟨z, ball_subset_closedBall hz⟩).trans
              (((u k).norm_chartFDeriv_le i).trans ((hB k).trans (Real.le_coe_toNNReal B)))
      have hcont : ContinuousOn (extendZero (A.innerClosedBall i) ((u k).1 i |>.1))
          (closedBall (A.center i) (A.rad i)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((u k).chartVal i).continuous.congr fun z ↦ (extendZero_of_mem _ z.2).symm
      have hlip_cb : LipschitzOnWith B.toNNReal
          (extendZero (A.innerClosedBall i) ((u k).1 i |>.1))
          (closedBall (A.center i) (A.rad i)) := by
        rw [← closure_ball (A.center i) (A.rad_pos i).ne']
        exact hlip_ball.closure (by rwa [closure_ball (A.center i) (A.rad_pos i).ne'])
      have hcoe : (B.toNNReal : ℝ) = B := Real.coe_toNNReal B hB0
      have hd := hlip_cb.dist_le_mul x.1 x.2 y.1 y.2
      rw [extendZero_of_mem _ x.2, extendZero_of_mem _ y.2, Subtype.coe_eta, Subtype.coe_eta,
        hcoe] at hd
      exact hd
    have hfd_lip : ∀ k (x y : ↥(A.innerClosedBall i)),
        dist ((u k).chartFDeriv i x) ((u k).chartFDeriv i y) ≤
          B * dist x y ^ ((1 : ℝ≥0) : ℝ) := fun k x y ↦ by
      rw [NNReal.coe_one, Real.rpow_one]
      have hlip_ball : LipschitzOnWith B.toNNReal
          (extendZero (A.innerClosedBall i) ((u k).1 i |>.2.1)) (ball (A.center i) (A.rad i)) :=
        (convex_ball (A.center i) (A.rad i)).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz ↦ ((u k).2.2.2 i z hz).differentiableAt)
          fun z hz ↦ by
            rw [((u k).2.2.2 i z hz).fderiv, ← NNReal.coe_le_coe, coe_nnNorm]
            have h1 : ‖((u k).chartSecondFDeriv i).toBoundedContinuousFunction
                ⟨z, ball_subset_closedBall hz⟩‖ ≤
                ‖((u k).chartSecondFDeriv i).toBoundedContinuousFunction‖ :=
              ((u k).chartSecondFDeriv i).toBoundedContinuousFunction.norm_coe_le_norm _
            rw [HolderSpace.toBoundedContinuousFunction_apply] at h1
            exact (h1.trans ((bcf_norm_le_holderNorm _).trans
              (((u k).norm_chartSecondFDeriv_le i).trans (hB k)))).trans (Real.le_coe_toNNReal B)
      have hcont : ContinuousOn (extendZero (A.innerClosedBall i) ((u k).1 i |>.2.1))
          (closedBall (A.center i) (A.rad i)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((u k).chartFDeriv i).continuous.congr fun z ↦ (extendZero_of_mem _ z.2).symm
      have hlip_cb : LipschitzOnWith B.toNNReal
          (extendZero (A.innerClosedBall i) ((u k).1 i |>.2.1))
          (closedBall (A.center i) (A.rad i)) := by
        rw [← closure_ball (A.center i) (A.rad_pos i).ne']
        exact hlip_ball.closure (by rwa [closure_ball (A.center i) (A.rad_pos i).ne'])
      have hcoe : (B.toNNReal : ℝ) = B := Real.coe_toNNReal B hB0
      have hd := hlip_cb.dist_le_mul x.1 x.2 y.1 y.2
      rw [extendZero_of_mem _ x.2, extendZero_of_mem _ y.2, Subtype.coe_eta, Subtype.coe_eta,
        hcoe] at hd
      exact hd
    have hd2_hol : ∀ k (x y : ↥(A.innerClosedBall i)),
        dist (((u k).chartSecondFDeriv i).toBoundedContinuousFunction x)
          (((u k).chartSecondFDeriv i).toBoundedContinuousFunction y) ≤
          B * dist x y ^ (α : ℝ) := fun k x y ↦
      (dist_le_holderNorm_mul_rpow ((u k).chartSecondFDeriv i) x y).trans
        (mul_le_mul_of_nonneg_right
          ((nnHolderNorm_le_holderNorm _).trans (((u k).norm_chartSecondFDeriv_le i).trans (hB k)))
          (by positivity))
    let _ : CompactSpace ↥(A.innerClosedBall i) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (A.center i) (A.rad i))
    refine ⟨isCompact_closure_range_of_holder zero_lt_one
        (fun k x ↦ (((u k).chartVal i).norm_coe_le_norm x).trans
          (((u k).norm_chartVal_le i).trans (hB k)))
        hval_lip,
      isCompact_closure_range_of_holder zero_lt_one
        (fun k x ↦ (((u k).chartFDeriv i).norm_coe_le_norm x).trans
          (((u k).norm_chartFDeriv_le i).trans (hB k)))
        hfd_lip,
      isCompact_closure_range_of_holder hα0
        (fun k x ↦
          (((u k).chartSecondFDeriv i).toBoundedContinuousFunction.norm_coe_le_norm x).trans
          ((bcf_norm_le_holderNorm _).trans (((u k).norm_chartSecondFDeriv_le i).trans (hB k))))
        hd2_hol⟩
  let K_prod : Set (Π i : Fin A.N, Jet i) :=
    Set.univ.pi fun i ↦
      closure (range fun k ↦ (u k).chartVal i) ×ˢ
      (closure (range fun k ↦ (u k).chartFDeriv i) ×ˢ
        closure (range fun k ↦ ((u k).chartSecondFDeriv i).toBoundedContinuousFunction))
  have hK_comp : IsCompact K_prod :=
    isCompact_univ_pi fun i ↦ (hcomp_i i).1.prod ((hcomp_i i).2.1.prod (hcomp_i i).2.2)
  have hmem : ∀ k, toJet (u k) ∈ K_prod := fun k i _ ↦
    ⟨subset_closure ⟨k, rfl⟩, subset_closure ⟨k, rfl⟩, subset_closure ⟨k, rfl⟩⟩
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem
  have hlim_i : ∀ i : Fin A.N,
      Tendsto (fun k ↦ (u (φ k)).chartVal i) atTop (𝓝 (L i).1) ∧
      Tendsto (fun k ↦ (u (φ k)).chartFDeriv i) atTop (𝓝 (L i).2.1) ∧
      Tendsto (fun k ↦ ((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction) atTop
        (𝓝 (L i).2.2) := fun i ↦ by
    have hi := (tendsto_pi_nhds.1 hφ_lim) i
    exact ⟨(continuous_fst.tendsto _).comp hi,
      (continuous_fst.comp continuous_snd |>.tendsto _).comp hi,
      (continuous_snd.comp continuous_snd |>.tendsto _).comp hi⟩
  have hL_hol : ∀ i : Fin A.N,
      MemHolder α ((L i).2.2 : ↥(A.innerClosedBall i) → _) := fun i ↦ by
    refine ⟨B.toNNReal, holderWith_of_dist_le fun x y ↦ ?_⟩
    have hx :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).2.2).tendsto_at x
    have hy :=
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).2.2).tendsto_at y
    have hle : ∀ k, dist (((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction x)
        (((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction y) ≤
        B * dist x y ^ (α : ℝ) :=
      fun k ↦ (dist_le_holderNorm_mul_rpow ((u (φ k)).chartSecondFDeriv i) x y).trans
        (mul_le_mul_of_nonneg_right
          ((nnHolderNorm_le_holderNorm _).trans
            (((u (φ k)).norm_chartSecondFDeriv_le i).trans (hB (φ k))))
          (by positivity))
    rw [Real.coe_toNNReal B hB0]
    exact le_of_tendsto (hx.dist hy) (Filter.Eventually.of_forall hle)
  let L_sec : ∀ i : Fin A.N,
      HolderSpace α ↥(A.innerClosedBall i) (E →L[ℝ] E →L[ℝ] ℝ) :=
    fun i ↦ HolderSpace.ofBoundedContinuousFunction (L i).2.2 (hL_hol i)
  have hL_sec_bcf : ∀ i : Fin A.N, (L_sec i).toBoundedContinuousFunction = (L i).2.2 := fun i ↦
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _
  let uRaw : Π i : Fin A.N, C2ChartFiber A α i := fun i ↦ ((L i).1, (L i).2.1, L_sec i)
  have huRaw_mem : uRaw ∈ c2CompatSubmodule A α := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j y z hyz
      have h1 :=
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).1).tendsto_at y
      have h2 :=
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i j).1).tendsto_at z
      have heq : (fun k ↦ (u (φ k)).chartVal i y) = fun k ↦ (u (φ k)).chartVal j z := by
        funext k; exact (u (φ k)).2.1 i j y z hyz
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · intro i y hy
      have hU_val : TendstoUniformlyOn
          (fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartVal i))
          (extendZero (A.innerClosedBall i) (L i).1) atTop (A.innerBall i) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [(Metric.tendstoUniformly_iff.1
          (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).1)) ε hε] with k hk
        intro z hz
        simpa only [extendZero_of_mem _ (ball_subset_closedBall hz)] using
          hk ⟨z, ball_subset_closedBall hz⟩
      have hU_fd : TendstoUniformlyOn
          (fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartFDeriv i))
          (extendZero (A.innerClosedBall i) (L i).2.1) atTop (A.innerBall i) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [(Metric.tendstoUniformly_iff.1
          (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).2.1)) ε hε]
          with k hk
        intro z hz
        simpa only [extendZero_of_mem _ (ball_subset_closedBall hz)] using
          hk ⟨z, ball_subset_closedBall hz⟩
      have hfd := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
        (f' := fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartFDeriv i))
        (f := fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartVal i))
        (g' := extendZero (A.innerClosedBall i) (L i).2.1)
        (g := extendZero (A.innerClosedBall i) (L i).1)
        hU_fd (fun k z hz ↦ by
          rw [extendZero_of_mem _ (ball_subset_closedBall hz)]
          exact (u (φ k)).2.2.1 i z hz)
        (fun z hz ↦ hU_val.tendsto_at hz) hy
      rw [extendZero_of_mem _ (ball_subset_closedBall hy)] at hfd
      exact hfd
    · intro i y hy
      have hU_fd : TendstoUniformlyOn
          (fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartFDeriv i))
          (extendZero (A.innerClosedBall i) (L i).2.1) atTop (A.innerBall i) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [(Metric.tendstoUniformly_iff.1
          (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).2.1)) ε hε]
          with k hk
        intro z hz
        simpa only [extendZero_of_mem _ (ball_subset_closedBall hz)] using
          hk ⟨z, ball_subset_closedBall hz⟩
      have hU_d2 : TendstoUniformlyOn
          (fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartSecondFDeriv i))
          (extendZero (A.innerClosedBall i) (L_sec i)) atTop (A.innerBall i) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [(Metric.tendstoUniformly_iff.1
          (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim_i i).2.2)) ε hε]
          with k hk
        intro z hz
        have h1 := hk ⟨z, ball_subset_closedBall hz⟩
        rw [← hL_sec_bcf i] at h1
        simpa only [extendZero_of_mem _ (ball_subset_closedBall hz),
          HolderSpace.toBoundedContinuousFunction_apply] using h1
      have hfd := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
        (f' := fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartSecondFDeriv i))
        (f := fun k ↦ extendZero (A.innerClosedBall i) ((u (φ k)).chartFDeriv i))
        (g' := extendZero (A.innerClosedBall i) (L_sec i))
        (g := extendZero (A.innerClosedBall i) (L i).2.1)
        hU_d2 (fun k z hz ↦ by
          rw [extendZero_of_mem _ (ball_subset_closedBall hz)]
          exact (u (φ k)).2.2.2 i z hz)
        (fun z hz ↦ hU_fd.tendsto_at hz) hy
      rw [extendZero_of_mem _ (ball_subset_closedBall hy)] at hfd
      exact hfd
  let uLim : ManifoldC2Alpha A α := ⟨uRaw, huRaw_mem⟩
  have huLim_sec_bcf : ∀ i : Fin A.N,
      (uLim.chartSecondFDeriv i).toBoundedContinuousFunction = (L i).2.2 := hL_sec_bcf
  have huLim_norm : ‖uLim‖ ≤ B := by
    refine (ManifoldC2Alpha.norm_le_iff hB0).2 fun i ↦ ⟨?_, ?_, ?_⟩
    · exact le_of_tendsto (hlim_i i).1.norm (Filter.Eventually.of_forall fun k ↦
        ((u (φ k)).norm_chartVal_le i).trans (hB (φ k)))
    · exact le_of_tendsto (hlim_i i).2.1.norm (Filter.Eventually.of_forall fun k ↦
        ((u (φ k)).norm_chartFDeriv_le i).trans (hB (φ k)))
    · rw [HolderSpace.norm_def, huLim_sec_bcf i]
      have hlim_inf :
          Tendsto (fun k ↦ ‖((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction‖)
          atTop (𝓝 ‖(L i).2.2‖) := (hlim_i i).2.2.norm
      have hsem_le : (nnHolderNorm α ((L i).2.2 : _ → _) : ℝ) ≤ B - ‖(L i).2.2‖ := by
        refine nnHolderNorm_coe_le_of_forall ?_ fun x y ↦ ?_
        · have h1 : ‖(L i).2.2‖ ≤ B :=
            le_of_tendsto hlim_inf (Filter.Eventually.of_forall fun k ↦
              (bcf_norm_le_holderNorm _).trans
                (((u (φ k)).norm_chartSecondFDeriv_le i).trans (hB (φ k))))
          linarith
        · have hx := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
            (hlim_i i).2.2).tendsto_at x
          have hy := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
            (hlim_i i).2.2).tendsto_at y
          have hlim_lhs :=
            (hx.dist hy).add (hlim_inf.mul (tendsto_const_nhds (x := dist x y ^ (α : ℝ))))
          have hle_k : ∀ k, dist (((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction x)
                (((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction y) +
              ‖((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction‖ *
                dist x y ^ (α : ℝ) ≤ B * dist x y ^ (α : ℝ) := fun k ↦ by
            have h1 := dist_le_holderNorm_mul_rpow ((u (φ k)).chartSecondFDeriv i) x y
            let gk := ((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction
            have h2 : ‖gk‖ + (nnHolderNorm α (gk : _ → _) : ℝ) ≤ B := by
              rw [← HolderSpace.norm_def]
              exact ((u (φ k)).norm_chartSecondFDeriv_le i).trans (hB (φ k))
            have hnn : 0 ≤ dist x y ^ (α : ℝ) := by positivity
            nlinarith
          have hlim_le := le_of_tendsto hlim_lhs (Filter.Eventually.of_forall hle_k)
          linarith
      linarith
  refine ⟨φ, uLim, hφ_mono, huLim_norm, fun i ↦ ?_⟩
  rw [huLim_sec_bcf i]
  exact hlim_i i

/-- **Compactness of `ManifoldC2Alpha A α' ↪ ManifoldC2Alpha A α` for `0 < α < α'`**:
every bounded sequence in `ManifoldC2Alpha A α'` has a strictly increasing subsequence converging
in `ManifoldC2Alpha A α` norm! -/
theorem exists_subseq_tendsto_c2Alpha_of_bounded (A : PrecompactAtlas E M)
    {α α' : ℝ≥0} (hα0 : 0 < α) (hαlt : α < α')
    (u : ℕ → ManifoldC2Alpha A α') {B : ℝ}
    (hB : ∀ k, ‖u k‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (uLim : ManifoldC2Alpha A α), StrictMono φ ∧
      Tendsto (fun k ↦ ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)))
        atTop (𝓝 uLim) := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hα'0 : 0 < α' := lt_trans hα0 hαlt
  obtain ⟨φ, uLim', hφ_mono, huLim'_B, hlim⟩ :=
    exists_subseq_c2_tendsto_of_bounded_c2Alpha A hα'0 u hB
  let uLim : ManifoldC2Alpha A α := ManifoldC2Alpha.ofHigherHolder A hαlt.le uLim'
  refine ⟨φ, uLim, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  have hθ : 0 < 1 - (α : ℝ) / (α' : ℝ) := by
    have h1 : (α : ℝ) < (α' : ℝ) := by exact_mod_cast hαlt
    have h2 : 0 < (α' : ℝ) := by exact_mod_cast hα'0
    rw [sub_pos, div_lt_one h2]; exact h1
  have hratio_nn : 0 ≤ (α : ℝ) / (α' : ℝ) := by positivity
  have hsec_tendsto : ∀ i : Fin A.N,
      Tendsto (fun k ↦
        ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartSecondFDeriv i‖)
        atTop (𝓝 0) := by
    intro i
    let d_inf : ℕ → ℝ := fun k ↦
      ‖((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction -
        (uLim'.chartSecondFDeriv i).toBoundedContinuousFunction‖
    have hd_lim : Tendsto d_inf atTop (𝓝 0) := by
      simpa only [d_inf, ← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 (hlim i).2.2
    have hbound : ∀ k : ℕ,
        ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartSecondFDeriv i‖ ≤
          d_inf k +
            (2 * d_inf k) ^ (1 - (α : ℝ) / (α' : ℝ)) * (2 * B) ^ ((α : ℝ) / (α' : ℝ)) := by
      intro k
      have heq_bcf :
          HolderSpace.toBoundedContinuousFunction
            ((ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartSecondFDeriv i) =
            ((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction -
              (uLim'.chartSecondFDeriv i).toBoundedContinuousFunction := by
        rw [show (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartSecondFDeriv i =
            (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k))).chartSecondFDeriv i -
              uLim.chartSecondFDeriv i from rfl,
          HolderSpace.toBoundedContinuousFunction_sub,
          ManifoldC2Alpha.ofHigherHolder_chartSecondFDeriv_toBCF,
          ManifoldC2Alpha.ofHigherHolder_chartSecondFDeriv_toBCF]
      rw [HolderSpace.norm_def, heq_bcf]
      refine add_le_add le_rfl ?_
      refine nnHolderNorm_coe_le_of_forall (by positivity) fun x y ↦ ?_
      set fk := ((u (φ k)).chartSecondFDeriv i).toBoundedContinuousFunction
      set fL := (uLim'.chartSecondFDeriv i).toBoundedContinuousFunction
      change dist (fk x - fL x) (fk y - fL y) ≤ _
      set D := dist (fk x - fL x) (fk y - fL y)
      have hD_inf : D ≤ 2 * d_inf k := by
        have hx : ‖fk x - fL x‖ ≤ d_inf k := (fk - fL).norm_coe_le_norm x
        have hy : ‖fk y - fL y‖ ≤ d_inf k := (fk - fL).norm_coe_le_norm y
        have htri : D ≤ ‖fk x - fL x‖ + ‖fk y - fL y‖ := by
          dsimp only [D]; rw [dist_eq_norm]; exact norm_sub_le _ _
        linarith
      have hD_hol : D ≤ 2 * B * dist x y ^ (α' : ℝ) := by
        have h1 : dist (fk x) (fk y) ≤ B * dist x y ^ (α' : ℝ) :=
          (dist_le_holderNorm_mul_rpow ((u (φ k)).chartSecondFDeriv i) x y).trans
            (mul_le_mul_of_nonneg_right
              ((nnHolderNorm_le_holderNorm _).trans
                (((u (φ k)).norm_chartSecondFDeriv_le i).trans (hB (φ k))))
              (by positivity))
        have h2 : dist (fL x) (fL y) ≤ B * dist x y ^ (α' : ℝ) :=
          (dist_le_holderNorm_mul_rpow (uLim'.chartSecondFDeriv i) x y).trans
            (mul_le_mul_of_nonneg_right
              ((nnHolderNorm_le_holderNorm _).trans
                ((uLim'.norm_chartSecondFDeriv_le i).trans huLim'_B))
              (by positivity))
        have htri : D ≤ dist (fk x) (fk y) + dist (fL x) (fL y) := by
          simp only [D, dist_eq_norm]
          calc ‖(fk x - fL x) - (fk y - fL y)‖
              = ‖(fk x - fk y) - (fL x - fL y)‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        linarith
      by_cases hD0 : D = 0
      · rw [hD0]; positivity
      · have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
        have hpow_eq : D = D ^ (1 - (α : ℝ) / (α' : ℝ)) * D ^ ((α : ℝ) / (α' : ℝ)) := by
          rw [← Real.rpow_add hDpos, sub_add_cancel, Real.rpow_one]
        have h1 : D ^ (1 - (α : ℝ) / (α' : ℝ)) ≤
            (2 * d_inf k) ^ (1 - (α : ℝ) / (α' : ℝ)) :=
          Real.rpow_le_rpow dist_nonneg hD_inf hθ.le
        have h2 : D ^ ((α : ℝ) / (α' : ℝ)) ≤
            (2 * B) ^ ((α : ℝ) / (α' : ℝ)) * dist x y ^ (α : ℝ) := by
          calc D ^ ((α : ℝ) / (α' : ℝ))
              ≤ (2 * B * dist x y ^ (α' : ℝ)) ^ ((α : ℝ) / (α' : ℝ)) :=
                Real.rpow_le_rpow dist_nonneg hD_hol hratio_nn
            _ = (2 * B) ^ ((α : ℝ) / (α' : ℝ)) *
                (dist x y ^ (α' : ℝ)) ^ ((α : ℝ) / (α' : ℝ)) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (2 * B) ^ ((α : ℝ) / (α' : ℝ)) * dist x y ^ (α : ℝ) := by
                have hne' : (α' : ℝ) ≠ 0 := by exact_mod_cast hα'0.ne'
                rw [← Real.rpow_mul dist_nonneg, mul_div_cancel₀ _ hne']
        calc D = D ^ (1 - (α : ℝ) / (α' : ℝ)) * D ^ ((α : ℝ) / (α' : ℝ)) := hpow_eq
          _ ≤ (2 * d_inf k) ^ (1 - (α : ℝ) / (α' : ℝ)) *
              ((2 * B) ^ ((α : ℝ) / (α' : ℝ)) * dist x y ^ (α : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := by ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have h2d :
        Tendsto (fun k ↦ (2 * d_inf k) ^ (1 - (α : ℝ) / (α' : ℝ))) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const hθ.le).tendsto 0).comp
        (by simpa only [mul_zero] using hd_lim.const_mul (2 : ℝ))
      rwa [Real.zero_rpow hθ.ne'] at h1
    simpa only [zero_mul, add_zero] using hd_lim.add (h2d.mul tendsto_const_nhds)
  have hε2 : 0 < ε / 2 := half_pos hε
  have hall : ∀ i : Fin A.N, ∀ᶠ k in atTop,
      ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartVal i‖ < ε / 2 ∧
      ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartFDeriv i‖ < ε / 2 ∧
      ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartSecondFDeriv i‖ <
        ε / 2 := by
    intro i
    have h1 : ∀ᶠ k in atTop,
        ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartVal i‖ <
          ε / 2 := by
      have ht := tendsto_iff_dist_tendsto_zero.1 (hlim i).1
      filter_upwards [ht (Iio_mem_nhds hε2)] with k hk
      have heq : (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartVal i =
          (u (φ k)).chartVal i - uLim'.chartVal i := by
        rw [show (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartVal i =
            (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k))).chartVal i -
              uLim.chartVal i from rfl,
          ManifoldC2Alpha.ofHigherHolder_chartVal, ManifoldC2Alpha.ofHigherHolder_chartVal]
      rw [heq]; rw [← dist_eq_norm]; exact hk
    have h2 : ∀ᶠ k in atTop,
        ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartFDeriv i‖ <
          ε / 2 := by
      have ht := tendsto_iff_dist_tendsto_zero.1 (hlim i).2.1
      filter_upwards [ht (Iio_mem_nhds hε2)] with k hk
      have heq : (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartFDeriv i =
          (u (φ k)).chartFDeriv i - uLim'.chartFDeriv i := by
        rw [show (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartFDeriv i =
            (ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k))).chartFDeriv i -
              uLim.chartFDeriv i from rfl,
          ManifoldC2Alpha.ofHigherHolder_chartFDeriv, ManifoldC2Alpha.ofHigherHolder_chartFDeriv]
      rw [heq]; rw [← dist_eq_norm]; exact hk
    have h3 : ∀ᶠ k in atTop,
        ‖(ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim).chartSecondFDeriv i‖ <
          ε / 2 :=
      (hsec_tendsto i) (Iio_mem_nhds hε2)
    exact h1.and (h2.and h3)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hall)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖ManifoldC2Alpha.ofHigherHolder A hαlt.le (u (φ k)) - uLim‖ ≤ ε / 2 :=
    (ManifoldC2Alpha.norm_le_iff hε2.le).2 fun i ↦
      let ⟨h1, h2, h3⟩ := hN k hk i
      ⟨h1.le, h2.le, h3.le⟩
  linarith

end C2AlphaCompactness

end BandoMabuchi
end TauCeti

end
