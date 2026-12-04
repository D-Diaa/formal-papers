/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.ParallelTransport

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Change
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Parallel-Transport Basis Pseudo-Distance and Flat Witnesses

Symmetrized Hausdorff parallel-transport pseudo-distance `basisPseudoDist` between subsets of
tangent spaces along smooth curves on pseudo-Riemannian manifolds, continuity and frame-convergence
theorems, and flat pseudo-Euclidean / Lorentzian non-vacuity witnesses.

## Main declarations

- Basis pseudo-distance: `PseudoRiemannian.pointBasisPseudoDist`,
  `PseudoRiemannian.basisPseudoDist`, `PseudoRiemannian.pointBasisPseudoDist_nonneg`,
  `PseudoRiemannian.pointBasisPseudoDist_le`, `PseudoRiemannian.basisPseudoDist_nonneg`,
  `PseudoRiemannian.basisPseudoDist_comm`, `PseudoRiemannian.basisPseudoDist_le_of_forall`,
  `PseudoRiemannian.basisPseudoDist_self`, `PseudoRiemannian.abs_apply_curveParallelTransport_sub`,
  `PseudoRiemannian.basisPseudoDist_image_curveParallelTransport`,
  `PseudoRiemannian.tendsto_basisPseudoDist_of_tendsto_curveParallelTransport`,
  `PseudoRiemannian.tendsto_curveParallelTransport_apply_of_continuousAt`,
  `PseudoRiemannian.tendsto_basisPseudoDist_of_continuousAt_frame`,
  `PseudoRiemannian.tendsto_basisPseudoDist_basis`.
- Flat witnesses: `PseudoRiemannian.curveParallelTransport_constNondegenerateMetric`,
  `PseudoRiemannian.minkowski2Bilin`, `PseudoRiemannian.isSymm_minkowski2Bilin`,
  `PseudoRiemannian.nondegenerate_minkowski2Bilin`,
  `PseudoRiemannian.exists_minkowski2_parallelTransport_witness`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace PseudoRiemannian

section BasisPseudoDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Parallel-transport pseudo-distance from `u ∈ T_{γ(a)} M` to `B ⊆ T_{γ(b)} M`. -/
@[expose] def pointBasisPseudoDist (γ : ℝ → M) (a b : ℝ) (u : TangentSpace I (γ a))
    (B : Set (TangentSpace I (γ b))) : ℝ :=
  sInf ((fun w ↦ |g (γ b) (curveParallelTransport g γ a b u - w)
    (curveParallelTransport g γ a b u - w)|) '' B)

theorem pointBasisPseudoDist_def (γ : ℝ → M) (a b : ℝ) (u : TangentSpace I (γ a))
    (B : Set (TangentSpace I (γ b))) :
    pointBasisPseudoDist g γ a b u B =
      sInf ((fun w ↦ |g (γ b) (curveParallelTransport g γ a b u - w)
        (curveParallelTransport g γ a b u - w)|) '' B) := rfl

/-- `pointBasisPseudoDist` is always nonnegative. -/
theorem pointBasisPseudoDist_nonneg (γ : ℝ → M) (a b : ℝ) (u : TangentSpace I (γ a))
    (B : Set (TangentSpace I (γ b))) : 0 ≤ pointBasisPseudoDist g γ a b u B := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨w, -, rfl⟩; exact abs_nonneg _

/-- Upper bound on `pointBasisPseudoDist` from any element `w ∈ B`. -/
theorem pointBasisPseudoDist_le (γ : ℝ → M) (a b : ℝ) (u : TangentSpace I (γ a))
    {B : Set (TangentSpace I (γ b))} {w : TangentSpace I (γ b)} (hw : w ∈ B) :
    pointBasisPseudoDist g γ a b u B ≤
      |g (γ b) (curveParallelTransport g γ a b u - w)
        (curveParallelTransport g γ a b u - w)| := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩; rintro _ ⟨w', -, rfl⟩; exact abs_nonneg _

/-- Symmetrized Hausdorff parallel-transport pseudo-distance between `B₁ ⊆ T_{γ(a)} M` and
`B₂ ⊆ T_{γ(b)} M`. -/
@[expose] def basisPseudoDist (γ : ℝ → M) (a b : ℝ) (B₁ : Set (TangentSpace I (γ a)))
    (B₂ : Set (TangentSpace I (γ b))) : ℝ :=
  max (sSup ((fun u ↦ pointBasisPseudoDist g γ a b u B₂) '' B₁))
    (sSup ((fun w ↦ pointBasisPseudoDist g γ b a w B₁) '' B₂))

theorem basisPseudoDist_def (γ : ℝ → M) (a b : ℝ) (B₁ : Set (TangentSpace I (γ a)))
    (B₂ : Set (TangentSpace I (γ b))) :
    basisPseudoDist g γ a b B₁ B₂ =
      max (sSup ((fun u ↦ pointBasisPseudoDist g γ a b u B₂) '' B₁))
        (sSup ((fun w ↦ pointBasisPseudoDist g γ b a w B₁) '' B₂)) := rfl

/-- `basisPseudoDist` is always nonnegative. -/
theorem basisPseudoDist_nonneg (γ : ℝ → M) (a b : ℝ) (B₁ : Set (TangentSpace I (γ a)))
    (B₂ : Set (TangentSpace I (γ b))) : 0 ≤ basisPseudoDist g γ a b B₁ B₂ := by
  refine le_max_of_le_left (Real.sSup_nonneg ?_)
  rintro _ ⟨u, -, rfl⟩; exact pointBasisPseudoDist_nonneg g γ a b u B₂

/-- `basisPseudoDist` is symmetric under swapping `(a, B₁)` and `(b, B₂)`. -/
theorem basisPseudoDist_comm (γ : ℝ → M) (a b : ℝ) (B₁ : Set (TangentSpace I (γ a)))
    (B₂ : Set (TangentSpace I (γ b))) :
    basisPseudoDist g γ a b B₁ B₂ = basisPseudoDist g γ b a B₂ B₁ := max_comm _ _

/-- Upper bound on `basisPseudoDist` from uniform pointwise matching bounds. -/
theorem basisPseudoDist_le_of_forall (γ : ℝ → M) (a b : ℝ)
    {B₁ : Set (TangentSpace I (γ a))} {B₂ : Set (TangentSpace I (γ b))}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) {ε : ℝ}
    (h₁ : ∀ u ∈ B₁, ∃ w ∈ B₂,
      |g (γ b) (curveParallelTransport g γ a b u - w)
        (curveParallelTransport g γ a b u - w)| ≤ ε)
    (h₂ : ∀ w ∈ B₂, ∃ u ∈ B₁,
      |g (γ a) (curveParallelTransport g γ b a w - u)
        (curveParallelTransport g γ b a w - u)| ≤ ε) :
    basisPseudoDist g γ a b B₁ B₂ ≤ ε := by
  refine max_le (csSup_le (hB₁.image _) ?_) (csSup_le (hB₂.image _) ?_)
  · rintro _ ⟨u, hu, rfl⟩; obtain ⟨w, hw, hle⟩ := h₁ u hu
    exact (pointBasisPseudoDist_le g γ a b u hw).trans hle
  · rintro _ ⟨w, hw, rfl⟩; obtain ⟨u, hu, hle⟩ := h₂ w hw
    exact (pointBasisPseudoDist_le g γ b a w hu).trans hle

/-- The parallel-transport pseudo-distance from a nonempty set to itself at `a` is zero. -/
theorem basisPseudoDist_self (γ : ℝ → M) (a : ℝ) {B : Set (TangentSpace I (γ a))}
    (hB : B.Nonempty) : basisPseudoDist g γ a a B B = 0 := by
  refine le_antisymm ?_ (basisPseudoDist_nonneg g γ a a B B)
  refine basisPseudoDist_le_of_forall g γ a a hB hB ?_ ?_ <;> · intro u hu; exact ⟨u, hu, by simp⟩

/-- Squared metric difference between `P_{a,b}(u)` and `w` is invariant under reversing `a` and
`b`. -/
theorem abs_apply_curveParallelTransport_sub {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) (u : TangentSpace I (γ a)) (w : TangentSpace I (γ b)) :
    |g (γ b) (curveParallelTransport g γ a b u - w) (curveParallelTransport g γ a b u - w)| =
      |g (γ a) (curveParallelTransport g γ b a w - u) (curveParallelTransport g γ b a w - u)| := by
  have h1 := g.apply_curveParallelTransport hγ a b
    (u - curveParallelTransport g γ b a w) (u - curveParallelTransport g γ b a w)
  rw [map_sub, ← curveParallelTransport_symm g γ a b, LinearEquiv.apply_symm_apply] at h1
  have hsymm : g (γ a) (u - (curveParallelTransport g γ a b).symm w)
      (u - (curveParallelTransport g γ a b).symm w) =
      g (γ a) (curveParallelTransport g γ b a w - u) (curveParallelTransport g γ b a w - u) := by
    rw [curveParallelTransport_symm, ← neg_sub (curveParallelTransport g γ b a w) u]
    change (g (γ a) (-(curveParallelTransport g γ b a w - u)))
      (-(curveParallelTransport g γ b a w - u)) = _
    simp only [map_neg, neg_apply, neg_neg]
  rw [h1, hsymm]

/-- The parallel-transport pseudo-distance between a nonempty set `B` and its image under parallel
transport is zero. -/
theorem basisPseudoDist_image_curveParallelTransport {γ : ℝ → M} (a b : ℝ)
    {B : Set (TangentSpace I (γ a))} (hB : B.Nonempty) :
    basisPseudoDist g γ a b B (curveParallelTransport g γ a b '' B) = 0 := by
  refine le_antisymm ?_ (basisPseudoDist_nonneg g γ a b B _)
  refine basisPseudoDist_le_of_forall g γ a b hB (hB.image _) ?_ ?_
  · intro u hu; exact ⟨curveParallelTransport g γ a b u, mem_image_of_mem _ hu, by simp⟩
  · rintro _ ⟨u, hu, rfl⟩; refine ⟨u, hu, ?_⟩
    rw [← curveParallelTransport_symm g γ a b, LinearEquiv.symm_apply_apply, sub_self, map_zero]
    simp

private theorem tendsto_sum_of_forall {ι α F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) (f : ι → α → F) (c : ι → F)
    (l : Filter α) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Convergence of basis pseudo-distance under parallel-transport convergence of frame
vectors.** -/
theorem tendsto_basisPseudoDist_of_tendsto_curveParallelTransport {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {ι : Type*} [Finite ι] [Nonempty ι]
    (t₀ : ℝ) (b₀ : ι → TangentSpace I (γ t₀))
    {α : Type*} {l : Filter α} (τ : α → ℝ) (b : ∀ r : α, ι → TangentSpace I (γ (τ r)))
    (hconv : ∀ i : ι, Tendsto (fun r ↦ curveParallelTransport g γ (τ r) t₀ (b r i)) l (𝓝 (b₀ i))) :
    Tendsto (fun r ↦ basisPseudoDist g γ t₀ (τ r) (Set.range b₀) (Set.range (b r))) l (𝓝 0) := by
  let _ := Fintype.ofFinite ι
  let _ : NormedAddCommGroup (TangentSpace I (γ t₀)) := inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace ℝ (TangentSpace I (γ t₀)) := inferInstanceAs (NormedSpace ℝ E)
  let f : ι → α → ℝ := fun i r ↦
    |g (γ t₀) (curveParallelTransport g γ (τ r) t₀ (b r i) - b₀ i)
      (curveParallelTransport g γ (τ r) t₀ (b r i) - b₀ i)|
  have hf_lim : ∀ i : ι, Tendsto (f i) l (𝓝 0) := fun i ↦ by
    have hsub : Tendsto (fun r ↦ curveParallelTransport g γ (τ r) t₀ (b r i) - b₀ i) l (𝓝 0) := by
      simpa only [sub_self] using (hconv i).sub (tendsto_const_nhds (x := b₀ i))
    have hcont : Continuous (fun v : TangentSpace I (γ t₀) ↦ |g (γ t₀) v v|) :=
      continuous_abs.comp ((g (γ t₀)).continuous₂.comp (continuous_id.prodMk continuous_id))
    simpa only [Function.comp_def, map_zero, abs_zero] using hcont.continuousAt.tendsto.comp hsub
  have hsum_lim : Tendsto (fun r ↦ ∑ i : ι, f i r) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_sum_of_forall Finset.univ f (fun _ ↦ (0 : ℝ)) l fun i _ ↦ hf_lim i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun r ↦ basisPseudoDist_nonneg g γ t₀ (τ r) _ _) (fun r ↦ ?_)
  refine basisPseudoDist_le_of_forall g γ t₀ (τ r) (range_nonempty b₀) (range_nonempty (b r))
    ?_ ?_
  · rintro _ ⟨i, rfl⟩; refine ⟨b r i, mem_range_self i, ?_⟩
    rw [abs_apply_curveParallelTransport_sub g hγ t₀ (τ r) (b₀ i) (b r i)]
    exact Finset.single_le_sum (f := fun j ↦ f j r) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  · rintro _ ⟨i, rfl⟩; exact ⟨b₀ i, mem_range_self i,
      Finset.single_le_sum (f := fun j ↦ f j r) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)⟩

/-- If a family of tangent vectors `V` along a smooth curve `γ` is continuous at `t₀` into
`TangentBundle I M`, then its parallel transport back to `t₀` converges to `V t₀` as `t → t₀`. -/
theorem tendsto_curveParallelTransport_apply_of_continuousAt {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {V : ∀ t, TangentSpace I (γ t)} {t₀ : ℝ}
    (hV : ContinuousAt (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t₀) :
    Tendsto (fun t ↦ curveParallelTransport g γ t t₀ (V t)) (𝓝 t₀) (𝓝 (V t₀)) := by
  let e := trivializationAt E (TangentSpace I) (γ t₀)
  have ht₀_base := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t₀)
  let m := Module.finrank ℝ E; let bE : Basis (Fin m) ℝ E := Module.finBasis ℝ E
  let b₀ : Fin m → TangentSpace I (γ t₀) := fun j ↦ e.symmL ℝ (γ t₀) (bE j)
  let W : Fin m → ∀ t, TangentSpace I (γ t) := fun j t ↦ curveParallelTransport g γ t₀ t (b₀ j)
  have hWt₀ : ∀ j, W j t₀ = b₀ j := fun j ↦ by
    simp only [W, curveParallelTransport_self, LinearEquiv.refl_apply]
  have hsec_cont : ∀ (Y : ∀ t, TangentSpace I (γ t)),
      ContinuousAt (fun t ↦ TotalSpace.mk' E (γ t) (Y t)) t₀ →
      ContinuousAt (sectionCoord ℝ (F := E) γ Y (γ t₀)) t₀ := fun Y hY ↦ by
    have htarg : TotalSpace.mk' E (γ t₀) (Y t₀) ∈ e.source := e.mem_source.mpr ht₀_base
    have he_cont : ContinuousAt (e : TotalSpace E (TangentSpace I) → M × E)
        (TotalSpace.mk' E (γ t₀) (Y t₀)) :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds htarg)
    have hcomp : ContinuousAt (fun t ↦ (e (TotalSpace.mk' E (γ t) (Y t))).2) t₀ :=
      continuousAt_snd.tendsto.comp (he_cont.tendsto.comp hY.tendsto)
    refine hcomp.congr ?_
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds ht₀_base)] with t ht
    rw [sectionCoord_apply, e.continuousLinearMapAt_apply_of_mem ℝ ht]
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦
    Matrix.of fun i j ↦ bE.equivFun (sectionCoord ℝ (F := E) γ (W j) (γ t₀) t) i
  have hbE_cont : Continuous (bE.equivFun : E →ₗ[ℝ] (Fin m → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hA_cont : ContinuousAt A t₀ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    continuousAt_pi.mp (hbE_cont.continuousAt.comp
      (hsec_cont (W j) (contMDiff_curveParallelTransport g hγ t₀ (b₀ j) t₀).continuousAt)) i
  have hAt₀ : A t₀ = 1 := by
    ext i j; simp only [A, Matrix.of_apply, sectionCoord_apply, hWt₀ j, b₀]
    rw [e.continuousLinearMapAt_symmL ht₀_base, bE.equivFun_self]
    simp only [Matrix.one_apply]; split_ifs with hij hji <;> simp_all
  have hdet_ne : (A t₀).det ≠ 0 := by rw [hAt₀, Matrix.det_one]; exact one_ne_zero
  have hdet_nhds : ∀ᶠ t in 𝓝 t₀, (A t).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp hA_cont).eventually_ne hdet_ne
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ (A t).det⁻¹ • (A t).adjugate
  have hB_cont : ContinuousAt B t₀ :=
    ((continuous_id.matrix_det.continuousAt.comp hA_cont).inv₀ hdet_ne).smul
      ((Continuous.matrix_adjugate continuous_id).continuousAt.comp hA_cont)
  have hv_cont := hsec_cont V hV; let c : ℝ → Fin m → ℝ := fun t ↦
    B t *ᵥ (fun i ↦ bE.equivFun (sectionCoord ℝ (F := E) γ V (γ t₀) t) i)
  have hc_cont : ContinuousAt c t₀ := continuousAt_pi.mpr fun j ↦ by
    simp only [c, Matrix.mulVec, dotProduct]
    exact tendsto_sum_of_forall Finset.univ _ _ (𝓝 t₀) fun i _ ↦
      (continuousAt_pi.mp (continuousAt_pi.mp hB_cont j) i).mul
        (continuousAt_pi.mp (hbE_cont.continuousAt.comp hv_cont) i)
  have hP_eq : (fun t ↦ curveParallelTransport g γ t t₀ (V t)) =ᶠ[𝓝 t₀]
      fun t ↦ ∑ j : Fin m, c t j • b₀ j := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds ht₀_base), hdet_nhds] with t ht_base hdet
    have hsecV : sectionCoord ℝ (F := E) γ V (γ t₀) t =
        ∑ j : Fin m, c t j • sectionCoord ℝ (F := E) γ (W j) (γ t₀) t := by
      apply bE.equivFun.injective; rw [map_sum]; ext i; rw [Finset.sum_apply]
      have hAB : A t * B t = 1 := by
        simp only [B, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
          inv_mul_cancel₀ hdet, one_smul]
      have hmul : (A t *ᵥ c t) i = bE.equivFun (sectionCoord ℝ (F := E) γ V (γ t₀) t) i := by
        simp only [c, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      simpa only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, map_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm] using hmul.symm
    have hVt : V t = ∑ j : Fin m, c t j • W j t := by
      have h1 := congrArg (e.symmL ℝ (γ t)) hsecV
      have h2 : ∀ z : TangentSpace I (γ t), e.symmL ℝ (γ t)
          ((trivializationAt E (TangentSpace I) (γ t₀)).continuousLinearMapAt ℝ (γ t) z) = z :=
        fun z ↦ e.symmL_continuousLinearMapAt ht_base z
      simpa only [sectionCoord_apply, map_sum, map_smul, h2] using h1
    rw [hVt, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← curveParallelTransport_symm g γ t₀ t, LinearEquiv.symm_apply_apply]
  have hlim := tendsto_sum_of_forall Finset.univ (fun j t ↦ c t j • b₀ j)
    (fun j ↦ c t₀ j • b₀ j) (𝓝 t₀) fun j _ ↦
      (continuousAt_pi.mp hc_cont j).smul (tendsto_const_nhds (x := b₀ j))
  have hct₀ : (∑ j : Fin m, c t₀ j • b₀ j) = V t₀ := by
    have hBt₀ : B t₀ = 1 := by simp [B, hAt₀]
    have hc0 : c t₀ = fun i ↦ bE.equivFun (sectionCoord ℝ (F := E) γ V (γ t₀) t₀) i := by
      simp only [c, hBt₀, Matrix.one_mulVec]
    simp only [hc0, b₀, sectionCoord_apply]
    have hsum : (∑ j : Fin m, bE.equivFun (e.continuousLinearMapAt ℝ (γ t₀) (V t₀)) j • bE j) =
        e.continuousLinearMapAt ℝ (γ t₀) (V t₀) := by
      simpa only [Basis.equivFun_apply] using bE.sum_repr (e.continuousLinearMapAt ℝ (γ t₀) (V t₀))
    have hsum' : (∑ j : Fin m, bE.equivFun (e.continuousLinearMapAt ℝ (γ t₀) (V t₀)) j •
        e.symmL ℝ (γ t₀) (bE j)) = e.symmL ℝ (γ t₀)
        (∑ j : Fin m, bE.equivFun (e.continuousLinearMapAt ℝ (γ t₀) (V t₀)) j • bE j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
    rw [hsum', hsum, e.symmL_continuousLinearMapAt ht₀_base]
  rw [hct₀] at hlim; exact hlim.congr' hP_eq.symm

/-- **Convergence of basis pseudo-distance for a continuous moving frame along `γ`.** -/
theorem tendsto_basisPseudoDist_of_continuousAt_frame {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {ι : Type*} [Finite ι] [Nonempty ι]
    (t₀ : ℝ) (b : ∀ t : ℝ, ι → TangentSpace I (γ t))
    (hb : ∀ i : ι, ContinuousAt (fun t ↦ TotalSpace.mk' E (γ t) (b t i)) t₀) :
    Tendsto (fun t ↦ basisPseudoDist g γ t₀ t (Set.range (b t₀)) (Set.range (b t)))
      (𝓝 t₀) (𝓝 0) :=
  tendsto_basisPseudoDist_of_tendsto_curveParallelTransport g hγ t₀ (b t₀) id b fun i ↦
    tendsto_curveParallelTransport_apply_of_continuousAt g hγ (hb i)

/-- **Convergence of basis pseudo-distance for bundled `Basis` frames.** -/
theorem tendsto_basisPseudoDist_basis {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {ι : Type*} [Finite ι] [Nonempty ι] (t₀ : ℝ) (b₀ : Basis ι ℝ (TangentSpace I (γ t₀)))
    {α : Type*} {l : Filter α} (τ : α → ℝ) (b : ∀ r : α, Basis ι ℝ (TangentSpace I (γ (τ r))))
    (hconv : ∀ i : ι, Tendsto (fun r ↦ curveParallelTransport g γ (τ r) t₀ (b r i)) l (𝓝 (b₀ i))) :
    Tendsto (fun r ↦ basisPseudoDist g γ t₀ (τ r) (Set.range b₀) (Set.range (b r))) l (𝓝 0) :=
  tendsto_basisPseudoDist_of_tendsto_curveParallelTransport g hγ t₀ b₀ τ (fun r i ↦ b r i) hconv

end BasisPseudoDist

section FlatWitness

section GeneralFlat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem christoffelMap_constNondegenerateMetric_eq_zero
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    (x : E) :
    christoffelMap (Module.finBasis ℝ E)
      ((constNondegenerateMetric B hsymm hnd).leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x = 0 := by
  let g := constNondegenerateMetric B hsymm hnd; ext w u
  let W : Π z : E, TangentSpace 𝓘(ℝ, E) z := fun _ ↦ w; have hconstW : MDiffAt (T% W) x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hsym := covariantDerivative_symm_apply_symm (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E)
    (g.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) w u
  have hsym_eq : ∀ y z : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y z = z :=
    fun y z ↦ by
      have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
        simp [TangentBundle.trivializationAt_baseSet]
      rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply (R := ℝ) hy,
        TangentBundle.symmL_model_space]; rfl
  have hsym' : christoffelMap (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x w u =
      g.leviCivitaConnection W x u := by
    have h1 := hsym.symm; simp only [hsym_eq] at h1; exact h1
  rw [hsym', leviCivitaConnection_constNondegenerateMetric_apply B hsymm hnd hconstW u,
    leviCivitaConnection_const_model_space]
  change (0 : E →L[ℝ] E) u = 0; exact zero_apply u

/-- **Flat pseudo-Euclidean parallel transport witness.** In
`(E, constNondegenerateMetric B hsymm hnd)`, parallel transport along any smooth curve `γ : ℝ → E`
is the identity linear equivalence. -/
theorem curveParallelTransport_constNondegenerateMetric
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    {γ : ℝ → E} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) (a b : ℝ) :
    curveParallelTransport (constNondegenerateMetric B hsymm hnd) γ a b =
      LinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, E) (γ a)) := by
  let g := constNondegenerateMetric B hsymm hnd
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hconst_par : ∀ (x y : ℝ) (v : E), x ≤ y → curveParallelTransport g γ x y v = v := by
    intro x y v hxy; let V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t) := fun _ ↦ v
    have hsec : ∀ z : E, sectionCoord ℝ (F := E) γ V z = fun _ ↦ v := fun z ↦ by
      funext s; rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl
    have hV_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc x y) := fun t ht ↦ by
      refine (contDiffWithinAt_sectionCoord_iff (x := γ t) γ V (hγ.contMDiffOn t ht) (by simp)).1 ?_
      rw [hsec (γ t)]; exact contDiffWithinAt_const
    have hV_par : ∀ t ∈ Icc x y, alongCurveWithin g.leviCivitaConnection γ V (Icc x y) t = 0 := by
      intro t ht; rcases hxy.eq_or_lt with hxy_eq | _
      · rw [← hxy_eq] at ht ⊢; obtain rfl : t = x := by simpa using ht
        refine alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ fun hu ↦ ?_
        rw [Icc_self] at hu; exact one_ne_zero (hu.eq_deriv _ (hasDerivWithinAt_id t {t})
          ((hasDerivWithinAt_const t {t} t).congr (fun _ hx ↦ mem_singleton_iff.mp hx) rfl))
      · rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, hsec (γ t),
          derivWithin_fun_const, Pi.zero_apply,
          christoffelMap_constNondegenerateMetric_eq_zero B hsymm hnd (γ t),
          zero_apply, zero_apply, add_zero, map_zero]
    let v_x : TangentSpace 𝓘(ℝ, E) (γ x) := v
    have hγ_u : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (uIcc x y) := hγ.contMDiffOn
    have heq := eq_of_alongCurveWithin_eq_zero_of_contMDiffOn g.leviCivitaConnection
      hγ.contMDiffOn
      (by rw [← uIcc_of_le hxy]; exact contMDiffOn_curveParallelSection g hγ_u v_x) hV_smooth
      (fun t ht ↦ by
        rw [← uIcc_of_le hxy] at ht ⊢; exact alongCurveWithin_curveParallelSection g hγ_u v_x ht)
      hV_par ⟨le_rfl, hxy⟩ (by rw [curveParallelSection_apply_left]) ⟨hxy, le_rfl⟩
    rwa [curveParallelSection_apply_right] at heq
  ext v; rcases le_total a b with hab | hba
  · exact hconst_par a b v hab
  · let v_b : TangentSpace 𝓘(ℝ, E) (γ b) := v; have h1 := hconst_par b a v_b hba
    have h2 := congrArg (curveParallelTransport g γ a b) h1
    rw [← curveParallelTransport_symm g γ a b, LinearEquiv.apply_symm_apply] at h2; exact h2.symm

end GeneralFlat

/-- Standard 2D Minkowski bilinear form `B(u, v) = -u₀ v₀ + u₁ v₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def minkowski2Bilin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -u 0 * v 0 + u 1 * v 1
          map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u w ↦ by
        ext v; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp] theorem minkowski2Bilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    minkowski2Bilin u v = -u 0 * v 0 + u 1 * v 1 := by
  simp only [minkowski2Bilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

theorem isSymm_minkowski2Bilin : minkowski2Bilin.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowski2Bilin_apply]; ring⟩

private theorem eq_zero_of_forall_minkowski2Bilin {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ v, minkowski2Bilin u v = 0) : u = 0 := by
  ext i; fin_cases i
  · simpa [minkowski2Bilin_apply] using hu (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  · simpa [minkowski2Bilin_apply] using hu (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem nondegenerate_minkowski2Bilin : minkowski2Bilin.toBilinForm.Nondegenerate :=
  ⟨fun _ hu ↦ eq_zero_of_forall_minkowski2Bilin hu, fun _ hv ↦
    eq_zero_of_forall_minkowski2Bilin fun u ↦ by
      have h := hv u
      simp only [ContinuousLinearMap.toBilinForm_apply, minkowski2Bilin_apply] at h ⊢; linarith⟩

/-- **Lorentzian non-vacuity witness** on `constNondegenerateMetric minkowski2Bilin`: along the
curved smooth parabola `γ t = (t, t^2)` in Minkowski plane `E₁²`, parallel transport preserves
timelike, spacelike, and null vectors, yields explicit positive `basisPseudoDist` between
sheared frames, and converges to `0` as the shear parameter `ε → 0`. -/
theorem exists_minkowski2_parallelTransport_witness :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (M := EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ ∧
      (let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
       let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
       let n₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
       g.IsTimelikeAt (γ 1) (curveParallelTransport g γ 0 1 e₀) ∧
       g.IsSpacelikeAt (γ 1) (curveParallelTransport g γ 0 1 e₁) ∧
       g.IsNullAt (γ 1) (curveParallelTransport g γ 0 1 n₀) ∧
       0 < basisPseudoDist g γ 0 1
         {EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
         {EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
           EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
             (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} ∧
       Tendsto (fun ε : ℝ ↦ basisPseudoDist g γ 0 1
         (Set.range fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ))
         (Set.range fun i : Fin 2 ↦
           if i = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
           else EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
             ε • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
         (𝓝 0) (𝓝 0)) := by
  let g := constNondegenerateMetric minkowski2Bilin isSymm_minkowski2Bilin
    nondegenerate_minkowski2Bilin
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (t ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)
  refine ⟨g, γ, hγ, ?_⟩; let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let n₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hPT : ∀ a b : ℝ, curveParallelTransport g γ a b =
      LinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ a)) :=
    fun a b ↦ curveParallelTransport_constNondegenerateMetric
      minkowski2Bilin isSymm_minkowski2Bilin nondegenerate_minkowski2Bilin hγ a b
  have hg : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x), g x u v = minkowski2Bilin u v :=
    fun x u v ↦ constNondegenerateMetric_apply
      minkowski2Bilin isSymm_minkowski2Bilin nondegenerate_minkowski2Bilin x u v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [g.isTimelikeAt_curveParallelTransport_iff hγ 0 1 e₀,
      ContMDiffNondegenerateMetric.isTimelikeAt_iff, hg]; simp [e₀]
  · rw [g.isSpacelikeAt_curveParallelTransport_iff hγ 0 1 e₁,
      ContMDiffNondegenerateMetric.isSpacelikeAt_iff, hg]; simp [e₁]
  · rw [g.isNullAt_curveParallelTransport_iff hγ 0 1 n₀,
      ContMDiffNondegenerateMetric.isNullAt_iff, hg]
    simp only [minkowski2Bilin_apply, n₀, PiLp.add_apply, PiLp.single_apply, Fin.isValue]; norm_num
  · let u₀' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u₁' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let w₁' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) := u₀'
    let u₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) := u₁'
    let v₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 1) := u₀'
    let w₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 1) := w₁'
    let w₁₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) := w₁'
    have hw₁_eq : curveParallelTransport g γ 1 0 w₁ = w₁₀ := by rw [hPT 1 0]; rfl
    have hval0 : |g (γ 0) (w₁₀ - u₀) (w₁₀ - u₀)| = 3 / 4 := by
      have h : |(minkowski2Bilin (w₁' - u₀')) (w₁' - u₀')| = 3 / 4 := by
        rw [minkowski2Bilin_apply]; simp only [w₁', u₀', PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]; norm_num
      rw [hg]; exact h
    have hval1 : |g (γ 0) (w₁₀ - u₁) (w₁₀ - u₁)| = 1 / 4 := by
      have h : |(minkowski2Bilin (w₁' - u₁')) (w₁' - u₁')| = 1 / 4 := by
        rw [minkowski2Bilin_apply]; simp only [w₁', u₁', PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]; norm_num
      rw [hg]; exact h
    have hpt : pointBasisPseudoDist g γ 1 0 w₁ {u₀, u₁} = 1 / 4 := by
      rw [pointBasisPseudoDist_def, hw₁_eq]
      refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩
        ⟨u₁, by simp, hval1⟩) (le_csInf ((insert_nonempty u₀ {u₁}).image _) ?_)
      rintro _ ⟨w, hw, rfl⟩; dsimp only; rcases hw with rfl | rfl
      · rw [hval0]; norm_num
      · rw [hval1]
    exact lt_of_lt_of_le (by norm_num) (le_max_of_le_right (le_csSup
      ((Finite.insert v₀ (finite_singleton w₁)).image _).bddAbove ⟨w₁, Or.inr rfl, hpt⟩))
  · let b₀ : Fin 2 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 0) :=
      fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let b : ℝ → Fin 2 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (γ 1) :=
      fun ε i ↦ if i = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        else EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          ε • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    refine tendsto_basisPseudoDist_of_tendsto_curveParallelTransport g hγ 0 b₀ (fun _ ↦ 1) b
      fun i ↦ ?_
    rw [hPT 1 0]; fin_cases i
    · exact tendsto_const_nhds
    · have hlim : Tendsto (fun ε : ℝ ↦
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
            ε • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
          (𝓝 (0 : ℝ))
          (𝓝 ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
            (0 : ℝ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) :=
        tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
      rw [zero_smul, add_zero] at hlim; exact hlim

end FlatWitness

end PseudoRiemannian

end
