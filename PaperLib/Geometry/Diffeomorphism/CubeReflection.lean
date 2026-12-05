/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.UniformDiffeomorph
public import PaperLib.Geometry.Diffeomorphism.CubeReflection.BoxSwap
public import PaperLib.Geometry.Diffeomorphism.CubeReflection.Cantor
public import PaperLib.Geometry.Diffeomorphism.CubeReflection.Flatten
public import PaperLib.MeasureTheory.Covering.ApproximateDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Goldstein–Hajłasz Cube Reflection Theorem and Dimension-One Sharpness

This module proves the Goldstein–Hajłasz cube reflection theorem
(`EuclideanSpace.exists_cubeReflection_homeomorph`): for `2 ≤ n`, `CubeReflection.unitCube n`
(`= [0, 1]^n`) admits a homeomorphism `Φ` of `EuclideanSpace ℝ (Fin n)` fixing
`(interior (CubeReflection.unitCube n))ᶜ` (preserving `CubeReflection.unitCube n` and fixing
`frontier (CubeReflection.unitCube n)`) that is the uniform limit (with
its inverse, and in `Homeomorph.unifDist` on `CubeReflection.unitCube n`) of `C^∞` volume-preserving
diffeomorphisms `Φ_seq k` fixing compact subsets of `interior (CubeReflection.unitCube n)` and is
approximately differentiable a.e. on `CubeReflection.unitCube n` with approximate derivative
`lastCoordReflection n`.

It also proves dimension-`1` sharpness (`EuclideanSpace.not_exists_cubeReflection_dim_one` and
`EuclideanSpace.not_ae_hasApproxDiffAtOn_cubeReflection_dim_one`).

## Main declarations

* `EuclideanSpace.exists_cubeReflection_homeomorph`: Goldstein–Hajłasz cube reflection theorem.
* `EuclideanSpace.not_exists_cubeReflection_dim_one`: sharpness counterexample in dimension `1`.
* `EuclideanSpace.not_ae_hasApproxDiffAtOn_cubeReflection_dim_one`: a.e. non-existence in `n = 1`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace EuclideanSpace

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev EucDiffeo (n : ℕ) := Euc n ≃ₘ^∞⟮𝓘(ℝ, Euc n), 𝓘(ℝ, Euc n)⟯ Euc n

/-! ### 1. Disjoint-Support Homeomorphism Composition and Analytic Helpers -/

section Helpers

private lemma image_eq_of_eq_id_out {E : Type*} [TopologicalSpace E] (f : E ≃ₜ E)
    {K U : Set E} (hKU : K ⊆ U) (hf_out : ∀ x ∉ K, f x = x) : f '' U = U := by
  ext y; refine ⟨?_, fun hy ↦ ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hxK : x ∈ K
    · exact by_contra fun hy ↦ hy ((f.injective (hf_out (f x) fun h ↦ hy (hKU h))).symm ▸ hx)
    · rwa [hf_out x hxK]
  · by_contra hx; have h := hf_out (f.symm y) fun h ↦ hx (hKU h)
    rw [f.apply_symm_apply] at h; exact hx (h ▸ hy)

private def composeHomeoPrefix {E : Type*} [TopologicalSpace E]
    (M : ℕ) (φ : Fin M → E ≃ₜ E) : ℕ → E ≃ₜ E
  | 0 => Homeomorph.refl E
  | k + 1 =>
    (composeHomeoPrefix M φ k).trans (if hk : k < M then φ ⟨k, hk⟩ else Homeomorph.refl E)

private def composeHomeo {E : Type*} [TopologicalSpace E]
    (M : ℕ) (φ : Fin M → E ≃ₜ E) : E ≃ₜ E := composeHomeoPrefix M φ M

private lemma composeHomeo_spec {E : Type*} [TopologicalSpace E]
    {M : ℕ} (φ : Fin M → E ≃ₜ E) {U K : Fin M → Set E}
    (hU_disj : Pairwise (Disjoint on U)) (hKU : ∀ j, K j ⊆ U j)
    (hφ_out : ∀ j, ∀ x ∉ K j, φ j x = x) :
    (∀ x ∉ ⋃ j, K j, composeHomeo M φ x = x) ∧
    (∀ j : Fin M, ∀ x ∈ U j, composeHomeo M φ x = φ j x) ∧
    (∀ y ∉ ⋃ j, K j, (composeHomeo M φ).symm y = y) ∧
    (∀ j : Fin M, ∀ y ∈ U j, (composeHomeo M φ).symm y = (φ j).symm y) := by
  have hφ_U : ∀ (j : Fin M) x, x ∈ U j → φ j x ∈ U j := fun j x hx ↦
    (image_eq_of_eq_id_out (φ j) (hKU j) (hφ_out j)) ▸ ⟨x, hx, rfl⟩
  have haux : ∀ k ≤ M, (∀ x ∉ ⋃ j, K j, composeHomeoPrefix M φ k x = x) ∧
      (∀ j : Fin M, ∀ x ∈ U j,
        composeHomeoPrefix M φ k x = if j.1 < k then φ j x else x) := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_succ_le hk); have hkm : k < M := hk
      refine ⟨fun x hx ↦ ?_, fun j x hxU ↦ ?_⟩
      · rw [composeHomeoPrefix, Homeomorph.trans_apply]; simp only [hkm, ↓reduceDIte, ih_out x hx]
        exact hφ_out ⟨k, hkm⟩ x fun h ↦ hx (mem_iUnion.mpr ⟨⟨k, hkm⟩, h⟩)
      · rw [composeHomeoPrefix, Homeomorph.trans_apply]; simp only [hkm, ↓reduceDIte, ih_in j x hxU]
        rcases lt_trichotomy j.1 k with hjk | hjk | hjk
        · simp only [hjk, Nat.lt_succ_of_lt hjk, ↓reduceIte]
          exact hφ_out ⟨k, hkm⟩ _ fun hK ↦
            (hU_disj (Fin.ne_of_val_ne hjk.ne)).notMem_of_mem_left (hφ_U j x hxU) (hKU _ hK)
        · have h1 : ¬ j.1 < k := by omega
          have h2 : j.1 < k + 1 := by omega
          simp only [h1, h2, ↓reduceIte, show (⟨k, hkm⟩ : Fin M) = j from Fin.ext hjk.symm]
        · simp only [Nat.not_lt.mpr hjk.le, Nat.not_lt.mpr hjk, ↓reduceIte]
          exact hφ_out ⟨k, hkm⟩ _ fun hK ↦
            (hU_disj (Fin.ne_of_val_ne hjk.ne')).notMem_of_mem_left hxU (hKU _ hK)
  obtain ⟨hf_out, hf_in'⟩ := haux M le_rfl
  have hf_in : ∀ j : Fin M, ∀ x ∈ U j, composeHomeo M φ x = φ j x := fun j x hx ↦ by
    simpa only [composeHomeo, j.isLt, ↓reduceIte] using hf_in' j x hx
  refine ⟨hf_out, hf_in, fun y hy ↦ ?_, fun j y hy ↦ ?_⟩
  · have hnot : (composeHomeo M φ).symm y ∉ ⋃ j, K j := fun h ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have heq : y = φ j ((composeHomeo M φ).symm y) := by simpa using hf_in j _ (hKU j hj)
      by_cases hyK : y ∈ K j
      · exact hy (mem_iUnion.mpr ⟨j, hyK⟩)
      · exact hyK (((φ j).injective ((hφ_out j y hyK).trans heq)).symm ▸ hj)
    exact (hf_out _ hnot).symm.trans ((composeHomeo M φ).apply_symm_apply y)
  · have hmemU : (φ j).symm y ∈ U j := by
      by_contra hnot
      have hfix := hφ_out j ((φ j).symm y) fun h ↦ hnot (hKU j h)
      rw [(φ j).apply_symm_apply] at hfix
      exact hnot (hfix ▸ hy)
    exact (composeHomeo M φ).symm_apply_eq.mpr
      ((hf_in j _ hmemU).trans ((φ j).apply_symm_apply y)).symm

private lemma det_diffeomorph_symm {n : ℕ} (F : EucDiffeo n)
    (hdet : ∀ x, LinearMap.det (fderiv ℝ F x : Euc n →ₗ[ℝ] Euc n) = 1) :
    ∀ y, LinearMap.det (fderiv ℝ F.symm y : Euc n →ₗ[ℝ] Euc n) = 1 := fun y ↦ by
  have hc := fderiv_comp y
    (((contMDiff_iff_contDiff.mp F.contMDiff).differentiable (by simp)) (F.symm y))
    (((contMDiff_iff_contDiff.mp F.symm.contMDiff).differentiable (by simp)) y)
  rw [show F ∘ F.symm = id from funext F.right_inv, fderiv_id] at hc
  have hd := congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hc.symm)
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdet (F.symm y), one_mul] at hd
  simpa using hd

private lemma det_diffeomorph_mul {n : ℕ} (F G : EucDiffeo n)
    (hF : ∀ x, LinearMap.det (fderiv ℝ F x : Euc n →ₗ[ℝ] Euc n) = 1)
    (hG : ∀ x, LinearMap.det (fderiv ℝ G x : Euc n →ₗ[ℝ] Euc n) = 1) :
    ∀ x, LinearMap.det (fderiv ℝ (F * G) x : Euc n →ₗ[ℝ] Euc n) = 1 := fun x ↦ by
  have hc := fderiv_comp x
    (((contMDiff_iff_contDiff.mp F.contMDiff).differentiable (by simp)) (G x))
    (((contMDiff_iff_contDiff.mp G.contMDiff).differentiable (by simp)) x)
  change LinearMap.det (ContinuousLinearMap.toLinearMap (fderiv ℝ (F ∘ G) x)) = 1
  rw [hc, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hF (G x), hG x, mul_one]

private lemma uniformContinuous_of_eq_id_outside_compact {n : ℕ} {K : Set (Euc n)}
    (hK : IsCompact K) {f : Euc n → Euc n} (hf : Continuous f) (hf_out : ∀ x ∉ K, f x = x) :
    UniformContinuous f :=
  have hcs : HasCompactSupport (fun x ↦ f x - x) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hxK ↦ hx (by simp [hf_out x hxK])
  by simpa [add_sub_cancel] using
    uniformContinuous_id.add (hcs.uniformContinuous_of_continuous (hf.sub continuous_id))

private lemma image_add_box {n : ℕ} (a b : Fin n → ℝ) (c : Euc n) :
    (fun x ↦ x + c) '' box a b = box (fun k ↦ a k + c k) (fun k ↦ b k + c k) := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ k ↦ ?_, fun hy ↦ ⟨y - c, fun k ↦ ?_, sub_add_cancel y c⟩⟩
  · rw [← hxy, PiLp.add_apply]; exact ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
  · rw [PiLp.sub_apply]; exact ⟨by linarith [(hy k).1], by linarith [(hy k).2]⟩

private lemma volume_unitCube_sdiff_interior {n : ℕ} :
    volume (CubeReflection.unitCube n \ interior (CubeReflection.unitCube n)) = 0 := by
  have hsub : CubeReflection.unitCube n \ interior (CubeReflection.unitCube n) ⊆
      ⋃ i : Fin n, ({x : Euc n | x i = 0} ∪ {x : Euc n | x i = 1}) := by
    intro x ⟨hxQ, hx_int⟩
    rw [CubeReflection.unitCube_eq_box, mem_interior_box] at hx_int; push Not at hx_int
    obtain ⟨i, hi⟩ := hx_int; refine mem_iUnion.mpr ⟨i, ?_⟩
    if h0 : x i ≤ 0 then exact Or.inl (le_antisymm h0 (hxQ i).1)
    else exact Or.inr (le_antisymm (hxQ i).2 (not_lt.mp fun hlt ↦ hi ⟨not_le.mp h0, hlt⟩))
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hface : ∀ c : ℝ, volume {x : Euc n | x i = c} = 0 := fun c ↦ by
    let V := LinearMap.ker (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).toLinearMap
    have hV : V ≠ ⊤ := fun htop ↦ by
      have h : EuclideanSpace.single i (1 : ℝ) ∈ V := htop ▸ Submodule.mem_top
      change (EuclideanSpace.proj i) (EuclideanSpace.single i (1 : ℝ)) = 0 at h; simp at h
    have hpre : {x : Euc n | x i = c} =
        (fun x : Euc n ↦ x + (-EuclideanSpace.single i c)) ⁻¹' (V : Set (Euc n)) := by
      ext x; simp only [mem_preimage, SetLike.mem_coe, V, LinearMap.mem_ker]
      change x i = c ↔ (x + -EuclideanSpace.single i c) i = 0
      rw [PiLp.add_apply, PiLp.neg_apply, PiLp.single_eq_same, ← sub_eq_add_neg, sub_eq_zero]
    rw [hpre, measure_preimage_add_right]; exact Measure.addHaar_submodule volume V hV
  exact measure_union_null (hface 0) (hface 1)

private lemma ae_mem_essentialInterior_restrict {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K) :
    ∀ᵐ x ∂(volume.restrict K), x ∈ TauCeti.essentialInterior volume K :=
  (ae_restrict_iff'₀ hK.isClosed.measurableSet.nullMeasurableSet).2
    ((eventuallyEqSet_iff.1 (TauCeti.essentialInterior_ae_eq
      hK.isClosed.measurableSet.nullMeasurableSet)).mono fun _ hx ↦ hx.2)

private lemma hasApproxDiffAtOn_of_eqOn_affine {n : ℕ}
    {K : Set (Euc n)} (hK_sub : K ⊆ CubeReflection.unitCube n) (hK_cpt : IsCompact K)
    {Φ : Euc n → Euc n}
    (R : Euc n →L[ℝ] Euc n) (c : Euc n) (hΦ : ∀ x ∈ K, Φ x = R x + c) :
    ∀ᵐ x ∂(volume.restrict K), HasApproxDiffAtOn Φ (CubeReflection.unitCube n) x R := by
  filter_upwards [ae_restrict_mem hK_cpt.isClosed.measurableSet,
    ae_mem_essentialInterior_restrict hK_cpt] with x hxK hxdens ε hε
  refine TauCeti.essentialInterior_mono (fun y hyK ↦ ?_) hxdens; refine ⟨hK_sub hyK, ?_⟩
  have h0 : Φ y - Φ x - R (y - x) = 0 := by rw [hΦ y hyK, hΦ x hxK, map_sub]; abel
  rw [h0, norm_zero]; exact mul_nonneg hε.le (norm_nonneg _)

private lemma hasApproxDiffAtOn_transfer_of_eqOn {n : ℕ}
    {C : Set (Euc n)} (hC_sub : C ⊆ CubeReflection.unitCube n) (hC_cpt : IsCompact C)
    {Φ H : Euc n → Euc n} (R : Euc n →L[ℝ] Euc n) (hEq : EqOn Φ H C)
    (hH : ∀ᵐ x ∂(volume.restrict C), HasApproxDiffAtOn H (CubeReflection.unitCube n) x R) :
    ∀ᵐ x ∂(volume.restrict C), HasApproxDiffAtOn Φ (CubeReflection.unitCube n) x R := by
  filter_upwards [hH, ae_restrict_mem hC_cpt.isClosed.measurableSet,
    ae_mem_essentialInterior_restrict hC_cpt] with x hHx hxC hxdens ε hε
  have hinter : x ∈ TauCeti.essentialInterior volume
      (C ∩ {y ∈ CubeReflection.unitCube n | ‖H y - H x - R (y - x)‖ ≤ ε * ‖y - x‖}) := by
    rw [TauCeti.essentialInterior_inter hC_cpt.isClosed.measurableSet.nullMeasurableSet]
    exact ⟨hxdens, hHx ε hε⟩
  refine TauCeti.essentialInterior_mono (fun y hy ↦ ?_) hinter
  obtain ⟨hyC, _, hyH⟩ := hy; refine ⟨hC_sub hyC, ?_⟩; rwa [hEq hyC, hEq hxC]

private lemma ennreal_rat_lt_one (a b : ℕ) (hab : a < b) (hb : b ≠ 0) :
    (a : ℝ≥0∞) / b < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hb))
    (Or.inl (ENNReal.natCast_ne_top b)), one_mul]
  exact_mod_cast hab

end Helpers

/-! ### 2. Inductive Besicovitch–Cantor Stage Construction -/

section StageConstruction

private structure ReflectionStage {n : ℕ} (hn : 2 ≤ n) (m : ℕ) where
  C : Set (Euc n)
  C_sub : C ⊆ interior (CubeReflection.unitCube n)
  C_cpt : IsCompact C
  vol_diff : volume (CubeReflection.unitCube n \ C) ≤ (3 / 4 : ℝ≥0∞) ^ m
  H : Euc n ≃ₜ Euc n
  H_out : ∀ x ∉ interior (CubeReflection.unitCube n), H x = x
  H_seq : ℕ → EucDiffeo n
  H_seq_out : ∀ k,
    ∃ K_k ⊆ interior (CubeReflection.unitCube n), IsCompact K_k ∧ ∀ x ∉ K_k, H_seq k x = x
  H_seq_det : ∀ k x, LinearMap.det (fderiv ℝ (H_seq k) x : Euc n →ₗ[ℝ] Euc n) = 1
  H_seq_unif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
    (∀ x, dist (H_seq k x) (H x) < η) ∧ (∀ x, dist ((H_seq k).symm x) (H.symm x) < η)
  H_seq_agree : ∀ S ⊆ interior (CubeReflection.unitCube n) \ C, IsCompact S →
    ∃ W, IsOpen W ∧ S ⊆ W ∧ ∃ N : ℕ, ∀ k ≥ N, EqOn (H_seq k) H W
  H_ae_refl : ∀ᵐ x ∂(volume.restrict C), HasApproxDiffAtOn H (CubeReflection.unitCube n) x
    (lastCoordReflection n (by omega) : Euc n →L[ℝ] Euc n)

private structure ReflectionStageStep {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) where
  next : ReflectionStage hn (m + 1)
  C_sub_next : s.C ⊆ next.C
  H_eqOn_C : EqOn next.H s.H s.C
  dist_H_le : ∀ x, dist (next.H x) (s.H x) ≤ (2⁻¹ : ℝ) ^ (m + 2)
  dist_H_symm_le : ∀ y, dist (next.H.symm y) (s.H.symm y) ≤ (2⁻¹ : ℝ) ^ (m + 2)

private def stageZero {n : ℕ} (hn : 2 ≤ n) : ReflectionStage hn 0 :=
  { C := ∅, C_sub := empty_subset _, C_cpt := isCompact_empty
    vol_diff := by simp only [sdiff_empty, CubeReflection.volume_unitCube, pow_zero, le_rfl]
    H := Homeomorph.refl (Euc n), H_out := fun _ _ ↦ rfl
    H_seq := fun _ ↦ Diffeomorph.refl 𝓘(ℝ, Euc n) (Euc n) ∞
    H_seq_out := fun _ ↦ ⟨∅, empty_subset _, isCompact_empty, fun _ _ ↦ rfl⟩
    H_seq_det := fun _ x ↦ by
      change LinearMap.det
        (ContinuousLinearMap.toLinearMap (fderiv ℝ (id : Euc n → Euc n) x)) = 1
      simp
    H_seq_unif := fun η hη ↦ ⟨0, fun _ _ ↦
      ⟨fun x ↦ by change dist x x < η; simpa, fun y ↦ by change dist y y < η; simpa⟩⟩
    H_seq_agree := fun _ hS _ ↦
      ⟨interior (CubeReflection.unitCube n), isOpen_interior, hS.trans sdiff_subset,
        0, fun _ _ _ _ ↦ rfl⟩
    H_ae_refl := by simp }

private def LocalFlattenSpec {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (s : ReflectionStage hn m)
    (p : Euc n) (r : ℝ) : Prop :=
  0 < r ∧ r < (2⁻¹ : ℝ) ^ (m + 3) ∧ closedBall p r ⊆ interior (CubeReflection.unitCube n) \ s.C ∧
    (∀ x ∈ ball p r, dist (s.H x) (s.H p) < (2⁻¹ : ℝ) ^ (m + 3)) ∧
    ∃ K_D ⊆ s.H '' ball p r, IsCompact K_D ∧
      ∃ (M : ℕ) (_ : 0 < M) (q_lo q_hi : Fin M → (Fin n → ℝ)) (c : Fin M → Euc n),
        (∀ j i, q_lo j i < q_hi j i) ∧ (∀ j, box (q_lo j) (q_hi j) ⊆ ball p r) ∧
        Pairwise (Disjoint on fun j ↦ box (q_lo j) (q_hi j)) ∧
        (1 / 2 : ℝ≥0∞) * volume (closedBall p r) <
          ∑ j : Fin M, volume (box (q_lo j) (q_hi j)) ∧
        ∃ D : EucDiffeo n, (∀ y ∉ K_D, D y = y) ∧
          (∀ y, LinearMap.det (fderiv ℝ D y : Euc n →ₗ[ℝ] Euc n) = 1) ∧
          (∀ j, ∀ x ∈ box (q_lo j) (q_hi j), D (s.H x) = x + c j)

private lemma exists_local_flatten_at {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) {p : Euc n} (hp : p ∈ interior (CubeReflection.unitCube n) \ s.C)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∃ r ∈ Ioo 0 δ₀, LocalFlattenSpec hn s p r := by
  classical
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.sdiff s.C_cpt.isClosed) p hp
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_dist⟩ := Metric.continuousAt_iff.mp
    s.H.continuous.continuousAt ((2⁻¹ : ℝ) ^ (m + 3)) (by positivity)
  let ρ_p := min (min (ρ₁ / 2) (δ₀ / 2)) (min (ρ₂ / 2) ((2⁻¹ : ℝ) ^ (m + 3)))
  have hρ_pos : 0 < ρ_p := by positivity
  have hcb_U : closedBall p ρ_p ⊆ interior (CubeReflection.unitCube n) \ s.C :=
    (closedBall_subset_ball
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (half_lt_self hρ₁_pos))).trans hρ₁_sub
  obtain ⟨W, _, hW_sub, N, hN⟩ :=
    s.H_seq_agree (closedBall p ρ_p) hcb_U (isCompact_closedBall p ρ_p)
  have hball_W : ball p ρ_p ⊆ W := ball_subset_closedBall.trans hW_sub
  obtain ⟨r, hr_Ioo, hr_ball, K_G, hK_G_sub, hK_G_cpt, M, hM_pos, q_lo, q_hi, c,
      hq_lt, hQ_sub, hQ_disj, hvol_pack, G, hG_out, hG_det, hG_in⟩ :=
    exists_diffeomorph_flatten_on_subcubes hn isOpen_ball (s.H_seq N) (s.H_seq_det N)
      (mem_ball_self hρ_pos) hρ_pos
  have him_eq : s.H_seq N '' K_G = s.H '' K_G := image_congr fun x hx ↦
    hN N le_rfl (hball_W (hr_ball (ball_subset_closedBall (hK_G_sub hx))))
  refine ⟨r, ⟨hr_Ioo.1, hr_Ioo.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (half_le_self hδ₀.le)))⟩, hr_Ioo.1,
    hr_Ioo.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
    (closedBall_subset_closedBall hr_Ioo.2.le).trans hcb_U, fun x hx ↦ hρ₂_dist (mem_ball.mp
      (ball_subset_ball (hr_Ioo.2.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
        (half_le_self hρ₂_pos.le)))) hx)),
    s.H '' K_G, image_mono hK_G_sub, hK_G_cpt.image s.H.continuous, M, hM_pos, q_lo, q_hi, c,
    hq_lt, hQ_sub, hQ_disj, hvol_pack, G * (s.H_seq N)⁻¹, fun y hy ↦ ?_,
    det_diffeomorph_mul G (s.H_seq N)⁻¹ hG_det
      (det_diffeomorph_symm (s.H_seq N) (s.H_seq_det N)), fun j x hx ↦ ?_⟩
  · have hy_not : (s.H_seq N).symm y ∉ K_G := fun h ↦
      hy (him_eq ▸ ⟨(s.H_seq N).symm y, h, (s.H_seq N).apply_symm_apply y⟩)
    change G ((s.H_seq N).symm y) = y; rw [hG_out _ hy_not, (s.H_seq N).apply_symm_apply]
  · have hx_eq : s.H x = s.H_seq N x :=
      (hN N le_rfl (hball_W (hr_ball (ball_subset_closedBall (hQ_sub j hx))))).symm
    change G ((s.H_seq N).symm (s.H x)) = x + c j
    rw [hx_eq, (s.H_seq N).symm_apply_apply x, hG_in j x hx]

private structure BesicovitchFlattenData {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) where
  L : ℕ
  p_i : Fin L → Euc n
  r_i : Fin L → ℝ
  ball_disj : Pairwise (Disjoint on fun i ↦ closedBall (p_i i) (r_i i))
  spec : ∀ i, LocalFlattenSpec hn s (p_i i) (r_i i)
  cover_vol : (7 / 8 : ℝ≥0∞) * volume (interior (CubeReflection.unitCube n) \ s.C) <
    ∑ i : Fin L, volume (closedBall (p_i i) (r_i i))

private def besicovitchFlattenData {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) (hU0 : volume (interior (CubeReflection.unitCube n) \ s.C) ≠ 0) :
    BesicovitchFlattenData hn s := by
  classical
  let U : Set (Euc n) := interior (CubeReflection.unitCube n) \ s.C
  have hU_lt : volume U < ⊤ := (measure_mono (sdiff_subset.trans interior_subset)).trans_lt
    (by rw [CubeReflection.volume_unitCube]; exact ENNReal.one_lt_top)
  have hcov := Besicovitch.exists_disjoint_closedBall_covering_ae volume
    (fun p ↦ {r | LocalFlattenSpec hn s p r}) U
    (fun p hp δ hδ ↦ let ⟨r, hr, h⟩ := exists_local_flatten_at hn s hp hδ; ⟨r, h, hr⟩)
    (fun _ ↦ 1) (fun _ _ ↦ one_pos)
  let t := hcov.choose; let r_fn := hcov.choose_spec.choose; have ht := hcov.choose_spec.choose_spec
  have hcov_vol : volume (⋃ p : t, closedBall (p : Euc n) (r_fn p)) = volume U := by
    let B := ⋃ p : t, closedBall (p : Euc n) (r_fn p)
    have hnull : volume (U \ B) = 0 := by
      rw [show B = ⋃ x ∈ t, closedBall x (r_fn x) by ext x; simp [B]]; exact ht.2.2.2.1
    refine le_antisymm (measure_mono (iUnion_subset fun p ↦ (ht.2.2.1 p p.2).1.2.2.1))
      ((measure_mono (s := U) (t := B ∪ (U \ B)) fun x hx ↦
        if hx' : x ∈ B then Or.inl hx' else Or.inr ⟨hx, hx'⟩).trans
        ((measure_union_le B (U \ B)).trans (by rw [hnull, add_zero])))
  have hcov_sum : volume U = ∑' p : t, volume (closedBall (p : Euc n) (r_fn p)) := by
    have : Countable t := ht.1.to_subtype; rw [← hcov_vol]
    exact measure_iUnion (fun p₁ p₂ hne ↦ ht.2.2.2.2 p₁.2 p₂.2 (Subtype.val_injective.ne hne))
      (fun _ ↦ isClosed_closedBall.measurableSet)
  have hlt_vol : (7 / 8 : ℝ≥0∞) * volume U <
      ⨆ s_fin : Finset t, ∑ p ∈ s_fin, volume (closedBall (p : Euc n) (r_fn p)) := by
    rw [← tsum_eq_iSup_sum, ← hcov_sum, mul_comm (7 / 8 : ℝ≥0∞)]
    simpa only [mul_one, Nat.cast_ofNat] using
      ENNReal.mul_lt_mul_right hU0 hU_lt.ne (ennreal_rat_lt_one 7 8 (by norm_num) (by norm_num))
  let F_t : Finset (Euc n) := (lt_iSup_iff.mp hlt_vol).choose.image Subtype.val
  have hF_sub : (F_t : Set (Euc n)) ⊆ t := fun p hp ↦ by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; exact q.2
  have hF_vol : (7 / 8 : ℝ≥0∞) * volume U < ∑ p ∈ F_t, volume (closedBall p (r_fn p)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    exact (lt_iSup_iff.mp hlt_vol).choose_spec
  let L := F_t.card; let eL : Fin L ≃ F_t := F_t.equivFin.symm
  let p_i : Fin L → Euc n := fun i ↦ (eL i : Euc n); let r_i : Fin L → ℝ := fun i ↦ r_fn (p_i i)
  refine
    { L := L, p_i := p_i, r_i := r_i
      ball_disj := fun i₁ i₂ hne ↦ ht.2.2.2.2 (hF_sub (eL i₁).2) (hF_sub (eL i₂).2)
        fun h ↦ hne (eL.injective (Subtype.ext h))
      spec := fun i ↦ (ht.2.2.1 (p_i i) (hF_sub (eL i).2)).1
      cover_vol := hF_vol.trans_eq (by
        rw [← Finset.sum_coe_sort F_t (fun p ↦ volume (closedBall p (r_fn p)))]
        exact Fintype.sum_equiv eL.symm _ (fun i ↦ volume (closedBall (p_i i) (r_i i)))
          fun p ↦ by simp [p_i, r_i]) }

private lemma buildNextStage_unif_aux {n : ℕ}
    {s_H : Euc n ≃ₜ Euc n} {s_H_seq : ℕ → EucDiffeo n}
    (s_H_out : ∀ x ∉ interior (CubeReflection.unitCube n), s_H x = x)
    (s_H_unif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
      (∀ x, dist (s_H_seq k x) (s_H x) < η) ∧
      (∀ x, dist ((s_H_seq k).symm x) (s_H.symm x) < η))
    {K_D_all K_c_all : Set (Euc n)} (hK_D : IsCompact K_D_all) (hK_c : IsCompact K_c_all)
    {D_all : EucDiffeo n} {Ψ : Euc n ≃ₜ Euc n} (hD_out : ∀ y ∉ K_D_all, D_all y = y)
    (Ψ_seq : ℕ → EucDiffeo n) (hΨ_out : ∀ y ∉ K_c_all, Ψ y = y)
    (hΨ_unif : ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
      (∀ y, dist (Ψ_seq k y) (Ψ y) < η) ∧ (∀ y, dist ((Ψ_seq k).symm y) (Ψ.symm y) < η)) :
    ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
      (∀ x, dist (((Ψ_seq k) * D_all * (s_H_seq k)) x)
        ((s_H.trans (D_all.toHomeomorph.trans Ψ)) x) < η) ∧
      (∀ y, dist (((Ψ_seq k) * D_all * (s_H_seq k)).symm y)
        ((s_H.trans (D_all.toHomeomorph.trans Ψ)).symm y) < η) := by
  intro η hη
  have hΨD_uc : UniformContinuous (fun y ↦ Ψ (D_all y)) :=
    uniformContinuous_of_eq_id_outside_compact (hK_D.union hK_c)
      (Ψ.continuous.comp D_all.continuous) fun y hy ↦ by
        rw [hD_out y fun h ↦ hy (Or.inl h), hΨ_out y fun h ↦ hy (Or.inr h)]
  have hSD_uc : UniformContinuous (fun y ↦ s_H.symm (D_all.symm y)) :=
    (uniformContinuous_of_eq_id_outside_compact
      (CubeReflection.isCompact_unitCube n) s_H.symm.continuous
      fun y hy ↦ s_H.symm_apply_eq.mpr (s_H_out y fun h ↦ hy (interior_subset h)).symm).comp
      (uniformContinuous_of_eq_id_outside_compact hK_D D_all.symm.continuous fun y hy ↦
        D_all.symm_apply_eq.mpr (hD_out y hy).symm)
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.uniformContinuous_iff.mp hΨD_uc (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := Metric.uniformContinuous_iff.mp hSD_uc (η / 2) (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := hΨ_unif (η / 2) (half_pos hη); obtain ⟨N₂, hN₂⟩ := s_H_unif δ₁ hδ₁
  obtain ⟨N₃, hN₃⟩ := hΨ_unif δ₂ hδ₂; obtain ⟨N₄, hN₄⟩ := s_H_unif (η / 2) (half_pos hη)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun k hk ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · have h1 := (hN₁ k (((le_max_left _ _).trans (le_max_left _ _)).trans hk)).1
      (D_all (s_H_seq k x))
    have h2 := hδ₁s ((hN₂ k (((le_max_right _ _).trans (le_max_left _ _)).trans hk)).1 x)
    change dist (Ψ_seq k (D_all (s_H_seq k x))) (Ψ (D_all (s_H x))) < η
    exact (dist_triangle _ (Ψ (D_all (s_H_seq k x))) _).trans_lt (by linarith)
  · have h4 := (hN₄ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)).2
      (D_all.symm ((Ψ_seq k).symm y))
    have h3 := hδ₂s ((hN₃ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)).2 y)
    change dist ((s_H_seq k).symm (D_all.symm ((Ψ_seq k).symm y)))
      (s_H.symm (D_all.symm (Ψ.symm y))) < η
    exact (dist_triangle _ (s_H.symm (D_all.symm ((Ψ_seq k).symm y))) _).trans_lt (by linarith)

private lemma buildNextStage_vol_diff {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (s : ReflectionStage hn m)
    (b : BesicovitchFlattenData hn s) {Idx : Type} [Fintype Idx]
    {M : Fin b.L → ℕ} {q_lo q_hi : ∀ i, Fin (M i) → (Fin n → ℝ)}
    (hvol_pack : ∀ i, (1 / 2 : ℝ≥0∞) * volume (closedBall (b.p_i i) (b.r_i i)) <
      ∑ j : Fin (M i), volume (box (q_lo i j) (q_hi i j)))
    {Q_box C_idx : Idx → Set (Euc n)}
    (hsum_Q : ∑ idx : Idx, volume (Q_box idx) =
      ∑ i : Fin b.L, ∑ j : Fin (M i), volume (box (q_lo i j) (q_hi i j)))
    (hC_sub_U : ∀ idx, C_idx idx ⊆ interior (CubeReflection.unitCube n) \ s.C)
    (hC_cpt : ∀ idx, IsCompact (C_idx idx)) (hC_disj : Pairwise (Disjoint on C_idx))
    (hC_vol : ∀ idx, (2 / 3 : ℝ≥0∞) * volume (Q_box idx) ≤ volume (C_idx idx)) :
    volume (CubeReflection.unitCube n \ (s.C ∪ ⋃ idx, C_idx idx)) ≤ (3 / 4 : ℝ≥0∞) ^ (m + 1) := by
  let Q := CubeReflection.unitCube n; let U := interior Q \ s.C
  have hU_lt : volume U < ⊤ := (measure_mono (sdiff_subset.trans interior_subset)).trans_lt
    (by rw [CubeReflection.volume_unitCube]; exact ENNReal.one_lt_top)
  have hvol_C : (7 / 24 : ℝ≥0∞) * volume U < volume (⋃ idx, C_idx idx) := by
    rw [(measure_iUnion hC_disj fun idx ↦ (hC_cpt idx).isClosed.measurableSet).trans
      (tsum_fintype _)]
    have h23 : (2 / 3 : ℝ≥0∞) * ∑ idx : Idx, volume (Q_box idx) ≤
        ∑ idx : Idx, volume (C_idx idx) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun idx _ ↦ hC_vol idx
    have h12 : (1 / 2 : ℝ≥0∞) * ∑ i : Fin b.L, volume (closedBall (b.p_i i) (b.r_i i)) <
        ∑ idx : Idx, volume (Q_box idx) := by
      rw [hsum_Q, Finset.mul_sum]
      have : Nonempty (Fin b.L) := by_contra fun h ↦ by
        rw [not_nonempty_iff] at h
        have h0 := b.cover_vol; rw [Finset.univ_eq_empty, Finset.sum_empty] at h0
        exact not_lt_zero h0
      exact ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hvol_pack i
    have hmul : (7 / 24 : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (7 / 8 : ℝ≥0∞)) :=
      (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.div_ne_top (by norm_num) (by norm_num))))).mp (by simp; norm_num)
    rw [hmul, mul_assoc, mul_assoc]
    have hstep1 := (ENNReal.mul_right_strictMono
      (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) b.cover_vol).trans h12
    exact (ENNReal.mul_right_strictMono (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) hstep1).trans_le h23
  have hsub1 : Q \ (s.C ∪ ⋃ idx, C_idx idx) ⊆ (Q \ interior Q) ∪ (U \ ⋃ idx, C_idx idx) :=
    fun x ⟨hxQ, hxn⟩ ↦ by
      simp only [mem_union, not_or] at hxn
      if hxi : x ∈ interior Q then exact Or.inr ⟨⟨hxi, hxn.1⟩, hxn.2⟩
      else exact Or.inl ⟨hxQ, hxi⟩
  have h1 : volume (Q \ (s.C ∪ ⋃ idx, C_idx idx)) ≤ volume (U \ ⋃ idx, C_idx idx) :=
    (measure_mono hsub1).trans ((measure_union_le _ _).trans
      (by rw [volume_unitCube_sdiff_interior, zero_add]))
  have hU_sub : (⋃ idx, C_idx idx) ⊆ U := iUnion_subset hC_sub_U
  have h2 : volume (U \ ⋃ idx, C_idx idx) ≤ (3 / 4 : ℝ≥0∞) * volume U := by
    rw [measure_sdiff hU_sub
      (MeasurableSet.iUnion fun idx ↦ (hC_cpt idx).isClosed.measurableSet).nullMeasurableSet
      ((measure_mono hU_sub).trans_lt hU_lt).ne]
    have hge : (1 : ℝ≥0∞) ≤ 3 / 4 + 7 / 24 := by
      have h := ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 3 / 4 + 7 / 24)
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_ofNat] at h
    have hsum : volume U ≤ (3 / 4 : ℝ≥0∞) * volume U + (7 / 24 : ℝ≥0∞) * volume U := by
      rw [← add_mul]; simpa only [one_mul] using mul_le_mul_left hge (volume U)
    exact tsub_le_iff_right.mpr (hsum.trans (add_le_add_right hvol_C.le _))
  calc volume (Q \ (s.C ∪ ⋃ idx, C_idx idx)) ≤ (3 / 4 : ℝ≥0∞) * volume U := h1.trans h2
    _ ≤ (3 / 4 : ℝ≥0∞) * volume (Q \ s.C) := by
        gcongr; exact sdiff_subset_sdiff_left interior_subset
    _ ≤ (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ m := by gcongr; exact s.vol_diff
    _ = (3 / 4 : ℝ≥0∞) ^ (m + 1) := by rw [pow_succ']

private lemma compose_cantor_family_spec {n : ℕ} {Idx : Type} [Fintype Idx]
    (eIdx : Idx ≃ Fin (Fintype.card Idx)) {U_box K_c : Idx → Set (Euc n)}
    (hU_disj : Pairwise (Disjoint on U_box)) (hKc_sub : ∀ idx, K_c idx ⊆ U_box idx)
    (ψ : Idx → Euc n ≃ₜ Euc n) (hψ_out : ∀ idx, ∀ x ∉ K_c idx, ψ idx x = x)
    (ψ_seq : Idx → ℕ → EucDiffeo n) (hψseq_out : ∀ idx k, ∀ x ∉ K_c idx, ψ_seq idx k x = x)
    (hψseq_unif : ∀ idx, ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N,
      (∀ x, dist (ψ_seq idx k x) (ψ idx x) < η) ∧
      (∀ x, dist ((ψ_seq idx k).symm x) ((ψ idx).symm x) < η)) :
    let N := Fintype.card Idx
    let Ψ := composeHomeo N (fun r ↦ ψ (eIdx.symm r))
    let Ψ_seq : ℕ → EucDiffeo n := fun k ↦ composeDiffeo N (fun r ↦ ψ_seq (eIdx.symm r) k)
    (∀ x ∉ ⋃ idx, K_c idx, Ψ x = x) ∧ (∀ y ∉ ⋃ idx, K_c idx, Ψ.symm y = y) ∧
    (∀ idx, ∀ x ∈ U_box idx, Ψ x = ψ idx x) ∧
    (∀ idx, ∀ y ∈ U_box idx, Ψ.symm y = (ψ idx).symm y) ∧
    (∀ k, ∀ x ∉ ⋃ idx, K_c idx, Ψ_seq k x = x) ∧
    (∀ k idx, ∀ x ∈ U_box idx, Ψ_seq k x = ψ_seq idx k x) ∧
    (∀ η > 0, ∃ M : ℕ, ∀ k ≥ M,
      (∀ y, dist (Ψ_seq k y) (Ψ y) < η) ∧
      (∀ y, dist ((Ψ_seq k).symm y) (Ψ.symm y) < η)) := by
  intro N Ψ Ψ_seq
  let U_fin := fun r ↦ U_box (eIdx.symm r); let K_fin := fun r ↦ K_c (eIdx.symm r)
  have hU_fin : Pairwise (Disjoint on U_fin) := fun r₁ r₂ h ↦ hU_disj (eIdx.symm.injective.ne h)
  have hK_fin : ∀ r, K_fin r ⊆ U_fin r := fun r ↦ hKc_sub (eIdx.symm r)
  have hΨ_spec := composeHomeo_spec (fun r ↦ ψ (eIdx.symm r)) hU_fin hK_fin
    (fun r ↦ hψ_out (eIdx.symm r))
  have hΨ_out : ∀ x ∉ ⋃ idx, K_c idx, Ψ x = x := fun x hx ↦ hΨ_spec.1 x fun h ↦
    hx (let ⟨r, hr⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨eIdx.symm r, hr⟩)
  have hΨ_symm_out : ∀ y ∉ ⋃ idx, K_c idx, Ψ.symm y = y := fun y hy ↦ hΨ_spec.2.2.1 y fun h ↦
    hy (let ⟨r, hr⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨eIdx.symm r, hr⟩)
  have hΨ_in : ∀ idx, ∀ x ∈ U_box idx, Ψ x = ψ idx x := fun idx x hx ↦ by
    have h := hΨ_spec.2.1 (eIdx idx) x; simp only [U_fin, eIdx.symm_apply_apply] at h; exact h hx
  have hΨ_symm_in : ∀ idx, ∀ y ∈ U_box idx, Ψ.symm y = (ψ idx).symm y := fun idx y hy ↦ by
    have h := hΨ_spec.2.2.2 (eIdx idx) y; simp only [U_fin, eIdx.symm_apply_apply] at h; exact h hy
  have hΨseq_out : ∀ k, ∀ x ∉ ⋃ idx, K_c idx, Ψ_seq k x = x := fun k x hx ↦
    composeDiffeo_eq_self_of_notMem _ hU_fin hK_fin (fun r ↦ hψseq_out (eIdx.symm r) k)
      fun h ↦ hx (let ⟨r, hr⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨eIdx.symm r, hr⟩)
  have hΨseq_in : ∀ k idx, ∀ x ∈ U_box idx, Ψ_seq k x = ψ_seq idx k x := fun k idx x hx ↦ by
    have h := composeDiffeo_eq_of_mem (fun r ↦ ψ_seq (eIdx.symm r) k) hU_fin hK_fin
      (fun r ↦ hψseq_out (eIdx.symm r) k) (x := x) (j := eIdx idx)
    simp only [U_fin, eIdx.symm_apply_apply] at h; exact h hx
  refine ⟨hΨ_out, hΨ_symm_out, hΨ_in, hΨ_symm_in, hΨseq_out, hΨseq_in, fun η hη ↦ ?_⟩
  choose N_r hN_r using fun idx : Idx ↦ hψseq_unif idx η hη
  refine ⟨Finset.univ.sup N_r, fun k hk ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · by_cases hy : ∃ idx, y ∈ U_box idx
    · obtain ⟨idx, hidx⟩ := hy; rw [hΨseq_in k idx y hidx, hΨ_in idx y hidx]
      exact (hN_r idx k ((Finset.le_sup (Finset.mem_univ idx)).trans hk)).1 y
    · push Not at hy
      have hyK : y ∉ ⋃ idx, K_c idx := fun h ↦
        let ⟨idx, hidx⟩ := mem_iUnion.mp h; hy idx (hKc_sub idx hidx)
      rw [hΨseq_out k y hyK, hΨ_out y hyK, dist_self]; exact hη
  · by_cases hy : ∃ idx, y ∈ U_box idx
    · obtain ⟨idx, hidx⟩ := hy
      have hmemU : (ψ_seq idx k).symm y ∈ U_box idx := by
        by_contra hnot
        have hfix := hψseq_out idx k ((ψ_seq idx k).symm y) fun h ↦ hnot (hKc_sub idx h)
        rw [(ψ_seq idx k).apply_symm_apply] at hfix
        exact hnot (hfix ▸ hidx)
      have h1 : (Ψ_seq k).symm y = (ψ_seq idx k).symm y := (Ψ_seq k).toEquiv.symm_apply_eq.mpr
        ((hΨseq_in k idx _ hmemU).trans ((ψ_seq idx k).apply_symm_apply y)).symm
      rw [h1, hΨ_symm_in idx y hidx]
      exact (hN_r idx k ((Finset.le_sup (Finset.mem_univ idx)).trans hk)).2 y
    · push Not at hy
      have hyK : y ∉ ⋃ idx, K_c idx := fun h ↦
        let ⟨idx, hidx⟩ := mem_iUnion.mp h; hy idx (hKc_sub idx hidx)
      have h1 : (Ψ_seq k).symm y = y :=
        (Ψ_seq k).toEquiv.symm_apply_eq.mpr (hΨseq_out k y hyK).symm
      rw [h1, hΨ_symm_out y hyK, dist_self]; exact hη

private lemma buildNextStage_agree {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) {Idx : Type} [Finite Idx]
    {C_idx U_box K_c C'_idx : Idx → Set (Euc n)} {D_all : EucDiffeo n} {Ψ : Euc n ≃ₜ Euc n}
    {Ψ_seq : ℕ → EucDiffeo n} {ψ : Idx → Euc n ≃ₜ Euc n} {ψ_seq : Idx → ℕ → EucDiffeo n}
    (hKc_sub : ∀ idx, K_c idx ⊆ U_box idx)
    (hΨ_in : ∀ idx, ∀ x ∈ U_box idx, Ψ x = ψ idx x)
    (hΨ_out : ∀ x ∉ ⋃ idx, K_c idx, Ψ x = x)
    (hΨseq_in : ∀ k idx, ∀ x ∈ U_box idx, Ψ_seq k x = ψ_seq idx k x)
    (hΨseq_out : ∀ k, ∀ x ∉ ⋃ idx, K_c idx, Ψ_seq k x = x)
    (hψseq_agree : ∀ idx, ∀ S' ⊆ (C'_idx idx)ᶜ, IsCompact S' →
      ∃ W, IsOpen W ∧ S' ⊆ W ∧ ∃ N : ℕ, ∀ k ≥ N, EqOn (ψ_seq idx k) (ψ idx) W)
    (hH'_img_C : ∀ x ∈ interior (CubeReflection.unitCube n) \ (s.C ∪ ⋃ idx, C_idx idx),
      D_all (s.H x) ∈ (⋃ idx, C'_idx idx)ᶜ) :
    ∀ S ⊆ interior (CubeReflection.unitCube n) \ (s.C ∪ ⋃ idx, C_idx idx), IsCompact S →
      ∃ W, IsOpen W ∧ S ⊆ W ∧ ∃ N : ℕ, ∀ k ≥ N,
        EqOn ((Ψ_seq k) * D_all * (s.H_seq k))
          (s.H.trans (D_all.toHomeomorph.trans Ψ)) W := by
  have := Fintype.ofFinite Idx; intro S hS hS_cpt
  obtain ⟨W₀, hW₀_open, hW₀_sub, N₀, hN₀⟩ :=
    s.H_seq_agree S (fun x hx ↦ ⟨(hS hx).1, fun h ↦ (hS hx).2 (Or.inl h)⟩) hS_cpt
  let S' := (D_all.toHomeomorph ∘ s.H) '' S
  choose W_i hW_i_open hW_i_sub N_i hN_i using fun idx ↦ hψseq_agree idx S'
    (fun _ ⟨x, hxS, hxy⟩ h ↦ by
      dsimp only [comp_apply] at hxy; rw [← hxy] at h
      exact hH'_img_C x (hS hxS) (mem_iUnion.mpr ⟨idx, h⟩))
    (hS_cpt.image (D_all.continuous.comp s.H.continuous))
  let U_Ψ := ⋂ idx : Idx, W_i idx
  have hΨ_agree : ∀ k ≥ Finset.univ.sup N_i, EqOn (Ψ_seq k) Ψ U_Ψ := fun k hk y hy ↦ by
    by_cases hyU : ∃ idx, y ∈ U_box idx
    · obtain ⟨idx, hidx⟩ := hyU; rw [hΨseq_in k idx y hidx, hΨ_in idx y hidx]
      exact hN_i idx k ((Finset.le_sup (Finset.mem_univ idx)).trans hk) (mem_iInter.mp hy idx)
    · push Not at hyU
      have hyK : y ∉ ⋃ idx, K_c idx := fun h ↦
        let ⟨idx, hidx⟩ := mem_iUnion.mp h; hyU idx (hKc_sub idx hidx)
      rw [hΨseq_out k y hyK, hΨ_out y hyK]
  refine ⟨W₀ ∩ (D_all.toHomeomorph ∘ s.H) ⁻¹' U_Ψ,
    hW₀_open.inter ((isOpen_iInter_of_finite hW_i_open).preimage
      (D_all.continuous.comp s.H.continuous)),
    subset_inter hW₀_sub (fun x hx ↦ subset_iInter hW_i_sub ⟨x, hx, rfl⟩),
    max N₀ (Finset.univ.sup N_i), fun k hk x hxW ↦ ?_⟩
  change Ψ_seq k (D_all (s.H_seq k x)) = Ψ (D_all (s.H x))
  rw [hN₀ k ((le_max_left _ _).trans hk) hxW.1]
  exact hΨ_agree k ((le_max_right _ _).trans hk) hxW.2

private lemma buildNextStage_ae {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) {Idx : Type} [Finite Idx] {C_idx : Idx → Set (Euc n)}
    (hC_idx_cpt : ∀ idx, IsCompact (C_idx idx)) (H' : Euc n → Euc n) (hH'_eq_C : EqOn H' s.H s.C)
    (hIdx_part : ∀ idx : Idx, ∀ᵐ x ∂(volume.restrict (C_idx idx)),
      HasApproxDiffAtOn H' (CubeReflection.unitCube n) x
        (lastCoordReflection n (by omega) : Euc n →L[ℝ] Euc n)) :
    ∀ᵐ x ∂(volume.restrict (s.C ∪ ⋃ idx, C_idx idx)),
      HasApproxDiffAtOn H' (CubeReflection.unitCube n) x
        (lastCoordReflection n (by omega) : Euc n →L[ℝ] Euc n) := by
  let R := (lastCoordReflection n (by omega) : Euc n →L[ℝ] Euc n)
  have hC_part := hasApproxDiffAtOn_transfer_of_eqOn (s.C_sub.trans interior_subset)
    s.C_cpt R hH'_eq_C s.H_ae_refl
  have hC'_cpt : IsCompact (s.C ∪ ⋃ idx, C_idx idx) := s.C_cpt.union (isCompact_iUnion hC_idx_cpt)
  rw [ae_iff, Measure.restrict_apply₀' hC'_cpt.isClosed.measurableSet.nullMeasurableSet]
  have hsub :
      {x | ¬ HasApproxDiffAtOn H' (CubeReflection.unitCube n) x R} ∩ (s.C ∪ ⋃ idx, C_idx idx) ⊆
      ({x | ¬ HasApproxDiffAtOn H' (CubeReflection.unitCube n) x R} ∩ s.C) ∪
        ⋃ idx, ({x | ¬ HasApproxDiffAtOn H' (CubeReflection.unitCube n) x R} ∩ C_idx idx) :=
    fun x ⟨hx1, hx2⟩ ↦ hx2.elim (fun h1 ↦ Or.inl ⟨hx1, h1⟩) fun h2 ↦
      let ⟨idx, hidx⟩ := mem_iUnion.mp h2; Or.inr (mem_iUnion.mpr ⟨idx, hx1, hidx⟩)
  refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun idx ↦ ?_))
  · rwa [ae_iff, Measure.restrict_apply₀' s.C_cpt.isClosed.measurableSet.nullMeasurableSet]
      at hC_part
  · have hi := hIdx_part idx
    rwa [ae_iff, Measure.restrict_apply₀'
      (hC_idx_cpt idx).isClosed.measurableSet.nullMeasurableSet] at hi

private lemma buildNextStage_C_idx_vol {n : ℕ} {a_box b_box q_lo q_hi : Fin n → ℝ} {c : Euc n}
    (ha : ∀ k, a_box k = q_lo k + c k) (hb : ∀ k, b_box k = q_hi k + c k)
    {C'_idx C_idx : Set (Euc n)} (hC'_sub : C'_idx ⊆ interior (box a_box b_box))
    (hC'_cpt : IsCompact C'_idx)
    (hC'_vol : volume (box a_box b_box \ C'_idx) <
      ENNReal.ofReal (1 / 3) * volume (box a_box b_box))
    (hC_idx : C_idx = (fun y ↦ y - c) '' C'_idx) :
    (2 / 3 : ℝ≥0∞) * volume (box q_lo q_hi) ≤ volume C_idx := by
  have hvol_QR : volume (box a_box b_box) = volume (box q_lo q_hi) := by
    rw [volume_box, volume_box]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [ha k, hb k]; ring_nf
  have hvol_CC : volume C_idx = volume C'_idx := by
    have hpre : C_idx = (fun y ↦ y + c) ⁻¹' C'_idx := by
      rw [hC_idx]; ext z
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨z + c, hz, by simp⟩⟩
      rw [← hwz]; change (w - c) + c ∈ C'_idx; rwa [sub_add_cancel]
    rw [hpre, measure_preimage_add_right]
  have hfin_R : volume (box a_box b_box) ≠ ⊤ := by
    rw [volume_box]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  rw [measure_sdiff (hC'_sub.trans interior_subset)
    hC'_cpt.isClosed.measurableSet.nullMeasurableSet
    ((measure_mono (hC'_sub.trans interior_subset)).trans_lt hfin_R.lt_top).ne] at hC'_vol
  have hsum : (2 / 3 : ℝ≥0∞) * volume (box a_box b_box) +
      ENNReal.ofReal (1 / 3 : ℝ) * volume (box a_box b_box) = volume (box a_box b_box) := by
    have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h23, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hadd := tsub_le_iff_left.mp hC'_vol.le; nth_rw 1 [← hsum] at hadd
  have h23 := (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_R)).mp hadd
  rwa [hvol_CC, ← hvol_QR]

private lemma buildNextStage_dist_bounds {n m : ℕ} {s_H : Euc n ≃ₜ Euc n} {L : ℕ}
    {p_i : Fin L → Euc n} {r_i : Fin L → ℝ} (hr_lt : ∀ i, r_i i < (2⁻¹ : ℝ) ^ (m + 3))
    (hH_ball_dist : ∀ i, ∀ x ∈ ball (p_i i) (r_i i),
      dist (s_H x) (s_H (p_i i)) < (2⁻¹ : ℝ) ^ (m + 3))
    {V_ball : Fin L → Set (Euc n)} (hV_eq : ∀ i, V_ball i = s_H '' ball (p_i i) (r_i i))
    {D_all Ψ : Euc n ≃ₜ Euc n} (hD_all_V : ∀ i, D_all '' V_ball i = V_ball i)
    (hΨ_V_mem : ∀ i, ∀ y ∈ V_ball i, Ψ y ∈ V_ball i ∧ Ψ.symm y ∈ V_ball i)
    (hH'_out_U : ∀ x ∉ ⋃ i, ball (p_i i) (r_i i), Ψ (D_all (s_H x)) = s_H x)
    (hΨD_symm_out : ∀ y ∉ ⋃ i, V_ball i, D_all.symm (Ψ.symm y) = y) :
    (∀ x, dist ((s_H.trans (D_all.trans Ψ)) x) (s_H x) ≤ (2⁻¹ : ℝ) ^ (m + 2)) ∧
    (∀ y, dist ((s_H.trans (D_all.trans Ψ)).symm y) (s_H.symm y) ≤ (2⁻¹ : ℝ) ^ (m + 2)) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · by_cases hx : ∃ i, x ∈ ball (p_i i) (r_i i)
    · obtain ⟨i, hi⟩ := hx
      have hz' : Ψ (D_all (s_H x)) ∈ V_ball i := (hΨ_V_mem i (D_all (s_H x))
        ((hD_all_V i) ▸ ⟨s_H x, (hV_eq i) ▸ ⟨x, hi, rfl⟩, rfl⟩)).1
      rw [hV_eq i] at hz'; obtain ⟨z', hz', hz'_eq⟩ := hz'
      calc dist (Ψ (D_all (s_H x))) (s_H x) = dist (s_H z') (s_H x) := by rw [hz'_eq]
        _ ≤ dist (s_H z') (s_H (p_i i)) + dist (s_H (p_i i)) (s_H x) := dist_triangle _ _ _
        _ ≤ (2⁻¹ : ℝ) ^ (m + 3) + (2⁻¹ : ℝ) ^ (m + 3) := by
            rw [dist_comm (s_H (p_i i)) (s_H x)]
            exact add_le_add (hH_ball_dist i z' hz').le (hH_ball_dist i x hi).le
        _ = (2⁻¹ : ℝ) ^ (m + 2) := by rw [pow_succ']; ring
    · push Not at hx; change dist (Ψ (D_all (s_H x))) (s_H x) ≤ _
      rw [hH'_out_U x (fun h ↦ let ⟨i, hi⟩ := mem_iUnion.mp h; hx i hi), dist_self]; positivity
  · by_cases hy : ∃ i, y ∈ V_ball i
    · obtain ⟨i, hyi⟩ := hy
      have hy2 : D_all.symm (Ψ.symm y) ∈ V_ball i := by
        have hΨy := (hΨ_V_mem i y hyi).2; rw [← hD_all_V i] at hΨy
        obtain ⟨u, hu, hu_eq⟩ := hΨy; rw [← hu_eq, D_all.symm_apply_apply]; exact hu
      rw [hV_eq i] at hy2 hyi
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := hy2; obtain ⟨z₂, hz₂, hz₂_eq⟩ := hyi
      change dist (s_H.symm (D_all.symm (Ψ.symm y))) (s_H.symm y) ≤ _
      calc dist (s_H.symm (D_all.symm (Ψ.symm y))) (s_H.symm y) = dist z₁ z₂ := by
            rw [← hz₁_eq, ← hz₂_eq, s_H.symm_apply_apply, s_H.symm_apply_apply]
        _ ≤ dist z₁ (p_i i) + dist (p_i i) z₂ := dist_triangle _ _ _
        _ ≤ (2⁻¹ : ℝ) ^ (m + 3) + (2⁻¹ : ℝ) ^ (m + 3) := by
            rw [dist_comm (p_i i) z₂]
            exact add_le_add ((mem_ball.mp hz₁).trans (hr_lt i)).le
              ((mem_ball.mp hz₂).trans (hr_lt i)).le
        _ = (2⁻¹ : ℝ) ^ (m + 2) := by rw [pow_succ']; ring
    · push Not at hy; change dist (s_H.symm (D_all.symm (Ψ.symm y))) (s_H.symm y) ≤ _
      rw [hΨD_symm_out y (fun h ↦ let ⟨i, hi⟩ := mem_iUnion.mp h; hy i hi), dist_self]
      positivity

private def buildNextStageOfPos {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) (hU0 : volume (interior (CubeReflection.unitCube n) \ s.C) ≠ 0) :
    ReflectionStageStep hn s := by
  classical
  let Q : Set (Euc n) := CubeReflection.unitCube n; let U := interior Q \ s.C
  let R : Euc n →L[ℝ] Euc n := (lastCoordReflection n (by omega) : Euc n →L[ℝ] Euc n)
  let b := besicovitchFlattenData hn s hU0
  choose K_D hK_D_sub hK_D_cpt M _ q_lo q_hi c hq_lt hQ_sub hQ_disj hvol_pack
    D hD_out hD_det hD_in using fun i ↦ (b.spec i).2.2.2.2
  let V_ball : Fin b.L → Set (Euc n) := fun i ↦ s.H '' ball (b.p_i i) (b.r_i i)
  have hV_disj : Pairwise (Disjoint on V_ball) := fun i₁ i₂ hne ↦
    disjoint_image_of_injective s.H.injective
      ((b.ball_disj hne).mono ball_subset_closedBall ball_subset_closedBall)
  let D_all : EucDiffeo n := composeDiffeo b.L D
  have hD_all_out : ∀ y ∉ ⋃ i, K_D i, D_all y = y := fun _ ↦
    composeDiffeo_eq_self_of_notMem D hV_disj hK_D_sub hD_out
  have hD_all_in : ∀ i, ∀ y ∈ V_ball i, D_all y = D i y := fun i y hy ↦
    composeDiffeo_eq_of_mem D hV_disj hK_D_sub hD_out hy
  have hD_all_V : ∀ i, D_all.toHomeomorph '' V_ball i = V_ball i := fun i ↦ by
    change (D_all : Euc n → Euc n) '' V_ball i = V_ball i
    rw [image_congr fun y hy ↦ hD_all_in i y hy]
    exact image_eq_of_eq_id_out (D i).toHomeomorph (hK_D_sub i) (hD_out i)
  let Idx := Σ i : Fin b.L, Fin (M i); let N_idx := Fintype.card Idx
  let eIdx : Idx ≃ Fin N_idx := Fintype.equivFin Idx
  let Q_box : Idx → Set (Euc n) := fun idx ↦ box (q_lo idx.1 idx.2) (q_hi idx.1 idx.2)
  let a_box : Idx → (Fin n → ℝ) := fun idx k ↦ q_lo idx.1 idx.2 k + c idx.1 idx.2 k
  let b_box : Idx → (Fin n → ℝ) := fun idx k ↦ q_hi idx.1 idx.2 k + c idx.1 idx.2 k
  let R_box : Idx → Set (Euc n) := fun idx ↦ box (a_box idx) (b_box idx)
  let U_box : Idx → Set (Euc n) := fun idx ↦ interior (R_box idx)
  have hQ_box_disj : Pairwise (Disjoint on Q_box) := fun idx₁ idx₂ hne ↦ by
    by_cases h1 : idx₁.1 = idx₂.1
    · rcases idx₁ with ⟨i₁, j₁⟩; rcases idx₂ with ⟨i₂, j₂⟩; dsimp only at h1; subst h1
      exact hQ_disj i₁ (fun h ↦ hne (congrArg (Sigma.mk i₁) h))
    · exact ((b.ball_disj h1).mono ball_subset_closedBall ball_subset_closedBall).mono
        (hQ_sub idx₁.1 idx₁.2) (hQ_sub idx₂.1 idx₂.2)
  have hD_H_box : ∀ idx : Idx, (D_all.toHomeomorph ∘ s.H) '' Q_box idx = R_box idx :=
    fun idx ↦ by
      have heq : EqOn (D_all.toHomeomorph ∘ s.H) (fun x ↦ x + c idx.1 idx.2) (Q_box idx) :=
        fun x hx ↦ by
          change D_all (s.H x) = x + c idx.1 idx.2
          rw [hD_all_in idx.1 (s.H x) ⟨x, hQ_sub idx.1 idx.2 hx, rfl⟩, hD_in idx.1 idx.2 x hx]
      rw [image_congr heq]; exact image_add_box _ _ _
  have hU_box_disj : Pairwise (Disjoint on U_box) := fun idx₁ idx₂ hne ↦
    ((hD_H_box idx₁ ▸ hD_H_box idx₂ ▸ disjoint_image_of_injective
      (D_all.injective.comp s.H.injective) (hQ_box_disj hne)).mono
      interior_subset interior_subset)
  have hR_sub_V : ∀ idx : Idx, R_box idx ⊆ V_ball idx.1 := fun idx ↦ by
    rw [← hD_H_box idx, image_comp, ← hD_all_V idx.1]
    exact image_mono (image_mono (hQ_sub idx.1 idx.2))
  choose C'_idx hC'_sub hC'_cpt hC'_vol K_c hKc_sub hKc_cpt ψ hψ_out hψ_refl _ _
    ψ_seq hψseq_out hψseq_det _ hψseq_unif hψseq_agree using fun idx : Idx ↦
      exists_cantor_reflection_on_box hn (a_box idx) (b_box idx)
        (fun k ↦ by dsimp [a_box, b_box]; linarith [hq_lt idx.1 idx.2 k])
        (ε := 1 / 3) (by norm_num) (by norm_num)
  let Ψ := composeHomeo N_idx (fun r ↦ ψ (eIdx.symm r))
  let Ψ_seq : ℕ → EucDiffeo n := fun k ↦ composeDiffeo N_idx (fun r ↦ ψ_seq (eIdx.symm r) k)
  obtain ⟨hΨ_out, hΨ_symm_out, hΨ_in, hΨ_symm_in, hΨseq_out, hΨseq_in, hΨseq_unif⟩ :=
    compose_cantor_family_spec eIdx hU_box_disj hKc_sub ψ hψ_out ψ_seq hψseq_out hψseq_unif
  let C_idx : Idx → Set (Euc n) := fun idx ↦ (fun y ↦ y - c idx.1 idx.2) '' C'_idx idx
  have hC_idx_sub_Q : ∀ idx, C_idx idx ⊆ interior (Q_box idx) := fun idx x ⟨y, hy, hxy⟩ ↦ by
    rw [← hxy]
    have h1 : y - c idx.1 idx.2 ∈ Homeomorph.addRight (-c idx.1 idx.2) '' interior (R_box idx) :=
      ⟨y, hC'_sub idx hy, rfl⟩
    have h3 : Homeomorph.addRight (-c idx.1 idx.2) '' R_box idx = Q_box idx := by
      change (fun z ↦ z + (-c idx.1 idx.2)) '' R_box idx = Q_box idx
      rw [image_add_box]; dsimp [Q_box, a_box, b_box]; congr 1 <;> ext k <;> simp
    rwa [(Homeomorph.addRight (-c idx.1 idx.2)).image_interior, h3] at h1
  have hC_idx_cpt : ∀ idx, IsCompact (C_idx idx) := fun idx ↦
    (hC'_cpt idx).image (continuous_id.sub continuous_const)
  have hC_idx_sub_U : ∀ idx, C_idx idx ⊆ U := fun idx ↦
    (hC_idx_sub_Q idx).trans (interior_subset.trans ((hQ_sub idx.1 idx.2).trans
      (ball_subset_closedBall.trans (b.spec idx.1).2.2.1)))
  have hC_idx_disj : Pairwise (Disjoint on C_idx) := fun idx₁ idx₂ hne ↦
    (hQ_box_disj hne).mono ((hC_idx_sub_Q idx₁).trans interior_subset)
      ((hC_idx_sub_Q idx₂).trans interior_subset)
  let C' := s.C ∪ ⋃ idx, C_idx idx; let H' := s.H.trans (D_all.toHomeomorph.trans Ψ)
  have hK_DV_sub : (⋃ i, K_D i) ∪ (⋃ idx, K_c idx) ⊆ ⋃ i, V_ball i := union_subset
    (iUnion_subset fun i ↦ (hK_D_sub i).trans (subset_iUnion V_ball i))
    (iUnion_subset fun idx ↦
      ((hKc_sub idx).trans interior_subset |>.trans (hR_sub_V idx)).trans
        (subset_iUnion V_ball idx.1))
  have hV_sub_int : (⋃ i, V_ball i) ⊆ interior Q := iUnion_subset fun i y ⟨x, hx, hy⟩ ↦ by
    by_contra hny
    exact hny (s.H.injective (hy.trans (s.H_out y hny).symm) ▸
      ((b.spec i).2.2.1 (ball_subset_closedBall hx)).1)
  have hΨD_out : ∀ y ∉ ⋃ i, V_ball i, Ψ (D_all y) = y := fun y hy ↦ by
    rw [hD_all_out y fun h ↦ hy (hK_DV_sub (Or.inl h)),
      hΨ_out y fun h ↦ hy (hK_DV_sub (Or.inr h))]
  have hΨD_symm_out : ∀ y ∉ ⋃ i, V_ball i, D_all.symm (Ψ.symm y) = y := fun y hy ↦ by
    rw [hΨ_symm_out y fun h ↦ hy (hK_DV_sub (Or.inr h))]
    have hmem : D_all.symm y ∉ ⋃ i, K_D i := fun h ↦ let ⟨i, hi⟩ := mem_iUnion.mp h
      hy (mem_iUnion.mpr ⟨i, (hD_all_V i) ▸
        ⟨D_all.symm y, hK_D_sub i hi, D_all.apply_symm_apply y⟩⟩)
    exact (hD_all_out _ hmem).symm.trans (D_all.apply_symm_apply y)
  have hΨ_V_mem : ∀ i, ∀ y ∈ V_ball i, Ψ y ∈ V_ball i ∧ Ψ.symm y ∈ V_ball i :=
    fun i y hy ↦ by
    by_cases hyK : y ∈ ⋃ idx, K_c idx
    · obtain ⟨idx, hidx⟩ := mem_iUnion.mp hyK
      have hidx_i : idx.1 = i := by_contra fun hne ↦
        (hV_disj hne).notMem_of_mem_left (hR_sub_V idx (interior_subset (hKc_sub idx hidx))) hy
      rw [hΨ_in idx y (hKc_sub idx hidx), hΨ_symm_in idx y (hKc_sub idx hidx)]
      have him := image_eq_of_eq_id_out (ψ idx) (hKc_sub idx) (hψ_out idx)
      have hy_mem : (ψ idx).symm y ∈ U_box idx := by
        by_contra hnot
        have hfix := hψ_out idx ((ψ idx).symm y) fun h ↦ hnot (hKc_sub idx h)
        rw [(ψ idx).apply_symm_apply] at hfix
        exact hnot (hfix ▸ hKc_sub idx hidx)
      exact ⟨hidx_i ▸ hR_sub_V idx (interior_subset (him ▸ ⟨y, hKc_sub idx hidx, rfl⟩)),
        hidx_i ▸ hR_sub_V idx (interior_subset hy_mem)⟩
    · rw [hΨ_out y hyK, hΨ_symm_out y hyK]; exact ⟨hy, hy⟩
  have hH'_out_U : ∀ x ∉ ⋃ i, ball (b.p_i i) (b.r_i i), H' x = s.H x := fun x hx ↦
    hΨD_out _ fun h ↦ let ⟨i, _, hy, hyx⟩ := mem_iUnion.mp h
      hx (mem_iUnion.mpr ⟨i, s.H.injective hyx ▸ hy⟩)
  have hH'_eq_C : EqOn H' s.H s.C := fun x hxC ↦ hH'_out_U x fun h ↦
    let ⟨i, hi⟩ := mem_iUnion.mp h; ((b.spec i).2.2.1 (ball_subset_closedBall hi)).2 hxC
  have hH'_img_C : ∀ x ∈ interior Q \ C', D_all (s.H x) ∈ (⋃ idx, C'_idx idx)ᶜ :=
    fun x ⟨_, hxnC'⟩ h ↦ by
      obtain ⟨idx, hidx⟩ := mem_iUnion.mp h
      have hxR : D_all (s.H x) ∈ R_box idx := interior_subset (hC'_sub idx hidx)
      rw [← hD_H_box idx] at hxR; obtain ⟨z, hzQ, hzx⟩ := hxR
      have hxz : z = x := (D_all.injective.comp s.H.injective) hzx; subst hxz
      have heq : D_all (s.H z) = z + c idx.1 idx.2 := by
        rw [hD_all_in idx.1 (s.H z) ⟨z, hQ_sub idx.1 idx.2 hzQ, rfl⟩, hD_in idx.1 idx.2 z hzQ]
      exact hxnC' (Or.inr (mem_iUnion.mpr ⟨idx, z + c idx.1 idx.2, heq ▸ hidx, by simp⟩))
  have hdist := buildNextStage_dist_bounds (fun i ↦ (b.spec i).2.1) (fun i ↦ (b.spec i).2.2.2.1)
    (fun _ ↦ rfl) hD_all_V hΨ_V_mem hH'_out_U hΨD_symm_out
  refine
    { next :=
        { C := C', C_sub := union_subset s.C_sub (iUnion_subset fun idx ↦
            (hC_idx_sub_U idx).trans sdiff_subset)
          C_cpt := s.C_cpt.union (isCompact_iUnion hC_idx_cpt)
          vol_diff := buildNextStage_vol_diff hn s b hvol_pack (Fintype.sum_sigma _)
            hC_idx_sub_U hC_idx_cpt hC_idx_disj fun idx ↦
              buildNextStage_C_idx_vol (fun _ ↦ rfl) (fun _ ↦ rfl)
                (hC'_sub idx) (hC'_cpt idx) (hC'_vol idx) rfl
          H := H'
          H_out := fun x hx ↦ by
            rw [hH'_out_U x fun h ↦ let ⟨i, hi⟩ := mem_iUnion.mp h
              hx ((b.spec i).2.2.1 (ball_subset_closedBall hi)).1, s.H_out x hx]
          H_seq := fun k ↦ (Ψ_seq k) * D_all * (s.H_seq k)
          H_seq_out := fun k ↦ by
            obtain ⟨K_sk, hK_sk_sub, hK_sk_cpt, hK_sk_out⟩ := s.H_seq_out k
            refine ⟨K_sk ∪ ((⋃ i, K_D i) ∪ (⋃ idx, K_c idx)),
              union_subset hK_sk_sub (hK_DV_sub.trans hV_sub_int),
              hK_sk_cpt.union ((isCompact_iUnion hK_D_cpt).union (isCompact_iUnion hKc_cpt)),
              fun x hx ↦ ?_⟩
            simp only [mem_union, not_or] at hx
            change Ψ_seq k (D_all (s.H_seq k x)) = x
            rw [hK_sk_out x hx.1, hD_all_out x hx.2.1, hΨseq_out k x hx.2.2]
          H_seq_det := fun k ↦ det_diffeomorph_mul ((Ψ_seq k) * D_all) (s.H_seq k)
            (det_diffeomorph_mul (Ψ_seq k) D_all (composeDiffeo_det_eq_one _
              fun r ↦ hψseq_det (eIdx.symm r) k) (composeDiffeo_det_eq_one D hD_det))
            (s.H_seq_det k)
          H_seq_unif := buildNextStage_unif_aux s.H_out s.H_seq_unif
            (isCompact_iUnion hK_D_cpt) (isCompact_iUnion hKc_cpt) hD_all_out
            Ψ_seq hΨ_out hΨseq_unif
          H_seq_agree := buildNextStage_agree hn s hKc_sub hΨ_in hΨ_out
            hΨseq_in hΨseq_out hψseq_agree hH'_img_C
          H_ae_refl := buildNextStage_ae hn s hC_idx_cpt H' hH'_eq_C fun idx ↦ by
              let c_aff : Euc n := WithLp.toLp 2 (fun k ↦
                if k = lastIdx n (by omega) then a_box idx k + b_box idx k else 0) +
                R (c idx.1 idx.2)
              refine hasApproxDiffAtOn_of_eqOn_affine ((hC_idx_sub_U idx).trans
                (sdiff_subset.trans interior_subset)) (hC_idx_cpt idx) R c_aff
                fun x ⟨y, hyC', hyx⟩ ↦ ?_
              have hyx' : x + c idx.1 idx.2 = y := by dsimp at hyx; rw [← hyx, sub_add_cancel]
              have hxQ : x ∈ Q_box idx := interior_subset (hC_idx_sub_Q idx ⟨y, hyC', hyx⟩)
              change Ψ (D_all (s.H x)) = R x + c_aff
              rw [hD_all_in idx.1 (s.H x) ⟨x, hQ_sub idx.1 idx.2 hxQ, rfl⟩,
                hD_in idx.1 idx.2 x hxQ, hyx', hΨ_in idx y (hC'_sub idx hyC'),
                hψ_refl idx y hyC', reflectBoxLast_eq_add_lastCoordReflection, ← hyx', map_add]
              dsimp [c_aff, R]; abel }
      C_sub_next := subset_union_left, H_eqOn_C := hH'_eq_C
      dist_H_le := hdist.1, dist_H_symm_le := hdist.2 }

private def buildNextStage {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (s : ReflectionStage hn m) : ReflectionStageStep hn s :=
  if hU0 : volume (interior (CubeReflection.unitCube n) \ s.C) = 0 then
    { next :=
        { C := s.C, C_sub := s.C_sub, C_cpt := s.C_cpt
          vol_diff := by
            classical
            have hsub : CubeReflection.unitCube n \ s.C ⊆
                (CubeReflection.unitCube n \ interior (CubeReflection.unitCube n)) ∪
                  (interior (CubeReflection.unitCube n) \ s.C) :=
              fun x ⟨hxQ, hxnC⟩ ↦
                if hxi : x ∈ interior (CubeReflection.unitCube n) then Or.inr ⟨hxi, hxnC⟩
                else Or.inl ⟨hxQ, hxi⟩
            rw [measure_mono_null hsub (measure_union_null volume_unitCube_sdiff_interior hU0)]
            exact bot_le
          H := s.H, H_out := s.H_out, H_seq := s.H_seq, H_seq_out := s.H_seq_out
          H_seq_det := s.H_seq_det, H_seq_unif := s.H_seq_unif
          H_seq_agree := s.H_seq_agree, H_ae_refl := s.H_ae_refl }
      C_sub_next := Subset.rfl, H_eqOn_C := fun _ _ ↦ rfl
      dist_H_le := fun x ↦ by rw [dist_self]; positivity
      dist_H_symm_le := fun y ↦ by rw [dist_self]; positivity }
  else buildNextStageOfPos hn s hU0

private def stagesWithStep {n : ℕ} (hn : 2 ≤ n) :
    (m : ℕ) → Σ s : ReflectionStage hn m, ReflectionStageStep hn s
  | 0 => ⟨stageZero hn, buildNextStage hn (stageZero hn)⟩
  | m + 1 => let s := (stagesWithStep hn m).2.next; ⟨s, buildNextStage hn s⟩

private lemma dist_le_of_step_bound {E : Type*} [PseudoMetricSpace E]
    (f : ℕ → E) (hf : ∀ j, dist (f (j + 1)) (f j) ≤ (2⁻¹ : ℝ) ^ (j + 2)) (m d : ℕ) :
    dist (f (m + d)) (f m) ≤ (2⁻¹ : ℝ) ^ (m + 1) := by
  have hle : dist (f (m + d)) (f m) ≤ (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc dist (f (m + (d + 1))) (f m)
          ≤ dist (f (m + d + 1)) (f (m + d)) + dist (f (m + d)) (f m) := dist_triangle _ _ _
        _ ≤ (2⁻¹ : ℝ) ^ (m + d + 2) + (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ d) :=
            add_le_add (hf (m + d)) ih
        _ = (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (d + 1)) := by
            rw [show m + d + 2 = (m + 1) + (d + 1) by omega, pow_add, pow_succ']; ring
  exact hle.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) d]))

private def glueCubeHomeo {n : ℕ} (R_lim : CubeReflection.unitCube n ≃ₜ CubeReflection.unitCube n)
    (hR_bdry : ∀ {x : CubeReflection.unitCube n},
      (x : Euc n) ∉ interior (CubeReflection.unitCube n) → R_lim x = x) :
    Euc n ≃ₜ Euc n := by
  classical
  let f : Euc n → Euc n :=
    fun x ↦ if hx : x ∈ CubeReflection.unitCube n then (R_lim ⟨x, hx⟩ : Euc n) else x
  let g : Euc n → Euc n :=
    fun y ↦ if hy : y ∈ CubeReflection.unitCube n then (R_lim.symm ⟨y, hy⟩ : Euc n) else y
  have hf_out : ∀ x ∉ interior (CubeReflection.unitCube n), f x = x := fun x hx ↦ by
    dsimp [f]; split_ifs with hxQ; exacts [congrArg Subtype.val (hR_bdry hx), rfl]
  have hg_out : ∀ y ∉ interior (CubeReflection.unitCube n), g y = y := fun y hy ↦ by
    dsimp [g]; split_ifs with hyQ
    exacts [congrArg Subtype.val (R_lim.symm_apply_eq.mpr (hR_bdry hy).symm), rfl]
  have hcont : ∀ (h : Euc n → Euc n), ContinuousOn h (CubeReflection.unitCube n) →
      (∀ x ∉ interior (CubeReflection.unitCube n), h x = x) → Continuous h := fun h hh hhid ↦ by
    rw [continuous_iff_isClosed]; intro s hs
    have heq : h ⁻¹' s =
        (CubeReflection.unitCube n ∩ h ⁻¹' s) ∪ ((interior (CubeReflection.unitCube n))ᶜ ∩ s) := by
      ext x; by_cases hx : x ∈ interior (CubeReflection.unitCube n)
      · simp [hx, interior_subset hx]
      · simp [hx, hhid x hx]
    rw [heq]; exact (hh.preimage_isClosed_of_isClosed (CubeReflection.isClosed_unitCube n) hs).union
      (isOpen_interior.isClosed_compl.inter hs)
  exact
    { toFun := f, invFun := g
      left_inv := fun x ↦ by
        dsimp [f, g]; split_ifs with h1 h2
        · exact congrArg Subtype.val (R_lim.left_inv ⟨x, h1⟩)
        · exact absurd (R_lim ⟨x, h1⟩).2 h2
        · rfl
      right_inv := fun y ↦ by
        dsimp [f, g]; split_ifs with h1 h2
        · exact congrArg Subtype.val (R_lim.right_inv ⟨y, h1⟩)
        · exact absurd (R_lim.symm ⟨y, h1⟩).2 h2
        · rfl
      continuous_toFun := hcont f (continuousOn_iff_continuous_domRestrict.mpr <|
        (continuous_subtype_val.comp R_lim.continuous).congr fun x ↦ by
          dsimp [f]; split_ifs with hx <;> [rfl; exact absurd x.2 hx]) hf_out
      continuous_invFun := hcont g (continuousOn_iff_continuous_domRestrict.mpr <|
        (continuous_subtype_val.comp R_lim.symm.continuous).congr fun y ↦ by
          dsimp [g]; split_ifs with hy <;> [rfl; exact absurd y.2 hy]) hg_out }

private lemma glueCubeHomeo_spec {n : ℕ}
    (R_lim : CubeReflection.unitCube n ≃ₜ CubeReflection.unitCube n)
    (hR_bdry : ∀ {x : CubeReflection.unitCube n},
      (x : Euc n) ∉ interior (CubeReflection.unitCube n) → R_lim x = x) :
    (∀ x ∉ interior (CubeReflection.unitCube n), glueCubeHomeo R_lim hR_bdry x = x) ∧
    (∀ y ∉ interior (CubeReflection.unitCube n), (glueCubeHomeo R_lim hR_bdry).symm y = y) ∧
    (∀ himg : glueCubeHomeo R_lim hR_bdry '' CubeReflection.unitCube n = CubeReflection.unitCube n,
      (glueCubeHomeo R_lim hR_bdry).restrictSelf himg = R_lim) := by
  classical
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun himg ↦ Homeomorph.ext fun x ↦ Subtype.ext ?_⟩
  · change (if hxQ : x ∈ CubeReflection.unitCube n then (R_lim ⟨x, hxQ⟩ : Euc n) else x) = x
    split_ifs with hxQ; exacts [congrArg Subtype.val (hR_bdry hx), rfl]
  · change (if hyQ : y ∈ CubeReflection.unitCube n then (R_lim.symm ⟨y, hyQ⟩ : Euc n) else y) = y
    split_ifs with hyQ
    exacts [congrArg Subtype.val (R_lim.symm_apply_eq.mpr (hR_bdry hy).symm), rfl]
  · change (if hx : x.1 ∈ CubeReflection.unitCube n then (R_lim ⟨x.1, hx⟩ : Euc n) else x.1) = _
    simp only [x.2, ↓reduceDIte, Subtype.eta]

end StageConstruction

/-! ### 3. Main Theorem and Dimension-One Sharpness -/

section MainTheorems

/-- **Goldstein–Hajłasz cube reflection theorem**: for `n ≥ 2`, there exist a homeomorphism
`Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)` and a sequence of `C^∞`
diffeomorphisms `Φ_seq k` of `EuclideanSpace ℝ (Fin n)` such that:
1. `Φ` fixes `(interior (CubeReflection.unitCube n))ᶜ` (hence
   `Φ '' CubeReflection.unitCube n = CubeReflection.unitCube n` and `Φ` fixes
   `frontier (CubeReflection.unitCube n)`);
2. each `Φ_seq k` fixes the complement of a compact subset of
   `interior (CubeReflection.unitCube n)` (hence
   `Φ_seq k '' CubeReflection.unitCube n = CubeReflection.unitCube n`) and has
   `det D(Φ_seq k) ≡ 1` (hence preserves
   `volume`);
3. `Φ_seq k → Φ` and `(Φ_seq k).symm → Φ.symm` uniformly on `EuclideanSpace ℝ (Fin n)` and
   in `Homeomorph.unifDist` on `CubeReflection.unitCube n`;
4. for `volume`-almost every `x ∈ CubeReflection.unitCube n`, `Φ` is approximately differentiable on
   `CubeReflection.unitCube n` at `x` with approximate derivative
   `lastCoordReflection n (by omega)`. -/
theorem exists_cubeReflection_homeomorph {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (Φ_seq : ℕ → EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)),
      (∀ x ∉ interior (CubeReflection.unitCube n), Φ x = x) ∧
      Φ '' CubeReflection.unitCube n = CubeReflection.unitCube n ∧
      (∀ x ∈ frontier (CubeReflection.unitCube n), Φ x = x) ∧
      (∀ k, ∃ K ⊆ interior (CubeReflection.unitCube n), IsCompact K ∧ ∀ x ∉ K, Φ_seq k x = x) ∧
      (∀ k, Φ_seq k '' CubeReflection.unitCube n = CubeReflection.unitCube n) ∧
      (∀ k x, LinearMap.det (fderiv ℝ (Φ_seq k) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1) ∧
      (∀ k, MeasurePreserving (Φ_seq k) volume volume) ∧
      TendstoUniformly (fun k x ↦ Φ_seq k x) Φ atTop ∧
      TendstoUniformly (fun k x ↦ (Φ_seq k).symm x) Φ.symm atTop ∧
      (∀ (hΦ_img : Φ '' CubeReflection.unitCube n = CubeReflection.unitCube n)
        (hΦ_seq_img : ∀ k, Φ_seq k '' CubeReflection.unitCube n = CubeReflection.unitCube n),
        let : CompactSpace (CubeReflection.unitCube n) :=
          isCompact_iff_compactSpace.mp (CubeReflection.isCompact_unitCube n)
        Tendsto (fun k ↦ ((Φ_seq k).toHomeomorph.restrictSelf (hΦ_seq_img k)).unifDist
          (Φ.restrictSelf hΦ_img)) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂(volume.restrict (CubeReflection.unitCube n)),
        HasApproxDiffAtOn Φ (CubeReflection.unitCube n) x
          (lastCoordReflection n (by omega) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
        approxDeriv Φ (CubeReflection.unitCube n) x =
          (lastCoordReflection n (by omega) :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
  classical
  let E := Euc n; let Q : Set E := CubeReflection.unitCube n
  let R : E →L[ℝ] E := (lastCoordReflection n (by omega) : E →L[ℝ] E)
  let stages : (m : ℕ) → ReflectionStage hn m := fun m ↦ (stagesWithStep hn m).1
  let : CompactSpace Q := isCompact_iff_compactSpace.mp (CubeReflection.isCompact_unitCube n)
  have hH_img : ∀ m, (stages m).H '' Q = Q := fun m ↦
    image_eq_of_eq_id_out (stages m).H (K := interior Q) interior_subset (stages m).H_out
  let R_seq : ℕ → Q ≃ₜ Q := fun m ↦ (stages m).H.restrictSelf (hH_img m)
  have hR_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      (R_seq m).unifDist (R_seq k) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (2⁻¹ : ℝ) < 1)
    have hRN : ∀ r ≥ N, (R_seq r).unifDist (R_seq N) ≤ (2⁻¹ : ℝ) ^ N := fun r hr ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [← show (2⁻¹ : ℝ) ^ (N + 1) + (2⁻¹ : ℝ) ^ (N + 1) = (2⁻¹ : ℝ) ^ N by
        rw [pow_succ']; ring]
      exact Homeomorph.unifDist_le_of_forall_dist_le (by positivity) (by positivity)
        (fun x ↦ dist_le_of_step_bound (fun j ↦ (stages j).H x.1)
          (fun j ↦ (stagesWithStep hn j).2.dist_H_le x.1) N d)
        (fun y ↦ dist_le_of_step_bound (fun j ↦ (stages j).H.symm y.1)
          (fun j ↦ (stagesWithStep hn j).2.dist_H_symm_le y.1) N d)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have htri := (R_seq m).unifDist_triangle (R_seq N) (R_seq k)
    rw [Homeomorph.unifDist_comm (R_seq N) (R_seq k)] at htri
    have hlt4 : (2⁻¹ : ℝ) ^ N * 4 < ε := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hN
    linarith [hRN m hm, hRN k hk]
  obtain ⟨R_lim, hR_lim, hR_bdry⟩ := Homeomorph.exists_homeomorph_tendsto_unifDist_eqOn R_seq
    hR_cauchy (A := {x : Q | (x : E) ∉ interior Q})
    (fun m x hx ↦ Subtype.ext ((stages m).H_out x.1 hx))
  let Φ : E ≃ₜ E := glueCubeHomeo R_lim (fun hx ↦ hR_bdry hx)
  obtain ⟨hΦ_out, hΦ_symm_out, hR_lim_eq'⟩ := glueCubeHomeo_spec R_lim (fun hx ↦ hR_bdry hx)
  have hΦ_img : Φ '' Q = Q := image_eq_of_eq_id_out Φ (K := interior Q) interior_subset hΦ_out
  have hR_lim_eq : Φ.restrictSelf hΦ_img = R_lim := hR_lim_eq' hΦ_img
  choose j_seq hj_seq using fun k : ℕ ↦ (stages k).H_seq_unif ((2⁻¹ : ℝ) ^ k) (by positivity)
  let Φ_seq : ℕ → EucDiffeo n := fun k ↦ (stages k).H_seq (j_seq k)
  have hΦ_seq_out : ∀ k, ∃ K ⊆ interior Q, IsCompact K ∧ ∀ x ∉ K, Φ_seq k x = x :=
    fun k ↦ (stages k).H_seq_out (j_seq k)
  have hΦ_seq_img : ∀ k, Φ_seq k '' Q = Q := fun k ↦
    let ⟨_, hK_sub, _, hK_out⟩ := hΦ_seq_out k
    image_eq_of_eq_id_out (Φ_seq k).toHomeomorph (hK_sub.trans interior_subset) hK_out
  have hΦ_seq_det : ∀ k x, LinearMap.det (fderiv ℝ (Φ_seq k) x : E →ₗ[ℝ] E) = 1 :=
    fun k ↦ (stages k).H_seq_det (j_seq k)
  have hΦ_seq_unifDist : Tendsto (fun k ↦
      ((Φ_seq k).toHomeomorph.restrictSelf (hΦ_seq_img k)).unifDist
        (Φ.restrictSelf hΦ_img)) atTop (𝓝 0) := by
    have htri_le : ∀ k, ((Φ_seq k).toHomeomorph.restrictSelf (hΦ_seq_img k)).unifDist
        (Φ.restrictSelf hΦ_img) ≤ 2 * (2⁻¹ : ℝ) ^ k + (R_seq k).unifDist R_lim := fun k ↦ by
      have h1 : ((Φ_seq k).toHomeomorph.restrictSelf (hΦ_seq_img k)).unifDist (R_seq k) ≤
          (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ k :=
        Homeomorph.unifDist_le_of_forall_dist_le (by positivity) (by positivity)
          (fun x ↦ (hj_seq k (j_seq k) le_rfl).1 x.1 |>.le)
          (fun y ↦ (hj_seq k (j_seq k) le_rfl).2 y.1 |>.le)
      rw [hR_lim_eq]
      have htri := ((Φ_seq k).toHomeomorph.restrictSelf (hΦ_seq_img k)).unifDist_triangle
        (R_seq k) R_lim
      linarith
    refine squeeze_zero (fun k ↦ Homeomorph.unifDist_nonneg _ _) htri_le ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2).add hR_lim
  have hΦ_seq_unif_fwd : TendstoUniformly (fun k x ↦ Φ_seq k x) Φ atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [(tendsto_order.1 hΦ_seq_unifDist).2 ε hε] with k hk x; rw [dist_comm]
    by_cases hx : x ∈ Q
    · exact ((Homeomorph.dist_apply_le_unifDist ((Φ_seq k).toHomeomorph.restrictSelf
        (hΦ_seq_img k)) (Φ.restrictSelf hΦ_img) ⟨x, hx⟩)).trans_lt hk
    · obtain ⟨K, hK_sub, _, hK_out⟩ := hΦ_seq_out k
      rw [hK_out x fun h ↦ hx (interior_subset (hK_sub h)),
        show Φ x = x from hΦ_out x fun h ↦ hx (interior_subset h), dist_self]; exact hε
  have hΦ_seq_unif_inv : TendstoUniformly (fun k x ↦ (Φ_seq k).symm x) Φ.symm atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [(tendsto_order.1 hΦ_seq_unifDist).2 ε hε] with k hk x; rw [dist_comm]
    by_cases hx : x ∈ Q
    · exact ((Homeomorph.dist_symm_apply_le_unifDist ((Φ_seq k).toHomeomorph.restrictSelf
        (hΦ_seq_img k)) (Φ.restrictSelf hΦ_img) ⟨x, hx⟩)).trans_lt hk
    · obtain ⟨K, hK_sub, _, hK_out⟩ := hΦ_seq_out k
      have hnotK : (Φ_seq k).symm x ∉ K := fun h ↦ by
        have him : x ∈ Φ_seq k '' Q := ⟨(Φ_seq k).symm x, interior_subset (hK_sub h),
          (Φ_seq k).apply_symm_apply x⟩
        rw [hΦ_seq_img k] at him; exact hx him
      rw [(hK_out _ hnotK).symm.trans ((Φ_seq k).apply_symm_apply x),
        show Φ.symm x = x from hΦ_symm_out x fun h ↦ hx (interior_subset h), dist_self]; exact hε
  have hH_tend_pt : ∀ x, Tendsto (fun m ↦ (stages m).H x) atTop (𝓝 (Φ x)) := fun x ↦ by
    by_cases hx : x ∈ Q
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hR_lim
      rw [← hR_lim_eq]
      exact Homeomorph.dist_apply_le_unifDist (R_seq m) (Φ.restrictSelf hΦ_img) ⟨x, hx⟩
    · have hconst : (fun m ↦ (stages m).H x) = fun _ ↦ Φ x := funext fun m ↦ by
        rw [(stages m).H_out x fun h ↦ hx (interior_subset h),
          show Φ x = x from hΦ_out x fun h ↦ hx (interior_subset h)]
      rw [hconst]; exact tendsto_const_nhds
  have hΦ_eqOn_C : ∀ m, EqOn Φ (stages m).H (stages m).C := fun m x hx ↦ by
    have hconst : ∀ d : ℕ, (stages (d + m)).H x = (stages m).H x := fun d ↦ by
      rw [Nat.add_comm]; induction d with
      | zero => rfl
      | succ d ih =>
        have hx_md : x ∈ (stages (m + d)).C := by
          clear ih; induction d with
          | zero => exact hx
          | succ d ihd => exact (stagesWithStep hn (m + d)).2.C_sub_next ihd
        exact ((stagesWithStep hn (m + d)).2.H_eqOn_C hx_md).trans ih
    exact tendsto_nhds_unique ((hH_tend_pt x).comp (tendsto_add_atTop_nat m))
      (tendsto_const_nhds.congr fun d ↦ (hconst d).symm)
  have hΦ_ae : ∀ᵐ x ∂(volume.restrict Q),
      HasApproxDiffAtOn Φ Q x R ∧ approxDeriv Φ Q x = R := by
    have hnull_Q : volume (Q \ ⋃ m : ℕ, (stages m).C) = 0 := le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ennreal_rat_lt_one 3 4 (by norm_num)
          (by norm_num))) fun m ↦ (measure_mono (sdiff_subset_sdiff_right
            (subset_iUnion _ m))).trans (stages m).vol_diff) bot_le
    have hΦ_approx : ∀ᵐ x ∂(volume.restrict Q), HasApproxDiffAtOn Φ Q x R := by
      rw [ae_iff, Measure.restrict_apply₀'
        (CubeReflection.isClosed_unitCube n).measurableSet.nullMeasurableSet]
      have hsub : {x | ¬ HasApproxDiffAtOn Φ Q x R} ∩ Q ⊆
          (Q \ ⋃ m : ℕ, (stages m).C) ∪
            ⋃ m : ℕ, ({x | ¬ HasApproxDiffAtOn Φ Q x R} ∩ (stages m).C) :=
        fun x ⟨hx1, hx2⟩ ↦
          if hxU : x ∈ ⋃ m : ℕ, (stages m).C then
            let ⟨m, hm⟩ := mem_iUnion.mp hxU; Or.inr (mem_iUnion.mpr ⟨m, hx1, hm⟩)
          else Or.inl ⟨hx2, hxU⟩
      refine measure_mono_null hsub (measure_union_null hnull_Q (measure_iUnion_null fun m ↦ ?_))
      have hm := hasApproxDiffAtOn_transfer_of_eqOn ((stages m).C_sub.trans interior_subset)
        (stages m).C_cpt R (hΦ_eqOn_C m) (stages m).H_ae_refl
      rwa [ae_iff, Measure.restrict_apply₀'
        (stages m).C_cpt.isClosed.measurableSet.nullMeasurableSet] at hm
    filter_upwards [hΦ_approx] with x hx
    exact ⟨hx, hx.approxDeriv_eq
      (CubeReflection.isClosed_unitCube n).measurableSet.nullMeasurableSet
      Φ.continuous.aestronglyMeasurable⟩
  refine ⟨Φ, Φ_seq, hΦ_out, hΦ_img, fun x hx ↦ hΦ_out x hx.2, hΦ_seq_out, hΦ_seq_img,
    hΦ_seq_det, fun k ↦ measurePreserving_of_contDiff_det_eq_one (Φ_seq k).toHomeomorph
      ((contMDiff_iff_contDiff.mp (Φ_seq k).contMDiff).differentiable (by simp)) (hΦ_seq_det k),
    hΦ_seq_unif_fwd, hΦ_seq_unif_inv, ?_, hΦ_ae⟩
  intro h1 h2; convert hΦ_seq_unifDist

/-- **Dimension-1 sharpness**: in dimension `n = 1`, no homeomorphism
`Φ : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1)` fixing
`(interior (CubeReflection.unitCube 1))ᶜ` can be approximately differentiable on
`CubeReflection.unitCube 1` with approximate derivative `lastCoordReflection 1 le_rfl` on any
subset `S ⊆ CubeReflection.unitCube 1` of positive Lebesgue measure. -/
theorem not_exists_cubeReflection_dim_one :
    ¬ ∃ (Φ : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1))),
      (∀ x ∉ interior (CubeReflection.unitCube 1), Φ x = x) ∧
      S ⊆ CubeReflection.unitCube 1 ∧ 0 < volume S ∧
      ∀ x ∈ S, HasApproxDiffAtOn Φ (CubeReflection.unitCube 1) x
        (lastCoordReflection 1 le_rfl :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  rintro ⟨Φ, S, hΦ_out, hS_sub, hS_pos, hS_diff⟩
  let E := EuclideanSpace ℝ (Fin 1)
  let R : E →L[ℝ] E := (lastCoordReflection 1 le_rfl : E →L[ℝ] E)
  have hS_int : (S ∩ interior (CubeReflection.unitCube 1)).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have hsub : S ⊆ CubeReflection.unitCube 1 \ interior (CubeReflection.unitCube 1) :=
      fun x hx ↦ ⟨hS_sub hx, fun hxi ↦ (hempty ▸ ⟨hx, hxi⟩ : x ∈ (∅ : Set E))⟩
    exact hS_pos.ne' (measure_mono_null hsub volume_unitCube_sdiff_interior)
  obtain ⟨x, hxS, _⟩ := hS_int
  let e₀ : ℝ → E := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have he₀_cont : Continuous e₀ :=
    (PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have h_eq_e₀ : ∀ y : E, e₀ (y 0) = y := fun y ↦ by ext i; fin_cases i; rfl
  let f : ℝ → ℝ := fun t ↦ Φ (e₀ t) 0
  have hf_mono : StrictMono f := by
    have hf_cont : Continuous f :=
      (EuclideanSpace.proj 0).continuous.comp (Φ.continuous.comp he₀_cont)
    have hf_inj : Injective f := fun t₁ t₂ ht ↦
      congrArg (fun y : E ↦ y 0) (Φ.injective (by ext i; fin_cases i; exact ht))
    have hf0 : f 0 = 0 := by
      have h0 : e₀ 0 ∉ interior (CubeReflection.unitCube 1) :=
        fun h ↦ lt_irrefl 0 (CubeReflection.mem_interior_unitCube.mp h 0).1
      rw [show f 0 = Φ (e₀ 0) 0 from rfl, hΦ_out _ h0]
    have hf1 : f 1 = 1 := by
      have h1 : e₀ 1 ∉ interior (CubeReflection.unitCube 1) :=
        fun h ↦ lt_irrefl 1 (CubeReflection.mem_interior_unitCube.mp h 0).2
      rw [show f 1 = Φ (e₀ 1) 0 from rfl, hΦ_out _ h1]
    rcases hf_cont.strictMono_of_inj hf_inj with hm | ha
    · exact hm
    · exfalso; have h := ha zero_lt_one; rw [hf0, hf1] at h; linarith
  have hdist_1d : ∀ y z : E, dist y z = |y 0 - z 0| := fun y z ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
  have hnorm_1d : ∀ y : E, ‖y‖ = |y 0| := fun y ↦ by rw [← dist_zero_right, hdist_1d]; simp
  have hR_0 : ∀ y : E, R y 0 = -y 0 := fun y ↦ by
    change lastCoordReflection 1 le_rfl y 0 = -y 0; rw [lastCoordReflection_apply]
    split_ifs with h <;> [rfl; exact absurd (Subsingleton.elim _ _) h]
  let A : Set E := {y ∈ CubeReflection.unitCube 1 | ‖Φ y - Φ x - R (y - x)‖ ≤ (1 / 2 : ℝ) * ‖y - x‖}
  have hdens := TauCeti.hasDensityAt_iff.1
    (TauCeti.mem_essentialInterior.1 (hS_diff x hxS (1 / 2) (by norm_num)))
  have hcb_eq : ∀ r : ℝ, closedBall x r = box (fun _ ↦ x 0 - r) (fun _ ↦ x 0 + r) :=
    fun r ↦ by
      ext y; rw [mem_closedBall, hdist_1d, abs_le, mem_box, Fin.forall_fin_one]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hA_sub : ∀ r > 0, A ∩ closedBall x r ⊆ box (fun _ ↦ x 0 - r) (fun _ ↦ x 0) :=
    fun r _ y ⟨hyA, hyB⟩ ↦ by
      rw [hcb_eq r, mem_box, Fin.forall_fin_one] at hyB; rw [mem_box, Fin.forall_fin_one]
      refine ⟨hyB.1, ?_⟩; by_contra hgt; push Not at hgt
      have hΦ_gt : Φ x 0 < Φ y 0 := by rw [← h_eq_e₀ x, ← h_eq_e₀ y]; exact hf_mono hgt
      have hdiff_gt : ‖Φ y - Φ x - R (y - x)‖ = (Φ y 0 - Φ x 0) + (y 0 - x 0) := by
        rw [hnorm_1d, PiLp.sub_apply, PiLp.sub_apply, hR_0, PiLp.sub_apply,
          show Φ y 0 - Φ x 0 - -(y 0 - x 0) = (Φ y 0 - Φ x 0) + (y 0 - x 0) by ring,
          abs_of_pos (by linarith)]
      have hynorm : ‖y - x‖ = y 0 - x 0 := by
        rw [hnorm_1d, PiLp.sub_apply, abs_of_pos (by linarith)]
      have hle := hyA.2; rw [hdiff_gt, hynorm] at hle; linarith
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (A ∩ closedBall x r) / volume (closedBall x r) ≤ (2⁻¹ : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvol_half : volume (box (fun _ : Fin 1 ↦ x 0 - r) (fun _ ↦ x 0)) =
        ENNReal.ofReal r := by
      rw [volume_box, Fin.prod_univ_one]; simp
    have hvol_full : volume (closedBall x r) = 2 * ENNReal.ofReal r := by
      rw [hcb_eq r, volume_box, Fin.prod_univ_one, show (x 0 + r) - (x 0 - r) = 2 * r by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc volume (A ∩ closedBall x r) / volume (closedBall x r)
        ≤ volume (box (fun _ : Fin 1 ↦ x 0 - r) (fun _ ↦ x 0)) /
            volume (closedBall x r) := ENNReal.div_le_div_right (measure_mono (hA_sub r hr)) _
      _ = ENNReal.ofReal r / (2 * ENNReal.ofReal r) := by rw [hvol_half, hvol_full]
      _ = (2⁻¹ : ℝ≥0∞) := by
          nth_rw 1 [← one_mul (ENNReal.ofReal r)]
          rw [ENNReal.mul_div_mul_right 1 2 (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
            one_div]
  have hle1 : (1 : ℝ≥0∞) ≤ 2⁻¹ := le_of_tendsto hdens hbound; norm_num at hle1

/-- Corollary of `EuclideanSpace.not_exists_cubeReflection_dim_one`: for `n = 1`, no homeomorphism
fixing `(interior (CubeReflection.unitCube 1))ᶜ` has approximate derivative
`lastCoordReflection 1 le_rfl`
almost everywhere on `CubeReflection.unitCube 1`. -/
theorem not_ae_hasApproxDiffAtOn_cubeReflection_dim_one
    (Φ : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1))
    (hΦ_out : ∀ x ∉ interior (CubeReflection.unitCube 1), Φ x = x) :
    ¬ ∀ᵐ x ∂(volume.restrict (CubeReflection.unitCube 1)),
      HasApproxDiffAtOn Φ (CubeReflection.unitCube 1) x
        (lastCoordReflection 1 le_rfl :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  intro hae
  let R : Euc 1 →L[ℝ] Euc 1 := (lastCoordReflection 1 le_rfl : Euc 1 →L[ℝ] Euc 1)
  let S : Set (Euc 1) :=
    {x ∈ CubeReflection.unitCube 1 | HasApproxDiffAtOn Φ (CubeReflection.unitCube 1) x R}
  have hnull : volume (CubeReflection.unitCube 1 \ S) = 0 := by
    rw [ae_iff, Measure.restrict_apply₀'
      (CubeReflection.isClosed_unitCube 1).measurableSet.nullMeasurableSet] at hae
    have hset : CubeReflection.unitCube 1 \ S =
        {x | ¬ HasApproxDiffAtOn Φ (CubeReflection.unitCube 1) x R} ∩
          CubeReflection.unitCube 1 := by
      ext x; constructor <;> rintro ⟨h1, h2⟩ <;> [exact ⟨fun h ↦ h2 ⟨h1, h⟩, h1⟩;
        exact ⟨h2, fun h ↦ h1 h.2⟩]
    rw [hset]; exact hae
  have hS_pos : 0 < volume S := by
    have hvol1 : volume (CubeReflection.unitCube 1) ≤ volume S :=
      (measure_mono (s := CubeReflection.unitCube 1) (t := S ∪ (CubeReflection.unitCube 1 \ S))
        fun x hx ↦ by
        by_cases hxS : x ∈ S <;> [exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩]).trans
        ((measure_union_le S (CubeReflection.unitCube 1 \ S)).trans (by rw [hnull, add_zero]))
    rw [CubeReflection.volume_unitCube] at hvol1; exact lt_of_lt_of_le zero_lt_one hvol1
  exact not_exists_cubeReflection_dim_one
    ⟨Φ, S, hΦ_out, fun _ hx ↦ hx.1, hS_pos, fun _ hx ↦ hx.2⟩

end MainTheorems

end EuclideanSpace

end
