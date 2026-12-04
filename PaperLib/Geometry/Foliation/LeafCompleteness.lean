/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Topology
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.WeakEmbeddedness
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.LocallyConstant.Lindelof

/-!
# Intrinsic Leaf Manifold Structure and Geodesic Completeness for Smooth Euclidean Foliations

Construction (under standard Lean axioms) of the canonical intrinsic leaf manifold `FoliationLeaf F
x₀` of any smooth
`n`-dimensional foliation `F` of `ℝ^m` (`n, m : ℕ`) through any basepoint `x₀ ∈ ℝ^m`, together with
its induced smooth Riemannian metric, weak embeddedness, and metric/geodesic completeness:

1. **Flat-box plaque atlas and Lindelöf second-countability**: around each point of `ℝ^m`, Frobenius
   flat coordinates decompose into orthogonal tangential and transverse balls; extracting a
   countable subcover of `ℝ^m` and tracking locally constant transverse coordinates on Lindelöf
   plaque intersections shows that every connected component of the glued plaque manifold is
   `σ`-compact and second-countable.
2. **Intrinsic leaf manifold and weak embeddedness**: `FoliationLeaf F x₀` is a connected,
   Hausdorff, second-countable, `σ`-compact, boundaryless smooth `n`-manifold whose canonical
   injective immersion `foliationLeafInclusion F x₀ : FoliationLeaf F x₀ → ℝ^m` has range
   `F.leaf x₀` and tangent image `F.distribution`, and factors every continuous map from a locally
   connected space (and every `C^∞` map from a manifold) into `F.leaf x₀`.
3. **Induced Riemannian metric and geodesic completeness**: endowed with the Riemannian metric and
   distance pulled back from `ℝ^m`, `FoliationLeaf F x₀` is a complete Riemannian `n`-manifold and
   `foliationLeafInclusion F x₀` is a smooth isometric immersion.
4. **Affine-subspace foliation base case**: for `TauCeti.Foliation.ofSubmodule S (by simp)`, the
   canonical leaf inclusion is a global smooth `IsIsometricEmbedding`.

## Main declarations
- `TauCeti.Manifold.FoliationLeaf`, `TauCeti.Manifold.foliationLeafInclusion`,
  `TauCeti.Manifold.foliationLeafBasepoint`, `TauCeti.Manifold.foliationLeafInducedMetric`.
- `TauCeti.Manifold.exists_foliationLeaf_chartedSpace`,
  `TauCeti.Manifold.foliationLeafInclusion_basepoint`,
  `TauCeti.Manifold.foliationLeafInclusion_injective`,
  `TauCeti.Manifold.range_foliationLeafInclusion`,
  `TauCeti.Manifold.isIntegralManifold_foliationLeafInclusion`,
  `TauCeti.Manifold.range_mfderiv_foliationLeafInclusion`,
  `TauCeti.Manifold.mfderiv_foliationLeafInclusion_mem_distribution`,
  `TauCeti.Manifold.isIsometricImmersion_foliationLeafInclusion`.
- `TauCeti.Manifold.foliationLeaf_continuous_lift`,
  `TauCeti.Manifold.foliationLeaf_contMDiff_lift`,
  `TauCeti.Manifold.instCompleteSpaceFoliationLeaf`,
  `TauCeti.Manifold.exists_complete_leaf_isIsometricImmersion`.
- `TauCeti.Manifold.isIsometricEmbedding_foliationLeafInclusion_ofSubmodule`.
-/

public section

open Bundle Filter Function Manifold Metric Set TopologicalSpace Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology
noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Orthogonal flat-box plaques and countable subcover -/

section FlatBoxPlaques

variable {m n : ℕ} (F : TauCeti.Foliation (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m)) n)

private structure FlatBox (z : EuclideanSpace ℝ (Fin m)) where
  W : Submodule ℝ (EuclideanSpace ℝ (Fin m))
  Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
    ((⊤ : ℕ∞) : ℕ∞ω)
  L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] W
  r : ℝ
  r_pos : 0 < r
  mem_source : z ∈ Φ.source
  ball_subset_target : Metric.ball (Φ z) (2 * r) ⊆ Φ.target
  map_distribution : ∀ y ∈ Φ.source,
    (F.distribution y).map (mfderiv (𝓡 m) (𝓡 m) Φ y).toLinearMap = W

private def chooseFlatBox (z : EuclideanSpace ℝ (Fin m)) : FlatBox F z := by
  have hex := F.isInvolutiveDistribution.exists_isIntegralManifold (m := (⊤ : ℕ∞)) le_top
    (r := ∞) (by simp) F.isContMDiffDistribution z
  let W := hex.choose
  let Φ := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hW : Module.finrank ℝ W = n := hspec.1
  have hz : z ∈ Φ.source := hspec.2.1
  have hflat := hspec.2.2.1
  let bW : OrthonormalBasis (Fin n) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] W := bW.repr.symm
  have hball := Metric.isOpen_iff.1 Φ.open_target (Φ z) (Φ.map_source hz)
  let δ := hball.choose
  have hδ : 0 < δ := hball.choose_spec.1
  have hδsub : Metric.ball (Φ z) δ ⊆ Φ.target := hball.choose_spec.2
  refine ⟨W, Φ, L, δ / 2, half_pos hδ, hz, ?_, hflat⟩
  rwa [mul_div_cancel₀ _ two_ne_zero]

private def flatBoxDomain {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y ∈ B.Φ.source |
    ‖B.W.orthogonalProjectionOnto (B.Φ y - B.Φ z)‖ < B.r ∧
    ‖B.Wᗮ.orthogonalProjectionOnto (B.Φ y - B.Φ z)‖ < B.r}

private theorem isOpen_flatBoxDomain {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z) :
    IsOpen (flatBoxDomain F B) := by
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦
      (‖B.W.orthogonalProjectionOnto (v - B.Φ z)‖,
       ‖B.Wᗮ.orthogonalProjectionOnto (v - B.Φ z)‖) :=
    ((continuous_norm.comp (B.W.orthogonalProjectionOnto.continuous.comp
        (continuous_id.sub continuous_const))).prodMk
      (continuous_norm.comp (B.Wᗮ.orthogonalProjectionOnto.continuous.comp
        (continuous_id.sub continuous_const))))
  have hV : IsOpen {v : EuclideanSpace ℝ (Fin m) |
      ‖B.W.orthogonalProjectionOnto (v - B.Φ z)‖ < B.r ∧
      ‖B.Wᗮ.orthogonalProjectionOnto (v - B.Φ z)‖ < B.r} :=
    (isOpen_Iio.prod isOpen_Iio).preimage hcont
  exact B.Φ.contMDiffOn.continuousOn.isOpen_inter_preimage B.Φ.open_source hV

private theorem self_mem_flatBoxDomain {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z) :
    z ∈ flatBoxDomain F B := by
  refine ⟨B.mem_source, ?_, ?_⟩ <;> simp [B.r_pos]

private def flatBoxPlaqueDom {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 B.r, Metric.isOpen_ball⟩

private def flatBoxPlaqueCenter {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z) :
    flatBoxPlaqueDom F B :=
  ⟨0, Metric.mem_ball_self B.r_pos⟩

private def FlatBoxTransverseBall {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z) : Type :=
  Metric.ball (0 : B.Wᗮ) B.r

private theorem flatBox_affine_mem_target {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (u : flatBoxPlaqueDom F B) (t : FlatBoxTransverseBall F B) :
    B.Φ z + (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)) ∈
      B.Φ.target := by
  apply B.ball_subset_target
  rw [Metric.mem_ball, dist_eq_norm,
    show B.Φ z + (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)) - B.Φ z =
      (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)) by abel]
  have hu : ‖u.1‖ < B.r := by simpa [flatBoxPlaqueDom, Metric.mem_ball] using u.2
  have ht : ‖t.1‖ < B.r := by
    have ht' : t.1 ∈ Metric.ball (0 : B.Wᗮ) B.r := t.2
    simpa [Metric.mem_ball] using ht'
  calc ‖(B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m))‖
      ≤ ‖(B.L u.1 : EuclideanSpace ℝ (Fin m))‖ + ‖(t.1 : EuclideanSpace ℝ (Fin m))‖ :=
        norm_add_le _ _
    _ = ‖u.1‖ + ‖t.1‖ := by rw [Submodule.norm_coe, B.L.norm_map, Submodule.norm_coe]
    _ < B.r + B.r := add_lt_add hu ht
    _ = 2 * B.r := (two_mul B.r).symm

private def flatBoxPlaque {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B) : EuclideanSpace ℝ (Fin m) :=
  B.Φ.symm (B.Φ z + (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)))

private theorem flatBoxPlaque_mem_source {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B) :
    flatBoxPlaque F B t u ∈ B.Φ.source :=
  B.Φ.map_target (flatBox_affine_mem_target F B u t)

private theorem chart_flatBoxPlaque {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B) :
    B.Φ (flatBoxPlaque F B t u) =
      B.Φ z + (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)) :=
  B.Φ.right_inv (flatBox_affine_mem_target F B u t)

private theorem chart_flatBoxPlaque_sub {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B) :
    B.Φ (flatBoxPlaque F B t u) - B.Φ z =
      (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)) := by
  rw [chart_flatBoxPlaque]; abel

private theorem flatBoxPlaque_mem_domain {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B) :
    flatBoxPlaque F B t u ∈ flatBoxDomain F B := by
  refine ⟨flatBoxPlaque_mem_source F B t u, ?_, ?_⟩
  · rw [chart_flatBoxPlaque_sub, map_add, B.W.orthogonalProjectionOnto_mem_subspace_eq_self,
      B.W.orthogonalProjectionOnto_apply_of_mem_orthogonal t.1.2, add_zero, B.L.norm_map]
    simpa [flatBoxPlaqueDom, Metric.mem_ball] using u.2
  · rw [chart_flatBoxPlaque_sub, map_add,
      B.W.orthogonalProjectionOnto_orthogonal_apply_eq_zero (B.L u.1).2, zero_add,
      B.Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]
    have ht' : t.1 ∈ Metric.ball (0 : B.Wᗮ) B.r := t.2
    simpa [Metric.mem_ball] using ht'

private theorem transverse_flatBoxPlaque {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B) :
    B.Wᗮ.orthogonalProjectionOnto (B.Φ (flatBoxPlaque F B t u) - B.Φ z) = t.1 := by
  rw [chart_flatBoxPlaque_sub, map_add,
    B.W.orthogonalProjectionOnto_orthogonal_apply_eq_zero (B.L u.1).2, zero_add,
    B.Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem flatBox_orth_decomp {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (v : EuclideanSpace ℝ (Fin m)) :
    (B.W.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin m)) +
      (B.Wᗮ.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin m)) = v := by
  rw [B.W.orthogonalProjectionOnto_orthogonal, Submodule.coe_orthogonalProjectionOnto_apply]
  exact add_sub_cancel _ _

private theorem exists_flatBoxPlaque_of_mem_domain {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ flatBoxDomain F B) :
    ∃ (t : FlatBoxTransverseBall F B) (u : flatBoxPlaqueDom F B), flatBoxPlaque F B t u = y := by
  let w := B.W.orthogonalProjectionOnto (B.Φ y - B.Φ z)
  let t₀ := B.Wᗮ.orthogonalProjectionOnto (B.Φ y - B.Φ z)
  have hu_mem : B.L.symm w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) B.r := by
    rw [Metric.mem_ball, dist_zero_right, B.L.symm.norm_map]; exact hy.2.1
  have ht_mem : t₀ ∈ Metric.ball (0 : B.Wᗮ) B.r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hy.2.2
  refine ⟨⟨t₀, ht_mem⟩, ⟨B.L.symm w, hu_mem⟩, ?_⟩
  change B.Φ.symm (B.Φ z + (B.L (B.L.symm w) : EuclideanSpace ℝ (Fin m)) +
    (t₀ : EuclideanSpace ℝ (Fin m))) = y
  rw [B.L.apply_symm_apply, add_assoc, flatBox_orth_decomp F B, add_sub_cancel]
  exact B.Φ.left_inv hy.1

private theorem injective_flatBoxPlaque {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) : Function.Injective (flatBoxPlaque F B t) := by
  intro u₁ u₂ hEq
  have hΦ := congrArg B.Φ hEq
  rw [chart_flatBoxPlaque, chart_flatBoxPlaque] at hΦ
  have hL : (B.L u₁.1 : EuclideanSpace ℝ (Fin m)) = (B.L u₂.1 : EuclideanSpace ℝ (Fin m)) :=
    add_left_cancel (add_right_cancel hΦ)
  exact Subtype.ext (B.L.injective (Subtype.ext hL))

private theorem isIntegralManifold_flatBoxPlaque {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) :
    TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution (flatBoxPlaque F B t) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    B.W.subtypeL.comp B.L.toLinearIsometry.toContinuousLinearMap
  let p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ (B.Φ z + (t.1 : EuclideanSpace ℝ (Fin m))) + A u
  have hp_eq (u : flatBoxPlaqueDom F B) :
      B.Φ z + (B.L u.1 : EuclideanSpace ℝ (Fin m)) + (t.1 : EuclideanSpace ℝ (Fin m)) = p u.1 := by
    simp only [p, A, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]; abel
  have hp_cmd : ContMDiff (𝓡 n) (𝓡 m) ((⊤ : ℕ∞) : ℕ∞ω) p :=
    (contDiff_const.add A.contDiff).contMDiff
  have hf_cmd : ContMDiff (𝓡 n) (𝓡 m) ((⊤ : ℕ∞) : ℕ∞ω) (flatBoxPlaque F B t) := by
    have h : flatBoxPlaque F B t = fun u : flatBoxPlaqueDom F B ↦ B.Φ.symm (p u.1) :=
      funext fun u ↦ congrArg B.Φ.symm (hp_eq u)
    rw [h]
    exact B.Φ.symm.contMDiffOn.comp_contMDiff (hp_cmd.comp contMDiff_subtype_val)
      fun u ↦ hp_eq u ▸ flatBox_affine_mem_target F B u t
  have hcomp : B.Φ ∘ flatBoxPlaque F B t =
      p ∘ (Subtype.val : flatBoxPlaqueDom F B → EuclideanSpace ℝ (Fin n)) :=
    funext fun u ↦ (chart_flatBoxPlaque F B t u).trans (hp_eq u)
  have hdp (u : EuclideanSpace ℝ (Fin n)) : fderiv ℝ p u = A :=
    (A.hasFDerivAt.const_add _).fderiv
  have hchain (u : flatBoxPlaqueDom F B) :
      (mfderiv (𝓡 m) (𝓡 m) B.Φ (flatBoxPlaque F B t u)).comp
        (mfderiv (𝓡 n) (𝓡 m) (flatBoxPlaque F B t) u) = A := by
    rw [← mfderiv_comp u (B.Φ.mdifferentiableAt (by simp) (flatBoxPlaque_mem_source F B t u))
      ((hf_cmd u).mdifferentiableAt (by simp)), hcomp]
    ext v
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply v, mfderiv_eq_fderiv, hdp]
    rfl
  rw [TauCeti.isIntegralManifold_iff]
  refine ⟨⟨flatBoxPlaqueCenter F B⟩,
    ContMDiff.isImmersion_of_injective_mfderiv hf_cmd (by simp) fun u a b hab ↦ ?_, fun u ↦ ?_⟩
  · have h := congrArg (mfderiv (𝓡 m) (𝓡 m) B.Φ (flatBoxPlaque F B t u)) hab
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hchain] at h
    exact B.L.injective (Subtype.ext h)
  · apply Submodule.map_injective_of_injective
      ((B.Φ.isLocalDiffeomorphAt (𝓡 m) (𝓡 m) ((⊤ : ℕ∞) : ℕ∞ω)
        (flatBoxPlaque_mem_source F B t u)).isInvertible_mfderiv (by simp)).injective
    rw [B.map_distribution _ (flatBoxPlaque_mem_source F B t u), ← LinearMap.range_comp,
      ← ContinuousLinearMap.toLinearMap_comp, hchain]
    ext v
    simp only [LinearMap.mem_range]
    refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ (B.L w).2, fun hv ↦ ⟨B.L.symm ⟨v, hv⟩, ?_⟩⟩
    change ((B.L (B.L.symm ⟨v, hv⟩) : B.W) : EuclideanSpace ℝ (Fin m)) = v
    rw [B.L.apply_symm_apply]

private theorem sameLeaf_flatBoxPlaque {z : EuclideanSpace ℝ (Fin m)} (B : FlatBox F z)
    (t : FlatBoxTransverseBall F B) (u₁ u₂ : flatBoxPlaqueDom F B) :
    F.SameLeaf (flatBoxPlaque F B t u₁) (flatBoxPlaque F B t u₂) := by
  suffices h0 : ∀ u : flatBoxPlaqueDom F B,
      F.SameLeaf (flatBoxPlaque F B t (flatBoxPlaqueCenter F B)) (flatBoxPlaque F B t u) from
    (h0 u₁).symm.trans (h0 u₂)
  intro u
  let seg : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ s • u.1
  have hseg_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      seg s ∈ (flatBoxPlaqueDom F B : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [show (flatBoxPlaqueDom F B : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 B.r from rfl,
      Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    have hu : ‖u.1‖ < B.r := by simpa [flatBoxPlaqueDom, Metric.mem_ball] using u.2
    nlinarith [hs.2, norm_nonneg u.1]
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    B.W.subtypeL.comp B.L.toLinearIsometry.toContinuousLinearMap
  let γ : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ B.Φ.symm (B.Φ z + (B.L (s • u.1) : EuclideanSpace ℝ (Fin m)) +
      (t.1 : EuclideanSpace ℝ (Fin m)))
  have hγ_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s = flatBoxPlaque F B t ⟨seg s, hseg_mem hs⟩ :=
    rfl
  have haff_cd : ContDiff ℝ ∞ (fun s : ℝ ↦
      B.Φ z + A (s • u.1) + (t.1 : EuclideanSpace ℝ (Fin m))) :=
    ((contDiff_const.add (A.contDiff.comp (contDiff_id.smul contDiff_const))).add contDiff_const)
  have hγ_eq' : γ = fun s ↦ B.Φ.symm (B.Φ z + A (s • u.1) + (t.1 : EuclideanSpace ℝ (Fin m))) :=
    rfl
  have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) 1 γ (Icc 0 1) := by
    rw [hγ_eq']
    exact (B.Φ.symm.contMDiffOn.of_le (by simp)).comp
      (haff_cd.contMDiff.contMDiffOn.of_le (by simp)) fun s hs ↦
        flatBox_affine_mem_target F B ⟨seg s, hseg_mem hs⟩ t
  refine (TauCeti.Foliation.joinedByTangentCurve_iff.2 ⟨γ, hγ_cmd, fun s hs ↦ ?_,
    by simp [hγ_eq (left_mem_Icc.2 zero_le_one), flatBoxPlaqueCenter, seg],
    by simp [hγ_eq (right_mem_Icc.2 zero_le_one), seg]⟩).sameLeaf
  let us : flatBoxPlaqueDom F B := ⟨seg s, hseg_mem hs⟩
  have hΦ_src : γ s ∈ B.Φ.source := hγ_eq hs ▸ flatBoxPlaque_mem_source F B t us
  have hΦγ : EqOn (B.Φ ∘ γ) (fun r ↦ B.Φ z + A (r • u.1) + (t.1 : EuclideanSpace ℝ (Fin m)))
      (Icc 0 1) := fun r hr ↦ chart_flatBoxPlaque F B t ⟨seg r, hseg_mem hr⟩
  have hmap := B.map_distribution (γ s) hΦ_src
  have hinj_Φ := ((B.Φ.isLocalDiffeomorphAt (𝓡 m) (𝓡 m) ((⊤ : ℕ∞) : ℕ∞ω)
    hΦ_src).isInvertible_mfderiv (by simp)).injective
  have hder_aff : HasDerivWithinAt
      (fun r : ℝ ↦ B.Φ z + A (r • u.1) + (t.1 : EuclideanSpace ℝ (Fin m))) (A u.1) (Icc 0 1) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ B.Φ z + A (r • u.1) + (t.1 : EuclideanSpace ℝ (Fin m)))
        (A u.1) s := by
      simpa using ((A.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const u.1)).const_add (B.Φ z)).add_const
          (t.1 : EuclideanSpace ℝ (Fin m))
    exact h1.hasDerivWithinAt
  have hder_Φγ : HasDerivWithinAt (B.Φ ∘ γ)
      (mfderiv (𝓡 m) (𝓡 m) B.Φ (γ s) (curveVelocityWithin (𝓡 m) γ (Icc 0 1) s)) (Icc 0 1) s := by
    have hmd_Φ : MDifferentiableAt (𝓡 m) (𝓡 m) B.Φ (γ s) :=
      B.Φ.mdifferentiableAt (by simp) hΦ_src
    exact hasDerivWithinAt_comp_curve hmd_Φ
      (hasMFDerivWithinAt_curveVelocityWithin ((hγ_cmd.mdifferentiableOn one_ne_zero) s hs))
  have hder1 : HasDerivWithinAt
      (fun r ↦ B.Φ z + A (r • u.1) + (t.1 : EuclideanSpace ℝ (Fin m)))
      (mfderiv (𝓡 m) (𝓡 m) B.Φ (γ s) (curveVelocityWithin (𝓡 m) γ (Icc 0 1) s)) (Icc 0 1) s :=
    hder_Φγ.congr hΦγ.symm (hΦγ hs).symm
  have hEq_vel : mfderiv (𝓡 m) (𝓡 m) B.Φ (γ s) (curveVelocityWithin (𝓡 m) γ (Icc 0 1) s) =
      A u.1 := by
    rw [← hder1.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
      hder_aff.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  have hmem_W : (mfderiv (𝓡 m) (𝓡 m) B.Φ (γ s)).toLinearMap
      (curveVelocityWithin (𝓡 m) γ (Icc 0 1) s) ∈ B.W := by
    rw [show ((mfderiv (𝓡 m) (𝓡 m) B.Φ (γ s)).toLinearMap
        (curveVelocityWithin (𝓡 m) γ (Icc 0 1) s)) = A u.1 from hEq_vel]
    exact (B.L u.1).2
  rw [← hmap] at hmem_W
  obtain ⟨w, hwD, hwEq⟩ := hmem_W
  exact hinj_Φ hwEq ▸ hwD

private def countableBoxCenters : Set (EuclideanSpace ℝ (Fin m)) :=
  (TopologicalSpace.isOpen_iUnion_countable
    (fun z : EuclideanSpace ℝ (Fin m) ↦ flatBoxDomain F (chooseFlatBox F z))
    (fun z ↦ isOpen_flatBoxDomain F (chooseFlatBox F z))).choose

private theorem countable_countableBoxCenters : (countableBoxCenters F).Countable :=
  (TopologicalSpace.isOpen_iUnion_countable
    (fun z : EuclideanSpace ℝ (Fin m) ↦ flatBoxDomain F (chooseFlatBox F z))
    (fun z ↦ isOpen_flatBoxDomain F (chooseFlatBox F z))).choose_spec.1

private theorem iUnion_countableBoxCenters_eq_univ :
    (⋃ z ∈ countableBoxCenters F, flatBoxDomain F (chooseFlatBox F z)) = Set.univ := by
  dsimp only [countableBoxCenters]
  rw [(TopologicalSpace.isOpen_iUnion_countable
    (fun z : EuclideanSpace ℝ (Fin m) ↦ flatBoxDomain F (chooseFlatBox F z))
    (fun z ↦ isOpen_flatBoxDomain F (chooseFlatBox F z))).choose_spec.2]
  exact eq_univ_of_forall fun z ↦ mem_iUnion.2 ⟨z, self_mem_flatBoxDomain F (chooseFlatBox F z)⟩

private def PlaqueIdx : Type :=
  Σ z : countableBoxCenters F, FlatBoxTransverseBall F (chooseFlatBox F z.1)

private def plaqueDomOf (i : PlaqueIdx F) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  flatBoxPlaqueDom F (chooseFlatBox F i.1.1)

private def plaqueMapOf (i : PlaqueIdx F) : plaqueDomOf F i → EuclideanSpace ℝ (Fin m) :=
  flatBoxPlaque F (chooseFlatBox F i.1.1) i.2

private theorem isIntegralManifold_plaqueMapOf (i : PlaqueIdx F) :
    TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution (plaqueMapOf F i) :=
  isIntegralManifold_flatBoxPlaque F (chooseFlatBox F i.1.1) i.2

private theorem injective_plaqueMapOf (i : PlaqueIdx F) :
    Function.Injective (plaqueMapOf F i) :=
  injective_flatBoxPlaque F (chooseFlatBox F i.1.1) i.2

private theorem cover_plaqueMapOf (x : EuclideanSpace ℝ (Fin m)) :
    ∃ (i : PlaqueIdx F) (u : plaqueDomOf F i), plaqueMapOf F i u = x := by
  have hx : x ∈ ⋃ z ∈ countableBoxCenters F, flatBoxDomain F (chooseFlatBox F z) := by
    rw [iUnion_countableBoxCenters_eq_univ F]; exact mem_univ x
  obtain ⟨z, hz, hxB⟩ := mem_iUnion₂.1 hx
  obtain ⟨t, u, htu⟩ := exists_flatBoxPlaque_of_mem_domain F (chooseFlatBox F z) hxB
  exact ⟨⟨⟨z, hz⟩, t⟩, u, htu⟩

private theorem countable_inter_plaqueMapOf (i : PlaqueIdx F) :
    Set.Countable {j : PlaqueIdx F |
      (Set.range (plaqueMapOf F i) ∩ Set.range (plaqueMapOf F j)).Nonempty} := by
  have : Countable (countableBoxCenters F) := (countable_countableBoxCenters F).to_subtype
  have hsub : {j : PlaqueIdx F |
      (Set.range (plaqueMapOf F i) ∩ Set.range (plaqueMapOf F j)).Nonempty} ⊆
      ⋃ z : countableBoxCenters F,
        (Sigma.mk z) '' {t : FlatBoxTransverseBall F (chooseFlatBox F z.1) |
          (Set.range (plaqueMapOf F i) ∩
            Set.range (flatBoxPlaque F (chooseFlatBox F z.1) t)).Nonempty} := by
    rintro ⟨z, t⟩ hne
    exact mem_iUnion.2 ⟨z, t, hne, rfl⟩
  refine (countable_iUnion fun z : countableBoxCenters F ↦ Countable.image ?_ _).mono hsub
  let B := chooseFlatBox F z.1
  let f := plaqueMapOf F i
  have hf_int := isIntegralManifold_plaqueMapOf F i
  let S : Set (plaqueDomOf F i) := f ⁻¹' flatBoxDomain F B
  have hS_open : IsOpen S := (isOpen_flatBoxDomain F B).preimage hf_int.contMDiff.continuous
  let τ : S → B.Wᗮ := fun u ↦ B.Wᗮ.orthogonalProjectionOnto (B.Φ (f u.1) - B.Φ z.1)
  have hτ_lc : IsLocallyConstant τ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    have hstay := hf_int.eventually_sub_mem_of_flatChart (by simp) B.Φ.toPartialEquiv
      B.Φ.open_source B.Φ.contMDiffOn B.W B.map_distribution u.2.1
    filter_upwards [continuous_subtype_val.continuousAt.eventually hstay] with u' hu'
    have hdiff : (B.Φ (f u'.1) - B.Φ z.1) - (B.Φ (f u.1) - B.Φ z.1) ∈ B.W := by
      simpa only [sub_sub_sub_cancel_right] using hu'
    have h0 := B.W.orthogonalProjectionOnto_orthogonal_apply_eq_zero hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hrange_cnt : (Set.range τ).Countable := hτ_lc.range_countable
  have hsub_t : ((Subtype.val : FlatBoxTransverseBall F B → B.Wᗮ) ''
      {t : FlatBoxTransverseBall F B |
        (Set.range f ∩ Set.range (flatBoxPlaque F B t)).Nonempty}) ⊆ Set.range τ := by
    rintro _ ⟨t, ⟨_, ⟨u, rfl⟩, ⟨v, hv⟩⟩, rfl⟩
    have huS : u ∈ S := by
      change f u ∈ flatBoxDomain F B
      rw [← hv]; exact flatBoxPlaque_mem_domain F B t v
    refine ⟨⟨u, huS⟩, ?_⟩
    change B.Wᗮ.orthogonalProjectionOnto (B.Φ (f u) - B.Φ z.1) = t.1
    rw [← hv]; exact transverse_flatBoxPlaque F B t v
  have hcnt_img : Countable ↥((Subtype.val : FlatBoxTransverseBall F B → B.Wᗮ) ''
      {t : FlatBoxTransverseBall F B |
        (Set.range f ∩ Set.range (flatBoxPlaque F B t)).Nonempty}) :=
    (hrange_cnt.mono hsub_t).to_subtype
  let toImg : ↥{t : FlatBoxTransverseBall F B |
      (Set.range f ∩ Set.range (flatBoxPlaque F B t)).Nonempty} →
    ↥((Subtype.val : FlatBoxTransverseBall F B → B.Wᗮ) ''
      {t : FlatBoxTransverseBall F B |
        (Set.range f ∩ Set.range (flatBoxPlaque F B t)).Nonempty}) :=
    fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
  have hcnt_sub : Countable ↥{t : FlatBoxTransverseBall F B |
      (Set.range f ∩ Set.range (flatBoxPlaque F B t)).Nonempty} :=
    Function.Injective.countable (f := toImg) fun x₁ x₂ h ↦ by
      have hval : x₁.1.1 = x₂.1.1 := congrArg (fun y ↦ y.1) h
      exact Subtype.ext (Subtype.ext hval)
  exact Set.countable_coe_iff.1 hcnt_sub

end FlatBoxPlaques

/-! ### 2. Intrinsic foliation manifold and connected-component leaf carrier -/

section LeafTopology

variable {m n : ℕ} (F : TauCeti.Foliation (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m)) n)

@[instance_reducible]
private def intrinsicTop : TopologicalSpace (EuclideanSpace ℝ (Fin m)) :=
  ⨆ i : PlaqueIdx F, TopologicalSpace.coinduced (plaqueMapOf F i) inferInstance

private abbrev IntrinsicSpace : Type :=
  WithTopology (EuclideanSpace ℝ (Fin m)) (intrinsicTop F)

private instance instChartedSpaceIntrinsicSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (IntrinsicSpace F) :=
  TauCeti.chartedSpaceOfIntegralManifolds (isIntegralManifold_plaqueMapOf F) le_top (r := ∞)
    (by simp) F.isInvolutiveDistribution F.isContMDiffDistribution (injective_plaqueMapOf F)
    (cover_plaqueMapOf F)

private instance instIsManifoldIntrinsicSpace :
    IsManifold (𝓡 n) ∞ (IntrinsicSpace F) :=
  TauCeti.isManifold_chartedSpaceOfIntegralManifolds (isIntegralManifold_plaqueMapOf F) le_top
    (r := ∞) (by simp) F.isInvolutiveDistribution F.isContMDiffDistribution
    (injective_plaqueMapOf F) (cover_plaqueMapOf F)

private theorem isIntegralManifold_intrinsicProj :
    TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution
      (WithTopology.ofTopology : IntrinsicSpace F → EuclideanSpace ℝ (Fin m)) :=
  TauCeti.isIntegralManifold_ofTopology (isIntegralManifold_plaqueMapOf F) le_top (r := ∞)
    (by simp) F.isInvolutiveDistribution F.isContMDiffDistribution (injective_plaqueMapOf F)
    (cover_plaqueMapOf F)

private instance instT2SpaceIntrinsicSpace : T2Space (IntrinsicSpace F) :=
  T2Space.of_injective_continuous (WithTopology.ofTopology_injective (intrinsicTop F))
    (isIntegralManifold_intrinsicProj F).contMDiff.continuous

private instance instLocallyPathConnectedSpaceIntrinsicSpace :
    LocallyPathConnectedSpace (IntrinsicSpace F) :=
  (𝓡 n).locallyPathConnectedSpace_of_chartedSpace (IntrinsicSpace F)

private def intrinsicPlaqueEmb (i : PlaqueIdx F) : plaqueDomOf F i → IntrinsicSpace F :=
  WithTopology.toTopology (intrinsicTop F) ∘ plaqueMapOf F i

private theorem isOpenEmbedding_intrinsicPlaqueEmb (i : PlaqueIdx F) :
    IsOpenEmbedding (intrinsicPlaqueEmb F i) :=
  TauCeti.isOpenEmbedding_integral_coinduced (isIntegralManifold_plaqueMapOf F) le_top (r := ∞)
    (by simp) F.isInvolutiveDistribution F.isContMDiffDistribution (injective_plaqueMapOf F) i

private theorem isConnected_range_intrinsicPlaqueEmb (i : PlaqueIdx F) :
    IsConnected (Set.range (intrinsicPlaqueEmb F i)) := by
  have hdom : IsConnected (Set.univ : Set (plaqueDomOf F i)) := by
    have hball : IsConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
        (chooseFlatBox F i.1.1).r) :=
      (convex_ball 0 _).isConnected (Metric.nonempty_ball.2 (chooseFlatBox F i.1.1).r_pos)
    have : ConnectedSpace (plaqueDomOf F i) := isConnected_iff_connectedSpace.1 hball
    exact isConnected_univ
  rw [← image_univ]
  exact hdom.image _ (isOpenEmbedding_intrinsicPlaqueEmb F i).continuous.continuousOn

private def LeafOpen (x₀ : EuclideanSpace ℝ (Fin m)) :
    TopologicalSpace.Opens (IntrinsicSpace F) :=
  ⟨connectedComponent (WithTopology.toTopology (intrinsicTop F) x₀), isOpen_connectedComponent⟩

private abbrev LeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) : Type :=
  LeafOpen F x₀

private instance instTopologicalSpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    TopologicalSpace (LeafCarrier F x₀) :=
  inferInstanceAs (TopologicalSpace (LeafOpen F x₀))

private instance instChartedSpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (LeafCarrier F x₀) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) (LeafOpen F x₀))

private instance instIsManifoldLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    IsManifold (𝓡 n) ∞ (LeafCarrier F x₀) :=
  inferInstanceAs (IsManifold (𝓡 n) ∞ (LeafOpen F x₀))

private instance instT2SpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    T2Space (LeafCarrier F x₀) :=
  inferInstanceAs (T2Space (LeafOpen F x₀))

private instance instConnectedSpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    ConnectedSpace (LeafCarrier F x₀) :=
  isConnected_iff_connectedSpace.1 isConnected_connectedComponent

private instance instLocallyCompactSpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    LocallyCompactSpace (LeafCarrier F x₀) :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) (LeafCarrier F x₀)

private instance instT3SpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    T3Space (LeafCarrier F x₀) := inferInstance

private def plaqueChainStep (C : Set (PlaqueIdx F)) : Set (PlaqueIdx F) :=
  ⋃ i ∈ C, {j : PlaqueIdx F |
    (Set.range (plaqueMapOf F i) ∩ Set.range (plaqueMapOf F j)).Nonempty}

private def plaqueChain (i₀ : PlaqueIdx F) : ℕ → Set (PlaqueIdx F)
  | 0 => {i₀}
  | d + 1 => plaqueChainStep F (plaqueChain i₀ d)

private theorem countable_plaqueChain (i₀ : PlaqueIdx F) :
    ∀ d : ℕ, (plaqueChain F i₀ d).Countable
  | 0 => countable_singleton i₀
  | d + 1 => (countable_plaqueChain i₀ d).biUnion fun i _ ↦ countable_inter_plaqueMapOf F i

private theorem connectedComponent_eq_biUnion_plaqueChain (x₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ C : Set (PlaqueIdx F), C.Countable ∧
      connectedComponent (WithTopology.toTopology (intrinsicTop F) x₀) =
        ⋃ i ∈ C, Set.range (intrinsicPlaqueEmb F i) := by
  obtain ⟨i₀, u₀, hu₀⟩ := cover_plaqueMapOf F x₀
  let q₀ : IntrinsicSpace F := WithTopology.toTopology (intrinsicTop F) x₀
  have hq₀_mem : q₀ ∈ Set.range (intrinsicPlaqueEmb F i₀) :=
    ⟨u₀, congrArg (WithTopology.toTopology (intrinsicTop F)) hu₀⟩
  let C : Set (PlaqueIdx F) := ⋃ d : ℕ, plaqueChain F i₀ d
  have hC_cnt : C.Countable := countable_iUnion (countable_plaqueChain F i₀)
  let W₀ : Set (IntrinsicSpace F) := ⋃ i ∈ C, Set.range (intrinsicPlaqueEmb F i)
  have hInter_iff (i j : PlaqueIdx F) :
      (Set.range (intrinsicPlaqueEmb F i) ∩ Set.range (intrinsicPlaqueEmb F j)).Nonempty ↔
        (Set.range (plaqueMapOf F i) ∩ Set.range (plaqueMapOf F j)).Nonempty := by
    constructor
    · rintro ⟨q, ⟨u, rfl⟩, ⟨v, hv⟩⟩
      exact ⟨plaqueMapOf F i u, mem_range_self u, v,
        WithTopology.toTopology_injective (intrinsicTop F) hv⟩
    · rintro ⟨y, ⟨u, rfl⟩, ⟨v, hv⟩⟩
      exact ⟨intrinsicPlaqueEmb F i u, mem_range_self u, v,
        congrArg (WithTopology.toTopology (intrinsicTop F)) hv⟩
  have hsub_cc : ∀ d : ℕ, ∀ i ∈ plaqueChain F i₀ d,
      Set.range (intrinsicPlaqueEmb F i) ⊆ connectedComponent q₀ := by
    intro d
    induction d with
    | zero =>
      rintro i hi
      rw [plaqueChain, mem_singleton_iff] at hi
      subst hi
      exact (isConnected_range_intrinsicPlaqueEmb F i).isPreconnected.subset_connectedComponent
        hq₀_mem
    | succ d ih =>
      intro j hj
      obtain ⟨i, hi, hij⟩ := mem_iUnion₂.1 hj
      obtain ⟨q, hqi, hqj⟩ := (hInter_iff i j).2 hij
      rw [connectedComponent_eq (ih i hi hqi)]
      exact (isConnected_range_intrinsicPlaqueEmb F j).isPreconnected.subset_connectedComponent hqj
  have hW₀_sub : W₀ ⊆ connectedComponent q₀ :=
    iUnion₂_subset fun i hi ↦ by
      obtain ⟨d, hd⟩ := mem_iUnion.1 hi
      exact hsub_cc d i hd
  have hW₀_open : IsOpen W₀ :=
    isOpen_biUnion fun i _ ↦ (isOpenEmbedding_intrinsicPlaqueEmb F i).isOpen_range
  have hW₀_closed : IsClosed W₀ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q hq
    obtain ⟨j, v, hv⟩ := cover_plaqueMapOf F (WithTopology.ofTopology q)
    have hqj : q ∈ Set.range (intrinsicPlaqueEmb F j) :=
      ⟨v, (congrArg (WithTopology.toTopology (intrinsicTop F)) hv).trans
        (WithTopology.toTopology_ofTopology (intrinsicTop F) q)⟩
    refine ⟨Set.range (intrinsicPlaqueEmb F j), fun p hpj hpW ↦ hq ?_,
      (isOpenEmbedding_intrinsicPlaqueEmb F j).isOpen_range, hqj⟩
    obtain ⟨i, hiC, hpi⟩ := mem_iUnion₂.1 hpW
    obtain ⟨d, hid⟩ := mem_iUnion.1 hiC
    have hj_next : j ∈ plaqueChain F i₀ (d + 1) :=
      mem_iUnion₂.2 ⟨i, hid, (hInter_iff i j).1 ⟨p, hpi, hpj⟩⟩
    exact mem_iUnion₂.2 ⟨j, mem_iUnion.2 ⟨d + 1, hj_next⟩, hqj⟩
  have hq₀_W₀ : q₀ ∈ W₀ :=
    mem_iUnion₂.2 ⟨i₀, mem_iUnion.2 ⟨0, mem_singleton i₀⟩, hq₀_mem⟩
  have hcc_sub : connectedComponent q₀ ⊆ W₀ :=
    isPreconnected_connectedComponent.subset_isClopen ⟨hW₀_closed, hW₀_open⟩
      ⟨q₀, mem_connectedComponent, hq₀_W₀⟩
  exact ⟨C, hC_cnt, Subset.antisymm hcc_sub hW₀_sub⟩

private instance instSigmaCompactSpaceLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    SigmaCompactSpace (LeafCarrier F x₀) := by
  obtain ⟨C, hC_cnt, hEq⟩ := connectedComponent_eq_biUnion_plaqueChain F x₀
  have : Countable C := hC_cnt.to_subtype
  have hsc_univ : IsSigmaCompact (Set.univ : Set (LeafCarrier F x₀)) := by
    have hcover : (Set.univ : Set (LeafCarrier F x₀)) =
        ⋃ i : C, (Subtype.val : LeafCarrier F x₀ → IntrinsicSpace F) ⁻¹'
          Set.range (intrinsicPlaqueEmb F i.1) := by
      ext p; constructor
      · intro _
        have hp : (p : IntrinsicSpace F) ∈
            connectedComponent (WithTopology.toTopology (intrinsicTop F) x₀) := p.2
        rw [hEq] at hp
        obtain ⟨i, hiC, hpi⟩ := mem_iUnion₂.1 hp
        exact mem_iUnion.2 ⟨⟨i, hiC⟩, hpi⟩
      · intro _; exact mem_univ p
    rw [hcover]
    refine isSigmaCompact_iUnion _ fun i : C ↦ ?_
    have hsub : Set.range (intrinsicPlaqueEmb F i.1) ⊆
        connectedComponent (WithTopology.toTopology (intrinsicTop F) x₀) := by
      rw [hEq]; intro q hq; exact mem_iUnion₂.2 ⟨i.1, i.2, hq⟩
    let liftEmb : plaqueDomOf F i.1 → LeafCarrier F x₀ :=
      fun u ↦ ⟨intrinsicPlaqueEmb F i.1 u, hsub (mem_range_self u)⟩
    have hlift_cont : Continuous liftEmb :=
      (isOpenEmbedding_intrinsicPlaqueEmb F i.1).continuous.subtype_mk _
    have hrange_eq : (Subtype.val : LeafCarrier F x₀ → IntrinsicSpace F) ⁻¹'
        Set.range (intrinsicPlaqueEmb F i.1) = Set.range liftEmb := by
      ext p; constructor
      · rintro ⟨u, hu⟩; exact ⟨u, Subtype.ext hu⟩
      · rintro ⟨u, rfl⟩; exact mem_range_self u
    rw [hrange_eq, ← image_univ]
    have : LocallyCompactSpace (plaqueDomOf F i.1) := (plaqueDomOf F i.1).2.locallyCompactSpace
    exact (isSigmaCompact_univ : IsSigmaCompact (Set.univ : Set (plaqueDomOf F i.1))).image
      hlift_cont
  exact ⟨hsc_univ⟩

private instance instSecondCountableTopologyLeafCarrier (x₀ : EuclideanSpace ℝ (Fin m)) :
    SecondCountableTopology (LeafCarrier F x₀) :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) (LeafCarrier F x₀)

private def leafCarrierIncl (x₀ : EuclideanSpace ℝ (Fin m)) (p : LeafCarrier F x₀) :
    EuclideanSpace ℝ (Fin m) :=
  WithTopology.ofTopology (p : IntrinsicSpace F)

private def leafCarrierBasepoint (x₀ : EuclideanSpace ℝ (Fin m)) : LeafCarrier F x₀ :=
  ⟨WithTopology.toTopology (intrinsicTop F) x₀, mem_connectedComponent⟩

private theorem leafCarrierIncl_basepoint (x₀ : EuclideanSpace ℝ (Fin m)) :
    leafCarrierIncl F x₀ (leafCarrierBasepoint F x₀) = x₀ :=
  WithTopology.ofTopology_toTopology (intrinsicTop F) x₀

private theorem injective_leafCarrierIncl (x₀ : EuclideanSpace ℝ (Fin m)) :
    Function.Injective (leafCarrierIncl F x₀) :=
  (WithTopology.ofTopology_injective (intrinsicTop F)).comp Subtype.val_injective

private theorem isIntegralManifold_leafCarrierIncl (x₀ : EuclideanSpace ℝ (Fin m)) :
    TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution (leafCarrierIncl F x₀) := by
  have hπ := isIntegralManifold_intrinsicProj F
  rw [TauCeti.isIntegralManifold_iff]
  refine ⟨⟨leafCarrierBasepoint F x₀⟩,
    TauCeti.isImmersion_comp_isLocalDiffeomorph
      (isLocalDiffeomorph_subtype_val (I := 𝓡 n) (U := LeafOpen F x₀)) hπ.isImmersion,
    fun p ↦ ?_⟩
  exact (TauCeti.Manifold.range_mfderiv_comp_subtype_val (U := LeafOpen F x₀) p).trans
    (hπ.range_mfderiv p.1)

private theorem range_leafCarrierIncl (x₀ : EuclideanSpace ℝ (Fin m)) :
    Set.range (leafCarrierIncl F x₀) = F.leaf x₀ := by
  let q₀ : IntrinsicSpace F := WithTopology.toTopology (intrinsicTop F) x₀
  apply Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    have hopen_leaf (y : EuclideanSpace ℝ (Fin m)) :
        IsOpen {q : IntrinsicSpace F | F.SameLeaf y (WithTopology.ofTopology q)} := by
      rw [isOpen_iff_forall_mem_open]
      intro q hq
      obtain ⟨i, u, hu⟩ := cover_plaqueMapOf F (WithTopology.ofTopology q)
      have hqi : q ∈ Set.range (intrinsicPlaqueEmb F i) :=
        ⟨u, (congrArg (WithTopology.toTopology (intrinsicTop F)) hu).trans
          (WithTopology.toTopology_ofTopology (intrinsicTop F) q)⟩
      refine ⟨Set.range (intrinsicPlaqueEmb F i), ?_,
        (isOpenEmbedding_intrinsicPlaqueEmb F i).isOpen_range, hqi⟩
      rintro _ ⟨v, rfl⟩
      have hsame := sameLeaf_flatBoxPlaque F (chooseFlatBox F i.1.1) i.2 u v
      change F.SameLeaf (plaqueMapOf F i u) (plaqueMapOf F i v) at hsame
      rw [hu] at hsame
      exact hq.trans (hsame.trans <| by
        simp [intrinsicPlaqueEmb, WithTopology.ofTopology_toTopology])
    have hclosed_leaf :
        IsClosed {q : IntrinsicSpace F | F.SameLeaf x₀ (WithTopology.ofTopology q)} := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro q hq
      refine ⟨{p' : IntrinsicSpace F |
          F.SameLeaf (WithTopology.ofTopology q) (WithTopology.ofTopology p')},
        fun p' hp' hp0 ↦ hq (hp0.trans hp'.symm), hopen_leaf _, F.sameLeaf_equivalence.refl _⟩
    rw [TauCeti.Foliation.mem_leaf]
    exact isPreconnected_connectedComponent.subset_isClopen ⟨hclosed_leaf, hopen_leaf x₀⟩
      ⟨q₀, mem_connectedComponent, by simp [q₀]⟩ p.2
  · intro y hy
    rw [TauCeti.Foliation.mem_leaf] at hy
    suffices hrel : ∀ a b : EuclideanSpace ℝ (Fin m), F.SameLeaf a b →
        WithTopology.toTopology (intrinsicTop F) b ∈
          connectedComponent (WithTopology.toTopology (intrinsicTop F) a) by
      refine ⟨⟨WithTopology.toTopology (intrinsicTop F) y, hrel x₀ y hy⟩, ?_⟩
      exact WithTopology.ofTopology_toTopology (intrinsicTop F) y
    have heqv : Equivalence fun a b : EuclideanSpace ℝ (Fin m) ↦
        WithTopology.toTopology (intrinsicTop F) b ∈
          connectedComponent (WithTopology.toTopology (intrinsicTop F) a) :=
      ⟨fun _ ↦ mem_connectedComponent,
       fun h ↦ connectedComponent_eq h ▸ mem_connectedComponent,
       fun hab hbc ↦ connectedComponent_eq hab ▸ hbc⟩
    refine F.sameLeaf_le heqv fun a b hab ↦ ?_
    obtain ⟨γ, hγ, htan, rfl, rfl⟩ := TauCeti.Foliation.joinedByTangentCurve_iff.1 hab
    have hcont_lift : ContinuousOn (WithTopology.toTopology (intrinsicTop F) ∘ γ) (Icc 0 1) := by
      intro s₀ hs₀
      obtain ⟨i, u₀, hu₀⟩ := cover_plaqueMapOf F (γ s₀)
      let B := chooseFlatBox F i.1.1
      have hγs₀_dom : γ s₀ ∈ flatBoxDomain F B := by
        rw [← hu₀]; exact flatBoxPlaque_mem_domain F B i.2 u₀
      have hdom_nhds : γ ⁻¹' flatBoxDomain F B ∈ 𝓝[Icc 0 1] s₀ :=
        (hγ.continuousOn s₀ hs₀).preimage_mem_nhdsWithin
          ((isOpen_flatBoxDomain F B).mem_nhds hγs₀_dom)
      obtain ⟨δ, hδ, hball_dom⟩ := Metric.mem_nhdsWithin_iff.1 hdom_nhds
      let a' := max (0 : ℝ) (s₀ - δ / 2)
      let b' := min (1 : ℝ) (s₀ + δ / 2)
      have hs₀_ab : s₀ ∈ Icc a' b' :=
        ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
      have hab_sub : Icc a' b' ⊆ Icc (0 : ℝ) 1 :=
        fun s hs ↦ ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
      have hab_dom : ∀ s ∈ Icc a' b', γ s ∈ flatBoxDomain F B :=
        fun s hs ↦ hball_dom ⟨?_, hab_sub hs⟩
      · have hτ_const : ∀ s ∈ Icc a' b',
            B.Wᗮ.orthogonalProjectionOnto (B.Φ (γ s) - B.Φ i.1.1) = i.2.1 := by
          have hs₀_val : B.Wᗮ.orthogonalProjectionOnto (B.Φ (γ s₀) - B.Φ i.1.1) = i.2.1 := by
            rw [← hu₀]; exact transverse_flatBoxPlaque F B i.2 u₀
          rcases eq_or_lt_of_le (hs₀_ab.1.trans hs₀_ab.2) with hEq_ab | hlt_ab
          · intro s hs
            have : s = s₀ := by linarith [hs.1, hs.2, hs₀_ab.1, hs₀_ab.2]
            rwa [this]
          · intro s hs
            have hγ_ab : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) 1 γ (Icc a' b') := hγ.mono hab_sub
            let P_orth := B.Wᗮ.orthogonalProjectionOnto
            let ψ : ℝ → B.Wᗮ := fun r ↦ P_orth (B.Φ (γ r) - B.Φ i.1.1)
            have hψ_cd : ContDiffOn ℝ 1 ψ (Icc a' b') := by
              rw [← contMDiffOn_iff_contDiffOn]
              refine P_orth.contDiff.contMDiff.comp_contMDiffOn ?_
              exact ((B.Φ.contMDiffOn.of_le (by simp)).comp hγ_ab
                fun r hr ↦ (hab_dom r hr).1).sub contMDiffOn_const
            have hψ_const := (convex_Icc a' b').is_const_of_fderivWithin_eq_zero
              (hψ_cd.differentiableOn one_ne_zero) (fun r hr ↦ ?_) hs hs₀_ab
            · exact hψ_const.trans hs₀_val
            · have hvel_mem : curveVelocityWithin (𝓡 m) γ (Icc a' b') r ∈
                  F.distribution (γ r) := by
                rw [curveVelocityWithin_subset hab_sub (uniqueDiffOn_Icc hlt_ab r hr)
                  ((hγ.mdifferentiableOn one_ne_zero) r (hab_sub hr))]
                exact htan r (hab_sub hr)
              have hΦ_src : γ r ∈ B.Φ.source := (hab_dom r hr).1
              have hvel_W : mfderiv (𝓡 m) (𝓡 m) B.Φ (γ r)
                  (curveVelocityWithin (𝓡 m) γ (Icc a' b') r) ∈ B.W := by
                rw [← B.map_distribution (γ r) hΦ_src]
                exact ⟨_, hvel_mem, rfl⟩
              have hder_Φγ : HasDerivWithinAt (B.Φ ∘ γ)
                  (mfderiv (𝓡 m) (𝓡 m) B.Φ (γ r) (curveVelocityWithin (𝓡 m) γ (Icc a' b') r))
                  (Icc a' b') r :=
                hasDerivWithinAt_comp_curve (B.Φ.mdifferentiableAt (by simp) hΦ_src)
                  (hasMFDerivWithinAt_curveVelocityWithin
                    ((hγ_ab.mdifferentiableOn one_ne_zero) r hr))
              have hder_ψ : HasDerivWithinAt ψ
                  (P_orth (mfderiv (𝓡 m) (𝓡 m) B.Φ (γ r)
                    (curveVelocityWithin (𝓡 m) γ (Icc a' b') r))) (Icc a' b') r :=
                P_orth.hasFDerivAt.comp_hasDerivWithinAt r (hder_Φγ.sub_const (B.Φ i.1.1))
              rw [B.W.orthogonalProjectionOnto_orthogonal_apply_eq_zero hvel_W] at hder_ψ
              simpa using hder_ψ.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt_ab r hr)
        let coord : ℝ → EuclideanSpace ℝ (Fin n) :=
          fun r ↦ B.L.symm (B.W.orthogonalProjectionOnto (B.Φ (γ r) - B.Φ i.1.1))
        have hcoord_cont : ContinuousWithinAt coord (Icc 0 1) s₀ :=
          (B.L.symm.toLinearIsometry.continuous.comp
            B.W.orthogonalProjectionOnto.continuous).continuousAt.comp_continuousWithinAt <|
            ((B.Φ.contMDiffOn.continuousOn.continuousAt
              (B.Φ.open_source.mem_nhds hγs₀_dom.1)).comp_continuousWithinAt
              (hγ.continuousOn s₀ hs₀)).sub continuousWithinAt_const
        have hcoord_mem {s : ℝ} (hs : s ∈ Icc a' b') :
            coord s ∈ (plaqueDomOf F i : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [show (plaqueDomOf F i : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 B.r from rfl,
            Metric.mem_ball, dist_zero_right, B.L.symm.norm_map]
          exact (hab_dom s hs).2.1
        have hplaque_eq {s : ℝ} (hs : s ∈ Icc a' b') :
            plaqueMapOf F i ⟨coord s, hcoord_mem hs⟩ = γ s := by
          change B.Φ.symm (B.Φ i.1.1 + (B.L (coord s) : EuclideanSpace ℝ (Fin m)) +
            (i.2.1 : EuclideanSpace ℝ (Fin m))) = γ s
          rw [B.L.apply_symm_apply, ← hτ_const s hs, add_assoc, flatBox_orth_decomp F B,
            add_sub_cancel]
          exact B.Φ.left_inv (hab_dom s hs).1
        have hab_nhds : Icc a' b' ∈ 𝓝[Icc 0 1] s₀ := by
          rw [mem_nhdsWithin]
          refine ⟨Ioo (s₀ - δ / 2) (s₀ + δ / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
          rintro s ⟨⟨hs1, hs2⟩, hs0, hs1'⟩
          exact ⟨max_le hs0 hs1.le, le_min hs1' hs2.le⟩
        let liftCoord : ℝ → plaqueDomOf F i := fun s ↦
          if hs : s ∈ Icc a' b' then ⟨coord s, hcoord_mem hs⟩ else u₀
        have hlift_cont : ContinuousWithinAt liftCoord (Icc 0 1) s₀ := by
          rw [ContinuousWithinAt, tendsto_subtype_rng]
          refine hcoord_cont.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hab_nhds] with s hs
            simp only [liftCoord, hs, ↓reduceDIte]
          · simp only [liftCoord, hs₀_ab, ↓reduceDIte]
        have hemb_cont := (isOpenEmbedding_intrinsicPlaqueEmb F i).continuous.continuousAt
          (x := liftCoord s₀)
        refine (hemb_cont.comp_continuousWithinAt hlift_cont).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hab_nhds] with s hs
          simp only [Function.comp_apply, liftCoord, hs, ↓reduceDIte, intrinsicPlaqueEmb,
            hplaque_eq hs]
        · simp only [Function.comp_apply, liftCoord, hs₀_ab, ↓reduceDIte, intrinsicPlaqueEmb,
            hplaque_eq hs₀_ab]
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, le_max_right (0 : ℝ) (s₀ - δ / 2)],
               by linarith [hs.2, min_le_right (1 : ℝ) (s₀ + δ / 2)]⟩
    have himg_conn : IsPreconnected
        ((WithTopology.toTopology (intrinsicTop F) ∘ γ) '' Icc 0 1) :=
      isPreconnected_Icc.image _ hcont_lift
    exact himg_conn.subset_connectedComponent
      ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩

end LeafTopology

/-! ### 3. Induced Riemannian metric, `FoliationLeaf`, weak embeddedness, and completeness -/

section FoliationLeaf

variable {m n : ℕ} (F : TauCeti.Foliation (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m)) n)
  (x₀ : EuclideanSpace ℝ (Fin m))

/-- The **canonical intrinsic leaf manifold** `FoliationLeaf F x₀` of a smooth `n`-dimensional
foliation `F` of `ℝ^m` through `x₀ ∈ ℝ^m`: the leaf `F.leaf x₀ ⊆ ℝ^m` equipped with its intrinsic
smooth `n`-manifold atlas and induced Riemannian metric and distance. -/
@[ext]
structure FoliationLeaf : Type where
  /-- Construct a point of `FoliationLeaf F x₀` from an ambient point in `F.leaf x₀`. -/
  mk ::
  /-- Underlying ambient point in `ℝ^m`. -/
  val : EuclideanSpace ℝ (Fin m)
  /-- Proof that `val` belongs to `F.leaf x₀`. -/
  property : val ∈ F.leaf x₀

/-- The canonical smooth leaf inclusion `FoliationLeaf F x₀ → ℝ^m`. -/
def foliationLeafInclusion (p : FoliationLeaf F x₀) : EuclideanSpace ℝ (Fin m) :=
  p.val

/-- Unfolding equation for `foliationLeafInclusion`. -/
theorem foliationLeafInclusion_def :
    foliationLeafInclusion F x₀ = FoliationLeaf.val := by rfl

/-- Pointwise evaluation of `foliationLeafInclusion`. -/
theorem foliationLeafInclusion_apply (p : FoliationLeaf F x₀) :
    foliationLeafInclusion F x₀ p = p.val := by rfl

/-- Every point in the image of `foliationLeafInclusion F x₀` lies on the same leaf as `x₀`. -/
@[simp]
theorem sameLeaf_foliationLeafInclusion (p : FoliationLeaf F x₀) :
    F.SameLeaf x₀ (foliationLeafInclusion F x₀ p) :=
  F.mem_leaf.mp p.property

/-- Every point in the image of `foliationLeafInclusion F x₀` belongs to `F.leaf x₀`. -/
theorem foliationLeafInclusion_mem_leaf (p : FoliationLeaf F x₀) :
    foliationLeafInclusion F x₀ p ∈ F.leaf x₀ :=
  p.property

/-- The canonical basepoint of `FoliationLeaf F x₀` mapping to `x₀`. -/
def foliationLeafBasepoint : FoliationLeaf F x₀ :=
  ⟨x₀, F.mem_leaf_self x₀⟩

/-- Unfolding equation for `foliationLeafBasepoint`. -/
theorem foliationLeafBasepoint_def :
    foliationLeafBasepoint F x₀ = ⟨x₀, F.mem_leaf_self x₀⟩ := by rfl

/-- Underlying ambient coordinate of `foliationLeafBasepoint F x₀`. -/
@[simp, grind =]
theorem foliationLeafBasepoint_val :
    (foliationLeafBasepoint F x₀).val = x₀ := by rfl

/-- `foliationLeafInclusion F x₀` maps `foliationLeafBasepoint F x₀` to `x₀`. -/
@[simp, grind =]
theorem foliationLeafInclusion_basepoint :
    foliationLeafInclusion F x₀ (foliationLeafBasepoint F x₀) = x₀ := by rfl

/-- `foliationLeafInclusion F x₀` is injective. -/
theorem foliationLeafInclusion_injective : Function.Injective (foliationLeafInclusion F x₀) :=
  fun _ _ h ↦ FoliationLeaf.ext h

/-- The image of `foliationLeafInclusion F x₀` is the leaf `F.leaf x₀` through `x₀`. -/
@[simp, grind =]
theorem range_foliationLeafInclusion : Set.range (foliationLeafInclusion F x₀) = F.leaf x₀ :=
  Set.ext fun y ↦ ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- Existence of the intrinsic smooth `n`-manifold topology and atlas on `FoliationLeaf F x₀`
making `foliationLeafInclusion F x₀` a connected, regular Hausdorff, `σ`-compact, second-countable
integral manifold of `F.distribution`. -/
theorem exists_foliationLeaf_chartedSpace :
    ∃ (t : TopologicalSpace (FoliationLeaf F x₀))
      (c : @ChartedSpace (EuclideanSpace ℝ (Fin n)) _ (FoliationLeaf F x₀) t),
      let _ := t
      let _ := c
      ConnectedSpace (FoliationLeaf F x₀) ∧
      T3Space (FoliationLeaf F x₀) ∧
      SigmaCompactSpace (FoliationLeaf F x₀) ∧
      SecondCountableTopology (FoliationLeaf F x₀) ∧
      IsManifold (𝓡 n) ∞ (FoliationLeaf F x₀) ∧
      TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution (foliationLeafInclusion F x₀) := by
  let toLeaf : LeafCarrier F x₀ → FoliationLeaf F x₀ := fun q ↦
    ⟨leafCarrierIncl F x₀ q, by rw [← range_leafCarrierIncl F x₀]; exact mem_range_self q⟩
  have hbij : Function.Bijective toLeaf := by
    refine ⟨fun q₁ q₂ h ↦ injective_leafCarrierIncl F x₀ (congrArg FoliationLeaf.val h), fun p ↦ ?_⟩
    have hp : p.val ∈ Set.range (leafCarrierIncl F x₀) := by
      rw [range_leafCarrierIncl F x₀]; exact p.property
    obtain ⟨q, hq⟩ := hp
    exact ⟨q, FoliationLeaf.ext hq⟩
  let e : LeafCarrier F x₀ ≃ FoliationLeaf F x₀ := Equiv.ofBijective toLeaf hbij
  have he_val (q : LeafCarrier F x₀) : foliationLeafInclusion F x₀ (e q) = leafCarrierIncl F x₀ q :=
    rfl
  let tL : TopologicalSpace (FoliationLeaf F x₀) := TopologicalSpace.induced e.symm inferInstance
  let _ : TopologicalSpace (FoliationLeaf F x₀) := tL
  let eh : LeafCarrier F x₀ ≃ₜ FoliationLeaf F x₀ :=
    { toEquiv := e
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact continuous_id.congr fun q ↦ (e.symm_apply_apply q).symm
      continuous_invFun := continuous_induced_dom }
  let φ : Unit → LeafCarrier F x₀ → FoliationLeaf F x₀ := fun _ ↦ eh
  have hφ : ∀ u : Unit, IsOpenEmbedding (φ u) := fun _ ↦ eh.isOpenEmbedding
  have hcover : ∀ p : FoliationLeaf F x₀, ∃ (u : Unit) (q : LeafCarrier F x₀), φ u q = p :=
    fun p ↦ ⟨(), eh.symm p, eh.apply_symm_apply p⟩
  have hdeck : ∀ (j k : Unit) (q₁ : LeafCarrier F x₀) (q₂ : LeafCarrier F x₀),
      φ j q₁ = φ k q₂ → ∃ T : LeafCarrier F x₀ → LeafCarrier F x₀,
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ T q₁ ∧ φ k ∘ T =ᶠ[𝓝 q₁] φ j :=
    fun _ _ _ _ _ ↦ ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
  let cL : ChartedSpace (EuclideanSpace ℝ (Fin n)) (FoliationLeaf F x₀) :=
    TauCeti.chartedSpaceOfIsOpenEmbedding hφ hcover
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (FoliationLeaf F x₀) := cL
  have hMan : IsManifold (𝓡 n) ∞ (FoliationLeaf F x₀) :=
    TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck
  have hConn : ConnectedSpace (FoliationLeaf F x₀) := by
    have h_univ : IsConnected (Set.univ : Set (FoliationLeaf F x₀)) := by
      rw [← eh.surjective.range_eq, ← image_univ]
      exact isConnected_univ.image _ eh.continuous.continuousOn
    exact { isPreconnected_univ := h_univ.isPreconnected,
            toNonempty := ⟨foliationLeafBasepoint F x₀⟩ }
  have hT2 : T2Space (FoliationLeaf F x₀) :=
    T2Space.of_injective_continuous eh.symm.injective eh.symm.continuous
  have hLocComp : LocallyCompactSpace (FoliationLeaf F x₀) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) (FoliationLeaf F x₀)
  have hT3 : T3Space (FoliationLeaf F x₀) := inferInstance
  have hSigma : SigmaCompactSpace (FoliationLeaf F x₀) := by
    have hsc : IsSigmaCompact (Set.univ : Set (FoliationLeaf F x₀)) := by
      rw [← eh.surjective.range_eq, ← image_univ]
      exact (isSigmaCompact_univ : IsSigmaCompact (Set.univ : Set (LeafCarrier F x₀))).image
        eh.continuous
    exact ⟨hsc⟩
  have hSec : SecondCountableTopology (FoliationLeaf F x₀) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) (FoliationLeaf F x₀)
  have heh_cmd : ContMDiff (𝓡 n) (𝓡 n) ∞ eh :=
    TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck ()
  have heh_symm_cmd : ContMDiff (𝓡 n) (𝓡 n) ∞ eh.symm := by
    have : Nonempty (LeafCarrier F x₀) := ⟨leafCarrierBasepoint F x₀⟩
    have hon := TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck ()
    rw [show Set.range (φ ()) = Set.univ from eh.surjective.range_eq, contMDiffOn_univ] at hon
    refine hon.congr fun p ↦ ?_
    apply eh.injective
    have hr := (hφ ()).toOpenPartialHomeomorph_right_inv _ (x := p)
      ⟨eh.symm p, eh.apply_symm_apply p⟩
    simpa only [φ, eh.apply_symm_apply] using hr.symm
  let de : LeafCarrier F x₀ ≃ₘ⟮𝓡 n, 𝓡 n⟯ FoliationLeaf F x₀ :=
    { toEquiv := e
      contMDiff_toFun := heh_cmd
      contMDiff_invFun := heh_symm_cmd }
  have hint_carrier := isIntegralManifold_leafCarrierIncl F x₀
  have hcomp_incl : foliationLeafInclusion F x₀ = leafCarrierIncl F x₀ ∘ de.symm :=
    funext fun p ↦ ((he_val (de.symm p)).symm.trans (congrArg (foliationLeafInclusion F x₀)
      (de.apply_symm_apply p))).symm
  have hInt : TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution
      (foliationLeafInclusion F x₀) := by
    rw [TauCeti.isIntegralManifold_iff, hcomp_incl]
    refine ⟨⟨foliationLeafBasepoint F x₀⟩,
      TauCeti.isImmersion_comp_isLocalDiffeomorph de.symm.isLocalDiffeomorph
        hint_carrier.isImmersion, fun p ↦ ?_⟩
    have hbij_d := (de.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp) (x := p)).bijective
    rw [mfderiv_comp p (hint_carrier.contMDiff.mdifferentiableAt (by simp))
      (de.symm.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hbij_d.2)]
    exact hint_carrier.range_mfderiv (de.symm p)
  exact ⟨tL, cL, hConn, hT3, hSigma, hSec, hMan, hInt⟩

/-- Intrinsic leaf manifold topology on `FoliationLeaf F x₀`. -/
@[reducible]
instance instTopologicalSpaceFoliationLeaf : TopologicalSpace (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose

/-- `FoliationLeaf F x₀` is charted on `ℝ^n` via its intrinsic plaque atlas. -/
instance instChartedSpaceFoliationLeaf :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose

/-- `FoliationLeaf F x₀` is a smooth (`C^∞`) `n`-manifold. -/
instance instIsManifoldFoliationLeaf : IsManifold (𝓡 n) ∞ (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose_spec.2.2.2.2.1

/-- `FoliationLeaf F x₀` is connected. -/
instance instConnectedSpaceFoliationLeaf : ConnectedSpace (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose_spec.1

/-- `FoliationLeaf F x₀` is a regular Hausdorff (`T₃`) space. -/
instance instT3SpaceFoliationLeaf : T3Space (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose_spec.2.1

/-- `FoliationLeaf F x₀` is `σ`-compact. -/
instance instSigmaCompactSpaceFoliationLeaf : SigmaCompactSpace (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose_spec.2.2.1

/-- `FoliationLeaf F x₀` is second-countable. -/
instance instSecondCountableTopologyFoliationLeaf :
    SecondCountableTopology (FoliationLeaf F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose_spec.2.2.2.1

/-- `foliationLeafInclusion F x₀` is an integral manifold of `F.distribution` of class `C^∞`. -/
theorem isIntegralManifold_foliationLeafInclusion :
    TauCeti.IsIntegralManifold (𝓡 n) (⊤ : ℕ∞) F.distribution (foliationLeafInclusion F x₀) :=
  (exists_foliationLeaf_chartedSpace F x₀).choose_spec.choose_spec.2.2.2.2.2

/-- Smooth Riemannian metric on `FoliationLeaf F x₀` pulled back from `ℝ^m`. -/
def foliationLeafInducedMetric :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : FoliationLeaf F x₀ ↦ TangentSpace (𝓡 n) p) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (foliationLeafInclusion F x₀)
    (isIntegralManifold_foliationLeafInclusion F x₀).contMDiff fun p _ _ hvw ↦
      (isIntegralManifold_foliationLeafInclusion F x₀).isImmersion.mfderiv_injective (by simp) p hvw

/-- Pointwise inner product of `foliationLeafInducedMetric F x₀` on tangent vectors. -/
@[simp, grind =]
theorem foliationLeafInducedMetric_inner (p : FoliationLeaf F x₀)
    (v w : TangentSpace (𝓡 n) p) :
    (foliationLeafInducedMetric F x₀).inner p v w =
      inner ℝ (mfderiv (𝓡 n) (𝓡 m) (foliationLeafInclusion F x₀) p v)
        (mfderiv (𝓡 n) (𝓡 m) (foliationLeafInclusion F x₀) p w) := by
  rw [PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv]
  exact TauCeti.inducedRiemannianMetric_inner (n := ∞) (foliationLeafInclusion F x₀)
    (isIntegralManifold_foliationLeafInclusion F x₀).contMDiff
    (fun q _ _ hvw ↦ (isIntegralManifold_foliationLeafInclusion F x₀).isImmersion.mfderiv_injective
      (by simp) q hvw) p v w

/-- Induced `RiemannianBundle` structure on the tangent bundle of `FoliationLeaf F x₀`. -/
instance instRiemannianBundleFoliationLeaf :
    RiemannianBundle (fun p : FoliationLeaf F x₀ ↦ TangentSpace (𝓡 n) p) :=
  ⟨(foliationLeafInducedMetric F x₀).toRiemannianMetric⟩

/-- The induced Riemannian metric on `FoliationLeaf F x₀` is smooth (`C^∞`). -/
instance instIsContMDiffRiemannianBundleFoliationLeaf :
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun p : FoliationLeaf F x₀ ↦ TangentSpace (𝓡 n) p) :=
  Bundle.instIsContMDiffRiemannianBundle (foliationLeafInducedMetric F x₀)

/-- The induced Riemannian metric on `FoliationLeaf F x₀` is continuous. -/
instance instIsContinuousRiemannianBundleFoliationLeaf :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun p : FoliationLeaf F x₀ ↦ TangentSpace (𝓡 n) p) :=
  Bundle.instIsContinuousRiemannianBundle
    (foliationLeafInducedMetric F x₀).toContinuousRiemannianMetric

/-- The intrinsic Riemannian distance on `FoliationLeaf F x₀` pulled back from `ℝ^m`; its induced
topology is definitionally equal to `instTopologicalSpaceFoliationLeaf`. -/
@[reducible]
instance instMetricSpaceFoliationLeaf : MetricSpace (FoliationLeaf F x₀) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) (FoliationLeaf F x₀)

/-- `FoliationLeaf F x₀` carries its Borel measurable-space structure. -/
instance instMeasurableSpaceFoliationLeaf : MeasurableSpace (FoliationLeaf F x₀) :=
  borel (FoliationLeaf F x₀)

/-- `FoliationLeaf F x₀` is a `BorelSpace`. -/
instance instBorelSpaceFoliationLeaf : BorelSpace (FoliationLeaf F x₀) := ⟨rfl⟩

/-- The metric-space distance on `FoliationLeaf F x₀` equals the Riemannian path distance. -/
instance instIsRiemannianManifoldFoliationLeaf : IsRiemannianManifold (𝓡 n) (FoliationLeaf F x₀) :=
  ⟨fun _ _ ↦ rfl⟩

/-- The tangent image of `foliationLeafInclusion F x₀` at every `p` equals
`F.distribution (foliationLeafInclusion F x₀ p)`. -/
theorem range_mfderiv_foliationLeafInclusion (p : FoliationLeaf F x₀) :
    LinearMap.range (mfderiv (𝓡 n) (𝓡 m) (foliationLeafInclusion F x₀) p).toLinearMap =
      F.distribution (foliationLeafInclusion F x₀ p) :=
  (isIntegralManifold_foliationLeafInclusion F x₀).range_mfderiv p

/-- Every tangent vector pushed forward by `foliationLeafInclusion F x₀` lies in
`F.distribution`. -/
theorem mfderiv_foliationLeafInclusion_mem_distribution (p : FoliationLeaf F x₀)
    (v : TangentSpace (𝓡 n) p) :
    mfderiv (𝓡 n) (𝓡 m) (foliationLeafInclusion F x₀) p v ∈
      F.distribution (foliationLeafInclusion F x₀ p) := by
  rw [← range_mfderiv_foliationLeafInclusion F x₀ p]
  exact ⟨v, rfl⟩

/-- `foliationLeafInclusion F x₀` is a `C^∞` Riemannian isometric immersion into `ℝ^m`. -/
theorem isIsometricImmersion_foliationLeafInclusion :
    IsIsometricImmersion (𝓡 n) (𝓡 m) ∞ (foliationLeafInclusion F x₀) := by
  rw [PaperLib.Geometry.Riemannian.isIsometricImmersion_iff]
  refine ⟨(isIntegralManifold_foliationLeafInclusion F x₀).isImmersion, fun p v w ↦ ?_⟩
  rw [PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv]
  exact (TauCeti.inducedRiemannianMetric_inner (n := ∞) (foliationLeafInclusion F x₀)
    (isIntegralManifold_foliationLeafInclusion F x₀).contMDiff
    (fun q _ _ hvw ↦ (isIntegralManifold_foliationLeafInclusion F x₀).isImmersion.mfderiv_injective
      (by simp) q hvw) p v w).symm

/-- **Weak embeddedness (continuous lift)**: every continuous map `g : P → ℝ^m` from a locally
connected topological space `P` with `Set.range g ⊆ F.leaf x₀` factors uniquely as a continuous map
through `foliationLeafInclusion F x₀`. -/
theorem foliationLeaf_continuous_lift {P : Type*} [TopologicalSpace P] [LocallyConnectedSpace P]
    {g : P → EuclideanSpace ℝ (Fin m)} (hg : Continuous g) (hr : Set.range g ⊆ F.leaf x₀) :
    ∃ h : P → FoliationLeaf F x₀, Continuous h ∧ foliationLeafInclusion F x₀ ∘ h = g := by
  classical
  have hr' : Set.range g ⊆ Set.range (foliationLeafInclusion F x₀) := by
    rwa [range_foliationLeafInclusion]
  choose h hpoint using fun p : P ↦ hr' (mem_range_self p)
  have hcomp : foliationLeafInclusion F x₀ ∘ h = g := funext hpoint
  have hcont : Continuous h :=
    (isIntegralManifold_foliationLeafInclusion F x₀).continuous_of_comp_eq le_top
      (foliationLeafInclusion_injective F x₀) (r := ∞) (by simp) F.isInvolutiveDistribution
      F.isContMDiffDistribution hg hcomp
  exact ⟨h, hcont, hcomp⟩

/-- **Weak embeddedness (`C^∞` lift)**: every smooth map `g : P → ℝ^m` from a charted manifold `P`
with `Set.range g ⊆ F.leaf x₀` factors as a smooth map through `foliationLeafInclusion F x₀`. -/
theorem foliationLeaf_contMDiff_lift {V A P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace A] {K : ModelWithCorners ℝ V A} [TopologicalSpace P] [ChartedSpace A P]
    {g : P → EuclideanSpace ℝ (Fin m)} (hg : ContMDiff K (𝓡 m) ∞ g)
    (hr : Set.range g ⊆ F.leaf x₀) :
    ∃ h : P → FoliationLeaf F x₀, ContMDiff K (𝓡 n) ∞ h ∧ foliationLeafInclusion F x₀ ∘ h = g := by
  have hr' : Set.range g ⊆ Set.range (foliationLeafInclusion F x₀) := by
    rwa [range_foliationLeafInclusion]
  exact (isIntegralManifold_foliationLeafInclusion F x₀).exists_contMDiff_factor le_top
    (foliationLeafInclusion_injective F x₀) (r := ∞) (by simp) F.isInvolutiveDistribution
    F.isContMDiffDistribution le_rfl hg hr'

private theorem not_bddAbove_geodesicInterval_foliationLeaf (p : FoliationLeaf F x₀)
    (v : TangentSpace (𝓡 n) p) :
    ¬ BddAbove (geodesicInterval (𝓡 n) (FoliationLeaf F x₀) p v) := by
  intro hbdd
  let M := FoliationLeaf F x₀
  let ι := foliationLeafInclusion F x₀
  let J := geodesicInterval (𝓡 n) M p v
  let γ := maximalGeodesic (𝓡 n) M p v
  have h0 : (0 : ℝ) ∈ J := zero_mem_geodesicInterval
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0⟩ hbdd
  set b := sSup J
  obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_geodesicInterval_of_isLUB hlub
  have hι_iso := isIsometricImmersion_foliationLeafInclusion F x₀
  have hlip_γ : LipschitzOnWith ‖v‖₊ γ J := lipschitzOnWith_maximalGeodesic
  have hlip_ι : LipschitzWith 1 ι := fun q₁ q₂ ↦ by
    simpa [IsRiemannianManifold.out (I := 𝓡 n) q₁ q₂] using
      hι_iso.edist_le_riemannianEDist (by simp) q₁ q₂
  have hlip_comp : LipschitzOnWith ‖v‖₊ (ι ∘ γ) J := by
    simpa only [one_mul] using hlip_ι.comp_lipschitzOnWith hlip_γ
  have hIco_sub : Ico (0 : ℝ) b ⊆ J :=
    (Ico_subset_Ioo_left ha).trans hsub
  have hcauchy : Cauchy (Filter.map (ι ∘ γ) (𝓝[<] b)) := by
    have : (𝓝[<] b).NeBot := nhdsLT_neBot b
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ := ε / (‖v‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let U : Set ℝ := Ioo (max 0 (b - δ / 2)) b
    have hU_mem : U ∈ 𝓝[<] b := Ioo_mem_nhdsLT (max_lt hb0 (by linarith))
    have hU_sub : U ⊆ J := fun t ht ↦ hIco_sub ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
    refine ⟨(ι ∘ γ) '' U, Filter.image_mem_map hU_mem, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hst : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hs1 : b - δ / 2 < s := (le_max_right _ _).trans_lt hs.1
      have ht1 : b - δ / 2 < t := (le_max_right _ _).trans_lt ht.1
      have hs2 : s < b := hs.2
      have ht2 : t < b := ht.2
      exact ⟨by linarith, by linarith⟩
    calc dist ((ι ∘ γ) s) ((ι ∘ γ) t)
        ≤ ‖v‖ * dist s t := hlip_comp.dist_le_mul s (hU_sub hs) t (hU_sub ht)
      _ ≤ (‖v‖ + 1) * dist s t := by nlinarith [dist_nonneg (x := s) (y := t)]
      _ < (‖v‖ + 1) * δ := mul_lt_mul_of_pos_left hst (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨y_inf, hy_inf⟩ := cauchy_map_iff_exists_tendsto.1 hcauchy
  have hy_leaf : y_inf ∈ F.leaf x₀ := by
    let B := chooseFlatBox F y_inf
    have hev_dom : ∀ᶠ t in 𝓝[<] b, (ι ∘ γ) t ∈ flatBoxDomain F B :=
      hy_inf.eventually ((isOpen_flatBoxDomain F B).mem_nhds (self_mem_flatBoxDomain F B))
    obtain ⟨V_nhds, hV_open, hb_V, hV_sub⟩ := mem_nhdsWithin.1
      (Filter.inter_mem hev_dom (Ioo_mem_nhdsLT hb0))
    obtain ⟨δ, hδ, hball_V⟩ := Metric.isOpen_iff.1 hV_open b hb_V
    let t₂ : ℝ := max (b - δ / 2) (b / 2)
    have ht₂_lt : t₂ < b := max_lt (by linarith) (by linarith)
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (half_pos hb0) (le_max_right _ _)
    have hIco_dom : ∀ t ∈ Ico t₂ b, (ι ∘ γ) t ∈ flatBoxDomain F B := fun t ht ↦ by
      refine (hV_sub ⟨hball_V ?_, ht.2⟩).1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ht1 : b - δ / 2 ≤ t := (le_max_left _ _).trans ht.1
      have ht2 : t < b := ht.2
      exact ⟨by linarith, by linarith⟩
    let P_orth := B.Wᗮ.orthogonalProjectionOnto
    have hτ_eq : ∀ t ∈ Ioo t₂ b,
        P_orth (B.Φ ((ι ∘ γ) t) - B.Φ y_inf) = P_orth (B.Φ ((ι ∘ γ) t₂) - B.Φ y_inf) := by
      intro t ht
      have hgeo := (isGeodesicCurveOnFrom_maximalGeodesic
        (I := 𝓡 n) (M := M) p v).isGeodesicCurveOn.contMDiffOn
      have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc t₂ t) :=
        (hgeo.mono ((Icc_subset_Ico_right ht.2).trans <|
          (Ico_subset_Ico_left ht₂_pos.le).trans hIco_sub)).of_le (by norm_num)
      have hιγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) 1 (ι ∘ γ) (Icc t₂ t) :=
        (hι_iso.contMDiff.of_le (by simp)).comp_contMDiffOn hγ_cmd
      let ψ : ℝ → B.Wᗮ := fun s ↦ P_orth (B.Φ ((ι ∘ γ) s) - B.Φ y_inf)
      have hsub_dom : ∀ s ∈ Icc t₂ t, (ι ∘ γ) s ∈ flatBoxDomain F B := fun s hs ↦
        hIco_dom s ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hψ_cd : ContDiffOn ℝ 1 ψ (Icc t₂ t) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact P_orth.contDiff.contMDiff.comp_contMDiffOn
          (((B.Φ.contMDiffOn.of_le (by simp)).comp hιγ_cmd fun s hs ↦ (hsub_dom s hs).1).sub
            contMDiffOn_const)
      exact (convex_Icc t₂ t).is_const_of_fderivWithin_eq_zero
        (hψ_cd.differentiableOn one_ne_zero) (fun s hs ↦ by
          have hvel_mem : curveVelocityWithin (𝓡 m) (ι ∘ γ) (Icc t₂ t) s ∈
              F.distribution ((ι ∘ γ) s) := by
            rw [curveVelocityWithin_map (hι_iso.mdifferentiableAt (by simp) (γ s))
              (uniqueDiffOn_Icc ht.1 s hs) ((hγ_cmd.mdifferentiableOn one_ne_zero) s hs)]
            exact mfderiv_foliationLeafInclusion_mem_distribution F x₀ (γ s) _
          have hΦ_src : (ι ∘ γ) s ∈ B.Φ.source := (hsub_dom s hs).1
          have hvel_W : mfderiv (𝓡 m) (𝓡 m) B.Φ ((ι ∘ γ) s)
              (curveVelocityWithin (𝓡 m) (ι ∘ γ) (Icc t₂ t) s) ∈ B.W := by
            rw [← B.map_distribution _ hΦ_src]
            exact ⟨_, hvel_mem, rfl⟩
          have hder_Φ : HasDerivWithinAt (B.Φ ∘ (ι ∘ γ))
              (mfderiv (𝓡 m) (𝓡 m) B.Φ ((ι ∘ γ) s)
                (curveVelocityWithin (𝓡 m) (ι ∘ γ) (Icc t₂ t) s)) (Icc t₂ t) s :=
            hasDerivWithinAt_comp_curve (B.Φ.mdifferentiableAt (by simp) hΦ_src)
              (hasMFDerivWithinAt_curveVelocityWithin
                ((hιγ_cmd.mdifferentiableOn one_ne_zero) s hs))
          have hder_ψ : HasDerivWithinAt ψ
              (P_orth (mfderiv (𝓡 m) (𝓡 m) B.Φ ((ι ∘ γ) s)
                (curveVelocityWithin (𝓡 m) (ι ∘ γ) (Icc t₂ t) s))) (Icc t₂ t) s :=
            P_orth.hasFDerivAt.comp_hasDerivWithinAt s (hder_Φ.sub_const (B.Φ y_inf))
          rw [B.W.orthogonalProjectionOnto_orthogonal_apply_eq_zero hvel_W] at hder_ψ
          simpa using hder_ψ.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht.1 s hs))
        (right_mem_Icc.2 ht.1.le) (left_mem_Icc.2 ht.1.le)
    have hlim1 : Tendsto (fun t ↦ P_orth (B.Φ ((ι ∘ γ) t) - B.Φ y_inf)) (𝓝[<] b) (𝓝 0) := by
      have hcont_at : ContinuousAt (fun y ↦ P_orth (B.Φ y - B.Φ y_inf)) y_inf :=
        P_orth.continuous.continuousAt.comp
          ((B.Φ.contMDiffOn.continuousOn.continuousAt
            (B.Φ.open_source.mem_nhds B.mem_source)).sub continuousAt_const)
      have h0 : P_orth (B.Φ y_inf - B.Φ y_inf) = 0 := by simp
      exact h0 ▸ (hcont_at.tendsto.comp hy_inf)
    have hlim2 : Tendsto (fun t ↦ P_orth (B.Φ ((ι ∘ γ) t) - B.Φ y_inf)) (𝓝[<] b)
        (𝓝 (P_orth (B.Φ ((ι ∘ γ) t₂) - B.Φ y_inf))) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT ht₂_lt] with t ht using (hτ_eq t ht).symm
    have : (𝓝[<] b).NeBot := nhdsLT_neBot b
    have hτ_zero : P_orth (B.Φ ((ι ∘ γ) t₂) - B.Φ y_inf) = 0 :=
      tendsto_nhds_unique hlim2 hlim1
    obtain ⟨t_p, u_p, hpu⟩ :=
      exists_flatBoxPlaque_of_mem_domain F B (hIco_dom t₂ ⟨le_rfl, ht₂_lt⟩)
    have ht_p_eq : t_p = ⟨0, Metric.mem_ball_self B.r_pos⟩ := by
      apply Subtype.ext
      have htr := transverse_flatBoxPlaque F B t_p u_p
      rw [hpu] at htr
      exact htr.symm.trans hτ_zero
    have hy_plaque : flatBoxPlaque F B t_p (flatBoxPlaqueCenter F B) = y_inf := by
      rw [ht_p_eq]
      change B.Φ.symm (B.Φ y_inf + (B.L 0 : EuclideanSpace ℝ (Fin m)) + 0) = y_inf
      simp [B.Φ.left_inv B.mem_source]
    have hsame : F.SameLeaf ((ι ∘ γ) t₂) y_inf := by
      have h := sameLeaf_flatBoxPlaque F B t_p u_p (flatBoxPlaqueCenter F B)
      rwa [hpu, hy_plaque] at h
    have hγt₂_leaf : (ι ∘ γ) t₂ ∈ F.leaf x₀ := (γ t₂).property
    rw [TauCeti.Foliation.mem_leaf] at hγt₂_leaf ⊢
    exact hγt₂_leaf.trans hsame
  let gBar : Icc (0 : ℝ) b → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ if (s : ℝ) < b then (ι ∘ γ) s.1 else y_inf
  have hgBar_cont : Continuous gBar := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases lt_or_eq_of_le s.2.2 with hlt | hEq
    · have hgeo_cont := (isGeodesicCurveOnFrom_maximalGeodesic
        (I := 𝓡 n) (M := M) p v).isGeodesicCurveOn.contMDiffOn.continuousOn
      have hγ_at : ContinuousAt (ι ∘ γ) s.1 :=
        hι_iso.contMDiff.continuous.continuousAt.comp <|
          hgeo_cont.continuousAt (isOpen_geodesicInterval.mem_nhds (hIco_sub ⟨s.2.1, hlt⟩))
      refine (hγ_at.comp continuous_subtype_val.continuousAt).congr ?_
      filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hlt] with q hq
      have hq' : (q : ℝ) < b := hq
      simp only [Function.comp_apply, gBar, hq', ↓reduceIte]
    · rw [ContinuousAt]
      have hgBar_b : gBar s = y_inf := by simp [gBar, hEq]
      rw [hgBar_b]
      intro V hV
      rw [Filter.mem_map]
      obtain ⟨W, hW_open, hb_W, hW_sub⟩ := mem_nhdsWithin.1 (hy_inf hV)
      have hs_W : (s : ℝ) ∈ W := hEq.symm ▸ hb_W
      filter_upwards [(hW_open.preimage continuous_subtype_val).mem_nhds hs_W] with q hq
      rcases lt_or_eq_of_le q.2.2 with hq_lt | hq_eq
      · simp only [mem_preimage, gBar, hq_lt, ↓reduceIte]
        exact hW_sub ⟨hq, hq_lt⟩
      · have hnot : ¬ (q : ℝ) < b := by linarith
        simp only [mem_preimage, gBar, hnot, ↓reduceIte]
        exact mem_of_mem_nhds hV
  have hgBar_range : Set.range gBar ⊆ F.leaf x₀ := by
    rintro _ ⟨s, rfl⟩
    dsimp only [gBar]
    split_ifs with hs
    · exact (γ s.1).property
    · exact hy_leaf
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) b) :=
    (convex_Icc (0 : ℝ) b).locallyPathConnectedSpace
  obtain ⟨γBar, hγBar_cont, hγBar_comp⟩ := foliationLeaf_continuous_lift F x₀ hgBar_cont hgBar_range
  have hK : IsCompact (Set.range γBar) := isCompact_range hγBar_cont
  have hmem_K : ∀ t ∈ Ioo (0 : ℝ) b, γ t ∈ Set.range γBar := fun t ht ↦ by
    let s : Icc (0 : ℝ) b := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
    refine ⟨s, foliationLeafInclusion_injective F x₀ ?_⟩
    have hc := congrFun hγBar_comp s
    simpa only [Function.comp_apply, gBar, s, ht.2, ↓reduceIte] using hc
  have hescape := eventually_notMem_nhdsLT_maximalGeodesic hlub hK
  obtain ⟨t, ht_not, ht_Ioo⟩ := (hescape.and (Ioo_mem_nhdsLT hb0)).exists
  exact ht_not (hmem_K t ht_Ioo)

/-- **Geodesic and metric completeness of `FoliationLeaf F x₀`**: every leaf of a smooth foliation
of `ℝ^m` is complete with respect to its induced Riemannian distance. -/
instance instCompleteSpaceFoliationLeaf : CompleteSpace (FoliationLeaf F x₀) := by
  rw [completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓡 n) (foliationLeafBasepoint F x₀),
    ← expDomain_eq_univ_iff]
  apply eq_univ_of_forall
  intro v
  rw [mem_expDomain_iff]
  have h0 : (0 : ℝ) ∈ geodesicInterval (𝓡 n) (FoliationLeaf F x₀) (foliationLeafBasepoint F x₀) v :=
    zero_mem_geodesicInterval
  have hup := not_bddAbove_geodesicInterval_foliationLeaf F x₀ (foliationLeafBasepoint F x₀) v
  have hlow : ¬ BddBelow
      (geodesicInterval (𝓡 n) (FoliationLeaf F x₀) (foliationLeafBasepoint F x₀) v) := by
    rintro ⟨A, hA⟩
    refine not_bddAbove_geodesicInterval_foliationLeaf F x₀ (foliationLeafBasepoint F x₀) (-v)
      ⟨-A, fun t ht ↦ ?_⟩
    rw [show -v = (-1 : ℝ) • v by simp, mem_geodesicInterval_smul_iff (by norm_num)] at ht
    linarith [hA ht]
  have hinterval :
      geodesicInterval (𝓡 n) (FoliationLeaf F x₀) (foliationLeafBasepoint F x₀) v = univ := by
    rw [← maximalIntegralCurveInterval_geodesicSpray] at h0 hup hlow ⊢
    exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hup hlow
  rw [hinterval]
  exact mem_univ 1

/-- **Complete Leaf Isometric Immersion Packaging Theorem**: for every smooth `n`-dimensional
foliation `F` of `ℝ^m`, every regularity `r ≤ ∞`, and every point `x ∈ ℝ^m`, there exists a
complete, connected, second-countable, `σ`-compact, smooth `n`-dimensional Riemannian manifold `L`
and an injective `C^r` isometric immersion `ι : L → ℝ^m` with `Set.range ι = F.leaf x`, tangent
image inside `F.distribution`, and `ι p = x`. -/
theorem exists_complete_leaf_isIsometricImmersion {r : ℕ∞ω} (hr : r ≤ ∞)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ (L : Type) (_ : MetricSpace L) (_ : CompleteSpace L) (_ : ConnectedSpace L)
      (_ : SecondCountableTopology L) (_ : SigmaCompactSpace L)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L) (_ : IsManifold (𝓡 n) ∞ L)
      (_ : RiemannianBundle (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun p : L ↦ TangentSpace (𝓡 n) p))
      (_ : IsRiemannianManifold (𝓡 n) L) (_ : MeasurableSpace L) (_ : BorelSpace L)
      (ι : L → EuclideanSpace ℝ (Fin m)) (p : L),
      Function.Injective ι ∧ Set.range ι = F.leaf x ∧
      PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) (𝓡 m) r ι ∧
      (∀ q v, mfderiv (𝓡 n) (𝓡 m) ι q v ∈ F.distribution (ι q)) ∧ ι p = x :=
  ⟨FoliationLeaf F x, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, foliationLeafInclusion F x, foliationLeafBasepoint F x,
    foliationLeafInclusion_injective F x, range_foliationLeafInclusion F x,
    (isIsometricImmersion_foliationLeafInclusion F x).of_le hr,
    mfderiv_foliationLeafInclusion_mem_distribution F x, foliationLeafInclusion_basepoint F x⟩

end FoliationLeaf

/-! ### 4. Affine-subspace foliation base-case witness -/

section SubmoduleBaseCase

/-- **Base-case witness**: for the smooth foliation `TauCeti.Foliation.ofSubmodule S (by simp)` of
`ℝ^m` by affine translates of a linear subspace `S ≤ ℝ^m`, the canonical intrinsic leaf inclusion
`foliationLeafInclusion` through any `x₀ ∈ ℝ^m` is a global `C^∞` Riemannian isometric embedding. -/
theorem isIsometricEmbedding_foliationLeafInclusion_ofSubmodule {m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (x₀ : EuclideanSpace ℝ (Fin m)) :
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 (Module.finrank ℝ S)) (𝓡 m) ∞
      (foliationLeafInclusion
        (TauCeti.Foliation.ofSubmodule S (by simp : (1 : ℕ∞ω) ≤ ∞)) x₀) := by
  let F := TauCeti.Foliation.ofSubmodule S (by simp : (1 : ℕ∞ω) ≤ ∞)
  let ι := foliationLeafInclusion F x₀
  have hι_iso : IsIsometricImmersion (𝓡 (Module.finrank ℝ S)) (𝓡 m) ∞ ι :=
    isIsometricImmersion_foliationLeafInclusion F x₀
  rw [PaperLib.Geometry.Riemannian.isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding]
  refine ⟨hι_iso, ?_⟩
  let g : S → EuclideanSpace ℝ (Fin m) := fun w ↦ x₀ + (w : EuclideanSpace ℝ (Fin m))
  have hg_cont : Continuous g := continuous_const.add continuous_subtype_val
  have hg_range : Set.range g ⊆ F.leaf x₀ := by
    rintro _ ⟨w, rfl⟩
    rw [TauCeti.Foliation.leaf_ofSubmodule]
    simp [g]
  have : LocallyPathConnectedSpace S := (𝓘(ℝ, S)).locallyPathConnectedSpace_of_chartedSpace S
  obtain ⟨h, hh_cont, hh_comp⟩ := foliationLeaf_continuous_lift F x₀ hg_cont hg_range
  let ret : EuclideanSpace ℝ (Fin m) → FoliationLeaf F x₀ :=
    fun y ↦ h (S.orthogonalProjectionOnto (y - x₀))
  have hret_cont : Continuous ret :=
    hh_cont.comp (S.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const))
  have hleft : Function.LeftInverse ret ι := fun p ↦ by
    apply foliationLeafInclusion_injective F x₀
    have hp_mem : ι p - x₀ ∈ S := by
      have hp_range : ι p ∈ F.leaf x₀ := p.property
      rwa [TauCeti.Foliation.leaf_ofSubmodule] at hp_range
    have hc := congrFun hh_comp ⟨ι p - x₀, hp_mem⟩
    have hproj : S.orthogonalProjectionOnto (ι p - x₀) = ⟨ι p - x₀, hp_mem⟩ :=
      S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ι p - x₀, hp_mem⟩
    change ι (h (S.orthogonalProjectionOnto (ι p - x₀))) = ι p
    rw [hproj]
    simpa [Function.comp_apply, g] using hc
  exact hleft.isEmbedding hret_cont hι_iso.contMDiff.continuous

end SubmoduleBaseCase

end TauCeti.Manifold

end
