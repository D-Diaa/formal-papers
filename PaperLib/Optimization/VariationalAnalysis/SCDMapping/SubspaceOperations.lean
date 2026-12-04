/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.SCDMapping.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Subspace Projection, Symplectic Transpose, and Pushforward Operations for SubspacePlane

Operations extending `PaperLib.Optimization.VariationalAnalysis.SCDMapping.Basic` with
orthogonal-projection formulas on `SubspacePlane`, Grassmannian sequence convergence,
symplectic projection bounds, pushforward linear equivalences `mapProdLinearEquiv`,
`L²`-product continuous linear equivalence lifts `liftProdCLE`, Hilbert-space symplectic
transpose equivalences `symplecticTransposeEquiv` over `RCLike 𝕜`, dimension congruences
`finCongrSubspaceEquiv`, and Fréchet difference-quotient limits `tendsto_slope_of_hasFDerivAt`.

## Main declarations
- `VariationalAnalysis.starProjection_orthogonal_toEuclideanL2_apply`
- `VariationalAnalysis.continuous_infDist_toEuclideanL2`
- `VariationalAnalysis.exists_seq_mem_of_tendsto`, `VariationalAnalysis.mem_of_tendsto_of_mem`
- `VariationalAnalysis.infDist_toEuclideanL2_le_iff_forall_adjointSubspace`
- `VariationalAnalysis.mapProdLinearEquiv`, `VariationalAnalysis.tendsto_mapProdLinearEquiv`
- `VariationalAnalysis.liftProdCLE`, `VariationalAnalysis.liftProdCLE_apply`,
  `VariationalAnalysis.liftProdCLE_symm_apply`
- `VariationalAnalysis.symplecticTransposeEquiv`,
  `VariationalAnalysis.symplecticTransposeEquiv_apply`,
  `VariationalAnalysis.symplecticTransposeEquiv_symm_apply`
- `VariationalAnalysis.adjointSubspace_mapProdLinearEquiv`
- `VariationalAnalysis.finCongrSubspaceEquiv`, `VariationalAnalysis.tendsto_slope_of_hasFDerivAt`
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace VariationalAnalysis

namespace VariationalAnalysis

noncomputable section

/-- Orthogonal projection of `z` onto `(toEuclideanL2 L)ᗮ` expressed via
`TauCeti.finiteGrassmannian.starProjectionMap`. -/
theorem starProjection_orthogonal_toEuclideanL2_apply {n m : ℕ} (L : SubspacePlane n m)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (toEuclideanL2 L)ᗮ.starProjection z =
      z - (euclideanProdEquiv n m).toContinuousLinearEquiv
        (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap L)
          ((euclideanProdEquiv n m).toContinuousLinearEquiv.symm z)) := by
  rw [Submodule.starProjection_orthogonal_val]
  congr 1
  have hmap : toEuclideanL2 L =
      (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.map
        (euclideanProdEquiv n m).toLinearMap := rfl
  rw [hmap, (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.starProjection_map_apply
    (euclideanProdEquiv n m) z, TauCeti.finiteGrassmannian.starProjectionMap_def]
  rfl

/-- Continuity of `L ↦ Metric.infDist z (toEuclideanL2 L : Set _)` on `SubspacePlane n m`. -/
@[fun_prop]
theorem continuous_infDist_toEuclideanL2 {n m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Continuous (fun L : SubspacePlane n m ↦ Metric.infDist z (toEuclideanL2 L : Set _)) := by
  simp_rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection,
    starProjection_orthogonal_toEuclideanL2_apply]
  let e := (euclideanProdEquiv n m).toContinuousLinearEquiv
  have hof : Continuous (fun L : SubspacePlane n m ↦ TauCeti.finiteGrassmannian.ofWithGap L) := by
    simp_rw [← TauCeti.finiteGrassmannian.withGapHomeomorph_apply]
    exact TauCeti.finiteGrassmannian.withGapHomeomorph.continuous
  exact (continuous_const.sub (e.continuous.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + m))) (e.symm z)).continuous.comp
      (TauCeti.finiteGrassmannian.continuous_starProjectionMap.comp hof)))).norm

/-- If `L_k → L` in `SubspacePlane n m` and `p ∈ L`, then there exists a sequence `p_k ∈ L_k`
converging to `p`. -/
theorem exists_seq_mem_of_tendsto {n m : ℕ} {L : ℕ → SubspacePlane n m} {L₀ : SubspacePlane n m}
    (hL : Tendsto L atTop (𝓝 L₀)) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ L₀) :
    ∃ pseq : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      (∀ k, pseq k ∈ L k) ∧ Tendsto pseq atTop (𝓝 p) := by
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 p
  let zseq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ (toEuclideanL2 (L k)).starProjection z
  have hz_mem : ∀ k, ((zseq k).fst, (zseq k).snd) ∈ L k := fun k ↦
    (mem_toProductSubspace_iff (L k) _).2 (Submodule.starProjection_apply_mem _ z)
  have hdist_lim : Tendsto (fun k ↦ ‖z - zseq k‖) atTop (𝓝 0) := by
    have h0 : Metric.infDist z (toEuclideanL2 L₀ : Set _) = 0 :=
      (Submodule.isClosed_of_finiteDimensional (toEuclideanL2 L₀)).mem_iff_infDist_zero
        ⟨0, (toEuclideanL2 L₀).zero_mem⟩ |>.1 ((mem_toProductSubspace_iff L₀ p).1 hp)
    have hinf : Tendsto (fun k ↦ Metric.infDist z (toEuclideanL2 (L k) : Set _))
        atTop (𝓝 (Metric.infDist z (toEuclideanL2 L₀ : Set _))) :=
      (continuous_infDist_toEuclideanL2 z).tendsto L₀ |>.comp hL
    rw [h0] at hinf
    refine hinf.congr fun k ↦ ?_
    rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection]
    have hsum : zseq k + (toEuclideanL2 (L k))ᗮ.starProjection z = z :=
      Submodule.starProjection_add_starProjection_orthogonal (K := toEuclideanL2 (L k)) z
    have hdiff : z - zseq k = (toEuclideanL2 (L k))ᗮ.starProjection z :=
      sub_eq_of_eq_add' hsum.symm
    rw [hdiff]
  have hz_lim : Tendsto zseq atTop (𝓝 z) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| by simpa [norm_sub_rev] using hdist_lim
  exact ⟨fun k ↦ ((zseq k).fst, (zseq k).snd), hz_mem,
    (((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m))).continuous.tendsto z).comp hz_lim).prodMk_nhds
      (((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).continuous.tendsto z).comp hz_lim)⟩

/-- If `L_k → L₀` in `SubspacePlane n m`, `p_k ∈ L_k` for all `k`, and `p_k → p`, then `p ∈ L₀`.
-/
theorem mem_of_tendsto_of_mem {n m : ℕ} {L : ℕ → SubspacePlane n m} {L₀ : SubspacePlane n m}
    (hL : Tendsto L atTop (𝓝 L₀))
    {pseq : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hmem : ∀ k, pseq k ∈ L k) (hp : Tendsto pseq atTop (𝓝 p)) :
    p ∈ L₀ := by
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 p
  let zseq : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ WithLp.toLp 2 (pseq k)
  have hz_lim : Tendsto zseq atTop (𝓝 z) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).symm.continuous.tendsto p |>.comp hp
  have hinf_zero : Metric.infDist z (toEuclideanL2 L₀ : Set _) = 0 := by
    have hlim1 : Tendsto (fun k ↦ Metric.infDist z (toEuclideanL2 (L k) : Set _))
        atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 hz_lim)
      have hzseq_mem : zseq k ∈ toEuclideanL2 (L k) :=
        (mem_toProductSubspace_iff (L k) (pseq k)).1 (hmem k)
      have hproj0 : (toEuclideanL2 (L k))ᗮ.starProjection (zseq k) = 0 := by
        rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.2 hzseq_mem, sub_self]
      have hsub : (toEuclideanL2 (L k))ᗮ.starProjection z =
          (toEuclideanL2 (L k))ᗮ.starProjection (z - zseq k) := by
        rw [map_sub, hproj0, sub_zero]
      rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection, hsub, norm_sub_rev]
      let x := z - zseq k
      let u := (toEuclideanL2 (L k)).starProjection x
      let v := (toEuclideanL2 (L k))ᗮ.starProjection x
      have huv_sum : u + v = x :=
        Submodule.starProjection_add_starProjection_orthogonal (K := toEuclideanL2 (L k)) x
      have huv_orth : ⟪u, v⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ v).1 (Submodule.starProjection_apply_mem _ x) u
          (Submodule.starProjection_apply_mem _ x)
      have hsq : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← huv_sum, norm_add_sq_real, huv_orth, mul_zero, add_zero]
        exact le_add_of_nonneg_left (sq_nonneg ‖u‖)
      exact (sq_le_sq₀ (norm_nonneg v) (norm_nonneg x)).1 hsq
    have hlim2 : Tendsto (fun k ↦ Metric.infDist z (toEuclideanL2 (L k) : Set _))
        atTop (𝓝 (Metric.infDist z (toEuclideanL2 L₀ : Set _))) :=
      (continuous_infDist_toEuclideanL2 z).tendsto L₀ |>.comp hL
    exact tendsto_nhds_unique hlim2 hlim1
  exact (mem_toProductSubspace_iff L₀ p).2
    ((Submodule.isClosed_of_finiteDimensional (toEuclideanL2 L₀)).mem_iff_infDist_zero
      ⟨0, (toEuclideanL2 L₀).zero_mem⟩ |>.2 hinf_zero)

private lemma mem_adjointSubspace_neg_fst_iff {n m : ℕ} (L : SubspacePlane n m)
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n)) :
    (vStar, uStar) ∈ adjointSubspace L ↔
      WithLp.toLp 2 (uStar, -vStar) ∈ (toEuclideanL2 L)ᗮ := by
  simpa using mem_adjointSubspace_iff L (-vStar) uStar

/-- Orthogonal-projection distance bound in `toEuclideanL2 L` characterized by symplectic pairing
against elements of `adjointSubspace L`. -/
theorem infDist_toEuclideanL2_le_iff_forall_adjointSubspace {n m : ℕ}
    (L : SubspacePlane n m) (dx : EuclideanSpace ℝ (Fin n)) (dy : EuclideanSpace ℝ (Fin m))
    {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.infDist (WithLp.toLp 2 (dx, dy)) (toEuclideanL2 L : Set _) ≤
        ε * ‖WithLp.toLp 2 (dx, dy)‖ ↔
      ∀ vStar uStar, (vStar, uStar) ∈ adjointSubspace L →
        |⟪uStar, dx⟫_ℝ - ⟪vStar, dy⟫_ℝ| ≤
          ε * ‖WithLp.toLp 2 (dx, dy)‖ * ‖WithLp.toLp 2 (vStar, uStar)‖ := by
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (dx, dy)
  let pOrth := (toEuclideanL2 L)ᗮ.starProjection z
  rw [infDist_toEuclideanL2_eq_norm_orthogonal_starProjection]
  have hpOrth_mem : pOrth ∈ (toEuclideanL2 L)ᗮ := Submodule.starProjection_apply_mem _ z
  have hinner_proj : ∀ w ∈ (toEuclideanL2 L)ᗮ, ⟪w, z⟫_ℝ = ⟪w, pOrth⟫_ℝ := by
    intro w hw
    have h0 : ⟪w, (toEuclideanL2 L).starProjection z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ w).1 hw _ (Submodule.starProjection_apply_mem _ z)
    conv_lhs =>
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := toEuclideanL2 L) z]
    rw [inner_add_right, h0, zero_add]
  constructor
  · intro hbd vStar uStar hmem
    let w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (uStar, -vStar)
    have hw_orth : w ∈ (toEuclideanL2 L)ᗮ := (mem_adjointSubspace_neg_fst_iff L vStar uStar).1 hmem
    have hw_norm : ‖w‖ = ‖WithLp.toLp 2 (vStar, uStar)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      change ‖uStar‖ ^ 2 + ‖-vStar‖ ^ 2 = ‖vStar‖ ^ 2 + ‖uStar‖ ^ 2
      rw [norm_neg, add_comm]
    have hinner_eq : ⟪uStar, dx⟫_ℝ - ⟪vStar, dy⟫_ℝ = ⟪w, z⟫_ℝ := by
      simp [w, z, WithLp.prod_inner_apply, real_inner_comm, sub_eq_add_neg]
    rw [hinner_eq, hinner_proj w hw_orth, ← hw_norm]
    calc |⟪w, pOrth⟫_ℝ| ≤ ‖w‖ * ‖pOrth‖ := abs_real_inner_le_norm w pOrth
      _ ≤ ‖w‖ * (ε * ‖z‖) := mul_le_mul_of_nonneg_left hbd (norm_nonneg w)
      _ = ε * ‖z‖ * ‖w‖ := by ring
  · intro hforall
    by_cases hp0 : ‖pOrth‖ = 0
    · rw [hp0]
      exact mul_nonneg hε (norm_nonneg z)
    · have hp_pos : 0 < ‖pOrth‖ := lt_of_le_of_ne (norm_nonneg pOrth) (Ne.symm hp0)
      have hmem_adj : (-pOrth.snd, pOrth.fst) ∈ adjointSubspace L := by
        rw [mem_adjointSubspace_iff]
        exact hpOrth_mem
      have h1 := hforall (-pOrth.snd) pOrth.fst hmem_adj
      have hnorm_eq : ‖WithLp.toLp 2 (-pOrth.snd, pOrth.fst)‖ = ‖pOrth‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖-pOrth.snd‖ ^ 2 + ‖pOrth.fst‖ ^ 2 = ‖pOrth.fst‖ ^ 2 + ‖pOrth.snd‖ ^ 2
        rw [norm_neg, add_comm]
      have hinner_eq : ⟪pOrth.fst, dx⟫_ℝ - ⟪-pOrth.snd, dy⟫_ℝ = ⟪pOrth, pOrth⟫_ℝ := by
        rw [← hinner_proj pOrth hpOrth_mem]
        simp [z, WithLp.prod_inner_apply, real_inner_comm]
      rw [hinner_eq, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖pOrth‖),
        hnorm_eq, sq] at h1
      exact le_of_mul_le_mul_right h1 hp_pos

/-- Pushforward of `L : SubspacePlane n m` along a continuous linear equivalence
`E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
     (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
def mapProdLinearEquiv {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (L : SubspacePlane n m) : SubspacePlane n m :=
  ofProductSubspace ((toProductSubspace L).map E.toLinearMap)
    ((E.toLinearEquiv.finrank_map_eq (toProductSubspace L)).trans (finrank_toProductSubspace L))

/-- Definitional formula for `mapProdLinearEquiv`. -/
theorem mapProdLinearEquiv_def {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (L : SubspacePlane n m) :
    mapProdLinearEquiv E L =
      ofProductSubspace ((toProductSubspace L).map E.toLinearMap)
        ((E.toLinearEquiv.finrank_map_eq (toProductSubspace L)).trans
          (finrank_toProductSubspace L)) := rfl

@[grind =]
theorem mem_mapProdLinearEquiv_iff {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (L : SubspacePlane n m) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ mapProdLinearEquiv E L ↔ E.symm p ∈ L := by
  rw [mapProdLinearEquiv_def, mem_ofProductSubspace_iff, Submodule.mem_map, mem_subspacePlane_iff]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by subst hqp; simpa using hq,
    fun hp ↦ ⟨E.symm p, hp, E.apply_symm_apply p⟩⟩

@[simp]
theorem mapProdLinearEquiv_refl {n m : ℕ} (L : SubspacePlane n m) :
    mapProdLinearEquiv (ContinuousLinearEquiv.refl ℝ _) L = L := by
  rw [SetLike.ext_iff]
  intro p
  rw [mem_mapProdLinearEquiv_iff]
  rfl

@[simp]
theorem mapProdLinearEquiv_symm_apply {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (L : SubspacePlane n m) :
    mapProdLinearEquiv E.symm (mapProdLinearEquiv E L) = L := by
  rw [SetLike.ext_iff]
  intro p
  rw [mem_mapProdLinearEquiv_iff, mem_mapProdLinearEquiv_iff, E.symm_symm, E.symm_apply_apply]

@[simp]
theorem mapProdLinearEquiv_apply_symm {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (L : SubspacePlane n m) :
    mapProdLinearEquiv E (mapProdLinearEquiv E.symm L) = L := by
  rw [SetLike.ext_iff]
  intro p
  rw [mem_mapProdLinearEquiv_iff, mem_mapProdLinearEquiv_iff, E.symm_symm, E.apply_symm_apply]

theorem mapProdLinearEquiv_injective {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Function.Injective (mapProdLinearEquiv E) :=
  fun L₁ L₂ h ↦ by simpa using congrArg (mapProdLinearEquiv E.symm) h

/-- Sequential continuity of `mapProdLinearEquiv` with respect to operator-norm convergence of `E`
and Kato gap-metric convergence of `L`. -/
theorem tendsto_mapProdLinearEquiv {n m : ℕ}
    {E : ℕ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {E₀ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {L : ℕ → SubspacePlane n m} {L₀ : SubspacePlane n m}
    (hE : Tendsto (fun k ↦ (E k).toContinuousLinearMap) atTop (𝓝 E₀.toContinuousLinearMap))
    (hL : Tendsto L atTop (𝓝 L₀)) :
    Tendsto (fun k ↦ mapProdLinearEquiv (E k) (L k)) atTop (𝓝 (mapProdLinearEquiv E₀ L₀)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨M, _, ψ, hψ, hM_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (mapProdLinearEquiv (E (φ k)) (L (φ k))))
  refine ⟨ψ, ?_⟩
  have hsub : toProductSubspace (mapProdLinearEquiv E₀ L₀) ≤ toProductSubspace M := by
    intro q hq
    rw [← mem_subspacePlane_iff, mem_mapProdLinearEquiv_iff] at hq
    obtain ⟨qseq, hqseq_mem, hqseq_lim⟩ :=
      exists_seq_mem_of_tendsto (hL.comp (hφ.comp hψ.tendsto_atTop)) hq
    have hE_sub : Tendsto (fun k ↦ (E (φ (ψ k))).toContinuousLinearMap)
        atTop (𝓝 E₀.toContinuousLinearMap) :=
      hE.comp (hφ.comp hψ.tendsto_atTop)
    have h1 : Tendsto (fun k ↦ E (φ (ψ k)) (qseq k) - E₀ (qseq k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hE_sub).mul hqseq_lim.norm)
      exact ((E (φ (ψ k))).toContinuousLinearMap - E₀.toContinuousLinearMap).le_opNorm (qseq k)
    have h2 : Tendsto (fun k ↦ E₀ (qseq k)) atTop (𝓝 (E₀ (E₀.symm q))) :=
      (E₀.continuous.tendsto (E₀.symm q)).comp hqseq_lim
    have hp_lim : Tendsto (fun k ↦ E (φ (ψ k)) (qseq k)) atTop (𝓝 (E₀ (E₀.symm q))) := by
      simpa using h1.add h2
    rw [E₀.apply_symm_apply] at hp_lim
    have hp_mem : ∀ k, E (φ (ψ k)) (qseq k) ∈ mapProdLinearEquiv (E (φ (ψ k))) (L (φ (ψ k))) :=
      fun k ↦ (mem_mapProdLinearEquiv_iff _ _ _).2 (by simpa using hqseq_mem k)
    exact mem_of_tendsto_of_mem hM_lim hp_mem hp_lim
  have heq : mapProdLinearEquiv E₀ L₀ = M :=
    toProductSubspace_injective (Submodule.eq_of_le_of_finrank_eq hsub
      ((finrank_toProductSubspace _).trans (finrank_toProductSubspace _).symm))
  rwa [heq]

/-- Lift of a continuous linear equivalence `E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)` to the `L²` product
space `WithLp 2 (E₁ × E₂) ≃L[𝕜] WithLp 2 (F₁ × F₂)`. -/
def liftProdCLE {𝕜 : Type*} {E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)) :
    WithLp 2 (E₁ × E₂) ≃L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).trans
    (E.trans (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm)

/-- Application of `liftProdCLE E` to an `L²`-product element. -/
@[simp]
theorem liftProdCLE_apply {𝕜 : Type*} {E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)) (x : WithLp 2 (E₁ × E₂)) :
    liftProdCLE E x = WithLp.toLp 2 (E (x.fst, x.snd)) := rfl

/-- Application of `(liftProdCLE E).symm` to an `L²`-product element. -/
@[simp]
theorem liftProdCLE_symm_apply {𝕜 : Type*} {E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)) (y : WithLp 2 (F₁ × F₂)) :
    (liftProdCLE E).symm y = WithLp.toLp 2 (E.symm (y.fst, y.snd)) := rfl

/-- Symplectic transpose `S_{F₁,F₂} ∘ (E⁻¹)† ∘ S_{E₁,E₂}⁻¹ : (E₂ × E₁) ≃L[𝕜] (F₂ × F₁)` associated
to a continuous linear equivalence `E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)` between Hilbert spaces over
`RCLike 𝕜`, where `S (u, v) := (-v, u)` and `(E⁻¹)†` is the Hilbert-space adjoint on `WithLp 2`. -/
def symplecticTransposeEquiv {𝕜 : Type*} {E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]
    (E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)) :
    (E₂ × E₁) ≃L[𝕜] (F₂ × F₁) :=
  let eL2 : WithLp 2 (E₁ × E₂) ≃L[𝕜] WithLp 2 (F₁ × F₂) := liftProdCLE E
  let adjInv : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂) :=
    (eL2.symm : WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (E₁ × E₂)).adjoint
  let adjFwd : WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (E₁ × E₂) :=
    (eL2 : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)).adjoint
  let swapE : (E₁ × E₂) ≃L[𝕜] (E₂ × E₁) :=
    { toFun := fun p ↦ (-p.2, p.1)
      invFun := fun q ↦ (q.2, -q.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp [add_comm]
      map_smul' := fun c p ↦ by ext <;> simp [smul_neg]
      continuous_toFun := continuous_snd.neg.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst.neg }
  let swapF : (F₁ × F₂) ≃L[𝕜] (F₂ × F₁) :=
    { toFun := fun p ↦ (-p.2, p.1)
      invFun := fun q ↦ (q.2, -q.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp [add_comm]
      map_smul' := fun c p ↦ by ext <;> simp [smul_neg]
      continuous_toFun := continuous_snd.neg.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst.neg }
  let adjE : WithLp 2 (E₁ × E₂) ≃L[𝕜] WithLp 2 (F₁ × F₂) :=
    { toFun := adjInv
      invFun := adjFwd
      map_add' := adjInv.map_add
      map_smul' := adjInv.map_smul
      left_inv := fun x ↦ by
        dsimp only [adjFwd, adjInv]
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
        have hid :
            (eL2.symm : WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (E₁ × E₂)).comp
              (eL2 : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) =
              ContinuousLinearMap.id 𝕜 _ :=
          ContinuousLinearMap.ext fun z ↦ eL2.symm_apply_apply z
        rw [hid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      right_inv := fun y ↦ by
        dsimp only [adjFwd, adjInv]
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
        have hid :
            (eL2 : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)).comp
              (eL2.symm : WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (E₁ × E₂)) =
              ContinuousLinearMap.id 𝕜 _ :=
          ContinuousLinearMap.ext fun z ↦ eL2.apply_symm_apply z
        rw [hid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      continuous_toFun := adjInv.continuous
      continuous_invFun := adjFwd.continuous }
  ((swapE.symm.trans (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).symm).trans
    (adjE.trans (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂))).trans swapF

/-- Application of `symplecticTransposeEquiv E` to `(vStar, uStar) : E₂ × E₁`. -/
@[simp]
theorem symplecticTransposeEquiv_apply {𝕜 : Type*} {E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]
    (E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)) (vStar : E₂) (uStar : E₁) :
    symplecticTransposeEquiv E (vStar, uStar) =
      (-((((liftProdCLE E).symm : WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (E₁ × E₂)).adjoint
        (WithLp.toLp 2 (uStar, -vStar))).snd),
        ((((liftProdCLE E).symm : WithLp 2 (F₁ × F₂) →L[𝕜] WithLp 2 (E₁ × E₂)).adjoint
          (WithLp.toLp 2 (uStar, -vStar))).fst)) := rfl

/-- Application of `(symplecticTransposeEquiv E).symm` to `(vStar, uStar) : F₂ × F₁`. -/
@[simp]
theorem symplecticTransposeEquiv_symm_apply {𝕜 : Type*} {E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]
    (E : (E₁ × E₂) ≃L[𝕜] (F₁ × F₂)) (vStar : F₂) (uStar : F₁) :
    (symplecticTransposeEquiv E).symm (vStar, uStar) =
      (-(((liftProdCLE E : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)).adjoint
        (WithLp.toLp 2 (uStar, -vStar))).snd),
        (((liftProdCLE E : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)).adjoint
          (WithLp.toLp 2 (uStar, -vStar))).fst)) := rfl

/-- Adjoint transformation law for `mapProdLinearEquiv`:
`adjointSubspace (mapProdLinearEquiv E L) =
  mapProdLinearEquiv (symplecticTransposeEquiv E) (adjointSubspace L)`. -/
@[simp]
theorem adjointSubspace_mapProdLinearEquiv {n m : ℕ}
    (E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (L : SubspacePlane n m) :
    adjointSubspace (mapProdLinearEquiv E L) =
      mapProdLinearEquiv (symplecticTransposeEquiv E) (adjointSubspace L) := by
  rw [SetLike.ext_iff]
  rintro ⟨vStar, uStar⟩
  rw [mem_adjointSubspace_neg_fst_iff, mem_mapProdLinearEquiv_iff,
    symplecticTransposeEquiv_symm_apply, mem_adjointSubspace_neg_fst_iff,
    Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  set w := (liftProdCLE E : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))).adjoint
      (WithLp.toLp 2 (uStar, -vStar))
  have hw_eq : WithLp.toLp 2 (w.fst, -(-w.snd)) = w := by rw [neg_neg]; rfl
  rw [hw_eq]
  constructor
  · intro h u hu
    have hu_prod : ((u.fst, u.snd) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ∈ L :=
      (mem_toProductSubspace_iff L _).2 hu
    have hmem : E (u.fst, u.snd) ∈ mapProdLinearEquiv E L :=
      (mem_mapProdLinearEquiv_iff E L _).2 (by simpa using hu_prod)
    have h1 := h (WithLp.toLp 2 (E (u.fst, u.snd)))
      ((mem_toProductSubspace_iff (mapProdLinearEquiv E L) _).1 hmem)
    have hEu : WithLp.toLp 2 (E (u.fst, u.snd)) = liftProdCLE E u := rfl
    rw [hEu] at h1
    dsimp only [w]
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact h1
  · intro h z hz
    have hz' : E.symm (z.fst, z.snd) ∈ L :=
      (mem_mapProdLinearEquiv_iff E L (z.fst, z.snd)).1
        ((mem_toProductSubspace_iff (mapProdLinearEquiv E L) (z.fst, z.snd)).2 hz)
    have hEz : (liftProdCLE E).symm z ∈ toEuclideanL2 L :=
      (mem_toProductSubspace_iff L _).1 hz'
    have h1 := h ((liftProdCLE E).symm z) hEz
    dsimp only [w] at h1
    rw [ContinuousLinearMap.adjoint_inner_right] at h1
    have h3 : (liftProdCLE E) ((liftProdCLE E).symm z) = z := (liftProdCLE E).apply_symm_apply z
    change ⟪(liftProdCLE E) ((liftProdCLE E).symm z), WithLp.toLp 2 (uStar, -vStar)⟫_ℝ = 0 at h1
    rwa [h3] at h1

/-- Canonical bijection `SubspacePlane n m ≃ SubspacePlane n' m'` induced by `hn : n = n'` and
`hm : m = m'`. -/
def finCongrSubspaceEquiv {n m n' m' : ℕ} (hn : n = n') (hm : m = m') :
    SubspacePlane n m ≃ SubspacePlane n' m' where
  toFun L := TauCeti.finiteGrassmannian.toWithGap
    (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega)))
      (TauCeti.finiteGrassmannian.rankCongr hn (TauCeti.finiteGrassmannian.ofWithGap L)))
  invFun L' := TauCeti.finiteGrassmannian.toWithGap
    (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega)))
      (TauCeti.finiteGrassmannian.rankCongr hn.symm (TauCeti.finiteGrassmannian.ofWithGap L')))
  left_inv L := by
    subst hn; subst hm
    apply toEuclideanL2_injective
    ext p
    simp [mem_toEuclideanL2_iff]
  right_inv L' := by
    subst hn; subst hm
    apply toEuclideanL2_injective
    ext p
    simp [mem_toEuclideanL2_iff]

/-- Directional difference-quotient limit for a Fréchet differentiable map `Φ`. -/
theorem tendsto_slope_of_hasFDerivAt {𝕜 : Type*} {E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedSpace 𝕜 E₁] [IsScalarTower ℝ 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedSpace 𝕜 E₂] [IsScalarTower ℝ 𝕜 E₂]
    {Φ : E₁ → E₂} {DΦ : E₁ →L[𝕜] E₂} {x v : E₁} (hΦ : HasFDerivAt Φ DΦ x)
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)))
    {vk : ℕ → E₁} (hvk : Tendsto vk atTop (𝓝 v)) :
    Tendsto (fun k ↦ (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x)) atTop (𝓝 (DΦ v)) := by
  have h1 : Tendsto (fun k ↦ DΦ (vk k - v)) atTop (𝓝 0) := by
    have h0 := (DΦ.continuous.tendsto (v - v)).comp (hvk.sub_const v)
    simpa only [sub_self, map_zero, Function.comp_def] using h0
  have h2 : Tendsto (fun k ↦ (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∃ C : ℝ, 0 < C ∧ ∀ k, ‖vk k‖ ≤ C := by
      obtain ⟨R, hR⟩ := (hvk.cauchySeq.isBounded_range).exists_pos_norm_le
      exact ⟨R, hR.1, fun k ↦ hR.2 (vk k) ⟨k, rfl⟩⟩
    rcases hbd with ⟨C, hC, hvk_le⟩
    have h_littleO := hΦ.isLittleO
    rw [Asymptotics.isLittleO_iff] at h_littleO
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (h_littleO (div_pos (half_pos hε) hC))
    have hhk_lim : Tendsto (fun k ↦ t k • vk k) atTop (𝓝 (0 : E₁)) := by
      simpa using ht_lim.smul hvk
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hhk_lim.eventually (Metric.ball_mem_nhds 0 hδ))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hmem : x + t k • vk k ∈ Metric.ball x δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hN k hk
    have herr : ‖Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k)‖ ≤
        (ε / 2 / C) * ‖t k • vk k‖ := by
      simpa [add_sub_cancel_left] using hball hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
    calc (t k)⁻¹ * ‖Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k)‖
        ≤ (t k)⁻¹ * ((ε / 2 / C) * ‖t k • vk k‖) :=
          mul_le_mul_of_nonneg_left herr (inv_nonneg.2 (ht_pos k).le)
      _ = (ε / 2 / C) * ‖vk k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
          field_simp [(ht_pos k).ne']
      _ ≤ (ε / 2 / C) * C := mul_le_mul_of_nonneg_left (hvk_le k) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hC.ne'
      _ < ε := half_lt_self hε
  have hdiff : Tendsto (fun k ↦ DΦ (vk k - v) +
      (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k))) atTop (𝓝 0) := by
    simpa using h1.add h2
  have heq : (fun k ↦ (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x)) =
      fun k ↦ DΦ v + (DΦ (vk k - v) +
        (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k))) := by
    funext k
    have hsmul : DΦ (t k • vk k) = t k • DΦ (vk k) :=
      (DΦ.restrictScalars ℝ).map_smul (t k) (vk k)
    simp only [map_sub, hsmul, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
    abel
  rw [heq]
  simpa using tendsto_const_nhds.add hdiff

end

end VariationalAnalysis
