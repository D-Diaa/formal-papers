module

public import PaperLib.Topology.Grassmannian.AtlasDimension
public import PaperLib.Topology.MetricSpace.AssouadProjection.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Exact-Rank Strata of Real Finite Grassmannians: Kernel Duality and Adapted Charts

For a fixed linear subspace `W ≤ EuclideanSpace ℝ (Fin d)` of dimension `q := Module.finrank ℝ W`,
we stratify the real finite Grassmannian `TauCeti.finiteGrassmannian.WithGap ℝ k d` (equipped with
the Kato projection-gap metric) into the exact-rank strata `rankStratum W j` consisting of
`k`-planes `V` whose restricted orthogonal projection `P_V|_W` has rank `j`.

This module establishes:
1. **Kernel duality and boundary characterization**:
   `finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal_right`,
   `mem_rankStratum_iff_finrank_inf_orthogonal`, `mem_rankStratum_iff_finrank_orthogonal_inf`,
   `rankStratum_zero_eq`, and `rankStratum_eq_empty_of_lt`.
2. **Exact nonemptiness criterion**: `nonempty_rankStratum_iff`, showing
   `(rankStratum (k := k) W j).Nonempty` holds if and only if
   `Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k`.
3. **Smooth isometric diffeomorphisms and block-adapted pivot flattening**:
   `withGapMapLinearIsometryEquiv`, `contMDiff_withGapMapLinearIsometryEquiv`, and
   `exists_adapted_chart_rankStratum`, constructing around every `V₀ ∈ rankStratum W j` an adapted
   linear isometry on `EuclideanSpace ℝ (Fin d)` flattening `rankStratum W j` onto `{Y | Y₄₁ = 0}`
   of dimension `m = k * (d - k) - (q - j) * (k - j)`.

See `PaperLib.Topology.Grassmannian.RankStrata` for the smooth submanifold structure and exact
Hausdorff and packing dimensions derived from `exists_adapted_chart_rankStratum`.
-/

public section

open Filter Function Module Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius NNReal

namespace TauCeti.finiteGrassmannian
/-! ### 1. Definition and kernel duality of rank strata -/

section RankStratumDefs

/-- The rank-`j` stratum of `WithGap ℝ k d` associated with `W ≤ EuclideanSpace ℝ (Fin d)`,
consisting of `k`-planes `V` whose restricted orthogonal projection `P_V|_W` has rank `j`. -/
@[expose] def rankStratum {k d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    Set (WithGap ℝ k d) :=
  {V : WithGap ℝ k d |
    Module.finrank ℝ
      (LinearMap.range ((starProjectionMap (ofWithGap V)).toLinearMap.domRestrict W)) = j}

/-- Definitional formula for `rankStratum W j`. -/
theorem rankStratum_def {k d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    rankStratum (k := k) W j = {V : WithGap ℝ k d |
        Module.finrank ℝ
          (LinearMap.range ((starProjectionMap (ofWithGap V)).toLinearMap.domRestrict W)) = j} :=
  rfl

/-- Membership characterization for `rankStratum W j`. -/
@[simp, grind =] theorem mem_rankStratum_iff {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ} {V : WithGap ℝ k d} :
    V ∈ rankStratum W j ↔ Module.finrank ℝ
        (LinearMap.range ((starProjectionMap (ofWithGap V)).toLinearMap.domRestrict W)) = j :=
  Iff.rfl

private noncomputable def restrictedSubmoduleProj {d : ℕ}
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : U₁ →ₗ[ℝ] U₂ where
  toFun u := ⟨U₂.starProjection u.1, Submodule.starProjection_apply_mem _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma finrank_range_restrictedSubmoduleProj {d : ℕ}
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (LinearMap.range (restrictedSubmoduleProj U₁ U₂)) =
      Module.finrank ℝ (LinearMap.range (U₂.starProjection.toLinearMap.domRestrict U₁)) := by
  have hrange : (LinearMap.range (restrictedSubmoduleProj U₁ U₂)).map U₂.subtype =
      LinearMap.range (U₂.starProjection.toLinearMap.domRestrict U₁) := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype,
      LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨u, h⟩, fun ⟨u, h⟩ ↦ ⟨_, ⟨u, rfl⟩, h⟩⟩
  exact (Submodule.equivMapOfInjective U₂.subtype (Submodule.injective_subtype U₂)
    (LinearMap.range (restrictedSubmoduleProj U₁ U₂))).finrank_eq.trans
    (congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) hrange)

private lemma finrank_ker_restrictedSubmoduleProj {d : ℕ}
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (LinearMap.ker (restrictedSubmoduleProj U₁ U₂)) =
      Module.finrank ℝ ↥(U₁ ⊓ U₂ᗮ) := by
  have hker : (LinearMap.ker (restrictedSubmoduleProj U₁ U₂)).map U₁.subtype = U₁ ⊓ U₂ᗮ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
    · subst hux; exact ⟨u.2, (Submodule.starProjection_apply_eq_zero_iff _).mp
        (by rwa [Subtype.ext_iff, ZeroMemClass.coe_zero] at hu)⟩
    · exact ⟨⟨x, hx₁⟩, Subtype.ext ((Submodule.starProjection_apply_eq_zero_iff _).mpr hx₂), rfl⟩
  exact (Submodule.equivMapOfInjective U₁.subtype (Submodule.injective_subtype U₁)
    (LinearMap.ker (restrictedSubmoduleProj U₁ U₂))).finrank_eq.trans
    (congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) hker)

private lemma ker_restrictedSubmoduleProj_eq_orthogonal_range {d : ℕ}
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    LinearMap.ker (restrictedSubmoduleProj U₁ U₂) =
      (LinearMap.range (restrictedSubmoduleProj U₂ U₁))ᗮ := by
  ext ⟨w, hw⟩; rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
  change U₂.starProjection w = 0 ↔ ⟨w, hw⟩ ∈ (LinearMap.range (restrictedSubmoduleProj U₂ U₁))ᗮ
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal,
    Submodule.mem_orthogonal]
  refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hu; change ⟪U₁.starProjection v.1, w⟫_ℝ = 0
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
    exact h v.1 v.2
  · have h0 : ⟪U₁.starProjection v, w⟫_ℝ = 0 := h (restrictedSubmoduleProj U₂ U₁ ⟨v, hv⟩) ⟨_, rfl⟩
    rwa [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hw] at h0

/-- Adjoint rank-nullity identity relating the rank of `P_V|_W` to `dim(V ⊓ Wᗮ)`. -/
theorem finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal_right {k d : ℕ}
    (V : finiteGrassmannian ℝ k d) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (LinearMap.range ((starProjectionMap V).toLinearMap.domRestrict W)) +
      Module.finrank ℝ ↥(V.toEuclidean ⊓ Wᗮ) = k := by
  have hA := (restrictedSubmoduleProj W V.toEuclidean).finrank_range_add_finrank_ker
  have hB := (restrictedSubmoduleProj V.toEuclidean W).finrank_range_add_finrank_ker
  have hO := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (restrictedSubmoduleProj V.toEuclidean W))
  rw [ker_restrictedSubmoduleProj_eq_orthogonal_range, finrank_range_restrictedSubmoduleProj] at hA
  rw [finrank_ker_restrictedSubmoduleProj, finrank_toEuclidean] at hB
  rw [starProjectionMap_def]; omega

/-- Kernel duality on `W`: for `j ≤ Module.finrank ℝ W`, `V ∈ rankStratum W j` if and only if
`dim(W ⊓ Vᗮ) = dim W - j`. -/
theorem mem_rankStratum_iff_finrank_inf_orthogonal {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ} (hj : j ≤ Module.finrank ℝ W)
    {V : WithGap ℝ k d} : V ∈ rankStratum W j ↔
      Module.finrank ℝ ↥(W ⊓ (ofWithGap V).toEuclideanᗮ) = Module.finrank ℝ W - j := by
  have h := Metric.finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal
    (ofWithGap V) W
  rw [mem_rankStratum_iff]; omega

/-- Dual kernel characterization on `V`: for `j ≤ k`, `V ∈ rankStratum W j` if and only if
`dim(V ⊓ Wᗮ) = k - j`. -/
theorem mem_rankStratum_iff_finrank_orthogonal_inf {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ} (hj : j ≤ k) {V : WithGap ℝ k d} :
    V ∈ rankStratum W j ↔
      Module.finrank ℝ ↥((ofWithGap V).toEuclidean ⊓ Wᗮ) = k - j := by
  have h := finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal_right
    (ofWithGap V) W
  rw [mem_rankStratum_iff]; omega

/-- The rank-`0` stratum consists precisely of `k`-planes contained in `Wᗮ`. -/
theorem rankStratum_zero_eq {k d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    rankStratum (k := k) W 0 = {V : WithGap ℝ k d | (ofWithGap V).toEuclidean ≤ Wᗮ} := by
  ext V; rw [mem_rankStratum_iff_finrank_inf_orthogonal (Nat.zero_le _), Nat.sub_zero,
    Set.mem_ofPred_eq]
  refine ⟨fun hdim ↦ ?_, fun hVle ↦ ?_⟩
  · have hWle := inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left hdim)
    intro v hv; rw [Submodule.mem_orthogonal]; intro w hw; rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp (hWle hw) v hv
  · exact congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S)
      (inf_eq_left.mpr (show W ≤ (ofWithGap V).toEuclideanᗮ from fun w hw ↦
        (Submodule.mem_orthogonal _ w).mpr fun v hv ↦
          real_inner_comm (x := v) (y := w) ▸ (Submodule.mem_orthogonal _ v).mp (hVle hv) w hw))

/-- Outside the feasible range `Module.finrank ℝ W + k - d ≤ j ≤ min (Module.finrank ℝ W) k`,
`rankStratum W j` is empty. -/
theorem rankStratum_eq_empty_of_lt {k d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {j : ℕ} (h : j < Module.finrank ℝ W + k - d ∨ min (Module.finrank ℝ W) k < j) :
    rankStratum (k := k) W j = ∅ := by
  ext V; simp only [Set.mem_empty_iff_false, iff_false]; intro hV
  have hkd : k ≤ d := nonempty_iff_le.mp ⟨ofWithGap V⟩; have hrk : Module.finrank ℝ
      (LinearMap.range ((starProjectionMap (ofWithGap V)).toLinearMap.domRestrict W)) = j := hV
  have hj_le_W : j ≤ Module.finrank ℝ W := hrk ▸ LinearMap.finrank_range_le _
  have hj_le_k : j ≤ k := by
    have hle1 := Submodule.finrank_mono (show LinearMap.range
        ((starProjectionMap (ofWithGap V)).toLinearMap.domRestrict W) ≤
        (ofWithGap V).toEuclidean by
      rintro _ ⟨w, rfl⟩; rw [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
        starProjectionMap_def]; exact Submodule.starProjection_apply_mem _ _)
    rwa [hrk, finrank_toEuclidean] at hle1
  have hnull := (mem_rankStratum_iff_finrank_inf_orthogonal hj_le_W).mp hV
  have hnull_le : Module.finrank ℝ ↥(W ⊓ (ofWithGap V).toEuclideanᗮ) ≤ d - k :=
    (Submodule.finrank_mono inf_le_right).trans_eq (finrank_orthogonal_toEuclidean (ofWithGap V))
  omega

end RankStratumDefs

/-! ### 2. Exact nonemptiness criterion -/

section Nonemptiness

private noncomputable def withGapOfSubmodule {k d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hU : Module.finrank ℝ U = k) : WithGap ℝ k d :=
  toWithGap ⟨U.comap (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap, by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
    exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).finrank_map_eq U).trans hU⟩

private lemma toEuclidean_ofWithGap_withGapOfSubmodule {k d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hU : Module.finrank ℝ U = k) :
    (ofWithGap (withGapOfSubmodule U hU)).toEuclidean = U := by
  ext x; rw [withGapOfSubmodule, ofWithGap_toWithGap, mem_toEuclidean]; rfl

/-- Exact nonemptiness criterion for `rankStratum W j`: nonempty if and only if
`Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k`. -/
theorem nonempty_rankStratum_iff {k d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    (rankStratum (k := k) W j).Nonempty ↔
      Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_, fun ⟨hlow, hhigh⟩ ↦ ?_⟩
  · by_contra hnot; push Not at hnot; by_cases hlt : j < Module.finrank ℝ W + k - d
    · exact (rankStratum_eq_empty_of_lt W (Or.inl hlt)).subset hV
    · exact (rankStratum_eq_empty_of_lt W (Or.inr (hnot (Nat.le_of_not_lt hlt)))).subset hV
  · set q := Module.finrank ℝ W
    have hqd : q ≤ d := by simpa [q] using Submodule.finrank_le W
    have hWperp_dim : Module.finrank ℝ Wᗮ = d - q := by
      have h := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin] at h; omega
    have hj_le_q : j ≤ q := (le_min_iff.mp hhigh).1; have hj_le_k : j ≤ k := (le_min_iff.mp hhigh).2
    let bW := stdOrthonormalBasis ℝ W; let bWperp := stdOrthonormalBasis ℝ Wᗮ
    let v : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦
      if h : (i : ℕ) < j then (bW ⟨(i : ℕ), by omega⟩ : EuclideanSpace ℝ (Fin d))
      else (bWperp ⟨(i : ℕ) - j, by rw [hWperp_dim]; omega⟩ : EuclideanSpace ℝ (Fin d))
    have hv_orth : Orthonormal ℝ v :=
      ⟨fun i ↦ by dsimp only [v]; split_ifs; exacts [bW.orthonormal.1 _, bWperp.orthonormal.1 _],
      fun i₁ i₂ hne ↦ by
        dsimp only [v]; split_ifs with h₁ h₂ h₂
        · exact bW.orthonormal.2 (by intro heq; apply hne; ext; exact Fin.mk.inj heq)
        · exact Submodule.inner_right_of_mem_orthogonal (bW _).2 (bWperp _).2
        · exact Submodule.inner_left_of_mem_orthogonal (bW _).2 (bWperp _).2
        · exact bWperp.orthonormal.2 (by intro heq; apply hne; ext; have := Fin.mk.inj heq; omega)⟩
    let U := Submodule.span ℝ (Set.range v)
    have hU_dim : Module.finrank ℝ U = k := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    let V₀ := withGapOfSubmodule U hU_dim
    have hV₀_eucl : (ofWithGap V₀).toEuclidean = U :=
      toEuclidean_ofWithGap_withGapOfSubmodule U hU_dim
    refine ⟨V₀, (mem_rankStratum_iff_finrank_inf_orthogonal hj_le_q).mpr ?_⟩; rw [hV₀_eucl]
    let tail : Fin (q - j) → EuclideanSpace ℝ (Fin d) := fun t ↦ (bW ⟨j + (t : ℕ), by omega⟩ : _)
    have htail_li : LinearIndependent ℝ tail :=
      (LinearMap.linearIndependent_iff W.subtype (Submodule.ker_subtype W)).2
        (bW.orthonormal.linearIndependent.comp _ fun _ _ heq ↦ by
          ext; have := Fin.mk.inj heq; omega)
    have htail_sub : Submodule.span ℝ (Set.range tail) ≤ W ⊓ Uᗮ := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨t, rfl⟩
      refine ⟨(bW ⟨j + (t : ℕ), by omega⟩).2, (Submodule.mem_orthogonal U _).mpr fun u hu ↦ ?_⟩
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx; dsimp only [v, tail]; split_ifs with hi
        · exact bW.orthonormal.2 (by intro heq; have := Fin.mk.inj heq; omega)
        · exact Submodule.inner_left_of_mem_orthogonal (bW _).2 (bWperp _).2
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]
    have hge : q - j ≤ Module.finrank ℝ ↥(W ⊓ Uᗮ) :=
      (by rw [finrank_span_eq_card htail_li, Fintype.card_fin] :
        q - j = Module.finrank ℝ (Submodule.span ℝ (Set.range tail))).trans_le
        (Submodule.finrank_mono htail_sub)
    let head : Fin j → EuclideanSpace ℝ (Fin d) := fun t ↦ (bW ⟨(t : ℕ), by omega⟩ : _)
    have hhead_li : LinearIndependent ℝ head :=
      (LinearMap.linearIndependent_iff W.subtype (Submodule.ker_subtype W)).2
        (bW.orthonormal.linearIndependent.comp _ fun _ _ heq ↦ by ext; exact Fin.mk.inj heq)
    have hhead_sub : Submodule.span ℝ (Set.range head) ≤
        LinearMap.range ((starProjectionMap (ofWithGap V₀)).toLinearMap.domRestrict W) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨t, rfl⟩
      have ht_mem_U : head t ∈ U :=
        (show v ⟨(t : ℕ), by omega⟩ = head t by simp [v, head, t.2]) ▸
          Submodule.subset_span ⟨_, rfl⟩
      refine ⟨⟨head t, (bW ⟨(t : ℕ), _⟩).2⟩, ?_⟩
      simp only [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, starProjectionMap_def]
      change (ofWithGap V₀).toEuclidean.starProjection (head t) = head t
      rw [hV₀_eucl]; exact Submodule.starProjection_eq_self_iff.mpr ht_mem_U
    have hrk_ge : j ≤ Module.finrank ℝ
        (LinearMap.range ((starProjectionMap (ofWithGap V₀)).toLinearMap.domRestrict W)) :=
      (by rw [finrank_span_eq_card hhead_li, Fintype.card_fin] :
        j = Module.finrank ℝ (Submodule.span ℝ (Set.range head))).trans_le
        (Submodule.finrank_mono hhead_sub)
    have hrk_null :=
      Metric.finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal (ofWithGap V₀) W
    rw [hV₀_eucl] at hrk_null; omega

end Nonemptiness

/-! ### 3. Smooth isometric diffeomorphisms and block-adapted pivot flattening -/

section IsometricActionSmooth

/-- Global `IsometryEquiv` on `WithGap ℝ r N` induced by a linear isometry equivalence
`L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)`. -/
@[expose] noncomputable def withGapMapLinearIsometryEquiv {r N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    WithGap ℝ r N ≃ᵢ WithGap ℝ r N where
  toEquiv := ofWithGap.trans ((mapLinearIsometryEquiv L).toEquiv.trans toWithGap)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    dsimp; rw [dist_withGap, dist_withGap, ofWithGap_toWithGap, ofWithGap_toWithGap]
    exact gapDist_mapLinearIsometryEquiv L (ofWithGap x) (ofWithGap y)

/-- Forward evaluation of `withGapMapLinearIsometryEquiv L`. -/
@[simp] theorem withGapMapLinearIsometryEquiv_apply {r N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (x : WithGap ℝ r N) :
    withGapMapLinearIsometryEquiv L x = toWithGap (mapLinearIsometryEquiv L (ofWithGap x)) := rfl

/-- Inverse evaluation of `withGapMapLinearIsometryEquiv L`. -/
@[simp] theorem withGapMapLinearIsometryEquiv_symm_apply {r N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (x : WithGap ℝ r N) :
    (withGapMapLinearIsometryEquiv L).symm x =
      toWithGap (mapLinearIsometryEquiv L.symm (ofWithGap x)) := by
  have h1 : (withGapMapLinearIsometryEquiv L).symm x =
      (ofWithGap.trans ((mapLinearIsometryEquiv L).toEquiv.trans toWithGap)).symm x := rfl
  rw [h1, Equiv.symm_trans_apply, Equiv.symm_trans_apply]; ext i; simp

private lemma contDiff_finset_prod_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (M : E → Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ M x i j)) :
    ContDiff ℝ ⊤ (fun x ↦ (M x).det) := by
  rw [show (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, M x (σ i) i by
    ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod_aux Finset.univ fun i _ ↦ hM (σ i) i)

private lemma contDiff_matrix_adjugate_entry_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} (M : E → Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j, ContDiff ℝ ⊤ (fun x ↦ M x i j)) (a b : Fin r) :
    ContDiff ℝ ⊤ (fun x ↦ (M x).adjugate a b) := by
  rw [show (fun x ↦ (M x).adjugate a b) = fun x ↦ ((M x).updateRow b (Pi.single a (1 : ℝ))).det from
    funext fun x ↦ Matrix.adjugate_apply _ a b]
  refine contDiff_matrix_det_aux _ fun i j ↦ ?_; by_cases hib : i = b
  · subst hib; rw [show (fun x : E ↦ ((M x).updateRow i (Pi.single a (1 : ℝ))) i j) =
        fun _ ↦ ((Pi.single a (1 : ℝ) : Fin r → ℝ) j) from funext fun _ ↦ by simp]
    exact contDiff_const
  · rw [show (fun x : E ↦ ((M x).updateRow b (Pi.single a (1 : ℝ))) i j) =
        fun x ↦ M x i j from funext fun _ ↦ by simp [Matrix.updateRow_ne hib]]
    exact hM i j

private noncomputable def isomCoordLinearEquiv {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.trans
    (L.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)))

private noncomputable def isomTransTopBlock {r q : ℕ}
    (L : EuclideanSpace ℝ (Fin (r + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + q)))
    (σ τ : Equiv.Perm (Fin (r + q))) (X : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    isomCoordLinearEquiv L (permLinearEquiv ℝ σ ((graphFrame X).1 i)) (τ (Fin.castAdd q j))

private noncomputable def isomTransBotBlock {r q : ℕ}
    (L : EuclideanSpace ℝ (Fin (r + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + q)))
    (σ τ : Equiv.Perm (Fin (r + q))) (X : Matrix (Fin r) (Fin q) ℝ) : Matrix (Fin r) (Fin q) ℝ :=
  Matrix.of fun i k ↦
    isomCoordLinearEquiv L (permLinearEquiv ℝ σ ((graphFrame X).1 i)) (τ (Fin.natAdd r k))

private lemma contDiff_isomFrame_entry {r q : ℕ}
    (L : EuclideanSpace ℝ (Fin (r + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + q)))
    (σ : Equiv.Perm (Fin (r + q))) (i : Fin r) (m : Fin (r + q)) :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦ isomCoordLinearEquiv L
      (permLinearEquiv ℝ σ ((graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i)) m) := by
  let eL := (isomCoordLinearEquiv L).toLinearMap ∘ₗ (permLinearEquiv ℝ σ).toLinearMap
  let row₀ : Fin (r + q) → ℝ := Fin.addCases (Pi.single i (1 : ℝ)) (fun _ ↦ 0)
  let rowLin : EuclideanSpace ℝ (Fin (r * q)) →ₗ[ℝ] (Fin (r + q) → ℝ) :=
    { toFun := fun u ↦ Fin.addCases (fun _ ↦ 0) (fun k ↦ u.ofLp (finProdFinEquiv (i, k)))
      map_add' := fun _ _ ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
      map_smul' := fun _ _ ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) }
  rw [show (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦ isomCoordLinearEquiv L
      (permLinearEquiv ℝ σ ((graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i)) m) =
      fun u ↦ eL row₀ m + ((LinearMap.proj m ∘ₗ eL ∘ₗ rowLin).toContinuousLinearMap) u by
    ext u; have hrow : (graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i =
        row₀ + rowLin u := by
      ext c; refine Fin.addCases (fun _ ↦ by simp [row₀, rowLin])
        (fun _ ↦ by simp [row₀, rowLin, graphFrame_natAdd]) c
    change eL ((graphFrame ((frobeniusLinearIsometryEquiv r q).symm u)).1 i) m = _
    rw [hrow, map_add, Pi.add_apply]; rfl]
  exact contDiff_const.add (LinearMap.proj m ∘ₗ eL ∘ₗ rowLin).toContinuousLinearMap.contDiff

private lemma isom_transition_formula {r q : ℕ}
    (L : EuclideanSpace ℝ (Fin (r + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + q)))
    (σ τ : Equiv.Perm (Fin (r + q))) {u : EuclideanSpace ℝ (Fin (r * q))}
    (hu : u ∈ (withGapPermGraphChart σ).symm ⁻¹'
      (withGapMapLinearIsometryEquiv L ⁻¹' (withGapPermGraphChart τ).source)) :
    IsUnit (isomTransTopBlock L σ τ ((frobeniusLinearIsometryEquiv r q).symm u)) ∧
      withGapPermGraphChart τ
          (withGapMapLinearIsometryEquiv L ((withGapPermGraphChart σ).symm u)) =
        frobeniusLinearIsometryEquiv r q
          ((isomTransTopBlock L σ τ ((frobeniusLinearIsometryEquiv r q).symm u))⁻¹ *
            isomTransBotBlock L σ τ ((frobeniusLinearIsometryEquiv r q).symm u)) := by
  let X : Matrix (Fin r) (Fin q) ℝ := (frobeniusLinearIsometryEquiv r q).symm u
  let eL := (isomCoordLinearEquiv L).toLinearMap ∘ₗ (permLinearEquiv ℝ σ).toLinearMap
  let f : finiteFullRankFrame ℝ r (r + q) := finiteFullRankFrame.map eL
    ((isomCoordLinearEquiv L).injective.comp (permLinearEquiv ℝ σ).injective) (graphFrame X)
  have hf_span : frameSpan f = mapLinearIsometryEquiv L (permGraph σ X) := by
    apply Subtype.ext; rw [coe_frameSpan, finiteFullRankFrame.coe_map, Set.range_comp,
      Submodule.span_image, ← coe_frameSpan, frameSpan_graphFrame, mapLinearIsometryEquiv_apply,
      coe_mapLinearIsometry, permGraph_def, coe_permEquiv_apply, ← Submodule.map_comp]; rfl
  have hB : (Matrix.of fun i j ↦ f.1 i (τ (Fin.castAdd q j))) = isomTransTopBlock L σ τ X :=
    Matrix.ext fun i j ↦ by simp [f, finiteFullRankFrame.coe_map, eL, isomTransTopBlock]
  have hC : (Matrix.of fun i k ↦ f.1 i (τ (Fin.natAdd r k))) = isomTransBotBlock L σ τ X :=
    Matrix.ext fun i k ↦ by simp [f, finiteFullRankFrame.coe_map, eL, isomTransBotBlock]
  have hmem : frameSpan f ∈ Set.range (permGraph (𝕜 := ℝ) τ) := by rw [hf_span]; simpa [X] using hu
  have hunit : IsUnit (isomTransTopBlock L σ τ X) := by
    rw [← hB]; exact (frameSpan_mem_range_permGraph_iff τ f).1 hmem
  refine ⟨hunit, ?_⟩
  rw [withGapPermGraphChart_symm_apply, withGapMapLinearIsometryEquiv_apply,
    ofWithGap_toWithGap, withGapPermGraphChart_apply, ofWithGap_toWithGap, ← hf_span,
    permGraphChart_frameSpan τ f (hB.symm ▸ hunit), hB, hC]

private lemma contDiffOn_isom_chart_trans {r q : ℕ}
    (L : EuclideanSpace ℝ (Fin (r + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + q)))
    (σ τ : Equiv.Perm (Fin (r + q))) : ContDiffOn ℝ ⊤
      (withGapPermGraphChart τ ∘ withGapMapLinearIsometryEquiv L ∘ (withGapPermGraphChart σ).symm)
      ((withGapPermGraphChart σ).symm ⁻¹'
        (withGapMapLinearIsometryEquiv L ⁻¹' (withGapPermGraphChart τ).source)) := by
  let B : EuclideanSpace ℝ (Fin (r * q)) → Matrix (Fin r) (Fin r) ℝ :=
    fun u ↦ isomTransTopBlock L σ τ ((frobeniusLinearIsometryEquiv r q).symm u)
  let C : EuclideanSpace ℝ (Fin (r * q)) → Matrix (Fin r) (Fin q) ℝ :=
    fun u ↦ isomTransBotBlock L σ τ ((frobeniusLinearIsometryEquiv r q).symm u)
  have hB_smooth : ∀ i j, ContDiff ℝ ⊤ (fun u ↦ B u i j) := fun i j ↦
    contDiff_isomFrame_entry L σ i (τ (Fin.castAdd q j))
  have hC_smooth : ∀ i k, ContDiff ℝ ⊤ (fun u ↦ C u i k) := fun i k ↦
    contDiff_isomFrame_entry L σ i (τ (Fin.natAdd r k))
  have hdet_smooth := contDiff_matrix_det_aux B hB_smooth
  have hadj_smooth := contDiff_matrix_adjugate_entry_aux B hB_smooth
  refine ContDiffOn.congr (f := fun u ↦ ((B u).det)⁻¹ •
      frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u)) ?_ fun u hu ↦ ?_
  · intro u₀ hu₀
    have hdet_ne : (B u₀).det ≠ 0 := isUnit_iff_ne_zero.1
      ((Matrix.isUnit_iff_isUnit_det _).1 (isom_transition_formula L σ τ hu₀).1)
    let ePi := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (r * q) ↦ ℝ)
    have hprod_pi : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
        ePi (frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u))) := by
      refine contDiff_pi.2 fun k ↦ ?_
      rw [show (fun u : EuclideanSpace ℝ (Fin (r * q)) ↦
            ePi (frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u)) k) =
          fun u ↦ ∑ l : Fin r,
            (B u).adjugate (finProdFinEquiv.symm k).1 l * C u l (finProdFinEquiv.symm k).2 by
        ext u; change (frobeniusLinearIsometryEquiv r q ((B u).adjugate * C u)).ofLp k = _
        rw [frobeniusLinearIsometryEquiv_apply, Matrix.mul_apply]]
      exact ContDiff.sum fun l _ ↦ (hadj_smooth _ l).mul (hC_smooth l _)
    exact ((hdet_smooth.contDiffAt.inv hdet_ne).smul
      ((ePi.symm.contDiff.comp hprod_pi).contDiffAt (x := u₀))).contDiffWithinAt
  · obtain ⟨_, hval⟩ := isom_transition_formula L σ τ hu; simp only [Function.comp_apply]
    rw [hval, ← map_smul, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul]

/-- Every Euclidean linear isometry equivalence `L` induces a `C^∞` diffeomorphism
`withGapMapLinearIsometryEquiv L` on `WithGap ℝ r (r + q)`. -/
theorem contMDiff_withGapMapLinearIsometryEquiv {r q : ℕ}
    (L : EuclideanSpace ℝ (Fin (r + q)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + q))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤ (withGapMapLinearIsometryEquiv (r := r) L) := by
  intro x; rw [contMDiffAt_iff]
  refine ⟨(withGapMapLinearIsometryEquiv L).continuous.continuousAt, ?_⟩
  let σ := Classical.choose (exists_permGraph_eq (ofWithGap x))
  let τ := Classical.choose (exists_permGraph_eq (ofWithGap (withGapMapLinearIsometryEquiv L x)))
  have hopen : IsOpen ((withGapPermGraphChart σ).symm ⁻¹'
      (withGapMapLinearIsometryEquiv L ⁻¹' (withGapPermGraphChart τ).source)) :=
    (withGapPermGraphChart σ).continuousOn_symm.isOpen_preimage
      (withGapPermGraphChart σ).open_target (fun _ _ ↦ Set.mem_univ _)
      ((withGapPermGraphChart τ).open_source.preimage (withGapMapLinearIsometryEquiv L).continuous)
  have hmem : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) x) x ∈
      (withGapPermGraphChart σ).symm ⁻¹'
        (withGapMapLinearIsometryEquiv L ⁻¹' (withGapPermGraphChart τ).source) := by
    change (withGapPermGraphChart σ).symm (withGapPermGraphChart σ x) ∈
      withGapMapLinearIsometryEquiv L ⁻¹' (withGapPermGraphChart τ).source
    rw [(withGapPermGraphChart σ).left_inv
      (Classical.choose_spec (exists_permGraph_eq (ofWithGap x)))]
    exact Classical.choose_spec
      (exists_permGraph_eq (ofWithGap (withGapMapLinearIsometryEquiv L x)))
  exact ((contDiffOn_isom_chart_trans L σ τ).contDiffAt (hopen.mem_nhds hmem)).contDiffWithinAt

end IsometricActionSmooth

section AdaptedPivotChart

private lemma hkd_of_feasible {k d q j : ℕ} (hfeas : q + k - d ≤ j ∧ j ≤ min q k) : k ≤ d := by
  have hj_le_q : j ≤ q := (le_min_iff.mp hfeas.2).1; omega

private lemma mem_maxAtlas_conj_ball {k d : ℕ} (hkd : k ≤ d)
    (L : EuclideanSpace ℝ (Fin (k + (d - k))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + (d - k))))
    (u₀ : EuclideanSpace ℝ (Fin (k * (d - k)))) :
    let ψ₀ := (withGapIsometryEquivOfLe hkd).toHomeomorph.transOpenPartialHomeomorph
      ((withGapMapLinearIsometryEquiv L).toHomeomorph.transOpenPartialHomeomorph
        (withGapPermGraphChart 1))
    let ψ := ψ₀.trans (OpenPartialHomeomorph.ofSet (Metric.ball u₀ 1) Metric.isOpen_ball)
    (withGapIsometryEquivOfLe hkd).symm.toHomeomorph.transOpenPartialHomeomorph ψ ∈
      IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k)))) ⊤
        (WithGap ℝ k (k + (d - k))) := by
  intro ψ₀ ψ; let e := withGapIsometryEquivOfLe hkd
  let φ₁ := (withGapMapLinearIsometryEquiv L).toHomeomorph.transOpenPartialHomeomorph
    (withGapPermGraphChart 1)
  have hφ₁ : φ₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k)))) ⊤
      (WithGap ℝ k (k + (d - k))) := by
    refine φ₁.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_withGapPermGraphChart 1)).comp
        (contMDiff_withGapMapLinearIsometryEquiv L).contMDiffOn (fun _ hx ↦ hx)) ?_
    rw [show (φ₁.symm : EuclideanSpace ℝ (Fin (k * (d - k))) → WithGap ℝ k (k + (d - k))) =
        withGapMapLinearIsometryEquiv L.symm ∘ (withGapPermGraphChart 1).symm from
      funext fun u ↦ by simp [φ₁]]
    exact ((contMDiff_withGapMapLinearIsometryEquiv L.symm).contMDiffOn (s := Set.univ)).comp
      (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_withGapPermGraphChart 1))
      (fun _ _ ↦ Set.mem_univ _)
  refine (e.symm.toHomeomorph.transOpenPartialHomeomorph ψ).mem_maximalAtlas_of_contMDiffOn
    (((contMDiffOn_of_mem_maximalAtlas hφ₁).mono fun x hx ↦ ?_).congr fun x _ ↦ ?_)
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ₁).mono fun _ _ ↦ Set.mem_univ _).congr
      fun u _ ↦ ?_)
  · have hx1 : e.symm x ∈ ψ₀.source := hx.1
    change withGapMapLinearIsometryEquiv L (e (e.symm x)) ∈ (withGapPermGraphChart 1).source at hx1
    rwa [e.apply_symm_apply] at hx1
  · change withGapPermGraphChart 1 (withGapMapLinearIsometryEquiv L (e (e.symm x))) =
      withGapPermGraphChart 1 (withGapMapLinearIsometryEquiv L x); rw [e.apply_symm_apply]
  · change e (e.symm ((withGapMapLinearIsometryEquiv L).symm ((withGapPermGraphChart 1).symm u))) =
      (withGapMapLinearIsometryEquiv L).symm ((withGapPermGraphChart 1).symm u)
    rw [e.apply_symm_apply]

private lemma contDiffOn_of_contMDiffOn_eucl {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ f s) :
    ContDiffOn ℝ ⊤ f s := by simpa using (contMDiffOn_iff.mp hf).2

private lemma contDiffOn_trans_coordCharts {k d : ℕ} (hkd : k ≤ d)
    {ψ : OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k))))}
    (hmax : (withGapIsometryEquivOfLe hkd).symm.toHomeomorph.transOpenPartialHomeomorph ψ ∈
      IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k)))) ⊤
        (WithGap ℝ k (k + (d - k)))) (σ : Equiv.Perm (Fin d)) :
    ContDiffOn ℝ ⊤ (withGapCoordChart hkd σ ∘ ψ.symm)
        (ψ.target ∩ ψ.symm ⁻¹' (withGapCoordChart hkd σ).source) ∧
      ContDiffOn ℝ ⊤ (ψ ∘ (withGapCoordChart hkd σ).symm)
        ((withGapCoordChart hkd σ).target ∩ (withGapCoordChart hkd σ).symm ⁻¹' ψ.source) := by
  let e := withGapIsometryEquivOfLe hkd; let φ := e.symm.toHomeomorph.transOpenPartialHomeomorph ψ
  let χ := withGapPermGraphChart (Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm σ)
  have hχ := mem_maximalAtlas_withGapPermGraphChart
    (Equiv.permCongr (finCongr (Nat.add_sub_of_le hkd)).symm σ)
  have h1 : ContDiffOn ℝ ⊤ (χ ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' χ.source) :=
    contDiffOn_of_contMDiffOn_eucl (ContMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hχ)
      ((contMDiffOn_symm_of_mem_maximalAtlas hmax).mono Set.inter_subset_left) fun _ hu ↦ hu.2)
  have h2 : ContDiffOn ℝ ⊤ (φ ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' φ.source) :=
    contDiffOn_of_contMDiffOn_eucl (ContMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hmax)
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono Set.inter_subset_left) fun _ hu ↦ hu.2)
  have hfn1 : (χ ∘ φ.symm) = (withGapCoordChart hkd σ ∘ ψ.symm) := funext fun u ↦ by
    change χ (e (ψ.symm u)) = _; rfl
  have hset1 : (φ.target ∩ φ.symm ⁻¹' χ.source) =
      (ψ.target ∩ ψ.symm ⁻¹' (withGapCoordChart hkd σ).source) := by
    rw [withGapCoordChart_def]; rfl
  have hfn2 : (φ ∘ χ.symm) = (ψ ∘ (withGapCoordChart hkd σ).symm) := funext fun u ↦ by
    change ψ (e.symm (χ.symm u)) = _; rfl
  have hset2 : (χ.target ∩ χ.symm ⁻¹' φ.source) =
      ((withGapCoordChart hkd σ).target ∩ (withGapCoordChart hkd σ).symm ⁻¹' ψ.source) := by
    rw [withGapCoordChart_def]; rfl
  rw [hfn1, hset1] at h1; rw [hfn2, hset2] at h2; exact ⟨h1, h2⟩

private lemma finrank_subspace_orth_compl {d : ℕ}
    (U A : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hAU : A ≤ U) :
    Module.finrank ℝ ↥(U ⊓ Aᗮ) = Module.finrank ℝ U - Module.finrank ℝ A := by
  let A' : Submodule ℝ U := A.comap U.subtype
  have hmapA' : A'.map U.subtype = A := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hAU]
  have hdimA' : Module.finrank ℝ A' = Module.finrank ℝ A :=
    (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) A').finrank_eq.trans
      (congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) hmapA')
  have hmapOrth : A'ᗮ.map U.subtype = U ⊓ Aᗮ := by
    ext x; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.mem_orthogonal, A', Submodule.mem_comap]
    exact ⟨fun ⟨⟨_, hyU⟩, hyO, rfl⟩ ↦ ⟨hyU, fun a ha ↦ hyO ⟨a, hAU ha⟩ ha⟩,
      fun ⟨hxU, hxO⟩ ↦ ⟨⟨x, hxU⟩, fun ⟨a, _⟩ ha ↦ hxO a ha, rfl⟩⟩
  have hdimOrth : Module.finrank ℝ ↥(A'ᗮ) = Module.finrank ℝ ↥(U ⊓ Aᗮ) :=
    (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) A'ᗮ).finrank_eq.trans
      (congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) hmapOrth)
  have hsum := Submodule.finrank_add_finrank_orthogonal A'; omega

private lemma permGraph_one_eq_graph_real {r q : ℕ} (Y : Matrix (Fin r) (Fin q) ℝ) :
    permGraph (1 : Equiv.Perm (Fin (r + q))) Y = graph Y := by
  apply toEuclidean_injective; ext u
  rw [permGraph_def, mem_toEuclidean, mem_permEquiv_iff, mem_toEuclidean]; simp

private lemma mem_toEuclidean_graph_iff {r q : ℕ} (Y : Matrix (Fin r) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin (r + q))) : z ∈ (graph Y).toEuclidean ↔
      ∀ l : Fin q, z.ofLp (Fin.natAdd r l) = ∑ i : Fin r, z.ofLp (Fin.castAdd q i) * Y i l := by
  rw [mem_toEuclidean, mem_graph_iff, funext_iff]; rfl

private lemma mem_orthogonal_toEuclidean_graph_iff {r q : ℕ} (Y : Matrix (Fin r) (Fin q) ℝ)
    (w : EuclideanSpace ℝ (Fin (r + q))) : w ∈ (graph Y).toEuclideanᗮ ↔
      ∀ i : Fin r, w.ofLp (Fin.castAdd q i) = - ∑ l : Fin q, Y i l * w.ofLp (Fin.natAdd r l) := by
  rw [Submodule.mem_orthogonal]; refine ⟨fun hw i ↦ ?_, fun hw z hz ↦ ?_⟩
  · have hip := hw (WithLp.toLp 2 ((graphFrame Y).1 i)) (by
      rw [mem_toEuclidean_graph_iff]; intro l
      simp [graphFrame_castAdd, graphFrame_natAdd, Pi.single_apply])
    rw [PiLp.inner_apply, Fin.sum_univ_add] at hip
    simp only [graphFrame_castAdd, graphFrame_natAdd, Pi.single_apply, RCLike.inner_apply,
      conj_trivial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_comm (w.ofLp (Fin.natAdd r _))] at hip; linarith
  · rw [mem_toEuclidean_graph_iff] at hz
    rw [PiLp.inner_apply, Fin.sum_univ_add]; simp only [RCLike.inner_apply, conj_trivial]
    have hsum1 : ∑ i : Fin r, w.ofLp (Fin.castAdd q i) * z.ofLp (Fin.castAdd q i) = - ∑ i : Fin r,
            ∑ l : Fin q, z.ofLp (Fin.castAdd q i) * (Y i l * w.ofLp (Fin.natAdd r l)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw i, neg_mul, Finset.sum_mul]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun l _ ↦ by ring)
    have hsum2 : ∑ l : Fin q, w.ofLp (Fin.natAdd r l) * z.ofLp (Fin.natAdd r l) =
        ∑ i : Fin r, ∑ l : Fin q, z.ofLp (Fin.castAdd q i) * (Y i l * w.ofLp (Fin.natAdd r l)) := by
      calc ∑ l : Fin q, w.ofLp (Fin.natAdd r l) * z.ofLp (Fin.natAdd r l)
          = ∑ l : Fin q, ∑ i : Fin r,
              z.ofLp (Fin.castAdd q i) * (Y i l * w.ofLp (Fin.natAdd r l)) :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [hz l, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin r, ∑ l : Fin q,
              z.ofLp (Fin.castAdd q i) * (Y i l * w.ofLp (Fin.natAdd r l)) := Finset.sum_comm
    linarith

private def pivotZeroIndices (j a k m : ℕ) : Set (Fin (k * m)) :=
  {idx | j ≤ ((finProdFinEquiv.symm idx).1 : ℕ) ∧ ((finProdFinEquiv.symm idx).2 : ℕ) < a}

private def pivotFlatSubspace (j a k m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (k * m))) where
  carrier := {u | ∀ idx ∈ pivotZeroIndices j a k m, u.ofLp idx = 0}
  add_mem' hu hv idx hidx := by simp [hu idx hidx, hv idx hidx]
  zero_mem' _ _ := rfl
  smul_mem' c _ hu idx hidx := by simp [hu idx hidx]

private lemma finrank_pivotFlatSubspace {j a k m : ℕ} (hj : j ≤ k) (ha : a ≤ m) :
    Module.finrank ℝ (pivotFlatSubspace j a k m) = k * m - a * (k - j) := by
  let S : Finset (Fin (k * m)) := Finset.univ.filter fun idx ↦
    ¬(j ≤ ((finProdFinEquiv.symm idx).1 : ℕ) ∧ ((finProdFinEquiv.symm idx).2 : ℕ) < a)
  let b : S → EuclideanSpace ℝ (Fin (k * m)) := fun s ↦ WithLp.toLp 2 (Pi.single s.1 1)
  have hb_orth : Orthonormal ℝ b :=
    ⟨fun s ↦ by rw [EuclideanSpace.norm_eq]; simp [b, Pi.single_apply],
     fun s₁ s₂ hne ↦ by
       dsimp only; rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
       by_cases hi : i = s₁.1 <;> simp [b, Pi.single_apply, hi, Subtype.coe_ne_coe.mpr hne]⟩
  have hspan : Submodule.span ℝ (Set.range b) = pivotFlatSubspace j a k m := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu ↦ ?_
    · rintro _ ⟨⟨idx, hidxS⟩, rfl⟩ idx' hidx'
      have hne : idx ≠ idx' := by
        intro heq; subst heq; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidxS
        exact hidxS hidx'
      simp [b, Ne.symm hne]
    · have hsum : u = ∑ idx : Fin (k * m),
          u.ofLp idx • WithLp.toLp 2 (Pi.single idx (1 : ℝ)) := by ext idx; simp [Pi.single_apply]
      rw [hsum]; refine Submodule.sum_mem _ fun idx _ ↦ ?_
      by_cases hzero :
          j ≤ ((finProdFinEquiv.symm idx).1 : ℕ) ∧ ((finProdFinEquiv.symm idx).2 : ℕ) < a
      · simp [hu idx hzero]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨idx, ?_⟩, rfl⟩)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzero
  have hcard_compl : (Finset.univ \ S).card = (k - j) * a := by
    let f : Fin (k - j) × Fin a → Fin (k * m) := fun p ↦
      finProdFinEquiv (⟨j + (p.1 : ℕ), by omega⟩, ⟨(p.2 : ℕ), by omega⟩)
    have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦ by
      have h2 := Prod.mk.inj (finProdFinEquiv.injective heq)
      exact Prod.ext (Fin.ext (by have := Fin.mk.inj h2.1; omega))
        (Fin.ext (by have := Fin.mk.inj h2.2; omega))
    have hf_img : Finset.univ.image f = Finset.univ \ S := by
      ext idx; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, S,
        Finset.mem_filter, not_not, f]
      refine ⟨fun ⟨⟨r', l'⟩, hEq⟩ ↦ by
        rw [← hEq, Equiv.symm_apply_apply]; dsimp only; omega, fun ⟨h1, h2⟩ ↦ ?_⟩
      refine ⟨(⟨((finProdFinEquiv.symm idx).1 : ℕ) - j, by omega⟩,
        ⟨((finProdFinEquiv.symm idx).2 : ℕ), by omega⟩), ?_⟩
      have hp : (⟨j + (((finProdFinEquiv.symm idx).1 : ℕ) - j), by omega⟩,
          ⟨((finProdFinEquiv.symm idx).2 : ℕ), by omega⟩) = finProdFinEquiv.symm idx :=
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
      exact (congrArg finProdFinEquiv hp).trans (finProdFinEquiv.apply_symm_apply idx)
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin, hcard_compl, Nat.mul_comm] at hpart
  rw [← hspan, finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_coe]; omega

private lemma orth_basis_isom_of_orthonormal {d : ℕ} {e : Fin d → EuclideanSpace ℝ (Fin d)}
    (he : Orthonormal ℝ e) : ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), (Q.symm x).ofLp i = ⟪e i, x⟫_ℝ) ∧
      (∀ y : EuclideanSpace ℝ (Fin d), Q y = ∑ i : Fin d, y.ofLp i • e i) := by
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      OrthonormalBasis.mk he
        (by rw [he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
    refine ⟨b.repr.symm, fun x i ↦ ?_, fun y ↦ ?_⟩
    · change (b.repr x).ofLp i = ⟪e i, x⟫_ℝ
      dsimp only [b]; rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
    · apply b.repr.injective; rw [b.repr.apply_symm_apply, map_sum]
      have hrepr : ∀ k : Fin d, b.repr (e k) = EuclideanSpace.single k 1 := fun k ↦ by
        have hk : e k = b k := by simp [b]
        rw [hk, b.repr_self]
      simp_rw [map_smul, hrepr]; ext i; simp [Pi.single_apply]
  · have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨LinearIsometryEquiv.refl ℝ _, fun _ i ↦ Fin.elim0 i, fun y ↦ by ext i; exact Fin.elim0 i⟩

private lemma ker_mulVecLin_eq_zero_iff {c a : ℕ} (M : Matrix (Fin c) (Fin a) ℝ) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = a ↔ M = 0 := by
  have hY_rn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hY_rn
  refine ⟨fun hk ↦ ?_, fun h0 ↦ by
    rw [h0, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, finrank_pi, Fintype.card_fin]⟩
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  ext r' l'; have hmem : M.mulVec (Pi.single l' (1 : ℝ)) ∈ LinearMap.range M.mulVecLin := ⟨_, rfl⟩
  rw [hbot] at hmem; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem r'

/-- Block-adapted pivot flattening chart around any `V₀ ∈ rankStratum W j`, flattening
`rankStratum W j` onto a linear subspace `E` of dimension
`k * (d - k) - (Module.finrank ℝ W - j) * (k - j)`. -/
theorem exists_adapted_chart_rankStratum {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    {V₀ : WithGap ℝ k d} (hV₀ : V₀ ∈ rankStratum (k := k) W j) :
    ∃ (ψ : OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k)))))
      (E : Submodule ℝ (EuclideanSpace ℝ (Fin (k * (d - k))))), V₀ ∈ ψ.source ∧
      Module.finrank ℝ E = k * (d - k) - (Module.finrank ℝ W - j) * (k - j) ∧
      ψ '' (ψ.source ∩ rankStratum (k := k) W j) = ψ.target ∩ (E : Set _) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K ψ (ψ.source ∩ rankStratum (k := k) W j)) ∧
      (∀ x₀ ∈ ψ.target, ∃ r > 0, Metric.ball x₀ r ⊆ ψ.target ∧
        ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ ψ.symm (Metric.ball x₀ r)) ∧ (∀ (hkd : k ≤ d),
        (withGapIsometryEquivOfLe hkd).symm.toHomeomorph.transOpenPartialHomeomorph ψ ∈
          IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k)))) ⊤
            (WithGap ℝ k (k + (d - k))) ∧ ∀ σ : Equiv.Perm (Fin d),
          ContDiffOn ℝ ⊤ (withGapCoordChart hkd σ ∘ ψ.symm)
            (ψ.target ∩ ψ.symm ⁻¹' (withGapCoordChart hkd σ).source) ∧
          ContDiffOn ℝ ⊤ (ψ ∘ (withGapCoordChart hkd σ).symm) ((withGapCoordChart hkd σ).target ∩
              (withGapCoordChart hkd σ).symm ⁻¹' ψ.source)) := by
  set q := Module.finrank ℝ W; have hlow := hfeas.1
  have hqd : q ≤ d := by simpa [q] using Submodule.finrank_le W
  have hj_le_q : j ≤ q := (le_min_iff.mp hfeas.2).1
  have hj_le_k : j ≤ k := (le_min_iff.mp hfeas.2).2; have hkd : k ≤ d := hkd_of_feasible hfeas
  set a := q - j; set c := k - j; set b := d - k - (q - j)
  have hWperp_dim : Module.finrank ℝ Wᗮ = d - q := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at h; omega
  let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ofWithGap V₀).toEuclidean
  let A₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊓ U₀ᗮ
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊓ A₀ᗮ
  let C₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := U₀ ⊓ Wᗮ
  let B₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Wᗮ ⊓ C₀ᗮ
  have hA₀_dim : Module.finrank ℝ A₀ = a :=
    (mem_rankStratum_iff_finrank_inf_orthogonal hj_le_q).mp hV₀
  have hW₁_dim : Module.finrank ℝ W₁ = j := by
    rw [finrank_subspace_orth_compl W A₀ inf_le_left, hA₀_dim]; omega
  have hC₀_dim : Module.finrank ℝ C₀ = c :=
    (mem_rankStratum_iff_finrank_orthogonal_inf hj_le_k).mp hV₀
  have hB₀_dim : Module.finrank ℝ B₀ = b := by
    rw [finrank_subspace_orth_compl Wᗮ C₀ inf_le_right, hC₀_dim, hWperp_dim]; omega
  let bW₁ := (stdOrthonormalBasis ℝ W₁).reindex (finCongr hW₁_dim)
  let bC₀ := (stdOrthonormalBasis ℝ C₀).reindex (finCongr hC₀_dim)
  let bA₀ := (stdOrthonormalBasis ℝ A₀).reindex (finCongr hA₀_dim)
  let bB₀ := (stdOrthonormalBasis ℝ B₀).reindex (finCongr hB₀_dim)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h1 : (i : ℕ) < j then (bW₁ ⟨(i : ℕ), h1⟩ : EuclideanSpace ℝ (Fin d))
    else if h2 : (i : ℕ) < j + c then (bC₀ ⟨(i : ℕ) - j, by omega⟩ : EuclideanSpace ℝ (Fin d))
    else if h3 : (i : ℕ) < j + c + a then
      (bA₀ ⟨(i : ℕ) - (j + c), by omega⟩ : EuclideanSpace ℝ (Fin d))
    else (bB₀ ⟨(i : ℕ) - (j + c + a), by omega⟩ : EuclideanSpace ℝ (Fin d))
  have he_W₁ : ∀ t : Fin j, e ⟨(t : ℕ), by omega⟩ = (bW₁ t : _) := fun t ↦ by simp [e, t.2]
  have he_C₀ : ∀ t : Fin c, e ⟨j + (t : ℕ), by omega⟩ = (bC₀ t : _) := fun t ↦ by simp [e, t.2]
  have he_A₀ : ∀ t : Fin a, e ⟨j + c + (t : ℕ), by omega⟩ = (bA₀ t : _) := fun t ↦ by
    have : ¬(j + c + (t : ℕ) < j) ∧ ¬(j + c + (t : ℕ) < j + c) := by omega
    simp [e, this.1, this.2, t.2]
  have he_B₀ : ∀ t : Fin b, e ⟨j + c + a + (t : ℕ), by omega⟩ = (bB₀ t : _) := fun t ↦ by
    have : ¬(j + c + a + (t : ℕ) < j) ∧ ¬(j + c + a + (t : ℕ) < j + c) ∧
        ¬(j + c + a + (t : ℕ) < j + c + a) := by omega
    simp [e, this.1, this.2.1, this.2.2]
  have he_orth : Orthonormal ℝ e := by
    have heW : ∀ i : Fin d, (i : ℕ) < j ∨ (j + c ≤ (i : ℕ) ∧ (i : ℕ) < j + c + a) → e i ∈ W := by
      rintro i (h1 | ⟨_, h3⟩)
      · simp only [e, h1, ↓reduceDIte]; exact (bW₁ _).2.1
      · have : ¬((i : ℕ) < j) ∧ ¬((i : ℕ) < j + c) := by omega
        simp only [e, this.1, this.2, h3, ↓reduceDIte]; exact (bA₀ _).2.1
    have heWp : ∀ i : Fin d,
        ¬((i : ℕ) < j ∨ (j + c ≤ (i : ℕ) ∧ (i : ℕ) < j + c + a)) → e i ∈ Wᗮ := by
      intro i _; by_cases h2 : (i : ℕ) < j + c
      · have h1 : ¬((i : ℕ) < j) := by omega
        simp only [e, h1, h2, ↓reduceDIte]; exact (bC₀ _).2.2
      · have : ¬((i : ℕ) < j) ∧ ¬((i : ℕ) < j + c + a) := by omega
        simp only [e, this.1, h2, this.2, ↓reduceDIte]; exact (bB₀ _).2.1
    refine ⟨fun i ↦ by
      dsimp only [e]; split_ifs
      exacts [bW₁.orthonormal.1 _, bC₀.orthonormal.1 _, bA₀.orthonormal.1 _, bB₀.orthonormal.1 _],
      fun i₁ i₂ hne ↦ ?_⟩
    by_cases hW1 : (i₁ : ℕ) < j ∨ (j + c ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) < j + c + a) <;>
      by_cases hW2 : (i₂ : ℕ) < j ∨ (j + c ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) < j + c + a)
    · dsimp only [e]; split_ifs <;> try omega
      · exact bW₁.orthonormal.2 (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
      · exact Submodule.inner_left_of_mem_orthogonal (bA₀ _).2 (bW₁ _).2.2
      · exact Submodule.inner_right_of_mem_orthogonal (bA₀ _).2 (bW₁ _).2.2
      · exact bA₀.orthonormal.2 (fun h ↦ hne (Fin.ext (by have := Fin.mk.inj h; omega)))
    · exact Submodule.inner_right_of_mem_orthogonal (heW i₁ hW1) (heWp i₂ hW2)
    · exact Submodule.inner_left_of_mem_orthogonal (heW i₂ hW2) (heWp i₁ hW1)
    · dsimp only [e]; split_ifs <;> try omega
      · exact bC₀.orthonormal.2 (fun h ↦ hne (Fin.ext (by have := Fin.mk.inj h; omega)))
      · exact Submodule.inner_right_of_mem_orthogonal (bC₀ _).2 (bB₀ _).2.2
      · exact Submodule.inner_left_of_mem_orthogonal (bC₀ _).2 (bB₀ _).2.2
      · exact bB₀.orthonormal.2 (fun h ↦ hne (Fin.ext (by have := Fin.mk.inj h; omega)))
  obtain ⟨Q, hQsymm_apply, hQ_apply⟩ := orth_basis_isom_of_orthonormal he_orth
  have hW_coord : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ W ↔
      (∀ t : Fin c, (Q.symm x).ofLp ⟨j + (t : ℕ), by omega⟩ = 0) ∧
      (∀ t : Fin b, (Q.symm x).ofLp ⟨j + c + a + (t : ℕ), by
        have := t.2; dsimp only [a, c, b] at *; omega⟩ = 0) := by
    intro x; refine ⟨fun hxW ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun ⟨hC, hB⟩ ↦ ?_⟩
    · rw [hQsymm_apply, he_C₀, real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hxW (bC₀ t).2.2
    · rw [hQsymm_apply, he_B₀, real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hxW (bB₀ t).2.1
    · rw [← Q.apply_symm_apply x, hQ_apply]; refine Submodule.sum_mem W fun i _ ↦ ?_
      by_cases h1 : (i : ℕ) < j
      · rw [show i = ⟨(i : ℕ), by omega⟩ from Fin.ext rfl, he_W₁ ⟨(i : ℕ), h1⟩]
        exact W.smul_mem _ (bW₁ _).2.1
      · by_cases h2 : (i : ℕ) < j + c
        · have hi : (⟨j + ((i : ℕ) - j), by omega⟩ : Fin d) = i := by ext; simp; omega
          have h0 : (Q.symm x).ofLp i = 0 := by rw [← hi]; exact hC ⟨(i : ℕ) - j, by omega⟩
          rw [h0, zero_smul]; exact W.zero_mem
        · by_cases h3 : (i : ℕ) < j + c + a
          · have hi : i = ⟨j + c + ((i : ℕ) - (j + c)), by omega⟩ := by ext; simp; omega
            rw [hi, he_A₀ ⟨(i : ℕ) - (j + c), by omega⟩]; exact W.smul_mem _ (bA₀ _).2.1
          · have hi_lt : (i : ℕ) - (j + c + a) < b := by have := i.2; dsimp only [a, c, b]; omega
            have hi : (⟨j + c + a + ((i : ℕ) - (j + c + a)), by
                have := i.2; dsimp only [a, c, b]; omega⟩ : Fin d) = i := by
              ext; dsimp only [a, c, b]; omega
            have h0 : (Q.symm x).ofLp i = 0 := by rw [← hi]; exact hB ⟨(i : ℕ) - (j + c + a), hi_lt⟩
            rw [h0, zero_smul]; exact W.zero_mem
  let eIdx : Fin (k + (d - k)) ≃ Fin d := finCongr (Nat.add_sub_of_le hkd)
  let L : EuclideanSpace ℝ (Fin (k + (d - k))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + (d - k))) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).trans
      (Q.symm.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).symm)
  let ψ₀ : OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k)))) :=
    (withGapIsometryEquivOfLe hkd).toHomeomorph.transOpenPartialHomeomorph
      ((withGapMapLinearIsometryEquiv L).toHomeomorph.transOpenPartialHomeomorph
        (withGapPermGraphChart 1))
  have hV₀_src₀ : V₀ ∈ ψ₀.source := by
    change withGapMapLinearIsometryEquiv L (withGapIsometryEquivOfLe hkd V₀) ∈
      (withGapPermGraphChart 1).source
    rw [withGapPermGraphChart_source, Set.mem_ofPred_eq]
    have h1 : Set.range (permGraph (𝕜 := ℝ) (1 : Equiv.Perm (Fin (k + (d - k))))) =
        Set.range (graph (𝕜 := ℝ) (r := k) (q := d - k)) := by
      ext V'; simp only [Set.mem_range]
      exact ⟨fun ⟨Y, hY⟩ ↦ ⟨Y, (permGraph_one_eq_graph_real Y).symm.trans hY⟩,
        fun ⟨Y, hY⟩ ↦ ⟨Y, (permGraph_one_eq_graph_real Y).trans hY⟩⟩
    rw [h1, mem_range_graph_iff_gapDist_lt_one, gapDist_lt_one_iff_disjoint_orthogonal,
      Submodule.disjoint_def]
    intro z hzV hz0
    have hz0' : ∀ r : Fin k, z.ofLp (Fin.castAdd (d - k) r) = 0 := by
      rw [mem_orthogonal_toEuclidean_graph_iff] at hz0; intro r; simp [hz0 r]
    let u : EuclideanSpace ℝ (Fin d) := Q (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx z)
    have hu_U₀ : u ∈ U₀ := by
      have hz_map : z ∈ (mapLinearIsometryEquiv L
          (ofWithGap (withGapIsometryEquivOfLe hkd V₀))).toEuclidean := by
        simpa [withGapMapLinearIsometryEquiv_apply, ofWithGap_toWithGap] using hzV
      rw [mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry] at hz_map
      obtain ⟨y, hy, rfl⟩ := hz_map
      have hy_U₀ : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx y ∈ U₀ := by
        change y ∈ (ofWithGap (toWithGap (mapLinearIsometryEquiv
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx.symm) (ofWithGap V₀)))).toEuclidean at hy
        rw [ofWithGap_toWithGap, mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        rwa [show LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx.symm).toLinearIsometry.toLinearMap w) =
          w by ext i; simp]
      have hLy : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx (L.toLinearIsometry.toLinearMap y) =
          Q.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx y) := by ext i; simp [L]
      dsimp only [u]; rw [hLy, Q.apply_symm_apply]; exact hy_U₀
    have hu_orth : ∀ i : Fin d, (i : ℕ) < k → ⟪e i, u⟫_ℝ = 0 := fun i hi ↦ by
      rw [← hQsymm_apply, show (Q.symm u).ofLp i = z.ofLp (Fin.castAdd (d - k) ⟨(i : ℕ), hi⟩) by
        change (Q.symm (Q (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx z))).ofLp i = _
        rw [Q.symm_apply_apply]; rfl]
      exact hz0' ⟨(i : ℕ), hi⟩
    have hu_A₀_orth : ∀ t : Fin a, ⟪e ⟨j + c + (t : ℕ), by omega⟩, u⟫_ℝ = 0 := fun t ↦ by
      rw [he_A₀]; exact Submodule.inner_left_of_mem_orthogonal (K := U₀) hu_U₀ (bA₀ t).2.2
    have hu_B₀ : u ∈ B₀ := by
      rw [← Q.apply_symm_apply u, hQ_apply]; refine Submodule.sum_mem B₀ fun i _ ↦ ?_
      by_cases hi : (i : ℕ) < k
      · simp [show (Q.symm u).ofLp i = 0 by rw [hQsymm_apply]; exact hu_orth i hi]
      · by_cases ha : (i : ℕ) < j + c + a
        · have hi' : i = ⟨j + c + ((i : ℕ) - (j + c)), by omega⟩ := by ext; simp; omega
          simp [show (Q.symm u).ofLp i = 0 by
            rw [hQsymm_apply, hi']; exact hu_A₀_orth ⟨(i : ℕ) - (j + c), by omega⟩]
        · have hi' : i = ⟨j + c + a + ((i : ℕ) - (j + c + a)), by omega⟩ := by ext; simp; omega
          rw [hi', he_B₀ ⟨(i : ℕ) - (j + c + a), by omega⟩]; exact B₀.smul_mem _ (bB₀ _).2
    have hu_C₀ : u ∈ C₀ := ⟨hu_U₀, hu_B₀.1⟩
    have hu_zero : u = 0 := by
      have hself : ⟪Q (Q.symm u), u⟫_ℝ = 0 := by
        rw [hQ_apply, sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [real_inner_smul_left]; by_cases hi : (i : ℕ) < k
        · rw [hu_orth i hi, mul_zero]
        · have h0 : (Q.symm u).ofLp i = 0 := by
            rw [hQsymm_apply]; by_cases ha : (i : ℕ) < j + c + a
            · have hi' : i = ⟨j + c + ((i : ℕ) - (j + c)), by omega⟩ := by ext; simp; omega
              rw [hi']; exact hu_A₀_orth ⟨(i : ℕ) - (j + c), by omega⟩
            · have hi' : i = ⟨j + c + a + ((i : ℕ) - (j + c + a)), by omega⟩ := by ext; simp; omega
              rw [hi', he_B₀ ⟨(i : ℕ) - (j + c + a), by omega⟩]
              exact Submodule.inner_left_of_mem_orthogonal (K := C₀) hu_C₀ (bB₀ _).2.2
          rw [h0, zero_mul]
      rw [Q.apply_symm_apply] at hself; exact inner_self_eq_zero.mp hself
    have hz_eq : z = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx.symm (Q.symm u) := by
      dsimp only [u]; rw [Q.symm_apply_apply]; ext m; simp [eIdx]
    rw [hz_eq, hu_zero, map_zero, map_zero]
  let B : Set (EuclideanSpace ℝ (Fin (k * (d - k)))) := Metric.ball (ψ₀ V₀) 1
  let ψ : OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k)))) :=
    ψ₀.trans (OpenPartialHomeomorph.ofSet B Metric.isOpen_ball)
  let E := pivotFlatSubspace j a k (d - k)
  let eQ : EuclideanSpace ℝ (Fin (k + (d - k))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).trans Q
  have hV₀_src : V₀ ∈ ψ.source := ⟨hV₀_src₀, Metric.mem_ball_self zero_lt_one⟩
  have hψ_tgt : ψ.target = B := by ext u; simp [ψ, ψ₀, B]
  have hψ_symm_eq : ∀ u : EuclideanSpace ℝ (Fin (k * (d - k))),
      (ofWithGap (ψ.symm u)).toEuclidean =
        (graph ((frobeniusLinearIsometryEquiv k (d - k)).symm u)).toEuclidean.map
          eQ.toLinearMap := fun u ↦ by
    have h1 : (ofWithGap (ψ.symm u)).toEuclidean =
        (mapLinearIsometryEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx)
          (mapLinearIsometryEquiv L.symm
            (ofWithGap ((withGapPermGraphChart 1).symm u)))).toEuclidean := by
      have hsymm_eq : (ψ.symm u) = (withGapIsometryEquivOfLe hkd).symm
          ((withGapMapLinearIsometryEquiv L).symm ((withGapPermGraphChart 1).symm u)) := rfl
      have hsymm_e : ∀ x : WithGap ℝ k (k + (d - k)),
          (withGapIsometryEquivOfLe hkd).symm x = toWithGap (mapLinearIsometryEquiv
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx) (ofWithGap x)) := fun x ↦ by
        apply (withGapIsometryEquivOfLe hkd).injective
        rw [(withGapIsometryEquivOfLe hkd).apply_symm_apply]
        apply ofWithGap.injective
        change ofWithGap x = ofWithGap (toWithGap (mapLinearIsometryEquiv
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).symm (ofWithGap (toWithGap
            (mapLinearIsometryEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx)
              (ofWithGap x))))))
        rw [ofWithGap_toWithGap, ofWithGap_toWithGap]
        apply toEuclidean_injective
        rw [mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry,
          mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry, ← Submodule.map_comp,
          show (((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
                eIdx).symm.toLinearIsometry.toLinearMap).comp
              (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx).toLinearIsometry.toLinearMap) =
            LinearMap.id from LinearMap.ext fun v ↦ by ext i; simp,
          Submodule.map_id]
      rw [hsymm_eq, hsymm_e, ofWithGap_toWithGap, withGapMapLinearIsometryEquiv_symm_apply,
        ofWithGap_toWithGap]
    rw [h1, mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry,
      mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry,
      withGapPermGraphChart_symm_apply, ofWithGap_toWithGap,
      permGraph_one_eq_graph_real, ← Submodule.map_comp]; rfl
  have hmem_iff : ∀ u ∈ ψ.target, ψ.symm u ∈ rankStratum (k := k) W j ↔ u ∈ E := by
    intro u _
    let Y : Matrix (Fin k) (Fin (d - k)) ℝ := (frobeniusLinearIsometryEquiv k (d - k)).symm u
    let Y₄₁ : Matrix (Fin c) (Fin a) ℝ :=
      Matrix.of fun r' l' ↦ Y ⟨j + (r' : ℕ), by omega⟩ ⟨(l' : ℕ), by omega⟩
    let U := (ofWithGap (ψ.symm u)).toEuclidean
    have hU_eq : U = (graph Y).toEuclidean.map eQ.toLinearMap := hψ_symm_eq u
    have heQ_orth_iff : ∀ x : EuclideanSpace ℝ (Fin d),
        x ∈ Uᗮ ↔ ∀ r : Fin k, (Q.symm x).ofLp ⟨(r : ℕ), by omega⟩ =
          - ∑ l : Fin (d - k), Y r l * (Q.symm x).ofLp ⟨k + (l : ℕ), by omega⟩ := by
      intro x; have horth : x ∈ Uᗮ ↔ eQ.symm x ∈ (graph Y).toEuclideanᗮ := by
        rw [hU_eq, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
        refine ⟨fun h z hz ↦ ?_, fun h _ ⟨z, hz, hx'⟩ ↦ ?_⟩
        · have hip := h (eQ z) ⟨z, hz, rfl⟩
          rwa [show ⟪eQ z, x⟫_ℝ = ⟪z, eQ.symm x⟫_ℝ by
            simpa using eQ.inner_map_map z (eQ.symm x)] at hip
        · subst hx'; change ⟪eQ z, x⟫_ℝ = 0
          rw [show ⟪eQ z, x⟫_ℝ = ⟪z, eQ.symm x⟫_ℝ by simpa using eQ.inner_map_map z (eQ.symm x)]
          exact h z hz
      rw [horth, mem_orthogonal_toEuclidean_graph_iff]; refine forall_congr' fun r ↦ ?_; rfl
    have hab_eq : a + b = d - k := by dsimp only [a, c, b]; omega
    have ha_lt : ∀ l' : Fin a, (l' : ℕ) < d - k := fun ⟨l', hl'⟩ ↦ by dsimp only [a] at hl'; omega
    have hb_lt : ∀ l' : Fin b, a + (l' : ℕ) < d - k := fun ⟨l', hl'⟩ ↦ by omega
    have hsum_ab : ∀ (v : EuclideanSpace ℝ (Fin d)) (r : Fin k),
        (∑ l : Fin (d - k), Y r l * v.ofLp ⟨k + (l : ℕ), by omega⟩) =
        (∑ l' : Fin a, Y r ⟨(l' : ℕ), ha_lt l'⟩ *
          v.ofLp ⟨k + (l' : ℕ), by have := ha_lt l'; omega⟩) +
        (∑ l' : Fin b, Y r ⟨a + (l' : ℕ), hb_lt l'⟩ *
          v.ofLp ⟨k + a + (l' : ℕ), by have := hb_lt l'; omega⟩) := by
      intro v r; let eab : Fin (a + b) ≃ Fin (d - k) := finCongr hab_eq
      rw [← eab.sum_comp, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l' _ ↦ ?_)
        (Finset.sum_congr rfl fun l' _ ↦ ?_)
      · rw [show eab (Fin.castAdd b l') = ⟨(l' : ℕ), ha_lt l'⟩ by ext; simp [eab]]
      · rw [show eab (Fin.natAdd a l') = ⟨a + (l' : ℕ), hb_lt l'⟩ by ext; simp [eab],
          show (⟨k + (a + (l' : ℕ)), by have := hb_lt l'; omega⟩ : Fin d) =
            ⟨k + a + (l' : ℕ), by have := hb_lt l'; omega⟩ by ext; simp; omega]
    have htail_sum : ∀ (v : EuclideanSpace ℝ (Fin d))
        (hv : ∀ t : Fin b, v.ofLp ⟨j + c + a + (t : ℕ), by
          have := t.2; dsimp only [a, c, b] at *; omega⟩ = 0) (r : Fin k),
        ∑ l' : Fin b, Y r ⟨a + (l' : ℕ), hb_lt l'⟩ *
          v.ofLp ⟨k + a + (l' : ℕ), by have := hb_lt l'; omega⟩ = 0 := fun v hv r ↦
      Finset.sum_eq_zero fun ⟨l', hl'⟩ _ ↦ by
        rw [show (⟨k + a + l', by have := hb_lt ⟨l', hl'⟩; omega⟩ : Fin d) =
          ⟨j + c + a + l', by dsimp only [a, c, b] at *; omega⟩ by
            ext; dsimp only [a, c, b] at *; omega]
        exact mul_eq_zero_of_right _ (hv ⟨l', hl'⟩)
    let wLift : (Fin a → ℝ) → EuclideanSpace ℝ (Fin d) := fun v ↦ WithLp.toLp 2 fun i : Fin d ↦
      if h1 : (i : ℕ) < j then - ∑ l' : Fin a, Y ⟨(i : ℕ), by omega⟩ ⟨(l' : ℕ), ha_lt l'⟩ * v l'
      else if h2 : (i : ℕ) < k then 0 else if h3 : (i : ℕ) < k + a then v ⟨(i : ℕ) - k, by omega⟩
      else 0
    have hker_iso : Nonempty (↥(W ⊓ Uᗮ) ≃ₗ[ℝ] LinearMap.ker Y₄₁.mulVecLin) := by
      refine ⟨{
        toFun := fun x ↦ ⟨fun l' : Fin a ↦ (Q.symm x.1).ofLp ⟨k + (l' : ℕ), by
          have := ha_lt l'; omega⟩, by
          ext r'; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Y₄₁,
            Matrix.of_apply, Pi.zero_apply]
          have hxW := (hW_coord x.1).1 x.2.1
          have hrow := (heQ_orth_iff x.1).mp x.2.2 ⟨j + (r' : ℕ), by
            have := r'.2; dsimp only [a, c, b] at *; omega⟩
          dsimp only at hrow
          rw [hxW.1 r', zero_eq_neg, hsum_ab, htail_sum _ hxW.2, add_zero] at hrow; exact hrow⟩
        invFun := fun v ↦ ⟨Q (wLift v.1), by
          have hQw : Q.symm (Q (wLift v.1)) = wLift v.1 := Q.symm_apply_apply _
          have hB0 : ∀ t : Fin b, (wLift v.1).ofLp ⟨j + c + a + (t : ℕ), by
              have := t.2; dsimp only [a, c, b] at *; omega⟩ = 0 := fun t ↦ by
            dsimp only [wLift]; have : ¬(j + c + a + (t : ℕ) < j) ∧ ¬(j + c + a + (t : ℕ) < k) ∧
                ¬(j + c + a + (t : ℕ) < k + a) := by dsimp only [a, c, b]; omega
            simp [this.1, this.2.1, this.2.2]
          refine ⟨(hW_coord (Q (wLift v.1))).2 ⟨fun t ↦ ?_, fun t ↦ by rw [hQw]; exact hB0 t⟩,
            (heQ_orth_iff (Q (wLift v.1))).mpr fun r ↦ ?_⟩
          · rw [hQw]; dsimp only [wLift]
            have : ¬(j + (t : ℕ) < j) ∧ j + (t : ℕ) < k := by
              have := t.2; dsimp only [a, c, b] at *; omega
            simp [this.1, this.2]
          · rw [hQw, hsum_ab, htail_sum _ hB0, add_zero]
            have hhead : ∑ l' : Fin a, Y r ⟨(l' : ℕ), ha_lt l'⟩ *
                (wLift v.1).ofLp ⟨k + (l' : ℕ), by have := ha_lt l'; omega⟩ =
                ∑ l' : Fin a, Y r ⟨(l' : ℕ), ha_lt l'⟩ * v.1 l' :=
              Finset.sum_congr rfl fun l' _ ↦ by
                dsimp only [wLift]; have : ¬(k + (l' : ℕ) < j) ∧ ¬(k + (l' : ℕ) < k) ∧
                    k + (l' : ℕ) < k + a := by omega
                simp [this.1, this.2.1, this.2.2]
            rw [hhead]; by_cases hrj : (r : ℕ) < j
            · dsimp only [wLift]; simp [hrj]
            · dsimp only [wLift]; have hrk : (r : ℕ) < k := r.2; simp only [hrj, ↓reduceDIte, hrk]
              have hker_r := congrFun v.2 ⟨(r : ℕ) - j, by dsimp only [a, c, b]; omega⟩
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                Y₄₁, Matrix.of_apply, Pi.zero_apply] at hker_r
              rw [show (⟨j + ((r : ℕ) - j), by omega⟩ : Fin k) = r by ext; simp; omega] at hker_r
              linarith⟩
        map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp)
        left_inv := fun x ↦ by
          apply Subtype.ext; apply Q.symm.injective; rw [Q.symm_apply_apply]; ext i
          have hxW := (hW_coord x.1).1 x.2.1; dsimp only [wLift]; split_ifs with h1 h2 h3
          · have hrow := (heQ_orth_iff x.1).mp x.2.2 ⟨(i : ℕ), by omega⟩
            rw [hsum_ab, htail_sum _ hxW.2, add_zero] at hrow; exact hrow.symm
          · exact ((congrArg (Q.symm x.1).ofLp
              (by ext; simp; omega : i = ⟨j + ((i : ℕ) - j), by omega⟩)).trans
              (hxW.1 ⟨(i : ℕ) - j, by dsimp only [a, c, b]; omega⟩)).symm
          · rw [show (⟨k + ((i : ℕ) - k), by omega⟩ : Fin d) = i by ext; simp; omega]
          · have hi_lt : (i : ℕ) - (j + c + a) < b := by have := i.2; dsimp only [a, c, b]; omega
            exact ((congrArg (Q.symm x.1).ofLp (by
              ext; dsimp only [a, c, b]; omega : i = ⟨j + c + a + ((i : ℕ) - (j + c + a)), by
                have := i.2; dsimp only [a, c, b]; omega⟩)).trans
              (hxW.2 ⟨(i : ℕ) - (j + c + a), hi_lt⟩)).symm
        right_inv := fun v ↦ by
          apply Subtype.ext; ext l'; dsimp only [wLift]; rw [Q.symm_apply_apply]
          have : ¬(k + (l' : ℕ) < j) ∧ ¬(k + (l' : ℕ) < k) ∧ k + (l' : ℕ) < k + a := by omega
          simp [this.1, this.2.1, this.2.2] }⟩
    obtain ⟨eKer⟩ := hker_iso; rw [mem_rankStratum_iff_finrank_inf_orthogonal hj_le_q]
    change Module.finrank ℝ ↥(W ⊓ Uᗮ) = a ↔ u ∈ E; rw [eKer.finrank_eq, ker_mulVecLin_eq_zero_iff]
    refine ⟨fun hY0 idx hidx ↦ ?_, fun huE ↦ Matrix.ext fun r' l' ↦ ?_⟩
    · let p : Fin k × Fin (d - k) := finProdFinEquiv.symm idx
      have hp1_lt : (p.1 : ℕ) - j < c := by
        have hk := p.1.isLt
        have hj1 : j ≤ (p.1 : ℕ) := hidx.1
        change (p.1 : ℕ) - j < k - j
        omega
      have h0 := congrFun (congrFun hY0 ⟨(p.1 : ℕ) - j, hp1_lt⟩) ⟨(p.2 : ℕ), hidx.2⟩
      simp only [Y₄₁, Matrix.of_apply, Matrix.zero_apply] at h0
      have hp1_eq : (⟨j + ((p.1 : ℕ) - j), by
          rw [Nat.add_sub_of_le hidx.1]; exact p.1.isLt⟩ : Fin k) = p.1 :=
        Fin.ext (Nat.add_sub_of_le hidx.1)
      rw [hp1_eq] at h0
      have hu_eq : u.ofLp idx = Y p.1 p.2 := by
        rw [← (frobeniusLinearIsometryEquiv k (d - k)).apply_symm_apply u]
        change (frobeniusLinearIsometryEquiv k (d - k) Y).ofLp idx = Y p.1 p.2
        rw [frobeniusLinearIsometryEquiv_apply]
      rw [hu_eq, show p.2 = ⟨(p.2 : ℕ), p.2.isLt⟩ from Fin.ext rfl]
      exact h0
    · let idx : Fin (k * (d - k)) := finProdFinEquiv
        (⟨j + (r' : ℕ), by have := r'.2; dsimp only [a, c, b] at *; omega⟩, ⟨(l' : ℕ), ha_lt l'⟩)
      exact huE idx
        (by simp only [pivotZeroIndices, Set.mem_ofPred_eq, idx, Equiv.symm_apply_apply]; omega)
  obtain ⟨K₁, hbilip1⟩ := biLipschitzOnWith_withGapPermGraphChart_symm_ball
    (1 : Equiv.Perm (Fin (k + (d - k)))) (ψ₀ V₀) 1
  have hψ_symm_eq' : ∀ u, ψ.symm u = (withGapIsometryEquivOfLe hkd).symm
      ((withGapMapLinearIsometryEquiv L).symm ((withGapPermGraphChart 1).symm u)) := fun _ ↦ rfl
  have hψ_symm_bilip : BiLipschitzOnWith K₁ 1 ψ.symm B :=
    ⟨fun u hu v hv ↦ by
      rw [hψ_symm_eq' u, hψ_symm_eq' v, (withGapIsometryEquivOfLe hkd).symm.edist_eq,
        (withGapMapLinearIsometryEquiv L).symm.edist_eq]; exact hbilip1.antilipschitzOnWith hu hv,
     fun u hu v hv ↦ by
      rw [hψ_symm_eq' u, hψ_symm_eq' v, (withGapIsometryEquivOfLe hkd).symm.edist_eq,
        (withGapMapLinearIsometryEquiv L).symm.edist_eq]; exact hbilip1.lipschitzOnWith hu hv⟩
  have hψ_src : ψ.source = ψ.symm '' B := by
    ext x; exact ⟨fun hx ↦ ⟨ψ x, hψ_tgt ▸ ψ.map_source hx, ψ.left_inv hx⟩,
      fun ⟨u, hu, hux⟩ ↦ hux ▸ ψ.map_target (hψ_tgt ▸ hu)⟩
  refine ⟨ψ, E, hV₀_src, finrank_pivotFlatSubspace hj_le_k (by omega), ?_, ?_, ?_, ?_⟩
  · ext u; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, ⟨hx_src, hxS⟩, heq⟩ ↦ heq ▸ ⟨ψ.map_source hx_src,
        (hmem_iff (ψ x) (ψ.map_source hx_src)).mp (by rwa [ψ.left_inv hx_src])⟩,
      fun ⟨hu_tgt, huE⟩ ↦ ⟨ψ.symm u, ⟨ψ.map_target hu_tgt, (hmem_iff u hu_tgt).mpr huE⟩,
        ψ.right_inv hu_tgt⟩⟩
  · refine ⟨K₁, fun x hx y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hψ_src ▸ hx.1; obtain ⟨v, hv, rfl⟩ := hψ_src ▸ hy.1
    rw [ψ.right_inv (hψ_tgt ▸ hu), ψ.right_inv (hψ_tgt ▸ hv)]
    exact hψ_symm_bilip.antilipschitzOnWith hu hv
  · intro x₀ hx₀; rw [hψ_tgt] at hx₀
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x₀ hx₀
    exact ⟨r, hr, hψ_tgt ▸ hr_sub, K₁, 1,
      ⟨hψ_symm_bilip.antilipschitzOnWith.mono hr_sub, hψ_symm_bilip.lipschitzOnWith.mono hr_sub⟩⟩
  · intro hkd'; have hmax := mem_maxAtlas_conj_ball hkd' L (ψ₀ V₀)
    exact ⟨hmax, contDiffOn_trans_coordCharts hkd' hmax⟩

end AdaptedPivotChart


end TauCeti.finiteGrassmannian
