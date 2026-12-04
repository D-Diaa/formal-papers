module

public import PaperLib.Topology.Grassmannian.RankStrataCore

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Exact-Rank Strata of Real Finite Grassmannians: Submanifold Structure and Dimensions

Building on `PaperLib.Topology.Grassmannian.RankStrataCore`, this module equips every exact-rank
stratum `rankStratum (k := k) W j` inside `TauCeti.finiteGrassmannian.WithGap ℝ k d` with its
canonical smooth (`C^∞`) Euclidean manifold structure modeled on
`EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))`, proves that the
canonical inclusion `Subtype.val : rankStratum (k := k) W j → WithGap ℝ k d` is a topological
embedding and smooth immersion, and establishes the exact Hausdorff and packing dimensions
`k * (d - k) - (Module.finrank ℝ W - j) * (k - j)` (with the hyperplane-containment corollary
`k * (d - 1 - k)` for orthogonal complements of lines).

## Main declarations

* `TauCeti.finiteGrassmannian.rankStratumChart`, `mem_rankStratumChart_source`,
  `instChartedSpaceRankStratum`, `instIsManifoldRankStratum`: smooth charted-space and `C^∞`
  manifold structure on `rankStratum W j`.
* `TauCeti.finiteGrassmannian.isEmbedding_subtypeVal_rankStratum`,
  `contMDiff_withGapIsometryEquivOfLe_subtypeVal_rankStratum`,
  `injective_mfderiv_withGapIsometryEquivOfLe_subtypeVal_rankStratum`,
  `contMDiff_subtypeVal_rankStratum`: topological embedding and `C^∞` immersion of the canonical
  inclusion.
* `TauCeti.finiteGrassmannian.dimH_and_packingDim_rankStratum`, `dimH_rankStratum`,
  `packingDim_rankStratum`, `dimH_rankStratum_of_not_feasible`,
  `packingDim_rankStratum_of_not_feasible`, `dimH_subspace_le_orthogonal_line`,
  `packingDim_subspace_le_orthogonal_line`: exact Hausdorff and packing dimensions of rank strata
  and orthogonal-line Grassmannian loci.
-/

public section

open Filter Function Module Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius NNReal

namespace TauCeti.finiteGrassmannian
section SubmanifoldAndDimensions

private lemma hkd_of_feasible {k d q j : ℕ} (hfeas : q + k - d ≤ j ∧ j ≤ min q k) : k ≤ d := by
  have hj_le_q : j ≤ q := (le_min_iff.mp hfeas.2).1; omega

private lemma contDiffOn_of_contMDiffOn_eucl {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ f s) :
    ContDiffOn ℝ ⊤ f s := by simpa using (contMDiffOn_iff.mp hf).2

private lemma empty_of_not_feasible {k d : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hnot : ¬(Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)) :
    rankStratum (k := k) W j = ∅ := by
  push Not at hnot; by_cases hlt : j < Module.finrank ℝ W + k - d
  · exact rankStratum_eq_empty_of_lt W (Or.inl hlt)
  · exact rankStratum_eq_empty_of_lt W (Or.inr (hnot (Nat.le_of_not_lt hlt)))

section PrivateChartHelpers
variable {k d : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}

private noncomputable def adaptedAmbChart
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) :
    OpenPartialHomeomorph (WithGap ℝ k d) (EuclideanSpace ℝ (Fin (k * (d - k)))) :=
  Classical.choose (exists_adapted_chart_rankStratum hfeas x.2)

private noncomputable def adaptedAmbSubspace
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : Submodule ℝ (EuclideanSpace ℝ (Fin (k * (d - k)))) :=
  Classical.choose (Classical.choose_spec (exists_adapted_chart_rankStratum hfeas x.2))

private lemma adaptedAmb_spec
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : x.1 ∈ (adaptedAmbChart hfeas x).source ∧
    Module.finrank ℝ (adaptedAmbSubspace hfeas x) =
      k * (d - k) - (Module.finrank ℝ W - j) * (k - j) ∧
    (adaptedAmbChart hfeas x) '' ((adaptedAmbChart hfeas x).source ∩ rankStratum (k := k) W j) =
      (adaptedAmbChart hfeas x).target ∩ (adaptedAmbSubspace hfeas x : Set _) ∧ (∀ (hkd : k ≤ d),
      (withGapIsometryEquivOfLe hkd).symm.toHomeomorph.transOpenPartialHomeomorph
          (adaptedAmbChart hfeas x) ∈
        IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k)))) ⊤
          (WithGap ℝ k (k + (d - k)))) := by
  have h := Classical.choose_spec
    (Classical.choose_spec (exists_adapted_chart_rankStratum hfeas x.2))
  exact ⟨h.1, h.2.1, h.2.2.1, fun hkd ↦ (h.2.2.2.2.2 hkd).1⟩

private noncomputable def adaptedSubspaceIso
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : adaptedAmbSubspace hfeas x ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))) :=
  ((stdOrthonormalBasis ℝ (adaptedAmbSubspace hfeas x)).reindex
    (finCongr (adaptedAmb_spec hfeas x).2.1)).repr

private noncomputable def adaptedProjCLM
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : EuclideanSpace ℝ (Fin (k * (d - k))) →L[ℝ]
      EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))) :=
  (adaptedSubspaceIso hfeas x).toLinearIsometry.toContinuousLinearMap ∘L
    (adaptedAmbSubspace hfeas x).orthogonalProjectionOnto

private noncomputable def adaptedInclCLM
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) :
    EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))) →L[ℝ]
      EuclideanSpace ℝ (Fin (k * (d - k))) :=
  (adaptedAmbSubspace hfeas x).subtypeL ∘L
    (adaptedSubspaceIso hfeas x).symm.toLinearIsometry.toContinuousLinearMap

private lemma adaptedInclCLM_injective
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : Function.Injective (adaptedInclCLM hfeas x) :=
  (Submodule.injective_subtype _).comp (adaptedSubspaceIso hfeas x).symm.injective

end PrivateChartHelpers

private lemma classical_dite_pos {α : Type*} {p : Prop} (hp : p) (t : p → α) (e : ¬p → α) :
    @dite α p (Classical.propDecidable p) t e = t hp := by
  by_cases h : p
  · simp [dite_eq_left h]
  · exact absurd hp h

private noncomputable def rankStratumChartTarget {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) :
    Set (EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) :=
  adaptedSubspaceIso hfeas x ''
    ((Subtype.val : adaptedAmbSubspace hfeas x → EuclideanSpace ℝ (Fin (k * (d - k)))) ⁻¹'
      (adaptedAmbChart hfeas x).target)

/-- Canonical pivot-flattening chart on `rankStratum (k := k) W j` around a point `x`, valued in
`EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))`. -/
noncomputable def rankStratumChart {k d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ)
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : OpenPartialHomeomorph (rankStratum (k := k) W j)
      (EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) :=
  let ψ := adaptedAmbChart hfeas x; let E := adaptedAmbSubspace hfeas x
  let e := adaptedSubspaceIso hfeas x; let πE := adaptedProjCLM hfeas x
  let ιE := adaptedInclCLM hfeas x
  let tgt := rankStratumChartTarget hfeas x
  have hspec := adaptedAmb_spec hfeas x
  have hπ_eq : ∀ v (hv : v ∈ E), πE v = e ⟨v, hv⟩ := fun v hv ↦ by
    dsimp only [πE, adaptedProjCLM, e]; apply congrArg e; apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr hv
  have hι_e : ∀ (v : E), ιE (e v) = v.1 := fun v ↦ by simp [ιE, adaptedInclCLM, E, e]
  have hmem_stratum : ∀ u ∈ tgt, ψ.symm (ιE u) ∈ rankStratum (k := k) W j := by
    rintro u ⟨v, hv_tgt, rfl⟩; have hv_mem : v.1 ∈ ψ.target ∩ (E : Set _) := ⟨hv_tgt, v.2⟩
    rw [← hspec.2.2.1] at hv_mem; obtain ⟨y, ⟨hy_src, hy_W⟩, hy_eq⟩ := hv_mem
    rw [hι_e, ← hy_eq, ψ.left_inv hy_src]; exact hy_W
  { toFun := fun y ↦ πE (ψ y.1)
    invFun := fun u ↦ @dite _ (u ∈ tgt) (Classical.propDecidable _)
      (fun hu ↦ ⟨ψ.symm (ιE u), hmem_stratum u hu⟩) (fun _ ↦ x)
    source := (Subtype.val : rankStratum (k := k) W j → WithGap ℝ k d) ⁻¹' ψ.source
    target := tgt
    map_source' := fun y hy ↦ by
      have hy_im : ψ y.1 ∈ ψ.target ∩ (E : Set _) := hspec.2.2.1 ▸ ⟨y.1, ⟨hy, y.2⟩, rfl⟩
      exact ⟨⟨ψ y.1, hy_im.2⟩, hy_im.1, (hπ_eq (ψ y.1) hy_im.2).symm⟩
    map_target' := fun u hu ↦ by
      rw [classical_dite_pos hu]; obtain ⟨v, hv_tgt, rfl⟩ := hu
      change ψ.symm (ιE (e v)) ∈ ψ.source; rw [hι_e]; exact ψ.map_target hv_tgt
    left_inv' := fun y hy ↦ by
      have hy_im : ψ y.1 ∈ ψ.target ∩ (E : Set _) := hspec.2.2.1 ▸ ⟨y.1, ⟨hy, y.2⟩, rfl⟩
      have hu : πE (ψ y.1) ∈ tgt := ⟨⟨ψ y.1, hy_im.2⟩, hy_im.1, (hπ_eq (ψ y.1) hy_im.2).symm⟩
      rw [classical_dite_pos hu]; apply Subtype.ext; dsimp only
      rw [hπ_eq _ hy_im.2, hι_e, ψ.left_inv hy]
    right_inv' := fun u hu ↦ by
      rw [classical_dite_pos hu]; obtain ⟨v, hv_tgt, rfl⟩ := hu
      change πE (ψ (ψ.symm (ιE (e v)))) = e v
      rw [hι_e, ψ.right_inv hv_tgt, hπ_eq v.1 v.2]
    open_source := ψ.open_source.preimage continuous_subtype_val
    open_target := by
      have heq : tgt = e.toHomeomorph.symm ⁻¹'
          ((Subtype.val : E → EuclideanSpace ℝ (Fin (k * (d - k)))) ⁻¹' ψ.target) := by
        ext u; simp only [tgt, rankStratumChartTarget, Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨v, hv, rfl⟩; simpa [e] using hv,
          fun hu ↦ ⟨e.symm u, by simpa [e] using hu, e.apply_symm_apply u⟩⟩
      rw [heq]; exact (ψ.open_target.preimage continuous_subtype_val).preimage
        e.toHomeomorph.symm.continuous
    continuousOn_toFun := πE.continuous.continuousOn.comp
      (ψ.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy ↦ hy))
      (fun _ _ ↦ Set.mem_univ _)
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]; refine continuous_induced_rng.2 ?_
      rw [show (Subtype.val ∘ tgt.domRestrict
          (fun u ↦ @dite _ (u ∈ tgt) (Classical.propDecidable _)
            (fun hu ↦ ⟨ψ.symm (ιE u), hmem_stratum u hu⟩) (fun _ ↦ x))) =
          fun u : tgt ↦ ψ.symm (ιE u.1) from funext fun u ↦ by
        dsimp only [Function.comp_apply, Set.domRestrict]; rw [classical_dite_pos u.2]]
      refine ψ.continuousOn_symm.comp_continuous (ιE.continuous.comp continuous_subtype_val) ?_
      rintro ⟨u, ⟨v, hv_tgt, rfl⟩⟩; rw [hι_e]; exact hv_tgt }

private lemma rankStratumChart_symm_apply_coe {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    {hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k}
    {x : rankStratum (k := k) W j} {u} (hu : u ∈ (rankStratumChart W j hfeas x).target) :
    ((rankStratumChart W j hfeas x).symm u).1 =
      (adaptedAmbChart hfeas x).symm (adaptedInclCLM hfeas x u) := by
  have hu' : u ∈ rankStratumChartTarget hfeas x := hu
  dsimp only [rankStratumChart, OpenPartialHomeomorph.symm]
  exact congrArg Subtype.val (classical_dite_pos hu' _ _)

/-- Every point `x : rankStratum W j` lies in the source of its canonical chart
`rankStratumChart W j hfeas x`. -/
theorem mem_rankStratumChart_source {k d : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : x ∈ (rankStratumChart W j hfeas x).source :=
  (adaptedAmb_spec hfeas x).1

/-- Smooth Euclidean `ChartedSpace` structure of dimension
`k * (d - k) - (Module.finrank ℝ W - j) * (k - j)` on the rank-`j` stratum `rankStratum W j`. -/
noncomputable instance instChartedSpaceRankStratum {k d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) : ChartedSpace
      (EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))))
      (rankStratum (k := k) W j) where
  atlas := Set.range fun x : rankStratum (k := k) W j ↦
    rankStratumChart W j ((nonempty_rankStratum_iff W j).mp ⟨x.1, x.2⟩) x
  chartAt x := rankStratumChart W j ((nonempty_rankStratum_iff W j).mp ⟨x.1, x.2⟩) x
  mem_chart_source x := mem_rankStratumChart_source ((nonempty_rankStratum_iff W j).mp ⟨x.1, x.2⟩) x
  chart_mem_atlas x := ⟨x, rfl⟩

private lemma chartAt_rankStratum_eq {k d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ)
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) :
    chartAt (EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) x =
      rankStratumChart W j hfeas x := rfl

private lemma rankStratumChart_mem_maximalAtlas {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
    (x : rankStratum (k := k) W j) : rankStratumChart W j hfeas x ∈ IsManifold.maximalAtlas
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) ⊤
        (rankStratum (k := k) W j) := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))))
  have hkd : k ≤ d := hkd_of_feasible hfeas; have hdir : ∀ (a b : rankStratum (k := k) W j)
      (ha : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)
      (hb : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k),
      ContDiffOn ℝ ⊤ (rankStratumChart W j hb b ∘ (rankStratumChart W j ha a).symm)
        ((rankStratumChart W j ha a).target ∩
          (rankStratumChart W j ha a).symm ⁻¹' (rankStratumChart W j hb b).source) := by
    intro a b ha hb; let ambE := withGapIsometryEquivOfLe hkd
    let φa := ambE.symm.toHomeomorph.transOpenPartialHomeomorph (adaptedAmbChart ha a)
    let φb := ambE.symm.toHomeomorph.transOpenPartialHomeomorph (adaptedAmbChart hb b)
    have htab0 : ContDiffOn ℝ ⊤ (φb ∘ φa.symm) (φa.target ∩ φa.symm ⁻¹' φb.source) :=
      contDiffOn_of_contMDiffOn_eucl
        (ContMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas ((adaptedAmb_spec hb b).2.2.2 hkd))
          ((contMDiffOn_symm_of_mem_maximalAtlas ((adaptedAmb_spec ha a).2.2.2 hkd)).mono
            Set.inter_subset_left) fun _ hu ↦ hu.2)
    have htab : ContDiffOn ℝ ⊤ (adaptedAmbChart hb b ∘ (adaptedAmbChart ha a).symm)
        ((adaptedAmbChart ha a).target ∩
          (adaptedAmbChart ha a).symm ⁻¹' (adaptedAmbChart hb b).source) := by
      have hfn : (adaptedAmbChart hb b ∘ (adaptedAmbChart ha a).symm) = (φb ∘ φa.symm) :=
        funext fun u ↦ by
          change adaptedAmbChart hb b ((adaptedAmbChart ha a).symm u) =
            adaptedAmbChart hb b (ambE.symm (ambE ((adaptedAmbChart ha a).symm u)))
          rw [ambE.symm_apply_apply]
      have hset : ((adaptedAmbChart ha a).target ∩
            (adaptedAmbChart ha a).symm ⁻¹' (adaptedAmbChart hb b).source) =
          (φa.target ∩ φa.symm ⁻¹' φb.source) := by
        ext u; simp [φa, φb, Homeomorph.transOpenPartialHomeomorph]
      rw [hfn, hset]
      exact htab0
    refine ContDiffOn.congr ((adaptedProjCLM hb b).contDiff.comp_contDiffOn
        (htab.comp (adaptedInclCLM ha a).contDiff.contDiffOn fun u hu ↦ ?_)) fun u hu ↦ ?_
    · obtain ⟨v, hv_tgt, rfl⟩ := hu.1
      have hv_eq : adaptedInclCLM ha a (adaptedSubspaceIso ha a v) = v.1 := by simp [adaptedInclCLM]
      have hu_src := hu.2
      have hsymm := (rankStratumChart_symm_apply_coe (u := adaptedSubspaceIso ha a v)
        ⟨v, hv_tgt, rfl⟩).trans (congrArg _ hv_eq)
      change ((rankStratumChart W j ha a).symm (adaptedSubspaceIso ha a v)).1 ∈
        (adaptedAmbChart hb b).source at hu_src
      rw [hsymm] at hu_src; exact ⟨hv_eq.symm ▸ hv_tgt, by simpa [hv_eq] using hu_src⟩
    · change adaptedProjCLM hb b ((adaptedAmbChart hb b) ((rankStratumChart W j ha a).symm u).1) = _
      rw [rankStratumChart_symm_apply_coe hu.1]; rfl
  rw [IsManifold.mem_maximalAtlas_iff]; rintro e ⟨y, rfl⟩
  simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid, I] using
    ⟨⟨hdir _ _ _ _, hdir _ _ _ _⟩, hdir _ _ _ _, hdir _ _ _ _⟩

/-- `rankStratum (k := k) W j` is a `C^∞` smooth manifold modeled on
`EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))`. -/
instance instIsManifoldRankStratum {k d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) : IsManifold
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) ⊤
      (rankStratum (k := k) W j) where
  compatible := by
    rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩; exact (contDiffGroupoid ⊤ _).compatible_of_mem_maximalAtlas
      (rankStratumChart_mem_maximalAtlas ((nonempty_rankStratum_iff W j).mp ⟨x.1, x.2⟩) x)
      (rankStratumChart_mem_maximalAtlas ((nonempty_rankStratum_iff W j).mp ⟨y.1, y.2⟩) y)

/-- The canonical inclusion `Subtype.val : rankStratum (k := k) W j → WithGap ℝ k d` is a
topological embedding. -/
theorem isEmbedding_subtypeVal_rankStratum {k d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    IsEmbedding (Subtype.val : rankStratum (k := k) W j → WithGap ℝ k d) :=
  IsEmbedding.subtypeVal

private lemma contDiffAt_chart_comp_symm {M H : Type*} [TopologicalSpace M]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H M]
    {φ₁ φ₂ : OpenPartialHomeomorph M H} (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, H) ⊤ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, H) ⊤ M)
    {p : M} (hp₁ : p ∈ φ₁.source) (hp₂ : p ∈ φ₂.source) :
    ContDiffAt ℝ ⊤ (φ₂.extend 𝓘(ℝ, H) ∘ (φ₁.extend 𝓘(ℝ, H)).symm) (φ₁.extend 𝓘(ℝ, H) p) := by
  have hopen : IsOpen (φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source) :=
    φ₁.continuousOn_symm.isOpen_inter_preimage φ₁.open_target φ₂.open_source
  have hmem : φ₁.extend 𝓘(ℝ, H) p ∈ φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source :=
    ⟨φ₁.map_source hp₁, by change φ₁.symm (φ₁ p) ∈ φ₂.source; rw [φ₁.left_inv hp₁]; exact hp₂⟩
  have h0 : ContDiffOn ℝ ⊤ (φ₂ ∘ φ₁.symm) (φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source) := by
    simpa using (contMDiffOn_iff.mp (ContMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hφ₂)
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ₁).mono Set.inter_subset_left) fun _ hu ↦ hu.2)).2
  rw [show (φ₂.extend 𝓘(ℝ, H) ∘ (φ₁.extend 𝓘(ℝ, H)).symm) = (φ₂ ∘ φ₁.symm) from
    funext fun u ↦ by simp [OpenPartialHomeomorph.extend]]
  exact h0.contDiffAt (hopen.mem_nhds hmem)

private lemma adapted_chart_transition_fderiv {k d : ℕ} (hkd : k ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) (x : rankStratum (k := k) W j) :
    let ambE := withGapIsometryEquivOfLe hkd
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))))
    let I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k))))
    let f : rankStratum (k := k) W j → WithGap ℝ k (k + (d - k)) := fun V ↦ ambE V.1
    ∃ L : EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))) →L[ℝ]
      EuclideanSpace ℝ (Fin (k * (d - k))), Function.Injective L ∧
      ContDiffWithinAt ℝ ⊤ (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm)
        (Set.range I) (extChartAt I x x) ∧
      HasFDerivAt (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) L (extChartAt I x x) := by
  intro ambE I I' f
  have hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k :=
    (nonempty_rankStratum_iff W j).mp ⟨x.1, x.2⟩
  let φx := ambE.symm.toHomeomorph.transOpenPartialHomeomorph (adaptedAmbChart hfeas x)
  have hφx : φx ∈ IsManifold.maximalAtlas I' ⊤ (WithGap ℝ k (k + (d - k))) :=
    (adaptedAmb_spec hfeas x).2.2.2 hkd
  have hfx_src : ambE x.1 ∈ φx.source := by
    change ambE.symm (ambE x.1) ∈ (adaptedAmbChart hfeas x).source
    rw [ambE.symm_apply_apply]; exact (adaptedAmb_spec hfeas x).1
  let ψc := chartAt (EuclideanSpace ℝ (Fin (k * (d - k)))) (ambE x.1)
  have hψc : ψc ∈ IsManifold.maximalAtlas I' ⊤ (WithGap ℝ k (k + (d - k))) :=
    IsManifold.chart_mem_maximalAtlas (ambE x.1)
  let e_cod := φx.extend I'; let e_amb := extChartAt I' (ambE x.1); let e_dom := extChartAt I x
  let g := e_amb ∘ e_cod.symm; let g_inv := e_cod ∘ e_amb.symm
  have hg_smooth : ContDiffAt ℝ ⊤ g (e_cod (ambE x.1)) :=
    contDiffAt_chart_comp_symm hφx hψc hfx_src (mem_chart_source _ _)
  have hginv_smooth : ContDiffAt ℝ ⊤ g_inv (e_amb (ambE x.1)) :=
    contDiffAt_chart_comp_symm hψc hφx (mem_chart_source _ _) hfx_src
  have hleft_inv : (g_inv ∘ g) =ᶠ[𝓝 (e_cod (ambE x.1))] id :=
    Filter.eventuallyEq_of_mem
      ((φx.continuousOn_symm.isOpen_inter_preimage φx.open_target ψc.open_source).mem_nhds
        ⟨φx.map_source hfx_src, by
          change φx.symm (φx (ambE x.1)) ∈ ψc.source
          rw [φx.left_inv hfx_src]; exact mem_chart_source _ _⟩)
      fun u hu ↦ by
        change φx (ψc.symm (ψc (φx.symm u))) = u; rw [ψc.left_inv hu.2, φx.right_inv hu.1]
  have hg_val : g (e_cod (ambE x.1)) = e_amb (ambE x.1) := by
    change e_amb (φx.symm (φx (ambE x.1))) = e_amb (ambE x.1); rw [φx.left_inv hfx_src]
  have hid_eq : (fderiv ℝ g_inv (g (e_cod (ambE x.1)))).comp (fderiv ℝ g (e_cod (ambE x.1))) =
      ContinuousLinearMap.id ℝ _ :=
    ((HasFDerivAt.comp (e_cod (ambE x.1))
      (hg_val ▸ (hginv_smooth.differentiableAt (by simp)).hasFDerivAt)
      ((hg_smooth.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq
      hleft_inv.symm).unique (hasFDerivAt_id _)
  have hdg_inj : Function.Injective (fderiv ℝ g (e_cod (ambE x.1))) :=
    Function.LeftInverse.injective fun v ↦ by
      have hv := congrArg (fun L ↦ L v) hid_eq; simpa using hv
  have hleft_dom : e_dom.symm (e_dom x) = x := e_dom.left_inv (by simp [e_dom, extChartAt])
  have hsrc_nhds : (e_dom.symm ⁻¹' (f ⁻¹' φx.source)) ∈ 𝓝 (e_dom x) := by
    refine ((continuousOn_extChartAt_symm x).continuousAt
      (extChartAt_target_mem_nhds x)).preimage_mem_nhds
      ((φx.open_source.preimage (ambE.continuous.comp continuous_subtype_val)).mem_nhds ?_)
    rw [hleft_dom]; exact hfx_src
  have hcod_eq : (e_cod ∘ f ∘ e_dom.symm) =ᶠ[𝓝 (e_dom x)] adaptedInclCLM hfeas x := by
    refine Filter.eventuallyEq_of_mem (Filter.inter_mem (extChartAt_target_mem_nhds x) hsrc_nhds)
      fun u hu ↦ ?_
    have hu_tgt : u ∈ (rankStratumChart W j hfeas x).target := by
      have h1 := hu.1; rw [extChartAt_target] at h1
      have h1' : u ∈ (chartAt (EuclideanSpace ℝ
          (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) x).target := by
        simpa [I] using h1.1
      rwa [chartAt_rankStratum_eq W j hfeas x] at h1'
    have he_symm : e_dom.symm u = (rankStratumChart W j hfeas x).symm u := by
      have hs : e_dom.symm u = (chartAt (EuclideanSpace ℝ
          (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) x).symm u := by
        simp [e_dom, extChartAt, OpenPartialHomeomorph.extend, I]
      rwa [chartAt_rankStratum_eq W j hfeas x] at hs
    have hsymm : (e_dom.symm u).1 = (adaptedAmbChart hfeas x).symm (adaptedInclCLM hfeas x u) := by
      rw [he_symm]; exact rankStratumChart_symm_apply_coe hu_tgt
    change (adaptedAmbChart hfeas x) (ambE.symm (ambE (e_dom.symm u).1)) = _
    rw [ambE.symm_apply_apply, hsymm]; refine (adaptedAmbChart hfeas x).right_inv ?_
    obtain ⟨v, hv_tgt, rfl⟩ := hu_tgt
    rwa [show adaptedInclCLM hfeas x (adaptedSubspaceIso hfeas x v) = v.1 by simp [adaptedInclCLM]]
  have heq_chart : (e_amb ∘ f ∘ e_dom.symm) =ᶠ[𝓝 (e_dom x)] (g ∘ adaptedInclCLM hfeas x) := by
    filter_upwards [hcod_eq, hsrc_nhds] with u hu1 hu2
    rw [Function.comp_apply, Function.comp_apply, show e_amb (f (e_dom.symm u)) =
      g (e_cod (f (e_dom.symm u))) by
        change _ = e_amb (φx.symm (φx (f (e_dom.symm u)))); rw [φx.left_inv hu2]]
    exact congrArg g hu1
  have hι_val : adaptedInclCLM hfeas x (e_dom x) = e_cod (ambE x.1) := by
    have h0 := hcod_eq.self_of_nhds; simp only [Function.comp_apply, hleft_dom] at h0; exact h0.symm
  have hcomp_smooth : ContDiffAt ℝ ⊤ (g ∘ adaptedInclCLM hfeas x) (e_dom x) :=
    (hι_val ▸ hg_smooth).comp (e_dom x) (adaptedInclCLM hfeas x).contDiff.contDiffAt
  have hf_fderiv : HasFDerivAt (e_amb ∘ f ∘ e_dom.symm)
      ((fderiv ℝ g (e_cod (ambE x.1))).comp (adaptedInclCLM hfeas x)) (e_dom x) :=
    (HasFDerivAt.comp (e_dom x) (hι_val ▸ (hg_smooth.differentiableAt (by simp)).hasFDerivAt)
      ((adaptedInclCLM hfeas x).hasFDerivAt (x := e_dom x))).congr_of_eventuallyEq heq_chart
  exact ⟨(fderiv ℝ g (e_cod (ambE x.1))).comp (adaptedInclCLM hfeas x),
    hdg_inj.comp (adaptedInclCLM_injective hfeas x),
    (hcomp_smooth.congr_of_eventuallyEq heq_chart).contDiffWithinAt, hf_fderiv⟩

/-- For `k ≤ d`, the inclusion of `rankStratum (k := k) W j` into `WithGap ℝ k (k + (d - k))`
via `withGapIsometryEquivOfLe hkd` is `C^∞` smooth. -/
theorem contMDiff_withGapIsometryEquivOfLe_subtypeVal_rankStratum {k d : ℕ} (hkd : k ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) : ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k)))) ⊤
      (fun V : rankStratum (k := k) W j ↦ withGapIsometryEquivOfLe hkd V.1) := by
  intro x; rw [contMDiffAt_iff]
  obtain ⟨_, _, hcont, _⟩ := adapted_chart_transition_fderiv hkd W j x
  exact ⟨(withGapIsometryEquivOfLe hkd).continuous.continuousAt.comp
    continuous_subtype_val.continuousAt, hcont⟩

/-- At every point `x`, the differential of the inclusion
`fun V : rankStratum (k := k) W j ↦ withGapIsometryEquivOfLe hkd V.1` is injective (smooth
immersion). -/
theorem injective_mfderiv_withGapIsometryEquivOfLe_subtypeVal_rankStratum {k d : ℕ} (hkd : k ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (j : ℕ) (x : rankStratum (k := k) W j) :
    Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j))))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k))))
        (fun V : rankStratum (k := k) W j ↦ withGapIsometryEquivOfLe hkd V.1) x) := by
  obtain ⟨L, hLinj, _, hfd⟩ := adapted_chart_transition_fderiv hkd W j x
  have hmf := ((contMDiff_withGapIsometryEquivOfLe_subtypeVal_rankStratum hkd W j
    x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [show Set.range
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k * (d - k) - (Module.finrank ℝ W - j) * (k - j)))) =
    Set.univ by simp, hasFDerivWithinAt_univ] at hmf
  have heq := hmf.unique hfd; intro v₁ v₂ hv
  exact (tangentSpaceCastModel _ x).injective (hLinj (by rw [← heq]; simp [hv]))

private lemma contMDiff_withGapIsometryEquivOfLe_symm {r q : ℕ} (hkd : r ≤ r + q) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * (r + q - r))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤ (withGapIsometryEquivOfLe hkd).symm := by
  suffices h : ∀ (m : ℕ) (hm : m = q) (e : WithGap ℝ r (r + m) ≃ᵢ WithGap ℝ r (r + q)),
      (∀ x, e x = toWithGap (mapLinearIsometryEquiv
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show r + m = r + q by omega)))
        (ofWithGap x))) → ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (r * m)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤ e by
    refine h (r + q - r) (Nat.add_sub_cancel_left r q)
      (withGapIsometryEquivOfLe hkd).symm fun x ↦ ?_
    apply (withGapIsometryEquivOfLe hkd).injective
    rw [(withGapIsometryEquivOfLe hkd).apply_symm_apply]
    change x = toWithGap ((mapLinearIsometryEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (show r + q = r + (r + q - r) by omega))))
      (ofWithGap (toWithGap (mapLinearIsometryEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (show r + (r + q - r) = r + q by omega))) (ofWithGap x)))))
    rw [ofWithGap_toWithGap, mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply,
      ← mapLinearIsometry_comp, show ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (show r + q = r + (r + q - r) by omega))).toLinearIsometry.comp
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (show r + (r + q - r) = r + q by omega))).toLinearIsometry) =
        LinearIsometry.id by ext i; simp, mapLinearIsometry_id, toWithGap_ofWithGap]
  intro m hm e he; subst hm
  rw [show (e : WithGap ℝ r (r + m) → WithGap ℝ r (r + m)) =
      withGapMapLinearIsometryEquiv (r := r) (LinearIsometryEquiv.refl ℝ _) from funext fun V ↦ by
    rw [he]; simp only [withGapMapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply]
    rw [show (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (show r + m = r + m by rfl))).toLinearIsometry =
      (LinearIsometryEquiv.refl ℝ _).toLinearIsometry by ext i; simp]]
  exact contMDiff_withGapMapLinearIsometryEquiv _

/-- For ambient dimension `r + q`, `Subtype.val : rankStratum (k := r) W j → WithGap ℝ r (r + q)`
is `C^∞` smooth. -/
theorem contMDiff_subtypeVal_rankStratum {r q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (r + q)))) (j : ℕ) : ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin (r * (r + q - r) - (Module.finrank ℝ W - j) * (r - j))))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (r * q))) ⊤
      (Subtype.val : rankStratum (k := r) W j → WithGap ℝ r (r + q)) := by
  have hkd : r ≤ r + q := Nat.le_add_right r q
  rw [show (Subtype.val : rankStratum (k := r) W j → WithGap ℝ r (r + q)) =
      (withGapIsometryEquivOfLe hkd).symm ∘
        (fun V : rankStratum (k := r) W j ↦ withGapIsometryEquivOfLe hkd V.1) by ext V; simp]
  intro x; exact (contMDiff_withGapIsometryEquivOfLe_symm hkd _).comp x
    (contMDiff_withGapIsometryEquivOfLe_subtypeVal_rankStratum hkd W j x)

/-- Exact Hausdorff and packing dimensions of `rankStratum W j` in the feasible range. -/
theorem dimH_and_packingDim_rankStratum {k d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k) :
    dimH (rankStratum (k := k) W j) = ↑(k * (d - k) - (Module.finrank ℝ W - j) * (k - j)) ∧
      Metric.packingDim (rankStratum (k := k) W j) =
        ↑(k * (d - k) - (Module.finrank ℝ W - j) * (k - j)) := by
  have hne : (rankStratum (k := k) W j).Nonempty := (nonempty_rankStratum_iff W j).mpr hfeas
  have hsc : SecondCountableTopology (WithGap ℝ k d) := withGapHomeomorph.secondCountableTopology
  refine Metric.dimH_and_packingDim_eq_of_locally_biLipschitz_subspace
    (d := k * (d - k)) (m := k * (d - k) - (Module.finrank ℝ W - j) * (k - j)) hne ?_
  intro V₀ hV₀; obtain ⟨ψ, E, hV₀_src, hE_dim, himg, hLip, hbilip, _⟩ :=
    exists_adapted_chart_rankStratum hfeas hV₀
  exact ⟨ψ, E, hV₀_src, hE_dim, himg, hLip, hbilip⟩

/-- Exact Hausdorff dimension of `rankStratum W j` when
`Module.finrank ℝ W + k - d ≤ j ≤ min (Module.finrank ℝ W) k`. -/
theorem dimH_rankStratum {k d : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k) :
    dimH (rankStratum (k := k) W j) = ↑(k * (d - k) - (Module.finrank ℝ W - j) * (k - j)) :=
  (dimH_and_packingDim_rankStratum hfeas).1

/-- Exact packing dimension of `rankStratum W j` when
`Module.finrank ℝ W + k - d ≤ j ≤ min (Module.finrank ℝ W) k`. -/
theorem packingDim_rankStratum {k d : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {j : ℕ}
    (hfeas : Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k) :
    Metric.packingDim (rankStratum (k := k) W j) =
      ↑(k * (d - k) - (Module.finrank ℝ W - j) * (k - j)) :=
  (dimH_and_packingDim_rankStratum hfeas).2

/-- Outside the feasible range, `rankStratum W j` is empty and has Hausdorff dimension `0`. -/
theorem dimH_rankStratum_of_not_feasible {k d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {j : ℕ}
    (hnot : ¬(Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)) :
    dimH (rankStratum (k := k) W j) = 0 := by rw [empty_of_not_feasible hnot, dimH_empty]

/-- Outside the feasible range, `rankStratum W j` is empty and has packing dimension `0`. -/
theorem packingDim_rankStratum_of_not_feasible {k d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {j : ℕ}
    (hnot : ¬(Module.finrank ℝ W + k - d ≤ j ∧ j ≤ min (Module.finrank ℝ W) k)) :
    Metric.packingDim (rankStratum (k := k) W j) = 0 := by
  rw [empty_of_not_feasible hnot, Metric.packingDim_empty]

private lemma dim_subspace_le_orthogonal_line_nat {k d : ℕ} (hkd : k < d) :
    k * (d - k) - (1 - 0) * (k - 0) = k * (d - 1 - k) := by
  simp only [Nat.sub_zero, one_mul]
  have hle : k ≤ k * (d - k) := Nat.le_mul_of_pos_right k (by omega)
  zify [show 1 ≤ d by omega, show k ≤ d - 1 by omega, show k ≤ d by omega, hle]; ring

/-- Hausdorff dimension of the hyperplane-contained Grassmannian locus
`{V : WithGap ℝ k d | (ofWithGap V).toEuclidean ≤ Lᗮ}` for a line `L` (`dim L = 1`) and `k < d`. -/
theorem dimH_subspace_le_orthogonal_line {k d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hL : Module.finrank ℝ L = 1) (hkd : k < d) :
    dimH {V : WithGap ℝ k d | (ofWithGap V).toEuclidean ≤ Lᗮ} = ↑(k * (d - 1 - k)) := by
  have hfeas : Module.finrank ℝ L + k - d ≤ 0 ∧ 0 ≤ min (Module.finrank ℝ L) k := by rw [hL]; omega
  rw [← rankStratum_zero_eq L, dimH_rankStratum hfeas, hL, dim_subspace_le_orthogonal_line_nat hkd]

/-- Packing dimension of the hyperplane-contained Grassmannian locus
`{V : WithGap ℝ k d | (ofWithGap V).toEuclidean ≤ Lᗮ}` for a line `L` (`dim L = 1`) and `k < d`. -/
theorem packingDim_subspace_le_orthogonal_line {k d : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hL : Module.finrank ℝ L = 1) (hkd : k < d) :
    Metric.packingDim {V : WithGap ℝ k d | (ofWithGap V).toEuclidean ≤ Lᗮ} =
      ↑(k * (d - 1 - k)) := by
  have hfeas : Module.finrank ℝ L + k - d ≤ 0 ∧ 0 ≤ min (Module.finrank ℝ L) k := by rw [hL]; omega
  rw [← rankStratum_zero_eq L, packingDim_rankStratum hfeas, hL,
    dim_subspace_le_orthogonal_line_nat hkd]

end SubmanifoldAndDimensions

end TauCeti.finiteGrassmannian
