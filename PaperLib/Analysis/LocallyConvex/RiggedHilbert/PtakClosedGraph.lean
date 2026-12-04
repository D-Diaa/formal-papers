/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.OpenMapping.Ptak
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator

/-!
# Pták's Closed-Graph Theorem, Barrelled Quadratic Seminorms, and Biorthogonal Projectors

This module develops four reusable pillars for locally convex and Hilbert spaces under standard
Lean axioms: Hilbert B-completeness (`PaperLib.InnerProductSpace.instPtakSpace`), Pták's
closed-graph theorem and injective postcomposition criteria
(`PaperLib.LinearMap.continuous_of_isClosed_graph_ptak`,
`PaperLib.LinearMap.continuous_of_continuous_comp`), positive-semidefinite quadratic seminorms and
their continuity on barrelled spaces (`PaperLib.WeakDual.quadraticSeminorm`,
`PaperLib.WeakDual.continuous_quadraticSeminorm`), and finite-rank biorthogonal systems,
complementary oblique projectors, and barrelled retracts (`PaperLib.WeakDual.IsBiorthogonal`,
`PaperLib.WeakDual.obliqueProj`, `PaperLib.WeakDual.dualObliqueProj`,
`PaperLib.BarrelledSpace.of_retract`).

## Main definitions

- `PaperLib.WeakDual.quadraticSeminorm`: quadratic seminorm `x ↦ √(B x x)` on `E` induced by a
  positive-semidefinite continuous linear map `B : E →L[ℝ] WeakDual ℝ E`.
- `PaperLib.WeakDual.evalCLM`: pointwise evaluation at `x : E` as a continuous linear functional
  on `WeakDual 𝕜 E`.
- `PaperLib.WeakDual.IsBiorthogonal`: biorthogonality predicate for a dual family
  `p : ι → WeakDual 𝕜 E` and a primal family `φ : ι → E`.
- `PaperLib.WeakDual.rankSumDual`, `PaperLib.WeakDual.rankSumPrimal`: finite-rank dual and
  primal summation operators associated with families in `WeakDual 𝕜 E` and `E`.
- `PaperLib.WeakDual.obliqueProj`, `PaperLib.WeakDual.dualObliqueProj`: primal and dual
  continuous linear oblique projectors induced by `(p, φ)`.

## Main results

- `PaperLib.StrongDual.IsAlmostWeakStarClosed.isClosed`,
  `PaperLib.InnerProductSpace.instPtakSpace`: norm-closedness of almost weak-$*$ closed subsets
  of `StrongDual 𝕜 E` and Pták B-completeness of Hilbert spaces.
- `PaperLib.LinearMap.continuous_of_isClosed_graph_ptak`,
  `PaperLib.LinearMap.isClosed_graph_of_continuous_comp`,
  `PaperLib.LinearMap.continuous_of_continuous_comp`: Pták's closed-graph theorem from a
  barrelled locally convex space into a Pták space and injective postcomposition criteria.
- `PaperLib.WeakDual.sq_add_apply_le_four_mul`,
  `PaperLib.WeakDual.abs_add_apply_le_two_mul_sqrt`,
  `PaperLib.WeakDual.abs_apply_le_sqrt_mul_sqrt`, `PaperLib.WeakDual.quadraticSeminorm_sq`,
  `PaperLib.WeakDual.quadraticSeminorm_polarization`,
  `PaperLib.WeakDual.quadraticSeminorm_polarization_of_symm`,
  `PaperLib.WeakDual.lowerSemicontinuous_quadraticSeminorm`,
  `PaperLib.WeakDual.continuous_quadraticSeminorm`: Cauchy–Schwarz inequalities, polarization,
  lower semicontinuity, and barrelled continuity of `PaperLib.WeakDual.quadraticSeminorm`.
- `PaperLib.WeakDual.IsBiorthogonal.linearIndependent_left`,
  `PaperLib.WeakDual.IsBiorthogonal.linearIndependent_right`,
  `PaperLib.WeakDual.exists_isBiorthogonal`, `PaperLib.WeakDual.obliqueProj_comp_self`,
  `PaperLib.WeakDual.dualObliqueProj_comp_self`, `PaperLib.WeakDual.ker_obliqueProj`,
  `PaperLib.WeakDual.range_obliqueProj`, `PaperLib.WeakDual.isCompl_obliqueProj`,
  `PaperLib.WeakDual.ker_dualObliqueProj`, `PaperLib.WeakDual.range_dualObliqueProj`,
  `PaperLib.WeakDual.isCompl_dualObliqueProj`: linear independence, existence of finite
  biorthogonal families, idempotence, and direct-sum decompositions.
- `PaperLib.BarrelledSpace.of_retract`,
  `PaperLib.WeakDual.IsBiorthogonal.barrelledSpace_iInf_ker`,
  `PaperLib.WeakDual.barrelledSpace_iInf_ker_of_linearIndependent`: retract permanence of
  barrelledness and barrelledness of finite-codimension annihilator subspaces.
- `PaperLib.PtakSpace.not_finiteDimensional_lp_two`,
  `PaperLib.WeakDual.exists_asymmetric_quadraticSeminorm_eq_norm_euclideanSpace`,
  `PaperLib.WeakDual.exists_nontrivial_obliqueProj_euclideanSpace`: infinite-dimensional
  Hilbert `PtakSpace` and finite-dimensional sharpness witnesses.

## References

- V. Pták, *Completeness and the open mapping theorem*, Bull. Soc. Math. France **79** (1958),
  41–74, doi:10.24033/bsmf.1498.
- H. H. Schaefer, *Topological Vector Spaces*, Springer New York, 1971,
  doi:10.1007/978-1-4684-9928-5.
- G. Köthe, *Topological Vector Spaces I*, Springer Berlin Heidelberg, 1983,
  doi:10.1007/978-3-642-64988-2.
- G. Köthe, *Topological Vector Spaces II*, Springer New York, 1979,
  doi:10.1007/978-1-4684-9409-9.
-/

public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Pointwise

namespace PaperLib

section InternalHelpers

private lemma absConvex_preimage {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set F} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f ⁻¹' s) :=
  ⟨hs.1.mulActionHom_preimage f.toMulActionHom, hs.2.linear_preimage f⟩

private lemma absorbent_preimage {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (f : E →ₗ[𝕜] F) {t : Set F} (ht : Absorbent 𝕜 t) :
    Absorbent 𝕜 (f ⁻¹' t) := fun x ↦ by
  obtain ⟨r, hr_pos, hr⟩ := (ht (f x)).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
  rw [mem_singleton_iff.mp hz]
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0, hr_pos.not_ge] at hc
  obtain ⟨u, hu, hcu⟩ := hr c hc (mem_singleton (f x))
  refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc0 x⟩
  change f (c⁻¹ • x) ∈ t; rwa [f.map_smul, ← hcu, inv_smul_smul₀ hc0]

private lemma weakDual_add_apply {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (f g : WeakDual 𝕜 E) (x : E) : (f + g) x = f x + g x := rfl

private lemma weakDual_smul_apply {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (c : 𝕜) (f : WeakDual 𝕜 E) (x : E) : (c • f) x = c * f x := rfl

private lemma weakDual_sub_apply {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (f g : WeakDual 𝕜 E) (x : E) :
    (f - g) x = f x - g x := rfl

private lemma weakDual_sum_apply {𝕜 E ι : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (s : Finset ι) (f : ι → WeakDual 𝕜 E) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (WeakBilin.eval (topDualPairing 𝕜 E) x) f s

private lemma isCompl_range_ker_of_comp_self {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : M →ₗ[R] M} (hP : P.comp P = P) : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rintro x ⟨⟨y, rfl⟩, hx_ker⟩
    rw [Submodule.mem_bot]; exact (LinearMap.congr_fun hP y).symm.trans hx_ker
  · refine Submodule.mem_sup.mpr ⟨P x, ⟨x, rfl⟩, x - P x, ?_, add_sub_cancel (P x) x⟩
    have hPx : P (P x) = P x := LinearMap.congr_fun hP x
    rw [LinearMap.mem_ker, map_sub, hPx, sub_self]

end InternalHelpers

section HilbertPtak

/-- Every almost $\sigma(E', E)$-closed subset of the continuous dual `StrongDual 𝕜 E` of a
seminormed space $E$ is closed in the operator norm topology. -/
theorem StrongDual.IsAlmostWeakStarClosed.isClosed {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {Q : Set (StrongDual 𝕜 E)}
    (hQ : StrongDual.IsAlmostWeakStarClosed Q) : IsClosed Q := by
  have htoW_cont : Continuous (StrongDual.toWeakDual (𝕜 := 𝕜) (E := E)) :=
    WeakDual.continuous_of_continuous_eval fun x ↦ (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous
  refine closure_subset_iff_isClosed.mp fun φ hφ ↦ ?_
  let R : ℝ := ‖φ‖ + 1
  have hR : 0 < R := by positivity
  let U : Set E := Metric.ball 0 R⁻¹
  have hW_closed : IsClosed (StrongDual.toWeakDual '' (Q ∩ StrongDual.polar 𝕜 U)) :=
    (StrongDual.isAlmostWeakStarClosed_iff.mp hQ) U (Metric.ball_mem_nhds 0 (inv_pos.mpr hR))
  have hmem_cl : StrongDual.toWeakDual φ ∈
      closure (StrongDual.toWeakDual '' (Q ∩ StrongDual.polar 𝕜 U)) := by
    refine mem_closure_iff_nhds.mpr fun Vw hVw ↦ ?_
    have hnhds : StrongDual.toWeakDual ⁻¹' Vw ∩ Metric.ball φ 1 ∈ 𝓝 φ :=
      inter_mem (htoW_cont.continuousAt.preimage_mem_nhds hVw) (Metric.ball_mem_nhds φ one_pos)
    obtain ⟨ψ, ⟨⟨hψV, hψ_ball⟩, hψQ⟩⟩ := mem_closure_iff_nhds.mp hφ _ hnhds
    have hψR : ‖ψ‖ ≤ R := by
      have hdist : ‖ψ - φ‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hψ_ball
      calc ‖ψ‖ = ‖ψ - φ + φ‖ := by abel_nf
        _ ≤ ‖ψ - φ‖ + ‖φ‖ := norm_add_le _ _
        _ ≤ R := by linarith
    refine ⟨StrongDual.toWeakDual ψ, hψV, ψ, ⟨hψQ, fun x hx ↦ ?_⟩, rfl⟩
    have hxU : ‖x‖ ≤ R⁻¹ := (by simpa using Metric.mem_ball.mp hx : ‖x‖ < R⁻¹).le
    exact (ψ.le_opNorm x).trans ((mul_le_mul hψR hxU (norm_nonneg x) hR.le).trans_eq
      (mul_inv_cancel₀ hR.ne'))
  rcases hW_closed.closure_eq ▸ hmem_cl with ⟨ψ, ⟨hψQ, -⟩, h_eq⟩
  exact StrongDual.toWeakDual.injective h_eq ▸ hψQ

/-- Every Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a Pták
(B-complete) space. -/
instance InnerProductSpace.instPtakSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    PtakSpace 𝕜 H where
  isClosed_of_isAlmostWeakStarClosed Q hQ := by
    let J : H ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 H := InnerProductSpace.toDual 𝕜 H
    let M : Submodule 𝕜 H :=
      { carrier := {x : H | J x ∈ Q}
        zero_mem' := by simp
        add_mem' {x y} hx hy := by simpa [map_add] using Q.add_mem hx hy
        smul_mem' c {x} hx := by simpa [map_smulₛₗ] using Q.smul_mem (starRingEnd 𝕜 c) hx }
    have hM_closed : IsClosed (M : Set H) :=
      (StrongDual.IsAlmostWeakStarClosed.isClosed hQ).preimage J.continuous
    have hM_ortho : Mᗮᗮ = M :=
      M.orthogonal_orthogonal_eq_closure.trans (SetLike.coe_injective hM_closed.closure_eq)
    have hQ_iff : ∀ φ : StrongDual 𝕜 H, φ ∈ Q ↔ ∀ y ∈ Mᗮ, φ y = 0 := fun φ ↦ by
      have h1 : φ ∈ Q ↔ J.symm φ ∈ Mᗮᗮ := by
        rw [hM_ortho]; change φ ∈ Q ↔ J (J.symm φ) ∈ Q; rw [J.apply_symm_apply]
      rw [h1, (Mᗮ).mem_orthogonal']
      dsimp only [J]; simp_rw [InnerProductSpace.toDual_symm_apply]
    have himg : StrongDual.toWeakDual '' (Q : Set (StrongDual 𝕜 H)) =
        ⋂ y ∈ Mᗮ, {ψ : WeakDual 𝕜 H | ψ y = 0} := by
      ext ψ; simp only [mem_image, SetLike.mem_coe, hQ_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨_, hφ, h⟩ y hy ↦ h ▸ hφ y hy, fun h ↦ ⟨ψ.toStrongDual, fun y hy ↦ h y hy, rfl⟩⟩
    rw [himg]
    exact isClosed_biInter fun y _ ↦ isClosed_eq (WeakDual.eval_continuous y) continuous_const

end HilbertPtak

section PtakClosedGraph

/-- **Pták's Closed-Graph Theorem**: every $\mathbb{K}$-linear map $T \colon E \to F$ with closed
graph from a barrelled locally convex space $E$ into a locally convex Pták space $F$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is continuous. -/
theorem LinearMap.continuous_of_isClosed_graph_ptak {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [BarrelledSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] [PtakSpace 𝕜 F]
    {T : E →ₗ[𝕜] F} (hT_graph : IsClosed (T.graph : Set (E × F))) :
    Continuous T := by
  have : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have hnear_cont : ∀ V ∈ 𝓝 (0 : F), closure (T ⁻¹' V) ∈ 𝓝 (0 : E) := fun V hV ↦ by
    obtain ⟨W, ⟨hW_nhds, hW_abs⟩, hWV⟩ := (nhds_hasBasis_absConvex 𝕜 F).mem_iff.mp hV
    have hTW_absb : Absorbent ℝ (closure (T ⁻¹' W)) :=
      (absorbent_preimage (T.restrictScalars ℝ) (absorbent_nhds_zero hW_nhds)).mono subset_closure
    have hbar : IsBarrel 𝕜 (closure (T ⁻¹' W)) :=
      isBarrel_iff.mpr ⟨isClosed_closure, hTW_absb, (absConvex_preimage hW_abs T).closure⟩
    exact mem_of_superset ((barrelledSpace_iff_forall_isBarrel_mem_nhds.mp inferInstance) _ hbar)
      (closure_mono (preimage_mono hWV))
  let Q : Submodule 𝕜 (StrongDual 𝕜 F) :=
    { carrier := {ψ : StrongDual 𝕜 F | Continuous (ψ.toLinearMap.comp T)}
      zero_mem' := by simpa using continuous_zero
      add_mem' {ψ₁ ψ₂} h₁ h₂ := (h₁.add h₂).congr fun _ ↦ rfl
      smul_mem' c {ψ} h := ((continuous_const (y := c)).smul h).congr fun _ ↦ rfl }
  have hQ_closed : IsClosed (StrongDual.toWeakDual '' (Q : Set (StrongDual 𝕜 F))) :=
    PtakSpace.isClosed_of_isAlmostWeakStarClosed Q fun V hV ↦ by
      let U : Set E := closure (T ⁻¹' V)
      let K : Set (WeakDual 𝕜 E) := WeakDual.polar 𝕜 U
      have : CompactSpace K :=
        isCompact_iff_compactSpace.mp (WeakDual.isCompact_polar_of_mem_nhds (hnear_cont V hV))
      let R : Set (WeakDual 𝕜 F × K) := {p | ∀ x : E, p.2.1 x = p.1 (T x)}
      have hR_closed : IsClosed R := by
        have heq : R = ⋂ x : E, {p : WeakDual 𝕜 F × K | p.2.1 x = p.1 (T x)} := by ext; simp [R]
        exact heq ▸ isClosed_iInter fun x ↦ isClosed_eq
          ((WeakDual.eval_continuous x).comp (continuous_subtype_val.comp continuous_snd))
          ((WeakDual.eval_continuous (T x)).comp continuous_fst)
      have himg : StrongDual.toWeakDual '' ((Q : Set (StrongDual 𝕜 F)) ∩ StrongDual.polar 𝕜 V) =
          WeakDual.polar 𝕜 V ∩ (Prod.fst '' R) := by
        ext ψw; simp only [Q, mem_image, mem_inter_iff, mem_ofPred_eq, R]; refine ⟨?_, ?_⟩
        · rintro ⟨ψ, ⟨hψ_cont, hψV⟩, rfl⟩
          let φ₀ : StrongDual 𝕜 E := ⟨ψ.toLinearMap.comp T, hψ_cont⟩
          exact ⟨hψV, (StrongDual.toWeakDual ψ, ⟨StrongDual.toWeakDual φ₀,
            closure_minimal (fun x hx ↦ hψV (T x) hx)
              (isClosed_le φ₀.continuous.norm continuous_const)⟩), fun _ ↦ rfl, rfl⟩
        · rintro ⟨hψV, ⟨a, φ, _⟩, hpR, rfl⟩
          exact ⟨WeakDual.toStrongDual a,
            ⟨(WeakDual.toStrongDual φ).continuous.congr fun x ↦ hpR x, hψV⟩, rfl⟩
      exact himg ▸ (WeakDual.isClosed_polar 𝕜 V).inter (isClosedMap_fst_of_compactSpace _ hR_closed)
  have hQ_ortho : Q.orthogonalBilin (topDualPairing 𝕜 F) = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
    rw [Submodule.mem_bot]; by_contra hy_ne
    have h0y_not : ((0 : E), y) ∉ closure (T.graph : Set (E × F)) := by
      rw [hT_graph.closure_eq, SetLike.mem_coe, LinearMap.mem_graph_iff, map_zero]
      exact hy_ne
    have hgraph_abs : AbsConvex 𝕜 (T.graph : Set (E × F)) :=
      ⟨by rintro c _ _ ⟨p, hp, rfl⟩; exact T.graph.smul_mem c hp, T.graph.convex⟩
    obtain ⟨Φ, hΦ_pol, hΦy⟩ := hgraph_abs.exists_mem_polar_norm_apply_gt_one
      ⟨0, T.graph.zero_mem⟩ h0y_not
    rw [StrongDual.mem_polar_iff] at hΦ_pol
    have hΦ_graph : ∀ x : E, Φ (x, T x) = 0 := fun x ↦ by
      by_contra hne
      let c : 𝕜 := ((2 : ℝ) : 𝕜) / Φ (x, T x)
      have hx_mem : (x, T x) ∈ T.graph := by rw [LinearMap.mem_graph_iff]
      have hle : ‖Φ (c • (x, T x))‖ ≤ 1 := hΦ_pol _ (T.graph.smul_mem c hx_mem)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, RCLike.norm_ofReal] at hle; norm_num at hle
    let φ : StrongDual 𝕜 E := Φ.comp (.inl 𝕜 E F)
    let ψ : StrongDual 𝕜 F := Φ.comp (.inr 𝕜 E F)
    have hψ_eq : ∀ x : E, ψ (T x) = -φ x := fun x ↦ eq_neg_of_add_eq_zero_right <| by
      calc φ x + ψ (T x) = Φ ((x, 0) + (0, T x)) := (Φ.map_add _ _).symm
        _ = Φ (x, T x) := by simp
        _ = 0 := hΦ_graph x
    have hψQ : ψ ∈ Q := (-φ).continuous.congr fun x ↦ (hψ_eq x).symm
    have hψy0 : ψ y = 0 := Submodule.mem_orthogonalBilin.mp hy ψ hψQ
    change 1 < ‖ψ y‖ at hΦy; simp [hψy0] at hΦy; linarith
  have hQ_top : Q = ⊤ := eq_top_iff.mpr fun ψ _ ↦ by
    let Qmap := Q.map StrongDual.toWeakDual.toLinearMap
    have hcl_eq : Qmap.topologicalClosure = Qmap := SetLike.coe_injective hQ_closed.closure_eq
    have hdouble := Q.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure
    rw [hQ_ortho, hcl_eq] at hdouble
    have hbot : ψ ∈ (⊥ : Submodule 𝕜 F).orthogonalBilin (topDualPairing 𝕜 F).flip := by
      rw [Submodule.mem_orthogonalBilin]; rintro _ rfl; simp
    rcases hdouble ▸ Submodule.mem_map_of_mem hbot with ⟨ψ', hψ', h_eq⟩
    exact StrongDual.toWeakDual.injective h_eq ▸ hψ'
  refine continuous_of_continuousAt_zero T ?_
  rw [ContinuousAt, map_zero, tendsto_def]; intro V₀ hV₀
  obtain ⟨V, ⟨hV_nhds, hV_closed, hV_abs⟩, hVV₀⟩ :=
    (nhds_hasBasis_absConvex_closed 𝕜 F).mem_iff.mp hV₀
  refine mem_of_superset (hnear_cont V hV_nhds) fun x hx ↦ hVV₀ ?_
  by_contra hTx
  have hTx_cl : T x ∉ closure V := by rwa [hV_closed.closure_eq]
  obtain ⟨ψ, hψ_pol, hψTx⟩ := hV_abs.exists_mem_polar_norm_apply_gt_one
    ⟨0, mem_of_mem_nhds hV_nhds⟩ hTx_cl
  have hψ_mem : ψ ∈ Q := hQ_top ▸ Submodule.mem_top
  have hψQ : Continuous (ψ.toLinearMap.comp T) := hψ_mem
  exact hψTx.not_ge (closure_minimal (fun z hz ↦ hψ_pol (T z) hz)
    (isClosed_le hψQ.norm continuous_const) hx)

/-- If $j \colon E \to F$ is a linear map between topological modules and $\kappa \colon F \to Z$
is a continuous injection into a Hausdorff space $Z$ such that $\kappa \circ j$ is continuous, then
the graph of $j$ is closed in $E \times F$. -/
theorem LinearMap.isClosed_graph_of_continuous_comp {𝕜 E F Z : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    [TopologicalSpace Z] [T2Space Z]
    {j : E →ₗ[𝕜] F} {κ : F → Z} (hκ_cont : Continuous κ) (hκ_inj : Injective κ)
    (hcomp : Continuous (κ ∘ j)) :
    IsClosed (j.graph : Set (E × F)) := by
  have heq : (j.graph : Set (E × F)) = {p : E × F | (κ ∘ j) p.1 = κ p.2} := by
    ext ⟨x, y⟩; rw [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq]
    exact eq_comm.trans hκ_inj.eq_iff.symm
  exact heq ▸ isClosed_eq (hcomp.comp continuous_fst) (hκ_cont.comp continuous_snd)

/-- Corollary of Pták's closed-graph theorem: if $E$ is a barrelled locally convex space, $F$ is a
locally convex Pták space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, $Z$ is a Hausdorff
topological space, $j \colon E \to F$ is $\mathbb{K}$-linear, and $\kappa \colon F \to Z$ is
continuous and injective with $\kappa \circ j$ continuous, then $j$ is continuous. -/
theorem LinearMap.continuous_of_continuous_comp {𝕜 E F Z : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [BarrelledSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] [PtakSpace 𝕜 F]
    [TopologicalSpace Z] [T2Space Z]
    {j : E →ₗ[𝕜] F} {κ : F → Z} (hκ_cont : Continuous κ) (hκ_inj : Injective κ)
    (hcomp : Continuous (κ ∘ j)) :
    Continuous j :=
  LinearMap.continuous_of_isClosed_graph_ptak
    (LinearMap.isClosed_graph_of_continuous_comp hκ_cont hκ_inj hcomp)

end PtakClosedGraph

section BarrelledQuadraticSeminorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma weakDual_bilin_linearComb (B : E →L[ℝ] WeakDual ℝ E) (a b : ℝ) (x y : E) :
    B (a • x + b • y) (a • x + b • y) =
      a ^ 2 * B x x + a * b * (B x y + B y x) + b ^ 2 * B y y := by
  have h1 : B (a • x + b • y) = a • B x + b • B y := by rw [B.map_add, B.map_smul, B.map_smul]
  rw [h1, weakDual_add_apply, weakDual_smul_apply, weakDual_smul_apply, map_add, map_add, map_smul,
    map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Symmetrized Cauchy--Schwarz inequality for a positive-semidefinite operator
$B \colon E \to_{L[\mathbb{R}]} E'$ into `WeakDual ℝ E`:
$(B(x)(y) + B(y)(x))^2 \le 4\,B(x)(x)\,B(y)(y)$. -/
theorem WeakDual.sq_add_apply_le_four_mul (B : E →L[ℝ] WeakDual ℝ E) (hB : ∀ x, 0 ≤ B x x)
    (x y : E) : (B x y + B y x) ^ 2 ≤ 4 * B x x * B y y := by
  let s : ℝ := B x y + B y x
  rcases (hB y).eq_or_lt with hy0 | hy_pos
  · have hs0 : s = 0 := by
      by_contra hs_ne
      let t : ℝ := -((B x x + 1) / s)
      have hquad : 0 ≤ B ((1 : ℝ) • x + t • y) ((1 : ℝ) • x + t • y) := hB _
      rw [weakDual_bilin_linearComb, ← hy0] at hquad
      have hts : t * s = -(B x x + 1) := by dsimp [t]; rw [neg_mul, div_mul_cancel₀ _ hs_ne]
      dsimp [s] at hts; linarith
    simp [s, hs0, ← hy0]
  · have hquad : 0 ≤ B ((2 * B y y) • x + (-s) • y) ((2 * B y y) • x + (-s) • y) := hB _
    rw [weakDual_bilin_linearComb] at hquad
    have hrew : (2 * B y y) ^ 2 * B x x + (2 * B y y) * (-s) * s + (-s) ^ 2 * B y y =
        B y y * (4 * B x x * B y y - s ^ 2) := by ring
    dsimp [s] at hquad hrew; rw [hrew] at hquad
    linarith [nonneg_of_mul_nonneg_right hquad hy_pos]

/-- Square-root form of the symmetrized Cauchy--Schwarz inequality for a positive-semidefinite
operator $B \colon E \to_{L[\mathbb{R}]} E'$:
$|B(x)(y) + B(y)(x)| \le 2 \sqrt{B(x)(x)} \sqrt{B(y)(y)}$. -/
theorem WeakDual.abs_add_apply_le_two_mul_sqrt (B : E →L[ℝ] WeakDual ℝ E) (hB : ∀ x, 0 ≤ B x x)
    (x y : E) : |B x y + B y x| ≤ 2 * Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hrhs : 0 ≤ 2 * Real.sqrt (B x x) * Real.sqrt (B y y) := by positivity
  have hsq : (B x y + B y x) ^ 2 ≤ (2 * Real.sqrt (B x x) * Real.sqrt (B y y)) ^ 2 := by
    calc (B x y + B y x) ^ 2 ≤ 4 * B x x * B y y := WeakDual.sq_add_apply_le_four_mul B hB x y
      _ = (2 * Real.sqrt (B x x) * Real.sqrt (B y y)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hB x), Real.sq_sqrt (hB y)]; ring
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hrhs)

/-- Symmetric Cauchy--Schwarz inequality for a symmetric positive-semidefinite operator
$B \colon E \to_{L[\mathbb{R}]} E'$: $|B(x)(y)| \le \sqrt{B(x)(x)} \sqrt{B(y)(y)}$. -/
theorem WeakDual.abs_apply_le_sqrt_mul_sqrt (B : E →L[ℝ] WeakDual ℝ E) (hB : ∀ x, 0 ≤ B x x)
    (hsym : ∀ x y, B x y = B y x) (x y : E) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have h := WeakDual.abs_add_apply_le_two_mul_sqrt B hB x y
  rw [← hsym x y, ← two_mul, abs_mul, abs_of_pos two_pos] at h; linarith

/-- The quadratic seminorm $x \mapsto \sqrt{B(x)(x)}$ on $E$ associated with a positive-semidefinite
continuous linear map $B \colon E \to_{L[\mathbb{R}]} E'$ into `WeakDual ℝ E` (without assuming
symmetry of $B$). -/
noncomputable def WeakDual.quadraticSeminorm (B : E →L[ℝ] WeakDual ℝ E) (hB : ∀ x, 0 ≤ B x x) :
    Seminorm ℝ E where
  toFun x := Real.sqrt (B x x)
  map_zero' := by simp
  add_le' x y := by
    have hrhs : 0 ≤ Real.sqrt (B x x) + Real.sqrt (B y y) := by positivity
    rw [← Real.sqrt_sq hrhs]; refine Real.sqrt_le_sqrt ?_
    have hexp : B x x + (B x y + B y x) + B y y = B (x + y) (x + y) := by
      simpa using (weakDual_bilin_linearComb B 1 1 x y).symm
    calc B (x + y) (x + y) = B x x + (B x y + B y x) + B y y := hexp.symm
      _ ≤ B x x + |B x y + B y x| + B y y := by linarith [le_abs_self (B x y + B y x)]
      _ ≤ B x x + 2 * Real.sqrt (B x x) * Real.sqrt (B y y) + B y y := by
        linarith [WeakDual.abs_add_apply_le_two_mul_sqrt B hB x y]
      _ = (Real.sqrt (B x x) + Real.sqrt (B y y)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (hB x), Real.sq_sqrt (hB y)]
  neg' x := by
    have hneg : B (-x) (-x) = B x x := by simpa using weakDual_bilin_linearComb B (-1) 0 x 0
    rw [hneg]
  smul' c x := by
    have hsmul : B (c • x) (c • x) = c ^ 2 * B x x := by
      simpa using weakDual_bilin_linearComb B c 0 x 0
    rw [hsmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- Pointwise evaluation of `WeakDual.quadraticSeminorm`. -/
@[simp, grind =] theorem WeakDual.quadraticSeminorm_apply (B : E →L[ℝ] WeakDual ℝ E)
    (hB : ∀ x, 0 ≤ B x x) (x : E) : WeakDual.quadraticSeminorm B hB x = Real.sqrt (B x x) := by
  rfl

/-- Squaring `WeakDual.quadraticSeminorm B hB x` recovers $B(x)(x)$. -/
theorem WeakDual.quadraticSeminorm_sq (B : E →L[ℝ] WeakDual ℝ E) (hB : ∀ x, 0 ≤ B x x)
    (x : E) : (WeakDual.quadraticSeminorm B hB x) ^ 2 = B x x := Real.sq_sqrt (hB x)

/-- Polarization identity for `WeakDual.quadraticSeminorm`: the polarized quadratic expression
recovers the symmetrized pairing $\frac{1}{2}(B(x)(y) + B(y)(x))$. -/
theorem WeakDual.quadraticSeminorm_polarization (B : E →L[ℝ] WeakDual ℝ E) (hB : ∀ x, 0 ≤ B x x)
    (x y : E) :
    (1 / 2 : ℝ) * ((WeakDual.quadraticSeminorm B hB x) ^ 2 +
      (WeakDual.quadraticSeminorm B hB y) ^ 2 -
      (WeakDual.quadraticSeminorm B hB (x - y)) ^ 2) =
      (1 / 2 : ℝ) * (B x y + B y x) := by
  have hsub : B (x - y) (x - y) = B x x - (B x y + B y x) + B y y := by
    simpa [sub_eq_add_neg] using weakDual_bilin_linearComb B 1 (-1) x y
  simp only [WeakDual.quadraticSeminorm_sq, hsub]; ring

/-- Symmetric polarization identity for `WeakDual.quadraticSeminorm` when $B$ is symmetric. -/
theorem WeakDual.quadraticSeminorm_polarization_of_symm (B : E →L[ℝ] WeakDual ℝ E)
    (hB : ∀ x, 0 ≤ B x x) (hsym : ∀ x y, B x y = B y x) (x y : E) :
    (1 / 2 : ℝ) * ((WeakDual.quadraticSeminorm B hB x) ^ 2 +
      (WeakDual.quadraticSeminorm B hB y) ^ 2 -
      (WeakDual.quadraticSeminorm B hB (x - y)) ^ 2) = B x y := by
  rw [WeakDual.quadraticSeminorm_polarization, ← hsym x y]; ring

/-- For every positive-semidefinite continuous linear operator $B \colon E \to_{L[\mathbb{R}]} E'$
into `WeakDual ℝ E`, the quadratic seminorm `WeakDual.quadraticSeminorm B hB` is lower
semicontinuous on $E$. -/
theorem WeakDual.lowerSemicontinuous_quadraticSeminorm (B : E →L[ℝ] WeakDual ℝ E)
    (hB : ∀ x, 0 ≤ B x x) : LowerSemicontinuous (WeakDual.quadraticSeminorm B hB) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro r
  rcases lt_or_ge r 0 with hr | hr
  · convert isClosed_empty; ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
    exact fun h ↦ hr.not_ge ((apply_nonneg _ x).trans h)
  · have heq : (WeakDual.quadraticSeminorm B hB) ⁻¹' Iic r =
        ⋂ (y : E) (_ : 0 < B y y),
          {x : E | |B x y + B y x| ≤ 2 * r * Real.sqrt (B y y)} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq,
        WeakDual.quadraticSeminorm_apply]
      refine ⟨fun hx y _ ↦ (WeakDual.abs_add_apply_le_two_mul_sqrt B hB x y).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two)
          (Real.sqrt_nonneg _)), fun hx ↦ ?_⟩
      rcases (hB x).eq_or_lt with h0 | hpos
      · simpa [← h0] using hr
      · have hxx := hx x hpos
        have hsqrt_pos : 0 < Real.sqrt (B x x) := Real.sqrt_pos.mpr hpos
        have h1 : 2 * Real.sqrt (B x x) * Real.sqrt (B x x) ≤ 2 * r * Real.sqrt (B x x) := by
          have h2 : |B x x + B x x| = 2 * Real.sqrt (B x x) * Real.sqrt (B x x) := by
            rw [← two_mul, abs_of_pos (mul_pos two_pos hpos), mul_assoc,
              Real.mul_self_sqrt (hB x)]
          rwa [← h2]
        linarith [le_of_mul_le_mul_right h1 hsqrt_pos]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_le
      (((WeakDual.eval_continuous y).comp B.continuous).add (B y).continuous).abs continuous_const

/-- On a real barrelled space $E$, every positive-semidefinite continuous linear map
$B \colon E \to_{L[\mathbb{R}]} E'$ into `WeakDual ℝ E` induces a continuous quadratic seminorm
`WeakDual.quadraticSeminorm B hB`. -/
theorem WeakDual.continuous_quadraticSeminorm [BarrelledSpace ℝ E] (B : E →L[ℝ] WeakDual ℝ E)
    (hB : ∀ x, 0 ≤ B x x) : Continuous (WeakDual.quadraticSeminorm B hB) :=
  Seminorm.continuous_of_lowerSemicontinuous (WeakDual.quadraticSeminorm B hB)
    (WeakDual.lowerSemicontinuous_quadraticSeminorm B hB)

end BarrelledQuadraticSeminorm

section BiorthogonalProjectors

section IsBiorthogonalDef
variable {𝕜 E ι : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

variable (𝕜) in
/-- Pointwise evaluation at $x \in E$ as a continuous $\mathbb{K}$-linear functional on
`WeakDual 𝕜 E`. -/
noncomputable def WeakDual.evalCLM (x : E) : WeakDual 𝕜 E →L[𝕜] 𝕜 where
  toLinearMap := (topDualPairing 𝕜 E).flip x
  cont := WeakDual.eval_continuous x

/-- Pointwise evaluation of `WeakDual.evalCLM`. -/
@[simp, grind =] theorem WeakDual.evalCLM_apply (x : E) (f : WeakDual 𝕜 E) :
    WeakDual.evalCLM 𝕜 x f = f x := by rfl

/-- A dual family $p \colon \iota \to E'$ in `WeakDual 𝕜 E` and a primal family
$\varphi \colon \iota \to E$ are *biorthogonal* if $p_i(\varphi_i) = 1$ for all $i$ and
$p_i(\varphi_j) = 0$ for all $i \ne j$. -/
def WeakDual.IsBiorthogonal (p : ι → WeakDual 𝕜 E) (φ : ι → E) : Prop :=
  (∀ i, p i (φ i) = 1) ∧ ∀ i j, i ≠ j → p i (φ j) = 0

/-- Characterization of `WeakDual.IsBiorthogonal`. -/
theorem WeakDual.isBiorthogonal_iff {p : ι → WeakDual 𝕜 E} {φ : ι → E} :
    WeakDual.IsBiorthogonal p φ ↔ (∀ i, p i (φ i) = 1) ∧ ∀ i j, i ≠ j → p i (φ j) = 0 := by
  rfl

/-- Diagonal evaluation $p_i(\varphi_i) = 1$ for a biorthogonal pair. -/
theorem WeakDual.IsBiorthogonal.apply_self {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) (i : ι) : p i (φ i) = 1 := h.1 i

/-- Off-diagonal evaluation $p_i(\varphi_j) = 0$ ($i \ne j$) for a biorthogonal pair. -/
theorem WeakDual.IsBiorthogonal.apply_ne {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) {i j : ι} (hij : i ≠ j) : p i (φ j) = 0 := h.2 i j hij

/-- Kronecker-delta formula for `WeakDual.IsBiorthogonal` under `[DecidableEq ι]`. -/
theorem WeakDual.IsBiorthogonal.apply_eq_ite [DecidableEq ι] {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) (i j : ι) :
    p i (φ j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · exact hij ▸ h.apply_self i
  · exact h.apply_ne hij

/-- In any biorthogonal pair $(p, \varphi)$ over a commutative topological semiring, the dual
family $p$ is linearly independent. -/
theorem WeakDual.IsBiorthogonal.linearIndependent_left {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) : LinearIndependent 𝕜 p := by
  classical
  refine fun l m hlm ↦ Finsupp.ext fun i ↦ ?_
  let s : Finset ι := l.support ∪ m.support ∪ {i}
  have heval : ∀ f : ι →₀ 𝕜, f.support ⊆ s → (Finsupp.linearCombination 𝕜 p f) (φ i) = f i :=
    fun f hf ↦ by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset f hf
        (fun j a ↦ a • p j) fun _ _ ↦ zero_smul _ _, weakDual_sum_apply]
      have h1 : ∑ j ∈ s, (f j • p j) (φ i) = ∑ j ∈ s, f j * p j (φ i) :=
        Finset.sum_congr rfl fun j _ ↦ weakDual_smul_apply (f j) (p j) (φ i)
      rw [h1]; simp [s, h.apply_eq_ite]
  exact (heval l (Finset.subset_union_left.trans Finset.subset_union_left)).symm.trans
    ((congr_arg (fun g : WeakDual 𝕜 E ↦ g (φ i)) hlm).trans
      (heval m (Finset.subset_union_right.trans Finset.subset_union_left)))

/-- In any biorthogonal pair $(p, \varphi)$ over a commutative topological semiring, the primal
family $\varphi$ is linearly independent. -/
theorem WeakDual.IsBiorthogonal.linearIndependent_right {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) : LinearIndependent 𝕜 φ := by
  classical
  refine fun l m hlm ↦ Finsupp.ext fun i ↦ ?_
  let s : Finset ι := l.support ∪ m.support ∪ {i}
  have heval : ∀ f : ι →₀ 𝕜, f.support ⊆ s → p i (Finsupp.linearCombination 𝕜 φ f) = f i :=
    fun f hf ↦ by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset f hf
        (fun j a ↦ a • φ j) fun _ _ ↦ zero_smul _ _, map_sum]
      simp [s, map_smul, smul_eq_mul, h.apply_eq_ite]
  exact (heval l (Finset.subset_union_left.trans Finset.subset_union_left)).symm.trans
    ((congr_arg (p i) hlm).trans
      (heval m (Finset.subset_union_right.trans Finset.subset_union_left)))

end IsBiorthogonalDef

/-- **Existence of Finite Biorthogonal Primal Families**: for every finite $\mathbb{K}$-linearly
independent family $p \colon \iota \to E'$ in `WeakDual 𝕜 E` over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, there exists a family $\varphi \colon \iota \to E$
biorthogonal to $p$. -/
theorem WeakDual.exists_isBiorthogonal {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [Finite ι]
    {p : ι → WeakDual 𝕜 E} (hp : LinearIndependent 𝕜 p) :
    ∃ φ : ι → E, WeakDual.IsBiorthogonal p φ := by
  classical
  let : AddCommGroup (WeakDual 𝕜 E) :=
    inferInstanceAs (AddCommGroup (WeakBilin (topDualPairing 𝕜 E)))
  let : IsTopologicalAddGroup (WeakDual 𝕜 E) :=
    inferInstanceAs (IsTopologicalAddGroup (WeakBilin (topDualPairing 𝕜 E)))
  have hex : ∀ j : ι, ∃ φj : E, p j φj = 1 ∧ ∀ i : ι, i ≠ j → p i φj = 0 := fun j ↦ by
    let S : Set ι := {i : ι | i ≠ j}
    let G : Submodule 𝕜 (StrongDual 𝕜 E) := Submodule.span 𝕜 ((fun i ↦ (p i).toStrongDual) '' S)
    let H : Submodule 𝕜 (WeakDual 𝕜 E) := G.map StrongDual.toWeakDual.toLinearMap
    have hH_eq : H = Submodule.span 𝕜 (p '' S) := by
      dsimp only [H, G]; rw [Submodule.map_span, ← image_comp]; rfl
    have : FiniteDimensional 𝕜 H := by
      rw [hH_eq]; exact FiniteDimensional.span_of_finite 𝕜 ((toFinite S).image p)
    have hH_cl : H.topologicalClosure = H :=
      SetLike.coe_injective H.isClosed_of_finiteDimensional.closure_eq
    have hdouble := G.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure
    rw [hH_cl] at hdouble
    have hpj_not_H : p j ∉ H := by rw [hH_eq]; exact hp.notMem_span_image (by simp [S])
    have hpj_not_ortho :
        (p j).toStrongDual ∉
          (G.orthogonalBilin (topDualPairing 𝕜 E)).orthogonalBilin (topDualPairing 𝕜 E).flip :=
      fun hmem ↦ hpj_not_H (hdouble ▸ Submodule.mem_map_of_mem hmem)
    rw [Submodule.mem_orthogonalBilin] at hpj_not_ortho; push Not at hpj_not_ortho
    obtain ⟨ψ, hψ_mem, hne_raw⟩ := hpj_not_ortho
    have hne : p j ψ ≠ 0 := hne_raw
    refine ⟨(p j ψ)⁻¹ • ψ, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne], fun i hij ↦ ?_⟩
    have hiG : (p i).toStrongDual ∈ G := Submodule.subset_span ⟨i, hij, rfl⟩
    have hi0 : p i ψ = 0 := Submodule.mem_orthogonalBilin.mp hψ_mem (p i).toStrongDual hiG
    rw [map_smul, smul_eq_mul, hi0, mul_zero]
  choose φ hφ using hex
  exact ⟨φ, fun i ↦ (hφ i).1, fun i j hij ↦ (hφ j).2 i hij⟩

section DualRankOperators
variable {𝕜 E ι : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [Fintype ι]

/-- Finite-rank operator $R_p \colon E \to_{L[\mathbb{K}]} E'$ into `WeakDual 𝕜 E` defined by
$R_p(x) = \sum_i p_i(x)\,p_i$. -/
noncomputable def WeakDual.rankSumDual (p : ι → WeakDual 𝕜 E) : E →L[𝕜] WeakDual 𝕜 E :=
  ∑ i, (p i).toStrongDual.smulRight (p i)

/-- Definitional unfolding of `WeakDual.rankSumDual`. -/
lemma WeakDual.rankSumDual_def (p : ι → WeakDual 𝕜 E) :
    WeakDual.rankSumDual p = ∑ i, (p i).toStrongDual.smulRight (p i) := by rfl

/-- Vector evaluation of `WeakDual.rankSumDual` in `WeakDual 𝕜 E`. -/
theorem WeakDual.rankSumDual_apply (p : ι → WeakDual 𝕜 E) (x : E) :
    WeakDual.rankSumDual p x = ∑ i, (p i x) • p i := by simp [WeakDual.rankSumDual_def]

/-- Fully applied scalar evaluation of `WeakDual.rankSumDual`. -/
@[simp, grind =] theorem WeakDual.rankSumDual_apply_apply (p : ι → WeakDual 𝕜 E) (x y : E) :
    WeakDual.rankSumDual p x y = ∑ i, p i x * p i y := by
  rw [WeakDual.rankSumDual_apply, weakDual_sum_apply]; rfl

/-- `WeakDual.rankSumDual p` vanishes on the common intersection $\bigcap_i \ker p_i$. -/
theorem WeakDual.rankSumDual_apply_of_mem_iInf_ker (p : ι → WeakDual 𝕜 E) {x : E}
    (hx : x ∈ ⨅ i, LinearMap.ker (p i).toLinearMap) :
    WeakDual.rankSumDual p x = 0 := by
  rw [WeakDual.rankSumDual_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : p i x = 0 := (Submodule.mem_iInf _).mp hx i
  rw [hi, zero_smul]

/-- Dual continuous linear oblique projector $P_\varphi^* \colon E' \to_{L[\mathbb{K}]} E'$ on
`WeakDual 𝕜 E` associated with $(p, \varphi)$, sending $f \mapsto f - \sum_i f(\varphi_i)\,p_i$. -/
noncomputable def WeakDual.dualObliqueProj (p : ι → WeakDual 𝕜 E) (φ : ι → E) :
    WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 E :=
  ContinuousLinearMap.id 𝕜 (WeakDual 𝕜 E) - ∑ i, (WeakDual.evalCLM 𝕜 (φ i)).smulRight (p i)

/-- Definitional unfolding of `WeakDual.dualObliqueProj`. -/
lemma WeakDual.dualObliqueProj_def (p : ι → WeakDual 𝕜 E) (φ : ι → E) :
    WeakDual.dualObliqueProj p φ =
      ContinuousLinearMap.id 𝕜 (WeakDual 𝕜 E) -
        ∑ i, (WeakDual.evalCLM 𝕜 (φ i)).smulRight (p i) := by rfl

/-- Vector evaluation of `WeakDual.dualObliqueProj` in `WeakDual 𝕜 E`. -/
theorem WeakDual.dualObliqueProj_apply (p : ι → WeakDual 𝕜 E) (φ : ι → E) (f : WeakDual 𝕜 E) :
    WeakDual.dualObliqueProj p φ f = f - ∑ i, (f (φ i)) • p i := by
  simp [WeakDual.dualObliqueProj_def]

end DualRankOperators

section FiniteRankOperators
variable {𝕜 E ι : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [Fintype ι]

/-- Finite-rank operator $R_\varphi \colon E' \to_{L[\mathbb{K}]} E$ from `WeakDual 𝕜 E` to $E$
defined by $R_\varphi(f) = \sum_i f(\varphi_i)\,\varphi_i$. -/
noncomputable def WeakDual.rankSumPrimal (φ : ι → E) : WeakDual 𝕜 E →L[𝕜] E :=
  ∑ i, (WeakDual.evalCLM 𝕜 (φ i)).smulRight (φ i)

/-- Definitional unfolding of `WeakDual.rankSumPrimal`. -/
lemma WeakDual.rankSumPrimal_def (φ : ι → E) :
    WeakDual.rankSumPrimal φ = ∑ i, (WeakDual.evalCLM 𝕜 (φ i)).smulRight (φ i) := by rfl

/-- Pointwise evaluation of `WeakDual.rankSumPrimal`. -/
@[simp, grind =] theorem WeakDual.rankSumPrimal_apply (φ : ι → E) (f : WeakDual 𝕜 E) :
    WeakDual.rankSumPrimal φ f = ∑ i, (f (φ i)) • φ i := by simp [WeakDual.rankSumPrimal_def]

/-- Continuous linear oblique projector $P_\varphi \colon E \to_{L[\mathbb{K}]} E$ associated with
$(p, \varphi)$, sending $x \mapsto x - \sum_i p_i(x)\,\varphi_i$. -/
noncomputable def WeakDual.obliqueProj (p : ι → WeakDual 𝕜 E) (φ : ι → E) : E →L[𝕜] E :=
  ContinuousLinearMap.id 𝕜 E - ∑ i, (p i).toStrongDual.smulRight (φ i)

/-- Definitional unfolding of `WeakDual.obliqueProj`. -/
lemma WeakDual.obliqueProj_def (p : ι → WeakDual 𝕜 E) (φ : ι → E) :
    WeakDual.obliqueProj p φ =
      ContinuousLinearMap.id 𝕜 E - ∑ i, (p i).toStrongDual.smulRight (φ i) := by rfl

/-- Pointwise evaluation of `WeakDual.obliqueProj`. -/
@[simp, grind =] theorem WeakDual.obliqueProj_apply (p : ι → WeakDual 𝕜 E) (φ : ι → E) (x : E) :
    WeakDual.obliqueProj p φ x = x - ∑ i, (p i x) • φ i := by simp [WeakDual.obliqueProj_def]

/-- Duality pairing identity $\langle P_\varphi^* f, x \rangle = \langle f, P_\varphi x \rangle$ for
`WeakDual.dualObliqueProj` and `WeakDual.obliqueProj`. -/
@[simp, grind =] theorem WeakDual.dualObliqueProj_apply_apply (p : ι → WeakDual 𝕜 E) (φ : ι → E)
    (f : WeakDual 𝕜 E) (x : E) :
    WeakDual.dualObliqueProj p φ f x = f (WeakDual.obliqueProj p φ x) := by
  rw [WeakDual.dualObliqueProj_apply, weakDual_sub_apply, weakDual_sum_apply,
    WeakDual.obliqueProj_apply, map_sub, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weakDual_smul_apply, map_smul, smul_eq_mul, mul_comm]

/-- For a biorthogonal pair $(p, \varphi)$, the primal projector factors as
$P_\varphi = \mathrm{id}_E - R_\varphi \circ R_p$. -/
theorem WeakDual.obliqueProj_eq_sub_comp {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    WeakDual.obliqueProj p φ =
      ContinuousLinearMap.id 𝕜 E - (WeakDual.rankSumPrimal φ).comp (WeakDual.rankSumDual p) := by
  classical
  ext x
  simp only [WeakDual.obliqueProj_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, WeakDual.rankSumPrimal_apply, WeakDual.rankSumDual_apply_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : ∑ j, p j x * p j (φ i) = p i x := by simp [h.apply_eq_ite]
  rw [hcoeff]

/-- For a biorthogonal pair $(p, \varphi)$, the dual projector factors as
$P_\varphi^* = \mathrm{id}_{E'} - R_p \circ R_\varphi$. -/
theorem WeakDual.dualObliqueProj_eq_sub_comp {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    WeakDual.dualObliqueProj p φ =
      ContinuousLinearMap.id 𝕜 (WeakDual 𝕜 E) -
        (WeakDual.rankSumDual p).comp (WeakDual.rankSumPrimal φ) := by
  classical
  refine ContinuousLinearMap.ext fun f ↦ DFunLike.ext _ _ fun x ↦ ?_
  rw [WeakDual.dualObliqueProj_apply_apply, WeakDual.obliqueProj_apply, map_sub, map_sum,
    sub_apply, weakDual_sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    WeakDual.rankSumDual_apply_apply, WeakDual.rankSumPrimal_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, map_sum]
  have hcoeff : ∑ j, p i (f (φ j) • φ j) = f (φ i) := by
    simp [map_smul, smul_eq_mul, h.apply_eq_ite]
  rw [hcoeff, mul_comm]

/-- Generalized-inverse relation $R_p \circ R_\varphi \circ R_p = R_p$ for a biorthogonal pair
$(p, \varphi)$. -/
theorem WeakDual.rankSumDual_comp_rankSumPrimal_comp_rankSumDual
    {p : ι → WeakDual 𝕜 E} {φ : ι → E} (h : WeakDual.IsBiorthogonal p φ) :
    ((WeakDual.rankSumDual p).comp (WeakDual.rankSumPrimal φ)).comp (WeakDual.rankSumDual p) =
      WeakDual.rankSumDual p := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ DFunLike.ext _ _ fun y ↦ ?_
  have hprimal : WeakDual.rankSumPrimal φ (WeakDual.rankSumDual p x) = ∑ j, (p j x) • φ j := by
    rw [WeakDual.rankSumPrimal_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : WeakDual.rankSumDual p x (φ j) = p j x := by
      rw [WeakDual.rankSumDual_apply_apply]; simp [h.apply_eq_ite]
    rw [hc]
  change WeakDual.rankSumDual p (WeakDual.rankSumPrimal φ (WeakDual.rankSumDual p x)) y =
    WeakDual.rankSumDual p x y
  rw [hprimal, WeakDual.rankSumDual_apply_apply, WeakDual.rankSumDual_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : p i (∑ j, (p j x) • φ j) = p i x := by
    rw [map_sum]; simp [map_smul, smul_eq_mul, h.apply_eq_ite]
  rw [hi]

/-- Under biorthogonality, each $p_i$ annihilates `WeakDual.obliqueProj p φ x`. -/
theorem WeakDual.IsBiorthogonal.apply_obliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) (i : ι) (x : E) : p i (WeakDual.obliqueProj p φ x) = 0 := by
  classical
  simp [WeakDual.obliqueProj_apply, map_sub, map_sum, map_smul, smul_eq_mul, h.apply_eq_ite]

/-- Under biorthogonality, `WeakDual.obliqueProj p φ` annihilates every basis vector $\varphi_i$. -/
theorem WeakDual.IsBiorthogonal.obliqueProj_self {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) (i : ι) : WeakDual.obliqueProj p φ (φ i) = 0 := by
  classical
  simp [WeakDual.obliqueProj_apply, h.apply_eq_ite]

/-- `WeakDual.obliqueProj p φ` acts as the identity on $\bigcap_i \ker p_i$. -/
theorem WeakDual.obliqueProj_apply_of_mem_iInf_ker (p : ι → WeakDual 𝕜 E) (φ : ι → E) {x : E}
    (hx : x ∈ ⨅ i, LinearMap.ker (p i).toLinearMap) : WeakDual.obliqueProj p φ x = x := by
  rw [WeakDual.obliqueProj_apply]
  have h0 : ∑ i, (p i x) • φ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hi : p i x = 0 := (Submodule.mem_iInf _).mp hx i
    rw [hi, zero_smul]
  rw [h0, sub_zero]

/-- Idempotence $P_\varphi \circ P_\varphi = P_\varphi$ of the primal oblique projector. -/
theorem WeakDual.obliqueProj_comp_self {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    (WeakDual.obliqueProj p φ).comp (WeakDual.obliqueProj p φ) = WeakDual.obliqueProj p φ := by
  ext x
  refine WeakDual.obliqueProj_apply_of_mem_iInf_ker p φ ((Submodule.mem_iInf _).mpr fun i ↦ ?_)
  exact h.apply_obliqueProj i x

/-- Idempotence $P_\varphi^* \circ P_\varphi^* = P_\varphi^*$ of the dual oblique projector. -/
theorem WeakDual.dualObliqueProj_comp_self {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    (WeakDual.dualObliqueProj p φ).comp (WeakDual.dualObliqueProj p φ) =
      WeakDual.dualObliqueProj p φ := by
  refine ContinuousLinearMap.ext fun f ↦ DFunLike.ext _ _ fun x ↦ ?_
  change WeakDual.dualObliqueProj p φ (WeakDual.dualObliqueProj p φ f) x =
    WeakDual.dualObliqueProj p φ f x
  rw [WeakDual.dualObliqueProj_apply_apply, WeakDual.dualObliqueProj_apply_apply,
    WeakDual.dualObliqueProj_apply_apply]
  exact congr_arg f (DFunLike.congr_fun (WeakDual.obliqueProj_comp_self h) x)

/-- For a biorthogonal pair $(p, \varphi)$, the kernel of `WeakDual.obliqueProj p φ` is the linear
span of $\{\varphi_i\}$. -/
theorem WeakDual.ker_obliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    LinearMap.ker (WeakDual.obliqueProj p φ).toLinearMap = Submodule.span 𝕜 (Set.range φ) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsub : x - ∑ i, (p i x) • φ i = 0 := by simpa [LinearMap.mem_ker] using hx
    rw [sub_eq_zero.mp hsub]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩; exact h.obliqueProj_self i

/-- For a biorthogonal pair $(p, \varphi)$, the range of `WeakDual.obliqueProj p φ` is the common
kernel $\bigcap_i \ker p_i$. -/
theorem WeakDual.range_obliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    LinearMap.range (WeakDual.obliqueProj p φ).toLinearMap =
      ⨅ i, LinearMap.ker (p i).toLinearMap := by
  refine le_antisymm ?_ (fun x hx ↦ ⟨x, WeakDual.obliqueProj_apply_of_mem_iInf_ker p φ hx⟩)
  rintro _ ⟨x, rfl⟩; exact (Submodule.mem_iInf _).mpr fun i ↦ h.apply_obliqueProj i x

/-- For a biorthogonal pair $(p, \varphi)$, the kernel of `WeakDual.dualObliqueProj p φ` is the
linear span of $\{p_i\}$ in `WeakDual 𝕜 E`. -/
theorem WeakDual.ker_dualObliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    LinearMap.ker (WeakDual.dualObliqueProj p φ).toLinearMap = Submodule.span 𝕜 (Set.range p) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsub : f - ∑ i, (f (φ i)) • p i = 0 := (WeakDual.dualObliqueProj_apply p φ f).symm.trans hf
    rw [sub_eq_zero.mp hsub]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    change WeakDual.dualObliqueProj p φ (p i) = 0
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [WeakDual.dualObliqueProj_apply_apply]; exact h.apply_obliqueProj i x

/-- For a biorthogonal pair $(p, \varphi)$, the range of `WeakDual.dualObliqueProj p φ` is the
intersection of the evaluation kernels $\{f \in E' \mid \forall i,\, f(\varphi_i) = 0\}$. -/
theorem WeakDual.range_dualObliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    LinearMap.range (WeakDual.dualObliqueProj p φ).toLinearMap =
      ⨅ i, LinearMap.ker (WeakDual.evalCLM 𝕜 (φ i)).toLinearMap := by
  refine le_antisymm ?_ (fun f hf ↦ ⟨f, ?_⟩)
  · rintro _ ⟨f, rfl⟩; refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
    change WeakDual.dualObliqueProj p φ f (φ i) = 0
    rw [WeakDual.dualObliqueProj_apply_apply, h.obliqueProj_self i, map_zero]
  · change WeakDual.dualObliqueProj p φ f = f
    rw [WeakDual.dualObliqueProj_apply]
    have h0 : ∑ i, (f (φ i)) • p i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hi : f (φ i) = 0 := (Submodule.mem_iInf _).mp hf i
      rw [hi, zero_smul]
    rw [h0, sub_zero]

end FiniteRankOperators

section DirectSumDecompositions
variable {𝕜 E ι : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [Finite ι]

/-- Direct-sum decomposition $E = \bigl(\bigcap_i \ker p_i\bigr) \oplus \mathrm{span}(\varphi)$
induced by a finite biorthogonal pair $(p, \varphi)$. -/
theorem WeakDual.isCompl_obliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    IsCompl (⨅ i, LinearMap.ker (p i).toLinearMap) (Submodule.span 𝕜 (Set.range φ)) := by
  cases nonempty_fintype ι
  rw [← WeakDual.range_obliqueProj h, ← WeakDual.ker_obliqueProj h]
  exact isCompl_range_ker_of_comp_self
    (congr_arg ContinuousLinearMap.toLinearMap (WeakDual.obliqueProj_comp_self h))

/-- Dual direct-sum decomposition
$E' = \bigl(\bigcap_i \ker \mathrm{ev}_{\varphi_i}\bigr) \oplus \mathrm{span}(p)$ in `WeakDual 𝕜 E`
induced by a finite biorthogonal pair $(p, \varphi)$. -/
theorem WeakDual.isCompl_dualObliqueProj {p : ι → WeakDual 𝕜 E} {φ : ι → E}
    (h : WeakDual.IsBiorthogonal p φ) :
    IsCompl (⨅ i, LinearMap.ker (WeakDual.evalCLM 𝕜 (φ i)).toLinearMap)
      (Submodule.span 𝕜 (Set.range p)) := by
  cases nonempty_fintype ι
  rw [← WeakDual.range_dualObliqueProj h, ← WeakDual.ker_dualObliqueProj h]
  exact isCompl_range_ker_of_comp_self
    (congr_arg ContinuousLinearMap.toLinearMap (WeakDual.dualObliqueProj_comp_self h))

end DirectSumDecompositions

section BarrelledRetract

/-- Permanence of barrelledness under continuous linear retracts: if $E$ is barrelled over
$\mathbb{K}$ and $i \colon M \to_{L[\mathbb{K}]} E$, $r \colon E \to_{L[\mathbb{K}]} M$ satisfy
$r(i(x)) = x$ for all $x \in M$, then $M$ is barrelled over $\mathbb{K}$. -/
theorem BarrelledSpace.of_retract {𝕜 M E : Type*} [SeminormedRing 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [BarrelledSpace 𝕜 E]
    (i : M →L[𝕜] E) (r : E →L[𝕜] M) (hr : ∀ x, r (i x) = x) :
    BarrelledSpace 𝕜 M :=
  ⟨fun p hp ↦ by
    have hc : Continuous ((p.comp r.toLinearMap) ∘ i) :=
      (Seminorm.continuous_of_lowerSemicontinuous (p.comp r.toLinearMap)
        (hp.comp r.continuous)).comp i.continuous
    exact hc.congr fun x ↦ congr_arg p (hr x)⟩

/-- Given a finite biorthogonal pair $(p, \varphi)$ in a barrelled topological module $E$, the
common annihilator subspace $\bigcap_i \ker p_i$ is barrelled in the subspace topology. -/
theorem WeakDual.IsBiorthogonal.barrelledSpace_iInf_ker {𝕜 E ι : Type*} [SeminormedCommRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] [Finite ι]
    {p : ι → WeakDual 𝕜 E} {φ : ι → E} (h : WeakDual.IsBiorthogonal p φ) :
    BarrelledSpace 𝕜 ↥(⨅ i, LinearMap.ker (p i).toLinearMap) := by
  cases nonempty_fintype ι
  let S : Submodule 𝕜 E := ⨅ i, LinearMap.ker (p i).toLinearMap
  let r : E →L[𝕜] S := (WeakDual.obliqueProj p φ).codRestrict S fun x ↦
    (Submodule.mem_iInf _).mpr fun i ↦ h.apply_obliqueProj i x
  exact BarrelledSpace.of_retract S.subtypeL r fun x ↦
    Subtype.ext (WeakDual.obliqueProj_apply_of_mem_iInf_ker p φ x.2)

/-- For any finite linearly independent family $p \colon \iota \to E'$ in `WeakDual 𝕜 E` on a
barrelled topological vector space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the
finite-codimension subspace $\bigcap_i \ker p_i$ is barrelled. -/
theorem WeakDual.barrelledSpace_iInf_ker_of_linearIndependent {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] [Finite ι]
    {p : ι → WeakDual 𝕜 E} (hp : LinearIndependent 𝕜 p) :
    BarrelledSpace 𝕜 ↥(⨅ i, LinearMap.ker (p i).toLinearMap) := by
  obtain ⟨φ, hφ⟩ := WeakDual.exists_isBiorthogonal hp
  exact hφ.barrelledSpace_iInf_ker

end BarrelledRetract

end BiorthogonalProjectors

section Witnesses

/-- Infinite-dimensional Hilbert `PtakSpace` witness: the real sequence space
`lp (fun _ : ℕ ↦ ℝ) 2` is a Pták space over $\mathbb{R}$ and is not finite-dimensional. -/
theorem PtakSpace.not_finiteDimensional_lp_two :
    PtakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨inferInstance, fun hfin ↦ ?_⟩
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    classical
    refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
    let ev : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ :=
      { toFun f := f i, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have heval : ev (∑ j ∈ s, c j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at heval
    have hterm : ∀ j, ev (c j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) =
        if j = i then c j else 0 := fun j ↦ by
      change c j * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) : ℕ → ℝ) i = _
      simp [lp.single_apply, Pi.single_apply, eq_comm]
    simpa [hterm, hi] using heval
  exact Infinite.not_finite hli.finite

/-- Sharpness witness for `WeakDual.quadraticSeminorm` without symmetry: the operator on
`EuclideanSpace ℝ (Fin 2)` represented by $\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ is
positive-semidefinite and not symmetric, yet its quadratic seminorm equals the Euclidean norm
$\|x\|$ everywhere. -/
theorem WeakDual.exists_asymmetric_quadraticSeminorm_eq_norm_euclideanSpace :
    ∃ (B₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] WeakDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (hB₁ : ∀ x, 0 ≤ B₁ x x), (∃ x y, B₁ x y ≠ B₁ y x) ∧
        ∀ x, WeakDual.quadraticSeminorm B₁ hB₁ x = ‖x‖ := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let B₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] WeakDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (π₀ - π₁).smulRight (StrongDual.toWeakDual π₀) +
      (π₀ + π₁).smulRight (StrongDual.toWeakDual π₁)
  have hB₁_apply : ∀ x y : EuclideanSpace ℝ (Fin 2),
      B₁ x y = (x 0 - x 1) * y 0 + (x 0 + x 1) * y 1 := fun _ _ ↦ rfl
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin 2), B₁ x x = ‖x‖ ^ 2 := fun x ↦ by
    rw [hB₁_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
  have hB₁_nonneg : ∀ x, 0 ≤ B₁ x x := fun x ↦ by rw [hdiag]; positivity
  refine ⟨B₁, hB₁_nonneg, ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_⟩, fun x ↦ ?_⟩
  · rw [hB₁_apply, hB₁_apply]; simp; norm_num
  · rw [WeakDual.quadraticSeminorm_apply, hdiag, Real.sqrt_sq (norm_nonneg x)]

/-- Non-vacuity witness for `WeakDual.IsBiorthogonal` and `WeakDual.obliqueProj`: on
`EuclideanSpace ℝ (Fin 2)`, the pair $p_0 = \pi_0 + \pi_1$, $\varphi_0 = e_0$ is biorthogonal and
induces a non-self-adjoint oblique projector onto $\ker(\pi_0 + \pi_1)$ along $\mathbb{R} e_0$. -/
theorem WeakDual.exists_nontrivial_obliqueProj_euclideanSpace :
    ∃ (p : Fin 1 → WeakDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (φ : Fin 1 → EuclideanSpace ℝ (Fin 2)), WeakDual.IsBiorthogonal p φ ∧
        ∃ x y : EuclideanSpace ℝ (Fin 2),
          ⟪WeakDual.obliqueProj p φ x, y⟫_ℝ ≠ ⟪x, WeakDual.obliqueProj p φ y⟫_ℝ := by
  let πsum : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  let p : Fin 1 → WeakDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ StrongDual.toWeakDual πsum
  let φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  have hbio : WeakDual.IsBiorthogonal p φ :=
    ⟨fun _ ↦ by change πsum (EuclideanSpace.single 0 1) = 1; simp [πsum],
     fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨p, φ, hbio, e₁, e₀, ?_⟩
  rw [hbio.obliqueProj_self 0, inner_zero_right, WeakDual.obliqueProj_apply, Fintype.sum_unique,
    inner_sub_left, inner_smul_left]
  have hp1 : p 0 e₁ = 1 := by change πsum e₁ = 1; simp [πsum, e₁]
  rw [hp1]; simp [φ, e₀, e₁, PiLp.inner_apply]

end Witnesses

end PaperLib
