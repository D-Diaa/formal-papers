/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Quasi-Completeness, Complex Compact Convex Hulls, and Locally Convex Quotients

This file develops reusable foundations for quasi-complete locally convex topological vector spaces
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

- Scalar equivalence of quasi-completeness over $\mathbb{K}$ and $\mathbb{R}$, together with
  Cauchy-filter and bounded-Cauchy-net characterizations of `QuasiCompleteSpace`.
- Total boundedness of complex balanced and absolutely convex hulls of totally bounded sets in
  locally convex uniform spaces, and compactness of `closedAbsConvexHull 𝕜 s` in a quasi-complete
  locally convex space.
- Dual point separation over $\mathbb{K}$, permanence of `LocallyConvexSpace` under open
  surjective linear maps and submodule quotients, and the canonical continuous evaluation map
  $\iota_E \colon E \to (E')'_{\mathrm{weak}*}$.

## Main declarations

- `quasiCompleteSpace_rclike_iff_real`, `QuasiCompleteSpace.to_real`, `QuasiCompleteSpace.of_real`:
  equivalence of real and complex quasi-completeness.
- `quasiCompleteSpace_iff_cauchy_le_nhds`, `QuasiCompleteSpace.tendsto_of_cauchy_isVonNBounded`,
  `quasiCompleteSpace_iff_net_tendsto`: filter and net convergence characterizations of
  quasi-completeness.
- `convexHull_rclike_eq_real`, `TotallyBounded.balancedHull_rclike`,
  `TotallyBounded.absConvexHull_rclike`, `IsCompact.closedAbsConvexHull_rclike`,
  `TotallyBounded.closedAbsConvexHull_rclike`:
  precompactness and compactness of complex closed absolutely convex hulls.
- `LocallyConvexSpace.separatingDual_rclike`, `LocallyConvexSpace.of_isOpenMap_surjective`,
  `Submodule.locallyConvexSpace_quotient`: dual separation and quotient local convexity.
- `ContinuousLinearMap.canonicalDualMap`, `LinearMap.evalDualLinear`: canonical evaluation
  embeddings of $E$ into $(E')'_{\mathrm{weak}*}$ and the algebraic bidual.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise Uniformity

section QuasiCompleteness

section ScalarTransfer

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [ContinuousSMul 𝕜 E]

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, quasi-completeness of $E$ over $\mathbb{K}$
and over $\mathbb{R}$ are equivalent. -/
theorem quasiCompleteSpace_rclike_iff_real : QuasiCompleteSpace 𝕜 E ↔ QuasiCompleteSpace ℝ E :=
  ⟨fun ⟨h⟩ ↦ ⟨fun _ hs hcl ↦ h (hs.extend_scalars 𝕜) hcl⟩,
    fun ⟨h⟩ ↦ ⟨fun _ hs hcl ↦ h (hs.restrict_scalars ℝ) hcl⟩⟩

/-- Every $\mathbb{K}$-quasi-complete space is $\mathbb{R}$-quasi-complete. -/
theorem QuasiCompleteSpace.to_real (h : QuasiCompleteSpace 𝕜 E) : QuasiCompleteSpace ℝ E :=
  quasiCompleteSpace_rclike_iff_real.mp h

/-- Every $\mathbb{R}$-quasi-complete space is $\mathbb{K}$-quasi-complete. -/
theorem QuasiCompleteSpace.of_real (h : QuasiCompleteSpace ℝ E) : QuasiCompleteSpace 𝕜 E :=
  quasiCompleteSpace_rclike_iff_real.mpr h

end ScalarTransfer

section NetCharacterization

private lemma isVonNBounded_closure_uniform {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousConstSMul 𝕜 E] {s : Set E} (hs : IsVonNBounded 𝕜 s) :
    IsVonNBounded 𝕜 (closure s) := by
  intro V hV
  obtain ⟨W, hW₁, hW₂, hW₃⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨r, hr_pos, hr⟩ := (hs hW₁).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc ↦ ?_⟩
  have hcl : IsClosed (c • W) :=
    isClosedMap_smul_of_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le hr_pos hc)) W hW₂
  exact (closure_minimal (hr c hc) hcl).trans (smul_set_mono hW₃)

/-- A uniform $\mathbb{K}$-module is quasi-complete if and only if every Cauchy filter containing
a von Neumann bounded set converges in $E$. -/
theorem quasiCompleteSpace_iff_cauchy_le_nhds {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousConstSMul 𝕜 E] :
    QuasiCompleteSpace 𝕜 E ↔
      ∀ {f : Filter E}, Cauchy f → (∃ s ∈ f, IsVonNBounded 𝕜 s) → ∃ x : E, f ≤ 𝓝 x := by
  refine ⟨fun ⟨hq⟩ f hf ⟨s, hsf, hs⟩ ↦ ?_, fun h ↦ ⟨fun s hs hcl f hf hfs ↦ ?_⟩⟩
  · have hcomp : IsComplete (closure s) := hq (isVonNBounded_closure_uniform hs) isClosed_closure
    obtain ⟨x, _, hfx⟩ := hcomp f hf (le_principal_iff.mpr (mem_of_superset hsf subset_closure))
    exact ⟨x, hfx⟩
  · obtain ⟨x, hfx⟩ := h hf ⟨s, le_principal_iff.mp hfs, hs⟩
    have hx_cl : x ∈ closure s :=
      mem_closure_iff_clusterPt.mpr (Filter.NeBot.mono hf.1 (le_inf hfx hfs))
    exact ⟨x, hcl.closure_eq ▸ hx_cl, hfx⟩

/-- In a quasi-complete space, every Cauchy net (or filter image) with von Neumann bounded range
converges in $E$. -/
theorem QuasiCompleteSpace.tendsto_of_cauchy_isVonNBounded {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousConstSMul 𝕜 E] [QuasiCompleteSpace 𝕜 E]
    {l : Filter ι} {x : ι → E} (hx_bdd : IsVonNBounded 𝕜 (range x))
    (hx_cauchy : Cauchy (l.map x)) : ∃ v : E, Tendsto x l (𝓝 v) :=
  quasiCompleteSpace_iff_cauchy_le_nhds.mp inferInstance hx_cauchy
    ⟨range x, mem_map.mpr (Eventually.of_forall mem_range_self), hx_bdd⟩

section UniverseNet

universe u

/-- Net characterization of quasi-completeness: a uniform $\mathbb{K}$-module $E$ is
quasi-complete if and only if every bounded Cauchy net in $E$ converges in $E$. -/
theorem quasiCompleteSpace_iff_net_tendsto {𝕜 : Type*} {E : Type u} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousConstSMul 𝕜 E] :
    QuasiCompleteSpace 𝕜 E ↔
      ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (x : ι → E),
        IsVonNBounded 𝕜 (range x) → Cauchy (atTop.map x) → ∃ v : E, Tendsto x atTop (𝓝 v) := by
  refine ⟨fun h _ _ _ _ x hx_bdd hx_cau ↦
      h.tendsto_of_cauchy_isVonNBounded hx_bdd hx_cau, fun h ↦ ?_⟩
  rw [quasiCompleteSpace_iff_cauchy_le_nhds]
  intro f hf ⟨s, hsf, hs_bdd⟩
  let ι := { p : s × Set E // p.2 ∈ f ∧ (p.1 : E) ∈ p.2 }
  let _ : Preorder ι :=
    { le := fun p q ↦ q.1.2 ⊆ p.1.2
      le_refl := fun _ ↦ Subset.rfl
      le_trans := fun _ _ _ hpq hqr ↦ hqr.trans hpq }
  have hdir : IsDirectedOrder ι := ⟨fun p q ↦ by
    obtain ⟨y, hy⟩ := hf.1.nonempty_of_mem (inter_mem (inter_mem p.2.1 q.2.1) hsf)
    exact ⟨⟨(⟨y, hy.2⟩, p.1.2 ∩ q.1.2), inter_mem p.2.1 q.2.1, hy.1⟩,
      inter_subset_left, inter_subset_right⟩⟩
  obtain ⟨y₀, hy₀⟩ := hf.1.nonempty_of_mem hsf
  have hne : Nonempty ι := ⟨⟨(⟨y₀, hy₀⟩, univ), univ_mem, mem_univ _⟩⟩
  let x : ι → E := fun p ↦ p.1.1.1
  have hx_bdd : IsVonNBounded 𝕜 (range x) := hs_bdd.subset (by
    rintro _ ⟨p, rfl⟩
    exact p.1.1.2)
  have hx_le : atTop.map x ≤ f := fun A hA ↦ by
    obtain ⟨y, hy⟩ := hf.1.nonempty_of_mem (inter_mem hA hsf)
    refine mem_map.mpr (mem_atTop_sets.mpr
      ⟨⟨(⟨y, hy.2⟩, A ∩ s), inter_mem hA hsf, hy⟩, fun q hq ↦ ?_⟩)
    exact (hq q.2.2).1
  have hx_cauchy : Cauchy (atTop.map x) := hf.mono hx_le
  obtain ⟨v, hv⟩ := @h ι _ hdir hne x hx_bdd hx_cauchy
  refine ⟨v, fun U hU ↦ ?_⟩
  obtain ⟨W, ⟨hW_uni, _⟩, hWU⟩ := (UniformSpace.hasBasis_nhds v).mem_iff.mp hU
  obtain ⟨V, hV, hV_symm, hVV⟩ := comp_symm_mem_uniformity_sets hW_uni
  obtain ⟨A, hA, hAV⟩ := (cauchy_iff.mp hf).2 V hV
  obtain ⟨y, hyV, hyA⟩ := hx_cauchy.1.nonempty_of_mem
    (inter_mem (hv (SetRel.ball_mem_nhds v hV)) (hx_le hA))
  refine mem_of_superset hA fun z hz ↦ hWU ?_
  have hzy : (z, y) ∈ V := hV_symm.symm y z (hAV (mk_mem_prod hyA hz))
  exact hVV ⟨y, hzy, hyV⟩

end UniverseNet

end NetCharacterization

end QuasiCompleteness

section ComplexAbsConvexHull

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the $\mathbb{K}$-convex hull of a set
equals its $\mathbb{R}$-convex hull. -/
theorem convexHull_rclike_eq_real (s : Set E) : convexHull 𝕜 s = convexHull ℝ s :=
  Subset.antisymm
    (convexHull_min (subset_convexHull ℝ s)
      (convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ s)))
    (convexHull_min (subset_convexHull 𝕜 s)
      (convex_RCLike_iff_convex_real.mp (convex_convexHull 𝕜 s)))

variable [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The $\mathbb{K}$-balanced hull of a totally bounded subset in a uniform $\mathbb{K}$-vector
space is totally bounded. -/
theorem TotallyBounded.balancedHull_rclike {s : Set E} (hs : TotallyBounded s) :
    TotallyBounded (balancedHull 𝕜 s) := by
  have hs_bdd : IsVonNBounded 𝕜 s := hs.isVonNBounded 𝕜
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
  intro W hW
  obtain ⟨U, hU_open, hU0, hU_sub⟩ := exists_open_nhds_zero_add_subset hW
  obtain ⟨V, ⟨hV_nhds, hV_bal⟩, hVU⟩ :=
    (nhds_basis_balanced 𝕜 E).mem_iff.mp (hU_open.mem_nhds hU0)
  obtain ⟨R, hR_pos, hR⟩ := (hs_bdd hV_nhds).exists_pos
  have hδ_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  obtain ⟨F, hF_sub, hFc, hF_cover⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_closedBall (0 : 𝕜) 1).totallyBounded
      R⁻¹ hδ_pos
  obtain ⟨T, hT_fin, hT_cover⟩ := totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp hs V hV_nhds
  refine ⟨(fun p : 𝕜 × E ↦ p.1 • p.2) '' (F ×ˢ T),
    (Set.Finite.prod hFc hT_fin).image _, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, x, hx, rfl⟩ := mem_balancedHull_iff.mp hz
  have ha_ball : a ∈ Metric.closedBall (0 : 𝕜) 1 := by simpa [Metric.mem_closedBall] using ha
  obtain ⟨c, hcF, hac⟩ := mem_iUnion₂.mp (hF_cover ha_ball)
  rw [Metric.mem_ball, dist_eq_norm] at hac
  obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.mp (hT_cover hx)
  rcases hxy with ⟨v, hvV, hyvx⟩
  have hdiff : (a - c) • x ∈ V := by
    by_cases h0 : a - c = 0
    · rw [h0, zero_smul]
      exact hV_bal.zero_mem ⟨0, mem_of_mem_nhds hV_nhds⟩
    · have hinv : R ≤ ‖(a - c)⁻¹‖ := by
        rw [norm_inv, le_inv_comm₀ hR_pos (norm_pos_iff.mpr h0)]
        exact hac.le
      have hx_smul := hR (a - c)⁻¹ hinv hx
      rwa [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero h0), inv_inv] at hx_smul
  have hc_norm : ‖c‖ ≤ 1 := by
    have hc_mem := hF_sub hcF
    rwa [Metric.mem_closedBall, dist_zero_right] at hc_mem
  have hcv : c • v ∈ V := hV_bal.smul_mem hc_norm hvV
  have hsum : (a - c) • x + c • v ∈ W :=
    hU_sub (Set.add_mem_add (hVU hdiff) (hVU hcv))
  have hdecomp : a • x = c • y + ((a - c) • x + c • v) := by
    have hyvx' : y + v = x := hyvx
    rw [← hyvx']
    simp only [smul_add, sub_smul]
    abel
  refine mem_iUnion₂.mpr ⟨c • y, ⟨(c, y), mk_mem_prod hcF hyT, rfl⟩, ?_⟩
  exact ⟨(a - c) • x + c • v, hsum, hdecomp.symm⟩

variable [LocallyConvexSpace ℝ E]

/-- In a locally convex uniform $\mathbb{K}$-vector space ($\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$), the $\mathbb{K}$-absolutely convex hull of a totally bounded subset is totally
bounded. -/
theorem TotallyBounded.absConvexHull_rclike {s : Set E} (hs : TotallyBounded s) :
    TotallyBounded (absConvexHull 𝕜 s) := by
  have hsmul : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  rw [absConvexHull_eq_convexHull_balancedHull, convexHull_rclike_eq_real]
  exact hs.balancedHull_rclike.convexHull

/-- In a quasi-complete locally convex uniform $\mathbb{K}$-vector space ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$), the closed $\mathbb{K}$-absolutely convex hull of a totally bounded
subset is compact. -/
theorem TotallyBounded.closedAbsConvexHull_rclike [QuasiCompleteSpace 𝕜 E] {s : Set E}
    (hs : TotallyBounded s) : IsCompact (closedAbsConvexHull 𝕜 s) := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull]
  exact isCompact_closure_of_totallyBounded_quasiComplete (𝕜 := 𝕜) hs.absConvexHull_rclike

/-- In a quasi-complete locally convex uniform $\mathbb{K}$-vector space ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$), the closed $\mathbb{K}$-absolutely convex hull of a compact subset
is compact. -/
theorem IsCompact.closedAbsConvexHull_rclike [QuasiCompleteSpace 𝕜 E] {s : Set E}
    (hs : IsCompact s) : IsCompact (closedAbsConvexHull 𝕜 s) :=
  hs.totallyBounded.closedAbsConvexHull_rclike

end ComplexAbsConvexHull

section SeparatingDualAndQuotients

/-- Every $T_1$ locally convex topological vector space over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ has a separating continuous dual. -/
theorem LocallyConvexSpace.separatingDual_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : SeparatingDual 𝕜 E := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx.symm
  simp only [map_zero] at hφ
  exact ⟨φ, fun h0 ↦ by simp [h0] at hφ⟩

/-- Local convexity over $\mathbb{R}$ descends along any continuous, open, surjective linear
map. -/
theorem LocallyConvexSpace.of_isOpenMap_surjective {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [LocallyConvexSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (q : E →ₗ[ℝ] F) (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Surjective q) :
    LocallyConvexSpace ℝ F := by
  rw [locallyConvexSpace_iff_exists_convex_subset]
  intro y U hU
  obtain ⟨x, rfl⟩ := hq_surj y
  obtain ⟨V, hV_nhds, hV_conv, hVU⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset ℝ E).mp inferInstance x (q ⁻¹' U)
      (hq_cont.continuousAt.preimage_mem_nhds hU)
  exact ⟨q '' V, hq_open.image_mem_nhds hV_nhds, hV_conv.linear_image q,
    image_subset_iff.mpr hVU⟩

/-- Any quotient of a locally convex topological vector space by a submodule is locally convex. -/
theorem Submodule.locallyConvexSpace_quotient {R E : Type*} [Ring R] [SMul ℝ R]
    [AddCommGroup E] [Module R E] [Module ℝ E] [IsScalarTower ℝ R E]
    [TopologicalSpace E] [ContinuousAdd E] [LocallyConvexSpace ℝ E] (S : Submodule R E) :
    LocallyConvexSpace ℝ (E ⧸ S) :=
  let q : E →ₗ[ℝ] (E ⧸ S) :=
    { toFun := S.mkQ
      map_add' := fun x y ↦ S.mkQ.map_add x y
      map_smul' := fun _ _ ↦ rfl }
  LocallyConvexSpace.of_isOpenMap_surjective q S.continuous_mkQ S.isOpenMap_mkQ S.mkQ_surjective

end SeparatingDualAndQuotients

section CanonicalDualEmbedding

namespace ContinuousLinearMap

variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- The canonical continuous linear map $\iota_E \colon E \to (E')'_{\mathrm{weak}*}$ sending
$x \in E$ to evaluation at $x$ on the strong dual $E'$. -/
def canonicalDualMap : E →L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E) where
  toFun x := StrongDual.toWeakDual (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x)
  map_add' x y := DFunLike.ext _ _ fun φ ↦ map_add φ x y
  map_smul' c x := DFunLike.ext _ _ fun φ ↦ map_smul φ c x
  cont := WeakDual.continuous_of_continuous_eval fun φ ↦ φ.continuous

/-- Definitional unfolding of `canonicalDualMap`. -/
theorem canonicalDualMap_def (x : E) :
    canonicalDualMap 𝕜 E x =
      StrongDual.toWeakDual (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) x) :=
  rfl

/-- Evaluation of `canonicalDualMap` on a dual functional. -/
@[simp, grind =]
theorem canonicalDualMap_apply (x : E) (φ : StrongDual 𝕜 E) :
    canonicalDualMap 𝕜 E x φ = φ x := rfl

end ContinuousLinearMap

namespace LinearMap

variable (𝕜 E : Type*) [CommRing 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The canonical linear map $\iota_E \colon E \to (E')^*$ sending $x \in E$ to the algebraic
evaluation functional $\varphi \mapsto \varphi(x)$ on $E'$. -/
def evalDualLinear : E →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := by ext φ; exact map_add φ x y
  map_smul' c x := by ext φ; exact map_smul φ c x

/-- Definitional unfolding of `evalDualLinear` as an evaluation function on $E'$. -/
theorem evalDualLinear_def (x : E) :
    (evalDualLinear 𝕜 E x : StrongDual 𝕜 E → 𝕜) = fun φ ↦ φ x :=
  rfl

/-- Evaluation of `evalDualLinear` on a dual functional. -/
@[simp, grind =]
theorem evalDualLinear_apply (x : E) (φ : StrongDual 𝕜 E) :
    evalDualLinear 𝕜 E x φ = φ x := rfl

/-- On a space with separating continuous dual, `evalDualLinear` is injective. -/
theorem evalDualLinear_injective [SeparatingDual 𝕜 E] :
    Injective (evalDualLinear 𝕜 E) := by
  intro x y hxy
  exact (SeparatingDual.eq_iff_forall_dual_eq).mpr fun φ ↦ congrArg (fun l ↦ l φ) hxy

end LinearMap

namespace ContinuousLinearMap

variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- On a space with separating continuous dual, `canonicalDualMap` is injective. -/
theorem canonicalDualMap_injective [SeparatingDual 𝕜 E] :
    Injective (canonicalDualMap 𝕜 E) := by
  intro x y hxy
  exact (SeparatingDual.eq_iff_forall_dual_eq).mpr fun φ ↦ DFunLike.congr_fun hxy φ

end ContinuousLinearMap

end CanonicalDualEmbedding
