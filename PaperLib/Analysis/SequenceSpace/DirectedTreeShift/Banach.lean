/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.DirectedTreeShift.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Banach Sequence Spaces and Bounded Directed-Tree Backward Shifts

Fréchet sequence space structures, separability on countable discrete index sets, nontriviality,
and concrete bounded weighted backward shifts on `C₀(V, 𝕜)` and `lp (fun _ : V ↦ 𝕜) p`
(`1 ≤ p ≤ ∞`) over locally out-finite digraphs with at most one parent per vertex, proved under
standard Lean axioms.

## Main declarations

* `SequenceSpace.exists_finsum_outNeighborSet_norm_le_of_ncard_le`: uniform out-degree and uniform
  weight bounds imply a uniform child-weight norm-sum bound.
* `SequenceSpace.c0FrechetSequenceSpace`, `SequenceSpace.separableSpace_c0`,
  `SequenceSpace.nontrivial_c0`, `SequenceSpace.isTreeBackwardInv_c0`,
  `SequenceSpace.c0TreeBackwardShiftCLM`, `SequenceSpace.c0TreeBackwardShiftCLM_single_of_adj`,
  `SequenceSpace.c0TreeBackwardShiftCLM_single_of_isSource`,
  `SequenceSpace.norm_c0TreeBackwardShiftCLM_apply_le`,
  `SequenceSpace.opNorm_c0TreeBackwardShiftCLM_le`,
  `SequenceSpace.not_injective_c0TreeBackwardShiftCLM_of_branching`: Fréchet sequence space
  structure, separability, and bounded tree backward shifts on `C₀(V, 𝕜)`.
* `SequenceSpace.lpFrechetSequenceSpace`, `SequenceSpace.separableSpace_lp`,
  `SequenceSpace.nontrivial_lp`, `SequenceSpace.isTreeBackwardInv_lp`,
  `SequenceSpace.lpTreeBackwardShiftCLM`, `SequenceSpace.lpTreeBackwardShiftCLM_single_of_adj`,
  `SequenceSpace.lpTreeBackwardShiftCLM_single_of_isSource`,
  `SequenceSpace.norm_lpTreeBackwardShiftCLM_apply_le`,
  `SequenceSpace.opNorm_lpTreeBackwardShiftCLM_le`,
  `SequenceSpace.not_injective_lpTreeBackwardShiftCLM_of_branching`: Fréchet sequence space
  structure, separability, and bounded tree backward shifts on `lp (fun _ : V ↦ 𝕜) p` (`1 ≤ p ≤ ∞`).
-/

public section

open Filter Function Set Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

private theorem separableSpace_rcLike (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace 𝕜 := by
  let φ : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hcont : Continuous φ := (RCLike.continuous_ofReal.comp continuous_fst).add
    ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hrange : Set.range φ = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hrange]
  exact TopologicalSpace.isSeparable_range hcont

private lemma norm_finsum_mul_le {𝕜 V : Type*} [RCLike 𝕜] {s : Set V} (hs : s.Finite)
    {w f : V → 𝕜} (M B : ℝ) (hB0 : 0 ≤ B) (hw : (∑ᶠ u ∈ s, ‖w u‖) ≤ M)
    (hf : ∀ u ∈ hs.toFinset, ‖f u‖ ≤ B) :
    ‖∑ᶠ u ∈ s, w u * f u‖ ≤ M * B := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  rw [finsum_mem_eq_finite_toFinset_sum _ hs] at hw
  calc ‖∑ u ∈ hs.toFinset, w u * f u‖
      ≤ ∑ u ∈ hs.toFinset, ‖w u * f u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ hs.toFinset, ‖w u‖ * B := Finset.sum_le_sum fun u hu ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf u hu) (norm_nonneg _)
    _ = (∑ u ∈ hs.toFinset, ‖w u‖) * B := (Finset.sum_mul ..).symm
    _ ≤ M * B := mul_le_mul_of_nonneg_right hw hB0

/-- Uniformly bounded out-degree (`≤ K`) and uniformly bounded weights (`‖w u‖ ≤ C`) yield a
uniform bound on `∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖`. -/
theorem exists_finsum_outNeighborSet_norm_le_of_ncard_le {𝕜 V : Type*} [SeminormedAddCommGroup 𝕜]
    {D : Digraph V} (hfin : D.IsOutLocallyFinite) {K : ℕ}
    (hdeg : ∀ v : V, (D.outNeighborSet v).ncard ≤ K) {w : V → 𝕜}
    (hw : ∃ C : ℝ, ∀ u : V, ‖w u‖ ≤ C) :
    ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M := by
  obtain ⟨C, hC⟩ := hw
  refine ⟨(K : ℝ) * max C 0, fun v ↦ ?_⟩
  have hf := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  have hcard : hf.toFinset.card ≤ K := by simpa [Set.ncard_eq_toFinset_card _ hf] using hdeg v
  calc ∑ u ∈ hf.toFinset, ‖w u‖
      ≤ ∑ _u ∈ hf.toFinset, max C 0 := Finset.sum_le_sum fun u _ ↦ (hC u).trans (le_max_left C 0)
    _ = (hf.toFinset.card : ℝ) * max C 0 := by simp
    _ ≤ (K : ℝ) * max C 0 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_max_right C 0)

/-! ### Section 1: Weighted Backward Shifts on `C₀(V, 𝕜)` -/

section C0TreeShift

/-- Canonical `IsFrechetSequenceSpace` structure on `C₀(V, 𝕜)` (exported as `def` to avoid
instance diamonds with specialized `ℕ`/`ℤ` instances). -/
@[instance_reducible] noncomputable def c0FrechetSequenceSpace (𝕜 V : Type*) [RCLike 𝕜]
    [TopologicalSpace V] : IsFrechetSequenceSpace 𝕜 V C₀(V, 𝕜) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := ZeroAtInftyContinuousMap.evalCLM 𝕜
  coord_injective _ _ h := DFunLike.ext _ _ fun v ↦ by
    simpa only [ZeroAtInftyContinuousMap.evalCLM_apply] using congrFun h v

/-- Coordinate evaluation in `c0FrechetSequenceSpace` is function application. -/
@[grind =] theorem c0FrechetSequenceSpace_coord_apply {𝕜 V : Type*} [RCLike 𝕜]
    [TopologicalSpace V] (v : V) (f : C₀(V, 𝕜)) :
    @seqCoord 𝕜 V C₀(V, 𝕜) _ _ _ _ (c0FrechetSequenceSpace 𝕜 V) v f = f v := by
  exact ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 v f

/-- `C₀(V, 𝕜)` on a countable discrete index type `V` is separable. -/
theorem separableSpace_c0 (𝕜 V : Type*) [RCLike 𝕜] [TopologicalSpace V] [DiscreteTopology V]
    [Countable V] : TopologicalSpace.SeparableSpace C₀(V, 𝕜) := by
  classical
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rcLike 𝕜
  set S : Set C₀(V, 𝕜) := ⋃ v : V, Set.range (ZeroAtInftyContinuousMap.singleCLM ℕ v)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun v ↦
    TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℕ v).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun v _ ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨v, f v,
          ZeroAtInftyContinuousMap.singleCLM_apply v (f v)⟩))

/-- `C₀(V, 𝕜)` on a nonempty discrete index type `V` is nontrivial. -/
theorem nontrivial_c0 (𝕜 V : Type*) [RCLike 𝕜] [TopologicalSpace V] [DiscreteTopology V]
    [Nonempty V] : Nontrivial C₀(V, 𝕜) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨ZeroAtInftyContinuousMap.single v₀ (1 : 𝕜), 0, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : C₀(V, 𝕜) ↦ f v₀) h; simp at h0

section C0Ops
variable {𝕜 V : Type*} [RCLike 𝕜] [TopologicalSpace V] [DiscreteTopology V]

private theorem tendsto_treeBackward_cofinite {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) (f : C₀(V, 𝕜)) :
    Tendsto (fun v : V ↦ ∑ᶠ u ∈ D.outNeighborSet v, w u * f u) cofinite (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  have hS : {u : V | ¬ ‖f u‖ < ε / (2 * C)}.Finite := eventually_cofinite.mp
    (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite (ε / (2 * C)) (by positivity))
  refine (hS.biUnion fun u _ ↦ (hpar u).finite).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hv
  by_contra hnot
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
  have hf_v := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v
  have hle := norm_finsum_mul_le hf_v C (ε / (2 * C)) (by positivity)
    ((hM v).trans (le_max_left M 1)) (f := ⇑f) fun u hu ↦ by
      by_contra hbad
      exact hnot u (not_lt_of_gt (lt_of_not_ge hbad)) (hf_v.mem_toFinset.mp hu)
  have hlt : C * (ε / (2 * C)) < ε := by
    rw [show C * (ε / (2 * C)) = ε / 2 by field_simp [hC.ne']]; exact half_lt_self hε
  exact hv.not_gt (hle.trans_lt hlt)

/-- `C₀(V, 𝕜)` is invariant under the weighted backward shift on `(D, w)`. -/
theorem isTreeBackwardInv_c0 {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    @IsTreeBackwardInv 𝕜 V C₀(V, 𝕜) _ _ _ _ (c0FrechetSequenceSpace 𝕜 V) D w := by
  intro f
  exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete _ (tendsto_treeBackward_cofinite hfin hpar hbdd f),
    fun _ ↦ by simp [c0FrechetSequenceSpace_coord_apply]⟩

/-- **Weighted backward shift on `C₀(V, 𝕜)`** over a locally out-finite digraph `D`. -/
noncomputable def c0TreeBackwardShiftCLM (D : Digraph V) (hfin : D.IsOutLocallyFinite)
    (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) (w : V → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    C₀(V, 𝕜) →L[𝕜] C₀(V, 𝕜) :=
  @treeBackwardShiftCLM 𝕜 V C₀(V, 𝕜) _ _ _ _ (c0FrechetSequenceSpace 𝕜 V) D hfin w
    (isTreeBackwardInv_c0 hfin hpar hbdd)

/-- Definitional unfolding of `SequenceSpace.c0TreeBackwardShiftCLM`. -/
theorem c0TreeBackwardShiftCLM_def (D : Digraph V) (hfin : D.IsOutLocallyFinite)
    (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) (w : V → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    c0TreeBackwardShiftCLM D hfin hpar w hbdd =
      @treeBackwardShiftCLM 𝕜 V C₀(V, 𝕜) _ _ _ _ (c0FrechetSequenceSpace 𝕜 V) D hfin w
        (isTreeBackwardInv_c0 hfin hpar hbdd) := by rfl

@[simp, grind =] theorem c0TreeBackwardShiftCLM_apply (D : Digraph V) (hfin : D.IsOutLocallyFinite)
    (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) (w : V → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) (f : C₀(V, 𝕜)) (v : V) :
    c0TreeBackwardShiftCLM D hfin hpar w hbdd f v = ∑ᶠ u ∈ D.outNeighborSet v, w u * f u := by
  have h := @coord_treeBackwardShiftCLM 𝕜 V C₀(V, 𝕜) _ _ _ _ (c0FrechetSequenceSpace 𝕜 V) D hfin w
    (isTreeBackwardInv_c0 hfin hpar hbdd) f v
  rw [← c0TreeBackwardShiftCLM_def] at h; simpa only [c0FrechetSequenceSpace_coord_apply] using h

section C0Lemmas
variable {D : Digraph V} (hfin : D.IsOutLocallyFinite)
  (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
  (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M)

/-- Finite-`Finset` sum evaluation of `c0TreeBackwardShiftCLM`. -/
theorem c0TreeBackwardShiftCLM_apply_eq_sum (f : C₀(V, 𝕜)) (v : V) :
    c0TreeBackwardShiftCLM D hfin hpar w hbdd f v =
      ∑ u ∈ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v).toFinset, w u * f u := by
  rw [c0TreeBackwardShiftCLM_apply,
    finsum_mem_eq_finite_toFinset_sum _ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v)]

/-- Action of `c0TreeBackwardShiftCLM` on `single u 1` when `D.Adj p u`. -/
theorem c0TreeBackwardShiftCLM_single_of_adj [DecidableEq V] {p u : V} (hpu : D.Adj p u) :
    c0TreeBackwardShiftCLM D hfin hpar w hbdd (ZeroAtInftyContinuousMap.single u (1 : 𝕜)) =
      ZeroAtInftyContinuousMap.single p (w u) := by
  have h := @treeBackwardShiftCLM_eq_smul_of_adj 𝕜 V C₀(V, 𝕜) _ _ _ _
    (c0FrechetSequenceSpace 𝕜 V) D hfin p u (hpar u) w (isTreeBackwardInv_c0 hfin hpar hbdd) hpu
    (ZeroAtInftyContinuousMap.single u (1 : 𝕜)) (ZeroAtInftyContinuousMap.single p (1 : 𝕜))
    (by simp [c0FrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [c0FrechetSequenceSpace_coord_apply, hz])
    (by simp [c0FrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [c0FrechetSequenceSpace_coord_apply, hz])
  rwa [← c0TreeBackwardShiftCLM_def, ZeroAtInftyContinuousMap.smul_single_one] at h

/-- Action of `c0TreeBackwardShiftCLM` on `single u 1` at a source `u` of `D`. -/
theorem c0TreeBackwardShiftCLM_single_of_isSource [DecidableEq V] {u : V}
    (hu : D.IsSource u) :
    c0TreeBackwardShiftCLM D hfin hpar w hbdd (ZeroAtInftyContinuousMap.single u (1 : 𝕜)) = 0 := by
  rw [c0TreeBackwardShiftCLM_def]
  exact @treeBackwardShiftCLM_eq_zero_of_isSource 𝕜 V C₀(V, 𝕜) _ _ _ _
    (c0FrechetSequenceSpace 𝕜 V) D hfin w (isTreeBackwardInv_c0 hfin hpar hbdd) u hu
    (ZeroAtInftyContinuousMap.single u (1 : 𝕜))
    fun z hz ↦ by simp [c0FrechetSequenceSpace_coord_apply, hz]

/-- Pointwise norm bound `‖B_{D, w} f‖ ≤ M * ‖f‖` on `C₀(V, 𝕜)`. -/
theorem norm_c0TreeBackwardShiftCLM_apply_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) (f : C₀(V, 𝕜)) :
    ‖c0TreeBackwardShiftCLM D hfin hpar w hbdd f‖ ≤ M * ‖f‖ :=
  (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hM0 (norm_nonneg f))).mpr fun v ↦ by
    rw [c0TreeBackwardShiftCLM_apply]
    exact norm_finsum_mul_le (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v) M ‖f‖
      (norm_nonneg f) (hM v) fun u _ ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm f u

/-- Operator-norm bound `‖B_{D, w}‖ ≤ M` on `C₀(V, 𝕜)`. -/
theorem opNorm_c0TreeBackwardShiftCLM_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    ‖c0TreeBackwardShiftCLM D hfin hpar w hbdd‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM0
    (norm_c0TreeBackwardShiftCLM_apply_le hfin hpar hbdd hM0 hM)

/-- **Branching non-injectivity on `C₀(V, 𝕜)`**: if `v` has two distinct children `u₁ ≠ u₂`, then
`c0TreeBackwardShiftCLM D hfin hpar w hbdd` is not injective. -/
theorem not_injective_c0TreeBackwardShiftCLM_of_branching {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hv₁ : D.Adj v u₁) (hv₂ : D.Adj v u₂) :
    ¬ Injective (c0TreeBackwardShiftCLM D hfin hpar w hbdd) := by
  classical
  rw [c0TreeBackwardShiftCLM_def]
  exact @not_injective_treeBackwardShiftCLM_of_branching 𝕜 V C₀(V, 𝕜) _ _ _ _
    (c0FrechetSequenceSpace 𝕜 V) D hfin v u₁ u₂ hne hv₁ hv₂ (hpar u₁) (hpar u₂) w
    (isTreeBackwardInv_c0 hfin hpar hbdd) (ZeroAtInftyContinuousMap.single u₁ (1 : 𝕜))
    (ZeroAtInftyContinuousMap.single u₂ (1 : 𝕜))
    (by simp [c0FrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [c0FrechetSequenceSpace_coord_apply, hz])
    (by simp [c0FrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [c0FrechetSequenceSpace_coord_apply, hz])

end C0Lemmas
end C0Ops
end C0TreeShift

/-! ### Section 2: Weighted Backward Shifts on `lp (fun _ : V ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) -/

section LpTreeShift

/-- Canonical `IsFrechetSequenceSpace` structure on `lp (fun _ : V ↦ 𝕜) p` (`1 ≤ p ≤ ∞`), exported
as `def` to avoid diamonds with specialized `ℕ`/`ℤ` instances. -/
@[instance_reducible] noncomputable def lpFrechetSequenceSpace (𝕜 V : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsFrechetSequenceSpace 𝕜 V (lp (fun _ : V ↦ 𝕜) p) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := lp.evalCLM 𝕜 (fun _ : V ↦ 𝕜) p
  coord_injective _ _ h := lp.ext (funext fun v ↦ by
    simpa only [lp.evalCLM_apply] using congrFun h v)

/-- Coordinate evaluation in `lpFrechetSequenceSpace` is function application. -/
@[grind =] theorem lpFrechetSequenceSpace_coord_apply {𝕜 V : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (v : V) (f : lp (fun _ : V ↦ 𝕜) p) :
    @seqCoord 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _ (lpFrechetSequenceSpace 𝕜 V p) v f = f v := by
  exact lp.evalCLM_apply v f

/-- `lp (fun _ : V ↦ 𝕜) p` on a countable index type `V` is separable for `1 ≤ p < ∞`. -/
theorem separableSpace_lp (𝕜 V : Type*) [RCLike 𝕜] [Countable V] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : TopologicalSpace.SeparableSpace (lp (fun _ : V ↦ 𝕜) p) := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rcLike 𝕜
  exact lp.separableSpace hp

/-- `lp (fun _ : V ↦ 𝕜) p` on a nonempty index type `V` is nontrivial for every `p : ℝ≥0∞`. -/
theorem nontrivial_lp (𝕜 V : Type*) [RCLike 𝕜] [Nonempty V] (p : ℝ≥0∞) :
    Nontrivial (lp (fun _ : V ↦ 𝕜) p) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨lp.single p v₀ (1 : 𝕜), 0, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : lp (fun _ : V ↦ 𝕜) p ↦ f v₀) h; simp at h0

section LpOps
variable {𝕜 V : Type*} [RCLike 𝕜]

private lemma child_sum_rpow_le {s : Finset V} {w f : V → 𝕜} {M q : ℝ} (hM0 : 0 ≤ M) (hq : 1 ≤ q)
    (hw : ∑ u ∈ s, ‖w u‖ ≤ M) :
    ‖∑ u ∈ s, w u * f u‖ ^ q ≤ M ^ q * ∑ u ∈ s, ‖f u‖ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hnorm : ‖∑ u ∈ s, w u * f u‖ ≤ ∑ u ∈ s, ‖w u‖ * ‖f u‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))
  set W : ℝ := ∑ u ∈ s, ‖w u‖
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hW_pos : 0 < W
  · have hjensen := (convexOn_rpow hq).map_sum_le (t := s) (w := fun u ↦ ‖w u‖ / W)
      (p := fun u ↦ ‖f u‖) (fun _ _ ↦ div_nonneg (norm_nonneg _) hW0)
      (by rw [← Finset.sum_div, div_self hW_pos.ne']) (fun _ _ ↦ Set.mem_Ici.mpr (norm_nonneg _))
    simp only [smul_eq_mul] at hjensen
    have hrewrite : ∑ u ∈ s, ‖w u‖ / W * ‖f u‖ = (∑ u ∈ s, ‖w u‖ * ‖f u‖) / W := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
    rw [hrewrite, Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hW0] at hjensen
    have hmul : (∑ u ∈ s, ‖w u‖ * ‖f u‖) ^ q ≤ W ^ q * ∑ u ∈ s, ‖w u‖ / W * ‖f u‖ ^ q :=
      (div_le_iff₀' (Real.rpow_pos_of_pos hW_pos q)).mp hjensen
    calc ‖∑ u ∈ s, w u * f u‖ ^ q
        ≤ (∑ u ∈ s, ‖w u‖ * ‖f u‖) ^ q := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
      _ ≤ W ^ q * ∑ u ∈ s, ‖w u‖ / W * ‖f u‖ ^ q := hmul
      _ = ∑ u ∈ s, W ^ q * (‖w u‖ / W) * ‖f u‖ ^ q := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ u ∈ s, M ^ q * ‖f u‖ ^ q := Finset.sum_le_sum fun u hu ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) q)
          have hwu_le : ‖w u‖ ≤ W := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hu
          calc W ^ q * (‖w u‖ / W)
              ≤ W ^ q * (W / W) := mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hwu_le hW0) (Real.rpow_nonneg hW0 q)
            _ = W ^ q := by rw [div_self hW_pos.ne', mul_one]
            _ ≤ M ^ q := Real.rpow_le_rpow hW0 hw hq0.le
      _ = M ^ q * ∑ u ∈ s, ‖f u‖ ^ q := (Finset.mul_sum ..).symm
  · have hw_zero : ∀ u ∈ s, ‖w u‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp
        (le_antisymm (not_lt.mp hW_pos) hW0)
    have hn0 : ‖∑ u ∈ s, w u * f u‖ = 0 := le_antisymm
      (hnorm.trans_eq (Finset.sum_eq_zero fun u hu ↦ by rw [hw_zero u hu, zero_mul]))
      (norm_nonneg _)
    rw [hn0, Real.zero_rpow hq0.ne']
    exact mul_nonneg (Real.rpow_nonneg hM0 q)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)

private lemma finite_sum_treeBackward_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {D : Digraph V} (hfin : D.IsOutLocallyFinite)
    (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) (f : lp (fun _ : V ↦ 𝕜) p)
    (s : Finset V) :
    ∑ v ∈ s, ‖∑ᶠ u ∈ D.outNeighborSet v, w u * f u‖ ^ p.toReal ≤ (M * ‖f‖) ^ p.toReal := by
  classical
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  let chi : V → Finset V :=
    fun v ↦ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v).toFinset
  have hdisj : (s : Set V).PairwiseDisjoint chi := fun v₁ _ v₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hpar u
      ((Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v₁).mem_toFinset.mp hu₁)
      ((Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v₂).mem_toFinset.mp hu₂))
  calc ∑ v ∈ s, ‖∑ᶠ u ∈ D.outNeighborSet v, w u * f u‖ ^ p.toReal
      = ∑ v ∈ s, ‖∑ u ∈ chi v, w u * f u‖ ^ p.toReal := Finset.sum_congr rfl fun v _ ↦ by
          rw [finsum_mem_eq_finite_toFinset_sum _
            (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v)]
    _ ≤ ∑ v ∈ s, M ^ p.toReal * ∑ u ∈ chi v, ‖f u‖ ^ p.toReal := Finset.sum_le_sum fun v _ ↦ by
        refine child_sum_rpow_le hM0 hp1 ?_
        rw [← finsum_mem_eq_finite_toFinset_sum _
          (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v)]
        exact hM v
    _ = M ^ p.toReal * ∑ u ∈ s.biUnion chi, ‖f u‖ ^ p.toReal := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
    _ ≤ M ^ p.toReal * ‖f‖ ^ p.toReal := mul_le_mul_of_nonneg_left
        (lp.sum_rpow_le_norm_rpow (zero_lt_one.trans_le hp1) f _) (Real.rpow_nonneg hM0 _)
    _ = (M * ‖f‖) ^ p.toReal := (Real.mul_rpow hM0 (norm_nonneg f)).symm

private theorem memℓp_treeBackward {p : ℝ≥0∞} [Fact (1 ≤ p)] {D : Digraph V}
    (hfin : D.IsOutLocallyFinite) (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M)
    (f : lp (fun _ : V ↦ 𝕜) p) :
    Memℓp (fun v : V ↦ ∑ᶠ u ∈ D.outNeighborSet v, w u * f u) p := by
  obtain ⟨M, hM⟩ := hbdd
  let C : ℝ := max M 0
  have hC : ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ C :=
    fun v ↦ (hM v).trans (le_max_left M 0)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memℓp_infty ⟨C * ‖f‖, ?_⟩; rintro _ ⟨v, rfl⟩
    exact norm_finsum_mul_le (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v) C ‖f‖
      (norm_nonneg f) (hC v) fun u _ ↦ lp.norm_apply_le_norm (by simp) f u
  · exact memℓp_gen (summable_of_sum_le (fun _ ↦ by positivity)
      (finite_sum_treeBackward_rpow_le hp_top hfin hpar (le_max_right M 0) hC f))

/-- `lp (fun _ : V ↦ 𝕜) p` is invariant under the weighted backward shift on `(D, w)`. -/
theorem isTreeBackwardInv_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {D : Digraph V}
    (hfin : D.IsOutLocallyFinite) (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    @IsTreeBackwardInv 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _ (lpFrechetSequenceSpace 𝕜 V p) D w := by
  intro f
  exact ⟨⟨_, memℓp_treeBackward hfin hpar hbdd f⟩, fun _ ↦ rfl⟩

/-- **Weighted backward shift on `lp (fun _ : V ↦ 𝕜) p`** (`1 ≤ p ≤ ∞`) over `D`. -/
noncomputable def lpTreeBackwardShiftCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : Digraph V)
    (hfin : D.IsOutLocallyFinite) (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) (w : V → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    lp (fun _ : V ↦ 𝕜) p →L[𝕜] lp (fun _ : V ↦ 𝕜) p :=
  @treeBackwardShiftCLM 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _ (lpFrechetSequenceSpace 𝕜 V p) D hfin w
    (isTreeBackwardInv_lp hfin hpar hbdd)

/-- Definitional unfolding of `SequenceSpace.lpTreeBackwardShiftCLM`. -/
theorem lpTreeBackwardShiftCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : Digraph V)
    (hfin : D.IsOutLocallyFinite) (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) (w : V → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    lpTreeBackwardShiftCLM p D hfin hpar w hbdd =
      @treeBackwardShiftCLM 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _ (lpFrechetSequenceSpace 𝕜 V p) D
        hfin w (isTreeBackwardInv_lp hfin hpar hbdd) := by rfl

@[simp, grind =] theorem lpTreeBackwardShiftCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : Digraph V)
    (hfin : D.IsOutLocallyFinite) (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) (w : V → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M)
    (f : lp (fun _ : V ↦ 𝕜) p) (v : V) :
    lpTreeBackwardShiftCLM p D hfin hpar w hbdd f v = ∑ᶠ u ∈ D.outNeighborSet v, w u * f u := by
  have h := @coord_treeBackwardShiftCLM 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _
    (lpFrechetSequenceSpace 𝕜 V p) D hfin w (isTreeBackwardInv_lp hfin hpar hbdd) f v
  rw [← lpTreeBackwardShiftCLM_def] at h; simpa only [lpFrechetSequenceSpace_coord_apply] using h

section LpLemmas
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {D : Digraph V} (hfin : D.IsOutLocallyFinite)
  (hpar : ∀ u : V, (D.inNeighborSet u).Subsingleton) {w : V → 𝕜}
  (hbdd : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M)

/-- Finite-`Finset` sum evaluation of `lpTreeBackwardShiftCLM`. -/
theorem lpTreeBackwardShiftCLM_apply_eq_sum (f : lp (fun _ : V ↦ 𝕜) p) (v : V) :
    lpTreeBackwardShiftCLM p D hfin hpar w hbdd f v =
      ∑ u ∈ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v).toFinset, w u * f u := by
  rw [lpTreeBackwardShiftCLM_apply,
    finsum_mem_eq_finite_toFinset_sum _ (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v)]

/-- Action of `lpTreeBackwardShiftCLM` on `lp.single p u 1` when `D.Adj q u`. -/
theorem lpTreeBackwardShiftCLM_single_of_adj [DecidableEq V] {q u : V} (hqu : D.Adj q u) :
    lpTreeBackwardShiftCLM p D hfin hpar w hbdd (lp.single p u (1 : 𝕜)) =
      lp.single p q (w u) := by
  have h := @treeBackwardShiftCLM_eq_smul_of_adj 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _
    (lpFrechetSequenceSpace 𝕜 V p) D hfin q u (hpar u) w (isTreeBackwardInv_lp hfin hpar hbdd) hqu
    (lp.single p u (1 : 𝕜)) (lp.single p q (1 : 𝕜))
    (by simp [lpFrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [lpFrechetSequenceSpace_coord_apply, hz])
    (by simp [lpFrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [lpFrechetSequenceSpace_coord_apply, hz])
  rw [← lpTreeBackwardShiftCLM_def] at h
  exact h.trans (by rw [← lp.single_smul, smul_eq_mul, mul_one])

/-- Action of `lpTreeBackwardShiftCLM` on `lp.single p u 1` at a source `u` of `D`. -/
theorem lpTreeBackwardShiftCLM_single_of_isSource [DecidableEq V] {u : V}
    (hu : D.IsSource u) :
    lpTreeBackwardShiftCLM p D hfin hpar w hbdd (lp.single p u (1 : 𝕜)) = 0 := by
  rw [lpTreeBackwardShiftCLM_def]
  exact @treeBackwardShiftCLM_eq_zero_of_isSource 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _
    (lpFrechetSequenceSpace 𝕜 V p) D hfin w (isTreeBackwardInv_lp hfin hpar hbdd) u hu
    (lp.single p u (1 : 𝕜)) fun z hz ↦ by simp [lpFrechetSequenceSpace_coord_apply, hz]

/-- Pointwise norm bound `‖B_{D, w} f‖ ≤ M * ‖f‖` on `lp (fun _ : V ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
theorem norm_lpTreeBackwardShiftCLM_apply_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) (f : lp (fun _ : V ↦ 𝕜) p) :
    ‖lpTreeBackwardShiftCLM p D hfin hpar w hbdd f‖ ≤ M * ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (mul_nonneg hM0 (norm_nonneg f)) fun v ↦ ?_
    rw [lpTreeBackwardShiftCLM_apply]
    exact norm_finsum_mul_le (Digraph.IsOutLocallyFinite.outNeighborSet_finite hfin v) M ‖f‖
      (norm_nonneg f) (hM v) fun u _ ↦ lp.norm_apply_le_norm (by simp) f u
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hM0 (norm_nonneg f)) fun s ↦ ?_
    simpa only [lpTreeBackwardShiftCLM_apply] using
      finite_sum_treeBackward_rpow_le hp_top hfin hpar hM0 hM f s

/-- Operator-norm bound `‖B_{D, w}‖ ≤ M` on `lp (fun _ : V ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
theorem opNorm_lpTreeBackwardShiftCLM_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v : V, (∑ᶠ u ∈ D.outNeighborSet v, ‖w u‖) ≤ M) :
    ‖lpTreeBackwardShiftCLM p D hfin hpar w hbdd‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM0
    (norm_lpTreeBackwardShiftCLM_apply_le p hfin hpar hbdd hM0 hM)

/-- **Branching non-injectivity on `lp (fun _ : V ↦ 𝕜) p`**. -/
theorem not_injective_lpTreeBackwardShiftCLM_of_branching {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hv₁ : D.Adj v u₁) (hv₂ : D.Adj v u₂) :
    ¬ Injective (lpTreeBackwardShiftCLM p D hfin hpar w hbdd) := by
  classical
  rw [lpTreeBackwardShiftCLM_def]
  exact @not_injective_treeBackwardShiftCLM_of_branching 𝕜 V (lp (fun _ : V ↦ 𝕜) p) _ _ _ _
    (lpFrechetSequenceSpace 𝕜 V p) D hfin v u₁ u₂ hne hv₁ hv₂ (hpar u₁) (hpar u₂) w
    (isTreeBackwardInv_lp hfin hpar hbdd) (lp.single p u₁ (1 : 𝕜)) (lp.single p u₂ (1 : 𝕜))
    (by simp [lpFrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [lpFrechetSequenceSpace_coord_apply, hz])
    (by simp [lpFrechetSequenceSpace_coord_apply])
    (fun z hz ↦ by simp [lpFrechetSequenceSpace_coord_apply, hz])

end LpLemmas
end LpOps
end LpTreeShift

end SequenceSpace
