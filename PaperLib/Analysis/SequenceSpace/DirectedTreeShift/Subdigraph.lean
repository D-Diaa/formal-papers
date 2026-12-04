/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.DirectedTreeShift.Banach
public import TauCeti.LinearAlgebra.ExtendByZero

/-!
# Extension-by-Zero Isometries and Parent-Closed Subdigraph Intertwining

Isometric extension-by-zero embeddings along `ι : W ↪ V` on `C₀(W, 𝕜)` and `lp (fun _ : W ↦ 𝕜) p`
(`1 ≤ p ≤ ∞`), closed-span range identifications, intertwining of weighted backward shifts along
parent-closed induced subdigraphs, and non-vacuity and sharpness witnesses, proved under standard
Lean axioms.

## Main declarations

* `SequenceSpace.c0ExtendByZeroLI`, `SequenceSpace.mem_range_c0ExtendByZeroLI_iff`,
  `SequenceSpace.topologicalClosure_span_single_eq_range_c0ExtendByZeroLI`: isometric
  extension-by-zero embedding `C₀(W, 𝕜) →ₗᵢ[𝕜] C₀(V, 𝕜)`, range characterization, and closed-span
  identification.
* `SequenceSpace.lpExtendByZeroLI`, `SequenceSpace.mem_range_lpExtendByZeroLI_iff`,
  `SequenceSpace.topologicalClosure_span_single_eq_range_lpExtendByZeroLI`: isometric
  extension-by-zero embedding `lp (fun _ : W ↦ 𝕜) p →ₗᵢ[𝕜] lp (fun _ : V ↦ 𝕜) p` (`1 ≤ p ≤ ∞`),
  range characterization, and closed-span identification for `1 ≤ p < ∞`.
* `SequenceSpace.c0TreeBackwardShiftCLM_c0ExtendByZeroLI`,
  `SequenceSpace.c0TreeBackwardShiftCLM_comp_c0ExtendByZeroLI`,
  `SequenceSpace.c0TreeBackwardShiftCLM_pow_c0ExtendByZeroLI`,
  `SequenceSpace.lpTreeBackwardShiftCLM_lpExtendByZeroLI`,
  `SequenceSpace.lpTreeBackwardShiftCLM_comp_lpExtendByZeroLI`,
  `SequenceSpace.lpTreeBackwardShiftCLM_pow_lpExtendByZeroLI`: shift and iterate intertwining along
  parent-closed induced subdigraphs on `C₀` and `lp`.
* `SequenceSpace.outStar_c0TreeBackwardShift_witness`,
  `SequenceSpace.bijective_c0TreeBackwardShiftCLM_intSuccDigraph_unweighted`,
  `SequenceSpace.outStar_intertwining_and_parentClosed_sharpness_witness`: non-vacuity and
  hypothesis-sharpness witnesses on `Digraph.outStar 2` and `Digraph.intSuccDigraph`.
-/

public section

open Filter Function Set Topology
open scoped ENNReal ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Isometric Extension-by-Zero Embeddings and Closed-Span Ranges -/

private lemma topologicalClosure_span_image_eq_range {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (J : E →ₗᵢ[𝕜] F) {S : Set E}
    (hS : Dense (Submodule.span 𝕜 S : Set E)) :
    (Submodule.span 𝕜 (J '' S)).topologicalClosure = LinearMap.range J.toLinearMap := by
  refine SetLike.ext' (Subset.antisymm ?_ ?_)
  · change closure (Submodule.span 𝕜 (J '' S) : Set F) ⊆ Set.range J
    refine closure_minimal ?_ J.isometry.isUniformInducing.isComplete_range.isClosed
    change (Submodule.span 𝕜 (J '' S) : Set F) ≤ (LinearMap.range J.toLinearMap : Set F)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hmap := image_closure_subset_closure_image J.continuous ⟨x, hS x, rfl⟩
    refine closure_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    have hmem : J.toLinearMap y ∈ Submodule.map J.toLinearMap (Submodule.span 𝕜 S) :=
      Submodule.mem_map_of_mem hy
    rwa [LinearMap.map_span] at hmem

section C0ExtendByZero
variable (𝕜 : Type*) {W V : Type*} [RCLike 𝕜] [TopologicalSpace W] [DiscreteTopology W]

private theorem tendsto_extendByZero_cofinite (ι : W ↪ V) (f : C₀(W, 𝕜)) :
    Tendsto (Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f) cofinite (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  have hS : {x : W | ¬ ‖f x‖ < ε}.Finite :=
    eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite ε hε)
  refine (hS.image ι).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hv
  by_cases hmem : v ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hmem
    rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective] at hv
    exact ⟨x, not_lt.mpr hv, rfl⟩
  · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hmem, norm_zero] at hv
    exact absurd (hε.trans_le hv) (lt_irrefl 0)

variable [TopologicalSpace V] [DiscreteTopology V]

/-- **Isometric extension-by-zero embedding** `C₀(W, 𝕜) →ₗᵢ[𝕜] C₀(V, 𝕜)` along `ι : W ↪ V`. -/
noncomputable def c0ExtendByZeroLI (ι : W ↪ V) : C₀(W, 𝕜) →ₗᵢ[𝕜] C₀(V, 𝕜) where
  toFun f := ZeroAtInftyContinuousMap.mkOfDiscrete (Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f)
    (tendsto_extendByZero_cofinite 𝕜 ι f)
  map_add' f g := by
    ext v; simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add]
    exact congrFun (map_add (Function.ExtendByZero.linearMap 𝕜 𝕜 ι) ⇑f ⇑g) v
  map_smul' c f := by
    ext v; simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_smul, RingHom.id_apply]
    exact congrFun (map_smul (Function.ExtendByZero.linearMap 𝕜 𝕜 ι) c ⇑f) v
  norm_map' f := by
    refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun v ↦ ?_)
      ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun x ↦ ?_)
    · change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f)
        (tendsto_extendByZero_cofinite 𝕜 ι f) v‖ ≤ ‖f‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      by_cases hv : v ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hv
        rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm f x
      · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hv, norm_zero]
        exact norm_nonneg f
    · have h := ZeroAtInftyContinuousMap.norm_coe_le_norm
        (ZeroAtInftyContinuousMap.mkOfDiscrete (Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f)
          (tendsto_extendByZero_cofinite 𝕜 ι f)) (ι x)
      rwa [ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
        Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective] at h

/-- Underlying function characterization of `c0ExtendByZeroLI`. -/
theorem c0ExtendByZeroLI_def (ι : W ↪ V) (f : C₀(W, 𝕜)) :
    ⇑(c0ExtendByZeroLI 𝕜 ι f) = Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f := by
  exact ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _

@[simp, grind =] theorem c0ExtendByZeroLI_apply_apply (ι : W ↪ V) (f : C₀(W, 𝕜)) (x : W) :
    c0ExtendByZeroLI 𝕜 ι f (ι x) = f x :=
  (congrFun (c0ExtendByZeroLI_def 𝕜 ι f) (ι x)).trans
    (Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective ⇑f x)

/-- `c0ExtendByZeroLI 𝕜 ι f` vanishes outside `Set.range ι`. -/
theorem c0ExtendByZeroLI_apply_of_notMem_range (ι : W ↪ V) (f : C₀(W, 𝕜)) {v : V}
    (hv : v ∉ Set.range ι) : c0ExtendByZeroLI 𝕜 ι f v = 0 :=
  (congrFun (c0ExtendByZeroLI_def 𝕜 ι f) v).trans
    (Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hv)

@[simp, grind =] theorem c0ExtendByZeroLI_single [DecidableEq W] [DecidableEq V] (ι : W ↪ V)
    (x : W) (a : 𝕜) :
    c0ExtendByZeroLI 𝕜 ι (ZeroAtInftyContinuousMap.single x a) =
      ZeroAtInftyContinuousMap.single (ι x) a := by
  ext v; rw [congrFun (c0ExtendByZeroLI_def 𝕜 ι _) v, ZeroAtInftyContinuousMap.coe_single,
    ZeroAtInftyContinuousMap.coe_single]
  exact congrFun (Function.ExtendByZero.linearMap_single 𝕜 ι.injective x a) v

/-- Range characterization of `c0ExtendByZeroLI 𝕜 ι` by vanishing outside `Set.range ι`. -/
theorem mem_range_c0ExtendByZeroLI_iff (ι : W ↪ V) (g : C₀(V, 𝕜)) :
    g ∈ Set.range (c0ExtendByZeroLI 𝕜 ι) ↔ ∀ v ∉ Set.range ι, g v = 0 := by
  refine ⟨fun ⟨f, hf⟩ v hv ↦ hf ▸ c0ExtendByZeroLI_apply_of_notMem_range 𝕜 ι f hv, fun hg ↦ ?_⟩
  refine ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (g ∘ ι)
    (g.tendsto_cofinite.comp ι.injective.tendsto_cofinite), ?_⟩
  ext v; by_cases hv : v ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hv; simp
  · rw [c0ExtendByZeroLI_apply_of_notMem_range 𝕜 ι _ hv, hg v hv]

/-- **Closed-span identification in `C₀(V, 𝕜)`**: the closed span of `{single (ι x) 1 : x ∈ W}`
equals `LinearMap.range (c0ExtendByZeroLI 𝕜 ι).toLinearMap`. -/
theorem topologicalClosure_span_single_eq_range_c0ExtendByZeroLI [DecidableEq V] (ι : W ↪ V) :
    (Submodule.span 𝕜
      (Set.range fun x : W ↦ ZeroAtInftyContinuousMap.single (ι x) (1 : 𝕜))).topologicalClosure =
      LinearMap.range (c0ExtendByZeroLI 𝕜 ι).toLinearMap := by
  classical
  have himg : c0ExtendByZeroLI 𝕜 ι ''
      Set.range (fun x : W ↦ ZeroAtInftyContinuousMap.single x (1 : 𝕜)) =
      Set.range (fun x : W ↦ ZeroAtInftyContinuousMap.single (ι x) (1 : 𝕜)) := by
    ext g; simp [c0ExtendByZeroLI_single]
  rw [← himg]
  exact topologicalClosure_span_image_eq_range (c0ExtendByZeroLI 𝕜 ι)
    ZeroAtInftyContinuousMap.dense_span_single_one

end C0ExtendByZero

section LpExtendByZero
variable (𝕜 : Type*) (p : ℝ≥0∞) {W V : Type*} [RCLike 𝕜]

private theorem hasSum_extendByZero_norm_rpow (hp_pos : 0 < p.toReal) (ι : W ↪ V)
    (f : lp (fun _ : W ↦ 𝕜) p) :
    HasSum (fun v : V ↦ ‖Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f v‖ ^ p.toReal)
      (‖f‖ ^ p.toReal) := by
  have heq : (fun v : V ↦ ‖Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f v‖ ^ p.toReal) =
      Function.extend ι (fun x : W ↦ ‖f x‖ ^ p.toReal) 0 := by
    funext v; by_cases hv : v ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hv
      rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective,
        ι.injective.extend_apply]
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hv,
        Function.extend_apply' _ _ _ hv, norm_zero, Real.zero_rpow hp_pos.ne', Pi.zero_apply]
  rw [heq, hasSum_extend_zero ι.injective]
  exact lp.hasSum_norm hp_pos f

private lemma norm_extendByZero_lp_top (ι : W ↪ V) (f : lp (fun _ : W ↦ 𝕜) ∞)
    (hg : Memℓp (Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f) ∞) :
    ‖(⟨Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f, hg⟩ : lp (fun _ : V ↦ 𝕜) ∞)‖ = ‖f‖ := by
  let g : lp (fun _ : V ↦ 𝕜) ∞ := ⟨Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f, hg⟩
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg f) fun v ↦ ?_)
    (lp.norm_le_of_forall_le (norm_nonneg g) fun x ↦ ?_)
  · change ‖Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f v‖ ≤ ‖f‖
    by_cases hv : v ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hv
      rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective]
      exact lp.norm_apply_le_norm (by simp) f x
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hv, norm_zero]
      exact norm_nonneg f
  · have h := lp.norm_apply_le_norm (by simp) g (ι x)
    change ‖Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f (ι x)‖ ≤ ‖g‖ at h
    rwa [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective] at h

variable [Fact (1 ≤ p)]

private theorem memℓp_extendByZero (ι : W ↪ V) (f : lp (fun _ : W ↦ 𝕜) p) :
    Memℓp (Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f) p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memℓp_infty ⟨‖f‖, ?_⟩; rintro _ ⟨v, rfl⟩; dsimp only
    by_cases hv : v ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hv
      rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective]
      exact lp.norm_apply_le_norm (by simp) f x
    · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hv, norm_zero]
      exact norm_nonneg f
  · exact memℓp_gen (hasSum_extendByZero_norm_rpow 𝕜 p
      (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top) ι f).summable

/-- **Isometric extension-by-zero embedding** `lp (fun _ : W ↦ 𝕜) p →ₗᵢ[𝕜] lp (fun _ : V ↦ 𝕜) p`
(`1 ≤ p ≤ ∞`) along `ι : W ↪ V`. -/
noncomputable def lpExtendByZeroLI (ι : W ↪ V) :
    lp (fun _ : W ↦ 𝕜) p →ₗᵢ[𝕜] lp (fun _ : V ↦ 𝕜) p where
  toFun f := ⟨Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f, memℓp_extendByZero 𝕜 p ι f⟩
  map_add' f g := lp.ext (map_add (Function.ExtendByZero.linearMap 𝕜 𝕜 ι) ⇑f ⇑g)
  map_smul' c f := lp.ext (map_smul (Function.ExtendByZero.linearMap 𝕜 𝕜 ι) c ⇑f)
  norm_map' f := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · exact norm_extendByZero_lp_top 𝕜 ι f _
    · let g : lp (fun _ : V ↦ 𝕜) p :=
        ⟨Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f, memℓp_extendByZero 𝕜 p ι f⟩
      have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      exact (Real.rpow_left_inj (norm_nonneg g) (norm_nonneg f) hp_pos.ne').mp
        ((lp.hasSum_norm hp_pos g).unique (hasSum_extendByZero_norm_rpow 𝕜 p hp_pos ι f))

/-- Underlying function characterization of `lpExtendByZeroLI`. -/
theorem lpExtendByZeroLI_def (ι : W ↪ V) (f : lp (fun _ : W ↦ 𝕜) p) :
    ⇑(lpExtendByZeroLI 𝕜 p ι f) = Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f := by rfl

@[simp, grind =] theorem lpExtendByZeroLI_apply_apply (ι : W ↪ V) (f : lp (fun _ : W ↦ 𝕜) p)
    (x : W) : lpExtendByZeroLI 𝕜 p ι f (ι x) = f x :=
  (congrFun (lpExtendByZeroLI_def 𝕜 p ι f) (ι x)).trans
    (Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective ⇑f x)

/-- `lpExtendByZeroLI 𝕜 p ι f` vanishes outside `Set.range ι`. -/
theorem lpExtendByZeroLI_apply_of_notMem_range (ι : W ↪ V) (f : lp (fun _ : W ↦ 𝕜) p) {v : V}
    (hv : v ∉ Set.range ι) : lpExtendByZeroLI 𝕜 p ι f v = 0 :=
  (congrFun (lpExtendByZeroLI_def 𝕜 p ι f) v).trans
    (Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 ⇑f hv)

@[simp, grind =] theorem lpExtendByZeroLI_single [DecidableEq W] [DecidableEq V] (ι : W ↪ V)
    (x : W) (a : 𝕜) :
    lpExtendByZeroLI 𝕜 p ι (lp.single p x a) = lp.single p (ι x) a :=
  lp.ext ((lpExtendByZeroLI_def 𝕜 p ι _).trans
    (Function.ExtendByZero.linearMap_single 𝕜 ι.injective x a))

/-- Range characterization of `lpExtendByZeroLI 𝕜 p ι` by vanishing outside `Set.range ι`. -/
theorem mem_range_lpExtendByZeroLI_iff (ι : W ↪ V) (g : lp (fun _ : V ↦ 𝕜) p) :
    g ∈ Set.range (lpExtendByZeroLI 𝕜 p ι) ↔ ∀ v ∉ Set.range ι, g v = 0 := by
  refine ⟨fun ⟨f, hf⟩ v hv ↦ hf ▸ lpExtendByZeroLI_apply_of_notMem_range 𝕜 p ι f hv, fun hg ↦ ?_⟩
  have hmem : Memℓp (g ∘ ι) p := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine memℓp_infty ⟨‖g‖, ?_⟩; rintro _ ⟨x, rfl⟩
      exact lp.norm_apply_le_norm (by simp) g (ι x)
    · exact memℓp_gen ((g.2.summable (ENNReal.toReal_pos
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top)).comp_injective ι.injective)
  refine ⟨⟨g ∘ ι, hmem⟩, lp.ext (funext fun v ↦ ?_)⟩
  by_cases hv : v ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hv; simp
  · rw [lpExtendByZeroLI_apply_of_notMem_range 𝕜 p ι _ hv, hg v hv]

/-- **Closed-span identification in `lp (fun _ : V ↦ 𝕜) p`** (`1 ≤ p < ∞`): the closed span of
`{lp.single p (ι x) 1 : x ∈ W}` equals `LinearMap.range (lpExtendByZeroLI 𝕜 p ι).toLinearMap`. -/
theorem topologicalClosure_span_single_eq_range_lpExtendByZeroLI (hp : p ≠ ∞) [DecidableEq V]
    (ι : W ↪ V) :
    (Submodule.span 𝕜
      (Set.range fun x : W ↦ lp.single p (ι x) (1 : 𝕜))).topologicalClosure =
      LinearMap.range (lpExtendByZeroLI 𝕜 p ι).toLinearMap := by
  classical
  have himg : lpExtendByZeroLI 𝕜 p ι '' Set.range (fun x : W ↦ lp.single p x (1 : 𝕜)) =
      Set.range (fun x : W ↦ lp.single p (ι x) (1 : 𝕜)) := by
    ext g; simp [lpExtendByZeroLI_single]
  rw [← himg]
  refine topologicalClosure_span_image_eq_range (lpExtendByZeroLI 𝕜 p ι) fun f ↦ ?_
  have hsum : HasSum (fun x : W ↦ f x • lp.single p x (1 : 𝕜)) f :=
    (lp.hasSum_single hp f).congr fun s ↦ Finset.sum_congr rfl fun x _ ↦ by
      dsimp only; rw [← lp.single_smul, smul_eq_mul, mul_one]
  exact mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦
    Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))

end LpExtendByZero

/-! ### Section 2: Shift Intertwining Along Parent-Closed Induced Subdigraphs -/

section Intertwining
variable {𝕜 W V : Type*} [RCLike 𝕜]

private theorem finsum_extendByZero_intertwine (ι : W ↪ V) {DW : Digraph W} {DV : Digraph V}
    (hfinW : DW.IsOutLocallyFinite) (hfinV : DV.IsOutLocallyFinite)
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    {wW : W → 𝕜} {wV : V → 𝕜} (hw : ∀ y : W, wV (ι y) = wW y) (f : W → 𝕜) (v : V) :
    (∑ᶠ u ∈ DV.outNeighborSet v, wV u * Function.ExtendByZero.linearMap 𝕜 𝕜 ι f u) =
      Function.ExtendByZero.linearMap 𝕜 𝕜 ι
        (fun x : W ↦ ∑ᶠ y ∈ DW.outNeighborSet x, wW y * f y) v := by
  have hfV := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfinV v
  rw [finsum_mem_eq_finite_toFinset_sum _ hfV]
  by_cases hv : v ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hv
    have hfW := Digraph.IsOutLocallyFinite.outNeighborSet_finite hfinW x
    rw [Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective,
      finsum_mem_eq_finite_toFinset_sum _ hfW]
    have hsub : hfW.toFinset.map ι ⊆ hfV.toFinset := fun u hu ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
      exact hfV.mem_toFinset.mpr ((hadj x y).mpr (hfW.mem_toFinset.mp hy))
    have hzero : ∀ u ∈ hfV.toFinset, u ∉ hfW.toFinset.map ι →
        wV u * Function.ExtendByZero.linearMap 𝕜 𝕜 ι f u = 0 := fun u hu hnot ↦ by
      by_cases hur : u ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := hur
        have hy : y ∈ hfW.toFinset := hfW.mem_toFinset.mpr ((hadj x y).mp (hfV.mem_toFinset.mp hu))
        exact (hnot (Finset.mem_map_of_mem ι hy)).elim
      · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 f hur, mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [hw y, Function.ExtendByZero.linearMap_apply_of_injective 𝕜 ι.injective]
  · rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 _ hv]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hur : u ∉ Set.range ι := fun ⟨y, hy⟩ ↦ hv (hclosed v y (hy ▸ hfV.mem_toFinset.mp hu))
    rw [Function.ExtendByZero.linearMap_apply_of_notMem_range 𝕜 f hur, mul_zero]

section IntertwineOps
variable (ι : W ↪ V) {DW : Digraph W} {DV : Digraph V}
  (hfinW : DW.IsOutLocallyFinite) (hparW : ∀ y : W, (DW.inNeighborSet y).Subsingleton)
  (hfinV : DV.IsOutLocallyFinite) (hparV : ∀ u : V, (DV.inNeighborSet u).Subsingleton)
  {wW : W → 𝕜} {wV : V → 𝕜}
  (hbddW : ∃ M : ℝ, ∀ x : W, (∑ᶠ y ∈ DW.outNeighborSet x, ‖wW y‖) ≤ M)
  (hbddV : ∃ M : ℝ, ∀ v : V, (∑ᶠ u ∈ DV.outNeighborSet v, ‖wV u‖) ≤ M)

section C0Intertwine
variable [TopologicalSpace W] [DiscreteTopology W] [TopologicalSpace V] [DiscreteTopology V]

/-- **Shift intertwining on `C₀` along a parent-closed induced embedding**: `c0ExtendByZeroLI 𝕜 ι`
intertwines `c0TreeBackwardShiftCLM` on `DW` and `DV`. -/
theorem c0TreeBackwardShiftCLM_c0ExtendByZeroLI
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    (hw : ∀ y : W, wV (ι y) = wW y) (f : C₀(W, 𝕜)) :
    c0TreeBackwardShiftCLM DV hfinV hparV wV hbddV (c0ExtendByZeroLI 𝕜 ι f) =
      c0ExtendByZeroLI 𝕜 ι (c0TreeBackwardShiftCLM DW hfinW hparW wW hbddW f) := by
  ext v
  rw [c0TreeBackwardShiftCLM_apply, congrFun (c0ExtendByZeroLI_def 𝕜 ι _) v]
  have hlhs : (∑ᶠ u ∈ DV.outNeighborSet v, wV u * c0ExtendByZeroLI 𝕜 ι f u) =
      ∑ᶠ u ∈ DV.outNeighborSet v, wV u * Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f u := by
    rw [← c0ExtendByZeroLI_def 𝕜 ι f]
  have hrhs : ⇑(c0TreeBackwardShiftCLM DW hfinW hparW wW hbddW f) =
      fun x : W ↦ ∑ᶠ y ∈ DW.outNeighborSet x, wW y * f y :=
    funext fun x ↦ c0TreeBackwardShiftCLM_apply DW hfinW hparW wW hbddW f x
  rw [hlhs, hrhs]
  exact finsum_extendByZero_intertwine ι hfinW hfinV hadj hclosed hw ⇑f v

/-- Operator-level composition form of `c0TreeBackwardShiftCLM_c0ExtendByZeroLI`. -/
theorem c0TreeBackwardShiftCLM_comp_c0ExtendByZeroLI
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    (hw : ∀ y : W, wV (ι y) = wW y) :
    (c0TreeBackwardShiftCLM DV hfinV hparV wV hbddV).comp
      (c0ExtendByZeroLI 𝕜 ι).toContinuousLinearMap =
      (c0ExtendByZeroLI 𝕜 ι).toContinuousLinearMap.comp
        (c0TreeBackwardShiftCLM DW hfinW hparW wW hbddW) :=
  ContinuousLinearMap.ext
    (c0TreeBackwardShiftCLM_c0ExtendByZeroLI ι hfinW hparW hfinV hparV hbddW hbddV hadj hclosed hw)

/-- Iterate intertwining on `C₀` for every `n : ℕ`. -/
theorem c0TreeBackwardShiftCLM_pow_c0ExtendByZeroLI
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    (hw : ∀ y : W, wV (ι y) = wW y) (n : ℕ) (f : C₀(W, 𝕜)) :
    ((c0TreeBackwardShiftCLM DV hfinV hparV wV hbddV) ^ n) (c0ExtendByZeroLI 𝕜 ι f) =
      c0ExtendByZeroLI 𝕜 ι (((c0TreeBackwardShiftCLM DW hfinW hparW wW hbddW) ^ n) f) := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, c0TreeBackwardShiftCLM_c0ExtendByZeroLI ι hfinW hparW
      hfinV hparV hbddW hbddV hadj hclosed hw, pow_succ', mul_apply_eq_comp]

end C0Intertwine

/-- **Shift intertwining on `lp` along a parent-closed induced embedding** (`1 ≤ p ≤ ∞`). -/
theorem lpTreeBackwardShiftCLM_lpExtendByZeroLI (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    (hw : ∀ y : W, wV (ι y) = wW y) (f : lp (fun _ : W ↦ 𝕜) p) :
    lpTreeBackwardShiftCLM p DV hfinV hparV wV hbddV (lpExtendByZeroLI 𝕜 p ι f) =
      lpExtendByZeroLI 𝕜 p ι (lpTreeBackwardShiftCLM p DW hfinW hparW wW hbddW f) :=
  lp.ext (funext fun v ↦ by
    change lpTreeBackwardShiftCLM p DV hfinV hparV wV hbddV (lpExtendByZeroLI 𝕜 p ι f) v =
      lpExtendByZeroLI 𝕜 p ι (lpTreeBackwardShiftCLM p DW hfinW hparW wW hbddW f) v
    rw [lpTreeBackwardShiftCLM_apply, congrFun (lpExtendByZeroLI_def 𝕜 p ι _) v]
    have hlhs : (∑ᶠ u ∈ DV.outNeighborSet v, wV u * lpExtendByZeroLI 𝕜 p ι f u) =
        ∑ᶠ u ∈ DV.outNeighborSet v, wV u * Function.ExtendByZero.linearMap 𝕜 𝕜 ι ⇑f u := by
      rw [← lpExtendByZeroLI_def 𝕜 p ι f]
    have hrhs : ⇑(lpTreeBackwardShiftCLM p DW hfinW hparW wW hbddW f) =
        fun x : W ↦ ∑ᶠ y ∈ DW.outNeighborSet x, wW y * f y :=
      funext fun x ↦ lpTreeBackwardShiftCLM_apply p DW hfinW hparW wW hbddW f x
    rw [hlhs, hrhs]
    exact finsum_extendByZero_intertwine ι hfinW hfinV hadj hclosed hw ⇑f v)

/-- Operator-level composition form of `lpTreeBackwardShiftCLM_lpExtendByZeroLI`. -/
theorem lpTreeBackwardShiftCLM_comp_lpExtendByZeroLI (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    (hw : ∀ y : W, wV (ι y) = wW y) :
    (lpTreeBackwardShiftCLM p DV hfinV hparV wV hbddV).comp
      (lpExtendByZeroLI 𝕜 p ι).toContinuousLinearMap =
      (lpExtendByZeroLI 𝕜 p ι).toContinuousLinearMap.comp
        (lpTreeBackwardShiftCLM p DW hfinW hparW wW hbddW) :=
  ContinuousLinearMap.ext
    (lpTreeBackwardShiftCLM_lpExtendByZeroLI ι hfinW hparW hfinV hparV hbddW hbddV p hadj hclosed
      hw)

/-- Iterate intertwining on `lp` for every `n : ℕ`. -/
theorem lpTreeBackwardShiftCLM_pow_lpExtendByZeroLI (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hadj : ∀ x y : W, DV.Adj (ι x) (ι y) ↔ DW.Adj x y)
    (hclosed : ∀ (v : V) (y : W), DV.Adj v (ι y) → v ∈ Set.range ι)
    (hw : ∀ y : W, wV (ι y) = wW y) (n : ℕ) (f : lp (fun _ : W ↦ 𝕜) p) :
    ((lpTreeBackwardShiftCLM p DV hfinV hparV wV hbddV) ^ n) (lpExtendByZeroLI 𝕜 p ι f) =
      lpExtendByZeroLI 𝕜 p ι (((lpTreeBackwardShiftCLM p DW hfinW hparW wW hbddW) ^ n) f) := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, lpTreeBackwardShiftCLM_lpExtendByZeroLI ι hfinW hparW
      hfinV hparV hbddW hbddV p hadj hclosed hw, pow_succ', mul_apply_eq_comp]

end IntertwineOps

end Intertwining

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On the branching `3`-vertex directed tree `Digraph.outStar 2`, the unweighted backward shift on
`C₀(Fin 3, 𝕜)` is nonzero yet non-injective. -/
theorem outStar_c0TreeBackwardShift_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (hfin : (Digraph.outStar 2).IsOutLocallyFinite)
      (hpar : ∀ u : Fin 3, ((Digraph.outStar 2).inNeighborSet u).Subsingleton)
      (hbdd : ∃ M : ℝ, ∀ v : Fin 3,
        (∑ᶠ u ∈ (Digraph.outStar 2).outNeighborSet v, ‖(1 : 𝕜)‖) ≤ M),
      Nontrivial C₀(Fin 3, 𝕜) ∧
      c0TreeBackwardShiftCLM (Digraph.outStar 2) hfin hpar (fun _ ↦ (1 : 𝕜)) hbdd
        (ZeroAtInftyContinuousMap.single 1 (1 : 𝕜)) ≠ 0 ∧
      ¬ Injective
        (c0TreeBackwardShiftCLM (Digraph.outStar 2) hfin hpar (fun _ ↦ (1 : 𝕜)) hbdd) := by
  have hfin : (Digraph.outStar 2).IsOutLocallyFinite :=
    Digraph.IsOutLocallyFinite.of_finite (Digraph.outStar 2)
  have hpar := (Digraph.isDirectedTree_outStar 2).inNeighborSet_subsingleton
  obtain ⟨M, hM⟩ := exists_finsum_outNeighborSet_norm_le_of_ncard_le hfin
    (K := 3) (fun v ↦ by
      simpa using Set.ncard_le_ncard (Set.subset_univ ((Digraph.outStar 2).outNeighborSet v))
        (Set.toFinite (Set.univ : Set (Fin 3))))
    (w := fun _ : Fin 3 ↦ (1 : 𝕜)) ⟨1, fun _ ↦ by simp⟩
  refine ⟨hfin, hpar, ⟨M, hM⟩, nontrivial_c0 𝕜 (Fin 3), ?_,
    not_injective_c0TreeBackwardShiftCLM_of_branching hfin hpar ⟨M, hM⟩ (u₁ := 1) (u₂ := 2)
      (by decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩⟩
  rw [c0TreeBackwardShiftCLM_single_of_adj hfin hpar ⟨M, hM⟩ (p := 0) ⟨rfl, by decide⟩]
  simp

/-- Contrast witness: on the unbranched unrooted tree `Digraph.intSuccDigraph`, the unweighted
backward shift on `C₀(ℤ, 𝕜)` is bijective, witnessing sharpness of the branching hypothesis. -/
theorem bijective_c0TreeBackwardShiftCLM_intSuccDigraph_unweighted (𝕜 : Type*) [RCLike 𝕜] :
    ∃ hbdd : ∃ M : ℝ, ∀ v : ℤ,
      (∑ᶠ u ∈ Digraph.intSuccDigraph.outNeighborSet v, ‖(1 : 𝕜)‖) ≤ M,
      Bijective (c0TreeBackwardShiftCLM Digraph.intSuccDigraph
        Digraph.isOutLocallyFinite_intSuccDigraph
        Digraph.isDirectedTree_intSuccDigraph.inNeighborSet_subsingleton
        (fun _ : ℤ ↦ (1 : 𝕜)) hbdd) := by
  refine ⟨⟨1, fun _ ↦ by simp⟩, ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩⟩
  · ext n; simpa [sub_add_cancel] using congrArg (fun h : C₀(ℤ, 𝕜) ↦ h (n - 1)) hfg
  · exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun n : ℤ ↦ g (n - 1))
      (g.tendsto_cofinite.comp (Equiv.subRight (1 : ℤ)).injective.tendsto_cofinite), by ext n; simp⟩

/-- Sharpness witness for parent-closedness in `c0TreeBackwardShiftCLM_c0ExtendByZeroLI` on
`Digraph.outStar 2`: `Fin.castSuccEmb` (`{0, 1}`) is parent-closed despite `0` having an extra
child `2 ∉ {0, 1}`, whereas `Fin.succEmb 2` (`{1, 2}`) is not parent-closed and fails invariance. -/
theorem outStar_intertwining_and_parentClosed_sharpness_witness (𝕜 : Type*) [RCLike 𝕜] :
    (∀ (v : Fin 3) (y : Fin 2),
      (Digraph.outStar 2).Adj v (Fin.castSuccEmb y) → v ∈ Set.range Fin.castSuccEmb) ∧
    (∃ g ∈ Set.range (c0ExtendByZeroLI 𝕜 (Fin.succEmb 2)),
      ∀ hbdd : ∃ M : ℝ, ∀ v : Fin 3,
        (∑ᶠ u ∈ (Digraph.outStar 2).outNeighborSet v, ‖(1 : 𝕜)‖) ≤ M,
        c0TreeBackwardShiftCLM (Digraph.outStar 2)
          (Digraph.IsOutLocallyFinite.of_finite _)
          (Digraph.isDirectedTree_outStar 2).inNeighborSet_subsingleton
          (fun _ ↦ (1 : 𝕜)) hbdd g ∉ Set.range (c0ExtendByZeroLI 𝕜 (Fin.succEmb 2))) := by
  refine ⟨fun v y hvy ↦ by rcases (Digraph.outStar_adj 2 v _).mp hvy with ⟨rfl, _⟩; exact ⟨0, rfl⟩,
    ⟨ZeroAtInftyContinuousMap.single 1 (1 : 𝕜),
      ⟨ZeroAtInftyContinuousMap.single 0 (1 : 𝕜), c0ExtendByZeroLI_single 𝕜 (Fin.succEmb 2) 0 1⟩,
      fun hbdd hmem ↦ ?_⟩⟩
  rw [c0TreeBackwardShiftCLM_single_of_adj _ _ hbdd (p := 0) ⟨rfl, by decide⟩,
    mem_range_c0ExtendByZeroLI_iff] at hmem
  have hval := hmem 0 (fun ⟨y, hy⟩ ↦ Fin.succ_ne_zero y hy)
  simp at hval

end Witnesses

end SequenceSpace
