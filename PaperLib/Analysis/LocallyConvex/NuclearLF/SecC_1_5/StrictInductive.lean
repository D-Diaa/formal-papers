/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Strict Inductive Limits and LF-Spaces

Countable strict inductive limits of locally convex spaces and LF-spaces over `[RCLike 𝕜]`:
exact 0-neighborhood and continuous seminorm extension along embeddings, inductive-limit and
LF-space predicates/classes (with presentation constructors, Fréchet inclusion, and equivalence
invariance), step embedding, Hausdorffness, closed step ranges, regularity, completeness, and
Montel compactness for complete Hausdorff Schwartz steps.

## Source correspondence

- Schaefer, *Topological Vector Spaces*, Ch. II, §6.4–§6.6; Dieudonné–Schwartz, *La dualité dans
  les espaces $(\mathcal{F})$ et $(\mathcal{LF})$*.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity
universe u v

/-! ### Exact 0-neighborhood and continuous seminorm extension along a topological embedding -/

section ExactExtension

private lemma absConvex_add_submodule {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E} (hs : AbsConvex 𝕜 s) (N : Submodule 𝕜 E) :
    AbsConvex 𝕜 (s + (N : Set E)) :=
  ⟨hs.1.add fun a _ _ hy ↦ let ⟨_, hv, h⟩ := Set.mem_smul_set.mp hy; h ▸ N.smul_mem a hv,
   hs.2.add (convex_RCLike_iff_convex_real.mpr (N.restrictScalars ℝ).convex)⟩

private lemma gauge_ball_eq_rclike {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (p : Seminorm 𝕜 E) : gauge (p.ball 0 1) = p := by
  let pR : Seminorm ℝ E :=
    { toFun := p, map_zero' := map_zero p, add_le' := map_add_le_add p, neg' := map_neg_eq_map p
      smul' := fun r x ↦ by rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul,
        RCLike.norm_ofReal, Real.norm_eq_abs] }
  rw [show p.ball 0 1 = pR.ball 0 1 by ext x; simp only [Seminorm.mem_ball_zero]; rfl]
  exact pR.gauge_ball

private lemma gauge_preimage_eq {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] (f : E →ₗ[𝕜] F) (V : Set F) (x : E) :
    gauge (f ⁻¹' V) x = gauge V (f x) := by
  have hsmul : ∀ (r : ℝ) (u : E), f (r • u) = r • f u := fun r u ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  simp only [gauge]; congr 1; ext r; refine ⟨fun ⟨hr, hy⟩ ↦ ?_, fun ⟨hr, hy⟩ ↦ ?_⟩
  · rcases Set.mem_smul_set.mp hy with ⟨u, hu, hru⟩
    exact ⟨hr, Set.mem_smul_set.mpr ⟨f u, hu, hsmul r u ▸ hru ▸ rfl⟩⟩
  · rcases Set.mem_smul_set.mp hy with ⟨v, hv, hrv⟩
    exact ⟨hr, Set.mem_smul_set.mpr ⟨r⁻¹ • x,
      by change f (r⁻¹ • x) ∈ V; rwa [hsmul, ← hrv, inv_smul_smul₀ hr.ne' v],
      smul_inv_smul₀ hr.ne' x⟩⟩

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]

/-- **Exact 0-neighborhood extension along a topological embedding**: `U = f ⁻¹' V`. -/
theorem Topology.IsEmbedding.exists_absConvex_nhds_preimage_eq {f : E →L[𝕜] F}
    (hf : Topology.IsEmbedding f) {U : Set E} (hU_nhds : U ∈ 𝓝 (0 : E))
    (hU_abs : AbsConvex 𝕜 U) : ∃ V : Set F, V ∈ 𝓝 (0 : F) ∧ AbsConvex 𝕜 V ∧ f ⁻¹' V = U := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  rcases Filter.mem_comap.mp (by rwa [← map_zero f, ← hf.isInducing.nhds_eq_comap] :
    U ∈ Filter.comap f (𝓝 (0 : F))) with ⟨W₀, hW₀_nhds, hW₀_sub⟩
  obtain ⟨W, ⟨hW_nhds, hW_abs⟩, hW_sub⟩ := (nhds_hasBasis_absConvex 𝕜 F).mem_iff.mp hW₀_nhds
  let V : Set F := absConvexHull 𝕜 (f '' U ∪ W)
  refine ⟨V, Filter.mem_of_superset hW_nhds (subset_union_right.trans subset_absConvexHull),
    absConvex_absConvexHull,
    subset_antisymm ?_ fun x hx ↦ subset_absConvexHull (Or.inl ⟨x, hx, rfl⟩)⟩
  have hhull_eq : convexHull 𝕜 (f '' U ∪ W) = convexHull ℝ (f '' U ∪ W) := subset_antisymm
    (convexHull_min (subset_convexHull ℝ _)
      (convex_RCLike_iff_convex_real.mpr (convex_convexHull ..)))
    (convexHull_min (subset_convexHull 𝕜 _)
      (convex_RCLike_iff_convex_real.mp (convex_convexHull ..)))
  have hbal_fU : Balanced 𝕜 (f '' U) := fun a ha _ hy ↦
    let ⟨_, ⟨u, hu, rfl⟩, h⟩ := Set.mem_smul_set.mp hy
    ⟨a • u, hU_abs.1 a ha (Set.smul_mem_smul_set hu), h ▸ map_smul f a u⟩
  have hV_sub : V ⊆ convexHull ℝ (f '' U ∪ W) := absConvexHull_min (subset_convexHull ℝ _)
    ⟨hhull_eq ▸ (hbal_fU.union hW_abs.1).convexHull,
     convex_RCLike_iff_convex_real.mpr (convex_convexHull ℝ _)⟩
  have hfU_conv : Convex ℝ (f '' U) :=
    (hU_abs.2.lift ℝ).linear_image (f.toLinearMap.restrictScalars ℝ)
  rw [hfU_conv.convexHull_union (hW_abs.2.lift ℝ)
    ⟨f 0, mem_image_of_mem f (mem_of_mem_nhds hU_nhds)⟩ ⟨0, mem_of_mem_nhds hW_nhds⟩] at hV_sub
  have hsmul : ∀ (r : ℝ) (u : E), f (r • u) = r • f u := fun r u ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  intro x hx
  rcases mem_convexJoin.mp (hV_sub hx) with ⟨_, ⟨u, hu, rfl⟩, w, hw, a, b, ha, hb, hab, hfx⟩
  by_cases hb0 : b = 0
  · rw [show a = 1 by linarith, hb0, one_smul, zero_smul, add_zero] at hfx
    rwa [hf.injective hfx.symm]
  · have hw_eq : w = f (b⁻¹ • (x - a • u)) := by
      rw [hsmul, map_sub, hsmul, ← hfx, add_sub_cancel_left, inv_smul_smul₀ hb0]
    rw [show x = a • u + b • (b⁻¹ • (x - a • u)) by rw [smul_inv_smul₀ hb0, add_sub_cancel]]
    exact (hU_abs.2.lift ℝ) hu (hW₀_sub (hW_sub (hw_eq ▸ hw))) ha hb hab

/-- **Exact continuous seminorm extension along a topological embedding**: `q.comp f = p`. -/
theorem Topology.IsEmbedding.exists_continuous_seminorm_comp_eq
    [IsTopologicalAddGroup F] {f : E →L[𝕜] F}
    (hf : Topology.IsEmbedding f) {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp f.toLinearMap = p := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  obtain ⟨V, hV_nhds, hV_abs, hV_pre⟩ := hf.exists_absConvex_nhds_preimage_eq
    (p.ball_mem_nhds hp zero_lt_one)
    ⟨p.balanced_ball_zero 1, convex_RCLike_iff_convex_real.mpr (p.convex_ball 0 1)⟩
  refine ⟨gaugeSeminorm hV_abs.1 (hV_abs.2.lift ℝ) (absorbent_nhds_zero hV_nhds),
    Seminorm.continuous' (r := 1) (Filter.mem_of_superset hV_nhds fun y hy ↦ by
      rw [Seminorm.mem_closedBall_zero]; exact gauge_le_one_of_mem hy), ?_⟩
  ext x; change gauge V (f.toLinearMap x) = p x; rw [← gauge_preimage_eq f.toLinearMap V x]
  change gauge (f ⁻¹' V) x = p x; rw [hV_pre, gauge_ball_eq_rclike p]
end ExactExtension

/-! ### Inductive-limit, strict inductive-limit, and LF-space predicates -/

section InductiveLimitDefs
section InductiveTopology
variable (𝕜 : Type*) {ι : Type*} {E : ι → Type*} {L : Type*} [RCLike 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]

/-- `L` carries the **inductive limit topology** with respect to `ιMap i : E i →ₗ[𝕜] L`. -/
def IsInductiveLimitTopology (ιMap : ∀ i, E i →ₗ[𝕜] L) : Prop :=
  tL = TauCeti.finalLocallyConvexTopology (fun i ↦ (ιMap i).restrictScalars ℝ)

/-- Definitional unfolding of `IsInductiveLimitTopology`. -/
theorem isInductiveLimitTopology_def (ιMap : ∀ i, E i →ₗ[𝕜] L) : IsInductiveLimitTopology 𝕜 ιMap =
    (tL = TauCeti.finalLocallyConvexTopology (fun i ↦ (ιMap i).restrictScalars ℝ)) := rfl

/-- Equivalence unfolding `IsInductiveLimitTopology`. -/
@[simp, grind =] theorem isInductiveLimitTopology_iff {ιMap : ∀ i, E i →ₗ[𝕜] L} :
    IsInductiveLimitTopology 𝕜 ιMap ↔
      tL = TauCeti.finalLocallyConvexTopology (fun i ↦ (ιMap i).restrictScalars ℝ) := Iff.rfl

variable {𝕜}
/-- Universal property of an inductive limit topology for linear maps into locally convex spaces. -/
theorem IsInductiveLimitTopology.continuous_iff_continuous_comp {ιMap : ∀ i, E i →ₗ[𝕜] L}
    (h : IsInductiveLimitTopology 𝕜 ιMap) {G : Type*} [AddCommGroup G] [Module 𝕜 G] [Module ℝ G]
    [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [LocallyConvexSpace ℝ G] (g : L →ₗ[𝕜] G) : Continuous g ↔ ∀ i, Continuous (g ∘ ιMap i) :=
  h ▸ TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun i ↦ (ιMap i).restrictScalars ℝ) g

/-- Universal continuity criterion for `𝕜`-seminorms on an inductive limit topology. -/
theorem IsInductiveLimitTopology.continuous_seminorm_iff [∀ i, IsTopologicalAddGroup (E i)]
    {ιMap : ∀ i, E i →ₗ[𝕜] L} (h : IsInductiveLimitTopology 𝕜 ιMap) (q : Seminorm 𝕜 L) :
    Continuous q ↔ ∀ i, Continuous (q.comp (ιMap i)) :=
  h ▸ TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff ιMap q

/-- Every inductive limit topology is locally convex over `ℝ`. -/
theorem IsInductiveLimitTopology.locallyConvexSpace_real {ιMap : ∀ i, E i →ₗ[𝕜] L}
    (h : IsInductiveLimitTopology 𝕜 ιMap) : LocallyConvexSpace ℝ L := by rw [h]; infer_instance

/-- Every inductive limit topology makes `L` a topological additive group. -/
theorem IsInductiveLimitTopology.isTopologicalAddGroup {ιMap : ∀ i, E i →ₗ[𝕜] L}
    (h : IsInductiveLimitTopology 𝕜 ιMap) : IsTopologicalAddGroup L := by rw [h]; infer_instance

/-- Every inductive limit topology is locally convex over `𝕜`. -/
theorem IsInductiveLimitTopology.locallyConvexSpace {ιMap : ∀ i, E i →ₗ[𝕜] L}
    (h : IsInductiveLimitTopology 𝕜 ιMap) : LocallyConvexSpace 𝕜 L :=
  h ▸ TauCeti.FinalLocallyConvexTopology.locallyConvexSpace ιMap

/-- Scalar multiplication by `𝕜` is jointly continuous in an inductive limit topology. -/
theorem IsInductiveLimitTopology.continuousSMul [∀ i, ContinuousSMul 𝕜 (E i)]
    {ιMap : ∀ i, E i →ₗ[𝕜] L} (h : IsInductiveLimitTopology 𝕜 ιMap) : ContinuousSMul 𝕜 L :=
  h ▸ TauCeti.FinalLocallyConvexTopology.continuousSMul ιMap

/-- Every inductive limit topology with continuous `𝕜`-scalar multiplication is polynormable. -/
theorem IsInductiveLimitTopology.polynormableSpace [∀ i, ContinuousSMul 𝕜 (E i)]
    {ιMap : ∀ i, E i →ₗ[𝕜] L} (h : IsInductiveLimitTopology 𝕜 ιMap) : PolynormableSpace 𝕜 L :=
  h ▸ TauCeti.FinalLocallyConvexTopology.polynormableSpace ιMap
end InductiveTopology

section InductiveTransitions
variable {𝕜 : Type*} {E : ℕ → Type*} [Semiring 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]

/-- Transition map `E k →L[𝕜] E m` composing `f j : E j →L[𝕜] E (j + 1)` along `k ≤ m`. -/
def inductiveTransition (f : ∀ k, E k →L[𝕜] E (k + 1)) {k m : ℕ} (h : k ≤ m) : E k →L[𝕜] E m :=
  Nat.leRec (ContinuousLinearMap.id 𝕜 (E k)) (fun {n} _ g ↦ (f n).comp g) h

/-- `inductiveTransition` along `le_refl k` is the identity. -/
@[simp, grind =] theorem inductiveTransition_refl (f : ∀ k, E k →L[𝕜] E (k + 1)) (k : ℕ) :
    inductiveTransition f (le_refl k) = ContinuousLinearMap.id 𝕜 (E k) := by
  simp [inductiveTransition]

/-- Step recurrence for `inductiveTransition` along `k ≤ m + 1`. -/
@[simp, grind =] theorem inductiveTransition_succ_right (f : ∀ k, E k →L[𝕜] E (k + 1)) {k m : ℕ}
    (h : k ≤ m) :
    inductiveTransition f (Nat.le_succ_of_le h) = (f m).comp (inductiveTransition f h) :=
  Nat.leRec_succ (motive := fun m _ ↦ E k →L[𝕜] E m)
    (ContinuousLinearMap.id 𝕜 (E k)) (fun {_} _ g ↦ (f _).comp g) h

/-- Functorial composition law for `inductiveTransition`. -/
theorem inductiveTransition_comp (f : ∀ k, E k →L[𝕜] E (k + 1)) {k m n : ℕ} (hkm : k ≤ m)
    (hmn : m ≤ n) : (inductiveTransition f hmn).comp (inductiveTransition f hkm) =
      inductiveTransition f (hkm.trans hmn) := by
  induction hmn with | refl => simp | @step n hmn ih =>
    have h' : m ≤ n := hmn; rw [inductiveTransition_succ_right f h',
      inductiveTransition_succ_right f (hkm.trans h'), ContinuousLinearMap.comp_assoc, ih]

/-- Compatibility of a cocone `ι k : E k →L[𝕜] L` with `inductiveTransition f h`. -/
theorem comp_inductiveTransition {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (hcompat : ∀ k, (ι (k + 1)).comp (f k) = ι k) {k m : ℕ} (h : k ≤ m) :
    (ι m).comp (inductiveTransition f h) = ι k := by
  induction h with | refl => simp | @step m h ih =>
    have h' : k ≤ m := h
    rw [inductiveTransition_succ_right f h', ← ContinuousLinearMap.comp_assoc, hcompat m, ih]

/-- Every transition `inductiveTransition f h` is a topological embedding when each `f j` is. -/
theorem isEmbedding_inductiveTransition {f : ∀ k, E k →L[𝕜] E (k + 1)}
    (hf : ∀ j, Topology.IsEmbedding (f j)) {k m : ℕ} (h : k ≤ m) :
    Topology.IsEmbedding (inductiveTransition f h) := by
  induction h with | refl => simpa using Topology.IsEmbedding.id | @step m h ih =>
    have h' : k ≤ m := h; rw [inductiveTransition_succ_right f h']; exact (hf m).comp ih

/-- Every transition `inductiveTransition f h` has closed range when each `f j` is a closed
embedding. -/
theorem isClosed_range_inductiveTransition {f : ∀ k, E k →L[𝕜] E (k + 1)}
    (hf_emb : ∀ j, Topology.IsEmbedding (f j)) (hf_closed : ∀ j, IsClosed (Set.range (f j)))
    {k m : ℕ} (h : k ≤ m) : IsClosed (Set.range (inductiveTransition f h)) := by
  induction h with | refl => simp [Set.range_id] | @step m h ih =>
    have h' : k ≤ m := h; rw [inductiveTransition_succ_right f h',
      show Set.range ((f m).comp (inductiveTransition f h')) =
        f m '' Set.range (inductiveTransition f h') by ext y; simp [Set.mem_image]]
    exact (Topology.IsClosedEmbedding.mk (hf_emb m) (hf_closed m)).isClosedMap _ ih
end InductiveTransitions

section SequentialAndStrict
variable (𝕜 : Type*) {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- A **sequential inductive limit** presentation `(f, ι)` of `L` over `𝕜`. -/
def IsSequentialInductiveLimit (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) : Prop :=
  (∀ k, (ι (k + 1)).comp (f k) = ι k) ∧ (∀ k, Function.Injective (ι k)) ∧
    (⋃ k, Set.range (ι k)) = Set.univ ∧ IsInductiveLimitTopology 𝕜 (fun k ↦ (ι k).toLinearMap)

/-- Definitional unfolding of `IsSequentialInductiveLimit`. -/
theorem isSequentialInductiveLimit_def (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) :
    IsSequentialInductiveLimit 𝕜 f ι = ((∀ k, (ι (k + 1)).comp (f k) = ι k) ∧
      (∀ k, Function.Injective (ι k)) ∧ (⋃ k, Set.range (ι k)) = Set.univ ∧
      IsInductiveLimitTopology 𝕜 (fun k ↦ (ι k).toLinearMap)) := rfl

/-- Equivalence unfolding `IsSequentialInductiveLimit`. -/
@[simp, grind =] theorem isSequentialInductiveLimit_iff {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} : IsSequentialInductiveLimit 𝕜 f ι ↔
      (∀ k, (ι (k + 1)).comp (f k) = ι k) ∧ (∀ k, Function.Injective (ι k)) ∧
      (⋃ k, Set.range (ι k)) = Set.univ ∧
      IsInductiveLimitTopology 𝕜 (fun k ↦ (ι k).toLinearMap) := Iff.rfl

/-- A **strict inductive limit** presentation `(f, ι)` of `L` over `𝕜`. -/
def IsStrictInductiveLimit (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) : Prop :=
  IsSequentialInductiveLimit 𝕜 f ι ∧ ∀ k, Topology.IsEmbedding (f k)

/-- Definitional unfolding of `IsStrictInductiveLimit`. -/
theorem isStrictInductiveLimit_def (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) :
    IsStrictInductiveLimit 𝕜 f ι =
      (IsSequentialInductiveLimit 𝕜 f ι ∧ ∀ k, Topology.IsEmbedding (f k)) := rfl

/-- Equivalence unfolding `IsStrictInductiveLimit`. -/
@[simp, grind =] theorem isStrictInductiveLimit_iff {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} : IsStrictInductiveLimit 𝕜 f ι ↔
      IsSequentialInductiveLimit 𝕜 f ι ∧ ∀ k, Topology.IsEmbedding (f k) := Iff.rfl

variable {𝕜} {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
/-- Compatibility projection from `IsSequentialInductiveLimit`. -/
theorem IsSequentialInductiveLimit.comp_transition (h : IsSequentialInductiveLimit 𝕜 f ι) (k : ℕ) :
    (ι (k + 1)).comp (f k) = ι k := h.1 k

/-- Injectivity projection from `IsSequentialInductiveLimit`. -/
theorem IsSequentialInductiveLimit.injective (h : IsSequentialInductiveLimit 𝕜 f ι) (k : ℕ) :
    Function.Injective (ι k) := h.2.1 k

/-- Covering projection from `IsSequentialInductiveLimit`. -/
theorem IsSequentialInductiveLimit.iUnion_range (h : IsSequentialInductiveLimit 𝕜 f ι) :
    (⋃ k, Set.range (ι k)) = Set.univ := h.2.2.1

/-- Inductive-limit topology projection from `IsSequentialInductiveLimit`. -/
theorem IsSequentialInductiveLimit.isInductiveLimitTopology (h : IsSequentialInductiveLimit 𝕜 f ι) :
    IsInductiveLimitTopology 𝕜 (fun k ↦ (ι k).toLinearMap) := h.2.2.2

/-- Every transition map in a sequential inductive limit is injective. -/
theorem IsSequentialInductiveLimit.injective_transition (h : IsSequentialInductiveLimit 𝕜 f ι)
    (k : ℕ) : Function.Injective (f k) := fun x y hxy ↦ h.injective k <| by
  have h1 := DFunLike.congr_fun (h.comp_transition k) x
  have h2 := DFunLike.congr_fun (h.comp_transition k) y
  simp only [ContinuousLinearMap.comp_apply] at h1 h2; rw [← h1, hxy, h2]

/-- Every point `x : L` lies in the range of some step `ι k`. -/
theorem IsSequentialInductiveLimit.exists_eq_apply (h : IsSequentialInductiveLimit 𝕜 f ι) (x : L) :
    ∃ (k : ℕ) (y : E k), ι k y = x := by
  rcases Set.mem_iUnion.mp (show x ∈ ⋃ k, Set.range (ι k) by rw [h.iUnion_range]; trivial) with
    ⟨k, y, hy⟩; exact ⟨k, y, hy⟩

/-- Every strict inductive limit is a sequential inductive limit. -/
theorem IsStrictInductiveLimit.toIsSequentialInductiveLimit (h : IsStrictInductiveLimit 𝕜 f ι) :
    IsSequentialInductiveLimit 𝕜 f ι := h.1

/-- Every consecutive transition map in a strict inductive limit is a topological embedding. -/
theorem IsStrictInductiveLimit.isEmbedding_transition (h : IsStrictInductiveLimit 𝕜 f ι) (k : ℕ) :
    Topology.IsEmbedding (f k) := h.2 k
end SequentialAndStrict

section LFSpaceDefs
variable (𝕜 : Type*) {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- An **LF-space presentation** of a Hausdorff space `L` as a sequential inductive limit of
Fréchet spaces `E k`. -/
def IsLFSpacePresentation
    (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) : Prop :=
  (∀ k, IsFrechetSpace 𝕜 (E k)) ∧ T2Space L ∧ IsSequentialInductiveLimit 𝕜 f ι

/-- Definitional unfolding of `IsLFSpacePresentation`. -/
theorem isLFSpacePresentation_def
    (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) :
    IsLFSpacePresentation 𝕜 f ι =
      ((∀ k, IsFrechetSpace 𝕜 (E k)) ∧ T2Space L ∧ IsSequentialInductiveLimit 𝕜 f ι) := rfl

/-- Equivalence unfolding `IsLFSpacePresentation`. -/
@[simp, grind =] theorem isLFSpacePresentation_iff
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L} :
    IsLFSpacePresentation 𝕜 f ι ↔
      (∀ k, IsFrechetSpace 𝕜 (E k)) ∧ T2Space L ∧ IsSequentialInductiveLimit 𝕜 f ι := Iff.rfl

/-- A **strict LF-space presentation** of a Hausdorff space `L` as a strict inductive limit of
Fréchet spaces `E k`. -/
def IsStrictLFSpacePresentation
    (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) : Prop :=
  (∀ k, IsFrechetSpace 𝕜 (E k)) ∧ T2Space L ∧ IsStrictInductiveLimit 𝕜 f ι

/-- Definitional unfolding of `IsStrictLFSpacePresentation`. -/
theorem isStrictLFSpacePresentation_def
    (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L) :
    IsStrictLFSpacePresentation 𝕜 f ι =
      ((∀ k, IsFrechetSpace 𝕜 (E k)) ∧ T2Space L ∧ IsStrictInductiveLimit 𝕜 f ι) := rfl

/-- Equivalence unfolding `IsStrictLFSpacePresentation`. -/
@[simp, grind =] theorem isStrictLFSpacePresentation_iff
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L} :
    IsStrictLFSpacePresentation 𝕜 f ι ↔
      (∀ k, IsFrechetSpace 𝕜 (E k)) ∧ T2Space L ∧ IsStrictInductiveLimit 𝕜 f ι := Iff.rfl
end LFSpaceDefs

section LFSpaceClasses
/-- A Hausdorff locally convex space `L` over `[RCLike 𝕜]` is an **LF-space** if it is the
inductive limit of an increasing exhaustive sequence of Fréchet subspaces `S k ⊆ L`. -/
class IsLFSpace (𝕜 : Type*) (L : Type u) [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L] [Module ℝ L]
    [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L] : Prop where
  /-- An LF-space is Hausdorff. -/
  t2Space : T2Space L
  /-- `L` admits an increasing exhaustive sequence of Fréchet subspaces inducing its topology. -/
  exists_presentation :
    ∃ (S : ℕ → Submodule 𝕜 L) (hS : Monotone S) (u : ∀ k, UniformSpace (S k)),
      (⨆ k, S k) = ⊤ ∧ (∀ k, @IsFrechetSpace 𝕜 (S k) _ _ _ (u k)) ∧
      (∀ k, @Continuous (S k) (S (k + 1)) (u k).toTopologicalSpace
        (u (k + 1)).toTopologicalSpace (Submodule.inclusion (hS (Nat.le_succ k)))) ∧
      tL = @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ S k) L _ _
        (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ)

/-- A Hausdorff locally convex space `L` over `[RCLike 𝕜]` is a **strict LF-space** if it is the
strict inductive limit of an increasing exhaustive sequence of Fréchet subspaces `S k ⊆ L`. -/
class IsStrictLFSpace (𝕜 : Type*) (L : Type u) [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L] : Prop where
  /-- A strict LF-space is Hausdorff. -/
  t2Space : T2Space L
  /-- `L` admits an increasing exhaustive sequence of Fréchet subspaces with topological-embedding
  inclusions inducing its topology. -/
  exists_presentation :
    ∃ (S : ℕ → Submodule 𝕜 L) (hS : Monotone S) (u : ∀ k, UniformSpace (S k)),
      (⨆ k, S k) = ⊤ ∧ (∀ k, @IsFrechetSpace 𝕜 (S k) _ _ _ (u k)) ∧
      (∀ k, @Topology.IsEmbedding (S k) (S (k + 1)) (u k).toTopologicalSpace
        (u (k + 1)).toTopologicalSpace (Submodule.inclusion (hS (Nat.le_succ k)))) ∧
      tL = @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ S k) L _ _
        (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ)

/-- Every strict LF-space is an LF-space. -/
theorem IsStrictLFSpace.toIsLFSpace {𝕜 : Type*} {L : Type u} [RCLike 𝕜] [AddCommGroup L]
    [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]
    [h : IsStrictLFSpace 𝕜 L] : IsLFSpace 𝕜 L where
  t2Space := h.t2Space
  exists_presentation :=
    let ⟨S, hS, u, hsup, hFr, hemb, htL⟩ := h.exists_presentation
    ⟨S, hS, u, hsup, hFr, fun k ↦ @Topology.IsEmbedding.continuous _ _ _
      (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace (hemb k), htL⟩

@[ext] private structure SubmoduleStep {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    (S : Submodule 𝕜 L) (u : UniformSpace S) where
  val : S

section SubmoduleStepInsts
variable {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L] (S : Submodule 𝕜 L)
  (u : UniformSpace S)
private instance : AddCommGroup (SubmoduleStep S u) :=
  Equiv.addCommGroup ⟨SubmoduleStep.val, SubmoduleStep.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : Module 𝕜 (SubmoduleStep S u) where
  smul c x := ⟨c • x.val⟩; one_smul x := SubmoduleStep.ext (one_smul 𝕜 x.val)
  mul_smul c₁ c₂ x := SubmoduleStep.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := SubmoduleStep.ext (smul_zero c)
  smul_add c x y := SubmoduleStep.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := SubmoduleStep.ext (add_smul c₁ c₂ x.val)
  zero_smul x := SubmoduleStep.ext (zero_smul 𝕜 x.val)

private instance [Module ℝ L] [IsScalarTower ℝ 𝕜 L] : Module ℝ (SubmoduleStep S u) where
  smul r x := ⟨r • x.val⟩; one_smul x := SubmoduleStep.ext (one_smul ℝ x.val)
  mul_smul r₁ r₂ x := SubmoduleStep.ext (mul_smul r₁ r₂ x.val)
  smul_zero r := SubmoduleStep.ext (smul_zero r)
  smul_add r x y := SubmoduleStep.ext (smul_add r x.val y.val)
  add_smul r₁ r₂ x := SubmoduleStep.ext (add_smul r₁ r₂ x.val)
  zero_smul x := SubmoduleStep.ext (zero_smul ℝ x.val)

private instance [Module ℝ L] [IsScalarTower ℝ 𝕜 L] : IsScalarTower ℝ 𝕜 (SubmoduleStep S u) :=
  ⟨fun r c x ↦ SubmoduleStep.ext (smul_assoc r c x.val)⟩

private instance : UniformSpace (SubmoduleStep S u) := u.comap SubmoduleStep.val

private def submoduleStepLinearEquiv : S ≃ₗ[𝕜] SubmoduleStep S u where
  toFun := SubmoduleStep.mk; invFun := SubmoduleStep.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
end SubmoduleStepInsts

private lemma isFrechetSpace_of_linearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [uE : UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (e : E ≃ₗ[𝕜] F) :
    @IsFrechetSpace 𝕜 F _ _ _ (uE.comap e.symm) := by
  let _ : UniformSpace F := uE.comap e.symm
  have hue : IsUniformEmbedding e.symm := ⟨⟨rfl⟩, e.symm.injective⟩
  have := hE.isUniformAddGroup; have := hE.firstCountableTopology
  have := hE.t2Space; have := hE.completeSpace; obtain ⟨p, -, hp⟩ := hE.exists_monotone_nat
  exact ⟨(hue.isEmbedding.isInducing.withSeminorms hp).toPolynormableSpace,
    IsUniformAddGroup.comap e.symm.toAddMonoidHom,
    hue.isEmbedding.isInducing.firstCountableTopology, hue.isEmbedding.t2Space,
    (hue.isUniformInducing.completeSpace_congr e.symm.surjective).mpr hE.completeSpace⟩

private lemma finalLocallyConvexTopology_comap {𝕜 L : Type*} [RCLike 𝕜] {A B : ℕ → Type*}
    [∀ k, AddCommGroup (A k)] [∀ k, Module 𝕜 (A k)] [∀ k, Module ℝ (A k)]
    [∀ k, IsScalarTower ℝ 𝕜 (A k)] [uA : ∀ k, UniformSpace (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module 𝕜 (B k)] [∀ k, Module ℝ (B k)]
    [∀ k, IsScalarTower ℝ 𝕜 (B k)] [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    (gA : ∀ k, A k →ₗ[𝕜] L) (gB : ∀ k, B k →ₗ[𝕜] L) (e : ∀ k, A k ≃ₗ[𝕜] B k)
    (hcomm : ∀ k x, gB k (e k x) = gA k x) :
    @TauCeti.finalLocallyConvexTopology ℕ A L _ _ (fun k ↦ (uA k).toTopologicalSpace) _ _
        (fun k ↦ (gA k).restrictScalars ℝ) =
      @TauCeti.finalLocallyConvexTopology ℕ B L _ _
        (fun k ↦ ((uA k).comap (e k).symm).toTopologicalSpace) _ _
        (fun k ↦ (gB k).restrictScalars ℝ) :=
  @TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor ℕ A L _ _ (fun k ↦ (uA k).toTopologicalSpace)
    _ _ (fun k ↦ (gA k).restrictScalars ℝ) ℕ B _ _
    (fun k ↦ ((uA k).comap (e k).symm).toTopologicalSpace) (fun k ↦ (gB k).restrictScalars ℝ)
    (fun k ↦ ⟨{k}, fun j ↦ if hj : j = k then hj ▸ (e k).toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ by
        obtain rfl := Finset.mem_singleton.mp hj
        simp only [↓reduceDIte]; rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
        change @Continuous (A j) (A j) (uA j).toTopologicalSpace (uA j).toTopologicalSpace
          (fun x ↦ (e j).symm (e j x))
        simp only [LinearEquiv.symm_apply_apply]; exact @continuous_id _ (uA j).toTopologicalSpace,
      by ext x; simpa using hcomm k x⟩)
    (fun k ↦ ⟨{k}, fun j ↦ if hj : j = k then hj ▸ (e k).symm.toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ by
        obtain rfl := Finset.mem_singleton.mp hj; simp only [↓reduceDIte]
        exact (continuous_iff_le_induced (t₁ := ((uA j).comap (e j).symm).toTopologicalSpace)
          (t₂ := (uA j).toTopologicalSpace) (f := (e j).symm)).mpr
          (by rw [UniformSpace.toTopologicalSpace_comap]),
      by ext y; simp only [Finset.sum_singleton, ↓reduceDIte, LinearMap.comp_apply,
          LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
         simpa only [LinearEquiv.apply_symm_apply] using (hcomm k ((e k).symm y)).symm⟩)

section PresentationConstructors
variable {𝕜 : Type*} {E : ℕ → Type v} {L : Type u} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [uE : ∀ k, UniformSpace (E k)] [hFr : ∀ k, IsFrechetSpace 𝕜 (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]

private lemma presentation_to_submodules {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsSequentialInductiveLimit 𝕜 f ι) :
    ∃ (S : ℕ → Submodule 𝕜 L) (hS : Monotone S) (u : ∀ k, UniformSpace (S k))
      (e : ∀ k, E k ≃ₗ[𝕜] S k), (⨆ k, S k) = ⊤ ∧ (∀ k, @IsFrechetSpace 𝕜 (S k) _ _ _ (u k)) ∧
      (∀ k, @Topology.IsEmbedding (S k) (E k) (u k).toTopologicalSpace
        (uE k).toTopologicalSpace (e k).symm) ∧
      (∀ k, (e (k + 1)).symm ∘ Submodule.inclusion (hS (Nat.le_succ k)) = f k ∘ (e k).symm) ∧
      tL = @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ S k) L _ _
        (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ) := by
  let S : ℕ → Submodule 𝕜 L := fun k ↦ LinearMap.range (ι k).toLinearMap
  have hS : Monotone S := monotone_nat_of_le_succ fun k _ ⟨y, hy⟩ ↦
    ⟨f k y, (DFunLike.congr_fun (h.comp_transition k) y).trans hy⟩
  let e : ∀ k, E k ≃ₗ[𝕜] S k := fun k ↦ LinearEquiv.ofInjective (ι k).toLinearMap (h.injective k)
  let u : ∀ k, UniformSpace (S k) := fun k ↦ (uE k).comap (e k).symm
  refine ⟨S, hS, u, e, eq_top_iff.mpr fun x _ ↦
    let ⟨k, y, hy⟩ := h.exists_eq_apply x; Submodule.mem_iSup_of_mem k ⟨y, hy⟩,
    fun k ↦ isFrechetSpace_of_linearEquiv (e k),
    fun k ↦ @Topology.IsEmbedding.mk _ _ (u k).toTopologicalSpace (uE k).toTopologicalSpace _
      (@Topology.IsInducing.mk _ _ (u k).toTopologicalSpace (uE k).toTopologicalSpace _
        UniformSpace.toTopologicalSpace_comap) (e k).symm.injective, fun k ↦ ?_,
    h.isInductiveLimitTopology.trans (finalLocallyConvexTopology_comap (fun k ↦ (ι k).toLinearMap)
      (fun k ↦ (S k).subtype) e fun _ _ ↦ rfl)⟩
  ext ⟨_, y, rfl⟩; apply h.injective (k + 1)
  have h1 : ι (k + 1) ((e (k + 1)).symm ⟨ι k y, hS (Nat.le_succ k) ⟨y, rfl⟩⟩) = ι k y :=
    congr_arg Subtype.val ((e (k + 1)).apply_symm_apply ⟨ι k y, hS (Nat.le_succ k) ⟨y, rfl⟩⟩)
  have h2 : (e k).symm ⟨ι k y, ⟨y, rfl⟩⟩ = y := (e k).symm_apply_apply y
  have h3 : ι (k + 1) (f k y) = ι k y := DFunLike.congr_fun (h.comp_transition k) y
  change ι (k + 1) ((e (k + 1)).symm ⟨ι k y, hS (Nat.le_succ k) ⟨y, rfl⟩⟩) =
    ι (k + 1) (f k ((e k).symm ⟨ι k y, ⟨y, rfl⟩⟩)); rw [h1, h2, h3]

/-- Any Hausdorff space admitting an LF-space presentation is an `IsLFSpace`. -/
theorem IsLFSpace.of_presentation [T2Space L] {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} (h : IsLFSpacePresentation 𝕜 f ι) : IsLFSpace 𝕜 L where
  t2Space := inferInstance
  exists_presentation :=
    let ⟨S, hS, u, _, hsup, hFrS, he_emb, hcomm, htL⟩ := presentation_to_submodules h.2.2
    ⟨S, hS, u, hsup, hFrS, fun k ↦ (@Topology.IsInducing.continuous_iff _ _ _ _ _
      (u (k + 1)).toTopologicalSpace (u k).toTopologicalSpace (uE (k + 1)).toTopologicalSpace
      (@Topology.IsEmbedding.isInducing _ _ _ (u (k + 1)).toTopologicalSpace
        (uE (k + 1)).toTopologicalSpace (he_emb (k + 1)))).mpr <| by
          rw [hcomm k]; exact @Continuous.comp _ _ _ (u k).toTopologicalSpace
            (uE k).toTopologicalSpace (uE (k + 1)).toTopologicalSpace _ _ (f k).continuous
            (@Topology.IsEmbedding.continuous _ _ _ (u k).toTopologicalSpace _ (he_emb k)), htL⟩

/-- Any Hausdorff space admitting a strict LF-space presentation is an `IsStrictLFSpace`. -/
theorem IsStrictLFSpace.of_presentation [T2Space L] {f : ∀ k, E k →L[𝕜] E (k + 1)}
    {ι : ∀ k, E k →L[𝕜] L} (h : IsStrictLFSpacePresentation 𝕜 f ι) : IsStrictLFSpace 𝕜 L where
  t2Space := inferInstance
  exists_presentation :=
    let ⟨S, hS, u, _, hsup, hFrS, he_emb, hcomm, htL⟩ := presentation_to_submodules h.2.2.1
    ⟨S, hS, u, hsup, hFrS, fun k ↦ (@Topology.IsEmbedding.of_comp_iff _ _ _ _ _
      (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace (uE (k + 1)).toTopologicalSpace
      (he_emb (k + 1))).mp <| by
        rw [hcomm k]; exact @Topology.IsEmbedding.comp _ _ _ _ _ (u k).toTopologicalSpace
          (uE k).toTopologicalSpace (uE (k + 1)).toTopologicalSpace (h.2.2.2 k) (he_emb k), htL⟩
end PresentationConstructors

/-- Every Fréchet space over `[RCLike 𝕜]` is a strict LF-space (via the constant sequence). -/
theorem IsFrechetSpace.toIsStrictLFSpace {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [h : IsFrechetSpace 𝕜 E] :
    IsStrictLFSpace 𝕜 E := by
  have := h.isUniformAddGroup; have := h.t2Space
  have : LocallyConvexSpace ℝ E := h.locallyConvexSpace
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact IsStrictLFSpace.of_presentation (E := fun _ : ℕ ↦ E)
    (f := fun _ ↦ ContinuousLinearMap.id 𝕜 E) (ι := fun _ ↦ ContinuousLinearMap.id 𝕜 E)
    ⟨fun _ ↦ h, inferInstance, ⟨⟨fun _ ↦ rfl, fun _ ↦ Function.injective_id,
      by ext x; simp,
      (TauCeti.FinalLocallyConvexTopology.eq_of_rightInverse
        (fun _ : ℕ ↦ (ContinuousLinearMap.id 𝕜 E).toLinearMap.restrictScalars ℝ)
        (fun _ ↦ continuous_id) 0 (ContinuousLinearMap.id ℝ E) (fun _ ↦ rfl)).symm⟩,
     fun _ ↦ Topology.IsEmbedding.id⟩⟩

private lemma finalLocallyConvexTopology_transport {𝕜 : Type*} {E : ℕ → Type*} {L₁ L₂ : Type*}
    [RCLike 𝕜] [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)]
    [AddCommGroup L₁] [Module 𝕜 L₁] [Module ℝ L₁] [IsScalarTower ℝ 𝕜 L₁] [tL₁ : TopologicalSpace L₁]
    [AddCommGroup L₂] [Module 𝕜 L₂] [Module ℝ L₂] [IsScalarTower ℝ 𝕜 L₂] [tL₂ : TopologicalSpace L₂]
    (e : L₁ ≃L[𝕜] L₂) (g : ∀ k, E k →ₗ[𝕜] L₁)
    (ht : tL₁ = TauCeti.finalLocallyConvexTopology (fun k ↦ (g k).restrictScalars ℝ)) :
    tL₂ = TauCeti.finalLocallyConvexTopology
      (fun k ↦ (e.toLinearMap.comp (g k)).restrictScalars ℝ) := by
  have : @IsTopologicalAddGroup L₁ tL₁ _ := by rw [ht]; infer_instance
  have : @ContinuousSMul ℝ L₁ _ _ tL₁ := by rw [ht]; infer_instance
  have : @LocallyConvexSpace ℝ L₁ _ _ _ _ tL₁ := by rw [ht]; infer_instance
  have hi := e.symm.toHomeomorph.isInducing
  have htg₂ : @IsTopologicalAddGroup L₂ tL₂ _ :=
    hi.eq_induced.symm ▸ isTopologicalAddGroup_induced e.symm.toLinearMap.toAddMonoidHom
  have hcsm₂ : @ContinuousSMul ℝ L₂ _ _ tL₂ :=
    hi.eq_induced.symm ▸ continuousSMul_induced (e.symm.toLinearMap.restrictScalars ℝ)
  have hlc₂ : @LocallyConvexSpace ℝ L₂ _ _ _ _ tL₂ :=
    hi.eq_induced.symm ▸ LocallyConvexSpace.induced (e.symm.toLinearMap.restrictScalars ℝ)
  refine le_antisymm ?_ ((@TauCeti.FinalLocallyConvexTopology.le_iff ℕ E L₂ _ _ _ _ _
    (fun k ↦ (e.toLinearMap.comp (g k)).restrictScalars ℝ) tL₂ htg₂ hcsm₂ hlc₂).mpr fun k ↦
      @Continuous.comp (E k) L₁ L₂ _ tL₁ tL₂ (g k) e.toLinearMap e.continuous
        (ht.symm ▸ TauCeti.FinalLocallyConvexTopology.continuous
          (fun j ↦ (g j).restrictScalars ℝ) k))
  have he_cont : @Continuous L₁ L₂ tL₁ (TauCeti.finalLocallyConvexTopology
      (fun k ↦ (e.toLinearMap.comp (g k)).restrictScalars ℝ)) e.toLinearMap :=
    ht.symm ▸ (@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ E L₁ _ _ _ _ _
      (fun k ↦ (g k).restrictScalars ℝ) L₂ _ _ (TauCeti.finalLocallyConvexTopology
        (fun k ↦ (e.toLinearMap.comp (g k)).restrictScalars ℝ))
      inferInstance inferInstance inferInstance 𝕜 _ _ _ _ _ _ e.toLinearMap).mpr fun k ↦
        TauCeti.FinalLocallyConvexTopology.continuous
          (fun j ↦ (e.toLinearMap.comp (g j)).restrictScalars ℝ) k
  have hcomp := @Continuous.comp L₂ L₁ L₂ tL₂ tL₁ (TauCeti.finalLocallyConvexTopology
      (fun k ↦ (e.toLinearMap.comp (g k)).restrictScalars ℝ))
    e.symm.toLinearMap e.toLinearMap he_cont e.symm.continuous
  rw [show (e.toLinearMap : L₁ → L₂) ∘ (e.symm.toLinearMap : L₂ → L₁) = id from
    funext fun x ↦ e.apply_symm_apply x] at hcomp
  exact (@continuous_id_iff_le L₂ tL₂ _).mp hcomp

private lemma of_submodules_presentation {𝕜 : Type*} {L : Type u} [RCLike 𝕜] [AddCommGroup L]
    [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]
    (S : ℕ → Submodule 𝕜 L) (hS : Monotone S) (u : ∀ k, UniformSpace (S k))
    (hsup : (⨆ k, S k) = ⊤) (hFr : ∀ k, @IsFrechetSpace 𝕜 (S k) _ _ _ (u k))
    (hcont : ∀ k, @Continuous (S k) (S (k + 1)) (u k).toTopologicalSpace
      (u (k + 1)).toTopologicalSpace (Submodule.inclusion (hS (Nat.le_succ k))))
    (htL : tL = @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ S k) L _ _
      (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ)) :
    let E : ℕ → Type u := fun k ↦ SubmoduleStep (S k) (u k)
    (∀ k, IsFrechetSpace 𝕜 (E k)) ∧
    ∃ (f : ∀ k, E k →L[𝕜] E (k + 1)) (ι : ∀ k, E k →L[𝕜] L),
      (∀ k x, ι k x = (x.val : L)) ∧ IsSequentialInductiveLimit 𝕜 f ι ∧
      ∀ k, (@Topology.IsEmbedding (S k) (S (k + 1)) (u k).toTopologicalSpace
        (u (k + 1)).toTopologicalSpace (Submodule.inclusion (hS (Nat.le_succ k)))) →
        Topology.IsEmbedding (f k) := by
  let E : ℕ → Type u := fun k ↦ SubmoduleStep (S k) (u k)
  have hval_emb : ∀ k, @Topology.IsEmbedding (E k) (S k) _ (u k).toTopologicalSpace
      SubmoduleStep.val := fun k ↦
    @Topology.IsEmbedding.mk _ _ _ (u k).toTopologicalSpace _
      (@Topology.IsInducing.mk _ _ _ (u k).toTopologicalSpace _
        UniformSpace.toTopologicalSpace_comap) (fun _ _ h ↦ SubmoduleStep.ext h)
  let f : ∀ k, E k →L[𝕜] E (k + 1) := fun k ↦
    { toFun := fun x ↦ ⟨Submodule.inclusion (hS (Nat.le_succ k)) x.val⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := by
        change @Continuous (E k) (E (k + 1)) ((u k).comap SubmoduleStep.val).toTopologicalSpace
          ((u (k + 1)).comap SubmoduleStep.val).toTopologicalSpace _
        rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
        exact @Continuous.comp _ _ _ _ (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace
          SubmoduleStep.val _ (hcont k)
          (@Topology.IsEmbedding.continuous _ _ _ _ (u k).toTopologicalSpace (hval_emb k)) }
  let g : ∀ k, E k →ₗ[𝕜] L :=
    fun k ↦ (S k).subtype.comp (submoduleStepLinearEquiv (S k) (u k)).symm.toLinearMap
  have htLE : tL = TauCeti.finalLocallyConvexTopology (fun k ↦ (g k).restrictScalars ℝ) :=
    htL.trans (finalLocallyConvexTopology_comap (fun k ↦ (S k).subtype) g
      (fun k ↦ submoduleStepLinearEquiv (S k) (u k)) fun _ _ ↦ rfl)
  let ι : ∀ k, E k →L[𝕜] L := fun k ↦
    ⟨g k, htLE.symm ▸ TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (g j).restrictScalars ℝ) k⟩
  refine ⟨fun k ↦ @isFrechetSpace_of_linearEquiv 𝕜 (S k) (E k) _ _ _ (u k) (hFr k) _ _
    (submoduleStepLinearEquiv (S k) (u k)), f, ι, fun _ _ ↦ rfl,
    ⟨fun k ↦ by ext x; rfl, fun k _ _ hxy ↦ SubmoduleStep.ext (Subtype.val_injective hxy),
      ?_, htLE⟩, fun k hemb ↦ (@Topology.IsEmbedding.of_comp_iff (E k) (E (k + 1)) (S (k + 1))
        (f k) SubmoduleStep.val _ _ (u (k + 1)).toTopologicalSpace (hval_emb (k + 1))).mp
        (@Topology.IsEmbedding.comp (E k) (S k) (S (k + 1)) SubmoduleStep.val _ _
          (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace hemb (hval_emb k))⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  rcases (Submodule.mem_iSup_of_directed S hS.directed_le).mp
    (show x ∈ ⨆ k, S k by rw [hsup]; trivial) with ⟨k, hk⟩; exact ⟨k, ⟨⟨x, hk⟩⟩, rfl⟩

section EquivInvariance
variable {𝕜 : Type*} {L₁ : Type u} {L₂ : Type v} [RCLike 𝕜]
  [AddCommGroup L₁] [Module 𝕜 L₁] [Module ℝ L₁] [IsScalarTower ℝ 𝕜 L₁] [TopologicalSpace L₁]
  [AddCommGroup L₂] [Module 𝕜 L₂] [Module ℝ L₂] [IsScalarTower ℝ 𝕜 L₂] [TopologicalSpace L₂]

private lemma isSequentialInductiveLimit_transport {E : ℕ → Type*} [∀ k, AddCommGroup (E k)]
    [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)] [∀ k, IsScalarTower ℝ 𝕜 (E k)]
    [∀ k, TopologicalSpace (E k)] {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L₁}
    (h : IsSequentialInductiveLimit 𝕜 f ι) (e : L₁ ≃L[𝕜] L₂) :
    IsSequentialInductiveLimit 𝕜 f (fun k ↦ e.toContinuousLinearMap.comp (ι k)) :=
  ⟨fun k ↦ by rw [ContinuousLinearMap.comp_assoc, h.comp_transition k],
   fun k ↦ e.injective.comp (h.injective k),
   by ext y; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨k, x, hx⟩ := h.exists_eq_apply (e.symm y); exact ⟨k, x, by simp [hx]⟩,
   finalLocallyConvexTopology_transport e (fun k ↦ (ι k).toLinearMap) h.isInductiveLimitTopology⟩

/-- Transport of `IsLFSpace` along a continuous linear equivalence `e : L₁ ≃L[𝕜] L₂`. -/
theorem IsLFSpace.of_continuousLinearEquiv [h : IsLFSpace 𝕜 L₁] (e : L₁ ≃L[𝕜] L₂) :
    IsLFSpace 𝕜 L₂ := by
  have := h.t2Space; have : T2Space L₂ := e.symm.toHomeomorph.isEmbedding.t2Space
  obtain ⟨S, hS, u, hsup, hFr, hcont, htL⟩ := h.exists_presentation
  obtain ⟨hFrE, f, ι₁, -, hseq, -⟩ := of_submodules_presentation S hS u hsup hFr hcont htL
  exact IsLFSpace.of_presentation ⟨hFrE, inferInstance, isSequentialInductiveLimit_transport hseq e⟩

/-- Invariance of `IsLFSpace` under continuous linear equivalences. -/
theorem ContinuousLinearEquiv.isLFSpace_iff (e : L₁ ≃L[𝕜] L₂) : IsLFSpace 𝕜 L₁ ↔ IsLFSpace 𝕜 L₂ :=
  ⟨fun _ ↦ IsLFSpace.of_continuousLinearEquiv e, fun _ ↦ IsLFSpace.of_continuousLinearEquiv e.symm⟩

/-- Transport of `IsStrictLFSpace` along a continuous linear equivalence `e : L₁ ≃L[𝕜] L₂`. -/
theorem IsStrictLFSpace.of_continuousLinearEquiv [h : IsStrictLFSpace 𝕜 L₁] (e : L₁ ≃L[𝕜] L₂) :
    IsStrictLFSpace 𝕜 L₂ := by
  have := h.t2Space; have : T2Space L₂ := e.symm.toHomeomorph.isEmbedding.t2Space
  obtain ⟨S, hS, u, hsup, hFr, hemb, htL⟩ := h.exists_presentation
  obtain ⟨hFrE, f, ι₁, -, hseq, hf_emb⟩ := of_submodules_presentation S hS u hsup hFr
    (fun k ↦ @Topology.IsEmbedding.continuous _ _ _ (u k).toTopologicalSpace
      (u (k + 1)).toTopologicalSpace (hemb k)) htL
  exact IsStrictLFSpace.of_presentation
    ⟨hFrE, inferInstance, ⟨isSequentialInductiveLimit_transport hseq e, fun k ↦ hf_emb k (hemb k)⟩⟩

/-- Invariance of `IsStrictLFSpace` under continuous linear equivalences. -/
theorem ContinuousLinearEquiv.isStrictLFSpace_iff (e : L₁ ≃L[𝕜] L₂) :
    IsStrictLFSpace 𝕜 L₁ ↔ IsStrictLFSpace 𝕜 L₂ :=
  ⟨fun _ ↦ IsStrictLFSpace.of_continuousLinearEquiv e,
   fun _ ↦ IsStrictLFSpace.of_continuousLinearEquiv e.symm⟩
end EquivInvariance
end LFSpaceClasses
end InductiveLimitDefs

/-! ### Fundamental theorems on strict inductive limits -/

section StrictInductiveTheorems
namespace IsStrictInductiveLimit
section CoreProperties
variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)] [∀ k, IsTopologicalAddGroup (E k)]
  [∀ k, ContinuousSMul 𝕜 (E k)] [∀ k, LocallyConvexSpace ℝ (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]
  {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}

omit [∀ k, LocallyConvexSpace ℝ (E k)] in
private lemma absConvex_mem_nhds_of_preimage (h : IsSequentialInductiveLimit 𝕜 f ι) {V : Set L}
    (hV_abs : AbsConvex 𝕜 V) (hV_pre : ∀ k, ι k ⁻¹' V ∈ 𝓝 (0 : E k)) : V ∈ 𝓝 (0 : L) := by
  have : IsTopologicalAddGroup L := h.isInductiveLimitTopology.isTopologicalAddGroup
  have hV_abs_real : Absorbent ℝ V := fun x ↦ by
    obtain ⟨k, y, rfl⟩ := h.exists_eq_apply x
    have : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
    refine Filter.Eventually.mono (absorbent_nhds_zero (𝕜 := ℝ) (hV_pre k) y) fun r hr _ hxy ↦ ?_
    rcases Set.mem_smul_set.mp (hr rfl) with ⟨u, hu, hru⟩
    rw [hxy]; refine Set.mem_smul_set.mpr ⟨ι k u, hu, ?_⟩
    rw [← hru, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  let q : Seminorm 𝕜 L := gaugeSeminorm hV_abs.1 (hV_abs.2.lift ℝ) hV_abs_real
  have hq_cont : Continuous q := h.isInductiveLimitTopology.continuous_seminorm_iff q |>.mpr fun k ↦
    Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hV_pre k) fun y hy ↦ by
      rw [Seminorm.mem_closedBall_zero]; exact gauge_le_one_of_mem hy)
  exact Filter.mem_of_superset (q.ball_mem_nhds hq_cont zero_lt_one) fun x hx ↦
    setOfPred_gauge_lt_one_subset_self (hV_abs.2.lift ℝ) hV_abs_real.zero_mem hV_abs_real
      (q.mem_ball_zero.mp hx)

/-- **Exact 0-neighborhood extension on a strict inductive limit**: `ι k₀ ⁻¹' V = U`. -/
theorem exists_absConvex_nhds_preimage_eq (h : IsStrictInductiveLimit 𝕜 f ι) (k₀ : ℕ)
    {U : Set (E k₀)} (hU_nhds : U ∈ 𝓝 (0 : E k₀)) (hU_abs : AbsConvex 𝕜 U) :
    ∃ V : Set L, V ∈ 𝓝 (0 : L) ∧ AbsConvex 𝕜 V ∧ ι k₀ ⁻¹' V = U := by
  classical
  let build : (m : ℕ) → {W : Set (E (k₀ + m)) // W ∈ 𝓝 0 ∧ AbsConvex 𝕜 W} :=
    Nat.rec ⟨U, hU_nhds, hU_abs⟩ fun m S ↦
      let hex := (h.2 (k₀ + m)).exists_absConvex_nhds_preimage_eq S.2.1 S.2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩
  let W : ∀ m, Set (E (k₀ + m)) := fun m ↦ (build m).1
  have hW_pre : ∀ m, f (k₀ + m) ⁻¹' W (m + 1) = W m := fun m ↦
    (Classical.choose_spec ((h.2 (k₀ + m)).exists_absConvex_nhds_preimage_eq (build m).2.1
      (build m).2.2)).2.2
  have hW_pre_le : ∀ {m n : ℕ} (hmn : m ≤ n),
      inductiveTransition f (Nat.add_le_add_left hmn k₀) ⁻¹' W n = W m := by
    intro m n hmn; induction hmn with | refl => simp [inductiveTransition_refl] | @step n hmn ih =>
      have h' : m ≤ n := hmn; rw [show Nat.add_le_add_left (Nat.le_succ_of_le h') k₀ =
        Nat.le_succ_of_le (Nat.add_le_add_left h' k₀) from rfl,
        inductiveTransition_succ_right f (Nat.add_le_add_left h' k₀)]
      change inductiveTransition f _ ⁻¹' (f (k₀ + n) ⁻¹' W (n + 1)) = W m; rw [hW_pre n, ih]
  let V : Set L := ⋃ m, ι (k₀ + m) '' W m
  have hV_abs : AbsConvex 𝕜 V := by
    refine ⟨fun a ha _ hy ↦ ?_, fun _ hx _ hy a b ha hb hab ↦ ?_⟩
    · rcases Set.mem_smul_set.mp hy with ⟨_, hyV, rfl⟩
      rcases Set.mem_iUnion.mp hyV with ⟨m, u, hu, rfl⟩
      exact Set.mem_iUnion.mpr
        ⟨m, a • u, (build m).2.2.1 a ha (Set.smul_mem_smul_set hu), map_smul _ _ _⟩
    · rcases Set.mem_iUnion.mp hx with ⟨m₁, u₁, hu₁, rfl⟩
      rcases Set.mem_iUnion.mp hy with ⟨m₂, u₂, hu₂, rfl⟩
      have h1 := Nat.add_le_add_left (le_max_left m₁ m₂) k₀
      have h2 := Nat.add_le_add_left (le_max_right m₁ m₂) k₀
      rw [← hW_pre_le (le_max_left m₁ m₂)] at hu₁; rw [← hW_pre_le (le_max_right m₁ m₂)] at hu₂
      refine Set.mem_iUnion.mpr ⟨max m₁ m₂,
        a • inductiveTransition f h1 u₁ + b • inductiveTransition f h2 u₂,
        (build _).2.2.2 hu₁ hu₂ ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul,
        show ι (k₀ + max m₁ m₂) (inductiveTransition f h1 u₁) = ι (k₀ + m₁) u₁ from
          DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition h1) u₁,
        show ι (k₀ + max m₁ m₂) (inductiveTransition f h2 u₂) = ι (k₀ + m₂) u₂ from
          DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition h2) u₂]
  refine ⟨V, absConvex_mem_nhds_of_preimage h.1 hV_abs fun k ↦ ?_, hV_abs, ?_⟩
  · have hk' : k ≤ k₀ + (k - k₀) := by omega
    refine Filter.mem_of_superset (((inductiveTransition f hk').continuous.tendsto' 0 0
      (map_zero _)).eventually (build (k - k₀)).2.1) fun y hy ↦ ?_
    change ι k y ∈ V; rw [← DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition hk') y]
    exact Set.mem_iUnion.mpr ⟨k - k₀, inductiveTransition f hk' y, hy, rfl⟩
  · ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_iUnion.mpr ⟨0, x, hx, rfl⟩⟩
    rcases Set.mem_iUnion.mp hx with ⟨n, y, hy, hxy⟩
    have h1 := Nat.add_le_add_left (Nat.zero_le n) k₀
    have heq : inductiveTransition f h1 x = y := h.1.injective (k₀ + n)
      ((DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition h1) x).trans hxy.symm)
    have hpre := hW_pre_le (Nat.zero_le n); change inductiveTransition f h1 ⁻¹' W n = U at hpre
    rw [← hpre]; change inductiveTransition f h1 x ∈ W n; rwa [heq]

/-- **Topological embedding of every step** in a strict inductive limit. -/
theorem isEmbedding (h : IsStrictInductiveLimit 𝕜 f ι) (k : ℕ) : Topology.IsEmbedding (ι k) := by
  have : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  have : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 (E k) := LocallyConvexSpace.of_real
  refine ⟨?_, h.1.injective k⟩; change Topology.IsInducing (ι k).toAddMonoidHom
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (((ι k).continuous.tendsto' 0 0 (map_zero (ι k))).le_comap) fun U hU ↦ ?_
  obtain ⟨U₀, ⟨hU₀_nhds, hU₀_abs⟩, hU₀_sub⟩ := (nhds_hasBasis_absConvex 𝕜 (E k)).mem_iff.mp hU
  obtain ⟨V, hV_nhds, -, hV_pre⟩ := h.exists_absConvex_nhds_preimage_eq k hU₀_nhds hU₀_abs
  exact Filter.mem_comap.mpr ⟨V, hV_nhds, hV_pre.subset.trans hU₀_sub⟩

/-- **Exact continuous seminorm extension on a strict inductive limit**: `q.comp (ι k₀) = p`. -/
theorem exists_continuous_seminorm_comp_eq (h : IsStrictInductiveLimit 𝕜 f ι) (k₀ : ℕ)
    {p : Seminorm 𝕜 (E k₀)} (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 L, Continuous q ∧ q.comp (ι k₀).toLinearMap = p := by
  have : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 L := h.1.isInductiveLimitTopology.continuousSMul
  have : LocallyConvexSpace ℝ L := h.1.isInductiveLimitTopology.locallyConvexSpace_real
  exact (h.isEmbedding k₀).exists_continuous_seminorm_comp_eq hp

/-- **Hausdorffness of a strict inductive limit** of Hausdorff steps. -/
theorem t2Space [∀ k, T2Space (E k)] (h : IsStrictInductiveLimit 𝕜 f ι) : T2Space L := by
  have : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  refine t2Space_iff_disjoint_nhds.mpr fun x₁ x₂ hne ↦ ?_
  obtain ⟨k, y, hy_eq⟩ := h.1.exists_eq_apply (x₁ - x₂)
  have hy : y ≠ 0 := fun hy0 ↦ sub_ne_zero.mpr hne (hy_eq.symm.trans (by rw [hy0, map_zero]))
  have : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 (E k) := LocallyConvexSpace.of_real
  have : PolynormableSpace 𝕜 (E k) := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E k)).mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (Ne.symm hy))
  obtain ⟨q, hq_cont, hq_eq⟩ := h.exists_continuous_seminorm_comp_eq k hp_cont
  have hq_ne : q (x₁ - x₂) ≠ 0 := fun h0 ↦ hp_sub (by
    rw [Seminorm.mem_ball_zero, show p y = q (x₁ - x₂) from
      (DFunLike.congr_fun hq_eq y).symm.trans (congr_arg q hy_eq), h0]; exact zero_lt_one) rfl
  have hr : 0 < q (x₁ - x₂) / 2 := half_pos (lt_of_le_of_ne (apply_nonneg q _) hq_ne.symm)
  refine Filter.disjoint_iff.mpr ⟨{z | q (z - x₁) < q (x₁ - x₂) / 2},
    (isOpen_lt (hq_cont.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simp [hr]), {z | q (z - x₂) < q (x₁ - x₂) / 2},
    (isOpen_lt (hq_cont.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simp [hr]), Set.disjoint_left.mpr fun z (hz₁ : q _ < _) (hz₂ : q _ < _) ↦ ?_⟩
  have h1 := map_add_le_add q (-(z - x₁)) (z - x₂)
  rw [show -(z - x₁) + (z - x₂) = x₁ - x₂ by abel, map_neg_eq_map] at h1; linarith

/-- **Closedness of step ranges**: if every `f k` has closed range, then every `ι k` does. -/
theorem isClosed_range (h : IsStrictInductiveLimit 𝕜 f ι)
    (hclosed : ∀ k, IsClosed (Set.range (f k))) (k₀ : ℕ) : IsClosed (Set.range (ι k₀)) := by
  have : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  obtain ⟨k, y, rfl⟩ := h.1.exists_eq_apply x
  have hgt : k₀ < k := by
    by_contra hle; exact hx ⟨inductiveTransition f (not_lt.mp hle) y,
      DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition (not_lt.mp hle)) y⟩
  let N : Submodule 𝕜 (E k) := LinearMap.range (inductiveTransition f hgt.le).toLinearMap
  have hy_not : y ∉ (N : Set (E k)) := fun ⟨z, hz⟩ ↦
    hx ⟨z, (DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition hgt.le) z).symm.trans
      (congr_arg (ι k) hz)⟩
  have : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 (E k) := LocallyConvexSpace.of_real
  obtain ⟨U, ⟨hU_nhds, hU_abs⟩, hU_sub⟩ := (nhds_hasBasis_absConvex 𝕜 (E k)).mem_iff.mp
    (((continuous_const.add continuous_id).tendsto' 0 y (add_zero y)).eventually
      ((isClosed_range_inductiveTransition h.2 hclosed hgt.le).isOpen_compl.mem_nhds hy_not))
  let U₀ : Set (E k) := U + (N : Set (E k))
  have hU₀_abs : AbsConvex 𝕜 U₀ := absConvex_add_submodule hU_abs N
  have hy_not_U₀ : y ∉ U₀ := fun ⟨u, hu, v, hv, huv⟩ ↦ by
    have huv' : u + v = y := huv; exact hU_sub (hU_abs.1.neg_mem_iff.mpr hu)
      (show y + (-u) ∈ (N : Set (E k)) by rwa [show y + (-u) = v by rw [← huv']; abel])
  obtain ⟨V, hV_nhds, -, hV_pre⟩ := h.exists_absConvex_nhds_preimage_eq k
    (Filter.mem_of_superset hU_nhds fun u hu ↦ ⟨u, hu, 0, N.zero_mem, add_zero u⟩ :
      U₀ ∈ 𝓝 (0 : E k)) hU₀_abs
  refine Filter.mem_of_superset (((continuous_id.sub continuous_const).tendsto' (ι k y) 0
    (sub_self _)).eventually hV_nhds) fun z hz ⟨w, hzw⟩ ↦ ?_
  have hin : inductiveTransition f hgt.le w - y ∈ U₀ := by
    rw [← hV_pre]; change ι k (inductiveTransition f hgt.le w - y) ∈ V
    rw [map_sub, show ι k (inductiveTransition f hgt.le w) = ι k₀ w from
      DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition hgt.le) w, hzw]; exact hz
  rcases hU₀_abs.1.neg_mem_iff.mpr hin with ⟨u, hu, v, hv, huv⟩
  have huv' : u + v = -(inductiveTransition f hgt.le w - y) := huv
  exact hy_not_U₀ ⟨u, hu, v + inductiveTransition f hgt.le w, N.add_mem hv ⟨w, rfl⟩,
    show u + (v + inductiveTransition f hgt.le w) = y by rw [← add_assoc, huv']; abel⟩

/-- **Regularity of strict inductive limits** (set-valued form). -/
theorem isVonNBounded_iff (h : IsStrictInductiveLimit 𝕜 f ι)
    (hclosed : ∀ k, IsClosed (Set.range (f k))) {B : Set L} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ k : ℕ, B ⊆ Set.range (ι k) ∧ Bornology.IsVonNBounded 𝕜 (ι k ⁻¹' B) := by
  have : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 L := h.1.isInductiveLimitTopology.continuousSMul
  have : PolynormableSpace 𝕜 L := h.1.isInductiveLimitTopology.polynormableSpace
  refine ⟨fun hB ↦ ?_, fun ⟨k, hsub, hBk⟩ ↦
    by rw [← Set.image_preimage_eq_iff.mpr hsub]; exact hBk.image (ι k)⟩
  by_contra hnot
  have hnot_sub : ∀ k : ℕ, ¬ B ⊆ Set.range (ι k) := fun k hsub ↦ hnot ⟨k, hsub, by
    have : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace 𝕜 (E k) := LocallyConvexSpace.of_real
    have : PolynormableSpace 𝕜 (E k) := LocallyConvexSpace.toPolynormableSpace
    rw [(PolynormableSpace.withSeminorms 𝕜 (E k)).isVonNBounded_iff_seminorm_bounded]
    rintro ⟨p, hp⟩; obtain ⟨q, hq_cont, hq_eq⟩ := h.exists_continuous_seminorm_comp_eq k hp
    obtain ⟨R, hRpos, hR⟩ :=
      (PolynormableSpace.withSeminorms 𝕜 L).isVonNBounded_iff_seminorm_bounded.mp hB ⟨q, hq_cont⟩
    exact ⟨R, hRpos, fun x hx ↦ (DFunLike.congr_fun hq_eq x).symm ▸ hR _ hx⟩⟩
  have hchoose : ∀ k : ℕ, ∃ (x : L) (m : ℕ), x ∈ B ∧ x ∉ Set.range (ι k) ∧ k < m := fun k ↦ by
    obtain ⟨x, hxB, hx_not⟩ := Set.not_subset.mp (hnot_sub k)
    obtain ⟨m, y, rfl⟩ := h.1.exists_eq_apply x
    exact ⟨ι m y, m, hxB, hx_not, by
      by_contra hle; exact hx_not ⟨inductiveTransition f (not_lt.mp hle) y,
        DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition (not_lt.mp hle)) y⟩⟩
  classical
  let idx : ℕ → ℕ := Nat.rec 0 fun _ k ↦ (hchoose k).choose_spec.choose
  let xSeq : ℕ → L := fun n ↦ (hchoose (idx n)).choose
  have hspec : ∀ n, xSeq n ∈ B ∧ xSeq n ∉ Set.range (ι (idx n)) ∧ idx n < idx (n + 1) :=
    fun n ↦ (hchoose (idx n)).choose_spec.choose_spec
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦ (hspec n).2.2
  have hq_ex : ∀ n : ℕ, ∃ q : Seminorm 𝕜 L, Continuous q ∧
      (∀ y : E (idx n), q (ι (idx n) y) = 0) ∧ (n + 1 : ℝ) ≤ q (xSeq n) := fun n ↦ by
    obtain ⟨r, hr_cont, hr_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 L).mem_iff.mp
      (((continuous_const.sub continuous_id).tendsto' 0 (xSeq n) (sub_zero _)).eventually
        ((h.isClosed_range hclosed (idx n)).isOpen_compl.mem_nhds (hspec n).2.1))
    let N : Submodule 𝕜 L := LinearMap.range (ι (idx n)).toLinearMap
    let q₀ : Seminorm 𝕜 L := (r.quotient N).comp N.mkQ
    have hq₀_ge : 1 ≤ q₀ (xSeq n) := by
      by_contra hlt; obtain ⟨v, hvN, hrv⟩ :=
        Seminorm.exists_add_mem_lt_of_quotient_lt (not_le.mp hlt)
      have hnot_in : xSeq n - (xSeq n + v) ∉ Set.range (ι (idx n)) :=
        hr_sub (show xSeq n + v ∈ r.ball 0 1 by rwa [Seminorm.mem_ball_zero])
      rw [show xSeq n - (xSeq n + v) = -v by abel] at hnot_in; exact hnot_in (N.neg_mem hvN)
    refine ⟨(n + 1 : ℝ≥0) • q₀, ((Seminorm.continuous_quotient hr_cont N).comp
      N.continuous_mkQ).const_smul (n + 1 : ℝ), fun y ↦ ?_, by
        change (n + 1 : ℝ) ≤ ((n + 1 : ℝ≥0) : ℝ) * q₀ (xSeq n)
        rw [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]; nlinarith⟩
    have hmk : N.mkQ (ι (idx n) y) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨y, rfl⟩
    change ((n + 1 : ℝ≥0) : ℝ) * r.quotient N (N.mkQ (ι (idx n) y)) = 0
    rw [hmk, map_zero, mul_zero]
  choose qSeq hqSeq_cont hqSeq_zero hqSeq_ge using hq_ex
  have hfin_supp : ∀ (k : ℕ) (y : E k) (n : ℕ), k ≤ idx n → qSeq n (ι k y) = 0 := fun k y n hkn ↦
    DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition hkn) y ▸
      hqSeq_zero n (inductiveTransition f hkn y)
  have hQ_summable : ∀ x : L, Summable (fun n ↦ qSeq n x) := fun x ↦ by
    obtain ⟨k, y, rfl⟩ := h.1.exists_eq_apply x
    exact summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦
      hfin_supp k y n ((not_lt.mp (Finset.mem_range.not.mp hn)).trans (hidx_mono.id_le n))
  let Q : Seminorm 𝕜 L :=
    { toFun := fun x ↦ ∑' n : ℕ, qSeq n x, map_zero' := by simp
      add_le' := fun x y ↦ (hQ_summable x).tsum_add (hQ_summable y) ▸
        (hQ_summable (x + y)).tsum_le_tsum (fun n ↦ map_add_le_add (qSeq n) x y)
          ((hQ_summable x).add (hQ_summable y))
      neg' := fun _ ↦ by simp only [map_neg_eq_map]
      smul' := fun _ _ ↦ by simp only [map_smul_eq_mul, tsum_mul_left] }
  have hQ_cont : Continuous Q := h.1.isInductiveLimitTopology.continuous_seminorm_iff Q |>.mpr
    fun k ↦ by
      rw [show (Q.comp (ι k).toLinearMap : E k → ℝ) =
          fun y ↦ ∑ n ∈ Finset.range k, qSeq n (ι k y) from funext fun y ↦ tsum_eq_sum fun n hn ↦
        hfin_supp k y n ((not_lt.mp (Finset.mem_range.not.mp hn)).trans (hidx_mono.id_le n))]
      exact continuous_finsetSum _ fun n _ ↦ (hqSeq_cont n).comp (ι k).continuous
  obtain ⟨R, -, hR⟩ :=
    (PolynormableSpace.withSeminorms 𝕜 L).isVonNBounded_iff_seminorm_bounded.mp hB ⟨Q, hQ_cont⟩
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hle : qSeq N (xSeq N) ≤ Q (xSeq N) :=
    (hQ_summable (xSeq N)).le_tsum N fun j _ ↦ apply_nonneg (qSeq j) (xSeq N)
  have hlt : Q (xSeq N) < R := hR (xSeq N) (hspec N).1; linarith [hqSeq_ge N]

/-- **Regularity of strict inductive limits** (image form). -/
theorem isVonNBounded_iff_exists_image (h : IsStrictInductiveLimit 𝕜 f ι)
    (hclosed : ∀ k, IsClosed (Set.range (f k))) {B : Set L} :
    Bornology.IsVonNBounded 𝕜 B ↔
      ∃ (k : ℕ) (A : Set (E k)), Bornology.IsVonNBounded 𝕜 A ∧ B = ι k '' A := by
  rw [h.isVonNBounded_iff hclosed]
  exact ⟨fun ⟨k, hsub, hpre⟩ ↦ ⟨k, ι k ⁻¹' B, hpre, (Set.image_preimage_eq_iff.mpr hsub).symm⟩,
    fun ⟨k, A, hA, hB⟩ ↦ ⟨k, hB ▸ Set.image_subset_range _ _,
      by rwa [hB, Set.preimage_image_eq A (h.1.injective k)]⟩⟩
end CoreProperties

section CompleteSteps
variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)] [∀ k, IsUniformAddGroup (E k)]
  [∀ k, ContinuousSMul 𝕜 (E k)] [∀ k, LocallyConvexSpace ℝ (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]
  {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}

/-- **Automatic closedness of step ranges for complete Hausdorff steps**. -/
theorem isClosed_range_of_completeSpace [∀ k, T2Space (E k)] [∀ k, CompleteSpace (E k)]
    (h : IsStrictInductiveLimit 𝕜 f ι) (k : ℕ) : IsClosed (Set.range (ι k)) :=
  h.isClosed_range (fun j ↦
    LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
      (A := (f j).toLinearMap) ⟨(f j).continuous, h.2 j⟩) k

/-- **Completeness of strict inductive limits** (Schaefer, Ch. II, §6.6). -/
theorem completeSpace [∀ k, T2Space (E k)] [∀ k, CompleteSpace (E k)]
    (h : IsStrictInductiveLimit 𝕜 f ι) :
    @CompleteSpace L (@IsTopologicalAddGroup.rightUniformSpace L _ _
      h.1.isInductiveLimitTopology.isTopologicalAddGroup) := by
  have : IsTopologicalAddGroup L := h.1.isInductiveLimitTopology.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 L := h.1.isInductiveLimitTopology.continuousSMul
  have : ContinuousSMul ℝ L := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace ℝ L := h.1.isInductiveLimitTopology.locallyConvexSpace_real
  have : LocallyConvexSpace 𝕜 L := h.1.isInductiveLimitTopology.locallyConvexSpace
  have : PolynormableSpace 𝕜 L := h.1.isInductiveLimitTopology.polynormableSpace
  have : T2Space L := h.t2Space; let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
  have : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup
  rw [completeSpace_iff_isComplete_univ]; intro ℱ hℱ _
  have hℱ_small : ∀ V ∈ 𝓝 (0 : L), ∃ A ∈ ℱ, ∀ x ∈ A, ∀ y ∈ A, y - x ∈ V := fun V hV ↦
    let ⟨A, hA_mem, hA_sub⟩ := (cauchy_iff.mp hℱ).2 {p : L × L | p.2 - p.1 ∈ V}
      ((uniformity_eq_comap_nhds_zero L).symm ▸ Filter.mem_comap.mpr ⟨V, hV, Subset.rfl⟩)
    ⟨A, hA_mem, fun x hx y hy ↦ hA_sub (Set.mk_mem_prod hx hy)⟩
  have hex_k : ∃ k : ℕ, ∀ F ∈ ℱ, ∀ V ∈ 𝓝 (0 : L), ((F + V) ∩ Set.range (ι k)).Nonempty := by
    by_contra hnot; push Not at hnot; choose F hF W hW hdisj using hnot
    have hW' : ∀ k, ∃ W' : Set L, W' ∈ 𝓝 (0 : L) ∧ AbsConvex 𝕜 W' ∧ W' ⊆ W k := fun k ↦
      let ⟨W', h1, h2⟩ := (nhds_hasBasis_absConvex 𝕜 L).mem_iff.mp (hW k); ⟨W', h1.1, h1.2, h2⟩
    choose W' hW'_nhds hW'_abs hW'_sub using hW'
    let V : Set L := absConvexHull 𝕜 (⋃ j : ℕ, (⋂ i ∈ Finset.range (j + 1), W' i) ∩ Set.range (ι j))
    have hV_sub : ∀ k : ℕ, V ⊆ W' k + Set.range (ι k) := fun k ↦ by
      let N : Submodule 𝕜 L := LinearMap.range (ι k).toLinearMap
      refine absConvexHull_min (Set.iUnion_subset fun j x hx ↦ ?_)
        (absConvex_add_submodule (hW'_abs k) N)
      by_cases hjk : j ≤ k
      · rcases hx.2 with ⟨y, rfl⟩
        exact ⟨0, mem_of_mem_nhds (hW'_nhds k), ι j y, ⟨inductiveTransition f hjk y,
          DFunLike.congr_fun (comp_inductiveTransition h.1.comp_transition hjk) y⟩, zero_add _⟩
      · exact ⟨x, (Set.mem_iInter₂.mp hx.1) k (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (not_le.mp hjk))), 0, N.zero_mem, add_zero x⟩
    obtain ⟨A, hA_mem, hA_small⟩ := hℱ_small V <| absConvex_mem_nhds_of_preimage h.1
      absConvex_absConvexHull fun k ↦ Filter.mem_of_superset (((ι k).continuous.tendsto' 0 0
        (map_zero _)).eventually ((Filter.biInter_finset_mem (Finset.range (k + 1))).mpr
          fun j _ ↦ hW'_nhds j)) fun y hy ↦
            subset_absConvexHull (Set.mem_iUnion.mpr ⟨k, hy, ⟨y, rfl⟩⟩)
    obtain ⟨x, hxA⟩ := hℱ.1.nonempty_of_mem hA_mem; obtain ⟨k, u, rfl⟩ := h.1.exists_eq_apply x
    obtain ⟨y, hyA, hyF⟩ := hℱ.1.nonempty_of_mem (Filter.inter_mem hA_mem (hF k))
    rcases hV_sub k (hA_small y hyA (ι k u) hxA) with ⟨w, hw, _, ⟨v, rfl⟩, hxyz⟩
    have hxyz' : w + ι k v = ι k u - y := hxyz
    have hyw_eq : y + w = ι k (u - v) := by
      rw [map_sub]; calc y + w = y + ((w + ι k v) - ι k v) := by abel
        _ = ι k u - ι k v := by rw [hxyz']; abel
    have hmem : y + w ∈ (F k + W k) ∩ Set.range (ι k) :=
      ⟨⟨y, hyF, w, hW'_sub k hw, rfl⟩, ⟨u - v, hyw_eq.symm⟩⟩
    rw [hdisj k] at hmem; exact hmem
  obtain ⟨k, hk⟩ := hex_k; let 𝒢 : Filter L := ℱ + 𝓝 (0 : L)
  have h𝒢_range : (𝒢 ⊓ 𝓟 (Set.range (ι k))).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun _ hS ↦
      let ⟨F, hF, V, hV, hFV⟩ := Filter.mem_add.mp hS
      (hk F hF V hV).mono (Set.inter_subset_inter_left _ hFV)
  have hℋ_cauchy : Cauchy (𝒢 ⊓ 𝓟 (Set.range (ι k))) := by
    rw [cauchy_iff]; refine ⟨h𝒢_range, fun U hU ↦ ?_⟩; rw [uniformity_eq_comap_nhds_zero L] at hU
    rcases Filter.mem_comap.mp hU with ⟨W, hW_nhds, hW_sub⟩
    obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 L).mem_iff.mp hW_nhds
    have hB_nhds : p.ball 0 (1 / 3) ∈ 𝓝 (0 : L) := p.ball_mem_nhds hp_cont (by norm_num)
    obtain ⟨A₀, hA₀_mem, hA₀_small⟩ := hℱ_small _ hB_nhds
    refine ⟨(A₀ + p.ball 0 (1 / 3)) ∩ Set.range (ι k), Filter.inter_mem_inf
      (Filter.add_mem_add hA₀_mem hB_nhds) (Filter.mem_principal_self _),
      fun q hq ↦ hW_sub (hp_sub ?_)⟩
    rcases hq.1.1 with ⟨a₁, ha₁, v₁, hv₁, hq₁⟩; rcases hq.2.1 with ⟨a₂, ha₂, v₂, hv₂, hq₂⟩
    have hq₁' : a₁ + v₁ = q.1 := hq₁; have hq₂' : a₂ + v₂ = q.2 := hq₂
    rw [Seminorm.mem_ball_zero]; change p (q.2 - q.1) < 1
    rw [show q.2 - q.1 = (a₂ - a₁) + v₂ + (-v₁) by rw [← hq₁', ← hq₂']; abel]
    have h1 := map_add_le_add p ((a₂ - a₁) + v₂) (-v₁); have h2 := map_add_le_add p (a₂ - a₁) v₂
    rw [map_neg_eq_map] at h1
    linarith [p.mem_ball_zero.mp (hA₀_small a₁ ha₁ a₂ ha₂),
      p.mem_ball_zero.mp hv₁, p.mem_ball_zero.mp hv₂]
  obtain ⟨x, _, hx_lim⟩ := (AddMonoidHom.isUniformInducing_of_isInducing
    (f := (ι k).toAddMonoidHom) (h.isEmbedding k).isInducing).isComplete_range
    (𝒢 ⊓ 𝓟 (Set.range (ι k))) hℋ_cauchy inf_le_right
  refine ⟨x, trivial, le_nhds_of_cauchy_adhp hℱ ?_⟩
  rw [ClusterPt, Filter.neBot_iff]; intro hbot
  rcases Filter.disjoint_iff.mp (disjoint_iff.mpr hbot) with ⟨U, hU, F, hF, hUF⟩
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 L).mem_iff.mp
    (((continuous_const.add continuous_id).tendsto' 0 x (add_zero x)).eventually hU)
  have hB_nhds : p.ball 0 (1 / 2) ∈ 𝓝 (0 : L) := p.ball_mem_nhds hp_cont (by norm_num)
  obtain ⟨z, hz₁, ⟨y, hyF, w, hw, hyw⟩, -⟩ := h𝒢_range.nonempty_of_mem <| Filter.inter_mem
    (hx_lim (((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)).eventually hB_nhds))
    (Filter.inter_mem_inf (Filter.add_mem_add hF hB_nhds) (Filter.mem_principal_self _))
  have hz₁' : p (z - x) < 1 / 2 := p.mem_ball_zero.mp hz₁
  have hw' : p w < 1 / 2 := p.mem_ball_zero.mp hw; have hyw' : y + w = z := hyw
  refine Set.disjoint_left.mp hUF (show y ∈ U by
    rw [show y = x + ((z - x) + (-w)) by rw [← hyw']; abel]; apply hp_sub
    rw [Seminorm.mem_ball_zero]; have h1 := map_add_le_add p (z - x) (-w)
    rw [map_neg_eq_map] at h1; linarith) hyF

/-- **Montel property for strict inductive limits of complete Hausdorff Schwartz spaces**. -/
theorem isCompact_of_isClosed_isVonNBounded [∀ k, T2Space (E k)] [∀ k, CompleteSpace (E k)]
    [∀ k, IsSchwartzSpace 𝕜 (E k)] (h : IsStrictInductiveLimit 𝕜 f ι)
    {K : Set L} (hK_closed : IsClosed K) (hK_bdd : Bornology.IsVonNBounded 𝕜 K) : IsCompact K := by
  obtain ⟨k, hK_sub, hK_pre_bdd⟩ := (h.isVonNBounded_iff fun j ↦
    LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
      (A := (f j).toLinearMap) ⟨(f j).continuous, h.2 j⟩).mp hK_bdd
  have : ContinuousSMul ℝ (E k) := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 (E k) := LocallyConvexSpace.of_real
  have : PolynormableSpace 𝕜 (E k) := LocallyConvexSpace.toPolynormableSpace
  rw [← Set.image_preimage_eq_iff.mpr hK_sub]
  exact (IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded
    (hK_closed.preimage (ι k).continuous) hK_pre_bdd).image (ι k).continuous
end CompleteSteps
end IsStrictInductiveLimit

/-- **Regularity of strict LF-spaces**. -/
theorem IsStrictLFSpace.isVonNBounded_iff {𝕜 : Type*} {L : Type u} [RCLike 𝕜] [AddCommGroup L]
    [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]
    [h : IsStrictLFSpace 𝕜 L] :
    ∃ (S : ℕ → Submodule 𝕜 L) (hS : Monotone S) (u : ∀ k, UniformSpace (S k)),
      (⨆ k, S k) = ⊤ ∧ (∀ k, @IsFrechetSpace 𝕜 (S k) _ _ _ (u k)) ∧
      (∀ k, @Topology.IsEmbedding (S k) (S (k + 1)) (u k).toTopologicalSpace
        (u (k + 1)).toTopologicalSpace (Submodule.inclusion (hS (Nat.le_succ k)))) ∧
      ∀ B : Set L, Bornology.IsVonNBounded 𝕜 B ↔
        ∃ k : ℕ, B ⊆ (S k : Set L) ∧ @Bornology.IsVonNBounded 𝕜 (S k) _ _ _
          (u k).toTopologicalSpace ((S k).subtype ⁻¹' B) := by
  obtain ⟨S, hS, u, hsup, hFr, hemb, htL⟩ := h.exists_presentation
  obtain ⟨hFrE, f, ι, hι_val, hseq, hf_emb_of⟩ := of_submodules_presentation S hS u hsup hFr
    (fun k ↦ @Topology.IsEmbedding.continuous _ _ _ (u k).toTopologicalSpace
      (u (k + 1)).toTopologicalSpace (hemb k)) htL
  let E : ℕ → Type u := fun k ↦ SubmoduleStep (S k) (u k)
  have : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (hFrE k).isUniformAddGroup
  have : ∀ k, T2Space (E k) := fun k ↦ (hFrE k).t2Space
  have : ∀ k, CompleteSpace (E k) := fun k ↦ (hFrE k).completeSpace
  have : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have : ∀ k, LocallyConvexSpace ℝ (E k) := fun k ↦ (hFrE k).locallyConvexSpace
  have hf_emb : ∀ k, Topology.IsEmbedding (f k) := fun k ↦ hf_emb_of k (hemb k)
  refine ⟨S, hS, u, hsup, hFr, hemb, fun B ↦ ?_⟩
  rw [(show IsStrictInductiveLimit 𝕜 f ι from ⟨hseq, hf_emb⟩).isVonNBounded_iff fun k ↦
    LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
      (A := (f k).toLinearMap) ⟨(f k).continuous, hf_emb k⟩]
  refine exists_congr fun k ↦ ?_; rw [show Set.range (ι k) = (S k : Set L) by
    ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (hι_val k y).symm ▸ y.val.2,
      fun hx ↦ ⟨⟨⟨x, hx⟩⟩, hι_val k ⟨⟨x, hx⟩⟩⟩⟩]; refine and_congr_right fun _ ↦ ?_
  have hmk_cont : @Continuous (S k) (E k) (u k).toTopologicalSpace _ SubmoduleStep.mk := by
    change @Continuous (S k) (SubmoduleStep (S k) (u k)) (u k).toTopologicalSpace
      ((u k).comap SubmoduleStep.val).toTopologicalSpace SubmoduleStep.mk
    rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
    exact @continuous_id (S k) (u k).toTopologicalSpace
  have hnhds : @Filter.comap (E k) (S k) SubmoduleStep.val
      (@nhds (S k) (u k).toTopologicalSpace 0) = 𝓝 (0 : E k) :=
    (@Topology.IsInducing.nhds_eq_comap (E k) (S k) SubmoduleStep.val (u k).toTopologicalSpace _
      (@Topology.IsInducing.mk _ _ _ (u k).toTopologicalSpace _
        UniformSpace.toTopologicalSpace_comap) 0).symm
  refine ⟨fun h1 V hV ↦ Filter.Eventually.mono
      (h1 (by rw [← hnhds]; exact Filter.mem_comap.mpr ⟨V, hV, Subset.rfl⟩)) fun c hc y hy ↦ ?_,
    fun h2 V hV ↦ Filter.Eventually.mono
      (h2 ((@Continuous.tendsto' (S k) (E k) (u k).toTopologicalSpace _ SubmoduleStep.mk
        hmk_cont 0 0 rfl).eventually hV)) fun c hc x hy ↦ ?_⟩
  · let ⟨u', hu', hcu⟩ := Set.mem_smul_set.mp (hc (show SubmoduleStep.mk y ∈ ι k ⁻¹' B by
      change ι k ⟨y⟩ ∈ B; rw [hι_val]; exact hy))
    exact Set.mem_smul_set.mpr ⟨u'.val, hu', congr_arg SubmoduleStep.val hcu⟩
  · let ⟨u', hu', hcu⟩ := Set.mem_smul_set.mp (hc (show x.val ∈ (S k).subtype ⁻¹' B by
      change (x.val : L) ∈ B; rw [← hι_val]; exact hy))
    exact Set.mem_smul_set.mpr ⟨⟨u'⟩, hu', SubmoduleStep.ext hcu⟩
end StrictInductiveTheorems
