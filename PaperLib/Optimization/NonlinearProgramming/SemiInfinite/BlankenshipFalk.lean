/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.LocalReduction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Topological Blankenship–Falk Convergence and Maximin Epigraphs for Semi-Infinite Programs

Convergence theory and maximin epigraph bridges for `PaperLib.Optimization.SemiInfiniteProgram` and
`PaperLib.Optimization.SemiInfiniteProgram.IsLocalReductionSeq` on general topological spaces:

1. **Local-reduction helpers**: initial-relaxation feasibility
   `IsLocalReductionSeq.x_mem_feasibleOn_zero`, singleton-augmentation builder
   `IsLocalReductionSeq.of_union_singleton`, and finite termination
   `IsLocalReductionSeq.isOptimal_of_nonpos`.
2. **Topological Blankenship–Falk convergence**: cluster-point feasibility
   (`IsLocalReductionSeq.isFeasible_of_mapClusterPt`) and global optimality
   (`IsLocalReductionSeq.isOptimal_of_mapClusterPt`,
   `IsLocalReductionSeq.isOptimal_of_tendsto_subseq`) on arbitrary topological decision and index
   spaces (`[TopologicalSpace X] [TopologicalSpace I]`) without requiring metric structure or
   compactness of `P.baseSet`, together with existence of optimal cluster points and convergent
   subsequences under compactness of the initial relaxed feasible set `P.feasibleOn (S 0)`
   (`IsLocalReductionSeq.exists_mapClusterPt_isOptimal`,
   `IsLocalReductionSeq.exists_subseq_isOptimal`).
3. **Maximin epigraph and nonnegative restriction**: `SemiInfiniteProgram.ofMaximin` and
   `SemiInfiniteProgram.ofMaximinNonneg` lifting $\max_{x \in C_0} \inf_{u \in U} h(x, u)$ into
   canonical semi-infinite programs on `X × ℝ`, with feasibility, worst-case/lower-level
   minimization, `ofMinimax` duality, `sInf`-maximin optimality equivalences, and compactness of
   nonnegative initial relaxed feasible sets `isCompact_feasibleOn_ofMaximinNonneg`.
4. **Witnesses and sharpness**: private dyadic Blankenship–Falk sequence witness on `ℝ` converging
   to the unique SIP optimum `0`, and private non-compactness counterexample on `Set.Ici (0 : ℝ)`
   showing that compactness of `P.feasibleOn (S 0)` cannot be dropped.

## Main declarations

* `PaperLib.Optimization.SemiInfiniteProgram.IsLocalReductionSeq.x_mem_feasibleOn_zero`,
  `SemiInfiniteProgram.IsLocalReductionSeq.of_union_singleton`,
  `SemiInfiniteProgram.IsLocalReductionSeq.isOptimal_of_nonpos`.
* `SemiInfiniteProgram.IsLocalReductionSeq.isFeasible_of_mapClusterPt`,
  `SemiInfiniteProgram.IsLocalReductionSeq.isOptimal_of_mapClusterPt`,
  `SemiInfiniteProgram.IsLocalReductionSeq.isOptimal_of_tendsto_subseq`,
  `SemiInfiniteProgram.IsLocalReductionSeq.exists_mapClusterPt_isOptimal`,
  `SemiInfiniteProgram.IsLocalReductionSeq.exists_subseq_isOptimal`.
* `SemiInfiniteProgram.ofMaximin`, `SemiInfiniteProgram.ofMaximinNonneg`,
  `SemiInfiniteProgram.isFeasibleOn_ofMaximin_iff`,
  `SemiInfiniteProgram.isFeasibleOn_ofMaximinNonneg_iff`,
  `SemiInfiniteProgram.isWorstCaseIndex_ofMaximin_iff`,
  `SemiInfiniteProgram.isWorstCaseIndex_ofMaximinNonneg_iff`,
  `SemiInfiniteProgram.isOptimalOn_ofMaximin_iff`,
  `SemiInfiniteProgram.isOptimalOn_ofMaximinNonneg_iff`,
  `SemiInfiniteProgram.isOptimalOn_ofMaximin_iff_ofMinimax`,
  `SemiInfiniteProgram.isCompact_feasibleOn_ofMaximinNonneg`.
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization

namespace SemiInfiniteProgram

/-! ### 1. Local-Reduction Sequence Helpers -/

section Helpers

variable {X I : Type*}

/-- Every iterate `x k` of an exact local-reduction sequence belongs to the initial relaxed
feasible set `P.feasibleOn (S 0)`. -/
theorem IsLocalReductionSeq.x_mem_feasibleOn_zero {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u) (k : ℕ) :
    x k ∈ P.feasibleOn (S 0) :=
  P.feasibleOn_anti (hseq.S_mono (Nat.zero_le k)) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1

/-- Construct an exact Blankenship–Falk local-reduction sequence from initial containment
`S 0 ⊆ P.indexSet`, relaxed subproblem optima `x k`, worst-case cuts `y k`, and unconditional
singleton updates `S (k + 1) = S k ∪ {y k}`. -/
theorem IsLocalReductionSeq.of_union_singleton {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {y : ℕ → I} (hS₀ : S 0 ⊆ P.indexSet)
    (hx : ∀ k, P.IsOptimalOn (S k) (x k)) (hy : ∀ k, P.IsWorstCaseIndex (x k) (y k))
    (hstep : ∀ k, S (k + 1) = S k ∪ {y k}) :
    P.IsLocalReductionSeq S x (fun k ↦ y (k - 1)) where
  S_mono := monotone_nat_of_le_succ fun k ↦ by
    rw [hstep k]
    exact subset_union_left
  S_subset k := by
    induction k with
    | zero => exact hS₀
    | succ k ih =>
      rw [hstep k]
      exact union_subset ih (singleton_subset_iff.2 (P.isWorstCaseIndex_iff.1 (hy k)).1)
  x_opt := hx
  u_worst k := hy k
  u_mem_of_pos k _ := by
    rw [hstep k]
    exact mem_union_right _ (mem_singleton _)

/-- Finite termination along an exact local-reduction sequence: if at some step `k` the
worst-case violation `P.constraint (x k) (u (k + 1))` is nonpositive, then `x k` is globally
optimal for `P`. -/
theorem IsLocalReductionSeq.isOptimal_of_nonpos {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u) {k : ℕ}
    (hle : P.constraint (x k) (u (k + 1)) ≤ 0) :
    P.IsOptimal (x k) :=
  P.isOptimal_of_worstCase_nonpos (hseq.S_subset k) (hseq.x_opt k) (hseq.u_worst k) hle

end Helpers

/-! ### 2. Topological Blankenship–Falk Convergence -/

section TopologicalConvergence

variable {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]

/-- Topological Blankenship–Falk cluster-point feasibility: if `P.baseSet` is closed,
`P.indexSet` is compact, and `P.constraint` is jointly continuous on `P.baseSet ×ˢ P.indexSet`,
then every cluster point `xStar` of an exact local-reduction sequence is feasible for `P`. -/
theorem IsLocalReductionSeq.isFeasible_of_mapClusterPt {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u)
    (hC : IsClosed P.baseSet) (hU : IsCompact P.indexSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    {xStar : X} (hcl : MapClusterPt xStar atTop x) :
    P.IsFeasible xStar := by
  have hx_base : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  have hxStar_base : xStar ∈ P.baseSet :=
    hC.mem_of_mapClusterPt hcl (Eventually.of_forall hx_base)
  refine P.isFeasible_iff.2 (P.mem_feasibleSet_iff.2 ⟨hxStar_base, fun y hy ↦ ?_⟩)
  by_contra hlt
  push Not at hlt
  set ε : ℝ := P.constraint xStar y / 4 with hε_def
  have hε_pos : 0 < ε := by linarith
  have hg_tube : ∀ z ∈ P.indexSet, ∃ U ∈ 𝓝 xStar, ∃ V ∈ 𝓝 z,
      ∀ x' ∈ U ∩ P.baseSet, ∀ w ∈ V ∩ P.indexSet,
        |P.constraint x' w - P.constraint xStar w| < ε := by
    intro z hz
    have hcont : ContinuousWithinAt (Function.uncurry P.constraint)
        (P.baseSet ×ˢ P.indexSet) (xStar, z) :=
      hg (xStar, z) ⟨hxStar_base, hz⟩
    have hpre : (Function.uncurry P.constraint) ⁻¹'
        Metric.ball (P.constraint xStar z) (ε / 2) ∈
        𝓝[P.baseSet ×ˢ P.indexSet] (xStar, z) :=
      hcont.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ (half_pos hε_pos))
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := hpre
    rw [mem_nhdsWithin] at hU₀ hV₀
    obtain ⟨U, hU_open, hxU, hU_sub⟩ := hU₀
    obtain ⟨V, hV_open, hzV, hV_sub⟩ := hV₀
    refine ⟨U, hU_open.mem_nhds hxU, V, hV_open.mem_nhds hzV, fun x' hx' w hw ↦ ?_⟩
    have h1 : |P.constraint x' w - P.constraint xStar z| < ε / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using
        hUV (show (x', w) ∈ U₀ ×ˢ V₀ from ⟨hU_sub hx', hV_sub hw⟩)
    have h2 : |P.constraint xStar w - P.constraint xStar z| < ε / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using
        hUV (show (xStar, w) ∈ U₀ ×ˢ V₀ from ⟨hU_sub ⟨hxU, hxStar_base⟩, hV_sub hw⟩)
    have htri : |P.constraint x' w - P.constraint xStar w| ≤
        |P.constraint x' w - P.constraint xStar z| +
        |P.constraint xStar w - P.constraint xStar z| := by
      calc |P.constraint x' w - P.constraint xStar w|
          = |(P.constraint x' w - P.constraint xStar z) -
              (P.constraint xStar w - P.constraint xStar z)| := by ring_nf
        _ ≤ |P.constraint x' w - P.constraint xStar z| +
            |P.constraint xStar w - P.constraint xStar z| := abs_sub _ _
    linarith
  choose U₁ hU₁ V₁ hV₁ hUV using hg_tube
  obtain ⟨t, ht_cov⟩ :=
    hU.elim_nhds_subcover' (fun z hz ↦ V₁ z hz) (fun z hz ↦ hV₁ z hz)
  set W : Set X := ⋂ z ∈ t, U₁ z.1 z.2
  have hW_nhds : W ∈ 𝓝 xStar :=
    (biInter_mem t.finite_toSet).2 fun z _ ↦ hU₁ z.1 z.2
  have hW_unif : ∀ x' ∈ W ∩ P.baseSet, ∀ w ∈ P.indexSet,
      |P.constraint x' w - P.constraint xStar w| < ε := by
    intro x' hx' w hw
    obtain ⟨z, hzt, hwV⟩ := mem_iUnion₂.1 (ht_cov hw)
    have hxU : x' ∈ U₁ z.1 z.2 := (mem_iInter₂.1 hx'.1) z hzt
    exact hUV z.1 z.2 x' ⟨hxU, hx'.2⟩ w ⟨hwV, hw⟩
  have hfreq : ∃ᶠ k in atTop, x k ∈ W := hcl.frequently hW_nhds
  obtain ⟨k₁, _, hk₁⟩ := (frequently_atTop.1 hfreq) 0
  obtain ⟨k₂, hk₁₂, hk₂⟩ := (frequently_atTop.1 hfreq) (k₁ + 1)
  have hworst₁ : P.constraint (x k₁) y ≤ P.constraint (x k₁) (u (k₁ + 1)) :=
    isMaxOn_iff.1 (P.isWorstCaseIndex_iff.1 (hseq.u_worst k₁)).2 y hy
  have hdiffy : |P.constraint (x k₁) y - P.constraint xStar y| < ε :=
    hW_unif (x k₁) ⟨hk₁, hx_base k₁⟩ y hy
  have hpos₁ : 0 < P.constraint (x k₁) (u (k₁ + 1)) := by
    have h3 := (abs_lt.1 hdiffy).1
    linarith [hε_def]
  have hu_mem : u (k₁ + 1) ∈ S k₂ :=
    hseq.S_mono hk₁₂ (hseq.u_mem_of_pos k₁ hpos₁)
  have hfeas₂ : P.constraint (x k₂) (u (k₁ + 1)) ≤ 0 :=
    (P.mem_feasibleOn_iff.1 (P.isOptimalOn_iff.1 (hseq.x_opt k₂)).1).2 _ hu_mem
  have hu_U : u (k₁ + 1) ∈ P.indexSet := (P.isWorstCaseIndex_iff.1 (hseq.u_worst k₁)).1
  have hdiff2 : |P.constraint (x k₂) (u (k₁ + 1)) - P.constraint xStar (u (k₁ + 1))| < ε :=
    hW_unif (x k₂) ⟨hk₂, hx_base k₂⟩ (u (k₁ + 1)) hu_U
  have hdiff1 : |P.constraint (x k₁) (u (k₁ + 1)) - P.constraint xStar (u (k₁ + 1))| < ε :=
    hW_unif (x k₁) ⟨hk₁, hx_base k₁⟩ (u (k₁ + 1)) hu_U
  have h1 := (abs_lt.1 hdiff1).2
  have h2 := (abs_lt.1 hdiff2).1
  have h3 := (abs_lt.1 hdiffy).1
  linarith [hε_def]

/-- Topological Blankenship–Falk convergence theorem: if `P.baseSet` is closed, `P.indexSet` is
compact, `P.obj` is continuous on `P.baseSet`, and `P.constraint` is jointly continuous on
`P.baseSet ×ˢ P.indexSet`, then every cluster point `xStar` of an exact local-reduction sequence is
globally optimal for `P`. -/
theorem IsLocalReductionSeq.isOptimal_of_mapClusterPt {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u)
    (hC : IsClosed P.baseSet) (hU : IsCompact P.indexSet) (hf : ContinuousOn P.obj P.baseSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    {xStar : X} (hcl : MapClusterPt xStar atTop x) :
    P.IsOptimal xStar := by
  have hfeas : xStar ∈ P.feasibleSet :=
    P.isFeasible_iff.1 (hseq.isFeasible_of_mapClusterPt hC hU hg hcl)
  refine P.isOptimal_iff.2 ⟨hfeas, isMinOn_iff.2 fun y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hx_base : ∀ k, x k ∈ P.baseSet := fun k ↦
    P.feasibleOn_subset_baseSet (S k) (P.isOptimalOn_iff.1 (hseq.x_opt k)).1
  have hxStar_base : xStar ∈ P.baseSet := P.feasibleSet_subset_baseSet hfeas
  have hf_at : ContinuousWithinAt P.obj P.baseSet xStar := hf xStar hxStar_base
  have hmem : P.obj ⁻¹' Ioi (P.obj y) ∈ 𝓝[P.baseSet] xStar :=
    hf_at.preimage_mem_nhdsWithin (Ioi_mem_nhds hlt)
  rw [mem_nhdsWithin] at hmem
  obtain ⟨U, hU_open, hxStarU, hU_sub⟩ := hmem
  have hfreq : ∃ᶠ k in atTop, x k ∈ U := hcl.frequently (hU_open.mem_nhds hxStarU)
  obtain ⟨k, _, hk⟩ := (frequently_atTop.1 hfreq) 0
  have hlt_k : P.obj y < P.obj (x k) := hU_sub ⟨hk, hx_base k⟩
  have hle_k : P.obj (x k) ≤ P.obj y := hseq.obj_le_of_mem_feasibleSet k hy
  linarith

/-- Sequential version of topological Blankenship–Falk convergence: if a strictly increasing
subsequence `x ∘ φ` converges to `xStar`, then `xStar` is globally optimal for `P`. -/
theorem IsLocalReductionSeq.isOptimal_of_tendsto_subseq {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u)
    (hC : IsClosed P.baseSet) (hU : IsCompact P.indexSet) (hf : ContinuousOn P.obj P.baseSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    {xStar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (htend : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    P.IsOptimal xStar :=
  hseq.isOptimal_of_mapClusterPt hC hU hf hg (htend.mapClusterPt.of_comp hφ.tendsto_atTop)

/-- Existence of a globally optimal cluster point when the initial relaxed feasible set
`P.feasibleOn (S 0)` is compact, without assuming compactness of `P.baseSet`. -/
theorem IsLocalReductionSeq.exists_mapClusterPt_isOptimal {P : SemiInfiniteProgram X I}
    {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I} (hseq : P.IsLocalReductionSeq S x u)
    (hC : IsClosed P.baseSet) (hU : IsCompact P.indexSet) (hf : ContinuousOn P.obj P.baseSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hF0 : IsCompact (P.feasibleOn (S 0))) :
    ∃ xStar, MapClusterPt xStar atTop x ∧ P.IsOptimal xStar := by
  have hmem : ∀ᶠ k in atTop, x k ∈ P.feasibleOn (S 0) :=
    Eventually.of_forall hseq.x_mem_feasibleOn_zero
  obtain ⟨xStar, _, hcl⟩ := hF0.exists_mapClusterPt (tendsto_principal.2 hmem)
  exact ⟨xStar, hcl, hseq.isOptimal_of_mapClusterPt hC hU hf hg hcl⟩

/-- Existence of a convergent subsequence to a global optimum in a first-countable space when the
initial relaxed feasible set `P.feasibleOn (S 0)` is compact. -/
theorem IsLocalReductionSeq.exists_subseq_isOptimal [FirstCountableTopology X]
    {P : SemiInfiniteProgram X I} {S : ℕ → Set I} {x : ℕ → X} {u : ℕ → I}
    (hseq : P.IsLocalReductionSeq S x u) (hC : IsClosed P.baseSet) (hU : IsCompact P.indexSet)
    (hf : ContinuousOn P.obj P.baseSet)
    (hg : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet))
    (hF0 : IsCompact (P.feasibleOn (S 0))) :
    ∃ xStar, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧ P.IsOptimal xStar := by
  obtain ⟨xStar, _, φ, hφ, htend⟩ := hF0.tendsto_subseq hseq.x_mem_feasibleOn_zero
  exact ⟨xStar, φ, hφ, htend, hseq.isOptimal_of_tendsto_subseq hC hU hf hg hφ htend⟩

end TopologicalConvergence

/-! ### 3. Maximin Epigraph SIP and Nonnegative Restriction -/

section MaximinEpigraph

variable {X I : Type*}

/-- Epigraph semi-infinite program on `X × ℝ` associated with the maximin problem
`max_{x ∈ C₀} inf_{u ∈ U} h x u`: minimizes `(x, t) ↦ -t` over `C₀ ×ˢ Set.univ` subject to
`t - h x u ≤ 0` for all `u ∈ U`. -/
def ofMaximin (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    SemiInfiniteProgram (X × ℝ) I where
  baseSet := C₀ ×ˢ Set.univ
  indexSet := U
  obj p := -p.2
  constraint p u := p.2 - h p.1 u

/-- Definitional unfolding of `SemiInfiniteProgram.ofMaximin`. -/
theorem ofMaximin_def (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    ofMaximin C₀ U h =
      { baseSet := C₀ ×ˢ Set.univ
        indexSet := U
        obj := fun p ↦ -p.2
        constraint := fun p u ↦ p.2 - h p.1 u } := by
  rfl

@[simp, grind =]
theorem ofMaximin_baseSet (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    (ofMaximin C₀ U h).baseSet = C₀ ×ˢ Set.univ := by
  rfl

@[simp, grind =]
theorem ofMaximin_indexSet (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    (ofMaximin C₀ U h).indexSet = U := by
  rfl

@[simp, grind =]
theorem ofMaximin_obj (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    (ofMaximin C₀ U h).obj = fun p : X × ℝ ↦ -p.2 := by
  rfl

@[simp, grind =]
theorem ofMaximin_constraint (C₀ : Set X) (U : Set I) (h : X → I → ℝ) (p : X × ℝ) (u : I) :
    (ofMaximin C₀ U h).constraint p u = p.2 - h p.1 u := by
  rfl

/-- Nonnegative epigraph semi-infinite program on `X × ℝ` for `max_{x ∈ C₀} inf_{u ∈ U} h x u`,
restricting the epigraph variable `t` to `Set.Ici (0 : ℝ)` while retaining objective `-t` and
constraints `t - h x u ≤ 0`. -/
def ofMaximinNonneg (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    SemiInfiniteProgram (X × ℝ) I where
  baseSet := C₀ ×ˢ Set.Ici (0 : ℝ)
  indexSet := U
  obj p := -p.2
  constraint p u := p.2 - h p.1 u

/-- Definitional unfolding of `SemiInfiniteProgram.ofMaximinNonneg`. -/
theorem ofMaximinNonneg_def (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    ofMaximinNonneg C₀ U h =
      { baseSet := C₀ ×ˢ Set.Ici (0 : ℝ)
        indexSet := U
        obj := fun p ↦ -p.2
        constraint := fun p u ↦ p.2 - h p.1 u } := by
  rfl

@[simp, grind =]
theorem ofMaximinNonneg_baseSet (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    (ofMaximinNonneg C₀ U h).baseSet = C₀ ×ˢ Set.Ici (0 : ℝ) := by
  rfl

@[simp, grind =]
theorem ofMaximinNonneg_indexSet (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    (ofMaximinNonneg C₀ U h).indexSet = U := by
  rfl

@[simp, grind =]
theorem ofMaximinNonneg_obj (C₀ : Set X) (U : Set I) (h : X → I → ℝ) :
    (ofMaximinNonneg C₀ U h).obj = fun p : X × ℝ ↦ -p.2 := by
  rfl

@[simp, grind =]
theorem ofMaximinNonneg_constraint (C₀ : Set X) (U : Set I) (h : X → I → ℝ) (p : X × ℝ)
    (u : I) :
    (ofMaximinNonneg C₀ U h).constraint p u = p.2 - h p.1 u := by
  rfl

/-- Characterization of `S`-relaxed feasibility in `SemiInfiniteProgram.ofMaximin`. -/
theorem isFeasibleOn_ofMaximin_iff {C₀ : Set X} {U S : Set I} {h : X → I → ℝ}
    {x : X} {t : ℝ} :
    (ofMaximin C₀ U h).IsFeasibleOn S (x, t) ↔ x ∈ C₀ ∧ ∀ u ∈ S, t ≤ h x u := by
  simp only [isFeasibleOn_iff, mem_feasibleOn_iff, ofMaximin_baseSet, mem_prod, mem_univ,
    and_true, ofMaximin_constraint, sub_nonpos]

/-- Characterization of full feasibility in `SemiInfiniteProgram.ofMaximin`. -/
theorem isFeasible_ofMaximin_iff {C₀ : Set X} {U : Set I} {h : X → I → ℝ} {x : X} {t : ℝ} :
    (ofMaximin C₀ U h).IsFeasible (x, t) ↔ x ∈ C₀ ∧ ∀ u ∈ U, t ≤ h x u := by
  rw [isFeasible_def, feasibleSet_def, ofMaximin_indexSet, ← isFeasibleOn_def]
  exact isFeasibleOn_ofMaximin_iff

/-- Characterization of `S`-relaxed feasibility in `SemiInfiniteProgram.ofMaximinNonneg`. -/
theorem isFeasibleOn_ofMaximinNonneg_iff {C₀ : Set X} {U S : Set I} {h : X → I → ℝ}
    {x : X} {t : ℝ} :
    (ofMaximinNonneg C₀ U h).IsFeasibleOn S (x, t) ↔
      x ∈ C₀ ∧ 0 ≤ t ∧ ∀ u ∈ S, t ≤ h x u := by
  simp only [isFeasibleOn_iff, mem_feasibleOn_iff, ofMaximinNonneg_baseSet, mem_prod, mem_Ici,
    ofMaximinNonneg_constraint, sub_nonpos, and_assoc]

/-- Characterization of full feasibility in `SemiInfiniteProgram.ofMaximinNonneg`. -/
theorem isFeasible_ofMaximinNonneg_iff {C₀ : Set X} {U : Set I} {h : X → I → ℝ}
    {x : X} {t : ℝ} :
    (ofMaximinNonneg C₀ U h).IsFeasible (x, t) ↔ x ∈ C₀ ∧ 0 ≤ t ∧ ∀ u ∈ U, t ≤ h x u := by
  rw [isFeasible_def, feasibleSet_def, ofMaximinNonneg_indexSet, ← isFeasibleOn_def]
  exact isFeasibleOn_ofMaximinNonneg_iff

/-- Worst-case indices of `SemiInfiniteProgram.ofMaximin` coincide with lower-level minimizers
of `h x` over `U`. -/
theorem isWorstCaseIndex_ofMaximin_iff {C₀ : Set X} {U : Set I} {h : X → I → ℝ}
    {x : X} {t : ℝ} {u : I} :
    (ofMaximin C₀ U h).IsWorstCaseIndex (x, t) u ↔ u ∈ U ∧ IsMinOn (h x) U u := by
  simp only [isWorstCaseIndex_iff, ofMaximin_indexSet, isMaxOn_iff, isMinOn_iff,
    ofMaximin_constraint, sub_le_sub_iff_left]

/-- Worst-case indices of `SemiInfiniteProgram.ofMaximinNonneg` coincide with lower-level
minimizers of `h x` over `U`. -/
theorem isWorstCaseIndex_ofMaximinNonneg_iff {C₀ : Set X} {U : Set I} {h : X → I → ℝ}
    {x : X} {t : ℝ} {u : I} :
    (ofMaximinNonneg C₀ U h).IsWorstCaseIndex (x, t) u ↔ u ∈ U ∧ IsMinOn (h x) U u := by
  simp only [isWorstCaseIndex_iff, ofMaximinNonneg_indexSet, isMaxOn_iff, isMinOn_iff,
    ofMaximinNonneg_constraint, sub_le_sub_iff_left]

/-- Maximin epigraph equivalence for `S`-relaxed optimality in `SemiInfiniteProgram.ofMaximin`:
for nonempty `S` and `h` bounded below on `S` at every `x ∈ C₀`, `(xStar, tStar)` is `S`-optimal
if and only if `xStar ∈ C₀`, `tStar = sInf ((h xStar) '' S)`, and `xStar` maximizes
`x ↦ sInf ((h x) '' S)` over `C₀`. -/
theorem isOptimalOn_ofMaximin_iff {C₀ : Set X} {U S : Set I} {h : X → I → ℝ}
    (hS : S.Nonempty) (hbdd : ∀ x ∈ C₀, BddBelow ((h x) '' S)) (xStar : X) (tStar : ℝ) :
    (ofMaximin C₀ U h).IsOptimalOn S (xStar, tStar) ↔
      xStar ∈ C₀ ∧ tStar = sInf ((h xStar) '' S) ∧
        ∀ x ∈ C₀, sInf ((h x) '' S) ≤ sInf ((h xStar) '' S) := by
  rw [isOptimalOn_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hfeas' : (ofMaximin C₀ U h).IsFeasibleOn S (xStar, tStar) := isFeasibleOn_iff.2 hfeas
    obtain ⟨hxStar, htStar_le⟩ := isFeasibleOn_ofMaximin_iff.1 hfeas'
    have hle_inf : tStar ≤ sInf ((h xStar) '' S) :=
      le_csInf (hS.image (h xStar)) (forall_mem_image.2 htStar_le)
    have hfeas_inf : ∀ x ∈ C₀, (x, sInf ((h x) '' S)) ∈ (ofMaximin C₀ U h).feasibleOn S := by
      intro x hx
      refine isFeasibleOn_iff.1 (isFeasibleOn_ofMaximin_iff.2 ⟨hx, fun u hu ↦ ?_⟩)
      exact csInf_le (hbdd x hx) (mem_image_of_mem (h x) hu)
    have hinf_le : sInf ((h xStar) '' S) ≤ tStar := by
      have hle_obj := isMinOn_iff.1 hmin _ (hfeas_inf xStar hxStar)
      simp only [ofMaximin_obj] at hle_obj
      linarith
    have ht_eq : tStar = sInf ((h xStar) '' S) := le_antisymm hle_inf hinf_le
    refine ⟨hxStar, ht_eq, fun x hx ↦ ?_⟩
    have hle_obj := isMinOn_iff.1 hmin _ (hfeas_inf x hx)
    simp only [ofMaximin_obj] at hle_obj
    linarith
  · rintro ⟨hxStar, rfl, hmax⟩
    have hfeas_x : (xStar, sInf ((h xStar) '' S)) ∈ (ofMaximin C₀ U h).feasibleOn S :=
      isFeasibleOn_iff.1 (isFeasibleOn_ofMaximin_iff.2 ⟨hxStar, fun u hu ↦
        csInf_le (hbdd xStar hxStar) (mem_image_of_mem (h xStar) hu)⟩)
    refine ⟨hfeas_x, isMinOn_iff.2 fun ⟨x, t⟩ hxt ↦ ?_⟩
    have hxt' : (ofMaximin C₀ U h).IsFeasibleOn S (x, t) := isFeasibleOn_iff.2 hxt
    obtain ⟨hx, htx⟩ := isFeasibleOn_ofMaximin_iff.1 hxt'
    have ht_le : t ≤ sInf ((h x) '' S) := le_csInf (hS.image (h x)) (forall_mem_image.2 htx)
    simp only [ofMaximin_obj]
    linarith [hmax x hx]

/-- Maximin epigraph equivalence for full optimality in `SemiInfiniteProgram.ofMaximin`. -/
theorem isOptimal_ofMaximin_iff {C₀ : Set X} {U : Set I} {h : X → I → ℝ}
    (hU : U.Nonempty) (hbdd : ∀ x ∈ C₀, BddBelow ((h x) '' U)) (xStar : X) (tStar : ℝ) :
    (ofMaximin C₀ U h).IsOptimal (xStar, tStar) ↔
      xStar ∈ C₀ ∧ tStar = sInf ((h xStar) '' U) ∧
        ∀ x ∈ C₀, sInf ((h x) '' U) ≤ sInf ((h xStar) '' U) := by
  rw [isOptimal_def, ofMaximin_indexSet]
  exact isOptimalOn_ofMaximin_iff hU hbdd xStar tStar

/-- Nonnegative epigraph equivalence for `S`-relaxed optimality: when `0 ≤ h x u` on `C₀ ×ˢ S`,
restricting the epigraph variable to `Set.Ici (0 : ℝ)` does not alter `S`-optimality. -/
theorem isOptimalOn_ofMaximinNonneg_iff {C₀ : Set X} {U S : Set I} {h : X → I → ℝ}
    (hnonneg : ∀ x ∈ C₀, ∀ u ∈ S, 0 ≤ h x u) (p : X × ℝ) :
    (ofMaximinNonneg C₀ U h).IsOptimalOn S p ↔ (ofMaximin C₀ U h).IsOptimalOn S p := by
  rcases p with ⟨xStar, tStar⟩
  rw [isOptimalOn_iff, isOptimalOn_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hfeas' : (ofMaximinNonneg C₀ U h).IsFeasibleOn S (xStar, tStar) :=
      isFeasibleOn_iff.2 hfeas
    obtain ⟨hxStar, ht0, htle⟩ := isFeasibleOn_ofMaximinNonneg_iff.1 hfeas'
    refine ⟨isFeasibleOn_iff.1 (isFeasibleOn_ofMaximin_iff.2 ⟨hxStar, htle⟩),
      isMinOn_iff.2 fun ⟨x, t⟩ hxt ↦ ?_⟩
    have hxt' : (ofMaximin C₀ U h).IsFeasibleOn S (x, t) := isFeasibleOn_iff.2 hxt
    obtain ⟨hx, htx⟩ := isFeasibleOn_ofMaximin_iff.1 hxt'
    rcases le_total t 0 with ht_le | ht_ge
    · simp only [ofMaximin_obj]
      linarith
    · have hxt_nn : (x, t) ∈ (ofMaximinNonneg C₀ U h).feasibleOn S :=
        isFeasibleOn_iff.1 (isFeasibleOn_ofMaximinNonneg_iff.2 ⟨hx, ht_ge, htx⟩)
      exact isMinOn_iff.1 hmin _ hxt_nn
  · rintro ⟨hfeas, hmin⟩
    have hfeas' : (ofMaximin C₀ U h).IsFeasibleOn S (xStar, tStar) := isFeasibleOn_iff.2 hfeas
    obtain ⟨hxStar, htle⟩ := isFeasibleOn_ofMaximin_iff.1 hfeas'
    have h0_feas : (xStar, (0 : ℝ)) ∈ (ofMaximin C₀ U h).feasibleOn S :=
      isFeasibleOn_iff.1 (isFeasibleOn_ofMaximin_iff.2 ⟨hxStar, hnonneg xStar hxStar⟩)
    have ht0 : 0 ≤ tStar := by
      have hle := isMinOn_iff.1 hmin _ h0_feas
      simp only [ofMaximin_obj, neg_zero] at hle
      linarith
    refine ⟨isFeasibleOn_iff.1 (isFeasibleOn_ofMaximinNonneg_iff.2 ⟨hxStar, ht0, htle⟩),
      isMinOn_iff.2 fun ⟨x, t⟩ hxt ↦ ?_⟩
    have hxt' : (ofMaximinNonneg C₀ U h).IsFeasibleOn S (x, t) := isFeasibleOn_iff.2 hxt
    obtain ⟨hx, _, htx⟩ := isFeasibleOn_ofMaximinNonneg_iff.1 hxt'
    exact isMinOn_iff.1 hmin _ (isFeasibleOn_iff.1 (isFeasibleOn_ofMaximin_iff.2 ⟨hx, htx⟩))

/-- Nonnegative epigraph equivalence for full optimality when `0 ≤ h x u` on `C₀ ×ˢ U`. -/
theorem isOptimal_ofMaximinNonneg_iff {C₀ : Set X} {U : Set I} {h : X → I → ℝ}
    (hnonneg : ∀ x ∈ C₀, ∀ u ∈ U, 0 ≤ h x u) (p : X × ℝ) :
    (ofMaximinNonneg C₀ U h).IsOptimal p ↔ (ofMaximin C₀ U h).IsOptimal p := by
  rw [isOptimal_def, isOptimal_def, ofMaximinNonneg_indexSet, ofMaximin_indexSet]
  exact isOptimalOn_ofMaximinNonneg_iff hnonneg p

/-- Equivalence between `SemiInfiniteProgram.ofMaximin` and `SemiInfiniteProgram.ofMinimax` via
negating the epigraph variable `(x, t) ↦ (x, -t)`. -/
theorem isOptimalOn_ofMaximin_iff_ofMinimax {C₀ : Set X} {U S : Set I} {h : X → I → ℝ}
    (x : X) (t : ℝ) :
    (ofMaximin C₀ U h).IsOptimalOn S (x, t) ↔
      (ofMinimax C₀ U (fun y u ↦ -h y u) (fun _ _ ↦ 0)).IsOptimalOn S (x, -t) := by
  have hfeas_iff : ∀ y s,
      (y, s) ∈ (ofMaximin C₀ U h).feasibleOn S ↔
        (y, -s) ∈ (ofMinimax C₀ U (fun z u ↦ -h z u) (fun _ _ ↦ 0)).feasibleOn S := by
    intro y s
    have h1 := isFeasibleOn_ofMaximin_iff (C₀ := C₀) (U := U) (S := S) (h := h) (x := y) (t := s)
    have h2 := isFeasibleOn_ofMinimax_iff (C₀ := C₀) (U := U) (S := S)
      (J := fun z u ↦ -h z u) (g₀ := fun _ _ ↦ (0 : ℝ)) (x := y) (γ := -s)
    simp only [isFeasibleOn_iff] at h1 h2
    rw [h1, h2]
    refine and_congr_right fun _ ↦ ?_
    simp [neg_le_neg_iff]
  rw [isOptimalOn_iff, isOptimalOn_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨(hfeas_iff x t).1 hx, isMinOn_iff.2 fun ⟨y, γ⟩ hy ↦ ?_⟩
    have hy' : (y, -γ) ∈ (ofMaximin C₀ U h).feasibleOn S := by
      rw [hfeas_iff, neg_neg]
      exact hy
    simpa [ofMaximin_obj, ofMinimax_obj] using isMinOn_iff.1 hmin _ hy'
  · rintro ⟨hx, hmin⟩
    refine ⟨(hfeas_iff x t).2 hx, isMinOn_iff.2 fun ⟨y, s⟩ hy ↦ ?_⟩
    have hy' := (hfeas_iff y s).1 hy
    simpa [ofMaximin_obj, ofMinimax_obj] using isMinOn_iff.1 hmin _ hy'

/-- Compactness of the `S₀`-relaxed feasible set of `SemiInfiniteProgram.ofMaximinNonneg` when
`C₀` is compact and closed, `S₀` is nonempty, and `x ↦ h x u` is continuous on `C₀` for each
`u ∈ S₀`. -/
theorem isCompact_feasibleOn_ofMaximinNonneg [TopologicalSpace X] {C₀ : Set X} {U S₀ : Set I}
    {h : X → I → ℝ} (hC_comp : IsCompact C₀) (hC_closed : IsClosed C₀) (hS₀_ne : S₀.Nonempty)
    (hh : ∀ u ∈ S₀, ContinuousOn (fun x ↦ h x u) C₀) :
    IsCompact ((ofMaximinNonneg C₀ U h).feasibleOn S₀) := by
  rcases C₀.eq_empty_or_nonempty with rfl | hC_ne
  · have hemp : (ofMaximinNonneg (∅ : Set X) U h).feasibleOn S₀ = ∅ := by
      ext p
      simp [mem_feasibleOn_iff, ofMaximinNonneg_baseSet]
    rw [hemp]
    exact isCompact_empty
  · obtain ⟨u₀, hu₀⟩ := hS₀_ne
    obtain ⟨x₀, _, hx₀_max⟩ := hC_comp.exists_isMaxOn hC_ne (hh u₀ hu₀)
    have hclosed : IsClosed ((ofMaximinNonneg C₀ U h).feasibleOn S₀) := by
      refine (ofMaximinNonneg C₀ U h).isClosed_feasibleOn (hC_closed.prod isClosed_Ici)
        fun u hu ↦ ?_
      have hsub_cont : ContinuousOn (fun p : X × ℝ ↦ h p.1 u) (C₀ ×ˢ Set.Ici (0 : ℝ)) :=
        (hh u hu).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
      have hdiff : ContinuousOn (fun p : X × ℝ ↦ p.2 - h p.1 u) (C₀ ×ˢ Set.Ici (0 : ℝ)) :=
        continuous_snd.continuousOn.sub hsub_cont
      simpa [ofMaximinNonneg_constraint] using hdiff
    have hsub : (ofMaximinNonneg C₀ U h).feasibleOn S₀ ⊆ C₀ ×ˢ Set.Icc (0 : ℝ) (h x₀ u₀) := by
      rintro ⟨x, t⟩ hxt
      have hxt' : (ofMaximinNonneg C₀ U h).IsFeasibleOn S₀ (x, t) := isFeasibleOn_iff.2 hxt
      obtain ⟨hx, ht0, htle⟩ := isFeasibleOn_ofMaximinNonneg_iff.1 hxt'
      exact ⟨hx, ht0, (htle u₀ hu₀).trans (hx₀_max hx)⟩
    exact (hC_comp.prod isCompact_Icc).of_isClosed_subset hclosed hsub

end MaximinEpigraph

end SemiInfiniteProgram

/-! ### 4. Convergence and Non-Compactness Witnesses -/

section Witnesses

/-- Nontrivial infinite Blankenship–Falk local-reduction witness on `ℝ`: minimizing `-x` over
`[0, 1]` subject to `x * y - y ^ 2 ≤ 0` for all `y ∈ [0, 1]` starting from `S 0 = {1}` yields
`S k = {(1 / 2) ^ j | j ≤ k}`, `x k = (1 / 2) ^ k`, and `u (k + 1) = (1 / 2) ^ (k + 1)`, with
`x k → 0` and global optimality of `0`. -/
private theorem blankenshipFalk_real_witness :
    let P : SemiInfiniteProgram ℝ ℝ :=
      { baseSet := Set.Icc (0 : ℝ) 1
        indexSet := Set.Icc (0 : ℝ) 1
        obj := fun x ↦ -x
        constraint := fun x y ↦ x * y - y ^ 2 }
    let S : ℕ → Set ℝ := fun k ↦ {y | ∃ j ≤ k, y = (1 / 2 : ℝ) ^ j}
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let u : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    P.IsLocalReductionSeq S x u ∧ Tendsto x atTop (𝓝 0) ∧ P.IsOptimal 0 := by
  intro P S x u
  have hpow_pos : ∀ n : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ n := fun n ↦ by positivity
  have hpow_le_one : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 := fun n ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_anti : ∀ {i j : ℕ}, i ≤ j → (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ i := fun hij ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hS_sub : S 0 ⊆ P.indexSet := by
    rintro y ⟨j, _, rfl⟩
    exact ⟨(hpow_pos j).le, hpow_le_one j⟩
  have hx_opt : ∀ k, P.IsOptimalOn (S k) (x k) := by
    intro k
    refine P.isOptimalOn_iff.2
      ⟨P.mem_feasibleOn_iff.2 ⟨⟨(hpow_pos k).le, hpow_le_one k⟩, fun y hy ↦ ?_⟩, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hy
      have hle : x k ≤ (1 / 2 : ℝ) ^ j := hpow_anti hj
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := hpow_pos j
      change x k * (1 / 2 : ℝ) ^ j - ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 0
      nlinarith
    · intro z hz
      have hmem : (1 / 2 : ℝ) ^ k ∈ S k := ⟨k, le_rfl, rfl⟩
      have hgk : z * (1 / 2 : ℝ) ^ k - ((1 / 2 : ℝ) ^ k) ^ 2 ≤ 0 :=
        (P.mem_feasibleOn_iff.1 hz).2 _ hmem
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := hpow_pos k
      change -(x k) ≤ -z
      have hz_le : z ≤ (1 / 2 : ℝ) ^ k := by nlinarith
      simpa [x] using hz_le
  have hu_worst : ∀ k, P.IsWorstCaseIndex (x k) (u (k + 1)) := by
    intro k
    refine P.isWorstCaseIndex_iff.2
      ⟨⟨(hpow_pos (k + 1)).le, hpow_le_one (k + 1)⟩, isMaxOn_iff.2 fun y _ ↦ ?_⟩
    have hu_half : u (k + 1) = x k / 2 := by
      simp only [u, x, pow_succ]
      ring
    change x k * y - y ^ 2 ≤ x k * u (k + 1) - (u (k + 1)) ^ 2
    rw [hu_half]
    nlinarith [sq_nonneg (y - x k / 2)]
  have hS_step : ∀ k, S (k + 1) = S k ∪ {u (k + 1)} := by
    intro k
    ext y
    simp only [S, u, mem_ofPred_eq, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨j, Nat.lt_succ_iff.1 hlt, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
      · exact ⟨k + 1, le_rfl, rfl⟩
  have hseq_raw := SemiInfiniteProgram.IsLocalReductionSeq.of_union_singleton
    hS_sub hx_opt hu_worst hS_step
  have hseq : P.IsLocalReductionSeq S x u :=
    { S_mono := hseq_raw.S_mono
      S_subset := hseq_raw.S_subset
      x_opt := hseq_raw.x_opt
      u_worst := hu_worst
      u_mem_of_pos := fun k _ ↦ by rw [hS_step k]; exact mem_union_right _ (mem_singleton _) }
  have htend : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont_c : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet) :=
    ((continuous_fst.mul continuous_snd).sub (continuous_snd.pow 2)).continuousOn
  have hopt : P.IsOptimal 0 :=
    hseq.isOptimal_of_tendsto_subseq isClosed_Icc isCompact_Icc continuous_neg.continuousOn
      hcont_c strictMono_id htend
  exact ⟨hseq, htend, hopt⟩

/-- Non-compactness sharpness witness on `ℝ`: with `baseSet = Set.Ici (0 : ℝ)`,
`indexSet = Set.Icc (0 : ℝ) 1`, `obj = 0`, `constraint = 0`, `S k = {0}`, `x k = k`, and
`u k = 0`, every Blankenship–Falk hypothesis except compactness of `P.feasibleOn (S 0)` holds,
yet `P.feasibleOn (S 0) = Set.Ici 0` is non-compact and `x` has no cluster point in `ℝ`. -/
private theorem blankenshipFalk_noncompact_no_clusterPt_witness :
    let P : SemiInfiniteProgram ℝ ℝ :=
      { baseSet := Set.Ici (0 : ℝ)
        indexSet := Set.Icc (0 : ℝ) 1
        obj := fun _ ↦ 0
        constraint := fun _ _ ↦ 0 }
    let S : ℕ → Set ℝ := fun _ ↦ {0}
    let x : ℕ → ℝ := fun k ↦ (k : ℝ)
    let u : ℕ → ℝ := fun _ ↦ 0
    P.IsLocalReductionSeq S x u ∧
    IsClosed P.baseSet ∧ IsCompact P.indexSet ∧
    ¬ IsCompact (P.feasibleOn (S 0)) ∧
    ∀ xStar : ℝ, ¬ MapClusterPt xStar atTop x := by
  intro P S x u
  have hseq : P.IsLocalReductionSeq S x u :=
    { S_mono := fun _ _ _ ↦ Subset.rfl
      S_subset := fun _ ↦ singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩
      x_opt := fun k ↦ P.isOptimalOn_iff.2
        ⟨P.mem_feasibleOn_iff.2 ⟨Nat.cast_nonneg k, fun _ _ ↦ le_rfl⟩,
          isMinOn_iff.2 fun _ _ ↦ le_rfl⟩
      u_worst := fun _ ↦ P.isWorstCaseIndex_iff.2
        ⟨⟨le_rfl, zero_le_one⟩, isMaxOn_iff.2 fun _ _ ↦ le_rfl⟩
      u_mem_of_pos := fun _ hpos ↦ (lt_irrefl (0 : ℝ) hpos).elim }
  refine ⟨hseq, isClosed_Ici, isCompact_Icc, ?_, ?_⟩
  · have hfeas : P.feasibleOn (S 0) = Set.Ici (0 : ℝ) := by
      ext y
      simp [P, SemiInfiniteProgram.mem_feasibleOn_iff]
    rw [hfeas]
    intro hcomp
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    have hmem : max C 0 + 1 ∈ Set.Ici (0 : ℝ) := by
      change (0 : ℝ) ≤ max C 0 + 1
      linarith [le_max_right C (0 : ℝ)]
    have hdist : dist (max C 0 + 1) 0 ≤ C := hC hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [le_max_right C (0 : ℝ)])] at hdist
    linarith [le_max_left C (0 : ℝ)]
  · intro xStar hcl
    have hfreq : ∃ᶠ k in atTop, x k ∈ Metric.ball xStar 1 :=
      hcl.frequently (Metric.ball_mem_nhds xStar zero_lt_one)
    obtain ⟨N, hN⟩ := exists_nat_gt (|xStar| + 1)
    obtain ⟨k, hkN, hkball⟩ := (frequently_atTop.1 hfreq) N
    have hdist : |(k : ℝ) - xStar| < 1 := by
      simpa [x, Metric.mem_ball, Real.dist_eq] using hkball
    have hk_ge : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hkN
    have hlt := (abs_lt.1 hdist).2
    linarith [le_abs_self xStar]

end Witnesses

end PaperLib.Optimization
