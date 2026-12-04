/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.OversamplingCutoff

/-!
# Oversampling Exponential Decay and Basis Localization

Establishes the graph-form orthogonality of CEM basis functions against the auxiliary-orthogonal
velocity kernel `divOrthSubmodule`, the Caccioppoli ring decay estimate showing exponential decay
of global CEM basis functions outside `G.patchRect I₀ J₀ k` with contraction rate `decayFactor Λ`,
and the resulting coarse-block and global Schur-overlap basis localization bounds via
`localCemSumMap` and `oversamplingDecayFactor`. All declarations are proved under standard Lean
axioms.

## Main declarations

* `FiniteElement.MixedCEM.graphFormOn_cemBasisVel_eq_bFormOn`,
  `FiniteElement.MixedCEM.graphFormOn_globalCemBasisVel_sub_localCemBasisVel_eq_zero`,
  `FiniteElement.MixedCEM.decayFactor`: graph-form CEM orthogonality and contraction rate.
* `FiniteElement.MixedCEM.graphNormSqOn_outer_globalCemBasisVel_le`,
  `FiniteElement.MixedCEM.graphNormSqOn_globalCemBasisVel_sub_localCemBasisVel_le`:
  Caccioppoli exponential decay and local-vs-global basis localization error.
* `FiniteElement.MixedCEM.graphNormSqOn_coarseRect_globalCem_sub_localCem_le`,
  `FiniteElement.MixedCEM.localCemSumMap`, `FiniteElement.MixedCEM.oversamplingDecayFactor`,
  `FiniteElement.MixedCEM.graphNormOn_globalCemBasisVel_sub_localCemSumMap_le`:
  coarse-block localization, oversampled sum operator, geometric-series overlap factor tending to
  `0`, and global sum approximation error.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

/-! ### 1. Graph-Form CEM Orthogonality and Caccioppoli Exponential Decay -/

private lemma graphFormOn_eq_of_mem_patchBubble_left {G : NestedGrid2D} {S : FineSubRect G}
    {T : Finset (Fin G.fineN1 × Fin G.fineN2)} (hsub : S.cells ⊆ T)
    (κ w : P0Space G.fineN1 G.fineN2) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ patchBubbleSubmodule G S) (v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G T κ w u v = graphFormOn G S.cells κ w u v := by
  rw [graphFormOn_def, graphFormOn_def, ← Finset.sum_subset hsub (fun c _ hc ↦ by
    rw [divOp_eq_zero_of_not_mem_patchBubble hu hc, mul_zero, zero_mul])]
  congr 1; rw [darcyFormOn_def, darcyFormOn_def]
  exact (Finset.sum_subset hsub fun c _ hc ↦ by
    rw [cellFluxInner_eq_zero_of_not_mem_patchBubble_left hu v hc, mul_zero]).symm

private lemma graphFormOn_eq_of_mem_patchBubble_right {G : NestedGrid2D} {S : FineSubRect G}
    {T : Finset (Fin G.fineN1 × Fin G.fineN2)} (hsub : S.cells ⊆ T)
    (κ w : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2)
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S) :
    graphFormOn G T κ w u v = graphFormOn G S.cells κ w u v := by
  rw [graphFormOn_def, graphFormOn_def, ← Finset.sum_subset hsub (fun c _ hc ↦ by
    rw [divOp_eq_zero_of_not_mem_patchBubble hv hc, mul_zero])]
  congr 1; rw [darcyFormOn_def, darcyFormOn_def]
  exact (Finset.sum_subset hsub fun c _ hc ↦ by
    rw [cellFluxInner_symm G c.1 c.2 u v,
      cellFluxInner_eq_zero_of_not_mem_patchBubble_left hv u hc, mul_zero]).symm

/-- Graph-form variational identity for `cemBasisVel`: for any `v ∈ V_{h,0}(S) ∩ V_{h,0}^{orth}`,
`(ψ_S(p), v)_{graph,S} = b_S(v, p)`. -/
theorem graphFormOn_cemBasisVel_eq_bFormOn {G : NestedGrid2D} {S : FineSubRect G}
    (hS : IsCoarseAligned G S) {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (hw : ∀ i j, 0 < w i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) (p : P0Space G.fineN1 G.fineN2)
    {v : RT0Space G.fineN1 G.fineN2} (hvS : v ∈ patchBubbleSubmodule G S)
    (hvOrth : v ∈ divOrthSubmodule G κ w Jcount) :
    graphFormOn G S.cells κ w (cemBasisVel G S κ w Jcount p) v = bFormOn G S.cells v p := by
  have h1 := darcyFormOn_cemBasisVel_sub_bFormOn_eq_zero hS hκ hw hJ p hvS
  let q := cemBasisPress G S κ w Jcount p
  have hsub : S.cells ⊆ G.fullCells := fun c _ ↦ by simp
  have hproj0 : sProj G κ w Jcount (q - sProj G κ w Jcount q) = 0 := by
    rw [map_sub, sProj_idem hκ hw, sub_self]
  have hb0 := (mem_divOrthSubmodule_iff.1 hvOrth).2 (q - sProj G κ w Jcount q) hproj0
  rw [bFormOn_eq_of_mem_patchBubble hsub hvS, bFormOn_sub_right] at hb0
  have hd : darcyFormOn G S.cells κ (cemBasisVel G S κ w Jcount p) v =
      bFormOn G S.cells v (sProj G κ w Jcount q) := by linarith
  rw [graphFormOn_def, hd]
  simp only [bFormOn_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [divOp_cemBasisVel_eq hS hκ hw hJ p hc]
  have hwc := (hw c.1 c.2).ne'
  dsimp [q]; field_simp; ring

/-- Galerkin graph-form orthogonality between global and localized CEM basis functions:
for any `v ∈ V_{h,0}(K_{I₀,J₀,ℓ}) ∩ V_{h,0}^{orth}`,
`(ψ_Ω(p) - ψ_{I₀,J₀,ℓ}(p), v)_{graph,Ω} = 0`. -/
theorem graphFormOn_globalCemBasisVel_sub_localCemBasisVel_eq_zero {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (ℓ : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (p : P0Space G.fineN1 G.fineN2) {v : RT0Space G.fineN1 G.fineN2}
    (hvP : v ∈ patchBubbleSubmodule G (G.patchRect I₀ J₀ ℓ))
    (hvOrth : v ∈ divOrthSubmodule G κ w Jcount) :
    graphFormOn G G.fullCells κ w
      (globalCemBasisVel G κ w Jcount p - localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) v = 0 := by
  have hsub : (G.patchRect I₀ J₀ ℓ).cells ⊆ G.fullCells := fun c _ ↦ by simp
  have hvF : v ∈ patchBubbleSubmodule G G.fullRect :=
    mem_globalNoFlowSubmodule_iff_patchBubble.1
      (patchBubbleSubmodule_le_globalNoFlowSubmodule G _ hvP)
  have hg := graphFormOn_cemBasisVel_eq_bFormOn (isCoarseAligned_fullRect G) hκ hw hJ p hvF hvOrth
  have hl := graphFormOn_cemBasisVel_eq_bFormOn (isCoarseAligned_patchRect G I₀ J₀ ℓ) hκ hw hJ p
    hvP hvOrth
  rw [G.fullRect_cells] at hg
  have hsub_left : graphFormOn G G.fullCells κ w
        (globalCemBasisVel G κ w Jcount p - localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) v =
      graphFormOn G G.fullCells κ w (globalCemBasisVel G κ w Jcount p) v -
        graphFormOn G G.fullCells κ w (localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) v := by
    simp only [graphFormOn_def, darcyFormOn_sub_left, map_sub, Pi.sub_apply]
    have hsum : (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
          (RT0Space.divOp G (globalCemBasisVel G κ w Jcount p) c.1 c.2 -
            RT0Space.divOp G (localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) c.1 c.2) *
          RT0Space.divOp G v c.1 c.2) =
        (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
          RT0Space.divOp G (globalCemBasisVel G κ w Jcount p) c.1 c.2 *
          RT0Space.divOp G v c.1 c.2) -
        (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
          RT0Space.divOp G (localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) c.1 c.2 *
          RT0Space.divOp G v c.1 c.2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum]; ring
  rw [hsub_left]
  rw [globalCemBasisVel_def, localCemBasisVel_def]
  rw [hg, graphFormOn_eq_of_mem_patchBubble_right hsub _ _ _ hvP, hl,
    bFormOn_eq_of_mem_patchBubble hsub hvP, sub_self]

/-- Graph-form orthogonality of a global CEM basis function `ψ_Ω(p)` (`p ∈ Q_{ms}(K_{I₀,J₀})`)
against any `v ∈ V_{h,0}^{orth}` whose graph norm vanishes on `K_{I₀,J₀}`. -/
theorem graphFormOn_globalCemBasisVel_eq_zero_of_inner_zero {G : NestedGrid2D}
    {I₀ : Fin G.coarseN1} {J₀ : Fin G.coarseN2} {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {p : P0Space G.fineN1 G.fineN2} (hp : p ∈ localAuxSubmodule G I₀ J₀ κ w (Jcount I₀ J₀))
    {v : RT0Space G.fineN1 G.fineN2} (hvOrth : v ∈ divOrthSubmodule G κ w Jcount)
    (hv0 : graphNormSqOn G (G.patchRect I₀ J₀ 0).cells κ w v = 0) :
    graphFormOn G G.fullCells κ w (globalCemBasisVel G κ w Jcount p) v = 0 := by
  have hvF : v ∈ patchBubbleSubmodule G G.fullRect :=
    mem_globalNoFlowSubmodule_iff_patchBubble.1
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount hvOrth)
  have hg := graphFormOn_cemBasisVel_eq_bFormOn (isCoarseAligned_fullRect G) hκ hw hJ p hvF hvOrth
  rw [G.fullRect_cells] at hg
  rw [globalCemBasisVel_def, hg]
  have hp_rect : p ∈ rectPressureSubmodule G (G.coarseRect I₀ J₀) :=
    localAuxSubmodule_le_rectPressure G I₀ J₀ κ w (Jcount I₀ J₀) hp
  have hd_nn : 0 ≤ darcyNormSqOn G (G.patchRect I₀ J₀ 0).cells κ v := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G _ hκ v
  have hs_nn : 0 ≤ ∑ c ∈ (G.patchRect I₀ J₀ 0).cells,
      G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v c.1 c.2) ^ 2 :=
    Finset.sum_nonneg fun c _ ↦
      mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (inv_nonneg.2 (hw c.1 c.2).le))
        (sq_nonneg _)
  rw [graphNormSqOn_def] at hv0
  have hsum0 : ∑ c ∈ (G.patchRect I₀ J₀ 0).cells,
      G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v c.1 c.2) ^ 2 = 0 := by linarith
  have hcell0 : ∀ c ∈ (G.coarseRect I₀ J₀).cells, RT0Space.divOp G v c.1 c.2 = 0 := by
    intro c hc
    have hmem : c ∈ (G.patchRect I₀ J₀ 0).cells := by rwa [G.patchRect_zero]
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ ↦
      mul_nonneg (mul_nonneg (G.cellArea_pos d.1 d.2).le (inv_nonneg.2 (hw d.1 d.2).le))
        (sq_nonneg _))).1 hsum0 c hmem
    have hpos : 0 < G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ :=
      mul_pos (G.cellArea_pos c.1 c.2) (inv_pos.2 (hw c.1 c.2))
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hc0).resolve_left hpos.ne')
  rw [bFormOn_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c ∈ (G.coarseRect I₀ J₀).cells
  · rw [hcell0 c hc, mul_zero, zero_mul]
  · rw [mem_rectPressureSubmodule_iff.1 hp_rect c.1 c.2 hc, mul_zero]

/-- Caccioppoli contraction factor
$\theta(\Lambda) \coloneqq \frac{\sqrt{8 + 4\Lambda^{-1}}}{1 + \sqrt{8 + 4\Lambda^{-1}}}$. -/
def decayFactor (Λ : ℝ) : ℝ :=
  Real.sqrt (cutoffStabilityConst Λ) / (1 + Real.sqrt (cutoffStabilityConst Λ))

theorem decayFactor_def (Λ : ℝ) :
    decayFactor Λ =
      Real.sqrt (cutoffStabilityConst Λ) / (1 + Real.sqrt (cutoffStabilityConst Λ)) := by rfl

theorem decayFactor_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < decayFactor Λ := by
  have h1 : 1 ≤ cutoffStabilityConst Λ := one_le_cutoffStabilityConst hΛ
  have hs : 0 < Real.sqrt (cutoffStabilityConst Λ) := Real.sqrt_pos.2 (by linarith)
  rw [decayFactor_def]; exact div_pos hs (by linarith)

theorem decayFactor_nonneg (Λ : ℝ) : 0 ≤ decayFactor Λ := by
  rw [decayFactor_def]; exact div_nonneg (Real.sqrt_nonneg _) (by positivity)

theorem decayFactor_lt_one (Λ : ℝ) : decayFactor Λ < 1 := by
  rw [decayFactor_def, div_lt_one (by positivity)]
  linarith [Real.sqrt_nonneg (cutoffStabilityConst Λ)]

private lemma graphFormOn_union_disjoint (G : NestedGrid2D)
    {T₁ T₂ : Finset (Fin G.fineN1 × Fin G.fineN2)} (h : Disjoint T₁ T₂)
    (κ w : P0Space G.fineN1 G.fineN2) (u v : RT0Space G.fineN1 G.fineN2) :
    graphFormOn G (T₁ ∪ T₂) κ w u v =
      graphFormOn G T₁ κ w u v + graphFormOn G T₂ κ w u v := by
  classical
  simp only [graphFormOn_def, darcyFormOn_union_disjoint G h, Finset.sum_union h]; ring

private lemma graphFormOn_self_eq_normSq_outer {G : NestedGrid2D}
    {S : FineSubRect G} {T : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hdisj : Disjoint T S.cells) (κ w : P0Space G.fineN1 G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) (hv : v ∈ patchBubbleSubmodule G S) :
    graphFormOn G T κ w u (u - v) = graphNormSqOn G T κ w u := by
  rw [graphNormSqOn_eq_graphFormOn, graphFormOn_def, graphFormOn_def]
  have h1 : darcyFormOn G T κ u (u - v) = darcyFormOn G T κ u u := by
    rw [darcyFormOn_def, darcyFormOn_def]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [cellFluxInner_sub_right, cellFluxInner_symm G c.1 c.2 u v,
      cellFluxInner_eq_zero_of_not_mem_patchBubble_left hv u (Finset.disjoint_left.1 hdisj hc),
      sub_zero]
  have h2 : ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
        RT0Space.divOp G u c.1 c.2 * RT0Space.divOp G (u - v) c.1 c.2 =
      ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
        RT0Space.divOp G u c.1 c.2 * RT0Space.divOp G u c.1 c.2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [map_sub, Pi.sub_apply]
    rw [divOp_eq_zero_of_not_mem_patchBubble hv (Finset.disjoint_left.1 hdisj hc), sub_zero]
  rw [h1, h2]

private lemma graphNormSqOn_sub_eq_outer {G : NestedGrid2D}
    {S : FineSubRect G} {T : Finset (Fin G.fineN1 × Fin G.fineN2)}
    (hdisj : Disjoint T S.cells) (κ w : P0Space G.fineN1 G.fineN2)
    (u v : RT0Space G.fineN1 G.fineN2) (hv : v ∈ patchBubbleSubmodule G S) :
    graphNormSqOn G T κ w (u - v) = graphNormSqOn G T κ w u := by
  rw [graphNormSqOn_def, graphNormSqOn_def]
  have h1 : darcyNormSqOn G T κ (u - v) = darcyNormSqOn G T κ u := by
    rw [darcyNormSqOn_eq, darcyNormSqOn_eq, darcyFormOn_def, darcyFormOn_def]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcnot := Finset.disjoint_left.1 hdisj hc
    rw [cellFluxInner_sub_left, cellFluxInner_sub_right, cellFluxInner_sub_right,
      cellFluxInner_eq_zero_of_not_mem_patchBubble_left hv u hcnot,
      cellFluxInner_eq_zero_of_not_mem_patchBubble_left hv v hcnot,
      cellFluxInner_symm G c.1 c.2 u v,
      cellFluxInner_eq_zero_of_not_mem_patchBubble_left hv u hcnot]
    ring
  have h2 : ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G (u - v) c.1 c.2) ^ 2 =
      ∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G u c.1 c.2) ^ 2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [map_sub, Pi.sub_apply]
    rw [divOp_eq_zero_of_not_mem_patchBubble hv (Finset.disjoint_left.1 hdisj hc), sub_zero]
  rw [h1, h2]

private lemma graphNormSqOn_outer_diff_eq {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) :
    graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ k).cells) κ w u =
      graphNormSqOn G (patchRing G I₀ J₀ k) κ w u +
        graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u := by
  have hunion : G.fullCells \ (G.patchRect I₀ J₀ k).cells =
      patchRing G I₀ J₀ k ∪ (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) := by
    ext c
    have hc_full : c ∈ G.fullCells := by simp
    have hmono := G.patchRect_cells_mono (I := I₀) (J := J₀) (Nat.le_succ k)
    simp only [patchRing_def, Finset.mem_union, Finset.mem_sdiff, hc_full, true_and]
    constructor
    · intro hnot
      by_cases h1 : c ∈ (G.patchRect I₀ J₀ (k + 1)).cells
      · exact Or.inl ⟨h1, hnot⟩
      · exact Or.inr h1
    · rintro (⟨_, hnot⟩ | hnot)
      · exact hnot
      · exact fun h0 ↦ hnot (hmono h0)
  have hdisj :
      Disjoint (patchRing G I₀ J₀ k) (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) := by
    rw [patchRing_def, Finset.disjoint_left]
    intro c hc1 hc2
    exact (Finset.mem_sdiff.1 hc2).2 (Finset.mem_sdiff.1 hc1).1
  rw [hunion, graphNormSqOn_union_disjoint G hdisj]

/-- Single-layer Caccioppoli energy decay step for `u = globalCemBasisVel p`
(`p ∈ localAuxSubmodule`). -/
theorem graphNormSqOn_outer_step_le {G : NestedGrid2D} {I₀ : Fin G.coarseN1}
    {J₀ : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ localAuxSubmodule G I₀ J₀ κ (auxWeight G κ) (Jcount I₀ J₀)) (k : ℕ) :
    let w := auxWeight G κ
    let u := globalCemBasisVel G κ w Jcount p
    graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u ≤
      decayFactor (spectralGap G κ w Jcount) *
        graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ k).cells) κ w u := by
  intro w u
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  have hp_glob : p ∈ auxPressureSubmodule G κ w Jcount :=
    localAuxSubmodule_le_auxPressureSubmodule G I₀ J₀ κ w Jcount hp
  have hu_orth : u ∈ divOrthSubmodule G κ w Jcount :=
    globalCemSubmodule_le_divOrthSubmodule hκ hw hJ (by
      rw [globalCemSubmodule_def]; exact ⟨p, hp_glob, rfl⟩)
  let ucut := constrainedPatchCutoff G I₀ J₀ k κ w Jcount u
  let r := u - ucut
  have hcut_orth : ucut ∈ divOrthSubmodule G κ w Jcount :=
    constrainedPatchCutoff_mem_divOrthSubmodule I₀ J₀ k hκ hw hJ
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount hu_orth)
  have hcut_pb : ucut ∈ patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1)) :=
    constrainedPatchCutoff_mem_patchBubble I₀ J₀ k hκ hw hJ hu_orth
  have hr_orth : r ∈ divOrthSubmodule G κ w Jcount :=
    (divOrthSubmodule G κ w Jcount).sub_mem hu_orth hcut_orth
  have hr_inner : graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w r = 0 :=
    graphNormSqOn_inner_sub_constrainedPatchCutoff_eq_zero I₀ J₀ k hκ hw hJ hu_orth
  have hr_0 : graphNormSqOn G (G.patchRect I₀ J₀ 0).cells κ w r = 0 :=
    le_antisymm (hr_inner ▸ graphNormSqOn_mono G (G.patchRect_cells_mono (Nat.zero_le k)) hκ hw0 r)
      (graphNormSqOn_nonneg G _ hκ hw0 r)
  have hfull_zero : graphFormOn G G.fullCells κ w u r = 0 :=
    graphFormOn_globalCemBasisVel_eq_zero_of_inner_zero hκ hw hJ hp hr_orth hr_0
  have hsplit : G.fullCells = (G.patchRect I₀ J₀ (k + 1)).cells ∪
      (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) := by
    rw [G.fullCells_eq_univ, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hdisj_po : Disjoint (G.patchRect I₀ J₀ (k + 1)).cells
      (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) := disjoint_sdiff_self_right
  have hinner_form0 : graphFormOn G (G.patchRect I₀ J₀ k).cells κ w u r = 0 := by
    have hcs := abs_graphFormOn_le_mul_graphNormOn G (G.patchRect I₀ J₀ k).cells hκ hw0 u r
    simp only [graphNormOn_def, hr_inner, Real.sqrt_zero, mul_zero] at hcs
    exact abs_nonpos_iff.1 hcs
  have hring_eq : graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u =
      -graphFormOn G (patchRing G I₀ J₀ k) κ w u r := by
    rw [hsplit, graphFormOn_union_disjoint G hdisj_po] at hfull_zero
    nth_rw 1 [← inner_union_patchRing] at hfull_zero
    rw [graphFormOn_union_disjoint G (patchRing_disjoint_inner G I₀ J₀ k),
      hinner_form0, zero_add, graphFormOn_self_eq_normSq_outer disjoint_sdiff_self_left κ w u ucut
        hcut_pb] at hfull_zero
    linarith
  have hcs_ring : graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u ≤
      graphNormOn G (patchRing G I₀ J₀ k) κ w u * graphNormOn G (patchRing G I₀ J₀ k) κ w r := by
    rw [hring_eq]
    exact (neg_le_abs _).trans (abs_graphFormOn_le_mul_graphNormOn G _ hκ hw0 u r)
  have hr_ring := graphNormSqOn_patchRing_sub_constrainedPatchCutoff_le I₀ J₀ k hκ hJ hu_orth
  have hr_norm : graphNormOn G (patchRing G I₀ J₀ k) κ w r ≤
      Real.sqrt (cutoffStabilityConst (spectralGap G κ w Jcount)) *
        graphNormOn G (patchRing G I₀ J₀ k) κ w u := by
    rw [graphNormOn_def, graphNormOn_def, ← Real.sqrt_mul
      (le_trans zero_le_one (one_le_cutoffStabilityConst (spectralGap_pos hκ hw hJ).le))]
    exact Real.sqrt_le_sqrt hr_ring
  have hE1_le : graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u ≤
      Real.sqrt (cutoffStabilityConst (spectralGap G κ w Jcount)) *
        graphNormSqOn G (patchRing G I₀ J₀ k) κ w u := by
    calc graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u
        ≤ graphNormOn G (patchRing G I₀ J₀ k) κ w u *
            graphNormOn G (patchRing G I₀ J₀ k) κ w r := hcs_ring
      _ ≤ graphNormOn G (patchRing G I₀ J₀ k) κ w u *
            (Real.sqrt (cutoffStabilityConst (spectralGap G κ w Jcount)) *
              graphNormOn G (patchRing G I₀ J₀ k) κ w u) :=
          mul_le_mul_of_nonneg_left hr_norm (graphNormOn_nonneg _ _ _ _ _)
      _ = Real.sqrt (cutoffStabilityConst (spectralGap G κ w Jcount)) *
            graphNormSqOn G (patchRing G I₀ J₀ k) κ w u := by
          rw [← mul_assoc, mul_comm (graphNormOn _ _ _ _ _), mul_assoc, ← sq,
            sq_graphNormOn _ _ hκ hw0]
  rw [graphNormSqOn_outer_diff_eq I₀ J₀ k κ w u]
  set C := Real.sqrt (cutoffStabilityConst (spectralGap G κ w Jcount))
  set E0 := graphNormSqOn G (patchRing G I₀ J₀ k) κ w u
  set E1 := graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  rw [decayFactor_def]
  have h1C : 0 < 1 + C := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1C]
  linarith

/-- Exponential exterior decay of global CEM basis functions: for any `k : ℕ` and
`p ∈ Q_{ms}(K_{I₀,J₀})`,
`‖ψ_Ω(p) - ...‖` / `‖ψ_Ω(p)‖_{graph, Ω \ K_{I₀,J₀,k}}^2 ≤ θ(Λ)^k ‖p‖_s^2`. -/
theorem graphNormSqOn_outer_globalCemBasisVel_le {G : NestedGrid2D} {I₀ : Fin G.coarseN1}
    {J₀ : Fin G.coarseN2} {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ localAuxSubmodule G I₀ J₀ κ (auxWeight G κ) (Jcount I₀ J₀)) (k : ℕ) :
    let w := auxWeight G κ
    let u := globalCemBasisVel G κ w Jcount p
    graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ k).cells) κ w u ≤
      decayFactor (spectralGap G κ w Jcount) ^ k * sFormOn G w G.fullCells p p := by
  intro w u
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    have hmono := graphNormSqOn_mono G (Finset.sdiff_subset (s := G.fullCells)
      (t := (G.patchRect I₀ J₀ 0).cells)) hκ hw0 u
    have hglob := graphNormSqOn_cemBasisVel_le (isCoarseAligned_fullRect G) hκ hw hJ
      (localAuxSubmodule_le_auxPressureSubmodule G I₀ J₀ κ w Jcount hp)
    rw [G.fullRect_cells, ← globalCemBasisVel_def] at hglob
    exact hmono.trans hglob
  | succ m ih =>
    have hstep := graphNormSqOn_outer_step_le hκ hJ hp m
    rw [pow_succ, mul_comm _ (decayFactor _), mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (decayFactor_nonneg _))

private lemma graphNormSqOn_sub_of_orth {G : NestedGrid2D}
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ w : P0Space G.fineN1 G.fineN2)
    {a b : RT0Space G.fineN1 G.fineN2} (horth : graphFormOn G T κ w a b = 0) :
    graphNormSqOn G T κ w (a - b) = graphNormSqOn G T κ w a + graphNormSqOn G T κ w b := by
  rw [graphNormSqOn_eq_graphFormOn, graphNormSqOn_eq_graphFormOn, graphNormSqOn_eq_graphFormOn]
  simp only [graphFormOn_def, darcyFormOn_sub_left, darcyFormOn_sub_right,
    darcyFormOn_symm G T κ b a, map_sub, Pi.sub_apply] at horth ⊢
  have hs : (∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
      (RT0Space.divOp G a c.1 c.2 - RT0Space.divOp G b c.1 c.2) *
      (RT0Space.divOp G a c.1 c.2 - RT0Space.divOp G b c.1 c.2)) =
    (∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
      RT0Space.divOp G a c.1 c.2 * RT0Space.divOp G a c.1 c.2) +
    (∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
      RT0Space.divOp G b c.1 c.2 * RT0Space.divOp G b c.1 c.2) -
    2 * (∑ c ∈ T, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
      RT0Space.divOp G a c.1 c.2 * RT0Space.divOp G b c.1 c.2) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  linarith

/-- Single-block CEM basis localization error: for `1 ≤ ℓ` and `p ∈ Q_{ms}(K_{I₀,J₀})`,
`‖ψ_Ω(p) - ψ_{I₀,J₀,ℓ}(p)‖_{graph,Ω}^2 ≤ (8 + 4Λ⁻¹) θ(Λ)^{ℓ - 1} ‖p‖_s^2`. -/
theorem graphNormSqOn_globalCemBasisVel_sub_localCemBasisVel_le {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ localAuxSubmodule G I₀ J₀ κ (auxWeight G κ) (Jcount I₀ J₀)) :
    let w := auxWeight G κ
    graphNormSqOn G G.fullCells κ w
        (globalCemBasisVel G κ w Jcount p - localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) ≤
      cutoffStabilityConst (spectralGap G κ w Jcount) *
        decayFactor (spectralGap G κ w Jcount) ^ (ℓ - 1) * sFormOn G w G.fullCells p p := by
  intro w
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  have hp_glob : p ∈ auxPressureSubmodule G κ w Jcount :=
    localAuxSubmodule_le_auxPressureSubmodule G I₀ J₀ κ w Jcount hp
  let u := globalCemBasisVel G κ w Jcount p
  let uℓ := localCemBasisVel G I₀ J₀ ℓ κ w Jcount p
  have hu_orth : u ∈ divOrthSubmodule G κ w Jcount :=
    globalCemSubmodule_le_divOrthSubmodule hκ hw hJ (by
      rw [globalCemSubmodule_def]; exact ⟨p, hp_glob, rfl⟩)
  have huℓ_pb : uℓ ∈ patchBubbleSubmodule G (G.patchRect I₀ J₀ ℓ) := by
    dsimp only [uℓ]; rw [localCemBasisVel_def]
    exact cemBasisVel_mem_patchBubble G (G.patchRect I₀ J₀ ℓ) κ w Jcount p
  have huℓ_orth : uℓ ∈ divOrthSubmodule G κ w Jcount := by
    dsimp only [uℓ]; rw [localCemBasisVel_def]
    exact cemBasisVel_mem_divOrthSubmodule (isCoarseAligned_patchRect G I₀ J₀ ℓ) hκ hw hJ hp_glob
  let k := ℓ - 1
  have hk1 : k + 1 = ℓ := Nat.sub_add_cancel hℓ
  let v := constrainedPatchCutoff G I₀ J₀ k κ w Jcount u
  have hv_pb : v ∈ patchBubbleSubmodule G (G.patchRect I₀ J₀ ℓ) := by
    rw [← hk1]; exact constrainedPatchCutoff_mem_patchBubble I₀ J₀ k hκ hw hJ hu_orth
  have hv_orth : v ∈ divOrthSubmodule G κ w Jcount :=
    constrainedPatchCutoff_mem_divOrthSubmodule I₀ J₀ k hκ hw hJ
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount hu_orth)
  have horth := graphFormOn_globalCemBasisVel_sub_localCemBasisVel_eq_zero I₀ J₀ ℓ hκ hw hJ p
    ((patchBubbleSubmodule G (G.patchRect I₀ J₀ ℓ)).sub_mem hv_pb huℓ_pb)
    ((divOrthSubmodule G κ w Jcount).sub_mem hv_orth huℓ_orth)
  have hpyth : graphNormSqOn G G.fullCells κ w (u - v) =
      graphNormSqOn G G.fullCells κ w (u - uℓ) +
        graphNormSqOn G G.fullCells κ w (v - uℓ) := by
    rw [show u - v = (u - uℓ) - (v - uℓ) by abel]
    exact graphNormSqOn_sub_of_orth G.fullCells κ w horth
  have hcea :
      graphNormSqOn G G.fullCells κ w (u - uℓ) ≤ graphNormSqOn G G.fullCells κ w (u - v) := by
    linarith [graphNormSqOn_nonneg G G.fullCells hκ hw0 (v - uℓ)]
  have hfull_split : G.fullCells = (G.patchRect I₀ J₀ k).cells ∪
      (G.fullCells \ (G.patchRect I₀ J₀ k).cells) := by
    rw [G.fullCells_eq_univ, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hinner0 : graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w (u - v) = 0 :=
    graphNormSqOn_inner_sub_constrainedPatchCutoff_eq_zero I₀ J₀ k hκ hw hJ hu_orth
  have hring_le := graphNormSqOn_patchRing_sub_constrainedPatchCutoff_le I₀ J₀ k hκ hJ hu_orth
  have houter_eq : graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w (u - v) =
      graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u := by
    have hv_k1 : v ∈ patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1)) := by rwa [hk1]
    exact graphNormSqOn_sub_eq_outer disjoint_sdiff_self_left κ w u v hv_k1
  have h1C := one_le_cutoffStabilityConst (spectralGap_pos hκ hw hJ).le
  have houter_le : graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u ≤
      cutoffStabilityConst (spectralGap G κ w Jcount) *
        graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) κ w u := by
    nlinarith [graphNormSqOn_nonneg G (G.fullCells \ (G.patchRect I₀ J₀ (k + 1)).cells) hκ hw0 u]
  have hcut_le : graphNormSqOn G G.fullCells κ w (u - v) ≤
      cutoffStabilityConst (spectralGap G κ w Jcount) *
        graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ k).cells) κ w u := by
    conv_lhs =>
      rw [hfull_split, graphNormSqOn_union_disjoint G disjoint_sdiff_self_right, hinner0, zero_add,
        graphNormSqOn_outer_diff_eq I₀ J₀ k κ w (u - v), houter_eq]
    conv_rhs => rw [graphNormSqOn_outer_diff_eq I₀ J₀ k κ w u]
    linarith
  have hdec : graphNormSqOn G (G.fullCells \ (G.patchRect I₀ J₀ k).cells) κ w u ≤
      decayFactor (spectralGap G κ w Jcount) ^ (ℓ - 1) * sFormOn G w G.fullCells p p := by
    simpa only [w, u, k] using graphNormSqOn_outer_globalCemBasisVel_le hκ hJ hp k
  exact hcea.trans (hcut_le.trans ((mul_le_mul_of_nonneg_left hdec
    (zero_le_one.trans h1C)).trans_eq (by ring)))

/-! ### 2. Basis Localization, Oversampled Sum Operator, and Schur Overlap Bound -/

/-- Coarse-block CEM basis localization error: for `1 ≤ ℓ` and `p ∈ Q_{ms}(K_{I₀,J₀})`,
`‖ψ_Ω(p) - ψ_{I₀,J₀,ℓ}(p)‖_{graph,K_{I₀,J₀}}^2 ≤ (8 + 4Λ⁻¹) θ(Λ)^{ℓ - 1} ‖p‖_s^2`. -/
theorem graphNormSqOn_coarseRect_globalCem_sub_localCem_le {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ localAuxSubmodule G I₀ J₀ κ (auxWeight G κ) (Jcount I₀ J₀)) :
    let w := auxWeight G κ
    graphNormSqOn G (G.coarseRect I₀ J₀).cells κ w
        (globalCemBasisVel G κ w Jcount p - localCemBasisVel G I₀ J₀ ℓ κ w Jcount p) ≤
      cutoffStabilityConst (spectralGap G κ w Jcount) *
        decayFactor (spectralGap G κ w Jcount) ^ (ℓ - 1) * sFormOn G w G.fullCells p p := by
  have hsub : (G.coarseRect I₀ J₀).cells ⊆ G.fullCells := fun _ _ ↦ by simp
  have hm := graphNormSqOn_mono G hsub hκ (fun i j ↦ (auxWeight_pos G hκ i j).le)
    (globalCemBasisVel G κ (auxWeight G κ) Jcount p -
      localCemBasisVel G I₀ J₀ ℓ κ (auxWeight G κ) Jcount p)
  exact hm.trans (graphNormSqOn_globalCemBasisVel_sub_localCemBasisVel_le I₀ J₀ hℓ hκ hJ hp)

/-- Global sum operator mapping `p : Q_h` to the sum of oversampled CEM basis velocities
$\sum_{I,J} \psi_{I,J,\ell}(\pi_{s,I,J} p) \in V_{\mathrm{ms}}$. -/
def localCemSumMap (G : NestedGrid2D) (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    P0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 :=
  ∑ x : Fin G.coarseN1 × Fin G.coarseN2,
    (localCemBasisVel G x.1 x.2 ℓ κ w Jcount).comp (localSProj G x.1 x.2 κ w (Jcount x.1 x.2))

@[simp, grind =] lemma localCemSumMap_apply (G : NestedGrid2D) (ℓ : ℕ)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (p : P0Space G.fineN1 G.fineN2) :
    localCemSumMap G ℓ κ w Jcount p =
      ∑ x : Fin G.coarseN1 × Fin G.coarseN2,
        localCemBasisVel G x.1 x.2 ℓ κ w Jcount
          (localSProj G x.1 x.2 κ w (Jcount x.1 x.2) p) := by
  simp [localCemSumMap, LinearMap.sum_apply]

/-- The image of `localCemSumMap` lies in `oversampledCemSubmodule G ℓ κ w Jcount`. -/
theorem localCemSumMap_mem_oversampledCemSubmodule (G : NestedGrid2D) (ℓ : ℕ)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (p : P0Space G.fineN1 G.fineN2) :
    localCemSumMap G ℓ κ w Jcount p ∈ oversampledCemSubmodule G ℓ κ w Jcount := by
  rw [localCemSumMap_apply, oversampledCemSubmodule_def]
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.mem_iSup_of_mem x ?_
  exact ⟨localSProj G x.1 x.2 κ w (Jcount x.1 x.2) p,
    localSProj_mem_localAuxSubmodule G x.1 x.2 κ w (Jcount x.1 x.2) p, rfl⟩

/-- Schur overlap exponential decay factor
$\sqrt{N_{c,1} N_{c,2} (8 + 4\Lambda^{-1})\,\theta(\Lambda)^{\ell - 1}}$ controlling global vs.
oversampled basis approximation. -/
def oversamplingDecayFactor (G : NestedGrid2D) (Λ : ℝ) (ℓ : ℕ) : ℝ :=
  Real.sqrt (↑(G.coarseN1 * G.coarseN2) * cutoffStabilityConst Λ * decayFactor Λ ^ (ℓ - 1))

lemma oversamplingDecayFactor_def (G : NestedGrid2D) (Λ : ℝ) (ℓ : ℕ) :
    oversamplingDecayFactor G Λ ℓ =
      Real.sqrt
        (↑(G.coarseN1 * G.coarseN2) * cutoffStabilityConst Λ * decayFactor Λ ^ (ℓ - 1)) := by rfl

lemma oversamplingDecayFactor_nonneg (G : NestedGrid2D) (Λ : ℝ) (ℓ : ℕ) :
    0 ≤ oversamplingDecayFactor G Λ ℓ :=
  Real.sqrt_nonneg _

/-- Monotonicity: increasing the oversampling layer count `ℓ₁ ≤ ℓ₂` decreases
`oversamplingDecayFactor`. -/
theorem oversamplingDecayFactor_anti (G : NestedGrid2D) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ ≤ ℓ₂) :
    oversamplingDecayFactor G Λ ℓ₂ ≤ oversamplingDecayFactor G Λ ℓ₁ := by
  rw [oversamplingDecayFactor_def, oversamplingDecayFactor_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (one_le_cutoffStabilityConst hΛ))))
  exact pow_le_pow_of_le_one (decayFactor_nonneg Λ) (decayFactor_lt_one Λ).le
    (Nat.sub_le_sub_right h12 1)

/-- For any `Λ : ℝ`, `oversamplingDecayFactor G Λ ℓ → 0` as `ℓ → ∞`. -/
theorem tendsto_oversamplingDecayFactor_atTop (G : NestedGrid2D) (Λ : ℝ) :
    Filter.Tendsto (oversamplingDecayFactor G Λ) Filter.atTop (nhds 0) := by
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ decayFactor Λ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (decayFactor_nonneg Λ) (decayFactor_lt_one Λ)
  have hsub : Filter.Tendsto (fun ℓ : ℕ ↦ ℓ - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun N ↦ ⟨N + 1, fun m hm ↦ by omega⟩
  have hpow : Filter.Tendsto (fun ℓ : ℕ ↦ decayFactor Λ ^ (ℓ - 1)) Filter.atTop (nhds 0) :=
    hpow0.comp hsub
  have hmul : Filter.Tendsto
      (fun ℓ : ℕ ↦
        ↑(G.coarseN1 * G.coarseN2) * cutoffStabilityConst Λ * decayFactor Λ ^ (ℓ - 1))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul (↑(G.coarseN1 * G.coarseN2) * cutoffStabilityConst Λ)
  have hfun : oversamplingDecayFactor G Λ = fun ℓ ↦
      Real.sqrt
        (↑(G.coarseN1 * G.coarseN2) * cutoffStabilityConst Λ * decayFactor Λ ^ (ℓ - 1)) :=
    funext fun ℓ ↦ oversamplingDecayFactor_def G Λ ℓ
  rw [hfun]
  have hres := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
  rw [Real.sqrt_zero] at hres
  exact hres

private lemma graphNormOn_sum_le {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 ≤ w i j) (s : Finset ι)
    (f : ι → RT0Space G.fineN1 G.fineN2) :
    graphNormOn G T κ w (∑ x ∈ s, f x) ≤ ∑ x ∈ s, graphNormOn G T κ w (f x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, graphNormOn_def, graphNormSqOn_def, darcyNormSqOn_eq,
      darcyFormOn_zero_left]
    simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (graphNormOn_add_le G T hκ hw (f a) (∑ x ∈ s, f x)).trans (add_le_add le_rfl ih)

private lemma sFormOn_sum_left {ι : Type*} (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (s : Finset ι)
    (f : ι → P0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w T (∑ x ∈ s, f x) q = ∑ x ∈ s, sFormOn G w T (f x) q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, sFormOn_add_left, ih, Finset.sum_insert has]

private lemma sFormOn_sum_right {ι : Type*} (G : NestedGrid2D) (w : P0Space G.fineN1 G.fineN2)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (p : P0Space G.fineN1 G.fineN2) (s : Finset ι)
    (f : ι → P0Space G.fineN1 G.fineN2) :
    sFormOn G w T p (∑ x ∈ s, f x) = ∑ x ∈ s, sFormOn G w T p (f x) := by
  simp_rw [sFormOn_symm G w T p, sFormOn_sum_left]

private lemma sFormOn_eq_zero_of_coarse_disjoint {G : NestedGrid2D}
    {x y : Fin G.coarseN1 × Fin G.coarseN2} (hne : x ≠ y) (w : P0Space G.fineN1 G.fineN2)
    {p q : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ rectPressureSubmodule G (G.coarseRect x.1 x.2))
    (hq : q ∈ rectPressureSubmodule G (G.coarseRect y.1 y.2)) :
    sFormOn G w G.fullCells p q = 0 := by
  rw [sFormOn_def]; refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c ∈ (G.coarseRect x.1 x.2).cells
  · have hcnot := Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne) hc
    rw [(mem_rectPressureSubmodule_iff.1 hq) c.1 c.2 hcnot, mul_zero]
  · rw [(mem_rectPressureSubmodule_iff.1 hp) c.1 c.2 hc, mul_zero, zero_mul]

private lemma sFormOn_sum_coarse_orth {G : NestedGrid2D} (w : P0Space G.fineN1 G.fineN2)
    (f : Fin G.coarseN1 × Fin G.coarseN2 → P0Space G.fineN1 G.fineN2)
    (hf : ∀ x, f x ∈ rectPressureSubmodule G (G.coarseRect x.1 x.2)) :
    sFormOn G w G.fullCells (∑ x, f x) (∑ x, f x) =
      ∑ x, sFormOn G w G.fullCells (f x) (f x) := by
  rw [sFormOn_sum_left]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sFormOn_sum_right]
  refine Finset.sum_eq_single x (fun y _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  exact sFormOn_eq_zero_of_coarse_disjoint hne.symm w (hf x) (hf y)

/-- Global CEM vs. localized sum graph-norm approximation bound for `p ∈ Q_{ms}`:
`‖ψ_Ω(p) - localCemSumMap ℓ p‖_{graph,Ω} ≤ oversamplingDecayFactor G Λ ℓ * ‖p‖_s`. -/
theorem graphNormOn_globalCemBasisVel_sub_localCemSumMap_le {G : NestedGrid2D} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {p : P0Space G.fineN1 G.fineN2}
    (hp : p ∈ auxPressureSubmodule G κ (auxWeight G κ) Jcount) :
    let w := auxWeight G κ
    graphNormOn G G.fullCells κ w
        (globalCemBasisVel G κ w Jcount p - localCemSumMap G ℓ κ w Jcount p) ≤
      oversamplingDecayFactor G (spectralGap G κ w Jcount) ℓ * sNormOn G w G.fullCells p := by
  intro w
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  let px (x : Fin G.coarseN1 × Fin G.coarseN2) : P0Space G.fineN1 G.fineN2 :=
    localSProj G x.1 x.2 κ w (Jcount x.1 x.2) p
  have hp_sum : p = ∑ x : Fin G.coarseN1 × Fin G.coarseN2, px x := by
    rw [← sProj_eq_sum_localSProj, sProj_eq_self_of_mem hκ hw hp]
  have hdiff_eq : globalCemBasisVel G κ w Jcount p - localCemSumMap G ℓ κ w Jcount p =
      ∑ x : Fin G.coarseN1 × Fin G.coarseN2,
        (globalCemBasisVel G κ w Jcount (px x) -
          localCemBasisVel G x.1 x.2 ℓ κ w Jcount (px x)) := by
    conv_lhs => arg 1; rw [hp_sum]
    rw [map_sum (globalCemBasisVel G κ w Jcount), localCemSumMap_apply, ← Finset.sum_sub_distrib]
  have htri := graphNormOn_sum_le G G.fullCells hκ hw0 Finset.univ
    (fun x ↦ globalCemBasisVel G κ w Jcount (px x) -
      localCemBasisVel G x.1 x.2 ℓ κ w Jcount (px x))
  rw [← hdiff_eq] at htri
  set Λ := spectralGap G κ w Jcount
  have hΛ : 0 ≤ Λ := (spectralGap_pos hκ hw hJ).le
  set θfac := cutoffStabilityConst Λ * decayFactor Λ ^ (ℓ - 1)
  have hθnn : 0 ≤ θfac := mul_nonneg (zero_le_one.trans (one_le_cutoffStabilityConst hΛ))
    (pow_nonneg (decayFactor_nonneg Λ) _)
  have hterm : ∀ x : Fin G.coarseN1 × Fin G.coarseN2,
      graphNormOn G G.fullCells κ w
          (globalCemBasisVel G κ w Jcount (px x) -
            localCemBasisVel G x.1 x.2 ℓ κ w Jcount (px x)) ≤
        Real.sqrt θfac * sNormOn G w G.fullCells (px x) := fun x ↦ by
    rw [graphNormOn_def, sNormOn_def, ← Real.sqrt_mul hθnn]
    exact Real.sqrt_le_sqrt (graphNormSqOn_globalCemBasisVel_sub_localCemBasisVel_le x.1 x.2 hℓ
      hκ hJ (localSProj_mem_localAuxSubmodule G x.1 x.2 κ w (Jcount x.1 x.2) p))
  have hsum_le : ∑ x : Fin G.coarseN1 × Fin G.coarseN2,
        graphNormOn G G.fullCells κ w
          (globalCemBasisVel G κ w Jcount (px x) -
            localCemBasisVel G x.1 x.2 ℓ κ w Jcount (px x)) ≤
      Real.sqrt θfac * ∑ x : Fin G.coarseN1 × Fin G.coarseN2, sNormOn G w G.fullCells (px x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ hterm x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin G.coarseN1 × Fin G.coarseN2))
    (fun _ ↦ (1 : ℝ)) (fun x ↦ sNormOn G w G.fullCells (px x))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hs_orth : ∑ x : Fin G.coarseN1 × Fin G.coarseN2, sNormOn G w G.fullCells (px x) ^ 2 =
      sFormOn G w G.fullCells p p := by
    simp_rw [sq_sNormOn G hw0]
    conv_rhs => rw [hp_sum]
    exact (sFormOn_sum_coarse_orth w px fun x ↦
      localSProj_mem_rectPressure G x.1 x.2 κ w (Jcount x.1 x.2) p).symm
  rw [hs_orth, ← sq_sNormOn G hw0] at hcs
  have hsum_s : ∑ x : Fin G.coarseN1 × Fin G.coarseN2, sNormOn G w G.fullCells (px x) ≤
      Real.sqrt ↑(G.coarseN1 * G.coarseN2) * sNormOn G w G.fullCells p := by
    have hr := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sNormOn_nonneg _ _ _ _),
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (sNormOn_nonneg _ _ _ _)] at hr
    exact hr
  refine htri.trans (hsum_le.trans ?_)
  calc Real.sqrt θfac * ∑ x, sNormOn G w G.fullCells (px x)
    _ ≤ Real.sqrt θfac * (Real.sqrt ↑(G.coarseN1 * G.coarseN2) * sNormOn G w G.fullCells p) :=
        mul_le_mul_of_nonneg_left hsum_s (Real.sqrt_nonneg _)
    _ = oversamplingDecayFactor G Λ ℓ * sNormOn G w G.fullCells p := by
        rw [oversamplingDecayFactor_def, ← mul_assoc, mul_comm (Real.sqrt θfac),
          ← Real.sqrt_mul (Nat.cast_nonneg _)]
        congr 2; dsimp [θfac]; ring

end FiniteElement.MixedCEM
