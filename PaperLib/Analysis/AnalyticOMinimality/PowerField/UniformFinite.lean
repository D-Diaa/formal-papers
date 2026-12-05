/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.DefComb
public import PaperLib.ModelTheory.OMinimality.Basic

/-!
# Uniform Finiteness and Strong O-Minimality for `Real.OMinimalStructure`

Proves Uniform Finiteness (for 1-dimensional and multi-dimensional fibers), Uniform Interval
Complexity, and Strong O-Minimality for any `Real.OMinimalStructure` on `ℝ`:

1. `Real.OMinimalStructure.exists_uniform_card_bound_one`: uniform cardinality bound on finite
   1-dimensional fibers of any definable set `S ⊆ ℝ^{n+1}`.
2. `Real.OMinimalStructure.exists_uniform_card_bound`: uniform cardinality bound on finite
   `m`-dimensional fibers of any definable set `S ⊆ ℝ^{n+m}`.
3. `Real.OMinimalStructure.exists_uniform_intervalComplexity`: uniform interval-complexity bound
   on all 1-dimensional fibers.
4. `Real.isStronglyOMinimal_realExpansion_of_isExpansion`: every `Real.FunctionFamily` expanded by
   a `Real.OMinimalStructure` is strongly o-minimal, so every model of its complete theory is
   o-minimal.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

/-! ### 1. Compactification and Local Constancy of Fiber Cardinality -/

private noncomputable def compactifyReal (y : ℝ) : ℝ := y / (1 + |y|)

private noncomputable def uncompactifyReal (z : ℝ) : ℝ := z / (1 - |z|)

private lemma abs_compactifyReal_lt_one (y : ℝ) : |compactifyReal y| < 1 := by
  have hpos : 0 < 1 + |y| := by linarith [abs_nonneg y]
  rw [compactifyReal, abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

private lemma uncompactifyReal_compactifyReal (y : ℝ) :
    uncompactifyReal (compactifyReal y) = y := by
  have hpos : 0 < 1 + |y| := by linarith [abs_nonneg y]
  have habs : |compactifyReal y| = |y| / (1 + |y|) := by
    rw [compactifyReal, abs_div, abs_of_pos hpos]
  rw [uncompactifyReal, habs, compactifyReal]
  have hne : (1 + |y| : ℝ) ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring

private lemma compactifyReal_uncompactifyReal {z : ℝ} (hz : |z| < 1) :
    compactifyReal (uncompactifyReal z) = z := by
  have hpos : 0 < 1 - |z| := by linarith
  have habs : |uncompactifyReal z| = |z| / (1 - |z|) := by
    rw [uncompactifyReal, abs_div, abs_of_pos hpos]
  rw [compactifyReal, habs, uncompactifyReal]
  have hne : (1 - |z| : ℝ) ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring

/-- Local constancy of fiber cardinality at a good fiber parameter via compactness of `[-1, 1]`. -/
private lemma eventually_ncard_eq_of_good {T : Set (ℝ × ℝ)}
    (hT_sub : ∀ t y : ℝ, (t, y) ∈ T → |y| < 1)
    {t₀ : ℝ} (hfin : {y : ℝ | (t₀, y) ∈ T}.Finite)
    (hgood : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ((t₀, y) ∈ T → ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ δ > 0,
        ∀ t' ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃! y' ∈ Set.Ioo (y - ε) (y + ε), (t', y') ∈ T) ∧
      ((t₀, y) ∉ T → ∃ ε > 0, ∃ δ > 0, ∀ t' ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        ∀ y' ∈ Set.Ioo (y - ε) (y + ε), (t', y') ∉ T)) :
    ∃ δ > 0, ∀ t' ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      {y' : ℝ | (t', y') ∈ T}.ncard = {y : ℝ | (t₀, y) ∈ T}.ncard := by
  classical
  let F₀ : Finset ℝ := hfin.toFinset
  have hF₀_mem : ∀ y, y ∈ F₀ ↔ (t₀, y) ∈ T := fun y ↦ hfin.mem_toFinset
  have hsep : ∀ y ∈ F₀, ∃ r > 0, ∀ y' ∈ F₀, y' ≠ y → r ≤ |y' - y| := by
    intro y _
    let others := F₀.erase y
    by_cases hne : others.Nonempty
    · obtain ⟨y₁, hy₁, hmin⟩ := Finset.exists_min_image others (fun z ↦ |z - y|) hne
      have hne1 : y₁ ≠ y := (Finset.mem_erase.mp hy₁).1
      exact ⟨|y₁ - y|, abs_pos.mpr (sub_ne_zero.mpr hne1), fun y' hy' hney ↦
        hmin y' (Finset.mem_erase.mpr ⟨hney, hy'⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun y' hy' hney ↦ False.elim ?_⟩
      have hmem : y' ∈ others := Finset.mem_erase.mpr ⟨hney, hy'⟩
      simp [hne] at hmem
  choose ε₀F hε₀F_pos hF_all using fun y : F₀ ↦
    (hgood y.1 (abs_le.mp (hT_sub t₀ y.1 ((hF₀_mem y.1).mp y.2)).le)).1 ((hF₀_mem y.1).mp y.2)
  choose rSep hrSep_pos hrSep using fun y : F₀ ↦ hsep y.1 y.2
  let r₀ : ℝ :=
    if hne : (Finset.univ : Finset F₀).Nonempty then
      min (((Finset.univ : Finset F₀).inf' hne ε₀F) / 2)
        (((Finset.univ : Finset F₀).inf' hne rSep) / 2)
    else 1
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    split_ifs with hne
    · refine lt_min (half_pos ?_) (half_pos ?_)
      · obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' hne ε₀F; rw [hy]; exact hε₀F_pos y
      · obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' hne rSep; rw [hy]; exact hrSep_pos y
    · exact one_pos
  have hr₀_lt_ε₀ : ∀ y : F₀, r₀ < ε₀F y := fun y ↦ by
    have hne : (Finset.univ : Finset F₀).Nonempty := ⟨y, Finset.mem_univ y⟩
    dsimp only [r₀]; rw [dite_eq_left hne]
    have h1 : (Finset.univ : Finset F₀).inf' hne ε₀F ≤ ε₀F y :=
      Finset.inf'_le ε₀F (Finset.mem_univ y)
    linarith [min_le_left (((Finset.univ : Finset F₀).inf' hne ε₀F) / 2)
      (((Finset.univ : Finset F₀).inf' hne rSep) / 2), hε₀F_pos y]
  have hr₀_sep : ∀ y₁ y₂ : F₀, y₁ ≠ y₂ → 2 * r₀ ≤ |y₁.1 - y₂.1| := fun y₁ y₂ hne12 ↦ by
    have hne : (Finset.univ : Finset F₀).Nonempty := ⟨y₂, Finset.mem_univ y₂⟩
    dsimp only [r₀]; rw [dite_eq_left hne]
    have h2 : (Finset.univ : Finset F₀).inf' hne rSep ≤ rSep y₂ :=
      Finset.inf'_le rSep (Finset.mem_univ y₂)
    have h1 : 2 * min (((Finset.univ : Finset F₀).inf' hne ε₀F) / 2)
        (((Finset.univ : Finset F₀).inf' hne rSep) / 2) ≤ rSep y₂ := by
      linarith [min_le_right (((Finset.univ : Finset F₀).inf' hne ε₀F) / 2)
        (((Finset.univ : Finset F₀).inf' hne rSep) / 2)]
    exact h1.trans (hrSep y₂ y₁.1 y₁.2 (fun h ↦ hne12 (Subtype.ext h)))
  choose δF hδF_pos hF_uniq using fun y : F₀ ↦ hF_all y r₀ hr₀_pos (hr₀_lt_ε₀ y)
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1 \ ⋃ y : F₀, Set.Ioo (y.1 - r₀) (y.1 + r₀)
  have hK_comp : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have hK_not_mem : ∀ z ∈ K, (t₀, z) ∉ T := fun z hz hmem ↦
    hz.2 (Set.mem_iUnion.mpr ⟨⟨z, (hF₀_mem z).mpr hmem⟩, by linarith, by linarith⟩)
  choose εK hεK_pos δK hδK_pos hK_avoid using fun z : {z // z ∈ K} ↦
    (hgood z.1 z.2.1).2 (hK_not_mem z.1 z.2)
  have hK_cov : K ⊆ ⋃ z : {z // z ∈ K}, Set.Ioo (z.1 - εK z) (z.1 + εK z) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by linarith [hεK_pos ⟨z, hz⟩], by linarith [hεK_pos ⟨z, hz⟩]⟩
  obtain ⟨I, hI_cov⟩ := hK_comp.elim_finite_subcover
    (fun z : {z // z ∈ K} ↦ Set.Ioo (z.1 - εK z) (z.1 + εK z)) (fun _ ↦ isOpen_Ioo) hK_cov
  let δ₁ : ℝ := if hne : (Finset.univ : Finset F₀).Nonempty then
      (Finset.univ : Finset F₀).inf' hne δF else 1
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]; split_ifs with hne
    · obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' hne δF; rw [hy]; exact hδF_pos y
    · exact one_pos
  let δ₂ : ℝ := if hne : I.Nonempty then I.inf' hne δK else 1
  have hδ₂_pos : 0 < δ₂ := by
    dsimp only [δ₂]; split_ifs with hne
    · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' hne δK; rw [hz]; exact hδK_pos z
    · exact one_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t' ht' ↦ ?_⟩
  have ht'_F : ∀ y : F₀, t' ∈ Set.Ioo (t₀ - δF y) (t₀ + δF y) := fun y ↦ by
    have hne : (Finset.univ : Finset F₀).Nonempty := ⟨y, Finset.mem_univ y⟩
    have hle : min δ₁ δ₂ ≤ δF y := (min_le_left _ _).trans (by
      dsimp only [δ₁]; rw [dite_eq_left hne]; exact Finset.inf'_le δF (Finset.mem_univ y))
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have ht'_K : ∀ z ∈ I, t' ∈ Set.Ioo (t₀ - δK z) (t₀ + δK z) := fun z hzI ↦ by
    have hne : I.Nonempty := ⟨z, hzI⟩
    have hle : min δ₁ δ₂ ≤ δK z := (min_le_right _ _).trans (by
      dsimp only [δ₂]; rw [dite_eq_left hne]; exact Finset.inf'_le δK hzI)
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hmem_cover : ∀ y', (t', y') ∈ T → ∃ y : F₀, y' ∈ Set.Ioo (y.1 - r₀) (y.1 + r₀) := by
    intro y' hy'
    by_contra hnone; push Not at hnone
    have hy'K : y' ∈ K := ⟨abs_le.mp (hT_sub t' y' hy').le, fun hU ↦ by
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hU; exact hnone y hy⟩
    obtain ⟨z, hzI, hy'z⟩ := Set.mem_iUnion₂.mp (hI_cov hy'K)
    exact hK_avoid z t' (ht'_K z hzI) y' hy'z hy'
  choose ψ hψ_mem hψ_uniq using fun y : F₀ ↦ hF_uniq y t' (ht'_F y)
  have hψ_inj : Function.Injective ψ := by
    intro y₁ y₂ heq; by_contra hne
    have h1 := (hψ_mem y₁).1; have h2 := (hψ_mem y₂).1; rw [heq] at h1
    have hsep12 := hr₀_sep y₁ y₂ hne; rw [le_abs] at hsep12
    rcases hsep12 with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hset_eq : {y' : ℝ | (t', y') ∈ T} = Set.range ψ := by
    ext y'; simp only [mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hy' ↦ let ⟨y, hy⟩ := hmem_cover y' hy'; ⟨y, (hψ_uniq y y' ⟨hy, hy'⟩).symm⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ (hψ_mem y).2⟩
  have hncard_t' : {y' : ℝ | (t', y') ∈ T}.ncard = Fintype.card F₀ := by
    rw [hset_eq, Set.ncard_range_of_injective hψ_inj, Nat.card_eq_fintype_card]
  have hncard_t0 : {y : ℝ | (t₀, y) ∈ T}.ncard = Fintype.card F₀ := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset F₀]
    congr 1; ext y; exact (hF₀_mem y).symm
  exact hncard_t'.trans hncard_t0.symm

/-- Locally constant function into `ℕ` on a closed interval `[s, t]` is constant. -/
private lemma const_on_Icc_of_locally_const {f : ℝ → ℕ} {S : Set ℝ}
    (hloc : ∀ t ∈ S, ∃ δ > 0, ∀ t' ∈ Set.Ioo (t - δ) (t + δ), f t' = f t)
    {s t : ℝ} (hst : s ≤ t) (hIcc : Set.Icc s t ⊆ S) : f s = f t := by
  have hcont : ContinuousOn f (Set.Icc s t) := by
    intro u hu
    obtain ⟨δ, hδ, hconst⟩ := hloc u (hIcc hu)
    refine ContinuousAt.continuousWithinAt ?_
    have hev : (fun _ : ℝ ↦ f u) =ᶠ[𝓝 u] f :=
      Filter.mem_of_superset
        (Ioo_mem_nhds (by linarith : u - δ < u) (by linarith : u < u + δ))
        (fun t' ht' ↦ (hconst t' ht').symm)
    exact Filter.Tendsto.congr' hev tendsto_const_nhds
  have hconn : IsConnected (f '' Set.Icc s t) := (isConnected_Icc hst).image f hcont
  have hsub : (f '' Set.Icc s t).Subsingleton :=
    IsPreconnected.subsingleton hconn.isPreconnected
  exact hsub ⟨s, ⟨le_rfl, hst⟩, rfl⟩ ⟨t, ⟨hst, le_rfl⟩, rfl⟩

/-! ### 2. Definable Gap Functions, Bad-Locus Finiteness, and Sample Set -/

/-- Definable next-smaller and next-larger fiber functions around a definable function `f` for a
set `T ⊆ ℝ × ℝ` with finite vertical fibers inside `(-1, 1)`. -/
private lemma exists_definable_gap_funs {D : OMinimalStructure} {a b : ℝ}
    {T : Set (Fin 2 → ℝ)} (hT : D.IsDefinable T)
    (hfin : ∀ t : ℝ, {y : ℝ | ![t, y] ∈ T}.Finite)
    (_hT_sub : ∀ t y : ℝ, ![t, y] ∈ T → |y| < 1)
    {f : ℝ → ℝ} (hf : D.IsDefinableFun {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} (fun v ↦ f (v 0)))
    (hf_bnd : ∀ t ∈ Set.Ioo a b, |f t| ≤ 1) :
    ∃ gMin gMax : ℝ → ℝ,
      D.IsDefinableFun {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} (fun v ↦ gMin (v 0)) ∧
      D.IsDefinableFun {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} (fun v ↦ gMax (v 0)) ∧
      ∀ t ∈ Set.Ioo a b, gMin t < f t ∧ f t < gMax t ∧
        ∀ y : ℝ, ![t, y] ∈ T → y ≠ f t → y ≤ gMin t ∨ gMax t ≤ y := by
  classical
  let fExt : (Fin 1 → ℝ) → ℝ := fun v ↦ if a < v 0 ∧ v 0 < b then f (v 0) else 0
  have hfExt : D.IsDefinableFun Set.univ fExt := by
    let U : Set (Fin 1 → ℝ) := {v | a < v 0 ∧ v 0 < b}
    have hU : D.IsDefinable U :=
      (OMinimalStructure.IsDefinable.const_lt_coord D a 0).inter
        (OMinimalStructure.IsDefinable.coord_lt_const D 0 b)
    have h1 : D.IsDefinableFun U fExt := hf.congr fun v hv ↦ by
      dsimp only [fExt]; exact (ite_eq_left hv).symm
    have h2 : D.IsDefinableFun Uᶜ fExt :=
      (OMinimalStructure.IsDefinableFun.const hU.compl 0).congr fun v hv ↦ by
        dsimp only [fExt]; exact (ite_eq_right hv).symm
    simpa only [Set.union_compl_self] using
      h1.glue h2 (Set.eqOn_refl fExt U) (Set.eqOn_refl fExt (Uᶜ \ U))
  let gMin : ℝ → ℝ := fun t ↦
    let S := (hfin t).toFinset.filter (· < f t)
    if hne : S.Nonempty then S.max' hne else -2
  let gMax : ℝ → ℝ := fun t ↦
    let S := (hfin t).toFinset.filter (f t < ·)
    if hne : S.Nonempty then S.min' hne else 2
  have hT2 : ∀ (k : ℕ) (f₁ f₂ : (Fin k → ℝ) → ℝ),
      D.IsDefinableFun Set.univ f₁ → D.IsDefinableFun Set.univ f₂ →
      D.IsDefinable {w : Fin k → ℝ | ![f₁ w, f₂ w] ∈ T} := fun k f₁ f₂ h1 h2 ↦
    OMinimalStructure.isDef_preimage_map
      (OMinimalStructure.isDefinableMap_iff.mpr ⟨OMinimalStructure.IsDefinable.univ D k, fun j ↦ by
        fin_cases j <;> assumption⟩) hT
  have hU : D.IsDefinable {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} :=
    (OMinimalStructure.IsDefinable.const_lt_coord D a 0).inter
      (OMinimalStructure.IsDefinable.coord_lt_const D 0 b)
  have hf0 : D.IsDefinableFun Set.univ (fun z : Fin 2 → ℝ ↦ fExt (Fin.init z)) :=
    OMinimalStructure.isDef_fun_comp_init hfExt
  have hz0 : D.IsDefinableFun Set.univ (fun z : Fin 2 → ℝ ↦ Fin.init z 0) :=
    OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_proj D 0)
  have hz1 : D.IsDefinableFun Set.univ (fun z : Fin 2 → ℝ ↦ z (Fin.last 1)) :=
    OMinimalStructure.isDef_fun_last D 1
  have hMin_char : ∀ t ∈ Set.Ioo a b, ∀ y : ℝ, y = gMin t ↔
      ((![t, y] ∈ T ∧ y < f t ∧ ∀ u : ℝ, ![t, u] ∈ T → u < f t → u ≤ y) ∨
       ((∀ u : ℝ, ![t, u] ∈ T → ¬ u < f t) ∧ y = -2)) := by
    intro t _ y
    let S := (hfin t).toFinset.filter (· < f t)
    have hS : ∀ u, u ∈ S ↔ ![t, u] ∈ T ∧ u < f t := fun u ↦ by
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    by_cases hne : S.Nonempty
    · have hmax_mem := (hS (S.max' hne)).mp (Finset.max'_mem S hne)
      have hg : gMin t = S.max' hne := dite_eq_left hne
      rw [hg]
      constructor
      · rintro rfl
        exact Or.inl ⟨hmax_mem.1, hmax_mem.2, fun u hu1 hu2 ↦
          Finset.le_max' S u ((hS u).mpr ⟨hu1, hu2⟩)⟩
      · rintro (⟨hyT, hylt, hle⟩ | ⟨hnone, _⟩)
        · exact le_antisymm (Finset.le_max' S y ((hS y).mpr ⟨hyT, hylt⟩))
            (hle (S.max' hne) hmax_mem.1 hmax_mem.2)
        · exact False.elim (hnone (S.max' hne) hmax_mem.1 hmax_mem.2)
    · have hg : gMin t = -2 := dite_eq_right hne
      rw [hg]; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hnone : ∀ u, ![t, u] ∈ T → ¬ u < f t := fun u hu hlt ↦ by
        have : u ∈ S := (hS u).mpr ⟨hu, hlt⟩; simp [hne] at this
      constructor
      · rintro rfl; exact Or.inr ⟨hnone, rfl⟩
      · rintro (⟨hyT, hylt, _⟩ | ⟨_, hy⟩)
        · exact False.elim (hnone y hyT hylt)
        · exact hy
  have hMax_char : ∀ t ∈ Set.Ioo a b, ∀ y : ℝ, y = gMax t ↔
      ((![t, y] ∈ T ∧ f t < y ∧ ∀ u : ℝ, ![t, u] ∈ T → f t < u → y ≤ u) ∨
       ((∀ u : ℝ, ![t, u] ∈ T → ¬ f t < u) ∧ y = 2)) := by
    intro t _ y
    let S := (hfin t).toFinset.filter (f t < ·)
    have hS : ∀ u, u ∈ S ↔ ![t, u] ∈ T ∧ f t < u := fun u ↦ by
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    by_cases hne : S.Nonempty
    · have hmin_mem := (hS (S.min' hne)).mp (Finset.min'_mem S hne)
      have hg : gMax t = S.min' hne := dite_eq_left hne
      rw [hg]
      constructor
      · rintro rfl
        exact Or.inl ⟨hmin_mem.1, hmin_mem.2, fun u hu1 hu2 ↦
          Finset.min'_le S u ((hS u).mpr ⟨hu1, hu2⟩)⟩
      · rintro (⟨hyT, hylt, hle⟩ | ⟨hnone, _⟩)
        · exact le_antisymm (hle (S.min' hne) hmin_mem.1 hmin_mem.2)
            (Finset.min'_le S y ((hS y).mpr ⟨hyT, hylt⟩))
        · exact False.elim (hnone (S.min' hne) hmin_mem.1 hmin_mem.2)
    · have hg : gMax t = 2 := dite_eq_right hne
      rw [hg]; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hnone : ∀ u, ![t, u] ∈ T → ¬ f t < u := fun u hu hlt ↦ by
        have : u ∈ S := (hS u).mpr ⟨hu, hlt⟩; simp [hne] at this
      constructor
      · rintro rfl; exact Or.inr ⟨hnone, rfl⟩
      · rintro (⟨hyT, hylt, _⟩ | ⟨_, hy⟩)
        · exact False.elim (hnone y hyT hylt)
        · exact hy
  have hgMin_def : D.IsDefinableFun {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} (fun v ↦ gMin (v 0)) := by
    rw [OMinimalStructure.isDefinableFun_iff]
    have hU2 : D.IsDefinable
        {z : Fin 2 → ℝ | Fin.init z ∈ {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b}} :=
      OMinimalStructure.isDef_preimage_map (OMinimalStructure.isDef_map_init D 1) hU
    have hB1 : D.IsDefinable {z : Fin 2 → ℝ |
        ![Fin.init z 0, z (Fin.last 1)] ∈ T ∧ z (Fin.last 1) < fExt (Fin.init z) ∧
        ∀ u : ℝ, ![Fin.init z 0, u] ∈ T → u < fExt (Fin.init z) → u ≤ z (Fin.last 1)} :=
      OMinimalStructure.isDef_and (hT2 2 _ _ hz0 hz1)
        (OMinimalStructure.isDef_and (OMinimalStructure.isDef_fun_lt hz1 hf0)
          (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
            (hT2 3 _ _ (OMinimalStructure.isDef_fun_comp_init hz0)
              (OMinimalStructure.isDef_fun_last D 2))
            (OMinimalStructure.isDef_imp
              (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_last D 2)
                (OMinimalStructure.isDef_fun_comp_init hf0))
              (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_last D 2)
                (OMinimalStructure.isDef_fun_comp_init hz1)))))
    have hB2 : D.IsDefinable {z : Fin 2 → ℝ |
        (∀ u : ℝ, ![Fin.init z 0, u] ∈ T → ¬ u < fExt (Fin.init z)) ∧ z (Fin.last 1) = -2} :=
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
          (hT2 3 _ _ (OMinimalStructure.isDef_fun_comp_init hz0)
            (OMinimalStructure.isDef_fun_last D 2))
          (OMinimalStructure.isDef_not <| OMinimalStructure.isDef_fun_lt
            (OMinimalStructure.isDef_fun_last D 2) (OMinimalStructure.isDef_fun_comp_init hf0)))
        (OMinimalStructure.isDef_fun_eq hz1 (OMinimalStructure.isDef_fun_const D 2 (-2)))
    refine (hU2.inter (hB1.union hB2)).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    refine and_congr_right fun hzU ↦ ?_
    have hfEq : fExt (Fin.init z) = f (Fin.init z 0) := ite_eq_left hzU
    rw [hfEq]
    exact (hMin_char (Fin.init z 0) hzU (z (Fin.last 1))).symm
  have hgMax_def : D.IsDefinableFun {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} (fun v ↦ gMax (v 0)) := by
    rw [OMinimalStructure.isDefinableFun_iff]
    have hU2 : D.IsDefinable
        {z : Fin 2 → ℝ | Fin.init z ∈ {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b}} :=
      OMinimalStructure.isDef_preimage_map (OMinimalStructure.isDef_map_init D 1) hU
    have hB1 : D.IsDefinable {z : Fin 2 → ℝ |
        ![Fin.init z 0, z (Fin.last 1)] ∈ T ∧ fExt (Fin.init z) < z (Fin.last 1) ∧
        ∀ u : ℝ, ![Fin.init z 0, u] ∈ T → fExt (Fin.init z) < u → z (Fin.last 1) ≤ u} :=
      OMinimalStructure.isDef_and (hT2 2 _ _ hz0 hz1)
        (OMinimalStructure.isDef_and (OMinimalStructure.isDef_fun_lt hf0 hz1)
          (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
            (hT2 3 _ _ (OMinimalStructure.isDef_fun_comp_init hz0)
              (OMinimalStructure.isDef_fun_last D 2))
            (OMinimalStructure.isDef_imp
              (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_comp_init hf0)
                (OMinimalStructure.isDef_fun_last D 2))
              (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_comp_init hz1)
                (OMinimalStructure.isDef_fun_last D 2)))))
    have hB2 : D.IsDefinable {z : Fin 2 → ℝ |
        (∀ u : ℝ, ![Fin.init z 0, u] ∈ T → ¬ fExt (Fin.init z) < u) ∧ z (Fin.last 1) = 2} :=
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
          (hT2 3 _ _ (OMinimalStructure.isDef_fun_comp_init hz0)
            (OMinimalStructure.isDef_fun_last D 2))
          (OMinimalStructure.isDef_not <| OMinimalStructure.isDef_fun_lt
            (OMinimalStructure.isDef_fun_comp_init hf0) (OMinimalStructure.isDef_fun_last D 2)))
        (OMinimalStructure.isDef_fun_eq hz1 (OMinimalStructure.isDef_fun_const D 2 2))
    refine (hU2.inter (hB1.union hB2)).of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    refine and_congr_right fun hzU ↦ ?_
    have hfEq : fExt (Fin.init z) = f (Fin.init z 0) := ite_eq_left hzU
    rw [hfEq]
    exact (hMax_char (Fin.init z 0) hzU (z (Fin.last 1))).symm
  refine ⟨gMin, gMax, hgMin_def, hgMax_def, fun t ht ↦ ?_⟩
  have hfb := abs_le.mp (hf_bnd t ht)
  have h1 : gMin t < f t := by
    rcases (hMin_char t ht (gMin t)).mp rfl with ⟨_, hlt, _⟩ | ⟨_, heq⟩
    · exact hlt
    · linarith
  have h2 : f t < gMax t := by
    rcases (hMax_char t ht (gMax t)).mp rfl with ⟨_, hlt, _⟩ | ⟨_, heq⟩
    · exact hlt
    · linarith
  refine ⟨h1, h2, fun y hyT hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    rcases (hMin_char t ht (gMin t)).mp rfl with ⟨_, _, hle⟩ | ⟨hnone, _⟩
    · exact hle y hyT hlt
    · exact False.elim (hnone y hyT hlt)
  · right
    rcases (hMax_char t ht (gMax t)).mp rfl with ⟨_, _, hle⟩ | ⟨hnone, _⟩
    · exact hle y hyT hgt
    · exact False.elim (hnone y hyT hgt)

/-- Definability of the open interval predicate `fa w - fr w < fu w ∧ fu w < fa w + fr w`. -/
private lemma isDef_Ioo {D : OMinimalStructure} {k : ℕ} {fa fr fu : (Fin k → ℝ) → ℝ}
    (hfa : D.IsDefinableFun Set.univ fa) (hfr : D.IsDefinableFun Set.univ fr)
    (hfu : D.IsDefinableFun Set.univ fu) :
    D.IsDefinable {w : Fin k → ℝ | fa w - fr w < fu w ∧ fu w < fa w + fr w} :=
  OMinimalStructure.isDef_and
    (OMinimalStructure.isDef_fun_lt (hfa.sub hfr) hfu)
    (OMinimalStructure.isDef_fun_lt hfu (hfa.add hfr))

/-- General definability of the "bad fiber parameter" predicate over any parameter dimension `n`. -/
private lemma isDefinable_badSet {D : OMinimalStructure} {n : ℕ}
    {T : Set (Fin (n + 2) → ℝ)} (hT : D.IsDefinable T) :
    D.IsDefinable {p : Fin (n + 1) → ℝ |
      ¬ ∀ y : ℝ, (-1 ≤ y ∧ y ≤ 1) →
        (Fin.snoc p y ∈ T → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (0 < ε ∧ ε < ε₀) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t' : ℝ,
            (p (Fin.last n) - δ < t' ∧ t' < p (Fin.last n) + δ) →
            ∃! y' : ℝ, (y - ε < y' ∧ y' < y + ε) ∧
              Fin.snoc (Fin.snoc (Fin.init p) t') y' ∈ T) ∧
        (Fin.snoc p y ∉ T → ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ t' : ℝ, (p (Fin.last n) - δ < t' ∧ t' < p (Fin.last n) + δ) →
            ∀ y' : ℝ, (y - ε < y' ∧ y' < y + ε) →
              Fin.snoc (Fin.snoc (Fin.init p) t') y' ∉ T)} := by
  let fInit : ∀ {k : ℕ}, D.IsDefinableMap Set.univ (Fin.init : (Fin (k + 1) → ℝ) → Fin k → ℝ) :=
    fun {_} ↦ OMinimalStructure.isDef_map_init D _
  have h_y : D.IsDefinableFun Set.univ (fun w : Fin (n + 2) → ℝ ↦ w (Fin.last (n + 1))) :=
    OMinimalStructure.isDef_fun_last D (n + 1)
  have h_t : D.IsDefinableFun Set.univ (fun w : Fin (n + 2) → ℝ ↦ Fin.init w (Fin.last n)) :=
    OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D n)
  have h_x : D.IsDefinableMap Set.univ (fun w : Fin (n + 2) → ℝ ↦ Fin.init (Fin.init w)) :=
    OMinimalStructure.isDef_map_comp_init fInit
  have hB1 : D.IsDefinable {w : Fin (n + 2) → ℝ |
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (0 < ε ∧ ε < ε₀) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t' : ℝ,
          (Fin.init w (Fin.last n) - δ < t' ∧ t' < Fin.init w (Fin.last n) + δ) →
          ∃! y' : ℝ, (w (Fin.last (n + 1)) - ε < y' ∧ y' < w (Fin.last (n + 1)) + ε) ∧
            Fin.snoc (Fin.snoc (Fin.init (Fin.init w)) t') y' ∈ T} :=
    OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
        (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_and
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
            (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_last D _)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)))) <|
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init h_t)
          (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_exists_unique <| OMinimalStructure.isDef_and
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init h_y)
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _))
        (OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_comp_init h_x)
              (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)))
            (OMinimalStructure.isDef_fun_last D _))
          hT)
  have hB2 : D.IsDefinable {w : Fin (n + 2) → ℝ |
      ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t' : ℝ, (Fin.init w (Fin.last n) - δ < t' ∧ t' < Fin.init w (Fin.last n) + δ) →
          ∀ y' : ℝ, (w (Fin.last (n + 1)) - ε < y' ∧ y' < w (Fin.last (n + 1)) + ε) →
            Fin.snoc (Fin.snoc (Fin.init (Fin.init w)) t') y' ∉ T} :=
    OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
        (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init h_t)
          (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init h_y)
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_not
        (OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init h_x)
              (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)))
            (OMinimalStructure.isDef_fun_last D _))
          hT)
  have hT_snoc : D.IsDefinable
      {w : Fin (n + 2) → ℝ | Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) ∈ T} :=
    hT.of_eq (by ext w; simp)
  have hIcc : D.IsDefinable
      {w : Fin (n + 2) → ℝ | -1 ≤ w (Fin.last (n + 1)) ∧ w (Fin.last (n + 1)) ≤ 1} :=
    OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_const D _ (-1)) h_y)
      (OMinimalStructure.isDef_fun_le h_y (OMinimalStructure.isDef_fun_const D _ 1))
  exact OMinimalStructure.isDef_not <| OMinimalStructure.isDef_forall <|
    OMinimalStructure.isDef_imp hIcc <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_imp hT_snoc hB1)
        (OMinimalStructure.isDef_imp (OMinimalStructure.isDef_not hT_snoc) hB2)

/-- Finiteness of the bad-parameter locus for a 1-parameter family of finite sets inside `(-1, 1)`.
-/
private lemma finite_bad_locus {D : OMinimalStructure} {T : Set (Fin 2 → ℝ)}
    (hT : D.IsDefinable T)
    (hfin : ∀ t : ℝ, {y : ℝ | ![t, y] ∈ T}.Finite)
    (hT_sub : ∀ t y : ℝ, ![t, y] ∈ T → |y| < 1) :
    {t : ℝ | ¬ ∀ y : ℝ, (-1 ≤ y ∧ y ≤ 1) →
      (![t, y] ∈ T → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (0 < ε ∧ ε < ε₀) → ∃ δ : ℝ, 0 < δ ∧
        ∀ t' : ℝ, (t - δ < t' ∧ t' < t + δ) →
          ∃! y' : ℝ, (y - ε < y' ∧ y' < y + ε) ∧ ![t', y'] ∈ T) ∧
      (![t, y] ∉ T → ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t' : ℝ, (t - δ < t' ∧ t' < t + δ) →
          ∀ y' : ℝ, (y - ε < y' ∧ y' < y + ε) → ![t', y'] ∉ T)}.Finite := by
  let Bad₁ : Set (Fin 2 → ℝ) := {w : Fin 2 → ℝ |
    (-1 ≤ w 1 ∧ w 1 ≤ 1) ∧ w ∉ T ∧
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t' : ℝ, (w 0 - δ < t' ∧ t' < w 0 + δ) →
        ∀ y' : ℝ, (w 1 - ε < y' ∧ y' < w 1 + ε) → ![t', y'] ∉ T}
  let Bad₂ : Set (Fin 2 → ℝ) := {w : Fin 2 → ℝ |
    (-1 ≤ w 1 ∧ w 1 ≤ 1) ∧ w ∈ T ∧
    ¬ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (0 < ε ∧ ε < ε₀) → ∃ δ : ℝ, 0 < δ ∧
      ∀ t' : ℝ, (w 0 - δ < t' ∧ t' < w 0 + δ) →
        ∃! y' : ℝ, (w 1 - ε < y' ∧ y' < w 1 + ε) ∧ ![t', y'] ∈ T}
  have hT2 : ∀ {k : ℕ} {f₁ f₂ : (Fin k → ℝ) → ℝ},
      D.IsDefinableFun Set.univ f₁ → D.IsDefinableFun Set.univ f₂ →
      D.IsDefinable {w : Fin k → ℝ | ![f₁ w, f₂ w] ∈ T} := fun h1 h2 ↦
    OMinimalStructure.isDef_preimage_map
      (OMinimalStructure.isDefinableMap_iff.mpr ⟨OMinimalStructure.IsDefinable.univ D _, fun j ↦ by
        fin_cases j <;> assumption⟩) hT
  have hw0 : D.IsDefinableFun Set.univ (fun w : Fin 2 → ℝ ↦ w 0) :=
    OMinimalStructure.isDef_fun_proj D 0
  have hw1 : D.IsDefinableFun Set.univ (fun w : Fin 2 → ℝ ↦ w 1) :=
    OMinimalStructure.isDef_fun_proj D 1
  have hBad₁_def : D.IsDefinable Bad₁ :=
    OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_const D 2 (-1)) hw1)
        (OMinimalStructure.isDef_fun_le hw1 (OMinimalStructure.isDef_fun_const D 2 1))) <|
    OMinimalStructure.isDef_and hT.compl <| OMinimalStructure.isDef_not <|
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init hw0)
          (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init hw1)
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_not
        (hT2 (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _))
  have hBad₂_def : D.IsDefinable Bad₂ :=
    OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_const D 2 (-1)) hw1)
        (OMinimalStructure.isDef_fun_le hw1 (OMinimalStructure.isDef_fun_const D 2 1))) <|
    OMinimalStructure.isDef_and hT <| OMinimalStructure.isDef_not <|
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_and
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
            (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_last D _)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)))) <|
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init hw0)
          (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_exists_unique <| OMinimalStructure.isDef_and
        (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init hw1)
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
            OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _))
        (hT2 (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _))
  have hExtract : ∀ {B : Set (Fin 2 → ℝ)}, D.IsDefinable B →
      (∀ w ∈ B, -1 ≤ w 1 ∧ w 1 ≤ 1) →
      {t : ℝ | ∃ y : ℝ, ![t, y] ∈ B}.Infinite →
      ∃ (a b c d : ℝ) (f₁ gMin gMax : ℝ → ℝ),
        a ≤ c ∧ c < d ∧ d ≤ b ∧
        (∀ t ∈ Set.Ioo a b, ![t, f₁ t] ∈ B) ∧
        ContinuousOn f₁ (Set.Ioo c d) ∧
        ContinuousOn gMin (Set.Ioo c d) ∧
        ContinuousOn gMax (Set.Ioo c d) ∧
        (∀ t ∈ Set.Ioo a b, gMin t < f₁ t ∧ f₁ t < gMax t ∧
          ∀ y : ℝ, ![t, y] ∈ T → y ≠ f₁ t → y ≤ gMin t ∨ gMax t ≤ y) := by
    intro B hB hB_bnd hinf
    have hdef1 : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ {t : ℝ | ∃ y : ℝ, ![t, y] ∈ B}} :=
      hB.exists_snoc.of_eq (Set.ext fun v ↦ by
        simp only [mem_ofPred_eq]
        exact exists_congr fun y ↦ by
          have heq : Fin.snoc v y = ![v 0, y] := funext fun i ↦ by fin_cases i <;> rfl
          rw [heq])
    obtain ⟨a, b, hab, hsub⟩ := OMinimalStructure.exists_Ioo_subset_of_infinite hdef1 hinf
    obtain ⟨f, hf_def, hf_wit⟩ := OMinimalStructure.exists_definableFun_skolem hB
    let f₁ : ℝ → ℝ := fun t ↦ f ![t]
    have hf₁_def : D.IsDefinableFun {v : Fin 1 → ℝ | a < v 0 ∧ v 0 < b} (fun v ↦ f₁ (v 0)) :=
      (hf_def.mono ((OMinimalStructure.IsDefinable.const_lt_coord D a 0).inter
        (OMinimalStructure.IsDefinable.coord_lt_const D 0 b)) (Set.subset_univ _)).congr
        fun v _ ↦ by
          have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
          simp [f₁, hv]
    have hf₁_mem : ∀ t ∈ Set.Ioo a b, ![t, f₁ t] ∈ B := fun t ht ↦ by
      have heq : Fin.snoc ![t] (f ![t]) = ![t, f₁ t] := funext fun i ↦ by fin_cases i <;> rfl
      rw [← heq]; apply hf_wit ![t]
      obtain ⟨y, hy⟩ := hsub ht
      exact ⟨y, by have heq2 : Fin.snoc ![t] y = ![t, y] := funext fun i ↦ by fin_cases i <;> rfl
                   rwa [heq2]⟩
    obtain ⟨gMin, gMax, hgMin_def, hgMax_def, hgap⟩ := exists_definable_gap_funs hT hfin hT_sub
      hf₁_def (fun t ht ↦ abs_le.mpr (hB_bnd _ (hf₁_mem t ht)))
    obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hcont_f⟩ :=
      OMinimalStructure.exists_subinterval_continuousOn hab hf₁_def
    have hgMin_1 : D.IsDefinableFun {v : Fin 1 → ℝ | a₁ < v 0 ∧ v 0 < b₁} (fun v ↦ gMin (v 0)) :=
      hgMin_def.mono ((OMinimalStructure.IsDefinable.const_lt_coord D a₁ 0).inter
        (OMinimalStructure.IsDefinable.coord_lt_const D 0 b₁))
        (fun v hv ↦ ⟨lt_of_le_of_lt ha₁ hv.1, lt_of_lt_of_le hv.2 hb₁⟩)
    obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hcont_min⟩ :=
      OMinimalStructure.exists_subinterval_continuousOn hab₁ hgMin_1
    have hgMax_2 : D.IsDefinableFun {v : Fin 1 → ℝ | a₂ < v 0 ∧ v 0 < b₂} (fun v ↦ gMax (v 0)) :=
      hgMax_def.mono ((OMinimalStructure.IsDefinable.const_lt_coord D a₂ 0).inter
        (OMinimalStructure.IsDefinable.coord_lt_const D 0 b₂))
        (fun v hv ↦ ⟨lt_of_le_of_lt (ha₁.trans ha₂) hv.1, lt_of_lt_of_le hv.2 (hb₂.trans hb₁)⟩)
    obtain ⟨c, d, hc, hcd, hd, hcont_max⟩ :=
      OMinimalStructure.exists_subinterval_continuousOn hab₂ hgMax_2
    exact ⟨a, b, c, d, f₁, gMin, gMax, (ha₁.trans ha₂).trans hc, hcd, (hd.trans hb₂).trans hb₁,
      hf₁_mem, hcont_f.mono (Set.Ioo_subset_Ioo (ha₂.trans hc) (hd.trans hb₂)),
      hcont_min.mono (Set.Ioo_subset_Ioo hc hd), hcont_max, hgap⟩
  have hfin₁ : {t : ℝ | ∃ y : ℝ, ![t, y] ∈ Bad₁}.Finite := by
    by_contra hinf
    obtain ⟨a, b, c, d, f₁, gMin, gMax, hac, hcd, hdb, hf₁_mem, _, hcont_min, hcont_max, hgap⟩ :=
      hExtract hBad₁_def (fun _ hw ↦ hw.1) hinf
    set t₀ : ℝ := (c + d) / 2 with ht₀_def
    have ht₀_cd : t₀ ∈ Set.Ioo c d := ⟨by linarith [ht₀_def], by linarith [ht₀_def]⟩
    have ht₀_ab : t₀ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt hac ht₀_cd.1, lt_of_lt_of_le ht₀_cd.2 hdb⟩
    have hgap0 := hgap t₀ ht₀_ab
    set ε : ℝ := min (gMax t₀ - f₁ t₀) (f₁ t₀ - gMin t₀) / 3 with hε_def
    have hε : 0 < ε :=
      div_pos (lt_min (sub_pos.mpr hgap0.2.1) (sub_pos.mpr hgap0.1)) (by norm_num)
    have hMin_lt : gMin t₀ < f₁ t₀ - ε := by
      have := min_le_right (gMax t₀ - f₁ t₀) (f₁ t₀ - gMin t₀); linarith [hε_def]
    have hMax_gt : f₁ t₀ + ε < gMax t₀ := by
      have := min_le_left (gMax t₀ - f₁ t₀) (f₁ t₀ - gMin t₀); linarith [hε_def]
    have hev : ∀ᶠ t' in 𝓝 t₀, t' ∈ Set.Ioo a b ∧ gMin t' < f₁ t₀ - ε ∧ f₁ t₀ + ε < gMax t' :=
      Filter.Eventually.and (Ioo_mem_nhds ht₀_ab.1 ht₀_ab.2)
        (((hcont_min.continuousAt (Ioo_mem_nhds ht₀_cd.1 ht₀_cd.2)).eventually
            (Iio_mem_nhds hMin_lt)).and
          ((hcont_max.continuousAt (Ioo_mem_nhds ht₀_cd.1 ht₀_cd.2)).eventually
            (Ioi_mem_nhds hMax_gt)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    apply (hf₁_mem t₀ ht₀_ab).2.2
    refine ⟨ε, hε, δ, hδ, fun t' ht' y' hy' hmemT ↦ ?_⟩
    simp only [Matrix.cons_val_zero] at ht'
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy'
    obtain ⟨ht'_ab, hMin', hMax'⟩ := hball (y := t') (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
    have hne : y' ≠ f₁ t' := fun heq ↦ (hf₁_mem t' ht'_ab).2.1 (heq ▸ hmemT)
    rcases (hgap t' ht'_ab).2.2 y' hmemT hne with hle | hge <;> linarith [hy'.1, hy'.2]
  have hfin₂ : {t : ℝ | ∃ y : ℝ, ![t, y] ∈ Bad₂}.Finite := by
    by_contra hinf
    obtain ⟨a, b, c, d, f₁, gMin, gMax, hac, hcd, hdb, hf₁_mem, hcont_f, hcont_min, hcont_max,
        hgap⟩ := hExtract hBad₂_def (fun _ hw ↦ hw.1) hinf
    set t₀ : ℝ := (c + d) / 2 with ht₀_def
    have ht₀_cd : t₀ ∈ Set.Ioo c d := ⟨by linarith [ht₀_def], by linarith [ht₀_def]⟩
    have ht₀_ab : t₀ ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt hac ht₀_cd.1, lt_of_lt_of_le ht₀_cd.2 hdb⟩
    have hgap0 := hgap t₀ ht₀_ab
    set ε₀ : ℝ := min (gMax t₀ - f₁ t₀) (f₁ t₀ - gMin t₀) / 2 with hε₀_def
    have hε₀ : 0 < ε₀ :=
      div_pos (lt_min (sub_pos.mpr hgap0.2.1) (sub_pos.mpr hgap0.1)) (by norm_num)
    apply (hf₁_mem t₀ ht₀_ab).2.2
    refine ⟨ε₀, hε₀, fun ε ⟨hε, hε_lt⟩ ↦ ?_⟩
    have hMin_lt : gMin t₀ < f₁ t₀ - ε := by
      have := min_le_right (gMax t₀ - f₁ t₀) (f₁ t₀ - gMin t₀); linarith [hε₀_def]
    have hMax_gt : f₁ t₀ + ε < gMax t₀ := by
      have := min_le_left (gMax t₀ - f₁ t₀) (f₁ t₀ - gMin t₀); linarith [hε₀_def]
    have hev : ∀ᶠ t' in 𝓝 t₀, t' ∈ Set.Ioo a b ∧
        f₁ t' ∈ Set.Ioo (f₁ t₀ - ε) (f₁ t₀ + ε) ∧
        gMin t' < f₁ t₀ - ε ∧ f₁ t₀ + ε < gMax t' :=
      Filter.Eventually.and (Ioo_mem_nhds ht₀_ab.1 ht₀_ab.2)
        (((hcont_f.continuousAt (Ioo_mem_nhds ht₀_cd.1 ht₀_cd.2)).eventually
            (Ioo_mem_nhds (by linarith) (by linarith))).and
          (((hcont_min.continuousAt (Ioo_mem_nhds ht₀_cd.1 ht₀_cd.2)).eventually
              (Iio_mem_nhds hMin_lt)).and
            ((hcont_max.continuousAt (Ioo_mem_nhds ht₀_cd.1 ht₀_cd.2)).eventually
              (Ioi_mem_nhds hMax_gt))))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun t' ht' ↦ ?_⟩
    simp only [Matrix.cons_val_zero] at ht'
    obtain ⟨ht'_ab, hf'_Ioo, hMin', hMax'⟩ := hball (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
    refine ⟨f₁ t', ⟨hf'_Ioo, (hf₁_mem t' ht'_ab).2.1⟩, fun y' ⟨hy'_Ioo, hy'_T⟩ ↦ ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy'_Ioo
    by_contra hne
    rcases (hgap t' ht'_ab).2.2 y' hy'_T hne with hle | hge <;> linarith [hy'_Ioo.1, hy'_Ioo.2]
  refine (hfin₁.union hfin₂).subset fun t ht ↦ ?_
  simp only [mem_ofPred_eq, not_forall] at ht
  obtain ⟨y, hyIcc, hfail⟩ := ht
  by_cases hyT : ![t, y] ∈ T
  · exact Or.inr ⟨y, hyIcc, hyT, fun h ↦ hfail ⟨fun _ ↦ h, fun hnot ↦ False.elim (hnot hyT)⟩⟩
  · exact Or.inl ⟨y, hyIcc, hyT, fun h ↦ hfail ⟨fun hm ↦ False.elim (hyT hm), fun _ ↦ h⟩⟩

/-- Definability of the finite sample set hitting `Bad_x` and every connected component of
`ℝ \ Bad_x`. -/
private lemma isDefinable_sampleSet {D : OMinimalStructure} {n : ℕ}
    {Bad : Set (Fin (n + 1) → ℝ)} (hBad : D.IsDefinable Bad) :
    D.IsDefinable {p : Fin (n + 1) → ℝ |
      p ∈ Bad ∨
      ((∀ u : ℝ, Fin.snoc (Fin.init p) u ∉ Bad) ∧ p (Fin.last n) = 0) ∨
      (∃ b : ℝ, Fin.snoc (Fin.init p) b ∈ Bad ∧
        (∀ u : ℝ, Fin.snoc (Fin.init p) u ∈ Bad → b ≤ u) ∧ p (Fin.last n) = b - 1) ∨
      (∃ b : ℝ, Fin.snoc (Fin.init p) b ∈ Bad ∧
        (∀ u : ℝ, Fin.snoc (Fin.init p) u ∈ Bad → u ≤ b) ∧ p (Fin.last n) = b + 1) ∨
      (∃ b₁ : ℝ, ∃ b₂ : ℝ, Fin.snoc (Fin.init p) b₁ ∈ Bad ∧ Fin.snoc (Fin.init p) b₂ ∈ Bad ∧
        b₁ < b₂ ∧ (∀ u : ℝ, (b₁ < u ∧ u < b₂) → Fin.snoc (Fin.init p) u ∉ Bad) ∧
        2 * p (Fin.last n) = b₁ + b₂)} := by
  have hx0 : D.IsDefinableMap Set.univ (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
    OMinimalStructure.isDef_map_init D n
  have ht0 : D.IsDefinableFun Set.univ (fun p : Fin (n + 1) → ℝ ↦ p (Fin.last n)) :=
    OMinimalStructure.isDef_fun_last D n
  have hB2 : D.IsDefinable {p : Fin (n + 1) → ℝ |
      (∀ u : ℝ, Fin.snoc (Fin.init p) u ∉ Bad) ∧ p (Fin.last n) = 0} :=
    OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_not <|
        OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc (OMinimalStructure.isDef_map_comp_init hx0)
            (OMinimalStructure.isDef_fun_last D _)) hBad)
      (OMinimalStructure.isDef_fun_eq ht0 (OMinimalStructure.isDef_fun_const D _ 0))
  have hB3 : D.IsDefinable {p : Fin (n + 1) → ℝ |
      ∃ b : ℝ, Fin.snoc (Fin.init p) b ∈ Bad ∧
        (∀ u : ℝ, Fin.snoc (Fin.init p) u ∈ Bad → b ≤ u) ∧ p (Fin.last n) = b - 1} :=
    OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_preimage_map
        (OMinimalStructure.isDef_map_snoc (OMinimalStructure.isDef_map_comp_init hx0)
          (OMinimalStructure.isDef_fun_last D _)) hBad) <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
          (OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init hx0)
              (OMinimalStructure.isDef_fun_last D _)) hBad)
          (OMinimalStructure.isDef_fun_le
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_last D _)))
        (OMinimalStructure.isDef_fun_eq
          (OMinimalStructure.isDef_fun_comp_init ht0)
          ((OMinimalStructure.isDef_fun_last D _).sub (OMinimalStructure.isDef_fun_const D _ 1)))
  have hB4 : D.IsDefinable {p : Fin (n + 1) → ℝ |
      ∃ b : ℝ, Fin.snoc (Fin.init p) b ∈ Bad ∧
        (∀ u : ℝ, Fin.snoc (Fin.init p) u ∈ Bad → u ≤ b) ∧ p (Fin.last n) = b + 1} :=
    OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_preimage_map
        (OMinimalStructure.isDef_map_snoc (OMinimalStructure.isDef_map_comp_init hx0)
          (OMinimalStructure.isDef_fun_last D _)) hBad) <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
          (OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init hx0)
              (OMinimalStructure.isDef_fun_last D _)) hBad)
          (OMinimalStructure.isDef_fun_le
            (OMinimalStructure.isDef_fun_last D _)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))))
        (OMinimalStructure.isDef_fun_eq
          (OMinimalStructure.isDef_fun_comp_init ht0)
          ((OMinimalStructure.isDef_fun_last D _).add (OMinimalStructure.isDef_fun_const D _ 1)))
  have hB5 : D.IsDefinable {p : Fin (n + 1) → ℝ |
      ∃ b₁ : ℝ, ∃ b₂ : ℝ, Fin.snoc (Fin.init p) b₁ ∈ Bad ∧ Fin.snoc (Fin.init p) b₂ ∈ Bad ∧
        b₁ < b₂ ∧ (∀ u : ℝ, (b₁ < u ∧ u < b₂) → Fin.snoc (Fin.init p) u ∉ Bad) ∧
        2 * p (Fin.last n) = b₁ + b₂} :=
    OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_exists <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init hx0)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))) hBad) <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init hx0)
            (OMinimalStructure.isDef_fun_last D _)) hBad) <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt
          (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_fun_last D _)) <|
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
          (OMinimalStructure.isDef_and
            (OMinimalStructure.isDef_fun_lt
              (OMinimalStructure.isDef_fun_comp_init <|
                OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
              (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_lt
              (OMinimalStructure.isDef_fun_last D _)
              (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))))
          (OMinimalStructure.isDef_not <| OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init hx0)
              (OMinimalStructure.isDef_fun_last D _)) hBad))
        (OMinimalStructure.isDef_fun_eq
          ((OMinimalStructure.isDef_fun_const D _ 2).mul
            (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init ht0))
          ((OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _)).add
            (OMinimalStructure.isDef_fun_last D _)))
  exact OMinimalStructure.isDef_or hBad <| OMinimalStructure.isDef_or hB2 <|
    OMinimalStructure.isDef_or hB3 <| OMinimalStructure.isDef_or hB4 hB5

/-! ### 3. Uniform Finiteness Theorems -/

/-- **1D-Fiber Uniform Finiteness for Any `Real.OMinimalStructure`**: if every 1-dimensional fiber
of a `D`-definable set `S ⊆ ℝ^{n+1}` is finite, then the fiber cardinalities are uniformly bounded.
-/
theorem OMinimalStructure.exists_uniform_card_bound_one {D : OMinimalStructure} :
    ∀ (n : ℕ) {S : Set (Fin (n + 1) → ℝ)}, D.IsDefinable S →
      (∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ S}.Finite) →
      ∃ L : ℕ, ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ S}.ncard ≤ L
  | 0, S, _, _ => by
    refine ⟨{y : ℝ | Fin.snoc (Fin.elim0 : Fin 0 → ℝ) y ∈ S}.ncard, fun x ↦ ?_⟩
    rw [Subsingleton.elim x Fin.elim0]
  | n + 1, S, hS, hfin => by
    let T : Set (Fin (n + 2) → ℝ) :=
      {w : Fin (n + 2) → ℝ | |w (Fin.last (n + 1))| < 1 ∧
        Fin.snoc (Fin.init w) (uncompactifyReal (w (Fin.last (n + 1)))) ∈ S}
    have hT_def : D.IsDefinable T := by
      let U : Set (Fin (n + 2) → ℝ) :=
        {w | -1 < w (Fin.last (n + 1)) ∧ w (Fin.last (n + 1)) < 1}
      have hU : D.IsDefinable U :=
        (OMinimalStructure.IsDefinable.const_lt_coord D (-1) (Fin.last (n + 1))).inter
          (OMinimalStructure.IsDefinable.coord_lt_const D (Fin.last (n + 1)) 1)
      have hden : D.IsDefinableFun U (fun w ↦ 1 - |w (Fin.last (n + 1))|) :=
        (OMinimalStructure.IsDefinableFun.const hU 1).sub
          (OMinimalStructure.IsDefinableFun.proj hU (Fin.last (n + 1))).abs
      have huncomp : D.IsDefinableFun U (fun w ↦ uncompactifyReal (w (Fin.last (n + 1)))) :=
        (OMinimalStructure.IsDefinableFun.proj hU (Fin.last (n + 1))).div hden
          (fun w hw ↦ by have habs : |w (Fin.last (n + 1))| < 1 := abs_lt.mpr hw; linarith)
      let f : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ :=
        Fin.lastCases (fun w ↦ uncompactifyReal (w (Fin.last (n + 1))))
          (fun i w ↦ w i.castSucc)
      have hf : ∀ j, D.IsDefinableFun U (f j) := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa only [f, Fin.lastCases_last] using huncomp
        · simpa only [f, Fin.lastCases_castSucc] using OMinimalStructure.IsDefinableFun.proj hU _
      refine (OMinimalStructure.isDef_preimage_fun_tuple hU hf hS).of_eq (Set.ext fun w ↦ ?_)
      have heq : (fun j ↦ f j w) =
          Fin.snoc (Fin.init w) (uncompactifyReal (w (Fin.last (n + 1)))) := funext fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [f, Fin.init]
      simp only [mem_ofPred_eq, T, U, abs_lt, heq]
    have hT_sub : ∀ (x : Fin n → ℝ) (t y : ℝ), Fin.snoc (Fin.snoc x t) y ∈ T → |y| < 1 :=
      fun x t y h ↦ by simpa only [T, mem_ofPred_eq, Fin.snoc_last] using h.1
    have hT_card : ∀ (x : Fin n → ℝ) (t : ℝ),
        {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ T}.Finite ∧
        {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ T}.ncard =
          {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ S}.ncard := fun x t ↦ by
      have hbij : Set.BijOn compactifyReal {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ S}
          {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ T} := by
        refine ⟨fun y hy ↦ ?_, fun y₁ _ y₂ _ h ↦ ?_, fun z hz ↦ ?_⟩
        · simp only [T, mem_ofPred_eq, Fin.snoc_last, Fin.init_snoc,
            uncompactifyReal_compactifyReal]
          exact ⟨abs_compactifyReal_lt_one y, hy⟩
        · simpa only [uncompactifyReal_compactifyReal] using congrArg uncompactifyReal h
        · simp only [T, mem_ofPred_eq, Fin.snoc_last, Fin.init_snoc] at hz
          exact ⟨uncompactifyReal z, hz.2, compactifyReal_uncompactifyReal hz.1⟩
      have hfinS := hfin (Fin.snoc x t)
      have hfinT : {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ T}.Finite :=
        hbij.image_eq ▸ hfinS.image compactifyReal
      refine ⟨hfinT, (Set.ncard_congr (fun y _ ↦ compactifyReal y)
        (fun y hy ↦ hbij.mapsTo hy) (fun y₁ y₂ hy₁ hy₂ h ↦ hbij.injOn hy₁ hy₂ h)
        (fun z hz ↦ ?_)).symm⟩
      obtain ⟨y, hy, rfl⟩ := hbij.surjOn hz
      exact ⟨y, hy, rfl⟩
    let Bad : Set (Fin (n + 1) → ℝ) := {p : Fin (n + 1) → ℝ |
      ¬ ∀ y : ℝ, (-1 ≤ y ∧ y ≤ 1) →
        (Fin.snoc p y ∈ T → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (0 < ε ∧ ε < ε₀) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t' : ℝ,
            (p (Fin.last n) - δ < t' ∧ t' < p (Fin.last n) + δ) →
            ∃! y' : ℝ, (y - ε < y' ∧ y' < y + ε) ∧
              Fin.snoc (Fin.snoc (Fin.init p) t') y' ∈ T) ∧
        (Fin.snoc p y ∉ T → ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ t' : ℝ, (p (Fin.last n) - δ < t' ∧ t' < p (Fin.last n) + δ) →
            ∀ y' : ℝ, (y - ε < y' ∧ y' < y + ε) →
              Fin.snoc (Fin.snoc (Fin.init p) t') y' ∉ T)}
    have hBad_def : D.IsDefinable Bad := isDefinable_badSet hT_def
    have hBad_fin : ∀ x : Fin n → ℝ, {t : ℝ | Fin.snoc x t ∈ Bad}.Finite := fun x ↦ by
      let Tx : Set (Fin 2 → ℝ) := {q : Fin 2 → ℝ | Fin.snoc (Fin.snoc x (q 0)) (q 1) ∈ T}
      have hTx_def : D.IsDefinable Tx :=
        OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDefinableMap_iff.mpr
                ⟨OMinimalStructure.IsDefinable.univ D 2,
                 fun i ↦ OMinimalStructure.isDef_fun_const D 2 (x i)⟩)
              (OMinimalStructure.isDef_fun_proj D 0))
            (OMinimalStructure.isDef_fun_proj D 1)) hT_def
      have hfin_Tx : ∀ t : ℝ, {y : ℝ | ![t, y] ∈ Tx}.Finite := fun t ↦ (hT_card x t).1
      have hsub_Tx : ∀ t y : ℝ, ![t, y] ∈ Tx → |y| < 1 := fun t y h ↦ hT_sub x t y h
      exact (finite_bad_locus hTx_def hfin_Tx hsub_Tx).subset fun t ht ↦ by
        simpa only [Bad, Tx, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using ht
    let Sample : Set (Fin (n + 1) → ℝ) := {p : Fin (n + 1) → ℝ |
      p ∈ Bad ∨
      ((∀ u : ℝ, Fin.snoc (Fin.init p) u ∉ Bad) ∧ p (Fin.last n) = 0) ∨
      (∃ b : ℝ, Fin.snoc (Fin.init p) b ∈ Bad ∧
        (∀ u : ℝ, Fin.snoc (Fin.init p) u ∈ Bad → b ≤ u) ∧ p (Fin.last n) = b - 1) ∨
      (∃ b : ℝ, Fin.snoc (Fin.init p) b ∈ Bad ∧
        (∀ u : ℝ, Fin.snoc (Fin.init p) u ∈ Bad → u ≤ b) ∧ p (Fin.last n) = b + 1) ∨
      (∃ b₁ : ℝ, ∃ b₂ : ℝ, Fin.snoc (Fin.init p) b₁ ∈ Bad ∧ Fin.snoc (Fin.init p) b₂ ∈ Bad ∧
        b₁ < b₂ ∧ (∀ u : ℝ, (b₁ < u ∧ u < b₂) → Fin.snoc (Fin.init p) u ∉ Bad) ∧
        2 * p (Fin.last n) = b₁ + b₂)}
    have hSample_def : D.IsDefinable Sample := isDefinable_sampleSet hBad_def
    have hSample_fin : ∀ x : Fin n → ℝ, {t : ℝ | Fin.snoc x t ∈ Sample}.Finite := fun x ↦ by
      let B : Set ℝ := {t : ℝ | Fin.snoc x t ∈ Bad}
      have hB_fin : B.Finite := hBad_fin x
      have hsub : {t : ℝ | Fin.snoc x t ∈ Sample} ⊆
          B ∪ {0} ∪ ((fun b ↦ b - 1) '' B) ∪ ((fun b ↦ b + 1) '' B) ∪
            Set.image2 (fun b₁ b₂ ↦ (b₁ + b₂) / 2) B B := by
        intro t ht
        simp only [Sample, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at ht
        rcases ht with h | ⟨_, h0⟩ | ⟨b, hb, _, hEq⟩ | ⟨b, hb, _, hEq⟩ |
            ⟨b₁, b₂, hb₁, hb₂, _, _, hEq⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
        · exact Or.inl (Or.inl (Or.inr ⟨b, hb, hEq.symm⟩))
        · exact Or.inl (Or.inr ⟨b, hb, hEq.symm⟩)
        · exact Or.inr ⟨b₁, hb₁, b₂, hb₂, by linarith⟩
      exact ((((hB_fin.union (Set.finite_singleton 0)).union (hB_fin.image _)).union
        (hB_fin.image _)).union (hB_fin.image2 _ hB_fin)).subset hsub
    let U : Set (Fin (n + 1) → ℝ) := {q : Fin (n + 1) → ℝ |
      ∃ t : ℝ, Fin.snoc (Fin.init q) t ∈ Sample ∧
        Fin.snoc (Fin.snoc (Fin.init q) t) (q (Fin.last n)) ∈ T}
    have hU_def : D.IsDefinable U :=
      OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_comp_init (OMinimalStructure.isDef_map_init D n))
            (OMinimalStructure.isDef_fun_last D (n + 1))) hSample_def)
        (OMinimalStructure.isDef_preimage_map
          (OMinimalStructure.isDef_map_snoc
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init (OMinimalStructure.isDef_map_init D n))
              (OMinimalStructure.isDef_fun_last D (n + 1)))
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D n))) hT_def)
    have hU_fin : ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ U}.Finite := fun x ↦ by
      have heq : {y : ℝ | Fin.snoc x y ∈ U} =
          ⋃ t ∈ {t : ℝ | Fin.snoc x t ∈ Sample}, {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ T} := by
        ext y; simp [U]
      rw [heq]
      exact (hSample_fin x).biUnion fun t _ ↦ (hT_card x t).1
    obtain ⟨L, hL⟩ := OMinimalStructure.exists_uniform_card_bound_one n hU_def hU_fin
    refine ⟨L, fun p ↦ ?_⟩
    let x : Fin n → ℝ := Fin.init p
    let t : ℝ := p (Fin.last n)
    have hp_eq : p = Fin.snoc x t := (Fin.snoc_init_self p).symm
    rw [hp_eq, ← (hT_card x t).2]
    have hex_s : ∃ s : ℝ, Fin.snoc x s ∈ Sample ∧
        {y : ℝ | Fin.snoc (Fin.snoc x t) y ∈ T}.ncard =
          {y : ℝ | Fin.snoc (Fin.snoc x s) y ∈ T}.ncard := by
      let B : Set ℝ := {u : ℝ | Fin.snoc x u ∈ Bad}
      have hB_fin : B.Finite := hBad_fin x
      by_cases htB : t ∈ B
      · exact ⟨t, Or.inl htB, rfl⟩
      · let fCard : ℝ → ℕ := fun u ↦ {y : ℝ | Fin.snoc (Fin.snoc x u) y ∈ T}.ncard
        have hloc : ∀ u ∈ Bᶜ, ∃ δ > 0, ∀ u' ∈ Set.Ioo (u - δ) (u + δ), fCard u' = fCard u := by
          intro u hu
          let TxRel : Set (ℝ × ℝ) := {pr | Fin.snoc (Fin.snoc x pr.1) pr.2 ∈ T}
          have hu' : ¬ Fin.snoc x u ∈ Bad := hu
          simp only [Bad, mem_ofPred_eq, not_not, Fin.snoc_last, Fin.init_snoc] at hu'
          exact eventually_ncard_eq_of_good (T := TxRel) (fun u' y h ↦ hT_sub x u' y h)
            (hT_card x u).1 (fun y hy ↦ by
              have h := hu' y hy
              exact ⟨fun hm ↦ let ⟨ε₀, hε₀, h1⟩ := h.1 hm
                ⟨ε₀, hε₀, fun ε hε hε' ↦ h1 ε ⟨hε, hε'⟩⟩, h.2⟩)
        by_cases hB_emp : B = ∅
        · refine ⟨0, ?_, ?_⟩
          · simp only [Sample, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
            exact Or.inr (Or.inl ⟨fun u hu ↦ by
              have : u ∈ B := hu; rw [hB_emp] at this; exact this, trivial⟩)
          · rcases le_total t 0 with hle | hle
            · exact const_on_Icc_of_locally_const hloc hle (fun u _ ↦ by simp [hB_emp])
            · exact (const_on_Icc_of_locally_const hloc hle (fun u _ ↦ by simp [hB_emp])).symm
        · let BF : Finset ℝ := hB_fin.toFinset
          have hBF_ne : BF.Nonempty := by
            obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hB_emp
            exact ⟨b, hB_fin.mem_toFinset.mpr hb⟩
          have hBF_mem : ∀ u, u ∈ BF ↔ u ∈ B := fun u ↦ hB_fin.mem_toFinset
          let bMin : ℝ := BF.min' hBF_ne
          let bMax : ℝ := BF.max' hBF_ne
          by_cases hlt_min : t < bMin
          · refine ⟨bMin - 1, ?_, ?_⟩
            · simp only [Sample, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
              exact Or.inr (Or.inr (Or.inl ⟨bMin,
                (hBF_mem bMin).mp (Finset.min'_mem BF hBF_ne),
                fun u hu ↦ Finset.min'_le BF u ((hBF_mem u).mpr hu), rfl⟩))
            · have hdisj : ∀ u, u < bMin → u ∈ Bᶜ := fun u hu hmem ↦
                not_le_of_gt hu (Finset.min'_le BF u ((hBF_mem u).mpr hmem))
              rcases le_total t (bMin - 1) with hle | hle
              · exact const_on_Icc_of_locally_const hloc hle
                  (fun u hu ↦ hdisj u (by linarith [hu.2]))
              · exact (const_on_Icc_of_locally_const hloc hle
                  (fun u hu ↦ hdisj u (by linarith [hu.2]))).symm
          · by_cases hgt_max : bMax < t
            · refine ⟨bMax + 1, ?_, ?_⟩
              · simp only [Sample, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bMax,
                  (hBF_mem bMax).mp (Finset.max'_mem BF hBF_ne),
                  fun u hu ↦ Finset.le_max' BF u ((hBF_mem u).mpr hu), rfl⟩)))
              · have hdisj : ∀ u, bMax < u → u ∈ Bᶜ := fun u hu hmem ↦
                  not_le_of_gt hu (Finset.le_max' BF u ((hBF_mem u).mpr hmem))
                rcases le_total t (bMax + 1) with hle | hle
                · exact const_on_Icc_of_locally_const hloc hle
                    (fun u hu ↦ hdisj u (by linarith [hu.1]))
                · exact (const_on_Icc_of_locally_const hloc hle
                    (fun u hu ↦ hdisj u (by linarith [hu.1]))).symm
            · let leftB := BF.filter (· < t)
              let rightB := BF.filter (t < ·)
              have hleft_ne : leftB.Nonempty := ⟨bMin, Finset.mem_filter.mpr
                ⟨Finset.min'_mem BF hBF_ne, lt_of_le_of_ne (not_lt.mp hlt_min)
                  (fun heq ↦ htB (heq ▸ (hBF_mem bMin).mp (Finset.min'_mem BF hBF_ne)))⟩⟩
              have hright_ne : rightB.Nonempty := ⟨bMax, Finset.mem_filter.mpr
                ⟨Finset.max'_mem BF hBF_ne, lt_of_le_of_ne (not_lt.mp hgt_max)
                  (fun heq ↦ htB (heq.symm ▸ (hBF_mem bMax).mp (Finset.max'_mem BF hBF_ne)))⟩⟩
              let b₁ := leftB.max' hleft_ne
              let b₂ := rightB.min' hright_ne
              have hb₁_mem : b₁ ∈ B :=
                (hBF_mem b₁).mp (Finset.mem_filter.mp (Finset.max'_mem leftB hleft_ne)).1
              have hb₁_lt : b₁ < t := (Finset.mem_filter.mp (Finset.max'_mem leftB hleft_ne)).2
              have hb₂_mem : b₂ ∈ B :=
                (hBF_mem b₂).mp (Finset.mem_filter.mp (Finset.min'_mem rightB hright_ne)).1
              have hb₂_gt : t < b₂ := (Finset.mem_filter.mp (Finset.min'_mem rightB hright_ne)).2
              have hdisj : ∀ u, (b₁ < u ∧ u < b₂) → u ∉ B := fun u ⟨hu1, hu2⟩ huB ↦ by
                rcases lt_trichotomy u t with hlt | rfl | hgt
                · exact not_le_of_gt hu1 (Finset.le_max' leftB u
                    (Finset.mem_filter.mpr ⟨(hBF_mem u).mpr huB, hlt⟩))
                · exact htB huB
                · exact not_le_of_gt hu2 (Finset.min'_le rightB u
                    (Finset.mem_filter.mpr ⟨(hBF_mem u).mpr huB, hgt⟩))
              refine ⟨(b₁ + b₂) / 2, ?_, ?_⟩
              · simp only [Sample, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b₁, b₂, hb₁_mem, hb₂_mem,
                  hb₁_lt.trans hb₂_gt, hdisj, by ring⟩)))
              · rcases le_total t ((b₁ + b₂) / 2) with hle | hle
                · exact const_on_Icc_of_locally_const hloc hle
                    (fun u hu ↦ hdisj u ⟨lt_of_lt_of_le hb₁_lt hu.1,
                      lt_of_le_of_lt hu.2 (by linarith)⟩)
                · exact (const_on_Icc_of_locally_const hloc hle
                    (fun u hu ↦ hdisj u ⟨lt_of_lt_of_le (by linarith) hu.1,
                      lt_of_le_of_lt hu.2 hb₂_gt⟩)).symm
    obtain ⟨s, hs_mem, hcard_eq⟩ := hex_s
    rw [hcard_eq]
    have hsub : {y : ℝ | Fin.snoc (Fin.snoc x s) y ∈ T} ⊆ {y : ℝ | Fin.snoc x y ∈ U} :=
      fun y hy ↦ by
        simp only [U, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]; exact ⟨s, hs_mem, hy⟩
    exact (Set.ncard_le_ncard hsub (hU_fin x)).trans (hL x)

/-- **Multi-Dimensional Uniform Finiteness for Any `Real.OMinimalStructure`**: if every fiber
`{y : Fin m → ℝ | Fin.append x y ∈ S}` of a `D`-definable set `S ⊆ ℝ^{n+m}` is finite, then the
fiber cardinalities are uniformly bounded. -/
theorem OMinimalStructure.exists_uniform_card_bound {D : OMinimalStructure} :
    ∀ {n : ℕ} (m : ℕ) {S : Set (Fin (n + m) → ℝ)}, D.IsDefinable S →
      (∀ x : Fin n → ℝ, {y : Fin m → ℝ | Fin.append x y ∈ S}.Finite) →
      ∃ L : ℕ, ∀ x : Fin n → ℝ, {y : Fin m → ℝ | Fin.append x y ∈ S}.ncard ≤ L
  | n, 0, S, _, _ => ⟨1, fun x ↦ by
      have hsub : {y : Fin 0 → ℝ | Fin.append x y ∈ S}.Subsingleton :=
        fun a _ b _ ↦ Subsingleton.elim a b
      rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩ <;> simp [h]⟩
  | n, m + 1, S, hS, hfin => by
    let S₁ : Set (Fin (n + m) → ℝ) := {z | ∃ t : ℝ, Fin.snoc z t ∈ S}
    have hS₁ : D.IsDefinable S₁ := hS.exists_snoc
    have hfin₁ : ∀ x : Fin n → ℝ, {y : Fin m → ℝ | Fin.append x y ∈ S₁}.Finite := fun x ↦ by
      have hsub : {y : Fin m → ℝ | Fin.append x y ∈ S₁} ⊆
          Fin.init '' {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} := by
        rintro y ⟨t, ht⟩
        refine ⟨Fin.snoc y t, ?_, by simp⟩
        change Fin.append x (Fin.snoc y t) ∈ S
        rwa [fin_append_snoc]
      exact ((hfin x).image Fin.init).subset hsub
    have hfin₂ : ∀ z : Fin (n + m) → ℝ, {t : ℝ | Fin.snoc z t ∈ S}.Finite := fun z ↦ by
      let x : Fin n → ℝ := fun i ↦ z (Fin.castAdd m i)
      let y : Fin m → ℝ := fun j ↦ z (Fin.natAdd n j)
      have hz : Fin.append x y = z := by
        ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp [x, y]
      have hsub : {t : ℝ | Fin.snoc z t ∈ S} ⊆
          (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) ''
            {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} := by
        intro t ht
        refine ⟨Fin.snoc y t, ?_, by simp⟩
        change Fin.append x (Fin.snoc y t) ∈ S
        rw [fin_append_snoc, hz]; exact ht
      exact ((hfin x).image _).subset hsub
    obtain ⟨L₁, hL₁⟩ := OMinimalStructure.exists_uniform_card_bound m hS₁ hfin₁
    obtain ⟨L₂, hL₂⟩ := OMinimalStructure.exists_uniform_card_bound_one (n + m) hS hfin₂
    refine ⟨L₁ * L₂, fun x ↦ ?_⟩
    classical
    let fiberImg (y : Fin m → ℝ) : Set (Fin (m + 1) → ℝ) :=
      (fun t : ℝ ↦ Fin.snoc y t) '' {t : ℝ | Fin.snoc (Fin.append x y) t ∈ S}
    have hcov : {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} ⊆
        ⋃ y ∈ {y : Fin m → ℝ | Fin.append x y ∈ S₁}, fiberImg y := by
      intro w hw
      have hw' : Fin.snoc (Fin.append x (Fin.init w)) (w (Fin.last m)) ∈ S := by
        rw [← fin_append_snoc, Fin.snoc_init_self]; exact hw
      exact Set.mem_iUnion₂.mpr ⟨Fin.init w, ⟨w (Fin.last m), hw'⟩, w (Fin.last m), hw',
        Fin.snoc_init_self w⟩
    have hfinY := hfin₁ x
    let YF : Finset (Fin m → ℝ) := hfinY.toFinset
    have hcovF : {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S} ⊆
        ⋃ y ∈ YF, fiberImg y :=
      fun w hw ↦ by
        obtain ⟨y, hy, hw'⟩ := Set.mem_iUnion₂.mp (hcov hw)
        exact Set.mem_iUnion₂.mpr ⟨y, hfinY.mem_toFinset.mpr hy, hw'⟩
    have hsum_le : ∀ (s : Finset (Fin m → ℝ)),
        (⋃ y ∈ s, fiberImg y).ncard ≤ ∑ y ∈ s, (fiberImg y).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hfinU : (⋃ y ∈ YF, fiberImg y).Finite :=
      YF.finite_toSet.biUnion fun y _ ↦ (hfin₂ (Fin.append x y)).image _
    calc {w : Fin (m + 1) → ℝ | Fin.append x w ∈ S}.ncard
        ≤ (⋃ y ∈ YF, fiberImg y).ncard := Set.ncard_le_ncard hcovF hfinU
      _ ≤ ∑ y ∈ YF, (fiberImg y).ncard := hsum_le YF
      _ ≤ ∑ _y ∈ YF, L₂ := Finset.sum_le_sum fun y _ ↦
          (Set.ncard_image_le (hfin₂ (Fin.append x y))).trans (hL₂ (Fin.append x y))
      _ = YF.card * L₂ := by simp
      _ ≤ L₁ * L₂ := by
          apply Nat.mul_le_mul_right
          have hcard : YF.card = {y : Fin m → ℝ | Fin.append x y ∈ S₁}.ncard := by
            rw [← Set.ncard_coe_finset YF]; congr 1; ext y; exact hfinY.mem_toFinset
          exact hcard.symm ▸ hL₁ x

/-! ### 4. Uniform Interval Complexity and Strong O-Minimality -/

/-- A subset `S ⊆ ℝ` with finite frontier `frontier S` of cardinality `≤ B` has interval complexity
at most `B + 1`. -/
private lemma hasIntervalComplexityLe_of_frontier_ncard_le {S : Set ℝ} {B : ℕ}
    (hfin : (frontier S).Finite) (hcard : (frontier S).ncard ≤ B) :
    S.HasIntervalComplexityLe (B + 1) := by
  classical
  let F : Finset ℝ := hfin.toFinset
  have hF_mem : ∀ x, x ∈ F ↔ x ∈ frontier S := fun x ↦ hfin.mem_toFinset
  have hF_card : F.card ≤ B := by
    have : F.card = (frontier S).ncard := by
      rw [← Set.ncard_coe_finset F]; congr 1; ext x; exact hF_mem x
    exact this ▸ hcard
  let P : Set ℝ := S ∩ frontier S
  have hP_le : P.encard ≤ B + 1 := by
    calc P.encard ≤ (frontier S).encard := Set.encard_le_encard Set.inter_subset_right
      _ = (frontier S).ncard := hfin.encard_eq_coe_toFinset_card.trans (by
          rw [Set.ncard_eq_toFinset_card _ hfin])
      _ ≤ B := Nat.cast_le.mpr hcard
      _ ≤ B + 1 := Nat.cast_le.mpr (Nat.le_succ B)
  let L : List ℝ := F.sort (· ≤ ·)
  have hL_len : L.length = F.card := F.length_sort (· ≤ ·)
  have hL_le : L.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := F.sort_nodup (· ≤ ·)
  have hL_lt : ∀ (a b : Fin L.length), a.1 < b.1 → L.get a < L.get b := fun a b hab ↦
    lt_of_le_of_ne (List.pairwise_iff_get.mp hL_le a b hab) fun heq ↦
      ne_of_lt hab (congrArg Fin.val ((List.nodup_iff_injective_get.mp hL_nodup) heq))
  have hL_mono : ∀ (a b : Fin L.length), a.1 ≤ b.1 → L.get a ≤ L.get b := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with heq | hlt
    · exact le_of_eq (congrArg L.get (Fin.ext heq))
    · exact (hL_lt a b hlt).le
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ frontier S := fun x ↦ by rw [Finset.mem_sort, hF_mem]
  let compInt : Fin (L.length + 1) → Set ℝ := fun i ↦
    if h0 : L.length = 0 then Set.univ
    else if hi0 : i.1 = 0 then Set.Iio (L.get ⟨0, Nat.pos_of_ne_zero h0⟩)
    else if hil : i.1 = L.length then
      Set.Ioi (L.get ⟨L.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos⟩)
    else Set.Ioo (L.get ⟨i.1 - 1, by omega⟩) (L.get ⟨i.1, by omega⟩)
  have hcomp_open : ∀ i, (compInt i).IsOpenIntervalOrRay := fun i ↦ by
    dsimp only [compInt]; split_ifs
    · exact .univ
    · exact .Iio _
    · exact .Ioi _
    · exact .Ioo _ _
  have hcomp_conn : ∀ i, IsConnected (compInt i) := fun i ↦ by
    dsimp only [compInt]; split_ifs with h0 hi0 hil
    · exact isConnected_univ
    · exact isConnected_Iio
    · exact isConnected_Ioi
    · exact isConnected_Ioo (hL_lt ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩ (by dsimp; omega))
  have hcomp_disj : ∀ i, Disjoint (compInt i) (frontier S) := fun i ↦ by
    rw [Set.disjoint_left]
    intro x hx hxF
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hL_mem x).mpr hxF)
    dsimp only [compInt] at hx
    split_ifs at hx with h0 hi0 hil
    · exact absurd j.2 (by omega)
    · subst hj
      exact not_lt_of_ge (hL_mono ⟨0, Nat.pos_of_ne_zero h0⟩ j (by dsimp; omega)) hx
    · subst hj
      exact not_lt_of_ge (hL_mono j ⟨L.length - 1, by omega⟩ (by dsimp; omega)) hx
    · subst hj
      rcases lt_or_ge j.1 i.1 with hlt | hge
      · exact not_lt_of_ge (hL_mono j ⟨i.1 - 1, by omega⟩ (by dsimp; omega)) hx.1
      · exact not_lt_of_ge (hL_mono ⟨i.1, by omega⟩ j (by dsimp; omega)) hx.2
  have hcomp_cover : ∀ x ∉ frontier S, ∃ i, x ∈ compInt i := fun x hxF ↦ by
    by_cases h0 : L.length = 0
    · exact ⟨⟨0, by omega⟩, by simp [compInt, h0]⟩
    · have hne : ∀ j : Fin L.length, x ≠ L.get j := fun j heq ↦
        hxF ((hL_mem x).mp (heq ▸ List.get_mem L j))
      let rightIdx : Finset (Fin L.length) := Finset.univ.filter (fun j ↦ x < L.get j)
      by_cases hr : rightIdx.Nonempty
      · let j₀ := rightIdx.min' hr
        have hj₀_gt : x < L.get j₀ := (Finset.mem_filter.mp (Finset.min'_mem rightIdx hr)).2
        by_cases hj0 : j₀.1 = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          have heq : j₀ = ⟨0, Nat.pos_of_ne_zero h0⟩ := Fin.ext hj0
          simp only [compInt, h0, ↓reduceDIte, Set.mem_Iio]
          rwa [← heq]
        · refine ⟨⟨j₀.1, by omega⟩, ?_⟩
          have hil : j₀.1 ≠ L.length := ne_of_lt j₀.2
          simp only [compInt, h0, hj0, hil, ↓reduceDIte, Set.mem_Ioo]
          refine ⟨?_, hj₀_gt⟩
          have hprev_not : (⟨j₀.1 - 1, by omega⟩ : Fin L.length) ∉ rightIdx := fun hmem ↦ by
            have hle := Finset.min'_le rightIdx ⟨j₀.1 - 1, by omega⟩ hmem
            change j₀.1 ≤ j₀.1 - 1 at hle; omega
          have hle : L.get ⟨j₀.1 - 1, by omega⟩ ≤ x := by simpa [rightIdx] using hprev_not
          exact lt_of_le_of_ne hle (hne _).symm
      · refine ⟨⟨L.length, Nat.lt_succ_self _⟩, ?_⟩
        simp only [compInt, h0, ↓reduceDIte, Set.mem_Ioi]
        have hlast_not :
            (⟨L.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos⟩ : Fin L.length) ∉
              rightIdx := fun hmem ↦ hr ⟨_, hmem⟩
        have hle : L.get ⟨L.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos⟩ ≤ x := by
          simpa [rightIdx] using hlast_not
        exact lt_of_le_of_ne hle (hne _).symm
  have hcomp_dich : ∀ i, compInt i ⊆ S ∨ Disjoint (compInt i) S := fun i ↦ by
    by_cases hne : (compInt i ∩ S).Nonempty
    · left
      intro y hy
      by_contra hyS
      have hsplit : compInt i ⊆ interior S ∪ interior Sᶜ := fun z hz ↦ by
        have hzf : z ∉ frontier S := Set.disjoint_left.mp (hcomp_disj i) hz
        by_cases hzS : z ∈ S
        · exact Or.inl (by by_contra hni; exact hzf ⟨subset_closure hzS, hni⟩)
        · exact Or.inr (by
            by_contra hni
            have hcl : z ∈ closure S := by
              rw [closure_eq_compl_interior_compl]; exact hni
            exact hzf ⟨hcl, fun hi ↦ hzS (interior_subset hi)⟩)
      have h1 : (compInt i ∩ interior S).Nonempty := by
        obtain ⟨z, hz1, hz2⟩ := hne
        have hzf : z ∉ frontier S := Set.disjoint_left.mp (hcomp_disj i) hz1
        exact ⟨z, hz1, by by_contra hni; exact hzf ⟨subset_closure hz2, hni⟩⟩
      have h2 : (compInt i ∩ interior Sᶜ).Nonempty := by
        have hyf : y ∉ frontier S := Set.disjoint_left.mp (hcomp_disj i) hy
        refine ⟨y, hy, ?_⟩
        by_contra hni
        have hcl : y ∈ closure S := by rw [closure_eq_compl_interior_compl]; exact hni
        exact hyf ⟨hcl, fun hi ↦ hyS (interior_subset hi)⟩
      obtain ⟨z, _, hz1, hz2⟩ := (hcomp_conn i).isPreconnected (interior S) (interior Sᶜ)
        isOpen_interior isOpen_interior hsplit h1 h2
      exact interior_subset hz2 (interior_subset hz1)
    · right
      rw [Set.disjoint_iff_inter_eq_empty]
      exact Set.not_nonempty_iff_eq_empty.mp hne
  let ℐ : Set (Set ℝ) := (fun i : Fin (L.length + 1) ↦ compInt i) '' {i | compInt i ⊆ S}
  have hℐ_le : ℐ.encard ≤ B + 1 := by
    calc ℐ.encard ≤ ({i : Fin (L.length + 1) | compInt i ⊆ S}).encard := Set.encard_image_le _ _
      _ ≤ (Set.univ : Set (Fin (L.length + 1))).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = L.length + 1 := by simp [ENat.card_eq_coe_fintype_card]
      _ = F.card + 1 := by rw [hL_len]
      _ ≤ B + 1 := by exact_mod_cast Nat.add_le_add_right hF_card 1
  refine ⟨P, ℐ, hP_le, hℐ_le, fun I ⟨i, _, hi⟩ ↦ hi ▸ hcomp_open i, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_union, Set.mem_sUnion, P, ℐ, Set.mem_inter_iff, Set.mem_image]
  constructor
  · intro hxS
    by_cases hxF : x ∈ frontier S
    · exact Or.inl ⟨hxS, hxF⟩
    · obtain ⟨i, hxi⟩ := hcomp_cover x hxF
      rcases hcomp_dich i with hsub | hdisj
      · exact Or.inr ⟨compInt i, ⟨i, hsub, rfl⟩, hxi⟩
      · exact False.elim (Set.disjoint_left.mp hdisj hxi hxS)
  · rintro (⟨hxS, _⟩ | ⟨I, ⟨i, hsub, rfl⟩, hxi⟩)
    · exact hxS
    · exact hsub hxi

/-- **Uniform Interval Complexity** for any `Real.OMinimalStructure`: every definable parameter
family `S ⊆ ℝ^{n+1}` has uniformly bounded interval complexity on all 1-dimensional fibers. -/
theorem OMinimalStructure.exists_uniform_intervalComplexity {D : OMinimalStructure} {n : ℕ}
    {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S) :
    ∃ K : ℕ, ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ S}.HasIntervalComplexityLe K := by
  let Fr : Set (Fin (n + 1) → ℝ) := {p : Fin (n + 1) → ℝ |
    (∀ ε : ℝ, 0 < ε → ∃ y' : ℝ, (p (Fin.last n) - ε < y' ∧ y' < p (Fin.last n) + ε) ∧
      Fin.snoc (Fin.init p) y' ∈ S) ∧
    (∀ ε : ℝ, 0 < ε → ∃ y' : ℝ, (p (Fin.last n) - ε < y' ∧ y' < p (Fin.last n) + ε) ∧
      Fin.snoc (Fin.init p) y' ∉ S)}
  have hFr_def : D.IsDefinable Fr :=
    OMinimalStructure.isDef_and
      (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
        OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
          (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
              OMinimalStructure.isDef_fun_last D n)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_init D n)
              (OMinimalStructure.isDef_fun_last D _)) hS))
      (OMinimalStructure.isDef_forall <| OMinimalStructure.isDef_imp
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ 0)
          (OMinimalStructure.isDef_fun_last D _)) <|
        OMinimalStructure.isDef_exists <| OMinimalStructure.isDef_and
          (isDef_Ioo
          (OMinimalStructure.isDef_fun_comp_init <| OMinimalStructure.isDef_fun_comp_init <|
              OMinimalStructure.isDef_fun_last D n)
            (OMinimalStructure.isDef_fun_comp_init (OMinimalStructure.isDef_fun_last D _))
            (OMinimalStructure.isDef_fun_last D _))
          (OMinimalStructure.isDef_not <| OMinimalStructure.isDef_preimage_map
            (OMinimalStructure.isDef_map_snoc
              (OMinimalStructure.isDef_map_comp_init <| OMinimalStructure.isDef_map_comp_init <|
                OMinimalStructure.isDef_map_init D n)
              (OMinimalStructure.isDef_fun_last D _)) hS))
  have hFr_eq : ∀ x : Fin n → ℝ,
      {y : ℝ | Fin.snoc x y ∈ Fr} = frontier {y : ℝ | Fin.snoc x y ∈ S} := by
    intro x; ext y
    simp only [Fr, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, frontier, Set.mem_sdiff,
      Metric.mem_closure_iff, Real.dist_eq, abs_lt, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun ε hε ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
      · obtain ⟨y', hy', hS'⟩ := h1 ε hε
        exact ⟨y', hS', by linarith [hy'.1], by linarith [hy'.2]⟩
      · obtain ⟨y', hy', hS'⟩ := h2 ε hε
        exact hS' (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩))
    · rintro ⟨hcl, hni⟩
      refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
      · obtain ⟨y', hS', hy'⟩ := hcl ε hε
        exact ⟨y', ⟨by linarith [hy'.2], by linarith [hy'.1]⟩, hS'⟩
      · by_contra hnone; push Not at hnone
        apply hni
        refine ⟨ε, hε, fun y' hy' ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
        exact hnone y' ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hFr_fin : ∀ x : Fin n → ℝ, {y : ℝ | Fin.snoc x y ∈ Fr}.Finite := fun x ↦ by
    rw [hFr_eq x]
    have h1 := (OMinimalStructure.isDef_fiber_const hS x).isFiniteUnionOfPointsAndIntervals_fin_one
    have hset : {t : ℝ | ![t] ∈ {v : Fin 1 → ℝ | Fin.snoc x (v 0) ∈ S}} =
        {y : ℝ | Fin.snoc x y ∈ S} := by ext t; simp
    rw [hset] at h1
    exact h1.finite_frontier
  obtain ⟨B, hB⟩ := OMinimalStructure.exists_uniform_card_bound_one n hFr_def hFr_fin
  refine ⟨B + 1, fun x ↦ ?_⟩
  have hfin : (frontier {y : ℝ | Fin.snoc x y ∈ S}).Finite := hFr_eq x ▸ hFr_fin x
  have hcard : (frontier {y : ℝ | Fin.snoc x y ∈ S}).ncard ≤ B := hFr_eq x ▸ hB x
  exact hasIntervalComplexityLe_of_frontier_ncard_le hfin hcard

/-- **Strong O-Minimality for Any Real Expansion Contained in an `OMinimalStructure`**:
every `Real.FunctionFamily` expanded by a `Real.OMinimalStructure` `D` is strongly o-minimal, so
every linearly ordered model elementarily equivalent to `(ℝ, F)` is o-minimal. -/
theorem isStronglyOMinimal_realExpansion_of_isExpansion {D : OMinimalStructure}
    {F : FunctionFamily} (hExp : D.IsExpansion F) :
    (realExpansion F).IsStronglyOMinimal ℝ := by
  rw [FirstOrder.Language.isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn]
  intro n φ
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
      invFun := Fin.lastCases (Sum.inr 0) Sum.inl
      left_inv := fun p ↦ by
        rcases p with i | j
        · simp
        · obtain rfl : j = 0 := Subsingleton.elim j 0; simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  let S : Set (Fin (n + 1) → ℝ) := {w | φ.Realize (w ∘ e)}
  have hS_def : D.IsDefinable S := by
    have hdef : (∅ : Set ℝ).Definable (realExpansion F) S :=
      Set.empty_definable_iff.mpr ⟨φ.relabel e, Set.ext fun w ↦ by
        simp only [S, mem_ofPred_eq, Formula.realize_relabel]⟩
    exact isDefinable_of_definable_realExpansion
      (fun hQF ↦ OMinimalStructure.isDefinable_of_isQFDefinableIn hExp hQF) hdef
  obtain ⟨K, hK⟩ := OMinimalStructure.exists_uniform_intervalComplexity hS_def
  refine ⟨K, fun a ↦ ?_⟩
  have heq : {y : ℝ | φ.Realize (Sum.elim a ![y])} = {y : ℝ | Fin.snoc a y ∈ S} := by
    ext y
    simp only [S, mem_ofPred_eq]
    refine Eq.to_iff (congrArg φ.Realize (funext fun p ↦ ?_))
    rcases p with i | j
    · simp [e]
    · obtain rfl : j = 0 := Subsingleton.elim j 0; simp [e]
  rw [heq]
  exact hK a

end Real
