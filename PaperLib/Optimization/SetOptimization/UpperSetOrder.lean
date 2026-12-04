module

public import PaperLib.Optimization.SetOptimization.Gerstewitz
public import PaperLib.Optimization.Multiobjective.SetOrder
public import Mathlib.Order.Zorn

/-!
# Maximal Elements and Strict Upper Set Less Relation

This module develops cone-maximal and weakly cone-maximal elements of subsets of ordered real
topological vector spaces, together with Kuroiwa's strict upper set less relation relative to a
proper convex cone `K : ProperCone ℝ E`, reusing `PaperLib.Multiobjective.SetLeU` and
`PaperLib.ProperCone.ConeLe`:

1. **Cone-maximal and weakly maximal sets**: `ProperCone.maxSet` (`z ∈ C` with
   `∀ y ∈ C, y - z ∈ K → y = z`, equivalently `({z} + (K : Set E)) ∩ C = {z}`) and
   `ProperCone.wMaxSet` (`z ∈ C` with `∀ y ∈ C, y - z ∉ interior (K : Set E)`, equivalently
   `({z} + interior (K : Set E)) ∩ C = ∅`), with inclusion `maxSet_subset_wMaxSet` when
   `K ≠ ⊤` in a nontrivial topological vector space.
2. **Strict upper set less relation and `SetLeU` bridges**: `ProperCone.strictUpperSetLess`
   (`C ⊆ D - interior (K : Set E)`), implication `strictUpperSetLess_imp_setLeU` to
   `PaperLib.Multiobjective.SetLeU (K : Set E) C D`, and mixed transitivity combinations with
   `PaperLib.Multiobjective.SetLeU`.
3. **Compactness attainment and maximal-element generation**: when `C : Set E` is compact in a
   Hausdorff real topological vector space and `K : ProperCone ℝ E` is salient (`K.IsSalient`),
   Zorn's lemma yields a maximal majorant in `K.maxSet C` for every point of `C`
   (`exists_mem_maxSet_sub_mem`), nonemptiness of `K.maxSet C` for nonempty compact `C`
   (`nonempty_maxSet`), and the exact cone-subtraction identity
   `C - (K : Set E) = K.maxSet C - (K : Set E)` (`sub_cone_eq_maxSet_sub_cone`), together with
   finite-set specializations and monotonicity of `C ↦ sSup ((K.gerstewitz e) '' C)` under
   `PaperLib.Multiobjective.SetLeU (K : Set E)` (`sSup_gerstewitz_mono_of_setLeU`).
4. **Planar orthant witnesses**: explicit identification of `maxSet` and `strictUpperSetLess` on
   `ProperCone.nonnegOrthant (Fin 2)` and sharpness of salience on `⊤`.

## Main declarations

- `ProperCone.maxSet`, `ProperCone.maxSet_def`, `ProperCone.mem_maxSet_iff`,
  `ProperCone.mem_maxSet_iff_inter_eq`, `ProperCone.maxSet_subset`.
- `ProperCone.wMaxSet`, `ProperCone.wMaxSet_def`, `ProperCone.mem_wMaxSet_iff`,
  `ProperCone.mem_wMaxSet_iff_disjoint`, `ProperCone.wMaxSet_subset`,
  `ProperCone.maxSet_subset_wMaxSet`.
- `ProperCone.strictUpperSetLess`, `ProperCone.strictUpperSetLess_def`,
  `ProperCone.strictUpperSetLess_iff`, `ProperCone.strictUpperSetLess_imp_setLeU`,
  `ProperCone.strictUpperSetLess_trans_setLeU`, `ProperCone.setLeU_trans_strictUpperSetLess`.
- `ProperCone.exists_mem_maxSet_sub_mem`, `ProperCone.nonempty_maxSet`,
  `ProperCone.sub_cone_eq_maxSet_sub_cone`, `ProperCone.sub_cone_eq_maxSet_sub_cone_of_finite`,
  `ProperCone.sSup_gerstewitz_mono_of_setLeU`.
- `ProperCone.maxSet_nonnegOrthant_finTwo_pair`,
  `ProperCone.strictUpperSetLess_nonnegOrthant_finTwo`, `ProperCone.maxSet_top_eq_empty`.
-/

@[expose] public section

open scoped Pointwise

namespace ProperCone

/-! ### Cone-Maximal and Weakly Cone-Maximal Elements -/

section MaxSets

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- The set of `K`-maximal elements of `C : Set E`: points `z ∈ C` such that no `y ∈ C`
distinct from `z` satisfies `y - z ∈ K`. -/
def maxSet (K : ProperCone ℝ E) (C : Set E) : Set E :=
  {z ∈ C | ∀ y ∈ C, y - z ∈ K → y = z}

/-- Definitional equality for `ProperCone.maxSet`. -/
lemma maxSet_def (K : ProperCone ℝ E) (C : Set E) :
    K.maxSet C = {z ∈ C | ∀ y ∈ C, y - z ∈ K → y = z} := rfl

/-- Membership characterization for `ProperCone.maxSet`. -/
@[simp, grind =] lemma mem_maxSet_iff {K : ProperCone ℝ E} {C : Set E} {z : E} :
    z ∈ K.maxSet C ↔ z ∈ C ∧ ∀ y ∈ C, y - z ∈ K → y = z := .rfl

/-- Equivalent intersection characterization `({z} + K) ∩ C = {z}` for `ProperCone.maxSet`. -/
theorem mem_maxSet_iff_inter_eq {K : ProperCone ℝ E} {C : Set E} {z : E} :
    z ∈ K.maxSet C ↔ (({z} + (K : Set E)) ∩ C) = {z} := by
  rw [mem_maxSet_iff]
  refine ⟨fun ⟨hzC, hmax⟩ ↦ ?_, fun hinter ↦ ?_⟩
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_add, Set.mem_singleton_iff, exists_eq_left,
      SetLike.mem_coe]
    refine ⟨fun ⟨⟨k, hk, hzk⟩, hyC⟩ ↦ hmax y hyC (by rw [← hzk, add_sub_cancel_left]; exact hk),
      fun hyz ↦ ⟨⟨0, K.zero_mem, by simp [hyz]⟩, hyz ▸ hzC⟩⟩
  · have hz_in : z ∈ ({z} + (K : Set E)) ∩ C := by
      rw [hinter]
      exact Set.mem_singleton z
    refine ⟨hz_in.2, fun y hyC hyz ↦ ?_⟩
    have hy_in : y ∈ ({z} + (K : Set E)) ∩ C :=
      ⟨⟨z, Set.mem_singleton z, y - z, hyz, add_sub_cancel z y⟩, hyC⟩
    rw [hinter, Set.mem_singleton_iff] at hy_in
    exact hy_in

/-- `K.maxSet C` is a subset of `C`. -/
theorem maxSet_subset (K : ProperCone ℝ E) (C : Set E) : K.maxSet C ⊆ C :=
  fun _ hz ↦ hz.1

/-- The set of weakly `K`-maximal elements of `C : Set E`: points `z ∈ C` such that no
`y ∈ C` satisfies `y - z ∈ interior (K : Set E)`. -/
def wMaxSet (K : ProperCone ℝ E) (C : Set E) : Set E :=
  {z ∈ C | ∀ y ∈ C, y - z ∉ interior (K : Set E)}

/-- Definitional equality for `ProperCone.wMaxSet`. -/
lemma wMaxSet_def (K : ProperCone ℝ E) (C : Set E) :
    K.wMaxSet C = {z ∈ C | ∀ y ∈ C, y - z ∉ interior (K : Set E)} := rfl

/-- Membership characterization for `ProperCone.wMaxSet`. -/
@[simp, grind =] lemma mem_wMaxSet_iff {K : ProperCone ℝ E} {C : Set E} {z : E} :
    z ∈ K.wMaxSet C ↔ z ∈ C ∧ ∀ y ∈ C, y - z ∉ interior (K : Set E) := .rfl

/-- Equivalent disjointness characterization `({z} + interior K) ∩ C = ∅` for
`ProperCone.wMaxSet`. -/
theorem mem_wMaxSet_iff_disjoint {K : ProperCone ℝ E} {C : Set E} {z : E} (hzC : z ∈ C) :
    z ∈ K.wMaxSet C ↔ (({z} + interior (K : Set E)) ∩ C) = ∅ := by
  rw [mem_wMaxSet_iff]
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hdisj ↦ ⟨hzC, fun y hyC hyz ↦ ?_⟩⟩
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_add, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨k, hk, rfl⟩ hyC
    have hsub : (z + k) - z ∈ interior (K : Set E) := by simpa using hk
    exact hw (z + k) hyC hsub
  · have hy_in : y ∈ ({z} + interior (K : Set E)) ∩ C :=
      ⟨⟨z, Set.mem_singleton z, y - z, hyz, add_sub_cancel z y⟩, hyC⟩
    rw [hdisj] at hy_in
    exact hy_in

/-- `K.wMaxSet C` is a subset of `C`. -/
theorem wMaxSet_subset (K : ProperCone ℝ E) (C : Set E) : K.wMaxSet C ⊆ C :=
  fun _ hz ↦ hz.1

/-- When `K ≠ ⊤` in a topological vector space, every `K`-maximal element is weakly
`K`-maximal. -/
theorem maxSet_subset_wMaxSet [ContinuousSMul ℝ E]
    {K : ProperCone ℝ E} (hK : K ≠ ⊤) (C : Set E) :
    K.maxSet C ⊆ K.wMaxSet C := by
  intro z ⟨hzC, hmax⟩
  refine ⟨hzC, fun y hyC hyz ↦ ?_⟩
  have heq := hmax y hyC (interior_subset hyz)
  subst heq
  rw [sub_self] at hyz
  apply hK
  ext w
  simp only [ClosedSubmodule.mem_top, iff_true]
  have h0_nhds : (K : Set E) ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.mp hyz
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • w) Filter.atTop (nhds (0 : E)) := by
    simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
  have hev : ∀ᶠ t : ℝ in Filter.atTop, t⁻¹ • w ∈ (K : Set E) := htend.eventually h0_nhds
  rw [Filter.eventually_atTop] at hev
  obtain ⟨a, ha⟩ := hev
  let t : ℝ := max a 1
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  have hmem : t⁻¹ • w ∈ K := ha t (le_max_left a 1)
  have hscaled := K.smul_mem hmem ht.le
  rwa [smul_inv_smul₀ ht.ne'] at hscaled

end MaxSets

/-! ### Kuroiwa's Strict Upper Set Less Relation -/

section StrictUpperSetLess

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- Kuroiwa's strict upper set less relation `C ⊆ D - interior (K : Set E)`. -/
def strictUpperSetLess (K : ProperCone ℝ E) (C D : Set E) : Prop :=
  C ⊆ D - interior (K : Set E)

/-- Definitional equality for `ProperCone.strictUpperSetLess`. -/
lemma strictUpperSetLess_def (K : ProperCone ℝ E) (C D : Set E) :
    K.strictUpperSetLess C D = (C ⊆ D - interior (K : Set E)) := rfl

/-- Characterization of `ProperCone.strictUpperSetLess` in terms of elements. -/
@[simp, grind =] lemma strictUpperSetLess_iff {K : ProperCone ℝ E} {C D : Set E} :
    K.strictUpperSetLess C D ↔ ∀ c ∈ C, ∃ d ∈ D, d - c ∈ interior (K : Set E) := by
  rw [strictUpperSetLess_def, Set.subset_def]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · obtain ⟨d, hd, k, hk, rfl⟩ := h c hc
    refine ⟨d, hd, ?_⟩
    rwa [sub_sub_cancel]
  · obtain ⟨d, hd, hdk⟩ := h c hc
    exact ⟨d, hd, d - c, hdk, sub_sub_cancel d c⟩

/-- Strict upper set less implies Kuroiwa's non-strict upper set less relation
`PaperLib.Multiobjective.SetLeU (K : Set E) C D`. -/
theorem strictUpperSetLess_imp_setLeU {K : ProperCone ℝ E} {C D : Set E}
    (h : K.strictUpperSetLess C D) : PaperLib.Multiobjective.SetLeU (K : Set E) C D := by
  rw [strictUpperSetLess_iff] at h
  rw [PaperLib.Multiobjective.setLeU_iff_forall_exists_coneLe]
  intro c hc
  obtain ⟨d, hd, hdk⟩ := h c hc
  exact ⟨d, hd, interior_subset hdk⟩

/-- Mixed transitivity: `A ≺^u B` and `SetLeU (K : Set E) B C` imply `A ≺^u C`. -/
theorem strictUpperSetLess_trans_setLeU [ContinuousAdd E]
    {K : ProperCone ℝ E} {A B C : Set E}
    (hAB : K.strictUpperSetLess A B) (hBC : PaperLib.Multiobjective.SetLeU (K : Set E) B C) :
    K.strictUpperSetLess A C := by
  rw [strictUpperSetLess_iff] at hAB ⊢
  rw [PaperLib.Multiobjective.setLeU_iff_forall_exists_coneLe] at hBC
  intro a ha
  obtain ⟨b, hb, hba⟩ := hAB a ha
  obtain ⟨c, hc, hcb⟩ := hBC b hb
  refine ⟨c, hc, ?_⟩
  have hsub : (K : Set E) + (K : Set E) ⊆ (K : Set E) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact K.add_mem hx hy
  have hsum := interior_mono hsub (subset_interior_add_right (Set.add_mem_add hcb hba))
  rwa [show (c - b) + (b - a) = c - a by module] at hsum

/-- Mixed transitivity: `SetLeU (K : Set E) A B` and `B ≺^u C` imply `A ≺^u C`. -/
theorem setLeU_trans_strictUpperSetLess [ContinuousAdd E]
    {K : ProperCone ℝ E} {A B C : Set E}
    (hAB : PaperLib.Multiobjective.SetLeU (K : Set E) A B) (hBC : K.strictUpperSetLess B C) :
    K.strictUpperSetLess A C := by
  rw [PaperLib.Multiobjective.setLeU_iff_forall_exists_coneLe] at hAB
  rw [strictUpperSetLess_iff] at hBC ⊢
  intro a ha
  obtain ⟨b, hb, hba⟩ := hAB a ha
  obtain ⟨c, hc, hcb⟩ := hBC b hb
  refine ⟨c, hc, ?_⟩
  have hsub : (K : Set E) + (K : Set E) ⊆ (K : Set E) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact K.add_mem hx hy
  have hsum := interior_mono hsub (subset_interior_add_left (Set.add_mem_add hcb hba))
  rwa [show (c - b) + (b - a) = c - a by module] at hsum

end StrictUpperSetLess

/-! ### Compactness Attainment and Maximal-Element Generation -/

section CompactGeneration

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

@[instance_reducible] private def conePreorder (K : ProperCone ℝ E) : Preorder E where
  le := PaperLib.ProperCone.ConeLe K
  le_refl := PaperLib.ProperCone.coneLe_refl K
  le_trans _ _ _ := PaperLib.ProperCone.coneLe_trans

/-- Every point of a compact set `C` in a Hausdorff real topological vector space ordered by a
salient proper cone `K` is majorized by an element of `K.maxSet C`. -/
theorem exists_mem_maxSet_sub_mem [T2Space E] [ContinuousSub E]
    {K : ProperCone ℝ E} (hK : K.IsSalient) {C : Set E} (hC : IsCompact C)
    {c : E} (hc : c ∈ C) :
    ∃ m ∈ K.maxSet C, m - c ∈ K := by
  let _ : Preorder E := conePreorder K
  let S : Set E := {y ∈ C | PaperLib.ProperCone.ConeLe K c y}
  have hcS : c ∈ S := ⟨hc, PaperLib.ProperCone.coneLe_refl K c⟩
  have hS_closed : IsClosed S :=
    hC.isClosed.inter (K.isClosed.preimage (continuous_id.sub continuous_const))
  have hS_compact : IsCompact S := hC.of_isClosed_subset hS_closed (fun _ hy ↦ hy.1)
  obtain ⟨m, hm_ge, hmax⟩ := @zorn_le_nonempty₀ E (conePreorder K) S (by
    classical
    intro ch hchS hchain y hy
    let F : ch → Set E := fun x ↦ {z ∈ S | PaperLib.ProperCone.ConeLe K (x : E) z}
    have hF_closed : ∀ x : ch, IsClosed (F x) := fun x ↦
      hS_closed.inter (K.isClosed.preimage (continuous_id.sub continuous_const))
    have hF_fip : ∀ t : Finset ch, (S ∩ ⋂ x ∈ t, F x).Nonempty := by
      intro t
      have hmax_t : ∀ t : Finset ch,
          ∃ u : ch, ∀ x ∈ t, PaperLib.ProperCone.ConeLe K (x : E) (u : E) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨⟨y, hy⟩, by simp⟩
        | insert a s' ha ih =>
          obtain ⟨u, hu⟩ := ih
          rcases hchain.total a.2 u.2 with hau | hua
          · refine ⟨u, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact hau
            · exact hu x hxs
          · refine ⟨a, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact PaperLib.ProperCone.coneLe_refl K x
            · exact PaperLib.ProperCone.coneLe_trans (hu x hxs) hua
      obtain ⟨u, hu⟩ := hmax_t t
      refine ⟨(u : E), hchS u.2, Set.mem_iInter₂.mpr fun x hx ↦ ⟨hchS u.2, hu x hx⟩⟩
    obtain ⟨u, huS, huF⟩ := hS_compact.inter_iInter_nonempty F hF_closed hF_fip
    exact ⟨u, huS, fun x hx ↦ (Set.mem_iInter.mp huF ⟨x, hx⟩).2⟩) c hcS
  refine ⟨m, ⟨hmax.prop.1, fun y hyC hy_m ↦ ?_⟩, hm_ge⟩
  have hyS : y ∈ S := ⟨hyC, PaperLib.ProperCone.coneLe_trans hm_ge hy_m⟩
  have hy_m' : PaperLib.ProperCone.ConeLe K m y := hy_m
  exact PaperLib.ProperCone.coneLe_antisymm hK (hmax.le_of_ge hyS hy_m') hy_m'

/-- A nonempty compact set `C` in a Hausdorff real topological vector space ordered by a salient
proper cone `K` has a nonempty maximal set `K.maxSet C`. -/
theorem nonempty_maxSet [T2Space E] [ContinuousSub E]
    {K : ProperCone ℝ E} (hK : K.IsSalient) {C : Set E} (hC : IsCompact C) (hne : C.Nonempty) :
    (K.maxSet C).Nonempty := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨m, hm, _⟩ := exists_mem_maxSet_sub_mem hK hC hc
  exact ⟨m, hm⟩

/-- For any compact set `C` in a Hausdorff real topological vector space and salient proper cone
`K`, `C - K = K.maxSet C - K`. -/
theorem sub_cone_eq_maxSet_sub_cone [T2Space E] [ContinuousSub E]
    {K : ProperCone ℝ E} (hK : K.IsSalient) {C : Set E} (hC : IsCompact C) :
    C - (K : Set E) = K.maxSet C - (K : Set E) := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.sub_subset_sub_right (K.maxSet_subset C))
  obtain ⟨c, hc, k, hk, rfl⟩ := hz
  obtain ⟨m, hm, hmc⟩ := exists_mem_maxSet_sub_mem hK hC hc
  refine ⟨m, hm, (m - c) + k, K.add_mem hmc hk, ?_⟩
  abel_nf

/-- Finite-set specialization of `ProperCone.sub_cone_eq_maxSet_sub_cone`. -/
theorem sub_cone_eq_maxSet_sub_cone_of_finite [T2Space E] [ContinuousSub E]
    {K : ProperCone ℝ E} (hK : K.IsSalient) {C : Set E} (hC : C.Finite) :
    C - (K : Set E) = K.maxSet C - (K : Set E) :=
  sub_cone_eq_maxSet_sub_cone hK hC.isCompact

end CompactGeneration

section NormedSupMonotone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of the worst-case Gerstewitz scalarization `A ↦ sSup ((K.gerstewitz e) '' A)`
with respect to Kuroiwa's upper set less relation `PaperLib.Multiobjective.SetLeU (K : Set E)`. -/
theorem sSup_gerstewitz_mono_of_setLeU {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E)) {A B : Set E}
    (hAne : A.Nonempty) (hBbdd : BddAbove ((K.gerstewitz e) '' B))
    (hAB : PaperLib.Multiobjective.SetLeU (K : Set E) A B) :
    sSup ((K.gerstewitz e) '' A) ≤ sSup ((K.gerstewitz e) '' B) := by
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, hba⟩ :=
    PaperLib.Multiobjective.setLeU_iff_forall_exists_coneLe.mp hAB a ha
  exact (gerstewitz_mono hK he hba).trans (le_csSup hBbdd ⟨b, hb, rfl⟩)

end NormedSupMonotone

/-! ### Concrete Witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin 2)` ordered by `ProperCone.nonnegOrthant (Fin 2)`, the pair
`{!₂[(1 : ℝ), 0], !₂[0, 1]}` consists entirely of maximal elements. -/
theorem maxSet_nonnegOrthant_finTwo_pair :
    (nonnegOrthant (Fin 2)).maxSet
      ({!₂[(1 : ℝ), 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) =
      {!₂[(1 : ℝ), 0], !₂[0, 1]} := by
  ext z
  simp only [mem_maxSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, mem_nonnegOrthant_iff,
    Fin.forall_fin_two, PiLp.sub_apply, sub_nonneg, and_iff_left_iff_imp]
  rintro (rfl | rfl) y (rfl | rfl) ⟨h0, h1⟩
  · rfl
  · norm_num at h0
  · norm_num at h1
  · rfl

/-- On `EuclideanSpace ℝ (Fin 2)` ordered by `ProperCone.nonnegOrthant (Fin 2)`, the singleton
`{!₂[(0 : ℝ), 0]}` is strictly upper-set-less than `{!₂[(1 : ℝ), 1]}`. -/
theorem strictUpperSetLess_nonnegOrthant_finTwo :
    (nonnegOrthant (Fin 2)).strictUpperSetLess
      ({!₂[(0 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2)))
      ({!₂[(1 : ℝ), 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [strictUpperSetLess_iff]
  intro c hc
  rw [Set.mem_singleton_iff] at hc
  subst hc
  refine ⟨!₂[(1 : ℝ), 1], Set.mem_singleton _, ?_⟩
  rw [mem_interior_nonnegOrthant_iff]
  intro i
  fin_cases i <;> simp

/-- Sharpness witness for salience in `ProperCone.nonempty_maxSet`: when `K = (⊤ : ProperCone ℝ ℝ)`,
`K.maxSet Set.univ` is empty despite `Set.univ` being nonempty. -/
theorem maxSet_top_eq_empty :
    (⊤ : ProperCone ℝ ℝ).maxSet Set.univ = ∅ := by
  ext z
  simp only [mem_maxSet_iff, Set.mem_univ, ClosedSubmodule.mem_top, forall_true_left, true_and,
    Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨z + 1, by linarith⟩

end Witnesses

end ProperCone
