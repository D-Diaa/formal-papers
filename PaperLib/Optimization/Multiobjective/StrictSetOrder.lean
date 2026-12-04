module

public import PaperLib.Optimization.SetOptimization.Gerstewitz
public import PaperLib.Optimization.Multiobjective.SetOrder

import PaperLib.Optimization.SetOptimization.ConeCompact

/-!
# Strict Lower Set Order, Weakly Minimal Cone Elements, and Compact Domination

This module extends `PaperLib.Optimization.Multiobjective.SetOrder` and
`PaperLib.Optimization.SetOptimization.ConeCompact` with strict cone-interior set orders,
weakly minimal elements, compact domination identities, and the Gerstewitz set infimum:

1. **Cone-minimal and weakly minimal sets**: `PaperLib.Multiobjective.coneMinimalSet` (reusing
   `PaperLib.Multiobjective.IsConeMinimal`), `PaperLib.Multiobjective.IsConeWeakMinimal`, and
   `PaperLib.Multiobjective.coneWeakMinimalSet`, with `coneMinimalSet ⊆ coneWeakMinimalSet` when
   `E ≠ {0}` and `K` is salient.
2. **Compact domination property**: `PaperLib.Multiobjective.isConeMinimal_nonempty_of_isCompact`,
   `PaperLib.Multiobjective.subset_coneMinimalSet_add`, and
   `PaperLib.Multiobjective.add_cone_eq_coneMinimalSet_add` (`A + K = coneMinimalSet K A + K`) for
   compact subsets of finite-dimensional real inner product spaces ordered by a salient proper
   cone `K`.
3. **Strict lower set order and weak set minimality**: `PaperLib.Multiobjective.SetLtL`
   (`B ⊆ A + interior K`), `SetLtL.setLeL` into `PaperLib.Multiobjective.SetLeL`, mixed
   strict–weak transitivity over `[ContinuousAdd E]` via `ProperCone.interior_add_cone_eq` and
   `ProperCone.add_interior_eq`, and `PaperLib.Multiobjective.IsSetWeaklyMinimal` /
   `PaperLib.Multiobjective.IsSetLocallyWeaklyMinimal`.
4. **Gerstewitz set infimum**: `PaperLib.Multiobjective.gerstewitzInf` with monotonicity under
   `PaperLib.Multiobjective.SetLeL`, equality on `coneMinimalSet K A` for nonempty compact sets,
   and translation equivariance under shifting by `c • e`.
5. **Planar witnesses**: non-vacuity and separation checks on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Multiobjective.coneMinimalSet`, `PaperLib.Multiobjective.IsConeWeakMinimal`,
  `PaperLib.Multiobjective.coneWeakMinimalSet`, `PaperLib.Multiobjective.coneMinimalSet_subset`,
  `PaperLib.Multiobjective.coneWeakMinimalSet_subset`,
  `PaperLib.Multiobjective.coneMinimalSet_subset_coneWeakMinimalSet`.
- `PaperLib.Multiobjective.isConeMinimal_nonempty_of_isCompact`,
  `PaperLib.Multiobjective.subset_coneMinimalSet_add`,
  `PaperLib.Multiobjective.add_cone_eq_coneMinimalSet_add`.
- `PaperLib.Multiobjective.SetLtL`, `PaperLib.Multiobjective.SetLtL.setLeL`,
  `PaperLib.Multiobjective.SetLtL.trans_setLeL`, `PaperLib.Multiobjective.SetLeL.trans_setLtL`,
  `PaperLib.Multiobjective.SetLtL.trans`, `PaperLib.Multiobjective.IsSetWeaklyMinimal`,
  `PaperLib.Multiobjective.IsSetLocallyWeaklyMinimal`.
- `PaperLib.Multiobjective.gerstewitzInf`, `PaperLib.Multiobjective.gerstewitzInf_mono`,
  `PaperLib.Multiobjective.gerstewitzInf_eq_coneMinimalSet`,
  `PaperLib.Multiobjective.gerstewitzInf_add_smul`.

## References

- A. A. Khan, C. Tammer, and C. Zălinescu, *Set-Valued Optimization: An Introduction with
  Applications*, Springer, 2014 (doi:10.1007/978-3-642-54265-7).
- J. Jahn, *Vector Optimization: Theory, Applications, and Extensions*, Springer, 2004
  (doi:10.1007/978-3-540-24828-6).
- E. Hernández and L. Rodríguez-Marín, *Nonconvex scalarization in set optimization with
  set-valued maps*, J. Math. Anal. Appl. 325 (2007), 1–18 (doi:10.1016/j.jmaa.2006.01.033).
- C. Gerth and P. Weidner, *Nonconvex separation theorems and some applications in vector
  optimization*, J. Optim. Theory Appl. 67 (1990), 297–320 (doi:10.1007/bf00940478).
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace PaperLib.Multiobjective

/-! ### Cone minimal and weakly minimal element sets -/

section ConeMinimalSets
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- Set of `K`-minimal elements of `A : Set E`, reusing
`PaperLib.Multiobjective.IsConeMinimal`. -/
@[expose] def coneMinimalSet (K : ProperCone ℝ E) (A : Set E) : Set E :=
  {y | IsConeMinimal (K : Set E) A y}

/-- Definitional equality for `PaperLib.Multiobjective.coneMinimalSet`. -/
lemma coneMinimalSet_def (K : ProperCone ℝ E) (A : Set E) :
    coneMinimalSet K A = {y | IsConeMinimal (K : Set E) A y} := rfl

/-- Membership characterization for `PaperLib.Multiobjective.coneMinimalSet`. -/
@[simp, grind =] lemma mem_coneMinimalSet_iff {K : ProperCone ℝ E} {A : Set E} {y : E} :
    y ∈ coneMinimalSet K A ↔ IsConeMinimal (K : Set E) A y := .rfl

/-- Set-intersection characterization `(y - K) ∩ A = {y}` for `IsConeMinimal` when `K` is
salient. -/
theorem isConeMinimal_iff_inter_eq_singleton {K : ProperCone ℝ E} (hK : K.IsSalient)
    {A : Set E} {y : E} :
    IsConeMinimal (K : Set E) A y ↔ y ∈ A ∧ ({z | y - z ∈ K} ∩ A) = {y} := by
  rw [isConeMinimal_iff_eq_of_salient (C := (K : Set E)) (SetLike.mem_coe.mpr K.zero_mem)
    fun z hz hneg ↦ hK hz hneg]
  refine and_congr_right fun hy ↦ ?_
  rw [Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h ↦ ⟨⟨by simp, hy⟩, fun z ⟨hzK, hzA⟩ ↦ h z hzA hzK⟩,
    fun ⟨_, huniq⟩ z hzA hzK ↦ huniq z ⟨hzK, hzA⟩⟩

/-- Predicate stating that `y₀` is a weakly `K`-minimal element of `A`:
`y₀ ∈ A` and no `z ∈ A` satisfies `y₀ - z ∈ interior (K : Set E)`. -/
@[expose] def IsConeWeakMinimal (K : ProperCone ℝ E) (A : Set E) (y₀ : E) : Prop :=
  y₀ ∈ A ∧ ∀ z ∈ A, y₀ - z ∉ interior (K : Set E)

/-- Definitional equality for `PaperLib.Multiobjective.IsConeWeakMinimal`. -/
lemma isConeWeakMinimal_def (K : ProperCone ℝ E) (A : Set E) (y₀ : E) :
    IsConeWeakMinimal K A y₀ = (y₀ ∈ A ∧ ∀ z ∈ A, y₀ - z ∉ interior (K : Set E)) := rfl

/-- Characterization for `PaperLib.Multiobjective.IsConeWeakMinimal`. -/
@[grind =] lemma isConeWeakMinimal_iff {K : ProperCone ℝ E} {A : Set E} {y₀ : E} :
    IsConeWeakMinimal K A y₀ ↔ y₀ ∈ A ∧ ∀ z ∈ A, y₀ - z ∉ interior (K : Set E) := .rfl

/-- Set of weakly `K`-minimal elements of `A : Set E`: `{y | IsConeWeakMinimal K A y}`. -/
@[expose] def coneWeakMinimalSet (K : ProperCone ℝ E) (A : Set E) : Set E :=
  {y | IsConeWeakMinimal K A y}

/-- Definitional equality for `PaperLib.Multiobjective.coneWeakMinimalSet`. -/
lemma coneWeakMinimalSet_def (K : ProperCone ℝ E) (A : Set E) :
    coneWeakMinimalSet K A = {y | IsConeWeakMinimal K A y} := rfl

/-- Membership characterization for `PaperLib.Multiobjective.coneWeakMinimalSet`. -/
@[simp, grind =] lemma mem_coneWeakMinimalSet_iff {K : ProperCone ℝ E} {A : Set E} {y : E} :
    y ∈ coneWeakMinimalSet K A ↔ IsConeWeakMinimal K A y := .rfl

/-- Set-intersection characterization `(y - interior K) ∩ A = ∅` for `IsConeWeakMinimal`. -/
theorem isConeWeakMinimal_iff_inter_eq_empty {K : ProperCone ℝ E} {A : Set E} {y : E} :
    IsConeWeakMinimal K A y ↔ y ∈ A ∧ ({z | y - z ∈ interior (K : Set E)} ∩ A) = ∅ := by
  simp only [isConeWeakMinimal_iff, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
    Set.mem_ofPred_eq, not_and]
  exact and_congr_right fun _ ↦ ⟨fun h z hzK hzA ↦ h z hzA hzK, fun h z hzA hzK ↦ h z hzK hzA⟩

/-- Every element of `coneMinimalSet K A` is contained in `A`. -/
theorem coneMinimalSet_subset (K : ProperCone ℝ E) (A : Set E) : coneMinimalSet K A ⊆ A :=
  fun _ h ↦ h.1

/-- Every element of `coneWeakMinimalSet K A` is contained in `A`. -/
theorem coneWeakMinimalSet_subset (K : ProperCone ℝ E) (A : Set E) : coneWeakMinimalSet K A ⊆ A :=
  fun _ h ↦ h.1

end ConeMinimalSets

section ConeMinimalNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `E` is nontrivial and `K` is salient, `0 ∉ interior (K : Set E)` and hence
`coneMinimalSet K A ⊆ coneWeakMinimalSet K A`. -/
theorem coneMinimalSet_subset_coneWeakMinimalSet [Nontrivial E] {K : ProperCone ℝ E}
    (hK : K.IsSalient) (A : Set E) : coneMinimalSet K A ⊆ coneWeakMinimalSet K A := by
  intro y hy
  obtain ⟨hyA, hyMin⟩ :=
    (isConeMinimal_iff_eq_of_salient (C := (K : Set E)) (SetLike.mem_coe.mpr K.zero_mem)
      fun z hz hneg ↦ hK hz hneg).mp hy
  refine ⟨hyA, fun z hzA hz_int ↦ ?_⟩
  obtain rfl := hyMin z hzA (interior_subset hz_int)
  rw [sub_self] at hz_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (r / (2 * ‖v‖)) • v
  have hu1 : u ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
    linarith)
  have hu2 : -u ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
    linarith)
  have h0 : u = 0 := hK hu1 hu2
  have hc : r / (2 * ‖v‖) = 0 := (smul_eq_zero.mp h0).resolve_right hv
  have hpos : 0 < r / (2 * ‖v‖) := by positivity
  linarith

end ConeMinimalNormed

/-! ### Compact domination property -/

section CompactDomination
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_isConeMinimal_le_of_isCompact {K : ProperCone ℝ E} (hK : K.IsSalient)
    {A : Set E} (hcomp : IsCompact A) {a : E} (ha : a ∈ A) :
    ∃ y ∈ coneMinimalSet K A, a - y ∈ K := by
  obtain ⟨φ, hφ⟩ := (ProperCone.isSolid_innerDual_iff_isSalient.mpr hK).interior_nonempty
  have hpos : ∀ k ∈ K, k ≠ 0 → 0 < inner ℝ φ k := fun k hk hk0 ↦ by
    rw [← K.innerDual_innerDual] at hk
    exact ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hφ hk hk0
  let S : Set E := A ∩ {z : E | a - z ∈ K}
  have hS_closed : IsClosed S :=
    hcomp.isClosed.inter (K.isClosed.preimage (continuous_const.sub continuous_id))
  have hS_comp : IsCompact S := hcomp.of_isClosed_subset hS_closed inter_subset_left
  have hS_ne : S.Nonempty := ⟨a, ha, by simp⟩
  obtain ⟨y, hyS, hy_min⟩ :=
    hS_comp.exists_isMinOn hS_ne
      ((continuous_const.inner continuous_id : Continuous fun z : E ↦ inner ℝ φ z).continuousOn)
  refine ⟨y, ?_, hyS.2⟩
  · rw [mem_coneMinimalSet_iff,
      isConeMinimal_iff_eq_of_salient (C := (K : Set E)) (SetLike.mem_coe.mpr K.zero_mem)
        fun z hz hneg ↦ hK hz hneg]
    refine ⟨hyS.1, fun z hzA hzy ↦ ?_⟩
    have hz_mem : a - z ∈ K := by
      rw [show a - z = (a - y) + (y - z) by abel]
      exact K.add_mem hyS.2 hzy
    have hzS : z ∈ S := ⟨hzA, hz_mem⟩
    have hle : inner ℝ φ y ≤ inner ℝ φ z := hy_min hzS
    have hle0 : inner ℝ φ (y - z) ≤ 0 := by rw [inner_sub_right]; linarith
    by_contra hne
    have hlt0 : 0 < inner ℝ φ (y - z) := hpos (y - z) hzy (sub_ne_zero.mpr (Ne.symm hne))
    linarith

/-- Nonemptiness of `coneMinimalSet K A` for any nonempty compact set `A` in a finite-dimensional
real inner product space ordered by a salient proper cone `K`. -/
theorem isConeMinimal_nonempty_of_isCompact {K : ProperCone ℝ E} (hK : K.IsSalient)
    {A : Set E} (hcomp : IsCompact A) (hne : A.Nonempty) : (coneMinimalSet K A).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨y, hy, _⟩ := exists_isConeMinimal_le_of_isCompact hK hcomp ha
  exact ⟨y, hy⟩

/-- Every element of a compact set `A` is dominated by some minimal element in
`coneMinimalSet K A`. -/
theorem subset_coneMinimalSet_add {K : ProperCone ℝ E} (hK : K.IsSalient)
    {A : Set E} (hcomp : IsCompact A) : A ⊆ coneMinimalSet K A + (K : Set E) := by
  intro a ha
  obtain ⟨y, hy, hdiff⟩ := exists_isConeMinimal_le_of_isCompact hK hcomp ha
  exact Set.mem_add.mpr ⟨y, hy, a - y, hdiff, by abel⟩

/-- **Compact domination property**: for a compact set `A` and salient proper cone `K` in finite
dimension, `A + K = coneMinimalSet K A + K`. -/
theorem add_cone_eq_coneMinimalSet_add {K : ProperCone ℝ E} (hK : K.IsSalient)
    {A : Set E} (hcomp : IsCompact A) :
    A + (K : Set E) = coneMinimalSet K A + (K : Set E) := by
  refine le_antisymm ?_ (add_subset_add_right (coneMinimalSet_subset K A))
  rintro _ hmem
  obtain ⟨a, ha, k, hk, rfl⟩ := Set.mem_add.mp hmem
  obtain ⟨y, hy, k₀, hk₀, hy_eq⟩ := Set.mem_add.mp (subset_coneMinimalSet_add hK hcomp ha)
  exact Set.mem_add.mpr ⟨y, hy, k₀ + k, K.add_mem hk₀ hk, by rw [← add_assoc, hy_eq]⟩

end CompactDomination

/-! ### Strict lower set less relation, weak minimality, and mixed transitivity -/

section StrictLowerSetOrder
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- The strict lower set less relation `A <^l B` defined by `B ⊆ A + interior (K : Set E)`. -/
@[expose] def SetLtL (K : ProperCone ℝ E) (A B : Set E) : Prop :=
  B ⊆ A + interior (K : Set E)

/-- Definitional equality for `PaperLib.Multiobjective.SetLtL`. -/
lemma setLtL_def (K : ProperCone ℝ E) (A B : Set E) :
    SetLtL K A B = (B ⊆ A + interior (K : Set E)) := rfl

/-- Subset-sum characterization for `PaperLib.Multiobjective.SetLtL`. -/
@[simp, grind =] lemma setLtL_iff_subset_add_interior {K : ProperCone ℝ E} {A B : Set E} :
    SetLtL K A B ↔ B ⊆ A + interior (K : Set E) := .rfl

/-- Elementwise quantifier characterization of `PaperLib.Multiobjective.SetLtL`:
`∀ b ∈ B, ∃ a ∈ A, b - a ∈ interior K`. -/
lemma setLtL_iff_forall_exists_mem_interior {K : ProperCone ℝ E} {A B : Set E} :
    SetLtL K A B ↔ ∀ b ∈ B, ∃ a ∈ A, b - a ∈ interior (K : Set E) := by
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨a, ha, k, hk, rfl⟩ := h hb
    exact ⟨a, ha, by simpa only [add_sub_cancel_left] using hk⟩
  · obtain ⟨a, ha, hba⟩ := h b hb
    exact ⟨a, ha, b - a, hba, add_sub_cancel a b⟩

/-- `SetLtL K A B` implies `SetLeL (K : Set E) A B`. -/
theorem SetLtL.setLeL {K : ProperCone ℝ E} {A B : Set E}
    (h : SetLtL K A B) : SetLeL (K : Set E) A B :=
  setLeL_iff_forall_exists_coneLe.mpr fun b hb ↦
    let ⟨a, ha, hba⟩ := setLtL_iff_forall_exists_mem_interior.mp h b hb
    ⟨a, ha, interior_subset hba⟩

/-- A point `xBar : U` is a globally weakly minimal solution for `F : U → Set E` under
`SetLtL K` if no `x : U` satisfies `SetLtL K (F x) (F xBar)`. -/
@[expose] def IsSetWeaklyMinimal {U : Type*} (K : ProperCone ℝ E) (F : U → Set E)
    (xBar : U) : Prop :=
  ∀ x : U, ¬ SetLtL K (F x) (F xBar)

/-- Definitional equality for `PaperLib.Multiobjective.IsSetWeaklyMinimal`. -/
lemma isSetWeaklyMinimal_def {U : Type*} (K : ProperCone ℝ E) (F : U → Set E) (xBar : U) :
    IsSetWeaklyMinimal K F xBar = ∀ x : U, ¬ SetLtL K (F x) (F xBar) := rfl

@[grind =] lemma isSetWeaklyMinimal_iff {U : Type*} {K : ProperCone ℝ E} {F : U → Set E}
    {xBar : U} : IsSetWeaklyMinimal K F xBar ↔ ∀ x : U, ¬ SetLtL K (F x) (F xBar) := .rfl

/-- A point `xBar : U` is a local weakly minimal solution for `F : U → Set E` under
`SetLtL K` if there exists a neighborhood `N ∈ 𝓝 xBar` such that no `x ∈ N` satisfies
`SetLtL K (F x) (F xBar)`. -/
@[expose] def IsSetLocallyWeaklyMinimal {U : Type*} [TopologicalSpace U]
    (K : ProperCone ℝ E) (F : U → Set E) (xBar : U) : Prop :=
  ∃ N ∈ 𝓝 xBar, ∀ x ∈ N, ¬ SetLtL K (F x) (F xBar)

/-- Definitional equality for `PaperLib.Multiobjective.IsSetLocallyWeaklyMinimal`. -/
lemma isSetLocallyWeaklyMinimal_def {U : Type*} [TopologicalSpace U]
    (K : ProperCone ℝ E) (F : U → Set E) (xBar : U) :
    IsSetLocallyWeaklyMinimal K F xBar = ∃ N ∈ 𝓝 xBar, ∀ x ∈ N, ¬ SetLtL K (F x) (F xBar) :=
  rfl

@[grind =] lemma isSetLocallyWeaklyMinimal_iff {U : Type*} [TopologicalSpace U]
    {K : ProperCone ℝ E} {F : U → Set E} {xBar : U} :
    IsSetLocallyWeaklyMinimal K F xBar ↔ ∃ N ∈ 𝓝 xBar, ∀ x ∈ N, ¬ SetLtL K (F x) (F xBar) :=
  .rfl

/-- Global weak minimality implies local weak minimality. -/
theorem IsSetWeaklyMinimal.isSetLocallyWeaklyMinimal {U : Type*} [TopologicalSpace U]
    {K : ProperCone ℝ E} {F : U → Set E} {xBar : U} (h : IsSetWeaklyMinimal K F xBar) :
    IsSetLocallyWeaklyMinimal K F xBar :=
  ⟨univ, univ_mem, fun x _ ↦ h x⟩

end StrictLowerSetOrder

section MixedTransitivity
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E] [Module ℝ E]

/-- Mixed strict–weak transitivity over any topological vector space with `[ContinuousAdd E]`:
`SetLtL K A B` and `SetLeL (K : Set E) B C` imply `SetLtL K A C`. -/
theorem SetLtL.trans_setLeL {K : ProperCone ℝ E} {A B C : Set E}
    (hab : SetLtL K A B) (hbc : SetLeL (K : Set E) B C) : SetLtL K A C :=
  setLtL_iff_forall_exists_mem_interior.mpr fun c hc ↦ by
    obtain ⟨b, hb, hcb⟩ := setLeL_iff_forall_exists_coneLe.mp hbc c hc
    obtain ⟨a, ha, hba⟩ := setLtL_iff_forall_exists_mem_interior.mp hab b hb
    refine ⟨a, ha, ?_⟩
    rw [show c - a = (b - a) + (c - b) by abel, ← ProperCone.interior_add_cone_eq K]
    exact Set.add_mem_add hba hcb

/-- Mixed weak–strict transitivity over any topological vector space with `[ContinuousAdd E]`:
`SetLeL (K : Set E) A B` and `SetLtL K B C` imply `SetLtL K A C`. -/
theorem SetLeL.trans_setLtL {K : ProperCone ℝ E} {A B C : Set E}
    (hab : SetLeL (K : Set E) A B) (hbc : SetLtL K B C) : SetLtL K A C :=
  setLtL_iff_forall_exists_mem_interior.mpr fun c hc ↦ by
    obtain ⟨b, hb, hcb⟩ := setLtL_iff_forall_exists_mem_interior.mp hbc c hc
    obtain ⟨a, ha, hba⟩ := setLeL_iff_forall_exists_coneLe.mp hab b hb
    refine ⟨a, ha, ?_⟩
    rw [show c - a = (b - a) + (c - b) by abel, ← ProperCone.add_interior_eq K]
    exact Set.add_mem_add hba hcb

/-- Transitivity of `SetLtL K` over any topological vector space with `[ContinuousAdd E]`. -/
theorem SetLtL.trans {K : ProperCone ℝ E} {A B C : Set E}
    (hab : SetLtL K A B) (hbc : SetLtL K B C) : SetLtL K A C :=
  hab.trans_setLeL hbc.setLeL

end MixedTransitivity

/-! ### Gerstewitz set infimum -/

section GerstewitzInf

/-- Gerstewitz set infimum `𝒢_e(A) = sInf (ProperCone.gerstewitz K e '' A)`. -/
@[expose] noncomputable def gerstewitzInf {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] (K : ProperCone ℝ E) (e : E) (A : Set E) : ℝ :=
  sInf (ProperCone.gerstewitz K e '' A)

/-- Definitional equality for `PaperLib.Multiobjective.gerstewitzInf`. -/
lemma gerstewitzInf_def {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    (K : ProperCone ℝ E) (e : E) (A : Set E) :
    gerstewitzInf K e A = sInf (ProperCone.gerstewitz K e '' A) := rfl

section NormedInf
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lower-bound property for `gerstewitzInf` on bounded-below Gerstewitz images. -/
theorem gerstewitzInf_le {K : ProperCone ℝ E} {e : E} {A : Set E}
    (hbdd : BddBelow (ProperCone.gerstewitz K e '' A)) {a : E} (ha : a ∈ A) :
    gerstewitzInf K e A ≤ ProperCone.gerstewitz K e a :=
  csInf_le hbdd ⟨a, ha, rfl⟩

/-- Greatest-lower-bound property for `gerstewitzInf` on nonempty sets. -/
theorem le_gerstewitzInf {K : ProperCone ℝ E} {e : E} {A : Set E} (hne : A.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ A, c ≤ ProperCone.gerstewitz K e a) : c ≤ gerstewitzInf K e A :=
  le_csInf (hne.image _) fun _ ⟨a, ha, hz⟩ ↦ hz ▸ hc a ha

/-- Monotonicity of `gerstewitzInf` under `SetLeL`: when `A₂` is nonempty and
`gerstewitz K e '' A₁` is bounded below, `SetLeL (K : Set E) A₁ A₂` implies
`gerstewitzInf K e A₁ ≤ gerstewitzInf K e A₂`. -/
theorem gerstewitzInf_mono [Nontrivial E] {K : ProperCone ℝ E} (hK : K.IsSalient) {e : E}
    (he : e ∈ interior (K : Set E)) {A₁ A₂ : Set E}
    (hne₂ : A₂.Nonempty)
    (hbdd₁ : BddBelow (ProperCone.gerstewitz K e '' A₁))
    (hle : SetLeL (K : Set E) A₁ A₂) :
    gerstewitzInf K e A₁ ≤ gerstewitzInf K e A₂ := by
  refine le_gerstewitzInf hne₂ fun b hb ↦ ?_
  obtain ⟨a, ha, hba⟩ := setLeL_iff_forall_exists_coneLe.mp hle b hb
  exact (gerstewitzInf_le hbdd₁ ha).trans
    (ProperCone.gerstewitz_mono (ProperCone.ne_top_of_isSalient hK) he
      (coneLe_coe_properCone_iff.mp hba))

/-- On any bounded set `A`, `ProperCone.gerstewitz K e '' A` is bounded below whenever
`K` is salient and `e ∈ interior K`. -/
theorem bddBelow_image_gerstewitz [Nontrivial E] {K : ProperCone ℝ E} (hK : K.IsSalient)
    {e : E} (he : e ∈ interior (K : Set E)) {A : Set E} (hbdd : Bornology.IsBounded A) :
    BddBelow (ProperCone.gerstewitz K e '' A) := by
  obtain ⟨L, _, hL⟩ := ProperCone.lipschitzWith_gerstewitz (ProperCone.ne_top_of_isSalient hK) he
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  refine ⟨ProperCone.gerstewitz K e 0 - (L : ℝ) * R, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hdist : |ProperCone.gerstewitz K e a - ProperCone.gerstewitz K e 0| ≤ (L : ℝ) * R := by
    have h1 := hL.dist_le_mul a 0
    have haR : dist a 0 ≤ R := hR ha
    rw [Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left haR L.2)
  linarith [(abs_le.mp hdist).1]

/-- Translation equivariance of `gerstewitzInf` under shifting `A` by `c • e`. -/
theorem gerstewitzInf_add_smul [Nontrivial E] {K : ProperCone ℝ E} (hK : K.IsSalient) {e : E}
    (he : e ∈ interior (K : Set E)) {A : Set E} (hne : A.Nonempty)
    (hbdd : BddBelow (ProperCone.gerstewitz K e '' A)) (c : ℝ) :
    gerstewitzInf K e ((fun y ↦ y + c • e) '' A) = gerstewitzInf K e A + c := by
  have hne_top : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have himg_ne : ((fun y ↦ y + c • e) '' A).Nonempty := hne.image _
  have himg_bdd : BddBelow (ProperCone.gerstewitz K e '' ((fun y ↦ y + c • e) '' A)) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m + c, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [ProperCone.gerstewitz_add_smul hne_top he a c]
    linarith [hm ⟨a, ha, rfl⟩]
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_gerstewitzInf hne fun a ha ↦ sub_le_iff_le_add.mpr ?_
    calc
      gerstewitzInf K e ((fun y ↦ y + c • e) '' A)
          ≤ ProperCone.gerstewitz K e (a + c • e) :=
        gerstewitzInf_le himg_bdd ⟨a, ha, rfl⟩
      _ = ProperCone.gerstewitz K e a + c := ProperCone.gerstewitz_add_smul hne_top he a c
  · refine le_gerstewitzInf himg_ne ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [ProperCone.gerstewitz_add_smul hne_top he a c]
    linarith [gerstewitzInf_le hbdd ha]

end NormedInf

section FiniteDimInf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a nonempty compact set `A` in finite dimension, `gerstewitzInf` agrees on `A` and on
`coneMinimalSet K A`. -/
theorem gerstewitzInf_eq_coneMinimalSet [Nontrivial E] {K : ProperCone ℝ E} (hK : K.IsSalient)
    {e : E} (he : e ∈ interior (K : Set E)) {A : Set E} (hcomp : IsCompact A) (hne : A.Nonempty) :
    gerstewitzInf K e A = gerstewitzInf K e (coneMinimalSet K A) := by
  have hmin_ne : (coneMinimalSet K A).Nonempty := isConeMinimal_nonempty_of_isCompact hK hcomp hne
  have hbddA : BddBelow (ProperCone.gerstewitz K e '' A) :=
    bddBelow_image_gerstewitz hK he hcomp.isBounded
  have hbddM : BddBelow (ProperCone.gerstewitz K e '' coneMinimalSet K A) :=
    hbddA.mono (Set.image_mono (coneMinimalSet_subset K A))
  apply le_antisymm
  · exact csInf_le_csInf hbddA (hmin_ne.image _) (Set.image_mono (coneMinimalSet_subset K A))
  · exact gerstewitzInf_mono hK he hne hbddM
      (setLeL_iff_subset_add.mpr (subset_coneMinimalSet_add hK hcomp))

end FiniteDimInf

end GerstewitzInf

/-! ### Planar non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on `ℝ²`: `SetLtL` holds between `{!₂[0, 0]}` and `{!₂[1, 1], !₂[2, 1]}`
with respect to `ProperCone.nonnegOrthant (Fin 2)`. -/
private theorem setLtL_nonnegOrthant_fin_two_witness :
    SetLtL (ProperCone.nonnegOrthant (Fin 2))
      ({(!₂[0, 0] : EuclideanSpace ℝ (Fin 2))} : Set _)
      ({!₂[1, 1], !₂[2, 1]} : Set _) := by
  rw [setLtL_iff_forall_exists_mem_interior]
  intro b hb
  refine ⟨!₂[0, 0], rfl, ?_⟩
  rw [ProperCone.mem_interior_nonnegOrthant_iff]
  rcases hb with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num

/-- Negative witness on `ℝ²`: `IsConeMinimal` for `nonnegOrthant (Fin 2)` excludes the dominated
point `!₂[2, 1]` and contains `!₂[0, 1]` and `!₂[1, 0]`. -/
private theorem isConeMinimal_nonnegOrthant_fin_two_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 1], !₂[1, 0], !₂[2, 1]}
    IsConeMinimal ((ProperCone.nonnegOrthant (Fin 2) : ProperCone ℝ _) : Set _) A !₂[0, 1] ∧
      IsConeMinimal ((ProperCone.nonnegOrthant (Fin 2) : ProperCone ℝ _) : Set _) A !₂[1, 0] ∧
      ¬ IsConeMinimal ((ProperCone.nonnegOrthant (Fin 2) : ProperCone ℝ _) : Set _) A !₂[2, 1] := by
  intro A
  let C : Set (EuclideanSpace ℝ (Fin 2)) := (ProperCone.nonnegOrthant (Fin 2) : Set _)
  have hsal : ProperCone.IsSalient (ProperCone.nonnegOrthant (Fin 2)) :=
    (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C :=
    SetLike.mem_coe.mpr (ProperCone.nonnegOrthant (Fin 2)).zero_mem
  have hsal' : ∀ z ∈ C, -z ∈ C → z = 0 := fun z hz hneg ↦ hsal hz hneg
  rw [isConeMinimal_iff_eq_of_salient (C := C) h0 hsal',
    isConeMinimal_iff_eq_of_salient (C := C) h0 hsal',
    isConeMinimal_iff_eq_of_salient (C := C) h0 hsal']
  refine ⟨⟨Or.inl rfl, fun z hz hle ↦ ?_⟩, ⟨Or.inr (Or.inl rfl), fun z hz hle ↦ ?_⟩,
    fun hmem ↦ ?_⟩
  · rcases hz with rfl | rfl | rfl
    · rfl
    · have h0 := hle 0; norm_num at h0
    · have h0 := hle 0; norm_num at h0
  · rcases hz with rfl | rfl | rfl
    · have h1 := hle 1; norm_num at h1
    · rfl
    · have h0 := hle 0; norm_num at h0
  · have hdiff : coneLe C !₂[1, 0] !₂[2, 1] := by
      rw [coneLe_iff]
      intro i; fin_cases i <;> norm_num
    have heq := hmem.2 !₂[1, 0] (Or.inr (Or.inl rfl)) hdiff
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num at hc

end Witnesses

end PaperLib.Multiobjective
