module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dubins' Theorem on Extreme Points of Linear Slices of Convex Sets

This module formalizes Dubins' theorem (1962) on extreme points of affine slices of linearly
closed, linearly bounded convex sets in arbitrary real vector spaces: if `s ⊆ E` is convex,
linearly closed, and linearly bounded, and `L : E →ₗ[ℝ] (ι → ℝ)` is a finite family of `p` linear
functionals (`[Finite ι]` / `[Fintype ι]`), then every extreme point `z` of the affine slice
`s ∩ {x : E | L x = α}` belongs to `convexHull ℝ (s.extremePoints ℝ)` and is a convex combination
of at most `p + 1` extreme points of `s`.

## Main declarations

* `Set.IsLinearlyClosed`, `Set.isLinearlyClosed_def`, `Set.isLinearlyClosed_iff`,
  `Set.isLinearlyClosed_empty`, `Set.isLinearlyClosed_univ`, `Set.IsLinearlyClosed.inter`,
  `Set.IsLinearlyClosed.iInter`, `Set.isLinearlyClosed_preimage_linearMap_eq`,
  `IsClosed.isLinearlyClosed`: linearly closed sets and their permanence API.
* `Set.IsLinearlyBounded`, `Set.isLinearlyBounded_def`, `Set.isLinearlyBounded_iff`,
  `Set.isLinearlyBounded_empty`, `Set.IsLinearlyBounded.mono`, `Set.IsLinearlyBounded.inter_left`,
  `Set.IsLinearlyBounded.inter_right`, `Bornology.IsBounded.isLinearlyBounded`,
  `IsCompact.isLinearlyBounded`: linearly bounded sets and their permanence API.
* `Convex.exists_Icc_eq_lineSlice`: compact-interval characterization of line slices.
* `Convex.mem_extremePoints_or_exists_mem_Ioo_extremePoints_of_inter_hyperplane`:
  single-hyperplane (`p = 1`) Dubins lemma.
* `Convex.mem_convexHull_extremePoints_of_mem_extremePoints_inter`: extreme points of finite
  affine slices lie in `convexHull ℝ (s.extremePoints ℝ)`.
* `Convex.exists_finset_card_le_convexCombo_extremePoints_of_mem_extremePoints_inter`,
  `Convex.exists_fin_convexCombo_mem_extremePoints_of_mem_extremePoints_inter`,
  `Convex.exists_fintype_convexCombo_mem_extremePoints_of_mem_extremePoints_inter`: **Dubins'
  Theorem** bounding the number of extreme points in the convex combination by `p + 1`.
* `Set.not_isLinearlyClosed_Ioo`, `Set.not_isLinearlyBounded_Ici`,
  `Convex.unitSquare_slice_mem_extremePoints_and_convexCombo`: sharpness and 2D witnesses.
-/

public section

open scoped Convex

namespace Set

section LinearlyClosedAndBounded

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `s` of a real vector space `E` is *linearly closed* if `{t : ℝ | x + t • v ∈ s}` is
closed in `ℝ` for all `x, v : E`. -/
def IsLinearlyClosed (s : Set E) : Prop := ∀ x v : E, IsClosed {t : ℝ | x + t • v ∈ s}

/-- Definitional characterization of `Set.IsLinearlyClosed`. -/
theorem isLinearlyClosed_def (s : Set E) :
    s.IsLinearlyClosed ↔ ∀ x v : E, IsClosed {t : ℝ | x + t • v ∈ s} := Iff.rfl

@[simp, grind =]
theorem isLinearlyClosed_iff {s : Set E} :
    s.IsLinearlyClosed ↔ ∀ x v : E, IsClosed {t : ℝ | x + t • v ∈ s} := Iff.rfl

/-- The empty set is linearly closed. -/
theorem isLinearlyClosed_empty : (∅ : Set E).IsLinearlyClosed := fun _ _ ↦ isClosed_empty

/-- The ambient space `Set.univ` is linearly closed. -/
theorem isLinearlyClosed_univ : (Set.univ : Set E).IsLinearlyClosed := fun _ _ ↦ isClosed_univ

/-- The intersection of two linearly closed sets is linearly closed. -/
theorem IsLinearlyClosed.inter {s t : Set E} (hs : s.IsLinearlyClosed) (ht : t.IsLinearlyClosed) :
    (s ∩ t).IsLinearlyClosed := fun x v ↦ (hs x v).inter (ht x v)

/-- Any indexed intersection of linearly closed sets is linearly closed. -/
theorem IsLinearlyClosed.iInter {ι : Sort*} {f : ι → Set E}
    (hf : ∀ i, (f i).IsLinearlyClosed) : (⋂ i, f i).IsLinearlyClosed := fun x v ↦ by
  have heq : {t : ℝ | x + t • v ∈ ⋂ i, f i} = ⋂ i, {t : ℝ | x + t • v ∈ f i} := by ext t; simp
  exact heq ▸ isClosed_iInter fun i ↦ hf i x v

/-- Every affine level set `{x : E | L x = α}` of a linear map into a `T₁` real topological vector
space with continuous addition and scalar multiplication is linearly closed. -/
theorem isLinearlyClosed_preimage_linearMap_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T1Space F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    (L : E →ₗ[ℝ] F) (α : F) : {x : E | L x = α}.IsLinearlyClosed := fun x v ↦ by
  have heq : {t : ℝ | x + t • v ∈ {y : E | L y = α}} = (fun t : ℝ ↦ L x + t • L v) ⁻¹' {α} := by
    ext t; simp [map_add, map_smul]
  exact heq ▸ isClosed_singleton.preimage
    (continuous_const.add (continuous_id.smul continuous_const))

/-- A subset `s` of a real vector space `E` is *linearly bounded* if `{t : ℝ | x + t • v ∈ s}` is
bounded in `ℝ` for all `x : E` and `v ≠ 0`. -/
def IsLinearlyBounded (s : Set E) : Prop :=
  ∀ x v : E, v ≠ 0 → Bornology.IsBounded {t : ℝ | x + t • v ∈ s}

/-- Definitional characterization of `Set.IsLinearlyBounded`. -/
theorem isLinearlyBounded_def (s : Set E) :
    s.IsLinearlyBounded ↔ ∀ x v : E, v ≠ 0 → Bornology.IsBounded {t : ℝ | x + t • v ∈ s} :=
  Iff.rfl

@[simp, grind =]
theorem isLinearlyBounded_iff {s : Set E} :
    s.IsLinearlyBounded ↔ ∀ x v : E, v ≠ 0 → Bornology.IsBounded {t : ℝ | x + t • v ∈ s} :=
  Iff.rfl

/-- The empty set is linearly bounded. -/
theorem isLinearlyBounded_empty : (∅ : Set E).IsLinearlyBounded :=
  fun _ _ _ ↦ Bornology.isBounded_empty

/-- Any subset of a linearly bounded set is linearly bounded. -/
theorem IsLinearlyBounded.mono {s t : Set E} (ht : t.IsLinearlyBounded) (hst : s ⊆ t) :
    s.IsLinearlyBounded := fun x v hv ↦ (ht x v hv).subset fun _ h ↦ hst h

/-- Intersecting a linearly bounded set on the right preserves linear boundedness. -/
theorem IsLinearlyBounded.inter_left {s : Set E} (hs : s.IsLinearlyBounded) (t : Set E) :
    (s ∩ t).IsLinearlyBounded := hs.mono inter_subset_left

/-- Intersecting a linearly bounded set on the left preserves linear boundedness. -/
theorem IsLinearlyBounded.inter_right {t : Set E} (ht : t.IsLinearlyBounded) (s : Set E) :
    (s ∩ t).IsLinearlyBounded := ht.mono inter_subset_right

end LinearlyClosedAndBounded

end Set

section TopologicalBridges

/-- Every closed subset of a real topological vector space with continuous addition and scalar
multiplication is linearly closed. -/
theorem IsClosed.isLinearlyClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : IsClosed s) :
    s.IsLinearlyClosed :=
  Set.isLinearlyClosed_iff.mpr fun _ _ ↦
    hs.preimage (continuous_const.add (continuous_id.smul continuous_const))

/-- Every bounded subset of a real normed space is linearly bounded. -/
theorem Bornology.IsBounded.isLinearlyBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Bornology.IsBounded s) : s.IsLinearlyBounded :=
  Set.isLinearlyBounded_iff.mpr fun x v hv ↦ by
    obtain ⟨R, hR⟩ := hs.subset_closedBall x
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max 0 R / ‖v‖)).subset fun t ht ↦ ?_
    have hdist : ‖(x + t • v) - x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht
    have h1 : |t| * ‖v‖ = ‖(x + t • v) - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, le_div_iff₀ hv_pos]
    linarith [le_max_right 0 R]

/-- Every compact subset of a Hausdorff real topological vector space is linearly bounded. -/
theorem IsCompact.isLinearlyBounded {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {s : Set E} (hs : IsCompact s) : s.IsLinearlyBounded :=
  Set.isLinearlyBounded_iff.mpr fun x v hv ↦ by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    by_contra! h_unbdd
    have ht_spec : ∀ r : ℝ, ∃ t : ℝ, x + t • v ∈ s ∧ max r 1 < |t| := fun r ↦ by
      obtain ⟨t, ht_mem, ht_not⟩ := Set.not_subset.mp (h_unbdd (max r 1))
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] at ht_not
      exact ⟨t, ht_mem, ht_not⟩
    choose t ht_mem ht_gt using ht_spec
    obtain ⟨u, hu_le⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℝ)
    have hmap_mem : ↑(u.map fun r ↦ x + t r • v) ≤ Filter.principal s := by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact hu_le (Filter.Eventually.of_forall ht_mem)
    obtain ⟨y, _, hy⟩ := hs.ultrafilter_le_nhds (u.map fun r ↦ x + t r • v) hmap_mem
    have h_abs : Filter.Tendsto (fun r ↦ |t r|) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun r ↦ (le_max_left r 1).trans (ht_gt r).le) Filter.tendsto_id
    have h_inv : Filter.Tendsto (fun r ↦ (t r)⁻¹) (↑u) (nhds 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).mpr <| by
        simpa only [Function.comp_def, abs_inv] using
          (tendsto_inv_atTop_zero.comp h_abs).mono_left hu_le
    have hv_lim := h_inv.smul (Filter.Tendsto.sub hy (tendsto_const_nhds (x := x)))
    have hv_const : (fun r ↦ (t r)⁻¹ • ((x + t r • v) - x)) = fun _ ↦ v := funext fun r ↦ by
      have htr : t r ≠ 0 := fun h0 ↦ by
        have := (le_max_right r 1).trans_lt (ht_gt r); rw [h0, abs_zero] at this; linarith
      rw [add_sub_cancel_left, inv_smul_smul₀ htr]
    rw [hv_const, zero_smul] at hv_lim
    exact hv (tendsto_nhds_unique tendsto_const_nhds hv_lim)

end TopologicalBridges

namespace Convex

section DubinsTheorem

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `s ⊆ E` is convex, linearly closed, and linearly bounded, then for every `z ∈ s` and
`v ≠ 0`, the line slice `{t : ℝ | z + t • v ∈ s}` equals `Set.Icc a b` for some `a ≤ 0 ≤ b`. -/
theorem exists_Icc_eq_lineSlice {s : Set E} (hs : Convex ℝ s) (hcl : s.IsLinearlyClosed)
    (hbdd : s.IsLinearlyBounded) {z v : E} (hz : z ∈ s) (hv : v ≠ 0) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ {t : ℝ | z + t • v ∈ s} = Set.Icc a b := by
  set I : Set ℝ := {t : ℝ | z + t • v ∈ s}
  have h0 : (0 : ℝ) ∈ I := by simpa [I] using hz
  have hI_conv : Convex ℝ I :=
    (show I = AffineMap.lineMap z (z + v) ⁻¹' s by
      ext t; simp [I, AffineMap.lineMap_apply_module', add_comm]) ▸
        hs.affine_preimage (AffineMap.lineMap z (z + v))
  have hI_cpt : IsCompact I := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl z v, hbdd z v hv⟩
  exact ⟨sInf I, sSup I, csInf_le hI_cpt.bddBelow h0, le_csSup hI_cpt.bddAbove h0,
    eq_Icc_of_connected_compact ⟨⟨0, h0⟩, Real.convex_iff_isPreconnected.mp hI_conv⟩ hI_cpt⟩

private lemma exists_ne_zero_add_sub_mem_of_notMem_extremePoints {s : Set E} (hs : Convex ℝ s)
    {z : E} (hz : z ∈ s) (hnot : z ∉ s.extremePoints ℝ) :
    ∃ v : E, v ≠ 0 ∧ z + v ∈ s ∧ z - v ∈ s := by
  rw [mem_extremePoints_iff_left] at hnot; push Not at hnot
  obtain ⟨x₁, hx₁, x₂, hx₂, ⟨a, b, ha, hb, hab, hz_eq⟩, hx₁z⟩ := hnot hz
  set m : ℝ := min a b / 2
  have hm_pos : 0 < m := half_pos (lt_min ha hb)
  have hm_a : m ≤ a := (half_le_self (le_min ha.le hb.le)).trans (min_le_left a b)
  have hm_b : m ≤ b := (half_le_self (le_min ha.le hb.le)).trans (min_le_right a b)
  have hx₁x₂ : x₁ - x₂ ≠ 0 := fun h0 ↦ hx₁z <| by
    rw [← hz_eq, (sub_eq_zero.mp h0).symm, ← add_smul, hab, one_smul]
  refine ⟨m • (x₁ - x₂), smul_ne_zero hm_pos.ne' hx₁x₂, ?_, ?_⟩
  · exact (show z + m • (x₁ - x₂) = (a + m) • x₁ + (b - m) • x₂ by
      rw [← hz_eq, smul_sub, add_smul, sub_smul]; abel) ▸
        hs hx₁ hx₂ (by linarith) (by linarith) (by linarith)
  · exact (show z - m • (x₁ - x₂) = (a - m) • x₁ + (b + m) • x₂ by
      rw [← hz_eq, smul_sub, add_smul, sub_smul]; abel) ▸
        hs hx₁ hx₂ (by linarith) (by linarith) (by linarith)

private lemma lower_endpoint_mem_extremePoints_of_inter_hyperplane {s : Set E} (hs : Convex ℝ s)
    {ℓ : E →ₗ[ℝ] ℝ} {c : ℝ} {z v : E}
    (hz : z ∈ (s ∩ {x : E | ℓ x = c}).extremePoints ℝ) (hv_pos : 0 < ℓ v)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hslice : {t : ℝ | z + t • v ∈ s} = Set.Icc a b) :
    z + a • v ∈ s.extremePoints ℝ := by
  have hz_ℓ : ℓ z = c := hz.1.2
  set x₁ : E := z + a • v
  set x₂ : E := z + b • v
  have hx₁_s : x₁ ∈ s :=
    show a ∈ {t : ℝ | z + t • v ∈ s} by rw [hslice]; exact ⟨le_rfl, ha.le.trans hb.le⟩
  have hx₂_s : x₂ ∈ s :=
    show b ∈ {t : ℝ | z + t • v ∈ s} by rw [hslice]; exact ⟨ha.le.trans hb.le, le_rfl⟩
  have hℓ_x₁ : ℓ x₁ < c := by
    have : ℓ x₁ = c + a * ℓ v := by simp [x₁, hz_ℓ]
    nlinarith
  have hℓ_x₂ : c < ℓ x₂ := by
    have : ℓ x₂ = c + b * ℓ v := by simp [x₂, hz_ℓ]
    nlinarith
  by_contra hx₁_not
  obtain ⟨w, hw_ne, hwp, hwm⟩ :=
    exists_ne_zero_add_sub_mem_of_notMem_extremePoints hs hx₁_s hx₁_not
  set ε : ℝ := min 1 ((c - ℓ x₁) / (2 * |ℓ w| + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hℓ_x₁) (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_lt_c : ε * |ℓ w| < c - ℓ x₁ := by
    have h1 : ε * (2 * |ℓ w| + 1) ≤ c - ℓ x₁ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right 1 ((c - ℓ x₁) / (2 * |ℓ w| + 1)))
    nlinarith [abs_nonneg (ℓ w)]
  set w' : E := ε • w
  have hw'_ne : w' ≠ 0 := smul_ne_zero hε_pos.ne' hw_ne
  set p₁ : E := x₁ + w'
  set p₂ : E := x₁ - w'
  have hp₁_s : p₁ ∈ s :=
    (show p₁ = (1 - ε) • x₁ + ε • (x₁ + w) by
      simp only [p₁, w', smul_add, sub_smul, one_smul]; abel) ▸
        hs hx₁_s hwp (by linarith) hε_pos.le (by linarith)
  have hp₂_s : p₂ ∈ s :=
    (show p₂ = (1 - ε) • x₁ + ε • (x₁ - w) by
      simp only [p₂, w', smul_sub, sub_smul, one_smul]; abel) ▸
        hs hx₁_s hwm (by linarith) hε_pos.le (by linarith)
  have hℓ_p₁ : ℓ p₁ < c := by
    have : ℓ p₁ = ℓ x₁ + ε * ℓ w := by simp [p₁, w']
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (ℓ w)) hε_pos.le]
  have hℓ_p₂ : ℓ p₂ < c := by
    have : ℓ p₂ = ℓ x₁ - ε * ℓ w := by simp [p₂, w']
    have : -(ε * |ℓ w|) ≤ ε * ℓ w := by nlinarith [neg_abs_le (ℓ w)]
    linarith
  set d₁ : ℝ := ℓ x₂ - ℓ p₁
  set d₂ : ℝ := ℓ x₂ - ℓ p₂
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₂_pos : 0 < d₂ := by dsimp [d₂]; linarith
  set t₁ : ℝ := (c - ℓ p₁) / d₁
  set t₂ : ℝ := (c - ℓ p₂) / d₂
  have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hℓ_p₁) hd₁_pos
  have ht₂_pos : 0 < t₂ := div_pos (sub_pos.mpr hℓ_p₂) hd₂_pos
  have ht₁_lt : t₁ < 1 := (div_lt_one hd₁_pos).mpr (by dsimp [d₁]; linarith)
  have ht₂_lt : t₂ < 1 := (div_lt_one hd₂_pos).mpr (by dsimp [d₂]; linarith)
  set q₁ : E := (1 - t₁) • p₁ + t₁ • x₂
  set q₂ : E := (1 - t₂) • p₂ + t₂ • x₂
  have hq₁_inter : q₁ ∈ s ∩ {x : E | ℓ x = c} :=
    ⟨hs hp₁_s hx₂_s (by linarith) ht₁_pos.le (by linarith), by
      simp only [Set.mem_ofPred_eq, q₁, map_add, map_smul, smul_eq_mul]
      have htd : t₁ * d₁ = c - ℓ p₁ := div_mul_cancel₀ _ hd₁_pos.ne'; dsimp [d₁] at htd; linarith⟩
  have hq₂_inter : q₂ ∈ s ∩ {x : E | ℓ x = c} :=
    ⟨hs hp₂_s hx₂_s (by linarith) ht₂_pos.le (by linarith), by
      simp only [Set.mem_ofPred_eq, q₂, map_add, map_smul, smul_eq_mul]
      have htd : t₂ * d₂ = c - ℓ p₂ := div_mul_cancel₀ _ hd₂_pos.ne'; dsimp [d₂] at htd; linarith⟩
  set S : ℝ := (1 - t₁) + (1 - t₂)
  have hS_pos : 0 < S := by dsimp [S]; linarith
  set μ₁ : ℝ := (1 - t₂) / S
  set μ₂ : ℝ := (1 - t₁) / S
  have hμ_sum : μ₁ + μ₂ = 1 := by
    dsimp [μ₁, μ₂, S]; rw [← add_div, add_comm (1 - t₂), div_self hS_pos.ne']
  have hcombo : μ₁ • q₁ + μ₂ • q₂ = z := by
    have hw_cancel : μ₁ * (1 - t₁) = μ₂ * (1 - t₂) := by dsimp [μ₁, μ₂]; ring
    set α : ℝ := μ₁ * (1 - t₁) + μ₂ * (1 - t₂)
    set β : ℝ := μ₁ * t₁ + μ₂ * t₂
    have hαβ : α + β = 1 := (show α + β = μ₁ + μ₂ by dsimp [α, β]; ring).trans hμ_sum
    have hq_exp : μ₁ • q₁ + μ₂ • q₂ = α • x₁ + β • x₂ := by
      simp only [q₁, q₂, p₁, p₂, smul_add, smul_sub, smul_smul, α, β, add_smul]
      rw [hw_cancel]; abel
    have hx₁₂_z : α • x₁ + β • x₂ = z + (α * a + β * b) • v := by
      simp only [x₁, x₂, smul_add, smul_smul]
      calc
        α • z + (α * a) • v + (β • z + (β * b) • v)
            = (α • z + β • z) + ((α * a) • v + (β * b) • v) := by abel
        _ = z + (α * a + β * b) • v := by rw [← add_smul, ← add_smul, hαβ, one_smul]
    have hℓ_combo : ℓ (μ₁ • q₁ + μ₂ • q₂) = c := by
      rw [map_add, map_smul, map_smul, hq₁_inter.2, hq₂_inter.2, smul_eq_mul, smul_eq_mul,
        ← add_mul, hμ_sum, one_mul]
    have hℓ_rhs : ℓ (μ₁ • q₁ + μ₂ • q₂) = c + (α * a + β * b) * ℓ v := by
      rw [hq_exp, hx₁₂_z, map_add, map_smul, hz_ℓ, smul_eq_mul]
    have hcoef : α * a + β * b = 0 :=
      (mul_eq_zero.mp (by linarith : (α * a + β * b) * ℓ v = 0)).resolve_right hv_pos.ne'
    rw [hq_exp, hx₁₂_z, hcoef, zero_smul, add_zero]
  have hq₁_eq_z : q₁ = z := hz.2 hq₁_inter hq₂_inter
    ⟨μ₁, μ₂, div_pos (by linarith) hS_pos, div_pos (by linarith) hS_pos, hμ_sum, hcombo⟩
  have h1 : q₁ = z + ((1 - t₁) * a + t₁ * b) • v + (1 - t₁) • w' := by
    simp only [q₁, p₁, x₁, x₂, smul_add, smul_smul]
    calc
      (1 - t₁) • z + ((1 - t₁) * a) • v + (1 - t₁) • w' + (t₁ • z + (t₁ * b) • v)
          = ((1 - t₁) • z + t₁ • z) + (((1 - t₁) * a) • v + (t₁ * b) • v) +
              (1 - t₁) • w' := by abel
      _ = z + ((1 - t₁) * a + t₁ * b) • v + (1 - t₁) • w' := by
        rw [← add_smul, sub_add_cancel, one_smul, ← add_smul]
  have h2 : (1 - t₁) • w' = (-((1 - t₁) * a + t₁ * b)) • v :=
    (eq_neg_of_add_eq_zero_right
      (by simpa [add_assoc] using (congrArg (· - z) (hq₁_eq_z.symm.trans h1)).symm)).trans
      (neg_smul _ _).symm
  set γ : ℝ := (1 - t₁)⁻¹ * (-((1 - t₁) * a + t₁ * b))
  have hγ : w' = γ • v := by rw [← smul_smul, ← h2, inv_smul_smul₀ (sub_pos.mpr ht₁_lt).ne']
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hw'_ne (by rw [hγ, h0, zero_smul])
  have hp₁_mem : a + γ ∈ Set.Icc a b := by
    rw [← hslice]; change z + (a + γ) • v ∈ s
    exact (show z + (a + γ) • v = p₁ by simp only [p₁, x₁, hγ, add_smul, add_assoc]) ▸ hp₁_s
  have hp₂_mem : a - γ ∈ Set.Icc a b := by
    rw [← hslice]; change z + (a - γ) • v ∈ s
    exact (show z + (a - γ) • v = p₂ by simp only [p₂, x₁, hγ, sub_smul]; abel) ▸ hp₂_s
  rcases hγ_ne.lt_or_gt with _ | _ <;> linarith [hp₁_mem.1, hp₂_mem.1]

/-- **Dubins' single-hyperplane extreme point lemma (`p = 1`).**
Every extreme point `z` of `s ∩ {x : E | ℓ x = c}` is either an extreme point of `s`, or a strict
convex combination `(1 - t) • x₁ + t • x₂` (`t ∈ Set.Ioo 0 1`) of two extreme points
`x₁, x₂ ∈ s.extremePoints ℝ` with `ℓ x₁ < c < ℓ x₂`. -/
theorem mem_extremePoints_or_exists_mem_Ioo_extremePoints_of_inter_hyperplane {s : Set E}
    (hs : Convex ℝ s) (hcl : s.IsLinearlyClosed) (hbdd : s.IsLinearlyBounded)
    (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) {z : E}
    (hz : z ∈ (s ∩ {x : E | ℓ x = c}).extremePoints ℝ) :
    z ∈ s.extremePoints ℝ ∨
      ∃ x₁ ∈ s.extremePoints ℝ, ∃ x₂ ∈ s.extremePoints ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        ℓ x₁ < c ∧ c < ℓ x₂ ∧ (1 - t) • x₁ + t • x₂ = z := by
  by_cases hz_ext : z ∈ s.extremePoints ℝ
  · exact Or.inl hz_ext
  refine Or.inr ?_
  have hz_s : z ∈ s := hz.1.1
  have hz_ℓ : ℓ z = c := hz.1.2
  obtain ⟨v₀, hv₀_ne, hv₀_p, hv₀_m⟩ :=
    exists_ne_zero_add_sub_mem_of_notMem_extremePoints hs hz_s hz_ext
  have hℓv₀_ne : ℓ v₀ ≠ 0 := fun h0 ↦ by
    have hp_inter : z + v₀ ∈ s ∩ {x : E | ℓ x = c} :=
      ⟨hv₀_p, by simp [Set.mem_ofPred_eq, map_add, hz_ℓ, h0]⟩
    have hm_inter : z - v₀ ∈ s ∩ {x : E | ℓ x = c} :=
      ⟨hv₀_m, by simp [Set.mem_ofPred_eq, map_sub, hz_ℓ, h0]⟩
    have hz_seg : z ∈ openSegment ℝ (z + v₀) (z - v₀) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      calc
        (1 / 2 : ℝ) • (z + v₀) + (1 / 2 : ℝ) • (z - v₀)
            = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z := by rw [smul_add, smul_sub]; abel
        _ = z := by rw [← add_smul]; norm_num
    exact hv₀_ne (by simpa using congrArg (· - z) (hz.2 hp_inter hm_inter hz_seg))
  obtain ⟨v, hv_ne, hv_pos, hvp, hvm⟩ : ∃ v : E, v ≠ 0 ∧ 0 < ℓ v ∧ z + v ∈ s ∧ z - v ∈ s := by
    rcases hℓv₀_ne.lt_or_gt with hneg | hpos
    · exact ⟨-v₀, neg_ne_zero.mpr hv₀_ne, by simp [map_neg, hneg],
        by simpa [sub_eq_add_neg] using hv₀_m, by simpa [sub_neg_eq_add] using hv₀_p⟩
    · exact ⟨v₀, hv₀_ne, hpos, hv₀_p, hv₀_m⟩
  obtain ⟨a, b, _, _, hslice⟩ := exists_Icc_eq_lineSlice hs hcl hbdd hz_s hv_ne
  have ha_neg : a < 0 := lt_of_le_of_lt
    (show (-1 : ℝ) ∈ Set.Icc a b by
      rw [← hslice]; simpa [sub_eq_add_neg] using hvm).1 neg_one_lt_zero
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one
    (show (1 : ℝ) ∈ Set.Icc a b by rw [← hslice]; simpa using hvp).2
  set x₁ : E := z + a • v
  set x₂ : E := z + b • v
  have hx₁_ext : x₁ ∈ s.extremePoints ℝ :=
    lower_endpoint_mem_extremePoints_of_inter_hyperplane hs hz hv_pos ha_neg hb_pos hslice
  have hx₂_ext : x₂ ∈ s.extremePoints ℝ := by
    have hz_neg : z ∈ (s ∩ {x : E | (-ℓ) x = -c}).extremePoints ℝ :=
      (show {x : E | (-ℓ) x = -c} = {x : E | ℓ x = c} by ext x; simp [neg_inj]).symm ▸ hz
    have hslice_neg : {t : ℝ | z + t • (-v) ∈ s} = Set.Icc (-b) (-a) := by
      ext t
      have hmem : (z + t • (-v) ∈ s) ↔ (-t ∈ {u : ℝ | z + u • v ∈ s}) := by
        simp [smul_neg, neg_smul]
      change z + t • (-v) ∈ s ↔ t ∈ Set.Icc (-b) (-a)
      rw [hmem, hslice, Set.mem_Icc, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simpa [x₂, smul_neg, neg_smul] using
      lower_endpoint_mem_extremePoints_of_inter_hyperplane hs hz_neg (by simp [hv_pos])
        (neg_lt_zero.mpr hb_pos) (neg_pos.mpr ha_neg) hslice_neg
  have hℓ_x₁ : ℓ x₁ < c := by
    have : ℓ x₁ = c + a * ℓ v := by simp [x₁, hz_ℓ]
    nlinarith
  have hℓ_x₂ : c < ℓ x₂ := by
    have : ℓ x₂ = c + b * ℓ v := by simp [x₂, hz_ℓ]
    nlinarith
  have hba_pos : 0 < b - a := by linarith
  set t : ℝ := -a / (b - a)
  refine ⟨x₁, hx₁_ext, x₂, hx₂_ext, t,
    ⟨div_pos (neg_pos.mpr ha_neg) hba_pos, (div_lt_one hba_pos).mpr (by linarith)⟩,
    hℓ_x₁, hℓ_x₂, ?_⟩
  have h1t : 1 - t = b / (b - a) := by dsimp [t]; rw [sub_div' hba_pos.ne']; ring
  have hcoef : (1 - t) * a + t * b = 0 := by
    rw [h1t]; dsimp [t]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; ring
  calc
    (1 - t) • x₁ + t • x₂
        = ((1 - t) • z + ((1 - t) * a) • v) + (t • z + (t * b) • v) := by
          simp only [x₁, x₂, smul_add, smul_smul]
    _ = ((1 - t) • z + t • z) + (((1 - t) * a) • v + (t * b) • v) := by abel
    _ = z + ((1 - t) * a + t * b) • v := by rw [← add_smul, sub_add_cancel, one_smul, ← add_smul]
    _ = z := by rw [hcoef, zero_smul, add_zero]

private lemma mem_convexHull_extremePoints_of_fin_inter (p : ℕ) {s : Set E} (hs : Convex ℝ s)
    (hcl : s.IsLinearlyClosed) (hbdd : s.IsLinearlyBounded)
    (L : E →ₗ[ℝ] (Fin p → ℝ)) (α : Fin p → ℝ) {z : E}
    (hz : z ∈ (s ∩ {x : E | L x = α}).extremePoints ℝ) :
    z ∈ convexHull ℝ (s.extremePoints ℝ) := by
  induction p generalizing s z with
  | zero =>
    have heq : {x : E | L x = α} = Set.univ := by ext x; simp [Subsingleton.elim (L x) α]
    rw [heq, Set.inter_univ] at hz; exact subset_convexHull ℝ _ hz
  | succ p ih =>
    let L' : E →ₗ[ℝ] (Fin p → ℝ) :=
      { toFun := fun x i ↦ L x (Fin.castSucc i), map_add' := fun _ _ ↦ by ext; simp,
        map_smul' := fun _ _ ↦ by ext; simp }
    let α' : Fin p → ℝ := fun i ↦ α (Fin.castSucc i)
    let ℓ : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ L x (Fin.last p), map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
    let s' : Set E := s ∩ {x : E | L' x = α'}
    have hs'_conv : Convex ℝ s' := hs.inter ((convex_singleton α').is_linear_preimage L'.isLinear)
    have hs'_cl : s'.IsLinearlyClosed :=
      hcl.inter (Set.isLinearlyClosed_preimage_linearMap_eq L' α')
    have hinter_eq : s ∩ {x : E | L x = α} = s' ∩ {x : E | ℓ x = α (Fin.last p)} := by
      ext x; simp only [s', Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Fin.castSucc i),
        congrFun h (Fin.last p)⟩, fun ⟨h1, h2⟩ ↦ funext (Fin.lastCases h2 (congrFun h1))⟩
    rw [hinter_eq] at hz
    have hz_s' : z ∈ convexHull ℝ (s'.extremePoints ℝ) := by
      rcases mem_extremePoints_or_exists_mem_Ioo_extremePoints_of_inter_hyperplane
        hs'_conv hs'_cl (hbdd.inter_left _) ℓ (α (Fin.last p)) hz with hz_ext |
          ⟨x₁, hx₁, x₂, hx₂, t, ht, _, _, rfl⟩
      · exact subset_convexHull ℝ _ hz_ext
      · exact (convex_convexHull ℝ _).openSegment_subset (subset_convexHull ℝ _ hx₁)
          (subset_convexHull ℝ _ hx₂) ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
    exact convexHull_min (fun _ hy ↦ ih hs hcl hbdd L' α' hy)
      (convex_convexHull ℝ (s.extremePoints ℝ)) hz_s'

/-- **Dubins' convex-hull containment theorem.**
Every extreme point of a finite affine slice `s ∩ {x : E | L x = α}` (`[Finite ι]`) of a convex,
linearly closed, linearly bounded set `s ⊆ E` belongs to `convexHull ℝ (s.extremePoints ℝ)`. -/
theorem mem_convexHull_extremePoints_of_mem_extremePoints_inter {ι : Type*} [Finite ι]
    {s : Set E} (hs : Convex ℝ s) (hcl : s.IsLinearlyClosed) (hbdd : s.IsLinearlyBounded)
    (L : E →ₗ[ℝ] (ι → ℝ)) (α : ι → ℝ) {z : E}
    (hz : z ∈ (s ∩ {x : E | L x = α}).extremePoints ℝ) :
    z ∈ convexHull ℝ (s.extremePoints ℝ) := by
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let L_fin : E →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    { toFun := fun x j ↦ L x (e.symm j), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  let α_fin : Fin (Fintype.card ι) → ℝ := fun j ↦ α (e.symm j)
  have heq : {x : E | L x = α} = {x : E | L_fin x = α_fin} := by
    ext x; simp only [Set.mem_ofPred_eq, L_fin, α_fin, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h ↦ funext fun j ↦ congrFun h (e.symm j),
      fun h ↦ funext fun i ↦ by simpa using congrFun h (e i)⟩
  rw [heq] at hz
  exact mem_convexHull_extremePoints_of_fin_inter (Fintype.card ι) hs hcl hbdd L_fin α_fin hz

/-- **Dubins' Theorem (finite-support form).**
Every extreme point `z` of a `p`-equation affine slice `s ∩ {x : E | L x = α}` (`[Fintype ι]`,
`p = Fintype.card ι`) of a convex, linearly closed, linearly bounded set `s ⊆ E` is a convex
combination of a finite subset `F ⊆ s.extremePoints ℝ` of size at most `Fintype.card ι + 1`. -/
theorem exists_finset_card_le_convexCombo_extremePoints_of_mem_extremePoints_inter
    {ι : Type*} [Fintype ι] {s : Set E} (hs : Convex ℝ s) (hcl : s.IsLinearlyClosed)
    (hbdd : s.IsLinearlyBounded) (L : E →ₗ[ℝ] (ι → ℝ)) (α : ι → ℝ) {z : E}
    (hz : z ∈ (s ∩ {x : E | L x = α}).extremePoints ℝ) :
    ∃ (F : Finset E) (w : E → ℝ),
      F.card ≤ Fintype.card ι + 1 ∧ (↑F : Set E) ⊆ s.extremePoints ℝ ∧
      (∀ x ∈ F, 0 ≤ w x) ∧ ∑ x ∈ F, w x = 1 ∧ ∑ x ∈ F, w x • x = z := by
  classical
  have hz_conv := mem_convexHull_extremePoints_of_mem_extremePoints_inter hs hcl hbdd L α hz
  have hex : ∃ n : ℕ, ∃ F : Finset E,
      F.card = n ∧ (↑F : Set E) ⊆ s.extremePoints ℝ ∧ z ∈ convexHull ℝ (↑F : Set E) := by
    rw [convexHull_eq_union_convexHull_finite_subsets] at hz_conv
    simp only [Set.mem_iUnion, exists_prop] at hz_conv
    obtain ⟨F, hF_sub, hzF⟩ := hz_conv; exact ⟨F.card, F, rfl, hF_sub, hzF⟩
  set m : ℕ := Nat.find hex
  obtain ⟨F, hF_card, hF_sub, hzF⟩ := Nat.find_spec hex
  obtain ⟨w, hw_nonneg, hw_sum, hw_combo⟩ := Finset.mem_convexHull'.mp hzF
  have erase_mem_lt : ∀ {u : E} (hu : u ∈ F) {w' : E → ℝ},
      (∀ y ∈ F, 0 ≤ w' y) → ∑ y ∈ F, w' y = 1 → ∑ y ∈ F, w' y • y = z → w' u = 0 → False :=
    fun {u} hu {w'} hw'0 hw'1 hw'z hwu ↦ by
      have hz_erase : z ∈ convexHull ℝ (↑(F.erase u) : Set E) := Finset.mem_convexHull'.mpr
        ⟨w', fun y hy ↦ hw'0 y (Finset.mem_of_mem_erase hy), by
          rw [← Finset.insert_erase hu, Finset.sum_insert (Finset.notMem_erase u F),
            hwu, zero_add] at hw'1; exact hw'1, by
          rw [← Finset.insert_erase hu, Finset.sum_insert (Finset.notMem_erase u F),
            hwu, zero_smul, zero_add] at hw'z; exact hw'z⟩
      have hlt : (F.erase u).card < m := by
        have := Finset.card_pos.mpr ⟨u, hu⟩; have := Finset.card_erase_of_mem hu; omega
      exact Nat.find_min hex hlt ⟨F.erase u, rfl,
        (Finset.coe_subset.mpr (Finset.erase_subset u F)).trans hF_sub, hz_erase⟩
  have hw_pos : ∀ x ∈ F, 0 < w x := fun x hxF ↦
    (hw_nonneg x hxF).lt_of_ne' (erase_mem_lt hxF hw_nonneg hw_sum hw_combo)
  have hm_le : m ≤ Fintype.card ι + 1 := by
    by_contra! hm_gt
    have hfinrank : Module.finrank ℝ (ℝ × (ι → ℝ)) = Fintype.card ι + 1 := by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, add_comm]
    have hcard_F : Fintype.card {x // x ∈ F} = m := by rw [Fintype.card_coe, hF_card]
    have hnot_indep : ¬ LinearIndependent ℝ (fun x : {x // x ∈ F} ↦ ((1 : ℝ), L x.1)) :=
      fun hind ↦ by have := hind.fintype_card_le_finrank; omega
    obtain ⟨g, hg_sum, i₀, hgi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_indep
    let δ : E → ℝ := fun x ↦ if hx : x ∈ F then g ⟨x, hx⟩ else 0
    have hδ_sum : ∑ x ∈ F, δ x = 0 := by
      rw [← Finset.sum_coe_sort F]; simpa [δ, Prod.fst_sum] using congrArg Prod.fst hg_sum
    have hδ_L : L (∑ x ∈ F, δ x • x) = 0 := by
      rw [map_sum]; simp only [map_smul]; rw [← Finset.sum_coe_sort F]
      simpa [δ, Prod.snd_sum] using congrArg Prod.snd hg_sum
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (F.filter (fun x ↦ δ x ≠ 0)).exists_min_image
      (fun x ↦ w x / |δ x|) ⟨i₀.1, Finset.mem_filter.mpr ⟨i₀.2, by simpa [δ, i₀.2] using hgi₀⟩⟩
    have hy₀_F : y₀ ∈ F := (Finset.mem_filter.mp hy₀_mem).1
    have hδy₀_ne : δ y₀ ≠ 0 := (Finset.mem_filter.mp hy₀_mem).2
    have hδy₀_abs : 0 < |δ y₀| := abs_pos.mpr hδy₀_ne
    set ε : ℝ := w y₀ / |δ y₀|
    have hε_pos : 0 < ε := div_pos (hw_pos y₀ hy₀_F) hδy₀_abs
    have hw_bound : ∀ x ∈ F, ε * |δ x| ≤ w x := fun x hxF ↦ by
      by_cases hδx : δ x = 0
      · simp [hδx, (hw_pos x hxF).le]
      · exact (le_div_iff₀ (abs_pos.mpr hδx)).mp (hy₀_min x (Finset.mem_filter.mpr ⟨hxF, hδx⟩))
    set y₁ : E := ∑ x ∈ F, (w x + ε * δ x) • x
    set y₂ : E := ∑ x ∈ F, (w x - ε * δ x) • x
    have hy₁_eq : y₁ = z + ε • ∑ x ∈ F, δ x • x := by
      simp only [y₁, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hw_combo]
    have hy₂_eq : y₂ = z - ε • ∑ x ∈ F, δ x • x := by
      simp only [y₂, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hw_combo]
    have hy₁_nonneg : ∀ x ∈ F, 0 ≤ w x + ε * δ x := fun x hxF ↦ by
      nlinarith [hw_bound x hxF, neg_abs_le (δ x), hε_pos]
    have hy₂_nonneg : ∀ x ∈ F, 0 ≤ w x - ε * δ x := fun x hxF ↦ by
      nlinarith [hw_bound x hxF, le_abs_self (δ x), hε_pos]
    have hy₁_sum : ∑ x ∈ F, (w x + ε * δ x) = 1 := by
      rw [Finset.sum_add_distrib, hw_sum, ← Finset.mul_sum, hδ_sum, mul_zero, add_zero]
    have hy₂_sum : ∑ x ∈ F, (w x - ε * δ x) = 1 := by
      rw [Finset.sum_sub_distrib, hw_sum, ← Finset.mul_sum, hδ_sum, mul_zero, sub_zero]
    have hy₁_inter : y₁ ∈ s ∩ {x : E | L x = α} :=
      ⟨convexHull_min (hF_sub.trans extremePoints_subset) hs
        (Finset.mem_convexHull'.mpr ⟨_, hy₁_nonneg, hy₁_sum, rfl⟩),
       by rw [Set.mem_ofPred_eq, hy₁_eq, map_add, map_smul, hδ_L, smul_zero, add_zero, hz.1.2]⟩
    have hy₂_inter : y₂ ∈ s ∩ {x : E | L x = α} :=
      ⟨convexHull_min (hF_sub.trans extremePoints_subset) hs
        (Finset.mem_convexHull'.mpr ⟨_, hy₂_nonneg, hy₂_sum, rfl⟩),
       by rw [Set.mem_ofPred_eq, hy₂_eq, map_sub, map_smul, hδ_L, smul_zero, sub_zero, hz.1.2]⟩
    have hz_seg : z ∈ openSegment ℝ y₁ y₂ := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      calc
        (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
            = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z := by
              rw [hy₁_eq, hy₂_eq, smul_add, smul_sub]; abel
        _ = z := by rw [← add_smul]; norm_num
    have hy₁_eq_z : y₁ = z := hz.2 hy₁_inter hy₂_inter hz_seg
    have hy₂_eq_z : y₂ = z := (mem_extremePoints.mp hz).2 y₁ hy₁_inter y₂ hy₂_inter hz_seg |>.2
    have hmul : ε * |δ y₀| = w y₀ := div_mul_cancel₀ _ hδy₀_abs.ne'
    rcases hδy₀_ne.lt_or_gt with hneg | hpos
    · exact erase_mem_lt hy₀_F hy₁_nonneg hy₁_sum hy₁_eq_z
        (by rw [abs_of_neg hneg] at hmul; linarith)
    · exact erase_mem_lt hy₀_F hy₂_nonneg hy₂_sum hy₂_eq_z
        (by rw [abs_of_pos hpos] at hmul; linarith)
  exact ⟨F, w, hF_card.trans_le hm_le, hF_sub, hw_nonneg, hw_sum, hw_combo⟩

private lemma sum_dite_lt_card_eq {α M : Type*} [AddCommMonoid M] (F : Finset α) {n : ℕ}
    (hcard : F.card ≤ n) (f : ↥F → M) :
    (∑ i : Fin n, if h : i.1 < F.card then f (F.equivFin.symm ⟨i.1, h⟩) else 0) =
      ∑ u : ↥F, f u := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hcard)))
    (fun i _ hi ↦ by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply] at hi
      split_ifs with h
      · exfalso; exact hi ⟨⟨i.1, h⟩, Fin.ext rfl⟩
      · rfl), Finset.sum_map]
  exact (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.castLEEmb_apply, j.isLt]).trans
    (F.equivFin.symm.sum_comp f)

/-- **Dubins' Theorem (`Fin (p + 1)`-indexed convex combination form).**
For any convex, linearly closed, linearly bounded subset `s ⊆ E` and any linear map
`L : E →ₗ[ℝ] (Fin p → ℝ)` of `p` linear functionals, every extreme point `z` of the affine slice
`s ∩ {x : E | L x = α}` equals `∑ i : Fin (p + 1), w i • e i` for nonnegative weights summing to
`1` and extreme points `e i ∈ s.extremePoints ℝ`. -/
theorem exists_fin_convexCombo_mem_extremePoints_of_mem_extremePoints_inter {p : ℕ}
    {s : Set E} (hs : Convex ℝ s) (hcl : s.IsLinearlyClosed) (hbdd : s.IsLinearlyBounded)
    (L : E →ₗ[ℝ] (Fin p → ℝ)) (α : Fin p → ℝ) {z : E}
    (hz : z ∈ (s ∩ {x : E | L x = α}).extremePoints ℝ) :
    ∃ (w : Fin (p + 1) → ℝ) (e : Fin (p + 1) → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, e i ∈ s.extremePoints ℝ) ∧ ∑ i, w i • e i = z := by
  obtain ⟨F, w₀, hcard_raw, hsub, hw0, hw1, hwz⟩ :=
    exists_finset_card_le_convexCombo_extremePoints_of_mem_extremePoints_inter hs hcl hbdd L α hz
  have hcard : F.card ≤ p + 1 := by simpa using hcard_raw
  obtain ⟨x₀, hx₀⟩ : F.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hw1; exact zero_ne_one hw1
  let idx : Fin F.card ≃ ↥F := F.equivFin.symm
  refine ⟨fun i ↦ if h : i.1 < F.card then w₀ (idx ⟨i.1, h⟩).1 else 0,
    fun i ↦ if h : i.1 < F.card then (idx ⟨i.1, h⟩).1 else x₀,
    fun i ↦ by dsimp only; split_ifs with h; exacts [hw0 _ (idx ⟨i.1, h⟩).2, le_rfl],
    (sum_dite_lt_card_eq F hcard fun u ↦ w₀ u.1).trans ((Finset.sum_coe_sort F w₀).trans hw1),
    fun i ↦ by dsimp only; split_ifs with h; exacts [hsub (idx ⟨i.1, h⟩).2, hsub hx₀], ?_⟩
  have hsmul : (∑ i : Fin (p + 1),
      (if h : i.1 < F.card then w₀ (idx ⟨i.1, h⟩).1 else 0) •
        (if h : i.1 < F.card then (idx ⟨i.1, h⟩).1 else x₀)) =
      ∑ i : Fin (p + 1), if h : i.1 < F.card then
        w₀ (idx ⟨i.1, h⟩).1 • (idx ⟨i.1, h⟩).1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  exact hsmul.trans
    ((sum_dite_lt_card_eq F hcard fun u ↦ w₀ u.1 • u.1).trans
      ((Finset.sum_coe_sort F fun x ↦ w₀ x • x).trans hwz))

/-- **Dubins' Theorem (`[Fintype ι]` / `Option ι`-indexed convex combination form).**
For any finite index type `ι` (`[Fintype ι]`), any convex, linearly closed, linearly bounded set
`s ⊆ E`, and any linear map `L : E →ₗ[ℝ] (ι → ℝ)`, every extreme point `z` of the affine slice
`s ∩ {x : E | L x = α}` is an `Option ι`-indexed convex combination of extreme points of `s`
(`Fintype.card (Option ι) = Fintype.card ι + 1`). -/
theorem exists_fintype_convexCombo_mem_extremePoints_of_mem_extremePoints_inter
    {ι : Type*} [Fintype ι] {s : Set E} (hs : Convex ℝ s) (hcl : s.IsLinearlyClosed)
    (hbdd : s.IsLinearlyBounded) (L : E →ₗ[ℝ] (ι → ℝ)) (α : ι → ℝ) {z : E}
    (hz : z ∈ (s ∩ {x : E | L x = α}).extremePoints ℝ) :
    ∃ (w : Option ι → ℝ) (e : Option ι → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, e i ∈ s.extremePoints ℝ) ∧ ∑ i, w i • e i = z := by
  let eqι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let L_fin : E →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    { toFun := fun x j ↦ L x (eqι.symm j), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  let α_fin : Fin (Fintype.card ι) → ℝ := fun j ↦ α (eqι.symm j)
  have heq : {x : E | L x = α} = {x : E | L_fin x = α_fin} := by
    ext x; simp only [Set.mem_ofPred_eq, L_fin, α_fin, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h ↦ funext fun j ↦ congrFun h (eqι.symm j),
      fun h ↦ funext fun i ↦ by simpa using congrFun h (eqι i)⟩
  rw [heq] at hz
  obtain ⟨w_fin, e_fin, hw0, hw1, he_ext, hwz⟩ :=
    exists_fin_convexCombo_mem_extremePoints_of_mem_extremePoints_inter hs hcl hbdd L_fin α_fin hz
  let eqOpt : Option ι ≃ Fin (Fintype.card ι + 1) :=
    (Equiv.optionCongr eqι).trans (finSuccEquiv (Fintype.card ι)).symm
  refine ⟨w_fin ∘ eqOpt, e_fin ∘ eqOpt, fun i ↦ hw0 (eqOpt i), ?_, fun i ↦ he_ext (eqOpt i), ?_⟩
  · simpa [Function.comp_def] using (eqOpt.sum_comp w_fin).trans hw1
  · simpa [Function.comp_def] using (eqOpt.sum_comp (fun j ↦ w_fin j • e_fin j)).trans hwz

end DubinsTheorem

end Convex

section Witnesses

/-- Sharpness witness: the open unit interval `Set.Ioo (0 : ℝ) 1` is not linearly closed. -/
theorem Set.not_isLinearlyClosed_Ioo : ¬ (Set.Ioo (0 : ℝ) 1).IsLinearlyClosed := by
  rw [Set.isLinearlyClosed_iff]; intro hcl
  have h1 : IsClosed (Set.Ioo (0 : ℝ) 1) :=
    (show {t : ℝ | (0 : ℝ) + t • (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1} = Set.Ioo (0 : ℝ) 1 by
      ext t; simp) ▸ hcl 0 1
  have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact ⟨le_rfl, zero_le_one⟩
  rw [h1.closure_eq] at hmem; exact lt_irrefl 0 hmem.1

/-- Sharpness witness: the closed half-line `Set.Ici (0 : ℝ)` is not linearly bounded. -/
theorem Set.not_isLinearlyBounded_Ici : ¬ (Set.Ici (0 : ℝ)).IsLinearlyBounded := by
  rw [Set.isLinearlyBounded_iff]; intro hbdd
  obtain ⟨R, hR⟩ := (hbdd 0 1 one_ne_zero).subset_closedBall 0
  have hmem : max R 0 + 1 ∈ {t : ℝ | (0 : ℝ) + t • (1 : ℝ) ∈ Set.Ici (0 : ℝ)} := by
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, smul_eq_mul, mul_one, zero_add]
    linarith [le_max_right R 0]
  have hle : |max R 0 + 1| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_0_eq_abs] using hR hmem
  linarith [le_abs_self (max R 0 + 1), le_max_left R 0]

/-- Concrete 2D witness for Dubins' theorem on `[0, 1] × [0, 1] ⊆ ℝ × ℝ` sliced by
`x + y = 1 / 2`: `(1 / 2, 0)` is an extreme point of the slice, is not an extreme point of the
square, and is the midpoint of the two extreme points `(0, 0)` and `(1, 0)`. -/
theorem Convex.unitSquare_slice_mem_extremePoints_and_convexCombo :
    let sq : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
    let ℓ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
    let z : ℝ × ℝ := (1 / 2, 0)
    Convex ℝ sq ∧ sq.IsLinearlyClosed ∧ sq.IsLinearlyBounded ∧
      z ∈ (sq ∩ {p : ℝ × ℝ | ℓ p = 1 / 2}).extremePoints ℝ ∧
      z ∉ sq.extremePoints ℝ ∧
      ((0 : ℝ × ℝ) ∈ sq.extremePoints ℝ ∧ ((1 : ℝ), (0 : ℝ)) ∈ sq.extremePoints ℝ ∧
        (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) = z) := by
  intro sq ℓ z
  have hsq_cpt : IsCompact sq := isCompact_Icc.prod isCompact_Icc
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), hsq_cpt.isClosed.isLinearlyClosed,
    hsq_cpt.isLinearlyBounded, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨by norm_num, by norm_num⟩, by simp [ℓ, z]⟩, ?_⟩
    rintro ⟨x₁, y₁⟩ ⟨⟨hx₁, hy₁⟩, hℓ₁⟩ ⟨x₂, y₂⟩ ⟨⟨hx₂, hy₂⟩, _⟩ ⟨a, b, ha, hb, _, heq⟩
    have hy_sum : a * y₁ + b * y₂ = 0 := by simpa [z] using congrArg Prod.snd heq
    have hy₁0 : y₁ = 0 := by nlinarith [hy₁.1, hy₂.1]
    have hx₁_eq : x₁ = 1 / 2 := by
      have hsum : x₁ + y₁ = 1 / 2 := by simpa [ℓ] using hℓ₁
      linarith
    ext <;> simp [z, hx₁_eq, hy₁0]
  · intro hz_ext
    have hseg : z ∈ openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by ext <;> norm_num [z]⟩
    have h0_sq : ((0 : ℝ), (0 : ℝ)) ∈ sq := ⟨by norm_num, by norm_num⟩
    have h1_sq : ((1 : ℝ), (0 : ℝ)) ∈ sq := ⟨by norm_num, by norm_num⟩
    have := congrArg Prod.fst (hz_ext.2 h0_sq h1_sq hseg)
    norm_num [z] at this
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ⟨a, b, ha, hb, _, heq⟩
    have hx_sum : a * x₁ + b * x₂ = 0 := by simpa using congrArg Prod.fst heq
    have hy_sum : a * y₁ + b * y₂ = 0 := by simpa using congrArg Prod.snd heq
    ext <;> dsimp <;> nlinarith [hx₁.1, hx₂.1, hy₁.1, hy₂.1]
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ⟨a, b, ha, hb, hab, heq⟩
    have hx_sum : a * x₁ + b * x₂ = 1 := by simpa using congrArg Prod.fst heq
    have hy_sum : a * y₁ + b * y₂ = 0 := by simpa using congrArg Prod.snd heq
    ext <;> dsimp <;> nlinarith [hx₁.2, hx₂.2, hy₁.1, hy₂.1]
  · ext <;> norm_num [z]

end Witnesses
