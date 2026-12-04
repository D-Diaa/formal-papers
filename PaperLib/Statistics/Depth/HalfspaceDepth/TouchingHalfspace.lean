module

public import PaperLib.Statistics.Depth.HalfspaceDepth.FlagHalfspace
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Touching Halfspaces of Central Regions via Inverse Ray Limits

This module develops the Laketa–Nagy (2022) touching-halfspace / inverse ray basis lemma for
halfspace depth central regions in finite-dimensional real inner product spaces:

1. **Touching-halfspace / inverse ray basis lemma**:
  - `PaperLib.ProbabilityTheory.exists_isTouchingHalfspace_of_disjoint_openSegment`:
    given `0 < α`, `x ∉ centralRegion μ α`, and a nonempty convex extreme subset `F` of
    `centralRegion μ α` such that every open segment `openSegment ℝ x y` (`y ∈ F`) is disjoint
    from `centralRegion μ α`, there exists a touching halfspace `H` of `centralRegion μ α`
    satisfying `μ.real (interior H) ≤ α`, `x ∈ H`, and `F ⊆ frontier H`.
  - `PaperLib.ProbabilityTheory.exists_isTouchingHalfspace_of_disjoint_openSegment_of_nonempty`
    weakens `F.Nonempty` to `(centralRegion μ α).Nonempty` by selecting a first entry point along
    a segment into the closed set `centralRegion μ α` when `F = ∅`.
2. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: explicit planar witnesses for
   `Measure.dirac 0` at level `1 / 2` both for `F = {0}` and for `F = ∅`.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_isTouchingHalfspace_of_disjoint_openSegment`
* `PaperLib.ProbabilityTheory.exists_isTouchingHalfspace_of_disjoint_openSegment_of_nonempty`
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Laketa–Nagy Touching-Halfspace / Inverse Ray Basis Lemma -/

section InverseRayBasis

private lemma inner_sub_eq_zero_of_mem_intrinsicInterior_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {z y u : E}
    (hz : z ∈ intrinsicInterior ℝ C) (hy : y ∈ C)
    (hnonneg : ∀ w ∈ C, 0 ≤ ⟪w - z, u⟫_ℝ) :
    ⟪y - z, u⟫_ℝ = 0 := by
  refine le_antisymm ?_ (hnonneg y hy)
  by_cases hyz : y = z
  · simp [hyz]
  · obtain ⟨zA, hzA_int, rfl⟩ := mem_intrinsicInterior.mp hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzA_int)
    have hnorm_pos : 0 < ‖y - (zA : E)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    let ε : ℝ := r / (2 * ‖y - (zA : E)‖)
    have hε_pos : 0 < ε := by positivity
    have hw_dir :
        ((zA : E) - ε • (y - (zA : E))) -ᵥ (zA : E) ∈ (affineSpan ℝ C).direction := by
      rw [vsub_eq_sub, sub_sub_cancel_left]
      exact (affineSpan ℝ C).direction.neg_mem ((affineSpan ℝ C).direction.smul_mem ε
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) zA.2))
    have hw_mem : (zA : E) - ε • (y - (zA : E)) ∈ (affineSpan ℝ C : Set E) :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem zA.2 _).mp hw_dir
    let wA : affineSpan ℝ C := ⟨(zA : E) - ε • (y - (zA : E)), hw_mem⟩
    have hwA_ball : wA ∈ Metric.ball zA r := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      change ‖(zA : E) - ε • (y - (zA : E)) - (zA : E)‖ < r
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      have hmul : ε * ‖y - (zA : E)‖ = r / 2 := by
        simp only [ε]
        field_simp
      linarith
    have hw_nonneg : 0 ≤ ⟪(wA : E) - (zA : E), u⟫_ℝ := hnonneg (wA : E) (hr_sub hwA_ball)
    change 0 ≤ ⟪(zA : E) - ε • (y - (zA : E)) - (zA : E), u⟫_ℝ at hw_nonneg
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonneg] at hw_nonneg
    exact nonpos_of_mul_nonpos_right hw_nonneg hε_pos

private lemma exists_isTouchingHalfspace_of_disjoint_openSegment_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {α : ℝ} (hα : 0 < α)
    {x : E} (_hx : x ∉ centralRegion μ α) {F : Set E}
    (hF_ne : F.Nonempty) (hF_conv : Convex ℝ F) (hF_sub : F ⊆ centralRegion μ α)
    (hL : ∀ y ∈ F, Disjoint (openSegment ℝ x y) (centralRegion μ α)) :
    ∃ H : Set E, IsTouchingHalfspace H (centralRegion μ α) ∧
      μ.real (interior H) ≤ α ∧ x ∈ H ∧ F ⊆ frontier H := by
  classical
  obtain ⟨y₀, hy₀_int⟩ := hF_ne.intrinsicInterior hF_conv
  have hy₀F : y₀ ∈ F := intrinsicInterior_subset hy₀_int
  have hy₀C : y₀ ∈ centralRegion μ α := hF_sub hy₀F
  let tseq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have htseq_pos : ∀ n : ℕ, 0 < tseq n := fun n ↦ by positivity
  have htseq_lt : ∀ n : ℕ, tseq n < 1 := fun n ↦ by
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact (div_lt_one (by positivity)).mpr hgt
  let xseq : ℕ → E := fun n ↦ (1 - tseq n) • y₀ + tseq n • x
  have hxseq_seg : ∀ n : ℕ, xseq n ∈ openSegment ℝ x y₀ := by
    intro n
    rw [openSegment_symm]
    exact ⟨1 - tseq n, tseq n, sub_pos.mpr (htseq_lt n), htseq_pos n, sub_add_cancel 1 _, rfl⟩
  have hxseq_lt : ∀ n : ℕ, halfspaceDepth μ (xseq n) < α := by
    intro n
    have hnot : xseq n ∉ centralRegion μ α :=
      Set.disjoint_left.mp (hL y₀ hy₀F) (hxseq_seg n)
    simpa [mem_centralRegion_iff] using hnot
  have hex_u : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ μ.real {z : E | ⟪z - xseq n, u⟫_ℝ ≤ 0} < α := by
    intro n
    obtain ⟨Hn, hHn_mem, hHn_lt⟩ := exists_mem_closedHalfspacesThrough_lt (hxseq_lt n)
    obtain ⟨w, hw_ne, hw_eq⟩ := mem_closedHalfspacesThrough_iff.mp hHn_mem
    refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw_ne, ?_⟩
    have hset : {z : E | ⟪z - xseq n, ‖w‖⁻¹ • w⟫_ℝ ≤ 0} = Hn := by
      rw [hw_eq]
      ext z
      have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
      simp only [Set.mem_ofPred_eq, real_inner_smul_right]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hpos,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) h⟩
    rwa [hset]
  choose u hu_norm hu_lt using hex_u
  have hc_pos : ∀ (n : ℕ) (c : E), c ∈ centralRegion μ α → 0 < ⟪c - xseq n, u n⟫_ℝ := by
    intro n c hc
    by_contra hle
    push Not at hle
    have hun_ne : u n ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm n]; exact one_ne_zero)
    let Hc : Set E := {z : E | ⟪z - c, u n⟫_ℝ ≤ 0}
    have hHc_mem : Hc ∈ closedHalfspacesThrough c := ⟨u n, hun_ne, rfl⟩
    have hHc_sub : Hc ⊆ {z : E | ⟪z - xseq n, u n⟫_ℝ ≤ 0} := by
      intro z hz
      simp only [Hc, Set.mem_ofPred_eq] at hz ⊢
      have hsplit : z - xseq n = (z - c) + (c - xseq n) := by abel
      rw [hsplit, inner_add_left]
      linarith
    have hle_α : α ≤ μ.real {z : E | ⟪z - xseq n, u n⟫_ℝ ≤ 0} :=
      (mem_centralRegion_iff.mp hc).trans
        ((halfspaceDepth_le_of_mem hHc_mem).trans
          (measureReal_mono hHc_sub (measure_ne_top μ _)))
    linarith [hu_lt n]
  have hx_neg : ∀ n : ℕ, ⟪x - y₀, u n⟫_ℝ < 0 := by
    intro n
    have hy₀_pos := hc_pos n y₀ hy₀C
    have hsplit : y₀ - xseq n = tseq n • (y₀ - x) := by
      calc y₀ - ((1 - tseq n) • y₀ + tseq n • x)
          = (1 - (1 - tseq n)) • y₀ - tseq n • x := by
            simp only [sub_smul, one_smul]; abel
        _ = tseq n • (y₀ - x) := by simp [smul_sub]
    rw [hsplit, real_inner_smul_left] at hy₀_pos
    have hyx_pos : 0 < ⟪y₀ - x, u n⟫_ℝ := pos_of_mul_pos_right hy₀_pos (le_of_lt (htseq_pos n))
    rw [← neg_sub y₀ x, inner_neg_left]
    linarith
  obtain ⟨u₀, hu₀_mem, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (fun n ↦ mem_sphere_zero_iff_norm.mpr (hu_norm n))
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  have htseq_tend : Tendsto tseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).comp
        (tendsto_add_atTop_nat 1)
    refine h1.congr fun n ↦ ?_
    simp [tseq, Nat.cast_add, add_assoc, one_add_one_eq_two]
  have hxseq_tend : Tendsto (fun k ↦ xseq (ψ k)) atTop (𝓝 y₀) := by
    have ht : Tendsto (fun k ↦ tseq (ψ k)) atTop (𝓝 0) := htseq_tend.comp hψ_mono.tendsto_atTop
    have hcomb : Tendsto (fun k ↦ (1 - tseq (ψ k)) • y₀ + tseq (ψ k) • x) atTop
        (𝓝 ((1 - (0 : ℝ)) • y₀ + (0 : ℝ) • x)) :=
      ((tendsto_const_nhds.sub ht).smul tendsto_const_nhds).add (ht.smul tendsto_const_nhds)
    simpa [xseq] using hcomb
  let H : Set E := {z : E | ⟪z - y₀, u₀⟫_ℝ ≤ 0}
  have hH_eq : H = {z : E | ⟪z, u₀⟫_ℝ ≤ ⟪y₀, u₀⟫_ℝ} := by
    ext z
    simp only [H, Set.mem_ofPred_eq, inner_sub_left, sub_nonpos]
  have hH_closed : IsClosedHalfspace H := ⟨u₀, hu₀_ne, ⟪y₀, u₀⟫_ℝ, hH_eq⟩
  have hH_int : interior H = {z : E | ⟪z - y₀, u₀⟫_ℝ < 0} := by
    rw [hH_eq, IsClosedHalfspace.interior_eq hu₀_ne ⟪y₀, u₀⟫_ℝ]
    ext z
    simp only [Set.mem_ofPred_eq, inner_sub_left, sub_lt_zero]
  have hH_front : frontier H = {z : E | ⟪z - y₀, u₀⟫_ℝ = 0} := by
    rw [hH_eq, IsClosedHalfspace.frontier_eq hu₀_ne ⟪y₀, u₀⟫_ℝ]
    ext z
    simp only [Set.mem_ofPred_eq, inner_sub_left, sub_eq_zero]
  have hx_mem_H : x ∈ H := by
    simp only [H, Set.mem_ofPred_eq]
    have htend_x : Tendsto (fun k ↦ ⟪x - y₀, u (ψ k)⟫_ℝ) atTop (𝓝 ⟪x - y₀, u₀⟫_ℝ) :=
      tendsto_const_nhds.inner hψ_tend
    exact le_of_tendsto htend_x (Eventually.of_forall fun k ↦ le_of_lt (hx_neg (ψ k)))
  have hc_nonneg : ∀ c ∈ centralRegion μ α, 0 ≤ ⟪c - y₀, u₀⟫_ℝ := by
    intro c hc
    have htend_c : Tendsto (fun k ↦ ⟪c - xseq (ψ k), u (ψ k)⟫_ℝ) atTop (𝓝 ⟪c - y₀, u₀⟫_ℝ) :=
      (tendsto_const_nhds.sub hxseq_tend).inner hψ_tend
    exact ge_of_tendsto htend_c (Eventually.of_forall fun k ↦ le_of_lt (hc_pos (ψ k) c hc))
  have htouch : IsTouchingHalfspace H (centralRegion μ α) := by
    refine ⟨hH_closed, ⟨y₀, by simp [H], hy₀C⟩, ?_⟩
    rw [hH_int, Set.disjoint_left]
    intro c hc_int hc_reg
    simp only [Set.mem_ofPred_eq] at hc_int
    linarith [hc_nonneg c hc_reg]
  have hF_front : F ⊆ frontier H := by
    intro y hyF
    rw [hH_front, Set.mem_ofPred_eq]
    exact inner_sub_eq_zero_of_mem_intrinsicInterior_of_nonneg hy₀_int hyF
      (fun w hw ↦ hc_nonneg w (hF_sub hw))
  have hint_le : μ.real (interior H) ≤ α := by
    let Hk : ℕ → Set E := fun k ↦ {z : E | ⟪z - xseq (ψ k), u (ψ k)⟫_ℝ ≤ 0}
    let Eseq : ℕ → Set E := fun K ↦ ⋂ k : ℕ, ⋂ (_ : K ≤ k), Hk k
    have hEseq_mono : Monotone Eseq := by
      intro K₁ K₂ hK z hz
      rw [Set.mem_iInter] at hz ⊢
      intro k
      rw [Set.mem_iInter]
      intro hk
      exact Set.mem_iInter.mp (hz k) (le_trans hK hk)
    have hint_sub : interior H ⊆ ⋃ K : ℕ, Eseq K := by
      intro z hz
      rw [hH_int, Set.mem_ofPred_eq] at hz
      have htend_z : Tendsto (fun k ↦ ⟪z - xseq (ψ k), u (ψ k)⟫_ℝ) atTop (𝓝 ⟪z - y₀, u₀⟫_ℝ) :=
        (tendsto_const_nhds.sub hxseq_tend).inner hψ_tend
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.1 htend_z).2 0 hz)
      refine Set.mem_iUnion.mpr ⟨K, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk ↦ ?_⟩
      exact le_of_lt (hK k hk)
    have hα_nonneg : 0 ≤ α := le_of_lt hα
    have hEseq_le : ∀ K : ℕ, μ (Eseq K) ≤ ENNReal.ofReal α := by
      intro K
      have hsub_K : Eseq K ⊆ Hk K := (Set.iInter_subset _ K).trans (Set.iInter_subset _ le_rfl)
      have hreal_le : μ.real (Eseq K) ≤ α :=
        (measureReal_mono hsub_K (measure_ne_top μ (Hk K))).trans (le_of_lt (hu_lt (ψ K)))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Eseq K))]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have htend_Eseq : Tendsto (fun K ↦ μ (Eseq K)) atTop (𝓝 (μ (⋃ K : ℕ, Eseq K))) :=
      tendsto_measure_iUnion_atTop hEseq_mono
    have hunion_le : μ (⋃ K : ℕ, Eseq K) ≤ ENNReal.ofReal α :=
      le_of_tendsto htend_Eseq (Eventually.of_forall hEseq_le)
    have hint_enn : μ (interior H) ≤ ENNReal.ofReal α := (measure_mono hint_sub).trans hunion_le
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_enn).trans_eq
      (ENNReal.toReal_ofReal hα_nonneg)
  exact ⟨H, htouch, hint_le, hx_mem_H, hF_front⟩

/-- **Laketa–Nagy (2022) Touching-Halfspace / Inverse Ray Basis Lemma**: if `0 < α`,
`x ∉ centralRegion μ α`, `F` is a nonempty convex extreme subset of `centralRegion μ α`, and every
open segment `openSegment ℝ x y` (`y ∈ F`) is disjoint from `centralRegion μ α`, then there
exists a touching halfspace `H` of `centralRegion μ α` with `μ.real (interior H) ≤ α`, `x ∈ H`,
and `F ⊆ frontier H`. -/
theorem exists_isTouchingHalfspace_of_disjoint_openSegment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {α : ℝ} (hα : 0 < α)
    {x : E} (hx : x ∉ centralRegion μ α) {F : Set E}
    (hF_ne : F.Nonempty) (hF_conv : Convex ℝ F) (hF_ext : IsExtreme ℝ (centralRegion μ α) F)
    (hL : ∀ y ∈ F, Disjoint (openSegment ℝ x y) (centralRegion μ α)) :
    ∃ H : Set E, IsTouchingHalfspace H (centralRegion μ α) ∧
      μ.real (interior H) ≤ α ∧ x ∈ H ∧ F ⊆ frontier H :=
  exists_isTouchingHalfspace_of_disjoint_openSegment_subset μ hα hx hF_ne hF_conv hF_ext.subset hL

/-- Variant of `exists_isTouchingHalfspace_of_disjoint_openSegment` requiring only
`(centralRegion μ α).Nonempty` instead of `F.Nonempty` (taking a first entry point along a segment
into the closed set `centralRegion μ α` when `F = ∅`). -/
theorem exists_isTouchingHalfspace_of_disjoint_openSegment_of_nonempty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {α : ℝ} (hα : 0 < α)
    {x : E} (hx : x ∉ centralRegion μ α) {F : Set E}
    (hC_ne : (centralRegion μ α).Nonempty) (hF_conv : Convex ℝ F)
    (hF_ext : IsExtreme ℝ (centralRegion μ α) F)
    (hL : ∀ y ∈ F, Disjoint (openSegment ℝ x y) (centralRegion μ α)) :
    ∃ H : Set E, IsTouchingHalfspace H (centralRegion μ α) ∧
      μ.real (interior H) ≤ α ∧ x ∈ H ∧ F ⊆ frontier H := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · obtain ⟨y₁, hy₁⟩ := hC_ne
    let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y₁
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ centralRegion μ α}
    have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy₁⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter ((isClosed_centralRegion μ α).preimage hγ_cont)
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 fun ht0 ↦ ?_
      have h0 := ht₀_mem.2
      rw [← ht0] at h0
      exact hx (by simpa [γ] using h0)
    let y₀ : E := γ t₀
    have hy₀_disj : ∀ y ∈ ({y₀} : Set E), Disjoint (openSegment ℝ x y) (centralRegion μ α) := by
      rintro y rfl
      rw [Set.disjoint_left]
      rintro w ⟨a, b, ha_pos, hb_pos, hab, rfl⟩ hw_reg
      have hb_lt1 : b < 1 := by linarith
      have hst_mem : b * t₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (le_of_lt hb_pos) (le_of_lt ht₀_pos), by nlinarith [ht₀_mem.1.2]⟩
      have hw_eq : a • x + b • y₀ = γ (b * t₀) := by
        calc a • x + b • ((1 - t₀) • x + t₀ • y₁)
            = (a + b * (1 - t₀)) • x + (b * t₀) • y₁ := by
              simp only [smul_add, smul_smul, add_smul]; abel
          _ = (1 - b * t₀) • x + (b * t₀) • y₁ := by
              have hcoef : a + b * (1 - t₀) = 1 - b * t₀ := by linear_combination hab
              rw [hcoef]
      rw [hw_eq] at hw_reg
      have hle : t₀ ≤ b * t₀ := csInf_le hS_bdd ⟨hst_mem, hw_reg⟩
      nlinarith
    obtain ⟨H, htouch, hint_le, hxH, _⟩ :=
      exists_isTouchingHalfspace_of_disjoint_openSegment_subset μ hα hx
        (Set.singleton_nonempty y₀) (convex_singleton y₀)
        (Set.singleton_subset_iff.mpr ht₀_mem.2) hy₀_disj
    exact ⟨H, htouch, hint_le, hxH, Set.empty_subset _⟩
  · exact exists_isTouchingHalfspace_of_disjoint_openSegment μ hα hx hF_ne hF_conv hF_ext hL

end InverseRayBasis

/-! ### 2. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section PlanarWitnesses

private lemma single_zero_one_ne_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

/-- Planar witness for `exists_isTouchingHalfspace_of_disjoint_openSegment` applied to
`Measure.dirac 0` at level `1 / 2` with exterior point `(1, 0)` and extreme face `{0}`. -/
private theorem exists_isTouchingHalfspace_dirac_zero_witness :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)),
      IsTouchingHalfspace H
        (centralRegion (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) (1 / 2)) ∧
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).real (interior H) ≤ 1 / 2 ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ H ∧
      ({0} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ frontier H := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx : x ∉ centralRegion μ (1 / 2) := by
    rw [centralRegion_dirac_zero_half, Set.mem_singleton_iff]
    exact single_zero_one_ne_zero
  have hF_ext : IsExtreme ℝ (centralRegion μ (1 / 2)) {0} := by
    rw [centralRegion_dirac_zero_half]
  have hL : ∀ y ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))),
      Disjoint (openSegment ℝ x y) (centralRegion μ (1 / 2)) := by
    rintro y rfl
    rw [centralRegion_dirac_zero_half, Set.disjoint_singleton_right]
    rintro ⟨a, b, ha, _hb, _hab, h0⟩
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hax : a • x = 0 := by simpa using h0
    rcases smul_eq_zero.mp hax with ha0 | hx0
    · exact ha_ne ha0
    · exact single_zero_one_ne_zero hx0
  exact exists_isTouchingHalfspace_of_disjoint_openSegment μ (by norm_num) hx
    (Set.singleton_nonempty 0) (convex_singleton 0) hF_ext hL

/-- Planar witness for `exists_isTouchingHalfspace_of_disjoint_openSegment_of_nonempty` applied to
`Measure.dirac 0` at level `1 / 2` with exterior point `(1, 0)` and empty face `∅`. -/
private theorem exists_isTouchingHalfspace_dirac_zero_empty_witness :
    ∃ H : Set (EuclideanSpace ℝ (Fin 2)),
      IsTouchingHalfspace H
        (centralRegion (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) (1 / 2)) ∧
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).real (interior H) ≤ 1 / 2 ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ H := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx : x ∉ centralRegion μ (1 / 2) := by
    rw [centralRegion_dirac_zero_half, Set.mem_singleton_iff]
    exact single_zero_one_ne_zero
  have hC_ne : (centralRegion μ (1 / 2)).Nonempty := by
    rw [centralRegion_dirac_zero_half]
    exact Set.singleton_nonempty 0
  have hF_ext : IsExtreme ℝ (centralRegion μ (1 / 2)) ∅ :=
    ⟨Set.empty_subset _, fun _ _ _ _ _ hx_mem ↦ False.elim hx_mem⟩
  obtain ⟨H, htouch, hint, hxH, _⟩ :=
    exists_isTouchingHalfspace_of_disjoint_openSegment_of_nonempty μ (by norm_num) hx hC_ne
      convex_empty hF_ext fun _ hy ↦ False.elim hy
  exact ⟨H, htouch, hint, hxH⟩

end PlanarWitnesses

end PaperLib.ProbabilityTheory

end
