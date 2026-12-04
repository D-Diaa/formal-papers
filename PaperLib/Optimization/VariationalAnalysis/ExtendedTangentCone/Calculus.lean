/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# High-Order Extended Tangent Cones: Painlevé–Kuratowski Calculus

This module develops the structural variational calculus for `properTangentSet`,
`extendedTangentCone`, and `extendedTangentSlice` on top of
`PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Defs`:

1. **Sequential Painlevé–Kuratowski outer limits (`PaperLib.VariationalAnalysis.seqLimsup`)**:
   closedness of `seqLimsup` along any countably generated filter, and outer-limit
   characterizations of `posTangentConeAt`, `properTangentSet`, `extendedTangentCone`, and
   `extendedTangentSlice` (including the `0`- and `⊤`-slices).
2. **Distance `liminf` characterizations, closedness, and cone structure**:
   `ENNReal`-valued `Filter.liminf` distance formulas over `𝓝[>] (0 : ℝ)` and
   `𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)` guarded by `x ∈ closure S`, unconditional closedness of
   proper tangent sets, slices, and extended tangent cones, and `IsPosCone` structure for
   `extendedTangentCone`, `extendedTangentSlice k 0`, and `extendedTangentSlice k ⊤`.
3. **Nonemptiness conditions and emptiness propagation**:
   forward necessity of `IsAdmissibleDirections`, polynomial admissibility implying
   `0 ∈ properTangentSet` in arbitrary spaces, finite-dimensional non-polynomial existence of
   nonzero extended tangent directions via sphere compactness, finite-dimensional equivalence with
   `IsAdmissibleDirections`, and emptiness propagation across higher orders.
4. **Reduction lemmas and slice scaling laws**:
   collapse along zero directions to `posTangentConeAt`, reduction of `(0, ..., 0, v)` to order
   `2`, inclusion of trailing-zero extensions into `extendedTangentSlice m 0`, nonemptiness of
   `T^k_0` yielding `0 ∈ T^k_α` for `0 < α`, and exact `β ^ k` dilation laws for `0 < β`.

## Main declarations

- `PaperLib.VariationalAnalysis.seqLimsup`, `PaperLib.VariationalAnalysis.seqLimsup_def`,
  `PaperLib.VariationalAnalysis.mem_seqLimsup_iff`,
  `PaperLib.VariationalAnalysis.isClosed_seqLimsup`,
  `PaperLib.VariationalAnalysis.posTangentConeAt_eq_seqLimsup`,
  `PaperLib.VariationalAnalysis.properTangentSet_eq_seqLimsup`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_eq_seqLimsup`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_eq_seqLimsup`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_zero_eq_seqLimsup`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_top_eq_seqLimsup`.
- `PaperLib.VariationalAnalysis.mem_posTangentConeAt_iff_liminf`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentCone_iff_liminf`,
  `PaperLib.VariationalAnalysis.isClosed_properTangentSet`,
  `PaperLib.VariationalAnalysis.isClosed_extendedTangentSlice`,
  `PaperLib.VariationalAnalysis.isClosed_extendedTangentCone`,
  `PaperLib.VariationalAnalysis.isPosCone_extendedTangentCone`,
  `PaperLib.VariationalAnalysis.isPosCone_extendedTangentSlice_zero`,
  `PaperLib.VariationalAnalysis.isPosCone_extendedTangentSlice_top`.
- `PaperLib.VariationalAnalysis.isAdmissibleDirections_of_nonempty_extendedTangentCone`,
  `PaperLib.VariationalAnalysis.zero_mem_properTangentSet_of_isPolyAdmissibleDirections`,
  `PaperLib.VariationalAnalysis`
  `.exists_ne_zero_mem_extendedTangentCone_of_not_isPolyAdmissibleDirections`,
  `PaperLib.VariationalAnalysis.nonempty_extendedTangentCone_of_mem_properTangentSet`,
  `PaperLib.VariationalAnalysis.nonempty_extendedTangentCone_iff_isAdmissibleDirections`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_eq_empty_of_properTangentSet_eq_empty`.
- `PaperLib.VariationalAnalysis.properTangentSet_zero_dirs`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_zero_dirs`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_init_zero_snoc`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_append_zero_subset_slice_zero`,
  `PaperLib.VariationalAnalysis.zero_mem_extendedTangentSlice_of_nonempty_zero`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_smul_dirs`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_smul_index`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_zero_smul_dirs`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_top_smul_dirs`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_smul_dirs`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology Pointwise ENNReal

namespace PaperLib.VariationalAnalysis

private lemma nonempty_of_mem_closure' {E : Type*} [TopologicalSpace E] {S : Set E} {x : E}
    (hx : x ∈ closure S) : S.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  simp [hne] at hx

private lemma nhdsGT_prod_isCountablyGenerated :
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)).IsCountablyGenerated := by
  infer_instance

private lemma tendsto_zero_pow_mul_zero {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n ↦ (a n) ^ m * b n) atTop (𝓝 (0 : ℝ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using hb
  · simpa [zero_pow hm] using (ha.pow m).mul hb

/-! ### Sequential Painlevé–Kuratowski outer limits -/

section SeqLimsup

/-- The sequential Painlevé–Kuratowski outer (upper) limit of a set-valued map `F : α → Set E`
along a filter `l` on `α`. -/
def seqLimsup {α E : Type*} [TopologicalSpace E] (F : α → Set E) (l : Filter α) : Set E :=
  {w : E | ∃ xseq : ℕ → α, Tendsto xseq atTop l ∧ ∃ wseq : ℕ → E,
    (∀ n, wseq n ∈ F (xseq n)) ∧ Tendsto wseq atTop (𝓝 w)}

lemma seqLimsup_def {α E : Type*} [TopologicalSpace E] (F : α → Set E) (l : Filter α) :
    seqLimsup F l =
      {w : E | ∃ xseq : ℕ → α, Tendsto xseq atTop l ∧ ∃ wseq : ℕ → E,
        (∀ n, wseq n ∈ F (xseq n)) ∧ Tendsto wseq atTop (𝓝 w)} :=
  by rfl

@[grind =]
lemma mem_seqLimsup_iff {α E : Type*} [TopologicalSpace E] {F : α → Set E} {l : Filter α}
    {w : E} :
    w ∈ seqLimsup F l ↔
      ∃ xseq : ℕ → α, Tendsto xseq atTop l ∧ ∃ wseq : ℕ → E,
        (∀ n, wseq n ∈ F (xseq n)) ∧ Tendsto wseq atTop (𝓝 w) :=
  Iff.rfl

/-- Sequential outer limits are monotone in the set-valued map. -/
theorem seqLimsup_mono {α E : Type*} [TopologicalSpace E] {F₁ F₂ : α → Set E}
    (h : ∀ a, F₁ a ⊆ F₂ a) (l : Filter α) : seqLimsup F₁ l ⊆ seqLimsup F₂ l := by
  rintro w ⟨xseq, hx, wseq, hw, hlim⟩
  exact ⟨xseq, hx, wseq, fun n ↦ h (xseq n) (hw n), hlim⟩

/-- Sequential outer limits are monotone in the base filter. -/
theorem seqLimsup_mono_filter {α E : Type*} [TopologicalSpace E] (F : α → Set E)
    {l₁ l₂ : Filter α} (h : l₁ ≤ l₂) : seqLimsup F l₁ ⊆ seqLimsup F l₂ := by
  rintro w ⟨xseq, hx, wseq, hw, hlim⟩
  exact ⟨xseq, hx.mono_right h, wseq, hw, hlim⟩

/-- The sequential outer limit along the bottom filter `⊥` is empty. -/
@[simp]
theorem seqLimsup_bot {α E : Type*} [TopologicalSpace E] (F : α → Set E) :
    seqLimsup F ⊥ = ∅ := by
  ext w
  simp only [mem_seqLimsup_iff, mem_empty_iff_false, iff_false]
  rintro ⟨xseq, hx, -⟩
  exact absurd (hx (mem_bot (s := ∅))) (by simp)

/-- The sequential Painlevé–Kuratowski outer limit along any countably generated filter is closed
in any seminormed space. -/
theorem isClosed_seqLimsup {α E : Type*} [SeminormedAddCommGroup E] {F : α → Set E}
    {l : Filter α} [l.IsCountablyGenerated] : IsClosed (seqLimsup F l) := by
  by_cases hl : l = ⊥
  · subst hl
    rw [seqLimsup_bot]
    exact isClosed_empty
  · rcases l.exists_antitone_basis with ⟨B, hB⟩
    rw [← closure_subset_iff_isClosed]
    intro w hw
    have hstep : ∀ m : ℕ, ∃ a : α, a ∈ B m ∧ ∃ v ∈ F a, dist v w < 1 / ((m : ℝ) + 1) := by
      intro m
      rcases Metric.mem_closure_iff.mp hw (1 / ((m : ℝ) + 1)) (by positivity) with
        ⟨w', hw'mem, hdist⟩
      rw [dist_comm] at hdist
      rcases mem_seqLimsup_iff.mp hw'mem with ⟨xseq, hxseq, wseq, hwseq_mem, hwseq_lim⟩
      have hB_ev : ∀ᶠ n in atTop, xseq n ∈ B m := hxseq (hB.mem m)
      have hball_ev : ∀ᶠ n in atTop, dist (wseq n) w < 1 / ((m : ℝ) + 1) :=
        hwseq_lim (Metric.isOpen_ball.mem_nhds hdist)
      rcases (hB_ev.and hball_ev).exists with ⟨N, hBN, hballN⟩
      exact ⟨xseq N, hBN, wseq N, hwseq_mem N, hballN⟩
    choose xdiag hxB wdiag hwF hwdist using hstep
    refine mem_seqLimsup_iff.mpr ⟨xdiag, ?_, wdiag, hwF, ?_⟩
    · rw [hB.toHasBasis.tendsto_right_iff]
      intro m _
      exact eventually_atTop.mpr ⟨m, fun n hn ↦ hB.antitone hn (hxB n)⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun n hn ↦ lt_trans (hwdist n) (lt_of_le_of_lt ?_ hM)⟩
      gcongr

end SeqLimsup

section OuterLimitReps

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential Painlevé–Kuratowski outer-limit representation of `posTangentConeAt S x`. -/
theorem posTangentConeAt_eq_seqLimsup (S : Set E) (x : E) :
    posTangentConeAt S x =
      seqLimsup (fun t : ℝ ↦ (fun y : E ↦ t⁻¹ • (y - x)) '' S) (𝓝[>] (0 : ℝ)) := by
  ext w
  rw [mem_posTangentConeAt_iff_exists_seq_pos, mem_seqLimsup_iff]
  constructor
  · rintro ⟨t, wseq, htpos, ht0, hwseq, hS⟩
    refine ⟨t, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
      (Eventually.of_forall htpos), wseq, fun n ↦ ?_, hwseq⟩
    refine ⟨x + t n • wseq n, hS n, ?_⟩
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (htpos n).ne', one_smul]
  · rintro ⟨t, ht, wseq, hwF, hwseq⟩
    rw [tendsto_nhdsWithin_iff] at ht
    rcases eventually_atTop.mp ht.2 with ⟨N, hN⟩
    refine ⟨fun n ↦ t (n + N), fun n ↦ wseq (n + N),
      fun n ↦ hN (n + N) (Nat.le_add_left N n),
      ht.1.comp (tendsto_add_atTop_nat N), hwseq.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
    rcases hwF (n + N) with ⟨y, hyS, hy_eq⟩
    have htpos : 0 < t (n + N) := hN (n + N) (Nat.le_add_left N n)
    have hy_val : x + t (n + N) • wseq (n + N) = y := by
      rw [← hy_eq, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul, add_sub_cancel]
    rwa [hy_val]

/-- Sequential Painlevé–Kuratowski outer-limit representation of `properTangentSet k S x h`
for `1 ≤ k`. -/
theorem properTangentSet_eq_seqLimsup {k : ℕ} (hk : 1 ≤ k) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    properTangentSet k S x h =
      seqLimsup
        (fun t : ℝ ↦
          (fun y : E ↦
            (t ^ k)⁻¹ • (y - (x + ∑ j : Fin (k - 1), t ^ (j.val + 1) • h j))) '' S)
        (𝓝[>] (0 : ℝ)) := by
  ext w
  rw [mem_properTangentSet_iff, mem_seqLimsup_iff]
  constructor
  · rintro ⟨-, t, wseq, htpos, ht0, hwseq, hS⟩
    refine ⟨t, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
      (Eventually.of_forall htpos), wseq, fun n ↦ ?_, hwseq⟩
    refine ⟨x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n, hS n, ?_⟩
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_pos (htpos n) k).ne', one_smul]
  · rintro ⟨t, ht, wseq, hwF, hwseq⟩
    rw [tendsto_nhdsWithin_iff] at ht
    rcases eventually_atTop.mp ht.2 with ⟨N, hN⟩
    refine ⟨hk, fun n ↦ t (n + N), fun n ↦ wseq (n + N),
      fun n ↦ hN (n + N) (Nat.le_add_left N n),
      ht.1.comp (tendsto_add_atTop_nat N), hwseq.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
    rcases hwF (n + N) with ⟨y, hyS, hy_eq⟩
    have htpos : 0 < t (n + N) := hN (n + N) (Nat.le_add_left N n)
    have hy_val :
        x + (∑ j : Fin (k - 1), (t (n + N)) ^ (j.val + 1) • h j) +
            (t (n + N)) ^ k • wseq (n + N) = y := by
      rw [← hy_eq, smul_smul, mul_inv_cancel₀ (pow_pos htpos k).ne', one_smul, add_sub_cancel]
    rwa [hy_val]

/-- Sequential Painlevé–Kuratowski outer-limit representation of `extendedTangentCone k S x h`
for `1 ≤ k`. -/
theorem extendedTangentCone_eq_seqLimsup {k : ℕ} (hk : 1 ≤ k) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentCone k S x h =
      seqLimsup
        (fun p : ℝ × ℝ ↦
          (fun y : E ↦
            (p.1 ^ (k - 1) * p.2)⁻¹ •
              (y - (x + ∑ j : Fin (k - 1), p.1 ^ (j.val + 1) • h j))) '' S)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
  ext w
  rw [mem_extendedTangentCone_iff, mem_seqLimsup_iff]
  constructor
  · rintro ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
    refine ⟨fun n ↦ (t n, τ n),
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
        (Eventually.of_forall htpos)).prodMk
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ hτ0
        (Eventually.of_forall hτpos)),
      wseq, fun n ↦ ?_, hwseq⟩
    refine ⟨x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      ((t n) ^ (k - 1) * τ n) • wseq n, hS n, ?_⟩
    have hcoeff : (t n) ^ (k - 1) * τ n ≠ 0 :=
      (mul_pos (pow_pos (htpos n) (k - 1)) (hτpos n)).ne'
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
  · rintro ⟨p, hp, wseq, hwF, hwseq⟩
    rw [tendsto_prod_iff'] at hp
    have ht_ev : ∀ᶠ n in atTop, 0 < (p n).1 := (tendsto_nhdsWithin_iff.mp hp.1).2
    have hτ_ev : ∀ᶠ n in atTop, 0 < (p n).2 := (tendsto_nhdsWithin_iff.mp hp.2).2
    rcases eventually_atTop.mp (ht_ev.and hτ_ev) with ⟨N, hN⟩
    refine ⟨hk, fun n ↦ (p (n + N)).1, fun n ↦ (p (n + N)).2, fun n ↦ wseq (n + N),
      fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1,
      (tendsto_nhdsWithin_iff.mp hp.1).1.comp (tendsto_add_atTop_nat N),
      fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2,
      (tendsto_nhdsWithin_iff.mp hp.2).1.comp (tendsto_add_atTop_nat N),
      hwseq.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
    rcases hwF (n + N) with ⟨y, hyS, hy_eq⟩
    have hpos := hN (n + N) (Nat.le_add_left N n)
    have hcoeff : (p (n + N)).1 ^ (k - 1) * (p (n + N)).2 ≠ 0 :=
      (mul_pos (pow_pos hpos.1 (k - 1)) hpos.2).ne'
    have hy_val :
        x + (∑ j : Fin (k - 1), (p (n + N)).1 ^ (j.val + 1) • h j) +
            ((p (n + N)).1 ^ (k - 1) * (p (n + N)).2) • wseq (n + N) = y := by
      rw [← hy_eq, smul_smul, mul_inv_cancel₀ hcoeff, one_smul, add_sub_cancel]
    rwa [hy_val]

/-- Sequential Painlevé–Kuratowski outer-limit representation of `extendedTangentSlice k α S x h`
for every `α : ℝ≥0∞` and `1 ≤ k`. -/
theorem extendedTangentSlice_eq_seqLimsup {k : ℕ} (hk : 1 ≤ k) (α : ℝ≥0∞) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x h =
      seqLimsup
        (fun p : ℝ × ℝ ↦
          (fun y : E ↦
            (p.1 ^ (k - 1) * p.2)⁻¹ •
              (y - (x + ∑ j : Fin (k - 1), p.1 ^ (j.val + 1) • h j))) '' S)
        ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓
          comap (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1)) (𝓝 α)) := by
  ext w
  rw [mem_extendedTangentSlice_iff, mem_seqLimsup_iff]
  constructor
  · rintro ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
    refine ⟨fun n ↦ (t n, τ n), tendsto_inf.mpr ⟨?_, tendsto_comap_iff.mpr hrat⟩, wseq,
      fun n ↦ ?_, hwseq⟩
    · exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
          (Eventually.of_forall htpos)).prodMk
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ hτ0
          (Eventually.of_forall hτpos))
    · refine ⟨x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
        ((t n) ^ (k - 1) * τ n) • wseq n, hS n, ?_⟩
      have hcoeff : (t n) ^ (k - 1) * τ n ≠ 0 :=
        (mul_pos (pow_pos (htpos n) (k - 1)) (hτpos n)).ne'
      dsimp only
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
  · rintro ⟨p, hp, wseq, hwF, hwseq⟩
    rw [tendsto_inf, tendsto_prod_iff', tendsto_comap_iff] at hp
    have ht_ev : ∀ᶠ n in atTop, 0 < (p n).1 := (tendsto_nhdsWithin_iff.mp hp.1.1).2
    have hτ_ev : ∀ᶠ n in atTop, 0 < (p n).2 := (tendsto_nhdsWithin_iff.mp hp.1.2).2
    rcases eventually_atTop.mp (ht_ev.and hτ_ev) with ⟨N, hN⟩
    refine ⟨hk, fun n ↦ (p (n + N)).1, fun n ↦ (p (n + N)).2, fun n ↦ wseq (n + N),
      fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1,
      (tendsto_nhdsWithin_iff.mp hp.1.1).1.comp (tendsto_add_atTop_nat N),
      fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2,
      (tendsto_nhdsWithin_iff.mp hp.1.2).1.comp (tendsto_add_atTop_nat N),
      hp.2.comp (tendsto_add_atTop_nat N), hwseq.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
    rcases hwF (n + N) with ⟨y, hyS, hy_eq⟩
    have hpos := hN (n + N) (Nat.le_add_left N n)
    have hcoeff : (p (n + N)).1 ^ (k - 1) * (p (n + N)).2 ≠ 0 :=
      (mul_pos (pow_pos hpos.1 (k - 1)) hpos.2).ne'
    have hy_val :
        x + (∑ j : Fin (k - 1), (p (n + N)).1 ^ (j.val + 1) • h j) +
            ((p (n + N)).1 ^ (k - 1) * (p (n + N)).2) • wseq (n + N) = y := by
      rw [← hy_eq, smul_smul, mul_inv_cancel₀ hcoeff, one_smul, add_sub_cancel]
    rwa [hy_val]

/-- Sequential Painlevé–Kuratowski outer-limit representation of `extendedTangentSlice k 0 S x h`
with the real ratio condition `τ / t → 0`. -/
theorem extendedTangentSlice_zero_eq_seqLimsup {k : ℕ} (hk : 1 ≤ k) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k 0 S x h =
      seqLimsup
        (fun p : ℝ × ℝ ↦
          (fun y : E ↦
            (p.1 ^ (k - 1) * p.2)⁻¹ •
              (y - (x + ∑ j : Fin (k - 1), p.1 ^ (j.val + 1) • h j))) '' S)
        ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓ comap (fun p : ℝ × ℝ ↦ p.2 / p.1) (𝓝 0)) := by
  rw [extendedTangentSlice_eq_seqLimsup hk 0 S x h]
  have hflt :
      ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓
          comap (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1)) (𝓝 0)) =
        ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓ comap (fun p : ℝ × ℝ ↦ p.2 / p.1) (𝓝 0)) := by
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      rw [← tendsto_iff_comap]
      have hpos : ∀ᶠ p : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓
          comap (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1)) (𝓝 0), 0 ≤ p.2 / p.1 := by
        refine Filter.Eventually.filter_mono inf_le_left ?_
        filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))] with p hp
        exact div_nonneg hp.2.le hp.1.le
      have hof : Tendsto (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1))
          ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓
            comap (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1)) (𝓝 0)) (𝓝 (ENNReal.ofReal 0)) := by
        simpa only [ENNReal.ofReal_zero] using tendsto_comap.mono_left inf_le_right
      exact (tendsto_ennreal_ofReal_iff_of_nonneg hpos le_rfl).mp hof
    · refine le_inf inf_le_left ?_
      rw [← tendsto_iff_comap]
      have hsub : Tendsto (fun p : ℝ × ℝ ↦ p.2 / p.1)
          ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓ comap (fun p : ℝ × ℝ ↦ p.2 / p.1) (𝓝 0))
          (𝓝 0) :=
        tendsto_comap.mono_left inf_le_right
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsub
  rw [hflt]

/-- Sequential Painlevé–Kuratowski outer-limit representation of `extendedTangentSlice k ⊤ S x h`
with the real ratio condition `τ / t → +∞`. -/
theorem extendedTangentSlice_top_eq_seqLimsup {k : ℕ} (hk : 1 ≤ k) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k ⊤ S x h =
      seqLimsup
        (fun p : ℝ × ℝ ↦
          (fun y : E ↦
            (p.1 ^ (k - 1) * p.2)⁻¹ •
              (y - (x + ∑ j : Fin (k - 1), p.1 ^ (j.val + 1) • h j))) '' S)
        ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓ comap (fun p : ℝ × ℝ ↦ p.2 / p.1) atTop) := by
  rw [extendedTangentSlice_eq_seqLimsup hk ⊤ S x h]
  have hcomap :
      comap (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1)) (𝓝 ⊤) =
        comap (fun p : ℝ × ℝ ↦ p.2 / p.1) atTop := by
    apply le_antisymm
    · rw [← tendsto_iff_comap, ← ENNReal.tendsto_ofReal_nhds_top]
      exact tendsto_comap
    · rw [← tendsto_iff_comap, ENNReal.tendsto_ofReal_nhds_top]
      exact tendsto_comap
  rw [hcomap]

end OuterLimitReps

/-! ### Distance `liminf` characterizations, closedness, and positive cones -/

section LiminfClosedCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma liminf_eq_zero_of_tendsto_comp {α β : Type*} {l : Filter β} {p : α → β}
    {f : Filter α} [f.NeBot] {u : β → ℝ≥0∞} (hp : Tendsto p f l)
    (hu : Tendsto (fun n ↦ u (p n)) f (𝓝 0)) : Filter.liminf u l = 0 := by
  have hle : ∀ ε : ℝ≥0∞, 0 < ε → Filter.liminf u l ≤ ε := fun ε hε ↦ by
    refine Filter.liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_iff]
    intro s hs
    have h1 : ∀ᶠ a in f, p a ∈ s := hp hs
    have h2 : ∀ᶠ a in f, u (p a) < ε := hu (Iio_mem_nhds hε)
    rcases (h1.and h2).exists with ⟨a, ha1, ha2⟩
    exact ⟨p a, ha1, ha2.le⟩
  by_contra h0
  obtain ⟨ε, hε0, hε_lt⟩ := exists_between (pos_iff_ne_zero.mpr h0)
  exact hε_lt.not_ge (hle ε hε0)

/-- Distance `liminf` characterization of `posTangentConeAt S x` when `x ∈ closure S` (guarded
against Mathlib's totalized `Metric.infDist _ ∅ = 0`). -/
theorem mem_posTangentConeAt_iff_liminf {S : Set E} {x w : E} (hx : x ∈ closure S) :
    w ∈ posTangentConeAt S x ↔
      Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (Metric.infDist (x + t • w) S / t))
        (𝓝[>] (0 : ℝ)) = 0 := by
  have hS_ne : S.Nonempty := nonempty_of_mem_closure' hx
  constructor
  · intro hw
    rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hw with ⟨t, wseq, htpos, ht0, hwseq, hS⟩
    have ht_gt : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
        (Eventually.of_forall htpos)
    have hcomp : Tendsto
        (fun n ↦ ENNReal.ofReal (Metric.infDist (x + t n • w) S / t n)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n ↦ Metric.infDist (x + t n • w) S / t n) atTop (𝓝 0) := by
        refine squeeze_zero (fun n ↦ div_nonneg Metric.infDist_nonneg (htpos n).le) (fun n ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.mp hwseq)
        have hdist : Metric.infDist (x + t n • w) S ≤
            dist (x + t n • w) (x + t n • wseq n) :=
          Metric.infDist_le_dist_of_mem (hS n)
        have hnorm : dist (x + t n • w) (x + t n • wseq n) = t n * ‖wseq n - w‖ := by
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (htpos n).le, norm_sub_rev]
        rw [hnorm] at hdist
        calc
          Metric.infDist (x + t n • w) S / t n
            ≤ (t n * ‖wseq n - w‖) / t n := div_le_div_of_nonneg_right hdist (htpos n).le
          _ = ‖wseq n - w‖ := by field_simp [(htpos n).ne']
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    exact liminf_eq_zero_of_tendsto_comp ht_gt hcomp
  · intro hlim
    have hstep : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧
        Metric.infDist (x + t • w) S / t < 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (Metric.infDist (x + t • w) S / t))
          (𝓝[>] (0 : ℝ)) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [hlim]
        exact ENNReal.ofReal_pos.mpr (by positivity)
      have hfreq : ∃ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (Metric.infDist (x + t • w) S / t) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 / ((n : ℝ) + 1) :=
        Filter.inter_mem (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
          (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
      rcases (hfreq.and_eventually hev).exists with ⟨t, ht_lt, ht0, ht1⟩
      refine ⟨t, ht0, ht1, ?_⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp ht_lt
    choose t htpos ht1 hinf using hstep
    have hex : ∀ n : ℕ, ∃ y ∈ S, dist (x + t n • w) y < t n * (1 / ((n : ℝ) + 1)) := fun n ↦ by
      rw [← Metric.infDist_lt_iff hS_ne, mul_comm]
      exact (div_lt_iff₀ (htpos n)).mp (hinf n)
    choose y hyS hydist using hex
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, fun n ↦ w + (t n)⁻¹ • (y n - (x + t n • w)), htpos, ?_, ?_, fun n ↦ ?_⟩
    · refine squeeze_zero (fun n ↦ (htpos n).le) (fun n ↦ (ht1 n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htpos n).le),
        ← dist_eq_norm']
      have hd := hydist n
      rw [inv_mul_le_iff₀ (htpos n)]
      linarith
    · have heq : x + t n • (w + (t n)⁻¹ • (y n - (x + t n • w))) = y n := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ (htpos n).ne', one_smul]
        abel
      rw [heq]
      exact hyS n

/-- Unconditional distance `liminf` characterization of `posTangentConeAt S x` guarded by
`x ∈ closure S`. -/
theorem mem_posTangentConeAt_iff_closure_and_liminf {S : Set E} {x w : E} :
    w ∈ posTangentConeAt S x ↔
      x ∈ closure S ∧
        Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (Metric.infDist (x + t • w) S / t))
          (𝓝[>] (0 : ℝ)) = 0 := by
  constructor
  · intro hw
    have hw1 : w ∈ properTangentSet 1 S x Fin.elim0 := by
      rwa [properTangentSet_one]
    have hx := mem_closure_of_nonempty_properTangentSet ⟨w, hw1⟩
    exact ⟨hx, (mem_posTangentConeAt_iff_liminf hx).mp hw⟩
  · rintro ⟨hx, hlim⟩
    exact (mem_posTangentConeAt_iff_liminf hx).mpr hlim

/-- Distance `liminf` characterization of `extendedTangentCone k S x h` for `1 ≤ k` when
`x ∈ closure S` (guarded against Mathlib's totalized `Metric.infDist _ ∅ = 0`). -/
theorem mem_extendedTangentCone_iff_liminf {k : ℕ} (hk : 1 ≤ k) {S : Set E} {x : E}
    (hx : x ∈ closure S) (h : Fin (k - 1) → E) (w : E) :
    w ∈ extendedTangentCone k S x h ↔
      Filter.liminf
        (fun p : ℝ × ℝ ↦
          ENNReal.ofReal
            (Metric.infDist
              (x + (∑ j : Fin (k - 1), p.1 ^ (j.val + 1) • h j) +
                (p.1 ^ (k - 1) * p.2) • w) S /
              (p.1 ^ (k - 1) * p.2)))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) = 0 := by
  have hS_ne : S.Nonempty := nonempty_of_mem_closure' hx
  let P : ℝ → E := fun t ↦ x + ∑ j : Fin (k - 1), t ^ (j.val + 1) • h j
  let u : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Metric.infDist (P p.1 + (p.1 ^ (k - 1) * p.2) • w) S / (p.1 ^ (k - 1) * p.2))
  change w ∈ extendedTangentCone k S x h ↔ Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) = 0
  constructor
  · intro hw
    rcases mem_extendedTangentCone_iff.mp hw with
      ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
    have hp_gt : Tendsto (fun n ↦ (t n, τ n)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
          (Eventually.of_forall htpos)).prodMk
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ hτ0
          (Eventually.of_forall hτpos))
    have hcomp : Tendsto (fun n ↦ u (t n, τ n)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n ↦
          Metric.infDist (P (t n) + (t n ^ (k - 1) * τ n) • w) S / (t n ^ (k - 1) * τ n))
          atTop (𝓝 0) := by
        refine squeeze_zero
          (fun n ↦ div_nonneg Metric.infDist_nonneg
            (mul_pos (pow_pos (htpos n) (k - 1)) (hτpos n)).le)
          (fun n ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hwseq)
        have hcoeff : 0 < (t n) ^ (k - 1) * τ n :=
          mul_pos (pow_pos (htpos n) (k - 1)) (hτpos n)
        have hdist : Metric.infDist (P (t n) + ((t n) ^ (k - 1) * τ n) • w) S ≤
            dist (P (t n) + ((t n) ^ (k - 1) * τ n) • w)
              (P (t n) + ((t n) ^ (k - 1) * τ n) • wseq n) :=
          Metric.infDist_le_dist_of_mem (hS n)
        have hnorm : dist (P (t n) + ((t n) ^ (k - 1) * τ n) • w)
              (P (t n) + ((t n) ^ (k - 1) * τ n) • wseq n) =
            ((t n) ^ (k - 1) * τ n) * ‖wseq n - w‖ := by
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hcoeff.le, norm_sub_rev]
        rw [hnorm] at hdist
        calc
          Metric.infDist (P (t n) + ((t n) ^ (k - 1) * τ n) • w) S / ((t n) ^ (k - 1) * τ n)
            ≤ (((t n) ^ (k - 1) * τ n) * ‖wseq n - w‖) / ((t n) ^ (k - 1) * τ n) :=
              div_le_div_of_nonneg_right hdist hcoeff.le
          _ = ‖wseq n - w‖ := mul_div_cancel_left₀ _ hcoeff.ne'
      simpa only [u, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    exact liminf_eq_zero_of_tendsto_comp hp_gt hcomp
  · intro hlim
    have hstep : ∀ n : ℕ, ∃ p : ℝ × ℝ,
        0 < p.1 ∧ p.1 < 1 / ((n : ℝ) + 1) ∧ 0 < p.2 ∧ p.2 < 1 / ((n : ℝ) + 1) ∧
        Metric.infDist (P p.1 + (p.1 ^ (k - 1) * p.2) • w) S / (p.1 ^ (k - 1) * p.2) <
          1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : Filter.liminf u (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) <
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [hlim]
        exact ENNReal.ofReal_pos.mpr (by positivity)
      have hfreq : ∃ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
          u p < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
      have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
          0 < p.1 ∧ p.1 < 1 / ((n : ℝ) + 1) :=
        tendsto_fst (Filter.inter_mem (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
          (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))))
      have hev2 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
          0 < p.2 ∧ p.2 < 1 / ((n : ℝ) + 1) :=
        tendsto_snd (Filter.inter_mem (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
          (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))))
      rcases (hfreq.and_eventually (hev1.and hev2)).exists with
        ⟨p, hp_lt, ⟨hp10, hp11⟩, ⟨hp20, hp21⟩⟩
      exact ⟨p, hp10, hp11, hp20, hp21,
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hp_lt⟩
    choose p hp10 hp11 hp20 hp21 hinf using hstep
    have hex : ∀ n : ℕ, ∃ y ∈ S,
        dist (P (p n).1 + ((p n).1 ^ (k - 1) * (p n).2) • w) y <
          ((p n).1 ^ (k - 1) * (p n).2) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
      have hcoeff : 0 < (p n).1 ^ (k - 1) * (p n).2 :=
        mul_pos (pow_pos (hp10 n) (k - 1)) (hp20 n)
      rw [← Metric.infDist_lt_iff hS_ne]
      have hd := (div_lt_iff₀ hcoeff).mp (hinf n)
      rw [mul_comm (1 / ((n : ℝ) + 1))] at hd
      exact hd
    choose y hyS hydist using hex
    refine mem_extendedTangentCone_iff.mpr ⟨hk, fun n ↦ (p n).1, fun n ↦ (p n).2,
      fun n ↦ w + ((p n).1 ^ (k - 1) * (p n).2)⁻¹ •
        (y n - (P (p n).1 + ((p n).1 ^ (k - 1) * (p n).2) • w)),
      hp10, ?_, hp20, ?_, ?_, fun n ↦ ?_⟩
    · exact squeeze_zero (fun n ↦ (hp10 n).le) (fun n ↦ (hp11 n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · exact squeeze_zero (fun n ↦ (hp20 n).le) (fun n ↦ (hp21 n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcoeff : 0 < (p n).1 ^ (k - 1) * (p n).2 :=
        mul_pos (pow_pos (hp10 n) (k - 1)) (hp20 n)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcoeff.le),
        ← dist_eq_norm']
      have hd := hydist n
      rw [inv_mul_le_iff₀ hcoeff]
      linarith
    · have hcoeff : (p n).1 ^ (k - 1) * (p n).2 ≠ 0 :=
        (mul_pos (pow_pos (hp10 n) (k - 1)) (hp20 n)).ne'
      have heq : P (p n).1 + ((p n).1 ^ (k - 1) * (p n).2) •
          (w + ((p n).1 ^ (k - 1) * (p n).2)⁻¹ •
            (y n - (P (p n).1 + ((p n).1 ^ (k - 1) * (p n).2) • w))) = y n := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hcoeff, one_smul]
        abel
      change P (p n).1 + ((p n).1 ^ (k - 1) * (p n).2) • _ ∈ S
      rw [heq]
      exact hyS n

/-- Unconditional distance `liminf` characterization of `extendedTangentCone k S x h` for `1 ≤ k`,
guarded by `x ∈ closure S`. -/
theorem mem_extendedTangentCone_iff_closure_and_liminf {k : ℕ} (hk : 1 ≤ k) {S : Set E} {x : E}
    (h : Fin (k - 1) → E) (w : E) :
    w ∈ extendedTangentCone k S x h ↔
      x ∈ closure S ∧
        Filter.liminf
          (fun p : ℝ × ℝ ↦
            ENNReal.ofReal
              (Metric.infDist
                (x + (∑ j : Fin (k - 1), p.1 ^ (j.val + 1) • h j) +
                  (p.1 ^ (k - 1) * p.2) • w) S /
                (p.1 ^ (k - 1) * p.2)))
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) = 0 :=
  ⟨fun hw ↦ ⟨mem_closure_of_nonempty_extendedTangentCone ⟨w, hw⟩,
    (mem_extendedTangentCone_iff_liminf hk
      (mem_closure_of_nonempty_extendedTangentCone ⟨w, hw⟩) h w).mp hw⟩,
   fun ⟨hx, hlim⟩ ↦ (mem_extendedTangentCone_iff_liminf hk hx h w).mpr hlim⟩

/-- Every proper tangent set `properTangentSet k S x h` is closed. -/
theorem isClosed_properTangentSet (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsClosed (properTangentSet k S x h) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [properTangentSet_zero]
    exact isClosed_empty
  · rw [properTangentSet_eq_seqLimsup hk]
    exact isClosed_seqLimsup

/-- Every extended tangent slice `extendedTangentSlice k α S x h` (`α : ℝ≥0∞`) is closed. -/
theorem isClosed_extendedTangentSlice (k : ℕ) (α : ℝ≥0∞) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    IsClosed (extendedTangentSlice k α S x h) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [extendedTangentSlice_zero]
    exact isClosed_empty
  · rw [extendedTangentSlice_eq_seqLimsup hk]
    have hcg : ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) ⊓
        comap (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 / p.1)) (𝓝 α)).IsCountablyGenerated := by
      have hprod := nhdsGT_prod_isCountablyGenerated
      infer_instance
    exact isClosed_seqLimsup

/-- Every extended tangent cone `extendedTangentCone k S x h` is closed. -/
theorem isClosed_extendedTangentCone (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsClosed (extendedTangentCone k S x h) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [extendedTangentCone_zero]
    exact isClosed_empty
  · rw [extendedTangentCone_eq_seqLimsup hk]
    have hprod := nhdsGT_prod_isCountablyGenerated
    exact isClosed_seqLimsup

/-- Every extended tangent cone `extendedTangentCone k S x h` is a positive cone. -/
theorem isPosCone_extendedTangentCone (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsPosCone (extendedTangentCone k S x h) := by
  rw [isPosCone_iff]
  intro w hw c hc
  rcases mem_extendedTangentCone_iff.mp hw with
    ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
  refine mem_extendedTangentCone_iff.mpr
    ⟨hk, t, fun n ↦ c⁻¹ * τ n, fun n ↦ c • wseq n, htpos, ht0,
      fun n ↦ mul_pos (inv_pos.mpr hc) (hτpos n), ?_, ?_, fun n ↦ ?_⟩
  · simpa only [mul_zero] using hτ0.const_mul c⁻¹
  · exact (continuous_const_smul c).tendsto w |>.comp hwseq
  · have hcoeff : (t n) ^ (k - 1) * (c⁻¹ * τ n) * c = (t n) ^ (k - 1) * τ n := by
      field_simp [hc.ne']
    have hsmul : ((t n) ^ (k - 1) * (c⁻¹ * τ n)) • (c • wseq n) =
        ((t n) ^ (k - 1) * τ n) • wseq n := by
      rw [smul_smul, hcoeff]
    rw [hsmul]
    exact hS n

/-- The `0`-slice `extendedTangentSlice k 0 S x h` is a positive cone. -/
theorem isPosCone_extendedTangentSlice_zero (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsPosCone (extendedTangentSlice k 0 S x h) := by
  rw [isPosCone_iff]
  intro w hw c hc
  rcases mem_extendedTangentSlice_zero_iff.mp hw with
    ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
  refine mem_extendedTangentSlice_zero_iff.mpr
    ⟨hk, t, fun n ↦ c⁻¹ * τ n, fun n ↦ c • wseq n, htpos, ht0,
      fun n ↦ mul_pos (inv_pos.mpr hc) (hτpos n), ?_, ?_, ?_, fun n ↦ ?_⟩
  · simpa only [mul_zero] using hτ0.const_mul c⁻¹
  · have hdiv : (fun n ↦ (c⁻¹ * τ n) / t n) = fun n ↦ c⁻¹ * (τ n / t n) := by
      ext n; ring
    rw [hdiv]
    simpa only [mul_zero] using hrat.const_mul c⁻¹
  · exact (continuous_const_smul c).tendsto w |>.comp hwseq
  · have hcoeff : (t n) ^ (k - 1) * (c⁻¹ * τ n) * c = (t n) ^ (k - 1) * τ n := by
      field_simp [hc.ne']
    have hsmul : ((t n) ^ (k - 1) * (c⁻¹ * τ n)) • (c • wseq n) =
        ((t n) ^ (k - 1) * τ n) • wseq n := by
      rw [smul_smul, hcoeff]
    rw [hsmul]
    exact hS n

/-- The asymptotic slice `extendedTangentSlice k ⊤ S x h` is a positive cone. -/
theorem isPosCone_extendedTangentSlice_top (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsPosCone (extendedTangentSlice k ⊤ S x h) := by
  rw [isPosCone_iff]
  intro w hw c hc
  rcases mem_extendedTangentSlice_top_iff.mp hw with
    ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
  refine mem_extendedTangentSlice_top_iff.mpr
    ⟨hk, t, fun n ↦ c⁻¹ * τ n, fun n ↦ c • wseq n, htpos, ht0,
      fun n ↦ mul_pos (inv_pos.mpr hc) (hτpos n), ?_, ?_, ?_, fun n ↦ ?_⟩
  · simpa only [mul_zero] using hτ0.const_mul c⁻¹
  · have hdiv : (fun n ↦ (c⁻¹ * τ n) / t n) = fun n ↦ c⁻¹ * (τ n / t n) := by
      ext n; ring
    rw [hdiv]
    exact hrat.const_mul_atTop (inv_pos.mpr hc)
  · exact (continuous_const_smul c).tendsto w |>.comp hwseq
  · have hcoeff : (t n) ^ (k - 1) * (c⁻¹ * τ n) * c = (t n) ^ (k - 1) * τ n := by
      field_simp [hc.ne']
    have hsmul : ((t n) ^ (k - 1) * (c⁻¹ * τ n)) • (c • wseq n) =
        ((t n) ^ (k - 1) * τ n) • wseq n := by
      rw [smul_smul, hcoeff]
    rw [hsmul]
    exact hS n

private lemma zero_mem_of_isClosed_of_isPosCone_of_nonempty {K : Set E} (hclosed : IsClosed K)
    (hcone : IsPosCone K) (hne : K.Nonempty) : (0 : E) ∈ K := by
  rcases hne with ⟨w, hw⟩
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • w) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hcone.smul hw (by positivity))

/-- Whenever `extendedTangentCone k S x h` is nonempty, it contains `0`. -/
theorem zero_mem_extendedTangentCone_of_nonempty {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (extendedTangentCone k S x h).Nonempty) :
    (0 : E) ∈ extendedTangentCone k S x h :=
  zero_mem_of_isClosed_of_isPosCone_of_nonempty
    (isClosed_extendedTangentCone k S x h) (isPosCone_extendedTangentCone k S x h) hne

/-- Whenever `extendedTangentSlice k 0 S x h` is nonempty, it contains `0`. -/
theorem zero_mem_extendedTangentSlice_zero_of_nonempty {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (extendedTangentSlice k 0 S x h).Nonempty) :
    (0 : E) ∈ extendedTangentSlice k 0 S x h :=
  zero_mem_of_isClosed_of_isPosCone_of_nonempty
    (isClosed_extendedTangentSlice k 0 S x h) (isPosCone_extendedTangentSlice_zero k S x h) hne

/-- Whenever `extendedTangentSlice k ⊤ S x h` is nonempty, it contains `0`. -/
theorem zero_mem_extendedTangentSlice_top_of_nonempty {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (extendedTangentSlice k ⊤ S x h).Nonempty) :
    (0 : E) ∈ extendedTangentSlice k ⊤ S x h :=
  zero_mem_of_isClosed_of_isPosCone_of_nonempty
    (isClosed_extendedTangentSlice k ⊤ S x h) (isPosCone_extendedTangentSlice_top k S x h) hne

end LiminfClosedCone

/-! ### Nonemptiness conditions and emptiness propagation -/

section Nonemptiness

section ArbitrarySpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- If `extendedTangentCone k S x h` is nonempty for `2 ≤ k`, then `(h_1, ..., h_{k-1})` is an
admissible tuple of directions (`h_j ∈ properTangentSet (j + 1) S x (h_1, ..., h_j)` for every
`j : Fin (k - 1)`). -/
theorem isAdmissibleDirections_of_nonempty_extendedTangentCone {k : ℕ} (hk : 2 ≤ k) {S : Set E}
    {x : E} {h : Fin (k - 1) → E} (hne : (extendedTangentCone k S x h).Nonempty) :
    IsAdmissibleDirections k S x h := by
  have hx : x ∈ closure S := mem_closure_of_nonempty_extendedTangentCone hne
  rcases hne with ⟨w, hw⟩
  rcases mem_extendedTangentCone_iff.mp hw with ⟨-, t, τ, wseq, htpos, ht0, -, hτ0, hwseq, hS⟩
  refine isAdmissibleDirections_iff.mpr ⟨hk, hx, fun j ↦ ?_⟩
  let tail : ℕ → E := fun n ↦
    h j + (∑ m : Fin (k - 1 - (j.val + 1)),
        (t n) ^ (m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩) +
      ((t n) ^ (k - 1 - (j.val + 1)) * τ n) • wseq n
  refine mem_properTangentSet_iff.mpr ⟨Nat.succ_pos j.val, t, tail, htpos, ht0, ?_, fun n ↦ ?_⟩
  · have hsum0 : Tendsto
        (fun n ↦ ∑ m : Fin (k - 1 - (j.val + 1)),
          (t n) ^ (m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩)
        atTop (𝓝 (0 : E)) := by
      have hterm : ∀ m : Fin (k - 1 - (j.val + 1)),
          Tendsto (fun n ↦ (t n) ^ (m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩)
            atTop (𝓝 (0 : E)) := fun m ↦ by
        simpa only [zero_pow (Nat.succ_ne_zero _), zero_smul] using
          (ht0.pow (m.val + 1)).smul_const (h ⟨j.val + 1 + m.val, by omega⟩)
      have hsum := tendsto_finsetSum Finset.univ fun m _ ↦ hterm m
      rwa [Finset.sum_eq_zero (fun _ _ ↦ rfl)] at hsum
    have hpow0 : Tendsto (fun n ↦ ((t n) ^ (k - 1 - (j.val + 1)) * τ n) • wseq n)
        atTop (𝓝 (0 : E)) := by
      simpa only [zero_smul] using
        (tendsto_zero_pow_mul_zero ht0 hτ0 (k - 1 - (j.val + 1))).smul hwseq
    simpa only [tail, add_zero] using ((tendsto_const_nhds (x := h j)).add hsum0).add hpow0
  · have hsplit :
        ∑ r : Fin (k - 1), (t n) ^ (r.val + 1) • h r =
          (∑ r : Fin j.val, (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
            (t n) ^ (j.val + 1) • h j +
            ∑ m : Fin (k - 1 - (j.val + 1)),
              (t n) ^ (j.val + 1 + (m.val + 1)) • h ⟨j.val + 1 + m.val, by omega⟩ := by
      have heq_len : (j.val + 1) + (k - 1 - (j.val + 1)) = k - 1 := by omega
      have hcast :
          ∑ r : Fin (k - 1), (t n) ^ (r.val + 1) • h r =
            ∑ r : Fin ((j.val + 1) + (k - 1 - (j.val + 1))),
              (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr heq_len.symm) _ _ fun r ↦ by
          simp only [finCongr_apply, Fin.val_cast]
      rw [hcast, Fin.sum_univ_add, Fin.sum_univ_castSucc]
      simp only [Fin.val_natAdd]
      have htail_sum :
          ∑ m : Fin (k - 1 - (j.val + 1)),
              (t n) ^ (j.val + 1 + m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩ =
            ∑ m : Fin (k - 1 - (j.val + 1)),
              (t n) ^ (j.val + 1 + (m.val + 1)) • h ⟨j.val + 1 + m.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring_nf
      rw [htail_sum]
      rfl
    have htail_expand :
        (t n) ^ (j.val + 1) • tail n =
          (t n) ^ (j.val + 1) • h j +
            (∑ m : Fin (k - 1 - (j.val + 1)),
              (t n) ^ (j.val + 1 + (m.val + 1)) • h ⟨j.val + 1 + m.val, by omega⟩) +
            ((t n) ^ (k - 1) * τ n) • wseq n := by
      dsimp only [tail]
      rw [smul_add, smul_add, Finset.smul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul, ← pow_add]
      · have hexp : j.val + 1 + (k - 1 - (j.val + 1)) = k - 1 := by
          have := j.isLt
          omega
        rw [smul_smul, ← mul_assoc, ← pow_add, hexp]
    have hpre :
        ∑ r : Fin (j.val + 1 - 1), (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩ =
          ∑ r : Fin j.val, (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩ :=
      rfl
    have hfull :
        x + (∑ r : Fin (j.val + 1 - 1), (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
            (t n) ^ (j.val + 1) • tail n =
          x + (∑ r : Fin (k - 1), (t n) ^ (r.val + 1) • h r) +
            ((t n) ^ (k - 1) * τ n) • wseq n := by
      rw [hpre, htail_expand, hsplit]
      abel
    rw [hfull]
    exact hS n

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- If `(h_1, ..., h_{k-1})` is polynomially admissible for `S` at `x`, then `0` lies in
`properTangentSet k S x h` (without any finite-dimensionality assumption). -/
theorem zero_mem_properTangentSet_of_isPolyAdmissibleDirections {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hpoly : IsPolyAdmissibleDirections k S x h) :
    (0 : E) ∈ properTangentSet k S x h := by
  rcases isPolyAdmissibleDirections_iff.mp hpoly with ⟨hk, t, htpos, ht0, hS⟩
  refine mem_properTangentSet_iff.mpr ⟨hk, t, fun _ ↦ 0, htpos, ht0, tendsto_const_nhds,
    fun n ↦ ?_⟩
  simpa only [smul_zero, add_zero] using hS n

/-- Emptiness propagation: if `1 ≤ k < m`, `properTangentSet k S x h = ∅`, and `h'` extends `h`,
then `extendedTangentCone m S x h' = ∅`. -/
theorem extendedTangentCone_eq_empty_of_properTangentSet_eq_empty {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k < m) {S : Set E} {x : E} {h : Fin (k - 1) → E} {h' : Fin (m - 1) → E}
    (hempty : properTangentSet k S x h = ∅)
    (hext : ∀ j : Fin (k - 1), h' ⟨j.val, by omega⟩ = h j) :
    extendedTangentCone m S x h' = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  have hadm : IsAdmissibleDirections m S x h' :=
    isAdmissibleDirections_of_nonempty_extendedTangentCone (by omega) ⟨w, hw⟩
  have hj := (isAdmissibleDirections_iff.mp hadm).2.2 ⟨k - 1, by omega⟩
  have hk_val : (⟨k - 1, by omega⟩ : Fin (m - 1)).val + 1 = k := by
    change (k - 1) + 1 = k
    omega
  have hcongr := properTangentSet_congr_order hk_val
    (h₁ := fun r ↦ h' ⟨r.val, by omega⟩) (h₂ := h)
    (fun r ↦ hext ⟨r.val, by
      have hr := r.isLt
      change r.val < (k - 1) + 1 - 1 at hr
      omega⟩) S x
  rw [hcongr, hempty] at hj
  exact hj

end ArbitrarySpace

private lemma sum_fin_split_last {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 2 ≤ k) (t : ℝ) (h : Fin (k - 1) → E) :
    ∑ j : Fin (k - 1), t ^ (j.val + 1) • h j =
      (∑ r : Fin (k - 1 - 1), t ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
        t ^ (k - 1) • h ⟨k - 2, by omega⟩ := by
  have heq_len : (k - 1 - 1) + 1 = k - 1 := by omega
  have hcast :
      ∑ j : Fin (k - 1), t ^ (j.val + 1) • h j =
        ∑ j : Fin ((k - 1 - 1) + 1), t ^ (j.val + 1) • h ⟨j.val, by omega⟩ :=
    Fintype.sum_equiv (finCongr heq_len.symm) _ _ fun j ↦ by
      simp only [finCongr_apply, Fin.val_cast]
  rw [hcast, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have h1 : t ^ (k - 1 - 1 + 1) = t ^ (k - 1) := congrArg (t ^ ·) (by omega)
  have h2 : h ⟨k - 1 - 1, by omega⟩ = h ⟨k - 2, by omega⟩ :=
    congrArg h (Fin.ext (by change k - 1 - 1 = k - 2; omega))
  rw [h1, h2]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if `2 ≤ k`, `h_{k-1}` lies in
`properTangentSet (k - 1) S x (h_1, ..., h_{k-2})`, and `(h_1, ..., h_{k-1})` is not
polynomially admissible, then `extendedTangentCone k S x h` contains a nonzero vector. -/
theorem exists_ne_zero_mem_extendedTangentCone_of_not_isPolyAdmissibleDirections {k : ℕ}
    (hk : 2 ≤ k) {S : Set E} {x : E} {h : Fin (k - 1) → E}
    (hnot : ¬ IsPolyAdmissibleDirections k S x h)
    (hlast : h ⟨k - 2, by omega⟩ ∈
      properTangentSet (k - 1) S x (fun r : Fin (k - 1 - 1) ↦ h ⟨r.val, by omega⟩)) :
    ∃ w : E, w ≠ 0 ∧ w ∈ extendedTangentCone k S x h := by
  rcases mem_properTangentSet_iff.mp hlast with ⟨-, t, wseq, htpos, ht0, hwseq, hS⟩
  have hev_ne : ∀ᶠ n in atTop, wseq n ≠ h ⟨k - 2, by omega⟩ := by
    by_contra hnot_ev
    rw [not_eventually] at hnot_ev
    rcases extraction_of_frequently_atTop hnot_ev with ⟨φ, hφ, hφ_eq⟩
    refine hnot (isPolyAdmissibleDirections_iff.mpr
      ⟨by omega, t ∘ φ, fun n ↦ htpos (φ n), ht0.comp hφ.tendsto_atTop, fun n ↦ ?_⟩)
    dsimp only [Function.comp_def]
    rw [sum_fin_split_last hk (t (φ n)) h, ← not_ne_iff.mp (hφ_eq n), ← add_assoc]
    exact hS (φ n)
  rcases eventually_atTop.mp hev_ne with ⟨N, hN⟩
  let t' : ℕ → ℝ := fun n ↦ t (n + N)
  let τ : ℕ → ℝ := fun n ↦ ‖wseq (n + N) - h ⟨k - 2, by omega⟩‖
  let w' : ℕ → E := fun n ↦ (τ n)⁻¹ • (wseq (n + N) - h ⟨k - 2, by omega⟩)
  have hτpos : ∀ n, 0 < τ n := fun n ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hN (n + N) (Nat.le_add_left N n)))
  have hw'_sphere : ∀ n, w' n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hτpos n).le),
      inv_mul_cancel₀ (hτpos n).ne']
  rcases (isCompact_sphere (0 : E) 1).tendsto_subseq hw'_sphere with ⟨w, hw_sphere, φ, hφ, hwlim⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_self] at hw_sphere
    norm_num at hw_sphere
  refine ⟨w, hw_ne, mem_extendedTangentCone_iff.mpr
    ⟨by omega, t' ∘ φ, τ ∘ φ, w' ∘ φ, fun n ↦ htpos (φ n + N),
      (ht0.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
      fun n ↦ hτpos (φ n), ?_, hwlim, fun n ↦ ?_⟩⟩
  · have hsub : Tendsto (fun n ↦ wseq (n + N) - h ⟨k - 2, by omega⟩) atTop (𝓝 (0 : E)) := by
      simpa only [Function.comp_def, sub_self] using
        (hwseq.comp (tendsto_add_atTop_nat N)).sub_const (h ⟨k - 2, by omega⟩)
    simpa only [Function.comp_def, norm_zero] using (hsub.norm).comp hφ.tendsto_atTop
  · have hstep_eq :
        x + (∑ j : Fin (k - 1), (t' (φ n)) ^ (j.val + 1) • h j) +
            ((t' (φ n)) ^ (k - 1) * τ (φ n)) • w' (φ n) =
          x + (∑ r : Fin (k - 1 - 1), (t (φ n + N)) ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
            (t (φ n + N)) ^ (k - 1) • wseq (φ n + N) := by
      have hcancel : (τ (φ n)) • w' (φ n) = wseq (φ n + N) - h ⟨k - 2, by omega⟩ := by
        dsimp only [w']
        rw [smul_smul, mul_inv_cancel₀ (hτpos (φ n)).ne', one_smul]
      dsimp only [t']
      rw [sum_fin_split_last hk (t (φ n + N)) h, mul_smul, hcancel, add_assoc, add_assoc,
        ← smul_add, add_sub_cancel, ← add_assoc]
    dsimp only [Function.comp_def]
    rw [hstep_eq]
    exact hS (φ n + N)

/-- In a finite-dimensional real normed space, if `2 ≤ k` and `h_{k-1}` lies in
`properTangentSet (k - 1) S x (h_1, ..., h_{k-2})`, then `extendedTangentCone k S x h` is
nonempty. -/
theorem nonempty_extendedTangentCone_of_mem_properTangentSet {k : ℕ} (hk : 2 ≤ k) {S : Set E}
    {x : E} {h : Fin (k - 1) → E}
    (hlast : h ⟨k - 2, by omega⟩ ∈
      properTangentSet (k - 1) S x (fun r : Fin (k - 1 - 1) ↦ h ⟨r.val, by omega⟩)) :
    (extendedTangentCone k S x h).Nonempty := by
  by_cases hpoly : IsPolyAdmissibleDirections k S x h
  · exact ⟨0, properTangentSet_subset_extendedTangentCone k S x h
      (zero_mem_properTangentSet_of_isPolyAdmissibleDirections hpoly)⟩
  · rcases exists_ne_zero_mem_extendedTangentCone_of_not_isPolyAdmissibleDirections
        hk hpoly hlast with ⟨w, -, hw⟩
    exact ⟨w, hw⟩

/-- In a finite-dimensional real normed space, admissibility of `(h_1, ..., h_{k-1})` guarantees
nonemptiness of `extendedTangentCone k S x h`. -/
theorem nonempty_extendedTangentCone_of_isAdmissibleDirections {k : ℕ} (hk : 2 ≤ k) {S : Set E}
    {x : E} {h : Fin (k - 1) → E} (hadm : IsAdmissibleDirections k S x h) :
    (extendedTangentCone k S x h).Nonempty :=
  nonempty_extendedTangentCone_of_mem_properTangentSet hk
    ((isAdmissibleDirections_iff_last hk).mp hadm)

/-- In a finite-dimensional real normed space (`2 ≤ k`), `extendedTangentCone k S x h` is
nonempty iff `(h_1, ..., h_{k-1})` is admissible. -/
theorem nonempty_extendedTangentCone_iff_isAdmissibleDirections {k : ℕ} (hk : 2 ≤ k) {S : Set E}
    {x : E} {h : Fin (k - 1) → E} :
    (extendedTangentCone k S x h).Nonempty ↔ IsAdmissibleDirections k S x h :=
  ⟨isAdmissibleDirections_of_nonempty_extendedTangentCone hk,
   nonempty_extendedTangentCone_of_isAdmissibleDirections hk⟩

end FiniteDimensional

end Nonemptiness

/-! ### Reduction lemmas and scaling laws -/

section ReductionsAndScaling

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along zero directions `0 : Fin (k - 1) → E`, `properTangentSet k S x 0` coincides with
`posTangentConeAt S x` for every `1 ≤ k`. -/
theorem properTangentSet_zero_dirs {k : ℕ} (hk : 1 ≤ k) (S : Set E) (x : E) :
    properTangentSet k S x 0 = posTangentConeAt S x := by
  ext w
  rw [mem_properTangentSet_iff, mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨-, t, wseq, htpos, ht0, hwseq, hS⟩
    refine ⟨fun n ↦ (t n) ^ k, wseq, fun n ↦ pow_pos (htpos n) k, ?_, hwseq, fun n ↦ ?_⟩
    · simpa [zero_pow (by omega : k ≠ 0)] using ht0.pow k
    · simpa only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] using hS n
  · rintro ⟨t, wseq, htpos, ht0, hwseq, hS⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    refine ⟨hk, fun n ↦ (t n) ^ ((k : ℝ)⁻¹), wseq,
      fun n ↦ Real.rpow_pos_of_pos (htpos n) (k : ℝ)⁻¹, ?_, hwseq, fun n ↦ ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ r ^ ((k : ℝ)⁻¹)) 0 :=
        Real.continuousAt_rpow_const 0 (k : ℝ)⁻¹ (Or.inr (inv_pos.mpr hk_pos).le)
      simpa only [Function.comp_def, Real.zero_rpow (inv_pos.mpr hk_pos).ne'] using
        hcont.tendsto.comp ht0
    · have hpow : ((t n) ^ ((k : ℝ)⁻¹)) ^ k = t n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (htpos n).le,
          inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
      simpa only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, hpow] using hS n

/-- Along zero directions `0 : Fin (k - 1) → E`, `extendedTangentCone k S x 0` coincides with
`posTangentConeAt S x` for every `1 ≤ k`. -/
theorem extendedTangentCone_zero_dirs {k : ℕ} (hk : 1 ≤ k) (S : Set E) (x : E) :
    extendedTangentCone k S x 0 = posTangentConeAt S x := by
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · rcases mem_extendedTangentCone_iff.mp hw with
      ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun n ↦ (t n) ^ (k - 1) * τ n, wseq,
        fun n ↦ mul_pos (pow_pos (htpos n) (k - 1)) (hτpos n),
        tendsto_zero_pow_mul_zero ht0 hτ0 (k - 1), hwseq, fun n ↦ ?_⟩
    simpa only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] using hS n
  · rw [← properTangentSet_zero_dirs hk S x]
    exact properTangentSet_subset_extendedTangentCone k S x 0

/-- For `2 ≤ k`, `extendedTangentCone k S x (0, ..., 0, v)` reduces to the second-order extended
tangent cone `extendedTangentCone 2 S x ![v]`. -/
theorem extendedTangentCone_init_zero_snoc {k : ℕ} (hk : 2 ≤ k) (S : Set E) (x v : E) :
    extendedTangentCone k S x (Pi.single ⟨k - 2, by omega⟩ v) =
      extendedTangentCone 2 S x ![v] := by
  have hsum_single : ∀ (t : ℝ),
      (∑ j : Fin (k - 1), t ^ (j.val + 1) • (Pi.single ⟨k - 2, by omega⟩ v) j) =
        t ^ (k - 1) • v := fun t ↦ by
    rw [Finset.sum_eq_single ⟨k - 2, by omega⟩]
    · simp only [Pi.single_eq_same]
      congr 2
      omega
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hsum_two : ∀ (s : ℝ), (∑ j : Fin (2 - 1), s ^ (j.val + 1) • ![v] j) = s • v := fun s ↦ by
    simp
  ext w
  rw [mem_extendedTangentCone_iff, mem_extendedTangentCone_iff]
  simp_rw [hsum_single, hsum_two]
  constructor
  · rintro ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
    refine ⟨by omega, fun n ↦ (t n) ^ (k - 1), τ, wseq,
      fun n ↦ pow_pos (htpos n) (k - 1), ?_, hτpos, hτ0, hwseq, fun n ↦ ?_⟩
    · simpa [zero_pow (by omega : k - 1 ≠ 0)] using ht0.pow (k - 1)
    · simpa only [show 2 - 1 = 1 by rfl, pow_one] using hS n
  · rintro ⟨-, s, τ, wseq, hspos, hs0, hτpos, hτ0, hwseq, hS⟩
    have hm_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by omega, fun n ↦ (s n) ^ (((k - 1 : ℕ) : ℝ)⁻¹), τ, wseq,
      fun n ↦ Real.rpow_pos_of_pos (hspos n) ((k - 1 : ℕ) : ℝ)⁻¹, ?_, hτpos, hτ0, hwseq,
      fun n ↦ ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ r ^ (((k - 1 : ℕ) : ℝ)⁻¹)) 0 :=
        Real.continuousAt_rpow_const 0 ((k - 1 : ℕ) : ℝ)⁻¹ (Or.inr (inv_pos.mpr hm_pos).le)
      simpa only [Function.comp_def, Real.zero_rpow (inv_pos.mpr hm_pos).ne'] using
        hcont.tendsto.comp hs0
    · have hpow : ((s n) ^ (((k - 1 : ℕ) : ℝ)⁻¹)) ^ (k - 1) = s n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hspos n).le,
          inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
      simpa only [hpow, show 2 - 1 = 1 by rfl, pow_one] using hS n

/-- If `1 ≤ m < k` and `h' : Fin (k - 1) → E` extends `h : Fin (m - 1) → E` by zeros, then
`extendedTangentCone k S x h'` is contained in the `0`-slice `extendedTangentSlice m 0 S x h`. -/
theorem extendedTangentCone_append_zero_subset_slice_zero {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (S : Set E) (x : E) {h : Fin (m - 1) → E} {h' : Fin (k - 1) → E}
    (hinit : ∀ j : Fin (m - 1), h' ⟨j.val, by omega⟩ = h j)
    (hzero : ∀ j : Fin (k - 1), m - 1 ≤ j.val → h' j = 0) :
    extendedTangentCone k S x h' ⊆ extendedTangentSlice m 0 S x h := by
  intro w hw
  rcases mem_extendedTangentCone_iff.mp hw with
    ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
  refine mem_extendedTangentSlice_zero_iff.mpr
    ⟨hm, t, fun n ↦ (t n) ^ (k - m) * τ n, wseq, htpos, ht0,
      fun n ↦ mul_pos (pow_pos (htpos n) (k - m)) (hτpos n),
      tendsto_zero_pow_mul_zero ht0 hτ0 (k - m), ?_, hwseq, fun n ↦ ?_⟩
  · have hdiv : (fun n ↦ ((t n) ^ (k - m) * τ n) / t n) =
        fun n ↦ (t n) ^ (k - m - 1) * τ n := by
      ext n
      conv_lhs => rw [show k - m = (k - m - 1) + 1 by omega, pow_succ]
      have htn : t n ≠ 0 := (htpos n).ne'
      field_simp [htn]
    rw [hdiv]
    exact tendsto_zero_pow_mul_zero ht0 hτ0 (k - m - 1)
  · have hsum :
        ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h' j =
          ∑ j : Fin (m - 1), (t n) ^ (j.val + 1) • h j := by
      have heq_len : (m - 1) + ((k - 1) - (m - 1)) = k - 1 := by omega
      have hcast :
          ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h' j =
            ∑ j : Fin ((m - 1) + ((k - 1) - (m - 1))),
              (t n) ^ (j.val + 1) • h' ⟨j.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr heq_len.symm) _ _ fun j ↦ by
          simp only [finCongr_apply, Fin.val_cast]
      rw [hcast, Fin.sum_univ_add]
      have hleft :
          ∑ j : Fin (m - 1), (t n) ^ ((Fin.castAdd ((k - 1) - (m - 1)) j).val + 1) •
              h' ⟨(Fin.castAdd ((k - 1) - (m - 1)) j).val, by omega⟩ =
            ∑ j : Fin (m - 1), (t n) ^ (j.val + 1) • h j :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [Fin.val_castAdd, hinit j]
      have hright :
          ∑ j : Fin ((k - 1) - (m - 1)),
              (t n) ^ ((Fin.natAdd (m - 1) j).val + 1) •
                h' ⟨(Fin.natAdd (m - 1) j).val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hzero ⟨(Fin.natAdd (m - 1) j).val, by omega⟩ (by simp [Fin.val_natAdd]), smul_zero]
      rw [hleft, hright, add_zero]
    have hcoeff : (t n) ^ (m - 1) * ((t n) ^ (k - m) * τ n) = (t n) ^ (k - 1) * τ n := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    dsimp only
    rw [← hsum, hcoeff]
    exact hS n

/-- Specialization of `extendedTangentCone_append_zero_subset_slice_zero` to `m = 2`:
`extendedTangentCone k S x (v, 0, ..., 0) ⊆ extendedTangentSlice 2 0 S x ![v]` for `2 < k`. -/
theorem extendedTangentCone_cons_zero_subset_slice_zero {k : ℕ} (hk : 2 < k) (S : Set E) (x v : E) :
    extendedTangentCone k S x (Pi.single (⟨0, by omega⟩ : Fin (k - 1)) v) ⊆
      extendedTangentSlice 2 0 S x ![v] := by
  refine extendedTangentCone_append_zero_subset_slice_zero (by omega) hk S x ?_ ?_
  · intro j
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hj0]
    simp
  · intro j hj
    have hne : j ≠ (⟨0, by omega⟩ : Fin (k - 1)) := by
      intro heq
      have hv : j.val = 0 := congrArg Fin.val heq
      omega
    simp [hne]

/-- Nonemptiness of `extendedTangentSlice k 0 S x h` implies `0 ∈ properTangentSet k S x h`. -/
theorem zero_mem_properTangentSet_of_nonempty_extendedTangentSlice_zero {k : ℕ} {S : Set E}
    {x : E} {h : Fin (k - 1) → E} (hne : (extendedTangentSlice k 0 S x h).Nonempty) :
    (0 : E) ∈ properTangentSet k S x h := by
  rcases hne with ⟨w, hw⟩
  rcases mem_extendedTangentSlice_zero_iff.mp hw with
    ⟨hk, t, τ, wseq, htpos, ht0, -, -, hrat, hwseq, hS⟩
  refine mem_properTangentSet_iff.mpr ⟨hk, t, fun n ↦ (τ n / t n) • wseq n, htpos, ht0,
    by simpa only [zero_smul] using hrat.smul hwseq, fun n ↦ ?_⟩
  have hcoeff : (t n) ^ k * (τ n / t n) = (t n) ^ (k - 1) * τ n := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    field_simp [(htpos n).ne']
  have hsmul : (t n) ^ k • ((τ n / t n) • wseq n) = ((t n) ^ (k - 1) * τ n) • wseq n := by
    rw [smul_smul, hcoeff]
  rw [hsmul]
  exact hS n

/-- If `extendedTangentSlice k 0 S x h` is nonempty, then `0` lies in every positive finite slice
`extendedTangentSlice k (ENNReal.ofReal α) S x h` (`0 < α`). -/
theorem zero_mem_extendedTangentSlice_of_nonempty_zero {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (extendedTangentSlice k 0 S x h).Nonempty) {α : ℝ}
    (hα : 0 < α) :
    (0 : E) ∈ extendedTangentSlice k (ENNReal.ofReal α) S x h := by
  rw [extendedTangentSlice_ofReal_eq_inv_smul hα, Set.mem_inv_smul_set_iff₀ hα.ne', smul_zero]
  exact zero_mem_properTangentSet_of_nonempty_extendedTangentSlice_zero hne

/-- Scaling the directions `h j ↦ β ^ (j.val + 1) • h j` (`0 < β`) dilates every
`α`-slice by `β ^ k`. -/
theorem extendedTangentSlice_smul_dirs {β : ℝ} (hβ : 0 < β) (k : ℕ) (α : ℝ≥0∞) (S : Set E)
    (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x (fun j ↦ β ^ (j.val + 1) • h j) =
      (β ^ k) • extendedTangentSlice k α S x h := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (pow_pos hβ k).ne',
      mem_extendedTangentSlice_iff, mem_extendedTangentSlice_iff]
    constructor
    · rintro ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
      refine ⟨hk, fun n ↦ β * t n, fun n ↦ β * τ n, fun n ↦ (β ^ k)⁻¹ • wseq n,
        fun n ↦ mul_pos hβ (htpos n), ?_, fun n ↦ mul_pos hβ (hτpos n), ?_, ?_, ?_, fun n ↦ ?_⟩
      · simpa only [mul_zero] using ht0.const_mul β
      · simpa only [mul_zero] using hτ0.const_mul β
      · have hdiv : (fun n ↦ ENNReal.ofReal ((β * τ n) / (β * t n))) =
            fun n ↦ ENNReal.ofReal (τ n / t n) := by
          ext n
          congr 1
          field_simp [hβ.ne']
        rwa [hdiv]
      · exact (continuous_const_smul (β ^ k)⁻¹).tendsto w |>.comp hwseq
      · have hsum :
            ∑ j : Fin (k - 1), (β * t n) ^ (j.val + 1) • h j =
              ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • (β ^ (j.val + 1) • h j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, smul_smul, mul_comm (β ^ (j.val + 1))]
        have hcoeff : ((β * t n) ^ (k - 1) * (β * τ n)) * (β ^ k)⁻¹ =
            (t n) ^ (k - 1) * τ n := by
          have hpow : β ^ (k - 1) * β = β ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          have hrearr : ((β * t n) ^ (k - 1) * (β * τ n)) * (β ^ k)⁻¹ =
              (β ^ (k - 1) * β) * (β ^ k)⁻¹ * ((t n) ^ (k - 1) * τ n) := by
            rw [mul_pow]
            ring
          rw [hrearr, hpow, mul_inv_cancel₀ (pow_pos hβ k).ne', one_mul]
        have hsmul : ((β * t n) ^ (k - 1) * (β * τ n)) • ((β ^ k)⁻¹ • wseq n) =
            ((t n) ^ (k - 1) * τ n) • wseq n := by
          rw [smul_smul, hcoeff]
        dsimp only
        rw [hsum, hsmul]
        exact hS n
    · rintro ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
      refine ⟨hk, fun n ↦ β⁻¹ * t n, fun n ↦ β⁻¹ * τ n, fun n ↦ (β ^ k) • wseq n,
        fun n ↦ mul_pos (inv_pos.mpr hβ) (htpos n), ?_,
        fun n ↦ mul_pos (inv_pos.mpr hβ) (hτpos n), ?_, ?_, ?_, fun n ↦ ?_⟩
      · simpa only [mul_zero] using ht0.const_mul β⁻¹
      · simpa only [mul_zero] using hτ0.const_mul β⁻¹
      · have hdiv : (fun n ↦ ENNReal.ofReal ((β⁻¹ * τ n) / (β⁻¹ * t n))) =
            fun n ↦ ENNReal.ofReal (τ n / t n) := by
          ext n
          congr 1
          field_simp [hβ.ne']
        rwa [hdiv]
      · have hlim : Tendsto (fun n ↦ (β ^ k) • wseq n) atTop (𝓝 ((β ^ k) • ((β ^ k)⁻¹ • w))) :=
          (continuous_const_smul (β ^ k)).tendsto ((β ^ k)⁻¹ • w) |>.comp hwseq
        simpa only [smul_inv_smul₀ (pow_pos hβ k).ne'] using hlim
      · have hsum :
            ∑ j : Fin (k - 1), (β⁻¹ * t n) ^ (j.val + 1) • (β ^ (j.val + 1) • h j) =
              ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, smul_smul, mul_assoc, mul_comm ((t n) ^ (j.val + 1)),
            ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_pos hβ (j.val + 1)).ne', one_mul]
        have hcoeff : ((β⁻¹ * t n) ^ (k - 1) * (β⁻¹ * τ n)) * (β ^ k) =
            (t n) ^ (k - 1) * τ n := by
          rw [mul_pow, inv_pow]
          have hpow : β ^ (k - 1) * β = β ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          calc
            ((β ^ (k - 1))⁻¹ * (t n) ^ (k - 1) * (β⁻¹ * τ n)) * β ^ k
              = (β ^ (k - 1) * β)⁻¹ * β ^ k * ((t n) ^ (k - 1) * τ n) := by ring
            _ = (β ^ k)⁻¹ * β ^ k * ((t n) ^ (k - 1) * τ n) := by rw [hpow]
            _ = (t n) ^ (k - 1) * τ n := by rw [inv_mul_cancel₀ (pow_pos hβ k).ne', one_mul]
        have hsmul : ((β⁻¹ * t n) ^ (k - 1) * (β⁻¹ * τ n)) • ((β ^ k) • wseq n) =
            ((t n) ^ (k - 1) * τ n) • wseq n := by
          rw [smul_smul, hcoeff]
        dsimp only
        rw [hsum, hsmul]
        exact hS n

private lemma smul_set_eq_of_isPosCone {K : Set E} (hK : IsPosCone K) {c : ℝ}
    (hc : 0 < c) : c • K = K := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  exact ⟨fun hw ↦ by simpa only [smul_inv_smul₀ hc.ne'] using hK.smul hw hc,
    fun hw ↦ hK.smul hw (inv_pos.mpr hc)⟩

/-- Scaling the directions `h j ↦ β ^ (j.val + 1) • h j` (`0 < β`) scales the slice index by
`β ^ k`: `T^k_{β^k * α} S(x, β • h) = T^k_α S(x, h)`. -/
theorem extendedTangentSlice_smul_index {β : ℝ} (hβ : 0 < β) (k : ℕ) (α : ℝ≥0∞) (S : Set E)
    (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice k (ENNReal.ofReal (β ^ k) * α) S x (fun j ↦ β ^ (j.val + 1) • h j) =
      extendedTangentSlice k α S x h := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · rw [extendedTangentSlice_smul_dirs hβ]
    rcases eq_or_ne α 0 with rfl | hα0
    · rw [mul_zero]
      exact smul_set_eq_of_isPosCone (isPosCone_extendedTangentSlice_zero k S x h) (pow_pos hβ k)
    · rcases eq_or_ne α ⊤ with rfl | hαtop
      · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hβ k)).ne']
        exact smul_set_eq_of_isPosCone (isPosCone_extendedTangentSlice_top k S x h) (pow_pos hβ k)
      · have hpos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
        have hcoe : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal hαtop
        rw [← hcoe, ← ENNReal.ofReal_mul (pow_pos hβ k).le,
          extendedTangentSlice_ofReal_eq_inv_smul (mul_pos (pow_pos hβ k) hpos),
          extendedTangentSlice_ofReal_eq_inv_smul hpos, smul_smul, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ (pow_pos hβ k).ne', one_mul]

/-- The `0`-slice is invariant under scaling `h j ↦ β ^ (j.val + 1) • h j` (`0 < β`). -/
theorem extendedTangentSlice_zero_smul_dirs {β : ℝ} (hβ : 0 < β) (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k 0 S x (fun j ↦ β ^ (j.val + 1) • h j) =
      extendedTangentSlice k 0 S x h := by
  simpa only [mul_zero] using extendedTangentSlice_smul_index hβ k 0 S x h

/-- The asymptotic slice `T^k_⊤` is invariant under scaling `h j ↦ β ^ (j.val + 1) • h j`
(`0 < β`). -/
theorem extendedTangentSlice_top_smul_dirs {β : ℝ} (hβ : 0 < β) (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k ⊤ S x (fun j ↦ β ^ (j.val + 1) • h j) =
      extendedTangentSlice k ⊤ S x h := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · have hmul : ENNReal.ofReal (β ^ k) * ⊤ = ⊤ :=
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hβ k)).ne'
    simpa only [hmul] using extendedTangentSlice_smul_index hβ k ⊤ S x h

/-- The full extended tangent cone is invariant under scaling `h j ↦ β ^ (j.val + 1) • h j`
(`0 < β`). -/
theorem extendedTangentCone_smul_dirs {β : ℝ} (hβ : 0 < β) (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentCone k S x (fun j ↦ β ^ (j.val + 1) • h j) =
      extendedTangentCone k S x h := by
  rw [extendedTangentCone_eq_iUnion_slice, extendedTangentCone_eq_iUnion_slice]
  refine (iUnion_congr_of_surjective (fun α ↦ ENNReal.ofReal (β ^ k) * α) ?_ fun α ↦ ?_).symm
  · intro γ
    refine ⟨(ENNReal.ofReal (β ^ k))⁻¹ * γ, ?_⟩
    have hpos : ENNReal.ofReal (β ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hβ k)).ne'
    dsimp only
    rw [← mul_assoc, ENNReal.mul_inv_cancel hpos ENNReal.ofReal_ne_top, one_mul]
  · exact extendedTangentSlice_smul_index hβ k α S x h

end ReductionsAndScaling

end PaperLib.VariationalAnalysis
