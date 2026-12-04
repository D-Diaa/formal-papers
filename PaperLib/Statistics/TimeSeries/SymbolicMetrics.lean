module

public import PaperLib.InformationTheory.Entropy.PermutationEntropy.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Symbolic Time Series Metrics, Transcripts, and Window Distances

This module develops discrete-time sliding-window embeddings, symbolic ordinal-pattern time
series (`TimeSeries.ordinalSeries`), algebraic group transcription series
(`TimeSeries.leftTranscriptSeries` and `TimeSeries.rightTranscriptSeries`), sliding-window Hamming
distances (`TimeSeries.windowHammingDist`), concurrent window `ℓ_p` metrics
(`TimeSeries.windowLpDist`) with `p`-norm antitonicity (`TimeSeries.dist_piLp_le_of_le` and
`TimeSeries.windowLpDist_le_of_le`), and half-down integer rounding (`TimeSeries.roundHalfDown`).

## Main declarations

- `TimeSeries.slidingWindow`, `TimeSeries.finiteSegment`, `TimeSeries.ordinalSeries`:
  unit-delay sliding windows, initial finite segments, and `Equiv.Perm (Fin L)`-valued symbolic
  ordinal time series built over `PaperLib.InformationTheory.ordinalPattern`.
- `TimeSeries.strictMono_comp_ordinalPattern_of_injective`,
  `TimeSeries.eq_ordinalPattern_iff_strictMono_of_injective`,
  `TimeSeries.eq_ordinalPattern_iff_monotone_and_tieBreak`,
  `TimeSeries.ordinalPattern_tieBreak_perturb`: strict-monotonicity and index-order tie-breaking
  characterizations of `PaperLib.InformationTheory.ordinalPattern` together with small linear-drift
  perturbation stability (`w i + δ * i`).
- `TimeSeries.rightTranscriptSeries`, `TimeSeries.leftTranscriptSeries`,
  `TimeSeries.leftTranscriptSeries_eq_one_iff`, `TimeSeries.rightTranscriptSeries_eq_one_iff`,
  `TimeSeries.transcriptSeries_eq_one_iff`,
  `TimeSeries.rightTranscriptSeries_eq_leftTranscriptSeries`: right (`b t * (a t)⁻¹`) and left
  (`(a t)⁻¹ * b t`) transcription series for group-valued time series.
- `TimeSeries.windowHammingDist`, `TimeSeries.windowHammingDist_eq_card_filter`,
  `TimeSeries.dist_toHamming_slidingWindow`, `TimeSeries.windowHammingDist_le`,
  `TimeSeries.windowHammingDist_mul_left`, `TimeSeries.windowHammingDist_mul_right`,
  `TimeSeries.windowHammingDist_eq_leftTranscript_ne_one`,
  `TimeSeries.windowHammingDist_eq_rightTranscript_ne_one`,
  `TimeSeries.windowHammingDist_eq_transcript_ne_one`: sliding-window Hamming distance,
  `Hamming.toHamming` metric bridge, `≤ W` bound, bilateral group invariance, and transcript
  weight identities.
- `TimeSeries.windowToLp`, `TimeSeries.windowLpDist`, `TimeSeries.windowLpDist_one`,
  `TimeSeries.windowLpDist_L1`, `TimeSeries.windowLpDist_L1_natCast`, `TimeSeries.windowLpDist_L2`,
  `TimeSeries.windowLpDist_top`, `TimeSeries.windowLpDist_top_natCast`,
  `TimeSeries.dist_piLp_le_of_le`, `TimeSeries.windowLpDist_le_of_le`,
  `TimeSeries.windowLpDist_top_le_two_le_one`: concurrent `PiLp` window embeddings, closed-form
  `W = 1`, `p = 1`, `p = 2`, and `p = ⊤` distance formulas, and finite-product `p`-norm
  antitonicity for `0 < p ≤ q`.
- `TimeSeries.roundHalfDown`, `TimeSeries.eq_roundHalfDown_iff`,
  `TimeSeries.roundHalfDown_mem_Ioc`, `TimeSeries.roundHalfDown_intCast`,
  `TimeSeries.roundHalfDown_nonneg`: half-down integer rounding `x ↦ ⌈x - 1 / 2⌉`.
-/

public section

namespace TimeSeries

open scoped ENNReal

/-! ### 1. Sliding Windows and Ordinal Pattern Series -/

section OrdinalSeries

/-- Length-`L` unit-delay sliding window `(x_t, x_{t+1}, ..., x_{t+L-1})` extracted from a
discrete-time series `x : ℕ → α` at time index `t`. -/
def slidingWindow {α : Type*} (x : ℕ → α) (L t : ℕ) : Fin L → α :=
  fun k ↦ x (t + k.val)

/-- Definitional unfolding of `TimeSeries.slidingWindow`. -/
theorem slidingWindow_def {α : Type*} (x : ℕ → α) (L t : ℕ) :
    slidingWindow x L t = fun k ↦ x (t + k.val) := by exact rfl

/-- Evaluation of `TimeSeries.slidingWindow` at offset `k : Fin L`. -/
@[simp]
theorem slidingWindow_apply {α : Type*} (x : ℕ → α) (L t : ℕ) (k : Fin L) :
    slidingWindow x L t k = x (t + k.val) := by exact rfl

/-- Initial length-`N` segment `(x_0, ..., x_{N-1})` extracted from `x : ℕ → α`. -/
def finiteSegment {α : Type*} (x : ℕ → α) (N : ℕ) : Fin N → α :=
  slidingWindow x N 0

/-- Definitional unfolding of `TimeSeries.finiteSegment`. -/
theorem finiteSegment_def {α : Type*} (x : ℕ → α) (N : ℕ) :
    finiteSegment x N = slidingWindow x N 0 := by exact rfl

/-- Evaluation of `TimeSeries.finiteSegment` at index `k : Fin N`. -/
@[simp]
theorem finiteSegment_apply {α : Type*} (x : ℕ → α) (N : ℕ) (k : Fin N) :
    finiteSegment x N k = x k.val := by
  simp [finiteSegment_def]

/-- Symbolic ordinal-pattern time series `t ↦ Π(x_t, ..., x_{t+L-1})` taking values in
`Equiv.Perm (Fin L)`. -/
def ordinalSeries {α : Type*} [LinearOrder α] (x : ℕ → α) (L t : ℕ) : Equiv.Perm (Fin L) :=
  PaperLib.InformationTheory.ordinalPattern (slidingWindow x L t)

/-- Definitional unfolding of `TimeSeries.ordinalSeries`. -/
theorem ordinalSeries_def {α : Type*} [LinearOrder α] (x : ℕ → α) (L t : ℕ) :
    ordinalSeries x L t =
      PaperLib.InformationTheory.ordinalPattern (slidingWindow x L t) := by
  exact rfl

/-- Evaluation of `TimeSeries.ordinalSeries` at index `k : Fin L`. -/
@[simp]
theorem ordinalSeries_apply {α : Type*} [LinearOrder α] (x : ℕ → α) (L t : ℕ) (k : Fin L) :
    ordinalSeries x L t k =
      PaperLib.InformationTheory.ordinalPattern (slidingWindow x L t) k := by
  exact rfl

/-- When a window `w : Fin L → α` has pairwise distinct entries, its ordinal pattern arranges `w`
into strictly increasing order `w (r 0) < w (r 1) < ⋯ < w (r (L - 1))`. -/
theorem strictMono_comp_ordinalPattern_of_injective {α : Type*} [LinearOrder α] {L : ℕ}
    {w : Fin L → α} (hw : Function.Injective w) :
    StrictMono (w ∘ PaperLib.InformationTheory.ordinalPattern w) :=
  (PaperLib.InformationTheory.monotone_comp_ordinalPattern w).strictMono_of_injective
    (hw.comp (PaperLib.InformationTheory.ordinalPattern w).injective)

/-- On an injective window `w : Fin L → α`, `PaperLib.InformationTheory.ordinalPattern w` is
uniquely characterized as the permutation `r` making `w ∘ r` strictly increasing. -/
theorem eq_ordinalPattern_iff_strictMono_of_injective {α : Type*} [LinearOrder α] {L : ℕ}
    {w : Fin L → α} (hw : Function.Injective w) (r : Equiv.Perm (Fin L)) :
    r = PaperLib.InformationTheory.ordinalPattern w ↔ StrictMono (w ∘ r) := by
  refine ⟨fun h ↦ h ▸ strictMono_comp_ordinalPattern_of_injective hw, fun hr ↦ ?_⟩
  refine PaperLib.InformationTheory.eq_ordinalPattern_iff.mpr ⟨hr.monotone, fun i j _ hweq ↦ ?_⟩
  have hij : i = j := r.injective (hw hweq)
  subst hij
  exact le_rfl

/-- For an arbitrary window `w : Fin L → α` (allowing ties),
`PaperLib.InformationTheory.ordinalPattern w` is uniquely characterized by monotonicity of `w ∘ r`
together with the index-order tie-breaking rule `r i < r j` whenever `i < j` and
`w (r i) = w (r j)`. -/
theorem eq_ordinalPattern_iff_monotone_and_tieBreak {α : Type*} [LinearOrder α] {L : ℕ}
    (w : Fin L → α) (r : Equiv.Perm (Fin L)) :
    r = PaperLib.InformationTheory.ordinalPattern w ↔
      Monotone (w ∘ r) ∧ ∀ i j : Fin L, i < j → w (r i) = w (r j) → r i < r j := by
  rw [PaperLib.InformationTheory.eq_ordinalPattern_iff, Tuple.isStable_iff]
  refine and_congr_right' ⟨fun hstab i j hij hwij ↦ ?_, fun htie x y hxy ↦ ?_⟩
  · have hle : r i ≤ r j := (hstab hwij).mpr (by simpa using hij.le)
    exact lt_of_le_of_ne hle fun heq ↦ hij.ne (r.injective heq)
  · constructor
    · intro hle
      by_contra hnot
      have hlt : r⁻¹ y < r⁻¹ x := lt_of_not_ge hnot
      have hyx : y < x := by
        simpa using htie (r⁻¹ y) (r⁻¹ x) hlt (by simpa using hxy.symm)
      exact not_lt_of_ge hle hyx
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hxy' : x = y := by simpa using congrArg r heq
        exact hxy'.le
      · have hxy' : x < y := by simpa using htie (r⁻¹ x) (r⁻¹ y) hlt (by simpa using hxy)
        exact hxy'.le

/-- Small linear-drift perturbation stability for ordinal patterns: for any `w : Fin L → ℝ`,
there exists `ε₀ > 0` such that for all `0 < δ ≤ ε₀`, the perturbed window
`i ↦ w i + δ * (i.val : ℝ)` is injective and has the exact same
`PaperLib.InformationTheory.ordinalPattern` as `w`. -/
theorem ordinalPattern_tieBreak_perturb {L : ℕ} (w : Fin L → ℝ) :
    ∃ ε₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ ε₀ →
      Function.Injective (fun i : Fin L ↦ w i + δ * (i.val : ℝ)) ∧
        PaperLib.InformationTheory.ordinalPattern (fun i : Fin L ↦ w i + δ * (i.val : ℝ)) =
          PaperLib.InformationTheory.ordinalPattern w := by
  classical
  let S : Finset (Fin L × Fin L) := Finset.univ.filter fun p : Fin L × Fin L ↦ w p.1 < w p.2
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hconst : ∀ i j : Fin L, w i = w j := fun i j ↦ by
      have hij : ¬ w i < w j := fun h ↦ by
        have hmem : (i, j) ∈ (∅ : Finset (Fin L × Fin L)) :=
          hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp at hmem
      have hji : ¬ w j < w i := fun h ↦ by
        have hmem : (j, i) ∈ (∅ : Finset (Fin L × Fin L)) :=
          hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp at hmem
      exact le_antisymm (not_lt.mp hji) (not_lt.mp hij)
    refine ⟨1, zero_lt_one, fun δ hδ_pos _ ↦ ?_⟩
    let w' : Fin L → ℝ := fun i ↦ w i + δ * (i.val : ℝ)
    have hsm : StrictMono w' := fun i j hij ↦ by
      have hval_lt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      have hmul_lt : δ * (i.val : ℝ) < δ * (j.val : ℝ) :=
        mul_lt_mul_of_pos_left hval_lt hδ_pos
      dsimp only [w']
      linarith [hconst i j]
    refine ⟨hsm.injective, ?_⟩
    have hw_mono : Monotone w := fun i j _ ↦ (hconst i j).le
    rw [PaperLib.InformationTheory.ordinalPattern_eq_one_iff_monotone.mpr hw_mono,
      PaperLib.InformationTheory.ordinalPattern_eq_one_iff_monotone.mpr hsm.monotone]
  · let D : Finset ℝ := S.image fun p : Fin L × Fin L ↦ w p.2 - w p.1
    have hD : D.Nonempty := hS.image _
    let m : ℝ := D.min' hD
    have hm_pos : 0 < m := by
      obtain ⟨p, hpS, hpm⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      have hp_lt : w p.1 < w p.2 := (Finset.mem_filter.mp hpS).2
      linarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      obtain ⟨⟨i₀, _⟩, _⟩ := hS
      exact Nat.cast_pos.mpr i₀.pos
    refine ⟨m / (2 * (L : ℝ)), by positivity, fun δ hδ_pos hδ_le ↦ ?_⟩
    let w' : Fin L → ℝ := fun i ↦ w i + δ * (i.val : ℝ)
    have hstrict : ∀ i j : Fin L, w i < w j → w' i < w' j := fun i j hij ↦ by
      have hij_mem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hm_le : m ≤ w j - w i := Finset.min'_le D _ (Finset.mem_image_of_mem _ hij_mem)
      have hi_lt : (i.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr i.isLt
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have hδ_mul : δ * (i.val : ℝ) ≤ m / 2 := by
        calc
          δ * (i.val : ℝ) ≤ (m / (2 * (L : ℝ))) * (L : ℝ) :=
            mul_le_mul hδ_le hi_lt.le (Nat.cast_nonneg _) (by positivity)
          _ = m / 2 := by field_simp [hL_pos.ne']
      have hj_mul : 0 ≤ δ * (j.val : ℝ) := mul_nonneg hδ_pos.le hj_nn
      dsimp only [w']
      linarith
    have hinj : Function.Injective w' := fun i j hij ↦ by
      rcases lt_trichotomy (w i) (w j) with hlt | heq | hgt
      · exact absurd hij (hstrict i j hlt).ne
      · have hmul : δ * (i.val : ℝ) = δ * (j.val : ℝ) := by
          dsimp only [w'] at hij
          linarith
        have hval : (i.val : ℝ) = (j.val : ℝ) := mul_left_cancel₀ hδ_pos.ne' hmul
        exact Fin.ext (Nat.cast_injective hval)
      · exact absurd hij.symm (hstrict j i hgt).ne
    refine ⟨hinj, ?_⟩
    symm
    refine (eq_ordinalPattern_iff_strictMono_of_injective hinj
      (PaperLib.InformationTheory.ordinalPattern w)).mpr fun a b hab ↦ ?_
    set r : Equiv.Perm (Fin L) := PaperLib.InformationTheory.ordinalPattern w
    have hle : w (r a) ≤ w (r b) :=
      PaperLib.InformationTheory.monotone_comp_ordinalPattern w hab.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hr_lt : r a < r b :=
        ((eq_ordinalPattern_iff_monotone_and_tieBreak w r).mp rfl).2 a b hab heq
      have hval_lt : ((r a).val : ℝ) < ((r b).val : ℝ) := Nat.cast_lt.mpr hr_lt
      have hmul_lt : δ * ((r a).val : ℝ) < δ * ((r b).val : ℝ) :=
        mul_lt_mul_of_pos_left hval_lt hδ_pos
      dsimp only [Function.comp_apply, w']
      linarith
    · exact hstrict (r a) (r b) hlt

end OrdinalSeries

/-! ### 2. Group-Valued Transcription Series and Window Hamming Distance -/

section TranscriptAndHamming

/-- Right transcription series `t ↦ b t * (a t)⁻¹` of two group-valued time series `a, b : ℕ → G`.
-/
def rightTranscriptSeries {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) : G :=
  b t * (a t)⁻¹

/-- Definitional unfolding of `TimeSeries.rightTranscriptSeries`. -/
theorem rightTranscriptSeries_def {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    rightTranscriptSeries a b t = b t * (a t)⁻¹ := by exact rfl

/-- Evaluation of `TimeSeries.rightTranscriptSeries` at time `t`. -/
@[simp]
theorem rightTranscriptSeries_apply {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    rightTranscriptSeries a b t = b t * (a t)⁻¹ := by exact rfl

/-- Left transcription series `t ↦ (a t)⁻¹ * b t` of two group-valued time series `a, b : ℕ → G`.
-/
def leftTranscriptSeries {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) : G :=
  (a t)⁻¹ * b t

/-- Definitional unfolding of `TimeSeries.leftTranscriptSeries`. -/
theorem leftTranscriptSeries_def {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    leftTranscriptSeries a b t = (a t)⁻¹ * b t := by exact rfl

/-- Evaluation of `TimeSeries.leftTranscriptSeries` at time `t`. -/
@[simp]
theorem leftTranscriptSeries_apply {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    leftTranscriptSeries a b t = (a t)⁻¹ * b t := by exact rfl

/-- Left transcription series equals `1` at time `t` if and only if `a t = b t`. -/
theorem leftTranscriptSeries_eq_one_iff {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    leftTranscriptSeries a b t = 1 ↔ a t = b t := by
  rw [leftTranscriptSeries_apply, inv_mul_eq_one]

/-- Right transcription series equals `1` at time `t` if and only if `a t = b t`. -/
theorem rightTranscriptSeries_eq_one_iff {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    rightTranscriptSeries a b t = 1 ↔ a t = b t := by
  rw [rightTranscriptSeries_apply, mul_inv_eq_one, eq_comm]

/-- Either transcription series equals `1` at time `t` if and only if `a t = b t`. -/
theorem transcriptSeries_eq_one_iff {G : Type*} [Group G] (a b : ℕ → G) (t : ℕ) :
    (leftTranscriptSeries a b t = 1 ↔ a t = b t) ∧
      (rightTranscriptSeries a b t = 1 ↔ a t = b t) :=
  ⟨leftTranscriptSeries_eq_one_iff a b t, rightTranscriptSeries_eq_one_iff a b t⟩

/-- On a commutative group `G`, right and left transcription series coincide pointwise. -/
theorem rightTranscriptSeries_eq_leftTranscriptSeries {G : Type*} [CommGroup G]
    (a b : ℕ → G) (t : ℕ) :
    rightTranscriptSeries a b t = leftTranscriptSeries a b t := by
  rw [rightTranscriptSeries_apply, leftTranscriptSeries_apply, mul_comm]

/-- Sliding-window Hamming distance between concurrent length-`W` windows of `a, b : ℕ → S`
starting at time `t`. -/
def windowHammingDist {S : Type*} [DecidableEq S] (a b : ℕ → S) (W t : ℕ) : ℕ :=
  hammingDist (slidingWindow a W t) (slidingWindow b W t)

/-- Definitional unfolding of `TimeSeries.windowHammingDist`. -/
theorem windowHammingDist_def {S : Type*} [DecidableEq S] (a b : ℕ → S) (W t : ℕ) :
    windowHammingDist a b W t = hammingDist (slidingWindow a W t) (slidingWindow b W t) := by
  exact rfl

/-- Explicit mismatch-count formula for `TimeSeries.windowHammingDist`. -/
theorem windowHammingDist_eq_card_filter {S : Type*} [DecidableEq S]
    (a b : ℕ → S) (W t : ℕ) :
    windowHammingDist a b W t =
      (Finset.univ.filter fun k : Fin W ↦ a (t + k.val) ≠ b (t + k.val)).card := by
  rw [windowHammingDist_def, hammingDist]
  simp only [slidingWindow_apply]

/-- Metric-space bridge between `Hamming (fun _ : Fin W ↦ S)` and `TimeSeries.windowHammingDist`.
-/
theorem dist_toHamming_slidingWindow {S : Type*} [DecidableEq S] (a b : ℕ → S) (W t : ℕ) :
    dist (Hamming.toHamming (slidingWindow a W t)) (Hamming.toHamming (slidingWindow b W t)) =
      (windowHammingDist a b W t : ℝ) := by exact rfl

/-- Self-distance vanishes for `TimeSeries.windowHammingDist`. -/
@[simp]
theorem windowHammingDist_self {S : Type*} [DecidableEq S] (a : ℕ → S) (W t : ℕ) :
    windowHammingDist a a W t = 0 :=
  hammingDist_self _

/-- `TimeSeries.windowHammingDist a b W t = 0` holds if and only if the concurrent length-`W`
windows at time `t` coincide. -/
@[simp]
theorem windowHammingDist_eq_zero_iff {S : Type*} [DecidableEq S] (a b : ℕ → S) (W t : ℕ) :
    windowHammingDist a b W t = 0 ↔ slidingWindow a W t = slidingWindow b W t :=
  hammingDist_eq_zero

/-- Symmetry of `TimeSeries.windowHammingDist`. -/
theorem windowHammingDist_comm {S : Type*} [DecidableEq S] (a b : ℕ → S) (W t : ℕ) :
    windowHammingDist a b W t = windowHammingDist b a W t :=
  hammingDist_comm _ _

/-- Triangle inequality for `TimeSeries.windowHammingDist`. -/
theorem windowHammingDist_triangle {S : Type*} [DecidableEq S] (a b c : ℕ → S) (W t : ℕ) :
    windowHammingDist a c W t ≤ windowHammingDist a b W t + windowHammingDist b c W t :=
  hammingDist_triangle _ _ _

/-- Window Hamming distance on length-`W` windows never exceeds `W`. -/
theorem windowHammingDist_le {S : Type*} [DecidableEq S] (a b : ℕ → S) (W t : ℕ) :
    windowHammingDist a b W t ≤ W := by
  simpa [windowHammingDist_def] using
    (hammingDist_le_card_fintype (x := slidingWindow a W t) (y := slidingWindow b W t))

/-- Pointwise left group-translation invariance of `TimeSeries.windowHammingDist`. -/
theorem windowHammingDist_mul_left {G : Type*} [Group G] [DecidableEq G]
    (c a b : ℕ → G) (W t : ℕ) :
    windowHammingDist (fun s ↦ c s * a s) (fun s ↦ c s * b s) W t =
      windowHammingDist a b W t := by
  simp only [windowHammingDist_def, slidingWindow_def]
  exact hammingDist_comp (fun k : Fin W ↦ (c (t + k.val) * ·)) fun _ ↦ mul_right_injective _

/-- Pointwise right group-translation invariance of `TimeSeries.windowHammingDist`. -/
theorem windowHammingDist_mul_right {G : Type*} [Group G] [DecidableEq G]
    (c a b : ℕ → G) (W t : ℕ) :
    windowHammingDist (fun s ↦ a s * c s) (fun s ↦ b s * c s) W t =
      windowHammingDist a b W t := by
  simp only [windowHammingDist_def, slidingWindow_def]
  exact hammingDist_comp (fun k : Fin W ↦ (· * c (t + k.val))) fun _ ↦ mul_left_injective _

/-- `TimeSeries.windowHammingDist` between `G`-valued windows equals the Hamming weight
(number of non-identity coordinates) of their left transcription window. -/
theorem windowHammingDist_eq_leftTranscript_ne_one {G : Type*} [Group G] [DecidableEq G]
    (a b : ℕ → G) (W t : ℕ) :
    windowHammingDist a b W t =
      hammingDist (slidingWindow (leftTranscriptSeries a b) W t) (fun _ ↦ 1) := by
  have h := windowHammingDist_mul_left (fun s ↦ (a s)⁻¹) a b W t
  have ha : slidingWindow (fun s ↦ (a s)⁻¹ * a s) W t = fun _ ↦ 1 := by ext k; simp
  have hb : (fun s ↦ (a s)⁻¹ * b s) = leftTranscriptSeries a b :=
    funext fun s ↦ (leftTranscriptSeries_apply a b s).symm
  rw [windowHammingDist_def, ha, hb, hammingDist_comm] at h
  exact h.symm

/-- `TimeSeries.windowHammingDist` between `G`-valued windows equals the Hamming weight
(number of non-identity coordinates) of their right transcription window. -/
theorem windowHammingDist_eq_rightTranscript_ne_one {G : Type*} [Group G] [DecidableEq G]
    (a b : ℕ → G) (W t : ℕ) :
    windowHammingDist a b W t =
      hammingDist (slidingWindow (rightTranscriptSeries a b) W t) (fun _ ↦ 1) := by
  have h := windowHammingDist_mul_right (fun s ↦ (a s)⁻¹) a b W t
  have ha : slidingWindow (fun s ↦ a s * (a s)⁻¹) W t = fun _ ↦ 1 := by ext k; simp
  have hb : (fun s ↦ b s * (a s)⁻¹) = rightTranscriptSeries a b :=
    funext fun s ↦ (rightTranscriptSeries_apply a b s).symm
  rw [windowHammingDist_def, ha, hb, hammingDist_comm] at h
  exact h.symm

/-- `TimeSeries.windowHammingDist` between `G`-valued windows equals the Hamming weight
(number of non-identity coordinates) of their left or right transcription window. -/
theorem windowHammingDist_eq_transcript_ne_one {G : Type*} [Group G] [DecidableEq G]
    (a b : ℕ → G) (W t : ℕ) :
    windowHammingDist a b W t =
        hammingDist (slidingWindow (leftTranscriptSeries a b) W t) (fun _ ↦ 1) ∧
      windowHammingDist a b W t =
        hammingDist (slidingWindow (rightTranscriptSeries a b) W t) (fun _ ↦ 1) :=
  ⟨windowHammingDist_eq_leftTranscript_ne_one a b W t,
    windowHammingDist_eq_rightTranscript_ne_one a b W t⟩

end TranscriptAndHamming

/-! ### 3. Concurrent `PiLp` Window Metrics, `p`-Norm Monotonicity, and Half-Down Rounding -/

section WindowLpAndRounding

/-- Length-`W` sliding window of `a : ℕ → X` at time `t` embedded in
`PiLp p (fun _ : Fin W ↦ X)`. -/
noncomputable def windowToLp {X : Type*} (p : ℝ≥0∞) (a : ℕ → X) (W t : ℕ) :
    PiLp p (fun _ : Fin W ↦ X) :=
  WithLp.toLp p (slidingWindow a W t)

/-- Definitional unfolding of `TimeSeries.windowToLp`. -/
theorem windowToLp_def {X : Type*} (p : ℝ≥0∞) (a : ℕ → X) (W t : ℕ) :
    windowToLp p a W t = WithLp.toLp p (slidingWindow a W t) := by exact rfl

/-- Coordinate evaluation of `TimeSeries.windowToLp`. -/
@[simp]
theorem windowToLp_apply {X : Type*} (p : ℝ≥0∞) (a : ℕ → X) (W t : ℕ) (k : Fin W) :
    windowToLp p a W t k = a (t + k.val) := by
  rw [windowToLp_def, PiLp.toLp_apply, slidingWindow_apply]

/-- Concurrent window `ℓ_p` distance `dist_p(a_t^W, b_t^W)` in `PiLp p (fun _ : Fin W ↦ X)`. -/
noncomputable def windowLpDist {X : Type*} [Dist X] (p : ℝ≥0∞) (a b : ℕ → X) (W t : ℕ) : ℝ :=
  dist (windowToLp p a W t) (windowToLp p b W t)

/-- Definitional unfolding of `TimeSeries.windowLpDist`. -/
theorem windowLpDist_def {X : Type*} [Dist X] (p : ℝ≥0∞) (a b : ℕ → X) (W t : ℕ) :
    windowLpDist p a b W t = dist (windowToLp p a W t) (windowToLp p b W t) := by exact rfl

/-- Self-distance vanishes for `TimeSeries.windowLpDist` when `1 ≤ p`. -/
@[simp]
theorem windowLpDist_self {X : Type*} [PseudoMetricSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : ℕ → X) (W t : ℕ) :
    windowLpDist p a a W t = 0 :=
  dist_self _

/-- Symmetry of `TimeSeries.windowLpDist` when `1 ≤ p`. -/
theorem windowLpDist_comm {X : Type*} [PseudoMetricSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ℕ → X) (W t : ℕ) :
    windowLpDist p a b W t = windowLpDist p b a W t :=
  dist_comm _ _

/-- Triangle inequality for `TimeSeries.windowLpDist` when `1 ≤ p`. -/
theorem windowLpDist_triangle {X : Type*} [PseudoMetricSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b c : ℕ → X) (W t : ℕ) :
    windowLpDist p a c W t ≤ windowLpDist p a b W t + windowLpDist p b c W t :=
  dist_triangle _ (windowToLp p b W t) _

/-- `MetricSpace` separation for `TimeSeries.windowLpDist` when `[MetricSpace X]` and `1 ≤ p`. -/
@[simp]
theorem windowLpDist_eq_zero_iff {X : Type*} [MetricSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ℕ → X) (W t : ℕ) :
    windowLpDist p a b W t = 0 ↔ slidingWindow a W t = slidingWindow b W t :=
  dist_eq_zero.trans (WithLp.toLp_injective p).eq_iff

/-- At window width `W = 1` and for every `p ≠ 0`, `TimeSeries.windowLpDist p a b 1 t` reduces
to the simultaneous-symbol distance `dist (a t) (b t)`. -/
theorem windowLpDist_one {X : Type*} [PseudoMetricSpace X] {p : ℝ≥0∞} (hp : p ≠ 0)
    (a b : ℕ → X) (t : ℕ) :
    windowLpDist p a b 1 t = dist (a t) (b t) := by
  rw [windowLpDist_def]
  rcases eq_or_ne p ⊤ with rfl | htop
  · rw [PiLp.dist_eq_iSup, ciSup_unique]
    simp
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [PiLp.dist_eq_sum hpr, Fin.sum_univ_one]
    simp only [windowToLp_apply, Fin.val_zero, add_zero]
    rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hpr.ne', Real.rpow_one]

/-- Manhattan (`p = 1`) window distance formula as the sum of coordinate distances. -/
theorem windowLpDist_L1 {X : Type*} [PseudoMetricSpace X] (a b : ℕ → X) (W t : ℕ) :
    windowLpDist 1 a b W t = ∑ k : Fin W, dist (a (t + k.val)) (b (t + k.val)) := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [windowLpDist_def, PiLp.dist_eq_sum h1]
  simp

/-- Natural-number cast formula for `TimeSeries.windowLpDist 1` when pairwise distances cast
`d : X → X → ℕ`. -/
theorem windowLpDist_L1_natCast {X : Type*} [PseudoMetricSpace X] {d : X → X → ℕ}
    (hd : ∀ x y : X, dist x y = (d x y : ℝ)) (a b : ℕ → X) (W t : ℕ) :
    windowLpDist 1 a b W t =
      ((∑ k : Fin W, d (a (t + k.val)) (b (t + k.val)) : ℕ) : ℝ) := by
  rw [windowLpDist_L1]
  simp [hd]

/-- Euclidean (`p = 2`) window distance formula as the square root of summed squared coordinate
distances. -/
theorem windowLpDist_L2 {X : Type*} [PseudoMetricSpace X] (a b : ℕ → X) (W t : ℕ) :
    windowLpDist 2 a b W t =
      Real.sqrt (∑ k : Fin W, dist (a (t + k.val)) (b (t + k.val)) ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hexp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [windowLpDist_def, PiLp.dist_eq_sum h2, Real.sqrt_eq_rpow, hexp]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp

/-- Chebyshev (`p = ⊤`) window distance formula on a nonempty window (`[NeZero W]`) as the
maximum coordinate distance. -/
theorem windowLpDist_top {X : Type*} [PseudoMetricSpace X]
    (a b : ℕ → X) (W t : ℕ) [NeZero W] :
    windowLpDist ⊤ a b W t =
      (Finset.univ.image fun k : Fin W ↦ dist (a (t + k.val)) (b (t + k.val))).max'
        (by simp) := by
  rw [windowLpDist_def, PiLp.dist_eq_iSup]
  simp only [windowToLp_apply]
  set f : Fin W → ℝ := fun k ↦ dist (a (t + k.val)) (b (t + k.val))
  refine le_antisymm
    (ciSup_le fun k ↦ Finset.le_max' _ (f k) (Finset.mem_image_of_mem f (Finset.mem_univ k))) ?_
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
  exact le_ciSup (Finite.bddAbove_range f) k

/-- Natural-number cast formula for `TimeSeries.windowLpDist ⊤` (`[NeZero W]`) when pairwise
distances cast `d : X → X → ℕ`. -/
theorem windowLpDist_top_natCast {X : Type*} [PseudoMetricSpace X] {d : X → X → ℕ}
    (hd : ∀ x y : X, dist x y = (d x y : ℝ)) (a b : ℕ → X) (W t : ℕ) [NeZero W] :
    windowLpDist ⊤ a b W t =
      (((Finset.univ.image fun k : Fin W ↦ d (a (t + k.val)) (b (t + k.val))).max'
        (by simp) : ℕ) : ℝ) := by
  rw [windowLpDist_top]
  let g : Fin W → ℕ := fun k ↦ d (a (t + k.val)) (b (t + k.val))
  let f : Fin W → ℝ := fun k ↦ dist (a (t + k.val)) (b (t + k.val))
  have hne : (Finset.univ.image g).Nonempty := by simp
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hd]
    exact Nat.cast_le.mpr (Finset.le_max' _ (g k) (Finset.mem_image_of_mem g (Finset.mem_univ k)))
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [← hk, ← hd]
    exact Finset.le_max' _ (f k) (Finset.mem_image_of_mem f (Finset.mem_univ k))

private theorem dist_piLp_nonneg_of_pos {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, PseudoMetricSpace (α i)] {p : ℝ≥0∞} (hp : 0 < p) (u v : ∀ i, α i) :
    0 ≤ dist (WithLp.toLp p u : PiLp p α) (WithLp.toLp p v) := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · rw [PiLp.dist_eq_iSup]
    exact Real.iSup_nonneg fun _ ↦ dist_nonneg
  · rw [PiLp.dist_eq_sum (ENNReal.toReal_pos hp.ne' htop)]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) _

private theorem dist_apply_le_piLp_of_pos {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, PseudoMetricSpace (α i)] {p : ℝ≥0∞} (hp : 0 < p) (u v : ∀ i, α i) (i : ι) :
    dist (u i) (v i) ≤ dist (WithLp.toLp p u : PiLp p α) (WithLp.toLp p v) := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · rw [PiLp.dist_eq_iSup]
    exact le_ciSup (Finite.bddAbove_range fun j ↦ dist (u j) (v j)) i
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    rw [PiLp.dist_eq_sum hpr]
    calc
      dist (u i) (v i) = (dist (u i) (v i) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hpr.ne', Real.rpow_one]
      _ ≤ (∑ j, dist (u j) (v j) ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _)
          (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) (Finset.mem_univ i))
          (by positivity)

/-- Finite-product `p`-norm antitonicity on pseudometric spaces: for `0 < p` and `p ≤ q`, the
`PiLp q` distance never exceeds the `PiLp p` distance. -/
theorem dist_piLp_le_of_le {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, PseudoMetricSpace (α i)] {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (u v : ∀ i, α i) :
    dist (WithLp.toLp q u : PiLp q α) (WithLp.toLp q v) ≤
      dist (WithLp.toLp p u : PiLp p α) (WithLp.toLp p v) := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rw [PiLp.dist_eq_iSup]
    rcases isEmpty_or_nonempty ι with _ | _
    · simp [dist_piLp_nonneg_of_pos hp u v]
    · exact ciSup_le fun i ↦ dist_apply_le_piLp_of_pos hp u v i
  · have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (hp.trans_le hpq).ne' hq_top
    have hpqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    set S := dist (WithLp.toLp p u : PiLp p α) (WithLp.toLp p v)
    have hS_nn : 0 ≤ S := dist_piLp_nonneg_of_pos hp u v
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hd0 : ∀ i : ι, dist (u i) (v i) = 0 := fun i ↦
        le_antisymm ((dist_apply_le_piLp_of_pos hp u v i).trans hS0.symm.le) dist_nonneg
      rw [PiLp.dist_eq_sum hqr, ← hS0]
      simp [hd0, Real.zero_rpow hqr.ne', Real.zero_rpow (inv_pos.mpr hqr).ne']
    · have hS_pow : ∑ i : ι, dist (u i) (v i) ^ p.toReal = S ^ p.toReal := by
        have hsum_nn : 0 ≤ ∑ i : ι, dist (u i) (v i) ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _
        dsimp only [S]
        rw [PiLp.dist_eq_sum hpr, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hpr.ne',
          Real.rpow_one]
      have hterm : ∀ i : ι, dist (u i) (v i) ^ q.toReal ≤
          dist (u i) (v i) ^ p.toReal * S ^ (q.toReal - p.toReal) := fun i ↦ by
        rcases eq_or_lt_of_le (dist_nonneg (x := u i) (y := v i)) with hdi0 | hdi_pos
        · rw [← hdi0, Real.zero_rpow hqr.ne', Real.zero_rpow hpr.ne', zero_mul]
        · have hle := Real.rpow_le_rpow hdi_pos.le (dist_apply_le_piLp_of_pos hp u v i)
            (sub_nonneg.mpr hpqr)
          calc
            dist (u i) (v i) ^ q.toReal =
                dist (u i) (v i) ^ p.toReal * dist (u i) (v i) ^ (q.toReal - p.toReal) := by
              rw [← Real.rpow_add hdi_pos, add_sub_cancel]
            _ ≤ dist (u i) (v i) ^ p.toReal * S ^ (q.toReal - p.toReal) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hdi_pos.le _)
      have hsum_le : ∑ i : ι, dist (u i) (v i) ^ q.toReal ≤ S ^ q.toReal :=
        ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.sum_mul _ _ _).symm).trans_eq
          (by rw [hS_pow, ← Real.rpow_add hS_pos, add_sub_cancel])
      rw [PiLp.dist_eq_sum hqr]
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
        hsum_le (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hqr.ne', Real.rpow_one])

/-- Window `ℓ_p` distance is antitone in `p` for `0 < p ≤ q`. -/
theorem windowLpDist_le_of_le {X : Type*} [PseudoMetricSpace X] {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p ≤ q) (a b : ℕ → X) (W t : ℕ) :
    windowLpDist q a b W t ≤ windowLpDist p a b W t :=
  dist_piLp_le_of_le hp hpq (slidingWindow a W t) (slidingWindow b W t)

/-- Ordering `dist_∞ ≤ dist_2 ≤ dist_1` between Chebyshev, Euclidean, and Manhattan window
distances. -/
theorem windowLpDist_top_le_two_le_one {X : Type*} [PseudoMetricSpace X]
    (a b : ℕ → X) (W t : ℕ) :
    windowLpDist ⊤ a b W t ≤ windowLpDist 2 a b W t ∧
      windowLpDist 2 a b W t ≤ windowLpDist 1 a b W t :=
  ⟨windowLpDist_le_of_le (by norm_num) le_top a b W t,
    windowLpDist_le_of_le zero_lt_one (by norm_num) a b W t⟩

/-- Half-down integer rounding map `x ↦ ⌈x - 1 / 2⌉` assigning `n` to the half-open interval
`(n - 1 / 2, n + 1 / 2]`. -/
noncomputable def roundHalfDown (x : ℝ) : ℤ := ⌈x - 1 / 2⌉

/-- Definitional unfolding of `TimeSeries.roundHalfDown`. -/
theorem roundHalfDown_def (x : ℝ) : roundHalfDown x = ⌈x - 1 / 2⌉ := by exact rfl

/-- Unique interval characterization: `n = roundHalfDown x ↔ x ∈ (n - 1 / 2, n + 1 / 2]`. -/
theorem eq_roundHalfDown_iff (n : ℤ) (x : ℝ) :
    n = roundHalfDown x ↔ x ∈ Set.Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
  rw [roundHalfDown_def, eq_comm, Int.ceil_eq_iff, Set.mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every real `x` belongs to `(roundHalfDown x - 1 / 2, roundHalfDown x + 1 / 2]`. -/
theorem roundHalfDown_mem_Ioc (x : ℝ) :
    x ∈ Set.Ioc ((roundHalfDown x : ℝ) - 1 / 2) ((roundHalfDown x : ℝ) + 1 / 2) :=
  (eq_roundHalfDown_iff (roundHalfDown x) x).mp rfl

/-- `TimeSeries.roundHalfDown` fixes every integer cast `(n : ℝ)`. -/
@[simp]
theorem roundHalfDown_intCast (n : ℤ) : roundHalfDown (n : ℝ) = n :=
  ((eq_roundHalfDown_iff n (n : ℝ)).mpr ⟨by linarith, by linarith⟩).symm

/-- `TimeSeries.roundHalfDown` preserves non-negativity (`0 ≤ x → 0 ≤ roundHalfDown x`). -/
theorem roundHalfDown_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ roundHalfDown x := by
  have hx' := roundHalfDown_mem_Ioc x
  have hgt : (-1 : ℝ) < (roundHalfDown x : ℝ) := by linarith [hx'.2]
  exact Int.lt_iff_add_one_le.mp (by exact_mod_cast hgt : (-1 : ℤ) < roundHalfDown x)

end WindowLpAndRounding

end TimeSeries
