module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colored Stochastic Six-Vertex Model

This module develops the colored (higher-rank) stochastic six-vertex model on lattice domains and
finite rectangles, including arrow-conserving vertex configurations, spectral-parameter $R_z$
weights, rectangular height functions, columnwise arrow conservation, and the finite-volume
stochastic six-vertex probability mass function and probability measure.

## Main Definitions

- `ProbabilityTheory.SixVertexArrowConfig`: local arrow configuration `(a, b, c, d)` at a vertex
  with arrow-conservation predicate `ConservesArrows`.
- `ProbabilityTheory.sixVertexRWeight`: colored stochastic six-vertex $R_z$ vertex weights over an
  arbitrary field.
- `ProbabilityTheory.ColoredSixVertexEnsemble`: arrow-conserving colored six-vertex ensemble on an
  arbitrary domain `D : Set (ℤ × ℤ)`.
- `ProbabilityTheory.RectSixVertexEnsemble`: colored six-vertex ensemble on a finite rectangle
  `Fin M × Fin N`, with entrance/exit data and rectangular height functions (`horizEdgeColor`,
  `heightRightColor`, `heightRightGe`, `totalWestGe`, `heightLeftGe`, `boundaryHeightProfile`).
- `ProbabilityTheory.rectEnsembleWeight`: product of spectral-parameter $R_z$ weights over a
  rectangle.
- `ProbabilityTheory.sixVertexRectPMF` and `ProbabilityTheory.sixVertexRectMeasure`: genuine
  finite-volume probability mass function and probability measure on ensembles with fixed entrance
  data.

## Main Results

- `ProbabilityTheory.SixVertexArrowConfig.conservesArrows_iff_multiset`: equivalence between local
  arrow conservation and multiset conservation `{a, b} = {c, d}`.
- `ProbabilityTheory.sixVertexRWeight_sum_pair`, `ProbabilityTheory.sum_sixVertexRWeight_eq_one`,
  and `ProbabilityTheory.tsum_sixVertexRWeight_eq_one`: stochasticity of the $R_z$ weights.
- `ProbabilityTheory.sixVertexRWeight_nonneg`, `ProbabilityTheory.sixVertexRWeight_le_one`,
  `ProbabilityTheory.sixVertexRWeight_zero_q`, and `ProbabilityTheory.sixVertexRWeight_b1_b2`:
  real nonnegativity, upper bound, $q = 0$ specialization, and $(b_1, b_2)$ parameterization.
- `ProbabilityTheory.RectSixVertexEnsemble.column_arrow_conservation`: columnwise conservation of
  colored height functions under west-boundary entrance data.
- `ProbabilityTheory.sum_rectEnsembleWeight_eq_one`: total weight equals `1` over all ensembles
  with fixed entrance data.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators
open MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Arrow Configurations -/

/-- Local arrow configuration at a vertex of the colored six-vertex model:
`a` is the vertical incoming color (from below), `b` is the horizontal incoming color (from the
left), `c` is the vertical outgoing color (to above), and `d` is the horizontal outgoing color
(to the right). Color `0` represents an empty edge. -/
@[ext]
structure SixVertexArrowConfig where
  /-- Vertical incoming arrow color (bottom edge). -/
  a : ℕ
  /-- Horizontal incoming arrow color (left edge). -/
  b : ℕ
  /-- Vertical outgoing arrow color (top edge). -/
  c : ℕ
  /-- Horizontal outgoing arrow color (right edge). -/
  d : ℕ
  deriving DecidableEq

/-- A local vertex configuration conserves arrows if the outgoing pair `(c, d)` is either `(a, b)`
(arrows travel straight through) or `(b, a)` (arrows swap directions). -/
def SixVertexArrowConfig.ConservesArrows (cfg : SixVertexArrowConfig) : Prop :=
  (cfg.c = cfg.a ∧ cfg.d = cfg.b) ∨ (cfg.c = cfg.b ∧ cfg.d = cfg.a)

/-- Unfolding lemma for `SixVertexArrowConfig.ConservesArrows`. -/
theorem SixVertexArrowConfig.conservesArrows_def (cfg : SixVertexArrowConfig) :
    cfg.ConservesArrows = ((cfg.c = cfg.a ∧ cfg.d = cfg.b) ∨ (cfg.c = cfg.b ∧ cfg.d = cfg.a)) := by
  rfl

/-- Characterization of `SixVertexArrowConfig.ConservesArrows`. -/
theorem SixVertexArrowConfig.conservesArrows_iff (cfg : SixVertexArrowConfig) :
    cfg.ConservesArrows ↔ (cfg.c = cfg.a ∧ cfg.d = cfg.b) ∨ (cfg.c = cfg.b ∧ cfg.d = cfg.a) :=
  Iff.rfl

instance SixVertexArrowConfig.instDecidableConservesArrows (cfg : SixVertexArrowConfig) :
    Decidable cfg.ConservesArrows :=
  decidable_of_iff _ cfg.conservesArrows_iff.symm

/-- Arrow conservation at a vertex is equivalent to equality of incoming and outgoing color
multisets `{a, b} = {c, d}`. -/
theorem SixVertexArrowConfig.conservesArrows_iff_multiset (cfg : SixVertexArrowConfig) :
    cfg.ConservesArrows ↔ ({cfg.a, cfg.b} : Multiset ℕ) = {cfg.c, cfg.d} := by
  rw [conservesArrows_iff]
  constructor
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · rw [hc, hd]
    · rw [hc, hd, Multiset.pair_comm]
  · intro h
    have hmem : cfg.c ∈ ({cfg.a, cfg.b} : Multiset ℕ) := by
      rw [h]
      exact Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with hca | hcb
    · left
      refine ⟨hca, ?_⟩
      have h' : ({cfg.a, cfg.b} : Multiset ℕ) = {cfg.a, cfg.d} := hca ▸ h
      have hsub := congrArg (fun m ↦ m.erase cfg.a) h'
      simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.singleton_inj] at hsub
      exact hsub.symm
    · right
      refine ⟨hcb, ?_⟩
      have h' : ({cfg.b, cfg.a} : Multiset ℕ) = {cfg.b, cfg.d} := by
        rw [Multiset.pair_comm, h, hcb]
      have hsub := congrArg (fun m ↦ m.erase cfg.b) h'
      simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.singleton_inj] at hsub
      exact hsub.symm

/-- If a vertex configuration conserves arrows, its outgoing vertical color equals one of the
incoming colors. -/
theorem SixVertexArrowConfig.ConservesArrows.c_eq_or {cfg : SixVertexArrowConfig}
    (h : cfg.ConservesArrows) : cfg.c = cfg.a ∨ cfg.c = cfg.b := by
  rw [conservesArrows_iff] at h
  rcases h with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact Or.inl hc
  · exact Or.inr hc

/-- If a vertex configuration conserves arrows, its outgoing horizontal color equals one of the
incoming colors. -/
theorem SixVertexArrowConfig.ConservesArrows.d_eq_or {cfg : SixVertexArrowConfig}
    (h : cfg.ConservesArrows) : cfg.d = cfg.a ∨ cfg.d = cfg.b := by
  rw [conservesArrows_iff] at h
  rcases h with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact Or.inr hd
  · exact Or.inl hd

/-- Under arrow conservation, the number of incoming arrows of color at least `k` equals the number
of outgoing arrows of color at least `k`. -/
theorem SixVertexArrowConfig.ConservesArrows.count_ge {cfg : SixVertexArrowConfig}
    (h : cfg.ConservesArrows) (k : ℕ) :
    (if k ≤ cfg.a then (1 : ℕ) else 0) + (if k ≤ cfg.b then 1 else 0) =
      (if k ≤ cfg.c then 1 else 0) + (if k ≤ cfg.d then 1 else 0) := by
  rw [conservesArrows_iff] at h
  rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · simp [hc, hd]
  · simp [hc, hd, Nat.add_comm]

/-! ### 2. Colored Six-Vertex $R_z$ Weights -/

/-- Colored stochastic six-vertex $R_z$ vertex weight with quantum parameter `q` and spectral
parameter `z`, for incoming colors `(a, b)` and outgoing colors `(c, d)`. -/
def sixVertexRWeight {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) (a b c d : ℕ) : 𝕜 :=
  if a = b then
    if c = a ∧ d = a then 1 else 0
  else if b < a then
    if c = a ∧ d = b then q * (1 - z) / (1 - q * z)
    else if c = b ∧ d = a then (1 - q) / (1 - q * z)
    else 0
  else
    if c = a ∧ d = b then (1 - z) / (1 - q * z)
    else if c = b ∧ d = a then z * (1 - q) / (1 - q * z)
    else 0

/-- Unfolding lemma for `sixVertexRWeight`. -/
theorem sixVertexRWeight_def {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) (a b c d : ℕ) :
    sixVertexRWeight q z a b c d =
      if a = b then
        if c = a ∧ d = a then 1 else 0
      else if b < a then
        if c = a ∧ d = b then q * (1 - z) / (1 - q * z)
        else if c = b ∧ d = a then (1 - q) / (1 - q * z)
        else 0
      else
        if c = a ∧ d = b then (1 - z) / (1 - q * z)
        else if c = b ∧ d = a then z * (1 - q) / (1 - q * z)
        else 0 := by
  rfl

/-- Diagonal vertex weight: when all four edges share the same color `a`, the weight is `1`. -/
@[simp]
theorem sixVertexRWeight_diag {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) (a : ℕ) :
    sixVertexRWeight q z a a a a = 1 := by
  simp [sixVertexRWeight_def]

/-- Straight-through weight when `b < a`. -/
@[simp]
theorem sixVertexRWeight_gt_straight {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) {a b : ℕ} (h : b < a) :
    sixVertexRWeight q z a b a b = q * (1 - z) / (1 - q * z) := by
  simp [sixVertexRWeight_def, ne_of_gt h, h]

/-- Turning weight when `b < a`. -/
@[simp]
theorem sixVertexRWeight_gt_turn {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) {a b : ℕ} (h : b < a) :
    sixVertexRWeight q z a b b a = (1 - q) / (1 - q * z) := by
  simp [sixVertexRWeight_def, ne_of_gt h, h, ne_of_lt h]

/-- Straight-through weight when `a < b`. -/
@[simp]
theorem sixVertexRWeight_lt_straight {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) {a b : ℕ} (h : a < b) :
    sixVertexRWeight q z a b a b = (1 - z) / (1 - q * z) := by
  simp [sixVertexRWeight_def, ne_of_lt h, not_lt_of_gt h]

/-- Turning weight when `a < b`. -/
@[simp]
theorem sixVertexRWeight_lt_turn {𝕜 : Type*} [Field 𝕜] (q z : 𝕜) {a b : ℕ} (h : a < b) :
    sixVertexRWeight q z a b b a = z * (1 - q) / (1 - q * z) := by
  simp [sixVertexRWeight_def, ne_of_lt h, not_lt_of_gt h, ne_of_gt h]

/-- Any vertex configuration violating arrow conservation has weight `0`. -/
theorem sixVertexRWeight_eq_zero_of_not_conservesArrows {𝕜 : Type*} [Field 𝕜] (q z : 𝕜)
    {a b c d : ℕ} (h : ¬ (SixVertexArrowConfig.mk a b c d).ConservesArrows) :
    sixVertexRWeight q z a b c d = 0 := by
  rw [SixVertexArrowConfig.conservesArrows_iff] at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [sixVertexRWeight_def]
  split_ifs with hab hca _ h1' h2' h3' h4'
  · subst hab; exact absurd hca.2 (h1 hca.1)
  · rfl
  · exact absurd h1'.2 (h1 h1'.1)
  · exact absurd h2'.2 (h2 h2'.1)
  · rfl
  · exact absurd h3'.2 (h1 h3'.1)
  · exact absurd h4'.2 (h2 h4'.1)
  · rfl

/-- Pairwise stochasticity: for any incoming colors `(a, b)`, the sum of the nonzero outgoing
weights equals `1` whenever `1 - q * z ≠ 0`. -/
theorem sixVertexRWeight_sum_pair {𝕜 : Type*} [Field 𝕜] {q z : 𝕜} (hqz : 1 - q * z ≠ 0)
    (a b : ℕ) :
    (if a = b then sixVertexRWeight q z a a a a
      else sixVertexRWeight q z a b a b + sixVertexRWeight q z a b b a) = 1 := by
  split_ifs with hab
  · simp
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [sixVertexRWeight_lt_straight q z hlt, sixVertexRWeight_lt_turn q z hlt,
        ← add_div, div_eq_one_iff_eq hqz]
      ring
    · rw [sixVertexRWeight_gt_straight q z hgt, sixVertexRWeight_gt_turn q z hgt,
        ← add_div, div_eq_one_iff_eq hqz]
      ring

/-- Finite-set stochasticity: summing `sixVertexRWeight q z a b c d` over all `c, d ∈ S` gives `1`
whenever `a, b ∈ S` and `1 - q * z ≠ 0`. -/
theorem sum_sixVertexRWeight_eq_one {𝕜 : Type*} [Field 𝕜] {q z : 𝕜} (hqz : 1 - q * z ≠ 0)
    {a b : ℕ} {S : Finset ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    ∑ c ∈ S, ∑ d ∈ S, sixVertexRWeight q z a b c d = 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · exact sixVertexRWeight_diag q z a
      · intro d _ hda
        exact sixVertexRWeight_eq_zero_of_not_conservesArrows q z
          (by simp [SixVertexArrowConfig.conservesArrows_iff, hda])
      · intro h; exact absurd ha h
    · intro c _ hca
      exact Finset.sum_eq_zero fun d _ ↦
        sixVertexRWeight_eq_zero_of_not_conservesArrows q z
          (by simp [SixVertexArrowConfig.conservesArrows_iff, hca])
    · intro h; exact absurd ha h
  · have hsum : ∑ c ∈ S, ∑ d ∈ S, sixVertexRWeight q z a b c d =
        ∑ c ∈ ({a, b} : Finset ℕ), ∑ d ∈ S, sixVertexRWeight q z a b c d := by
      symm
      have hsub : ({a, b} : Finset ℕ) ⊆ S := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      refine Finset.sum_subset hsub fun c _ hcab ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
      exact Finset.sum_eq_zero fun d _ ↦
        sixVertexRWeight_eq_zero_of_not_conservesArrows q z
          (by simp [SixVertexArrowConfig.conservesArrows_iff, hcab.1, hcab.2])
    rw [hsum, Finset.sum_pair hab]
    have h1 : ∑ d ∈ S, sixVertexRWeight q z a b a d = sixVertexRWeight q z a b a b := by
      rw [Finset.sum_eq_single b]
      · intro d _ hdb
        exact sixVertexRWeight_eq_zero_of_not_conservesArrows q z
          (by simp [SixVertexArrowConfig.conservesArrows_iff, hdb, hab])
      · intro h; exact absurd hb h
    have h2 : ∑ d ∈ S, sixVertexRWeight q z a b b d = sixVertexRWeight q z a b b a := by
      rw [Finset.sum_eq_single a]
      · intro d _ hda
        exact sixVertexRWeight_eq_zero_of_not_conservesArrows q z
          (by simp [SixVertexArrowConfig.conservesArrows_iff, hda, Ne.symm hab])
      · intro h; exact absurd ha h
    rw [h1, h2]
    simpa [hab] using sixVertexRWeight_sum_pair hqz a b

/-- Infinite-sum stochasticity over `ℕ × ℕ`: the sum of `sixVertexRWeight q z a b p.1 p.2` over
all pairs `p : ℕ × ℕ` equals `1` whenever `1 - q * z ≠ 0`. -/
theorem tsum_sixVertexRWeight_eq_one {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] {q z : 𝕜}
    (hqz : 1 - q * z ≠ 0) (a b : ℕ) :
    ∑' p : ℕ × ℕ, sixVertexRWeight q z a b p.1 p.2 = 1 := by
  let S : Finset (ℕ × ℕ) := {(a, b), (b, a)}
  rw [tsum_eq_sum (s := S)]
  · by_cases hab : a = b
    · subst hab; simp [S]
    · have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
      simpa [S, Finset.sum_pair hne, hab] using sixVertexRWeight_sum_pair hqz a b
  · intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    refine sixVertexRWeight_eq_zero_of_not_conservesArrows q z ?_
    rw [SixVertexArrowConfig.conservesArrows_iff]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hp.1 (Prod.ext h1 h2)
    · exact hp.2 (Prod.ext h1 h2)

/-- Nonnegativity of real $R_z$ weights for `q, z ∈ [0, 1]` with `q * z ≠ 1`. -/
theorem sixVertexRWeight_nonneg {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hqz : q * z ≠ 1) (a b c d : ℕ) :
    0 ≤ sixVertexRWeight q z a b c d := by
  have hden : 0 < 1 - q * z := sub_pos.mpr (lt_of_le_of_ne (by nlinarith) hqz)
  have h1q : 0 ≤ 1 - q := by linarith
  have h1z : 0 ≤ 1 - z := by linarith
  rw [sixVertexRWeight_def]
  split_ifs <;> positivity

/-- Upper bound `≤ 1` for real $R_z$ weights when `q, z ∈ [0, 1]` with `q * z ≠ 1`. -/
theorem sixVertexRWeight_le_one {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hqz : q * z ≠ 1) (a b c d : ℕ) :
    sixVertexRWeight q z a b c d ≤ 1 := by
  have hden : 0 < 1 - q * z := sub_pos.mpr (lt_of_le_of_ne (by nlinarith) hqz)
  rw [sixVertexRWeight_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact (div_le_one hden).mpr (by nlinarith)
  · exact (div_le_one hden).mpr (by nlinarith)
  · exact zero_le_one
  · exact (div_le_one hden).mpr (by nlinarith)
  · exact (div_le_one hden).mpr (by nlinarith)
  · exact zero_le_one

/-- Specialization of the colored $R_z$ weights at `q = 0`: when `b < a` arrows turn with weight
`1`, and when `a < b` arrows go straight with weight `1 - z` and turn with weight `z`. -/
theorem sixVertexRWeight_zero_q {𝕜 : Type*} [Field 𝕜] (z : 𝕜) (a b c d : ℕ) :
    sixVertexRWeight (0 : 𝕜) z a b c d =
      if a = b then
        if c = a ∧ d = a then 1 else 0
      else if b < a then
        if c = b ∧ d = a then 1 else 0
      else
        if c = a ∧ d = b then 1 - z
        else if c = b ∧ d = a then z
        else 0 := by
  rw [sixVertexRWeight_def]
  split_ifs <;> simp_all

/-- Parameterization of the colored $R_z$ weights in terms of `(b₁, b₂)`: setting `q = b₁ / b₂`
and `z = (1 - b₂) / (1 - b₁)` yields weights `1, b₁, 1 - b₁, b₂, 1 - b₂` whenever `b₂ ≠ 0`,
`b₁ ≠ 1`, and `b₁ ≠ b₂`. -/
theorem sixVertexRWeight_b1_b2 {𝕜 : Type*} [Field 𝕜] {b₁ b₂ : 𝕜}
    (hb₂ : b₂ ≠ 0) (hb₁ : b₁ ≠ 1) (hb : b₁ ≠ b₂) (a b c d : ℕ) :
    sixVertexRWeight (b₁ / b₂) ((1 - b₂) / (1 - b₁)) a b c d =
      if a = b then
        if c = a ∧ d = a then 1 else 0
      else if b < a then
        if c = a ∧ d = b then b₁
        else if c = b ∧ d = a then 1 - b₁
        else 0
      else
        if c = a ∧ d = b then b₂
        else if c = b ∧ d = a then 1 - b₂
        else 0 := by
  have h1b₁ : (1 : 𝕜) - b₁ ≠ 0 := sub_ne_zero.mpr hb₁.symm
  have hb₂b₁ : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
  have hden : 1 - (b₁ / b₂) * ((1 - b₂) / (1 - b₁)) = (b₂ - b₁) / (b₂ * (1 - b₁)) := by
    field_simp [hb₂, h1b₁]
    ring
  rw [sixVertexRWeight_def]
  split_ifs
  · rfl
  · rfl
  · rw [hden]; field_simp [hb₂, h1b₁, hb₂b₁]; ring
  · rw [hden]; field_simp [hb₂, h1b₁, hb₂b₁]
  · rfl
  · rw [hden]; field_simp [hb₂, h1b₁, hb₂b₁]; ring
  · rw [hden]; field_simp [hb₂, h1b₁, hb₂b₁]
  · rfl

/-! ### 3. Colored Six-Vertex Ensembles on Arbitrary Domains and Rectangles -/

/-- A colored six-vertex arrow ensemble on an arbitrary lattice domain `D ⊆ ℤ × ℤ`, consisting of
arrow-conserving local configurations that match along every adjacent horizontal and vertical pair
of vertices in `D`. -/
@[ext]
structure ColoredSixVertexEnsemble (D : Set (ℤ × ℤ)) where
  /-- Local arrow configuration at each lattice site in `D`. -/
  cfg : D → SixVertexArrowConfig
  /-- Every site in `D` satisfies local arrow conservation. -/
  conserves : ∀ v : D, (cfg v).ConservesArrows
  /-- Horizontal edge compatibility between `(i, j)` and `(i + 1, j)`. -/
  horiz_consistent : ∀ (i j : ℤ) (h1 : (i, j) ∈ D) (h2 : (i + 1, j) ∈ D),
    (cfg ⟨(i, j), h1⟩).d = (cfg ⟨(i + 1, j), h2⟩).b
  /-- Vertical edge compatibility between `(i, j)` and `(i, j + 1)`. -/
  vert_consistent : ∀ (i j : ℤ) (h1 : (i, j) ∈ D) (h2 : (i, j + 1) ∈ D),
    (cfg ⟨(i, j), h1⟩).c = (cfg ⟨(i, j + 1), h2⟩).a

/-- A colored six-vertex arrow ensemble on a finite rectangle `Fin M × Fin N`, representing
`⟦1, M⟧ × ⟦1, N⟧` in 0-based coordinates. -/
@[ext]
structure RectSixVertexEnsemble (M N : ℕ) where
  /-- Local arrow configuration at each site `(i, j) ∈ Fin M × Fin N`. -/
  cfg : Fin M → Fin N → SixVertexArrowConfig
  /-- Every site satisfies local arrow conservation. -/
  conserves : ∀ (i : Fin M) (j : Fin N), (cfg i j).ConservesArrows
  /-- Horizontal edge compatibility between columns `i` and `i + 1`. -/
  horiz_consistent : ∀ (i : ℕ) (hi : i + 1 < M) (j : Fin N),
    (cfg ⟨i, by omega⟩ j).d = (cfg ⟨i + 1, hi⟩ j).b
  /-- Vertical edge compatibility between rows `j` and `j + 1`. -/
  vert_consistent : ∀ (i : Fin M) (j : ℕ) (hj : j + 1 < N),
    (cfg i ⟨j, by omega⟩).c = (cfg i ⟨j + 1, hj⟩).a

instance RectSixVertexEnsemble.instDecidableEq {M N : ℕ} :
    DecidableEq (RectSixVertexEnsemble M N) := fun E₁ E₂ ↦
  decidable_of_iff (E₁.cfg = E₂.cfg)
    ⟨fun h ↦ RectSixVertexEnsemble.ext h, fun h ↦ congrArg RectSixVertexEnsemble.cfg h⟩

instance RectSixVertexEnsemble.instMeasurableSpace {M N : ℕ} :
    MeasurableSpace (RectSixVertexEnsemble M N) := ⊤

instance RectSixVertexEnsemble.instDiscreteMeasurableSpace {M N : ℕ} :
    DiscreteMeasurableSpace (RectSixVertexEnsemble M N) := ⟨fun _ ↦ trivial⟩

/-- A rectangular ensemble has entrance data `(σ, τ)` if arrows of color `σ j` enter from the
west along row `j` and arrows of color `τ i` enter from the south along column `i`. -/
def RectSixVertexEnsemble.HasRectEntranceData {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (σ : Fin N → ℕ) (τ : Fin M → ℕ) : Prop :=
  (∀ (hM : 0 < M) (j : Fin N), (E.cfg ⟨0, hM⟩ j).b = σ j) ∧
    (∀ (hN : 0 < N) (i : Fin M), (E.cfg i ⟨0, hN⟩).a = τ i)

/-- Unfolding lemma for `RectSixVertexEnsemble.HasRectEntranceData`. -/
theorem RectSixVertexEnsemble.hasRectEntranceData_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (σ : Fin N → ℕ) (τ : Fin M → ℕ) :
    E.HasRectEntranceData σ τ =
      ((∀ (hM : 0 < M) (j : Fin N), (E.cfg ⟨0, hM⟩ j).b = σ j) ∧
        (∀ (hN : 0 < N) (i : Fin M), (E.cfg i ⟨0, hN⟩).a = τ i)) := by
  rfl

/-- Characterization of `RectSixVertexEnsemble.HasRectEntranceData`. -/
theorem RectSixVertexEnsemble.hasRectEntranceData_iff {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (σ : Fin N → ℕ) (τ : Fin M → ℕ) :
    E.HasRectEntranceData σ τ ↔
      (∀ (hM : 0 < M) (j : Fin N), (E.cfg ⟨0, hM⟩ j).b = σ j) ∧
        (∀ (hN : 0 < N) (i : Fin M), (E.cfg i ⟨0, hN⟩).a = τ i) :=
  Iff.rfl

/-- A rectangular ensemble has west entrance data `σ` if arrows of color `σ j` enter from the west
and no arrows (color `0`) enter from the south. -/
def RectSixVertexEnsemble.HasWestEntranceData {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (σ : Fin N → ℕ) : Prop :=
  E.HasRectEntranceData σ (fun _ ↦ 0)

/-- Unfolding lemma for `RectSixVertexEnsemble.HasWestEntranceData`. -/
theorem RectSixVertexEnsemble.hasWestEntranceData_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (σ : Fin N → ℕ) :
    E.HasWestEntranceData σ = E.HasRectEntranceData σ (fun _ ↦ 0) := by
  rfl

/-- Characterization of `RectSixVertexEnsemble.HasWestEntranceData`. -/
theorem RectSixVertexEnsemble.hasWestEntranceData_iff {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (σ : Fin N → ℕ) :
    E.HasWestEntranceData σ ↔ E.HasRectEntranceData σ (fun _ ↦ 0) :=
  Iff.rfl

/-- Arrow color exiting the top boundary at column `i` (totalized to `0` when `N = 0`). -/
def RectSixVertexEnsemble.topExit {M N : ℕ} (E : RectSixVertexEnsemble M N) (i : Fin M) : ℕ :=
  if hN : 0 < N then (E.cfg i ⟨N - 1, by omega⟩).c else 0

/-- Unfolding lemma for `RectSixVertexEnsemble.topExit`. -/
theorem RectSixVertexEnsemble.topExit_def {M N : ℕ} (E : RectSixVertexEnsemble M N) (i : Fin M) :
    E.topExit i = if hN : 0 < N then (E.cfg i ⟨N - 1, by omega⟩).c else 0 := by
  rfl

/-- Top exit color when `0 < N`. -/
@[simp]
theorem RectSixVertexEnsemble.topExit_of_pos {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (hN : 0 < N) (i : Fin M) :
    E.topExit i = (E.cfg i ⟨N - 1, by omega⟩).c := by
  simp [topExit_def, hN]

/-- Arrow color exiting the right boundary at row `j` (totalized to `0` when `M = 0`). -/
def RectSixVertexEnsemble.rightExit {M N : ℕ} (E : RectSixVertexEnsemble M N) (j : Fin N) : ℕ :=
  if hM : 0 < M then (E.cfg ⟨M - 1, by omega⟩ j).d else 0

/-- Unfolding lemma for `RectSixVertexEnsemble.rightExit`. -/
theorem RectSixVertexEnsemble.rightExit_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (j : Fin N) :
    E.rightExit j = if hM : 0 < M then (E.cfg ⟨M - 1, by omega⟩ j).d else 0 := by
  rfl

/-- Right exit color when `0 < M`. -/
@[simp]
theorem RectSixVertexEnsemble.rightExit_of_pos {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (hM : 0 < M) (j : Fin N) :
    E.rightExit j = (E.cfg ⟨M - 1, by omega⟩ j).d := by
  simp [rightExit_def, hM]

/-! ### 4. Height Functions on Rectangular Ensembles -/

/-- Horizontal arrow color crossing the vertical cut at `x = i + 1/2` (between columns `i - 1` and
`i`, or the west entrance edge when `i = 0`) along row `r` (totalized to `0` when `i > M` or
`M = 0`). -/
def RectSixVertexEnsemble.horizEdgeColor {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (i : ℕ) (r : Fin N) : ℕ :=
  if hi : 0 < i ∧ i ≤ M then (E.cfg ⟨i - 1, by omega⟩ r).d
  else if h0 : i = 0 ∧ 0 < M then (E.cfg ⟨0, h0.2⟩ r).b
  else 0

/-- Unfolding lemma for `RectSixVertexEnsemble.horizEdgeColor`. -/
theorem RectSixVertexEnsemble.horizEdgeColor_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (i : ℕ) (r : Fin N) :
    E.horizEdgeColor i r =
      if hi : 0 < i ∧ i ≤ M then (E.cfg ⟨i - 1, by omega⟩ r).d
      else if h0 : i = 0 ∧ 0 < M then (E.cfg ⟨0, h0.2⟩ r).b
      else 0 := by
  rfl

/-- At `i = 0`, `horizEdgeColor` gives the west incoming color when `0 < M`. -/
@[simp]
theorem RectSixVertexEnsemble.horizEdgeColor_zero {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (hM : 0 < M) (r : Fin N) :
    E.horizEdgeColor 0 r = (E.cfg ⟨0, hM⟩ r).b := by
  simp [horizEdgeColor_def, hM]

/-- At `i + 1` with `i < M`, `horizEdgeColor` gives the outgoing right color of column `i`. -/
@[simp]
theorem RectSixVertexEnsemble.horizEdgeColor_succ {M N : ℕ} (E : RectSixVertexEnsemble M N)
    {i : ℕ} (hi : i < M) (r : Fin N) :
    E.horizEdgeColor (i + 1) r = (E.cfg ⟨i, hi⟩ r).d := by
  have hcond : 0 < i + 1 ∧ i + 1 ≤ M := ⟨Nat.succ_pos i, hi⟩
  simp [horizEdgeColor_def, hcond]

/-- At `i < M`, `horizEdgeColor` equals the incoming left color of column `i`. -/
theorem RectSixVertexEnsemble.horizEdgeColor_eq_b {M N : ℕ} (E : RectSixVertexEnsemble M N)
    {i : ℕ} (hi : i < M) (r : Fin N) :
    E.horizEdgeColor i r = (E.cfg ⟨i, hi⟩ r).b := by
  cases i with
  | zero => exact E.horizEdgeColor_zero (by omega) r
  | succ k =>
    rw [E.horizEdgeColor_succ (by omega) r]
    exact E.horiz_consistent k hi r

/-- At `i = M`, `horizEdgeColor` equals `rightExit`. -/
@[simp]
theorem RectSixVertexEnsemble.horizEdgeColor_right {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (r : Fin N) :
    E.horizEdgeColor M r = E.rightExit r := by
  by_cases hM : 0 < M
  · simp [horizEdgeColor_def, hM]
  · simp [horizEdgeColor_def, rightExit_def, hM]

/-- Number of horizontal arrows of exact color `c` crossing `x = i + 1/2` strictly below height
`j`. -/
def RectSixVertexEnsemble.heightRightColor {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i j : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin N ↦ r.1 < j ∧ E.horizEdgeColor i r = c)).card

/-- Unfolding lemma for `RectSixVertexEnsemble.heightRightColor`. -/
theorem RectSixVertexEnsemble.heightRightColor_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i j : ℕ) :
    E.heightRightColor c i j =
      (Finset.univ.filter (fun r : Fin N ↦ r.1 < j ∧ E.horizEdgeColor i r = c)).card := by
  rfl

/-- Number of horizontal arrows of color at least `c` crossing `x = i + 1/2` strictly below height
`j`. -/
def RectSixVertexEnsemble.heightRightGe {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i j : ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin N ↦ r.1 < j ∧ c ≤ E.horizEdgeColor i r)).card

/-- Unfolding lemma for `RectSixVertexEnsemble.heightRightGe`. -/
theorem RectSixVertexEnsemble.heightRightGe_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i j : ℕ) :
    E.heightRightGe c i j =
      (Finset.univ.filter (fun r : Fin N ↦ r.1 < j ∧ c ≤ E.horizEdgeColor i r)).card := by
  rfl

/-- Total number of west-entering arrows of color at least `c`. -/
def RectSixVertexEnsemble.totalWestGe {M N : ℕ} (E : RectSixVertexEnsemble M N) (c : ℕ) : ℕ :=
  if hM : 0 < M then
    (Finset.univ.filter (fun r : Fin N ↦ c ≤ (E.cfg ⟨0, hM⟩ r).b)).card
  else 0

/-- Unfolding lemma for `RectSixVertexEnsemble.totalWestGe`. -/
theorem RectSixVertexEnsemble.totalWestGe_def {M N : ℕ} (E : RectSixVertexEnsemble M N) (c : ℕ) :
    E.totalWestGe c =
      if hM : 0 < M then
        (Finset.univ.filter (fun r : Fin N ↦ c ≤ (E.cfg ⟨0, hM⟩ r).b)).card
      else 0 := by
  rfl

/-- Simplification of `totalWestGe` when `0 < M`. -/
@[simp]
theorem RectSixVertexEnsemble.totalWestGe_of_pos {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (hM : 0 < M) (c : ℕ) :
    E.totalWestGe c = (Finset.univ.filter (fun r : Fin N ↦ c ≤ (E.cfg ⟨0, hM⟩ r).b)).card := by
  simp [totalWestGe_def, hM]

/-- Complementary height function `H^≥_c(i, j)` counting west-entering arrows of color at least `c`
minus those crossing `x = i + 1/2` below height `j`. -/
def RectSixVertexEnsemble.heightLeftGe {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i j : ℕ) : ℤ :=
  (E.totalWestGe c : ℤ) - (E.heightRightGe c i j : ℤ)

/-- Unfolding lemma for `RectSixVertexEnsemble.heightLeftGe`. -/
theorem RectSixVertexEnsemble.heightLeftGe_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i j : ℕ) :
    E.heightLeftGe c i j = (E.totalWestGe c : ℤ) - (E.heightRightGe c i j : ℤ) := by
  rfl

/-- Height profile traced along the east boundary `(M, 0) → (M, N)` and then north boundary
`(M, N) → (0, N)` of the rectangle. -/
def RectSixVertexEnsemble.boundaryHeightProfile {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c k : ℕ) : ℤ :=
  if k ≤ N then E.heightLeftGe c M k else E.heightLeftGe c (M + N - k) N

/-- Unfolding lemma for `RectSixVertexEnsemble.boundaryHeightProfile`. -/
theorem RectSixVertexEnsemble.boundaryHeightProfile_def {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c k : ℕ) :
    E.boundaryHeightProfile c k =
      if k ≤ N then E.heightLeftGe c M k else E.heightLeftGe c (M + N - k) N := by
  rfl

/-- Evaluation of `boundaryHeightProfile` on the east boundary `k ≤ N`. -/
@[simp]
theorem RectSixVertexEnsemble.boundaryHeightProfile_of_le {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c : ℕ) {k : ℕ} (hk : k ≤ N) :
    E.boundaryHeightProfile c k = E.heightLeftGe c M k := by
  simp [boundaryHeightProfile_def, hk]

/-- Evaluation of `boundaryHeightProfile` on the north boundary `N < k`. -/
theorem RectSixVertexEnsemble.boundaryHeightProfile_of_gt {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c : ℕ) {k : ℕ} (hk : N < k) :
    E.boundaryHeightProfile c k = E.heightLeftGe c (M + N - k) N := by
  simp [boundaryHeightProfile_def, not_le.mpr hk]

/-- At height `j = 0`, no arrows cross below `0`, so `heightRightGe c i 0 = 0`. -/
@[simp]
theorem RectSixVertexEnsemble.heightRightGe_zero_right {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i : ℕ) :
    E.heightRightGe c i 0 = 0 := by
  simp [heightRightGe_def]

/-- At height `j = 0`, `heightLeftGe c i 0` equals `totalWestGe c`. -/
@[simp]
theorem RectSixVertexEnsemble.heightLeftGe_zero_right {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i : ℕ) :
    E.heightLeftGe c i 0 = (E.totalWestGe c : ℤ) := by
  simp [heightLeftGe_def]

/-- One-step vertical increment of `heightRightGe` at any column `i` and row `j < N`. -/
theorem RectSixVertexEnsemble.heightRightGe_succ_row {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c i : ℕ) (j : Fin N) :
    E.heightRightGe c i (j.1 + 1) =
      E.heightRightGe c i j.1 + if c ≤ E.horizEdgeColor i j then 1 else 0 := by
  simp only [heightRightGe_def]
  have hpart :
      Finset.univ.filter (fun r : Fin N ↦ r.1 < j.1 + 1 ∧ c ≤ E.horizEdgeColor i r) =
        Finset.univ.filter (fun r : Fin N ↦ r.1 < j.1 ∧ c ≤ E.horizEdgeColor i r) ∪
          Finset.univ.filter (fun r : Fin N ↦ r = j ∧ c ≤ E.horizEdgeColor i r) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hr, hc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · exact Or.inl ⟨hlt, hc⟩
      · exact Or.inr ⟨Fin.ext heq, hc⟩
    · rintro (⟨hlt, hc⟩ | ⟨rfl, hc⟩)
      · exact ⟨Nat.lt_succ_of_lt hlt, hc⟩
      · exact ⟨Nat.lt_succ_self _, hc⟩
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun r : Fin N ↦ r.1 < j.1 ∧ c ≤ E.horizEdgeColor i r))
        (Finset.univ.filter (fun r : Fin N ↦ r = j ∧ c ≤ E.horizEdgeColor i r)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    rw [hr2.1] at hr1
    exact Nat.lt_irrefl _ hr1.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with hc
  · have hsing :
        Finset.univ.filter (fun r : Fin N ↦ r = j ∧ c ≤ E.horizEdgeColor i r) = {j} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hc⟩⟩
    rw [hsing, Finset.card_singleton]
  · have hemp :
        Finset.univ.filter (fun r : Fin N ↦ r = j ∧ c ≤ E.horizEdgeColor i r) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      exact hc h
    rw [hemp, Finset.card_empty]

/-- Vertical step along the east boundary `i = M`: incrementing row `j` adds `1` to
`heightRightGe c M` if and only if the right exit arrow at row `j` has color at least `c`. -/
theorem RectSixVertexEnsemble.heightRightGe_step_vert {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (c : ℕ) (j : Fin N) :
    E.heightRightGe c M (j.1 + 1) - E.heightRightGe c M j.1 =
      if c ≤ E.rightExit j then 1 else 0 := by
  have h := E.heightRightGe_succ_row c M j
  rw [E.horizEdgeColor_right] at h
  omega

/-- Helper expressing `heightRightGe c i N` as a sum of indicator functions over rows. -/
private theorem heightRightGe_full_eq_sum {M N : ℕ} (E : RectSixVertexEnsemble M N) (c i : ℕ) :
    E.heightRightGe c i N = ∑ r : Fin N, if c ≤ E.horizEdgeColor i r then (1 : ℕ) else 0 := by
  rw [RectSixVertexEnsemble.heightRightGe_def, Finset.sum_boole]
  congr 1
  ext r
  simp

/-- Telescoping difference of incoming and outgoing vertical indicators along column `i`. -/
private theorem column_vert_indicators_eq {M N : ℕ} (E : RectSixVertexEnsemble M N)
    (hN : 0 < N) (c : ℕ) (i : Fin M) :
    (∑ r : Fin N, if c ≤ (E.cfg i r).a then (1 : ℕ) else 0) +
        (if c ≤ E.topExit i then 1 else 0) =
      (∑ r : Fin N, if c ≤ (E.cfg i r).c then (1 : ℕ) else 0) +
        (if c ≤ (E.cfg i ⟨0, hN⟩).a then 1 else 0) := by
  cases N with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, E.topExit_of_pos hN i]
    have hmatch :
        (∑ r : Fin k, if c ≤ (E.cfg i r.succ).a then (1 : ℕ) else 0) =
          ∑ r : Fin k, if c ≤ (E.cfg i r.castSucc).c then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        have hvc := E.vert_consistent i r.1 (by omega)
        have h1 : (⟨r.1, by omega⟩ : Fin (k + 1)) = r.castSucc := rfl
        have h2 : (⟨r.1 + 1, by omega⟩ : Fin (k + 1)) = r.succ := rfl
        rw [h1, h2] at hvc
        rw [hvc]
    have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
    have hzero : (⟨0, hN⟩ : Fin (k + 1)) = 0 := rfl
    rw [hmatch, hlast, hzero]
    omega

/-- General columnwise arrow conservation for any rectangular ensemble and any color `c`:
incoming arrows of color at least `c` on the left and bottom of column `i` equal outgoing arrows
of color at least `c` on the right and top of column `i`. -/
theorem RectSixVertexEnsemble.column_arrow_conservation_general {M N : ℕ}
    (E : RectSixVertexEnsemble M N) (hN : 0 < N) (i : Fin M) (c : ℕ) :
    E.heightRightGe c i.1 N + (if c ≤ (E.cfg i ⟨0, hN⟩).a then 1 else 0) =
      E.heightRightGe c (i.1 + 1) N + (if c ≤ E.topExit i then 1 else 0) := by
  have hL : E.heightRightGe c i.1 N = ∑ r : Fin N, if c ≤ (E.cfg i r).b then (1 : ℕ) else 0 := by
    rw [heightRightGe_full_eq_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [E.horizEdgeColor_eq_b i.2 r]
  have hR : E.heightRightGe c (i.1 + 1) N =
      ∑ r : Fin N, if c ≤ (E.cfg i r).d then (1 : ℕ) else 0 := by
    rw [heightRightGe_full_eq_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [E.horizEdgeColor_succ i.2 r]
  have hcons :
      (∑ r : Fin N, if c ≤ (E.cfg i r).a then (1 : ℕ) else 0) +
        (∑ r : Fin N, if c ≤ (E.cfg i r).b then (1 : ℕ) else 0) =
      (∑ r : Fin N, if c ≤ (E.cfg i r).c then (1 : ℕ) else 0) +
        (∑ r : Fin N, if c ≤ (E.cfg i r).d then (1 : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (E.conserves i r).count_ge c
  have htel := column_vert_indicators_eq E hN c i
  rw [hL, hR]
  omega

/-- Columnwise arrow conservation under west-boundary entrance data (where no non-empty arrows
enter from the south): for every non-empty color `c > 0` and column `i < M`,
`heightRightGe c i N = heightRightGe c (i + 1) N + 1_{c ≤ topExit i}`. -/
theorem RectSixVertexEnsemble.column_arrow_conservation {M N : ℕ}
    (E : RectSixVertexEnsemble M N) {σ : Fin N → ℕ}
    (hN : 0 < N) (hE : E.HasWestEntranceData σ) {i : ℕ} (hi : i < M) {c : ℕ} (hc : 0 < c) :
    E.heightRightGe c i N =
      E.heightRightGe c (i + 1) N + if c ≤ E.topExit ⟨i, hi⟩ then 1 else 0 := by
  have hgen := E.column_arrow_conservation_general hN ⟨i, hi⟩ c
  have ha0 : (E.cfg ⟨i, hi⟩ ⟨0, hN⟩).a = 0 := hE.2 hN ⟨i, hi⟩
  have hnot : ¬ c ≤ 0 := by omega
  simpa [ha0, hnot] using hgen

/-- Along the west boundary `i = 0`, `heightRightGe c 0 N` equals `totalWestGe c` whenever
`0 < M`. -/
@[simp]
theorem RectSixVertexEnsemble.heightRightGe_zero_left {M N : ℕ}
    (E : RectSixVertexEnsemble M N) (hM : 0 < M) (c : ℕ) :
    E.heightRightGe c 0 N = E.totalWestGe c := by
  simp only [heightRightGe_def, totalWestGe_of_pos E hM]
  congr 1
  ext r
  simp [E.horizEdgeColor_zero hM r]

/-- At the northwest corner `(0, N)`, the complementary height function vanishes whenever
`0 < M`. -/
@[simp]
theorem RectSixVertexEnsemble.heightLeftGe_zero_top {M N : ℕ}
    (E : RectSixVertexEnsemble M N) (hM : 0 < M) (c : ℕ) :
    E.heightLeftGe c 0 N = 0 := by
  simp [heightLeftGe_def, E.heightRightGe_zero_left hM c]

/-- At the southeast endpoint `k = 0`, the boundary height profile equals `totalWestGe c`. -/
theorem RectSixVertexEnsemble.boundaryHeightProfile_zero {M N : ℕ}
    (E : RectSixVertexEnsemble M N) (c : ℕ) :
    E.boundaryHeightProfile c 0 = (E.totalWestGe c : ℤ) := by
  simp

/-- At the northwest endpoint `k = M + N`, the boundary height profile vanishes whenever
`0 < M`. -/
@[simp]
theorem RectSixVertexEnsemble.boundaryHeightProfile_end {M N : ℕ}
    (E : RectSixVertexEnsemble M N) (hM : 0 < M) (c : ℕ) :
    E.boundaryHeightProfile c (M + N) = 0 := by
  rw [boundaryHeightProfile_def]
  have hgt : ¬ M + N ≤ N := by omega
  simp [hgt, E.heightLeftGe_zero_top hM c]

/-! ### 5. Finite-Volume Stochastic Six-Vertex Weight and Probability Measure -/

/-- Product of colored $R_z$ vertex weights over a finite rectangle `Fin M × Fin N` with row
spectral parameters `x : Fin N → 𝕜` and column spectral parameters `y : Fin M → 𝕜`. -/
def rectEnsembleWeight {𝕜 : Type*} [Field 𝕜] {M N : ℕ} (q : 𝕜) (x : Fin N → 𝕜) (y : Fin M → 𝕜)
    (E : RectSixVertexEnsemble M N) : 𝕜 :=
  ∏ i : Fin M, ∏ j : Fin N,
    sixVertexRWeight q (y i / x j) (E.cfg i j).a (E.cfg i j).b (E.cfg i j).c (E.cfg i j).d

/-- Unfolding lemma for `rectEnsembleWeight`. -/
theorem rectEnsembleWeight_def {𝕜 : Type*} [Field 𝕜] {M N : ℕ} (q : 𝕜) (x : Fin N → 𝕜)
    (y : Fin M → 𝕜) (E : RectSixVertexEnsemble M N) :
    rectEnsembleWeight q x y E =
      ∏ i : Fin M, ∏ j : Fin N,
        sixVertexRWeight q (y i / x j)
          (E.cfg i j).a (E.cfg i j).b (E.cfg i j).c (E.cfg i j).d := by
  rfl

/-- Rectangular colored six-vertex ensembles with fixed west entrance data `σ` and south entrance
data `τ`. -/
abbrev RectSixVertexWithEntrance (M N : ℕ) (σ : Fin N → ℕ) (τ : Fin M → ℕ) :=
  { E : RectSixVertexEnsemble M N // E.HasRectEntranceData σ τ }

/-- Every arrow color appearing anywhere inside a rectangular ensemble with entrance data `(σ, τ)`
belongs to the finite set of entering colors `image σ ∪ image τ`. -/
theorem RectSixVertexEnsemble.mem_entrance_colors {M N : ℕ} {σ : Fin N → ℕ} {τ : Fin M → ℕ}
    {E : RectSixVertexEnsemble M N} (hE : E.HasRectEntranceData σ τ)
    (i : Fin M) (j : Fin N) :
    let S : Finset ℕ := Finset.univ.image σ ∪ Finset.univ.image τ
    (E.cfg i j).a ∈ S ∧ (E.cfg i j).b ∈ S ∧ (E.cfg i j).c ∈ S ∧ (E.cfg i j).d ∈ S := by
  intro S
  suffices h : ∀ k (i : Fin M) (j : Fin N), i.1 + j.1 = k →
      (E.cfg i j).a ∈ S ∧ (E.cfg i j).b ∈ S ∧ (E.cfg i j).c ∈ S ∧ (E.cfg i j).d ∈ S from
    h (i.1 + j.1) i j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i j hk
    have ha : (E.cfg i j).a ∈ S := by
      rcases j with ⟨vj, hj⟩
      cases vj with
      | zero =>
        rw [hE.2 (by omega) i]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem τ (Finset.mem_univ i))
      | succ j' =>
        rw [← E.vert_consistent i j' hj]
        exact (ih (i.1 + j') (by simp only at hk; omega) i ⟨j', by omega⟩ rfl).2.2.1
    have hb : (E.cfg i j).b ∈ S := by
      rcases i with ⟨vi, hi⟩
      cases vi with
      | zero =>
        rw [hE.1 (by omega) j]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem σ (Finset.mem_univ j))
      | succ i' =>
        rw [← E.horiz_consistent i' hi j]
        exact (ih (i' + j.1) (by simp only at hk; omega) ⟨i', by omega⟩ j rfl).2.2.2
    have hc : (E.cfg i j).c ∈ S := by
      rcases (E.conserves i j).c_eq_or with h | h <;> exact h ▸ ‹_›
    have hd : (E.cfg i j).d ∈ S := by
      rcases (E.conserves i j).d_eq_or with h | h <;> exact h ▸ ‹_›
    exact ⟨ha, hb, hc, hd⟩

instance instFiniteRectSixVertexWithEntrance {M N : ℕ} (σ : Fin N → ℕ) (τ : Fin M → ℕ) :
    Finite (RectSixVertexWithEntrance M N σ τ) := by
  let S : Finset ℕ := Finset.univ.image σ ∪ Finset.univ.image τ
  let f : RectSixVertexWithEntrance M N σ τ → (Fin M → Fin N → S × S × S × S) :=
    fun E i j ↦
      have hmem := E.1.mem_entrance_colors E.2 i j
      (⟨(E.1.cfg i j).a, hmem.1⟩, ⟨(E.1.cfg i j).b, hmem.2.1⟩,
        ⟨(E.1.cfg i j).c, hmem.2.2.1⟩, ⟨(E.1.cfg i j).d, hmem.2.2.2⟩)
  refine Finite.of_injective f fun E₁ E₂ h ↦ Subtype.ext <| RectSixVertexEnsemble.ext ?_
  funext i j
  have hij := congrFun (congrFun h i) j
  exact SixVertexArrowConfig.ext
    (congrArg (fun t ↦ t.1.1) hij) (congrArg (fun t ↦ t.2.1.1) hij)
    (congrArg (fun t ↦ t.2.2.1.1) hij) (congrArg (fun t ↦ t.2.2.2.1) hij)

noncomputable instance instFintypeRectSixVertexWithEntrance {M N : ℕ}
    (σ : Fin N → ℕ) (τ : Fin M → ℕ) :
    Fintype (RectSixVertexWithEntrance M N σ τ) :=
  Fintype.ofFinite _

/-- Finite set of arrow-conserving outgoing pairs `(c, d)` for incoming colors `(a, b)`. -/
private def conservingFinset (a b : ℕ) : Finset (ℕ × ℕ) :=
  (({a, b} : Finset ℕ) ×ˢ ({a, b} : Finset ℕ)).filter
    fun p ↦ (SixVertexArrowConfig.mk a b p.1 p.2).ConservesArrows

private theorem mem_conservingFinset_iff {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ conservingFinset a b ↔ (SixVertexArrowConfig.mk a b p.1 p.2).ConservesArrows := by
  simp only [conservingFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, and_iff_right_iff_imp]
  intro hp
  exact ⟨hp.c_eq_or, hp.d_eq_or⟩

private def equivZeroCols (N : ℕ) (σ : Fin N → ℕ) (τ : Fin 0 → ℕ) :
    RectSixVertexWithEntrance 0 N σ τ ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨{
    cfg := fun i ↦ Fin.elim0 i
    conserves := fun i ↦ Fin.elim0 i
    horiz_consistent := fun _ hi ↦ by omega
    vert_consistent := fun i ↦ Fin.elim0 i
  }, ⟨fun hM ↦ by omega, fun _ i ↦ Fin.elim0 i⟩⟩
  left_inv E := Subtype.ext <| RectSixVertexEnsemble.ext <| funext fun i ↦ Fin.elim0 i
  right_inv _ := rfl

private def equivOneColZeroRows (σ : Fin 0 → ℕ) (τ : Fin 1 → ℕ) :
    RectSixVertexWithEntrance 1 0 σ τ ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨{
    cfg := fun _ j ↦ Fin.elim0 j
    conserves := fun _ j ↦ Fin.elim0 j
    horiz_consistent := fun _ _ j ↦ Fin.elim0 j
    vert_consistent := fun _ _ hj ↦ by omega
  }, ⟨fun _ j ↦ Fin.elim0 j, fun hN ↦ by omega⟩⟩
  left_inv E :=
    Subtype.ext <| RectSixVertexEnsemble.ext <| funext fun _ ↦ funext fun j ↦ Fin.elim0 j
  right_inv _ := rfl

private def topVertIn {N : ℕ} {σ : Fin N → ℕ} {τ : Fin 1 → ℕ}
    (E : RectSixVertexWithEntrance 1 N σ τ) : ℕ :=
  if 0 < N then E.1.topExit 0 else τ 0

private def equivPeelTop {N : ℕ} (σ : Fin (N + 1) → ℕ) (τ : Fin 1 → ℕ) :
    RectSixVertexWithEntrance 1 (N + 1) σ τ ≃
      Σ E : RectSixVertexWithEntrance 1 N (σ ∘ Fin.castSucc) τ,
        conservingFinset (topVertIn E) (σ (Fin.last N)) where
  toFun E :=
    let Ebot : RectSixVertexWithEntrance 1 N (σ ∘ Fin.castSucc) τ :=
      ⟨{
        cfg := fun i j ↦ E.1.cfg i j.castSucc
        conserves := fun i j ↦ E.1.conserves i j.castSucc
        horiz_consistent := fun _ hi _ ↦ by omega
        vert_consistent := fun i j hj ↦ E.1.vert_consistent i j (by omega)
      }, ⟨fun hM j ↦ E.2.1 hM j.castSucc, fun _ i ↦ E.2.2 (Nat.succ_pos N) i⟩⟩
    have ha : (E.1.cfg 0 (Fin.last N)).a = topVertIn Ebot := by
      unfold topVertIn
      by_cases hN : 0 < N
      · simp only [hN, ↓reduceIte, RectSixVertexEnsemble.topExit_of_pos Ebot.1 hN]
        have hvc := E.1.vert_consistent 0 (N - 1) (by omega)
        have hidx2 : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
          ext; simp; omega
        simpa [Ebot, hidx2] using hvc.symm
      · have hN0 : N = 0 := by omega
        subst hN0
        simpa using E.2.2 (Nat.succ_pos 0) 0
    have hb : (E.1.cfg 0 (Fin.last N)).b = σ (Fin.last N) := E.2.1 Nat.one_pos (Fin.last N)
    ⟨Ebot, ⟨((E.1.cfg 0 (Fin.last N)).c, (E.1.cfg 0 (Fin.last N)).d),
      mem_conservingFinset_iff.mpr <| by
        have hc := E.1.conserves 0 (Fin.last N)
        rw [SixVertexArrowConfig.conservesArrows_iff] at hc ⊢
        simpa [ha, hb] using hc⟩⟩
  invFun := fun ⟨E, ⟨⟨c, d⟩, hcd⟩⟩ ↦
    ⟨{
      cfg := fun i j ↦
        if hj : j.1 < N then E.1.cfg i ⟨j.1, hj⟩
        else ⟨topVertIn E, σ (Fin.last N), c, d⟩
      conserves := fun i j ↦ by
        split_ifs with hj
        · exact E.1.conserves i ⟨j.1, hj⟩
        · exact mem_conservingFinset_iff.mp hcd
      horiz_consistent := fun _ hi _ ↦ by omega
      vert_consistent := fun i j hj ↦ by
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        have hj1 : j < N := by omega
        by_cases hj2 : j + 1 < N
        · simp only [hj1, hj2, ↓reduceDIte]; exact E.1.vert_consistent 0 j hj2
        · have hN : 0 < N := by omega
          simp only [hj1, hj2, ↓reduceDIte, topVertIn, hN, ↓reduceIte,
            RectSixVertexEnsemble.topExit_of_pos E.1 hN]
          congr 2; ext; dsimp; omega
    }, ⟨fun _ j ↦ by
      by_cases hj : j.1 < N
      · simp only [hj, ↓reduceDIte]
        simpa [Function.comp] using E.2.1 Nat.one_pos ⟨j.1, hj⟩
      · have hjlast : j = Fin.last N := Fin.ext (by simp; omega)
        subst hjlast; simp
    , fun _ i ↦ by
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      by_cases hN : 0 < N
      · simp only [hN, ↓reduceDIte]; exact E.2.2 hN 0
      · simp [hN, topVertIn]⟩⟩
  left_inv E := by
    apply Subtype.ext; apply RectSixVertexEnsemble.ext; funext i j
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    by_cases hj : j.1 < N
    · simp [hj]
    · have hjlast : j = Fin.last N := Fin.ext (by simp; omega)
      subst hjlast
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      apply SixVertexArrowConfig.ext
      · simp only [topVertIn]
        by_cases hN : 0 < N
        · simp only [hN, ↓reduceIte, RectSixVertexEnsemble.topExit_of_pos _ hN]
          have hvc := E.1.vert_consistent 0 (N - 1) (by omega)
          have hidx : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
            ext; simp; omega
          simpa [hidx] using hvc
        · have hN0 : N = 0 := by omega
          subst hN0; simpa using (E.2.2 (Nat.succ_pos 0) 0).symm
      · exact (E.2.1 Nat.one_pos (Fin.last N)).symm
      · rfl
      · rfl
  right_inv := fun ⟨E, ⟨⟨c, d⟩, hcd⟩⟩ ↦ by
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext; apply RectSixVertexEnsemble.ext; funext i j; simp [j.2]
    · refine (Subtype.heq_iff_coe_eq fun _ ↦ ?_).mpr (by simp)
      have hfst : ∀ (E' : RectSixVertexWithEntrance 1 N (σ ∘ Fin.castSucc) τ),
          E' = E → (∀ p, p ∈ conservingFinset (topVertIn E') (σ (Fin.last N)) ↔
            p ∈ conservingFinset (topVertIn E) (σ (Fin.last N))) := by
        rintro _ rfl _; rfl
      exact hfst _ (by apply Subtype.ext; apply RectSixVertexEnsemble.ext; funext i j; simp [j.2]) _

private theorem sum_conservingFinset_eq_one {𝕜 : Type*} [Field 𝕜] {q z : 𝕜}
    (hqz : 1 - q * z ≠ 0) (a b : ℕ) :
    ∑ p : conservingFinset a b, sixVertexRWeight q z a b p.1.1 p.1.2 = 1 := by
  let S : Finset ℕ := {a, b}
  rw [Finset.univ_eq_attach, Finset.sum_attach (conservingFinset a b)
    (fun p ↦ sixVertexRWeight q z a b p.1 p.2)]
  rw [conservingFinset, Finset.sum_filter]
  have hcongr :
      ∑ p ∈ S ×ˢ S,
        (if (SixVertexArrowConfig.mk a b p.1 p.2).ConservesArrows then
          sixVertexRWeight q z a b p.1 p.2 else 0) =
      ∑ p ∈ S ×ˢ S, sixVertexRWeight q z a b p.1 p.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rfl
    · exact (sixVertexRWeight_eq_zero_of_not_conservesArrows q z hp).symm
  rw [hcongr, Finset.sum_product]
  exact sum_sixVertexRWeight_eq_one hqz (by simp [S]) (by simp [S])

private theorem sum_rectEnsembleWeight_one_col {𝕜 : Type*} [Field 𝕜] {N : ℕ}
    (q : 𝕜) (x : Fin N → 𝕜) (y : Fin 1 → 𝕜) (σ : Fin N → ℕ) (τ : Fin 1 → ℕ)
    (hxy : ∀ j : Fin N, 1 - q * (y 0 / x j) ≠ 0) :
    ∑ E : RectSixVertexWithEntrance 1 N σ τ, rectEnsembleWeight q x y E.1 = 1 := by
  induction N with
  | zero =>
    rw [Fintype.sum_equiv (equivOneColZeroRows σ τ) _ (fun _ ↦ (1 : 𝕜))]
    · simp
    · intro E; simp [rectEnsembleWeight_def]
  | succ N ih =>
    let e := equivPeelTop σ τ
    rw [Fintype.sum_equiv e _
      (fun s ↦ rectEnsembleWeight q (x ∘ Fin.castSucc) y s.1.1 *
        sixVertexRWeight q (y 0 / x (Fin.last N))
          (topVertIn s.1) (σ (Fin.last N)) s.2.1.1 s.2.1.2)]
    · rw [Fintype.sum_sigma]
      have hinner : ∀ E : RectSixVertexWithEntrance 1 N (σ ∘ Fin.castSucc) τ,
          (∑ p : conservingFinset (topVertIn E) (σ (Fin.last N)),
            rectEnsembleWeight q (x ∘ Fin.castSucc) y E.1 *
              sixVertexRWeight q (y 0 / x (Fin.last N))
                (topVertIn E) (σ (Fin.last N)) p.1.1 p.1.2) =
          rectEnsembleWeight q (x ∘ Fin.castSucc) y E.1 := fun E ↦ by
        rw [← Finset.mul_sum, sum_conservingFinset_eq_one (hxy (Fin.last N)), mul_one]
      simp_rw [hinner]
      exact ih (x ∘ Fin.castSucc) (σ ∘ Fin.castSucc) (fun j ↦ hxy j.castSucc)
    · intro E
      simp only [rectEnsembleWeight_def, Fin.prod_univ_castSucc]
      have ha : (E.1.cfg 0 (Fin.last N)).a = topVertIn (e E).1 := by
        unfold topVertIn
        by_cases hN : 0 < N
        · simp only [hN, ↓reduceIte, RectSixVertexEnsemble.topExit_of_pos _ hN]
          have hvc := E.1.vert_consistent 0 (N - 1) (by omega)
          have hidx : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
            ext; simp; omega
          change (E.1.cfg 0 (Fin.last N)).a = (E.1.cfg 0 ⟨N - 1, by omega⟩).c
          simpa [hidx] using hvc.symm
        · have hN0 : N = 0 := by omega
          subst hN0; simpa using E.2.2 (Nat.succ_pos 0) 0
      have hb : (E.1.cfg 0 (Fin.last N)).b = σ (Fin.last N) := E.2.1 Nat.one_pos (Fin.last N)
      simp [e, equivPeelTop, Function.comp, ha, hb]

private def rightColWest {M N : ℕ} {σ : Fin N → ℕ} {τ : Fin M → ℕ}
    (E : RectSixVertexWithEntrance M N σ τ) : Fin N → ℕ :=
  if 0 < M then E.1.rightExit else σ

private def equivPeelRightCol {M N : ℕ} (σ : Fin N → ℕ) (τ : Fin (M + 1) → ℕ) :
    RectSixVertexWithEntrance (M + 1) N σ τ ≃
      Σ E : RectSixVertexWithEntrance M N σ (τ ∘ Fin.castSucc),
        RectSixVertexWithEntrance 1 N (rightColWest E) (fun _ ↦ τ (Fin.last M)) where
  toFun E :=
    let Eleft : RectSixVertexWithEntrance M N σ (τ ∘ Fin.castSucc) :=
      ⟨{
        cfg := fun i j ↦ E.1.cfg i.castSucc j
        conserves := fun i j ↦ E.1.conserves i.castSucc j
        horiz_consistent := fun i hi j ↦ E.1.horiz_consistent i (by omega) j
        vert_consistent := fun i j hj ↦ E.1.vert_consistent i.castSucc j hj
      }, ⟨fun _ j ↦ E.2.1 (Nat.succ_pos M) j, fun hN i ↦ E.2.2 hN i.castSucc⟩⟩
    let Eright : RectSixVertexWithEntrance 1 N (rightColWest Eleft) (fun _ ↦ τ (Fin.last M)) :=
      ⟨{
        cfg := fun _ j ↦ E.1.cfg (Fin.last M) j
        conserves := fun _ j ↦ E.1.conserves (Fin.last M) j
        horiz_consistent := fun _ hi _ ↦ by omega
        vert_consistent := fun _ j hj ↦ E.1.vert_consistent (Fin.last M) j hj
      }, ⟨fun _ j ↦ by
        unfold rightColWest
        by_cases hM : 0 < M
        · simp only [hM, ↓reduceIte, RectSixVertexEnsemble.rightExit_of_pos Eleft.1 hM]
          have hhc := E.1.horiz_consistent (M - 1) (by omega) j
          have hidx2 : (⟨M - 1 + 1, by omega⟩ : Fin (M + 1)) = Fin.last M := by
            ext; simp; omega
          simpa [Eleft, hidx2] using hhc.symm
        · have hM0 : M = 0 := by omega
          subst hM0; simpa using E.2.1 Nat.one_pos j
      , fun hN _ ↦ E.2.2 hN (Fin.last M)⟩⟩
    ⟨Eleft, Eright⟩
  invFun := fun ⟨Eleft, Eright⟩ ↦
    ⟨{
      cfg := fun i j ↦
        if hi : i.1 < M then Eleft.1.cfg ⟨i.1, hi⟩ j else Eright.1.cfg 0 j
      conserves := fun i j ↦ by
        split_ifs with hi
        · exact Eleft.1.conserves ⟨i.1, hi⟩ j
        · exact Eright.1.conserves 0 j
      horiz_consistent := fun i hi j ↦ by
        have hi1 : i < M := by omega
        by_cases hi2 : i + 1 < M
        · simp only [hi1, hi2, ↓reduceDIte]; exact Eleft.1.horiz_consistent i hi2 j
        · have hM : 0 < M := by omega
          simp only [hi1, hi2, ↓reduceDIte]
          have hb : (Eright.1.cfg 0 j).b = (Eleft.1.cfg ⟨M - 1, by omega⟩ j).d := by
            have h := Eright.2.1 Nat.one_pos j
            simpa [rightColWest, hM] using h
          rw [hb]
          congr 2; ext; dsimp; omega
      vert_consistent := fun i j hj ↦ by
        split_ifs with hi
        · exact Eleft.1.vert_consistent ⟨i.1, hi⟩ j hj
        · exact Eright.1.vert_consistent 0 j hj
    }, ⟨fun _ j ↦ by
      by_cases hM : 0 < M
      · simp only [hM, ↓reduceDIte]; exact Eleft.2.1 hM j
      · simp only [hM, ↓reduceDIte]
        simpa [rightColWest, hM] using Eright.2.1 Nat.one_pos j
    , fun hN i ↦ by
      by_cases hi : i.1 < M
      · simp only [hi, ↓reduceDIte]
        simpa [Function.comp] using Eleft.2.2 hN ⟨i.1, hi⟩
      · have hilast : i = Fin.last M := Fin.ext (by simp; omega)
        subst hilast
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        exact Eright.2.2 hN 0⟩⟩
  left_inv E := by
    apply Subtype.ext; apply RectSixVertexEnsemble.ext; funext i j
    by_cases hi : i.1 < M
    · simp [hi]
    · have hilast : i = Fin.last M := Fin.ext (by simp; omega)
      subst hilast; simp
  right_inv := fun ⟨Eleft, Eright⟩ ↦ by
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext; apply RectSixVertexEnsemble.ext; funext i j; simp [i.2]
    · refine (Subtype.heq_iff_coe_eq fun _ ↦ ?_).mpr ?_
      · have hfst : ∀ (E' : RectSixVertexWithEntrance M N σ (τ ∘ Fin.castSucc)),
            E' = Eleft → (∀ R : RectSixVertexEnsemble 1 N,
              R.HasRectEntranceData (rightColWest E') (fun _ ↦ τ (Fin.last M)) ↔
              R.HasRectEntranceData (rightColWest Eleft) (fun _ ↦ τ (Fin.last M))) := by
          rintro _ rfl _; rfl
        exact hfst _
          (by apply Subtype.ext; apply RectSixVertexEnsemble.ext; funext i j; simp [i.2]) _
      · apply RectSixVertexEnsemble.ext; funext i j
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0; dsimp only; simp

/-- Total weight normalization: over any field `𝕜`, the sum of `rectEnsembleWeight q x y E.1` over
all rectangular colored six-vertex ensembles with fixed entrance data `(σ, τ)` equals `1` whenever
`1 - q * (y i / x j) ≠ 0` at every site `(i, j)`. -/
theorem sum_rectEnsembleWeight_eq_one {𝕜 : Type*} [Field 𝕜] {M N : ℕ}
    (q : 𝕜) (x : Fin N → 𝕜) (y : Fin M → 𝕜) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hxy : ∀ (i : Fin M) (j : Fin N), 1 - q * (y i / x j) ≠ 0) :
    ∑ E : RectSixVertexWithEntrance M N σ τ, rectEnsembleWeight q x y E.1 = 1 := by
  induction M with
  | zero =>
    rw [Fintype.sum_equiv (equivZeroCols N σ τ) _ (fun _ ↦ (1 : 𝕜))]
    · simp
    · intro E; simp [rectEnsembleWeight_def]
  | succ M ih =>
    let e := equivPeelRightCol σ τ
    rw [Fintype.sum_equiv e _
      (fun s ↦ rectEnsembleWeight q x (y ∘ Fin.castSucc) s.1.1 *
        rectEnsembleWeight q x (fun _ ↦ y (Fin.last M)) s.2.1)]
    · rw [Fintype.sum_sigma]
      have hinner : ∀ E : RectSixVertexWithEntrance M N σ (τ ∘ Fin.castSucc),
          (∑ R : RectSixVertexWithEntrance 1 N (rightColWest E) (fun _ ↦ τ (Fin.last M)),
            rectEnsembleWeight q x (y ∘ Fin.castSucc) E.1 *
              rectEnsembleWeight q x (fun _ ↦ y (Fin.last M)) R.1) =
          rectEnsembleWeight q x (y ∘ Fin.castSucc) E.1 := fun E ↦ by
        rw [← Finset.mul_sum,
          sum_rectEnsembleWeight_one_col q x (fun _ ↦ y (Fin.last M)) _ _
            (fun j ↦ hxy (Fin.last M) j),
          mul_one]
      simp_rw [hinner]
      exact ih (y ∘ Fin.castSucc) (τ ∘ Fin.castSucc) (fun i j ↦ hxy i.castSucc j)
    · intro E
      simp only [rectEnsembleWeight_def]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]
      rfl

/-- Nonnegativity of the real rectangular ensemble weight when `q ∈ [0, 1]` and every spectral
ratio `y i / x j ∈ [0, 1]` satisfies `q * (y i / x j) ≠ 1`. -/
theorem rectEnsembleWeight_nonneg {M N : ℕ} (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1)
    (E : RectSixVertexEnsemble M N) :
    0 ≤ rectEnsembleWeight q x y E := by
  rw [rectEnsembleWeight_def]
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
    sixVertexRWeight_nonneg hq0 hq1 (hxy i j).1 (hxy i j).2.1 (hxy i j).2.2 _ _ _ _

/-- The `ℝ≥0∞`-valued rectangular ensemble weights sum to `1`. -/
theorem sum_ennreal_rectEnsembleWeight_eq_one {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1) :
    ∑ E : RectSixVertexWithEntrance M N σ τ,
      ENNReal.ofReal (rectEnsembleWeight q x y E.1) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun E _ ↦ rectEnsembleWeight_nonneg q x y hq0 hq1 hxy E.1)]
  rw [sum_rectEnsembleWeight_eq_one q x y σ τ (fun i j ↦ sub_ne_zero.mpr (hxy i j).2.2.symm)]
  exact ENNReal.ofReal_one

/-- Finite-volume stochastic colored six-vertex probability mass function on rectangular ensembles
with fixed entrance data `(σ, τ)`. -/
noncomputable def sixVertexRectPMF {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1) :
    PMF (RectSixVertexWithEntrance M N σ τ) :=
  PMF.ofFintype (fun E ↦ ENNReal.ofReal (rectEnsembleWeight q x y E.1))
    (sum_ennreal_rectEnsembleWeight_eq_one q x y σ τ hq0 hq1 hxy)

/-- Unfolding lemma for `sixVertexRectPMF`. -/
theorem sixVertexRectPMF_def {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1) :
    sixVertexRectPMF q x y σ τ hq0 hq1 hxy =
      PMF.ofFintype (fun E ↦ ENNReal.ofReal (rectEnsembleWeight q x y E.1))
        (sum_ennreal_rectEnsembleWeight_eq_one q x y σ τ hq0 hq1 hxy) := by
  rfl

/-- Pointwise evaluation of `sixVertexRectPMF`. -/
@[simp]
theorem sixVertexRectPMF_apply {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1)
    (E : RectSixVertexWithEntrance M N σ τ) :
    sixVertexRectPMF q x y σ τ hq0 hq1 hxy E =
      ENNReal.ofReal (rectEnsembleWeight q x y E.1) := by
  simp [sixVertexRectPMF_def]

/-- Finite-volume stochastic colored six-vertex probability measure on rectangular ensembles with
fixed entrance data `(σ, τ)`. -/
noncomputable def sixVertexRectMeasure {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1) :
    Measure (RectSixVertexWithEntrance M N σ τ) :=
  (sixVertexRectPMF q x y σ τ hq0 hq1 hxy).toMeasure

/-- Unfolding lemma for `sixVertexRectMeasure`. -/
theorem sixVertexRectMeasure_def {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1) :
    sixVertexRectMeasure q x y σ τ hq0 hq1 hxy =
      (sixVertexRectPMF q x y σ τ hq0 hq1 hxy).toMeasure := by
  rfl

instance instIsProbabilityMeasureSixVertexRectMeasure {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1) :
    IsProbabilityMeasure (sixVertexRectMeasure q x y σ τ hq0 hq1 hxy) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Singleton evaluation of `sixVertexRectMeasure`. -/
@[simp]
theorem sixVertexRectMeasure_singleton {M N : ℕ}
    (q : ℝ) (x : Fin N → ℝ) (y : Fin M → ℝ) (σ : Fin N → ℕ) (τ : Fin M → ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxy : ∀ (i : Fin M) (j : Fin N),
      0 ≤ y i / x j ∧ y i / x j ≤ 1 ∧ q * (y i / x j) ≠ 1)
    (E : RectSixVertexWithEntrance M N σ τ) :
    sixVertexRectMeasure q x y σ τ hq0 hq1 hxy {E} =
      ENNReal.ofReal (rectEnsembleWeight q x y E.1) := by
  rw [sixVertexRectMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton E),
    sixVertexRectPMF_apply]

/-! ### 6. Non-Degenerate Witness -/

/-- Concrete `2 × 2` straight-through ensemble with west entrance colors `σ = ![1, 2]` and empty
south entrance `τ = ![0, 0]`. -/
def straightThroughTwoByTwo : RectSixVertexWithEntrance 2 2 ![1, 2] ![0, 0] :=
  ⟨{
    cfg := fun _ j ↦ ⟨0, (![1, 2] : Fin 2 → ℕ) j, 0, (![1, 2] : Fin 2 → ℕ) j⟩
    conserves := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
    horiz_consistent := fun _ _ _ ↦ rfl
    vert_consistent := fun _ _ _ ↦ rfl
  }, ⟨fun _ _ ↦ rfl, fun _ i ↦ by fin_cases i <;> rfl⟩⟩

/-- Unfolding lemma for `straightThroughTwoByTwo`. -/
@[simp]
theorem straightThroughTwoByTwo_def :
    straightThroughTwoByTwo =
      ⟨{
        cfg := fun _ j ↦ ⟨0, (![1, 2] : Fin 2 → ℕ) j, 0, (![1, 2] : Fin 2 → ℕ) j⟩
        conserves := fun _ _ ↦ by
          rw [SixVertexArrowConfig.conservesArrows_def]
          exact Or.inl ⟨rfl, rfl⟩
        horiz_consistent := fun _ _ _ ↦ rfl
        vert_consistent := fun _ _ _ ↦ rfl
      }, by
        rw [RectSixVertexEnsemble.hasRectEntranceData_def]
        exact ⟨fun _ _ ↦ rfl, fun _ i ↦ by fin_cases i <;> rfl⟩⟩ := by
  rfl

/-- Unfolding lemma for `straightThroughTwoByTwo`. -/
theorem straightThroughTwoByTwo_cfg (i j : Fin 2) :
    straightThroughTwoByTwo.1.cfg i j =
      ⟨0, (![1, 2] : Fin 2 → ℕ) j, 0, (![1, 2] : Fin 2 → ℕ) j⟩ := by
  rfl

/-- Non-degenerate witness: for `M = 2`, `N = 2`, `σ = ![1, 2]`, `τ = ![0, 0]`, `q = 1/2`,
`x = ![1, 1]`, and `y = ![1/2, 1/2]`, the finite-volume stochastic six-vertex PMF assigns strictly
positive probability `16 / 81 < 1` to `straightThroughTwoByTwo`. -/
theorem exists_nondegenerate_sixVertexRectPMF :
    ∃ (hq0 : (0 : ℝ) ≤ 1 / 2) (hq1 : (1 / 2 : ℝ) ≤ 1)
      (hxy : ∀ (i j : Fin 2),
        0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) j ∧
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) j ≤ 1 ∧
        (1 / 2 : ℝ) * ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) j) ≠ 1),
      sixVertexRectPMF (1 / 2) ![1, 1] ![1 / 2, 1 / 2] ![1, 2] ![0, 0] hq0 hq1 hxy
          straightThroughTwoByTwo = ENNReal.ofReal (16 / 81) := by
  refine ⟨by norm_num, by norm_num, fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · rw [sixVertexRectPMF_apply, rectEnsembleWeight_def]
    have hprod :
        (∏ i : Fin 2, ∏ j : Fin 2,
          sixVertexRWeight (1 / 2 : ℝ)
            ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) j)
            (straightThroughTwoByTwo.1.cfg i j).a
            (straightThroughTwoByTwo.1.cfg i j).b
            (straightThroughTwoByTwo.1.cfg i j).c
            (straightThroughTwoByTwo.1.cfg i j).d) = 16 / 81 := by
      simp only [Fin.prod_univ_two, straightThroughTwoByTwo_cfg, Matrix.cons_val_zero,
        Matrix.cons_val_one, div_one]
      rw [sixVertexRWeight_lt_straight (1 / 2 : ℝ) (1 / 2 : ℝ) (by decide : (0 : ℕ) < 1),
        sixVertexRWeight_lt_straight (1 / 2 : ℝ) (1 / 2 : ℝ) (by decide : (0 : ℕ) < 2)]
      norm_num
    rw [hprod]

end ProbabilityTheory
