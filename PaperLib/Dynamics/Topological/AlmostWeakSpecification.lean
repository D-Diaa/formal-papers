module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

import Mathlib.Algebra.BigOperators.Fin

/-!
# Specification and Almost Weak Specification Properties

This module develops tempered gap functions, the specification property, and the almost weak
specification property (also called tempered specification) for discrete-time dynamical systems on
pseudometric spaces. It proves equivalence between zero-based and positive-integer-start block
formulations, convenience shadowing lemmas for arbitrary block-length sequences, invariance under
uniform equivalences and compact-space topological conjugacies, closure under Cartesian products
for both the product `max` metric and the `ℓ¹` sum metric, realization on the two-sided full shift
`(ℤ → K, Dynamics.twoSidedShift K)` equipped with the dyadically weighted metric
`∑' n : ℤ, dist (x n) (y n) / 2 ^ n.natAbs`, and nontrivial positive and negative witnesses.

## Main declarations

- `Dynamics.IsTemperedGap`: monotonicity and sublinear growth `L n / n → 0` for a gap function
  `L : ℕ → ℕ`, with constant, additive, maximum, domination, and negative (`id`) APIs.
- `Dynamics.HasGapShadowing`: `ε`-shadowing of finitely many orbit segments separated by a given
  gap function `L : ℕ → ℕ`, together with `HasGapShadowing.of_pos_blocks`,
  `HasGapShadowing.shadow_starts`, and `HasGapShadowing.shadow_blocks`.
- `Dynamics.HasSpecification`, `Dynamics.HasAlmostWeakSpecification`: metric specification and
  almost weak specification properties, with `HasSpecification.hasAlmostWeakSpecification`,
  `hasSpecification_iff_exists_gap`, `hasAlmostWeakSpecification_iff_pos_blocks`, and
  `HasAlmostWeakSpecification.shadow_blocks`.
- `Dynamics.hasSpecification_iff_of_uniformEquiv`,
  `Dynamics.hasAlmostWeakSpecification_iff_of_uniformEquiv`,
  `Dynamics.hasSpecification_iff_of_homeomorph_compactSpace`,
  `Dynamics.hasAlmostWeakSpecification_iff_of_homeomorph_compactSpace`: conjugacy invariance under
  uniform equivalences and compact-space homeomorphisms.
- `Dynamics.HasSpecification.prod`, `Dynamics.HasAlmostWeakSpecification.prod`,
  `Dynamics.hasSpecification_prod_sum`, `Dynamics.hasAlmostWeakSpecification_prod_sum`: closure
  under products for both the `max` and `ℓ¹` sum (`Metric.sumProdPseudoMetricSpace`) metrics.
- `Dynamics.shiftWeightedDist`, `Dynamics.shiftWeightedPseudoMetricSpace`,
  `Dynamics.shiftWeightedMetricSpace`, `Dynamics.hasSpecification_twoSidedShift_weighted`,
  `Dynamics.hasAlmostWeakSpecification_twoSidedShift_weighted`: dyadically weighted metric on
  `ℤ → K` inducing the product topology and satisfying specification whenever `K` is bounded.
- `Dynamics.boolDiscreteMetricSpace`, `Dynamics.hasSpecification_twoSidedShift_bool_weighted`,
  `Dynamics.hasAlmostWeakSpecification_twoSidedShift_bool_weighted`,
  `Dynamics.not_hasAlmostWeakSpecification_id`, `Dynamics.not_hasSpecification_id`: nontrivial
  positive and negative witnesses.
-/

@[expose] public section

namespace Dynamics

open Filter
open scoped Topology

/-! ### Tempered gap functions -/

section TemperedGap

/-- A gap function `L : ℕ → ℕ` is tempered if it is nondecreasing and satisfies
`L n / n → 0` as `n → ∞`. -/
def IsTemperedGap (L : ℕ → ℕ) : Prop :=
  Monotone L ∧ Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0)

lemma isTemperedGap_def (L : ℕ → ℕ) :
    IsTemperedGap L = (Monotone L ∧ Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isTemperedGap_iff {L : ℕ → ℕ} :
    IsTemperedGap L ↔ Monotone L ∧ Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

lemma IsTemperedGap.monotone {L : ℕ → ℕ} (h : IsTemperedGap L) : Monotone L := h.1

lemma IsTemperedGap.tendsto_div {L : ℕ → ℕ} (h : IsTemperedGap L) :
    Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0) := h.2

/-- Every constant gap function `fun _ ↦ c` is tempered. -/
theorem isTemperedGap_const (c : ℕ) : IsTemperedGap (fun _ : ℕ ↦ c) :=
  ⟨monotone_const, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

/-- The pointwise sum of two tempered gap functions is tempered. -/
theorem IsTemperedGap.add {L₁ L₂ : ℕ → ℕ} (h₁ : IsTemperedGap L₁) (h₂ : IsTemperedGap L₂) :
    IsTemperedGap (fun n ↦ L₁ n + L₂ n) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  have hsum : Tendsto (fun n : ℕ ↦ (L₁ n : ℝ) / (n : ℝ) + (L₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using h₁.2.add h₂.2
  refine hsum.congr fun n ↦ ?_
  rw [Nat.cast_add, add_div]

/-- The pointwise maximum of two tempered gap functions is tempered. -/
theorem IsTemperedGap.max {L₁ L₂ : ℕ → ℕ} (h₁ : IsTemperedGap L₁) (h₂ : IsTemperedGap L₂) :
    IsTemperedGap (fun n ↦ Max.max (L₁ n) (L₂ n)) := by
  refine ⟨fun _ _ hab ↦ max_le_max (h₁.1 hab) (h₂.1 hab), ?_⟩
  have hmax :
      Tendsto (fun n : ℕ ↦ Max.max ((L₁ n : ℝ) / (n : ℝ)) ((L₂ n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa only [max_self] using h₁.2.max h₂.2
  refine hmax.congr fun n ↦ ?_
  rw [Nat.cast_max]
  rcases le_total (L₁ n) (L₂ n) with h | h
  · have h' : (L₁ n : ℝ) ≤ (L₂ n : ℝ) := Nat.cast_le.mpr h
    rw [max_eq_right h', max_eq_right (div_le_div_of_nonneg_right h' (Nat.cast_nonneg n))]
  · have h' : (L₂ n : ℝ) ≤ (L₁ n : ℝ) := Nat.cast_le.mpr h
    rw [max_eq_left h', max_eq_left (div_le_div_of_nonneg_right h' (Nat.cast_nonneg n))]

/-- Any nondecreasing function bounded above by a tempered gap function is tempered. -/
theorem IsTemperedGap.of_le {L₁ L₂ : ℕ → ℕ} (hmono : Monotone L₁) (hle : ∀ n, L₁ n ≤ L₂ n)
    (h₂ : IsTemperedGap L₂) : IsTemperedGap L₁ :=
  ⟨hmono, squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle n)) (Nat.cast_nonneg _)) h₂.2⟩

/-- **Negative witness**: the identity function `id : ℕ → ℕ` is not a tempered gap function. -/
theorem not_isTemperedGap_id : ¬ IsTemperedGap id := by
  intro h
  have h1 : Tendsto (fun n : ℕ ↦ ((id n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [id_eq, div_self (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h.2 h1
  norm_num at h01

end TemperedGap

/-! ### Gap shadowing, specification, and almost weak specification -/

section SpecificationDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Orbit-segment `ε`-shadowing for `f : X → X` with gap function `L : ℕ → ℕ`: every finite
collection of orbit segments `(x j)` on disjoint integer intervals `[a j, b j]` whose consecutive
gaps satisfy `b j < a (j + 1)` and `b j + L (b (j + 1) - a (j + 1)) ≤ a (j + 1)` is `ε`-shadowed
by a single point `y : X`. -/
def HasGapShadowing (f : X → X) (ε : ℝ) (L : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
    (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
    ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j → dist (f^[i] y) (f^[i - a j] (x j)) < ε

lemma hasGapShadowing_def (f : X → X) (ε : ℝ) (L : ℕ → ℕ) :
    HasGapShadowing f ε L =
      (∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε) := rfl

@[simp, grind =]
lemma hasGapShadowing_iff {f : X → X} {ε : ℝ} {L : ℕ → ℕ} :
    HasGapShadowing f ε L ↔
      ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε := Iff.rfl

/-- Increasing the tolerance `ε` preserves `HasGapShadowing`. -/
lemma HasGapShadowing.mono_eps {f : X → X} {ε₁ ε₂ : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f ε₁ L) (hε : ε₁ ≤ ε₂) : HasGapShadowing f ε₂ L :=
  fun k hk x a b hab hgap ↦ let ⟨y, hy⟩ := h k hk x a b hab hgap
    ⟨y, fun j i hi1 hi2 ↦ lt_of_lt_of_le (hy j i hi1 hi2) hε⟩

/-- Enlarging the gap function `L` preserves `HasGapShadowing`. -/
lemma HasGapShadowing.mono_gap {f : X → X} {ε : ℝ} {L₁ L₂ : ℕ → ℕ}
    (h : HasGapShadowing f ε L₁) (hL : ∀ n, L₁ n ≤ L₂ n) : HasGapShadowing f ε L₂ :=
  fun k hk x a b hab hgap ↦ h k hk x a b hab fun j hj ↦
    ⟨(hgap j hj).1, le_trans (Nat.add_le_add_left (hL _) _) (hgap j hj).2⟩

/-- Positive-integer-start gap shadowing (`1 ≤ a ⟨0, hk⟩`) implies zero-based `HasGapShadowing`
without any extra assumption on `f`: shifting all endpoints up by `1` and replacing the shadowing
point `y₀` by `f y₀` absorbs the shift. -/
theorem HasGapShadowing.of_pos_blocks {f : X → X} {ε : ℝ} {L : ℕ → ℕ}
    (hpos : ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ), 1 ≤ a ⟨0, hk⟩ →
      (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
      ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
        dist (f^[i] y) (f^[i - a j] (x j)) < ε) : HasGapShadowing f ε L := by
  intro k hk x a b hab hgap
  let a' : Fin k → ℕ := fun j ↦ a j + 1
  let b' : Fin k → ℕ := fun j ↦ b j + 1
  obtain ⟨y₀, hy₀⟩ := hpos k hk x a' b' (Nat.le_add_left 1 _)
    (fun j ↦ Nat.add_le_add_right (hab j) 1) (fun j hj ↦ by
      have h1 := (hgap j hj).1; have h2 := (hgap j hj).2
      have hsub : b' ⟨j + 1, hj⟩ - a' ⟨j + 1, hj⟩ = b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩ := by
        dsimp only [a', b']; omega
      refine ⟨by dsimp only [a', b']; omega, ?_⟩
      rw [hsub]; dsimp only [a', b']; omega)
  refine ⟨f y₀, fun j i hi1 hi2 ↦ ?_⟩
  have hstep := hy₀ j (i + 1) (Nat.add_le_add_right hi1 1) (Nat.add_le_add_right hi2 1)
  have hsub : i + 1 - a' j = i - a j := by dsimp only [a']; omega
  rw [hsub, Function.iterate_succ_apply] at hstep
  exact hstep

/-- Convenience shadowing theorem for arbitrary start times `s : Fin k → ℕ` and positive block
lengths `n : Fin k → ℕ` whose consecutive gaps satisfy `s j + n j + L (n (j + 1)) ≤ s (j + 1)`. -/
theorem HasGapShadowing.shadow_starts {f : X → X} {ε : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f ε L) (hL : Monotone L) {k : ℕ} (hk : 0 < k)
    (x : Fin k → X) (s n : Fin k → ℕ) (hn : ∀ j : Fin k, 0 < n j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      s ⟨j, Nat.lt_of_succ_lt hj⟩ + n ⟨j, Nat.lt_of_succ_lt hj⟩ + L (n ⟨j + 1, hj⟩) ≤
        s ⟨j + 1, hj⟩) :
    ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j → dist (f^[r] (f^[s j] y)) (f^[r] (x j)) < ε := by
  let a : Fin k → ℕ := s
  let b : Fin k → ℕ := fun j ↦ s j + n j - 1
  obtain ⟨y, hy⟩ := h k hk x a b (fun j ↦ by have := hn j; dsimp only [a, b]; omega) (fun j hj ↦ by
    have hnj := hn ⟨j, Nat.lt_of_succ_lt hj⟩; have hnj1 := hn ⟨j + 1, hj⟩; have hg := hgap j hj
    have hmono : L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ L (n ⟨j + 1, hj⟩) :=
      hL (by dsimp only [a, b]; omega)
    dsimp only [a, b] at hmono ⊢; exact ⟨by omega, by omega⟩)
  refine ⟨y, fun j r hr ↦ ?_⟩
  have hnj := hn j
  have hstep := hy j (s j + r) (Nat.le_add_right _ _) (by dsimp only [b]; omega)
  have hsub : s j + r - a j = r := by dsimp only [a]; omega
  rw [hsub, add_comm, Function.iterate_add_apply] at hstep; exact hstep

/-- Convenience shadowing theorem for positive block lengths `n : Fin k → ℕ` and explicit gap
lengths `g : Fin (k - 1) → ℕ` satisfying `L (n (j + 1)) ≤ g j`: produces `y : X` shadowing each
orbit segment `x j` on `n j` steps starting at the cumulative offset `∑ i < j, (n i + g i)`. -/
theorem HasGapShadowing.shadow_blocks {f : X → X} {ε : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f ε L) (hL : Monotone L) {k : ℕ} (hk : 0 < k)
    (x : Fin k → X) (n : Fin k → ℕ) (g : Fin (k - 1) → ℕ) (hn : ∀ j : Fin k, 0 < n j)
    (hg : ∀ j : Fin (k - 1), L (n ⟨j.1 + 1, by omega⟩) ≤ g j) :
    ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j →
      dist (f^[r] (f^[∑ i : Fin j.1, (n ⟨i.1, by omega⟩ + g ⟨i.1, by omega⟩)] y))
        (f^[r] (x j)) < ε := by
  let s : Fin k → ℕ := fun j ↦ ∑ i : Fin j.1, (n ⟨i.1, by omega⟩ + g ⟨i.1, by omega⟩)
  refine h.shadow_starts hL hk x s n hn fun j hj ↦ ?_
  have hs_succ : s ⟨j + 1, hj⟩ =
      s ⟨j, Nat.lt_of_succ_lt hj⟩ + (n ⟨j, Nat.lt_of_succ_lt hj⟩ + g ⟨j, by omega⟩) := by
    dsimp only [s]; rw [Fin.sum_univ_castSucc]; rfl
  have hgj : L (n ⟨j + 1, hj⟩) ≤ g ⟨j, by omega⟩ := hg ⟨j, by omega⟩
  omega

/-- The specification property for `f : X → X` on a pseudometric space: for every `ε > 0`, there
exists a constant gap length `M : ℕ` achieving `HasGapShadowing f ε (fun _ ↦ M)`. -/
def HasSpecification (f : X → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, HasGapShadowing f ε (fun _ ↦ M)

lemma hasSpecification_def (f : X → X) :
    HasSpecification f = (∀ ε > 0, ∃ M : ℕ, HasGapShadowing f ε (fun _ ↦ M)) := rfl

@[simp, grind =]
lemma hasSpecification_iff {f : X → X} :
    HasSpecification f ↔ ∀ ε > 0, ∃ M : ℕ, HasGapShadowing f ε (fun _ ↦ M) := Iff.rfl

/-- Equivalence of `HasSpecification` with the formulation requiring only `b j + M ≤ a (j + 1)`
(without the separate strict inequality `b j < a (j + 1)`). -/
theorem hasSpecification_iff_exists_gap {f : X → X} :
    HasSpecification f ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h ε hε
    refine ⟨max M 1, fun k hk x a b hab hgap ↦ hM k hk x a b hab fun j hj ↦ ?_⟩
    have hg := hgap j hj; dsimp only; exact ⟨by omega, by omega⟩
  · obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, fun k hk x a b hab hgap ↦ hM k hk x a b hab fun j hj ↦ (hgap j hj).2⟩

/-- Positive-integer-start specification implies `HasSpecification`. -/
theorem HasSpecification.of_pos_blocks {f : X → X}
    (hpos : ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ),
      1 ≤ a ⟨0, hk⟩ → (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
      ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
        dist (f^[i] y) (f^[i - a j] (x j)) < ε) : HasSpecification f := fun ε hε ↦
  let ⟨M, hM⟩ := hpos ε hε; ⟨M, HasGapShadowing.of_pos_blocks hM⟩

/-- The almost weak specification property (tempered specification) for `f : X → X` on a
pseudometric space: for every `ε > 0`, there exists a tempered gap function `L : ℕ → ℕ` achieving
`HasGapShadowing f ε L`. -/
def HasAlmostWeakSpecification (f : X → X) : Prop :=
  ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧ HasGapShadowing f ε L

lemma hasAlmostWeakSpecification_def (f : X → X) :
    HasAlmostWeakSpecification f =
      (∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧ HasGapShadowing f ε L) := rfl

@[simp, grind =]
lemma hasAlmostWeakSpecification_iff {f : X → X} :
    HasAlmostWeakSpecification f ↔
      ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧ HasGapShadowing f ε L := Iff.rfl

/-- Every map with the specification property satisfies the almost weak specification property. -/
theorem HasSpecification.hasAlmostWeakSpecification {f : X → X} (h : HasSpecification f) :
    HasAlmostWeakSpecification f := fun ε hε ↦
  let ⟨M, hM⟩ := h ε hε; ⟨fun _ ↦ M, isTemperedGap_const M, hM⟩

/-- Positive-integer-start almost weak specification implies zero-based
`HasAlmostWeakSpecification`. -/
theorem HasAlmostWeakSpecification.of_pos_blocks {f : X → X}
    (hpos : ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧
      ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ), 1 ≤ a ⟨0, hk⟩ →
        (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε) : HasAlmostWeakSpecification f := fun ε hε ↦
  let ⟨L, hL, hshad⟩ := hpos ε hε; ⟨L, hL, HasGapShadowing.of_pos_blocks hshad⟩

/-- Equivalence between zero-based `HasAlmostWeakSpecification` and the positive-integer-start
formulation (`1 ≤ a ⟨0, hk⟩`). -/
theorem hasAlmostWeakSpecification_iff_pos_blocks {f : X → X} :
    HasAlmostWeakSpecification f ↔
      ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧
        ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ), 1 ≤ a ⟨0, hk⟩ →
          (∀ j : Fin k, a j ≤ b j) →
          (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
            b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
          ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
            dist (f^[i] y) (f^[i - a j] (x j)) < ε :=
  ⟨fun h ε hε ↦ let ⟨L, hL, hshad⟩ := h ε hε
      ⟨L, hL, fun k hk x a b _ hab hgap ↦ hshad k hk x a b hab hgap⟩,
    HasAlmostWeakSpecification.of_pos_blocks⟩

/-- Convenience start-time shadowing extraction from `HasAlmostWeakSpecification`. -/
theorem HasAlmostWeakSpecification.shadow_starts {f : X → X} (h : HasAlmostWeakSpecification f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ → ℕ, IsTemperedGap L ∧
      ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (s n : Fin k → ℕ),
        (∀ j : Fin k, 0 < n j) →
        (∀ (j : ℕ) (hj : j + 1 < k),
          s ⟨j, Nat.lt_of_succ_lt hj⟩ + n ⟨j, Nat.lt_of_succ_lt hj⟩ + L (n ⟨j + 1, hj⟩) ≤
            s ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j →
          dist (f^[r] (f^[s j] y)) (f^[r] (x j)) < ε :=
  let ⟨L, hL, hshad⟩ := h ε hε
  ⟨L, hL, fun _ hk x s n hn hgap ↦ hshad.shadow_starts hL.1 hk x s n hn hgap⟩

/-- Convenience block-length shadowing extraction from `HasAlmostWeakSpecification`: given `ε > 0`,
produces a tempered gap function `L` shadowing arbitrary positive block lengths `n : Fin k → ℕ`
and gaps `g : Fin (k - 1) → ℕ` with `L (n (j + 1)) ≤ g j`. -/
theorem HasAlmostWeakSpecification.shadow_blocks {f : X → X} (h : HasAlmostWeakSpecification f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ → ℕ, IsTemperedGap L ∧
      ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (n : Fin k → ℕ) (g : Fin (k - 1) → ℕ),
        (∀ j : Fin k, 0 < n j) →
        (∀ j : Fin (k - 1), L (n ⟨j.1 + 1, by omega⟩) ≤ g j) →
        ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j →
          dist (f^[r] (f^[∑ i : Fin j.1, (n ⟨i.1, by omega⟩ + g ⟨i.1, by omega⟩)] y))
            (f^[r] (x j)) < ε :=
  let ⟨L, hL, hshad⟩ := h ε hε
  ⟨L, hL, fun _ hk x n g hn hg ↦ hshad.shadow_blocks hL.1 hk x n g hn hg⟩

end SpecificationDefs

/-! ### Uniform conjugacy invariance and product closure -/

section ConjugacyAndProducts

private lemma semiconj_symm_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    Function.Semiconj e.symm g f := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma hasGapShadowing_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) {ε δ : ℝ} {L : ℕ → ℕ}
    (huc : ∀ u v : X, dist u v < δ → dist (e u) (e v) < ε)
    (hf : HasGapShadowing f δ L) : HasGapShadowing g ε L := by
  intro k hk yPts a b hab hgap
  obtain ⟨x₀, hx₀⟩ := hf k hk (fun j ↦ e.symm (yPts j)) a b hab hgap
  refine ⟨e x₀, fun j i hi1 hi2 ↦ ?_⟩
  have h1 : e (f^[i] x₀) = g^[i] (e x₀) := hconj.iterate_right i x₀
  have h2 : e (f^[i - a j] (e.symm (yPts j))) = g^[i - a j] (yPts j) := by
    rw [hconj.iterate_right (i - a j) (e.symm (yPts j)), e.apply_symm_apply]
  rw [← h1, ← h2]
  exact huc _ _ (hx₀ j i hi1 hi2)

private lemma hasSpecification_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) (hf : HasSpecification f) : HasSpecification g := fun ε hε ↦
  let ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
  let ⟨M, hM⟩ := hf δ hδ
  ⟨M, hasGapShadowing_of_uniformEquiv hconj (fun _ _ h ↦ huc h) hM⟩

/-- The specification property is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`.
-/
theorem hasSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    HasSpecification f ↔ HasSpecification g :=
  ⟨hasSpecification_of_uniformEquiv_left hconj,
    hasSpecification_of_uniformEquiv_left (e := e.symm) (semiconj_symm_of_uniformEquiv hconj)⟩

private lemma hasAlmostWeakSpecification_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) (hf : HasAlmostWeakSpecification f) :
    HasAlmostWeakSpecification g := fun ε hε ↦
  let ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
  let ⟨L, hL, hshad⟩ := hf δ hδ
  ⟨L, hL, hasGapShadowing_of_uniformEquiv hconj (fun _ _ h ↦ huc h) hshad⟩

/-- The almost weak specification property is invariant under conjugacy by a uniform equivalence
`e : X ≃ᵤ Y`. -/
theorem hasAlmostWeakSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    HasAlmostWeakSpecification f ↔ HasAlmostWeakSpecification g :=
  ⟨hasAlmostWeakSpecification_of_uniformEquiv_left hconj,
    hasAlmostWeakSpecification_of_uniformEquiv_left (e := e.symm)
      (semiconj_symm_of_uniformEquiv hconj)⟩

private def homeomorphUniformEquivOfCompact {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (h : X ≃ₜ Y) : X ≃ᵤ Y where
  toEquiv := h.toEquiv
  uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
  uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous

/-- On compact pseudometric spaces, the specification property is invariant under conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem hasSpecification_iff_of_homeomorph_compactSpace {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) : HasSpecification f ↔ HasSpecification g :=
  hasSpecification_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

/-- On compact pseudometric spaces, the almost weak specification property is invariant under
conjugacy by a homeomorphism `h : X ≃ₜ Y`. -/
theorem hasAlmostWeakSpecification_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y}
    {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) :
    HasAlmostWeakSpecification f ↔ HasAlmostWeakSpecification g :=
  hasAlmostWeakSpecification_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

private lemma prod_map_iterate_apply {X Y : Type*} (f : X → X) (g : Y → Y) (n : ℕ) (p : X × Y) :
    (Prod.map f g)^[n] p = (f^[n] p.1, g^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih]; rfl

/-- Gap shadowing on `X` and `Y` implies gap shadowing for `Prod.map f g` on `X × Y` (with the
product `max` metric) with gap function `fun n ↦ max (L₁ n) (L₂ n)`. -/
theorem HasGapShadowing.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} {ε : ℝ} {L₁ L₂ : ℕ → ℕ}
    (hf : HasGapShadowing f ε L₁) (hg : HasGapShadowing g ε L₂) :
    HasGapShadowing (Prod.map f g) ε (fun n ↦ max (L₁ n) (L₂ n)) := by
  intro k hk p a b hab hgap
  obtain ⟨y₁, hy₁⟩ := hf k hk (fun j ↦ (p j).1) a b hab fun j hj ↦
    ⟨(hgap j hj).1, le_trans (Nat.add_le_add_left (le_max_left _ _) _) (hgap j hj).2⟩
  obtain ⟨y₂, hy₂⟩ := hg k hk (fun j ↦ (p j).2) a b hab fun j hj ↦
    ⟨(hgap j hj).1, le_trans (Nat.add_le_add_left (le_max_right _ _) _) (hgap j hj).2⟩
  refine ⟨(y₁, y₂), fun j i hi1 hi2 ↦ ?_⟩
  rw [prod_map_iterate_apply, prod_map_iterate_apply, Prod.dist_eq]
  exact max_lt (hy₁ j i hi1 hi2) (hy₂ j i hi1 hi2)

/-- Product closure of `HasSpecification` on `X × Y` equipped with the product `max` metric. -/
theorem HasSpecification.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasSpecification f) (hg : HasSpecification g) :
    HasSpecification (Prod.map f g) := fun ε hε ↦
  let ⟨M₁, hM₁⟩ := hf ε hε
  let ⟨M₂, hM₂⟩ := hg ε hε
  ⟨max M₁ M₂, hM₁.prod hM₂⟩

/-- Product closure of `HasAlmostWeakSpecification` on `X × Y` equipped with the product `max`
metric. -/
theorem HasAlmostWeakSpecification.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasAlmostWeakSpecification f)
    (hg : HasAlmostWeakSpecification g) :
    HasAlmostWeakSpecification (Prod.map f g) := fun ε hε ↦
  let ⟨L₁, hL₁, hshad₁⟩ := hf ε hε
  let ⟨L₂, hL₂, hshad₂⟩ := hg ε hε
  ⟨fun n ↦ max (L₁ n) (L₂ n), hL₁.max hL₂, hshad₁.prod hshad₂⟩

/-- Product closure of `HasSpecification` on `X × Y` equipped with the `ℓ¹` sum pseudometric
`Metric.sumProdPseudoMetricSpace X Y`. -/
theorem hasSpecification_prod_sum {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasSpecification f) (hg : HasSpecification g) :
    @HasSpecification (X × Y) (Metric.sumProdPseudoMetricSpace X Y) (Prod.map f g) :=
  (@hasSpecification_iff_of_uniformEquiv _ _ Prod.pseudoMetricSpaceMax
    (Metric.sumProdPseudoMetricSpace X Y) (UniformEquiv.refl (X × Y))
    (Prod.map f g) (Prod.map f g) (fun _ ↦ rfl)).mp (hf.prod hg)

/-- Product closure of `HasAlmostWeakSpecification` on `X × Y` equipped with the `ℓ¹` sum
pseudometric `Metric.sumProdPseudoMetricSpace X Y`. -/
theorem hasAlmostWeakSpecification_prod_sum {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → X} {g : Y → Y} (hf : HasAlmostWeakSpecification f)
    (hg : HasAlmostWeakSpecification g) :
    @HasAlmostWeakSpecification (X × Y) (Metric.sumProdPseudoMetricSpace X Y) (Prod.map f g) :=
  (@hasAlmostWeakSpecification_iff_of_uniformEquiv _ _ Prod.pseudoMetricSpaceMax
    (Metric.sumProdPseudoMetricSpace X Y) (UniformEquiv.refl (X × Y))
    (Prod.map f g) (Prod.map f g) (fun _ ↦ rfl)).mp (hf.prod hg)

end ConjugacyAndProducts

/-! ### Dyadically weighted metric on the two-sided full shift `ℤ → K` -/

section WeightedShift

/-- Dyadically weighted distance on `ℤ → K`:
`∑' n : ℤ, dist (x n) (y n) / 2 ^ n.natAbs`. -/
noncomputable def shiftWeightedDist {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) : ℝ :=
  ∑' n : ℤ, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs

lemma shiftWeightedDist_def {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) :
    shiftWeightedDist x y = ∑' n : ℤ, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs := rfl

lemma shiftWeightedDist_nonneg {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) :
    0 ≤ shiftWeightedDist x y :=
  tsum_nonneg fun _ ↦ div_nonneg dist_nonneg (by positivity)

@[simp, grind =]
lemma shiftWeightedDist_self {K : Type*} [PseudoMetricSpace K] (x : ℤ → K) :
    shiftWeightedDist x x = 0 := by
  simp only [shiftWeightedDist, dist_self, zero_div, tsum_zero]

lemma shiftWeightedDist_comm {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) :
    shiftWeightedDist x y = shiftWeightedDist y x := by
  simp only [shiftWeightedDist, dist_comm]

private lemma hasSum_inv_two_pow_nat : HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) 2 := by
  simpa only [one_div, inv_pow] using hasSum_geometric_two

private lemma natAbs_neg_natCast_add_one (n : ℕ) : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega

private lemma summable_inv_two_pow_int :
    Summable (fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable

private lemma summable_ite_of_nonneg {ι : Type*} {p : ι → Prop} [DecidablePred p] {f : ι → ℝ}
    (hf : Summable f) (hnn : ∀ i, 0 ≤ f i) : Summable (fun i ↦ if p i then f i else 0) :=
  hf.of_nonneg_of_le (fun i ↦ by split_ifs <;> first | exact hnn i | exact le_rfl)
    (fun i ↦ by split_ifs <;> first | exact le_rfl | exact hnn i)

private lemma tsum_inv_two_pow_int : (∑' n : ℤ, (1 : ℝ) / (2 : ℝ) ^ n.natAbs) = 3 := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable
  have hneg : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) := by
    simp only [natAbs_neg_natCast_add_one]
    exact (summable_nat_add_iff 1).mpr hasSum_inv_two_pow_nat.summable
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) hnat hneg]
  have h1 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) = 2 := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.tsum_eq
  have h2 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) = 1 := by
    have hshift : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
      funext n; rw [natAbs_neg_natCast_add_one, pow_succ']; ring
    rw [hshift, tsum_mul_left, hasSum_inv_two_pow_nat.tsum_eq]; norm_num
  rw [h1, h2]; norm_num

private lemma tsum_inv_two_pow_tail_nat (N : ℕ) :
    (∑' n : ℕ, if N < n then (1 : ℝ) / (2 : ℝ) ^ n else 0) = 1 / (2 : ℝ) ^ N := by
  have hsum : Summable (fun n : ℕ ↦ if N < n then (1 : ℝ) / (2 : ℝ) ^ n else 0) :=
    summable_ite_of_nonneg hasSum_inv_two_pow_nat.summable fun _ ↦ by positivity
  have hadd := hsum.sum_add_tsum_nat_add (N + 1)
  have hzero : (∑ i ∈ Finset.range (N + 1), if N < i then (1 : ℝ) / (2 : ℝ) ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by rw [Finset.mem_range] at hi; omega)
  rw [hzero, zero_add] at hadd; rw [← hadd]
  have hcongr : (fun i : ℕ ↦ if N < i + (N + 1) then (1 : ℝ) / (2 : ℝ) ^ (i + (N + 1)) else 0) =
      fun i : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) * ((1 : ℝ) / (2 : ℝ) ^ i) := by
    funext i; rw [ite_eq_left (by omega), pow_add]; ring
  rw [hcongr, tsum_mul_left, hasSum_inv_two_pow_nat.tsum_eq, pow_succ]; ring

private lemma tsum_inv_two_pow_tail (N : ℕ) :
    (∑' n : ℤ, if N < n.natAbs then (1 : ℝ) / (2 : ℝ) ^ n.natAbs else 0) = 2 / (2 : ℝ) ^ N := by
  let g : ℤ → ℝ := fun n ↦ if N < n.natAbs then (1 : ℝ) / (2 : ℝ) ^ n.natAbs else 0
  have hsub : Summable g := summable_ite_of_nonneg summable_inv_two_pow_int fun _ ↦ by positivity
  have hnat : Summable (fun n : ℕ ↦ g n) := (summable_int_iff_summable_nat_and_neg.mp hsub).1
  have hnat' : Summable (fun n : ℕ ↦ if N < n then (1 : ℝ) / (2 : ℝ) ^ n else 0) := by
    simpa only [g, Int.natAbs_natCast] using hnat
  have hshift : (fun n : ℕ ↦ g (-((n : ℤ) + 1))) =
      fun n : ℕ ↦ if N < n + 1 then (1 : ℝ) / (2 : ℝ) ^ (n + 1) else 0 := by
    funext n; simp only [g, natAbs_neg_natCast_add_one]
  have hneg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) := by
    rw [hshift]; exact (summable_nat_add_iff 1).mpr hnat'
  change (∑' n : ℤ, g n) = 2 / (2 : ℝ) ^ N
  rw [tsum_of_nat_of_neg_add_one (f := g) hnat hneg]
  have h1 : (∑' n : ℕ, g n) = 1 / (2 : ℝ) ^ N := by
    simpa only [g, Int.natAbs_natCast] using tsum_inv_two_pow_tail_nat N
  have h2 : (∑' n : ℕ, g (-((n : ℤ) + 1))) = 1 / (2 : ℝ) ^ N := by
    rw [hshift]
    have hsplit := hnat'.sum_add_tsum_nat_add 1
    have h0 : (∑ i ∈ Finset.range 1, if N < i then (1 : ℝ) / (2 : ℝ) ^ i else 0) = 0 := by
      simp only [Finset.range_one, Finset.sum_singleton, not_lt_zero, ↓reduceIte]
    rw [h0, zero_add] at hsplit; exact hsplit.trans (tsum_inv_two_pow_tail_nat N)
  rw [h1, h2]; ring

private lemma exists_nat_diam_tail_lt (K : Type*) [PseudoMetricSpace K] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) < ε := by
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmul : Tendsto (fun N : ℕ ↦ (Metric.diam (Set.univ : Set K) * 2) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeom.const_mul (Metric.diam (Set.univ : Set K) * 2)
  have htend : Tendsto (fun N : ℕ ↦ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N))
      atTop (𝓝 0) := hmul.congr fun N ↦ by rw [one_div, inv_pow]; ring
  exact ((tendsto_order.mp htend).2 ε hε).exists

section WeightedShiftProps

variable {K : Type*} [PseudoMetricSpace K] [BoundedSpace K]

private lemma dist_div_two_pow_le_diam_mul (x y : ℤ → K) (n : ℤ) :
    dist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤
      Metric.diam (Set.univ : Set K) * ((1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
  have hd : dist (x n) (y n) ≤ Metric.diam (Set.univ : Set K) :=
    Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _)
  calc dist (x n) (y n) / (2 : ℝ) ^ n.natAbs
      ≤ Metric.diam (Set.univ : Set K) / (2 : ℝ) ^ n.natAbs :=
        div_le_div_of_nonneg_right hd (by positivity)
    _ = Metric.diam (Set.univ : Set K) * (1 / (2 : ℝ) ^ n.natAbs) := by ring

/-- On a bounded pseudometric space `K`, the weighted series defining `Dynamics.shiftWeightedDist`
is summable for every `x, y : ℤ → K`. -/
theorem shiftWeightedDist_summable (x y : ℤ → K) :
    Summable (fun n : ℤ ↦ dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) :=
  (summable_inv_two_pow_int.mul_left (Metric.diam (Set.univ : Set K))).of_nonneg_of_le
    (fun _ ↦ div_nonneg dist_nonneg (by positivity)) (dist_div_two_pow_le_diam_mul x y)

/-- `Dynamics.shiftWeightedDist` satisfies the triangle inequality on bounded pseudometric spaces.
-/
theorem shiftWeightedDist_triangle (x y z : ℤ → K) :
    shiftWeightedDist x z ≤ shiftWeightedDist x y + shiftWeightedDist y z := by
  rw [shiftWeightedDist_def, shiftWeightedDist_def, shiftWeightedDist_def,
    ← (shiftWeightedDist_summable x y).tsum_add (shiftWeightedDist_summable y z)]
  refine (shiftWeightedDist_summable x z).tsum_le_tsum (fun n ↦ ?_)
    ((shiftWeightedDist_summable x y).add (shiftWeightedDist_summable y z))
  rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle (x n) (y n) (z n)) (by positivity)

/-- Each weighted coordinate term is bounded above by `Dynamics.shiftWeightedDist`. -/
theorem div_two_pow_le_shiftWeightedDist (x y : ℤ → K) (n : ℤ) :
    dist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤ shiftWeightedDist x y :=
  (shiftWeightedDist_summable x y).le_tsum n (fun _ _ ↦ div_nonneg dist_nonneg (by positivity))

/-- Global upper bound `shiftWeightedDist x y ≤ 3 * Metric.diam Set.univ`. -/
theorem shiftWeightedDist_le_diam (x y : ℤ → K) :
    shiftWeightedDist x y ≤ 3 * Metric.diam (Set.univ : Set K) := by
  calc shiftWeightedDist x y
      ≤ ∑' n : ℤ, Metric.diam (Set.univ : Set K) * ((1 : ℝ) / (2 : ℝ) ^ n.natAbs) :=
        (shiftWeightedDist_summable x y).tsum_le_tsum (dist_div_two_pow_le_diam_mul x y)
          (summable_inv_two_pow_int.mul_left _)
    _ = Metric.diam (Set.univ : Set K) * ∑' n : ℤ, (1 : ℝ) / (2 : ℝ) ^ n.natAbs := tsum_mul_left
    _ = 3 * Metric.diam (Set.univ : Set K) := by rw [tsum_inv_two_pow_int]; ring

/-- Splitting bound on `Dynamics.shiftWeightedDist` into the central window `[-N, N]` plus the
geometric tail `Metric.diam Set.univ * (2 / 2 ^ N)`. -/
theorem shiftWeightedDist_le_sum_Icc_add_tail (x y : ℤ → K) (N : ℕ) :
    shiftWeightedDist x y ≤
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) +
        Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) := by
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsplit := (shiftWeightedDist_summable x y).sum_add_tsum_compl (s := S)
  rw [shiftWeightedDist_def, ← hsplit]; refine add_le_add le_rfl ?_
  have htail_sum :
      Summable (fun n : ℤ ↦ if N < n.natAbs then (1 : ℝ) / (2 : ℝ) ^ n.natAbs else 0) :=
    summable_ite_of_nonneg summable_inv_two_pow_int fun _ ↦ by positivity
  have hcompl_eq :
      (∑' n : ↑((S : Set ℤ)ᶜ), dist (x n) (y n) / (2 : ℝ) ^ n.1.natAbs) =
        ∑' n : ℤ, if N < n.natAbs then dist (x n) (y n) / (2 : ℝ) ^ n.natAbs else 0 := by
    rw [tsum_subtype ((S : Set ℤ)ᶜ) (fun n : ℤ ↦ dist (x n) (y n) / (2 : ℝ) ^ n.natAbs)]
    refine tsum_congr fun n ↦ ?_
    have hmem : n ∈ ((S : Set ℤ)ᶜ) ↔ N < n.natAbs := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_Icc]; omega
    by_cases hn : N < n.natAbs
    · rw [ite_eq_left hn, Set.indicator_of_mem (hmem.mpr hn)]
    · rw [ite_eq_right hn, Set.indicator_of_notMem (mt hmem.mp hn)]
  rw [hcompl_eq, ← tsum_inv_two_pow_tail N, ← tsum_mul_left]
  refine (summable_ite_of_nonneg (shiftWeightedDist_summable x y)
      fun _ ↦ div_nonneg dist_nonneg (by positivity)).tsum_le_tsum
    (fun n ↦ by split_ifs <;> first | exact dist_div_two_pow_le_diam_mul x y n | simp)
    (htail_sum.mul_left _)

/-- If `x` and `y` agree on all coordinates `n : ℤ` with `n.natAbs ≤ N`, then
`shiftWeightedDist x y ≤ Metric.diam Set.univ * (2 / 2 ^ N)`. -/
theorem shiftWeightedDist_le_of_eq_on_Icc {x y : ℤ → K} {N : ℕ}
    (heq : ∀ n : ℤ, n.natAbs ≤ N → x n = y n) :
    shiftWeightedDist x y ≤ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) := by
  have hsum0 :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; rw [heq n (by omega), dist_self, zero_div]
  simpa only [hsum0, zero_add] using shiftWeightedDist_le_sum_Icc_add_tail x y N

/-- Characterization of open sets in the product topology on `ℤ → K` via
`Dynamics.shiftWeightedDist`. -/
theorem isOpen_pi_iff_shiftWeightedDist (s : Set (ℤ → K)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, shiftWeightedDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩
  · rw [isOpen_pi_iff] at hs; obtain ⟨I, u, hu, hsub⟩ := hs x hx
    choose r hr using fun i (hi : i ∈ I) ↦ Metric.isOpen_iff.mp (hu i hi).1 (x i) (hu i hi).2
    classical
    let δ : ℤ → ℝ := fun i ↦ if hi : i ∈ I then r i hi / (2 : ℝ) ^ i.natAbs else 1
    by_cases hI : I.Nonempty
    · refine ⟨I.inf' hI δ, (Finset.lt_inf'_iff hI).mpr fun i hi ↦ ?_, fun y hy ↦ hsub fun i hi ↦ ?_⟩
      · simp only [δ, dite_eq_left hi]; exact div_pos (hr i hi).1 (by positivity)
      · have hle : I.inf' hI δ ≤ r i hi / (2 : ℝ) ^ i.natAbs := by
          have h := Finset.inf'_le δ hi
          have hδ : δ i = r i hi / (2 : ℝ) ^ i.natAbs := dite_eq_left hi
          rwa [hδ] at h
        have hterm : dist (x i) (y i) / (2 : ℝ) ^ i.natAbs < r i hi / (2 : ℝ) ^ i.natAbs :=
          lt_of_le_of_lt (div_two_pow_le_shiftWeightedDist x y i) (lt_of_lt_of_le hy hle)
        exact (hr i hi).2 (by
          rwa [Metric.mem_ball, dist_comm,
            ← div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.natAbs)])
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      exact ⟨1, zero_lt_one, fun y _ ↦ hsub fun i hi ↦ by simp [hI] at hi⟩
  · rw [isOpen_pi_iff]; intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx; obtain ⟨N, hN⟩ := exists_nat_diam_tail_lt K (half_pos hε)
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hIreal : (0 : ℝ) < (I.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    let r : ℝ := ε / (4 * (I.card : ℝ)); have hr : 0 < r := by positivity
    refine ⟨I, fun i ↦ Metric.ball (x i) r,
      fun i _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self hr⟩, fun y hy ↦ hball y ?_⟩
    have hsum_le : (∑ n ∈ I, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) ≤ (I.card : ℝ) * r := by
      calc ∑ n ∈ I, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs
          ≤ ∑ _n ∈ I, r := Finset.sum_le_sum fun n hn ↦ by
            have hyn : dist (x n) (y n) < r := by
              have hmem := hy n hn; rwa [Metric.mem_ball, dist_comm] at hmem
            exact (div_le_self dist_nonneg (one_le_pow₀ (by norm_num))).trans hyn.le
        _ = (I.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (I.card : ℝ) * r = ε / 4 := by dsimp only [r]; field_simp [hIreal.ne']
    linarith [shiftWeightedDist_le_sum_Icc_add_tail x y N]

end WeightedShiftProps

/-- Dyadically weighted pseudometric space structure on `ℤ → K` for a bounded pseudometric space
`K`, with distance `Dynamics.shiftWeightedDist` and induced topology definitionally equal to
`Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def shiftWeightedPseudoMetricSpace (K : Type*) [PseudoMetricSpace K]
    [BoundedSpace K] : PseudoMetricSpace (ℤ → K) :=
  PseudoMetricSpace.ofDistTopology shiftWeightedDist
    shiftWeightedDist_self shiftWeightedDist_comm shiftWeightedDist_triangle
    isOpen_pi_iff_shiftWeightedDist

/-- The topology induced by `Dynamics.shiftWeightedPseudoMetricSpace K` is definitionally
`Pi.topologicalSpace`. -/
theorem shiftWeightedPseudoMetricSpace_toTopologicalSpace (K : Type*) [PseudoMetricSpace K]
    [BoundedSpace K] :
    (shiftWeightedPseudoMetricSpace K).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  rfl

/-- Dyadically weighted metric space structure on `ℤ → K` for a bounded metric space `K`, with
distance `Dynamics.shiftWeightedDist` and induced topology definitionally equal to
`Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def shiftWeightedMetricSpace (K : Type*) [MetricSpace K] [BoundedSpace K] :
    MetricSpace (ℤ → K) :=
  { shiftWeightedPseudoMetricSpace K with
    eq_of_dist_eq_zero := fun {x y} h ↦ funext fun n ↦ by
      change shiftWeightedDist x y = 0 at h
      have hle : dist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤ 0 := by
        simpa only [h] using div_two_pow_le_shiftWeightedDist x y n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n.natAbs := by positivity
      have h0 : dist (x n) (y n) ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_right hle hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul
      exact eq_of_dist_eq_zero (le_antisymm h0 dist_nonneg) }

section WeightedShiftSpecification

variable (K : Type*) [PseudoMetricSpace K] [BoundedSpace K]

attribute [local instance] shiftWeightedPseudoMetricSpace

private lemma int_intervals_disjoint_of_gap {k N : ℕ} {a b : Fin k → ℕ}
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + (2 * N + 1) ≤ a ⟨j + 1, hj⟩)
    {j₁ j₂ : Fin k} (hlt : j₁ < j₂) :
    (b j₁ : ℤ) + (N : ℤ) < (a j₂ : ℤ) - (N : ℤ) := by
  have hstep : ∀ d : ℕ, ∀ (h : j₁.1 + d + 1 < k), b j₁ + (2 * N + 1) ≤ a ⟨j₁.1 + d + 1, h⟩ := by
    intro d; induction d with
    | zero => exact hgap j₁.1
    | succ d ih =>
      intro h; have hprev : j₁.1 + d + 1 < k := by omega
      have h1 := ih hprev; have h2 := hab ⟨j₁.1 + d + 1, hprev⟩
      have h3 := hgap (j₁.1 + d + 1) (by omega)
      have hfin : (⟨j₁.1 + (d + 1) + 1, h⟩ : Fin k) = ⟨j₁.1 + d + 1 + 1, by omega⟩ :=
        Fin.ext (show j₁.1 + (d + 1) + 1 = j₁.1 + d + 1 + 1 by omega)
      rw [hfin]; omega
  have hbound : b j₁ + (2 * N + 1) ≤ a j₂ := by
    have hlt' : j₁.1 < j₂.1 := hlt
    have h := hstep (j₂.1 - j₁.1 - 1) (by omega)
    have hfin : (⟨j₁.1 + (j₂.1 - j₁.1 - 1) + 1, by omega⟩ : Fin k) = j₂ :=
      Fin.ext (show j₁.1 + (j₂.1 - j₁.1 - 1) + 1 = j₂.1 by omega)
    rwa [hfin] at h
  omega

/-- Over any bounded pseudometric space `K`, the two-sided full shift `Dynamics.twoSidedShift K`
equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the specification property. -/
theorem hasSpecification_twoSidedShift_weighted : HasSpecification ⇑(twoSidedShift K) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_diam_tail_lt K hε
  refine ⟨2 * N + 1, fun k hk x a b hab hgap ↦ ?_⟩
  classical
  let y : ℤ → K := fun m ↦
    if h : ∃ j : Fin k, (a j : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j : ℤ) + (N : ℤ) then
      x h.choose (m - (a h.choose : ℤ))
    else x ⟨0, hk⟩ 0
  have hy_eq : ∀ (j : Fin k) (m : ℤ), (a j : ℤ) - (N : ℤ) ≤ m → m ≤ (b j : ℤ) + (N : ℤ) →
      y m = x j (m - (a j : ℤ)) := fun j m hm1 hm2 ↦ by
    have hex : ∃ j' : Fin k, (a j' : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j' : ℤ) + (N : ℤ) := ⟨j, hm1, hm2⟩
    simp only [y, dite_eq_left hex]
    have hchoose : hex.choose = j := by
      rcases lt_trichotomy hex.choose j with hlt | heq | hgt
      · linarith [int_intervals_disjoint_of_gap hab (fun l hl ↦ (hgap l hl).2) hlt,
          hex.choose_spec.2]
      · exact heq
      · linarith [int_intervals_disjoint_of_gap hab (fun l hl ↦ (hgap l hl).2) hgt,
          hex.choose_spec.1]
    rw [hchoose]
  refine ⟨y, fun j i hi1 hi2 ↦ lt_of_le_of_lt (shiftWeightedDist_le_of_eq_on_Icc (N := N)
      fun n hn ↦ ?_) hN⟩
  rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
  have hn_bounds : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by omega
  rw [hy_eq j (n + (i : ℤ)) (by omega) (by omega)]
  exact congrArg (x j) (by omega)

/-- Over any bounded pseudometric space `K`, the two-sided full shift `Dynamics.twoSidedShift K`
equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the almost weak specification
property. -/
theorem hasAlmostWeakSpecification_twoSidedShift_weighted :
    HasAlmostWeakSpecification ⇑(twoSidedShift K) :=
  (hasSpecification_twoSidedShift_weighted K).hasAlmostWeakSpecification

end WeightedShiftSpecification

end WeightedShift

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Discrete `0-1` metric on `Bool`, whose induced topology is definitionally
`instTopologicalSpaceBool`. -/
@[instance_reducible]
def boolDiscreteMetricSpace : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by by_contra hne; rw [ite_eq_right hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies the specification property. -/
theorem hasSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace; hasSpecification_twoSidedShift_weighted Bool

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies the almost weak specification property.
-/
theorem hasAlmostWeakSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasAlmostWeakSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  hasAlmostWeakSpecification_twoSidedShift_weighted Bool

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy the almost weak specification property. -/
theorem not_hasAlmostWeakSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasAlmostWeakSpecification (id : X → X) := by
  intro h; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨L, _, hshad⟩ := h (dist x₀ x₁ / 2) (half_pos (dist_pos.mpr hne))
  let x : Fin 2 → X := ![x₀, x₁]; let a : Fin 2 → ℕ := ![0, L 0 + 1]
  obtain ⟨y, hy⟩ := hshad 2 (by omega) x a a (fun _ ↦ le_rfl) fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0; simp [a]
  have h0 := hy 0 0 (by simp [a]) (by simp [a])
  have h1 := hy 1 (L 0 + 1) (by simp [a]) (by simp [a])
  simp only [Function.iterate_id, id_eq, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  linarith [dist_triangle_left x₀ x₁ y]

/-- **Negative witness**: on any nontrivial metric space `X`, `id : X → X` lacks specification. -/
theorem not_hasSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasSpecification (id : X → X) :=
  fun h ↦ not_hasAlmostWeakSpecification_id h.hasAlmostWeakSpecification

end Witnesses

end Dynamics
