module

public import PaperLib.Probability.PointProcess.PoissonOrderStatistics
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ordered Simplices, Shift Equivalences, Nested Peeling, and Gap-Permutation Invariance

This module develops a reusable measure-theoretic API for closed and open ordered $n$-simplices
in $[s, t]^n$, together with shift equivalences, Lebesgue volumes, nested Fubini/Tonelli peeling
formulas, and gap-permutation invariance under Lebesgue integration:

1. **Closed and open ordered simplices**:
   * `MeasureTheory.intervalOrderedSimplex n s t`: the closed ordered simplex
     $\{r \in \mathbb{R}^n : (\forall i,\, s \le r_i) \wedge \mathrm{Monotone}(r) \wedge
     (\forall i,\, r_i \le t)\}$.
   * `MeasureTheory.intervalOrderedSimplexOpen n s t`: the open ordered simplex
     $\{r \in \mathbb{R}^n : (\forall i,\, s < r_i) \wedge \mathrm{StrictMono}(r) \wedge
     (\forall i,\, r_i < t)\}$.
   * Base cases (`n = 0`, `n = 1`), emptiness for `1 ≤ n` and `t < s` (or `t ≤ s` for the open
     simplex), monotonicity in `(s, t)`, closedness, compactness, openness, and Borel
     measurability.
2. **Shift equivalence and exact volume**:
   * `MeasureTheory.shiftMeasurableEquiv n s`: the coordinatewise translation `x ↦ (i ↦ x i - s)`,
     preserving $n$-dimensional Lebesgue measure and identifying `intervalOrderedSimplexOpen n s t`
     with
     `ProbabilityTheory.orderedSimplex n (t - s)`.
   * Null-boundary coincidence `intervalOrderedSimplexOpen n s t =ᵐ[volume] intervalOrderedSimplex n
     s t` and
     exact Lebesgue volumes `(t - s) ^ n / n!` for `s ≤ t`.
3. **Nested peeling (Fubini / Tonelli)**:
   * Coordinate-peeling identities at the last coordinate (`Fin.snoc`) and first coordinate
     (`Fin.cons`) in both `lintegral` (`ℝ≥0∞`) and Bochner `integral` (`E`) forms, plus open-simplex
     integral agreement.
4. **Full-gap map and permutation invariance**:
   * `MeasureTheory.simplexFullGaps n s t r`: the $(n + 1)$-tuple of consecutive gaps
     `(r₀ - s, r₁ - r₀, …, r_{n-1} - r_{n-2}, t - r_{n-1})` (and `fun _ ↦ t - s` when `n = 0`).
   * Permutation invariance of Lebesgue integrals over `ProbabilityTheory.closedSimplex k c` and
     over `intervalOrderedSimplex n s t` composed with `simplexFullGaps n s t`, including product
     kernels
     `∏ i, φ (σ i) (simplexFullGaps n s t r i)`.
5. **Non-vacuity and sharpness witnesses**:
   * Concrete 2-dimensional volume `volume (intervalOrderedSimplex 2 (1 : ℝ) 3) = ENNReal.ofReal 2`
     and
     empty inverted-endpoint witness `intervalOrderedSimplex 2 (3 : ℝ) 1 = ∅`.

## Main declarations

* `MeasureTheory.intervalOrderedSimplex`, `MeasureTheory.intervalOrderedSimplex_def`,
  `MeasureTheory.mem_intervalOrderedSimplex_iff`, `MeasureTheory.intervalOrderedSimplexOpen`,
  `MeasureTheory.intervalOrderedSimplexOpen_def`, `MeasureTheory.mem_intervalOrderedSimplexOpen_iff`
* `MeasureTheory.shiftMeasurableEquiv`, `MeasureTheory.shiftMeasurableEquiv_def`,
  `MeasureTheory.shiftMeasurableEquiv_symm_def`, `MeasureTheory.shiftMeasurableEquiv_apply`,
  `MeasureTheory.shiftMeasurableEquiv_symm_apply`
* `MeasureTheory.simplexFullGaps`, `MeasureTheory.simplexFullGaps_def`,
  `MeasureTheory.simplexFullGaps_apply`, `MeasureTheory.sum_simplexFullGaps`
* `MeasureTheory.measurePreserving_shiftMeasurableEquiv`,
  `MeasureTheory.shiftMeasurableEquiv_preimage_intervalOrderedSimplex`,
  `MeasureTheory.intervalOrderedSimplexOpen_ae_eq_intervalOrderedSimplex`,
  `MeasureTheory.volume_intervalOrderedSimplex`, `MeasureTheory.volume_intervalOrderedSimplexOpen`,
  `MeasureTheory.volume_real_intervalOrderedSimplex`
* `MeasureTheory.setLIntegral_intervalOrderedSimplex_succ_last`,
  `MeasureTheory.setLIntegral_intervalOrderedSimplex_succ_first`,
  `MeasureTheory.setIntegral_intervalOrderedSimplex_succ_last`,
  `MeasureTheory.setIntegral_intervalOrderedSimplex_succ_first`,
  `MeasureTheory.setIntegral_intervalOrderedSimplex_congr_open`
* `MeasureTheory.setIntegral_closedSimplex_perm`,
  `MeasureTheory.setIntegral_intervalOrderedSimplex_comp_simplexFullGaps_perm`,
  `MeasureTheory.setIntegral_intervalOrderedSimplex_prod_gaps_perm`
* `MeasureTheory.volume_intervalOrderedSimplex_two`,
  `MeasureTheory.intervalOrderedSimplex_two_gt_eq_empty`
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Definitions and Unfolding API -/

/-- The closed ordered $n$-simplex on $[s, t]$:
$\{r \in \mathbb{R}^n : (\forall i,\, s \le r_i) \wedge \mathrm{Monotone}(r) \wedge
(\forall i,\, r_i \le t)\}$. -/
def intervalOrderedSimplex (n : ℕ) (s t : ℝ) : Set (Fin n → ℝ) :=
  {r | (∀ i, s ≤ r i) ∧ Monotone r ∧ ∀ i, r i ≤ t}

/-- Defining equation for `MeasureTheory.intervalOrderedSimplex`. -/
theorem intervalOrderedSimplex_def (n : ℕ) (s t : ℝ) :
    intervalOrderedSimplex n s t = {r | (∀ i, s ≤ r i) ∧ Monotone r ∧ ∀ i, r i ≤ t} := by rfl

/-- Membership characterization for `MeasureTheory.intervalOrderedSimplex`. -/
@[simp, grind =]
theorem mem_intervalOrderedSimplex_iff {n : ℕ} {s t : ℝ} {r : Fin n → ℝ} :
    r ∈ intervalOrderedSimplex n s t ↔ (∀ i, s ≤ r i) ∧ Monotone r ∧ ∀ i, r i ≤ t := by rfl

/-- The open ordered $n$-simplex on $(s, t)$:
$\{r \in \mathbb{R}^n : (\forall i,\, s < r_i) \wedge \mathrm{StrictMono}(r) \wedge
(\forall i,\, r_i < t)\}$. -/
def intervalOrderedSimplexOpen (n : ℕ) (s t : ℝ) : Set (Fin n → ℝ) :=
  {r | (∀ i, s < r i) ∧ StrictMono r ∧ ∀ i, r i < t}

/-- Defining equation for `MeasureTheory.intervalOrderedSimplexOpen`. -/
theorem intervalOrderedSimplexOpen_def (n : ℕ) (s t : ℝ) :
    intervalOrderedSimplexOpen n s t = {r | (∀ i, s < r i) ∧ StrictMono r ∧ ∀ i, r i < t} := by rfl

/-- Membership characterization for `MeasureTheory.intervalOrderedSimplexOpen`. -/
@[simp, grind =]
theorem mem_intervalOrderedSimplexOpen_iff {n : ℕ} {s t : ℝ} {r : Fin n → ℝ} :
    r ∈ intervalOrderedSimplexOpen n s t ↔ (∀ i, s < r i) ∧ StrictMono r ∧ ∀ i, r i < t := by rfl

/-- The coordinatewise shift measurable equivalence on $\mathbb{R}^n$ mapping
$x \mapsto (i \mapsto x_i - s)$ with inverse $y \mapsto (i \mapsto y_i + s)$. -/
def shiftMeasurableEquiv (n : ℕ) (s : ℝ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun x i := x i - s
  invFun y i := y i + s
  left_inv x := by funext i; ring
  right_inv y := by funext i; ring
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_pi_apply i : Measurable fun x : Fin n → ℝ ↦ x i).sub_const s
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_pi_apply i : Measurable fun y : Fin n → ℝ ↦ y i).add_const s

/-- Defining function equality for `MeasureTheory.shiftMeasurableEquiv`. -/
theorem shiftMeasurableEquiv_def (n : ℕ) (s : ℝ) :
    ⇑(shiftMeasurableEquiv n s) = fun x i ↦ x i - s := by rfl

/-- Defining function equality for the inverse of `MeasureTheory.shiftMeasurableEquiv`. -/
theorem shiftMeasurableEquiv_symm_def (n : ℕ) (s : ℝ) :
    ⇑(shiftMeasurableEquiv n s).symm = fun y i ↦ y i + s := by rfl

/-- Forward coordinate evaluation for `MeasureTheory.shiftMeasurableEquiv`. -/
@[simp, grind =]
theorem shiftMeasurableEquiv_apply (n : ℕ) (s : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    shiftMeasurableEquiv n s x i = x i - s := by rfl

/-- Inverse coordinate evaluation for `MeasureTheory.shiftMeasurableEquiv`. -/
@[simp, grind =]
theorem shiftMeasurableEquiv_symm_apply (n : ℕ) (s : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (shiftMeasurableEquiv n s).symm y i = y i + s := by rfl

/-- The $(n + 1)$-tuple of consecutive gaps `(r₀ - s, r₁ - r₀, …, r_{n-1} - r_{n-2}, t - r_{n-1})`
associated to $r \in \mathbb{R}^n$ relative to endpoints $s, t \in \mathbb{R}$ (yielding the
constant tuple `fun _ ↦ t - s` when `n = 0`). -/
def simplexFullGaps (n : ℕ) (s t : ℝ) (r : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  (if hi : i.1 < n then r ⟨i.1, hi⟩ else t) -
    (if h0 : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else s)

/-- Defining equation for `MeasureTheory.simplexFullGaps`. -/
theorem simplexFullGaps_def (n : ℕ) (s t : ℝ) (r : Fin n → ℝ) :
    simplexFullGaps n s t r = fun i ↦
      (if hi : i.1 < n then r ⟨i.1, hi⟩ else t) -
        (if h0 : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else s) := by rfl

/-- Coordinatewise evaluation formula for `MeasureTheory.simplexFullGaps`. -/
@[simp, grind =]
theorem simplexFullGaps_apply (n : ℕ) (s t : ℝ) (r : Fin n → ℝ) (i : Fin (n + 1)) :
    simplexFullGaps n s t r i =
      (if hi : i.1 < n then r ⟨i.1, hi⟩ else t) -
        (if h0 : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else s) := by rfl

/-- At dimension `n = 0`, the unique gap is `t - s`. -/
theorem simplexFullGaps_zero (s t : ℝ) (r : Fin 0 → ℝ) (i : Fin 1) :
    simplexFullGaps 0 s t r i = t - s := by
  simp [Fin.eq_zero i]

/-- At dimension `n + 1`, the initial gap (`i = 0`) is `r 0 - s`. -/
theorem simplexFullGaps_succ_zero (n : ℕ) (s t : ℝ) (r : Fin (n + 1) → ℝ) :
    simplexFullGaps (n + 1) s t r 0 = r 0 - s := by
  simp

/-- At dimension `n + 1`, the final gap (`i = Fin.last (n + 1)`) is `t - r (Fin.last n)`. -/
theorem simplexFullGaps_succ_last (n : ℕ) (s t : ℝ) (r : Fin (n + 1) → ℝ) :
    simplexFullGaps (n + 1) s t r (Fin.last (n + 1)) = t - r (Fin.last n) := by
  simp [Fin.last]

/-- At dimension `n + 1`, the interior gap at index `i.succ.castSucc` is
`r i.succ - r i.castSucc`. -/
theorem simplexFullGaps_succ_succ_castSucc (n : ℕ) (s t : ℝ) (r : Fin (n + 1) → ℝ) (i : Fin n) :
    simplexFullGaps (n + 1) s t r i.succ.castSucc = r i.succ - r i.castSucc := by
  simp [Fin.val_castSucc, Fin.val_succ]
  rfl

/-- For every `i : Fin n`, `simplexFullGaps n s t r i.castSucc` equals the `i`-th consecutive
increment of `shiftMeasurableEquiv n s r`, i.e.
`(partialSumEquiv n).symm (shiftMeasurableEquiv n s r) i`. -/
theorem simplexFullGaps_castSucc (n : ℕ) (s t : ℝ) (r : Fin n → ℝ) (i : Fin n) :
    simplexFullGaps n s t r i.castSucc =
      (ProbabilityTheory.partialSumEquiv n).symm (shiftMeasurableEquiv n s r) i := by
  rw [simplexFullGaps_apply, ProbabilityTheory.partialSumEquiv_symm_apply]
  simp_rw [shiftMeasurableEquiv_apply]
  have hi : i.castSucc.1 < n := i.2
  have h1 : (if hi' : i.castSucc.1 < n then r ⟨i.castSucc.1, hi'⟩ else t) = r i := by
    simp only [hi, ↓reduceDIte]
    exact congrArg r (Fin.ext rfl)
  rw [h1]
  split_ifs with h0a h0b
  · exfalso
    simp only [Fin.val_castSucc] at h0a
    omega
  · have hprev : (⟨i.castSucc.1 - 1, by omega⟩ : Fin n) = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
    rw [hprev]
    ring
  · ring
  · exfalso
    simp only [Fin.val_castSucc] at h0a
    omega

/-- The total sum of all `n + 1` consecutive gaps telescopes to `t - s`. -/
theorem sum_simplexFullGaps (n : ℕ) (s t : ℝ) (r : Fin n → ℝ) :
    ∑ i : Fin (n + 1), simplexFullGaps n s t r i = t - s := by
  induction n generalizing t with
  | zero =>
    rw [Fin.sum_univ_one, simplexFullGaps_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, simplexFullGaps_succ_last]
    have hstep : ∀ i : Fin (m + 1),
        simplexFullGaps (m + 1) s t r i.castSucc =
          simplexFullGaps m s (r (Fin.last m)) (fun j ↦ r j.castSucc) i := by
      intro i
      rw [simplexFullGaps_apply, simplexFullGaps_apply]
      have hi1 : i.castSucc.1 < m + 1 := i.2
      congr 1
      simp only [hi1, ↓reduceDIte]
      split_ifs with him
      · exact congrArg r (Fin.ext rfl)
      · have heq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst heq
        exact congrArg r (Fin.ext rfl)
    simp_rw [hstep, ih (r (Fin.last m)) (fun j ↦ r j.castSucc)]
    ring

/-- The final gap `simplexFullGaps n s t r (Fin.last n)` equals `(t - s)` minus the sum of the
first `n` gaps. -/
theorem simplexFullGaps_last (n : ℕ) (s t : ℝ) (r : Fin n → ℝ) :
    simplexFullGaps n s t r (Fin.last n) =
      (t - s) - ∑ i : Fin n, simplexFullGaps n s t r i.castSucc := by
  have hsum := sum_simplexFullGaps n s t r
  rw [Fin.sum_univ_castSucc] at hsum
  linarith

/-- On `intervalOrderedSimplex n s t` with `s ≤ t`, every consecutive gap is nonnegative. -/
theorem simplexFullGaps_nonneg_of_mem {n : ℕ} {s t : ℝ} {r : Fin n → ℝ} (hst : s ≤ t)
    (hr : r ∈ intervalOrderedSimplex n s t) (i : Fin (n + 1)) :
    0 ≤ simplexFullGaps n s t r i := by
  rw [simplexFullGaps_apply]
  rcases hr with ⟨hs, hmono, ht⟩
  split_ifs with hi h0
  · exact sub_nonneg.2 (hmono (Fin.le_def.2 (Nat.sub_le i.1 1)))
  · exact sub_nonneg.2 (hs ⟨i.1, hi⟩)
  · exact sub_nonneg.2 (ht ⟨i.1 - 1, by omega⟩)
  · exact sub_nonneg.2 hst

/-- On `intervalOrderedSimplexOpen n s t` with `s < t`, every consecutive gap is strictly positive.
On `intervalOrderedSimplexOpen n s t` with `s < t`, every consecutive gap is strictly positive. -/
theorem simplexFullGaps_pos_of_mem {n : ℕ} {s t : ℝ} {r : Fin n → ℝ} (hst : s < t)
    (hr : r ∈ intervalOrderedSimplexOpen n s t) (i : Fin (n + 1)) :
    0 < simplexFullGaps n s t r i := by
  rw [simplexFullGaps_apply]
  rcases hr with ⟨hs, hmono, ht⟩
  split_ifs with hi h0
  · exact sub_pos.2 (hmono (Fin.lt_def.2 (by dsimp only; omega)))
  · exact sub_pos.2 (hs ⟨i.1, hi⟩)
  · exact sub_pos.2 (ht ⟨i.1 - 1, by omega⟩)
  · exact sub_pos.2 hst

/-- Continuity of `simplexFullGaps n s t` as a map `(Fin n → ℝ) → (Fin (n + 1) → ℝ)`. -/
theorem continuous_simplexFullGaps (n : ℕ) (s t : ℝ) : Continuous (simplexFullGaps n s t) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun r : Fin n → ℝ ↦
    (if hi : i.1 < n then r ⟨i.1, hi⟩ else t) -
      (if h0 : 0 < i.1 then r ⟨i.1 - 1, by omega⟩ else s)
  refine Continuous.sub ?_ ?_
  · split_ifs
    · exact continuous_apply _
    · exact continuous_const
  · split_ifs
    · exact continuous_apply _
    · exact continuous_const

/-- Borel measurability of `simplexFullGaps n s t`. -/
theorem measurable_simplexFullGaps (n : ℕ) (s t : ℝ) : Measurable (simplexFullGaps n s t) :=
  (continuous_simplexFullGaps n s t).measurable

/-! ### Basic Set, Topological, Measurability, and Volume Properties -/

/-- At dimension `n = 0`, `intervalOrderedSimplex 0 s t` is `Set.univ` for all `s, t`. -/
theorem intervalOrderedSimplex_zero (s t : ℝ) : intervalOrderedSimplex 0 s t = Set.univ := by
  ext r
  simp [Monotone]

/-- At dimension `n = 0`, `intervalOrderedSimplexOpen 0 s t` is `Set.univ` for all `s, t`. -/
theorem intervalOrderedSimplexOpen_zero (s t : ℝ) : intervalOrderedSimplexOpen 0 s t =
    Set.univ := by
  ext r
  simp [StrictMono]

/-- At dimension `n = 1`, `intervalOrderedSimplex 1 s t` is the preimage of `Set.Icc s t` under the
coordinate evaluation `r ↦ r 0`. -/
theorem intervalOrderedSimplex_one (s t : ℝ) :
    intervalOrderedSimplex 1 s t = (fun r : Fin 1 → ℝ ↦ r 0) ⁻¹' Set.Icc s t := by
  ext r
  simp only [mem_intervalOrderedSimplex_iff, Set.mem_preimage, Set.mem_Icc, Fin.forall_fin_one]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Subsingleton.monotone r, h2⟩⟩

/-- At dimension `n = 1`, `intervalOrderedSimplexOpen 1 s t` is the preimage of `Set.Ioo s t` under
the
coordinate evaluation `r ↦ r 0`. -/
theorem intervalOrderedSimplexOpen_one (s t : ℝ) :
    intervalOrderedSimplexOpen 1 s t = (fun r : Fin 1 → ℝ ↦ r 0) ⁻¹' Set.Ioo s t := by
  ext r
  simp only [mem_intervalOrderedSimplexOpen_iff, Set.mem_preimage, Set.mem_Ioo, Fin.forall_fin_one]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _), h2⟩⟩

/-- For `1 ≤ n` and `t < s`, `intervalOrderedSimplex n s t` is empty. -/
theorem intervalOrderedSimplex_eq_empty_of_lt {n : ℕ} {s t : ℝ} (hn : 1 ≤ n) (hts : t < s) :
    intervalOrderedSimplex n s t = ∅ := by
  ext r
  simp only [mem_intervalOrderedSimplex_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs _ ht
  have hi : Fin n := ⟨0, hn⟩
  linarith [hs hi, ht hi]

/-- For `1 ≤ n` and `t ≤ s`, `intervalOrderedSimplexOpen n s t` is empty. -/
theorem intervalOrderedSimplexOpen_eq_empty_of_le {n : ℕ} {s t : ℝ} (hn : 1 ≤ n) (hts : t ≤ s) :
    intervalOrderedSimplexOpen n s t = ∅ := by
  ext r
  simp only [mem_intervalOrderedSimplexOpen_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs _ ht
  have hi : Fin n := ⟨0, hn⟩
  linarith [hs hi, ht hi]

/-- Endpoint monotonicity for `intervalOrderedSimplex`: shrinking `[s₁, t₁] ⊆ [s₂, t₂]` preserves
inclusion. -/
theorem intervalOrderedSimplex_mono {n : ℕ} {s₁ s₂ t₁ t₂ : ℝ} (hs : s₂ ≤ s₁) (ht : t₁ ≤ t₂) :
    intervalOrderedSimplex n s₁ t₁ ⊆ intervalOrderedSimplex n s₂ t₂ :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ hs.trans (h1 i), h2, fun i ↦ (h3 i).trans ht⟩

/-- Endpoint monotonicity for `intervalOrderedSimplexOpen`: shrinking `[s₁, t₁] ⊆ [s₂, t₂]`
preserves
inclusion. -/
theorem intervalOrderedSimplexOpen_mono {n : ℕ} {s₁ s₂ t₁ t₂ : ℝ} (hs : s₂ ≤ s₁) (ht : t₁ ≤ t₂) :
    intervalOrderedSimplexOpen n s₁ t₁ ⊆ intervalOrderedSimplexOpen n s₂ t₂ :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ lt_of_le_of_lt hs (h1 i), h2, fun i ↦ lt_of_lt_of_le (h3 i) ht⟩

/-- The open ordered simplex is contained in the closed ordered simplex. -/
theorem intervalOrderedSimplexOpen_subset_intervalOrderedSimplex (n : ℕ) (s t : ℝ) :
    intervalOrderedSimplexOpen n s t ⊆ intervalOrderedSimplex n s t :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ (h1 i).le, h2.monotone, fun i ↦ (h3 i).le⟩

/-- Whenever `s ≤ t`, the closed ordered simplex `intervalOrderedSimplex n s t` is nonempty. -/
theorem intervalOrderedSimplex_nonempty_of_le {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    (intervalOrderedSimplex n s t).Nonempty :=
  ⟨fun _ ↦ s, fun _ ↦ le_rfl, monotone_const, fun _ ↦ hst⟩

/-- Whenever `s < t`, the open ordered simplex `intervalOrderedSimplexOpen n s t` is nonempty. -/
theorem intervalOrderedSimplexOpen_nonempty_of_lt {n : ℕ} {s t : ℝ} (hst : s < t) :
    (intervalOrderedSimplexOpen n s t).Nonempty := by
  refine ⟨fun i ↦ s + ((i.1 + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * (t - s), fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hpos : 0 < ((i.1 + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * (t - s) := by positivity
    linarith
  · intro i j hij
    have hlt : (i.1 : ℝ) < j.1 := Nat.cast_lt.2 hij
    have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 0 < t - s := sub_pos.2 hst
    have hfrac : (i.1 + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) < (j.1 + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hden
    linarith [mul_lt_mul_of_pos_right hfrac hdiff]
  · have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : (i.1 + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2
    have hlt : ((i.1 + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one hden]
      push_cast
      linarith
    have hdiff : 0 < t - s := sub_pos.2 hst
    linarith [mul_lt_of_lt_one_left hdiff hlt]

/-- The closed ordered simplex `intervalOrderedSimplex n s t` is closed in `Fin n → ℝ`. -/
theorem isClosed_intervalOrderedSimplex (n : ℕ) (s t : ℝ) : IsClosed (intervalOrderedSimplex n s t)
    := by
  have heq : intervalOrderedSimplex n s t =
      (⋂ i : Fin n, {r : Fin n → ℝ | s ≤ r i}) ∩
        ((⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {r : Fin n → ℝ | r i ≤ r j}) ∩
          (⋂ i : Fin n, {r : Fin n → ℝ | r i ≤ t})) := by
    ext r
    simp [intervalOrderedSimplex_def, Monotone]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const

/-- The closed ordered simplex `intervalOrderedSimplex n s t` is compact in `Fin n → ℝ`. -/
theorem isCompact_intervalOrderedSimplex (n : ℕ) (s t : ℝ)
    : IsCompact (intervalOrderedSimplex n s t) := by
  have hsub : intervalOrderedSimplex n s t ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc s t :=
    fun r hr i _ ↦ ⟨hr.1 i, hr.2.2 i⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_intervalOrderedSimplex n s t) hsub

/-- The open ordered simplex `intervalOrderedSimplexOpen n s t` is open in `Fin n → ℝ`. -/
theorem isOpen_intervalOrderedSimplexOpen (n : ℕ) (s t : ℝ)
    : IsOpen (intervalOrderedSimplexOpen n s t) := by
  have heq : intervalOrderedSimplexOpen n s t =
      (⋂ i : Fin n, {r : Fin n → ℝ | s < r i}) ∩
        ((⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {r : Fin n → ℝ | r i < r j}) ∩
          (⋂ i : Fin n, {r : Fin n → ℝ | r i < t})) := by
    ext r
    simp [intervalOrderedSimplexOpen_def, StrictMono]
  rw [heq]
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i))
    (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const

/-- The closed ordered simplex `intervalOrderedSimplex n s t` is Borel measurable. -/
theorem measurableSet_intervalOrderedSimplex (n : ℕ) (s t : ℝ) :
    MeasurableSet (intervalOrderedSimplex n s t) :=
  (isClosed_intervalOrderedSimplex n s t).measurableSet

/-- The open ordered simplex `intervalOrderedSimplexOpen n s t` is Borel measurable. -/
theorem measurableSet_intervalOrderedSimplexOpen (n : ℕ) (s t : ℝ) :
    MeasurableSet (intervalOrderedSimplexOpen n s t) :=
  (isOpen_intervalOrderedSimplexOpen n s t).measurableSet

/-- The coordinatewise shift equivalence `shiftMeasurableEquiv n s` preserves `n`-dimensional
Lebesgue measure. -/
theorem measurePreserving_shiftMeasurableEquiv (n : ℕ) (s : ℝ) :
    MeasurePreserving (shiftMeasurableEquiv n s) volume volume := by
  have hfun : ⇑(shiftMeasurableEquiv n s) = fun x : Fin n → ℝ ↦ x - fun _ ↦ s := by
    funext x i
    simp
  rw [hfun]
  exact measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) (fun _ : Fin n ↦ s)

/-- The shift equivalence `shiftMeasurableEquiv n s` pulls `ProbabilityTheory.orderedSimplex n
(t - s)` back to `intervalOrderedSimplexOpen n s t`. -/
theorem shiftMeasurableEquiv_preimage_intervalOrderedSimplex (n : ℕ) (s t : ℝ) :
    (shiftMeasurableEquiv n s) ⁻¹' ProbabilityTheory.orderedSimplex n (t - s) =
      intervalOrderedSimplexOpen n s t := by
  ext r
  simp only [Set.mem_preimage, ProbabilityTheory.mem_orderedSimplex_iff,
    mem_intervalOrderedSimplexOpen_iff, shiftMeasurableEquiv_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨hmono, hIoo⟩
    refine ⟨fun i ↦ by linarith [(hIoo i).1], fun i j hij ↦ ?_,
      fun i ↦ by linarith [(hIoo i).2]⟩
    have hlt := hmono hij
    simp only [shiftMeasurableEquiv_apply] at hlt
    linarith
  · rintro ⟨hs, hmono, ht⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨by linarith [hs i], by linarith [ht i]⟩⟩
    have hlt := hmono hij
    simp only [shiftMeasurableEquiv_apply]
    linarith

private lemma volume_coord_eq_const_zero (n : ℕ) (i : Fin n) (c : ℝ) :
    volume {r : Fin n → ℝ | r i = c} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hpre : e ⁻¹' (({c} : Set ℝ) ×ˢ Set.univ) = {r : Fin (m + 1) → ℝ | r i = c} := by
      ext r
      simp [e]
    have hmeas : MeasurableSet (({c} : Set ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))) :=
      (measurableSet_singleton c).prod MeasurableSet.univ
    rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_prod,
      Real.volume_singleton, zero_mul]

private lemma volume_coord_eq_coord_zero (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    volume {r : Fin n → ℝ | r i = r j} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    have hmeas : MeasurableSet {r : Fin (m + 1) → ℝ | r i = r j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    obtain ⟨j', rfl⟩ : ∃ j' : Fin m, i.succAbove j' = j :=
      Fin.exists_succAbove_eq hij.symm
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet,
      Measure.prod_apply_symm (e.symm.measurable hmeas)]
    refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
    have hsec : (fun u : ℝ ↦ (u, y)) ⁻¹'
        (e.symm ⁻¹' {r : Fin (m + 1) → ℝ | r i = r (i.succAbove j')}) = {y j'} := by
      ext u
      simp [e]
    rw [hsec, Real.volume_singleton]

/-- The open ordered simplex agrees almost everywhere with the closed ordered simplex under
Lebesgue measure, for all `n : ℕ` and `s, t : ℝ`. -/
theorem intervalOrderedSimplexOpen_ae_eq_intervalOrderedSimplex (n : ℕ) (s t : ℝ) :
    intervalOrderedSimplexOpen n s t =ᵐ[volume] intervalOrderedSimplex n s t := by
  have hzero : volume (intervalOrderedSimplexOpen n s t \ intervalOrderedSimplex n s t) = 0 := by
    rw [Set.sdiff_eq_empty.2 (intervalOrderedSimplexOpen_subset_intervalOrderedSimplex n s t),
      measure_empty]
  have hdiff : intervalOrderedSimplex n s t \ intervalOrderedSimplexOpen n s t ⊆
      (⋃ i : Fin n, {r : Fin n → ℝ | r i = s}) ∪
        ((⋃ i : Fin n, {r : Fin n → ℝ | r i = t}) ∪
          (⋃ p : {p : Fin n × Fin n // p.1 < p.2}, {r : Fin n → ℝ | r p.1.1 = r p.1.2})) := by
    rintro r ⟨⟨hs, hmono, ht⟩, hnot⟩
    by_cases h1 : ∀ i, s < r i
    · by_cases h2 : ∀ i, r i < t
      · have hnotmono : ¬ StrictMono r := fun hsm ↦ hnot ⟨h1, hsm, h2⟩
        simp only [StrictMono, not_forall, not_lt] at hnotmono
        obtain ⟨i, j, hij, hle⟩ := hnotmono
        exact Or.inr (Or.inr (Set.mem_iUnion.2
          ⟨⟨(i, j), hij⟩, le_antisymm (hmono hij.le) hle⟩))
      · push Not at h2
        obtain ⟨i, hi⟩ := h2
        exact Or.inr (Or.inl (Set.mem_iUnion.2 ⟨i, le_antisymm (ht i) hi⟩))
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      exact Or.inl (Set.mem_iUnion.2 ⟨i, le_antisymm hi (hs i)⟩)
  have hnull : volume (intervalOrderedSimplex n s t \ intervalOrderedSimplexOpen n s t) = 0 := by
    refine measure_mono_null hdiff (measure_union_null (measure_iUnion_null fun i ↦
      volume_coord_eq_const_zero n i s) (measure_union_null (measure_iUnion_null fun i ↦
        volume_coord_eq_const_zero n i t) (measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦
          volume_coord_eq_coord_zero n hij.ne)))
  exact ae_eq_set.2 ⟨hzero, hnull⟩

private lemma partialSum_shift_preimage_intervalOrderedSimplex {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    ((ProbabilityTheory.partialSumEquiv n).trans (shiftMeasurableEquiv n s).symm) ⁻¹'
        intervalOrderedSimplex n s t =
      ProbabilityTheory.closedSimplex n (t - s) := by
  ext u
  simp only [Set.mem_preimage, mem_intervalOrderedSimplex_iff,
    ProbabilityTheory.mem_closedSimplex_iff,
    MeasurableEquiv.coe_trans, Function.comp_apply, shiftMeasurableEquiv_symm_apply]
  constructor
  · rintro ⟨hs, hmono, ht⟩
    have hu : ∀ i : Fin n, 0 ≤ u i := by
      intro i
      have hi : u i = (ProbabilityTheory.partialSumEquiv n).symm
          (ProbabilityTheory.partialSumEquiv n u) i := by
        rw [(ProbabilityTheory.partialSumEquiv n).symm_apply_apply]
      rw [hi, ProbabilityTheory.partialSumEquiv_symm_apply]
      split_ifs with h0
      · linarith [hs i]
      · have hle_idx : (⟨i.1 - 1, by omega⟩ : Fin n) ≤ i := Fin.le_def.2 (Nat.sub_le i.1 1)
        have hle := hmono hle_idx
        simp only [shiftMeasurableEquiv_symm_apply] at hle
        linarith
    refine ⟨hu, ?_⟩
    cases n with
    | zero => simpa using sub_nonneg.2 hst
    | succ m =>
      have hlast := ht (Fin.last m)
      rw [ProbabilityTheory.partialSumEquiv_apply,
        show Finset.univ.filter (· ≤ Fin.last m) = Finset.univ from
          Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j] at hlast
      linarith
  · rintro ⟨hu, hsum⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have h0 : 0 ≤ ProbabilityTheory.partialSumEquiv n u i := by
        rw [ProbabilityTheory.partialSumEquiv_apply]
        exact Finset.sum_nonneg fun l _ ↦ hu l
      linarith
    · simp only [shiftMeasurableEquiv_symm_apply, ProbabilityTheory.partialSumEquiv_apply]
      have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) := fun l hl ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hij
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hu l]
    · rw [ProbabilityTheory.partialSumEquiv_apply]
      have hle : ∑ j ∈ Finset.univ.filter (· ≤ i), u j ≤ ∑ j : Fin n, u j :=
        Finset.sum_le_univ_sum_of_nonneg fun l ↦ hu l
      linarith

/-- For `s ≤ t`, the closed ordered simplex `intervalOrderedSimplex n s t` has Lebesgue volume
`(t - s) ^ n / n!`. -/
theorem volume_intervalOrderedSimplex {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    volume (intervalOrderedSimplex n s t) = ENNReal.ofReal ((t - s) ^ n / (n.factorial : ℝ)) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (ProbabilityTheory.partialSumEquiv n).trans (shiftMeasurableEquiv n s).symm
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_shiftMeasurableEquiv n s).symm.comp
      (ProbabilityTheory.measurePreserving_partialSumEquiv n)
  rw [← hmp.measure_preimage (measurableSet_intervalOrderedSimplex n s t).nullMeasurableSet,
    partialSum_shift_preimage_intervalOrderedSimplex hst,
    ProbabilityTheory.volume_closedSimplex (sub_nonneg.2 hst)]

/-- For `s ≤ t`, the open ordered simplex `intervalOrderedSimplexOpen n s t` has Lebesgue volume
`(t - s) ^ n / n!`. -/
theorem volume_intervalOrderedSimplexOpen {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    volume (intervalOrderedSimplexOpen n s t) =
      ENNReal.ofReal ((t - s) ^ n / (n.factorial : ℝ)) := by
  rw [measure_congr (intervalOrderedSimplexOpen_ae_eq_intervalOrderedSimplex n s t),
    volume_intervalOrderedSimplex hst]

/-- For `s ≤ t`, the real-valued Lebesgue volume of `intervalOrderedSimplex n s t` is `(t - s) ^ n /
n!`. -/
theorem volume_real_intervalOrderedSimplex {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    volume.real (intervalOrderedSimplex n s t) = (t - s) ^ n / (n.factorial : ℝ) := by
  rw [measureReal_def, volume_intervalOrderedSimplex hst,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (sub_nonneg.2 hst) n) (Nat.cast_nonneg _))]

/-- For `s ≤ t`, the real-valued Lebesgue volume of `intervalOrderedSimplexOpen n s t` is
`(t - s) ^ n / n!`. -/
theorem volume_real_intervalOrderedSimplexOpen {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    volume.real (intervalOrderedSimplexOpen n s t) = (t - s) ^ n / (n.factorial : ℝ) := by
  rw [measureReal_def, volume_intervalOrderedSimplexOpen hst,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (sub_nonneg.2 hst) n) (Nat.cast_nonneg _))]

/-! ### Nested Peeling Identities (Fubini and Tonelli) -/

/-- Membership of `Fin.snoc r τ` in `intervalOrderedSimplex (n + 1) s t` splits into `τ ∈ [s, t]`
and
`r ∈ intervalOrderedSimplex n s τ`. -/
theorem snoc_mem_intervalOrderedSimplex_iff {n : ℕ} {s t : ℝ} {r : Fin n → ℝ} {τ : ℝ} :
    Fin.snoc r τ ∈ intervalOrderedSimplex (n + 1) s t ↔
      τ ∈ Set.Icc s t ∧ r ∈ intervalOrderedSimplex n s τ := by
  simp only [mem_intervalOrderedSimplex_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hs, hmono, ht⟩
    refine ⟨⟨?_, ?_⟩, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [Fin.snoc_last] using hs (Fin.last n)
    · simpa [Fin.snoc_last] using ht (Fin.last n)
    · simpa [Fin.snoc_castSucc] using hs i.castSucc
    · simpa [Fin.snoc_castSucc] using hmono (Fin.castSucc_le_castSucc_iff.2 hij)
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using hmono (Fin.le_last i.castSucc)
  · rintro ⟨⟨hsτ, hτt⟩, hr_s, hr_mono, hr_τ⟩
    refine ⟨Fin.lastCases (by simpa using hsτ) (fun i ↦ by simpa using hr_s i), ?_,
      Fin.lastCases (by simpa using hτt) (fun i ↦ by simpa using (hr_τ i).trans hτt)⟩
    intro a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> intro hab
    · simp
    · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last j))
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using hr_τ i
    · simpa [Fin.snoc_castSucc] using hr_mono (Fin.castSucc_le_castSucc_iff.1 hab)

/-- Membership of `Fin.cons r₀ r` in `intervalOrderedSimplex (n + 1) s t` splits into `r₀ ∈ [s, t]`
and
`r ∈ intervalOrderedSimplex n r₀ t`. -/
theorem cons_mem_intervalOrderedSimplex_iff {n : ℕ} {s t : ℝ} {r₀ : ℝ} {r : Fin n → ℝ} :
    Fin.cons r₀ r ∈ intervalOrderedSimplex (n + 1) s t ↔
      r₀ ∈ Set.Icc s t ∧ r ∈ intervalOrderedSimplex n r₀ t := by
  simp only [mem_intervalOrderedSimplex_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hs, hmono, ht⟩
    refine ⟨⟨hs 0, ht 0⟩, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [Fin.cons_succ] using hmono (Fin.zero_le i.succ)
    · simpa [Fin.cons_succ] using hmono (Fin.succ_le_succ_iff.2 hij)
    · simpa [Fin.cons_succ] using ht i.succ
  · rintro ⟨⟨hs0, h0t⟩, hr_0, hr_mono, hr_t⟩
    refine ⟨Fin.cases (by simpa using hs0) (fun i ↦ by simpa using hs0.trans (hr_0 i)), ?_,
      Fin.cases (by simpa using h0t) (fun i ↦ by simpa using hr_t i)⟩
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
    · simp
    · simpa [Fin.cons_succ] using hr_0 j
    · exact absurd hab (not_le_of_gt (Fin.succ_pos i))
    · simpa [Fin.cons_succ] using hr_mono (Fin.succ_le_succ_iff.1 hab)

/-- Membership of `Fin.snoc r τ` in `intervalOrderedSimplexOpen (n + 1) s t` splits into `τ ∈ (s,
t)` and
`r ∈ intervalOrderedSimplexOpen n s τ`. -/
theorem snoc_mem_intervalOrderedSimplexOpen_iff {n : ℕ} {s t : ℝ} {r : Fin n → ℝ} {τ : ℝ} :
    Fin.snoc r τ ∈ intervalOrderedSimplexOpen (n + 1) s t ↔
      τ ∈ Set.Ioo s t ∧ r ∈ intervalOrderedSimplexOpen n s τ := by
  simp only [mem_intervalOrderedSimplexOpen_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hs, hmono, ht⟩
    refine ⟨⟨?_, ?_⟩, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [Fin.snoc_last] using hs (Fin.last n)
    · simpa [Fin.snoc_last] using ht (Fin.last n)
    · simpa [Fin.snoc_castSucc] using hs i.castSucc
    · simpa [Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.2 hij)
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using hmono (Fin.castSucc_lt_last i)
  · rintro ⟨⟨hsτ, hτt⟩, hr_s, hr_mono, hr_τ⟩
    refine ⟨Fin.lastCases (by simpa using hsτ) (fun i ↦ by simpa using hr_s i), ?_,
      Fin.lastCases (by simpa using hτt) (fun i ↦ by simpa using (hr_τ i).trans hτt)⟩
    intro a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> intro hab
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (not_lt_of_ge (Fin.le_last _))
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using hr_τ i
    · simpa [Fin.snoc_castSucc] using hr_mono (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- Membership of `Fin.cons r₀ r` in `intervalOrderedSimplexOpen (n + 1) s t` splits into `r₀ ∈ (s,
t)`
and `r ∈ intervalOrderedSimplexOpen n r₀ t`. -/
theorem cons_mem_intervalOrderedSimplexOpen_iff {n : ℕ} {s t : ℝ} {r₀ : ℝ} {r : Fin n → ℝ} :
    Fin.cons r₀ r ∈ intervalOrderedSimplexOpen (n + 1) s t ↔
      r₀ ∈ Set.Ioo s t ∧ r ∈ intervalOrderedSimplexOpen n r₀ t := by
  simp only [mem_intervalOrderedSimplexOpen_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hs, hmono, ht⟩
    refine ⟨⟨hs 0, ht 0⟩, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [Fin.cons_succ] using hmono (Fin.succ_pos i)
    · simpa [Fin.cons_succ] using hmono (Fin.succ_lt_succ_iff.2 hij)
    · simpa [Fin.cons_succ] using ht i.succ
  · rintro ⟨⟨hs0, h0t⟩, hr_0, hr_mono, hr_t⟩
    refine ⟨Fin.cases (by simpa using hs0) (fun i ↦ by simpa using hs0.trans (hr_0 i)), ?_,
      Fin.cases (by simpa using h0t) (fun i ↦ by simpa using hr_t i)⟩
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab
    · exact absurd hab (lt_irrefl _)
    · simpa [Fin.cons_succ] using hr_0 j
    · exact absurd hab (not_lt_of_ge (Fin.zero_le _))
    · simpa [Fin.cons_succ] using hr_mono (Fin.succ_lt_succ_iff.1 hab)

/-- Preimage of `intervalOrderedSimplex (n + 1) s t` under the last-coordinate insertion equivalence
`(piFinSuccAbove _ (Fin.last n)).symm`. -/
theorem piFinSuccAbove_last_symm_preimage_intervalOrderedSimplex (n : ℕ) (s t : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm ⁻¹'
        intervalOrderedSimplex (n + 1) s t =
      {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc s t ∧ p.2 ∈ intervalOrderedSimplex n s p.1} := by
  ext ⟨τ, r⟩
  simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNth_last', Set.mem_ofPred_eq]
  exact snoc_mem_intervalOrderedSimplex_iff

/-- Preimage of `intervalOrderedSimplex (n + 1) s t` under the first-coordinate insertion
equivalence
`(piFinSuccAbove _ 0).symm`. -/
theorem piFinSuccAbove_zero_symm_preimage_intervalOrderedSimplex (n : ℕ) (s t : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm ⁻¹'
        intervalOrderedSimplex (n + 1) s t =
      {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc s t ∧ p.2 ∈ intervalOrderedSimplex n p.1 t} := by
  ext ⟨r₀, r⟩
  simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNth_zero', Set.mem_ofPred_eq]
  exact cons_mem_intervalOrderedSimplex_iff

/-- Base-case Bochner integral over the 0-dimensional ordered simplex `intervalOrderedSimplex 0 s
t`. -/
theorem setIntegral_intervalOrderedSimplex_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s t : ℝ) (f : (Fin 0 → ℝ) → E) :
    ∫ r in intervalOrderedSimplex 0 s t, f r = f Fin.elim0 := by
  rw [intervalOrderedSimplex_zero, setIntegral_univ, integral_unique]
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [measureReal_def, MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  rw [hvol, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

/-- Open-simplex coincidence for Lebesgue integrals (`lintegral`). -/
theorem setLIntegral_intervalOrderedSimplex_congr_open (n : ℕ) (s t : ℝ)
    (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ r in intervalOrderedSimplex n s t, f r = ∫⁻ r in intervalOrderedSimplexOpen n s t, f r :=
  setLIntegral_congr (intervalOrderedSimplexOpen_ae_eq_intervalOrderedSimplex n s t).symm

/-- Open-simplex coincidence for Bochner integrals. -/
theorem setIntegral_intervalOrderedSimplex_congr_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (s t : ℝ) (f : (Fin n → ℝ) → E) :
    ∫ r in intervalOrderedSimplex n s t, f r = ∫ r in intervalOrderedSimplexOpen n s t, f r :=
  setIntegral_congr_set (intervalOrderedSimplexOpen_ae_eq_intervalOrderedSimplex n s t).symm

/-- Tonelli peeling of `intervalOrderedSimplex (n + 1) s t` from the last coordinate (`Fin.snoc`).
Tonelli peeling of `intervalOrderedSimplex (n + 1) s t` from the last coordinate (`Fin.snoc`). -/
theorem setLIntegral_intervalOrderedSimplex_succ_last {n : ℕ} {s t : ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (intervalOrderedSimplex (n + 1) s t))) :
    ∫⁻ r in intervalOrderedSimplex (n + 1) s t, f r =
      ∫⁻ τ in Set.Icc s t, ∫⁻ r in intervalOrderedSimplex n s τ, f (Fin.snoc r τ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc s t ∧ p.2 ∈ intervalOrderedSimplex n s p.1}
  have hpre : e.symm ⁻¹' intervalOrderedSimplex (n + 1) s t = S :=
    piFinSuccAbove_last_symm_preimage_intervalOrderedSimplex n s t
  have hS : MeasurableSet S := by
    rw [← hpre]
    exact e.symm.measurable (measurableSet_intervalOrderedSimplex (n + 1) s t)
  have hmp_rest : MeasurePreserving e.symm ((volume.prod volume).restrict S)
      (volume.restrict (intervalOrderedSimplex (n + 1) s t)) := by
    rw [← hpre]
    exact hmp.restrict_preimage_emb e.symm.measurableEmbedding _
  let F : ℝ × (Fin n → ℝ) → ℝ≥0∞ := S.indicator fun p ↦ f (e.symm p)
  have hind_meas : AEMeasurable F (volume.prod volume) :=
    (aemeasurable_indicator_iff hS).2
      (AEMeasurable.comp_quasiMeasurePreserving hf hmp_rest.quasiMeasurePreserving)
  rw [← hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding f
    (intervalOrderedSimplex (n + 1) s t), hpre, ← lintegral_indicator hS]
  change ∫⁻ p, F p ∂(volume.prod volume) = _
  rw [MeasureTheory.lintegral_prod F hind_meas]
  have hslice (τ : ℝ) :
      (∫⁻ r, F (τ, r) ∂volume) =
        (Set.Icc s t).indicator
          (fun τ ↦ ∫⁻ r in intervalOrderedSimplex n s τ, f (Fin.snoc r τ)) τ := by
    by_cases hτ : τ ∈ Set.Icc s t
    · rw [Set.indicator_of_mem hτ,
      ← lintegral_indicator (measurableSet_intervalOrderedSimplex n s τ)]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [F]
      by_cases hr : r ∈ intervalOrderedSimplex n s τ
      · have he_snoc : e.symm (τ, r) = Fin.snoc r τ := by simp [e]
        rw [Set.indicator_of_mem (⟨hτ, hr⟩ : (τ, r) ∈ S), Set.indicator_of_mem hr, he_snoc]
      · have hnot : (τ, r) ∉ S := fun h ↦ hr h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    · rw [Set.indicator_of_notMem hτ]
      have hzero (r : Fin n → ℝ) : F (τ, r) = 0 := by
        have hnot : (τ, r) ∉ S := fun h ↦ hτ h.1
        exact Set.indicator_of_notMem hnot _
      simp only [hzero, lintegral_zero]
  simp_rw [hslice, lintegral_indicator measurableSet_Icc]

/-- Tonelli peeling of `intervalOrderedSimplex (n + 1) s t` from the first coordinate (`Fin.cons`).
Tonelli peeling of `intervalOrderedSimplex (n + 1) s t` from the first coordinate (`Fin.cons`). -/
theorem setLIntegral_intervalOrderedSimplex_succ_first {n : ℕ} {s t : ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (intervalOrderedSimplex (n + 1) s t))) :
    ∫⁻ r in intervalOrderedSimplex (n + 1) s t, f r =
      ∫⁻ r₀ in Set.Icc s t, ∫⁻ r in intervalOrderedSimplex n r₀ t, f (Fin.cons r₀ r) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc s t ∧ p.2 ∈ intervalOrderedSimplex n p.1 t}
  have hpre : e.symm ⁻¹' intervalOrderedSimplex (n + 1) s t = S :=
    piFinSuccAbove_zero_symm_preimage_intervalOrderedSimplex n s t
  have hS : MeasurableSet S := by
    rw [← hpre]
    exact e.symm.measurable (measurableSet_intervalOrderedSimplex (n + 1) s t)
  have hmp_rest : MeasurePreserving e.symm ((volume.prod volume).restrict S)
      (volume.restrict (intervalOrderedSimplex (n + 1) s t)) := by
    rw [← hpre]
    exact hmp.restrict_preimage_emb e.symm.measurableEmbedding _
  let F : ℝ × (Fin n → ℝ) → ℝ≥0∞ := S.indicator fun p ↦ f (e.symm p)
  have hind_meas : AEMeasurable F (volume.prod volume) :=
    (aemeasurable_indicator_iff hS).2
      (AEMeasurable.comp_quasiMeasurePreserving hf hmp_rest.quasiMeasurePreserving)
  rw [← hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding f
    (intervalOrderedSimplex (n + 1) s t), hpre, ← lintegral_indicator hS]
  change ∫⁻ p, F p ∂(volume.prod volume) = _
  rw [MeasureTheory.lintegral_prod F hind_meas]
  have hslice (r₀ : ℝ) :
      (∫⁻ r, F (r₀, r) ∂volume) =
        (Set.Icc s t).indicator
          (fun r₀ ↦ ∫⁻ r in intervalOrderedSimplex n r₀ t, f (Fin.cons r₀ r)) r₀ := by
    by_cases hr₀ : r₀ ∈ Set.Icc s t
    · rw [Set.indicator_of_mem hr₀,
      ← lintegral_indicator (measurableSet_intervalOrderedSimplex n r₀ t)]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [F]
      by_cases hr : r ∈ intervalOrderedSimplex n r₀ t
      · have he_cons : e.symm (r₀, r) = Fin.cons r₀ r := by simp [e]
        rw [Set.indicator_of_mem (⟨hr₀, hr⟩ : (r₀, r) ∈ S), Set.indicator_of_mem hr, he_cons]
      · have hnot : (r₀, r) ∉ S := fun h ↦ hr h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    · rw [Set.indicator_of_notMem hr₀]
      have hzero (r : Fin n → ℝ) : F (r₀, r) = 0 := by
        have hnot : (r₀, r) ∉ S := fun h ↦ hr₀ h.1
        exact Set.indicator_of_notMem hnot _
      simp only [hzero, lintegral_zero]
  simp_rw [hslice, lintegral_indicator measurableSet_Icc]

/-- Bochner Fubini peeling of `intervalOrderedSimplex (n + 1) s t` from the last coordinate
(`Fin.snoc`). -/
theorem setIntegral_intervalOrderedSimplex_succ_last {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {s t : ℝ} {f : (Fin (n + 1) → ℝ) → E}
    (hf : IntegrableOn f (intervalOrderedSimplex (n + 1) s t)) :
    ∫ r in intervalOrderedSimplex (n + 1) s t, f r =
      ∫ τ in Set.Icc s t, ∫ r in intervalOrderedSimplex n s τ, f (Fin.snoc r τ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc s t ∧ p.2 ∈ intervalOrderedSimplex n s p.1}
  have hpre : e.symm ⁻¹' intervalOrderedSimplex (n + 1) s t = S :=
    piFinSuccAbove_last_symm_preimage_intervalOrderedSimplex n s t
  have hS : MeasurableSet S := by
    rw [← hpre]
    exact e.symm.measurable (measurableSet_intervalOrderedSimplex (n + 1) s t)
  let F : ℝ × (Fin n → ℝ) → E := S.indicator fun p ↦ f (e.symm p)
  have hind_int : Integrable F (volume.prod volume) := by
    refine (integrable_indicator_iff hS).2 ?_
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hf
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f
    (intervalOrderedSimplex (n + 1) s t), hpre, ← integral_indicator hS]
  change ∫ p, F p ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod F hind_int]
  have hslice (τ : ℝ) :
      (∫ r, F (τ, r) ∂volume) =
        (Set.Icc s t).indicator
          (fun τ ↦ ∫ r in intervalOrderedSimplex n s τ, f (Fin.snoc r τ)) τ := by
    by_cases hτ : τ ∈ Set.Icc s t
    · rw [Set.indicator_of_mem hτ,
      ← integral_indicator (measurableSet_intervalOrderedSimplex n s τ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only [F]
      by_cases hr : r ∈ intervalOrderedSimplex n s τ
      · have he_snoc : e.symm (τ, r) = Fin.snoc r τ := by simp [e]
        rw [Set.indicator_of_mem (⟨hτ, hr⟩ : (τ, r) ∈ S), Set.indicator_of_mem hr, he_snoc]
      · have hnot : (τ, r) ∉ S := fun h ↦ hr h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    · rw [Set.indicator_of_notMem hτ]
      have hzero (r : Fin n → ℝ) : F (τ, r) = 0 := by
        have hnot : (τ, r) ∉ S := fun h ↦ hτ h.1
        exact Set.indicator_of_notMem hnot _
      simp only [hzero, integral_zero]
  simp_rw [hslice, integral_indicator measurableSet_Icc]

/-- Bochner Fubini peeling of `intervalOrderedSimplex (n + 1) s t` from the first coordinate
(`Fin.cons`). -/
theorem setIntegral_intervalOrderedSimplex_succ_first {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {s t : ℝ} {f : (Fin (n + 1) → ℝ) → E}
    (hf : IntegrableOn f (intervalOrderedSimplex (n + 1) s t)) :
    ∫ r in intervalOrderedSimplex (n + 1) s t, f r =
      ∫ r₀ in Set.Icc s t, ∫ r in intervalOrderedSimplex n r₀ t, f (Fin.cons r₀ r) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc s t ∧ p.2 ∈ intervalOrderedSimplex n p.1 t}
  have hpre : e.symm ⁻¹' intervalOrderedSimplex (n + 1) s t = S :=
    piFinSuccAbove_zero_symm_preimage_intervalOrderedSimplex n s t
  have hS : MeasurableSet S := by
    rw [← hpre]
    exact e.symm.measurable (measurableSet_intervalOrderedSimplex (n + 1) s t)
  let F : ℝ × (Fin n → ℝ) → E := S.indicator fun p ↦ f (e.symm p)
  have hind_int : Integrable F (volume.prod volume) := by
    refine (integrable_indicator_iff hS).2 ?_
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hf
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f
    (intervalOrderedSimplex (n + 1) s t), hpre, ← integral_indicator hS]
  change ∫ p, F p ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod F hind_int]
  have hslice (r₀ : ℝ) :
      (∫ r, F (r₀, r) ∂volume) =
        (Set.Icc s t).indicator
          (fun r₀ ↦ ∫ r in intervalOrderedSimplex n r₀ t, f (Fin.cons r₀ r)) r₀ := by
    by_cases hr₀ : r₀ ∈ Set.Icc s t
    · rw [Set.indicator_of_mem hr₀,
      ← integral_indicator (measurableSet_intervalOrderedSimplex n r₀ t)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only [F]
      by_cases hr : r ∈ intervalOrderedSimplex n r₀ t
      · have he_cons : e.symm (r₀, r) = Fin.cons r₀ r := by simp [e]
        rw [Set.indicator_of_mem (⟨hr₀, hr⟩ : (r₀, r) ∈ S), Set.indicator_of_mem hr, he_cons]
      · have hnot : (r₀, r) ∉ S := fun h ↦ hr h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
    · rw [Set.indicator_of_notMem hr₀]
      have hzero (r : Fin n → ℝ) : F (r₀, r) = 0 := by
        have hnot : (r₀, r) ∉ S := fun h ↦ hr₀ h.1
        exact Set.indicator_of_notMem hnot _
      simp only [hzero, integral_zero]
  simp_rw [hslice, integral_indicator measurableSet_Icc]

/-- Interval-integral form of last-coordinate peeling on `intervalOrderedSimplex (n + 1) s t` when
`s ≤ t`. -/
theorem intervalIntegral_intervalOrderedSimplex_succ_last {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {s t : ℝ} (hst : s ≤ t) {f : (Fin (n + 1) → ℝ) → E}
    (hf : IntegrableOn f (intervalOrderedSimplex (n + 1) s t)) :
    ∫ r in intervalOrderedSimplex (n + 1) s t, f r =
      ∫ τ in s..t, ∫ r in intervalOrderedSimplex n s τ, f (Fin.snoc r τ) := by
  rw [setIntegral_intervalOrderedSimplex_succ_last hf, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst]

/-- Interval-integral form of first-coordinate peeling on `intervalOrderedSimplex (n + 1) s t` when
`s ≤ t`. -/
theorem intervalIntegral_intervalOrderedSimplex_succ_first {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {s t : ℝ} (hst : s ≤ t) {f : (Fin (n + 1) → ℝ) → E}
    (hf : IntegrableOn f (intervalOrderedSimplex (n + 1) s t)) :
    ∫ r in intervalOrderedSimplex (n + 1) s t, f r =
      ∫ r₀ in s..t, ∫ r in intervalOrderedSimplex n r₀ t, f (Fin.cons r₀ r) := by
  rw [setIntegral_intervalOrderedSimplex_succ_first hf, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst]

/-! ### Gap-Coordinate Bridge and Permutation Invariance -/

private lemma piCongrLeft_symm_preimage_closedSimplex (k : ℕ) (c : ℝ)
    (σ : Equiv.Perm (Fin k)) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm ⁻¹'
        ProbabilityTheory.closedSimplex k c =
      ProbabilityTheory.closedSimplex k c := by
  ext u
  have he (i : Fin k) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm u i = u (σ i) := by
    simp [MeasurableEquiv.piCongrLeft]
  simp only [Set.mem_preimage, ProbabilityTheory.mem_closedSimplex_iff, he]
  constructor
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · simpa using hnn (σ.symm j)
    · rwa [← Equiv.sum_comp σ]
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun i ↦ hnn (σ i), ?_⟩
    rwa [Equiv.sum_comp σ]

/-- Permutation invariance of Bochner integrals over `ProbabilityTheory.closedSimplex k c`. -/
theorem setIntegral_closedSimplex_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin k)) (f : (Fin k → ℝ) → E) :
    ∫ u in ProbabilityTheory.closedSimplex k c, f (u ∘ σ) =
      ∫ u in ProbabilityTheory.closedSimplex k c, f u := by
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm
  have he_fun (u : Fin k → ℝ) : e u = u ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.piCongrLeft]
  have hres := hmp.setIntegral_preimage_emb e.measurableEmbedding f
    (ProbabilityTheory.closedSimplex k c)
  rw [piCongrLeft_symm_preimage_closedSimplex] at hres
  simpa only [he_fun] using hres

/-- Permutation invariance of Lebesgue integrals (`lintegral`) over
`ProbabilityTheory.closedSimplex k c`. -/
theorem setLIntegral_closedSimplex_perm {k : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin k))
    (f : (Fin k → ℝ) → ℝ≥0∞) :
    ∫⁻ u in ProbabilityTheory.closedSimplex k c, f (u ∘ σ) =
      ∫⁻ u in ProbabilityTheory.closedSimplex k c, f u := by
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) σ).symm
  have he_fun (u : Fin k → ℝ) : e u = u ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.piCongrLeft]
  have hres := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding f
    (ProbabilityTheory.closedSimplex k c)
  rw [piCongrLeft_symm_preimage_closedSimplex] at hres
  simpa only [he_fun] using hres

private def snocGap {n : ℕ} (c : ℝ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc u (c - ∑ j : Fin n, u j)

private lemma simplexFullGaps_comp_partialSum_shift (n : ℕ) (s t : ℝ) (u : Fin n → ℝ) :
    simplexFullGaps n s t
        ((ProbabilityTheory.partialSumEquiv n).trans (shiftMeasurableEquiv n s).symm u) =
      snocGap (t - s) u := by
  let r := (ProbabilityTheory.partialSumEquiv n).trans (shiftMeasurableEquiv n s).symm u
  funext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [snocGap, Fin.snoc_last, simplexFullGaps_last]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexFullGaps_castSucc]
    have heq : shiftMeasurableEquiv n s r = ProbabilityTheory.partialSumEquiv n u := by simp [r]
    rw [heq, (ProbabilityTheory.partialSumEquiv n).symm_apply_apply]
  · rw [snocGap, Fin.snoc_castSucc, simplexFullGaps_castSucc]
    have heq : shiftMeasurableEquiv n s r = ProbabilityTheory.partialSumEquiv n u := by simp [r]
    rw [heq, (ProbabilityTheory.partialSumEquiv n).symm_apply_apply]

private lemma sum_swapLast_aux {m : ℕ} (c : ℝ) (u : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), if i = 0 then c - ∑ j : Fin (m + 1), u j else u i) = c - u 0 := by
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero]
  rw [Fin.sum_univ_succ]
  ring

private def closedSimplexSwapLastEquiv (m : ℕ) (c : ℝ) :
    (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) where
  toFun u i := if i = 0 then c - ∑ j : Fin (m + 1), u j else u i
  invFun u i := if i = 0 then c - ∑ j : Fin (m + 1), u j else u i
  left_inv u := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, sum_swapLast_aux]; ring
    · simp [hi]
  right_inv u := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, sum_swapLast_aux]; ring
    · simp [hi]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun u : Fin (m + 1) → ℝ ↦
      if i = 0 then c - ∑ j : Fin (m + 1), u j else u i
    split_ifs
    · exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    · exact measurable_pi_apply i
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun u : Fin (m + 1) → ℝ ↦
      if i = 0 then c - ∑ j : Fin (m + 1), u j else u i
    split_ifs
    · exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    · exact measurable_pi_apply i

private lemma measurePreserving_closedSimplexSwapLastEquiv (m : ℕ) (c : ℝ) :
    MeasurePreserving (closedSimplexSwapLastEquiv m c) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let φ : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) :=
    fun p ↦ ((c - ∑ j : Fin m, p.2 j) - p.1, p.2)
  have hφ_meas : Measurable φ :=
    ((measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).comp measurable_snd)).sub measurable_fst).prodMk measurable_snd
  have hφ_mp : MeasurePreserving φ ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := by
    refine ⟨hφ_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hφ_meas hs, Measure.prod_apply_symm (hs.preimage hφ_meas),
      Measure.prod_apply_symm hs]
    refine lintegral_congr fun y ↦ ?_
    let a : ℝ := c - ∑ j : Fin m, y j
    have hpre : (fun x ↦ (x, y)) ⁻¹' (φ ⁻¹' s) =
        (fun x ↦ a - x) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
    have hline : MeasurePreserving (fun x : ℝ ↦ a - x) volume volume := by
      have hfun : (fun x : ℝ ↦ a - x) = (fun z : ℝ ↦ a + z) ∘ Neg.neg := by
        funext x; simp [sub_eq_add_neg]
      rw [hfun]
      exact (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)
    have hs_sec : MeasurableSet ((fun x : ℝ ↦ (x, y)) ⁻¹' s) :=
      hs.preimage (measurable_id'.prodMk measurable_const)
    rw [hpre, hline.measure_preimage hs_sec.nullMeasurableSet]
  have hcomp : (closedSimplexSwapLastEquiv m c : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) =
      e.symm ∘ φ ∘ e := by
    funext u i
    have he1 : (e u).1 = u 0 := rfl
    have he2 : (e u).2 = fun j : Fin m ↦ u j.succ := rfl
    change (if i = 0 then c - ∑ j : Fin (m + 1), u j else u i) = (e.symm (φ (e u))) i
    simp only [e, φ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_zero', he1, he2]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [Fin.sum_univ_succ]; ring
    · simp [Fin.succ_ne_zero]
  rw [hcomp]
  exact he.symm.comp (hφ_mp.comp he)

private lemma closedSimplexSwapLastEquiv_preimage (m : ℕ) (c : ℝ) :
    (closedSimplexSwapLastEquiv m c) ⁻¹' ProbabilityTheory.closedSimplex (m + 1) c =
      ProbabilityTheory.closedSimplex (m + 1) c := by
  ext u
  simp only [Set.mem_preimage, ProbabilityTheory.mem_closedSimplex_iff, closedSimplexSwapLastEquiv,
    Equiv.coe_fn_mk, MeasurableEquiv.coe_mk, sum_swapLast_aux, Fin.forall_fin_succ, ↓reduceIte,
    Fin.succ_ne_zero]
  constructor
  · rintro ⟨⟨h0, hsucc⟩, hle⟩
    exact ⟨⟨by linarith, hsucc⟩, by linarith⟩
  · rintro ⟨⟨h0, hsucc⟩, hle⟩
    exact ⟨⟨by linarith, hsucc⟩, by linarith⟩

private lemma snocGap_closedSimplexSwapLastEquiv (m : ℕ) (c : ℝ) (u : Fin (m + 1) → ℝ) :
    snocGap c (closedSimplexSwapLastEquiv m c u) =
      (fun i ↦ snocGap c u (Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) i)) := by
  funext i
  have hsum : (∑ j : Fin (m + 1), closedSimplexSwapLastEquiv m c u j) = c - u 0 :=
    sum_swapLast_aux c u
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [snocGap, snocGap, Fin.snoc_last, hsum, Equiv.swap_apply_right]
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    ring
  · rw [snocGap, snocGap, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have hsw : Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) (0 : Fin (m + 1)).castSucc =
          Fin.last (m + 1) := Equiv.swap_apply_left _ _
      rw [hsw, Fin.snoc_last]
      simp [closedSimplexSwapLastEquiv]
    · have hne0 : j.succ.castSucc ≠ (0 : Fin (m + 2)) := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at this
        omega
      have hnel : j.succ.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last j.succ).ne
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hnel, Fin.snoc_castSucc]
      simp [closedSimplexSwapLastEquiv, Fin.succ_ne_zero]

private def liftPermCastSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) fun i ↦ (τ i).castSucc
  invFun := Fin.lastCases (Fin.last n) fun i ↦ (τ.symm i).castSucc
  left_inv x := by refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp

private lemma liftPermCastSucc_swap {n : ℕ} (i j : Fin n) :
    liftPermCastSucc (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  ext k
  refine Fin.lastCases ?_ (fun a ↦ ?_) k
  · simp only [liftPermCastSucc, Equiv.coe_fn_mk, Fin.lastCases_last]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne.symm
      (Fin.castSucc_lt_last j).ne.symm]
  · simp only [liftPermCastSucc, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
      Equiv.swap_apply_def, Fin.castSucc_inj]
    split_ifs <;> rfl

private lemma setIntegral_closedSimplex_snoc_perm_lift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (c : ℝ) (τ : Equiv.Perm (Fin n))
    (g : (Fin (n + 1) → ℝ) → E) :
    ∫ u in ProbabilityTheory.closedSimplex n c,
        g (fun i ↦ snocGap c u (liftPermCastSucc τ i)) =
      ∫ u in ProbabilityTheory.closedSimplex n c, g (snocGap c u) := by
  have heq : ∀ u : Fin n → ℝ,
      (fun i ↦ snocGap c u (liftPermCastSucc τ i)) = snocGap c (u ∘ τ) := by
    intro u
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [snocGap, liftPermCastSucc, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.snoc_last]
      simp only [Function.comp_apply, Equiv.sum_comp]
    · simp only [snocGap, liftPermCastSucc, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
        Fin.snoc_castSucc, Function.comp_apply]
  simp_rw [heq]
  exact setIntegral_closedSimplex_perm c τ fun u ↦ g (snocGap c u)

private lemma setIntegral_closedSimplex_snoc_swap0Last {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (c : ℝ) (g : (Fin (m + 2) → ℝ) → E) :
    ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
        g (fun i ↦ snocGap c u (Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) i)) =
      ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, g (snocGap c u) := by
  let e := closedSimplexSwapLastEquiv m c
  have hmp : MeasurePreserving e volume volume := measurePreserving_closedSimplexSwapLastEquiv m c
  have hres := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun u ↦ g (snocGap c u)) (ProbabilityTheory.closedSimplex (m + 1) c)
  rw [closedSimplexSwapLastEquiv_preimage] at hres
  have heq : ∀ u : Fin (m + 1) → ℝ,
      g (snocGap c (e u)) =
        g (fun i ↦ snocGap c u (Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) i)) :=
    fun u ↦ by rw [snocGap_closedSimplexSwapLastEquiv]
  simp_rw [heq] at hres
  exact hres

private lemma setIntegral_closedSimplex_snoc_perm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (g : (Fin (n + 1) → ℝ) → E) :
    ∫ u in ProbabilityTheory.closedSimplex n c, g (fun i ↦ snocGap c u (σ i)) =
      ∫ u in ProbabilityTheory.closedSimplex n c, g (snocGap c u) := by
  cases n with
  | zero =>
    have hσ : σ = 1 := Equiv.ext fun i ↦ by
      have h1 : (σ i).1 < 1 := (σ i).2
      have h2 : i.1 < 1 := i.2
      exact Fin.ext (by simp only [Equiv.Perm.coe_one, id_eq]; omega)
    subst hσ
    rfl
  | succ m =>
    revert g
    refine Equiv.Perm.swap_induction_on σ (fun g ↦ rfl) fun τ a b _ ih g ↦ ?_
    have hcomp : ∀ g' : (Fin (m + 2) → ℝ) → E,
        ∀ τ₁ τ₂ : Equiv.Perm (Fin (m + 2)),
          (∀ h : (Fin (m + 2) → ℝ) → E, ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
              h (fun i ↦ snocGap c u (τ₁ i)) =
            ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, h (snocGap c u)) →
          (∀ h : (Fin (m + 2) → ℝ) → E, ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
              h (fun i ↦ snocGap c u (τ₂ i)) =
            ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, h (snocGap c u)) →
          ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
              g' (fun i ↦ snocGap c u ((τ₁ * τ₂) i)) =
            ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, g' (snocGap c u) := by
      intro g' τ₁ τ₂ h1 h2
      calc ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
            g' (fun i ↦ snocGap c u ((τ₁ * τ₂) i))
          = ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
              (fun v ↦ g' (fun i ↦ v (τ₂ i))) (fun i ↦ snocGap c u (τ₁ i)) := rfl
        _ = ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
              g' (fun i ↦ snocGap c u (τ₂ i)) := h1 (fun v ↦ g' fun i ↦ v (τ₂ i))
        _ = ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, g' (snocGap c u) := h2 g'
    have hswap : ∀ x y : Fin (m + 2), ∀ h : (Fin (m + 2) → ℝ) → E,
        ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
            h (fun i ↦ snocGap c u (Equiv.swap x y i)) =
          ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, h (snocGap c u) := by
      intro x y h
      have hcast : ∀ a' : Fin (m + 2), a' ≠ Fin.last (m + 1) →
          ∃ a₀ : Fin (m + 1), a₀.castSucc = a' := fun a' ha' ↦
        ⟨⟨a'.1, Nat.lt_of_le_of_ne (Fin.is_le a') (fun he ↦ ha' (Fin.ext he))⟩, Fin.ext rfl⟩
      have hswap_last : ∀ a' : Fin (m + 2), a' ≠ Fin.last (m + 1) →
          ∀ h' : (Fin (m + 2) → ℝ) → E,
            ∫ u in ProbabilityTheory.closedSimplex (m + 1) c,
                h' (fun i ↦ snocGap c u (Equiv.swap a' (Fin.last (m + 1)) i)) =
              ∫ u in ProbabilityTheory.closedSimplex (m + 1) c, h' (snocGap c u) := by
        intro a' ha' h'
        by_cases ha0 : a' = 0
        · subst ha0; exact setIntegral_closedSimplex_snoc_swap0Last c h'
        · obtain ⟨a₀, rfl⟩ := hcast a' ha'
          have hconj : Equiv.swap a₀.castSucc (Fin.last (m + 1)) =
              (liftPermCastSucc (Equiv.swap (0 : Fin (m + 1)) a₀)) *
                (Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) *
                  liftPermCastSucc (Equiv.swap (0 : Fin (m + 1)) a₀)) := by
            rw [liftPermCastSucc_swap]
            refine Equiv.ext fun k ↦ ?_
            have h0_cast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
            rw [h0_cast]
            have h0_nel : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
              intro he
              have := congrArg Fin.val he
              simp only [Fin.val_zero, Fin.val_last] at this
              omega
            by_cases hk1 : k = a₀.castSucc
            · subst hk1
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
              rw [Equiv.swap_apply_of_ne_of_ne h0_nel.symm (Ne.symm ha')]
            · by_cases hk2 : k = Fin.last (m + 1)
              · subst hk2
                simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
                rw [Equiv.swap_apply_of_ne_of_ne h0_nel.symm (Ne.symm ha'),
                  Equiv.swap_apply_right, Equiv.swap_apply_left]
              · by_cases hk3 : k = 0
                · subst hk3
                  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
                  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) h0_nel,
                    Equiv.swap_apply_of_ne_of_ne ha0 ha', Equiv.swap_apply_right]
                · simp only [Equiv.Perm.mul_apply]
                  rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne hk3 hk1,
                    Equiv.swap_apply_of_ne_of_ne hk3 hk2, Equiv.swap_apply_of_ne_of_ne hk3 hk1]
          rw [hconj]
          refine hcomp h' _ _ (setIntegral_closedSimplex_snoc_perm_lift c _) fun h'' ↦ ?_
          exact hcomp h'' _ _ (setIntegral_closedSimplex_snoc_swap0Last c)
            (setIntegral_closedSimplex_snoc_perm_lift c _)
      by_cases hx : x = Fin.last (m + 1)
      · subst hx
        by_cases hy : y = Fin.last (m + 1)
        · subst hy; simp
        · rw [Equiv.swap_comm]; exact hswap_last y hy h
      · by_cases hy : y = Fin.last (m + 1)
        · subst hy; exact hswap_last x hx h
        · obtain ⟨x₀, rfl⟩ := hcast x hx
          obtain ⟨y₀, rfl⟩ := hcast y hy
          rw [← liftPermCastSucc_swap]
          exact setIntegral_closedSimplex_snoc_perm_lift c _ h
    exact hcomp g (Equiv.swap a b) τ (hswap a b) ih

/-- **Gap-permutation invariance on `intervalOrderedSimplex n s t`.** For `s ≤ t`, permuting the
`n + 1` consecutive gaps `(r₀ - s, r₁ - r₀, …, t - r_{n-1})` leaves the Bochner integral over
`intervalOrderedSimplex n s t` invariant. -/
theorem setIntegral_intervalOrderedSimplex_comp_simplexFullGaps_perm {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {s t : ℝ} (hst : s ≤ t) (σ : Equiv.Perm (Fin (n + 1)))
    (g : (Fin (n + 1) → ℝ) → E) :
    ∫ r in intervalOrderedSimplex n s t, g (fun i ↦ simplexFullGaps n s t r (σ i)) =
      ∫ r in intervalOrderedSimplex n s t, g (simplexFullGaps n s t r) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (ProbabilityTheory.partialSumEquiv n).trans (shiftMeasurableEquiv n s).symm
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_shiftMeasurableEquiv n s).symm.comp
      (ProbabilityTheory.measurePreserving_partialSumEquiv n)
  have hpre : e ⁻¹' intervalOrderedSimplex n s t = ProbabilityTheory.closedSimplex n (t - s) :=
    partialSum_shift_preimage_intervalOrderedSimplex hst
  have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun r ↦ g (fun i ↦ simplexFullGaps n s t r (σ i))) (intervalOrderedSimplex n s t)
  have h2 := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun r ↦ g (simplexFullGaps n s t r)) (intervalOrderedSimplex n s t)
  rw [hpre] at h1 h2
  have hgap : ∀ u : Fin n → ℝ, simplexFullGaps n s t (e u) = snocGap (t - s) u :=
    simplexFullGaps_comp_partialSum_shift n s t
  simp_rw [hgap] at h1 h2
  rw [← h1, ← h2]
  exact setIntegral_closedSimplex_snoc_perm (t - s) σ g

/-- Product-kernel form of gap-permutation invariance on `intervalOrderedSimplex n s t`: permuting
the
gap factor index `φ (σ i) (simplexFullGaps n s t r i)` preserves the integral over
`intervalOrderedSimplex n s t`. -/
theorem setIntegral_intervalOrderedSimplex_prod_gaps_perm {E : Type*} [NormedCommRing E]
    [NormedAlgebra ℝ E] {n : ℕ} {s t : ℝ} (hst : s ≤ t) (σ : Equiv.Perm (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ → E) :
    ∫ r in intervalOrderedSimplex n s t, ∏ i : Fin (n + 1), φ (σ i) (simplexFullGaps n s t r i) =
      ∫ r in intervalOrderedSimplex n s t, ∏ i : Fin (n + 1), φ i (simplexFullGaps n s t r i) := by
  let g : (Fin (n + 1) → ℝ) → E := fun v ↦ ∏ i : Fin (n + 1), φ i (v i)
  have hprod (r : Fin n → ℝ) :
      (∏ i : Fin (n + 1), φ (σ i) (simplexFullGaps n s t r i)) =
        g (fun i ↦ simplexFullGaps n s t r (σ.symm i)) := by
    dsimp only [g]
    rw [← Equiv.prod_comp σ.symm (fun i ↦ φ (σ i) (simplexFullGaps n s t r i))]
    simp only [Equiv.apply_symm_apply]
  simp_rw [hprod]
  exact setIntegral_intervalOrderedSimplex_comp_simplexFullGaps_perm hst σ.symm g

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the 2-dimensional closed ordered simplex on `[1, 3]` is nonempty. -/
theorem intervalOrderedSimplex_two_nonempty : (intervalOrderedSimplex 2 (1 : ℝ) 3).Nonempty :=
  intervalOrderedSimplex_nonempty_of_le (by norm_num)

/-- Non-vacuity witness: the 2-dimensional closed ordered simplex on `[1, 3]` has Lebesgue volume
`2`. -/
theorem volume_intervalOrderedSimplex_two : volume (intervalOrderedSimplex 2 (1 : ℝ) 3) =
    ENNReal.ofReal 2 := by
  rw [volume_intervalOrderedSimplex (by norm_num)]
  norm_num [Nat.factorial]

/-- Sharpness witness: the 2-dimensional closed ordered simplex with inverted endpoints `[3, 1]`
is empty. -/
theorem intervalOrderedSimplex_two_gt_eq_empty : intervalOrderedSimplex 2 (3 : ℝ) 1 = ∅ :=
  intervalOrderedSimplex_eq_empty_of_lt (by omega) (by norm_num)

/-- Sharpness witness: the 2-dimensional closed ordered simplex with inverted endpoints `[3, 1]`
has zero volume. -/
theorem volume_intervalOrderedSimplex_two_gt : volume (intervalOrderedSimplex 2 (3 : ℝ) 1) = 0 := by
  rw [intervalOrderedSimplex_two_gt_eq_empty, measure_empty]

end MeasureTheory
