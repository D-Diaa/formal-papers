module

public import PaperLib.NumberTheory.Farey.Subinterval
public import PaperLib.NumberTheory.Farey.TotientAsymptotics

/-!
# Farey Consecutive-Denominator Pairs and Neighbor Empirical Measures

This module formalizes the normalized consecutive Farey denominator pair map $\varpi_Q$,
the raw half-open and closed neighbor empirical measures $\rho_{Q, I}$ and
$\overline{\rho}_{Q, I}$ on $\mathbb{R}^2$, their total probability completions
$\rho_{Q, I}^{\mathrm{prob}}$ and $\overline{\rho}_{Q, I}^{\mathrm{prob}}$ defaulting to the
normalized Lebesgue probability measure $m = 2\,\mathrm{vol}|_{\Omega}$ when the subinterval count
vanishes, exact Bochner integration formulas, and closed-vs-half-open comparison bounds:

- **Normalized consecutive Farey denominator pairs**: `Rat.fareyDenPair` ($1 \mapsto (1/Q, 1)$
  and $r \ne 1 \mapsto (q(r)/Q, q(\sigma_Q(r))/Q)$), component evaluation formulas, and
  support in the Farey triangle (`Rat.fareyDenPair_mem_fareyTriangle`);
- **Half-open vs closed slice comparisons**: `Rat.fareySlice_erase_one`,
  `Rat.fareySlice_eq_fareyHalfOpenSlice_of_notMem`, `Rat.fareySlice_eq_insert_one_of_mem`, and
  `Rat.fareyClosedSubintervalCount_le_fareySubintervalCount_add_one`;
- **Raw empirical neighbor measures**: `MeasureTheory.fareyNeighborMeasure` and
  `MeasureTheory.fareyClosedNeighborMeasure`, guarded at zero count, with evaluation,
  finite-measure, conditional probability-measure, Farey-triangle support, and witness theorems;
- **Total probability completions**: `MeasureTheory.ProbabilityMeasure.fareyNeighbor` and
  `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor`, agreeing with the raw empirical measures
  when the corresponding count is positive and defaulting to
  `MeasureTheory.ProbabilityMeasure.fareyTriangle` otherwise;
- **Bochner integration and closed-vs-half-open comparison bounds**:
  `MeasureTheory.integrable_fareyNeighborMeasure`, `MeasureTheory.integral_fareyNeighborMeasure`,
  `MeasureTheory.integrable_fareyClosedNeighborMeasure`,
  `MeasureTheory.integral_fareyClosedNeighborMeasure`,
  `MeasureTheory.abs_integral_fareyClosedNeighborMeasure_sub_le`,
  `MeasureTheory.abs_integral_fareyClosedNeighborMeasure_sub_bcf_le`,
  `MeasureTheory.abs_integral_toMeasure_fareyClosedNeighbor_sub_bcf_le`, and
  `MeasureTheory.abs_fareyClosedNeighborMeasure_real_sub_le`.

## Main declarations

- `Rat.fareyDenPair`, `Rat.fareyDenPair_mem_fareyTriangle`, `Rat.fareySlice_erase_one`,
  `Rat.fareyClosedSubintervalCount_le_fareySubintervalCount_add_one`
- `MeasureTheory.fareyNeighborMeasure`, `MeasureTheory.fareyClosedNeighborMeasure`,
  `MeasureTheory.isFiniteMeasure_fareyNeighborMeasure`,
  `MeasureTheory.isProbabilityMeasure_fareyNeighborMeasure`,
  `MeasureTheory.isFiniteMeasure_fareyClosedNeighborMeasure`,
  `MeasureTheory.isProbabilityMeasure_fareyClosedNeighborMeasure`,
  `MeasureTheory.fareyNeighborMeasure_compl_fareyTriangle`,
  `MeasureTheory.fareyClosedNeighborMeasure_compl_fareyTriangle`
- `MeasureTheory.ProbabilityMeasure.fareyNeighbor`,
  `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_fareyNeighbor_eq_fareyTriangle_of_eq_zero`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero`
- `MeasureTheory.integral_fareyNeighborMeasure`,
  `MeasureTheory.integral_fareyClosedNeighborMeasure`,
  `MeasureTheory.abs_integral_fareyClosedNeighborMeasure_sub_le`,
  `MeasureTheory.abs_integral_fareyClosedNeighborMeasure_sub_bcf_le`,
  `MeasureTheory.abs_integral_toMeasure_fareyClosedNeighbor_sub_bcf_le`,
  `MeasureTheory.abs_fareyClosedNeighborMeasure_real_sub_le`
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Rat

/-! ### Normalized Consecutive Farey Denominator Pairs -/

/-- Normalized consecutive Farey denominator pair $\varpi_Q(r) \in \mathbb{R}^2$ at order
$Q \in \mathbb{N}$: sends $1$ to $(1 / Q, 1)$ (cyclic continuation) and any $r \ne 1$ to
$(r.\mathrm{den} / Q,\, \sigma_Q(r).\mathrm{den} / Q)$. -/
noncomputable def fareyDenPair (Q : ℕ) (r : ℚ) : ℝ × ℝ :=
  if r = 1 then (1 / (Q : ℝ), 1)
  else ((r.den : ℝ) / (Q : ℝ), ((fareySucc Q r).den : ℝ) / (Q : ℝ))

/-- Definitional unfolding of `Rat.fareyDenPair`. -/
lemma fareyDenPair_def (Q : ℕ) (r : ℚ) :
    fareyDenPair Q r =
      if r = 1 then (1 / (Q : ℝ), 1)
      else ((r.den : ℝ) / (Q : ℝ), ((fareySucc Q r).den : ℝ) / (Q : ℝ)) := rfl

/-- Cyclic-continuation value of `Rat.fareyDenPair` at `r = 1`: `(1 / Q, 1)`. -/
@[simp, grind =]
lemma fareyDenPair_one (Q : ℕ) : fareyDenPair Q 1 = (1 / (Q : ℝ), 1) := by
  simp [fareyDenPair_def]

/-- Evaluation of `Rat.fareyDenPair Q r` for `r ≠ 1`. -/
lemma fareyDenPair_of_ne_one {Q : ℕ} {r : ℚ} (hr : r ≠ 1) :
    fareyDenPair Q r = ((r.den : ℝ) / (Q : ℝ), ((fareySucc Q r).den : ℝ) / (Q : ℝ)) := by
  simp [fareyDenPair_def, hr]

/-- The first coordinate of `Rat.fareyDenPair Q r` is `(r.den : ℝ) / Q` for all `r : ℚ`. -/
@[simp, grind =]
lemma fareyDenPair_fst (Q : ℕ) (r : ℚ) : (fareyDenPair Q r).1 = (r.den : ℝ) / (Q : ℝ) := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp
  · rw [fareyDenPair_of_ne_one hr]

/-- The second coordinate of `Rat.fareyDenPair Q r` for `r ≠ 1` is `(fareySucc Q r).den / Q`. -/
lemma fareyDenPair_snd_of_ne_one {Q : ℕ} {r : ℚ} (hr : r ≠ 1) :
    (fareyDenPair Q r).2 = ((fareySucc Q r).den : ℝ) / (Q : ℝ) := by
  rw [fareyDenPair_of_ne_one hr]

/-- At order `0`, `Rat.fareyDenPair 0 r = (0, 0)` for every `r ≠ 1`. -/
lemma fareyDenPair_zero_left_of_ne_one {r : ℚ} (hr : r ≠ 1) : fareyDenPair 0 r = (0, 0) := by
  simp [fareyDenPair_of_ne_one hr]

/-- For `1 ≤ Q`, `Rat.fareyDenPair Q 0 = (1 / Q, 1)`. -/
lemma fareyDenPair_zero_right {Q : ℕ} (hQ : 1 ≤ Q) : fareyDenPair Q 0 = (1 / (Q : ℝ), 1) := by
  rw [fareyDenPair_of_ne_one zero_ne_one, fareySucc_zero hQ, one_div,
    Rat.inv_natCast_den_of_pos hQ, Rat.den_zero]
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
  simp [div_self hQ0]

/-- Evaluation of `Rat.fareyDenPair` on the `i`-th element of the sorted Farey sequence of order
`Q ≥ 1` for `i < fareyCard Q`. -/
lemma fareyDenPair_fareyElem {Q i : ℕ} (hQ : 1 ≤ Q) (hi : i < fareyCard Q) :
    fareyDenPair Q (fareyElem Q i) =
      (((fareyElem Q i).den : ℝ) / (Q : ℝ), ((fareyElem Q (i + 1)).den : ℝ) / (Q : ℝ)) := by
  have hlt1 : fareyElem Q i < 1 := by
    rw [← fareyElem_fareyCard hQ]
    exact strictMonoOn_fareyElem hQ (by simp [hi.le]) (by simp) hi
  rw [fareyDenPair_of_ne_one hlt1.ne, fareySucc_fareyElem hQ hi]

/-- Every $Q \ge 1$ and $r \in \mathcal{F}(Q)$ satisfies $\varpi_Q(r) \in \Omega$. -/
theorem fareyDenPair_mem_fareyTriangle {Q : ℕ} (hQ : 1 ≤ Q) {r : ℚ} (hr : r ∈ fareyFinset Q) :
    fareyDenPair Q r ∈ MeasureTheory.fareyTriangle := by
  rw [MeasureTheory.mem_fareyTriangle]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  rcases eq_or_ne r 1 with rfl | hr1
  · rw [fareyDenPair_one]
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
    refine ⟨⟨by positivity, div_le_one_of_le₀ hQ1 hQpos.le⟩, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    dsimp only; linarith [show (0 : ℝ) < 1 / (Q : ℝ) from by positivity]
  · have hr_mem := mem_fareyFinset.mp hr
    have hr_ho : r ∈ fareyHalfOpenFinset Q :=
      mem_fareyHalfOpenFinset.mpr ⟨⟨hr_mem.1.1, lt_of_le_of_ne hr_mem.1.2 hr1⟩, hr_mem.2⟩
    have hcons := isConsecutiveFarey_fareySucc hr_ho
    have hden_le : (fareySucc Q r).den ≤ Q := fareySucc_den_le hr_ho
    have hadd : Q < r.den + (fareySucc Q r).den := hcons.lt_add_den
    rw [fareyDenPair_of_ne_one hr1]
    refine ⟨⟨div_pos (Nat.cast_pos.mpr r.pos) hQpos,
        div_le_one_of_le₀ (Nat.cast_le.mpr hr_mem.2) hQpos.le⟩,
      ⟨div_pos (Nat.cast_pos.mpr (fareySucc Q r).pos) hQpos,
        div_le_one_of_le₀ (Nat.cast_le.mpr hden_le) hQpos.le⟩, ?_⟩
    dsimp only; rw [← add_div, one_lt_div hQpos]; exact_mod_cast hadd

/-- For `1 ≤ Q` and `r ∈ Rat.fareyFinset Q`, `Rat.fareyDenPair Q r` lies in `(0, 1] × (0, 1]`. -/
lemma fareyDenPair_mem_Ioc_prod_Ioc {Q : ℕ} (hQ : 1 ≤ Q) {r : ℚ} (hr : r ∈ fareyFinset Q) :
    fareyDenPair Q r ∈ Set.Ioc 0 1 ×ˢ Set.Ioc 0 1 :=
  MeasureTheory.fareyTriangle_subset_Ioc_prod_Ioc (fareyDenPair_mem_fareyTriangle hQ hr)

/-- Concrete evaluation at order `2` and `r = 1 / 2`: `Rat.fareyDenPair 2 (1 / 2) = (1, 1 / 2)`. -/
lemma fareyDenPair_two_half : fareyDenPair 2 (1 / 2) = (1, 1 / 2) := by
  have hhalf_mem : (1 / 2 : ℚ) ∈ fareyFinset 2 := by
    simpa using inv_natCast_mem_fareyFinset (Q := 2) (by decide)
  have hone_mem : (1 : ℚ) ∈ fareyFinset 2 := one_mem_fareyFinset (by decide)
  have hhalf_pair : (1 / 2 : ℚ).reducedPair = (1, 2) :=
    (by norm_num [Int.pairToRat_def] : (1 / 2 : ℚ) = Int.pairToRat (1, 2)) ▸
      Rat.reducedPair_pairToRat (by decide) (by decide)
  have hone_pair : (1 : ℚ).reducedPair = (1, 1) :=
    (by norm_num [Int.pairToRat_def] : (1 : ℚ) = Int.pairToRat (1, 1)) ▸
      Rat.reducedPair_pairToRat (by decide) (by decide)
  have hhalf_den : (1 / 2 : ℚ).den = 2 := by simp [one_div]
  have hcons : IsConsecutiveFarey 2 (1 / 2) 1 := by
    refine isConsecutiveFarey_of_areFareyNeighbors_of_lt hhalf_mem hone_mem ?_
      (by rw [hhalf_den]; norm_num)
    rw [hhalf_pair, hone_pair, Int.areFareyNeighbors_iff]; norm_num
  have hsucc : fareySucc 2 (1 / 2) = 1 := (eq_fareySucc_of_isConsecutiveFarey hcons).symm
  rw [fareyDenPair_of_ne_one (by norm_num), hsucc, hhalf_den]; norm_num

/-- Non-vacuity witness for `Rat.fareyDenPair_mem_fareyTriangle`. -/
theorem exists_fareyDenPair_mem_fareyTriangle :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∃ r ∈ fareyFinset Q, fareyDenPair Q r ∈ MeasureTheory.fareyTriangle :=
  ⟨2, by decide, 0, zero_mem_fareyFinset (by decide),
    fareyDenPair_mem_fareyTriangle (by decide) (zero_mem_fareyFinset (by decide))⟩

/-- Non-tautology witness showing that `r ∈ Rat.fareyFinset Q` is needed for
`Rat.fareyDenPair Q r ∈ MeasureTheory.fareyTriangle`. -/
theorem exists_fareyDenPair_notMem_fareyTriangle :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∃ r : ℚ,
      r ∉ fareyFinset Q ∧ fareyDenPair Q r ∉ MeasureTheory.fareyTriangle := by
  refine ⟨2, by decide, 1 / 3, ?_, ?_⟩
  · rw [mem_fareyFinset]
    have hden : (1 / 3 : ℚ).den = 3 := by simp [one_div]
    omega
  · intro hmem
    have hle := (MeasureTheory.mem_fareyTriangle.mp hmem).1.2
    rw [fareyDenPair_fst] at hle
    have hden : (1 / 3 : ℚ).den = 3 := by simp [one_div]
    rw [hden] at hle; norm_num at hle

/-! ### Half-Open vs Closed Slice and Count Comparisons -/

/-- `1` never belongs to `Rat.fareyHalfOpenSlice Q I`. -/
lemma not_one_mem_fareyHalfOpenSlice (Q : ℕ) (I : Set ℝ) : (1 : ℚ) ∉ fareyHalfOpenSlice Q I :=
  fun h ↦ not_one_mem_fareyHalfOpenFinset Q (mem_fareyHalfOpenSlice.mp h).1

/-- Erasing $1$ from `Rat.fareySlice Q I` yields `Rat.fareyHalfOpenSlice Q I`. -/
theorem fareySlice_erase_one (Q : ℕ) (I : Set ℝ) :
    (fareySlice Q I).erase 1 = fareyHalfOpenSlice Q I := by
  ext r
  simp only [Finset.mem_erase, mem_fareySlice, mem_fareyHalfOpenSlice, ← fareyFinset_erase_one Q]
  tauto

/-- When `(1 : ℝ) ∉ I`, the closed slice `Rat.fareySlice Q I` coincides with
`Rat.fareyHalfOpenSlice Q I`. -/
lemma fareySlice_eq_fareyHalfOpenSlice_of_notMem {Q : ℕ} {I : Set ℝ} (hI : (1 : ℝ) ∉ I) :
    fareySlice Q I = fareyHalfOpenSlice Q I := by
  ext r; simp only [mem_fareySlice, mem_fareyHalfOpenSlice]
  refine ⟨fun ⟨hr, hrI⟩ ↦ ⟨?_, hrI⟩,
    fun ⟨hr, hrI⟩ ↦ ⟨fareyHalfOpenFinset_subset_fareyFinset Q hr, hrI⟩⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · exact False.elim (hI (by simpa using hrI))
  · have hrm := mem_fareyFinset.mp hr
    exact mem_fareyHalfOpenFinset.mpr ⟨⟨hrm.1.1, lt_of_le_of_ne hrm.1.2 hr1⟩, hrm.2⟩

/-- When `(1 : ℝ) ∉ I`, `Rat.fareyClosedSubintervalCount I Q` equals
`Rat.fareySubintervalCount I Q`. -/
lemma fareyClosedSubintervalCount_eq_fareySubintervalCount_of_notMem {I : Set ℝ}
    (hI : (1 : ℝ) ∉ I) (Q : ℕ) :
    fareyClosedSubintervalCount I Q = fareySubintervalCount I Q := by
  rw [fareyClosedSubintervalCount_def, fareySubintervalCount_def,
    fareySlice_eq_fareyHalfOpenSlice_of_notMem hI]

/-- When `1 ≤ Q` and `(1 : ℝ) ∈ I`, `Rat.fareySlice Q I` is `insert 1 (fareyHalfOpenSlice Q I)`. -/
lemma fareySlice_eq_insert_one_of_mem {Q : ℕ} (hQ : 1 ≤ Q) {I : Set ℝ} (hI : (1 : ℝ) ∈ I) :
    fareySlice Q I = insert 1 (fareyHalfOpenSlice Q I) := by
  rw [← fareySlice_erase_one Q I, Finset.insert_erase]
  exact mem_fareySlice.mpr ⟨one_mem_fareyFinset hQ, by simpa using hI⟩

/-- When `1 ≤ Q` and `(1 : ℝ) ∈ I`, `Rat.fareyClosedSubintervalCount I Q` equals
`Rat.fareySubintervalCount I Q + 1`. -/
lemma fareyClosedSubintervalCount_eq_add_one_of_mem {Q : ℕ} (hQ : 1 ≤ Q) {I : Set ℝ}
    (hI : (1 : ℝ) ∈ I) : fareyClosedSubintervalCount I Q = fareySubintervalCount I Q + 1 := by
  rw [fareyClosedSubintervalCount_def, fareySubintervalCount_def,
    fareySlice_eq_insert_one_of_mem hQ hI,
    Finset.card_insert_of_notMem (not_one_mem_fareyHalfOpenSlice Q I)]

/-- Universal one-point gap bound $\overline{N}_I(Q) \le N_I(Q) + 1$ for all $I \subseteq
\mathbb{R}$ and $Q \in \mathbb{N}$. -/
theorem fareyClosedSubintervalCount_le_fareySubintervalCount_add_one (I : Set ℝ) (Q : ℕ) :
    fareyClosedSubintervalCount I Q ≤ fareySubintervalCount I Q + 1 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · by_cases hI : (1 : ℝ) ∈ I
    · rw [fareyClosedSubintervalCount_eq_add_one_of_mem hQ hI]
    · rw [fareyClosedSubintervalCount_eq_fareySubintervalCount_of_notMem hI]; exact Nat.le_succ _

/-- Positivity of `Rat.fareySubintervalCount I Q` forces `1 ≤ Q`. -/
lemma one_le_order_of_fareySubintervalCount_pos {I : Set ℝ} {Q : ℕ}
    (hpos : 0 < fareySubintervalCount I Q) : 1 ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp at hpos
  · exact hQ

/-- Positivity of `Rat.fareyClosedSubintervalCount I Q` forces `1 ≤ Q`. -/
lemma one_le_order_of_fareyClosedSubintervalCount_pos {I : Set ℝ} {Q : ℕ}
    (hpos : 0 < fareyClosedSubintervalCount I Q) : 1 ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp at hpos
  · exact hQ

/-- Positivity of `Rat.fareySubintervalCount I Q` implies positivity of
`Rat.fareyClosedSubintervalCount I Q`. -/
lemma fareyClosedSubintervalCount_pos_of_subintervalCount_pos {I : Set ℝ} {Q : ℕ}
    (hpos : 0 < fareySubintervalCount I Q) : 0 < fareyClosedSubintervalCount I Q :=
  lt_of_lt_of_le hpos (fareySubintervalCount_le_fareyClosedSubintervalCount I Q)

end Rat

namespace MeasureTheory

/-! ### Private Helpers for Uniformly Normalized Empirical Dirac Measures -/

private lemma smul_sum_dirac_apply (S : Finset ℚ) (p : ℚ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    (((S.card : ℝ≥0∞)⁻¹) • ∑ r ∈ S, Measure.dirac (p r)) s =
      ((S.card : ℝ≥0∞)⁻¹) * ∑ r ∈ S, s.indicator 1 (p r) := by
  rw [smul_apply, smul_eq_mul, sum_apply]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ Measure.dirac_apply (p r) s

private lemma sum_indicator_eq_ncard {M : Type*} [AddCommMonoidWithOne M] (S : Finset ℚ)
    (p : ℚ → ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    (∑ r ∈ S, s.indicator (1 : ℝ × ℝ → M) (p r)) =
      (Set.ncard {r ∈ (S : Set ℚ) | p r ∈ s} : M) := by
  classical
  have hset : {r ∈ (S : Set ℚ) | p r ∈ s} = (↑(S.filter fun r ↦ p r ∈ s) : Set ℚ) := by
    ext r; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : p r ∈ s <;> simp [hr]

private lemma smul_sum_dirac_univ {S : Finset ℚ} (hS : 0 < S.card) (p : ℚ → ℝ × ℝ) :
    (((S.card : ℝ≥0∞)⁻¹) • ∑ r ∈ S, Measure.dirac (p r)) Set.univ = 1 := by
  rw [smul_sum_dirac_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.ne') (ENNReal.natCast_ne_top _)

private lemma smul_sum_dirac_compl_fareyTriangle (S : Finset ℚ) (p : ℚ → ℝ × ℝ)
    (hp : ∀ r ∈ S, p r ∈ fareyTriangle) :
    (((S.card : ℝ≥0∞)⁻¹) • ∑ r ∈ S, Measure.dirac (p r)) fareyTriangleᶜ = 0 := by
  rw [smul_sum_dirac_apply]
  have hsum0 : ∑ r ∈ S, (fareyTriangleᶜ).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hp r hr)) 1
  rw [hsum0, mul_zero]

private lemma measure_inter_fareyTriangle_of_compl_null (μ : Measure (ℝ × ℝ))
    (hnull : μ fareyTriangleᶜ = 0) (s : Set (ℝ × ℝ)) :
    μ (s ∩ fareyTriangle) = μ s := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc μ s ≤ μ (s ∩ fareyTriangle ∪ fareyTriangleᶜ) :=
        measure_mono fun x hx ↦ by
          by_cases hxt : x ∈ fareyTriangle
          · exact Or.inl ⟨hx, hxt⟩
          · exact Or.inr hxt
    _ ≤ μ (s ∩ fareyTriangle) + μ fareyTriangleᶜ := measure_union_le _ _
    _ = μ (s ∩ fareyTriangle) := by rw [hnull, add_zero]

private lemma integrable_smul_sum_dirac {E : Type*} [NormedAddCommGroup E] (S : Finset ℚ)
    (p : ℚ → ℝ × ℝ) (f : ℝ × ℝ → E) :
    Integrable f (((S.card : ℝ≥0∞)⁻¹) • ∑ r ∈ S, Measure.dirac (p r)) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, smul_zero]; exact integrable_zero_measure
  · have hsum : Integrable f (∑ r ∈ S, Measure.dirac (p r)) :=
      integrable_finsetSum_measure.mpr fun r _ ↦ integrable_dirac (by simp)
    exact hsum.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos.ne'))

private lemma integral_smul_sum_dirac (S : Finset ℚ) (p : ℚ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(((S.card : ℝ≥0∞)⁻¹) • ∑ r ∈ S, Measure.dirac (p r)) =
      (∑ r ∈ S, f (p r)) / (S.card : ℝ) := by
  rw [integral_smul_measure, integral_finsetSum_measure (fun r _ ↦ integrable_dirac (by simp)),
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ integral_dirac f (p r)

/-! ### Raw Half-Open and Closed Farey Neighbor Empirical Measures -/

/-- Raw half-open neighbor empirical measure
$\rho_{Q, I} := \frac{1}{N_I(Q)} \sum_{r \in \mathcal{F}_{[0, 1)}(Q) \cap I} \delta_{\varpi_Q(r)}$
on $\mathbb{R}^2$, guarded to return the zero measure when $N_I(Q) = 0$. -/
noncomputable def fareyNeighborMeasure (Q : ℕ) (I : Set ℝ) : Measure (ℝ × ℝ) :=
  if Rat.fareySubintervalCount I Q = 0 then 0
  else ((Rat.fareySubintervalCount I Q : ℝ≥0∞)⁻¹) •
    ∑ r ∈ Rat.fareyHalfOpenSlice Q I, Measure.dirac (Rat.fareyDenPair Q r)

/-- Raw closed neighbor empirical measure
$\overline{\rho}_{Q, I} := \frac{1}{\overline{N}_I(Q)}
\sum_{r \in \mathcal{F}(Q) \cap I} \delta_{\varpi_Q(r)}$
on $\mathbb{R}^2$, guarded to return the zero measure when $\overline{N}_I(Q) = 0$. -/
noncomputable def fareyClosedNeighborMeasure (Q : ℕ) (I : Set ℝ) : Measure (ℝ × ℝ) :=
  if Rat.fareyClosedSubintervalCount I Q = 0 then 0
  else ((Rat.fareyClosedSubintervalCount I Q : ℝ≥0∞)⁻¹) •
    ∑ r ∈ Rat.fareySlice Q I, Measure.dirac (Rat.fareyDenPair Q r)

/-- Definitional unfolding of `MeasureTheory.fareyNeighborMeasure`. -/
lemma fareyNeighborMeasure_def (Q : ℕ) (I : Set ℝ) :
    fareyNeighborMeasure Q I =
      if Rat.fareySubintervalCount I Q = 0 then 0
      else ((Rat.fareySubintervalCount I Q : ℝ≥0∞)⁻¹) •
        ∑ r ∈ Rat.fareyHalfOpenSlice Q I, Measure.dirac (Rat.fareyDenPair Q r) := rfl

/-- Definitional unfolding of `MeasureTheory.fareyClosedNeighborMeasure`. -/
lemma fareyClosedNeighborMeasure_def (Q : ℕ) (I : Set ℝ) :
    fareyClosedNeighborMeasure Q I =
      if Rat.fareyClosedSubintervalCount I Q = 0 then 0
      else ((Rat.fareyClosedSubintervalCount I Q : ℝ≥0∞)⁻¹) •
        ∑ r ∈ Rat.fareySlice Q I, Measure.dirac (Rat.fareyDenPair Q r) := rfl

/-- When `Rat.fareySubintervalCount I Q = 0`, `MeasureTheory.fareyNeighborMeasure Q I` is zero. -/
lemma fareyNeighborMeasure_eq_zero_of_card_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareySubintervalCount I Q = 0) : fareyNeighborMeasure Q I = 0 := by
  simp [fareyNeighborMeasure_def, h0]

/-- Explicit normalized sum of Dirac masses for `MeasureTheory.fareyNeighborMeasure Q I` when
`0 < Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborMeasure_eq_of_card_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) :
    fareyNeighborMeasure Q I =
      ((Rat.fareySubintervalCount I Q : ℝ≥0∞)⁻¹) •
        ∑ r ∈ Rat.fareyHalfOpenSlice Q I, Measure.dirac (Rat.fareyDenPair Q r) := by
  simp [fareyNeighborMeasure_def, hpos.ne']

/-- At order `0`, `MeasureTheory.fareyNeighborMeasure 0 I` is the zero measure. -/
@[simp, grind =]
lemma fareyNeighborMeasure_zero_left (I : Set ℝ) : fareyNeighborMeasure 0 I = 0 :=
  fareyNeighborMeasure_eq_zero_of_card_eq_zero (Rat.fareySubintervalCount_zero I)

/-- Over the empty set, `MeasureTheory.fareyNeighborMeasure Q ∅` is the zero measure. -/
@[simp, grind =]
lemma fareyNeighborMeasure_empty_right (Q : ℕ) : fareyNeighborMeasure Q ∅ = 0 :=
  fareyNeighborMeasure_eq_zero_of_card_eq_zero (Rat.fareySubintervalCount_empty Q)

/-- When `Rat.fareyClosedSubintervalCount I Q = 0`, `MeasureTheory.fareyClosedNeighborMeasure Q I`
is zero. -/
lemma fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareyClosedSubintervalCount I Q = 0) : fareyClosedNeighborMeasure Q I = 0 := by
  simp [fareyClosedNeighborMeasure_def, h0]

/-- Explicit normalized sum of Dirac masses for `MeasureTheory.fareyClosedNeighborMeasure Q I` when
`0 < Rat.fareyClosedSubintervalCount I Q`. -/
lemma fareyClosedNeighborMeasure_eq_of_card_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) :
    fareyClosedNeighborMeasure Q I =
      ((Rat.fareyClosedSubintervalCount I Q : ℝ≥0∞)⁻¹) •
        ∑ r ∈ Rat.fareySlice Q I, Measure.dirac (Rat.fareyDenPair Q r) := by
  simp [fareyClosedNeighborMeasure_def, hpos.ne']

/-- At order `0`, `MeasureTheory.fareyClosedNeighborMeasure 0 I` is the zero measure. -/
@[simp, grind =]
lemma fareyClosedNeighborMeasure_zero_left (I : Set ℝ) : fareyClosedNeighborMeasure 0 I = 0 :=
  fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero (Rat.fareyClosedSubintervalCount_zero I)

/-- Over the empty set, `MeasureTheory.fareyClosedNeighborMeasure Q ∅` is the zero measure. -/
@[simp, grind =]
lemma fareyClosedNeighborMeasure_empty_right (Q : ℕ) : fareyClosedNeighborMeasure Q ∅ = 0 :=
  fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero (Rat.fareyClosedSubintervalCount_empty Q)

/-- When `(1 : ℝ) ∉ I`, `MeasureTheory.fareyClosedNeighborMeasure Q I` coincides with
`MeasureTheory.fareyNeighborMeasure Q I`. -/
lemma fareyClosedNeighborMeasure_eq_fareyNeighborMeasure_of_notMem {Q : ℕ} {I : Set ℝ}
    (hI : (1 : ℝ) ∉ I) : fareyClosedNeighborMeasure Q I = fareyNeighborMeasure Q I := by
  rw [fareyClosedNeighborMeasure_def, fareyNeighborMeasure_def,
    Rat.fareyClosedSubintervalCount_eq_fareySubintervalCount_of_notMem hI,
    Rat.fareySlice_eq_fareyHalfOpenSlice_of_notMem hI]

/-- Evaluation of `MeasureTheory.fareyNeighborMeasure Q I` on an arbitrary subset `s ⊆ ℝ × ℝ`. -/
lemma fareyNeighborMeasure_apply (Q : ℕ) (I : Set ℝ) (s : Set (ℝ × ℝ)) :
    fareyNeighborMeasure Q I s =
      if Rat.fareySubintervalCount I Q = 0 then 0
      else ((Rat.fareySubintervalCount I Q : ℝ≥0∞)⁻¹) *
        ∑ r ∈ Rat.fareyHalfOpenSlice Q I, s.indicator 1 (Rat.fareyDenPair Q r) := by
  by_cases h0 : Rat.fareySubintervalCount I Q = 0
  · simp [fareyNeighborMeasure_eq_zero_of_card_eq_zero h0, h0]
  · rw [fareyNeighborMeasure_eq_of_card_pos (Nat.pos_of_ne_zero h0),
      ite_eq_right_iff.mpr fun h ↦ absurd h h0, Rat.fareySubintervalCount_def,
      smul_sum_dirac_apply]

/-- Evaluation of `MeasureTheory.fareyNeighborMeasure Q I s` when
`0 < Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborMeasure_apply_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    fareyNeighborMeasure Q I s =
      ((Rat.fareySubintervalCount I Q : ℝ≥0∞)⁻¹) *
        ∑ r ∈ Rat.fareyHalfOpenSlice Q I, s.indicator 1 (Rat.fareyDenPair Q r) := by
  rw [fareyNeighborMeasure_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

/-- Evaluation of `MeasureTheory.fareyNeighborMeasure Q I s` via `Set.ncard` when
`0 < Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborMeasure_apply_eq_ncard {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    fareyNeighborMeasure Q I s =
      ((Rat.fareySubintervalCount I Q : ℝ≥0∞)⁻¹) *
        (Set.ncard {r ∈ (Rat.fareyHalfOpenSlice Q I : Set ℚ) |
          Rat.fareyDenPair Q r ∈ s} : ℝ≥0∞) := by
  rw [fareyNeighborMeasure_apply_of_pos hpos, sum_indicator_eq_ncard]

/-- Real-valued evaluation of `(MeasureTheory.fareyNeighborMeasure Q I).real s`. -/
lemma fareyNeighborMeasure_real_apply (Q : ℕ) (I : Set ℝ) (s : Set (ℝ × ℝ)) :
    (fareyNeighborMeasure Q I).real s =
      if Rat.fareySubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareyHalfOpenSlice Q I, s.indicator (1 : ℝ × ℝ → ℝ) (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) := by
  by_cases h0 : Rat.fareySubintervalCount I Q = 0
  · simp [fareyNeighborMeasure_eq_zero_of_card_eq_zero h0, h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Measure.real_def,
      fareyNeighborMeasure_apply_of_pos (Nat.pos_of_ne_zero h0), sum_indicator_eq_ncard (M := ℝ≥0∞),
      sum_indicator_eq_ncard (M := ℝ), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Real-valued evaluation of `(MeasureTheory.fareyNeighborMeasure Q I).real s` when
`0 < Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborMeasure_real_apply_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    (fareyNeighborMeasure Q I).real s =
      (∑ r ∈ Rat.fareyHalfOpenSlice Q I, s.indicator (1 : ℝ × ℝ → ℝ) (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) := by
  rw [fareyNeighborMeasure_real_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

/-- Filtered-cardinality formula for `(MeasureTheory.fareyNeighborMeasure Q I).real s` when
`0 < Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborMeasure_real_apply_filter {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ))
    [DecidablePred fun r ↦ Rat.fareyDenPair Q r ∈ s] :
    (fareyNeighborMeasure Q I).real s =
      (((Rat.fareyHalfOpenSlice Q I).filter fun r ↦ Rat.fareyDenPair Q r ∈ s).card : ℝ) /
        (Rat.fareySubintervalCount I Q : ℝ) := by
  rw [fareyNeighborMeasure_real_apply_of_pos hpos, sum_indicator_eq_ncard]
  congr 1
  have hset : {r ∈ (Rat.fareyHalfOpenSlice Q I : Set ℚ) | Rat.fareyDenPair Q r ∈ s} =
      (↑((Rat.fareyHalfOpenSlice Q I).filter fun r ↦ Rat.fareyDenPair Q r ∈ s) : Set ℚ) := by
    ext r; simp
  rw [hset, Set.ncard_coe_finset]

/-- Evaluation of `MeasureTheory.fareyClosedNeighborMeasure Q I` on an arbitrary subset
`s ⊆ ℝ × ℝ`. -/
lemma fareyClosedNeighborMeasure_apply (Q : ℕ) (I : Set ℝ) (s : Set (ℝ × ℝ)) :
    fareyClosedNeighborMeasure Q I s =
      if Rat.fareyClosedSubintervalCount I Q = 0 then 0
      else ((Rat.fareyClosedSubintervalCount I Q : ℝ≥0∞)⁻¹) *
        ∑ r ∈ Rat.fareySlice Q I, s.indicator 1 (Rat.fareyDenPair Q r) := by
  by_cases h0 : Rat.fareyClosedSubintervalCount I Q = 0
  · simp [fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero h0, h0]
  · rw [fareyClosedNeighborMeasure_eq_of_card_pos (Nat.pos_of_ne_zero h0),
      ite_eq_right_iff.mpr fun h ↦ absurd h h0, Rat.fareyClosedSubintervalCount_def,
      smul_sum_dirac_apply]

/-- Evaluation of `MeasureTheory.fareyClosedNeighborMeasure Q I s` when
`0 < Rat.fareyClosedSubintervalCount I Q`. -/
lemma fareyClosedNeighborMeasure_apply_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    fareyClosedNeighborMeasure Q I s =
      ((Rat.fareyClosedSubintervalCount I Q : ℝ≥0∞)⁻¹) *
        ∑ r ∈ Rat.fareySlice Q I, s.indicator 1 (Rat.fareyDenPair Q r) := by
  rw [fareyClosedNeighborMeasure_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

/-- Evaluation of `MeasureTheory.fareyClosedNeighborMeasure Q I s` via `Set.ncard` when
`0 < Rat.fareyClosedSubintervalCount I Q`. -/
lemma fareyClosedNeighborMeasure_apply_eq_ncard {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    fareyClosedNeighborMeasure Q I s =
      ((Rat.fareyClosedSubintervalCount I Q : ℝ≥0∞)⁻¹) *
        (Set.ncard {r ∈ (Rat.fareySlice Q I : Set ℚ) | Rat.fareyDenPair Q r ∈ s} : ℝ≥0∞) := by
  rw [fareyClosedNeighborMeasure_apply_of_pos hpos, sum_indicator_eq_ncard]

/-- Real-valued evaluation of `(MeasureTheory.fareyClosedNeighborMeasure Q I).real s`. -/
lemma fareyClosedNeighborMeasure_real_apply (Q : ℕ) (I : Set ℝ) (s : Set (ℝ × ℝ)) :
    (fareyClosedNeighborMeasure Q I).real s =
      if Rat.fareyClosedSubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareySlice Q I, s.indicator (1 : ℝ × ℝ → ℝ) (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) := by
  by_cases h0 : Rat.fareyClosedSubintervalCount I Q = 0
  · simp [fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero h0, h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Measure.real_def,
      fareyClosedNeighborMeasure_apply_of_pos (Nat.pos_of_ne_zero h0),
      sum_indicator_eq_ncard (M := ℝ≥0∞), sum_indicator_eq_ncard (M := ℝ), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Real-valued evaluation of `(MeasureTheory.fareyClosedNeighborMeasure Q I).real s` when
`0 < Rat.fareyClosedSubintervalCount I Q`. -/
lemma fareyClosedNeighborMeasure_real_apply_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    (fareyClosedNeighborMeasure Q I).real s =
      (∑ r ∈ Rat.fareySlice Q I, s.indicator (1 : ℝ × ℝ → ℝ) (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) := by
  rw [fareyClosedNeighborMeasure_real_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

/-- Filtered-cardinality formula for `(MeasureTheory.fareyClosedNeighborMeasure Q I).real s` when
`0 < Rat.fareyClosedSubintervalCount I Q`. -/
lemma fareyClosedNeighborMeasure_real_apply_filter {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (s : Set (ℝ × ℝ))
    [DecidablePred fun r ↦ Rat.fareyDenPair Q r ∈ s] :
    (fareyClosedNeighborMeasure Q I).real s =
      (((Rat.fareySlice Q I).filter fun r ↦ Rat.fareyDenPair Q r ∈ s).card : ℝ) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) := by
  rw [fareyClosedNeighborMeasure_real_apply_of_pos hpos, sum_indicator_eq_ncard]
  congr 1
  have hset : {r ∈ (Rat.fareySlice Q I : Set ℚ) | Rat.fareyDenPair Q r ∈ s} =
      (↑((Rat.fareySlice Q I).filter fun r ↦ Rat.fareyDenPair Q r ∈ s) : Set ℚ) := by
    ext r; simp
  rw [hset, Set.ncard_coe_finset]

/-- Whenever $N_I(Q) > 0$, `MeasureTheory.fareyNeighborMeasure Q I` has total mass $1$. -/
theorem fareyNeighborMeasure_univ_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) : fareyNeighborMeasure Q I Set.univ = 1 := by
  rw [fareyNeighborMeasure_eq_of_card_pos hpos, Rat.fareySubintervalCount_def]
  exact smul_sum_dirac_univ (by simpa [← Rat.fareySubintervalCount_def] using hpos) _

/-- Whenever $\overline{N}_I(Q) > 0$, `MeasureTheory.fareyClosedNeighborMeasure Q I` has total
mass $1$. -/
theorem fareyClosedNeighborMeasure_univ_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) :
    fareyClosedNeighborMeasure Q I Set.univ = 1 := by
  rw [fareyClosedNeighborMeasure_eq_of_card_pos hpos, Rat.fareyClosedSubintervalCount_def]
  exact smul_sum_dirac_univ (by simpa [← Rat.fareyClosedSubintervalCount_def] using hpos) _

/-- `MeasureTheory.fareyNeighborMeasure Q I` vanishes if and only if $N_I(Q) = 0$. -/
@[simp]
theorem fareyNeighborMeasure_eq_zero_iff {Q : ℕ} {I : Set ℝ} :
    fareyNeighborMeasure Q I = 0 ↔ Rat.fareySubintervalCount I Q = 0 := by
  refine ⟨fun h ↦ ?_, fareyNeighborMeasure_eq_zero_of_card_eq_zero⟩
  by_contra hne
  have h1 := fareyNeighborMeasure_univ_of_pos (Nat.pos_of_ne_zero hne)
  rw [h, FunLike.coe_zero, Pi.zero_apply] at h1; exact zero_ne_one h1

/-- `MeasureTheory.fareyClosedNeighborMeasure Q I` vanishes if and only if
$\overline{N}_I(Q) = 0$. -/
@[simp]
theorem fareyClosedNeighborMeasure_eq_zero_iff {Q : ℕ} {I : Set ℝ} :
    fareyClosedNeighborMeasure Q I = 0 ↔ Rat.fareyClosedSubintervalCount I Q = 0 := by
  refine ⟨fun h ↦ ?_, fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero⟩
  by_contra hne
  have h1 := fareyClosedNeighborMeasure_univ_of_pos (Nat.pos_of_ne_zero hne)
  rw [h, FunLike.coe_zero, Pi.zero_apply] at h1; exact zero_ne_one h1

/-- Whenever $N_I(Q) > 0$, `MeasureTheory.fareyNeighborMeasure Q I` is a Borel probability
measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_fareyNeighborMeasure {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) :
    IsProbabilityMeasure (fareyNeighborMeasure Q I) :=
  ⟨fareyNeighborMeasure_univ_of_pos hpos⟩

/-- Whenever $\overline{N}_I(Q) > 0$, `MeasureTheory.fareyClosedNeighborMeasure Q I` is a Borel
probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_fareyClosedNeighborMeasure {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) :
    IsProbabilityMeasure (fareyClosedNeighborMeasure Q I) :=
  ⟨fareyClosedNeighborMeasure_univ_of_pos hpos⟩

/-- Every `MeasureTheory.fareyNeighborMeasure Q I` is a finite measure on $\mathbb{R}^2$. -/
instance isFiniteMeasure_fareyNeighborMeasure (Q : ℕ) (I : Set ℝ) :
    IsFiniteMeasure (fareyNeighborMeasure Q I) := by
  by_cases hpos : 0 < Rat.fareySubintervalCount I Q
  · have := isProbabilityMeasure_fareyNeighborMeasure hpos; infer_instance
  · rw [fareyNeighborMeasure_eq_zero_of_card_eq_zero (Nat.eq_zero_of_not_pos hpos)]; infer_instance

/-- Every `MeasureTheory.fareyClosedNeighborMeasure Q I` is a finite measure on
$\mathbb{R}^2$. -/
instance isFiniteMeasure_fareyClosedNeighborMeasure (Q : ℕ) (I : Set ℝ) :
    IsFiniteMeasure (fareyClosedNeighborMeasure Q I) := by
  by_cases hpos : 0 < Rat.fareyClosedSubintervalCount I Q
  · have := isProbabilityMeasure_fareyClosedNeighborMeasure hpos; infer_instance
  · rw [fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero (Nat.eq_zero_of_not_pos hpos)]
    infer_instance

/-- `MeasureTheory.fareyNeighborMeasure Q I` assigns zero mass to $\Omega^c$. -/
theorem fareyNeighborMeasure_compl_fareyTriangle (Q : ℕ) (I : Set ℝ) :
    fareyNeighborMeasure Q I fareyTriangleᶜ = 0 := by
  by_cases hpos : 0 < Rat.fareySubintervalCount I Q
  · have hQ := Rat.one_le_order_of_fareySubintervalCount_pos hpos
    rw [fareyNeighborMeasure_eq_of_card_pos hpos, Rat.fareySubintervalCount_def]
    exact smul_sum_dirac_compl_fareyTriangle _ _ fun r hr ↦ Rat.fareyDenPair_mem_fareyTriangle hQ
      (Rat.fareyHalfOpenFinset_subset_fareyFinset Q (Rat.mem_fareyHalfOpenSlice.mp hr).1)
  · rw [fareyNeighborMeasure_eq_zero_of_card_eq_zero (Nat.eq_zero_of_not_pos hpos),
      FunLike.coe_zero, Pi.zero_apply]

/-- `MeasureTheory.fareyClosedNeighborMeasure Q I` assigns zero mass to $\Omega^c$. -/
theorem fareyClosedNeighborMeasure_compl_fareyTriangle (Q : ℕ) (I : Set ℝ) :
    fareyClosedNeighborMeasure Q I fareyTriangleᶜ = 0 := by
  by_cases hpos : 0 < Rat.fareyClosedSubintervalCount I Q
  · have hQ := Rat.one_le_order_of_fareyClosedSubintervalCount_pos hpos
    rw [fareyClosedNeighborMeasure_eq_of_card_pos hpos, Rat.fareyClosedSubintervalCount_def]
    exact smul_sum_dirac_compl_fareyTriangle _ _ fun r hr ↦
      Rat.fareyDenPair_mem_fareyTriangle hQ (Rat.fareySlice_subset_fareyFinset Q I hr)
  · rw [fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero (Nat.eq_zero_of_not_pos hpos),
      FunLike.coe_zero, Pi.zero_apply]

/-- Intersecting any set $s \subseteq \mathbb{R}^2$ with $\Omega$ preserves its
`MeasureTheory.fareyNeighborMeasure Q I`-measure. -/
theorem fareyNeighborMeasure_inter_fareyTriangle (Q : ℕ) (I : Set ℝ) (s : Set (ℝ × ℝ)) :
    fareyNeighborMeasure Q I (s ∩ fareyTriangle) = fareyNeighborMeasure Q I s :=
  measure_inter_fareyTriangle_of_compl_null _ (fareyNeighborMeasure_compl_fareyTriangle Q I) s

/-- Intersecting any set $s \subseteq \mathbb{R}^2$ with $\Omega$ preserves its
`MeasureTheory.fareyClosedNeighborMeasure Q I`-measure. -/
theorem fareyClosedNeighborMeasure_inter_fareyTriangle (Q : ℕ) (I : Set ℝ) (s : Set (ℝ × ℝ)) :
    fareyClosedNeighborMeasure Q I (s ∩ fareyTriangle) = fareyClosedNeighborMeasure Q I s :=
  measure_inter_fareyTriangle_of_compl_null _
    (fareyClosedNeighborMeasure_compl_fareyTriangle Q I) s

/-- Whenever $N_I(Q) > 0$, `MeasureTheory.fareyNeighborMeasure Q I fareyTriangle = 1`. -/
theorem fareyNeighborMeasure_fareyTriangle_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) :
    fareyNeighborMeasure Q I fareyTriangle = 1 := by
  rw [← Set.univ_inter fareyTriangle, fareyNeighborMeasure_inter_fareyTriangle,
    fareyNeighborMeasure_univ_of_pos hpos]

/-- Whenever $\overline{N}_I(Q) > 0$, `MeasureTheory.fareyClosedNeighborMeasure Q I fareyTriangle
= 1`. -/
theorem fareyClosedNeighborMeasure_fareyTriangle_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) :
    fareyClosedNeighborMeasure Q I fareyTriangle = 1 := by
  rw [← Set.univ_inter fareyTriangle, fareyClosedNeighborMeasure_inter_fareyTriangle,
    fareyClosedNeighborMeasure_univ_of_pos hpos]

/-! ### Total Probability Completions on `ProbabilityMeasure (ℝ × ℝ)` -/

/-- Total probability completion $\rho_{Q, I}^{\mathrm{prob}}$ of
`MeasureTheory.fareyNeighborMeasure` on $\mathbb{R}^2$, agreeing with
`MeasureTheory.fareyNeighborMeasure Q I` when $N_I(Q) > 0$ and defaulting to
`MeasureTheory.ProbabilityMeasure.fareyTriangle` when $N_I(Q) = 0$. -/
noncomputable def ProbabilityMeasure.fareyNeighbor (Q : ℕ) (I : Set ℝ) :
    ProbabilityMeasure (ℝ × ℝ) :=
  if h : 0 < Rat.fareySubintervalCount I Q then
    ⟨fareyNeighborMeasure Q I, isProbabilityMeasure_fareyNeighborMeasure h⟩
  else ProbabilityMeasure.fareyTriangle

/-- Definitional unfolding of `MeasureTheory.ProbabilityMeasure.fareyNeighbor`. -/
lemma ProbabilityMeasure.fareyNeighbor_def (Q : ℕ) (I : Set ℝ) :
    ProbabilityMeasure.fareyNeighbor Q I =
      if h : 0 < Rat.fareySubintervalCount I Q then
        ⟨fareyNeighborMeasure Q I, isProbabilityMeasure_fareyNeighborMeasure h⟩
      else ProbabilityMeasure.fareyTriangle := rfl

/-- When `0 < Rat.fareySubintervalCount I Q`, `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I`
wraps `MeasureTheory.fareyNeighborMeasure Q I`. -/
lemma ProbabilityMeasure.fareyNeighbor_eq_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) :
    ProbabilityMeasure.fareyNeighbor Q I =
      ⟨fareyNeighborMeasure Q I, isProbabilityMeasure_fareyNeighborMeasure hpos⟩ := by
  rw [ProbabilityMeasure.fareyNeighbor_def]
  exact dite_eq_left_of_eq_true (eq_true hpos)

/-- When `Rat.fareySubintervalCount I Q = 0`, `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I`
defaults to `MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
lemma ProbabilityMeasure.fareyNeighbor_eq_fareyTriangle_of_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareySubintervalCount I Q = 0) :
    ProbabilityMeasure.fareyNeighbor Q I = ProbabilityMeasure.fareyTriangle := by
  simp [ProbabilityMeasure.fareyNeighbor_def, h0]

/-- Coercing `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I` to `Measure (ℝ × ℝ)` yields
`MeasureTheory.fareyNeighborMeasure Q I` whenever $N_I(Q) > 0$. -/
@[simp]
lemma ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) :
    (ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ)) = fareyNeighborMeasure Q I := by
  rw [ProbabilityMeasure.fareyNeighbor_eq_of_pos hpos, ProbabilityMeasure.coe_mk]

/-- Coercing `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I` to `Measure (ℝ × ℝ)` yields
`MeasureTheory.fareyTriangleMeasure` whenever $N_I(Q) = 0$. -/
lemma ProbabilityMeasure.toMeasure_fareyNeighbor_eq_fareyTriangle_of_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareySubintervalCount I Q = 0) :
    (ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ)) = fareyTriangleMeasure := by
  rw [ProbabilityMeasure.fareyNeighbor_eq_fareyTriangle_of_eq_zero h0,
    ProbabilityMeasure.toMeasure_fareyTriangle]

/-- At order `0`, `MeasureTheory.ProbabilityMeasure.fareyNeighbor 0 I` equals
`MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
@[simp]
lemma ProbabilityMeasure.fareyNeighbor_zero_left (I : Set ℝ) :
    ProbabilityMeasure.fareyNeighbor 0 I = ProbabilityMeasure.fareyTriangle :=
  ProbabilityMeasure.fareyNeighbor_eq_fareyTriangle_of_eq_zero (Rat.fareySubintervalCount_zero I)

/-- Over the empty set, `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q ∅` equals
`MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
@[simp]
lemma ProbabilityMeasure.fareyNeighbor_empty_right (Q : ℕ) :
    ProbabilityMeasure.fareyNeighbor Q ∅ = ProbabilityMeasure.fareyTriangle :=
  ProbabilityMeasure.fareyNeighbor_eq_fareyTriangle_of_eq_zero (Rat.fareySubintervalCount_empty Q)

/-- Set evaluation of `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I` when
`0 < Rat.fareySubintervalCount I Q`. -/
lemma ProbabilityMeasure.fareyNeighbor_apply_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    ProbabilityMeasure.fareyNeighbor Q I s = (fareyNeighborMeasure Q I s).toNNReal := by
  rw [ProbabilityMeasure.coeFn_def, ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos]

/-- Set evaluation of `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I` when
`Rat.fareySubintervalCount I Q = 0`. -/
lemma ProbabilityMeasure.fareyNeighbor_apply_of_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareySubintervalCount I Q = 0) (s : Set (ℝ × ℝ)) :
    ProbabilityMeasure.fareyNeighbor Q I s = ProbabilityMeasure.fareyTriangle s := by
  rw [ProbabilityMeasure.fareyNeighbor_eq_fareyTriangle_of_eq_zero h0]

/-- `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I` assigns zero mass to $\Omega^c$ for all
$Q \in \mathbb{N}$ and $I \subseteq \mathbb{R}$. -/
theorem ProbabilityMeasure.toMeasure_fareyNeighbor_compl_fareyTriangle (Q : ℕ) (I : Set ℝ) :
    (ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ)) MeasureTheory.fareyTriangleᶜ = 0 := by
  by_cases hpos : 0 < Rat.fareySubintervalCount I Q
  · rw [ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos]
    exact fareyNeighborMeasure_compl_fareyTriangle Q I
  · rw [ProbabilityMeasure.toMeasure_fareyNeighbor_eq_fareyTriangle_of_eq_zero
      (Nat.eq_zero_of_not_pos hpos), fareyTriangleMeasure_apply, Set.compl_inter_self,
      measure_empty, mul_zero]

/-- Total probability completion $\overline{\rho}_{Q, I}^{\mathrm{prob}}$ of
`MeasureTheory.fareyClosedNeighborMeasure` on $\mathbb{R}^2$, agreeing with
`MeasureTheory.fareyClosedNeighborMeasure Q I` when $\overline{N}_I(Q) > 0$ and defaulting to
`MeasureTheory.ProbabilityMeasure.fareyTriangle` when $\overline{N}_I(Q) = 0$. -/
noncomputable def ProbabilityMeasure.fareyClosedNeighbor (Q : ℕ) (I : Set ℝ) :
    ProbabilityMeasure (ℝ × ℝ) :=
  if h : 0 < Rat.fareyClosedSubintervalCount I Q then
    ⟨fareyClosedNeighborMeasure Q I, isProbabilityMeasure_fareyClosedNeighborMeasure h⟩
  else ProbabilityMeasure.fareyTriangle

/-- Definitional unfolding of `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor`. -/
lemma ProbabilityMeasure.fareyClosedNeighbor_def (Q : ℕ) (I : Set ℝ) :
    ProbabilityMeasure.fareyClosedNeighbor Q I =
      if h : 0 < Rat.fareyClosedSubintervalCount I Q then
        ⟨fareyClosedNeighborMeasure Q I, isProbabilityMeasure_fareyClosedNeighborMeasure h⟩
      else ProbabilityMeasure.fareyTriangle := rfl

/-- When `0 < Rat.fareyClosedSubintervalCount I Q`,
`MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` wraps
`MeasureTheory.fareyClosedNeighborMeasure Q I`. -/
lemma ProbabilityMeasure.fareyClosedNeighbor_eq_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) :
    ProbabilityMeasure.fareyClosedNeighbor Q I =
      ⟨fareyClosedNeighborMeasure Q I, isProbabilityMeasure_fareyClosedNeighborMeasure hpos⟩ := by
  rw [ProbabilityMeasure.fareyClosedNeighbor_def]
  exact dite_eq_left_of_eq_true (eq_true hpos)

/-- When `Rat.fareyClosedSubintervalCount I Q = 0`,
`MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` defaults to
`MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
lemma ProbabilityMeasure.fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareyClosedSubintervalCount I Q = 0) :
    ProbabilityMeasure.fareyClosedNeighbor Q I = ProbabilityMeasure.fareyTriangle := by
  simp [ProbabilityMeasure.fareyClosedNeighbor_def, h0]

/-- Coercing `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` to `Measure (ℝ × ℝ)`
yields `MeasureTheory.fareyClosedNeighborMeasure Q I` whenever $\overline{N}_I(Q) > 0$. -/
@[simp]
lemma ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) :
    (ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ)) =
      fareyClosedNeighborMeasure Q I := by
  rw [ProbabilityMeasure.fareyClosedNeighbor_eq_of_pos hpos, ProbabilityMeasure.coe_mk]

/-- Coercing `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` to `Measure (ℝ × ℝ)`
yields `MeasureTheory.fareyTriangleMeasure` whenever $\overline{N}_I(Q) = 0$. -/
lemma ProbabilityMeasure.toMeasure_fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero {Q : ℕ}
    {I : Set ℝ} (h0 : Rat.fareyClosedSubintervalCount I Q = 0) :
    (ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ)) = fareyTriangleMeasure := by
  rw [ProbabilityMeasure.fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero h0,
    ProbabilityMeasure.toMeasure_fareyTriangle]

/-- At order `0`, `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor 0 I` equals
`MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
@[simp]
lemma ProbabilityMeasure.fareyClosedNeighbor_zero_left (I : Set ℝ) :
    ProbabilityMeasure.fareyClosedNeighbor 0 I = ProbabilityMeasure.fareyTriangle :=
  ProbabilityMeasure.fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero
    (Rat.fareyClosedSubintervalCount_zero I)

/-- Over the empty set, `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q ∅` equals
`MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
@[simp]
lemma ProbabilityMeasure.fareyClosedNeighbor_empty_right (Q : ℕ) :
    ProbabilityMeasure.fareyClosedNeighbor Q ∅ = ProbabilityMeasure.fareyTriangle :=
  ProbabilityMeasure.fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero
    (Rat.fareyClosedSubintervalCount_empty Q)

/-- Set evaluation of `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` when
`0 < Rat.fareyClosedSubintervalCount I Q`. -/
lemma ProbabilityMeasure.fareyClosedNeighbor_apply_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    ProbabilityMeasure.fareyClosedNeighbor Q I s =
      (fareyClosedNeighborMeasure Q I s).toNNReal := by
  rw [ProbabilityMeasure.coeFn_def, ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos hpos]

/-- Set evaluation of `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` when
`Rat.fareyClosedSubintervalCount I Q = 0`. -/
lemma ProbabilityMeasure.fareyClosedNeighbor_apply_of_eq_zero {Q : ℕ} {I : Set ℝ}
    (h0 : Rat.fareyClosedSubintervalCount I Q = 0) (s : Set (ℝ × ℝ)) :
    ProbabilityMeasure.fareyClosedNeighbor Q I s = ProbabilityMeasure.fareyTriangle s := by
  rw [ProbabilityMeasure.fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero h0]

/-- `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` assigns zero mass to $\Omega^c$ for
all $Q \in \mathbb{N}$ and $I \subseteq \mathbb{R}$. -/
theorem ProbabilityMeasure.toMeasure_fareyClosedNeighbor_compl_fareyTriangle (Q : ℕ) (I : Set ℝ) :
    (ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ))
        MeasureTheory.fareyTriangleᶜ = 0 := by
  by_cases hpos : 0 < Rat.fareyClosedSubintervalCount I Q
  · rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos hpos]
    exact fareyClosedNeighborMeasure_compl_fareyTriangle Q I
  · rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero
      (Nat.eq_zero_of_not_pos hpos), fareyTriangleMeasure_apply, Set.compl_inter_self,
      measure_empty, mul_zero]

/-- When `(1 : ℝ) ∉ I`, `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` coincides with
`MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I`. -/
lemma ProbabilityMeasure.fareyClosedNeighbor_eq_fareyNeighbor_of_notMem {Q : ℕ} {I : Set ℝ}
    (hI : (1 : ℝ) ∉ I) :
    ProbabilityMeasure.fareyClosedNeighbor Q I = ProbabilityMeasure.fareyNeighbor Q I := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases hpos : 0 < Rat.fareySubintervalCount I Q
  · have hpos_c : 0 < Rat.fareyClosedSubintervalCount I Q :=
      Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos
    rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos hpos_c,
      ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos,
      fareyClosedNeighborMeasure_eq_fareyNeighborMeasure_of_notMem hI]
  · have h0 : Rat.fareySubintervalCount I Q = 0 := Nat.eq_zero_of_not_pos hpos
    have h0_c : Rat.fareyClosedSubintervalCount I Q = 0 := by
      rwa [Rat.fareyClosedSubintervalCount_eq_fareySubintervalCount_of_notMem hI]
    rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_eq_fareyTriangle_of_eq_zero h0_c,
      ProbabilityMeasure.toMeasure_fareyNeighbor_eq_fareyTriangle_of_eq_zero h0]

/-! ### Concrete Positive, Negative, and Separation Witnesses -/

/-- Concrete half-open subinterval count at order `2` on `[0, 1]`: equal to `2`. -/
lemma fareySubintervalCount_two_Icc : Rat.fareySubintervalCount (Set.Icc (0 : ℝ) 1) 2 = 2 := by
  have heq : Rat.fareyHalfOpenSlice 2 (Set.Icc (0 : ℝ) 1) = Rat.fareyHalfOpenFinset 2 := by
    ext r
    simp only [Rat.mem_fareyHalfOpenSlice, Rat.mem_fareyHalfOpenFinset, Set.mem_Icc]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    exact ⟨Rat.cast_nonneg.mpr h.1.1, by simpa using Rat.cast_le (K := ℝ).mpr h.1.2.le⟩
  rw [Rat.fareySubintervalCount_def, heq, ← Rat.fareyCard_def, Rat.fareyCard_two_eq]

/-- Concrete closed subinterval count at order `2` on `[0, 1]`: equal to `3`. -/
lemma fareyClosedSubintervalCount_two_Icc :
    Rat.fareyClosedSubintervalCount (Set.Icc (0 : ℝ) 1) 2 = 3 := by
  rw [Rat.fareyClosedSubintervalCount_eq_add_one_of_mem (by decide)
      (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩), fareySubintervalCount_two_Icc]

/-- Positive witness: `MeasureTheory.fareyNeighborMeasure 2 (Set.Icc 0 1)` is a probability
measure supported on `MeasureTheory.fareyTriangle`. -/
theorem isProbabilityMeasure_fareyNeighborMeasure_two_Icc :
    IsProbabilityMeasure (fareyNeighborMeasure 2 (Set.Icc (0 : ℝ) 1)) :=
  isProbabilityMeasure_fareyNeighborMeasure (by rw [fareySubintervalCount_two_Icc]; decide)

/-- Positive witness: `MeasureTheory.fareyClosedNeighborMeasure 2 (Set.Icc 0 1)` is a probability
measure supported on `MeasureTheory.fareyTriangle`. -/
theorem isProbabilityMeasure_fareyClosedNeighborMeasure_two_Icc :
    IsProbabilityMeasure (fareyClosedNeighborMeasure 2 (Set.Icc (0 : ℝ) 1)) :=
  isProbabilityMeasure_fareyClosedNeighborMeasure
    (by rw [fareyClosedSubintervalCount_two_Icc]; decide)

/-- At order $Q = 2$ on $[0, 1]$, `MeasureTheory.fareyNeighborMeasure 2 (Set.Icc 0 1)
MeasureTheory.fareyTriangle = 1`. -/
theorem fareyNeighborMeasure_two_Icc_fareyTriangle :
    fareyNeighborMeasure 2 (Set.Icc (0 : ℝ) 1) fareyTriangle = 1 :=
  fareyNeighborMeasure_fareyTriangle_of_pos (by rw [fareySubintervalCount_two_Icc]; decide)

/-- Negative witness: at $Q = 0$, `MeasureTheory.fareyNeighborMeasure 0 (Set.Icc 0 1)` is the zero
measure and not a probability measure. -/
theorem not_isProbabilityMeasure_fareyNeighborMeasure_zero :
    ¬ IsProbabilityMeasure (fareyNeighborMeasure 0 (Set.Icc (0 : ℝ) 1)) := by
  intro h; have h1 : (fareyNeighborMeasure 0 (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := h.measure_univ
  simp at h1

/-- Non-vacuity witness for `MeasureTheory.fareyNeighborMeasure` being a probability measure. -/
theorem exists_isProbabilityMeasure_fareyNeighborMeasure :
    ∃ (Q : ℕ) (I : Set ℝ), IsProbabilityMeasure (fareyNeighborMeasure Q I) :=
  ⟨2, Set.Icc 0 1, isProbabilityMeasure_fareyNeighborMeasure_two_Icc⟩

/-- Non-tautology witness for `MeasureTheory.fareyNeighborMeasure` failing to be a probability
measure. -/
theorem exists_not_isProbabilityMeasure_fareyNeighborMeasure :
    ∃ (Q : ℕ) (I : Set ℝ), ¬ IsProbabilityMeasure (fareyNeighborMeasure Q I) :=
  ⟨0, Set.Icc 0 1, not_isProbabilityMeasure_fareyNeighborMeasure_zero⟩

/-- Non-vacuity witness for `MeasureTheory.fareyClosedNeighborMeasure` being a probability
measure. -/
theorem exists_isProbabilityMeasure_fareyClosedNeighborMeasure :
    ∃ (Q : ℕ) (I : Set ℝ), IsProbabilityMeasure (fareyClosedNeighborMeasure Q I) :=
  ⟨2, Set.Icc 0 1, isProbabilityMeasure_fareyClosedNeighborMeasure_two_Icc⟩

/-- Non-tautology witness for `MeasureTheory.fareyClosedNeighborMeasure` failing to be a
probability measure. -/
theorem exists_not_isProbabilityMeasure_fareyClosedNeighborMeasure :
    ∃ (Q : ℕ) (I : Set ℝ), ¬ IsProbabilityMeasure (fareyClosedNeighborMeasure Q I) := by
  refine ⟨2, ∅, fun h ↦ ?_⟩
  have h1 : (fareyClosedNeighborMeasure 2 ∅) Set.univ = 1 := h.measure_univ; simp at h1

/-- Boundary separation witness: over $(1 / 2, 1]$ at $Q = 2$, the half-open empirical measure
vanishes whereas the closed empirical measure is a probability measure. -/
theorem fareyNeighborMeasure_two_Ioc_eq_zero_and_closed_isProbabilityMeasure :
    fareyNeighborMeasure 2 (Set.Ioc (1 / 2 : ℝ) 1) = 0 ∧
      IsProbabilityMeasure (fareyClosedNeighborMeasure 2 (Set.Ioc (1 / 2 : ℝ) 1)) := by
  have hempty : Rat.fareyHalfOpenSlice 2 (Set.Ioc (1 / 2 : ℝ) 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rcases Rat.mem_fareyHalfOpenSlice.mp hr with ⟨hrf, hr_I⟩
    rcases Rat.mem_fareyHalfOpenFinset.mp hrf with ⟨⟨hr0, hr1⟩, hden⟩
    have hnum_lt : r.num < (r.den : ℤ) := by simpa using (Rat.lt_iff r 1).mp hr1
    have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
    have hden_pos : 1 ≤ r.den := r.pos
    have hr_le : r ≤ 1 / 2 := by
      have : r.den = 1 ∨ r.den = 2 := by omega
      rcases this with hd | hd
      · have hn0 : r.num = 0 := by omega
        have hr0' : r = 0 := by rw [← Rat.num_div_den r, hn0]; simp
        rw [hr0']; norm_num
      · have hn_le : r.num ≤ 1 := by omega
        rw [← Rat.num_div_den r, hd]
        have : (r.num : ℚ) ≤ 1 := by exact_mod_cast hn_le
        linarith
    have hr_le_real : (r : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ).mpr hr_le)
    linarith [hr_I.1]
  have h0 : Rat.fareySubintervalCount (Set.Ioc (1 / 2 : ℝ) 1) 2 = 0 := by
    rw [Rat.fareySubintervalCount_def, hempty, Finset.card_empty]
  have hpos_c : 0 < Rat.fareyClosedSubintervalCount (Set.Ioc (1 / 2 : ℝ) 1) 2 := by
    rw [Rat.fareyClosedSubintervalCount_def]
    exact Finset.card_pos.mpr ⟨1, Rat.mem_fareySlice.mpr
      ⟨Rat.one_mem_fareyFinset (by decide), by norm_num⟩⟩
  exact ⟨fareyNeighborMeasure_eq_zero_of_card_eq_zero h0,
    isProbabilityMeasure_fareyClosedNeighborMeasure hpos_c⟩

/-- Nontriviality witness separating `MeasureTheory.ProbabilityMeasure.fareyNeighbor` from the
limiting Lebesgue triangle probability measure `MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
theorem ProbabilityMeasure.fareyNeighbor_two_Icc_ne_fareyTriangle :
    ProbabilityMeasure.fareyNeighbor 2 (Set.Icc (0 : ℝ) 1) ≠ ProbabilityMeasure.fareyTriangle := by
  intro heq
  let s : Set (ℝ × ℝ) := {((1 / 2 : ℝ), (1 : ℝ))}
  have hmeas :
      (ProbabilityMeasure.fareyNeighbor 2 (Set.Icc (0 : ℝ) 1) : Measure (ℝ × ℝ)) s =
        (ProbabilityMeasure.fareyTriangle : Measure (ℝ × ℝ)) s := by rw [heq]
  have hpos : 0 < Rat.fareySubintervalCount (Set.Icc (0 : ℝ) 1) 2 := by
    rw [fareySubintervalCount_two_Icc]; decide
  rw [ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos,
    ProbabilityMeasure.toMeasure_fareyTriangle, fareyNeighborMeasure_apply_of_pos hpos] at hmeas
  have h0_mem : (0 : ℚ) ∈ Rat.fareyHalfOpenSlice 2 (Set.Icc (0 : ℝ) 1) :=
    Rat.mem_fareyHalfOpenSlice.mpr ⟨Rat.zero_mem_fareyHalfOpenFinset (by decide), by norm_num⟩
  have hp0 : Rat.fareyDenPair 2 0 = ((1 / 2 : ℝ), (1 : ℝ)) := by
    rw [Rat.fareyDenPair_zero_right (by decide)]; norm_num
  have hle : (1 : ℝ≥0∞) ≤
      ∑ r ∈ Rat.fareyHalfOpenSlice 2 (Set.Icc (0 : ℝ) 1), s.indicator 1 (Rat.fareyDenPair 2 r) := by
    calc (1 : ℝ≥0∞)
        = s.indicator 1 (Rat.fareyDenPair 2 0) := by simp [s, hp0]
      _ ≤ ∑ r ∈ Rat.fareyHalfOpenSlice 2 (Set.Icc (0 : ℝ) 1),
          s.indicator 1 (Rat.fareyDenPair 2 r) :=
        Finset.single_le_sum (f := fun r ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (Rat.fareyDenPair 2 r))
          (fun _ _ ↦ bot_le) h0_mem
  have hnull : (volume : Measure (ℝ × ℝ)) s = 0 := by
    dsimp only [s]
    rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod,
      measure_singleton, zero_mul]
  have hrhs0 : fareyTriangleMeasure s = 0 := by
    rw [fareyTriangleMeasure_apply, measure_inter_null_of_null_left _ hnull, mul_zero]
  rw [hrhs0] at hmeas
  have hlhs_pos : (0 : ℝ≥0∞) <
      ((Rat.fareySubintervalCount (Set.Icc (0 : ℝ) 1) 2 : ℝ≥0∞)⁻¹) *
        ∑ r ∈ Rat.fareyHalfOpenSlice 2 (Set.Icc (0 : ℝ) 1),
          s.indicator 1 (Rat.fareyDenPair 2 r) := by
    refine ENNReal.mul_pos ?_ (lt_of_lt_of_le zero_lt_one hle).ne'
    rw [fareySubintervalCount_two_Icc]; simp
  exact hlhs_pos.ne' hmeas

/-! ### Bochner Integration Formulas and Closed-vs-Half-Open Comparison Bounds -/

/-- Every function $f : \mathbb{R}^2 \to E$ into a normed additive commutative group is Bochner
integrable with respect to `MeasureTheory.fareyNeighborMeasure Q I`. -/
theorem integrable_fareyNeighborMeasure {E : Type*} [NormedAddCommGroup E] (Q : ℕ) (I : Set ℝ)
    (f : ℝ × ℝ → E) : Integrable f (fareyNeighborMeasure Q I) := by
  by_cases hpos : 0 < Rat.fareySubintervalCount I Q
  · rw [fareyNeighborMeasure_eq_of_card_pos hpos, Rat.fareySubintervalCount_def]
    exact integrable_smul_sum_dirac _ _ f
  · rw [fareyNeighborMeasure_eq_zero_of_card_eq_zero (Nat.eq_zero_of_not_pos hpos)]
    exact integrable_zero_measure

/-- Every function $f : \mathbb{R}^2 \to E$ into a normed additive commutative group is Bochner
integrable with respect to `MeasureTheory.fareyClosedNeighborMeasure Q I`. -/
theorem integrable_fareyClosedNeighborMeasure {E : Type*} [NormedAddCommGroup E] (Q : ℕ)
    (I : Set ℝ) (f : ℝ × ℝ → E) : Integrable f (fareyClosedNeighborMeasure Q I) := by
  by_cases hpos : 0 < Rat.fareyClosedSubintervalCount I Q
  · rw [fareyClosedNeighborMeasure_eq_of_card_pos hpos, Rat.fareyClosedSubintervalCount_def]
    exact integrable_smul_sum_dirac _ _ f
  · rw [fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero (Nat.eq_zero_of_not_pos hpos)]
    exact integrable_zero_measure

/-- Exact Bochner integral formula for `MeasureTheory.fareyNeighborMeasure Q I` on arbitrary
functions $f : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem integral_fareyNeighborMeasure (Q : ℕ) (I : Set ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂fareyNeighborMeasure Q I =
      if Rat.fareySubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareyHalfOpenSlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) := by
  by_cases h0 : Rat.fareySubintervalCount I Q = 0
  · simp [fareyNeighborMeasure_eq_zero_of_card_eq_zero h0, h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      fareyNeighborMeasure_eq_of_card_pos (Nat.pos_of_ne_zero h0), Rat.fareySubintervalCount_def]
    exact integral_smul_sum_dirac _ _ f

/-- Exact Bochner integral formula for `MeasureTheory.fareyNeighborMeasure Q I` on functions
$f : \mathbb{R}^2 \to \mathbb{R}$ whenever $N_I(Q) > 0$. -/
theorem integral_fareyNeighborMeasure_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂fareyNeighborMeasure Q I =
      (∑ r ∈ Rat.fareyHalfOpenSlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) := by
  rw [integral_fareyNeighborMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

/-- Exact Bochner integral formula for `MeasureTheory.fareyClosedNeighborMeasure Q I` on arbitrary
functions $f : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem integral_fareyClosedNeighborMeasure (Q : ℕ) (I : Set ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂fareyClosedNeighborMeasure Q I =
      if Rat.fareyClosedSubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareySlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) := by
  by_cases h0 : Rat.fareyClosedSubintervalCount I Q = 0
  · simp [fareyClosedNeighborMeasure_eq_zero_of_card_eq_zero h0, h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      fareyClosedNeighborMeasure_eq_of_card_pos (Nat.pos_of_ne_zero h0),
      Rat.fareyClosedSubintervalCount_def]
    exact integral_smul_sum_dirac _ _ f

/-- Exact Bochner integral formula for `MeasureTheory.fareyClosedNeighborMeasure Q I` on
functions $f : \mathbb{R}^2 \to \mathbb{R}$ whenever $\overline{N}_I(Q) > 0$. -/
theorem integral_fareyClosedNeighborMeasure_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂fareyClosedNeighborMeasure Q I =
      (∑ r ∈ Rat.fareySlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) := by
  rw [integral_fareyClosedNeighborMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']

/-- Bochner integral formula for `MeasureTheory.fareyNeighborMeasure Q I` on continuous maps
`C(ℝ × ℝ, ℝ)`. -/
lemma integral_fareyNeighborMeasure_continuousMap (Q : ℕ) (I : Set ℝ) (f : C(ℝ × ℝ, ℝ)) :
    ∫ x, f x ∂fareyNeighborMeasure Q I =
      if Rat.fareySubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareyHalfOpenSlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) :=
  integral_fareyNeighborMeasure Q I f

/-- Bochner integral formula for `MeasureTheory.fareyClosedNeighborMeasure Q I` on continuous maps
`C(ℝ × ℝ, ℝ)`. -/
lemma integral_fareyClosedNeighborMeasure_continuousMap (Q : ℕ) (I : Set ℝ) (f : C(ℝ × ℝ, ℝ)) :
    ∫ x, f x ∂fareyClosedNeighborMeasure Q I =
      if Rat.fareyClosedSubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareySlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) :=
  integral_fareyClosedNeighborMeasure Q I f

/-- Bochner integral formula for `MeasureTheory.fareyNeighborMeasure Q I` on bounded continuous
functions `BoundedContinuousFunction (ℝ × ℝ) ℝ`. -/
lemma integral_fareyNeighborMeasure_bcf (Q : ℕ) (I : Set ℝ)
    (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    ∫ x, f x ∂fareyNeighborMeasure Q I =
      if Rat.fareySubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareyHalfOpenSlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) :=
  integral_fareyNeighborMeasure Q I f

/-- Bochner integral formula for `MeasureTheory.fareyClosedNeighborMeasure Q I` on bounded
continuous functions `BoundedContinuousFunction (ℝ × ℝ) ℝ`. -/
lemma integral_fareyClosedNeighborMeasure_bcf (Q : ℕ) (I : Set ℝ)
    (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    ∫ x, f x ∂fareyClosedNeighborMeasure Q I =
      if Rat.fareyClosedSubintervalCount I Q = 0 then 0
      else (∑ r ∈ Rat.fareySlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) :=
  integral_fareyClosedNeighborMeasure Q I f

/-- Bochner integral formula for `MeasureTheory.ProbabilityMeasure.fareyNeighbor Q I` when
$N_I(Q) > 0$. -/
theorem integral_toMeasure_fareyNeighbor_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ)) =
      (∑ r ∈ Rat.fareyHalfOpenSlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareySubintervalCount I Q : ℝ) := by
  rw [ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos,
    integral_fareyNeighborMeasure_of_pos hpos]

/-- Bochner integral formula for `MeasureTheory.ProbabilityMeasure.fareyClosedNeighbor Q I` when
$\overline{N}_I(Q) > 0$. -/
theorem integral_toMeasure_fareyClosedNeighbor_of_pos {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareyClosedSubintervalCount I Q) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ)) =
      (∑ r ∈ Rat.fareySlice Q I, f (Rat.fareyDenPair Q r)) /
        (Rat.fareyClosedSubintervalCount I Q : ℝ) := by
  rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos hpos,
    integral_fareyClosedNeighborMeasure_of_pos hpos]

/-- When `(1 : ℝ) ∉ I`, integrals against `MeasureTheory.fareyClosedNeighborMeasure Q I` agree with
integrals against `MeasureTheory.fareyNeighborMeasure Q I`. -/
lemma integral_fareyClosedNeighborMeasure_eq_of_notMem {Q : ℕ} {I : Set ℝ}
    (hI : (1 : ℝ) ∉ I) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂fareyClosedNeighborMeasure Q I = ∫ x, f x ∂fareyNeighborMeasure Q I := by
  rw [fareyClosedNeighborMeasure_eq_fareyNeighborMeasure_of_notMem hI]

private lemma abs_add_div_succ_sub_div_le {N : ℕ} (hN : 0 < N) {a₀ aSum B : ℝ}
    (hdiff : |(N : ℝ) * a₀ - aSum| ≤ (N : ℝ) * B) :
    |(a₀ + aSum) / ((N + 1 : ℕ) : ℝ) - aSum / (N : ℝ)| ≤ B / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN1_eq : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  have hsub : (a₀ + aSum) / ((N + 1 : ℕ) : ℝ) - aSum / (N : ℝ) =
      ((N : ℝ) * a₀ - aSum) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
    rw [hN1_eq]; field_simp; ring
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N + 1 : ℕ) : ℝ) := mul_pos hNpos hN1pos
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hdiff) hNpos
  rw [hsub, abs_div, abs_of_pos hden_pos]
  calc |((N : ℝ) * a₀ - aSum)| / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))
      ≤ ((N : ℝ) * B) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hdiff hden_pos.le
    _ = B / ((N + 1 : ℕ) : ℝ) := by field_simp
    _ ≤ B / (N : ℝ) := div_le_div_of_nonneg_left hB0 hNpos (by rw [hN1_eq]; linarith)

/-- Quantitative closed-vs-half-open integral comparison: whenever $N_I(Q) > 0$ and
$|f(x)| \le C$ everywhere, the difference between the closed and half-open empirical integrals of
$f$ is at most $2 C / N_I(Q)$. -/
theorem abs_integral_fareyClosedNeighborMeasure_sub_le {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (f : ℝ × ℝ → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂fareyClosedNeighborMeasure Q I - ∫ x, f x ∂fareyNeighborMeasure Q I| ≤
      2 * C / (Rat.fareySubintervalCount I Q : ℝ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hf (0, 0))
  have hNpos : (0 : ℝ) < (Rat.fareySubintervalCount I Q : ℝ) := Nat.cast_pos.mpr hpos
  by_cases hI : (1 : ℝ) ∈ I
  · have hQ := Rat.one_le_order_of_fareySubintervalCount_pos hpos
    have hpos_c : 0 < Rat.fareyClosedSubintervalCount I Q :=
      Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos
    rw [integral_fareyClosedNeighborMeasure_of_pos hpos_c,
      integral_fareyNeighborMeasure_of_pos hpos,
      Rat.fareyClosedSubintervalCount_eq_add_one_of_mem hQ hI,
      Rat.fareySlice_eq_insert_one_of_mem hQ hI,
      Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenSlice Q I)]
    set N := Rat.fareySubintervalCount I Q
    set a₀ := f (Rat.fareyDenPair Q 1)
    set aSum := ∑ r ∈ Rat.fareyHalfOpenSlice Q I, f (Rat.fareyDenPair Q r)
    have ha₀ : |a₀| ≤ C := hf _
    have haSum : |aSum| ≤ (N : ℝ) * C := by
      calc |aSum|
          ≤ ∑ r ∈ Rat.fareyHalfOpenSlice Q I, |f (Rat.fareyDenPair Q r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Rat.fareyHalfOpenSlice Q I, C := Finset.sum_le_sum fun r _ ↦ hf _
        _ = (N : ℝ) * C := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Rat.fareySubintervalCount_def]
    have hdiff : |(N : ℝ) * a₀ - aSum| ≤ (N : ℝ) * (2 * C) := by
      calc |(N : ℝ) * a₀ - aSum|
          ≤ |(N : ℝ) * a₀| + |aSum| := abs_sub _ _
        _ = (N : ℝ) * |a₀| + |aSum| := by rw [abs_mul, abs_of_pos hNpos]
        _ ≤ (N : ℝ) * C + (N : ℝ) * C := add_le_add (mul_le_mul_of_nonneg_left ha₀ hNpos.le) haSum
        _ = (N : ℝ) * (2 * C) := by ring
    exact abs_add_div_succ_sub_div_le hpos hdiff
  · rw [integral_fareyClosedNeighborMeasure_eq_of_notMem hI, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hC0) hNpos.le

/-- Quantitative closed-vs-half-open integral comparison for bounded continuous functions:
whenever $N_I(Q) > 0$,
$\left|\int f\,d\overline{\rho}_{Q, I} - \int f\,d\rho_{Q, I}\right| \le 2 \|f\| / N_I(Q)$. -/
theorem abs_integral_fareyClosedNeighborMeasure_sub_bcf_le {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    |∫ x, f x ∂fareyClosedNeighborMeasure Q I - ∫ x, f x ∂fareyNeighborMeasure Q I| ≤
      2 * ‖f‖ / (Rat.fareySubintervalCount I Q : ℝ) :=
  abs_integral_fareyClosedNeighborMeasure_sub_le hpos f fun x ↦
    (Real.norm_eq_abs (f x)).symm ▸ BoundedContinuousFunction.norm_coe_le_norm f x

/-- Quantitative closed-vs-half-open integral comparison on the probability completions
`ProbabilityMeasure.fareyClosedNeighbor` and `ProbabilityMeasure.fareyNeighbor` for bounded
functions $f : \mathbb{R}^2 \to \mathbb{R}$ when $N_I(Q) > 0$. -/
theorem abs_integral_toMeasure_fareyClosedNeighbor_sub_le {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (f : ℝ × ℝ → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ)) -
        ∫ x, f x ∂(ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ))| ≤
      2 * C / (Rat.fareySubintervalCount I Q : ℝ) := by
  have hpos_c : 0 < Rat.fareyClosedSubintervalCount I Q :=
    Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos
  rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos hpos_c,
    ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos]
  exact abs_integral_fareyClosedNeighborMeasure_sub_le hpos f hf

/-- Quantitative closed-vs-half-open integral comparison on the probability completions
`ProbabilityMeasure.fareyClosedNeighbor` and `ProbabilityMeasure.fareyNeighbor` for bounded
continuous functions $f : \mathbb{R}^2 \to_b \mathbb{R}$ when $N_I(Q) > 0$. -/
theorem abs_integral_toMeasure_fareyClosedNeighbor_sub_bcf_le {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    |∫ x, f x ∂(ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ)) -
        ∫ x, f x ∂(ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ))| ≤
      2 * ‖f‖ / (Rat.fareySubintervalCount I Q : ℝ) :=
  abs_integral_toMeasure_fareyClosedNeighbor_sub_le hpos f fun x ↦
    (Real.norm_eq_abs (f x)).symm ▸ BoundedContinuousFunction.norm_coe_le_norm f x

/-- Sharp set-wise difference bound between the closed and half-open empirical measures: whenever
$N_I(Q) > 0$, $\left|\overline{\rho}_{Q, I}(s) - \rho_{Q, I}(s)\right| \le 1 / N_I(Q)$ for every
subset $s \subseteq \mathbb{R}^2$. -/
theorem abs_fareyClosedNeighborMeasure_real_sub_le {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    |(fareyClosedNeighborMeasure Q I).real s - (fareyNeighborMeasure Q I).real s| ≤
      1 / (Rat.fareySubintervalCount I Q : ℝ) := by
  have hNpos : (0 : ℝ) < (Rat.fareySubintervalCount I Q : ℝ) := Nat.cast_pos.mpr hpos
  by_cases hI : (1 : ℝ) ∈ I
  · have hQ := Rat.one_le_order_of_fareySubintervalCount_pos hpos
    have hpos_c : 0 < Rat.fareyClosedSubintervalCount I Q :=
      Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos
    rw [fareyClosedNeighborMeasure_real_apply_of_pos hpos_c,
      fareyNeighborMeasure_real_apply_of_pos hpos,
      Rat.fareyClosedSubintervalCount_eq_add_one_of_mem hQ hI,
      Rat.fareySlice_eq_insert_one_of_mem hQ hI,
      Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenSlice Q I)]
    set N := Rat.fareySubintervalCount I Q
    set a₀ := s.indicator (1 : ℝ × ℝ → ℝ) (Rat.fareyDenPair Q 1)
    set aSum := ∑ r ∈ Rat.fareyHalfOpenSlice Q I,
      s.indicator (1 : ℝ × ℝ → ℝ) (Rat.fareyDenPair Q r)
    have hind_bounds : ∀ x : ℝ × ℝ, 0 ≤ s.indicator (1 : ℝ × ℝ → ℝ) x ∧
        s.indicator (1 : ℝ × ℝ → ℝ) x ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]
    have ha₀_0 : 0 ≤ a₀ := (hind_bounds _).1
    have ha₀_1 : a₀ ≤ 1 := (hind_bounds _).2
    have haSum_0 : 0 ≤ aSum := Finset.sum_nonneg fun r _ ↦ (hind_bounds _).1
    have haSum_le : aSum ≤ (N : ℝ) := by
      calc aSum
          ≤ ∑ _r ∈ Rat.fareyHalfOpenSlice Q I, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ (hind_bounds _).2
        _ = (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Rat.fareySubintervalCount_def]
    have hdiff : |(N : ℝ) * a₀ - aSum| ≤ (N : ℝ) * 1 := by
      rw [mul_one]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hmul : 0 ≤ (N : ℝ) * a₀ := mul_nonneg hNpos.le ha₀_0; linarith
      · have hmul : (N : ℝ) * a₀ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left ha₀_1 hNpos.le; linarith
    exact abs_add_div_succ_sub_div_le hpos hdiff
  · rw [fareyClosedNeighborMeasure_eq_fareyNeighborMeasure_of_notMem hI, sub_self, abs_zero]
    exact one_div_nonneg.mpr hNpos.le

/-- Sharp set-wise difference bound on the probability completions
`ProbabilityMeasure.fareyClosedNeighbor` and `ProbabilityMeasure.fareyNeighbor` whenever
$N_I(Q) > 0$. -/
theorem abs_toMeasure_fareyClosedNeighbor_real_sub_le {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (s : Set (ℝ × ℝ)) :
    |(ProbabilityMeasure.fareyClosedNeighbor Q I : Measure (ℝ × ℝ)).real s -
        (ProbabilityMeasure.fareyNeighbor Q I : Measure (ℝ × ℝ)).real s| ≤
      1 / (Rat.fareySubintervalCount I Q : ℝ) := by
  have hpos_c : 0 < Rat.fareyClosedSubintervalCount I Q :=
    Rat.fareyClosedSubintervalCount_pos_of_subintervalCount_pos hpos
  rw [ProbabilityMeasure.toMeasure_fareyClosedNeighbor_of_pos hpos_c,
    ProbabilityMeasure.toMeasure_fareyNeighbor_of_pos hpos]
  exact abs_fareyClosedNeighborMeasure_real_sub_le hpos s

end MeasureTheory
