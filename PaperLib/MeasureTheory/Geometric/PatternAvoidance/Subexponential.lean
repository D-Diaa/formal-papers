module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-!
# Pattern Avoidance for Subexponential Sequences

This module formalizes the Kolountzakis–Papageorgiou (2022) theorem: every sequence `a : ℕ → ℝ`
of strictly positive reals with consecutive gaps at least `1` and subexponential growth
`log (a n) / n → 0` can be avoided (up to arbitrary nonzero affine similarity) by a closed set
`E ⊆ ℝ` having density at least `1 - ε` in every unit interval `[t, t + 1]`.

## Main definitions

* `PaperLib.MeasureTheory.ContainsSimilarCopy`: predicate stating that a set `E ⊆ ℝ` contains an
  affine similar copy `(fun x ↦ a * x + b) '' S` (`a ≠ 0`) of a pattern `S ⊆ ℝ`.

## Main results

* `PaperLib.MeasureTheory.containsSimilarCopy_def`,
  `PaperLib.MeasureTheory.containsSimilarCopy_iff`,
  `PaperLib.MeasureTheory.ContainsSimilarCopy.mono_left`,
  `PaperLib.MeasureTheory.ContainsSimilarCopy.mono_right`,
  `PaperLib.MeasureTheory.containsSimilarCopy_preimage_neg`,
  `PaperLib.MeasureTheory.not_containsSimilarCopy_empty`,
  `PaperLib.MeasureTheory.containsSimilarCopy_empty_right`,
  `PaperLib.MeasureTheory.containsSimilarCopy_univ`,
  `PaperLib.MeasureTheory.containsSimilarCopy_self`,
  `PaperLib.MeasureTheory.containsSimilarCopy_singleton`,
  `PaperLib.MeasureTheory.not_containsSimilarCopy_of_bdd_of_not_bddAbove`,
  `PaperLib.MeasureTheory.not_containsSimilarCopy_Icc_of_not_bddAbove`:
  order, symmetry, degenerate, and bounded-ambient properties of `ContainsSimilarCopy`.
* `PaperLib.MeasureTheory.exists_isClosed_avoiding_similarCopy_Icc`: avoidance on any compact
  positive scaling interval `[x₀, x₁]` with uniform unit-interval density at least `1 - δ₀`.
* `PaperLib.MeasureTheory.exists_isClosed_avoiding_similarCopy_of_subexponential`:
  Kolountzakis–Papageorgiou closed-set avoidance theorem for subexponential sequences.
* `PaperLib.MeasureTheory.exists_measurable_avoiding_similarCopy_of_subexponential`:
  measurable-set real-volume formulation of the Kolountzakis–Papageorgiou theorem.
* `PaperLib.MeasureTheory.exists_isClosed_avoiding_similarCopy_nat_succ` and
  `PaperLib.MeasureTheory.exists_isClosed_avoiding_similarCopy_sq_succ`: concrete non-vacuity
  witnesses for `a n = n + 1` and `a n = (n + 1) ^ 2`.

## References

* M. N. Kolountzakis and E. Papageorgiou, *Large sets containing no copies of a given infinite
  sequence*, `arXiv:2208.02637` (2022).
* M. N. Kolountzakis, *Infinite patterns that can be avoided by measure*, Bull. London Math. Soc.
  29 (1997), `doi:10.1112/s0024609397003056`.
* R. E. Svetic, *The Erdős similarity problem: a survey*, Real Anal. Exchange 26 (2000),
  `doi:10.2307/44154057`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`.
* K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, John Wiley & Sons
  (2003), `doi:10.1002/0470013850`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section SimilarCopy

/-- A set `E ⊆ ℝ` *contains a similar copy* of `S ⊆ ℝ` if there exist `a b : ℝ` with `a ≠ 0`
such that `(fun x ↦ a * x + b) '' S ⊆ E`. -/
def ContainsSimilarCopy (E S : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ (fun x ↦ a * x + b) '' S ⊆ E

/-- Definitional unfolding of `PaperLib.MeasureTheory.ContainsSimilarCopy`. -/
theorem containsSimilarCopy_def (E S : Set ℝ) :
    ContainsSimilarCopy E S = (∃ a b : ℝ, a ≠ 0 ∧ (fun x ↦ a * x + b) '' S ⊆ E) := by
  rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.ContainsSimilarCopy`. -/
@[grind =]
theorem containsSimilarCopy_iff {E S : Set ℝ} :
    ContainsSimilarCopy E S ↔ ∃ a b : ℝ, a ≠ 0 ∧ (fun x ↦ a * x + b) '' S ⊆ E :=
  Iff.rfl

/-- Monotonicity of `PaperLib.MeasureTheory.ContainsSimilarCopy` in the ambient set `E`. -/
theorem ContainsSimilarCopy.mono_left {E E' S : Set ℝ} (h : ContainsSimilarCopy E S)
    (hEE' : E ⊆ E') : ContainsSimilarCopy E' S := by
  rcases h with ⟨a, b, ha, hsub⟩
  exact ⟨a, b, ha, hsub.trans hEE'⟩

/-- Antitonicity of `PaperLib.MeasureTheory.ContainsSimilarCopy` in the pattern `S`. -/
theorem ContainsSimilarCopy.mono_right {E S S' : Set ℝ} (h : ContainsSimilarCopy E S')
    (hSS' : S ⊆ S') : ContainsSimilarCopy E S := by
  rcases h with ⟨a, b, ha, hsub⟩
  exact ⟨a, b, ha, (Set.image_mono hSS').trans hsub⟩

/-- Reflection symmetry: `Neg.neg ⁻¹' E` contains a similar copy of `S` if and only if `E` does. -/
theorem containsSimilarCopy_preimage_neg (E S : Set ℝ) :
    ContainsSimilarCopy (Neg.neg ⁻¹' E) S ↔ ContainsSimilarCopy E S := by
  constructor <;> rintro ⟨a, b, ha, hsub⟩ <;> refine ⟨-a, -b, neg_ne_zero.2 ha, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : a * x + b ∈ Neg.neg ⁻¹' E := hsub ⟨x, hx, rfl⟩
    change -(a * x + b) ∈ E at hmem
    convert hmem using 1
    ring
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : a * x + b ∈ E := hsub ⟨x, hx, rfl⟩
    change -((-a) * x + (-b)) ∈ E
    convert hmem using 1
    ring

/-- No nonempty pattern `S` has a similar copy in `∅`. -/
theorem not_containsSimilarCopy_empty {S : Set ℝ} (hS : S.Nonempty) :
    ¬ ContainsSimilarCopy ∅ S := by
  rintro ⟨a, b, _, hsub⟩
  obtain ⟨x, hx⟩ := hS
  exact hsub ⟨x, hx, rfl⟩

/-- Every ambient set `E : Set ℝ` contains a similar copy of the empty pattern `∅`. -/
theorem containsSimilarCopy_empty_right (E : Set ℝ) : ContainsSimilarCopy E ∅ :=
  ⟨1, 0, one_ne_zero, by simp⟩

/-- `Set.univ` contains a similar copy of every pattern `S : Set ℝ`. -/
theorem containsSimilarCopy_univ (S : Set ℝ) : ContainsSimilarCopy Set.univ S :=
  ⟨1, 0, one_ne_zero, Set.subset_univ _⟩

/-- Every set `S : Set ℝ` contains a similar copy of itself. -/
theorem containsSimilarCopy_self (S : Set ℝ) : ContainsSimilarCopy S S :=
  ⟨1, 0, one_ne_zero, by simp⟩

/-- Every nonempty set `E : Set ℝ` contains a similar copy of any singleton `{x}`. -/
theorem containsSimilarCopy_singleton {E : Set ℝ} (hE : E.Nonempty) (x : ℝ) :
    ContainsSimilarCopy E {x} := by
  obtain ⟨e, he⟩ := hE
  refine ⟨1, e - x, one_ne_zero, ?_⟩
  simpa [one_mul, add_sub_cancel] using he

/-- A bounded subset `E ⊆ ℝ` cannot contain a similar copy of a set `S` unbounded above. -/
theorem not_containsSimilarCopy_of_bdd_of_not_bddAbove {E S : Set ℝ}
    (hE_above : BddAbove E) (hE_below : BddBelow E) (hS : ¬ BddAbove S) :
    ¬ ContainsSimilarCopy E S := by
  rintro ⟨a, b, ha, hsub⟩
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · obtain ⟨l, hl⟩ := hE_below
    have hnot : ¬ ∀ x ∈ S, x ≤ (l - b) / a := fun hbd ↦ hS ⟨(l - b) / a, hbd⟩
    push Not at hnot
    obtain ⟨x, hxS, hx⟩ := hnot
    have hlt : a * x + b < l := by
      have hmul : a * x < a * ((l - b) / a) := mul_lt_mul_of_neg_left hx ha_neg
      rw [mul_div_cancel₀ _ ha_neg.ne] at hmul
      linarith
    exact absurd (hl (hsub ⟨x, hxS, rfl⟩)) (not_le_of_gt hlt)
  · obtain ⟨u, hu⟩ := hE_above
    have hnot : ¬ ∀ x ∈ S, x ≤ (u - b) / a := fun hbd ↦ hS ⟨(u - b) / a, hbd⟩
    push Not at hnot
    obtain ⟨x, hxS, hx⟩ := hnot
    have hgt : u < a * x + b := by
      have hmul : a * ((u - b) / a) < a * x := mul_lt_mul_of_pos_left hx ha_pos
      rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
      linarith
    exact absurd (hu (hsub ⟨x, hxS, rfl⟩)) (not_le_of_gt hgt)

/-- No compact interval `Set.Icc c d` contains a similar copy of a set `S` unbounded above. -/
theorem not_containsSimilarCopy_Icc_of_not_bddAbove (c d : ℝ) {S : Set ℝ}
    (hS : ¬ BddAbove S) : ¬ ContainsSimilarCopy (Set.Icc c d) S :=
  not_containsSimilarCopy_of_bdd_of_not_bddAbove bddAbove_Icc bddBelow_Icc hS

end SimilarCopy

section AsymptoticHelpers

private lemma monotone_of_step_one {a : ℕ → ℝ} (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n) :
    Monotone a :=
  monotone_nat_of_le_succ fun n ↦ by linarith [ha_gap n]

private lemma step_ge_one_of_lt {a : ℕ → ℝ} (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n)
    {i j : ℕ} (hij : i < j) : a i + 1 ≤ a j :=
  le_trans (by linarith [ha_gap i]) (monotone_of_step_one ha_gap hij)

private lemma nat_lt_of_step_one {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n) (n : ℕ) : (n : ℝ) < a n := by
  induction n with
  | zero => simpa using ha_pos 0
  | succ k ih =>
    push_cast
    linarith [ha_gap k]

private lemma tendsto_add_one_sq_mul_pow_zero {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n)
    (ha_subexp : Tendsto (fun n ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 0))
    {p : ℝ} (hp_pos : 0 < p) (hp_lt : p < 1) :
    Tendsto (fun N : ℕ ↦ (a N + 1) ^ 2 * p ^ N) atTop (𝓝 0) := by
  have hlogp : Real.log p < 0 := Real.log_neg hp_pos hp_lt
  set η : ℝ := (-Real.log p) / 4
  have hη : 0 < η := by dsimp only [η]; linarith
  have hlog2 : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ) + Real.log (a n) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa using hlog2.add ha_subexp
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ Real.log 2 / (n : ℝ) + Real.log (a n) / (n : ℝ) ≤ η :=
    (eventually_ge_atTop 1).and (hsum.eventually (Iic_mem_nhds hη))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (a n + 1) ^ 2 * p ^ n ≤ Real.exp ((2 * η + Real.log p) * (n : ℝ)) := by
    refine hev.mono fun n ⟨hn1, hle⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have han_gt1 : 1 < a n := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      exact h1.trans_lt (nat_lt_of_step_one ha_pos ha_gap n)
    have ha2 : a n + 1 ≤ 2 * a n := by linarith
    have hlog_le : Real.log (a n + 1) ≤ Real.log 2 + Real.log (a n) := by
      rw [← Real.log_mul two_ne_zero (ha_pos n).ne']
      exact Real.log_le_log (by linarith [ha_pos n]) ha2
    have hdiv_le : Real.log (a n + 1) / (n : ℝ) ≤ η := by
      calc Real.log (a n + 1) / (n : ℝ)
          ≤ (Real.log 2 + Real.log (a n)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = Real.log 2 / (n : ℝ) + Real.log (a n) / (n : ℝ) := add_div _ _ _
        _ ≤ η := hle
    have hlog_bd : Real.log (a n + 1) ≤ η * (n : ℝ) := (div_le_iff₀ hn_pos).1 hdiv_le
    have ha_exp : a n + 1 ≤ Real.exp (η * (n : ℝ)) := by
      rw [← Real.exp_log (by linarith [ha_pos n] : 0 < a n + 1)]
      exact Real.exp_le_exp.2 hlog_bd
    have hsq_exp : (a n + 1) ^ 2 ≤ Real.exp (2 * η * (n : ℝ)) := by
      calc (a n + 1) ^ 2
          ≤ (Real.exp (η * (n : ℝ))) ^ 2 :=
            sq_le_sq' (by linarith [ha_pos n, Real.exp_pos (η * (n : ℝ))]) ha_exp
        _ = Real.exp ((2 : ℕ) * (η * (n : ℝ))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (2 * η * (n : ℝ)) := by push_cast; ring_nf
    have hp_exp : p ^ n = Real.exp ((n : ℝ) * Real.log p) := by
      calc p ^ n = (Real.exp (Real.log p)) ^ n := by rw [Real.exp_log hp_pos]
        _ = Real.exp ((n : ℝ) * Real.log p) := (Real.exp_nat_mul (Real.log p) n).symm
    rw [hp_exp]
    calc (a n + 1) ^ 2 * Real.exp ((n : ℝ) * Real.log p)
        ≤ Real.exp (2 * η * (n : ℝ)) * Real.exp ((n : ℝ) * Real.log p) :=
          mul_le_mul_of_nonneg_right hsq_exp (Real.exp_pos _).le
      _ = Real.exp ((2 * η + Real.log p) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hneg_slope : 2 * η + Real.log p < 0 := by dsimp only [η]; linarith
  have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp ((2 * η + Real.log p) * (n : ℝ)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hneg_slope tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hp_pos.le n)) hbound

end AsymptoticHelpers

section DeletionWindows

private noncomputable def delWindow (M K : ℕ) (i : ℤ) (r : Fin (2 * K)) : Set ℝ :=
  let h : ℝ := 1 / (M : ℝ)
  let w : ℝ := h / (2 * (K : ℝ))
  Set.Ioo ((i : ℝ) * h + ((r : ℝ) - 1 / 2) * w) ((i : ℝ) * h + ((r : ℝ) + 3 / 2) * w)

private lemma isOpen_delWindow (M K : ℕ) (i : ℤ) (r : Fin (2 * K)) :
    IsOpen (delWindow M K i r) :=
  isOpen_Ioo

private lemma volume_delWindow {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K) (i : ℤ) (r : Fin (2 * K)) :
    volume (delWindow M K i r) = ENNReal.ofReal ((1 / (M : ℝ)) / (K : ℝ)) := by
  rw [delWindow, Real.volume_Ioo]
  congr 1
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp
  ring

private lemma mem_Icc_of_mem_delWindow_inter_Icc {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K)
    {i : ℤ} {r : Fin (2 * K)} {t x : ℝ} (hxW : x ∈ delWindow M K i r)
    (hxt : x ∈ Set.Icc t (t + 1)) :
    i ∈ Finset.Icc (⌊t * (M : ℝ)⌋ - 1) (⌈(t + 1) * (M : ℝ)⌉ + 1) := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hw_pos : (0 : ℝ) < (1 / (M : ℝ)) / (2 * (K : ℝ)) := by positivity
  have hr_le : (r : ℝ) ≤ 2 * (K : ℝ) - 1 := by
    have hr_cast : ((r : ℝ) + 1) ≤ 2 * (K : ℝ) := by exact_mod_cast r.isLt
    linarith
  have hdiv_lt : (1 / (M : ℝ)) / (4 * (K : ℝ)) < 1 / (M : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hleft_shift : -(1 / (M : ℝ)) < ((r : ℝ) - 1 / 2) * ((1 / (M : ℝ)) / (2 * (K : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (-1 / 2 : ℝ) ≤ (r : ℝ) - 1 / 2) hw_pos.le
    linarith [show (-1 / 2 : ℝ) * ((1 / (M : ℝ)) / (2 * (K : ℝ))) =
        -((1 / (M : ℝ)) / (4 * (K : ℝ))) by ring]
  have hright_shift :
      ((r : ℝ) + 3 / 2) * ((1 / (M : ℝ)) / (2 * (K : ℝ))) < 2 * (1 / (M : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith : (r : ℝ) + 3 / 2 ≤ 2 * (K : ℝ) + 1 / 2) hw_pos.le
    have h2 : (2 * (K : ℝ) + 1 / 2) * ((1 / (M : ℝ)) / (2 * (K : ℝ))) =
        1 / (M : ℝ) + (1 / (M : ℝ)) / (4 * (K : ℝ)) := by
      have hK0 : (K : ℝ) ≠ 0 := by positivity
      field_simp; ring
    linarith
  rcases hxW with ⟨hx_lo, hx_hi⟩
  rcases hxt with ⟨ht_lo, ht_hi⟩
  have hi_lo : (i : ℝ) - 1 < (t + 1) * (M : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right
      (by linarith : (i : ℝ) * (1 / (M : ℝ)) - 1 / (M : ℝ) < t + 1) hM_pos
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    calc (i : ℝ) - 1 = ((i : ℝ) * (1 / (M : ℝ)) - 1 / (M : ℝ)) * (M : ℝ) := by field_simp
      _ < (t + 1) * (M : ℝ) := hmul
  have hi_hi : t * (M : ℝ) < (i : ℝ) + 2 := by
    have hmul := mul_lt_mul_of_pos_right
      (by linarith : t < (i : ℝ) * (1 / (M : ℝ)) + 2 * (1 / (M : ℝ))) hM_pos
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    calc t * (M : ℝ) < ((i : ℝ) * (1 / (M : ℝ)) + 2 * (1 / (M : ℝ))) * (M : ℝ) := hmul
      _ = (i : ℝ) + 2 := by field_simp
  have hfl : ⌊t * (M : ℝ)⌋ - 1 ≤ i := by
    have hlt_int : ⌊t * (M : ℝ)⌋ < i + 2 := Int.cast_lt.1 (by
      push_cast; exact (Int.floor_le (t * (M : ℝ))).trans_lt hi_hi)
    omega
  have hcl : i ≤ ⌈(t + 1) * (M : ℝ)⌉ + 1 := by
    have hlt_int : i - 1 < ⌈(t + 1) * (M : ℝ)⌉ := Int.cast_lt.1 (by
      push_cast; exact hi_lo.trans_le (Int.le_ceil ((t + 1) * (M : ℝ))))
    omega
  exact Finset.mem_Icc.2 ⟨hfl, hcl⟩

private lemma card_Icc_floor_ceil_le (M : ℕ) (t : ℝ) :
    ((Finset.Icc (⌊t * (M : ℝ)⌋ - 1) (⌈(t + 1) * (M : ℝ)⌉ + 1)).card : ℝ) ≤ (M : ℝ) + 4 := by
  rw [Int.card_Icc]
  have hdiff : ((⌈(t + 1) * (M : ℝ)⌉ - ⌊t * (M : ℝ)⌋ : ℤ) : ℝ) < ((M + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.ceil_lt_add_one ((t + 1) * (M : ℝ)), Int.sub_one_lt_floor (t * (M : ℝ))]
  have hdiff_int : ⌈(t + 1) * (M : ℝ)⌉ - ⌊t * (M : ℝ)⌋ ≤ M + 1 := by
    have hlt := Int.cast_lt.1 hdiff; omega
  exact_mod_cast (by omega : (⌈(t + 1) * (M : ℝ)⌉ + 1 + 1 - (⌊t * (M : ℝ)⌋ - 1)).toNat ≤ M + 4)

private lemma volume_iUnion_delWindow_inter_Icc_le {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K)
    (ω : ℤ → Fin (2 * K)) (t : ℝ) :
    volume ((⋃ i : ℤ, delWindow M K i (ω i)) ∩ Set.Icc t (t + 1)) ≤
      ENNReal.ofReal (((M : ℝ) + 4) * ((1 / (M : ℝ)) / (K : ℝ))) := by
  let I : Finset ℤ := Finset.Icc (⌊t * (M : ℝ)⌋ - 1) (⌈(t + 1) * (M : ℝ)⌉ + 1)
  have hsub : (⋃ i : ℤ, delWindow M K i (ω i)) ∩ Set.Icc t (t + 1) ⊆
      ⋃ i ∈ I, delWindow M K i (ω i) := by
    rintro x ⟨hxU, hxt⟩
    rcases Set.mem_iUnion.1 hxU with ⟨i, hi⟩
    exact Set.mem_biUnion (mem_Icc_of_mem_delWindow_inter_Icc hM hK hi hxt) hi
  calc volume ((⋃ i : ℤ, delWindow M K i (ω i)) ∩ Set.Icc t (t + 1))
      ≤ volume (⋃ i ∈ I, delWindow M K i (ω i)) := measure_mono hsub
    _ ≤ ∑ i ∈ I, volume (delWindow M K i (ω i)) := measure_biUnion_finset_le I _
    _ = ∑ _i ∈ I, ENNReal.ofReal ((1 / (M : ℝ)) / (K : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ volume_delWindow hM hK i (ω i)
    _ = (I.card : ℝ≥0∞) * ENNReal.ofReal ((1 / (M : ℝ)) / (K : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((I.card : ℝ) * ((1 / (M : ℝ)) / (K : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((M : ℝ) + 4) * ((1 / (M : ℝ)) / (K : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_right (card_Icc_floor_ceil_le M t) (by positivity)

private noncomputable def winIdx (M : ℕ) (z : ℝ) : ℤ :=
  ⌊z / (1 / (M : ℝ))⌋

private noncomputable def winCell (M K : ℕ) (hM : 1 ≤ M) (hK : 2 ≤ K) (z : ℝ) : Fin (2 * K) :=
  let h : ℝ := 1 / (M : ℝ)
  let w : ℝ := h / (2 * (K : ℝ))
  let k : ℤ := ⌊(z - (winIdx M z : ℝ) * h) / w⌋
  ⟨k.toNat, by
    have hh : 0 < h := by positivity
    have hw : 0 < w := by positivity
    have hrem_hi : z - (winIdx M z : ℝ) * h < h := by
      have hlt : z / h < (winIdx M z : ℝ) + 1 := Int.lt_floor_add_one (z / h)
      have hmul := mul_lt_mul_of_pos_right hlt hh
      rw [div_mul_cancel₀ _ hh.ne', add_mul, one_mul] at hmul
      linarith
    have hk_lt : (k : ℝ) < ((2 * K : ℕ) : ℝ) := by
      have hk_le : (k : ℝ) ≤ (z - (winIdx M z : ℝ) * h) / w := Int.floor_le _
      have hdiv_lt : (z - (winIdx M z : ℝ) * h) / w < 2 * (K : ℝ) := by
        rw [div_lt_iff₀ hw]
        have hEq : 2 * (K : ℝ) * w = h := by dsimp only [w]; field_simp
        linarith
      push_cast
      exact hk_le.trans_lt hdiv_lt
    have hk_int_lt : k < ((2 * K : ℕ) : ℤ) := Int.cast_lt.1 hk_lt
    omega⟩

private lemma mem_delWindow_of_abs_sub_lt {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K) {z z' : ℝ}
    (hz : |z' - z| < (1 / (M : ℝ)) / (4 * (K : ℝ))) :
    z' ∈ delWindow M K (winIdx M z) (winCell M K hM hK z) := by
  set h : ℝ := 1 / (M : ℝ)
  set w : ℝ := h / (2 * (K : ℝ))
  have hh : 0 < h := by positivity
  have hw : 0 < w := by positivity
  have hrem_nn : 0 ≤ z - (winIdx M z : ℝ) * h := by
    have hle : (winIdx M z : ℝ) ≤ z / h := Int.floor_le (z / h)
    have hmul := mul_le_mul_of_nonneg_right hle hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at hmul
    linarith
  set k : ℤ := ⌊(z - (winIdx M z : ℝ) * h) / w⌋
  have hk_nn : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hrem_nn hw.le)
  have hcell_val : ((winCell M K hM hK z : ℕ) : ℝ) = (k : ℝ) := by
    have hk_eq : (winCell M K hM hK z : ℕ) = k.toNat := rfl
    rw [hk_eq]
    exact_mod_cast Int.toNat_of_nonneg hk_nn
  have hk_lo : (k : ℝ) * w ≤ z - (winIdx M z : ℝ) * h := by
    have hle := Int.floor_le ((z - (winIdx M z : ℝ) * h) / w)
    have hmul := mul_le_mul_of_nonneg_right hle hw.le
    rwa [div_mul_cancel₀ _ hw.ne'] at hmul
  have hk_hi : z - (winIdx M z : ℝ) * h < ((k : ℝ) + 1) * w := by
    have hlt := Int.lt_floor_add_one ((z - (winIdx M z : ℝ) * h) / w)
    have hmul := mul_lt_mul_of_pos_right hlt hw
    rwa [div_mul_cancel₀ _ hw.ne'] at hmul
  have hw2 : (1 / 2 : ℝ) * w = h / (4 * (K : ℝ)) := by dsimp only [w]; ring
  have hdist_pair : z' - z < (1 / 2 : ℝ) * w ∧ z - z' < (1 / 2 : ℝ) * w :=
    abs_sub_lt_iff.1 (hw2.symm ▸ hz)
  simp only [delWindow]
  rw [hcell_val]
  constructor <;> linarith [hdist_pair.1, hdist_pair.2]

end DeletionWindows

section ProductMeasureAndBox

private noncomputable def coordUniform (n : ℕ) : Measure (Fin n) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))

private instance instIsProbabilityMeasureCoordUniform (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (coordUniform n) := by
  dsimp only [coordUniform]
  infer_instance

private lemma coordUniform_compl_singleton {n : ℕ} [NeZero n] (q : Fin n) :
    coordUniform n ({q}ᶜ) = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsing : coordUniform n {q} = (n : ℝ≥0∞)⁻¹ := by
    dsimp only [coordUniform]
    rw [ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
      Measure.count_singleton' (MeasurableSet.of_discrete (s := ({q} : Set (Fin n)))), one_div]
  rw [prob_compl_eq_one_sub (MeasurableSet.of_discrete (s := ({q} : Set (Fin n)))), hsing,
    ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one,
    one_div, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]

private lemma infinitePi_badEvent {n : ℕ} [NeZero n] {N : ℕ}
    (idx : Fin N → ℤ) (hidx : Function.Injective idx) (cell : Fin N → Fin n) :
    Measure.infinitePi (fun _ : ℤ ↦ coordUniform n)
        {ω : ℤ → Fin n | ∀ j : Fin N, ω (idx j) ≠ cell j} =
      ENNReal.ofReal ((1 - 1 / (n : ℝ)) ^ N) := by
  let S : Finset ℤ := Finset.univ.image idx
  let t : ℤ → Set (Fin n) := fun i ↦ ⋂ j : Fin N, if idx j = i then {cell j}ᶜ else Set.univ
  have hset : {ω : ℤ → Fin n | ∀ j : Fin N, ω (idx j) ≠ cell j} = Set.pi (S : Set ℤ) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, S, t, Set.mem_iInter]
    constructor
    · intro hω i ⟨_, _⟩ j'
      split_ifs with hjj'
      · rw [← hjj']
        exact hω j'
      · exact Set.mem_univ _
    · intro hω j
      have hj := hω (idx j) ⟨j, rfl⟩ j
      simpa using hj
  have ht_meas : ∀ i ∈ S, MeasurableSet (t i) := fun _ _ ↦ MeasurableSet.of_discrete
  rw [hset, Measure.infinitePi_pi _ ht_meas, Finset.prod_image (fun j₁ _ j₂ _ h ↦ hidx h)]
  have hterm : ∀ j : Fin N, coordUniform n (t (idx j)) = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
    intro j
    have htj : t (idx j) = {cell j}ᶜ := by
      ext c
      simp only [t, Set.mem_iInter]
      constructor
      · intro hc
        simpa using hc j
      · intro hc j'
        split_ifs with hjj'
        · rw [hidx hjj']
          exact hc
        · exact Set.mem_univ _
    rw [htj, coordUniform_compl_singleton]
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hp_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
    have hdiv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    linarith
  rw [← ENNReal.ofReal_pow hp_nn]

private lemma tsum_int_inv_two_pow :
    (∑' m : ℤ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 2)) < 1 := by
  let e : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun m ↦ match m with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc k => Sum.inr k
      invFun := fun s ↦ match s with
        | Sum.inl n => Int.ofNat n
        | Sum.inr k => Int.negSucc k
      left_inv := fun m ↦ by cases m <;> rfl
      right_inv := fun s ↦ by rcases s with n | k <;> rfl }
  have heq : (∑' m : ℤ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 2)) =
      (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2)) + (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3)) := by
    have h1 : (∑' m : ℤ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 2)) =
        ∑' s : ℕ ⊕ ℕ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs (e.symm s) + 2) :=
      (e.symm.tsum_eq (fun m : ℤ ↦ (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 2))).symm
    have h_inl : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs (e.symm (Sum.inl n)) + 2)) =
        ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) :=
      tsum_congr fun n ↦ by
        have hnat : Int.natAbs (e.symm (Sum.inl n)) = n := rfl
        rw [hnat]
    have h_inr : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs (e.symm (Sum.inr k)) + 2)) =
        ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3) :=
      tsum_congr fun k ↦ by
        have hnat : Int.natAbs (e.symm (Sum.inr k)) = k + 1 := rfl
        rw [hnat, add_assoc]
    rw [h1, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, h_inl, h_inr]
  have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  have h2val : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hgeom2 : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2)) = ENNReal.ofReal (1 / 2) := by
    have hsplit : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) = (2⁻¹ : ℝ≥0∞) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ n :=
      fun n ↦ by rw [pow_add, mul_comm]
    rw [tsum_congr hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, h2inv, h2val,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hgeom3 : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3)) = ENNReal.ofReal (1 / 4) := by
    have hsplit : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3) = (2⁻¹ : ℝ≥0∞) ^ 3 * (2⁻¹ : ℝ≥0∞) ^ k :=
      fun k ↦ by rw [pow_add, mul_comm]
    rw [tsum_congr hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, h2inv, h2val,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  rw [heq, hgeom2, hgeom3, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)

private lemma grid_approx_Icc {u v δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    ∃ k ∈ Finset.range (Nat.floor ((v - u) / δ) + 1), |x - (u + (k : ℝ) * δ)| < δ := by
  have hq_nn : 0 ≤ (x - u) / δ := div_nonneg (sub_nonneg.2 hx.1) hδ.le
  refine ⟨Nat.floor ((x - u) / δ), Finset.mem_range.2 ?_, ?_⟩
  · exact Nat.lt_add_one_iff.2 (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right hx.2 u) hδ.le))
  · have hlo : (Nat.floor ((x - u) / δ) : ℝ) * δ ≤ x - u := by
      have hle := Nat.floor_le hq_nn
      have hmul := mul_le_mul_of_nonneg_right hle hδ.le
      rwa [div_mul_cancel₀ _ hδ.ne'] at hmul
    have hhi : x - u < ((Nat.floor ((x - u) / δ) : ℝ) + 1) * δ := by
      have hlt := Nat.lt_floor_add_one ((x - u) / δ)
      have hmul := mul_lt_mul_of_pos_right hlt hδ
      rwa [div_mul_cancel₀ _ hδ.ne'] at hmul
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

private lemma winIdx_injective {a : ℕ → ℝ} (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n)
    {M : ℕ} (hM : 1 ≤ M) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hh_lt : 1 / (M : ℝ) < x₀ / 2) (y : ℝ) (N : ℕ) :
    Function.Injective (fun j : Fin N ↦ winIdx M (x * a j + y)) := by
  set h : ℝ := 1 / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  have hlt_ne : ∀ {j₁ j₂ : Fin N}, j₁ < j₂ →
      winIdx M (x * a j₁ + y) < winIdx M (x * a j₂ + y) := by
    intro j₁ j₂ hlt
    have hgap : a j₁ + 1 ≤ a j₂ := step_ge_one_of_lt ha_gap hlt
    have hmul : x₀ ≤ x * (a j₂ - a j₁) := by
      calc x₀ = x₀ * 1 := (mul_one x₀).symm
        _ ≤ x * (a j₂ - a j₁) := mul_le_mul hx (by linarith) zero_le_one (hx₀.trans_le hx).le
    have hz_gap : h < (x * a j₂ + y) - (x * a j₁ + y) := by
      linarith [show (x * a j₂ + y) - (x * a j₁ + y) = x * (a j₂ - a j₁) by ring]
    have hdiv_gap : 1 < (x * a j₂ + y) / h - (x * a j₁ + y) / h := by
      rw [← sub_div, one_lt_div hh_pos]; exact hz_gap
    have h1 := Int.floor_le ((x * a j₁ + y) / h)
    have h2 := Int.lt_floor_add_one ((x * a j₂ + y) / h)
    have hreal : (winIdx M (x * a j₁ + y) : ℝ) < (winIdx M (x * a j₂ + y) : ℝ) := by
      change (⌊(x * a j₁ + y) / h⌋ : ℝ) < (⌊(x * a j₂ + y) / h⌋ : ℝ)
      linarith
    exact Int.cast_lt.1 hreal
  intro j₁ j₂ hj_eq
  by_contra hne_j
  rcases lt_or_gt_of_ne hne_j with hlt | hlt
  · exact (hlt_ne hlt).ne hj_eq
  · exact (hlt_ne hlt).ne hj_eq.symm

private lemma grid_card_le {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K) {x₀ x₁ v : ℝ}
    (hx : x₀ ≤ x₁) (hv : 0 < v) :
    let h := 1 / (M : ℝ)
    let δ := h / (4 * (K : ℝ) * (v + 1))
    (((Finset.range (Nat.floor ((x₁ - x₀) / δ) + 1) ×ˢ
        Finset.range (Nat.floor (1 / δ) + 1)).card : ℝ)) ≤
      ((x₁ - x₀) * (4 * (K : ℝ)) / h + 1) * (4 * (K : ℝ) / h + 1) * (v + 1) ^ 2 := by
  set h : ℝ := 1 / (M : ℝ)
  set δ : ℝ := h / (4 * (K : ℝ) * (v + 1))
  have hh_pos : 0 < h := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hLx : (Nat.floor ((x₁ - x₀) / δ) + 1 : ℝ) ≤
      ((x₁ - x₀) * (4 * (K : ℝ)) / h + 1) * (v + 1) := by
    have hfl := Nat.floor_le (div_nonneg (sub_nonneg.2 hx) hδ_pos.le)
    have hdiv : (x₁ - x₀) / δ = ((x₁ - x₀) * (4 * (K : ℝ)) / h) * (v + 1) := by
      dsimp only [δ]; field_simp
    linarith
  have hLy : (Nat.floor (1 / δ) + 1 : ℝ) ≤ (4 * (K : ℝ) / h + 1) * (v + 1) := by
    have hfl := Nat.floor_le (one_div_nonneg.2 hδ_pos.le)
    have hdiv : 1 / δ = (4 * (K : ℝ) / h) * (v + 1) := by dsimp only [δ]; field_simp
    linarith
  dsimp only
  rw [Finset.card_product, Finset.card_range, Finset.card_range]
  push_cast
  calc (Nat.floor ((x₁ - x₀) / δ) + 1 : ℝ) * (Nat.floor (1 / δ) + 1 : ℝ)
      ≤ (((x₁ - x₀) * (4 * (K : ℝ)) / h + 1) * (v + 1)) *
          ((4 * (K : ℝ) / h + 1) * (v + 1)) :=
        mul_le_mul hLx hLy (by positivity) (by positivity)
    _ = ((x₁ - x₀) * (4 * (K : ℝ)) / h + 1) * (4 * (K : ℝ) / h + 1) * (v + 1) ^ 2 := by ring

private lemma volume_inter_Icc_ge_of_compl_le {S : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ)
    (hS : volume (Sᶜ ∩ Set.Icc t (t + 1)) ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ volume (S ∩ Set.Icc t (t + 1)) := by
  have hcov : Set.Icc t (t + 1) ⊆ (S ∩ Set.Icc t (t + 1)) ∪ (Sᶜ ∩ Set.Icc t (t + 1)) := by
    intro x hx; by_cases hxS : x ∈ S <;> [exact Or.inl ⟨hxS, hx⟩; exact Or.inr ⟨hxS, hx⟩]
  have hsum : (1 : ℝ≥0∞) ≤ volume (S ∩ Set.Icc t (t + 1)) + ENNReal.ofReal δ := by
    calc (1 : ℝ≥0∞) = volume (Set.Icc t (t + 1)) := by
          rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
      _ ≤ volume ((S ∩ Set.Icc t (t + 1)) ∪ (Sᶜ ∩ Set.Icc t (t + 1))) := measure_mono hcov
      _ ≤ volume (S ∩ Set.Icc t (t + 1)) + volume (Sᶜ ∩ Set.Icc t (t + 1)) := measure_union_le _ _
      _ ≤ volume (S ∩ Set.Icc t (t + 1)) + ENNReal.ofReal δ := add_le_add le_rfl hS
  rw [ENNReal.ofReal_sub 1 hδ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 hsum

private lemma mem_delWindow_of_grid_hit {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n) {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K)
    {Nm : ℕ} (j : Fin Nm) {x xr b ys : ℝ}
    (hx : |x - xr| < (1 / (M : ℝ)) / (4 * (K : ℝ) * (a Nm + 1)))
    (hb : |b - ys| < (1 / (M : ℝ)) / (4 * (K : ℝ) * (a Nm + 1))) :
    x * a j + b ∈ delWindow M K (winIdx M (xr * a j + ys)) (winCell M K hM hK (xr * a j + ys)) := by
  set h : ℝ := 1 / (M : ℝ)
  set δ : ℝ := h / (4 * (K : ℝ) * (a Nm + 1))
  have hδ_pos : 0 < δ := by have := ha_pos Nm; positivity
  have ha_le : a j ≤ a Nm := monotone_of_step_one ha_gap (j.isLt).le
  have ha_j_pos : 0 < a j := ha_pos j
  have h1 : |(x - xr) * a j| < δ * a Nm := by
    rw [abs_mul, abs_of_pos ha_j_pos]
    exact (mul_lt_mul_of_pos_right hx ha_j_pos).trans_le (mul_le_mul_of_nonneg_left ha_le hδ_pos.le)
  have hsum_eq : δ * a Nm + δ = h / (4 * (K : ℝ)) := by
    have haN : a Nm + 1 ≠ 0 := by linarith [ha_pos Nm]
    dsimp only [δ]; field_simp
  have hz_dist : |(x * a j + b) - (xr * a j + ys)| < h / (4 * (K : ℝ)) := by
    calc |(x * a j + b) - (xr * a j + ys)|
        = |(x - xr) * a j + (b - ys)| := by ring_nf
      _ ≤ |(x - xr) * a j| + |b - ys| := abs_add_le _ _
      _ < δ * a Nm + δ := add_lt_add h1 hb
      _ = h / (4 * (K : ℝ)) := hsum_eq
  exact mem_delWindow_of_abs_sub_lt hM hK hz_dist

/-- For any compact positive scaling interval `[x₀, x₁]` (`0 < x₀ ≤ x₁`) and budget `0 < δ₀`, a
subexponential sequence with consecutive gaps `≥ 1` can be avoided on `[x₀, x₁] × ℝ` by a closed
set `E ⊆ ℝ` satisfying `volume (E ∩ [t, t + 1]) ≥ ENNReal.ofReal (1 - δ₀)` for every `t : ℝ`. -/
theorem exists_isClosed_avoiding_similarCopy_Icc
    (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n) (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n)
    (ha_subexp : Tendsto (fun n ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 0))
    {x₀ x₁ δ₀ : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x₁) (hδ₀ : 0 < δ₀) :
    ∃ E : Set ℝ, IsClosed E ∧
      (∀ t : ℝ, ENNReal.ofReal (1 - δ₀) ≤ volume (E ∩ Set.Icc t (t + 1))) ∧
      (∀ x ∈ Set.Icc x₀ x₁, ∀ b : ℝ, ¬ ((fun u ↦ x * u + b) '' Set.range a ⊆ E)) := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 / x₀))
  have hM : 1 ≤ M := by exact_mod_cast ((le_max_left (1 : ℝ) (2 / x₀)).trans_lt hM_gt).le
  have hM_pos : (0 : ℝ) < M := by positivity
  set h : ℝ := 1 / (M : ℝ)
  have hh_lt : h < x₀ / 2 := by
    have h2 : 2 / x₀ < M := (le_max_right _ _).trans_lt hM_gt
    rw [div_lt_iff₀ hx₀] at h2
    dsimp only [h]; rw [div_lt_iff₀ hM_pos]; linarith
  obtain ⟨K, hK_ge⟩ := exists_nat_ge (max (2 : ℝ) (((M : ℝ) + 4) * h / δ₀))
  have hK : 2 ≤ K := by exact_mod_cast (le_max_left (2 : ℝ) _).trans hK_ge
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_budget : ((M : ℝ) + 4) * (h / (K : ℝ)) ≤ δ₀ := by
    have hk := (div_le_iff₀ hδ₀).1 ((le_max_right (2 : ℝ) _).trans hK_ge)
    calc ((M : ℝ) + 4) * (h / (K : ℝ)) = (((M : ℝ) + 4) * h) / (K : ℝ) := by ring
      _ ≤ δ₀ := (div_le_iff₀ hK_pos).2 (by linarith)
  have hne : NeZero (2 * K) := ⟨by omega⟩
  set p : ℝ := 1 - 1 / (2 * (K : ℝ))
  have hp_pos : 0 < p := by
    have hK2 : (4 : ℝ) ≤ 2 * K := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
    have hdiv : 1 / (2 * (K : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK2
    dsimp only [p]; linarith
  have hp_lt : p < 1 := by
    have hdiv : 0 < 1 / (2 * (K : ℝ)) := by positivity
    dsimp only [p]
    linarith
  set C : ℝ := ((x₁ - x₀) * (4 * (K : ℝ)) / h + 1) * (4 * (K : ℝ) / h + 1)
  have htend : Tendsto (fun N : ℕ ↦ C * ((a N + 1) ^ 2 * p ^ N)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_add_one_sq_mul_pow_zero ha_pos ha_gap ha_subexp hp_pos hp_lt)
  have hpick : ∀ m : ℤ, ∃ N : ℕ, 1 ≤ N ∧
      C * ((a N + 1) ^ 2 * p ^ N) < (1 / 2 : ℝ) ^ (Int.natAbs m + 2) := fun m ↦
    ((eventually_ge_atTop 1).and (htend.eventually (Iio_mem_nhds (by positivity)))).exists
  choose N _hN_pos hN_bd using hpick
  let δ : ℤ → ℝ := fun m ↦ h / (4 * (K : ℝ) * (a (N m) + 1))
  have hδ_pos : ∀ m : ℤ, 0 < δ m := fun m ↦ by dsimp only [δ]; have := ha_pos (N m); positivity
  let Lx : ℤ → ℕ := fun m ↦ Nat.floor ((x₁ - x₀) / δ m)
  let Ly : ℤ → ℕ := fun m ↦ Nat.floor (1 / δ m)
  let gridX : ℤ → ℕ → ℝ := fun m r ↦ x₀ + (r : ℝ) * δ m
  let gridY : ℤ → ℕ → ℝ := fun m s ↦ (m : ℝ) + (s : ℝ) * δ m
  let G : ℤ → Finset (ℕ × ℕ) := fun m ↦ Finset.range (Lx m + 1) ×ˢ Finset.range (Ly m + 1)
  let badEvent : ℝ → ℝ → ℕ → Set (ℤ → Fin (2 * K)) := fun x y Nm ↦
    {ω | ∀ j : Fin Nm, ω (winIdx M (x * a j + y)) ≠ winCell M K hM hK (x * a j + y)}
  let Bad : ℤ → Set (ℤ → Fin (2 * K)) := fun m ↦
    ⋃ p_idx ∈ G m, badEvent (gridX m p_idx.1) (gridY m p_idx.2) (N m)
  let μ : Measure (ℤ → Fin (2 * K)) := Measure.infinitePi (fun _ : ℤ ↦ coordUniform (2 * K))
  have hBad_le : ∀ m : ℤ, μ (Bad m) ≤ (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 2) := by
    intro m
    have hev_meas : ∀ p_idx ∈ G m,
        μ (badEvent (gridX m p_idx.1) (gridY m p_idx.2) (N m)) = ENNReal.ofReal (p ^ N m) := by
      intro p_idx _
      have hx_ge : x₀ ≤ gridX m p_idx.1 := by
        dsimp only [gridX]; linarith [mul_nonneg (Nat.cast_nonneg p_idx.1) (hδ_pos m).le]
      have hinj := winIdx_injective ha_gap hM hx₀ hx_ge hh_lt (gridY m p_idx.2) (N m)
      simpa [μ, badEvent, p] using infinitePi_badEvent
        (fun j : Fin (N m) ↦ winIdx M (gridX m p_idx.1 * a j + gridY m p_idx.2)) hinj
        (fun j : Fin (N m) ↦ winCell M K hM hK (gridX m p_idx.1 * a j + gridY m p_idx.2))
    calc μ (Bad m)
        ≤ ∑ p_idx ∈ G m, μ (badEvent (gridX m p_idx.1) (gridY m p_idx.2) (N m)) :=
          measure_biUnion_finset_le (G m) _
      _ = ((G m).card : ℝ≥0∞) * ENNReal.ofReal (p ^ N m) := by
          rw [Finset.sum_congr rfl hev_meas, Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((G m).card * p ^ N m) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (Int.natAbs m + 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard_le := grid_card_le hM hK hx (ha_pos (N m))
          have h1 : ((G m).card : ℝ) * p ^ N m ≤ C * (a (N m) + 1) ^ 2 * p ^ N m :=
            mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hp_pos.le _)
          have h2 : C * (a (N m) + 1) ^ 2 * p ^ N m < (1 / 2 : ℝ) ^ (Int.natAbs m + 2) := by
            simpa [mul_assoc] using hN_bd m
          exact h1.trans h2.le
      _ = (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 2) := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
          norm_num
  have hUnion_lt : μ (⋃ m : ℤ, Bad m) < 1 :=
    (measure_iUnion_le _).trans_lt ((tsum_le_tsum hBad_le).trans_lt tsum_int_inv_two_pow)
  have hne_univ : (⋃ m : ℤ, Bad m) ≠ Set.univ := fun huniv ↦
    lt_irrefl (1 : ℝ≥0∞) (by rwa [huniv, measure_univ] at hUnion_lt)
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne_univ
  let R : Set ℝ := ⋃ i : ℤ, delWindow M K i (ω i)
  refine ⟨Rᶜ, (isOpen_iUnion fun i ↦ isOpen_delWindow M K i (ω i)).isClosed_compl, ?_, ?_⟩
  · intro t
    have hR_vol : volume (Rᶜᶜ ∩ Set.Icc t (t + 1)) ≤ ENNReal.ofReal δ₀ := by
      simpa only [compl_compl] using
        (volume_iUnion_delWindow_inter_Icc_le hM hK ω t).trans (ENNReal.ofReal_le_ofReal hK_budget)
    exact volume_inter_Icc_ge_of_compl_le hδ₀.le t hR_vol
  · intro x hxI b hsub
    set m : ℤ := ⌊b⌋
    have hbI : b ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨Int.floor_le b, (Int.lt_floor_add_one b).le⟩
    obtain ⟨r, hr_mem, hr_dist⟩ := grid_approx_Icc (hδ_pos m) hxI
    obtain ⟨s, hs_mem, hs_dist⟩ := grid_approx_Icc (hδ_pos m) hbI
    have hrs_mem : (r, s) ∈ G m := Finset.mem_product.2 ⟨hr_mem, by simpa [Ly] using hs_mem⟩
    have hnot_bad : ¬ ∀ j : Fin (N m),
        ω (winIdx M (gridX m r * a j + gridY m s)) ≠
          winCell M K hM hK (gridX m r * a j + gridY m s) :=
      fun hmem ↦ hω (Set.mem_iUnion.2 ⟨m, Set.mem_biUnion hrs_mem hmem⟩)
    push Not at hnot_bad
    obtain ⟨j, hj_eq⟩ := hnot_bad
    have hinW : x * a j + b ∈
        delWindow M K (winIdx M (gridX m r * a j + gridY m s))
          (ω (winIdx M (gridX m r * a j + gridY m s))) := by
      rw [hj_eq]
      exact mem_delWindow_of_grid_hit ha_pos ha_gap hM hK j hr_dist hs_dist
    exact hsub ⟨a j, Set.mem_range_self _, rfl⟩ (Set.mem_iUnion.2 ⟨_, hinW⟩)

end ProductMeasureAndBox

section MainTheorems

/-- **Kolountzakis–Papageorgiou Theorem (Closed-Set Form)**: Every sequence `a : ℕ → ℝ` of positive
reals with consecutive gaps `a (n + 1) - a n ≥ 1` and subexponential growth `log (a n) / n → 0` is
avoided by a closed set `E ⊆ ℝ` containing no similar copy of `Set.range a` and satisfying
`volume (E ∩ [t, t + 1]) ≥ ENNReal.ofReal (1 - ε)` for all `t : ℝ`. -/
theorem exists_isClosed_avoiding_similarCopy_of_subexponential
    (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n) (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n)
    (ha_subexp : Tendsto (fun n ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, IsClosed E ∧
      (∀ t : ℝ, ENNReal.ofReal (1 - ε) ≤ volume (E ∩ Set.Icc t (t + 1))) ∧
      ¬ ContainsSimilarCopy E (Set.range a) := by
  set ε₀ : ℝ := min ε (1 / 2)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hbox : ∀ s : ℕ, ∃ E : Set ℝ, IsClosed E ∧
      (∀ t : ℝ, ENNReal.ofReal (1 - ε₀ / 2 ^ (s + 3)) ≤ volume (E ∩ Set.Icc t (t + 1))) ∧
      (∀ x ∈ Set.Icc (1 / ((s : ℝ) + 2)) ((s : ℝ) + 2), ∀ b : ℝ,
        ¬ ((fun u ↦ x * u + b) '' Set.range a ⊆ E)) := by
    intro s
    have hx₀ : 0 < 1 / ((s : ℝ) + 2) := by positivity
    have hx : 1 / ((s : ℝ) + 2) ≤ (s : ℝ) + 2 := by
      have hs2 : (1 : ℝ) ≤ (s : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) s]
      calc 1 / ((s : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hs2 (by positivity)
        _ ≤ (s : ℝ) + 2 := hs2
    exact exists_isClosed_avoiding_similarCopy_Icc a ha_pos ha_gap ha_subexp hx₀ hx
      (by positivity)
  choose Es hEs_closed hEs_vol hEs_avoid using hbox
  set Epos : Set ℝ := ⋂ s : ℕ, Es s
  set E : Set ℝ := Epos ∩ (Neg.neg ⁻¹' Epos)
  have hEpos_closed : IsClosed Epos := isClosed_iInter hEs_closed
  have hE_closed : IsClosed E := hEpos_closed.inter (hEpos_closed.preimage continuous_neg)
  have hEs_compl_vol : ∀ s : ℕ, ∀ t : ℝ,
      volume ((Es s)ᶜ ∩ Set.Icc t (t + 1)) ≤ ENNReal.ofReal (ε₀ / 2 ^ (s + 3)) := by
    intro s t
    have hle := hEs_vol s t
    have hcompl_eq :
        (Es s)ᶜ ∩ Set.Icc t (t + 1) = Set.Icc t (t + 1) \ (Es s ∩ Set.Icc t (t + 1)) := by
      ext x; simp [and_comm, and_left_comm]
    have hmeas : MeasurableSet (Es s ∩ Set.Icc t (t + 1)) :=
      (hEs_closed s).measurableSet.inter measurableSet_Icc
    have hfin : volume (Es s ∩ Set.Icc t (t + 1)) ≠ ⊤ := by
      have hle1 : volume (Es s ∩ Set.Icc t (t + 1)) ≤ volume (Set.Icc t (t + 1)) :=
        measure_mono Set.inter_subset_right
      rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one] at hle1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    rw [hcompl_eq, measure_sdiff Set.inter_subset_right hmeas.nullMeasurableSet hfin,
      Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one] at hle
    exact tsub_le_iff_tsub_le.1 hle
  have hEpos_compl_vol : ∀ t : ℝ,
      volume (Eposᶜ ∩ Set.Icc t (t + 1)) ≤ ENNReal.ofReal (ε₀ / 4) := by
    intro t
    have hset : Eposᶜ ∩ Set.Icc t (t + 1) = ⋃ s : ℕ, (Es s)ᶜ ∩ Set.Icc t (t + 1) := by
      simp only [Epos, Set.compl_iInter, Set.iUnion_inter]
    rw [hset]
    calc volume (⋃ s : ℕ, (Es s)ᶜ ∩ Set.Icc t (t + 1))
        ≤ ∑' s : ℕ, volume ((Es s)ᶜ ∩ Set.Icc t (t + 1)) := measure_iUnion_le _
      _ ≤ ∑' s : ℕ, ENNReal.ofReal (ε₀ / 2 ^ (s + 3)) :=
          tsum_le_tsum fun s ↦ hEs_compl_vol s t
      _ = ENNReal.ofReal (ε₀ / 4) := by
          have hterm : ∀ s : ℕ,
              ENNReal.ofReal (ε₀ / 2 ^ (s + 3)) =
                ENNReal.ofReal (ε₀ / 8) * (2⁻¹ : ℝ≥0∞) ^ s := by
            intro s
            have hreal : ε₀ / (2 : ℝ) ^ (s + 3) = (ε₀ / 8) * (2⁻¹ : ℝ) ^ s := by
              rw [pow_add, div_eq_mul_inv, mul_inv, ← inv_pow]
              ring
            rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_inv_of_pos zero_lt_two]
            norm_num
          rw [tsum_congr hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hE_vol : ∀ t : ℝ, ENNReal.ofReal (1 - ε) ≤ volume (E ∩ Set.Icc t (t + 1)) := by
    intro t
    have hneg_vol : volume ((Neg.neg ⁻¹' Epos)ᶜ ∩ Set.Icc t (t + 1)) ≤ ENNReal.ofReal (ε₀ / 4) := by
      have hpre : (Neg.neg ⁻¹' Epos)ᶜ ∩ Set.Icc t (t + 1) =
          Neg.neg ⁻¹' (Eposᶜ ∩ Set.Icc (-(t + 1)) (-(t + 1) + 1)) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc]
        constructor <;> rintro ⟨hx1, hx2, hx3⟩ <;> exact ⟨hx1, by linarith, by linarith⟩
      rw [hpre, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        ((hEpos_closed.isOpen_compl.measurableSet.inter measurableSet_Icc).nullMeasurableSet)]
      exact hEpos_compl_vol (-(t + 1))
    have hE_compl_vol : volume (Eᶜ ∩ Set.Icc t (t + 1)) ≤ ENNReal.ofReal ε := by
      have hsplit : Eᶜ ∩ Set.Icc t (t + 1) =
          (Eposᶜ ∩ Set.Icc t (t + 1)) ∪ ((Neg.neg ⁻¹' Epos)ᶜ ∩ Set.Icc t (t + 1)) := by
        simp only [E, Set.compl_inter, Set.union_inter_distrib_right]
      rw [hsplit]
      calc volume ((Eposᶜ ∩ Set.Icc t (t + 1)) ∪ ((Neg.neg ⁻¹' Epos)ᶜ ∩ Set.Icc t (t + 1)))
          ≤ volume (Eposᶜ ∩ Set.Icc t (t + 1)) +
              volume ((Neg.neg ⁻¹' Epos)ᶜ ∩ Set.Icc t (t + 1)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε₀ / 4) + ENNReal.ofReal (ε₀ / 4) :=
            add_le_add (hEpos_compl_vol t) hneg_vol
        _ = ENNReal.ofReal (ε₀ / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
    exact volume_inter_Icc_ge_of_compl_le hε.le t hE_compl_vol
  have hEpos_avoid_pos : ∀ {c b : ℝ}, 0 < c → ¬ ((fun u ↦ c * u + b) '' Set.range a ⊆ Epos) := by
    intro c b hc hsub
    obtain ⟨s, hs⟩ := exists_nat_ge (max c c⁻¹)
    have hc_le : c ≤ (s : ℝ) + 2 := ((le_max_left _ _).trans hs).trans (by linarith)
    have hc_ge : 1 / ((s : ℝ) + 2) ≤ c := by
      have hinv : c⁻¹ ≤ (s : ℝ) + 2 := ((le_max_right _ _).trans hs).trans (by linarith)
      have hmul : 1 ≤ c * ((s : ℝ) + 2) := by
        simpa [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hinv hc.le
      exact (div_le_iff₀ (by positivity)).2 hmul
    exact hEs_avoid s c ⟨hc_ge, hc_le⟩ b (hsub.trans (Set.iInter_subset Es s))
  have hE_avoid : ¬ ContainsSimilarCopy E (Set.range a) := by
    rintro ⟨c, b, hc, hsub⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hneg_sub : (fun u ↦ (-c) * u + (-b)) '' Set.range a ⊆ Epos := by
        rintro _ ⟨u, hu, rfl⟩
        have hmem : c * u + b ∈ E := hsub ⟨u, hu, rfl⟩
        have hmem_neg : -(c * u + b) ∈ Epos := hmem.2
        convert hmem_neg using 1
        ring
      exact hEpos_avoid_pos (neg_pos.2 hc_neg) hneg_sub
    · exact hEpos_avoid_pos hc_pos (hsub.trans Set.inter_subset_left)
  exact ⟨E, hE_closed, hE_vol, hE_avoid⟩

/-- **Kolountzakis–Papageorgiou Theorem (Measurable-Set Form)**: under the same subexponential
and gap hypotheses, there exists a measurable set `E ⊆ ℝ` with real unit-interval densities
`(volume (E ∩ [t, t + 1])).toReal ≥ 1 - ε` for all `t : ℝ` containing no similar copy of
`Set.range a`. -/
theorem exists_measurable_avoiding_similarCopy_of_subexponential
    (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n) (ha_gap : ∀ n, 1 ≤ a (n + 1) - a n)
    (ha_subexp : Tendsto (fun n ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, MeasurableSet E ∧
      (∀ t : ℝ, 1 - ε ≤ (volume (E ∩ Set.Icc t (t + 1))).toReal) ∧
      ¬ ContainsSimilarCopy E (Set.range a) := by
  obtain ⟨E, hE_closed, hE_vol, hE_avoid⟩ :=
    exists_isClosed_avoiding_similarCopy_of_subexponential a ha_pos ha_gap ha_subexp hε
  refine ⟨E, hE_closed.measurableSet, fun t ↦ ?_, hE_avoid⟩
  have hfin : volume (E ∩ Set.Icc t (t + 1)) ≠ ⊤ := by
    have hle : volume (E ∩ Set.Icc t (t + 1)) ≤ volume (Set.Icc t (t + 1)) :=
      measure_mono Set.inter_subset_right
    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hreal := ENNReal.toReal_mono hfin (hE_vol t)
  rw [ENNReal.toReal_ofReal'] at hreal
  exact (le_max_left _ 0).trans hreal

end MainTheorems

section ConcreteWitnesses

private lemma tendsto_log_nat_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hcomp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [Function.comp_def] using hcomp
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  have hprod := hlog.mul hdiv
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Concrete witness for `a n = n + 1`: for every `ε > 0`, there is a closed set `E ⊆ ℝ` with
`volume (E ∩ [t, t + 1]) ≥ ENNReal.ofReal (1 - ε)` for all `t : ℝ` containing no similar copy of
`{n + 1 | n : ℕ}`. -/
theorem exists_isClosed_avoiding_similarCopy_nat_succ {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, IsClosed E ∧
      (∀ t : ℝ, ENNReal.ofReal (1 - ε) ≤ volume (E ∩ Set.Icc t (t + 1))) ∧
      ¬ ContainsSimilarCopy E (Set.range fun n : ℕ ↦ (n : ℝ) + 1) := by
  have ha_pos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n ↦ by positivity
  have ha_gap : ∀ n : ℕ, 1 ≤ (((n + 1 : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) := fun n ↦ by
    push_cast; linarith
  exact exists_isClosed_avoiding_similarCopy_of_subexponential
    (fun n : ℕ ↦ (n : ℝ) + 1) ha_pos ha_gap tendsto_log_nat_add_one_div_atTop hε

/-- Concrete quadratic witness for `a n = (n + 1) ^ 2`: for every `ε > 0`, there is a closed set
`E ⊆ ℝ` with `volume (E ∩ [t, t + 1]) ≥ ENNReal.ofReal (1 - ε)` for all `t : ℝ` containing no
similar copy of `{(n + 1) ^ 2 | n : ℕ}`. -/
theorem exists_isClosed_avoiding_similarCopy_sq_succ {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, IsClosed E ∧
      (∀ t : ℝ, ENNReal.ofReal (1 - ε) ≤ volume (E ∩ Set.Icc t (t + 1))) ∧
      ¬ ContainsSimilarCopy E (Set.range fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) := by
  have ha_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ 2 := fun n ↦ by positivity
  have ha_gap : ∀ n : ℕ, 1 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_subexp :
      Tendsto (fun n : ℕ ↦ Real.log (((n : ℝ) + 1) ^ 2) / (n : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_nat_add_one_div_atTop
    refine h2.congr fun n ↦ ?_
    rw [Real.log_pow]
    push_cast
    ring
  exact exists_isClosed_avoiding_similarCopy_of_subexponential
    (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) ha_pos ha_gap ha_subexp hε

end ConcreteWitnesses

end PaperLib.MeasureTheory
