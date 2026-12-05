/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.GramDistortion
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ArakelovLatticeDegree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.BostMorphismSlope
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ExactCovolumeScaling
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.LatticeEulerDegree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SlopeFiltration

import Mathlib.LinearAlgebra.Isomorphisms
import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.SmallSectionBounds
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Inductive Gram-Determinant Covolume Recursion for Filtered Adelic Hermitian Lattices

Develops an inductive Gram-determinant covolume recursion controlling $\log \mathrm{covol}$ of
high-rank filtered adelic Hermitian lattices $\overline{E} = (V, \Lambda, \{\lVert\cdot\rVert_w\})$
over a number field $K$ from local Gram-trace truncations, Bost slope inequalities, and anchor
covolumes, operating directly on `HermitianLattice`.

## Main definitions & results
- `FilteredGramTruncation` / `FilteredGramTruncationDatum`: data-only record (`D`, `dBad`,
  `trStep`, `logCov0`) with `goodRank`, `badDefect`, `goodShare`, `totalTrace`, `stepLogBound`,
  `recursiveLogCovBound`, and `collapsedLogCovBound`; plus `gramTrace` and `subquotient`.
- `det_gram_le_gramTrace_div_card_pow`, `log_covolume_le_of_basis_mem_lattice`, and
  `HermitianLattice.log_covolume_le_of_integralFrame`: Hadamard–AM-GM Gram-trace covolume bounds.
- `gramDeterminant_covolume_recursion_upper` and `adelicLattice_covolume_from_localTrace_truncation`
  (plus Bost-anchored, dual-degree, and Bost-filtered companions): inductive covolume recursion.
- Closed ground witnesses over $\mathbb{Q}$ and $\mathbb{Q}(i)$ plus sharpness counterexamples.

## References
* J.-B. Bost, *Astérisque* **237** (1996), 115--161; *Publ. Math. IHÉS* **93** (2001), 161--221.
* G. Faltings, *Ann. of Math.* **133** (1991), 549--576; D. Bertrand, *J. Aust. Math. Soc.*
  **62** (1997), 198--216.
-/

noncomputable section

public section

open Finset IsDedekindDomain LinearMap MeasureTheory Module NumberField NumberField.InfinitePlace
open Real
open AlgebraicGeometry.Arakelov.CovectorVolume (basisNormProd basisNormProd_def basisNormProd_pos
  covolume_span_eq_sqrt_det_gram det_gram_pos norm_basis_pos orthogonalityDefect
  orthogonalityDefect_def orthogonalityDefect_pos sqrt_det_gram_pos)
open scoped ComplexConjugate Pointwise RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

/-! ### Section 1: `FilteredGramTruncationDatum` and Recursive Log-Covolume Functionals -/

/-- Pure data record for an inductive Gram-determinant covolume recursion on a filtered adelic
Hermitian lattice of ambient rank `D`, bad-locus anchor rank `dBad`, local step trace truncations
`trStep : ℕ → ℝ`, and anchor log-covolume `logCov0 : ℝ`. -/
@[ext]
structure FilteredGramTruncation where
  /-- Ambient rank `D = rk(E)`. -/
  D : ℕ
  /-- Bad-locus or anchor subspace rank `dBad` at step `0`. -/
  dBad : ℕ
  /-- Local Gram-trace truncation bound at step `k`. -/
  trStep : ℕ → ℝ
  /-- Anchor log-covolume bound at step `0`. -/
  logCov0 : ℝ

/-- Canonical alias matching the frozen public interface `FilteredGramTruncationDatum`. -/
abbrev FilteredGramTruncationDatum := FilteredGramTruncation

private lemma weighted_log_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, w i * Real.log (x i) ≤
      (∑ i ∈ s, w i) * Real.log ((∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i)) := by
  have hwx_pos : 0 < ∑ i ∈ s, w i * x i := by
    by_contra hle; push Not at hle
    have hzero : ∀ i ∈ s, w i * x i = 0 := fun i hi ↦ le_antisymm
      (le_trans (Finset.single_le_sum (fun j hj ↦ mul_nonneg (hw j hj) (hx j hj).le) hi) hle)
      (mul_nonneg (hw i hi) (hx i hi).le)
    linarith [Finset.sum_eq_zero fun i hi ↦
      (mul_eq_zero.mp (hzero i hi)).resolve_right (hx i hi).ne']
  set W : ℝ := ∑ i ∈ s, w i; set A : ℝ := (∑ i ∈ s, w i * x i) / W
  have hA : 0 < A := div_pos hwx_pos hW
  have hsum : ∑ i ∈ s, (w i * Real.log (x i) - w i * Real.log A) ≤
      ∑ i ∈ s, w i * (x i / A - 1) := Finset.sum_le_sum fun i hi ↦ by
    have hlog : Real.log (x i) - Real.log A ≤ x i / A - 1 := by
      rw [← Real.log_div (hx i hi).ne' hA.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hx i hi) hA)
    linarith [mul_le_mul_of_nonneg_left hlog (hw i hi)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have hrhs : ∑ i ∈ s, w i * (x i / A - 1) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by ring : w i * (x i / A - 1) = (w i * x i) / A - w i),
      Finset.sum_sub_distrib, ← Finset.sum_div,
      show (∑ i ∈ s, w i * x i) / A = W by dsimp only [A]; field_simp [hW.ne', hwx_pos.ne'],
      sub_self]
  linarith

namespace FilteredGramTruncation

/-- Complementary good-locus rank `D - dBad` (truncated at `0` in `ℕ`). -/
@[expose] def goodRank (datum : FilteredGramTruncationDatum) : ℕ := datum.D - datum.dBad

/-- Unfolding identity for `goodRank`. -/
theorem goodRank_def (datum : FilteredGramTruncationDatum) :
    datum.goodRank = datum.D - datum.dBad := rfl

/-- Relative bad-locus defect `dBad / D` (totalized to `0` when `D = 0`). -/
@[expose] def badDefect (datum : FilteredGramTruncationDatum) : ℝ :=
  (datum.dBad : ℝ) / (datum.D : ℝ)

/-- Unfolding identity for `badDefect`. -/
theorem badDefect_def (datum : FilteredGramTruncationDatum) :
    datum.badDefect = (datum.dBad : ℝ) / (datum.D : ℝ) := rfl

/-- Relative good-locus share `(D - dBad) / D` (using `ℕ`-subtraction `max 0 (D - dBad)`). -/
@[expose] def goodShare (datum : FilteredGramTruncationDatum) : ℝ :=
  ((datum.D - datum.dBad : ℕ) : ℝ) / (datum.D : ℝ)

/-- Unfolding identity for `goodShare`. -/
theorem goodShare_def (datum : FilteredGramTruncationDatum) :
    datum.goodShare = ((datum.D - datum.dBad : ℕ) : ℝ) / (datum.D : ℝ) := rfl

/-- Cumulative local Gram-trace budget `∑ k < m, trStep k` over the first `m` steps. -/
@[expose] def totalTrace (datum : FilteredGramTruncationDatum) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, datum.trStep k

/-- Unfolding identity for `totalTrace`. -/
theorem totalTrace_def (datum : FilteredGramTruncationDatum) (m : ℕ) :
    datum.totalTrace m = ∑ k ∈ Finset.range m, datum.trStep k := rfl

/-- Single-step Gram-determinant log-covolume increment: `0` when `dK * rStep k = 0`, and
`(dK * rStep k) / 2 * log (trStep k / (dK * rStep k))` otherwise. -/
@[expose] def stepLogBound (datum : FilteredGramTruncationDatum) (rStep : ℕ → ℕ)
    (dK k : ℕ) : ℝ :=
  if dK * rStep k = 0 then 0
  else ((dK * rStep k : ℕ) : ℝ) / 2 * Real.log (datum.trStep k / ((dK * rStep k : ℕ) : ℝ))

/-- Inductively accumulated recursive log-covolume upper bound over `m` filtration steps. -/
@[expose] def recursiveLogCovBound (datum : FilteredGramTruncationDatum) (rStep : ℕ → ℕ)
    (dK : ℕ) : ℕ → ℝ
  | 0 => datum.logCov0
  | m + 1 => datum.recursiveLogCovBound rStep dK m + datum.stepLogBound rStep dK m

@[simp] lemma recursiveLogCovBound_zero (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK : ℕ) : datum.recursiveLogCovBound rStep dK 0 = datum.logCov0 := rfl

@[simp] lemma recursiveLogCovBound_succ (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK m : ℕ) :
    datum.recursiveLogCovBound rStep dK (m + 1) =
      datum.recursiveLogCovBound rStep dK m + datum.stepLogBound rStep dK m := rfl

/-- Jensen-collapsed global log-covolume upper bound using total trace `totalTrace m` across the
good-locus real dimension `dK * (D - dBad)`. -/
@[expose] def collapsedLogCovBound (datum : FilteredGramTruncationDatum) (dK m : ℕ) : ℝ :=
  datum.logCov0 +
    ((dK * datum.goodRank : ℕ) : ℝ) / 2 *
      Real.log (datum.totalTrace m / ((dK * datum.goodRank : ℕ) : ℝ))

/-- Unfolding identity for `collapsedLogCovBound`. -/
theorem collapsedLogCovBound_def (datum : FilteredGramTruncationDatum) (dK m : ℕ) :
    datum.collapsedLogCovBound dK m = datum.logCov0 +
      ((dK * datum.goodRank : ℕ) : ℝ) / 2 *
        Real.log (datum.totalTrace m / ((dK * datum.goodRank : ℕ) : ℝ)) := rfl

/-- Nonnegativity of `badDefect` when `0 < D`. -/
theorem badDefect_nonneg (datum : FilteredGramTruncationDatum) (hD : 0 < datum.D) :
    0 ≤ datum.badDefect := div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr hD).le

/-- Upper bound `badDefect ≤ 1` whenever `dBad ≤ D` and `0 < D`. -/
theorem badDefect_le_one (datum : FilteredGramTruncationDatum)
    (hle : datum.dBad ≤ datum.D) (hD : 0 < datum.D) :
    datum.badDefect ≤ 1 := by
  rw [badDefect, div_le_one (Nat.cast_pos.mpr hD)]; exact_mod_cast hle

/-- Partition of unity `badDefect + goodShare = 1` when `dBad ≤ D` and `0 < D`. -/
theorem badDefect_add_goodShare (datum : FilteredGramTruncationDatum)
    (hle : datum.dBad ≤ datum.D) (hD : 0 < datum.D) :
    datum.badDefect + datum.goodShare = 1 := by
  have hD' : (datum.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [badDefect, goodShare, ← add_div, ← Nat.cast_add, Nat.add_sub_of_le hle, div_self hD']

/-- Exact identity `goodShare = 1 - badDefect` when `dBad ≤ D` and `0 < D`. -/
theorem goodShare_eq_one_sub_badDefect (datum : FilteredGramTruncationDatum)
    (hle : datum.dBad ≤ datum.D) (hD : 0 < datum.D) :
    datum.goodShare = 1 - datum.badDefect := by linarith [datum.badDefect_add_goodShare hle hD]

/-- Closed-form sum expansion of `recursiveLogCovBound`. -/
theorem recursiveLogCovBound_eq_sum (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK m : ℕ) :
    datum.recursiveLogCovBound rStep dK m =
      datum.logCov0 + ∑ k ∈ Finset.range m, datum.stepLogBound rStep dK k := by
  induction m with
  | zero => simp
  | succ m ih => rw [recursiveLogCovBound_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Zero-rank steps contribute `0` to `stepLogBound`. -/
@[simp] theorem stepLogBound_eq_zero_of_rank_zero (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK k : ℕ) (hr : rStep k = 0) :
    datum.stepLogBound rStep dK k = 0 := by simp [stepLogBound, hr]

/-- Linearized log-trace upper bound at any positive scale `lam > 0`. -/
theorem stepLogBound_le_linearized (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK k : ℕ) {lam : ℝ}
    (hd : 0 < dK * rStep k) (htr : 0 < datum.trStep k) (hlam : 0 < lam) :
    datum.stepLogBound rStep dK k ≤
      ((dK * rStep k : ℕ) : ℝ) / 2 * Real.log lam +
        (datum.trStep k / lam - ((dK * rStep k : ℕ) : ℝ)) / 2 := by
  set n : ℝ := ((dK * rStep k : ℕ) : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hd
  have hdiv : 0 < datum.trStep k / n := div_pos htr hn
  have hlog : Real.log (datum.trStep k / n) - Real.log lam ≤ (datum.trStep k / n) / lam - 1 := by
    rw [← Real.log_div hdiv.ne' hlam.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hdiv hlam)
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ n / 2)
  have halg : n / 2 * ((datum.trStep k / n) / lam - 1) = (datum.trStep k / lam - n) / 2 := by
    field_simp [hn.ne', hlam.ne']
  simp only [stepLogBound, hd.ne', ↓reduceIte]; linarith

/-- **Jensen Collapse of Recursive Step Bounds**: concavity of `Real.log` collapses the stepwise
sum `recursiveLogCovBound` into a single logarithmic total-trace bound over active steps. -/
theorem recursiveLogCovBound_le_jensen (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK m : ℕ) (hW : 0 < ∑ k ∈ Finset.range m, dK * rStep k)
    (htr_nn : ∀ k < m, 0 ≤ datum.trStep k)
    (htr_pos : ∀ k < m, 0 < dK * rStep k → 0 < datum.trStep k) :
    datum.recursiveLogCovBound rStep dK m ≤
      datum.logCov0 +
        ((∑ k ∈ Finset.range m, dK * rStep k : ℕ) : ℝ) / 2 *
          Real.log (datum.totalTrace m / ((∑ k ∈ Finset.range m, dK * rStep k : ℕ) : ℝ)) := by
  rw [recursiveLogCovBound_eq_sum]
  set s : Finset ℕ := (Finset.range m).filter (fun k ↦ 0 < dK * rStep k)
  let w : ℕ → ℝ := fun k ↦ ((dK * rStep k : ℕ) : ℝ)
  let x : ℕ → ℝ := fun k ↦ datum.trStep k / w k
  have h0_of_not : ∀ k ∈ Finset.range m, k ∉ s → dK * rStep k = 0 := fun k hk hks ↦ by
    by_contra hne; exact hks (Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hne⟩)
  have hW_eq : ∑ k ∈ s, w k = ((∑ k ∈ Finset.range m, dK * rStep k : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hks ↦ by
      dsimp only [w]; rw [h0_of_not k hk hks, Nat.cast_zero]
  have hW_pos : 0 < ∑ k ∈ s, w k := hW_eq ▸ Nat.cast_pos.mpr hW
  have hx_pos : ∀ k ∈ s, 0 < x k := fun k hk ↦
    div_pos (htr_pos k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      (Finset.mem_filter.mp hk).2) (Nat.cast_pos.mpr (Finset.mem_filter.mp hk).2)
  have hstep_sum : ∑ k ∈ Finset.range m, datum.stepLogBound rStep dK k =
      (1 / 2 : ℝ) * ∑ k ∈ s, w k * Real.log (x k) := by
    rw [Finset.mul_sum]; symm
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hks ↦ ?_).trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · dsimp only [w]; rw [h0_of_not k hk hks, Nat.cast_zero, zero_mul, mul_zero]
    · by_cases hz : dK * rStep k = 0
      · simp only [stepLogBound, w, hz, ↓reduceIte, Nat.cast_zero, zero_mul, mul_zero]
      · simp only [stepLogBound, hz, ↓reduceIte, w, x]; ring
  have hwx_le : ∑ k ∈ s, w k * x k ≤ datum.totalTrace m := by
    rw [Finset.sum_congr rfl fun k hk ↦ mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hk).2.ne'), totalTrace]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k hk _ ↦ htr_nn k (Finset.mem_range.mp hk)
  obtain ⟨k0, hk0⟩ : s.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hW_pos; exact lt_irrefl 0 hW_pos
  have hwx_pos : 0 < ∑ k ∈ s, w k * x k :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hk0).2) (hx_pos k0 hk0))
      (Finset.single_le_sum (fun k hk ↦ mul_nonneg (Nat.cast_nonneg (dK * rStep k))
        (hx_pos k hk).le) hk0)
  have hcomb : ∑ k ∈ s, w k * Real.log (x k) ≤
      (∑ k ∈ s, w k) * Real.log (datum.totalTrace m / (∑ k ∈ s, w k)) :=
    (weighted_log_jensen s w x (fun _ _ ↦ Nat.cast_nonneg _) hW_pos hx_pos).trans
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hwx_pos hW_pos) (div_le_div_of_nonneg_right hwx_le hW_pos.le))
        hW_pos.le)
  rw [hstep_sum]; rw [hW_eq] at hcomb; linarith

/-- Specialization of `recursiveLogCovBound_le_jensen` to `collapsedLogCovBound` when step ranks
telescope to `datum.goodRank = datum.D - datum.dBad`. -/
theorem recursiveLogCovBound_le_collapsed (datum : FilteredGramTruncationDatum)
    (rStep : ℕ → ℕ) (dK m : ℕ) (hdK : 0 < dK) (hgood : datum.dBad < datum.D)
    (hsum : ∑ k ∈ Finset.range m, rStep k = datum.goodRank)
    (htr_nn : ∀ k < m, 0 ≤ datum.trStep k)
    (htr_pos : ∀ k < m, 0 < rStep k → 0 < datum.trStep k) :
    datum.recursiveLogCovBound rStep dK m ≤ datum.collapsedLogCovBound dK m := by
  have hW_eq : ∑ k ∈ Finset.range m, dK * rStep k = dK * datum.goodRank := by
    rw [← Finset.mul_sum, hsum]
  have hW_pos : 0 < ∑ k ∈ Finset.range m, dK * rStep k := by
    rw [hW_eq]; exact Nat.mul_pos hdK (Nat.sub_pos_of_lt hgood)
  have hj := datum.recursiveLogCovBound_le_jensen rStep dK m hW_pos htr_nn fun k hk hdk ↦
    htr_pos k hk (Nat.pos_of_mul_pos_left hdk)
  simpa only [hW_eq, collapsedLogCovBound] using hj

end FilteredGramTruncation

/-! ### Section 2: Real Euclidean Gram-Trace Determinant and Sublattice Covolume Bounds -/

section EuclideanGramTraceBasic

variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]

/-- Euclidean Gram trace $\mathrm{tr}\,G(v) = \sum_i \lVert v_i \rVert^2$ of a finite family. -/
@[expose] def gramTrace (v : ι → E) : ℝ := ∑ i : ι, ‖v i‖ ^ 2

/-- Nonnegativity of `gramTrace`. -/
theorem gramTrace_nonneg (v : ι → E) : 0 ≤ gramTrace v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end EuclideanGramTraceBasic

section EuclideanGramTrace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Exact identification of `gramTrace v` with `Matrix.trace (Matrix.gram ℝ v)`. -/
theorem trace_gram_eq_gramTrace (v : ι → E) : Matrix.trace (Matrix.gram ℝ v) = gramTrace v := by
  simp [Matrix.trace, Matrix.diag, Matrix.gram_apply, gramTrace]

/-- Strict positivity of `gramTrace b` for any `ℝ`-basis `b` in positive dimension. -/
theorem gramTrace_basis_pos (b : Module.Basis ι ℝ E) (hcard : 0 < Fintype.card ι) :
    0 < gramTrace b := by
  obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hcard
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_basis_pos b i0))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖b i‖) (Finset.mem_univ i0))

/-- **Hadamard–AM-GM Trace-Determinant Inequality**: for every finite family `v : ι → E` with
`0 < card ι`, $\det G(v) \le (\mathrm{tr}\,G(v) / \lvert \iota \rvert)^{\lvert \iota \rvert}$. -/
theorem det_gram_le_gramTrace_div_card_pow [DecidableEq ι] (v : ι → E)
    (hcard : 0 < Fintype.card ι) :
    (Matrix.gram ℝ v).det ≤ (gramTrace v / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  refine (by simpa using (Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v) :
    (Matrix.gram ℝ v).det ≤ ∏ i : ι, ‖v i‖ ^ 2).trans ?_
  by_cases hzero : ∃ i : ι, ‖v i‖ ^ 2 = 0
  · obtain ⟨i0, hi0⟩ := hzero; rw [Finset.prod_eq_zero (Finset.mem_univ i0) hi0]
    exact pow_nonneg (div_nonneg (gramTrace_nonneg v) (Nat.cast_nonneg _)) _
  · push Not at hzero
    have hpos : ∀ i ∈ (Finset.univ : Finset ι), 0 < ‖v i‖ ^ 2 := fun i _ ↦
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (hzero i))
    have hj := weighted_log_jensen (Finset.univ : Finset ι) (fun _ ↦ 1) (fun i ↦ ‖v i‖ ^ 2)
      (fun _ _ ↦ zero_le_one) (by simp [Nat.cast_pos.mpr hcard]) hpos
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hj
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hcard
    have htr_pos : 0 < gramTrace v := lt_of_lt_of_le (hpos i0 (Finset.mem_univ i0))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i0))
    rw [← Real.log_le_log_iff (Finset.prod_pos hpos)
      (pow_pos (div_pos htr_pos (Nat.cast_pos.mpr hcard)) _),
      Real.log_prod fun i hi ↦ (hpos i hi).ne', Real.log_pow]
    simpa [gramTrace] using hj

/-- Logarithmic Gram-trace determinant inequality on an `ℝ`-basis `b`:
$\frac{1}{2}\log \det G(b) \le \frac{n}{2} \log(\mathrm{tr}\,G(b)/n)$. -/
theorem half_log_det_gram_le_gramTrace [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (hcard : 0 < Fintype.card ι) :
    (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det ≤
      (Fintype.card ι : ℝ) / 2 * Real.log (gramTrace b / (Fintype.card ι : ℝ)) := by
  have hlog_le := Real.log_le_log (det_gram_pos b) (det_gram_le_gramTrace_div_card_pow b hcard)
  rw [Real.log_pow] at hlog_le; linarith

section CovolumeBridge

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι]

/-- Exact logarithmic covolume–orthogonality-defect decomposition for `Submodule.span ℤ (range b)`.
-/
theorem log_covolume_span_eq_sum_log_norm_sub_defect (b : Module.Basis ι ℝ E) :
    Real.log (ZLattice.covolume (Submodule.span ℤ (Set.range b)) volume) =
      (∑ i : ι, Real.log ‖b i‖) - Real.log (orthogonalityDefect b) := by
  rw [covolume_span_eq_sqrt_det_gram, orthogonalityDefect_def,
    Real.log_div (basisNormProd_pos b).ne' (sqrt_det_gram_pos b).ne', basisNormProd_def,
    Real.log_prod fun i _ ↦ (norm_basis_pos b i).ne']; ring

/-- **Sublattice Gram-Trace Covolume Bound**: if an `ℝ`-basis `b` lies inside a full discrete
`ℤ`-lattice `L`, then $\log \mathrm{covol}(L) \le \frac{1}{2}\log \det G(b) \le
\frac{n}{2} \log(\mathrm{tr}\,G(b)/n)$. -/
theorem log_covolume_le_of_basis_mem_lattice (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis ι ℝ E)
    (hcard : 0 < Fintype.card ι) (hb : ∀ i : ι, b i ∈ L) :
    Real.log (ZLattice.covolume L volume) ≤ (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det ∧
      (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det ≤
        (Fintype.card ι : ℝ) / 2 * Real.log (gramTrace b / (Fintype.card ι : ℝ)) := by
  have hle : Submodule.span ℤ (Set.range b) ≤ L :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hb i
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' (Submodule.span ℤ (Set.range b)) L hle
  have hcovL := ZLattice.covolume_pos L volume
  have hcovB := ZLattice.covolume_pos (Submodule.span ℤ (Set.range b)) volume
  have hidx_ge_one : (1 : ℝ) ≤ ((Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex
      L.toAddSubgroup : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp (hdiv ▸ div_pos hcovB hcovL))
  have hcov_le : ZLattice.covolume L volume ≤ Real.sqrt (Matrix.gram ℝ b).det := by
    rw [← covolume_span_eq_sqrt_det_gram b]; nlinarith [(div_eq_iff hcovL.ne').mp hdiv]
  have h := Real.log_le_log hcovL hcov_le
  rw [Real.log_sqrt (det_gram_pos b).le] at h
  exact ⟨by linarith, half_log_det_gram_le_gramTrace b hcard⟩

end CovolumeBridge
end EuclideanGramTrace

/-! ### Section 3: Graded Subquotients and Local Integral-Frame Bounds on `HermitianLattice` -/

namespace HermitianLattice

section SubquotientsAndLocalFrames

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Graded subquotient adelic Hermitian lattice $\overline{E}_{W/U}$ for subspaces `U, W ≤ V`,
formed as `(E.subspace W).quotient (U.comap W.subtype)`. -/
@[expose] def subquotient (E : HermitianLattice K V) (U W : Submodule K V) :
    HermitianLattice K (W ⧸ U.comap W.subtype) :=
  (E.subspace W).quotient (U.comap W.subtype)

omit [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private def subspaceComapEquiv {U W : Submodule K V} (hUW : U ≤ W) :
    U ≃ₗ[K] U.comap W.subtype where
  toFun u := ⟨⟨u.1, hUW u.2⟩, u.2⟩
  invFun u := ⟨u.1.1, u.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private lemma innerProductCore_ext_local {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  have hfn : f₁ = f₂ := funext fun x ↦ funext (h x); subst hfn; rfl

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma placeFiberEquiv_comp_subtype {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    {U W : Submodule K V} (hUW : U ≤ W) (x : PlaceFiber φ U) :
    placeFiberMap φ W.subtype (placeFiberMap φ (U.comap W.subtype).subtype
        (placeFiberEquiv φ (subspaceComapEquiv hUW) x)) =
      placeFiberMap φ U.subtype x := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    rw [placeFiberEquiv_tmul, placeFiberMap_tmul, placeFiberMap_tmul, placeFiberMap_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma subspace_subspace_comapEquiv (E : HermitianLattice K V) {U W : Submodule K V}
    (hUW : U ≤ W) :
    ((E.subspace W).subspace (U.comap W.subtype)).comapEquiv (subspaceComapEquiv hUW) =
      E.subspace U := by
  ext1
  · ext u; simp only [comapEquiv_lattice, Submodule.mem_comap, mem_subspace_lattice]; rfl
  · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext_local <;> intro x y
    · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_realCore_inner, subspace_metric,
        HermitianMetric.subspace_realCore_inner, subspace_metric,
        HermitianMetric.subspace_realCore_inner, subspace_metric,
        HermitianMetric.subspace_realCore_inner, placeFiberEquiv_comp_subtype _ hUW x,
        placeFiberEquiv_comp_subtype _ hUW y]
    · rw [comapEquiv_metric, HermitianMetric.comapLinearEquiv_complexCore_inner, subspace_metric,
        HermitianMetric.subspace_complexCore_inner, subspace_metric,
        HermitianMetric.subspace_complexCore_inner, subspace_metric,
        HermitianMetric.subspace_complexCore_inner, placeFiberEquiv_comp_subtype _ hUW x,
        placeFiberEquiv_comp_subtype _ hUW y]

/-- Rank of `E.subquotient U W` for nested subspaces `U ≤ W` equals `finrank K W - finrank K U`. -/
theorem rank_subquotient (E : HermitianLattice K V) {U W : Submodule K V} (hUW : U ≤ W) :
    (E.subquotient U W).rank = Module.finrank K W - Module.finrank K U := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have h1 := Submodule.finrank_quotient_add_finrank (U.comap W.subtype)
  rw [← (subspaceComapEquiv hUW).finrank_eq] at h1; rw [subquotient, rank_def]; omega

/-- Exact-sequence covolume multiplicativity for nested subspaces `U ≤ W`. -/
theorem covolume_subspace_eq_mul_subquotient (E : HermitianLattice K V) {U W : Submodule K V}
    (hUW : U ≤ W) :
    (E.subspace W).covolume = (E.subspace U).covolume * (E.subquotient U W).covolume := by
  have hsub : ((E.subspace W).subspace (U.comap W.subtype)).covolume = (E.subspace U).covolume := by
    rw [← covolume_comapEquiv _ (subspaceComapEquiv hUW), subspace_subspace_comapEquiv E hUW]
  rw [subquotient, ← hsub]; exact covolume_exact (E.subspace W) (U.comap W.subtype)

/-- Exact-sequence logarithmic covolume additivity for nested subspaces `U ≤ W`. -/
theorem log_covolume_subspace_eq_add_subquotient (E : HermitianLattice K V) {U W : Submodule K V}
    (hUW : U ≤ W) :
    Real.log (E.subspace W).covolume =
      Real.log (E.subspace U).covolume + Real.log (E.subquotient U W).covolume := by
  rw [covolume_subspace_eq_mul_subquotient E hUW,
    Real.log_mul (E.subspace U).covolume_pos.ne' (E.subquotient U W).covolume_pos.ne']

/-- Exact-sequence Arakelov degree additivity for nested subspaces `U ≤ W`. -/
theorem arakelovDeg_subspace_eq_add_subquotient (E : HermitianLattice K V) {U W : Submodule K V}
    (hUW : U ≤ W) :
    (E.subspace W).arakelovDeg =
      (E.subspace U).arakelovDeg + (E.subquotient U W).arakelovDeg := by
  have hsub : ((E.subspace W).subspace (U.comap W.subtype)).arakelovDeg =
      (E.subspace U).arakelovDeg := by
    rw [← arakelovDeg_comapEquiv _ (subspaceComapEquiv hUW), subspace_subspace_comapEquiv E hUW]
  rw [subquotient, ← hsub]; exact arakelovDeg_add (E.subspace W) (U.comap W.subtype)

/-- Orthogonal projection contracts `globalNormSq` onto every subquotient `E.subquotient U W`. -/
theorem globalNormSq_subquotient_le (E : HermitianLattice K V) (U W : Submodule K V) (w : W) :
    (E.subquotient U W).globalNormSq ((U.comap W.subtype).mkQ w) ≤ E.globalNormSq (w : V) := by
  rw [subquotient, globalNormSq_def, globalNormSq_def]
  refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 := placeNorm_quotient_le (E.subspace W) (U.comap W.subtype) p w
  rw [placeNorm_subspace] at h1
  exact pow_le_pow_left₀ (placeNorm_nonneg _ _ _) h1 2

/-- Covolume of `E.subspace ⊤` equals `E.covolume`. -/
theorem covolume_subspace_top (E : HermitianLattice K V) :
    (E.subspace ⊤).covolume = E.covolume := by
  have h1 := covolume_exact E ⊤
  have hq0 : (E.quotient ⊤).rank = 0 := by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule K V)
    rw [finrank_top] at h; rw [rank_def]; omega
  rw [covolume_of_rank_zero _ hq0, mul_one] at h1; exact h1.symm

private lemma globalNormSq_sum_pos_of_li (E : HermitianLattice K V) (hrk : 0 < E.rank)
    (v : Fin (Module.finrank ℚ K * E.rank) → V)
    (hv_li : LinearIndependent ℝ (fun j ↦ E.archEmbed (v j))) :
    0 < ∑ j, E.globalNormSq (v j) := by
  let j0 : Fin (Module.finrank ℚ K * E.rank) := ⟨0, Nat.mul_pos Module.finrank_pos hrk⟩
  have hv0 : v j0 ≠ 0 := fun h0 ↦ by
    have hne := hv_li.ne_zero j0; rw [h0, map_zero] at hne; exact hne rfl
  have hj0_pos : 0 < E.globalNormSq (v j0) :=
    lt_of_le_of_ne (E.globalNormSq_nonneg _) (Ne.symm (mt (E.globalNormSq_eq_zero_iff _).mp hv0))
  exact lt_of_lt_of_le hj0_pos
    (Finset.single_le_sum (fun j _ ↦ E.globalNormSq_nonneg (v j)) (Finset.mem_univ j0))

/-- **Local Integral-Frame Gram-Trace Covolume Bound**: if `v` is a full-rank family of
`[K : ℚ] * E.rank` integral vectors in `E.lattice` whose archimedean images are `ℝ`-linearly
independent, then $\log \mathrm{covol}(\overline{E})$ is controlled by both the Gram determinant
and the local trace $\sum_i E.\mathrm{globalNormSq}(v_i)$. -/
theorem log_covolume_le_of_integralFrame (E : HermitianLattice K V) (hrk : 0 < E.rank)
    (v : Fin (Module.finrank ℚ K * E.rank) → V)
    (hv_mem : ∀ j, v j ∈ E.lattice)
    (hv_li : LinearIndependent ℝ (fun j ↦ E.archEmbed (v j))) :
    Real.log E.covolume ≤
        (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (fun j ↦ E.archEmbed (v j))).det ∧
      (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (fun j ↦ E.archEmbed (v j))).det ≤
        ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 *
          Real.log ((∑ j, E.globalNormSq (v j)) / ((Module.finrank ℚ K * E.rank : ℕ) : ℝ)) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hpos : 0 < Module.finrank ℚ K * E.rank := Nat.mul_pos Module.finrank_pos hrk
  have _ : Nonempty (Fin (Module.finrank ℚ K * E.rank)) := Fin.pos_iff_nonempty.mp hpos
  have hdim : Fintype.card (Fin (Module.finrank ℚ K * E.rank)) =
      Module.finrank ℝ (ambientArchSpace E.metric) := by
    rw [Fintype.card_fin, E.finrank_ambientArchSpace]
  let b := basisOfLinearIndependentOfCardEqFinrank hv_li hdim
  have hb_fun : (b : Fin (Module.finrank ℚ K * E.rank) → ambientArchSpace E.metric) =
      fun j ↦ E.archEmbed (v j) := coe_basisOfLinearIndependentOfCardEqFinrank hv_li hdim
  have hmain := log_covolume_le_of_basis_mem_lattice E.realLattice b
    (by rw [Fintype.card_fin]; exact hpos) fun j ↦ by
      rw [congrFun hb_fun j]; exact (E.mem_realLattice _).mpr ⟨v j, hv_mem j, rfl⟩
  have htr : gramTrace b = ∑ j, E.globalNormSq (v j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [congrFun hb_fun j, E.norm_archEmbed_sq]
  rw [covolume_def, ambientVolume_def]; rwa [htr, hb_fun, Fintype.card_fin] at hmain

/-- Trace-truncated form of `log_covolume_le_of_integralFrame`: if `∑ j, E.globalNormSq (v j) ≤ T`,
then `Real.log E.covolume ≤ ([K : ℚ] * E.rank) / 2 * Real.log (T / ([K : ℚ] * E.rank))`. -/
theorem log_covolume_le_of_integralFrame_trace (E : HermitianLattice K V) (hrk : 0 < E.rank)
    (v : Fin (Module.finrank ℚ K * E.rank) → V) (hv_mem : ∀ j, v j ∈ E.lattice)
    (hv_li : LinearIndependent ℝ (fun j ↦ E.archEmbed (v j)))
    {T : ℝ} (htr : ∑ j, E.globalNormSq (v j) ≤ T) :
    Real.log E.covolume ≤
      ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) / 2 *
        Real.log (T / ((Module.finrank ℚ K * E.rank : ℕ) : ℝ)) := by
  have hbase := E.log_covolume_le_of_integralFrame hrk v hv_mem hv_li
  have hd_pos : (0 : ℝ) < ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Module.finrank_pos hrk)
  exact (hbase.1.trans hbase.2).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (E.globalNormSq_sum_pos_of_li hrk v hv_li) hd_pos)
      (div_le_div_of_nonneg_right htr hd_pos.le)) (by positivity))

/-- Ambient lifted-frame corollary on graded subquotients `E.subquotient U W`. -/
theorem log_covolume_subquotient_le_of_liftedFrame (E : HermitianLattice K V)
    {U W : Submodule K V} (hrk : 0 < (E.subquotient U W).rank)
    (w : Fin (Module.finrank ℚ K * (E.subquotient U W).rank) → W)
    (hw_mem : ∀ j, (w j : V) ∈ E.lattice)
    (hw_li : LinearIndependent ℝ (fun j ↦
      (E.subquotient U W).archEmbed ((U.comap W.subtype).mkQ (w j))))
    {T : ℝ} (htr : ∑ j, E.globalNormSq (w j : V) ≤ T) :
    Real.log (E.subquotient U W).covolume ≤
      ((Module.finrank ℚ K * (E.subquotient U W).rank : ℕ) : ℝ) / 2 *
        Real.log (T / ((Module.finrank ℚ K * (E.subquotient U W).rank : ℕ) : ℝ)) :=
  (E.subquotient U W).log_covolume_le_of_integralFrame_trace hrk
    (fun j ↦ (U.comap W.subtype).mkQ (w j))
    (fun j ↦ (mem_quotient_lattice (E.subspace W) (U.comap W.subtype) _).mpr
      ⟨w j, (mem_subspace_lattice E W _).mpr (hw_mem j), rfl⟩)
    hw_li ((Finset.sum_le_sum fun j _ ↦ E.globalNormSq_subquotient_le U W (w j)).trans htr)

end SubquotientsAndLocalFrames
end HermitianLattice

/-! ### Section 4: Inductive Gram-Determinant Covolume Recursion & Bost-Slope Theorems -/

section MainRecursionTheorems

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Predicate asserting that every positive-rank step subquotient `E.subquotient (U k) (U (k + 1))`
for `k < m` admits a full-rank integral frame with Gram trace bounded by `datum.trStep k`. -/
@[expose] def HasStepLocalTraceBounds (E : HermitianLattice K V)
    (datum : FilteredGramTruncationDatum) (m : ℕ) (U : ℕ → Submodule K V) : Prop :=
  ∀ k < m, 0 < Module.finrank K (U (k + 1)) - Module.finrank K (U k) →
    ∃ v : Fin (Module.finrank ℚ K * (E.subquotient (U k) (U (k + 1))).rank) →
        (U (k + 1) ⧸ (U k).comap (U (k + 1)).subtype),
      (∀ j, v j ∈ (E.subquotient (U k) (U (k + 1))).lattice) ∧
      LinearIndependent ℝ (fun j ↦ (E.subquotient (U k) (U (k + 1))).archEmbed (v j)) ∧
      ∑ j, (E.subquotient (U k) (U (k + 1))).globalNormSq (v j) ≤ datum.trStep k

/-- **Inductive Gram-Determinant Covolume Upper Recursion**: for an adelic Hermitian lattice
`E : HermitianLattice K V`, truncation data `datum : FilteredGramTruncationDatum`, and ascending
filtration `U 0 ≤ ... ≤ U m` with anchor bound `Real.log (E.subspace (U 0)).covolume ≤
datum.logCov0` and local step Gram-trace truncations `≤ datum.trStep k`, the log-covolume at
step `m` obeys `datum.recursiveLogCovBound rStep [K : ℚ] m`. -/
theorem gramDeterminant_covolume_recursion_upper
    (E : HermitianLattice K V) (datum : FilteredGramTruncationDatum)
    (m : ℕ) (U : ℕ → Submodule K V)
    (hmono : ∀ k < m, U k ≤ U (k + 1))
    (hanchor : Real.log (E.subspace (U 0)).covolume ≤ datum.logCov0)
    (hstep : HasStepLocalTraceBounds E datum m U) :
    Real.log (E.subspace (U m)).covolume ≤
      datum.recursiveLogCovBound
        (fun k ↦ Module.finrank K (U (k + 1)) - Module.finrank K (U k))
        (Module.finrank ℚ K) m := by
  induction m with
  | zero => exact hanchor
  | succ m ih =>
    have hih := ih (fun k hk ↦ hmono k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hUm : U m ≤ U (m + 1) := hmono m (Nat.lt_succ_self m)
    rw [E.log_covolume_subspace_eq_add_subquotient hUm,
      FilteredGramTruncation.recursiveLogCovBound_succ]
    refine add_le_add hih ?_
    have hrk_eq : (E.subquotient (U m) (U (m + 1))).rank =
        Module.finrank K (U (m + 1)) - Module.finrank K (U m) := E.rank_subquotient hUm
    by_cases hr0 : Module.finrank K (U (m + 1)) - Module.finrank K (U m) = 0
    · rw [FilteredGramTruncation.stepLogBound_eq_zero_of_rank_zero datum
        (fun k ↦ Module.finrank K (U (k + 1)) - Module.finrank K (U k)) (Module.finrank ℚ K) m hr0,
        HermitianLattice.covolume_of_rank_zero _ (hrk_eq.trans hr0), Real.log_one]
    · have hrpos : 0 < Module.finrank K (U (m + 1)) - Module.finrank K (U m) :=
        Nat.pos_of_ne_zero hr0
      obtain ⟨v, hv_mem, hv_li, hv_tr⟩ := hstep m (Nat.lt_succ_self m) hrpos
      have hbd := (E.subquotient (U m) (U (m + 1))).log_covolume_le_of_integralFrame_trace
        (hrk_eq.symm ▸ hrpos) v hv_mem hv_li hv_tr
      rw [hrk_eq] at hbd
      simp only [FilteredGramTruncation.stepLogBound,
        (Nat.mul_pos Module.finrank_pos hrpos).ne', ↓reduceIte]; exact hbd

omit [NumberField K] in
private lemma step_zero_le_of_mono {W : Type*} [AddCommGroup W] [Module K W]
    (U : ℕ → Submodule K W) (m : ℕ) (hmono : ∀ k < m, U k ≤ U (k + 1)) : U 0 ≤ U m := by
  induction m with
  | zero => exact le_rfl
  | succ k ih => exact (ih fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj)).trans (hmono k (by omega))

omit [NumberField K] in
private lemma sum_step_finrank_telescope {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (U : ℕ → Submodule K W) (m : ℕ)
    (hmono : ∀ k < m, U k ≤ U (k + 1)) :
    ∑ k ∈ Finset.range m, (Module.finrank K (U (k + 1)) - Module.finrank K (U k)) =
      Module.finrank K (U m) - Module.finrank K (U 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun k hk ↦ hmono k (Nat.lt_succ_of_lt hk))
    have h1 := Submodule.finrank_mono (step_zero_le_of_mono U m fun k hk ↦ hmono k (by omega))
    have h2 := Submodule.finrank_mono (hmono m (Nat.lt_succ_self m))
    rw [Finset.sum_range_succ, hprev]; omega

/-- **Adelic Lattice Covolume Upper Bound from Local Trace Truncations**: for an exhausting
ascending filtration `U 0 ≤ ... ≤ U m = ⊤` of `E : HermitianLattice K V` with ambient rank
`E.rank = datum.D`, bad-locus anchor rank `finrank K (U 0) = datum.dBad < datum.D`, anchor
log-covolume `≤ datum.logCov0`, and local step Gram-trace truncations `≤ datum.trStep k`, both
the exact recursive step-sum bound and the Jensen-collapsed global trace bound hold for
`Real.log E.covolume`. -/
theorem adelicLattice_covolume_from_localTrace_truncation
    (E : HermitianLattice K V) (datum : FilteredGramTruncationDatum)
    (m : ℕ) (U : ℕ → Submodule K V)
    (hmono : ∀ k < m, U k ≤ U (k + 1))
    (hUm : U m = ⊤) (hD : E.rank = datum.D)
    (hDbad : Module.finrank K (U 0) = datum.dBad) (hgood : datum.dBad < datum.D)
    (hanchor : Real.log (E.subspace (U 0)).covolume ≤ datum.logCov0)
    (htr_nn : ∀ k < m, 0 ≤ datum.trStep k)
    (hstep : HasStepLocalTraceBounds E datum m U) :
    Real.log E.covolume ≤
        datum.recursiveLogCovBound
          (fun k ↦ Module.finrank K (U (k + 1)) - Module.finrank K (U k))
          (Module.finrank ℚ K) m ∧
      Real.log E.covolume ≤ datum.collapsedLogCovBound (Module.finrank ℚ K) m := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrec := gramDeterminant_covolume_recursion_upper E datum m U hmono hanchor hstep
  rw [hUm, E.covolume_subspace_top] at hrec
  have hsum : ∑ k ∈ Finset.range m, (Module.finrank K (U (k + 1)) - Module.finrank K (U k)) =
      datum.goodRank := by
    rw [sum_step_finrank_telescope U m hmono, hUm, finrank_top, ← E.rank_def, hD, hDbad,
      FilteredGramTruncation.goodRank]
  have htr_pos : ∀ k < m, 0 < Module.finrank K (U (k + 1)) - Module.finrank K (U k) →
      0 < datum.trStep k := fun k hk hrpos ↦ by
    obtain ⟨v, _, hv_li, hv_tr⟩ := hstep k hk hrpos
    have hrk_eq := E.rank_subquotient (hmono k hk)
    exact lt_of_lt_of_le
      ((E.subquotient (U k) (U (k + 1))).globalNormSq_sum_pos_of_li (hrk_eq.symm ▸ hrpos) v hv_li)
      hv_tr
  have hcoll := datum.recursiveLogCovBound_le_collapsed
    (fun k ↦ Module.finrank K (U (k + 1)) - Module.finrank K (U k))
    (Module.finrank ℚ K) m Module.finrank_pos hgood hsum htr_nn htr_pos
  exact ⟨hrec, hrec.trans hcoll⟩

/-- **Bost-Slope-Anchored Covolume Recursion**: replaces the explicit anchor bound with a nonzero
Bost morphism `ψ : A →ₗ[K] V` from an anchor Hermitian lattice `EA` onto `U 0`, transferring
`EA.muMin - EA.arakelovHeight E ψ |I|` via `muMin_sub_arakelovHeight_le_muMin_range` to bound the
anchor covolume automatically. -/
theorem adelicLattice_covolume_from_bostAnchor_and_localTrace
    {A : Type*} [AddCommGroup A] [Module K A] [Module (𝓞 K) A] [IsScalarTower (𝓞 K) K A]
    (EA : HermitianLattice K A) (E : HermitianLattice K V)
    (ψ : A →ₗ[K] V) (hψ : ψ ≠ 0) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hint : ∀ a ∈ EA.lattice, ψ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice)
    (datum : FilteredGramTruncationDatum) (m : ℕ) (U : ℕ → Submodule K V)
    (hmono : ∀ k < m, U k ≤ U (k + 1))
    (hU0 : U 0 = LinearMap.range ψ) (hUm : U m = ⊤) (hD : E.rank = datum.D)
    (hDbad : Module.finrank K (U 0) = datum.dBad) (hgood : datum.dBad < datum.D)
    (hlog0 : (datum.dBad : ℝ) *
        ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| -
          (EA.muMin - EA.arakelovHeight E ψ
            (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ))) ≤ datum.logCov0)
    (htr_nn : ∀ k < m, 0 ≤ datum.trStep k)
    (hstep : HasStepLocalTraceBounds E datum m U) :
    Real.log E.covolume ≤ datum.collapsedLogCovBound (Module.finrank ℚ K) m := by
  have hlow : EA.muMin - EA.arakelovHeight E ψ
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤
      (E.subspace (U 0)).muHat :=
    (hU0 ▸ EA.muMin_sub_arakelovHeight_le_muMin_range E hψ I hint).trans
      (E.subspace (U 0)).muMin_le_muHat
  have hrk0 : (E.subspace (U 0)).rank = datum.dBad := by rw [HermitianLattice.rank_def, hDbad]
  have hcov_le : (E.subspace (U 0)).covolume ≤ Real.exp datum.logCov0 := by
    by_cases h0 : datum.dBad = 0
    · rw [HermitianLattice.covolume_of_rank_zero _ (hrk0.trans h0)]
      exact Real.one_le_exp (by simpa [h0] using hlog0)
    · have hpos : 0 < (E.subspace (U 0)).rank := hrk0.symm ▸ Nat.pos_of_ne_zero h0
      have hmul := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (E.subspace (U 0)).rank)
      rw [(E.subspace (U 0)).rank_mul_muHat hpos, HermitianLattice.arakelovDeg_def,
        HermitianLattice.chiHat_def, hrk0] at hmul
      exact (Real.log_le_iff_le_exp (E.subspace (U 0)).covolume_pos).mp (by linarith)
  exact (adelicLattice_covolume_from_localTrace_truncation E datum m U hmono hUm hD hDbad hgood
    ((Real.log_le_iff_le_exp (E.subspace (U 0)).covolume_pos).mpr hcov_le) htr_nn hstep).2

/-- Arakelov degree lower bound implied by `adelicLattice_covolume_from_localTrace_truncation`. -/
theorem adelicLattice_arakelovDeg_ge_from_localTrace_truncation
    (E : HermitianLattice K V) (datum : FilteredGramTruncationDatum)
    (m : ℕ) (U : ℕ → Submodule K V)
    (hmono : ∀ k < m, U k ≤ U (k + 1)) (hUm : U m = ⊤) (hD : E.rank = datum.D)
    (hDbad : Module.finrank K (U 0) = datum.dBad) (hgood : datum.dBad < datum.D)
    (hanchor : Real.log (E.subspace (U 0)).covolume ≤ datum.logCov0)
    (htr_nn : ∀ k < m, 0 ≤ datum.trStep k) (hstep : HasStepLocalTraceBounds E datum m U) :
    (datum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) -
        datum.collapsedLogCovBound (Module.finrank ℚ K) m ≤
      E.arakelovDeg := by
  have hcov := (adelicLattice_covolume_from_localTrace_truncation E datum m U hmono hUm hD hDbad
    hgood hanchor htr_nn hstep).2
  rw [HermitianLattice.arakelovDeg_def, HermitianLattice.chiHat_def, hD]; linarith

/-- **Dual Arakelov Degree Upper Bound from Local Dual-Gram Trace Truncation**: applying
`adelicLattice_covolume_from_localTrace_truncation` to `E.dual` and invoking
`HermitianLattice.arakelovDeg_dual` yields an explicit upper bound on `E.arakelovDeg` and an
explicit lower bound on `Real.log E.covolume`. -/
theorem adelicLattice_dual_arakelovDeg_le_from_localTrace_truncation
    (E : HermitianLattice K V) (datum : FilteredGramTruncationDatum)
    (m : ℕ) (U : ℕ → Submodule K (Module.Dual K V))
    (hmono : ∀ k < m, U k ≤ U (k + 1)) (hUm : U m = ⊤) (hD : E.rank = datum.D)
    (hDbad : Module.finrank K (U 0) = datum.dBad) (hgood : datum.dBad < datum.D)
    (hanchor : Real.log (E.dual.subspace (U 0)).covolume ≤ datum.logCov0)
    (htr_nn : ∀ k < m, 0 ≤ datum.trStep k) (hstep : HasStepLocalTraceBounds E.dual datum m U) :
    E.arakelovDeg ≤
        datum.collapsedLogCovBound (Module.finrank ℚ K) m -
          (datum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) ∧
      (datum.D : ℝ) * Real.log |(NumberField.discr K : ℝ)| -
          datum.collapsedLogCovBound (Module.finrank ℚ K) m ≤
        Real.log E.covolume := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hD_dual : E.dual.rank = datum.D := by
    rw [HermitianLattice.rank_def, Subspace.dual_finrank_eq, ← E.rank_def, hD]
  have hge := adelicLattice_arakelovDeg_ge_from_localTrace_truncation E.dual datum m U hmono hUm
    hD_dual hDbad hgood hanchor htr_nn hstep
  rw [E.arakelovDeg_dual] at hge
  have hdeg_le : E.arakelovDeg ≤
      datum.collapsedLogCovBound (Module.finrank ℚ K) m -
        (datum.D : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by linarith
  have hcov_ge : (datum.D : ℝ) * Real.log |(NumberField.discr K : ℝ)| -
      datum.collapsedLogCovBound (Module.finrank ℚ K) m ≤ Real.log E.covolume := by
    rw [HermitianLattice.arakelovDeg_def, HermitianLattice.chiHat_def, hD] at hdeg_le; linarith
  exact ⟨hdeg_le, hcov_ge⟩

private lemma bostFiltered_subspace_arakelovDeg_upper
    (E : HermitianLattice K V) (m : ℕ) (U : ℕ → Submodule K V) (M_bad : ℝ) (B : ℕ → ℝ)
    (hmono : ∀ k < m, U k ≤ U (k + 1))
    (hanchor : (E.subspace (U 0)).arakelovDeg ≤ (Module.finrank K (U 0) : ℝ) * M_bad)
    (hstep : ∀ k < m, ∃ (Tk : Type) (_ : AddCommGroup Tk) (_ : Module K Tk)
        (_ : Module (𝓞 K) Tk) (_ : IsScalarTower (𝓞 K) K Tk)
        (ET : HermitianLattice K Tk)
        (φ : (U (k + 1) ⧸ (U k).comap (U (k + 1)).subtype) →ₗ[K] Tk)
        (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
        Function.Injective φ ∧
        (∀ x ∈ (E.subquotient (U k) (U (k + 1))).lattice,
          φ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • ET.lattice) ∧
        ET.muMax + (E.subquotient (U k) (U (k + 1))).arakelovHeight ET φ
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ B k) :
    (E.subspace (U m)).arakelovDeg ≤
      (Module.finrank K (U 0) : ℝ) * M_bad +
        ∑ k ∈ Finset.range m,
          ((Module.finrank K (U (k + 1)) - Module.finrank K (U k) : ℕ) : ℝ) * B k := by
  induction m with
  | zero => simpa using hanchor
  | succ m ih =>
    have hih := ih (fun k hk ↦ hmono k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hUm' : U m ≤ U (m + 1) := hmono m (Nat.lt_succ_self m)
    rw [E.arakelovDeg_subspace_eq_add_subquotient hUm', Finset.sum_range_succ, ← add_assoc]
    refine add_le_add hih ?_
    set Q := E.subquotient (U m) (U (m + 1))
    have hrkQ : Q.rank = Module.finrank K (U (m + 1)) - Module.finrank K (U m) :=
      E.rank_subquotient hUm'
    by_cases hr0 : Q.rank = 0
    · rw [HermitianLattice.arakelovDeg_of_rank_zero Q hr0, ← hrkQ, hr0, Nat.cast_zero, zero_mul]
    · have hrpos : 0 < Q.rank := Nat.pos_of_ne_zero hr0
      obtain ⟨Tk, _, _, _, _, ET, φ, I, hinj, hint, hB⟩ := hstep m (Nat.lt_succ_self m)
      have hbost := Q.bost_subspaceDegree_quotient_le ET φ I hint ⊤ ⊥
      have hker : LinearMap.ker ((⊥ : Submodule K Tk).mkQ.comp φ) = ⊥ := by
        rw [LinearMap.ker_eq_bot']; intro x hx
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_bot] at hx
        exact hinj (hx.trans (map_zero φ).symm)
      have hdeg_bot : Q.subspaceDegree (⊤ ⊓ LinearMap.ker ((⊥ : Submodule K Tk).mkQ.comp φ)) =
          0 := by rw [hker, inf_bot_eq, Q.subspaceDegree_bot]
      have _ : FiniteDimensional K (U (m + 1) ⧸ (U m).comap (U (m + 1)).subtype) :=
        Module.Finite.of_isFullLattice Q.lattice
      have _ : FiniteDimensional K Tk := Module.Finite.of_isFullLattice ET.lattice
      have hmap_rk : Module.finrank K (((⊤ : Submodule K _).map φ).map
          (⊥ : Submodule K Tk).mkQ) = Q.rank := by
        have hmkQ_inj : Function.Injective (⊥ : Submodule K Tk).mkQ := by
          rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]
        rw [← LinearMap.range_eq_map, (Submodule.equivMapOfInjective _ hmkQ_inj _).symm.finrank_eq,
          LinearMap.finrank_range_of_inj hinj, Q.rank_def]
      have hq_sub : (ET.quotient ⊥).subspaceDegree
          (((⊤ : Submodule K _).map φ).map (⊥ : Submodule K Tk).mkQ) ≤
          (Q.rank : ℝ) * ET.muMax := by
        rw [ET.subspaceDegree_quotient_eq_quotientArakelovDegree ⊥,
          Submodule.quotientArakelovDegree_def, ET.subspaceDegree_bot, sub_zero]
        have hcomap : (((⊤ : Submodule K _).map φ).map (⊥ : Submodule K Tk).mkQ).comap
            (⊥ : Submodule K Tk).mkQ = LinearMap.range φ := by
          ext y; simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top, true_and,
            LinearMap.mem_range]
          refine ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨φ x, ⟨x, rfl⟩, by rw [hx]⟩⟩
          have heq := (Submodule.Quotient.eq (⊥ : Submodule K Tk)).mp hy
          rw [Submodule.mem_bot, sub_eq_zero] at heq; exact ⟨x, heq⟩
        rw [hcomap]
        have hrange_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ by
          have h0 : Module.finrank K (LinearMap.range φ) = 0 := by rw [hbot, finrank_bot]
          rw [LinearMap.finrank_range_of_inj hinj, ← Q.rank_def] at h0; exact hr0 h0
        have hrk_range : (ET.subspace (LinearMap.range φ)).rank = Q.rank := by
          rw [HermitianLattice.rank_def, LinearMap.finrank_range_of_inj hinj, Q.rank_def]
        have hmul := mul_le_mul_of_nonneg_left (ET.subspace_muHat_le_muMax hrange_ne)
          (Nat.cast_nonneg (ET.subspace (LinearMap.range φ)).rank)
        rwa [(ET.subspace (LinearMap.range φ)).rank_mul_muHat (hrk_range.symm ▸ hrpos),
          hrk_range, ← ET.subspaceDegree_def] at hmul
      rw [Q.subspaceDegree_top, hdeg_bot, sub_zero, hmap_rk] at hbost
      have hmulB := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg Q.rank)
      rw [← hrkQ]; linarith

/-- **Bost-Filtered Arakelov Degree Upper Bound**: along an ascending filtration
`U 0 ≤ ... ≤ U m = ⊤` of `E`, if `(E.subspace (U 0)).arakelovDeg ≤ dBad * M_bad` and each
graded subquotient `Q_k` admits an injective Bost evaluation morphism `φ_k : Q_k ↪ ET_k` with
`ET_k.muMax + arakelovHeight ≤ B k`, then
`E.arakelovDeg ≤ dBad * M_bad + ∑ k < m, rStep k * B k`. -/
theorem adelicLattice_bostFiltered_arakelovDeg_upper
    (E : HermitianLattice K V) (m : ℕ) (U : ℕ → Submodule K V) (M_bad : ℝ) (B : ℕ → ℝ)
    (hmono : ∀ k < m, U k ≤ U (k + 1)) (hUm : U m = ⊤)
    (hanchor : (E.subspace (U 0)).arakelovDeg ≤ (Module.finrank K (U 0) : ℝ) * M_bad)
    (hstep : ∀ k < m, ∃ (Tk : Type) (_ : AddCommGroup Tk) (_ : Module K Tk)
        (_ : Module (𝓞 K) Tk) (_ : IsScalarTower (𝓞 K) K Tk)
        (ET : HermitianLattice K Tk)
        (φ : (U (k + 1) ⧸ (U k).comap (U (k + 1)).subtype) →ₗ[K] Tk)
        (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ),
        Function.Injective φ ∧
        (∀ x ∈ (E.subquotient (U k) (U (k + 1))).lattice,
          φ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • ET.lattice) ∧
        ET.muMax + (E.subquotient (U k) (U (k + 1))).arakelovHeight ET φ
          (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≤ B k) :
    E.arakelovDeg ≤
      (Module.finrank K (U 0) : ℝ) * M_bad +
        ∑ k ∈ Finset.range m,
          ((Module.finrank K (U (k + 1)) - Module.finrank K (U k) : ℕ) : ℝ) * B k := by
  have hmain := bostFiltered_subspace_arakelovDeg_upper E m U M_bad B hmono hanchor hstep
  rwa [hUm, ← E.subspaceDegree_def, E.subspaceDegree_top] at hmain

end MainRecursionTheorems

/-! ### Section 5: Concrete Closed Ground Witnesses and Sharpness Counterexamples -/

section GroundWitnessesAndSharpness
private lemma rat_infinitePlace_isReal_local (w : InfinitePlace ℚ) : w.IsReal := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
    rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
  have hw_le := Finset.single_le_sum (f := fun u : InfinitePlace ℚ ↦ u.mult)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  rcases w.isReal_or_isComplex with hr | hc
  · exact hr
  · have hm : w.mult = 2 := InfinitePlace.mult_isComplex ⟨w, hc⟩; omega

private lemma rat_globalNormSq_trivial (q : ℚ) :
    (HermitianLattice.trivial ℚ).globalNormSq q = (q : ℝ) ^ 2 := by
  rw [HermitianLattice.globalNormSq_def]
  have hterm : ∀ w : InfinitePlace ℚ,
      (w.mult : ℝ) * (HermitianLattice.trivial ℚ).placeNorm w q ^ 2 =
        (w.mult : ℝ) * (q : ℝ) ^ 2 := fun w ↦ by
    have hw := rat_infinitePlace_isReal_local w
    have hq : w.embedding_of_isReal hw q = (q : ℝ) := map_ratCast (w.embedding_of_isReal hw) q
    rw [HermitianLattice.trivial_def, HermitianLattice.placeNorm_ofArakelovDivisor,
      ArakelovDivisor.zero_archNormAt, ← InfinitePlace.norm_embedding_of_isReal hw q, hq,
      Real.norm_eq_abs, sq_abs]
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    Module.finrank_self, Nat.cast_one, one_mul]

private lemma algMap_mem_trivial_lattice (K : Type*) [Field K] [NumberField K] (a : 𝓞 K) :
    (a : K) ∈ (HermitianLattice.trivial K).lattice := by
  rw [HermitianLattice.trivial_def, HermitianLattice.ofArakelovDivisor_lattice]
  change (a : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule
  rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]; exact ⟨a, rfl⟩

private lemma mem_diagRankTwo_lattice {K : Type*} [Field K] [NumberField K]
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : K × K) :
    x ∈ (diagRankTwo K r₁ r₂ hr₁ hr₂).lattice ↔
      x.1 ∈ (HermitianLattice.trivial K).lattice ∧ x.2 ∈ (HermitianLattice.trivial K).lattice := by
  rw [diagRankTwo_def, HermitianLattice.orthSum_lattice, Submodule.mem_prod,
    HermitianLattice.scaleMetric_lattice, HermitianLattice.scaleMetric_lattice]

private lemma diagRankTwo_rat_globalNormSq (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (x : ℚ × ℚ) :
    (diagRankTwo ℚ r₁ r₂ hr₁ hr₂).globalNormSq x =
      r₁ ^ 2 * (x.1 : ℝ) ^ 2 + r₂ ^ 2 * (x.2 : ℝ) ^ 2 := by
  rw [diagRankTwo_def, HermitianLattice.globalNormSq_def]
  have hsplit : ∀ w : InfinitePlace ℚ,
      (w.mult : ℝ) * (((HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ r₁) (fun _ ↦ hr₁)).orthSum
        ((HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ r₂) (fun _ ↦ hr₂))).placeNorm w
          x ^ 2 =
        r₁ ^ 2 * ((w.mult : ℝ) * (HermitianLattice.trivial ℚ).placeNorm w x.1 ^ 2) +
          r₂ ^ 2 * ((w.mult : ℝ) * (HermitianLattice.trivial ℚ).placeNorm w x.2 ^ 2) := fun w ↦ by
    rw [HermitianLattice.placeNorm_orthSum_sq, HermitianLattice.placeNorm_scaleMetric,
      HermitianLattice.placeNorm_scaleMetric]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← HermitianLattice.globalNormSq_def,
    rat_globalNormSq_trivial]

private lemma linearIndependent_fin_one_archEmbed {W : Type*} [AddCommGroup W] [Module ℚ W]
    [Module (𝓞 ℚ) W] [IsScalarTower (𝓞 ℚ) ℚ W] (Q : HermitianLattice ℚ W) (n : ℕ) (hn : n = 1)
    (q : W) (hq : q ≠ 0) :
    LinearIndependent ℝ (fun _ : Fin n ↦ Q.archEmbed q) := by
  subst hn; rw [linearIndependent_iff']; intro s g hsum j hj
  rw [show s = {j} by ext a; simp [Subsingleton.elim a j, hj], Finset.sum_singleton,
    smul_eq_zero] at hsum
  exact hsum.resolve_right fun h0 ↦ hq (Q.archEmbed_injective (h0.trans (map_zero _).symm))

private def ratTwoStepFilt : ℕ → Submodule ℚ (ℚ × ℚ)
  | 0 => ⊥ | 1 => LinearMap.range (LinearMap.inl ℚ ℚ ℚ) | _ => ⊤

private lemma ratTwoStepFilt_finrank :
    Module.finrank ℚ (ratTwoStepFilt 0) = 0 ∧ Module.finrank ℚ (ratTwoStepFilt 1) = 1 ∧
      Module.finrank ℚ (ratTwoStepFilt 2) = 2 :=
  ⟨finrank_bot ℚ (ℚ × ℚ),
    by change Module.finrank ℚ (LinearMap.range (LinearMap.inl ℚ ℚ ℚ)) = 1
       rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self],
    by change Module.finrank ℚ (⊤ : Submodule ℚ (ℚ × ℚ)) = 2
       rw [finrank_top, Module.finrank_prod, Module.finrank_self]⟩

private lemma rat_step_frame {U W : Submodule ℚ (ℚ × ℚ)} (E : HermitianLattice ℚ (ℚ × ℚ))
    (hrk : (E.subquotient U W).rank = 1) (w : W) (hw_mem : (w : ℚ × ℚ) ∈ E.lattice)
    (hq_ne : (U.comap W.subtype).mkQ w ≠ 0) {T : ℝ} (htr : E.globalNormSq (w : ℚ × ℚ) ≤ T) :
    ∃ v : Fin (Module.finrank ℚ ℚ * (E.subquotient U W).rank) → (W ⧸ U.comap W.subtype),
      (∀ j, v j ∈ (E.subquotient U W).lattice) ∧
      LinearIndependent ℝ (fun j ↦ (E.subquotient U W).archEmbed (v j)) ∧
      ∑ j, (E.subquotient U W).globalNormSq (v j) ≤ T := by
  have hdim : Module.finrank ℚ ℚ * (E.subquotient U W).rank = 1 := by
    rw [Module.finrank_self, hrk]
  refine ⟨fun _ ↦ (U.comap W.subtype).mkQ w,
    fun _ ↦ (HermitianLattice.mem_quotient_lattice _ _ _).mpr
      ⟨w, (HermitianLattice.mem_subspace_lattice E W _).mpr hw_mem, rfl⟩,
    linearIndependent_fin_one_archEmbed _ _ hdim _ hq_ne, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, one_smul]
  exact (E.globalNormSq_subquotient_le U W w).trans htr

/-- **Ground Witness 1 (Closed `0`-Binder over `ℚ`, Tight Anisotropic Rank-2 Recursion)**:
on `E = diagRankTwo ℚ 1 2` with 2-step filtration `⊥ ≤ range inl ≤ ⊤` and local traces
`trStep = [1, 4]`, `adelicLattice_covolume_from_localTrace_truncation` achieves exact equality
`Real.log E.covolume = Real.log 2 = datum.recursiveLogCovBound rStep 1 2`, strictly beating the
Jensen-collapsed bound `Real.log (5 / 2)`. -/
theorem gramCovolumeRecursion_diagRankTwo_rat_tight :
    let E := diagRankTwo ℚ 1 2 (by norm_num) (by norm_num)
    let U : ℕ → Submodule ℚ (ℚ × ℚ) := fun k ↦
      if k = 0 then ⊥ else if k = 1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else ⊤
    let datum : FilteredGramTruncationDatum :=
      { D := 2, dBad := 0, trStep := fun k ↦ if k = 0 then 1 else 4, logCov0 := 0 }
    let rStep : ℕ → ℕ := fun k ↦ Module.finrank ℚ (U (k + 1)) - Module.finrank ℚ (U k)
    Real.log E.covolume = Real.log 2 ∧
      datum.recursiveLogCovBound rStep (Module.finrank ℚ ℚ) 2 = Real.log 2 ∧
      datum.collapsedLogCovBound (Module.finrank ℚ ℚ) 2 = Real.log (5 / 2) ∧
      Real.log E.covolume ≤ datum.recursiveLogCovBound rStep (Module.finrank ℚ ℚ) 2 ∧
      datum.recursiveLogCovBound rStep (Module.finrank ℚ ℚ) 2 <
        datum.collapsedLogCovBound (Module.finrank ℚ ℚ) 2 := by
  intro E U datum rStep
  set G := ratTwoStepFilt
  have hUeq : U = G := funext fun k ↦ by cases k with | zero => rfl | succ k => cases k <;> rfl
  have hcov : E.covolume = 2 := by
    rw [covolume_diagRankTwo, Module.finrank_self, NumberField.discr_rat]; norm_num
  obtain ⟨h0_rk, h1_rk, h2_rk⟩ := ratTwoStepFilt_finrank
  have hr0 : rStep 0 = 1 := by dsimp only [rStep]; rw [hUeq]; exact by rw [h1_rk, h0_rk]
  have hr1 : rStep 1 = 1 := by dsimp only [rStep]; rw [hUeq]; exact by rw [h2_rk, h1_rk]
  have hmono : ∀ k < 2, G k ≤ G (k + 1) := fun k hk ↦ by interval_cases k; exacts [bot_le, le_top]
  have hanchor : Real.log (E.subspace (G 0)).covolume ≤ datum.logCov0 := by
    rw [HermitianLattice.covolume_of_rank_zero _ (by rw [HermitianLattice.rank_def]; exact h0_rk),
      Real.log_one]
  have hstep : HasStepLocalTraceBounds E datum 2 G := fun k hk _ ↦ by
    interval_cases k
    · exact rat_step_frame E (by rw [E.rank_subquotient (hmono 0 (by decide)), h1_rk, h0_rk])
        (⟨(1, 0), 1, rfl⟩ : G 1) ((mem_diagRankTwo_lattice _ _ _ _ _).mpr
          ⟨by simpa using algMap_mem_trivial_lattice ℚ 1, Submodule.zero_mem _⟩)
        (fun h0 ↦ by
          have hm : ((1 : ℚ), (0 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) :=
            (Submodule.Quotient.mk_eq_zero ((G 0).comap (G 1).subtype)).mp h0
          simp at hm)
        (by dsimp only [E, datum]; rw [diagRankTwo_rat_globalNormSq]; norm_num)
    · exact rat_step_frame E (by rw [E.rank_subquotient (hmono 1 (by decide)), h2_rk, h1_rk])
        (⟨(0, 1), trivial⟩ : G 2) ((mem_diagRankTwo_lattice _ _ _ _ _).mpr
          ⟨Submodule.zero_mem _, by simpa using algMap_mem_trivial_lattice ℚ 1⟩)
        (fun h0 ↦ by
          rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨a, ha⟩
          exact zero_ne_one (congrArg Prod.snd ha))
        (by dsimp only [E, datum]; rw [diagRankTwo_rat_globalNormSq]; norm_num)
  have hmain := adelicLattice_covolume_from_localTrace_truncation E datum 2 G hmono
    rfl (rank_diagRankTwo _ _ _ _ _) h0_rk (by decide) hanchor
    (fun k hk ↦ by interval_cases k <;> norm_num [datum]) hstep
  have hrec_val : datum.recursiveLogCovBound rStep (Module.finrank ℚ ℚ) 2 = Real.log 2 := by
    rw [FilteredGramTruncation.recursiveLogCovBound_eq_sum, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [FilteredGramTruncation.stepLogBound, Module.finrank_self, one_mul, hr0, hr1,
      one_ne_zero, ↓reduceIte, datum]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hcoll_val : datum.collapsedLogCovBound (Module.finrank ℚ ℚ) 2 = Real.log (5 / 2) := by
    rw [FilteredGramTruncation.collapsedLogCovBound, FilteredGramTruncation.totalTrace,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [FilteredGramTruncation.goodRank, Module.finrank_self, one_mul, datum]; norm_num
  have h1 : Real.log E.covolume ≤ datum.recursiveLogCovBound rStep (Module.finrank ℚ ℚ) 2 := by
    rw [← show (fun k ↦ Module.finrank ℚ (G (k + 1)) - Module.finrank ℚ (G k)) = rStep from
      funext fun k ↦ by dsimp only [rStep]; rw [hUeq]]
    exact hmain.1
  exact ⟨by rw [hcov], hrec_val, hcoll_val, h1,
    by rw [hrec_val, hcoll_val]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩

private lemma cyclotomicFour_sqrtd_sq :
    (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ) ^ 2 = -1 := by
  have h0 := congrArg (algebraMap (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ))
    gaussianIntEquivCyclotomicFour_sqrtd_sq
  rwa [map_pow, map_neg, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h0

private lemma cyclotomicFour_not_isReal_local (w : InfinitePlace (CyclotomicField 4 ℚ)) :
    ¬ w.IsReal := fun hw ↦ by
  have hsq : w.embedding_of_isReal hw (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd :
      CyclotomicField 4 ℚ) ^ 2 = -1 := by
    rw [← map_pow, cyclotomicFour_sqrtd_sq, map_neg, map_one]
  nlinarith [sq_nonneg (w.embedding_of_isReal hw
    (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ))]

private lemma linearIndependent_gaussian_pair {W : Type*} [AddCommGroup W]
    [Module (CyclotomicField 4 ℚ) W] [Module (𝓞 (CyclotomicField 4 ℚ)) W]
    [IsScalarTower (𝓞 (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ) W]
    (Q : HermitianLattice (CyclotomicField 4 ℚ) W) (n : ℕ) (hn : n = 2) (q : W) (hq : q ≠ 0) :
    let ζ : CyclotomicField 4 ℚ :=
      (GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd : CyclotomicField 4 ℚ)
    LinearIndependent ℝ (fun j : Fin n ↦ Q.archEmbed (if j.val = 0 then q else ζ • q)) := by
  subst hn; intro ζ
  obtain ⟨w0⟩ := Finset.univ_nonempty (α := InfinitePlace (CyclotomicField 4 ℚ))
  have hw0c : w0.IsComplex :=
    (InfinitePlace.not_isReal_iff_isComplex).mp (cyclotomicFour_not_isReal_local w0)
  let wc : {w : InfinitePlace (CyclotomicField 4 ℚ) // w.IsComplex} := ⟨w0, hw0c⟩
  have hφ_re : (w0.embedding ζ).re = 0 ∧ (w0.embedding ζ).im ^ 2 = 1 := by
    have hφ_sq : w0.embedding ζ ^ 2 = -1 := by
      rw [← map_pow, cyclotomicFour_sqrtd_sq, map_neg, map_one]
    have hre := congrArg Complex.re hφ_sq; have him := congrArg Complex.im hφ_sq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re,
      Complex.neg_im, Complex.one_im, neg_zero] at hre him
    exact ⟨by nlinarith, by nlinarith⟩
  rw [Fintype.linearIndependent_iff]; intro g hsum
  have hc := congrArg (fun z : ambientArchSpace Q.metric ↦ (z.complexPart wc).val) hsum
  rw [Fin.sum_univ_two] at hc
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hc
  have hval : ((g 0 • Q.archEmbed q + g 1 • Q.archEmbed (ζ • q)).complexPart wc).val =
      g 0 • ((1 : ScalarLift w0.embedding) ⊗ₜ[CyclotomicField 4 ℚ] q) +
        g 1 • ((1 : ScalarLift w0.embedding) ⊗ₜ[CyclotomicField 4 ℚ] (ζ • q)) := by
    change ((g 0 • Q.archEmbed q).complexPart wc).val +
        ((g 1 • Q.archEmbed (ζ • q)).complexPart wc).val = _
    rw [ambientArchSpace.smul_complexPart, ambientArchSpace.smul_complexPart,
      Q.archEmbed_complexPart, Q.archEmbed_complexPart]; rfl
  rw [hval, show (ambientArchSpace.complexPart (0 : ambientArchSpace Q.metric) wc).val = 0 from rfl]
    at hc
  have hreal : ∀ (r : ℝ) (z : PlaceFiber w0.embedding W), r • z = (r : ℂ) • z := fun r z ↦ by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have htmul : (1 : ScalarLift w0.embedding) ⊗ₜ[CyclotomicField 4 ℚ] (ζ • q) =
      (w0.embedding ζ) • ((1 : ScalarLift w0.embedding) ⊗ₜ[CyclotomicField 4 ℚ] q) := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show algebraMap (CyclotomicField 4 ℚ) (ScalarLift w0.embedding) ζ =
        (w0.embedding ζ) • (1 : ScalarLift w0.embedding) by ext; simp, ← TensorProduct.smul_tmul']
  rw [hreal, hreal, htmul, smul_smul, ← add_smul] at hc
  have hq_ne : ((1 : ScalarLift w0.embedding) ⊗ₜ[CyclotomicField 4 ℚ] q) ≠ 0 := fun hz ↦
    hq ((Q.placeNorm_eq_zero_iff w0 q).mp
      (by rw [Q.placeNorm_of_isComplex hw0c, hz]; exact norm_zero))
  have hcoeff : (g 0 : ℂ) + (g 1 : ℂ) * w0.embedding ζ = 0 := by
    by_contra hcne; apply hq_ne
    have h1 := congrArg (((g 0 : ℂ) + (g 1 : ℂ) * w0.embedding ζ)⁻¹ • ·) hc
    rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul, smul_zero] at h1
  have hg1 : g 1 = 0 := by
    have him := congrArg Complex.im hcoeff
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right fun h0 ↦ by rw [h0] at hφ_re; norm_num at hφ_re
  have hg0 : g 0 = 0 := by
    rw [hg1, Complex.ofReal_zero, zero_mul, add_zero] at hcoeff
    exact Complex.ofReal_eq_zero.mp hcoeff
  intro j; fin_cases j <;> assumption

private lemma gaussian_diag_globalNormSq (x : CyclotomicField 4 ℚ × CyclotomicField 4 ℚ)
    (a b : ℝ) (hx1 : ∀ w : InfinitePlace (CyclotomicField 4 ℚ), w x.1 = a)
    (hx2 : ∀ w : InfinitePlace (CyclotomicField 4 ℚ), w x.2 = b) :
    gaussianUnstableRankTwo.globalNormSq x = (1 / 2 : ℝ) * a ^ 2 + 8 * b ^ 2 := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _
  have hfinK : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]; decide
  rw [gaussianUnstableRankTwo_def, diagRankTwo_def, HermitianLattice.globalNormSq_def]
  have hterm : ∀ w : InfinitePlace (CyclotomicField 4 ℚ),
      (w.mult : ℝ) * (((HermitianLattice.trivial _).scaleMetric (fun _ ↦ (1 / 2 : ℝ))
          (by norm_num)).orthSum
        ((HermitianLattice.trivial _).scaleMetric (fun _ ↦ (2 : ℝ)) (by norm_num))).placeNorm w
          x ^ 2 =
        (w.mult : ℝ) * ((1 / 4 : ℝ) * a ^ 2 + 4 * b ^ 2) := fun w ↦ by
    rw [HermitianLattice.placeNorm_orthSum_sq, HermitianLattice.placeNorm_scaleMetric,
      HermitianLattice.placeNorm_scaleMetric, HermitianLattice.trivial_def,
      HermitianLattice.placeNorm_ofArakelovDivisor, HermitianLattice.placeNorm_ofArakelovDivisor,
      ArakelovDivisor.zero_archNormAt, ArakelovDivisor.zero_archNormAt, hx1 w, hx2 w]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hfinK]
  norm_num; ring

private def gaussianOneStepFilt :
    ℕ → Submodule (CyclotomicField 4 ℚ) (CyclotomicField 4 ℚ × CyclotomicField 4 ℚ)
  | 0 => LinearMap.range (LinearMap.inl (CyclotomicField 4 ℚ) _ _)
  | _ => ⊤

/-- **Ground Witness 2 (Closed `0`-Binder over `ℚ(i)`, Non-Zero Bad-Locus Anchor)**:
directly instantiates `adelicLattice_covolume_from_localTrace_truncation` on
`gaussianUnstableRankTwo` over `CyclotomicField 4 ℚ` (`[ℚ(i) : ℚ] = 2`, `|Δ| = 4`, `D = 2`,
bad-locus anchor `U 0 = range inl` of rank `dBad = 1` with `logCov0 = -Real.log 2`, step trace
`trStep 0 = 16`), achieving exact attainment `Real.log E.covolume = Real.log 4`. -/
theorem gramCovolumeRecursion_gaussian_badLocus_tight :
    let K := CyclotomicField 4 ℚ
    let E := gaussianUnstableRankTwo
    let U : ℕ → Submodule K (K × K) := fun k ↦
      if k = 0 then LinearMap.range (LinearMap.inl K K K) else ⊤
    let datum : FilteredGramTruncationDatum :=
      { D := 2, dBad := 1, trStep := fun _ ↦ 16, logCov0 := -Real.log 2 }
    let rStep : ℕ → ℕ := fun k ↦ Module.finrank K (U (k + 1)) - Module.finrank K (U k)
    Real.log E.covolume = Real.log 4 ∧
      datum.badDefect = 1 / 2 ∧
      datum.recursiveLogCovBound rStep (Module.finrank ℚ K) 1 = Real.log 4 ∧
      datum.collapsedLogCovBound (Module.finrank ℚ K) 1 = Real.log 4 ∧
      Real.log E.covolume ≤ datum.recursiveLogCovBound rStep (Module.finrank ℚ K) 1 ∧
      Real.log E.covolume ≤ datum.collapsedLogCovBound (Module.finrank ℚ K) 1 := by
  intro K E U datum rStep
  set G := gaussianOneStepFilt
  have _ : IsCyclotomicExtension {4} ℚ K := by
    convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim _ _
  have hfinK : Module.finrank ℚ K = 2 := by rw [IsCyclotomicExtension.Rat.finrank 4 K]; decide
  have hUeq : U = G := funext fun k ↦ by cases k <;> rfl
  let ζ₀ : 𝓞 K := GaussianInt.gaussianIntEquivCyclotomicFour Zsqrtd.sqrtd
  let ζ : K := (ζ₀ : K)
  have hζ_w : ∀ w : InfinitePlace K, w ζ = 1 := fun w ↦ by
    have hw2 : w ζ ^ 2 = 1 := by
      rw [← map_pow, cyclotomicFour_sqrtd_sq]
      change w.val (-1) = 1; rw [AbsoluteValue.map_neg, map_one]
    have hnn : 0 ≤ w ζ := AbsoluteValue.nonneg w.val ζ
    nlinarith
  have hU0_rk : Module.finrank K (G 0) = 1 := by
    rw [show G 0 = LinearMap.range (LinearMap.inl K K K) from rfl,
      LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hU1_rk : Module.finrank K (G 1) = 2 := by
    rw [show G 1 = ⊤ from rfl, finrank_top, Module.finrank_prod, Module.finrank_self]
  have hmono : ∀ k < 1, G k ≤ G (k + 1) := fun k hk ↦ by interval_cases k; exact le_top
  have hlat : ∀ (a b : K), a ∈ (HermitianLattice.trivial K).lattice →
      b ∈ (HermitianLattice.trivial K).lattice → (a, b) ∈ E.lattice := fun a b ha hb ↦ by
    dsimp only [E]; rw [gaussianUnstableRankTwo_def, mem_diagRankTwo_lattice]; exact ⟨ha, hb⟩
  have hanchor : Real.log (E.subspace (G 0)).covolume ≤ datum.logCov0 := by
    have hdim0 : Module.finrank ℚ K * (E.subspace (G 0)).rank = 2 := by
      rw [hfinK, HermitianLattice.rank_def, hU0_rk]
    let u0 : G 0 := ⟨(1, 0), 1, rfl⟩
    let v0 : Fin (Module.finrank ℚ K * (E.subspace (G 0)).rank) → G 0 :=
      fun j ↦ if j.val = 0 then u0 else ζ • u0
    have hv0_mem : ∀ j, v0 j ∈ (E.subspace (G 0)).lattice := fun j ↦ by
      rw [HermitianLattice.mem_subspace_lattice]; dsimp only [v0]; split_ifs
      · exact hlat 1 0 (by simpa using algMap_mem_trivial_lattice K 1) (Submodule.zero_mem _)
      · rw [show ((ζ • u0 : G 0) : K × K) = (ζ, 0) by ext <;> simp [u0]]
        exact hlat ζ 0 (algMap_mem_trivial_lattice K ζ₀) (Submodule.zero_mem _)
    have hv0_tr : ∑ j, (E.subspace (G 0)).globalNormSq (v0 j) ≤ 1 := by
      rw [← Equiv.sum_comp (finCongr hdim0).symm, Fin.sum_univ_two]
      simp only [v0, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
        Fin.val_one, one_ne_zero, HermitianLattice.globalNormSq_def,
        HermitianLattice.placeNorm_subspace]
      rw [← HermitianLattice.globalNormSq_def, ← HermitianLattice.globalNormSq_def,
        show ((ζ • u0 : G 0) : K × K) = (ζ, 0) by ext <;> simp [u0]]
      have h1 := gaussian_diag_globalNormSq (1, 0) 1 0 (fun w ↦ map_one w) (fun w ↦ map_zero w)
      have h2 := gaussian_diag_globalNormSq (ζ, 0) 1 0 hζ_w (fun w ↦ map_zero w)
      simpa [u0] using (show (1 / 2 : ℝ) * 1 ^ 2 + 8 * 0 ^ 2 +
        ((1 / 2 : ℝ) * 1 ^ 2 + 8 * 0 ^ 2) ≤ 1 by norm_num).trans_eq' (by rw [h1, h2])
    have hbd := (E.subspace (G 0)).log_covolume_le_of_integralFrame_trace
      (by rw [HermitianLattice.rank_def, hU0_rk]; decide) v0 hv0_mem
      (linearIndependent_gaussian_pair (E.subspace (G 0)) _ hdim0 u0
        (fun h0 ↦ one_ne_zero (congrArg (fun x : G 0 ↦ (x : K × K).1) h0))) hv0_tr
    rw [hdim0] at hbd; simpa [datum, Real.log_inv] using hbd
  have hstep : HasStepLocalTraceBounds E datum 1 G := fun k hk _ ↦ by
    interval_cases k
    have hdimQ : Module.finrank ℚ K * (E.subquotient (G 0) (G 1)).rank = 2 := by
      rw [hfinK, E.rank_subquotient (hmono 0 (by decide)), hU0_rk, hU1_rk]
    let w1 : G 1 := ⟨(0, 1), trivial⟩
    let q1 := ((G 0).comap (G 1).subtype).mkQ w1
    let vQ : Fin (Module.finrank ℚ K * (E.subquotient (G 0) (G 1)).rank) →
        (↥(G 1) ⧸ (G 0).comap (G 1).subtype) := fun j ↦ if j.val = 0 then q1 else ζ • q1
    have hvQ_mem : ∀ j, vQ j ∈ (E.subquotient (G 0) (G 1)).lattice := fun j ↦ by
      dsimp only [vQ]; split_ifs
      · exact (HermitianLattice.mem_quotient_lattice _ _ _).mpr ⟨w1,
          (HermitianLattice.mem_subspace_lattice _ _ _).mpr
            (hlat 0 1 (Submodule.zero_mem _) (by simpa using algMap_mem_trivial_lattice K 1)), rfl⟩
      · refine (HermitianLattice.mem_quotient_lattice _ _ _).mpr ⟨ζ • w1, ?_, map_smul _ ζ w1⟩
        rw [HermitianLattice.mem_subspace_lattice,
          show ((ζ • w1 : G 1) : K × K) = (0, ζ) by ext <;> simp [w1]]
        exact hlat 0 ζ (Submodule.zero_mem _) (algMap_mem_trivial_lattice K ζ₀)
    have hvQ_tr : ∑ j, (E.subquotient (G 0) (G 1)).globalNormSq (vQ j) ≤ datum.trStep 0 := by
      rw [← Equiv.sum_comp (finCongr hdimQ).symm, Fin.sum_univ_two]
      simp only [vQ, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
        Fin.val_one, one_ne_zero]
      have hle1 : (E.subquotient (G 0) (G 1)).globalNormSq q1 ≤ 8 :=
        (E.globalNormSq_subquotient_le _ _ w1).trans (by
          have h1 := gaussian_diag_globalNormSq (0, 1) 0 1 (fun w ↦ map_zero w) (fun w ↦ map_one w)
          dsimp only [w1, E]; linarith)
      have hle2 : (E.subquotient (G 0) (G 1)).globalNormSq (ζ • q1) ≤ 8 := by
        rw [show ζ • q1 = ((G 0).comap (G 1).subtype).mkQ (ζ • w1) from (map_smul _ ζ w1).symm]
        refine (E.globalNormSq_subquotient_le _ _ (ζ • w1)).trans ?_
        rw [show ((ζ • w1 : G 1) : K × K) = (0, ζ) by ext <;> simp [w1]]
        have h2 := gaussian_diag_globalNormSq (0, ζ) 0 1 (fun w ↦ map_zero w) hζ_w
        dsimp only [E]; linarith
      dsimp only [datum]; linarith
    exact ⟨vQ, hvQ_mem, linearIndependent_gaussian_pair _ _ hdimQ q1 (fun h0 ↦ by
      rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨a, ha⟩
      exact zero_ne_one (congrArg Prod.snd ha)), hvQ_tr⟩
  have hmain := adelicLattice_covolume_from_localTrace_truncation E datum 1 G
    hmono rfl rank_gaussianUnstableRankTwo hU0_rk (by decide) hanchor
    (fun k hk ↦ by interval_cases k; norm_num [datum]) hstep
  have hlog4 : -Real.log 2 + Real.log 8 = Real.log 4 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      Real.log_pow]; ring
  have hrec_val : datum.recursiveLogCovBound rStep (Module.finrank ℚ K) 1 = Real.log 4 := by
    rw [FilteredGramTruncation.recursiveLogCovBound_eq_sum, Finset.sum_range_one,
      FilteredGramTruncation.stepLogBound, hfinK, show rStep 0 = 1 by
        dsimp only [rStep]; rw [hUeq, hU0_rk, hU1_rk]]
    dsimp only [datum]; norm_num; exact hlog4
  have hcoll_val : datum.collapsedLogCovBound (Module.finrank ℚ K) 1 = Real.log 4 := by
    rw [FilteredGramTruncation.collapsedLogCovBound, FilteredGramTruncation.totalTrace,
      Finset.sum_range_one, FilteredGramTruncation.goodRank, hfinK]
    dsimp only [datum]; norm_num; exact hlog4
  exact ⟨by rw [covolume_gaussianUnstableRankTwo], by norm_num [datum,
    FilteredGramTruncation.badDefect], hrec_val, hcoll_val,
    by rw [← show (fun k ↦ Module.finrank K (G (k + 1)) - Module.finrank K (G k)) = rStep from
      funext fun k ↦ by dsimp only [rStep]; rw [hUeq]]; exact hmain.1, hmain.2⟩

/-- **Ground Witness 3 (Closed `0`-Binder Non-Orthogonal Shear Lattice over `ℚ²`)**:
on `E = diagRankTwo ℚ 1 1` with sheared frame `(1, 0), (1, 1)` (unprojected trace `3`), filtered
Schur projection contracts `(1, 1)` to trace `1` and attains exact `Real.log E.covolume = 0`. -/
theorem gramCovolumeRecursion_shear_rat_tight :
    let E := diagRankTwo ℚ 1 1 (by norm_num) (by norm_num)
    let U : ℕ → Submodule ℚ (ℚ × ℚ) := fun k ↦
      if k = 0 then ⊥ else if k = 1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else ⊤
    let w₀ : ℚ × ℚ := (1, 0); let w₁ : ℚ × ℚ := (1, 1)
    let datum : FilteredGramTruncationDatum :=
      { D := 2, dBad := 0, trStep := fun _ ↦ 1, logCov0 := 0 }
    let rStep : ℕ → ℕ := fun k ↦ Module.finrank ℚ (U (k + 1)) - Module.finrank ℚ (U k)
    E.globalNormSq w₀ + E.globalNormSq w₁ = 3 ∧
      (E.subquotient (U 1) (U 2)).globalNormSq (((U 1).comap (U 2).subtype).mkQ ⟨w₁, trivial⟩) ≤ 1 ∧
      Real.log E.covolume = 0 ∧
      datum.recursiveLogCovBound rStep (Module.finrank ℚ ℚ) 2 = 0 ∧
      0 < Real.log (3 / 2) := by
  intro E U w₀ w₁ datum rStep
  have hUeq : U = ratTwoStepFilt := funext fun k ↦ by
    cases k with | zero => rfl | succ k => cases k <;> rfl
  have hmkQ_eq : ((U 1).comap (U 2).subtype).mkQ (⟨w₁, trivial⟩ : U 2) =
      ((U 1).comap (U 2).subtype).mkQ (⟨(0, 1), trivial⟩ : U 2) := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact ⟨1, by ext <;> norm_num [w₁]⟩
  obtain ⟨h0_rk, h1_rk, h2_rk⟩ := ratTwoStepFilt_finrank
  have hproj : (E.subquotient (U 1) (U 2)).globalNormSq
      (((U 1).comap (U 2).subtype).mkQ ⟨w₁, trivial⟩) ≤ 1 := by
    rw [hmkQ_eq]
    exact (E.globalNormSq_subquotient_le (U 1) (U 2) ⟨(0, 1), trivial⟩).trans
      (by rw [diagRankTwo_rat_globalNormSq]; norm_num)
  refine ⟨by rw [diagRankTwo_rat_globalNormSq, diagRankTwo_rat_globalNormSq]; norm_num [w₀, w₁],
    hproj, by rw [show E.covolume = 1 by
      rw [covolume_diagRankTwo, Module.finrank_self, NumberField.discr_rat]; norm_num,
      Real.log_one], ?_, Real.log_pos (by norm_num)⟩
  rw [FilteredGramTruncation.recursiveLogCovBound_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hr0 : rStep 0 = 1 := by dsimp only [rStep]; rw [hUeq]; exact by rw [h1_rk, h0_rk]
  have hr1 : rStep 1 = 1 := by dsimp only [rStep]; rw [hUeq]; exact by rw [h2_rk, h1_rk]
  simp [FilteredGramTruncation.stepLogBound, hr0, hr1, datum]

/-- **(Sharpness Counterexample 1 — Anchor Covolume Hypothesis Cannot Be Dropped)**:
for every real threshold `B`, there exists a rank-2 adelic Hermitian lattice over `ℚ` satisfying
every hypothesis of `adelicLattice_covolume_from_localTrace_truncation` (`D = 2`, `dBad = 1`,
`HasStepLocalTraceBounds` with `trStep 0 = 1`) except `hanchor`, whose log-covolume exceeds `B`. -/
theorem drop_anchor_covolume_sharpness_rat (B : ℝ) :
    ∃ (r₁ : ℝ) (hr₁ : 0 < r₁),
      let E := diagRankTwo ℚ r₁ 1 hr₁ (by norm_num)
      let U : ℕ → Submodule ℚ (ℚ × ℚ) := fun k ↦
        if k = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else ⊤
      let datum : FilteredGramTruncationDatum :=
        { D := 2, dBad := 1, trStep := fun _ ↦ 1, logCov0 := 0 }
      E.rank = datum.D ∧ Module.finrank ℚ (U 0) = datum.dBad ∧
        HasStepLocalTraceBounds E datum 1 U ∧ B < Real.log E.covolume := by
  refine ⟨Real.exp (B + 1), Real.exp_pos _, ?_⟩
  intro E U datum
  have hU0 : Module.finrank ℚ (U 0) = 1 := by
    rw [show U 0 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) from rfl,
      LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hU1 : Module.finrank ℚ (U 1) = 2 := by
    rw [show U 1 = ⊤ from rfl, finrank_top, Module.finrank_prod, Module.finrank_self]
  have hstep : HasStepLocalTraceBounds E datum 1 U := fun k hk _ ↦ by
    interval_cases k
    exact rat_step_frame E (by rw [E.rank_subquotient (show U 0 ≤ U 1 from le_top), hU1, hU0])
      (⟨(0, 1), trivial⟩ : U 1) ((mem_diagRankTwo_lattice _ _ _ _ _).mpr
        ⟨Submodule.zero_mem _, by simpa using algMap_mem_trivial_lattice ℚ 1⟩)
      (fun h0 ↦ by rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨a, ha⟩
                   exact zero_ne_one (congrArg Prod.snd ha))
      (by dsimp only [E, datum]; rw [diagRankTwo_rat_globalNormSq]; norm_num)
  exact ⟨rank_diagRankTwo _ _ _ _ _, hU0, hstep, by
    rw [show E.covolume = Real.exp (B + 1) by
      rw [covolume_diagRankTwo, Module.finrank_self, NumberField.discr_rat]; norm_num,
      Real.log_exp]; linarith⟩

/-- **(Sharpness Counterexample 2 — Strict Anisotropic AM-GM / Jensen Gap)**:
for `v = ![(1, 0), (0, 2)]` in `EuclideanSpace ℝ (Fin 2)`, the Gram determinant equals `4` while
`(gramTrace v / 2) ^ 2 = 25 / 4 > 4`, witnessing strictness of the trace collapse inequality. -/
theorem gramTrace_anisotropic_jensen_gap_sharpness :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]]
    gramTrace v = 5 ∧ (Matrix.gram ℝ v).det = 4 ∧
      (Matrix.gram ℝ v).det <
        (gramTrace v / (Fintype.card (Fin 2) : ℝ)) ^ Fintype.card (Fin 2) := by
  intro v
  have hv0 : ‖v 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]
  have hv1 : ‖v 1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
  have htr : gramTrace v = 5 := by rw [gramTrace, Fin.sum_univ_two, hv0, hv1]; norm_num
  have hdet : (Matrix.gram ℝ v).det = 4 := by
    have h01 : inner ℝ (v 0) (v 1) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [v, dotProduct, Fin.sum_univ_two]
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, hv0, hv1, h01]; norm_num
  exact ⟨htr, hdet, by rw [hdet, htr, Fintype.card_fin]; norm_num⟩
end GroundWitnessesAndSharpness
end PaperLib.AlgebraicGeometry.Hermitian
