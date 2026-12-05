module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.GaussReduction

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Period Transfer Matrices and Spectral Diagonalization

Develops eventually periodic sequence predicates, integer period transfer matrices, spectral
properties, and explicit diagonalization for positive regular continued fractions:

1. **Eventually periodic sequences and period transfer matrices**: `IsEventuallyPeriodicFrom`,
   `IsEventuallyPeriodic`, `periodBlockInt`, `periodMatrix a s m` (`det = (-1)^m`, `trace ≥ 1`,
   `HasRealIrrationalSpectrum`, `HasPosIrrationalEigenvalues` for even periods and squares), and
   dominant eigenvalue `periodEigenvalue M > 1`.
2. **Eigenvectors and matrix diagonalization**: shifted continuant helpers `cfDenSeqPred` and
   `cfNumSeqIntPred`, entry positivity `one_le_periodMatrix_entries`, Möbius fixed-point relation
   `tail_mobius_eq`, right and left eigenvectors (`periodMatrix_mulVec_tail`,
   `periodMatrix_mulVec_conj`, `vecMul_periodMatrix_left`), matrix splitting
   `continuantMatrix_periodic_split`, and explicit spectral diagonalization
   `periodMatrix_pow_eq_diagonal` and `periodMatrix_pow_eq_diagonal_of_even`.

## Main declarations

- `GenContFract.IsEventuallyPeriodicFrom`, `GenContFract.IsEventuallyPeriodic`,
  `GenContFract.periodBlockInt`, `GenContFract.periodMatrix`, `GenContFract.periodEigenvalue`
- `GenContFract.hasRealIrrationalSpectrum_periodMatrix`,
  `GenContFract.hasPosIrrationalEigenvalues_periodMatrix_of_even`,
  `GenContFract.hasPosIrrationalEigenvalues_periodMatrix_sq`, `GenContFract.one_lt_periodEigenvalue`
- `GenContFract.cfDenSeqPred`, `GenContFract.cfNumSeqIntPred`,
  `GenContFract.periodEigenBasis`, `GenContFract.periodEigenBasisInv`,
  `GenContFract.periodMatrix_pow_eq_diagonal`, `GenContFract.periodMatrix_pow_eq_diagonal_of_even`
-/

@[expose] public section

open Matrix

namespace GenContFract

private lemma map_intCast_simpStepMatrix (b : ℤ) :
    (simpStepMatrix b).map (Int.cast : ℤ → ℝ) = simpStepMatrix (b : ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma map_intCast_continuantMatrix (l : List ℤ) :
    (continuantMatrix l).map (Int.cast : ℤ → ℝ) =
      continuantMatrix (l.map (Int.cast : ℤ → ℝ)) := by
  induction l with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons a rest ih =>
    rw [List.map_cons, continuantMatrix_cons, continuantMatrix_cons,
      ← map_intCast_simpStepMatrix a, ← ih]
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Congruence of `infEvalInt a₀` under agreement on all positive indices `n ≥ 1`. -/
theorem infEvalInt_congr_pos (a₀ : ℤ) {a b : ℕ → ℕ}
    (h : ∀ n, 1 ≤ n → a n = b n) : infEvalInt a₀ a = infEvalInt a₀ b := by
  simp only [infEvalInt_def]; congr 1; ext n; rw [finEvalInt_def, finEvalInt_def]; congr 1
  exact List.map_congr_left fun i _ ↦ h (i + 1) (by omega)

/-! ### 1. Eventually Periodic Sequences and Period Transfer Matrices -/

section PeriodMatrix

/-- Predicate asserting that `a : ℕ → α` is eventually periodic from `s + 1` with `m ≥ 1`. -/
def IsEventuallyPeriodicFrom {α : Type*} (a : ℕ → α) (s m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ n, s + 1 ≤ n → a (n + m) = a n

theorem isEventuallyPeriodicFrom_def {α : Type*} (a : ℕ → α) (s m : ℕ) :
    IsEventuallyPeriodicFrom a s m ↔ 1 ≤ m ∧ ∀ n, s + 1 ≤ n → a (n + m) = a n := Iff.rfl

@[simp, grind =] theorem isEventuallyPeriodicFrom_iff {α : Type*} {a : ℕ → α} {s m : ℕ} :
    IsEventuallyPeriodicFrom a s m ↔ 1 ≤ m ∧ ∀ n, s + 1 ≤ n → a (n + m) = a n := Iff.rfl

/-- Predicate asserting that `a : ℕ → α` is eventually periodic from some index and period. -/
def IsEventuallyPeriodic {α : Type*} (a : ℕ → α) : Prop := ∃ s m, IsEventuallyPeriodicFrom a s m

theorem isEventuallyPeriodic_def {α : Type*} (a : ℕ → α) :
    IsEventuallyPeriodic a ↔ ∃ s m, IsEventuallyPeriodicFrom a s m := Iff.rfl

@[simp, grind =] theorem isEventuallyPeriodic_iff {α : Type*} {a : ℕ → α} :
    IsEventuallyPeriodic a ↔ ∃ s m, IsEventuallyPeriodicFrom a s m := Iff.rfl

theorem IsEventuallyPeriodicFrom.pos {α : Type*} {a : ℕ → α} {s m : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) : 1 ≤ m := h.1

theorem IsEventuallyPeriodicFrom.isEventuallyPeriodic {α : Type*} {a : ℕ → α} {s m : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) : IsEventuallyPeriodic a := ⟨s, m, h⟩

theorem IsEventuallyPeriodicFrom.add_mul {α : Type*} {a : ℕ → α} {s m : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) (k : ℕ) : ∀ n, s + 1 ≤ n → a (n + k * m) = a n := by
  induction k with
  | zero => intro n _; simp
  | succ k ih => intro n hn; rw [Nat.add_mul, one_mul, ← Nat.add_assoc, h.2 _ (by omega), ih n hn]

theorem IsEventuallyPeriodicFrom.period_add {α : Type*} {a : ℕ → α} {s m : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    a (s + k * m + r) = a (s + r) := by
  rw [show s + k * m + r = (s + r) + k * m by omega]; exact h.add_mul k (s + r) (by omega)

theorem IsEventuallyPeriodicFrom.mul_period {α : Type*} {a : ℕ → α} {s m q : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) (hq : 1 ≤ q) :
    IsEventuallyPeriodicFrom a s (q * m) := ⟨Nat.mul_pos hq h.1, fun n hn ↦ h.add_mul q n hn⟩

theorem IsEventuallyPeriodicFrom.two_mul {α : Type*} {a : ℕ → α} {s m : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) : IsEventuallyPeriodicFrom a s (2 * m) :=
  h.mul_period (by omega)

theorem IsEventuallyPeriodicFrom.shift {α : Type*} {a : ℕ → α} {s s' m : ℕ}
    (h : IsEventuallyPeriodicFrom a s m) (hs : s ≤ s') : IsEventuallyPeriodicFrom a s' m :=
  ⟨h.1, fun n hn ↦ h.2 n (by omega)⟩

/-- The integer period block `[a (s + 1), …, a (s + m)]` of length `m` starting at `s + 1`. -/
def periodBlockInt (a : ℕ → ℕ) (s m : ℕ) : List ℤ :=
  (List.range m).map fun i ↦ (a (s + 1 + i) : ℤ)

theorem periodBlockInt_def (a : ℕ → ℕ) (s m : ℕ) :
    periodBlockInt a s m = (List.range m).map fun i ↦ (a (s + 1 + i) : ℤ) := rfl

@[simp, grind =] theorem periodBlockInt_length (a : ℕ → ℕ) (s m : ℕ) :
    (periodBlockInt a s m).length = m := by simp [periodBlockInt_def]

@[simp, grind =] theorem periodBlockInt_zero (a : ℕ → ℕ) (s : ℕ) :
    periodBlockInt a s 0 = [] := by simp [periodBlockInt_def]

theorem periodBlockInt_succ (a : ℕ → ℕ) (s m : ℕ) :
    periodBlockInt a s (m + 1) = periodBlockInt a s m ++ [(a (s + 1 + m) : ℤ)] := by
  simp [periodBlockInt_def, List.range_succ]

theorem isPosNonemptyList_periodBlockInt {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : IsPosNonemptyList (periodBlockInt a s m) := by
  rw [isPosNonemptyList_def, ← List.length_pos_iff, periodBlockInt_length]
  refine ⟨hm, fun x hx ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact_mod_cast ha (s + 1 + i) (by omega)

theorem periodBlockInt_mul_period {a : ℕ → ℕ} {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom a s m) (q : ℕ) :
    periodBlockInt a s (q * m) = (List.replicate q (periodBlockInt a s m)).flatten := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, List.replicate_succ', List.flatten_append, List.flatten_singleton, ← ih]
    simp only [periodBlockInt_def, List.range_add, List.map_append]; congr 1; rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply]; congr 1
    rw [show s + 1 + (q * m + i) = (s + 1 + i) + q * m by omega]
    exact hper.add_mul q (s + 1 + i) (by omega)

/-- The `2 × 2` integer period transfer matrix `continuantMatrix (periodBlockInt a s m)`. -/
def periodMatrix (a : ℕ → ℕ) (s m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  continuantMatrix (periodBlockInt a s m)

theorem periodMatrix_def (a : ℕ → ℕ) (s m : ℕ) :
    periodMatrix a s m = continuantMatrix (periodBlockInt a s m) := rfl

@[simp, grind =] theorem periodMatrix_zero (a : ℕ → ℕ) (s : ℕ) : periodMatrix a s 0 = 1 := by
  simp [periodMatrix_def]

theorem periodMatrix_succ (a : ℕ → ℕ) (s m : ℕ) :
    periodMatrix a s (m + 1) = periodMatrix a s m * simpStepMatrix (a (s + 1 + m) : ℤ) := by
  rw [periodMatrix_def, periodBlockInt_succ, continuantMatrix_append, continuantMatrix_singleton,
    ← periodMatrix_def]

@[simp] theorem det_periodMatrix (a : ℕ → ℕ) (s m : ℕ) :
    (periodMatrix a s m).det = (-1 : ℤ) ^ m := by
  rw [periodMatrix_def, det_continuantMatrix, periodBlockInt_length]

theorem periodMatrix_mul_period {a : ℕ → ℕ} {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom a s m) (q : ℕ) :
    periodMatrix a s (q * m) = periodMatrix a s m ^ q := by
  rw [periodMatrix_def, periodBlockInt_mul_period hper q]
  induction q with
  | zero => simp [periodMatrix_def]
  | succ q ih =>
    rw [List.replicate_succ, List.flatten_cons, continuantMatrix_append, ih, ← periodMatrix_def,
      pow_succ']

theorem periodMatrix_two_mul {a : ℕ → ℕ} {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom a s m) :
    periodMatrix a s (2 * m) = periodMatrix a s m ^ 2 := periodMatrix_mul_period hper 2

/-- `periodMatrix a s m` is `GL(2, ℤ)`-conjugate to `cfMatrixProd (periodBlockInt a s m)`. -/
theorem isGL2ZConjugate_periodMatrix_cfMatrixProd (a : ℕ → ℕ) (s m : ℕ) :
    IsGL2ZConjugate (periodMatrix a s m) (cfMatrixProd (periodBlockInt a s m)) := by
  let S : GL (Fin 2) ℤ :=
    { val := swapMatrix, inv := swapMatrix,
      val_inv := swapMatrix_mul_swapMatrix, inv_val := swapMatrix_mul_swapMatrix }
  refine ⟨S, ?_⟩
  change (swapMatrix : Matrix (Fin 2) (Fin 2) ℤ) * periodMatrix a s m =
    cfMatrixProd (periodBlockInt a s m) * swapMatrix
  rw [periodMatrix_def, cfMatrixProd_eq_conj_continuantMatrix, Matrix.mul_assoc,
    swapMatrix_mul_swapMatrix, Matrix.mul_one]

/-- Every positive period transfer matrix has real irrational spectrum. -/
theorem hasRealIrrationalSpectrum_periodMatrix {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : HasRealIrrationalSpectrum (periodMatrix a s m) := by
  have hconj := isGL2ZConjugate_periodMatrix_cfMatrixProd a s m
  have hred : IsReducedMatrix (cfMatrixProd (periodBlockInt a s m)) :=
    (isReducedMatrix_def _).mpr
      ⟨periodBlockInt a s m, isPosNonemptyList_periodBlockInt ha s hm, rfl⟩
  obtain ⟨hdet, hdisc, hnsq⟩ := (hasRealIrrationalSpectrum_def _).mp hred.hasRealIrrationalSpectrum
  rw [hasRealIrrationalSpectrum_def, hconj.det_eq, hconj.charDisc_eq]
  exact ⟨hdet, hdisc, hnsq⟩

/-- Every positive period transfer matrix has trace at least `1`. -/
theorem one_le_trace_periodMatrix {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (periodMatrix a s m).trace := by
  have hred : IsReducedMatrix (cfMatrixProd (periodBlockInt a s m)) :=
    (isReducedMatrix_def _).mpr
      ⟨periodBlockInt a s m, isPosNonemptyList_periodBlockInt ha s hm, rfl⟩
  rw [(isGL2ZConjugate_periodMatrix_cfMatrixProd a s m).trace_eq]; exact hred.trace_pos

/-- Every positive period transfer matrix of even period length `m ≥ 1` has trace at least `3`. -/
theorem three_le_trace_periodMatrix_of_even {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (heven : Even m) : 3 ≤ (periodMatrix a s m).trace := by
  have hspec := hasRealIrrationalSpectrum_periodMatrix ha s hm
  have hdisc := ((hasRealIrrationalSpectrum_def _).mp hspec).2.1
  have htr := one_le_trace_periodMatrix ha s hm
  rw [charDisc_def, det_periodMatrix, heven.neg_one_pow] at hdisc; nlinarith

/-- Every positive period transfer matrix of even period length has positive irrational eigenvalues.
-/
theorem hasPosIrrationalEigenvalues_periodMatrix_of_even {a : ℕ → ℕ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n) (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    HasPosIrrationalEigenvalues (periodMatrix a s m) := by
  rw [hasPosIrrationalEigenvalues_def]
  refine ⟨hasRealIrrationalSpectrum_periodMatrix ha s hm,
    by linarith [one_le_trace_periodMatrix ha s hm], ?_⟩
  rw [det_periodMatrix, heven.neg_one_pow]

/-- The square of any positive period transfer matrix has positive irrational eigenvalues. -/
theorem hasPosIrrationalEigenvalues_periodMatrix_sq {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : HasPosIrrationalEigenvalues (periodMatrix a s m ^ 2) :=
  (hasRealIrrationalSpectrum_periodMatrix ha s hm).hasPosIrrationalEigenvalues_sq

/-- Dominant real eigenvalue `η = (tr(M) + √Δ(M)) / 2` of an integer `2 × 2` matrix `M`. -/
noncomputable def periodEigenvalue (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  ((M.trace : ℝ) + √(charDisc M : ℝ)) / 2

theorem periodEigenvalue_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    periodEigenvalue M = ((M.trace : ℝ) + √(charDisc M : ℝ)) / 2 := rfl

/-- Characteristic quadratic equation `η^2 - tr(M) η + det(M) = 0` for `periodEigenvalue M`. -/
theorem periodEigenvalue_char_eq {M : Matrix (Fin 2) (Fin 2) ℤ} (hdisc : 0 ≤ charDisc M) :
    periodEigenvalue M ^ 2 - (M.trace : ℝ) * periodEigenvalue M + (M.det : ℝ) = 0 := by
  rw [periodEigenvalue_def]
  have hsq : √(charDisc M : ℝ) ^ 2 = (M.trace : ℝ) ^ 2 - 4 * (M.det : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast hdisc), charDisc_def]; push_cast; ring
  linear_combination hsq / 4

/-- Secondary eigenvalue identity `det(M) * η⁻¹ = tr(M) - η`. -/
theorem det_mul_inv_periodEigenvalue {M : Matrix (Fin 2) (Fin 2) ℤ} (hdisc : 0 ≤ charDisc M)
    (hne : periodEigenvalue M ≠ 0) :
    (M.det : ℝ) * (periodEigenvalue M)⁻¹ = (M.trace : ℝ) - periodEigenvalue M := by
  have hchar := periodEigenvalue_char_eq hdisc; field_simp [hne]; linear_combination hchar

/-- Squaring a matrix with real irrational spectrum and positive trace squares `periodEigenvalue`.
-/
@[simp] theorem periodEigenvalue_sq {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hspec : HasRealIrrationalSpectrum M) (htr : 0 < M.trace) :
    periodEigenvalue (M ^ 2) = periodEigenvalue M ^ 2 := by
  have htr_sq : (M ^ 2).trace = M.trace ^ 2 - 2 * M.det := by
    rw [sq, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdisc_sq : charDisc (M ^ 2) = M.trace ^ 2 * charDisc M := by
    rw [charDisc_def, htr_sq, Matrix.det_pow, charDisc_def]; ring
  have htr_sqR : ((M ^ 2).trace : ℝ) = (M.trace : ℝ) ^ 2 - 2 * (M.det : ℝ) := by
    exact_mod_cast htr_sq
  have hdisc_sqR : (charDisc (M ^ 2) : ℝ) = (M.trace : ℝ) ^ 2 * (charDisc M : ℝ) := by
    exact_mod_cast hdisc_sq
  rw [periodEigenvalue_def, periodEigenvalue_def, htr_sqR, hdisc_sqR]
  have hsqrt : √((M.trace : ℝ) ^ 2 * (charDisc M : ℝ)) = (M.trace : ℝ) * √(charDisc M : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by exact_mod_cast htr.le)]
  have hdisc_nn : 0 ≤ charDisc M := ((hasRealIrrationalSpectrum_def M).mp hspec).2.1.le
  have hsq : √(charDisc M : ℝ) ^ 2 = (M.trace : ℝ) ^ 2 - 4 * (M.det : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast hdisc_nn), charDisc_def]; push_cast; ring
  rw [hsqrt]; linear_combination -hsq / 4

/-- Strict growth bound `1 < periodEigenvalue (periodMatrix a s m)` for `m ≥ 1`. -/
theorem one_lt_periodEigenvalue {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) : 1 < periodEigenvalue (periodMatrix a s m) := by
  have hspec := hasRealIrrationalSpectrum_periodMatrix ha s hm
  obtain ⟨hdet_u, hdisc_pos, _⟩ := (hasRealIrrationalSpectrum_def _).mp hspec
  have htr := one_le_trace_periodMatrix ha s hm
  rw [periodEigenvalue_def]
  rcases Int.isUnit_iff.mp hdet_u with hdet | hdet
  · have htr3Z : (3 : ℤ) ≤ (periodMatrix a s m).trace := by
      have hd := hdisc_pos; rw [charDisc_def, hdet] at hd; nlinarith
    have htr3 : (3 : ℝ) ≤ (periodMatrix a s m).trace := by exact_mod_cast htr3Z
    have hsqrt1 : 1 ≤ √(charDisc (periodMatrix a s m) : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast hdisc_pos : (1 : ℝ) ≤ _)
    linarith
  · have hdisc5 : (5 : ℝ) ≤ charDisc (periodMatrix a s m) := by
      rw [charDisc_def, hdet]; have : 1 ≤ (periodMatrix a s m).trace ^ 2 := by nlinarith
      exact_mod_cast (by omega : 5 ≤ (periodMatrix a s m).trace ^ 2 - 4 * (-1 : ℤ))
    have hsqrt2 : 2 < √(charDisc (periodMatrix a s m) : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have htrR : (1 : ℝ) ≤ (periodMatrix a s m).trace := by exact_mod_cast htr
    linarith

end PeriodMatrix

/-! ### 2. Eigenvectors and Spectral Diagonalization -/

section SpectralDiagonalization

/-- Shifted continuant denominator `q_{n-1}(a) ∈ ℕ`, with `q_{-1}(a) = 0` at `n = 0`. -/
def cfDenSeqPred (a : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => cfDenSeq a n

theorem cfDenSeqPred_def (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeqPred a n = match n with | 0 => 0 | k + 1 => cfDenSeq a k := by cases n <;> rfl

@[simp, grind =] theorem cfDenSeqPred_zero (a : ℕ → ℕ) : cfDenSeqPred a 0 = 0 := rfl

@[simp, grind =] theorem cfDenSeqPred_succ (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeqPred a (n + 1) = cfDenSeq a n := rfl

/-- Shifted integer-headed continuant numerator `p_{n-1}(a₀, a) ∈ ℤ`, with `p_{-1}(a₀, a) = 1`.
-/
def cfNumSeqIntPred (a₀ : ℤ) (a : ℕ → ℕ) : ℕ → ℤ | 0 => 1 | n + 1 => cfNumSeqInt a₀ a n

theorem cfNumSeqIntPred_def (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqIntPred a₀ a n = match n with | 0 => 1 | k + 1 => cfNumSeqInt a₀ a k := by
  cases n <;> rfl

@[simp, grind =] theorem cfNumSeqIntPred_zero (a₀ : ℤ) (a : ℕ → ℕ) :
    cfNumSeqIntPred a₀ a 0 = 1 := rfl

@[simp, grind =] theorem cfNumSeqIntPred_succ (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfNumSeqIntPred a₀ a (n + 1) = cfNumSeqInt a₀ a n := rfl

/-- Entries of the shifted continuant matrix `continuantMatrix [b 1, …, b n]` over `ℝ`. -/
theorem continuantMatrix_shift_entries (b : ℕ → ℕ) (n : ℕ) :
    (continuantMatrix ((List.range n).map fun i ↦ (b (i + 1) : ℝ))) 0 0 = (cfDenSeq b n : ℝ) ∧
    (continuantMatrix ((List.range n).map fun i ↦ (b (i + 1) : ℝ))) 0 1 =
      (cfDenSeqPred b n : ℝ) ∧
    (continuantMatrix ((List.range n).map fun i ↦ (b (i + 1) : ℝ))) 1 0 =
      (cfNumSeqInt 0 b n : ℝ) ∧
    (continuantMatrix ((List.range n).map fun i ↦ (b (i + 1) : ℝ))) 1 1 =
      (cfNumSeqIntPred 0 b n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, continuantMatrix_append,
      continuantMatrix_singleton]
    rcases ih with ⟨h00, h01, h10, h11⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
      simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one, mul_one, mul_zero,
      add_zero, h00, h01, h10, h11]
    refine ⟨?_, rfl, ?_, rfl⟩ <;> cases n <;> simp [mul_comm]

private lemma periodMatrix_eq_continuant_shift (a : ℕ → ℕ) (s m : ℕ) :
    (periodMatrix a s m).map (Int.cast : ℤ → ℝ) =
      continuantMatrix ((List.range m).map fun i ↦ (a (s + 1 + i) : ℝ)) := by
  rw [periodMatrix_def, map_intCast_continuantMatrix, periodBlockInt_def, List.map_map]; rfl

/-- Entry positivity and diagonal dominance `M 1 1 < M 0 0` for positive period matrices. -/
theorem one_le_periodMatrix_entries {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ periodMatrix a s m 0 0 ∧ 1 ≤ periodMatrix a s m 0 1 ∧
      1 ≤ periodMatrix a s m 1 0 ∧ 0 ≤ periodMatrix a s m 1 1 ∧
      periodMatrix a s m 1 1 < periodMatrix a s m 0 0 := by
  set b : ℕ → ℕ := fun i ↦ a (s + i)
  have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ ha (s + i) (by omega)
  have hent := continuantMatrix_shift_entries b m
  have hM : continuantMatrix ((List.range m).map fun i ↦ (b (i + 1) : ℝ)) =
      (periodMatrix a s m).map (Int.cast : ℤ → ℝ) := by
    rw [periodMatrix_eq_continuant_shift]; congr 1
    refine List.map_congr_left fun i _ ↦ ?_; dsimp only [b]; rw [Nat.add_assoc, Nat.add_comm 1 i]
  rw [hM] at hent
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hq1 : 1 ≤ cfDenSeq b (k + 1) := one_le_cfDenSeq (n := k + 1) fun j hj _ ↦ hb j hj
  have hq0 : 1 ≤ cfDenSeq b k := one_le_cfDenSeq (n := k) fun j hj _ ↦ hb j hj
  have hp_bd : ∀ n, 1 ≤ n →
      1 ≤ cfNumSeqInt 0 b n ∧ cfNumSeqInt 0 b n ≤ (cfDenSeq b n : ℤ) := by
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n'
      · omega
      · exact ⟨by simp, by
          simp only [cfNumSeqInt_one, zero_mul, zero_add, cfDenSeq_one]
          exact_mod_cast hb 1 le_rfl⟩
      · obtain ⟨h1p, h1l⟩ := ih (n' + 1) (by omega) (by omega)
        have h0p : 0 ≤ cfNumSeqInt 0 b n' := by
          rcases n' with _ | n''
          · simp
          · exact le_trans zero_le_one (ih (n'' + 1) (by omega) (by omega)).1
        have h0l : cfNumSeqInt 0 b n' ≤ (cfDenSeq b n' : ℤ) := by
          rcases n' with _ | n''
          · simp
          · exact (ih (n'' + 1) (by omega) (by omega)).2
        have hb2 : (1 : ℤ) ≤ b (n' + 2) := by exact_mod_cast hb (n' + 2) (by omega)
        rw [cfNumSeqInt_add_two, cfDenSeq_add_two]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have hp_lt_q : cfNumSeqInt 0 b k < (cfDenSeq b (k + 1) : ℤ) := by
    cases k with
    | zero =>
      simp only [cfNumSeqInt_zero]
      exact_mod_cast (one_le_cfDenSeq (n := 1) fun j hj _ ↦ hb j hj)
    | succ k' =>
      have hle := (hp_bd (k' + 1) (by omega)).2
      have hq_pos : 0 < cfDenSeq b (k' + 1) := one_le_cfDenSeq (n := k' + 1) fun j hj _ ↦ hb j hj
      have hqp_pos : 0 < cfDenSeq b k' := one_le_cfDenSeq (n := k') fun j hj _ ↦ hb j hj
      have hb2 : 1 ≤ b (k' + 2) := hb (k' + 2) (by omega)
      have hlt : cfDenSeq b (k' + 1) < cfDenSeq b (k' + 2) := by rw [cfDenSeq_add_two]; nlinarith
      have hltZ : (cfDenSeq b (k' + 1) : ℤ) < (cfDenSeq b (k' + 2) : ℤ) := by exact_mod_cast hlt
      exact lt_of_le_of_lt hle (by simpa [Nat.add_assoc] using hltZ)
  have hp1 := (hp_bd (k + 1) (by omega)).1
  have hp0 : 0 ≤ cfNumSeqInt 0 b k := by
    cases k with
    | zero => simp
    | succ k' => exact le_trans zero_le_one (hp_bd (k' + 1) (by omega)).1
  rcases hent with ⟨h00, h01, h10, h11⟩
  simp only [Matrix.map_apply, cfDenSeqPred_succ, cfNumSeqIntPred_succ] at h00 h01 h10 h11
  have h00_lt : ((periodMatrix a s (k + 1) 1 1 : ℤ) : ℝ) <
      ((periodMatrix a s (k + 1) 0 0 : ℤ) : ℝ) := by
    rw [h11, h00]; exact_mod_cast hp_lt_q
  exact ⟨by exact_mod_cast h00 ▸ (by exact_mod_cast hq1 : (1 : ℝ) ≤ cfDenSeq b (k + 1)),
    by exact_mod_cast h01 ▸ (by exact_mod_cast hq0 : (1 : ℝ) ≤ cfDenSeq b k),
    by exact_mod_cast h10 ▸ (by exact_mod_cast hp1 : (1 : ℝ) ≤ cfNumSeqInt 0 b (k + 1)),
    by exact_mod_cast h11 ▸ (by exact_mod_cast hp0 : (0 : ℝ) ≤ cfNumSeqInt 0 b k),
    by exact_mod_cast h00_lt⟩

/-- Entries of `simpStepMatrix a₀ * continuantMatrix [a 1, …, a n]` over `ℝ`. -/
theorem simpStepMatrix_mul_continuantMatrix_prefix (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (simpStepMatrix (a₀ : ℝ) *
      continuantMatrix ((List.range n).map fun i ↦ (a (i + 1) : ℝ))) 0 0 =
      (cfNumSeqInt a₀ a n : ℝ) ∧
    (simpStepMatrix (a₀ : ℝ) *
      continuantMatrix ((List.range n).map fun i ↦ (a (i + 1) : ℝ))) 0 1 =
      (cfNumSeqIntPred a₀ a n : ℝ) ∧
    (simpStepMatrix (a₀ : ℝ) *
      continuantMatrix ((List.range n).map fun i ↦ (a (i + 1) : ℝ))) 1 0 =
      (cfDenSeq a n : ℝ) ∧
    (simpStepMatrix (a₀ : ℝ) *
      continuantMatrix ((List.range n).map fun i ↦ (a (i + 1) : ℝ))) 1 1 =
      (cfDenSeqPred a n : ℝ) := by
  obtain ⟨h00, h01, h10, h11⟩ := continuantMatrix_shift_entries a n
  have hnum : ∀ k : ℕ, (cfNumSeqInt a₀ a k : ℝ) = (a₀ : ℝ) * (cfDenSeq a k : ℝ) +
      (cfNumSeqInt 0 a k : ℝ) := fun k ↦ by
    simp only [cfNumSeqInt_def, zero_mul, zero_add]; push_cast; ring
  have hnum_pred : (cfNumSeqIntPred a₀ a n : ℝ) = (a₀ : ℝ) * (cfDenSeqPred a n : ℝ) +
      (cfNumSeqIntPred 0 a n : ℝ) := by cases n with | zero => simp | succ k => simpa using hnum k
  simp only [Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero, simpStepMatrix_zero_one,
    simpStepMatrix_one_zero, simpStepMatrix_one_one, one_mul, zero_mul, add_zero,
    h00, h01, h10, h11]
  exact ⟨(hnum n).symm, hnum_pred.symm, trivial, trivial⟩

/-- Möbius fixed-point relation and eigenvalue equation `M 0 0 + M 0 1 * t_s = η` for the
periodic tail `t_s = infEvalInt 0 (fun i ↦ a (s + i))`. -/
theorem tail_mobius_eq {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    let M := periodMatrix a s m; let t := infEvalInt 0 (fun i ↦ a (s + i))
    t = ((M 1 0 : ℝ) + (M 1 1 : ℝ) * t) / ((M 0 0 : ℝ) + (M 0 1 : ℝ) * t) ∧
      (M 0 0 : ℝ) + (M 0 1 : ℝ) * t = periodEigenvalue M := by
  dsimp only; set M := periodMatrix a s m; set b : ℕ → ℕ := fun i ↦ a (s + i)
  set t := infEvalInt 0 b
  have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ ha (s + i) (by omega)
  have ht_pos : 0 < t := infEvalInt_zero_pos hb
  have hshift_eq : infEvalInt 0 (fun i ↦ b (m + i)) = t :=
    infEvalInt_congr_pos 0 fun i hi ↦ by
      simpa [b, show s + (m + i) = s + i + m by omega] using hper.2 (s + i) (by omega)
  have hmob := infEvalInt_eq_mobius_tail 0 hb hper.1; rw [hshift_eq] at hmob
  have hent := continuantMatrix_shift_entries b m
  have hM : continuantMatrix ((List.range m).map fun i ↦ (b (i + 1) : ℝ)) =
      M.map (Int.cast : ℤ → ℝ) := by
    rw [periodMatrix_eq_continuant_shift]; congr 1
    refine List.map_congr_left fun i _ ↦ ?_; dsimp only [b]; rw [Nat.add_assoc, Nat.add_comm 1 i]
  rw [hM] at hent; obtain ⟨h00e, h01e, h10e, h11e⟩ := hent
  have h01e' : (M.map (Int.cast : ℤ → ℝ)) 0 1 = (cfDenSeq b (m - 1) : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hper.1
    rw [hk, Nat.add_sub_cancel]; rw [hk] at h01e; exact h01e
  have h11e' : (M.map (Int.cast : ℤ → ℝ)) 1 1 = (cfNumSeqInt 0 b (m - 1) : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hper.1
    rw [hk, Nat.add_sub_cancel]; rw [hk] at h11e; exact h11e
  simp only [Matrix.map_apply] at h00e h01e' h10e h11e'
  have hmob' : t = ((M 1 0 : ℝ) + (M 1 1 : ℝ) * t) / ((M 0 0 : ℝ) + (M 0 1 : ℝ) * t) := by
    rw [h00e, h01e', h10e, h11e', mul_comm ((cfNumSeqInt 0 b (m - 1) : ℝ)) t,
      mul_comm ((cfDenSeq b (m - 1) : ℝ)) t]
    exact hmob
  refine ⟨hmob', ?_⟩
  obtain ⟨h00, h01, _, _, h11_lt_00⟩ := one_le_periodMatrix_entries ha s hper.1
  have h01_pos : (0 : ℝ) < M 0 1 := by exact_mod_cast h01
  set η₀ : ℝ := (M 0 0 : ℝ) + (M 0 1 : ℝ) * t
  have hη₀_pos : 0 < η₀ := by
    have h00_pos : (0 : ℝ) < M 0 0 := by exact_mod_cast h00
    dsimp only [η₀]; positivity
  have hrow1 : (M 1 0 : ℝ) + (M 1 1 : ℝ) * t = η₀ * t := by
    have hmul := congrArg (· * η₀) hmob'
    rw [div_mul_cancel₀ _ hη₀_pos.ne', mul_comm] at hmul; exact hmul.symm
  have hdet : (M.det : ℝ) = (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have htr : (M.trace : ℝ) = (M 0 0 : ℝ) + (M 1 1 : ℝ) := by
    rw [Matrix.trace_fin_two]; push_cast; ring
  have hquad : (2 * η₀ - (M.trace : ℝ)) ^ 2 = (charDisc M : ℝ) := by
    have hdisc_real : (charDisc M : ℝ) = (M.trace : ℝ) ^ 2 - 4 * (M.det : ℝ) := by
      rw [charDisc_def]; push_cast; ring
    have hη₀_eq : η₀ = (M 0 0 : ℝ) + (M 0 1 : ℝ) * t := rfl
    have hrow1' : (M 1 0 : ℝ) + (M 1 1 : ℝ) * t = ((M 0 0 : ℝ) + (M 0 1 : ℝ) * t) * t := hrow1
    have h01_mul : (M 0 1 : ℝ) * ((2 * η₀ - (M.trace : ℝ)) ^ 2 - (charDisc M : ℝ)) = 0 := by
      rw [hdisc_real, hdet, htr, hη₀_eq]; linear_combination -4 * (M 0 1 : ℝ) ^ 2 * hrow1'
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp h01_mul).resolve_left h01_pos.ne')
  have hdiff_pos : 0 < 2 * η₀ - (M.trace : ℝ) := by
    have hltR : (M 1 1 : ℝ) < (M 0 0 : ℝ) := by exact_mod_cast h11_lt_00
    rw [htr]; nlinarith
  rw [periodEigenvalue_def, ← hquad, Real.sqrt_sq hdiff_pos.le]; ring

/-- Trace and determinant relations between `periodMatrix a s m`, `η`, and `(-1)^m * η⁻¹`. -/
theorem periodMatrix_eigen_relations {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    let M := periodMatrix a s m; let η := periodEigenvalue M; let η₂ : ℝ := (-1 : ℝ) ^ m * η⁻¹
    η₂ = (M.trace : ℝ) - η ∧ (M 0 0 : ℝ) + (M 1 1 : ℝ) = η + η₂ ∧
      (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = η * η₂ := by
  dsimp only; set M := periodMatrix a s m; set η := periodEigenvalue M
  set η₂ : ℝ := (-1 : ℝ) ^ m * η⁻¹
  have hspec := hasRealIrrationalSpectrum_periodMatrix ha s hm
  have hdisc_nn : 0 ≤ charDisc M := ((hasRealIrrationalSpectrum_def _).mp hspec).2.1.le
  have hη_pos : 0 < η := zero_lt_one.trans (one_lt_periodEigenvalue ha s hm)
  have hdet_eq : (M.det : ℝ) = (-1 : ℝ) ^ m := by rw [det_periodMatrix]; push_cast; rfl
  have hη₂_tr : η₂ = (M.trace : ℝ) - η := by
    dsimp [η₂]; rw [← hdet_eq]; exact det_mul_inv_periodEigenvalue hdisc_nn hη_pos.ne'
  have htr_mat : (M 0 0 : ℝ) + (M 1 1 : ℝ) = η + η₂ := by
    have ht : (M.trace : ℝ) = (M 0 0 : ℝ) + (M 1 1 : ℝ) := by
      rw [Matrix.trace_fin_two]; push_cast; ring
    linarith
  have hdet_mat : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = η * η₂ := by
    have hd : (M.det : ℝ) = (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) := by
      rw [Matrix.det_fin_two]; push_cast; ring
    rw [← hd, hdet_eq]; dsimp [η₂]; field_simp [hη_pos.ne']
  exact ⟨hη₂_tr, htr_mat, hdet_mat⟩

/-- Formula `periodEigenvalue M = M 0 0 + M 0 1 * infEvalInt 0 (fun i ↦ a (s + i))`. -/
theorem periodEigenvalue_eq_add_mul_tail {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    periodEigenvalue (periodMatrix a s m) =
      (periodMatrix a s m 0 0 : ℝ) +
        (periodMatrix a s m 0 1 : ℝ) * infEvalInt 0 (fun i ↦ a (s + i)) :=
  (tail_mobius_eq ha hper).2.symm

/-- Right eigenvector identity `M *ᵥ ![1, t_s] = η • ![1, t_s]` for the period transfer matrix. -/
theorem periodMatrix_mulVec_tail {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    let M := periodMatrix a s m; let t := infEvalInt 0 (fun i ↦ a (s + i))
    M.map (Int.cast : ℤ → ℝ) *ᵥ ![1, t] = periodEigenvalue M • ![1, t] := by
  dsimp only; obtain ⟨hmob, hη⟩ := tail_mobius_eq ha hper
  set M := periodMatrix a s m; set t := infEvalInt 0 (fun i ↦ a (s + i))
  have hη_pos : 0 < periodEigenvalue M := zero_lt_one.trans (one_lt_periodEigenvalue ha s hper.1)
  have hrow1 : (M 1 0 : ℝ) + (M 1 1 : ℝ) * t = periodEigenvalue M * t := by
    have hmul := congrArg (· * periodEigenvalue M) hmob
    rw [← hη, div_mul_cancel₀ _ (hη ▸ hη_pos).ne', mul_comm] at hmul
    rw [← hη]; exact hmul.symm
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hη]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow1]

/-- Strict negativity of the conjugate eigenvector slope `y = (((-1)^m * η⁻¹) - M 0 0) / M 0 1`. -/
theorem periodMatrix_conjSlope_neg {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    let M := periodMatrix a s m; let η := periodEigenvalue M
    (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ) < 0 := by
  dsimp only; obtain ⟨h00, h01, _, _, _⟩ := one_le_periodMatrix_entries ha s hper.1
  have hη1 := one_lt_periodEigenvalue ha s hper.1
  have habs : |(-1 : ℝ) ^ m * (periodEigenvalue (periodMatrix a s m))⁻¹| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.mpr (zero_lt_one.trans hη1))]
    exact inv_lt_one_of_one_lt₀ hη1
  have hinv_lt : (-1 : ℝ) ^ m * (periodEigenvalue (periodMatrix a s m))⁻¹ < 1 := (abs_lt.mp habs).2
  have h00R : (1 : ℝ) ≤ periodMatrix a s m 0 0 := by exact_mod_cast h00
  have h01R : (0 : ℝ) < periodMatrix a s m 0 1 := by exact_mod_cast h01
  exact div_neg_of_neg_of_pos (by linarith) h01R

/-- Right eigenvector identity `M *ᵥ ![1, y] = ((-1)^m * η⁻¹) • ![1, y]` for the conjugate
eigenvalue. -/
theorem periodMatrix_mulVec_conj {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    let M := periodMatrix a s m; let η := periodEigenvalue M
    let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
    M.map (Int.cast : ℤ → ℝ) *ᵥ ![1, y] = ((-1 : ℝ) ^ m * η⁻¹) • ![1, y] := by
  dsimp only
  set M := periodMatrix a s m; set η := periodEigenvalue M; set η₂ : ℝ := (-1 : ℝ) ^ m * η⁻¹
  set y : ℝ := (η₂ - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
  obtain ⟨_, htr_mat, hdet_mat⟩ := periodMatrix_eigen_relations ha s hper.1
  have htr_mat' : (M 0 0 : ℝ) + (M 1 1 : ℝ) = η + η₂ := htr_mat
  have hdet_mat' : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = η * η₂ := hdet_mat
  obtain ⟨_, h01, _, _, _⟩ := one_le_periodMatrix_entries ha s hper.1
  have h01_pos : (0 : ℝ) < M 0 1 := by exact_mod_cast h01
  have hy_mul : (M 0 1 : ℝ) * y = η₂ - (M 0 0 : ℝ) := by dsimp [y]; field_simp [h01_pos.ne']
  have hrow1 : (M 1 0 : ℝ) + (M 1 1 : ℝ) * y = η₂ * y := by
    have hmul : (M 0 1 : ℝ) * ((M 1 0 : ℝ) + (M 1 1 : ℝ) * y - η₂ * y) = 0 := by
      have h1 : (M 0 1 : ℝ) * ((M 1 0 : ℝ) + (M 1 1 : ℝ) * y - η₂ * y) =
          (M 0 1 : ℝ) * (M 1 0 : ℝ) + ((M 1 1 : ℝ) - η₂) * (η₂ - (M 0 0 : ℝ)) := by
        linear_combination ((M 1 1 : ℝ) - η₂) * hy_mul
      rw [h1]; linear_combination η₂ * htr_mat' - hdet_mat'
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left h01_pos.ne')
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy_mul]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow1]

/-- Left eigenvector identity `![-t_s, 1] ᵥ* M = ((-1)^m * η⁻¹) • ![-t_s, 1]` for the period
transfer matrix. -/
theorem vecMul_periodMatrix_left {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    let M := periodMatrix a s m; let η := periodEigenvalue M
    let t := infEvalInt 0 (fun i ↦ a (s + i))
    ![-t, 1] ᵥ* M.map (Int.cast : ℤ → ℝ) = ((-1 : ℝ) ^ m * η⁻¹) • ![-t, 1] := by
  dsimp only
  set M := periodMatrix a s m; set η := periodEigenvalue M; set η₂ : ℝ := (-1 : ℝ) ^ m * η⁻¹
  set t := infEvalInt 0 (fun i ↦ a (s + i))
  obtain ⟨_, htr_mat, _⟩ := periodMatrix_eigen_relations ha s hper.1
  have hη_eq : η = (M 0 0 : ℝ) + (M 0 1 : ℝ) * t := periodEigenvalue_eq_add_mul_tail ha hper
  have hcol1 : (M 1 1 : ℝ) - (M 0 1 : ℝ) * t = η₂ := by linarith
  have hmulvec := congrFun (periodMatrix_mulVec_tail ha hper) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul] at hmulvec
  have hcol0 : -t * (M 0 0 : ℝ) + (M 1 0 : ℝ) = η₂ * -t := by
    calc -t * (M 0 0 : ℝ) + (M 1 0 : ℝ)
        = (η * t - (M 1 1 : ℝ) * t) - t * (M 0 0 : ℝ) := by linear_combination hmulvec
      _ = ((M 0 0 : ℝ) + (M 0 1 : ℝ) * t) * t - (M 1 1 : ℝ) * t - t * (M 0 0 : ℝ) := by rw [hη_eq]
      _ = ((M 1 1 : ℝ) - (M 0 1 : ℝ) * t) * -t := by ring
      _ = η₂ * -t := by rw [hcol1]
  ext j; fin_cases j
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Pi.smul_apply, smul_eq_mul]
    exact hcol0
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; linarith

/-- Matrix splitting formula along `s + k * m + r` for eventually periodic continued fractions. -/
theorem continuantMatrix_periodic_split {a : ℕ → ℕ} {s m : ℕ}
    (hper : IsEventuallyPeriodicFrom a s m) (k r : ℕ) :
    continuantMatrix ((List.range (s + k * m + r)).map fun i ↦ (a (i + 1) : ℝ)) =
      continuantMatrix ((List.range s).map fun i ↦ (a (i + 1) : ℝ)) *
        ((periodMatrix a s m).map (Int.cast : ℤ → ℝ)) ^ k *
        continuantMatrix ((List.range r).map fun i ↦ (a (s + 1 + i) : ℝ)) := by
  have hprefix_split : ∀ j : ℕ, (List.range (s + j * m)).map (fun i ↦ (a (i + 1) : ℝ)) =
      (List.range s).map (fun i ↦ (a (i + 1) : ℝ)) ++
        (List.replicate j ((periodBlockInt a s m).map (Int.cast : ℤ → ℝ))).flatten := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, List.range_add, List.map_append, ih,
        List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc]
      congr 1; simp only [periodBlockInt_def, List.map_map, Function.comp_def]
      refine List.map_congr_left fun i _ ↦ ?_
      congr 1; rw [show s + j * m + i + 1 = (s + 1 + i) + j * m by omega]
      exact hper.add_mul j (s + 1 + i) (by omega)
  have hrem_eq : ∀ j : ℕ, (List.range r).map (fun i ↦ (a (s + j * m + i + 1) : ℝ)) =
      (List.range r).map (fun i ↦ (a (s + 1 + i) : ℝ)) := fun j ↦ by
    refine List.map_congr_left fun i _ ↦ ?_
    have hidx : s + j * m + i + 1 = s + j * m + (i + 1) := by omega
    rw [hidx, hper.period_add j (by omega), Nat.add_assoc, Nat.add_comm 1 i]
  have hpow : continuantMatrix
      ((List.replicate k ((periodBlockInt a s m).map (Int.cast : ℤ → ℝ))).flatten) =
      ((periodMatrix a s m).map (Int.cast : ℤ → ℝ)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, continuantMatrix_append, ih, pow_succ',
        ← map_intCast_continuantMatrix, periodMatrix_def]
  rw [List.range_add, List.map_append, List.map_map, continuantMatrix_append]
  have hmap_comp : (List.range r).map ((fun i ↦ (a (i + 1) : ℝ)) ∘ fun x ↦ s + k * m + x) =
      (List.range r).map (fun i ↦ (a (s + 1 + i) : ℝ)) := by
    simpa only [Function.comp_def, ← Nat.add_assoc] using hrem_eq k
  rw [hmap_comp, hprefix_split k, continuantMatrix_append, hpow]

/-- Explicit right eigenvector basis matrix `[[1, 1], [t_s, y]]` of `periodMatrix a s m`. -/
noncomputable def periodEigenBasis (a : ℕ → ℕ) (s m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M := periodMatrix a s m; let η := periodEigenvalue M
  let t := infEvalInt 0 (fun i ↦ a (s + i))
  let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => t | 1, 1 => y

theorem periodEigenBasis_def (a : ℕ → ℕ) (s m : ℕ) :
    periodEigenBasis a s m =
      (let M := periodMatrix a s m; let η := periodEigenvalue M
       let t := infEvalInt 0 (fun i ↦ a (s + i))
       let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
       Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => t | 1, 1 => y) := rfl

/-- Explicit inverse of `periodEigenBasis a s m`. -/
noncomputable def periodEigenBasisInv (a : ℕ → ℕ) (s m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M := periodMatrix a s m; let η := periodEigenvalue M
  let t := infEvalInt 0 (fun i ↦ a (s + i))
  let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
  let Δ := t - y
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -y / Δ | 0, 1 => 1 / Δ | 1, 0 => t / Δ | 1, 1 => -1 / Δ

theorem periodEigenBasisInv_def (a : ℕ → ℕ) (s m : ℕ) :
    periodEigenBasisInv a s m =
      (let M := periodMatrix a s m; let η := periodEigenvalue M
       let t := infEvalInt 0 (fun i ↦ a (s + i))
       let y := (((-1 : ℝ) ^ m * η⁻¹) - (M 0 0 : ℝ)) / (M 0 1 : ℝ)
       let Δ := t - y
       Matrix.of fun i j ↦ match i, j with
         | 0, 0 => -y / Δ | 0, 1 => 1 / Δ | 1, 0 => t / Δ | 1, 1 => -1 / Δ) := rfl

/-- Strict positivity `0 < t_s - y` of the eigenvector determinant gap. -/
theorem periodEigenBasis_gap_pos {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    0 < infEvalInt 0 (fun i ↦ a (s + i)) -
      (((-1 : ℝ) ^ m * (periodEigenvalue (periodMatrix a s m))⁻¹) -
        (periodMatrix a s m 0 0 : ℝ)) / (periodMatrix a s m 0 1 : ℝ) := by
  have ht := infEvalInt_zero_pos (a := fun i ↦ a (s + i)) fun i hi ↦ ha (s + i) (by omega)
  have hy := periodMatrix_conjSlope_neg ha hper; linarith

private lemma matrix_basis_mul_inv_aux (t y : ℝ) (hΔ : t - y ≠ 0) :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => t | 1, 1 => y
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -y / (t - y) | 0, 1 => 1 / (t - y)
        | 1, 0 => t / (t - y) | 1, 1 => -1 / (t - y)
    P * Q = 1 ∧ Q * P = 1 := by
  refine ⟨?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hΔ] <;> ring)

/-- Right inverse identity `periodEigenBasis a s m * periodEigenBasisInv a s m = 1`. -/
theorem periodEigenBasis_mul_inv {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    periodEigenBasis a s m * periodEigenBasisInv a s m = 1 :=
  (matrix_basis_mul_inv_aux _ _ (periodEigenBasis_gap_pos ha hper).ne').1

/-- Left inverse identity `periodEigenBasisInv a s m * periodEigenBasis a s m = 1`. -/
theorem periodEigenBasisInv_mul {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    periodEigenBasisInv a s m * periodEigenBasis a s m = 1 :=
  (matrix_basis_mul_inv_aux _ _ (periodEigenBasis_gap_pos ha hper).ne').2

private lemma periodMatrix_mul_basis {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) :
    let M := periodMatrix a s m; let η := periodEigenvalue M
    M.map (Int.cast : ℤ → ℝ) * periodEigenBasis a s m =
      periodEigenBasis a s m * Matrix.diagonal ![η, (-1 : ℝ) ^ m * η⁻¹] := by
  dsimp only; have hv1 := periodMatrix_mulVec_tail ha hper
  have hv2 := periodMatrix_mulVec_conj ha hper
  ext i j; fin_cases j
  · have h := congrFun hv1 i
    fin_cases i <;>
      simpa [periodEigenBasis_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        mul_comm] using h
  · have h := congrFun hv2 i
    fin_cases i <;>
      simpa [periodEigenBasis_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        mul_comm] using h

/-- **Exact spectral diagonalization of `periodMatrix a s m` powers**:
`M ^ k = P * diag(η ^ k, ((-1)^m * η⁻¹) ^ k) * P⁻¹`. -/
theorem periodMatrix_pow_eq_diagonal {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (k : ℕ) :
    let M := periodMatrix a s m; let η := periodEigenvalue M
    (M.map (Int.cast : ℤ → ℝ)) ^ k =
      periodEigenBasis a s m * Matrix.diagonal ![η ^ k, ((-1 : ℝ) ^ m * η⁻¹) ^ k] *
        periodEigenBasisInv a s m := by
  dsimp only
  set M := periodMatrix a s m; set η := periodEigenvalue M
  set P := periodEigenBasis a s m; set Pinv := periodEigenBasisInv a s m
  have hdiag : M.map (Int.cast : ℤ → ℝ) = P * Matrix.diagonal ![η, (-1 : ℝ) ^ m * η⁻¹] * Pinv := by
    rw [← periodMatrix_mul_basis ha hper, Matrix.mul_assoc, periodEigenBasis_mul_inv ha hper,
      Matrix.mul_one]
  induction k with
  | zero =>
    have h1 : Matrix.diagonal ![η ^ 0, ((-1 : ℝ) ^ m * η⁻¹) ^ 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [pow_zero, h1, Matrix.mul_one]
    exact (periodEigenBasis_mul_inv ha hper).symm
  | succ k ih =>
    rw [pow_succ, ih, hdiag]
    have hassoc :
        (P * Matrix.diagonal ![η ^ k, ((-1 : ℝ) ^ m * η⁻¹) ^ k] * Pinv) *
          (P * Matrix.diagonal ![η, (-1 : ℝ) ^ m * η⁻¹] * Pinv) =
        P * (Matrix.diagonal ![η ^ k, ((-1 : ℝ) ^ m * η⁻¹) ^ k] * (Pinv * P) *
          Matrix.diagonal ![η, (-1 : ℝ) ^ m * η⁻¹]) * Pinv := by simp only [Matrix.mul_assoc]
    rw [hassoc, periodEigenBasisInv_mul ha hper, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 3; ext i; fin_cases i <;> simp [pow_succ]

/-- **Even-period spectral diagonalization**: when `m` is even,
`M ^ k = P * diag(η ^ k, η ^ (-k)) * P⁻¹`. -/
theorem periodMatrix_pow_eq_diagonal_of_even {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    {s m : ℕ} (hper : IsEventuallyPeriodicFrom a s m) (heven : Even m) (k : ℕ) :
    let M := periodMatrix a s m; let η := periodEigenvalue M
    (M.map (Int.cast : ℤ → ℝ)) ^ k =
      periodEigenBasis a s m * Matrix.diagonal ![η ^ k, η ^ (-(k : ℤ))] *
        periodEigenBasisInv a s m := by
  have h := periodMatrix_pow_eq_diagonal ha hper k
  simpa [heven.neg_one_pow, _root_.zpow_neg] using h

end SpectralDiagonalization

end GenContFract
