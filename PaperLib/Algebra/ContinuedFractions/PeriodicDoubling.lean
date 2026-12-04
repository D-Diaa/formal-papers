module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.ContinuedFractions.Contraction
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Convergent
public import PaperLib.Analysis.OrthogonalPolynomials.SignedChebyshev
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Continued Fractions, Matrix Doubling, and Chebyshev Decimation

Formalizes the matrix theory of continued fraction convergents over arbitrary commutative rings,
the doubling law for eventually periodic continued fractions, and signed Chebyshev decimation
for palindromic square-root continued fractions:

1. **Convergent matrices and Cassini identity (`convergentMatrix`, `convNum`, `convDen`)**:
   defines `\Psi_n = S(c_0) S(c_1) \cdots S(c_n)` over any commutative ring `R`, establishes the
   step and block recurrences, Cassini's determinant identity
   `p_n q_{n-1} - p_{n-1} q_n = (-1)^{n+1}`, Bézout coprimality, and canonical bridges to
   `GenContFract.ofSimpList`, `HurwitzContFract`, and `GenContFract.of` / `Real.convergent`.
2. **Eventually periodic continued fractions and matrix doubling (`HasPeriodFrom`,
   `periodStepMatrix`, `periodTrace`)**: proves the shift identity `\Psi_{n+l} = \Psi_{r+l}
   \Psi_r^{-1} \Psi_n`, conjugation invariance of the trace invariants
   `t_k = \mathrm{Tr}((\Psi_r^{-1} \Psi_{r+l})^k) = \mathcal{T}_k^l(t_1)`, the `2 \times 2`
   determinant formula for `t_1`, the matrix doubling law `\Psi_{n + 2^i k l} = t_{2^{i-1} k}
   \Psi_{n + 2^{i-1} k l} - (-1)^{2^{i-1} k l} \Psi_n`, and the binary trace recurrences.
3. **Palindromic square-root periodicity and Chebyshev decimation (`IsPalindromicSqrtPeriod`)**:
   for continued fractions `[c_0, \overline{c_1, \dots, c_1, 2 c_0}]` of period `l \ge 1`,
   establishes `t_1 = 2 p_{l-1}`, the decimation formulas `p_{kl-1} = T_k^l(p_{l-1})` and
   `q_{kl-1} = q_{l-1} U_{k-1}^l(p_{l-1})`, positivity for natural partial quotients, the
   Pell-equation Möbius identity, and explicit witnesses for `\sqrt{2}` and `\sqrt{3}`.
-/

public section

namespace GenContFract

open Matrix Polynomial Polynomial.Chebyshev

/-! ### 1. Convergent Matrices, Cassini Identity, and Canonical Bridges -/

section ConvergentMatrices

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `n`-th matrix of convergents `\Psi_n = S(c_0) S(c_1) \cdots S(c_n)` associated to a
partial-quotient sequence `c : ℕ → R`. -/
@[expose] def convergentMatrix (c : ℕ → R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  continuantMatrix (List.ofFn fun i : Fin (n + 1) ↦ c i)

/-- Definitional unfolding of `convergentMatrix`. -/
theorem convergentMatrix_def (c : ℕ → R) (n : ℕ) :
    convergentMatrix c n = continuantMatrix (List.ofFn fun i : Fin (n + 1) ↦ c i) := rfl

/-- The `n`-th convergent numerator `p_n = (\Psi_n)_{0,0}`. -/
@[expose] def convNum (c : ℕ → R) (n : ℕ) : R := convergentMatrix c n 0 0

/-- Definitional unfolding of `convNum`. -/
theorem convNum_def (c : ℕ → R) (n : ℕ) : convNum c n = convergentMatrix c n 0 0 := rfl

/-- The previous convergent numerator `p_{n-1} = (\Psi_n)_{0,1}` (with `p_{-1} = 1`). -/
@[expose] def convPrevNum (c : ℕ → R) (n : ℕ) : R := convergentMatrix c n 0 1

/-- Definitional unfolding of `convPrevNum`. -/
theorem convPrevNum_def (c : ℕ → R) (n : ℕ) : convPrevNum c n = convergentMatrix c n 0 1 := rfl

/-- The `n`-th convergent denominator `q_n = (\Psi_n)_{1,0}`. -/
@[expose] def convDen (c : ℕ → R) (n : ℕ) : R := convergentMatrix c n 1 0

/-- Definitional unfolding of `convDen`. -/
theorem convDen_def (c : ℕ → R) (n : ℕ) : convDen c n = convergentMatrix c n 1 0 := rfl

/-- The previous convergent denominator `q_{n-1} = (\Psi_n)_{1,1}` (with `q_{-1} = 0`). -/
@[expose] def convPrevDen (c : ℕ → R) (n : ℕ) : R := convergentMatrix c n 1 1

/-- Definitional unfolding of `convPrevDen`. -/
theorem convPrevDen_def (c : ℕ → R) (n : ℕ) : convPrevDen c n = convergentMatrix c n 1 1 := rfl

@[simp] theorem convergentMatrix_zero (c : ℕ → R) :
    convergentMatrix c 0 = simpStepMatrix (c 0) := by
  simp [convergentMatrix]

@[simp] theorem convNum_zero (c : ℕ → R) : convNum c 0 = c 0 := by
  simp [convNum]

@[simp] theorem convPrevNum_zero (c : ℕ → R) : convPrevNum c 0 = 1 := by
  simp [convPrevNum]

@[simp] theorem convDen_zero (c : ℕ → R) : convDen c 0 = 1 := by
  simp [convDen]

@[simp] theorem convPrevDen_zero (c : ℕ → R) : convPrevDen c 0 = 0 := by
  simp [convPrevDen]

private lemma list_ofFn_succ_eq_append {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) ↦ f i) =
      (List.ofFn fun i : Fin n ↦ f i) ++ [f n] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi_lt : i < n + 1 := by simpa using hi₁
  rw [List.getElem_ofFn]
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
  · obtain rfl : i = n := by omega
    rw [List.getElem_append_right (by simp)]
    simp

private lemma list_ofFn_add_eq_append {α : Type*} (f : ℕ → α) (a b : ℕ) :
    (List.ofFn fun i : Fin (a + b) ↦ f i) =
      (List.ofFn fun i : Fin a ↦ f i) ++ (List.ofFn fun i : Fin b ↦ f (a + i)) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi_lt : i < a + b := by simpa using hi₁
  rw [List.getElem_ofFn]
  by_cases hi : i < a
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simpa using hi), List.getElem_ofFn]
    congr 1
    simp only [List.length_ofFn]
    omega

private lemma list_ofFn_eq_range_map {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n ↦ f i.1) = (List.range n).map f := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp

/-- Right-multiplication recurrence `\Psi_{n+1} = \Psi_n S(c_{n+1})`. -/
theorem convergentMatrix_succ (c : ℕ → R) (n : ℕ) :
    convergentMatrix c (n + 1) = convergentMatrix c n * simpStepMatrix (c (n + 1)) := by
  rw [convergentMatrix, list_ofFn_succ_eq_append, continuantMatrix_append,
    continuantMatrix_singleton, convergentMatrix]

/-- Block product formula `\Psi_{n + m} = \Psi_n M([c_{n+1}, \dots, c_{n+m}])`. -/
theorem convergentMatrix_add (c : ℕ → R) (n m : ℕ) :
    convergentMatrix c (n + m) =
      convergentMatrix c n * continuantMatrix (List.ofFn fun i : Fin m ↦ c (n + 1 + i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, convergentMatrix_succ, ih,
      list_ofFn_succ_eq_append (fun k ↦ c (n + 1 + k)) m,
      continuantMatrix_append, continuantMatrix_singleton, Matrix.mul_assoc]
    congr 2
    exact congr_arg simpStepMatrix (congr_arg c (by omega))

@[simp] theorem convPrevNum_succ (c : ℕ → R) (n : ℕ) :
    convPrevNum c (n + 1) = convNum c n := by
  rw [convPrevNum, convergentMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
  simp [convNum]

@[simp] theorem convPrevDen_succ (c : ℕ → R) (n : ℕ) :
    convPrevDen c (n + 1) = convDen c n := by
  rw [convPrevDen, convergentMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
  simp [convDen]

/-- Three-term numerator recurrence `p_{n+1} = c_{n+1} p_n + p_{n-1}`. -/
theorem convNum_succ (c : ℕ → R) (n : ℕ) :
    convNum c (n + 1) = c (n + 1) * convNum c n + convPrevNum c n := by
  rw [convNum, convergentMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
  simp [convNum, convPrevNum, mul_comm]

/-- Three-term denominator recurrence `q_{n+1} = c_{n+1} q_n + q_{n-1}`. -/
theorem convDen_succ (c : ℕ → R) (n : ℕ) :
    convDen c (n + 1) = c (n + 1) * convDen c n + convPrevDen c n := by
  rw [convDen, convergentMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
  simp [convDen, convPrevDen, mul_comm]

/-- Continuant expression for `convNum c n`. -/
theorem convNum_eq_continuant (c : ℕ → R) (n : ℕ) :
    convNum c n = continuant (c 0 :: List.ofFn fun i : Fin n ↦ c (i.1 + 1)) := by
  rw [convNum, convergentMatrix, List.ofFn_succ, continuantMatrix_zero_zero]
  rfl

/-- Continuant expression for `convDen c n`. -/
theorem convDen_eq_continuant (c : ℕ → R) (n : ℕ) :
    convDen c n = continuant (List.ofFn fun i : Fin n ↦ c (i.1 + 1)) := by
  rw [convDen, convergentMatrix, List.ofFn_succ, continuantMatrix_one_zero]
  rfl

/-- Ring homomorphism functoriality for `convNum`. -/
theorem map_convNum {R' F : Type*} [CommSemiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) (c : ℕ → R) (n : ℕ) :
    f (convNum c n) = convNum (fun i ↦ f (c i)) n := by
  rw [convNum_eq_continuant, map_continuant, convNum_eq_continuant]
  simp [Function.comp_def]

/-- Ring homomorphism functoriality for `convDen`. -/
theorem map_convDen {R' F : Type*} [CommSemiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) (c : ℕ → R) (n : ℕ) :
    f (convDen c n) = convDen (fun i ↦ f (c i)) n := by
  rw [convDen_eq_continuant, map_continuant, convDen_eq_continuant]
  simp [Function.comp_def]

end CommSemiring

section CommRingDet

variable {R : Type*} [CommRing R]

/-- Determinant formula `\det(\Psi_n) = (-1)^{n+1}`. -/
@[simp] theorem det_convergentMatrix (c : ℕ → R) (n : ℕ) :
    (convergentMatrix c n).det = (-1 : R) ^ (n + 1) := by
  rw [convergentMatrix, det_continuantMatrix, List.length_ofFn]

/-- **Cassini determinant identity**: `p_n q_{n-1} - p_{n-1} q_n = (-1)^{n+1}`. -/
theorem cassini_convergents (c : ℕ → R) (n : ℕ) :
    convNum c n * convPrevDen c n - convPrevNum c n * convDen c n = (-1 : R) ^ (n + 1) := by
  have h := det_convergentMatrix c n
  rwa [Matrix.det_fin_two] at h

/-- Adjacent convergent numerators and denominators are Bézout-coprime in `R`. -/
theorem isCoprime_convNum_convDen (c : ℕ → R) (n : ℕ) :
    IsCoprime (convNum c n) (convDen c n) := by
  have h := cassini_convergents c n
  have hunit : ((-1 : R) ^ (n + 1)) * ((-1 : R) ^ (n + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨(-1 : R) ^ (n + 1) * convPrevDen c n, -((-1 : R) ^ (n + 1) * convPrevNum c n), ?_⟩
  linear_combination (-1 : R) ^ (n + 1) * h + hunit

/-- Every convergent matrix `\Psi_n` has invertible determinant `(-1)^{n+1}`. -/
theorem isUnit_det_convergentMatrix (c : ℕ → R) (n : ℕ) :
    IsUnit (convergentMatrix c n).det := by
  rw [det_convergentMatrix]
  exact isUnit_neg_one.pow (n + 1)

/-- Left cancellation of `\Psi_n`:
`\Psi_n⁻¹ \Psi_{n + m} = M([c_{n+1}, \dots, c_{n+m}])`. -/
theorem convergentMatrix_inv_mul_add (c : ℕ → R) (n m : ℕ) :
    (convergentMatrix c n)⁻¹ * convergentMatrix c (n + m) =
      continuantMatrix (List.ofFn fun i : Fin m ↦ c (n + 1 + i)) := by
  rw [convergentMatrix_add, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_convergentMatrix c n), Matrix.one_mul]

end CommRingDet

end ConvergentMatrices

section CanonicalBridges

/-- Bridge between `convNum` over a field `K` and `(GenContFract.ofSimpList ...).nums`. -/
theorem convNum_eq_ofSimpList_nums {K : Type*} [Field K] (c : ℕ → K) (n : ℕ) :
    convNum c n =
      (ofSimpList (c 0) (List.ofFn fun i : Fin n ↦ c (i.1 + 1))).nums n := by
  have h := nums_ofSimpList_length (c 0) (List.ofFn fun i : Fin n ↦ c (i.1 + 1))
  rw [List.length_ofFn] at h
  rw [convNum_eq_continuant, h]

/-- Bridge between `convDen` over a field `K` and `(GenContFract.ofSimpList ...).dens`. -/
theorem convDen_eq_ofSimpList_dens {K : Type*} [Field K] (c : ℕ → K) (n : ℕ) :
    convDen c n =
      (ofSimpList (c 0) (List.ofFn fun i : Fin n ↦ c (i.1 + 1))).dens n := by
  have h := dens_ofSimpList_length (c 0) (List.ofFn fun i : Fin n ↦ c (i.1 + 1))
  rw [List.length_ofFn] at h
  rw [convDen_eq_continuant, h]

/-- Bridge between `convNum / convDen` over a field `K` and
`(GenContFract.ofSimpList ...).convs`. -/
theorem convNum_div_convDen_eq_ofSimpList_convs {K : Type*} [Field K] (c : ℕ → K) (n : ℕ) :
    convNum c n / convDen c n =
      (ofSimpList (c 0) (List.ofFn fun i : Fin n ↦ c (i.1 + 1))).convs n := by
  rw [convNum_eq_ofSimpList_nums, convDen_eq_ofSimpList_dens, GenContFract.convs]

/-- Bridge between `convergentMatrix (HurwitzContFract.digit z)` and
`HurwitzContFract.convMatrix z`. -/
theorem convergentMatrix_hurwitzDigit_eq_convMatrix (z : ℂ) (n : ℕ) :
    convergentMatrix (HurwitzContFract.digit z) n = HurwitzContFract.convMatrix z n := by
  rw [convergentMatrix_def, HurwitzContFract.convMatrix_def]

/-- Bridge between `convNum (HurwitzContFract.digit z)` and `HurwitzContFract.convNum z`. -/
theorem convNum_hurwitzDigit_eq_convNum (z : ℂ) (n : ℕ) :
    convNum (HurwitzContFract.digit z) n = HurwitzContFract.convNum z n := by
  rw [convNum_def, HurwitzContFract.convNum_def, convergentMatrix_hurwitzDigit_eq_convMatrix]

/-- Bridge between `convDen (HurwitzContFract.digit z)` and `HurwitzContFract.convDen z`. -/
theorem convDen_hurwitzDigit_eq_convDen (z : ℂ) (n : ℕ) :
    convDen (HurwitzContFract.digit z) n = HurwitzContFract.convDen z n := by
  rw [convDen_def, HurwitzContFract.convDen_def, convergentMatrix_hurwitzDigit_eq_convMatrix]

/-- Bridge between `HurwitzContFract.convergent z n` and `convNum / convDen`. -/
theorem hurwitzConvergent_eq_convNum_div_convDen (z : ℂ) (n : ℕ) :
    HurwitzContFract.convergent z n =
      ((convNum (HurwitzContFract.digit z) n : GaussianInt) : ℂ) /
        ((convDen (HurwitzContFract.digit z) n : GaussianInt) : ℂ) := by
  rw [HurwitzContFract.convergent_def, convNum_hurwitzDigit_eq_convNum,
    convDen_hurwitzDigit_eq_convDen]

/-- Bridge between `convNum` on an integer-headed sequence and `cfNumSeqInt`. -/
theorem convNum_intSeq_eq_cfNumSeqInt (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    convNum (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n =
      cfNumSeqInt a₀ a n := by
  rw [convNum_eq_continuant, cfNumSeqInt_eq_continuant]
  congr 2
  exact list_ofFn_eq_range_map (fun i ↦ (a (i + 1) : ℤ)) n

/-- Bridge between `convDen` on an integer-headed sequence and `cfDenSeq`. -/
theorem convDen_intSeq_eq_cfDenSeq (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    convDen (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n =
      (cfDenSeq a n : ℤ) := by
  have hm := map_continuant (Nat.castRingHom ℤ) ((List.range n).map fun i ↦ a (i + 1))
  rw [convDen_eq_continuant, cfDenSeq_def, cfDen_eq_continuant]
  change _ = (Nat.castRingHom ℤ) _
  rw [hm]
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  simp

private lemma convNum_intSeq_cast (R : Type*) [CommRing R] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    convNum (fun i ↦ ((match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ) : ℤ) : R)) n =
      (cfNumSeqInt a₀ a n : R) := by
  have hmap :=
    map_convNum (Int.castRingHom R) (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n
  have h1 := congrArg (Int.castRingHom R) (convNum_intSeq_eq_cfNumSeqInt a₀ a n)
  rw [hmap] at h1
  exact h1

private lemma convDen_intSeq_cast (R : Type*) [CommRing R] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    convDen (fun i ↦ ((match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ) : ℤ) : R)) n =
      (cfDenSeq a n : R) := by
  have hmap :=
    map_convDen (Int.castRingHom R) (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n
  have h2 := congrArg (Int.castRingHom R) (convDen_intSeq_eq_cfDenSeq a₀ a n)
  rw [hmap] at h2
  simpa using h2

private lemma convNum_intSeq_match_cast (R : Type*) [CommRing R] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    convNum (fun i ↦ match i with | 0 => (a₀ : R) | k + 1 => ((a (k + 1) : ℤ) : R)) n =
      (cfNumSeqInt a₀ a n : R) := by
  have hfn : (fun i ↦ match i with | 0 => (a₀ : R) | k + 1 => ((a (k + 1) : ℤ) : R)) =
      fun i ↦ ((match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ) : ℤ) : R) := by
    ext i
    cases i <;> rfl
  rw [hfn]
  exact convNum_intSeq_cast R a₀ a n

private lemma convDen_intSeq_match_cast (R : Type*) [CommRing R] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    convDen (fun i ↦ match i with | 0 => (a₀ : R) | k + 1 => ((a (k + 1) : ℤ) : R)) n =
      (cfDenSeq a n : R) := by
  have hfn : (fun i ↦ match i with | 0 => (a₀ : R) | k + 1 => ((a (k + 1) : ℤ) : R)) =
      fun i ↦ ((match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ) : ℤ) : R) := by
    ext i
    cases i <;> rfl
  rw [hfn]
  exact convDen_intSeq_cast R a₀ a n

/-- Bridge between `(convNum : ℝ) / (convDen : ℝ)` and `finEvalInt`. -/
theorem convNum_div_convDen_intSeq_eq_finEvalInt (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (convNum (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n : ℝ) /
        (convDen (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n : ℝ) =
      finEvalInt a₀ a n := by
  rw [convNum_intSeq_match_cast ℝ a₀ a n, convDen_intSeq_match_cast ℝ a₀ a n,
    finEvalInt_eq_div a₀ ha]

/-- Floor recovery `⌊infEvalInt a₀ a⌋ = a₀` for regular infinite continued fractions. -/
theorem floor_infEvalInt_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ⌊infEvalInt a₀ a⌋ = a₀ := by
  rw [Int.floor_eq_iff, infEvalInt_eq_add a₀ ha]
  refine ⟨?_, ?_⟩
  · linarith [(infEvalInt_zero_pos ha).le]
  · linarith [infEvalInt_zero_lt_one ha]

/-- Partial-quotient recovery `Dynamics.cfPartQuotNat (infEvalInt a₀ a) (n + 1) = a (n + 1)`. -/
theorem cfPartQuotNat_infEvalInt_succ_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    (n : ℕ) :
    Dynamics.cfPartQuotNat (infEvalInt a₀ a) (n + 1) = a (n + 1) := by
  have hmem : infEvalInt 0 a ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩
  have hfract : Int.fract (infEvalInt a₀ a) = infEvalInt 0 a := by
    rw [infEvalInt_eq_add a₀ ha, add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr hmem]
  rw [Dynamics.cfPartQuotNat_succ, hfract, ← cfDigit_succ,
    cfDigit_infEvalInt_zero ha (Nat.succ_pos n)]

private lemma cfDenSeq_congr_pos {a b : ℕ → ℕ} (h : ∀ k, 1 ≤ k → a k = b k) (n : ℕ) :
    cfDenSeq a n = cfDenSeq b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h 1 le_rfl
  | more k ih1 ih2 =>
    rw [cfDenSeq_add_two, cfDenSeq_add_two, ih1, ih2, h (k + 2) (by omega)]

private lemma cfNumSeqInt_congr_pos (a₀ : ℤ) {a b : ℕ → ℕ} (h : ∀ k, 1 ≤ k → a k = b k) (n : ℕ) :
    cfNumSeqInt a₀ a n = cfNumSeqInt a₀ b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [h 1 le_rfl]
  | more k ih1 ih2 =>
    rw [cfNumSeqInt_add_two, cfNumSeqInt_add_two, ih1, ih2, h (k + 2) (by omega)]

/-- Bridge between `(infEvalInt a₀ a).convergent n` and `(convNum : ℚ) / (convDen : ℚ)`. -/
theorem convergent_infEvalInt_eq_convNum_div_convDen (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    (infEvalInt a₀ a).convergent n =
      (convNum (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n : ℚ) /
        (convDen (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n : ℚ) := by
  have hirr := irrational_infEvalInt a₀ ha
  have hfl := floor_infEvalInt_eq a₀ ha
  have hpq : ∀ k, 1 ≤ k → Dynamics.cfPartQuotNat (infEvalInt a₀ a) k = a k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact cfPartQuotNat_infEvalInt_succ_eq a₀ ha m
  rw [convergent_eq_cfNumSeqInt_div_cfDenSeq_cfPartQuotNat hirr n, hfl,
    cfNumSeqInt_congr_pos a₀ hpq n, cfDenSeq_congr_pos hpq n,
    convNum_intSeq_match_cast ℚ a₀ a n, convDen_intSeq_match_cast ℚ a₀ a n]

/-- Bridge between `(GenContFract.of (infEvalInt a₀ a)).convs n` and
`(convNum : ℝ) / (convDen : ℝ)`. -/
theorem genContFract_of_infEvalInt_convs_eq_convNum_div_convDen (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    (GenContFract.of (infEvalInt a₀ a)).convs n =
      (convNum (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n : ℝ) /
        (convDen (fun i ↦ match i with | 0 => a₀ | k + 1 => (a (k + 1) : ℤ)) n : ℝ) := by
  have hirr := irrational_infEvalInt a₀ ha
  have hfl := floor_infEvalInt_eq a₀ ha
  have hpq : ∀ k, 1 ≤ k → Dynamics.cfPartQuotNat (infEvalInt a₀ a) k = a k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact cfPartQuotNat_infEvalInt_succ_eq a₀ ha m
  rw [GenContFract.convs, genContFract_of_nums_eq_cfNumSeqInt hirr n,
    genContFract_of_dens_eq_cfDenSeq hirr n, hfl,
    cfNumSeqInt_congr_pos a₀ hpq n, cfDenSeq_congr_pos hpq n,
    convNum_intSeq_match_cast ℝ a₀ a n, convDen_intSeq_match_cast ℝ a₀ a n]

end CanonicalBridges

/-! ### 2. Eventually Periodic Continued Fractions and Matrix Doubling Law -/

section DoublingTheorem

variable {R : Type*} [CommRing R]

/-- A sequence `c : ℕ → R` has eventual period `l` starting after preperiod `r` if
`c (r + i) = c (r + i + l)` for all `i > 0`. -/
@[expose] def HasPeriodFrom (c : ℕ → R) (r l : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → c (r + i) = c (r + i + l)

omit [CommRing R] in
/-- Definitional characterization of `HasPeriodFrom`. -/
theorem hasPeriodFrom_def (c : ℕ → R) (r l : ℕ) :
    HasPeriodFrom c r l ↔ ∀ i : ℕ, 0 < i → c (r + i) = c (r + i + l) := Iff.rfl

/-- Fundamental one-period transfer matrix `B_0 = \Psi_r⁻¹ \Psi_{r+l}`. -/
@[expose] noncomputable def periodStepMatrix (c : ℕ → R) (r l : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  (convergentMatrix c r)⁻¹ * convergentMatrix c (r + l)

/-- Definitional unfolding of `periodStepMatrix`. -/
theorem periodStepMatrix_def (c : ℕ → R) (r l : ℕ) :
    periodStepMatrix c r l = (convergentMatrix c r)⁻¹ * convergentMatrix c (r + l) := rfl

/-- Trace invariants `t_k = \mathrm{Tr}((\Psi_r⁻¹ \Psi_{r+l})^k)`. -/
@[expose] noncomputable def periodTrace (c : ℕ → R) (r l k : ℕ) : R :=
  ((periodStepMatrix c r l) ^ k).trace

/-- Definitional unfolding of `periodTrace`. -/
theorem periodTrace_def (c : ℕ → R) (r l k : ℕ) :
    periodTrace c r l k = ((periodStepMatrix c r l) ^ k).trace := rfl

theorem periodStepMatrix_eq_continuantMatrix (c : ℕ → R) (r l : ℕ) :
    periodStepMatrix c r l = continuantMatrix (List.ofFn fun i : Fin l ↦ c (r + 1 + i)) :=
  convergentMatrix_inv_mul_add c r l

@[simp] theorem det_periodStepMatrix (c : ℕ → R) (r l : ℕ) :
    (periodStepMatrix c r l).det = (-1 : R) ^ l := by
  rw [periodStepMatrix_eq_continuantMatrix, det_continuantMatrix, List.length_ofFn]

theorem isUnit_det_periodStepMatrix (c : ℕ → R) (r l : ℕ) :
    IsUnit (periodStepMatrix c r l).det := by
  rw [det_periodStepMatrix]
  exact isUnit_neg_one.pow l

/-- Shift-commutation identity for `n ≥ r`:
`\Psi_r⁻¹ \Psi_{n + l} = (\Psi_r⁻¹ \Psi_{r + l}) (\Psi_r⁻¹ \Psi_n)`. -/
theorem HasPeriodFrom.inv_mul_add_period {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {n : ℕ} (hn : r ≤ n) :
    (convergentMatrix c r)⁻¹ * convergentMatrix c (n + l) =
      periodStepMatrix c r l * ((convergentMatrix c r)⁻¹ * convergentMatrix c n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  have ha : r + d + l = r + (l + d) := by omega
  rw [ha, convergentMatrix_inv_mul_add, convergentMatrix_inv_mul_add,
    periodStepMatrix_eq_continuantMatrix, ← continuantMatrix_append]
  congr 1
  rw [list_ofFn_add_eq_append (fun k ↦ c (r + 1 + k)) l d]
  congr 1
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  have hp := hper (1 + j) (by omega)
  have h1 : r + 1 + (l + j) = r + (1 + j) + l := by omega
  have h2 : r + 1 + j = r + (1 + j) := by omega
  rw [h1, h2, hp]

/-- Shift formula `\Psi_{n + l} = \Psi_{r + l} \Psi_r⁻¹ \Psi_n` for all `n ≥ r`. -/
theorem HasPeriodFrom.convergentMatrix_add_period {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {n : ℕ} (hn : r ≤ n) :
    convergentMatrix c (n + l) =
      convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹ * convergentMatrix c n := by
  have h := congr_arg (fun M ↦ convergentMatrix c r * M) (hper.inv_mul_add_period hn)
  dsimp only [periodStepMatrix] at h
  calc
    convergentMatrix c (n + l)
      = (convergentMatrix c r * (convergentMatrix c r)⁻¹) * convergentMatrix c (n + l) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_det_convergentMatrix c r), Matrix.one_mul]
    _ = convergentMatrix c r * ((convergentMatrix c r)⁻¹ * convergentMatrix c (n + l)) :=
          Matrix.mul_assoc _ _ _
    _ = convergentMatrix c r *
          ((convergentMatrix c r)⁻¹ * convergentMatrix c (r + l) *
            ((convergentMatrix c r)⁻¹ * convergentMatrix c n)) := h
    _ = (convergentMatrix c r * (convergentMatrix c r)⁻¹) *
          convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹ * convergentMatrix c n := by
          simp only [Matrix.mul_assoc]
    _ = convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹ * convergentMatrix c n := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_det_convergentMatrix c r), Matrix.one_mul]

/-- Conjugation formula for `n ≥ r`:
`\Psi_n⁻¹ \Psi_{n + l} = (\Psi_r⁻¹ \Psi_n)⁻¹ (\Psi_r⁻¹ \Psi_{r + l}) (\Psi_r⁻¹ \Psi_n)`. -/
theorem HasPeriodFrom.inv_mul_add_period_eq_conj {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {n : ℕ} (hn : r ≤ n) :
    (convergentMatrix c n)⁻¹ * convergentMatrix c (n + l) =
      ((convergentMatrix c r)⁻¹ * convergentMatrix c n)⁻¹ *
        periodStepMatrix c r l * ((convergentMatrix c r)⁻¹ * convergentMatrix c n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  set U : Matrix (Fin 2) (Fin 2) R := (convergentMatrix c r)⁻¹ * convergentMatrix c (r + d)
  have hU_unit : IsUnit U.det := by
    dsimp only [U]
    rw [convergentMatrix_inv_mul_add, det_continuantMatrix, List.length_ofFn]
    exact isUnit_neg_one.pow d
  have hmul : U * ((convergentMatrix c (r + d))⁻¹ * convergentMatrix c (r + d + l)) =
      periodStepMatrix c r l * U := by
    calc
      U * ((convergentMatrix c (r + d))⁻¹ * convergentMatrix c (r + d + l))
        = (convergentMatrix c r)⁻¹ *
            (convergentMatrix c (r + d) * (convergentMatrix c (r + d))⁻¹) *
            convergentMatrix c (r + d + l) := by simp only [U, Matrix.mul_assoc]
      _ = (convergentMatrix c r)⁻¹ * convergentMatrix c (r + d + l) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_det_convergentMatrix c (r + d)), Matrix.mul_one]
      _ = periodStepMatrix c r l * U := hper.inv_mul_add_period (Nat.le_add_right r d)
  calc
    (convergentMatrix c (r + d))⁻¹ * convergentMatrix c (r + d + l)
      = U⁻¹ * (U * ((convergentMatrix c (r + d))⁻¹ * convergentMatrix c (r + d + l))) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU_unit, Matrix.one_mul]
    _ = U⁻¹ * periodStepMatrix c r l * U := by rw [hmul, Matrix.mul_assoc]

/-- Multi-period step formula for `n ≥ r` and `k : ℕ`:
`\Psi_{n + k l} = \Psi_n (\Psi_n⁻¹ \Psi_{n + l})^k`. -/
theorem HasPeriodFrom.convergentMatrix_add_mul {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {n : ℕ} (hn : r ≤ n) (k : ℕ) :
    convergentMatrix c (n + k * l) =
      convergentMatrix c n * ((convergentMatrix c n)⁻¹ * convergentMatrix c (n + l)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : n + (k + 1) * l = (n + k * l) + l := by
      rw [Nat.succ_mul]
      omega
    have hnk : r ≤ n + k * l := hn.trans (Nat.le_add_right n (k * l))
    have hstep := hper.convergentMatrix_add_period hnk
    have hstep0 := hper.convergentMatrix_add_period hn
    have hconj : convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹ * convergentMatrix c n =
        convergentMatrix c n * ((convergentMatrix c n)⁻¹ * convergentMatrix c (n + l)) := by
      rw [← hstep0, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_det_convergentMatrix c n), Matrix.one_mul]
    calc
      convergentMatrix c (n + (k + 1) * l)
        = convergentMatrix c ((n + k * l) + l) := by rw [ha]
      _ = convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹ * convergentMatrix c (n + k * l) :=
            hstep
      _ = (convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹ * convergentMatrix c n) *
            ((convergentMatrix c n)⁻¹ * convergentMatrix c (n + l)) ^ k := by
            rw [ih, ← Matrix.mul_assoc (convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹)]
      _ = convergentMatrix c n *
            ((convergentMatrix c n)⁻¹ * convergentMatrix c (n + l)) ^ (k + 1) := by
            rw [hconj, pow_succ', Matrix.mul_assoc]

/-- Step-by-block multiplication on `m_0 + k * l` blocks:
`\Psi_{m_0 + k l} (\Psi_{m_0}⁻¹ \Psi_{m_0 + l}) = \Psi_{m_0 + (k + 1) l}`. -/
theorem HasPeriodFrom.convergentMatrix_add_mul_mul_step {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (k : ℕ) :
    convergentMatrix c (m₀ + k * l) *
        ((convergentMatrix c m₀)⁻¹ * convergentMatrix c (m₀ + l)) =
      convergentMatrix c (m₀ + (k + 1) * l) := by
  rw [hper.convergentMatrix_add_mul hm₀ k, hper.convergentMatrix_add_mul hm₀ (k + 1),
    Matrix.mul_assoc, ← pow_succ]

/-- Trace invariance: for any `n ≥ r` and `k : ℕ`,
`\mathrm{Tr}((\Psi_n⁻¹ \Psi_{n+l})^k) = t_k`. -/
theorem HasPeriodFrom.trace_inv_mul_pow_eq_periodTrace {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {n : ℕ} (hn : r ≤ n) (k : ℕ) :
    (((convergentMatrix c n)⁻¹ * convergentMatrix c (n + l)) ^ k).trace = periodTrace c r l k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  set U : Matrix (Fin 2) (Fin 2) R := (convergentMatrix c r)⁻¹ * convergentMatrix c (r + d)
  have hU_unit : IsUnit U.det := by
    dsimp only [U]
    rw [convergentMatrix_inv_mul_add, det_continuantMatrix, List.length_ofFn]
    exact isUnit_neg_one.pow d
  have hconj : (convergentMatrix c (r + d))⁻¹ * convergentMatrix c (r + d + l) =
      U⁻¹ * periodStepMatrix c r l * U := hper.inv_mul_add_period_eq_conj hn
  have hpow : (U⁻¹ * periodStepMatrix c r l * U) ^ k =
      U⁻¹ * (periodStepMatrix c r l) ^ k * U := by
    induction k with
    | zero =>
      simp [Matrix.nonsing_inv_mul _ hU_unit]
    | succ k ih =>
      calc
        (U⁻¹ * periodStepMatrix c r l * U) ^ (k + 1)
          = (U⁻¹ * periodStepMatrix c r l * U) ^ k * (U⁻¹ * periodStepMatrix c r l * U) :=
              pow_succ _ k
        _ = (U⁻¹ * (periodStepMatrix c r l) ^ k * U) * (U⁻¹ * periodStepMatrix c r l * U) := by
              rw [ih]
        _ = U⁻¹ * (periodStepMatrix c r l) ^ k * (U * U⁻¹) * periodStepMatrix c r l * U := by
              simp only [Matrix.mul_assoc]
        _ = U⁻¹ * (periodStepMatrix c r l) ^ (k + 1) * U := by
              rw [Matrix.mul_nonsing_inv _ hU_unit, Matrix.mul_one, pow_succ, ← Matrix.mul_assoc]
              simp only [U, Matrix.mul_assoc]
  rw [hconj, hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hU_unit, Matrix.one_mul, periodTrace]

/-- Signed dilated Chebyshev evaluation: `t_k = \mathcal{T}_k^l(t_1)`. -/
theorem periodTrace_eq_signedDilatedT (c : ℕ → R) (r l k : ℕ) :
    periodTrace c r l k = (signedDilatedT R l k).eval (periodTrace c r l 1) := by
  have h := trace_pow_eq_signedDilatedT (det_periodStepMatrix c r l) k
  simpa only [periodTrace, pow_one] using h

/-- Explicit `2 × 2` determinant formula for `t_1`:
`t_1 = (-1)^r ((p_{r+l-1} q_r - p_r q_{r+l-1}) - (p_{r+l} q_{r-1} - p_{r-1} q_{r+l}))`. -/
theorem periodTrace_one_eq_det_diff (c : ℕ → R) (r l : ℕ) :
    periodTrace c r l 1 =
      (-1 : R) ^ r *
        ((convPrevNum c (r + l) * convDen c r - convNum c r * convPrevDen c (r + l)) -
          (convNum c (r + l) * convPrevDen c r - convPrevNum c r * convDen c (r + l))) := by
  have hcas := cassini_convergents c r
  dsimp only [convNum, convPrevNum, convDen, convPrevDen] at hcas ⊢
  have hunit : ((-1 : R) ^ (r + 1)) * ((-1 : R) ^ r) = -1 := by
    rw [pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  set invPsi : Matrix (Fin 2) (Fin 2) R :=
    -((-1 : R) ^ r) • !![(convergentMatrix c r) 1 1, -(convergentMatrix c r) 0 1;
      -(convergentMatrix c r) 1 0, (convergentMatrix c r) 0 0]
  have hinv : (convergentMatrix c r)⁻¹ = invPsi := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invPsi, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -((-1 : R) ^ r) * hcas - hunit
    · ring
    · ring
    · linear_combination -((-1 : R) ^ r) * hcas - hunit
  rw [periodTrace, pow_one, periodStepMatrix, hinv]
  simp [invPsi, Matrix.trace, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

/-- Three-term step identity:
`\Psi_{n + 2 k l} = t_k \Psi_{n + k l} - (-1)^{k l} \Psi_n` for all `n ≥ r` and `k : ℕ`. -/
theorem HasPeriodFrom.convergentMatrix_add_two_mul {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {n : ℕ} (hn : r ≤ n) (k : ℕ) :
    convergentMatrix c (n + 2 * k * l) =
      periodTrace c r l k • convergentMatrix c (n + k * l) -
        (-1 : R) ^ (k * l) • convergentMatrix c n := by
  set B : Matrix (Fin 2) (Fin 2) R := (convergentMatrix c n)⁻¹ * convergentMatrix c (n + l)
  have hdetB : B.det = (-1 : R) ^ l := by
    dsimp only [B]
    rw [hper.inv_mul_add_period_eq_conj hn, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, det_periodStepMatrix]
    have hdetU : IsUnit (((convergentMatrix c r)⁻¹ * convergentMatrix c n).det) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [convergentMatrix_inv_mul_add, det_continuantMatrix, List.length_ofFn]
      exact isUnit_neg_one.pow d
    have hinv_cancel := Ring.inverse_mul_cancel _ hdetU
    linear_combination (-1 : R) ^ l * hinv_cancel
  have hch := matrix_fin_two_cayley_hamilton (B ^ k)
  have hdetBk : (B ^ k).det = (-1 : R) ^ (k * l) := by
    rw [Matrix.det_pow, hdetB, ← pow_mul, mul_comm]
  have htrBk : (B ^ k).trace = periodTrace c r l k :=
    hper.trace_inv_mul_pow_eq_periodTrace hn k
  have hB2k : (B ^ k) ^ 2 = periodTrace c r l k • B ^ k - (-1 : R) ^ (k * l) • 1 := by
    calc
      (B ^ k) ^ 2 = ((B ^ k) ^ 2 - (B ^ k).trace • B ^ k + (B ^ k).det • 1) +
            (B ^ k).trace • B ^ k - (B ^ k).det • 1 := by abel
      _ = periodTrace c r l k • B ^ k - (-1 : R) ^ (k * l) • 1 := by
            rw [hch, htrBk, hdetBk, zero_add]
  have ha : n + 2 * k * l = n + (2 * k) * l := by ring
  rw [ha, hper.convergentMatrix_add_mul hn (2 * k), hper.convergentMatrix_add_mul hn k,
    mul_comm 2 k, pow_mul, hB2k, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one]

/-- **Matrix doubling law**: for an eventually periodic continued fraction with preperiod `r`
and period `l`, for all `i ≥ 1`, `k : ℕ`, and `n ≥ r`,
`\Psi_{n + 2^i k l} = t_{2^{i-1} k} \Psi_{n + 2^{i-1} k l} - (-1)^{2^{i-1} k l} \Psi_n`. -/
theorem convergentMatrix_doubling {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {i : ℕ} (hi : 1 ≤ i) (k : ℕ) {n : ℕ} (hn : r ≤ n) :
    convergentMatrix c (n + 2 ^ i * k * l) =
      periodTrace c r l (2 ^ (i - 1) * k) • convergentMatrix c (n + 2 ^ (i - 1) * k * l) -
        (-1 : R) ^ (2 ^ (i - 1) * k * l) • convergentMatrix c n := by
  have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp [Nat.add_comm, pow_succ']
  have h := hper.convergentMatrix_add_two_mul hn (2 ^ (i - 1) * k)
  have ha : n + 2 * (2 ^ (i - 1) * k) * l = n + 2 ^ i * k * l := by
    rw [hpow]
    ring
  rwa [ha] at h

/-- Combined matrix doubling law expressing `t_{2^{i-1} k}` via `signedDilatedT`:
`\Psi_{n + 2^i k l} = \mathcal{T}_{2^{i-1} k}^l(t_1) \Psi_{n + 2^{i-1} k l} -
(-1)^{2^{i-1} k l} \Psi_n`. -/
theorem convergentMatrix_doubling_signedDilatedT {c : ℕ → R} {r l : ℕ}
    (hper : HasPeriodFrom c r l) {i : ℕ} (hi : 1 ≤ i) (k : ℕ) {n : ℕ} (hn : r ≤ n) :
    convergentMatrix c (n + 2 ^ i * k * l) =
      (signedDilatedT R l (2 ^ (i - 1) * k)).eval (periodTrace c r l 1) •
          convergentMatrix c (n + 2 ^ (i - 1) * k * l) -
        (-1 : R) ^ (2 ^ (i - 1) * k * l) • convergentMatrix c n := by
  rw [convergentMatrix_doubling hper hi k hn, periodTrace_eq_signedDilatedT]

/-- Trace-squaring recurrence: `t_{2^{i+1}} = t_{2^i}^2 - (-1)^{2^i l} \cdot 2`. -/
theorem periodTrace_two_pow_succ (c : ℕ → R) (r l i : ℕ) :
    periodTrace c r l (2 ^ (i + 1)) =
      (periodTrace c r l (2 ^ i)) ^ 2 - (-1 : R) ^ (2 ^ i * l) * 2 := by
  set M : Matrix (Fin 2) (Fin 2) R := (periodStepMatrix c r l) ^ (2 ^ i)
  have hch := matrix_fin_two_cayley_hamilton M
  have hdetM : M.det = (-1 : R) ^ (2 ^ i * l) := by
    rw [Matrix.det_pow, det_periodStepMatrix, ← pow_mul, mul_comm]
  have hM2 : M ^ 2 = M.trace • M - (-1 : R) ^ (2 ^ i * l) • 1 := by
    calc
      M ^ 2 = (M ^ 2 - M.trace • M + M.det • 1) + M.trace • M - M.det • 1 := by abel
      _ = M.trace • M - (-1 : R) ^ (2 ^ i * l) • 1 := by rw [hch, hdetM, zero_add]
  have hpow : (periodStepMatrix c r l) ^ (2 ^ (i + 1)) = M ^ 2 := by
    rw [pow_succ, pow_mul]
  rw [periodTrace, hpow, hM2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
  norm_num [periodTrace, M, sq]

/-- Coupled `(t_{2k}, t_{2k+1})` recurrence:
`t_{2k} = t_k^2 - (-1)^{kl} \cdot 2` and `t_{2k+1} = t_k t_{k+1} - (-1)^{kl} t_1`. -/
theorem periodTrace_two_mul_and_succ (c : ℕ → R) (r l k : ℕ) :
    periodTrace c r l (2 * k) = (periodTrace c r l k) ^ 2 - (-1 : R) ^ (k * l) * 2 ∧
      periodTrace c r l (2 * k + 1) =
        periodTrace c r l k * periodTrace c r l (k + 1) -
          (-1 : R) ^ (k * l) * periodTrace c r l 1 := by
  set B : Matrix (Fin 2) (Fin 2) R := periodStepMatrix c r l
  set M : Matrix (Fin 2) (Fin 2) R := B ^ k
  have hch := matrix_fin_two_cayley_hamilton M
  have hdetM : M.det = (-1 : R) ^ (k * l) := by
    rw [Matrix.det_pow, det_periodStepMatrix, ← pow_mul, mul_comm]
  have hM2 : M ^ 2 = M.trace • M - (-1 : R) ^ (k * l) • 1 := by
    calc
      M ^ 2 = (M ^ 2 - M.trace • M + M.det • 1) + M.trace • M - M.det • 1 := by abel
      _ = M.trace • M - (-1 : R) ^ (k * l) • 1 := by rw [hch, hdetM, zero_add]
  refine ⟨?_, ?_⟩
  · have hpow : B ^ (2 * k) = M ^ 2 := by rw [mul_comm, pow_mul]
    rw [periodTrace, hpow, hM2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    norm_num [periodTrace, M, B, sq]
  · have hpow : B ^ (2 * k + 1) = M ^ 2 * B := by rw [pow_succ, mul_comm 2 k, pow_mul]
    have hMB : M * B = B ^ (k + 1) := (pow_succ B k).symm
    rw [periodTrace, hpow, hM2, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      hMB, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp [periodTrace, M, B]

end DoublingTheorem

/-! ### 3. Palindromic Square-Root Periodicity and Chebyshev Decimation -/

section ChebyshevDecimation

variable {R : Type*} [CommRing R]

/-- A continued fraction sequence `c : ℕ → R` has the Galois palindromic square-root period
form `[c_0, \overline{c_1, \dots, c_1, 2 c_0}]` of period `l ≥ 1` if it is purely periodic
with preperiod `0` and period `l`, `c_l = 2 c_0`, and `c_i = c_{l - i}` for `1 ≤ i ≤ l - 1`. -/
structure IsPalindromicSqrtPeriod (c : ℕ → R) (l : ℕ) : Prop where
  period_pos : 1 ≤ l
  periodic : HasPeriodFrom c 0 l
  last_eq : c l = 2 * c 0
  palindrome : ∀ i : ℕ, 1 ≤ i → i ≤ l - 1 → c i = c (l - i)

private lemma list_ofFn_reverse_eq_of_palindrome {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) :
    (List.ofFn fun i : Fin (l - 1) ↦ c (1 + i.1)).reverse =
      List.ofFn fun i : Fin (l - 1) ↦ c (1 + i.1) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi_lt : i < l - 1 := by simpa only [List.length_ofFn] using hi₂
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn]
  have h1 : 1 ≤ l - 1 - 1 - i + 1 := by omega
  have h2 : l - 1 - 1 - i + 1 ≤ l - 1 := by omega
  have hidx : l - (l - 1 - 1 - i + 1) = 1 + i := by omega
  have heq_idx : 1 + (l - 1 - 1 - i) = l - 1 - 1 - i + 1 := by omega
  rw [heq_idx, hpal.palindrome (l - 1 - 1 - i + 1) h1 h2, hidx]

/-- Palindromic symmetry `(\Psi_0^{-1} \Psi_{l-1})ᵀ = \Psi_0^{-1} \Psi_{l-1}`. -/
theorem IsPalindromicSqrtPeriod.transpose_inv_mul_pred_eq {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) :
    ((convergentMatrix c 0)⁻¹ * convergentMatrix c (l - 1)).transpose =
      (convergentMatrix c 0)⁻¹ * convergentMatrix c (l - 1) := by
  have hl : 0 + (l - 1) = l - 1 := Nat.zero_add _
  have hmat := convergentMatrix_inv_mul_add c 0 (l - 1)
  rw [hl] at hmat
  rw [hmat, transpose_continuantMatrix]
  congr 1
  exact list_ofFn_reverse_eq_of_palindrome hpal

/-- Symmetry consequence `q_{l-2} = p_{l-1} - c_0 q_{l-1}`. -/
theorem IsPalindromicSqrtPeriod.convPrevDen_eq_sub {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) :
    convPrevDen c (l - 1) = convNum c (l - 1) - c 0 * convDen c (l - 1) := by
  have hinv0 : (convergentMatrix c 0)⁻¹ = !![0, 1; 1, -c 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [convergentMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hsym := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1)
    hpal.transpose_inv_mul_pred_eq
  rw [Matrix.transpose_apply, hinv0] at hsym
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    convNum_def, convDen_def, convPrevDen_def] at hsym ⊢
  linear_combination -hsym

/-- Trace formula `t_1 = 2 p_{l-1}` for palindromic square-root continued fractions. -/
theorem IsPalindromicSqrtPeriod.periodTrace_one_eq {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) :
    periodTrace c 0 l 1 = 2 * convNum c (l - 1) := by
  have hl : l = (l - 1) + 1 := (Nat.sub_add_cancel hpal.period_pos).symm
  have hinv0 : (convergentMatrix c 0)⁻¹ = !![0, 1; 1, -c 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [convergentMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hq := hpal.convPrevDen_eq_sub
  simp only [convNum_def, convDen_def, convPrevDen_def] at hq ⊢
  rw [periodTrace_def, pow_one, periodStepMatrix_def, Nat.zero_add]
  conv_lhs => rw [hl, convergentMatrix_succ, ← hl, hpal.last_eq]
  rw [hinv0, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    simpStepMatrix_zero_zero, simpStepMatrix_zero_one, simpStepMatrix_one_zero,
    simpStepMatrix_one_one]
  linear_combination hq

/-- Three-term numerator decimation recurrence `p_{n + 2l} = 2 p_{l-1} p_{n + l} - (-1)^l p_n`. -/
theorem IsPalindromicSqrtPeriod.convNum_add_two_mul {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) (n : ℕ) :
    convNum c (n + 2 * l) =
      2 * convNum c (l - 1) * convNum c (n + l) - (-1 : R) ^ l * convNum c n := by
  have hmat := hpal.periodic.convergentMatrix_add_two_mul (Nat.zero_le n) 1
  simp only [mul_one, one_mul, hpal.periodTrace_one_eq] at hmat
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hmat
  simpa only [convNum_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using h00

/-- Three-term denominator decimation recurrence
`q_{n + 2l} = 2 p_{l-1} q_{n + l} - (-1)^l q_n`. -/
theorem IsPalindromicSqrtPeriod.convDen_add_two_mul {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) (n : ℕ) :
    convDen c (n + 2 * l) =
      2 * convNum c (l - 1) * convDen c (n + l) - (-1 : R) ^ l * convDen c n := by
  have hmat := hpal.periodic.convergentMatrix_add_two_mul (Nat.zero_le n) 1
  simp only [mul_one, one_mul, hpal.periodTrace_one_eq] at hmat
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) hmat
  simpa only [convDen_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using h10

private lemma signedT_eval_add_two (l : ℕ) (k : ℤ) (x : R) :
    (signedT R l (k + 2)).eval x =
      2 * x * (signedT R l (k + 1)).eval x - (-1 : R) ^ l * (signedT R l k).eval x := by
  have h := signedT_add_two R l k
  have h1 := congr_arg (Polynomial.eval x) h
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] using h1

private lemma signedU_eval_add_two (l : ℕ) (k : ℤ) (x : R) :
    (signedU R l (k + 2)).eval x =
      2 * x * (signedU R l (k + 1)).eval x - (-1 : R) ^ l * (signedU R l k).eval x := by
  have h := signedU_add_two R l k
  have h1 := congr_arg (Polynomial.eval x) h
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] using h1

/-- **Numerator Chebyshev decimation**: for every continued fraction of palindromic
square-root form and every `k ≥ 1`, `p_{k l - 1} = T_k^l(p_{l - 1})`. -/
theorem IsPalindromicSqrtPeriod.convNum_decimation {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) {k : ℕ} (hk : 1 ≤ k) :
    convNum c (k * l - 1) = (signedT R l k).eval (convNum c (l - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [signedT_one]
  | one =>
    have hl := hpal.period_pos
    have hmat := hpal.periodic.convergentMatrix_add_two_mul (Nat.zero_le 0) 1
    simp only [zero_add, mul_one, one_mul, hpal.periodTrace_one_eq] at hmat
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hmat
    have hp0 : (convergentMatrix c 0) 0 1 = 1 := by simp [convergentMatrix_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hp0, mul_one] at h01
    have hidx : (1 + (0 + 1)) * l - 1 = 2 * l - 1 := by ring_nf
    have hprev : (convergentMatrix c (2 * l)) 0 1 = convNum c (2 * l - 1) := by
      have hl2 : 2 * l = (2 * l - 1) + 1 := by omega
      have hs := convPrevNum_succ c (2 * l - 1)
      rw [convPrevNum_def, ← hl2] at hs
      exact hs
    have hprevl : (convergentMatrix c l) 0 1 = convNum c (l - 1) := by
      have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
      have hs := convPrevNum_succ c (l - 1)
      rw [convPrevNum_def, ← hl1] at hs
      exact hs
    rw [hprev, hprevl] at h01
    rw [hidx, h01]
    have hT2 := signedT_eval_add_two l 0 (convNum c (l - 1))
    simp only [zero_add, signedT_zero, signedT_one, Polynomial.eval_one,
      Polynomial.eval_X, mul_one] at hT2
    have htwo : ((1 + (0 + 1) : ℕ) : ℤ) = 2 := by norm_num
    rw [htwo, hT2]
  | more m ih1 ih2 =>
    have hl := hpal.period_pos
    have hm1 : (1 + m) * l ≥ 1 := Nat.mul_pos (by omega) hl
    have hidx : (1 + (m + 2)) * l - 1 = ((1 + m) * l - 1) + 2 * l := by
      have h1 : (1 + (m + 2)) * l = (1 + m) * l + 2 * l := by ring
      omega
    have hidx1 : ((1 + m) * l - 1) + l = (1 + (m + 1)) * l - 1 := by
      have h1 : (1 + (m + 1)) * l = (1 + m) * l + l := by ring
      omega
    rw [hidx, hpal.convNum_add_two_mul, hidx1, ih1, ih2]
    have hT := signedT_eval_add_two l (1 + m : ℕ) (convNum c (l - 1))
    have hc1 : ((1 + m : ℕ) : ℤ) + 2 = ((1 + (m + 2) : ℕ) : ℤ) := by push_cast; ring
    have hc2 : ((1 + m : ℕ) : ℤ) + 1 = ((1 + (m + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hc1, hc2] at hT
    exact hT.symm

/-- Endpoint `k = 0` of numerator Chebyshev decimation:
`p_{-1} = 1 = T_0^l(p_{l - 1})`. -/
theorem convPrevNum_zero_decimation (c : ℕ → R) (l : ℕ) :
    convPrevNum c 0 = (signedT R l 0).eval (convNum c (l - 1)) := by
  simp

/-- **Denominator Chebyshev decimation**: for every continued fraction of palindromic
square-root form and every `k ≥ 1`, `q_{k l - 1} = q_{l - 1} U_{k - 1}^l(p_{l - 1})`. -/
theorem IsPalindromicSqrtPeriod.convDen_decimation {c : ℕ → R} {l : ℕ}
    (hpal : IsPalindromicSqrtPeriod c l) {k : ℕ} (hk : 1 ≤ k) :
    convDen c (k * l - 1) =
      convDen c (l - 1) * (signedU R l ((k : ℤ) - 1)).eval (convNum c (l - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [signedU_zero]
  | one =>
    have hl := hpal.period_pos
    have hmat := hpal.periodic.convergentMatrix_add_two_mul (Nat.zero_le 0) 1
    simp only [zero_add, mul_one, one_mul, hpal.periodTrace_one_eq] at hmat
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) hmat
    have hq0 : (convergentMatrix c 0) 1 1 = 0 := by simp [convergentMatrix_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hq0, mul_zero, sub_zero] at h11
    have hidx : (1 + (0 + 1)) * l - 1 = 2 * l - 1 := by ring_nf
    have hprev : (convergentMatrix c (2 * l)) 1 1 = convDen c (2 * l - 1) := by
      have hl2 : 2 * l = (2 * l - 1) + 1 := by omega
      have hs := convPrevDen_succ c (2 * l - 1)
      rw [convPrevDen_def, ← hl2] at hs
      exact hs
    have hprevl : (convergentMatrix c l) 1 1 = convDen c (l - 1) := by
      have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel hl).symm
      have hs := convPrevDen_succ c (l - 1)
      rw [convPrevDen_def, ← hl1] at hs
      exact hs
    rw [hprev, hprevl] at h11
    rw [hidx, h11]
    have hsub : (((1 + (0 + 1) : ℕ) : ℤ) - 1) = 1 := by norm_num
    rw [hsub, signedU_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  | more m ih1 ih2 =>
    have hl := hpal.period_pos
    have hm1 : (1 + m) * l ≥ 1 := Nat.mul_pos (by omega) hl
    have hidx : (1 + (m + 2)) * l - 1 = ((1 + m) * l - 1) + 2 * l := by
      have h1 : (1 + (m + 2)) * l = (1 + m) * l + 2 * l := by ring
      omega
    have hidx1 : ((1 + m) * l - 1) + l = (1 + (m + 1)) * l - 1 := by
      have h1 : (1 + (m + 1)) * l = (1 + m) * l + l := by ring
      omega
    rw [hidx, hpal.convDen_add_two_mul, hidx1, ih1, ih2]
    have hU := signedU_eval_add_two l (((1 + m : ℕ) : ℤ) - 1) (convNum c (l - 1))
    have hc1 : (((1 + m : ℕ) : ℤ) - 1) + 2 = (((1 + (m + 2) : ℕ) : ℤ) - 1) := by
      push_cast; ring
    have hc2 : (((1 + m : ℕ) : ℤ) - 1) + 1 = (((1 + (m + 1) : ℕ) : ℤ) - 1) := by
      push_cast; ring
    rw [hc1, hc2] at hU
    rw [hU]
    ring

/-- Endpoint `k = 0` of denominator Chebyshev decimation:
`q_{-1} = 0 = q_{l - 1} U_{-1}^l(p_{l - 1})`. -/
theorem convPrevDen_zero_decimation (c : ℕ → R) (l : ℕ) :
    convPrevDen c 0 = convDen c (l - 1) * (signedU R l (-1)).eval (convNum c (l - 1)) := by
  simp

end ChebyshevDecimation

section PositivityAndWitnesses

/-- Lower bound `1 ≤ convNum c n` for positive natural partial quotients (`1 ≤ c 0` and
`1 ≤ c i` for `i ≥ 1`). -/
theorem one_le_convNum_nat {c : ℕ → ℕ} (hc0 : 1 ≤ c 0) (hc : ∀ i, 1 ≤ i → 1 ≤ c i) (n : ℕ) :
    1 ≤ convNum c n := by
  rw [convNum_eq_continuant]
  refine one_le_continuant fun b hb ↦ ?_
  simp only [List.mem_cons, List.mem_ofFn] at hb
  rcases hb with rfl | ⟨i, rfl⟩
  · exact hc0
  · exact hc (i.1 + 1) (by omega)

/-- Strict positivity `0 < convNum c n` for positive natural partial quotients. -/
theorem convNum_nat_pos {c : ℕ → ℕ} (hc0 : 1 ≤ c 0) (hc : ∀ i, 1 ≤ i → 1 ≤ c i) (n : ℕ) :
    0 < convNum c n :=
  one_le_convNum_nat hc0 hc n

/-- Lower bound `1 ≤ convDen c n` for positive natural partial quotients (`1 ≤ c i` for
`i ≥ 1`). -/
theorem one_le_convDen_nat {c : ℕ → ℕ} (hc : ∀ i, 1 ≤ i → 1 ≤ c i) (n : ℕ) :
    1 ≤ convDen c n := by
  rw [convDen_eq_continuant]
  refine one_le_continuant fun b hb ↦ ?_
  simp only [List.mem_ofFn] at hb
  rcases hb with ⟨i, rfl⟩
  exact hc (i.1 + 1) (by omega)

/-- Strict positivity `0 < convDen c n` for positive natural partial quotients. -/
theorem convDen_nat_pos {c : ℕ → ℕ} (hc : ∀ i, 1 ≤ i → 1 ≤ c i) (n : ℕ) :
    0 < convDen c n :=
  one_le_convDen_nat hc n

/-- Nonvanishing of `convDen` cast into any characteristic-zero commutative ring. -/
theorem convDen_natCast_ne_zero {R : Type*} [CommRing R] [CharZero R] {c : ℕ → ℕ}
    (hc : ∀ i, 1 ≤ i → 1 ≤ c i) (n : ℕ) :
    convDen (fun i ↦ (c i : R)) n ≠ 0 := by
  have hm := map_convDen (Nat.castRingHom R) c n
  have hcast : (fun i ↦ (c i : R)) = fun i ↦ (Nat.castRingHom R) (c i) := rfl
  rw [hcast, ← hm]
  rw [show (Nat.castRingHom R) (convDen c n) = ((convDen c n : ℕ) : R) from rfl,
    Nat.cast_ne_zero]
  exact (convDen_nat_pos hc n).ne'

/-- Pell-equation Möbius specialization: when `p^2 - N q^2 = (-1)^l` and `q ≠ 0`,
`(N + (p / q)^2) / (N - (p / q)^2) = 1 - (-1)^l * 2 * p^2`. -/
theorem pell_mobius_param {K : Type*} [Field K] {N p q : K} {l : ℕ}
    (hq : q ≠ 0) (hpell : p ^ 2 - N * q ^ 2 = (-1 : K) ^ l) :
    (N + (p / q) ^ 2) / (N - (p / q) ^ 2) = 1 - (-1 : K) ^ l * 2 * p ^ 2 := by
  have hNq : N * q ^ 2 = p ^ 2 - (-1 : K) ^ l := by linear_combination -hpell
  have hunit : ((-1 : K) ^ l) * ((-1 : K) ^ l) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hnum : N + (p / q) ^ 2 = (2 * p ^ 2 - (-1 : K) ^ l) / q ^ 2 := by
    field_simp [hq]
    linear_combination hNq
  have hden : N - (p / q) ^ 2 = -((-1 : K) ^ l) / q ^ 2 := by
    field_simp [hq]
    linear_combination hNq
  have hden_ne : (-1 : K) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  rw [hnum, hden, div_div_div_cancel_right₀ hq2_ne]
  field_simp [hden_ne]
  linear_combination 2 * p ^ 2 * hunit

/-- Concrete palindromic square-root witness for `\sqrt{2} = [1, \overline{2}]` (`l = 1`):
`p_0 = 1`, `q_0 = 1`, and `t_1 = 2`. -/
theorem isPalindromicSqrtPeriod_sqrt_two (R : Type*) [CommRing R] :
    let c : ℕ → R := fun n ↦ if n = 0 then 1 else 2
    IsPalindromicSqrtPeriod c 1 ∧
      convNum c 0 = 1 ∧ convDen c 0 = 1 ∧ periodTrace c 0 1 1 = 2 := by
  dsimp only
  set c : ℕ → R := fun n ↦ if n = 0 then 1 else 2
  have hpal : IsPalindromicSqrtPeriod c 1 := by
    refine ⟨le_rfl, fun i hi ↦ ?_, ?_, fun i hi1 hi2 ↦ by omega⟩
    · have hi1 : i ≠ 0 := by omega
      simp [c, hi1]
    · simp [c]
  refine ⟨hpal, by simp [c], by simp [c], ?_⟩
  rw [hpal.periodTrace_one_eq]
  simp [c]

/-- Concrete palindromic square-root witness for `\sqrt{3} = [1, \overline{1, 2}]` (`l = 2`):
`p_1 = 2`, `q_1 = 1`, and `t_1 = 4`. -/
theorem isPalindromicSqrtPeriod_sqrt_three (R : Type*) [CommRing R] :
    let c : ℕ → R := fun n ↦ if n = 0 then 1 else if n % 2 = 1 then 1 else 2
    IsPalindromicSqrtPeriod c 2 ∧
      convNum c 1 = 2 ∧ convDen c 1 = 1 ∧ periodTrace c 0 2 1 = 4 := by
  dsimp only
  set c : ℕ → R := fun n ↦ if n = 0 then 1 else if n % 2 = 1 then 1 else 2
  have hpal : IsPalindromicSqrtPeriod c 2 := by
    refine ⟨by omega, fun i hi ↦ ?_, ?_, fun i hi1 hi2 ↦ ?_⟩
    · have hi0 : i ≠ 0 := by omega
      have hmod : (i + 2) % 2 = i % 2 := Nat.add_mod_right i 2
      simp [c, hi0, hmod]
    · simp [c]
    · obtain rfl : i = 1 := by omega
      rfl
  have hc0 : c 0 = 1 := by simp [c]
  have hc1 : c 1 = 1 := by simp [c]
  have hp1 : convNum c 1 = 2 := by
    rw [convNum_succ, convNum_zero, convPrevNum_zero, hc0, hc1]
    ring
  have hq1 : convDen c 1 = 1 := by
    rw [convDen_succ, convDen_zero, convPrevDen_zero, hc1]
    ring
  refine ⟨hpal, hp1, hq1, ?_⟩
  rw [hpal.periodTrace_one_eq, show (2 : ℕ) - 1 = 1 from rfl, hp1]
  ring

end PositivityAndWitnesses

end GenContFract
