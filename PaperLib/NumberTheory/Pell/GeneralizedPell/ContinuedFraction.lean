module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Dynamics.Circle.ConvergentError
public import PaperLib.NumberTheory.Pell.GeneralizedPell.Basic

/-!
# Continued Fractions and Lagrange's Fundamental Pell Theorem

Develops the computable integer PQa algorithm for quadratic irrationals $(P_0 + \sqrt{D}) / Q_0$
and Lagrange's continued-fraction theorem for the fundamental Pell solution:

1. **Computable integer PQa algorithm and invariants**: `PaperLib.NumberTheory.Pell.pqaDigitInt`,
   `PaperLib.NumberTheory.Pell.PqaState`, `PaperLib.NumberTheory.Pell.pqaStep`,
   `PaperLib.NumberTheory.Pell.pqaSeqWith`, `PaperLib.NumberTheory.Pell.pqaRun`,
   `PaperLib.NumberTheory.Pell.pqaSeq`, `PaperLib.NumberTheory.Pell.pqaP`,
   `PaperLib.NumberTheory.Pell.pqaQ`, `PaperLib.NumberTheory.Pell.pqaDigit`,
   `PaperLib.NumberTheory.Pell.pqaG`, `PaperLib.NumberTheory.Pell.pqaB`, exact floor correctness
   (`PaperLib.NumberTheory.Pell.pqaDigitInt_eq_floor`), nonvanishing and divisibility invariants
   (`PaperLib.NumberTheory.Pell.pqaQ_ne_zero`, `PaperLib.NumberTheory.Pell.pqaQ_dvd`), norm and
   determinant invariants (`PaperLib.NumberTheory.Pell.pqa_norm_invariant`,
   `PaperLib.NumberTheory.Pell.pqa_det_invariant`), and bridges to `Dynamics.cfIter`,
   `GenContFract.cfNumSeqInt`, `GenContFract.cfDenSeq`, and
   `(GenContFract.of (Real.sqrt D)).convs` (`PaperLib.NumberTheory.Pell.pqa_conv_eq_div`).
2. **Lagrange's fundamental Pell theorem and finite certificates**: positive-$Q$ and period-$Q=1$
   structure for $\sqrt{D}$ (`PaperLib.NumberTheory.Pell.pqaQ_pos_of_zero_one`,
   `PaperLib.NumberTheory.Pell.pqaQ_eq_one_iff_pqaDigit_eq_two_mul`), rational approximation bound
   for $+1$ Pell solutions (`PaperLib.NumberTheory.Pell.abs_div_sub_sqrt_lt_of_solution₁`),
   `PaperLib.NumberTheory.Pell.lagrange_pell_fund_of_sqrt`,
   `PaperLib.NumberTheory.Pell.isFundamental_of_sqrtCFPeriod`, computable `Bool` certificate
   `PaperLib.NumberTheory.Pell.checkSqrtPeriod`, and the `D = 61` fundamental-solution theorem
   `PaperLib.NumberTheory.Pell.fundOne_sixty_one`.

## Main declarations

- `PaperLib.NumberTheory.Pell.pqaDigitInt`, `PaperLib.NumberTheory.Pell.pqaDigitInt_eq_floor`,
  `PaperLib.NumberTheory.Pell.pqaDigitInt_natSqrt_eq_floor`
- `PaperLib.NumberTheory.Pell.PqaState`, `PaperLib.NumberTheory.Pell.pqaStep`,
  `PaperLib.NumberTheory.Pell.pqaSeqWith`, `PaperLib.NumberTheory.Pell.pqaRun`,
  `PaperLib.NumberTheory.Pell.pqaSeq`, `PaperLib.NumberTheory.Pell.pqaP`,
  `PaperLib.NumberTheory.Pell.pqaQ`, `PaperLib.NumberTheory.Pell.pqaDigit`,
  `PaperLib.NumberTheory.Pell.pqaG`, `PaperLib.NumberTheory.Pell.pqaB`
- `PaperLib.NumberTheory.Pell.pqaQ_ne_zero`, `PaperLib.NumberTheory.Pell.pqaQ_dvd`,
  `PaperLib.NumberTheory.Pell.pqa_norm_invariant`, `PaperLib.NumberTheory.Pell.pqa_det_invariant`,
  `PaperLib.NumberTheory.Pell.pqa_cfIter_eq`, `PaperLib.NumberTheory.Pell.pqaG_eq_cfNumSeqInt`,
  `PaperLib.NumberTheory.Pell.pqaB_eq_cfDenSeq`, `PaperLib.NumberTheory.Pell.pqa_conv_eq_div`
- `PaperLib.NumberTheory.Pell.abs_div_sub_sqrt_lt_of_solution₁`,
  `PaperLib.NumberTheory.Pell.lagrange_pell_fund_of_sqrt`,
  `PaperLib.NumberTheory.Pell.isFundamental_of_sqrtCFPeriod`,
  `PaperLib.NumberTheory.Pell.checkSqrtPeriod`, `PaperLib.NumberTheory.Pell.sqrtPeriodFundPair`,
  `PaperLib.NumberTheory.Pell.isFundamental_of_checkSqrtPeriod`,
  `PaperLib.NumberTheory.Pell.fundOne_sixty_one`

## References

- M. J. Jacobson and H. C. Williams, *Solving the Pell Equation*, Springer, 2008
  (`doi:10.1007/978-0-387-84923-2`).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008 (`doi:10.1093/oso/9780199219858.001.0001`).
-/

public section

namespace PaperLib.NumberTheory.Pell

open _root_.Pell

section PqaComputation

/-- Integer floor $\lfloor (P + \sqrt{D}) / Q \rfloor$ computed from
$a_0 = \lfloor \sqrt{D} \rfloor$ via Euclidean integer division (`Int.ediv`). -/
@[expose] def pqaDigitInt (a₀ P Q : ℤ) : ℤ :=
  if 0 < Q then (P + a₀) / Q else -((P + a₀) / (-Q)) - 1

/-- Definitional formula for `PaperLib.NumberTheory.Pell.pqaDigitInt`. -/
lemma pqaDigitInt_def (a₀ P Q : ℤ) :
    pqaDigitInt a₀ P Q = if 0 < Q then (P + a₀) / Q else -((P + a₀) / (-Q)) - 1 := rfl

/-- When $D > 0$ is nonsquare, $a_0 = \lfloor \sqrt{D_{\mathrm{toNat}}} \rfloor$ satisfies
$a_0^2 < D < (a_0 + 1)^2$. -/
theorem natSqrt_sq_lt_and_lt_succ_sq {D : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) :
    (Nat.sqrt D.toNat : ℤ) ^ 2 < D ∧ D < ((Nat.sqrt D.toNat : ℤ) + 1) ^ 2 := by
  set n : ℕ := D.toNat
  have hn : (n : ℤ) = D := Int.toNat_of_nonneg hD.le
  have hle : (Nat.sqrt n : ℤ) ^ 2 ≤ D := by rw [← hn, sq]; exact_mod_cast Nat.sqrt_le n
  have hlt : D < ((Nat.sqrt n : ℤ) + 1) ^ 2 := by
    rw [← hn, sq]; exact_mod_cast Nat.lt_succ_sqrt n
  exact ⟨lt_of_le_of_ne hle fun h ↦ hnsq ⟨Nat.sqrt n, by rw [← h, sq]⟩, hlt⟩

/-- Uniqueness of `Nat.sqrt D.toNat` given $a_0^2 < D < (a_0 + 1)^2$. -/
theorem natSqrt_eq_of_sq_lt {D a₀ : ℤ} (ha₀ : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2) :
    (Nat.sqrt D.toNat : ℤ) = a₀ := by
  have ha₀_nn : 0 ≤ a₀ := by nlinarith [ha₀.1, ha₀.2]
  have hD_pos : 0 < D := lt_of_le_of_lt (sq_nonneg a₀) ha₀.1
  have ha₀_nat : (a₀.toNat : ℤ) = a₀ := Int.toNat_of_nonneg ha₀_nn
  have hD_nat : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD_pos.le
  have h1 : a₀.toNat * a₀.toNat < D.toNat := by
    zify; rw [ha₀_nat, hD_nat, ← sq]; exact ha₀.1
  have h2 : D.toNat < (a₀.toNat + 1) ^ 2 := by zify; rw [hD_nat, ha₀_nat]; exact ha₀.2
  have hsqrt : Nat.sqrt D.toNat = a₀.toNat :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr h2)) (Nat.le_sqrt.mpr h1.le)
  rw [hsqrt, ha₀_nat]

private lemma sqrt_strict_bounds_of_sq_lt {D a₀ : ℤ} (ha₀ : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2) :
    (a₀ : ℝ) < Real.sqrt D ∧ Real.sqrt D < (a₀ : ℝ) + 1 := by
  have ha₀_nn : 0 ≤ a₀ := by nlinarith [ha₀.1, ha₀.2]
  have hD_nn : (0 : ℝ) ≤ D := by exact_mod_cast le_trans (sq_nonneg a₀) ha₀.1.le
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt hD_nn
  have h1 : (a₀ : ℝ) ^ 2 < Real.sqrt D ^ 2 := by rw [hsq]; exact_mod_cast ha₀.1
  have h2 : Real.sqrt D ^ 2 < ((a₀ : ℝ) + 1) ^ 2 := by rw [hsq]; exact_mod_cast ha₀.2
  have ha₀R : (0 : ℝ) ≤ a₀ := by exact_mod_cast ha₀_nn
  have hsR : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma add_sqrt_div_bounds_of_pos {D a₀ P Q : ℤ}
    (hlo : (a₀ : ℝ) < Real.sqrt D) (hhi : Real.sqrt D < (a₀ : ℝ) + 1) (hQp : 0 < Q) :
    (((P + a₀) / Q : ℤ) : ℝ) < ((P : ℝ) + Real.sqrt D) / Q ∧
      ((P : ℝ) + Real.sqrt D) / Q < (((P + a₀) / Q : ℤ) : ℝ) + 1 := by
  set q : ℤ := (P + a₀) / Q
  set r : ℤ := (P + a₀) % Q
  have hdiv : Q * q + r = P + a₀ := Int.mul_ediv_add_emod (P + a₀) Q
  have hr0 : 0 ≤ r := Int.emod_nonneg (P + a₀) hQp.ne'
  have hrQ : r < Q := Int.emod_lt_of_pos (P + a₀) hQp
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQp
  have h1 : (Q : ℝ) * q ≤ P + a₀ := by exact_mod_cast (by linarith : Q * q ≤ P + a₀)
  have h2 : (P : ℝ) + a₀ + 1 ≤ Q * (q + 1) := by
    exact_mod_cast (by linarith : P + a₀ + 1 ≤ Q * (q + 1))
  exact ⟨(lt_div_iff₀ hQR).mpr (by nlinarith), (div_lt_iff₀ hQR).mpr (by nlinarith)⟩

/-- Exact floor theorem for `PaperLib.NumberTheory.Pell.pqaDigitInt`: whenever
$a_0^2 < D < (a_0 + 1)^2$ and $Q \ne 0$,
`pqaDigitInt a₀ P Q = ⌊((P : ℝ) + Real.sqrt D) / Q⌋`. -/
theorem pqaDigitInt_eq_floor {D a₀ P Q : ℤ} (ha₀ : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2)
    (hQ : Q ≠ 0) :
    pqaDigitInt a₀ P Q = ⌊((P : ℝ) + Real.sqrt D) / Q⌋ := by
  obtain ⟨hlo, hhi⟩ := sqrt_strict_bounds_of_sq_lt ha₀
  rw [pqaDigitInt_def]
  split_ifs with hQp
  · obtain ⟨h1, h2⟩ := add_sqrt_div_bounds_of_pos (P := P) hlo hhi hQp
    exact (Int.floor_eq_iff.mpr ⟨h1.le, h2⟩).symm
  · have hQp' : 0 < -Q := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hQp) hQ)
    obtain ⟨h1, h2⟩ := add_sqrt_div_bounds_of_pos (P := P) hlo hhi hQp'
    have hneg_eq : ((P : ℝ) + Real.sqrt D) / Q =
        -(((P : ℝ) + Real.sqrt D) / ((-Q : ℤ) : ℝ)) := by
      rw [Int.cast_neg, div_neg, neg_neg]
    symm; rw [Int.floor_eq_iff, hneg_eq]
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- Specialization of `PaperLib.NumberTheory.Pell.pqaDigitInt_eq_floor` at
$a_0 = \lfloor \sqrt{D_{\mathrm{toNat}}} \rfloor$ for nonsquare $D > 0$ and $Q \ne 0$. -/
theorem pqaDigitInt_natSqrt_eq_floor {D P Q : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D)
    (hQ : Q ≠ 0) :
    pqaDigitInt (Nat.sqrt D.toNat) P Q = ⌊((P : ℝ) + Real.sqrt D) / Q⌋ :=
  pqaDigitInt_eq_floor (natSqrt_sq_lt_and_lt_succ_sq hD hnsq) hQ

/-- State record of the integer PQa algorithm for $(P_0 + \sqrt{D}) / Q_0$ at step $n$, holding
$(P_n, Q_n)$, current convergent pair $(G_{n-1}, B_{n-1})$, and previous pair
$(G_{n-2}, B_{n-2})$. -/
@[ext]
structure PqaState where
  /-- Current numerator integer $P_n$. -/
  P : ℤ
  /-- Current denominator integer $Q_n$. -/
  Q : ℤ
  /-- Current PQa numerator $G_{n-1}$ (initialized to $G_{-1} = Q_0$). -/
  G : ℤ
  /-- Current PQa denominator $B_{n-1}$ (initialized to $B_{-1} = 0$). -/
  B : ℤ
  /-- Previous PQa numerator $G_{n-2}$ (initialized to $G_{-2} = -P_0$). -/
  Gprev : ℤ
  /-- Previous PQa denominator $B_{n-2}$ (initialized to $B_{-2} = 1$). -/
  Bprev : ℤ
  deriving DecidableEq

/-- Single transition step of the integer PQa algorithm for discriminant $D$ and floor
$a_0 = \lfloor \sqrt{D} \rfloor$. -/
@[expose] def pqaStep (D a₀ : ℤ) (st : PqaState) : PqaState :=
  let a := pqaDigitInt a₀ st.P st.Q
  let P' := a * st.Q - st.P
  ⟨P', (D - P' ^ 2) / st.Q, a * st.G + st.Gprev, a * st.B + st.Bprev, st.G, st.B⟩

/-- Definitional formula for `PaperLib.NumberTheory.Pell.pqaStep`. -/
lemma pqaStep_def (D a₀ : ℤ) (st : PqaState) :
    pqaStep D a₀ st =
      let a := pqaDigitInt a₀ st.P st.Q
      let P' := a * st.Q - st.P
      ⟨P', (D - P' ^ 2) / st.Q, a * st.G + st.Gprev, a * st.B + st.Bprev, st.G, st.B⟩ := rfl

@[simp, grind =] lemma pqaStep_P (D a₀ : ℤ) (st : PqaState) :
    (pqaStep D a₀ st).P = pqaDigitInt a₀ st.P st.Q * st.Q - st.P := rfl

@[simp, grind =] lemma pqaStep_Q (D a₀ : ℤ) (st : PqaState) :
    (pqaStep D a₀ st).Q = (D - (pqaDigitInt a₀ st.P st.Q * st.Q - st.P) ^ 2) / st.Q := rfl

@[simp, grind =] lemma pqaStep_G (D a₀ : ℤ) (st : PqaState) :
    (pqaStep D a₀ st).G = pqaDigitInt a₀ st.P st.Q * st.G + st.Gprev := rfl

@[simp, grind =] lemma pqaStep_B (D a₀ : ℤ) (st : PqaState) :
    (pqaStep D a₀ st).B = pqaDigitInt a₀ st.P st.Q * st.B + st.Bprev := rfl

@[simp, grind =] lemma pqaStep_Gprev (D a₀ : ℤ) (st : PqaState) :
    (pqaStep D a₀ st).Gprev = st.G := rfl

@[simp, grind =] lemma pqaStep_Bprev (D a₀ : ℤ) (st : PqaState) :
    (pqaStep D a₀ st).Bprev = st.B := rfl

/-- Parameterized PQa state sequence using an explicit integer root approximation $a_0$. -/
@[expose] def pqaSeqWith (D a₀ P₀ Q₀ : ℤ) : ℕ → PqaState
  | 0 => ⟨P₀, Q₀, Q₀, 0, -P₀, 1⟩
  | n + 1 => pqaStep D a₀ (pqaSeqWith D a₀ P₀ Q₀ n)

/-- Definitional formula for `PaperLib.NumberTheory.Pell.pqaSeqWith`. -/
lemma pqaSeqWith_def (D a₀ P₀ Q₀ : ℤ) (n : ℕ) :
    pqaSeqWith D a₀ P₀ Q₀ n =
      match n with
      | 0 => ⟨P₀, Q₀, Q₀, 0, -P₀, 1⟩
      | k + 1 => pqaStep D a₀ (pqaSeqWith D a₀ P₀ Q₀ k) := by cases n <;> rfl

@[simp, grind =] lemma pqaSeqWith_zero (D a₀ P₀ Q₀ : ℤ) :
    pqaSeqWith D a₀ P₀ Q₀ 0 = ⟨P₀, Q₀, Q₀, 0, -P₀, 1⟩ := rfl

@[simp, grind =] lemma pqaSeqWith_succ (D a₀ P₀ Q₀ : ℤ) (n : ℕ) :
    pqaSeqWith D a₀ P₀ Q₀ (n + 1) = pqaStep D a₀ (pqaSeqWith D a₀ P₀ Q₀ n) := rfl

/-- Iterated PQa runner advancing a state `st` by `n` steps, useful for chunked kernel
evaluation. -/
@[expose] def pqaRun (D a₀ : ℤ) : ℕ → PqaState → PqaState
  | 0, st => st
  | n + 1, st => pqaRun D a₀ n (pqaStep D a₀ st)

/-- Definitional formula for `PaperLib.NumberTheory.Pell.pqaRun`. -/
lemma pqaRun_def (D a₀ : ℤ) (n : ℕ) (st : PqaState) :
    pqaRun D a₀ n st = match n with
      | 0 => st
      | k + 1 => pqaRun D a₀ k (pqaStep D a₀ st) := by cases n <;> rfl

/-- Additive composition law for `PaperLib.NumberTheory.Pell.pqaRun`. -/
theorem pqaRun_add (D a₀ : ℤ) (a b : ℕ) (st : PqaState) :
    pqaRun D a₀ (a + b) st = pqaRun D a₀ b (pqaRun D a₀ a st) := by
  induction a generalizing st with
  | zero => simp [pqaRun]
  | succ a ih => simpa [pqaRun, Nat.succ_add] using ih (pqaStep D a₀ st)

/-- Equivalence between `PaperLib.NumberTheory.Pell.pqaRun` from the initial state and
`PaperLib.NumberTheory.Pell.pqaSeqWith`. -/
theorem pqaRun_eq_pqaSeqWith (D a₀ P₀ Q₀ : ℤ) (n : ℕ) :
    pqaRun D a₀ n ⟨P₀, Q₀, Q₀, 0, -P₀, 1⟩ = pqaSeqWith D a₀ P₀ Q₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pqaRun_add D a₀ n 1, ih]; rfl

/-- Canonical computable PQa state sequence for $(P_0 + \sqrt{D}) / Q_0$ using
$a_0 = \lfloor \sqrt{D_{\mathrm{toNat}}} \rfloor$. -/
@[expose] def pqaSeq (D P₀ Q₀ : ℤ) : ℕ → PqaState := pqaSeqWith D (Nat.sqrt D.toNat) P₀ Q₀

/-- Definitional formula for `PaperLib.NumberTheory.Pell.pqaSeq`. -/
lemma pqaSeq_def (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaSeq D P₀ Q₀ n = pqaSeqWith D (Nat.sqrt D.toNat) P₀ Q₀ n := rfl

@[simp, grind =] lemma pqaSeq_zero (D P₀ Q₀ : ℤ) :
    pqaSeq D P₀ Q₀ 0 = ⟨P₀, Q₀, Q₀, 0, -P₀, 1⟩ := rfl

@[simp, grind =] lemma pqaSeq_succ (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaSeq D P₀ Q₀ (n + 1) = pqaStep D (Nat.sqrt D.toNat) (pqaSeq D P₀ Q₀ n) := rfl

/-- Identification of `PaperLib.NumberTheory.Pell.pqaSeqWith` and
`PaperLib.NumberTheory.Pell.pqaSeq` when $a_0^2 < D < (a_0 + 1)^2$. -/
theorem pqaSeqWith_eq_pqaSeq {D a₀ : ℤ} (ha₀ : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2) (P₀ Q₀ : ℤ)
    (n : ℕ) : pqaSeqWith D a₀ P₀ Q₀ n = pqaSeq D P₀ Q₀ n := by
  rw [pqaSeq, natSqrt_eq_of_sq_lt ha₀]

/-- The $n$-th PQa numerator integer $P_n$. -/
@[expose] def pqaP (D P₀ Q₀ : ℤ) (n : ℕ) : ℤ := (pqaSeq D P₀ Q₀ n).P

/-- The $n$-th PQa denominator integer $Q_n$. -/
@[expose] def pqaQ (D P₀ Q₀ : ℤ) (n : ℕ) : ℤ := (pqaSeq D P₀ Q₀ n).Q

/-- The $n$-th PQa partial quotient $a_n$. -/
@[expose] def pqaDigit (D P₀ Q₀ : ℤ) (n : ℕ) : ℤ :=
  pqaDigitInt (Nat.sqrt D.toNat) (pqaP D P₀ Q₀ n) (pqaQ D P₀ Q₀ n)

/-- The $n$-th PQa convergent numerator $G_n = (pqaSeq\, D\, P_0\, Q_0\, (n + 1)).G$. -/
@[expose] def pqaG (D P₀ Q₀ : ℤ) (n : ℕ) : ℤ := (pqaSeq D P₀ Q₀ (n + 1)).G

/-- The $n$-th PQa convergent denominator $B_n = (pqaSeq\, D\, P_0\, Q_0\, (n + 1)).B$. -/
@[expose] def pqaB (D P₀ Q₀ : ℤ) (n : ℕ) : ℤ := (pqaSeq D P₀ Q₀ (n + 1)).B

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.pqaP`. -/
lemma pqaP_def (D P₀ Q₀ : ℤ) (n : ℕ) : pqaP D P₀ Q₀ n = (pqaSeq D P₀ Q₀ n).P := rfl

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.pqaQ`. -/
lemma pqaQ_def (D P₀ Q₀ : ℤ) (n : ℕ) : pqaQ D P₀ Q₀ n = (pqaSeq D P₀ Q₀ n).Q := rfl

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.pqaDigit`. -/
lemma pqaDigit_def (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaDigit D P₀ Q₀ n = pqaDigitInt (Nat.sqrt D.toNat) (pqaP D P₀ Q₀ n) (pqaQ D P₀ Q₀ n) := rfl

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.pqaG`. -/
lemma pqaG_def (D P₀ Q₀ : ℤ) (n : ℕ) : pqaG D P₀ Q₀ n = (pqaSeq D P₀ Q₀ (n + 1)).G := rfl

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.pqaB`. -/
lemma pqaB_def (D P₀ Q₀ : ℤ) (n : ℕ) : pqaB D P₀ Q₀ n = (pqaSeq D P₀ Q₀ (n + 1)).B := rfl

@[simp, grind =] lemma pqaP_zero (D P₀ Q₀ : ℤ) : pqaP D P₀ Q₀ 0 = P₀ := rfl

@[simp, grind =] lemma pqaQ_zero (D P₀ Q₀ : ℤ) : pqaQ D P₀ Q₀ 0 = Q₀ := rfl

@[simp, grind =] lemma pqaP_succ (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaP D P₀ Q₀ (n + 1) = pqaDigit D P₀ Q₀ n * pqaQ D P₀ Q₀ n - pqaP D P₀ Q₀ n := rfl

@[simp, grind =] lemma pqaQ_succ (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaQ D P₀ Q₀ (n + 1) = (D - pqaP D P₀ Q₀ (n + 1) ^ 2) / pqaQ D P₀ Q₀ n := rfl

@[simp, grind =] lemma pqaG_zero (D P₀ Q₀ : ℤ) :
    pqaG D P₀ Q₀ 0 = pqaDigit D P₀ Q₀ 0 * Q₀ - P₀ := by
  simp [pqaG_def, pqaDigit_def, pqaP_def, pqaQ_def]; ring

@[simp, grind =] lemma pqaB_zero (D P₀ Q₀ : ℤ) : pqaB D P₀ Q₀ 0 = 1 := by simp [pqaB_def]

@[simp, grind =] lemma pqaG_one (D P₀ Q₀ : ℤ) :
    pqaG D P₀ Q₀ 1 = pqaDigit D P₀ Q₀ 1 * pqaG D P₀ Q₀ 0 + Q₀ := by
  simp [pqaG_def, pqaDigit_def, pqaP_def, pqaQ_def]

@[simp, grind =] lemma pqaB_one (D P₀ Q₀ : ℤ) :
    pqaB D P₀ Q₀ 1 = pqaDigit D P₀ Q₀ 1 := by
  simp [pqaB_def, pqaDigit_def, pqaP_def, pqaQ_def]

@[simp, grind =] lemma pqaG_add_two (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaG D P₀ Q₀ (n + 2) = pqaDigit D P₀ Q₀ (n + 2) * pqaG D P₀ Q₀ (n + 1) + pqaG D P₀ Q₀ n :=
  rfl

@[simp, grind =] lemma pqaB_add_two (D P₀ Q₀ : ℤ) (n : ℕ) :
    pqaB D P₀ Q₀ (n + 2) = pqaDigit D P₀ Q₀ (n + 2) * pqaB D P₀ Q₀ (n + 1) + pqaB D P₀ Q₀ n :=
  rfl

section Invariants

private lemma pqaQ_ne_zero_and_dvd_aux {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) :
    ∀ n : ℕ, pqaQ D P₀ Q₀ n ≠ 0 ∧ pqaQ D P₀ Q₀ n ∣ D - pqaP D P₀ Q₀ n ^ 2
  | 0 => ⟨hQ₀, hdvd₀⟩
  | n + 1 => by
    obtain ⟨_, k, hk⟩ := pqaQ_ne_zero_and_dvd_aux hnsq hQ₀ hdvd₀ n
    have hdvd' : pqaQ D P₀ Q₀ n ∣ D - pqaP D P₀ Q₀ (n + 1) ^ 2 := by
      refine ⟨k + pqaDigit D P₀ Q₀ n *
          (2 * pqaP D P₀ Q₀ n - pqaDigit D P₀ Q₀ n * pqaQ D P₀ Q₀ n), ?_⟩
      rw [pqaP_succ]; linear_combination hk
    have hmul : pqaQ D P₀ Q₀ n * pqaQ D P₀ Q₀ (n + 1) = D - pqaP D P₀ Q₀ (n + 1) ^ 2 := by
      rw [pqaQ_succ]; exact Int.mul_ediv_cancel' hdvd'
    have hne : pqaQ D P₀ Q₀ (n + 1) ≠ 0 := fun h0 ↦
      hnsq ⟨pqaP D P₀ Q₀ (n + 1), by rw [h0, mul_zero] at hmul; linear_combination -hmul⟩
    exact ⟨hne, ⟨pqaQ D P₀ Q₀ n, by rw [← hmul, mul_comm]⟩⟩

/-- Every PQa denominator $Q_n$ is nonzero when $D$ is nonsquare, $Q_0 \ne 0$, and
$Q_0 \mid D - P_0^2$. -/
theorem pqaQ_ne_zero {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) : pqaQ D P₀ Q₀ n ≠ 0 :=
  (pqaQ_ne_zero_and_dvd_aux hnsq hQ₀ hdvd₀ n).1

/-- Every PQa denominator $Q_n$ divides $D - P_n^2$ when $D$ is nonsquare, $Q_0 \ne 0$, and
$Q_0 \mid D - P_0^2$. -/
theorem pqaQ_dvd {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) : pqaQ D P₀ Q₀ n ∣ D - pqaP D P₀ Q₀ n ^ 2 :=
  (pqaQ_ne_zero_and_dvd_aux hnsq hQ₀ hdvd₀ n).2

/-- Exact product identity $Q_n Q_{n+1} = D - P_{n+1}^2$ along the PQa iteration. -/
theorem pqaQ_mul_pqaQ_succ {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) :
    pqaQ D P₀ Q₀ n * pqaQ D P₀ Q₀ (n + 1) = D - pqaP D P₀ Q₀ (n + 1) ^ 2 := by
  obtain ⟨k, hk⟩ := pqaQ_dvd hnsq hQ₀ hdvd₀ n
  have hdvd' : pqaQ D P₀ Q₀ n ∣ D - pqaP D P₀ Q₀ (n + 1) ^ 2 := by
    refine ⟨k + pqaDigit D P₀ Q₀ n *
        (2 * pqaP D P₀ Q₀ n - pqaDigit D P₀ Q₀ n * pqaQ D P₀ Q₀ n), ?_⟩
    rw [pqaP_succ]; linear_combination hk
  rw [pqaQ_succ]; exact Int.mul_ediv_cancel' hdvd'

private def pqaQPrev (D P₀ Q₀ : ℤ) : ℕ → ℤ
  | 0 => (D - P₀ ^ 2) / Q₀
  | k + 1 => pqaQ D P₀ Q₀ k

private lemma pqa_norm_state_full {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) :
    ∀ n : ℕ,
      let st := pqaSeq D P₀ Q₀ n
      st.G ^ 2 - D * st.B ^ 2 = (-1) ^ n * Q₀ * st.Q ∧
      st.G * st.Gprev - D * st.B * st.Bprev = -((-1) ^ n) * Q₀ * st.P ∧
      st.Gprev ^ 2 - D * st.Bprev ^ 2 = -((-1) ^ n) * Q₀ * pqaQPrev D P₀ Q₀ n
  | 0 => by
    have hmul : Q₀ * pqaQPrev D P₀ Q₀ 0 = D - P₀ ^ 2 := Int.mul_ediv_cancel' hdvd₀
    simp only [pqaSeq_zero, pow_zero, one_mul]
    exact ⟨by ring, by ring, by linear_combination hmul⟩
  | n + 1 => by
    obtain ⟨ih1, ih2, ih3⟩ := pqa_norm_state_full hnsq hQ₀ hdvd₀ n
    dsimp only at ih1 ih2 ih3 ⊢
    set st := pqaSeq D P₀ Q₀ n; set a := pqaDigit D P₀ Q₀ n
    have hmul_prev : st.Q * pqaQPrev D P₀ Q₀ n = D - st.P ^ 2 := by
      cases n with
      | zero => exact Int.mul_ediv_cancel' hdvd₀
      | succ k => rw [pqaQPrev, mul_comm]; exact pqaQ_mul_pqaQ_succ hnsq hQ₀ hdvd₀ k
    have hmul_next : st.Q * (pqaSeq D P₀ Q₀ (n + 1)).Q = D - (pqaSeq D P₀ Q₀ (n + 1)).P ^ 2 :=
      pqaQ_mul_pqaQ_succ hnsq hQ₀ hdvd₀ n
    have hQ_rel : a ^ 2 * st.Q - 2 * a * st.P - pqaQPrev D P₀ Q₀ n =
        -(pqaSeq D P₀ Q₀ (n + 1)).Q := by
      refine mul_left_cancel₀ (pqaQ_ne_zero hnsq hQ₀ hdvd₀ n) ?_
      change st.Q * (a ^ 2 * st.Q - 2 * a * st.P - pqaQPrev D P₀ Q₀ n) =
        st.Q * -(pqaSeq D P₀ Q₀ (n + 1)).Q
      rw [mul_neg]
      have h1 : st.Q * (pqaSeq D P₀ Q₀ (n + 1)).Q = D - (a * st.Q - st.P) ^ 2 := hmul_next
      linear_combination -hmul_prev + h1
    refine ⟨?_, ?_, ?_⟩
    · change (a * st.G + st.Gprev) ^ 2 - D * (a * st.B + st.Bprev) ^ 2 = _
      have hid : (a * st.G + st.Gprev) ^ 2 - D * (a * st.B + st.Bprev) ^ 2 =
          a ^ 2 * (st.G ^ 2 - D * st.B ^ 2) + 2 * a * (st.G * st.Gprev - D * st.B * st.Bprev) +
            (st.Gprev ^ 2 - D * st.Bprev ^ 2) := by ring
      rw [hid, ih1, ih2, ih3, pow_succ]; linear_combination (-1) ^ n * Q₀ * hQ_rel
    · change (a * st.G + st.Gprev) * st.G - D * (a * st.B + st.Bprev) * st.B =
        -((-1) ^ (n + 1)) * Q₀ * (a * st.Q - st.P)
      have hid : (a * st.G + st.Gprev) * st.G - D * (a * st.B + st.Bprev) * st.B =
          a * (st.G ^ 2 - D * st.B ^ 2) + (st.G * st.Gprev - D * st.B * st.Bprev) := by ring
      rw [hid, ih1, ih2, pow_succ]; ring
    · change st.G ^ 2 - D * st.B ^ 2 = -((-1) ^ (n + 1)) * Q₀ * st.Q
      rw [ih1, pow_succ]; ring

/-- Fundamental PQa norm invariants in state form (`pqaSeq D P₀ Q₀ (n + 1)`):
$G_n^2 - D B_n^2 = (-1)^{n+1} Q_0 Q_{n+1}$ and
$G_n G_{n-1} - D B_n B_{n-1} = (-1)^n Q_0 P_{n+1}$. -/
theorem pqa_norm_invariant_state {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) :
    (pqaSeq D P₀ Q₀ (n + 1)).G ^ 2 - D * (pqaSeq D P₀ Q₀ (n + 1)).B ^ 2 =
      (-1) ^ (n + 1) * Q₀ * (pqaSeq D P₀ Q₀ (n + 1)).Q ∧
    (pqaSeq D P₀ Q₀ (n + 1)).G * (pqaSeq D P₀ Q₀ (n + 1)).Gprev -
        D * (pqaSeq D P₀ Q₀ (n + 1)).B * (pqaSeq D P₀ Q₀ (n + 1)).Bprev =
      (-1) ^ n * Q₀ * (pqaSeq D P₀ Q₀ (n + 1)).P := by
  obtain ⟨h1, h2, -⟩ := pqa_norm_state_full hnsq hQ₀ hdvd₀ (n + 1)
  exact ⟨h1, by simpa [pow_succ] using h2⟩

/-- Fundamental PQa norm invariants in sequence form:
$G_n^2 - D B_n^2 = (-1)^{n+1} Q_0 Q_{n+1}$ and
$G_n G_{n-1} - D B_n B_{n-1} = (-1)^n Q_0 P_{n+1}$. -/
theorem pqa_norm_invariant {D P₀ Q₀ : ℤ} (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) :
    pqaG D P₀ Q₀ n ^ 2 - D * pqaB D P₀ Q₀ n ^ 2 =
      (-1) ^ (n + 1) * Q₀ * pqaQ D P₀ Q₀ (n + 1) ∧
    pqaG D P₀ Q₀ n * (pqaSeq D P₀ Q₀ n).G - D * pqaB D P₀ Q₀ n * (pqaSeq D P₀ Q₀ n).B =
      (-1) ^ n * Q₀ * pqaP D P₀ Q₀ (n + 1) :=
  pqa_norm_invariant_state hnsq hQ₀ hdvd₀ n

/-- Determinant invariant $G_{n-1} B_{n-2} - G_{n-2} B_{n-1} = (-1)^n Q_0$ on
`pqaSeq D P₀ Q₀ n`. -/
theorem pqa_det_invariant (D P₀ Q₀ : ℤ) :
    ∀ n : ℕ,
      (pqaSeq D P₀ Q₀ n).G * (pqaSeq D P₀ Q₀ n).Bprev -
        (pqaSeq D P₀ Q₀ n).Gprev * (pqaSeq D P₀ Q₀ n).B = (-1) ^ n * Q₀
  | 0 => by simp
  | n + 1 => by
    have ih := pqa_det_invariant D P₀ Q₀ n
    rw [pqaSeq_succ, pqaStep_G, pqaStep_B, pqaStep_Gprev, pqaStep_Bprev, pow_succ]
    linear_combination -ih

private lemma irrational_add_sqrt_div {D P Q : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D)
    (hQ : Q ≠ 0) : Irrational (((P : ℝ) + Real.sqrt D) / Q) := by
  intro ⟨q, hq⟩
  have hQr : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hsqrt : Real.sqrt D = ((Q : ℚ) * q - P : ℚ) := by
    push_cast
    have hmul : (P : ℝ) + Real.sqrt D = (Q : ℝ) * q := by
      calc (P : ℝ) + Real.sqrt D = (((P : ℝ) + Real.sqrt D) / Q) * Q := by field_simp [hQr]
        _ = (q : ℝ) * Q := by rw [hq]
        _ = (Q : ℝ) * q := mul_comm _ _
    linarith
  exact ((irrational_sqrt_intCast_iff_of_nonneg hD.le).mpr hnsq) ⟨_, hsqrt.symm⟩

/-- Exact identification of `Dynamics.cfIter (((P₀ : ℝ) + Real.sqrt D) / Q₀) n` with
`((pqaP D P₀ Q₀ n : ℝ) + Real.sqrt D) / pqaQ D P₀ Q₀ n`. -/
theorem pqa_cfIter_eq {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) :
    ∀ n : ℕ,
      Dynamics.cfIter (((P₀ : ℝ) + Real.sqrt D) / Q₀) n =
        ((pqaP D P₀ Q₀ n : ℝ) + Real.sqrt D) / pqaQ D P₀ Q₀ n
  | 0 => by simp
  | n + 1 => by
    have ih := pqa_cfIter_eq hD hnsq hQ₀ hdvd₀ n
    have hQn := pqaQ_ne_zero hnsq hQ₀ hdvd₀ n
    have hQn1 := pqaQ_ne_zero hnsq hQ₀ hdvd₀ (n + 1)
    have hmul := pqaQ_mul_pqaQ_succ hnsq hQ₀ hdvd₀ n
    have hdig : pqaDigit D P₀ Q₀ n = ⌊Dynamics.cfIter (((P₀ : ℝ) + Real.sqrt D) / Q₀) n⌋ := by
      rw [ih, pqaDigit_def]; exact pqaDigitInt_natSqrt_eq_floor hD hnsq hQn
    have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
    have hdiff_ne : Real.sqrt D - pqaP D P₀ Q₀ (n + 1) ≠ 0 := fun h0 ↦
      hnsq ⟨pqaP D P₀ Q₀ (n + 1), by
        exact_mod_cast (by linear_combination -hsq + (Real.sqrt D + pqaP D P₀ Q₀ (n + 1)) * h0 :
          (D : ℝ) = (pqaP D P₀ Q₀ (n + 1) : ℝ) * pqaP D P₀ Q₀ (n + 1))⟩
    have hQr : (pqaQ D P₀ Q₀ n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQn
    have hQ1r : (pqaQ D P₀ Q₀ (n + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQn1
    have hmulR : (pqaQ D P₀ Q₀ n : ℝ) * pqaQ D P₀ Q₀ (n + 1) =
        D - (pqaP D P₀ Q₀ (n + 1) : ℝ) ^ 2 := by exact_mod_cast hmul
    have hfr : Int.fract (Dynamics.cfIter (((P₀ : ℝ) + Real.sqrt D) / Q₀) n) =
        (Real.sqrt D - pqaP D P₀ Q₀ (n + 1)) / pqaQ D P₀ Q₀ n := by
      rw [Int.fract, ← hdig, ih, pqaP_succ]; push_cast; field_simp [hQr]; ring
    rw [Dynamics.cfIter_succ, hfr, inv_div]; field_simp [hdiff_ne, hQ1r]
    rw [show (Real.sqrt D - pqaP D P₀ Q₀ (n + 1)) * ((pqaP D P₀ Q₀ (n + 1) : ℝ) + Real.sqrt D) =
        Real.sqrt D ^ 2 - (pqaP D P₀ Q₀ (n + 1) : ℝ) ^ 2 by ring, hsq, ← hmulR]

/-- Exact identification of `PaperLib.NumberTheory.Pell.pqaDigit D P₀ Q₀ n` with
`Dynamics.cfPartQuot`. -/
theorem pqaDigit_eq_cfPartQuot {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) :
    pqaDigit D P₀ Q₀ n = Dynamics.cfPartQuot (((P₀ : ℝ) + Real.sqrt D) / Q₀) n := by
  rw [Dynamics.cfPartQuot_def, pqa_cfIter_eq hD hnsq hQ₀ hdvd₀ n, pqaDigit_def]
  exact pqaDigitInt_natSqrt_eq_floor hD hnsq (pqaQ_ne_zero hnsq hQ₀ hdvd₀ n)

/-- Exact identification of `PaperLib.NumberTheory.Pell.pqaB D P₀ Q₀ n` with
`Dynamics.convDen`. -/
theorem pqaB_eq_convDen {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) :
    ∀ n : ℕ, pqaB D P₀ Q₀ n = (Dynamics.convDen (((P₀ : ℝ) + Real.sqrt D) / Q₀) n : ℤ)
  | 0 => by simp
  | 1 => by
    have h1 := Dynamics.one_le_cfPartQuot_succ (irrational_add_sqrt_div (P := P₀) hD hnsq hQ₀) 0
    have hd := pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ 1
    rw [pqaB_one, Dynamics.convDen_one, Dynamics.cfPartQuotNat_def, hd,
      Int.toNat_of_nonneg (zero_le_one.trans h1)]
  | n + 2 => by
    have h1 :=
      Dynamics.one_le_cfPartQuot_succ (irrational_add_sqrt_div (P := P₀) hD hnsq hQ₀) (n + 1)
    have hd := pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ (n + 2)
    rw [pqaB_add_two, Dynamics.convDen_add_two, Nat.cast_add, Nat.cast_mul,
      Dynamics.cfPartQuotNat_def,
      Int.toNat_of_nonneg (by rw [show n + 2 = n + 1 + 1 by omega]; linarith), ← hd,
      pqaB_eq_convDen hD hnsq hQ₀ hdvd₀ (n + 1), pqaB_eq_convDen hD hnsq hQ₀ hdvd₀ n]

/-- Exact linear relation `pqaG D P₀ Q₀ n = Q₀ * convNum ξ n - P₀ * convDen ξ n`. -/
theorem pqaG_eq_convNum_sub {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) :
    ∀ n : ℕ,
      pqaG D P₀ Q₀ n =
        Q₀ * PaperLib.Dynamics.convNum (((P₀ : ℝ) + Real.sqrt D) / Q₀) n -
          P₀ * (Dynamics.convDen (((P₀ : ℝ) + Real.sqrt D) / Q₀) n : ℤ)
  | 0 => by
    rw [pqaG_zero, PaperLib.Dynamics.convNum_zero, Dynamics.convDen_zero,
      pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ 0]
    simp [mul_comm]
  | 1 => by
    have h1 := Dynamics.one_le_cfPartQuot_succ (irrational_add_sqrt_div (P := P₀) hD hnsq hQ₀) 0
    rw [Nat.zero_add, ← pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ 1] at h1
    rw [pqaG_one, pqaG_zero, PaperLib.Dynamics.convNum_one, Dynamics.convDen_one,
      Dynamics.cfPartQuotNat_def, ← pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ 0,
      ← pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ 1, Int.toNat_of_nonneg (by omega)]
    ring
  | n + 2 => by
    have h1 :=
      Dynamics.one_le_cfPartQuot_succ (irrational_add_sqrt_div (P := P₀) hD hnsq hQ₀) (n + 1)
    rw [show n + 1 + 1 = n + 2 by omega, ← pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ (n + 2)] at h1
    rw [pqaG_add_two, pqaG_eq_convNum_sub hD hnsq hQ₀ hdvd₀ (n + 1),
      pqaG_eq_convNum_sub hD hnsq hQ₀ hdvd₀ n, PaperLib.Dynamics.convNum_add_two,
      Dynamics.convDen_add_two, pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ (n + 2)]
    push_cast [Dynamics.cfPartQuotNat_def]
    rw [Int.toNat_of_nonneg (by rw [← pqaDigit_eq_cfPartQuot hD hnsq hQ₀ hdvd₀ (n + 2)]; omega)]
    ring

private lemma cfDigit_fract_eq_cfPartQuotNat (α : ℝ) (k : ℕ) :
    GenContFract.cfDigit (Int.fract α) (k + 1) = Dynamics.cfPartQuotNat α (k + 1) := by
  rw [GenContFract.cfDigit_succ, Dynamics.cfPartQuotNat_succ]

/-- For $P_0 = 0, Q_0 = 1$, `pqaG D 0 1 n` coincides with `GenContFract.cfNumSeqInt`. -/
theorem pqaG_eq_cfNumSeqInt {D : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) :
    ∀ n : ℕ,
      pqaG D 0 1 n =
        GenContFract.cfNumSeqInt ⌊Real.sqrt D⌋ (GenContFract.cfDigit (Int.fract (Real.sqrt D))) n
  | 0 => by
    simpa [PaperLib.Dynamics.convNum_zero, Dynamics.cfPartQuot_zero] using
      pqaG_eq_convNum_sub (P₀ := 0) (Q₀ := 1) hD hnsq one_ne_zero (one_dvd _) 0
  | 1 => by
    have hξ : Irrational (Real.sqrt D) := by
      simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD hnsq one_ne_zero
    have hpos := Dynamics.one_le_cfPartQuot_succ hξ 0
    have h1 := pqaG_eq_convNum_sub (P₀ := 0) (Q₀ := 1) hD hnsq one_ne_zero (one_dvd _) 1
    simp only [Int.cast_zero, zero_add, Int.cast_one, div_one, one_mul, zero_mul, sub_zero,
      PaperLib.Dynamics.convNum_one, Dynamics.cfPartQuot_zero] at h1
    rw [h1, GenContFract.cfNumSeqInt_one, cfDigit_fract_eq_cfPartQuotNat,
      Dynamics.cfPartQuotNat_def, Int.toNat_of_nonneg (zero_le_one.trans hpos), mul_comm]
  | n + 2 => by
    have hξ : Irrational (Real.sqrt D) := by
      simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD hnsq one_ne_zero
    have hpos := Dynamics.one_le_cfPartQuot_succ hξ (n + 1)
    have hd := pqaDigit_eq_cfPartQuot (P₀ := 0) (Q₀ := 1) hD hnsq one_ne_zero (one_dvd _) (n + 2)
    simp only [Int.cast_zero, zero_add, Int.cast_one, div_one] at hd
    rw [pqaG_add_two, pqaG_eq_cfNumSeqInt hD hnsq (n + 1), pqaG_eq_cfNumSeqInt hD hnsq n,
      GenContFract.cfNumSeqInt_add_two, hd, cfDigit_fract_eq_cfPartQuotNat,
      Dynamics.cfPartQuotNat_def,
      Int.toNat_of_nonneg (by rw [show n + 2 = n + 1 + 1 by omega]; linarith)]

/-- For $P_0 = 0, Q_0 = 1$, `pqaB D 0 1 n` coincides with `GenContFract.cfDenSeq`. -/
theorem pqaB_eq_cfDenSeq {D : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (n : ℕ) :
    pqaB D 0 1 n =
      (GenContFract.cfDenSeq (GenContFract.cfDigit (Int.fract (Real.sqrt D))) n : ℤ) := by
  have hb := pqaB_eq_convDen (P₀ := 0) (Q₀ := 1) hD hnsq one_ne_zero (one_dvd _) n
  simp only [Int.cast_zero, zero_add, Int.cast_one, div_one] at hb
  rw [hb]; congr 1
  rw [GenContFract.cfDenSeq_def, Dynamics.convDen_def]
  exact GenContFract.cfDen_congr fun j _ ↦ (cfDigit_fract_eq_cfPartQuotNat (Real.sqrt D) j).symm

/-- Exact convergent identification for $\sqrt{D}$:
`(GenContFract.of (Real.sqrt D)).convs n = ((pqaG D 0 1 n : ℚ) / pqaB D 0 1 n : ℝ)`. -/
theorem pqa_conv_eq_div {D : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (n : ℕ) :
    (GenContFract.of (Real.sqrt D)).convs n = ((pqaG D 0 1 n : ℚ) / pqaB D 0 1 n : ℝ) := by
  have hξ : Irrational (Real.sqrt D) := by
    simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD hnsq one_ne_zero
  have hg := pqaG_eq_convNum_sub (P₀ := 0) (Q₀ := 1) hD hnsq one_ne_zero (one_dvd _) n
  have hb := pqaB_eq_convDen (P₀ := 0) (Q₀ := 1) hD hnsq one_ne_zero (one_dvd _) n
  simp only [Int.cast_zero, zero_add, Int.cast_one, div_one, one_mul, zero_mul, sub_zero] at hg hb
  have hbR : (Dynamics.convDen (Real.sqrt D) n : ℝ) = (pqaB D 0 1 n : ℝ) := by
    exact_mod_cast hb.symm
  rw [GenContFract.conv_eq_num_div_den, PaperLib.Dynamics.genContFract_of_nums_eq_convNum hξ n,
    Dynamics.genContFract_of_dens_eq_convDen hξ n, ← hg, hbR]
  push_cast; rfl

/-- Exact rational convergent identification
`(Real.sqrt D).convergent n = pqaG D 0 1 n / pqaB D 0 1 n`. -/
theorem pqa_convergent_eq_div {D : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (n : ℕ) :
    (Real.sqrt D).convergent n = (pqaG D 0 1 n : ℚ) / pqaB D 0 1 n := by
  exact_mod_cast (Real.convs_eq_convergent (Real.sqrt D) n).symm.trans
    (pqa_conv_eq_div hD hnsq n)

end Invariants

end PqaComputation

section LagrangePellCF

private noncomputable def pqaConjReal (D P₀ Q₀ : ℤ) (n : ℕ) : ℝ :=
  ((pqaP D P₀ Q₀ n : ℝ) - Real.sqrt D) / pqaQ D P₀ Q₀ n

private lemma pqaConjReal_succ {D P₀ Q₀ : ℤ} (hD : 0 < D) (hnsq : ¬ IsSquare D) (hQ₀ : Q₀ ≠ 0)
    (hdvd₀ : Q₀ ∣ D - P₀ ^ 2) (n : ℕ) :
    pqaConjReal D P₀ Q₀ (n + 1) = 1 / (pqaConjReal D P₀ Q₀ n - pqaDigit D P₀ Q₀ n) := by
  have hQn := pqaQ_ne_zero hnsq hQ₀ hdvd₀ n
  have hQn1 := pqaQ_ne_zero hnsq hQ₀ hdvd₀ (n + 1)
  have hmul := pqaQ_mul_pqaQ_succ hnsq hQ₀ hdvd₀ n
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
  have hQr : (pqaQ D P₀ Q₀ n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQn
  have hQ1r : (pqaQ D P₀ Q₀ (n + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQn1
  have hsum_ne : (pqaP D P₀ Q₀ (n + 1) : ℝ) + Real.sqrt D ≠ 0 := fun h0 ↦
    hnsq ⟨pqaP D P₀ Q₀ (n + 1), by
      exact_mod_cast (by linear_combination -hsq + (Real.sqrt D - pqaP D P₀ Q₀ (n + 1)) * h0 :
        (D : ℝ) = (pqaP D P₀ Q₀ (n + 1) : ℝ) * pqaP D P₀ Q₀ (n + 1))⟩
  have hsub : pqaConjReal D P₀ Q₀ n - pqaDigit D P₀ Q₀ n =
      -((pqaP D P₀ Q₀ (n + 1) : ℝ) + Real.sqrt D) / pqaQ D P₀ Q₀ n := by
    rw [pqaConjReal, pqaP_succ]; push_cast; field_simp [hQr]; ring
  have hmulR : (pqaQ D P₀ Q₀ n : ℝ) * pqaQ D P₀ Q₀ (n + 1) =
      D - (pqaP D P₀ Q₀ (n + 1) : ℝ) ^ 2 := by exact_mod_cast hmul
  rw [pqaConjReal, hsub, one_div, inv_div]; field_simp [hQ1r, hsum_ne]
  rw [show ((pqaP D P₀ Q₀ (n + 1) : ℝ) - Real.sqrt D) *
      ((pqaP D P₀ Q₀ (n + 1) : ℝ) + Real.sqrt D) =
      (pqaP D P₀ Q₀ (n + 1) : ℝ) ^ 2 - Real.sqrt D ^ 2 by ring, hsq,
    show (pqaP D P₀ Q₀ (n + 1) : ℝ) ^ 2 - D = -(D - (pqaP D P₀ Q₀ (n + 1) : ℝ) ^ 2) by ring,
    ← hmulR]
  ring

private lemma pqaConjReal_reduced_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    ∀ k : ℕ, -1 < pqaConjReal D 0 1 (k + 1) ∧ pqaConjReal D 0 1 (k + 1) < 0
  | 0 => by
    have hD_pos : 0 < D := by omega
    have hstep := pqaConjReal_succ (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) 0
    have h0 : pqaConjReal D 0 1 0 = -Real.sqrt D := by simp [pqaConjReal]
    have ha0_eq : pqaDigit D 0 1 0 = (Nat.sqrt D.toNat : ℤ) := by
      simp [pqaDigit_def, pqaDigitInt_def]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt D := by
      rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < D)
    have ha0_ge1 : (1 : ℝ) ≤ (Nat.sqrt D.toNat : ℤ) := by
      exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt D.toNat)
    rw [hstep, h0, ha0_eq, one_div]
    refine ⟨?_, inv_lt_zero.mpr (by linarith)⟩
    rw [← neg_lt_neg_iff, neg_inv, neg_neg]; exact inv_lt_one_of_one_lt₀ (by linarith)
  | k + 1 => by
    have hD_pos : 0 < D := by omega
    obtain ⟨_, _⟩ := pqaConjReal_reduced_of_zero_one hD hnsq k
    have hstep := pqaConjReal_succ (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) (k + 1)
    have hξ : Irrational (Real.sqrt D) := by
      simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD_pos hnsq one_ne_zero
    have ha_eq :=
      pqaDigit_eq_cfPartQuot (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) (k + 1)
    simp only [Int.cast_zero, zero_add, Int.cast_one, div_one] at ha_eq
    have ha_ge1 : (1 : ℝ) ≤ pqaDigit D 0 1 (k + 1) := by
      have := Dynamics.one_le_cfPartQuot_succ hξ k; rw [← ha_eq] at this; exact_mod_cast this
    rw [hstep, one_div]
    refine ⟨?_, inv_lt_zero.mpr (by linarith)⟩
    rw [← neg_lt_neg_iff, neg_inv, neg_neg]; exact inv_lt_one_of_one_lt₀ (by linarith)

/-- For nonsquare $D \ge 2$ and every $k \in \mathbb{N}$, the conjugate
$(P_{k+1} - \sqrt{D}) / Q_{k+1}$ of the $(k+1)$-st complete quotient of $\sqrt{D}$ is reduced:
$-1 < (P_{k+1} - \sqrt{D}) / Q_{k+1} < 0$. -/
theorem pqaP_sub_sqrt_div_pqaQ_bounds_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D)
    (k : ℕ) :
    -1 < ((pqaP D 0 1 (k + 1) : ℝ) - Real.sqrt D) / pqaQ D 0 1 (k + 1) ∧
      ((pqaP D 0 1 (k + 1) : ℝ) - Real.sqrt D) / pqaQ D 0 1 (k + 1) < 0 :=
  pqaConjReal_reduced_of_zero_one hD hnsq k

/-- For nonsquare $D \ge 2$, every PQa denominator $Q_n$ of $\sqrt{D}$ is strictly positive. -/
theorem pqaQ_pos_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    ∀ n : ℕ, 0 < pqaQ D 0 1 n
  | 0 => by simp
  | k + 1 => by
    have hD_pos : 0 < D := by omega
    have hξ : Irrational (Real.sqrt D) := by
      simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD_pos hnsq one_ne_zero
    have hx_gt := Dynamics.one_lt_cfIter_succ hξ k
    have hx_eq := pqa_cfIter_eq (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) (k + 1)
    simp only [Int.cast_zero, zero_add, Int.cast_one, div_one] at hx_eq
    obtain ⟨_, hy_lt⟩ := pqaConjReal_reduced_of_zero_one hD hnsq k
    have hdiff : 1 < 2 * Real.sqrt D / pqaQ D 0 1 (k + 1) := by
      have hid : Dynamics.cfIter (Real.sqrt D) (k + 1) - pqaConjReal D 0 1 (k + 1) =
          2 * Real.sqrt D / pqaQ D 0 1 (k + 1) := by rw [hx_eq, pqaConjReal]; ring
      linarith
    have hsqrt_pos : 0 < 2 * Real.sqrt D := by positivity
    by_contra hle
    have hQ_neg : (pqaQ D 0 1 (k + 1) : ℝ) < 0 := by
      exact_mod_cast lt_of_le_of_ne (not_lt.mp hle)
        (pqaQ_ne_zero (P₀ := 0) (Q₀ := 1) hnsq one_ne_zero (one_dvd _) (k + 1))
    linarith [div_neg_of_pos_of_neg hsqrt_pos hQ_neg]

/-- For nonsquare $D \ge 2$ and every $k \in \mathbb{N}$, $0 < P_{k+1} \le \lfloor \sqrt{D} \rfloor$
for the PQa sequence of $\sqrt{D}$. -/
theorem pqaP_pos_le_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) (k : ℕ) :
    0 < pqaP D 0 1 (k + 1) ∧ pqaP D 0 1 (k + 1) ≤ Nat.sqrt D.toNat := by
  have hD_pos : 0 < D := by omega
  have hξ : Irrational (Real.sqrt D) := by
    simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD_pos hnsq one_ne_zero
  have hx_gt := Dynamics.one_lt_cfIter_succ hξ k
  have hx_eq := pqa_cfIter_eq (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) (k + 1)
  simp only [Int.cast_zero, zero_add, Int.cast_one, div_one] at hx_eq
  obtain ⟨_, hy_lt⟩ := pqaConjReal_reduced_of_zero_one hD hnsq k
  have hQ_pos : (0 : ℝ) < pqaQ D 0 1 (k + 1) := by
    exact_mod_cast pqaQ_pos_of_zero_one hD hnsq (k + 1)
  have hsum : 0 < 2 * (pqaP D 0 1 (k + 1) : ℝ) / pqaQ D 0 1 (k + 1) := by
    have hid : Dynamics.cfIter (Real.sqrt D) (k + 1) + pqaConjReal D 0 1 (k + 1) =
        2 * (pqaP D 0 1 (k + 1) : ℝ) / pqaQ D 0 1 (k + 1) := by rw [hx_eq, pqaConjReal]; ring
    linarith
  have hP_pos : 0 < pqaP D 0 1 (k + 1) := by
    have := (div_pos_iff_of_pos_right hQ_pos).mp hsum
    exact_mod_cast (by linarith : (0 : ℝ) < pqaP D 0 1 (k + 1))
  have hP_lt_sqrt : (pqaP D 0 1 (k + 1) : ℝ) < Real.sqrt D := by
    have : (pqaP D 0 1 (k + 1) : ℝ) - Real.sqrt D < 0 :=
      (div_neg_iff.mp (hy_lt : ((pqaP D 0 1 (k + 1) : ℝ) - Real.sqrt D) /
        pqaQ D 0 1 (k + 1) < 0)).elim (fun ⟨_, _h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1)
    linarith
  obtain ⟨_, hhi⟩ := sqrt_strict_bounds_of_sq_lt (natSqrt_sq_lt_and_lt_succ_sq hD_pos hnsq)
  exact ⟨hP_pos, by
    have : pqaP D 0 1 (k + 1) < (Nat.sqrt D.toNat : ℤ) + 1 := by
      exact_mod_cast hP_lt_sqrt.trans hhi
    omega⟩

/-- Equivalence $Q_{j+1} = 1 \iff a_{j+1} = 2 a_0$ for the PQa expansion of $\sqrt{D}$
($D \ge 2$ nonsquare). -/
theorem pqaQ_eq_one_iff_pqaDigit_eq_two_mul {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) (j : ℕ) :
    pqaQ D 0 1 (j + 1) = 1 ↔ pqaDigit D 0 1 (j + 1) = 2 * pqaDigit D 0 1 0 := by
  have hD_pos : 0 < D := by omega
  have ha0_eq : pqaDigit D 0 1 0 = (Nat.sqrt D.toNat : ℤ) := by
    simp [pqaDigit_def, pqaDigitInt_def]
  have _ha0_pos : 1 ≤ (Nat.sqrt D.toNat : ℤ) := by
    exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt D.toNat)
  obtain ⟨_, hP_le⟩ := pqaP_pos_le_of_zero_one hD hnsq j
  have hQ_pos := pqaQ_pos_of_zero_one hD hnsq (j + 1)
  obtain ⟨hlo, _⟩ := sqrt_strict_bounds_of_sq_lt (natSqrt_sq_lt_and_lt_succ_sq hD_pos hnsq)
  constructor
  · intro hQ1
    obtain ⟨hy_lo, _⟩ := pqaConjReal_reduced_of_zero_one hD hnsq j
    rw [pqaConjReal, hQ1, Int.cast_one, div_one] at hy_lo
    have hP_gt : (Nat.sqrt D.toNat : ℤ) - 1 < pqaP D 0 1 (j + 1) := by
      exact_mod_cast (by linarith : ((Nat.sqrt D.toNat : ℤ) : ℝ) - 1 < pqaP D 0 1 (j + 1))
    have hP_eq : pqaP D 0 1 (j + 1) = Nat.sqrt D.toNat := by omega
    rw [pqaDigit_def, hP_eq, hQ1, ha0_eq, pqaDigitInt_def]
    simp [show (Nat.sqrt D.toNat : ℤ) + Nat.sqrt D.toNat = 2 * Nat.sqrt D.toNat by ring]
  · intro hdig
    rw [pqaDigit_def, ha0_eq, pqaDigitInt_def] at hdig
    simp only [hQ_pos, ↓reduceIte] at hdig
    by_contra hne
    have hQ_ge2 : 2 ≤ pqaQ D 0 1 (j + 1) := by omega
    have hdiv_le : (pqaP D 0 1 (j + 1) + Nat.sqrt D.toNat) / pqaQ D 0 1 (j + 1) ≤
        Nat.sqrt D.toNat := (Int.ediv_le_iff_le_mul hQ_pos).mpr (by nlinarith)
    omega

private lemma one_le_pqaDigit_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    ∀ n : ℕ, 1 ≤ pqaDigit D 0 1 n
  | 0 => by
    rw [show pqaDigit D 0 1 0 = (Nat.sqrt D.toNat : ℤ) by simp [pqaDigit_def, pqaDigitInt_def]]
    exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt D.toNat)
  | n + 1 => by
    have hD_pos : 0 < D := by omega
    have hξ : Irrational (Real.sqrt D) := by
      simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD_pos hnsq one_ne_zero
    have hd :=
      pqaDigit_eq_cfPartQuot (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) (n + 1)
    simp only [Int.cast_zero, zero_add, Int.cast_one, div_one] at hd
    rw [hd]; exact Dynamics.one_le_cfPartQuot_succ hξ n

private lemma one_le_pqaB_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    ∀ n : ℕ, 1 ≤ pqaB D 0 1 n
  | 0 => by simp
  | 1 => by rw [pqaB_one]; exact one_le_pqaDigit_of_zero_one hD hnsq 1
  | n + 2 => by
    rw [pqaB_add_two]
    nlinarith [one_le_pqaDigit_of_zero_one hD hnsq (n + 2),
      one_le_pqaB_of_zero_one hD hnsq (n + 1), one_le_pqaB_of_zero_one hD hnsq n]

private lemma one_le_pqaG_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    ∀ n : ℕ, 1 ≤ pqaG D 0 1 n
  | 0 => by rw [pqaG_zero, mul_one, sub_zero]; exact one_le_pqaDigit_of_zero_one hD hnsq 0
  | 1 => by
    rw [pqaG_one]
    nlinarith [one_le_pqaDigit_of_zero_one hD hnsq 1, one_le_pqaG_of_zero_one hD hnsq 0]
  | n + 2 => by
    rw [pqaG_add_two]
    nlinarith [one_le_pqaDigit_of_zero_one hD hnsq (n + 2),
      one_le_pqaG_of_zero_one hD hnsq (n + 1), one_le_pqaG_of_zero_one hD hnsq n]

private lemma pqaG_strictMono_of_zero_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    StrictMono (pqaG D 0 1) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero =>
    rw [pqaG_one]
    nlinarith [one_le_pqaDigit_of_zero_one hD hnsq 1, one_le_pqaG_of_zero_one hD hnsq 0]
  | succ k =>
    rw [pqaG_add_two]
    nlinarith [one_le_pqaDigit_of_zero_one hD hnsq (k + 2),
      one_le_pqaG_of_zero_one hD hnsq (k + 1), one_le_pqaG_of_zero_one hD hnsq k]

/-- Standard Diophantine approximation bound for any positive $+1$ Pell solution
$a \in \mathrm{Solution₁}(D)$ when $D \ge 2$:
$|(a_x : \mathbb{R}) / a_y - \sqrt{D}| < 1 / (2 a_y^2)$. -/
theorem abs_div_sub_sqrt_lt_of_solution₁ {D : ℤ} (hD : 2 ≤ D) {a : Solution₁ D}
    (hax : 1 < a.x) (hay : 0 < a.y) :
    |(a.x : ℝ) / a.y - Real.sqrt D| < 1 / (2 * (a.y : ℝ) ^ 2) := by
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ D))
  have hsqrt_gt1 : 1 < Real.sqrt D := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < D)
  have hyR : (0 : ℝ) < a.y := by exact_mod_cast hay
  have _hxR : (0 : ℝ) < a.x := by exact_mod_cast zero_lt_one.trans hax
  have hpropR : (a.x : ℝ) ^ 2 - D * (a.y : ℝ) ^ 2 = 1 := by exact_mod_cast a.prop
  have hprod :
      ((a.x : ℝ) - (a.y : ℝ) * Real.sqrt D) * ((a.x : ℝ) + (a.y : ℝ) * Real.sqrt D) = 1 := by
    nlinarith [hsq, hpropR]
  have hsum_pos : 0 < (a.x : ℝ) + (a.y : ℝ) * Real.sqrt D := by positivity
  have hdiff_pos : 0 < (a.x : ℝ) - (a.y : ℝ) * Real.sqrt D := by nlinarith
  have hdiv_eq : (a.x : ℝ) / a.y - Real.sqrt D =
      1 / ((a.y : ℝ) * ((a.x : ℝ) + (a.y : ℝ) * Real.sqrt D)) := by
    field_simp [hyR.ne', hsum_pos.ne']; nlinarith [hprod]
  rw [hdiv_eq, abs_of_pos (div_pos one_pos (mul_pos hyR hsum_pos))]
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

private lemma rat_num_den_of_isCoprime {a b : ℤ} (hb : 0 < b) (hcop : IsCoprime a b) :
    ((a : ℚ) / b).num = a ∧ (((a : ℚ) / b).den : ℤ) = b := by
  set q : ℚ := (a : ℚ) / b
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  have hqden_pos : (0 : ℤ) < q.den := by exact_mod_cast q.pos
  have hcrossQ : (q.num : ℚ) / q.den = (a : ℚ) / b := by rw [← Rat.cast_def, Rat.cast_id]
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by
    have hqdenQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have := congrArg (· * (b : ℚ) * (q.den : ℚ)) hcrossQ
    rw [div_mul_cancel₀ _ hbQ, mul_right_comm _ (b : ℚ), div_mul_cancel₀ _ hqdenQ] at this
    exact_mod_cast this
  have hcop_q : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have hden_eq : (q.den : ℤ) = b := le_antisymm
    (Int.le_of_dvd hb (hcop_q.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩))
    (Int.le_of_dvd hqden_pos (hcop.symm.dvd_of_dvd_mul_left ⟨q.num, by linarith⟩))
  exact ⟨mul_right_cancel₀ hb.ne' (by rw [hcrossZ, hden_eq]), hden_eq⟩

/-- Every positive $+1$ Pell solution $a \in \mathrm{Solution₁}(D)$ ($D \ge 2$ nonsquare,
$a_x > 1$, $a_y > 0$) appears as a convergent $(G_n, B_n)$ of $\sqrt{D}$ for an odd index $n$
with $Q_{n+1} = 1$. -/
theorem solution₁_eq_pqa_of_pos {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D)
    {a : Solution₁ D} (hax : 1 < a.x) (hay : 0 < a.y) :
    ∃ n : ℕ, pqaG D 0 1 n = a.x ∧ pqaB D 0 1 n = a.y ∧ pqaQ D 0 1 (n + 1) = 1 ∧ Odd n := by
  have hD_pos : 0 < D := by omega
  have hξ : Irrational (Real.sqrt D) := by
    simpa using irrational_add_sqrt_div (P := 0) (Q := 1) hD_pos hnsq one_ne_zero
  set q : ℚ := (a.x : ℚ) / a.y
  obtain ⟨hq_num, hq_den⟩ :=
    rat_num_den_of_isCoprime hay ⟨a.x, -D * a.y, by linear_combination a.prop⟩
  have happrox : |Real.sqrt D - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    have hq_real : (q : ℝ) = (a.x : ℝ) / a.y := by push_cast [q]; rfl
    have hq_denR : (q.den : ℝ) = a.y := by rw [← Int.cast_natCast q.den, hq_den]
    rw [abs_sub_comm, hq_real, hq_denR]; exact abs_div_sub_sqrt_lt_of_solution₁ hD hax hay
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat happrox
  have hconv : (Real.sqrt D).convergent n = q := by
    exact_mod_cast (Real.convs_eq_convergent (Real.sqrt D) n).symm.trans hn
  have hg_conv := pqaG_eq_convNum_sub (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) n
  have hb_conv := pqaB_eq_convDen (P₀ := 0) (Q₀ := 1) hD_pos hnsq one_ne_zero (one_dvd _) n
  simp only [Int.cast_zero, zero_add, Int.cast_one, div_one, one_mul, zero_mul, sub_zero]
    at hg_conv hb_conv
  have hGx : pqaG D 0 1 n = a.x := by
    rw [hg_conv, PaperLib.Dynamics.convNum_eq_num_convergent hξ n, hconv, hq_num]
  have hBy : pqaB D 0 1 n = a.y := by
    rw [hb_conv, ← Dynamics.den_convergent_eq_convDen hξ n, hconv, hq_den]
  have hnorm := (pqa_norm_invariant (P₀ := 0) (Q₀ := 1) hnsq one_ne_zero (one_dvd _) n).1
  rw [hGx, hBy, a.prop, mul_one] at hnorm
  have hQ_pos := pqaQ_pos_of_zero_one hD hnsq (n + 1)
  rcases neg_one_pow_eq_or (R := ℤ) (n + 1) with hpos1 | hneg1
  · rw [hpos1, one_mul] at hnorm
    have hn_even : Even (n + 1) := by
      rcases Nat.even_or_odd (n + 1) with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow] at hpos1; omega
    obtain ⟨t, ht⟩ := hn_even
    rcases t with _ | t
    · omega
    · exact ⟨n, hGx, hBy, hnorm.symm, ⟨t, by omega⟩⟩
  · rw [hneg1, neg_one_mul] at hnorm; omega

/-- Existence of a positive index $j$ with $Q_{j+1} = 1$ in the PQa expansion of $\sqrt{D}$
for nonsquare $D \ge 2$. -/
theorem exists_pqaQ_eq_one_of_sqrt {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    ∃ j : ℕ, pqaQ D 0 1 (j + 1) = 1 := by
  obtain ⟨a, hax, hay⟩ := Solution₁.exists_pos_of_not_isSquare (by omega) hnsq
  obtain ⟨n, -, -, hQ1, -⟩ := solution₁_eq_pqa_of_pos hD hnsq hax hay
  exact ⟨n, hQ1⟩

private lemma pqa_zero_one_period_of_Q_eq_one {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D)
    {m : ℕ} (hm : 0 < m) (hQm : pqaQ D 0 1 m = 1) :
    ∀ t : ℕ, pqaP D 0 1 (m + 1 + t) = pqaP D 0 1 (1 + t) ∧
      pqaQ D 0 1 (m + 1 + t) = pqaQ D 0 1 (1 + t) := by
  have hD_pos : 0 < D := by omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have ha0_eq : pqaDigit D 0 1 0 = (Nat.sqrt D.toNat : ℤ) := by
    simp [pqaDigit_def, pqaDigitInt_def]
  have hdig : pqaDigit D 0 1 (j + 1) = 2 * Nat.sqrt D.toNat := by
    rw [← ha0_eq]; exact (pqaQ_eq_one_iff_pqaDigit_eq_two_mul hD hnsq j).mp hQm
  obtain ⟨hy_lo, _⟩ := pqaConjReal_reduced_of_zero_one hD hnsq j
  rw [pqaConjReal, hQm, Int.cast_one, div_one] at hy_lo
  obtain ⟨hlo, _⟩ := sqrt_strict_bounds_of_sq_lt (natSqrt_sq_lt_and_lt_succ_sq hD_pos hnsq)
  have hP_gt : (Nat.sqrt D.toNat : ℤ) - 1 < pqaP D 0 1 (j + 1) := by
    exact_mod_cast (by linarith : ((Nat.sqrt D.toNat : ℤ) : ℝ) - 1 < pqaP D 0 1 (j + 1))
  have hPm_eq : pqaP D 0 1 (j + 1) = Nat.sqrt D.toNat :=
    le_antisymm (pqaP_pos_le_of_zero_one hD hnsq j).2 (by omega)
  have hP1_eq : pqaP D 0 1 1 = Nat.sqrt D.toNat := by
    rw [pqaP_succ, pqaP_zero, pqaQ_zero, mul_one, sub_zero, ha0_eq]
  have hP_step : pqaP D 0 1 (j + 1 + 1) = pqaP D 0 1 1 := by
    rw [pqaP_succ, hdig, hQm, hPm_eq, hP1_eq]; ring
  have hQ_step : pqaQ D 0 1 (j + 1 + 1) = pqaQ D 0 1 1 := by
    rw [pqaQ_succ, hQm, Int.ediv_one, pqaQ_succ, pqaQ_zero, Int.ediv_one, hP_step]
  intro t
  induction t with
  | zero => simpa using And.intro hP_step hQ_step
  | succ t ih =>
    have hdig_t : pqaDigit D 0 1 (j + 1 + 1 + t) = pqaDigit D 0 1 (1 + t) := by
      rw [pqaDigit_def, pqaDigit_def, ih.1, ih.2]
    have hP_t : pqaP D 0 1 (j + 1 + 1 + (t + 1)) = pqaP D 0 1 (1 + (t + 1)) := by
      rw [show j + 1 + 1 + (t + 1) = (j + 1 + 1 + t) + 1 by omega,
        show 1 + (t + 1) = (1 + t) + 1 by omega, pqaP_succ, pqaP_succ, hdig_t, ih.1, ih.2]
    have hQ_t : pqaQ D 0 1 (j + 1 + 1 + (t + 1)) = pqaQ D 0 1 (1 + (t + 1)) := by
      rw [show j + 1 + 1 + (t + 1) = (j + 1 + 1 + t) + 1 by omega,
        show 1 + (t + 1) = (1 + t) + 1 by omega, pqaQ_succ, pqaQ_succ, ih.2]
      rw [show j + 1 + 1 + t + 1 = j + 1 + 1 + (t + 1) by omega, hP_t]; rfl
    simpa [Nat.add_assoc] using And.intro hP_t hQ_t

/-- **Finite continued-fraction period certificate for the fundamental Pell solution**:
if $D \ge 2$, $a_0^2 < D < (a_0 + 1)^2$, and $m \ge 1$ is the least positive index with
$Q_m = 1$ in the PQa expansion of $\sqrt{D}$, then $(G_{m-1}, B_{m-1})$ (when $m$ is even) or
$(G_{2m-1}, B_{2m-1})$ (when $m$ is odd) is fundamental (`Pell.IsFundamental`) and equals
`(fundOneX D, fundOneY D)`. -/
theorem isFundamental_of_sqrtCFPeriod {D a₀ : ℤ} (hD : 2 ≤ D)
    (ha₀ : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2) {m : ℕ} (hm : 0 < m)
    (hQm : pqaQ D 0 1 m = 1) (hmin : ∀ k : ℕ, 1 ≤ k → k < m → pqaQ D 0 1 k ≠ 1) :
    (if Even m then pqaG D 0 1 (m - 1) else pqaG D 0 1 (2 * m - 1)) = fundOneX D ∧
    (if Even m then pqaB D 0 1 (m - 1) else pqaB D 0 1 (2 * m - 1)) = fundOneY D ∧
    ∃ h : (if Even m then pqaG D 0 1 (m - 1) else pqaG D 0 1 (2 * m - 1)) ^ 2 -
        D * (if Even m then pqaB D 0 1 (m - 1) else pqaB D 0 1 (2 * m - 1)) ^ 2 = 1,
      IsFundamental (Solution₁.mk _ _ h) := by
  have hnsq : ¬ IsSquare D := by
    rintro ⟨r, hr⟩
    have _hr2 : r ^ 2 = D := by rw [sq, ← hr]
    have _ha0_nn : 0 ≤ a₀ := by nlinarith [ha₀.1, ha₀.2]
    have hbound : -a₀ ≤ r ∧ r ≤ a₀ ∨ a₀ + 1 ≤ r ∨ r ≤ -(a₀ + 1) := by omega
    rcases hbound with ⟨h1, h2⟩ | h | h <;> nlinarith [ha₀.1, ha₀.2]
  have hper : pqaQ D 0 1 (2 * m) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < m → pqaQ D 0 1 (m + k) ≠ 1 := by
    have hp := pqa_zero_one_period_of_Q_eq_one hD hnsq hm hQm
    refine ⟨?_, fun k hk1 hkm ↦ ?_⟩
    · rw [show 2 * m = m + 1 + (m - 1) by omega, (hp (m - 1)).2,
        show 1 + (m - 1) = m by omega, hQm]
    · rw [show m + k = m + 1 + (k - 1) by omega, (hp (k - 1)).2, show 1 + (k - 1) = k by omega]
      exact hmin k hk1 hkm
  set m' : ℕ := if Even m then m else 2 * m
  have hm'_even : Even m' := by by_cases hme : Even m <;> simp [m', hme]
  have hm'_ge2 : 2 ≤ m' := by
    rcases hm'_even with ⟨t, ht⟩
    have : 0 < m' := by by_cases hme : Even m <;> simp [m', hme] <;> omega
    omega
  have hQm' : pqaQ D 0 1 m' = 1 := by
    by_cases hme : Even m <;> simp [m', hme, hQm, hper.1]
  have hprop : pqaG D 0 1 (m' - 1) ^ 2 - D * pqaB D 0 1 (m' - 1) ^ 2 = 1 := by
    have hinv := (pqa_norm_invariant (P₀ := 0) (Q₀ := 1) hnsq one_ne_zero (one_dvd _) (m' - 1)).1
    rw [show m' - 1 + 1 = m' by omega, hQm', hm'_even.neg_one_pow] at hinv; linarith
  have hB_pos : 0 < pqaB D 0 1 (m' - 1) := by linarith [one_le_pqaB_of_zero_one hD hnsq (m' - 1)]
  have hG_gt1 : 1 < pqaG D 0 1 (m' - 1) := by
    have := one_le_pqaG_of_zero_one hD hnsq (m' - 1); nlinarith
  have hfund : IsFundamental (Solution₁.mk (pqaG D 0 1 (m' - 1)) (pqaB D 0 1 (m' - 1)) hprop) := by
    refine ⟨hG_gt1, hB_pos, fun {b} hb ↦ ?_⟩
    simp only [Solution₁.x_mk]
    have hby_ne := Solution₁.y_ne_zero_of_one_lt_x hb
    let b' : Solution₁ D := Solution₁.mk b.x |b.y| (by rw [sq_abs]; exact b.prop)
    have hb'x : 1 < b'.x := hb
    have hb'y : 0 < b'.y := abs_pos.mpr hby_ne
    obtain ⟨n, hGn, _, hQn1, hn_odd⟩ := solution₁_eq_pqa_of_pos hD hnsq hb'x hb'y
    have hn1_even : Even (n + 1) := by obtain ⟨t, ht⟩ := hn_odd; exact ⟨t + 1, by omega⟩
    have hm'_le : m' ≤ n + 1 := by
      by_cases hme : Even m
      · dsimp only [m']; simp only [hme, ↓reduceIte]
        by_contra! hlt; exact hmin (n + 1) (by omega) hlt hQn1
      · dsimp only [m']; simp only [hme, ↓reduceIte]
        by_contra! hlt
        have hn1_ge_m : m ≤ n + 1 := by
          by_contra! hlt_m; exact hmin (n + 1) (by omega) hlt_m hQn1
        have hn1_ne_m : n + 1 ≠ m := fun h ↦ hme (h ▸ hn1_even)
        exact hper.2 (n + 1 - m) (by omega) (by omega)
          (by rw [show m + (n + 1 - m) = n + 1 by omega]; exact hQn1)
    have hG_mono := (pqaG_strictMono_of_zero_one hD hnsq).monotone (by omega : m' - 1 ≤ n)
    simpa [b', hGn] using hG_mono
  have hsol_eq := eq_fundOneSol_of_isFundamental hfund
  have hfx : pqaG D 0 1 (m' - 1) = fundOneX D := by rw [fundOneX_def, ← hsol_eq]; rfl
  have hfy : pqaB D 0 1 (m' - 1) = fundOneY D := by rw [fundOneY_def, ← hsol_eq]; rfl
  dsimp only [m'] at hfx hfy hprop hfund
  by_cases hme : Even m <;> simp only [hme, ↓reduceIte] at hfx hfy hprop hfund ⊢ <;>
    exact ⟨hfx, hfy, hprop, hfund⟩

/-- **Lagrange's fundamental Pell continued-fraction theorem**: for nonsquare $D \ge 2$, there
exists $j$ with $a_{j+1} = 2 \lfloor \sqrt{D} \rfloor$ (equivalently $Q_{j+1} = 1$), and taking the
minimal such $j$, $(p_j, q_j)$ when $j$ is odd or $(p_{2j+1}, q_{2j+1})$ when $j$ is even is
fundamental and equals `(fundOneX D, fundOneY D)`. -/
theorem lagrange_pell_fund_of_sqrt {D : ℤ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    (∃ j : ℕ, pqaDigit D 0 1 (j + 1) = 2 * ⌊Real.sqrt D⌋) ∧
    ∀ j : ℕ, pqaQ D 0 1 (j + 1) = 1 → (∀ k : ℕ, k < j → pqaQ D 0 1 (k + 1) ≠ 1) →
      (if Odd j then (pqaG D 0 1 j, pqaB D 0 1 j)
        else (pqaG D 0 1 (2 * j + 1), pqaB D 0 1 (2 * j + 1))) = (fundOneX D, fundOneY D) ∧
      ∃ h : (if Odd j then pqaG D 0 1 j else pqaG D 0 1 (2 * j + 1)) ^ 2 -
          D * (if Odd j then pqaB D 0 1 j else pqaB D 0 1 (2 * j + 1)) ^ 2 = 1,
        IsFundamental (Solution₁.mk _ _ h) := by
  have ha0 := natSqrt_sq_lt_and_lt_succ_sq (by omega : 0 < D) hnsq
  have ha0_fl : (Nat.sqrt D.toNat : ℤ) = ⌊Real.sqrt D⌋ := by
    simpa [pqaDigitInt_def] using pqaDigitInt_eq_floor (P := 0) (Q := 1) ha0 one_ne_zero
  constructor
  · obtain ⟨j, hj⟩ := exists_pqaQ_eq_one_of_sqrt hD hnsq
    refine ⟨j, ?_⟩
    rw [(pqaQ_eq_one_iff_pqaDigit_eq_two_mul hD hnsq j).mp hj,
      show pqaDigit D 0 1 0 = (Nat.sqrt D.toNat : ℤ) by simp [pqaDigit_def, pqaDigitInt_def],
      ha0_fl]
  · intro j hQj hminj
    have hmin : ∀ k : ℕ, 1 ≤ k → k < j + 1 → pqaQ D 0 1 k ≠ 1 := fun k hk1 hkj ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk1; exact hminj t (by omega)
    obtain ⟨hfx, hfy, hprop, hfund⟩ :=
      isFundamental_of_sqrtCFPeriod hD ha0 (Nat.succ_pos j) hQj hmin
    have hpar : Even (j + 1) ↔ Odd j := ⟨fun ⟨t, ht⟩ ↦ by
      rcases t with _ | t; · omega
      exact ⟨t, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t + 1, by omega⟩⟩
    by_cases hj_odd : Odd j
    · have hev : Even (j + 1) := hpar.mpr hj_odd
      simp only [hj_odd, ↓reduceIte]
      simp only [hev, ↓reduceIte] at hfx hfy hprop hfund
      exact ⟨Prod.ext hfx hfy, hprop, hfund⟩
    · have hnev : ¬ Even (j + 1) := fun h ↦ hj_odd (hpar.mp h)
      simp only [hj_odd, ↓reduceIte]
      simp only [hnev, ↓reduceIte, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        at hfx hfy hprop hfund
      exact ⟨Prod.ext hfx hfy, hprop, hfund⟩

/-- Linear-time boolean loop checking `Q_{idx + rem} = 1` and `Q_k ≠ 1` for
`max idx 1 ≤ k < idx + rem`. -/
@[expose] def checkSqrtPeriodLoop (D a₀ : ℤ) : ℕ → PqaState → ℕ → Bool
  | 0, st, _ => decide (st.Q = 1)
  | rem + 1, st, idx =>
    (if idx = 0 then true else decide (st.Q ≠ 1)) &&
      checkSqrtPeriodLoop D a₀ rem (pqaStep D a₀ st) (idx + 1)

/-- Computable certificate checking that $D \ge 2$, $a_0^2 < D < (a_0 + 1)^2$, $m > 0$,
$Q_m = 1$, and $Q_k \ne 1$ for all $1 \le k < m$. -/
@[expose] def checkSqrtPeriod (D a₀ : ℤ) (m : ℕ) : Bool :=
  decide (2 ≤ D) && decide (a₀ ^ 2 < D) && decide (D < (a₀ + 1) ^ 2) &&
    decide (0 < m) && checkSqrtPeriodLoop D a₀ m ⟨0, 1, 1, 0, 0, 1⟩ 0

/-- Computable fundamental solution pair $(x_f, y_f)$ extracted from a verified PQa period $m$
of $\sqrt{D}$ with $a_0 = \lfloor \sqrt{D} \rfloor$. -/
@[expose] def sqrtPeriodFundPair (D a₀ : ℤ) (m : ℕ) : ℤ × ℤ :=
  let st := pqaSeqWith D a₀ 0 1 (if m % 2 = 0 then m else 2 * m)
  (st.G, st.B)

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.checkSqrtPeriodLoop`. -/
lemma checkSqrtPeriodLoop_def (D a₀ : ℤ) (rem : ℕ) (st : PqaState) (idx : ℕ) :
    checkSqrtPeriodLoop D a₀ rem st idx =
      match rem with
      | 0 => decide (st.Q = 1)
      | rem' + 1 =>
        (if idx = 0 then true else decide (st.Q ≠ 1)) &&
          checkSqrtPeriodLoop D a₀ rem' (pqaStep D a₀ st) (idx + 1) := by
  cases rem <;> rfl

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.checkSqrtPeriod`. -/
lemma checkSqrtPeriod_def (D a₀ : ℤ) (m : ℕ) :
    checkSqrtPeriod D a₀ m =
      (decide (2 ≤ D) && decide (a₀ ^ 2 < D) && decide (D < (a₀ + 1) ^ 2) &&
        decide (0 < m) && checkSqrtPeriodLoop D a₀ m ⟨0, 1, 1, 0, 0, 1⟩ 0) := rfl

/-- Definitional equality unfolding `PaperLib.NumberTheory.Pell.sqrtPeriodFundPair`. -/
lemma sqrtPeriodFundPair_def (D a₀ : ℤ) (m : ℕ) :
    sqrtPeriodFundPair D a₀ m =
      let st := pqaSeqWith D a₀ 0 1 (if m % 2 = 0 then m else 2 * m)
      (st.G, st.B) := rfl

private lemma checkSqrtPeriodLoop_iff (D a₀ : ℤ) :
    ∀ (rem idx : ℕ),
      checkSqrtPeriodLoop D a₀ rem (pqaSeqWith D a₀ 0 1 idx) idx = true ↔
        (pqaSeqWith D a₀ 0 1 (idx + rem)).Q = 1 ∧
        ∀ k : ℕ, idx ≤ k → k < idx + rem → 1 ≤ k → (pqaSeqWith D a₀ 0 1 k).Q ≠ 1
  | 0, idx => by
    simp only [checkSqrtPeriodLoop, Nat.add_zero, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h, fun k hk1 hk2 _ ↦ by omega⟩, fun ⟨h, _⟩ ↦ h⟩
  | rem + 1, idx => by
    rw [checkSqrtPeriodLoop, Bool.and_eq_true]
    have ih := checkSqrtPeriodLoop_iff D a₀ rem (idx + 1)
    rw [show idx + 1 + rem = idx + (rem + 1) by omega] at ih
    change (if idx = 0 then true else decide ((pqaSeqWith D a₀ 0 1 idx).Q ≠ 1)) = true ∧
        checkSqrtPeriodLoop D a₀ rem (pqaSeqWith D a₀ 0 1 (idx + 1)) (idx + 1) = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨hok, hrem, hlt⟩
      refine ⟨hrem, fun k hk1 hk2 hk_pos ↦ ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · simp only [show idx ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq] at hok; exact hok
      · exact hlt k hgt hk2 hk_pos
    · rintro ⟨hrem, hlt⟩
      refine ⟨?_, hrem, fun k hk1 hk2 hk_pos ↦ hlt k (by omega) hk2 hk_pos⟩
      by_cases h0 : idx = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, decide_eq_true_eq]; exact hlt idx le_rfl (by omega) (by omega)

/-- Soundness of `PaperLib.NumberTheory.Pell.checkSqrtPeriod`: when `checkSqrtPeriod D a₀ m = true`,
`sqrtPeriodFundPair D a₀ m` equals `(fundOneX D, fundOneY D)` and is fundamental
(`Pell.IsFundamental`). -/
theorem isFundamental_of_checkSqrtPeriod {D a₀ : ℤ} {m : ℕ}
    (hc : checkSqrtPeriod D a₀ m = true) :
    sqrtPeriodFundPair D a₀ m = (fundOneX D, fundOneY D) ∧
    ∃ h : (sqrtPeriodFundPair D a₀ m).1 ^ 2 - D * (sqrtPeriodFundPair D a₀ m).2 ^ 2 = 1,
      IsFundamental
        (Solution₁.mk (sqrtPeriodFundPair D a₀ m).1 (sqrtPeriodFundPair D a₀ m).2 h) := by
  simp only [checkSqrtPeriod, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hD, ha1⟩, ha2⟩, hm⟩, hloop⟩
  have hiff := (checkSqrtPeriodLoop_iff D a₀ m 0).mp hloop
  rw [Nat.zero_add] at hiff
  have ha0 : a₀ ^ 2 < D ∧ D < (a₀ + 1) ^ 2 := ⟨ha1, ha2⟩
  have hQm : pqaQ D 0 1 m = 1 := by rw [pqaQ_def, ← pqaSeqWith_eq_pqaSeq ha0 0 1 m]; exact hiff.1
  have hmin : ∀ k : ℕ, 1 ≤ k → k < m → pqaQ D 0 1 k ≠ 1 := fun k hk1 hkm ↦ by
    rw [pqaQ_def, ← pqaSeqWith_eq_pqaSeq ha0 0 1 k]; exact hiff.2 k (Nat.zero_le k) hkm hk1
  obtain ⟨hfx, hfy, hprop, hfund⟩ := isFundamental_of_sqrtCFPeriod hD ha0 hm hQm hmin
  have hpair : sqrtPeriodFundPair D a₀ m =
      (if Even m then pqaG D 0 1 (m - 1) else pqaG D 0 1 (2 * m - 1),
       if Even m then pqaB D 0 1 (m - 1) else pqaB D 0 1 (2 * m - 1)) := by
    rw [sqrtPeriodFundPair]
    by_cases hme : Even m
    · simp only [hme, Nat.even_iff.mp hme, ↓reduceIte]
      rw [pqaG_def, pqaB_def, show m - 1 + 1 = m by omega, pqaSeqWith_eq_pqaSeq ha0]
    · have hmod : m % 2 ≠ 0 := fun h ↦ hme (Nat.even_iff.mpr h)
      simp only [hme, hmod, ↓reduceIte]
      rw [pqaG_def, pqaB_def, show 2 * m - 1 + 1 = 2 * m by omega, pqaSeqWith_eq_pqaSeq ha0]
  rw [hpair]; exact ⟨Prod.ext hfx hfy, hprop, hfund⟩

/-- Domain-authentic certificate for $D = 61$: $(1766319049, 226153980)$ is the fundamental
solution to $x^2 - 61 y^2 = 1$, verified via `checkSqrtPeriod 61 7 11 = true`. -/
theorem fundOne_sixty_one :
    fundOneX 61 = 1766319049 ∧ fundOneY 61 = 226153980 := by
  have hc : checkSqrtPeriod 61 7 11 = true := by decide
  have h8 : pqaRun 61 7 8 ⟨0, 1, 1, 0, -0, 1⟩ = ⟨5, 4, 1523, 195, 1070, 137⟩ := by decide
  have h16 : pqaRun 61 7 8 ⟨5, 4, 1523, 195, 1070, 137⟩ =
      ⟨4, 5, 9747957, 1248098, 7428430, 951113⟩ := by decide
  have h22 : pqaRun 61 7 6 ⟨4, 5, 9747957, 1248098, 7428430, 951113⟩ =
      ⟨7, 1, 1766319049, 226153980, 1431159437, 183241189⟩ := by decide
  have hseq22 : pqaSeqWith 61 7 0 1 22 =
      ⟨7, 1, 1766319049, 226153980, 1431159437, 183241189⟩ := by
    rw [← pqaRun_eq_pqaSeqWith, show (22 : ℕ) = 8 + 8 + 6 by rfl, pqaRun_add, pqaRun_add,
      h8, h16, h22]
  have hval : sqrtPeriodFundPair 61 7 11 = (1766319049, 226153980) := by
    rw [sqrtPeriodFundPair, show (if (11 : ℕ) % 2 = 0 then (11 : ℕ) else 2 * 11) = 22 by decide,
      hseq22]
  obtain ⟨hpair, -⟩ := isFundamental_of_checkSqrtPeriod hc
  rw [hval] at hpair
  exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩

end LagrangePellCF

end PaperLib.NumberTheory.Pell
