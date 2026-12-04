module

public import PaperLib.Algebra.ContinuedFractions.PeriodicDoubling

import Mathlib.Tactic.IntervalCases

/-!
# Fast Convergent Evaluation Algorithms, Trace Table Generation, and Pell Equations

Formalizes binary and nested-binary (Horner) fast convergent matrix evaluation algorithms for
eventually periodic continued fractions over any commutative ring `R`, with coupled operational
cost instrumentation, constructive trace-table generation, and Pell equation derivations for
palindromic square-root continued fractions:

1. **Index decompositions (`binarySum`, `binaryPartialIndex`, `nestedBinaryValue`,
   `nestedHornerCoeff`)**: binary sum `\sum_j 2^{n_j}`, partial indices, nested Horner values
   `2^{m_0}(1 + 2^{m_1}(1 + \cdots))`, and prefix coefficients `k_j`.
2. **Coupled operational cost and four fast algorithms (`MatrixEvalCost`,
   `binaryTraceConvergentMatrix`, `hornerTraceConvergentMatrix`, `binaryPowConvergentMatrix`,
   `hornerPowConvergentMatrix`)**: matrix multiplication and linear-combination counts tracked
   directly alongside additive and multiplicative binary/Horner matrix evaluation.
3. **Constructive trace table (`TraceTable`, `fastPeriodTraceTable`)**: sparse table of
   `t_k = \mathrm{Tr}((\Psi_r^{-1}\Psi_{r+l})^k)` generated from `t_1` and `(-1)^l`, proving
   `fastPeriodTraceTable_correct` and `hornerTraceConvergentMatrix_fastPeriodTraceTable_eq`.
4. **Pell equations (`pell_of_mobius_eq`, `pell_of_infEvalInt`, `pell_of_hurwitz`)**: derives
   `p_{l-1}^2 - N q_{l-1}^2 = (-1)^l` over commutative rings, `ℝ`, and `\mathbb{Z}[\mathrm{i}]`.
-/

namespace PaperLib.GenContFract

open _root_.GenContFract Matrix

/-! ### 1. Binary and Nested-Binary Index Decompositions -/

section IndexDecompositions

/-- Binary additive decomposition `\sum_{j} 2^{n_j}` from a list of exponents `n`. -/
@[expose] public def binarySum (n : List ℕ) : ℕ := (n.map fun e ↦ 2 ^ e).sum

/-- Base case for `binarySum` on the empty exponent list. -/
@[simp] public theorem binarySum_nil : binarySum [] = 0 := rfl

/-- Recursive step for `binarySum` on a nonempty exponent list. -/
@[simp] public theorem binarySum_cons (e : ℕ) (n : List ℕ) :
    binarySum (e :: n) = 2 ^ e + binarySum n := rfl

private theorem binarySum_append (n₁ n₂ : List ℕ) :
    binarySum (n₁ ++ n₂) = binarySum n₁ + binarySum n₂ := by
  simp [binarySum, List.map_append, List.sum_append]

/-- Partial convergent index `m_0 + l \sum_{u < j} 2^{n_u}` after `j` binary steps. -/
@[expose] public def binaryPartialIndex (m₀ l : ℕ) (n : List ℕ) (j : ℕ) : ℕ :=
  m₀ + l * binarySum (n.take j)

/-- Initial partial convergent index at step `0`. -/
@[simp] public theorem binaryPartialIndex_zero (m₀ l : ℕ) (n : List ℕ) :
    binaryPartialIndex m₀ l n 0 = m₀ := by simp [binaryPartialIndex]

/-- Terminal partial convergent index after all `n.length` steps. -/
@[simp] public theorem binaryPartialIndex_length (m₀ l : ℕ) (n : List ℕ) :
    binaryPartialIndex m₀ l n n.length = m₀ + l * binarySum n := by simp [binaryPartialIndex]

/-- One-step advancement of `binaryPartialIndex` at index `j < n.length`. -/
public theorem binaryPartialIndex_succ (m₀ l : ℕ) (n : List ℕ) {j : ℕ} (hj : j < n.length) :
    binaryPartialIndex m₀ l n (j + 1) = binaryPartialIndex m₀ l n j + 2 ^ n[j] * l := by
  simp only [binaryPartialIndex, List.take_add_one, List.getElem?_eq_getElem hj,
    Option.toList_some, binarySum_append, binarySum_cons, binarySum_nil, add_zero]
  ring

/-- Nested binary (Horner) value `2^{m_0}(1 + 2^{m_1}(1 + \cdots))` from exponent gaps `m`. -/
@[expose] public def nestedBinaryValue : List ℕ → ℕ
  | [] => 0
  | e :: ms => 2 ^ e * (1 + nestedBinaryValue ms)

/-- Base case for `nestedBinaryValue` on the empty gap list. -/
@[simp] public theorem nestedBinaryValue_nil : nestedBinaryValue [] = 0 := rfl

/-- Recursive step for `nestedBinaryValue` on a nonempty gap list. -/
@[simp] public theorem nestedBinaryValue_cons (e : ℕ) (ms : List ℕ) :
    nestedBinaryValue (e :: ms) = 2 ^ e * (1 + nestedBinaryValue ms) := rfl

/-- Horner prefix coefficients `k_j`: `k_0 = 1`, `k_{j + 1} = 2^{m_{q - 1 - j}} k_j + 1`. -/
@[expose] public def nestedHornerCoeff (m : List ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ m.reverse[j]! * nestedHornerCoeff m j + 1

/-- Initial Horner prefix coefficient `k_0 = 1`. -/
@[simp] public theorem nestedHornerCoeff_zero (m : List ℕ) : nestedHornerCoeff m 0 = 1 := rfl

/-- Step recurrence for `nestedHornerCoeff` at `j < m.length`. -/
public theorem nestedHornerCoeff_succ (m : List ℕ) {j : ℕ} (hj : j < m.length) :
    nestedHornerCoeff m (j + 1) = 2 ^ m[m.length - 1 - j] * nestedHornerCoeff m j + 1 := by
  simp only [nestedHornerCoeff]
  rw [getElem!_pos m.reverse j (by simpa using hj), List.getElem_reverse]

private theorem nestedHornerCoeff_cons_of_lt (e : ℕ) (ms : List ℕ) :
    ∀ j, j < ms.length → nestedHornerCoeff (e :: ms) j = nestedHornerCoeff ms j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [nestedHornerCoeff_succ (e :: ms) (by simp; omega),
      nestedHornerCoeff_succ ms (by omega), nestedHornerCoeff_cons_of_lt e ms j (by omega)]
    have hidx : (e :: ms).length - 1 - j = (ms.length - 1 - j) + 1 := by simp; omega
    simp_rw [hidx, List.getElem_cons_succ]

/-- Final Horner relation `2^{m_0} k_{q - 1} = nestedBinaryValue m` for nonempty `m`. -/
public theorem two_pow_head_mul_nestedHornerCoeff {m : List ℕ} (hm : m ≠ []) :
    2 ^ m[0]'(List.length_pos_iff.mpr hm) * nestedHornerCoeff m (m.length - 1) =
      nestedBinaryValue m := by
  match m with
  | [] => exact absurd rfl hm
  | [e] => simp [nestedHornerCoeff_zero, nestedBinaryValue_cons]
  | e :: e' :: ms =>
    have ih := two_pow_head_mul_nestedHornerCoeff (m := e' :: ms) (by simp)
    rw [List.getElem_cons_zero] at ih ⊢
    have hstep := nestedHornerCoeff_succ (e :: e' :: ms) (j := ms.length) (by simp)
    have hprev := nestedHornerCoeff_cons_of_lt e (e' :: ms) ms.length (by simp)
    have hidx : (e :: e' :: ms).length - 1 - ms.length = 1 := by simp
    simp_rw [hidx, List.getElem_cons_succ, List.getElem_cons_zero] at hstep
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [hstep, hprev, nestedBinaryValue_cons, ← ih]; ring

end IndexDecompositions

/-! ### 2. Coupled Operational Cost and Four Fast Convergent Matrix Algorithms -/

section FastAlgorithms

/-- Operational cost counts: `2 \times 2` matrix multiplications and scalar-matrix linear
combinations. -/
@[ext] public structure MatrixEvalCost where
  /-- Number of `2 \times 2` matrix multiplications performed. -/
  matMuls : ℕ
  /-- Number of `2 \times 2` scalar-matrix linear combinations performed. -/
  linCombs : ℕ
  deriving DecidableEq, Repr

public instance : Zero MatrixEvalCost where zero := ⟨0, 0⟩

public instance : Add MatrixEvalCost where
  add a b := ⟨a.matMuls + b.matMuls, a.linCombs + b.linCombs⟩

/-- Matrix multiplication count of the zero operational cost. -/
@[simp] public theorem MatrixEvalCost.zero_matMuls : (0 : MatrixEvalCost).matMuls = 0 := rfl

/-- Linear-combination count of the zero operational cost. -/
@[simp] public theorem MatrixEvalCost.zero_linCombs : (0 : MatrixEvalCost).linCombs = 0 := rfl

/-- Additivity of matrix multiplication counts. -/
@[simp] public theorem MatrixEvalCost.add_matMuls (a b : MatrixEvalCost) :
    (a + b).matMuls = a.matMuls + b.matMuls := rfl

/-- Additivity of linear-combination counts. -/
@[simp] public theorem MatrixEvalCost.add_linCombs (a b : MatrixEvalCost) :
    (a + b).linCombs = a.linCombs + b.linCombs := rfl

variable {R : Type*} [CommRing R]

/-- Initial period-step setup computing
`(\Psi_{m_0}, \Psi_{m_0 + l}, \Psi_{m_0}^{-1}\Psi_{m_0 + l})` coupled with its exact matrix
multiplication count (`1` when `m_0 = r`, else `3`). -/
public noncomputable def initPeriodStepWithCost (c : ℕ → R) (r m₀ l : ℕ) :
    (Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) ×
      MatrixEvalCost :=
  let psiM0 := convergentMatrix c m₀
  if m₀ = r then
    let psiM0PlusL := convergentMatrix c (r + l)
    ((psiM0, psiM0PlusL, psiM0⁻¹ * psiM0PlusL), ⟨1, 0⟩)
  else
    let periodMat := convergentMatrix c (r + l) * (convergentMatrix c r)⁻¹
    let psiM0PlusL := periodMat * psiM0
    ((psiM0, psiM0PlusL, psiM0⁻¹ * psiM0PlusL), ⟨3, 0⟩)

/-- Initial period-step setup computing
`(\Psi_{m_0}, \Psi_{m_0 + l}, \Psi_{m_0}^{-1}\Psi_{m_0 + l})`. -/
public noncomputable def initPeriodStep (c : ℕ → R) (r m₀ l : ℕ) :
    Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R :=
  (initPeriodStepWithCost c r m₀ l).1

/-- Matrix multiplication count performed by `initPeriodStepWithCost`: `1` if `m_0 = r`,
else `3`. -/
public theorem initPeriodStepWithCost_matMuls (c : ℕ → R) (r m₀ l : ℕ) :
    (initPeriodStepWithCost c r m₀ l).2.matMuls = if m₀ = r then 1 else 3 := by
  dsimp only [initPeriodStepWithCost]; split_ifs <;> rfl

/-- Linear-combination count performed by `initPeriodStepWithCost`: `0`. -/
public theorem initPeriodStepWithCost_linCombs (c : ℕ → R) (r m₀ l : ℕ) :
    (initPeriodStepWithCost c r m₀ l).2.linCombs = 0 := by
  dsimp only [initPeriodStepWithCost]; split_ifs <;> rfl

private theorem initPeriodStep_spec {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) :
    initPeriodStep c r m₀ l = (convergentMatrix c m₀, convergentMatrix c (m₀ + l),
      (convergentMatrix c m₀)⁻¹ * convergentMatrix c (m₀ + l)) := by
  dsimp only [initPeriodStep, initPeriodStepWithCost]; split_ifs with h
  · subst h; rfl
  · rw [hper.convergentMatrix_add_period hm₀]

private def doubleTraceLoopWithCost (t : ℕ → R) (l k : ℕ)
    (base cur : Matrix (Fin 2) (Fin 2) R) (i e : ℕ) :
    Matrix (Fin 2) (Fin 2) R × MatrixEvalCost :=
  if _ : i < e then
    let next := t (k * 2 ^ i) • cur - (-1 : R) ^ (2 ^ i * k * l) • base
    let (res, cost) := doubleTraceLoopWithCost t l k base next (i + 1) e
    (res, ⟨0, 1⟩ + cost)
  else (cur, 0)
termination_by e - i

private theorem doubleTraceLoopWithCost_cost (t : ℕ → R) (l k : ℕ)
    (base cur : Matrix (Fin 2) (Fin 2) R) (i e : ℕ) :
    (doubleTraceLoopWithCost t l k base cur i e).2 = ⟨0, e - i⟩ := by
  induction hrem : e - i generalizing i cur with
  | zero =>
    have hge : e ≤ i := by omega
    unfold doubleTraceLoopWithCost; simp only [Nat.not_lt.mpr hge, ↓reduceDIte]
    ext
    · simp
    · simp
  | succ rem ih =>
    have hlt : i < e := by omega
    unfold doubleTraceLoopWithCost; simp only [hlt, ↓reduceDIte]
    rw [ih _ (i + 1) (by omega)]
    ext
    · simp
    · simp; omega

private theorem doubleTraceLoopWithCost_spec {c : ℕ → R} {t : ℕ → R} {r l idx k : ℕ}
    (hper : HasPeriodFrom c r l) (hidx : r ≤ idx) (e : ℕ)
    (ht : ∀ i < e, t (k * 2 ^ i) = periodTrace c r l (k * 2 ^ i)) :
    ∀ i ≤ e, (doubleTraceLoopWithCost t l k (convergentMatrix c idx)
      (convergentMatrix c (idx + 2 ^ i * k * l)) i e).1 =
        convergentMatrix c (idx + 2 ^ e * k * l) := by
  intro i hi
  induction hrem : e - i generalizing i with
  | zero =>
    obtain rfl : i = e := by omega
    unfold doubleTraceLoopWithCost; simp
  | succ rem ih =>
    have hlt : i < e := by omega
    unfold doubleTraceLoopWithCost; split_ifs
    have hstep : t (k * 2 ^ i) • convergentMatrix c (idx + 2 ^ i * k * l) -
        (-1 : R) ^ (2 ^ i * k * l) • convergentMatrix c idx =
        convergentMatrix c (idx + 2 ^ (i + 1) * k * l) := by
      rw [ht i hlt, mul_comm k (2 ^ i)]
      simpa only [Nat.add_sub_cancel] using
        (convergentMatrix_doubling hper (i := i + 1) (by omega) k hidx).symm
    dsimp only; rw [hstep]; exact ih (i + 1) (by omega) (by omega)

private def binaryTraceLoopWithCost (t : ℕ → R) (l : ℕ) (stepB : Matrix (Fin 2) (Fin 2) R)
    (acc : Matrix (Fin 2) (Fin 2) R) : List ℕ → Matrix (Fin 2) (Fin 2) R × MatrixEvalCost
  | [] => (acc, 0)
  | e :: es =>
    let (dbl, c1) := doubleTraceLoopWithCost t l 1 acc (acc * stepB) 0 e
    let (res, c2) := binaryTraceLoopWithCost t l stepB dbl es
    (res, ⟨1, 0⟩ + c1 + c2)

/-- **Binary additive trace-doubling convergent evaluation** with coupled operational cost:
computes `\Psi_{m_0 + l \sum_j 2^{n_j}}` together with exact multiplication and linear-combination
counts. -/
public noncomputable def binaryTraceConvergentMatrixWithCost (c : ℕ → R) (t : ℕ → R)
    (r m₀ l : ℕ) (n : List ℕ) : Matrix (Fin 2) (Fin 2) R × MatrixEvalCost :=
  let ((psiM0, psiM0PlusL, stepB), c0) := initPeriodStepWithCost c r m₀ l
  match n with
  | [] => (psiM0, c0)
  | e :: es =>
    let (dbl, c1) := doubleTraceLoopWithCost t l 1 psiM0 psiM0PlusL 0 e
    let (res, c2) := binaryTraceLoopWithCost t l stepB dbl es
    (res, c0 + c1 + c2)

/-- **Binary additive trace-doubling convergent evaluation**: computes
`\Psi_{m_0 + l \sum_j 2^{n_j}}`. -/
public noncomputable def binaryTraceConvergentMatrix (c : ℕ → R) (t : ℕ → R) (r m₀ l : ℕ)
    (n : List ℕ) : Matrix (Fin 2) (Fin 2) R :=
  (binaryTraceConvergentMatrixWithCost c t r m₀ l n).1

/-- Trace exponents `s` (for `t_{2^s}`) accessed by `binaryTraceConvergentMatrix`. -/
@[expose] public def binaryTraceAccessedExponents (n : List ℕ) : List ℕ := n.flatMap List.range

private theorem binaryTraceLoopWithCost_cost (t : ℕ → R) (l : ℕ)
    (stepB acc : Matrix (Fin 2) (Fin 2) R) (n : List ℕ) :
    (binaryTraceLoopWithCost t l stepB acc n).2 = ⟨n.length, n.sum⟩ := by
  induction n generalizing acc with
  | nil => rfl
  | cons e es ih =>
    simp only [binaryTraceLoopWithCost, doubleTraceLoopWithCost_cost, Nat.sub_zero, ih]
    ext <;> simp [Nat.add_comm]

/-- Matrix multiplication count of `binaryTraceConvergentMatrixWithCost` on nonempty `n`. -/
public theorem binaryTraceConvergentMatrixWithCost_matMuls (c t : ℕ → R) (r m₀ l : ℕ)
    {n : List ℕ} (hn : n ≠ []) :
    (binaryTraceConvergentMatrixWithCost c t r m₀ l n).2.matMuls =
      if m₀ = r then n.length else n.length + 2 := by
  match n with
  | [] => exact absurd rfl hn
  | e :: es =>
    simp only [binaryTraceConvergentMatrixWithCost, MatrixEvalCost.add_matMuls,
      initPeriodStepWithCost_matMuls, doubleTraceLoopWithCost_cost, binaryTraceLoopWithCost_cost,
      List.length_cons]
    split_ifs <;> omega

/-- Linear-combination count of `binaryTraceConvergentMatrixWithCost`: `n.sum`. -/
public theorem binaryTraceConvergentMatrixWithCost_linCombs (c t : ℕ → R) (r m₀ l : ℕ)
    (n : List ℕ) :
    (binaryTraceConvergentMatrixWithCost c t r m₀ l n).2.linCombs = n.sum := by
  cases n with
  | nil => simp [binaryTraceConvergentMatrixWithCost, initPeriodStepWithCost_linCombs]
  | cons e es =>
    simp [binaryTraceConvergentMatrixWithCost, initPeriodStepWithCost_linCombs,
      doubleTraceLoopWithCost_cost, binaryTraceLoopWithCost_cost]

/-- For strictly increasing nonempty `n`, `binaryTraceAccessedExponents n` covers
`{0, ..., n.getLast - 1}`. -/
public theorem binaryTraceAccessedExponents_eq_range {n : List ℕ} (hn : n ≠ [])
    (hinc : n.Pairwise (· < ·)) (k : ℕ) :
    k ∈ binaryTraceAccessedExponents n ↔ k < n.getLast hn := by
  simp only [binaryTraceAccessedExponents, List.mem_flatMap, List.mem_range]
  refine ⟨?_, fun hk ↦ ⟨n.getLast hn, List.getLast_mem hn, hk⟩⟩
  rintro ⟨e, he, hke⟩
  have hle : e ≤ n.getLast hn := by
    rw [List.getLast_eq_getElem]; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    by_cases heq : idx = n.length - 1
    · subst heq; exact le_rfl
    · exact ((List.pairwise_iff_getElem.mp hinc) idx (n.length - 1) hidx (by omega) (by omega)).le
  omega

private theorem binaryTraceLoopWithCost_spec {c : ℕ → R} {t : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (es : List ℕ)
    (ht : ∀ s ∈ binaryTraceAccessedExponents es, t (2 ^ s) = periodTrace c r l (2 ^ s)) :
    ∀ k : ℕ, (binaryTraceLoopWithCost t l
      ((convergentMatrix c m₀)⁻¹ * convergentMatrix c (m₀ + l))
      (convergentMatrix c (m₀ + k * l)) es).1 = convergentMatrix c (m₀ + (k + binarySum es) * l) :=
  by
  induction es with
  | nil => intro k; simp [binaryTraceLoopWithCost]
  | cons e es ih =>
    intro k; simp only [binaryTraceLoopWithCost]
    have hm1 : convergentMatrix c (m₀ + k * l) *
        ((convergentMatrix c m₀)⁻¹ * convergentMatrix c (m₀ + l)) =
        convergentMatrix c ((m₀ + k * l) + 2 ^ 0 * 1 * l) := by
      rw [show (m₀ + k * l) + 2 ^ 0 * 1 * l = m₀ + (k + 1) * l by ring]
      exact hper.convergentMatrix_add_mul_mul_step hm₀ k
    have hte : ∀ i < e, t (1 * 2 ^ i) = periodTrace c r l (1 * 2 ^ i) := fun i hi ↦ by
      simpa only [one_mul] using ht i (by simp [binaryTraceAccessedExponents, hi])
    rw [hm1,
      doubleTraceLoopWithCost_spec hper (hm₀.trans (Nat.le_add_right _ _)) e hte 0 (Nat.zero_le e),
      show (m₀ + k * l) + 2 ^ e * 1 * l = m₀ + (k + 2 ^ e) * l by ring,
      ih fun s hs ↦ ht s (by
        simp only [binaryTraceAccessedExponents, List.mem_flatMap, List.mem_cons] at hs ⊢
        rcases hs with ⟨a, ha, has⟩
        exact ⟨a, Or.inr ha, has⟩)]
    congr 1; simp only [binarySum_cons]; ring

/-- Correctness of `binaryTraceConvergentMatrix`: produces
`\Psi_{m_0 + l \cdot \mathrm{binarySum}(n)}`. -/
public theorem binaryTraceConvergentMatrix_eq {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (n : List ℕ) :
    binaryTraceConvergentMatrix c (periodTrace c r l) r m₀ l n =
      convergentMatrix c (m₀ + l * binarySum n) := by
  have hsetup := initPeriodStep_spec (R := R) hper hm₀
  dsimp only [initPeriodStep] at hsetup
  simp only [binaryTraceConvergentMatrix, binaryTraceConvergentMatrixWithCost]
  rcases hinit : initPeriodStepWithCost c r m₀ l with ⟨⟨psiM0, psiM0PlusL, stepB⟩, c0⟩
  rw [hinit] at hsetup; cases hsetup
  rcases n with _ | ⟨e, es⟩
  · simp
  · dsimp only
    have hstep := doubleTraceLoopWithCost_spec (t := periodTrace c r l) (k := 1) hper hm₀ e
      (fun _ _ ↦ rfl) 0 (Nat.zero_le e)
    simp only [pow_zero, one_mul, mul_one] at hstep
    rw [hstep, binaryTraceLoopWithCost_spec hper hm₀ es (fun _ _ ↦ rfl) (2 ^ e)]
    congr 1; simp only [binarySum_cons]; ring

private def hornerTraceLoopWithCost (t : ℕ → R) (l : ℕ)
    (base stepB cur : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    List ℕ → Matrix (Fin 2) (Fin 2) R × MatrixEvalCost
  | [] => (cur, 0)
  | [e] => doubleTraceLoopWithCost t l k base cur 0 e
  | e :: e' :: es =>
    let (dbl, c1) := doubleTraceLoopWithCost t l k base cur 0 e
    let (res, c2) :=
      hornerTraceLoopWithCost t l base stepB (dbl * stepB) (2 ^ e * k + 1) (e' :: es)
    (res, c1 + ⟨1, 0⟩ + c2)

/-- **Nested-binary (Horner) additive trace-doubling convergent evaluation** with coupled
operational cost: computes `\Psi_{m_0 + l \cdot \mathrm{nestedBinaryValue}(m)}` via Horner nesting
along `m.reverse`. -/
public noncomputable def hornerTraceConvergentMatrixWithCost (c : ℕ → R) (t : ℕ → R)
    (r m₀ l : ℕ) (m : List ℕ) : Matrix (Fin 2) (Fin 2) R × MatrixEvalCost :=
  let ((psiM0, psiM0PlusL, stepB), c0) := initPeriodStepWithCost c r m₀ l
  match m.reverse with
  | [] => (psiM0, c0)
  | revM =>
    let (res, c1) := hornerTraceLoopWithCost t l psiM0 stepB psiM0PlusL 1 revM
    (res, c0 + c1)

/-- **Nested-binary (Horner) additive trace-doubling convergent evaluation**: computes
`\Psi_{m_0 + l \cdot \mathrm{nestedBinaryValue}(m)}` via Horner nesting along `m.reverse`. -/
public noncomputable def hornerTraceConvergentMatrix (c : ℕ → R) (t : ℕ → R) (r m₀ l : ℕ)
    (m : List ℕ) : Matrix (Fin 2) (Fin 2) R :=
  (hornerTraceConvergentMatrixWithCost c t r m₀ l m).1

/-- Trace indices `nestedHornerCoeff m j * 2 ^ i` accessed by `hornerTraceConvergentMatrix`. -/
@[expose] public def hornerTraceAccessedIndices (m : List ℕ) : List ℕ :=
  (List.range m.length).flatMap fun j ↦
    (List.range m[m.length - 1 - j]!).map fun i ↦ nestedHornerCoeff m j * 2 ^ i

/-- Membership characterization for `hornerTraceAccessedIndices`. -/
public theorem mem_hornerTraceAccessedIndices_iff (m : List ℕ) (s : ℕ) :
    s ∈ hornerTraceAccessedIndices m ↔
      ∃ j < m.length, ∃ i < m[m.length - 1 - j]!, s = nestedHornerCoeff m j * 2 ^ i := by
  simp only [hornerTraceAccessedIndices, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨fun ⟨j, hj, i, hi, h⟩ ↦ ⟨j, hj, i, hi, h.symm⟩,
    fun ⟨j, hj, i, hi, h⟩ ↦ ⟨j, hj, i, hi, h.symm⟩⟩

private theorem hornerTraceLoopWithCost_cost (t : ℕ → R) (l : ℕ)
    (base stepB : Matrix (Fin 2) (Fin 2) R) :
    ∀ (revM : List ℕ) (cur : Matrix (Fin 2) (Fin 2) R) (k : ℕ), revM ≠ [] →
      (hornerTraceLoopWithCost t l base stepB cur k revM).2 = ⟨revM.length - 1, revM.sum⟩
  | [], _, _, h => absurd rfl h
  | [e], cur, k, _ => by
    simp [hornerTraceLoopWithCost, doubleTraceLoopWithCost_cost]
  | e :: e' :: es, cur, k, _ => by
    have ih := hornerTraceLoopWithCost_cost t l base stepB (e' :: es)
      ((doubleTraceLoopWithCost t l k base cur 0 e).1 * stepB) (2 ^ e * k + 1) (by simp)
    simp only [hornerTraceLoopWithCost, doubleTraceLoopWithCost_cost, Nat.sub_zero, ih]
    ext
    · simp; omega
    · simp

/-- Matrix multiplication count of `hornerTraceConvergentMatrixWithCost` on nonempty `m`. -/
public theorem hornerTraceConvergentMatrixWithCost_matMuls (c t : ℕ → R) (r m₀ l : ℕ)
    {m : List ℕ} (hm : m ≠ []) :
    (hornerTraceConvergentMatrixWithCost c t r m₀ l m).2.matMuls =
      if m₀ = r then m.length else m.length + 2 := by
  have hrev : m.reverse ≠ [] := by simpa using hm
  simp only [hornerTraceConvergentMatrixWithCost]
  rcases hrev_eq : m.reverse with _ | ⟨e, es⟩
  · exact absurd hrev_eq hrev
  · have hloop := hornerTraceLoopWithCost_cost t l (initPeriodStepWithCost c r m₀ l).1.1
      (initPeriodStepWithCost c r m₀ l).1.2.2 (e :: es) (initPeriodStepWithCost c r m₀ l).1.2.1 1
      (by simp)
    have hlen : (e :: es).length = m.length := by rw [← hrev_eq, List.length_reverse]
    have hpos : 1 ≤ m.length := List.length_pos_iff.mpr hm
    simp only [MatrixEvalCost.add_matMuls, hloop, initPeriodStepWithCost_matMuls, hlen]
    split_ifs <;> omega

/-- Linear-combination count of `hornerTraceConvergentMatrixWithCost`: `m.sum`. -/
public theorem hornerTraceConvergentMatrixWithCost_linCombs (c t : ℕ → R) (r m₀ l : ℕ)
    (m : List ℕ) :
    (hornerTraceConvergentMatrixWithCost c t r m₀ l m).2.linCombs = m.sum := by
  simp only [hornerTraceConvergentMatrixWithCost]
  cases hm : m.reverse with
  | nil => simp [initPeriodStepWithCost_linCombs, List.reverse_eq_nil_iff.mp hm]
  | cons e es =>
    have hloop := hornerTraceLoopWithCost_cost t l (initPeriodStepWithCost c r m₀ l).1.1
      (initPeriodStepWithCost c r m₀ l).1.2.2 (e :: es) (initPeriodStepWithCost c r m₀ l).1.2.1 1
      (by simp)
    have hsum : (e :: es).sum = m.sum := by rw [← hm, List.sum_reverse]
    simp [MatrixEvalCost.add_linCombs, initPeriodStepWithCost_linCombs, hloop, hsum]

private theorem hornerTraceLoopWithCost_spec {c : ℕ → R} {t : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (m : List ℕ) :
    ∀ (j : ℕ), j < m.length →
      (∀ idx ∈ hornerTraceAccessedIndices m, t idx = periodTrace c r l idx) →
      (hornerTraceLoopWithCost t l (convergentMatrix c m₀)
        ((convergentMatrix c m₀)⁻¹ * convergentMatrix c (m₀ + l))
        (convergentMatrix c (m₀ + nestedHornerCoeff m j * l))
        (nestedHornerCoeff m j) (m.reverse.drop j)).1 =
        convergentMatrix c (m₀ + l * nestedBinaryValue m) := by
  intro j hj ht
  induction hrem_eq : m.reverse.length - 1 - j generalizing j with
  | zero =>
    obtain rfl : j = m.length - 1 := by simp at hrem_eq; omega
    have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hti : ∀ i < m[m.length - 1 - (m.length - 1)],
        t (nestedHornerCoeff m (m.length - 1) * 2 ^ i) =
          periodTrace c r l (nestedHornerCoeff m (m.length - 1) * 2 ^ i) :=
      fun i hi ↦ ht _ ((mem_hornerTraceAccessedIndices_iff m _).mpr ⟨m.length - 1, hj, i, by
        rwa [getElem!_pos m (m.length - 1 - (m.length - 1)) (by omega)], rfl⟩)
    rw [List.drop_eq_getElem_cons (by simpa using hj), List.getElem_reverse,
      List.drop_of_length_le (by simp; omega)]
    simp only [hornerTraceLoopWithCost]
    have hstep := doubleTraceLoopWithCost_spec hper hm₀ m[m.length - 1 - (m.length - 1)] hti 0
      (Nat.zero_le _)
    simp only [pow_zero, one_mul] at hstep; rw [hstep]; congr 1
    have hhead := two_pow_head_mul_nestedHornerCoeff hm_ne
    have hsub0 : m.length - 1 - (m.length - 1) = 0 := Nat.sub_self _
    simp_rw [hsub0]; rw [← hhead]; ring
  | succ rem ih =>
    have hti : ∀ i < m[m.length - 1 - j],
        t (nestedHornerCoeff m j * 2 ^ i) = periodTrace c r l (nestedHornerCoeff m j * 2 ^ i) :=
      fun i hi ↦ ht _ ((mem_hornerTraceAccessedIndices_iff m _).mpr ⟨j, hj, i, by
        rwa [getElem!_pos m (m.length - 1 - j) (by omega)], rfl⟩)
    rw [List.drop_eq_getElem_cons (by simpa using hj), List.getElem_reverse]
    cases htail : m.reverse.drop (j + 1) with
    | nil =>
      have hlen0 : (m.reverse.drop (j + 1)).length = 0 := by simp [htail]
      simp at hlen0 hrem_eq; omega
    | cons _ _ =>
      simp only [hornerTraceLoopWithCost]
      have hstep := doubleTraceLoopWithCost_spec hper hm₀ m[m.length - 1 - j] hti 0 (Nat.zero_le _)
      simp only [pow_zero, one_mul] at hstep
      rw [hstep, show m₀ + 2 ^ m[m.length - 1 - j] * nestedHornerCoeff m j * l =
          m₀ + (2 ^ m[m.length - 1 - j] * nestedHornerCoeff m j) * l by ring,
        hper.convergentMatrix_add_mul_mul_step hm₀ _, ← nestedHornerCoeff_succ m hj, ← htail]
      exact ih (j + 1) (by simp at hrem_eq; omega) (by simp at hrem_eq ⊢; omega)

/-- Correctness of `hornerTraceConvergentMatrix` given valid trace values on
`hornerTraceAccessedIndices m`. -/
public theorem hornerTraceConvergentMatrix_eq_of_trace_eq {c : ℕ → R} {t : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (m : List ℕ)
    (ht : ∀ idx ∈ hornerTraceAccessedIndices m, t idx = periodTrace c r l idx) :
    hornerTraceConvergentMatrix c t r m₀ l m = convergentMatrix c (m₀ + l * nestedBinaryValue m) :=
  by
  have hsetup := initPeriodStep_spec (R := R) hper hm₀
  dsimp only [initPeriodStep] at hsetup
  simp only [hornerTraceConvergentMatrix, hornerTraceConvergentMatrixWithCost]
  rcases hinit : initPeriodStepWithCost c r m₀ l with ⟨⟨psiM0, psiM0PlusL, stepB⟩, c0⟩
  rw [hinit] at hsetup; cases hsetup
  rcases hrev : m.reverse with _ | ⟨e, es⟩
  · obtain rfl : m = [] := List.reverse_eq_nil_iff.mp hrev; simp
  · dsimp only
    have hm_pos : 0 < m.length := by
      have : m.reverse.length = es.length + 1 := by simp [hrev]
      simp at this; omega
    simpa only [List.drop_zero, nestedHornerCoeff_zero, hrev, one_mul] using
      hornerTraceLoopWithCost_spec hper hm₀ m 0 hm_pos ht

/-- Correctness of `hornerTraceConvergentMatrix` with the exact trace function
`periodTrace c r l`. -/
public theorem hornerTraceConvergentMatrix_eq {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (m : List ℕ) :
    hornerTraceConvergentMatrix c (periodTrace c r l) r m₀ l m =
      convergentMatrix c (m₀ + l * nestedBinaryValue m) :=
  hornerTraceConvergentMatrix_eq_of_trace_eq hper hm₀ m fun _ _ ↦ rfl

private def repeatSquareWithCost (P : Matrix (Fin 2) (Fin 2) R) :
    ℕ → Matrix (Fin 2) (Fin 2) R × MatrixEvalCost
  | 0 => (P, 0)
  | k + 1 =>
    let (res, c) := repeatSquareWithCost (P * P) k
    (res, ⟨1, 0⟩ + c)

private theorem repeatSquareWithCost_spec (P : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    (repeatSquareWithCost P k).1 = P ^ (2 ^ k) ∧ (repeatSquareWithCost P k).2 = ⟨k, 0⟩ := by
  induction k generalizing P with
  | zero =>
    refine ⟨by simp [repeatSquareWithCost], ?_⟩
    ext <;> simp [repeatSquareWithCost]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (P * P)
    simp only [repeatSquareWithCost]
    refine ⟨?_, ?_⟩
    · rw [h1, ← sq, ← pow_mul, pow_succ']
    · rw [h2]; ext
      · simp; omega
      · simp

private def binaryPowLoopWithCost (acc P : Matrix (Fin 2) (Fin 2) R) (prevExp : ℕ) :
    List ℕ → Matrix (Fin 2) (Fin 2) R × MatrixEvalCost
  | [] => (acc, 0)
  | e :: es =>
    let (P', c1) := repeatSquareWithCost P (e - prevExp)
    let (res, c2) := binaryPowLoopWithCost (acc * P') P' e es
    (res, c1 + ⟨1, 0⟩ + c2)

/-- **Binary multiplicative matrix-squaring convergent evaluation** with coupled operational
cost: computes `\Psi_{m_0 + l \sum_j 2^{n_j}}` for sorted exponents `n` using only matrix
squarings and multiplications (`0` traces). -/
public noncomputable def binaryPowConvergentMatrixWithCost (c : ℕ → R) (r m₀ l : ℕ)
    (n : List ℕ) : Matrix (Fin 2) (Fin 2) R × MatrixEvalCost :=
  let ((psiM0, _, stepB), c0) := initPeriodStepWithCost c r m₀ l
  let (res, c1) := binaryPowLoopWithCost psiM0 stepB 0 n
  (res, c0 + c1)

/-- **Binary multiplicative matrix-squaring convergent evaluation**: computes
`\Psi_{m_0 + l \sum_j 2^{n_j}}` for sorted exponents `n` using only matrix squarings and
multiplications (`0` traces). -/
public noncomputable def binaryPowConvergentMatrix (c : ℕ → R) (r m₀ l : ℕ) (n : List ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  (binaryPowConvergentMatrixWithCost c r m₀ l n).1

private theorem getLastD_mem_of_ne_nil : ∀ (l : List ℕ) (d : ℕ), l ≠ [] → l.getLastD d ∈ l
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp
  | _ :: b :: bs, _, _ => by
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem _ (getLastD_mem_of_ne_nil (b :: bs) _ (by simp))

private theorem binaryPowLoopWithCost_cost :
    ∀ (n : List ℕ) (acc P : Matrix (Fin 2) (Fin 2) R) (prevExp : ℕ),
      (∀ e ∈ n, prevExp ≤ e) → n.Pairwise (· ≤ ·) →
      (binaryPowLoopWithCost acc P prevExp n).2 =
        ⟨if n = [] then 0 else n.getLastD 0 - prevExp + n.length, 0⟩
  | [], _, _, _, _, _ => rfl
  | [e], acc, P, prevExp, hle, _ => by
    have := hle e List.mem_cons_self
    simp only [binaryPowLoopWithCost, (repeatSquareWithCost_spec P (e - prevExp)).2,
      reduceCtorEq, ↓reduceIte, List.getLastD_cons, List.getLastD_nil, List.length_singleton]
    ext <;> simp
  | e :: e' :: es, acc, P, prevExp, hle, hpw => by
    rw [List.pairwise_cons] at hpw
    have h1 := hle e List.mem_cons_self
    set P' := (repeatSquareWithCost P (e - prevExp)).1
    have ih := binaryPowLoopWithCost_cost (e' :: es) (acc * P') P' e
      (fun x hx ↦ hpw.1 x hx) hpw.2
    have hlast_le : e ≤ (e' :: es).getLastD 0 :=
      hpw.1 _ (getLastD_mem_of_ne_nil (e' :: es) 0 (by simp))
    have hlast_eq : (e :: e' :: es).getLastD 0 = (e' :: es).getLastD 0 := by simp
    rw [binaryPowLoopWithCost]
    dsimp only
    rw [(repeatSquareWithCost_spec P (e - prevExp)).2, ih]
    simp only [reduceCtorEq, ↓reduceIte, List.length_cons, hlast_eq]
    ext
    · simp only [MatrixEvalCost.add_matMuls]; omega
    · simp

/-- Matrix multiplication count of `binaryPowConvergentMatrixWithCost` on sorted `n`. -/
public theorem binaryPowConvergentMatrixWithCost_matMuls (c : ℕ → R) (r m₀ l : ℕ)
    {n : List ℕ} (hpw : n.Pairwise (· ≤ ·)) :
    (binaryPowConvergentMatrixWithCost c r m₀ l n).2.matMuls =
      if m₀ = r then n.getLastD 0 + n.length + 1 else n.getLastD 0 + n.length + 3 := by
  have h := binaryPowLoopWithCost_cost n (initPeriodStepWithCost c r m₀ l).1.1
    (initPeriodStepWithCost c r m₀ l).1.2.2 0 (fun _ _ ↦ Nat.zero_le _) hpw
  simp only [binaryPowConvergentMatrixWithCost, MatrixEvalCost.add_matMuls,
    initPeriodStepWithCost_matMuls, h]
  cases n with
  | nil => simp
  | cons _ _ => simp; split_ifs <;> omega

/-- Linear-combination count of `binaryPowConvergentMatrixWithCost`: `0`. -/
public theorem binaryPowConvergentMatrixWithCost_linCombs (c : ℕ → R) (r m₀ l : ℕ)
    (n : List ℕ) :
    (binaryPowConvergentMatrixWithCost c r m₀ l n).2.linCombs = 0 := by
  suffices ∀ (k : List ℕ) (acc P : Matrix (Fin 2) (Fin 2) R) (p : ℕ),
      (binaryPowLoopWithCost acc P p k).2.linCombs = 0 by
    simp [binaryPowConvergentMatrixWithCost, initPeriodStepWithCost_linCombs, this]
  intro k; induction k with
  | nil => intros; rfl
  | cons e es ih =>
    intro acc P p
    simp [binaryPowLoopWithCost, (repeatSquareWithCost_spec P (e - p)).2, ih]

private theorem binaryPowLoopWithCost_spec (stepB : Matrix (Fin 2) (Fin 2) R) :
    ∀ (n : List ℕ) (prevExp : ℕ) (acc : Matrix (Fin 2) (Fin 2) R),
      (∀ e ∈ n, prevExp ≤ e) → n.Pairwise (· ≤ ·) →
      (binaryPowLoopWithCost acc (stepB ^ (2 ^ prevExp)) prevExp n).1 =
        acc * stepB ^ (binarySum n)
  | [], _, acc, _, _ => by simp [binaryPowLoopWithCost]
  | e :: es, prevExp, acc, hle, hpw => by
    rw [List.pairwise_cons] at hpw; have he := hle e List.mem_cons_self
    simp only [binaryPowLoopWithCost, (repeatSquareWithCost_spec _ _).1]
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le he,
      binaryPowLoopWithCost_spec stepB es e (acc * stepB ^ (2 ^ e))
        (fun x hx ↦ hpw.1 x hx) hpw.2,
      Matrix.mul_assoc, ← pow_add, binarySum_cons]

/-- Correctness of `binaryPowConvergentMatrix` on sorted exponent lists `n`. -/
public theorem binaryPowConvergentMatrix_eq {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) {n : List ℕ} (hpw : n.Pairwise (· ≤ ·)) :
    binaryPowConvergentMatrix c r m₀ l n = convergentMatrix c (m₀ + l * binarySum n) := by
  have hsetup := initPeriodStep_spec (R := R) hper hm₀
  dsimp only [initPeriodStep] at hsetup
  simp only [binaryPowConvergentMatrix, binaryPowConvergentMatrixWithCost]
  rcases hinit : initPeriodStepWithCost c r m₀ l with ⟨⟨psiM0, psiM0PlusL, stepB⟩, c0⟩
  rw [hinit] at hsetup; cases hsetup
  set B := (convergentMatrix c m₀)⁻¹ * convergentMatrix c (m₀ + l)
  rw [mul_comm l (binarySum n), hper.convergentMatrix_add_mul hm₀ (binarySum n)]
  simpa only [pow_zero, pow_one] using binaryPowLoopWithCost_spec B n 0 (convergentMatrix c m₀)
    (fun _ _ ↦ Nat.zero_le _) hpw

private def hornerPowAuxWithCost (stepB : Matrix (Fin 2) (Fin 2) R) :
    List ℕ → Matrix (Fin 2) (Fin 2) R × MatrixEvalCost
  | [] => (1, 0)
  | [e] => repeatSquareWithCost stepB e
  | e :: e' :: es =>
    let (sub, c1) := hornerPowAuxWithCost stepB (e' :: es)
    let (res, c2) := repeatSquareWithCost (sub * stepB) e
    (res, c1 + ⟨1, 0⟩ + c2)

/-- **Nested-binary (Horner) multiplicative matrix-squaring convergent evaluation** with coupled
operational cost: computes `\Psi_{m_0 + l \cdot \mathrm{nestedBinaryValue}(m)}` via Horner
matrix squarings (`0` traces). -/
public noncomputable def hornerPowConvergentMatrixWithCost (c : ℕ → R) (r m₀ l : ℕ)
    (m : List ℕ) : Matrix (Fin 2) (Fin 2) R × MatrixEvalCost :=
  let ((psiM0, _, stepB), c0) := initPeriodStepWithCost c r m₀ l
  match m with
  | [] => (psiM0, c0)
  | _ :: _ =>
    let (p, c1) := hornerPowAuxWithCost stepB m
    (psiM0 * p, c0 + ⟨1, 0⟩ + c1)

/-- **Nested-binary (Horner) multiplicative matrix-squaring convergent evaluation**: computes
`\Psi_{m_0 + l \cdot \mathrm{nestedBinaryValue}(m)}` via Horner matrix squarings (`0` traces). -/
public noncomputable def hornerPowConvergentMatrix (c : ℕ → R) (r m₀ l : ℕ) (m : List ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  (hornerPowConvergentMatrixWithCost c r m₀ l m).1

private theorem hornerPowAuxWithCost_cost (stepB : Matrix (Fin 2) (Fin 2) R) :
    ∀ m : List ℕ, m ≠ [] → (hornerPowAuxWithCost stepB m).2 = ⟨m.sum + (m.length - 1), 0⟩
  | [], h => absurd rfl h
  | [e], _ => by simp [hornerPowAuxWithCost, (repeatSquareWithCost_spec stepB e).2]
  | e :: e' :: es, _ => by
    have ih := hornerPowAuxWithCost_cost stepB (e' :: es) (by simp)
    simp only [hornerPowAuxWithCost, ih, (repeatSquareWithCost_spec _ e).2]
    ext
    · simp; omega
    · simp

/-- Matrix multiplication count of `hornerPowConvergentMatrixWithCost` on nonempty `m`. -/
public theorem hornerPowConvergentMatrixWithCost_matMuls (c : ℕ → R) (r m₀ l : ℕ)
    {m : List ℕ} (hm : m ≠ []) :
    (hornerPowConvergentMatrixWithCost c r m₀ l m).2.matMuls =
      if m₀ = r then m.sum + m.length + 1 else m.sum + m.length + 3 := by
  match m with
  | [] => exact absurd rfl hm
  | e :: es =>
    simp only [hornerPowConvergentMatrixWithCost, MatrixEvalCost.add_matMuls,
      initPeriodStepWithCost_matMuls, hornerPowAuxWithCost_cost _ (e :: es) (by simp),
      List.length_cons]
    split_ifs <;> omega

/-- Linear-combination count of `hornerPowConvergentMatrixWithCost`: `0`. -/
public theorem hornerPowConvergentMatrixWithCost_linCombs (c : ℕ → R) (r m₀ l : ℕ)
    (m : List ℕ) :
    (hornerPowConvergentMatrixWithCost c r m₀ l m).2.linCombs = 0 := by
  cases m with
  | nil => simp [hornerPowConvergentMatrixWithCost, initPeriodStepWithCost_linCombs]
  | cons e es =>
    simp [hornerPowConvergentMatrixWithCost, initPeriodStepWithCost_linCombs,
      hornerPowAuxWithCost_cost _ (e :: es) (by simp)]

private theorem hornerPowAuxWithCost_eq (stepB : Matrix (Fin 2) (Fin 2) R) :
    ∀ m : List ℕ, (hornerPowAuxWithCost stepB m).1 = stepB ^ (nestedBinaryValue m)
  | [] => by simp [hornerPowAuxWithCost]
  | [e] => by simp [hornerPowAuxWithCost, (repeatSquareWithCost_spec _ _).1]
  | e :: e' :: es => by
    simp only [hornerPowAuxWithCost, (repeatSquareWithCost_spec _ _).1,
      hornerPowAuxWithCost_eq stepB (e' :: es), nestedBinaryValue_cons, ← pow_succ, ← pow_mul]
    congr 1; ring

/-- Correctness of `hornerPowConvergentMatrix`: produces
`\Psi_{m_0 + l \cdot \mathrm{nestedBinaryValue}(m)}`. -/
public theorem hornerPowConvergentMatrix_eq {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (m : List ℕ) :
    hornerPowConvergentMatrix c r m₀ l m = convergentMatrix c (m₀ + l * nestedBinaryValue m) := by
  have hsetup := initPeriodStep_spec (R := R) hper hm₀
  dsimp only [initPeriodStep] at hsetup
  simp only [hornerPowConvergentMatrix, hornerPowConvergentMatrixWithCost]
  rcases hinit : initPeriodStepWithCost c r m₀ l with ⟨⟨psiM0, psiM0PlusL, stepB⟩, c0⟩
  rw [hinit] at hsetup; cases hsetup
  rcases m with _ | ⟨e, es⟩
  · simp
  · dsimp only
    rw [hornerPowAuxWithCost_eq, mul_comm l, hper.convergentMatrix_add_mul hm₀]

end FastAlgorithms

/-! ### 3. Constructive Trace Table Generator and General Correctness Theorem -/

section TraceTableGeneration

/-- Sparse lookup table mapping trace indices `k \in \mathbb{N}` to optional ring values
`t_k`. -/
@[expose] public def TraceTable (R : Type*) : Type _ := ℕ → Option R

/-- Read entry `idx` from a `TraceTable`, defaulting to `0` if absent. -/
@[expose] public def TraceTable.read {R : Type*} [Zero R] (tbl : TraceTable R) (idx : ℕ) : R :=
  (tbl idx).getD 0

/-- Functional update setting entry `idx` of a `TraceTable` to `some val`. -/
@[expose] public def TraceTable.write {R : Type*} (tbl : TraceTable R) (idx : ℕ) (val : R) :
    TraceTable R := fun k ↦ if k = idx then some val else tbl k

/-- Reading immediately after writing at the same index returns the written value. -/
@[simp] public theorem TraceTable.read_write_self {R : Type*} [Zero R] (tbl : TraceTable R)
    (idx : ℕ) (val : R) : (tbl.write idx val).read idx = val := by
  simp [TraceTable.read, TraceTable.write]

/-- Lookup at the written index yields `some val`. -/
@[simp] public theorem TraceTable.write_apply_self {R : Type*} (tbl : TraceTable R)
    (idx : ℕ) (val : R) : tbl.write idx val idx = some val := by simp [TraceTable.write]

/-- Lookup at any index different from `idx` is unchanged by writing at `idx`. -/
public theorem TraceTable.write_apply_of_ne {R : Type*} (tbl : TraceTable R)
    {idx k : ℕ} (h : k ≠ idx) (val : R) : tbl.write idx val k = tbl k := by
  simp [TraceTable.write, h]

private theorem write_preserves_isSome {R : Type*} {tbl : TraceTable R} {w idx : ℕ} {val : R}
    (h : (tbl idx).isSome) : ((tbl.write w val) idx).isSome := by
  by_cases hEq : idx = w
  · subst hEq; simp
  · rw [TraceTable.write_apply_of_ne tbl hEq]; exact h

variable {R : Type*} [CommRing R]

private def initTraceTable (t₁ : R) : TraceTable R :=
  fun k ↦ if k = 0 then some 2 else if k = 1 then some t₁ else none

private def innerTraceStep (t₁ : R) (l : ℕ) (isLast : Bool) (z : ℕ) (tbl : TraceTable R) :
    TraceTable R :=
  let tz := tbl.read z
  let tbl' := tbl.write (2 * z) (tz ^ 2 - (-1 : R) ^ (z * l) * 2)
  if isLast then tbl' else tbl'.write (2 * z + 1) (tz * tbl.read (z + 1) - (-1 : R) ^ (z * l) * t₁)

private def innerTraceLoop (t₁ : R) (l : ℕ) (isLast : Bool) (k : ℕ) :
    ℕ → ℕ → TraceTable R → TraceTable R
  | 0, _, tbl => tbl
  | rem + 1, s, tbl =>
    innerTraceLoop t₁ l isLast k rem (s + 1) (innerTraceStep t₁ l isLast (k * 2 ^ s) tbl)

private def outerTraceStep (t₁ : R) (l : ℕ) (isLast : Bool) (u ku : ℕ) (tbl : TraceTable R) :
    TraceTable R :=
  if u = 0 then tbl.write 2 (t₁ ^ 2 - (-1 : R) ^ l * 2)
  else
    let z := (ku - 1) / 2; let tz := tbl.read z
    let t2z1 := tz * tbl.read (z + 1) - (-1 : R) ^ (z * l) * t₁
    if isLast then tbl.write (2 * z + 1) t2z1
    else
      let t2z := tz ^ 2 - (-1 : R) ^ (z * l) * 2
      ((tbl.write (2 * z) t2z).write (2 * z + 1) t2z1).write (2 * z + 2)
        (t₁ * t2z1 - (-1 : R) ^ l * t2z)

private def outerTraceLoop (t₁ : R) (l : ℕ) (m : List ℕ) (p : ℕ) :
    ℕ → ℕ → TraceTable R → TraceTable R
  | 0, _, tbl => tbl
  | rem + 1, u, tbl =>
    let isLast := decide (u + 1 = p); let ku := nestedHornerCoeff m u
    outerTraceLoop t₁ l m p rem (u + 1)
      (innerTraceLoop t₁ l isLast ku (m[m.length - 1 - u]! - 1) 0
        (outerTraceStep t₁ l isLast u ku tbl))

/-- Constructive sparse trace table generator for `t_k = \mathrm{Tr}((\Psi_r^{-1}\Psi_{r+l})^k)`
driven solely by `t_1` and `(-1)^l`. -/
public def fastPeriodTraceTable (t₁ : R) (l : ℕ) (m : List ℕ) : TraceTable R :=
  let q := m.length; let p := if m.headD 0 = 0 then q - 1 else q
  outerTraceLoop t₁ l m p p 0 (initTraceTable t₁)

private def TraceTableSound (c : ℕ → R) (r l : ℕ) (tbl : TraceTable R) : Prop :=
  ∀ idx val, tbl idx = some val → val = periodTrace c r l idx

private theorem traceTableSound_read {c : ℕ → R} {r l idx : ℕ} {tbl : TraceTable R}
    (hsnd : TraceTableSound c r l tbl) (hdom : (tbl idx).isSome) :
    tbl.read idx = periodTrace c r l idx := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hdom
  simp only [TraceTable.read, hv, Option.getD_some]; exact hsnd idx v hv

private theorem traceTableSound_write_eq {c : ℕ → R} {r l idx : ℕ} {val : R} {tbl : TraceTable R}
    (hsnd : TraceTableSound c r l tbl) (hval : val = periodTrace c r l idx) :
    TraceTableSound c r l (tbl.write idx val) := by
  intro k v hk; by_cases h : k = idx
  · subst h; simp only [TraceTable.write_apply_self, Option.some.injEq] at hk; rw [← hk, hval]
  · rw [TraceTable.write_apply_of_ne tbl h] at hk; exact hsnd k v hk

private theorem periodTrace_add_two (c : ℕ → R) (r l n : ℕ) :
    periodTrace c r l (n + 2) =
      periodTrace c r l 1 * periodTrace c r l (n + 1) - (-1 : R) ^ l * periodTrace c r l n := by
  set B : Matrix (Fin 2) (Fin 2) R := periodStepMatrix c r l
  have hB2 : B ^ 2 = B.trace • B - (-1 : R) ^ l • 1 := by
    have hch := Polynomial.Chebyshev.matrix_fin_two_cayley_hamilton B
    rw [det_periodStepMatrix] at hch; exact eq_of_sub_eq_zero (by rw [← hch]; abel)
  rw [periodTrace_def, show B ^ (n + 2) = B ^ 2 * B ^ n by rw [← pow_add, add_comm], hB2,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    show B * B ^ n = B ^ (n + 1) by rw [← pow_succ', add_comm], Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  simp [periodTrace_def, B]

private theorem innerTraceStep_spec (c : ℕ → R) (r l : ℕ) (isLast : Bool) (z : ℕ)
    {tbl : TraceTable R} (hsnd : TraceTableSound c r l tbl)
    (hz : (tbl z).isSome) (hz1 : isLast = false → (tbl (z + 1)).isSome) :
    let tbl' := innerTraceStep (periodTrace c r l 1) l isLast z tbl
    TraceTableSound c r l tbl' ∧ (∀ idx, (tbl idx).isSome → (tbl' idx).isSome) ∧
      (tbl' (2 * z)).isSome ∧ (isLast = false → (tbl' (2 * z + 1)).isSome) := by
  dsimp only [innerTraceStep]; have htz := traceTableSound_read hsnd hz
  have hrec := periodTrace_two_mul_and_succ c r l z
  have hv2z : tbl.read z ^ 2 - (-1 : R) ^ (z * l) * 2 = periodTrace c r l (2 * z) := by
    rw [htz]; exact hrec.1.symm
  have hsnd₁ := traceTableSound_write_eq (idx := 2 * z) hsnd hv2z
  cases isLast with
  | true => refine ⟨hsnd₁, fun _ h ↦ write_preserves_isSome h, by simp, fun h ↦ by cases h⟩
  | false =>
    have htz1 := traceTableSound_read hsnd (hz1 rfl)
    have hv2z1 : tbl.read z * tbl.read (z + 1) - (-1 : R) ^ (z * l) * periodTrace c r l 1 =
        periodTrace c r l (2 * z + 1) := by rw [htz, htz1]; exact hrec.2.symm
    refine ⟨traceTableSound_write_eq (idx := 2 * z + 1) hsnd₁ hv2z1,
      fun _ h ↦ write_preserves_isSome (write_preserves_isSome h),
      write_preserves_isSome (by simp), fun _ ↦ by simp⟩

private theorem innerTraceLoop_spec (c : ℕ → R) (r l : ℕ) (isLast : Bool) (k : ℕ) :
    ∀ (rem s : ℕ) (tbl : TraceTable R),
      TraceTableSound c r l tbl → (tbl (k * 2 ^ s)).isSome →
      (isLast = false → (tbl (k * 2 ^ s + 1)).isSome) →
      let tbl' := innerTraceLoop (periodTrace c r l 1) l isLast k rem s tbl
      TraceTableSound c r l tbl' ∧ (∀ idx, (tbl idx).isSome → (tbl' idx).isSome) ∧
        (∀ d ≤ rem, (tbl' (k * 2 ^ (s + d))).isSome) ∧
        (isLast = false → (tbl' (k * 2 ^ (s + rem) + 1)).isSome)
  | 0, s, tbl, hsnd, hdom0, hdom1 =>
    ⟨hsnd, fun _ h ↦ h, fun d hd ↦ by obtain rfl : d = 0 := by omega
                                      exact hdom0, hdom1⟩
  | rem + 1, s, tbl, hsnd, hdom0, hdom1 => by
    simp only [innerTraceLoop]
    have hst := innerTraceStep_spec c r l isLast (k * 2 ^ s) hsnd hdom0 hdom1
    have h2z : 2 * (k * 2 ^ s) = k * 2 ^ (s + 1) := by rw [pow_succ]; ring
    have ih := innerTraceLoop_spec c r l isLast k rem (s + 1) _ hst.1
      (h2z ▸ hst.2.2.1) (fun hf ↦ h2z ▸ hst.2.2.2 hf)
    refine ⟨ih.1, fun idx h ↦ ih.2.1 idx (hst.2.1 idx h), fun d hd ↦ ?_, fun hf ↦ ?_⟩
    · cases d with
      | zero => rw [add_zero]; exact ih.2.1 _ (hst.2.1 _ hdom0)
      | succ d' => rw [show s + (d' + 1) = (s + 1) + d' by omega]; exact ih.2.2.1 d' (by omega)
    · rw [show s + (rem + 1) = (s + 1) + rem by omega]; exact ih.2.2.2 hf

private theorem outerTraceStep_spec (c : ℕ → R) (r l : ℕ) (m : List ℕ) (isLast : Bool) (u : ℕ)
    (hu_lt : u < m.length) {tbl : TraceTable R} (hsnd : TraceTableSound c r l tbl)
    (hu0 : u = 0 → (tbl 1).isSome)
    (hprev0 : u ≠ 0 → 1 ≤ m[m.length - 1 - (u - 1)]! →
      (tbl (nestedHornerCoeff m (u - 1) * 2 ^ (m[m.length - 1 - (u - 1)]! - 1))).isSome)
    (hprev1 : u ≠ 0 → 1 ≤ m[m.length - 1 - (u - 1)]! →
      (tbl (nestedHornerCoeff m (u - 1) * 2 ^ (m[m.length - 1 - (u - 1)]! - 1) + 1)).isSome)
    (he_prev : u ≠ 0 → 1 ≤ m[m.length - 1 - (u - 1)]!) :
    let ku := nestedHornerCoeff m u
    let tbl₀ := outerTraceStep (periodTrace c r l 1) l isLast u ku tbl
    TraceTableSound c r l tbl₀ ∧ (∀ idx, (tbl idx).isSome → (tbl₀ idx).isSome) ∧
      (tbl₀ (ku * 2 ^ 0)).isSome ∧ (isLast = false → (tbl₀ (ku * 2 ^ 0 + 1)).isSome) := by
  dsimp only [outerTraceStep]
  by_cases hu_zero : u = 0
  · subst hu_zero; have hrec := (periodTrace_two_mul_and_succ c r l 1).1
    simp only [Nat.mul_one, one_mul] at hrec; simp only [↓reduceIte]
    refine ⟨traceTableSound_write_eq (idx := 2) hsnd hrec.symm, fun _ h ↦ write_preserves_isSome h,
      ?_, fun _ ↦ by simp [nestedHornerCoeff_zero]⟩
    rw [nestedHornerCoeff_zero, pow_zero, mul_one]; exact write_preserves_isSome (hu0 rfl)
  · have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hu_zero; have he_prev1 := he_prev hu_zero
    have hprev_u0 := hprev0 hu_zero he_prev1; have hprev_u1 := hprev1 hu_zero he_prev1
    set e_prev := m[m.length - 1 - (u - 1)]!
    have hku_eq : nestedHornerCoeff m u =
        2 * (nestedHornerCoeff m (u - 1) * 2 ^ (e_prev - 1)) + 1 := by
      have hu_eq : u = (u - 1) + 1 := by omega
      have he_eq : m[m.length - 1 - (u - 1)] = e_prev :=
        (getElem!_pos m (m.length - 1 - (u - 1)) (by omega)).symm
      have hpow : 2 ^ e_prev = 2 * 2 ^ (e_prev - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he_prev1]
      rw [hu_eq, nestedHornerCoeff_succ m (by omega)]
      simp only [Nat.add_sub_cancel, he_eq, hpow]; ring
    set z := (nestedHornerCoeff m u - 1) / 2
    have hz_eq : z = nestedHornerCoeff m (u - 1) * 2 ^ (e_prev - 1) := by
      dsimp only [z]; rw [hku_eq]; omega
    have h2z1 : 2 * z + 1 = nestedHornerCoeff m u := by rw [hz_eq, hku_eq]
    have htz := traceTableSound_read hsnd (hz_eq ▸ hprev_u0)
    have htz1 := traceTableSound_read hsnd (hz_eq ▸ hprev_u1)
    have hrec := periodTrace_two_mul_and_succ c r l z
    have ht2z1 : tbl.read z * tbl.read (z + 1) - (-1 : R) ^ (z * l) * periodTrace c r l 1 =
        periodTrace c r l (2 * z + 1) := by rw [htz, htz1, hrec.2]
    simp only [hu_zero, ↓reduceIte]
    by_cases hlast : isLast = true
    · simp only [hlast, ↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff]
      refine ⟨traceTableSound_write_eq (idx := 2 * z + 1) hsnd ht2z1,
        fun _ h ↦ write_preserves_isSome h, ?_⟩
      rw [pow_zero, mul_one, ← h2z1]; simp
    · have hlast' : isLast = false := Bool.eq_false_iff.mpr hlast
      simp only [hlast', Bool.false_eq_true, ↓reduceIte]
      have ht2z : tbl.read z ^ 2 - (-1 : R) ^ (z * l) * 2 = periodTrace c r l (2 * z) := by
        rw [htz, hrec.1]
      have ht2z2 : periodTrace c r l 1 *
          (tbl.read z * tbl.read (z + 1) - (-1 : R) ^ (z * l) * periodTrace c r l 1) -
          (-1 : R) ^ l * (tbl.read z ^ 2 - (-1 : R) ^ (z * l) * 2) =
          periodTrace c r l (2 * z + 2) := by rw [ht2z1, ht2z, ← periodTrace_add_two]
      have hsnd₀ := traceTableSound_write_eq (idx := 2 * z + 2)
        (traceTableSound_write_eq (idx := 2 * z + 1)
          (traceTableSound_write_eq (idx := 2 * z) hsnd ht2z) ht2z1) ht2z2
      refine ⟨hsnd₀, fun _ h ↦ write_preserves_isSome (write_preserves_isSome
        (write_preserves_isSome h)), ?_, fun _ ↦ ?_⟩
      · rw [pow_zero, mul_one, ← h2z1]; exact write_preserves_isSome (by simp)
      · rw [pow_zero, mul_one, show nestedHornerCoeff m u + 1 = 2 * z + 2 by omega]; simp

private theorem outerTraceLoop_spec (c : ℕ → R) (r l : ℕ) (m : List ℕ) (p : ℕ)
    (hp_le : p ≤ m.length) (he_pos : ∀ u < p, 1 ≤ m[m.length - 1 - u]!) :
    ∀ (rem u : ℕ), u + rem = p → ∀ (tbl : TraceTable R),
      TraceTableSound c r l tbl → (u = 0 → (tbl 1).isSome) →
      (∀ u', 1 ≤ u' → u' ≤ u → u' < p →
        (tbl (nestedHornerCoeff m (u' - 1) * 2 ^ (m[m.length - 1 - (u' - 1)]! - 1))).isSome ∧
        (tbl (nestedHornerCoeff m (u' - 1) * 2 ^ (m[m.length - 1 - (u' - 1)]! - 1) + 1)).isSome) →
      let tbl' := outerTraceLoop (periodTrace c r l 1) l m p rem u tbl
      TraceTableSound c r l tbl' ∧ (∀ idx, (tbl idx).isSome → (tbl' idx).isSome) ∧
        (∀ j, u ≤ j → j < p → ∀ i < m[m.length - 1 - j]!,
          (tbl' (nestedHornerCoeff m j * 2 ^ i)).isSome)
  | 0, u, hup, tbl, hsnd, _, _ => ⟨hsnd, fun _ h ↦ h, fun j hj1 hj2 ↦ by omega⟩
  | rem + 1, u, hup, tbl, hsnd, hu0, hprev => by
    simp only [outerTraceLoop]; set isLast := decide (u + 1 = p); set ku := nestedHornerCoeff m u
    have hst := outerTraceStep_spec c r l m isLast u (by omega) hsnd hu0
      (fun h0 _ ↦ (hprev u (Nat.one_le_iff_ne_zero.mpr h0) le_rfl (by omega)).1)
      (fun h0 _ ↦ (hprev u (Nat.one_le_iff_ne_zero.mpr h0) le_rfl (by omega)).2)
      (fun h0 ↦ he_pos (u - 1) (by omega))
    have hinner := innerTraceLoop_spec c r l isLast ku (m[m.length - 1 - u]! - 1) 0 _
      hst.1 hst.2.2.1 hst.2.2.2
    set tbl₁ := innerTraceLoop (periodTrace c r l 1) l isLast ku (m[m.length - 1 - u]! - 1) 0 _
    have hmono₁ : ∀ idx, (tbl idx).isSome → (tbl₁ idx).isSome := fun idx h ↦
      hinner.2.1 idx (hst.2.1 idx h)
    have ih := outerTraceLoop_spec c r l m p hp_le he_pos rem (u + 1) (by omega) tbl₁
      hinner.1 (fun h ↦ by omega) fun u' hu' hu'_lt hu'_p ↦ by
        by_cases heq : u' = u + 1
        · subst heq
          have hfalse : isLast = false := by have hne : u + 1 ≠ p := by omega
                                             simp [isLast, hne]
          have hdom0 := hinner.2.2.1 (m[m.length - 1 - u]! - 1) le_rfl
          have hdom1 := hinner.2.2.2 hfalse; rw [zero_add] at hdom0 hdom1
          exact ⟨by simpa only [Nat.add_sub_cancel] using hdom0,
            by simpa only [Nat.add_sub_cancel] using hdom1⟩
        · exact ⟨hmono₁ _ (hprev u' hu' (by omega) hu'_p).1,
            hmono₁ _ (hprev u' hu' (by omega) hu'_p).2⟩
    refine ⟨ih.1, fun idx h ↦ ih.2.1 idx (hmono₁ idx h), fun j hj1 hj2 i hi ↦ ?_⟩
    by_cases hju : j = u
    · subst hju; have he1 := he_pos j (by omega)
      have hdom := hinner.2.2.1 i (by omega); rw [zero_add] at hdom; exact ih.2.1 _ hdom
    · exact ih.2.2 j (by omega) hj2 i hi

/-- **Full general correctness of `fastPeriodTraceTable`**: for any `c : ℕ → R`, `r, l : ℕ`,
and any exponent list `m` with `1 ≤ m[idx]` (`1 ≤ idx < m.length`), every trace index
`nestedHornerCoeff m j * 2 ^ i` (`j < m.length`, `i < m[m.length - 1 - j]`) is populated in
`fastPeriodTraceTable (periodTrace c r l 1) l m` with value `periodTrace c r l (...)`. -/
public theorem fastPeriodTraceTable_correct (c : ℕ → R) (r l : ℕ) (m : List ℕ)
    (hm : ∀ (idx : ℕ), 1 ≤ idx → (h2 : idx < m.length) → 1 ≤ m[idx])
    {j i : ℕ} (hj : j < m.length) (hi : i < m[m.length - 1 - j]) :
    fastPeriodTraceTable (periodTrace c r l 1) l m (nestedHornerCoeff m j * 2 ^ i) =
      some (periodTrace c r l (nestedHornerCoeff m j * 2 ^ i)) := by
  dsimp only [fastPeriodTraceTable]
  cases m with
  | nil => simp at hj
  | cons a as =>
    set m' := a :: as; set q := m'.length; set p := if m'.headD 0 = 0 then q - 1 else q
    have hp_le : p ≤ q := by dsimp only [p]; split_ifs <;> omega
    have he_pos : ∀ u < p, 1 ≤ m'[m'.length - 1 - u]! := by
      intro u hu; have hlt : m'.length - 1 - u < m'.length := by omega
      rw [getElem!_pos m' (m'.length - 1 - u) hlt]
      by_cases h0 : m'.length - 1 - u = 0
      · have ha0 : a ≠ 0 := fun haz ↦ by have hp0 : p = q - 1 := by dsimp only [p, m']; simp [haz]
                                         omega
        have hidx0 : m'[m'.length - 1 - u] = a := by trans m'[0]
                                                     · congr 1
                                                     · rfl
        omega
      · exact hm (m'.length - 1 - u) (by omega) hlt
    have hjp : j < p := by
      by_contra hge; push Not at hge
      by_cases ha0 : a = 0
      · have hp0 : p = q - 1 := by dsimp only [p, m']; simp [ha0]
        have hsub : m'.length - 1 - j = 0 := by omega
        have hidx0 : m'[m'.length - 1 - j] = a := by trans m'[0]
                                                     · congr 1
                                                     · rfl
        rw [show (a :: as)[(a :: as).length - 1 - j] = a from hidx0, ha0] at hi; omega
      · have hpq : p = q := by dsimp only [p, m']; simp [ha0]
        omega
    have hsnd0 : TraceTableSound c r l (initTraceTable (periodTrace c r l 1)) := by
      intro idx v hv; dsimp only [initTraceTable] at hv; split_ifs at hv with h0 h1
      · subst h0; injection hv with hv'
        rw [← hv', periodTrace_def, pow_zero, Matrix.trace_one, Fintype.card_fin]; norm_num
      · subst h1; injection hv with hv'; exact hv'.symm
    have hloop := outerTraceLoop_spec c r l m' p hp_le he_pos p 0 (Nat.zero_add p)
      (initTraceTable (periodTrace c r l 1)) hsnd0
      (fun _ ↦ by simp [initTraceTable]) (fun _ h1 h2 _ ↦ by omega)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hloop.2.2 j (Nat.zero_le j) hjp i
      (by rwa [getElem!_pos m' (m'.length - 1 - j) (by omega)]))
    rw [hv, hloop.1 _ v hv]

/-- **End-to-end correctness of `hornerTraceConvergentMatrix` driven by
`fastPeriodTraceTable`**: for every `HasPeriodFrom c r l`, `r ≤ m_0`, and valid `m`, feeding
`fastPeriodTraceTable` into `hornerTraceConvergentMatrix` yields
`convergentMatrix c (m_0 + l * nestedBinaryValue m)`. -/
public theorem hornerTraceConvergentMatrix_fastPeriodTraceTable_eq {c : ℕ → R} {r l m₀ : ℕ}
    (hper : HasPeriodFrom c r l) (hm₀ : r ≤ m₀) (m : List ℕ)
    (hm : ∀ (idx : ℕ), 1 ≤ idx → (h2 : idx < m.length) → 1 ≤ m[idx]) :
    hornerTraceConvergentMatrix c
        (fun s ↦ (fastPeriodTraceTable (periodTrace c r l 1) l m).read s) r m₀ l m =
      convergentMatrix c (m₀ + l * nestedBinaryValue m) := by
  refine hornerTraceConvergentMatrix_eq_of_trace_eq hper hm₀ m fun idx hidx ↦ ?_
  obtain ⟨j, hj, i, hi, rfl⟩ := (mem_hornerTraceAccessedIndices_iff m idx).mp hidx
  have hi' : i < m[m.length - 1 - j] := by
    rwa [getElem!_pos m (m.length - 1 - j) (by omega)] at hi
  rw [TraceTable.read, fastPeriodTraceTable_correct c r l m hm hj hi', Option.getD_some]

end TraceTableGeneration

/-! ### 4. Algebraic and Analytic Pell Equation Derivations -/

section PellEquations

/-- **Algebraic Pell equation from quadratic Möbius fixed-point relation**: over any commutative
ring `R`, if `c` has palindromic square-root period `l`, `\alpha^2 = N`, and
`p_{l-1}(c_0 + \alpha) + p_{l-2} = \alpha(q_{l-1}(c_0 + \alpha) + q_{l-2})`, then
`p_{l-1}^2 - N q_{l-1}^2 = (-1)^l`. -/
public theorem pell_of_mobius_eq {R : Type*} [CommRing R]
    {c : ℕ → R} {l : ℕ} (hpal : IsPalindromicSqrtPeriod c l) {α N : R} (hα : α ^ 2 = N)
    (hmob : convNum c (l - 1) * (c 0 + α) + convPrevNum c (l - 1) =
      α * (convDen c (l - 1) * (c 0 + α) + convPrevDen c (l - 1))) :
    convNum c (l - 1) ^ 2 - N * convDen c (l - 1) ^ 2 = (-1 : R) ^ l := by
  have hcas := cassini_convergents c (l - 1); have hq := hpal.convPrevDen_eq_sub
  rw [Nat.sub_add_cancel hpal.period_pos] at hcas
  have hp : convPrevNum c (l - 1) = N * convDen c (l - 1) - c 0 * convNum c (l - 1) := by
    linear_combination hmob + α * hq + convDen c (l - 1) * hα
  linear_combination hcas - convNum c (l - 1) * hq + convDen c (l - 1) * hp

private theorem pell_of_period_mobius {R : Type*} [CommRing R]
    {c : ℕ → R} {l : ℕ} (hpal : IsPalindromicSqrtPeriod c l) {α N : R} (hα : α ^ 2 = N)
    (hmob : α * (convDen c l + (α - c 0) * convDen c (l - 1)) =
      convNum c l + (α - c 0) * convNum c (l - 1)) :
    convNum c (l - 1) ^ 2 - N * convDen c (l - 1) ^ 2 = (-1 : R) ^ l := by
  have hl : l = (l - 1) + 1 := (Nat.sub_add_cancel hpal.period_pos).symm
  have hnum_l : convNum c l = 2 * c 0 * convNum c (l - 1) + convPrevNum c (l - 1) := by
    conv_lhs => rw [hl, convNum_succ, ← hl, hpal.last_eq]
  have hden_l : convDen c l = 2 * c 0 * convDen c (l - 1) + convPrevDen c (l - 1) := by
    conv_lhs => rw [hl, convDen_succ, ← hl, hpal.last_eq]
  rw [hnum_l, hden_l] at hmob; exact pell_of_mobius_eq hpal hα (by linear_combination -hmob)

private theorem infEvalInt_congr_pos (a₀ : ℤ) {a b : ℕ → ℕ}
    (h : ∀ i, 1 ≤ i → a i = b i) : infEvalInt a₀ a = infEvalInt a₀ b := by
  have hfin : finEvalInt a₀ a = finEvalInt a₀ b := funext fun n ↦ by
    simp only [finEvalInt_def, finEvalList_def]
    congr 3; exact List.map_congr_left fun i _ ↦ h (i + 1) (by omega)
  simp only [infEvalInt_def, hfin]

/-- **Real Pell equation for infinite regular square-root continued fractions**: for
`c : ℕ → ℕ` (`c_i ≥ 1`) with palindromic square-root period `l` and
`(\mathrm{infEvalInt}(c_0, c))^2 = N`, one has `p_{l-1}^2 - N q_{l-1}^2 = (-1)^l`. -/
public theorem pell_of_infEvalInt {c : ℕ → ℕ} {l : ℕ}
    (hc : ∀ i, 1 ≤ c i) (hpal : IsPalindromicSqrtPeriod (fun i ↦ (c i : ℝ)) l)
    {N : ℝ} (hN : (infEvalInt (c 0) c) ^ 2 = N) :
    convNum (fun i ↦ (c i : ℝ)) (l - 1) ^ 2 -
      N * convDen (fun i ↦ (c i : ℝ)) (l - 1) ^ 2 = (-1 : ℝ) ^ l := by
  set α : ℝ := infEvalInt (c 0) c; have hc1 : ∀ i, 1 ≤ i → 1 ≤ c i := fun i _ ↦ hc i
  have hα_add : α = (c 0 : ℝ) + infEvalInt 0 c := by simpa [α] using infEvalInt_eq_add (c 0 : ℤ) hc1
  have hshift_eq : ∀ i, 1 ≤ i → c (l + i) = c i := fun i hi ↦ by
    have hp := hpal.periodic i hi; simp only [zero_add] at hp
    exact (Nat.cast_injective (by simpa [Nat.add_comm] using hp :
      (c i : ℝ) = (c (l + i) : ℝ))).symm
  have htail : infEvalInt 0 (fun i ↦ c (l + i)) = α - (c 0 : ℝ) := by
    rw [infEvalInt_congr_pos 0 hshift_eq]; linarith
  have hmob_raw := infEvalInt_eq_mobius_tail (c 0 : ℤ) hc1 hpal.period_pos; rw [htail] at hmob_raw
  have hden_pos : 0 < (cfDenSeq c l : ℝ) + (α - (c 0 : ℝ)) * (cfDenSeq c (l - 1) : ℝ) := by
    have hq_pos : (0 : ℝ) < cfDenSeq c l := Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ hc j)
    have htail_nn : 0 ≤ α - (c 0 : ℝ) := by
      rw [← htail]; exact (infEvalInt_zero_pos fun i hi ↦ hc (l + i)).le
    positivity
  have hclear : α * ((cfDenSeq c l : ℝ) + (α - (c 0 : ℝ)) * (cfDenSeq c (l - 1) : ℝ)) =
      (cfNumSeqInt (c 0) c l : ℝ) + (α - (c 0 : ℝ)) * (cfNumSeqInt (c 0) c (l - 1) : ℝ) := by
    have h1 := congr_arg
      (fun x ↦ x * ((cfDenSeq c l : ℝ) + (α - (c 0 : ℝ)) * (cfDenSeq c (l - 1) : ℝ))) hmob_raw
    dsimp only [α] at h1 ⊢; rwa [div_mul_cancel₀ _ hden_pos.ne'] at h1
  have hnum_bridge : ∀ k, (cfNumSeqInt (c 0) c k : ℝ) = convNum (fun i ↦ (c i : ℝ)) k := fun k ↦ by
    have h1 : convNum (fun i ↦ (c i : ℤ)) k = cfNumSeqInt (c 0 : ℤ) c k := by
      simpa only [← convNum_intSeq_eq_cfNumSeqInt (c 0 : ℤ) c k] using
        congr_arg (fun f ↦ convNum f k) (by ext i; cases i <;> rfl)
    rw [← h1]
    simpa [Function.comp_def] using map_convNum (Int.castRingHom ℝ) (fun i ↦ (c i : ℤ)) k
  have hden_bridge : ∀ k, (cfDenSeq c k : ℝ) = convDen (fun i ↦ (c i : ℝ)) k := fun k ↦ by
    have h1 : convDen (fun i ↦ (c i : ℤ)) k = (cfDenSeq c k : ℤ) := by
      simpa only [← convDen_intSeq_eq_cfDenSeq (c 0 : ℤ) c k] using
        congr_arg (fun f ↦ convDen f k) (by ext i; cases i <;> rfl)
    rw [← Int.cast_natCast (cfDenSeq c k), ← h1]
    simpa [Function.comp_def] using map_convDen (Int.castRingHom ℝ) (fun i ↦ (c i : ℤ)) k
  rw [hnum_bridge l, hnum_bridge (l - 1), hden_bridge l, hden_bridge (l - 1)] at hclear
  exact pell_of_period_mobius hpal hN hclear

/-- **Complex Pell equation for Hurwitz square-root continued fractions**: for
`z \in \mathbb{C} \setminus \mathbb{Q}(\mathrm{i})` with `z^2 = N \in \mathbb{Z}[\mathrm{i}]` and
palindromic Hurwitz period `l`, `p_{l-1}^2 - N q_{l-1}^2 = (-1)^l` in `\mathbb{Z}[\mathrm{i}]`. -/
public theorem pell_of_hurwitz {z : ℂ} {N : GaussianInt} {l : ℕ}
    (hN : z ^ 2 = (N : ℂ)) (hz : ¬ GaussianInt.IsGaussianRational z)
    (hpal : IsPalindromicSqrtPeriod (HurwitzContFract.digit z) l) :
    convNum (HurwitzContFract.digit z) (l - 1) ^ 2 -
      N * convDen (HurwitzContFract.digit z) (l - 1) ^ 2 = (-1 : GaussianInt) ^ l := by
  let castG : GaussianInt →+* ℂ :=
    { toFun := fun a ↦ (a : ℂ), map_one' := GaussianInt.toComplex_one,
      map_mul' := GaussianInt.toComplex_mul, map_zero' := GaussianInt.toComplex_zero,
      map_add' := GaussianInt.toComplex_add }
  have hpalC : IsPalindromicSqrtPeriod (fun i ↦ (HurwitzContFract.digit z i : ℂ)) l :=
    ⟨hpal.period_pos, fun i hi ↦ congr_arg castG (hpal.periodic i hi),
      by simpa [castG, map_ofNat] using congr_arg castG hpal.last_eq,
      fun i h1 h2 ↦ congr_arg castG (hpal.palindrome i h1 h2)⟩
  have hdigit_rem : HurwitzContFract.digit (HurwitzContFract.rem z l) =
      HurwitzContFract.digit (HurwitzContFract.rem z 0) := funext fun k ↦ by
    cases k with
    | zero =>
      rw [HurwitzContFract.digit_zero, HurwitzContFract.digit_zero,
        HurwitzContFract.mem_square_iff_round_eq_zero.mp (HurwitzContFract.rem_mem_square z l),
        HurwitzContFract.mem_square_iff_round_eq_zero.mp (HurwitzContFract.rem_mem_square z 0)]
    | succ k =>
      rw [← HurwitzContFract.digit_add_succ_eq_digit_rem z l k,
        ← HurwitzContFract.digit_add_succ_eq_digit_rem z 0 k, zero_add]
      have hp := (hpal.periodic (k + 1) (by omega)).symm
      rwa [show 0 + (k + 1) = k + 1 by omega, show k + 1 + l = l + k + 1 by omega] at hp
  have hconv_rem : HurwitzContFract.convergent (HurwitzContFract.rem z l) =
      HurwitzContFract.convergent (HurwitzContFract.rem z 0) := funext fun n ↦ by
    simp only [HurwitzContFract.convergent_def, HurwitzContFract.convNum_def,
      HurwitzContFract.convDen_def, HurwitzContFract.convMatrix_def, hdigit_rem]
  have hrem_l_eq : HurwitzContFract.rem z l = z - (HurwitzContFract.digit z 0 : ℂ) := by
    have ht_l := HurwitzContFract.tendsto_convergent_of_not_isGaussianRational
      ((HurwitzContFract.isGaussianRational_rem_iff z l).not.mpr hz)
    rw [hconv_rem] at ht_l
    have heq := tendsto_nhds_unique ht_l
      (HurwitzContFract.tendsto_convergent_of_not_isGaussianRational
        ((HurwitzContFract.isGaussianRational_rem_iff z 0).not.mpr hz))
    rwa [HurwitzContFract.rem_zero, ← HurwitzContFract.digit_zero] at heq
  have hrem_ne : ∀ k < l, HurwitzContFract.rem z k ≠ 0 := fun k _ ↦
    HurwitzContFract.rem_ne_zero_of_not_isGaussianRational hz k
  have hmob_raw := HurwitzContFract.eq_convNum_add_convPrevNum_mul_rem_div hrem_ne
  have hden_ne := HurwitzContFract.convDen_add_convPrevDen_mul_rem_ne_zero hrem_ne
  rw [hrem_l_eq] at hmob_raw hden_ne
  have hl : l = (l - 1) + 1 := (Nat.sub_add_cancel hpal.period_pos).symm
  have hprevN_eq : HurwitzContFract.convPrevNum z l = HurwitzContFract.convNum z (l - 1) := by
    conv_lhs => rw [hl, HurwitzContFract.convPrevNum_succ]
  have hprevD_eq : HurwitzContFract.convPrevDen z l = HurwitzContFract.convDen z (l - 1) := by
    conv_lhs => rw [hl, HurwitzContFract.convPrevDen_succ]
  have hnum_bridge : ∀ k, (HurwitzContFract.convNum z k : ℂ) =
      convNum (fun i ↦ (HurwitzContFract.digit z i : ℂ)) k := fun k ↦ by
    rw [← convNum_hurwitzDigit_eq_convNum]; exact map_convNum castG (HurwitzContFract.digit z) k
  have hden_bridge : ∀ k, (HurwitzContFract.convDen z k : ℂ) =
      convDen (fun i ↦ (HurwitzContFract.digit z i : ℂ)) k := fun k ↦ by
    rw [← convDen_hurwitzDigit_eq_convDen]; exact map_convDen castG (HurwitzContFract.digit z) k
  have hclear : z * (convDen (fun i ↦ (HurwitzContFract.digit z i : ℂ)) l +
      (z - (HurwitzContFract.digit z 0 : ℂ)) *
        convDen (fun i ↦ (HurwitzContFract.digit z i : ℂ)) (l - 1)) =
      convNum (fun i ↦ (HurwitzContFract.digit z i : ℂ)) l +
        (z - (HurwitzContFract.digit z 0 : ℂ)) *
          convNum (fun i ↦ (HurwitzContFract.digit z i : ℂ)) (l - 1) := by
    have h1 := congr_arg (fun w ↦ w * ((HurwitzContFract.convDen z l : ℂ) +
      (HurwitzContFract.convPrevDen z l : ℂ) * (z - (HurwitzContFract.digit z 0 : ℂ)))) hmob_raw
    rw [div_mul_cancel₀ _ hden_ne, hprevN_eq, hprevD_eq, hnum_bridge l, hnum_bridge (l - 1),
      hden_bridge l, hden_bridge (l - 1)] at h1; linear_combination h1
  have hdiff : castG (convNum (HurwitzContFract.digit z) (l - 1) ^ 2 -
      N * convDen (HurwitzContFract.digit z) (l - 1) ^ 2 - (-1 : GaussianInt) ^ l) = 0 := by
    simp only [map_sub, map_pow, map_mul, map_neg, map_one, map_convNum, map_convDen]
    exact sub_eq_zero.mpr (pell_of_period_mobius hpalC hN hclear)
  exact sub_eq_zero.mp (GaussianInt.toComplex_eq_zero.mp hdiff)

end PellEquations

/-! ### 5. Domain-Authentic Computational Sanity Check -/

section SanityCheck

example :
    let c : ℕ → ℤ := fun _ ↦ 1
    let cSqrt2 : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 2
    HasPeriodFrom c 0 1 ∧ nestedBinaryValue [1, 1, 1] = 14 ∧ nestedBinaryValue [1, 2] = 10 ∧
      binaryTraceConvergentMatrix c (periodTrace c 0 1) 0 0 1 [1, 2, 3] =
        convergentMatrix c 14 ∧
      hornerTraceConvergentMatrix c (periodTrace c 0 1) 0 0 1 [1, 1, 1] =
        convergentMatrix c 14 ∧
      binaryPowConvergentMatrix c 0 0 1 [1, 2, 3] = convergentMatrix c 14 ∧
      hornerPowConvergentMatrix c 0 0 1 [1, 1, 1] = convergentMatrix c 14 ∧
      (binaryTraceConvergentMatrixWithCost c (periodTrace c 0 1) 0 0 1 [1, 2, 3]).2 = ⟨3, 6⟩ ∧
      (hornerTraceConvergentMatrixWithCost c (periodTrace c 0 1) 0 0 1 [1, 1, 1]).2 = ⟨3, 3⟩ ∧
      (binaryPowConvergentMatrixWithCost c 0 0 1 [1, 2, 3]).2 = ⟨7, 0⟩ ∧
      (hornerPowConvergentMatrixWithCost c 0 0 1 [1, 1, 1]).2 = ⟨7, 0⟩ ∧
      hornerTraceConvergentMatrix c
        (fun s ↦ (fastPeriodTraceTable (periodTrace c 0 1 1) 1 [1, 2]).read s) 0 0 1 [1, 2] =
        convergentMatrix c 10 ∧
      convNum cSqrt2 0 ^ 2 - 2 * convDen cSqrt2 0 ^ 2 = (-1 : ℤ) ^ 1 := by
  dsimp only; set c : ℕ → ℤ := fun _ ↦ 1; set cSqrt2 : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 2
  have hper : HasPeriodFrom c 0 1 := fun _ _ ↦ rfl
  refine ⟨hper, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using binaryTraceConvergentMatrix_eq hper (le_refl 0) [1, 2, 3]
  · simpa using hornerTraceConvergentMatrix_eq hper (le_refl 0) [1, 1, 1]
  · simpa using binaryPowConvergentMatrix_eq hper (le_refl 0)
      (by decide : [1, 2, 3].Pairwise (· ≤ ·))
  · simpa using hornerPowConvergentMatrix_eq hper (le_refl 0) [1, 1, 1]
  · ext <;> simp [binaryTraceConvergentMatrixWithCost_matMuls,
      binaryTraceConvergentMatrixWithCost_linCombs]
  · ext <;> simp [hornerTraceConvergentMatrixWithCost_matMuls,
      hornerTraceConvergentMatrixWithCost_linCombs]
  · have hm4 := binaryPowConvergentMatrixWithCost_matMuls c 0 0 1 (n := [1, 2, 3]) (by decide)
    have hl4 := binaryPowConvergentMatrixWithCost_linCombs c 0 0 1 [1, 2, 3]; ext <;> simp_all
  · ext <;> simp [hornerPowConvergentMatrixWithCost_matMuls,
      hornerPowConvergentMatrixWithCost_linCombs]
  · have hm12 : ∀ (idx : ℕ), 1 ≤ idx → (h2 : idx < ([1, 2] : List ℕ).length) →
        1 ≤ ([1, 2] : List ℕ)[idx] := fun idx h1 h2 ↦ by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h2; interval_cases idx; simp
    simpa using hornerTraceConvergentMatrix_fastPeriodTraceTable_eq hper (le_refl 0) [1, 2] hm12
  · simp [cSqrt2]

end SanityCheck

end PaperLib.GenContFract
