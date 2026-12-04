module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Sub-Markov Matrices, Killed Chains, Quasi-Stationarity, and Class Poset

Finite-state theory for discrete-time sub-Markov matrices, killed chains on `Option S`, Green
matrices, resurrected chains, quasi-stationary distributions (QSDs), reflexive communicating
classes, maximal-class enumerations, and threshold filtrations.

## Main declarations

* `PaperLib.Matrix.IsSubMarkov`, `PaperLib.Matrix.killingProb`, `PaperLib.Matrix.killedMatrix`,
  `PaperLib.ProbabilityTheory.Kernel.killedKernel`.
* `PaperLib.Matrix.HasCemeteryAccess`,
  `PaperLib.Matrix.IsSubMarkov.perronRoot_lt_one_of_hasCemeteryAccess`,
  `PaperLib.Matrix.greenMatrix`, `PaperLib.Matrix.hasSum_pow_greenMatrix`,
  `PaperLib.Matrix.greenMatrix_nonneg`, `PaperLib.Matrix.greenMatrix_mul_one_sub`,
  `PaperLib.Matrix.one_sub_mul_greenMatrix`, `PaperLib.Matrix.greenMatrix_diag_ge_one`,
  `PaperLib.Matrix.one_le_sum_mulVec_greenMatrix`,
  `PaperLib.Matrix.sum_vecMul_greenMatrix_ge_one`.
* `PaperLib.Matrix.resurrectedMatrix`, `PaperLib.Matrix.isStochasticMatrix_resurrectedMatrix`,
  `PaperLib.Matrix.resurrectedMatrix_ge`, `PaperLib.Matrix.isUnichain_resurrectedMatrix`,
  `PaperLib.Matrix.stationary_resurrectedMatrix_eq`.
* `PaperLib.ProbabilityTheory.Kernel.absorptionTime`, `PaperLib.Matrix.IsQuasiStationary`,
  `PaperLib.Matrix.sum_vecMul_pow_pos`, `PaperLib.Matrix.isQuasiStationary_iff_div`,
  `PaperLib.Matrix.isQuasiStationary_iff_vecMul_eq_smul`,
  `PaperLib.Matrix.isQuasiStationary_iff_markovChainLaw`.
* `PaperLib.Matrix.ReflReach`, `PaperLib.Matrix.ReflCommunicates`, `PaperLib.Matrix.commClass`,
  `PaperLib.Matrix.IsCommClass`, `PaperLib.Matrix.accessibleClosure`,
  `PaperLib.Matrix.IsClosedSet`, `PaperLib.Matrix.ClassStrictAccess`,
  `PaperLib.Matrix.IsMaximalClass`, `PaperLib.Matrix.IsMaximalClass.perronRoot_pos`,
  `PaperLib.Matrix.IsMaximalClass.isIrreducible_submatrixClass`,
  `PaperLib.Matrix.exists_maximal_accessible_perronRoot_ge`,
  `PaperLib.Matrix.perronRoot_submatrixClass_lt_one`,
  `PaperLib.Matrix.exists_fin_enumeration_maximalClasses`, `PaperLib.Matrix.maximalThreshold`,
  `PaperLib.Matrix.maximalThreshold_eq_not_reaches`,
  `PaperLib.Matrix.maximalThreshold_sdiff_eq`.
* `PaperLib.Matrix.finTwoUpperTriSubMarkov`,
  `PaperLib.Matrix.finTwoUpperTriSubMarkov_properties`,
  `PaperLib.Matrix.finTwoZeroRowSharpness`, `PaperLib.Matrix.finTwoZeroRowSharpness_properties`.

## References

* P. Collet, S. Martínez, and J. San Martín, *Quasi-Stationary Distributions: Markov Chains,
  Diffusions and Dynamical Systems*, Springer, 2012, doi:10.1007/978-3-642-33131-2.
* J. N. Darroch and E. Seneta, *On quasi-stationary distributions in absorbing discrete-time
  finite Markov chains*, J. Appl. Probab. 2 (1965), 88–100, doi:10.1017/s0021900200031600.
* E. A. van Doorn and P. K. Pollett, *Quasi-stationary distributions for discrete-state models*,
  European J. Oper. Res. 230 (2013), 1–14, doi:10.1016/j.ejor.2013.01.032.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 2006,
  doi:10.1007/0-387-32792-4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open Matrix
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

/-! ### 1. Sub-Markov Matrices, Killing Probabilities, and Killed Matrix -/

namespace PaperLib.Matrix
section SubMarkov

variable {S : Type*} [Fintype S]

/-- A real square matrix `P` is **sub-Markov** if all entries are nonnegative and every row sum
lies in `(0, 1]`. -/
@[expose] def IsSubMarkov (P : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, 0 < ∑ j, P i j ∧ ∑ j, P i j ≤ 1
theorem isSubMarkov_def (P : Matrix S S ℝ) :
    IsSubMarkov P = ((∀ i j, 0 ≤ P i j) ∧ ∀ i, 0 < ∑ j, P i j ∧ ∑ j, P i j ≤ 1) := rfl
@[grind =] theorem isSubMarkov_iff (P : Matrix S S ℝ) :
    IsSubMarkov P ↔ (∀ i j, 0 ≤ P i j) ∧ ∀ i, 0 < ∑ j, P i j ∧ ∑ j, P i j ≤ 1 := Iff.rfl
theorem IsSubMarkov.nonneg {P : Matrix S S ℝ} (hP : IsSubMarkov P) (i j : S) : 0 ≤ P i j := hP.1 i j
theorem IsSubMarkov.rowSum_pos {P : Matrix S S ℝ} (hP : IsSubMarkov P) (i : S) :
    0 < ∑ j, P i j := (hP.2 i).1
theorem IsSubMarkov.rowSum_le_one {P : Matrix S S ℝ} (hP : IsSubMarkov P) (i : S) :
    ∑ j, P i j ≤ 1 := (hP.2 i).2
theorem IsSubMarkov.le_one {P : Matrix S S ℝ} (hP : IsSubMarkov P) (i j : S) : P i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)).trans (hP.rowSum_le_one i)
theorem IsSubMarkov.isRowSubstochastic {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    P.IsRowSubstochastic := isRowSubstochastic_iff.mpr ⟨hP.nonneg, hP.rowSum_le_one⟩

@[simp] theorem isSubMarkov_one [DecidableEq S] : IsSubMarkov (1 : Matrix S S ℝ) :=
  ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    fun i ↦ by simp [Matrix.one_apply]⟩

/-- The product of two sub-Markov matrices is sub-Markov. -/
theorem IsSubMarkov.mul {P Q : Matrix S S ℝ} (hP : IsSubMarkov P) (hQ : IsSubMarkov Q) :
    IsSubMarkov (P * Q) := by
  have hsub := hP.isRowSubstochastic.mul hQ.isRowSubstochastic
  refine ⟨hsub.nonneg, fun i ↦ ⟨?_, hsub.rowSum_le_one i⟩⟩
  obtain ⟨l₀, _, hl₀⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun l _ ↦ hP.nonneg i l).mp (hP.rowSum_pos i)
  calc 0 < P i l₀ * ∑ j, Q l₀ j := mul_pos hl₀ (hQ.rowSum_pos l₀)
    _ ≤ ∑ l, P i l * ∑ j, Q l j := Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (hP.nonneg i l) (hQ.rowSum_pos l).le) (Finset.mem_univ l₀)
    _ = ∑ j, (P * Q) i j := by simp_rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Natural-number powers of a sub-Markov matrix are sub-Markov. -/
theorem IsSubMarkov.pow [DecidableEq S] {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    ∀ k : ℕ, IsSubMarkov (P ^ k)
  | 0 => by rw [pow_zero]; exact isSubMarkov_one
  | k + 1 => by rw [pow_succ]; exact (hP.pow k).mul hP

/-- Killing probability `1 - ∑ j, P i j` at state `i`. -/
@[expose] def killingProb (P : Matrix S S ℝ) (i : S) : ℝ := 1 - ∑ j, P i j
theorem killingProb_def (P : Matrix S S ℝ) : killingProb P = fun i ↦ 1 - ∑ j, P i j := rfl
@[simp, grind =] theorem killingProb_apply (P : Matrix S S ℝ) (i : S) :
    killingProb P i = 1 - ∑ j, P i j := rfl
theorem IsRowSubstochastic.killingProb_nonneg {P : Matrix S S ℝ} (hP : P.IsRowSubstochastic)
    (i : S) : 0 ≤ killingProb P i := sub_nonneg.mpr (hP.rowSum_le_one i)
theorem IsSubMarkov.killingProb_nonneg {P : Matrix S S ℝ} (hP : IsSubMarkov P) (i : S) :
    0 ≤ killingProb P i := IsRowSubstochastic.killingProb_nonneg hP.isRowSubstochastic i
theorem IsSubMarkov.killingProb_lt_one {P : Matrix S S ℝ} (hP : IsSubMarkov P) (i : S) :
    killingProb P i < 1 := sub_lt_self 1 (hP.rowSum_pos i)
theorem killingProb_add_rowSum (P : Matrix S S ℝ) (i : S) :
    killingProb P i + ∑ j, P i j = 1 := by rw [killingProb_apply]; ring

/-- The killed transition matrix on `Option S`, adjoining the absorbing cemetery state `none`. -/
@[expose] def killedMatrix (P : Matrix S S ℝ) : Matrix (Option S) (Option S) ℝ :=
  fun x y ↦ match x, y with
  | none, none => 1 | none, some _ => 0 | some i, none => killingProb P i | some i, some j => P i j
theorem killedMatrix_def (P : Matrix S S ℝ) :
    killedMatrix P = fun x y ↦ match x, y with
      | none, none => 1 | none, some _ => 0 | some i, none => killingProb P i
      | some i, some j => P i j := rfl
@[simp, grind =] theorem killedMatrix_some_some (P : Matrix S S ℝ) (i j : S) :
    killedMatrix P (some i) (some j) = P i j := rfl
@[simp, grind =] theorem killedMatrix_some_none (P : Matrix S S ℝ) (i : S) :
    killedMatrix P (some i) none = killingProb P i := rfl
@[simp, grind =] theorem killedMatrix_none_none (P : Matrix S S ℝ) :
    killedMatrix P none none = 1 := rfl
@[simp, grind =] theorem killedMatrix_none_some (P : Matrix S S ℝ) (j : S) :
    killedMatrix P none (some j) = 0 := rfl

/-- The killed matrix of a row-substochastic matrix is row-stochastic on `Option S`. -/
theorem IsRowSubstochastic.isStochasticMatrix_killedMatrix {P : Matrix S S ℝ}
    (hP : P.IsRowSubstochastic) : IsStochasticMatrix (killedMatrix P) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | none => cases y <;> simp
    | some i =>
        cases y <;> [exact IsRowSubstochastic.killingProb_nonneg hP i; exact hP.nonneg i _]
  · cases x with
    | none => simp [Fintype.sum_option]
    | some i => rw [Fintype.sum_option]; exact killingProb_add_rowSum P i

/-- The killed matrix of a sub-Markov matrix is row-stochastic on `Option S`. -/
theorem isStochasticMatrix_killedMatrix {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    IsStochasticMatrix (killedMatrix P) :=
  IsRowSubstochastic.isStochasticMatrix_killedMatrix hP.isRowSubstochastic

section KilledPow
variable [DecidableEq S]

@[simp] theorem pow_killedMatrix_none_none (P : Matrix S S ℝ) :
    ∀ k : ℕ, (killedMatrix P ^ k) none none = 1
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_option]; simp [pow_killedMatrix_none_none P k]

@[simp] theorem pow_killedMatrix_none_some (P : Matrix S S ℝ) (j : S) :
    ∀ k : ℕ, (killedMatrix P ^ k) none (some j) = 0
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_option]
      simp [pow_killedMatrix_none_some P j k]

@[simp] theorem pow_killedMatrix_some_some (P : Matrix S S ℝ) (i j : S) :
    ∀ k : ℕ, (killedMatrix P ^ k) (some i) (some j) = (P ^ k) i j
  | 0 => by by_cases hij : i = j <;> simp [hij]
  | k + 1 => by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
      simp only [killedMatrix_none_some, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_killedMatrix_some_some P i l k]; rfl

private theorem rowSum_killedMatrix_pow (P : Matrix S S ℝ) (k : ℕ) (x : Option S) :
    ∑ y : Option S, (killedMatrix P ^ k) x y = 1 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
      have hmul (y : Option S) : (killedMatrix P ^ (k + 1)) x y =
          ∑ z : Option S, (killedMatrix P ^ k) x z * killedMatrix P z y := by
        rw [pow_succ, Matrix.mul_apply]
      simp_rw [hmul]; rw [Finset.sum_comm]
      calc ∑ z : Option S, ∑ y : Option S, (killedMatrix P ^ k) x z * killedMatrix P z y
          = ∑ z : Option S, (killedMatrix P ^ k) x z * ∑ y : Option S, killedMatrix P z y :=
            Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ z : Option S, (killedMatrix P ^ k) x z * 1 := Finset.sum_congr rfl fun z _ ↦
            congrArg _ (by cases z with
              | none => simp [Fintype.sum_option]
              | some i => rw [Fintype.sum_option]; exact killingProb_add_rowSum P i)
        _ = 1 := by simpa using ih x

/-- Survival-plus-absorption conservation:
`(killedMatrix P ^ k) (some i) none + ∑ j, (P ^ k) i j = 1`. -/
theorem pow_killedMatrix_some_none_add_rowSum (P : Matrix S S ℝ) (k : ℕ) (i : S) :
    (killedMatrix P ^ k) (some i) none + ∑ j : S, (P ^ k) i j = 1 := by
  have h := rowSum_killedMatrix_pow P k (some i)
  rw [Fintype.sum_option] at h; simpa [pow_killedMatrix_some_some] using h

end KilledPow
end SubMarkov
end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory.QuasiStationary

/-- On `Option S` with the disjoint-union measurable structure, singletons are measurable
whenever singletons in `S` are measurable (scoped to avoid a global orphan instance). -/
scoped instance instMeasurableSingletonClassOption {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] : MeasurableSingletonClass (Option S) where
  measurableSet_singleton x := by
    cases x with
    | none => exact Option.measurableSet_none
    | some y => simpa [Set.image_singleton] using
        Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton y)

end PaperLib.ProbabilityTheory.QuasiStationary

namespace PaperLib.ProbabilityTheory.Kernel
section KilledKernel

open scoped PaperLib.ProbabilityTheory.QuasiStationary

variable {S : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]

/-- The Markov kernel on `Option S` associated with `PaperLib.Matrix.killedMatrix P` (defaulting to
`Kernel.id` when `P` is not row-substochastic). -/
noncomputable def killedKernel (P : Matrix S S ℝ) : Kernel (Option S) (Option S) := by
  classical
  exact if hP : P.IsRowSubstochastic then
    Matrix.rowStochastic.toKernel
      (PaperLib.Matrix.IsRowSubstochastic.isStochasticMatrix_killedMatrix hP).toRowStochastic
  else Kernel.id

/-- Bridge identifying `killedKernel P` with `Matrix.rowStochastic.toKernel` for
row-substochastic `P`. -/
theorem killedKernel_eq_toKernel [DecidableEq S] {P : Matrix S S ℝ} (hP : P.IsRowSubstochastic) :
    killedKernel P =
      Matrix.rowStochastic.toKernel
        (PaperLib.Matrix.IsRowSubstochastic.isStochasticMatrix_killedMatrix
          hP).toRowStochastic := by
  classical
  change (if h : P.IsRowSubstochastic then _ else Kernel.id) = _
  rw [dite_eq_left hP]
  apply (ProbabilityTheory.Kernel.toMatrix_inj _ _).mp; ext x y; simp

/-- `PaperLib.ProbabilityTheory.Kernel.killedKernel P` is always a Markov kernel. -/
instance instIsMarkovKernelKilledKernel (P : Matrix S S ℝ) :
    IsMarkovKernel (killedKernel P) := by
  classical
  change IsMarkovKernel (if hP : P.IsRowSubstochastic then _ else Kernel.id)
  split_ifs <;> infer_instance

@[simp] theorem killedKernel_apply_singleton {P : Matrix S S ℝ} (hP : P.IsRowSubstochastic)
    (x y : Option S) :
    killedKernel P x {y} = ENNReal.ofReal (PaperLib.Matrix.killedMatrix P x y) := by
  classical
  rw [killedKernel_eq_toKernel hP, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]

@[simp] theorem killedKernel_pow_apply_singleton [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P.IsRowSubstochastic) (n : ℕ) (x y : Option S) :
    ((killedKernel P) ^ n) x {y} = ENNReal.ofReal ((PaperLib.Matrix.killedMatrix P ^ n) x y) := by
  rw [killedKernel_eq_toKernel hP, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_pow_apply]

end KilledKernel
end PaperLib.ProbabilityTheory.Kernel

/-! ### 2. Cemetery Accessibility, Seneta Contraction, and Green Matrix -/

namespace PaperLib.Matrix
section CemeteryAndGreen

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- State space `S` has **cemetery access** under `P` if every live state `i : S` reaches `none`
in some positive number of steps `k ≥ 1`. -/
@[expose] def HasCemeteryAccess (P : Matrix S S ℝ) : Prop :=
  ∀ i : S, ∃ k : ℕ, 1 ≤ k ∧ 0 < (killedMatrix P ^ k) (some i) none
theorem hasCemeteryAccess_def (P : Matrix S S ℝ) : HasCemeteryAccess P =
    ∀ i : S, ∃ k : ℕ, 1 ≤ k ∧ 0 < (killedMatrix P ^ k) (some i) none := rfl
@[grind =] theorem hasCemeteryAccess_iff (P : Matrix S S ℝ) : HasCemeteryAccess P ↔
    ∀ i : S, ∃ k : ℕ, 1 ≤ k ∧ 0 < (killedMatrix P ^ k) (some i) none := Iff.rfl

/-- Cemetery accessibility is equivalent to every row having some positive power with row sum
strictly less than `1`. -/
theorem hasCemeteryAccess_iff_exists_pow_rowSum_lt_one (P : Matrix S S ℝ) :
    HasCemeteryAccess P ↔ ∀ i : S, ∃ k : ℕ, 0 < k ∧ ∑ j, (P ^ k) i j < 1 := by
  refine forall_congr' fun i ↦ exists_congr fun k ↦ and_congr (by omega) ?_
  have h := pow_killedMatrix_some_none_add_rowSum P k i
  exact ⟨fun hp ↦ by linarith, fun hlt ↦ by linarith⟩

/-- For a row-substochastic matrix, cemetery accessibility holds iff every state `i` can reach
some state `j` with `0 < killingProb P j`. -/
theorem hasCemeteryAccess_iff_exists_killingProb_pos {P : Matrix S S ℝ}
    (hP : P.IsRowSubstochastic) :
    HasCemeteryAccess P ↔
      ∀ i : S, ∃ j : S, (∃ m : ℕ, 0 < (P ^ m) i j) ∧ 0 < killingProb P j := by
  have hsto := IsRowSubstochastic.isStochasticMatrix_killedMatrix hP
  refine forall_congr' fun i ↦ ⟨fun ⟨k, hk1, hk⟩ ↦ ?_, fun ⟨j, ⟨m, hm⟩, hj⟩ ↦ ?_⟩
  · clear hk1
    induction k with
    | zero => simp at hk
    | succ m ih =>
        rw [pow_succ, Matrix.mul_apply, Fintype.sum_option] at hk
        simp only [killedMatrix_none_none, mul_one, killedMatrix_some_none] at hk
        have hnn : ∀ j : S, 0 ≤ (killedMatrix P ^ m) (some i) (some j) * killingProb P j :=
          fun j ↦ mul_nonneg (pow_apply_nonneg hsto.nonneg m (some i) (some j))
            (IsRowSubstochastic.killingProb_nonneg hP j)
        rcases lt_or_eq_of_le (pow_apply_nonneg hsto.nonneg m (some i) none) with hlt | heq
        · exact ih hlt
        · rw [← heq, zero_add] at hk
          obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦ hnn j).mp hk
          refine ⟨j, ⟨m, ?_⟩, lt_of_le_of_ne (IsRowSubstochastic.killingProb_nonneg hP j)
            fun h0 ↦ by rw [← h0, mul_zero] at hj; exact lt_irrefl _ hj⟩
          rw [← pow_killedMatrix_some_some P i j m]
          exact lt_of_le_of_ne (pow_apply_nonneg hsto.nonneg m (some i) (some j)) fun h0 ↦ by
            rw [← h0, zero_mul] at hj; exact lt_irrefl _ hj
  · refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_option]
    have hnn0 : 0 ≤ (killedMatrix P ^ m) (some i) none * killedMatrix P none none :=
      mul_nonneg (pow_apply_nonneg hsto.nonneg m (some i) none) zero_le_one
    have hnn : ∀ l : S, 0 ≤ (killedMatrix P ^ m) (some i) (some l) * killedMatrix P (some l) none :=
      fun l ↦ mul_nonneg (pow_apply_nonneg hsto.nonneg m (some i) (some l))
        (IsRowSubstochastic.killingProb_nonneg hP l)
    have hj_pos : 0 < (killedMatrix P ^ m) (some i) (some j) * killedMatrix P (some j) none := by
      rw [pow_killedMatrix_some_some, killedMatrix_some_none]; exact mul_pos hm hj
    linarith [Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ j)]

/-- For a sub-Markov matrix with cemetery access, `perronRoot P < 1`. -/
theorem IsSubMarkov.perronRoot_lt_one_of_hasCemeteryAccess {P : Matrix S S ℝ}
    (hP : IsSubMarkov P) (hacc : HasCemeteryAccess P) : perronRoot P < 1 :=
  perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP.isRowSubstochastic
    ((hasCemeteryAccess_iff_exists_pow_rowSum_lt_one P).mp hacc)

/-- The **Green matrix** (potential matrix) `G = (1 - P)⁻¹` associated with `P`. -/
@[expose] noncomputable def greenMatrix (P : Matrix S S ℝ) : Matrix S S ℝ := (1 - P)⁻¹
theorem greenMatrix_def (P : Matrix S S ℝ) : greenMatrix P = (1 - P)⁻¹ := rfl

/-- Neumann-series `HasSum` representation `∑ k, P ^ k = greenMatrix P` when
`perronRoot P < 1`. -/
theorem hasSum_pow_greenMatrix {P : Matrix S S ℝ} (hρ : perronRoot P < 1) :
    HasSum (fun k : ℕ ↦ P ^ k) (greenMatrix P) := hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ

/-- Every entry of `greenMatrix P` is nonnegative when `P ≥ 0` and `perronRoot P < 1`. -/
theorem greenMatrix_nonneg {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (hρ : perronRoot P < 1)
    (i j : S) : 0 ≤ greenMatrix P i j := inv_one_sub_nonneg_of_perronRoot_lt_one hP hρ i j

/-- Right inverse identity `greenMatrix P * (1 - P) = 1` when `perronRoot P < 1`. -/
theorem greenMatrix_mul_one_sub {P : Matrix S S ℝ} (hρ : perronRoot P < 1) :
    greenMatrix P * (1 - P) = 1 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_perronRoot_lt_one hρ
  rw [greenMatrix_def, Matrix.inv_eq_right_inv (by rw [← hu]; exact u.mul_inv), ← hu, u.inv_mul]

/-- Left inverse identity `(1 - P) * greenMatrix P = 1` when `perronRoot P < 1`. -/
theorem one_sub_mul_greenMatrix {P : Matrix S S ℝ} (hρ : perronRoot P < 1) :
    (1 - P) * greenMatrix P = 1 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_perronRoot_lt_one hρ
  rw [greenMatrix_def, Matrix.inv_eq_right_inv (by rw [← hu]; exact u.mul_inv), ← hu, u.mul_inv]

/-- Every diagonal entry of `greenMatrix P` is at least `1` when `P ≥ 0` and `perronRoot P < 1`.
-/
theorem greenMatrix_diag_ge_one {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (hρ : perronRoot P < 1)
    (i : S) : 1 ≤ greenMatrix P i i := by
  have hsum : HasSum (fun k : ℕ ↦ (P ^ k) i i) (greenMatrix P i i) := by
    simpa using Pi.hasSum.mp (Pi.hasSum.mp (hasSum_pow_greenMatrix hρ) i) i
  rw [← hsum.tsum_eq]
  simpa using hsum.summable.le_tsum 0 fun k _ ↦ pow_apply_nonneg hP k i i

/-- Every row sum of `greenMatrix P` is at least `1` when `P ≥ 0` and `perronRoot P < 1`. -/
theorem one_le_rowSum_greenMatrix {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hρ : perronRoot P < 1) (i : S) : 1 ≤ ∑ j, greenMatrix P i j :=
  (greenMatrix_diag_ge_one hP hρ i).trans
    (Finset.single_le_sum (fun j _ ↦ greenMatrix_nonneg hP hρ i j) (Finset.mem_univ i))

/-- Every column sum of `greenMatrix P` is at least `1` when `P ≥ 0` and `perronRoot P < 1`. -/
theorem one_le_colSum_greenMatrix {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hρ : perronRoot P < 1) (j : S) : 1 ≤ ∑ i, greenMatrix P i j :=
  (greenMatrix_diag_ge_one hP hρ j).trans
    (Finset.single_le_sum (fun i _ ↦ greenMatrix_nonneg hP hρ i j) (Finset.mem_univ j))

/-- For any probability distribution `μ`, the sum of `greenMatrix P *ᵥ μ` is at least `1`. -/
theorem one_le_sum_mulVec_greenMatrix {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hρ : perronRoot P < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    1 ≤ ∑ i, (greenMatrix P *ᵥ μ) i := by
  calc 1 = ∑ j, 1 * μ j := by simp [hμ.sum_eq_one]
    _ ≤ ∑ j, (∑ i, greenMatrix P i j) * μ j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (one_le_colSum_greenMatrix hP hρ j) (hμ.nonneg j)
    _ = ∑ i, (greenMatrix P *ᵥ μ) i := by
        simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm

/-- For any probability distribution `μ`, the sum of `μ ᵥ* greenMatrix P` is at least `1`. -/
theorem sum_vecMul_greenMatrix_ge_one {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hρ : perronRoot P < 1) {μ : S → ℝ} (hμ : IsProbDist μ) :
    1 ≤ ∑ j, (μ ᵥ* greenMatrix P) j := by
  calc 1 = ∑ i, μ i * 1 := by simp [hμ.sum_eq_one]
    _ ≤ ∑ i, μ i * ∑ j, greenMatrix P i j := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (one_le_rowSum_greenMatrix hP hρ i) (hμ.nonneg i)
    _ = ∑ j, (μ ᵥ* greenMatrix P) j := by
        simp_rw [Matrix.vecMul, dotProduct, Finset.mul_sum]; exact Finset.sum_comm

end CemeteryAndGreen

/-! ### 3. Resurrected Markov Matrix -/

section Resurrected

variable {S : Type*} [Fintype S]

/-- The **resurrected transition matrix** `K_μ(x, y) := P(x, y) + q(x) μ(y)`. -/
@[expose] def resurrectedMatrix (P : Matrix S S ℝ) (μ : S → ℝ) : Matrix S S ℝ :=
  fun x y ↦ P x y + killingProb P x * μ y
theorem resurrectedMatrix_def (P : Matrix S S ℝ) (μ : S → ℝ) :
    resurrectedMatrix P μ = fun x y ↦ P x y + killingProb P x * μ y := rfl
@[simp, grind =] theorem resurrectedMatrix_apply (P : Matrix S S ℝ) (μ : S → ℝ) (x y : S) :
    resurrectedMatrix P μ x y = P x y + killingProb P x * μ y := rfl

/-- The resurrected matrix of a sub-Markov matrix by a probability distribution is row-stochastic.
-/
theorem isStochasticMatrix_resurrectedMatrix {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {μ : S → ℝ} (hμ : IsProbDist μ) : IsStochasticMatrix (resurrectedMatrix P μ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ add_nonneg (hP.nonneg x y)
    (mul_nonneg (hP.killingProb_nonneg x) (hμ.nonneg y)), fun x ↦ ?_⟩
  simp_rw [resurrectedMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.sum_eq_one,
    mul_one, add_comm (∑ y, P x y), killingProb_add_rowSum]

/-- Entrywise lower bound `P x y ≤ resurrectedMatrix P μ x y`. -/
theorem resurrectedMatrix_ge {P : Matrix S S ℝ} (hP : IsSubMarkov P) {μ : S → ℝ}
    (hμ : IsProbDist μ) (x y : S) : P x y ≤ resurrectedMatrix P μ x y :=
  le_add_of_nonneg_right (mul_nonneg (hP.killingProb_nonneg x) (hμ.nonneg y))

/-- Multi-step entrywise domination `(P ^ n) x y ≤ (resurrectedMatrix P μ ^ n) x y`. -/
theorem pow_le_pow_resurrectedMatrix [DecidableEq S] {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {μ : S → ℝ} (hμ : IsProbDist μ) (n : ℕ) (x y : S) :
    (P ^ n) x y ≤ (resurrectedMatrix P μ ^ n) x y := by
  have hsto := isStochasticMatrix_resurrectedMatrix hP hμ
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (ih x k)
        (resurrectedMatrix_ge hP hμ k y) (hP.nonneg k y) (pow_apply_nonneg hsto.nonneg n x k)

variable [DecidableEq S]

/-- For a sub-Markov matrix with cemetery access and any probability distribution `μ`,
`resurrectedMatrix P μ` is unichain. -/
theorem isUnichain_resurrectedMatrix {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hacc : HasCemeteryAccess P) {μ : S → ℝ} (hμ : IsProbDist μ) :
    (resurrectedMatrix P μ).IsUnichain := by
  have hsto := isStochasticMatrix_resurrectedMatrix hP hμ
  rw [isUnichain_iff_exists_forall_pow_pos hsto]
  obtain ⟨y₀, hy₀⟩ := hμ.exists_pos
  refine ⟨y₀, fun x ↦ ?_⟩
  obtain ⟨z, ⟨m, hm⟩, hz⟩ :=
    (hasCemeteryAccess_iff_exists_killingProb_pos hP.isRowSubstochastic).mp hacc x
  refine ⟨m + 1, ?_⟩
  rw [pow_succ, Matrix.mul_apply]
  have hnn : ∀ l : S, 0 ≤ (resurrectedMatrix P μ ^ m) x l * resurrectedMatrix P μ l y₀ :=
    fun l ↦ mul_nonneg (pow_apply_nonneg hsto.nonneg m x l) (hsto.nonneg l y₀)
  have hm' : 0 < (resurrectedMatrix P μ ^ m) x z :=
    lt_of_lt_of_le hm (pow_le_pow_resurrectedMatrix hP hμ m x z)
  have hzy₀ : 0 < resurrectedMatrix P μ z y₀ :=
    lt_of_lt_of_le (mul_pos hz hy₀) (le_add_of_nonneg_left (hP.nonneg z y₀))
  exact (mul_pos hm' hzy₀).trans_le (Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ z))

/-- Exact stationary distribution of `resurrectedMatrix P μ` for sub-Markov `P` with cemetery
access: `π(μ) = (∑ j, (μ ᵥ* greenMatrix P) j)⁻¹ • (μ ᵥ* greenMatrix P)`. -/
theorem stationary_resurrectedMatrix_eq {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hacc : HasCemeteryAccess P) {μ : S → ℝ} (hμ : IsProbDist μ) :
    (isUnichain_resurrectedMatrix hP hacc hμ).stationary =
      (∑ j, (μ ᵥ* greenMatrix P) j)⁻¹ • (μ ᵥ* greenMatrix P) := by
  have hρ : perronRoot P < 1 := hP.perronRoot_lt_one_of_hasCemeteryAccess hacc
  set G := greenMatrix P; set v : S → ℝ := μ ᵥ* G
  have hv_sum_pos : 0 < ∑ j, v j :=
    lt_of_lt_of_le zero_lt_one (sum_vecMul_greenMatrix_ge_one hP.nonneg hρ hμ)
  set π : S → ℝ := (∑ j, v j)⁻¹ • v
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr
    hv_sum_pos.le) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ.nonneg i)
      (greenMatrix_nonneg hP.nonneg hρ i j)), by
    simp only [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hv_sum_pos.ne'⟩
  have hvP : v ᵥ* P = v - μ := by
    have h1 := greenMatrix_mul_one_sub hρ; rw [Matrix.mul_sub, Matrix.mul_one] at h1
    have hGP : G * P = G - 1 := calc
      G * P = G - (G - G * P) := (sub_sub_cancel G (G * P)).symm
      _ = G - 1 := by rw [h1]
    calc v ᵥ* P = μ ᵥ* (G * P) := by rw [vecMul_vecMul]
      _ = μ ᵥ* (G - 1) := by rw [hGP]
      _ = v - μ := by
          ext j
          simp [v, Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply]
  have hvq : ∑ x, v x * killingProb P x = 1 := by
    have hq : killingProb P = (1 - P) *ᵥ 1 := by
      ext x; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, killingProb_apply]
    calc ∑ x, v x * killingProb P x = v ⬝ᵥ ((1 - P) *ᵥ 1) := by rw [hq]; rfl
      _ = (v ᵥ* (1 - P)) ⬝ᵥ 1 := dotProduct_mulVec v (1 - P) 1
      _ = (μ ᵥ* (G * (1 - P))) ⬝ᵥ 1 := by rw [vecMul_vecMul]
      _ = μ ⬝ᵥ 1 := by rw [greenMatrix_mul_one_sub hρ, vecMul_one]
      _ = 1 := by simpa [dotProduct] using hμ.sum_eq_one
  have hvK : v ᵥ* resurrectedMatrix P μ = v := by
    ext y
    simp only [Matrix.vecMul, dotProduct, resurrectedMatrix_apply, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x, v x * P x y = v y - μ y := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hvP y
    have h2 : ∑ x, v x * (killingProb P x * μ y) = (∑ x, v x * killingProb P x) * μ y := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, h2, hvq, one_mul, sub_add_cancel]
  exact ((isUnichain_resurrectedMatrix hP hacc hμ).eq_stationary hπ_prob
    (by rw [isStationaryMeasure_iff, smul_vecMul, hvK])).symm

end Resurrected
end PaperLib.Matrix

/-! ### 4. Absorption Time and Quasi-Stationary Distributions -/

namespace PaperLib.ProbabilityTheory.Kernel
section AbsorptionTime

variable {S : Type*}

/-- The absorption time `τ_∂` of `ω : ℕ → Option S` into `none`, or `⊤` if never absorbed. -/
@[expose] noncomputable def absorptionTime (ω : ℕ → Option S) : WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → Option S) ↦ ω n) {none} 0 ω
theorem absorptionTime_def (ω : ℕ → Option S) :
    absorptionTime ω = hittingAfter (fun n (ω : ℕ → Option S) ↦ ω n) {none} 0 ω := rfl
@[grind =] theorem absorptionTime_eq_top_iff (ω : ℕ → Option S) :
    absorptionTime ω = ⊤ ↔ ∀ n : ℕ, ω n ≠ none := by
  simp [absorptionTime_def, hittingAfter_eq_top_iff]
@[grind =] theorem absorptionTime_le_iff (ω : ℕ → Option S) (n : ℕ) :
    absorptionTime ω ≤ n ↔ ∃ k ≤ n, ω k = none := by
  have h := hittingAfter_le_iff (u := fun n (ω : ℕ → Option S) ↦ ω n) (s := {none})
    (n := 0) (i := n) (ω := ω)
  simpa [absorptionTime_def] using h
@[grind =] theorem lt_absorptionTime_iff (ω : ℕ → Option S) (n : ℕ) :
    (n : WithTop ℕ) < absorptionTime ω ↔ ∀ k ≤ n, ω k ≠ none := by
  rw [← not_le, absorptionTime_le_iff]; push Not; rfl
/-- Measurability of `absorptionTime` on path space `ℕ → Option S`. -/
theorem measurable_absorptionTime [MeasurableSpace S] :
    Measurable (absorptionTime (S := S)) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter Option.measurableSet_none).measurable'

end AbsorptionTime
end PaperLib.ProbabilityTheory.Kernel

namespace PaperLib.Matrix
section QuasiStationary

variable {S : Type*} [Fintype S]

/-- A probability distribution `ν : S → ℝ` is **quasi-stationary** (a QSD) for `P` if
conditioning on survival up to time `n` reproduces `ν` for every `n : ℕ`. -/
@[expose] def IsQuasiStationary [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) : Prop :=
  IsProbDist ν ∧ ∀ (n : ℕ) (y : S), (∑ x, (ν ᵥ* P ^ n) x) * ν y = (ν ᵥ* P ^ n) y
theorem isQuasiStationary_def [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) :
    IsQuasiStationary P ν =
      (IsProbDist ν ∧ ∀ (n : ℕ) (y : S), (∑ x, (ν ᵥ* P ^ n) x) * ν y = (ν ᵥ* P ^ n) y) := rfl
@[grind =] theorem isQuasiStationary_iff [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) :
    IsQuasiStationary P ν ↔
      IsProbDist ν ∧ ∀ (n : ℕ) (y : S), (∑ x, (ν ᵥ* P ^ n) x) * ν y = (ν ᵥ* P ^ n) y := Iff.rfl

private lemma sum_vecMul_eq_sum_mul_rowSum (A : Matrix S S ℝ) (ν : S → ℝ) :
    ∑ x, (ν ᵥ* A) x = ∑ i, ν i * ∑ x, A i x := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Under a sub-Markov matrix `P`, the `n`-step survival mass `∑ x, (ν ᵥ* P ^ n) x` is strictly
positive for every probability distribution `ν`. -/
theorem sum_vecMul_pow_pos [DecidableEq S] {P : Matrix S S ℝ} (hP : IsSubMarkov P) {ν : S → ℝ}
    (hν : IsProbDist ν) (n : ℕ) : 0 < ∑ x, (ν ᵥ* P ^ n) x := by
  have hPn := hP.pow n
  obtain ⟨i₀, hi₀⟩ := hν.exists_pos
  rw [sum_vecMul_eq_sum_mul_rowSum]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hν.nonneg i) (hPn.rowSum_pos i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hPn.rowSum_pos i₀)⟩

/-- Division characterization of `IsQuasiStationary` for a sub-Markov matrix `P`. -/
theorem isQuasiStationary_iff_div [DecidableEq S] {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (ν : S → ℝ) :
    IsQuasiStationary P ν ↔
      IsProbDist ν ∧ ∀ (n : ℕ) (y : S), ν y = (ν ᵥ* P ^ n) y / ∑ x, (ν ᵥ* P ^ n) x := by
  rw [isQuasiStationary_iff]
  refine and_congr_right fun hν ↦ forall₂_congr fun n y ↦ ?_
  rw [eq_div_iff (sum_vecMul_pow_pos hP hν n).ne', mul_comm]

/-- Left-eigenvector characterization of `IsQuasiStationary`: `IsQuasiStationary P ν` iff
`IsProbDist ν` and `ν ᵥ* P = ρ • ν` for some `ρ : ℝ`. -/
theorem isQuasiStationary_iff_vecMul_eq_smul [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) :
    IsQuasiStationary P ν ↔ IsProbDist ν ∧ ∃ ρ : ℝ, ν ᵥ* P = ρ • ν := by
  rw [isQuasiStationary_iff]
  refine and_congr_right fun hν ↦ ⟨fun h ↦ ⟨∑ x, (ν ᵥ* P) x, by
    ext y; simpa [pow_one, Pi.smul_apply, smul_eq_mul] using (h 1 y).symm⟩, fun ⟨ρ, hρ⟩ n y ↦ ?_⟩
  have hpow : ∀ m : ℕ, ν ᵥ* P ^ m = ρ ^ m • ν := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hρ, smul_smul, pow_succ]
  rw [hpow n]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hν.sum_eq_one, mul_one]

/-- Explicit left-eigenvector characterization `ν ᵥ* P = (∑ x, (ν ᵥ* P) x) • ν`. -/
theorem isQuasiStationary_iff_vecMul_eq_sum_smul [DecidableEq S] (P : Matrix S S ℝ) (ν : S → ℝ) :
    IsQuasiStationary P ν ↔ IsProbDist ν ∧ ν ᵥ* P = (∑ x, (ν ᵥ* P) x) • ν := by
  rw [isQuasiStationary_iff_vecMul_eq_smul]
  refine and_congr_right fun hν ↦ ⟨fun ⟨ρ, hρ⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  have hs : ∑ x, (ν ᵥ* P) x = ρ := by
    simp_rw [hρ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hν.sum_eq_one, mul_one]
  rwa [hs]

/-- If `P` is sub-Markov and `ν ᵥ* P = ρ • ν` with `IsProbDist ν`, then `0 < ρ ≤ 1`. -/
theorem IsQuasiStationary.eigenvalue_pos_and_le_one {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {ν : S → ℝ} (hν : IsProbDist ν) {ρ : ℝ} (hρ : ν ᵥ* P = ρ • ν) : 0 < ρ ∧ ρ ≤ 1 := by
  classical
  have hs : ∑ x, (ν ᵥ* P) x = ρ := by
    simp_rw [hρ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hν.sum_eq_one, mul_one]
  rw [← hs]; refine ⟨by simpa [pow_one] using sum_vecMul_pow_pos hP hν 1, ?_⟩
  rw [sum_vecMul_eq_sum_mul_rowSum]
  calc ∑ i, ν i * ∑ x, P i x ≤ ∑ i, ν i * 1 := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hP.rowSum_le_one i) (hν.nonneg i)
    _ = 1 := by simp [hν.sum_eq_one]

section PathLawBridge

open scoped PaperLib.ProbabilityTheory.QuasiStationary

omit [Fintype S] in
private theorem measurableSet_lt_absorptionTime [MeasurableSpace S]
    [MeasurableSingletonClass S] (n : ℕ) :
    MeasurableSet {ω : ℕ → Option S |
      (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω} := by
  have heq :
      {ω : ℕ → Option S | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω} =
        ⋂ k ∈ Finset.range (n + 1), (fun ω ↦ ω k) ⁻¹' ({none}ᶜ) := by
    ext ω; simp [PaperLib.ProbabilityTheory.Kernel.lt_absorptionTime_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_singleton none).compl.preimage (measurable_pi_apply k)

variable [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem markovChainLaw_killedKernel_apply_some {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {ν : S → ℝ} (hν : IsProbDist ν) (n : ℕ) (y : S) :
    markovChainLaw (hν.toPMF.toMeasure.map some)
        (PaperLib.ProbabilityTheory.Kernel.killedKernel P) {ω | ω n = some y} =
      ENNReal.ofReal ((ν ᵥ* P ^ n) y) := by
  rw [Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.bind_apply (measurableSet_singleton (some y))
      ((PaperLib.ProbabilityTheory.Kernel.killedKernel P) ^ n).aemeasurable,
    lintegral_map
      (((PaperLib.ProbabilityTheory.Kernel.killedKernel P) ^ n).measurable_coe
        (measurableSet_singleton _))
      Option.measurable_some, lintegral_fintype]
  have hnn : ∀ x : S, 0 ≤ (P ^ n) x y * ν x :=
    fun x ↦ mul_nonneg (pow_apply_nonneg hP.nonneg n x y) (hν.nonneg x)
  calc ∑ x : S, ((PaperLib.ProbabilityTheory.Kernel.killedKernel P) ^ n) (some x) {some y} *
          hν.toPMF.toMeasure {x}
      = ∑ x : S, ENNReal.ofReal ((P ^ n) x y * ν x) := Finset.sum_congr rfl fun x _ ↦ by
        rw [PaperLib.ProbabilityTheory.Kernel.killedKernel_pow_apply_singleton
            hP.isRowSubstochastic,
          pow_killedMatrix_some_some, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
          IsProbDist.toPMF_apply, ← ENNReal.ofReal_mul (pow_apply_nonneg hP.nonneg n x y)]
    _ = ENNReal.ofReal (∑ x : S, (P ^ n) x y * ν x) :=
        (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x).symm
    _ = ENNReal.ofReal ((ν ᵥ* P ^ n) y) := by
        congr 1; simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

omit [DecidableEq S] in
private theorem ae_lt_absorptionTime_iff_ne_none {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {ν : S → ℝ} (hν : IsProbDist ν) (n : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (hν.toPMF.toMeasure.map some)
        (PaperLib.ProbabilityTheory.Kernel.killedKernel P),
      ((n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω ↔ ω n ≠ none) := by
  classical
  filter_upwards [(PaperLib.ProbabilityTheory.Kernel.killedKernel P).ae_forall_reaches
    (hν.toPMF.toMeasure.map some)] with ω hω
  refine ⟨fun hlt ↦
    (PaperLib.ProbabilityTheory.Kernel.lt_absorptionTime_iff ω n).mp hlt n le_rfl, fun hne ↦ ?_⟩
  rw [PaperLib.ProbabilityTheory.Kernel.lt_absorptionTime_iff]; intro k hkn hnone
  obtain ⟨m, hm⟩ := (Kernel.reaches_def (ω k) (ω n)).mp (hω k n hkn)
  rw [hnone, PaperLib.ProbabilityTheory.Kernel.killedKernel_pow_apply_singleton
    hP.isRowSubstochastic] at hm
  cases hωn : ω n with
  | none => exact hne hωn
  | some y => rw [hωn, pow_killedMatrix_none_some, ENNReal.ofReal_zero] at hm; exact lt_irrefl 0 hm

/-- Exact probabilistic characterization of `PaperLib.Matrix.IsQuasiStationary` via survival
conditioning of the killed Markov chain
`markovChainLaw (hν.toPMF.toMeasure.map some) (PaperLib.ProbabilityTheory.Kernel.killedKernel P)`.
-/
theorem isQuasiStationary_iff_markovChainLaw {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    IsQuasiStationary P ν ↔
      ∀ (n : ℕ) (y : S),
        (markovChainLaw (hν.toPMF.toMeasure.map some)
            (PaperLib.ProbabilityTheory.Kernel.killedKernel P))[{ω | ω n = some y} |
          {ω | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω}] =
          ENNReal.ofReal (ν y) := by
  set Ppath := markovChainLaw (hν.toPMF.toMeasure.map some)
    (PaperLib.ProbabilityTheory.Kernel.killedKernel P)
  have hcond_eq (n : ℕ) (y : S) :
      Ppath[{ω | ω n = some y} |
          {ω | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω}] =
        ENNReal.ofReal ((ν ᵥ* P ^ n) y / ∑ x, (ν ᵥ* P ^ n) x) := by
    have hsurv : Ppath {ω | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω} =
        ENNReal.ofReal (∑ x, (ν ᵥ* P ^ n) x) := by
      have hae : Ppath {ω | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω} =
          Ppath {ω | ω n ≠ none} := by
        refine measure_congr ?_
        filter_upwards [ae_lt_absorptionTime_iff_ne_none hP hν n] with ω hω
        exact hω
      have hunion : {ω : ℕ → Option S | ω n ≠ none} = ⋃ y : S, {ω | ω n = some y} := by
        ext ω; cases h : ω n <;> simp [h]
      have hdisj : Pairwise fun y₁ y₂ : S ↦
          Disjoint {ω : ℕ → Option S | ω n = some y₁} {ω | ω n = some y₂} :=
        fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          hne (Option.some.inj (h1.symm.trans h2))
      rw [hae, hunion, measure_iUnion hdisj fun y ↦ (measurableSet_singleton (some y)).preimage
        (measurable_pi_apply n), tsum_fintype,
        Finset.sum_congr rfl fun y _ ↦ markovChainLaw_killedKernel_apply_some hP hν n y]
      exact (ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Finset.sum_nonneg fun x _ ↦
        mul_nonneg (hν.nonneg x) (pow_apply_nonneg hP.nonneg n x y)).symm
    have hinter :
        Ppath ({ω | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω} ∩
            {ω | ω n = some y}) =
          ENNReal.ofReal ((ν ᵥ* P ^ n) y) := by
      have hae :
          Ppath ({ω | (n : WithTop ℕ) < PaperLib.ProbabilityTheory.Kernel.absorptionTime ω} ∩
              {ω | ω n = some y}) =
            Ppath {ω | ω n = some y} := by
        refine measure_congr ?_
        filter_upwards [ae_lt_absorptionTime_iff_ne_none hP hν n] with ω hω
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω.mpr (by simp [h]), h⟩⟩
      rw [hae, markovChainLaw_killedKernel_apply_some hP hν n y]
    have hvy : 0 ≤ (ν ᵥ* P ^ n) y := Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hν.nonneg x) (pow_apply_nonneg hP.nonneg n x y)
    rw [cond_apply (measurableSet_lt_absorptionTime n), hsurv, hinter, div_eq_mul_inv,
      ← ENNReal.ofReal_inv_of_pos (sum_vecMul_pow_pos hP hν n), mul_comm, ← ENNReal.ofReal_mul hvy]
  rw [isQuasiStationary_iff_div hP]; simp only [hν, true_and]
  refine forall₂_congr fun n y ↦ ?_
  have hvy : 0 ≤ (ν ᵥ* P ^ n) y := Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hν.nonneg x) (pow_apply_nonneg hP.nonneg n x y)
  rw [hcond_eq n y,
    ENNReal.ofReal_eq_ofReal_iff (div_nonneg hvy (sum_vecMul_pow_pos hP hν n).le) (hν.nonneg y),
    eq_comm]

end PathLawBridge
end QuasiStationary
end PaperLib.Matrix

/-! ### 5. Reflexive Reachability, Communicating Classes, Maximal Classes, and Thresholds -/

namespace PaperLib.Matrix

section ReflexiveClasses
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Reflexive reachability `i ⇝ j` in `P`: `∃ k : ℕ, 0 < (P ^ k) i j`. -/
@[expose] def ReflReach (P : Matrix S S ℝ) (i j : S) : Prop := ∃ k : ℕ, 0 < (P ^ k) i j
theorem reflReach_def (P : Matrix S S ℝ) (i j : S) :
    ReflReach P i j = ∃ k : ℕ, 0 < (P ^ k) i j := rfl
@[grind =] theorem reflReach_iff (P : Matrix S S ℝ) (i j : S) :
    ReflReach P i j ↔ ∃ k : ℕ, 0 < (P ^ k) i j := Iff.rfl
@[simp] theorem ReflReach.refl (P : Matrix S S ℝ) (i : S) : ReflReach P i i := ⟨0, by simp⟩
theorem reflReach_of_pos {P : Matrix S S ℝ} {i j : S} (h : 0 < P i j) : ReflReach P i j :=
  ⟨1, by simpa using h⟩

/-- Reflexive reachability is equivalent to equality or positive-length access `HasAccess`. -/
theorem reflReach_iff_eq_or_hasAccess (P : Matrix S S ℝ) (i j : S) :
    ReflReach P i j ↔ i = j ∨ HasAccess P i j := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · left; by_contra hne; simp [hne] at hk
    · right; exact ⟨k, hkpos, hk⟩
  · rintro (rfl | ⟨k, _, hk⟩) <;> [exact ReflReach.refl P i; exact ⟨k, hk⟩]

/-- For nonnegative matrices, reflexive reachability is transitive. -/
theorem ReflReach.trans {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {i k j : S}
    (hik : ReflReach P i k) (hkj : ReflReach P k j) : ReflReach P i j := by
  obtain ⟨m, hm⟩ := hik; obtain ⟨n, hn⟩ := hkj
  refine ⟨m + n, ?_⟩; rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun l _ ↦ mul_nonneg (pow_apply_nonneg hP m i l) (pow_apply_nonneg hP n l j))
    ⟨k, Finset.mem_univ k, mul_pos hm hn⟩

/-- For nonnegative matrices, reflexive reachability equals `ReflTransGen P.supportDigraph.Adj`. -/
theorem reflReach_iff_reflTransGen {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (i j : S) :
    ReflReach P i j ↔ Relation.ReflTransGen P.supportDigraph.Adj i j :=
  (reflTransGen_supportDigraph_iff_exists_pow_pos hP i j).symm

/-- Mutual reflexive communication `i ↭ j` in `P`. -/
@[expose] def ReflCommunicates (P : Matrix S S ℝ) (i j : S) : Prop :=
  ReflReach P i j ∧ ReflReach P j i
theorem reflCommunicates_def (P : Matrix S S ℝ) (i j : S) :
    ReflCommunicates P i j = (ReflReach P i j ∧ ReflReach P j i) := rfl
@[grind =] theorem reflCommunicates_iff (P : Matrix S S ℝ) (i j : S) :
    ReflCommunicates P i j ↔ ReflReach P i j ∧ ReflReach P j i := Iff.rfl
@[simp] theorem ReflCommunicates.refl (P : Matrix S S ℝ) (i : S) : ReflCommunicates P i i :=
  ⟨ReflReach.refl P i, ReflReach.refl P i⟩
theorem ReflCommunicates.symm {P : Matrix S S ℝ} {i j : S} (h : ReflCommunicates P i j) :
    ReflCommunicates P j i := ⟨h.2, h.1⟩
theorem ReflCommunicates.trans {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {i k j : S}
    (hik : ReflCommunicates P i k) (hkj : ReflCommunicates P k j) : ReflCommunicates P i j :=
  ⟨hik.1.trans hP hkj.1, hkj.2.trans hP hik.2⟩
theorem reflCommunicates_equivalence {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    Equivalence (ReflCommunicates P) :=
  ⟨ReflCommunicates.refl P, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans hP h2⟩

/-- The reflexive communicating class of state `i` under `P`. -/
@[expose] def commClass (P : Matrix S S ℝ) (i : S) : Set S := {j : S | ReflCommunicates P i j}
theorem commClass_def (P : Matrix S S ℝ) (i : S) :
    commClass P i = {j : S | ReflCommunicates P i j} := rfl
@[simp, grind =] theorem mem_commClass_iff (P : Matrix S S ℝ) (i j : S) :
    j ∈ commClass P i ↔ ReflCommunicates P i j := Iff.rfl

/-- A subset `C ⊆ S` is a **reflexive communicating class** of `P`. -/
@[expose] def IsCommClass (P : Matrix S S ℝ) (C : Set S) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, ReflCommunicates P i j) ∧
    (∀ i ∈ C, ∀ k, k ∉ C → ¬ ReflCommunicates P i k)
theorem isCommClass_def (P : Matrix S S ℝ) (C : Set S) :
    IsCommClass P C = (C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, ReflCommunicates P i j) ∧
      (∀ i ∈ C, ∀ k, k ∉ C → ¬ ReflCommunicates P i k)) := rfl
theorem isCommClass_iff (P : Matrix S S ℝ) (C : Set S) :
    IsCommClass P C ↔ C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, ReflCommunicates P i j) ∧
      (∀ i ∈ C, ∀ k, k ∉ C → ¬ ReflCommunicates P i k) := Iff.rfl
/-- For nonnegative `P`, `commClass P i` is a reflexive communicating class for every `i : S`. -/
theorem isCommClass_commClass {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (i : S) :
    IsCommClass P (commClass P i) :=
  ⟨⟨i, ReflCommunicates.refl P i⟩, fun _ ha _ hb ↦ ha.symm.trans hP hb,
    fun _ ha _ hk hak ↦ hk (ha.trans hP hak)⟩
theorem IsCommClass.eq_of_mem_of_mem {P : Matrix S S ℝ} {I J : Set S} (hI : IsCommClass P I)
    (hJ : IsCommClass P J) {x : S} (hxI : x ∈ I) (hxJ : x ∈ J) : I = J := by
  ext y
  exact ⟨fun hyI ↦ by_contra fun hyJ ↦ hJ.2.2 x hxJ y hyJ (hI.2.1 x hxI y hyI),
    fun hyJ ↦ by_contra fun hyI ↦ hI.2.2 x hxI y hyI (hJ.2.1 x hxJ y hyJ)⟩
theorem IsCommClass.disjoint_of_ne {P : Matrix S S ℝ} {I J : Set S} (hI : IsCommClass P I)
    (hJ : IsCommClass P J) (hne : I ≠ J) : Disjoint I J :=
  Set.disjoint_left.mpr fun _ hxI hxJ ↦ hne (hI.eq_of_mem_of_mem hJ hxI hxJ)
theorem IsCommClass.eq_commClass {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {C : Set S}
    (hC : IsCommClass P C) {i : S} (hi : i ∈ C) : C = commClass P i :=
  hC.eq_of_mem_of_mem (isCommClass_commClass hP i) hi (ReflCommunicates.refl P i)

/-- The accessible closure `Ī` of `I ⊆ S`: all states reflexively reachable from `I`. -/
@[expose] def accessibleClosure (P : Matrix S S ℝ) (I : Set S) : Set S :=
  {j : S | ∃ i ∈ I, ReflReach P i j}
theorem accessibleClosure_def (P : Matrix S S ℝ) (I : Set S) :
    accessibleClosure P I = {j : S | ∃ i ∈ I, ReflReach P i j} := rfl
@[grind =] theorem mem_accessibleClosure_iff (P : Matrix S S ℝ) (I : Set S) (j : S) :
    j ∈ accessibleClosure P I ↔ ∃ i ∈ I, ReflReach P i j := Iff.rfl
theorem subset_accessibleClosure (P : Matrix S S ℝ) (I : Set S) : I ⊆ accessibleClosure P I :=
  fun i hi ↦ ⟨i, hi, ReflReach.refl P i⟩
theorem accessibleClosure_mono (P : Matrix S S ℝ) {I J : Set S} (hIJ : I ⊆ J) :
    accessibleClosure P I ⊆ accessibleClosure P J := fun _ ⟨i, hi, hij⟩ ↦ ⟨i, hIJ hi, hij⟩
theorem accessibleClosure_accessibleClosure {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (I : Set S) : accessibleClosure P (accessibleClosure P I) = accessibleClosure P I :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨i, hi, hik⟩, hkj⟩ ↦ ⟨i, hi, hik.trans hP hkj⟩)
    (subset_accessibleClosure P _)

/-- A subset `I ⊆ S` is **closed** under `P` if `accessibleClosure P I = I`. -/
@[expose] def IsClosedSet (P : Matrix S S ℝ) (I : Set S) : Prop := accessibleClosure P I = I
theorem isClosedSet_def (P : Matrix S S ℝ) (I : Set S) :
    IsClosedSet P I = (accessibleClosure P I = I) := rfl
@[grind =] theorem isClosedSet_iff (P : Matrix S S ℝ) (I : Set S) :
    IsClosedSet P I ↔ ∀ i ∈ I, ∀ j, ReflReach P i j → j ∈ I := by
  rw [isClosedSet_def]
  exact ⟨fun h i hi j hij ↦ h ▸ ⟨i, hi, hij⟩,
    fun h ↦ Set.Subset.antisymm (fun j ⟨i, hi, hij⟩ ↦ h i hi j hij) (subset_accessibleClosure P I)⟩
theorem isClosedSet_accessibleClosure {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (I : Set S) :
    IsClosedSet P (accessibleClosure P I) := accessibleClosure_accessibleClosure hP I

/-- For nonnegative `P`, `I` is closed iff `P i j = 0` for all `i ∈ I` and `j ∉ I`. -/
theorem isClosedSet_iff_eq_zero {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (I : Set S) :
    IsClosedSet P I ↔ ∀ i ∈ I, ∀ j ∉ I, P i j = 0 := by
  rw [isClosedSet_iff]
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi j ⟨k, hk⟩ ↦ ?_⟩
  · by_contra hne
    exact hj (h i hi j (reflReach_of_pos (lt_of_le_of_ne (hP i j) (Ne.symm hne))))
  · suffices key : ∀ m a, a ∈ I → 0 < (P ^ m) a j → j ∈ I from key k i hi hk
    intro m; induction m with
    | zero => intro a ha hm; by_cases haj : a = j <;> [exact haj ▸ ha; simp [haj] at hm]
    | succ m ih =>
        intro a ha hm; rw [pow_succ', Matrix.mul_apply] at hm
        obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
          mul_nonneg (hP a l) (pow_apply_nonneg hP m l j)).mp hm
        have hal : 0 < P a l := lt_of_le_of_ne (hP a l) fun h0 ↦ by
          rw [← h0, zero_mul] at hl; exact lt_irrefl _ hl
        have hlj : 0 < (P ^ m) l j := lt_of_le_of_ne (pow_apply_nonneg hP m l j) fun h0 ↦ by
          rw [← h0, mul_zero] at hl; exact lt_irrefl _ hl
        exact ih l (by_contra fun hl_not ↦ hal.ne' (h a ha l hl_not)) hlj

/-- Restricting a sub-Markov matrix `P` to a closed subset `I` yields a sub-Markov matrix. -/
theorem IsClosedSet.isSubMarkov_submatrixClass {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {I : Set S} (hI : IsClosedSet P I) [Fintype I] : IsSubMarkov (submatrixClass P I) := by
  have hzero := (isClosedSet_iff_eq_zero hP.nonneg I).mp hI
  refine ⟨fun a b ↦ hP.nonneg a.1 b.1, fun a ↦ ?_⟩
  let T : Finset S := (Finset.univ : Finset I).map ⟨Subtype.val, Subtype.coe_injective⟩
  have hrow : ∑ b : I, submatrixClass P I a b = ∑ j : S, P a.1 j := calc
    ∑ b : I, submatrixClass P I a b = ∑ j ∈ T, P a.1 j := by rw [Finset.sum_map]; rfl
    _ = ∑ j : S, P a.1 j := Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
        hzero a.1 a.2 j fun hjI ↦ hj (Finset.mem_map.mpr ⟨⟨j, hjI⟩, Finset.mem_univ _, rfl⟩)
  rw [hrow]; exact ⟨hP.rowSum_pos a.1, hP.rowSum_le_one a.1⟩

/-- Strict class accessibility `I ≻ J` (`I ≠ J` and some state in `I` reflexively reaches `J`). -/
@[expose] def ClassStrictAccess (P : Matrix S S ℝ) (I J : Set S) : Prop :=
  I ≠ J ∧ ∃ i ∈ I, ∃ j ∈ J, ReflReach P i j
theorem classStrictAccess_def (P : Matrix S S ℝ) (I J : Set S) :
    ClassStrictAccess P I J = (I ≠ J ∧ ∃ i ∈ I, ∃ j ∈ J, ReflReach P i j) := rfl
theorem classStrictAccess_iff (P : Matrix S S ℝ) (I J : Set S) :
    ClassStrictAccess P I J ↔ I ≠ J ∧ ∃ i ∈ I, ∃ j ∈ J, ReflReach P i j := Iff.rfl

/-- Between reflexive communicating classes of a nonnegative matrix, strict class accessibility
holds iff `I ≠ J` and every state in `I` reflexively reaches every state in `J`. -/
theorem classStrictAccess_iff_forall {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {I J : Set S}
    (hI : IsCommClass P I) (hJ : IsCommClass P J) :
    ClassStrictAccess P I J ↔ I ≠ J ∧ ∀ i ∈ I, ∀ j ∈ J, ReflReach P i j := by
  rw [classStrictAccess_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨i₀, hi₀, j₀, hj₀, h⟩ i hi j hj ↦
    ((hI.2.1 i hi i₀ hi₀).1.trans hP h).trans hP (hJ.2.1 j₀ hj₀ j hj).1, fun h ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hI.1; obtain ⟨j₀, hj₀⟩ := hJ.1
  exact ⟨i₀, hi₀, j₀, hj₀, h i₀ hi₀ j₀ hj₀⟩

/-- Strict class accessibility is asymmetric on reflexive communicating classes. -/
theorem ClassStrictAccess.asymm {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) {I J : Set S}
    (hI : IsCommClass P I) (hJ : IsCommClass P J) (hIJ : ClassStrictAccess P I J) :
    ¬ ClassStrictAccess P J I := by
  intro hJI; obtain ⟨hne, i, hi, j, hj, hij⟩ := hIJ
  have hji : ReflReach P j i := ((classStrictAccess_iff_forall hP hJ hI).mp hJI).2 j hj i hi
  exact hne (hI.eq_of_mem_of_mem hJ hi (by_contra fun hiJ ↦ hJ.2.2 j hj i hiJ ⟨hji, hij⟩))

/-- Strict class accessibility is transitive on reflexive communicating classes. -/
theorem ClassStrictAccess.trans_of_isCommClass {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {I K J : Set S} (hI : IsCommClass P I) (hK : IsCommClass P K) (hJ : IsCommClass P J)
    (hIK : ClassStrictAccess P I K) (hKJ : ClassStrictAccess P K J) :
    ClassStrictAccess P I J := by
  obtain ⟨hne1, i, hi, k₁, hk₁, hik⟩ := hIK; obtain ⟨hne2, k₂, hk₂, j, hj, hkj⟩ := hKJ
  refine ⟨?_, i, hi, j, hj, (hik.trans hP (hK.2.1 k₁ hk₁ k₂ hk₂).1).trans hP hkj⟩
  rintro rfl
  exact ClassStrictAccess.asymm hP hI hK ⟨hne1, i, hi, k₁, hk₁, hik⟩
    ⟨hne2, k₂, hk₂, j, hj, hkj⟩

/-- A subset `J ⊆ S` is a **maximal class** of `P` if it is a reflexive communicating class and
every reflexive communicating class `K` strictly accessed from `J` has strictly smaller Perron
root. -/
@[expose] def IsMaximalClass (P : Matrix S S ℝ) (J : Set S) : Prop :=
  IsCommClass P J ∧ ∀ K : Set S, IsCommClass P K → ClassStrictAccess P J K →
    ∀ [Fintype J] [Fintype K], perronRoot (submatrixClass P K) < perronRoot (submatrixClass P J)

theorem isMaximalClass_def (P : Matrix S S ℝ) (J : Set S) :
    IsMaximalClass P J = (IsCommClass P J ∧ ∀ K : Set S, IsCommClass P K →
      ClassStrictAccess P J K → ∀ [Fintype J] [Fintype K],
        perronRoot (submatrixClass P K) < perronRoot (submatrixClass P J)) := rfl

theorem isMaximalClass_iff_of_fintype (P : Matrix S S ℝ) (J : Set S) [Fintype J] :
    IsMaximalClass P J ↔ IsCommClass P J ∧ ∀ K : Set S, IsCommClass P K →
      ClassStrictAccess P J K → ∀ [Fintype K],
        perronRoot (submatrixClass P K) < perronRoot (submatrixClass P J) := by
  refine and_congr_right fun _ ↦ forall₃_congr fun K _ _ ↦ ⟨fun h _ ↦ h, fun h instJ _ ↦ ?_⟩
  convert h

/-- Every closed reflexive communicating class is maximal. -/
theorem IsClosedSet.isMaximalClass {P : Matrix S S ℝ} {J : Set S} (hJc : IsCommClass P J)
    (hJ : IsClosedSet P J) : IsMaximalClass P J :=
  ⟨hJc, fun _ hK ⟨hne, i, hi, k, hk, hik⟩ _ _ ↦
    absurd (hJc.eq_of_mem_of_mem hK ((isClosedSet_iff P J).mp hJ i hi k hik) hk) hne⟩

end ReflexiveClasses

section SetPerronHelpers

private noncomputable def setPerron {S : Type*} [Finite S] (P : Matrix S S ℝ) (K : Set S) : ℝ :=
  @perronRoot K (Fintype.ofFinite K) (submatrixClass P K)

private lemma setPerron_eq {S : Type*} [Finite S] (P : Matrix S S ℝ) (K : Set S) [Fintype K] :
    setPerron P K = perronRoot (submatrixClass P K) := by
  dsimp [setPerron]; congr 1; exact Subsingleton.elim _ _

private noncomputable def allSubsetsFinset (S : Type*) [Fintype S] : Finset (Set S) := by
  classical exact Finset.image (fun K : Finset S ↦ (K : Set S)) Finset.univ

private lemma mem_allSubsetsFinset {S : Type*} [Fintype S] (K : Set S) :
    K ∈ allSubsetsFinset S := by
  classical
  change K ∈ Finset.image (fun K : Finset S ↦ (K : Set S)) Finset.univ
  exact Finset.mem_image.mpr ⟨K.toFinset, Finset.mem_univ _, Set.coe_toFinset K⟩

end SetPerronHelpers

section BridgesAndStructure
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every `PerronReducible.IsCommunicatingClass` is a `PaperLib.Matrix.IsCommClass`. -/
theorem IsCommunicatingClass.isCommClass {P : Matrix S S ℝ} {J : Set S}
    (hJ : P.IsCommunicatingClass J) : IsCommClass P J := by
  refine ⟨hJ.1, fun i hi j hj ↦ ?_, fun i hi k hk hcomm ↦ ?_⟩
  · have h := hJ.2.1 i hi j hj
    exact ⟨(reflReach_iff_eq_or_hasAccess P i j).mpr (Or.inr h.1),
      (reflReach_iff_eq_or_hasAccess P j i).mpr (Or.inr h.2)⟩
  · have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
    exact hJ.2.2 i hi k hk ⟨((reflReach_iff_eq_or_hasAccess P i k).mp hcomm.1).resolve_left hne,
      ((reflReach_iff_eq_or_hasAccess P k i).mp hcomm.2).resolve_left hne.symm⟩

/-- A reflexive communicating class containing a state with positive-length self-access is a
`PerronReducible.IsCommunicatingClass`. -/
theorem IsCommClass.isCommunicatingClass_of_hasAccess {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J : Set S} (hJ : IsCommClass P J) {i₀ : S} (hi₀ : i₀ ∈ J) (hacc : HasAccess P i₀ i₀) :
    P.IsCommunicatingClass J := by
  refine ⟨hJ.1, fun a ha b hb ↦ ?_, fun a ha k hk hcomm ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; by_cases hai : a = i₀
      · subst hai; exact ⟨hacc, hacc⟩
      · have h1 := ((reflReach_iff_eq_or_hasAccess P a i₀).mp
          (hJ.2.1 a ha i₀ hi₀).1).resolve_left hai
        have h2 := ((reflReach_iff_eq_or_hasAccess P i₀ a).mp
          (hJ.2.1 i₀ hi₀ a ha).1).resolve_left (Ne.symm hai)
        exact ⟨h1.trans hP h2, h1.trans hP h2⟩
    · exact ⟨((reflReach_iff_eq_or_hasAccess P a b).mp (hJ.2.1 a ha b hb).1).resolve_left hab,
        ((reflReach_iff_eq_or_hasAccess P b a).mp (hJ.2.1 b hb a ha).1).resolve_left (Ne.symm hab)⟩
  · exact hJ.2.2 a ha k hk ⟨(reflReach_iff_eq_or_hasAccess P a k).mpr (Or.inr hcomm.1),
      (reflReach_iff_eq_or_hasAccess P k a).mpr (Or.inr hcomm.2)⟩

/-- Any nontrivial reflexive communicating class is a `PerronReducible.IsCommunicatingClass`. -/
theorem IsCommClass.isCommunicatingClass_of_nontrivial {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J : Set S} (hJ : IsCommClass P J) (hn : Nontrivial J) : P.IsCommunicatingClass J := by
  obtain ⟨a, b, hab⟩ := hn; have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have h1 := ((reflReach_iff_eq_or_hasAccess P a.1 b.1).mp
    (hJ.2.1 a.1 a.2 b.1 b.2).1).resolve_left hab'
  have h2 := ((reflReach_iff_eq_or_hasAccess P b.1 a.1).mp
    (hJ.2.1 b.1 b.2 a.1 a.2).1).resolve_left hab'.symm
  exact hJ.isCommunicatingClass_of_hasAccess hP a.2 (h1.trans hP h2)

/-- A reflexive communicating class whose principal submatrix has positive Perron root is a
`PerronReducible.IsCommunicatingClass`. -/
theorem IsCommClass.isCommunicatingClass_of_perronRoot_pos {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {J : Set S} (hJ : IsCommClass P J) [Fintype J]
    (hρ : 0 < perronRoot (submatrixClass P J)) : P.IsCommunicatingClass J := by
  classical
  by_cases hn : Nontrivial J
  · exact hJ.isCommunicatingClass_of_nontrivial hP hn
  · rw [not_nontrivial_iff_subsingleton] at hn
    obtain ⟨i₀, hi₀⟩ := hJ.1
    by_cases hacc : HasAccess P i₀ i₀
    · exact hJ.isCommunicatingClass_of_hasAccess hP hi₀ hacc
    · have h0 : submatrixClass P J = 0 := by
        ext a b
        rw [Subsingleton.elim a ⟨i₀, hi₀⟩, Subsingleton.elim b ⟨i₀, hi₀⟩, submatrixClass_apply]
        exact le_antisymm (not_lt.mp fun hp ↦ hacc (hasAccess_of_pos hp)) (hP i₀ i₀)
      have hzero : perronRoot (submatrixClass P J) = 0 := by
        let _ : NormedRing (Matrix J J ℂ) := Matrix.linftyOpNormedRing
        rw [perronRoot_eq_gelfandRadius, h0,
          show (0 : Matrix J J ℝ).map Complex.ofReal = 0 from by ext _a _b; simp,
          gelfandRadius_zero]
      linarith

/-- For a sub-Markov matrix `P`, every maximal class has strictly positive Perron root. -/
theorem IsMaximalClass.perronRoot_pos {P : Matrix S S ℝ} (hP : IsSubMarkov P) {J : Set S}
    (hJ : IsMaximalClass P J) [Fintype J] : 0 < perronRoot (submatrixClass P J) := by
  by_contra! hle
  have hclosed : IsClosedSet P J := by
    classical
    rw [isClosedSet_iff]; intro i hi k hik; by_contra hk
    have hK := isCommClass_commClass hP.nonneg k
    have hne : J ≠ commClass P k := fun heq ↦ hk (heq ▸ ReflCommunicates.refl P k)
    have _ : Fintype (commClass P k) := Fintype.ofFinite _
    have hlt := hJ.2 (commClass P k) hK ⟨hne, i, hi, k, ReflCommunicates.refl P k, hik⟩
    linarith [perronRoot_nonneg (submatrixClass P (commClass P k))]
  have hsub := hclosed.isSubMarkov_submatrixClass hP
  obtain ⟨i₀, hi₀⟩ := hJ.1.1; have _ : Nonempty J := ⟨⟨i₀, hi₀⟩⟩
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a : J ↦ ∑ b : J, submatrixClass P J a b
  have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hsub.rowSum_pos a
  linarith [le_perronRoot_of_le_rowSum hsub.nonneg hc_pos.le
    fun a ↦ Finset.inf'_le (fun x : J ↦ ∑ b : J, submatrixClass P J x b) (Finset.mem_univ a)]

/-- For a sub-Markov matrix `P`, every maximal class is a `PerronReducible.IsCommunicatingClass`.
-/
theorem IsMaximalClass.isCommunicatingClass {P : Matrix S S ℝ} (hP : IsSubMarkov P) {J : Set S}
    (hJ : IsMaximalClass P J) : P.IsCommunicatingClass J := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  exact hJ.1.isCommunicatingClass_of_perronRoot_pos hP.nonneg (hJ.perronRoot_pos hP)

/-- For a sub-Markov matrix `P`, the principal submatrix on every maximal class is irreducible. -/
theorem IsMaximalClass.isIrreducible_submatrixClass {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    {J : Set S} (hJ : IsMaximalClass P J) : (submatrixClass P J).IsIrreducible :=
  Matrix.isIrreducible_submatrixClass hP.nonneg (hJ.isCommunicatingClass hP)

/-- Every reflexive communicating class of a nonnegative matrix can reach a maximal class whose
Perron root is at least as large. -/
theorem exists_maximal_accessible_perronRoot_ge {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {J : Set S} (hJ : IsCommClass P J) [Fintype J] :
    ∃ K : Set S, IsMaximalClass P K ∧ (∃ i ∈ J, ∃ k ∈ K, ReflReach P i k) ∧
      ∀ [Fintype K], perronRoot (submatrixClass P J) ≤ perronRoot (submatrixClass P K) := by
  classical
  let 𝒜 : Finset (Set S) := (allSubsetsFinset S).filter fun K ↦
    IsCommClass P K ∧ (∃ i ∈ J, ∃ k ∈ K, ReflReach P i k) ∧
      perronRoot (submatrixClass P J) ≤ setPerron P K
  obtain ⟨i₀, hi₀⟩ := hJ.1
  have hJ_mem : J ∈ 𝒜 := Finset.mem_filter.mpr ⟨mem_allSubsetsFinset J, hJ,
    ⟨i₀, hi₀, i₀, hi₀, ReflReach.refl P i₀⟩, (setPerron_eq P J).ge⟩
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image 𝒜
    (fun K ↦ (accessibleClosure P K).toFinset.card) ⟨J, hJ_mem⟩
  obtain ⟨hKcomm, hKreach, hKge⟩ := (Finset.mem_filter.mp hKmem).2
  have hKmax : IsMaximalClass P K := by
    refine ⟨hKcomm, fun L hL hKL _ _ ↦ ?_⟩
    by_contra! hle
    have hJL : ∃ i ∈ J, ∃ l ∈ L, ReflReach P i l := by
      obtain ⟨i, hi, k₁, hk₁, hik⟩ := hKreach; obtain ⟨_, k₂, hk₂, l, hl, hkl⟩ := hKL
      exact ⟨i, hi, l, hl, (hik.trans hP (hKcomm.2.1 k₁ hk₁ k₂ hk₂).1).trans hP hkl⟩
    have hLmem : L ∈ 𝒜 := Finset.mem_filter.mpr ⟨mem_allSubsetsFinset L, hL, hJL,
      hKge.trans (by rwa [setPerron_eq, setPerron_eq])⟩
    have hsub : (accessibleClosure P L).toFinset ⊂ (accessibleClosure P K).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · obtain ⟨x, hxK⟩ := hKcomm.1
        refine ⟨x, Set.mem_toFinset.mpr (subset_accessibleClosure P K hxK), fun hxL ↦ ?_⟩
        rw [Set.mem_toFinset, mem_accessibleClosure_iff] at hxL
        obtain ⟨l₀, hl₀, hl₀x⟩ := hxL
        have hxl₀ := ((classStrictAccess_iff_forall hP hKcomm hL).mp hKL).2 x hxK l₀ hl₀
        exact hKL.1 (hKcomm.eq_of_mem_of_mem hL hxK (by_contra fun _hx_not ↦
          hKcomm.2.2 x hxK l₀ (fun hl₀K ↦ hKL.1 (hKcomm.eq_of_mem_of_mem hL hl₀K hl₀))
            ⟨hxl₀, hl₀x⟩))
      · intro z hz; rw [Set.mem_toFinset, mem_accessibleClosure_iff] at hz ⊢
        obtain ⟨l, hl, hle_z⟩ := hz; obtain ⟨k, hk⟩ := hKcomm.1
        exact ⟨k, hk, (((classStrictAccess_iff_forall hP hKcomm hL).mp hKL).2 k hk l hl).trans
          hP hle_z⟩
    exact (hKmin L hLmem).not_gt (Finset.card_lt_card hsub)
  exact ⟨K, hKmax, hKreach, fun {_} ↦ (setPerron_eq P K).symm ▸ hKge⟩

/-- Under cemetery access, every principal submatrix of a sub-Markov matrix has Perron root
strictly less than `1`. -/
theorem perronRoot_submatrixClass_lt_one {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hacc : HasCemeteryAccess P) (J : Set S) [Fintype J] :
    perronRoot (submatrixClass P J) < 1 :=
  (perronRoot_submatrixClass_le hP.nonneg J).trans_lt
    (hP.perronRoot_lt_one_of_hasCemeteryAccess hacc)

/-- **Sorted enumeration of maximal classes**: under distinct maximal Perron values on a nonempty
finite state space, there exist `κ > 0` and an enumeration `C : Fin κ → Set S` of all maximal
classes sorted strictly by increasing Perron root. -/
theorem exists_fin_enumeration_maximalClasses [Nonempty S] {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hdist : ∀ ⦃I J : Set S⦄, IsMaximalClass P I → IsMaximalClass P J → I ≠ J →
      ∀ [Fintype I] [Fintype J],
        perronRoot (submatrixClass P I) ≠ perronRoot (submatrixClass P J)) :
    ∃ (κ : ℕ) (C : Fin κ → Set S), 0 < κ ∧
      (∀ α : Fin κ, IsMaximalClass P (C α)) ∧
      (∀ J : Set S, IsMaximalClass P J → ∃ α : Fin κ, C α = J) ∧
      (∀ (α β : Fin κ) [Fintype (C α)] [Fintype (C β)],
        α < β → perronRoot (submatrixClass P (C α)) < perronRoot (submatrixClass P (C β))) := by
  classical
  let M : Finset (Set S) := (allSubsetsFinset S).filter fun J ↦ IsMaximalClass P J
  have hM_ne : M.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty S›; have _ : Fintype (commClass P i₀) := Fintype.ofFinite _
    obtain ⟨K, hK, _, _⟩ :=
      exists_maximal_accessible_perronRoot_ge hP.nonneg (isCommClass_commClass hP.nonneg i₀)
    exact ⟨K, Finset.mem_filter.mpr ⟨mem_allSubsetsFinset K, hK⟩⟩
  have hinj : Set.InjOn (setPerron P) M := fun I hI J hJ hEq ↦ by
    by_contra hne
    have hI' : IsMaximalClass P I := (Finset.mem_filter.mp hI).2
    have hJ' : IsMaximalClass P J := (Finset.mem_filter.mp hJ).2
    have _ : Fintype I := Fintype.ofFinite _; have _ : Fintype J := Fintype.ofFinite _
    rw [setPerron_eq, setPerron_eq] at hEq
    exact hdist hI' hJ' hne hEq
  let V : Finset ℝ := M.image (setPerron P); set κ : ℕ := V.card
  have hκ : 0 < κ := by
    rw [show κ = M.card from Finset.card_image_of_injOn hinj]; exact hM_ne.card_pos
  let e : Fin κ ≃o V := V.orderIsoOfFin rfl
  choose F hFM hFρ using fun α : Fin κ ↦ Finset.mem_image.mp (e α).2
  refine ⟨κ, F, hκ, fun α ↦ (Finset.mem_filter.mp (hFM α)).2, fun J hJ ↦ ?_,
    fun α β _ _ hαβ ↦ ?_⟩
  · have hJmem : J ∈ M := Finset.mem_filter.mpr ⟨mem_allSubsetsFinset J, hJ⟩
    let α : Fin κ := e.symm ⟨setPerron P J, Finset.mem_image_of_mem _ hJmem⟩
    refine ⟨α, hinj (hFM α) hJmem ?_⟩
    rw [hFρ α]; exact congrArg Subtype.val (e.apply_symm_apply _)
  · rw [← setPerron_eq P (F α), ← setPerron_eq P (F β), hFρ α, hFρ β]; exact e.strictMono hαβ

/-- The **threshold filtration** `maximalThreshold P θ`: the largest closed set `I` such that
every reflexive communicating class `K ⊆ I` has Perron root at most `θ`. -/
@[expose] noncomputable def maximalThreshold (P : Matrix S S ℝ) (θ : ℝ) : Set S :=
  ⋃₀ {I : Set S | IsClosedSet P I ∧
    ∀ K : Set S, IsCommClass P K → K ⊆ I → ∀ [Fintype K], perronRoot (submatrixClass P K) ≤ θ}

theorem maximalThreshold_def (P : Matrix S S ℝ) (θ : ℝ) :
    maximalThreshold P θ = ⋃₀ {I : Set S | IsClosedSet P I ∧
      ∀ K : Set S, IsCommClass P K → K ⊆ I →
        ∀ [Fintype K], perronRoot (submatrixClass P K) ≤ θ} := rfl

/-- `PaperLib.Matrix.maximalThreshold P` is monotone in the threshold `θ`. -/
theorem maximalThreshold_mono (P : Matrix S S ℝ) : Monotone (maximalThreshold P) :=
  fun _ _ hθ ↦ Set.sUnion_subset fun _ ⟨hIc, hIρ⟩ ↦
    Set.subset_sUnion_of_mem ⟨hIc, fun K hK hKI _ ↦ (hIρ K hK hKI).trans hθ⟩

/-- Every `maximalThreshold P θ` is closed under `P`. -/
theorem isClosedSet_maximalThreshold (P : Matrix S S ℝ) (θ : ℝ) :
    IsClosedSet P (maximalThreshold P θ) := by
  rw [isClosedSet_iff]; rintro i ⟨I, hI, hiI⟩ j hij
  exact ⟨I, hI, (isClosedSet_iff P I).mp hI.1 i hiI j hij⟩

/-- Characterization of `maximalThreshold P θ` (`lem:Ialpha-char`, part 1). -/
theorem maximalThreshold_eq_not_reaches {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (θ : ℝ) :
    maximalThreshold P θ =
      {i : S | ∀ K : Set S, IsMaximalClass P K →
        (∀ [Fintype K], θ < perronRoot (submatrixClass P K)) → ∀ k ∈ K, ¬ ReflReach P i k} := by
  set J : Set S := {i : S | ∀ K : Set S, IsMaximalClass P K →
    (∀ [Fintype K], θ < perronRoot (submatrixClass P K)) → ∀ k ∈ K, ¬ ReflReach P i k}
  have hJc : IsClosedSet P J := (isClosedSet_iff P J).mpr fun i hi j hij K hK hKgt k hk hjk ↦
    hi K hK hKgt k hk (hij.trans hP hjk)
  have hJρ : ∀ K : Set S, IsCommClass P K → K ⊆ J →
      ∀ [Fintype K], perronRoot (submatrixClass P K) ≤ θ := by
    intro K hK hKJ _; by_contra! hgt
    obtain ⟨M, hM, ⟨x, hxK, m, hmM, hxm⟩, hge⟩ := exists_maximal_accessible_perronRoot_ge hP hK
    exact (isClosedSet_iff P J).mp hJc x (hKJ hxK) m hxm M hM
      (fun {_} ↦ hgt.trans_le hge) m hmM (ReflReach.refl P m)
  refine Set.Subset.antisymm ?_ (Set.subset_sUnion_of_mem ⟨hJc, hJρ⟩)
  rintro i ⟨I, ⟨hIc, hIρ⟩, hiI⟩ K hK hKgt k hk hik
  have hkI : k ∈ I := (isClosedSet_iff P I).mp hIc i hiI k hik
  have hKI : K ⊆ I := fun z hz ↦ (isClosedSet_iff P I).mp hIc k hkI z (hK.1.2.1 k hk z hz).1
  classical have _ : Fintype K := Fintype.ofFinite K; exact (hIρ K hK.1 hKI).not_gt hKgt

/-- For a sub-Markov matrix `P`, `maximalThreshold P 0 = ∅`. -/
theorem maximalThreshold_zero_eq_empty {P : Matrix S S ℝ} (hP : IsSubMarkov P) :
    maximalThreshold P 0 = ∅ := by
  classical
  rw [maximalThreshold_eq_not_reaches hP.nonneg]; ext i
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  have _ : Fintype (commClass P i) := Fintype.ofFinite _
  obtain ⟨K, hK, ⟨x, hx, k, hk, hik⟩, _⟩ :=
    exists_maximal_accessible_perronRoot_ge hP.nonneg (isCommClass_commClass hP.nonneg i)
  exact ⟨K, hK, fun {_} ↦ hK.perronRoot_pos hP, k, hk,
    ((mem_commClass_iff P i x).mp hx).1.trans hP.nonneg hik⟩

/-- Under cemetery access, `maximalThreshold P 1 = Set.univ`. -/
theorem maximalThreshold_one_eq_univ {P : Matrix S S ℝ} (hP : IsSubMarkov P)
    (hacc : HasCemeteryAccess P) : maximalThreshold P 1 = Set.univ := by
  classical
  rw [maximalThreshold_eq_not_reaches hP.nonneg]; ext i
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro K _ hKgt _ _ _; have _ : Fintype K := Fintype.ofFinite K
  exact absurd (perronRoot_submatrixClass_lt_one hP hacc K) (not_lt.mpr hKgt.le)

/-- Consecutive stratum characterization (`lem:Ialpha-char`, part 2) for a sorted enumeration `C`:
`I_α \ I_β = {i ∈ I_α | ∃ k ∈ C α, ReflReach P i k}` whenever `β.1 + 1 = α.1`. -/
theorem maximalThreshold_sdiff_eq {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {κ : ℕ} {C : Fin κ → Set S} (hCmax : ∀ α : Fin κ, IsMaximalClass P (C α))
    (hCsurj : ∀ J : Set S, IsMaximalClass P J → ∃ α : Fin κ, C α = J)
    (hCmono : ∀ (α β : Fin κ) [Fintype (C α)] [Fintype (C β)],
      α < β → perronRoot (submatrixClass P (C α)) < perronRoot (submatrixClass P (C β)))
    {α β : Fin κ} (hsucc : β.1 + 1 = α.1) [Fintype (C α)] [Fintype (C β)] :
    maximalThreshold P (perronRoot (submatrixClass P (C α))) \
        maximalThreshold P (perronRoot (submatrixClass P (C β))) =
      {i ∈ maximalThreshold P (perronRoot (submatrixClass P (C α))) |
        ∃ k ∈ C α, ReflReach P i k} := by
  classical
  have hβα : β < α := Fin.mk_lt_mk.mpr (by omega)
  have hβα_set : setPerron P (C β) < setPerron P (C α) := by
    rw [setPerron_eq, setPerron_eq]; exact hCmono β α hβα
  ext i; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hi2, hi1⟩; refine ⟨hi2, ?_⟩
    rw [maximalThreshold_eq_not_reaches hP, Set.mem_ofPred_eq] at hi1 hi2
    push Not at hi1; obtain ⟨K, hK, hKgt, k, hk, hik⟩ := hi1
    obtain ⟨γ, rfl⟩ := hCsurj K hK
    have hKgt' : setPerron P (C β) < setPerron P (C γ) := by
      have _ : Fintype (C γ) := Fintype.ofFinite _
      rw [setPerron_eq, setPerron_eq]; exact hKgt
    have hβγ : β < γ := by
      by_contra! hγβ; rcases eq_or_lt_of_le hγβ with rfl | hlt
      · exact lt_irrefl _ hKgt'
      · have hle : setPerron P (C γ) < setPerron P (C β) := by
          have _ : Fintype (C γ) := Fintype.ofFinite _
          rw [setPerron_eq, setPerron_eq]; exact hCmono γ β hlt
        exact hle.not_gt hKgt'
    have hγα : γ ≤ α := by
      by_contra! hαγ
      have _ : Fintype (C γ) := Fintype.ofFinite _
      exact hi2 (C γ) (hCmax γ) (fun {_} ↦ by
        rw [← setPerron_eq, ← setPerron_eq, setPerron_eq, setPerron_eq]; exact hCmono α γ hαγ)
        k hk hik
    have hEq : γ = α := Fin.ext (le_antisymm hγα (hsucc ▸ Nat.succ_le_of_lt hβγ))
    subst hEq; exact ⟨k, hk, hik⟩
  · rintro ⟨hi2, k, hk, hik⟩; refine ⟨hi2, ?_⟩
    rw [maximalThreshold_eq_not_reaches hP, Set.mem_ofPred_eq]
    exact fun hm ↦ hm (C α) (hCmax α) (fun {_} ↦ by
      rw [← setPerron_eq, ← setPerron_eq]; exact hβα_set) k hk hik

end BridgesAndStructure

/-! ### 6. Concrete `Fin 2` Witnesses and Zero-Row Sharpness -/

section Witnesses

/-- Concrete `Fin 2` upper-triangular sub-Markov matrix `[[1/2, 1/4], [0, 1/3]]`. -/
@[expose] noncomputable def finTwoUpperTriSubMarkov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 3]]

private lemma finTwo_pow_one_zero_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h10 : A 1 0 = 0)
    (k : ℕ) : (A ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, h10, ih]; ring

private lemma perronRoot_singleton_eq {A : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2}
    (hxx : 0 < A x x) [Fintype ({x} : Set (Fin 2))] :
    perronRoot (submatrixClass A {x}) = A x x := by
  have hirr : (submatrixClass A {x}).IsIrreducible := by
    have hnn : ∀ a b : ({x} : Set (Fin 2)), 0 ≤ submatrixClass A {x} a b := fun a b ↦ by
      rw [submatrixClass_apply, a.2, b.2]; exact hxx.le
    rw [isIrreducible_iff_forall_hasAccess hnn]
    exact fun a b ↦ ⟨1, le_rfl, by rw [pow_one, submatrixClass_apply, a.2, b.2]; exact hxx⟩
  refine perronRoot_eq_of_isIrreducible_mulVec hirr hxx.le (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one) ?_
  ext a
  have huniv : (Finset.univ : Finset ({x} : Set (Fin 2))) = {⟨x, rfl⟩} := by
    ext b; simp [Subtype.ext_iff]
  simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Set.mem_singleton_iff.mp a.2]

private lemma isCommClass_singleton_of_no_return (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hno : ¬ ReflReach A 1 0) (x : Fin 2) : IsCommClass A ({x} : Set (Fin 2)) := by
  refine ⟨⟨x, rfl⟩, fun a ha b hb ↦ ?_, fun a ha k hk hcomm ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]; exact ReflCommunicates.refl A x
  · rw [Set.mem_singleton_iff] at ha; rw [ha] at hcomm
    fin_cases x <;> fin_cases k
    · exact hk rfl
    · exact hno hcomm.2
    · exact hno hcomm.1
    · exact hk rfl

private lemma isClosedSet_singleton_one_of_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h10 : A 1 0 = 0) : IsClosedSet A ({1} : Set (Fin 2)) :=
  (isClosedSet_iff_eq_zero hA _).mpr fun i hi j hj ↦ by
    rw [Set.mem_singleton_iff] at hi; subst hi
    fin_cases j <;> [exact h10; exact absurd rfl hj]

private lemma isProbDist_finTwo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbDist ![a, b] :=
  isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> assumption, by simpa [Fin.sum_univ_two]⟩

/-- Complete witness for `finTwoUpperTriSubMarkov` (`![![1/2, 1/4], ![0, 1/3]]`). -/
theorem finTwoUpperTriSubMarkov_properties :
    IsSubMarkov finTwoUpperTriSubMarkov ∧ HasCemeteryAccess finTwoUpperTriSubMarkov ∧
      perronRoot finTwoUpperTriSubMarkov < 1 ∧
      IsMaximalClass finTwoUpperTriSubMarkov ({0} : Set (Fin 2)) ∧
      IsMaximalClass finTwoUpperTriSubMarkov ({1} : Set (Fin 2)) ∧
      (∀ [Fintype ({0} : Set (Fin 2))] [Fintype ({1} : Set (Fin 2))],
        perronRoot (submatrixClass finTwoUpperTriSubMarkov {1}) = 1 / 3 ∧
        perronRoot (submatrixClass finTwoUpperTriSubMarkov {0}) = 1 / 2) ∧
      maximalThreshold finTwoUpperTriSubMarkov 0 = ∅ ∧
      maximalThreshold finTwoUpperTriSubMarkov (1 / 3) = ({1} : Set (Fin 2)) ∧
      maximalThreshold finTwoUpperTriSubMarkov (1 / 2) = Set.univ ∧
      IsQuasiStationary finTwoUpperTriSubMarkov ![0, 1] ∧
      IsQuasiStationary finTwoUpperTriSubMarkov ![(2 / 5 : ℝ), 3 / 5] ∧
      ¬ IsQuasiStationary finTwoUpperTriSubMarkov ![1, 0] ∧
      (resurrectedMatrix finTwoUpperTriSubMarkov ![(1 / 2 : ℝ), 1 / 2]).IsUnichain := by
  set P := finTwoUpperTriSubMarkov
  have hP : IsSubMarkov P := (isSubMarkov_iff P).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, finTwoUpperTriSubMarkov],
     fun i ↦ by fin_cases i <;> norm_num [P, finTwoUpperTriSubMarkov, Fin.sum_univ_two]⟩
  have hacc : HasCemeteryAccess P := (hasCemeteryAccess_iff_exists_killingProb_pos
    hP.isRowSubstochastic).mpr fun i ↦ ⟨i, ⟨0, by simp⟩, by
      fin_cases i <;> norm_num [P, finTwoUpperTriSubMarkov, killingProb_apply, Fin.sum_univ_two]⟩
  have hno10 : ¬ ReflReach P 1 0 := fun ⟨k, hk⟩ ↦ by
    linarith [finTwo_pow_one_zero_eq_zero (A := P) (by simp [P, finTwoUpperTriSubMarkov]) k]
  have hC0 := isCommClass_singleton_of_no_return P hno10 0
  have hC1 := isCommClass_singleton_of_no_return P hno10 1
  have hρ0 : ∀ [Fintype ({0} : Set (Fin 2))], perronRoot (submatrixClass P {0}) = 1 / 2 := fun {_} ↦
    (perronRoot_singleton_eq (A := P) (x := 0) (by norm_num [P, finTwoUpperTriSubMarkov])).trans
      (by norm_num [P, finTwoUpperTriSubMarkov])
  have hρ1 : ∀ [Fintype ({1} : Set (Fin 2))], perronRoot (submatrixClass P {1}) = 1 / 3 := fun {_} ↦
    (perronRoot_singleton_eq (A := P) (x := 1) (by norm_num [P, finTwoUpperTriSubMarkov])).trans
      (by norm_num [P, finTwoUpperTriSubMarkov])
  have hM1 : IsMaximalClass P ({1} : Set (Fin 2)) :=
    (isClosedSet_singleton_one_of_zero hP.nonneg
      (by simp [P, finTwoUpperTriSubMarkov])).isMaximalClass hC1
  have hM0 : IsMaximalClass P ({0} : Set (Fin 2)) := by
    refine ⟨hC0, fun K hK ⟨hne, i, hi, k, hk, _⟩ _ _ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hi; subst hi
    have hk_eq : k = 1 := by
      fin_cases k <;> [exact absurd (hC0.eq_of_mem_of_mem hK rfl hk) hne; rfl]
    subst hk_eq; have hKeq : K = {1} := hK.eq_of_mem_of_mem hC1 hk rfl
    subst hKeq; rw [hρ0, hρ1]; norm_num
  have hI1 : maximalThreshold P (1 / 3) = ({1} : Set (Fin 2)) := by
    rw [maximalThreshold_eq_not_reaches hP.nonneg]; ext i
    fin_cases i <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    · exact ⟨fun h ↦ absurd (reflReach_of_pos (P := P) (i := 0) (j := 0)
        (by norm_num [P, finTwoUpperTriSubMarkov]))
        (h {0} hM0 (fun {_} ↦ by rw [hρ0]; norm_num) 0 rfl), fun h ↦ by simp at h⟩
    · refine ⟨fun _ ↦ rfl, fun _ K hK hKgt k hk h1k ↦ ?_⟩
      have hk1 : k = 1 := by fin_cases k <;> [exact absurd h1k hno10; rfl]
      subst hk1; have hKeq : K = {1} := hK.1.eq_of_mem_of_mem hC1 hk rfl
      subst hKeq; linarith [show (1 / 3 : ℝ) < perronRoot (submatrixClass P {1}) from hKgt,
        show perronRoot (submatrixClass P {1}) = 1 / 3 from hρ1]
  have hI2 : maximalThreshold P (1 / 2) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun i _ ↦ ?_
    rw [maximalThreshold_eq_not_reaches hP.nonneg]; intro K hK hKgt _ _ _
    obtain ⟨x, hx⟩ := hK.1.1; fin_cases x
    · have hKeq : K = {0} := hK.1.eq_of_mem_of_mem hC0 hx rfl; subst hKeq
      linarith [show (1 / 2 : ℝ) < perronRoot (submatrixClass P {0}) from hKgt,
        show perronRoot (submatrixClass P {0}) = 1 / 2 from hρ0]
    · have hKeq : K = {1} := hK.1.eq_of_mem_of_mem hC1 hx rfl; subst hKeq
      linarith [show (1 / 2 : ℝ) < perronRoot (submatrixClass P {1}) from hKgt,
        show perronRoot (submatrixClass P {1}) = 1 / 3 from hρ1]
  have hQSD1 : IsQuasiStationary P ![0, 1] :=
    (isQuasiStationary_iff_vecMul_eq_smul P _).mpr ⟨isProbDist_finTwo le_rfl zero_le_one
      (by norm_num), 1 / 3, by ext j; fin_cases j <;> norm_num [P, finTwoUpperTriSubMarkov,
        vecMul, dotProduct, Fin.sum_univ_two]⟩
  have hQSD2 : IsQuasiStationary P ![(2 / 5 : ℝ), 3 / 5] :=
    (isQuasiStationary_iff_vecMul_eq_smul P _).mpr ⟨isProbDist_finTwo (by norm_num) (by norm_num)
      (by norm_num), 1 / 2, by ext j; fin_cases j <;> norm_num [P, finTwoUpperTriSubMarkov,
        vecMul, dotProduct, Fin.sum_univ_two]⟩
  have hnotQSD : ¬ IsQuasiStationary P ![1, 0] := by
    rw [isQuasiStationary_iff_vecMul_eq_smul]; rintro ⟨_, ρ, hρ⟩
    have h0 := congrFun hρ 0; have h1 := congrFun hρ 1
    simp only [vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul] at h0 h1
    norm_num [P, finTwoUpperTriSubMarkov] at h0 h1
  exact ⟨hP, hacc, hP.perronRoot_lt_one_of_hasCemeteryAccess hacc, hM0, hM1, ⟨hρ1, hρ0⟩,
    maximalThreshold_zero_eq_empty hP, hI1, hI2, hQSD1, hQSD2, hnotQSD,
    isUnichain_resurrectedMatrix hP hacc
      (isProbDist_finTwo (by norm_num) (by norm_num) (by norm_num))⟩

/-- Zero-row sharpness matrix `[[1/2, 1/4], [0, 0]]`: row-substochastic with cemetery access, yet
not sub-Markov because row `1` sums to `0`. -/
@[expose] noncomputable def finTwoZeroRowSharpness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 0]]

/-- Sharpness witness for `PaperLib.Matrix.IsMaximalClass.perronRoot_pos`. -/
theorem finTwoZeroRowSharpness_properties :
    finTwoZeroRowSharpness.IsRowSubstochastic ∧ HasCemeteryAccess finTwoZeroRowSharpness ∧
      ¬ IsSubMarkov finTwoZeroRowSharpness ∧
      IsMaximalClass finTwoZeroRowSharpness ({1} : Set (Fin 2)) ∧
      ∀ [Fintype ({1} : Set (Fin 2))],
        perronRoot (submatrixClass finTwoZeroRowSharpness {1}) = 0 := by
  set P := finTwoZeroRowSharpness
  have hP : P.IsRowSubstochastic := isRowSubstochastic_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P, finTwoZeroRowSharpness],
     fun i ↦ by fin_cases i <;> norm_num [P, finTwoZeroRowSharpness, Fin.sum_univ_two]⟩
  have hacc : HasCemeteryAccess P :=
    (hasCemeteryAccess_iff_exists_killingProb_pos hP).mpr fun i ↦ ⟨i, ⟨0, by simp⟩, by
      fin_cases i <;> norm_num [P, finTwoZeroRowSharpness, killingProb_apply, Fin.sum_univ_two]⟩
  have hnot : ¬ IsSubMarkov P := fun h ↦ by
    have h1 := h.rowSum_pos 1; norm_num [P, finTwoZeroRowSharpness, Fin.sum_univ_two] at h1
  have hno10 : ¬ ReflReach P 1 0 := fun ⟨k, hk⟩ ↦ by
    linarith [finTwo_pow_one_zero_eq_zero (A := P) (by simp [P, finTwoZeroRowSharpness]) k]
  refine ⟨hP, hacc, hnot, (isClosedSet_singleton_one_of_zero hP.nonneg
    (by simp [P, finTwoZeroRowSharpness])).isMaximalClass
    (isCommClass_singleton_of_no_return P hno10 1), fun {_} ↦ ?_⟩
  have h0 : submatrixClass P ({1} : Set (Fin 2)) = 0 := by
    ext a b; rw [submatrixClass_apply, a.2, b.2]; simp [P, finTwoZeroRowSharpness]
  let _ : NormedRing (Matrix ({1} : Set (Fin 2)) ({1} : Set (Fin 2)) ℂ) :=
    Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, h0,
    show (0 : Matrix ({1} : Set (Fin 2)) ({1} : Set (Fin 2)) ℝ).map Complex.ofReal = 0 from by
      ext _a _b; simp, gelfandRadius_zero]

end Witnesses
end PaperLib.Matrix
