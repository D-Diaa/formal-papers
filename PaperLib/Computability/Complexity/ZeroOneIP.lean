module

public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Zero-One Integer Programming Feasibility and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical $0$-$1$ Integer Programming feasibility decision problem
(`Computability.ZeroOneIPInstance`, `Computability.zeroOneIPLanguage`), establishes its exact
bridge to real binary vectors (`PaperLib.UnitCommitment.IsBinaryVec`) and matrix-vector equality
over `ℝ`, constructs a prefix-free unary-token encoding (`Computability.encodeZeroOneIP`) via
signed-pair decompositions `z = (z.toNat : ℤ) - ((-z).toNat : ℤ)`, proves $\mathrm{NP}$ membership
(`Computability.zeroOneIPLanguage_inNP`), constructs Karp's polynomial-time reduction
`Computability.threeSATToZeroOneIP` from canonical 3-SAT, and proves unconditional
$\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the $\mathrm{P} = \mathrm{NP}$ collapse
criterion under standard Lean axioms.

## Main declarations

- **Carrier, real bridge, & witnesses**: `ZeroOneIPInstance`, `ZeroOneIPInstance.IsFeasible`,
  `ZeroOneIPInstance.HasSol`, `zeroOneIPLanguage`, `ZeroOneIPInstance.hasSol_iff_binaryVec`,
  `yesWitnessZeroOneIP`, `noWitnessZeroOneIP`, `yesWitnessZeroOneIP_mem`,
  `noWitnessZeroOneIP_not_mem`, `exists_mem_and_not_mem_zeroOneIPLanguage`.
- **Unary encoding, extractors, & $\mathrm{NP}$**: `zeroOneIPTokens`, `encodeZeroOneIP`,
  `encodeZeroOneIP_injective`, `numVars_le_length_encodeZeroOneIP`,
  `numRows_le_length_encodeZeroOneIP`, `one_add_numRows_mul_numVars_le_length_encodeZeroOneIP`,
  `matrixPos`/`matrixNeg`/`rhsPos`/`rhsNeg` and their `ComputableInPolyTime` extractors, and
  `zeroOneIPLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `threeSATToZeroOneIP`,
  `threeSATToZeroOneIP_mem_iff`, `computableInPolyTime_threeSATToZeroOneIP`,
  `polyTimeManyOneReducible_threeSAT_zeroOneIP`, `zeroOneIPLanguage_isNPHard`,
  `zeroOneIPLanguage_isNPComplete`, `inP_zeroOneIPLanguage_iff_eq`,
  `threeSATToZeroOneIP_satWitness_mem`, `threeSATToZeroOneIP_unsatWitness_not_mem`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Carrier, Semantics, Real Bridge, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the $0$-$1$ Integer Programming feasibility problem $A x = b$,
$x \in \{0, 1\}^n$ with integer matrix `matrix : Fin numRows → Fin numVars → ℤ` and integer
right-hand side `rhs : Fin numRows → ℤ`. -/
structure ZeroOneIPInstance where
  /-- The number of binary decision variables. -/
  numVars : ℕ
  /-- The number of linear equality constraints. -/
  numRows : ℕ
  /-- The integer constraint matrix. -/
  matrix : Fin numRows → Fin numVars → ℤ
  /-- The integer right-hand side vector. -/
  rhs : Fin numRows → ℤ
  deriving DecidableEq

/-- Extensionality for `ZeroOneIPInstance`. -/
@[ext] theorem ZeroOneIPInstance.ext {I₁ I₂ : ZeroOneIPInstance}
    (hn : I₁.numVars = I₂.numVars) (hm : I₁.numRows = I₂.numRows)
    (hA : HEq I₁.matrix I₂.matrix) (hb : HEq I₁.rhs I₂.rhs) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hm hA hb; subst hn; subst hm; cases hA; cases hb; rfl

namespace ZeroOneIPInstance

/-- Feasibility of a Boolean assignment `x : Fin I.numVars → Bool` for `I : ZeroOneIPInstance`. -/
def IsFeasible (I : ZeroOneIPInstance) (x : Fin I.numVars → Bool) : Prop :=
  ∀ i : Fin I.numRows, (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i

lemma isFeasible_def (I : ZeroOneIPInstance) (x : Fin I.numVars → Bool) : I.IsFeasible x =
    (∀ i : Fin I.numRows, (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i) :=
  rfl

@[simp, grind =] lemma isFeasible_iff {I : ZeroOneIPInstance} {x : Fin I.numVars → Bool} :
    I.IsFeasible x ↔
      ∀ i : Fin I.numRows,
        (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i := Iff.rfl

/-- Decidability of `ZeroOneIPInstance.IsFeasible`. -/
instance instDecidableIsFeasible (I : ZeroOneIPInstance) (x : Fin I.numVars → Bool) :
    Decidable (I.IsFeasible x) :=
  inferInstanceAs (Decidable (∀ i : Fin I.numRows,
    (∑ j : Fin I.numVars, I.matrix i j * if x j then 1 else 0) = I.rhs i))

/-- Existence of a feasible $0$-$1$ solution for `I : ZeroOneIPInstance`. -/
def HasSol (I : ZeroOneIPInstance) : Prop := ∃ x : Fin I.numVars → Bool, I.IsFeasible x

lemma hasSol_def (I : ZeroOneIPInstance) :
    I.HasSol = (∃ x : Fin I.numVars → Bool, I.IsFeasible x) := rfl

@[simp, grind =] lemma hasSol_iff {I : ZeroOneIPInstance} :
    I.HasSol ↔ ∃ x : Fin I.numVars → Bool, I.IsFeasible x := Iff.rfl

/-- Decidability of `ZeroOneIPInstance.HasSol`. -/
instance instDecidableHasSol (I : ZeroOneIPInstance) : Decidable I.HasSol :=
  inferInstanceAs (Decidable (∃ x : Fin I.numVars → Bool, I.IsFeasible x))

/-- Real-vector bridge: `I : ZeroOneIPInstance` has a feasible Boolean assignment if and only if
there exists a real binary vector `x : Fin I.numVars → ℝ` (`PaperLib.UnitCommitment.IsBinaryVec x`)
solving `((Matrix.of I.matrix).map Int.cast).mulVec x = (fun i ↦ (I.rhs i : ℝ))`. -/
theorem hasSol_iff_binaryVec (I : ZeroOneIPInstance) :
    I.HasSol ↔
      ∃ x : Fin I.numVars → ℝ, PaperLib.UnitCommitment.IsBinaryVec x ∧
        ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)).mulVec x = fun i ↦ (I.rhs i : ℝ) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ if x j then 1 else 0,
      (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun j ↦ by cases x j <;> simp, ?_⟩
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
    simpa only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one,
      Int.cast_zero] using congrArg (Int.cast : ℤ → ℝ) (hx i)
  · rintro ⟨x, hxBin, hxEq⟩
    refine ⟨fun j ↦ decide (x j = 1), fun i ↦ ?_⟩
    have hx_eq (j : Fin I.numVars) :
        ((if decide (x j = 1) then (1 : ℤ) else 0 : ℤ) : ℝ) = x j := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hxBin j with h0 | h1 <;> simp [*]
    have hi := congrFun hxEq i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] at hi
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_sum, Int.cast_mul, hx_eq]; exact hi

end ZeroOneIPInstance

/-- The canonical $0$-$1$ Integer Programming feasibility decision language. -/
def zeroOneIPLanguage : Set ZeroOneIPInstance := {I | I.HasSol}

lemma zeroOneIPLanguage_def : zeroOneIPLanguage = {I : ZeroOneIPInstance | I.HasSol} := rfl

@[simp, grind =] lemma mem_zeroOneIPLanguage_iff {I : ZeroOneIPInstance} :
    I ∈ zeroOneIPLanguage ↔ I.HasSol := Iff.rfl

/-- Concrete feasible $0$-$1$ IP witness: $x_0 + x_1 = 1$ in two binary variables. -/
def yesWitnessZeroOneIP : ZeroOneIPInstance := ⟨2, 1, fun _ _ ↦ 1, fun _ ↦ 1⟩

/-- Concrete infeasible $0$-$1$ IP witness: $x_0 = 2$ in one binary variable. -/
def noWitnessZeroOneIP : ZeroOneIPInstance := ⟨1, 1, fun _ _ ↦ 1, fun _ ↦ 2⟩

/-- `yesWitnessZeroOneIP` belongs to `zeroOneIPLanguage`. -/
theorem yesWitnessZeroOneIP_mem : yesWitnessZeroOneIP ∈ zeroOneIPLanguage :=
  ⟨fun j ↦ decide (j.1 = 0), fun i ↦ by fin_cases i; decide⟩

/-- `noWitnessZeroOneIP` does not belong to `zeroOneIPLanguage`. -/
theorem noWitnessZeroOneIP_not_mem : noWitnessZeroOneIP ∉ zeroOneIPLanguage := by
  rintro ⟨x, hx⟩; dsimp only [ZeroOneIPInstance.IsFeasible, noWitnessZeroOneIP] at hx
  have h := hx 0
  rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ absurd (Fin.ext (by omega) : j = 0) hj)
    (fun hmem ↦ absurd (Finset.mem_univ (0 : Fin 1)) hmem)] at h
  split_ifs at h <;> simp at h

/-- Non-vacuity: `zeroOneIPLanguage` contains both feasible and infeasible instances. -/
theorem exists_mem_and_not_mem_zeroOneIPLanguage :
    ∃ I₁ I₂ : ZeroOneIPInstance, I₁ ∈ zeroOneIPLanguage ∧ I₂ ∉ zeroOneIPLanguage :=
  ⟨yesWitnessZeroOneIP, noWitnessZeroOneIP, yesWitnessZeroOneIP_mem, noWitnessZeroOneIP_not_mem⟩

/-! ### Section 2: Prefix-Free Unary-Token Encoding, Extractors, and $\mathrm{NP}$ Membership -/

/-- Token stream encoding `I : ZeroOneIPInstance` as `[numVars, numRows]` followed by signed-pair
tokens `(z.toNat, (-z).toNat)` for row-major matrix entries and the right-hand side vector. -/
def zeroOneIPTokens (I : ZeroOneIPInstance) : List ℕ :=
  [I.numVars, I.numRows] ++
    ((List.finRange I.numRows).flatMap fun i ↦
      (List.finRange I.numVars).flatMap fun j ↦
        [(I.matrix i j).toNat, (-(I.matrix i j)).toNat]) ++
    ((List.finRange I.numRows).flatMap fun i ↦ [(I.rhs i).toNat, (-(I.rhs i)).toNat])

lemma zeroOneIPTokens_def (I : ZeroOneIPInstance) :
    zeroOneIPTokens I = [I.numVars, I.numRows] ++
      ((List.finRange I.numRows).flatMap fun i ↦
        (List.finRange I.numVars).flatMap fun j ↦
          [(I.matrix i j).toNat, (-(I.matrix i j)).toNat]) ++
      ((List.finRange I.numRows).flatMap fun i ↦ [(I.rhs i).toNat, (-(I.rhs i)).toNat]) := rfl

/-- Canonical prefix-free unary bit-string encoding of `I : ZeroOneIPInstance`. -/
def encodeZeroOneIP (I : ZeroOneIPInstance) : List Bool :=
  (zeroOneIPTokens I).flatMap encodeUnaryNat

lemma encodeZeroOneIP_def (I : ZeroOneIPInstance) :
    encodeZeroOneIP I = (zeroOneIPTokens I).flatMap encodeUnaryNat := rfl

private lemma matrixTokens_length (I : ZeroOneIPInstance) :
    ((List.finRange I.numRows).flatMap fun i ↦
      (List.finRange I.numVars).flatMap fun j ↦
        [(I.matrix i j).toNat, (-(I.matrix i j)).toNat]).length = 2 * I.numRows * I.numVars := by
  rw [PaperLib.Computability.length_flatMap_const (m := 2 * I.numVars) (fun i ↦ by
    rw [PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl),
      List.length_finRange, mul_comm]),
    List.length_finRange]; ring

private lemma getD_zeroOneIPTokens_mat (I : ZeroOneIPInstance) {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numVars) (off : ℕ) (hoff : off < 2) :
    (zeroOneIPTokens I).getD (2 + 2 * (i * I.numVars + j) + off) 0 =
      (if off = 0 then (I.matrix ⟨i, hi⟩ ⟨j, hj⟩).toNat
       else (-(I.matrix ⟨i, hi⟩ ⟨j, hj⟩)).toNat) := by
  let mat := (List.finRange I.numRows).flatMap fun r ↦
    (List.finRange I.numVars).flatMap fun c ↦ [(I.matrix r c).toNat, (-(I.matrix r c)).toNat]
  have hlt : 2 * (i * I.numVars + j) + off < mat.length := by rw [matrixTokens_length]; nlinarith
  have hrowLen : ∀ r : Fin I.numRows, ((List.finRange I.numVars).flatMap fun c ↦
      [(I.matrix r c).toNat, (-(I.matrix r c)).toNat]).length = 2 * I.numVars := fun _ ↦ by
    rw [PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl),
      List.length_finRange, mul_comm]
  have hpre : ([I.numVars, I.numRows] : List ℕ).length = 2 := rfl
  rw [zeroOneIPTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hpre]; omega), hpre,
    show 2 + 2 * (i * I.numVars + j) + off - 2 = 2 * (i * I.numVars + j) + off by omega,
    List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
    show 2 * (i * I.numVars + j) + off = i * (2 * I.numVars) + (2 * j + off) by ring,
    PaperLib.Computability.getD_flatMap_const hrowLen _ 0 (by simpa using hi) (by omega)]
  simp only [List.getElem_finRange, Fin.cast_mk]
  rw [show 2 * j + off = j * 2 + off by ring,
    PaperLib.Computability.getD_flatMap_const (m := 2) (fun _ ↦ rfl) _ 0 (by simpa using hj) hoff]
  rcases off with _ | _ | _ <;> simp at hoff ⊢

private lemma getD_zeroOneIPTokens_rhs (I : ZeroOneIPInstance) {i : ℕ}
    (hi : i < I.numRows) (off : ℕ) (hoff : off < 2) :
    (zeroOneIPTokens I).getD (2 + 2 * I.numRows * I.numVars + 2 * i + off) 0 =
      (if off = 0 then (I.rhs ⟨i, hi⟩).toNat else (-(I.rhs ⟨i, hi⟩)).toNat) := by
  let mat := (List.finRange I.numRows).flatMap fun r ↦
    (List.finRange I.numVars).flatMap fun c ↦ [(I.matrix r c).toNat, (-(I.matrix r c)).toNat]
  let rhsT := (List.finRange I.numRows).flatMap fun r ↦ [(I.rhs r).toNat, (-(I.rhs r)).toNat]
  have hmatLen : mat.length = 2 * I.numRows * I.numVars := matrixTokens_length I
  have hpre : ([I.numVars, I.numRows] : List ℕ).length = 2 := rfl
  rw [zeroOneIPTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hpre]; omega), hpre,
    show 2 + 2 * I.numRows * I.numVars + 2 * i + off - 2 =
      2 * I.numRows * I.numVars + (2 * i + off) by omega,
    List.getElem?_append_right (by change mat.length ≤ _; rw [hmatLen]; omega)]
  change rhsT.getD (2 * I.numRows * I.numVars + (2 * i + off) - mat.length) 0 = _
  rw [hmatLen, show 2 * I.numRows * I.numVars + (2 * i + off) - 2 * I.numRows * I.numVars =
      i * 2 + off by omega,
    PaperLib.Computability.getD_flatMap_const (m := 2) (fun _ ↦ rfl) _ 0 (by simpa using hi) hoff]
  rcases off with _ | _ | _ <;> simp at hoff ⊢

/-- `encodeZeroOneIP` is injective on `ZeroOneIPInstance`. -/
theorem encodeZeroOneIP_injective : Function.Injective encodeZeroOneIP := by
  intro I₁ I₂ heq
  have hn : I₁.numVars = I₂.numVars := by
    have h := congrArg (fun s ↦ nthUnaryToken s 0) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat] at h; exact h
  have hm : I₁.numRows = I₂.numRows := by
    have h := congrArg (fun s ↦ nthUnaryToken s 1) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat] at h; exact h
  obtain ⟨n₁, m₁, A₁, b₁⟩ := I₁; obtain ⟨n₂, m₂, A₂, b₂⟩ := I₂
  dsimp only at hn hm; subst hn; subst hm
  refine ZeroOneIPInstance.ext rfl rfl (heq_of_eq (funext fun i ↦ funext fun j ↦ ?_))
    (heq_of_eq (funext fun i ↦ ?_))
  · have h0 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * (i.1 * n₁ + j.1) + 0)) heq
    have h1 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * (i.1 * n₁ + j.1) + 1)) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₁, b₁⟩ i.2 j.2 0 (by omega),
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₂, b₂⟩ i.2 j.2 0 (by omega)] at h0
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₁, b₁⟩ i.2 j.2 1 (by omega),
      getD_zeroOneIPTokens_mat ⟨n₁, m₁, A₂, b₂⟩ i.2 j.2 1 (by omega)] at h1
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)] at h0; rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h1
    change (A₁ i j).toNat = (A₂ i j).toNat at h0
    change (-A₁ i j).toNat = (-A₂ i j).toNat at h1; change A₁ i j = A₂ i j; omega
  · have h0 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * m₁ * n₁ + 2 * i.1 + 0)) heq
    have h1 := congrArg (fun s ↦ nthUnaryToken s (2 + 2 * m₁ * n₁ + 2 * i.1 + 1)) heq
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₁, b₁⟩ i.2 0 (by omega),
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₂, b₂⟩ i.2 0 (by omega)] at h0
    rw [encodeZeroOneIP_def, encodeZeroOneIP_def, nthUnaryToken_flatMap_encodeUnaryNat,
      nthUnaryToken_flatMap_encodeUnaryNat,
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₁, b₁⟩ i.2 1 (by omega),
      getD_zeroOneIPTokens_rhs ⟨n₁, m₁, A₂, b₂⟩ i.2 1 (by omega)] at h1
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)] at h0; rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h1
    change (b₁ i).toNat = (b₂ i).toNat at h0
    change (-b₁ i).toNat = (-b₂ i).toNat at h1; change b₁ i = b₂ i; omega

private lemma length_le_length_flatMap_encodeUnaryNat (ts : List ℕ) :
    ts.length ≤ (ts.flatMap encodeUnaryNat).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons]; omega

/-- The bit-length of `encodeZeroOneIP I` bounds `I.numVars`. -/
theorem numVars_le_length_encodeZeroOneIP (I : ZeroOneIPInstance) :
    I.numVars ≤ (encodeZeroOneIP I).length := by
  rw [encodeZeroOneIP_def, zeroOneIPTokens_def]
  simp only [List.cons_append, List.flatMap_cons, List.length_append, length_encodeUnaryNat]; omega

/-- The bit-length of `encodeZeroOneIP I` bounds `I.numRows`. -/
theorem numRows_le_length_encodeZeroOneIP (I : ZeroOneIPInstance) :
    I.numRows ≤ (encodeZeroOneIP I).length := by
  rw [encodeZeroOneIP_def, zeroOneIPTokens_def]
  simp only [List.cons_append, List.flatMap_cons, List.length_append, length_encodeUnaryNat]; omega

/-- The bit-length of `encodeZeroOneIP I` is at least `1 + I.numRows * I.numVars`. -/
theorem one_add_numRows_mul_numVars_le_length_encodeZeroOneIP (I : ZeroOneIPInstance) :
    1 + I.numRows * I.numVars ≤ (encodeZeroOneIP I).length := by
  have hlen := length_le_length_flatMap_encodeUnaryNat (zeroOneIPTokens I)
  have htok : (zeroOneIPTokens I).length = 2 + 2 * (I.numRows * I.numVars) + 2 * I.numRows := by
    rw [zeroOneIPTokens_def, List.length_append, List.length_append, matrixTokens_length]
    have hrhs : ((List.finRange I.numRows).flatMap fun i ↦
        [(I.rhs i).toNat, (-(I.rhs i)).toNat]).length = 2 * I.numRows := by
      rw [PaperLib.Computability.length_flatMap_const (m := 2) (fun _ ↦ rfl),
        List.length_finRange, mul_comm]
    rw [hrhs]; simp [Nat.mul_assoc]
  rw [← encodeZeroOneIP_def] at hlen; omega

namespace ZeroOneIPInstance

/-- Positive part `(I.matrix i j).toNat` of matrix entry `(i, j)` (`0` if out of bounds). -/
def matrixPos (I : ZeroOneIPInstance) (i j : ℕ) : ℕ :=
  if h : i < I.numRows ∧ j < I.numVars then (I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0

/-- Negative part `(-(I.matrix i j)).toNat` of matrix entry `(i, j)` (`0` if out of bounds). -/
def matrixNeg (I : ZeroOneIPInstance) (i j : ℕ) : ℕ :=
  if h : i < I.numRows ∧ j < I.numVars then (-(I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩)).toNat else 0

/-- Positive part `(I.rhs i).toNat` of right-hand side entry `i` (`0` if out of bounds). -/
def rhsPos (I : ZeroOneIPInstance) (i : ℕ) : ℕ :=
  if h : i < I.numRows then (I.rhs ⟨i, h⟩).toNat else 0

/-- Negative part `(-(I.rhs i)).toNat` of right-hand side entry `i` (`0` if out of bounds). -/
def rhsNeg (I : ZeroOneIPInstance) (i : ℕ) : ℕ :=
  if h : i < I.numRows then (-(I.rhs ⟨i, h⟩)).toNat else 0

lemma matrixPos_def (I : ZeroOneIPInstance) (i j : ℕ) : I.matrixPos i j =
    if h : i < I.numRows ∧ j < I.numVars then (I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0 := rfl

lemma matrixNeg_def (I : ZeroOneIPInstance) (i j : ℕ) : I.matrixNeg i j =
    if h : i < I.numRows ∧ j < I.numVars then (-(I.matrix ⟨i, h.1⟩ ⟨j, h.2⟩)).toNat else 0 := rfl

lemma rhsPos_def (I : ZeroOneIPInstance) (i : ℕ) :
    I.rhsPos i = if h : i < I.numRows then (I.rhs ⟨i, h⟩).toNat else 0 := rfl

lemma rhsNeg_def (I : ZeroOneIPInstance) (i : ℕ) :
    I.rhsNeg i = if h : i < I.numRows then (-(I.rhs ⟨i, h⟩)).toNat else 0 := rfl

@[simp, grind =] lemma matrixPos_of_lt {I : ZeroOneIPInstance} {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numVars) :
    I.matrixPos i j = (I.matrix ⟨i, hi⟩ ⟨j, hj⟩).toNat := dite_eq_left ⟨hi, hj⟩

@[simp, grind =] lemma matrixNeg_of_lt {I : ZeroOneIPInstance} {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numVars) :
    I.matrixNeg i j = (-(I.matrix ⟨i, hi⟩ ⟨j, hj⟩)).toNat := dite_eq_left ⟨hi, hj⟩

@[simp, grind =] lemma rhsPos_of_lt {I : ZeroOneIPInstance} {i : ℕ} (hi : i < I.numRows) :
    I.rhsPos i = (I.rhs ⟨i, hi⟩).toNat := dite_eq_left hi

@[simp, grind =] lemma rhsNeg_of_lt {I : ZeroOneIPInstance} {i : ℕ} (hi : i < I.numRows) :
    I.rhsNeg i = (-(I.rhs ⟨i, hi⟩)).toNat := dite_eq_left hi
end ZeroOneIPInstance

open PaperLib.Computability
open Turing.MultiTapeTM (encBits encBool encUnary encNat encList encPair)

private theorem hasCslibEncoding_unaryTokens :
    HasCslibEncoding (fun ts : List ℕ ↦ ts.flatMap encodeUnaryNat) (encList encUnary) :=
  HasCslibEncoding.of_unaryTokenList fun _ ↦ rfl

private def encZeroOneIP : ZeroOneIPInstance ↪ List Bool :=
  ⟨fun I ↦ encList encUnary (zeroOneIPTokens I), fun _ _ h ↦
    encodeZeroOneIP_injective <| congrArg (List.flatMap encodeUnaryNat)
      ((encList encUnary).injective h)⟩

private local instance instHasCslibEncodingZeroOneIP :
    HasCslibEncoding encodeZeroOneIP encZeroOneIP where
  to_cslib := computableInPolyTime_reencode_along hasCslibEncoding_unaryTokens.to_cslib
    zeroOneIPTokens (fun _ ↦ rfl) (fun _ ↦ rfl)
  of_cslib := computableInPolyTime_reencode_along hasCslibEncoding_unaryTokens.of_cslib
    zeroOneIPTokens (fun _ ↦ rfl) (fun _ ↦ rfl)

@[local fun_prop]
private theorem zeroOneIP_tokens_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → ZeroOneIPInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encZeroOneIP) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ zeroOneIPTokens (f x))
      enc (encList encUnary) :=
  hf.of_enc_eq fun _ ↦ rfl

@[local fun_prop]
private theorem zeroOneIP_numVars_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → ZeroOneIPInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encZeroOneIP) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).numVars) enc encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput
    (zeroOneIP_tokens_mt hf) (.const 0) 0).of_enc_eq fun _ ↦ rfl

@[local fun_prop]
private theorem zeroOneIP_numRows_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → ZeroOneIPInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encZeroOneIP) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).numRows) enc encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput
    (zeroOneIP_tokens_mt hf) (.const 1) 0).of_enc_eq fun _ ↦ rfl

private lemma getD_zeroOneIPTokens_mat_ite (I : ZeroOneIPInstance) (i j off : ℕ) (hoff : off < 2) :
    (if i < I.numRows ∧ j < I.numVars then
        (zeroOneIPTokens I).getD (2 + 2 * (i * I.numVars + j) + off) 0 else 0) =
      if off = 0 then I.matrixPos i j else I.matrixNeg i j := by
  by_cases hc : i < I.numRows ∧ j < I.numVars
  · rw [ite_eq_left hc, getD_zeroOneIPTokens_mat I hc.left hc.right off hoff,
      ZeroOneIPInstance.matrixPos_of_lt hc.left hc.right,
      ZeroOneIPInstance.matrixNeg_of_lt hc.left hc.right]
  · rw [ite_eq_right hc, ZeroOneIPInstance.matrixPos_def, ZeroOneIPInstance.matrixNeg_def,
      dite_eq_right hc, dite_eq_right hc, ite_self]

private lemma getD_zeroOneIPTokens_rhs_ite (I : ZeroOneIPInstance) (i off : ℕ) (hoff : off < 2) :
    (if i < I.numRows then
        (zeroOneIPTokens I).getD (2 + 2 * I.numRows * I.numVars + 2 * i + off) 0 else 0) =
      if off = 0 then I.rhsPos i else I.rhsNeg i := by
  by_cases hi : i < I.numRows
  · rw [ite_eq_left hi, getD_zeroOneIPTokens_rhs I hi off hoff,
      ZeroOneIPInstance.rhsPos_of_lt hi, ZeroOneIPInstance.rhsNeg_of_lt hi]
  · rw [ite_eq_right hi, ZeroOneIPInstance.rhsPos_def, ZeroOneIPInstance.rhsNeg_def,
      dite_eq_right hi, dite_eq_right hi, ite_self]

private theorem zeroOneIP_matTok_mt (off : ℕ) (hoff : off < 2) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun q : (ZeroOneIPInstance × ℕ) × ℕ ↦
        if off = 0 then q.fst.fst.matrixPos q.fst.snd q.snd
        else q.fst.fst.matrixNeg q.fst.snd q.snd)
      (encPair (encPair encZeroOneIP encUnary) encUnary) encUnary :=
  (by polytime : Turing.MultiTapeTM.ComputableInPolyTime (fun q : (ZeroOneIPInstance × ℕ) × ℕ ↦
      if decide (q.fst.snd < q.fst.fst.numRows) && decide (q.snd < q.fst.fst.numVars) then
        (zeroOneIPTokens q.fst.fst).getD
          (2 + 2 * (q.fst.snd * q.fst.fst.numVars + q.snd) + off) 0
      else 0) (encPair (encPair encZeroOneIP encUnary) encUnary) encUnary).of_enc_eq
    fun ⟨⟨I, i⟩, j⟩ ↦ congrArg encUnary <| by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using
        (getD_zeroOneIPTokens_mat_ite I i j off hoff).symm

private theorem zeroOneIP_rhsTok_mt (off : ℕ) (hoff : off < 2) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ZeroOneIPInstance × ℕ ↦
        if off = 0 then p.fst.rhsPos p.snd else p.fst.rhsNeg p.snd)
      (encPair encZeroOneIP encUnary) encUnary :=
  (by polytime : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ZeroOneIPInstance × ℕ ↦
      if decide (p.snd < p.fst.numRows) then
        (zeroOneIPTokens p.fst).getD
          (2 + 2 * p.fst.numRows * p.fst.numVars + 2 * p.snd + off) 0
      else 0) (encPair encZeroOneIP encUnary) encUnary).of_enc_eq
    fun ⟨I, i⟩ ↦ congrArg encUnary <| by
      simpa [decide_eq_true_eq] using (getD_zeroOneIPTokens_rhs_ite I i off hoff).symm

/-- Extracting `I.numVars` (in unary) from `encodeZeroOneIP I` is computable in poly time. -/
theorem computableInPolyTime_numVars_zeroOneIP :
    ComputableInPolyTime encodeZeroOneIP unaryUnit (fun I ↦ I.numVars) :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting `I.numRows` (in unary) from `encodeZeroOneIP I` is computable in poly time. -/
theorem computableInPolyTime_numRows_zeroOneIP :
    ComputableInPolyTime encodeZeroOneIP unaryUnit (fun I ↦ I.numRows) :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting `I.matrixPos i j` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_matrixPos_zeroOneIP :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ q.1.1.matrixPos q.1.2 q.2) :=
  computableInPolyTime_of_cslib (zeroOneIP_matTok_mt 0 (by omega))

/-- Extracting `I.matrixNeg i j` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_matrixNeg_zeroOneIP :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ q.1.1.matrixNeg q.1.2 q.2) :=
  computableInPolyTime_of_cslib (zeroOneIP_matTok_mt 1 (by omega))

/-- Extracting `I.rhsPos i` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_rhsPos_zeroOneIP :
    ComputableInPolyTime (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit
      (fun p ↦ p.1.rhsPos p.2) :=
  computableInPolyTime_of_cslib (zeroOneIP_rhsTok_mt 0 (by omega))

/-- Extracting `I.rhsNeg i` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_rhsNeg_zeroOneIP :
    ComputableInPolyTime (encodeProdList encodeZeroOneIP unaryUnit) unaryUnit
      (fun p ↦ p.1.rhsNeg p.2) :=
  computableInPolyTime_of_cslib (zeroOneIP_rhsTok_mt 1 (by omega))

private lemma sum_map_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem rowSum_mt (offM offR : ℕ) (hM : offM < 2) (hR : offR < 2) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ZeroOneIPInstance × List Bool) × ℕ ↦
        ((List.range q.fst.fst.numVars).map fun j ↦
          if q.fst.snd.getD j false then
            (if offM = 0 then q.fst.fst.matrixPos q.snd j else q.fst.fst.matrixNeg q.snd j)
          else 0).sum +
        (if offR = 0 then q.fst.fst.rhsPos q.snd else q.fst.fst.rhsNeg q.snd))
      (encPair (encPair encZeroOneIP encBits) encUnary) encNat := by
  let encQ := encPair (encPair encZeroOneIP encBits) encUnary
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ZeroOneIPInstance × List Bool) × ℕ ↦ List.range q.fst.fst.numVars)
      encQ (encList encUnary) := by polytime
  have hcond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((ZeroOneIPInstance × List Bool) × ℕ) × ℕ ↦ q.fst.fst.snd.getD q.snd false)
      (encPair encQ encUnary) encBool := by polytime
  have hprojM : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((ZeroOneIPInstance × List Bool) × ℕ) × ℕ ↦ ((q.fst.fst.fst, q.fst.snd), q.snd))
      (encPair encQ encUnary) (encPair (encPair encZeroOneIP encUnary) encUnary) := by polytime
  have hprojR : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ZeroOneIPInstance × List Bool) × ℕ ↦ (q.fst.fst, q.snd))
      encQ (encPair encZeroOneIP encUnary) := by polytime
  exact Turing.MultiTapeTM.ComputableInPolyTime.binary_add'
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_sum.comp <|
      Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hrange <|
        Turing.MultiTapeTM.ComputableInPolyTime.ite hcond
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp <|
            (zeroOneIP_matTok_mt offM hM).comp hprojM)
          (.const 0))
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp <|
      (zeroOneIP_rhsTok_mt offR hR).comp hprojR)

/-- `zeroOneIPLanguage` belongs to `InNP encodeZeroOneIP`. -/
theorem zeroOneIPLanguage_inNP : InNP encodeZeroOneIP zeroOneIPLanguage := by
  let V : ZeroOneIPInstance × List Bool → Bool := fun p ↦
    (List.range p.fst.numRows).all fun i ↦
      (((List.range p.fst.numVars).map fun j ↦
          if p.snd.getD j false then p.fst.matrixPos i j else 0).sum + p.fst.rhsNeg i) ==
      (((List.range p.fst.numVars).map fun j ↦
          if p.snd.getD j false then p.fst.matrixNeg i j else 0).sum + p.fst.rhsPos i)
  have hrows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ZeroOneIPInstance × List Bool ↦ List.range p.fst.numRows)
      (encPair encZeroOneIP encBits) (encList encUnary) := by polytime
  have hV : ComputableInPolyTime
      (encodeProdList encodeZeroOneIP (id : List Bool → List Bool)) encodeBool V :=
    computableInPolyTime_of_cslib <|
      Turing.MultiTapeTM.ComputableInPolyTime.allWithInput hrows
        (Turing.MultiTapeTM.ComputableInPolyTime.beq
          (rowSum_mt 0 1 (by omega) (by omega)) (rowSum_mt 1 0 (by omega) (by omega)))
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun I ↦ ?_⟩
  simp only [V, mem_zeroOneIPLanguage_iff, ZeroOneIPInstance.hasSol_iff,
    ZeroOneIPInstance.isFeasible_iff, Polynomial.eval_X, List.all_eq_true, List.mem_range,
    beq_iff_eq, sum_map_range_eq_finset_sum]
  have hrowEq (w : List Bool) (i : Fin I.numRows) :
      ((∑ j : Fin I.numVars, I.matrix i j * if w.getD j.val false then 1 else 0) = I.rhs i) ↔
        ((∑ j ∈ Finset.range I.numVars,
            if w.getD j false then I.matrixPos i.val j else 0) + I.rhsNeg i.val =
          (∑ j ∈ Finset.range I.numVars,
            if w.getD j false then I.matrixNeg i.val j else 0) + I.rhsPos i.val) := by
    have hsplit : (∑ j : Fin I.numVars, I.matrix i j * if w.getD j.val false then 1 else 0) =
        ((∑ j ∈ Finset.range I.numVars, if w.getD j false then I.matrixPos i.val j else 0 : ℕ) : ℤ)
          - ((∑ j ∈ Finset.range I.numVars,
              if w.getD j false then I.matrixNeg i.val j else 0 : ℕ) : ℤ) := by
      have hterm : ∀ j : Fin I.numVars,
          I.matrix i j * (if w.getD j.val false then (1 : ℤ) else 0) =
          ((if w.getD j.val false then I.matrixPos i.val j.val else 0 : ℕ) : ℤ) -
            ((if w.getD j.val false then I.matrixNeg i.val j.val else 0 : ℕ) : ℤ) := fun j ↦ by
        rw [ZeroOneIPInstance.matrixPos_of_lt i.isLt j.isLt,
          ZeroOneIPInstance.matrixNeg_of_lt i.isLt j.isLt]
        cases w.getD j.val false <;> simp
      simp_rw [hterm, Finset.sum_sub_distrib, ← Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hrhs_eq : I.rhs i = ((I.rhsPos i.val : ℕ) : ℤ) - ((I.rhsNeg i.val : ℕ) : ℤ) := by
      rw [ZeroOneIPInstance.rhsPos_of_lt i.isLt, ZeroOneIPInstance.rhsNeg_of_lt i.isLt, Fin.eta]
      omega
    rw [hsplit, hrhs_eq]; constructor <;> intro h <;> omega
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(List.finRange I.numVars).map x, ?_, fun i hi ↦ ?_⟩
    · simp only [List.length_map, List.length_finRange]; exact numVars_le_length_encodeZeroOneIP I
    · have hget (j : Fin I.numVars) : ((List.finRange I.numVars).map x).getD j.val false = x j :=
        getD_map_finRange x false j.isLt
      exact (hrowEq ((List.finRange I.numVars).map x) ⟨i, hi⟩).mp
        (by simpa [hget] using hx ⟨i, hi⟩)
  · rintro ⟨w, _, hw⟩
    exact ⟨fun j ↦ w.getD j.val false, fun i ↦ (hrowEq w i).mpr (hw i.val i.isLt)⟩

/-! ### Section 3: Karp Reduction `threeSATToZeroOneIP` and Unconditional $\mathrm{NP}$-Completeness
-/

/-- Canonical polynomial-time Karp reduction from 3-SAT (`ThreeSATInstance`) to $0$-$1$ Integer
Programming (`ZeroOneIPInstance`): introduces one binary variable per Boolean variable and two
binary slack variables per clause to linearize `satCount c τ ≥ 1` as `satCount c τ + s₀ + s₁ = 3`.
-/
def threeSATToZeroOneIP (Φ : ThreeSATInstance) : ZeroOneIPInstance where
  numVars := Φ.numVars + 2 * Φ.clauses.length
  numRows := Φ.clauses.length
  matrix i u :=
    if hu : u.1 < Φ.numVars then
      let c := Φ.clauses[i.1]'i.2
      let v : Fin Φ.numVars := ⟨u.1, hu⟩
      (if v = c.1.1 then if c.1.2 then 1 else -1 else 0) +
        (if v = c.2.1.1 then if c.2.1.2 then 1 else -1 else 0) +
        (if v = c.2.2.1 then if c.2.2.2 then 1 else -1 else 0)
    else
      let d := u.1 - Φ.numVars
      if d = 2 * i.1 ∨ d = 2 * i.1 + 1 then 1 else 0
  rhs i :=
    let c := Φ.clauses[i.1]'i.2
    (3 : ℤ) - (if c.1.2 then 0 else 1) - (if c.2.1.2 then 0 else 1) -
      (if c.2.2.2 then 0 else 1)

private lemma threeSATToZeroOneIP_matrix_of_lt (Φ : ThreeSATInstance)
    (i : Fin (threeSATToZeroOneIP Φ).numRows)
    (u : Fin (threeSATToZeroOneIP Φ).numVars) (hu : u.1 < Φ.numVars) :
    (threeSATToZeroOneIP Φ).matrix i u =
      let c := Φ.clauses[i.1]'i.2; let v : Fin Φ.numVars := ⟨u.1, hu⟩
      (if v = c.1.1 then if c.1.2 then 1 else -1 else 0) +
        (if v = c.2.1.1 then if c.2.1.2 then 1 else -1 else 0) +
        (if v = c.2.2.1 then if c.2.2.2 then 1 else -1 else 0) := dite_eq_left hu

private lemma threeSATToZeroOneIP_matrix_of_ge (Φ : ThreeSATInstance)
    (i : Fin (threeSATToZeroOneIP Φ).numRows)
    (u : Fin (threeSATToZeroOneIP Φ).numVars) (hu : ¬ u.1 < Φ.numVars) :
    (threeSATToZeroOneIP Φ).matrix i u =
      if u.1 - Φ.numVars = 2 * i.1 ∨ u.1 - Φ.numVars = 2 * i.1 + 1 then 1 else 0 :=
  dite_eq_right hu

private def satCount {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) : ℤ :=
  (if τ c.1.1 = c.1.2 then 1 else 0) + (if τ c.2.1.1 = c.2.1.2 then 1 else 0) +
    (if τ c.2.2.1 = c.2.2.2 then 1 else 0)

private lemma lit_sum_eq {n : ℕ} (v₀ : Fin n) (pol : Bool) (τ : Fin n → Bool) :
    (∑ v : Fin n, (if v = v₀ then (if pol then (1 : ℤ) else -1) else 0) *
      (if τ v then 1 else 0)) + (if pol then 0 else 1) = if τ v₀ = pol then 1 else 0 := by
  have hsingle : ∀ v : Fin n,
      (if v = v₀ then (if pol then (1 : ℤ) else -1) else 0) * (if τ v then 1 else 0) =
        if v = v₀ then (if pol then (if τ v₀ then 1 else 0) else -(if τ v₀ then 1 else 0))
        else 0 := fun v ↦ by
    by_cases hv : v = v₀; · subst hv; cases pol <;> cases τ v <;> simp
    · simp [hv]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ]; cases τ v₀ <;> cases pol <;> simp

private lemma row_lt (Φ : ThreeSATInstance) (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    i.1 < Φ.clauses.length := i.2

private lemma slk0_lt (Φ : ThreeSATInstance) (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    Φ.numVars + 2 * i.1 < (threeSATToZeroOneIP Φ).numVars := by
  have := row_lt Φ i; change Φ.numVars + 2 * i.1 < Φ.numVars + 2 * Φ.clauses.length; omega

private lemma slk1_lt (Φ : ThreeSATInstance) (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    Φ.numVars + 2 * i.1 + 1 < (threeSATToZeroOneIP Φ).numVars := by
  have := row_lt Φ i; change Φ.numVars + 2 * i.1 + 1 < Φ.numVars + 2 * Φ.clauses.length; omega

private lemma threeSATToZeroOneIP_row_eq_iff (Φ : ThreeSATInstance)
    (y : Fin (threeSATToZeroOneIP Φ).numVars → Bool)
    (i : Fin (threeSATToZeroOneIP Φ).numRows) :
    ((∑ u : Fin (threeSATToZeroOneIP Φ).numVars,
        (threeSATToZeroOneIP Φ).matrix i u * if y u then 1 else 0) =
      (threeSATToZeroOneIP Φ).rhs i) ↔
      satCount (Φ.clauses[i.1]'(row_lt Φ i))
          (fun v ↦ y ⟨v.1, by change v.1 < Φ.numVars + 2 * _; omega⟩) +
        (if y ⟨Φ.numVars + 2 * i.1, slk0_lt Φ i⟩ then 1 else 0) +
        (if y ⟨Φ.numVars + 2 * i.1 + 1, slk1_lt Φ i⟩ then 1 else 0) = 3 := by
  let c := Φ.clauses[i.1]'(row_lt Φ i)
  let uOf (u : Fin (Φ.numVars + 2 * Φ.clauses.length)) : Fin (threeSATToZeroOneIP Φ).numVars :=
    ⟨u.1, by change u.1 < Φ.numVars + 2 * Φ.clauses.length; exact u.2⟩
  let τ : Fin Φ.numVars → Bool := fun v ↦ y ⟨v.1, by change v.1 < Φ.numVars + 2 * _; omega⟩
  have hsum_eq : (∑ u : Fin (threeSATToZeroOneIP Φ).numVars,
        (threeSATToZeroOneIP Φ).matrix i u * if y u then 1 else 0) =
      ∑ u : Fin (Φ.numVars + 2 * Φ.clauses.length),
        (threeSATToZeroOneIP Φ).matrix i (uOf u) * if y (uOf u) then 1 else 0 := rfl
  rw [hsum_eq, Fin.sum_univ_add (a := Φ.numVars) (b := 2 * Φ.clauses.length)]
  have hvar : (∑ v : Fin Φ.numVars, (threeSATToZeroOneIP Φ).matrix i
        (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) *
        if y (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) then 1 else 0) =
      satCount c τ - (if c.1.2 then 0 else 1) - (if c.2.1.2 then 0 else 1) -
        (if c.2.2.2 then 0 else 1) := by
    have hterm (v : Fin Φ.numVars) :
        (threeSATToZeroOneIP Φ).matrix i (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) *
            (if y (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) then 1 else 0) =
          (if v = c.1.1 then if c.1.2 then 1 else -1 else 0) * (if τ v then 1 else 0) +
            (if v = c.2.1.1 then if c.2.1.2 then 1 else -1 else 0) * (if τ v then 1 else 0) +
            (if v = c.2.2.1 then if c.2.2.2 then 1 else -1 else 0) * (if τ v then 1 else 0) := by
      rw [threeSATToZeroOneIP_matrix_of_lt Φ i (uOf _) (by simp [uOf])]
      have hv : (⟨(uOf (Fin.castAdd (2 * Φ.clauses.length) v)).1,
          (by simp [uOf] : (uOf (Fin.castAdd (2 * Φ.clauses.length) v)).1 < Φ.numVars)⟩ :
          Fin Φ.numVars) = v := Fin.ext rfl
      have hy : y (uOf (Fin.castAdd (2 * Φ.clauses.length) v)) = τ v := rfl
      rw [hv, hy]; simp only [add_mul]; rfl
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 := lit_sum_eq c.1.1 c.1.2 τ; have h2 := lit_sum_eq c.2.1.1 c.2.1.2 τ
    have h3 := lit_sum_eq c.2.2.1 c.2.2.2 τ; dsimp only [satCount]; omega
  have hslk : (∑ s : Fin (2 * Φ.clauses.length), (threeSATToZeroOneIP Φ).matrix i
        (uOf (Fin.natAdd Φ.numVars s)) * if y (uOf (Fin.natAdd Φ.numVars s)) then 1 else 0) =
      (if y ⟨Φ.numVars + 2 * i.1, slk0_lt Φ i⟩ then 1 else 0) +
        (if y ⟨Φ.numVars + 2 * i.1 + 1, slk1_lt Φ i⟩ then 1 else 0) := by
    have hterm (s : Fin (2 * Φ.clauses.length)) : (threeSATToZeroOneIP Φ).matrix i
          (uOf (Fin.natAdd Φ.numVars s)) * (if y (uOf (Fin.natAdd Φ.numVars s)) then 1 else 0) =
        if s.1 = 2 * i.1 ∨ s.1 = 2 * i.1 + 1 then
          (if y (uOf (Fin.natAdd Φ.numVars s)) then 1 else 0) else 0 := by
      rw [threeSATToZeroOneIP_matrix_of_ge Φ i (uOf _) (by simp [uOf])]
      simp only [uOf, Fin.val_natAdd, add_tsub_cancel_left]; split_ifs <;> simp
    simp_rw [hterm]
    have hi2 := row_lt Φ i
    let s₀ : Fin (2 * Φ.clauses.length) := ⟨2 * i.1, by omega⟩
    let s₁ : Fin (2 * Φ.clauses.length) := ⟨2 * i.1 + 1, by omega⟩
    have hne : s₁ ≠ s₀ := by simp [s₀, s₁, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s₁⟩)]
    have hzero : ∑ s ∈ (Finset.univ.erase s₀).erase s₁, (if s.1 = 2 * i.1 ∨ s.1 = 2 * i.1 + 1 then
        (if y (uOf (Fin.natAdd Φ.numVars s)) then (1 : ℤ) else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at hs
      simp [show s.1 ≠ 2 * i.1 from fun h ↦ hs.2.1 (Fin.ext h),
        show s.1 ≠ 2 * i.1 + 1 from fun h ↦ hs.1 (Fin.ext h)]
    have h0 : (if s₀.1 = 2 * i.1 ∨ s₀.1 = 2 * i.1 + 1 then
        if y (uOf (Fin.natAdd Φ.numVars s₀)) then (1 : ℤ) else 0 else 0) =
        if y ⟨Φ.numVars + 2 * i.1, slk0_lt Φ i⟩ then 1 else 0 := by simp [s₀, uOf]
    have h1 : (if s₁.1 = 2 * i.1 ∨ s₁.1 = 2 * i.1 + 1 then
        if y (uOf (Fin.natAdd Φ.numVars s₁)) then (1 : ℤ) else 0 else 0) =
        if y ⟨Φ.numVars + 2 * i.1 + 1, slk1_lt Φ i⟩ then 1 else 0 := by
      simp only [s₁, uOf, Fin.val_natAdd, or_true, ↓reduceIte]
      have hy1 : y ⟨Φ.numVars + (2 * i.1 + 1), by
          change Φ.numVars + (2 * i.1 + 1) < Φ.numVars + 2 * Φ.clauses.length; omega⟩ =
          y ⟨Φ.numVars + 2 * i.1 + 1, slk1_lt Φ i⟩ :=
        congrArg y (Fin.ext (Nat.add_assoc Φ.numVars (2 * i.1) 1).symm)
      exact if_congr (iff_of_eq (congrArg (· = true) hy1)) rfl rfl
    rw [hzero, add_zero, h0, h1]
  rw [hvar, hslk]; dsimp only [threeSATToZeroOneIP, c, τ]; constructor <;> intro h <;> omega

/-- Exact Karp soundness and completeness: `threeSATToZeroOneIP Φ ∈ zeroOneIPLanguage` if and only
if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToZeroOneIP_mem_iff (Φ : ThreeSATInstance) :
    threeSATToZeroOneIP Φ ∈ zeroOneIPLanguage ↔ Φ ∈ threeSATLanguage := by
  simp only [mem_zeroOneIPLanguage_iff, ZeroOneIPInstance.hasSol_iff,
    ZeroOneIPInstance.isFeasible_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun v ↦ y ⟨v.1, by change v.1 < Φ.numVars + 2 * _; omega⟩, fun c hc ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hrow := (threeSATToZeroOneIP_row_eq_iff Φ y ⟨i, hi⟩).mp (hy ⟨i, hi⟩)
    by_contra hnsat; simp only [ThreeSATClause.satisfies_iff, not_or] at hnsat
    have hcnt : satCount (Φ.clauses[i]'hi)
        (fun v ↦ y ⟨v.1, by change v.1 < Φ.numVars + 2 * _; omega⟩) = 0 := by
      simp [satCount, hnsat.1, hnsat.2.1, hnsat.2.2]
    change satCount (Φ.clauses[i]'hi) _ + _ + _ = 3 at hrow
    rw [hcnt] at hrow; split_ifs at hrow <;> omega
  · rintro ⟨τ, hτ⟩
    let y : Fin (threeSATToZeroOneIP Φ).numVars → Bool := fun u ↦
      if hu : u.1 < Φ.numVars then τ ⟨u.1, hu⟩
      else let d := u.1 - Φ.numVars
        if hj : d / 2 < Φ.clauses.length then
          let k : ℤ := satCount (Φ.clauses[d / 2]'hj) τ
          if d % 2 = 0 then decide (k ≤ 2) else decide (k ≤ 1)
        else false
    refine ⟨y, fun i ↦ (threeSATToZeroOneIP_row_eq_iff Φ y i).mpr ?_⟩
    have hi : i.1 < Φ.clauses.length := row_lt Φ i
    have hτ_eq : (fun v : Fin Φ.numVars ↦
        y ⟨v.1, by change v.1 < Φ.numVars + 2 * _; omega⟩) = τ := funext fun v ↦ dite_eq_left v.2
    have hd0 : (Φ.numVars + 2 * i.1 - Φ.numVars) / 2 = i.1 := by omega
    have hd1 : (Φ.numVars + 2 * i.1 + 1 - Φ.numVars) / 2 = i.1 := by omega
    have hy0 : y ⟨Φ.numVars + 2 * i.1, slk0_lt Φ i⟩ =
        decide (satCount (Φ.clauses[i.1]'(row_lt Φ i)) τ ≤ 2) := by
      dsimp only [y]; rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left (by omega)]
      simp_rw [hd0]
    have hy1 : y ⟨Φ.numVars + 2 * i.1 + 1, slk1_lt Φ i⟩ =
        decide (satCount (Φ.clauses[i.1]'(row_lt Φ i)) τ ≤ 1) := by
      dsimp only [y]
      rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega)]; simp_rw [hd1]
    rw [hτ_eq, hy0, hy1]
    have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[i.1]'(row_lt Φ i))
      (List.getElem_mem hi))
    dsimp only [satCount] at *; rcases hsat with h | h | h <;> simp [h] <;> split_ifs <;> omega

private def threeSATTokList (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap fun c ↦
    [c.fst.fst.val, cond c.fst.snd 1 0, c.snd.fst.fst.val, cond c.snd.fst.snd 1 0,
      c.snd.snd.fst.val, cond c.snd.snd.snd 1 0]

private lemma encodeThreeSAT_eq_tokList (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = (threeSATTokList Φ).flatMap encodeUnaryNat := by
  rw [encodeThreeSAT_def, threeSATTokList, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [List.append_assoc]

private def encThreeSAT : ThreeSATInstance ↪ List Bool :=
  ⟨fun Φ ↦ encList encUnary (threeSATTokList Φ), fun _ _ h ↦
    encodeThreeSAT_injective <| by
      rw [encodeThreeSAT_eq_tokList, encodeThreeSAT_eq_tokList, (encList encUnary).injective h]⟩

private local instance instHasCslibEncodingThreeSAT :
    HasCslibEncoding encodeThreeSAT encThreeSAT where
  to_cslib := computableInPolyTime_reencode_along hasCslibEncoding_unaryTokens.to_cslib
    threeSATTokList encodeThreeSAT_eq_tokList (fun _ ↦ rfl)
  of_cslib := computableInPolyTime_reencode_along hasCslibEncoding_unaryTokens.of_cslib
    threeSATTokList (fun _ ↦ rfl) encodeThreeSAT_eq_tokList

@[local fun_prop]
private theorem threeSAT_tokens_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → ThreeSATInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encThreeSAT) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ threeSATTokList (f x))
      enc (encList encUnary) :=
  hf.of_enc_eq fun _ ↦ rfl

@[local fun_prop]
private theorem threeSAT_numVars_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → ThreeSATInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encThreeSAT) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).numVars) enc encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput
    (threeSAT_tokens_mt hf) (.const 0) 0).of_enc_eq fun _ ↦ rfl

@[local fun_prop]
private theorem threeSAT_numClauses_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → ThreeSATInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encThreeSAT) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).clauses.length) enc encUnary := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ ((threeSATTokList (f x)).length - 1) / 6) enc encUnary := by polytime
  refine h.of_enc_eq fun x ↦ congrArg encUnary ?_
  have hlen : (threeSATTokList (f x)).length = 1 + (f x).clauses.length * 6 := by
    rw [threeSATTokList, List.length_cons,
      PaperLib.Computability.length_flatMap_const (m := 6) (fun _ ↦ rfl)]; omega
  rw [hlen]; omega

private lemma getD_threeSATTokList (Φ : ThreeSATInstance) {i r : ℕ}
    (hi : i < Φ.clauses.length) (hr : r < 6) :
    (threeSATTokList Φ).getD ((r + 1) + 6 * i) 0 =
      ([((Φ.clauses[i]'hi).fst.fst.val), cond (Φ.clauses[i]'hi).fst.snd 1 0,
        (Φ.clauses[i]'hi).snd.fst.fst.val, cond (Φ.clauses[i]'hi).snd.fst.snd 1 0,
        (Φ.clauses[i]'hi).snd.snd.fst.val, cond (Φ.clauses[i]'hi).snd.snd.snd 1 0]).getD r 0 := by
  rw [threeSATTokList, show (r + 1) + 6 * i = (i * 6 + r) + 1 by omega, List.getD_cons_succ,
    PaperLib.Computability.getD_flatMap_const (m := 6) (fun _ ↦ rfl) _ 0 hi hr]

private lemma flatMap_finRange_eq_range' {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private def satLitHit (tok : List ℕ) (i j p : ℕ) : ℕ :=
  ((tok.getD (1 + 6 * i) 0 == j) && (tok.getD (2 + 6 * i) 0 == p)).toNat +
  ((tok.getD (3 + 6 * i) 0 == j) && (tok.getD (4 + 6 * i) 0 == p)).toNat +
  ((tok.getD (5 + 6 * i) 0 == j) && (tok.getD (6 + 6 * i) 0 == p)).toNat

private def satPosHit (Φ : ThreeSATInstance) (i j : ℕ) : ℕ :=
  if decide (j < Φ.numVars) then satLitHit (threeSATTokList Φ) i j 1
  else ((j - Φ.numVars == 2 * i) || (j - Φ.numVars == 2 * i + 1)).toNat

private def satNegHit (Φ : ThreeSATInstance) (i j : ℕ) : ℕ :=
  if decide (j < Φ.numVars) then satLitHit (threeSATTokList Φ) i j 0 else 0

private def satRhsNat (Φ : ThreeSATInstance) (i : ℕ) : ℕ :=
  let tok := threeSATTokList Φ
  3 - (1 - tok.getD (2 + 6 * i) 0) - (1 - tok.getD (4 + 6 * i) 0) - (1 - tok.getD (6 + 6 * i) 0)

/-- `threeSATToZeroOneIP` is computable in polynomial time from `encodeThreeSAT` to
`encodeZeroOneIP`. -/
theorem computableInPolyTime_threeSATToZeroOneIP :
    ComputableInPolyTime encodeThreeSAT encodeZeroOneIP threeSATToZeroOneIP := by
  refine computableInPolyTime_of_cslib ?_
  have hpos : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ satPosHit q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encThreeSAT encUnary) encUnary) encUnary := by
    polytime [satPosHit, satLitHit]
  have hneg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ satNegHit q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encThreeSAT encUnary) encUnary) encUnary := by
    polytime [satNegHit, satLitHit]
  have hrhs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ThreeSATInstance × ℕ ↦ satRhsNat p.fst p.snd)
      (encPair encThreeSAT encUnary) encUnary := by polytime [satRhsNat]
  have hcell : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦
        [satPosHit q.fst.fst q.fst.snd q.snd - satNegHit q.fst.fst q.fst.snd q.snd,
         satNegHit q.fst.fst q.fst.snd q.snd - satPosHit q.fst.fst q.fst.snd q.snd])
      (encPair (encPair encThreeSAT encUnary) encUnary) (encList encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.cons'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hpos hneg)
      (Turing.MultiTapeTM.ComputableInPolyTime.cons'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hneg hpos) (.const []))
  have hhdr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun Φ : ThreeSATInstance ↦ [Φ.numVars + 2 * Φ.clauses.length, Φ.clauses.length])
      encThreeSAT (encList encUnary) := by polytime
  have hrows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun Φ : ThreeSATInstance ↦ List.range Φ.clauses.length)
      encThreeSAT (encList encUnary) := by polytime
  have hcols : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ThreeSATInstance × ℕ ↦ List.range (p.fst.numVars + 2 * p.fst.clauses.length))
      (encPair encThreeSAT encUnary) (encList encUnary) := by polytime
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun Φ : ThreeSATInstance ↦
        [Φ.numVars + 2 * Φ.clauses.length, Φ.clauses.length] ++
          ((List.range Φ.clauses.length).flatMap fun i ↦
            (List.range (Φ.numVars + 2 * Φ.clauses.length)).flatMap fun j ↦
              [satPosHit Φ i j - satNegHit Φ i j, satNegHit Φ i j - satPosHit Φ i j]) ++
          ((List.range Φ.clauses.length).flatMap fun i ↦ [satRhsNat Φ i, 0]))
      encThreeSAT (encList encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listAppend'
      (Turing.MultiTapeTM.ComputableInPolyTime.listAppend' hhdr
        (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hrows
          (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hcols hcell)))
      (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hrows
        (Turing.MultiTapeTM.ComputableInPolyTime.cons' hrhs (.const [0])))
  refine h.of_enc_eq fun Φ ↦ congrArg (encList encUnary) ?_
  rw [zeroOneIPTokens_def]
  dsimp only [threeSATToZeroOneIP]
  congr 1
  · congr 1
    refine flatMap_finRange_eq_range' Φ.clauses.length _ _ fun i ↦ ?_
    refine flatMap_finRange_eq_range' (Φ.numVars + 2 * Φ.clauses.length) _ _ fun u ↦ ?_
    have hentry : (if hu : u.val < Φ.numVars then
          let c := Φ.clauses[i.val]'i.isLt; let v : Fin Φ.numVars := ⟨u.val, hu⟩
          (if v = c.fst.fst then if c.fst.snd then (1 : ℤ) else -1 else 0) +
            (if v = c.snd.fst.fst then if c.snd.fst.snd then 1 else -1 else 0) +
            (if v = c.snd.snd.fst then if c.snd.snd.snd then 1 else -1 else 0)
        else let d := u.val - Φ.numVars; if d = 2 * i.val ∨ d = 2 * i.val + 1 then 1 else 0) =
        (satPosHit Φ i.val u.val : ℤ) - (satNegHit Φ i.val u.val : ℤ) := by
      by_cases hu : u.val < Φ.numVars
      · rw [dite_eq_left hu]
        simp only [satPosHit, satNegHit, satLitHit, hu, decide_true, ↓reduceIte, Fin.ext_iff,
          getD_threeSATTokList Φ i.isLt (r := 0) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 1) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 2) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 3) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 4) (by omega),
          getD_threeSATTokList Φ i.isLt (r := 5) (by omega),
          List.getD_cons_zero, List.getD_cons_succ]
        set c := Φ.clauses[i.val]'i.isLt
        have hlit (v : ℕ) (p : Bool) : (if u.val = v then if p then (1 : ℤ) else -1 else 0) =
            ((((v == u.val) && ((cond p 1 0 : ℕ) == 1)).toNat : ℕ) : ℤ) -
            ((((v == u.val) && ((cond p 1 0 : ℕ) == 0)).toNat : ℕ) : ℤ) := by
          by_cases he : u.val = v
          · subst he; cases p <;> simp
          · simp [he, beq_eq_false_iff_ne.mpr (Ne.symm he)]
        rw [hlit c.fst.fst.val c.fst.snd, hlit c.snd.fst.fst.val c.snd.fst.snd,
          hlit c.snd.snd.fst.val c.snd.snd.snd]
        push_cast; ring
      · rw [dite_eq_right hu]
        simp only [satPosHit, satNegHit, hu, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : u.val - Φ.numVars = 2 * i.val <;>
          by_cases h2 : u.val - Φ.numVars = 2 * i.val + 1
        · simp [h1]
        · simp [h1]
        · simp [h2]
        · simp [h1, h2, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
    rw [hentry]
    exact List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega, rfl⟩⟩
  · refine flatMap_finRange_eq_range' Φ.clauses.length _ _ fun i ↦ ?_
    have hrhs_eq : ((3 : ℤ) - (if (Φ.clauses[i.val]'i.isLt).fst.snd then 0 else 1) -
          (if (Φ.clauses[i.val]'i.isLt).snd.fst.snd then 0 else 1) -
          (if (Φ.clauses[i.val]'i.isLt).snd.snd.snd then 0 else 1)) =
        (satRhsNat Φ i.val : ℤ) := by
      simp only [satRhsNat,
        getD_threeSATTokList Φ i.isLt (r := 1) (by omega),
        getD_threeSATTokList Φ i.isLt (r := 3) (by omega),
        getD_threeSATTokList Φ i.isLt (r := 5) (by omega),
        List.getD_cons_zero, List.getD_cons_succ]
      cases (Φ.clauses[i.val]'i.isLt).fst.snd <;>
        cases (Φ.clauses[i.val]'i.isLt).snd.fst.snd <;>
        cases (Φ.clauses[i.val]'i.isLt).snd.snd.snd <;> rfl
    rw [hrhs_eq, Int.toNat_natCast]
    simp

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `zeroOneIPLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_zeroOneIP :
    PolyTimeManyOneReducible encodeThreeSAT encodeZeroOneIP
      threeSATLanguage zeroOneIPLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToZeroOneIP, computableInPolyTime_threeSATToZeroOneIP,
      fun Φ ↦ (threeSATToZeroOneIP_mem_iff Φ).symm⟩

/-- **Karp's Theorem**: `zeroOneIPLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem zeroOneIPLanguage_isNPHard : IsNPHard encodeZeroOneIP zeroOneIPLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_zeroOneIP

/-- **Karp's Theorem**: `zeroOneIPLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem zeroOneIPLanguage_isNPComplete : IsNPComplete encodeZeroOneIP zeroOneIPLanguage :=
  IsNPComplete.of_threeSAT_reducible zeroOneIPLanguage_inNP
    polyTimeManyOneReducible_threeSAT_zeroOneIP

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for $0$-$1$ Integer Programming**:
`zeroOneIPLanguage` belongs to `InP encodeZeroOneIP` if and only if `InP encodeZeroOneIP` and
`InNP encodeZeroOneIP` coincide on all decision languages over `ZeroOneIPInstance`. -/
theorem inP_zeroOneIPLanguage_iff_eq :
    InP encodeZeroOneIP zeroOneIPLanguage ↔
      {S : Set ZeroOneIPInstance | InP encodeZeroOneIP S} =
        {S : Set ZeroOneIPInstance | InNP encodeZeroOneIP S} :=
  zeroOneIPLanguage_isNPComplete.inP_iff_eq

/-- Yes-instance witness under Karp's reduction. -/
theorem threeSATToZeroOneIP_satWitness_mem :
    threeSATToZeroOneIP satWitnessThreeSAT ∈ zeroOneIPLanguage :=
  (threeSATToZeroOneIP_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- No-instance witness under Karp's reduction. -/
theorem threeSATToZeroOneIP_unsatWitness_not_mem :
    threeSATToZeroOneIP unsatWitnessThreeSAT ∉ zeroOneIPLanguage := fun h ↦
  unsatWitnessThreeSAT_not_mem ((threeSATToZeroOneIP_mem_iff unsatWitnessThreeSAT).mp h)
end Computability
