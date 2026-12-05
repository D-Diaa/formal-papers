module

public import PaperLib.Computability.DecisionTree.ObliqueDecisionTree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebraic Expressions, Algebraic Decision Trees, and Polynomial-Time Families

Syntactic rational-coefficient polynomial expressions, recursive Laplace determinants, algebraic
decision and computation trees over linearly ordered fields following Steele–Yao (1982) and Ben-Or
(1983), monadic leaf-grafting and bounded `Fin n` loop combinators, polynomial-time algebraic
decision tree families, and embeddings of rational oblique hyperplane decision trees.

## Main declarations

- `Computability.AlgExpr`, `Computability.AlgExpr.eval`, `Computability.AlgExpr.arithOps`,
  `Computability.AlgExpr.degreeBound`, `Computability.AlgExpr.sumFin`, `Computability.AlgExpr.det`,
  `Computability.AlgExpr.detOpsBound`: syntactic rational-coefficient polynomial expressions, field
  evaluation, operation/degree bounds, finite sums, and Laplace matrix determinants.
- `Computability.AlgebraicDecisionTree`, `Computability.AlgebraicDecisionTree.eval`,
  `Computability.AlgebraicDecisionTree.steps`,
  `Computability.AlgebraicDecisionTree.worstCaseSteps`,
  `Computability.AlgebraicDecisionTree.depth`: algebraic decision/computation trees and cost/depth.
- `Computability.AlgebraicDecisionTree.map`, `Computability.AlgebraicDecisionTree.bind`,
  `Computability.AlgebraicDecisionTree.testEq`, `Computability.AlgebraicDecisionTree.testLe`,
  `Computability.AlgebraicDecisionTree.testLt`, `Computability.AlgebraicDecisionTree.testPos`,
  `Computability.AlgebraicDecisionTree.notTree`, `Computability.AlgebraicDecisionTree.andTree`,
  `Computability.AlgebraicDecisionTree.orTree`, `Computability.AlgebraicDecisionTree.allFin`,
  `Computability.AlgebraicDecisionTree.anyFin`, `Computability.AlgebraicDecisionTree.findFin`:
  monadic grafting, depth-`1` comparisons, Boolean connectives, and bounded `Fin n` loops.
- `Computability.DecidableInAlgebraicPolyTime`, `Computability.hyperplaneAlgExpr`,
  `Computability.castObliqueDecisionTree`,
  `Computability.AlgebraicDecisionTree.ofObliqueDecisionTree`,
  `Computability.decidableInAlgebraicPolyTime_real_unitBall`,
  `Computability.not_exists_worstCaseSteps_eq_zero_real_nonneg`: polynomial-time algebraic decision
  tree families, Boolean closure, oblique hyperplane embeddings, and complexity witnesses.
-/

public section

universe u v

namespace Computability

/-- Syntactic polynomial expression over variable index type `ι` with rational literals and ring
operations. -/
inductive AlgExpr (ι : Type*) where
  /-- Coordinate variable read $x_i$ for an index $i \in \iota$. -/
  | var : ι → AlgExpr ι
  /-- Rational constant literal $q \in \mathbb{Q}$. -/
  | ratCast : ℚ → AlgExpr ι
  /-- Formal unary negation $-e$. -/
  | neg : AlgExpr ι → AlgExpr ι
  /-- Formal binary sum $e_1 + e_2$. -/
  | add : AlgExpr ι → AlgExpr ι → AlgExpr ι
  /-- Formal binary difference $e_1 - e_2$. -/
  | sub : AlgExpr ι → AlgExpr ι → AlgExpr ι
  /-- Formal binary product $e_1 \cdot e_2$. -/
  | mul : AlgExpr ι → AlgExpr ι → AlgExpr ι

namespace AlgExpr

section SyntaxCostAndDet
variable {ι : Type*}
/-- Zero literal `ratCast 0` on `AlgExpr ι`. -/
instance instZero : Zero (AlgExpr ι) := ⟨.ratCast 0⟩

/-- Unit literal `ratCast 1` on `AlgExpr ι`. -/
instance instOne : One (AlgExpr ι) := ⟨.ratCast 1⟩

/-- Inhabited instance on `AlgExpr ι` defaulting to `0`. -/
instance instInhabited : Inhabited (AlgExpr ι) := ⟨0⟩

/-- `AlgExpr ι` is nontrivial since `0` and `1` have distinct rational payloads. -/
instance instNontrivial : Nontrivial (AlgExpr ι) :=
  ⟨⟨0, 1, fun h ↦ by injection h with hq; exact zero_ne_one hq⟩⟩

/-- Formal unary negation instance on `AlgExpr ι`. -/
instance instNeg : Neg (AlgExpr ι) := ⟨.neg⟩

/-- Formal addition instance on `AlgExpr ι`. -/
instance instAdd : Add (AlgExpr ι) := ⟨.add⟩

/-- Formal subtraction instance on `AlgExpr ι`. -/
instance instSub : Sub (AlgExpr ι) := ⟨.sub⟩

/-- Formal multiplication instance on `AlgExpr ι`. -/
instance instMul : Mul (AlgExpr ι) := ⟨.mul⟩

/-- Natural-number cast `n ↦ ratCast (n : ℚ)` on `AlgExpr ι`. -/
instance instNatCast : NatCast (AlgExpr ι) := ⟨fun n ↦ .ratCast (n : ℚ)⟩

/-- Integer cast `z ↦ ratCast (z : ℚ)` on `AlgExpr ι`. -/
instance instIntCast : IntCast (AlgExpr ι) := ⟨fun z ↦ .ratCast (z : ℚ)⟩

/-- Rational cast `q ↦ ratCast q` on `AlgExpr ι`. -/
instance instRatCast : RatCast (AlgExpr ι) := ⟨.ratCast⟩

lemma zero_def : (0 : AlgExpr ι) = .ratCast 0 := rfl

lemma one_def : (1 : AlgExpr ι) = .ratCast 1 := rfl

lemma neg_def (a : AlgExpr ι) : -a = a.neg := rfl

lemma add_def (a b : AlgExpr ι) : a + b = a.add b := rfl

lemma sub_def (a b : AlgExpr ι) : a - b = a.sub b := rfl

lemma mul_def (a b : AlgExpr ι) : a * b = a.mul b := rfl

lemma natCast_def (n : ℕ) : (n : AlgExpr ι) = .ratCast (n : ℚ) := rfl

lemma intCast_def (z : ℤ) : (z : AlgExpr ι) = .ratCast (z : ℚ) := rfl

lemma ratCast_def (q : ℚ) : (q : AlgExpr ι) = .ratCast q := rfl

@[grind =] lemma ratCast_eq (q : ℚ) : (AlgExpr.ratCast q : AlgExpr ι) = (q : AlgExpr ι) := rfl

@[grind =] lemma neg_eq (a : AlgExpr ι) : a.neg = -a := rfl

@[grind =] lemma add_eq (a b : AlgExpr ι) : a.add b = a + b := rfl

@[grind =] lemma sub_eq (a b : AlgExpr ι) : a.sub b = a - b := rfl

@[grind =] lemma mul_eq (a b : AlgExpr ι) : a.mul b = a * b := rfl

/-- Syntactic arithmetic operation count of `e : AlgExpr ι`, charging `1` per leaf or gate. -/
@[expose] def arithOps : AlgExpr ι → ℕ
  | .var _ | .ratCast _ => 1
  | .neg a => a.arithOps + 1
  | .add a b | .sub a b | .mul a b => a.arithOps + b.arithOps + 1

@[simp, grind =] lemma arithOps_var (i : ι) : (var i).arithOps = 1 := rfl

@[simp, grind =]
lemma arithOps_mk_ratCast (q : ℚ) : (AlgExpr.ratCast q : AlgExpr ι).arithOps = 1 := rfl

@[simp, grind =] lemma arithOps_ratCast (q : ℚ) : (q : AlgExpr ι).arithOps = 1 := rfl

@[simp, grind =] lemma arithOps_zero : (0 : AlgExpr ι).arithOps = 1 := rfl

@[simp, grind =] lemma arithOps_one : (1 : AlgExpr ι).arithOps = 1 := rfl

@[simp, grind =] lemma arithOps_natCast (n : ℕ) : (n : AlgExpr ι).arithOps = 1 := rfl

@[simp, grind =] lemma arithOps_intCast (z : ℤ) : (z : AlgExpr ι).arithOps = 1 := rfl

@[simp, grind =] lemma arithOps_mk_neg (a : AlgExpr ι) : a.neg.arithOps = a.arithOps + 1 := rfl

@[simp, grind =] lemma arithOps_neg (a : AlgExpr ι) : (-a).arithOps = a.arithOps + 1 := rfl

@[simp, grind =]
lemma arithOps_mk_add (a b : AlgExpr ι) : (a.add b).arithOps = a.arithOps + b.arithOps + 1 := rfl

@[simp, grind =]
lemma arithOps_add (a b : AlgExpr ι) : (a + b).arithOps = a.arithOps + b.arithOps + 1 := rfl

@[simp, grind =]
lemma arithOps_mk_sub (a b : AlgExpr ι) : (a.sub b).arithOps = a.arithOps + b.arithOps + 1 := rfl

@[simp, grind =]
lemma arithOps_sub (a b : AlgExpr ι) : (a - b).arithOps = a.arithOps + b.arithOps + 1 := rfl

@[simp, grind =]
lemma arithOps_mk_mul (a b : AlgExpr ι) : (a.mul b).arithOps = a.arithOps + b.arithOps + 1 := rfl

@[simp, grind =]
lemma arithOps_mul (a b : AlgExpr ι) : (a * b).arithOps = a.arithOps + b.arithOps + 1 := rfl

/-- Every syntactic algebraic expression incurs at least `1` arithmetic operation. -/
theorem arithOps_pos (e : AlgExpr ι) : 1 ≤ e.arithOps := by
  cases e <;> simp only [arithOps_var, arithOps_mk_ratCast, arithOps_mk_neg, arithOps_mk_add,
    arithOps_mk_sub, arithOps_mk_mul] <;> omega

/-- Syntactic total-degree upper bound of `e : AlgExpr ι`. -/
@[expose] def degreeBound : AlgExpr ι → ℕ
  | .var _ => 1
  | .ratCast _ => 0
  | .neg a => a.degreeBound
  | .add a b | .sub a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound + b.degreeBound

@[simp, grind =] lemma degreeBound_var (i : ι) : (var i).degreeBound = 1 := rfl

@[simp, grind =] lemma degreeBound_mk_ratCast (q : ℚ) :
    (AlgExpr.ratCast q : AlgExpr ι).degreeBound = 0 := rfl

@[simp, grind =] lemma degreeBound_ratCast (q : ℚ) : (q : AlgExpr ι).degreeBound = 0 := rfl

@[simp, grind =] lemma degreeBound_zero : (0 : AlgExpr ι).degreeBound = 0 := rfl

@[simp, grind =] lemma degreeBound_one : (1 : AlgExpr ι).degreeBound = 0 := rfl

@[simp, grind =] lemma degreeBound_natCast (n : ℕ) : (n : AlgExpr ι).degreeBound = 0 := rfl

@[simp, grind =] lemma degreeBound_intCast (z : ℤ) : (z : AlgExpr ι).degreeBound = 0 := rfl

@[simp, grind =] lemma degreeBound_mk_neg (a : AlgExpr ι) : a.neg.degreeBound = a.degreeBound := rfl

@[simp, grind =] lemma degreeBound_neg (a : AlgExpr ι) : (-a).degreeBound = a.degreeBound := rfl

@[simp, grind =] lemma degreeBound_mk_add (a b : AlgExpr ι) :
    (a.add b).degreeBound = max a.degreeBound b.degreeBound := rfl

@[simp, grind =] lemma degreeBound_add (a b : AlgExpr ι) :
    (a + b).degreeBound = max a.degreeBound b.degreeBound := rfl

@[simp, grind =] lemma degreeBound_mk_sub (a b : AlgExpr ι) :
    (a.sub b).degreeBound = max a.degreeBound b.degreeBound := rfl

@[simp, grind =] lemma degreeBound_sub (a b : AlgExpr ι) :
    (a - b).degreeBound = max a.degreeBound b.degreeBound := rfl

@[simp, grind =] lemma degreeBound_mk_mul (a b : AlgExpr ι) :
    (a.mul b).degreeBound = a.degreeBound + b.degreeBound := rfl

@[simp, grind =] lemma degreeBound_mul (a b : AlgExpr ι) :
    (a * b).degreeBound = a.degreeBound + b.degreeBound := rfl

/-- The syntactic total-degree bound never exceeds the arithmetic operation count. -/
theorem degreeBound_le_arithOps (e : AlgExpr ι) : e.degreeBound ≤ e.arithOps := by
  induction e <;> simp only [degreeBound_var, degreeBound_mk_ratCast, degreeBound_mk_neg,
    degreeBound_mk_add, degreeBound_mk_sub, degreeBound_mk_mul, arithOps_var, arithOps_mk_ratCast,
    arithOps_mk_neg, arithOps_mk_add, arithOps_mk_sub, arithOps_mk_mul]
  all_goals omega

/-- Syntactic right-associated sum of `f : Fin m → AlgExpr ι` with base `0` at `m = 0`. -/
@[expose] def sumFin : ∀ {m : ℕ}, (Fin m → AlgExpr ι) → AlgExpr ι
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i ↦ f i.succ)

@[simp, grind =] lemma sumFin_zero (f : Fin 0 → AlgExpr ι) : sumFin f = 0 := rfl

@[simp, grind =] lemma sumFin_succ {m : ℕ} (f : Fin (m + 1) → AlgExpr ι) :
    sumFin f = f 0 + sumFin (fun i ↦ f i.succ) := rfl

/-- Exact operation-count formula `(sumFin f).arithOps = 1 + ∑ i, ((f i).arithOps + 1)`. -/
theorem arithOps_sumFin {m : ℕ} (f : Fin m → AlgExpr ι) :
    (sumFin f).arithOps = 1 + ∑ i : Fin m, ((f i).arithOps + 1) := by
  induction m with
  | zero => simp
  | succ _ ih => rw [sumFin_succ, arithOps_add, ih, Fin.sum_univ_succ]; omega

/-- Uniform operation-count bound `(sumFin f).arithOps ≤ 1 + m * (B + 1)`. -/
theorem arithOps_sumFin_le {m B : ℕ} {f : Fin m → AlgExpr ι} (hB : ∀ i, (f i).arithOps ≤ B) :
    (sumFin f).arithOps ≤ 1 + m * (B + 1) := by
  rw [arithOps_sumFin]
  have hsum : ∑ i : Fin m, ((f i).arithOps + 1) ≤ ∑ _i : Fin m, (B + 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (hB i) 1
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.add_le_add_iff_left] using hsum

/-- If every summand `f i` has syntactic degree bound at most `D`, so does `sumFin f`. -/
theorem degreeBound_sumFin_le {m D : ℕ} {f : Fin m → AlgExpr ι} (hD : ∀ i, (f i).degreeBound ≤ D) :
    (sumFin f).degreeBound ≤ D := by
  induction m with
  | zero => simp
  | succ _ ih => rw [sumFin_succ, degreeBound_add]; exact max_le (hD 0) (ih fun i ↦ hD i.succ)

/-- Syntactic `m × m` matrix determinant expression built by Laplace expansion along row `0`. -/
@[expose] def det : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) (AlgExpr ι) → AlgExpr ι
  | 0, _ => 1
  | _ + 1, M => sumFin fun j ↦
      (if Even (j : ℕ) then 1 else -1) * M 0 j * det (M.submatrix Fin.succ j.succAbove)

@[simp, grind =] lemma det_zero (M : Matrix (Fin 0) (Fin 0) (AlgExpr ι)) : det M = 1 := rfl

@[simp, grind =] lemma det_succ {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgExpr ι)) :
    det M = sumFin fun j ↦
      (if Even (j : ℕ) then 1 else -1) * M 0 j * det (M.submatrix Fin.succ j.succAbove) := rfl

/-- Recursive upper bound on `(det M).arithOps` depending only on `m` and entry bound `B`. -/
@[expose] def detOpsBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, B => 1 + (m + 1) * (B + detOpsBound m B + 5)

@[simp, grind =] lemma detOpsBound_zero (B : ℕ) : detOpsBound 0 B = 1 := rfl

@[simp, grind =] lemma detOpsBound_succ (m B : ℕ) :
    detOpsBound (m + 1) B = 1 + (m + 1) * (B + detOpsBound m B + 5) := rfl

/-- Uniform operation-count bound `(AlgExpr.det M).arithOps ≤ detOpsBound m B`. -/
theorem arithOps_det_le {m B : ℕ} {M : Matrix (Fin m) (Fin m) (AlgExpr ι)}
    (hB : ∀ i j, (M i j).arithOps ≤ B) : (det M).arithOps ≤ detOpsBound m B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [det_succ, detOpsBound_succ]; refine arithOps_sumFin_le fun j ↦ ?_
    have hsign : ((if Even (j : ℕ) then (1 : AlgExpr ι) else -1)).arithOps ≤ 2 := by
      split_ifs <;> simp
    have hminor : (det (M.submatrix Fin.succ j.succAbove)).arithOps ≤ detOpsBound m B :=
      ih fun r c ↦ hB r.succ (j.succAbove c)
    have h0j : (M 0 j).arithOps ≤ B := hB 0 j
    simp only [arithOps_mul]; omega

/-- If every entry of `M` has syntactic degree bound at most `D`, `(det M).degreeBound ≤ m * D`. -/
theorem degreeBound_det_le {m D : ℕ} {M : Matrix (Fin m) (Fin m) (AlgExpr ι)}
    (hD : ∀ i j, (M i j).degreeBound ≤ D) : (det M).degreeBound ≤ m * D := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [det_succ]
    refine degreeBound_sumFin_le fun j ↦ ?_
    have hsign : ((if Even (j : ℕ) then (1 : AlgExpr ι) else -1)).degreeBound = 0 := by
      split_ifs <;> simp
    rw [degreeBound_mul, degreeBound_mul, hsign, zero_add, Nat.succ_mul, Nat.add_comm (m * D) D]
    exact Nat.add_le_add (hD 0 j) (ih fun r c ↦ hD r.succ (j.succAbove c))
end SyntaxCostAndDet

section Eval
variable {ι R : Type*} [Field R]

/-- Evaluate `e : AlgExpr ι` at `x : ι → R` over any field `R`, casting rationals via `(q : R)`. -/
@[expose] def eval (x : ι → R) : AlgExpr ι → R
  | .var i => x i
  | .ratCast q => (q : R)
  | .neg a => -(eval x a)
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .mul a b => eval x a * eval x b

@[simp, grind =] lemma eval_var (i : ι) (x : ι → R) : (var i).eval x = x i := rfl

@[simp, grind =]
lemma eval_mk_ratCast (q : ℚ) (x : ι → R) : (AlgExpr.ratCast q).eval x = (q : R) := rfl

@[simp, grind =] lemma eval_ratCast (q : ℚ) (x : ι → R) : (q : AlgExpr ι).eval x = (q : R) := rfl

@[simp, grind =] lemma eval_zero (x : ι → R) : (0 : AlgExpr ι).eval x = 0 := Rat.cast_zero

@[simp, grind =] lemma eval_one (x : ι → R) : (1 : AlgExpr ι).eval x = 1 := Rat.cast_one

@[simp, grind =]
lemma eval_natCast (n : ℕ) (x : ι → R) : (n : AlgExpr ι).eval x = (n : R) := Rat.cast_natCast n

@[simp, grind =]
lemma eval_intCast (z : ℤ) (x : ι → R) : (z : AlgExpr ι).eval x = (z : R) := Rat.cast_intCast z

@[simp, grind =] lemma eval_mk_neg (a : AlgExpr ι) (x : ι → R) : a.neg.eval x = -(a.eval x) := rfl

@[simp, grind =] lemma eval_neg (a : AlgExpr ι) (x : ι → R) : (-a).eval x = -(a.eval x) := rfl

@[simp, grind =]
lemma eval_mk_add (a b : AlgExpr ι) (x : ι → R) : (a.add b).eval x = a.eval x + b.eval x := rfl

@[simp, grind =]
lemma eval_add (a b : AlgExpr ι) (x : ι → R) : (a + b).eval x = a.eval x + b.eval x := rfl

@[simp, grind =]
lemma eval_mk_sub (a b : AlgExpr ι) (x : ι → R) : (a.sub b).eval x = a.eval x - b.eval x := rfl

@[simp, grind =]
lemma eval_sub (a b : AlgExpr ι) (x : ι → R) : (a - b).eval x = a.eval x - b.eval x := rfl

@[simp, grind =]
lemma eval_mk_mul (a b : AlgExpr ι) (x : ι → R) : (a.mul b).eval x = a.eval x * b.eval x := rfl

@[simp, grind =]
lemma eval_mul (a b : AlgExpr ι) (x : ι → R) : (a * b).eval x = a.eval x * b.eval x := rfl

/-- Evaluating `AlgExpr.sumFin f` at `x : ι → R` computes `∑ i : Fin m, (f i).eval x`. -/
@[simp, grind =] theorem eval_sumFin (x : ι → R) {m : ℕ} (f : Fin m → AlgExpr ι) :
    (sumFin f).eval x = ∑ i : Fin m, (f i).eval x := by
  induction m with
  | zero => simp
  | succ _ ih => rw [sumFin_succ, eval_add, ih, Fin.sum_univ_succ]

/-- Evaluating `AlgExpr.det M` at `x : ι → R` over any field `R` agrees with `Matrix.det`. -/
@[simp, grind =]
theorem eval_det (x : ι → R) {m : ℕ} (M : Matrix (Fin m) (Fin m) (AlgExpr ι)) :
    (det M).eval x = (M.map (eval x)).det := by
  induction m with
  | zero => simp
  | succ _ ih =>
    rw [det_succ, eval_sumFin, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_mul, ih, Matrix.submatrix_map]; congr 2
    by_cases hj : Even (j : ℕ)
    · simp [hj, hj.neg_one_pow]
    · simp [hj, (Nat.not_even_iff_odd.mp hj).neg_one_pow]
end Eval
end AlgExpr

/-- Finite deterministic algebraic decision/computation tree over input index type `ι` and output
type `α`, branching on `e.eval x = 0` (`branchZero`) and `0 ≤ e.eval x` (`branchNonneg`). -/
inductive AlgebraicDecisionTree (ι : Type u) (α : Type v) : Type (max u v) where
  /-- Return leaf label `a : α` with zero arithmetic or comparison cost. -/
  | leaf : α → AlgebraicDecisionTree ι α
  /-- Evaluate `e : AlgExpr ι` and route to the first child if `e.eval x = 0`, else the second. -/
  | branchZero :
      AlgExpr ι → AlgebraicDecisionTree ι α → AlgebraicDecisionTree ι α → AlgebraicDecisionTree ι α
  /-- Evaluate `e : AlgExpr ι` and route to the first child if `0 ≤ e.eval x`, else the second. -/
  | branchNonneg :
      AlgExpr ι → AlgebraicDecisionTree ι α → AlgebraicDecisionTree ι α → AlgebraicDecisionTree ι α

namespace AlgebraicDecisionTree

section StructuralMetricsAndMonad
variable {ι α β γ : Type*}

/-- Worst-case arithmetic-plus-comparison step complexity of `t : AlgebraicDecisionTree ι α`. -/
@[expose] def worstCaseSteps : AlgebraicDecisionTree ι α → ℕ
  | .leaf _ => 0
  | .branchZero e t₁ t₂ | .branchNonneg e t₁ t₂ =>
    e.arithOps + 1 + max t₁.worstCaseSteps t₂.worstCaseSteps

@[simp, grind =]
lemma worstCaseSteps_leaf (a : α) : (leaf a : AlgebraicDecisionTree ι α).worstCaseSteps = 0 := rfl

@[simp, grind =]
lemma worstCaseSteps_branchZero (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α) :
    (branchZero e t₁ t₂).worstCaseSteps =
      e.arithOps + 1 + max t₁.worstCaseSteps t₂.worstCaseSteps := rfl

@[simp, grind =]
lemma worstCaseSteps_branchNonneg (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α) :
    (branchNonneg e t₁ t₂).worstCaseSteps =
      e.arithOps + 1 + max t₁.worstCaseSteps t₂.worstCaseSteps := rfl

/-- Syntactic branching depth of `t : AlgebraicDecisionTree ι α`. -/
@[expose] def depth : AlgebraicDecisionTree ι α → ℕ
  | .leaf _ => 0
  | .branchZero _ t₁ t₂ | .branchNonneg _ t₁ t₂ => 1 + max t₁.depth t₂.depth

@[simp, grind =] lemma depth_leaf (a : α) : (leaf a : AlgebraicDecisionTree ι α).depth = 0 := rfl

@[simp, grind =] lemma depth_branchZero (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α) :
    (branchZero e t₁ t₂).depth = 1 + max t₁.depth t₂.depth := rfl

@[simp, grind =] lemma depth_branchNonneg (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α) :
    (branchNonneg e t₁ t₂).depth = 1 + max t₁.depth t₂.depth := rfl

/-- Twice the branching depth of `t` is bounded above by `t.worstCaseSteps`. -/
theorem two_mul_depth_le_worstCaseSteps (t : AlgebraicDecisionTree ι α) :
    2 * t.depth ≤ t.worstCaseSteps := by
  induction t with
  | leaf _ => simp
  | branchZero e _ _ ih₁ ih₂ | branchNonneg e _ _ ih₁ ih₂ =>
    have he := e.arithOps_pos
    simp only [depth_branchZero, worstCaseSteps_branchZero, depth_branchNonneg,
      worstCaseSteps_branchNonneg]; omega

/-- The branching depth of `t` never exceeds its worst-case step complexity. -/
theorem depth_le_worstCaseSteps (t : AlgebraicDecisionTree ι α) : t.depth ≤ t.worstCaseSteps := by
  have h := t.two_mul_depth_le_worstCaseSteps; omega

/-- An algebraic decision tree has zero worst-case step cost if and only if it is a single leaf. -/
theorem worstCaseSteps_eq_zero_iff (t : AlgebraicDecisionTree ι α) :
    t.worstCaseSteps = 0 ↔ ∃ a : α, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩
  | branchZero e _ _ | branchNonneg e _ _ =>
    have he := e.arithOps_pos
    simp only [worstCaseSteps_branchZero, worstCaseSteps_branchNonneg, reduceCtorEq, exists_false,
      iff_false]; omega

/-- Functorial post-composition of leaf labels in an algebraic decision tree. -/
@[expose] def map (f : α → β) : AlgebraicDecisionTree ι α → AlgebraicDecisionTree ι β
  | .leaf a => .leaf (f a)
  | .branchZero e t₁ t₂ => .branchZero e (t₁.map f) (t₂.map f)
  | .branchNonneg e t₁ t₂ => .branchNonneg e (t₁.map f) (t₂.map f)

@[simp, grind =]
lemma map_leaf (f : α → β) (a : α) : (leaf a : AlgebraicDecisionTree ι α).map f = leaf (f a) := rfl

@[simp, grind =]
lemma map_branchZero (f : α → β) (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α) :
    (branchZero e t₁ t₂).map f = branchZero e (t₁.map f) (t₂.map f) := rfl

@[simp, grind =]
lemma map_branchNonneg (f : α → β) (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α) :
    (branchNonneg e t₁ t₂).map f = branchNonneg e (t₁.map f) (t₂.map f) := rfl

@[simp, grind =] theorem map_id (t : AlgebraicDecisionTree ι α) : t.map id = t := by
  induction t <;> simp_all

theorem map_comp (g : β → γ) (f : α → β) (t : AlgebraicDecisionTree ι α) :
    (t.map f).map g = t.map (g ∘ f) := by induction t <;> simp_all

@[simp, grind =] theorem worstCaseSteps_map (f : α → β) (t : AlgebraicDecisionTree ι α) :
    (t.map f).worstCaseSteps = t.worstCaseSteps := by induction t <;> simp_all

@[simp, grind =] theorem depth_map (f : α → β) (t : AlgebraicDecisionTree ι α) :
    (t.map f).depth = t.depth := by induction t <;> simp_all

/-- Monadic sequential composition on `AlgebraicDecisionTree`, grafting `k a` at each `leaf a`. -/
@[expose]
def bind : AlgebraicDecisionTree ι α → (α → AlgebraicDecisionTree ι β) → AlgebraicDecisionTree ι β
  | .leaf a, k => k a
  | .branchZero e t₁ t₂, k => .branchZero e (t₁.bind k) (t₂.bind k)
  | .branchNonneg e t₁ t₂, k => .branchNonneg e (t₁.bind k) (t₂.bind k)

@[simp, grind =] lemma leaf_bind (a : α) (k : α → AlgebraicDecisionTree ι β) :
    (leaf a : AlgebraicDecisionTree ι α).bind k = k a := rfl

@[simp, grind =] lemma branchZero_bind (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α)
    (k : α → AlgebraicDecisionTree ι β) :
    (branchZero e t₁ t₂).bind k = branchZero e (t₁.bind k) (t₂.bind k) := rfl

@[simp, grind =] lemma branchNonneg_bind (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α)
    (k : α → AlgebraicDecisionTree ι β) :
    (branchNonneg e t₁ t₂).bind k = branchNonneg e (t₁.bind k) (t₂.bind k) := rfl

@[simp, grind =] theorem bind_leaf (t : AlgebraicDecisionTree ι α) : t.bind leaf = t := by
  induction t <;> simp_all

@[simp, grind =] theorem bind_assoc (t : AlgebraicDecisionTree ι α)
    (k : α → AlgebraicDecisionTree ι β) (h : β → AlgebraicDecisionTree ι γ) :
    (t.bind k).bind h = t.bind (fun a ↦ (k a).bind h) := by induction t <;> simp_all

theorem map_eq_bind (f : α → β) (t : AlgebraicDecisionTree ι α) :
    t.map f = t.bind (fun a ↦ .leaf (f a)) := by induction t <;> simp_all

/-- Uniform continuation bound `(t.bind k).worstCaseSteps ≤ t.worstCaseSteps + B`. -/
theorem worstCaseSteps_bind_le {t : AlgebraicDecisionTree ι α}
    {k : α → AlgebraicDecisionTree ι β} {B : ℕ} (h : ∀ a, (k a).worstCaseSteps ≤ B) :
    (t.bind k).worstCaseSteps ≤ t.worstCaseSteps + B := by
  induction t with
  | leaf a => simpa using h a
  | branchZero _ _ _ ih₁ ih₂ | branchNonneg _ _ _ ih₁ ih₂ =>
    simp only [branchZero_bind, worstCaseSteps_branchZero, branchNonneg_bind,
      worstCaseSteps_branchNonneg]; omega
end StructuralMetricsAndMonad

/-- Monad structure on `AlgebraicDecisionTree.{u, max u v} ι` induced by `leaf`, `bind`, and
`map`. -/
instance instMonad {ι : Type u} : Monad (AlgebraicDecisionTree.{u, max u v} ι) where
  pure := AlgebraicDecisionTree.leaf
  bind := AlgebraicDecisionTree.bind
  map := AlgebraicDecisionTree.map

/-- Lawful monad instance for `AlgebraicDecisionTree.{u, max u v} ι`. -/
instance instLawfulMonad {ι : Type u} : LawfulMonad (AlgebraicDecisionTree.{u, max u v} ι) :=
  LawfulMonad.mk' (id_map := AlgebraicDecisionTree.map_id)
    (pure_bind := AlgebraicDecisionTree.leaf_bind) (bind_assoc := AlgebraicDecisionTree.bind_assoc)
    (bind_pure_comp := fun f t ↦ (AlgebraicDecisionTree.map_eq_bind f t).symm)

section ComparisonsAndLoops
variable {ι : Type*}

/-- Depth-`1` algebraic decision tree testing `a.eval x = b.eval x` via `branchZero (a - b)`. -/
@[expose] def testEq (a b : AlgExpr ι) : AlgebraicDecisionTree ι Bool :=
  .branchZero (a - b) (.leaf true) (.leaf false)

lemma testEq_def (a b : AlgExpr ι) : testEq a b = .branchZero (a - b) (.leaf true) (.leaf false) :=
  rfl

@[simp, grind =] lemma worstCaseSteps_testEq (a b : AlgExpr ι) :
    (testEq a b).worstCaseSteps = a.arithOps + b.arithOps + 2 := by simp [testEq_def]

/-- Depth-`1` algebraic decision tree testing `a.eval x ≤ b.eval x` via `branchNonneg (b - a)`. -/
@[expose] def testLe (a b : AlgExpr ι) : AlgebraicDecisionTree ι Bool :=
  .branchNonneg (b - a) (.leaf true) (.leaf false)

lemma testLe_def (a b : AlgExpr ι) :
    testLe a b = .branchNonneg (b - a) (.leaf true) (.leaf false) := rfl

@[simp, grind =] lemma worstCaseSteps_testLe (a b : AlgExpr ι) :
    (testLe a b).worstCaseSteps = a.arithOps + b.arithOps + 2 := by simp [testLe_def]; omega

/-- Depth-`1` algebraic decision tree testing `a.eval x < b.eval x` via `branchNonneg (a - b)`. -/
@[expose] def testLt (a b : AlgExpr ι) : AlgebraicDecisionTree ι Bool :=
  .branchNonneg (a - b) (.leaf false) (.leaf true)

lemma testLt_def (a b : AlgExpr ι) :
    testLt a b = .branchNonneg (a - b) (.leaf false) (.leaf true) := rfl

@[simp, grind =] lemma worstCaseSteps_testLt (a b : AlgExpr ι) :
    (testLt a b).worstCaseSteps = a.arithOps + b.arithOps + 2 := by simp [testLt_def]

/-- Depth-`1` algebraic decision tree testing `0 < e.eval x` via `branchNonneg (-e)`. -/
@[expose] def testPos (e : AlgExpr ι) : AlgebraicDecisionTree ι Bool :=
  .branchNonneg (-e) (.leaf false) (.leaf true)

lemma testPos_def (e : AlgExpr ι) : testPos e = .branchNonneg (-e) (.leaf false) (.leaf true) := rfl

@[simp, grind =] lemma worstCaseSteps_testPos (e : AlgExpr ι) :
    (testPos e).worstCaseSteps = e.arithOps + 2 := by simp [testPos_def]

/-- Boolean negation of a `Bool`-valued algebraic decision tree at zero step overhead. -/
@[expose]
def notTree (t : AlgebraicDecisionTree ι Bool) : AlgebraicDecisionTree ι Bool := t.map (!·)

lemma notTree_def (t : AlgebraicDecisionTree ι Bool) : notTree t = t.map (!·) := rfl

@[simp, grind =] lemma worstCaseSteps_notTree (t : AlgebraicDecisionTree ι Bool) :
    (notTree t).worstCaseSteps = t.worstCaseSteps := worstCaseSteps_map (!·) t

/-- Short-circuit Boolean conjunction of two `Bool`-valued algebraic decision trees. -/
@[expose] def andTree (t₁ t₂ : AlgebraicDecisionTree ι Bool) : AlgebraicDecisionTree ι Bool :=
  t₁.bind fun b ↦ if b then t₂ else .leaf false

lemma andTree_def (t₁ t₂ : AlgebraicDecisionTree ι Bool) :
    andTree t₁ t₂ = t₁.bind fun b ↦ if b then t₂ else .leaf false := rfl

/-- Additive worst-case step bound for `AlgebraicDecisionTree.andTree`. -/
theorem worstCaseSteps_andTree_le (t₁ t₂ : AlgebraicDecisionTree ι Bool) :
    (andTree t₁ t₂).worstCaseSteps ≤ t₁.worstCaseSteps + t₂.worstCaseSteps :=
  worstCaseSteps_bind_le fun b ↦ by cases b <;> simp

/-- Short-circuit Boolean disjunction of two `Bool`-valued algebraic decision trees. -/
@[expose] def orTree (t₁ t₂ : AlgebraicDecisionTree ι Bool) : AlgebraicDecisionTree ι Bool :=
  t₁.bind fun b ↦ if b then .leaf true else t₂

lemma orTree_def (t₁ t₂ : AlgebraicDecisionTree ι Bool) :
    orTree t₁ t₂ = t₁.bind fun b ↦ if b then .leaf true else t₂ := rfl

/-- Additive worst-case step bound for `AlgebraicDecisionTree.orTree`. -/
theorem worstCaseSteps_orTree_le (t₁ t₂ : AlgebraicDecisionTree ι Bool) :
    (orTree t₁ t₂).worstCaseSteps ≤ t₁.worstCaseSteps + t₂.worstCaseSteps :=
  worstCaseSteps_bind_le fun b ↦ by cases b <;> simp

/-- Bounded universal conjunction over `Fin n` for a family of `Bool` decision trees `p`. -/
@[expose]
def allFin : ∀ (n : ℕ), (Fin n → AlgebraicDecisionTree ι Bool) → AlgebraicDecisionTree ι Bool
  | 0, _ => .leaf true
  | n + 1, p => andTree (p 0) (allFin n (fun i ↦ p i.succ))

@[simp, grind =]
lemma allFin_zero (p : Fin 0 → AlgebraicDecisionTree ι Bool) : allFin 0 p = .leaf true := rfl

@[simp, grind =] lemma allFin_succ (n : ℕ) (p : Fin (n + 1) → AlgebraicDecisionTree ι Bool) :
    allFin (n + 1) p = andTree (p 0) (allFin n (fun i ↦ p i.succ)) := rfl

/-- Uniform step bound `(allFin n p).worstCaseSteps ≤ n * B` under `(p i).worstCaseSteps ≤ B`. -/
theorem worstCaseSteps_allFin_le {n B : ℕ} {p : Fin n → AlgebraicDecisionTree ι Bool}
    (h : ∀ i, (p i).worstCaseSteps ≤ B) : (allFin n p).worstCaseSteps ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allFin_succ, Nat.succ_mul, Nat.add_comm (n * B) B]
    exact (worstCaseSteps_andTree_le _ _).trans (Nat.add_le_add (h 0) (ih fun i ↦ h i.succ))

/-- Bounded existential disjunction over `Fin n` for a family of `Bool` decision trees `p`. -/
@[expose]
def anyFin : ∀ (n : ℕ), (Fin n → AlgebraicDecisionTree ι Bool) → AlgebraicDecisionTree ι Bool
  | 0, _ => .leaf false
  | n + 1, p => orTree (p 0) (anyFin n (fun i ↦ p i.succ))

@[simp, grind =]
lemma anyFin_zero (p : Fin 0 → AlgebraicDecisionTree ι Bool) : anyFin 0 p = .leaf false := rfl

@[simp, grind =] lemma anyFin_succ (n : ℕ) (p : Fin (n + 1) → AlgebraicDecisionTree ι Bool) :
    anyFin (n + 1) p = orTree (p 0) (anyFin n (fun i ↦ p i.succ)) := rfl

/-- Uniform step bound `(anyFin n p).worstCaseSteps ≤ n * B` under `(p i).worstCaseSteps ≤ B`. -/
theorem worstCaseSteps_anyFin_le {n B : ℕ} {p : Fin n → AlgebraicDecisionTree ι Bool}
    (h : ∀ i, (p i).worstCaseSteps ≤ B) : (anyFin n p).worstCaseSteps ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [anyFin_succ, Nat.succ_mul, Nat.add_comm (n * B) B]
    exact (worstCaseSteps_orTree_le _ _).trans (Nat.add_le_add (h 0) (ih fun i ↦ h i.succ))

/-- Bounded sequential search over `Fin n`, returning `some i` for the least witness `i` with
`(p i).eval x = true`, or `none` if all `p i` evaluate to `false`. -/
@[expose] def findFin :
    ∀ (n : ℕ), (Fin n → AlgebraicDecisionTree ι Bool) → AlgebraicDecisionTree ι (Option (Fin n))
  | 0, _ => .leaf none
  | n + 1, p =>
    (p 0).bind fun b ↦
      if b then .leaf (some 0) else (findFin n (fun i ↦ p i.succ)).map (Option.map Fin.succ)

@[simp, grind =]
lemma findFin_zero (p : Fin 0 → AlgebraicDecisionTree ι Bool) : findFin 0 p = .leaf none := rfl

@[simp, grind =] lemma findFin_succ (n : ℕ) (p : Fin (n + 1) → AlgebraicDecisionTree ι Bool) :
    findFin (n + 1) p = (p 0).bind fun b ↦
      if b then .leaf (some 0)
      else (findFin n (fun i ↦ p i.succ)).map (Option.map Fin.succ) := rfl

/-- Uniform step bound `(findFin n p).worstCaseSteps ≤ n * B` under `(p i).worstCaseSteps ≤ B`. -/
theorem worstCaseSteps_findFin_le {n B : ℕ} {p : Fin n → AlgebraicDecisionTree ι Bool}
    (h : ∀ i, (p i).worstCaseSteps ≤ B) : (findFin n p).worstCaseSteps ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [findFin_succ, Nat.succ_mul, Nat.add_comm (n * B) B]
    refine (worstCaseSteps_bind_le (B := n * B) ?_).trans (Nat.add_le_add_right (h 0) (n * B))
    rintro (_ | _)
    · simpa using ih fun i ↦ h i.succ
    · simp
end ComparisonsAndLoops

section EvalLinearOrder
variable {ι α β F : Type*} [Field F] [LinearOrder F]

/-- Deterministic path evaluation of `t : AlgebraicDecisionTree ι α` at `x : ι → F`. -/
@[expose] def eval (t : AlgebraicDecisionTree ι α) (x : ι → F) : α :=
  match t with
  | .leaf a => a
  | .branchZero e t₁ t₂ => if e.eval x = 0 then t₁.eval x else t₂.eval x
  | .branchNonneg e t₁ t₂ => if 0 ≤ e.eval x then t₁.eval x else t₂.eval x

@[simp, grind =]
lemma eval_leaf (a : α) (x : ι → F) : (leaf a : AlgebraicDecisionTree ι α).eval x = a := rfl

@[simp, grind =] lemma eval_branchZero (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α)
    (x : ι → F) : (branchZero e t₁ t₂).eval x = if e.eval x = 0 then t₁.eval x else t₂.eval x := rfl

@[simp, grind =] lemma eval_branchNonneg (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α)
    (x : ι → F) : (branchNonneg e t₁ t₂).eval x = if 0 ≤ e.eval x then t₁.eval x else t₂.eval x :=
  rfl

/-- Total arithmetic and comparison steps executed along the path followed by `x : ι → F` in `t`. -/
@[expose] def steps (t : AlgebraicDecisionTree ι α) (x : ι → F) : ℕ :=
  match t with
  | .leaf _ => 0
  | .branchZero e t₁ t₂ => e.arithOps + 1 + if e.eval x = 0 then t₁.steps x else t₂.steps x
  | .branchNonneg e t₁ t₂ => e.arithOps + 1 + if 0 ≤ e.eval x then t₁.steps x else t₂.steps x

@[simp, grind =]
lemma steps_leaf (a : α) (x : ι → F) : (leaf a : AlgebraicDecisionTree ι α).steps x = 0 := rfl

@[simp, grind =] lemma steps_branchZero (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α)
    (x : ι → F) : (branchZero e t₁ t₂).steps x =
      e.arithOps + 1 + if e.eval x = 0 then t₁.steps x else t₂.steps x := rfl

@[simp, grind =] lemma steps_branchNonneg (e : AlgExpr ι) (t₁ t₂ : AlgebraicDecisionTree ι α)
    (x : ι → F) : (branchNonneg e t₁ t₂).steps x =
      e.arithOps + 1 + if 0 ≤ e.eval x then t₁.steps x else t₂.steps x := rfl

/-- On every input `x : ι → F`, `t.steps x ≤ t.worstCaseSteps`. -/
theorem steps_le_worstCaseSteps (t : AlgebraicDecisionTree ι α) (x : ι → F) :
    t.steps x ≤ t.worstCaseSteps := by
  induction t with
  | leaf _ => exact le_rfl
  | branchZero _ _ _ ih₁ ih₂ | branchNonneg _ _ _ ih₁ ih₂ =>
    simp only [steps_branchZero, worstCaseSteps_branchZero, steps_branchNonneg,
      worstCaseSteps_branchNonneg]; split_ifs <;> omega

@[simp, grind =] theorem eval_map (f : α → β) (t : AlgebraicDecisionTree ι α) (x : ι → F) :
    (t.map f).eval x = f (t.eval x) := by
  induction t with
  | leaf _ => rfl
  | branchZero _ _ _ ih₁ ih₂ | branchNonneg _ _ _ ih₁ ih₂ =>
    simp only [map_branchZero, eval_branchZero, map_branchNonneg, eval_branchNonneg, ih₁, ih₂]
    split_ifs <;> rfl

@[simp, grind =] theorem steps_map (f : α → β) (t : AlgebraicDecisionTree ι α) (x : ι → F) :
    (t.map f).steps x = t.steps x := by induction t <;> simp_all

@[simp, grind =] theorem eval_bind (t : AlgebraicDecisionTree ι α)
    (k : α → AlgebraicDecisionTree ι β) (x : ι → F) :
    (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf _ => rfl
  | branchZero _ _ _ ih₁ ih₂ | branchNonneg _ _ _ ih₁ ih₂ =>
    simp only [branchZero_bind, eval_branchZero, branchNonneg_bind, eval_branchNonneg, ih₁, ih₂]
    split_ifs <;> rfl

@[simp, grind =] theorem steps_bind (t : AlgebraicDecisionTree ι α)
    (k : α → AlgebraicDecisionTree ι β) (x : ι → F) :
    (t.bind k).steps x = t.steps x + (k (t.eval x)).steps x := by
  induction t with
  | leaf _ => simp
  | branchZero _ _ _ ih₁ ih₂ | branchNonneg _ _ _ ih₁ ih₂ =>
    simp only [branchZero_bind, steps_branchZero, eval_branchZero, branchNonneg_bind,
      steps_branchNonneg, eval_branchNonneg, ih₁, ih₂]; split_ifs <;> omega

@[simp, grind =] theorem eval_testEq_iff (a b : AlgExpr ι) (x : ι → F) :
    (testEq a b).eval x = true ↔ a.eval x = b.eval x := by
  simp only [testEq_def, eval_branchZero, AlgExpr.eval_sub, eval_leaf, ite_eq_left_iff,
    Bool.false_eq_true, imp_false, Decidable.not_not, sub_eq_zero]

@[simp, grind =] theorem eval_notTree (t : AlgebraicDecisionTree ι Bool) (x : ι → F) :
    (notTree t).eval x = !(t.eval x) := eval_map (!·) t x

@[simp, grind =] theorem eval_andTree (t₁ t₂ : AlgebraicDecisionTree ι Bool) (x : ι → F) :
    (andTree t₁ t₂).eval x = (t₁.eval x && t₂.eval x) := by
  rw [andTree_def, eval_bind]; cases t₁.eval x <;> simp

@[simp, grind =] theorem eval_orTree (t₁ t₂ : AlgebraicDecisionTree ι Bool) (x : ι → F) :
    (orTree t₁ t₂).eval x = (t₁.eval x || t₂.eval x) := by
  rw [orTree_def, eval_bind]; cases t₁.eval x <;> simp

@[simp, grind =] theorem eval_allFin_eq_true_iff {n : ℕ} (p : Fin n → AlgebraicDecisionTree ι Bool)
    (x : ι → F) : (allFin n p).eval x = true ↔ ∀ i : Fin n, (p i).eval x = true := by
  induction n with
  | zero => simp
  | succ _ ih => rw [allFin_succ, eval_andTree, Bool.and_eq_true, ih, Fin.forall_fin_succ]

@[simp, grind =] theorem eval_anyFin_eq_true_iff {n : ℕ} (p : Fin n → AlgebraicDecisionTree ι Bool)
    (x : ι → F) : (anyFin n p).eval x = true ↔ ∃ i : Fin n, (p i).eval x = true := by
  induction n with
  | zero => simp
  | succ _ ih => rw [anyFin_succ, eval_orTree, Bool.or_eq_true, ih, Fin.exists_fin_succ]

/-- Whenever `(findFin n p).eval x = some i`, the predicate tree `p i` evaluates to `true` at
`x`. -/
theorem eval_findFin_eq_some {n : ℕ} {p : Fin n → AlgebraicDecisionTree ι Bool} {x : ι → F}
    {i : Fin n} (h : (findFin n p).eval x = some i) : (p i).eval x = true := by
  induction n with
  | zero => exact i.elim0
  | succ _ ih =>
    rw [findFin_succ, eval_bind] at h
    cases hp0 : (p 0).eval x
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte, eval_map, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h; exact ih hj
    · simp only [hp0, ↓reduceIte, eval_leaf, Option.some.injEq] at h; exact h ▸ hp0

@[simp, grind =] theorem eval_findFin_eq_none_iff {n : ℕ} (p : Fin n → AlgebraicDecisionTree ι Bool)
    (x : ι → F) : (findFin n p).eval x = none ↔ ∀ i : Fin n, (p i).eval x = false := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [findFin_succ, eval_bind, Fin.forall_fin_succ]
    cases (p 0).eval x
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_map, Option.map_eq_none_iff, ih, true_and]
    · simp

/-- Existence of `i : Fin n` with `(p i).eval x = true` iff `∃ i, (findFin n p).eval x = some i`. -/
theorem exists_eval_eq_true_iff_exists_findFin_eq_some {n : ℕ}
    (p : Fin n → AlgebraicDecisionTree ι Bool) (x : ι → F) :
    (∃ i : Fin n, (p i).eval x = true) ↔ ∃ i : Fin n, (findFin n p).eval x = some i := by
  constructor
  · rintro ⟨i, hi⟩
    cases hfind : (findFin n p).eval x with
    | none =>
      exact absurd (hi.symm.trans ((eval_findFin_eq_none_iff p x).mp hfind i))
        Bool.false_ne_true.symm
    | some j => exact ⟨j, rfl⟩
  · rintro ⟨i, hi⟩; exact ⟨i, eval_findFin_eq_some hi⟩
end EvalLinearOrder

section ComparisonsEvalOrder
variable {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
@[simp, grind =] theorem eval_testLe_iff (a b : AlgExpr ι) (x : ι → F) :
    (testLe a b).eval x = true ↔ a.eval x ≤ b.eval x := by
  simp only [testLe_def, eval_branchNonneg, AlgExpr.eval_sub, eval_leaf, ite_eq_left_iff,
    Bool.false_eq_true, imp_false, Decidable.not_not, sub_nonneg]

@[simp, grind =] theorem eval_testLt_iff (a b : AlgExpr ι) (x : ι → F) :
    (testLt a b).eval x = true ↔ a.eval x < b.eval x := by
  simp only [testLt_def, eval_branchNonneg, AlgExpr.eval_sub, eval_leaf, ite_eq_right_iff,
    Bool.false_eq_true, imp_false, sub_nonneg, not_le]

@[simp, grind =] theorem eval_testPos_iff (e : AlgExpr ι) (x : ι → F) :
    (testPos e).eval x = true ↔ 0 < e.eval x := by
  simp only [testPos_def, eval_branchNonneg, AlgExpr.eval_neg, eval_leaf, ite_eq_right_iff,
    Bool.false_eq_true, imp_false, Left.nonneg_neg_iff, not_le]
end ComparisonsEvalOrder
end AlgebraicDecisionTree

section PolyTimeFamilies
variable {F : Type*} [Field F] [LinearOrder F] {ι : ℕ → Type*}

/-- An indexed family of decision sets `L : ∀ n : ℕ, Set (ι n → F)` over an ordered field `F` is
decidable in algebraic polynomial time if there exist `P : Polynomial ℕ` and trees `T n` with
`(T n).worstCaseSteps ≤ P.eval n` deciding membership in `L n`. -/
@[expose] def DecidableInAlgebraicPolyTime (L : ∀ n : ℕ, Set (ι n → F)) : Prop :=
  ∃ (P : Polynomial ℕ) (T : ∀ n : ℕ, AlgebraicDecisionTree (ι n) Bool),
    (∀ n, (T n).worstCaseSteps ≤ P.eval n) ∧ ∀ n (x : ι n → F), x ∈ L n ↔ (T n).eval x = true

lemma decidableInAlgebraicPolyTime_def (L : ∀ n : ℕ, Set (ι n → F)) :
    DecidableInAlgebraicPolyTime L =
      ∃ (P : Polynomial ℕ) (T : ∀ n : ℕ, AlgebraicDecisionTree (ι n) Bool),
        (∀ n, (T n).worstCaseSteps ≤ P.eval n) ∧
          ∀ n (x : ι n → F), x ∈ L n ↔ (T n).eval x = true := rfl

lemma decidableInAlgebraicPolyTime_iff (L : ∀ n : ℕ, Set (ι n → F)) :
    DecidableInAlgebraicPolyTime L ↔
      ∃ (P : Polynomial ℕ) (T : ∀ n : ℕ, AlgebraicDecisionTree (ι n) Bool),
        (∀ n, (T n).worstCaseSteps ≤ P.eval n) ∧
          ∀ n (x : ι n → F), x ∈ L n ↔ (T n).eval x = true := Iff.rfl

/-- The stagewise empty family `fun n ↦ ∅` is decidable in algebraic polynomial time. -/
theorem DecidableInAlgebraicPolyTime.empty :
    DecidableInAlgebraicPolyTime (fun n ↦ (∅ : Set (ι n → F))) :=
  ⟨0, fun _ ↦ .leaf false, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The stagewise universal family `fun n ↦ Set.univ` is decidable in algebraic polynomial time. -/
theorem DecidableInAlgebraicPolyTime.univ :
    DecidableInAlgebraicPolyTime (fun n ↦ (Set.univ : Set (ι n → F))) :=
  ⟨0, fun _ ↦ .leaf true, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Closure of `DecidableInAlgebraicPolyTime` under stagewise complementation. -/
theorem DecidableInAlgebraicPolyTime.compl {L : ∀ n : ℕ, Set (ι n → F)}
    (hL : DecidableInAlgebraicPolyTime L) : DecidableInAlgebraicPolyTime (fun n ↦ (L n)ᶜ) := by
  obtain ⟨P, T, hP, hT⟩ := hL
  refine ⟨P, fun n ↦ (T n).notTree,
    fun n ↦ by simpa only [AlgebraicDecisionTree.worstCaseSteps_notTree] using hP n, fun n x ↦ ?_⟩
  rw [Set.mem_compl_iff, hT n x, AlgebraicDecisionTree.eval_notTree]; cases (T n).eval x <;> simp

/-- Closure of `DecidableInAlgebraicPolyTime` under stagewise binary intersection. -/
theorem DecidableInAlgebraicPolyTime.inter {L₁ L₂ : ∀ n : ℕ, Set (ι n → F)}
    (hL₁ : DecidableInAlgebraicPolyTime L₁) (hL₂ : DecidableInAlgebraicPolyTime L₂) :
    DecidableInAlgebraicPolyTime (fun n ↦ L₁ n ∩ L₂ n) := by
  obtain ⟨P₁, T₁, hP₁, hT₁⟩ := hL₁; obtain ⟨P₂, T₂, hP₂, hT₂⟩ := hL₂
  refine ⟨P₁ + P₂, fun n ↦ (T₁ n).andTree (T₂ n), fun n ↦ ?_, fun n x ↦ ?_⟩
  · rw [Polynomial.eval_add]
    exact (AlgebraicDecisionTree.worstCaseSteps_andTree_le _ _).trans
      (Nat.add_le_add (hP₁ n) (hP₂ n))
  · rw [Set.mem_inter_iff, hT₁ n x, hT₂ n x, AlgebraicDecisionTree.eval_andTree, Bool.and_eq_true]

/-- Closure of `DecidableInAlgebraicPolyTime` under stagewise binary union. -/
theorem DecidableInAlgebraicPolyTime.union {L₁ L₂ : ∀ n : ℕ, Set (ι n → F)}
    (hL₁ : DecidableInAlgebraicPolyTime L₁) (hL₂ : DecidableInAlgebraicPolyTime L₂) :
    DecidableInAlgebraicPolyTime (fun n ↦ L₁ n ∪ L₂ n) := by
  obtain ⟨P₁, T₁, hP₁, hT₁⟩ := hL₁; obtain ⟨P₂, T₂, hP₂, hT₂⟩ := hL₂
  refine ⟨P₁ + P₂, fun n ↦ (T₁ n).orTree (T₂ n), fun n ↦ ?_, fun n x ↦ ?_⟩
  · rw [Polynomial.eval_add]
    exact (AlgebraicDecisionTree.worstCaseSteps_orTree_le _ _).trans
      (Nat.add_le_add (hP₁ n) (hP₂ n))
  · rw [Set.mem_union, hT₁ n x, hT₂ n x, AlgebraicDecisionTree.eval_orTree, Bool.or_eq_true]
end PolyTimeFamilies

section ObliqueBridge
open BinaryDecisionTree
/-- Syntactic rational-coefficient affine hyperplane expression `∑ j, a j * x j + b` on `Fin m`. -/
@[expose] def hyperplaneAlgExpr {m : ℕ} (a : Fin m → ℚ) (b : ℚ) : AlgExpr (Fin m) :=
  AlgExpr.sumFin (fun j : Fin m ↦ (a j : AlgExpr (Fin m)) * .var j) + (b : AlgExpr (Fin m))

lemma hyperplaneAlgExpr_def {m : ℕ} (a : Fin m → ℚ) (b : ℚ) :
    hyperplaneAlgExpr a b =
      AlgExpr.sumFin (fun j : Fin m ↦ (a j : AlgExpr (Fin m)) * .var j) + (b : AlgExpr (Fin m)) :=
  rfl

@[simp, grind =] lemma eval_hyperplaneAlgExpr {F : Type*} [Field F] {m : ℕ} (a : Fin m → ℚ) (b : ℚ)
    (x : Fin m → F) :
    (hyperplaneAlgExpr a b).eval x = hyperplaneEval (fun j ↦ (a j : F)) (b : F) x := by
  simp only [hyperplaneAlgExpr_def, AlgExpr.eval_add, AlgExpr.eval_sumFin, AlgExpr.eval_mul,
    AlgExpr.eval_ratCast, AlgExpr.eval_var, hyperplaneEval_apply]

@[simp, grind =] lemma arithOps_hyperplaneAlgExpr {m : ℕ} (a : Fin m → ℚ) (b : ℚ) :
    (hyperplaneAlgExpr a b).arithOps = 4 * m + 3 := by
  rw [hyperplaneAlgExpr_def, AlgExpr.arithOps_add, AlgExpr.arithOps_sumFin]
  simp only [AlgExpr.arithOps_mul, AlgExpr.arithOps_ratCast, AlgExpr.arithOps_var,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega

/-- Scalar extension of `ObliqueDecisionTree J ℚ` to any field `F` via `Rat.cast`. -/
@[expose] def castObliqueDecisionTree {J F : Type*} [Field F] (T : ObliqueDecisionTree J ℚ) :
    ObliqueDecisionTree J F where
  depth := T.depth
  weight t j := (T.weight t j : F)
  intercept t := (T.intercept t : F)
  leafLabel ℓ := (T.leafLabel ℓ : F)

@[simp, grind =] lemma castObliqueDecisionTree_rat {J : Type*} (T : ObliqueDecisionTree J ℚ) :
    castObliqueDecisionTree (F := ℚ) T = T := by ext <;> simp [castObliqueDecisionTree]

namespace AlgebraicDecisionTree
/-- Recursive translation of `k`-step breadth-first oblique hyperplane routing from node `t`. -/
@[expose] def ofObliqueRoute {m : ℕ} {α : Type*} (w : ℕ → Fin m → ℚ) (b : ℕ → ℚ) (c : ℕ → α) :
    ℕ → ℕ → AlgebraicDecisionTree (Fin m) α
  | 0, t => .leaf (c t)
  | k + 1, t => .branchNonneg (-(hyperplaneAlgExpr (w t) (b t)))
      (ofObliqueRoute w b c k (leftChild t)) (ofObliqueRoute w b c k (rightChild t))

/-- Evaluating `ofObliqueRoute` at `x : Fin m → F` tracks `k`-step oblique routing from `t`. -/
theorem eval_ofObliqueRoute {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m : ℕ} {α : Type*} (T : ObliqueDecisionTree (Fin m) ℚ) (c : ℕ → α) (k t : ℕ)
    (x : Fin m → F) :
    (ofObliqueRoute T.weight T.intercept c k t).eval x =
      c ((castObliqueDecisionTree (F := F) T).routeFrom k t x) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [ofObliqueRoute, eval_branchNonneg, AlgExpr.eval_neg, eval_hyperplaneAlgExpr,
      Left.nonneg_neg_iff, ObliqueDecisionTree.routeFrom_succ, routeStep_apply]
    change (if hyperplaneEval (fun j ↦ (T.weight t j : F)) (T.intercept t : F) x ≤ 0 then _ else _)
      = c ((castObliqueDecisionTree (F := F) T).routeFrom k
        (if hyperplaneEval (fun j ↦ (T.weight t j : F)) (T.intercept t : F) x ≤ 0
          then leftChild t else rightChild t) x)
    split_ifs <;> exact ih _

/-- Canonical algebraic decision tree associated to `T : ObliqueDecisionTree (Fin m) ℚ`. -/
@[expose] def ofObliqueDecisionTree {m : ℕ} (T : ObliqueDecisionTree (Fin m) ℚ) :
    AlgebraicDecisionTree (Fin m) ℚ :=
  ofObliqueRoute T.weight T.intercept T.leafLabel T.depth 0

lemma ofObliqueDecisionTree_def {m : ℕ} (T : ObliqueDecisionTree (Fin m) ℚ) :
    ofObliqueDecisionTree T = ofObliqueRoute T.weight T.intercept T.leafLabel T.depth 0 := rfl

@[simp, grind =] theorem depth_ofObliqueDecisionTree {m : ℕ} (T : ObliqueDecisionTree (Fin m) ℚ) :
    (ofObliqueDecisionTree T).depth = T.depth := by
  rw [ofObliqueDecisionTree_def]
  suffices ∀ k t, (ofObliqueRoute T.weight T.intercept T.leafLabel k t).depth = k from
    this T.depth 0
  intro k; induction k with
  | zero => intro _; rfl
  | succ _ ih => intro _; simp only [ofObliqueRoute, depth_branchNonneg, ih, max_self, Nat.add_comm]

@[simp, grind =]
theorem worstCaseSteps_ofObliqueDecisionTree {m : ℕ} (T : ObliqueDecisionTree (Fin m) ℚ) :
    (ofObliqueDecisionTree T).worstCaseSteps = T.depth * (4 * m + 5) := by
  rw [ofObliqueDecisionTree_def]
  suffices ∀ k t, (ofObliqueRoute T.weight T.intercept T.leafLabel k t).worstCaseSteps =
      k * (4 * m + 5) from this T.depth 0
  intro k; induction k with
  | zero => intro _; simp [ofObliqueRoute]
  | succ _ ih =>
    intro _; simp only [ofObliqueRoute, worstCaseSteps_branchNonneg, AlgExpr.arithOps_neg,
      arithOps_hyperplaneAlgExpr, ih, max_self]; ring

/-- Over any linearly ordered field `F`, casting `(ofObliqueDecisionTree T).eval x` to `F` equals
`(castObliqueDecisionTree T).predict x`. -/
theorem eval_ofObliqueDecisionTree {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m : ℕ} (T : ObliqueDecisionTree (Fin m) ℚ) (x : Fin m → F) :
    (((ofObliqueDecisionTree T).eval x : ℚ) : F) =
      (castObliqueDecisionTree (F := F) T).predict x := by
  rw [ofObliqueDecisionTree_def, eval_ofObliqueRoute]; rfl

@[simp, grind =] theorem eval_ofObliqueDecisionTree_rat {m : ℕ} (T : ObliqueDecisionTree (Fin m) ℚ)
    (x : Fin m → ℚ) : (ofObliqueDecisionTree T).eval x = T.predict x := by
  simpa using eval_ofObliqueDecisionTree (F := ℚ) T x
end AlgebraicDecisionTree
end ObliqueBridge

section ComplexityWitnesses
/-- Over any linearly ordered field `F`, `{x : Fin n → F | ∑ i, (x i) ^ 2 ≤ 1}` is decidable in
algebraic polynomial time with linear step bound `4 * n + 4`. -/
theorem decidableInAlgebraicPolyTime_sum_sq_le_one {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    DecidableInAlgebraicPolyTime (fun n ↦ {x : Fin n → F | ∑ i : Fin n, (x i) ^ 2 ≤ 1}) := by
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 4,
    fun n ↦ AlgebraicDecisionTree.testLe
      (AlgExpr.sumFin fun i : Fin n ↦ AlgExpr.var i * AlgExpr.var i) 1,
    fun n ↦ ?_, fun n x ↦ ?_⟩
  · have hsum : (AlgExpr.sumFin fun i : Fin n ↦ AlgExpr.var i * AlgExpr.var i).arithOps ≤
        1 + n * (3 + 1) := AlgExpr.arithOps_sumFin_le fun _ ↦ le_rfl
    simp only [AlgebraicDecisionTree.worstCaseSteps_testLe, AlgExpr.arithOps_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · simp only [Set.mem_ofPred_eq, AlgebraicDecisionTree.eval_testLe_iff, AlgExpr.eval_sumFin,
      AlgExpr.eval_mul, AlgExpr.eval_var, AlgExpr.eval_one, sq]

/-- Real Euclidean unit-ball norm-squared membership `{x : Fin n → ℝ | ∑ i, (x i) ^ 2 ≤ 1}` is
decidable in algebraic polynomial time. -/
theorem decidableInAlgebraicPolyTime_real_unitBall :
    DecidableInAlgebraicPolyTime (fun n ↦ {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1}) :=
  decidableInAlgebraicPolyTime_sum_sq_le_one

/-- Over any linearly ordered field `F`, no `AlgebraicDecisionTree (Fin 1) Bool` with
`worstCaseSteps < 2` decides `{x : Fin 1 → F | 0 ≤ x 0}`. -/
theorem not_exists_worstCaseSteps_lt_two_nonneg {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ¬ ∃ t : AlgebraicDecisionTree (Fin 1) Bool,
      t.worstCaseSteps < 2 ∧ ∀ x : Fin 1 → F, 0 ≤ x 0 ↔ t.eval x = true := by
  rintro ⟨t, hlt, hdec⟩
  have hzero : t.worstCaseSteps = 0 := by
    cases t with
    | leaf _ => rfl
    | branchZero e _ _ | branchNonneg e _ _ =>
      have he := e.arithOps_pos
      simp only [AlgebraicDecisionTree.worstCaseSteps_branchZero,
        AlgebraicDecisionTree.worstCaseSteps_branchNonneg] at hlt; omega
  obtain ⟨b, rfl⟩ := (AlgebraicDecisionTree.worstCaseSteps_eq_zero_iff t).mp hzero
  exact not_lt.mpr ((hdec fun _ ↦ -1).mpr ((hdec fun _ ↦ 0).mp le_rfl)) neg_one_lt_zero

/-- Over any linearly ordered field `F`, no zero-step algebraic decision tree decides
`{x : Fin 1 → F | 0 ≤ x 0}`. -/
theorem not_exists_worstCaseSteps_eq_zero_nonneg {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ¬ ∃ t : AlgebraicDecisionTree (Fin 1) Bool,
      t.worstCaseSteps = 0 ∧ ∀ x : Fin 1 → F, 0 ≤ x 0 ↔ t.eval x = true :=
  fun ⟨t, h0, hdec⟩ ↦ not_exists_worstCaseSteps_lt_two_nonneg ⟨t, by omega, hdec⟩

/-- Over `ℝ`, no `worstCaseSteps = 0` algebraic decision tree decides
`{x : Fin 1 → ℝ | 0 ≤ x 0}`. -/
theorem not_exists_worstCaseSteps_eq_zero_real_nonneg :
    ¬ ∃ t : AlgebraicDecisionTree (Fin 1) Bool,
      t.worstCaseSteps = 0 ∧ ∀ x : Fin 1 → ℝ, 0 ≤ x 0 ↔ t.eval x = true :=
  not_exists_worstCaseSteps_eq_zero_nonneg

/-- Sharpness of `worstCaseSteps ≥ 2`: `{x : Fin 1 → F | 0 ≤ x 0}` is decided in `2` steps. -/
theorem exists_worstCaseSteps_eq_two_nonneg {F : Type*} [Field F] [LinearOrder F] :
    ∃ t : AlgebraicDecisionTree (Fin 1) Bool,
      t.worstCaseSteps = 2 ∧ ∀ x : Fin 1 → F, 0 ≤ x 0 ↔ t.eval x = true := by
  refine ⟨.branchNonneg (.var 0) (.leaf true) (.leaf false), rfl, fun x ↦ ?_⟩
  by_cases h : 0 ≤ x 0 <;> simp [h]
end ComplexityWitnesses
end Computability
