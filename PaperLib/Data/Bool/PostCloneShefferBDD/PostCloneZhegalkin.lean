module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset

import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic
import PaperLib.Logic.Propositional.Clone
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Zhegalkin ANF, Post's Five Maximal Clones, Sheffer Completeness, and ROBDD Canonicity

Develops three pillars of Boolean function theory natively on `Bool` and `Fin n → Bool` under
standard Lean axioms, bridging the Zhegalkin/ANF and Post clone layers cleanly to
`PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm` and
`PaperLib.Logic.Propositional.Clone`, and the ROBDD layer to
`PaperLib.Data.Bool.AlgebraicDecisionDiagram.Basic`:

1. **Zhegalkin ANF**: `zhegalkinCoeff`, `zhegalkinEval`, `IsAffineBool`, and
   `zhegalkinANF_mobiusBijection`.
2. **Post's Theorem & Sheffer Completeness**: `BoolCloneGen`, `IsFunctionallyCompleteBool`,
   $T_0, T_1, M, D, L$, `post_functionalCompleteness_fiveMaximalClones`, maximality via
   `insertOpBool`, and `isFunctionallyCompleteBool_binarySingleton_iff` for `nandOp` / `norOp`.
3. **Bryant's ROBDD Canonicity**: `BDDNode`, `OBDD`, `OBDD.eval`, `OBDD.Reachable`,
   `OBDD.IsReachable`, `OBDD.IsReduced`, `ROBDDIso`, `buildROBDD`, `exists_robdd_representing`,
   `robdd_bryantCanonical_uniqueUpToIso`, and concrete non-vacuity/sharpness witnesses.

## Main declarations

- `Data.SuffixCarrylessPost.zhegalkinANFMobiusEquiv`
- `Data.SuffixCarrylessPost.zhegalkinANF_mobiusBijection`
- `Data.SuffixCarrylessPost.post_functionalCompleteness_fiveMaximalClones`
- `Data.SuffixCarrylessPost.robdd_bryantCanonical_uniqueUpToIso`
-/

public section

universe u v w

namespace Data.SuffixCarrylessPost

/-! ### Part 1: Boolean XOR Sums and Unique Zhegalkin ANF via `BooleanFunction` Transport -/

section ZhegalkinANF

/-- Parity XOR-sum of a Boolean map `g : α → Bool` over a finite set `A : Finset α`. -/
@[expose] def boolXorFinset {α : Type*} (A : Finset α) (g : α → Bool) : Bool :=
  (A.filter fun a ↦ g a = true).card % 2 == 1

/-- Definitional unfolding of `boolXorFinset`. -/
lemma boolXorFinset_def {α : Type*} (A : Finset α) (g : α → Bool) :
    boolXorFinset A g = ((A.filter fun a ↦ g a = true).card % 2 == 1) := rfl

private abbrev toZ2Op {k : ℕ} (f : (Fin k → Bool) → Bool) : (Fin k → ZMod 2) → ZMod 2 :=
  fun x ↦ BooleanFunction.boolEquivZMod2 (f ((BooleanFunction.boolFunEquivZMod2 (Fin k)).symm x))

private abbrev ofZ2Op {k : ℕ} (g : (Fin k → ZMod 2) → ZMod 2) : (Fin k → Bool) → Bool :=
  fun x ↦ BooleanFunction.boolEquivZMod2.symm (g (BooleanFunction.boolFunEquivZMod2 (Fin k) x))

private lemma toZ2Op_ofZ2Op {k : ℕ} (g : (Fin k → ZMod 2) → ZMod 2) :
    toZ2Op (ofZ2Op g) = g := funext fun x ↦ by
  simp only [toZ2Op, ofZ2Op, Equiv.apply_symm_apply]

private lemma ofZ2Op_toZ2Op {k : ℕ} (f : (Fin k → Bool) → Bool) :
    ofZ2Op (toZ2Op f) = f := funext fun x ↦ by
  simp only [toZ2Op, ofZ2Op, Equiv.symm_apply_apply]

private lemma toZ2Op_inj {k : ℕ} : Function.Injective (@toZ2Op k) := fun f₁ f₂ h ↦ by
  simpa [ofZ2Op_toZ2Op] using congrArg ofZ2Op h

private lemma boolEquivZMod2_natModTwo (m : ℕ) :
    BooleanFunction.boolEquivZMod2 (m % 2 == 1) = (m : ZMod 2) := by
  conv_rhs => rw [← Nat.mod_add_div m 2]
  rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, add_zero]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> decide

private lemma boolEquivZMod2_boolXorFinset {α : Type*} (A : Finset α) (g : α → Bool) :
    BooleanFunction.boolEquivZMod2 (boolXorFinset A g) =
      ∑ a ∈ A, BooleanFunction.boolEquivZMod2 (g a) := by
  rw [boolXorFinset_def, boolEquivZMod2_natModTwo,
    ← Finset.sum_filter_add_sum_filter_not A (fun a ↦ g a = true),
    Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
    show BooleanFunction.boolEquivZMod2 true = 1 from rfl, nsmul_eq_mul, mul_one,
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp ha).2]; rfl, add_zero]

/-- XOR-sum over the empty `Finset` is `false`. -/
@[simp] lemma boolXorFinset_empty {α : Type*} (g : α → Bool) :
    boolXorFinset (∅ : Finset α) g = false :=
  BooleanFunction.boolEquivZMod2.injective
    (by rw [boolEquivZMod2_boolXorFinset, Finset.sum_empty]; rfl)

/-- XOR-sum over a singleton `{a}` equals `g a`. -/
@[simp] lemma boolXorFinset_singleton {α : Type*} (a : α) (g : α → Bool) :
    boolXorFinset ({a} : Finset α) g = g a :=
  BooleanFunction.boolEquivZMod2.injective
    (by rw [boolEquivZMod2_boolXorFinset, Finset.sum_singleton])

/-- XOR-sum over `insert a A` when `a ∉ A`. -/
@[simp] lemma boolXorFinset_insert {α : Type*} [DecidableEq α] {a : α} {A : Finset α}
    (ha : a ∉ A) (g : α → Bool) : boolXorFinset (insert a A) g = xor (g a) (boolXorFinset A g) :=
  BooleanFunction.boolEquivZMod2.injective (by
    rw [BooleanFunction.boolEquivZMod2_xor, boolEquivZMod2_boolXorFinset,
      boolEquivZMod2_boolXorFinset, Finset.sum_insert ha])

/-- `boolXorFinset` distributes over pointwise `xor`. -/
lemma boolXorFinset_xor {α : Type*} (A : Finset α) (g h : α → Bool) :
    boolXorFinset A (fun a ↦ xor (g a) (h a)) = xor (boolXorFinset A g) (boolXorFinset A h) :=
  BooleanFunction.boolEquivZMod2.injective (by
    rw [BooleanFunction.boolEquivZMod2_xor, boolEquivZMod2_boolXorFinset,
      boolEquivZMod2_boolXorFinset, boolEquivZMod2_boolXorFinset]
    simp_rw [BooleanFunction.boolEquivZMod2_xor]; exact Finset.sum_add_distrib)

/-- Congruence of `boolXorFinset` on `A`. -/
lemma boolXorFinset_congr {α : Type*} {A : Finset α} {g h : α → Bool}
    (hgh : ∀ a ∈ A, g a = h a) : boolXorFinset A g = boolXorFinset A h :=
  BooleanFunction.boolEquivZMod2.injective (by
    simp_rw [boolEquivZMod2_boolXorFinset]
    exact Finset.sum_congr rfl fun a ha ↦ congrArg _ (hgh a ha))

/-- Zhegalkin (Algebraic Normal Form) coefficient of `f : (Fin n → Bool) → Bool` at subset
`S : Finset (Fin n)`, obtained by Boolean-cube Möbius inversion over all `T ⊆ S`. -/
@[expose] def zhegalkinCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Bool :=
  boolXorFinset S.powerset fun T ↦ f (fun i ↦ decide (i ∈ T))

/-- Definitional unfolding of `zhegalkinCoeff`. -/
lemma zhegalkinCoeff_def {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    zhegalkinCoeff f S = boolXorFinset S.powerset fun T ↦ f (fun i ↦ decide (i ∈ T)) := rfl

private lemma boolEquivZMod2_zhegalkinCoeff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) :
    BooleanFunction.boolEquivZMod2 (zhegalkinCoeff f S) =
      BooleanFunction.anfCoeff (toZ2Op f) S := by
  rw [zhegalkinCoeff_def, boolEquivZMod2_boolXorFinset, BooleanFunction.anfCoeff_def]
  refine Finset.sum_congr rfl fun T _ ↦ congrArg (fun x ↦ BooleanFunction.boolEquivZMod2 (f x)) ?_
  ext i
  simp only [BooleanFunction.boolFunEquivZMod2_symm_apply,
    BooleanFunction.boolEquivZMod2_symm_apply]
  by_cases hi : i ∈ T <;> simp [hi]

/-- Constant term of the Zhegalkin ANF equals `f (fun _ ↦ false)`. -/
@[simp, grind =] lemma zhegalkinCoeff_empty {n : ℕ} (f : (Fin n → Bool) → Bool) :
    zhegalkinCoeff f ∅ = f (fun _ ↦ false) := by
  rw [zhegalkinCoeff_def, Finset.powerset_empty, boolXorFinset_singleton]; simp

/-- Linear Zhegalkin ANF coefficient at `{i}` equals `xor (f false) (f e_i)`. -/
@[simp, grind =] lemma zhegalkinCoeff_singleton {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    zhegalkinCoeff f {i} = xor (f (fun _ ↦ false)) (f (fun j ↦ decide (j = i))) := by
  rw [zhegalkinCoeff_def, show ({i} : Finset (Fin n)) = insert i ∅ from rfl,
    Finset.powerset_insert, Finset.powerset_empty, Finset.image_singleton, Finset.union_comm,
    Finset.singleton_union, boolXorFinset_insert (by simp), boolXorFinset_singleton,
    Bool.xor_comm]
  simp only [Finset.notMem_empty, decide_false]; congr 2; ext j; simp [eq_comm]

/-- `zhegalkinCoeff` is linear under pointwise `xor`. -/
theorem zhegalkinCoeff_xor {n : ℕ} (f g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    zhegalkinCoeff (fun x ↦ xor (f x) (g x)) S =
      xor (zhegalkinCoeff f S) (zhegalkinCoeff g S) := boolXorFinset_xor S.powerset _ _

private lemma zmod2_two_pow_cast (k : ℕ) : ((2 ^ k : ℕ) : ZMod 2) = if k = 0 then 1 else 0 := by
  cases k with | zero => decide | succ k => simp [pow_succ', show (2 : ZMod 2) = 0 by decide]

/-- Zhegalkin ANF coefficients of a constant Boolean function vanish on all nonempty subsets. -/
@[simp] lemma zhegalkinCoeff_const {n : ℕ} (b : Bool) (S : Finset (Fin n)) :
    zhegalkinCoeff (fun _ ↦ b) S = if S = ∅ then b else false := by
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte]; apply BooleanFunction.boolEquivZMod2.injective
    rw [zhegalkinCoeff_def, boolEquivZMod2_boolXorFinset, Finset.sum_const, Finset.card_powerset,
      nsmul_eq_mul, zmod2_two_pow_cast,
      ite_eq_right_iff.mpr fun hc ↦ absurd (Finset.card_eq_zero.mp hc) hS, zero_mul]; rfl

/-- Evaluation of a Zhegalkin ANF coefficient vector `c : Finset (Fin n) → Bool` at input
`x : Fin n → Bool`, taking the XOR over all `S` with `c S = true` of `∏ i ∈ S, x i`. -/
@[expose] def zhegalkinEval {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) : Bool :=
  boolXorFinset ((Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ c S = true)
    fun S ↦ decide (∀ i ∈ S, x i = true)

/-- Definitional unfolding of `zhegalkinEval`. -/
lemma zhegalkinEval_def {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) :
    zhegalkinEval c x =
      boolXorFinset ((Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ c S = true)
        fun S ↦ decide (∀ i ∈ S, x i = true) := rfl

/-- Reformulation of `zhegalkinEval` as an unfiltered XOR sum over all subsets of `Fin n`. -/
lemma zhegalkinEval_eq_powerset_xor {n : ℕ} (c : Finset (Fin n) → Bool) (x : Fin n → Bool) :
    zhegalkinEval c x = boolXorFinset (Finset.univ : Finset (Fin n)).powerset
      fun S ↦ c S && decide (∀ i ∈ S, x i = true) := by
  rw [zhegalkinEval_def, boolXorFinset_def, boolXorFinset_def]
  exact congrArg (fun s : Finset (Finset (Fin n)) ↦ s.card % 2 == 1)
    (by ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Bool.and_eq_true, and_assoc])

/-- `zhegalkinEval` is linear under pointwise `xor` of coefficient tables. -/
theorem zhegalkinEval_xor {n : ℕ} (c₁ c₂ : Finset (Fin n) → Bool) (x : Fin n → Bool) :
    zhegalkinEval (fun S ↦ xor (c₁ S) (c₂ S)) x =
      xor (zhegalkinEval c₁ x) (zhegalkinEval c₂ x) := by
  simp_rw [zhegalkinEval_eq_powerset_xor, ← boolXorFinset_xor]
  exact boolXorFinset_congr fun S _ ↦ by
    cases c₁ S <;> cases c₂ S <;> cases decide (∀ i ∈ S, x i = true) <;> rfl

/-- Evaluating the zero Zhegalkin table yields `false`. -/
@[simp] lemma zhegalkinEval_false {n : ℕ} (x : Fin n → Bool) :
    zhegalkinEval (fun _ ↦ false) x = false := by rw [zhegalkinEval_def]; simp

/-- Evaluating a single monomial Zhegalkin table `decide (· = S)` yields `∏ i ∈ S, x i`. -/
@[simp] lemma zhegalkinEval_single {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    zhegalkinEval (fun T ↦ decide (T = S)) x = decide (∀ i ∈ S, x i = true) := by
  rw [zhegalkinEval_eq_powerset_xor]; apply BooleanFunction.boolEquivZMod2.injective
  rw [boolEquivZMod2_boolXorFinset, Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; rw [decide_eq_false hTS, Bool.false_and]; rfl
  · exact fun hmem ↦ absurd (Finset.mem_powerset.mpr (Finset.subset_univ S)) hmem

private lemma boolEquivZMod2_decide_forall {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    BooleanFunction.boolEquivZMod2 (decide (∀ i ∈ S, x i = true)) =
      ∏ i ∈ S, BooleanFunction.boolEquivZMod2 (x i) := by
  by_cases h : ∀ i ∈ S, x i = true
  · rw [decide_eq_true h, Finset.prod_eq_one fun i hi ↦ by rw [h i hi]; rfl]; rfl
  · push Not at h; obtain ⟨i, hiS, hxi⟩ := h
    rw [decide_eq_false (fun hall ↦ hxi (hall i hiS)),
      Finset.prod_eq_zero hiS (by rw [Bool.eq_false_iff.mpr hxi]; rfl)]; rfl

private lemma boolEquivZMod2_zhegalkinEval {n : ℕ} (c : Finset (Fin n) → Bool)
    (x : Fin n → Bool) :
    BooleanFunction.boolEquivZMod2 (zhegalkinEval c x) =
      MvPolynomial.eval (BooleanFunction.boolFunEquivZMod2 (Fin n) x)
        (∑ S : Finset (Fin n),
          MvPolynomial.C (BooleanFunction.boolEquivZMod2 (c S)) *
            ∏ i ∈ S, MvPolynomial.X i) := by
  rw [zhegalkinEval_eq_powerset_xor, boolEquivZMod2_boolXorFinset,
    show (Finset.univ : Finset (Fin n)).powerset = Finset.univ from by ext S; simp, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [BooleanFunction.boolEquivZMod2_and, boolEquivZMod2_decide_forall, map_mul,
    MvPolynomial.eval_C, map_prod]
  simp only [MvPolynomial.eval_X, BooleanFunction.boolFunEquivZMod2_apply]

private lemma sum_single_one_apply {n : ℕ} (U : Finset (Fin n)) (j : Fin n) :
    (∑ i ∈ U, Finsupp.single i (1 : ℕ)) j = if j ∈ U then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]; by_cases h : j = a <;> simp [h, ha]

private lemma sum_single_one_eq_iff {n : ℕ} {T S : Finset (Fin n)} :
    (∑ i ∈ T, Finsupp.single i (1 : ℕ)) = ∑ i ∈ S, Finsupp.single i 1 ↔ T = S := by
  refine ⟨fun h ↦ Finset.ext fun j ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hj := congrFun (congrArg DFunLike.coe h) j
  rw [sum_single_one_apply, sum_single_one_apply] at hj
  by_cases hT : j ∈ T <;> by_cases hS : j ∈ S <;> simp_all

private lemma prod_X_eq_monomial_fin {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma isMultilinearPoly_sum_finset {n : ℕ} (a : Finset (Fin n) → ZMod 2) :
    BooleanFunction.IsMultilinearPoly
      (∑ T : Finset (Fin n), MvPolynomial.C (a T) * ∏ i ∈ T, MvPolynomial.X i) := by
  intro m hm j
  obtain ⟨T, _, hTm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [prod_X_eq_monomial_fin, MvPolynomial.C_mul_monomial, mul_one] at hTm
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hTm), sum_single_one_apply]
  split_ifs <;> omega

private lemma coeff_sum_finset_prod_X {n : ℕ} (a : Finset (Fin n) → ZMod 2) (S : Finset (Fin n)) :
    (∑ T : Finset (Fin n), MvPolynomial.C (a T) * ∏ i ∈ T, MvPolynomial.X i).coeff
      (∑ i ∈ S, Finsupp.single i 1) = a S := by
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single S]
  · simp [prod_X_eq_monomial_fin]
  · intro T _ hTS
    simp [prod_X_eq_monomial_fin, mt sum_single_one_eq_iff.mp hTS]
  · exact fun h ↦ absurd (Finset.mem_univ S) h

/-- Möbius inversion left inverse: `zhegalkinEval (zhegalkinCoeff f) x = f x` (via
`BooleanFunction.eval_anfPoly`). -/
@[simp] theorem zhegalkinEval_zhegalkinCoeff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : zhegalkinEval (zhegalkinCoeff f) x = f x := by
  apply BooleanFunction.boolEquivZMod2.injective
  rw [boolEquivZMod2_zhegalkinEval]
  simp_rw [boolEquivZMod2_zhegalkinCoeff]
  rw [← BooleanFunction.anfPoly_def (toZ2Op f),
    BooleanFunction.eval_anfPoly (toZ2Op f) (BooleanFunction.boolFunEquivZMod2 (Fin n) x)]
  simp [toZ2Op]

/-- Möbius inversion right inverse: `zhegalkinCoeff (zhegalkinEval c) S = c S` (via
`BooleanFunction.anfPoly_eval_eq_self`). -/
@[simp] theorem zhegalkinCoeff_zhegalkinEval {n : ℕ} (c : Finset (Fin n) → Bool)
    (S : Finset (Fin n)) : zhegalkinCoeff (zhegalkinEval c) S = c S := by
  apply BooleanFunction.boolEquivZMod2.injective
  rw [boolEquivZMod2_zhegalkinCoeff]
  let P : MvPolynomial (Fin n) (ZMod 2) := ∑ T : Finset (Fin n),
    MvPolynomial.C (BooleanFunction.boolEquivZMod2 (c T)) * ∏ i ∈ T, MvPolynomial.X i
  have hP_eval : (fun u : Fin n → ZMod 2 ↦ MvPolynomial.eval u P) =
      toZ2Op (zhegalkinEval c) := funext fun u ↦ by
    have h :=
      (boolEquivZMod2_zhegalkinEval c ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u)).symm
    simpa [P, toZ2Op, Equiv.apply_symm_apply] using h
  have hP_eq : BooleanFunction.anfPoly (toZ2Op (zhegalkinEval c)) = P := by
    have heq := BooleanFunction.anfPoly_eval_eq_self (isMultilinearPoly_sum_finset fun T ↦
      BooleanFunction.boolEquivZMod2 (c T))
    rwa [hP_eval] at heq
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) (ZMod 2) ↦
    q.coeff (∑ i ∈ S, Finsupp.single i 1)) hP_eq
  rw [BooleanFunction.anfPoly_def, coeff_sum_finset_prod_X, coeff_sum_finset_prod_X] at hcoeff
  exact hcoeff

/-- Explicit Möbius-inversion equivalence between Boolean functions and ANF tables. -/
@[expose] def zhegalkinANFMobiusEquiv (n : ℕ) :
    ((Fin n → Bool) → Bool) ≃ (Finset (Fin n) → Bool) where
  toFun := zhegalkinCoeff
  invFun := zhegalkinEval
  left_inv f := funext (zhegalkinEval_zhegalkinCoeff f)
  right_inv c := funext (zhegalkinCoeff_zhegalkinEval c)

/-- Forward application of `zhegalkinANFMobiusEquiv`. -/
@[simp] lemma zhegalkinANFMobiusEquiv_apply (n : ℕ) (f : (Fin n → Bool) → Bool) :
    zhegalkinANFMobiusEquiv n f = zhegalkinCoeff f := rfl

/-- Inverse application of `zhegalkinANFMobiusEquiv`. -/
@[simp] lemma zhegalkinANFMobiusEquiv_symm_apply (n : ℕ) (c : Finset (Fin n) → Bool) :
    (zhegalkinANFMobiusEquiv n).symm c = zhegalkinEval c := rfl

/-- **Zhegalkin ANF Möbius Bijection**: Boolean-cube Möbius inversion establishes a canonical
bijection between `n`-ary Boolean functions `(Fin n → Bool) → Bool` and their Zhegalkin
Algebraic Normal Form coefficient tables `Finset (Fin n) → Bool`. -/
theorem zhegalkinANF_mobiusBijection (n : ℕ) :
    ∃ e : ((Fin n → Bool) → Bool) ≃ (Finset (Fin n) → Bool),
      (∀ f, e f = zhegalkinCoeff f) ∧ (∀ c, e.symm c = zhegalkinEval c) :=
  ⟨zhegalkinANFMobiusEquiv n, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Post's affine class $L$ on native `Bool`: every Zhegalkin ANF coefficient of degree
`2 ≤ S.card` vanishes. -/
@[expose] def IsAffineBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ S.card → zhegalkinCoeff f S = false

/-- Definitional unfolding of `IsAffineBool`. -/
lemma isAffineBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f = (∀ S : Finset (Fin n), 2 ≤ S.card → zhegalkinCoeff f S = false) := rfl

/-- Membership equivalence for `IsAffineBool`. -/
lemma isAffineBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f ↔ ∀ S : Finset (Fin n), 2 ≤ S.card → zhegalkinCoeff f S = false := Iff.rfl

private lemma isAffineBool_iff_zmod2 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f ↔ BooleanFunction.IsAffineBoolFun (toZ2Op f) := by
  rw [isAffineBool_iff, BooleanFunction.isAffineBoolFun_iff_anfCoeff]
  refine forall₂_congr fun S _ ↦ ?_
  rw [← boolEquivZMod2_zhegalkinCoeff]
  exact BooleanFunction.boolEquivZMod2.injective.eq_iff.symm

/-- Equivalence between vanishing of quadratic/higher-order Zhegalkin ANF coefficients and
affineness over $\mathbb{F}_2$ (`f x = (⨁ᵢ aᵢ ∧ xᵢ) ⊕ b`), transported from
`BooleanFunction.isAffineBoolFun_iff_anfCoeff`. -/
theorem isAffineBool_iff_exists_linear {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsAffineBool f ↔ ∃ (a : Fin n → Bool) (b : Bool),
      ∀ x : Fin n → Bool, f x = xor (boolXorFinset Finset.univ fun i ↦ a i && x i) b := by
  rw [isAffineBool_iff_zmod2, BooleanFunction.isAffineBoolFun_iff]
  constructor
  · rintro ⟨a', b', ha'⟩
    refine ⟨fun i ↦ BooleanFunction.boolEquivZMod2.symm (a' i),
      BooleanFunction.boolEquivZMod2.symm b', fun x ↦ BooleanFunction.boolEquivZMod2.injective ?_⟩
    have hx := ha' (BooleanFunction.boolFunEquivZMod2 (Fin n) x)
    simp only [toZ2Op, Equiv.symm_apply_apply] at hx
    rw [hx, BooleanFunction.boolEquivZMod2_xor, boolEquivZMod2_boolXorFinset]
    simp_rw [BooleanFunction.boolEquivZMod2_and, Equiv.apply_symm_apply,
      BooleanFunction.boolFunEquivZMod2_apply]
  · rintro ⟨a, b, hab⟩
    refine ⟨fun i ↦ BooleanFunction.boolEquivZMod2 (a i), BooleanFunction.boolEquivZMod2 b,
      fun u ↦ ?_⟩
    have hx := congrArg BooleanFunction.boolEquivZMod2
      (hab ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u))
    rw [BooleanFunction.boolEquivZMod2_xor, boolEquivZMod2_boolXorFinset] at hx
    simp_rw [BooleanFunction.boolEquivZMod2_and, BooleanFunction.boolFunEquivZMod2_symm_apply,
      Equiv.apply_symm_apply] at hx
    exact hx

end ZhegalkinANF

/-! ### Part 2: Post's Functional Completeness Theorem via `BooleanFunction.CloneGen` -/

section PostCompletenessAndClones

/-- Superposition closure (clone generated by `F`) of a graded family
`F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)` of native Boolean operations. -/
inductive BoolCloneGen (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) :
    ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → Prop where
  /-- Coordinate projections belong to `BoolCloneGen F`. -/
  | proj (n : ℕ) (i : Fin n) : BoolCloneGen F (fun x : Fin n → Bool ↦ x i)
  /-- Every generator `f ∈ F k` belongs to `BoolCloneGen F`. -/
  | gen {k : ℕ} {f : (Fin k → Bool) → Bool} (hf : f ∈ F k) : BoolCloneGen F f
  /-- Closure under simultaneous superposition composition. -/
  | comp {k n : ℕ} {f : (Fin k → Bool) → Bool} {gs : Fin k → (Fin n → Bool) → Bool} :
      BoolCloneGen F f → (∀ j : Fin k, BoolCloneGen F (gs j)) →
        BoolCloneGen F (fun x ↦ f (fun j ↦ gs j x))

/-- Monotonicity of `BoolCloneGen` with respect to aritywise generator inclusion. -/
theorem BoolCloneGen.mono {F₁ F₂ : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)}
    (hF : ∀ k : ℕ, F₁ k ⊆ F₂ k) {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : BoolCloneGen F₁ f) : BoolCloneGen F₂ f := by
  induction hf with
  | proj n i => exact .proj n i | gen hg => exact .gen (hF _ hg)
  | comp _ _ ihf ihgs => exact .comp ihf ihgs

/-- Idempotence of the clone closure operator `BoolCloneGen`. -/
@[simp] theorem boolCloneGen_boolCloneGen_iff (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {n : ℕ} (f : (Fin n → Bool) → Bool) :
    BoolCloneGen (fun k ↦ {g : (Fin k → Bool) → Bool | BoolCloneGen F g}) f ↔
      BoolCloneGen F f := by
  refine ⟨fun h ↦ ?_, fun h ↦ .gen h⟩; induction h with
  | proj n i => exact .proj n i | gen hg => exact hg | comp _ _ ihf ihgs => exact .comp ihf ihgs

/-- A graded family `F` is functionally complete if every positive-arity Boolean function lies in
`BoolCloneGen F`. -/
@[expose] def IsFunctionallyCompleteBool (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) : Prop :=
  ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool), BoolCloneGen F f

/-- Definitional unfolding of `IsFunctionallyCompleteBool`. -/
lemma isFunctionallyCompleteBool_def (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) :
    IsFunctionallyCompleteBool F =
      (∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool), BoolCloneGen F f) := rfl

/-- Quantifier expansion of `IsFunctionallyCompleteBool`. -/
lemma isFunctionallyCompleteBool_iff_forall
    (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) : IsFunctionallyCompleteBool F ↔
      ∀ (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool), BoolCloneGen F f := Iff.rfl

/-- Graded operation family placing `S` at arity `2` and `∅` elsewhere. -/
@[expose] def binaryOpFamilyBool (S : Set ((Fin 2 → Bool) → Bool)) (k : ℕ) :
    Set ((Fin k → Bool) → Bool) := if h : k = 2 then h ▸ S else ∅

/-- Definitional unfolding of `binaryOpFamilyBool`. -/
lemma binaryOpFamilyBool_def (S : Set ((Fin 2 → Bool) → Bool)) (k : ℕ) :
    binaryOpFamilyBool S k = if h : k = 2 then h ▸ S else ∅ := rfl

/-- Membership in `binaryOpFamilyBool S 2`. -/
@[simp] lemma mem_binaryOpFamilyBool_two {S : Set ((Fin 2 → Bool) → Bool)}
    {f : (Fin 2 → Bool) → Bool} : f ∈ binaryOpFamilyBool S 2 ↔ f ∈ S := by
  simp [binaryOpFamilyBool_def]

/-- `binaryOpFamilyBool S k` is empty for `k ≠ 2`. -/
@[simp] lemma notMem_binaryOpFamilyBool_of_ne {S : Set ((Fin 2 → Bool) → Bool)}
    {k : ℕ} (hk : k ≠ 2) (f : (Fin k → Bool) → Bool) :
    f ∉ binaryOpFamilyBool S k := by simp [binaryOpFamilyBool_def, hk]

/-- Adding a single `m`-ary operation `g` to an existing graded family `F`. -/
@[expose] def insertOpBool (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {m : ℕ} (g : (Fin m → Bool) → Bool) (k : ℕ) : Set ((Fin k → Bool) → Bool) :=
  F k ∪ (if h : k = m then {h ▸ g} else ∅)

/-- Definitional unfolding of `insertOpBool`. -/
lemma insertOpBool_def (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {m : ℕ} (g : (Fin m → Bool) → Bool) (k : ℕ) :
    insertOpBool F g k = F k ∪ (if h : k = m then {h ▸ g} else ∅) := rfl

/-- Inserted operation `g` belongs to `insertOpBool F g m`. -/
@[simp] lemma mem_insertOpBool_self (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {m : ℕ} (g : (Fin m → Bool) → Bool) : g ∈ insertOpBool F g m := by simp [insertOpBool_def]

/-- Inclusion `F k ⊆ insertOpBool F g k`. -/
lemma subset_insertOpBool (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {m : ℕ} (g : (Fin m → Bool) → Bool) (k : ℕ) :
    F k ⊆ insertOpBool F g k := Set.subset_union_left

/-- Unary constant-`false` Boolean connective. -/
@[expose] def constFalseOp : (Fin 1 → Bool) → Bool := fun _ ↦ false

/-- Unary constant-`true` Boolean connective. -/
@[expose] def constTrueOp : (Fin 1 → Bool) → Bool := fun _ ↦ true

/-- Unary Boolean negation connective. -/
@[expose] def notOp : (Fin 1 → Bool) → Bool := fun x ↦ !(x 0)

/-- Binary Boolean conjunction connective. -/
@[expose] def andOp : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1

/-- Binary Boolean disjunction connective. -/
@[expose] def orOp : (Fin 2 → Bool) → Bool := fun x ↦ x 0 || x 1

/-- Binary Boolean exclusive-or connective. -/
@[expose] def xorOp : (Fin 2 → Bool) → Bool := fun x ↦ xor (x 0) (x 1)

/-- Binary Boolean equivalence (XNOR) connective. -/
@[expose] def beqOp : (Fin 2 → Bool) → Bool := fun x ↦ x 0 == x 1

/-- Binary Sheffer stroke (`NAND`) connective. -/
@[expose] def nandOp : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0 && x 1)

/-- Binary Peirce arrow (`NOR`) connective. -/
@[expose] def norOp : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0 || x 1)

/-- Ternary Boolean majority connective. -/
@[expose] def majOp : (Fin 3 → Bool) → Bool :=
  fun x ↦ (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)

@[simp] lemma constFalseOp_apply (x : Fin 1 → Bool) : constFalseOp x = false := rfl

@[simp] lemma constTrueOp_apply (x : Fin 1 → Bool) : constTrueOp x = true := rfl

@[simp] lemma notOp_apply (x : Fin 1 → Bool) : notOp x = !(x 0) := rfl

@[simp] lemma andOp_apply (x : Fin 2 → Bool) : andOp x = (x 0 && x 1) := rfl

@[simp] lemma orOp_apply (x : Fin 2 → Bool) : orOp x = (x 0 || x 1) := rfl

@[simp] lemma xorOp_apply (x : Fin 2 → Bool) : xorOp x = xor (x 0) (x 1) := rfl

@[simp] lemma beqOp_apply (x : Fin 2 → Bool) : beqOp x = (x 0 == x 1) := rfl

@[simp] lemma nandOp_apply (x : Fin 2 → Bool) : nandOp x = !(x 0 && x 1) := rfl

@[simp] lemma norOp_apply (x : Fin 2 → Bool) : norOp x = !(x 0 || x 1) := rfl

@[simp] lemma majOp_apply (x : Fin 3 → Bool) :
    majOp x = ((x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)) := rfl

/-- Post's zero-preserving class $T_0$ on native `Bool`. -/
@[expose] def IsZeroPreservingBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ ↦ false) = false

/-- Definitional unfolding of `IsZeroPreservingBool`. -/
lemma isZeroPreservingBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsZeroPreservingBool f = (f (fun _ ↦ false) = false) := rfl

/-- Membership equivalence for `IsZeroPreservingBool`. -/
@[simp, grind =] lemma isZeroPreservingBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsZeroPreservingBool f ↔ f (fun _ ↦ false) = false := Iff.rfl

/-- Post's one-preserving class $T_1$ on native `Bool`. -/
@[expose] def IsOnePreservingBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ ↦ true) = true

/-- Definitional unfolding of `IsOnePreservingBool`. -/
lemma isOnePreservingBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsOnePreservingBool f = (f (fun _ ↦ true) = true) := rfl

/-- Membership equivalence for `IsOnePreservingBool`. -/
@[simp, grind =] lemma isOnePreservingBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsOnePreservingBool f ↔ f (fun _ ↦ true) = true := Iff.rfl

/-- Post's monotone class $M$ on native `Bool`. -/
@[expose] def IsMonotoneBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y

/-- Definitional unfolding of `IsMonotoneBool`. -/
lemma isMonotoneBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMonotoneBool f = (∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y) := rfl

/-- Membership equivalence for `IsMonotoneBool`. -/
lemma isMonotoneBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMonotoneBool f ↔ ∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y := Iff.rfl

/-- Post's self-dual class $D$ on native `Bool`. -/
@[expose] def IsSelfDualBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, f (fun i ↦ !(x i)) = !(f x)

/-- Definitional unfolding of `IsSelfDualBool`. -/
lemma isSelfDualBool_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfDualBool f = (∀ x : Fin n → Bool, f (fun i ↦ !(x i)) = !(f x)) := rfl

/-- Membership equivalence for `IsSelfDualBool`. -/
lemma isSelfDualBool_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfDualBool f ↔ ∀ x : Fin n → Bool, f (fun i ↦ !(x i)) = !(f x) := Iff.rfl

/-! #### Bridging `BoolCloneGen` and the Five Post Classes to `BooleanFunction.CloneGen` -/

private def toZ2Family (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) (k : ℕ) :
    Set ((Fin k → ZMod 2) → ZMod 2) :=
  toZ2Op '' F k

private lemma mem_toZ2Family_iff {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} {k : ℕ}
    {g : (Fin k → ZMod 2) → ZMod 2} : g ∈ toZ2Family F k ↔ ofZ2Op g ∈ F k := by
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ ?_, fun hg ↦ ⟨ofZ2Op g, hg, toZ2Op_ofZ2Op g⟩⟩
  rw [← hfg, ofZ2Op_toZ2Op]; exact hf

private lemma boolCloneGen_iff_cloneGen (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {n : ℕ} (f : (Fin n → Bool) → Bool) :
    BoolCloneGen F f ↔ BooleanFunction.CloneGen (toZ2Family F) (toZ2Op f) := by
  constructor
  · intro hf; induction hf with
    | proj m i =>
      convert BooleanFunction.CloneGen.proj m i using 1
      ext u; simp only [toZ2Op, BooleanFunction.boolFunEquivZMod2_symm_apply,
        Equiv.apply_symm_apply]
    | gen hg => exact BooleanFunction.CloneGen.gen ⟨_, hg, rfl⟩
    | comp _ _ ihf ihgs =>
      convert BooleanFunction.CloneGen.comp ihf ihgs using 1
      ext u; simp only [toZ2Op]; congr 2; ext j
      rw [BooleanFunction.boolFunEquivZMod2_symm_apply, Equiv.symm_apply_apply]
  · intro hg
    suffices h : ∀ {m : ℕ} (g : (Fin m → ZMod 2) → ZMod 2),
        BooleanFunction.CloneGen (toZ2Family F) g → BoolCloneGen F (ofZ2Op g) by
      simpa [ofZ2Op_toZ2Op] using h (toZ2Op f) hg
    intro m g hg'; induction hg' with
    | proj m i =>
      convert BoolCloneGen.proj m i using 1
      ext x; simp only [ofZ2Op, BooleanFunction.boolFunEquivZMod2_apply, Equiv.symm_apply_apply]
    | gen hmem => exact BoolCloneGen.gen (mem_toZ2Family_iff.mp hmem)
    | comp _ _ ihf ihgs =>
      convert BoolCloneGen.comp ihf ihgs using 1
      ext x; simp only [ofZ2Op]; congr 2; ext j
      rw [BooleanFunction.boolFunEquivZMod2_apply, Equiv.apply_symm_apply]

private lemma isFunctionallyCompleteBool_iff_isFunctionallyComplete
    (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) :
    IsFunctionallyCompleteBool F ↔ BooleanFunction.IsFunctionallyComplete (toZ2Family F) := by
  refine ⟨fun h n g ↦ ?_, fun h n f ↦ ?_⟩
  · rw [← toZ2Op_ofZ2Op g, ← boolCloneGen_iff_cloneGen]; exact h n (ofZ2Op g)
  · rw [boolCloneGen_iff_cloneGen]; exact h n (toZ2Op f)

private lemma exists_toZ2Family_iff (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool))
    {Q : ∀ {k : ℕ}, ((Fin k → ZMod 2) → ZMod 2) → Prop} :
    (∃ k, ∃ g ∈ toZ2Family F k, Q g) ↔ ∃ k, ∃ f ∈ F k, Q (toZ2Op f) :=
  ⟨fun ⟨k, _, ⟨f, hf, rfl⟩, hQ⟩ ↦ ⟨k, f, hf, hQ⟩,
   fun ⟨k, f, hf, hQ⟩ ↦ ⟨k, toZ2Op f, ⟨f, hf, rfl⟩, hQ⟩⟩

private lemma isZeroPreservingBool_iff_zmod2 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsZeroPreservingBool f ↔ BooleanFunction.IsZeroPreserving (toZ2Op f) := by
  rw [isZeroPreservingBool_iff, BooleanFunction.isZeroPreserving_iff]
  have h0 : (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm 0 = fun _ ↦ false := by ext i; rfl
  rw [show toZ2Op f 0 = BooleanFunction.boolEquivZMod2 (f (fun _ ↦ false)) from
    congrArg (fun x ↦ BooleanFunction.boolEquivZMod2 (f x)) h0]
  exact BooleanFunction.boolEquivZMod2.injective.eq_iff.symm

private lemma isOnePreservingBool_iff_zmod2 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsOnePreservingBool f ↔ BooleanFunction.IsOnePreserving (toZ2Op f) := by
  rw [isOnePreservingBool_iff, BooleanFunction.isOnePreserving_iff]
  have h1 : (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm 1 = fun _ ↦ true := by ext i; rfl
  rw [show toZ2Op f 1 = BooleanFunction.boolEquivZMod2 (f (fun _ ↦ true)) from
    congrArg (fun x ↦ BooleanFunction.boolEquivZMod2 (f x)) h1]
  exact BooleanFunction.boolEquivZMod2.injective.eq_iff.symm

private lemma isMonotoneBool_iff_zmod2 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMonotoneBool f ↔ BooleanFunction.IsMonotoneBoolFun (toZ2Op f) := by
  rw [isMonotoneBool_iff, BooleanFunction.isMonotoneBoolFun_iff]
  constructor
  · intro hm u v huv
    have h := hm ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u)
      ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm v) huv
    simpa only [toZ2Op, Equiv.symm_apply_apply] using h
  · intro hm x y hxy
    have h := hm (BooleanFunction.boolFunEquivZMod2 (Fin n) x)
      (BooleanFunction.boolFunEquivZMod2 (Fin n) y) fun i ↦ by
        simpa only [BooleanFunction.boolFunEquivZMod2_apply, Equiv.symm_apply_apply] using hxy i
    simpa only [toZ2Op, Equiv.symm_apply_apply] using h

private lemma isSelfDualBool_iff_zmod2 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfDualBool f ↔ BooleanFunction.IsSelfDualBoolFun (toZ2Op f) := by
  rw [isSelfDualBool_iff, BooleanFunction.isSelfDualBoolFun_iff]
  have hadd1 : ∀ (u : Fin n → ZMod 2),
      (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm (u + 1) =
        fun i ↦ !((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u i) := fun u ↦ by
    ext i; simp only [BooleanFunction.boolFunEquivZMod2_symm_apply, Pi.add_apply, Pi.one_apply,
      BooleanFunction.boolEquivZMod2_symm_apply]
    generalize u i = z; fin_cases z <;> decide
  constructor
  · intro hs u
    have h := congrArg BooleanFunction.boolEquivZMod2
      (hs ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u))
    rw [BooleanFunction.boolEquivZMod2_not] at h
    simpa only [toZ2Op, hadd1] using h
  · intro hs x
    have h := hs (BooleanFunction.boolFunEquivZMod2 (Fin n) x)
    have hnot : (BooleanFunction.boolFunEquivZMod2 (Fin n)).symm
        (BooleanFunction.boolFunEquivZMod2 (Fin n) x + 1) = fun i ↦ !(x i) := by
      rw [hadd1]; ext i; simp only [BooleanFunction.boolFunEquivZMod2_symm_apply,
        BooleanFunction.boolFunEquivZMod2_apply, Equiv.symm_apply_apply]
    simp only [toZ2Op, hnot, Equiv.symm_apply_apply] at h
    rw [← BooleanFunction.boolEquivZMod2_not] at h
    exact BooleanFunction.boolEquivZMod2.injective h

/-- Clone preservation of $T_0$ on native `Bool` (transported from `BooleanFunction`). -/
theorem isZeroPreservingBool_of_boolCloneGen
    {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} (hF : ∀ k : ℕ, ∀ f ∈ F k, IsZeroPreservingBool f)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : BoolCloneGen F f) : IsZeroPreservingBool f :=
  (isZeroPreservingBool_iff_zmod2 f).mpr <|
    BooleanFunction.isZeroPreserving_of_cloneGen
      (fun k g hg ↦ toZ2Op_ofZ2Op g ▸
        (isZeroPreservingBool_iff_zmod2 _).mp (hF k _ (mem_toZ2Family_iff.mp hg)))
      ((boolCloneGen_iff_cloneGen F f).mp hf)

/-- Clone preservation of $T_1$ on native `Bool` (transported from `BooleanFunction`). -/
theorem isOnePreservingBool_of_boolCloneGen
    {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} (hF : ∀ k : ℕ, ∀ f ∈ F k, IsOnePreservingBool f)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : BoolCloneGen F f) : IsOnePreservingBool f :=
  (isOnePreservingBool_iff_zmod2 f).mpr <|
    BooleanFunction.isOnePreserving_of_cloneGen
      (fun k g hg ↦ toZ2Op_ofZ2Op g ▸
        (isOnePreservingBool_iff_zmod2 _).mp (hF k _ (mem_toZ2Family_iff.mp hg)))
      ((boolCloneGen_iff_cloneGen F f).mp hf)

/-- Clone preservation of $M$ on native `Bool` (transported from `BooleanFunction`). -/
theorem isMonotoneBool_of_boolCloneGen
    {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} (hF : ∀ k : ℕ, ∀ f ∈ F k, IsMonotoneBool f)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : BoolCloneGen F f) : IsMonotoneBool f :=
  (isMonotoneBool_iff_zmod2 f).mpr <|
    BooleanFunction.isMonotoneBoolFun_of_cloneGen
      (fun k g hg ↦ toZ2Op_ofZ2Op g ▸
        (isMonotoneBool_iff_zmod2 _).mp (hF k _ (mem_toZ2Family_iff.mp hg)))
      ((boolCloneGen_iff_cloneGen F f).mp hf)

/-- Clone preservation of $D$ on native `Bool` (transported from `BooleanFunction`). -/
theorem isSelfDualBool_of_boolCloneGen
    {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} (hF : ∀ k : ℕ, ∀ f ∈ F k, IsSelfDualBool f)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : BoolCloneGen F f) : IsSelfDualBool f :=
  (isSelfDualBool_iff_zmod2 f).mpr <|
    BooleanFunction.isSelfDualBoolFun_of_cloneGen
      (fun k g hg ↦ toZ2Op_ofZ2Op g ▸
        (isSelfDualBool_iff_zmod2 _).mp (hF k _ (mem_toZ2Family_iff.mp hg)))
      ((boolCloneGen_iff_cloneGen F f).mp hf)

/-- Clone preservation of $L$ on native `Bool` (transported from `BooleanFunction`). -/
theorem isAffineBool_of_boolCloneGen
    {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} (hF : ∀ k : ℕ, ∀ f ∈ F k, IsAffineBool f)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : BoolCloneGen F f) : IsAffineBool f :=
  (isAffineBool_iff_zmod2 f).mpr <|
    BooleanFunction.isAffineBoolFun_of_cloneGen
      (fun k g hg ↦ toZ2Op_ofZ2Op g ▸
        (isAffineBool_iff_zmod2 _).mp (hF k _ (mem_toZ2Family_iff.mp hg)))
      ((boolCloneGen_iff_cloneGen F f).mp hf)

/-- **Post's Functional Completeness Theorem on `Bool`**: a graded family `F` of native Boolean
operations generates every positive-arity Boolean function if and only if `F` escapes all five
maximal Post clones ($T_0$, $T_1$, $M$, $D$, $L$), via
`BooleanFunction.isFunctionallyComplete_iff`. -/
theorem post_functionalCompleteness_fiveMaximalClones (F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)) :
    IsFunctionallyCompleteBool F ↔
      (∃ k, ∃ f ∈ F k, ¬ IsZeroPreservingBool f) ∧ (∃ k, ∃ f ∈ F k, ¬ IsOnePreservingBool f) ∧
      (∃ k, ∃ f ∈ F k, ¬ IsMonotoneBool f) ∧ (∃ k, ∃ f ∈ F k, ¬ IsSelfDualBool f) ∧
      (∃ k, ∃ f ∈ F k, ¬ IsAffineBool f) := by
  rw [isFunctionallyCompleteBool_iff_isFunctionallyComplete,
    BooleanFunction.isFunctionallyComplete_iff]
  simp only [exists_toZ2Family_iff, ← isZeroPreservingBool_iff_zmod2,
    ← isOnePreservingBool_iff_zmod2, ← isSelfDualBool_iff_zmod2,
    ← isMonotoneBool_iff_zmod2, ← isAffineBool_iff_zmod2]
  tauto

/-! #### Strict Incompleteness, Precompleteness (Maximality), and Sheffer Completeness -/

/-- `notOp` escapes $T_0$. -/
theorem not_isZeroPreservingBool_notOp : ¬ IsZeroPreservingBool notOp := fun h ↦ by cases h

/-- `notOp` escapes $T_1$. -/
theorem not_isOnePreservingBool_notOp : ¬ IsOnePreservingBool notOp := fun h ↦ by cases h

/-- `notOp` escapes $M$. -/
theorem not_isMonotoneBool_notOp : ¬ IsMonotoneBool notOp :=
  fun h ↦ absurd (h (fun _ ↦ false) (fun _ ↦ true) fun _ ↦ by decide) (by decide)

/-- `andOp` escapes $D$. -/
theorem not_isSelfDualBool_andOp : ¬ IsSelfDualBool andOp := fun hs ↦ by
  have h := hs ![true, false]; revert h; decide

/-- `andOp` escapes $L$. -/
theorem not_isAffineBool_andOp : ¬ IsAffineBool andOp := fun ha ↦ by
  have h := ha Finset.univ (by decide); revert h; rw [zhegalkinCoeff_def]; decide

/-- The zero-preserving clone $T_0$ is not functionally complete. -/
theorem not_isFunctionallyCompleteBool_zeroPreserving : ¬ IsFunctionallyCompleteBool
    (fun k ↦ {f : (Fin k → Bool) → Bool | IsZeroPreservingBool f}) :=
  (post_functionalCompleteness_fiveMaximalClones _).not.mpr fun ⟨⟨_, _, h, hn⟩, _⟩ ↦ hn h

/-- The one-preserving clone $T_1$ is not functionally complete. -/
theorem not_isFunctionallyCompleteBool_onePreserving : ¬ IsFunctionallyCompleteBool
    (fun k ↦ {f : (Fin k → Bool) → Bool | IsOnePreservingBool f}) :=
  (post_functionalCompleteness_fiveMaximalClones _).not.mpr fun ⟨_, ⟨_, _, h, hn⟩, _⟩ ↦ hn h

/-- The monotone clone $M$ is not functionally complete. -/
theorem not_isFunctionallyCompleteBool_monotone : ¬ IsFunctionallyCompleteBool
    (fun k ↦ {f : (Fin k → Bool) → Bool | IsMonotoneBool f}) :=
  (post_functionalCompleteness_fiveMaximalClones _).not.mpr fun ⟨_, _, ⟨_, _, h, hn⟩, _⟩ ↦ hn h

/-- The self-dual clone $D$ is not functionally complete. -/
theorem not_isFunctionallyCompleteBool_selfDual : ¬ IsFunctionallyCompleteBool
    (fun k ↦ {f : (Fin k → Bool) → Bool | IsSelfDualBool f}) :=
  (post_functionalCompleteness_fiveMaximalClones _).not.mpr
    fun ⟨_, _, _, ⟨_, _, h, hn⟩, _⟩ ↦ hn h

/-- The affine clone $L$ is not functionally complete. -/
theorem not_isFunctionallyCompleteBool_affine : ¬ IsFunctionallyCompleteBool
    (fun k ↦ {f : (Fin k → Bool) → Bool | IsAffineBool f}) :=
  (post_functionalCompleteness_fiveMaximalClones _).not.mpr
    fun ⟨_, _, _, _, ⟨_, _, h, hn⟩⟩ ↦ hn h

private lemma isMonotoneBool_andOp : IsMonotoneBool andOp := fun x y hxy ↦ by
  have h0 := hxy 0; have h1 := hxy 1
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all [andOp]

private lemma not_isMonotoneBool_xorOp : ¬ IsMonotoneBool xorOp :=
  fun h ↦ absurd (h ![true, false] ![true, true] fun i ↦ by fin_cases i <;> decide) (by decide)

private lemma not_isMonotoneBool_beqOp : ¬ IsMonotoneBool beqOp :=
  fun h ↦ absurd (h ![false, false] ![true, false] fun i ↦ by fin_cases i <;> decide) (by decide)

private lemma isAffineBool_constFalse : IsAffineBool constFalseOp :=
  (isAffineBool_iff_exists_linear _).mpr ⟨fun _ ↦ false, false, fun _ ↦ by simp [boolXorFinset]⟩

private lemma isAffineBool_notOp : IsAffineBool notOp :=
  (isAffineBool_iff_exists_linear _).mpr ⟨fun _ ↦ true, true, fun _ ↦ by
    simp [boolXorFinset_singleton]⟩

private lemma isSelfDualBool_majOp : IsSelfDualBool majOp := fun x ↦ by
  simp only [majOp_apply]; cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

private lemma not_isAffineBool_majOp : ¬ IsAffineBool majOp := fun h ↦
  absurd (h ({0, 1} : Finset (Fin 3)) (by decide)) (by rw [zhegalkinCoeff_def]; decide)

private lemma not_t0_constTrue : ¬ IsZeroPreservingBool constTrueOp := fun h ↦ by cases h

private lemma not_t1_constFalse : ¬ IsOnePreservingBool constFalseOp := fun h ↦ by cases h

private lemma not_d_constFalse : ¬ IsSelfDualBool constFalseOp := fun h ↦ by cases h fun _ ↦ false

private lemma not_d_or : ¬ IsSelfDualBool orOp := fun h ↦ by
  have h01 := h ![true, false]; revert h01; decide

private lemma not_l_or : ¬ IsAffineBool orOp := fun ha ↦ by
  have h := ha Finset.univ (by decide); revert h; rw [zhegalkinCoeff_def]; decide

private lemma mem_ins {F : ∀ k : ℕ, Set ((Fin k → Bool) → Bool)} {m : ℕ}
    {g : (Fin m → Bool) → Bool} {k : ℕ} {h : (Fin k → Bool) → Bool}
    {Q : ∀ {j : ℕ}, ((Fin j → Bool) → Bool) → Prop} (hh : h ∈ F k) (hQ : ¬ Q h) :
    ∃ j, ∃ f ∈ insertOpBool F g j, ¬ Q f := ⟨k, h, subset_insertOpBool _ g k hh, hQ⟩

/-- Maximality (precompleteness) of $T_0$: adjoining any non-zero-preserving `g` is complete. -/
theorem isFunctionallyCompleteBool_insert_not_zeroPreserving {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : ¬ IsZeroPreservingBool g) : IsFunctionallyCompleteBool
      (insertOpBool (fun k ↦ {f : (Fin k → Bool) → Bool | IsZeroPreservingBool f}) g) :=
  (post_functionalCompleteness_fiveMaximalClones _).mpr ⟨⟨m, g, mem_insertOpBool_self _ g, hg⟩,
    mem_ins rfl not_t1_constFalse, mem_ins rfl not_isMonotoneBool_xorOp,
    mem_ins rfl not_isSelfDualBool_andOp, mem_ins rfl not_isAffineBool_andOp⟩

/-- Maximality (precompleteness) of $T_1$: adjoining any non-one-preserving `g` is complete. -/
theorem isFunctionallyCompleteBool_insert_not_onePreserving {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : ¬ IsOnePreservingBool g) : IsFunctionallyCompleteBool
      (insertOpBool (fun k ↦ {f : (Fin k → Bool) → Bool | IsOnePreservingBool f}) g) :=
  (post_functionalCompleteness_fiveMaximalClones _).mpr ⟨mem_ins rfl not_t0_constTrue,
    ⟨m, g, mem_insertOpBool_self _ g, hg⟩, mem_ins rfl not_isMonotoneBool_beqOp,
    mem_ins rfl not_d_or, mem_ins rfl not_l_or⟩

/-- Maximality (precompleteness) of $M$: adjoining any non-monotone `g` is complete. -/
theorem isFunctionallyCompleteBool_insert_not_monotone {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : ¬ IsMonotoneBool g) : IsFunctionallyCompleteBool
      (insertOpBool (fun k ↦ {f : (Fin k → Bool) → Bool | IsMonotoneBool f}) g) :=
  (post_functionalCompleteness_fiveMaximalClones _).mpr
    ⟨mem_ins (fun _ _ _ ↦ le_rfl) not_t0_constTrue,
     mem_ins (fun _ _ _ ↦ le_rfl) not_t1_constFalse, ⟨m, g, mem_insertOpBool_self _ g, hg⟩,
     mem_ins isMonotoneBool_andOp not_isSelfDualBool_andOp,
     mem_ins isMonotoneBool_andOp not_isAffineBool_andOp⟩

/-- Maximality (precompleteness) of $D$: adjoining any non-self-dual `g` is complete. -/
theorem isFunctionallyCompleteBool_insert_not_selfDual {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : ¬ IsSelfDualBool g) : IsFunctionallyCompleteBool
      (insertOpBool (fun k ↦ {f : (Fin k → Bool) → Bool | IsSelfDualBool f}) g) :=
  (post_functionalCompleteness_fiveMaximalClones _).mpr
    ⟨mem_ins (fun _ ↦ rfl) not_isZeroPreservingBool_notOp,
     mem_ins (fun _ ↦ rfl) not_isOnePreservingBool_notOp,
     mem_ins (fun _ ↦ rfl) not_isMonotoneBool_notOp, ⟨m, g, mem_insertOpBool_self _ g, hg⟩,
     mem_ins isSelfDualBool_majOp not_isAffineBool_majOp⟩

/-- Maximality (precompleteness) of $L$: adjoining any non-affine `g` is complete. -/
theorem isFunctionallyCompleteBool_insert_not_affine {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : ¬ IsAffineBool g) : IsFunctionallyCompleteBool
      (insertOpBool (fun k ↦ {f : (Fin k → Bool) → Bool | IsAffineBool f}) g) :=
  (post_functionalCompleteness_fiveMaximalClones _).mpr
    ⟨mem_ins isAffineBool_notOp not_isZeroPreservingBool_notOp,
     mem_ins isAffineBool_notOp not_isOnePreservingBool_notOp,
     mem_ins isAffineBool_notOp not_isMonotoneBool_notOp,
     mem_ins isAffineBool_constFalse not_d_constFalse, ⟨m, g, mem_insertOpBool_self _ g, hg⟩⟩

private lemma toZ2Op_nandOp : toZ2Op nandOp = BooleanFunction.boolNandOp := by
  ext x; simp only [toZ2Op, nandOp, BooleanFunction.boolNandOp_apply,
    BooleanFunction.boolFunEquivZMod2_symm_apply]
  generalize x 0 = a; generalize x 1 = b; fin_cases a <;> fin_cases b <;> decide

private lemma toZ2Op_norOp : toZ2Op norOp = BooleanFunction.boolNorOp := by
  ext x; simp only [toZ2Op, norOp, BooleanFunction.boolNorOp_apply,
    BooleanFunction.boolFunEquivZMod2_symm_apply]
  generalize x 0 = a; generalize x 1 = b; fin_cases a <;> fin_cases b <;> decide

private lemma toZ2Family_binaryOpFamilyBool_singleton (f : (Fin 2 → Bool) → Bool) :
    toZ2Family (binaryOpFamilyBool {f}) = BooleanFunction.binaryOpFamily {toZ2Op f} := by
  funext k; ext g
  by_cases hk : k = 2
  · subst hk
    simp only [mem_toZ2Family_iff, mem_binaryOpFamilyBool_two, Set.mem_singleton_iff,
      BooleanFunction.mem_binaryOpFamily_two]
    exact ⟨fun h ↦ by rw [← h, toZ2Op_ofZ2Op], fun h ↦ by rw [h, ofZ2Op_toZ2Op]⟩
  · simp [toZ2Family, hk]

/-- Concrete Sheffer witness: `nandOp` escapes all five maximal Post clones. -/
theorem nandOp_escapes_fiveMaximalClones :
    ¬ IsZeroPreservingBool nandOp ∧ ¬ IsOnePreservingBool nandOp ∧
      ¬ IsMonotoneBool nandOp ∧ ¬ IsSelfDualBool nandOp ∧ ¬ IsAffineBool nandOp :=
  ⟨(fun h ↦ by cases h), (fun h ↦ by cases h),
    fun hm ↦ absurd (hm (fun _ ↦ false) (fun _ ↦ true) fun _ ↦ by decide) (by decide),
    fun hs ↦ by have h := hs ![true, false]; revert h; decide,
    fun ha ↦ by have h := ha Finset.univ (by decide); revert h; rw [zhegalkinCoeff_def]; decide⟩

/-- Concrete Sheffer witness: `norOp` escapes all five maximal Post clones. -/
theorem norOp_escapes_fiveMaximalClones :
    ¬ IsZeroPreservingBool norOp ∧ ¬ IsOnePreservingBool norOp ∧
      ¬ IsMonotoneBool norOp ∧ ¬ IsSelfDualBool norOp ∧ ¬ IsAffineBool norOp :=
  ⟨(fun h ↦ by cases h), (fun h ↦ by cases h),
    fun hm ↦ absurd (hm (fun _ ↦ false) (fun _ ↦ true) fun _ ↦ by decide) (by decide),
    fun hs ↦ by have h := hs ![true, false]; revert h; decide,
    fun ha ↦ by have h := ha Finset.univ (by decide); revert h; rw [zhegalkinCoeff_def]; decide⟩

/-- **Sheffer Classification**: a single binary Boolean operation `{f}` is functionally complete
if and only if `f = nandOp` (Sheffer stroke) or `f = norOp` (Peirce arrow), transported from
`BooleanFunction.isFunctionallyComplete_binarySingleton_iff`. -/
theorem isFunctionallyCompleteBool_binarySingleton_iff (f : (Fin 2 → Bool) → Bool) :
    IsFunctionallyCompleteBool (binaryOpFamilyBool {f}) ↔ f = nandOp ∨ f = norOp := by
  rw [isFunctionallyCompleteBool_iff_isFunctionallyComplete,
    toZ2Family_binaryOpFamilyBool_singleton,
    BooleanFunction.isFunctionallyComplete_binarySingleton_iff,
    ← toZ2Op_nandOp, ← toZ2Op_norOp]
  exact ⟨fun h ↦ h.imp (fun h' ↦ toZ2Op_inj h') (fun h' ↦ toZ2Op_inj h'),
    fun h ↦ h.imp (congrArg toZ2Op) (congrArg toZ2Op)⟩

/-- Binary `nandOp` is functionally complete. -/
theorem isFunctionallyCompleteBool_nandOp :
    IsFunctionallyCompleteBool (binaryOpFamilyBool {nandOp}) :=
  (isFunctionallyCompleteBool_binarySingleton_iff nandOp).mpr (Or.inl rfl)

/-- Binary `norOp` is functionally complete. -/
theorem isFunctionallyCompleteBool_norOp :
    IsFunctionallyCompleteBool (binaryOpFamilyBool {norOp}) :=
  (isFunctionallyCompleteBool_binarySingleton_iff norOp).mpr (Or.inr rfl)

end PostCompletenessAndClones

/-! ### Part 3: Bryant's Canonical Uniqueness Theorem for ROBDDs -/

section ROBDDCanonicity

open PaperLib
open PaperLib.AlgebraicDecisionDiagram (subdiagrams_leaf subdiagrams_branch isReduced_branch
  isOrdered_branch allVarsGt_branch eval_leaf eval_branch eval_reduce isReduced_reduce
  eq_of_isReduced_of_eval_eq)

private abbrev BoolADD (n : ℕ) := AlgebraicDecisionDiagram (Fin n) Bool

/-- Node payload of an ordered binary decision diagram over `n` Boolean variables. -/
inductive BDDNode (n : ℕ) (Node : Type u) : Type u
  | terminal (val : Bool) | branch (var : Fin n) (lo hi : Node)
  deriving DecidableEq, Repr

/-- Functorial map on child node pointers of a `BDDNode`. -/
@[expose] def BDDNode.map {n : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    BDDNode n α → BDDNode n β
  | .terminal val => .terminal val | .branch var lo hi => .branch var (f lo) (f hi)

@[simp] lemma BDDNode.map_terminal {n : ℕ} {α : Type u} {β : Type v} (f : α → β) (v : Bool) :
    (BDDNode.terminal v : BDDNode n α).map f = .terminal v := rfl

@[simp] lemma BDDNode.map_branch {n : ℕ} {α : Type u} {β : Type v} (f : α → β) (v : Fin n)
    (lo hi : α) : (BDDNode.branch v lo hi).map f = .branch v (f lo) (f hi) := rfl

@[simp] lemma BDDNode.map_id {n : ℕ} {α : Type u} (x : BDDNode n α) : x.map id = x := by
  cases x <;> rfl

@[simp] lemma BDDNode.map_comp {n : ℕ} {α : Type u} {β : Type v} {γ : Type w} (f : α → β)
    (g : β → γ) (x : BDDNode n α) : (x.map f).map g = x.map (g ∘ f) := by cases x <;> rfl

/-- Ordered Binary Decision Diagram (`OBDD`) DAG over `n` Boolean variables in universe `u`. -/
structure OBDD (n : ℕ) : Type (u + 1) where
  /-- Type of nodes in the decision DAG. -/
  Node : Type u
  /-- Distinguished root node of the DAG. -/
  root : Node
  /-- Node label: either a Boolean terminal or a branch on a variable index. -/
  kind : Node → BDDNode n Node
  ordered : ∀ (w : Node) (v : Fin n) (lo hi : Node), kind w = .branch v lo hi →
    (∀ v' lo' hi', kind lo = .branch v' lo' hi' → v < v') ∧
    (∀ v' lo' hi', kind hi = .branch v' lo' hi' → v < v')

private def nodeMeasure {n : ℕ} (G : OBDD.{u} n) (w : G.Node) : ℕ :=
  match G.kind w with | .terminal _ => 0 | .branch v _ _ => n - v.val

private lemma nodeMeasure_child_lt {n : ℕ} (G : OBDD.{u} n) {v : Fin n} {c : G.Node}
    (hc : ∀ v' lo' hi', G.kind c = .branch v' lo' hi' → v < v') :
    nodeMeasure G c < n - v.val := by
  rcases hk : G.kind c with _ | ⟨v', _, _⟩ <;>
    [simp [nodeMeasure, hk, Nat.sub_pos_of_lt v.isLt];
     (rw [show nodeMeasure G c = n - v'.val from by simp [nodeMeasure, hk]];
      exact Nat.sub_lt_sub_left v.isLt (hc v' _ _ hk))]

private lemma nodeMeasure_lo_lt {n : ℕ} (G : OBDD.{u} n) {w : G.Node} {v : Fin n} {lo hi : G.Node}
    (hk : G.kind w = .branch v lo hi) : nodeMeasure G lo < nodeMeasure G w :=
  (show nodeMeasure G w = n - v.val from by simp [nodeMeasure, hk]) ▸
    nodeMeasure_child_lt G (G.ordered w v lo hi hk).1

private lemma nodeMeasure_hi_lt {n : ℕ} (G : OBDD.{u} n) {w : G.Node} {v : Fin n} {lo hi : G.Node}
    (hk : G.kind w = .branch v lo hi) : nodeMeasure G hi < nodeMeasure G w :=
  (show nodeMeasure G w = n - v.val from by simp [nodeMeasure, hk]) ▸
    nodeMeasure_child_lt G (G.ordered w v lo hi hk).2

/-- Evaluate an `OBDD` starting from node `w` on Boolean assignment `x : Fin n → Bool`. -/
def OBDD.evalFrom {n : ℕ} (G : OBDD.{u} n) (w : G.Node) (x : Fin n → Bool) : Bool :=
  match _hk : G.kind w with
  | .terminal val => val | .branch v lo hi => if x v then G.evalFrom hi x else G.evalFrom lo x
termination_by nodeMeasure G w
decreasing_by all_goals first | exact nodeMeasure_hi_lt G _hk | exact nodeMeasure_lo_lt G _hk

lemma OBDD.evalFrom_terminal {n : ℕ} (G : OBDD.{u} n) {w : G.Node} {val : Bool}
    (hk : G.kind w = .terminal val) (x : Fin n → Bool) :
    G.evalFrom w x = val := by rw [OBDD.evalFrom, hk]

lemma OBDD.evalFrom_branch {n : ℕ} (G : OBDD.{u} n) {w : G.Node} {v : Fin n} {lo hi : G.Node}
    (hk : G.kind w = .branch v lo hi) (x : Fin n → Bool) :
    G.evalFrom w x = if x v then G.evalFrom hi x else G.evalFrom lo x := by rw [OBDD.evalFrom, hk]

/-- Evaluate an `OBDD` from its root node `G.root`. -/
def OBDD.eval {n : ℕ} (G : OBDD.{u} n) (x : Fin n → Bool) : Bool := G.evalFrom G.root x

lemma OBDD.eval_def {n : ℕ} (G : OBDD.{u} n) (x : Fin n → Bool) :
    G.eval x = G.evalFrom G.root x := by rw [OBDD.eval]

/-- Reachability from `G.root` in the DAG of `G`. -/
inductive OBDD.Reachable {n : ℕ} (G : OBDD.{u} n) : G.Node → Prop where
  | root : G.Reachable G.root
  | lo {w : G.Node} {v : Fin n} {lo hi : G.Node} :
      G.Reachable w → G.kind w = .branch v lo hi → G.Reachable lo
  | hi {w : G.Node} {v : Fin n} {lo hi : G.Node} :
      G.Reachable w → G.kind w = .branch v lo hi → G.Reachable hi

/-- Every node in `G.Node` is reachable from `G.root`. -/
@[expose] def OBDD.IsReachable {n : ℕ} (G : OBDD.{u} n) : Prop := ∀ w : G.Node, G.Reachable w

lemma OBDD.isReachable_def {n : ℕ} (G : OBDD.{u} n) :
    G.IsReachable = ∀ w : G.Node, G.Reachable w := rfl

@[simp, grind =] lemma OBDD.isReachable_iff {n : ℕ} (G : OBDD.{u} n) :
    G.IsReachable ↔ ∀ w : G.Node, G.Reachable w := Iff.rfl

/-- An `OBDD` is reduced when it has no redundant tests (`lo ≠ hi`) and maximal sharing. -/
@[expose] def OBDD.IsReduced {n : ℕ} (G : OBDD.{u} n) : Prop :=
  (∀ w v lo hi, G.kind w = .branch v lo hi → lo ≠ hi) ∧ Function.Injective G.kind

lemma OBDD.isReduced_def {n : ℕ} (G : OBDD.{u} n) : G.IsReduced =
    ((∀ w v lo hi, G.kind w = .branch v lo hi → lo ≠ hi) ∧ Function.Injective G.kind) := rfl

@[simp, grind =] lemma OBDD.isReduced_iff {n : ℕ} (G : OBDD.{u} n) : G.IsReduced ↔
    (∀ w v lo hi, G.kind w = .branch v lo hi → lo ≠ hi) ∧ Function.Injective G.kind := Iff.rfl

/-- Root- and structure-preserving DAG isomorphism between two `OBDD`s over `n` variables. -/
structure ROBDDIso {n : ℕ} (G₁ : OBDD.{u} n) (G₂ : OBDD.{v} n) : Type (max u v) where
  /-- Underlying bijection between node types. -/
  equiv : G₁.Node ≃ G₂.Node
  map_root : equiv G₁.root = G₂.root
  map_kind : ∀ w : G₁.Node, G₂.kind (equiv w) = (G₁.kind w).map equiv

@[ext] theorem ROBDDIso.ext {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n} {e₁ e₂ : ROBDDIso G₁ G₂}
    (h : e₁.equiv = e₂.equiv) : e₁ = e₂ := by cases e₁; cases e₂; congr

/-- Reflexive identity isomorphism of an `OBDD`. -/
def ROBDDIso.refl {n : ℕ} (G : OBDD.{u} n) : ROBDDIso G G :=
  ⟨Equiv.refl G.Node, rfl, fun _ ↦ by simp⟩

/-- Inverse of an `OBDD` DAG isomorphism. -/
def ROBDDIso.symm {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n} (e : ROBDDIso G₁ G₂) :
    ROBDDIso G₂ G₁ where
  equiv := e.equiv.symm; map_root := e.equiv.symm_apply_eq.mpr e.map_root.symm
  map_kind w' := by
    have hk := e.map_kind (e.equiv.symm w'); rw [Equiv.apply_symm_apply] at hk
    cases h : G₁.kind (e.equiv.symm w') <;> rw [h] at hk <;> [rw [hk]; (rw [hk]; simp)]; rfl

/-- Composition of two `OBDD` DAG isomorphisms. -/
def ROBDDIso.trans {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n} {G₃ : OBDD.{w} n}
    (e₁ : ROBDDIso G₁ G₂) (e₂ : ROBDDIso G₂ G₃) : ROBDDIso G₁ G₃ :=
  ⟨e₁.equiv.trans e₂.equiv, by simp [e₁.map_root, e₂.map_root],
    fun x ↦ by simp only [Equiv.trans_apply, e₂.map_kind, e₁.map_kind, BDDNode.map_comp]; rfl⟩

private lemma evalFrom_iso {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n}
    (e : ROBDDIso G₁ G₂) (x : Fin n → Bool) (w : G₁.Node) :
    G₂.evalFrom (e.equiv w) x = G₁.evalFrom w x := by
  rcases hk : G₁.kind w with val | ⟨var, lo, hi⟩
  · rw [G₂.evalFrom_terminal (by rw [e.map_kind, hk, BDDNode.map_terminal]),
      G₁.evalFrom_terminal hk]
  · have _ := nodeMeasure_lo_lt G₁ hk; have _ := nodeMeasure_hi_lt G₁ hk
    rw [G₂.evalFrom_branch (by rw [e.map_kind, hk, BDDNode.map_branch]), G₁.evalFrom_branch hk,
      evalFrom_iso e x lo, evalFrom_iso e x hi]
termination_by nodeMeasure G₁ w

/-- Isomorphic `OBDD`s evaluate to the exact same Boolean function. -/
theorem ROBDDIso.eval_eq {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n} (e : ROBDDIso G₁ G₂) :
    G₁.eval = G₂.eval := by
  ext x; rw [OBDD.eval_def, OBDD.eval_def, ← e.map_root]; exact (evalFrom_iso e x G₁.root).symm

/-- Every `ROBDDIso` out of a reachable `OBDD` is uniquely determined on `Node`. -/
theorem robdd_iso_unique {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n}
    (hR : G₁.IsReachable) (e₁ e₂ : ROBDDIso G₁ G₂) : e₁.equiv = e₂.equiv := by
  ext w; suffices h : ∀ u : G₁.Node, G₁.Reachable u → e₁.equiv u = e₂.equiv u from h w (hR w)
  intro u hu; induction hu with
  | root => exact e₁.map_root.trans e₂.map_root.symm
  | @lo u' _ _ _ _ hk ih | @hi u' _ _ _ _ hk ih =>
    have h1 := e₁.map_kind u'; have h2 := e₂.map_kind u'
    rw [hk, BDDNode.map_branch, ih] at h1; rw [hk, BDDNode.map_branch] at h2
    injection (h1.symm.trans h2)

/-! #### Bridging `OBDD`s and Reduced Ordered ADDs (`AlgebraicDecisionDiagram`) -/

private def toADDFrom {n : ℕ} (G : OBDD.{u} n) (w : G.Node) : BoolADD n :=
  match _hk : G.kind w with
  | .terminal val => .leaf val | .branch v lo hi => .branch v (toADDFrom G lo) (toADDFrom G hi)
termination_by nodeMeasure G w
decreasing_by all_goals first | exact nodeMeasure_hi_lt G _hk | exact nodeMeasure_lo_lt G _hk

private lemma toADDFrom_terminal {n : ℕ} (G : OBDD.{u} n) {w : G.Node} {val : Bool}
    (hk : G.kind w = .terminal val) : toADDFrom G w = .leaf val := by rw [toADDFrom, hk]

private lemma toADDFrom_branch {n : ℕ} (G : OBDD.{u} n) {w : G.Node} {v : Fin n} {lo hi : G.Node}
    (hk : G.kind w = .branch v lo hi) :
    toADDFrom G w = .branch v (toADDFrom G lo) (toADDFrom G hi) := by rw [toADDFrom, hk]

private lemma eval_toADDFrom {n : ℕ} (G : OBDD.{u} n) (w : G.Node) (x : Fin n → Bool) :
    (toADDFrom G w).eval x = G.evalFrom w x := by
  rcases hk : G.kind w with val | ⟨var, lo, hi⟩
  · rw [toADDFrom_terminal G hk, G.evalFrom_terminal hk]; rfl
  · have _ := nodeMeasure_lo_lt G hk; have _ := nodeMeasure_hi_lt G hk
    rw [toADDFrom_branch G hk, G.evalFrom_branch hk, eval_branch, eval_toADDFrom G lo x,
      eval_toADDFrom G hi x]
termination_by nodeMeasure G w

private lemma isOrdered_toADDFrom_and_gt {n : ℕ} (G : OBDD.{u} n) (w : G.Node) :
    (toADDFrom G w).IsOrdered ∧ (∀ u : Fin n,
      (∀ v lo hi, G.kind w = .branch v lo hi → u < v) → (toADDFrom G w).AllVarsGt u) := by
  rcases hk : G.kind w with val | ⟨var, lo, hi⟩
  · rw [toADDFrom_terminal G hk]; exact ⟨by simp, fun _ _ ↦ by simp⟩
  · have _ := nodeMeasure_lo_lt G hk; have _ := nodeMeasure_hi_lt G hk
    have ilo := isOrdered_toADDFrom_and_gt G lo; have ihi := isOrdered_toADDFrom_and_gt G hi
    have hlo := ilo.2 var (G.ordered w var lo hi hk).1
    have hhi := ihi.2 var (G.ordered w var lo hi hk).2
    rw [toADDFrom_branch G hk]; exact ⟨by simp [hlo, hhi, ilo.1, ihi.1], fun u hu ↦ by
      have huv := hu var lo hi rfl; simp [huv, hlo.mono huv, hhi.mono huv]⟩
termination_by nodeMeasure G w

private lemma toADDFrom_injective_aux {n : ℕ} (G : OBDD.{u} n) (hinj : Function.Injective G.kind)
    (w₁ w₂ : G.Node) : toADDFrom G w₁ = toADDFrom G w₂ → w₁ = w₂ := by
  intro heq; rcases hk₁ : G.kind w₁ with v₁ | ⟨v₁, lo₁, hi₁⟩ <;>
    rcases hk₂ : G.kind w₂ with v₂ | ⟨v₂, lo₂, hi₂⟩
  · rw [toADDFrom_terminal G hk₁, toADDFrom_terminal G hk₂] at heq; injection heq with hv
    exact hinj (hk₁.trans (hv ▸ hk₂.symm))
  · rw [toADDFrom_terminal G hk₁, toADDFrom_branch G hk₂] at heq; cases heq
  · rw [toADDFrom_branch G hk₁, toADDFrom_terminal G hk₂] at heq; cases heq
  · rw [toADDFrom_branch G hk₁, toADDFrom_branch G hk₂] at heq; injection heq with hv hlo hhi
    subst hv; have _ := nodeMeasure_lo_lt G hk₁; have _ := nodeMeasure_lo_lt G hk₂
    have _ := nodeMeasure_hi_lt G hk₁; have _ := nodeMeasure_hi_lt G hk₂
    cases toADDFrom_injective_aux G hinj lo₁ lo₂ hlo
    cases toADDFrom_injective_aux G hinj hi₁ hi₂ hhi; exact hinj (hk₁.trans hk₂.symm)
termination_by nodeMeasure G w₁ + nodeMeasure G w₂

private lemma isReduced_toADDFrom {n : ℕ} {G : OBDD.{u} n} (hRed : G.IsReduced) (w : G.Node) :
    (toADDFrom G w).IsReduced := by
  rcases hk : G.kind w with val | ⟨var, lo, hi⟩
  · rw [toADDFrom_terminal G hk]; simp
  · have _ := nodeMeasure_lo_lt G hk; have _ := nodeMeasure_hi_lt G hk
    have hord := (isOrdered_toADDFrom_and_gt G w).1
    rw [toADDFrom_branch G hk, isOrdered_branch] at hord
    rw [toADDFrom_branch G hk, isReduced_branch]
    exact ⟨fun heq ↦ hRed.1 w var lo hi hk (toADDFrom_injective_aux G hRed.2 _ _ heq),
      hord.1, hord.2.1, isReduced_toADDFrom hRed lo, isReduced_toADDFrom hRed hi⟩
termination_by nodeMeasure G w

private lemma subdiagrams_trans {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A B C : AlgebraicDecisionDiagram V α} (hAB : A ∈ B.subdiagrams) (hBC : B ∈ C.subdiagrams) :
    A ∈ C.subdiagrams := by
  induction C with
  | leaf _ => rw [subdiagrams_leaf, Finset.mem_singleton] at hBC; subst hBC; exact hAB
  | branch _ _ _ ih_lo ih_hi =>
    rw [subdiagrams_branch, Finset.mem_insert, Finset.mem_union] at hBC
    rcases hBC with rfl | hlo | hhi <;>
      [exact hAB; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih_lo hlo));
       exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih_hi hhi))]

private lemma subdiagrams_mem_lo {V α : Type*} [DecidableEq V] [DecidableEq α] {v : V}
    {lo hi D : AlgebraicDecisionDiagram V α} (h : .branch v lo hi ∈ D.subdiagrams) :
    lo ∈ D.subdiagrams := subdiagrams_trans ((subdiagrams_branch v lo hi).symm ▸
  Finset.mem_insert_of_mem (Finset.mem_union_left _ lo.self_mem_subdiagrams)) h

private lemma subdiagrams_mem_hi {V α : Type*} [DecidableEq V] [DecidableEq α] {v : V}
    {lo hi D : AlgebraicDecisionDiagram V α} (h : .branch v lo hi ∈ D.subdiagrams) :
    hi ∈ D.subdiagrams := subdiagrams_trans ((subdiagrams_branch v lo hi).symm ▸
  Finset.mem_insert_of_mem (Finset.mem_union_right _ hi.self_mem_subdiagrams)) h

private lemma toADDFrom_mem_subdiagrams {n : ℕ} {G : OBDD.{u} n}
    (hR : G.IsReachable) (w : G.Node) : toADDFrom G w ∈ (toADDFrom G G.root).subdiagrams := by
  suffices h : ∀ u : G.Node, G.Reachable u →
      toADDFrom G u ∈ (toADDFrom G G.root).subdiagrams from h w (hR w)
  intro u hu; induction hu with
  | root => exact (toADDFrom G G.root).self_mem_subdiagrams
  | @lo u' _ _ _ _ hk ih => rw [toADDFrom_branch G hk] at ih; exact subdiagrams_mem_lo ih
  | @hi u' _ _ _ _ hk ih => rw [toADDFrom_branch G hk] at ih; exact subdiagrams_mem_hi ih

private lemma mem_subdiagrams_exists_toADDFrom {n : ℕ} (G : OBDD.{u} n) :
    ∀ D' : BoolADD n, (∃ w : G.Node, toADDFrom G w = D') →
      ∀ A ∈ D'.subdiagrams, ∃ w : G.Node, toADDFrom G w = A
  | .leaf _, ⟨w, hw⟩, A, hA => by
    rw [subdiagrams_leaf, Finset.mem_singleton] at hA; subst hA; exact ⟨w, hw⟩
  | .branch _ loD hiD, ⟨w, hw⟩, A, hA => by
    rcases hk : G.kind w with _ | ⟨_, lo, hi⟩
    · rw [toADDFrom_terminal G hk] at hw; cases hw
    · rw [toADDFrom_branch G hk] at hw; injection hw with hv hlo hhi
      rw [subdiagrams_branch, Finset.mem_insert, Finset.mem_union] at hA
      rcases hA with rfl | hlo' | hhi' <;>
        [exact ⟨w, by rw [toADDFrom_branch G hk, hv, hlo, hhi]⟩;
         exact mem_subdiagrams_exists_toADDFrom G loD ⟨lo, hlo⟩ A hlo';
         exact mem_subdiagrams_exists_toADDFrom G hiD ⟨hi, hhi⟩ A hhi']

private noncomputable def toSubdiagramEquiv {n : ℕ} {G : OBDD.{u} n}
    (hR : G.IsReachable) (hRed : G.IsReduced) :
    G.Node ≃ { A : BoolADD n // A ∈ (toADDFrom G G.root).subdiagrams } :=
  Equiv.ofBijective (fun w ↦ ⟨toADDFrom G w, toADDFrom_mem_subdiagrams hR w⟩)
    ⟨fun _ _ h ↦ toADDFrom_injective_aux G hRed.2 _ _ (Subtype.ext_iff.mp h), fun ⟨A, hA⟩ ↦
      let ⟨w, hw⟩ := mem_subdiagrams_exists_toADDFrom G (toADDFrom G G.root) ⟨G.root, rfl⟩ A hA
      ⟨w, Subtype.ext hw⟩⟩

/-- **Bryant's Canonical Uniqueness Theorem for ROBDDs**: two reachable, reduced `OBDD`s evaluate
to the same Boolean function if and only if they are isomorphic via `ROBDDIso`, and any such
isomorphism is unique. -/
theorem robdd_bryantCanonical_uniqueUpToIso {n : ℕ} {G₁ : OBDD.{u} n} {G₂ : OBDD.{v} n}
    (hR₁ : G₁.IsReachable) (hRed₁ : G₁.IsReduced) (hR₂ : G₂.IsReachable) (hRed₂ : G₂.IsReduced) :
    (G₁.eval = G₂.eval ↔ Nonempty (ROBDDIso G₁ G₂)) ∧
      (G₁.eval = G₂.eval → ∀ e₁ e₂ : ROBDDIso G₁ G₂, e₁.equiv = e₂.equiv) := by
  refine ⟨⟨fun heval ↦ ?_, fun ⟨e⟩ ↦ e.eval_eq⟩, fun _ e₁ e₂ ↦ robdd_iso_unique hR₁ e₁ e₂⟩
  have hADD_eq : toADDFrom G₁ G₁.root = toADDFrom G₂ G₂.root :=
    eq_of_isReduced_of_eval_eq (isReduced_toADDFrom hRed₁ G₁.root)
      (isReduced_toADDFrom hRed₂ G₂.root) fun x ↦ by
        rw [eval_toADDFrom, eval_toADDFrom]; exact congr_fun heval x
  let eqv := ((toSubdiagramEquiv hR₁ hRed₁).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hADD_eq])).trans (toSubdiagramEquiv hR₂ hRed₂).symm
  have htoADD : ∀ w : G₁.Node, toADDFrom G₂ (eqv w) = toADDFrom G₁ w := fun w ↦
    congrArg Subtype.val ((toSubdiagramEquiv hR₂ hRed₂).apply_symm_apply _)
  refine ⟨⟨eqv, toADDFrom_injective_aux G₂ hRed₂.2 _ _ ((htoADD G₁.root).trans hADD_eq),
    fun w ↦ ?_⟩⟩
  have htw := htoADD w
  rcases hk₁ : G₁.kind w with val | ⟨var, lo, hi⟩ <;>
    rcases hk₂ : G₂.kind (eqv w) with val' | ⟨var', lo', hi'⟩
  · rw [toADDFrom_terminal G₁ hk₁, toADDFrom_terminal G₂ hk₂] at htw; injection htw with hv
    rw [hv, BDDNode.map_terminal]
  · rw [toADDFrom_terminal G₁ hk₁, toADDFrom_branch G₂ hk₂] at htw; cases htw
  · rw [toADDFrom_branch G₁ hk₁, toADDFrom_terminal G₂ hk₂] at htw; cases htw
  · rw [toADDFrom_branch G₁ hk₁, toADDFrom_branch G₂ hk₂] at htw; injection htw with hv hlo hhi
    subst hv; rw [toADDFrom_injective_aux G₂ hRed₂.2 _ _ (hlo.trans (htoADD lo).symm),
      toADDFrom_injective_aux G₂ hRed₂.2 _ _ (hhi.trans (htoADD hi).symm), BDDNode.map_branch]

/-! #### Canonical Construction `buildROBDD` via Reduced ADDs -/

private def rawTreeOfFun {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∀ (k : ℕ) (_ : k ≤ n), (Fin n → Bool) → BoolADD n
  | 0, _, a => .leaf (f a)
  | r + 1, hr, a => .branch ⟨n - (r + 1), by omega⟩
      (rawTreeOfFun f r (by omega) (Function.update a ⟨n - (r + 1), by omega⟩ false))
      (rawTreeOfFun f r (by omega) (Function.update a ⟨n - (r + 1), by omega⟩ true))

private lemma eval_rawTreeOfFun {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (a b : Fin n → Bool),
      (rawTreeOfFun f k hk a).eval b = f (fun i ↦ if i.val < n - k then a i else b i)
  | 0, _, a, b => by
    simp only [rawTreeOfFun, eval_leaf, Nat.sub_zero]; congr 1; ext i; simp [i.isLt]
  | r + 1, hr, a, b => by
    simp only [rawTreeOfFun, eval_branch]
    split_ifs with hb <;>
      (rw [eval_rawTreeOfFun f r (by omega) _ b]; congr 1; ext i; split_ifs with h1 h2 <;>
        [rw [Function.update_of_ne fun h ↦
            by have hv := congrArg Fin.val h; dsimp only at hv; omega];
         (rw [show i = ⟨n - (r + 1), by omega⟩ from Fin.ext (by dsimp only; omega),
            Function.update_self]; first | exact hb.symm | exact (Bool.eq_false_iff.mpr hb).symm);
         omega; rfl])

private lemma isReduced_of_mem_subdiagrams {V α : Type*} [DecidableEq V] [DecidableEq α] [LT V]
    {D : AlgebraicDecisionDiagram V α} (hD : D.IsReduced) :
    ∀ {A : AlgebraicDecisionDiagram V α}, A ∈ D.subdiagrams → A.IsReduced := by
  induction D with
  | leaf _ => intro A hA; rw [subdiagrams_leaf, Finset.mem_singleton] at hA; subst hA; exact hD
  | branch v lo hi ih_lo ih_hi =>
    intro A hA; rw [subdiagrams_branch, Finset.mem_insert, Finset.mem_union] at hA
    rcases (isReduced_branch v lo hi).mp hD with ⟨_, _, _, hlo, hhi⟩
    rcases hA with rfl | hAlo | hAhi <;> [exact hD; exact ih_lo hlo hAlo; exact ih_hi hhi hAhi]

private def obddOfReducedADD {n : ℕ} (D : BoolADD n) (hD : D.IsReduced) : OBDD.{0} n where
  Node := { A : BoolADD n // A ∈ D.subdiagrams }; root := ⟨D, D.self_mem_subdiagrams⟩
  kind A := match hA : A.1 with
    | .leaf val => .terminal val
    | .branch v lo hi =>
      .branch v ⟨lo, subdiagrams_mem_lo (hA ▸ A.2)⟩ ⟨hi, subdiagrams_mem_hi (hA ▸ A.2)⟩
  ordered := by
    rintro ⟨A, hA⟩ v lo hi hk; cases A with
    | leaf _ => simp at hk
    | branch v₀ lo₀ hi₀ =>
      dsimp only at hk; injection hk with hv hlo hhi; subst hv
      rcases (isReduced_branch v₀ lo₀ hi₀).mp (isReduced_of_mem_subdiagrams hD hA) with
        ⟨_, hgl, hgh, _, _⟩
      refine ⟨?_, ?_⟩ <;> intro v' _ _ hk'
      · rw [← hlo] at hk'; cases lo₀ with | leaf _ => simp at hk' | branch _ _ _ =>
          injection hk' with hv'; subst hv'; exact ((allVarsGt_branch v₀ _ _ _).mp hgl).1
      · rw [← hhi] at hk'; cases hi₀ with | leaf _ => simp at hk' | branch _ _ _ =>
          injection hk' with hv'; subst hv'; exact ((allVarsGt_branch v₀ _ _ _).mp hgh).1

private lemma isReachable_obddOfReducedADD {n : ℕ} (D : BoolADD n) (hD : D.IsReduced) :
    (obddOfReducedADD D hD).IsReachable := by
  intro ⟨A, hA⟩
  suffices h : ∀ B hB, (obddOfReducedADD D hD).Reachable ⟨B, hB⟩ → ∀ X hX, X ∈ B.subdiagrams →
      (obddOfReducedADD D hD).Reachable ⟨X, hX⟩ from h D D.self_mem_subdiagrams .root A hA hA
  intro B; induction B with
  | leaf _ =>
    intro _ hR _ _ hX; rw [subdiagrams_leaf, Finset.mem_singleton] at hX; subst hX; exact hR
  | branch v lo hi ih_lo ih_hi =>
    intro hB hR X hX hXB; rw [subdiagrams_branch, Finset.mem_insert, Finset.mem_union] at hXB
    have hk : (obddOfReducedADD D hD).kind ⟨.branch v lo hi, hB⟩ =
        .branch v ⟨lo, subdiagrams_mem_lo hB⟩ ⟨hi, subdiagrams_mem_hi hB⟩ := rfl
    rcases hXB with rfl | h | h <;> [exact hR;
      exact ih_lo (subdiagrams_mem_lo hB) (.lo hR hk) X hX h;
      exact ih_hi (subdiagrams_mem_hi hB) (.hi hR hk) X hX h]

private lemma isReduced_obddOfReducedADD {n : ℕ} (D : BoolADD n) (hD : D.IsReduced) :
    (obddOfReducedADD D hD).IsReduced := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA⟩ v lo hi hk heq; cases A with
    | leaf _ => simp [obddOfReducedADD] at hk
    | branch v₀ lo₀ hi₀ =>
      dsimp only [obddOfReducedADD] at hk; injection hk with _ hlo hhi
      have hne := ((isReduced_branch v₀ lo₀ hi₀).mp (isReduced_of_mem_subdiagrams hD hA)).1
      rw [← hlo, ← hhi] at heq; exact hne (Subtype.ext_iff.mp heq)
  · rintro ⟨A₁, _⟩ ⟨A₂, _⟩ hk; cases A₁ <;> cases A₂ <;>
      simp only [obddOfReducedADD, reduceCtorEq, BDDNode.terminal.injEq,
        BDDNode.branch.injEq, Subtype.mk.injEq] at hk
    · subst hk; rfl
    · rcases hk with ⟨rfl, rfl, rfl⟩; rfl

private lemma evalFrom_obddOfReducedADD {n : ℕ} (D : BoolADD n) (hD : D.IsReduced)
    (x : Fin n → Bool) : ∀ (A : BoolADD n) (hA : A ∈ D.subdiagrams),
      (obddOfReducedADD D hD).evalFrom ⟨A, hA⟩ x = A.eval x
  | .leaf val, hA => (obddOfReducedADD D hD).evalFrom_terminal
      (rfl : (obddOfReducedADD D hD).kind ⟨.leaf val, hA⟩ = .terminal val) x
  | .branch v lo hi, hA => by
    have hk : (obddOfReducedADD D hD).kind ⟨.branch v lo hi, hA⟩ =
        .branch v ⟨lo, subdiagrams_mem_lo hA⟩ ⟨hi, subdiagrams_mem_hi hA⟩ := rfl
    rw [(obddOfReducedADD D hD).evalFrom_branch hk, eval_branch,
      evalFrom_obddOfReducedADD D hD x lo _, evalFrom_obddOfReducedADD D hD x hi _]

/-- Canonical reduced ordered binary decision diagram representing `f : (Fin n → Bool) → Bool`. -/
def buildROBDD {n : ℕ} (f : (Fin n → Bool) → Bool) : OBDD.{0} n :=
  obddOfReducedADD (rawTreeOfFun f n le_rfl (fun _ ↦ false)).reduce (isReduced_reduce _)

/-- Canonical `buildROBDD f` has all nodes reachable from the root. -/
theorem isReachable_buildROBDD {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (buildROBDD f).IsReachable := isReachable_obddOfReducedADD _ _

/-- Canonical `buildROBDD f` satisfies the reducedness invariant. -/
theorem isReduced_buildROBDD {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (buildROBDD f).IsReduced := isReduced_obddOfReducedADD _ _

@[simp] theorem eval_buildROBDD_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (buildROBDD f).eval x = f x := by
  change (obddOfReducedADD (rawTreeOfFun f n le_rfl (fun _ ↦ false)).reduce _).evalFrom
    ⟨(rawTreeOfFun f n le_rfl (fun _ ↦ false)).reduce, _⟩ x = f x
  rw [evalFrom_obddOfReducedADD, eval_reduce, eval_rawTreeOfFun f n le_rfl (fun _ ↦ false) x,
    Nat.sub_self]; simp

@[simp] theorem eval_buildROBDD {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (buildROBDD f).eval = f := funext (eval_buildROBDD_apply f)

/-- Every Boolean function `f : (Fin n → Bool) → Bool` admits a reachable, reduced `OBDD`
representation. -/
theorem exists_robdd_representing {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ G : OBDD.{0} n, G.IsReachable ∧ G.IsReduced ∧ G.eval = f :=
  ⟨buildROBDD f, isReachable_buildROBDD f, isReduced_buildROBDD f, eval_buildROBDD f⟩
end ROBDDCanonicity

/-! ### Part 4: Concrete Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- Concrete Zhegalkin ANF witness for `andOp`: `zhegalkinCoeff andOp S = decide (S = univ)`. -/
theorem zhegalkinCoeff_andOp (S : Finset (Fin 2)) :
    zhegalkinCoeff andOp S = decide (S = Finset.univ) :=
  (by decide : ∀ T : Finset (Fin 2), zhegalkinCoeff andOp T = decide (T = Finset.univ)) S

/-- Concrete Zhegalkin ANF witness for `xorOp`: `zhegalkinCoeff xorOp S = decide (S.card = 1)`. -/
theorem zhegalkinCoeff_xorOp (S : Finset (Fin 2)) :
    zhegalkinCoeff xorOp S = decide (S.card = 1) :=
  (by decide : ∀ T : Finset (Fin 2), zhegalkinCoeff xorOp T = decide (T.card = 1)) S

/-- Witness that `xorOp` belongs to Post's affine clone $L$. -/
theorem isAffineBool_xorOp : IsAffineBool xorOp := (isAffineBool_iff _).mpr fun S hS ↦ by
  rw [zhegalkinCoeff_xorOp]; exact decide_eq_false (by omega)

/-- Concrete 5-node `OBDD` witness representing 2-variable `xorOp`. -/
@[expose] def xorROBDD : OBDD.{0} 2 where
  Node := Fin 5; root := 0
  kind | 0 => .branch 0 1 2 | 1 => .branch 1 3 4 | 2 => .branch 1 4 3
       | 3 => .terminal false | 4 => .terminal true
  ordered := by intro w v lo hi hk; fin_cases w <;> dsimp only at hk <;> cases hk <;>
    (constructor <;> intro v' lo' hi' h' <;> cases h' <;> decide)

/-- Every node in `xorROBDD` is reachable from the root. -/
theorem isReachable_xorROBDD : xorROBDD.IsReachable := by
  intro w; change Fin 5 at w; fin_cases w <;>
    first | exact .root | exact .lo .root rfl | exact .hi .root rfl |
      exact .lo (.lo .root rfl) rfl | exact .hi (.lo .root rfl) rfl

/-- `xorROBDD` is reduced (no redundant tests and injective node labels). -/
theorem isReduced_xorROBDD : xorROBDD.IsReduced := by
  refine ⟨fun w v lo hi hk heq ↦ ?_, fun w₁ w₂ hk ↦ ?_⟩
  · change Fin 5 at w; fin_cases w <;> dsimp only [xorROBDD] at hk <;> cases hk <;>
      exact absurd (Fin.ext_iff.mp heq) (by decide)
  · change Fin 5 at w₁ w₂; fin_cases w₁ <;> fin_cases w₂ <;> first | rfl |
      (dsimp only [xorROBDD] at hk; simp [Fin.ext_iff] at hk)

/-- `xorROBDD` evaluates to binary `xorOp`. -/
theorem eval_xorROBDD : xorROBDD.eval = xorOp := by
  have hk0 : xorROBDD.kind xorROBDD.root = (.branch 0 1 2 : BDDNode 2 (Fin 5)) := rfl
  have hk1 : xorROBDD.kind (1 : Fin 5) = (.branch 1 3 4 : BDDNode 2 (Fin 5)) := rfl
  have hk2 : xorROBDD.kind (2 : Fin 5) = (.branch 1 4 3 : BDDNode 2 (Fin 5)) := rfl
  ext x; rw [OBDD.eval_def, xorROBDD.evalFrom_branch hk0, xorROBDD.evalFrom_branch hk1,
    xorROBDD.evalFrom_branch hk2,
    xorROBDD.evalFrom_terminal (rfl : xorROBDD.kind (3 : Fin 5) = .terminal false),
    xorROBDD.evalFrom_terminal (rfl : xorROBDD.kind (4 : Fin 5) = .terminal true), xorOp_apply]
  cases x 0 <;> cases x 1 <;> rfl

/-- Canonical isomorphism between `xorROBDD` and `buildROBDD xorOp`. -/
theorem nonempty_robddIso_xorROBDD_buildROBDD : Nonempty (ROBDDIso xorROBDD (buildROBDD xorOp)) :=
  ((robdd_bryantCanonical_uniqueUpToIso isReachable_xorROBDD isReduced_xorROBDD
    (isReachable_buildROBDD xorOp) (isReduced_buildROBDD xorOp)).1).mp
    (eval_xorROBDD.trans (eval_buildROBDD xorOp).symm)

/-- Minimal 1-node `OBDD` for the constant-`false` unary function. -/
@[expose] def constFalseOBDDMinimal : OBDD.{0} 1 where
  Node := Fin 1; root := 0; kind _ := .terminal false; ordered _ _ _ _ hk := by cases hk

/-- Non-reduced 2-node `OBDD` for the constant-`false` unary function with `branch 0 1 1`. -/
@[expose] def constFalseOBDDRedundant : OBDD.{0} 1 where
  Node := Fin 2; root := 0; kind w := if w = 0 then .branch 0 1 1 else .terminal false
  ordered := by
    intro w v lo hi hk; fin_cases w <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
      Fin.reduceFinMk, one_ne_zero, BDDNode.branch.injEq, reduceCtorEq] at hk
    rcases hk with ⟨rfl, rfl, rfl⟩
    exact ⟨fun v' lo' hi' h' ↦ by simp at h', fun v' lo' hi' h' ↦ by simp at h'⟩

/-- Concrete witness showing that dropping `IsReduced` breaks Bryant canonical uniqueness. -/
theorem nonReduced_obdd_breaks_uniqueness :
    constFalseOBDDMinimal.IsReachable ∧ constFalseOBDDRedundant.IsReachable ∧
    constFalseOBDDMinimal.eval = constFalseOBDDRedundant.eval ∧
    ¬ constFalseOBDDRedundant.IsReduced ∧
    ¬ Nonempty (ROBDDIso constFalseOBDDMinimal constFalseOBDDRedundant) := by
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, ?_, fun hr ↦ hr.1 (0 : Fin 2) 0 (1 : Fin 2) (1 : Fin 2) rfl rfl,
    fun ⟨e⟩ ↦ by have h : Fintype.card (Fin 1) = Fintype.card (Fin 2) :=
      Fintype.card_congr e.equiv; simp at h⟩
  · change Fin 1 at w; fin_cases w; exact .root
  · change Fin 2 at w; fin_cases w <;> first | exact .root | exact .lo .root rfl
  · ext x; rw [OBDD.eval_def, OBDD.eval_def,
      constFalseOBDDMinimal.evalFrom_terminal
        (rfl : constFalseOBDDMinimal.kind constFalseOBDDMinimal.root = .terminal false),
      constFalseOBDDRedundant.evalFrom_branch
        (rfl : constFalseOBDDRedundant.kind constFalseOBDDRedundant.root =
          (.branch 0 1 1 : BDDNode 1 (Fin 2))),
      constFalseOBDDRedundant.evalFrom_terminal
        (rfl : constFalseOBDDRedundant.kind (1 : Fin 2) = .terminal false)]
    cases x 0 <;> rfl
end Witnesses

end Data.SuffixCarrylessPost
