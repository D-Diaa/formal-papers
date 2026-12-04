module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Eval.Defs

import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Straight-Line Algebraic Circuits, Horner Synthesis, and Complexity Classes

This module develops straight-line fan-in-two algebraic DAG circuits (`PaperLib.AlgebraicCircuit`)
over coefficient semirings `F` and variable types `σ`, node-count complexity (`nodeSize`),
evaluation and multivariate polynomial semantics (`eval`, `toMvPolynomial`), structural combinators
(`ofConst`, `ofVar`, `appendNode`, `appendCircuit`, `add`, `mul`, `sumFin`, `prodFin`, `pow`,
`rename`, `partialEval`, `subst`), polynomial synthesis (`horner`, `mvHorner`, `monomial`,
`sparse`), variable-support and exponential degree bounds, and the complexity class
`PaperLib.InCircuitClass` under standard Lean axioms.

## Main definitions

- `PaperLib.AlgNode`, `PaperLib.AlgebraicCircuit`: stage-`k` DAG nodes and topologically ordered
  straight-line algebraic circuits.
- `PaperLib.AlgebraicCircuit.nodeSize`, `PaperLib.AlgebraicCircuit.eval`,
  `PaperLib.AlgebraicCircuit.toMvPolynomial`: node size and polynomial semantics.
- `PaperLib.AlgebraicCircuit.add`, `PaperLib.AlgebraicCircuit.mul`,
  `PaperLib.AlgebraicCircuit.sumFin`, `PaperLib.AlgebraicCircuit.rename`,
  `PaperLib.AlgebraicCircuit.partialEval`, `PaperLib.AlgebraicCircuit.subst`: circuit combinators.
- `PaperLib.AlgebraicCircuit.horner`, `PaperLib.AlgebraicCircuit.mvHorner`,
  `PaperLib.AlgebraicCircuit.monomial`, `PaperLib.AlgebraicCircuit.sparse`: univariate Horner,
  multivariate Horner, monomial, and sparse synthesis.
- `PaperLib.InCircuitClass`: class of `n`-variate polynomials of total degree at most `d` computed
  by algebraic circuits of node size at most `s`.

## Main results

- `PaperLib.AlgebraicCircuit.eval_toMvPolynomial`,
  `PaperLib.AlgebraicCircuit.card_vars_toMvPolynomial_le_nodeSize`,
  `PaperLib.AlgebraicCircuit.totalDegree_toMvPolynomial_le_two_pow`: semantic soundness,
  essential-variable bound, and `2 ^ predSize` syntactic degree bound.
- `PaperLib.AlgebraicCircuit.nodeSize_subst_le`, `PaperLib.AlgebraicCircuit.nodeSize_horner_le`,
  `PaperLib.AlgebraicCircuit.nodeSize_mvHorner_le`, `PaperLib.AlgebraicCircuit.nodeSize_sparse_le`:
  node-size bounds for substitution and synthesis.
- `PaperLib.inCircuitClass_sumFin`, `PaperLib.inCircuitClass_partialEval`,
  `PaperLib.inCircuitClass_subst`: closure properties of `InCircuitClass`.

## References

* P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften 315, Springer, 1997, ISBN `978-3-540-60582-9`,
  `doi:10.1007/978-3-662-03338-8`.
* A. Shpilka, A. Yehudayoff, *Arithmetic circuits: A survey of recent results and open questions*,
  Found. Trends Theor. Comput. Sci. 5(3–4):207–388, 2010, `doi:10.1561/0400000039`.
-/

public section

namespace PaperLib

/-- A node at stage `k : ℕ` of a straight-line algebraic circuit over `F` and `σ`. -/
inductive AlgNode (F σ : Type*) (k : ℕ) : Type _ where
  /-- Constant node carrying scalar `c : F`. -/
  | const (c : F) : AlgNode F σ k
  /-- Variable node reading input variable `x : σ`. -/
  | var (x : σ) : AlgNode F σ k
  /-- Binary addition node summing earlier nodes `i, j : Fin k`. -/
  | add (i j : Fin k) : AlgNode F σ k
  /-- Binary multiplication node multiplying earlier nodes `i, j : Fin k`. -/
  | mul (i j : Fin k) : AlgNode F σ k
  deriving DecidableEq

namespace AlgNode

variable {F R S σ τ υ : Type*} {k m : ℕ}

/-- Embeds a stage-`k` node as a stage-`m` node when `k ≤ m`. -/
def castLE (h : k ≤ m) : AlgNode F σ k → AlgNode F σ m
  | .const c => .const c
  | .var x => .var x
  | .add i j => .add (i.castLE h) (j.castLE h)
  | .mul i j => .mul (i.castLE h) (j.castLE h)

@[simp, grind =] theorem castLE_const (h : k ≤ m) (c : F) :
    (const c : AlgNode F σ k).castLE h = .const c := by rfl
@[simp, grind =] theorem castLE_var (h : k ≤ m) (x : σ) :
    (var x : AlgNode F σ k).castLE h = .var x := by rfl
@[simp, grind =] theorem castLE_add (h : k ≤ m) (i j : Fin k) :
    (add i j : AlgNode F σ k).castLE h = .add (i.castLE h) (j.castLE h) := by rfl
@[simp, grind =] theorem castLE_mul (h : k ≤ m) (i j : Fin k) :
    (mul i j : AlgNode F σ k).castLE h = .mul (i.castLE h) (j.castLE h) := by rfl
@[simp, grind =] theorem castLE_rfl (nd : AlgNode F σ k) : nd.castLE le_rfl = nd := by
  cases nd <;> rfl

/-- Shifts all earlier-node indices of a stage-`k` node upward by `s : ℕ`. -/
def shiftNodes (s : ℕ) : AlgNode F σ k → AlgNode F σ (s + k)
  | .const c => .const c
  | .var x => .var x
  | .add i j => .add ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩
  | .mul i j => .mul ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩

@[simp, grind =] theorem shiftNodes_const (s : ℕ) (c : F) :
    (const c : AlgNode F σ k).shiftNodes s = .const c := by rfl
@[simp, grind =] theorem shiftNodes_var (s : ℕ) (x : σ) :
    (var x : AlgNode F σ k).shiftNodes s = .var x := by rfl
@[simp, grind =] theorem shiftNodes_add (s : ℕ) (i j : Fin k) :
    (add i j : AlgNode F σ k).shiftNodes s =
      .add ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩ := by rfl
@[simp, grind =] theorem shiftNodes_mul (s : ℕ) (i j : Fin k) :
    (mul i j : AlgNode F σ k).shiftNodes s =
      .mul ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩ := by rfl

/-- Relabels input variables along `f : σ → τ` on a stage-`k` node. -/
def mapInput (f : σ → τ) : AlgNode F σ k → AlgNode F τ k
  | .const c => .const c
  | .var x => .var (f x)
  | .add i j => .add i j
  | .mul i j => .mul i j

@[simp, grind =] theorem mapInput_const (f : σ → τ) (c : F) :
    (const c : AlgNode F σ k).mapInput f = .const c := by rfl
@[simp, grind =] theorem mapInput_var (f : σ → τ) (x : σ) :
    (var x : AlgNode F σ k).mapInput f = .var (f x) := by rfl
@[simp, grind =] theorem mapInput_add (f : σ → τ) (i j : Fin k) :
    (add i j : AlgNode F σ k).mapInput f = .add i j := by rfl
@[simp, grind =] theorem mapInput_mul (f : σ → τ) (i j : Fin k) :
    (mul i j : AlgNode F σ k).mapInput f = .mul i j := by rfl
@[simp, grind =] theorem mapInput_id (nd : AlgNode F σ k) : nd.mapInput id = nd := by
  cases nd <;> rfl
@[simp, grind =] theorem mapInput_comp (g : τ → υ) (f : σ → τ) (nd : AlgNode F σ k) :
    (nd.mapInput f).mapInput g = nd.mapInput (g ∘ f) := by cases nd <;> rfl

/-- Evaluates a stage-`k` node in `(R, +, *)` along `φ : F → R` and `v : σ → R`. -/
def evalVal [Add R] [Mul R] (φ : F → R) (v : σ → R) (prev : Fin k → R) : AlgNode F σ k → R
  | .const c => φ c
  | .var x => v x
  | .add i j => prev i + prev j
  | .mul i j => prev i * prev j

@[simp, grind =] theorem evalVal_const [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (prev : Fin k → R) (c : F) : (const c : AlgNode F σ k).evalVal φ v prev = φ c := by rfl
@[simp, grind =] theorem evalVal_var [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (prev : Fin k → R) (x : σ) : (var x : AlgNode F σ k).evalVal φ v prev = v x := by rfl
@[simp, grind =] theorem evalVal_add [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (prev : Fin k → R) (i j : Fin k) :
    (add i j : AlgNode F σ k).evalVal φ v prev = prev i + prev j := by rfl
@[simp, grind =] theorem evalVal_mul [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (prev : Fin k → R) (i j : Fin k) :
    (mul i j : AlgNode F σ k).evalVal φ v prev = prev i * prev j := by rfl
@[simp, grind =] theorem evalVal_castLE [Add R] [Mul R] (h : k ≤ m) (φ : F → R) (v : σ → R)
    (prev : Fin m → R) (nd : AlgNode F σ k) :
    (nd.castLE h).evalVal φ v prev = nd.evalVal φ v (fun j ↦ prev (j.castLE h)) := by
  cases nd <;> rfl
@[simp, grind =] theorem evalVal_shiftNodes [Add R] [Mul R] (s : ℕ) (φ : F → R) (v : σ → R)
    (prev : Fin (s + k) → R) (nd : AlgNode F σ k) : (nd.shiftNodes s).evalVal φ v prev =
      nd.evalVal φ v (fun j ↦ prev ⟨s + j.val, by omega⟩) := by cases nd <;> rfl
@[simp, grind =] theorem evalVal_mapInput [Add R] [Mul R] (f : σ → τ) (φ : F → R) (v : τ → R)
    (prev : Fin k → R) (nd : AlgNode F σ k) :
    (nd.mapInput f).evalVal φ v prev = nd.evalVal φ (v ∘ f) prev := by cases nd <;> rfl

/-- Compatibility of `evalVal` with any map preserving `+` and `*`. -/
theorem map_evalVal [Add R] [Mul R] [Add S] [Mul S] (ψ : R → S)
    (hadd : ∀ a b, ψ (a + b) = ψ a + ψ b) (hmul : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (φ : F → R) (v : σ → R) (prev : Fin k → R) (nd : AlgNode F σ k) :
    ψ (nd.evalVal φ v prev) = nd.evalVal (ψ ∘ φ) (ψ ∘ v) (ψ ∘ prev) := by
  cases nd with
  | const _ => rfl
  | var _ => rfl
  | add i j => exact hadd (prev i) (prev j)
  | mul i j => exact hmul (prev i) (prev j)

end AlgNode

/-- A straight-line algebraic DAG circuit over `F` and `σ` with `predSize + 1` nodes. -/
@[ext]
structure AlgebraicCircuit (F σ : Type*) where
  /-- One less than the total number of nodes in the circuit. -/
  predSize : ℕ
  /-- Topologically ordered node array; node `k` references only earlier nodes in `Fin k`. -/
  nodes : (k : Fin (predSize + 1)) → AlgNode F σ k.val

namespace AlgebraicCircuit

section Basics

variable {F R S σ : Type*}

/-- Total number of nodes in an algebraic circuit (`C.predSize + 1`). -/
@[expose] def nodeSize (C : AlgebraicCircuit F σ) : ℕ := C.predSize + 1

/-- Every algebraic circuit has node size at least `1`. -/
theorem one_le_nodeSize (C : AlgebraicCircuit F σ) : 1 ≤ C.nodeSize :=
  Nat.le_add_left 1 C.predSize

/-- Every algebraic circuit has positive node size. -/
theorem nodeSize_pos (C : AlgebraicCircuit F σ) : 0 < C.nodeSize :=
  Nat.succ_pos C.predSize

instance instNontrivial [Nonempty F] : Nontrivial (AlgebraicCircuit F σ) :=
  let c : F := Classical.arbitrary F
  ⟨⟨0, fun _ ↦ .const c⟩, ⟨1, fun k ↦ if hk : k.val = 0 then .const c
    else .add ⟨0, Nat.pos_of_ne_zero hk⟩ ⟨0, Nat.pos_of_ne_zero hk⟩⟩,
    fun h ↦ Nat.zero_ne_one (congrArg predSize h)⟩

/-- Evaluates node `k` of circuit `C` in `(R, +, *)` along `φ : F → R` and `v : σ → R`. -/
def nodeEval [Add R] [Mul R] (φ : F → R) (v : σ → R) (C : AlgebraicCircuit F σ)
    (k : Fin C.nodeSize) : R :=
  (C.nodes ⟨k.val, k.isLt⟩).evalVal φ v
    (fun j : Fin k.val ↦ C.nodeEval φ v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

private lemma nodeEval_eq [Add R] [Mul R] (φ : F → R) (v : σ → R) (C : AlgebraicCircuit F σ)
    (k : Fin C.nodeSize) : C.nodeEval φ v k = (C.nodes ⟨k.val, k.isLt⟩).evalVal φ v
      (fun j : Fin k.val ↦ C.nodeEval φ v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [nodeEval]

private lemma nodeEval_congr_prefix [Add R] [Mul R] (φ : F → R) (v : σ → R)
    {C₁ C₂ : AlgebraicCircuit F σ} {m : ℕ} (hm₁ : m ≤ C₁.nodeSize) (hm₂ : m ≤ C₂.nodeSize)
    (hn : ∀ (i : ℕ) (hi : i < m),
      C₁.nodes ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.nodes ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (k : ℕ) (hk : k < m) :
    C₁.nodeEval φ v ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.nodeEval φ v ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [nodeEval_eq, nodeEval_eq, hn n hk]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

private lemma nodeEval_map [Add R] [Mul R] [Add S] [Mul S] (ψ : R → S)
    (hadd : ∀ a b, ψ (a + b) = ψ a + ψ b) (hmul : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (φ : F → R) (v : σ → R) (C : AlgebraicCircuit F σ) (k : Fin C.nodeSize) :
    ψ (C.nodeEval φ v k) = C.nodeEval (ψ ∘ φ) (ψ ∘ v) k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn; rw [nodeEval_eq, nodeEval_eq, AlgNode.map_evalVal ψ hadd hmul]
    congr 1; ext j; exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Value computed at node `k` of circuit `C` over semiring `F`. -/
def nodeVal [Semiring F] (C : AlgebraicCircuit F σ) (v : σ → F) (k : Fin C.nodeSize) : F :=
  C.nodeEval id v k

/-- Output value computed by circuit `C` over semiring `F` at valuation `v : σ → F`. -/
def eval [Semiring F] (C : AlgebraicCircuit F σ) (v : σ → F) : F :=
  C.nodeVal v ⟨C.predSize, C.predSize.lt_succ_self⟩

/-- Multivariate polynomial computed at node `k` of circuit `C`. -/
noncomputable def nodePoly [CommSemiring F] (C : AlgebraicCircuit F σ) (k : Fin C.nodeSize) :
    MvPolynomial σ F := C.nodeEval MvPolynomial.C MvPolynomial.X k

private lemma nodePoly_eq [CommSemiring F] (C : AlgebraicCircuit F σ) (k : Fin C.nodeSize) :
    C.nodePoly k = (C.nodes ⟨k.val, k.isLt⟩).evalVal MvPolynomial.C MvPolynomial.X
      (fun j : Fin k.val ↦ C.nodePoly ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.nodeEval_eq MvPolynomial.C MvPolynomial.X k

@[simp, grind =] theorem eval_nodePoly [CommSemiring F] (C : AlgebraicCircuit F σ) (v : σ → F)
    (k : Fin C.nodeSize) : MvPolynomial.eval v (C.nodePoly k) = C.nodeVal v k := by
  rw [nodePoly, C.nodeEval_map (MvPolynomial.eval v) (fun _ _ ↦ map_add _ _ _)
    (fun _ _ ↦ map_mul _ _ _)]
  congr 1 <;> [ext c; ext x] <;> simp

/-- Multivariate polynomial computed by the output node of circuit `C`. -/
noncomputable def toMvPolynomial [CommSemiring F] (C : AlgebraicCircuit F σ) :
    MvPolynomial σ F := C.nodePoly ⟨C.predSize, C.predSize.lt_succ_self⟩

/-- Evaluating `C.toMvPolynomial` at `v : σ → F` equals `C.eval v`. -/
@[simp, grind =] theorem eval_toMvPolynomial [CommSemiring F] (C : AlgebraicCircuit F σ)
    (v : σ → F) : MvPolynomial.eval v C.toMvPolynomial = C.eval v :=
  C.eval_nodePoly v ⟨C.predSize, C.predSize.lt_succ_self⟩

private lemma nodePoly_const [CommSemiring F] {C : AlgebraicCircuit F σ} {k : Fin C.nodeSize}
    {c : F} (hk : C.nodes ⟨k.val, k.isLt⟩ = .const c) : C.nodePoly k = MvPolynomial.C c := by
  rw [nodePoly_eq, hk, AlgNode.evalVal_const]

private lemma nodePoly_var [CommSemiring F] {C : AlgebraicCircuit F σ} {k : Fin C.nodeSize}
    {x : σ} (hk : C.nodes ⟨k.val, k.isLt⟩ = .var x) : C.nodePoly k = MvPolynomial.X x := by
  rw [nodePoly_eq, hk, AlgNode.evalVal_var]

private lemma nodePoly_add [CommSemiring F] {C : AlgebraicCircuit F σ} {k : Fin C.nodeSize}
    {i j : Fin k.val} (hk : C.nodes ⟨k.val, k.isLt⟩ = .add i j) : C.nodePoly k =
      C.nodePoly ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ +
        C.nodePoly ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ := by
  rw [nodePoly_eq, hk, AlgNode.evalVal_add]

private lemma nodePoly_mul [CommSemiring F] {C : AlgebraicCircuit F σ} {k : Fin C.nodeSize}
    {i j : Fin k.val} (hk : C.nodes ⟨k.val, k.isLt⟩ = .mul i j) : C.nodePoly k =
      C.nodePoly ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ *
        C.nodePoly ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ := by
  rw [nodePoly_eq, hk, AlgNode.evalVal_mul]

private lemma totalDegree_nodePoly_le_two_pow [CommSemiring F] (C : AlgebraicCircuit F σ)
    (k : Fin C.nodeSize) : (C.nodePoly k).totalDegree ≤ 2 ^ k.val := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    cases hnd : C.nodes ⟨k.val, k.isLt⟩ with
    | const c => simp [nodePoly_const hnd, MvPolynomial.totalDegree_C]
    | var x =>
      rw [nodePoly_var hnd, MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans
        (by simpa using Nat.one_le_two_pow)
    | add i j =>
      rw [nodePoly_add hnd]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (ih i.val i.isLt ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ rfl).trans
          (Nat.pow_le_pow_right Nat.two_pos i.isLt.le)
      · exact (ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl).trans
          (Nat.pow_le_pow_right Nat.two_pos j.isLt.le)
    | mul i j =>
      rw [nodePoly_mul hnd]
      have hk1 : 1 ≤ k.val := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      have hi := (ih i.val i.isLt ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ rfl).trans
        (Nat.pow_le_pow_right Nat.two_pos (Nat.le_sub_one_of_lt i.isLt))
      have hj := (ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl).trans
        (Nat.pow_le_pow_right Nat.two_pos (Nat.le_sub_one_of_lt j.isLt))
      calc
        (C.nodePoly ⟨i.val, _⟩ * C.nodePoly ⟨j.val, _⟩).totalDegree
          ≤ 2 ^ (k.val - 1) + 2 ^ (k.val - 1) :=
            (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hi hj)
        _ = 2 ^ k.val := by
            conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
            ring

/-- The total degree of `C.toMvPolynomial` is at most `2 ^ C.predSize`. -/
theorem totalDegree_toMvPolynomial_le_two_pow [CommSemiring F] (C : AlgebraicCircuit F σ) :
    C.toMvPolynomial.totalDegree ≤ 2 ^ C.predSize :=
  C.totalDegree_nodePoly_le_two_pow ⟨C.predSize, C.predSize.lt_succ_self⟩

end Basics

section Combinators

variable {F R σ τ υ : Type*}

/-- Single-node circuit outputting constant scalar `c : F`. -/
def ofConst (c : F) : AlgebraicCircuit F σ where
  predSize := 0
  nodes _ := .const c

@[simp, grind =] theorem nodeSize_ofConst (c : F) :
    (ofConst c : AlgebraicCircuit F σ).nodeSize = 1 := by rfl
@[simp, grind =] theorem eval_ofConst [Semiring F] (c : F) (v : σ → F) :
    (ofConst c : AlgebraicCircuit F σ).eval v = c := by rw [eval, nodeVal, nodeEval_eq]; rfl
@[simp, grind =] theorem toMvPolynomial_ofConst [CommSemiring F] (c : F) :
    (ofConst c : AlgebraicCircuit F σ).toMvPolynomial = MvPolynomial.C c := by
  rw [toMvPolynomial, nodePoly_const (hk := rfl)]

/-- Single-node circuit outputting input variable `x : σ`. -/
def ofVar (x : σ) : AlgebraicCircuit F σ where
  predSize := 0
  nodes _ := .var x

@[simp, grind =] theorem nodeSize_ofVar (x : σ) :
    (ofVar x : AlgebraicCircuit F σ).nodeSize = 1 := by rfl
@[simp, grind =] theorem eval_ofVar [Semiring F] (x : σ) (v : σ → F) :
    (ofVar x : AlgebraicCircuit F σ).eval v = v x := by rw [eval, nodeVal, nodeEval_eq]; rfl
@[simp, grind =] theorem toMvPolynomial_ofVar [CommSemiring F] (x : σ) :
    (ofVar x : AlgebraicCircuit F σ).toMvPolynomial = MvPolynomial.X x := by
  rw [toMvPolynomial, nodePoly_var (hk := rfl)]

/-- Appends one stage-`C.nodeSize` node `nd` as the new output node of `C`. -/
def appendNode (C : AlgebraicCircuit F σ) (nd : AlgNode F σ C.nodeSize) :
    AlgebraicCircuit F σ where
  predSize := C.nodeSize
  nodes k :=
    if hk : k.val < C.nodeSize then C.nodes ⟨k.val, hk⟩ else nd.castLE (Nat.not_lt.mp hk)

@[simp, grind =] theorem nodeSize_appendNode (C : AlgebraicCircuit F σ)
    (nd : AlgNode F σ C.nodeSize) : (C.appendNode nd).nodeSize = C.nodeSize + 1 := by rfl

private lemma nodes_appendNode_lt (C : AlgebraicCircuit F σ) (nd : AlgNode F σ C.nodeSize)
    (k : Fin ((C.appendNode nd).predSize + 1)) (hk : k.val < C.nodeSize) :
    (C.appendNode nd).nodes k = C.nodes ⟨k.val, hk⟩ := by simp only [appendNode, hk, ↓reduceDIte]

private lemma nodeEval_appendNode_lt [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (C : AlgebraicCircuit F σ) (nd : AlgNode F σ C.nodeSize) {i : ℕ} (hi : i < C.nodeSize) :
    (C.appendNode nd).nodeEval φ v ⟨i, by simp only [nodeSize_appendNode]; omega⟩ =
      C.nodeEval φ v ⟨i, hi⟩ :=
  nodeEval_congr_prefix φ v (by simp only [nodeSize_appendNode]; omega) le_rfl
    (fun m hm ↦ C.nodes_appendNode_lt nd ⟨m, by change m < C.nodeSize + 1; omega⟩ hm) i hi

private lemma nodePoly_appendNode_lt [CommSemiring F] (C : AlgebraicCircuit F σ)
    (nd : AlgNode F σ C.nodeSize) {i : ℕ} (hi : i < C.nodeSize) :
    (C.appendNode nd).nodePoly ⟨i, by simp only [nodeSize_appendNode]; omega⟩ =
      C.nodePoly ⟨i, hi⟩ := C.nodeEval_appendNode_lt MvPolynomial.C MvPolynomial.X nd hi

private lemma nodeEval_appendNode_last [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (C : AlgebraicCircuit F σ) (nd : AlgNode F σ C.nodeSize) :
    (C.appendNode nd).nodeEval φ v
        ⟨(C.appendNode nd).predSize, (C.appendNode nd).predSize.lt_succ_self⟩ =
      nd.evalVal φ v (fun j ↦ C.nodeEval φ v j) := by
  rw [nodeEval_eq]
  have hnd : (C.appendNode nd).nodes
      ⟨(C.appendNode nd).predSize, (C.appendNode nd).predSize.lt_succ_self⟩ = nd := by
    simp only [appendNode, lt_self_iff_false, ↓reduceDIte, AlgNode.castLE_rfl]
  rw [hnd]; congr 1; ext j; exact C.nodeEval_appendNode_lt φ v nd j.isLt

@[simp, grind =] theorem eval_appendNode [Semiring F] (C : AlgebraicCircuit F σ)
    (nd : AlgNode F σ C.nodeSize) (v : σ → F) :
    (C.appendNode nd).eval v = nd.evalVal id v (fun j ↦ C.nodeVal v j) :=
  C.nodeEval_appendNode_last id v nd

@[simp, grind =] theorem toMvPolynomial_appendNode [CommSemiring F] (C : AlgebraicCircuit F σ)
    (nd : AlgNode F σ C.nodeSize) : (C.appendNode nd).toMvPolynomial =
      nd.evalVal MvPolynomial.C MvPolynomial.X (fun j ↦ C.nodePoly j) :=
  C.nodeEval_appendNode_last MvPolynomial.C MvPolynomial.X nd

/-- Concatenates circuit `C` followed by shifted circuit `D`, with output equal to `D`'s output. -/
def appendCircuit (C D : AlgebraicCircuit F σ) : AlgebraicCircuit F σ where
  predSize := C.nodeSize + D.predSize
  nodes k :=
    if hk : k.val < C.nodeSize then C.nodes ⟨k.val, hk⟩
    else ((D.nodes ⟨k.val - C.nodeSize, by
      have hk' := k.isLt; change k.val - C.nodeSize < D.predSize + 1; omega⟩).shiftNodes
      C.nodeSize).castLE (Nat.add_sub_of_le (Nat.not_lt.mp hk)).le

@[simp, grind =] theorem nodeSize_appendCircuit (C D : AlgebraicCircuit F σ) :
    (C.appendCircuit D).nodeSize = C.nodeSize + D.nodeSize := by
  simp only [nodeSize, appendCircuit]; omega

private lemma nodes_appendCircuit_add (C D : AlgebraicCircuit F σ) (m : ℕ) (hm : m < D.nodeSize) :
    (C.appendCircuit D).nodes ⟨C.nodeSize + m, by
      change C.nodeSize + m < C.nodeSize + D.predSize + 1; change m < D.predSize + 1 at hm
      omega⟩ = (D.nodes ⟨m, hm⟩).shiftNodes C.nodeSize := by
  simp only [appendCircuit, show ¬ C.nodeSize + m < C.nodeSize by omega, ↓reduceDIte]
  have aux : ∀ a (ha : a < D.predSize + 1) (heq : a = m) hle,
      ((D.nodes ⟨a, ha⟩).shiftNodes C.nodeSize).castLE hle =
        (D.nodes ⟨m, hm⟩).shiftNodes C.nodeSize := fun _ _ heq _ ↦ by
    subst heq; exact AlgNode.castLE_rfl _
  exact aux _ _ (Nat.add_sub_cancel_left C.nodeSize m) _

private lemma nodeEval_appendCircuit_left [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (C D : AlgebraicCircuit F σ) {i : ℕ} (hi : i < C.nodeSize) :
    (C.appendCircuit D).nodeEval φ v ⟨i, by simp only [nodeSize_appendCircuit]; omega⟩ =
      C.nodeEval φ v ⟨i, hi⟩ :=
  nodeEval_congr_prefix φ v (by simp only [nodeSize_appendCircuit]; omega) le_rfl
    (fun m hm ↦ by simp only [appendCircuit, hm, ↓reduceDIte]) i hi

private lemma nodeEval_appendCircuit_right [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (C D : AlgebraicCircuit F σ) {i : ℕ} (hi : i < D.nodeSize) :
    (C.appendCircuit D).nodeEval φ v
        ⟨C.nodeSize + i, by simp only [nodeSize_appendCircuit]; omega⟩ =
      D.nodeEval φ v ⟨i, hi⟩ := by
  induction i using Nat.strongRecOn with
  | ind m ih =>
    rw [nodeEval_eq, nodeEval_eq, C.nodes_appendCircuit_add D m hi, AlgNode.evalVal_shiftNodes]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hi)

@[simp, grind =] theorem eval_appendCircuit [Semiring F] (C D : AlgebraicCircuit F σ) (v : σ → F) :
    (C.appendCircuit D).eval v = D.eval v :=
  C.nodeEval_appendCircuit_right id v D D.predSize.lt_succ_self

@[simp, grind =] theorem toMvPolynomial_appendCircuit [CommSemiring F]
    (C D : AlgebraicCircuit F σ) : (C.appendCircuit D).toMvPolynomial = D.toMvPolynomial :=
  C.nodeEval_appendCircuit_right MvPolynomial.C MvPolynomial.X D D.predSize.lt_succ_self

/-- Binary addition combinator concatenating `C₁` and `C₂` with a terminal `AlgNode.add`. -/
def add (C₁ C₂ : AlgebraicCircuit F σ) : AlgebraicCircuit F σ :=
  (C₁.appendCircuit C₂).appendNode
    (.add ⟨C₁.predSize, by rw [nodeSize_appendCircuit]; unfold nodeSize; omega⟩
      ⟨C₁.nodeSize + C₂.predSize, by rw [nodeSize_appendCircuit]; unfold nodeSize; omega⟩)

@[simp, grind =] theorem nodeSize_add (C₁ C₂ : AlgebraicCircuit F σ) :
    (C₁.add C₂).nodeSize = C₁.nodeSize + C₂.nodeSize + 1 := by
  simp only [add, nodeSize_appendNode, nodeSize_appendCircuit]
@[simp, grind =] theorem eval_add [Semiring F] (C₁ C₂ : AlgebraicCircuit F σ) (v : σ → F) :
    (C₁.add C₂).eval v = C₁.eval v + C₂.eval v := by
  rw [add, eval, nodeVal, (C₁.appendCircuit C₂).nodeEval_appendNode_last, AlgNode.evalVal_add]
  exact congrArg₂ (· + ·) (C₁.nodeEval_appendCircuit_left id v C₂ C₁.predSize.lt_succ_self)
    (C₁.nodeEval_appendCircuit_right id v C₂ C₂.predSize.lt_succ_self)
@[simp, grind =] theorem toMvPolynomial_add [CommSemiring F] (C₁ C₂ : AlgebraicCircuit F σ) :
    (C₁.add C₂).toMvPolynomial = C₁.toMvPolynomial + C₂.toMvPolynomial := by
  rw [add, toMvPolynomial_appendNode, AlgNode.evalVal_add]
  exact congrArg₂ (· + ·)
    (C₁.nodeEval_appendCircuit_left MvPolynomial.C MvPolynomial.X C₂ C₁.predSize.lt_succ_self)
    (C₁.nodeEval_appendCircuit_right MvPolynomial.C MvPolynomial.X C₂ C₂.predSize.lt_succ_self)

/-- Binary multiplication combinator concatenating `C₁` and `C₂` with a terminal `AlgNode.mul`. -/
def mul (C₁ C₂ : AlgebraicCircuit F σ) : AlgebraicCircuit F σ :=
  (C₁.appendCircuit C₂).appendNode
    (.mul ⟨C₁.predSize, by rw [nodeSize_appendCircuit]; unfold nodeSize; omega⟩
      ⟨C₁.nodeSize + C₂.predSize, by rw [nodeSize_appendCircuit]; unfold nodeSize; omega⟩)

@[simp, grind =] theorem nodeSize_mul (C₁ C₂ : AlgebraicCircuit F σ) :
    (C₁.mul C₂).nodeSize = C₁.nodeSize + C₂.nodeSize + 1 := by
  simp only [mul, nodeSize_appendNode, nodeSize_appendCircuit]
@[simp, grind =] theorem eval_mul [Semiring F] (C₁ C₂ : AlgebraicCircuit F σ) (v : σ → F) :
    (C₁.mul C₂).eval v = C₁.eval v * C₂.eval v := by
  rw [mul, eval, nodeVal, (C₁.appendCircuit C₂).nodeEval_appendNode_last, AlgNode.evalVal_mul]
  exact congrArg₂ (· * ·) (C₁.nodeEval_appendCircuit_left id v C₂ C₁.predSize.lt_succ_self)
    (C₁.nodeEval_appendCircuit_right id v C₂ C₂.predSize.lt_succ_self)
@[simp, grind =] theorem toMvPolynomial_mul [CommSemiring F] (C₁ C₂ : AlgebraicCircuit F σ) :
    (C₁.mul C₂).toMvPolynomial = C₁.toMvPolynomial * C₂.toMvPolynomial := by
  rw [mul, toMvPolynomial_appendNode, AlgNode.evalVal_mul]
  exact congrArg₂ (· * ·)
    (C₁.nodeEval_appendCircuit_left MvPolynomial.C MvPolynomial.X C₂ C₁.predSize.lt_succ_self)
    (C₁.nodeEval_appendCircuit_right MvPolynomial.C MvPolynomial.X C₂ C₂.predSize.lt_succ_self)

/-- Sums a `Fin k`-indexed family of circuits (`ofConst 0` at `0`; left-associated `add` tree). -/
def sumFin [Zero F] : {k : ℕ} → (Fin k → AlgebraicCircuit F σ) → AlgebraicCircuit F σ
  | 0, _ => ofConst 0
  | 1, Q => Q 0
  | k + 2, Q => (sumFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).add (Q (Fin.last (k + 1)))

private lemma sumFin_of_eq_zero [Zero F] {k : ℕ} (hk : k = 0)
    (Q : Fin k → AlgebraicCircuit F σ) : sumFin Q = ofConst 0 := by subst hk; rfl

/-- Node-size sum bound for `sumFin` when `0 < k`. -/
theorem nodeSize_sumFin_le_sum [Zero F] {k : ℕ} (hk : 0 < k) (Q : Fin k → AlgebraicCircuit F σ) :
    (sumFin Q).nodeSize ≤ (∑ i : Fin k, (Q i).nodeSize) + (k - 1) := by
  rcases k with _ | k
  · omega
  · induction k with
    | zero => simp [sumFin]
    | succ k ih =>
      have := ih (Nat.succ_pos k) (fun i ↦ Q i.castSucc)
      change ((sumFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).add (Q (Fin.last (k + 1)))).nodeSize ≤
        (∑ i : Fin (k + 2), (Q i).nodeSize) + (k + 1)
      rw [nodeSize_add, Fin.sum_univ_castSucc]; omega

/-- For `0 < k`, summing `k` circuits of node size `≤ s` uses at most `k * s + (k - 1)` nodes. -/
theorem nodeSize_sumFin_le [Zero F] {k s : ℕ} (hk : 0 < k) (Q : Fin k → AlgebraicCircuit F σ)
    (hQ : ∀ i, (Q i).nodeSize ≤ s) : (sumFin Q).nodeSize ≤ k * s + (k - 1) :=
  (nodeSize_sumFin_le_sum hk Q).trans (Nat.add_le_add_right
    ((Finset.sum_le_sum fun i _ ↦ hQ i).trans (by simp)) _)

@[simp, grind =] theorem eval_sumFin [Semiring F] :
    {k : ℕ} → (Q : Fin k → AlgebraicCircuit F σ) → (v : σ → F) →
      (sumFin Q).eval v = ∑ i : Fin k, (Q i).eval v
  | 0, _, _ => by simp [sumFin]
  | 1, _, _ => by simp [sumFin]
  | k + 2, Q, v => by
    change ((sumFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).add (Q (Fin.last (k + 1)))).eval v = _
    rw [eval_add, eval_sumFin (fun i : Fin (k + 1) ↦ Q i.castSucc) v]
    conv_rhs => rw [Fin.sum_univ_castSucc]

@[simp, grind =] theorem toMvPolynomial_sumFin [CommSemiring F] :
    {k : ℕ} → (Q : Fin k → AlgebraicCircuit F σ) →
      (sumFin Q).toMvPolynomial = ∑ i : Fin k, (Q i).toMvPolynomial
  | 0, _ => by simp [sumFin]
  | 1, _ => by simp [sumFin]
  | k + 2, Q => by
    change ((sumFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).add
      (Q (Fin.last (k + 1)))).toMvPolynomial = _
    rw [toMvPolynomial_add, toMvPolynomial_sumFin (fun i : Fin (k + 1) ↦ Q i.castSucc)]
    conv_rhs => rw [Fin.sum_univ_castSucc]

/-- Multiplies a `Fin k`-indexed family of circuits (`ofConst 1` at `0`; left-associated `mul`). -/
def prodFin [One F] : {k : ℕ} → (Fin k → AlgebraicCircuit F σ) → AlgebraicCircuit F σ
  | 0, _ => ofConst 1
  | 1, Q => Q 0
  | k + 2, Q => (prodFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).mul (Q (Fin.last (k + 1)))

/-- Node-size sum bound for `prodFin` when `0 < k`. -/
theorem nodeSize_prodFin_le_sum [One F] {k : ℕ} (hk : 0 < k) (Q : Fin k → AlgebraicCircuit F σ) :
    (prodFin Q).nodeSize ≤ (∑ i : Fin k, (Q i).nodeSize) + (k - 1) := by
  rcases k with _ | k
  · omega
  · induction k with
    | zero => simp [prodFin]
    | succ k ih =>
      have := ih (Nat.succ_pos k) (fun i ↦ Q i.castSucc)
      change ((prodFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).mul (Q (Fin.last (k + 1)))).nodeSize ≤
        (∑ i : Fin (k + 2), (Q i).nodeSize) + (k + 1)
      rw [nodeSize_mul, Fin.sum_univ_castSucc]; omega

@[simp, grind =] theorem toMvPolynomial_prodFin [CommSemiring F] :
    {k : ℕ} → (Q : Fin k → AlgebraicCircuit F σ) →
      (prodFin Q).toMvPolynomial = ∏ i : Fin k, (Q i).toMvPolynomial
  | 0, _ => by simp [prodFin]
  | 1, _ => by simp [prodFin]
  | k + 2, Q => by
    change ((prodFin (fun i : Fin (k + 1) ↦ Q i.castSucc)).mul
      (Q (Fin.last (k + 1)))).toMvPolynomial = _
    rw [toMvPolynomial_mul, toMvPolynomial_prodFin (fun i : Fin (k + 1) ↦ Q i.castSucc)]
    conv_rhs => rw [Fin.prod_univ_castSucc]

/-- Raises circuit `C` to a natural power `e : ℕ` by repeated multiplication. -/
def pow [One F] (C : AlgebraicCircuit F σ) : ℕ → AlgebraicCircuit F σ
  | 0 => ofConst 1
  | 1 => C
  | e + 2 => (C.pow (e + 1)).mul C

/-- Node-size bound for `C.pow e` when `1 ≤ e`. -/
theorem nodeSize_pow_le [One F] (C : AlgebraicCircuit F σ) {e : ℕ} (he : 1 ≤ e) :
    (C.pow e).nodeSize ≤ e * C.nodeSize + (e - 1) := by
  rcases e with _ | e
  · omega
  · induction e with
    | zero => simp [pow]
    | succ e ih =>
      have hprev := ih (Nat.succ_pos e); rw [Nat.add_sub_cancel] at hprev
      change ((C.pow (e + 1)).mul C).nodeSize ≤ (e + 2) * C.nodeSize + (e + 1)
      rw [nodeSize_mul]; nlinarith

@[simp, grind =] theorem toMvPolynomial_pow [CommSemiring F] (C : AlgebraicCircuit F σ) :
    (e : ℕ) → (C.pow e).toMvPolynomial = C.toMvPolynomial ^ e
  | 0 => by simp [pow]
  | 1 => by simp [pow]
  | e + 2 => by
    change ((C.pow (e + 1)).mul C).toMvPolynomial = _
    rw [toMvPolynomial_mul, toMvPolynomial_pow C (e + 1), ← pow_succ]

/-- Relabels input variables along `f : σ → τ` throughout circuit `C`. -/
def rename (f : σ → τ) (C : AlgebraicCircuit F σ) : AlgebraicCircuit F τ where
  predSize := C.predSize
  nodes k := (C.nodes k).mapInput f

@[simp, grind =] theorem nodeSize_rename (f : σ → τ) (C : AlgebraicCircuit F σ) :
    (C.rename f).nodeSize = C.nodeSize := by rfl
@[simp, grind =] theorem rename_id (C : AlgebraicCircuit F σ) : C.rename id = C :=
  AlgebraicCircuit.ext rfl (heq_of_eq (funext fun k ↦ AlgNode.mapInput_id (C.nodes k)))
@[simp, grind =] theorem rename_comp (g : τ → υ) (f : σ → τ) (C : AlgebraicCircuit F σ) :
    (C.rename f).rename g = C.rename (g ∘ f) :=
  AlgebraicCircuit.ext rfl (heq_of_eq (funext fun k ↦ AlgNode.mapInput_comp g f (C.nodes k)))

private lemma nodeEval_rename_nat [Add R] [Mul R] (φ : F → R) (f : σ → τ)
    (C : AlgebraicCircuit F σ) (v : τ → R) (k : ℕ) (hk : k < C.nodeSize) :
    (C.rename f).nodeEval φ v ⟨k, hk⟩ = C.nodeEval φ (v ∘ f) ⟨k, hk⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [nodeEval_eq, nodeEval_eq]; change ((C.nodes ⟨n, hk⟩).mapInput f).evalVal φ v _ = _
    rw [AlgNode.evalVal_mapInput]; congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

@[simp, grind =] theorem eval_rename [Semiring F] (f : σ → τ) (C : AlgebraicCircuit F σ)
    (v : τ → F) : (C.rename f).eval v = C.eval (v ∘ f) :=
  C.nodeEval_rename_nat id f v C.predSize C.predSize.lt_succ_self

@[simp, grind =] theorem toMvPolynomial_rename [CommSemiring F] (f : σ → τ)
    (C : AlgebraicCircuit F σ) :
    (C.rename f).toMvPolynomial = MvPolynomial.rename f C.toMvPolynomial := by
  have hr : (C.rename f).toMvPolynomial =
      C.nodeEval MvPolynomial.C (MvPolynomial.X ∘ f) ⟨C.predSize, C.predSize.lt_succ_self⟩ :=
    C.nodeEval_rename_nat MvPolynomial.C f MvPolynomial.X C.predSize C.predSize.lt_succ_self
  rw [hr, toMvPolynomial, nodePoly,
    C.nodeEval_map (MvPolynomial.rename f) (fun _ _ ↦ map_add _ _ _) (fun _ _ ↦ map_mul _ _ _)]
  congr 1
  · funext c; exact (MvPolynomial.rename_C f c).symm
  · funext x; exact (MvPolynomial.rename_X f x).symm

private def partialEvalNode (a : σ → Option F) {k : ℕ} : AlgNode F σ k → AlgNode F σ k
  | .const c => .const c
  | .var x => match a x with | some c => .const c | none => .var x
  | .add i j => .add i j
  | .mul i j => .mul i j

private lemma evalVal_partialEvalNode [Add R] [Mul R] (a : σ → Option F) (φ : F → R) (v : σ → R)
    {k : ℕ} (prev : Fin k → R) (nd : AlgNode F σ k) : (partialEvalNode a nd).evalVal φ v prev =
      nd.evalVal φ (fun x ↦ match a x with | some c => φ c | none => v x) prev := by
  cases nd with
  | const _ => rfl
  | var x => cases hx : a x <;> simp [partialEvalNode, hx]
  | add _ _ => rfl
  | mul _ _ => rfl

/-- Partially specializes variables along `a : σ → Option F`. -/
def partialEval (a : σ → Option F) (C : AlgebraicCircuit F σ) : AlgebraicCircuit F σ where
  predSize := C.predSize
  nodes k := partialEvalNode a (C.nodes k)

@[simp, grind =] theorem nodeSize_partialEval (a : σ → Option F) (C : AlgebraicCircuit F σ) :
    (C.partialEval a).nodeSize = C.nodeSize := by rfl

private lemma nodeEval_partialEval_nat [Add R] [Mul R] (φ : F → R) (v : σ → R)
    (a : σ → Option F) (C : AlgebraicCircuit F σ) (k : ℕ) (hk : k < C.nodeSize) :
    (C.partialEval a).nodeEval φ v ⟨k, hk⟩ =
      C.nodeEval φ (fun x ↦ match a x with | some c => φ c | none => v x) ⟨k, hk⟩ := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [nodeEval_eq, nodeEval_eq]
    have hnd : (C.partialEval a).nodes ⟨n, hk⟩ = partialEvalNode a (C.nodes ⟨n, hk⟩) := rfl
    rw [hnd, evalVal_partialEvalNode]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

@[simp, grind =] theorem eval_partialEval [Semiring F] (a : σ → Option F)
    (C : AlgebraicCircuit F σ) (v : σ → F) :
    (C.partialEval a).eval v = C.eval (fun x ↦ (a x).getD (v x)) := by
  have hpe : (C.partialEval a).eval v = C.nodeEval id
      (fun x ↦ match a x with | some c => id c | none => v x)
      ⟨C.predSize, C.predSize.lt_succ_self⟩ :=
    C.nodeEval_partialEval_nat id v a C.predSize C.predSize.lt_succ_self
  have hfun : (fun x ↦ match a x with | some c => id c | none => v x) =
      (fun x ↦ (a x).getD (v x)) := by
    funext x; cases a x <;> rfl
  rw [hpe, hfun, eval, nodeVal]

@[simp, grind =] theorem toMvPolynomial_partialEval [CommSemiring F] (a : σ → Option F)
    (C : AlgebraicCircuit F σ) :
    (C.partialEval a).toMvPolynomial = MvPolynomial.bind₁
      (fun x ↦ match a x with | some c => MvPolynomial.C c | none => MvPolynomial.X x)
      C.toMvPolynomial := by
  let f : σ → MvPolynomial σ F :=
    fun x ↦ match a x with | some c => MvPolynomial.C c | none => MvPolynomial.X x
  have hpe : (C.partialEval a).toMvPolynomial =
      C.nodeEval MvPolynomial.C f ⟨C.predSize, C.predSize.lt_succ_self⟩ :=
    C.nodeEval_partialEval_nat MvPolynomial.C MvPolynomial.X a C.predSize C.predSize.lt_succ_self
  rw [hpe]; change C.nodeEval MvPolynomial.C f _ = MvPolynomial.bind₁ f C.toMvPolynomial
  rw [toMvPolynomial, nodePoly,
    C.nodeEval_map (MvPolynomial.bind₁ f) (fun _ _ ↦ map_add _ _ _) (fun _ _ ↦ map_mul _ _ _)]
  congr 1
  · funext c; exact (MvPolynomial.bind₁_C_right f c).symm
  · funext x; exact (MvPolynomial.bind₁_X_right f x).symm

private def substExtIdx {n : ℕ} {C C' : AlgebraicCircuit F τ} (h : C.nodeSize ≤ C'.nodeSize)
    (outIdx : Fin (n + 1) → Fin C.nodeSize) (j : Fin (n + 2)) : Fin C'.nodeSize :=
  if hj : j.val < n + 1 then ⟨(outIdx ⟨j.val, hj⟩).val, Nat.lt_of_lt_of_le (outIdx _).isLt h⟩
  else ⟨C'.predSize, C'.predSize.lt_succ_self⟩

private def substPrefix (P : AlgebraicCircuit F σ) (Q : σ → AlgebraicCircuit F τ) :
    (n : ℕ) → n ≤ P.predSize → Σ C : AlgebraicCircuit F τ, Fin (n + 1) → Fin C.nodeSize
  | 0, _ =>
    match P.nodes ⟨0, Nat.zero_lt_succ P.predSize⟩ with
    | .const c => ⟨ofConst c, fun _ ↦ ⟨0, (ofConst c : AlgebraicCircuit F τ).nodeSize_pos⟩⟩
    | .var i => ⟨Q i, fun _ ↦ ⟨(Q i).predSize, (Q i).predSize.lt_succ_self⟩⟩
    | .add i _ => Fin.elim0 i
    | .mul i _ => Fin.elim0 i
  | n + 1, hn =>
    let ⟨C, outIdx⟩ := substPrefix P Q n (Nat.le_of_succ_le hn)
    match P.nodes ⟨n + 1, Nat.succ_lt_succ hn⟩ with
    | .const c => ⟨C.appendNode (.const c), substExtIdx (Nat.le_succ _) outIdx⟩
    | .var i =>
      ⟨C.appendCircuit (Q i), substExtIdx (by simp only [nodeSize_appendCircuit]; omega) outIdx⟩
    | .add a b => ⟨C.appendNode (.add (outIdx a) (outIdx b)), substExtIdx (Nat.le_succ _) outIdx⟩
    | .mul a b => ⟨C.appendNode (.mul (outIdx a) (outIdx b)), substExtIdx (Nat.le_succ _) outIdx⟩

/-- Substitutes `Q : σ → AlgebraicCircuit F τ` into `P` by inlining `Q`. -/
def subst (P : AlgebraicCircuit F σ) (Q : σ → AlgebraicCircuit F τ) : AlgebraicCircuit F τ :=
  (substPrefix P Q P.predSize le_rfl).1

private lemma nodeSize_substPrefix_le (P : AlgebraicCircuit F σ)
    (Q : σ → AlgebraicCircuit F τ) {M : ℕ} (hM : ∀ i, (Q i).nodeSize ≤ M) (hM1 : 1 ≤ M) :
    ∀ (n : ℕ) (hn : n ≤ P.predSize), (substPrefix P Q n hn).1.nodeSize ≤ (n + 1) * M
  | 0, _ => by
    dsimp only [substPrefix]
    cases P.nodes ⟨0, Nat.zero_lt_succ P.predSize⟩ with
    | const _ => simpa using hM1
    | var i => simpa using hM i
    | add i _ => exact Fin.elim0 i
    | mul i _ => exact Fin.elim0 i
  | n + 1, hn => by
    have ih := nodeSize_substPrefix_le P Q hM hM1 n (Nat.le_of_succ_le hn)
    dsimp only [substPrefix]
    rcases P.nodes ⟨n + 1, Nat.succ_lt_succ hn⟩ with _ | i | ⟨_, _⟩ | ⟨_, _⟩
    · rw [nodeSize_appendNode]; nlinarith
    · rw [nodeSize_appendCircuit]; have := hM i; nlinarith
    · rw [nodeSize_appendNode]; nlinarith
    · rw [nodeSize_appendNode]; nlinarith

/-- If every `Q i` has node size `≤ M` (`1 ≤ M`), `(P.subst Q).nodeSize ≤ P.nodeSize * M`. -/
theorem nodeSize_subst_le (P : AlgebraicCircuit F σ) (Q : σ → AlgebraicCircuit F τ) {M : ℕ}
    (hM : ∀ i, (Q i).nodeSize ≤ M) (hM1 : 1 ≤ M) : (P.subst Q).nodeSize ≤ P.nodeSize * M :=
  nodeSize_substPrefix_le P Q hM hM1 P.predSize le_rfl

private lemma substPrefix_last_spec (P : AlgebraicCircuit F σ) (Q : σ → AlgebraicCircuit F τ)
    (n : ℕ) (hn : n ≤ P.predSize) :
    ((substPrefix P Q n hn).2 (Fin.last n)).val = (substPrefix P Q n hn).1.predSize := by
  cases n with
  | zero =>
    dsimp only [substPrefix]
    cases P.nodes ⟨0, Nat.zero_lt_succ P.predSize⟩ with
    | const _ => rfl | var _ => rfl | add i _ => exact Fin.elim0 i | mul i _ => exact Fin.elim0 i
  | succ n =>
    dsimp only [substPrefix]; cases P.nodes ⟨n + 1, Nat.succ_lt_succ hn⟩ <;> simp [substExtIdx]

private lemma nodePoly_substPrefix [CommSemiring F] (P : AlgebraicCircuit F σ)
    (Q : σ → AlgebraicCircuit F τ) :
    ∀ (n : ℕ) (hn : n ≤ P.predSize) (j : Fin (n + 1)),
      (substPrefix P Q n hn).1.nodePoly ((substPrefix P Q n hn).2 j) =
        MvPolynomial.bind₁ (fun i ↦ (Q i).toMvPolynomial)
          (P.nodePoly ⟨j.val, by change j.val < P.predSize + 1; omega⟩)
  | 0, _, j => by
    have hj0 := Fin.eq_zero j; subst hj0; dsimp only [substPrefix]
    cases hnd : P.nodes ⟨0, Nat.zero_lt_succ P.predSize⟩ with
    | const c =>
      rw [nodePoly_const (k := ⟨0, (ofConst c : AlgebraicCircuit F τ).nodeSize_pos⟩) (hk := rfl)]
      have hp := nodePoly_const (k := ⟨0, P.nodeSize_pos⟩) hnd
      change _ = MvPolynomial.bind₁ _ (P.nodePoly ⟨0, P.nodeSize_pos⟩)
      rw [hp, MvPolynomial.bind₁_C_right]
    | var i =>
      have hp := nodePoly_var (k := ⟨0, P.nodeSize_pos⟩) hnd
      change _ = MvPolynomial.bind₁ _ (P.nodePoly ⟨0, P.nodeSize_pos⟩)
      rw [hp, MvPolynomial.bind₁_X_right]; rfl
    | add i _ => exact Fin.elim0 i
    | mul i _ => exact Fin.elim0 i
  | n + 1, hn, j => by
    have ih := nodePoly_substPrefix P Q n (Nat.le_of_succ_le hn)
    set res := substPrefix P Q n (Nat.le_of_succ_le hn); dsimp only [substPrefix]
    by_cases hj : j.val < n + 1
    · rcases P.nodes ⟨n + 1, Nat.succ_lt_succ hn⟩ with c | i | ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp only [substExtIdx, hj, ↓reduceDIte]
      · exact (res.1.nodePoly_appendNode_lt (.const c) (res.2 ⟨j.val, hj⟩).isLt).trans
          (ih ⟨j.val, hj⟩)
      · exact (res.1.nodeEval_appendCircuit_left MvPolynomial.C MvPolynomial.X (Q i)
          (res.2 ⟨j.val, hj⟩).isLt).trans (ih ⟨j.val, hj⟩)
      · exact (res.1.nodePoly_appendNode_lt (.add (res.2 a) (res.2 b))
          (res.2 ⟨j.val, hj⟩).isLt).trans (ih ⟨j.val, hj⟩)
      · exact (res.1.nodePoly_appendNode_lt (.mul (res.2 a) (res.2 b))
          (res.2 ⟨j.val, hj⟩).isLt).trans (ih ⟨j.val, hj⟩)
    · have hk1 : n + 1 < P.nodeSize := Nat.lt_of_le_of_lt hn P.predSize.lt_succ_self
      have hj' : (⟨j.val, by change j.val < P.predSize + 1; omega⟩ : Fin P.nodeSize) =
          ⟨n + 1, hk1⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [hj']
      rcases hnd : P.nodes ⟨n + 1, Nat.succ_lt_succ hn⟩ with c | i | ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp only [substExtIdx, hj, ↓reduceDIte]
      · rw [nodePoly_const (k := ⟨n + 1, hk1⟩) hnd, MvPolynomial.bind₁_C_right]
        exact res.1.toMvPolynomial_appendNode (.const c)
      · rw [nodePoly_var (k := ⟨n + 1, hk1⟩) hnd, MvPolynomial.bind₁_X_right]
        exact res.1.nodeEval_appendCircuit_right MvPolynomial.C MvPolynomial.X (Q i)
          (Q i).predSize.lt_succ_self
      · rw [nodePoly_add (k := ⟨n + 1, hk1⟩) hnd, map_add]
        have hlast := res.1.toMvPolynomial_appendNode (.add (res.2 a) (res.2 b))
        rw [AlgNode.evalVal_add] at hlast; exact hlast.trans (congrArg₂ (· + ·) (ih a) (ih b))
      · rw [nodePoly_mul (k := ⟨n + 1, hk1⟩) hnd, map_mul]
        have hlast := res.1.toMvPolynomial_appendNode (.mul (res.2 a) (res.2 b))
        rw [AlgNode.evalVal_mul] at hlast; exact hlast.trans (congrArg₂ (· * ·) (ih a) (ih b))

/-- Polynomial semantics of `P.subst Q` equals `MvPolynomial.bind₁` along `Q`. -/
@[simp, grind =] theorem toMvPolynomial_subst [CommSemiring F] (P : AlgebraicCircuit F σ)
    (Q : σ → AlgebraicCircuit F τ) :
    (P.subst Q).toMvPolynomial =
      MvPolynomial.bind₁ (fun i ↦ (Q i).toMvPolynomial) P.toMvPolynomial := by
  convert nodePoly_substPrefix P Q P.predSize le_rfl (Fin.last P.predSize) using 1
  · rw [toMvPolynomial, subst]; congr 1
    exact Fin.ext (substPrefix_last_spec P Q P.predSize le_rfl).symm
  · rw [toMvPolynomial]; congr 1

/-- Evaluating `P.subst Q` at `v` equals evaluating `P` at `i ↦ (Q i).eval v`. -/
@[simp, grind =] theorem eval_subst [CommSemiring F] (P : AlgebraicCircuit F σ)
    (Q : σ → AlgebraicCircuit F τ) (v : τ → F) :
    (P.subst Q).eval v = P.eval (fun i ↦ (Q i).eval v) := by
  rw [← eval_toMvPolynomial, toMvPolynomial_subst]
  change MvPolynomial.eval₂Hom (RingHom.id F) v _ = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id, eval_toMvPolynomial]

end Combinators

section Synthesis

variable {F σ : Type*} [CommSemiring F]

private def hornerInit (p : Polynomial F) (x : σ) : AlgebraicCircuit F σ where
  predSize := 1
  nodes k := if k.val = 0 then .var x else .const (p.coeff p.natDegree)

private def hornerStep (p : Polynomial F) (C : AlgebraicCircuit F σ) : ℕ → AlgebraicCircuit F σ
  | 0 => C
  | s + 1 =>
    let C1 := hornerStep p C s
    let C2 := C1.appendNode (.mul ⟨C1.predSize, C1.predSize.lt_succ_self⟩ ⟨0, C1.nodeSize_pos⟩)
    let C3 := C2.appendNode (.const (p.coeff (p.natDegree - (s + 1))))
    C3.appendNode (.add ⟨C2.predSize, Nat.lt_of_lt_of_le C2.predSize.lt_succ_self (Nat.le_succ _)⟩
      ⟨C3.predSize, C3.predSize.lt_succ_self⟩)

/-- Synthesizes a Horner circuit for `p : Polynomial F` in `x : σ`, sharing `.var x`. -/
def horner (p : Polynomial F) (x : σ) : AlgebraicCircuit F σ :=
  if p.natDegree = 0 then ofConst (p.coeff 0) else hornerStep p (hornerInit p x) p.natDegree

private lemma nodeSize_hornerStep (p : Polynomial F) (s : ℕ) (C : AlgebraicCircuit F σ) :
    (hornerStep p C s).nodeSize = C.nodeSize + 3 * s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only [hornerStep]; rw [nodeSize_appendNode, nodeSize_appendNode, nodeSize_appendNode]
    omega

/-- `horner p x` uses at most `1` node if `p.natDegree = 0` and `3 * p.natDegree + 2` otherwise. -/
theorem nodeSize_horner_le (p : Polynomial F) (x : σ) :
    (horner p x).nodeSize ≤ if p.natDegree = 0 then 1 else 3 * p.natDegree + 2 := by
  unfold horner; split_ifs
  · simp
  · rw [nodeSize_hornerStep, nodeSize]; dsimp [hornerInit]; omega

private lemma hornerStep_node0_var (p : Polynomial F) (s : ℕ) (C : AlgebraicCircuit F σ)
    (x : σ) (h0 : C.nodes ⟨0, C.nodeSize_pos⟩ = .var x) :
    ((hornerStep p C s).nodes ⟨0, (hornerStep p C s).nodeSize_pos⟩) = .var x := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    dsimp only [hornerStep]
    set C1 := hornerStep p C s
    set C2 := C1.appendNode (.mul ⟨C1.predSize, C1.predSize.lt_succ_self⟩ ⟨0, C1.nodeSize_pos⟩)
    set C3 := C2.appendNode (.const (p.coeff (p.natDegree - (s + 1))))
    have h1 := C1.nodeSize_pos; have h2 : 0 < C2.nodeSize := Nat.lt_succ_of_lt h1
    have h3 : 0 < C3.nodeSize := Nat.lt_succ_of_lt h2
    rw [nodes_appendNode_lt C3 _ _ h3, nodes_appendNode_lt C2 _ _ h2, nodes_appendNode_lt C1 _ _ h1]
    exact ih

private lemma toMvPolynomial_hornerStep (p : Polynomial F) (s : ℕ) (hs : s ≤ p.natDegree) (x : σ) :
    (hornerStep p (hornerInit p x) s).toMvPolynomial =
      ∑ j ∈ Finset.range (s + 1),
        MvPolynomial.C (p.coeff (p.natDegree - s + j)) * MvPolynomial.X x ^ j := by
  induction s with
  | zero =>
    simp only [hornerStep, Nat.sub_zero, zero_add, Finset.sum_range_one, add_zero, pow_zero,
      mul_one]
    exact nodePoly_const (k := ⟨1, (hornerInit p x).predSize.lt_succ_self⟩) rfl
  | succ s ih =>
    set C1 := hornerStep p (hornerInit p x) s
    set C2 := C1.appendNode (.mul ⟨C1.predSize, C1.predSize.lt_succ_self⟩ ⟨0, C1.nodeSize_pos⟩)
    set C3 := C2.appendNode (.const (p.coeff (p.natDegree - (s + 1))))
    have hx0 : C1.nodePoly ⟨0, C1.nodeSize_pos⟩ = MvPolynomial.X x :=
      nodePoly_var (hornerStep_node0_var p s (hornerInit p x) x rfl)
    have hC2 : C2.toMvPolynomial = C1.toMvPolynomial * MvPolynomial.X x := by
      rw [toMvPolynomial_appendNode, AlgNode.evalVal_mul, hx0]; rfl
    have hC3 : C3.toMvPolynomial = MvPolynomial.C (p.coeff (p.natDegree - (s + 1))) := by
      rw [toMvPolynomial_appendNode, AlgNode.evalVal_const]
    have hC4 : (hornerStep p (hornerInit p x) (s + 1)).toMvPolynomial =
        C2.toMvPolynomial + C3.toMvPolynomial := by
      dsimp only [hornerStep]
      rw [toMvPolynomial_appendNode, AlgNode.evalVal_add,
        nodePoly_appendNode_lt _ _ C2.predSize.lt_succ_self]; rfl
    rw [hC4, hC2, hC3, ih (Nat.le_of_succ_le hs), Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, pow_zero, mul_one]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show p.natDegree - s + j = p.natDegree - (s + 1) + (j + 1) by omega, pow_succ, mul_assoc]

@[simp, grind =] theorem toMvPolynomial_horner (p : Polynomial F) (x : σ) :
    (horner p x).toMvPolynomial = p.toMvPolynomial x := by
  unfold horner; split_ifs with h0
  · rw [toMvPolynomial_ofConst]; conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
  · rw [toMvPolynomial_hornerStep p p.natDegree le_rfl x]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C, map_pow, Polynomial.toMvPolynomial_X]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.sub_self, zero_add]

@[simp, grind =] theorem eval_horner (p : Polynomial F) (x : σ) (v : σ → F) :
    (horner p x).eval v = p.eval (v x) := by
  rw [← eval_toMvPolynomial, toMvPolynomial_horner, MvPolynomial.eval_toMvPolynomial]

private def mvHornerBase (F : Type*) (m : ℕ) : AlgebraicCircuit F (Fin (m + 1)) where
  predSize := m
  nodes k := .var k

private noncomputable def mvHornerRow (d k : ℕ)
    (buildCoeff : (C₀ : AlgebraicCircuit F σ) → (Fin k → Fin C₀.nodeSize) →
      MvPolynomial (Fin k) F → { C₁ : AlgebraicCircuit F σ // C₀.nodeSize ≤ C₁.nodeSize })
    (q : Polynomial (MvPolynomial (Fin k) F)) (C : AlgebraicCircuit F σ)
    (xIdx : Fin C.nodeSize) (vIdx : Fin k → Fin C.nodeSize) :
    ℕ → { C' : AlgebraicCircuit F σ // C.nodeSize ≤ C'.nodeSize }
  | 0 => buildCoeff C vIdx (q.coeff (d - 1))
  | s + 1 =>
    let ⟨Cprev, hprev⟩ := mvHornerRow d k buildCoeff q C xIdx vIdx s
    let Cmul := Cprev.appendNode (.mul ⟨Cprev.predSize, Cprev.predSize.lt_succ_self⟩
      ⟨xIdx.val, Nat.lt_of_lt_of_le xIdx.isLt hprev⟩)
    have hCmul : C.nodeSize ≤ Cmul.nodeSize := le_trans hprev (Nat.le_succ _)
    let ⟨Ccoeff, hcoeff⟩ := buildCoeff Cmul
      (fun j ↦ ⟨(vIdx j).val, Nat.lt_of_lt_of_le (vIdx j).isLt hCmul⟩) (q.coeff (d - 1 - (s + 1)))
    ⟨Ccoeff.appendNode (.add
      ⟨Cmul.predSize, Nat.lt_of_lt_of_le Cmul.predSize.lt_succ_self hcoeff⟩
      ⟨Ccoeff.predSize, Ccoeff.predSize.lt_succ_self⟩),
      le_trans hCmul (le_trans hcoeff (Nat.le_succ _))⟩

private noncomputable def mvHornerAux (d : ℕ) :
    {k : ℕ} → (C : AlgebraicCircuit F σ) → (Fin k → Fin C.nodeSize) → MvPolynomial (Fin k) F →
      { C' : AlgebraicCircuit F σ // C.nodeSize ≤ C'.nodeSize }
  | 0, C, _, P => ⟨C.appendNode (.const (P.coeff 0)), Nat.le_succ _⟩
  | k + 1, C, vIdx, P =>
    mvHornerRow d k (mvHornerAux d) (MvPolynomial.finSuccEquiv F k P) C (vIdx 0)
      (fun j ↦ vIdx j.succ) (d - 1)

/-- Synthesizes a multivariate Horner circuit for `P : MvPolynomial (Fin m) F` with per-variable
degree strictly below `d`, sharing all `m` `.var` nodes at the base of the DAG. -/
noncomputable def mvHorner (m d : ℕ) (P : MvPolynomial (Fin m) F) :
    AlgebraicCircuit F (Fin m) :=
  if d ≤ 1 then ofConst (P.coeff 0)
  else match m with
    | 0 => ofConst (P.coeff 0)
    | m' + 1 => (mvHornerAux d (mvHornerBase F m')
        (fun j : Fin (m' + 1) ↦ (⟨j.val, j.isLt⟩ : Fin (mvHornerBase F m').nodeSize)) P).1

private lemma nodeSize_mvHornerRow_le (d k B : ℕ)
    (buildCoeff : (C₀ : AlgebraicCircuit F σ) → (Fin k → Fin C₀.nodeSize) →
      MvPolynomial (Fin k) F → { C₁ : AlgebraicCircuit F σ // C₀.nodeSize ≤ C₁.nodeSize })
    (hB : ∀ C₀ v₀ P₀, (buildCoeff C₀ v₀ P₀).1.nodeSize ≤ C₀.nodeSize + B)
    (q : Polynomial (MvPolynomial (Fin k) F)) (C : AlgebraicCircuit F σ)
    (xIdx : Fin C.nodeSize) (vIdx : Fin k → Fin C.nodeSize) (s : ℕ) :
    (mvHornerRow d k buildCoeff q C xIdx vIdx s).1.nodeSize ≤ C.nodeSize + B + s * (B + 2) := by
  induction s with
  | zero => dsimp only [mvHornerRow]; simpa using hB C vIdx (q.coeff (d - 1))
  | succ s ih =>
    dsimp only [mvHornerRow]; rw [nodeSize_appendNode]
    refine (Nat.succ_le_succ (hB _ _ (q.coeff (d - 1 - (s + 1))))).trans ?_
    rw [nodeSize_appendNode, Nat.succ_mul]; omega

private lemma nodeSize_mvHornerAux_le {d : ℕ} (hd : 1 ≤ d) :
    ∀ {k : ℕ} (C : AlgebraicCircuit F σ) (vIdx : Fin k → Fin C.nodeSize)
      (P : MvPolynomial (Fin k) F),
      (mvHornerAux d C vIdx P).1.nodeSize ≤ C.nodeSize + (3 * d ^ k - 2)
  | 0, C, _, _ => by simp only [mvHornerAux, nodeSize_appendNode, pow_zero, mul_one]; omega
  | k + 1, C, vIdx, P => by
    dsimp only [mvHornerAux]
    have hrow := nodeSize_mvHornerRow_le d k (3 * d ^ k - 2) (mvHornerAux d)
      (fun C₀ v₀ P₀ ↦ nodeSize_mvHornerAux_le hd C₀ v₀ P₀)
      (MvPolynomial.finSuccEquiv F k P) C (vIdx 0) (fun j ↦ vIdx j.succ) (d - 1)
    have hpow : 1 ≤ d ^ k := Nat.one_le_pow k d hd
    rw [show 3 * d ^ k - 2 + 2 = 3 * d ^ k by omega] at hrow
    have hdm : 3 * d ^ k + (d - 1) * (3 * d ^ k) = 3 * d ^ (k + 1) := by
      calc 3 * d ^ k + (d - 1) * (3 * d ^ k)
          = 1 * (3 * d ^ k) + (d - 1) * (3 * d ^ k) := by rw [one_mul]
        _ = d * (3 * d ^ k) := by rw [← add_mul, Nat.add_sub_of_le hd]
        _ = 3 * d ^ (k + 1) := by rw [pow_succ']; ring
    have h2 : (3 * d ^ k - 2) + (d - 1) * (3 * d ^ k) = 3 * d ^ (k + 1) - 2 := by omega
    rw [add_assoc, h2] at hrow; exact hrow

/-- Node size bound for multivariate Horner synthesis (`1` if `d = 1 ∨ m = 0`, else
`m + 3 * d ^ m - 2`). -/
theorem nodeSize_mvHorner_le {m d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin m) F) :
    (mvHorner m d P).nodeSize ≤ if d = 1 ∨ m = 0 then 1 else m + 3 * d ^ m - 2 := by
  by_cases hd1 : d ≤ 1
  · have : d = 1 := by omega
    subst this; simp [mvHorner]
  · cases m with
    | zero => simp [mvHorner, hd1]
    | succ m' =>
      simp only [mvHorner, hd1, ↓reduceIte, show ¬ (d = 1 ∨ m' + 1 = 0) by omega]
      have haux : (mvHornerAux d (mvHornerBase F m') (fun j : Fin (m' + 1) ↦
          (⟨j.val, j.isLt⟩ : Fin (mvHornerBase F m').nodeSize)) P).1.nodeSize ≤
          (m' + 1) + (3 * d ^ (m' + 1) - 2) :=
        nodeSize_mvHornerAux_le hd (mvHornerBase F m') _ P
      have hpow : 1 ≤ d ^ (m' + 1) := Nat.one_le_pow _ _ hd; omega

private lemma mvHornerRow_spec {d k : ℕ}
    (buildCoeff : (C₀ : AlgebraicCircuit F σ) → (Fin k → Fin C₀.nodeSize) →
      MvPolynomial (Fin k) F → { C₁ : AlgebraicCircuit F σ // C₀.nodeSize ≤ C₁.nodeSize })
    (hspec : ∀ C₀ v₀ P₀ (g₀ : Fin k → MvPolynomial σ F),
      (∀ i (hi : i < C₀.nodeSize), (buildCoeff C₀ v₀ P₀).1.nodePoly
          ⟨i, Nat.lt_of_lt_of_le hi (buildCoeff C₀ v₀ P₀).2⟩ = C₀.nodePoly ⟨i, hi⟩) ∧
      ((∀ j, P₀.degreeOf j < d) → (∀ j, C₀.nodePoly (v₀ j) = g₀ j) →
        (buildCoeff C₀ v₀ P₀).1.toMvPolynomial = MvPolynomial.aeval g₀ P₀))
    (q : Polynomial (MvPolynomial (Fin k) F))
    (C : AlgebraicCircuit F σ) (xIdx : Fin C.nodeSize) (vIdx : Fin k → Fin C.nodeSize) :
    ∀ s, (∀ i (hi : i < C.nodeSize), (mvHornerRow d k buildCoeff q C xIdx vIdx s).1.nodePoly
        ⟨i, Nat.lt_of_lt_of_le hi (mvHornerRow d k buildCoeff q C xIdx vIdx s).2⟩ =
        C.nodePoly ⟨i, hi⟩) ∧
      (∀ (g : Fin k → MvPolynomial σ F), (∀ j, C.nodePoly (vIdx j) = g j) →
        (∀ i (j : Fin k), (q.coeff i).degreeOf j < d) → s ≤ d - 1 →
        (mvHornerRow d k buildCoeff q C xIdx vIdx s).1.toMvPolynomial =
          ∑ j ∈ Finset.range (s + 1),
            MvPolynomial.aeval g (q.coeff (d - 1 - s + j)) * (C.nodePoly xIdx) ^ j)
  | 0 => by
    refine ⟨fun i hi ↦ (hspec C vIdx (q.coeff (d - 1)) 0).1 i hi, fun g hg hq _ ↦ ?_⟩
    simp only [mvHornerRow, zero_add, Finset.sum_range_one, Nat.sub_zero, add_zero, pow_zero,
      mul_one]
    exact (hspec C vIdx (q.coeff (d - 1)) g).2 (hq (d - 1)) hg
  | s + 1 => by
    have ih := mvHornerRow_spec buildCoeff hspec q C xIdx vIdx s
    dsimp only [mvHornerRow]
    set res := mvHornerRow d k buildCoeff q C xIdx vIdx s
    set Cmul := res.1.appendNode (.mul ⟨res.1.predSize, res.1.predSize.lt_succ_self⟩
      ⟨xIdx.val, Nat.lt_of_lt_of_le xIdx.isLt res.2⟩)
    let vMul : Fin k → Fin Cmul.nodeSize :=
      fun j ↦ ⟨(vIdx j).val, Nat.lt_of_lt_of_le (vIdx j).isLt (le_trans res.2 (Nat.le_succ _))⟩
    set resC := buildCoeff Cmul vMul (q.coeff (d - 1 - (s + 1)))
    constructor
    · intro i hi
      have hi_res : i < res.1.nodeSize := Nat.lt_of_lt_of_le hi res.2
      have hi_mul : i < Cmul.nodeSize := Nat.lt_succ_of_lt hi_res
      rw [nodePoly_appendNode_lt _ _ (Nat.lt_of_lt_of_le hi_mul resC.2),
        (hspec Cmul vMul (q.coeff (d - 1 - (s + 1))) 0).1 i hi_mul,
        nodePoly_appendNode_lt _ _ hi_res, ih.1 i hi]
    · intro g hg hq hs
      have hC := hspec Cmul vMul (q.coeff (d - 1 - (s + 1))) g
      have hCmul : Cmul.toMvPolynomial = res.1.toMvPolynomial * C.nodePoly xIdx := by
        rw [toMvPolynomial_appendNode, AlgNode.evalVal_mul, ih.1 xIdx.val xIdx.isLt]; rfl
      have hg_mul : ∀ j, Cmul.nodePoly (vMul j) = g j := fun j ↦ by
        rw [nodePoly_appendNode_lt _ _ (Nat.lt_of_lt_of_le (vIdx j).isLt res.2),
          ih.1 (vIdx j).val (vIdx j).isLt]; exact hg j
      have hadd : (resC.1.appendNode (.add
          ⟨Cmul.predSize, Nat.lt_of_lt_of_le Cmul.predSize.lt_succ_self resC.2⟩
          ⟨resC.1.predSize, resC.1.predSize.lt_succ_self⟩)).toMvPolynomial =
          Cmul.toMvPolynomial + resC.1.toMvPolynomial := by
        rw [toMvPolynomial_appendNode, AlgNode.evalVal_add,
          hC.1 Cmul.predSize Cmul.predSize.lt_succ_self]; rfl
      rw [hadd, hCmul, hC.2 (hq _) hg_mul, ih.2 g hg hq (Nat.le_of_succ_le hs), Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, pow_zero, mul_one]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show d - 1 - s + j = d - 1 - (s + 1) + (j + 1) by omega, pow_succ, mul_assoc]

private lemma aeval_finSuccEquiv_sum {k d : ℕ} (P : MvPolynomial (Fin (k + 1)) F)
    (h0 : P.degreeOf 0 < d) (g : Fin (k + 1) → MvPolynomial σ F) :
    ∑ j ∈ Finset.range d,
        MvPolynomial.aeval (g ∘ Fin.succ) ((MvPolynomial.finSuccEquiv F k P).coeff j) *
          (g 0) ^ j = MvPolynomial.aeval g P := by
  let Φ : Polynomial (MvPolynomial (Fin k) F) →+* MvPolynomial σ F :=
    Polynomial.eval₂RingHom (MvPolynomial.aeval (g ∘ Fin.succ)).toRingHom (g 0)
  have hcomp : Φ.comp (MvPolynomial.finSuccEquiv F k).toRingHom =
      (MvPolynomial.aeval g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Φ, MvPolynomial.finSuccEquiv_apply]
    · intro i; refine Fin.cases (by simp [Φ, MvPolynomial.finSuccEquiv_X_zero])
        (fun j ↦ by simp [Φ, MvPolynomial.finSuccEquiv_X_succ]) i
  have hdeg : (MvPolynomial.finSuccEquiv F k P).natDegree < d := by
    rwa [MvPolynomial.natDegree_finSuccEquiv]
  have hΦ := congrArg Φ
    (Polynomial.as_sum_range_C_mul_X_pow' (MvPolynomial.finSuccEquiv F k P) hdeg)
  simp only [map_sum, map_mul, map_pow, Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X] at hΦ
  exact hΦ.symm.trans (RingHom.congr_fun hcomp P)

private lemma mvHornerAux_spec {d : ℕ} (hd : 1 ≤ d) :
    ∀ {k : ℕ} (C : AlgebraicCircuit F σ) (vIdx : Fin k → Fin C.nodeSize)
      (P : MvPolynomial (Fin k) F) (g : Fin k → MvPolynomial σ F),
      (∀ i (hi : i < C.nodeSize), (mvHornerAux d C vIdx P).1.nodePoly
          ⟨i, Nat.lt_of_lt_of_le hi (mvHornerAux d C vIdx P).2⟩ = C.nodePoly ⟨i, hi⟩) ∧
      ((∀ j, P.degreeOf j < d) → (∀ j, C.nodePoly (vIdx j) = g j) →
        (mvHornerAux d C vIdx P).1.toMvPolynomial = MvPolynomial.aeval g P)
  | 0, C, _, P, _ => by
    refine ⟨fun _ hi ↦ C.nodePoly_appendNode_lt (.const (P.coeff 0)) hi, fun _ _ ↦ ?_⟩
    have hP : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.vars_eq_empty_iff_eq_C.mp (by ext j; exact j.elim0)
    rw [mvHornerAux, toMvPolynomial_appendNode, AlgNode.evalVal_const]
    conv_rhs => rw [hP, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | k + 1, C, vIdx, P, g => by
    dsimp only [mvHornerAux]
    have hrow := mvHornerRow_spec (d := d) (k := k) (mvHornerAux d)
      (fun C₀ v₀ P₀ g₀ ↦ mvHornerAux_spec hd C₀ v₀ P₀ g₀)
      (MvPolynomial.finSuccEquiv F k P) C (vIdx 0) (fun j ↦ vIdx j.succ) (d - 1)
    refine ⟨hrow.1, fun hdeg hg ↦ ?_⟩
    have hq : ∀ i (j : Fin k), ((MvPolynomial.finSuccEquiv F k P).coeff i).degreeOf j < d :=
      fun i j ↦ lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv P j i) (hdeg j.succ)
    rw [hrow.2 (g ∘ Fin.succ) (fun j ↦ hg j.succ) hq le_rfl, hg 0, Nat.sub_add_cancel hd]
    simp only [Nat.sub_self, zero_add]; exact aeval_finSuccEquiv_sum P (hdeg 0) g

/-- Correctness of `mvHorner` whenever `1 ≤ d` and `∀ j, P.degreeOf j < d`. -/
theorem toMvPolynomial_mvHorner {m d : ℕ} {P : MvPolynomial (Fin m) F} (hd : 1 ≤ d)
    (hdeg : ∀ j, P.degreeOf j < d) : (mvHorner m d P).toMvPolynomial = P := by
  by_cases hd1 : d ≤ 1
  · have hvars : P.vars = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false, MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
        not_not]
      have := hdeg j; omega
    simp only [mvHorner, hd1, ↓reduceIte, toMvPolynomial_ofConst]
    exact (MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars).symm
  · cases m with
    | zero =>
      simp only [mvHorner, hd1, ↓reduceIte, toMvPolynomial_ofConst]
      exact (MvPolynomial.vars_eq_empty_iff_eq_C.mp (by ext j; exact j.elim0)).symm
    | succ m' =>
      have hg : ∀ j : Fin (m' + 1), (mvHornerBase F m').nodePoly
          (⟨j.val, j.isLt⟩ : Fin (mvHornerBase F m').nodeSize) = MvPolynomial.X j :=
        fun _ ↦ nodePoly_var (hk := rfl)
      simp only [mvHorner, hd1, ↓reduceIte]
      rw [(mvHornerAux_spec hd (mvHornerBase F m')
        (fun j : Fin (m' + 1) ↦ (⟨j.val, j.isLt⟩ : Fin (mvHornerBase F m').nodeSize)) P
        MvPolynomial.X).2 hdeg hg, MvPolynomial.aeval_X_left_apply]

@[simp, grind =] theorem eval_mvHorner {m d : ℕ} {P : MvPolynomial (Fin m) F} (hd : 1 ≤ d)
    (hdeg : ∀ j, P.degreeOf j < d) (v : Fin m → F) :
    (mvHorner m d P).eval v = MvPolynomial.eval v P := by
  rw [← eval_toMvPolynomial, toMvPolynomial_mvHorner hd hdeg]

/-- Synthesizes a circuit for a single monomial term `MvPolynomial.monomial s c`. -/
noncomputable def monomial (s : σ →₀ ℕ) (c : F) : AlgebraicCircuit F σ :=
  if s.support.card = 0 then ofConst c
  else (ofConst c).mul (prodFin fun i : Fin s.support.card ↦
    (ofVar (s.support.equivFin.symm i).1).pow (s (s.support.equivFin.symm i).1))

@[simp, grind =] theorem toMvPolynomial_monomial (s : σ →₀ ℕ) (c : F) :
    (monomial s c).toMvPolynomial = MvPolynomial.monomial s c := by
  unfold monomial; split_ifs with h0
  · have hs : s = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)
    subst hs; rw [toMvPolynomial_ofConst]
    exact congrArg (fun f ↦ f c) (MvPolynomial.monomial_zero' (R := F) (σ := σ)).symm
  · rw [toMvPolynomial_mul, toMvPolynomial_ofConst, toMvPolynomial_prodFin]
    simp only [toMvPolynomial_pow, toMvPolynomial_ofVar]
    have hprod : (∏ i : Fin s.support.card,
        (MvPolynomial.X (s.support.equivFin.symm i).1 : MvPolynomial σ F) ^
          s (s.support.equivFin.symm i).1) =
        s.prod (fun x e ↦ (MvPolynomial.X x : MvPolynomial σ F) ^ e) := by
      rw [Finsupp.prod, ← Finset.prod_coe_sort s.support]
      exact Fintype.prod_equiv s.support.equivFin.symm _ _ fun _ ↦ rfl
    rw [hprod, MvPolynomial.monomial_eq]

/-- Node-size bound for `monomial`: at most `2 * d + 1` when exponent sum is at most `d`. -/
theorem nodeSize_monomial_le {s : σ →₀ ℕ} {d : ℕ} (hs : (s.sum fun _ e ↦ e) ≤ d)
    (c : F) : (monomial s c).nodeSize ≤ 2 * d + 1 := by
  unfold monomial; split_ifs with h0
  · simp
  · rw [nodeSize_mul, nodeSize_ofConst]
    have hr : 0 < s.support.card := Nat.pos_of_ne_zero h0
    have hprod := nodeSize_prodFin_le_sum hr (fun i : Fin s.support.card ↦
      (ofVar (s.support.equivFin.symm i).1 : AlgebraicCircuit F σ).pow
        (s (s.support.equivFin.symm i).1))
    have hpos : ∀ i : Fin s.support.card, 1 ≤ s (s.support.equivFin.symm i).1 := fun i ↦
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (s.support.equivFin.symm i).2))
    have hpow : ∀ i : Fin s.support.card,
        ((ofVar (s.support.equivFin.symm i).1).pow (s (s.support.equivFin.symm i).1)).nodeSize ≤
          2 * s (s.support.equivFin.symm i).1 - 1 := fun i ↦ by
      have h := nodeSize_pow_le (ofVar (s.support.equivFin.symm i).1 : AlgebraicCircuit F σ)
        (hpos i)
      rw [nodeSize_ofVar, mul_one] at h; omega
    have hsum1 : (∑ i : Fin s.support.card, (2 * s (s.support.equivFin.symm i).1 - 1)) +
        s.support.card = 2 * ∑ i : Fin s.support.card, s (s.support.equivFin.symm i).1 := by
      calc (∑ i : Fin s.support.card, (2 * s (s.support.equivFin.symm i).1 - 1)) + s.support.card
          = (∑ i : Fin s.support.card, (2 * s (s.support.equivFin.symm i).1 - 1)) +
              (∑ _i : Fin s.support.card, (1 : ℕ)) := by simp
        _ = ∑ i : Fin s.support.card, (2 * s (s.support.equivFin.symm i).1 - 1 + 1) :=
              Finset.sum_add_distrib.symm
        _ = ∑ i : Fin s.support.card, 2 * s (s.support.equivFin.symm i).1 :=
              Finset.sum_congr rfl fun i _ ↦ by have := hpos i; omega
        _ = 2 * ∑ i : Fin s.support.card, s (s.support.equivFin.symm i).1 :=
              (Finset.mul_sum _ _ _).symm
    have hsum2 : ∑ i : Fin s.support.card, s (s.support.equivFin.symm i).1 =
        s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum, ← Finset.sum_coe_sort s.support]
      exact Fintype.sum_equiv s.support.equivFin.symm _ _ fun _ ↦ rfl
    have hfin := hprod.trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ hpow i) _)
    rw [hsum2] at hsum1; omega

/-- Synthesizes a sparse sum-of-monomials circuit for `∑ s ∈ S, MvPolynomial.monomial s (c s)`. -/
noncomputable def sparse (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → F) :
    AlgebraicCircuit F σ :=
  sumFin fun i : Fin S.card ↦ monomial (S.equivFin.symm i).1 (c (S.equivFin.symm i).1)

@[simp, grind =] theorem toMvPolynomial_sparse (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → F) :
    (sparse S c).toMvPolynomial = ∑ s ∈ S, MvPolynomial.monomial s (c s) := by
  rw [sparse, toMvPolynomial_sumFin]; simp only [toMvPolynomial_monomial]
  rw [← Finset.sum_coe_sort S]; exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ ↦ rfl

/-- Node size of `sparse S c` is at most `max 1 S.card * (2 * d + 2)`. -/
theorem nodeSize_sparse_le (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → F) {d : ℕ}
    (hS : ∀ s ∈ S, (s.sum fun _ e ↦ e) ≤ d) :
    (sparse S c).nodeSize ≤ max 1 S.card * (2 * d + 2) := by
  by_cases h0 : S.card = 0
  · rw [sparse, sumFin_of_eq_zero h0, nodeSize_ofConst, h0]; simp
  · have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
    have hsum := nodeSize_sumFin_le hpos
      (fun i : Fin S.card ↦ monomial (S.equivFin.symm i).1 (c (S.equivFin.symm i).1))
      (fun i ↦ nodeSize_monomial_le (hS _ (S.equivFin.symm i).2) _)
    rw [max_eq_right hpos]
    calc (sparse S c).nodeSize ≤ S.card * (2 * d + 1) + (S.card - 1) := hsum
      _ ≤ S.card * (2 * d + 1) + S.card := by omega
      _ = S.card * (2 * d + 2) := by ring

/-- Sparse synthesis on `P.support` computes `P` identically. -/
theorem toMvPolynomial_sparse_support (P : MvPolynomial σ F) :
    (sparse P.support P.coeff).toMvPolynomial = P := by
  rw [toMvPolynomial_sparse, ← P.as_sum]

/-- Sparse synthesis on `P.support` uses at most `max 1 P.support.card * (2 * P.totalDegree + 2)`
nodes. -/
theorem nodeSize_sparse_support_le (P : MvPolynomial σ F) :
    (sparse P.support P.coeff).nodeSize ≤
      max 1 P.support.card * (2 * P.totalDegree + 2) :=
  nodeSize_sparse_le P.support P.coeff fun _ hs ↦ MvPolynomial.le_totalDegree hs

end Synthesis

section VarSupport

variable {F σ : Type*}

private lemma vars_X_subset [CommSemiring F] (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ F).vars ⊆ ({x} : Finset σ) := by
  classical
  intro y hy; rw [MvPolynomial.mem_vars_iff_mem_support] at hy
  rcases hy with ⟨d, hd, hyd⟩; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
  split_ifs at hd with hdx
  · subst hdx; exact Finsupp.support_single_subset hyd
  · exact absurd rfl hd

/-- Finite set of input variables appearing at `.var` nodes of circuit `C`. -/
noncomputable def varSet (C : AlgebraicCircuit F σ) : Finset σ := by
  classical
  exact (Finset.univ : Finset (Fin C.nodeSize)).biUnion fun k ↦
    match C.nodes ⟨k.val, k.isLt⟩ with | .var x => {x} | _ => ∅

/-- Characterization of membership in `C.varSet`. -/
theorem mem_varSet_iff {C : AlgebraicCircuit F σ} {x : σ} :
    x ∈ C.varSet ↔ ∃ k : Fin C.nodeSize, C.nodes ⟨k.val, k.isLt⟩ = .var x := by
  classical
  simp only [varSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    cases hnd : C.nodes ⟨k.val, k.isLt⟩ with
    | const _ => rw [hnd] at hk; simp at hk
    | var y => rw [hnd] at hk; simp only [Finset.mem_singleton] at hk; subst hk; exact ⟨k, hnd⟩
    | add _ _ => rw [hnd] at hk; simp at hk
    | mul _ _ => rw [hnd] at hk; simp at hk
  · rintro ⟨k, hk⟩; exact ⟨k, by simp [hk]⟩

/-- `C.varSet` has cardinality at most `C.nodeSize`. -/
theorem card_varSet_le_nodeSize (C : AlgebraicCircuit F σ) : C.varSet.card ≤ C.nodeSize := by
  classical
  have hle : C.varSet.card ≤ ∑ _k : Fin C.nodeSize, 1 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ by
      cases C.nodes ⟨k.val, k.isLt⟩ <;> simp)
  simpa using hle

/-- Every active variable of `C.nodePoly k` lies in `C.varSet`. -/
theorem vars_nodePoly_subset_varSet [CommSemiring F] (C : AlgebraicCircuit F σ)
    (k : Fin C.nodeSize) : (C.nodePoly k).vars ⊆ C.varSet := by
  classical
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    cases hnd : C.nodes ⟨k.val, k.isLt⟩ with
    | const _ => rw [nodePoly_const hnd, MvPolynomial.vars_C]; exact Finset.empty_subset _
    | var x =>
      rw [nodePoly_var hnd]
      exact (vars_X_subset x).trans (Finset.singleton_subset_iff.mpr (mem_varSet_iff.mpr ⟨k, hnd⟩))
    | add i j =>
      rw [nodePoly_add hnd]
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
        (ih i.val i.isLt ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ rfl)
        (ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl))
    | mul i j =>
      rw [nodePoly_mul hnd]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        (ih i.val i.isLt ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ rfl)
        (ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl))

/-- Variable-support lower bound: `C.toMvPolynomial.vars.card ≤ C.nodeSize`. -/
theorem card_vars_toMvPolynomial_le_nodeSize [CommSemiring F] (C : AlgebraicCircuit F σ) :
    C.toMvPolynomial.vars.card ≤ C.nodeSize :=
  (Finset.card_le_card (C.vars_nodePoly_subset_varSet
    ⟨C.predSize, C.predSize.lt_succ_self⟩)).trans C.card_varSet_le_nodeSize

end VarSupport

end AlgebraicCircuit

/-! ### Bounded-Degree, Bounded-Size Algebraic Circuit Complexity Class -/

/-- An `n`-variate polynomial `P` belongs to `InCircuitClass F n d s` if `P.totalDegree ≤ d` and
some algebraic circuit `C` with `C.nodeSize ≤ s` computes `P`. -/
@[expose]
def InCircuitClass (F : Type*) [CommSemiring F] (n d s : ℕ) (P : MvPolynomial (Fin n) F) : Prop :=
  P.totalDegree ≤ d ∧ ∃ C : AlgebraicCircuit F (Fin n), C.nodeSize ≤ s ∧ C.toMvPolynomial = P

/-- Characterization of membership in `InCircuitClass`. -/
@[grind =]
theorem inCircuitClass_iff {F : Type*} [CommSemiring F] {n d s : ℕ}
    {P : MvPolynomial (Fin n) F} : InCircuitClass F n d s P ↔
      P.totalDegree ≤ d ∧
        ∃ C : AlgebraicCircuit F (Fin n), C.nodeSize ≤ s ∧ C.toMvPolynomial = P := Iff.rfl

section CircuitClassAPI

variable {F : Type*} [CommSemiring F]

private lemma totalDegree_X_le_aux {R σ : Type*} [CommSemiring R] (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)

/-- Upward monotonicity of `InCircuitClass` in both degree and size bounds. -/
theorem InCircuitClass.mono {n d₁ d₂ s₁ s₂ : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InCircuitClass F n d₁ s₁ P) (hd : d₁ ≤ d₂) (hs : s₁ ≤ s₂) :
    InCircuitClass F n d₂ s₂ P :=
  ⟨h.1.trans hd, let ⟨C, hCs, hCP⟩ := h.2; ⟨C, hCs.trans hs, hCP⟩⟩

/-- Closure of `InCircuitClass` under scalar multiplication by `c : F`. -/
theorem InCircuitClass.smul {n d s : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InCircuitClass F n d s P) (c : F) : InCircuitClass F n d (s + 2) (c • P) := by
  rcases h with ⟨hdP, C, hs, rfl⟩
  refine ⟨(MvPolynomial.totalDegree_smul_le c _).trans hdP,
    (AlgebraicCircuit.ofConst c).mul C, ?_, by simp [MvPolynomial.smul_eq_C_mul]⟩
  rw [AlgebraicCircuit.nodeSize_mul, AlgebraicCircuit.nodeSize_ofConst]; omega

/-- Constant polynomials belong to `InCircuitClass F n d s` for any `s ≥ 1`. -/
theorem inCircuitClass_C {n d s : ℕ} (hs : 1 ≤ s) (c : F) :
    InCircuitClass F n d s (MvPolynomial.C c) :=
  ⟨by simp, .ofConst c, by simpa using hs, AlgebraicCircuit.toMvPolynomial_ofConst c⟩

/-- The zero polynomial belongs to `InCircuitClass F n d s` for any `s ≥ 1`. -/
theorem inCircuitClass_zero {n d s : ℕ} (hs : 1 ≤ s) :
    InCircuitClass F n d s (0 : MvPolynomial (Fin n) F) :=
  ⟨by simp, .ofConst 0, by simpa using hs, by simp⟩

/-- The constant polynomial `1` belongs to `InCircuitClass F n d s` for any `s ≥ 1`. -/
theorem inCircuitClass_one {n d s : ℕ} (hs : 1 ≤ s) :
    InCircuitClass F n d s (1 : MvPolynomial (Fin n) F) :=
  ⟨by simp, .ofConst 1, by simpa using hs, by simp⟩

/-- Input variable `X i` belongs to `InCircuitClass F n d s` when `1 ≤ d` and `1 ≤ s`. -/
theorem inCircuitClass_X {n d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (i : Fin n) :
    InCircuitClass F n d s (MvPolynomial.X i) :=
  ⟨(totalDegree_X_le_aux i).trans hd, .ofVar i, by simpa using hs,
    AlgebraicCircuit.toMvPolynomial_ofVar i⟩

/-- Binary addition closure of `InCircuitClass`. -/
theorem inCircuitClass_add {n d₁ d₂ s₁ s₂ : ℕ} {P Q : MvPolynomial (Fin n) F}
    (hP : InCircuitClass F n d₁ s₁ P) (hQ : InCircuitClass F n d₂ s₂ Q) :
    InCircuitClass F n (max d₁ d₂) (s₁ + s₂ + 1) (P + Q) := by
  rcases hP with ⟨hdP, C₁, hs₁, rfl⟩; rcases hQ with ⟨hdQ, C₂, hs₂, rfl⟩
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le_max hdP hdQ), C₁.add C₂, ?_, by simp⟩
  rw [AlgebraicCircuit.nodeSize_add]; omega

/-- Binary multiplication closure of `InCircuitClass`. -/
theorem inCircuitClass_mul {n d₁ d₂ s₁ s₂ : ℕ} {P Q : MvPolynomial (Fin n) F}
    (hP : InCircuitClass F n d₁ s₁ P) (hQ : InCircuitClass F n d₂ s₂ Q) :
    InCircuitClass F n (d₁ + d₂) (s₁ + s₂ + 1) (P * Q) := by
  rcases hP with ⟨hdP, C₁, hs₁, rfl⟩; rcases hQ with ⟨hdQ, C₂, hs₂, rfl⟩
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdP hdQ), C₁.mul C₂,
    ?_, by simp⟩
  rw [AlgebraicCircuit.nodeSize_mul]; omega

/-- Finite-sum closure of `InCircuitClass` when `0 < k`. -/
theorem inCircuitClass_sumFin {n k d s : ℕ} (hk : 0 < k) {P : Fin k → MvPolynomial (Fin n) F}
    (hP : ∀ i, InCircuitClass F n d s (P i)) :
    InCircuitClass F n d (k * s + (k - 1)) (∑ i : Fin k, P i) := by
  choose C hC using fun i ↦ (hP i).2
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ (hP i).1),
    AlgebraicCircuit.sumFin C, AlgebraicCircuit.nodeSize_sumFin_le hk C (fun i ↦ (hC i).1), ?_⟩
  simp [AlgebraicCircuit.toMvPolynomial_sumFin, fun i ↦ (hC i).2]

/-- Variable-renaming closure of `InCircuitClass`. -/
theorem inCircuitClass_rename {m n d s : ℕ} (f : Fin m → Fin n) {P : MvPolynomial (Fin m) F}
    (hP : InCircuitClass F m d s P) : InCircuitClass F n d s (MvPolynomial.rename f P) := by
  rcases hP with ⟨hdP, C, hs, rfl⟩
  exact ⟨(MvPolynomial.totalDegree_rename_le f _).trans hdP, C.rename f, by simpa using hs,
    C.toMvPolynomial_rename f⟩

/-- Partial-evaluation closure of `InCircuitClass`. -/
theorem inCircuitClass_partialEval {n d s : ℕ} (a : Fin n → Option F) {P : MvPolynomial (Fin n) F}
    (hP : InCircuitClass F n d s P) :
    InCircuitClass F n d s (MvPolynomial.bind₁
      (fun x ↦ match a x with | some c => MvPolynomial.C c | none => MvPolynomial.X x) P) := by
  rcases hP with ⟨hdP, C, hs, rfl⟩
  refine ⟨(MvPolynomial.totalDegree_bind₁_le (D := 1) (fun x ↦ ?_) _).trans
      (by simpa using hdP),
    C.partialEval a, by simpa using hs, C.toMvPolynomial_partialEval a⟩
  cases a x <;> [exact totalDegree_X_le_aux x; simp]

/-- Substitution closure of `InCircuitClass`. -/
theorem inCircuitClass_subst {m n d₁ d₂ s₁ s₂ : ℕ} {P : MvPolynomial (Fin m) F}
    {Q : Fin m → MvPolynomial (Fin n) F} (hP : InCircuitClass F m d₁ s₁ P)
    (hQ : ∀ i, InCircuitClass F n d₂ s₂ (Q i)) (hs₂ : 1 ≤ s₂) :
    InCircuitClass F n (d₁ * d₂) (s₁ * s₂) (MvPolynomial.bind₁ Q P) := by
  rcases hP with ⟨hdP, CP, hsP, rfl⟩; choose CQ hCQ using fun i ↦ (hQ i).2
  refine ⟨(MvPolynomial.totalDegree_bind₁_le (fun i ↦ (hQ i).1) _).trans
      (Nat.mul_le_mul_right d₂ hdP),
    CP.subst CQ, (CP.nodeSize_subst_le CQ (fun i ↦ (hCQ i).1) hs₂).trans
      (Nat.mul_le_mul_right s₂ hsP), ?_⟩
  simp [AlgebraicCircuit.toMvPolynomial_subst, fun i ↦ (hCQ i).2]

/-- Sparse synthesis membership in `InCircuitClass`. -/
theorem inCircuitClass_of_sparse {n : ℕ} (P : MvPolynomial (Fin n) F) :
    InCircuitClass F n P.totalDegree (max 1 P.support.card * (2 * P.totalDegree + 2)) P :=
  ⟨le_rfl, AlgebraicCircuit.sparse P.support P.coeff,
    AlgebraicCircuit.nodeSize_sparse_support_le P,
    AlgebraicCircuit.toMvPolynomial_sparse_support P⟩

/-- Univariate Horner synthesis membership in `InCircuitClass`. -/
theorem inCircuitClass_toMvPolynomial {n : ℕ} (p : Polynomial F) (i : Fin n) :
    InCircuitClass F n p.natDegree (if p.natDegree = 0 then 1 else 3 * p.natDegree + 2)
      (p.toMvPolynomial i) := by
  refine ⟨?_, AlgebraicCircuit.horner p i, AlgebraicCircuit.nodeSize_horner_le p i,
    AlgebraicCircuit.toMvPolynomial_horner p i⟩
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, Polynomial.toMvPolynomial_C, map_pow, Polynomial.toMvPolynomial_X]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans (le_trans
    (by simpa using Nat.mul_le_mul_left j (totalDegree_X_le_aux (R := F) i))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Multivariate Horner synthesis membership in `InCircuitClass`. -/
theorem inCircuitClass_mvHorner {m d : ℕ} (hd : 1 ≤ d) {P : MvPolynomial (Fin m) F}
    (hdeg : ∀ j, P.degreeOf j < d) :
    InCircuitClass F m (m * (d - 1)) (if d = 1 ∨ m = 0 then 1 else m + 3 * d ^ m - 2) P := by
  refine ⟨?_, AlgebraicCircuit.mvHorner m d P, AlgebraicCircuit.nodeSize_mvHorner_le hd P,
    AlgebraicCircuit.toMvPolynomial_mvHorner hd hdeg⟩
  refine Finset.sup_le fun s hs ↦ ?_
  calc s.sum (fun _ e ↦ e) = ∑ j : Fin m, s j := Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
    _ ≤ ∑ _j : Fin m, (d - 1) := Finset.sum_le_sum fun j _ ↦ by
        have := MvPolynomial.monomial_le_degreeOf j hs; have := hdeg j; omega
    _ = m * (d - 1) := by simp

/-- Active-variable cardinality bound for `InCircuitClass`. -/
theorem card_vars_le_of_inCircuitClass {n d s : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InCircuitClass F n d s P) : P.vars.card ≤ s := by
  rcases h with ⟨_, C, hCs, rfl⟩; exact C.card_vars_toMvPolynomial_le_nodeSize.trans hCs

/-- No polynomial lies in `InCircuitClass F n d 0` because every circuit has at least one node. -/
theorem not_inCircuitClass_zero {n d : ℕ} (P : MvPolynomial (Fin n) F) :
    ¬ InCircuitClass F n d 0 P := by
  rintro ⟨_, C, hC, _⟩; have := C.one_le_nodeSize; omega

end CircuitClassAPI

end PaperLib
