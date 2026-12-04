module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weighted Directed Acyclic Linear Networks and Transposition

Foundational algebraic theory of weighted directed acyclic linear networks (signal-flow graphs in
the sense of Crochiere and Oppenheim, 1975): topologically ordered inductive evaluation, nilpotency
of strictly upper-triangular adjacency matrices, Neumann-series path and transfer matrices, the
Crochiere--Oppenheim Network Transposition Theorem, diagonal sign-propagation invariance,
unsigned-weight decomposition over strictly ordered commutative rings, and concrete witnesses.

## Main declarations

* `FastFourier.LinearNetwork`: weighted DAG linear network on `Fin N` with strictly upper-triangular
  adjacency matrix `weight`, `m` input terminals, and `k` output terminals.
* `FastFourier.LinearNetwork.inputVec`, `FastFourier.LinearNetwork.evalVertex`,
  `FastFourier.LinearNetwork.eval`, `FastFourier.LinearNetwork.evalLinearMap`: topological vertex
  evaluation and bundled `R`-linear input-output map.
* `FastFourier.LinearNetwork.weight_pow_eq_zero_of_lt`,
  `FastFourier.LinearNetwork.weight_pow_self_eq_zero`,
  `FastFourier.LinearNetwork.pathMatrix`, `FastFourier.LinearNetwork.one_sub_mul_pathMatrix`,
  `FastFourier.LinearNetwork.pathMatrix_mul_one_sub`,
  `FastFourier.LinearNetwork.evalVertex_eq_pathMatrix_transpose_mulVec`,
  `FastFourier.LinearNetwork.transferMatrix`,
  `FastFourier.LinearNetwork.eval_eq_transferMatrix_mulVec`: nilpotency, Neumann series, and exact
  representation of network evaluation by the transfer matrix.
* `FastFourier.LinearNetwork.transpose`, `FastFourier.LinearNetwork.pathMatrix_transpose`,
  `FastFourier.LinearNetwork.transferMatrix_transpose`,
  `FastFourier.LinearNetwork.dotProduct_eval_eq_dotProduct_eval_transpose`: reversed-graph network
  transposition and the Crochiere--Oppenheim Network Transposition Theorem.
* `FastFourier.LinearNetwork.resign`, `FastFourier.LinearNetwork.pathMatrix_resign`,
  `FastFourier.LinearNetwork.transferMatrix_resign`, `FastFourier.LinearNetwork.eval_resign`:
  involution sign-propagation gauge transformations preserving the transfer matrix and evaluation.
* `FastFourier.LinearNetwork.edgeSign`, `FastFourier.LinearNetwork.absWeight`,
  `FastFourier.LinearNetwork.evalVertex_eq_signed_abs`: sign-magnitude factorization of edge
  weights over strictly ordered commutative rings.
* `FastFourier.LinearNetwork.butterfly2Network`,
  `FastFourier.LinearNetwork.asymmetricWitnessNetwork`: concrete nontrivial witnesses over `ℂ` and
  `ℝ`.
-/

@[expose] public section

open scoped Matrix

namespace FastFourier

/-- A weighted directed acyclic linear network (signal-flow graph) over a commutative ring `R`
with `N` topologically ordered vertices `Fin N`, `m` input terminals, and `k` output terminals.
Acyclicity is encoded by the strictly upper-triangular condition `weight u v = 0` whenever
`¬ u < v`. -/
@[ext]
structure LinearNetwork (R : Type*) [CommRing R] (N m k : ℕ) where
  /-- Edge weight matrix where `weight u v` is the gain of the directed edge `u → v`. -/
  weight : Matrix (Fin N) (Fin N) R
  /-- Topological ordering condition: edges only run strictly forward (`u < v`). -/
  strictlyUpper : ∀ u v : Fin N, ¬ u < v → weight u v = 0
  /-- Assignment of the `m` input terminals to network vertices. -/
  inputs : Fin m → Fin N
  /-- Assignment of the `k` output terminals to network vertices. -/
  outputs : Fin k → Fin N

namespace LinearNetwork

section Evaluation

variable {R : Type*} [CommRing R] {N m k : ℕ}

/-- Input injection vector at vertex `v`, summing all input values `x i` injected at vertex `v`. -/
def inputVec (net : LinearNetwork R N m k) (x : Fin m → R) (v : Fin N) : R :=
  ∑ i : Fin m, if net.inputs i = v then x i else 0

lemma inputVec_def (net : LinearNetwork R N m k) (x : Fin m → R) (v : Fin N) :
    net.inputVec x v = ∑ i : Fin m, if net.inputs i = v then x i else 0 :=
  rfl

@[simp, grind =]
lemma inputVec_zero (net : LinearNetwork R N m k) :
    net.inputVec 0 = 0 := by
  ext v
  simp [inputVec]

@[simp, grind =]
lemma inputVec_add (net : LinearNetwork R N m k) (x y : Fin m → R) :
    net.inputVec (x + y) = net.inputVec x + net.inputVec y := by
  ext v
  simp only [inputVec, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

@[simp, grind =]
lemma inputVec_smul (net : LinearNetwork R N m k) (c : R) (x : Fin m → R) :
    net.inputVec (c • x) = c • net.inputVec x := by
  ext v
  simp only [inputVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Inductive topological evaluation of the signal at each vertex `v : Fin N` by well-founded
recursion on `v.val`. -/
def evalVertex (net : LinearNetwork R N m k) (x : Fin m → R) (v : Fin N) : R :=
  net.inputVec x v +
    ∑ u : Fin N, if _h : u < v then net.weight u v * net.evalVertex x u else 0
termination_by v.val

/-- Unfolded fixed-point equation satisfied by `evalVertex` at every vertex `v`. -/
lemma evalVertex_eq (net : LinearNetwork R N m k) (x : Fin m → R) (v : Fin N) :
    net.evalVertex x v =
      net.inputVec x v + ∑ u : Fin N, net.weight u v * net.evalVertex x u := by
  rw [evalVertex]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [net.strictlyUpper u v h, zero_mul]

@[simp, grind =]
lemma evalVertex_zero (net : LinearNetwork R N m k) :
    net.evalVertex 0 = 0 := by
  have h : ∀ (n : ℕ) (v : Fin N), v.val = n → net.evalVertex 0 v = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      rw [evalVertex_eq, inputVec_zero, Pi.zero_apply, zero_add]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases huv : u < v
      · rw [ih u.val (hv ▸ huv) u rfl, mul_zero]
      · rw [net.strictlyUpper u v huv, zero_mul]
  ext v
  exact h v.val v rfl

@[simp, grind =]
lemma evalVertex_add (net : LinearNetwork R N m k) (x y : Fin m → R) :
    net.evalVertex (x + y) = net.evalVertex x + net.evalVertex y := by
  have h : ∀ (n : ℕ) (v : Fin N), v.val = n →
      net.evalVertex (x + y) v = net.evalVertex x v + net.evalVertex y v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      rw [evalVertex_eq, evalVertex_eq, evalVertex_eq, inputVec_add, Pi.add_apply]
      have hsum : ∑ u : Fin N, net.weight u v * net.evalVertex (x + y) u =
          ∑ u : Fin N, net.weight u v * net.evalVertex x u +
            ∑ u : Fin N, net.weight u v * net.evalVertex y u := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huv : u < v
        · rw [ih u.val (hv ▸ huv) u rfl, mul_add]
        · rw [net.strictlyUpper u v huv, zero_mul, zero_mul, zero_mul, add_zero]
      rw [hsum]
      ring
  ext v
  exact h v.val v rfl

@[simp, grind =]
lemma evalVertex_smul (net : LinearNetwork R N m k) (c : R) (x : Fin m → R) :
    net.evalVertex (c • x) = c • net.evalVertex x := by
  have h : ∀ (n : ℕ) (v : Fin N), v.val = n →
      net.evalVertex (c • x) v = c * net.evalVertex x v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      rw [evalVertex_eq, evalVertex_eq, inputVec_smul, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases huv : u < v
      · rw [ih u.val (hv ▸ huv) u rfl]
        ring
      · rw [net.strictlyUpper u v huv, zero_mul, zero_mul, mul_zero]
  ext v
  exact h v.val v rfl

/-- Output evaluation map of a linear network, reading off `evalVertex` at each output terminal. -/
def eval (net : LinearNetwork R N m k) (x : Fin m → R) : Fin k → R :=
  fun j ↦ net.evalVertex x (net.outputs j)

lemma eval_def (net : LinearNetwork R N m k) (x : Fin m → R) :
    net.eval x = fun j ↦ net.evalVertex x (net.outputs j) :=
  rfl

@[simp, grind =]
lemma eval_apply (net : LinearNetwork R N m k) (x : Fin m → R) (j : Fin k) :
    net.eval x j = net.evalVertex x (net.outputs j) :=
  rfl

@[simp, grind =]
lemma eval_zero (net : LinearNetwork R N m k) : net.eval 0 = 0 := by
  ext j
  simp [eval]

@[simp, grind =]
lemma eval_add (net : LinearNetwork R N m k) (x y : Fin m → R) :
    net.eval (x + y) = net.eval x + net.eval y := by
  ext j
  simp [eval]

@[simp, grind =]
lemma eval_smul (net : LinearNetwork R N m k) (c : R) (x : Fin m → R) :
    net.eval (c • x) = c • net.eval x := by
  ext j
  simp [eval]

/-- Bundled `R`-linear map `(Fin m → R) →ₗ[R] (Fin k → R)` computed by a linear network. -/
def evalLinearMap (net : LinearNetwork R N m k) : (Fin m → R) →ₗ[R] (Fin k → R) where
  toFun := net.eval
  map_add' := net.eval_add
  map_smul' := net.eval_smul

lemma evalLinearMap_def (net : LinearNetwork R N m k) :
    (net.evalLinearMap : (Fin m → R) → (Fin k → R)) = net.eval :=
  rfl

@[simp, grind =]
lemma evalLinearMap_apply (net : LinearNetwork R N m k) (x : Fin m → R) :
    net.evalLinearMap x = net.eval x :=
  rfl

end Evaluation

section PathAndTransfer

variable {R : Type*} [CommRing R] {N m k : ℕ}

/-- Every `t`-fold power of the strictly upper-triangular weight matrix vanishes on entries `(u, v)`
with `v.val < u.val + t`. -/
theorem weight_pow_eq_zero_of_lt (net : LinearNetwork R N m k) :
    ∀ (t : ℕ) (u v : Fin N), v.val < u.val + t → (net.weight ^ t) u v = 0
  | 0, u, v, h => by
    rw [pow_zero, Matrix.one_apply_ne]
    intro huv
    subst huv
    omega
  | t + 1, u, v, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwv : w < v
    · have hlt : w.val < u.val + t := by
        have hwv' : w.val < v.val := hwv
        omega
      rw [weight_pow_eq_zero_of_lt net t u w hlt, zero_mul]
    · rw [net.strictlyUpper w v hwv, mul_zero]

/-- Nilpotency of the adjacency matrix: `net.weight ^ N = 0`. -/
theorem weight_pow_self_eq_zero (net : LinearNetwork R N m k) :
    net.weight ^ N = 0 := by
  ext u v
  exact net.weight_pow_eq_zero_of_lt N u v (by omega)

/-- Neumann-series path-gain matrix `∑ t ∈ Finset.range N, net.weight ^ t`, whose `(u, v)` entry
is the sum of products of edge weights over all directed paths from `u` to `v`. -/
def pathMatrix (net : LinearNetwork R N m k) : Matrix (Fin N) (Fin N) R :=
  ∑ t ∈ Finset.range N, net.weight ^ t

lemma pathMatrix_def (net : LinearNetwork R N m k) :
    net.pathMatrix = ∑ t ∈ Finset.range N, net.weight ^ t :=
  rfl

/-- Left inverse Neumann identity `(1 - W) * P = 1` for the path-gain matrix `P = pathMatrix`. -/
theorem one_sub_mul_pathMatrix (net : LinearNetwork R N m k) :
    (1 - net.weight) * net.pathMatrix = 1 := by
  rw [pathMatrix_def, mul_neg_geom_sum, net.weight_pow_self_eq_zero, sub_zero]

/-- Right inverse Neumann identity `P * (1 - W) = 1` for the path-gain matrix `P = pathMatrix`. -/
theorem pathMatrix_mul_one_sub (net : LinearNetwork R N m k) :
    net.pathMatrix * (1 - net.weight) = 1 := by
  rw [pathMatrix_def, geom_sum_mul_neg, net.weight_pow_self_eq_zero, sub_zero]

/-- Closed-form matrix expression for all vertex values:
`evalVertex net x = net.pathMatrixᵀ *ᵥ inputVec net x`. -/
theorem evalVertex_eq_pathMatrix_transpose_mulVec (net : LinearNetwork R N m k) (x : Fin m → R) :
    net.evalVertex x = net.pathMatrixᵀ *ᵥ net.inputVec x := by
  have hlin : (1 - net.weightᵀ) *ᵥ net.evalVertex x = net.inputVec x := by
    ext v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, net.evalVertex_eq x v]
    have hmul : (net.weightᵀ *ᵥ net.evalVertex x) v =
        ∑ u : Fin N, net.weight u v * net.evalVertex x u := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, add_sub_cancel_right]
  have hinv : net.pathMatrixᵀ * (1 - net.weightᵀ) = 1 := by
    calc
      net.pathMatrixᵀ * (1 - net.weightᵀ)
          = ((1 - net.weight) * net.pathMatrix)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one]
      _ = 1 := by rw [net.one_sub_mul_pathMatrix, Matrix.transpose_one]
  calc
    net.evalVertex x = (1 : Matrix (Fin N) (Fin N) R) *ᵥ net.evalVertex x := by
      rw [Matrix.one_mulVec]
    _ = (net.pathMatrixᵀ * (1 - net.weightᵀ)) *ᵥ net.evalVertex x := by rw [hinv]
    _ = net.pathMatrixᵀ *ᵥ ((1 - net.weightᵀ) *ᵥ net.evalVertex x) := by
      rw [Matrix.mulVec_mulVec]
    _ = net.pathMatrixᵀ *ᵥ net.inputVec x := by rw [hlin]

/-- End-to-end `k × m` transfer matrix of a linear network, with `(j, i)` entry equal to the total
path gain from input vertex `inputs i` to output vertex `outputs j`. -/
def transferMatrix (net : LinearNetwork R N m k) : Matrix (Fin k) (Fin m) R :=
  Matrix.of fun j i ↦ net.pathMatrix (net.inputs i) (net.outputs j)

lemma transferMatrix_def (net : LinearNetwork R N m k) :
    net.transferMatrix = Matrix.of fun j i ↦ net.pathMatrix (net.inputs i) (net.outputs j) :=
  rfl

@[simp, grind =]
lemma transferMatrix_apply (net : LinearNetwork R N m k) (j : Fin k) (i : Fin m) :
    net.transferMatrix j i = net.pathMatrix (net.inputs i) (net.outputs j) :=
  rfl

/-- Exact transfer-matrix representation of network evaluation:
`net.eval x = net.transferMatrix *ᵥ x`. -/
theorem eval_eq_transferMatrix_mulVec (net : LinearNetwork R N m k) (x : Fin m → R) :
    net.eval x = net.transferMatrix *ᵥ x := by
  ext j
  rw [eval_apply, net.evalVertex_eq_pathMatrix_transpose_mulVec x]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inputVec_def, Finset.mul_sum,
    transferMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ v : Fin N,
      net.pathMatrix v (net.outputs j) * (if net.inputs i = v then x i else 0) =
        if v = net.inputs i then net.pathMatrix (net.inputs i) (net.outputs j) * x i else 0 := by
    intro v
    by_cases hv : v = net.inputs i
    · subst hv
      simp
    · have hv' : net.inputs i ≠ v := Ne.symm hv
      simp [hv, hv']
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end PathAndTransfer

section Transposition

variable {R : Type*} [CommRing R] {N m k : ℕ}

/-- Reversed-graph (transposed) linear network in the sense of Crochiere and Oppenheim (1975):
all directed edges are reversed along the order-reversing involution `Fin.rev`, while input and
output terminals are swapped. -/
def transpose (net : LinearNetwork R N m k) : LinearNetwork R N k m where
  weight := Matrix.of fun u v ↦ net.weight (Fin.rev v) (Fin.rev u)
  strictlyUpper u v h := by
    apply net.strictlyUpper
    intro hrev
    exact h (Fin.rev_lt_rev.mp hrev)
  inputs j := Fin.rev (net.outputs j)
  outputs i := Fin.rev (net.inputs i)

@[simp, grind =]
lemma transpose_weight (net : LinearNetwork R N m k) (u v : Fin N) :
    net.transpose.weight u v = net.weight (Fin.rev v) (Fin.rev u) :=
  rfl

@[simp, grind =]
lemma transpose_inputs (net : LinearNetwork R N m k) (j : Fin k) :
    net.transpose.inputs j = Fin.rev (net.outputs j) :=
  rfl

@[simp, grind =]
lemma transpose_outputs (net : LinearNetwork R N m k) (i : Fin m) :
    net.transpose.outputs i = Fin.rev (net.inputs i) :=
  rfl

@[simp, grind =]
lemma transpose_transpose (net : LinearNetwork R N m k) :
    net.transpose.transpose = net := by
  ext u v
  · simp
  · simp
  · simp

private lemma transpose_weight_pow (net : LinearNetwork R N m k) :
    ∀ (t : ℕ) (u v : Fin N),
      (net.transpose.weight ^ t) u v = (net.weight ^ t) (Fin.rev v) (Fin.rev u)
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · have hrev : Fin.rev v ≠ Fin.rev u := fun h ↦ huv (Fin.rev_injective h).symm
      simp [huv, hrev]
  | t + 1, u, v => by
    rw [pow_succ, pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun w ↦ ?_
    simp only [Fin.revPerm_apply, transpose_weight,
      transpose_weight_pow net t u w, mul_comm]

/-- Path-gain matrix of the transposed network:
`net.transpose.pathMatrix u v = net.pathMatrix (Fin.rev v) (Fin.rev u)`. -/
theorem pathMatrix_transpose (net : LinearNetwork R N m k) (u v : Fin N) :
    net.transpose.pathMatrix u v = net.pathMatrix (Fin.rev v) (Fin.rev u) := by
  simp only [pathMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ transpose_weight_pow net t u v

/-- Crochiere--Oppenheim Network Transposition Theorem (matrix form): reversing all edges and
swapping inputs with outputs transposes the network transfer matrix. -/
theorem transferMatrix_transpose (net : LinearNetwork R N m k) :
    net.transpose.transferMatrix = net.transferMatrixᵀ := by
  ext i j
  simp [pathMatrix_transpose]

/-- Crochiere--Oppenheim Network Transposition Theorem (bilinear adjoint form):
`dotProduct (net.eval x) z = dotProduct x (net.transpose.eval z)`. -/
theorem dotProduct_eval_eq_dotProduct_eval_transpose (net : LinearNetwork R N m k)
    (x : Fin m → R) (z : Fin k → R) :
    dotProduct (net.eval x) z = dotProduct x (net.transpose.eval z) := by
  rw [net.eval_eq_transferMatrix_mulVec x, net.transpose.eval_eq_transferMatrix_mulVec z,
    net.transferMatrix_transpose, Matrix.mulVec_transpose, dotProduct_comm _ z,
    Matrix.dotProduct_mulVec, dotProduct_comm]

end Transposition

section SignPropagation

variable {R : Type*} [CommRing R] {N m k : ℕ}

/-- Diagonal gauge transformation (sign propagation) scaling each directed edge `u → v` by
`s u * s v` while keeping the input and output terminal assignments unchanged. -/
def resign (net : LinearNetwork R N m k) (s : Fin N → R) : LinearNetwork R N m k where
  weight := Matrix.of fun u v ↦ s u * s v * net.weight u v
  strictlyUpper u v h := by
    simp [net.strictlyUpper u v h]
  inputs := net.inputs
  outputs := net.outputs

@[simp, grind =]
lemma resign_weight (net : LinearNetwork R N m k) (s : Fin N → R) (u v : Fin N) :
    (net.resign s).weight u v = s u * s v * net.weight u v :=
  rfl

@[simp, grind =]
lemma resign_inputs (net : LinearNetwork R N m k) (s : Fin N → R) :
    (net.resign s).inputs = net.inputs :=
  rfl

@[simp, grind =]
lemma resign_outputs (net : LinearNetwork R N m k) (s : Fin N → R) :
    (net.resign s).outputs = net.outputs :=
  rfl

private lemma resign_weight_pow (net : LinearNetwork R N m k) {s : Fin N → R}
    (hs : ∀ v, s v * s v = 1) :
    ∀ (t : ℕ) (u v : Fin N),
      ((net.resign s).weight ^ t) u v = s u * s v * (net.weight ^ t) u v
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [hs u, mul_one]
    · rw [mul_zero]
  | t + 1, u, v => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [resign_weight_pow net hs t u w, resign_weight]
    calc
      s u * s w * (net.weight ^ t) u w * (s w * s v * net.weight w v)
          = s u * s v * (s w * s w) * ((net.weight ^ t) u w * net.weight w v) := by ring
      _ = s u * s v * ((net.weight ^ t) u w * net.weight w v) := by rw [hs w, mul_one]

/-- Path-gain matrix under a vertex sign-involution `s` (`∀ v, s v * s v = 1`):
`(net.resign s).pathMatrix u v = s u * s v * net.pathMatrix u v`. -/
theorem pathMatrix_resign (net : LinearNetwork R N m k) {s : Fin N → R}
    (hs : ∀ v, s v * s v = 1) (u v : Fin N) :
    (net.resign s).pathMatrix u v = s u * s v * net.pathMatrix u v := by
  simp only [pathMatrix_def, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ resign_weight_pow net hs t u v

/-- Sign-propagation invariance of the transfer matrix: any vertex involution `s` equal to `1` at
all input and output terminals leaves the transfer matrix unchanged. -/
theorem transferMatrix_resign (net : LinearNetwork R N m k) {s : Fin N → R}
    (hs : ∀ v, s v * s v = 1)
    (hin : ∀ i, s (net.inputs i) = 1)
    (hout : ∀ j, s (net.outputs j) = 1) :
    (net.resign s).transferMatrix = net.transferMatrix := by
  ext j i
  simp [pathMatrix_resign net hs, hin i, hout j]

/-- Sign-propagation invariance of network evaluation: any vertex involution `s` equal to `1` at
all input and output terminals leaves the input-output evaluation map unchanged. -/
theorem eval_resign (net : LinearNetwork R N m k) {s : Fin N → R}
    (hs : ∀ v, s v * s v = 1)
    (hin : ∀ i, s (net.inputs i) = 1)
    (hout : ∀ j, s (net.outputs j) = 1) :
    (net.resign s).eval = net.eval := by
  ext x j
  rw [eval_eq_transferMatrix_mulVec, eval_eq_transferMatrix_mulVec,
    net.transferMatrix_resign hs hin hout]

end SignPropagation

section OrderedSigns

variable {R : Type*} [CommRing R] [LinearOrder R] {N m k : ℕ}

/-- Sign `±1` of edge `(u, v)` in an ordered commutative ring, equal to `1` when `0 ≤ weight u v`
and `-1` otherwise. -/
def edgeSign (net : LinearNetwork R N m k) (u v : Fin N) : R :=
  if 0 ≤ net.weight u v then 1 else -1

lemma edgeSign_def (net : LinearNetwork R N m k) (u v : Fin N) :
    net.edgeSign u v = if 0 ≤ net.weight u v then 1 else -1 :=
  rfl

/-- Unsigned (absolute-value) edge weight `|weight u v|` in an ordered commutative ring. -/
def absWeight (net : LinearNetwork R N m k) (u v : Fin N) : R :=
  |net.weight u v|

lemma absWeight_def (net : LinearNetwork R N m k) (u v : Fin N) :
    net.absWeight u v = |net.weight u v| :=
  rfl

lemma edgeSign_mem_pm_one (net : LinearNetwork R N m k) (u v : Fin N) :
    net.edgeSign u v = 1 ∨ net.edgeSign u v = -1 := by
  simp only [edgeSign]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

section StrictOrderedSigns

variable [IsStrictOrderedRing R]

lemma absWeight_nonneg (net : LinearNetwork R N m k) (u v : Fin N) :
    0 ≤ net.absWeight u v :=
  abs_nonneg _

@[simp, grind =]
lemma edgeSign_mul_absWeight (net : LinearNetwork R N m k) (u v : Fin N) :
    net.edgeSign u v * net.absWeight u v = net.weight u v := by
  simp only [edgeSign, absWeight]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

/-- Elimination of negative scalar multipliers at vertex updates: every vertex evaluation splits
into additions and subtractions (`edgeSign ∈ {1, -1}`) of nonnegative weights `absWeight`. -/
theorem evalVertex_eq_signed_abs (net : LinearNetwork R N m k) (x : Fin m → R) (v : Fin N) :
    net.evalVertex x v =
      net.inputVec x v +
        ∑ u : Fin N, net.edgeSign u v * (net.absWeight u v * net.evalVertex x u) := by
  rw [net.evalVertex_eq x v]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_assoc, net.edgeSign_mul_absWeight]

end StrictOrderedSigns

end OrderedSigns

section Witnesses

/-- Concrete 4-node, 2-input, 2-output linear network over `ℂ` realizing the size-2 DFT butterfly
`![x 0 + x 1, x 0 - x 1]` (inputs at vertices `0, 1`; outputs at vertices `2, 3`). -/
def butterfly2Network : LinearNetwork ℂ 4 2 2 where
  weight := Matrix.of fun u v ↦
    if u = 0 ∧ v = 2 then 1
    else if u = 1 ∧ v = 2 then 1
    else if u = 0 ∧ v = 3 then 1
    else if u = 1 ∧ v = 3 then -1
    else 0
  strictlyUpper u v h := by
    fin_cases u <;> fin_cases v <;> simp at h ⊢
  inputs := ![0, 1]
  outputs := ![2, 3]

/-- The size-2 butterfly network evaluates to `![x 0 + x 1, x 0 - x 1]` for every
`x : Fin 2 → ℂ`. -/
theorem butterfly2Network_eval (x : Fin 2 → ℂ) :
    butterfly2Network.eval x = ![x 0 + x 1, x 0 - x 1] := by
  have h0 : butterfly2Network.evalVertex x 0 = x 0 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [butterfly2Network]
  have h1 : butterfly2Network.evalVertex x 1 = x 1 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [butterfly2Network]
  have h2 : butterfly2Network.evalVertex x 2 = x 0 + x 1 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_two, Fin.sum_univ_four, h0, h1]
    simp [butterfly2Network]
  have h3 : butterfly2Network.evalVertex x 3 = x 0 - x 1 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_two, Fin.sum_univ_four, h0, h1]
    simp [butterfly2Network, sub_eq_add_neg]
  ext j
  fin_cases j
  · simpa [eval, butterfly2Network] using h2
  · simpa [eval, butterfly2Network] using h3

/-- Concrete 5-node, 3-input, 2-output linear network over `ℝ` with multi-hop paths, negative
edge weights, and an interior vertex `2` (`0 → 2` of weight `-2`, `1 → 2` of weight `3`, `0 → 3`
of weight `1`, `2 → 3` of weight `-1`, `2 → 4` of weight `5`, `3 → 4` of weight `-4`; inputs at
`0, 1, 0`, testing coincident input injection at vertex `0`; outputs at `3, 4`). -/
def asymmetricWitnessNetwork : LinearNetwork ℝ 5 3 2 where
  weight := Matrix.of fun u v ↦
    if u = 0 ∧ v = 2 then (-2 : ℝ)
    else if u = 1 ∧ v = 2 then 3
    else if u = 0 ∧ v = 3 then 1
    else if u = 2 ∧ v = 3 then -1
    else if u = 2 ∧ v = 4 then 5
    else if u = 3 ∧ v = 4 then -4
    else 0
  strictlyUpper u v h := by
    fin_cases u <;> fin_cases v <;> simp at h ⊢
  inputs := ![0, 1, 0]
  outputs := ![3, 4]

/-- Explicit evaluation of `asymmetricWitnessNetwork` exhibiting multi-hop path accumulation:
`y 0 = 3 x 0 - 3 x 1 + 3 x 2` and `y 1 = -22 x 0 + 27 x 1 - 22 x 2`. -/
theorem asymmetricWitnessNetwork_eval (x : Fin 3 → ℝ) :
    asymmetricWitnessNetwork.eval x =
      ![3 * x 0 - 3 * x 1 + 3 * x 2, -22 * x 0 + 27 * x 1 - 22 * x 2] := by
  have h0 : asymmetricWitnessNetwork.evalVertex x 0 = x 0 + x 2 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_three, Fin.sum_univ_five]
    simp [asymmetricWitnessNetwork]
  have h1 : asymmetricWitnessNetwork.evalVertex x 1 = x 1 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_three, Fin.sum_univ_five]
    simp [asymmetricWitnessNetwork]
  have h2 : asymmetricWitnessNetwork.evalVertex x 2 = -2 * (x 0 + x 2) + 3 * x 1 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_three, Fin.sum_univ_five, h0, h1]
    simp [asymmetricWitnessNetwork]
  have h3 : asymmetricWitnessNetwork.evalVertex x 3 = 3 * x 0 - 3 * x 1 + 3 * x 2 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_three, Fin.sum_univ_five, h0, h2]
    simp [asymmetricWitnessNetwork]
    ring
  have h4 : asymmetricWitnessNetwork.evalVertex x 4 = -22 * x 0 + 27 * x 1 - 22 * x 2 := by
    rw [evalVertex_eq, inputVec_def, Fin.sum_univ_three, Fin.sum_univ_five, h2, h3]
    simp [asymmetricWitnessNetwork]
    ring
  ext j
  fin_cases j
  · simpa [eval, asymmetricWitnessNetwork] using h3
  · simpa [eval, asymmetricWitnessNetwork] using h4

/-- Explicit transfer matrix `[[3, -3, 3], [-22, 27, -22]]` of `asymmetricWitnessNetwork`. -/
theorem asymmetricWitnessNetwork_transferMatrix :
    asymmetricWitnessNetwork.transferMatrix =
      Matrix.of fun j i ↦
        if j = 0 ∧ i = 0 then (3 : ℝ)
        else if j = 0 ∧ i = 1 then -3
        else if j = 0 ∧ i = 2 then 3
        else if j = 1 ∧ i = 0 then -22
        else if j = 1 ∧ i = 1 then 27
        else -22 := by
  ext j i
  have heval := congr_fun (asymmetricWitnessNetwork.eval_eq_transferMatrix_mulVec (Pi.single i 1)) j
  rw [asymmetricWitnessNetwork_eval] at heval
  have hmul : (asymmetricWitnessNetwork.transferMatrix *ᵥ Pi.single i 1) j =
      asymmetricWitnessNetwork.transferMatrix j i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul] at heval
  rw [← heval]
  fin_cases j <;> fin_cases i <;> simp

/-- Transposed transfer matrix of `asymmetricWitnessNetwork` agrees with the matrix transpose. -/
theorem asymmetricWitnessNetwork_transpose_transferMatrix :
    asymmetricWitnessNetwork.transpose.transferMatrix =
      (Matrix.of fun j i ↦
        if j = 0 ∧ i = 0 then (3 : ℝ)
        else if j = 0 ∧ i = 1 then -3
        else if j = 0 ∧ i = 2 then 3
        else if j = 1 ∧ i = 0 then -22
        else if j = 1 ∧ i = 1 then 27
        else -22)ᵀ := by
  rw [transferMatrix_transpose, asymmetricWitnessNetwork_transferMatrix]

/-- Flipping the sign of interior vertex `2` (`s = ![1, 1, -1, 1, 1]`) changes edge weights
(`0 → 2` flips from `-2` to `2`, `2 → 3` flips from `-1` to `1`) while preserving the input-output
evaluation map of `asymmetricWitnessNetwork`. -/
theorem asymmetricWitnessNetwork_eval_resign :
    (asymmetricWitnessNetwork.resign ![1, 1, -1, 1, 1]).eval =
      asymmetricWitnessNetwork.eval := by
  refine asymmetricWitnessNetwork.eval_resign ?_ ?_ ?_
  · intro v
    fin_cases v <;> norm_num
  · intro i
    fin_cases i <;> rfl
  · intro j
    fin_cases j <;> rfl

end Witnesses

end LinearNetwork

end FastFourier
