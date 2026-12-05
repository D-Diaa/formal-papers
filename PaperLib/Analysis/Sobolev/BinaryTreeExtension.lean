module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Extension Operator for Sobolev Seminorms on Radially Symmetric Binary Trees

This module formalizes the Fefferman--Klartag linear extension operator for homogeneous first-order
Sobolev ($L^{1,p}$) seminorms on radially symmetric weighted full binary trees of finite depth `N`
(*Adv. Nonlinear Stud.* 23(1), 2023, 20220075).

Given a binary branch alphabet `α` (`Fintype.card α = 2`), depth `N : ℕ`, exponent `p`, and
positive radial edge weights `w : Fin N → ℝ` (`0 < w k`), the vertices of the full binary tree are
`Vertex α N := Σ k : Fin (N + 1), (Fin k.1 → α)`, with boundary leaves identified via
`leafEmbedding z := ⟨Fin.last N, z⟩`. Using bottom-up effective electrical resistances `effRes w p`
and step weights `stepWeight w p k`, the recursive top-down linear extension operator
`linearExtensionOp w p : ((Fin N → α) → ℝ) →ₗ[ℝ] (Vertex α N → ℝ)` interpolates any boundary
function `φ` on the leaves and preserves constants. At `p = 2`, it achieves exact optimality
(`seminorm w 2 (linearExtensionOp w 2 φ) ≤ seminorm w 2 Φ` for every competing extension `Φ` of
`φ`, attaining `traceSeminorm w 2 φ`). The module also includes a sharpness counterexample for
unweighted leaf averaging, as well as resistance comparison inequalities and martingale
discrepancy/edge-jump decompositions of `linearExtensionOp w p`.

## Main declarations

* `BinaryTreeSobolev.Vertex`, `BinaryTreeSobolev.depth`, `BinaryTreeSobolev.parentWord`,
  `BinaryTreeSobolev.leafEmbedding`, `BinaryTreeSobolev.appendWord`,
  `BinaryTreeSobolev.restrictWord`, `BinaryTreeSobolev.leafAverage`:
  full binary tree coordinates, word restriction/concatenation, and uniform leaf averages.
* `BinaryTreeSobolev.dualExponent`, `BinaryTreeSobolev.effRes`, `BinaryTreeSobolev.seriesRes`,
  `BinaryTreeSobolev.stepWeight`: bottom-up effective resistances and convex-combination weights.
* `BinaryTreeSobolev.linearExtensionOp`, `BinaryTreeSobolev.linearExtensionOp_leaf`,
  `BinaryTreeSobolev.linearExtensionOp_const`:
  the Fefferman--Klartag `ℝ`-linear extension operator and its boundary interpolation property.
* `BinaryTreeSobolev.energy`, `BinaryTreeSobolev.seminorm`, `BinaryTreeSobolev.traceSeminorm`:
  weighted `L^{1,p}` tree energy, seminorm, and boundary trace seminorm.
* `BinaryTreeSobolev.linearExtensionOp_p_two_energy`,
  `BinaryTreeSobolev.linearExtensionOp_p_two_seminorm`,
  `BinaryTreeSobolev.linearExtensionOp_p_two_traceSeminorm`,
  `BinaryTreeSobolev.seminorm_zero_depth`,
  `BinaryTreeSobolev.unweightedLeafAverageExtension`,
  `BinaryTreeSobolev.unweightedLeafAverage_not_optimal`:
  exact optimality at `p = 2`, depth-zero base case, and sharpness counterexample showing
  unweighted leaf averaging fails to achieve uniform constant `1`.
* `BinaryTreeSobolev.seriesRes_le_rpow_mul`, `BinaryTreeSobolev.seriesRes_ge_rpow_mul`,
  `BinaryTreeSobolev.leafStepDiff`, `BinaryTreeSobolev.linearExtensionOp_discrepancy_eq`,
  `BinaryTreeSobolev.linearExtensionOp_edge_jump_eq`:
  resistance comparison bounds and martingale discrepancy and edge-jump decompositions.
-/

@[expose] public section

namespace BinaryTreeSobolev

universe u

/-! ### 1. Full Binary Tree Coordinates and Uniform Leaf Averages -/

/-- A vertex at depth `k ∈ {0, ..., N}` in the full tree of depth `N` over alphabet `α`,
represented as a dependent pair of depth `k : Fin (N + 1)` and address word `Fin k.1 → α`. -/
abbrev Vertex (α : Type u) (N : ℕ) : Type u :=
  Σ k : Fin (N + 1), (Fin k.1 → α)

/-- The depth `k ∈ {0, ..., N}` of a vertex in `Vertex α N`. -/
def depth {α : Type*} {N : ℕ} (v : Vertex α N) : ℕ :=
  v.1.1

/-- The parent address of a positive-depth word `u : Fin (k + 1) → α`, obtained by dropping the
last letter. -/
def parentWord {α : Type*} {k : ℕ} (u : Fin (k + 1) → α) : Fin k → α :=
  fun i ↦ u i.castSucc

/-- The canonical embedding of boundary leaves `Fin N → α` at depth `N` of `Vertex α N`. -/
def leafEmbedding {α : Type*} {N : ℕ} (z : Fin N → α) : Vertex α N :=
  ⟨Fin.last N, z⟩

/-- Restrict a word `z : Fin N → α` to its prefix of length `m ≤ N`. -/
def restrictWord {α : Type*} {N m : ℕ} (hm : m ≤ N) (z : Fin N → α) : Fin m → α :=
  fun i ↦ z (i.castLE hm)

/-- Concatenate a prefix `u : Fin k → α` (`k ≤ N`) and a suffix `z : Fin (N - k) → α` into a leaf
word `Fin N → α`. -/
def appendWord {α : Type*} {N k : ℕ} (_hk : k ≤ N) (u : Fin k → α)
    (z : Fin (N - k) → α) : Fin N → α :=
  fun i ↦ if hi : i.1 < k then u ⟨i.1, hi⟩ else z ⟨i.1 - k, by omega⟩

@[simp]
theorem depth_mk {α : Type*} {N : ℕ} (k : Fin (N + 1)) (u : Fin k.1 → α) :
    depth (⟨k, u⟩ : Vertex α N) = k.1 :=
  rfl

@[simp]
theorem depth_leafEmbedding {α : Type*} {N : ℕ} (z : Fin N → α) :
    depth (leafEmbedding z) = N :=
  rfl

@[simp]
theorem parentWord_snoc {α : Type*} {k : ℕ} (u : Fin k → α) (a : α) :
    parentWord (Fin.snoc u a) = u := by
  ext i
  simp [parentWord, Fin.snoc_castSucc]

@[simp]
theorem restrictWord_le_rfl {α : Type*} {N : ℕ} (z : Fin N → α) :
    restrictWord le_rfl z = z := by
  ext i
  rfl

@[simp]
theorem parentWord_restrictWord {α : Type*} {N k : ℕ} (hk : k + 1 ≤ N) (z : Fin N → α) :
    parentWord (restrictWord hk z) = restrictWord (Nat.le_of_lt hk) z := by
  ext i
  rfl

@[simp]
theorem restrictWord_appendWord {α : Type*} {N k : ℕ} (hk : k ≤ N) (u : Fin k → α)
    (z : Fin (N - k) → α) :
    restrictWord hk (appendWord hk u z) = u := by
  ext i
  have hi : i.1 < k := i.2
  simp [restrictWord, appendWord, hi]

@[simp]
theorem appendWord_le_rfl {α : Type*} {N : ℕ} (u : Fin N → α) (z : Fin (N - N) → α) :
    appendWord le_rfl u z = u := by
  ext i
  have hi : i.1 < N := i.2
  simp [appendWord, hi]

/-- The uniform average of a boundary function `φ : (Fin N → α) → ℝ` over all `2 ^ (N - k)` leaf
descendants of a depth-`k` prefix `u : Fin k → α` (`k ≤ N`). -/
noncomputable def leafAverage {α : Type*} [Fintype α] {N k : ℕ} (hk : k ≤ N)
    (φ : (Fin N → α) → ℝ) (u : Fin k → α) : ℝ :=
  (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) * ∑ z : Fin (N - k) → α, φ (appendWord hk u z)

@[simp]
theorem leafAverage_le_rfl {α : Type*} [Fintype α] {N : ℕ} (φ : (Fin N → α) → ℝ)
    (z : Fin N → α) :
    leafAverage le_rfl φ z = φ z := by
  have hsub : Subsingleton (Fin (N - N) → α) :=
    ⟨fun f g ↦ funext fun i ↦ absurd i.2 (by omega)⟩
  let z₀ : Fin (N - N) → α := fun i ↦ absurd i.2 (by omega)
  simp [leafAverage, Fintype.sum_subsingleton _ z₀]

private def tailSplitEquiv {α : Type*} {N k : ℕ} (hk : k < N) :
    (Fin (N - k) → α) ≃ α × (Fin (N - (k + 1)) → α) where
  toFun z := (z ⟨0, by omega⟩, fun j ↦ z ⟨j.1 + 1, by omega⟩)
  invFun p := fun i ↦ if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv z := by
    ext i
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]
      congr 1
      ext
      exact hi.symm
    · simp only [hi, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨a, z'⟩
    ext
    · simp
    · simp

private theorem appendWord_tailSplit {α : Type*} {N k : ℕ} (hk : k < N) (u : Fin k → α)
    (z : Fin (N - k) → α) :
    appendWord (Nat.le_of_lt hk) u z =
      appendWord hk (Fin.snoc u (tailSplitEquiv hk z).1) (tailSplitEquiv hk z).2 := by
  ext i
  simp only [appendWord, tailSplitEquiv, Equiv.coe_fn_mk]
  by_cases hi1 : i.1 < k
  · have hi2 : i.1 < k + 1 := by omega
    simp [hi1, hi2, Fin.snoc]
  · by_cases hi2 : i.1 = k
    · simp [hi2, Fin.snoc]
    · have hi3 : ¬ i.1 < k + 1 := by omega
      simp only [hi1, ↓reduceDIte, hi3]
      congr 1
      ext
      dsimp only
      omega

/-- One-step martingale identity: on a binary tree (`Fintype.card α = 2`), the leaf average at
depth `k < N` equals the average of the leaf averages at its two children `Fin.snoc u a`. -/
theorem leafAverage_step {α : Type*} [Fintype α] {N k : ℕ} (hk : k < N)
    (φ : (Fin N → α) → ℝ) (u : Fin k → α) :
    leafAverage (Nat.le_of_lt hk) φ u =
      (1 / 2 : ℝ) * ∑ a : α, leafAverage hk φ (Fin.snoc u a) := by
  have hsum :
      ∑ z : Fin (N - k) → α, φ (appendWord (Nat.le_of_lt hk) u z) =
        ∑ a : α, ∑ z' : Fin (N - (k + 1)) → α, φ (appendWord hk (Fin.snoc u a) z') := by
    calc
      ∑ z : Fin (N - k) → α, φ (appendWord (Nat.le_of_lt hk) u z)
          = ∑ z : Fin (N - k) → α,
              φ (appendWord hk (Fin.snoc u (tailSplitEquiv hk z).1) (tailSplitEquiv hk z).2) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [appendWord_tailSplit hk u z]
      _ = ∑ p : α × (Fin (N - (k + 1)) → α),
            φ (appendWord hk (Fin.snoc u p.1) p.2) := by
          exact Fintype.sum_equiv (tailSplitEquiv hk) _ _ fun _ ↦ rfl
      _ = ∑ a : α, ∑ z' : Fin (N - (k + 1)) → α, φ (appendWord hk (Fin.snoc u a) z') := by
          rw [Fintype.sum_prod_type]
  have hexp :
      (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((N - (k + 1) : ℕ) : ℝ)) := by
    have hsub : ((N - k : ℕ) : ℝ) = 1 + ((N - (k + 1) : ℕ) : ℝ) := by
      have hnat : N - k = 1 + (N - (k + 1)) := by omega
      exact_mod_cast hnat
    rw [hsub, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  simp only [leafAverage, hsum, hexp, Finset.mul_sum, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  ring

/-- Leaf averages preserve constant boundary functions when `Fintype.card α = 2`. -/
theorem leafAverage_const {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N k : ℕ} (hk : k ≤ N) (c : ℝ) (u : Fin k → α) :
    leafAverage hk (fun _ ↦ c) u = c := by
  simp only [leafAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, hα, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast (2 : ℝ) (N - k), ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp

/-! ### 2. Effective Electrical Resistances and Step Weights -/

/-- The dual resistance exponent `q = 1 / (p - 1)` associated with `p > 1`. -/
noncomputable def dualExponent (p : ℝ) : ℝ :=
  1 / (p - 1)

theorem dualExponent_pos {p : ℝ} (hp : 1 < p) : 0 < dualExponent p := by
  unfold dualExponent
  have : 0 < p - 1 := by linarith
  positivity

theorem mul_dualExponent {p : ℝ} (hp : 1 < p) : (p - 1) * dualExponent p = 1 := by
  unfold dualExponent
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp

/-- Auxiliary bottom-up effective resistance at height `m` above the leaves (`m ≤ N`). -/
noncomputable def effResAux {N : ℕ} (w : Fin N → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    if hm : m < N then
      (2 : ℝ) ^ (-dualExponent p) *
        ((w ⟨N - (m + 1), by omega⟩) ^ (-dualExponent p) + effResAux w p m)
    else
      0

/-- Effective electrical resistance `R_k` at depth `k : Fin (N + 1)`, defined bottom-up from
`R_N = 0` via `R_k = 2 ^ (-q) * (w_k ^ (-q) + R_{k+1})` with `q = 1 / (p - 1)`. -/
noncomputable def effRes {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin (N + 1)) : ℝ :=
  effResAux w p (N - k.1)

/-- Series resistance `S_k = w_k ^ (-q) + R_{k+1}` across depth step `k : Fin N`. -/
noncomputable def seriesRes {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin N) : ℝ :=
  (w k) ^ (-dualExponent p) + effRes w p k.succ

/-- Convex-combination step weight `α_k = w_k ^ (-q) / S_k ∈ (0, 1]` at depth `k : Fin N`. -/
noncomputable def stepWeight {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin N) : ℝ :=
  (w k) ^ (-dualExponent p) / seriesRes w p k

@[simp]
theorem effRes_last {N : ℕ} (w : Fin N → ℝ) (p : ℝ) :
    effRes w p (Fin.last N) = 0 := by
  simp [effRes, effResAux]

theorem effRes_castSucc {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin N) :
    effRes w p k.castSucc = (2 : ℝ) ^ (-dualExponent p) * seriesRes w p k := by
  have hm : N - (k.castSucc).1 = (N - (k.succ).1) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hlt : N - (k.succ).1 < N := by
    simp only [Fin.val_succ]
    omega
  have hidx : (⟨N - ((N - (k.succ).1) + 1), by omega⟩ : Fin N) = k := by
    ext
    simp only [Fin.val_succ]
    omega
  simp only [effRes, seriesRes, hm, effResAux, hlt, ↓reduceDIte, hidx]

private theorem effResAux_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (m : ℕ) :
    0 ≤ effResAux w p m := by
  induction m with
  | zero => simp [effResAux]
  | succ m ih =>
    simp only [effResAux]
    split_ifs with hm
    · have h1 : 0 ≤ (2 : ℝ) ^ (-dualExponent p) := Real.rpow_nonneg (by norm_num) _
      have h2 : 0 ≤ (w ⟨N - (m + 1), by omega⟩) ^ (-dualExponent p) :=
        Real.rpow_nonneg (le_of_lt (hw _)) _
      exact mul_nonneg h1 (add_nonneg h2 ih)
    · exact le_rfl

theorem effRes_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin (N + 1)) :
    0 ≤ effRes w p k :=
  effResAux_nonneg hw p (N - k.1)

theorem seriesRes_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin N) :
    0 < seriesRes w p k := by
  have h1 : 0 < (w k) ^ (-dualExponent p) := Real.rpow_pos_of_pos (hw k) _
  have h2 : 0 ≤ effRes w p k.succ := effRes_nonneg hw p k.succ
  unfold seriesRes
  linarith

theorem stepWeight_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin N) :
    0 < stepWeight w p k := by
  have h1 : 0 < (w k) ^ (-dualExponent p) := Real.rpow_pos_of_pos (hw k) _
  have h2 : 0 < seriesRes w p k := seriesRes_pos hw p k
  unfold stepWeight
  positivity

theorem stepWeight_le_one {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin N) :
    stepWeight w p k ≤ 1 := by
  have hS : 0 < seriesRes w p k := seriesRes_pos hw p k
  have hR : 0 ≤ effRes w p k.succ := effRes_nonneg hw p k.succ
  unfold stepWeight seriesRes at *
  rw [div_le_one hS]
  linarith

theorem one_sub_stepWeight {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin N) :
    1 - stepWeight w p k = effRes w p k.succ / seriesRes w p k := by
  have hS : seriesRes w p k ≠ 0 := ne_of_gt (seriesRes_pos hw p k)
  unfold stepWeight
  rw [one_sub_div hS]
  simp [seriesRes]

/-! ### 3. The Fefferman--Klartag Linear Extension Operator -/

/-- Recursive top-down definition of the Fefferman--Klartag linear extension at depth `k ≤ N`. -/
noncomputable def extAtDepth {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (φ : (Fin N → α) → ℝ) : (k : ℕ) → (hk : k ≤ N) → (Fin k → α) → ℝ
  | 0 => fun hk u ↦ leafAverage hk φ u
  | k + 1 => fun hk u ↦
    let kFin : Fin N := ⟨k, hk⟩
    (1 - stepWeight w p kFin) * extAtDepth w p φ k (Nat.le_of_lt hk) (parentWord u) +
      stepWeight w p kFin * leafAverage hk φ u

private theorem leafAverage_add {α : Type*} [Fintype α] {N k : ℕ} (hk : k ≤ N)
    (φ ψ : (Fin N → α) → ℝ) (u : Fin k → α) :
    leafAverage hk (φ + ψ) u = leafAverage hk φ u + leafAverage hk ψ u := by
  simp only [leafAverage, Pi.add_apply, Finset.sum_add_distrib, mul_add]

private theorem leafAverage_smul {α : Type*} [Fintype α] {N k : ℕ} (hk : k ≤ N)
    (c : ℝ) (φ : (Fin N → α) → ℝ) (u : Fin k → α) :
    leafAverage hk (c • φ) u = c * leafAverage hk φ u := by
  simp only [leafAverage, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem extAtDepth_add {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (φ ψ : (Fin N → α) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N) (u : Fin k → α),
      extAtDepth w p (φ + ψ) k hk u = extAtDepth w p φ k hk u + extAtDepth w p ψ k hk u
  | 0 => fun hk u ↦ leafAverage_add hk φ ψ u
  | k + 1 => fun hk u ↦ by
    dsimp only [extAtDepth]
    rw [extAtDepth_add w p φ ψ k (Nat.le_of_lt hk) (parentWord u), leafAverage_add hk φ ψ u]
    ring

private theorem extAtDepth_smul {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (c : ℝ) (φ : (Fin N → α) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N) (u : Fin k → α),
      extAtDepth w p (c • φ) k hk u = c * extAtDepth w p φ k hk u
  | 0 => fun hk u ↦ leafAverage_smul hk c φ u
  | k + 1 => fun hk u ↦ by
    dsimp only [extAtDepth]
    rw [extAtDepth_smul w p c φ k (Nat.le_of_lt hk) (parentWord u), leafAverage_smul hk c φ u]
    ring

/-- The Fefferman--Klartag `ℝ`-linear extension operator mapping boundary functions
`φ : (Fin N → α) → ℝ` to vertex functions `Vertex α N → ℝ` via top-down convex combinations of
parent values and leaf averages weighted by `stepWeight w p k`. -/
noncomputable def linearExtensionOp {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ) :
    ((Fin N → α) → ℝ) →ₗ[ℝ] (Vertex α N → ℝ) where
  toFun φ v := extAtDepth w p φ v.1.1 (Nat.le_of_lt_succ v.1.2) v.2
  map_add' φ ψ := by
    ext v
    exact extAtDepth_add w p φ ψ v.1.1 (Nat.le_of_lt_succ v.1.2) v.2
  map_smul' c φ := by
    ext v
    exact extAtDepth_smul w p c φ v.1.1 (Nat.le_of_lt_succ v.1.2) v.2

theorem linearExtensionOp_root {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (φ : (Fin N → α) → ℝ) (u : Fin (0 : Fin (N + 1)).1 → α) :
    linearExtensionOp w p φ ⟨0, u⟩ = leafAverage (Nat.zero_le N) φ u :=
  rfl

theorem linearExtensionOp_succ {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (φ : (Fin N → α) → ℝ) (k : Fin N) (u : Fin (k.1 + 1) → α) :
    linearExtensionOp w p φ ⟨k.succ, u⟩ =
      (1 - stepWeight w p k) * linearExtensionOp w p φ ⟨k.castSucc, parentWord u⟩ +
        stepWeight w p k * leafAverage k.2 φ u :=
  rfl

/-- Boundary interpolation: for positive weights `w`, `linearExtensionOp w p φ` agrees with `φ`
on every leaf `leafEmbedding z`. -/
theorem linearExtensionOp_leaf {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (φ : (Fin N → α) → ℝ) (z : Fin N → α) :
    linearExtensionOp w p φ (leafEmbedding z) = φ z := by
  cases N with
  | zero =>
    have h0 : leafEmbedding z = (⟨0, z⟩ : Vertex α 0) := rfl
    rw [h0, linearExtensionOp_root, leafAverage_le_rfl]
  | succ m =>
    let kLast : Fin (m + 1) := Fin.last m
    have hsucc : kLast.succ = Fin.last (m + 1) := Fin.succ_last m
    have hR : effRes w p kLast.succ = 0 := by rw [hsucc, effRes_last]
    have hS : seriesRes w p kLast ≠ 0 := ne_of_gt (seriesRes_pos hw p kLast)
    have hα : stepWeight w p kLast = 1 := by
      unfold stepWeight
      have hSer : seriesRes w p kLast = (w kLast) ^ (-dualExponent p) := by
        simp [seriesRes, hR]
      rw [hSer] at hS ⊢
      exact div_self hS
    have hleaf : leafEmbedding z = (⟨kLast.succ, z⟩ : Vertex α (m + 1)) := by
      simp [leafEmbedding, hsucc]
    rw [hleaf, linearExtensionOp_succ, hα, leafAverage_le_rfl]
    ring

/-- `linearExtensionOp` preserves constant functions on binary trees (`Fintype.card α = 2`). -/
theorem linearExtensionOp_const {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (c : ℝ) (v : Vertex α N) :
    linearExtensionOp w p (fun _ ↦ c) v = c := by
  rcases v with ⟨⟨k, hk⟩, u⟩
  induction k with
  | zero =>
    change extAtDepth w p (fun _ ↦ c) 0 (Nat.le_of_lt_succ hk) u = c
    exact leafAverage_const hα (Nat.le_of_lt_succ hk) c u
  | succ k ih =>
    let kFin : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hstep :
        linearExtensionOp w p (fun _ ↦ c) ⟨⟨k + 1, hk⟩, u⟩ =
          (1 - stepWeight w p kFin) *
            linearExtensionOp w p (fun _ ↦ c) ⟨⟨k, Nat.lt_of_succ_lt hk⟩, parentWord u⟩ +
          stepWeight w p kFin * leafAverage kFin.2 (fun _ ↦ c) u :=
      rfl
    rw [hstep, ih (Nat.lt_of_succ_lt hk) (parentWord u), leafAverage_const hα]
    ring

/-! ### 4. Weighted $L^{1,p}$ Tree Energy, Seminorm, and Trace Seminorm -/

/-- Weighted `p`-Dirichlet energy of `Φ : Vertex α N → ℝ` across all radial edge layers
`k : Fin N`. -/
noncomputable def energy {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) : ℝ :=
  ∑ k : Fin N, w k * ∑ u : Fin (k.1 + 1) → α,
    |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p

/-- Homogeneous first-order Sobolev (`L^{1,p}`) seminorm `[Φ]_{L^{1,p}(T_N, w)} = energy^{1/p}`. -/
noncomputable def seminorm {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) : ℝ :=
  (energy w p Φ) ^ (1 / p)

/-- Infimum `L^{1,p}` trace seminorm of a boundary function `φ : (Fin N → α) → ℝ` over all
extensions `Φ : Vertex α N → ℝ` agreeing with `φ` on `leafEmbedding`. -/
noncomputable def traceSeminorm {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (φ : (Fin N → α) → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ Φ : Vertex α N → ℝ, (∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) ∧
    r = seminorm w p Φ }

theorem energy_nonneg {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (Φ : Vertex α N → ℝ) :
    0 ≤ energy w p Φ := by
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_of_lt (hw k)) ?_
  refine Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem seminorm_nonneg {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (Φ : Vertex α N → ℝ) :
    0 ≤ seminorm w p Φ :=
  Real.rpow_nonneg (energy_nonneg hw p Φ) _

theorem seminorm_rpow_p {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) {p : ℝ} (hp : 0 < p) (Φ : Vertex α N → ℝ) :
    (seminorm w p Φ) ^ p = energy w p Φ := by
  unfold seminorm
  rw [← Real.rpow_mul (energy_nonneg hw p Φ), one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]

theorem seminorm_zero_depth {α : Type*} [Fintype α] (w : Fin 0 → ℝ) {p : ℝ} (hp : 0 < p)
    (Φ : Vertex α 0 → ℝ) :
    seminorm w p Φ = 0 := by
  unfold seminorm energy
  simp [Real.zero_rpow (inv_ne_zero (ne_of_gt hp))]

theorem seminorm_const {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) {p : ℝ} (hp : 0 < p)
    (c : ℝ) :
    seminorm (α := α) w p (fun _ ↦ c) = 0 := by
  have he : energy (α := α) w p (fun _ ↦ c) = 0 := by
    unfold energy
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner :
        ∑ _u : Fin (k.1 + 1) → α, |(c : ℝ) - c| ^ p = 0 := by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      simp [Real.zero_rpow (ne_of_gt hp)]
    rw [hinner, mul_zero]
  unfold seminorm
  rw [he]
  simp [Real.zero_rpow (inv_ne_zero (ne_of_gt hp))]

theorem seminorm_smul {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) {p : ℝ} (hp : 0 < p) (c : ℝ) (Φ : Vertex α N → ℝ) :
    seminorm w p (c • Φ) = |c| * seminorm w p Φ := by
  have he : energy w p (c • Φ) = |c| ^ p * energy w p Φ := by
    simp only [energy, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  unfold seminorm
  rw [he, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) (energy_nonneg hw p Φ),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel (ne_of_gt hp), Real.rpow_one]

theorem traceSeminorm_le_seminorm {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) {φ : (Fin N → α) → ℝ} {Φ : Vertex α N → ℝ}
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) :
    traceSeminorm w p φ ≤ seminorm w p Φ := by
  refine csInf_le ⟨0, ?_⟩ ⟨Φ, hΦ, rfl⟩
  rintro r ⟨Ψ, _, rfl⟩
  exact seminorm_nonneg hw p Ψ

theorem traceSeminorm_le_linearExtensionOp {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (φ : (Fin N → α) → ℝ) :
    traceSeminorm w p φ ≤ seminorm w p (linearExtensionOp w p φ) :=
  traceSeminorm_le_seminorm hw p (linearExtensionOp_leaf hw p φ)

/-! ### 5. Exact Optimality at `p = 2` and Sharpness Counterexample -/

private theorem two_point_sq_identity (y m₀ m₁ : ℝ) :
    |m₀ - y| ^ (2 : ℝ) + |m₁ - y| ^ (2 : ℝ) =
      2 * |(m₀ + m₁) / 2 - y| ^ (2 : ℝ) + (1 / 2 : ℝ) * |m₀ - m₁| ^ (2 : ℝ) := by
  simp only [Real.rpow_two, sq_abs]
  ring

private theorem series_resistor_two_opt {a b y m : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    let s := a + b
    let z := (b / s) * y + (a / s) * m
    a⁻¹ * |z - y| ^ (2 : ℝ) + b⁻¹ * |m - z| ^ (2 : ℝ) = s⁻¹ * |m - y| ^ (2 : ℝ) := by
  intro s z
  have hs : s ≠ 0 := by linarith
  have ha0 : a ≠ 0 := ne_of_gt ha
  simp only [Real.rpow_two, sq_abs, z, s]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp only [add_zero, zero_div, zero_mul, div_self ha0, one_mul, inv_zero]
    ring
  · have hb0 : b ≠ 0 := ne_of_gt hbpos
    field_simp
    ring

private theorem series_resistor_two_lower {a b y z m : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hb0 : b = 0 → z = m) :
    (a + b)⁻¹ * |m - y| ^ (2 : ℝ) ≤ a⁻¹ * |z - y| ^ (2 : ℝ) + b⁻¹ * |m - z| ^ (2 : ℝ) := by
  simp only [Real.rpow_two, sq_abs]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp [hb0 rfl]
  · have ha0 : a ≠ 0 := ne_of_gt ha
    have hbne : b ≠ 0 := ne_of_gt hbpos
    have hs : 0 < a + b := by linarith
    have hs0 : a + b ≠ 0 := ne_of_gt hs
    have hdiff :
        a⁻¹ * (z - y) ^ 2 + b⁻¹ * (m - z) ^ 2 - (a + b)⁻¹ * (m - y) ^ 2 =
          (b * (z - y) - a * (m - z)) ^ 2 / (a * b * (a + b)) := by
      field_simp
      ring
    have hnonneg : 0 ≤ (b * (z - y) - a * (m - z)) ^ 2 / (a * b * (a + b)) := by
      positivity
    linarith

private noncomputable def subtreeEnergy {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) : (m : ℕ) → (hm : m ≤ N) → (Fin (N - m) → α) → ℝ
  | 0 => fun _ _ ↦ 0
  | m + 1 => fun hm u ↦
    let kFin : Fin N := ⟨N - (m + 1), by omega⟩
    have hk : kFin.1 = N - (m + 1) := rfl
    ∑ a : α,
      (w kFin * |Φ ⟨kFin.castSucc, hk ▸ u⟩ - Φ ⟨kFin.succ, Fin.snoc (hk ▸ u) a⟩| ^ p +
        subtreeEnergy w p Φ m (Nat.le_of_lt hm)
          (by
            have hidx : N - m = (N - (m + 1)) + 1 := by omega
            exact hidx ▸ Fin.snoc (hk ▸ u) a))

private noncomputable def subtreeHaarTwo {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ)
    (φ : (Fin N → α) → ℝ) : (m : ℕ) → (hm : m ≤ N) → (Fin (N - m) → α) → ℝ
  | 0 => fun _ _ ↦ 0
  | m + 1 => fun hm u ↦
    let kFin : Fin N := ⟨N - (m + 1), by omega⟩
    have hk : kFin.1 = N - (m + 1) := rfl
    (seriesRes w 2 kFin)⁻¹ *
      (∑ a : α, |leafAverage kFin.2 φ (Fin.snoc (hk ▸ u) a) -
        leafAverage (Nat.le_of_lt kFin.2) φ (hk ▸ u)| ^ (2 : ℝ)) +
      ∑ a : α, subtreeHaarTwo w φ m (Nat.le_of_lt hm)
        (by
          have hidx : N - m = (N - (m + 1)) + 1 := by omega
          exact hidx ▸ Fin.snoc (hk ▸ u) a)

private theorem sum_card_two_apply {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    (f : α → ℝ) :
    let e := Fintype.equivFinOfCardEq hα
    ∑ a : α, f a = f (e.symm 0) + f (e.symm 1) := by
  intro e
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_two]

private theorem leafAverage_congr_word {α : Type*} [Fintype α] {N k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N) (φ : (Fin N → α) → ℝ)
    (u₁ : Fin k₁ → α) (u₂ : Fin k₂ → α) (h : k₁ = k₂)
    (hu : ∀ i : Fin k₁, u₁ i = u₂ (i.cast h)) :
    leafAverage hk₁ φ u₁ = leafAverage hk₂ φ u₂ := by
  subst h
  have hu' : u₁ = u₂ := funext hu
  subst hu'
  rfl

private theorem subtreeEnergy_p_two_eq_and_le {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ)
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) :
    ∀ (m : ℕ) (hm : m ≤ N) (u : Fin (N - m) → α),
      let k : Fin (N + 1) := ⟨N - m, by omega⟩
      subtreeEnergy w 2 (linearExtensionOp w 2 φ) m hm u -
        (effRes w 2 k)⁻¹ *
          |leafAverage (Nat.le_of_lt_succ k.2) φ u - linearExtensionOp w 2 φ ⟨k, u⟩| ^ (2 : ℝ) =
        subtreeHaarTwo w φ m hm u ∧
      subtreeHaarTwo w φ m hm u ≤
        subtreeEnergy w 2 Φ m hm u -
          (effRes w 2 k)⁻¹ *
            |leafAverage (Nat.le_of_lt_succ k.2) φ u - Φ ⟨k, u⟩| ^ (2 : ℝ)
  | 0 => fun hm u ↦ by
    have hk : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := by
      ext
      simp
    have hR : effRes w 2 ⟨N - 0, by omega⟩ = 0 := by rw [hk, effRes_last]
    simp only [subtreeEnergy, subtreeHaarTwo, hR, inv_zero, zero_mul, sub_zero, le_rfl,
      and_self]
  | m + 1 => fun hm u ↦ by
    let kFin : Fin N := ⟨N - (m + 1), by omega⟩
    have hidx : N - m = (N - (m + 1)) + 1 := by omega
    let e := Fintype.equivFinOfCardEq hα
    let a₀ := e.symm 0
    let a₁ := e.symm 1
    have ih₀ := subtreeEnergy_p_two_eq_and_le hα hw φ Φ hΦ m (Nat.le_of_lt hm)
      (hidx ▸ (Fin.snoc u a₀ : Fin (kFin.1 + 1) → α))
    have ih₁ := subtreeEnergy_p_two_eq_and_le hα hw φ Φ hΦ m (Nat.le_of_lt hm)
      (hidx ▸ (Fin.snoc u a₁ : Fin (kFin.1 + 1) → α))
    generalize hH_def : linearExtensionOp w 2 φ = H at ih₀ ih₁ ⊢
    have hsucc_eq : (⟨N - m, by omega⟩ : Fin (N + 1)) = kFin.succ := by
      ext
      simp [kFin]
      omega
    have hq2 : dualExponent 2 = 1 := by norm_num [dualExponent]
    have hwk_inv : (w kFin) = ((w kFin) ^ (-dualExponent 2))⁻¹ := by
      rw [hq2, Real.rpow_neg_one, inv_inv]
    have ha_pos : 0 < (w kFin) ^ (-dualExponent 2) := Real.rpow_pos_of_pos (hw kFin) _
    have hb_nonneg : 0 ≤ effRes w 2 kFin.succ := effRes_nonneg hw 2 kFin.succ
    have hS_def : seriesRes w 2 kFin = (w kFin) ^ (-dualExponent 2) + effRes w 2 kFin.succ := rfl
    have hR_cast : (effRes w 2 kFin.castSucc)⁻¹ = 2 * (seriesRes w 2 kFin)⁻¹ := by
      rw [effRes_castSucc, hq2]
      norm_num [mul_inv, inv_inv, mul_comm]
    have havg :
        leafAverage (Nat.le_of_lt kFin.2) φ u =
          (leafAverage kFin.2 φ (Fin.snoc u a₀) +
            leafAverage kFin.2 φ (Fin.snoc u a₁)) / 2 := by
      rw [leafAverage_step kFin.2 φ u, sum_card_two_apply hα]
      ring
    have havg_diff :
        ∑ a : α, |leafAverage kFin.2 φ (Fin.snoc u a) -
          leafAverage (Nat.le_of_lt kFin.2) φ u| ^ (2 : ℝ) =
          (1 / 2 : ℝ) *
            |leafAverage kFin.2 φ (Fin.snoc u a₀) -
              leafAverage kFin.2 φ (Fin.snoc u a₁)| ^ (2 : ℝ) := by
      rw [sum_card_two_apply hα, havg]
      simp only [Real.rpow_two, sq_abs]
      ring
    have hrec : ∀ {n m : ℕ} (h : n = m) (u : Fin n → α) (i : Fin m),
        (h ▸ u) i = u (i.cast h.symm) := by
      rintro n _ rfl u i
      rfl
    have hcast_u :
        (⟨kFin.castSucc, u⟩ : Vertex α N) = ⟨⟨N - (m + 1), by omega⟩, u⟩ := rfl
    have hsucc_u : ∀ a : α,
        (⟨kFin.succ, Fin.snoc u a⟩ : Vertex α N) =
          ⟨⟨N - m, by omega⟩,
            (hidx ▸ (Fin.snoc u a : Fin (kFin.1 + 1) → α) : Fin (N - m) → α)⟩ := by
      intro a
      have hlen : kFin.succ.1 = N - m := by
        change kFin.1 + 1 = N - m
        dsimp only [kFin]
        omega
      ext
      · exact hlen
      · refine (Fin.heq_fun_iff hlen).mpr fun i ↦ ?_
        dsimp only
        rw [hrec]
        rfl
    have havg_succ : ∀ a : α,
        leafAverage (Nat.le_of_lt_succ (⟨N - m, by omega⟩ : Fin (N + 1)).2) φ
          (hidx ▸ (Fin.snoc u a : Fin (kFin.1 + 1) → α)) =
        leafAverage kFin.2 φ (Fin.snoc u a) := fun a ↦
      leafAverage_congr_word _ _ φ _ _ (by omega) fun i ↦ by
        rw [hrec]
    constructor
    · have hH_child : ∀ a : α,
          w kFin * |H ⟨kFin.castSucc, u⟩ - H ⟨kFin.succ, Fin.snoc u a⟩| ^ (2 : ℝ) +
            (effRes w 2 kFin.succ)⁻¹ *
              |leafAverage kFin.2 φ (Fin.snoc u a) -
                H ⟨kFin.succ, Fin.snoc u a⟩| ^ (2 : ℝ) =
          (seriesRes w 2 kFin)⁻¹ *
            |leafAverage kFin.2 φ (Fin.snoc u a) -
              H ⟨kFin.castSucc, u⟩| ^ (2 : ℝ) := by
        intro a
        have hstep :
            H ⟨kFin.succ, Fin.snoc u a⟩ =
              (effRes w 2 kFin.succ / seriesRes w 2 kFin) * H ⟨kFin.castSucc, u⟩ +
                ((w kFin) ^ (-dualExponent 2) / seriesRes w 2 kFin) *
                  leafAverage kFin.2 φ (Fin.snoc u a) := by
          rw [← hH_def, linearExtensionOp_succ, parentWord_snoc, one_sub_stepWeight hw 2 kFin,
            hH_def]
          rfl
        rw [hstep, hS_def, abs_sub_comm (H ⟨kFin.castSucc, u⟩)]
        conv_lhs => arg 1; arg 1; rw [hwk_inv]
        exact series_resistor_two_opt ha_pos hb_nonneg
      have hH_sum :
          subtreeEnergy w 2 H (m + 1) hm u =
            (seriesRes w 2 kFin)⁻¹ *
              (|leafAverage kFin.2 φ (Fin.snoc u a₀) - H ⟨kFin.castSucc, u⟩| ^ (2 : ℝ) +
               |leafAverage kFin.2 φ (Fin.snoc u a₁) - H ⟨kFin.castSucc, u⟩| ^ (2 : ℝ)) +
            (subtreeHaarTwo w φ m (Nat.le_of_lt hm)
               (hidx ▸ (Fin.snoc u a₀ : Fin (kFin.1 + 1) → α)) +
             subtreeHaarTwo w φ m (Nat.le_of_lt hm)
               (hidx ▸ (Fin.snoc u a₁ : Fin (kFin.1 + 1) → α))) := by
        dsimp only [subtreeEnergy]
        rw [sum_card_two_apply hα]
        have h0 := ih₀.1
        have h1 := ih₁.1
        have hR_succ : (effRes w 2 ⟨N - m, by omega⟩)⁻¹ = (effRes w 2 kFin.succ)⁻¹ := by
          rw [hsucc_eq]
        rw [hR_succ, havg_succ a₀, ← hsucc_u a₀] at h0
        rw [hR_succ, havg_succ a₁, ← hsucc_u a₁] at h1
        have hc0 := hH_child a₀
        have hc1 := hH_child a₁
        dsimp only [kFin] at hc0 hc1
        linarith
      have hR_root : (effRes w 2 ⟨N - (m + 1), by omega⟩)⁻¹ = 2 * (seriesRes w 2 kFin)⁻¹ :=
        hR_cast
      have havg_root :
          leafAverage (Nat.le_of_lt_succ (⟨N - (m + 1), by omega⟩ : Fin (N + 1)).2) φ u =
            leafAverage (Nat.le_of_lt kFin.2) φ u := rfl
      dsimp only [subtreeHaarTwo]
      rw [havg_diff, sum_card_two_apply hα, hH_sum, hR_root, ← hcast_u, havg_root, havg,
        two_point_sq_identity (H ⟨kFin.castSucc, u⟩)
          (leafAverage kFin.2 φ (Fin.snoc u a₀))
          (leafAverage kFin.2 φ (Fin.snoc u a₁))]
      dsimp only [kFin, a₀, a₁, e]
      ring
    · have hΦ_child : ∀ a : α,
          (seriesRes w 2 kFin)⁻¹ *
            |leafAverage kFin.2 φ (Fin.snoc u a) -
              Φ ⟨kFin.castSucc, u⟩| ^ (2 : ℝ) ≤
          w kFin * |Φ ⟨kFin.castSucc, u⟩ - Φ ⟨kFin.succ, Fin.snoc u a⟩| ^ (2 : ℝ) +
            (effRes w 2 kFin.succ)⁻¹ *
              |leafAverage kFin.2 φ (Fin.snoc u a) -
                Φ ⟨kFin.succ, Fin.snoc u a⟩| ^ (2 : ℝ) := by
        intro a
        rw [hwk_inv, hS_def, abs_sub_comm (Φ ⟨kFin.castSucc, u⟩)]
        refine @series_resistor_two_lower _ _ (Φ ⟨kFin.castSucc, u⟩)
          (Φ ⟨kFin.succ, Fin.snoc u a⟩) _ ha_pos hb_nonneg fun hb0 ↦ ?_
        have hlast : kFin.succ = Fin.last N := by
          by_contra hne
          have hlt : kFin.1 + 1 < N := by
            have hle : kFin.1 + 1 ≤ N := kFin.2
            have hne' : kFin.1 + 1 ≠ N := fun h ↦ hne (Fin.ext h)
            omega
          let kNext : Fin N := ⟨kFin.1 + 1, hlt⟩
          have hkNext : kFin.succ = kNext.castSucc := rfl
          rw [hkNext, effRes_castSucc] at hb0
          have hpos : 0 < (2 : ℝ) ^ (-dualExponent 2) * seriesRes w 2 kNext :=
            mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (seriesRes_pos hw 2 kNext)
          linarith
        have hkN : kFin.1 + 1 = N := congrArg Fin.val hlast
        have hleaf_eq :
            (⟨kFin.succ, Fin.snoc u a⟩ : Vertex α N) =
              leafEmbedding (hkN ▸ (Fin.snoc u a : Fin (kFin.1 + 1) → α)) := by
          ext
          · exact hkN
          · refine (Fin.heq_fun_iff hkN).mpr fun i ↦ ?_
            dsimp only [leafEmbedding]
            rw [hrec]
            rfl
        have havg_leaf :
            leafAverage kFin.2 φ (Fin.snoc u a) =
              φ (hkN ▸ (Fin.snoc u a : Fin (kFin.1 + 1) → α)) :=
          (leafAverage_congr_word kFin.2 le_rfl φ _ _ hkN fun i ↦ by
            rw [hrec]
            exact congrArg _ (Fin.ext rfl)).trans (leafAverage_le_rfl φ _)
        rw [hleaf_eq, hΦ, havg_leaf]
      have hΦ_sum :
          (seriesRes w 2 kFin)⁻¹ *
            (|leafAverage kFin.2 φ (Fin.snoc u a₀) - Φ ⟨kFin.castSucc, u⟩| ^ (2 : ℝ) +
             |leafAverage kFin.2 φ (Fin.snoc u a₁) - Φ ⟨kFin.castSucc, u⟩| ^ (2 : ℝ)) +
          (subtreeHaarTwo w φ m (Nat.le_of_lt hm) (hidx ▸ (Fin.snoc u a₀ : Fin (kFin.1 + 1) → α)) +
           subtreeHaarTwo w φ m (Nat.le_of_lt hm) (hidx ▸ (Fin.snoc u a₁ : Fin (kFin.1 + 1) → α))) ≤
            subtreeEnergy w 2 Φ (m + 1) hm u := by
        dsimp only [subtreeEnergy]
        rw [sum_card_two_apply hα]
        have h0 := ih₀.2
        have h1 := ih₁.2
        have hR_succ : (effRes w 2 ⟨N - m, by omega⟩)⁻¹ = (effRes w 2 kFin.succ)⁻¹ := by
          rw [hsucc_eq]
        rw [hR_succ, havg_succ a₀, ← hsucc_u a₀] at h0
        rw [hR_succ, havg_succ a₁, ← hsucc_u a₁] at h1
        have hc0 := hΦ_child a₀
        have hc1 := hΦ_child a₁
        generalize subtreeEnergy w 2 Φ m (Nat.le_of_lt hm)
          (hidx ▸ (Fin.snoc u a₀ : Fin (kFin.1 + 1) → α)) = E₀ at h0 ⊢
        generalize subtreeEnergy w 2 Φ m (Nat.le_of_lt hm)
          (hidx ▸ (Fin.snoc u a₁ : Fin (kFin.1 + 1) → α)) = E₁ at h1 ⊢
        dsimp only [kFin, a₀, a₁, e] at h0 h1 hc0 hc1
        linarith
      have hR_root : (effRes w 2 ⟨N - (m + 1), by omega⟩)⁻¹ = 2 * (seriesRes w 2 kFin)⁻¹ :=
        hR_cast
      have havg_root :
          leafAverage (Nat.le_of_lt_succ (⟨N - (m + 1), by omega⟩ : Fin (N + 1)).2) φ u =
            leafAverage (Nat.le_of_lt kFin.2) φ u := rfl
      dsimp only [subtreeHaarTwo]
      rw [havg_diff, sum_card_two_apply hα, hR_root, ← hcast_u, havg_root, havg,
        two_point_sq_identity (Φ ⟨kFin.castSucc, u⟩)
          (leafAverage kFin.2 φ (Fin.snoc u a₀))
          (leafAverage kFin.2 φ (Fin.snoc u a₁))] at *
      generalize subtreeHaarTwo w φ m (Nat.le_of_lt hm)
        (hidx ▸ (Fin.snoc u a₀ : Fin (kFin.1 + 1) → α)) = H₀ at hΦ_sum ⊢
      generalize subtreeHaarTwo w φ m (Nat.le_of_lt hm)
        (hidx ▸ (Fin.snoc u a₁ : Fin (kFin.1 + 1) → α)) = H₁ at hΦ_sum ⊢
      dsimp only [kFin, a₀, a₁, e] at hΦ_sum ⊢
      ring_nf at hΦ_sum ⊢
      linarith

private theorem subtreeEnergy_full {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      ∑ u : Fin (N - m) → α, subtreeEnergy w p Φ m hm u =
        ∑ j ∈ Finset.Ico (N - m) N,
          if hj : j < N then
            w ⟨j, hj⟩ * ∑ v : Fin (j + 1) → α,
              |Φ ⟨(⟨j, hj⟩ : Fin N).castSucc, parentWord v⟩ -
                Φ ⟨(⟨j, hj⟩ : Fin N).succ, v⟩| ^ p
          else 0
  | 0 => fun hm ↦ by simp [subtreeEnergy]
  | m + 1 => fun hm ↦ by
    have hidx : N - m = (N - (m + 1)) + 1 := by omega
    have hsplit :
        ∑ u : Fin (N - (m + 1)) → α, ∑ a : α,
          subtreeEnergy w p Φ m (Nat.le_of_lt hm) (hidx ▸ Fin.snoc u a) =
        ∑ v : Fin (N - m) → α, subtreeEnergy w p Φ m (Nat.le_of_lt hm) v := by
      let eSnoc : (Fin (N - (m + 1)) → α) × α ≃ (Fin (N - m) → α) :=
        { toFun := fun q i ↦
            let w_snoc : Fin ((N - (m + 1)) + 1) → α := Fin.snoc q.1 q.2
            w_snoc (i.cast hidx)
          invFun := fun v ↦
            (parentWord (fun j ↦ v (j.cast hidx.symm)),
              v ((Fin.last (N - (m + 1))).cast hidx.symm))
          left_inv := fun ⟨u, a⟩ ↦ by
            ext
            · simp [parentWord]
            · simp
          right_inv := fun v ↦ by
            ext i
            dsimp only
            by_cases hi : i.1 = N - (m + 1)
            · have hlast : i.cast hidx = Fin.last (N - (m + 1)) := by ext; simp [hi]
              have hlast' : (Fin.last (N - (m + 1))).cast hidx.symm = i := by ext; simp [hi]
              rw [hlast, Fin.snoc_last, hlast']
            · have hlt : i.1 < N - (m + 1) := by omega
              let j : Fin (N - (m + 1)) := ⟨i.1, hlt⟩
              have hj : i.cast hidx = j.castSucc := by ext; rfl
              have hj' : j.castSucc.cast hidx.symm = i := by ext; rfl
              rw [hj, Fin.snoc_castSucc]
              exact congrArg v hj' }
      have hcongr :
          ∀ (u : Fin (N - (m + 1)) → α) (a : α),
            (hidx ▸ Fin.snoc u a) = eSnoc (u, a) := by
        intro u a
        have hrec : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₁ → α) (i : Fin n₂),
            (h ▸ w) i = w (i.cast h.symm) := by
          rintro n₁ _ rfl w i
          rfl
        funext i
        dsimp only [eSnoc, Equiv.coe_fn_mk]
        rw [hrec]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eSnoc _ _ fun ⟨u, a⟩ ↦ ?_
      rw [hcongr]
    have hlayer :
        ∑ u : Fin (N - (m + 1)) → α, ∑ a : α,
          w ⟨N - (m + 1), by omega⟩ *
            |Φ ⟨(⟨N - (m + 1), by omega⟩ : Fin N).castSucc, u⟩ -
              Φ ⟨(⟨N - (m + 1), by omega⟩ : Fin N).succ, Fin.snoc u a⟩| ^ p =
        w ⟨N - (m + 1), by omega⟩ * ∑ v : Fin ((N - (m + 1)) + 1) → α,
          |Φ ⟨(⟨N - (m + 1), by omega⟩ : Fin N).castSucc, parentWord v⟩ -
            Φ ⟨(⟨N - (m + 1), by omega⟩ : Fin N).succ, v⟩| ^ p := by
      let eLayer : (Fin (N - (m + 1)) → α) × α ≃ (Fin ((N - (m + 1)) + 1) → α) :=
        { toFun := fun q ↦ Fin.snoc q.1 q.2
          invFun := fun v ↦ (parentWord v, v (Fin.last (N - (m + 1))))
          left_inv := fun ⟨u, a⟩ ↦ by
            ext
            · simp [parentWord]
            · simp
          right_inv := fun v ↦ by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j
              simp [parentWord] }
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
      refine Fintype.sum_equiv eLayer _ _ fun ⟨u, a⟩ ↦ ?_
      simp [eLayer, parentWord_snoc]
    have hunfold :
        ∑ u : Fin (N - (m + 1)) → α, subtreeEnergy w p Φ (m + 1) hm u =
          (∑ u : Fin (N - (m + 1)) → α, ∑ a : α,
            w ⟨N - (m + 1), by omega⟩ *
              |Φ ⟨(⟨N - (m + 1), by omega⟩ : Fin N).castSucc, u⟩ -
                Φ ⟨(⟨N - (m + 1), by omega⟩ : Fin N).succ, Fin.snoc u a⟩| ^ p) +
          ∑ u : Fin (N - (m + 1)) → α, ∑ a : α,
            subtreeEnergy w p Φ m (Nat.le_of_lt hm) (hidx ▸ Fin.snoc u a) := by
      simp only [subtreeEnergy, Finset.sum_add_distrib]
    rw [hunfold, hlayer, hsplit, subtreeEnergy_full w p Φ m (Nat.le_of_lt hm)]
    have hIco : Finset.Ico (N - (m + 1)) N = insert (N - (m + 1)) (Finset.Ico (N - m) N) := by
      have h1 : N - (m + 1) < N := by omega
      have h2 : N - (m + 1) + 1 = N - m := by omega
      rw [← Finset.insert_Ico_add_one_left_eq_Ico h1, h2]
    rw [hIco, Finset.sum_insert (by simp; omega)]
    split_ifs with hlt
    · rfl
    · omega

private theorem subtreeEnergy_N_eq_energy {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ)
    (p : ℝ) (Φ : Vertex α N → ℝ) :
    subtreeEnergy w p Φ N le_rfl (fun i ↦ absurd i.2 (by omega)) = energy w p Φ := by
  have hsub : Subsingleton (Fin (N - N) → α) :=
    ⟨fun f g ↦ funext fun i ↦ absurd i.2 (by omega)⟩
  let u₀ : Fin (N - N) → α := fun i ↦ absurd i.2 (by omega)
  have hsum : ∑ u : Fin (N - N) → α, subtreeEnergy w p Φ N le_rfl u =
      subtreeEnergy w p Φ N le_rfl u₀ :=
    Fintype.sum_subsingleton _ u₀
  rw [← hsum, subtreeEnergy_full w p Φ N le_rfl, Nat.sub_self, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range]
  unfold energy
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · rfl
  · exact absurd k.2 hlt

/-- Exact optimality at `p = 2`: `linearExtensionOp w 2 φ` minimizes the weighted `L^{1,2}`
Dirichlet energy among all vertex functions agreeing with `φ` on the leaves (constant `C = 1`). -/
theorem linearExtensionOp_p_two_energy {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ)
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) :
    energy w 2 (linearExtensionOp w 2 φ) ≤ energy w 2 Φ := by
  let u₀ : Fin (N - N) → α := fun i ↦ absurd i.2 (by omega)
  have hmain := subtreeEnergy_p_two_eq_and_le hα hw φ Φ hΦ N le_rfl u₀
  dsimp only at hmain
  have hroot : linearExtensionOp w 2 φ ⟨⟨N - N, by omega⟩, u₀⟩ =
      leafAverage (Nat.le_of_lt_succ (⟨N - N, by omega⟩ : Fin (N + 1)).2) φ u₀ := by
    have h0 : (⟨⟨N - N, by omega⟩, u₀⟩ : Vertex α N) = ⟨0, Fin.elim0⟩ := by
      ext
      · simp
      · refine (Fin.heq_fun_iff (Nat.sub_self N)).mpr fun i ↦ absurd i.2 (by omega)
    rw [h0]
    refine (linearExtensionOp_root w 2 φ Fin.elim0).trans ?_
    exact leafAverage_congr_word _ _ φ _ _ (by simp) fun i ↦ absurd i.2 (by simp)
  have hnonneg :
      0 ≤ (effRes w 2 ⟨N - N, by omega⟩)⁻¹ *
        |leafAverage (Nat.le_of_lt_succ (⟨N - N, by omega⟩ : Fin (N + 1)).2) φ u₀ -
          Φ ⟨⟨N - N, by omega⟩, u₀⟩| ^ (2 : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (effRes_nonneg hw 2 ⟨N - N, by omega⟩))
      (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← subtreeEnergy_N_eq_energy w 2 (linearExtensionOp w 2 φ),
    ← subtreeEnergy_N_eq_energy w 2 Φ]
  have h1 : subtreeEnergy w 2 (linearExtensionOp w 2 φ) N le_rfl u₀ =
      subtreeHaarTwo w φ N le_rfl u₀ := by
    have := hmain.1
    rw [hroot, sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero, sub_zero] at this
    exact this
  have h2 : subtreeHaarTwo w φ N le_rfl u₀ ≤ subtreeEnergy w 2 Φ N le_rfl u₀ := by
    have := hmain.2
    linarith
  exact le_trans (le_of_eq h1) h2

/-- Exact seminorm optimality at `p = 2` (`C = 1`). -/
theorem linearExtensionOp_p_two_seminorm {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ)
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) :
    seminorm w 2 (linearExtensionOp w 2 φ) ≤ seminorm w 2 Φ := by
  unfold seminorm
  exact Real.rpow_le_rpow (energy_nonneg hw 2 _)
    (linearExtensionOp_p_two_energy hα hw φ Φ hΦ) (by norm_num)

/-- At `p = 2`, `linearExtensionOp w 2 φ` attains the infimum `traceSeminorm w 2 φ`. -/
theorem linearExtensionOp_p_two_traceSeminorm {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k) (φ : (Fin N → α) → ℝ) :
    seminorm w 2 (linearExtensionOp w 2 φ) = traceSeminorm w 2 φ := by
  refine le_antisymm ?_ (traceSeminorm_le_linearExtensionOp hw 2 φ)
  refine le_csInf ⟨seminorm w 2 (linearExtensionOp w 2 φ), linearExtensionOp w 2 φ,
    linearExtensionOp_leaf hw 2 φ, rfl⟩ ?_
  rintro r ⟨Φ, hΦ, rfl⟩
  exact linearExtensionOp_p_two_seminorm hα hw φ Φ hΦ

/-- Naive unweighted leaf-averaging extension `⟨k, u⟩ ↦ leafAverage k.2 φ u`. -/
noncomputable def unweightedLeafAverageExtension {α : Type*} [Fintype α] {N : ℕ}
    (φ : (Fin N → α) → ℝ) : Vertex α N → ℝ :=
  fun v ↦ leafAverage (Nat.le_of_lt_succ v.1.2) φ v.2

theorem unweightedLeafAverageExtension_leaf {α : Type*} [Fintype α] {N : ℕ}
    (φ : (Fin N → α) → ℝ) (z : Fin N → α) :
    unweightedLeafAverageExtension φ (leafEmbedding z) = φ z :=
  leafAverage_le_rfl φ z

/-- Sharpness counterexample: on a 2-layer `Bool` tree with `p = 2` and stiff root weight
`w = ![100, 1]`, naive unweighted leaf averaging has strictly larger energy and seminorm than
`linearExtensionOp w 2 φ` (hence fails to achieve uniform constant `1` across radial weights). -/
theorem unweightedLeafAverage_not_optimal :
    let w : Fin 2 → ℝ := ![100, 1]
    let φ : (Fin 2 → Bool) → ℝ := fun z ↦ if z 0 = true then 1 else 0
    seminorm w 2 (linearExtensionOp w 2 φ) <
      seminorm w 2 (unweightedLeafAverageExtension φ) ∧
    traceSeminorm w 2 φ < seminorm w 2 (unweightedLeafAverageExtension φ) := by
  intro w φ
  have hw : ∀ k : Fin 2, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  let k0 : Fin 2 := 0
  let k1 : Fin 2 := 1
  have hk0_val : k0.1 + 1 = 1 := rfl
  have hk1_val : k1.1 + 1 = 2 := rfl
  have hS1 : seriesRes w 2 k1 = 1 := by
    have hR2 : effRes w 2 k1.succ = 0 := by
      change effRes w 2 (Fin.last 2) = 0
      rw [effRes_last]
    rw [seriesRes, hR2]
    norm_num [dualExponent, w, k1]
  have hR1 : effRes w 2 k1.castSucc = 1 / 2 := by
    rw [effRes_castSucc, hS1]
    norm_num [dualExponent]
  have hS0 : seriesRes w 2 k0 = 51 / 100 := by
    have hsucc0 : k0.succ = k1.castSucc := rfl
    rw [seriesRes, hsucc0, hR1]
    norm_num [dualExponent, w, k0]
  have hα0 : stepWeight w 2 k0 = 1 / 51 := by
    rw [stepWeight, hS0]
    norm_num [dualExponent, w, k0]
  let e1 : (Fin (k0.1 + 1) → Bool) ≃ Bool :=
    { toFun := fun z ↦ z 0
      invFun := fun b _ ↦ b
      left_inv := fun z ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  have he1_id : ∀ z : Fin (k0.1 + 1) → Bool, (fun _ : Fin (k0.1 + 1) ↦ e1 z) = z := fun z ↦ by
    ext i; fin_cases i; rfl
  have havg0 : leafAverage (by omega : 0 ≤ 2) φ Fin.elim0 = 1 / 2 := by
    simp only [leafAverage, Nat.sub_zero, Nat.cast_ofNat]
    have hsum : ∑ z : Fin 2 → Bool, φ (appendWord (by omega : 0 ≤ 2) Fin.elim0 z) = 2 := by
      let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun z ↦ (z 0, z 1)
          invFun := fun p ↦ ![p.1, p.2]
          left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦ by rcases p with ⟨a, b⟩; rfl }
      rw [Fintype.sum_equiv e2 _ (fun p ↦ φ (appendWord (by omega : 0 ≤ 2) Fin.elim0 ![p.1, p.2]))
        (fun z ↦ by
          congr 1
          ext i
          fin_cases i <;> rfl), Fintype.sum_prod_type]
      simp [φ, appendWord]
    rw [hsum]
    norm_num
  have havg1 : ∀ b : Bool,
      leafAverage (by omega : 1 ≤ 2) φ (fun _ : Fin (k0.1 + 1) ↦ b) =
        if b = true then 1 else 0 := by
    intro b
    simp only [leafAverage, Nat.reduceSub, Nat.cast_one]
    have hsum :
        ∑ z : Fin (k0.1 + 1) → Bool,
          φ (appendWord (by omega : 1 ≤ 2) (fun _ : Fin (k0.1 + 1) ↦ b) z) =
        if b = true then 2 else 0 := by
      rw [Fintype.sum_equiv e1 _
        (fun c ↦ φ (appendWord (by omega : 1 ≤ 2) (fun _ : Fin (k0.1 + 1) ↦ b)
          (fun _ : Fin (k0.1 + 1) ↦ c)))
        (fun z ↦ by rw [he1_id])]
      cases b <;> simp [φ, appendWord]
    refine (congrArg ((2 : ℝ) ^ (-(1 : ℝ)) * ·) hsum).trans ?_
    cases b <;> norm_num
  have hp_const : ∀ b : Bool, parentWord (fun _ : Fin (k0.1 + 1) ↦ b) = Fin.elim0 := fun _ ↦ by
    ext i; exact Fin.elim0 i
  have he_unw : energy w 2 (unweightedLeafAverageExtension φ) = 50 := by
    have h0 : ∑ u : Fin (k0.1 + 1) → Bool,
        |leafAverage (by omega : 0 ≤ 2) φ (parentWord u) -
          leafAverage (by omega : 1 ≤ 2) φ u| ^ (2 : ℝ) = 1 / 2 := by
      rw [Fintype.sum_equiv e1 _
        (fun b ↦ |leafAverage (by omega : 0 ≤ 2) φ (parentWord fun _ : Fin (k0.1 + 1) ↦ b) -
          leafAverage (by omega : 1 ≤ 2) φ (fun _ : Fin (k0.1 + 1) ↦ b)| ^ (2 : ℝ))
        (fun u ↦ by rw [he1_id])]
      simp only [Fintype.sum_bool, hp_const, havg0, havg1, Real.rpow_two]
      norm_num
    have h1 : ∑ u : Fin ((1 : Fin 2).1 + 1) → Bool,
        |leafAverage (by omega : 1 ≤ 2) φ (parentWord u) -
          leafAverage (by omega : 2 ≤ 2) φ u| ^ (2 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hp : parentWord u = fun _ : Fin (k0.1 + 1) ↦ u 0 := by ext i; fin_cases i; rfl
      rw [leafAverage_le_rfl, hp, havg1]
      cases h : u 0 <;> simp [φ, h]
    unfold energy unweightedLeafAverageExtension
    dsimp only
    rw [Fin.sum_univ_two, h0, h1]
    have hw0 : w 0 = 100 := rfl
    have hw1 : w 1 = 1 := rfl
    rw [hw0, hw1]
    norm_num
  have he_opt : energy w 2 (linearExtensionOp w 2 φ) = 50 / 51 := by
    have hH0 : linearExtensionOp w 2 φ ⟨0, Fin.elim0⟩ = 1 / 2 := havg0
    have hH1 : ∀ b : Bool,
        linearExtensionOp w 2 φ ⟨k1.castSucc, fun _ : Fin (k0.1 + 1) ↦ b⟩ =
          if b = true then 26 / 51 else 25 / 51 := by
      intro b
      have hs : (⟨k1.castSucc, fun _ : Fin (k0.1 + 1) ↦ b⟩ : Vertex Bool 2) =
          ⟨k0.succ, fun _ : Fin (k0.1 + 1) ↦ b⟩ := rfl
      rw [hs, linearExtensionOp_succ, hα0]
      have hterm :
          linearExtensionOp w 2 φ ⟨k0.castSucc, parentWord (fun _ : Fin (k0.1 + 1) ↦ b)⟩ =
            1 / 2 := by
        have hv :
            (⟨k0.castSucc, parentWord (fun _ : Fin (k0.1 + 1) ↦ b)⟩ : Vertex Bool 2) =
              ⟨0, Fin.elim0⟩ := by
          ext
          · simp [k0]
          · refine (Fin.heq_fun_iff (by simp [k0])).mpr fun i ↦ Fin.elim0 i
        rw [hv, hH0]
      have ha :
          leafAverage (Nat.le_of_lt_succ k0.succ.2) φ (fun _ : Fin (k0.1 + 1) ↦ b) =
            if b = true then 1 else 0 := havg1 b
      rw [hterm, ha]
      cases b <;> norm_num
    have h0 : ∑ u : Fin (k0.1 + 1) → Bool,
        |linearExtensionOp w 2 φ ⟨k0.castSucc, parentWord u⟩ -
          linearExtensionOp w 2 φ ⟨k0.succ, u⟩| ^ (2 : ℝ) = 2 / 10404 := by
      rw [Fintype.sum_equiv e1 _
        (fun b ↦ |linearExtensionOp w 2 φ ⟨k0.castSucc, parentWord fun _ : Fin (k0.1 + 1) ↦ b⟩ -
          linearExtensionOp w 2 φ ⟨k0.succ, fun _ : Fin (k0.1 + 1) ↦ b⟩| ^ (2 : ℝ))
        (fun u ↦ by rw [he1_id])]
      simp only [Fintype.sum_bool]
      have hstep_val : ∀ b : Bool,
          |linearExtensionOp w 2 φ ⟨k0.castSucc, parentWord (fun _ : Fin (k0.1 + 1) ↦ b)⟩ -
            linearExtensionOp w 2 φ ⟨k0.succ, fun _ : Fin (k0.1 + 1) ↦ b⟩| ^ (2 : ℝ) =
            1 / 10404 := by
        intro b
        change |linearExtensionOp w 2 φ ⟨0, Fin.elim0⟩ -
          linearExtensionOp w 2 φ ⟨k1.castSucc, fun _ : Fin (k0.1 + 1) ↦ b⟩| ^ (2 : ℝ) =
          1 / 10404
        rw [hH0, hH1]
        simp only [Real.rpow_two]
        cases b <;> norm_num
      rw [hstep_val true, hstep_val false]
      norm_num
    have h1 : ∑ u : Fin (k1.1 + 1) → Bool,
        |linearExtensionOp w 2 φ ⟨k1.castSucc, parentWord u⟩ -
          linearExtensionOp w 2 φ ⟨k1.succ, u⟩| ^ (2 : ℝ) = 2500 / 2601 := by
      have hterm : ∀ u : Fin (k1.1 + 1) → Bool,
          |linearExtensionOp w 2 φ ⟨k1.castSucc, parentWord u⟩ -
            linearExtensionOp w 2 φ ⟨k1.succ, u⟩| ^ (2 : ℝ) = 625 / 2601 := by
        intro u
        have hleaf : linearExtensionOp w 2 φ ⟨k1.succ, u⟩ = φ u :=
          linearExtensionOp_leaf hw 2 φ u
        have hp : parentWord u = fun _ : Fin (k0.1 + 1) ↦ u 0 := by ext i; fin_cases i; rfl
        have hc1 : linearExtensionOp w 2 φ ⟨k1.castSucc, parentWord u⟩ =
            linearExtensionOp w 2 φ ⟨k1.castSucc, fun _ : Fin (k0.1 + 1) ↦ u 0⟩ := by rw [hp]
        rw [hleaf, hc1, hH1]
        simp only [Real.rpow_two]
        cases h : u 0 <;> simp [φ, h] <;> norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, hk1_val, nsmul_eq_mul]
      norm_num
    unfold energy
    rw [Fin.sum_univ_two, h0, h1]
    have hw0 : w 0 = 100 := rfl
    have hw1 : w 1 = 1 := rfl
    rw [hw0, hw1]
    norm_num
  have hlt : seminorm w 2 (linearExtensionOp w 2 φ) <
      seminorm w 2 (unweightedLeafAverageExtension φ) := by
    unfold seminorm
    rw [he_opt, he_unw]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hlt, lt_of_le_of_lt (traceSeminorm_le_linearExtensionOp hw 2 φ) hlt⟩

/-! ### 6. Resistance Comparison and Discrepancy Decomposition -/

theorem rpow_sum_mul_le_of_weights {ι : Type*} (s : Finset ι) (μ x : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hx : ∀ i ∈ s, 0 ≤ x i) {p B : ℝ} (hp : 1 < p)
    (hB : ∑ i ∈ s, μ i ≤ B) :
    (∑ i ∈ s, μ i * x i) ^ p ≤ B ^ (p - 1) * ∑ i ∈ s, μ i * x i ^ p := by
  have hp0 : 0 < p := by linarith
  have hS_nonneg : 0 ≤ ∑ i ∈ s, μ i := Finset.sum_nonneg hμ
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hzero : ∀ i ∈ s, μ i * x i = 0 := fun i hi ↦ by
      have hμi : μ i = 0 :=
        le_antisymm ((Finset.sum_eq_zero_iff_of_nonneg hμ).mp hS0.symm i hi ▸ le_rfl) (hμ i hi)
      simp [hμi]
    rw [Finset.sum_eq_zero hzero, Real.zero_rpow (ne_of_gt hp0)]
    exact mul_nonneg (Real.rpow_nonneg (le_trans hS_nonneg hB) _)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) (Real.rpow_nonneg (hx i hi) _))
  · set S := ∑ i ∈ s, μ i
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i ↦ μ i / S) x
      (fun i hi ↦ div_nonneg (hμ i hi) hS_nonneg)
      (by rw [← Finset.sum_div, div_self hS_ne]) hx (le_of_lt hp)
    have hdiv_lhs : ∑ i ∈ s, (μ i / S) * x i = (∑ i ∈ s, μ i * x i) / S := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    have hdiv_rhs : ∑ i ∈ s, (μ i / S) * x i ^ p = (∑ i ∈ s, μ i * x i ^ p) / S := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hdiv_lhs, hdiv_rhs, Real.div_rpow (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi)
      (hx i hi)) hS_nonneg, div_le_div_iff₀ (Real.rpow_pos_of_pos hS_pos p) hS_pos] at hj
    have hpow : S ^ p * S⁻¹ = S ^ (p - 1) := by
      rw [Real.rpow_sub_one hS_ne, div_eq_mul_inv]
    have h1 : (∑ i ∈ s, μ i * x i) ^ p ≤ S ^ (p - 1) * ∑ i ∈ s, μ i * x i ^ p := by
      calc
        (∑ i ∈ s, μ i * x i) ^ p = ((∑ i ∈ s, μ i * x i) ^ p * S) * S⁻¹ := by
          rw [mul_inv_cancel_right₀ hS_ne]
        _ ≤ ((∑ i ∈ s, μ i * x i ^ p) * S ^ p) * S⁻¹ :=
          mul_le_mul_of_nonneg_right hj (inv_nonneg.mpr hS_nonneg)
        _ = (S ^ p * S⁻¹) * ∑ i ∈ s, μ i * x i ^ p := by ring
        _ = S ^ (p - 1) * ∑ i ∈ s, μ i * x i ^ p := by rw [hpow]
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hS_nonneg hB (by linarith))
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) (Real.rpow_nonneg (hx i hi) _)))

theorem geom_two_rpow_sum_le {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ d ∈ Finset.range M, (2 : ℝ) ^ (-(d : ℝ) * c) ≤ (1 - (2 : ℝ) ^ (-c))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ (-c)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hc)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hterm : ∀ d : ℕ, (2 : ℝ) ^ (-(d : ℝ) * c) = r ^ d := fun d ↦ by
    rw [← Real.rpow_natCast r d]
    dsimp only [r]
    rw [← Real.rpow_mul (by norm_num)]
    ring_nf
  simp only [hterm]
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact inv_nonneg.mpr (le_of_lt h1r)
  | succ k =>
    have hmul : (1 - r) * ∑ d ∈ Finset.range (k + 1), r ^ d = 1 - r ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hle1 : (1 - r) * ∑ d ∈ Finset.range (k + 1), r ^ d ≤ 1 := by
      rw [hmul]
      linarith [pow_nonneg (le_of_lt hr_pos) (k + 1)]
    have hsum_pos : 0 < ∑ d ∈ Finset.range (k + 1), r ^ d :=
      Finset.sum_pos (fun d _ ↦ pow_pos hr_pos d) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    have hdiv : ∑ d ∈ Finset.range (k + 1), r ^ d ≤ 1 / (1 - r) := (le_div_iff₀' h1r).mpr hle1
    rwa [one_div] at hdiv

theorem seriesRes_le_rpow_mul {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) :
    ∀ (m j : ℕ) (hm : m < N) (hj : j < N), m ≤ j →
      seriesRes w p ⟨j, hj⟩ ≤
        (2 : ℝ) ^ (((j - m : ℕ) : ℝ) * dualExponent p) * seriesRes w p ⟨m, hm⟩
  | m, 0, hm, hj, hmj => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  | m, j + 1, hm, hj, hmj => by
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · simp
    · have hj' : j < N := by omega
      have ih := seriesRes_le_rpow_mul hw p m j hm hj' (by omega)
      have hstep :
          (2 : ℝ) ^ (-dualExponent p) * seriesRes w p ⟨j + 1, hj⟩ ≤ seriesRes w p ⟨j, hj'⟩ := by
        have h1 : effRes w p (⟨j, hj'⟩ : Fin N).succ ≤ seriesRes w p ⟨j, hj'⟩ := by
          rw [seriesRes]
          linarith [Real.rpow_pos_of_pos (hw ⟨j, hj'⟩) (-dualExponent p)]
        have hcast : (⟨j, hj'⟩ : Fin N).succ = (⟨j + 1, hj⟩ : Fin N).castSucc := rfl
        rw [hcast, effRes_castSucc] at h1
        exact h1
      have h2q :
          seriesRes w p ⟨j + 1, hj⟩ ≤ (2 : ℝ) ^ (dualExponent p) * seriesRes w p ⟨j, hj'⟩ := by
        have hmul := mul_le_mul_of_nonneg_left hstep
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (dualExponent p))
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero,
          one_mul] at hmul
        exact hmul
      calc
        seriesRes w p ⟨j + 1, hj⟩ ≤ (2 : ℝ) ^ (dualExponent p) * seriesRes w p ⟨j, hj'⟩ := h2q
        _ ≤ (2 : ℝ) ^ (dualExponent p) *
              ((2 : ℝ) ^ (((j - m : ℕ) : ℝ) * dualExponent p) * seriesRes w p ⟨m, hm⟩) :=
          mul_le_mul_of_nonneg_left ih
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (dualExponent p))
        _ = (2 : ℝ) ^ (((j + 1 - m : ℕ) : ℝ) * dualExponent p) * seriesRes w p ⟨m, hm⟩ := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2
          have hsub : j + 1 - m = (j - m) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
          ring

theorem seriesRes_ge_rpow_mul {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) {m r : ℕ} (hm : m < N) (hr : r < N) (hmr : m ≤ r) :
    (2 : ℝ) ^ (-((r - m : ℕ) : ℝ) * dualExponent p) * (w ⟨r, hr⟩) ^ (-dualExponent p) ≤
      seriesRes w p ⟨m, hm⟩ := by
  have h1 : (w ⟨r, hr⟩) ^ (-dualExponent p) ≤ seriesRes w p ⟨r, hr⟩ := by
    rw [seriesRes]
    linarith [effRes_nonneg hw p (⟨r, hr⟩ : Fin N).succ]
  have h3 := mul_le_mul_of_nonneg_left (le_trans h1 (seriesRes_le_rpow_mul hw p m r hm hr hmr))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((r - m : ℕ) : ℝ) * dualExponent p))
  rw [← mul_assoc, ← Real.rpow_add (by norm_num)] at h3
  have hexp :
      -((r - m : ℕ) : ℝ) * dualExponent p + ((r - m : ℕ) : ℝ) * dualExponent p = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul] at h3
  exact h3

/-- Martingale step difference `A_{m+1} φ(u) - A_m φ(π(u))` of uniform leaf averages. -/
noncomputable def leafStepDiff {α : Type*} [Fintype α] {N : ℕ}
    (φ : (Fin N → α) → ℝ) {m : ℕ} (hm : m < N) (u : Fin (m + 1) → α) : ℝ :=
  leafAverage hm φ u - leafAverage (Nat.le_of_lt hm) φ (parentWord u)

theorem linearExtensionOp_discrepancy_eq {α : Type*} [Fintype α] {N : ℕ}
    {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (φ : (Fin N → α) → ℝ) :
    ∀ (r : ℕ) (hr : r < N) (u : Fin r → α),
      leafAverage (Nat.le_of_lt hr) φ u - linearExtensionOp w p φ ⟨⟨r, Nat.lt_succ_of_lt hr⟩, u⟩ =
        ∑ m : Fin r,
          (2 : ℝ) ^ (-((r - m.1 : ℕ) : ℝ) * dualExponent p) *
            (seriesRes w p ⟨r, hr⟩ / seriesRes w p ⟨m.1, by have := m.2; omega⟩) *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ r) u)
  | 0, hr, u => by
    have h0 : (⟨⟨0, Nat.lt_succ_of_lt hr⟩, u⟩ : Vertex α N) = ⟨0, Fin.elim0⟩ := by
      ext
      · rfl
      · refine (Fin.heq_fun_iff rfl).mpr fun i ↦ Fin.elim0 i
    rw [h0]
    simp only [Fin.sum_univ_zero]
    exact sub_eq_zero.mpr (leafAverage_congr_word _ _ φ _ _ rfl fun i ↦ Fin.elim0 i)
  | r + 1, hr, u => by
    let rFin : Fin N := ⟨r, by omega⟩
    have hr' : r < N := by omega
    have hvert : (⟨⟨r + 1, Nat.lt_succ_of_lt hr⟩, u⟩ : Vertex α N) = ⟨rFin.succ, u⟩ := rfl
    rw [hvert, linearExtensionOp_succ]
    have h1sub :
        1 - stepWeight w p rFin =
          (2 : ℝ) ^ (-dualExponent p) * (seriesRes w p ⟨r + 1, hr⟩ / seriesRes w p rFin) := by
      rw [one_sub_stepWeight hw p rFin]
      have hsucc : rFin.succ = (⟨r + 1, hr⟩ : Fin N).castSucc := rfl
      rw [hsucc, effRes_castSucc, mul_div_assoc]
    have hcast_r :
        (⟨rFin.castSucc, parentWord u⟩ : Vertex α N) =
          ⟨⟨r, Nat.lt_succ_of_lt hr'⟩, parentWord u⟩ := rfl
    have hdecomp :
        leafAverage (Nat.le_of_lt hr) φ u -
          ((1 - stepWeight w p rFin) * linearExtensionOp w p φ ⟨rFin.castSucc, parentWord u⟩ +
            stepWeight w p rFin * leafAverage rFin.2 φ u) =
        (1 - stepWeight w p rFin) *
          ((leafAverage (Nat.le_of_lt hr') φ (parentWord u) -
              linearExtensionOp w p φ ⟨⟨r, Nat.lt_succ_of_lt hr'⟩, parentWord u⟩) +
            leafStepDiff φ hr' u) := by
      have h1 : leafAverage (Nat.le_of_lt hr) φ u = leafAverage hr' φ u := rfl
      have h2 : leafAverage rFin.2 φ u = leafAverage hr' φ u := rfl
      rw [h1, h2, hcast_r]
      dsimp only [leafStepDiff]
      ring
    rw [hdecomp, linearExtensionOp_discrepancy_eq hw p φ r hr' (parentWord u),
      Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [h1sub]
      have hres :
          restrictWord (by have := m.2; omega : m.1 + 1 ≤ r) (parentWord u) =
            restrictWord (by have := m.2; omega : m.1 + 1 ≤ r + 1) u := by ext i; rfl
      rw [hres]
      have hpow :
          (2 : ℝ) ^ (-dualExponent p) * (2 : ℝ) ^ (-((r - m.1 : ℕ) : ℝ) * dualExponent p) =
            (2 : ℝ) ^ (-((r + 1 - m.1 : ℕ) : ℝ) * dualExponent p) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        have := m.2
        have hsub : r + 1 - m.1 = (r - m.1) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        ring
      have hS : (seriesRes w p ⟨r + 1, hr⟩ / seriesRes w p rFin) *
          (seriesRes w p ⟨r, hr'⟩ / seriesRes w p ⟨m.1, by have := m.2; omega⟩) =
          seriesRes w p ⟨r + 1, hr⟩ / seriesRes w p ⟨m.1, by have := m.2; omega⟩ :=
        div_mul_div_cancel₀ (ne_of_gt (seriesRes_pos hw p rFin))
      linear_combination
        (leafStepDiff φ (by have := m.2; omega)
          (restrictWord (by have := m.2; omega : m.1 + 1 ≤ r + 1) u)) *
          ((seriesRes w p ⟨r + 1, hr⟩ / seriesRes w p rFin) *
            (seriesRes w p ⟨r, hr'⟩ / seriesRes w p ⟨m.1, by have := m.2; omega⟩) * hpow +
            (2 : ℝ) ^ (-((r + 1 - m.1 : ℕ) : ℝ) * dualExponent p) * hS)
    · rw [h1sub]
      have hsub0 : r + 1 - r = 1 := by omega
      have hres0 : restrictWord (by omega : r + 1 ≤ r + 1) u = u := restrictWord_le_rfl u
      rw [hsub0, hres0]
      simp [rFin]

theorem linearExtensionOp_edge_jump_eq {α : Type*} [Fintype α] {N : ℕ}
    {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (φ : (Fin N → α) → ℝ)
    (j : Fin N) (v : Fin (j.1 + 1) → α) :
    linearExtensionOp w p φ ⟨j.castSucc, parentWord v⟩ - linearExtensionOp w p φ ⟨j.succ, v⟩ =
      -(w j) ^ (-dualExponent p) *
        ∑ m : Fin (j.1 + 1),
          (2 : ℝ) ^ (-((j.1 - m.1 : ℕ) : ℝ) * dualExponent p) *
            (seriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v) := by
  rw [linearExtensionOp_succ]
  have hcast_j :
      (⟨j.castSucc, parentWord v⟩ : Vertex α N) =
        ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, parentWord v⟩ := rfl
  have h1 :
      linearExtensionOp w p φ ⟨j.castSucc, parentWord v⟩ -
        ((1 - stepWeight w p j) * linearExtensionOp w p φ ⟨j.castSucc, parentWord v⟩ +
          stepWeight w p j * leafAverage j.2 φ v) =
      -stepWeight w p j *
        ((leafAverage (Nat.le_of_lt j.2) φ (parentWord v) -
            linearExtensionOp w p φ ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, parentWord v⟩) +
          leafStepDiff φ j.2 v) := by
    rw [hcast_j]
    dsimp only [leafStepDiff]
    ring
  rw [h1, linearExtensionOp_discrepancy_eq hw p φ j.1 j.2 (parentWord v),
    Fin.sum_univ_castSucc, stepWeight, mul_add, Finset.mul_sum]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hneg : -((w j) ^ (-dualExponent p) / seriesRes w p j) =
      -(w j) ^ (-dualExponent p) * (seriesRes w p j)⁻¹ := by ring
  rw [hneg, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hres :
        restrictWord (by omega : m.1 + 1 ≤ j.1) (parentWord v) =
          restrictWord (by omega : m.1 + 1 ≤ j.1 + 1) v := by ext i; rfl
    rw [hres]
    have hj_eq : (⟨j.1, by have := m.2; omega⟩ : Fin N) = j := Fin.ext rfl
    have hS : (seriesRes w p j)⁻¹ * (seriesRes w p j / seriesRes w p ⟨m.1, by omega⟩) =
        (seriesRes w p ⟨m.1, by omega⟩)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (seriesRes_pos hw p j)), one_mul]
    rw [hj_eq]
    calc
      -(w j) ^ (-dualExponent p) * (seriesRes w p j)⁻¹ *
          ((2 : ℝ) ^ (-((j.1 - m.1 : ℕ) : ℝ) * dualExponent p) *
            (seriesRes w p j / seriesRes w p ⟨m.1, by have := m.2; omega⟩) *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v))
        = -(w j) ^ (-dualExponent p) *
            ((2 : ℝ) ^ (-((j.1 - m.1 : ℕ) : ℝ) * dualExponent p) *
              ((seriesRes w p j)⁻¹ *
                (seriesRes w p j / seriesRes w p ⟨m.1, by have := m.2; omega⟩)) *
              leafStepDiff φ (by have := m.2; omega)
                (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v)) := by ring
      _ = -(w j) ^ (-dualExponent p) *
            ((2 : ℝ) ^ (-((j.1 - m.1 : ℕ) : ℝ) * dualExponent p) *
              (seriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
              leafStepDiff φ (by have := m.2; omega)
                (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v)) := by rw [hS]
  · have hsub0 : j.1 - j.1 = 0 := Nat.sub_self j.1
    have hres0 : restrictWord (by omega : j.1 + 1 ≤ j.1 + 1) v = v := restrictWord_le_rfl v
    rw [hsub0, hres0]
    simp [mul_assoc]

end BinaryTreeSobolev

end
