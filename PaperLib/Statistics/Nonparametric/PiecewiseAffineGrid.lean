module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise Affine Interpolation on Finite Grids

This module develops consecutive divided-difference slopes, the primal truncated-linear hinge
basis, piecewise affine interpolation with linear extrapolation on a finite strictly increasing
real grid $x : \mathrm{Fin}\,n \to \mathbb{R}$, knot and active-index sets, and slope
characterizations of monotonicity, convexity, concavity, and half-line S-shaped behavior.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.gridSlope` (`_def`, `_of_lt`, `_of_ge`, `_zero`, `_add`, `_smul`, `_const`),
  `ProbabilityTheory.hingeBasis` (continuity, convexity, monotonicity), and
  `ProbabilityTheory.hingeBasisVec` (`_def`, `_apply`, `_zero`, `_of_pos_eq_max_sub`).
- `ProbabilityTheory.primalCoeff` (`_def`, `_zero`, `_one`, `_ge_two`, `_zero_fun`, `_add`,
  `_smul`, `_const`) and `ProbabilityTheory.piecewiseAffineInterp` (continuity, linearity,
  piecewise affine formulas, exact grid recovery, injectivity).
- `ProbabilityTheory.eq_sum_primalCoeff_smul_hingeBasisVec`,
  `ProbabilityTheory.linearIndependent_hingeBasisVec`, `ProbabilityTheory.piecewiseAffineGrid`,
  `ProbabilityTheory.gridKnots`, `ProbabilityTheory.activeIndices`, and
  `ProbabilityTheory.numAffinePieces`.
- `ProbabilityTheory.monotone_iff_gridSlope_nonneg`,
  `ProbabilityTheory.monotone_piecewiseAffineInterp_iff`,
  `ProbabilityTheory.monotone_piecewiseAffineInterp_iff_gridSlope_nonneg`,
  `ProbabilityTheory.convexOn_univ_piecewiseAffineInterp_iff`,
  `ProbabilityTheory.concaveOn_univ_piecewiseAffineInterp_iff`,
  `ProbabilityTheory.convexOn_Iic_piecewiseAffineInterp_of_slopes`,
  `ProbabilityTheory.concaveOn_Ici_piecewiseAffineInterp_of_slopes`.
-/

public section

namespace ProbabilityTheory

section PiecewiseAffineGrid

variable {n : ℕ}

/-! ### Consecutive grid slopes -/

/-- The consecutive divided-difference slope $(\theta_{k+1} - \theta_k)/(x_{k+1} - x_k)$ on a
finite grid $x : \mathrm{Fin}\,n \to \mathbb{R}$, set to $0$ when $k + 1 \ge n$. -/
noncomputable def gridSlope (x θ : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < n then
    (θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩) / (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩)
  else 0

/-- Definitional expansion of `ProbabilityTheory.gridSlope`. -/
theorem gridSlope_def (x θ : Fin n → ℝ) (k : ℕ) :
    gridSlope x θ k =
      if hk : k + 1 < n then
        (θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩) / (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩)
      else 0 := by rfl

/-- Evaluation of `ProbabilityTheory.gridSlope` at an in-bounds index $k + 1 < n$. -/
@[simp] theorem gridSlope_of_lt (x θ : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) :
    gridSlope x θ k =
      (θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩) / (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) := by
  rw [gridSlope_def]; split_ifs; rfl

/-- Vanishing of `ProbabilityTheory.gridSlope` at an out-of-bounds index $n \le k + 1$. -/
@[simp] theorem gridSlope_of_ge (x θ : Fin n → ℝ) {k : ℕ} (hk : n ≤ k + 1) :
    gridSlope x θ k = 0 := by rw [gridSlope_def]; split_ifs <;> [omega; rfl]

/-- The grid slopes of the zero vector vanish identically. -/
@[simp] theorem gridSlope_zero (x : Fin n → ℝ) (k : ℕ) : gridSlope x 0 k = 0 := by
  rw [gridSlope_def]; split_ifs <;> simp

/-- Additivity of `ProbabilityTheory.gridSlope` in the value vector. -/
theorem gridSlope_add (x θ η : Fin n → ℝ) (k : ℕ) :
    gridSlope x (θ + η) k = gridSlope x θ k + gridSlope x η k := by
  rw [gridSlope_def, gridSlope_def, gridSlope_def]
  split_ifs <;> [simp [Pi.add_apply]; simp]; ring

/-- Homogeneity of `ProbabilityTheory.gridSlope` under scalar multiplication. -/
theorem gridSlope_smul (x : Fin n → ℝ) (c : ℝ) (θ : Fin n → ℝ) (k : ℕ) :
    gridSlope x (c • θ) k = c * gridSlope x θ k := by
  rw [gridSlope_def, gridSlope_def]
  split_ifs <;> [simp [Pi.smul_apply, smul_eq_mul]; simp]; ring

/-- The grid slopes of a constant vector vanish identically. -/
@[simp] theorem gridSlope_const (x : Fin n → ℝ) (c : ℝ) (k : ℕ) :
    gridSlope x (fun _ ↦ c) k = 0 := by rw [gridSlope_def]; split_ifs <;> simp

private lemma gridSlope_neg_aux (x θ : Fin n → ℝ) (k : ℕ) :
    gridSlope x (-θ) k = -gridSlope x θ k := by rw [← neg_one_smul ℝ θ, gridSlope_smul]; ring

private lemma gridSlope_mul_sub {x : Fin n → ℝ} (hx : StrictMono x) (θ : Fin n → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    gridSlope x θ k * (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) =
      θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩ := by
  rw [gridSlope_of_lt x θ hk]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (hx (Fin.mk_lt_mk.mpr (by omega)))))

/-! ### Truncated-linear hinge basis -/

/-- The $l$-th primal hinge basis function on $x : \mathrm{Fin}\,n \to \mathbb{R}$:
$1$ for $l = 0$, $t - x_0$ for $l = 1$, and $\max(t - x_{l-1}, 0)$ for $l \ge 2$. -/
def hingeBasis (x : Fin n → ℝ) (l : Fin n) (t : ℝ) : ℝ :=
  if h0 : l.val = 0 then 1
  else if h1 : l.val = 1 then t - x ⟨0, by omega⟩
  else max (t - x ⟨l.val - 1, by omega⟩) 0

/-- Definitional expansion of `ProbabilityTheory.hingeBasis`. -/
theorem hingeBasis_def (x : Fin n → ℝ) (l : Fin n) (t : ℝ) :
    hingeBasis x l t =
      if h0 : l.val = 0 then 1
      else if h1 : l.val = 1 then t - x ⟨0, by omega⟩
      else max (t - x ⟨l.val - 1, by omega⟩) 0 := by rfl

/-- The $0$-th hinge basis function is identically $1$. -/
@[simp] theorem hingeBasis_zero (x : Fin n → ℝ) {l : Fin n} (hl : l.val = 0) (t : ℝ) :
    hingeBasis x l t = 1 := by rw [hingeBasis_def]; split_ifs; rfl

/-- The $1$-st hinge basis function is the affine map $t \mapsto t - x_0$. -/
@[simp] theorem hingeBasis_one (x : Fin n → ℝ) {l : Fin n} (hl : l.val = 1) (t : ℝ) :
    hingeBasis x l t = t - x ⟨0, by omega⟩ := by rw [hingeBasis_def]; split_ifs <;> [omega; rfl]

/-- For $l \ge 2$, the $l$-th hinge basis function is $t \mapsto \max(t - x_{l-1}, 0)$. -/
theorem hingeBasis_ge_two (x : Fin n → ℝ) {l : Fin n} (hl : 2 ≤ l.val) (t : ℝ) :
    hingeBasis x l t = max (t - x ⟨l.val - 1, by omega⟩) 0 := by
  rw [hingeBasis_def]; split_ifs <;> [omega; omega; rfl]

/-- Every hinge basis function is continuous on $\mathbb{R}$. -/
theorem continuous_hingeBasis (x : Fin n → ℝ) (l : Fin n) : Continuous (hingeBasis x l) := by
  by_cases h0 : l.val = 0
  · rw [show hingeBasis x l = fun _ ↦ 1 from funext (hingeBasis_zero x h0)]
    exact continuous_const
  · by_cases h1 : l.val = 1
    · rw [show hingeBasis x l = fun t ↦ t - x ⟨0, by omega⟩ from funext (hingeBasis_one x h1)]
      exact continuous_id.sub continuous_const
    · rw [show hingeBasis x l = fun t ↦ max (t - x ⟨l.val - 1, by omega⟩) 0 from
        funext (hingeBasis_ge_two x (by omega))]
      exact (continuous_id.sub continuous_const).max continuous_const

private lemma convexOn_affine (a b : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun t : ℝ ↦ a * t + b) := by
  refine ⟨hs, fun x _ y _ u v _ _ huv ↦ ?_⟩; simp only [smul_eq_mul]
  have : a * (u * x + v * y) + b = a * (u * x + v * y) + (u + v) * b := by rw [huv, one_mul]
  linarith

/-- Every hinge basis function is convex on $\mathbb{R}$. -/
theorem convexOn_hingeBasis (x : Fin n → ℝ) (l : Fin n) :
    ConvexOn ℝ Set.univ (hingeBasis x l) := by
  by_cases h0 : l.val = 0
  · rw [show hingeBasis x l = fun _ ↦ 1 from funext (hingeBasis_zero x h0)]
    exact convexOn_const 1 convex_univ
  · by_cases h1 : l.val = 1
    · rw [show hingeBasis x l = fun t ↦ 1 * t + (-x ⟨0, by omega⟩) from by
        funext t; rw [hingeBasis_one x h1]; ring]
      exact convexOn_affine 1 (-x ⟨0, by omega⟩) convex_univ
    · rw [show hingeBasis x l = (fun t ↦ 1 * t + (-x ⟨l.val - 1, by omega⟩)) ⊔ (fun _ ↦ 0) from by
        funext t; rw [hingeBasis_ge_two x (by omega)]; simp [sub_eq_add_neg]]
      exact (convexOn_affine 1 (-x ⟨l.val - 1, by omega⟩) convex_univ).sup
        (convexOn_const 0 convex_univ)

/-- Every hinge basis function is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_hingeBasis (x : Fin n → ℝ) (l : Fin n) : Monotone (hingeBasis x l) := by
  intro a b hab
  by_cases h0 : l.val = 0
  · simp [hingeBasis_zero x h0]
  · by_cases h1 : l.val = 1
    · rw [hingeBasis_one x h1, hingeBasis_one x h1]; linarith
    · rw [hingeBasis_ge_two x (by omega), hingeBasis_ge_two x (by omega)]
      exact max_le_max_right 0 (sub_le_sub_right hab _)

/-- Evaluation of the $l$-th hinge basis function on the grid nodes $x_0, \dots, x_{n-1}$. -/
def hingeBasisVec (x : Fin n → ℝ) (l : Fin n) : Fin n → ℝ := fun i ↦ hingeBasis x l (x i)

/-- Definitional expansion of `ProbabilityTheory.hingeBasisVec`. -/
theorem hingeBasisVec_def (x : Fin n → ℝ) (l : Fin n) :
    hingeBasisVec x l = fun i ↦ hingeBasis x l (x i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.hingeBasisVec`. -/
@[simp] theorem hingeBasisVec_apply (x : Fin n → ℝ) (l i : Fin n) :
    hingeBasisVec x l i = hingeBasis x l (x i) := by rfl

/-- The $0$-th hinge basis vector is the all-ones vector. -/
theorem hingeBasisVec_zero (x : Fin n → ℝ) {l : Fin n} (hl : l.val = 0) (i : Fin n) :
    hingeBasisVec x l i = 1 := by rw [hingeBasisVec_apply, hingeBasis_zero x hl]

/-- On a strictly increasing grid, every hinge basis vector with $l \ge 1$ evaluates to
$\max(x_i - x_{l-1}, 0)$ at each grid point $x_i$. -/
theorem hingeBasisVec_of_pos_eq_max_sub {x : Fin n → ℝ} (hx : StrictMono x)
    {l : Fin n} (hl : 1 ≤ l.val) (i : Fin n) :
    hingeBasisVec x l i = max (x i - x ⟨l.val - 1, by omega⟩) 0 := by
  rw [hingeBasisVec_apply]
  by_cases h1 : l.val = 1
  · rw [hingeBasis_one x h1, show (⟨l.val - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from by
      ext; simp; omega]
    exact (max_eq_left (sub_nonneg.mpr (hx.monotone (Fin.mk_le_mk.mpr (by omega))))).symm
  · exact hingeBasis_ge_two x (by omega) (x i)

/-! ### Primal hinge coefficients -/

/-- Primal hinge expansion coefficients of $\theta$ on grid $x$: $\theta_0$ at $l = 0$, the
initial slope at $l = 1$, and consecutive slope jumps for $l \ge 2$. -/
noncomputable def primalCoeff (x θ : Fin n → ℝ) (l : Fin n) : ℝ :=
  if h0 : l.val = 0 then θ ⟨0, by omega⟩
  else if l.val = 1 then gridSlope x θ 0
  else gridSlope x θ (l.val - 1) - gridSlope x θ (l.val - 2)

/-- Definitional expansion of `ProbabilityTheory.primalCoeff`. -/
theorem primalCoeff_def (x θ : Fin n → ℝ) (l : Fin n) :
    primalCoeff x θ l =
      if h0 : l.val = 0 then θ ⟨0, by omega⟩
      else if l.val = 1 then gridSlope x θ 0
      else gridSlope x θ (l.val - 1) - gridSlope x θ (l.val - 2) := by rfl

/-- The $0$-th primal coefficient equals $\theta_0$. -/
@[simp] theorem primalCoeff_zero (x θ : Fin n → ℝ) {l : Fin n} (hl : l.val = 0) :
    primalCoeff x θ l = θ ⟨0, by omega⟩ := by rw [primalCoeff_def]; split_ifs; rfl

/-- The $1$-st primal coefficient equals the initial grid slope. -/
@[simp] theorem primalCoeff_one (x θ : Fin n → ℝ) {l : Fin n} (hl : l.val = 1) :
    primalCoeff x θ l = gridSlope x θ 0 := by rw [primalCoeff_def]; split_ifs <;> [omega; rfl]

/-- For $l \ge 2$, the $l$-th primal coefficient is the slope jump at node $x_{l-1}$. -/
theorem primalCoeff_ge_two (x θ : Fin n → ℝ) {l : Fin n} (hl : 2 ≤ l.val) :
    primalCoeff x θ l = gridSlope x θ (l.val - 1) - gridSlope x θ (l.val - 2) := by
  rw [primalCoeff_def]; split_ifs <;> [omega; omega; rfl]

/-- The primal coefficients of the zero vector vanish identically. -/
@[simp] theorem primalCoeff_zero_fun (x : Fin n → ℝ) (l : Fin n) : primalCoeff x 0 l = 0 := by
  rw [primalCoeff_def]; split_ifs <;> simp

/-- Additivity of `ProbabilityTheory.primalCoeff` in the value vector. -/
theorem primalCoeff_add (x θ η : Fin n → ℝ) (l : Fin n) :
    primalCoeff x (θ + η) l = primalCoeff x θ l + primalCoeff x η l := by
  rw [primalCoeff_def, primalCoeff_def, primalCoeff_def]
  split_ifs; · rfl
  · exact gridSlope_add x θ η 0
  · rw [gridSlope_add, gridSlope_add]; ring

/-- Homogeneity of `ProbabilityTheory.primalCoeff` under scalar multiplication. -/
theorem primalCoeff_smul (x : Fin n → ℝ) (c : ℝ) (θ : Fin n → ℝ) (l : Fin n) :
    primalCoeff x (c • θ) l = c * primalCoeff x θ l := by
  rw [primalCoeff_def, primalCoeff_def]
  split_ifs; · rfl
  · exact gridSlope_smul x c θ 0
  · rw [gridSlope_smul, gridSlope_smul]; ring

/-- The primal coefficients of a constant vector vanish except at index $0$. -/
theorem primalCoeff_const (x : Fin n → ℝ) (c : ℝ) (l : Fin n) :
    primalCoeff x (fun _ ↦ c) l = if l.val = 0 then c else 0 := by
  rw [primalCoeff_def]; split_ifs <;> simp

/-! ### Piecewise affine interpolation on a finite grid -/

/-- The continuous piecewise affine interpolant of $\theta : \mathrm{Fin}\,n \to \mathbb{R}$ on
grid $x : \mathrm{Fin}\,n \to \mathbb{R}$, with linear extrapolation outside $[x_0, x_{n-1}]$. -/
noncomputable def piecewiseAffineInterp (x θ : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ l : Fin n, primalCoeff x θ l * hingeBasis x l t

/-- Definitional expansion of `ProbabilityTheory.piecewiseAffineInterp`. -/
theorem piecewiseAffineInterp_def (x θ : Fin n → ℝ) :
    piecewiseAffineInterp x θ =
      fun t ↦ ∑ l : Fin n, primalCoeff x θ l * hingeBasis x l t := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.piecewiseAffineInterp`. -/
@[simp] theorem piecewiseAffineInterp_apply (x θ : Fin n → ℝ) (t : ℝ) :
    piecewiseAffineInterp x θ t = ∑ l : Fin n, primalCoeff x θ l * hingeBasis x l t := by rfl

/-- The piecewise affine interpolant is continuous on $\mathbb{R}$. -/
theorem continuous_piecewiseAffineInterp (x θ : Fin n → ℝ) :
    Continuous (piecewiseAffineInterp x θ) := by
  rw [piecewiseAffineInterp_def]
  suffices h : ∀ s : Finset (Fin n),
      Continuous (fun t ↦ ∑ l ∈ s, primalCoeff x θ l * hingeBasis x l t) from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun t ↦ ∑ l ∈ insert a s, primalCoeff x θ l * hingeBasis x l t) =
      fun t ↦ primalCoeff x θ a * hingeBasis x a t +
        ∑ l ∈ s, primalCoeff x θ l * hingeBasis x l t from funext fun t ↦ Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_hingeBasis x a)).add ih

/-- The piecewise affine interpolant of the zero vector is identically zero. -/
theorem piecewiseAffineInterp_zero (x : Fin n → ℝ) (t : ℝ) :
    piecewiseAffineInterp x 0 t = 0 := by simp [piecewiseAffineInterp_apply]

/-- Additivity of `ProbabilityTheory.piecewiseAffineInterp` in the value vector. -/
theorem piecewiseAffineInterp_add (x θ η : Fin n → ℝ) (t : ℝ) :
    piecewiseAffineInterp x (θ + η) t =
      piecewiseAffineInterp x θ t + piecewiseAffineInterp x η t := by
  simp only [piecewiseAffineInterp_apply, primalCoeff_add, add_mul, Finset.sum_add_distrib]

/-- Homogeneity of `ProbabilityTheory.piecewiseAffineInterp` under scalar multiplication. -/
theorem piecewiseAffineInterp_smul (x : Fin n → ℝ) (c : ℝ) (θ : Fin n → ℝ) (t : ℝ) :
    piecewiseAffineInterp x (c • θ) t = c * piecewiseAffineInterp x θ t := by
  simp only [piecewiseAffineInterp_apply, primalCoeff_smul, mul_assoc, Finset.mul_sum]

private lemma piecewiseAffineInterp_neg_aux (x θ : Fin n → ℝ) :
    piecewiseAffineInterp x (-θ) = -piecewiseAffineInterp x θ := by
  funext t; rw [Pi.neg_apply, ← neg_one_smul ℝ θ, piecewiseAffineInterp_smul]; ring

/-- For $n > 0$, the piecewise affine interpolant of a constant vector is constant. -/
theorem piecewiseAffineInterp_const (hn : 0 < n) (x : Fin n → ℝ) (c t : ℝ) :
    piecewiseAffineInterp x (fun _ ↦ c) t = c := by
  rw [piecewiseAffineInterp_apply]
  have hterm : ∀ l : Fin n,
      primalCoeff x (fun _ ↦ c) l * hingeBasis x l t = if l = ⟨0, hn⟩ then c else 0 := fun l ↦ by
    rw [primalCoeff_const]; by_cases h0 : l.val = 0
    · simp [show l = ⟨0, hn⟩ from Fin.ext h0]
    · simp [h0, show l ≠ ⟨0, hn⟩ from fun h ↦ h0 (congrArg Fin.val h)]
  simp [hterm]

private lemma hingeBasis_eq_zero_of_le {x : Fin n → ℝ} (hx : StrictMono x)
    {j l : Fin n} (hl2 : 2 ≤ l.val) (hjl : j.val + 1 ≤ l.val) {t : ℝ} (ht : t ≤ x j) :
    hingeBasis x l t = 0 := by
  rw [hingeBasis_ge_two x hl2]
  have hxj : x j ≤ x ⟨l.val - 1, by omega⟩ := hx.monotone (Fin.mk_le_mk.mpr (by omega))
  exact max_eq_right (by linarith)

private lemma partial_sum_le_one (h1 : 1 < n) (x θ : Fin n → ℝ) (t : ℝ) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val ≤ 1),
        primalCoeff x θ l * hingeBasis x l t =
      θ ⟨0, by omega⟩ + gridSlope x θ 0 * (t - x ⟨0, by omega⟩) := by
  have hset : Finset.univ.filter (fun l : Fin n ↦ l.val ≤ 1) = {⟨0, by omega⟩, ⟨1, h1⟩} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hset, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this),
    primalCoeff_zero _ _ rfl, hingeBasis_zero _ rfl, mul_one,
    primalCoeff_one _ _ rfl, hingeBasis_one _ rfl]

private lemma partial_sum_eq_affine {x : Fin n → ℝ} (hx : StrictMono x) (θ : Fin n → ℝ) :
    ∀ k (hk : k + 1 < n) (t : ℝ), x ⟨k, by omega⟩ ≤ t →
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val ≤ k + 1),
          primalCoeff x θ l * hingeBasis x l t =
        θ ⟨k, by omega⟩ + gridSlope x θ k * (t - x ⟨k, by omega⟩)
  | 0, hk, t, _ => partial_sum_le_one hk x θ t
  | k + 1, hk, t, ht => by
    have hk' : k + 1 < n := by omega
    have ht' : x ⟨k, by omega⟩ ≤ t := le_trans (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))) ht
    have hsplit : Finset.univ.filter (fun l : Fin n ↦ l.val ≤ k + 2) =
        insert ⟨k + 2, hk⟩ (Finset.univ.filter (fun l : Fin n ↦ l.val ≤ k + 1)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), partial_sum_eq_affine hx θ k hk' t ht',
      primalCoeff_ge_two x θ (l := ⟨k + 2, hk⟩) (by simp),
      hingeBasis_ge_two x (l := ⟨k + 2, hk⟩) (by simp)]
    have hsub : max (t - x ⟨k + 1, hk'⟩) 0 = t - x ⟨k + 1, hk'⟩ := max_eq_left (sub_nonneg.mpr ht)
    simp only [hsub, show (⟨k + 2, hk⟩ : Fin n).val - 1 = k + 1 by simp,
      show (⟨k + 2, hk⟩ : Fin n).val - 2 = k by simp]
    linarith [gridSlope_mul_sub hx θ hk']

/-- On $(-\infty, x_1]$, the piecewise affine interpolant agrees with the affine extension of
the first grid segment $[x_0, x_1]$. -/
theorem piecewiseAffineInterp_eq_of_le_one {x : Fin n → ℝ} (hx : StrictMono x)
    (h1 : 1 < n) (θ : Fin n → ℝ) {t : ℝ} (ht : t ≤ x ⟨1, h1⟩) :
    piecewiseAffineInterp x θ t =
      θ ⟨0, by omega⟩ + gridSlope x θ 0 * (t - x ⟨0, by omega⟩) := by
  rw [piecewiseAffineInterp_apply, ← partial_sum_le_one h1 x θ t]
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
  rw [hingeBasis_eq_zero_of_le hx (by omega) (j := ⟨1, h1⟩) (by simp; omega) ht, mul_zero]

/-- On each grid interval $[x_k, x_{k+1}]$, the piecewise affine interpolant is affine with
value $\theta_k$ at $x_k$ and slope `gridSlope x θ k`. -/
theorem piecewiseAffineInterp_eq_on_Icc {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (htl : x ⟨k, by omega⟩ ≤ t) (htu : t ≤ x ⟨k + 1, hk⟩) :
    piecewiseAffineInterp x θ t =
      θ ⟨k, by omega⟩ + gridSlope x θ k * (t - x ⟨k, by omega⟩) := by
  rw [piecewiseAffineInterp_apply, ← partial_sum_eq_affine hx θ k hk t htl]
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
  rw [hingeBasis_eq_zero_of_le hx (by omega) (j := ⟨k + 1, hk⟩) (by simp; omega) htu, mul_zero]

/-- On $[x_{n-2}, \infty)$, the piecewise affine interpolant agrees with the affine extension of
the final grid segment $[x_{n-2}, x_{n-1}]$. -/
theorem piecewiseAffineInterp_eq_of_ge_last {x : Fin n → ℝ} (hx : StrictMono x)
    (h1 : 1 < n) (θ : Fin n → ℝ) {t : ℝ} (ht : x ⟨n - 2, by omega⟩ ≤ t) :
    piecewiseAffineInterp x θ t =
      θ ⟨n - 2, by omega⟩ + gridSlope x θ (n - 2) * (t - x ⟨n - 2, by omega⟩) := by
  rw [piecewiseAffineInterp_apply]
  have hfilt : Finset.univ.filter (fun l : Fin n ↦ l.val ≤ (n - 2) + 1) = Finset.univ := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [← hfilt]; exact partial_sum_eq_affine hx θ (n - 2) (by omega) t ht

/-- Exact interpolation: on a strictly increasing grid, the piecewise affine interpolant
recovers $\theta_i$ at every grid point $x_i$. -/
theorem piecewiseAffineInterp_apply_grid {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) (i : Fin n) : piecewiseAffineInterp x θ (x i) = θ i := by
  by_cases h1 : 1 < n
  · by_cases hi : i.val + 1 < n
    · simpa using piecewiseAffineInterp_eq_on_Icc hx θ hi (t := x i) le_rfl
        (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega))))
    · rw [show i = ⟨n - 1, by omega⟩ from by ext; simp; omega]
      have hle : x ⟨n - 2, by omega⟩ ≤ x ⟨n - 1, by omega⟩ :=
        le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))
      have hEq := piecewiseAffineInterp_eq_of_ge_last hx h1 θ hle
      have hstep := gridSlope_mul_sub hx θ (k := n - 2) (by omega)
      rw [show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from by ext; simp; omega]
        at hstep; linarith
  · rw [show θ = fun _ ↦ θ i from funext fun l ↦ congrArg θ (Fin.ext (by omega))]
    exact piecewiseAffineInterp_const (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) x (θ i) (x i)

/-- On a strictly increasing grid, the interpolation map is injective. -/
theorem piecewiseAffineInterp_injective {x : Fin n → ℝ} (hx : StrictMono x) :
    Function.Injective (piecewiseAffineInterp x) := by
  intro θ₁ θ₂ h; funext i; have hi := congrFun h (x i)
  rwa [piecewiseAffineInterp_apply_grid hx θ₁ i, piecewiseAffineInterp_apply_grid hx θ₂ i] at hi

/-- Every vector $\theta \in \mathbb{R}^n$ admits the primal hinge basis representation
$\theta = \sum_{l} c_l(x, \theta)\, h_l(x)$ on a strictly increasing grid. -/
theorem eq_sum_primalCoeff_smul_hingeBasisVec {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) : θ = ∑ l : Fin n, primalCoeff x θ l • hingeBasisVec x l := by
  funext i; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, hingeBasisVec_apply]
  exact (piecewiseAffineInterp_apply_grid hx θ i).symm

/-- On a strictly increasing grid, the hinge basis vectors are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_hingeBasisVec {x : Fin n → ℝ} (hx : StrictMono x) :
    LinearIndependent ℝ (hingeBasisVec x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  suffices hstrong : ∀ k (hk : k < n), c ⟨k, hk⟩ = 0 from fun l ↦ hstrong l.val l.isLt
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hsum : ∑ l : Fin n, c l * hingeBasis x l (x ⟨k, hk⟩) = 0 := by
      simpa [Finset.sum_apply, hingeBasisVec_apply] using congrFun hc ⟨k, hk⟩
    have hzero : ∀ l : Fin n, l ≠ ⟨k, hk⟩ → c l * hingeBasis x l (x ⟨k, hk⟩) = 0 := fun l hl ↦ by
      by_cases hlt : l.val < k
      · rw [show c l = 0 from by simpa using ih l.val hlt l.isLt, zero_mul]
      · have hgt : k < l.val := by have : l.val ≠ k := fun h ↦ hl (Fin.ext h); omega
        by_cases h1 : l.val = 1
        · obtain rfl : k = 0 := by omega
          rw [hingeBasis_one x h1, sub_self, mul_zero]
        · rw [hingeBasis_eq_zero_of_le hx (by omega) (j := ⟨k, hk⟩) (by simp; omega) le_rfl,
            mul_zero]
    rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ hl ↦ hzero l hl) (by simp)] at hsum
    have hpos : 0 < hingeBasis x ⟨k, hk⟩ (x ⟨k, hk⟩) := by
      by_cases hk0 : k = 0
      · rw [hingeBasis_zero x (by simp [hk0])]; positivity
      · have hval := hingeBasisVec_of_pos_eq_max_sub hx (l := ⟨k, hk⟩) (by simp; omega) ⟨k, hk⟩
        rw [hingeBasisVec_apply] at hval; rw [hval]
        have hlt : x ⟨(⟨k, hk⟩ : Fin n).val - 1, by simp; omega⟩ < x ⟨k, hk⟩ :=
          hx (Fin.mk_lt_mk.mpr (by simp; omega))
        exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
    exact (mul_eq_zero.mp hsum).resolve_right (ne_of_gt hpos)

/-! ### Grid piecewise affine space, knots, active indices, and piece count -/

/-- The set of continuous piecewise affine functions on $\mathbb{R}$ with knots restricted to
a finite grid $x : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def piecewiseAffineGrid (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  Set.range (piecewiseAffineInterp x)

/-- Definitional expansion of `ProbabilityTheory.piecewiseAffineGrid`. -/
theorem piecewiseAffineGrid_def (x : Fin n → ℝ) :
    piecewiseAffineGrid x = Set.range (piecewiseAffineInterp x) := by rfl

/-- Membership characterization for `ProbabilityTheory.piecewiseAffineGrid`. -/
@[simp] theorem mem_piecewiseAffineGrid_iff (x : Fin n → ℝ) (f : ℝ → ℝ) :
    f ∈ piecewiseAffineGrid x ↔ ∃ θ : Fin n → ℝ, piecewiseAffineInterp x θ = f := by rfl

/-- Every piecewise affine interpolant on grid $x$ belongs to `piecewiseAffineGrid x`. -/
theorem piecewiseAffineInterp_mem_piecewiseAffineGrid (x θ : Fin n → ℝ) :
    piecewiseAffineInterp x θ ∈ piecewiseAffineGrid x := ⟨θ, rfl⟩

/-- Two functions in `piecewiseAffineGrid x` that agree at all grid points are identical. -/
theorem eq_of_mem_piecewiseAffineGrid_of_eq_on_grid {x : Fin n → ℝ} (hx : StrictMono x)
    {f g : ℝ → ℝ} (hf : f ∈ piecewiseAffineGrid x) (hg : g ∈ piecewiseAffineGrid x)
    (hfg : ∀ i : Fin n, f (x i) = g (x i)) : f = g := by
  rcases hf with ⟨θ₁, rfl⟩; rcases hg with ⟨θ₂, rfl⟩; congr 1; funext i; have hi := hfg i
  rwa [piecewiseAffineInterp_apply_grid hx θ₁ i, piecewiseAffineInterp_apply_grid hx θ₂ i] at hi

/-- The finset of interior grid knot indices where consecutive slopes differ. -/
noncomputable def gridKnots (x θ : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun l ↦ 1 ≤ l.val ∧ l.val + 1 < n ∧ gridSlope x θ l.val ≠ gridSlope x θ (l.val - 1))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `ProbabilityTheory.gridKnots`. -/
theorem gridKnots_def (x θ : Fin n → ℝ) :
    gridKnots x θ =
      @Finset.filter (Fin n)
        (fun l ↦ 1 ≤ l.val ∧ l.val + 1 < n ∧ gridSlope x θ l.val ≠ gridSlope x θ (l.val - 1))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `ProbabilityTheory.gridKnots`. -/
@[simp] theorem mem_gridKnots_iff (x θ : Fin n → ℝ) (l : Fin n) :
    l ∈ gridKnots x θ ↔
      1 ≤ l.val ∧ l.val + 1 < n ∧ gridSlope x θ l.val ≠ gridSlope x θ (l.val - 1) := by
  simp [gridKnots_def]

/-- The finset of active non-constant hinge indices ($l \ge 1$ with nonzero primal coeff). -/
noncomputable def activeIndices (x θ : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun l ↦ 1 ≤ l.val ∧ primalCoeff x θ l ≠ 0)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `ProbabilityTheory.activeIndices`. -/
theorem activeIndices_def (x θ : Fin n → ℝ) :
    activeIndices x θ =
      @Finset.filter (Fin n) (fun l ↦ 1 ≤ l.val ∧ primalCoeff x θ l ≠ 0)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `ProbabilityTheory.activeIndices`. -/
@[simp] theorem mem_activeIndices_iff (x θ : Fin n → ℝ) (l : Fin n) :
    l ∈ activeIndices x θ ↔ 1 ≤ l.val ∧ primalCoeff x θ l ≠ 0 := by simp [activeIndices_def]

/-- The number of maximal affine pieces, defined as one plus the number of interior knots. -/
noncomputable def numAffinePieces (x θ : Fin n → ℝ) : ℕ := (gridKnots x θ).card + 1

/-- Definitional expansion of `ProbabilityTheory.numAffinePieces`. -/
@[simp] theorem numAffinePieces_def (x θ : Fin n → ℝ) :
    numAffinePieces x θ = (gridKnots x θ).card + 1 := by rfl

/-- Every piecewise affine interpolant has at least one affine piece. -/
theorem one_le_numAffinePieces (x θ : Fin n → ℝ) : 1 ≤ numAffinePieces x θ := by
  rw [numAffinePieces_def]; omega

/-- On any nonempty grid ($n > 0$), the number of affine pieces is at most $n$. -/
theorem numAffinePieces_le_of_pos (hn : 0 < n) (x θ : Fin n → ℝ) : numAffinePieces x θ ≤ n := by
  rw [numAffinePieces_def]
  have hsub : gridKnots x θ ⊆ Finset.univ.erase ⟨0, hn⟩ := fun l hl ↦ by
    rw [mem_gridKnots_iff] at hl
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ l⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-! ### Shape characterizations of piecewise affine interpolants -/

/-- On a strictly increasing grid, $\theta$ is monotone nondecreasing if and only if all
consecutive grid slopes are nonnegative. -/
theorem monotone_iff_gridSlope_nonneg {x : Fin n → ℝ} (hx : StrictMono x) (θ : Fin n → ℝ) :
    Monotone θ ↔ ∀ k, k + 1 < n → 0 ≤ gridSlope x θ k := by
  constructor
  · intro hmono k hk; rw [gridSlope_of_lt x θ hk]
    exact div_nonneg (sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (by omega))))
      (le_of_lt (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))))
  · intro hslope
    suffices hstep : ∀ k (hk : k + 1 < n), θ ⟨k, by omega⟩ ≤ θ ⟨k + 1, hk⟩ by
      intro i j hij
      have hdiff : ∀ d (hd : i.val + d < n), θ i ≤ θ ⟨i.val + d, hd⟩ := fun d ↦ by
        induction d with
        | zero => intro hd; exact le_of_eq (congrArg θ (by ext; simp))
        | succ d ih => intro hd; exact le_trans (ih (by omega)) (hstep (i.val + d) (by omega))
      have := hdiff (j.val - i.val) (by omega)
      rwa [show (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j from by ext; simp; omega]
        at this
    intro k hk; have hmul := gridSlope_mul_sub hx θ hk
    have hden : 0 ≤ x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ :=
      le_of_lt (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
    have hprod := mul_nonneg (hslope k hk) hden; linarith

private lemma monotoneOn_Iic_piecewiseAffineInterp {x : Fin n → ℝ} (hx : StrictMono x)
    (h1 : 1 < n) {θ : Fin n → ℝ} (hslope : ∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) :
    ∀ m (hm : m < n), MonotoneOn (piecewiseAffineInterp x θ) (Set.Iic (x ⟨m, hm⟩))
  | 0, _ => fun a ha b hb hab ↦ by
    have hx01 : x ⟨0, by omega⟩ ≤ x ⟨1, h1⟩ := le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))
    rw [piecewiseAffineInterp_eq_of_le_one hx h1 θ (le_trans ha hx01),
      piecewiseAffineInterp_eq_of_le_one hx h1 θ (le_trans hb hx01)]; nlinarith [hslope 0 h1]
  | m + 1, hm => fun a ha b hb hab ↦ by
    have ih := monotoneOn_Iic_piecewiseAffineInterp hx h1 hslope m (by omega)
    by_cases hbm : b ≤ x ⟨m, by omega⟩
    · exact ih (le_trans hab hbm) hbm hab
    · push Not at hbm; by_cases ham : x ⟨m, by omega⟩ ≤ a
      · rw [piecewiseAffineInterp_eq_on_Icc hx θ hm ham ha,
          piecewiseAffineInterp_eq_on_Icc hx θ hm (le_of_lt hbm) hb]; nlinarith [hslope m hm]
      · push Not at ham
        have hstep : piecewiseAffineInterp x θ (x ⟨m, by omega⟩) ≤
            piecewiseAffineInterp x θ b := by
          rw [piecewiseAffineInterp_eq_on_Icc hx θ hm le_rfl
              (le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))),
            piecewiseAffineInterp_eq_on_Icc hx θ hm (le_of_lt hbm) hb]; nlinarith [hslope m hm]
        exact le_trans (ih (le_of_lt ham) le_rfl (le_of_lt ham)) hstep

/-- On a strictly increasing grid, the piecewise affine interpolant is monotone on $\mathbb{R}$
if and only if the grid values $\theta$ are monotone. -/
theorem monotone_piecewiseAffineInterp_iff {x : Fin n → ℝ} (hx : StrictMono x) (θ : Fin n → ℝ) :
    Monotone (piecewiseAffineInterp x θ) ↔ Monotone θ := by
  constructor
  · intro hmono i j hij; have := hmono (hx.monotone hij)
    rwa [piecewiseAffineInterp_apply_grid hx θ i, piecewiseAffineInterp_apply_grid hx θ j] at this
  · intro hmono; by_cases h1 : 1 < n
    · have hslope := (monotone_iff_gridSlope_nonneg hx θ).mp hmono
      have hleft := monotoneOn_Iic_piecewiseAffineInterp hx h1 hslope (n - 1) (by omega)
      have hright : MonotoneOn (piecewiseAffineInterp x θ) (Set.Ici (x ⟨n - 2, by omega⟩)) :=
        fun a ha b hb hab ↦ by
          rw [piecewiseAffineInterp_eq_of_ge_last hx h1 θ ha,
            piecewiseAffineInterp_eq_of_ge_last hx h1 θ hb]; nlinarith [hslope (n - 2) (by omega)]
      have hlast : x ⟨n - 2, by omega⟩ ≤ x ⟨n - 1, by omega⟩ :=
        le_of_lt (hx (Fin.mk_lt_mk.mpr (by omega)))
      intro a b hab; by_cases hb : b ≤ x ⟨n - 1, by omega⟩
      · exact hleft (le_trans hab hb) hb hab
      · push Not at hb; by_cases ha : x ⟨n - 2, by omega⟩ ≤ a
        · exact hright ha (le_trans hlast (le_of_lt hb)) hab
        · push Not at ha
          exact le_trans (hleft (le_trans (le_of_lt ha) hlast) le_rfl
            (le_trans (le_of_lt ha) hlast)) (hright hlast (le_trans hlast (le_of_lt hb))
            (le_of_lt hb))
    · intro a b _; by_cases h0 : n = 0
      · subst h0; simp [piecewiseAffineInterp_apply]
      · rw [show θ = fun _ ↦ θ ⟨0, by omega⟩ from funext fun l ↦ congrArg θ (Fin.ext (by omega)),
          piecewiseAffineInterp_const (by omega), piecewiseAffineInterp_const (by omega)]

/-- On a strictly increasing grid, the piecewise affine interpolant is monotone on $\mathbb{R}$
if and only if all consecutive grid slopes are nonnegative. -/
theorem monotone_piecewiseAffineInterp_iff_gridSlope_nonneg {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) :
    Monotone (piecewiseAffineInterp x θ) ↔ ∀ k, k + 1 < n → 0 ≤ gridSlope x θ k :=
  (monotone_piecewiseAffineInterp_iff hx θ).trans (monotone_iff_gridSlope_nonneg hx θ)

private lemma convexOn_finset_sum {ι : Type*} {s : Set ℝ} (hs : Convex ℝ s)
    (t : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun y ↦ ∑ i ∈ t, f i y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y from
      funext fun y ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_term_of_nonneg {x : Fin n → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (θ : Fin n → ℝ) (l : Fin n) (hl : 2 ≤ l.val → 0 ≤ primalCoeff x θ l) :
    ConvexOn ℝ s (fun t ↦ primalCoeff x θ l * hingeBasis x l t) := by
  by_cases h0 : l.val = 0
  · rw [show (fun t ↦ primalCoeff x θ l * hingeBasis x l t) = fun _ ↦ primalCoeff x θ l from by
      funext t; rw [hingeBasis_zero x h0, mul_one]]; exact convexOn_const _ hs
  · by_cases h1 : l.val = 1
    · rw [show (fun t ↦ primalCoeff x θ l * hingeBasis x l t) =
        fun t ↦ primalCoeff x θ l * t + (-(primalCoeff x θ l * x ⟨0, by omega⟩)) from by
        funext t; rw [hingeBasis_one x h1]; ring]; exact convexOn_affine _ _ hs
    · exact ((convexOn_hingeBasis x l).subset (Set.subset_univ s) hs).smul (hl (by omega))

/-- On a strictly increasing grid, the piecewise affine interpolant is convex on $\mathbb{R}$
if and only if consecutive grid slopes are nondecreasing. -/
theorem convexOn_univ_piecewiseAffineInterp_iff {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (piecewiseAffineInterp x θ) ↔
      ∀ k, k + 2 < n → gridSlope x θ k ≤ gridSlope x θ (k + 1) := by
  constructor
  · intro hc k hk
    have hmono := hc.slope_mono_adjacent (x := x ⟨k, by omega⟩) (y := x ⟨k + 1, by omega⟩)
      (z := x ⟨k + 2, hk⟩) (Set.mem_univ _) (Set.mem_univ _)
      (hx (Fin.mk_lt_mk.mpr (by omega))) (hx (Fin.mk_lt_mk.mpr (by omega)))
    rw [piecewiseAffineInterp_apply_grid hx θ ⟨k, by omega⟩,
      piecewiseAffineInterp_apply_grid hx θ ⟨k + 1, by omega⟩,
      piecewiseAffineInterp_apply_grid hx θ ⟨k + 2, hk⟩] at hmono
    rwa [gridSlope_of_lt x θ (by omega), gridSlope_of_lt x θ hk]
  · intro hslopes; rw [piecewiseAffineInterp_def]
    refine convexOn_finset_sum convex_univ Finset.univ _ fun l _ ↦
      convexOn_term_of_nonneg convex_univ θ l fun hl2 ↦ ?_
    rw [primalCoeff_ge_two x θ hl2]; have hle := hslopes (l.val - 2) (by omega)
    rw [show l.val - 2 + 1 = l.val - 1 by omega] at hle; exact sub_nonneg.mpr hle

/-- On a strictly increasing grid, the piecewise affine interpolant is concave on $\mathbb{R}$
if and only if consecutive grid slopes are nonincreasing. -/
theorem concaveOn_univ_piecewiseAffineInterp_iff {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) :
    ConcaveOn ℝ Set.univ (piecewiseAffineInterp x θ) ↔
      ∀ k, k + 2 < n → gridSlope x θ (k + 1) ≤ gridSlope x θ k := by
  have hneg := piecewiseAffineInterp_neg_aux x θ
  constructor
  · intro hconc k hk
    have hle := (convexOn_univ_piecewiseAffineInterp_iff hx (-θ)).mp (hneg ▸ hconc.neg) k hk
    rw [gridSlope_neg_aux, gridSlope_neg_aux] at hle; linarith
  · intro hslopes
    have hconv : ConvexOn ℝ Set.univ (piecewiseAffineInterp x (-θ)) :=
      (convexOn_univ_piecewiseAffineInterp_iff hx (-θ)).mpr fun k hk ↦ by
        rw [gridSlope_neg_aux, gridSlope_neg_aux]; linarith [hslopes k hk]
    have hconc := hconv.neg; rwa [hneg, neg_neg] at hconc

/-- If consecutive slopes are nondecreasing up to grid point $x_j$, then the piecewise affine
interpolant is convex on the left half-line $(-\infty, x_j]$. -/
theorem convexOn_Iic_piecewiseAffineInterp_of_slopes {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) (j : Fin n)
    (hslopes : ∀ k, k + 1 < j.val → gridSlope x θ k ≤ gridSlope x θ (k + 1)) :
    ConvexOn ℝ (Set.Iic (x j)) (piecewiseAffineInterp x θ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun l ↦ l.val ≤ max j.val 1
  have hconvS : ConvexOn ℝ (Set.Iic (x j))
      (fun t ↦ ∑ l ∈ S, primalCoeff x θ l * hingeBasis x l t) := by
    refine convexOn_finset_sum (convex_Iic (x j)) S _ fun l hl ↦
      convexOn_term_of_nonneg (convex_Iic (x j)) θ l fun hl2 ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [primalCoeff_ge_two x θ hl2]; have hle := hslopes (l.val - 2) (by omega)
    rw [show l.val - 2 + 1 = l.val - 1 by omega] at hle; exact sub_nonneg.mpr hle
  refine hconvS.congr fun t ht ↦ ?_; rw [piecewiseAffineInterp_apply]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
  rw [hingeBasis_eq_zero_of_le hx (by omega) (by omega) ht, mul_zero]

/-- If consecutive slopes are nonincreasing from grid point $x_j$ onward, then the piecewise
affine interpolant is concave on the right half-line $[x_j, \infty)$. -/
theorem concaveOn_Ici_piecewiseAffineInterp_of_slopes {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : Fin n → ℝ) (j : Fin n)
    (hslopes : ∀ k, j.val ≤ k → k + 2 < n → gridSlope x θ (k + 1) ≤ gridSlope x θ k) :
    ConcaveOn ℝ (Set.Ici (x j)) (piecewiseAffineInterp x θ) := by
  have hneg := piecewiseAffineInterp_neg_aux x θ
  have hconv : ConvexOn ℝ (Set.Ici (x j)) (piecewiseAffineInterp x (-θ)) := by
    rw [piecewiseAffineInterp_def]
    refine convexOn_finset_sum (convex_Ici (x j)) Finset.univ _ fun l _ ↦ ?_
    by_cases hlj : l.val ≤ j.val + 1
    · by_cases h2 : 2 ≤ l.val
      · refine (convexOn_affine (primalCoeff x (-θ) l)
          (-(primalCoeff x (-θ) l * x ⟨l.val - 1, by omega⟩)) (convex_Ici (x j))).congr
          fun t ht ↦ ?_
        rw [hingeBasis_ge_two x h2]
        have hxle : x ⟨l.val - 1, by omega⟩ ≤ x j := hx.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [max_eq_left (sub_nonneg.mpr (le_trans hxle ht))]; ring
      · exact convexOn_term_of_nonneg (convex_Ici (x j)) (-θ) l (by omega)
    · refine convexOn_term_of_nonneg (convex_Ici (x j)) (-θ) l fun h2 ↦ ?_
      rw [primalCoeff_ge_two x (-θ) h2, gridSlope_neg_aux, gridSlope_neg_aux]
      have hle := hslopes (l.val - 2) (by omega) (by omega)
      rw [show l.val - 2 + 1 = l.val - 1 by omega] at hle; linarith
  have hconc := hconv.neg; rwa [hneg, neg_neg] at hconc

end PiecewiseAffineGrid

end ProbabilityTheory
