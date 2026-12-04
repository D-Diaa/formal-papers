/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity

/-!
# Classical Degree-Based Topological Graph Weight Functions

This module defines the ten classical symmetric degree-based topological weight functions
$\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ used to form weighted adjacency matrices
$A_\phi(G)_{u,v} = \phi(\deg u, \deg v)$ of finite simple graphs: inverse sum indeg ($ISI$),
adjacency ($A$), arithmetic-geometric ($AG$), geometric-arithmetic ($GA$), first Zagreb ($M_1$),
atom-bond connectivity ($ABC$), Randić ($R$), second Zagreb ($M_2$), Sombor ($S$), and modified
Sombor ($MS$).

We develop their defining APIs, symmetry, diagonal evaluations $\phi(d, d)$, positivity and
nonnegativity, AM–GM and Cauchy–Schwarz interrelations, exact integrality characterizations of
$\phi(d, d)$ on positive integers $d \in \mathbb{N}$, and the complete-graph edge-deletion degree
ratios $\phi(n - 1, n - 1) / \phi(n - 2, n - 1)$ relative to the spectral threshold
$\sqrt{(n - 2)/(n - 1)}$ and $1$ for $n \ge 3$.

## Main declarations

- **Classical degree-based weight functions**: `SimpleGraph.isiWeight`, `SimpleGraph.adjWeight`,
  `SimpleGraph.agWeight`, `SimpleGraph.gaWeight`, `SimpleGraph.firstZagrebWeight`,
  `SimpleGraph.abcWeight`, `SimpleGraph.randicWeight`, `SimpleGraph.secondZagrebWeight`,
  `SimpleGraph.somborWeight`, `SimpleGraph.modifiedSomborWeight`, together with `*_def` and
  symmetry `*_comm` lemmas.
- **Diagonal evaluations, positivity, and algebraic relations**: `SimpleGraph.isiWeight_self`,
  `SimpleGraph.adjWeight_self`, `SimpleGraph.agWeight_self`, `SimpleGraph.gaWeight_self`,
  `SimpleGraph.firstZagrebWeight_self`, `SimpleGraph.abcWeight_self`,
  `SimpleGraph.randicWeight_self`, `SimpleGraph.secondZagrebWeight_self`,
  `SimpleGraph.somborWeight_self`, `SimpleGraph.modifiedSomborWeight_self`, positivity lemmas
  `SimpleGraph.*Weight_pos`, nonnegativity lemmas, `SimpleGraph.agWeight_mul_gaWeight`,
  `SimpleGraph.somborWeight_mul_modifiedSomborWeight`, `SimpleGraph.one_le_agWeight`,
  `SimpleGraph.gaWeight_le_one`, `SimpleGraph.agWeight_eq_one_iff`,
  `SimpleGraph.gaWeight_eq_one_iff`, `SimpleGraph.isiWeight_eq_div_firstZagreb`,
  `SimpleGraph.isiWeight_le_quarter_firstZagreb`,
  `SimpleGraph.firstZagrebWeight_le_sqrt_two_mul_somborWeight`, and
  `SimpleGraph.abcWeight_self_lt_one`.
- **Diagonal integrality on $\mathbb{N}$**: `SimpleGraph.exists_int_adjWeight_self`,
  `SimpleGraph.exists_int_agWeight_self`, `SimpleGraph.exists_int_gaWeight_self`,
  `SimpleGraph.exists_int_firstZagrebWeight_self`,
  `SimpleGraph.exists_int_secondZagrebWeight_self`, `SimpleGraph.isiWeight_self_int_iff_even`,
  `SimpleGraph.randicWeight_self_int_iff_eq_one`, `SimpleGraph.not_exists_int_somborWeight_self`,
  `SimpleGraph.not_exists_int_modifiedSomborWeight_self`, and
  `SimpleGraph.abcWeight_self_int_iff_eq_one`.
- **Complete-graph degree-ratio comparisons ($n \ge 3$)**:
  `SimpleGraph.sqrt_div_lt_one_of_three_le`, `SimpleGraph.isiWeight_completeGraph_ratio`,
  `SimpleGraph.one_lt_isiWeight_completeGraph_ratio`,
  `SimpleGraph.randicWeight_completeGraph_ratio`, `SimpleGraph.adjWeight_completeGraph_ratio`,
  `SimpleGraph.one_le_adjWeight_completeGraph_ratio`,
  `SimpleGraph.one_le_gaWeight_completeGraph_ratio`,
  `SimpleGraph.one_le_firstZagrebWeight_completeGraph_ratio`,
  `SimpleGraph.one_le_secondZagrebWeight_completeGraph_ratio`,
  `SimpleGraph.one_le_somborWeight_completeGraph_ratio`,
  `SimpleGraph.sqrt_div_lt_agWeight_completeGraph_ratio`,
  `SimpleGraph.sqrt_div_lt_modifiedSomborWeight_completeGraph_ratio`,
  `SimpleGraph.sqrt_div_lt_abcWeight_completeGraph_ratio`, and the unified strict threshold bounds
  `SimpleGraph.sqrt_div_lt_*Weight_completeGraph_ratio` for all nine non-Randić weights.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Classical degree-based weight functions -/

/-- The inverse sum indeg ($ISI$) degree weight $\phi_{ISI}(x, y) = \frac{xy}{x + y}$. -/
noncomputable def isiWeight (x y : ℝ) : ℝ := x * y / (x + y)

/-- The constant adjacency degree weight $\phi_A(x, y) = 1$. -/
def adjWeight (_ _ : ℝ) : ℝ := 1

/-- The arithmetic-geometric ($AG$) degree weight
$\phi_{AG}(x, y) = \frac{x + y}{2 \sqrt{xy}}$. -/
noncomputable def agWeight (x y : ℝ) : ℝ := (x + y) / (2 * Real.sqrt (x * y))

/-- The geometric-arithmetic ($GA$) degree weight
$\phi_{GA}(x, y) = \frac{2 \sqrt{xy}}{x + y}$. -/
noncomputable def gaWeight (x y : ℝ) : ℝ := 2 * Real.sqrt (x * y) / (x + y)

/-- The first Zagreb ($M_1$) degree weight $\phi_{M_1}(x, y) = x + y$. -/
def firstZagrebWeight (x y : ℝ) : ℝ := x + y

/-- The atom-bond connectivity ($ABC$) degree weight
$\phi_{ABC}(x, y) = \sqrt{\frac{x + y - 2}{xy}}$. -/
noncomputable def abcWeight (x y : ℝ) : ℝ := Real.sqrt ((x + y - 2) / (x * y))

/-- The Randić ($R$) degree weight $\phi_R(x, y) = \frac{1}{\sqrt{xy}}$. -/
noncomputable def randicWeight (x y : ℝ) : ℝ := 1 / Real.sqrt (x * y)

/-- The second Zagreb ($M_2$) degree weight $\phi_{M_2}(x, y) = xy$. -/
def secondZagrebWeight (x y : ℝ) : ℝ := x * y

/-- The Sombor ($S$) degree weight $\phi_S(x, y) = \sqrt{x^2 + y^2}$. -/
noncomputable def somborWeight (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

/-- The modified Sombor ($MS$) degree weight
$\phi_{MS}(x, y) = \frac{1}{\sqrt{x^2 + y^2}}$. -/
noncomputable def modifiedSomborWeight (x y : ℝ) : ℝ := 1 / Real.sqrt (x ^ 2 + y ^ 2)

/-- Definitional formula for `isiWeight`. -/
theorem isiWeight_def (x y : ℝ) : isiWeight x y = x * y / (x + y) := rfl

/-- Definitional formula for `adjWeight`. -/
theorem adjWeight_def (x y : ℝ) : adjWeight x y = 1 := rfl

/-- Definitional formula for `agWeight`. -/
theorem agWeight_def (x y : ℝ) : agWeight x y = (x + y) / (2 * Real.sqrt (x * y)) := rfl

/-- Definitional formula for `gaWeight`. -/
theorem gaWeight_def (x y : ℝ) : gaWeight x y = 2 * Real.sqrt (x * y) / (x + y) := rfl

/-- Definitional formula for `firstZagrebWeight`. -/
theorem firstZagrebWeight_def (x y : ℝ) : firstZagrebWeight x y = x + y := rfl

/-- Definitional formula for `abcWeight`. -/
theorem abcWeight_def (x y : ℝ) : abcWeight x y = Real.sqrt ((x + y - 2) / (x * y)) := rfl

/-- Definitional formula for `randicWeight`. -/
theorem randicWeight_def (x y : ℝ) : randicWeight x y = 1 / Real.sqrt (x * y) := rfl

/-- Definitional formula for `secondZagrebWeight`. -/
theorem secondZagrebWeight_def (x y : ℝ) : secondZagrebWeight x y = x * y := rfl

/-- Definitional formula for `somborWeight`. -/
theorem somborWeight_def (x y : ℝ) : somborWeight x y = Real.sqrt (x ^ 2 + y ^ 2) := rfl

/-- Definitional formula for `modifiedSomborWeight`. -/
theorem modifiedSomborWeight_def (x y : ℝ) :
    modifiedSomborWeight x y = 1 / Real.sqrt (x ^ 2 + y ^ 2) := rfl

/-! ### Symmetry -/

/-- Symmetry of `isiWeight`. -/
theorem isiWeight_comm (x y : ℝ) : isiWeight x y = isiWeight y x := by
  rw [isiWeight_def, isiWeight_def, mul_comm, add_comm]

/-- Symmetry of `adjWeight`. -/
theorem adjWeight_comm (x y : ℝ) : adjWeight x y = adjWeight y x := rfl

/-- Symmetry of `agWeight`. -/
theorem agWeight_comm (x y : ℝ) : agWeight x y = agWeight y x := by
  rw [agWeight_def, agWeight_def, add_comm, mul_comm x y]

/-- Symmetry of `gaWeight`. -/
theorem gaWeight_comm (x y : ℝ) : gaWeight x y = gaWeight y x := by
  rw [gaWeight_def, gaWeight_def, mul_comm x y, add_comm]

/-- Symmetry of `firstZagrebWeight`. -/
theorem firstZagrebWeight_comm (x y : ℝ) : firstZagrebWeight x y = firstZagrebWeight y x :=
  add_comm x y

/-- Symmetry of `abcWeight`. -/
theorem abcWeight_comm (x y : ℝ) : abcWeight x y = abcWeight y x := by
  rw [abcWeight_def, abcWeight_def, add_comm, mul_comm]

/-- Symmetry of `randicWeight`. -/
theorem randicWeight_comm (x y : ℝ) : randicWeight x y = randicWeight y x := by
  rw [randicWeight_def, randicWeight_def, mul_comm]

/-- Symmetry of `secondZagrebWeight`. -/
theorem secondZagrebWeight_comm (x y : ℝ) : secondZagrebWeight x y = secondZagrebWeight y x :=
  mul_comm x y

/-- Symmetry of `somborWeight`. -/
theorem somborWeight_comm (x y : ℝ) : somborWeight x y = somborWeight y x := by
  rw [somborWeight_def, somborWeight_def, add_comm]

/-- Symmetry of `modifiedSomborWeight`. -/
theorem modifiedSomborWeight_comm (x y : ℝ) :
    modifiedSomborWeight x y = modifiedSomborWeight y x := by
  rw [modifiedSomborWeight_def, modifiedSomborWeight_def, add_comm]

/-! ### Diagonal evaluations -/

/-- Diagonal evaluation of the inverse sum indeg weight: $\phi_{ISI}(d, d) = d / 2$. -/
@[simp]
theorem isiWeight_self (d : ℝ) : isiWeight d d = d / 2 := by
  rw [isiWeight_def]
  by_cases hd : d = 0
  · subst hd; simp
  · have h2d : d + d = 2 * d := by ring
    rw [h2d]
    field_simp [hd]

/-- Diagonal evaluation of the adjacency weight: $\phi_A(d, d) = 1$. -/
@[simp]
theorem adjWeight_self (d : ℝ) : adjWeight d d = 1 := rfl

/-- Diagonal evaluation of the arithmetic-geometric weight for $d > 0$: $\phi_{AG}(d, d) = 1$. -/
@[simp]
theorem agWeight_self {d : ℝ} (hd : 0 < d) : agWeight d d = 1 := by
  rw [agWeight_def, Real.sqrt_mul_self hd.le]
  have hd0 : d ≠ 0 := hd.ne'
  field_simp [hd0]
  ring

/-- Diagonal evaluation of the geometric-arithmetic weight for $d > 0$: $\phi_{GA}(d, d) = 1$. -/
@[simp]
theorem gaWeight_self {d : ℝ} (hd : 0 < d) : gaWeight d d = 1 := by
  rw [gaWeight_def, Real.sqrt_mul_self hd.le]
  have hd0 : d ≠ 0 := hd.ne'
  field_simp [hd0]
  ring

/-- Diagonal evaluation of the first Zagreb weight: $\phi_{M_1}(d, d) = 2d$. -/
@[simp]
theorem firstZagrebWeight_self (d : ℝ) : firstZagrebWeight d d = 2 * d := by
  rw [firstZagrebWeight_def]
  ring

/-- Diagonal evaluation of the atom-bond connectivity weight for $d > 0$:
$\phi_{ABC}(d, d) = \sqrt{2d - 2} / d$. -/
@[simp]
theorem abcWeight_self {d : ℝ} (hd : 0 < d) : abcWeight d d = Real.sqrt (2 * d - 2) / d := by
  rw [abcWeight_def, show d + d - 2 = 2 * d - 2 by ring,
    Real.sqrt_div' _ (mul_nonneg hd.le hd.le), Real.sqrt_mul_self hd.le]

/-- Diagonal evaluation of the Randić weight for $d \ge 0$: $\phi_R(d, d) = 1 / d$. -/
theorem randicWeight_self {d : ℝ} (hd : 0 ≤ d) : randicWeight d d = 1 / d := by
  rw [randicWeight_def, Real.sqrt_mul_self hd]

/-- Diagonal evaluation of the second Zagreb weight: $\phi_{M_2}(d, d) = d^2$. -/
@[simp]
theorem secondZagrebWeight_self (d : ℝ) : secondZagrebWeight d d = d ^ 2 := by
  rw [secondZagrebWeight_def, sq]

/-- Diagonal evaluation of the Sombor weight for $d \ge 0$:
$\phi_S(d, d) = \sqrt{2}\, d$. -/
@[simp]
theorem somborWeight_self {d : ℝ} (hd : 0 ≤ d) : somborWeight d d = Real.sqrt 2 * d := by
  rw [somborWeight_def, show d ^ 2 + d ^ 2 = 2 * d ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd]

/-- Diagonal evaluation of the modified Sombor weight for $d \ge 0$:
$\phi_{MS}(d, d) = 1 / (\sqrt{2}\, d)$. -/
theorem modifiedSomborWeight_self {d : ℝ} (hd : 0 ≤ d) :
    modifiedSomborWeight d d = 1 / (Real.sqrt 2 * d) := by
  rw [modifiedSomborWeight_def, show d ^ 2 + d ^ 2 = 2 * d ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd]

/-! ### Positivity, nonnegativity, and algebraic interrelations -/

/-- Positivity of `isiWeight` on positive real arguments. -/
theorem isiWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < isiWeight x y := by
  rw [isiWeight_def]
  positivity

/-- Positivity of `adjWeight`. -/
theorem adjWeight_pos (x y : ℝ) : 0 < adjWeight x y := by
  rw [adjWeight_def]
  exact zero_lt_one

/-- Positivity of `agWeight` on positive real arguments. -/
theorem agWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < agWeight x y := by
  rw [agWeight_def]
  positivity

/-- Positivity of `gaWeight` on positive real arguments. -/
theorem gaWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gaWeight x y := by
  rw [gaWeight_def]
  positivity

/-- Positivity of `firstZagrebWeight` on positive real arguments. -/
theorem firstZagrebWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < firstZagrebWeight x y := by
  rw [firstZagrebWeight_def]
  positivity

/-- Positivity of `abcWeight` when $x, y > 0$ and $x + y > 2$. -/
theorem abcWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : 2 < x + y) :
    0 < abcWeight x y := by
  rw [abcWeight_def]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos hx hy))

/-- Positivity of `randicWeight` on positive real arguments. -/
theorem randicWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < randicWeight x y := by
  rw [randicWeight_def]
  positivity

/-- Positivity of `secondZagrebWeight` on positive real arguments. -/
theorem secondZagrebWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < secondZagrebWeight x y := by
  rw [secondZagrebWeight_def]
  positivity

/-- Positivity of `somborWeight` on positive real arguments. -/
theorem somborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < somborWeight x y := by
  rw [somborWeight_def]
  positivity

/-- Positivity of `modifiedSomborWeight` on positive real arguments. -/
theorem modifiedSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < modifiedSomborWeight x y := by
  rw [modifiedSomborWeight_def]
  positivity

/-- Unconditional nonnegativity of `abcWeight`. -/
theorem abcWeight_nonneg (x y : ℝ) : 0 ≤ abcWeight x y :=
  Real.sqrt_nonneg _

/-- Unconditional nonnegativity of `randicWeight`. -/
theorem randicWeight_nonneg (x y : ℝ) : 0 ≤ randicWeight x y :=
  div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- Unconditional nonnegativity of `somborWeight`. -/
theorem somborWeight_nonneg (x y : ℝ) : 0 ≤ somborWeight x y :=
  Real.sqrt_nonneg _

/-- Unconditional nonnegativity of `modifiedSomborWeight`. -/
theorem modifiedSomborWeight_nonneg (x y : ℝ) : 0 ≤ modifiedSomborWeight x y :=
  div_nonneg zero_le_one (Real.sqrt_nonneg _)

/-- On positive reals, `agWeight` and `gaWeight` are multiplicative inverses. -/
theorem agWeight_mul_gaWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    agWeight x y * gaWeight x y = 1 := by
  rw [agWeight_def, gaWeight_def]
  have hxy : 0 < x + y := by linarith
  have hsq : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
  field_simp [hxy.ne', hsq.ne']

/-- On positive reals, `somborWeight` and `modifiedSomborWeight` are multiplicative inverses. -/
theorem somborWeight_mul_modifiedSomborWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    somborWeight x y * modifiedSomborWeight x y = 1 := by
  rw [somborWeight_def, modifiedSomborWeight_def]
  have hsq : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by positivity
  field_simp [hsq.ne']

private lemma two_mul_sqrt_mul_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  have h1 : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, mul_assoc, ← Real.sqrt_mul hx] at h1
  linarith

/-- AM–GM lower bound $\phi_{AG}(x, y) \ge 1$ for $x, y > 0$. -/
theorem one_le_agWeight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 ≤ agWeight x y := by
  rw [agWeight_def, one_le_div (by positivity)]
  exact two_mul_sqrt_mul_le_add hx.le hy.le

/-- AM–GM upper bound $\phi_{GA}(x, y) \le 1$ for $x, y > 0$. -/
theorem gaWeight_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : gaWeight x y ≤ 1 := by
  rw [gaWeight_def, div_le_one (by linarith)]
  exact two_mul_sqrt_mul_le_add hx.le hy.le

/-- Equality $\phi_{AG}(x, y) = 1$ holds for $x, y > 0$ if and only if $x = y$. -/
theorem agWeight_eq_one_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    agWeight x y = 1 ↔ x = y := by
  constructor
  · intro h
    rw [agWeight_def, div_eq_one_iff_eq (by positivity)] at h
    have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 = 0 := by
      rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, mul_assoc, ← Real.sqrt_mul hx.le]
      linarith
    have hrt : Real.sqrt x = Real.sqrt y := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (Real.sqrt_inj hx.le hy.le).mp hrt
  · rintro rfl
    exact agWeight_self hx

/-- Equality $\phi_{GA}(x, y) = 1$ holds for $x, y > 0$ if and only if $x = y$. -/
theorem gaWeight_eq_one_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gaWeight x y = 1 ↔ x = y := by
  constructor
  · intro h
    have hag : agWeight x y = 1 := by
      have hmul := agWeight_mul_gaWeight hx hy
      rw [h, mul_one] at hmul
      exact hmul
    exact (agWeight_eq_one_iff hx hy).mp hag
  · rintro rfl
    exact gaWeight_self hx

/-- The inverse sum indeg weight is the quotient of the second and first Zagreb weights. -/
theorem isiWeight_eq_div_firstZagreb (x y : ℝ) :
    isiWeight x y = secondZagrebWeight x y / firstZagrebWeight x y := rfl

/-- AM–GM upper bound $\phi_{ISI}(x, y) \le \phi_{M_1}(x, y) / 4$ for $x, y > 0$. -/
theorem isiWeight_le_quarter_firstZagreb {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    isiWeight x y ≤ firstZagrebWeight x y / 4 := by
  rw [isiWeight_def, firstZagrebWeight_def, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [sq_nonneg (x - y)]

/-- Cauchy–Schwarz bound $\phi_{M_1}(x, y) \le \sqrt{2}\, \phi_S(x, y)$ for $x, y \ge 0$. -/
theorem firstZagrebWeight_le_sqrt_two_mul_somborWeight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    firstZagrebWeight x y ≤ Real.sqrt 2 * somborWeight x y := by
  rw [firstZagrebWeight_def, somborWeight_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.sqrt_sq (by linarith : 0 ≤ x + y)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - y)])

/-- For every $d > 0$, the diagonal $ABC$ weight satisfies $\phi_{ABC}(d, d) < 1$. -/
theorem abcWeight_self_lt_one {d : ℝ} (hd : 0 < d) : abcWeight d d < 1 := by
  rw [abcWeight_self hd, div_lt_one hd]
  by_cases h2 : 0 ≤ 2 * d - 2
  · have hsq : 2 * d - 2 < d ^ 2 := by nlinarith [sq_nonneg (d - 1)]
    calc
      Real.sqrt (2 * d - 2) < Real.sqrt (d ^ 2) := Real.sqrt_lt_sqrt h2 hsq
      _ = d := Real.sqrt_sq hd.le
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h2)]
    exact hd

/-! ### Diagonal integrality characterizations on $\mathbb{N}$ -/

/-- The diagonal adjacency weight $\phi_A(d, d)$ is always an integer. -/
theorem exists_int_adjWeight_self (d : ℕ) : ∃ k : ℤ, adjWeight d d = (k : ℝ) :=
  ⟨1, by simp⟩

/-- For $d \ge 1$, the diagonal $AG$ weight $\phi_{AG}(d, d)$ is an integer. -/
theorem exists_int_agWeight_self {d : ℕ} (hd : 1 ≤ d) : ∃ k : ℤ, agWeight d d = (k : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact ⟨1, by rw [agWeight_self hd']; norm_num⟩

/-- For $d \ge 1$, the diagonal $GA$ weight $\phi_{GA}(d, d)$ is an integer. -/
theorem exists_int_gaWeight_self {d : ℕ} (hd : 1 ≤ d) : ∃ k : ℤ, gaWeight d d = (k : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact ⟨1, by rw [gaWeight_self hd']; norm_num⟩

/-- The diagonal first Zagreb weight $\phi_{M_1}(d, d)$ is always an integer. -/
theorem exists_int_firstZagrebWeight_self (d : ℕ) :
    ∃ k : ℤ, firstZagrebWeight d d = (k : ℝ) :=
  ⟨2 * (d : ℤ), by simp⟩

/-- The diagonal second Zagreb weight $\phi_{M_2}(d, d)$ is always an integer. -/
theorem exists_int_secondZagrebWeight_self (d : ℕ) :
    ∃ k : ℤ, secondZagrebWeight d d = (k : ℝ) :=
  ⟨(d : ℤ) ^ 2, by simp⟩

/-- For $d \in \mathbb{N}$, $\phi_{ISI}(d, d) \in \mathbb{Z}$ if and only if $d$ is even. -/
theorem isiWeight_self_int_iff_even (d : ℕ) :
    (∃ k : ℤ, isiWeight d d = (k : ℝ)) ↔ Even d := by
  constructor
  · rintro ⟨k, hk⟩
    rw [isiWeight_self] at hk
    have hdk : (d : ℤ) = 2 * k := by
      have hreal : ((d : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    exact ⟨k.toNat, by omega⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [isiWeight_self]
    push_cast
    ring

/-- For $d \ge 1$, $\phi_R(d, d) \in \mathbb{Z}$ if and only if $d = 1$. -/
theorem randicWeight_self_int_iff_eq_one {d : ℕ} (hd : 1 ≤ d) :
    (∃ k : ℤ, randicWeight d d = (k : ℝ)) ↔ d = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rw [randicWeight_self (Nat.cast_nonneg d)] at hk
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hmul_real : ((k * (d : ℤ) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      have h1 : 1 = (k : ℝ) * (d : ℝ) := (div_eq_iff hdpos.ne').mp hk
      linarith
    have hmul : k * (d : ℤ) = 1 := by exact_mod_cast hmul_real
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have hk1 : (1 : ℤ) ≤ k := by nlinarith
    have hd_le : (d : ℤ) ≤ 1 := by nlinarith
    omega
  · rintro rfl
    refine ⟨1, ?_⟩
    rw [randicWeight_self (by norm_num)]
    norm_num

/-- For $d \ge 1$, the diagonal Sombor weight $\phi_S(d, d) = \sqrt{2}\, d$ is never an
integer. -/
theorem not_exists_int_somborWeight_self {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ k : ℤ, somborWeight d d = (k : ℝ) := by
  rintro ⟨k, hk⟩
  rw [somborWeight_self (Nat.cast_nonneg d)] at hk
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  have hrat : ((k / (d : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    exact (div_eq_iff hd0).mpr hk.symm
  exact irrational_sqrt_two ⟨k / (d : ℚ), hrat⟩

/-- For $d \ge 1$, the diagonal modified Sombor weight $\phi_{MS}(d, d) = 1 / (\sqrt{2}\, d)$
is never an integer. -/
theorem not_exists_int_modifiedSomborWeight_self {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ k : ℤ, modifiedSomborWeight d d = (k : ℝ) := by
  rintro ⟨k, hk⟩
  have hpos : 0 < modifiedSomborWeight d d := by
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact modifiedSomborWeight_pos hd' hd'
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [modifiedSomborWeight_self (Nat.cast_nonneg d)] at hk
  have hprod : Real.sqrt 2 * ((k : ℝ) * (d : ℝ)) = 1 := by
    have hsq : Real.sqrt 2 * (d : ℝ) ≠ 0 := mul_ne_zero (by positivity) hd0
    have h1 : (k : ℝ) * (Real.sqrt 2 * (d : ℝ)) = 1 := ((div_eq_iff hsq).mp hk).symm
    linarith
  have hrat : (((1 : ℚ) / ((k : ℚ) * (d : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    exact (div_eq_iff (mul_ne_zero hk0 hd0)).mpr hprod.symm
  exact irrational_sqrt_two ⟨(1 : ℚ) / ((k : ℚ) * (d : ℚ)), hrat⟩

/-- For $d \ge 1$, $\phi_{ABC}(d, d) \in \mathbb{Z}$ if and only if $d = 1$. -/
theorem abcWeight_self_int_iff_eq_one {d : ℕ} (hd : 1 ≤ d) :
    (∃ k : ℤ, abcWeight d d = (k : ℝ)) ↔ d = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hne
    have hd2 : 2 ≤ d := by omega
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have h2d : (2 : ℝ) < (d : ℝ) + (d : ℝ) := by
      have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hpos : 0 < abcWeight d d := abcWeight_pos hdpos hdpos h2d
    have hlt : abcWeight d d < 1 := abcWeight_self_lt_one hdpos
    rw [hk] at hpos hlt
    have hk_gt : (0 : ℤ) < k := by exact_mod_cast hpos
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast hlt
    omega
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [abcWeight_self (by norm_num)]
    norm_num

/-! ### Complete-graph degree-ratio comparisons for $n \ge 3$ -/

private lemma completeGraph_deg_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ (n : ℝ) - 2 ∧ 0 < (n : ℝ) - 2 ∧ 0 < (n : ℝ) - 1 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For $n \ge 3$, the complete-graph edge-deletion spectral threshold satisfies
$\sqrt{(n - 2)/(n - 1)} < 1$. -/
theorem sqrt_div_lt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) < 1 := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  have hlt : ((n : ℝ) - 2) / ((n : ℝ) - 1) < 1 := (div_lt_one hy).mpr (by linarith)
  calc
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (div_nonneg hx.le hy.le) hlt
    _ = 1 := Real.sqrt_one

/-- Exact complete-graph degree ratio for `isiWeight` when $n \ge 3$:
$\phi_{ISI}(n - 1, n - 1) / \phi_{ISI}(n - 2, n - 1) = (2n - 3)/(2n - 4)$. -/
theorem isiWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    isiWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / isiWeight ((n : ℝ) - 2) ((n : ℝ) - 1) =
      (2 * (n : ℝ) - 3) / (2 * (n : ℝ) - 4) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  have hden : 2 * (n : ℝ) - 4 ≠ 0 := by linarith
  rw [isiWeight_self, isiWeight_def, div_div_div_eq, div_eq_div_iff (by positivity) hden]
  ring

/-- For $n \ge 3$, the complete-graph degree ratio for `isiWeight` strictly exceeds $1$. -/
theorem one_lt_isiWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    1 < isiWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / isiWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, _⟩ := completeGraph_deg_bounds hn
  rw [isiWeight_completeGraph_ratio hn, one_lt_div (by linarith)]
  linarith

/-- Exact complete-graph degree ratio for `randicWeight` when $n \ge 3$:
$\phi_R(n - 1, n - 1) / \phi_R(n - 2, n - 1) = \sqrt{(n - 2)/(n - 1)}$. -/
theorem randicWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    randicWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / randicWeight ((n : ℝ) - 2) ((n : ℝ) - 1) =
      Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [randicWeight_self hy.le, randicWeight_def, one_div, one_div, inv_div_inv,
    Real.sqrt_div hx.le, Real.sqrt_mul hx.le]
  have hsy : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsq : Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) = (n : ℝ) - 1 :=
    Real.mul_self_sqrt hy.le
  rw [div_eq_div_iff hy.ne' hsy, mul_assoc, hsq]

/-- Exact complete-graph degree ratio for `adjWeight`: identically $1$. -/
theorem adjWeight_completeGraph_ratio (n : ℕ) :
    adjWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / adjWeight ((n : ℝ) - 2) ((n : ℝ) - 1) = 1 := by
  rw [adjWeight_self, adjWeight_def, div_one]

/-- The complete-graph degree ratio for `adjWeight` is at least $1$. -/
theorem one_le_adjWeight_completeGraph_ratio (n : ℕ) :
    1 ≤ adjWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / adjWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  rw [adjWeight_completeGraph_ratio]

/-- For $n \ge 3$, the complete-graph degree ratio for `gaWeight` is at least $1$. -/
theorem one_le_gaWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ gaWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / gaWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [gaWeight_self hy, one_le_div (gaWeight_pos hx hy)]
  exact gaWeight_le_one hx hy

/-- For $n \ge 3$, the complete-graph degree ratio for `firstZagrebWeight` is at least $1$. -/
theorem one_le_firstZagrebWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ firstZagrebWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
      firstZagrebWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [firstZagrebWeight_self, firstZagrebWeight_def, one_le_div (by linarith)]
  linarith

/-- For $n \ge 3$, the complete-graph degree ratio for `secondZagrebWeight` is at least $1$. -/
theorem one_le_secondZagrebWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ secondZagrebWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
      secondZagrebWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [secondZagrebWeight_self, secondZagrebWeight_def, one_le_div (mul_pos hx hy)]
  nlinarith

/-- For $n \ge 3$, the complete-graph degree ratio for `somborWeight` is at least $1$. -/
theorem one_le_somborWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ somborWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
      somborWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [somborWeight_def, somborWeight_def, one_le_div (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- For $n \ge 3$, the complete-graph degree ratio for `agWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_agWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      agWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / agWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [agWeight_self hy, agWeight_def, one_div_div, Real.sqrt_div hx.le, Real.sqrt_mul hx.le]
  have hsy : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hy
  have hsx : 0 < Real.sqrt ((n : ℝ) - 2) := Real.sqrt_pos.mpr hx
  have hsum : 0 < ((n : ℝ) - 2) + ((n : ℝ) - 1) := by linarith
  rw [div_lt_div_iff₀ hsy hsum]
  have hmul : Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) = (n : ℝ) - 1 :=
    Real.mul_self_sqrt hy.le
  nlinarith [mul_pos hsx (show 0 < 2 * ((n : ℝ) - 1) - (((n : ℝ) - 2) + ((n : ℝ) - 1)) by linarith)]

/-- For $n \ge 3$, the complete-graph degree ratio for `modifiedSomborWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_modifiedSomborWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      modifiedSomborWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
        modifiedSomborWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨_, hx, hy⟩ := completeGraph_deg_bounds hn
  rw [modifiedSomborWeight_def, modifiedSomborWeight_def, one_div, one_div, inv_div_inv,
    ← Real.sqrt_div (by positivity)]
  refine Real.sqrt_lt_sqrt (div_nonneg hx.le hy.le) ?_
  rw [div_lt_div_iff₀ hy (by positivity)]
  nlinarith [sq_nonneg (((n : ℝ) - 1) - ((n : ℝ) - 2))]

/-- For $n \ge 3$, the complete-graph degree ratio for `abcWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_abcWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      abcWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / abcWeight ((n : ℝ) - 2) ((n : ℝ) - 1) := by
  obtain ⟨hx1, hx, hy⟩ := completeGraph_deg_bounds hn
  have hnum1 : 0 < ((n : ℝ) - 1) + ((n : ℝ) - 1) - 2 := by linarith
  have hnum2 : 0 < ((n : ℝ) - 2) + ((n : ℝ) - 1) - 2 := by linarith
  have hden1 : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 1) := mul_pos hy hy
  have hden2 : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 1) := mul_pos hx hy
  rw [abcWeight_def, abcWeight_def, ← Real.sqrt_div (div_nonneg hnum1.le hden1.le)]
  refine Real.sqrt_lt_sqrt (div_nonneg hx.le hy.le) ?_
  have hfrac :
      (((n : ℝ) - 1) + ((n : ℝ) - 1) - 2) / (((n : ℝ) - 1) * ((n : ℝ) - 1)) /
        ((((n : ℝ) - 2) + ((n : ℝ) - 1) - 2) / (((n : ℝ) - 2) * ((n : ℝ) - 1))) =
      ((((n : ℝ) - 1) + ((n : ℝ) - 1) - 2) * ((n : ℝ) - 2)) /
        ((((n : ℝ) - 2) + ((n : ℝ) - 1) - 2) * ((n : ℝ) - 1)) := by
    field_simp [hx.ne', hy.ne', hnum2.ne']
  rw [hfrac, div_lt_div_iff₀ hy (mul_pos hnum2 hy)]
  nlinarith

/-- For $n \ge 3$, the complete-graph degree ratio for `isiWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_isiWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      isiWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / isiWeight ((n : ℝ) - 2) ((n : ℝ) - 1) :=
  (sqrt_div_lt_one_of_three_le hn).trans (one_lt_isiWeight_completeGraph_ratio hn)

/-- For $n \ge 3$, the complete-graph degree ratio for `adjWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_adjWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      adjWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / adjWeight ((n : ℝ) - 2) ((n : ℝ) - 1) :=
  (sqrt_div_lt_one_of_three_le hn).trans_le (one_le_adjWeight_completeGraph_ratio n)

/-- For $n \ge 3$, the complete-graph degree ratio for `gaWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_gaWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      gaWeight ((n : ℝ) - 1) ((n : ℝ) - 1) / gaWeight ((n : ℝ) - 2) ((n : ℝ) - 1) :=
  (sqrt_div_lt_one_of_three_le hn).trans_le (one_le_gaWeight_completeGraph_ratio hn)

/-- For $n \ge 3$, the complete-graph degree ratio for `firstZagrebWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_firstZagrebWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      firstZagrebWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
        firstZagrebWeight ((n : ℝ) - 2) ((n : ℝ) - 1) :=
  (sqrt_div_lt_one_of_three_le hn).trans_le (one_le_firstZagrebWeight_completeGraph_ratio hn)

/-- For $n \ge 3$, the complete-graph degree ratio for `secondZagrebWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_secondZagrebWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      secondZagrebWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
        secondZagrebWeight ((n : ℝ) - 2) ((n : ℝ) - 1) :=
  (sqrt_div_lt_one_of_three_le hn).trans_le (one_le_secondZagrebWeight_completeGraph_ratio hn)

/-- For $n \ge 3$, the complete-graph degree ratio for `somborWeight` strictly exceeds
$\sqrt{(n - 2)/(n - 1)}$. -/
theorem sqrt_div_lt_somborWeight_completeGraph_ratio {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) <
      somborWeight ((n : ℝ) - 1) ((n : ℝ) - 1) /
        somborWeight ((n : ℝ) - 2) ((n : ℝ) - 1) :=
  (sqrt_div_lt_one_of_three_le hn).trans_le (one_le_somborWeight_completeGraph_ratio hn)

end SimpleGraph
