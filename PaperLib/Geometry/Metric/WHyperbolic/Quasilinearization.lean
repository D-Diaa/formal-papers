/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.WHyperbolic.Models

/-!
# Berg--Nikolaev Quasilinearization and $\mathrm{CAT}(0)$ Uniform Convexity

This module (`PaperLib.Geometry.Metric.WHyperbolic.Quasilinearization`) develops Berg--Nikolaev
quasilinearization on pseudometric spaces (Berg--Nikolaev, *Geom. Dedicata* 133 (2008), 195--218)
and Leu\c{s}tean's quadratic uniform convexity modulus for $\mathrm{CAT}(0)$ geodesic spaces
(Leu\c{s}tean, *J. Math. Anal. Appl.* 325 (2007), 386--399):

- The Berg--Nikolaev quasilinearization
  $\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle =
  \frac{1}{2}(d(x, v)^2 + d(y, u)^2 - d(x, u)^2 - d(y, v)^2)$
  (`PaperLib.Metric.quasilinearization`), its complete algebraic calculus (diagonal identity, pair
  symmetry, left/right antisymmetry, degeneracy, Chasles additivity, and the three-point
  cosine-law formula), and its axiomatic uniqueness characterization
  (`PaperLib.Metric.eq_quasilinearization_of_axioms`,
  `PaperLib.Metric.existsUnique_quasilinearization_axioms`).
- Agreement with the inner product $\langle y - x, v - u \rangle_{\mathbb{R}}$ on real inner
  product spaces (`PaperLib.Metric.quasilinearization_eq_inner`).
- The $\mathrm{CAT}(0)$ Berg--Nikolaev Cauchy--Schwarz inequality
  (`PaperLib.Metric.quasilinearization_le_mul_dist`,
  `PaperLib.Metric.abs_quasilinearization_le_mul_dist`) deduced from Reshetnyak's quadruple
  inequality, quadratic geodesic expansion bounds along
  `PaperLib.Metric.WSpaceStructure.ofCATZeroSpace`
  (`PaperLib.Metric.dist_sq_combo_ofCATZeroSpace_le_sq_quasilinearization`,
  `PaperLib.Metric.dist_sq_combo_ofCATZeroSpace_le_quasilinearization`,
  `PaperLib.Metric.dist_sq_ofCATZeroSpace_le_add_two_mul_quasilinearization`), and Leu\c{s}tean's
  $\mathrm{CAT}(0)$ uniform convexity theorem with modulus $\eta(\varepsilon) = \varepsilon^2 / 8$
  (`PaperLib.Metric.dist_midpoint_ofCATZeroSpace_le_one_sub_sq_div_eight`).
- Concrete intended-domain positive and sharpness witnesses on the non-flat Lorentzian hyperboloid
  plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`
  (`PaperLib.Metric.exists_hyperboloid_quasilinearization_and_midpoint_le`) and on the $\ell^1$
  plane `WithLp 1 (ℝ × ℝ)`
  (`PaperLib.Metric.quasilinearization_gt_mul_dist_withLp_one_prod_real`).

## Main declarations

- `PaperLib.Metric.quasilinearization`, `PaperLib.Metric.quasilinearization_def`,
  `PaperLib.Metric.quasilinearization_self`, `PaperLib.Metric.quasilinearization_comm`,
  `PaperLib.Metric.quasilinearization_swap_left`,
  `PaperLib.Metric.quasilinearization_swap_right`,
  `PaperLib.Metric.quasilinearization_same_left`,
  `PaperLib.Metric.quasilinearization_same_right`,
  `PaperLib.Metric.quasilinearization_add_right`,
  `PaperLib.Metric.quasilinearization_add_left`,
  `PaperLib.Metric.quasilinearization_same_first`
- `PaperLib.Metric.eq_quasilinearization_of_axioms`,
  `PaperLib.Metric.existsUnique_quasilinearization_axioms`
- `PaperLib.Metric.quasilinearization_eq_inner`
- `PaperLib.Metric.quasilinearization_le_mul_dist`,
  `PaperLib.Metric.abs_quasilinearization_le_mul_dist`
- `PaperLib.Metric.dist_sq_combo_ofCATZeroSpace_le_sq_quasilinearization`,
  `PaperLib.Metric.dist_sq_combo_ofCATZeroSpace_le_quasilinearization`,
  `PaperLib.Metric.dist_sq_ofCATZeroSpace_le_add_two_mul_quasilinearization`,
  `PaperLib.Metric.dist_midpoint_ofCATZeroSpace_le_one_sub_sq_div_eight`
- `PaperLib.Metric.exists_hyperboloid_quasilinearization_and_midpoint_le`,
  `PaperLib.Metric.quasilinearization_gt_mul_dist_withLp_one_prod_real`
-/

public section
open PaperLib.Geometry.Hyperbolic

open Metric Set

namespace PaperLib.Metric

/-! ### Berg--Nikolaev Quasilinearization and Uniqueness Characterization -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The Berg--Nikolaev quasilinearization
$\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle =
\frac{1}{2}(d(x, v)^2 + d(y, u)^2 - d(x, u)^2 - d(y, v)^2)$ of two ordered pairs of points in a
pseudometric space. -/
noncomputable def quasilinearization (x y u v : X) : ℝ :=
  (1 / 2 : ℝ) * (dist x v ^ 2 + dist y u ^ 2 - dist x u ^ 2 - dist y v ^ 2)

/-- Definitional equality for `PaperLib.Metric.quasilinearization`. -/
theorem quasilinearization_def (x y u v : X) :
    quasilinearization x y u v =
      (1 / 2 : ℝ) * (dist x v ^ 2 + dist y u ^ 2 - dist x u ^ 2 - dist y v ^ 2) := by
  rfl

/-- Diagonal identity $\langle \overrightarrow{xy}, \overrightarrow{xy} \rangle = d(x, y)^2$. -/
@[simp, grind =]
theorem quasilinearization_self (x y : X) : quasilinearization x y x y = dist x y ^ 2 := by
  rw [quasilinearization_def, dist_comm y x, dist_self, dist_self]
  ring

/-- Pair symmetry $\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle =
\langle \overrightarrow{uv}, \overrightarrow{xy} \rangle$. -/
theorem quasilinearization_comm (x y u v : X) :
    quasilinearization x y u v = quasilinearization u v x y := by
  rw [quasilinearization_def, quasilinearization_def, dist_comm u y, dist_comm v x,
    dist_comm u x, dist_comm v y]
  ring

/-- Antisymmetry in the first pair:
$\langle \overrightarrow{yx}, \overrightarrow{uv} \rangle =
-\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle$. -/
theorem quasilinearization_swap_left (x y u v : X) :
    quasilinearization y x u v = -quasilinearization x y u v := by
  rw [quasilinearization_def, quasilinearization_def]
  ring

/-- Antisymmetry in the second pair:
$\langle \overrightarrow{xy}, \overrightarrow{vu} \rangle =
-\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle$. -/
theorem quasilinearization_swap_right (x y u v : X) :
    quasilinearization x y v u = -quasilinearization x y u v := by
  rw [quasilinearization_def, quasilinearization_def]
  ring

/-- Degeneracy in the first pair:
$\langle \overrightarrow{xx}, \overrightarrow{uv} \rangle = 0$. -/
@[simp, grind =]
theorem quasilinearization_same_left (x u v : X) : quasilinearization x x u v = 0 := by
  rw [quasilinearization_def]
  ring

/-- Degeneracy in the second pair:
$\langle \overrightarrow{xy}, \overrightarrow{uu} \rangle = 0$. -/
@[simp, grind =]
theorem quasilinearization_same_right (x y u : X) : quasilinearization x y u u = 0 := by
  rw [quasilinearization_def]
  ring

/-- Chasles additivity in the second pair:
$\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle +
\langle \overrightarrow{xy}, \overrightarrow{vw} \rangle =
\langle \overrightarrow{xy}, \overrightarrow{uw} \rangle$. -/
theorem quasilinearization_add_right (x y u v w : X) :
    quasilinearization x y u v + quasilinearization x y v w = quasilinearization x y u w := by
  rw [quasilinearization_def, quasilinearization_def, quasilinearization_def]
  ring

/-- Chasles additivity in the first pair:
$\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle +
\langle \overrightarrow{yz}, \overrightarrow{uv} \rangle =
\langle \overrightarrow{xz}, \overrightarrow{uv} \rangle$. -/
theorem quasilinearization_add_left (x y z u v : X) :
    quasilinearization x y u v + quasilinearization y z u v = quasilinearization x z u v := by
  rw [quasilinearization_def, quasilinearization_def, quasilinearization_def]
  ring

/-- Three-point cosine-law formula with shared initial point:
$\langle \overrightarrow{xy}, \overrightarrow{xz} \rangle =
\frac{1}{2}(d(x, y)^2 + d(x, z)^2 - d(y, z)^2)$. -/
theorem quasilinearization_same_first (x y z : X) :
    quasilinearization x y x z =
      (1 / 2 : ℝ) * (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2) := by
  rw [quasilinearization_def, dist_comm y x, dist_self]
  ring

/-- Berg--Nikolaev uniqueness characterization: any map $q : X^4 \to \mathbb{R}$ satisfying
$q(x, y, x, y) = d(x, y)^2$, pair symmetry, left-pair antisymmetry, and right-pair Chasles
additivity coincides with `PaperLib.Metric.quasilinearization`. -/
theorem eq_quasilinearization_of_axioms {q : X → X → X → X → ℝ}
    (hself : ∀ x y, q x y x y = dist x y ^ 2)
    (hcomm : ∀ x y u v, q x y u v = q u v x y)
    (hswap : ∀ x y u v, q x y u v = -q y x u v)
    (hadd : ∀ x y u v w, q x y u v + q x y v w = q x y u w) :
    q = quasilinearization := by
  have hthree (a b c : X) : 2 * q a b a c = dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
    have h1 : q a b a c + q a b c b = dist a b ^ 2 := (hadd a b a c b).trans (hself a b)
    have h2 : q a b a c + q b c a c = dist a c ^ 2 := by
      rw [← hcomm a c a b, ← hcomm a c b c]
      exact (hadd a c a b c).trans (hself a c)
    have h3 : q a b c b + q b c a c = dist b c ^ 2 := by
      have hcb : q b c b a = q a b c b := by
        rw [hcomm b c b a, hswap b a b c, hcomm a b c b, hswap c b a b, hcomm b c a b]
      rw [← hcb]
      exact (hadd b c b a c).trans (hself b c)
    linarith
  ext x y u v
  have hdec := hadd x y x u v
  have hxv := hthree x y v
  have hxu := hthree x y u
  rw [quasilinearization_def]
  linarith

/-- Existence and uniqueness of a real-valued function on $X^4$ satisfying the Berg--Nikolaev
quasilinearization axioms. -/
theorem existsUnique_quasilinearization_axioms :
    ∃! q : X → X → X → X → ℝ,
      (∀ x y, q x y x y = dist x y ^ 2) ∧
        (∀ x y u v, q x y u v = q u v x y) ∧
        (∀ x y u v, q x y u v = -q y x u v) ∧
        (∀ x y u v w, q x y u v + q x y v w = q x y u w) := by
  refine ⟨quasilinearization, ⟨quasilinearization_self, quasilinearization_comm,
    fun x y u v ↦ quasilinearization_swap_left y x u v, quasilinearization_add_right⟩,
    fun q ⟨hself, hcomm, hswap, hadd⟩ ↦ eq_quasilinearization_of_axioms hself hcomm hswap hadd⟩

end PseudoMetricSpace

/-! ### Agreement with the Real Inner Product -/

section InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, Berg--Nikolaev quasilinearization coincides with the inner
product $\langle y - x, v - u \rangle_{\mathbb{R}}$. -/
theorem quasilinearization_eq_inner (x y u v : E) :
    quasilinearization x y u v = inner ℝ (y - x) (v - u) := by
  have heq : (fun a b c d : E ↦ inner ℝ (b - a) (d - c)) = quasilinearization := by
    refine eq_quasilinearization_of_axioms ?_ ?_ ?_ ?_
    · intro a b
      rw [real_inner_self_eq_norm_sq, dist_eq_norm, norm_sub_rev]
    · intro a b c d
      exact real_inner_comm (d - c) (b - a)
    · intro a b c d
      rw [← inner_neg_left, neg_sub]
    · intro a b c d w
      rw [← inner_add_right, sub_add_sub_cancel']
  exact (congrFun (congrFun (congrFun (congrFun heq x) y) u) v).symm

end InnerProductSpace

/-! ### $\mathrm{CAT}(0)$ Cauchy--Schwarz, Quadratic Geodesic Bounds, and Uniform Convexity -/

section CATZeroPseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Berg--Nikolaev Cauchy--Schwarz inequality in a $\mathrm{CAT}(0)$ pseudometric space:
$\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle \le d(x, y)\, d(u, v)$. -/
theorem quasilinearization_le_mul_dist (x y u v : X) :
    quasilinearization x y u v ≤ dist x y * dist u v := by
  have h := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le x u y v
  rw [dist_comm u y] at h
  linarith [quasilinearization_def x y u v]

/-- Two-sided Berg--Nikolaev Cauchy--Schwarz inequality in a $\mathrm{CAT}(0)$ pseudometric space:
$|\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle| \le d(x, y)\, d(u, v)$. -/
theorem abs_quasilinearization_le_mul_dist (x y u v : X) :
    |quasilinearization x y u v| ≤ dist x y * dist u v := by
  rw [abs_le]
  refine ⟨?_, quasilinearization_le_mul_dist x y u v⟩
  have h := quasilinearization_le_mul_dist y x u v
  rw [quasilinearization_swap_left, dist_comm y x] at h
  linarith

end CATZeroPseudoMetricSpace

section CATZeroMetricSpace

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Sharp $\mathrm{CAT}(0)$ quadratic expansion along `WSpaceStructure.ofCATZeroSpace`:
$d(W(u, z, \beta), x)^2 \le \beta^2\, d(z, x)^2 +
2 \beta (1 - \beta)\, \langle \overrightarrow{xu}, \overrightarrow{xz} \rangle +
(1 - \beta)^2\, d(x, u)^2$ for $\beta \in [0, 1]$. -/
theorem dist_sq_combo_ofCATZeroSpace_le_sq_quasilinearization (x u z : X) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    dist ((WSpaceStructure.ofCATZeroSpace X).combo u z β) x ^ 2 ≤
      β ^ 2 * dist z x ^ 2 + 2 * β * (1 - β) * quasilinearization x u x z +
        (1 - β) ^ 2 * dist x u ^ 2 := by
  have h := WSpaceStructure.dist_sq_ofCATZeroSpace_le x u z hβ
  rw [dist_comm _ x, dist_comm z x, quasilinearization_same_first]
  linarith

/-- Geodesic combination inequality in a $\mathrm{CAT}(0)$ metric space expressed via
`PaperLib.Metric.quasilinearization`:
$d(W(u, z, \beta), x)^2 \le \beta\, d(z, x)^2 +
2 \beta (1 - \beta)\, \langle \overrightarrow{xu}, \overrightarrow{xz} \rangle +
(1 - \beta)^2\, d(x, u)^2$ for $\beta \in [0, 1]$. -/
theorem dist_sq_combo_ofCATZeroSpace_le_quasilinearization (x u z : X) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    dist ((WSpaceStructure.ofCATZeroSpace X).combo u z β) x ^ 2 ≤
      β * dist z x ^ 2 + 2 * β * (1 - β) * quasilinearization x u x z +
        (1 - β) ^ 2 * dist x u ^ 2 := by
  have h := dist_sq_combo_ofCATZeroSpace_le_sq_quasilinearization x u z hβ
  have hβ_le : β ^ 2 * dist z x ^ 2 ≤ β * dist z x ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2]) (sq_nonneg (dist z x))
  linarith

/-- Quadratic expansion of squared distance from an anchor $u$ along a $\mathrm{CAT}(0)$ geodesic
segment: $d(W(x, y, t), u)^2 \le d(x, u)^2 -
2 t\, \langle \overrightarrow{xu}, \overrightarrow{xy} \rangle + t^2\, d(x, y)^2$ for
$t \in [0, 1]$. -/
theorem dist_sq_ofCATZeroSpace_le_add_two_mul_quasilinearization (u x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist ((WSpaceStructure.ofCATZeroSpace X).combo x y t) u ^ 2 ≤
      dist x u ^ 2 - 2 * t * quasilinearization x u x y + t ^ 2 * dist x y ^ 2 := by
  calc dist ((WSpaceStructure.ofCATZeroSpace X).combo x y t) u ^ 2
      = dist u ((WSpaceStructure.ofCATZeroSpace X).combo x y t) ^ 2 := by rw [dist_comm]
    _ ≤ (1 - t) * dist u x ^ 2 + t * dist u y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
        WSpaceStructure.dist_sq_ofCATZeroSpace_le u x y ht
    _ = dist x u ^ 2 - 2 * t * quasilinearization x u x y + t ^ 2 * dist x y ^ 2 := by
        rw [dist_comm u x, quasilinearization_same_first]
        ring

/-- Leu\c{s}tean's $\mathrm{CAT}(0)$ uniform convexity theorem with quadratic modulus
$\eta(\varepsilon) = \varepsilon^2 / 8$: whenever $r > 0$, $\varepsilon \in (0, 2]$,
$d(a, x) \le r$, $d(a, y) \le r$, and $d(x, y) \ge \varepsilon r$, the geodesic midpoint
satisfies $d(a, W(x, y, 1 / 2)) \le (1 - \varepsilon^2 / 8) r$. -/
theorem dist_midpoint_ofCATZeroSpace_le_one_sub_sq_div_eight (a x y : X) {r ε : ℝ}
    (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 2) (hax : dist a x ≤ r) (hay : dist a y ≤ r)
    (hxy : ε * r ≤ dist x y) :
    dist a ((WSpaceStructure.ofCATZeroSpace X).combo x y (1 / 2)) ≤ (1 - ε ^ 2 / 8) * r := by
  set m := (WSpaceStructure.ofCATZeroSpace X).combo x y (1 / 2)
  have hmid := WSpaceStructure.dist_sq_midpoint_ofCATZeroSpace_le a x y
  have hax2 : dist a x ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := a) (y := x)]
  have hay2 : dist a y ^ 2 ≤ r ^ 2 := by nlinarith [dist_nonneg (x := a) (y := y)]
  have hxy2 : (ε * r) ^ 2 ≤ dist x y ^ 2 := by nlinarith [mul_pos hε.1 hr]
  have hsq : dist a m ^ 2 ≤ ((1 - ε ^ 2 / 8) * r) ^ 2 := by
    have h4 : 0 ≤ (ε ^ 2 * r) ^ 2 / 64 := by positivity
    linarith
  have hrhs : 0 ≤ (1 - ε ^ 2 / 8) * r := by
    have hε2 : ε ^ 2 ≤ 4 := by nlinarith [hε.1, hε.2]
    exact mul_nonneg (by linarith) hr.le
  nlinarith [dist_nonneg (x := a) (y := m), sq_nonneg (dist a m - (1 - ε ^ 2 / 8) * r)]

end CATZeroMetricSpace

/-! ### Positive Non-Flat and $\ell^1$ Sharpness Witnesses -/

section Witnesses

private lemma mem_hyperboloid_five_four_zero :
    ((5 / 3 : ℝ), WithLp.toLp 2 ![(4 / 3 : ℝ), 0]) ∈
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  norm_num

private lemma mem_hyperboloid_five_zero_four :
    ((5 / 3 : ℝ), WithLp.toLp 2 ![(0 : ℝ), 4 / 3]) ∈
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  norm_num

/-- Non-flat intended-domain witness on the $2$-dimensional hyperbolic space
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`: there exist pairwise distinct points
$a, x, y$ with $d(a, x) = d(a, y) > 0$ and $d(a, x) < d(x, y) < 2\, d(a, x)$ witnessing both the
Berg--Nikolaev Cauchy--Schwarz inequality and Leu\c{s}tean's uniform convexity bound
$d(a, W(x, y, 1 / 2)) \le (7 / 8)\, d(a, x)$. -/
theorem exists_hyperboloid_quasilinearization_and_midpoint_le :
    ∃ a x y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)),
      a ≠ x ∧ a ≠ y ∧ x ≠ y ∧
        0 < dist a x ∧ dist a y = dist a x ∧
        dist a x < dist x y ∧ dist x y < 2 * dist a x ∧
        |quasilinearization a x a y| ≤ dist a x * dist a y ∧
        dist a ((WSpaceStructure.ofCATZeroSpace
          (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))).combo x y (1 / 2)) ≤
            (7 / 8 : ℝ) * dist a x := by
  let a : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.origin
  let x : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid ⟨(5 / 3, WithLp.toLp 2 ![4 / 3, 0]),
      mem_hyperboloid_five_four_zero⟩
  let y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.ofHyperboloid ⟨(5 / 3, WithLp.toLp 2 ![0, 4 / 3]),
      mem_hyperboloid_five_zero_four⟩
  have hcosh_ax : Real.cosh (dist a x) = 5 / 3 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    rfl
  have hcosh_ay : Real.cosh (dist a y) = 5 / 3 := by
    rw [HyperboloidSpace.cosh_dist_origin_left]
    rfl
  have hcosh_xy : Real.cosh (dist x y) = 25 / 9 := by
    rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [x, y, HyperboloidSpace.toHyperboloid_ofHyperboloid, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial]
    norm_num
  have hax_pos : 0 < dist a x := by
    by_contra! hle
    have h0 : dist a x = 0 := le_antisymm hle dist_nonneg
    rw [h0, Real.cosh_zero] at hcosh_ax
    norm_num at hcosh_ax
  have hay_eq : dist a y = dist a x :=
    Real.cosh_injOn dist_nonneg dist_nonneg (hcosh_ay.trans hcosh_ax.symm)
  have hlt_xy : dist a x < dist x y := by
    by_contra! hle
    have hcosh_le : Real.cosh (dist x y) ≤ Real.cosh (dist a x) :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    linarith
  have hxy_lt_two : dist x y < 2 * dist a x := by
    have hcosh_two : Real.cosh (2 * dist a x) = 41 / 9 := by
      have h2 := Real.cosh_two_mul (dist a x)
      have hsh := Real.cosh_sq_sub_sinh_sq (dist a x)
      rw [hcosh_ax] at h2 hsh
      linarith
    by_contra! hle
    have hcosh_le : Real.cosh (2 * dist a x) ≤ Real.cosh (dist x y) :=
      Real.cosh_le_cosh.2 (by
        rwa [abs_of_nonneg (by positivity), abs_of_nonneg dist_nonneg])
    linarith
  have hmid : dist a ((WSpaceStructure.ofCATZeroSpace
      (HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))).combo x y (1 / 2)) ≤
        (7 / 8 : ℝ) * dist a x := by
    have h := dist_midpoint_ofCATZeroSpace_le_one_sub_sq_div_eight a x y hax_pos
      (ε := 1) ⟨by norm_num, by norm_num⟩ le_rfl hay_eq.le (by linarith)
    linarith
  refine ⟨a, x, y, ?_, ?_, ?_, hax_pos, hay_eq, hlt_xy, hxy_lt_two,
    abs_quasilinearization_le_mul_dist a x a y, hmid⟩
  · exact dist_pos.1 hax_pos
  · exact dist_pos.1 (hay_eq.symm ▸ hax_pos)
  · exact dist_pos.1 (hax_pos.trans hlt_xy)

/-- Sharpness of the $\mathrm{CAT}(0)$ hypothesis in
`PaperLib.Metric.quasilinearization_le_mul_dist`: in the $\ell^1$ plane `WithLp 1 (ℝ × ℝ)`, the
points $x = (0, 0)$, $y = (1, 0)$, $u = (0, 1)$, and $v = (1, 1)$ satisfy
$\langle \overrightarrow{xy}, \overrightarrow{uv} \rangle = 3 > 1 = d(x, y)\, d(u, v)$. -/
theorem quasilinearization_gt_mul_dist_withLp_one_prod_real :
    let x : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0, 0)
    let y : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 0)
    let u : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0, 1)
    let v : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 1)
    quasilinearization x y u v = 3 ∧ dist x y * dist u v = 1 ∧
      dist x y * dist u v < quasilinearization x y u v := by
  intro x y u v
  have hd (p q : WithLp 1 (ℝ × ℝ)) : dist p q = |p.fst - q.fst| + |p.snd - q.snd| := by
    simpa [Real.dist_eq] using WithLp.prod_dist_eq_add (p := 1) (by norm_num) p q
  have hq : quasilinearization x y u v = 3 := by
    rw [quasilinearization_def, hd, hd, hd, hd]
    simp [x, y, u, v]
    norm_num
  have hm : dist x y * dist u v = 1 := by
    rw [hd, hd]
    simp [x, y, u, v]
  exact ⟨hq, hm, by linarith⟩

end Witnesses

end PaperLib.Metric
