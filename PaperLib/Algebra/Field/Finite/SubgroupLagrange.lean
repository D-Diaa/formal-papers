module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Vanishing and Lagrange Basis Polynomials on Finite Multiplicative Subgroups

This module develops the theory of vanishing polynomials, univariate Lagrange basis polynomials,
first-moment interpolation, and bivariate Lagrange kernels on a finite multiplicative subgroup
`H : Subgroup Fˣ` of the unit group of a field `F`, under standard Lean axioms.

## Main definitions

- `Field.SubgroupLagrange.subgroupNodes`: the finite set of nodes in `Fˣ` belonging to `H`.
- `Field.SubgroupLagrange.vanishingPoly`: the subgroup vanishing polynomial
  $Z_H(X) = X^{|H|} - 1$.
- `Field.SubgroupLagrange.subgroupLagrangeBasis`: the univariate Lagrange basis polynomial
  $\Delta_h(X)$ for $h \in H$.
- `Field.SubgroupLagrange.subgroupBivariateLagrange`: the off-diagonal rational form of the
  bivariate Lagrange kernel $\Lambda_H(x, y) = \frac{Z_H(x) y - x Z_H(y)}{|H| (x - y)}$.

## Main results

- `Field.SubgroupLagrange.nodal_subgroupNodes_eq_vanishingPoly`: identifies the nodal polynomial
  on `H` with $Z_H(X) = X^{|H|} - 1$.
- `Field.SubgroupLagrange.card_subgroup_cast_ne_zero`: proves `(|H| : F) ≠ 0` in any field `F`
  containing a finite subgroup `H ≤ Fˣ`.
- `Field.SubgroupLagrange.subgroupLagrangeBasis_eq_vanishingPoly_div` and
  `Field.SubgroupLagrange.mul_X_sub_C_subgroupLagrangeBasis`: closed-form factorization of
  $\Delta_h(X)$ in terms of $Z_H(X)$.
- `Field.SubgroupLagrange.sum_C_mul_subgroupLagrangeBasis_eq_X`: first-moment Lagrange interpolation
  $\sum_{h \in H} h \cdot \Delta_h(X) = X$ when `1 < Fintype.card H`.
- `Field.SubgroupLagrange.subgroupBivariateLagrange_eq_sum_subgroupLagrangeBasis_mul`: proves
  $\Lambda_H(x, y) = \sum_{h \in H} \Delta_h(x) \Delta_h(y)$ for all $x \neq y$ in `F`.
-/

public section

namespace Field.SubgroupLagrange

open Finset Polynomial

section SubgroupVanishing

variable {F : Type*} [Field F]

/-- The finite set of elements in `Fˣ` belonging to a finite multiplicative subgroup
$H \le F^\times$. -/
@[expose] noncomputable def subgroupNodes (H : Subgroup Fˣ) [Fintype H] : Finset Fˣ :=
  (H : Set Fˣ).toFinset

/-- Definitional characterization of `subgroupNodes`. -/
theorem subgroupNodes_def (H : Subgroup Fˣ) [Fintype H] :
    subgroupNodes H = (H : Set Fˣ).toFinset :=
  rfl

/-- Membership in `subgroupNodes H` is equivalent to membership in `H`. -/
@[simp]
theorem mem_subgroupNodes {H : Subgroup Fˣ} [Fintype H] {h : Fˣ} :
    h ∈ subgroupNodes H ↔ h ∈ H :=
  Set.mem_toFinset

variable (H : Subgroup Fˣ) [Fintype H]

/-- The cardinality of `subgroupNodes H` equals `Fintype.card H`. -/
@[simp]
theorem card_subgroupNodes : #(subgroupNodes H) = Fintype.card H :=
  Set.toFinset_card (H : Set Fˣ)

/-- Every multiplicative subgroup node set is nonempty (it contains `1`). -/
theorem nonempty_subgroupNodes : (subgroupNodes H).Nonempty :=
  ⟨1, mem_subgroupNodes.mpr H.one_mem⟩

/-- The coercion `Fˣ → F` is injective on `subgroupNodes H`. -/
theorem injOn_coe_subgroupNodes : Set.InjOn ((↑) : Fˣ → F) (subgroupNodes H) :=
  Units.val_injective.injOn

/-- Every element $h \in H$ of a finite subgroup $H \le F^\times$ satisfies $h^{|H|} = 1$ in
$F$. -/
theorem pow_card_eq_one_of_mem {h : Fˣ} (hh : h ∈ H) :
    (h : F) ^ Fintype.card H = 1 := by
  have hunit : (⟨h, hh⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
  have hval : (((⟨h, hh⟩ : H) ^ Fintype.card H : H) : Fˣ) = (1 : Fˣ) :=
    congrArg Subtype.val hunit
  rw [Subgroup.coe_pow] at hval
  have hcoe : ((h ^ Fintype.card H : Fˣ) : F) = ((1 : Fˣ) : F) :=
    congrArg Units.val hval
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hcoe

/-- The vanishing polynomial $Z_H(X) = X^{|H|} - 1 \in F[X]$ of a finite multiplicative
subgroup $H \le F^\times$. -/
@[expose] noncomputable def vanishingPoly : F[X] :=
  X ^ Fintype.card H - 1

/-- Definitional characterization of `vanishingPoly`. -/
theorem vanishingPoly_def : vanishingPoly H = X ^ Fintype.card H - 1 :=
  rfl

/-- The nodal polynomial $\prod_{h \in H} (X - h)$ of $H$ equals the vanishing polynomial
$Z_H(X) = X^{|H|} - 1$. -/
@[simp]
theorem nodal_subgroupNodes_eq_vanishingPoly :
    Lagrange.nodal (subgroupNodes H) ((↑) : Fˣ → F) = vanishingPoly H :=
  Lagrange.nodal_subgroup_eq_X_pow_card_sub_one H

/-- Evaluation of the vanishing polynomial $Z_H(X)$ at $x \in F$. -/
@[simp]
theorem eval_vanishingPoly (x : F) :
    (vanishingPoly H).eval x = x ^ Fintype.card H - 1 := by
  simp [vanishingPoly]

/-- The evaluation of $Z_H(X)$ factors over all elements of $H$ as $\prod_{h \in H} (x - h)$. -/
theorem eval_vanishingPoly_eq_prod (x : F) :
    (vanishingPoly H).eval x = ∏ h ∈ subgroupNodes H, (x - (h : F)) := by
  rw [← nodal_subgroupNodes_eq_vanishingPoly, Lagrange.eval_nodal]

/-- The vanishing polynomial $Z_H(X)$ vanishes at every element $h \in H$. -/
theorem eval_vanishingPoly_of_mem {h : Fˣ} (hh : h ∈ H) :
    (vanishingPoly H).eval (h : F) = 0 := by
  rw [eval_vanishingPoly, pow_card_eq_one_of_mem H hh, sub_self]

/-- An element $x \in F$ is a root of $Z_H(X)$ if and only if $x$ belongs to the subgroup $H$. -/
theorem eval_vanishingPoly_eq_zero_iff (x : F) :
    (vanishingPoly H).eval x = 0 ↔ ∃ h ∈ H, (h : F) = x := by
  rw [eval_vanishingPoly_eq_prod, Finset.prod_eq_zero_iff]
  simp only [mem_subgroupNodes, sub_eq_zero]
  exact ⟨fun ⟨h, hh, hxh⟩ ↦ ⟨h, hh, hxh.symm⟩, fun ⟨h, hh, hxh⟩ ↦ ⟨h, hh, hxh.symm⟩⟩

/-- Formal derivative of the subgroup vanishing polynomial:
$Z_H'(X) = |H| \cdot X^{|H| - 1}$. -/
theorem derivative_vanishingPoly :
    (vanishingPoly H).derivative = C (Fintype.card H : F) * X ^ (Fintype.card H - 1) := by
  rw [vanishingPoly, derivative_sub, derivative_one, sub_zero, derivative_X_pow]

/-- At any element $h \in H$, the derivative $Z_H'(h)$ evaluates to $|H| \cdot h^{-1} = |H| / h$
because $h^{|H|} = 1$. -/
theorem eval_derivative_vanishingPoly_of_mem {h : Fˣ} (hh : h ∈ H) :
    (vanishingPoly H).derivative.eval (h : F) = (Fintype.card H : F) / (h : F) := by
  rw [derivative_vanishingPoly, eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_inv]
  congr 1
  have hpos : 1 ≤ Fintype.card H := Fintype.card_pos
  apply mul_right_cancel₀ h.ne_zero
  rw [inv_mul_cancel₀ h.ne_zero, ← pow_succ, Nat.sub_add_cancel hpos,
    pow_card_eq_one_of_mem H hh]

/-- In any field $F$, the cardinality $|H|$ of a finite multiplicative subgroup $H \le F^\times$
is nonzero in $F$. -/
theorem card_subgroup_cast_ne_zero :
    (Fintype.card H : F) ≠ 0 := by
  classical
  have h1 : (1 : Fˣ) ∈ subgroupNodes H := mem_subgroupNodes.mpr H.one_mem
  have hnw : Lagrange.nodalWeight (subgroupNodes H) ((↑) : Fˣ → F) 1 ≠ 0 :=
    Lagrange.nodalWeight_ne_zero (injOn_coe_subgroupNodes H) h1
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal h1, nodal_subgroupNodes_eq_vanishingPoly,
    eval_derivative_vanishingPoly_of_mem H H.one_mem, Units.val_one, div_one] at hnw
  intro h0
  exact hnw (by simp [h0])

end SubgroupVanishing

section SubgroupLagrangeBasis

variable {F : Type*} [Field F] (H : Subgroup Fˣ) [Fintype H]

/-- The nodal weight $\prod_{m \in H \setminus \{h\}} (h - m)^{-1}$ on a multiplicative subgroup
$H \le F^\times$ has the closed form $h / |H|$. -/
theorem nodalWeight_subgroupNodes [DecidableEq Fˣ] {h : Fˣ} (hh : h ∈ H) :
    Lagrange.nodalWeight (subgroupNodes H) ((↑) : Fˣ → F) h =
      (h : F) / (Fintype.card H : F) := by
  have hmem : h ∈ subgroupNodes H := mem_subgroupNodes.mpr hh
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hmem, nodal_subgroupNodes_eq_vanishingPoly,
    eval_derivative_vanishingPoly_of_mem H hh, inv_div]

/-- The Lagrange basis polynomial $\Delta_h(X)$ associated to node $h \in H$ on a finite
multiplicative subgroup $H \le F^\times$:
$$\Delta_h(X) = \prod_{m \in H,\, m \neq h} \frac{X - m}{h - m}.$$ -/
@[expose] noncomputable def subgroupLagrangeBasis (h : Fˣ) : F[X] := by
  classical
  exact Lagrange.basis (subgroupNodes H) ((↑) : Fˣ → F) h

/-- Definitional characterization of `subgroupLagrangeBasis`. -/
theorem subgroupLagrangeBasis_def [DecidableEq Fˣ] (h : Fˣ) :
    subgroupLagrangeBasis H h = Lagrange.basis (subgroupNodes H) ((↑) : Fˣ → F) h := by
  dsimp only [subgroupLagrangeBasis]
  congr

/-- Evaluation of $\Delta_h(X)$ at its own node $h \in H$ is $1$. -/
@[simp]
theorem eval_subgroupLagrangeBasis_self {h : Fˣ} (hh : h ∈ H) :
    (subgroupLagrangeBasis H h).eval (h : F) = 1 := by
  classical
  rw [subgroupLagrangeBasis_def]
  exact Lagrange.eval_basis_self (injOn_coe_subgroupNodes H) (mem_subgroupNodes.mpr hh)

/-- Evaluation of $\Delta_h(X)$ at another node $m \in H$ with $m \neq h$ is $0$. -/
theorem eval_subgroupLagrangeBasis_of_ne {h m : Fˣ} (hhm : h ≠ m) (hm : m ∈ H) :
    (subgroupLagrangeBasis H h).eval (m : F) = 0 := by
  classical
  rw [subgroupLagrangeBasis_def]
  exact Lagrange.eval_basis_of_ne hhm (mem_subgroupNodes.mpr hm)

/-- Partition of unity for the subgroup Lagrange basis polynomials:
$\sum_{h \in H} \Delta_h(X) = 1$. -/
@[simp]
theorem sum_subgroupLagrangeBasis :
    ∑ h ∈ subgroupNodes H, subgroupLagrangeBasis H h = 1 := by
  classical
  simp_rw [subgroupLagrangeBasis_def]
  exact Lagrange.sum_basis (injOn_coe_subgroupNodes H) (nonempty_subgroupNodes H)

/-- Pointwise partition of unity for the subgroup Lagrange basis polynomials:
$\sum_{h \in H} \Delta_h(x) = 1$. -/
@[simp]
theorem sum_eval_subgroupLagrangeBasis (x : F) :
    ∑ h ∈ subgroupNodes H, (subgroupLagrangeBasis H h).eval x = 1 := by
  rw [← eval_finsetSum, sum_subgroupLagrangeBasis, eval_one]

/-- Closed-form polynomial factorization of the subgroup Lagrange basis polynomial:
$$\Delta_h(X) = \frac{h}{|H|} \cdot \frac{X^{|H|} - 1}{X - h}.$$ -/
theorem subgroupLagrangeBasis_eq_vanishingPoly_div {h : Fˣ} (hh : h ∈ H) :
    subgroupLagrangeBasis H h =
      C ((h : F) / (Fintype.card H : F)) * (vanishingPoly H / (X - C (h : F))) := by
  classical
  rw [subgroupLagrangeBasis_def,
    Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_subgroupNodes.mpr hh),
    nodalWeight_subgroupNodes H hh, nodal_subgroupNodes_eq_vanishingPoly]

/-- Cleared-denominator polynomial identity for the subgroup Lagrange basis polynomial:
$$(X - h) \cdot \Delta_h(X) = \frac{h}{|H|} \cdot (X^{|H|} - 1).$$ -/
theorem mul_X_sub_C_subgroupLagrangeBasis {h : Fˣ} (hh : h ∈ H) :
    (X - C (h : F)) * subgroupLagrangeBasis H h =
      C ((h : F) / (Fintype.card H : F)) * vanishingPoly H := by
  classical
  have hmem : h ∈ subgroupNodes H := mem_subgroupNodes.mpr hh
  rw [subgroupLagrangeBasis_eq_vanishingPoly_div H hh, ← mul_assoc, mul_comm (X -
    C (h : F)), mul_assoc]
  congr 1
  rw [← nodal_subgroupNodes_eq_vanishingPoly, ← Lagrange.nodal_erase_eq_nodal_div hmem,
    ← Lagrange.nodal_eq_mul_nodal_erase hmem]

/-- Cleared-denominator evaluation identity for $\Delta_h(x)$ valid at every point $x \in F$
(including $x = h$):
$$(x - h) \cdot \Delta_h(x) = \frac{h}{|H|} \cdot (x^{|H|} - 1).$$ -/
theorem sub_mul_eval_subgroupLagrangeBasis {h : Fˣ} (hh : h ∈ H) (x : F) :
    (x - (h : F)) * (subgroupLagrangeBasis H h).eval x =
      ((h : F) / (Fintype.card H : F)) * (x ^ Fintype.card H - 1) := by
  have hpoly := congrArg (Polynomial.eval x) (mul_X_sub_C_subgroupLagrangeBasis H hh)
  simpa [eval_mul, eval_sub, eval_X, eval_C, eval_vanishingPoly] using hpoly

/-- Closed-form point evaluation of the subgroup Lagrange basis polynomial for $x \neq h$:
$$\Delta_h(x) = \frac{h}{|H|} \cdot \frac{x^{|H|} - 1}{x - h}.$$ -/
theorem eval_subgroupLagrangeBasis_eq_of_ne {h : Fˣ} (hh : h ∈ H) {x : F} (hx : x ≠ (h : F)) :
    (subgroupLagrangeBasis H h).eval x =
      ((h : F) / (Fintype.card H : F)) * ((x ^ Fintype.card H - 1) / (x - (h : F))) := by
  classical
  rw [subgroupLagrangeBasis_def, Lagrange.eval_basis_not_at_node (mem_subgroupNodes.mpr hh) hx,
    nodal_subgroupNodes_eq_vanishingPoly, eval_vanishingPoly, nodalWeight_subgroupNodes H hh,
    div_eq_mul_inv (x ^ Fintype.card H - 1), mul_left_comm]

/-- First-moment Lagrange interpolation identity in $F[X]$: when $|H| > 1$,
$$\sum_{h \in H} h \cdot \Delta_h(X) = X.$$ -/
theorem sum_C_mul_subgroupLagrangeBasis_eq_X (hcard : 1 < Fintype.card H) :
    ∑ h ∈ subgroupNodes H, C (h : F) * subgroupLagrangeBasis H h = X := by
  classical
  have hdeg : (X : F[X]).degree < #(subgroupNodes H) := by
    rw [degree_X, card_subgroupNodes]
    exact WithBot.coe_lt_coe.mpr hcard
  have hinterp := Lagrange.eq_interpolate (injOn_coe_subgroupNodes H) hdeg
  simp_rw [subgroupLagrangeBasis_def]
  simpa [Lagrange.interpolate_apply] using hinterp.symm

/-- First-moment Lagrange interpolation identity evaluated at any $x \in F$ when $|H| > 1$:
$$\sum_{h \in H} h \cdot \Delta_h(x) = x.$$ -/
theorem sum_coe_mul_eval_subgroupLagrangeBasis (hcard : 1 < Fintype.card H) (x : F) :
    ∑ h ∈ subgroupNodes H, (h : F) * (subgroupLagrangeBasis H h).eval x = x := by
  have hpoly := congrArg (Polynomial.eval x) (sum_C_mul_subgroupLagrangeBasis_eq_X H hcard)
  simpa [eval_finsetSum, eval_mul, eval_C, eval_X] using hpoly

/-- When $|H| = 1$, the subgroup $H = \{1\}$ satisfies
$\sum_{h \in H} h \cdot \Delta_h(x) = 1$. -/
theorem sum_coe_mul_eval_subgroupLagrangeBasis_of_card_eq_one (hcard : Fintype.card H = 1) (x : F) :
    ∑ h ∈ subgroupNodes H, (h : F) * (subgroupLagrangeBasis H h).eval x = 1 := by
  have hsub : subgroupNodes H = {1} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_subgroupNodes.mpr H.one_mem, fun h hh ↦ ?_⟩
    have hcard' : #(subgroupNodes H) = 1 := by rw [card_subgroupNodes, hcard]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard'
    have h1 : (1 : Fˣ) ∈ subgroupNodes H := mem_subgroupNodes.mpr H.one_mem
    rw [ha] at hh h1
    rw [Finset.mem_singleton.mp hh, Finset.mem_singleton.mp h1]
  rw [hsub, Finset.sum_singleton, Units.val_one, one_mul]
  classical
  rw [subgroupLagrangeBasis_def, hsub, Lagrange.basis_singleton, eval_one]

end SubgroupLagrangeBasis

section BivariateLagrange

variable {F : Type*} [Field F] (H : Subgroup Fˣ) [Fintype H]

/-- The off-diagonal rational form of the bivariate Lagrange kernel $\Lambda_H(x, y)$ at
$(x, y) \in F^2$:
$$\Lambda_H(x, y) :=
  \frac{Z_H(x) \cdot y - x \cdot Z_H(y)}{|H| \cdot (x - y)}.$$
For $x \neq y$, this agrees with the bivariate kernel $\sum_{h \in H} \Delta_h(x) \Delta_h(y)$
(see `subgroupBivariateLagrange_eq_sum_subgroupLagrangeBasis_mul`); on the diagonal $x = y$,
the division evaluates to $0$. -/
@[expose] noncomputable def subgroupBivariateLagrange (x y : F) : F :=
  ((vanishingPoly H).eval x * y - x * (vanishingPoly H).eval y) /
    ((Fintype.card H : F) * (x - y))

/-- Definitional characterization of `subgroupBivariateLagrange`. -/
theorem subgroupBivariateLagrange_def (x y : F) :
    subgroupBivariateLagrange H x y =
      ((vanishingPoly H).eval x * y - x * (vanishingPoly H).eval y) /
        ((Fintype.card H : F) * (x - y)) :=
  rfl

/-- Symmetry of the bivariate Lagrange kernel: $\Lambda_H(x, y) = \Lambda_H(y, x)$. -/
theorem subgroupBivariateLagrange_symm (x y : F) :
    subgroupBivariateLagrange H x y = subgroupBivariateLagrange H y x := by
  simp only [subgroupBivariateLagrange]
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

/-- At any subgroup node $x = h \in H$ and $y \neq h$, $\Lambda_H(h, y)$ evaluates to the
univariate Lagrange basis polynomial $\Delta_h(y)$. -/
theorem subgroupBivariateLagrange_coe_left {h : Fˣ} (hh : h ∈ H) {y : F} (hy : y ≠ (h : F)) :
    subgroupBivariateLagrange H (h : F) y = (subgroupLagrangeBasis H h).eval y := by
  rw [subgroupBivariateLagrange, eval_vanishingPoly_of_mem H hh, zero_mul, zero_sub,
    eval_subgroupLagrangeBasis_eq_of_ne H hh hy, eval_vanishingPoly]
  have hsub : (h : F) - y = -(y - (h : F)) := by ring
  rw [hsub, mul_neg, neg_div_neg_eq, div_mul_div_comm]

/-- Partial-fraction step for the bivariate Lagrange expansion: for every node $h \in H$ and every
$x, y \in F$,
$$|H| \cdot (x - y) \cdot \Delta_h(x) \cdot \Delta_h(y)
  = Z_H(x) \cdot \left(h \cdot \Delta_h(y)\right)
  - Z_H(y) \cdot \left(h \cdot \Delta_h(x)\right).$$ -/
theorem card_mul_sub_mul_subgroupLagrangeBasis_mul {h : Fˣ} (hh : h ∈ H) (x y : F) :
    (Fintype.card H : F) * (x -
      y) * ((subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y) =
      (vanishingPoly H).eval x * ((h : F) * (subgroupLagrangeBasis H h).eval y) -
        (vanishingPoly H).eval y * ((h : F) * (subgroupLagrangeBasis H h).eval x) := by
  have hcard : (Fintype.card H : F) ≠ 0 := card_subgroup_cast_ne_zero H
  have hx := sub_mul_eval_subgroupLagrangeBasis H hh x
  have hy := sub_mul_eval_subgroupLagrangeBasis H hh y
  have hsplit :
      (x - y) * ((subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y) =
        ((x - (h : F)) * (subgroupLagrangeBasis H h).eval x) * (subgroupLagrangeBasis H h).eval y -
          (subgroupLagrangeBasis H h).eval x * ((y -
            (h : F)) * (subgroupLagrangeBasis H h).eval y) := by
    ring
  rw [mul_assoc, hsplit, hx, hy, eval_vanishingPoly, eval_vanishingPoly]
  field_simp [hcard]

/-- Pointwise partial-fraction decomposition when $x \neq h$, $y \neq h$, and $x \neq y$:
$$\Delta_h(x) \cdot \Delta_h(y)
  = \frac{Z_H(x) \cdot Z_H(y)}{|H| \cdot (x - y)}
    \cdot \frac{h^2}{|H|} \left(\frac{1}{y - h} - \frac{1}{x - h}\right).$$ -/
theorem subgroupLagrangeBasis_mul_eq_partial_fraction {h : Fˣ} (hh : h ∈ H) {x y : F}
    (hx : x ≠ (h : F)) (hy : y ≠ (h : F)) (hxy : x ≠ y) :
    (subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y =
      ((vanishingPoly H).eval x * (vanishingPoly H).eval y / ((Fintype.card H : F) * (x - y))) *
        (((h : F) ^ 2 / (Fintype.card H : F)) * ((y - (h : F))⁻¹ - (x - (h : F))⁻¹)) := by
  have hcard : (Fintype.card H : F) ≠ 0 := card_subgroup_cast_ne_zero H
  have hx' : x - (h : F) ≠ 0 := sub_ne_zero.mpr hx
  have hy' : y - (h : F) ≠ 0 := sub_ne_zero.mpr hy
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [eval_subgroupLagrangeBasis_eq_of_ne H hh hx, eval_subgroupLagrangeBasis_eq_of_ne H hh hy,
    eval_vanishingPoly, eval_vanishingPoly]
  field_simp [hcard, hx', hy', hxy']
  ring

/-- Cleared-denominator bivariate Lagrange identity valid for all $x, y \in F$:
$$|H| \cdot (x - y) \sum_{h \in H} \Delta_h(x) \cdot \Delta_h(y)
  = Z_H(x) \cdot y - x \cdot Z_H(y).$$ -/
theorem card_mul_sub_mul_sum_subgroupLagrangeBasis_mul (x y : F) :
    (Fintype.card H : F) * (x - y) *
        (∑ h ∈ subgroupNodes H,
          (subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y) =
      (vanishingPoly H).eval x * y - x * (vanishingPoly H).eval y := by
  rw [Finset.mul_sum]
  have hsum :
      ∑ h ∈ subgroupNodes H,
          (Fintype.card H : F) * (x - y) *
            ((subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y) =
        ∑ h ∈ subgroupNodes H,
          ((vanishingPoly H).eval x * ((h : F) * (subgroupLagrangeBasis H h).eval y) -
            (vanishingPoly H).eval y * ((h : F) * (subgroupLagrangeBasis H h).eval x)) := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    exact card_mul_sub_mul_subgroupLagrangeBasis_mul H (mem_subgroupNodes.mp hh) x y
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hpos) with hgt | heq
  · rw [sum_coe_mul_eval_subgroupLagrangeBasis H hgt y,
    sum_coe_mul_eval_subgroupLagrangeBasis H hgt x,
      mul_comm ((vanishingPoly H).eval y) x]
  · rw [sum_coe_mul_eval_subgroupLagrangeBasis_of_card_eq_one H heq.symm y,
      sum_coe_mul_eval_subgroupLagrangeBasis_of_card_eq_one H heq.symm x]
    simp only [eval_vanishingPoly, ← heq, pow_one]
    ring

/-- **Bivariate Lagrange Expansion**: for any field $F$, any finite multiplicative subgroup
$H \le F^\times$, and any distinct points $x \neq y$ in $F$,
$$\Lambda_H(x, y) = \sum_{h \in H} \Delta_h(x) \cdot \Delta_h(y).$$ -/
theorem subgroupBivariateLagrange_eq_sum_subgroupLagrangeBasis_mul {x y : F} (hxy : x ≠ y) :
    subgroupBivariateLagrange H x y =
      ∑ h ∈ subgroupNodes H,
        (subgroupLagrangeBasis H h).eval x * (subgroupLagrangeBasis H h).eval y := by
  have hcard : (Fintype.card H : F) ≠ 0 := card_subgroup_cast_ne_zero H
  have hdenom : (Fintype.card H : F) * (x - y) ≠ 0 :=
    mul_ne_zero hcard (sub_ne_zero.mpr hxy)
  rw [subgroupBivariateLagrange, div_eq_iff hdenom,
    ← card_mul_sub_mul_sum_subgroupLagrangeBasis_mul H x y]
  ring

end BivariateLagrange

end Field.SubgroupLagrange
