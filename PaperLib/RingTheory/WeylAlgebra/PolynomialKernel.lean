/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# Polynomial Solution Spaces of Linear Partial Differential Operators

This module develops exact dimension bounds, Bernstein-type polynomial growth estimates,
zero-density limits, and sharpness witnesses for polynomial solution spaces of nonzero linear
partial differential operators in the Weyl algebra `MvPolynomial.weylAlgebra K σ`.

For a commutative semiring `k`, index type `σ`, endomorphism `D : Module.End k (MvPolynomial σ k)`,
and degree bound `m : ℕ`, the bounded-degree polynomial solution space is defined as the
pullback submodule
`MvPolynomial.weylKernelDegree D m : Submodule k (MvPolynomial.restrictTotalDegree σ k m)`.
Over a characteristic-zero field `K` and finite variable set `σ`, translating the coordinate origin
to a non-characteristic point via `MvPolynomial.taylor` and pairing against constant-coefficient
differential operators `MvPolynomial.weylConstDiffOp` of order at most `m - N` (where `N` is the
differential order of `D`) yields an injective linear map into the dual annihilator of
`weylKernelDegree D m`. This elementary dual-space method proves the exact sharp bound
`finrank K (weylKernelDegree (weylDiffOp K σ P) m) ≤ (m + d).choose d - (m - N + d).choose d`
for `d = Fintype.card σ` and `N ≤ m`, from which follow Bernstein's `O(m^{d-1})` growth bound,
asymptotic zero density among bounded-degree polynomials, and finite-dimensionality (of dimension
at most `N`) of polynomial kernels of nonzero one-variable differential operators.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `MvPolynomial.weylKernelDegree`: bounded-degree polynomial solution space
  `(LinearMap.ker D).comap (restrictTotalDegree σ k m).subtype`.
- `MvPolynomial.weylConstDiffOp`: constant-coefficient differential operator map sending
  `u : MvPolynomial σ k` to `weylDiffOp k σ (map C u)`.
- `MvPolynomial.weylKernelDegreeTaylorEquiv`: Taylor-shift linear equivalence between bounded-degree
  solution spaces of `weylDiffOp R σ P` and `weylDiffOp R σ (map (taylor a) P)`.
- `MvPolynomial.weylKernelDegreePderivZeroEquiv`: linear equivalence identifying
  `restrictTotalDegree (Fin d) K m` with `weylKernelDegree (weylPderiv K (0 : Fin (d + 1))) m`.

## Main results

- `MvPolynomial.finrank_restrictTotalDegree_fin`: exact rank `(m + k).choose k` of
  `MvPolynomial.restrictTotalDegree (Fin k) R m` over any commutative semiring with the strong rank
  condition, reusing `TauCeti.finrank_restrictTotalDegree`.
- `Nat.choose_add_self_asymptotic`, `Nat.choose_add_sub_choose_add_le`,
  `Nat.choose_add_sub_choose_add_le_mul_pow`, `Nat.tendsto_choose_add_sub_div_choose_add_zero`:
  binomial growth `((m + k).choose k) ~ m^k / k!`, telescoping `O(m^{k-1})` difference bounds, and
  asymptotic vanishing of relative binomial differences.
- `MvPolynomial.mem_weylKernelDegree_iff`, `MvPolynomial.weylKernelDegree_zero`,
  `MvPolynomial.weylKernelDegree_one`, `MvPolynomial.weylConstDiffOp_monomial`,
  `MvPolynomial.weylConstDiffOp_eq_sum`, `MvPolynomial.weylPderiv_ne_zero`: basic API for
  bounded-degree solution spaces and constant-coefficient operators.
- `MvPolynomial.taylor_weylPderiv_pow`, `MvPolynomial.taylor_weylPderivMonomial`,
  `MvPolynomial.taylor_weylDiffOp`: Taylor-shift conjugation of differential operators.
- `MvPolynomial.finrank_weylKernelDegree_le`, `MvPolynomial.finrank_weylKernelDegree_fin_le`:
  exact sharp dimension upper bound for bounded-degree polynomial solutions of any nonzero
  polynomial differential operator in characteristic zero.
- `MvPolynomial.exists_finrank_weylKernelDegree_le_mul_pow`,
  `MvPolynomial.exists_finrank_weylKernelDegree_fin_le_mul_pow`,
  `MvPolynomial.tendsto_finrank_weylKernelDegree_div_zero`: Bernstein's `O(m^{d-1})` polynomial
  kernel dimension estimate and zero-density theorem for nonzero elements of `weylAlgebra`.
- `MvPolynomial.finite_ker_weylDiffOp_fin_one`, `MvPolynomial.finrank_ker_weylDiffOp_fin_one_le`,
  `MvPolynomial.finite_ker_of_mem_weylAlgebra_fin_one`: finite-dimensionality and order bound for
  polynomial kernels of nonzero one-variable ordinary differential operators.
- `MvPolynomial.finrank_weylKernelDegree_weylPderiv_zero`,
  `MvPolynomial.weylPderiv_X_pow_char_mul_eq_zero`,
  `MvPolynomial.finrank_weylKernelDegree_weylPderiv_zmod_ge`,
  `MvPolynomial.not_finite_ker_weylPderiv_zmod`: sharpness of the exact bound and `O(m^{k-1})`
  exponent via $\partial_0$, and positive-characteristic counterexample over
  $\mathbb{Z}/p\mathbb{Z}$ showing that characteristic zero is essential.

## References

- S. C. Coutinho, *A Primer of Algebraic D-Modules*, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511623653.
- Jan-Erik Björk, *Rings of Differential Operators*, North-Holland, Amsterdam, 1979,
  doi:10.1016/s0924-6509(08)x7036-9.
- I. N. Bernstein, *Modules over a ring of differential operators. Study of the fundamental
  solutions of equations with constant coefficients*, Functional Analysis and Its Applications
  **5** (1971), 89–101, doi:10.1007/bf01076413.
- Andrey E. Mironov and Alexander Borisovich Zheglov, *Commuting Ordinary Differential Operators
  with Polynomial Coefficients and Automorphisms of the First Weyl Algebra*, International
  Mathematics Research Notices (2015), doi:10.1093/imrn/rnv218.

## Tags

weyl algebra, differential operator, polynomial kernel, bernstein dimension bound, taylor shift
-/

public section

open Filter Topology

/-! ### Dimension of bounded-total-degree polynomials and binomial asymptotics -/

namespace MvPolynomial

/-- Over any commutative semiring `R` satisfying the strong rank condition, the submodule
`MvPolynomial.restrictTotalDegree (Fin k) R m` of polynomials of total degree at most `m` in `k`
variables has `R`-rank `(m + k).choose k`. -/
theorem finrank_restrictTotalDegree_fin (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (k m : ℕ) :
    Module.finrank R (MvPolynomial.restrictTotalDegree (Fin k) R m) = (m + k).choose k := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

end MvPolynomial

namespace Nat

private theorem tendsto_add_const_div_self (c : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m + c : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (c : ℝ) * ((m : ℝ))⁻¹) atTop (𝓝 (1 + (c : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (c : ℝ))
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add, add_div, div_self hm0, div_eq_mul_inv]

private theorem tendsto_sub_add_const_div_self (N c : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m - N + c : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((c : ℝ) - (N : ℝ)) * ((m : ℝ))⁻¹)
      atTop (𝓝 (1 + ((c : ℝ) - (N : ℝ)) * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with m hm
  have hNm : N ≤ m := (le_max_left N 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_sub hNm]
  field_simp [hm0]
  ring

/-- Asymptotic equivalence $\binom{m + k}{k} \sim \frac{m^k}{k!}$ as $m \to \infty$ for every fixed
$k \in \mathbb{N}$. -/
theorem choose_add_self_asymptotic (k : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m + k).choose k : ℝ) / ((m : ℝ) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 1) := by
  have hdiv : Tendsto (fun m : ℕ ↦ ((m + k).choose k : ℝ) / (m : ℝ) ^ k)
      atTop (𝓝 ((1 : ℝ) ^ k / (k.factorial : ℝ))) :=
    TauCeti.tendsto_choose_div_pow_of_tendsto_div (tendsto_add_const_div_self k)
      tendsto_inv_atTop_nhds_zero_nat k
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : Tendsto (fun m : ℕ ↦ (((m + k).choose k : ℝ) / (m : ℝ) ^ k) * (k.factorial : ℝ))
      atTop (𝓝 (((1 : ℝ) ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ))) :=
    hdiv.mul_const (k.factorial : ℝ)
  rw [one_pow, div_mul_cancel₀ _ hfac] at hmul
  refine hmul.congr fun m ↦ ?_
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

private theorem choose_add_sub_choose_add_le_aux (d : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (b + (d + 1)).choose (d + 1) - (a + (d + 1)).choose (d + 1) ≤
      (b - a) * (b + d).choose d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (a + (r + 1) + (d + 1)).choose (d + 1) =
        (a + r + (d + 1)).choose d + (a + r + (d + 1)).choose (d + 1) := by
      rw [show a + (r + 1) + (d + 1) = (a + r + (d + 1)) + 1 by omega, Nat.choose_succ_succ]
    have hmono1 : (a + (d + 1)).choose (d + 1) ≤ (a + r + (d + 1)).choose (d + 1) :=
      Nat.choose_le_choose _ (by omega)
    have hmono2 : (a + r + d).choose d ≤ (a + (r + 1) + d).choose d :=
      Nat.choose_le_choose _ (by omega)
    have heq : a + r + (d + 1) = a + (r + 1) + d := by omega
    have ih' : (a + r + (d + 1)).choose (d + 1) - (a + (d + 1)).choose (d + 1) ≤
        r * (a + (r + 1) + d).choose d := by
      rw [Nat.add_sub_cancel_left] at ih
      exact ih.trans (Nat.mul_le_mul_left r hmono2)
    rw [Nat.add_sub_cancel_left, hstep, Nat.add_sub_assoc hmono1, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih' (by rw [heq])

/-- Exact telescoping upper bound for shifted binomial differences: for `1 ≤ k`,
$\binom{m + k}{k} - \binom{m - N + k}{k} \le N \binom{m + k - 1}{k - 1}$ for all $N, m \in
\mathbb{N}$. -/
theorem choose_add_sub_choose_add_le {k : ℕ} (hk : 1 ≤ k) (N m : ℕ) :
    (m + k).choose k - (m - N + k).choose k ≤ N * (m + (k - 1)).choose (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have haux := choose_add_sub_choose_add_le_aux d (a := m - N) (b := m) (Nat.sub_le m N)
  exact haux.trans (Nat.mul_le_mul_right _ (by omega))

/-- Explicit $O(m^{k - 1})$ upper bound for shifted binomial differences: for `1 ≤ k` and `1 ≤ m`,
$\binom{m + k}{k} - \binom{m - N + k}{k} \le N \cdot 2^{k - 1} m^{k - 1}$ in $\mathbb{R}$. -/
theorem choose_add_sub_choose_add_le_mul_pow {k : ℕ} (hk : 1 ≤ k) (N m : ℕ) (hm : 1 ≤ m) :
    (((m + k).choose k : ℝ) - ((m - N + k).choose k : ℝ)) ≤
      (N : ℝ) * (2 : ℝ) ^ (k - 1) * (m : ℝ) ^ (k - 1) := by
  have hle : (m - N + k).choose k ≤ (m + k).choose k :=
    Nat.choose_le_choose k (by omega)
  rw [← Nat.cast_sub hle]
  have hnat : (m + k).choose k - (m - N + k).choose k ≤ N * 2 ^ (k - 1) * m ^ (k - 1) := by
    calc
      (m + k).choose k - (m - N + k).choose k
        ≤ N * (m + (k - 1)).choose (k - 1) := choose_add_sub_choose_add_le hk N m
      _ ≤ N * (m + 1) ^ (k - 1) :=
          Nat.mul_le_mul_left N (Nat.choose_add_le_add_one_pow m (k - 1))
      _ ≤ N * (2 * m) ^ (k - 1) :=
          Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) (k - 1))
      _ = N * 2 ^ (k - 1) * m ^ (k - 1) := by rw [mul_pow, mul_assoc]
  exact_mod_cast hnat

/-- Relative shifted binomial differences vanish asymptotically: for all $k, N \in \mathbb{N}$,
$\frac{\binom{m + k}{k} - \binom{m - N + k}{k}}{\binom{m + k}{k}} \to 0$ as $m \to \infty$. -/
theorem tendsto_choose_add_sub_div_choose_add_zero (k N : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (((m + k).choose k - (m - N + k).choose k : ℕ) : ℝ) / ((m + k).choose k : ℝ))
      atTop (𝓝 0) := by
  have hnum : Tendsto (fun m : ℕ ↦ ((m - N + k).choose k : ℝ) / (m : ℝ) ^ k)
      atTop (𝓝 ((1 : ℝ) ^ k / (k.factorial : ℝ))) :=
    TauCeti.tendsto_choose_div_pow_of_tendsto_div (tendsto_sub_add_const_div_self N k)
      tendsto_inv_atTop_nhds_zero_nat k
  have hden : Tendsto (fun m : ℕ ↦ ((m + k).choose k : ℝ) / (m : ℝ) ^ k)
      atTop (𝓝 ((1 : ℝ) ^ k / (k.factorial : ℝ))) :=
    TauCeti.tendsto_choose_div_pow_of_tendsto_div (tendsto_add_const_div_self k)
      tendsto_inv_atTop_nhds_zero_nat k
  have hlim_ne : (1 : ℝ) ^ k / (k.factorial : ℝ) ≠ 0 := by
    rw [one_pow]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hratio : Tendsto (fun m : ℕ ↦ ((m - N + k).choose k : ℝ) / ((m + k).choose k : ℝ))
      atTop (𝓝 1) := by
    have hdiv := hnum.div hden hlim_ne
    rw [div_self hlim_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hm0]
  have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m - N + k).choose k : ℝ) / ((m + k).choose k : ℝ))
      atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hratio
  rw [sub_self] at hsub
  refine hsub.congr fun m ↦ ?_
  have hle : (m - N + k).choose k ≤ (m + k).choose k := Nat.choose_le_choose k (by omega)
  have hpos : 0 < (m + k).choose k := Nat.choose_pos (Nat.le_add_left k m)
  have hne : ((m + k).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [Nat.cast_sub hle, sub_div, div_self hne]

end Nat

/-! ### Bounded-degree polynomial solution spaces and Taylor-shift conjugation -/

namespace MvPolynomial

section Semiring

variable {k σ : Type*} [CommSemiring k]

/-- Over a commutative semiring `k`, the submodule of polynomials of total degree at most `m`
annihilated by a `k`-linear endomorphism `D` of `MvPolynomial σ k`. -/
@[expose]
noncomputable def weylKernelDegree (D : Module.End k (MvPolynomial σ k)) (m : ℕ) :
    Submodule k (restrictTotalDegree σ k m) :=
  (LinearMap.ker D).comap (restrictTotalDegree σ k m).subtype

/-- Over a commutative semiring `k`, definitional equality for `MvPolynomial.weylKernelDegree`. -/
theorem weylKernelDegree_def (D : Module.End k (MvPolynomial σ k)) (m : ℕ) :
    weylKernelDegree D m = (LinearMap.ker D).comap (restrictTotalDegree σ k m).subtype :=
  rfl

/-- A bounded-degree polynomial `p` belongs to `weylKernelDegree D m` if and only if `D p.1 = 0`. -/
@[simp, grind =]
theorem mem_weylKernelDegree_iff {D : Module.End k (MvPolynomial σ k)} {m : ℕ}
    {p : restrictTotalDegree σ k m} :
    p ∈ weylKernelDegree D m ↔ D p.1 = 0 :=
  Iff.rfl

/-- The bounded-degree solution space of the zero operator is the entire space
`restrictTotalDegree σ k m`. -/
@[simp, grind =]
theorem weylKernelDegree_zero (m : ℕ) :
    weylKernelDegree (0 : Module.End k (MvPolynomial σ k)) m = ⊤ := by
  ext p
  simp

/-- The bounded-degree solution space of the identity operator is trivial (`⊥`). -/
@[simp, grind =]
theorem weylKernelDegree_one (m : ℕ) :
    weylKernelDegree (1 : Module.End k (MvPolynomial σ k)) m = ⊥ := by
  ext p
  simp only [mem_weylKernelDegree_iff, one_apply_eq_self, Submodule.mem_bot, Subtype.ext_iff,
    ZeroMemClass.coe_zero]

private noncomputable def weylKernelDegreeToKer (D : Module.End k (MvPolynomial σ k)) (m : ℕ) :
    weylKernelDegree D m →ₗ[k] LinearMap.ker D where
  toFun x := ⟨x.1.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem weylKernelDegreeToKer_injective (D : Module.End k (MvPolynomial σ k)) (m : ℕ) :
    Function.Injective (weylKernelDegreeToKer D m) := fun _ _ h ↦
  Subtype.ext <| Subtype.ext <|
    congrArg (fun z : LinearMap.ker D ↦ (z : MvPolynomial σ k)) h

/-- Over a commutative semiring `k`, the Taylor shift `taylor a` commutes with every power of
`weylPderiv k i`. -/
theorem taylor_weylPderiv_pow (a : σ → k) (i : σ) (d : ℕ) (f : MvPolynomial σ k) :
    taylor a ((weylPderiv k i ^ d) f) = (weylPderiv k i ^ d) (taylor a f) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, weylPderiv_apply, ← pderiv_taylor, ih,
      mul_apply_eq_comp, weylPderiv_apply]

/-- Over a commutative semiring `k`, the Taylor shift `taylor a` commutes with every multi-index
partial derivative `weylPderivMonomial k α`. -/
theorem taylor_weylPderivMonomial (a : σ → k) (α : σ →₀ ℕ) (f : MvPolynomial σ k) :
    taylor a (weylPderivMonomial k α f) = weylPderivMonomial k α (taylor a f) := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i d α _ _ ih =>
    rw [weylPderivMonomial_add, weylPderivMonomial_single, mul_apply_eq_comp,
      taylor_weylPderiv_pow, ih, mul_apply_eq_comp]

/-- Over a commutative semiring `k`, Taylor-shift conjugation of a polynomial differential operator:
`taylor a (weylDiffOp k σ P f) = weylDiffOp k σ (map (taylor a) P) (taylor a f)`. -/
theorem taylor_weylDiffOp (a : σ → k) (P : MvPolynomial σ (MvPolynomial σ k))
    (f : MvPolynomial σ k) :
    taylor a (weylDiffOp k σ P f) =
      weylDiffOp k σ (map (taylor a : MvPolynomial σ k →+* MvPolynomial σ k) P) (taylor a f) := by
  induction P using MvPolynomial.induction_on' with
  | monomial α p =>
    simp only [weylDiffOp_monomial, mul_apply_eq_comp, LinearMap.mulLeft_apply, map_mul,
      taylor_weylPderivMonomial, map_monomial]
    rfl
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

variable (k σ) in
/-- Over a commutative semiring `k`, the constant-coefficient differential operator map sending a
symbol $u = \sum_\beta u_\beta \xi^\beta \in k[\xi_i \mid i \in \sigma]$ to
$\sum_\beta u_\beta \partial^\beta \in \mathrm{End}_k(k[X_i \mid i \in \sigma])$. -/
@[expose]
noncomputable def weylConstDiffOp :
    MvPolynomial σ k →ₗ[k] Module.End k (MvPolynomial σ k) :=
  (weylDiffOp k σ).comp (mapAlgHom (Algebra.ofId k (MvPolynomial σ k))).toLinearMap

variable (k σ) in
/-- Over a commutative semiring `k`, definitional equality for `MvPolynomial.weylConstDiffOp`. -/
theorem weylConstDiffOp_def :
    weylConstDiffOp k σ =
      (weylDiffOp k σ).comp (mapAlgHom (Algebra.ofId k (MvPolynomial σ k))).toLinearMap :=
  rfl

/-- Over a commutative semiring `k`, `weylConstDiffOp k σ` maps `monomial β r` to
`r • weylPderivMonomial k β`. -/
@[simp, grind =]
theorem weylConstDiffOp_monomial (β : σ →₀ ℕ) (r : k) :
    weylConstDiffOp k σ (monomial β r) = r • weylPderivMonomial k β := by
  rw [weylConstDiffOp_def, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change weylDiffOp k σ (map (C : k →+* MvPolynomial σ k) (monomial β r)) = _
  rw [map_monomial, weylDiffOp_monomial]
  ext f
  simp [smul_eq_C_mul]

/-- Over a commutative semiring `k`, explicit support-sum expansion of `weylConstDiffOp k σ u`. -/
theorem weylConstDiffOp_eq_sum (u : MvPolynomial σ k) :
    weylConstDiffOp k σ u = ∑ β ∈ u.support, u.coeff β • weylPderivMonomial k β := by
  conv_lhs => rw [← u.support_sum_monomial_coeff, map_sum]
  simp_rw [weylConstDiffOp_monomial]

/-- Over a nontrivial commutative semiring `k`, every formal partial derivative operator
`weylPderiv k i` is nonzero. -/
theorem weylPderiv_ne_zero [Nontrivial k] (i : σ) : weylPderiv k i ≠ 0 := by
  intro h0
  have h1 : weylPderiv k i (X i) = (0 : Module.End k (MvPolynomial σ k)) (X i) :=
    LinearMap.congr_fun h0 (X i)
  simp only [weylPderiv_apply, pderiv_X_self, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

end Semiring

section CommRing

variable {R σ : Type*} [CommRing R]

/-- Over a commutative ring `R`, the Taylor shift `taylor a` induces an `R`-linear equivalence
between the bounded-degree polynomial solution spaces of `weylDiffOp R σ P` and its translated
operator `weylDiffOp R σ (map (taylor a) P)`. -/
@[expose]
noncomputable def weylKernelDegreeTaylorEquiv (a : σ → R)
    (P : MvPolynomial σ (MvPolynomial σ R)) (m : ℕ) :
    weylKernelDegree (weylDiffOp R σ P) m ≃ₗ[R]
      weylKernelDegree
        (weylDiffOp R σ (map (taylor a : MvPolynomial σ R →+* MvPolynomial σ R) P)) m where
  toFun p :=
    ⟨⟨taylor a p.1.1, by
        rw [mem_restrictTotalDegree, totalDegree_taylor]
        exact (mem_restrictTotalDegree σ m p.1.1).mp p.1.2⟩,
      by
        rw [mem_weylKernelDegree_iff, ← taylor_weylDiffOp, mem_weylKernelDegree_iff.mp p.2,
          map_zero]⟩
  invFun q :=
    ⟨⟨taylor (-a) q.1.1, by
        rw [mem_restrictTotalDegree, totalDegree_taylor]
        exact (mem_restrictTotalDegree σ m q.1.1).mp q.1.2⟩,
      by
        rw [mem_weylKernelDegree_iff]
        apply taylor_injective a
        rw [taylor_weylDiffOp, taylor_taylor, add_neg_cancel, taylor_zero, map_zero]
        exact mem_weylKernelDegree_iff.mp q.2⟩
  map_add' p₁ p₂ := Subtype.ext <| Subtype.ext <| map_add (taylor a) p₁.1.1 p₂.1.1
  map_smul' r p := Subtype.ext <| Subtype.ext <| map_smul (taylor a) r p.1.1
  left_inv p := Subtype.ext <| Subtype.ext <| taylor_neg_taylor a p.1.1
  right_inv q := Subtype.ext <| Subtype.ext <| by
    change taylor a (taylor (-a) q.1.1) = q.1.1
    rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- Applying `weylKernelDegreeTaylorEquiv a P m` shifts the underlying polynomial by `taylor a`. -/
@[simp, grind =]
theorem coe_weylKernelDegreeTaylorEquiv_apply (a : σ → R)
    (P : MvPolynomial σ (MvPolynomial σ R)) (m : ℕ)
    (p : weylKernelDegree (weylDiffOp R σ P) m) :
    ((weylKernelDegreeTaylorEquiv a P m p : restrictTotalDegree σ R m) : MvPolynomial σ R) =
      taylor a p.1.1 :=
  rfl

/-- Applying `(weylKernelDegreeTaylorEquiv a P m).symm` shifts the underlying polynomial by
`taylor (-a)`. -/
@[simp, grind =]
theorem coe_weylKernelDegreeTaylorEquiv_symm_apply (a : σ → R)
    (P : MvPolynomial σ (MvPolynomial σ R)) (m : ℕ)
    (q : weylKernelDegree
      (weylDiffOp R σ (map (taylor a : MvPolynomial σ R →+* MvPolynomial σ R) P)) m) :
    (((weylKernelDegreeTaylorEquiv a P m).symm q : restrictTotalDegree σ R m) :
      MvPolynomial σ R) = taylor (-a) q.1.1 :=
  rfl

end CommRing

/-! ### Bernstein's exact polynomial kernel dimension theorem -/

section KernelBound

variable {K σ : Type*} [Field K]

private theorem constantCoeff_weylPderivMonomial_monomial_mul_weylPderivMonomial_eq_zero
    {β δ γ μ : σ →₀ ℕ} {d N : ℕ} (hβ : β.degree ≤ d) (hδ : δ.degree ≤ N)
    (hγ : γ.degree = d + N) (hμ : μ ≠ 0) (r : K) :
    constantCoeff
      (weylPderivMonomial K β (monomial μ r * weylPderivMonomial K δ (monomial γ 1))) = 0 := by
  classical
  by_cases hδγ : δ ≤ γ
  · rw [weylPderivMonomial_monomial, monomial_mul_monomial, one_mul]
    by_cases hβle : β ≤ μ + (γ - δ)
    · rw [weylPderivMonomial_monomial, constantCoeff_monomial]
      split_ifs with hzero
      · exfalso
        have heq : μ + (γ - δ) = β := le_antisymm (tsub_eq_zero_iff_le.mp hzero) hβle
        have hadd : μ + γ = β + δ := by
          calc
            μ + γ = μ + (γ - δ + δ) := by rw [tsub_add_cancel_of_le hδγ]
            _ = μ + (γ - δ) + δ := by rw [add_assoc]
            _ = β + δ := by rw [heq]
        have hdeg : μ.degree + γ.degree = β.degree + δ.degree := by
          simpa only [map_add] using congrArg Finsupp.degree hadd
        have hμdeg : μ.degree = 0 := by omega
        have hμ0 : μ = 0 := by
          ext i
          have hle_i : μ i ≤ μ.degree := Finsupp.le_degree i μ
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        exact hμ hμ0
      · rfl
    · rw [weylPderivMonomial_monomial_of_not_le K hβle, map_zero]
  · rw [weylPderivMonomial_monomial_of_not_le K hδγ, mul_zero, map_zero, map_zero]

private theorem constantCoeff_weylPderivMonomial_monomial_eq [DecidableEq σ]
    (α γ : σ →₀ ℕ) :
    constantCoeff (weylPderivMonomial K α (monomial γ 1)) =
      if α = γ then ∏ i ∈ γ.support, ((γ i).factorial : K) else 0 := by
  by_cases hαγ : α = γ
  · subst hαγ
    simp only [↓reduceIte, weylPderivMonomial_monomial_self, constantCoeff_C, one_mul]
  · simp only [hαγ, ↓reduceIte]
    by_cases hle : α ≤ γ
    · rw [weylPderivMonomial_monomial, constantCoeff_monomial]
      have hne : γ - α ≠ 0 := fun h0 ↦ hαγ (le_antisymm hle (tsub_eq_zero_iff_le.mp h0))
      simp only [hne, ↓reduceIte]
    · rw [weylPderivMonomial_monomial_of_not_le K hle, map_zero]

private theorem constantCoeff_weylPderivMonomial_mul_weylPderivMonomial_monomial [DecidableEq σ]
    {β δ γ : σ →₀ ℕ} {d N : ℕ} (hβ : β.degree ≤ d) (hδ : δ.degree ≤ N)
    (hγ : γ.degree = d + N) (p : MvPolynomial σ K) :
    constantCoeff (weylPderivMonomial K β (p * weylPderivMonomial K δ (monomial γ 1))) =
      if β + δ = γ then
        constantCoeff p * ∏ i ∈ γ.support, ((γ i).factorial : K)
      else 0 := by
  have hsum :
      constantCoeff (weylPderivMonomial K β (p * weylPderivMonomial K δ (monomial γ 1))) =
        ∑ μ ∈ p.support,
          constantCoeff
            (weylPderivMonomial K β
              (monomial μ (p.coeff μ) * weylPderivMonomial K δ (monomial γ 1))) := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, Finset.sum_mul, map_sum, map_sum]
  rw [hsum]
  have hzero_ne : ∀ μ ∈ p.support, μ ≠ 0 →
      constantCoeff
        (weylPderivMonomial K β
          (monomial μ (p.coeff μ) * weylPderivMonomial K δ (monomial γ 1))) = 0 :=
    fun μ _ hμ ↦
      constantCoeff_weylPderivMonomial_monomial_mul_weylPderivMonomial_eq_zero hβ hδ hγ hμ _
  by_cases h0 : (0 : σ →₀ ℕ) ∈ p.support
  · rw [Finset.sum_eq_single 0 hzero_ne (fun h ↦ (h h0).elim)]
    rw [← C_apply, ← smul_eq_C_mul, map_smul, ← mul_apply_eq_comp, ← weylPderivMonomial_add,
      smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_weylPderivMonomial_monomial_eq,
      constantCoeff_eq]
    split_ifs <;> simp
  · have hzero_all : ∀ μ ∈ p.support,
        constantCoeff
          (weylPderivMonomial K β
            (monomial μ (p.coeff μ) * weylPderivMonomial K δ (monomial γ 1))) = 0 :=
      fun μ hμ ↦ hzero_ne μ hμ (fun h ↦ h0 (h ▸ hμ))
    rw [Finset.sum_eq_zero hzero_all]
    have hp0 : constantCoeff p = 0 := by
      rw [constantCoeff_eq]
      exact Finsupp.notMem_support_iff.mp h0
    simp [hp0]

private theorem degree_le_of_mem_support_of_totalDegree_le {R τ : Type*} [CommSemiring R]
    {p : MvPolynomial τ R} {α : τ →₀ ℕ} {d : ℕ} (hα : α ∈ p.support)
    (hp : p.totalDegree ≤ d) : α.degree ≤ d :=
  le_trans (by simpa [Finsupp.sum, Finsupp.degree_apply] using le_totalDegree hα) hp

private theorem constantCoeff_weylConstDiffOp_weylDiffOp_monomial
    {Q : MvPolynomial σ (MvPolynomial σ K)} {u : MvPolynomial σ K}
    {d N : ℕ} (hu : u.totalDegree ≤ d) (hQ : Q.totalDegree ≤ N)
    {γ : σ →₀ ℕ} (hγ : γ.degree = d + N) :
    constantCoeff (weylConstDiffOp K σ u (weylDiffOp K σ Q (monomial γ 1))) =
      (∏ i ∈ γ.support, ((γ i).factorial : K)) *
        (homogeneousComponent d u *
          homogeneousComponent N (map constantCoeff Q)).coeff γ := by
  classical
  set fac : K := ∏ i ∈ γ.support, ((γ i).factorial : K)
  -- Step 1: expand `weylConstDiffOp` and `weylDiffOp` over supports.
  have h1 :
      constantCoeff (weylConstDiffOp K σ u (weylDiffOp K σ Q (monomial γ 1))) =
        ∑ β ∈ u.support, ∑ δ ∈ Q.support,
          if β + δ = γ then u.coeff β * constantCoeff (Q.coeff δ) * fac else 0 := by
    rw [weylConstDiffOp_eq_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβdeg : β.degree ≤ d := degree_le_of_mem_support_of_totalDegree_le hβ hu
    rw [LinearMap.smul_apply, smul_eq_C_mul, map_mul, constantCoeff_C, weylDiffOp_eq_sum,
      LinearMap.sum_apply, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    have hδdeg : δ.degree ≤ N := degree_le_of_mem_support_of_totalDegree_le hδ hQ
    rw [mul_apply_eq_comp, LinearMap.mulLeft_apply,
      constantCoeff_weylPderivMonomial_mul_weylPderivMonomial_monomial hβdeg hδdeg hγ]
    split_ifs <;> ring
  rw [h1, coeff_mul, Finset.mul_sum]
  -- Step 2: reindex the support double sum onto `Finset.antidiagonal γ`.
  have hsum_anti :
      ∑ β ∈ u.support, ∑ δ ∈ Q.support,
          (if β + δ = γ then u.coeff β * constantCoeff (Q.coeff δ) * fac else 0) =
        ∑ x ∈ Finset.antidiagonal γ,
          (if x.1 ∈ u.support ∧ x.2 ∈ Q.support then
            u.coeff x.1 * constantCoeff (Q.coeff x.2) * fac else 0) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p) ?_ ?_ ?_ ?_
    · rintro ⟨β, δ⟩ _ hne
      rw [Finset.mem_antidiagonal]
      by_contra hnot
      exact hne (by simp [hnot])
    · intro p₁ _ _ p₂ _ _ h
      exact h
    · rintro ⟨β, δ⟩ hmem hne
      rw [Finset.mem_antidiagonal] at hmem
      have hsupp : β ∈ u.support ∧ δ ∈ Q.support := by
        by_contra hnot
        dsimp only at hne
        simp only [hnot, ↓reduceIte] at hne
        exact hne rfl
      refine ⟨(β, δ), Finset.mem_product.mpr hsupp, ?_, rfl⟩
      simpa [hmem, hsupp] using hne
    · rintro ⟨β, δ⟩ hmem hne
      have hsupp : β ∈ u.support ∧ δ ∈ Q.support := Finset.mem_product.mp hmem
      have hadd : β + δ = γ := by
        by_contra hnot
        exact hne (by simp [hnot])
      simp [hadd, hsupp]
  rw [hsum_anti]
  -- Step 3: match termwise with the product of top homogeneous components.
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
  by_cases hsupp : x.1 ∈ u.support ∧ x.2 ∈ Q.support
  · simp only [hsupp.1, hsupp.2, and_self, ↓reduceIte]
    have h1le : x.1.degree ≤ d := degree_le_of_mem_support_of_totalDegree_le hsupp.1 hu
    have h2le : x.2.degree ≤ N := degree_le_of_mem_support_of_totalDegree_le hsupp.2 hQ
    have hadd_deg : x.1.degree + x.2.degree = d + N := by
      simpa only [map_add, hγ] using congrArg Finsupp.degree hx
    have hx1 : x.1.degree = d := by omega
    have hx2 : x.2.degree = N := by omega
    simp only [hx1, hx2, ↓reduceIte]
    ring
  · simp only [hsupp, ↓reduceIte]
    rw [not_and_or] at hsupp
    rcases hsupp with h1not | h2not
    · have hu0 : u.coeff x.1 = 0 := Finsupp.notMem_support_iff.mp h1not
      simp [hu0]
    · have hQ0 : Q.coeff x.2 = 0 := Finsupp.notMem_support_iff.mp h2not
      simp [hQ0]

private noncomputable def weylDualPairing
    (Q : MvPolynomial σ (MvPolynomial σ K)) (N m : ℕ) :
    restrictTotalDegree σ K (m - N) →ₗ[K] Module.Dual K (restrictTotalDegree σ K m) where
  toFun u :=
    { toFun := fun f ↦ constantCoeff (weylConstDiffOp K σ u.1 (weylDiffOp K σ Q f.1))
      map_add' := fun f₁ f₂ ↦ by simp
      map_smul' := fun r f ↦ by simp }
  map_add' u₁ u₂ := by
    ext f
    simp
  map_smul' r u := by
    ext f
    simp

private theorem range_weylDualPairing_le_dualAnnihilator
    (Q : MvPolynomial σ (MvPolynomial σ K)) (N m : ℕ) :
    LinearMap.range (weylDualPairing Q N m) ≤
      (weylKernelDegree (weylDiffOp K σ Q) m).dualAnnihilator := by
  rintro _ ⟨u, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro f hf
  change constantCoeff (weylConstDiffOp K σ u.1 (weylDiffOp K σ Q f.1)) = 0
  rw [(mem_weylKernelDegree_iff).mp hf, map_zero, map_zero]

variable [CharZero K]

private theorem weylDualPairing_injective
    {Q : MvPolynomial σ (MvPolynomial σ K)} {N m : ℕ}
    (hQ : Q.totalDegree ≤ N)
    (hQtop : homogeneousComponent N (map constantCoeff Q) ≠ 0)
    (hm : N ≤ m) :
    Function.Injective (weylDualPairing Q N m) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu0
  by_contra hu_ne
  have hu1_ne : u.1 ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  -- Step 1: pick a monomial `γ` in the support of the product of top homogeneous components.
  set d := u.1.totalDegree
  have hdu : d ≤ m - N := (mem_restrictTotalDegree σ (m - N) u.1).mp u.2
  have huTop_ne : homogeneousComponent d u.1 ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero u.1 hu1_ne
  have hprod_ne :
      homogeneousComponent d u.1 * homogeneousComponent N (map constantCoeff Q) ≠ 0 :=
    mul_ne_zero huTop_ne hQtop
  obtain ⟨γ, hγ_mem⟩ := support_nonempty.mpr hprod_ne
  have hhom :
      (homogeneousComponent d u.1 * homogeneousComponent N (map constantCoeff Q)).IsHomogeneous
        (d + N) :=
    (homogeneousComponent_isHomogeneous d u.1).mul
      (homogeneousComponent_isHomogeneous N (map constantCoeff Q))
  have hγ_deg : γ.degree = d + N := by
    by_contra hne
    exact (mem_support_iff.mp hγ_mem) (hhom.coeff_eq_zero hne)
  -- Step 2: evaluate the pairing on `monomial γ 1` and derive a contradiction in `CharZero K`.
  have hγ_le_m : γ.degree ≤ m := by omega
  let fγ : restrictTotalDegree σ K m := ⟨monomial γ 1, monomial_mem_restrictTotalDegree hγ_le_m 1⟩
  have heval_zero : (weylDualPairing Q N m u) fγ = 0 := by
    rw [hu0]
    rfl
  change constantCoeff (weylConstDiffOp K σ u.1 (weylDiffOp K σ Q (monomial γ 1))) = 0 at heval_zero
  rw [constantCoeff_weylConstDiffOp_weylDiffOp_monomial le_rfl hQ hγ_deg] at heval_zero
  have hfac_ne : (∏ i ∈ γ.support, ((γ i).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero hfac_ne (mem_support_iff.mp hγ_mem) heval_zero

private theorem finrank_weylKernelDegree_le_of_nonzero_principal [Fintype σ]
    {Q : MvPolynomial σ (MvPolynomial σ K)} {N m : ℕ}
    (hQ : Q.totalDegree ≤ N)
    (hQtop : homogeneousComponent N (map constantCoeff Q) ≠ 0)
    (hm : N ≤ m) :
    Module.finrank K (weylKernelDegree (weylDiffOp K σ Q) m) ≤
      (m + Fintype.card σ).choose (Fintype.card σ) -
        (m - N + Fintype.card σ).choose (Fintype.card σ) := by
  have hinj := weylDualPairing_injective hQ hQtop hm
  have hle_ann := range_weylDualPairing_le_dualAnnihilator (K := K) Q N m
  have hfin_range :
      Module.finrank K (restrictTotalDegree σ K (m - N)) =
        Module.finrank K (LinearMap.range (weylDualPairing (K := K) Q N m)) :=
    (LinearMap.finrank_range_of_inj hinj).symm
  have hmono :
      Module.finrank K (LinearMap.range (weylDualPairing (K := K) Q N m)) ≤
        Module.finrank K (weylKernelDegree (weylDiffOp K σ Q) m).dualAnnihilator :=
    Submodule.finrank_mono hle_ann
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (weylKernelDegree (weylDiffOp K σ Q) m)
  have hsum :
      Module.finrank K (weylKernelDegree (weylDiffOp K σ Q) m) +
          Module.finrank K (restrictTotalDegree σ K (m - N)) ≤
        Module.finrank K (restrictTotalDegree σ K m) := by
    omega
  rw [TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree] at hsum
  exact Nat.le_sub_of_add_le hsum

/-- **Exact polynomial kernel dimension bound**: over a characteristic-zero field `K` and a finite
variable set `σ`, for every nonzero PBW symbol $P \in (K[X_i])[\xi_i]$ of differential order
$N = \mathrm{totalDegree}(P)$ and every $m \ge N$, the space of polynomial solutions of total
degree at most $m$ to $\Psi_{K,\sigma}(P)(f) = 0$ has $K$-dimension at most
$\binom{m + |\sigma|}{|\sigma|} - \binom{m - N + |\sigma|}{|\sigma|}$. -/
theorem finrank_weylKernelDegree_le [Fintype σ]
    {P : MvPolynomial σ (MvPolynomial σ K)} (hP : P ≠ 0) {m : ℕ}
    (hm : P.totalDegree ≤ m) :
    Module.finrank K (weylKernelDegree (weylDiffOp K σ P) m) ≤
      (m + Fintype.card σ).choose (Fintype.card σ) -
        (m - P.totalDegree + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  set N := P.totalDegree
  -- Step 1: pick a top-degree coefficient and evaluate at a non-vanishing point `a : σ → K`.
  have hsupp_ne : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨α₀, hα₀_mem, hα₀_deg⟩ :=
    Finset.exists_mem_eq_sup P.support hsupp_ne (fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)
  have hc₀_ne : P.coeff α₀ ≠ 0 := mem_support_iff.mp hα₀_mem
  have hex_a : ∃ a : σ → K, eval a (P.coeff α₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc₀_ne (MvPolynomial.funext fun a ↦ by rw [hall a, map_zero])
  obtain ⟨a, ha⟩ := hex_a
  -- Step 2: Taylor-translate `P` to `Q` so its principal constant-term symbol is nonzero.
  set Q := map (taylor a : MvPolynomial σ K →+* MvPolynomial σ K) P
  have hQ_deg : Q.totalDegree ≤ N :=
    Finset.sup_mono (support_map_subset (taylor a : MvPolynomial σ K →+* MvPolynomial σ K) P)
  have hQtop_ne : homogeneousComponent N (map constantCoeff Q) ≠ 0 := by
    intro h0
    have hc : (homogeneousComponent N (map constantCoeff Q)).coeff α₀ = 0 := by rw [h0]; simp
    rw [coeff_homogeneousComponent] at hc
    have hα₀_eq : α₀.degree = N := by
      rw [Finsupp.degree_apply]
      exact hα₀_deg.symm
    simp only [Q, hα₀_eq, ↓reduceIte, coeff_map] at hc
    change constantCoeff (taylor a (P.coeff α₀)) = 0 at hc
    rw [constantCoeff_taylor] at hc
    exact ha hc
  -- Step 3: preserve `finrank` under `weylKernelDegreeTaylorEquiv` and apply the dual bound.
  rw [(weylKernelDegreeTaylorEquiv a P m).finrank_eq]
  exact finrank_weylKernelDegree_le_of_nonzero_principal hQ_deg hQtop_ne hm

/-- Finite-index specialization of `MvPolynomial.finrank_weylKernelDegree_le` to `Fin k`:
for every nonzero PBW symbol $P$ of order $N = \mathrm{totalDegree}(P)$ and every $m \ge N$,
$\dim_K (\ker(\Psi_{K,k}(P)) \cap K[X]_{\le m}) \le \binom{m + k}{k} - \binom{m - N + k}{k}$. -/
theorem finrank_weylKernelDegree_fin_le {k : ℕ}
    {P : MvPolynomial (Fin k) (MvPolynomial (Fin k) K)} (hP : P ≠ 0) {m : ℕ}
    (hm : P.totalDegree ≤ m) :
    Module.finrank K (weylKernelDegree (weylDiffOp K (Fin k) P) m) ≤
      (m + k).choose k - (m - P.totalDegree + k).choose k := by
  simpa only [Fintype.card_fin] using finrank_weylKernelDegree_le hP hm

/-- **Bernstein's $O(m^{d - 1})$ polynomial kernel bound**: over a characteristic-zero field `K` and
a nonempty finite variable set `σ` of cardinality $d = |\sigma| \ge 1$, for every nonzero operator
$D \in A_\sigma(K)$ in the polynomial Weyl algebra there exists $C > 0$ such that
$\dim_K(\ker(D) \cap K[X]_{\le m}) \le C m^{d - 1}$ for all $m \ge 1$. -/
theorem exists_finrank_weylKernelDegree_le_mul_pow [Fintype σ] [Nonempty σ]
    {D : Module.End K (MvPolynomial σ K)} (hD : D ∈ weylAlgebra K σ) (hD0 : D ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (Module.finrank K (weylKernelDegree D m) : ℝ) ≤ C * (m : ℝ) ^ (Fintype.card σ - 1) := by
  have hrng : D ∈ LinearMap.range (weylDiffOp K σ) := by
    rw [weylDiffOp_range_eq_weylAlgebra]
    exact hD
  obtain ⟨P, rfl⟩ := hrng
  have hP : P ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  set d := Fintype.card σ
  set N := P.totalDegree
  have hd : 1 ≤ d := Fintype.card_pos
  refine ⟨(N : ℝ) * (2 : ℝ) ^ (d - 1) + 1, by positivity, fun m hm ↦ ?_⟩
  have hdiff := Nat.choose_add_sub_choose_add_le_mul_pow hd N m hm
  have hle_choose : (m - N + d).choose d ≤ (m + d).choose d :=
    Nat.choose_le_choose d (by omega)
  by_cases hNm : N ≤ m
  · have hker := finrank_weylKernelDegree_le hP hNm
    have hkerR :
        (Module.finrank K (weylKernelDegree (weylDiffOp K σ P) m) : ℝ) ≤
          (((m + d).choose d : ℝ) - ((m - N + d).choose d : ℝ)) := by
      rw [← Nat.cast_sub hle_choose]
      exact_mod_cast hker
    have hpow_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by positivity
    calc
      (Module.finrank K (weylKernelDegree (weylDiffOp K σ P) m) : ℝ)
        ≤ ((m + d).choose d : ℝ) - ((m - N + d).choose d : ℝ) := hkerR
      _ ≤ (N : ℝ) * (2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) := hdiff
      _ ≤ ((N : ℝ) * (2 : ℝ) ^ (d - 1) + 1) * (m : ℝ) ^ (d - 1) := by nlinarith
  · have hlt : m < N := Nat.lt_of_not_ge hNm
    have hsub0 : m - N = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hker_le :
        Module.finrank K (weylKernelDegree (weylDiffOp K σ P) m) ≤ (m + d).choose d := by
      calc
        Module.finrank K (weylKernelDegree (weylDiffOp K σ P) m)
          ≤ Module.finrank K (restrictTotalDegree σ K m) := Submodule.finrank_le _
        _ = (m + d).choose d := TauCeti.finrank_restrictTotalDegree σ K m
    have hkerR : (Module.finrank K (weylKernelDegree (weylDiffOp K σ P) m) : ℝ) ≤
        ((m + d).choose d : ℝ) := by exact_mod_cast hker_le
    have hbase : ((m - N + d).choose d : ℝ) = 1 := by
      rw [hsub0, zero_add, Nat.choose_self]
      norm_num
    have hpow_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ (d - 1) := by
      exact one_le_pow₀ (by exact_mod_cast hm)
    nlinarith

/-- Finite-index specialization of `MvPolynomial.exists_finrank_weylKernelDegree_le_mul_pow` to
`Fin k` for `1 ≤ k`: there exists $C > 0$ such that
$\dim_K(\ker(D) \cap K[X_0, \dots, X_{k-1}]_{\le m}) \le C m^{k - 1}$ for all $m \ge 1$. -/
theorem exists_finrank_weylKernelDegree_fin_le_mul_pow {k : ℕ} (hk : 1 ≤ k)
    {D : Module.End K (MvPolynomial (Fin k) K)} (hD : D ∈ weylAlgebra K (Fin k)) (hD0 : D ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (Module.finrank K (weylKernelDegree D m) : ℝ) ≤ C * (m : ℝ) ^ (k - 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [Fintype.card_fin] using exists_finrank_weylKernelDegree_le_mul_pow hD hD0

/-- **Zero-density theorem for polynomial PDE solutions**: over a characteristic-zero field `K` and
any finite variable set `σ`, for every nonzero operator $D \in A_\sigma(K)$ in the polynomial Weyl
algebra, the fraction $\frac{\dim_K(\ker(D) \cap K[X]_{\le m})}{\dim_K(K[X]_{\le m})}$ converges to
$0$ as $m \to \infty$. -/
theorem tendsto_finrank_weylKernelDegree_div_zero [Finite σ]
    {D : Module.End K (MvPolynomial σ K)} (hD : D ∈ weylAlgebra K σ) (hD0 : D ≠ 0) :
    Tendsto
      (fun m : ℕ ↦
        (Module.finrank K (weylKernelDegree D m) : ℝ) /
          (Module.finrank K (restrictTotalDegree σ K m) : ℝ))
      atTop (𝓝 0) := by
  have := Fintype.ofFinite σ
  have hrng : D ∈ LinearMap.range (weylDiffOp K σ) := by
    rw [weylDiffOp_range_eq_weylAlgebra]
    exact hD
  obtain ⟨P, rfl⟩ := hrng
  have hP : P ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  set d := Fintype.card σ
  set N := P.totalDegree
  refine squeeze_zero' ?_ ?_ (Nat.tendsto_choose_add_sub_div_choose_add_zero d N)
  · exact Eventually.of_forall fun m ↦ by positivity
  · filter_upwards [eventually_ge_atTop N] with m hm
    rw [TauCeti.finrank_restrictTotalDegree]
    exact div_le_div_of_nonneg_right (by exact_mod_cast finrank_weylKernelDegree_le hP hm)
      (by positivity)

/-! ### Finite-dimensionality of one-variable polynomial ODE kernels -/

private theorem rank_ker_weylDiffOp_fin_one_le
    {P : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) K)} (hP : P ≠ 0) :
    Module.rank K (LinearMap.ker (weylDiffOp K (Fin 1) P)) ≤ (P.totalDegree : Cardinal) := by
  by_contra hlt
  rw [not_le] at hlt
  have hsucc : ((P.totalDegree + 1 : ℕ) : Cardinal) ≤
      Module.rank K (LinearMap.ker (weylDiffOp K (Fin 1) P)) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Cardinal.natCast_add_one_le_iff.mpr hlt
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hsucc
  set m := max P.totalDegree
    (Finset.univ.sup fun i : Fin (P.totalDegree + 1) ↦ (v i : MvPolynomial (Fin 1) K).totalDegree)
  have hmN : P.totalDegree ≤ m := le_max_left _ _
  let w : Fin (P.totalDegree + 1) → weylKernelDegree (weylDiffOp K (Fin 1) P) m := fun i ↦
    ⟨⟨(v i).1, (mem_restrictTotalDegree (Fin 1) m _).mpr <|
        (Finset.le_sup (f := fun j : Fin (P.totalDegree + 1) ↦
          (v j : MvPolynomial (Fin 1) K).totalDegree)
          (Finset.mem_univ i)).trans (le_max_right _ _)⟩,
      (v i).2⟩
  have hw : LinearIndependent K w := hv.of_comp (weylKernelDegreeToKer (weylDiffOp K (Fin 1) P) m)
  have hcard : P.totalDegree + 1 ≤
      Module.finrank K (weylKernelDegree (weylDiffOp K (Fin 1) P) m) := by
    simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank
  have hbound := finrank_weylKernelDegree_fin_le hP hmN
  rw [Nat.choose_one_right, Nat.choose_one_right] at hbound
  omega

/-- Over a characteristic-zero field `K`, the polynomial kernel of every nonzero one-variable
differential operator `weylDiffOp K (Fin 1) P` is finite-dimensional over `K`. -/
theorem finite_ker_weylDiffOp_fin_one
    {P : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) K)} (hP : P ≠ 0) :
    Module.Finite K (LinearMap.ker (weylDiffOp K (Fin 1) P)) :=
  Module.rank_lt_aleph0_iff.mp
    ((rank_ker_weylDiffOp_fin_one_le hP).trans_lt (Cardinal.natCast_lt_aleph0))

/-- Over a characteristic-zero field `K`, the polynomial kernel of a nonzero one-variable
differential operator `weylDiffOp K (Fin 1) P` has dimension at most its differential order
`P.totalDegree`. -/
theorem finrank_ker_weylDiffOp_fin_one_le
    {P : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) K)} (hP : P ≠ 0) :
    Module.finrank K (LinearMap.ker (weylDiffOp K (Fin 1) P)) ≤ P.totalDegree :=
  Module.finrank_le_of_rank_le (rank_ker_weylDiffOp_fin_one_le hP)

/-- Over a characteristic-zero field `K`, every nonzero operator in the one-variable polynomial
Weyl algebra `weylAlgebra K (Fin 1)` has finite-dimensional polynomial kernel. -/
theorem finite_ker_of_mem_weylAlgebra_fin_one
    {D : Module.End K (MvPolynomial (Fin 1) K)} (hD : D ∈ weylAlgebra K (Fin 1)) (hD0 : D ≠ 0) :
    Module.Finite K (LinearMap.ker D) := by
  have hrng : D ∈ LinearMap.range (weylDiffOp K (Fin 1)) := by
    rw [weylDiffOp_range_eq_weylAlgebra]
    exact hD
  obtain ⟨P, rfl⟩ := hrng
  have hP : P ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  exact finite_ker_weylDiffOp_fin_one hP

/-! ### Sharpness witnesses: exactness of the $O(m^{k - 1})$ exponent and characteristic zero -/

omit [CharZero K] in
/-- Over any field `K`, polynomials in the renamed variables `X 1, ..., X d` are annihilated by
`pderiv 0`. -/
theorem pderiv_zero_rename_succ {d : ℕ} (q : MvPolynomial (Fin d) K) :
    pderiv (0 : Fin (d + 1)) (rename Fin.succ q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p i ih =>
    simp [ih, pderiv_X_of_ne (Fin.succ_ne_zero i)]

/-- Over a characteristic-zero field `K`, any polynomial annihilated by `pderiv 0` is independent
of `X 0` and is recovered by substituting `X 0 ↦ 0` and renaming back via `Fin.succ`. -/
theorem rename_succ_aeval_cases_of_pderiv_zero {d : ℕ}
    {p : MvPolynomial (Fin (d + 1)) K} (hp : pderiv (0 : Fin (d + 1)) p = 0) :
    rename Fin.succ (aeval (Fin.cases (0 : MvPolynomial (Fin d) K) X) p) = p := by
  classical
  -- Step 1: every monomial in `p` has `X 0`-exponent zero since `char K = 0`.
  have h0_exp : ∀ s ∈ p.support, s 0 = 0 := by
    intro s hs
    by_contra hne
    set t : Fin (d + 1) →₀ ℕ := s - Finsupp.single 0 1
    have hts : t + Finsupp.single 0 1 = s := by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · simp only [t, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [t, Finsupp.single_eq_of_ne hi]
    have hcoeff : (pderiv (0 : Fin (d + 1)) p).coeff t = 0 := by rw [hp]; simp
    rw [coeff_pderiv, hts] at hcoeff
    have hcast_ne : ((t 0 : K) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mem_support_iff.mp hs) ((mul_eq_zero.mp hcoeff).resolve_right hcast_ne)
  -- Step 2: evaluate `X 0 ↦ 0` and rename back monomial-by-monomial.
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s 0 = 0 := h0_exp s hs
  rw [monomial_eq, map_mul, map_mul, aeval_C, algebraMap_eq, rename_C,
    Finsupp.prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hs0)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
  simp

/-- Over a characteristic-zero field `K`, variable renaming `rename Fin.succ` identifies polynomials
of total degree at most `m` in `d` variables with the degree-bounded polynomial solution space
`weylKernelDegree (weylPderiv K (0 : Fin (d + 1))) m`. -/
@[expose]
noncomputable def weylKernelDegreePderivZeroEquiv (d m : ℕ) :
    restrictTotalDegree (Fin d) K m ≃ₗ[K]
      weylKernelDegree (weylPderiv K (0 : Fin (d + 1))) m where
  toFun q :=
    ⟨⟨rename Fin.succ q.1, (mem_restrictTotalDegree (Fin (d + 1)) m _).mpr <|
        (totalDegree_rename_le Fin.succ q.1).trans
          ((mem_restrictTotalDegree (Fin d) m q.1).mp q.2)⟩,
      by
        rw [mem_weylKernelDegree_iff, weylPderiv_apply]
        exact pderiv_zero_rename_succ q.1⟩
  invFun p :=
    ⟨aeval (Fin.cases (0 : MvPolynomial (Fin d) K) X) p.1.1,
      aeval_mem_restrictTotalDegree (fun i ↦ by
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp) p.1.2⟩
  map_add' q₁ q₂ := Subtype.ext <| Subtype.ext <| map_add (rename Fin.succ) q₁.1 q₂.1
  map_smul' r q := Subtype.ext <| Subtype.ext <| by
    simp [smul_eq_C_mul]
  left_inv q := Subtype.ext <| by
    change aeval (Fin.cases (0 : MvPolynomial (Fin d) K) X) (rename Fin.succ q.1) = q.1
    rw [aeval_rename]
    have hcomp : Fin.cases (0 : MvPolynomial (Fin d) K) X ∘ Fin.succ = X := by
      ext j
      simp
    rw [hcomp, aeval_X_left]
    rfl
  right_inv p := Subtype.ext <| Subtype.ext <|
    rename_succ_aeval_cases_of_pderiv_zero p.2

/-- Applying `weylKernelDegreePderivZeroEquiv d m` renames the variables via `Fin.succ`. -/
@[simp, grind =]
theorem coe_weylKernelDegreePderivZeroEquiv_apply (d m : ℕ)
    (q : restrictTotalDegree (Fin d) K m) :
    ((weylKernelDegreePderivZeroEquiv (K := K) d m q :
        restrictTotalDegree (Fin (d + 1)) K m) : MvPolynomial (Fin (d + 1)) K) =
      rename Fin.succ q.1 :=
  rfl

/-- Applying `(weylKernelDegreePderivZeroEquiv d m).symm` evaluates `X 0` to `0` and shifts
`X j.succ` to `X j`. -/
@[simp, grind =]
theorem coe_weylKernelDegreePderivZeroEquiv_symm_apply (d m : ℕ)
    (p : weylKernelDegree (weylPderiv K (0 : Fin (d + 1))) m) :
    ((weylKernelDegreePderivZeroEquiv (K := K) d m).symm p : MvPolynomial (Fin d) K) =
      aeval (Fin.cases (0 : MvPolynomial (Fin d) K) X) p.1.1 :=
  rfl

/-- **Sharpness of the $O(m^{k - 1})$ exponent and exact bound**: over a characteristic-zero field
`K`, the nonzero order-one operator `weylPderiv K (0 : Fin (d + 1))` has bounded-degree polynomial
solution space of exact dimension $\binom{m + d}{d} = \binom{m + d + 1}{d + 1} - \binom{m + d}{d +
1}$ (for $m \ge 1$). -/
theorem finrank_weylKernelDegree_weylPderiv_zero (d m : ℕ) :
    Module.finrank K (weylKernelDegree (weylPderiv K (0 : Fin (d + 1))) m) = (m + d).choose d := by
  rw [← (weylKernelDegreePderivZeroEquiv (K := K) d m).finrank_eq,
    finrank_restrictTotalDegree_fin]

end KernelBound

section CharPSharpness

/-- Over a commutative semiring `k` of characteristic `p`, `weylPderiv k i` annihilates
$X_i^{p r}$ for every $r \in \mathbb{N}$. -/
theorem weylPderiv_X_pow_char_mul_eq_zero (k : Type*) [CommSemiring k] (p : ℕ) [CharP k p]
    {σ : Type*} (i : σ) (r : ℕ) :
    weylPderiv k i ((X i : MvPolynomial σ k) ^ (p * r)) = 0 := by
  rw [weylPderiv_apply, X_pow_eq_monomial, pderiv_monomial, Finsupp.single_eq_same, Nat.cast_mul,
    CharP.cast_eq_zero, zero_mul, mul_zero, map_zero]

/-- **Sharpness of characteristic zero (bounded-degree growth)**: over the prime field `ZMod p`,
the nonzero order-one operator `weylPderiv (ZMod p) (0 : Fin 1)` has degree-`m` polynomial kernel
of dimension at least $m / p + 1$, contradicting any uniform order bound and positive-density
vanishing. -/
theorem finrank_weylKernelDegree_weylPderiv_zmod_ge (p : ℕ) [Fact p.Prime] (m : ℕ) :
    m / p + 1 ≤
      Module.finrank (ZMod p) (weylKernelDegree (weylPderiv (ZMod p) (0 : Fin 1)) m) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let f : Fin (m / p + 1) → weylKernelDegree (weylPderiv (ZMod p) (0 : Fin 1)) m := fun j ↦
    ⟨⟨(X 0 : MvPolynomial (Fin 1) (ZMod p)) ^ (p * j.1), by
        rw [mem_restrictTotalDegree, X_pow_eq_monomial]
        refine (totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_single_index rfl]
        have hj : j.1 ≤ m / p := Nat.lt_succ_iff.mp j.2
        exact (Nat.mul_le_mul_left p hj).trans (Nat.mul_div_le m p)⟩,
      by
        rw [mem_weylKernelDegree_iff]
        exact weylPderiv_X_pow_char_mul_eq_zero (ZMod p) p 0 j.1⟩
  let emb : Fin (m / p + 1) → (Fin 1 →₀ ℕ) := fun j ↦ Finsupp.single 0 (p * j.1)
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ h
    have h0 := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) h
    simp only [emb, Finsupp.single_eq_same] at h0
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp_pos h0)
  have hli_ambient :
      LinearIndependent (ZMod p)
        (fun j : Fin (m / p + 1) ↦ ((f j : restrictTotalDegree (Fin 1) (ZMod p) m) :
          MvPolynomial (Fin 1) (ZMod p))) := by
    have hcomp :
        (fun j : Fin (m / p + 1) ↦ ((f j : restrictTotalDegree (Fin 1) (ZMod p) m) :
          MvPolynomial (Fin 1) (ZMod p))) =
          (basisMonomials (Fin 1) (ZMod p)) ∘ emb := by
      ext j
      simp [f, emb, X_pow_eq_monomial]
    rw [hcomp]
    exact (basisMonomials (Fin 1) (ZMod p)).linearIndependent.comp emb hemb_inj
  have hli : LinearIndependent (ZMod p) f :=
    hli_ambient.of_comp
      ((restrictTotalDegree (Fin 1) (ZMod p) m).subtype.comp
        (weylKernelDegree (weylPderiv (ZMod p) (0 : Fin 1)) m).subtype)
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- **Sharpness of characteristic zero (infinite-dimensional 1D kernel)**: over the prime field
`ZMod p`, the nonzero order-one operator `weylPderiv (ZMod p) (0 : Fin 1)` has an
infinite-dimensional polynomial kernel. -/
theorem not_finite_ker_weylPderiv_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Module.Finite (ZMod p) (LinearMap.ker (weylPderiv (ZMod p) (0 : Fin 1))) := by
  intro hfin
  set N := Module.finrank (ZMod p) (LinearMap.ker (weylPderiv (ZMod p) (0 : Fin 1)))
  set m := p * N
  have hge := finrank_weylKernelDegree_weylPderiv_zmod_ge p m
  have hdiv : m / p = N := Nat.mul_div_right N (Fact.out : p.Prime).pos
  rw [hdiv] at hge
  have hle :
      Module.finrank (ZMod p) (weylKernelDegree (weylPderiv (ZMod p) (0 : Fin 1)) m) ≤ N := by
    rw [← LinearMap.finrank_range_of_inj
      (weylKernelDegreeToKer_injective (weylPderiv (ZMod p) (0 : Fin 1)) m)]
    exact Submodule.finrank_le _
  omega

end CharPSharpness

end MvPolynomial
