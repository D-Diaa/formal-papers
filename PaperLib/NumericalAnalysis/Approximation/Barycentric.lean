/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.TensorMethod.CombTensorNetwork.Fourier
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Barycentric Lagrange Interpolation and Salzer Chebyshev–Lobatto Weights

This module develops the first (modified) and second (true) barycentric Lagrange interpolation
formulas over general fields and real vector spaces, establishes scale invariance and affine
rescaling of barycentric weight families extending Mathlib's `Lagrange.nodal` and
`Lagrange.nodalWeight`, and proves Salzer's closed-form barycentric weight formula for both the
descending Clenshaw–Curtis nodes on `[-1, 1]` and the ascending Chebyshev–Lobatto nodes on `[0, 1]`.

## Main definitions

* `Lagrange.IsScaledBarycentricWeight`: predicate asserting that a weight family is a nonzero
  scalar multiple of `Lagrange.nodalWeight` on `s`.
* `Lagrange.barycentricEval`: vector-valued second (true) barycentric evaluation over `ℝ`.
* `Polynomial.Chebyshev.lobattoBarycentricWeight`: Salzer's alternating Chebyshev–Lobatto weights
  with halved endpoints at `0` and `M`.

## Main results

* `Lagrange.nodalWeight_affine`, `Lagrange.IsScaledBarycentricWeight.nodalWeight`,
  `Lagrange.IsScaledBarycentricWeight.const_mul`, `Lagrange.IsScaledBarycentricWeight.affine`:
  affine rescaling and scaling closure of barycentric weight families.
* `Lagrange.eval_basis_eq_barycentric_first`, `Lagrange.nodalReconstruct_eq_barycentric_first`:
  scalar and vector-valued first barycentric interpolation identities away from the nodes.
* `Lagrange.eval_nodal_mul_sum_barycentric_denom`, `Lagrange.sum_barycentric_denom_ne_zero`:
  exact denominator identity and nonvanishing away from the nodes.
* `Lagrange.barycentricEval_node`, `Lagrange.barycentricEval_of_ne_nodes`,
  `Lagrange.barycentricEval_eq_nodalReconstruct`: nodal/non-nodal evaluation and global exactness
  for `Lagrange.barycentricEval`.
* `Polynomial.Chebyshev.lobattoBarycentricWeight_zero`,
  `Polynomial.Chebyshev.lobattoBarycentricWeight_last`,
  `Polynomial.Chebyshev.lobattoBarycentricWeight_interior`,
  `Polynomial.Chebyshev.lobattoBarycentricWeight_ne_zero`: endpoint, interior, and nonvanishing
  API for Salzer's weights.
* `Polynomial.Chebyshev.nodalWeight_clenshawCurtisNode`,
  `Polynomial.Chebyshev.isScaledBarycentricWeight_clenshawCurtisNode`: Salzer's theorem for
  `Polynomial.Chebyshev.clenshawCurtisNode` on `[-1, 1]`.
* `Polynomial.Chebyshev.nodalWeight_chebyshevLobattoNode`,
  `Polynomial.Chebyshev.isScaledBarycentricWeight_chebyshevLobattoNode`,
  `Polynomial.Chebyshev.barycentricEval_chebyshevLobattoNode_eq_nodalReconstruct`: Salzer's theorem
  and global barycentric exactness for `PaperLib.CombTensorNetwork.chebyshevLobattoNode` on
  `[0, 1]`.

## References

* J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange interpolation*, SIAM Rev. 46 (2004),
  no. 3, 501–517.
* H. E. Salzer, *Lagrangian interpolation at the Chebyshev points $x_{n,\nu} \equiv
  \cos(\nu\pi/n)$, $\nu = 0(1)n$; some unnoted advantages*, Comput. J. 15 (1972), no. 2, 156–159.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013, Chapter 5, ISBN 978-1-61197-239-9.

## Tags

barycentric interpolation, Lagrange interpolation, Chebyshev–Lobatto nodes, Clenshaw–Curtis nodes,
Salzer weights
-/

public section

open scoped Polynomial

namespace Lagrange

/-! ### Canonical barycentric weights and first barycentric formula -/

section BarycentricWeight

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- Affine scaling of canonical barycentric weights: under `k ↦ t₀ + dt * ξ k` with `dt ≠ 0`,
`Lagrange.nodalWeight` scales by `(dt ^ (s.erase j).card)⁻¹`. -/
theorem nodalWeight_affine (s : Finset ι) (ξ : ι → F) {t₀ dt : F} (hdt : dt ≠ 0) (j : ι) :
    Lagrange.nodalWeight s (fun k ↦ t₀ + dt * ξ k) j =
      (dt ^ (s.erase j).card)⁻¹ * Lagrange.nodalWeight s ξ j := by
  have hterm : ∀ k : ι,
      ((t₀ + dt * ξ j) - (t₀ + dt * ξ k))⁻¹ = dt⁻¹ * (ξ j - ξ k)⁻¹ := fun k ↦ by
    apply mul_left_cancel₀ hdt
    rw [← mul_assoc, mul_inv_cancel₀ hdt, one_mul,
      show (t₀ + dt * ξ j) - (t₀ + dt * ξ k) = dt * (ξ j - ξ k) by ring,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hdt, one_mul]
  simp only [Lagrange.nodalWeight, hterm, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]

/-- **First barycentric formula (basis form)**: for `j ∈ s` and `t ≠ ξ j`,
`(Lagrange.basis s ξ j).eval t` equals
`(Lagrange.nodal s ξ).eval t * (Lagrange.nodalWeight s ξ j / (t - ξ j))`. -/
theorem eval_basis_eq_barycentric_first {s : Finset ι} {ξ : ι → F} {j : ι} {t : F}
    (hj : j ∈ s) (ht : t ≠ ξ j) :
    (Lagrange.basis s ξ j).eval t =
      (Lagrange.nodal s ξ).eval t * (Lagrange.nodalWeight s ξ j / (t - ξ j)) := by
  rw [div_eq_mul_inv]
  exact Lagrange.eval_basis_not_at_node hj ht

/-- Predicate stating that `w : ι → F` is a nonzero scalar multiple of
`Lagrange.nodalWeight s ξ` on `s`. -/
@[expose]
def IsScaledBarycentricWeight (s : Finset ι) (ξ w : ι → F) : Prop :=
  ∃ α : F, α ≠ 0 ∧ ∀ j ∈ s, w j = α * Lagrange.nodalWeight s ξ j

/-- Definitional formula for `Lagrange.IsScaledBarycentricWeight`. -/
theorem isScaledBarycentricWeight_def (s : Finset ι) (ξ w : ι → F) :
    IsScaledBarycentricWeight s ξ w =
      (∃ α : F, α ≠ 0 ∧ ∀ j ∈ s, w j = α * Lagrange.nodalWeight s ξ j) := rfl

/-- Characterization of `Lagrange.IsScaledBarycentricWeight`. -/
theorem isScaledBarycentricWeight_iff (s : Finset ι) (ξ w : ι → F) :
    IsScaledBarycentricWeight s ξ w ↔
      ∃ α : F, α ≠ 0 ∧ ∀ j ∈ s, w j = α * Lagrange.nodalWeight s ξ j := Iff.rfl

/-- `Lagrange.nodalWeight s ξ` is a scaled barycentric weight family for `(s, ξ)` with
unit scaling factor `1`. -/
theorem IsScaledBarycentricWeight.nodalWeight (s : Finset ι) (ξ : ι → F) :
    IsScaledBarycentricWeight s ξ (Lagrange.nodalWeight s ξ) :=
  ⟨1, one_ne_zero, fun _ _ ↦ (one_mul _).symm⟩

/-- Multiplying a scaled barycentric weight family by a nonzero scalar `c ≠ 0` preserves
`Lagrange.IsScaledBarycentricWeight`. -/
theorem IsScaledBarycentricWeight.const_mul {s : Finset ι} {ξ w : ι → F}
    (hw : IsScaledBarycentricWeight s ξ w) {c : F} (hc : c ≠ 0) :
    IsScaledBarycentricWeight s ξ (fun j ↦ c * w j) := by
  obtain ⟨α, hα, hwα⟩ := hw
  exact ⟨c * α, mul_ne_zero hc hα, fun j hj ↦ by dsimp only; rw [hwα j hj, mul_assoc]⟩

/-- Affine-rescaling invariance of `Lagrange.IsScaledBarycentricWeight`: if `w` is a scaled
barycentric weight family for `(s, ξ)` and `dt ≠ 0`, then `w` is also a scaled barycentric weight
family for `(s, fun k ↦ t₀ + dt * ξ k)`. -/
theorem IsScaledBarycentricWeight.affine {s : Finset ι} {ξ w : ι → F}
    (hw : IsScaledBarycentricWeight s ξ w) (t₀ : F) {dt : F} (hdt : dt ≠ 0) :
    IsScaledBarycentricWeight s (fun k ↦ t₀ + dt * ξ k) w := by
  obtain ⟨α, hα, hwα⟩ := hw
  refine ⟨α * dt ^ (s.card - 1), mul_ne_zero hα (pow_ne_zero _ hdt), fun j hj ↦ ?_⟩
  have hcard : (s.erase j).card = s.card - 1 := Finset.card_erase_of_mem hj
  have hpow : dt ^ (s.card - 1) ≠ 0 := pow_ne_zero _ hdt
  rw [nodalWeight_affine s ξ hdt j, hcard, hwα j hj, mul_assoc,
    ← mul_assoc (dt ^ (s.card - 1)), mul_inv_cancel₀ hpow, one_mul]

/-- Exact barycentric denominator identity: for `s.Nonempty`, `Set.InjOn ξ s`,
`w j = α * Lagrange.nodalWeight s ξ j` on `s`, and `∀ j ∈ s, t ≠ ξ j`, multiplying the barycentric
denominator `∑ k ∈ s, w k / (t - ξ k)` by `(Lagrange.nodal s ξ).eval t` yields `α`. -/
theorem eval_nodal_mul_sum_barycentric_denom {s : Finset ι} {ξ w : ι → F} {α t : F}
    (hs : s.Nonempty) (hξ : Set.InjOn ξ s)
    (hw : ∀ j ∈ s, w j = α * Lagrange.nodalWeight s ξ j) (ht : ∀ j ∈ s, t ≠ ξ j) :
    (Lagrange.nodal s ξ).eval t * ∑ k ∈ s, w k / (t - ξ k) = α := by
  have hsum : ∑ k ∈ s, (Lagrange.basis s ξ k).eval t = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hξ hs, Polynomial.eval_one]
  calc (Lagrange.nodal s ξ).eval t * ∑ k ∈ s, w k / (t - ξ k)
      = ∑ k ∈ s, (Lagrange.nodal s ξ).eval t * (w k / (t - ξ k)) := Finset.mul_sum _ _ _
    _ = ∑ k ∈ s, α * ((Lagrange.nodal s ξ).eval t * (Lagrange.nodalWeight s ξ k / (t - ξ k))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hw k hk, mul_div_assoc]; ring
    _ = ∑ k ∈ s, α * (Lagrange.basis s ξ k).eval t := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← eval_basis_eq_barycentric_first hk (ht k hk)]
    _ = α * ∑ k ∈ s, (Lagrange.basis s ξ k).eval t := (Finset.mul_sum _ _ _).symm
    _ = α := by rw [hsum, mul_one]

/-- **Nonvanishing of the barycentric denominator**: for `s.Nonempty`, `Set.InjOn ξ s`,
`IsScaledBarycentricWeight s ξ w`, and `∀ j ∈ s, t ≠ ξ j`, the denominator
`∑ k ∈ s, w k / (t - ξ k)` is nonzero. -/
theorem sum_barycentric_denom_ne_zero {s : Finset ι} {ξ w : ι → F} {t : F}
    (hs : s.Nonempty) (hξ : Set.InjOn ξ s) (hw : IsScaledBarycentricWeight s ξ w)
    (ht : ∀ j ∈ s, t ≠ ξ j) :
    ∑ k ∈ s, w k / (t - ξ k) ≠ 0 := by
  obtain ⟨α, hα, hwα⟩ := hw
  exact right_ne_zero_of_mul
    (eval_nodal_mul_sum_barycentric_denom hs hξ hwα ht ▸ hα)

end BarycentricWeight

/-! ### Vector-valued first and second barycentric evaluation -/

section VectorBarycentric

variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **First barycentric formula (vector-valued reconstruction)**: away from all nodes `ξ j`,
`Lagrange.nodalReconstruct ξ v t` factors through `(Lagrange.nodal Finset.univ ξ).eval t`. -/
theorem nodalReconstruct_eq_barycentric_first (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E)
    {t : ℝ} (ht : ∀ j : Fin (M + 1), t ≠ ξ j) :
    nodalReconstruct ξ v t =
      (Lagrange.nodal Finset.univ ξ).eval t •
        ∑ j : Fin (M + 1), (Lagrange.nodalWeight Finset.univ ξ j / (t - ξ j)) • v j := by
  rw [nodalReconstruct_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_basis_eq_barycentric_first (Finset.mem_univ j) (ht j), mul_smul]

/-- **Second (true) barycentric evaluation** of nodal data `v : Fin (M + 1) → E` at `t : ℝ`
using nodes `ξ : Fin (M + 1) → ℝ` and barycentric weights `w : Fin (M + 1) → ℝ`: returns `v j`
when `t = ξ j` for some `j`, and
`(∑ k, w k / (t - ξ k))⁻¹ • ∑ j, (w j / (t - ξ j)) • v j` away from the nodes. -/
@[expose]
noncomputable def barycentricEval (ξ w : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) : E := by
  classical
  exact if h : ∃ j : Fin (M + 1), t = ξ j then v h.choose
    else (∑ k : Fin (M + 1), w k / (t - ξ k))⁻¹ • ∑ j : Fin (M + 1), (w j / (t - ξ j)) • v j

/-- Definitional unfolding of `Lagrange.barycentricEval`. -/
theorem barycentricEval_def (ξ w : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) :
    barycentricEval ξ w v t =
      have := Classical.propDecidable (∃ j : Fin (M + 1), t = ξ j)
      if h : ∃ j : Fin (M + 1), t = ξ j then v h.choose
      else (∑ k : Fin (M + 1), w k / (t - ξ k))⁻¹ •
        ∑ j : Fin (M + 1), (w j / (t - ξ j)) • v j := by
  unfold barycentricEval
  congr

/-- At each node `ξ j` of an injective family `ξ`, `Lagrange.barycentricEval` returns `v j`. -/
@[simp]
theorem barycentricEval_node {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (w : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (j : Fin (M + 1)) :
    barycentricEval ξ w v (ξ j) = v j := by
  classical
  unfold barycentricEval
  have hex : ∃ k : Fin (M + 1), ξ j = ξ k := ⟨j, rfl⟩
  rw [dite_eq_left hex, hξ hex.choose_spec.symm]

/-- Non-nodal evaluation formula for `Lagrange.barycentricEval` when `∀ j, t ≠ ξ j`. -/
theorem barycentricEval_of_ne_nodes (ξ w : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) {t : ℝ}
    (ht : ∀ j : Fin (M + 1), t ≠ ξ j) :
    barycentricEval ξ w v t =
      (∑ k : Fin (M + 1), w k / (t - ξ k))⁻¹ •
        ∑ j : Fin (M + 1), (w j / (t - ξ j)) • v j := by
  classical
  unfold barycentricEval
  have hnot : ¬∃ j : Fin (M + 1), t = ξ j := fun ⟨j, hj⟩ ↦ ht j hj
  rw [dite_eq_right hnot]

/-- **Global exactness of the second barycentric formula**: for pairwise distinct nodes
`ξ : Fin (M + 1) → ℝ` and any scaled barycentric weight family `w`, `Lagrange.barycentricEval`
agrees everywhere on `ℝ` with `Lagrange.nodalReconstruct`. -/
theorem barycentricEval_eq_nodalReconstruct {ξ w : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hw : IsScaledBarycentricWeight Finset.univ ξ w)
    (v : Fin (M + 1) → E) (t : ℝ) :
    barycentricEval ξ w v t = nodalReconstruct ξ v t := by
  by_cases hhit : ∃ j : Fin (M + 1), t = ξ j
  · obtain ⟨j, rfl⟩ := hhit
    rw [barycentricEval_node hξ, nodalReconstruct_node hξ]
  · push Not at hhit
    rw [barycentricEval_of_ne_nodes ξ w v hhit]
    obtain ⟨α, hα, hwα⟩ := hw
    have hprod :
        (Lagrange.nodal Finset.univ ξ).eval t * ∑ k : Fin (M + 1), w k / (t - ξ k) = α :=
      eval_nodal_mul_sum_barycentric_denom Finset.univ_nonempty hξ.injOn hwα
        (fun j _ ↦ hhit j)
    have hden_ne : ∑ k : Fin (M + 1), w k / (t - ξ k) ≠ 0 :=
      right_ne_zero_of_mul (hprod ▸ hα)
    have hinv :
        (∑ k : Fin (M + 1), w k / (t - ξ k))⁻¹ = α⁻¹ * (Lagrange.nodal Finset.univ ξ).eval t := by
      apply mul_right_cancel₀ hden_ne
      rw [inv_mul_cancel₀ hden_ne, mul_assoc, hprod, inv_mul_cancel₀ hα]
    rw [hinv, Finset.smul_sum, nodalReconstruct_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hwα j (Finset.mem_univ j), smul_smul]
    congr 1
    have hscalar :
        α⁻¹ * (Lagrange.nodal Finset.univ ξ).eval t *
            (α * Lagrange.nodalWeight Finset.univ ξ j / (t - ξ j)) =
          (Lagrange.nodal Finset.univ ξ).eval t *
            (Lagrange.nodalWeight Finset.univ ξ j / (t - ξ j)) := by
      field_simp [hα]
    rw [hscalar, ← eval_basis_eq_barycentric_first (Finset.mem_univ j) (hhit j)]

end VectorBarycentric

end Lagrange

namespace Polynomial.Chebyshev

/-! ### Salzer's Chebyshev–Lobatto barycentric weights on `[-1, 1]` and `[0, 1]` -/

/-- **Salzer's Chebyshev–Lobatto barycentric weights** (Salzer, 1972; Berrut and Trefethen, 2004):
`(-1) ^ j` for interior indices `0 < j < M`, and `(1 / 2) * (-1) ^ j` at the endpoints `j = 0` and
`j = M`. -/
@[expose]
noncomputable def lobattoBarycentricWeight (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  (if (j : ℕ) = 0 ∨ (j : ℕ) = M then (1 / 2 : ℝ) else 1) * (-1 : ℝ) ^ (j : ℕ)

/-- Definitional formula for `Polynomial.Chebyshev.lobattoBarycentricWeight`. -/
theorem lobattoBarycentricWeight_def (M : ℕ) (j : Fin (M + 1)) :
    lobattoBarycentricWeight M j =
      (if (j : ℕ) = 0 ∨ (j : ℕ) = M then (1 / 2 : ℝ) else 1) * (-1 : ℝ) ^ (j : ℕ) := rfl

/-- Left endpoint value `lobattoBarycentricWeight M 0 = 1 / 2` for `1 ≤ M`. -/
@[simp, grind =]
theorem lobattoBarycentricWeight_zero {M : ℕ} (hM : 1 ≤ M) :
    lobattoBarycentricWeight M 0 = 1 / 2 := by
  have h0M : (0 : ℕ) ≠ M := by omega
  simp [lobattoBarycentricWeight_def, h0M]

/-- Right endpoint value `lobattoBarycentricWeight M (Fin.last M) = (1 / 2) * (-1) ^ M` for
`1 ≤ M`. -/
@[simp, grind =]
theorem lobattoBarycentricWeight_last {M : ℕ} (hM : 1 ≤ M) :
    lobattoBarycentricWeight M (Fin.last M) = (1 / 2 : ℝ) * (-1 : ℝ) ^ M := by
  have hM0 : M ≠ 0 := by omega
  simp [lobattoBarycentricWeight_def, hM0]

/-- At interior indices `0 < j < M`, `lobattoBarycentricWeight M j = (-1) ^ j`. -/
theorem lobattoBarycentricWeight_interior {M : ℕ} {j : Fin (M + 1)}
    (hj0 : 0 < (j : ℕ)) (hjM : (j : ℕ) < M) :
    lobattoBarycentricWeight M j = (-1 : ℝ) ^ (j : ℕ) := by
  have hne0 : (j : ℕ) ≠ 0 := by omega
  have hneM : (j : ℕ) ≠ M := by omega
  simp [lobattoBarycentricWeight_def, hne0, hneM]

/-- Every Salzer Chebyshev–Lobatto weight is nonzero. -/
theorem lobattoBarycentricWeight_ne_zero (M : ℕ) (j : Fin (M + 1)) :
    lobattoBarycentricWeight M j ≠ 0 := by
  rw [lobattoBarycentricWeight_def]
  refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
  split_ifs <;> norm_num

private theorem clenshawCurtisNode_last {M : ℕ} (hM : 1 ≤ M) :
    clenshawCurtisNode M (Fin.last M) = -1 := by
  rw [clenshawCurtisNode_def, Fin.val_last]
  exact node_eq_neg_one (by omega)

private theorem eval_T_clenshawCurtisNode (M : ℕ) (j : Fin (M + 1)) :
    (T ℝ M).eval (clenshawCurtisNode M j) = (-1 : ℝ) ^ (j : ℕ) := by
  rw [clenshawCurtisNode_def]
  exact eval_T_real_node (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.isLt))

private theorem eval_derivative_T_clenshawCurtisNode_interior {M : ℕ} {j : Fin (M + 1)}
    (hj0 : 0 < (j : ℕ)) (hjM : (j : ℕ) < M) :
    (T ℝ M).derivative.eval (clenshawCurtisNode M j) = 0 := by
  have hM1 : (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by omega
  have hroot : clenshawCurtisNode M j ∈ (U ℝ (M - 1 : ℕ)).roots := by
    rw [roots_U_real (M - 1), Finset.mem_val, Finset.mem_image]
    refine ⟨(j : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [clenshawCurtisNode_eq_cos]
    congr 1
    have h1 : (((j : ℕ) - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast (by omega : j.1 - 1 + 1 = j.1)
    have h2 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
      exact_mod_cast (by omega : M - 1 + 1 = M)
    rw [h1, h2]
  have hevalU : (U ℝ (M - 1 : ℕ)).eval (clenshawCurtisNode M j) = 0 :=
    (Polynomial.mem_roots (U_ne_zero (R := ℝ) ((M - 1 : ℕ) : ℤ) (by omega))).mp hroot
  rw [T_derivative_eq_U, hM1]
  simp [hevalU]

private theorem nodal_clenshawCurtisNode_eq {M : ℕ} (hM : 1 ≤ M) :
    Lagrange.nodal Finset.univ (clenshawCurtisNode M) =
      Polynomial.C (((M : ℝ) * (2 : ℝ) ^ (M - 1))⁻¹) *
        ((Polynomial.X ^ 2 - 1) * (T ℝ M).derivative) := by
  set Q : ℝ[X] := (Polynomial.X ^ 2 - 1) * (T ℝ M).derivative
  set c : ℝ := ((M : ℝ) * (2 : ℝ) ^ (M - 1))⁻¹
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc_ne : c ≠ 0 := inv_ne_zero (mul_ne_zero hM_ne h2_ne)
  have hM1 : (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by omega
  have hdT : (T ℝ M).derivative = Polynomial.C (M : ℝ) * U ℝ (M - 1 : ℕ) := by
    rw [T_derivative_eq_U, hM1, Polynomial.C_eq_natCast]
    norm_cast
  have hX2_deg : (Polynomial.X ^ 2 - 1 : ℝ[X]).degree = 2 := by
    have hlt : (1 : ℝ[X]).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by simp
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt]; simp
  have hX2_lc : (Polynomial.X ^ 2 - 1 : ℝ[X]).leadingCoeff = 1 := by
    have hlt : (1 : ℝ[X]).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by simp
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt]; simp
  have hdT_deg : (T ℝ M).derivative.degree = (M - 1 : ℕ) := by
    rw [hdT, Polynomial.degree_C_mul hM_ne, degree_U_natCast]
  have hdT_lc : (T ℝ M).derivative.leadingCoeff = (M : ℝ) * (2 : ℝ) ^ (M - 1) := by
    rw [hdT, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, leadingCoeff_U_natCast]
  have hQ_deg : Q.degree = (M + 1 : ℕ) := by
    rw [Polynomial.degree_mul, hX2_deg, hdT_deg]
    exact_mod_cast (show 2 + (M - 1) = M + 1 by omega)
  have hQ_lc : Q.leadingCoeff = (M : ℝ) * (2 : ℝ) ^ (M - 1) := by
    rw [Polynomial.leadingCoeff_mul, hX2_lc, one_mul, hdT_lc]
  apply Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (injective_clenshawCurtisNode M).injOn
  · simp
  · rw [Lagrange.degree_nodal, Polynomial.degree_C_mul hc_ne, hQ_deg, Finset.card_univ,
      Fintype.card_fin]
  · rw [Lagrange.nodal_monic.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hQ_lc, inv_mul_cancel₀ (mul_ne_zero hM_ne h2_ne)]
  · intro j _
    rw [Lagrange.eval_nodal_at_node (Finset.mem_univ j)]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    by_cases hj0 : (j : ℕ) = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, clenshawCurtisNode_zero]; ring
    · by_cases hjM : (j : ℕ) = M
      · have hj_eq : j = Fin.last M := Fin.ext hjM
        rw [hj_eq, clenshawCurtisNode_last hM]; ring
      · have h_int : (T ℝ M).derivative.eval (clenshawCurtisNode M j) = 0 :=
          eval_derivative_T_clenshawCurtisNode_interior (by omega) (by omega)
        rw [h_int]; ring

private theorem derivative_X_sq_sub_one_mul_derivative_T (M : ℕ) :
    ((Polynomial.X ^ 2 - 1 : ℝ[X]) * (T ℝ M).derivative).derivative =
      Polynomial.C ((M : ℝ) ^ 2) * T ℝ M + Polynomial.X * (T ℝ M).derivative := by
  have hde := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (M : ℤ)
  rw [Function.iterate_succ_apply', Function.iterate_one] at hde
  have hneg :
      (Polynomial.X ^ 2 - 1 : ℝ[X]) * (T ℝ M).derivative.derivative =
        ((M : ℤ) ^ 2 : ℝ[X]) * T ℝ M - Polynomial.X * (T ℝ M).derivative := by
    linear_combination -hde
  have hdX2 : (Polynomial.X ^ 2 - 1 : ℝ[X]).derivative = 2 * Polynomial.X := by
    simp [Polynomial.derivative_pow, Polynomial.C_ofNat]
  calc ((Polynomial.X ^ 2 - 1 : ℝ[X]) * (T ℝ M).derivative).derivative
      = (Polynomial.X ^ 2 - 1 : ℝ[X]).derivative * (T ℝ M).derivative +
          (Polynomial.X ^ 2 - 1 : ℝ[X]) * (T ℝ M).derivative.derivative :=
        Polynomial.derivative_mul
    _ = 2 * Polynomial.X * (T ℝ M).derivative +
          (((M : ℤ) ^ 2 : ℝ[X]) * T ℝ M - Polynomial.X * (T ℝ M).derivative) := by
        rw [hdX2, hneg]
    _ = Polynomial.C ((M : ℝ) ^ 2) * T ℝ M + Polynomial.X * (T ℝ M).derivative := by
        rw [map_pow, Polynomial.C_eq_natCast]
        push_cast
        ring

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]

private lemma eval_derivative_T_neg_one {M : ℕ} (hM : 1 ≤ M) :
    (T ℝ M).derivative.eval (-1) = -(M : ℝ) ^ 2 * (-1 : ℝ) ^ M := by
  have hM1 : (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by omega
  rw [T_derivative_eq_U, hM1]
  simp only [Polynomial.eval_mul, Polynomial.eval_intCast, U_eval_neg_one,
    Int.cast_negOnePow_natCast]
  have hpow : (-1 : ℝ) ^ M = -((-1 : ℝ) ^ (M - 1)) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  push_cast
  have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    exact_mod_cast (by omega : M - 1 + 1 = M)
  rw [hcast]
  ring

/-- **Salzer's theorem on `[-1, 1]`**: for `1 ≤ M` and every `j : Fin (M + 1)`, the canonical
barycentric weight `Lagrange.nodalWeight Finset.univ (clenshawCurtisNode M) j` equals
`((2 : ℝ) ^ (M - 1) / M) * lobattoBarycentricWeight M j`. -/
theorem nodalWeight_clenshawCurtisNode {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    Lagrange.nodalWeight Finset.univ (clenshawCurtisNode M) j =
      ((2 : ℝ) ^ (M - 1) / (M : ℝ)) * lobattoBarycentricWeight M j := by
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),
    nodal_clenshawCurtisNode_eq hM, Polynomial.derivative_C_mul,
    derivative_X_sq_sub_one_mul_derivative_T]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  by_cases hj0 : (j : ℕ) = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    rw [hj_eq, clenshawCurtisNode_zero, T_eval_one, derivative_T_eval_one,
      lobattoBarycentricWeight_zero hM]
    push_cast
    field_simp [hM_ne, h2_ne]
    ring
  · by_cases hjM : (j : ℕ) = M
    · have hj_eq : j = Fin.last M := Fin.ext hjM
      have hT_neg1 : (T ℝ M).eval (-1) = (-1 : ℝ) ^ M := by
        have h := eval_T_clenshawCurtisNode M (Fin.last M)
        rwa [clenshawCurtisNode_last hM, Fin.val_last] at h
      have hnegM_ne : (-1 : ℝ) ^ M ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hj_eq, clenshawCurtisNode_last hM, hT_neg1, eval_derivative_T_neg_one hM,
        lobattoBarycentricWeight_last hM]
      field_simp [hM_ne, h2_ne, hnegM_ne]
      rw [neg_one_pow_sq M]
      ring
    · have hj_pos : 0 < (j : ℕ) := by omega
      have hj_lt : (j : ℕ) < M := by omega
      have hnegj_ne : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [eval_T_clenshawCurtisNode M j, eval_derivative_T_clenshawCurtisNode_interior hj_pos hj_lt,
        lobattoBarycentricWeight_interior hj_pos hj_lt, mul_zero, add_zero]
      field_simp [hM_ne, h2_ne, hnegj_ne]
      rw [neg_one_pow_sq (j : ℕ)]

/-- For `1 ≤ M`, Salzer's weights `lobattoBarycentricWeight M` form a scaled barycentric weight
family for `clenshawCurtisNode M` on `[-1, 1]`. -/
theorem isScaledBarycentricWeight_clenshawCurtisNode {M : ℕ} (hM : 1 ≤ M) :
    Lagrange.IsScaledBarycentricWeight Finset.univ (clenshawCurtisNode M)
      (lobattoBarycentricWeight M) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨(M : ℝ) / (2 : ℝ) ^ (M - 1), div_ne_zero hM_ne h2_ne, fun j _ ↦ ?_⟩
  rw [nodalWeight_clenshawCurtisNode hM j]
  field_simp [hM_ne, h2_ne]

section CombNodes

open PaperLib

private theorem chebyshevLobattoNode_eq_affine_clenshawCurtisNode (M : ℕ) :
    CombTensorNetwork.chebyshevLobattoNode M =
      fun k ↦ (1 / 2 : ℝ) + (-1 / 2 : ℝ) * clenshawCurtisNode M k := by
  ext k
  rw [CombTensorNetwork.chebyshevLobattoNode_def, clenshawCurtisNode_eq_cos, mul_comm Real.pi]
  ring

/-- **Salzer's theorem on `[0, 1]`**: for `1 ≤ M` and every `j : Fin (M + 1)`, the canonical
barycentric weight of the ascending Chebyshev–Lobatto nodes
`PaperLib.CombTensorNetwork.chebyshevLobattoNode M` equals
`((-1) ^ M * 2 ^ (2 * M - 1) / M) * lobattoBarycentricWeight M j`. -/
theorem nodalWeight_chebyshevLobattoNode {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    Lagrange.nodalWeight Finset.univ (CombTensorNetwork.chebyshevLobattoNode M) j =
      ((-1 : ℝ) ^ M * (2 : ℝ) ^ (2 * M - 1) / (M : ℝ)) * lobattoBarycentricWeight M j := by
  rw [chebyshevLobattoNode_eq_affine_clenshawCurtisNode M,
    Lagrange.nodalWeight_affine Finset.univ (clenshawCurtisNode M) (by norm_num) j,
    nodalWeight_clenshawCurtisNode hM j]
  have hcard : ((Finset.univ : Finset (Fin (M + 1))).erase j).card = M := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hinv_half : ((-1 / 2 : ℝ) ^ M)⁻¹ = (-1 : ℝ) ^ M * (2 : ℝ) ^ M := by
    rw [← inv_pow, show (-1 / 2 : ℝ)⁻¹ = (-1 : ℝ) * 2 by norm_num, mul_pow]
  have hpow2 : (2 : ℝ) ^ M * (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (2 * M - 1) := by
    rw [← pow_add, show M + (M - 1) = 2 * M - 1 by omega]
  rw [hcard, hinv_half]
  calc (-1 : ℝ) ^ M * (2 : ℝ) ^ M * ((2 : ℝ) ^ (M - 1) / (M : ℝ) * lobattoBarycentricWeight M j)
      = (-1 : ℝ) ^ M * ((2 : ℝ) ^ M * (2 : ℝ) ^ (M - 1)) / (M : ℝ) *
          lobattoBarycentricWeight M j := by ring
    _ = ((-1 : ℝ) ^ M * (2 : ℝ) ^ (2 * M - 1) / (M : ℝ)) * lobattoBarycentricWeight M j := by
        rw [hpow2]

/-- For `1 ≤ M`, Salzer's weights `lobattoBarycentricWeight M` form a scaled barycentric weight
family for `PaperLib.CombTensorNetwork.chebyshevLobattoNode M` on `[0, 1]`. -/
theorem isScaledBarycentricWeight_chebyshevLobattoNode {M : ℕ} (hM : 1 ≤ M) :
    Lagrange.IsScaledBarycentricWeight Finset.univ (CombTensorNetwork.chebyshevLobattoNode M)
      (lobattoBarycentricWeight M) := by
  rw [chebyshevLobattoNode_eq_affine_clenshawCurtisNode M]
  exact (isScaledBarycentricWeight_clenshawCurtisNode hM).affine (1 / 2 : ℝ) (by norm_num)

/-- **Global barycentric exactness on `[0, 1]`**: for `1 ≤ M`, vector-valued second barycentric
evaluation at `PaperLib.CombTensorNetwork.chebyshevLobattoNode M` with Salzer's weights
`lobattoBarycentricWeight M` equals `Lagrange.nodalReconstruct` at every `t : ℝ`. -/
theorem barycentricEval_chebyshevLobattoNode_eq_nodalReconstruct {M : ℕ} (hM : 1 ≤ M)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin (M + 1) → E) (t : ℝ) :
    Lagrange.barycentricEval (CombTensorNetwork.chebyshevLobattoNode M)
        (lobattoBarycentricWeight M) v t =
      Lagrange.nodalReconstruct (CombTensorNetwork.chebyshevLobattoNode M) v t :=
  Lagrange.barycentricEval_eq_nodalReconstruct
    (CombTensorNetwork.chebyshevLobattoNode_injective M)
    (isScaledBarycentricWeight_chebyshevLobattoNode hM) v t

end CombNodes

end Polynomial.Chebyshev
