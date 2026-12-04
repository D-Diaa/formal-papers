/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.RecursiveSymmDiff.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Four-Point Central Third Directional Differences and Convergence

Defines the four-point third-order central directional difference stencil
`ContDiff.centralThirdDiff4`, establishes its algebraic laws and polynomial/multilinear exactness,
and proves $\mathcal{O}(\varepsilon^2)$ convergence to `iteratedFDeriv ℝ 3 f u (fun _ ↦ v)` with
sharp universal constant `1 / 4` at `C⁵` regularity via a Peano integral kernel.

## Main declarations

* `ContDiff.centralThirdDiff4`, `ContDiff.centralThirdDiff4_def`,
  `ContDiff.centralThirdDiff4_apply`, `ContDiff.centralThirdDiff4_zero_step`,
  `ContDiff.centralThirdDiff4_zero_dir`, `ContDiff.centralThirdDiff4_neg_step`,
  `ContDiff.centralThirdDiff4_neg_dir`, `ContDiff.centralThirdDiff4_smul_dir`,
  `ContDiff.centralThirdDiff4_const`, `ContDiff.centralThirdDiff4_add`,
  `ContDiff.centralThirdDiff4_neg`, `ContDiff.centralThirdDiff4_sub`,
  `ContDiff.centralThirdDiff4_smul`, `ContDiff.centralThirdDiff4_affine`,
  `ContDiff.centralThirdDiff4_multilinear_diag_eq_zero_of_lt`,
  `ContDiff.centralThirdDiff4_multilinear_diag_eq_six_smul`,
  `ContDiff.centralThirdDiff4_continuousMultilinear_diag_eq_zero_of_lt`,
  `ContDiff.centralThirdDiff4_continuousMultilinear_diag_eq_six_smul`,
  `ContDiff.centralThirdDiff4_polynomial_of_natDegree_le_two`,
  `ContDiff.centralThirdDiff4_polynomial_of_natDegree_le_three`,
  `ContDiff.centralThirdDiff4_pow_three`.
* `ContDiff.norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall`,
  `ContDiff.norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_closedBall`,
  `ContDiff.norm_centralThirdDiff4_sub_iteratedFDeriv_le`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ContDiff Topology

namespace ContDiff

/-! ### 1. Four-point third-order central directional stencil -/

section CentralThirdAlgebra

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Four-point third-order central directional difference stencil of `f : E → F` at basepoint `u`
in direction `v` with step `ε`:
`(2 * ε ^ 3)⁻¹ • (-f (u - (2 * ε) • v) + 2 • f (u - ε • v) - 2 • f (u + ε • v) +`
`f (u + (2 * ε) • v))`. -/
def centralThirdDiff4 (f : E → F) (ε : ℝ) (v u : E) : F :=
  (2 * ε ^ 3)⁻¹ •
    (-f (u - (2 * ε) • v) + (2 : ℝ) • f (u - ε • v) - (2 : ℝ) • f (u + ε • v) +
      f (u + (2 * ε) • v))

/-- Definitional unfolding of `ContDiff.centralThirdDiff4`. -/
theorem centralThirdDiff4_def (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 f ε v u =
      (2 * ε ^ 3)⁻¹ •
        (-f (u - (2 * ε) • v) + (2 : ℝ) • f (u - ε • v) - (2 : ℝ) • f (u + ε • v) +
          f (u + (2 * ε) • v)) := rfl

/-- Pointwise evaluation formula for `ContDiff.centralThirdDiff4`. -/
@[simp, grind =]
theorem centralThirdDiff4_apply (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 f ε v u =
      (2 * ε ^ 3)⁻¹ •
        (-f (u - (2 * ε) • v) + (2 : ℝ) • f (u - ε • v) - (2 : ℝ) • f (u + ε • v) +
          f (u + (2 * ε) • v)) := rfl

@[simp high]
theorem centralThirdDiff4_zero_step (f : E → F) (v u : E) :
    centralThirdDiff4 f 0 v u = 0 := by
  simp

@[simp high]
theorem centralThirdDiff4_zero_dir (f : E → F) (ε : ℝ) (u : E) :
    centralThirdDiff4 f ε 0 u = 0 := by
  simp only [centralThirdDiff4_def, smul_zero, sub_zero, add_zero]
  have h0 : -f u + (2 : ℝ) • f u - (2 : ℝ) • f u + f u = 0 := by module
  rw [h0, smul_zero]

theorem centralThirdDiff4_neg_step (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 f (-ε) v u = centralThirdDiff4 f ε v u := by
  rw [centralThirdDiff4_def, centralThirdDiff4_def]
  have h1 : (2 * (-ε) ^ 3)⁻¹ = -(2 * ε ^ 3)⁻¹ := by
    rw [show 2 * (-ε) ^ 3 = -(2 * ε ^ 3) by ring, inv_neg]
  have hp2 : u + (2 * (-ε)) • v = u - (2 * ε) • v := by
    rw [mul_neg, neg_smul, sub_eq_add_neg]
  have hm2 : u - (2 * (-ε)) • v = u + (2 * ε) • v := by
    rw [mul_neg, neg_smul, sub_neg_eq_add]
  have hp1 : u + (-ε) • v = u - ε • v := by rw [neg_smul, sub_eq_add_neg]
  have hm1 : u - (-ε) • v = u + ε • v := by rw [neg_smul, sub_neg_eq_add]
  rw [h1, hp2, hm2, hp1, hm1, neg_smul]
  module

theorem centralThirdDiff4_neg_dir (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 f ε (-v) u = -centralThirdDiff4 f ε v u := by
  rw [centralThirdDiff4_def, centralThirdDiff4_def, ← smul_neg]
  congr 1
  have hp2 : u + (2 * ε) • (-v) = u - (2 * ε) • v := by
    rw [smul_neg, sub_eq_add_neg]
  have hm2 : u - (2 * ε) • (-v) = u + (2 * ε) • v := by
    rw [smul_neg, sub_neg_eq_add]
  have hp1 : u + ε • (-v) = u - ε • v := by rw [smul_neg, sub_eq_add_neg]
  have hm1 : u - ε • (-v) = u + ε • v := by rw [smul_neg, sub_neg_eq_add]
  rw [hp2, hm2, hp1, hm1]
  module

theorem centralThirdDiff4_smul_dir (f : E → F) (ε c : ℝ) (v u : E) :
    centralThirdDiff4 f ε (c • v) u = c ^ 3 • centralThirdDiff4 f (c * ε) v u := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hε : ε = 0
    · subst hε; simp
    · simp only [centralThirdDiff4_def, smul_smul]
      have hscal : (2 * ε ^ 3)⁻¹ = c ^ 3 * (2 * (c * ε) ^ 3)⁻¹ := by
        field_simp [hc, hε]
      rw [hscal, show (2 * ε) * c = 2 * (c * ε) by ring, mul_comm ε c]

@[simp high]
theorem centralThirdDiff4_const (c : F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun _ : E ↦ c) ε v u = 0 := by
  simp only [centralThirdDiff4_def]
  have h0 : -c + (2 : ℝ) • c - (2 : ℝ) • c + c = 0 := by module
  rw [h0, smul_zero]

@[simp high]
theorem centralThirdDiff4_zero (ε : ℝ) (v u : E) :
    centralThirdDiff4 (0 : E → F) ε v u = 0 := by
  exact centralThirdDiff4_const 0 ε v u

theorem centralThirdDiff4_add (f g : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ f x + g x) ε v u =
      centralThirdDiff4 f ε v u + centralThirdDiff4 g ε v u := by
  simp only [centralThirdDiff4_def, ← smul_add]
  congr 1
  module

theorem centralThirdDiff4_neg (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ -f x) ε v u = -centralThirdDiff4 f ε v u := by
  simp only [centralThirdDiff4_def, ← smul_neg]
  congr 1
  module

theorem centralThirdDiff4_sub (f g : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ f x - g x) ε v u =
      centralThirdDiff4 f ε v u - centralThirdDiff4 g ε v u := by
  simp only [centralThirdDiff4_def, ← smul_sub]
  congr 1
  module

theorem centralThirdDiff4_smul (c : ℝ) (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ c • f x) ε v u = c • centralThirdDiff4 f ε v u := by
  simp only [centralThirdDiff4_def, smul_comm c]
  module

theorem centralThirdDiff4_comp_linearMap (L : F →ₗ[ℝ] G) (f : E → F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ L (f x)) ε v u = L (centralThirdDiff4 f ε v u) := by
  simp only [centralThirdDiff4_def, map_smul, map_add, map_sub, map_neg]

/-- `centralThirdDiff4` vanishes identically on affine maps `x ↦ L x + b`. -/
theorem centralThirdDiff4_affine (L : E →ₗ[ℝ] F) (b : F) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ L x + b) ε v u = 0 := by
  simp only [centralThirdDiff4_def, map_add, map_sub, map_smul]
  have h0 : -(L u - (2 * ε) • L v + b) + (2 : ℝ) • (L u - ε • L v + b) -
      (2 : ℝ) • (L u + ε • L v + b) + (L u + (2 * ε) • L v + b) = 0 := by
    module
  rw [h0, smul_zero]

private lemma multilinear_diag_add_smul {m : ℕ}
    (M : (Fin m → E) →ₘₗ[ℝ] F) (u v : E) (h : ℝ) :
    M (fun _ ↦ u + h • v) =
      ∑ S : Finset (Fin m), h ^ S.card • M (fun i ↦ if i ∈ S then v else u) := by
  classical
  have hadd : M ((fun _ : Fin m ↦ h • v) + (fun _ : Fin m ↦ u)) =
      ∑ S : Finset (Fin m), M (fun i ↦ if i ∈ S then h • v else u) := by
    rw [M.map_add_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rfl
  have heq : (fun _ : Fin m ↦ u + h • v) = (fun _ : Fin m ↦ h • v) + (fun _ : Fin m ↦ u) := by
    ext; simp [add_comm]
  rw [heq, hadd]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hpart : (fun i : Fin m ↦ if i ∈ S then h • v else u) =
      fun i ↦ (if i ∈ S then h else (1 : ℝ)) • (if i ∈ S then v else u) := by
    ext i; split_ifs <;> simp
  rw [hpart, M.map_smul_univ]
  congr 1
  have hprod : (∏ i : Fin m, if i ∈ S then h else (1 : ℝ)) = h ^ S.card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact hprod

/-- `centralThirdDiff4` vanishes on the diagonal `x ↦ M (fun _ ↦ x)` of any multilinear map of
arity `m < 3`. -/
theorem centralThirdDiff4_multilinear_diag_eq_zero_of_lt {m : ℕ}
    (M : (Fin m → E) →ₘₗ[ℝ] F) (hm : m < 3) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ M (fun _ ↦ x)) ε v u = 0 := by
  simp only [centralThirdDiff4_def, show ∀ h : ℝ, u - h • v = u + (-h) • v from fun h ↦ by
    rw [neg_smul, sub_eq_add_neg]]
  simp_rw [multilinear_diag_add_smul M u v]
  have hcomb :
      (-(∑ S : Finset (Fin m), (-(2 * ε)) ^ S.card • M (fun i ↦ if i ∈ S then v else u)) +
        (2 : ℝ) • (∑ S : Finset (Fin m), (-ε) ^ S.card • M (fun i ↦ if i ∈ S then v else u)) -
        (2 : ℝ) • (∑ S : Finset (Fin m), ε ^ S.card • M (fun i ↦ if i ∈ S then v else u)) +
        (∑ S : Finset (Fin m), (2 * ε) ^ S.card • M (fun i ↦ if i ∈ S then v else u))) =
        ∑ S : Finset (Fin m),
          (-(-(2 * ε)) ^ S.card + 2 * (-ε) ^ S.card - 2 * ε ^ S.card + (2 * ε) ^ S.card) •
            M (fun i ↦ if i ∈ S then v else u) := by
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    module
  rw [hcomb]
  have hzero : ∀ S : Finset (Fin m),
      -(-(2 * ε)) ^ S.card + 2 * (-ε) ^ S.card - 2 * ε ^ S.card + (2 * ε) ^ S.card = 0 := by
    intro S
    have hcard : S.card < 3 := (Finset.card_le_univ S).trans_lt (by simpa using hm)
    interval_cases S.card <;> ring
  simp [hzero]

/-- `centralThirdDiff4` evaluates a 3-multilinear diagonal `x ↦ M (fun _ ↦ x)` to
`6 • M (fun _ ↦ v)` whenever `ε ≠ 0`. -/
theorem centralThirdDiff4_multilinear_diag_eq_six_smul
    (M : (Fin 3 → E) →ₘₗ[ℝ] F) {ε : ℝ} (hε : ε ≠ 0) (v u : E) :
    centralThirdDiff4 (fun x ↦ M (fun _ ↦ x)) ε v u = (6 : ℝ) • M (fun _ ↦ v) := by
  simp only [centralThirdDiff4_def, show ∀ h : ℝ, u - h • v = u + (-h) • v from fun h ↦ by
    rw [neg_smul, sub_eq_add_neg]]
  simp_rw [multilinear_diag_add_smul M u v]
  have hcomb :
      (-(∑ S : Finset (Fin 3), (-(2 * ε)) ^ S.card • M (fun i ↦ if i ∈ S then v else u)) +
        (2 : ℝ) • (∑ S : Finset (Fin 3), (-ε) ^ S.card • M (fun i ↦ if i ∈ S then v else u)) -
        (2 : ℝ) • (∑ S : Finset (Fin 3), ε ^ S.card • M (fun i ↦ if i ∈ S then v else u)) +
        (∑ S : Finset (Fin 3), (2 * ε) ^ S.card • M (fun i ↦ if i ∈ S then v else u))) =
        ∑ S : Finset (Fin 3),
          (-(-(2 * ε)) ^ S.card + 2 * (-ε) ^ S.card - 2 * ε ^ S.card + (2 * ε) ^ S.card) •
            M (fun i ↦ if i ∈ S then v else u) := by
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    module
  rw [hcomb, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin 3)))]
  have hrest :
      ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin 3)),
        (-(-(2 * ε)) ^ S.card + 2 * (-ε) ^ S.card - 2 * ε ^ S.card + (2 * ε) ^ S.card) •
          M (fun i ↦ if i ∈ S then v else u) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hlt : S.card < 3 := by
      have hss := Finset.ssubset_univ_iff.mpr (Finset.ne_of_mem_erase hS)
      simpa using Finset.card_lt_card hss
    have hc : -(-(2 * ε)) ^ S.card + 2 * (-ε) ^ S.card - 2 * ε ^ S.card + (2 * ε) ^ S.card = 0 :=
      by interval_cases S.card <;> ring
    rw [hc, zero_smul]
  rw [hrest, add_zero]
  have hcoeff : -(-(2 * ε)) ^ (Finset.univ : Finset (Fin 3)).card +
      2 * (-ε) ^ (Finset.univ : Finset (Fin 3)).card -
      2 * ε ^ (Finset.univ : Finset (Fin 3)).card +
      (2 * ε) ^ (Finset.univ : Finset (Fin 3)).card = 12 * ε ^ 3 := by
    simp only [Finset.card_univ, Fintype.card_fin]; ring
  rw [hcoeff, smul_smul]
  have hinv : (2 * ε ^ 3)⁻¹ * (12 * ε ^ 3) = 6 := by field_simp [hε]; norm_num
  rw [hinv]
  have hmem : (fun i : Fin 3 ↦ if i ∈ (Finset.univ : Finset (Fin 3)) then v else u) =
      fun _ ↦ v := by
    ext i; simp
  rw [hmem]

section ContinuousMultilinearDiag

variable [TopologicalSpace E] [TopologicalSpace F]

theorem centralThirdDiff4_continuousMultilinear_diag_eq_zero_of_lt {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (hm : m < 3) (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ M (fun _ ↦ x)) ε v u = 0 :=
  centralThirdDiff4_multilinear_diag_eq_zero_of_lt M.toMultilinearMap hm ε v u

theorem centralThirdDiff4_continuousMultilinear_diag_eq_six_smul
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) F) {ε : ℝ} (hε : ε ≠ 0) (v u : E) :
    centralThirdDiff4 (fun x ↦ M (fun _ ↦ x)) ε v u = (6 : ℝ) • M (fun _ ↦ v) :=
  centralThirdDiff4_multilinear_diag_eq_six_smul M.toMultilinearMap hε v u

end ContinuousMultilinearDiag

private def prodMultilinear3 (m : ℕ) : (Fin m → ℝ) →ₘₗ[ℝ] ℝ where
  toFun x := ∏ i : Fin m, x i
  map_update_add' x i a b := by simp [Finset.prod_update_of_mem, add_mul]
  map_update_smul' x i c a := by simp [Finset.prod_update_of_mem, mul_assoc]

private lemma centralThirdDiff4_finset_sum {α : Type*} (s : Finset α) (f : α → E → F)
    (ε : ℝ) (v u : E) :
    centralThirdDiff4 (fun x ↦ ∑ a ∈ s, f a x) ε v u =
      ∑ a ∈ s, centralThirdDiff4 (f a) ε v u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact centralThirdDiff4_zero ε v u
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [centralThirdDiff4_add, ih]

private lemma centralThirdDiff4_pow_eq_zero_of_lt {k : ℕ} (hk : k < 3) (ε v u : ℝ) :
    centralThirdDiff4 (fun t : ℝ ↦ t ^ k) ε v u = 0 := by
  simpa [prodMultilinear3] using
    centralThirdDiff4_multilinear_diag_eq_zero_of_lt (prodMultilinear3 k) hk ε v u

/-- Exact vanishing of `centralThirdDiff4` on univariate polynomials of degree at most `2`. -/
theorem centralThirdDiff4_polynomial_of_natDegree_le_two (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ 2) (ε v u : ℝ) :
    centralThirdDiff4 (fun t ↦ P.eval t) ε v u = 0 := by
  have heval : (fun t ↦ P.eval t) = fun t ↦ ∑ k ∈ P.support, P.coeff k • t ^ k :=
    funext fun t ↦ by rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; rfl
  rw [heval, centralThirdDiff4_finset_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [centralThirdDiff4_smul,
    centralThirdDiff4_pow_eq_zero_of_lt
      ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg |>.trans_lt (by norm_num)),
    smul_zero]

/-- Exact evaluation of `centralThirdDiff4` on `t ↦ t ^ 3` (`ε ≠ 0`). -/
theorem centralThirdDiff4_pow_three {ε : ℝ} (hε : ε ≠ 0) (v u : ℝ) :
    centralThirdDiff4 (fun t : ℝ ↦ t ^ 3) ε v u = 6 * v ^ 3 := by
  have h := centralThirdDiff4_multilinear_diag_eq_six_smul (prodMultilinear3 3) hε v u
  simpa [prodMultilinear3, smul_eq_mul] using h

/-- Exact evaluation of `centralThirdDiff4` on univariate polynomials of degree at most `3`
(`ε ≠ 0`). -/
theorem centralThirdDiff4_polynomial_of_natDegree_le_three (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ 3) {ε : ℝ} (hε : ε ≠ 0) (v u : ℝ) :
    centralThirdDiff4 (fun t ↦ P.eval t) ε v u = 6 * P.coeff 3 * v ^ 3 := by
  have heval : (fun t ↦ P.eval t) = fun t ↦ ∑ k ∈ P.support, P.coeff k • t ^ k :=
    funext fun t ↦ by rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; rfl
  rw [heval, centralThirdDiff4_finset_sum]
  by_cases h3 : 3 ∈ P.support
  · rw [← Finset.add_sum_erase _ _ h3, centralThirdDiff4_smul,
      centralThirdDiff4_pow_three hε v u]
    have hrest : ∑ k ∈ P.support.erase 3,
        centralThirdDiff4 (fun t ↦ P.coeff k • t ^ k) ε v u = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_erase] at hk
        rw [centralThirdDiff4_smul, centralThirdDiff4_pow_eq_zero_of_lt
          (lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp k hk.2).trans hdeg) hk.1),
          smul_zero]
    rw [hrest, add_zero, smul_eq_mul]; ring
  · have hc : P.coeff 3 = 0 := Polynomial.notMem_support_iff.mp h3
    have hzero : ∑ k ∈ P.support, centralThirdDiff4 (fun t ↦ P.coeff k • t ^ k) ε v u = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hne : k ≠ 3 := fun h ↦ h3 (h ▸ hk)
        rw [centralThirdDiff4_smul, centralThirdDiff4_pow_eq_zero_of_lt
          (lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg) hne), smul_zero]
    rw [hzero, hc, mul_zero, zero_mul]

end CentralThirdAlgebra

/-! ### 2. Sharp $\mathcal{O}(\varepsilon^2)$ convergence of `centralThirdDiff4` -/

section CentralThirdConvergence

section HelperLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma cmm_apply_const_smul {m : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    (c : ℝ) (v : E) :
    L (fun _ ↦ c • v) = c ^ m • L (fun _ ↦ v) := by
  have heq := L.map_smul_univ (fun _ : Fin m ↦ c) (fun _ : Fin m ↦ v)
  simpa using heq

end HelperLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma antisymm_taylor5_eq_integral {f : E → F} {u v : E} {R h : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 5 f z) (hR : |h| * ‖v‖ ≤ R) :
    f (u + h • v) - f (u - h • v) =
      (2 * h) • fderiv ℝ f u v + (h ^ 3 / 3 : ℝ) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) +
        (h ^ 5 / 24 : ℝ) • ∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
          (iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v) +
            iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v)) := by
  have hseg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((4 : ℕ) + 1 : ℕ) f (u + t • (h • v)) :=
    fun t ht ↦ by
      refine hf _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg h) (norm_nonneg v)) ht.2).trans hR
  have hseg_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ((4 : ℕ) + 1 : ℕ) f (u + t • (-(h • v))) :=
    fun t ht ↦ by
      refine hf _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg h) (norm_nonneg v)) ht.2).trans hR
  have hp := map_add_eq_sum_add_integral_iteratedFDeriv (n := 4) hseg_pos
  have hn := map_add_eq_sum_add_integral_iteratedFDeriv (n := 4) hseg_neg
  have hneg_add : u + (-(h • v)) = u - h • v := (sub_eq_add_neg u (h • v)).symm
  rw [hneg_add] at hn
  have hcont_pos : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hca : ContinuousAt (iteratedFDeriv ℝ 5 f) (u + (t * h) • v) := by
      have ht' : ContDiffAt ℝ 5 f (u + (t * h) • v) := by
        simpa [smul_smul, show (4 : ℕ) + 1 = 5 from rfl] using hseg_pos t ht
      exact ht'.continuousAt_iteratedFDeriv le_rfl
    have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 5 ↦ E) F
      (fun _ ↦ v)).continuous.continuousAt.comp
      (hca.comp (f := fun s : ℝ ↦ u + (s * h) • v) (by fun_prop))
    exact ((continuousAt_const.sub continuousAt_id).pow 4 |>.smul hev).continuousWithinAt
  have hcont_neg : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hca : ContinuousAt (iteratedFDeriv ℝ 5 f) (u - (t * h) • v) := by
      have ht' : ContDiffAt ℝ 5 f (u - (t * h) • v) := by
        simpa [sub_eq_add_neg, smul_smul, show (4 : ℕ) + 1 = 5 from rfl] using hseg_neg t ht
      exact ht'.continuousAt_iteratedFDeriv le_rfl
    have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 5 ↦ E) F
      (fun _ ↦ v)).continuous.continuousAt.comp
      (hca.comp (f := fun s : ℝ ↦ u - (s * h) • v) (by fun_prop))
    exact ((continuousAt_const.sub continuousAt_id).pow 4 |>.smul hev).continuousWithinAt
  have hint_pos :
      ((4 : ℕ).factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + t • (h • v)) (fun _ ↦ h • v) =
        (h ^ 5 / 24 : ℝ) • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v) := by
    have hcongr : ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + t • (h • v)) (fun _ ↦ h • v) =
        ∫ t in (0 : ℝ)..1,
          h ^ 5 • ((1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [smul_smul, cmm_apply_const_smul, smul_comm]
    rw [hcongr, intervalIntegral.integral_smul, smul_smul,
      show ((4 : ℕ).factorial : ℝ)⁻¹ * h ^ 5 = h ^ 5 / 24 by norm_num [Nat.factorial]; ring]
  have hint_neg :
      ((4 : ℕ).factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + t • (-(h • v))) (fun _ ↦ -(h • v)) =
        -((h ^ 5 / 24 : ℝ) • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v)) := by
    have hcongr : ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + t • (-(h • v))) (fun _ ↦ -(h • v)) =
        ∫ t in (0 : ℝ)..1,
          (-h) ^ 5 • ((1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have heq_arg : u + t • (-(h • v)) = u - (t * h) • v := by
        rw [smul_neg, smul_smul, sub_eq_add_neg]
      have heq_vec : (-(h • v) : E) = (-h) • v := (neg_smul h v).symm
      rw [heq_arg, heq_vec, cmm_apply_const_smul, smul_comm]
    rw [hcongr, intervalIntegral.integral_smul, smul_smul,
      show ((4 : ℕ).factorial : ℝ)⁻¹ * (-h) ^ 5 = -(h ^ 5 / 24) by
        norm_num [Nat.factorial]; ring, neg_smul]
  have hp_exp :
      f (u + h • v) =
        f u + h • fderiv ℝ f u v + (h ^ 2 / 2 : ℝ) • iteratedFDeriv ℝ 2 f u (fun _ ↦ v) +
          (h ^ 3 / 6 : ℝ) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) +
          (h ^ 4 / 24 : ℝ) • iteratedFDeriv ℝ 4 f u (fun _ ↦ v) +
          (h ^ 5 / 24 : ℝ) • ∫ t in (0 : ℝ)..1,
            (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v) := by
    rw [hp, show ((4 : ℕ) + 1 : ℕ) = 5 from rfl, hint_pos]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply, cmm_apply_const_smul, smul_smul]
    norm_num
    module
  have hn_exp :
      f (u - h • v) =
        f u + (-h) • fderiv ℝ f u v + ((-h) ^ 2 / 2 : ℝ) • iteratedFDeriv ℝ 2 f u (fun _ ↦ v) +
          ((-h) ^ 3 / 6 : ℝ) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) +
          ((-h) ^ 4 / 24 : ℝ) • iteratedFDeriv ℝ 4 f u (fun _ ↦ v) -
          (h ^ 5 / 24 : ℝ) • ∫ t in (0 : ℝ)..1,
            (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v) := by
    rw [hn, show ((4 : ℕ) + 1 : ℕ) = 5 from rfl, hint_neg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply]
    have hsm : ∀ k : ℕ, (iteratedFDeriv ℝ k f u) (fun _ ↦ -(h • v)) =
        (-h) ^ k • (iteratedFDeriv ℝ k f u) (fun _ ↦ v) := fun k ↦ by
      rw [show (-(h • v) : E) = (-h) • v from (neg_smul h v).symm, cmm_apply_const_smul]
    rw [show (fderiv ℝ f u) (-(h • v)) = (-h) • fderiv ℝ f u v by
      rw [← neg_smul, map_smul]]
    simp only [hsm, smul_smul]
    norm_num
    module
  rw [hp_exp, hn_exp]
  have hadd_int :
      (∫ t in (0 : ℝ)..1, (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v)) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 4 • iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v)) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
        (iteratedFDeriv ℝ 5 f (u + (t * h) • v) (fun _ ↦ v) +
          iteratedFDeriv ℝ 5 f (u - (t * h) • v) (fun _ ↦ v)) := by
    rw [← intervalIntegral.integral_add hcont_pos hcont_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ (smul_add _ _ _).symm
  rw [← hadd_int]
  have h2 : (-h) ^ 2 = h ^ 2 := neg_sq h
  have h3 : (-h) ^ 3 = -h ^ 3 := by ring
  have h4 : (-h) ^ 4 = h ^ 4 := by ring
  rw [h2, h3, h4]
  module

/-- **Sharp $\mathcal{O}(\varepsilon^2)$ convergence of `centralThirdDiff4`** to
`iteratedFDeriv ℝ 3 f u (fun _ ↦ v)` with universal constant `1 / 4` under local `C⁵` regularity
on `Metric.closedBall u R`. -/
theorem norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    {f : E → F} {u v : E} {R M ε : ℝ}
    (hf : ∀ z ∈ Metric.closedBall u R, ContDiffAt ℝ 5 f z)
    (hM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ 5 f z‖ ≤ M)
    (hε : ε ≠ 0) (hR : 2 * |ε| * ‖v‖ ≤ R) :
    ‖centralThirdDiff4 f ε v u - iteratedFDeriv ℝ 3 f u (fun _ ↦ v)‖ ≤
      (1 / 4 : ℝ) * M * ε ^ 2 * ‖v‖ ^ 5 := by
  have hR1 : |ε| * ‖v‖ ≤ R := by
    have hnn : 0 ≤ |ε| * ‖v‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    linarith
  have hR2 : |2 * ε| * ‖v‖ ≤ R := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hR
  have hexp1 := antisymm_taylor5_eq_integral hf hR1
  have hexp2 := antisymm_taylor5_eq_integral hf hR2
  let G : ℝ → F := fun s ↦
    iteratedFDeriv ℝ 5 f (u + (2 * s * ε) • v) (fun _ ↦ v) +
      iteratedFDeriv ℝ 5 f (u - (2 * s * ε) • v) (fun _ ↦ v)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hmem_pos : u + (2 * s * ε) • v ∈ Metric.closedBall u R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs.1, mul_assoc,
        mul_assoc, mul_left_comm s]
      calc 2 * (|ε| * (s * ‖v‖)) = s * (2 * |ε| * ‖v‖) := by ring
        _ ≤ 1 * (2 * |ε| * ‖v‖) :=
          mul_le_mul_of_nonneg_right hs.2 (by positivity)
        _ ≤ R := by simpa using hR
    have hmem_neg : u - (2 * s * ε) • v ∈ Metric.closedBall u R := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hs.1]
      calc 2 * s * |ε| * ‖v‖ = s * (2 * |ε| * ‖v‖) := by ring
        _ ≤ 1 * (2 * |ε| * ‖v‖) := mul_le_mul_of_nonneg_right hs.2 (by positivity)
        _ ≤ R := by simpa using hR
    have hca1 : ContinuousAt (fun t : ℝ ↦ iteratedFDeriv ℝ 5 f (u + (2 * t * ε) • v) (fun _ ↦ v))
        s :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 5 ↦ E) F
        (fun _ ↦ v)).continuous.continuousAt.comp
        (((hf _ hmem_pos).continuousAt_iteratedFDeriv le_rfl).comp
          (f := fun t : ℝ ↦ u + (2 * t * ε) • v) (by fun_prop)))
    have hca2 : ContinuousAt (fun t : ℝ ↦ iteratedFDeriv ℝ 5 f (u - (2 * t * ε) • v) (fun _ ↦ v))
        s :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 5 ↦ E) F
        (fun _ ↦ v)).continuous.continuousAt.comp
        (((hf _ hmem_neg).continuousAt_iteratedFDeriv le_rfl).comp
          (f := fun t : ℝ ↦ u - (2 * t * ε) • v) (by fun_prop)))
    exact (hca1.add hca2).continuousWithinAt
  have hG_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖G s‖ ≤ 2 * M * ‖v‖ ^ 5 := fun s hs ↦ by
    have hmem_pos : u + (2 * s * ε) • v ∈ Metric.closedBall u R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs.1]
      calc 2 * s * |ε| * ‖v‖ = s * (2 * |ε| * ‖v‖) := by ring
        _ ≤ 1 * R := mul_le_mul hs.2 hR (by positivity) zero_le_one
        _ = R := one_mul R
    have hmem_neg : u - (2 * s * ε) • v ∈ Metric.closedBall u R := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hs.1]
      calc 2 * s * |ε| * ‖v‖ = s * (2 * |ε| * ‖v‖) := by ring
        _ ≤ 1 * R := mul_le_mul hs.2 hR (by positivity) zero_le_one
        _ = R := one_mul R
    have hb1 : ‖iteratedFDeriv ℝ 5 f (u + (2 * s * ε) • v) (fun _ ↦ v)‖ ≤ M * ‖v‖ ^ 5 := by
      calc ‖iteratedFDeriv ℝ 5 f (u + (2 * s * ε) • v) (fun _ ↦ v)‖
          ≤ ‖iteratedFDeriv ℝ 5 f (u + (2 * s * ε) • v)‖ * ∏ _i : Fin 5, ‖v‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ ^ 5 := by
            simpa using mul_le_mul_of_nonneg_right (hM _ hmem_pos) (by positivity)
    have hb2 : ‖iteratedFDeriv ℝ 5 f (u - (2 * s * ε) • v) (fun _ ↦ v)‖ ≤ M * ‖v‖ ^ 5 := by
      calc ‖iteratedFDeriv ℝ 5 f (u - (2 * s * ε) • v) (fun _ ↦ v)‖
          ≤ ‖iteratedFDeriv ℝ 5 f (u - (2 * s * ε) • v)‖ * ∏ _i : Fin 5, ‖v‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * ‖v‖ ^ 5 := by
            simpa using mul_le_mul_of_nonneg_right (hM _ hmem_neg) (by positivity)
    calc ‖G s‖ ≤ ‖iteratedFDeriv ℝ 5 f (u + (2 * s * ε) • v) (fun _ ↦ v)‖ +
          ‖iteratedFDeriv ℝ 5 f (u - (2 * s * ε) • v) (fun _ ↦ v)‖ := norm_add_le _ _
      _ ≤ M * ‖v‖ ^ 5 + M * ‖v‖ ^ 5 := add_le_add hb1 hb2
      _ = 2 * M * ‖v‖ ^ 5 := by ring
  have hsub_cov :
      (∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
          (iteratedFDeriv ℝ 5 f (u + (t * ε) • v) (fun _ ↦ v) +
            iteratedFDeriv ℝ 5 f (u - (t * ε) • v) (fun _ ↦ v))) =
        (2 : ℝ) • ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * s) ^ 4 • G s := by
    have hcov := intervalIntegral.integral_comp_mul_left
      (f := fun t ↦ (1 - t) ^ 4 •
        (iteratedFDeriv ℝ 5 f (u + (t * ε) • v) (fun _ ↦ v) +
          iteratedFDeriv ℝ 5 f (u - (t * ε) • v) (fun _ ↦ v)))
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (2 : ℝ)) two_ne_zero
    simp only [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hcov
    have heq_in : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * s) ^ 4 • G s) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * x) ^ 4 •
          (iteratedFDeriv ℝ 5 f (u + (2 * x * ε) • v) (fun _ ↦ v) +
            iteratedFDeriv ℝ 5 f (u - (2 * x * ε) • v) (fun _ ↦ v)) := rfl
    rw [heq_in, hcov, smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
  have hI01_int : IntervalIntegrable (fun s : ℝ ↦ (32 * (1 - s) ^ 4) • G s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ((Continuous.continuousOn (by fun_prop)).smul hG_cont)
  have hI0h_int : IntervalIntegrable (fun s : ℝ ↦ (32 * (1 - s) ^ 4) • G s)
      volume 0 (1 / 2) := hI01_int.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))
  have hIh1_int : IntervalIntegrable (fun s : ℝ ↦ (32 * (1 - s) ^ 4) • G s)
      volume (1 / 2) 1 := hI01_int.mono_set (Set.uIcc_subset_uIcc_right (by norm_num))
  have hJ0h_int : IntervalIntegrable (fun s : ℝ ↦ (4 * (1 - 2 * s) ^ 4) • G s)
      volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (Continuous.continuousOn (by fun_prop)).smul
      (hG_cont.mono (Set.Icc_subset_Icc_right (by norm_num)))
  have hsplit_num :
      (-f (u - (2 * ε) • v) + (2 : ℝ) • f (u - ε • v) - (2 : ℝ) • f (u + ε • v) +
          f (u + (2 * ε) • v)) - (2 * ε ^ 3) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) =
        (ε ^ 5 / 24 : ℝ) •
          ((∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s) +
            (∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s)) := by
    have hnum_eq :
        (-f (u - (2 * ε) • v) + (2 : ℝ) • f (u - ε • v) - (2 : ℝ) • f (u + ε • v) +
            f (u + (2 * ε) • v)) =
          (f (u + (2 * ε) • v) - f (u - (2 * ε) • v)) -
            (2 : ℝ) • (f (u + ε • v) - f (u - ε • v)) := by
      module
    rw [hnum_eq, hexp2, hexp1, hsub_cov]
    have hG2 :
        ((2 * ε) ^ 5 / 24 : ℝ) • (∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
            (iteratedFDeriv ℝ 5 f (u + (t * (2 * ε)) • v) (fun _ ↦ v) +
              iteratedFDeriv ℝ 5 f (u - (t * (2 * ε)) • v) (fun _ ↦ v))) =
          (ε ^ 5 / 24 : ℝ) • ∫ s in (0 : ℝ)..1, (32 * (1 - s) ^ 4) • G s := by
      have heq1 : (∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
            (iteratedFDeriv ℝ 5 f (u + (t * (2 * ε)) • v) (fun _ ↦ v) +
              iteratedFDeriv ℝ 5 f (u - (t * (2 * ε)) • v) (fun _ ↦ v))) =
          ∫ s in (0 : ℝ)..1, (1 - s) ^ 4 • G s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [G, mul_assoc, mul_left_comm s 2 ε]
      rw [heq1, show (2 * ε) ^ 5 / 24 = (ε ^ 5 / 24) * 32 by ring, ← smul_smul,
        ← intervalIntegral.integral_smul]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_smul, mul_comm (32 : ℝ)]
    have hG1 :
        (2 : ℝ) • ((ε ^ 5 / 24 : ℝ) • ((2 : ℝ) • ∫ s in (0 : ℝ)..(1 / 2 : ℝ),
            (1 - 2 * s) ^ 4 • G s)) =
          (ε ^ 5 / 24 : ℝ) • ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (4 * (1 - 2 * s) ^ 4) • G s := by
      rw [smul_smul, smul_smul, show (2 : ℝ) * (ε ^ 5 / 24) * 2 = (ε ^ 5 / 24) * 4 by ring,
        ← smul_smul, ← intervalIntegral.integral_smul]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [smul_smul]
    have hcomb_int :
        (∫ s in (0 : ℝ)..1, (32 * (1 - s) ^ 4) • G s) -
            (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (4 * (1 - 2 * s) ^ 4) • G s) =
          (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s) +
            ∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hI0h_int hIh1_int, add_sub_right_comm,
        ← intervalIntegral.integral_sub hI0h_int hJ0h_int]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_smul]
    have hlin_cancel :
        ((2 * (2 * ε)) • fderiv ℝ f u v +
            ((2 * ε) ^ 3 / 3 : ℝ) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) +
            ((2 * ε) ^ 5 / 24 : ℝ) • ∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
              (iteratedFDeriv ℝ 5 f (u + (t * (2 * ε)) • v) (fun _ ↦ v) +
                iteratedFDeriv ℝ 5 f (u - (t * (2 * ε)) • v) (fun _ ↦ v))) -
          (2 : ℝ) • ((2 * ε) • fderiv ℝ f u v +
            (ε ^ 3 / 3 : ℝ) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) +
            (ε ^ 5 / 24 : ℝ) • ((2 : ℝ) • ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * s) ^ 4 • G s)) -
          (2 * ε ^ 3) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v) =
          ((2 * ε) ^ 5 / 24 : ℝ) • (∫ t in (0 : ℝ)..1, (1 - t) ^ 4 •
              (iteratedFDeriv ℝ 5 f (u + (t * (2 * ε)) • v) (fun _ ↦ v) +
                iteratedFDeriv ℝ 5 f (u - (t * (2 * ε)) • v) (fun _ ↦ v))) -
            (2 : ℝ) • ((ε ^ 5 / 24 : ℝ) • ((2 : ℝ) •
              ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * s) ^ 4 • G s)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul]
      module
    rw [hlin_cancel, hG2, hG1, ← smul_sub, hcomb_int]
  have hdiff_op :
      centralThirdDiff4 f ε v u - iteratedFDeriv ℝ 3 f u (fun _ ↦ v) =
        (2 * ε ^ 3)⁻¹ •
          ((-f (u - (2 * ε) • v) + (2 : ℝ) • f (u - ε • v) - (2 : ℝ) • f (u + ε • v) +
              f (u + (2 * ε) • v)) -
            (2 * ε ^ 3) • iteratedFDeriv ℝ 3 f u (fun _ ↦ v)) := by
    rw [centralThirdDiff4_def, smul_sub, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero
      (pow_ne_zero 3 hε)), one_smul]
  rw [hdiff_op, hsplit_num, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hp1 : ‖∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s‖ ≤
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) * (2 * M * ‖v‖ ^ 5) :=
    by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hI0h_int.sub hJ0h_int).congr fun s _ ↦ (sub_smul _ _ _).symm).norm
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
    have hK : 0 ≤ 32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4 := by
      have hle : 1 - 2 * s ≤ 1 - s := by linarith [hs.1]
      have h0 : 0 ≤ 1 - 2 * s := by linarith [hs.2]
      have hp4 : (1 - 2 * s) ^ 4 ≤ (1 - s) ^ 4 := by gcongr
      linarith [show 0 ≤ (1 - s) ^ 4 from by positivity]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left
      (hG_bound s ⟨hs.1, hs.2.trans (by norm_num)⟩) hK
  have hp2 : ‖∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s‖ ≤
      ∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) * (2 * M * ‖v‖ ^ 5) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) hIh1_int.norm
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
    have hK : 0 ≤ 32 * (1 - s) ^ 4 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (hG_bound s ⟨by linarith [hs.1], hs.2⟩) hK
  have hint_ker1 :
      ∫ s in (0 : ℝ)..1, (32 * (1 - s) ^ 4) = (32 / 5 : ℝ) := by
    have hc := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ ↦ 32 * t ^ 4)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)
    simp only [sub_zero, sub_self] at hc
    rw [hc, intervalIntegral.integral_symm, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hint_ker2 :
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (4 * (1 - 2 * s) ^ 4) = (2 / 5 : ℝ) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ 4 * (1 - t) ^ 4) (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) two_ne_zero
    simp only [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hsub
    have hc := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ ↦ 4 * t ^ 4)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)
    simp only [sub_zero, sub_self] at hc
    have heq_in : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (4 * (1 - 2 * s) ^ 4)) =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 4 * (1 - 2 * x) ^ 4 := rfl
    rw [heq_in, hsub, hc, intervalIntegral.integral_symm, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
  have hker_sum :
      (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4)) +
        ∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) = 6 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      sub_add_eq_add_sub,
      intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      hint_ker1, hint_ker2]
    norm_num
  have hnorm_sum :
      ‖(∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s) +
          (∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s)‖ ≤
        12 * M * ‖v‖ ^ 5 := by
    calc ‖(∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s) +
            (∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s)‖
        ≤ ‖∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s‖ +
            ‖∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s‖ := norm_add_le _ _
      _ ≤ (∫ s in (0 : ℝ)..(1 / 2 : ℝ),
              (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) * (2 * M * ‖v‖ ^ 5)) +
            (∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) * (2 * M * ‖v‖ ^ 5)) :=
          add_le_add hp1 hp2
      _ = ((∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4)) +
              (∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4))) * (2 * M * ‖v‖ ^ 5) := by
          simp_rw [intervalIntegral.integral_mul_const]; ring
      _ = 12 * M * ‖v‖ ^ 5 := by rw [hker_sum]; ring
  calc |(2 * ε ^ 3)⁻¹| * (|ε ^ 5 / 24| *
          ‖(∫ s in (0 : ℝ)..(1 / 2 : ℝ), (32 * (1 - s) ^ 4 - 4 * (1 - 2 * s) ^ 4) • G s) +
            (∫ s in (1 / 2 : ℝ)..1, (32 * (1 - s) ^ 4) • G s)‖)
      ≤ |(2 * ε ^ 3)⁻¹| * (|ε ^ 5 / 24| * (12 * M * ‖v‖ ^ 5)) := by gcongr
    _ = (1 / 4 : ℝ) * M * ε ^ 2 * ‖v‖ ^ 5 := by
        rw [abs_inv, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_pow, abs_pow]
        have habs : |ε| ≠ 0 := abs_ne_zero.mpr hε
        have hsq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
        rw [← hsq]
        field_simp [habs]; ring

/-- **Sharp $\mathcal{O}(\varepsilon^2)$ convergence of `centralThirdDiff4`** on a closed ball
contained in an open set `U` where `f` is `C⁵`. -/
theorem norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_closedBall
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 5 f U) {u v : E} {R M ε : ℝ}
    (hsub : Metric.closedBall u R ⊆ U)
    (hM : ∀ z ∈ Metric.closedBall u R, ‖iteratedFDeriv ℝ 5 f z‖ ≤ M)
    (hε : ε ≠ 0) (hR : 2 * |ε| * ‖v‖ ≤ R) :
    ‖centralThirdDiff4 f ε v u - iteratedFDeriv ℝ 3 f u (fun _ ↦ v)‖ ≤
      (1 / 4 : ℝ) * M * ε ^ 2 * ‖v‖ ^ 5 :=
  norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    (fun _ hz ↦ hf.contDiffAt (hU.mem_nhds (hsub hz))) hM hε hR

/-- **Global $\mathcal{O}(\varepsilon^2)$ convergence of `centralThirdDiff4`** for `C⁵` maps
with uniformly bounded fifth Fréchet derivative `‖D⁵f‖ ≤ M`. -/
theorem norm_centralThirdDiff4_sub_iteratedFDeriv_le
    {f : E → F} (hf : ContDiff ℝ 5 f) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ 5 f z‖ ≤ M)
    {ε : ℝ} (hε : ε ≠ 0) (v u : E) :
    ‖centralThirdDiff4 f ε v u - iteratedFDeriv ℝ 3 f u (fun _ ↦ v)‖ ≤
      (1 / 4 : ℝ) * M * ε ^ 2 * ‖v‖ ^ 5 :=
  norm_centralThirdDiff4_sub_iteratedFDeriv_le_of_contDiffAt_closedBall
    (fun _ _ ↦ hf.contDiffAt) (fun z _ ↦ hM z) hε le_rfl

end CentralThirdConvergence

end ContDiff
