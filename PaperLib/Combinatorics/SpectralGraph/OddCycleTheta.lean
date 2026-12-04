/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact Lovász Theta Number and Shannon Capacity Bound for Odd Cycles

This module proves Lovász's closed-form formula for the Lovász $\vartheta$-number of every odd
cycle `cycleGraph (2 * k + 1)` (`1 ≤ k`), together with the resulting upper bound on Shannon
zero-error capacity and concrete small-cycle specializations:

1. **Dual semidefinite certificate (`oddCycleDualMatrix`)**: The explicit circulant dual matrix
   supported on the diagonal and adjacent pairs of `cycleGraph (2 * k + 1)` satisfies
   `oddCycleDualMatrix k - J ⪰ 0` via expansion in the real discrete Fourier basis
   `cycleFourierBasis (2 * k + 1)`, establishing `lovaszTheta_cycleGraph_odd_le`.
2. **Primal three-dimensional Gram matrix (`oddCyclePrimalVec`, `oddCyclePrimalMatrix`)**: The
   three-dimensional harmonic unit-vector embedding at frequency `k` yields a normalized Gram
   matrix belonging to `(cycleGraph (2 * k + 1)).lovaszThetaSet` whose entry sum matches the dual
   bound, establishing `lovaszTheta_cycleGraph_odd_ge`.
3. **Exact Lovász $\vartheta$-formula and Shannon capacity bound**: Combining primal attainment
   and dual certification yields `lovaszTheta_cycleGraph_odd` and
   `shannonCapacity_cycleGraph_odd_le` for all `1 ≤ k`, together with concrete sanity witnesses on
   `cycleGraph 3` and `cycleGraph 5`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.oddCycleDualMatrix`, `SimpleGraph.oddCycleDualMatrix_def`,
  `SimpleGraph.oddCycleDualMatrix_apply`, `SimpleGraph.isSymm_oddCycleDualMatrix`,
  `SimpleGraph.posSemidef_oddCycleDualMatrix_sub_allOnes`,
  `SimpleGraph.lovaszTheta_cycleGraph_odd_le`.
* `SimpleGraph.oddCyclePrimalVec`, `SimpleGraph.oddCyclePrimalVec_def`,
  `SimpleGraph.oddCyclePrimalVec_apply`, `SimpleGraph.oddCyclePrimalMatrix`,
  `SimpleGraph.oddCyclePrimalMatrix_def`, `SimpleGraph.oddCyclePrimalMatrix_apply`,
  `SimpleGraph.oddCyclePrimalMatrix_mem_lovaszThetaSet`,
  `SimpleGraph.sum_oddCyclePrimalMatrix`, `SimpleGraph.lovaszTheta_cycleGraph_odd_ge`.
* `SimpleGraph.lovaszTheta_cycleGraph_odd`, `SimpleGraph.shannonCapacity_cycleGraph_odd_le`.
* `SimpleGraph.lovaszTheta_cycleGraph_three`, `SimpleGraph.shannonCapacity_cycleGraph_three`,
  `SimpleGraph.lovaszTheta_cycleGraph_five_eq_odd_formula`.
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 1. Trigonometric Preliminaries for Odd Cycles -/

section TrigHelpers

private lemma oddCycle_cos_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
  have hn_ge : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * k + 1)
  have hn_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by linarith
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos], ?_⟩
  have hle := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 3) hn_ge
  linarith [Real.pi_pos]

private lemma oddCycle_one_add_cos_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
  linarith [oddCycle_cos_pos hk]

private lemma cos_two_pi_mul_freq_ge_neg_cos {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    -Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) ≤
      Real.cos (2 * Real.pi * (j : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
  set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hn_ge : (3 : ℝ) ≤ n := by
    change (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 3 ≤ 2 * k + 1)
  have hn_pos : 0 < n := by linarith
  have harg_le : 2 * Real.pi * (j : ℝ) / n ≤ 2 * Real.pi * (k : ℝ) / n :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity)) hn_pos.le
  have hk_arg : 2 * Real.pi * (k : ℝ) / n = Real.pi - Real.pi / n := by
    have hn_eq : n = 2 * (k : ℝ) + 1 := by simp [n]
    field_simp [hn_pos.ne']; rw [hn_eq]; ring
  have hdiv : Real.pi / n ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn_ge
  have hmem1 : 2 * Real.pi * (j : ℝ) / n ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, harg_le.trans (by rw [hk_arg]; linarith [div_pos Real.pi_pos hn_pos])⟩
  have hmem2 : Real.pi - Real.pi / n ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [div_pos Real.pi_pos hn_pos]⟩
  simpa [Real.cos_pi_sub] using
    Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 (hk_arg ▸ harg_le)

private lemma sum_cos_sin_odd_cycle_mode {k : ℕ} (hk : 1 ≤ k) :
    (∑ v : Fin (2 * k + 1),
      Real.cos (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) = 0) ∧
    (∑ v : Fin (2 * k + 1),
      Real.sin (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) = 0) := by
  have hn : 0 < 2 * k + 1 := by omega
  have hcos_dot :=
    dotProduct_cycleCosVec hn (by omega : 2 * k ≤ 2 * k + 1) (by omega : 2 * 0 ≤ 2 * k + 1)
  simp only [show k ≠ 0 by omega, ↓reduceIte, dotProduct, cycleCosVec_apply, Nat.cast_zero,
    mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one] at hcos_dot
  have hsin_dot := dotProduct_cycleCosVec_cycleSinVec hn 0 k
  simp only [dotProduct, cycleCosVec_zero, cycleSinVec_apply, one_mul] at hsin_dot
  exact ⟨hcos_dot, hsin_dot⟩

private lemma cos_two_pi_mul_k_adj {k : ℕ} {u v : Fin (2 * k + 1)}
    (hadj : (cycleGraph (2 * k + 1)).Adj u v) :
    Real.cos (2 * Real.pi * (k : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / ((2 * k + 1 : ℕ) : ℝ)) =
      -Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) := by
  set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by
    change 0 < ((2 * k + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 0 < 2 * k + 1)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hk_arg : 2 * Real.pi * (k : ℝ) / n = Real.pi - Real.pi / n := by
    have hn_eq : n = 2 * (k : ℝ) + 1 := by simp [n]
    field_simp [hn_ne]; rw [hn_eq]; ring
  have hstep : ∀ a b : Fin (2 * k + 1), (a - b).val = 1 →
      Real.cos (2 * Real.pi * (k : ℝ) * ((a.val : ℝ) - (b.val : ℝ)) / n) =
        -Real.cos (Real.pi / n) := by
    intro a b hab
    have halt := a.isLt; have hblt := b.isLt
    rw [Fin.val_sub] at hab
    by_cases hba : b.val ≤ a.val
    · rw [show 2 * k + 1 - b.val + a.val = (a.val - b.val) + (2 * k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hab
      have hdiff : (a.val : ℝ) - (b.val : ℝ) = 1 := by
        rw [show a.val = b.val + 1 by omega]; push_cast; ring
      rw [hdiff, mul_one, hk_arg, Real.cos_pi_sub]
    · push Not at hba
      rw [Nat.mod_eq_of_lt (by omega)] at hab
      have hdiff : (a.val : ℝ) - (b.val : ℝ) = 1 - n := by
        rw [show a.val = 0 by omega, show b.val = 2 * k by omega]; simp [n]
      have hangle : 2 * Real.pi * (k : ℝ) * (1 - n) / n =
          (2 * Real.pi * (k : ℝ) / n) + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hn_ne]; ring
      rw [hdiff, hangle, Real.cos_add_int_mul_two_pi, hk_arg, Real.cos_pi_sub]
  rcases cycleGraph_adj'.mp hadj with huv | hvu
  · exact hstep u v huv
  · rw [show 2 * Real.pi * (k : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / n =
      -(2 * Real.pi * (k : ℝ) * ((v.val : ℝ) - (u.val : ℝ)) / n) by ring, Real.cos_neg]
    exact hstep v u hvu

end TrigHelpers

/-! ### 2. Dual Semidefinite Certificate and Upper Bound -/

section OddCycleUpperBound

/-- Explicit dual semidefinite certificate matrix on `Fin (2 * k + 1)` for Lovász's odd-cycle
bound: with `n = 2 * k + 1` and `c = cos (π / n)`, `oddCycleDualMatrix k` equals `n * c / (1 + c)`
on the diagonal, `n / (2 * (1 + c))` on edges of `cycleGraph n`, and `0` on distinct non-edges. -/
noncomputable def oddCycleDualMatrix (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  (((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
      (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) •
    (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) +
  (((2 * k + 1 : ℕ) : ℝ) /
      (2 * (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))))) •
    (cycleGraph (2 * k + 1)).adjMatrix ℝ

/-- Definitional expansion of `SimpleGraph.oddCycleDualMatrix`. -/
theorem oddCycleDualMatrix_def (k : ℕ) :
    oddCycleDualMatrix k =
      (((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
          (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) •
        (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) +
      (((2 * k + 1 : ℕ) : ℝ) /
          (2 * (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))))) •
        (cycleGraph (2 * k + 1)).adjMatrix ℝ := by
  rfl

/-- Entrywise evaluation of `SimpleGraph.oddCycleDualMatrix`. -/
@[simp, grind =]
theorem oddCycleDualMatrix_apply (k : ℕ) (u v : Fin (2 * k + 1)) :
    oddCycleDualMatrix k u v =
      (((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
          (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
        (if u = v then 1 else 0) +
      (((2 * k + 1 : ℕ) : ℝ) /
          (2 * (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))))) *
        (if (cycleGraph (2 * k + 1)).Adj u v then 1 else 0) := by
  classical
  rw [oddCycleDualMatrix_def]
  simp [Matrix.one_apply, SimpleGraph.adjMatrix_apply]

/-- `SimpleGraph.oddCycleDualMatrix k` is symmetric. -/
theorem isSymm_oddCycleDualMatrix (k : ℕ) : (oddCycleDualMatrix k).IsSymm :=
  Matrix.IsSymm.ext fun u v ↦ by
    simp only [oddCycleDualMatrix_apply, eq_comm (a := v) (b := u), adj_comm]

/-- Positive semidefiniteness of `oddCycleDualMatrix k - J` for `1 ≤ k`, proved by diagonalizing
in the real Fourier orthonormal basis `cycleFourierBasis (2 * k + 1)`. -/
theorem posSemidef_oddCycleDualMatrix_sub_allOnes {k : ℕ} (hk : 1 ≤ k) :
    (oddCycleDualMatrix k -
      Matrix.of (fun _ _ : Fin (2 * k + 1) ↦ (1 : ℝ))).PosSemidef := by
  have hN3 : 3 ≤ 2 * k + 1 := by omega
  have hN_pos : 0 < 2 * k + 1 := by omega
  set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hN_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set c : ℝ := Real.cos (Real.pi / n)
  have hc1_pos : 0 < 1 + c := oddCycle_one_add_cos_pos hk
  have hc1_ne : 1 + c ≠ 0 := hc1_pos.ne'
  let J : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
    Matrix.of (fun _ _ : Fin (2 * k + 1) ↦ (1 : ℝ))
  have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((isSymm_oddCycleDualMatrix k).isHermitian.sub hJ_symm.isHermitian) fun x ↦ ?_
  let b : OrthonormalBasis (Fin (2 * k + 1)) ℝ (EuclideanSpace ℝ (Fin (2 * k + 1))) :=
    cycleFourierBasis (2 * k + 1)
  let xL : EuclideanSpace ℝ (Fin (2 * k + 1)) := WithLp.toLp 2 x
  let α : Fin (2 * k + 1) → ℝ := fun m ↦ inner ℝ (b m) xL
  have hx_eq : x = ∑ m : Fin (2 * k + 1), α m • ⇑(b m) := by
    ext v
    have hv := congrArg (fun y : EuclideanSpace ℝ (Fin (2 * k + 1)) ↦ y v) (b.sum_repr' xL).symm
    simpa [xL, α, Finset.sum_apply] using hv
  have hnorm_sq : x ⬝ᵥ x = ∑ m : Fin (2 * k + 1), (α m) ^ 2 := by
    have hb := b.sum_sq_norm_inner_right xL
    rw [PiLp.norm_sq_eq_of_L2] at hb
    simpa [α, xL, dotProduct, Real.norm_eq_abs, sq] using hb.symm
  have hb_ortho : ∀ l m : Fin (2 * k + 1), ⇑(b l) ⬝ᵥ ⇑(b m) = if l = m then 1 else 0 := by
    intro l m
    have hortho := orthonormal_iff_ite.mp b.orthonormal l m
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hortho
    simpa [star_trivial, dotProduct_comm] using hortho
  have hb_eig : ∀ m : Fin (2 * k + 1),
      (cycleGraph (2 * k + 1)).adjMatrix ℝ *ᵥ ⇑(b m) =
        (2 * Real.cos (2 * Real.pi * (cycleFourierFreq (2 * k + 1) m : ℝ) / n)) • ⇑(b m) := by
    intro m
    have hvec := adjMatrix_mulVec_cycleFourierVec hN3 m
    rw [show b m = cycleFourierBasis (2 * k + 1) m from rfl, cycleFourierBasis_apply]
    set s : ℝ := if m.val = 0 ∨ 2 * m.val = 2 * k + 1 then 1 / Real.sqrt n else Real.sqrt (2 / n)
    change (cycleGraph (2 * k + 1)).adjMatrix ℝ *ᵥ (s • ⇑(cycleFourierVec (2 * k + 1) m)) =
      (2 * Real.cos (2 * Real.pi * (cycleFourierFreq (2 * k + 1) m : ℝ) / n)) •
        (s • ⇑(cycleFourierVec (2 * k + 1) m))
    rw [Matrix.mulVec_smul, hvec, smul_comm]
  have hA_quad : x ⬝ᵥ ((cycleGraph (2 * k + 1)).adjMatrix ℝ *ᵥ x) =
      ∑ m : Fin (2 * k + 1),
        (2 * Real.cos (2 * Real.pi * (cycleFourierFreq (2 * k + 1) m : ℝ) / n)) * (α m) ^ 2 := by
    conv_lhs => rw [hx_eq]
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, hb_eig, smul_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hb_ortho]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l (fun m _ hml ↦ by simp [hml.symm]) (by simp)]
    simp only [↓reduceIte]; ring
  let m₀ : Fin (2 * k + 1) := ⟨0, hN_pos⟩
  have hb0_apply : ∀ v : Fin (2 * k + 1), (b m₀) v = 1 / Real.sqrt n := by
    intro v
    rw [show b m₀ = cycleFourierBasis (2 * k + 1) m₀ from rfl, cycleFourierBasis_apply]
    simp only [m₀, ↓reduceIte, true_or, PiLp.smul_apply, smul_eq_mul, cycleFourierVec_apply,
      Nat.mul_zero, Nat.zero_le, cycleCosVec_zero, mul_one]
    rfl
  have hα0 : α m₀ = (1 / Real.sqrt n) * ∑ v : Fin (2 * k + 1), x v := by
    change inner ℝ (b m₀) xL = _
    rw [PiLp.inner_apply]
    simp only [xL, hb0_apply, RCLike.inner_apply, conj_trivial, mul_comm _ (1 / Real.sqrt n)]
    rw [← Finset.mul_sum]
  have hJ_quad : x ⬝ᵥ (J *ᵥ x) = n * (α m₀) ^ 2 := by
    have hsum_sq : x ⬝ᵥ (J *ᵥ x) = (∑ v : Fin (2 * k + 1), x v) ^ 2 := by
      simp only [J, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum_sq, hα0, mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_ne]
  have hquad_eq :
      x ⬝ᵥ ((oddCycleDualMatrix k - J) *ᵥ x) =
        ∑ m : Fin (2 * k + 1),
          ((n / (2 * (1 + c))) *
              (2 * c + 2 * Real.cos (2 * Real.pi * (cycleFourierFreq (2 * k + 1) m : ℝ) / n)) -
            if m = m₀ then n else 0) * (α m) ^ 2 := by
    rw [oddCycleDualMatrix_def]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change (n * c / (1 + c)) * (x ⬝ᵥ x) +
        (n / (2 * (1 + c))) * (x ⬝ᵥ ((cycleGraph (2 * k + 1)).adjMatrix ℝ *ᵥ x)) -
        x ⬝ᵥ (J *ᵥ x) = _
    rw [hnorm_sq, hA_quad, hJ_quad]
    have hm0_sum :
        n * (α m₀) ^ 2 = ∑ m : Fin (2 * k + 1), (if m = m₀ then n else 0) * (α m) ^ 2 := by
      rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by simp [hm]) (by simp)]; simp
    rw [hm0_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hc1_ne]
  simp only [star_trivial]
  rw [hquad_eq]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (sq_nonneg _)
  by_cases hm0 : m = m₀
  · subst hm0
    have hfreq0 : cycleFourierFreq (2 * k + 1) m₀ = 0 := by simp [m₀, cycleFourierFreq_apply]
    simp only [↓reduceIte, hfreq0, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    have hzero : (n / (2 * (1 + c))) * (2 * c + 2) - n = 0 := by field_simp [hc1_ne]; ring
    linarith
  · simp only [hm0, ↓reduceIte, sub_zero]
    have hfreq_le : cycleFourierFreq (2 * k + 1) m ≤ k := by
      have h2 := two_mul_cycleFourierFreq_le m; omega
    have hcos_ge := cos_two_pi_mul_freq_ge_neg_cos hk hfreq_le
    exact mul_nonneg (by positivity) (by linarith)

/-- **Lovász's odd-cycle upper bound**: for every `1 ≤ k`, `(cycleGraph (2 * k + 1)).lovaszTheta`
is bounded above by `(2 * k + 1) * cos (π / (2 * k + 1)) / (1 + cos (π / (2 * k + 1)))`. -/
theorem lovaszTheta_cycleGraph_odd_le (k : ℕ) (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).lovaszTheta ≤
      ((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := by
  have : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
  refine lovaszTheta_le_of_dual_certificate (M := oddCycleDualMatrix k)
    (fun u ↦ ?_) (fun u v huv hna ↦ ?_) (posSemidef_oddCycleDualMatrix_sub_allOnes hk)
  · simp [oddCycleDualMatrix_apply, SimpleGraph.irrefl]
  · simp [oddCycleDualMatrix_apply, huv, hna]

end OddCycleUpperBound

/-! ### 3. Primal Three-Dimensional Gram Certificate and Lower Bound -/

section OddCycleLowerBound

/-- Three-dimensional primal unit vector representation of `Fin (2 * k + 1)` at the highest
odd-cycle frequency `k`: with `n = 2 * k + 1` and `c = cos (π / n)`, vertex `v` is mapped to
`(√(c / (1 + c)), √(1 / (1 + c)) cos (2π k v / n), √(1 / (1 + c)) sin (2π k v / n))` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def oddCyclePrimalVec (k : ℕ) (v : Fin (2 * k + 1)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sqrt (Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))),
      Real.sqrt (1 / (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
        Real.cos (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)),
      Real.sqrt (1 / (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
        Real.sin (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ))]

/-- Definitional expansion of `SimpleGraph.oddCyclePrimalVec`. -/
theorem oddCyclePrimalVec_def (k : ℕ) :
    oddCyclePrimalVec k = fun v : Fin (2 * k + 1) ↦
      WithLp.toLp 2
        ![Real.sqrt (Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
            (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))),
          Real.sqrt (1 / (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
            Real.cos (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)),
          Real.sqrt (1 / (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
            Real.sin (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ))] := by
  rfl

/-- Coordinate evaluation of `SimpleGraph.oddCyclePrimalVec`. -/
@[simp, grind =]
theorem oddCyclePrimalVec_apply (k : ℕ) (v : Fin (2 * k + 1)) (i : Fin 3) :
    oddCyclePrimalVec k v i =
      ![Real.sqrt (Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
          (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))),
        Real.sqrt (1 / (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
          Real.cos (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)),
        Real.sqrt (1 / (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)))) *
          Real.sin (2 * Real.pi * (k : ℝ) * (v.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ))] i := by
  rfl

private lemma inner_oddCyclePrimalVec {k : ℕ} (hk : 1 ≤ k) (u v : Fin (2 * k + 1)) :
    inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k v) =
      (Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) +
        Real.cos (2 * Real.pi * (k : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) /
          ((2 * k + 1 : ℕ) : ℝ))) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := by
  set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set c : ℝ := Real.cos (Real.pi / n)
  have hc_pos : 0 < c := oddCycle_cos_pos hk
  have hc1_pos : 0 < 1 + c := oddCycle_one_add_cos_pos hk
  have hr_sq := Real.mul_self_sqrt (div_nonneg hc_pos.le hc1_pos.le)
  have hs_sq := Real.mul_self_sqrt (div_nonneg zero_le_one hc1_pos.le)
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [oddCyclePrimalVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, RCLike.inner_apply, conj_trivial]
  set αu : ℝ := 2 * Real.pi * (k : ℝ) * (u.val : ℝ) / n
  set αv : ℝ := 2 * Real.pi * (k : ℝ) * (v.val : ℝ) / n
  have hsub : 2 * Real.pi * (k : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / n = αu - αv := by
    dsimp [αu, αv]; ring
  calc Real.sqrt (c / (1 + c)) * Real.sqrt (c / (1 + c)) +
        (Real.sqrt (1 / (1 + c)) * Real.cos αv) * (Real.sqrt (1 / (1 + c)) * Real.cos αu) +
        (Real.sqrt (1 / (1 + c)) * Real.sin αv) * (Real.sqrt (1 / (1 + c)) * Real.sin αu)
    _ = c / (1 + c) +
        (1 / (1 + c)) * (Real.cos αu * Real.cos αv + Real.sin αu * Real.sin αv) := by
      linear_combination hr_sq + (Real.cos αu * Real.cos αv + Real.sin αu * Real.sin αv) * hs_sq
    _ = (c + Real.cos (αu - αv)) / (1 + c) := by rw [← Real.cos_sub]; ring
    _ = (c + Real.cos (2 * Real.pi * (k : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / n)) / (1 + c) := by
      rw [hsub]

/-- Normalized Gram matrix `(1 / (2 * k + 1)) • (⟪oddCyclePrimalVec k u, oddCyclePrimalVec k v⟫)`
attaining Lovász's primal semidefinite program on `cycleGraph (2 * k + 1)`. -/
noncomputable def oddCyclePrimalMatrix (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  (1 / ((2 * k + 1 : ℕ) : ℝ)) •
    Matrix.of (fun u v : Fin (2 * k + 1) ↦
      inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k v))

/-- Definitional expansion of `SimpleGraph.oddCyclePrimalMatrix`. -/
theorem oddCyclePrimalMatrix_def (k : ℕ) :
    oddCyclePrimalMatrix k =
      (1 / ((2 * k + 1 : ℕ) : ℝ)) •
        Matrix.of (fun u v : Fin (2 * k + 1) ↦
          inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k v)) := by
  rfl

/-- Entrywise evaluation of `SimpleGraph.oddCyclePrimalMatrix`. -/
@[simp, grind =]
theorem oddCyclePrimalMatrix_apply (k : ℕ) (u v : Fin (2 * k + 1)) :
    oddCyclePrimalMatrix k u v =
      (1 / ((2 * k + 1 : ℕ) : ℝ)) * inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k v) := by
  rw [oddCyclePrimalMatrix_def]; simp

/-- For every `1 ≤ k`, `oddCyclePrimalMatrix k` belongs to
`(cycleGraph (2 * k + 1)).lovaszThetaSet`. -/
theorem oddCyclePrimalMatrix_mem_lovaszThetaSet {k : ℕ} (hk : 1 ≤ k) :
    oddCyclePrimalMatrix k ∈ (cycleGraph (2 * k + 1)).lovaszThetaSet := by
  set n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by
    change 0 < ((2 * k + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 0 < 2 * k + 1)
  have hc1_pos : 0 < 1 + Real.cos (Real.pi / n) := oddCycle_one_add_cos_pos hk
  rw [mem_lovaszThetaSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · let G0 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
      Matrix.of (fun u v : Fin (2 * k + 1) ↦
        inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k v))
    have hG0_symm : G0.IsSymm := Matrix.IsSymm.ext fun u v ↦ by simp [G0, real_inner_comm]
    have hG0_psd : G0.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hG0_symm.isHermitian fun x ↦ ?_
      let w : EuclideanSpace ℝ (Fin 3) := ∑ u : Fin (2 * k + 1), x u • oddCyclePrimalVec k u
      have hw : x ⬝ᵥ (G0 *ᵥ x) = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial, dotProduct, Matrix.mulVec, G0, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [real_inner_comm (oddCyclePrimalVec k v) (oddCyclePrimalVec k u)]; ring
      simp only [star_trivial, hw]
      exact sq_nonneg ‖w‖
    rw [oddCyclePrimalMatrix_def]
    exact hG0_psd.smul (one_div_nonneg.mpr hn_pos.le)
  · simp only [Matrix.trace, Matrix.diag_apply, oddCyclePrimalMatrix_apply]
    have hdiag : ∀ u : Fin (2 * k + 1),
        inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k u) = 1 := fun u ↦ by
      rw [inner_oddCyclePrimalVec hk u u, sub_self, mul_zero, zero_div, Real.cos_zero, add_comm]
      exact div_self hc1_pos.ne'
    simp_rw [hdiag, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hn_pos.ne'
  · intro u v hadj
    rw [oddCyclePrimalMatrix_apply, inner_oddCyclePrimalVec hk u v, cos_two_pi_mul_k_adj hadj]
    simp

/-- Exact entry sum of `oddCyclePrimalMatrix k` for `1 ≤ k`. -/
theorem sum_oddCyclePrimalMatrix {k : ℕ} (hk : 1 ≤ k) :
    (∑ u : Fin (2 * k + 1), ∑ v : Fin (2 * k + 1), oddCyclePrimalMatrix k u v) =
      ((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) := by
  let n : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := by
    change 0 < ((2 * k + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 0 < 2 * k + 1)
  let c : ℝ := Real.cos (Real.pi / n)
  have hc_pos : 0 < c := oddCycle_cos_pos hk
  have hc1_pos : 0 < 1 + c := oddCycle_one_add_cos_pos hk
  obtain ⟨hcos_sum, hsin_sum⟩ := sum_cos_sin_odd_cycle_mode hk
  let S : EuclideanSpace ℝ (Fin 3) := ∑ u : Fin (2 * k + 1), oddCyclePrimalVec k u
  have hS_apply : ∀ i : Fin 3, S i = ∑ u : Fin (2 * k + 1), oddCyclePrimalVec k u i :=
    fun i ↦ by simp [S]
  have hS0 : S 0 = n * Real.sqrt (c / (1 + c)) := by
    rw [hS_apply 0]
    simp_rw [show ∀ u : Fin (2 * k + 1), oddCyclePrimalVec k u 0 = Real.sqrt (c / (1 + c)) from
      fun u ↦ by rw [oddCyclePrimalVec_apply]; rfl]
    simp [Finset.sum_const, n]
  have hS1 : S 1 = 0 := by
    rw [hS_apply 1]
    simp_rw [show ∀ u : Fin (2 * k + 1), oddCyclePrimalVec k u 1 =
        Real.sqrt (1 / (1 + c)) * Real.cos (2 * Real.pi * (k : ℝ) * (u.val : ℝ) / n) from
      fun u ↦ by rw [oddCyclePrimalVec_apply]; rfl, ← Finset.mul_sum]
    rw [hcos_sum, mul_zero]
  have hS2 : S 2 = 0 := by
    rw [hS_apply 2]
    simp_rw [show ∀ u : Fin (2 * k + 1), oddCyclePrimalVec k u 2 =
        Real.sqrt (1 / (1 + c)) * Real.sin (2 * Real.pi * (k : ℝ) * (u.val : ℝ) / n) from
      fun u ↦ by rw [oddCyclePrimalVec_apply]; rfl, ← Finset.mul_sum]
    rw [hsin_sum, mul_zero]
  have hsum_inner :
      (∑ u : Fin (2 * k + 1), ∑ v : Fin (2 * k + 1),
          inner ℝ (oddCyclePrimalVec k u) (oddCyclePrimalVec k v)) = inner ℝ S S := by
    simp only [S, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ real_inner_comm _ _
  have hSS : inner ℝ S S = n ^ 2 * (c / (1 + c)) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, hS0, hS1, hS2, mul_zero, add_zero]
    calc (n * Real.sqrt (c / (1 + c))) * (n * Real.sqrt (c / (1 + c)))
      _ = n ^ 2 * (Real.sqrt (c / (1 + c)) * Real.sqrt (c / (1 + c))) := by ring
      _ = n ^ 2 * (c / (1 + c)) := by rw [Real.mul_self_sqrt (div_nonneg hc_pos.le hc1_pos.le)]
  simp_rw [oddCyclePrimalMatrix_apply, ← Finset.mul_sum]
  rw [hsum_inner, hSS]
  change (1 / n) * (n ^ 2 * (c / (1 + c))) = n * c / (1 + c)
  field_simp [hn_pos.ne', hc1_pos.ne']

/-- **Lovász's odd-cycle lower bound**: for every `1 ≤ k`, `(cycleGraph (2 * k + 1)).lovaszTheta`
is bounded below by `(2 * k + 1) * cos (π / (2 * k + 1)) / (1 + cos (π / (2 * k + 1)))`. -/
theorem lovaszTheta_cycleGraph_odd_ge (k : ℕ) (hk : 1 ≤ k) :
    ((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) ≤
      (cycleGraph (2 * k + 1)).lovaszTheta := by
  rw [← sum_oddCyclePrimalMatrix hk]
  exact sum_le_lovaszTheta (oddCyclePrimalMatrix_mem_lovaszThetaSet hk)

end OddCycleLowerBound

/-! ### 4. Exact Odd-Cycle Formula, Shannon Capacity Bound, and Concrete Witnesses -/

section OddCycleExactAndShannon

/-- **Lovász's exact formula for the $\vartheta$-number of every odd cycle**: for all `1 ≤ k`,
`(cycleGraph (2 * k + 1)).lovaszTheta` equals
`(2 * k + 1) * cos (π / (2 * k + 1)) / (1 + cos (π / (2 * k + 1)))`. -/
theorem lovaszTheta_cycleGraph_odd (k : ℕ) (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).lovaszTheta =
      ((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) :=
  le_antisymm (lovaszTheta_cycleGraph_odd_le k hk) (lovaszTheta_cycleGraph_odd_ge k hk)

/-- **Lovász's upper bound on the Shannon capacity of every odd cycle**: for all `1 ≤ k`,
`(cycleGraph (2 * k + 1)).shannonCapacity` is at most
`(2 * k + 1) * cos (π / (2 * k + 1)) / (1 + cos (π / (2 * k + 1)))`. -/
theorem shannonCapacity_cycleGraph_odd_le (k : ℕ) (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).shannonCapacity ≤
      ((2 * k + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ)) /
        (1 + Real.cos (Real.pi / ((2 * k + 1 : ℕ) : ℝ))) :=
  (cycleGraph (2 * k + 1)).shannonCapacity_le_lovaszTheta.trans_eq
    (lovaszTheta_cycleGraph_odd k hk)

/-- Concrete `k = 1` evaluation: `(cycleGraph 3).lovaszTheta = 1`, verified directly via
`lovaszTheta_cycleGraph_odd 1` and `cos (π / 3) = 1 / 2`. -/
@[simp]
theorem lovaszTheta_cycleGraph_three : (cycleGraph 3).lovaszTheta = 1 := by
  have h1 := lovaszTheta_cycleGraph_odd 1 le_rfl
  norm_num [Real.cos_pi_div_three] at h1
  exact h1

/-- Concrete `k = 1` Shannon capacity evaluation: `(cycleGraph 3).shannonCapacity = 1`. -/
@[simp]
theorem shannonCapacity_cycleGraph_three : (cycleGraph 3).shannonCapacity = 1 := by
  refine le_antisymm ?_ ?_
  · have h1 := shannonCapacity_cycleGraph_odd_le 1 le_rfl
    norm_num [Real.cos_pi_div_three] at h1
    exact h1
  · have hs : (cycleGraph 3).IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
      simp [IsIndepSet]
    have hind : (1 : ℝ) ≤ ((cycleGraph 3).indepNum : ℝ) := by
      exact_mod_cast (by simpa using hs.card_le_indepNum : 1 ≤ (cycleGraph 3).indepNum)
    exact hind.trans (cycleGraph 3).indepNum_le_shannonCapacity

/-- Concrete `k = 2` specialization of the odd-cycle formula: at `2 * 2 + 1 = 5`, the closed-form
expression simplifies to `√5`, recovering `(cycleGraph 5).lovaszTheta = √5`. -/
theorem lovaszTheta_cycleGraph_five_eq_odd_formula :
    (cycleGraph 5).lovaszTheta = Real.sqrt 5 := by
  have h2 := lovaszTheta_cycleGraph_odd 2 (by decide)
  change (cycleGraph 5).lovaszTheta =
    ((5 : ℕ) : ℝ) * Real.cos (Real.pi / ((5 : ℕ) : ℝ)) /
      (1 + Real.cos (Real.pi / ((5 : ℕ) : ℝ))) at h2
  rw [h2]
  simp only [Nat.cast_ofNat, Real.cos_pi_div_five]
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (1 : ℝ) + (1 + Real.sqrt 5) / 4 ≠ 0 := by linarith
  field_simp [hden]
  nlinarith [hsq]

end OddCycleExactAndShannon

end SimpleGraph
