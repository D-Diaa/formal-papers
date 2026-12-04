/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.EffectiveRank
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Spectral Minimum Real Part, Jordan Nilpotency, Matrix Inequalities, and Moment Coercivity

Spectral, Loewner-order, controllability, observer-stabilization, and exponential moment-coercivity
tools over `ℝ`:

1. **Spectral minimum real part (`PaperLib.Matrix.minRealPartEigenvalue`)**: minimum real part among
   complex characteristic roots on a nonempty finite index type, Hurwitz stability of
   `-(A + (γ / 2) • 1)`, trace lower bound
   `(Fintype.card ι : ℝ) * PaperLib.Matrix.minRealPartEigenvalue A ≤ A.trace`, and evaluation.
2. **Jordan nilpotency index (`PaperLib.Matrix.maxJordanOrderAtMinRealPart`)**: maximal root
   multiplicity in the complex minimal polynomial among characteristic roots of minimal real part,
   bounds `1 ≤ PaperLib.Matrix.maxJordanOrderAtMinRealPart A ≤ Fintype.card ι`, nilpotency index and
   trace vanishing for zero spectra, and single-real-eigenvalue shift nilpotency and trace identity.
3. **Matrix trace, Loewner-order, and `L²`-operator norm inequalities**: `M ≤ ‖M‖ • 1`,
   `M ≤ M.trace • 1`, `1 ≤ ‖Q⁻¹‖ • Q`, symmetric–skew trace orthogonality,
   `(H * H).trace ≤ H.trace ^ 2`, symmetric congruence, and `‖M‖ ^ 2 ≤ (M * Mᵀ).trace`.
4. **Controllability shift invariance and observer-gain existence**: invariance under negation and
   `c • 1` shifts, `B ≠ 0` on nonempty controllable systems, and Kleinman–Gramian observer gain.
5. **Exponential polynomial moment coercivity (`PaperLib.Real`)**: integrability of
   `exp (-u) * u ^ m` on `(0, ∞)` and coercivity of
   `∫ u in Set.Ioi 0, Real.exp (-u) * (∑ j, a j * u ^ (j : ℕ)) ^ 2`.

## Main definitions

- `PaperLib.Matrix.minRealPartEigenvalue`: minimum real part among the complex characteristic roots
  of a real square matrix on a nonempty finite index type.
- `PaperLib.Matrix.maxJordanOrderAtMinRealPart`: maximal root multiplicity in the complex minimal
  polynomial among characteristic roots attaining the minimum real part.

## Main results

- `PaperLib.Matrix.nonempty_re_roots_charpoly_map`, `PaperLib.Matrix.minRealPartEigenvalue_def`,
  `PaperLib.Matrix.minRealPartEigenvalue_le_re`,
  `PaperLib.Matrix.exists_aeval_charpoly_re_eq_minRealPartEigenvalue`,
  `PaperLib.Matrix.isHurwitzStable_neg_add_smul_iff`,
  `PaperLib.Matrix.card_mul_minRealPartEigenvalue_le_trace`,
  `PaperLib.Matrix.minRealPartEigenvalue_eq_of_forall_aeval_eq`,
  `PaperLib.Matrix.minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero`,
  `PaperLib.Matrix.minRealPartEigenvalue_smul_one`, `PaperLib.Matrix.minRealPartEigenvalue_zero`,
  `PaperLib.Matrix.minRealPartEigenvalue_one`, `PaperLib.Matrix.maxJordanOrderAtMinRealPart_def`,
  `PaperLib.Matrix.one_le_maxJordanOrderAtMinRealPart`,
  `PaperLib.Matrix.maxJordanOrderAtMinRealPart_le_card`,
  `PaperLib.Matrix.maxJordanOrderAtMinRealPart_smul_one`,
  `PaperLib.Matrix.maxJordanOrderAtMinRealPart_zero`,
  `PaperLib.Matrix.maxJordanOrderAtMinRealPart_one`,
  `PaperLib.Matrix.charpoly_eq_X_pow_of_forall_aeval_eq_zero`,
  `PaperLib.Matrix.isNilpotent_of_forall_aeval_eq_zero`,
  `PaperLib.Matrix.pow_maxJordanOrderAtMinRealPart_eq_zero`,
  `PaperLib.Matrix.pow_maxJordanOrderAtMinRealPart_sub_one_ne_zero`,
  `PaperLib.Matrix.trace_eq_zero_of_forall_aeval_eq_zero`,
  `PaperLib.Matrix.trace_sq_eq_zero_of_forall_aeval_eq_zero`,
  `PaperLib.Matrix.exists_real_eigenvalue_pow_card_eq_zero`,
  `PaperLib.Matrix.sq_trace_eq_card_mul_trace_sq`,
  `PaperLib.Matrix.PosSemidef.le_trace_smul_one_of_real`,
  `PaperLib.Matrix.PosDef.one_le_l2_opNorm_inv_smul`,
  `PaperLib.Matrix.trace_mul_eq_zero_of_isSymm_of_skew`,
  `PaperLib.Matrix.trace_mul_self_le_sq_trace_of_posSemidef`,
  `PaperLib.Matrix.PosSemidef.congr_isSymm`, `PaperLib.Matrix.loewner_congr_isSymm`,
  `PaperLib.Matrix.l2_opNorm_sq_le_trace_mul_transpose`,
  `PaperLib.Matrix.isControllable_neg_matrix_iff`,
  `PaperLib.Matrix.isControllable_add_smul_one_matrix_iff`,
  `PaperLib.Matrix.IsControllable.ne_zero_of_nonempty`,
  `PaperLib.Matrix.IsObservable.exists_isHurwitzStable_sub_mul`.
- `PaperLib.Real.integrableOn_exp_neg_mul_pow`,
  `PaperLib.Real.exists_pos_mul_sum_sq_le_integral_exp_neg_poly_sq`.

## References

- S. Sastry, *Nonlinear Systems: Analysis, Stability, and Control*, Interdisciplinary Applied
  Mathematics, Springer, 1999, doi:10.1007/978-1-4757-3108-8.
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM Studies in Applied Mathematics, SIAM, 1994,
  doi:10.1137/1.9781611970777.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
- N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  doi:10.1137/1.9780898717778.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Spectral Minimum Real Part -/

section MinRealPartEigenvalue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_roots_charpoly_map_iff {A : Matrix ι ι ℝ} {z : ℂ} :
    z ∈ (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset ↔
      Polynomial.aeval z A.charpoly = 0 := by
  have hne : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap]

private lemma aeval_charpoly_eq_zero_iff_exists_eigenvector {A : Matrix ι ι ℝ} {z : ℂ} :
    Polynomial.aeval z A.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

omit [DecidableEq ι] in
private lemma real_imag_eigen_split {M : Matrix ι ι ℝ} {z : ℂ} {w : ι → ℂ}
    (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · simpa [Matrix.mulVec, dotProduct, Complex.mul_re] using congrArg Complex.re (congrFun hw i)
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

variable [Nonempty ι]

/-- On a nonempty finite index type, the set of real parts of the complex characteristic roots of a
real square matrix `A` is nonempty. -/
theorem nonempty_re_roots_charpoly_map (A : Matrix ι ι ℝ) :
    ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re).Nonempty := by
  have hcard : (A.charpoly.map (algebraMap ℝ ℂ)).roots.card = Fintype.card ι := by
    rw [IsAlgClosed.card_roots_eq_natDegree, ← Matrix.charpoly_map,
      Matrix.charpoly_natDegree_eq_dim]
  have hne : (A.charpoly.map (algebraMap ℝ ℂ)).roots ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.card_zero] at hcard; exact Fintype.card_ne_zero hcard.symm
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨z.re, Finset.mem_image_of_mem Complex.re (Multiset.mem_toFinset.mpr hz)⟩

/-- The minimum real part among the complex eigenvalues (roots of the characteristic polynomial) of
a real square matrix `A` on a nonempty finite index type `ι`. -/
def minRealPartEigenvalue (A : Matrix ι ι ℝ) : ℝ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re).min'
    (nonempty_re_roots_charpoly_map A)

/-- Definitional expansion of `PaperLib.Matrix.minRealPartEigenvalue`. -/
theorem minRealPartEigenvalue_def (A : Matrix ι ι ℝ) :
    minRealPartEigenvalue A =
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.image Complex.re).min'
        (nonempty_re_roots_charpoly_map A) := by rfl

/-- Every complex root `z` of `A.charpoly` satisfies `minRealPartEigenvalue A ≤ z.re`. -/
theorem minRealPartEigenvalue_le_re {A : Matrix ι ι ℝ} {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) : minRealPartEigenvalue A ≤ z.re :=
  Finset.min'_le _ z.re (Finset.mem_image_of_mem Complex.re (mem_roots_charpoly_map_iff.mpr hz))

/-- There exists a complex root `z` of `A.charpoly` attaining
`z.re = minRealPartEigenvalue A`. -/
theorem exists_aeval_charpoly_re_eq_minRealPartEigenvalue (A : Matrix ι ι ℝ) :
    ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ z.re = minRealPartEigenvalue A := by
  obtain ⟨z, hz, hz_re⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (nonempty_re_roots_charpoly_map A))
  exact ⟨z, mem_roots_charpoly_map_iff.mp hz, hz_re⟩

/-- Shifted negation `-(A + (γ / 2) • 1)` is Hurwitz stable if and only if
`-2 * minRealPartEigenvalue A < γ`. -/
theorem isHurwitzStable_neg_add_smul_iff (A : Matrix ι ι ℝ) (γ : ℝ) :
    (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))).IsHurwitzStable ↔
      -2 * minRealPartEigenvalue A < γ := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  have hmap_eq : (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))).map (algebraMap ℝ ℂ) =
      -(A.map (algebraMap ℝ ℂ) + ((γ / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · intro hstab
    obtain ⟨z, hz, _⟩ := exists_aeval_charpoly_re_eq_minRealPartEigenvalue A
    obtain ⟨v, hv, hAv⟩ := aeval_charpoly_eq_zero_iff_exists_eigenvector.mp hz
    have hre := hstab _ v hv <| by
      rw [hmap_eq, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv,
        ← add_smul, neg_smul]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re] at hre; linarith
  · intro hγ μ v hv hFv
    rw [hmap_eq, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hFv
    have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = (-μ - ((γ / 2 : ℝ) : ℂ)) • v := by
      ext i; have hi := congrFun hFv i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -hi
    have hle := minRealPartEigenvalue_le_re
      (aeval_charpoly_eq_zero_iff_exists_eigenvector.mpr ⟨v, hv, hAv⟩)
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hle; linarith

/-- On a nonempty finite index type `ι`,
`(Fintype.card ι : ℝ) * minRealPartEigenvalue A ≤ A.trace`. -/
theorem card_mul_minRealPartEigenvalue_le_trace (A : Matrix ι ι ℝ) :
    (Fintype.card ι : ℝ) * minRealPartEigenvalue A ≤ A.trace := by
  let Aℂ := A.map (algebraMap ℝ ℂ); have hsplits : Aℂ.charpoly.Splits := IsAlgClosed.splits _
  have hcard : Aℂ.charpoly.roots.card = Fintype.card ι := by
    rw [← hsplits.natDegree_eq_card_roots]; exact Matrix.charpoly_natDegree_eq_dim Aℂ
  have hsumC : Aℂ.charpoly.roots.sum = (A.trace : ℂ) := by
    have hns := hsplits.nextCoeff_eq_neg_sum_roots_of_monic (Matrix.charpoly_monic _)
    have htr := Matrix.trace_eq_neg_charpoly_nextCoeff Aℂ
    rw [show Aℂ.trace = (A.trace : ℂ) by simp [Aℂ, Matrix.trace]] at htr
    rw [← neg_neg Aℂ.charpoly.roots.sum, ← hns, ← htr]
  have hre : (Aℂ.charpoly.roots.map Complex.re).sum = (Aℂ.charpoly.roots.sum).re :=
    (map_multiset_sum Complex.reAddGroupHom Aℂ.charpoly.roots).symm
  rw [← show (Aℂ.charpoly.roots.map Complex.re).sum = A.trace by rw [hre, hsumC, Complex.ofReal_re]]
  have hnsmul := Multiset.card_nsmul_le_sum (a := minRealPartEigenvalue A) fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact minRealPartEigenvalue_le_re <| by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
      exact Polynomial.isRoot_of_mem_roots hz
  rwa [Multiset.card_map, hcard, nsmul_eq_mul] at hnsmul

/-- If every complex root of `A.charpoly` equals `(lam : ℂ)`, then
`minRealPartEigenvalue A = lam`. -/
theorem minRealPartEigenvalue_eq_of_forall_aeval_eq {A : Matrix ι ι ℝ} {lam : ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ)) :
    minRealPartEigenvalue A = lam := by
  obtain ⟨z, hz, hre⟩ := exists_aeval_charpoly_re_eq_minRealPartEigenvalue A
  rw [← hre, h z hz, Complex.ofReal_re]

/-- If every complex root of `A.charpoly` is `0`, then `minRealPartEigenvalue A = 0`. -/
theorem minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) : minRealPartEigenvalue A = 0 :=
  minRealPartEigenvalue_eq_of_forall_aeval_eq (by simpa using h)

/-- On a nonempty finite index type, `minRealPartEigenvalue (c • 1) = c`. -/
@[simp, grind =]
theorem minRealPartEigenvalue_smul_one (c : ℝ) :
    minRealPartEigenvalue (c • (1 : Matrix ι ι ℝ)) = c := by
  refine minRealPartEigenvalue_eq_of_forall_aeval_eq fun z hz ↦ ?_
  obtain ⟨v, hv, hmv⟩ := aeval_charpoly_eq_zero_iff_exists_eigenvector.mp hz
  have hmap : (c • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ hi (congrFun hmv i).symm

/-- On a nonempty finite index type, `minRealPartEigenvalue 0 = 0`. -/
@[simp, grind =] theorem minRealPartEigenvalue_zero :
    minRealPartEigenvalue (0 : Matrix ι ι ℝ) = 0 := by
  simpa using minRealPartEigenvalue_smul_one (ι := ι) 0

/-- On a nonempty finite index type, `minRealPartEigenvalue 1 = 1`. -/
@[simp, grind =] theorem minRealPartEigenvalue_one :
    minRealPartEigenvalue (1 : Matrix ι ι ℝ) = 1 := by
  simpa using minRealPartEigenvalue_smul_one (ι := ι) 1

end MinRealPartEigenvalue

/-! ### 2. Jordan Nilpotency Index and Spectral Characterization -/

section JordanNilpotency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section NonemptyJordan

variable [Nonempty ι]

/-- Maximal Jordan block order (root multiplicity in the complex minimal polynomial) among
characteristic roots of `A` having minimal real part `minRealPartEigenvalue A`. -/
def maxJordanOrderAtMinRealPart (A : Matrix ι ι ℝ) : ℕ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.filter
    (fun z ↦ z.re = minRealPartEigenvalue A)).sup
    (fun z ↦ (minpoly ℂ (A.map (algebraMap ℝ ℂ))).rootMultiplicity z)

/-- Definitional expansion of `PaperLib.Matrix.maxJordanOrderAtMinRealPart`. -/
theorem maxJordanOrderAtMinRealPart_def (A : Matrix ι ι ℝ) :
    maxJordanOrderAtMinRealPart A =
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.filter
        (fun z ↦ z.re = minRealPartEigenvalue A)).sup
        (fun z ↦ (minpoly ℂ (A.map (algebraMap ℝ ℂ))).rootMultiplicity z) := by rfl

/-- Every real square matrix on a nonempty finite index type has
`1 ≤ maxJordanOrderAtMinRealPart A`. -/
theorem one_le_maxJordanOrderAtMinRealPart (A : Matrix ι ι ℝ) :
    1 ≤ maxJordanOrderAtMinRealPart A := by
  obtain ⟨z, hz, hz_re⟩ := exists_aeval_charpoly_re_eq_minRealPartEigenvalue A
  let Aℂ := A.map (algebraMap ℝ ℂ)
  have hpos : 0 < (minpoly ℂ Aℂ).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos (minpoly.ne_zero (Matrix.isIntegral Aℂ))).mpr
      ((Matrix.isRoot_charpoly_iff_isRoot_minpoly Aℂ z).mp <| by
        rwa [Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap])
  exact hpos.trans_le <| Finset.le_sup (f := fun w ↦ (minpoly ℂ Aℂ).rootMultiplicity w)
    (Finset.mem_filter.mpr ⟨mem_roots_charpoly_map_iff.mpr hz, hz_re⟩)

/-- Every real square matrix on a nonempty finite index type satisfies
`maxJordanOrderAtMinRealPart A ≤ Fintype.card ι`. -/
theorem maxJordanOrderAtMinRealPart_le_card (A : Matrix ι ι ℝ) :
    maxJordanOrderAtMinRealPart A ≤ Fintype.card ι := by
  rw [maxJordanOrderAtMinRealPart_def]; refine Finset.sup_le fun z _ ↦ ?_
  let Aℂ := A.map (algebraMap ℝ ℂ)
  have hdeg := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd (minpoly ℂ Aℂ) z)
    (minpoly.ne_zero (Matrix.isIntegral Aℂ))
  rw [(Polynomial.monic_X_sub_C z).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  exact hdeg.trans <| (Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly Aℂ)
    (Matrix.charpoly_monic Aℂ).ne_zero).trans_eq (Matrix.charpoly_natDegree_eq_dim Aℂ)

/-- On a nonempty finite index type, `maxJordanOrderAtMinRealPart (c • 1) = 1`. -/
@[simp, grind =]
theorem maxJordanOrderAtMinRealPart_smul_one (c : ℝ) :
    maxJordanOrderAtMinRealPart (c • (1 : Matrix ι ι ℝ)) = 1 := by
  let A : Matrix ι ι ℝ := c • 1; let Aℂ : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ)
  have hAℂ : Aℂ = algebraMap ℂ (Matrix ι ι ℂ) (c : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Aℂ, A, hij, Algebra.algebraMap_eq_smul_one]
  have hmin : minpoly ℂ Aℂ = Polynomial.X - Polynomial.C (c : ℂ) :=
    hAℂ ▸ minpoly.eq_X_sub_C _ (c : ℂ)
  refine le_antisymm ?_ (one_le_maxJordanOrderAtMinRealPart A)
  rw [maxJordanOrderAtMinRealPart_def]; refine Finset.sup_le fun z _ ↦ ?_
  change (minpoly ℂ Aℂ).rootMultiplicity z ≤ 1; rw [hmin]
  by_cases hzc : z = (c : ℂ)
  · subst hzc; rw [Polynomial.rootMultiplicity_X_sub_C_self]
  · rw [Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def, sub_eq_zero, hzc])]
    exact Nat.zero_le 1

/-- On a nonempty finite index type, `maxJordanOrderAtMinRealPart 0 = 1`. -/
@[simp, grind =] theorem maxJordanOrderAtMinRealPart_zero :
    maxJordanOrderAtMinRealPart (0 : Matrix ι ι ℝ) = 1 := by
  simpa using maxJordanOrderAtMinRealPart_smul_one (ι := ι) 0

/-- On a nonempty finite index type, `maxJordanOrderAtMinRealPart 1 = 1`. -/
@[simp, grind =] theorem maxJordanOrderAtMinRealPart_one :
    maxJordanOrderAtMinRealPart (1 : Matrix ι ι ℝ) = 1 := by
  simpa using maxJordanOrderAtMinRealPart_smul_one (ι := ι) 1

end NonemptyJordan

/-- If every complex root of `A.charpoly` is `0`, then `A.charpoly = X ^ Fintype.card ι`. -/
theorem charpoly_eq_X_pow_of_forall_aeval_eq_zero {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    A.charpoly = Polynomial.X ^ Fintype.card ι := by
  let Aℂ := A.map (algebraMap ℝ ℂ); have hsplits : Aℂ.charpoly.Splits := IsAlgClosed.splits _
  have hcard : Aℂ.charpoly.roots.card = Fintype.card ι := by
    rw [← hsplits.natDegree_eq_card_roots]; exact Matrix.charpoly_natDegree_eq_dim Aℂ
  have hroots : Aℂ.charpoly.roots = Multiset.replicate (Fintype.card ι) (0 : ℂ) := by
    refine Multiset.eq_replicate.mpr ⟨hcard, fun z hz ↦ h z ?_⟩
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
    exact Polynomial.isRoot_of_mem_roots hz
  have hP : Aℂ.charpoly = Polynomial.X ^ Fintype.card ι := by
    rw [hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic _), hroots]; simp
  rw [Matrix.charpoly_map] at hP
  exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    (hP.trans (by simp : (Polynomial.X ^ Fintype.card ι : ℂ[X]) =
      (Polynomial.X ^ Fintype.card ι : ℝ[X]).map (algebraMap ℝ ℂ)))

/-- If every complex root of `A.charpoly` is `0`, then `A` is nilpotent. -/
theorem isNilpotent_of_forall_aeval_eq_zero {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) : IsNilpotent A :=
  ⟨Fintype.card ι, by
    simpa [charpoly_eq_X_pow_of_forall_aeval_eq_zero h] using Matrix.aeval_self_charpoly A⟩

private lemma minpoly_map_eq_X_pow_of_forall_aeval_eq_zero [Nonempty ι] {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    minpoly ℂ (A.map (algebraMap ℝ ℂ)) = Polynomial.X ^ maxJordanOrderAtMinRealPart A := by
  let Aℂ : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ)
  have hchar : Aℂ.charpoly = Polynomial.X ^ Fintype.card ι := by
    rw [Matrix.charpoly_map, charpoly_eq_X_pow_of_forall_aeval_eq_zero h]; simp
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow Polynomial.irreducible_X.prime (Fintype.card ι)).mp
    (hchar ▸ Matrix.minpoly_dvd_charpoly Aℂ)
  have hm_eq : minpoly ℂ Aℂ = Polynomial.X ^ k := Polynomial.eq_of_monic_of_associated
    (minpoly.monic (Matrix.isIntegral Aℂ)) (Polynomial.monic_X_pow k) hassoc
  have hmin_re := minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero h
  have hfilt : (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.filter
      (fun z ↦ z.re = minRealPartEigenvalue A) = {0} := by
    ext z; simp only [Finset.mem_filter, mem_roots_charpoly_map_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hz, _⟩ ↦ h z hz, ?_⟩
    rintro rfl; refine ⟨?_, by simp [hmin_re]⟩
    rw [charpoly_eq_X_pow_of_forall_aeval_eq_zero h, map_pow, Polynomial.aeval_X,
      zero_pow Fintype.card_ne_zero]
  have hord : maxJordanOrderAtMinRealPart A = k := by
    rw [maxJordanOrderAtMinRealPart_def, hfilt, Finset.sup_singleton]
    change (minpoly ℂ Aℂ).rootMultiplicity 0 = k
    rw [hm_eq, show (Polynomial.X : ℂ[X]) ^ k = (Polynomial.X - Polynomial.C 0) ^ k by simp,
      Polynomial.rootMultiplicity_X_sub_C_pow]
  rwa [hord]

/-- When all complex eigenvalues of `A` vanish, `A ^ maxJordanOrderAtMinRealPart A = 0`. -/
theorem pow_maxJordanOrderAtMinRealPart_eq_zero [Nonempty ι] {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    A ^ maxJordanOrderAtMinRealPart A = 0 := by
  let Aℂ : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ); have haev := minpoly.aeval ℂ Aℂ
  rw [minpoly_map_eq_X_pow_of_forall_aeval_eq_zero h, map_pow, Polynomial.aeval_X] at haev
  have hpow := (map_pow (algebraMap ℝ ℂ).mapMatrix A (maxJordanOrderAtMinRealPart A)).trans haev
  ext i j; exact (algebraMap ℝ ℂ).injective (by simpa using congrFun (congrFun hpow i) j)

/-- When all complex eigenvalues of `A` vanish, `A ^ (maxJordanOrderAtMinRealPart A - 1) ≠ 0`. -/
theorem pow_maxJordanOrderAtMinRealPart_sub_one_ne_zero [Nonempty ι] {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    A ^ (maxJordanOrderAtMinRealPart A - 1) ≠ 0 := by
  intro hzero; let Aℂ : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ)
  have hpow : Aℂ ^ (maxJordanOrderAtMinRealPart A - 1) = 0 :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix A (maxJordanOrderAtMinRealPart A - 1)).symm.trans
      (by simp [RingHom.mapMatrix_apply, hzero])
  have hdvd : minpoly ℂ Aℂ ∣ Polynomial.X ^ (maxJordanOrderAtMinRealPart A - 1) :=
    minpoly.dvd ℂ Aℂ (by simpa using hpow)
  rw [minpoly_map_eq_X_pow_of_forall_aeval_eq_zero h] at hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd
    (pow_ne_zero (maxJordanOrderAtMinRealPart A - 1) Polynomial.X_ne_zero)
  simp only [Polynomial.natDegree_X_pow] at hdeg
  have h1 := one_le_maxJordanOrderAtMinRealPart A; omega

/-- If every complex root of `A.charpoly` is `0`, then `A.trace = 0`. -/
theorem trace_eq_zero_of_forall_aeval_eq_zero {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) : A.trace = 0 := by
  by_cases hne : Nonempty ι
  · rw [Matrix.trace_eq_neg_charpoly_coeff, charpoly_eq_X_pow_of_forall_aeval_eq_zero h,
      Polynomial.coeff_X_pow]
    simp [show Fintype.card ι - 1 ≠ Fintype.card ι by have := Fintype.card_pos (α := ι); omega]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- If every complex root of `A.charpoly` is `0`, then `(A ^ 2).trace = 0`. -/
theorem trace_sq_eq_zero_of_forall_aeval_eq_zero {A : Matrix ι ι ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) : (A ^ 2).trace = 0 := by
  refine trace_eq_zero_of_forall_aeval_eq_zero fun z hz ↦ ?_
  obtain ⟨v, hv, hmv⟩ := aeval_charpoly_eq_zero_iff_exists_eigenvector.mp hz
  obtain ⟨k, hk⟩ := isNilpotent_of_forall_aeval_eq_zero h
  have hnil2 : (A ^ 2) ^ k = 0 := by rw [← pow_mul, mul_comm, pow_mul, hk, zero_pow two_ne_zero]
  have hmap_pow : ((A ^ 2).map (algebraMap ℝ ℂ)) ^ k = 0 :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix (A ^ 2) k).symm.trans
      (by simp [RingHom.mapMatrix_apply, hnil2])
  have heig_pow : ∀ m : ℕ, (((A ^ 2).map (algebraMap ℝ ℂ)) ^ m) *ᵥ v = (z ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmv, smul_smul, mul_comm,
        pow_succ']
  exact eq_zero_of_pow_eq_zero
    ((smul_eq_zero.mp (by rw [← heig_pow k, hmap_pow, Matrix.zero_mulVec])).resolve_right hv)

private lemma forall_aeval_sub_smul_eq_zero {A : Matrix ι ι ℝ} {lam : ℝ}
    (h : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ)) :
    ∀ z : ℂ, Polynomial.aeval z (A - lam • (1 : Matrix ι ι ℝ)).charpoly = 0 → z = 0 := by
  intro z hz; obtain ⟨v, hv, hmv⟩ := aeval_charpoly_eq_zero_iff_exists_eigenvector.mp hz
  have hmap : (A - lam • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) - (lam : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add,
    ← add_smul] at hmv
  exact add_eq_right.mp
    (h (z + (lam : ℂ)) (aeval_charpoly_eq_zero_iff_exists_eigenvector.mpr ⟨v, hv, hmv⟩))

/-- If all complex eigenvalues of `A` equal a single real value `lam`, then
`(A - lam • 1) ^ Fintype.card ι = 0`. -/
theorem exists_real_eigenvalue_pow_card_eq_zero {A : Matrix ι ι ℝ}
    (h : ∃ lam : ℝ, ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ)) :
    ∃ lam : ℝ, (A - lam • (1 : Matrix ι ι ℝ)) ^ Fintype.card ι = 0 := by
  obtain ⟨lam, hlam⟩ := h; refine ⟨lam, ?_⟩
  simpa [charpoly_eq_X_pow_of_forall_aeval_eq_zero (forall_aeval_sub_smul_eq_zero hlam)] using
    Matrix.aeval_self_charpoly (A - lam • (1 : Matrix ι ι ℝ))

/-- If all complex eigenvalues of `A` equal a single real value, then
`A.trace ^ 2 = (Fintype.card ι : ℝ) * (A ^ 2).trace`. -/
theorem sq_trace_eq_card_mul_trace_sq {A : Matrix ι ι ℝ}
    (h : ∃ lam : ℝ, ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = (lam : ℂ)) :
    A.trace ^ 2 = (Fintype.card ι : ℝ) * (A ^ 2).trace := by
  obtain ⟨lam, hlam⟩ := h; have hsub := forall_aeval_sub_smul_eq_zero hlam
  have htr1 := trace_eq_zero_of_forall_aeval_eq_zero hsub
  have htr2 := trace_sq_eq_zero_of_forall_aeval_eq_zero hsub
  have hA1 : A.trace = (Fintype.card ι : ℝ) * lam := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, sub_eq_zero] at htr1
    linarith
  have hsq_expand : (A - lam • (1 : Matrix ι ι ℝ)) ^ 2 =
      A ^ 2 - (2 * lam) • A + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
    ext i j; simp [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_apply]; ring
  rw [hsq_expand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul, hA1] at htr2
  have hA2 : (A ^ 2).trace = (Fintype.card ι : ℝ) * lam ^ 2 := by linarith
  rw [hA1, hA2]; ring

end JordanNilpotency

/-! ### 3. Matrix Loewner, Trace, and `L²`-Operator Norm Inequalities -/

section MatrixInequalities

variable {ι : Type*} [Fintype ι]

private theorem posSemidef_le_l2_opNorm_smul_one [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) : M ≤ ‖M‖ • (1 : Matrix ι ι ℝ) :=
  Matrix.le_iff.mpr hM.l2_opNorm_smul_one_sub_posSemidef

/-- Every real positive semidefinite matrix `M` satisfies `M ≤ M.trace • 1` in the Loewner order.
-/
theorem PosSemidef.le_trace_smul_one_of_real [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) : M ≤ M.trace • (1 : Matrix ι ι ℝ) := by
  refine (posSemidef_le_l2_opNorm_smul_one hM).trans ?_; rw [Matrix.le_iff, ← sub_smul]
  exact _root_.Matrix.PosSemidef.one.smul (sub_nonneg.mpr hM.l2_opNorm_le_trace)

/-- Every real positive definite matrix `Q` satisfies `(1 : Matrix ι ι ℝ) ≤ ‖Q⁻¹‖ • Q` in the
Loewner order. -/
theorem PosDef.one_le_l2_opNorm_inv_smul [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (1 : Matrix ι ι ℝ) ≤ ‖Q⁻¹‖ • Q := by
  by_cases hne : Nonempty ι
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hQ.isHermitian.eq], fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.one_mulVec, sub_nonneg, hQ.l2_opNorm_inv_eq_inv_minEigenvalue]
    have hpos := hQ.minEigenvalue_pos
    calc x ⬝ᵥ x = hQ.isHermitian.minEigenvalue⁻¹ * (hQ.isHermitian.minEigenvalue * (x ⬝ᵥ x)) :=
          by field_simp [hpos.ne']
      _ ≤ hQ.isHermitian.minEigenvalue⁻¹ * (x ⬝ᵥ Q *ᵥ x) :=
          mul_le_mul_of_nonneg_left (hQ.isHermitian.minEigenvalue_mul_dotProduct_le x)
            (inv_nonneg.mpr hpos.le)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (1 : Matrix ι ι ℝ) 0, Subsingleton.elim (‖Q⁻¹‖ • Q) 0]

/-- The product of a real symmetric matrix `H` and a real skew-symmetric matrix `K` has zero trace.
-/
theorem trace_mul_eq_zero_of_isSymm_of_skew {H K : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hK : Kᵀ = -K) : (H * K).trace = 0 := by
  have hneg : (H * K).trace = -(H * K).trace := by
    conv_lhs =>
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hH.eq, hK, Matrix.neg_mul,
        Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

/-- For any real positive semidefinite matrix `H`, `(H * H).trace ≤ H.trace ^ 2`. -/
theorem trace_mul_self_le_sq_trace_of_posSemidef {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    (H * H).trace ≤ H.trace ^ 2 := by
  classical
  calc (H * H).trace ≤ ‖H‖ * H.trace := hH.trace_sq_le_l2_opNorm_mul_trace
    _ ≤ H.trace * H.trace := mul_le_mul_of_nonneg_right hH.l2_opNorm_le_trace hH.trace_nonneg
    _ = H.trace ^ 2 := (sq _).symm

/-- Congruence by a real symmetric matrix `Q` preserves positive semidefiniteness. -/
theorem PosSemidef.congr_isSymm {M Q : Matrix ι ι ℝ} (hM : M.PosSemidef) (hQ : Q.IsSymm) :
    (Q * M * Q).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq] using
    hM.mul_mul_conjTranspose_same Q

/-- Congruence by a real symmetric matrix `Q` preserves the Loewner order. -/
theorem loewner_congr_isSymm {X Y Q : Matrix ι ι ℝ} (hXY : X ≤ Y) (hQ : Q.IsSymm) :
    Q * X * Q ≤ Q * Y * Q := by
  rw [Matrix.le_iff, show Q * Y * Q - Q * X * Q = Q * (Y - X) * Q by
    rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact PosSemidef.congr_isSymm (Matrix.le_iff.mp hXY) hQ

/-- For any real matrix `M : Matrix ι κ ℝ`, `‖M‖ ^ 2 ≤ (M * Mᵀ).trace`. -/
theorem l2_opNorm_sq_le_trace_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ‖M‖ ^ 2 ≤ (M * Mᵀ).trace := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  rw [show ‖M‖ ^ 2 = ‖Mᵀ * M‖ by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self M,
    Matrix.conjTranspose_eq_transpose_of_trivial], Matrix.trace_mul_comm M Mᵀ]
  exact hpsd.l2_opNorm_le_trace

end MatrixInequalities

/-! ### 4. Controllability Shift Invariance and Observer-Gain Existence -/

section ControllabilityAndObserver

/-- Negating the state matrix preserves Kalman controllability over any commutative ring. -/
@[grind =]
theorem isControllable_neg_matrix_iff {R ι m : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype m] (A : Matrix ι ι R) (B : Matrix ι m R) :
    (-A).IsControllable B ↔ A.IsControllable B := by
  have hle : ∀ M : Matrix ι ι R, reachableSubmodule (-M) B ≤ reachableSubmodule M B := fun M ↦ by
    rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨v, rfl⟩
    change ((-M) ^ k * B) *ᵥ v ∈ reachableSubmodule M B
    rw [← neg_one_smul R M, smul_pow, Matrix.smul_mul, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (pow_mul_mulVec_mem_reachableSubmodule M B k v)
  rw [isControllable_iff, isControllable_iff]
  refine ⟨fun h ↦ top_le_iff.mp (h ▸ hle A), fun h ↦ top_le_iff.mp (h ▸ ?_)⟩
  simpa only [neg_neg] using hle (-A)

/-- Shifting the state matrix by a scalar multiple of the identity `c • 1` preserves Kalman
controllability over any commutative ring. -/
theorem isControllable_add_smul_one_matrix_iff {R ι m : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Fintype m] (A : Matrix ι ι R) (B : Matrix ι m R) (c : R) :
    (A + c • (1 : Matrix ι ι R)).IsControllable B ↔ A.IsControllable B := by
  have hle : ∀ (M : Matrix ι ι R) (a : R),
      reachableSubmodule (M + a • (1 : Matrix ι ι R)) B ≤ reachableSubmodule M B := fun M a ↦ by
    rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨v, rfl⟩
    induction k generalizing v with
    | zero => simpa using mulVec_mem_reachableSubmodule M B v
    | succ k ih =>
      change ((M + a • (1 : Matrix ι ι R)) ^ (k + 1) * B) *ᵥ v ∈ reachableSubmodule M B
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      exact add_mem (map_mulVecLin_reachableSubmodule_le M B ⟨_, ih v, rfl⟩)
        (Submodule.smul_mem _ a (ih v))
  rw [isControllable_iff, isControllable_iff]
  refine ⟨fun h ↦ top_le_iff.mp (h ▸ hle A c), fun h ↦ top_le_iff.mp (h ▸ ?_)⟩
  have hback := hle (A + c • (1 : Matrix ι ι R)) (-c); rwa [neg_smul, add_neg_cancel_right] at hback

/-- On a nonempty state space over a nontrivial commutative ring, controllability of `(A, B)`
implies `B ≠ 0`. -/
theorem IsControllable.ne_zero_of_nonempty {R ι m : Type*} [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Fintype m] [Nonempty ι]
    {A : Matrix ι ι R} {B : Matrix ι m R} (hctrl : A.IsControllable B) : B ≠ 0 := by
  intro hB; subst hB; rw [isControllable_iff, reachableSubmodule_def] at hctrl
  have hbot : (⨆ k : ℕ, LinearMap.range ((A ^ k * (0 : Matrix ι m R)).mulVecLin)) = ⊥ := by simp
  rw [hbot] at hctrl; exact top_ne_bot hctrl.symm

private lemma norm_eigenvalue_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {z : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : ‖z‖ ≤ ‖M‖ := by
  let uRe : ι → ℝ := fun i ↦ (v i).re; let uIm : ι → ℝ := fun i ↦ (v i).im
  have hnorm_v : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hsq_v : ∑ i : ι, ‖v i‖ ^ 2 = ‖WithLp.toLp 2 uRe‖ ^ 2 + ‖WithLp.toLp 2 uIm‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [uRe, uIm, sq]
  have hcoord : ∀ i : ι, ‖((M.map (algebraMap ℝ ℂ)) *ᵥ v) i‖ ^ 2 =
      ((M *ᵥ uRe) i) ^ 2 + ((M *ᵥ uIm) i) ^ 2 := fun i ↦ by
    have hre : (((M.map (algebraMap ℝ ℂ)) *ᵥ v) i).re = (M *ᵥ uRe) i := by
      simp [uRe, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
    have him : (((M.map (algebraMap ℝ ℂ)) *ᵥ v) i).im = (M *ᵥ uIm) i := by
      simp [uIm, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
  have hsq_Mv : ‖z‖ ^ 2 * ∑ i : ι, ‖v i‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 uRe)‖ ^ 2 +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 uIm)‖ ^ 2 := calc
    ‖z‖ ^ 2 * ∑ i : ι, ‖v i‖ ^ 2 = ∑ i : ι, ‖((M.map (algebraMap ℝ ℂ)) *ᵥ v) i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun hmv i, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 uRe)‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 uIm)‖ ^ 2 := by
      simp_rw [hcoord, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
  have hle_vec : ∀ x : ι → ℝ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)‖ ^ 2 ≤
      ‖M‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
    have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 x)
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg M) <| le_of_mul_le_mul_right
    (by rw [hsq_Mv, hsq_v, mul_add]; exact add_le_add (hle_vec uRe) (hle_vec uIm)) hnorm_v

/-- **Continuous-time observer-gain existence**: if `(A, C)` is Kalman observable over `ℝ`, then
there exists an observer gain `L : Matrix ι ρ ℝ` such that `A - L * C` is Hurwitz stable. -/
theorem IsObservable.exists_isHurwitzStable_sub_mul {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ρ] {A : Matrix ι ι ℝ} {C : Matrix ρ ι ℝ} (hobs : A.IsObservable C) :
    ∃ L : Matrix ι ρ ℝ, (A - L * C).IsHurwitzStable := by
  let σ : ℝ := ‖Aᵀ‖ + 1; let F : Matrix ι ι ℝ := -(Aᵀ + σ • (1 : Matrix ι ι ℝ))
  have hF_hurwitz : F.IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]; intro z v hv hFv
    have hFmap : F.map (algebraMap ℝ ℂ) =
        -(Aᵀ.map (algebraMap ℝ ℂ) + (σ : ℂ) • (1 : Matrix ι ι ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [F, hij]
    rw [hFmap, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hFv
    have hATv : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (-z - (σ : ℂ)) • v := by
      ext i; have hi := congrFun hFv i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -hi
    have hre : -‖Aᵀ‖ ≤ (-z - (σ : ℂ)).re := neg_le_of_abs_le
      ((Complex.abs_re_le_norm (-z - (σ : ℂ))).trans (norm_eigenvalue_le_l2_opNorm hv hATv))
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, σ] at hre; linarith
  have hF_ctrl : F.IsControllable Cᵀ := by
    rw [isControllable_neg_matrix_iff, isControllable_add_smul_one_matrix_iff]
    exact isObservable_iff_isControllable_transpose.mp hobs
  let W : Matrix ι ι ℝ := infiniteControllabilityGramian F Cᵀ
  have hW_pd : W.PosDef := hF_hurwitz.posDef_infiniteControllabilityGramian hF_ctrl
  have hW_lyap : F * W + W * Fᵀ = -(Cᵀ * C) := by
    simpa [W, Matrix.transpose_transpose] using
      hF_hurwitz.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ
  have hW_symm : Wᵀ = W := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_pd.isHermitian.eq
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_pd.isUnit
  have hATW : Aᵀ * W + W * A = Cᵀ * C - (2 * σ) • W := by
    rw [show Fᵀ = -(A + σ • (1 : Matrix ι ι ℝ)) by
      simp [F, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul]] at hW_lyap
    have hneg : -(Aᵀ * W + W * A + (2 * σ) • W) = -(Cᵀ * C) := by
      calc -(Aᵀ * W + W * A + (2 * σ) • W) = -(Aᵀ + σ • 1) * W + W * -(A + σ • 1) := by
            rw [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg,
              Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, two_mul, add_smul]; abel
        _ = -(Cᵀ * C) := hW_lyap
    exact eq_sub_of_add_eq (neg_inj.mp hneg)
  let L : Matrix ι ρ ℝ := W⁻¹ * Cᵀ; refine ⟨L, ?_⟩
  have hclosed_lyap : (A - L * C)ᵀ * W + W * (A - L * C) = -(2 * σ) • W - Cᵀ * C := by
    have hWL : W * L = Cᵀ := by
      dsimp [L]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
    have hLTW : Lᵀ * W = C := by
      dsimp [L]; rw [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, hW_symm, Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW_det,
        Matrix.mul_one]
    calc (A - L * C)ᵀ * W + W * (A - L * C)
        = Aᵀ * W - Cᵀ * (Lᵀ * W) + (W * A - (W * L) * C) := by
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_assoc Cᵀ Lᵀ W, Matrix.mul_assoc W L C]
      _ = -(2 * σ) • W - Cᵀ * C := by rw [hLTW, hWL, sub_add_sub_comm, hATW, neg_smul]; abel
  rw [isHurwitzStable_iff_forall_eigenvector]; intro z w hw hMw
  set u : ι → ℝ := fun i ↦ (w i).re; set v : ι → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; apply hw; ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hsplit := real_imag_eigen_split hMw
  have hsym_W : ∀ x y : ι → ℝ, x ⬝ᵥ W *ᵥ y = y ⬝ᵥ W *ᵥ x := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm, dotProduct_comm]
  have hE_pos : 0 < u ⬝ᵥ W *ᵥ u + v ⬝ᵥ W *ᵥ v := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hW_pd.dotProduct_mulVec_pos hu)
        (by simpa [star_trivial] using hW_pd.posSemidef.dotProduct_mulVec_nonneg v)
    · exact add_pos_of_nonneg_of_pos
        (by simpa [star_trivial] using hW_pd.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa [star_trivial] using hW_pd.dotProduct_mulVec_pos hv)
  have hdiss : ∀ x : ι → ℝ, x ⬝ᵥ W *ᵥ ((A - L * C) *ᵥ x) ≤ -σ * (x ⬝ᵥ W *ᵥ x) := fun x ↦ by
    have h2 : 2 * (x ⬝ᵥ W *ᵥ ((A - L * C) *ᵥ x)) = x ⬝ᵥ (-(2 * σ) • W - Cᵀ * C) *ᵥ x := by
      calc 2 * (x ⬝ᵥ W *ᵥ ((A - L * C) *ᵥ x))
          = ((A - L * C) *ᵥ x) ⬝ᵥ (W *ᵥ x) + x ⬝ᵥ W *ᵥ ((A - L * C) *ᵥ x) := by
            rw [hsym_W x ((A - L * C) *ᵥ x)]; ring
        _ = x ⬝ᵥ ((A - L * C)ᵀ * W + W * (A - L * C)) *ᵥ x := by
            rw [Matrix.add_mulVec, dotProduct_add]; congr 1
            · rw [← Matrix.vecMul_transpose (A - L * C) x, ← Matrix.dotProduct_mulVec,
                Matrix.mulVec_mulVec]
            · rw [← Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ (-(2 * σ) • W - Cᵀ * C) *ᵥ x := by rw [hclosed_lyap]
    conv_rhs at h2 =>
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hgram : 0 ≤ x ⬝ᵥ (Cᵀ * C) *ᵥ x := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have hrate : u ⬝ᵥ W *ᵥ ((A - L * C) *ᵥ u) + v ⬝ᵥ W *ᵥ ((A - L * C) *ᵥ v) =
      z.re * (u ⬝ᵥ W *ᵥ u + v ⬝ᵥ W *ᵥ v) := by
    rw [hsplit.1, hsplit.2, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hsym_W u v]; ring
  exact (le_of_mul_le_mul_right (show z.re * (u ⬝ᵥ W *ᵥ u + v ⬝ᵥ W *ᵥ v) ≤
    -σ * (u ⬝ᵥ W *ᵥ u + v ⬝ᵥ W *ᵥ v) by linarith [hdiss u, hdiss v, hrate]) hE_pos).trans_lt
      (neg_lt_zero.mpr (by positivity))

end ControllabilityAndObserver

end PaperLib.Matrix

/-! ### 5. Exponential Polynomial Moment Coercivity -/

namespace PaperLib.Real

/-- For every `m : ℕ`, `u ↦ Real.exp (-u) * u ^ m` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_pow (m : ℕ) :
    IntegrableOn (fun u : ℝ ↦ _root_.Real.exp (-u) * u ^ m) (Set.Ioi 0) := by
  simpa only [add_sub_cancel_right, _root_.Real.rpow_natCast] using
    _root_.Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)

private lemma exp_neg_poly_sq_eq_sum (k : ℕ) (a : Fin k → ℝ) (u : ℝ) :
    _root_.Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k,
        (a i * a j) * (_root_.Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ))) := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring

private lemma integrableOn_exp_neg_poly_sq (k : ℕ) (a : Fin k → ℝ) :
    IntegrableOn (fun u : ℝ ↦ _root_.Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2)
      (Set.Ioi 0) := by
  rw [show (fun u : ℝ ↦ _root_.Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2) =
      fun u ↦ ∑ i : Fin k, ∑ j : Fin k,
        (a i * a j) * (_root_.Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ)))
      from funext (exp_neg_poly_sq_eq_sum k a)]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (integrableOn_exp_neg_mul_pow ((i : ℕ) + (j : ℕ))).const_mul (a i * a j)

private lemma integral_exp_neg_poly_sq_pos {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : v ≠ 0) :
    0 < ∫ u in Set.Ioi (0 : ℝ),
      _root_.Real.exp (-u) * (∑ j : Fin k, v j * u ^ (j : ℕ)) ^ 2 := by
  let p : ℝ[X] := ∑ j : Fin k, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hp_eval : ∀ u : ℝ, p.eval u = ∑ j : Fin k, v j * u ^ (j : ℕ) := fun u ↦ by
    dsimp only [p]; rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hp_ne : p ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
    intro hp0; have hc : p.coeff (j₀ : ℕ) = v j₀ := by
      simp only [p, ← Polynomial.lcoeff_apply, map_sum]; rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne; simp [Fin.val_inj.ne.mpr hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hp0, Polynomial.coeff_zero] at hc; exact hj₀ hc.symm
  let g : ℝ → ℝ := fun u ↦ _root_.Real.exp (-u) * (p.eval u) ^ 2
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦ mul_nonneg (_root_.Real.exp_pos (-u)).le (sq_nonneg _)
  refine lt_of_le_of_ne (by simpa only [g, hp_eval] using
    (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hg_nn u)) fun hzero ↦ ?_
  have heqOn := MeasureTheory.Measure.eqOn_open_of_ae_eq
    ((setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) (by
      simpa only [g, hp_eval] using integrableOn_exp_neg_poly_sq k v.ofLp)).mp
      (by simpa only [g, hp_eval] using hzero.symm)) isOpen_Ioi (show Continuous g from by
        change Continuous fun u : ℝ ↦ _root_.Real.exp (-u) * (p.eval u) ^ 2; fun_prop).continuousOn
    continuousOn_const
  have hroots : ∀ n : ℕ, p.IsRoot ((n + 1 : ℕ) : ℝ) := fun n ↦ sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (heqOn (by positivity : (0 : ℝ) < (n + 1 : ℕ)))).resolve_left
      (_root_.Real.exp_pos _).ne')
  let S : Finset ℝ := (Finset.range (p.natDegree + 1)).image fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)
  have hS_card : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ Nat.cast_injective
      (by linarith [show (a : ℝ) + 1 = (b : ℝ) + 1 by exact_mod_cast hab] : (a : ℝ) = b)),
      Finset.card_range]
  exact absurd (hS_card.symm.trans_le ((Finset.card_le_card fun x hx ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hroots n))).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)))) (Nat.not_succ_le_self _)

/-- **Exponential polynomial moment coercivity**: for every `k : ℕ`, there exists `c > 0` such
that `c * ∑ j : Fin k, (a j) ^ 2 ≤ ∫ u in Ioi 0, exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2`
for all coefficient vectors `a : Fin k → ℝ`. -/
theorem exists_pos_mul_sum_sq_le_integral_exp_neg_poly_sq (k : ℕ) :
    ∃ c > 0, ∀ a : Fin k → ℝ,
      c * ∑ j : Fin k, (a j) ^ 2 ≤
        ∫ u in Set.Ioi (0 : ℝ), _root_.Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2 := by
  cases k with
  | zero => exact ⟨1, one_pos, fun _ ↦ by simp⟩
  | succ m =>
    let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun v ↦
      ∫ u in Set.Ioi (0 : ℝ), _root_.Real.exp (-u) * (∑ j : Fin (m + 1), v j * u ^ (j : ℕ)) ^ 2
    have hf_cont : Continuous f := by
      let M : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦
        ∫ u in Set.Ioi (0 : ℝ), _root_.Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ))
      rw [show f = fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (v i * v j) * M i j by
        ext v; change (∫ u in Set.Ioi (0 : ℝ),
            _root_.Real.exp (-u) * (∑ j : Fin (m + 1), v j * u ^ (j : ℕ)) ^ 2) = _
        rw [show (fun u : ℝ ↦
              _root_.Real.exp (-u) * (∑ j : Fin (m + 1), v j * u ^ (j : ℕ)) ^ 2) =
            fun u ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (v i * v j) * (_root_.Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ))) from
            funext (exp_neg_poly_sq_eq_sum (m + 1) v.ofLp),
          integral_finsetSum Finset.univ fun (i : Fin (m + 1)) _ ↦
            integrable_finsetSum Finset.univ fun (j : Fin (m + 1)) _ ↦
              (integrableOn_exp_neg_mul_pow ((i : ℕ) + (j : ℕ))).const_mul (v i * v j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun (j : Fin (m + 1)) _ ↦
          (integrableOn_exp_neg_mul_pow ((i : ℕ) + (j : ℕ))).const_mul (v i * v j)]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _]
      fun_prop
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).exists_isMinOn
        ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ hf_cont.continuousOn
    refine ⟨f v₀, integral_exp_neg_poly_sq_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v₀, hv₀_mem⟩),
      fun a ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 a
    by_cases hw : w = 0
    · have ha : ∀ j : Fin (m + 1), a j = 0 := fun j ↦ by
        simpa [w] using congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x j) hw
      simp [ha]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let v : EuclideanSpace ℝ (Fin (m + 1)) := ‖w‖⁻¹ • w
      have hfw : f w = ‖w‖ ^ 2 * f v := by
        have hfun : (fun u : ℝ ↦
              _root_.Real.exp (-u) * (∑ j : Fin (m + 1), w j * u ^ (j : ℕ)) ^ 2) =
            fun u ↦ ‖w‖ ^ 2 *
              (_root_.Real.exp (-u) * (∑ j : Fin (m + 1), v j * u ^ (j : ℕ)) ^ 2) := by
          ext u; have hsum : ∑ j : Fin (m + 1), w j * u ^ (j : ℕ) =
              ‖w‖ * ∑ j : Fin (m + 1), v j * u ^ (j : ℕ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [v, PiLp.smul_apply, smul_eq_mul]; field_simp [hw_pos.ne']
          rw [hsum, mul_pow]; ring
        change (∫ u in Set.Ioi (0 : ℝ),
            _root_.Real.exp (-u) * (∑ j : Fin (m + 1), w j * u ^ (j : ℕ)) ^ 2) = _
        rw [hfun, integral_const_mul]
      rw [← show f w = ∫ u in Set.Ioi (0 : ℝ),
          _root_.Real.exp (-u) * (∑ j : Fin (m + 1), a j * u ^ (j : ℕ)) ^ 2 from rfl, hfw,
        ← show ‖w‖ ^ 2 = ∑ j : Fin (m + 1), (a j) ^ 2 by
          rw [EuclideanSpace.norm_sq_eq]; simp [w, _root_.Real.norm_eq_abs, sq_abs],
        mul_comm (f v₀)]
      exact mul_le_mul_of_nonneg_left (hv₀_min (by simp [v, norm_smul, hw_pos.ne'])) (sq_nonneg _)

end PaperLib.Real
