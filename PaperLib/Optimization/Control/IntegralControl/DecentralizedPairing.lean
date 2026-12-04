/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.IntegralControl.RelativeGainArray
public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Decentralized Permutation-Diagonal Compensators, Quartic Stability, and Discrete Local Decay

This module develops four reusable pillars for decentralized multivariable integral control,
quartic discrete-time Cayley–Möbius stability criteria, and discrete-time nonlinear local
exponential stability:

1. **Decentralized permutation-diagonal compensators (`PaperLib.Matrix`)**:
   `PaperLib.Matrix.decentralizedCompensator` (`σ⁻¹.permMatrix R * Matrix.diagonal c`), its
   entrywise, right-multiplication, `mulVec`, unit-permutation, determinant, and invertibility
   APIs.
2. **Exact `Fin 2` open-RHP gain-sign and RGA pairing characterization (`PaperLib.Matrix`)**:
   exact fixed-gain open-RHP and Hurwitz equivalences, positive-RGA sign-uniform stabilization and
   wrong-sign failure, sequential loop-closing gain-ratio criteria and negative-RGA tradeoffs, zero-
   diagonal impossibility, positive-gain existence equivalence, and open-LHP eigenvalue failure.
3. **Cayley–Möbius quartic unit-disk and `Fin 4` matrix Schur criteria (`PaperLib.Polynomial`,
   `PaperLib.Matrix`)**:
   `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff` and minimal form, Faddeev–Le Verrier /
   Newton trace expansion `PaperLib.Matrix.charpoly_fin_four_eq_traces`, and
   `PaperLib.Matrix.isSchurStable_fin_four_iff_cayley` /
   `PaperLib.Matrix.isSchurStable_fin_four_of_cayley`.
4. **Discrete-time nonlinear local exponential stability (`PaperLib.Dynamics`)**:
   Euclidean-space (`EuclideanSpace ℝ n`) invariant Lyapunov-ellipsoid and prescribed-ball local
   Schur decay for every rate `θ ∈ (ρ(M), 1)` with uniform constant `C ≥ 1`
   (`PaperLib.Dynamics.exists_invariant_nhds_localSchurDecay_of_hasFDerivAt`,
   `PaperLib.Dynamics.exists_ball_localSchurDecay_of_hasFDerivAt`,
   `PaperLib.Dynamics.exists_localSchurDecay_of_hasFDerivAt`, and existential rate form
   `PaperLib.Dynamics.exists_rate_localSchurDecay_of_hasFDerivAt`), together with private
   positive and sharpness witnesses.

## Main declarations

* `PaperLib.Matrix.decentralizedCompensator`, `PaperLib.Matrix.decentralizedCompensator_apply`,
  `PaperLib.Matrix.mul_decentralizedCompensator_apply`,
  `PaperLib.Matrix.decentralizedCompensator_mul_diagonal`,
  `PaperLib.Matrix.mulVec_decentralizedCompensator`,
  `PaperLib.Matrix.mulVec_decentralizedCompensator_apply`,
  `PaperLib.Matrix.decentralizedCompensator_one`, `PaperLib.Matrix.det_decentralizedCompensator`,
  `PaperLib.Matrix.isUnit_decentralizedCompensator_iff`.
* `PaperLib.Matrix.isHurwitzStable_neg_mul_decentralizedCompensator_fin_two_iff`,
  `PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff`,
  `PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_of_pos_rga`,
  `PaperLib.Matrix.isHurwitzStable_neg_mul_decentralizedCompensator_of_pos_rga`,
  `PaperLib.Matrix.not_forall_re_pos_spectrum_mul_decentralizedCompensator_of_pos_rga_other_signs`,
  `PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_fst`,
  `PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_snd`,
  `PaperLib.Matrix.sequential_signs_opposite_of_neg_rga`,
  `PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_iff_of_neg_rga`,
  `PaperLib.Matrix.not_forall_re_pos_spectrum_mul_decentralizedCompensator_of_diag_zero`,
  `PaperLib.Matrix.exists_pos_gains_neg_isHurwitzStable_fin_two_iff`,
  `PaperLib.Matrix.exists_openLHP_eigenvalue_fin_two_of_det_neg_or_diag_neg`,
  `PaperLib.Matrix.not_isHurwitzStable_neg_fin_two_of_det_neg_or_diag_neg`.
* `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff`,
  `PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_minimal`,
  `PaperLib.Matrix.charpoly_fin_four_eq_traces`, `PaperLib.Matrix.det_one_sub_fin_four`,
  `PaperLib.Matrix.det_one_add_fin_four`, `PaperLib.Matrix.isSchurStable_fin_four_iff_cayley`,
  `PaperLib.Matrix.isSchurStable_fin_four_iff_cayley_minimal`,
  `PaperLib.Matrix.isSchurStable_fin_four_of_cayley`.
* `PaperLib.Dynamics.exists_invariant_nhds_localSchurDecay_of_hasFDerivAt`,
  `PaperLib.Dynamics.exists_ball_localSchurDecay_of_hasFDerivAt`,
  `PaperLib.Dynamics.exists_localSchurDecay_of_hasFDerivAt`,
  `PaperLib.Dynamics.exists_rate_localSchurDecay_of_hasFDerivAt`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511810817`.
* C. R. Johnson and H. M. Shapiro, *Mathematical Aspects of the Relative Gain Array*, SIAM J.
  Algebraic Discrete Methods 7 (1986), 627–644, `doi:10.1137/0607069`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
* M. Marden, *Geometry of Polynomials*, Mathematical Surveys and Monographs, American Mathematical
  Society, 1949, `doi:10.1090/surv/003`.
* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, `doi:10.1137/1.9781611970777`.
-/

public section

open Filter _root_.Matrix _root_.Polynomial
open scoped Topology Matrix

/-! ### 1. Decentralized Permutation-Diagonal Compensators -/

namespace PaperLib.Matrix

section DecentralizedCompensator

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- A **decentralized permutation-diagonal compensator** pairing channel `j` with input `σ j` at
gain `c j`, defined as `σ⁻¹.permMatrix R * Matrix.diagonal c`. -/
def decentralizedCompensator [Semiring R] (σ : Equiv.Perm n) (c : n → R) : Matrix n n R :=
  σ⁻¹.permMatrix R * Matrix.diagonal c

/-- Entrywise formula for a decentralized compensator: entry `(i, j)` is `c j` if `i = σ j` and
`0` otherwise. -/
@[simp, grind =]
theorem decentralizedCompensator_apply [Semiring R] (σ : Equiv.Perm n) (c : n → R) (i j : n) :
    decentralizedCompensator σ c i j = if i = σ j then c j else 0 := by
  have hiff : σ.symm i = j ↔ i = σ j := Equiv.symm_apply_eq σ
  rw [decentralizedCompensator, Matrix.mul_diagonal, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def]
  simp only [Option.mem_def, Option.some.injEq]
  simp_rw [hiff]
  split_ifs <;> simp

/-- Entrywise formula for right-multiplication by a decentralized compensator:
`(G * decentralizedCompensator σ c) i j = G i (σ j) * c j`. -/
@[simp, grind =]
theorem mul_decentralizedCompensator_apply [Semiring R] (G : Matrix n n R)
    (σ : Equiv.Perm n) (c : n → R) (i j : n) :
    (G * decentralizedCompensator σ c) i j = G i (σ j) * c j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [decentralizedCompensator_apply]
  · intro k _ hk
    simp [decentralizedCompensator_apply, hk]
  · simp

/-- Right-multiplying a decentralized compensator by a diagonal matrix scales its channel gains. -/
theorem decentralizedCompensator_mul_diagonal [Semiring R] (σ : Equiv.Perm n) (c d : n → R) :
    decentralizedCompensator σ c * Matrix.diagonal d =
      decentralizedCompensator σ (fun i ↦ c i * d i) := by
  rw [decentralizedCompensator, decentralizedCompensator, Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]

/-- Action of a decentralized compensator on a vector `e : n → R`: `(C *ᵥ e) i = c (σ⁻¹ i) *
e (σ⁻¹ i)`. -/
theorem mulVec_decentralizedCompensator [Semiring R] (σ : Equiv.Perm n) (c e : n → R) (i : n) :
    (decentralizedCompensator σ c *ᵥ e) i = c (σ⁻¹ i) * e (σ⁻¹ i) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single (σ⁻¹ i) (fun j _ hji ↦ ?_) (by simp)).trans ?_
  · have hne : i ≠ σ j := fun h ↦ hji (by
      rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [hne]
  · simp

/-- Channel-indexed action of a decentralized compensator: `(C *ᵥ e) (σ j) = c j * e j`. -/
@[simp, grind =]
theorem mulVec_decentralizedCompensator_apply [Semiring R] (σ : Equiv.Perm n) (c e : n → R)
    (j : n) : (decentralizedCompensator σ c *ᵥ e) (σ j) = c j * e j := by
  rw [mulVec_decentralizedCompensator, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- With the identity pairing `1`, a decentralized compensator reduces to `Matrix.diagonal c`. -/
@[simp, grind =]
theorem decentralizedCompensator_one [Semiring R] (c : n → R) :
    decentralizedCompensator (1 : Equiv.Perm n) c = Matrix.diagonal c := by
  ext i j
  simp only [decentralizedCompensator_apply, Equiv.Perm.one_apply, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- Determinant of a decentralized compensator over a commutative ring:
`(decentralizedCompensator σ c).det = Equiv.Perm.sign σ * ∏ i, c i`. -/
theorem det_decentralizedCompensator [CommRing R] (σ : Equiv.Perm n) (c : n → R) :
    (decentralizedCompensator σ c).det = (Equiv.Perm.sign σ : R) * ∏ i, c i := by
  rw [decentralizedCompensator, Matrix.det_mul, Matrix.det_permutation,
    Equiv.Perm.sign_inv, Matrix.det_diagonal]

/-- A decentralized compensator over a commutative ring is a unit if and only if every channel gain
`c i` is a unit. -/
theorem isUnit_decentralizedCompensator_iff [CommRing R] (σ : Equiv.Perm n) (c : n → R) :
    IsUnit (decentralizedCompensator σ c) ↔ ∀ i, IsUnit (c i) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_decentralizedCompensator]
  have hs : IsUnit (Equiv.Perm.sign σ : R) := by
    change IsUnit ((Int.castRingHom R) ((Equiv.Perm.sign σ : ℤ)))
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)
  rw [IsUnit.mul_iff, and_iff_right hs, IsUnit.prod_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

end DecentralizedCompensator

/-! ### 2. Exact `Fin 2` Open-RHP Gain-Sign and RGA Pairing Characterization -/

section FinTwoSignCriterion

private lemma aeval_charpoly_neg_eq_local {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (z : ℂ) :
    Polynomial.aeval z (-M).charpoly =
      (-1 : ℂ) ^ Fintype.card n * Polynomial.aeval (-z) M.charpoly := by
  have hev (A : Matrix n n ℝ) (w : ℂ) :
      Polynomial.aeval w A.charpoly = (Matrix.scalar n w - A.map Complex.ofRealHom).det := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]; rfl
  rw [hev (-M) z, hev M (-z)]
  have hmat : Matrix.scalar n z - (-M).map Complex.ofRealHom =
      -(Matrix.scalar n (-z) - M.map Complex.ofRealHom) := by
    ext i j
    by_cases h : i = j
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, h, ↓reduceIte,
        Matrix.map_apply, Matrix.neg_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_neg]
      ring
    · simp [Matrix.scalar_apply, h]
  rw [hmat, Matrix.det_neg]

private lemma isHurwitzStable_neg_iff_forall_spectrum_pos_local {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n ℝ) :
    (-M).IsHurwitzStable ↔ ∀ lam ∈ spectrum ℂ (M.map Complex.ofRealHom), 0 < lam.re := by
  have hspec (lam : ℂ) :
      lam ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ Polynomial.aeval lam M.charpoly = 0 := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    have halg : algebraMap ℂ (Matrix n n ℂ) lam = Matrix.scalar n lam := by
      ext i j
      by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, h]
    rw [halg]; rfl
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [hspec]
  refine ⟨fun h lam hlam ↦ ?_, fun h w hw ↦ ?_⟩
  · simpa using h (-lam) (by rw [aeval_charpoly_neg_eq_local, neg_neg, hlam, mul_zero])
  · rw [aeval_charpoly_neg_eq_local] at hw
    simpa using h (-w) ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (by norm_num)))

private lemma rga_fin_two_perm_eq {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    (σ : Equiv.Perm (Fin 2)) :
    relativeGainArray G 0 (σ 0) =
      G 0 (σ 0) * G 1 (σ 1) / ((Equiv.Perm.sign σ : ℝ) * G.det) := by
  let Gperm : Matrix (Fin 2) (Fin 2) ℝ := G * (σ.permMatrix ℝ)⁻¹
  have hinv : (σ.permMatrix ℝ)⁻¹ = (σ⁻¹).permMatrix ℝ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hGperm_eq : Gperm = G * decentralizedCompensator σ (fun _ ↦ 1) := by
    dsimp [Gperm]; rw [hinv, decentralizedCompensator, Matrix.diagonal_one, Matrix.mul_one]
  have hGperm_apply (i j : Fin 2) : Gperm i j = G i (σ j) := by
    rw [hGperm_eq, mul_decentralizedCompensator_apply, mul_one]
  have hsgn_ne : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign σ).ne_zero
  have hGperm_det : Gperm.det = (Equiv.Perm.sign σ : ℝ) * G.det := by
    rw [hGperm_eq, Matrix.det_mul, det_decentralizedCompensator, Fin.prod_univ_two,
      mul_one, mul_one, mul_comm]
  have hGperm_ne : Gperm.det ≠ 0 := by rw [hGperm_det]; exact mul_ne_zero hsgn_ne hG
  rw [← relativeGainArray_mul_permMatrix_inv_diag G σ 0]
  change relativeGainArray Gperm 0 0 = _
  rw [relativeGainArray_fin_two_zero_zero Gperm hGperm_ne, hGperm_apply, hGperm_apply, hGperm_det]

private lemma rga_fin_two_perm_pos_iff {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    (σ : Equiv.Perm (Fin 2)) :
    0 < relativeGainArray G 0 (σ 0) ↔
      0 < G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det) := by
  rw [rga_fin_two_perm_eq hG σ, div_pos_iff, ← mul_pos_iff]

private lemma rga_fin_two_perm_neg_iff {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    (σ : Equiv.Perm (Fin 2)) :
    relativeGainArray G 0 (σ 0) < 0 ↔
      G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det) < 0 := by
  rw [rga_fin_two_perm_eq hG σ, div_neg_iff, ← mul_neg_iff]

/-- **Exact fixed-gain `Fin 2` Hurwitz criterion**: `-(G * decentralizedCompensator σ c)` is
Hurwitz stable if and only if `0 < c 0 * c 1 * sign σ * G.det` and
`0 < c 0 * G 0 (σ 0) + c 1 * G 1 (σ 1)`. -/
theorem isHurwitzStable_neg_mul_decentralizedCompensator_fin_two_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)) (c : Fin 2 → ℝ) :
    (-(G * decentralizedCompensator σ c)).IsHurwitzStable ↔
      0 < c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det ∧
        0 < c 0 * G 0 (σ 0) + c 1 * G 1 (σ 1) := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : (-(G * decentralizedCompensator σ c)).trace =
      -(c 0 * G 0 (σ 0) + c 1 * G 1 (σ 1)) := by
    rw [Matrix.trace_neg, Matrix.trace_fin_two, mul_decentralizedCompensator_apply,
      mul_decentralizedCompensator_apply]
    ring
  have hdet : (-(G * decentralizedCompensator σ c)).det =
      c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det := by
    rw [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul, Matrix.det_mul,
      det_decentralizedCompensator, Fin.prod_univ_two]
    ring
  rw [htr, hdet, neg_lt_zero, and_comm]

/-- **Exact fixed-gain `Fin 2` open-RHP spectrum criterion**: every complex eigenvalue of
`G * decentralizedCompensator σ c` lies in the open right half-plane if and only if
`0 < c 0 * c 1 * sign σ * G.det` and `0 < c 0 * G 0 (σ 0) + c 1 * G 1 (σ 1)`. -/
theorem forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)) (c : Fin 2 → ℝ) :
    (∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
        0 < lam.re) ↔
      0 < c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det ∧
        0 < c 0 * G 0 (σ 0) + c 1 * G 1 (σ 1) :=
  (isHurwitzStable_neg_iff_forall_spectrum_pos_local _).symm.trans
    (isHurwitzStable_neg_mul_decentralizedCompensator_fin_two_iff G σ c)

/-- **Positive-RGA sign-uniform stabilization (`Fin 2`)**: if `G.det ≠ 0` and
`0 < relativeGainArray G 0 (σ 0)`, then matching the signs `0 < c 0 * G 0 (σ 0)` and
`0 < c 1 * G 1 (σ 1)` places every complex eigenvalue of `G * decentralizedCompensator σ c` in the
open right half-plane for all nonzero magnitudes. -/
theorem forall_re_pos_spectrum_mul_decentralizedCompensator_of_pos_rga
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0) (σ : Equiv.Perm (Fin 2))
    (hrga : 0 < relativeGainArray G 0 (σ 0))
    {c : Fin 2 → ℝ} (hc0 : 0 < c 0 * G 0 (σ 0)) (hc1 : 0 < c 1 * G 1 (σ 1)) :
    ∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
      0 < lam.re := by
  have hprod := (rga_fin_two_perm_pos_iff hG σ).mp hrga
  have hmul : 0 < (G 0 (σ 0) * G 1 (σ 1)) ^ 2 *
      (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) := by
    have hid : (G 0 (σ 0) * G 1 (σ 1)) ^ 2 * (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) =
        (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) *
          (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) := by ring
    rw [hid]
    exact mul_pos (mul_pos hc0 hc1) hprod
  exact (forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff G σ c).mpr
    ⟨pos_of_mul_pos_right hmul (sq_nonneg _), add_pos hc0 hc1⟩

/-- Hurwitz stability form of
`PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_of_pos_rga`. -/
theorem isHurwitzStable_neg_mul_decentralizedCompensator_of_pos_rga
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0) (σ : Equiv.Perm (Fin 2))
    (hrga : 0 < relativeGainArray G 0 (σ 0))
    {c : Fin 2 → ℝ} (hc0 : 0 < c 0 * G 0 (σ 0)) (hc1 : 0 < c 1 * G 1 (σ 1)) :
    (-(G * decentralizedCompensator σ c)).IsHurwitzStable :=
  (isHurwitzStable_neg_iff_forall_spectrum_pos_local _).mpr
    (forall_re_pos_spectrum_mul_decentralizedCompensator_of_pos_rga hG σ hrga hc0 hc1)

/-- **Positive-RGA wrong-sign failure (`Fin 2`)**: if `G.det ≠ 0` and
`0 < relativeGainArray G 0 (σ 0)`, then no gain vector `c` outside the sign orthant
`0 < c 0 * G 0 (σ 0) ∧ 0 < c 1 * G 1 (σ 1)` can place all eigenvalues in the open RHP. -/
theorem not_forall_re_pos_spectrum_mul_decentralizedCompensator_of_pos_rga_other_signs
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0) (σ : Equiv.Perm (Fin 2))
    (hrga : 0 < relativeGainArray G 0 (σ 0))
    {c : Fin 2 → ℝ} (hnot : ¬ (0 < c 0 * G 0 (σ 0) ∧ 0 < c 1 * G 1 (σ 1))) :
    ¬ ∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
      0 < lam.re := by
  rw [forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff]
  rintro ⟨hdet, htr⟩
  have hprod := (rga_fin_two_perm_pos_iff hG σ).mp hrga
  have hmul : 0 < (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) *
      ((Equiv.Perm.sign σ : ℝ) * G.det) ^ 2 := by
    have hid : (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) *
        ((Equiv.Perm.sign σ : ℝ) * G.det) ^ 2 =
        (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) *
          (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) := by ring
    rw [hid]
    exact mul_pos hdet hprod
  have hab : 0 < (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) :=
    pos_of_mul_pos_left hmul (sq_nonneg _)
  apply hnot
  rcases lt_trichotomy (c 0 * G 0 (σ 0)) 0 with h0 | h0 | h0
  · have h1 : c 1 * G 1 (σ 1) < 0 := by nlinarith
    linarith
  · rw [h0, zero_mul] at hab; exact absurd hab (lt_irrefl 0)
  · exact ⟨h0, pos_of_mul_pos_right hab h0.le⟩

/-- **Sequential loop closing (channel `0` first)**: choosing `0 < c 0 * G 0 (σ 0)` and
`0 < c 1 * G 0 (σ 0) * (sign σ * G.det)` with `|c 1 * G 1 (σ 1)| < |c 0 * G 0 (σ 0)|` places
every complex eigenvalue of `G * decentralizedCompensator σ c` in the open RHP. -/
theorem forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_fst
    {G : Matrix (Fin 2) (Fin 2) ℝ} (σ : Equiv.Perm (Fin 2)) {c : Fin 2 → ℝ}
    (hc0 : 0 < c 0 * G 0 (σ 0))
    (hc1 : 0 < c 1 * G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det))
    (hratio : |c 1 * G 1 (σ 1)| < |c 0 * G 0 (σ 0)|) :
    ∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
      0 < lam.re := by
  refine (forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff G σ c).mpr ⟨?_, ?_⟩
  · have hmul : 0 < G 0 (σ 0) ^ 2 * (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) := by
      have hid : G 0 (σ 0) ^ 2 * (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) =
          (c 0 * G 0 (σ 0)) * (c 1 * G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det)) := by ring
      rw [hid]; exact mul_pos hc0 hc1
    exact pos_of_mul_pos_right hmul (sq_nonneg _)
  · have hneg : -(c 1 * G 1 (σ 1)) ≤ |c 1 * G 1 (σ 1)| := neg_le_abs _
    rw [abs_of_pos hc0] at hratio
    linarith

/-- **Sequential loop closing (channel `1` first)**: symmetric counterpart of
`PaperLib.Matrix.forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_fst` closing
channel `1` first with `|c 0 * G 0 (σ 0)| < |c 1 * G 1 (σ 1)|`. -/
theorem forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_snd
    {G : Matrix (Fin 2) (Fin 2) ℝ} (σ : Equiv.Perm (Fin 2)) {c : Fin 2 → ℝ}
    (hc1 : 0 < c 1 * G 1 (σ 1))
    (hc0 : 0 < c 0 * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det))
    (hratio : |c 0 * G 0 (σ 0)| < |c 1 * G 1 (σ 1)|) :
    ∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
      0 < lam.re := by
  refine (forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff G σ c).mpr ⟨?_, ?_⟩
  · have hmul : 0 < G 1 (σ 1) ^ 2 * (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) := by
      have hid : G 1 (σ 1) ^ 2 * (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) =
          (c 1 * G 1 (σ 1)) * (c 0 * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) := by ring
      rw [hid]; exact mul_pos hc1 hc0
    exact pos_of_mul_pos_right hmul (sq_nonneg _)
  · have hneg : -(c 0 * G 0 (σ 0)) ≤ |c 0 * G 0 (σ 0)| := neg_le_abs _
    rw [abs_of_pos hc1] at hratio
    linarith

/-- **Negative-RGA sequential sign opposition**: when `G.det ≠ 0` and
`relativeGainArray G 0 (σ 0) < 0`, the two sequential sign choices produce opposite gain-product
signs on channels `0` and `1`. -/
theorem sequential_signs_opposite_of_neg_rga
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0) (σ : Equiv.Perm (Fin 2))
    (hrga : relativeGainArray G 0 (σ 0) < 0) (c : Fin 2 → ℝ) :
    (0 < c 1 * G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det) ↔ c 1 * G 1 (σ 1) < 0) ∧
      (0 < c 0 * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det) ↔ c 0 * G 0 (σ 0) < 0) := by
  have hprod := (rga_fin_two_perm_neg_iff hG σ).mp hrga
  have h00_ne : G 0 (σ 0) ≠ 0 := fun h ↦ by simp [h] at hprod
  have h11_ne : G 1 (σ 1) ≠ 0 := fun h ↦ by simp [h] at hprod
  have hsgn_ne : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by exact_mod_cast (Equiv.Perm.sign σ).ne_zero
  have hd_ne : (Equiv.Perm.sign σ : ℝ) * G.det ≠ 0 := mul_ne_zero hsgn_ne hG
  constructor
  · have hid : (c 1 * G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det)) *
        (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) =
        (c 1 * G 1 (σ 1)) * (G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det)) ^ 2 := by ring
    have hpos : 0 < (G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero h00_ne hd_ne)
    constructor
    · intro hc1
      exact neg_of_mul_neg_left (hid ▸ mul_neg_of_pos_of_neg hc1 hprod) hpos.le
    · intro hneg
      have hlt : (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) *
          (c 1 * G 0 (σ 0) * ((Equiv.Perm.sign σ : ℝ) * G.det)) < 0 := by nlinarith
      exact pos_of_mul_neg_right hlt hprod.le
  · have hid : (c 0 * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) *
        (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) =
        (c 0 * G 0 (σ 0)) * (G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) ^ 2 := by ring
    have hpos : 0 < (G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero h11_ne hd_ne)
    constructor
    · intro hc0
      exact neg_of_mul_neg_left (hid ▸ mul_neg_of_pos_of_neg hc0 hprod) hpos.le
    · intro hneg
      have hlt : (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) *
          (c 0 * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) < 0 := by nlinarith
      exact pos_of_mul_neg_right hlt hprod.le

/-- **Negative-RGA gain-ratio tradeoff equivalence (`Fin 2`)**: when `G.det ≠ 0` and
`relativeGainArray G 0 (σ 0) < 0`, every eigenvalue of `G * decentralizedCompensator σ c` lies in
the open RHP if and only if the paired channel gains have opposite signs (`0 < c 0 * G 0 (σ 0)`,
`c 1 * G 1 (σ 1) < 0`, or vice versa) and satisfy the strict magnitude-ratio bound. -/
theorem forall_re_pos_spectrum_mul_decentralizedCompensator_iff_of_neg_rga
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0) (σ : Equiv.Perm (Fin 2))
    (hrga : relativeGainArray G 0 (σ 0) < 0) (c : Fin 2 → ℝ) :
    (∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
        0 < lam.re) ↔
      (0 < c 0 * G 0 (σ 0) ∧ c 1 * G 1 (σ 1) < 0 ∧
        |c 1 * G 1 (σ 1)| < |c 0 * G 0 (σ 0)|) ∨
      (0 < c 1 * G 1 (σ 1) ∧ c 0 * G 0 (σ 0) < 0 ∧
        |c 0 * G 0 (σ 0)| < |c 1 * G 1 (σ 1)|) := by
  have hprod := (rga_fin_two_perm_neg_iff hG σ).mp hrga
  have hseq := sequential_signs_opposite_of_neg_rga hG σ hrga c
  constructor
  · intro hspec
    obtain ⟨hdet, htr⟩ :=
      (forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff G σ c).mp hspec
    have hmul : (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) *
        ((Equiv.Perm.sign σ : ℝ) * G.det) ^ 2 < 0 := by
      have hid : (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) *
          ((Equiv.Perm.sign σ : ℝ) * G.det) ^ 2 =
          (c 0 * c 1 * (Equiv.Perm.sign σ : ℝ) * G.det) *
            (G 0 (σ 0) * G 1 (σ 1) * ((Equiv.Perm.sign σ : ℝ) * G.det)) := by ring
      rw [hid]; exact mul_neg_of_pos_of_neg hdet hprod
    have hab : (c 0 * G 0 (σ 0)) * (c 1 * G 1 (σ 1)) < 0 :=
      neg_of_mul_neg_left hmul (sq_nonneg _)
    rcases lt_trichotomy (c 0 * G 0 (σ 0)) 0 with h0 | h0 | h0
    · have h1 : 0 < c 1 * G 1 (σ 1) := pos_of_mul_neg_right hab h0.le
      refine Or.inr ⟨h1, h0, ?_⟩
      rw [abs_of_neg h0, abs_of_pos h1]; linarith
    · rw [h0, zero_mul] at hab; exact absurd hab (lt_irrefl 0)
    · have h1 : c 1 * G 1 (σ 1) < 0 := neg_of_mul_neg_right hab h0.le
      refine Or.inl ⟨h0, h1, ?_⟩
      rw [abs_of_neg h1, abs_of_pos h0]; linarith
  · rintro (⟨h0, h1, hrat⟩ | ⟨h1, h0, hrat⟩)
    · exact forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_fst σ h0
        (hseq.1.mpr h1) hrat
    · exact forall_re_pos_spectrum_mul_decentralizedCompensator_of_sequential_snd σ h1
        (hseq.2.mpr h0) hrat

/-- **Zero-diagonal impossibility (`Fin 2`)**: if both paired entries `G 0 (σ 0)` and `G 1 (σ 1)`
vanish, then no choice of gains `c` places all eigenvalues of `G * decentralizedCompensator σ c` in
the open RHP. -/
theorem not_forall_re_pos_spectrum_mul_decentralizedCompensator_of_diag_zero
    (G : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2))
    (h0 : G 0 (σ 0) = 0) (h1 : G 1 (σ 1) = 0) (c : Fin 2 → ℝ) :
    ¬ ∀ lam ∈ spectrum ℂ ((G * decentralizedCompensator σ c).map Complex.ofRealHom),
      0 < lam.re := by
  rw [forall_re_pos_spectrum_mul_decentralizedCompensator_fin_two_iff, h0, h1]
  simp

private lemma neg_fin_two_isHurwitzStable_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin 2 → ℝ) :
    (-(M * Matrix.diagonal m)).IsHurwitzStable ↔
      0 < m 0 * M 0 0 + m 1 * M 1 1 ∧ 0 < M.det * (m 0 * m 1) := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : (-(M * Matrix.diagonal m)).trace = -(m 0 * M 0 0 + m 1 * M 1 1) := by
    rw [Matrix.trace_neg, Matrix.trace_fin_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    ring
  have hdet : (-(M * Matrix.diagonal m)).det = M.det * (m 0 * m 1) := by
    rw [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul, Matrix.det_mul,
      Matrix.det_diagonal, Fin.prod_univ_two]
  rw [htr, hdet, neg_lt_zero]

/-- **Exact `Fin 2` open-RHP gain-sign criterion**: for `G : Matrix (Fin 2) (Fin 2) ℝ`, pairing
`σ : Equiv.Perm (Fin 2)`, and sign vector `s : Fin 2 → ℝ`, letting
`M := G * decentralizedCompensator σ s`, there exist positive gains `m : Fin 2 → ℝ` making
`-(G * decentralizedCompensator σ (fun i ↦ s i * m i))` Hurwitz stable if and only if
`0 < M.det` and at least one diagonal entry of `M` is strictly positive (`0 < M 0 0 ∨ 0 < M 1 1`).
-/
theorem exists_pos_gains_neg_isHurwitzStable_fin_two_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ) :
    (∃ m : Fin 2 → ℝ, (∀ i, 0 < m i) ∧
        (-(G * decentralizedCompensator σ (fun i ↦ s i * m i))).IsHurwitzStable) ↔
      0 < (G * decentralizedCompensator σ s).det ∧
        (0 < (G * decentralizedCompensator σ s) 0 0 ∨
          0 < (G * decentralizedCompensator σ s) 1 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := G * decentralizedCompensator σ s
  have hfac (m : Fin 2 → ℝ) :
      G * decentralizedCompensator σ (fun i ↦ s i * m i) = M * Matrix.diagonal m := by
    rw [← decentralizedCompensator_mul_diagonal, Matrix.mul_assoc]
  simp_rw [hfac, neg_fin_two_isHurwitzStable_iff]
  constructor
  · rintro ⟨m, hm, htr, hdet⟩
    have hm01 : 0 < m 0 * m 1 := mul_pos (hm 0) (hm 1)
    have hMdet : 0 < M.det := pos_of_mul_pos_left hdet hm01.le
    refine ⟨hMdet, ?_⟩
    by_contra! hnonpos
    have hle : m 0 * M 0 0 + m 1 * M 1 1 ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hm 0).le hnonpos.1)
        (mul_nonpos_of_nonneg_of_nonpos (hm 1).le hnonpos.2)
    exact htr.not_ge hle
  · rintro ⟨hMdet, hdiag⟩
    have mk_gains (a b : ℝ) (ha : 0 < a) : ∃ m : Fin 2 → ℝ, (∀ i, 0 < m i) ∧
        0 < m 0 * a + m 1 * b ∧ 0 < M.det * (m 0 * m 1) := by
      let m : Fin 2 → ℝ := fun i ↦ if i = 0 then |b| + 1 else a
      have hm0_eq : m 0 = |b| + 1 := rfl
      have hm1_eq : m 1 = a := by simp [m]
      have hm0 : 0 < m 0 := by rw [hm0_eq]; positivity
      have hm1 : 0 < m 1 := by rw [hm1_eq]; exact ha
      have htr : m 0 * a + m 1 * b = a * (|b| + b + 1) := by rw [hm0_eq, hm1_eq]; ring
      refine ⟨m, fun i ↦ by fin_cases i <;> assumption, ?_, mul_pos hMdet (mul_pos hm0 hm1)⟩
      rw [htr]; exact mul_pos ha (by linarith [neg_le_abs b])
    rcases hdiag with h0 | h1
    · exact mk_gains (M 0 0) (M 1 1) h0
    · obtain ⟨m, hm, htr, hdet⟩ := mk_gains (M 1 1) (M 0 0) h1
      exact ⟨fun i ↦ m (1 - i), fun i ↦ hm _, by simpa [add_comm] using htr,
        by simpa [mul_comm (m 1)] using hdet⟩

private lemma aeval_charpoly_fin_two_eq (H : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    aeval z H.charpoly = z ^ 2 - (H.trace : ℂ) * z + (H.det : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
  rfl

/-- **Strict open-LHP eigenvalue failure (`Fin 2`)**: if `M := G * decentralizedCompensator σ s`
satisfies `M.det < 0` or `M 0 0 < 0 ∧ M 1 1 < 0`, then for every choice of positive gains
`m : Fin 2 → ℝ`, the loop gain matrix `H := G * decentralizedCompensator σ (fun i ↦ s i * m i)`
admits a complex eigenvalue `z` with `z.re < 0`. -/
theorem exists_openLHP_eigenvalue_fin_two_of_det_neg_or_diag_neg
    (G : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ)
    (hfail : (G * decentralizedCompensator σ s).det < 0 ∨
      ((G * decentralizedCompensator σ s) 0 0 < 0 ∧
        (G * decentralizedCompensator σ s) 1 1 < 0))
    {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) :
    ∃ z : ℂ, Polynomial.aeval z
        (G * decentralizedCompensator σ (fun i ↦ s i * m i)).charpoly = 0 ∧ z.re < 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := G * decentralizedCompensator σ s
  let H : Matrix (Fin 2) (Fin 2) ℝ := G * decentralizedCompensator σ (fun i ↦ s i * m i)
  have hHM : H = M * Matrix.diagonal m := by
    dsimp [H, M]; rw [← decentralizedCompensator_mul_diagonal, Matrix.mul_assoc]
  have hHdet : H.det = M.det * (m 0 * m 1) := by
    rw [hHM, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
  have hHtr : H.trace = m 0 * M 0 0 + m 1 * M 1 1 := by
    rw [hHM, Matrix.trace_fin_two, Matrix.mul_diagonal, Matrix.mul_diagonal]; ring
  have real_root (hnn : 0 ≤ H.trace ^ 2 - 4 * H.det)
      (hlt : H.trace < Real.sqrt (H.trace ^ 2 - 4 * H.det)) :
      ∃ z : ℂ, Polynomial.aeval z H.charpoly = 0 ∧ z.re < 0 := by
    set d : ℝ := Real.sqrt (H.trace ^ 2 - 4 * H.det)
    have hd : d ^ 2 = H.trace ^ 2 - 4 * H.det := Real.sq_sqrt hnn
    set r : ℝ := (H.trace - d) / 2
    refine ⟨(r : ℂ), ?_, by simpa [r] using div_neg_of_neg_of_pos (sub_neg.mpr hlt) two_pos⟩
    rw [aeval_charpoly_fin_two_eq]
    exact_mod_cast (by dsimp [r]; linear_combination (1 / 4 : ℝ) * hd :
      r ^ 2 - H.trace * r + H.det = 0)
  rcases hfail with hdet | ⟨h0, h1⟩
  · have hneg : H.det < 0 := hHdet ▸ mul_neg_of_neg_of_pos hdet (mul_pos (hm 0) (hm 1))
    have hnn : 0 ≤ H.trace ^ 2 - 4 * H.det := by nlinarith [sq_nonneg H.trace]
    have hd_gt : |H.trace| < Real.sqrt (H.trace ^ 2 - 4 * H.det) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    exact real_root hnn ((le_abs_self H.trace).trans_lt hd_gt)
  · have htr_neg : H.trace < 0 := by
      rw [hHtr]; exact add_neg (mul_neg_of_pos_of_neg (hm 0) h0) (mul_neg_of_pos_of_neg (hm 1) h1)
    by_cases hdisc : H.trace ^ 2 - 4 * H.det < 0
    · set y : ℝ := Real.sqrt (4 * H.det - H.trace ^ 2) / 2
      have hy : y ^ 2 = H.det - H.trace ^ 2 / 4 := by
        dsimp [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      let z : ℂ := ⟨H.trace / 2, y⟩
      refine ⟨z, ?_, by simp only [z]; linarith⟩
      rw [aeval_charpoly_fin_two_eq]
      apply Complex.ext
      · simp only [z, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]; linarith [hy]
      · simp only [z, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]; ring
    · exact real_root (not_lt.mp hdisc) (htr_neg.trans_le (Real.sqrt_nonneg _))

/-- Consequence for the closed-loop integrator matrix `-(G * C)` in `Fin 2`: when `M.det < 0` or
`M 0 0 < 0 ∧ M 1 1 < 0`, no positive gain vector `m` can make `-(G * C)` Hurwitz stable. -/
theorem not_isHurwitzStable_neg_fin_two_of_det_neg_or_diag_neg
    (G : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ)
    (hfail : (G * decentralizedCompensator σ s).det < 0 ∨
      ((G * decentralizedCompensator σ s) 0 0 < 0 ∧
        (G * decentralizedCompensator σ s) 1 1 < 0))
    {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) :
    ¬ (-(G * decentralizedCompensator σ (fun i ↦ s i * m i))).IsHurwitzStable := by
  intro hstab
  obtain ⟨hdet, hdiag⟩ :=
    (exists_pos_gains_neg_isHurwitzStable_fin_two_iff G σ s).mp ⟨m, hm, hstab⟩
  rcases hfail with hneg | ⟨h0, h1⟩
  · linarith
  · rcases hdiag with h0' | h1' <;> linarith

end FinTwoSignCriterion

end PaperLib.Matrix

/-! ### 3. Cayley–Möbius Quartic Unit-Disk and `Fin 4` Schur Criteria -/

namespace PaperLib.Polynomial

section CayleyQuartic

private lemma monic_quartic (a₁ a₂ a₃ a₄ : ℝ) :
    (X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄).Monic := by
  have hp : X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄ =
      X ^ 4 + (C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄) := by ring
  have hdeg : (C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄ : ℝ[X]).natDegree <
      (X ^ 4 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]; compute_degree!
  rw [hp]
  exact (monic_X_pow 4).add_of_left (degree_lt_degree hdeg)

private lemma aeval_ofReal_eq_zero_iff (p : ℝ[X]) (r : ℝ) :
    aeval (r : ℂ) p = 0 ↔ p.eval r = 0 := by
  have hcast : aeval (r : ℂ) p = algebraMap ℝ ℂ (p.eval r) := by
    change aeval (algebraMap ℝ ℂ r) p = _
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  rw [hcast, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

private lemma monic_eval_one_pos_of_hasRootsInUnitDisk {p : ℝ[X]} (hmon : p.Monic)
    (hp : p.HasRootsInUnitDisk) : 0 < p.eval 1 := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hneg
  · exact hp.eval_one_ne_zero h0
  · have htend : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop := by
      rcases eq_or_ne p.natDegree 0 with hd0 | hdne
      · have hp1 : p = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
          simpa [Polynomial.leadingCoeff, hd0] using congrArg C hmon.leadingCoeff
        rw [hp1, eval_one] at hneg; linarith
      · exact p.tendsto_atTop_of_leadingCoeff_nonneg (by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero]; exact_mod_cast Nat.pos_of_ne_zero hdne)
          (by rw [hmon.leadingCoeff]; exact zero_le_one)
    obtain ⟨b, hb1, hbp⟩ : ∃ b : ℝ, 1 ≤ b ∧ 0 ≤ p.eval b := by
      obtain ⟨b, hbp, hb1⟩ := ((tendsto_atTop.mp htend 0).and (eventually_ge_atTop (1 : ℝ))).exists
      exact ⟨b, hb1, hbp⟩
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hb1 p.continuousOn ⟨hneg.le, hbp⟩
    have hlt : ‖(r : ℂ)‖ < 1 :=
      (hasRootsInUnitDisk_iff.mp hp) (r : ℂ) ((aeval_ofReal_eq_zero_iff p r).mpr hr0)
    have hrabs : |r| < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hlt
    linarith [(abs_lt.mp hrabs).2, hr_mem.1]

/-- **Cayley–Möbius quartic unit-disk criterion**: a real monic quartic
`X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₃ * X + C c₄` has all complex roots strictly inside the
open unit disk if and only if its Cayley-transformed coefficients `(a₀, a₁, a₂, a₃, a₄)` satisfy
all seven quartic Routh–Hurwitz positivity conditions. -/
theorem hasRootsInUnitDisk_quartic_iff (c₁ c₂ c₃ c₄ : ℝ) :
    (X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₃ * X + C c₄).HasRootsInUnitDisk ↔
      let a₀ := 1 + c₁ + c₂ + c₃ + c₄
      let a₁ := 4 + 2 * c₁ - 2 * c₃ - 4 * c₄
      let a₂ := 6 - 2 * c₂ + 6 * c₄
      let a₃ := 4 - 2 * c₁ + 2 * c₃ - 4 * c₄
      let a₄ := 1 - c₁ + c₂ - c₃ + c₄
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
        0 < a₁ * a₂ - a₀ * a₃ ∧ 0 < a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
  let p : ℝ[X] := X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₃ * X + C c₄
  set a₀ : ℝ := 1 + c₁ + c₂ + c₃ + c₄
  set a₁ : ℝ := 4 + 2 * c₁ - 2 * c₃ - 4 * c₄
  set a₂ : ℝ := 6 - 2 * c₂ + 6 * c₄
  set a₃ : ℝ := 4 - 2 * c₁ + 2 * c₃ - 4 * c₄
  set a₄ : ℝ := 1 - c₁ + c₂ - c₃ + c₄
  have haeval (z : ℂ) :
      aeval z p = z ^ 4 + (c₁ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z + (c₄ : ℂ) := by
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  have hq_aeval (w : ℂ) : aeval w (X ^ 4 + C (a₁ / a₀) * X ^ 3 + C (a₂ / a₀) * X ^ 2 +
        C (a₃ / a₀) * X + C (a₄ / a₀)) = w ^ 4 + ((a₁ / a₀ : ℝ) : ℂ) * w ^ 3 +
      ((a₂ / a₀ : ℝ) : ℂ) * w ^ 2 + ((a₃ / a₀ : ℝ) : ℂ) * w + ((a₄ / a₀ : ℝ) : ℂ) := by
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl
  have htrans (w : ℂ) (hw : w ≠ 1) : (w - 1) ^ 4 * aeval ((w + 1) / (w - 1)) p =
        (a₀ : ℂ) * w ^ 4 + (a₁ : ℂ) * w ^ 3 + (a₂ : ℂ) * w ^ 2 + (a₃ : ℂ) * w + (a₄ : ℂ) := by
    have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    rw [haeval]; dsimp [a₀, a₁, a₂, a₃, a₄]; push_cast; field_simp [hsub]; ring
  have hcond_iff : (0 < a₀ ∧ 0 < a₁ / a₀ ∧ 0 < a₂ / a₀ ∧ 0 < a₃ / a₀ ∧ 0 < a₄ / a₀ ∧
        a₃ / a₀ < (a₁ / a₀) * (a₂ / a₀) ∧
        (a₃ / a₀) ^ 2 + (a₁ / a₀) ^ 2 * (a₄ / a₀) < (a₁ / a₀) * (a₂ / a₀) * (a₃ / a₀)) ↔
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
        0 < a₁ * a₂ - a₀ * a₃ ∧ 0 < a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
    refine and_congr_right fun ha₀ ↦ ?_
    have hd1 : (a₁ / a₀) * (a₂ / a₀) - a₃ / a₀ = (a₁ * a₂ - a₀ * a₃) / a₀ ^ 2 := by
      field_simp [ha₀.ne']
    have hd2 : (a₁ / a₀) * (a₂ / a₀) * (a₃ / a₀) -
        ((a₃ / a₀) ^ 2 + (a₁ / a₀) ^ 2 * (a₄ / a₀)) =
        (a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄) / a₀ ^ 3 := by field_simp [ha₀.ne']; ring
    rw [← sub_pos (a := (a₁ / a₀) * (a₂ / a₀)),
      ← sub_pos (a := (a₁ / a₀) * (a₂ / a₀) * (a₃ / a₀)),
      hd1, hd2, div_pos_iff_of_pos_right ha₀, div_pos_iff_of_pos_right ha₀,
      div_pos_iff_of_pos_right ha₀, div_pos_iff_of_pos_right ha₀,
      div_pos_iff_of_pos_right (pow_pos ha₀ 2), div_pos_iff_of_pos_right (pow_pos ha₀ 3)]
  dsimp only
  rw [← hcond_iff]
  constructor
  · intro hdisk
    have ha₀_pos : 0 < a₀ := by
      have hpos := monic_eval_one_pos_of_hasRootsInUnitDisk (monic_quartic c₁ c₂ c₃ c₄) hdisk
      have hev1 : p.eval 1 = a₀ := by
        simp only [p, a₀, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one]
      rwa [hev1] at hpos
    refine ⟨ha₀_pos, ?_⟩
    rw [← forall_re_neg_of_aeval_quartic_iff (a₁ / a₀) (a₂ / a₀) (a₃ / a₀) (a₄ / a₀)]
    intro w hw
    have ha₀C : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀_pos.ne'
    have hq0 :
        (a₀ : ℂ) * w ^ 4 + (a₁ : ℂ) * w ^ 3 + (a₂ : ℂ) * w ^ 2 + (a₃ : ℂ) * w + (a₄ : ℂ) = 0 := by
      rw [hq_aeval] at hw
      have hmul := congrArg ((a₀ : ℂ) * ·) hw
      simp only [mul_zero, Complex.ofReal_div] at hmul
      field_simp [ha₀C] at hmul; linear_combination hmul
    have hw_ne : w ≠ 1 := by
      intro h1; rw [h1] at hq0
      have hsum : (a₀ : ℂ) * 1 ^ 4 + (a₁ : ℂ) * 1 ^ 3 + (a₂ : ℂ) * 1 ^ 2 +
          (a₃ : ℂ) * 1 + (a₄ : ℂ) = (16 : ℂ) := by dsimp [a₀, a₁, a₂, a₃, a₄]; push_cast; ring
      rw [hsum] at hq0; exact (by norm_num : (16 : ℂ) ≠ 0) hq0
    have hz0 : aeval ((w + 1) / (w - 1)) p = 0 := by
      have hmul := htrans w hw_ne; rw [hq0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 (sub_ne_zero.mpr hw_ne))
    exact (norm_cayley_lt_one_iff hw_ne).mp ((hasRootsInUnitDisk_iff.mp hdisk) _ hz0)
  · rintro ⟨ha₀, hrh⟩
    rw [hasRootsInUnitDisk_iff]
    intro z hz
    change aeval z p = 0 at hz
    have hz_ne : z ≠ 1 := by
      intro h1; rw [h1, haeval] at hz
      have ha₀_eq : (1 : ℂ) ^ 4 + (c₁ : ℂ) * 1 ^ 3 + (c₂ : ℂ) * 1 ^ 2 + (c₃ : ℂ) * 1 + (c₄ : ℂ) =
          (a₀ : ℂ) := by dsimp [a₀]; push_cast; ring
      rw [ha₀_eq] at hz; exact (Complex.ofReal_ne_zero.mpr ha₀.ne') hz
    set w : ℂ := (z + 1) / (z - 1)
    have hw_ne : w ≠ 1 := cayley_ne_one hz_ne
    have hpoly :
        (a₀ : ℂ) * w ^ 4 + (a₁ : ℂ) * w ^ 3 + (a₂ : ℂ) * w ^ 2 + (a₃ : ℂ) * w + (a₄ : ℂ) = 0 := by
      have htr := htrans w hw_ne; rw [cayley_involutive hz_ne, hz, mul_zero] at htr; exact htr.symm
    have hmonic : aeval w (X ^ 4 + C (a₁ / a₀) * X ^ 3 + C (a₂ / a₀) * X ^ 2 +
        C (a₃ / a₀) * X + C (a₄ / a₀)) = 0 := by
      rw [hq_aeval]
      have ha₀C : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
      apply mul_left_cancel₀ ha₀C; rw [mul_zero]; push_cast; field_simp [ha₀C]
      linear_combination hpoly
    exact (re_cayley_neg_iff hz_ne).mp
      ((forall_re_neg_of_aeval_quartic_iff (a₁ / a₀) (a₂ / a₀) (a₃ / a₀) (a₄ / a₀)).mpr
        hrh w hmonic)

/-- **Minimal Cayley–Möbius quartic unit-disk criterion**: `0 < a₂` and `0 < a₁ * a₂ - a₀ * a₃`
follow automatically from `0 < a₀`, `0 < a₁`, `0 < a₃`, `0 < a₄`, and
`0 < a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄`. -/
theorem hasRootsInUnitDisk_quartic_iff_minimal (c₁ c₂ c₃ c₄ : ℝ) :
    (X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₃ * X + C c₄).HasRootsInUnitDisk ↔
      let a₀ := 1 + c₁ + c₂ + c₃ + c₄
      let a₁ := 4 + 2 * c₁ - 2 * c₃ - 4 * c₄
      let a₂ := 6 - 2 * c₂ + 6 * c₄
      let a₃ := 4 - 2 * c₁ + 2 * c₃ - 4 * c₄
      let a₄ := 1 - c₁ + c₂ - c₃ + c₄
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₃ ∧ 0 < a₄ ∧ 0 < a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
  rw [hasRootsInUnitDisk_quartic_iff]
  dsimp only
  refine ⟨fun ⟨h₀, h₁, _, h₃, h₄, _, hΔ⟩ ↦ ⟨h₀, h₁, h₃, h₄, hΔ⟩,
    fun ⟨h₀, h₁, h₃, h₄, hΔ⟩ ↦ ?_⟩
  have ha₁₂_sub : 0 < (4 + 2 * c₁ - 2 * c₃ - 4 * c₄) * (6 - 2 * c₂ + 6 * c₄) -
      (1 + c₁ + c₂ + c₃ + c₄) * (4 - 2 * c₁ + 2 * c₃ - 4 * c₄) := by
    have hid : (4 - 2 * c₁ + 2 * c₃ - 4 * c₄) *
        ((4 + 2 * c₁ - 2 * c₃ - 4 * c₄) * (6 - 2 * c₂ + 6 * c₄) -
          (1 + c₁ + c₂ + c₃ + c₄) * (4 - 2 * c₁ + 2 * c₃ - 4 * c₄)) =
        ((4 + 2 * c₁ - 2 * c₃ - 4 * c₄) * (6 - 2 * c₂ + 6 * c₄) *
            (4 - 2 * c₁ + 2 * c₃ - 4 * c₄) -
          (1 + c₁ + c₂ + c₃ + c₄) * (4 - 2 * c₁ + 2 * c₃ - 4 * c₄) ^ 2 -
          (4 + 2 * c₁ - 2 * c₃ - 4 * c₄) ^ 2 * (1 - c₁ + c₂ - c₃ + c₄)) +
        (4 + 2 * c₁ - 2 * c₃ - 4 * c₄) ^ 2 * (1 - c₁ + c₂ - c₃ + c₄) := by ring
    exact pos_of_mul_pos_right (by rw [hid]; positivity) h₃.le
  have ha₂ : 0 < 6 - 2 * c₂ + 6 * c₄ := by nlinarith
  exact ⟨h₀, h₁, ha₂, h₃, h₄, ha₁₂_sub, hΔ⟩

end CayleyQuartic

end PaperLib.Polynomial

namespace PaperLib.Matrix

section FinFourCayleySchur

/-- **Explicit Faddeev–Le Verrier / Newton trace expansion for `4 × 4` real matrices**:
`M.charpoly = X ^ 4 + C c₁ * X ^ 3 + C c₂ * X ^ 2 + C c₃ * X + C c₄`, where
`c₁ = -M.trace`, `c₂ = (M.trace ^ 2 - (M ^ 2).trace) / 2`,
`c₃ = -(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6`, and
`c₄ = M.det`. -/
theorem charpoly_fin_four_eq_traces (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.charpoly =
      X ^ 4 + C (-M.trace) * X ^ 3 +
        C ((M.trace ^ 2 - (M ^ 2).trace) / 2) * X ^ 2 +
        C (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) * X +
        C M.det := by
  have hdeg : M.charpoly.natDegree = 4 := by rw [M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hlc : M.charpoly.coeff 4 = 1 := by
    simpa only [Monic.def, leadingCoeff, hdeg] using M.charpoly_monic
  have hrev (k : ℕ) (hk : k ≤ 4) : M.charpoly.coeff (4 - k) = M.charpolyRev.coeff k := by
    rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Fintype.card_fin,
      Polynomial.revAt_le hk]
  have hr0 : M.charpolyRev.coeff 0 = 1 := M.coeff_charpolyRev_zero
  have hr1 : M.charpolyRev.coeff 1 = -M.trace := by
    have hn := M.mul_coeff_charpolyRev_eq_neg_sum 1
    rw [Finset.sum_range_one, Nat.sub_self, hr0] at hn
    simpa only [Nat.cast_one, one_mul, zero_add, pow_one] using hn
  have hr2 : M.charpolyRev.coeff 2 = (M.trace ^ 2 - (M ^ 2).trace) / 2 := by
    have hn := M.mul_coeff_charpolyRev_eq_neg_sum 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hn
    simp only [Nat.cast_ofNat, zero_add, Nat.reduceAdd, pow_one, hr0, one_mul, hr1] at hn; linarith
  have hr3 : M.charpolyRev.coeff 3 =
      -(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6 := by
    have hn := M.mul_coeff_charpolyRev_eq_neg_sum 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hn
    simp only [Nat.cast_ofNat, zero_add, Nat.reduceAdd, pow_one, hr0, one_mul, hr1, hr2] at hn
    linarith
  have hc0 : M.charpoly.coeff 0 = M.det := by
    have hd := M.det_eq_sign_charpoly_coeff; rw [Fintype.card_fin] at hd; linarith
  have hc1 := (hrev 3 (by decide)).trans hr3
  have hc2 := (hrev 2 (by decide)).trans hr2
  have hc3 := (hrev 1 (by decide)).trans hr1
  conv_lhs => rw [M.charpoly.as_sum_range_C_mul_X_pow, hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hlc, hc3, hc2, hc1, hc0]
  simp only [C_1, one_mul, pow_zero, mul_one, pow_one]; ring

/-- Determinant `(1 - M).det` of a `4 × 4` real matrix expressed via its characteristic polynomial
coefficients `1 + c₁ + c₂ + c₃ + c₄`. -/
theorem det_one_sub_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (1 - M).det =
      1 + (-M.trace) + (M.trace ^ 2 - (M ^ 2).trace) / 2 +
        (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) + M.det := by
  have hev : M.charpoly.eval 1 = (1 - M).det := by
    rw [Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin 4) (1 : ℝ) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hsc]
  rw [← hev, charpoly_fin_four_eq_traces]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one]

/-- Determinant `(1 + M).det` of a `4 × 4` real matrix expressed via its characteristic polynomial
coefficients `1 - c₁ + c₂ - c₃ + c₄`. -/
theorem det_one_add_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (1 + M).det =
      1 - (-M.trace) + (M.trace ^ 2 - (M ^ 2).trace) / 2 -
        (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) + M.det := by
  have hev : M.charpoly.eval (-1) = (1 + M).det := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin 4) (-1 : ℝ) - M = -(1 + M) := by
      ext i j; by_cases h : i = j
      · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, h, ↓reduceIte,
          Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply_eq]; ring
      · simp [h]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]; norm_num
  rw [← hev, charpoly_fin_four_eq_traces]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- **Cayley–Möbius `Fin 4` matrix Schur stability criterion (full form)**: a `4 × 4` real matrix
`M` is Schur stable if and only if its Faddeev–Le Verrier trace coefficients `c₁, c₂, c₃, c₄` and
determinants `a₀ = (1 - M).det`, `a₄ = (1 + M).det` satisfy all seven quartic Cayley–Routh–Hurwitz
positivity inequalities. -/
theorem isSchurStable_fin_four_iff_cayley (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsSchurStable ↔
      let c₁ := -M.trace
      let c₂ := (M.trace ^ 2 - (M ^ 2).trace) / 2
      let c₃ := -(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6
      let c₄ := M.det
      let a₀ := (1 - M).det
      let a₁ := 4 + 2 * c₁ - 2 * c₃ - 4 * c₄
      let a₂ := 6 - 2 * c₂ + 6 * c₄
      let a₃ := 4 - 2 * c₁ + 2 * c₃ - 4 * c₄
      let a₄ := (1 + M).det
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
        0 < a₁ * a₂ - a₀ * a₃ ∧ 0 < a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, charpoly_fin_four_eq_traces,
    PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff]
  dsimp only
  rw [← det_one_sub_fin_four M, ← det_one_add_fin_four M]

/-- **Minimal Cayley–Möbius `Fin 4` matrix Schur stability criterion**: sufficient and necessary
five-inequality criterion in terms of `(1 - M).det`, `(1 + M).det`, and the Faddeev–Le Verrier
trace invariants of `M`. -/
theorem isSchurStable_fin_four_iff_cayley_minimal (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsSchurStable ↔
      let c₁ := -M.trace
      let c₂ := (M.trace ^ 2 - (M ^ 2).trace) / 2
      let c₃ := -(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6
      let c₄ := M.det
      let a₀ := (1 - M).det
      let a₁ := 4 + 2 * c₁ - 2 * c₃ - 4 * c₄
      let a₂ := 6 - 2 * c₂ + 6 * c₄
      let a₃ := 4 - 2 * c₁ + 2 * c₃ - 4 * c₄
      let a₄ := (1 + M).det
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₃ ∧ 0 < a₄ ∧ 0 < a₁ * a₂ * a₃ - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, charpoly_fin_four_eq_traces,
    PaperLib.Polynomial.hasRootsInUnitDisk_quartic_iff_minimal]
  dsimp only
  rw [← det_one_sub_fin_four M, ← det_one_add_fin_four M]

/-- **Cayley–Möbius `Fin 4` Schur stability sufficient criterion**: a `4 × 4` real matrix `M` is
Schur stable whenever its Cayley–Möbius quartic invariants satisfy the five minimal Routh–Hurwitz
positivity inequalities. -/
theorem isSchurStable_fin_four_of_cayley (M : Matrix (Fin 4) (Fin 4) ℝ)
    (ha₀ : 0 < (1 - M).det)
    (ha₁ : 0 < 4 + 2 * (-M.trace) -
      2 * (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) - 4 * M.det)
    (ha₃ : 0 < 4 - 2 * (-M.trace) +
      2 * (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) - 4 * M.det)
    (ha₄ : 0 < (1 + M).det)
    (hΔ : 0 < (4 + 2 * (-M.trace) -
        2 * (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) - 4 * M.det) *
      (6 - 2 * ((M.trace ^ 2 - (M ^ 2).trace) / 2) + 6 * M.det) *
      (4 - 2 * (-M.trace) +
        2 * (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) - 4 * M.det) -
      (1 - M).det *
        (4 - 2 * (-M.trace) +
          2 * (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) -
          4 * M.det) ^ 2 -
      (4 + 2 * (-M.trace) -
        2 * (-(M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) / 6) - 4 * M.det) ^
        2 * (1 + M).det) :
    M.IsSchurStable :=
  (isSchurStable_fin_four_iff_cayley_minimal M).mpr ⟨ha₀, ha₁, ha₃, ha₄, hΔ⟩

end FinFourCayleySchur

end PaperLib.Matrix

/-! ### 4. Discrete-Time Nonlinear Local Exponential Stability -/

namespace PaperLib.Dynamics

section DiscreteLocalSchurDecay

private lemma quad_add_le_of_posDef {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (u w : n → ℝ) {s : ℝ} (hs : 0 < s) :
    (u + w) ⬝ᵥ (P *ᵥ (u + w)) ≤
      (1 + s ^ 2) * (u ⬝ᵥ (P *ᵥ u)) + (1 + s⁻¹ ^ 2) * (w ⬝ᵥ (P *ᵥ w)) := by
  have hsymm : Pᵀ = P := (isHermitian_iff_isSymm.mp hP.isHermitian).eq
  have hcross (a b : n → ℝ) : b ⬝ᵥ (P *ᵥ a) = a ⬝ᵥ (P *ᵥ b) := by
    rw [dotProduct_mulVec, ← transpose_transpose P, vecMul_transpose, transpose_transpose, hsymm,
      dotProduct_comm]
  have hnonneg : 0 ≤ (s • u - s⁻¹ • w) ⬝ᵥ (P *ᵥ (s • u - s⁻¹ • w)) := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (s • u - s⁻¹ • w)
  have hexp_sub : (s • u - s⁻¹ • w) ⬝ᵥ (P *ᵥ (s • u - s⁻¹ • w)) =
      s ^ 2 * (u ⬝ᵥ (P *ᵥ u)) - 2 * (u ⬝ᵥ (P *ᵥ w)) + s⁻¹ ^ 2 * (w ⬝ᵥ (P *ᵥ w)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross u w]
    have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    linear_combination -(2 * (u ⬝ᵥ (P *ᵥ w))) * hsi
  have hexp_add : (u + w) ⬝ᵥ (P *ᵥ (u + w)) =
      u ⬝ᵥ (P *ᵥ u) + 2 * (u ⬝ᵥ (P *ᵥ w)) + w ⬝ᵥ (P *ᵥ w) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross u w]
    ring
  rw [hexp_sub] at hnonneg
  rw [hexp_add]
  linarith

private lemma isSchurStable_inv_smul_of_spectralRadius_lt {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsSchurStable) {θ₀ : ℝ}
    (hρ : (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal < θ₀) :
    (θ₀⁻¹ • M).IsSchurStable := by
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_lt ENNReal.toReal_nonneg hρ
  have hsr_lt : spectralRadius ℂ (M.map Complex.ofRealHom) < 1 :=
    Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hM
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  have hspec : (θ₀ : ℂ) * μ ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff] at hμ ⊢
    intro hu; apply hμ
    have hu_inv : IsUnit (θ₀⁻¹ : ℂ) :=
      isUnit_iff_ne_zero.mpr (by exact_mod_cast inv_ne_zero hθ₀_pos.ne')
    have heq : algebraMap ℂ (Matrix n n ℂ) μ - (θ₀⁻¹ • M).map Complex.ofRealHom =
        hu_inv.unit • (algebraMap ℂ (Matrix n n ℂ) ((θ₀ : ℂ) * μ) - M.map Complex.ofRealHom) := by
      rw [Units.smul_def, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_sub, smul_smul, hu_inv.unit_spec,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hθ₀_pos.ne')]
      congr 1; ext i j; simp [Complex.ofRealHom_eq_coe]
    rw [heq]; exact IsUnit.smul hu_inv.unit hu
  have hsr_ofReal : spectralRadius ℂ (M.map Complex.ofRealHom) < ENNReal.ofReal θ₀ := by
    rw [← ENNReal.ofReal_toReal hsr_lt.ne_top]; exact (ENNReal.ofReal_lt_ofReal_iff hθ₀_pos).mpr hρ
  by_contra! hle
  have hnorm : θ₀ ≤ ‖(θ₀ : ℂ) * μ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ₀_pos.le]
    exact le_mul_of_one_le_right hθ₀_pos.le hle
  have hθ₀_le : ENNReal.ofReal θ₀ ≤ ↑‖(θ₀ : ℂ) * μ‖₊ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hθ₀_pos.le]
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hnorm)
  exact hspec (spectrum.mem_resolventSet_of_spectralRadius_lt (hsr_ofReal.trans_le hθ₀_le))

private lemma toEuclideanCLM_ofLp_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp = A *ᵥ x.ofLp := by
  have hx := Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) A x.ofLp
  rw [WithLp.toLp_ofLp] at hx
  rw [hx, WithLp.ofLp_toLp]

/-- **Discrete-time nonlinear local exponential stability (invariant Lyapunov neighborhood)**:
if `T : EuclideanSpace ℝ n → EuclideanSpace ℝ n` fixes `zStar` and has Fréchet derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) M` at `zStar` with `M.IsSchurStable`, then for every outer radius
`r > 0` and every prescribed contraction rate `θ ∈ (ρ(M), 1)`, there exist an open
forward-invariant neighborhood `U ⊆ Metric.ball zStar r` of `zStar` and a constant `C ≥ 1` such
that every orbit starting in `U` stays in `U`, satisfies `‖T^[k] z₀ - zStar‖ ≤ C * θ ^ k *
‖z₀ - zStar‖`, and converges to `zStar`. -/
theorem exists_invariant_nhds_localSchurDecay_of_hasFDerivAt
    {n : Type*} [Fintype n] [DecidableEq n]
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {zStar : EuclideanSpace ℝ n}
    {M : Matrix n n ℝ} {r : ℝ} (hr : 0 < r) (hfix : T zStar = zStar)
    (hderiv : HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) M) zStar)
    (hM : M.IsSchurStable)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal 1) :
    ∃ U : Set (EuclideanSpace ℝ n), IsOpen U ∧ zStar ∈ U ∧ U ⊆ Metric.ball zStar r ∧
      ∃ C ≥ (1 : ℝ),
        ∀ z₀ ∈ U,
          (∀ k, T^[k] z₀ ∈ U) ∧
          (∀ k, ‖T^[k] z₀ - zStar‖ ≤ C * θ ^ k * ‖z₀ - zStar‖) ∧
          Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds zStar) := by
  have hθ_pos : 0 < θ := lt_of_le_of_lt ENNReal.toReal_nonneg hθ.1
  rcases isEmpty_or_nonempty n with hne | hne
  · refine ⟨Metric.ball zStar r, Metric.isOpen_ball, Metric.mem_ball_self hr, Set.Subset.rfl,
      1, le_rfl, fun z₀ _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro k; rw [Subsingleton.elim (T^[k] z₀) zStar]; exact Metric.mem_ball_self hr
    · intro k; rw [Subsingleton.elim (T^[k] z₀) zStar, sub_self, norm_zero]; positivity
    · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim zStar (T^[k] z₀)
  · have : Nonempty n := hne
    obtain ⟨i₀⟩ := hne
    let θ₀ : ℝ := ((spectralRadius ℂ (M.map Complex.ofRealHom)).toReal + θ) / 2
    have hρ_lt : (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal < θ₀ := by
      dsimp [θ₀]; linarith [hθ.1]
    have hθ₀_lt : θ₀ < θ := by dsimp [θ₀]; linarith [hθ.1]
    have hθ₀_pos : 0 < θ₀ := lt_of_le_of_lt ENNReal.toReal_nonneg hρ_lt
    let Ms : Matrix n n ℝ := θ₀⁻¹ • M
    have hMs : Ms.IsSchurStable := isSchurStable_inv_smul_of_spectralRadius_lt hM hρ_lt
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hMs
    have hnorm_sq : ∀ x : EuclideanSpace ℝ n, ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := fun x ↦ by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x
    obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
    let V : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)
    have hV_low : ∀ x, α * ‖x‖ ^ 2 ≤ V x := fun x ↦ by
      simpa [V, hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () x).1
    have hV_up : ∀ x, V x ≤ β * ‖x‖ ^ 2 := fun x ↦ by
      simpa [V, hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () x).2
    have hα_le_β : α ≤ β := by
      let e : EuclideanSpace ℝ n := PiLp.single 2 i₀ (1 : ℝ)
      have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      simpa [he_norm] using (hV_low e).trans (hV_up e)
    have hV_lin : ∀ x, V (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) ≤ θ₀ ^ 2 * V x := fun x ↦ by
      have hM_eq : M = θ₀ • Ms := by dsimp [Ms]; rw [smul_inv_smul₀ hθ₀_pos.ne']
      have hdiff := Matrix.dotProduct_steinLinearMap_mulVec Ms P x.ofLp
      rw [hPQ] at hdiff
      have hQ_nn : 0 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := hQ.posSemidef.dotProduct_mulVec_nonneg x.ofLp
      have hquad : V (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) =
          θ₀ ^ 2 * ((Ms *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ (Ms *ᵥ x.ofLp))) := by
        dsimp only [V]
        rw [toEuclideanCLM_ofLp_apply, hM_eq, Matrix.smul_mulVec, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hquad]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ₀)
    let gap : ℝ := θ ^ 2 - θ₀ ^ 2
    have hgap_pos : 0 < gap := by dsimp [gap]; nlinarith
    let s : ℝ := Real.sqrt (gap / (2 * θ₀ ^ 2))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = gap / (2 * θ₀ ^ 2) := Real.sq_sqrt (by positivity)
    have hs_inv_sq : s⁻¹ ^ 2 = 2 * θ₀ ^ 2 / gap := by
      rw [inv_pow, hs_sq]; field_simp [hgap_pos.ne', hθ₀_pos.ne']
    let K₀ : ℝ := (1 + 2 * θ₀ ^ 2 / gap) * β
    have hK₀_pos : 0 < K₀ := by positivity
    let ε : ℝ := min 1 ((α * (gap / 2)) / (K₀ + 1))
    have hε_pos : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨r₁, hr₁, hrem⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp hderiv.isLittleO hε_pos)
    let r₂ : ℝ := min r r₁
    have hr₂_pos : 0 < r₂ := lt_min hr hr₁
    let η : ℝ := α * r₂ ^ 2
    have hη_pos : 0 < η := by positivity
    let U : Set (EuclideanSpace ℝ n) := {z | V (z - zStar) < η}
    have hV_cont : Continuous V := by
      have hV_eq : V = fun x : EuclideanSpace ℝ n ↦
          inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) P x) := by
        ext x
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanCLM_ofLp_apply,
          dotProduct_comm]
      rw [hV_eq]; exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous
    have hU_open : IsOpen U :=
      isOpen_Iio.preimage (hV_cont.comp (continuous_id.sub continuous_const))
    have hzStar_U : zStar ∈ U := by
      simp only [U, Set.mem_ofPred_eq, sub_self, show V 0 = 0 by simp [V]]; exact hη_pos
    have hball_of_U : ∀ z ∈ U, ‖z - zStar‖ < r₂ := fun z hz ↦ by
      have hsq : ‖z - zStar‖ ^ 2 < r₂ ^ 2 :=
        lt_of_mul_lt_mul_left ((hV_low (z - zStar)).trans_lt hz) hα_pos.le
      by_contra! hge; exact hsq.not_ge (pow_le_pow_left₀ hr₂_pos.le hge 2)
    have hU_sub : U ⊆ Metric.ball zStar r := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm]; exact (hball_of_U z hz).trans_le (min_le_left r r₁)
    have hstep : ∀ z ∈ U, T z ∈ U ∧ V (T z - zStar) ≤ θ ^ 2 * V (z - zStar) := fun z hz ↦ by
      have hz_r₁ : dist z zStar < r₁ := by
        rw [dist_eq_norm]; exact (hball_of_U z hz).trans_le (min_le_right r r₁)
      set x : EuclideanSpace ℝ n := z - zStar
      set u : EuclideanSpace ℝ n := Matrix.toEuclideanCLM (𝕜 := ℝ) M x
      set w : EuclideanSpace ℝ n := T z - zStar - u
      have hw_norm : ‖w‖ ≤ ε * ‖x‖ := by have hw' := hrem hz_r₁; rw [hfix] at hw'; exact hw'
      have hVw : V w ≤ β * (ε ^ 2 * ‖x‖ ^ 2) := (hV_up w).trans
        (mul_le_mul_of_nonneg_left
          (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) hβ_pos.le)
      have hterm2 : (1 + s⁻¹ ^ 2) * V w ≤ (gap / 2) * V x := by
        rw [hs_inv_sq]
        have hε_sq : ε ^ 2 ≤ (α * (gap / 2)) / (K₀ + 1) := by
          have hε_le : ε ^ 2 ≤ ε := by
            nlinarith [hε_pos.le, min_le_left (1 : ℝ) ((α * (gap / 2)) / (K₀ + 1))]
          exact hε_le.trans (min_le_right _ _)
        have hK_le : K₀ * ε ^ 2 ≤ α * (gap / 2) := by
          calc K₀ * ε ^ 2 ≤ K₀ * ((α * (gap / 2)) / (K₀ + 1)) :=
                mul_le_mul_of_nonneg_left hε_sq hK₀_pos.le
            _ = (K₀ / (K₀ + 1)) * (α * (gap / 2)) := by field_simp [hK₀_pos.ne']
            _ ≤ 1 * (α * (gap / 2)) := mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
            _ = α * (gap / 2) := one_mul _
        calc (1 + 2 * θ₀ ^ 2 / gap) * V w
            ≤ (1 + 2 * θ₀ ^ 2 / gap) * (β * (ε ^ 2 * ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hVw (by positivity)
          _ = (K₀ * ε ^ 2) * ‖x‖ ^ 2 := by dsimp [K₀]; ring
          _ ≤ (α * (gap / 2)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
          _ = (gap / 2) * (α * ‖x‖ ^ 2) := by ring
          _ ≤ (gap / 2) * V x := mul_le_mul_of_nonneg_left (hV_low x) (by positivity)
      have hterm1 : (1 + s ^ 2) * V u ≤ (θ₀ ^ 2 + gap / 2) * V x := by
        rw [hs_sq]
        have hmul_eq : (1 + gap / (2 * θ₀ ^ 2)) * θ₀ ^ 2 = θ₀ ^ 2 + gap / 2 := by
          field_simp [hθ₀_pos.ne']
        calc (1 + gap / (2 * θ₀ ^ 2)) * V u ≤ (1 + gap / (2 * θ₀ ^ 2)) * (θ₀ ^ 2 * V x) :=
              mul_le_mul_of_nonneg_left (hV_lin x) (by positivity)
          _ = (θ₀ ^ 2 + gap / 2) * V x := by rw [← mul_assoc, hmul_eq]
      have hV_comb : V (T z - zStar) ≤ θ ^ 2 * V x := by
        have hadd := quad_add_le_of_posDef hP u.ofLp w.ofLp hs_pos
        have hV_eq : V (T z - zStar) = (u.ofLp + w.ofLp) ⬝ᵥ (P *ᵥ (u.ofLp + w.ofLp)) := by
          simp [V, show T z - zStar = u + w by dsimp [w]; abel]
        rw [hV_eq]; exact hadd.trans (by dsimp only [V, gap] at hterm1 hterm2 ⊢; linarith)
      have hTz_U : T z ∈ U := by
        change V (T z - zStar) < η
        have hθ_sq : θ ^ 2 < 1 := by nlinarith [hθ.2]
        have hqV : θ ^ 2 * V x < 1 * η :=
          (mul_le_mul_of_nonneg_left (hz : V x < η).le (sq_nonneg θ)).trans_lt
            (mul_lt_mul_of_pos_right hθ_sq hη_pos)
        linarith
      exact ⟨hTz_U, hV_comb⟩
    let C : ℝ := Real.sqrt (β / α)
    have hC_ge : 1 ≤ C := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hα_pos).mpr hα_le_β)
    refine ⟨U, hU_open, hzStar_U, hU_sub, C, hC_ge, fun z₀ hz₀ ↦ ?_⟩
    have horbit : ∀ k : ℕ,
        T^[k] z₀ ∈ U ∧ V (T^[k] z₀ - zStar) ≤ (θ ^ 2) ^ k * V (z₀ - zStar) := by
      intro k
      induction k with
      | zero => simpa using hz₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hkU, hkV⟩ := hstep (T^[k] z₀) ih.1
        refine ⟨hkU, hkV.trans ?_⟩
        rw [pow_succ' (θ ^ 2) k]
        exact (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg θ)).trans_eq (mul_assoc _ _ _).symm
    have hdecay : ∀ k : ℕ, ‖T^[k] z₀ - zStar‖ ≤ C * θ ^ k * ‖z₀ - zStar‖ := fun k ↦ by
      have hsq : ‖T^[k] z₀ - zStar‖ ^ 2 ≤ (C * θ ^ k * ‖z₀ - zStar‖) ^ 2 := by
        have h1 : α * ‖T^[k] z₀ - zStar‖ ^ 2 ≤ (θ ^ 2) ^ k * (β * ‖z₀ - zStar‖ ^ 2) :=
          (hV_low _).trans ((horbit k).2.trans
            (mul_le_mul_of_nonneg_left (hV_up _) (pow_nonneg (sq_nonneg θ) k)))
        have h2 : ‖T^[k] z₀ - zStar‖ ^ 2 ≤ (β / α) * (θ ^ 2) ^ k * ‖z₀ - zStar‖ ^ 2 := by
          have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
          have hl : α⁻¹ * (α * ‖T^[k] z₀ - zStar‖ ^ 2) = ‖T^[k] z₀ - zStar‖ ^ 2 := by
            field_simp [hα_pos.ne']
          have hr' : α⁻¹ * ((θ ^ 2) ^ k * (β * ‖z₀ - zStar‖ ^ 2)) =
              (β / α) * (θ ^ 2) ^ k * ‖z₀ - zStar‖ ^ 2 := by field_simp [hα_pos.ne']
          rwa [hl, hr'] at hdiv
        have hC_sq : C ^ 2 = β / α := Real.sq_sqrt (by positivity)
        have hθ_sq : (θ ^ k) ^ 2 = (θ ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
        rwa [mul_pow, mul_pow, hC_sq, hθ_sq]
      exact le_of_sq_le_sq hsq (by positivity)
    have htend : Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds zStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hdecay ?_
      have hθ_pow : Filter.Tendsto (fun k : ℕ ↦ θ ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ.2
      simpa [mul_zero, zero_mul] using (hθ_pow.const_mul C).mul_const ‖z₀ - zStar‖
    exact ⟨fun k ↦ (horbit k).1, hdecay, htend⟩

/-- **Discrete-time nonlinear local exponential stability (prescribed outer ball and rate)**:
if `T : EuclideanSpace ℝ n → EuclideanSpace ℝ n` fixes `zStar` and has Fréchet derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) M` at `zStar` with `M.IsSchurStable`, then for every outer radius
`r > 0` and every `θ ∈ (ρ(M), 1)`, there exist `δ ∈ (0, r)` and `C ≥ 1` such that every orbit
starting in `Metric.ball zStar δ` remains inside `Metric.ball zStar r`, decays at rate `θ`, and
converges to `zStar`. -/
theorem exists_ball_localSchurDecay_of_hasFDerivAt
    {n : Type*} [Fintype n] [DecidableEq n]
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {zStar : EuclideanSpace ℝ n}
    {M : Matrix n n ℝ} {r : ℝ} (hr : 0 < r) (hfix : T zStar = zStar)
    (hderiv : HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) M) zStar)
    (hM : M.IsSchurStable)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ C ≥ (1 : ℝ),
      ∀ z₀ ∈ Metric.ball zStar δ,
        (∀ k, T^[k] z₀ ∈ Metric.ball zStar r) ∧
        (∀ k, ‖T^[k] z₀ - zStar‖ ≤ C * θ ^ k * ‖z₀ - zStar‖) ∧
        Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds zStar) := by
  obtain ⟨U, hU_open, hz_U, hU_sub, C, hC, hdec⟩ :=
    exists_invariant_nhds_localSchurDecay_of_hasFDerivAt hr hfix hderiv hM hθ
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open zStar hz_U
  let δ : ℝ := min δ₀ (r / 2)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) r :=
    ⟨lt_min hδ₀_pos (half_pos hr), (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  refine ⟨δ, hδ_mem, C, hC, fun z₀ hz₀ ↦ ?_⟩
  have hz₀_U : z₀ ∈ U := hball_sub (Metric.ball_subset_ball (min_le_left _ _) hz₀)
  obtain ⟨hU_orb, hbound, htend⟩ := hdec z₀ hz₀_U
  exact ⟨fun k ↦ hU_sub (hU_orb k), hbound, htend⟩

/-- **Discrete-time nonlinear local exponential stability (prescribed rate)**: radius-free form of
`PaperLib.Dynamics.exists_ball_localSchurDecay_of_hasFDerivAt` for every prescribed
`θ ∈ (ρ(M), 1)`. -/
theorem exists_localSchurDecay_of_hasFDerivAt
    {n : Type*} [Fintype n] [DecidableEq n]
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {zStar : EuclideanSpace ℝ n}
    {M : Matrix n n ℝ} (hfix : T zStar = zStar)
    (hderiv : HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) M) zStar)
    (hM : M.IsSchurStable)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal 1) :
    ∃ δ > 0, ∃ C ≥ (1 : ℝ),
      ∀ z₀ ∈ Metric.ball zStar δ,
        (∀ k, ‖T^[k] z₀ - zStar‖ ≤ C * θ ^ k * ‖z₀ - zStar‖) ∧
        Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds zStar) := by
  obtain ⟨δ, hδ, C, hC, hdec⟩ :=
    exists_ball_localSchurDecay_of_hasFDerivAt one_pos hfix hderiv hM hθ
  exact ⟨δ, hδ.1, C, hC, fun z₀ hz₀ ↦ ⟨(hdec z₀ hz₀).2.1, (hdec z₀ hz₀).2.2⟩⟩

/-- **Discrete-time nonlinear local exponential stability (existential rate)**: yields `δ > 0`,
`C ≥ 1`, and `θ ∈ (0, 1)` from `M.IsSchurStable`. -/
theorem exists_rate_localSchurDecay_of_hasFDerivAt
    {n : Type*} [Fintype n] [DecidableEq n]
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {zStar : EuclideanSpace ℝ n}
    {M : Matrix n n ℝ} (hfix : T zStar = zStar)
    (hderiv : HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) M) zStar)
    (hM : M.IsSchurStable) :
    ∃ δ > 0, ∃ C ≥ (1 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z₀ ∈ Metric.ball zStar δ,
        (∀ k, ‖T^[k] z₀ - zStar‖ ≤ C * θ ^ k * ‖z₀ - zStar‖) ∧
        Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds zStar) := by
  rcases isEmpty_or_nonempty n with hne | hne
  · refine ⟨1, one_pos, 1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun z₀ _ ↦ ⟨?_, ?_⟩⟩
    · intro k; rw [Subsingleton.elim (T^[k] z₀) zStar, sub_self, norm_zero]; positivity
    · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim zStar (T^[k] z₀)
  · have hsr : spectralRadius ℂ (M.map Complex.ofRealHom) < 1 :=
      Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hM
    have hρ : (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal < 1 :=
      ENNReal.toReal_lt_of_lt_ofReal (by simpa [ENNReal.ofReal_one] using hsr)
    let θ : ℝ := ((spectralRadius ℂ (M.map Complex.ofRealHom)).toReal + 1) / 2
    have hθ_mem : θ ∈ Set.Ioo (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal 1 :=
      ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
    have hθ_pos : 0 < θ := lt_of_le_of_lt ENNReal.toReal_nonneg hθ_mem.1
    obtain ⟨δ, hδ, C, hC, hdec⟩ := exists_localSchurDecay_of_hasFDerivAt hfix hderiv hM hθ_mem
    exact ⟨δ, hδ, C, hC, θ, ⟨hθ_pos, hθ_mem.2⟩, hdec⟩

end DiscreteLocalSchurDecay

end PaperLib.Dynamics

/-! ### 5. Positive and Sharpness Witnesses -/

namespace PaperLib.Matrix

/-- **Decentralized pairing witnesses (`Fin 2`)**: concrete `2 × 2` plants demonstrating both
diagonal-pairing and swapped-pairing stabilization (even when a paired diagonal entry is negative),
together with unavoidable open-LHP instability when `M.det < 0` or both diagonal entries of `M`
are negative. -/
private theorem exists_fin_two_decentralizedPairing_witnesses :
    let G₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => -2 | 0, 1 => -1 | 1, 0 => 1 / 5 | 1, 1 => 1 / 5
    let G₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2
    let σsw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let s₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let s₂ : Fin 2 → ℝ := fun _ ↦ -1
    let s₃ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let s₄ : Fin 2 → ℝ := fun _ ↦ 1
    (∃ m : Fin 2 → ℝ, (∀ i, 0 < m i) ∧
      (-(G₁ * decentralizedCompensator 1 (fun i ↦ s₁ i * m i))).IsHurwitzStable) ∧
    ((G₁ * decentralizedCompensator σsw s₂) 1 1 < 0 ∧
      ∃ m : Fin 2 → ℝ, (∀ i, 0 < m i) ∧
        (-(G₁ * decentralizedCompensator σsw (fun i ↦ s₂ i * m i))).IsHurwitzStable) ∧
    (∀ m : Fin 2 → ℝ, (∀ i, 0 < m i) →
      ∃ z : ℂ, aeval z (G₁ * decentralizedCompensator σsw
        (fun i ↦ s₃ i * m i)).charpoly = 0 ∧ z.re < 0) ∧
    (∀ m : Fin 2 → ℝ, (∀ i, 0 < m i) →
      ∃ z : ℂ, aeval z (G₂ * decentralizedCompensator 1
        (fun i ↦ s₄ i * m i)).charpoly = 0 ∧ z.re < 0) := by
  dsimp only
  let G₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => -2 | 0, 1 => -1 | 1, 0 => 1 / 5 | 1, 1 => 1 / 5
  let G₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2
  let σsw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let s₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let s₂ : Fin 2 → ℝ := fun _ ↦ -1
  let s₃ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let s₄ : Fin 2 → ℝ := fun _ ↦ 1
  have hs10 : s₁ 0 = -1 := rfl
  have hs11 : s₁ 1 = 1 := by simp [s₁]
  have hs30 : s₃ 0 = 1 := rfl
  have hs31 : s₃ 1 = -1 := by simp [s₃]
  have hM1_det : (G₁ * decentralizedCompensator 1 s₁).det = 1 / 5 := by
    rw [Matrix.det_mul, det_decentralizedCompensator, Matrix.det_fin_two]
    simp only [G₁, hs10, hs11, Equiv.Perm.sign_one, Fin.prod_univ_two, Matrix.of_apply]; norm_num
  have hM1_00 : (G₁ * decentralizedCompensator 1 s₁) 0 0 = 2 := by
    simp only [G₁, hs10, mul_decentralizedCompensator_apply, Equiv.Perm.one_apply, Matrix.of_apply]
    norm_num
  have hM2_det : (G₁ * decentralizedCompensator σsw s₂).det = 1 / 5 := by
    rw [Matrix.det_mul, det_decentralizedCompensator, Matrix.det_fin_two]
    simp only [G₁, s₂, σsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
      Fin.prod_univ_two, Matrix.of_apply]; norm_num
  have hM2_00 : (G₁ * decentralizedCompensator σsw s₂) 0 0 = 1 := by
    simp only [G₁, s₂, σsw, mul_decentralizedCompensator_apply, Equiv.swap_apply_left,
      Matrix.of_apply]; norm_num
  have hM2_11 : (G₁ * decentralizedCompensator σsw s₂) 1 1 = -1 / 5 := by
    simp only [G₁, s₂, σsw, mul_decentralizedCompensator_apply, Equiv.swap_apply_right,
      Matrix.of_apply]; norm_num
  have hM3_det : (G₁ * decentralizedCompensator σsw s₃).det = -1 / 5 := by
    rw [Matrix.det_mul, det_decentralizedCompensator, Matrix.det_fin_two]
    simp only [G₁, hs30, hs31, σsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
      Fin.prod_univ_two, Matrix.of_apply]; norm_num
  have hG2_00 : (G₂ * decentralizedCompensator 1 s₄) 0 0 = -2 := by
    simp only [G₂, s₄, mul_decentralizedCompensator_apply, Equiv.Perm.one_apply, Matrix.of_apply]
    norm_num
  have hG2_11 : (G₂ * decentralizedCompensator 1 s₄) 1 1 = -2 := by
    simp only [G₂, s₄, mul_decentralizedCompensator_apply, Equiv.Perm.one_apply, Matrix.of_apply]
    norm_num
  refine ⟨(exists_pos_gains_neg_isHurwitzStable_fin_two_iff G₁ 1 s₁).mpr
      ⟨by linarith, Or.inl (by linarith)⟩,
    ⟨by linarith, (exists_pos_gains_neg_isHurwitzStable_fin_two_iff G₁ σsw s₂).mpr
      ⟨by linarith, Or.inl (by linarith)⟩⟩,
    fun m hm ↦ exists_openLHP_eigenvalue_fin_two_of_det_neg_or_diag_neg G₁ σsw s₃
      (Or.inl (by linarith)) hm,
    fun m hm ↦ exists_openLHP_eigenvalue_fin_two_of_det_neg_or_diag_neg G₂ 1 s₄
      (Or.inr ⟨by linarith, by linarith⟩) hm⟩

private theorem exists_isSchurStable_fin_four_witnesses :
    (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M 0 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 2 3 ≠ 0 ∧ M 3 0 ≠ 0 ∧ M.IsSchurStable) ∧
    ¬ (1 : Matrix (Fin 4) (Fin 4) ℝ).IsSchurStable := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 4 | 0, 1 => 1 / 4 | 1, 1 => 1 / 4 | 1, 2 => 1 / 4
    | 2, 2 => 1 / 4 | 2, 3 => 1 / 4 | 3, 0 => -1 / 16 | 3, 3 => 1 / 4 | _, _ => 0
  have htr1 : M.trace = 1 := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.of_apply]; norm_num
  have htr2 : (M ^ 2).trace = 1 / 4 := by
    rw [sq, Matrix.trace]; simp_rw [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four, M,
      Matrix.of_apply]; norm_num
  have htr3 : (M ^ 3).trace = 1 / 16 := by
    rw [pow_succ, sq, Matrix.trace]; simp_rw [Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_four, M, Matrix.of_apply]; norm_num
  have hdetM : M.det = 5 / 1024 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.det_fin_three, Fin.isValue, M, Matrix.of_apply]; norm_num
  have hdet1sub : (1 - M).det = 325 / 1024 := by
    rw [det_one_sub_fin_four, htr1, htr2, htr3, hdetM]; norm_num
  have hdet1add : (1 + M).det = 2501 / 1024 := by
    rw [det_one_add_fin_four, htr1, htr2, htr3, hdetM]; norm_num
  have hstab : M.IsSchurStable := by
    refine isSchurStable_fin_four_of_cayley M ?_ ?_ ?_ ?_ ?_ <;>
      simp only [hdet1sub, hdet1add, htr1, htr2, htr3, hdetM] <;> norm_num
  refine ⟨⟨M, by norm_num [M], by norm_num [M], by norm_num [M], by norm_num [M], hstab⟩, ?_⟩
  intro h1; have hdet0 := h1.det_one_sub_ne_zero; simp at hdet0

end PaperLib.Matrix

namespace PaperLib.Polynomial

private theorem exists_quartic_routhHurwitz_witnesses :
    (∀ z : ℂ, aeval z (X ^ 4 + C (3 : ℝ) * X ^ 3 + C 5 * X ^ 2 + C 4 * X + C 1) = 0 →
      z.re < 0) ∧
    (0 < (2 : ℝ) ∧ 0 < (2 : ℝ) * 2 - 2 ∧
      (2 : ℝ) * 2 * 2 - 2 ^ 2 - 2 ^ 2 * 1 = 0 ∧
      aeval Complex.I (X ^ 4 + C (2 : ℝ) * X ^ 3 + C 2 * X ^ 2 + C 2 * X + C 1) = 0 ∧
      ¬ (∀ z : ℂ, aeval z (X ^ 4 + C (2 : ℝ) * X ^ 3 + C 2 * X ^ 2 + C 2 * X + C 1) = 0 →
        z.re < 0)) ∧
    ¬ (∀ z : ℂ, aeval z (X ^ 4 + C (1 : ℝ) * X ^ 3 + C 2 * X ^ 2 + C 1 * X + C 2) = 0 →
      z.re < 0) ∧
    (X ^ 4 + C (-1 / 2 : ℝ) * X ^ 3 + C (1 / 8 : ℝ) * X ^ 2 + C 0 * X + C 0).HasRootsInUnitDisk ∧
    ¬ (X ^ 4 + C (0 : ℝ) * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 1).HasRootsInUnitDisk := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [forall_re_neg_of_aeval_quartic_iff]; norm_num
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    have h4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [h4, h3, Complex.I_sq]; push_cast; ring
  · rw [forall_re_neg_of_aeval_quartic_iff]; norm_num
  · rw [forall_re_neg_of_aeval_quartic_iff]; norm_num
  · rw [hasRootsInUnitDisk_quartic_iff]; norm_num
  · rw [hasRootsInUnitDisk_quartic_iff]; norm_num

end PaperLib.Polynomial

namespace PaperLib.Dynamics

private theorem exists_discrete_localSchurDecay_witnesses :
    (∃ δ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 / 2 | 0, 1 => 1 / 4 | 1, 0 => -1 / 4 | 1, 1 => 1 / 2
      let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M z + WithLp.toLp 2 (fun i ↦ z.ofLp i * z.ofLp i)
      ∀ z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        (∀ k, ‖T^[k] z₀ - 0‖ ≤ C * θ ^ k * ‖z₀ - 0‖) ∧
        Filter.Tendsto (fun k ↦ T^[k] z₀) Filter.atTop (nhds 0)) ∧
    (let M₀ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ match i, j with | 0, 1 => 2 | _, _ => 0
      let T₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M₀ z
      M₀.IsSchurStable ∧
      ∀ δ > (0 : ℝ), ∃ z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        T₀^[1] z₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 4 | 1, 0 => -1 / 4 | 1, 1 => 1 / 2
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M z + WithLp.toLp 2 (fun i ↦ z.ofLp i * z.ofLp i)
  have hM_schur : M.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]
    have hchar : M.charpoly = X ^ 2 + C (-1 : ℝ) * X + C (5 / 16 : ℝ) := by
      rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [M, Matrix.of_apply]; norm_num; ring
    rw [hchar, _root_.Polynomial.hasRootsInUnitDisk_quadratic_iff]; norm_num
  have hfix : T 0 = 0 := by ext i; simp [T]
  have hderiv : HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (half_pos hε)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [show T (0 + h) - T 0 - Matrix.toEuclideanCLM (𝕜 := ℝ) M h =
        WithLp.toLp 2 (fun i ↦ h.ofLp i * h.ofLp i) by simp [T, hfix]]
    have hsq : ‖WithLp.toLp 2 (fun i ↦ h.ofLp i * h.ofLp i)‖ ^ 2 ≤ (ε * ‖h‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [Fin.sum_univ_two]
      have hcoord (i : Fin 2) : (h.ofLp i * h.ofLp i) ^ 2 ≤ ‖h‖ ^ 4 := by
        have hi : |h.ofLp i| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
        have := pow_le_pow_left₀ (abs_nonneg _) hi 4; nlinarith [sq_abs (h.ofLp i)]
      have hsum := add_le_add (hcoord 0) (hcoord 1)
      have hle_eps : (2 * ‖h‖) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_right hle_eps (sq_nonneg ‖h‖)]
    exact le_of_sq_le_sq hsq (mul_nonneg hε.le (norm_nonneg h))
  refine ⟨exists_rate_localSchurDecay_of_hasFDerivAt hfix hderiv hM_schur, ?_⟩; dsimp only
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with | 0, 1 => 2 | _, _ => 0
  have hnil : IsNilpotent M₀ := ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨hnil.isSchurStable, fun δ hδ ↦ ?_⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) ((3 / 4 : ℝ) * δ)
  refine ⟨z₀, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [Function.iterate_one, Metric.mem_ball, dist_zero_right, not_lt]
    have hz1 : z₀.ofLp 1 = (3 / 4 : ℝ) * δ := rfl
    have hval : (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀ z₀).ofLp 0 = (3 / 2 : ℝ) * δ := by
      rw [toEuclideanCLM_ofLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h00 : M₀ 0 0 = 0 := rfl
      have h01 : M₀ 0 1 = 2 := rfl
      rw [h00, h01, hz1]; ring
    have hle : |(Matrix.toEuclideanCLM (𝕜 := ℝ) M₀ z₀).ofLp 0| ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₀ z₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) M₀ z₀) 0
    rw [hval, abs_of_pos (by linarith)] at hle; linarith

end PaperLib.Dynamics

end
