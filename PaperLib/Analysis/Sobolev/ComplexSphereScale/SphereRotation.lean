/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallHarmonics
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereScale

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# $\mathfrak{so}(d+1)$ Rotation Generators and Casimir Identities on $S^d$

On the unit sphere $S^d \subset \mathbb{R}^{d+1}$, this module develops the infinitesimal
rotation generators $L_{ij} = x_i \partial_j - x_j \partial_i$ ($i, j \in \mathrm{Fin}(d+1)$) in
their polynomial and spherical-harmonic Sobolev realizations:

1. **Polynomial realization (`PaperLib.SphereSobolev.rotMvPoly`)**: preserves homogeneity and
   harmonicity (`rotMvPoly_mem_harmonicSubmodule`), commutes with the Laplacian, and satisfies
   the Casimir identity $\sum_{i,j} L_{ij}^2 P = -2 \ell(\ell + d - 1) P$ on $\mathcal{H}_\ell$.
2. **Planar rotations and skew-adjointness (`PaperLib.SphereSobolev.planarRot`,
   `PaperLib.SphereSobolev.integral_sphere_rot_mul_eq_neg`)**: for globally $C^1$ functions
   $\varphi, \psi : \mathbb{R}^{d+1} \to \mathbb{R}$,
   $\int_{S^d} (L_{ij}\varphi)\psi = -\int_{S^d} \varphi(L_{ij}\psi)$.
3. **Spherical Sobolev realization (`PaperLib.SphereSobolev.sphereRotCoeff`,
   `PaperLib.SphereSobolev.sphereRotL`)**: degreewise exact Casimir norm identity
   $\|u\|_{H^{s+1}}^2 = \|u\|_{H^s}^2 + \frac{1}{2}\sum_{i,j} \|L_{ij} u\|_{H^s}^2$
   (`norm_sq_add_one_eq_norm_sq_add_half_sum_rot`) and converse membership criterion
   (`memSphereHs_add_one_of_sphereRotCoeff`).

* `\label{prop:css-rot-casimir}`: `PaperLib.SphereSobolev.rotMvPoly`,
  `PaperLib.SphereSobolev.rotMvPoly_mem_harmonicSubmodule`,
  `PaperLib.SphereSobolev.sum_rotMvPoly_sq_harmonic`.
* `\label{thm:css-sphere-rot-norm}`: `PaperLib.SphereSobolev.sphereRotCoeff`,
  `PaperLib.SphereSobolev.sphereRotL`,
  `PaperLib.SphereSobolev.memSphereHs_add_one_of_sphereRotCoeff`,
  `PaperLib.SphereSobolev.norm_sq_add_one_eq_norm_sq_add_half_sum_rot`.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971.
* M. E. Taylor, *Partial Differential Equations II*, Springer, 2011.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Polynomial Rotation Generators and Algebraic Casimir Identity -/

section PolyRotation

private lemma pderiv_smul_real {d : ℕ} (j : Fin (d + 1)) (c : ℝ)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.pderiv j (c • P) = c • MvPolynomial.pderiv j P := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul]

private lemma eval_smul_real {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (x : Fin (d + 1) → ℝ) :
    MvPolynomial.eval x (c • P) = c * MvPolynomial.eval x P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Infinitesimal rotation generator `L_{ij} = X_i ∂_j - X_j ∂_i` on
`MvPolynomial (Fin (d + 1)) ℝ`. -/
def rotMvPoly (d : ℕ) (i j : Fin (d + 1)) :
    MvPolynomial (Fin (d + 1)) ℝ →ₗ[ℝ] MvPolynomial (Fin (d + 1)) ℝ where
  toFun P := MvPolynomial.X i * MvPolynomial.pderiv j P - MvPolynomial.X j * MvPolynomial.pderiv i P
  map_add' P Q := by simp only [map_add, mul_add]; ring
  map_smul' c P := by
    simp only [RingHom.id_apply, pderiv_smul_real, mul_smul_comm, smul_sub]

theorem rotMvPoly_apply (d : ℕ) (i j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    rotMvPoly d i j P =
      MvPolynomial.X i * MvPolynomial.pderiv j P - MvPolynomial.X j * MvPolynomial.pderiv i P := by
  rfl

theorem rotMvPoly_self (d : ℕ) (i : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    rotMvPoly d i i P = 0 := by
  simp [rotMvPoly_apply]

theorem rotMvPoly_skew (d : ℕ) (i j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    rotMvPoly d j i P = -rotMvPoly d i j P := by
  simp [rotMvPoly_apply]

private lemma isHomogeneous_X_mul_pderiv {d ℓ : ℕ} (i j : Fin (d + 1))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous ℓ) :
    (MvPolynomial.X i * MvPolynomial.pderiv j P).IsHomogeneous ℓ := by
  cases ℓ with
  | zero =>
    have hpd0 : MvPolynomial.pderiv j P = 0 := by
      ext s
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
      have hc0 : P.coeff (s + Finsupp.single j 1) = 0 := by
        by_contra hc
        have hdeg := hP hc
        rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (by intros; ring),
          Finsupp.sum_single_index (by simp)] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        omega
      simp [hc0]
    rw [hpd0, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ m =>
    have hpd : (MvPolynomial.pderiv j P).IsHomogeneous m := by
      intro s hs
      rw [MvPolynomial.coeff_pderiv] at hs
      have hne : P.coeff (s + Finsupp.single j 1) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hs
        exact hs rfl
      have hdeg := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (by intros; ring),
        Finsupp.sum_single_index (by simp)] at hdeg
      simpa [Finsupp.weight_apply] using Nat.succ.inj hdeg
    simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X ℝ i).mul hpd

theorem rotMvPoly_isHomogeneous {d ℓ : ℕ} (i j : Fin (d + 1))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous ℓ) :
    (rotMvPoly d i j P).IsHomogeneous ℓ :=
  (isHomogeneous_X_mul_pderiv i j hP).sub (isHomogeneous_X_mul_pderiv j i hP)

private lemma laplacian_X_mul (d : ℕ) (i : Fin (d + 1)) (Q : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.laplacian (MvPolynomial.X i * Q) =
      MvPolynomial.X i * MvPolynomial.laplacian Q + 2 * MvPolynomial.pderiv i Q := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, Finset.mul_sum]
  have hterm : ∀ k : Fin (d + 1),
      MvPolynomial.pderiv k (MvPolynomial.pderiv k (MvPolynomial.X i * Q)) =
        MvPolynomial.X i * MvPolynomial.pderiv k (MvPolynomial.pderiv k Q) +
          if k = i then 2 * MvPolynomial.pderiv i Q else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst hki
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, map_add,
        ↓reduceIte]
      ring
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm hki), zero_mul,
        zero_add, hki, ↓reduceIte, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma laplacian_pderiv (d : ℕ) (j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.laplacian (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.laplacian P) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_comm k j P, MvPolynomial.pderiv_comm k j (MvPolynomial.pderiv k P)]

theorem rotMvPoly_laplacian (d : ℕ) (i j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.laplacian (rotMvPoly d i j P) = rotMvPoly d i j (MvPolynomial.laplacian P) := by
  rw [rotMvPoly_apply, map_sub, laplacian_X_mul, laplacian_X_mul, laplacian_pderiv,
    laplacian_pderiv, MvPolynomial.pderiv_comm i j P, rotMvPoly_apply]
  ring

theorem rotMvPoly_mem_harmonicSubmodule {d ℓ : ℕ} (i j : Fin (d + 1))
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    rotMvPoly d i j P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hP ⊢
  exact ⟨rotMvPoly_isHomogeneous i j hP.1, by rw [rotMvPoly_laplacian, hP.2, map_zero]⟩

private lemma pderiv_X_mul_pderiv (d : ℕ) (a b c : Fin (d + 1))
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.pderiv a (MvPolynomial.X b * MvPolynomial.pderiv c P) =
      (if a = b then MvPolynomial.pderiv c P else 0) +
        MvPolynomial.X b * MvPolynomial.pderiv a (MvPolynomial.pderiv c P) := by
  by_cases hab : a = b
  · subst hab
    simp [add_comm]
  · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hab), hab]

private lemma sum_X_mul_pderiv_of_isHomogeneous {d ℓ : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous ℓ) :
    ∑ i : Fin (d + 1), MvPolynomial.X i * MvPolynomial.pderiv i P = (ℓ : ℝ) • P := by
  rw [Nat.cast_smul_eq_nsmul]
  exact hP.sum_X_mul_pderiv

/-- **Algebraic Casimir identity on homogeneous harmonic polynomials**:
`∑ i, ∑ j, L_{ij}^2 P = (-2 * sphereEigenvalue d ℓ) • P`. -/
theorem sum_rotMvPoly_sq_harmonic {d ℓ : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), rotMvPoly d i j (rotMvPoly d i j P) =
      (-2 * sphereEigenvalue d ℓ) • P := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hP
  obtain ⟨hHom, hLap⟩ := hP
  have hterm : ∀ i j : Fin (d + 1),
      rotMvPoly d i j (rotMvPoly d i j P) =
        (MvPolynomial.X i ^ 2 * MvPolynomial.pderiv j (MvPolynomial.pderiv j P) +
          MvPolynomial.X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) -
        2 * (MvPolynomial.X i * (MvPolynomial.X j *
          MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) -
        (MvPolynomial.X i * MvPolynomial.pderiv i P +
          MvPolynomial.X j * MvPolynomial.pderiv j P) +
        (if i = j then
          MvPolynomial.X i * MvPolynomial.pderiv j P +
            MvPolynomial.X j * MvPolynomial.pderiv i P
        else 0) := fun i j ↦ by
    rw [rotMvPoly_apply, rotMvPoly_apply, map_sub, map_sub, pderiv_X_mul_pderiv,
      pderiv_X_mul_pderiv, pderiv_X_mul_pderiv, pderiv_X_mul_pderiv,
      MvPolynomial.pderiv_comm j i P]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, zero_add]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (MvPolynomial.X i ^ 2 * MvPolynomial.pderiv j (MvPolynomial.pderiv j P) +
        MvPolynomial.X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlap_sum : ∑ k : Fin (d + 1), MvPolynomial.pderiv k (MvPolynomial.pderiv k P) = 0 := by
      rw [← MvPolynomial.laplacian_apply, hLap]
    have hA : ∑ i : Fin (d + 1), MvPolynomial.X i ^ 2 *
        ∑ j : Fin (d + 1), MvPolynomial.pderiv j (MvPolynomial.pderiv j P) = 0 := by
      simp [hlap_sum]
    have hB : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        MvPolynomial.X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hlap_sum, mul_zero, Finset.sum_const_zero]
    rw [hA, hB, add_zero]
  have hEuler : ∑ i : Fin (d + 1), MvPolynomial.X i * MvPolynomial.pderiv i P = (ℓ : ℝ) • P :=
    sum_X_mul_pderiv_of_isHomogeneous hHom
  have hEuler2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      MvPolynomial.X i * (MvPolynomial.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
      ((ℓ : ℝ) ^ 2 - (ℓ : ℝ)) • P := by
    have hE2 : ∑ i : Fin (d + 1), MvPolynomial.X i *
        MvPolynomial.pderiv i (∑ j : Fin (d + 1), MvPolynomial.X j * MvPolynomial.pderiv j P) =
        ((ℓ : ℝ) ^ 2) • P := by
      rw [hEuler]
      simp_rw [pderiv_smul_real, mul_smul_comm, ← Finset.smul_sum, hEuler, smul_smul, sq]
    have hExpand : ∀ i : Fin (d + 1),
        MvPolynomial.X i *
          MvPolynomial.pderiv i (∑ j : Fin (d + 1), MvPolynomial.X j * MvPolynomial.pderiv j P) =
        MvPolynomial.X i * MvPolynomial.pderiv i P +
          ∑ j : Fin (d + 1), MvPolynomial.X i *
            (MvPolynomial.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := fun i ↦ by
      rw [map_sum, Finset.mul_sum]
      simp_rw [pderiv_X_mul_pderiv, mul_add, Finset.sum_add_distrib]
      congr 1
      have hite : ∀ j : Fin (d + 1),
          MvPolynomial.X i * (if i = j then MvPolynomial.pderiv j P else 0) =
            if j = i then MvPolynomial.X i * MvPolynomial.pderiv i P else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      simp_rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hExpand, Finset.sum_add_distrib, hEuler] at hE2
    have hsub : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        MvPolynomial.X i * (MvPolynomial.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
        ((ℓ : ℝ) ^ 2) • P - (ℓ : ℝ) • P := eq_sub_of_add_eq' hE2
    rw [hsub, ← sub_smul]
  have h2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      2 * (MvPolynomial.X i * (MvPolynomial.X j *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) =
      (2 * ((ℓ : ℝ) ^ 2 - (ℓ : ℝ))) • P := by
    have hfac : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        2 * (MvPolynomial.X i * (MvPolynomial.X j *
          MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) =
        2 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          MvPolynomial.X i * (MvPolynomial.X j *
            MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfac, hEuler2, mul_smul_comm,
      show (2 : MvPolynomial (Fin (d + 1)) ℝ) * P = (2 : ℝ) • P by rw [two_mul, two_smul],
      smul_smul]
    congr 1; ring
  have h3 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (MvPolynomial.X i * MvPolynomial.pderiv i P +
        MvPolynomial.X j * MvPolynomial.pderiv j P) =
      (2 * ((d + 1 : ℕ) : ℝ) * (ℓ : ℝ)) • P := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, hEuler, smul_smul]
    rw [← add_smul]
    congr 1; ring
  have h4 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (if i = j then
        MvPolynomial.X i * MvPolynomial.pderiv j P +
          MvPolynomial.X j * MvPolynomial.pderiv i P
      else 0) = (2 * (ℓ : ℝ)) • P := by
    have hdiag : ∀ i : Fin (d + 1),
        ∑ j : Fin (d + 1),
          (if i = j then
            MvPolynomial.X i * MvPolynomial.pderiv j P +
              MvPolynomial.X j * MvPolynomial.pderiv i P
          else 0) = (2 : ℝ) • (MvPolynomial.X i * MvPolynomial.pderiv i P) := fun i ↦ by
      rw [Finset.sum_ite_eq Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [two_smul]
    simp_rw [hdiag, ← Finset.smul_sum, hEuler, smul_smul]
  rw [h1, h2, h3, h4, zero_sub, ← neg_smul, ← sub_smul, ← add_smul]
  congr 1
  rw [sphereEigenvalue_def]
  push_cast
  ring

theorem eval_rotMvPoly (d : ℕ) (i j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    MvPolynomial.eval x (rotMvPoly d i j P) =
      x i * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) x
        (EuclideanSpace.single j (1 : ℝ)) -
      x j * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) x
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [rotMvPoly_apply, map_sub, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
    MvPolynomial.fderiv_eval_euclidean_single, MvPolynomial.fderiv_eval_euclidean_single]

end PolyRotation

/-! ### Section 2: Planar Rotations and Skew-Adjointness on $S^d$ -/

section PlanarRotation

/-- Planar rotation by angle `t` in the `(e_i, e_j)`-plane (`i ≠ j`) of `ℝ^{d+1}`. -/
def planarRotFun (d : ℕ) (i j : Fin (d + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun k : Fin (d + 1) ↦
    if k = i then Real.cos t * x i - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x j
    else x k

private lemma planarRotFun_apply {d : ℕ} {i j : Fin (d + 1)} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin (d + 1)) :
    planarRotFun d i j t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j
      else x k := rfl

private lemma planarRotFun_add {d : ℕ} {i j : Fin (d + 1)} (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    planarRotFun d i j t (x + y) = planarRotFun d i j t x + planarRotFun d i j t y := by
  ext k
  simp only [planarRotFun_apply, PiLp.add_apply]
  split_ifs <;> ring

private lemma planarRotFun_smul {d : ℕ} {i j : Fin (d + 1)} (t c : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    planarRotFun d i j t (c • x) = c • planarRotFun d i j t x := by
  ext k
  simp only [planarRotFun_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma planarRotFun_comp {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    planarRotFun d i j s (planarRotFun d i j t x) = planarRotFun d i j (s + t) x := by
  ext k
  simp only [planarRotFun_apply, ↓reduceIte, hij.symm]
  split_ifs
  · rw [Real.cos_add, Real.sin_add]; ring
  · rw [Real.cos_add, Real.sin_add]; ring
  · rfl

private lemma planarRotFun_zero {d : ℕ} {i j : Fin (d + 1)}
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    planarRotFun d i j 0 x = x := by
  ext k
  simp only [planarRotFun_apply, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero,
    zero_add]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

private lemma norm_planarRotFun {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖planarRotFun d i j t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsplit : ∀ f : Fin (d + 1) → ℝ,
      ∑ k : Fin (d + 1), f k =
        f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ f hj]
    ring
  rw [hsplit (fun k ↦ planarRotFun d i j t x k ^ 2), hsplit (fun k ↦ x k ^ 2)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, planarRotFun d i j t x k ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, x k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [planarRotFun_apply, hki, hkj]
  rw [hrest]
  simp only [planarRotFun_apply, ↓reduceIte, hij.symm]
  have hcs := Real.sin_sq_add_cos_sq t
  nlinarith

/-- Planar rotation in the `(e_i, e_j)`-plane as a linear isometry equivalence. -/
def planarRot (d : ℕ) (i j : Fin (d + 1)) (hij : i ≠ j) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun := planarRotFun d i j t
  invFun := planarRotFun d i j (-t)
  map_add' := planarRotFun_add t
  map_smul' := planarRotFun_smul t
  left_inv x := by rw [planarRotFun_comp hij, neg_add_cancel, planarRotFun_zero]
  right_inv x := by rw [planarRotFun_comp hij, add_neg_cancel, planarRotFun_zero]
  norm_map' := norm_planarRotFun hij t

private lemma hasDerivAt_planarRot {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    HasDerivAt (fun s ↦ planarRot d i j hij s x)
      (WithLp.toLp 2 fun k : Fin (d + 1) ↦
        if k = i then -Real.sin t * x i - Real.cos t * x j
        else if k = j then Real.cos t * x i - Real.sin t * x j
        else 0) t := by
  have hcoord : ∀ k : Fin (d + 1), HasDerivAt (fun s ↦ planarRot d i j hij s x k)
      (if k = i then -Real.sin t * x i - Real.cos t * x j
       else if k = j then Real.cos t * x i - Real.sin t * x j
       else 0) t := fun k ↦ by
    change HasDerivAt (fun s ↦ planarRotFun d i j s x k) _ t
    simp only [planarRotFun_apply]
    split_ifs
    · exact ((Real.hasDerivAt_cos t).mul_const (x i)).sub
        ((Real.hasDerivAt_sin t).mul_const (x j))
    · have h := ((Real.hasDerivAt_sin t).mul_const (x i)).add
        ((Real.hasDerivAt_cos t).mul_const (x j))
      convert h using 1
      ring
    · exact hasDerivAt_const t (x k)
  have hpi : HasDerivAt (fun s (k : Fin (d + 1)) ↦ planarRot d i j hij s x k)
      (fun k : Fin (d + 1) ↦
        if k = i then -Real.sin t * x i - Real.cos t * x j
        else if k = j then Real.cos t * x i - Real.sin t * x j
        else 0) t :=
    hasDerivAt_pi.mpr hcoord
  have hclm := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt
    (x := fun k ↦ planarRot d i j hij t x k)
  convert hclm.comp_hasDerivAt t hpi using 1
  · funext s; ext k; rfl
  · ext k; rfl

private lemma planarRot_deriv_zero {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (WithLp.toLp 2 fun k : Fin (d + 1) ↦
        if k = i then -Real.sin 0 * x i - Real.cos 0 * x j
        else if k = j then Real.cos 0 * x i - Real.sin 0 * x j
        else 0) =
      x i • EuclideanSpace.single j (1 : ℝ) - x j • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_sub, sub_zero,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
  split_ifs with h1 h2
  · subst h1; simp [hij]
  · subst h2; simp [hij.symm]
  · simp [h1, h2]

private lemma measurePreserving_linearIsometryEquiv_toSphere {d : ℕ}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving
      (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (⟨e θ.1, by simp [norm_eq_of_mem_sphere θ]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    fun θ ↦ ⟨e θ.1, by simp [norm_eq_of_mem_sphere θ]⟩
  have hg_meas : Measurable g :=
    (e.continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine ⟨hg_meas, ?_⟩
  have hmp_h : MeasurePreserving e (sphereSurfaceMeasure d) (sphereSurfaceMeasure d) := by
    have hmp_all : MeasurePreserving e
        (Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin (d + 1))))
        (Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
      refine ⟨e.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.continuous.measurable hs]
      have hpre : e ⁻¹' s = e.symm '' s := by
        ext x; exact ⟨fun hx ↦ ⟨_, hx, e.symm_apply_apply x⟩,
          fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, Set.mem_preimage, e.apply_symm_apply]; exact hy⟩
      rw [hpre]
      exact e.symm.isometry.euclideanHausdorffMeasure_image s
    have hpre_sph : e ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      ext x; simp
    have hr := hmp_all.restrict_preimage (s := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      isClosed_sphere.measurableSet
    rw [hpre_sph] at hr
    simpa only [sphereSurfaceMeasure_def] using hr
  have hcomp : g = radialRetractSphere d ∘ e ∘
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin (d + 1))) := by
    funext θ
    exact (radialRetractSphere_coe d ⟨e θ.1, by simp [norm_eq_of_mem_sphere θ]⟩).symm
  change Measure.map g _ = _
  rw [hcomp]
  exact ((measurePreserving_radialRetractSphere d).comp
    (hmp_h.comp (measurePreserving_coe_sphereSurfaceMeasure d))).map_eq

private lemma hasDerivAt_integral_comp_rot {d : ℕ}
    (R v : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (hR_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ R p.1 p.2)
    (hv_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ v p.1 p.2)
    (hR_deriv : ∀ (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ),
      HasDerivAt (fun s ↦ R s x) (v t x) t)
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f (R t θ.1) * g θ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        fderiv ℝ f (R 0 θ.1) (v 0 θ.1) * g θ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) 0 := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  have hRsph : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      R p.1 p.2.1 :=
    hR_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hvsph : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      v p.1 p.2.1 :=
    hv_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hgsph : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      g p.2.1 :=
    hg.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hF'_cont : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      fderiv ℝ f (R p.1 p.2.1) (v p.1 p.2.1) * g p.2.1 :=
    (((hf.continuous_fderiv (by simp)).comp hRsph).clm_apply hvsph).mul hgsph
  have hK : IsCompact (closedBall (0 : ℝ) 1 ×ˢ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
    (isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hB_int : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ max B 0) μ :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_cont : ∀ t : ℝ, Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      f (R t θ.1) * g θ.1 := fun t ↦
    (hf.continuous.comp (hRsph.comp (continuous_const.prodMk continuous_id))).mul
      (hg.continuous.comp continuous_subtype_val)
  have hdiff : ∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (t : ℝ),
      HasDerivAt (fun s ↦ f (R s θ.1) * g θ.1)
        (fderiv ℝ f (R t θ.1) (v t θ.1) * g θ.1) t := fun θ t ↦ by
    have hf_at : HasFDerivAt f (fderiv ℝ f (R t θ.1)) (R t θ.1) :=
      (hf.differentiable (by simp) (R t θ.1)).hasFDerivAt
    exact (hf_at.comp_hasDerivAt t (hR_deriv θ.1 t)).mul_const (g θ.1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t θ ↦ f (R t θ.1) * g θ.1)
    (F' := fun t θ ↦ fderiv ℝ f (R t θ.1) (v t θ.1) * g θ.1)
    (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) 1)
    (bound := fun _ ↦ max B 0) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun θ t ht ↦ (hB (t, θ) ⟨ball_subset_closedBall ht, trivial⟩).trans
      (le_max_left _ _))
    hB_int
    (ae_of_all _ fun θ t _ ↦ hdiff θ t)).2

/-- **Skew-adjointness of `L_{ij} = x_i ∂_j - x_j ∂_i` on `S^d`**:
for globally `C^1` functions `φ, ψ : ℝ^{d+1} → ℝ`,
`∫_{S^d} (L_{ij} φ) ψ = -∫_{S^d} φ (L_{ij} ψ)`. -/
theorem integral_sphere_rot_mul_eq_neg {d : ℕ} (i j : Fin (d + 1))
    {φ ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (θ.1 i * fderiv ℝ φ θ.1 (EuclideanSpace.single j (1 : ℝ)) -
          θ.1 j * fderiv ℝ φ θ.1 (EuclideanSpace.single i (1 : ℝ))) * ψ θ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      -∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        φ θ.1 * (θ.1 i * fderiv ℝ ψ θ.1 (EuclideanSpace.single j (1 : ℝ)) -
          θ.1 j * fderiv ℝ ψ θ.1 (EuclideanSpace.single i (1 : ℝ)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  by_cases hij : i = j
  · subst hij; simp
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let Rfun : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun t x ↦ planarRot d i j hij t x
  let v : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun t x ↦ WithLp.toLp 2 fun k : Fin (d + 1) ↦
      if k = i then -Real.sin t * x i - Real.cos t * x j
      else if k = j then Real.cos t * x i - Real.sin t * x j
      else 0
  have hv_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ v p.1 p.2 := by
    have hpi : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        fun k : Fin (d + 1) ↦
          if k = i then -Real.sin p.1 * p.2 i - Real.cos p.1 * p.2 j
          else if k = j then Real.cos p.1 * p.2 i - Real.sin p.1 * p.2 j
          else 0 := by
      refine continuous_pi fun k ↦ ?_
      split_ifs
      · exact (((Real.continuous_sin.comp continuous_fst).neg.mul
            ((EuclideanSpace.proj i).continuous.comp continuous_snd)).sub
          ((Real.continuous_cos.comp continuous_fst).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_snd)))
      · exact (((Real.continuous_cos.comp continuous_fst).mul
            ((EuclideanSpace.proj i).continuous.comp continuous_snd)).sub
          ((Real.continuous_sin.comp continuous_fst).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_snd)))
      · exact continuous_const
    exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp hpi
  have hR_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ Rfun p.1 p.2 := by
    have hpi : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        fun k : Fin (d + 1) ↦ planarRotFun d i j p.1 p.2 k := by
      refine continuous_pi fun k ↦ ?_
      simp only [planarRotFun_apply]
      split_ifs
      · exact (((Real.continuous_cos.comp continuous_fst).mul
            ((EuclideanSpace.proj i).continuous.comp continuous_snd)).sub
          ((Real.continuous_sin.comp continuous_fst).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_snd)))
      · exact (((Real.continuous_sin.comp continuous_fst).mul
            ((EuclideanSpace.proj i).continuous.comp continuous_snd)).add
          ((Real.continuous_cos.comp continuous_fst).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_snd)))
      · exact (EuclideanSpace.proj k).continuous.comp continuous_snd
    exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp hpi
  have hderiv_side : ∀ {f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
      (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g),
      HasDerivAt (fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f (Rfun t θ.1) * g θ.1 ∂μ)
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (θ.1 i * fderiv ℝ f θ.1 (EuclideanSpace.single j (1 : ℝ)) -
            θ.1 j * fderiv ℝ f θ.1 (EuclideanSpace.single i (1 : ℝ))) * g θ.1 ∂μ) 0 := by
    intro f g hf hg
    have hmain := hasDerivAt_integral_comp_rot Rfun v hR_cont hv_cont
      (fun x t ↦ hasDerivAt_planarRot hij x t) hf hg
    have hF'0 : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          fderiv ℝ f (Rfun 0 θ.1) (v 0 θ.1) * g θ.1) =
        fun θ ↦ (θ.1 i * fderiv ℝ f θ.1 (EuclideanSpace.single j (1 : ℝ)) -
          θ.1 j * fderiv ℝ f θ.1 (EuclideanSpace.single i (1 : ℝ))) * g θ.1 := by
      ext θ
      simp only [Rfun, planarRot, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, planarRotFun_zero, v, planarRot_deriv_zero hij,
        map_sub, map_smul, smul_eq_mul]
    rwa [hF'0] at hmain
  have hsymm : (fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      φ (Rfun t θ.1) * ψ θ.1 ∂μ) =
      fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ψ (Rfun (-t) θ.1) * φ θ.1 ∂μ := by
    ext t
    let e := planarRot d i j hij (-t)
    let me : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ᵐ
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      { toFun := fun θ ↦ ⟨e θ.1, by simp [norm_eq_of_mem_sphere θ]⟩
        invFun := fun θ ↦ ⟨e.symm θ.1, by simp [norm_eq_of_mem_sphere θ]⟩
        left_inv := fun θ ↦ Subtype.ext (e.symm_apply_apply θ.1)
        right_inv := fun θ ↦ Subtype.ext (e.apply_symm_apply θ.1)
        measurable_toFun :=
          ((e.continuous.comp continuous_subtype_val).subtype_mk
            fun θ ↦ by simp [norm_eq_of_mem_sphere θ]).measurable
        measurable_invFun :=
          ((e.symm.continuous.comp continuous_subtype_val).subtype_mk
            fun θ ↦ by simp [norm_eq_of_mem_sphere θ]).measurable }
    have hmp : MeasurePreserving me μ μ := measurePreserving_linearIsometryEquiv_toSphere e
    have hchange := hmp.integral_comp' (g := fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      φ (Rfun t θ.1) * ψ θ.1)
    rw [← hchange]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have hcancel : planarRot d i j hij t (planarRot d i j hij (-t) θ.1) = θ.1 :=
      (planarRot d i j hij t).apply_symm_apply θ.1
    change φ (Rfun t (Rfun (-t) θ.1)) * ψ (Rfun (-t) θ.1) = ψ (Rfun (-t) θ.1) * φ θ.1
    dsimp only [Rfun]
    rw [hcancel, mul_comm]
  have hd1 := hderiv_side hφ hψ
  have hneg0 : HasDerivAt (fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ψ (Rfun t θ.1) * φ θ.1 ∂μ)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (θ.1 i * fderiv ℝ ψ θ.1 (EuclideanSpace.single j (1 : ℝ)) -
          θ.1 j * fderiv ℝ ψ θ.1 (EuclideanSpace.single i (1 : ℝ))) * φ θ.1 ∂μ) (-0) := by
    simpa only [neg_zero] using hderiv_side hψ hφ
  have hd2 := hneg0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  simp only [mul_neg, mul_one] at hd2
  have hfun2 : ((fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ψ (Rfun t θ.1) * φ θ.1 ∂μ) ∘ fun t : ℝ ↦ -t) =
      fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        φ (Rfun t θ.1) * ψ θ.1 ∂μ := by
    ext t; exact (congrFun hsymm t).symm
  rw [hfun2] at hd2
  have heq := hd1.unique hd2
  rw [heq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  ring

end PlanarRotation

/-! ### Section 3: Spherical Harmonic Matrix Realization and Casimir Norm Identity -/

section SphereRotation

/-- Matrix entry `⟨L_{ij} Y_{ℓ, m}, Y_{ℓ, n}⟩_{L²(S^d)}` of the rotation generator `L_{ij}` on
the degree-`ℓ` spherical harmonic space. -/
def rotMatrix (d ℓ : ℕ) (i j : Fin (d + 1))
    (m n : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))) : ℝ :=
  ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
    MvPolynomial.eval θ.1 (rotMvPoly d i j (ballHarmonicPoly d ⟨ℓ, m⟩)) *
      sphereHarmonicBasis d ⟨ℓ, n⟩ θ
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

theorem rotMatrix_skew (d ℓ : ℕ) (i j : Fin (d + 1))
    (m n : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))) :
    rotMatrix d ℓ i j m n = -rotMatrix d ℓ i j n m := by
  let P := ballHarmonicPoly d ⟨ℓ, m⟩
  let Q := ballHarmonicPoly d ⟨ℓ, n⟩
  have hP : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval x P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap P).contDiff.of_le le_top
  have hQ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval x Q) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap Q).contDiff.of_le le_top
  have h1 : rotMatrix d ℓ i j m n =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (θ.1 i * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) θ.1
            (EuclideanSpace.single j (1 : ℝ)) -
          θ.1 j * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) θ.1
            (EuclideanSpace.single i (1 : ℝ))) * MvPolynomial.eval θ.1 Q
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
    rw [rotMatrix]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [eval_rotMvPoly, ← sphereEval_ballHarmonicPoly d ⟨ℓ, n⟩, MvPolynomial.sphereEval_apply]
  have h2 : rotMatrix d ℓ i j n m =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        MvPolynomial.eval θ.1 P *
          (θ.1 i * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y Q) θ.1
              (EuclideanSpace.single j (1 : ℝ)) -
            θ.1 j * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y Q) θ.1
              (EuclideanSpace.single i (1 : ℝ)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
    rw [rotMatrix]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [eval_rotMvPoly, ← sphereEval_ballHarmonicPoly d ⟨ℓ, m⟩, MvPolynomial.sphereEval_apply,
      mul_comm]
  rw [h1, h2]
  exact integral_sphere_rot_mul_eq_neg i j hP hQ

private lemma toLp_zero' {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ] :
    ContinuousMap.toLp 2 μ ℝ (0 : C(α, ℝ)) = 0 := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (0 : C(α, ℝ)),
    Lp.coeFn_zero ℝ 2 μ] with x h1 h2
  rw [h1, h2]; rfl

private lemma toLp_add' {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f g : C(α, ℝ)) :
    ContinuousMap.toLp 2 μ ℝ (f + g) =
      ContinuousMap.toLp 2 μ ℝ f + ContinuousMap.toLp 2 μ ℝ g := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (f + g),
    Lp.coeFn_add (ContinuousMap.toLp 2 μ ℝ f) (ContinuousMap.toLp 2 μ ℝ g),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) f,
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]; rfl

private lemma toLp_smul' {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (c : ℝ) (f : C(α, ℝ)) :
    ContinuousMap.toLp 2 μ ℝ (c • f) = c • ContinuousMap.toLp 2 μ ℝ f := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (c • f),
    Lp.coeFn_smul c (ContinuousMap.toLp 2 μ ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]; rfl

private lemma toLp_finset_sum {ι α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → C(α, ℝ)) :
    ContinuousMap.toLp 2 μ ℝ (∑ i ∈ s, f i) = ∑ i ∈ s, ContinuousMap.toLp 2 μ ℝ (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact toLp_zero'
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact toLp_add' (f a) (∑ i ∈ s, f i)

private lemma eval_finset_sum {ι σ : Type*} (x : σ → ℝ) (s : Finset ι)
    (P : ι → MvPolynomial σ ℝ) :
    MvPolynomial.eval x (∑ i ∈ s, P i) = ∑ i ∈ s, MvPolynomial.eval x (P i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, map_add, ih]

private lemma integrable_finset_sum' {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum' {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma inner_sum_orthonormal {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (v : ι → E) (hv : Orthonormal ℝ v) (f : E) (m : ι) :
    ⟪v m, ∑ n : ι, ⟪v n, f⟫_ℝ • v n⟫_ℝ = ⟪v m, f⟫_ℝ := by
  classical
  rw [inner_sum]
  have hterm : ∀ n : ι, ⟪v m, ⟪v n, f⟫_ℝ • v n⟫_ℝ = if n = m then ⟪v m, f⟫_ℝ else 0 := fun n ↦ by
    rw [inner_smul_right, orthonormal_iff_ite.mp hv]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, Ne.symm hnm]
  simp_rw [hterm]
  simp

private lemma inner_sum_eq_zero_of_orth {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (w : E) (v : ι → E) (c : ι → ℝ)
    (h : ∀ n, ⟪w, v n⟫_ℝ = 0) :
    ⟪w, ∑ n : ι, c n • v n⟫_ℝ = 0 := by
  rw [inner_sum]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [inner_smul_right, h n, mul_zero]

theorem harmonicPoly_eq_sum_ballHarmonicPoly {d ℓ : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    P = ∑ n : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ)),
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        MvPolynomial.eval θ.1 P * sphereHarmonicBasis d ⟨ℓ, n⟩ θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) •
      ballHarmonicPoly d ⟨ℓ, n⟩ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1))
  let fP : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval P)
  have hfP_mem : fP ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ := by
    rw [MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff]
    exact ⟨MvPolynomial.sphereEval P,
      MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨P, hP, rfl⟩, rfl⟩
  have hinner : ∀ (k : ℕ) (n : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) k))),
      ⟪b ⟨k, n⟩, fP⟫_ℝ =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          MvPolynomial.eval θ.1 P * sphereHarmonicBasis d ⟨k, n⟩ θ ∂μ := fun k n ↦ by
    rw [← toLp_sphereHarmonicBasis d ⟨k, n⟩, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
        (sphereHarmonicBasis d ⟨k, n⟩),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (MvPolynomial.sphereEval P)]
      with θ h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, MvPolynomial.sphereEval_apply]
  let Q : MvPolynomial (Fin (d + 1)) ℝ := ∑ n,
    (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      MvPolynomial.eval θ.1 P * sphereHarmonicBasis d ⟨ℓ, n⟩ θ ∂μ) •
    ballHarmonicPoly d ⟨ℓ, n⟩
  have hQ_mem : Q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (ballHarmonicPoly_mem d ⟨ℓ, n⟩)
  have hQ_lp : ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval Q) = fP := by
    have hQ_eq : ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval Q) =
        ∑ n, ⟪b ⟨ℓ, n⟩, fP⟫_ℝ • b ⟨ℓ, n⟩ := by
      have hmap : MvPolynomial.sphereEval Q =
          ∑ n, (⟪b ⟨ℓ, n⟩, fP⟫_ℝ) • sphereHarmonicBasis d ⟨ℓ, n⟩ := by
        ext θ
        rw [MvPolynomial.sphereEval_apply, eval_finset_sum, ContinuousMap.coe_sum,
          Finset.sum_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [eval_smul_real, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hinner ℓ n,
          ← sphereEval_ballHarmonicPoly d ⟨ℓ, n⟩, MvPolynomial.sphereEval_apply]
      refine (congrArg (ContinuousMap.toLp 2 μ ℝ) hmap).trans ?_
      refine (toLp_finset_sum _ _).trans ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact (toLp_smul' _ _).trans
        (congrArg (⟪b ⟨ℓ, n⟩, fP⟫_ℝ • ·) (toLp_sphereHarmonicBasis d ⟨ℓ, n⟩))
    refine hQ_eq.trans ?_
    refine b.repr.injective ?_
    ext ⟨k, m⟩
    refine (HilbertBasis.repr_apply_apply b _ ⟨k, m⟩).trans ?_
    refine Eq.trans ?_ (HilbertBasis.repr_apply_apply b fP ⟨k, m⟩).symm
    by_cases hk : k = ℓ
    · subst hk
      have horth_k : Orthonormal ℝ (fun n ↦ b ⟨k, n⟩) :=
        b.orthonormal.comp (fun n ↦ (⟨k, n⟩ : SphereHarmonicIdx d)) (fun _ _ h ↦
          eq_of_heq (Sigma.mk.inj h).2)
      exact inner_sum_orthonormal (fun n ↦ b ⟨k, n⟩) horth_k fP m
    · have hzero : ⟪b ⟨k, m⟩, ∑ n, ⟪b ⟨ℓ, n⟩, fP⟫_ℝ • b ⟨ℓ, n⟩⟫_ℝ = 0 :=
        inner_sum_eq_zero_of_orth (b ⟨k, m⟩) (fun n ↦ b ⟨ℓ, n⟩) (fun n ↦ ⟪b ⟨ℓ, n⟩, fP⟫_ℝ)
          fun n ↦ by
            have hne : (⟨k, m⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ, n⟩ := fun h ↦ hk (congrArg Sigma.fst h)
            exact b.orthonormal.2 hne
      have horth : ⟪b ⟨k, m⟩, fP⟫_ℝ = 0 := by
        have hbm : b ⟨k, m⟩ ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) k :=
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (d + 1)) ⟨k, m⟩
        exact MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin (d + 1))
          hk ⟨b ⟨k, m⟩, hbm⟩ ⟨fP, hfP_mem⟩
      exact hzero.trans horth.symm
  have hsph : MvPolynomial.sphereEval Q = MvPolynomial.sphereEval P :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ hQ_lp
  exact (((MvPolynomial.mem_harmonicSubmodule_iff.mp hQ_mem).1.sphereEval_inj
    (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1).mp hsph).symm

theorem rotMvPoly_ballHarmonicPoly_eq_sum (d ℓ : ℕ) (i j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))) :
    rotMvPoly d i j (ballHarmonicPoly d ⟨ℓ, m⟩) =
      ∑ n, rotMatrix d ℓ i j m n • ballHarmonicPoly d ⟨ℓ, n⟩ :=
  harmonicPoly_eq_sum_ballHarmonicPoly
    (rotMvPoly_mem_harmonicSubmodule i j (ballHarmonicPoly_mem d ⟨ℓ, m⟩))

/-- Matrix Casimir identity:
`∑ i, ∑ j, ∑ k, a_{i,j}(m, k) * a_{i,j}(n, k) = 2 * sphereEigenvalue d ℓ * δ_{m, n}`. -/
theorem sum_rotMatrix_mul_rotMatrix (d ℓ : ℕ)
    (m n : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k,
        rotMatrix d ℓ i j m k * rotMatrix d ℓ i j n k =
      if m = n then 2 * sphereEigenvalue d ℓ else 0 := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let evalL2 : Fin (d + 1) → Fin (d + 1) → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ :=
    fun i j θ ↦
      MvPolynomial.eval θ.1 (rotMvPoly d i j (rotMvPoly d i j (ballHarmonicPoly d ⟨ℓ, m⟩))) *
        sphereHarmonicBasis d ⟨ℓ, n⟩ θ
  have hinner_sq : ∀ i j : Fin (d + 1),
      ∑ k, rotMatrix d ℓ i j m k * rotMatrix d ℓ i j n k = -∫ θ, evalL2 i j θ ∂μ := fun i j ↦ by
    have hL2 : rotMvPoly d i j (rotMvPoly d i j (ballHarmonicPoly d ⟨ℓ, m⟩)) =
        ∑ k, rotMatrix d ℓ i j m k •
          (∑ r, rotMatrix d ℓ i j k r • ballHarmonicPoly d ⟨ℓ, r⟩) := by
      rw [rotMvPoly_ballHarmonicPoly_eq_sum d ℓ i j m, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, rotMvPoly_ballHarmonicPoly_eq_sum d ℓ i j k]
    have hcont : ∀ k r, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k r) *
          (sphereHarmonicBasis d ⟨ℓ, r⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ)) μ := fun k r ↦
      (continuous_const.mul ((sphereHarmonicBasis d ⟨ℓ, r⟩).continuous.mul
        (sphereHarmonicBasis d ⟨ℓ, n⟩).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heval : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        evalL2 i j θ =
          ∑ k, ∑ r, (rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k r) *
            (sphereHarmonicBasis d ⟨ℓ, r⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) := fun θ ↦ by
      have h1 : MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)
          (rotMvPoly d i j (rotMvPoly d i j (ballHarmonicPoly d ⟨ℓ, m⟩))) =
          ∑ k, rotMatrix d ℓ i j m k *
            ∑ r, rotMatrix d ℓ i j k r * sphereHarmonicBasis d ⟨ℓ, r⟩ θ := by
        refine (congrArg (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)) hL2).trans ?_
        refine (eval_finset_sum _ _ _).trans ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine (eval_smul_real _ _ _).trans ?_
        congr 1
        refine (eval_finset_sum _ _ _).trans ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [eval_smul_real, ← sphereEval_ballHarmonicPoly d ⟨ℓ, r⟩, MvPolynomial.sphereEval_apply]
      change MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ) _ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ = _
      refine (congrArg (· * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) h1).trans ?_
      refine (Finset.sum_mul _ _ _).trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine (congrArg (· * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) (Finset.mul_sum _ _ _)).trans ?_
      refine (Finset.sum_mul _ _ _).trans ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [heval]
    rw [integral_finset_sum' Finset.univ _ fun k _ ↦
      integrable_finset_sum' Finset.univ _ fun r _ ↦ hcont k r]
    have hinner_k : ∀ k,
        ∫ θ, ∑ r, (rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k r) *
          (sphereHarmonicBasis d ⟨ℓ, r⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) ∂μ =
        rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k n := fun k ↦ by
      rw [integral_finset_sum' Finset.univ _ fun r _ ↦ hcont k r]
      have hterm : ∀ r,
          ∫ θ, (rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k r) *
            (sphereHarmonicBasis d ⟨ℓ, r⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) ∂μ =
          if r = n then rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k n else 0 := fun r ↦ by
        rw [integral_const_mul]
        change (rotMatrix d ℓ i j m k * rotMatrix d ℓ i j k r) *
          (∫ θ, sphereHarmonicBasis d ⟨ℓ, r⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) = _
        rw [integral_sphereHarmonicBasis_mul d ⟨ℓ, r⟩ ⟨ℓ, n⟩]
        by_cases hrn : r = n
        · subst hrn; simp
        · have hne : (⟨ℓ, r⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ, n⟩ := fun h ↦
            hrn (by simpa using h)
          simp [hrn, hne]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner_k, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rotMatrix_skew d ℓ i j k n]; ring
  have hint_ij : ∀ i j : Fin (d + 1), Integrable (evalL2 i j) μ := fun i j ↦
    (((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap _).contDiff
      (n := (1 : ℕ))).continuous.comp
      continuous_subtype_val).mul (sphereHarmonicBasis d ⟨ℓ, n⟩).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_eval : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), evalL2 i j θ =
      (-2 * sphereEigenvalue d ℓ) *
        (sphereHarmonicBasis d ⟨ℓ, m⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) := fun θ ↦ by
    have hcas := congrArg (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ))
      (sum_rotMvPoly_sq_harmonic (ballHarmonicPoly_mem d ⟨ℓ, m⟩))
    simp only [eval_finset_sum, eval_smul_real] at hcas
    have hmul : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), evalL2 i j θ) =
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)
            (rotMvPoly d i j (rotMvPoly d i j (ballHarmonicPoly d ⟨ℓ, m⟩)))) *
          sphereHarmonicBasis d ⟨ℓ, n⟩ θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hmul, hcas, ← sphereEval_ballHarmonicPoly d ⟨ℓ, m⟩,
      MvPolynomial.sphereEval_apply, mul_assoc]
  have hLHS : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (-∫ θ, evalL2 i j θ ∂μ) =
      -(∫ θ, (-2 * sphereEigenvalue d ℓ) *
        (sphereHarmonicBasis d ⟨ℓ, m⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) ∂μ) := by
    have hinner_j : ∀ i : Fin (d + 1),
        ∑ j : Fin (d + 1), ∫ θ, evalL2 i j θ ∂μ = ∫ θ, ∑ j : Fin (d + 1), evalL2 i j θ ∂μ :=
      fun i ↦ (integral_finset_sum' Finset.univ _ fun j _ ↦ hint_ij i j).symm
    have hfin : ∑ i : Fin (d + 1), ∫ θ, ∑ j : Fin (d + 1), evalL2 i j θ ∂μ =
        ∫ θ, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), evalL2 i j θ ∂μ :=
      (integral_finset_sum' Finset.univ _ fun i _ ↦
        integrable_finset_sum' Finset.univ _ fun j _ ↦ hint_ij i j).symm
    simp_rw [Finset.sum_neg_distrib, hinner_j, hfin]
    congr 1
    exact integral_congr_ae (ae_of_all _ hsum_eval)
  have hRHS : -(∫ θ, (-2 * sphereEigenvalue d ℓ) *
      (sphereHarmonicBasis d ⟨ℓ, m⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) ∂μ) =
      if m = n then 2 * sphereEigenvalue d ℓ else 0 := by
    refine (congrArg Neg.neg
      (integral_const_mul (-2 * sphereEigenvalue d ℓ)
        (fun θ ↦ sphereHarmonicBasis d ⟨ℓ, m⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ))).trans ?_
    refine (congrArg (fun x ↦ -((-2 * sphereEigenvalue d ℓ) * x))
      (integral_sphereHarmonicBasis_mul d ⟨ℓ, m⟩ ⟨ℓ, n⟩)).trans ?_
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : (⟨ℓ, m⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ, n⟩ := fun h ↦ hmn (by simpa using h)
      simp [hmn, hne]
  calc ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ k,
        rotMatrix d ℓ i j m k * rotMatrix d ℓ i j n k
      = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (-∫ θ, evalL2 i j θ ∂μ) := by
        simp_rw [hinner_sq]
    _ = -(∫ θ, (-2 * sphereEigenvalue d ℓ) *
          (sphereHarmonicBasis d ⟨ℓ, m⟩ θ * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) ∂μ) := hLHS
    _ = if m = n then 2 * sphereEigenvalue d ℓ else 0 := hRHS

/-- Coefficient-space action of the rotation generator `L_{ij}` on spherical harmonic sequences:
`(sphereRotCoeff d i j ξ) ⟨ℓ, m⟩ = -∑ n, rotMatrix d ℓ i j m n * ξ ⟨ℓ, n⟩`. -/
def sphereRotCoeff (d : ℕ) (i j : Fin (d + 1)) (ξ : SphereHarmonicIdx d → ℂ)
    (idx : SphereHarmonicIdx d) : ℂ :=
  -∑ n, (rotMatrix d idx.1 i j idx.2 n : ℂ) * ξ ⟨idx.1, n⟩

theorem sphereRotCoeff_apply (d : ℕ) (i j : Fin (d + 1)) (ξ : SphereHarmonicIdx d → ℂ)
    (idx : SphereHarmonicIdx d) :
    sphereRotCoeff d i j ξ idx =
      -∑ n, (rotMatrix d idx.1 i j idx.2 n : ℂ) * ξ ⟨idx.1, n⟩ := by
  rfl

theorem sphereRotCoeff_add (d : ℕ) (i j : Fin (d + 1)) (ξ η : SphereHarmonicIdx d → ℂ) :
    sphereRotCoeff d i j (ξ + η) = sphereRotCoeff d i j ξ + sphereRotCoeff d i j η := by
  ext idx
  simp only [sphereRotCoeff_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]

theorem sphereRotCoeff_smul (d : ℕ) (i j : Fin (d + 1)) (c : ℂ) (ξ : SphereHarmonicIdx d → ℂ) :
    sphereRotCoeff d i j (c • ξ) = c • sphereRotCoeff d i j ξ := by
  ext idx
  simp only [sphereRotCoeff_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum,
    mul_neg]

private lemma sum_norm_sq_matrix_apply {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 1) → Fin (d + 1) → ι → ι → ℝ) (lam : ℝ)
    (hskew : ∀ i j m n, A i j m n = -A i j n m)
    (hcas : ∀ p q : ι, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m : ι,
      A i j p m * A i j q m = if p = q then 2 * lam else 0)
    (v : ι → ℂ) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m : ι,
      ‖-∑ n : ι, (A i j m n : ℂ) * v n‖ ^ 2 =
    2 * lam * ∑ m : ι, ‖v m‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [Complex.sq_norm, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hterm : ∀ i j : Fin (d + 1), ∀ m : ι,
      ‖-∑ n : ι, (A i j m n : ℂ) * v n‖ ^ 2 =
        ∑ p : ι, ∑ q : ι, (A i j m p * A i j m q) * (star (v p) * v q).re := fun i j m ↦ by
    rw [hnorm_sq, star_neg, neg_mul_neg, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal]
    have hmul : ((A i j m p : ℂ) * (starRingEnd ℂ) (v p)) * ((A i j m q : ℂ) * v q) =
        ((A i j m p * A i j m q : ℝ) : ℂ) * ((starRingEnd ℂ) (v p) * v q) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hterm]
  have hswap : ∀ p q : ι,
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m : ι, A i j m p * A i j m q =
      if p = q then 2 * lam else 0 := fun p q ↦ by
    have hsk : ∀ i j m, A i j m p * A i j m q = A i j p m * A i j q m := fun i j m ↦ by
      rw [hskew i j m p, hskew i j m q]; ring
    simp_rw [hsk]
    exact hcas p q
  calc ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m : ι, ∑ p : ι, ∑ q : ι,
        (A i j m p * A i j m q) * (star (v p) * v q).re
      = ∑ p : ι, ∑ q : ι, (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m : ι,
          A i j m p * A i j m q) * (star (v p) * v q).re := by
        simp_rw [Finset.sum_mul]
        trans ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ p : ι, ∑ m : ι, ∑ q : ι,
          (A i j m p * A i j m q) * (star (v p) * v q).re
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        trans ∑ i : Fin (d + 1), ∑ p : ι, ∑ j : Fin (d + 1), ∑ m : ι, ∑ q : ι,
          (A i j m p * A i j m q) * (star (v p) * v q).re
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        trans ∑ p : ι, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m : ι, ∑ q : ι,
          (A i j m p * A i j m q) * (star (v p) * v q).re
        · exact Finset.sum_comm
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        trans ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ q : ι, ∑ m : ι,
          (A i j m p * A i j m q) * (star (v p) * v q).re
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        trans ∑ i : Fin (d + 1), ∑ q : ι, ∑ j : Fin (d + 1), ∑ m : ι,
          (A i j m p * A i j m q) * (star (v p) * v q).re
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        exact Finset.sum_comm
    _ = ∑ p : ι, ∑ q : ι, (if p = q then 2 * lam else 0) * (star (v p) * v q).re := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hswap p q]
    _ = 2 * lam * ∑ p : ι, ‖v p‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnorm_sq]

/-- **Exact degreewise Casimir sum identity** on spherical harmonic coefficients:
for every degree `ℓ : ℕ`,
`∑ i, ∑ j, ∑ m, ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖² = 2 * sphereEigenvalue d ℓ * ∑ m, ‖ξ ⟨ℓ, m⟩‖²`. -/
theorem sum_norm_sq_sphereRotCoeff_degree (d ℓ : ℕ) (ξ : SphereHarmonicIdx d → ℂ) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ m, ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2 =
      2 * sphereEigenvalue d ℓ * ∑ m, ‖ξ ⟨ℓ, m⟩‖ ^ 2 :=
  sum_norm_sq_matrix_apply (fun i j ↦ rotMatrix d ℓ i j) (sphereEigenvalue d ℓ)
    (fun i j m n ↦ rotMatrix_skew d ℓ i j m n)
    (fun p q ↦ sum_rotMatrix_mul_rotMatrix d ℓ p q)
    (fun m ↦ ξ ⟨ℓ, m⟩)

private lemma summable_degree_iff {d : ℕ} (f : SphereHarmonicIdx d → ℝ)
    (hf : ∀ idx, 0 ≤ f idx) :
    Summable f ↔ Summable (fun ℓ : ℕ ↦ ∑ m, f ⟨ℓ, m⟩) := by
  constructor
  · intro h
    refine (Summable.sigma h).congr fun ℓ ↦ ?_
    exact tsum_fintype (fun m ↦ f ⟨ℓ, m⟩)
  · intro h
    refine summable_of_sum_le (c := ∑' ℓ : ℕ, ∑ m, f ⟨ℓ, m⟩) (fun idx ↦ hf idx) fun F ↦ ?_
    let S : Finset ℕ := F.image Sigma.fst
    have hsub : F ⊆ S.sigma fun _ ↦ Finset.univ := fun idx hidx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_image, Finset.mem_univ, and_true, S]
      exact ⟨idx, hidx, rfl⟩
    calc ∑ idx ∈ F, f idx
        ≤ ∑ idx ∈ S.sigma (fun _ ↦ Finset.univ), f idx :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun idx _ _ ↦ hf idx
      _ = ∑ ℓ ∈ S, ∑ m, f ⟨ℓ, m⟩ := Finset.sum_sigma _ _ _
      _ ≤ ∑' ℓ : ℕ, ∑ m, f ⟨ℓ, m⟩ :=
          h.sum_le_tsum S fun ℓ _ ↦ Finset.sum_nonneg fun m _ ↦ hf _

private lemma tsum_eq_tsum_degree {d : ℕ} (f : SphereHarmonicIdx d → ℝ)
    (hf : Summable f) :
    ∑' idx : SphereHarmonicIdx d, f idx = ∑' ℓ : ℕ, ∑ m, f ⟨ℓ, m⟩ := by
  rw [hf.tsum_sigma' (fun ℓ ↦ (hasSum_fintype (fun m ↦ f ⟨ℓ, m⟩)).summable)]
  refine tsum_congr fun ℓ ↦ tsum_fintype _

private lemma degree_rot_le_two_mul {d ℓ : ℕ} (s : ℝ) (i j : Fin (d + 1))
    (ξ : SphereHarmonicIdx d → ℂ) :
    ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2 ≤
      2 * ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖ξ ⟨ℓ, m⟩‖ ^ 2 := by
  let w : ℝ := (1 + sphereEigenvalue d ℓ) ^ s
  have hw_nn : 0 ≤ w := Real.rpow_nonneg (by linarith [sphereEigenvalue_nonneg d ℓ]) s
  have h1 : ∀ m, (sphereWeight d ⟨ℓ, m⟩) ^ s = w := fun _ ↦ rfl
  have h2 : ∀ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) = w * (1 + sphereEigenvalue d ℓ) := fun m ↦ by
    rw [Real.rpow_add (sphereWeight_pos d ⟨ℓ, m⟩), Real.rpow_one]
    rfl
  have hle1 : ∑ m, ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2 ≤
      ∑ b : Fin (d + 1), ∑ m, ‖sphereRotCoeff d i b ξ ⟨ℓ, m⟩‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : Fin (d + 1) ↦ ∑ m, ‖sphereRotCoeff d i b ξ ⟨ℓ, m⟩‖ ^ 2)
      (fun b _ ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hle2 : ∑ b : Fin (d + 1), ∑ m, ‖sphereRotCoeff d i b ξ ⟨ℓ, m⟩‖ ^ 2 ≤
      ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), ∑ m, ‖sphereRotCoeff d a b ξ ⟨ℓ, m⟩‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun a : Fin (d + 1) ↦ ∑ b : Fin (d + 1), ∑ m, ‖sphereRotCoeff d a b ξ ⟨ℓ, m⟩‖ ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hle_sum := hle1.trans hle2
  calc ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2
      = w * ∑ m, ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2 := by
        simp_rw [h1, Finset.mul_sum]
    _ ≤ w * (2 * sphereEigenvalue d ℓ * ∑ m, ‖ξ ⟨ℓ, m⟩‖ ^ 2) := by
        rw [← sum_norm_sq_sphereRotCoeff_degree d ℓ ξ]
        exact mul_le_mul_of_nonneg_left hle_sum hw_nn
    _ ≤ 2 * (w * (1 + sphereEigenvalue d ℓ) * ∑ m, ‖ξ ⟨ℓ, m⟩‖ ^ 2) := by
        have hsum_nn : 0 ≤ ∑ m, ‖ξ ⟨ℓ, m⟩‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith
    _ = 2 * ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖ξ ⟨ℓ, m⟩‖ ^ 2 := by
        simp_rw [h2, Finset.mul_sum]

private lemma degree_weight_add_one_eq {d ℓ : ℕ} (s : ℝ) (ξ : SphereHarmonicIdx d → ℂ) :
    (∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖ξ ⟨ℓ, m⟩‖ ^ 2) +
    (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2 =
    ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖ξ ⟨ℓ, m⟩‖ ^ 2 := by
  let w : ℝ := (1 + sphereEigenvalue d ℓ) ^ s
  have h1 : ∀ m, (sphereWeight d ⟨ℓ, m⟩) ^ s = w := fun _ ↦ rfl
  have h2 : ∀ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) = w * (1 + sphereEigenvalue d ℓ) := fun m ↦ by
    rw [Real.rpow_add (sphereWeight_pos d ⟨ℓ, m⟩), Real.rpow_one]
    rfl
  simp_rw [h1, h2, ← Finset.mul_sum, sum_norm_sq_sphereRotCoeff_degree d ℓ ξ]
  ring

/-- Membership for `sphereRotCoeff` on `MemSphereHs d (s + 1)`. -/
theorem memSphereHs_sphereRotCoeff {d : ℕ} {s : ℝ} {ξ : SphereHarmonicIdx d → ℂ}
    (hξ : MemSphereHs d (s + 1) ξ) (i j : Fin (d + 1)) :
    MemSphereHs d s (sphereRotCoeff d i j ξ) := by
  rw [memSphereHs_def] at hξ ⊢
  have hnn : ∀ idx, 0 ≤ (sphereWeight d idx) ^ s * ‖sphereRotCoeff d i j ξ idx‖ ^ 2 := fun idx ↦
    mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _)
  rw [summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ s * ‖sphereRotCoeff d i j ξ idx‖ ^ 2)
    hnn]
  have hξ_deg : Summable fun ℓ : ℕ ↦ ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖ξ ⟨ℓ, m⟩‖ ^ 2 :=
    (summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ (s + 1) * ‖ξ idx‖ ^ 2) (fun idx ↦
      mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _) (sq_nonneg _))).mp hξ
  exact Summable.of_nonneg_of_le (fun ℓ ↦ Finset.sum_nonneg fun m _ ↦ hnn _)
    (fun ℓ ↦ degree_rot_le_two_mul s i j ξ) (hξ_deg.mul_left 2)

/-- **Converse Casimir regularity criterion**: if `ξ ∈ H^s(S^d)` and `L_{ij} ξ ∈ H^s(S^d)` for all
`i, j`, then `ξ ∈ H^{s+1}(S^d)`. -/
theorem memSphereHs_add_one_of_sphereRotCoeff {d : ℕ} {s : ℝ} {ξ : SphereHarmonicIdx d → ℂ}
    (hξ : MemSphereHs d s ξ)
    (hrot : ∀ i j : Fin (d + 1), MemSphereHs d s (sphereRotCoeff d i j ξ)) :
    MemSphereHs d (s + 1) ξ := by
  rw [memSphereHs_def] at hξ ⊢
  have hnn : ∀ idx, 0 ≤ (sphereWeight d idx) ^ (s + 1) * ‖ξ idx‖ ^ 2 := fun idx ↦
    mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _) (sq_nonneg _)
  rw [summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ (s + 1) * ‖ξ idx‖ ^ 2) hnn]
  have hξ_deg : Summable fun ℓ : ℕ ↦ ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖ξ ⟨ℓ, m⟩‖ ^ 2 :=
    (summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2) (fun idx ↦
      mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _))).mp hξ
  have hrot_deg : ∀ i j : Fin (d + 1),
      Summable fun ℓ : ℕ ↦ ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s *
        ‖sphereRotCoeff d i j ξ ⟨ℓ, m⟩‖ ^ 2 := fun i j ↦
    (summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ s * ‖sphereRotCoeff d i j ξ idx‖ ^ 2)
      (fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _))).mp
      (hrot i j)
  have hsum_deg :=
    hξ_deg.add
      ((summable_sum (s := Finset.univ) fun i _ ↦
        summable_sum (s := Finset.univ) fun j _ ↦ hrot_deg i j).mul_left (1 / 2))
  exact hsum_deg.congr fun ℓ ↦ degree_weight_add_one_eq s ξ

/-- Continuous `ℂ`-linear spherical rotation operator
`L_{ij} : SphereHs d (s + 1) →L[ℂ] SphereHs d s`. -/
def sphereRotL (d : ℕ) (s : ℝ) (i j : Fin (d + 1)) :
    SphereHs d (s + 1) →L[ℂ] SphereHs d s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨sphereRotCoeff d i j u.coeff, memSphereHs_sphereRotCoeff u.mem i j⟩
      map_add' := fun u v ↦ SphereHs.ext (sphereRotCoeff_add d i j u.coeff v.coeff)
      map_smul' := fun c u ↦ SphereHs.ext (sphereRotCoeff_smul d i j c u.coeff) }
    (Real.sqrt 2)
    fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      change ‖(⟨sphereRotCoeff d i j u.coeff, memSphereHs_sphereRotCoeff u.mem i j⟩ :
        SphereHs d s)‖ ^ 2 ≤ 2 * ‖u‖ ^ 2
      rw [SphereHs.norm_sq_eq_tsum, SphereHs.norm_sq_eq_tsum,
        tsum_eq_tsum_degree _ (memSphereHs_sphereRotCoeff u.mem i j),
        tsum_eq_tsum_degree _ u.mem, ← tsum_mul_left]
      have h1 : Summable fun ℓ : ℕ ↦
          ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 :=
        (summable_degree_iff
          (fun idx ↦ (sphereWeight d idx) ^ s * ‖sphereRotCoeff d i j u.coeff idx‖ ^ 2)
          (fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _))).mp
          (memSphereHs_sphereRotCoeff u.mem i j)
      have h2 : Summable fun ℓ : ℕ ↦
          2 * ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖u.coeff ⟨ℓ, m⟩‖ ^ 2 :=
        ((summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ (s + 1) * ‖u.coeff idx‖ ^ 2)
          (fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _)
            (sq_nonneg _))).mp u.mem).mul_left 2
      exact h1.tsum_le_tsum (fun ℓ ↦ degree_rot_le_two_mul s i j u.coeff) h2

@[simp]
theorem coeff_sphereRotL (d : ℕ) (s : ℝ) (i j : Fin (d + 1)) (u : SphereHs d (s + 1))
    (idx : SphereHarmonicIdx d) :
    (sphereRotL d s i j u).coeff idx = sphereRotCoeff d i j u.coeff idx := by
  rfl

theorem sphereRotL_inclCLM (d : ℕ) {s t : ℝ} (hst : s ≤ t) (i j : Fin (d + 1))
    (u : SphereHs d (t + 1)) :
    sphereRotL d s i j (SphereHs.inclCLM d (by linarith) u) =
      SphereHs.inclCLM d hst (sphereRotL d t i j u) := by
  ext idx
  simp [sphereRotCoeff_apply]

/-- **Exact Casimir norm identity on `SphereHs`**:
`‖u‖_{H^{s+1}}² = ‖u‖_{H^s}² + (1/2) ∑_{i,j} ‖L_{ij} u‖_{H^s}²`. -/
theorem norm_sq_add_one_eq_norm_sq_add_half_sum_rot (d : ℕ) (s : ℝ)
    (u : SphereHs d (s + 1)) :
    ‖u‖ ^ 2 =
      ‖SphereHs.inclCLM d (by linarith : s ≤ s + 1) u‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ‖sphereRotL d s i j u‖ ^ 2 := by
  rw [SphereHs.norm_sq_eq_tsum, SphereHs.norm_sq_eq_tsum,
    tsum_eq_tsum_degree _ u.mem,
    tsum_eq_tsum_degree _ (SphereHs.inclCLM d (by linarith : s ≤ s + 1) u).mem]
  have hrot_norm : ∀ i j : Fin (d + 1),
      ‖sphereRotL d s i j u‖ ^ 2 =
        ∑' ℓ : ℕ, ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s *
          ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 := fun i j ↦ by
    rw [SphereHs.norm_sq_eq_tsum, tsum_eq_tsum_degree _ (sphereRotL d s i j u).mem]
    rfl
  simp_rw [hrot_norm, SphereHs.coeff_inclCLM_apply]
  have hrot_deg : ∀ i j : Fin (d + 1),
      Summable fun ℓ : ℕ ↦ ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s *
        ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 := fun i j ↦
    (summable_degree_iff
      (fun idx ↦ (sphereWeight d idx) ^ s * ‖sphereRotCoeff d i j u.coeff idx‖ ^ 2)
      (fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _))).mp
      (sphereRotL d s i j u).mem
  have hξ_deg : Summable fun ℓ : ℕ ↦ ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖u.coeff ⟨ℓ, m⟩‖ ^ 2 :=
    (summable_degree_iff (fun idx ↦ (sphereWeight d idx) ^ s * ‖u.coeff idx‖ ^ 2)
      (fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _))).mp
      (SphereHs.memSphereHs_mono (by linarith : s ≤ s + 1) u.mem)
  have hsum_ij : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      ∑' ℓ : ℕ, ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 =
      ∑' ℓ : ℕ, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 := by
    have hinner : ∀ i : Fin (d + 1),
        ∑ j : Fin (d + 1),
          ∑' ℓ : ℕ, ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 =
        ∑' ℓ : ℕ, ∑ j : Fin (d + 1),
          ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ s * ‖sphereRotCoeff d i j u.coeff ⟨ℓ, m⟩‖ ^ 2 := fun i ↦
      (Summable.tsum_finsetSum fun j _ ↦ hrot_deg i j).symm
    simp_rw [hinner]
    exact (Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hrot_deg i j).symm
  rw [hsum_ij, ← tsum_mul_left,
    ← Summable.tsum_add hξ_deg
      ((summable_sum fun i _ ↦ summable_sum fun j _ ↦ hrot_deg i j).mul_left (1 / 2))]
  exact (tsum_congr fun ℓ ↦ degree_weight_add_one_eq s u.coeff).symm

end SphereRotation

end PaperLib.SphereSobolev

end

end
