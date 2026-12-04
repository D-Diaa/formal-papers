module

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import PaperLib.NumericalAnalysis.SphericalDesign.ValleePoussin

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Givens Rotations, Coordinate-Pair Factorization, and Local Spherical Alignment

This module develops planar Givens rotations on $\mathbb{R}^{d+1}$, the canonical enumeration of
all $\binom{d+1}{2} = d(d+1)/2$ strictly ordered coordinate pairs, their iterated orthogonal
product `PaperLib.Quadrature.givensProd`, trigonometric-polynomial slice invariance along
single-angle updates, and a quantitative local alignment theorem on $S^d$ under standard Lean
axioms:

1. **Planar Givens rotations**: `PaperLib.Quadrature.givensRotation`, coordinate evaluation lemmas,
   composition and inverse laws, joint continuity, and perturbation bound
   $\|R_{a,b}(\theta) v - v\| \le |\theta| \|v\|$.
2. **Canonical pair enumeration and product rotations**: `PaperLib.Quadrature.givensCount`,
   `PaperLib.Quadrature.givensPairs`, `PaperLib.Quadrature.givensPartialProd`,
   `PaperLib.Quadrature.givensProd`, and single-coordinate update factorization preserving
   `Complex.IsTrigPolyDegLE m` for multivariate polynomials of total degree at most $m$.
3. **Local spherical alignment**: `PaperLib.Quadrature.givensProd_eq_of_sphericalDist_le` and
   `PaperLib.Quadrature.exists_givensProd_eq_of_sphericalDist_le` for $d \ge 1$, together with a
   $d = 0$ sharpness witness (`PaperLib.Quadrature.not_exists_givensProd_eq_dim_zero`) and a
   concrete $d = 1$ coordinate-rotation check (`PaperLib.Quadrature.givensProd_dim_one_basis`).

## Main definitions

* `PaperLib.Quadrature.givensRotation`: planar Givens rotation in the `(a, b)`-plane of `ℝ^(d+1)`.
* `PaperLib.Quadrature.givensCount`, `PaperLib.Quadrature.givensPairs`: canonical count
  `d(d+1)/2` and bijection onto strictly ordered coordinate pairs `{(a, b) | a < b}`.
* `PaperLib.Quadrature.givensPartialProd`, `PaperLib.Quadrature.givensProd`: prefix and full
  ordered products of planar Givens rotations.

## Main results

* `PaperLib.Quadrature.givensRotation_apply_left`,
  `PaperLib.Quadrature.givensRotation_apply_right`,
  `PaperLib.Quadrature.givensRotation_apply_of_ne`, `PaperLib.Quadrature.givensRotation_zero`,
  `PaperLib.Quadrature.givensRotation_symm`, `PaperLib.Quadrature.givensRotation_add`,
  `PaperLib.Quadrature.continuous_givensRotation`,
  `PaperLib.Quadrature.norm_givensRotation_sub_self_le`: coordinate evaluation, algebraic laws,
  continuity, and perturbation estimate `‖R_{a,b}(θ)v - v‖ ≤ |θ|‖v‖`.
* `PaperLib.Quadrature.card_orderedPairs_eq_givensCount`,
  `PaperLib.Quadrature.continuous_givensProd`, `PaperLib.Quadrature.exists_givensProd_update_eq`,
  `PaperLib.Quadrature.isTrigPolyDegLE_eval_givensProd_update`,
  `PaperLib.Quadrature.isTrigPolyDegLE_sphereEval_givensProd_update`: pair enumeration,
  single-coordinate slice factorization, and trigonometric degree invariance.
* `PaperLib.Quadrature.givensProd_eq_of_sphericalDist_le`,
  `PaperLib.Quadrature.exists_givensProd_eq_of_sphericalDist_le`,
  `PaperLib.Quadrature.givensProd_dim_one_basis`,
  `PaperLib.Quadrature.not_exists_givensProd_eq_dim_zero`: quantitative local alignment on `S^d`
  for `d ≥ 1` and `d = 0, 1` witnesses.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, Johns Hopkins University Press (2012),
  doi:10.56021/9781421407944.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM (1997),
  doi:10.1137/1.9780898719574, ISBN 978-0-89871-361-9.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer Monographs in Mathematics, Springer (2013), doi:10.1007/978-1-4614-6660-4.
* A. D. George and M. T. Heath, *Solution of sparse linear least squares problems using Givens
  rotations*, Linear Algebra Appl. **34** (1980), 69–83, doi:10.1016/0024-3795(80)90159-7.
* D. Bindel, J. W. Demmel, W. Kahan, and O. Marques, *On computing Givens rotations reliably and
  efficiently*, ACM Trans. Math. Softw. **28** (2002), 206–238, doi:10.1145/567806.567809.

## Tags

Givens rotation, orthogonal group, spherical geometry, local alignment, trigonometric polynomial
-/

public section

noncomputable section

open Finset Metric MvPolynomial Quadrature TauCeti
open scoped RealInnerProductSpace

namespace PaperLib.Quadrature

/-! ### 1. Planar Givens Rotations -/

private lemma sum_eq_add_add_erase {d : ℕ} {a b : Fin (d + 1)} (hab : a ≠ b)
    (f : Fin (d + 1) → ℝ) :
    (∑ i : Fin (d + 1), f i) =
      f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
  have hb_mem : b ∈ Finset.univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  have h1 := add_sum_erase Finset.univ f (mem_univ a)
  have h2 := add_sum_erase (Finset.univ.erase a) f hb_mem
  linarith

private lemma piLp_finset_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PiLp.add_apply, ih]

/-- Planar Givens rotation in the $(a, b)$-plane of $\mathbb{R}^{d+1}$ by angle $\theta$. -/
def givensRotation (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun v := WithLp.toLp 2 fun i ↦
    if i = a then Real.cos θ * v a - Real.sin θ * v b
    else if i = b then Real.sin θ * v a + Real.cos θ * v b
    else v i
  invFun v := WithLp.toLp 2 fun i ↦
    if i = a then Real.cos θ * v a + Real.sin θ * v b
    else if i = b then -Real.sin θ * v a + Real.cos θ * v b
    else v i
  left_inv v := by
    ext i
    change (if i = a then _ else if i = b then _ else _) = v i
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, hab.symm]
      linear_combination (v i) * Real.cos_sq_add_sin_sq θ
    · by_cases hib : i = b
      · subst hib
        simp only [hia, ↓reduceIte]
        linear_combination (v i) * Real.cos_sq_add_sin_sq θ
      · simp [hia, hib]
  right_inv v := by
    ext i
    change (if i = a then _ else if i = b then _ else _) = v i
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, hab.symm]
      linear_combination (v i) * Real.cos_sq_add_sin_sq θ
    · by_cases hib : i = b
      · subst hib
        simp only [hia, ↓reduceIte]
        linear_combination (v i) * Real.cos_sq_add_sin_sq θ
      · simp [hia, hib]
  map_add' u v := by
    ext i
    change (if i = a then _ else if i = b then _ else _) = _
    by_cases hia : i = a
    · subst hia; simp only [↓reduceIte, PiLp.add_apply]; ring
    · by_cases hib : i = b
      · subst hib; simp only [hia, ↓reduceIte, PiLp.add_apply]; ring
      · simp [hia, hib]
  map_smul' c v := by
    ext i
    change (if i = a then _ else if i = b then _ else _) = _
    by_cases hia : i = a
    · subst hia; simp only [↓reduceIte, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
    · by_cases hib : i = b
      · subst hib
        simp only [hia, ↓reduceIte, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring
      · simp [hia, hib]
  norm_map' v := by
    change ‖WithLp.toLp 2 (fun i : Fin (d + 1) ↦
      if i = a then Real.cos θ * v a - Real.sin θ * v b
      else if i = b then Real.sin θ * v a + Real.cos θ * v b
      else v i)‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [sum_eq_add_add_erase hab, sum_eq_add_add_erase hab (fun i ↦ v i ^ 2)]
    change ((if a = a then _ else _) ^ 2 + (if b = a then _ else _) ^ 2 +
      ∑ i ∈ (Finset.univ.erase a).erase b, (if i = a then _ else _) ^ 2) = _
    simp only [↓reduceIte, hab.symm]
    have hrest :
        (∑ i ∈ (Finset.univ.erase a).erase b,
          (if i = a then Real.cos θ * v a - Real.sin θ * v b
           else if i = b then Real.sin θ * v a + Real.cos θ * v b
           else v i) ^ 2) =
        ∑ i ∈ (Finset.univ.erase a).erase b, v i ^ 2 := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hib : i ≠ b := (mem_erase.mp hi).1
      have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [hia, hib]
    rw [hrest]
    have hpair :
        (Real.cos θ * v a - Real.sin θ * v b) ^ 2 +
          (Real.sin θ * v a + Real.cos θ * v b) ^ 2 =
        v a ^ 2 + v b ^ 2 := by
      linear_combination (v a ^ 2 + v b ^ 2) * Real.cos_sq_add_sin_sq θ
    linarith

/-- Coordinate formula for `PaperLib.Quadrature.givensRotation`. -/
theorem givensRotation_apply (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    givensRotation d a b hab θ v i =
      if i = a then Real.cos θ * v a - Real.sin θ * v b
      else if i = b then Real.sin θ * v a + Real.cos θ * v b
      else v i := by
  rfl

/-- Evaluation of `PaperLib.Quadrature.givensRotation` on the first rotated coordinate `a`. -/
@[simp, grind =]
theorem givensRotation_apply_left (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    givensRotation d a b hab θ v a = Real.cos θ * v a - Real.sin θ * v b := by
  simp [givensRotation_apply]

/-- Evaluation of `PaperLib.Quadrature.givensRotation` on the second rotated coordinate `b`. -/
@[simp, grind =]
theorem givensRotation_apply_right (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    givensRotation d a b hab θ v b = Real.sin θ * v a + Real.cos θ * v b := by
  simp [givensRotation_apply, hab.symm]

/-- Evaluation of `PaperLib.Quadrature.givensRotation` on coordinates other than `a` and `b`. -/
@[simp, grind =]
theorem givensRotation_apply_of_ne {d : ℕ} {a b i : Fin (d + 1)} (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (θ : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    givensRotation d a b hab θ v i = v i := by
  simp [givensRotation_apply, hia, hib]

/-- At angle `0`, `PaperLib.Quadrature.givensRotation` is the identity isometry. -/
@[simp, grind =]
theorem givensRotation_zero (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) :
    givensRotation d a b hab 0 = LinearIsometryEquiv.refl ℝ _ := by
  ext v i
  by_cases hia : i = a
  · subst hia; simp
  · by_cases hib : i = b
    · subst hib; simp
    · simp [hia, hib]

/-- The inverse of `PaperLib.Quadrature.givensRotation` at angle $\theta$ is the rotation at
$-\theta$. -/
@[simp, grind =]
theorem givensRotation_symm (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ : ℝ) :
    (givensRotation d a b hab θ).symm = givensRotation d a b hab (-θ) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  by_cases hia : i = a
  · subst hia
    simp only [givensRotation_apply_left, givensRotation_apply_right,
      Real.cos_neg, Real.sin_neg]
    linear_combination -(v i) * Real.cos_sq_add_sin_sq θ
  · by_cases hib : i = b
    · subst hib
      simp only [givensRotation_apply_right, givensRotation_apply_left,
        Real.cos_neg, Real.sin_neg]
      linear_combination -(v i) * Real.cos_sq_add_sin_sq θ
    · simp [hia, hib]

/-- Angle additivity of `PaperLib.Quadrature.givensRotation` within the same coordinate plane. -/
theorem givensRotation_add (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ₁ θ₂ : ℝ) :
    givensRotation d a b hab (θ₁ + θ₂) =
      (givensRotation d a b hab θ₁).trans (givensRotation d a b hab θ₂) := by
  ext v i
  simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply]
  by_cases hia : i = a
  · subst hia
    simp only [givensRotation_apply_left, givensRotation_apply_right,
      Real.cos_add, Real.sin_add]
    ring
  · by_cases hib : i = b
    · subst hib
      simp only [givensRotation_apply_right, givensRotation_apply_left,
        Real.cos_add, Real.sin_add]
      ring
    · simp [hia, hib]

/-- Joint continuity of $(\theta, v) \mapsto \mathrm{givensRotation}\;d\;a\;b\;\theta\;v$. -/
theorem continuous_givensRotation (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
      givensRotation d a b hab p.1 p.2) := by
  change Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
    WithLp.toLp 2 fun i ↦
      if i = a then Real.cos p.1 * p.2 a - Real.sin p.1 * p.2 b
      else if i = b then Real.sin p.1 * p.2 a + Real.cos p.1 * p.2 b
      else p.2 i)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hca : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ p.2 a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) a).comp continuous_snd
  have hcb : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ p.2 b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) b).comp continuous_snd
  have hci : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i).comp continuous_snd
  by_cases hia : i = a
  · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        if i = a then Real.cos p.1 * p.2 a - Real.sin p.1 * p.2 b
        else if i = b then Real.sin p.1 * p.2 a + Real.cos p.1 * p.2 b else p.2 i) =
        fun p ↦ Real.cos p.1 * p.2 a - Real.sin p.1 * p.2 b :=
      funext fun p ↦ ite_eq_left_iff.mpr fun h ↦ absurd hia h
    rw [hfun]
    exact ((Real.continuous_cos.comp continuous_fst).mul hca).sub
      ((Real.continuous_sin.comp continuous_fst).mul hcb)
  · by_cases hib : i = b
    · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
          if i = a then Real.cos p.1 * p.2 a - Real.sin p.1 * p.2 b
          else if i = b then Real.sin p.1 * p.2 a + Real.cos p.1 * p.2 b else p.2 i) =
          fun p ↦ Real.sin p.1 * p.2 a + Real.cos p.1 * p.2 b :=
        funext fun p ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_left_iff.mpr fun h ↦ absurd hib h]
      rw [hfun]
      exact ((Real.continuous_sin.comp continuous_fst).mul hca).add
        ((Real.continuous_cos.comp continuous_fst).mul hcb)
    · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
          if i = a then Real.cos p.1 * p.2 a - Real.sin p.1 * p.2 b
          else if i = b then Real.sin p.1 * p.2 a + Real.cos p.1 * p.2 b else p.2 i) =
          fun p ↦ p.2 i :=
        funext fun p ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_right_iff.mpr fun h ↦ absurd h hib]
      rw [hfun]
      exact hci

/-- Perturbation bound $\|R_{a,b}(\theta) v - v\| \le |\theta| \|v\|$. -/
theorem norm_givensRotation_sub_self_le (d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖givensRotation d a b hab θ v - v‖ ≤ |θ| * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
    EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [sum_eq_add_add_erase hab]
  simp only [givensRotation_apply_left, givensRotation_apply_right]
  have hrest :
      (∑ i ∈ (Finset.univ.erase a).erase b,
        (givensRotation d a b hab θ v i - v i) ^ 2) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have hib : i ≠ b := (mem_erase.mp hi).1
    have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
    simp [hia, hib]
  rw [hrest, add_zero]
  have hsq :
      ((Real.cos θ * v a - Real.sin θ * v b) - v a) ^ 2 +
        ((Real.sin θ * v a + Real.cos θ * v b) - v b) ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 * (v a ^ 2 + v b ^ 2) := by
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hs := Real.sin_sq_eq_half_sub (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hs
      linarith
    have hsin2 : Real.sin θ ^ 2 + (Real.cos θ - 1) ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      linarith
    linear_combination (v a ^ 2 + v b ^ 2) * hsin2
  have hsin_le : 4 * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
    rw [sq_abs, sq_abs] at hs
    linarith
  have hsum_pair : v a ^ 2 + v b ^ 2 ≤ ∑ i : Fin (d + 1), v i ^ 2 := by
    rw [sum_eq_add_add_erase hab (fun i ↦ v i ^ 2)]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : 4 * Real.sin (θ / 2) ^ 2 * (v a ^ 2 + v b ^ 2) ≤ θ ^ 2 * (v a ^ 2 + v b ^ 2) :=
    mul_le_mul_of_nonneg_right hsin_le (by positivity)
  have h2 : θ ^ 2 * (v a ^ 2 + v b ^ 2) ≤ θ ^ 2 * ∑ i : Fin (d + 1), v i ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_pair (sq_nonneg θ)
  rw [hsq]
  exact h1.trans h2

/-! ### 2. Canonical Ordered-Pair Enumeration and Product Rotations -/

/-- Number $d(d+1)/2$ of strictly ordered coordinate pairs in $\mathrm{Fin}\,(d + 1)$. -/
def givensCount (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Defining formula for `PaperLib.Quadrature.givensCount`. -/
theorem givensCount_def (d : ℕ) : givensCount d = d * (d + 1) / 2 := by rfl

@[simp, grind =]
theorem givensCount_zero : givensCount 0 = 0 := by rfl

/-- At $d = 1$, `PaperLib.Quadrature.givensCount 1 = 1`. -/
@[simp, grind =]
theorem givensCount_one : givensCount 1 = 1 := by rfl

/-- Recurrence `givensCount (d + 1) = givensCount d + (d + 1)`. -/
theorem givensCount_succ (d : ℕ) : givensCount (d + 1) = givensCount d + (d + 1) := by
  rw [givensCount_def, givensCount_def]
  have heven : 2 ∣ d * (d + 1) := by
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (d + 1), ?_⟩
      rw [hk]; ring
    · refine ⟨d * (k + 1), ?_⟩
      rw [hk]; ring
  obtain ⟨q, hq⟩ := heven
  have hq' : (d + 1) * (d + 1 + 1) = 2 * (q + (d + 1)) := by
    linear_combination hq
  rw [hq, hq', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]

/-- For $d \ge 1$, there is at least one ordered coordinate pair. -/
theorem one_le_givensCount {d : ℕ} (hd : 1 ≤ d) : 1 ≤ givensCount d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [givensCount_succ]
  omega

private def givensStepEquiv (d : ℕ) :
    { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 } ⊕ Fin (d + 1) ≃
      { p : Fin (d + 2) × Fin (d + 2) // p.1 < p.2 } where
  toFun
    | Sum.inl ⟨p, hp⟩ => ⟨(p.1.castSucc, p.2.castSucc), hp⟩
    | Sum.inr a => ⟨(a.castSucc, Fin.last (d + 1)), a.isLt⟩
  invFun p :=
    if hb : p.1.2.1 < d + 1 then
      Sum.inl ⟨(⟨p.1.1.1, Nat.lt_trans p.2 hb⟩, ⟨p.1.2.1, hb⟩), p.2⟩
    else
      Sum.inr ⟨p.1.1.1, by
        have : p.1.2.1 < d + 2 := p.1.2.isLt
        have : p.1.1.1 < p.1.2.1 := p.2
        omega⟩
  left_inv
    | Sum.inl ⟨(a, b), hab⟩ => by
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta]
    | Sum.inr a => by
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, Fin.eta]
  right_inv p := by
    by_cases hb : p.1.2.1 < d + 1
    · simp only [hb, ↓reduceDIte]
      ext <;> simp
    · simp only [hb, ↓reduceDIte]
      have : p.1.2.1 < d + 2 := p.1.2.isLt
      have hlast : p.1.2.1 = d + 1 := by omega
      ext
      · simp
      · simp [hlast]

/-- Canonical bijection between `Fin (givensCount d)` and strictly ordered coordinate pairs
`{ p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 }`. -/
def givensPairs : (d : ℕ) → Fin (givensCount d) ≃
    { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 }
  | 0 =>
    { toFun := fun i ↦ Fin.elim0 (i.cast givensCount_zero)
      invFun := fun p ↦ absurd p.2 (by
        have h1 : p.1.1 = 0 := Fin.ext (by omega)
        have h2 : p.1.2 = 0 := Fin.ext (by omega)
        simp [h1, h2])
      left_inv := fun i ↦ Fin.elim0 (i.cast givensCount_zero)
      right_inv := fun p ↦ by
        exfalso
        have h1 : p.1.1 = 0 := Fin.ext (by omega)
        have h2 : p.1.2 = 0 := Fin.ext (by omega)
        exact absurd p.2 (by simp [h1, h2]) }
  | d + 1 =>
    (((Fin.castOrderIso (givensCount_succ d)).toEquiv.trans finSumFinEquiv.symm).trans
      (Equiv.sumCongr (givensPairs d) (Equiv.refl (Fin (d + 1))))).trans
      (givensStepEquiv d)

/-- Cardinality of strictly ordered pairs `{ p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 }` equals
`PaperLib.Quadrature.givensCount d`. -/
theorem card_orderedPairs_eq_givensCount (d : ℕ) :
    Fintype.card { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 } = givensCount d :=
  (Fintype.card_congr (givensPairs d).symm).trans (Fintype.card_fin (givensCount d))

/-- Cardinality of `{ p : Fin (d + 1) × Fin (d + 1) | p.1 < p.2 }` equals `givensCount d`. -/
theorem card_filter_lt_eq_givensCount (d : ℕ) :
    (Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2)).card =
      givensCount d := by
  simpa [Fintype.card_subtype] using card_orderedPairs_eq_givensCount d

/-- Prefix product of the first `m ≤ givensCount d` planar Givens rotations along
`PaperLib.Quadrature.givensPairs d`. -/
def givensPartialProd (d : ℕ) :
    (m : ℕ) → m ≤ givensCount d → (Fin (givensCount d) → ℝ) →
      (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
  | 0, _, _ => LinearIsometryEquiv.refl ℝ _
  | m + 1, hm, φ =>
    let r : Fin (givensCount d) := ⟨m, hm⟩
    (givensPartialProd d m (Nat.le_of_lt hm) φ).trans
      (givensRotation d (givensPairs d r).1.1 (givensPairs d r).1.2
        (givensPairs d r).2.ne (φ r))

/-- Base step of `PaperLib.Quadrature.givensPartialProd` at `m = 0`. -/
@[simp, grind =]
theorem givensPartialProd_zero (d : ℕ) (h0 : 0 ≤ givensCount d) (φ : Fin (givensCount d) → ℝ) :
    givensPartialProd d 0 h0 φ = LinearIsometryEquiv.refl ℝ _ := by
  rfl

/-- Recursive step of `PaperLib.Quadrature.givensPartialProd` at `m + 1`. -/
theorem givensPartialProd_succ (d m : ℕ) (hm : m + 1 ≤ givensCount d)
    (φ : Fin (givensCount d) → ℝ) :
    givensPartialProd d (m + 1) hm φ =
      (givensPartialProd d m (Nat.le_of_lt hm) φ).trans
        (givensRotation d (givensPairs d ⟨m, hm⟩).1.1 (givensPairs d ⟨m, hm⟩).1.2
          (givensPairs d ⟨m, hm⟩).2.ne (φ ⟨m, hm⟩)) := by
  rfl

private lemma givensPartialProd_congr {d m : ℕ} (hm : m ≤ givensCount d)
    {φ ψ : Fin (givensCount d) → ℝ}
    (h : ∀ r : Fin (givensCount d), r.1 < m → φ r = ψ r) :
    givensPartialProd d m hm φ = givensPartialProd d m hm ψ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [givensPartialProd_succ, givensPartialProd_succ,
      ih (Nat.le_of_lt hm) (fun r hr ↦ h r (Nat.lt_succ_of_lt hr)),
      h ⟨m, hm⟩ (Nat.lt_succ_self m)]

/-- Full ordered product of all `givensCount d` planar Givens rotations parametrized by
$\varphi : \mathrm{Fin}\,(\mathrm{givensCount}\;d) \to \mathbb{R}$. -/
def givensProd (d : ℕ) (φ : Fin (givensCount d) → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  givensPartialProd d (givensCount d) le_rfl φ

/-- Definitional unfolding of `PaperLib.Quadrature.givensProd`. -/
theorem givensProd_def (d : ℕ) (φ : Fin (givensCount d) → ℝ) :
    givensProd d φ = givensPartialProd d (givensCount d) le_rfl φ := by
  rfl

/-- At angle tuple `0`, `PaperLib.Quadrature.givensProd` reduces to the identity linear
isometry. -/
@[simp, grind =]
theorem givensProd_zero (d : ℕ) :
    givensProd d 0 = LinearIsometryEquiv.refl ℝ _ := by
  rw [givensProd_def]
  suffices ∀ (m : ℕ) (hm : m ≤ givensCount d),
      givensPartialProd d m hm 0 = LinearIsometryEquiv.refl ℝ _ from
    this (givensCount d) le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [givensPartialProd_succ, ih (Nat.le_of_lt hm)]
    simp

private lemma continuous_givensRotation_comp {X : Type*} [TopologicalSpace X]
    {d : ℕ} (a b : Fin (d + 1)) (hab : a ≠ b)
    {θ : X → ℝ} {v : X → EuclideanSpace ℝ (Fin (d + 1))}
    (hθ : Continuous θ) (hv : Continuous v) :
    Continuous (fun x ↦ givensRotation d a b hab (θ x) (v x)) := by
  change Continuous (fun x : X ↦
    WithLp.toLp 2 fun i ↦
      if i = a then Real.cos (θ x) * v x a - Real.sin (θ x) * v x b
      else if i = b then Real.sin (θ x) * v x a + Real.cos (θ x) * v x b
      else v x i)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hca : Continuous (fun x : X ↦ v x a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) a).comp hv
  have hcb : Continuous (fun x : X ↦ v x b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) b).comp hv
  have hci : Continuous (fun x : X ↦ v x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i).comp hv
  by_cases hia : i = a
  · have hfun : (fun x : X ↦
        if i = a then Real.cos (θ x) * v x a - Real.sin (θ x) * v x b
        else if i = b then Real.sin (θ x) * v x a + Real.cos (θ x) * v x b else v x i) =
        fun x ↦ Real.cos (θ x) * v x a - Real.sin (θ x) * v x b :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hia h
    rw [hfun]
    exact ((Real.continuous_cos.comp hθ).mul hca).sub ((Real.continuous_sin.comp hθ).mul hcb)
  · by_cases hib : i = b
    · have hfun : (fun x : X ↦
          if i = a then Real.cos (θ x) * v x a - Real.sin (θ x) * v x b
          else if i = b then Real.sin (θ x) * v x a + Real.cos (θ x) * v x b else v x i) =
          fun x ↦ Real.sin (θ x) * v x a + Real.cos (θ x) * v x b :=
        funext fun x ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_left_iff.mpr fun h ↦ absurd hib h]
      rw [hfun]
      exact ((Real.continuous_sin.comp hθ).mul hca).add ((Real.continuous_cos.comp hθ).mul hcb)
    · have hfun : (fun x : X ↦
          if i = a then Real.cos (θ x) * v x a - Real.sin (θ x) * v x b
          else if i = b then Real.sin (θ x) * v x a + Real.cos (θ x) * v x b else v x i) =
          fun x ↦ v x i :=
        funext fun x ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_right_iff.mpr fun h ↦ absurd h hib]
      rw [hfun]
      exact hci

private lemma continuous_givensPartialProd (d m : ℕ) (hm : m ≤ givensCount d) :
    Continuous (fun p : (Fin (givensCount d) → ℝ) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      givensPartialProd d m hm p.1 p.2) := by
  induction m with
  | zero =>
    simpa [givensPartialProd_zero] using continuous_snd
  | succ m ih =>
    let r : Fin (givensCount d) := ⟨m, hm⟩
    simp only [givensPartialProd_succ, LinearIsometryEquiv.trans_apply]
    exact continuous_givensRotation_comp
      (givensPairs d r).1.1 (givensPairs d r).1.2 (givensPairs d r).2.ne
      ((continuous_apply r).comp continuous_fst) (ih (Nat.le_of_lt hm))

/-- Joint continuity of $(\varphi, v) \mapsto \mathrm{givensProd}\;d\;\varphi\;v$. -/
theorem continuous_givensProd (d : ℕ) :
    Continuous (fun p : (Fin (givensCount d) → ℝ) × EuclideanSpace ℝ (Fin (d + 1)) ↦
      givensProd d p.1 p.2) := by
  simpa [givensProd_def] using continuous_givensPartialProd d (givensCount d) le_rfl

/-! ### 3. Slice Factorization and Trigonometric Degree Bound -/

private lemma exists_givensPartialProd_update_eq (d m : ℕ) (hm : m ≤ givensCount d)
    (φ : Fin (givensCount d) → ℝ) (r : Fin (givensCount d)) (hr : r.1 < m) :
    ∃ A B : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      ∀ t : ℝ,
        givensPartialProd d m hm (Function.update φ r t) =
          (B.trans (givensRotation d (givensPairs d r).1.1 (givensPairs d r).1.2
            (givensPairs d r).2.ne t)).trans A := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hrm : r.1 = m
    · have hr_eq : (⟨m, hm⟩ : Fin (givensCount d)) = r := Fin.ext hrm.symm
      refine ⟨LinearIsometryEquiv.refl ℝ _, givensPartialProd d m (Nat.le_of_lt hm) φ,
        fun t ↦ ?_⟩
      rw [givensPartialProd_succ, givensPartialProd_congr (Nat.le_of_lt hm) (fun q hq ↦ ?_),
        hr_eq, Function.update_self]
      · rfl
      · have hne : q ≠ r := Fin.ne_of_val_ne (by omega)
        exact Function.update_of_ne hne t φ
    · obtain ⟨A, B, hAB⟩ := ih (Nat.le_of_lt hm) (by omega)
      have hne : (⟨m, hm⟩ : Fin (givensCount d)) ≠ r := Fin.ne_of_val_ne (by dsimp; omega)
      let R_m := givensRotation d (givensPairs d ⟨m, hm⟩).1.1
        (givensPairs d ⟨m, hm⟩).1.2 (givensPairs d ⟨m, hm⟩).2.ne (φ ⟨m, hm⟩)
      refine ⟨A.trans R_m, B, fun t ↦ ?_⟩
      rw [givensPartialProd_succ, hAB t, Function.update_of_ne hne]
      rfl

/-- Slice factorization of `PaperLib.Quadrature.givensProd`: varying a single angle `r` factors
as $A \circ R_{a_r, b_r}(t) \circ B$ for fixed linear isometries $A, B$. -/
theorem exists_givensProd_update_eq (d : ℕ) (φ : Fin (givensCount d) → ℝ)
    (r : Fin (givensCount d)) :
    ∃ A B : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      ∀ t : ℝ,
        givensProd d (Function.update φ r t) =
          (B.trans (givensRotation d (givensPairs d r).1.1 (givensPairs d r).1.2
            (givensPairs d r).2.ne t)).trans A := by
  simpa [givensProd_def] using
    exists_givensPartialProd_update_eq d (givensCount d) le_rfl φ r r.2

/-- Single-coordinate slice trigger for multivariate polynomials: for any $P$ of total degree at
most $m$, $t \mapsto P(\mathrm{givensProd}\;d\;(\mathrm{update}\;\varphi\;r\;t)\;v)$ is a
trigonometric polynomial of degree at most $m$. -/
theorem isTrigPolyDegLE_eval_givensProd_update {d m : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.totalDegree ≤ m)
    (φ : Fin (givensCount d) → ℝ) (r : Fin (givensCount d))
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    Complex.IsTrigPolyDegLE m
      (fun t ↦ (MvPolynomial.eval
        (fun i ↦ givensProd d (Function.update φ r t) v i) P : ℂ)) := by
  obtain ⟨A, B, hAB⟩ := exists_givensProd_update_eq d φ r
  let a := (givensPairs d r).1.1
  let b := (givensPairs d r).1.2
  have hab : a ≠ b := (givensPairs d r).2.ne
  let u : EuclideanSpace ℝ (Fin (d + 1)) := B v
  let c : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i ↦ A (EuclideanSpace.single i 1) j
  let α : Fin (d + 1) → ℝ := fun i ↦ if i = a ∨ i = b then 0 else u i
  let β : Fin (d + 1) → ℝ := fun i ↦ if i = a then u a else if i = b then u b else 0
  let γ : Fin (d + 1) → ℝ := fun i ↦ if i = a then -u b else if i = b then u a else 0
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      z = ∑ i : Fin (d + 1), z i • EuclideanSpace.single i (1 : ℝ) := by
    intro z
    ext j
    rw [piLp_finset_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (mem_univ j) hj
  have hcoord : ∀ t : ℝ, ∀ j : Fin (d + 1),
      givensProd d (Function.update φ r t) v j =
        (∑ i : Fin (d + 1), c j i * α i) +
          (∑ i : Fin (d + 1), c j i * β i) * Real.cos t +
          (∑ i : Fin (d + 1), c j i * γ i) * Real.sin t := by
    intro t j
    rw [hAB t]
    simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply]
    change A (givensRotation d a b hab t u) j = _
    conv_lhs => rw [hdecomp (givensRotation d a b hab t u), map_sum]
    rw [piLp_finset_sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    change givensRotation d a b hab t u i * c j i =
      c j i * α i + c j i * β i * Real.cos t + c j i * γ i * Real.sin t
    by_cases hia : i = a
    · subst hia
      simp only [givensRotation_apply_left, α, β, γ, ↓reduceIte, true_or]
      ring
    · by_cases hib : i = b
      · subst hib
        simp only [givensRotation_apply_right, α, β, γ, hia, ↓reduceIte, or_true]
        ring
      · simp only [givensRotation_apply_of_ne hab hia hib, α, β, γ, hia, hib,
          or_self, ↓reduceIte]
        ring
  refine (isTrigPolyDegLE_eval_affine_cos_sin hP
    (fun j ↦ ∑ i : Fin (d + 1), c j i * α i)
    (fun j ↦ ∑ i : Fin (d + 1), c j i * β i)
    (fun j ↦ ∑ i : Fin (d + 1), c j i * γ i)).congr fun t ↦ ?_
  congr 1
  exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext (hcoord t)).symm

/-- Sphere-evaluation form of `PaperLib.Quadrature.isTrigPolyDegLE_eval_givensProd_update`. -/
theorem isTrigPolyDegLE_sphereEval_givensProd_update {d m : ℕ}
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.totalDegree ≤ m)
    (φ : Fin (givensCount d) → ℝ) (r : Fin (givensCount d)) (v : UnitSphere d) :
    Complex.IsTrigPolyDegLE m
      (fun t ↦ (sphereEval P ⟨givensProd d (Function.update φ r t) v.1,
        mem_sphere_zero_iff_norm.mpr <| by
          rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp v.2⟩ : ℂ)) := by
  simpa [sphereEval_apply] using isTrigPolyDegLE_eval_givensProd_update hP φ r v.1

/-! ### 4. Local Spherical Alignment Theorem -/

private lemma abs_arg_le_pi_div_two_mul_norm_sub_one {w : ℂ} (hw : ‖w‖ = 1) :
    |Complex.arg w| ≤ (Real.pi / 2) * ‖w - 1‖ := by
  have hcos : w.re = Real.cos (Complex.arg w) := by
    have h := Complex.norm_mul_cos_arg w
    rw [hw, one_mul] at h
    exact h.symm
  have hsin : w.im = Real.sin (Complex.arg w) := by
    have h := Complex.norm_mul_sin_arg w
    rw [hw, one_mul] at h
    exact h.symm
  have hnorm_sq : ‖w - 1‖ ^ 2 = (2 * |Real.sin (Complex.arg w / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero, hcos, hsin, mul_pow, sq_abs]
    have hhalf := Real.sin_sq_eq_half_sub (Complex.arg w / 2)
    rw [show 2 * (Complex.arg w / 2) = Complex.arg w by ring] at hhalf
    have hpyth := Real.sin_sq_add_cos_sq (Complex.arg w)
    linarith
  have hnorm_sub : ‖w - 1‖ = 2 * |Real.sin (Complex.arg w / 2)| := by
    have hle1 : ‖w - 1‖ ≤ 2 * |Real.sin (Complex.arg w / 2)| := by
      nlinarith [norm_nonneg (w - 1), abs_nonneg (Real.sin (Complex.arg w / 2))]
    have hle2 : 2 * |Real.sin (Complex.arg w / 2)| ≤ ‖w - 1‖ := by
      nlinarith [norm_nonneg (w - 1), abs_nonneg (Real.sin (Complex.arg w / 2))]
    exact le_antisymm hle1 hle2
  have hhalf_le : |Complex.arg w / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi w) two_pos.le
  have hj := Real.mul_abs_le_abs_sin hhalf_le
  rw [abs_div, abs_two] at hj
  rw [hnorm_sub]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2 : |Complex.arg w| / Real.pi ≤ |Real.sin (Complex.arg w / 2)| := by
    calc |Complex.arg w| / Real.pi
        = (2 / Real.pi) * (|Complex.arg w| / 2) := by ring
      _ ≤ |Real.sin (Complex.arg w / 2)| := hj
  have h3 := mul_le_mul_of_nonneg_left h2 hpi_pos.le
  have hcancel : Real.pi * (|Complex.arg w| / Real.pi) = |Complex.arg w| :=
    mul_div_cancel₀ _ hpi_pos.ne'
  linarith

private lemma givens_step_align {d : ℕ} (hd : 1 ≤ d)
    {x y u : EuclideanSpace ℝ (Fin (d + 1))} (hx_norm : ‖x‖ = 1) (hy_norm : ‖y‖ = 1)
    {k j : Fin (d + 1)} {a b : Fin (d + 1)} (hab : a ≠ b)
    (hp : (a = k ∧ b = j) ∨ (b = k ∧ a = j))
    (huj : u j = y j) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (huk_pos : 0 < sgn * u k) (huk_lb : (2 * ((d : ℝ) + 1))⁻¹ ≤ (u k) ^ 2)
    (hvk_lb : (2 * ((d : ℝ) + 1))⁻¹ ≤ (u k) ^ 2 + (u j) ^ 2 - (x j) ^ 2) :
    ∃ θ : ℝ,
      |θ| ≤ 3 * Real.pi * ((d : ℝ) + 1) * ‖x - y‖ ∧
      givensRotation d a b hab θ u j = x j ∧
      0 < sgn * givensRotation d a b hab θ u k ∧
      (2 * ((d : ℝ) + 1))⁻¹ ≤ (givensRotation d a b hab θ u k) ^ 2 := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set R0sq : ℝ := (u k) ^ 2 + (u j) ^ 2
  set vk : ℝ := sgn * Real.sqrt (R0sq - (x j) ^ 2)
  have hrad_pos : 0 < R0sq - (x j) ^ 2 := lt_of_lt_of_le (by positivity) hvk_lb
  have hvk_sq : vk ^ 2 = R0sq - (x j) ^ 2 := by
    dsimp only [vk]
    rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hrad_pos.le]
  have hvk_pos : 0 < sgn * vk := by
    dsimp only [vk]
    rw [← mul_assoc, ← sq, hsgn_sq, one_mul]
    exact Real.sqrt_pos.mpr hrad_pos
  let zu : ℂ := ⟨u a, u b⟩
  let zv : ℂ := ⟨if a = k then vk else x j, if a = k then x j else vk⟩
  have hzu_nsq : Complex.normSq zu = R0sq := by
    rw [Complex.normSq_apply]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zu, R0sq, sq, add_comm]
  have hzv_nsq : Complex.normSq zv = R0sq := by
    rw [Complex.normSq_apply]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [zv, ↓reduceIte, ← sq, hvk_sq]; ring
    · simp only [zv, hab, ↓reduceIte, ← sq, hvk_sq]; ring
  have hR0_pos : 0 < R0sq := by
    dsimp only [R0sq]
    have hpos1 : (0 : ℝ) < (2 * ((d : ℝ) + 1))⁻¹ := by positivity
    linarith [sq_nonneg (u j)]
  have hzu_pos : 0 < ‖zu‖ := by
    rw [Complex.norm_def]
    exact Real.sqrt_pos.mpr (by rw [hzu_nsq]; exact hR0_pos)
  have hzu_ne : zu ≠ 0 := norm_ne_zero_iff.mp hzu_pos.ne'
  have hnorm_eq : ‖zv‖ = ‖zu‖ := by
    rw [Complex.norm_def, Complex.norm_def, hzv_nsq, hzu_nsq]
  let w : ℂ := zv / zu
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_div, hnorm_eq, div_self hzu_pos.ne']
  set θ : ℝ := Complex.arg w
  have hexp_mul : Complex.exp ((θ : ℂ) * Complex.I) * zu = zv := by
    have hexp_w : Complex.exp ((θ : ℂ) * Complex.I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul] at h
      exact h
    rw [hexp_w, div_mul_cancel₀ zv hzu_ne]
  have hrot_re : givensRotation d a b hab θ u a = zv.re := by
    rw [givensRotation_apply_left]
    have hre := congrArg Complex.re hexp_mul
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre
    simpa [zu] using hre
  have hrot_im : givensRotation d a b hab θ u b = zv.im := by
    rw [givensRotation_apply_right]
    have him := congrArg Complex.im hexp_mul
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at him
    linarith
  have hrot_j : givensRotation d a b hab θ u j = x j := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hrot_im, zv]
    · simp [hrot_re, zv, hab]
  have hrot_k : givensRotation d a b hab θ u k = vk := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hrot_re, zv]
    · simp [hrot_im, zv, hab]
  refine ⟨θ, ?_, hrot_j, by rwa [hrot_k], by rwa [hrot_k, hvk_sq]⟩
  have harg := abs_arg_le_pi_div_two_mul_norm_sub_one hw_norm
  have hw_sub : ‖w - 1‖ = ‖zv - zu‖ / ‖zu‖ := by
    rw [show w - 1 = (zv - zu) / zu by dsimp only [w]; field_simp [hzu_ne], norm_div]
  have hdiff_nsq : ‖zv - zu‖ ^ 2 = (vk - u k) ^ 2 + (x j - y j) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq, ← sq]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [zv, zu, huj]
    · simp [zv, zu, hab, huj, add_comm]
  have hdiff_le : ‖zv - zu‖ ≤ |vk - u k| + |x j - y j| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hdiff_nsq]
    nlinarith [abs_nonneg (vk - u k), abs_nonneg (x j - y j), sq_abs (vk - u k),
      sq_abs (x j - y j)]
  have hcoord_le : ∀ i : Fin (d + 1), |x i - y i| ≤ ‖x - y‖ := fun i ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hxj_le : |x j| ≤ 1 := by
    simpa [Real.norm_eq_abs, hx_norm] using PiLp.norm_apply_le x j
  have hyj_le : |y j| ≤ 1 := by
    simpa [Real.norm_eq_abs, hy_norm] using PiLp.norm_apply_le y j
  have hsq_diff : |vk ^ 2 - (u k) ^ 2| ≤ 2 * ‖x - y‖ := by
    have heq : vk ^ 2 - (u k) ^ 2 = (y j - x j) * (y j + x j) := by
      rw [hvk_sq]; dsimp only [R0sq]; rw [huj]; ring
    rw [heq, abs_mul, abs_sub_comm (y j) (x j)]
    have hsum2 : |y j + x j| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul (hcoord_le j) hsum2 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hsqrt_pos : 0 < Real.sqrt (2 * ((d : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_d1_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr hd_pos
  have huk_abs_lb : (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ ≤ |u k| := by
    rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), inv_pow, Real.sq_sqrt (by positivity), sq_abs]
    exact huk_lb
  have hvk_abs_lb : (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ ≤ |vk| := by
    rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), inv_pow, Real.sq_sqrt (by positivity),
      sq_abs, hvk_sq]
    exact hvk_lb
  have hsum_abs : |vk + u k| = |vk| + |u k| := by
    have habs_sgn : ∀ t : ℝ, 0 < sgn * t → |t| = sgn * t := fun t ht ↦ by
      rcases hsgn with rfl | rfl
      · rw [one_mul] at ht ⊢; exact abs_of_pos ht
      · rw [neg_one_mul] at ht ⊢; exact abs_of_neg (by linarith)
    have h1 := habs_sgn vk hvk_pos
    have h2 := habs_sgn (u k) huk_pos
    have h3 := habs_sgn (vk + u k) (by linarith)
    linarith
  have hsqrt2_le : Real.sqrt (2 * ((d : ℝ) + 1)) ≤ 2 * Real.sqrt ((d : ℝ) + 1) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]
    linarith
  have hsum_lb : (Real.sqrt ((d : ℝ) + 1))⁻¹ ≤ |vk + u k| := by
    have hinv : (2 * Real.sqrt ((d : ℝ) + 1))⁻¹ ≤ (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ :=
      inv_anti₀ hsqrt_pos hsqrt2_le
    calc (Real.sqrt ((d : ℝ) + 1))⁻¹ = 2 * (2 * Real.sqrt ((d : ℝ) + 1))⁻¹ := by
          field_simp [hsqrt_d1_pos.ne']
      _ ≤ 2 * (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ := by linarith
      _ ≤ |vk| + |u k| := by linarith
      _ = |vk + u k| := hsum_abs.symm
  have hsum_pos : 0 < |vk + u k| := lt_of_lt_of_le (inv_pos.mpr hsqrt_d1_pos) hsum_lb
  have hvk_diff : |vk - u k| ≤ 2 * Real.sqrt ((d : ℝ) + 1) * ‖x - y‖ := by
    have hid : |vk - u k| * |vk + u k| = |vk ^ 2 - (u k) ^ 2| := by
      rw [← abs_mul]; congr 1; ring
    have hdiv : |vk - u k| = |vk ^ 2 - (u k) ^ 2| / |vk + u k| :=
      eq_div_of_mul_eq hsum_pos.ne' hid
    have hinv_sum : (|vk + u k|)⁻¹ ≤ Real.sqrt ((d : ℝ) + 1) :=
      (inv_anti₀ (inv_pos.mpr hsqrt_d1_pos) hsum_lb).trans_eq (inv_inv _)
    rw [hdiv, div_eq_mul_inv]
    calc |vk ^ 2 - (u k) ^ 2| * (|vk + u k|)⁻¹
        ≤ (2 * ‖x - y‖) * Real.sqrt ((d : ℝ) + 1) :=
          mul_le_mul hsq_diff hinv_sum (inv_nonneg.mpr hsum_pos.le) (by positivity)
      _ = 2 * Real.sqrt ((d : ℝ) + 1) * ‖x - y‖ := by ring
  have hone_le_sqrt : 1 ≤ Real.sqrt ((d : ℝ) + 1) := by
    rw [Real.le_sqrt' zero_lt_one]; linarith
  have hzv_zu_bound : ‖zv - zu‖ ≤ 3 * Real.sqrt ((d : ℝ) + 1) * ‖x - y‖ := by
    have h1 := hcoord_le j
    have h2 : ‖x - y‖ ≤ Real.sqrt ((d : ℝ) + 1) * ‖x - y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hone_le_sqrt
    linarith
  have hzu_lb : (2 * Real.sqrt ((d : ℝ) + 1))⁻¹ ≤ ‖zu‖ := by
    have hsq : |u k| ≤ ‖zu‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm, hzu_nsq]
      dsimp only [R0sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hinv : (2 * Real.sqrt ((d : ℝ) + 1))⁻¹ ≤ (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ :=
      inv_anti₀ hsqrt_pos hsqrt2_le
    exact hinv.trans (huk_abs_lb.trans hsq)
  have hw_sub_le : ‖w - 1‖ ≤ 6 * ((d : ℝ) + 1) * ‖x - y‖ := by
    rw [hw_sub, div_eq_mul_inv]
    have hinv_zu : ‖zu‖⁻¹ ≤ 2 * Real.sqrt ((d : ℝ) + 1) :=
      (inv_anti₀ (by positivity) hzu_lb).trans_eq (inv_inv _)
    calc ‖zv - zu‖ * ‖zu‖⁻¹
        ≤ (3 * Real.sqrt ((d : ℝ) + 1) * ‖x - y‖) * (2 * Real.sqrt ((d : ℝ) + 1)) :=
          mul_le_mul hzv_zu_bound hinv_zu (inv_nonneg.mpr hzu_pos.le) (by positivity)
      _ = 6 * (Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1)) * ‖x - y‖ := by ring
      _ = 6 * ((d : ℝ) + 1) * ‖x - y‖ := by rw [Real.mul_self_sqrt hd_pos.le]
  calc |θ| ≤ (Real.pi / 2) * ‖w - 1‖ := harg
    _ ≤ (Real.pi / 2) * (6 * ((d : ℝ) + 1) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hw_sub_le (by positivity)
    _ = 3 * Real.pi * ((d : ℝ) + 1) * ‖x - y‖ := by ring

private lemma givens_step_rad_lower {d : ℕ} (hd : 1 ≤ d)
    {x y u : EuclideanSpace ℝ (Fin (d + 1))} (hx_norm : ‖x‖ = 1) (hy_norm : ‖y‖ = 1)
    (hu_norm : ‖u‖ = 1) {k j : Fin (d + 1)} (hjk : j ≠ k) (huj : u j = y j)
    (S : Finset (Fin (d + 1))) (hkS : k ∉ S) (hjS : j ∉ S)
    (hS_sub : S ⊆ Finset.univ.erase k)
    (hu_eq : ∀ i : Fin (d + 1), i ≠ k → u i = if i ∈ S then x i else y i)
    (hyk_lb : ((d : ℝ) + 1)⁻¹ ≤ (y k) ^ 2)
    (hxy : ‖x - y‖ ≤ (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹) :
    (2 * ((d : ℝ) + 1))⁻¹ ≤ (u k) ^ 2 + (u j) ^ 2 - (x j) ^ 2 := by
  have hy1 : (y k) ^ 2 + ∑ i ∈ Finset.univ.erase k, (y i) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hy_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith [add_sum_erase Finset.univ (fun i ↦ y i ^ 2) (mem_univ k)]
  have hu1 : (u k) ^ 2 + ∑ i ∈ Finset.univ.erase k, (u i) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith [add_sum_erase Finset.univ (fun i ↦ u i ^ 2) (mem_univ k)]
  let S' : Finset (Fin (d + 1)) := insert j S
  have hS'_sub : S' ⊆ Finset.univ.erase k :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hjk, mem_univ j⟩, hS_sub⟩
  have hsum_u : ∑ i ∈ Finset.univ.erase k, (u i) ^ 2 =
      ∑ i ∈ S, (x i) ^ 2 + (y j) ^ 2 +
        ∑ i ∈ (Finset.univ.erase k) \ S', (y i) ^ 2 := by
    have hpart := sum_sdiff hS'_sub (f := fun i ↦ u i ^ 2)
    have hS'_sum : ∑ i ∈ S', (u i) ^ 2 = (u j) ^ 2 + ∑ i ∈ S, (u i) ^ 2 := sum_insert hjS
    have hS_x : ∑ i ∈ S, (u i) ^ 2 = ∑ i ∈ S, (x i) ^ 2 := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := fun h ↦ hkS (h ▸ hi)
      rw [hu_eq i hik, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hdiff_y : ∑ i ∈ (Finset.univ.erase k) \ S', (u i) ^ 2 =
        ∑ i ∈ (Finset.univ.erase k) \ S', (y i) ^ 2 := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_sdiff] at hi
      have hik : i ≠ k := (mem_erase.mp hi.1).1
      have hiS : i ∉ S := fun h ↦ hi.2 (mem_insert_of_mem h)
      rw [hu_eq i hik, ite_eq_right_iff.mpr fun h ↦ absurd h hiS]
    rw [← hpart, hS'_sum, hS_x, hdiff_y, huj]
    ring
  have hsum_y : ∑ i ∈ Finset.univ.erase k, (y i) ^ 2 =
      ∑ i ∈ (Finset.univ.erase k) \ S', (y i) ^ 2 + ∑ i ∈ S', (y i) ^ 2 :=
    (sum_sdiff hS'_sub (f := fun i ↦ y i ^ 2)).symm
  have hS'_y : ∑ i ∈ S', (y i) ^ 2 = (y j) ^ 2 + ∑ i ∈ S, (y i) ^ 2 := sum_insert hjS
  have hS'_x : ∑ i ∈ S', (x i) ^ 2 = (x j) ^ 2 + ∑ i ∈ S, (x i) ^ 2 := sum_insert hjS
  have hexact : (u k) ^ 2 + (u j) ^ 2 - (x j) ^ 2 =
      (y k) ^ 2 + ∑ i ∈ S', ((y i) ^ 2 - (x i) ^ 2) := by
    rw [sum_sub_distrib, hS'_y, hS'_x, huj]
    linarith
  have hterm_le : ∀ i : Fin (d + 1), |(y i) ^ 2 - (x i) ^ 2| ≤ 2 * ‖x - y‖ := fun i ↦ by
    have h1 : |x i - y i| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    have hxi : |x i| ≤ 1 := by
      simpa [Real.norm_eq_abs, hx_norm] using PiLp.norm_apply_le x i
    have hyi : |y i| ≤ 1 := by
      simpa [Real.norm_eq_abs, hy_norm] using PiLp.norm_apply_le y i
    rw [show (y i) ^ 2 - (x i) ^ 2 = (y i + x i) * (y i - x i) by ring, abs_mul,
      abs_sub_comm (y i) (x i)]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) h1 (abs_nonneg _) (by positivity)
  have hS'_card : S'.card ≤ d := by
    have h1 := card_le_card hS'_sub
    simpa [card_erase_of_mem (mem_univ k)] using h1
  have herr : |∑ i ∈ S', ((y i) ^ 2 - (x i) ^ 2)| ≤ 2 * (d : ℝ) * ‖x - y‖ := by
    calc |∑ i ∈ S', ((y i) ^ 2 - (x i) ^ 2)|
        ≤ ∑ i ∈ S', |(y i) ^ 2 - (x i) ^ 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S', (2 * ‖x - y‖) := sum_le_sum fun i _ ↦ hterm_le i
      _ = (S'.card : ℝ) * (2 * ‖x - y‖) := by simp
      _ ≤ (d : ℝ) * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS'_card) (by positivity)
      _ = 2 * (d : ℝ) * ‖x - y‖ := by ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have herr2 : 2 * (d : ℝ) * ‖x - y‖ ≤ (2 * ((d : ℝ) + 1))⁻¹ := by
    calc 2 * (d : ℝ) * ‖x - y‖
        ≤ 2 * (d : ℝ) * (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (2 * ((d : ℝ) + 1))⁻¹ := by field_simp [hd_pos.ne']; norm_num
  have hhalf : (2 * ((d : ℝ) + 1))⁻¹ + (2 * ((d : ℝ) + 1))⁻¹ = ((d : ℝ) + 1)⁻¹ := by
    field_simp; ring
  linarith [(abs_le.mp herr).1]

/-- **Explicit Local Spherical Alignment**: for $d \ge 1$ and $x, y \in S^d$ with
$\rho(x, y) \le \frac{1}{4 d (d + 1)}$, there exists an angle tuple
$\theta : \mathrm{Fin}\,(\mathrm{givensCount}\;d) \to \mathbb{R}$ satisfying
$|\theta_r| \le 3\pi(d + 1)\,\rho(x, y)$ for all $r$ and `givensProd d θ y.1 = x.1`. -/
theorem givensProd_eq_of_sphericalDist_le {d : ℕ} (hd : 1 ≤ d) (x y : UnitSphere d)
    (hdist : sphericalDist x y ≤ (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹) :
    ∃ θ : Fin (givensCount d) → ℝ,
      (∀ r : Fin (givensCount d), |θ r| ≤ 3 * Real.pi * ((d : ℝ) + 1) * sphericalDist x y) ∧
        givensProd d θ y.1 = x.1 := by
  classical
  have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy_norm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hchord : ‖x.1 - y.1‖ ≤ sphericalDist x y := Metric.norm_sub_le_sphericalDist x y
  have hxy : ‖x.1 - y.1‖ ≤ (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹ := hchord.trans hdist
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin (d + 1) ↦ |y.1 i|) Finset.univ_nonempty
  have hyk_lb : ((d : ℝ) + 1)⁻¹ ≤ (y.1 k) ^ 2 := by
    have h1 : (1 : ℝ) = ∑ i : Fin (d + 1), (y.1 i) ^ 2 := by
      have h := congrArg (· ^ 2) hy_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsum : (∑ _i : Fin (d + 1), (y.1 k) ^ 2) = ((d : ℝ) + 1) * (y.1 k) ^ 2 := by
      simp
    have hle : (∑ i : Fin (d + 1), (y.1 i) ^ 2) ≤ ((d : ℝ) + 1) * (y.1 k) ^ 2 := by
      rw [← hsum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs (y.1 i), ← sq_abs (y.1 k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hk_max i (mem_univ i)) 2
    rw [inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
    linarith
  set sgn : ℝ := if 0 ≤ y.1 k then 1 else -1
  have hsgn_or : sgn = 1 ∨ sgn = -1 := by
    dsimp only [sgn]; split_ifs <;> simp
  have hsgn_yk : sgn * y.1 k = |y.1 k| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hyk_abs : (Real.sqrt ((d : ℝ) + 1))⁻¹ ≤ |y.1 k| := by
    rw [← Real.sqrt_inv, Real.sqrt_le_left (abs_nonneg _), sq_abs]
    exact hyk_lb
  have hyk_pos : 0 < sgn * y.1 k := lt_of_lt_of_le (by positivity) (hyk_abs.trans_eq hsgn_yk.symm)
  have hxk_pos : 0 < sgn * x.1 k := by
    have hdiff_k : |x.1 k - y.1 k| ≤ ‖x.1 - y.1‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x.1 - y.1) k
    have hsqrt_lt : Real.sqrt ((d : ℝ) + 1) < 4 * (d : ℝ) * ((d : ℝ) + 1) := by
      have h1 : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
      have h2 : (d : ℝ) + 1 < 4 * (d : ℝ) * ((d : ℝ) + 1) := by
        nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
      linarith
    have hinv_lt : (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹ < (Real.sqrt ((d : ℝ) + 1))⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt
    have hsgn_diff : sgn * y.1 k - sgn * x.1 k ≤ |x.1 k - y.1 k| := by
      rw [← mul_sub, abs_sub_comm (x.1 k) (y.1 k)]
      calc sgn * (y.1 k - x.1 k) ≤ |sgn * (y.1 k - x.1 k)| := le_abs_self _
        _ = |y.1 k - x.1 k| := by rw [abs_mul]; rcases hsgn_or with h | h <;> simp [h]
    linarith [hxy, hdiff_k, hinv_lt, hyk_abs, hsgn_yk]
  let visited (m : ℕ) (hm : m ≤ givensCount d) (j : Fin (d + 1)) : Prop :=
    ∃ q : Fin m,
      let p := (givensPairs d ⟨q.1, Nat.lt_of_lt_of_le q.2 hm⟩).1
      (p.1 = k ∧ p.2 = j) ∨ (p.2 = k ∧ p.1 = j)
  have hinv : ∀ (m : ℕ) (hm : m ≤ givensCount d),
      ∃ φ : Fin (givensCount d) → ℝ,
        (∀ r : Fin (givensCount d), |φ r| ≤ 3 * Real.pi * ((d : ℝ) + 1) * ‖x.1 - y.1‖) ∧
        (∀ r : Fin (givensCount d), m ≤ r.1 → φ r = 0) ∧
        (∀ j : Fin (d + 1), j ≠ k →
          givensPartialProd d m hm φ y.1 j = if visited m hm j then x.1 j else y.1 j) ∧
        0 < sgn * givensPartialProd d m hm φ y.1 k ∧
        (2 * ((d : ℝ) + 1))⁻¹ ≤ (givensPartialProd d m hm φ y.1 k) ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨0, fun _ ↦ by rw [Pi.zero_apply, abs_zero]; positivity, fun _ _ ↦ rfl,
        fun j _ ↦ ?_, ?_, ?_⟩
      · simp [visited]
      · simpa using hyk_pos
      · have h2le : (2 * ((d : ℝ) + 1))⁻¹ ≤ ((d : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [show (0 : ℝ) < (d : ℝ) + 1 by positivity])
        simpa using h2le.trans hyk_lb
    | succ m ih =>
      intro hm'
      have hm : m ≤ givensCount d := Nat.le_of_lt hm'
      obtain ⟨φ, hφ_bd, hφ_supp, hφ_coord, hφ_pos, hφ_lb⟩ := ih hm
      let r : Fin (givensCount d) := ⟨m, hm'⟩
      let p := (givensPairs d r).1
      have hp_lt : p.1 < p.2 := (givensPairs d r).2
      have hp_ne : p.1 ≠ p.2 := hp_lt.ne
      by_cases hpk : p.1 = k ∨ p.2 = k
      · let j : Fin (d + 1) := if p.1 = k then p.2 else p.1
        have hjk : j ≠ k := by
          dsimp only [j]; split_ifs with h
          · exact fun h2 ↦ hp_ne (h.trans h2.symm)
          · exact h
        have hp_pair : (p.1 = k ∧ p.2 = j) ∨ (p.2 = k ∧ p.1 = j) := by
          rcases hpk with h1 | h2
          · exact Or.inl ⟨h1, by simp [j, h1]⟩
          · exact Or.inr ⟨h2, by simp [j, show p.1 ≠ k from fun h ↦ hp_ne (h.trans h2.symm)]⟩
        have hnot_vis : ¬ visited m hm j := by
          rintro ⟨q, hq⟩
          let r_q : Fin (givensCount d) := ⟨q.1, Nat.lt_of_lt_of_le q.2 hm⟩
          let p_q := (givensPairs d r_q).1
          have hpq_lt : p_q.1 < p_q.2 := (givensPairs d r_q).2
          have hpq_eq : p_q = p := by
            change (p_q.1 = k ∧ p_q.2 = j) ∨ (p_q.2 = k ∧ p_q.1 = j) at hq
            rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp_pair with ⟨g1, g2⟩ | ⟨g1, g2⟩
            · exact Prod.ext (h1.trans g1.symm) (h2.trans g2.symm)
            · exfalso
              have hlt1 : k < j := h1 ▸ h2 ▸ hpq_lt
              have hlt2 : j < k := g1 ▸ g2 ▸ hp_lt
              exact absurd (lt_trans hlt1 hlt2) (lt_irrefl k)
            · exfalso
              have hlt1 : j < k := h1 ▸ h2 ▸ hpq_lt
              have hlt2 : k < j := g1 ▸ g2 ▸ hp_lt
              exact absurd (lt_trans hlt1 hlt2) (lt_irrefl j)
            · exact Prod.ext (h2.trans g2.symm) (h1.trans g1.symm)
          have hr_eq : r_q = r := (givensPairs d).injective (Subtype.ext hpq_eq)
          have hval : q.1 = m := congrArg Fin.val hr_eq
          exact absurd q.2 (by omega)
        let u := givensPartialProd d m hm φ y.1
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]; rw [LinearIsometryEquiv.norm_map]; exact hy_norm
        have huj : u j = y.1 j := by
          simpa [hnot_vis] using hφ_coord j hjk
        let S : Finset (Fin (d + 1)) := (Finset.univ.erase k).filter (fun i ↦ visited m hm i)
        have hkS : k ∉ S := fun h ↦ (mem_erase.mp (mem_filter.mp h).1).1 rfl
        have hjS : j ∉ S := fun h ↦ hnot_vis (mem_filter.mp h).2
        have hS_sub : S ⊆ Finset.univ.erase k := filter_subset _ _
        have hu_S : ∀ i : Fin (d + 1), i ≠ k → u i = if i ∈ S then x.1 i else y.1 i := by
          intro i hik
          have hmem : i ∈ S ↔ visited m hm i := by simp [S, hik]
          rw [hφ_coord i hik]
          by_cases hvi : visited m hm i
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvi h,
              ite_eq_left_iff.mpr fun h ↦ absurd (hmem.mpr hvi) h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvi,
              ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mp h) hvi]
        have hrad_lb := givens_step_rad_lower hd hx_norm hy_norm hu_norm hjk huj S hkS hjS hS_sub
          hu_S hyk_lb hxy
        obtain ⟨θ, hθ_bd, hθ_j, hθ_pos, hθ_lb⟩ := givens_step_align hd hx_norm hy_norm hp_ne
          hp_pair huj hsgn_or hφ_pos hφ_lb hrad_lb
        let φ' : Fin (givensCount d) → ℝ := Function.update φ r θ
        have hpart_eq : givensPartialProd d m hm φ' = givensPartialProd d m hm φ :=
          givensPartialProd_congr hm fun q hq ↦
            Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [r]; omega)) θ φ
        have hu'_eq : givensPartialProd d (m + 1) hm' φ' y.1 =
            givensRotation d p.1 p.2 hp_ne θ u := by
          rw [givensPartialProd_succ, hpart_eq]
          simp [φ', r, u, p]
        refine ⟨φ', fun q ↦ ?_, fun q hq ↦ ?_, fun i hik ↦ ?_, ?_, ?_⟩
        · by_cases hqr : q = r
          · subst hqr; simpa [φ'] using hθ_bd
          · simpa [φ', Function.update_of_ne hqr] using hφ_bd q
        · have hqr : q ≠ r := Fin.ne_of_val_ne (by dsimp [r]; omega)
          simpa [φ', Function.update_of_ne hqr] using hφ_supp q (by omega)
        · rw [hu'_eq]
          by_cases hij : i = j
          · subst hij
            have hvis : visited (m + 1) hm' j :=
              ⟨Fin.last m, by simpa [r, p] using hp_pair⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hvis h, hθ_j]
          · have hia : i ≠ p.1 := by
              rcases hp_pair with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h1 ▸ hik
              · exact h2 ▸ hij
            have hib : i ≠ p.2 := by
              rcases hp_pair with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2 ▸ hij
              · exact h1 ▸ hik
            rw [givensRotation_apply_of_ne hp_ne hia hib]
            have hvis_iff : visited (m + 1) hm' i ↔ visited m hm i := by
              constructor
              · rintro ⟨q, hq⟩
                by_cases hqm : q.1 = m
                · exfalso
                  have hqp : (givensPairs d ⟨q.1, Nat.lt_of_lt_of_le q.2 hm'⟩).1 = p := by
                    simp [p, r, hqm]
                  rw [hqp] at hq
                  rcases hq with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact hib (by rw [← h2])
                  · exact hia (by rw [← h2])
                · exact ⟨⟨q.1, by omega⟩, hq⟩
              · rintro ⟨q, hq⟩
                exact ⟨⟨q.1, Nat.lt_succ_of_lt q.2⟩, hq⟩
            rw [hφ_coord i hik]
            by_cases hvi : visited m hm i
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvi h,
                ite_eq_left_iff.mpr fun h ↦ absurd (hvis_iff.mpr hvi) h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvi,
                ite_eq_right_iff.mpr fun h ↦ absurd (hvis_iff.mp h) hvi]
        · rw [hu'_eq]; exact hθ_pos
        · rw [hu'_eq]; exact hθ_lb
      · push Not at hpk
        have hφr : φ r = 0 := hφ_supp r (by simp [r])
        have hu'_eq : givensPartialProd d (m + 1) hm' φ y.1 =
            givensPartialProd d m hm φ y.1 := by
          rw [givensPartialProd_succ, show (⟨m, hm'⟩ : Fin (givensCount d)) = r from rfl, hφr]
          simp
        refine ⟨φ, hφ_bd, fun q hq ↦ hφ_supp q (by omega), fun i hik ↦ ?_, ?_, ?_⟩
        · rw [hu'_eq, hφ_coord i hik]
          have hvis_iff : visited (m + 1) hm' i ↔ visited m hm i := by
            constructor
            · rintro ⟨q, hq⟩
              by_cases hqm : q.1 = m
              · exfalso
                have hqp : (givensPairs d ⟨q.1, Nat.lt_of_lt_of_le q.2 hm'⟩).1 = p := by
                  simp [p, r, hqm]
                rw [hqp] at hq
                rcases hq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hpk.1 h1
                · exact hpk.2 h1
              · exact ⟨⟨q.1, by omega⟩, hq⟩
            · rintro ⟨q, hq⟩
              exact ⟨⟨q.1, Nat.lt_succ_of_lt q.2⟩, hq⟩
          by_cases hvi : visited m hm i
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvi h,
              ite_eq_left_iff.mpr fun h ↦ absurd (hvis_iff.mpr hvi) h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvi,
              ite_eq_right_iff.mpr fun h ↦ absurd (hvis_iff.mp h) hvi]
        · rw [hu'_eq]; exact hφ_pos
        · rw [hu'_eq]; exact hφ_lb
  obtain ⟨φ, hφ_bd, _, hφ_coord, hφ_pos, _⟩ := hinv (givensCount d) le_rfl
  refine ⟨φ, fun r ↦ (hφ_bd r).trans (mul_le_mul_of_nonneg_left hchord (by positivity)), ?_⟩
  let u := givensProd d φ y.1
  have hu_eq : ∀ i : Fin (d + 1), i ≠ k → u i = x.1 i := by
    intro i hik
    have hvis : visited (givensCount d) le_rfl i := by
      rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
      · let r := (givensPairs d).symm ⟨(i, k), hik_lt⟩
        refine ⟨⟨r.1, r.2⟩, ?_⟩
        have hr : (givensPairs d ⟨r.1, r.2⟩).1 = (i, k) := by simp [r]
        rw [hr]
        exact Or.inr ⟨rfl, rfl⟩
      · let r := (givensPairs d).symm ⟨(k, i), hki_lt⟩
        refine ⟨⟨r.1, r.2⟩, ?_⟩
        have hr : (givensPairs d ⟨r.1, r.2⟩).1 = (k, i) := by simp [r]
        rw [hr]
        exact Or.inl ⟨rfl, rfl⟩
    have h := hφ_coord i hik
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hvis h0] at h
    exact h
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [LinearIsometryEquiv.norm_map]; exact hy_norm
  have hsq_eq : (u k) ^ 2 = (x.1 k) ^ 2 := by
    have hu1 : (u k) ^ 2 + ∑ i ∈ Finset.univ.erase k, (u i) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hu_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith [add_sum_erase Finset.univ (fun i ↦ u i ^ 2) (mem_univ k)]
    have hx1 : (x.1 k) ^ 2 + ∑ i ∈ Finset.univ.erase k, (x.1 i) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hx_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith [add_sum_erase Finset.univ (fun i ↦ x.1 i ^ 2) (mem_univ k)]
    have hsum_eq : ∑ i ∈ Finset.univ.erase k, (u i) ^ 2 =
        ∑ i ∈ Finset.univ.erase k, (x.1 i) ^ 2 :=
      sum_congr rfl fun i hi ↦ by rw [hu_eq i (mem_erase.mp hi).1]
    linarith
  have huk_eq : u k = x.1 k := by
    have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn_or with h | h <;> rw [h] <;> norm_num
    have hsum_pos : 0 < sgn * u k + sgn * x.1 k := add_pos hφ_pos hxk_pos
    have hdiff_mul : (sgn * u k - sgn * x.1 k) * (sgn * u k + sgn * x.1 k) = 0 := by
      calc (sgn * u k - sgn * x.1 k) * (sgn * u k + sgn * x.1 k)
          = sgn ^ 2 * ((u k) ^ 2 - (x.1 k) ^ 2) := by ring
        _ = 0 := by rw [hsgn_sq, hsq_eq]; ring
    have hsgn_eq : sgn * u k = sgn * x.1 k :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff_mul).resolve_right hsum_pos.ne')
    have h2 := congrArg (sgn * ·) hsgn_eq
    simpa [← mul_assoc, ← sq, hsgn_sq] using h2
  ext i
  by_cases hik : i = k
  · subst hik; exact huk_eq
  · exact hu_eq i hik

/-- **Local Spherical Alignment Theorem**: for every $d \ge 1$, there exist constants
$c_d > 0$ and $\delta_d > 0$ depending only on $d$ such that any $x, y \in S^d$ with
$\rho(x, y) \le \delta_d$ satisfy `givensProd d θ y.1 = x.1` for some
$\theta : \mathrm{Fin}\,(\mathrm{givensCount}\;d) \to \mathbb{R}$ with
$|\theta_r| \le c_d\,\rho(x, y)$ for all $r$. -/
theorem exists_givensProd_eq_of_sphericalDist_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ c_d > 0, ∃ δ_d > 0, ∀ x y : UnitSphere d, sphericalDist x y ≤ δ_d →
      ∃ θ : Fin (givensCount d) → ℝ,
        (∀ r : Fin (givensCount d), |θ r| ≤ c_d * sphericalDist x y) ∧
          givensProd d θ y.1 = x.1 :=
  ⟨3 * Real.pi * ((d : ℝ) + 1), by positivity, (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹,
    by positivity, fun x y hdist ↦ givensProd_eq_of_sphericalDist_le hd x y hdist⟩

private lemma givensPartialProd_cast {d m n : ℕ} (hmn : m = n) (hm : m ≤ givensCount d)
    (hn : n ≤ givensCount d) (φ : Fin (givensCount d) → ℝ) :
    givensPartialProd d m hm φ = givensPartialProd d n hn φ := by
  subst hmn; rfl

/-- Concrete $d = 1$ verification: on $S^1$, the single Givens rotation maps $e_0$ to
$(\cos\alpha, \sin\alpha)$. -/
theorem givensProd_dim_one_basis (α : ℝ) :
    givensProd 1 (fun _ ↦ α) (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![Real.cos α, Real.sin α] := by
  let r0 : Fin (givensCount 1) := ⟨0, one_le_givensCount le_rfl⟩
  have h01 : givensPairs 1 r0 = ⟨(0, 1), by decide⟩ := by
    ext
    · change ((givensPairs 1 r0).1.1 : ℕ) = 0; rfl
    · change ((givensPairs 1 r0).1.2 : ℕ) = 1; rfl
  have hprod : givensProd 1 (fun _ ↦ α) =
      givensRotation 1 (givensPairs 1 r0).1.1 (givensPairs 1 r0).1.2
        (givensPairs 1 r0).2.ne α := by
    rw [givensProd_def, givensPartialProd_cast givensCount_one le_rfl (by rw [givensCount_one]),
      givensPartialProd_succ, givensPartialProd_zero, LinearIsometryEquiv.refl_trans]
  rw [hprod]
  ext i
  fin_cases i
  · change givensRotation 1 (givensPairs 1 r0).1.1 (givensPairs 1 r0).1.2 _ α
      (EuclideanSpace.single 0 1) 0 = Real.cos α
    rw [show (0 : Fin 2) = (givensPairs 1 r0).1.1 by rw [h01], givensRotation_apply_left, h01]
    simp
  · change givensRotation 1 (givensPairs 1 r0).1.1 (givensPairs 1 r0).1.2 _ α
      (EuclideanSpace.single 0 1) 1 = Real.sin α
    rw [show (1 : Fin 2) = (givensPairs 1 r0).1.2 by rw [h01], givensRotation_apply_right, h01]
    simp

/-- Sharpness witness for $1 \le d$ in
`PaperLib.Quadrature.exists_givensProd_eq_of_sphericalDist_le`: when $d = 0$, `givensProd 0 θ` is
always the identity and cannot align $e_0$ to $-e_0$. -/
theorem not_exists_givensProd_eq_dim_zero :
    ¬ ∃ θ : Fin (givensCount 0) → ℝ,
      givensProd 0 θ (EuclideanSpace.single (0 : Fin 1) 1) =
        -(EuclideanSpace.single (0 : Fin 1) 1) := by
  rintro ⟨θ, hθ⟩
  have h0 : θ = 0 := funext fun i ↦ Fin.elim0 (i.cast givensCount_zero)
  rw [h0, givensProd_zero] at hθ
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hθ
  simp at hc
  norm_num at hc

end PaperLib.Quadrature

end

