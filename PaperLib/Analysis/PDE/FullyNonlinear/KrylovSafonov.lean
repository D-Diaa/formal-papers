/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Concentric-Ball Krylov–Safonov Estimates and Mean-Value Specializations

Concentric-ball Krylov–Safonov Harnack components for classical `C²` solutions of uniformly
elliptic non-divergence equations on `EuclideanSpace ℝ ι`, Pucci extremal-operator lifts, and
exact harmonic / subharmonic mean-value specializations:

1. **Pucci-to-linear ellipticity lift**: matrices in `pucciAdmissibleSet ι lam Lam` lift pointwise
   `pucciMin` / `pucciMax` bounds to `UniformlyEllipticOn` linear operators.
2. **Concentric-ball weak `L^ε` estimate**: derived directly on `ball x₀ R` from
   `TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul` via Harnack chaining and a
   scaled finite cover (no boundary continuity on `∂B_R`), in threshold, `sInf`, unit-ball, and
   Pucci forms.
3. **Subsolution oscillation lemma**: exact exponent-1 Caffarelli–Cabré Theorem 4.8(2) via the
   weighted max `(3 / 4 * R - dist x x₀)^d * max (v x) 0`, in pointwise, `sSup`, unit-ball, and
   Pucci forms.
4. **Harmonic / subharmonic specializations**: sharp `t⁻¹` weak `L^1` and exact `4^d` oscillation
   estimates from ball mean-value formulas.

## Main declarations

* `PaperLib.FullyNonlinearElliptic.uniformlyEllipticOn_of_mem_pucciAdmissibleSet`,
  `PaperLib.FullyNonlinearElliptic.exists_uniformlyEllipticOn_of_pucciMin_eq`,
  `PaperLib.FullyNonlinearElliptic.exists_uniformlyEllipticOn_of_pucciMax_eq`,
  `PaperLib.FullyNonlinearElliptic.exists_uniformlyEllipticOn_of_pucciMin_le`,
  `PaperLib.FullyNonlinearElliptic.exists_uniformlyEllipticOn_of_le_pucciMax`
* `PaperLib.FullyNonlinearElliptic.exists_weak_lepsilon_ball`,
  `PaperLib.FullyNonlinearElliptic.exists_weak_lepsilon_ball_sInf`,
  `PaperLib.FullyNonlinearElliptic.exists_weak_lepsilon_unit_ball`,
  `PaperLib.FullyNonlinearElliptic.exists_weak_lepsilon_ball_pucciMin`
* `PaperLib.FullyNonlinearElliptic.exists_oscillation_lemma_ball`,
  `PaperLib.FullyNonlinearElliptic.exists_oscillation_lemma_ball_sSup`,
  `PaperLib.FullyNonlinearElliptic.exists_oscillation_lemma_unit_ball`,
  `PaperLib.FullyNonlinearElliptic.exists_oscillation_lemma_ball_pucciMax`
* `PaperLib.FullyNonlinearElliptic.harmonic_weak_l1_ball`,
  `PaperLib.FullyNonlinearElliptic.subharmonic_oscillation_ball`
-/

public section

noncomputable section

namespace PaperLib.FullyNonlinearElliptic

open InnerProductSpace Matrix MeasureTheory Metric Set
open TauCeti TauCeti.PDE
open scoped ENNReal Laplacian

/-! ### Part 1: Pucci Extremal Operators to Linear Uniformly Elliptic Coefficients -/

section PucciToElliptic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma trace_mul_eq_sum_mul_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (M : Matrix ι ι ℝ) : (A * M).trace = ∑ i, ∑ j, A i j * M i j := by
  calc (A * M).trace = ∑ i, ∑ j, A i j * M j i := by simp [Matrix.trace, Matrix.mul_apply]
    _ = ∑ j, ∑ i, A i j * M j i := Finset.sum_comm
    _ = ∑ j, ∑ i, A j i * M j i :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply j i]

private lemma abs_dotProduct_mulVec_le_of_mem_pucciAdmissibleSet {lam Lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix ι ι ℝ} (hA : A ∈ pucciAdmissibleSet ι lam Lam) (η ξ : EuclideanSpace ℝ ι) :
    |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  obtain ⟨hSymm, hQuad⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
  have hq_nn (w : EuclideanSpace ℝ ι) : 0 ≤ A.toQuadraticForm' w :=
    (mul_nonneg hlam (sq_nonneg ‖w‖)).trans (hQuad w).1
  by_cases hη : ‖η‖ = 0; · rw [norm_eq_zero.mp hη]; simp
  by_cases hξ : ‖ξ‖ = 0; · rw [norm_eq_zero.mp hξ]; simp
  have hηp : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg η) (Ne.symm hη)
  have hξp : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ)
  set u : EuclideanSpace ℝ ι := ‖η‖⁻¹ • η; set v : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hηp.ne']
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hξp.ne']
  have hsym : v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hSymm.eq]
  have hpol : A.toQuadraticForm' (u.ofLp + v.ofLp) - A.toQuadraticForm' (u.ofLp - v.ofLp) =
      4 * (u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) := by
    simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec_add, Matrix.mulVec_sub,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hsym]; ring
  have hLam_nn : 0 ≤ Lam := by
    have h0 := (hq_nn u).trans (hQuad u).2; rwa [hu, one_pow, mul_one] at h0
  have hq_add : A.toQuadraticForm' (u.ofLp + v.ofLp) ≤ Lam * 4 := (hQuad (u + v)).2.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_add_le u v, norm_nonneg (u + v)]) hLam_nn)
  have hq_sub : A.toQuadraticForm' (u.ofLp - v.ofLp) ≤ Lam * 4 := (hQuad (u - v)).2.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_sub_le u v, norm_nonneg (u - v)]) hLam_nn)
  have hq_add_nn : 0 ≤ A.toQuadraticForm' (u.ofLp + v.ofLp) := hq_nn (u + v)
  have hq_sub_nn : 0 ≤ A.toQuadraticForm' (u.ofLp - v.ofLp) := hq_nn (u - v)
  have huv : |u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ Lam := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsc : u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = (‖η‖ * ‖ξ‖)⁻¹ * (η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)) := by
    simp only [u, v, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, mul_inv]; ring
  rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hηp hξp)),
    inv_mul_le_iff₀ (mul_pos hηp hξp)] at huv
  linarith

/-- Every coefficient field taking values in `pucciAdmissibleSet ι lam Lam` on `Ω` with
`0 < lam ≤ Lam` is `UniformlyEllipticOn Ω` with the same constants `lam, Lam`. -/
theorem uniformlyEllipticOn_of_mem_pucciAdmissibleSet {X : Type*} {Ω : Set X}
    {a : X → Matrix ι ι ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (ha : ∀ ⦃x⦄, x ∈ Ω → a x ∈ pucciAdmissibleSet ι lam Lam) :
    UniformlyEllipticOn Ω a lam Lam :=
  UniformlyEllipticOn.of_bounds hlam hlamLam
    (fun {_} hx ξ ↦ ((mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp (ha hx)).2 ξ).1)
    (fun {_} hx η ξ ↦ abs_dotProduct_mulVec_le_of_mem_pucciAdmissibleSet hlam.le (ha hx) η ξ)

/-- Pointwise realization of `pucciMin lam Lam (M x)` by a symmetric uniformly elliptic
coefficient field `a` on `Ω` (`0 < lam ≤ Lam`). -/
theorem exists_uniformlyEllipticOn_of_pucciMin_eq {X : Type*} (Ω : Set X)
    (M : X → Matrix ι ι ℝ) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ a : X → Matrix ι ι ℝ, UniformlyEllipticOn Ω a lam Lam ∧ (∀ x ∈ Ω, (a x).IsSymm) ∧
      ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * M x i j = pucciMin lam Lam (M x) := by
  choose a ha_mem ha_tr using fun x : X ↦
    exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlamLam (M x)
  exact ⟨a, uniformlyEllipticOn_of_mem_pucciAdmissibleSet hlam hlamLam fun {_} _ ↦ ha_mem _,
    fun x _ ↦ (mem_pucciAdmissibleSet_iff.mp (ha_mem x)).1, fun x _ ↦ by
      rw [← trace_mul_eq_sum_mul_of_isSymm (mem_pucciAdmissibleSet_iff.mp (ha_mem x)).1, ha_tr x]⟩

/-- Pointwise realization of `pucciMax lam Lam (M x)` by a symmetric uniformly elliptic
coefficient field `a` on `Ω` (`0 < lam ≤ Lam`). -/
theorem exists_uniformlyEllipticOn_of_pucciMax_eq {X : Type*} (Ω : Set X)
    (M : X → Matrix ι ι ℝ) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ a : X → Matrix ι ι ℝ, UniformlyEllipticOn Ω a lam Lam ∧ (∀ x ∈ Ω, (a x).IsSymm) ∧
      ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * M x i j = pucciMax lam Lam (M x) := by
  choose a ha_mem ha_tr using fun x : X ↦
    exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlamLam (M x)
  exact ⟨a, uniformlyEllipticOn_of_mem_pucciAdmissibleSet hlam hlamLam fun {_} _ ↦ ha_mem _,
    fun x _ ↦ (mem_pucciAdmissibleSet_iff.mp (ha_mem x)).1, fun x _ ↦ by
      rw [← trace_mul_eq_sum_mul_of_isSymm (mem_pucciAdmissibleSet_iff.mp (ha_mem x)).1, ha_tr x]⟩

/-- Pointwise Pucci minimal supersolution inequality `pucciMin lam Lam (D² u x) ≤ K` on `Ω` lifts
to a linear uniformly elliptic inequality `∑ i, ∑ j, a x i j * ∂ᵢ∂ⱼ u x ≤ K`. -/
theorem exists_uniformlyEllipticOn_of_pucciMin_le {lam Lam K : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hpucci : ∀ x ∈ Ω, pucciMin lam Lam (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ K) :
    ∃ a : EuclideanSpace ℝ ι → Matrix ι ι ℝ, UniformlyEllipticOn Ω a lam Lam ∧
      ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K := by
  obtain ⟨a, ha_ue, _, ha_eq⟩ := exists_uniformlyEllipticOn_of_pucciMin_eq Ω (fun x ↦ Matrix.of
    fun i j ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    hlam hlamLam
  exact ⟨a, ha_ue, fun x hx ↦ by simpa using (ha_eq x hx).trans_le (hpucci x hx)⟩

/-- Pointwise Pucci maximal subsolution inequality `K ≤ pucciMax lam Lam (D² u x)` on `Ω` lifts
to a linear uniformly elliptic inequality `K ≤ ∑ i, ∑ j, a x i j * ∂ᵢ∂ⱼ u x`. -/
theorem exists_uniformlyEllipticOn_of_le_pucciMax {lam Lam K : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hpucci : ∀ x ∈ Ω, K ≤ pucciMax lam Lam (Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) :
    ∃ a : EuclideanSpace ℝ ι → Matrix ι ι ℝ, UniformlyEllipticOn Ω a lam Lam ∧
      ∀ x ∈ Ω, K ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  obtain ⟨a, ha_ue, _, ha_eq⟩ := exists_uniformlyEllipticOn_of_pucciMax_eq Ω (fun x ↦ Matrix.of
    fun i j ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    hlam hlamLam
  exact ⟨a, ha_ue, fun x hx ↦ by simpa using (hpucci x hx).trans_eq (ha_eq x hx).symm⟩

end PucciToElliptic

/-! ### Private Measure & Homogeneous Ball Decay Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

private lemma volume_ball_scale [Nonempty ι] {R : ℝ} (hR : 0 < R) (x₀ : EuclideanSpace ℝ ι) :
    volume (ball x₀ R) =
      ENNReal.ofReal (R ^ Fintype.card ι) * volume (ball (0 : EuclideanSpace ℝ ι) 1) := by
  rw [Measure.addHaar_ball volume x₀ hR.le, finrank_euclideanSpace]

private lemma volume_real_ball_scale (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) =
      r ^ Fintype.card ι * volume.real (ball (0 : EuclideanSpace ℝ ι) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume c hr, finrank_euclideanSpace,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]

private lemma measurableSet_gt_inter_ball {f : EuclideanSpace ℝ ι → ℝ} {c r : ℝ}
    {x₀ : EuclideanSpace ℝ ι} (hf : ContinuousOn f (ball x₀ r)) :
    MeasurableSet ({x | c < f x} ∩ ball x₀ r) :=
  (by simpa [inter_comm, preimage, mem_Ioi] using
    hf.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := c)) :
    IsOpen ({x | c < f x} ∩ ball x₀ r)).measurableSet

private theorem exists_ball_krylovSafonov_decay_homog [DecidableEq ι] [Nonempty ι]
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C₁ ε : ℝ, 0 < C₁ ∧ 0 < ε ∧
      ∀ ⦃lam Lam r : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < r → UniformlyEllipticOn (ball x₀ (16 * √(Fintype.card ι : ℝ) * r)) a lam Lam →
        Lam ≤ κ * lam → ContinuousOn u (closedBall x₀ (16 * √(Fintype.card ι : ℝ) * r)) →
        ContDiffOn ℝ 2 u (ball x₀ (16 * √(Fintype.card ι : ℝ) * r)) →
        (∀ x ∈ closedBall x₀ (16 * √(Fintype.card ι : ℝ) * r), 0 ≤ u x) →
        (∀ x ∈ ball x₀ (16 * √(Fintype.card ι : ℝ) * r),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0) →
        ∀ ⦃s : ℝ⦄, 0 < s → (∃ x ∈ ball x₀ r, u x ≤ s) → ∀ ⦃t : ℝ⦄, 0 < t →
          volume ({x | t * s ≤ u x} ∩ ball x₀ r) ≤
            ENNReal.ofReal (C₁ * t ^ (-ε)) * volume (ball x₀ r) := by
  let d := Fintype.card ι; have hd_pos : 0 < d := Fintype.card_pos
  obtain ⟨C₀, ε, _, hC₀, hε, _, hKS⟩ :=
    exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := ι) hκ
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₀ * ((4 : ℝ) ^ d / ω₁), ε, by positivity, hε, ?_⟩
  intro lam Lam r x₀ a u hr ha hLam hcont hu hnn hsuper s hs ⟨x₁, hx₁, hux₁⟩ t ht
  set k : ℤ := ⌈Real.logb 2 (2 * r)⌉; have h2r : 0 < 2 * r := by linarith
  have hk_lo : 2 * r ≤ (2 : ℝ) ^ k := by
    have h := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil (Real.logb 2 (2 * r)))
    rwa [Real.rpow_logb two_pos (by norm_num) h2r, Real.rpow_intCast] at h
  have hk_hi : (2 : ℝ) ^ k < 4 * r := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (Int.ceil_lt_add_one (Real.logb 2 (2 * r)))
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_logb two_pos (by norm_num) h2r,
      Real.rpow_intCast] at h; linarith
  set m₀ : ι → ℤ := fun _ ↦ 0
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ((m₀ i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
  set R : ℝ := 4 * (2 : ℝ) ^ k * √(d : ℝ); set h : EuclideanSpace ℝ ι := x₀ - c
  have hR_le : R ≤ 16 * √(d : ℝ) * r := by dsimp [R]; nlinarith [Real.sqrt_nonneg d]
  have hdist (y : EuclideanSpace ℝ ι) : dist (y + h) x₀ = dist y c := by
    simp only [h, dist_eq_norm]; congr 1; abel
  have hmap : ∀ y ∈ ball c R, y + h ∈ ball x₀ (16 * √(d : ℝ) * r) := fun y hy ↦ by
    rw [mem_ball, hdist]; exact (mem_ball.mp hy).trans_le hR_le
  have hmap_cb : ∀ y ∈ closedBall c R, y + h ∈ closedBall x₀ (16 * √(d : ℝ) * r) := fun y hy ↦ by
    rw [mem_closedBall, hdist]; exact (mem_closedBall.mp hy).trans hR_le
  set u' : EuclideanSpace ℝ ι → ℝ := fun y ↦ s⁻¹ * u (y + h)
  have ha' : UniformlyEllipticOn (ball c R) (fun y ↦ a (y + h)) lam Lam := by
    obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.mp ha
    exact uniformlyEllipticOn_iff.mpr ⟨h1, h2, fun {y} hy ↦ h3 (hmap y hy)⟩
  have hsuper' : ∀ y ∈ ball c R, ∑ i, ∑ j, a (y + h) i j * fderiv ℝ (fderiv ℝ u') y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ (0 : ℝ) := fun y hy ↦ by
    have hfd_add : fderiv ℝ (fderiv ℝ (fun z ↦ u (z + h))) y = fderiv ℝ (fderiv ℝ u) (y + h) := by
      rw [show fderiv ℝ (fun z ↦ u (z + h)) = fun z ↦ fderiv ℝ u (z + h) from
        funext fun _ ↦ fderiv_comp_add_right h]; exact fderiv_comp_add_right h
    rw [show fderiv ℝ u' = s⁻¹ • fderiv ℝ (fun w ↦ u (w + h)) from funext fun z ↦
        congrFun (fderiv_const_smul_field (f := fun w ↦ u (w + h)) s⁻¹) z,
      congrFun (fderiv_const_smul_field (f := fderiv ℝ fun z ↦ u (z + h)) s⁻¹) y,
      Pi.smul_apply, hfd_add]
    simp only [smul_apply, smul_eq_mul, mul_left_comm _ s⁻¹, ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) (hsuper _ (hmap y hy))
  have hy₁ : ∃ y ∈ ball c (2 * (2 : ℝ) ^ k * √(d : ℝ)), u' y ≤ 1 := by
    refine ⟨x₁ - h, ?_, by simp only [u', sub_add_cancel]; rwa [inv_mul_le_iff₀ hs, mul_one]⟩
    rw [mem_ball, show dist (x₁ - h) c = dist x₁ x₀ by simp only [h, dist_eq_norm]; congr 1; abel]
    exact (mem_ball.mp hx₁).trans_le
      (by nlinarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd_pos)])
  have hdec := hKS (lam := lam) (Lam := Lam) (R := R) (k := k) (m := m₀) (c := c)
    (a := fun y ↦ a (y + h)) (u := u') (f := fun _ ↦ 0) rfl le_rfl ha' hLam
    (continuousOn_const.mul (hcont.comp (continuous_id.add continuous_const).continuousOn hmap_cb))
    (contDiffOn_const.mul (hu.comp (contDiff_id.add contDiff_const).contDiffOn hmap))
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hnn _ (hmap_cb y hy))) hsuper' (by simp) hy₁ ht
  have hvol_eq : volume ({x | t * s ≤ u x} ∩ ball x₀ r) = volume ({y | t ≤ u' y} ∩ ball c r) := by
    rw [show {y | t ≤ u' y} ∩ ball c r = (fun y ↦ y + h) ⁻¹' ({x | t * s ≤ u x} ∩ ball x₀ r) by
      ext y; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, u', hdist]
      rw [le_inv_mul_iff₀ hs, mul_comm s t], measure_preimage_add_right volume h]
  have hcube_le : volume (WithLp.ofLp ⁻¹' dyadicCube k m₀ : Set (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d / ω₁) * volume (ball x₀ r) := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage
        (measurableSet_dyadicCube k m₀).nullMeasurableSet, volume_dyadicCube,
      Measure.addHaar_ball volume x₀ hr.le, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      finrank_euclideanSpace, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      calc ((2 : ℝ) ^ k) ^ d ≤ (4 * r) ^ d := pow_le_pow_left₀ (zpow_pos two_pos k).le hk_hi.le d
        _ = (4 : ℝ) ^ d / ω₁ * (r ^ d * ω₁) := by rw [mul_pow]; field_simp [hω₁_pos.ne'])
  rw [hvol_eq]
  have hsub_cube : ball c r ⊆ WithLp.ofLp ⁻¹' dyadicCube k m₀ := fun y hy ↦
    toLp_preimage_ball_subset_dyadicCube k m₀ (ball_subset_ball (by linarith) hy)
  exact ((measure_mono (inter_subset_inter_right _ hsub_cube)).trans hdec).trans
    ((mul_le_mul_right hcube_le _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring))

end Helpers

/-! ### Part 2: Concentric-Ball Krylov–Safonov Weak `L^ε` Estimate -/

section WeakLEpsilon

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] in
private lemma weak_lepsilon_chain_step {C₁ ε ρ T : ℝ}
    (hρ : 0 < ρ) (hT_dec : C₁ * T ^ (-ε) < (1 / 2 : ℝ) ^ Fintype.card ι)
    {w : EuclideanSpace ℝ ι → ℝ} {z₁ z₂ : EuclideanSpace ℝ ι} (hdist : dist z₁ z₂ ≤ ρ / 2)
    {s : ℝ} (hdec : volume ({x | T * s ≤ w x} ∩ ball z₁ ρ) ≤
      ENNReal.ofReal (C₁ * T ^ (-ε)) * volume (ball z₁ ρ)) :
    ∃ x ∈ ball z₂ ρ, w x ≤ T * s := by
  set zm : EuclideanSpace ℝ ι := (2⁻¹ : ℝ) • (z₁ + z₂)
  have hmid (a b : EuclideanSpace ℝ ι) (hab : dist a b ≤ ρ / 2)
      (hzm : zm = (2⁻¹ : ℝ) • (a + b)) : ball zm (ρ / 2) ⊆ ball a ρ := fun x hx ↦ by
    rw [mem_ball] at hx ⊢
    have hdm : dist zm a = dist a b / 2 := by
      rw [dist_eq_norm, dist_eq_norm, show zm - a = (2⁻¹ : ℝ) • (b - a) by rw [hzm]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]; ring
    linarith [dist_triangle x zm a]
  by_contra hnone; push Not at hnone
  have hvol_mid : volume (ball zm (ρ / 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ Fintype.card ι) * volume (ball z₁ ρ) := by
    rw [volume_ball_scale (half_pos hρ) zm, volume_ball_scale hρ z₁, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]; congr 2; rw [← mul_pow]; congr 1; ring
  have hsub : ball zm (ρ / 2) ⊆ {x | T * s ≤ w x} ∩ ball z₁ ρ := fun x hx ↦
    ⟨(hnone x (hmid z₂ z₁ (by rwa [dist_comm]) (by rw [add_comm]) hx)).le,
      hmid z₁ z₂ hdist rfl hx⟩
  have hle_enn := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume z₁ hρ).ne'
    measure_ball_lt_top.ne).mp (hvol_mid.symm.trans_le ((measure_mono hsub).trans hdec))
  have hTnn : 0 ≤ C₁ * T ^ (-ε) := by
    by_contra hlt; push Not at hlt
    rw [ENNReal.ofReal_eq_zero.mpr hlt.le, le_zero_iff, ENNReal.ofReal_eq_zero] at hle_enn
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card ι by positivity]
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hTnn).mp hle_enn) hT_dec

/-- **Concentric-ball Krylov–Safonov weak `L^ε` estimate (threshold form).** No boundary
continuity up to `∂B_R` is required. -/
theorem exists_weak_lepsilon_ball {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ ⦃lam Lam R : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball x₀ R) → (∀ x ∈ ball x₀ R, 0 ≤ v x) →
        (∀ x ∈ ball x₀ R, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0) →
        ∀ ⦃m : ℝ⦄, 0 < m → (∃ y ∈ ball x₀ (R / 2), v y ≤ m) → ∀ ⦃t : ℝ⦄, 0 < t →
          volume ({x | t * m < v x} ∩ ball x₀ (R / 4)) ≤
            ENNReal.ofReal (C * t ^ (-ε)) * volume (ball x₀ R) := by
  let d := Fintype.card ι; set S : ℝ := 16 * √(d : ℝ); have hS_pos : 0 < S := by positivity
  obtain ⟨C₁, ε, hC₁, hε, hKS⟩ := exists_ball_krylovSafonov_decay_homog (ι := ι) hκ
  set ρ : ℝ := 1 / (4 * S + 4); have hρ_pos : 0 < ρ := by positivity
  have hSρ_lt : S * ρ < 1 / 4 := by
    dsimp [ρ]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hρ_lt : ρ < 1 / 4 := by
    dsimp [ρ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set T₀ : ℝ := (2 * C₁ * (2 : ℝ) ^ d) ^ ε⁻¹; set T : ℝ := max 1 T₀
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hT_decay : C₁ * T ^ (-ε) < (1 / 2 : ℝ) ^ d := by
    have hval : T₀ ^ (-ε) = (2 * C₁ * (2 : ℝ) ^ d)⁻¹ := by
      dsimp [T₀]
      rw [← Real.rpow_mul (by positivity), mul_neg, inv_mul_cancel₀ hε.ne', Real.rpow_neg_one]
    have hle : C₁ * T ^ (-ε) ≤ C₁ * (2 * C₁ * (2 : ℝ) ^ d)⁻¹ := hval ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) (le_max_right 1 T₀)
        (by linarith : -ε ≤ 0)) hC₁.le
    have heq : C₁ * (2 * C₁ * (2 : ℝ) ^ d)⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d := by
      rw [one_div, inv_pow]; field_simp [hC₁.ne', pow_ne_zero d (two_ne_zero (α := ℝ))]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ d by positivity]
  set N : ℕ := ⌈2 / ρ⌉₊; have hN_ge : 2 / ρ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  obtain ⟨t_set, ht_sub, ht_fin, ht_cov⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (1 / 4)).elim_finite_subcover_image
      (fun c _ ↦ isOpen_ball (x := c) (ε := ρ)) (fun _ hx ↦ mem_biUnion hx (mem_ball_self hρ_pos))
  set F : Finset (EuclideanSpace ℝ ι) := ht_fin.toFinset
  have hF_cov : closedBall (0 : EuclideanSpace ℝ ι) (1 / 4) ⊆ ⋃ c ∈ F, ball c ρ := fun _ hx ↦ by
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion₂.mpr ⟨c, ht_fin.mem_toFinset.mpr hct, hxc⟩
  have hF_card_pos : (0 : ℝ) < (F.card : ℝ) := by
    obtain ⟨c, hcF, _⟩ := mem_iUnion₂.mp (hF_cov (mem_closedBall_self (by norm_num)))
    exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨c, hcF⟩)
  refine ⟨(F.card : ℝ) * C₁ * (T ^ N) ^ ε, ε, by positivity, hε, ?_⟩
  intro lam Lam R x₀ a v hR ha hLam hv hnn hsuper m hm ⟨y₀, hy₀_ball, hvy₀⟩ t ht
  set ρR : ℝ := R * ρ; have hρR_pos : 0 < ρR := mul_pos hR hρ_pos
  have hsub_R (z : EuclideanSpace ℝ ι) (hz : z ∈ closedBall x₀ (R / 2)) :
      closedBall z (S * ρR) ⊆ ball x₀ R := fun x hx ↦ by
    rw [mem_ball]; rw [mem_closedBall] at hz hx
    exact (dist_triangle x z x₀).trans_lt (by dsimp [ρR] at hx; nlinarith)
  have hchain (z : EuclideanSpace ℝ ι) (hz : z ∈ closedBall x₀ (R / 2)) :
      ∃ x ∈ ball z ρR, v x ≤ T ^ N * m := by
    have hy₀_cb : y₀ ∈ closedBall x₀ (R / 2) := ball_subset_closedBall hy₀_ball
    set p : ℕ → EuclideanSpace ℝ ι := fun k ↦ (1 - (k : ℝ) / N) • y₀ + ((k : ℝ) / N) • z
    have hp_mem (k : ℕ) (hk : k ≤ N) : p k ∈ closedBall x₀ (R / 2) := by
      have hk_le : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      have hk_nn : 0 ≤ (k : ℝ) / N := by positivity
      rw [mem_closedBall, dist_eq_norm] at hy₀_cb hz ⊢
      have hdiff : p k - x₀ = (1 - (k : ℝ) / N) • (y₀ - x₀) + ((k : ℝ) / N) • (z - x₀) := by
        dsimp [p]; module
      calc ‖p k - x₀‖ ≤ ‖(1 - (k : ℝ) / N) • (y₀ - x₀)‖ + ‖((k : ℝ) / N) • (z - x₀)‖ :=
            hdiff ▸ norm_add_le _ _
        _ ≤ R / 2 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hk_nn]
            nlinarith
    have hdist_step (k : ℕ) : dist (p k) (p (k + 1)) ≤ ρR / 2 := by
      have hdiff : p k - p (k + 1) = (N : ℝ)⁻¹ • (y₀ - z) := by
        dsimp [p]; rw [show 1 - ((k + 1 : ℕ) : ℝ) / N = (1 - (k : ℝ) / N) - (N : ℝ)⁻¹ by
          push_cast; field_simp [hN_pos.ne']; ring, show ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N +
          (N : ℝ)⁻¹ by push_cast; field_simp [hN_pos.ne']]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hnorm : ‖y₀ - z‖ ≤ R := by
        rw [← dist_eq_norm]; rw [mem_closedBall] at hy₀_cb hz
        linarith [dist_triangle y₀ x₀ z, dist_comm x₀ z]
      have hinv : (N : ℝ)⁻¹ ≤ ρ / 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hN_pos two_pos]
        linarith [(div_le_iff₀ hρ_pos).mp hN_ge]
      dsimp [ρR]; nlinarith [inv_nonneg.mpr hN_pos.le, dist_nonneg (x := y₀) (y := z)]
    have hind : ∀ k ≤ N, ∃ x ∈ ball (p k) ρR, v x ≤ T ^ k * m := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ ⟨y₀, by simp [p, mem_ball_self hρR_pos], by simpa using hvy₀⟩
      | succ k ih =>
        intro hk; obtain ⟨x, hx, hwx⟩ := ih (Nat.le_of_succ_le hk)
        have hcb := hsub_R (p k) (hp_mem k (Nat.le_of_succ_le hk))
        have hopen := ball_subset_closedBall.trans hcb
        obtain ⟨x', hx', hwx'⟩ := weak_lepsilon_chain_step hρR_pos hT_decay (hdist_step k)
          (hKS hρR_pos (ha.mono_set hopen) hLam (hv.continuousOn.mono hcb) (hv.mono hopen)
            (fun _ hz ↦ hnn _ (hcb hz)) (fun _ hz ↦ hsuper _ (hopen hz))
            (mul_pos (pow_pos hT_pos k) hm) ⟨x, hx, hwx⟩ hT_pos)
        exact ⟨x', hx', by rw [pow_succ', mul_assoc]; exact hwx'⟩
    simpa [p, div_self hN_pos.ne'] using hind N le_rfl
  have hunion : {x | t * m < v x} ∩ ball x₀ (R / 4) ⊆
      ⋃ c ∈ F, ({x | t * m ≤ v x} ∩ ball (x₀ + R • c) ρR) := fun x ⟨hxv, hxb⟩ ↦ by
    have hu_mem : R⁻¹ • (x - x₀) ∈ closedBall (0 : EuclideanSpace ℝ ι) (1 / 4) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      rw [mem_ball, dist_eq_norm] at hxb
      exact (mul_le_mul_of_nonneg_left hxb.le (inv_nonneg.mpr hR.le)).trans_eq
        (by field_simp [hR.ne'])
    obtain ⟨c, hcF, huc⟩ := mem_iUnion₂.mp (hF_cov hu_mem)
    refine mem_iUnion₂.mpr ⟨c, hcF, (mem_ofPred_eq ▸ hxv).le, ?_⟩
    rw [mem_ball, dist_eq_norm] at huc ⊢
    rw [show x - (x₀ + R • c) = R • (R⁻¹ • (x - x₀) - c) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel,
      norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left huc hR
  have hterm (c : EuclideanSpace ℝ ι) (hc : c ∈ F) :
      volume ({x | t * m ≤ v x} ∩ ball (x₀ + R • c) ρR) ≤
        ENNReal.ofReal (C₁ * (T ^ N) ^ ε * t ^ (-ε)) * volume (ball x₀ R) := by
    have hc4 : c ∈ closedBall (0 : EuclideanSpace ℝ ι) (1 / 4) := ht_sub (ht_fin.mem_toFinset.mp hc)
    have hcdist : dist (x₀ + R • c) x₀ ≤ R / 4 := by
      rw [mem_closedBall, dist_zero_right] at hc4
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]; nlinarith
    have hc2 : x₀ + R • c ∈ closedBall x₀ (R / 2) := by rw [mem_closedBall]; linarith
    have hcb := hsub_R (x₀ + R • c) hc2; have hopen := ball_subset_closedBall.trans hcb
    have hTN : 0 < T ^ N := pow_pos hT_pos N
    have hdec := hKS hρR_pos (ha.mono_set hopen) hLam (hv.continuousOn.mono hcb) (hv.mono hopen)
      (fun _ hx ↦ hnn _ (hcb hx)) (fun _ hx ↦ hsuper _ (hopen hx))
      (mul_pos hTN hm) (hchain _ hc2) (div_pos ht hTN)
    rw [show t / T ^ N * (T ^ N * m) = t * m by field_simp [hTN.ne']] at hdec
    have hpow : (t / T ^ N) ^ (-ε) = (T ^ N) ^ ε * t ^ (-ε) := by
      rw [Real.div_rpow ht.le hTN.le, Real.rpow_neg hTN.le, div_inv_eq_mul, mul_comm]
    exact (hdec.trans_eq (by rw [hpow, mul_assoc])).trans (mul_le_mul_right (measure_mono
      fun x hx ↦ by
        rw [mem_ball] at hx ⊢; dsimp [ρR] at hx
        exact (dist_triangle x (x₀ + R • c) x₀).trans_lt (by nlinarith)) _)
  exact ((measure_mono hunion).trans (measure_biUnion_finset_le F _)).trans
    ((Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast F.card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)]; congr 2; ring))

/-- **Concentric-ball Krylov–Safonov weak `L^ε` estimate (`sInf` form).** Valid both when
`sInf (v '' ball x₀ (R / 2)) = 0` and when it is positive. -/
theorem exists_weak_lepsilon_ball_sInf {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ ⦃lam Lam R : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball x₀ R) → (∀ x ∈ ball x₀ R, 0 ≤ v x) →
        (∀ x ∈ ball x₀ R, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0) →
        ∀ ⦃t : ℝ⦄, 0 < t →
          volume ({x | t * sInf (v '' ball x₀ (R / 2)) < v x} ∩ ball x₀ (R / 4)) ≤
            ENNReal.ofReal (C * t ^ (-ε)) * volume (ball x₀ R) := by
  obtain ⟨C, ε, hC, hε, hball⟩ := exists_weak_lepsilon_ball (ι := ι) hκ
  refine ⟨C, ε, hC, hε, fun lam Lam R x₀ a v hR ha hLam hv hnn hsuper t ht ↦ ?_⟩
  set I : ℝ := sInf (v '' ball x₀ (R / 2))
  have hne : (v '' ball x₀ (R / 2)).Nonempty := ⟨v x₀, x₀, mem_ball_self (half_pos hR), rfl⟩
  have hI_nn : 0 ≤ I := le_csInf hne fun _ ⟨x, hx, hvx⟩ ↦
    hvx ▸ hnn x (ball_subset_ball (by linarith) hx)
  set A : ℕ → Set (EuclideanSpace ℝ ι) :=
    fun k ↦ {x | t * (I + ((k : ℝ) + 1)⁻¹) < v x} ∩ ball x₀ (R / 4)
  have hmono : Monotone A := fun k₁ k₂ hk _ ⟨hvx, hxb⟩ ↦
    ⟨lt_of_le_of_lt (by gcongr : t * (I + ((k₂ : ℝ) + 1)⁻¹) ≤ t * (I + ((k₁ : ℝ) + 1)⁻¹)) hvx, hxb⟩
  have hunion : {x | t * I < v x} ∩ ball x₀ (R / 4) = ⋃ k : ℕ, A k := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, A]
    refine ⟨fun ⟨hvx, hxb⟩ ↦ ?_, fun ⟨k, hvx, hxb⟩ ↦
      ⟨by nlinarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity], hxb⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hvx) ht)
    rw [one_div] at hk; exact ⟨k, by linarith [(lt_div_iff₀ ht).mp hk], hxb⟩
  rw [hunion, hmono.measure_iUnion]; refine iSup_le fun k ↦ ?_
  have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : I < I + ((k : ℝ) + 1)⁻¹)
  exact hball hR ha hLam hv hnn hsuper (add_pos_of_nonneg_of_pos hI_nn hpos) ⟨y, hy, hlt.le⟩ ht

/-- **Unit-ball Krylov–Safonov weak `L^ε` estimate** (`x₀ = 0, R = 1`). -/
theorem exists_weak_lepsilon_unit_ball {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ ⦃lam Lam : ℝ⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ ι) 1) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball (0 : EuclideanSpace ℝ ι) 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ ι) 1, 0 ≤ v x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ ι) 1, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0) →
        ∀ ⦃t : ℝ⦄, 0 < t →
          volume ({x | t * sInf (v '' ball (0 : EuclideanSpace ℝ ι) (1 / 2)) < v x} ∩
            ball (0 : EuclideanSpace ℝ ι) (1 / 4)) ≤ ENNReal.ofReal (C * t ^ (-ε)) := by
  obtain ⟨C₀, ε, hC₀, hε, hball⟩ := exists_weak_lepsilon_ball_sInf (ι := ι) hκ
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁ : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₀ * ω₁, ε, mul_pos hC₀ hω₁, hε, fun lam Lam a v ha hLam hv hnn hsuper t ht ↦ ?_⟩
  have h := hball one_pos ha hLam hv hnn hsuper ht
  rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ ι)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact h.trans_eq (by congr 1; ring)

/-- **Pucci supersolution weak `L^ε` estimate** assuming `pucciMin lam Lam (D² v x) ≤ 0`. -/
theorem exists_weak_lepsilon_ball_pucciMin {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ ⦃lam Lam R : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → 0 < lam → lam ≤ Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball x₀ R) → (∀ x ∈ ball x₀ R, 0 ≤ v x) →
        (∀ x ∈ ball x₀ R, pucciMin lam Lam (Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ 0) →
        ∀ ⦃t : ℝ⦄, 0 < t →
          volume ({x | t * sInf (v '' ball x₀ (R / 2)) < v x} ∩ ball x₀ (R / 4)) ≤
            ENNReal.ofReal (C * t ^ (-ε)) * volume (ball x₀ R) := by
  obtain ⟨C, ε, hC, hε, hball⟩ := exists_weak_lepsilon_ball_sInf (ι := ι) hκ
  refine ⟨C, ε, hC, hε, fun lam Lam R x₀ v hR hlam hlamLam hLam hv hnn hpucci t ht ↦ ?_⟩
  obtain ⟨a, ha_ue, ha_le⟩ := exists_uniformlyEllipticOn_of_pucciMin_le hlam hlamLam hpucci
  exact hball hR ha_ue hLam hv hnn ha_le ht

end WeakLEpsilon

/-! ### Part 3: Subsolution Oscillation Lemma (`B_{1/2} ⊂ B_{3/4} ⊂ B_1`) -/

section OscillationLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma one_sub_mul_le_pow_one_sub {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast; rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1),
      show (0 : ℝ) ≤ (d : ℝ) * x ^ 2 by positivity]

private lemma oscillation_choose_theta {d : ℕ} (hd : 0 < d) {S C₁ ε : ℝ}
    (hS : 0 < S) (hC₁ : 0 < C₁) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ S * θ ≤ 1 / 2 ∧
      0 < (1 - S * θ) ^ d ∧ (1 - S * θ) ^ d < 1 ∧
      C₁ * ((1 - (1 - S * θ) ^ d)⁻¹) ^ (-ε) ≤ 1 / 2 := by
  set θ : ℝ := min (1 / (2 * S)) ((1 / (2 * C₁)) ^ ε⁻¹ / ((d : ℝ) * S))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hSθ : S * θ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hS.le).trans_eq (by field_simp [hS.ne'])
  set α : ℝ := (1 - S * θ) ^ d; have h1m : 0 < 1 - S * θ := by linarith
  have hα_lt : α < 1 := pow_lt_one₀ h1m.le (by linarith [mul_pos hS hθ]) hd.ne'
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
  refine ⟨θ, hθ, hSθ, pow_pos h1m d, hα_lt, ?_⟩
  have hbern := one_sub_mul_le_pow_one_sub (by linarith : S * θ ≤ 1) d
  have hdS : (0 : ℝ) < (d : ℝ) * S := by positivity
  have h3 : (d : ℝ) * (S * θ) ≤ (1 / (2 * C₁)) ^ ε⁻¹ := by
    rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hdS.le).trans_eq
      (mul_div_cancel₀ _ hdS.ne')
  rw [Real.inv_rpow h1mα.le, Real.rpow_neg h1mα.le, inv_inv]
  have hle := Real.rpow_le_rpow h1mα.le (by linarith : 1 - α ≤ (1 / (2 * C₁)) ^ ε⁻¹) hε.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one] at hle
  exact (mul_le_mul_of_nonneg_left hle hC₁.le).trans_eq (by field_simp [hC₁.ne'])

/-- **Concentric-ball subsolution oscillation lemma (pointwise form, exact exponent 1).** -/
theorem exists_oscillation_lemma_ball {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam R K : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → 0 ≤ K → UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball x₀ R) → (∀ x ∈ ball x₀ R, v x ≤ K) →
        (∀ x ∈ ball x₀ R, 0 ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
        ∀ x ∈ closedBall x₀ (R / 2),
          v x ≤ C * K * (volume ({y | 0 < v y} ∩ ball x₀ (3 / 4 * R))).toReal /
            (volume (ball x₀ R)).toReal := by
  let d := Fintype.card ι; have hd_pos : 0 < d := Fintype.card_pos
  set S : ℝ := 16 * √(d : ℝ); have hS_pos : 0 < S := by positivity
  have hS_gt1 : 1 < S := by dsimp [S]; linarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd_pos)]
  obtain ⟨C₁, ε, hC₁, hε, hKS⟩ := exists_ball_krylovSafonov_decay_homog (ι := ι) hκ
  obtain ⟨θ, hθ_pos, hSθ_le, hα_pos, hα_lt1, hT_decay⟩ :=
    oscillation_choose_theta hd_pos hS_pos hC₁ hε
  set α : ℝ := (1 - S * θ) ^ d; have h1m_pos : 0 < 1 - S * θ := by linarith
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set C : ℝ := 2 * (4 : ℝ) ^ d / θ ^ d
  refine ⟨C, by positivity, fun lam Lam R K x₀ a v hR hK ha hLam hv hvK hsub x hx ↦ ?_⟩
  set φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (3 / 4 * R - dist z x₀) ^ d * max (v z) 0
  have hsub34 : closedBall x₀ (3 / 4 * R) ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
  have hφ_cont : ContinuousOn φ (closedBall x₀ (3 / 4 * R)) :=
    ((continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).pow d).mul
      ((hv.continuousOn.mono hsub34).sup continuousOn_const)
  obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := (isCompact_closedBall x₀ (3 / 4 * R)).exists_isMaxOn
    ⟨x₀, mem_closedBall_self (by linarith)⟩ hφ_cont
  have hφ_nn : 0 ≤ φ x₁ := (mul_nonneg (pow_nonneg (by rw [dist_self]; linarith) d)
    (le_max_right _ _)).trans (hx₁_max (mem_closedBall_self (by linarith)))
  set V : ℝ := (volume ({y | 0 < v y} ∩ ball x₀ (3 / 4 * R))).toReal
  have hx_in : x ∈ closedBall x₀ (3 / 4 * R) := closedBall_subset_closedBall (by linarith) hx
  have hx_dist : dist x x₀ ≤ R / 2 := mem_closedBall.mp hx
  have hvolR : (volume (ball x₀ R)).toReal = R ^ d * ω₁ := by
    rw [volume_ball_scale hR x₀, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
  rcases hφ_nn.eq_or_lt with hφ0 | hφ_pos
  · exact ((le_max_left (v x) 0).trans (nonpos_of_mul_nonpos_right
      (by have h1 := hx₁_max hx_in; dsimp [φ] at h1; linarith) (pow_pos (by linarith) d))).trans
      (by positivity)
  · set d₀ : ℝ := 3 / 4 * R - dist x₁ x₀
    have hd₀_pos : 0 < d₀ := lt_of_le_of_ne
      (by have := mem_closedBall.mp hx₁_mem; dsimp [d₀]; linarith) fun h0 ↦ by
        dsimp [φ] at hφ_pos
        rw [show 3 / 4 * R - dist x₁ x₀ = d₀ from rfl, ← h0, zero_pow hd_pos.ne', zero_mul]
          at hφ_pos
        exact lt_irrefl 0 hφ_pos
    have hvx₁_pos : 0 < v x₁ := by
      by_contra hle; push Not at hle
      have : φ x₁ = 0 := by dsimp [φ]; rw [max_eq_right hle, mul_zero]
      linarith
    have hφx₁ : φ x₁ = d₀ ^ d * v x₁ := by dsimp [φ]; rw [max_eq_left hvx₁_pos.le]
    set r₀ : ℝ := θ * d₀; have hr₀_pos : 0 < r₀ := mul_pos hθ_pos hd₀_pos
    have htri_y (y : EuclideanSpace ℝ ι) (hy : y ∈ closedBall x₁ (S * r₀)) :
        dist y x₀ ≤ dist x₁ x₀ + S * θ * d₀ := by
      have h1 : dist y x₁ ≤ S * r₀ := mem_closedBall.mp hy
      dsimp [r₀] at h1; linarith [dist_triangle y x₁ x₀]
    have hcb_sub34 : closedBall x₁ (S * r₀) ⊆ ball x₀ (3 / 4 * R) := fun y hy ↦ by
      rw [mem_ball]; have h1 := htri_y y hy; have h2 := mul_pos h1m_pos hd₀_pos
      dsimp [d₀] at h1 h2; linarith
    have hcb_sub1 := hcb_sub34.trans (ball_subset_ball (by linarith : 3 / 4 * R ≤ R))
    have hv_upper (y : EuclideanSpace ℝ ι) (hy : y ∈ closedBall x₁ (S * r₀)) :
        v y ≤ α⁻¹ * v x₁ := by
      have h1 := htri_y y hy
      have h2 : α * d₀ ^ d * max (v y) 0 ≤ d₀ ^ d * v x₁ := by
        calc α * d₀ ^ d * max (v y) 0 = ((1 - S * θ) * d₀) ^ d * max (v y) 0 := by rw [mul_pow]
          _ ≤ φ y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (mul_nonneg h1m_pos.le hd₀_pos.le) (by dsimp [d₀] at h1 ⊢; linarith) d)
              (le_max_right _ _)
          _ ≤ d₀ ^ d * v x₁ := hφx₁ ▸ hx₁_max (ball_subset_closedBall (hcb_sub34 hy))
      exact (le_max_left (v y) 0).trans
        ((le_inv_mul_iff₀ hα_pos).mpr (by nlinarith [pow_pos hd₀_pos d]))
    set u : EuclideanSpace ℝ ι → ℝ := fun y ↦ α⁻¹ * v x₁ - v y
    have hopen := ball_subset_closedBall.trans hcb_sub1
    have hu_super : ∀ y ∈ ball x₁ (S * r₀), ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 := fun y hy ↦ by
      rw [show fderiv ℝ (fderiv ℝ u) y = -fderiv ℝ (fderiv ℝ v) y by
        rw [show fderiv ℝ u = fun z ↦ -fderiv ℝ v z from
          funext fun _ ↦ fderiv_const_sub (α⁻¹ * v x₁)]; exact fderiv_neg]
      simp only [neg_apply, mul_neg, Finset.sum_neg_distrib, neg_nonpos]; exact hsub y (hopen hy)
    set s : ℝ := (α⁻¹ - 1) * v x₁
    have hs_pos : 0 < s := mul_pos (sub_pos.mpr ((one_lt_inv₀ hα_pos).mpr hα_lt1)) hvx₁_pos
    have hTs : (1 - α)⁻¹ * s = α⁻¹ * v x₁ := by dsimp [s]; field_simp [h1mα_pos.ne', hα_pos.ne']
    have hdec := hKS (u := u) hr₀_pos (ha.mono_set hopen) hLam
      (continuousOn_const.sub (hv.continuousOn.mono hcb_sub1))
      (contDiffOn_const.sub (hv.mono hopen)) (fun y hy ↦ sub_nonneg.mpr (hv_upper y hy))
      hu_super hs_pos ⟨x₁, mem_ball_self hr₀_pos, by dsimp [u, s]; linarith⟩ (inv_pos.mpr h1mα_pos)
    rw [show {y | (1 - α)⁻¹ * s ≤ u y} = {y | v y ≤ 0} by
      ext y; simp only [mem_ofPred_eq, hTs, u]; constructor <;> intro h <;> linarith] at hdec
    have hfin_r0 : volume (ball x₁ r₀) ≠ ⊤ := measure_ball_lt_top.ne
    have hfin_le := ne_top_of_le_ne_top hfin_r0 (measure_mono (inter_subset_right :
      {y | v y ≤ 0} ∩ ball x₁ r₀ ⊆ _))
    have hfin_gt := ne_top_of_le_ne_top hfin_r0 (measure_mono (inter_subset_right :
      {y | 0 < v y} ∩ ball x₁ r₀ ⊆ _))
    have hsum_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_le, hfin_gt⟩)
      ((measure_mono fun y (hy : y ∈ ball x₁ r₀) ↦
        (le_or_gt (v y) 0).elim (fun h ↦ Or.inl ⟨h, hy⟩) (fun h ↦ Or.inr ⟨h, hy⟩)).trans
        (measure_union_le ({y | v y ≤ 0} ∩ ball x₁ r₀) ({y | 0 < v y} ∩ ball x₁ r₀)))
    rw [ENNReal.toReal_add hfin_le hfin_gt] at hsum_r
    have hdec_r : (volume ({y | v y ≤ 0} ∩ ball x₁ r₀)).toReal ≤
        (1 / 2 : ℝ) * (volume (ball x₁ r₀)).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_r0)
          (hdec.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hT_decay) _))
    have hgt_mono : (volume ({y | 0 < v y} ∩ ball x₁ r₀)).toReal ≤ V := ENNReal.toReal_mono
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
      (measure_mono (inter_subset_inter_right _
        ((ball_subset_ball (by nlinarith)).trans (ball_subset_closedBall.trans hcb_sub34))))
    have hvol_r0 : (volume (ball x₁ r₀)).toReal = θ ^ d * d₀ ^ d * ω₁ := by
      rw [volume_ball_scale hr₀_pos x₁, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le d), mul_pow]
    have hd0_bound : d₀ ^ d * ω₁ ≤ 2 * V / θ ^ d := by rw [le_div_iff₀ (pow_pos hθ_pos d)]; linarith
    have h4_le : (R / 4) ^ d * max (v x) 0 ≤ d₀ ^ d * K :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) d)
        (le_max_right _ _)).trans ((hx₁_max hx_in).trans (hφx₁ ▸
          mul_le_mul_of_nonneg_left (hvK x₁ (hsub34 hx₁_mem)) (pow_nonneg hd₀_pos.le d)))
    have hRv : R ^ d * v x ≤ (4 : ℝ) ^ d * (d₀ ^ d * K) := by
      have hmul := mul_le_mul_of_nonneg_left h4_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ d)
      rw [← mul_assoc, ← mul_pow, show (4 : ℝ) * (R / 4) = R by ring] at hmul
      exact (mul_le_mul_of_nonneg_left (le_max_left (v x) 0) (pow_nonneg hR.le d)).trans hmul
    rw [le_div_iff₀ (by rw [hvolR]; positivity), hvolR]
    calc v x * (R ^ d * ω₁) = (R ^ d * v x) * ω₁ := by ring
      _ ≤ (4 : ℝ) ^ d * K * (d₀ ^ d * ω₁) :=
          (mul_le_mul_of_nonneg_right hRv hω₁_pos.le).trans_eq (by ring)
      _ ≤ C * K * V := (mul_le_mul_of_nonneg_left hd0_bound (by positivity)).trans_eq
          (by dsimp [C]; ring)

/-- **Concentric-ball subsolution oscillation lemma (`sSup` form)** on both `ball x₀ (R / 2)` and
`closedBall x₀ (R / 2)`. -/
theorem exists_oscillation_lemma_ball_sSup {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam R K : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → 0 ≤ K → UniformlyEllipticOn (ball x₀ R) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball x₀ R) → (∀ x ∈ ball x₀ R, v x ≤ K) →
        (∀ x ∈ ball x₀ R, 0 ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
        sSup (v '' ball x₀ (R / 2)) ≤
            C * K * (volume ({y | 0 < v y} ∩ ball x₀ (3 / 4 * R))).toReal /
              (volume (ball x₀ R)).toReal ∧
          sSup (v '' closedBall x₀ (R / 2)) ≤
            C * K * (volume ({y | 0 < v y} ∩ ball x₀ (3 / 4 * R))).toReal /
              (volume (ball x₀ R)).toReal := by
  obtain ⟨C, hC, hball⟩ := exists_oscillation_lemma_ball (ι := ι) hκ
  refine ⟨C, hC, fun lam Lam R K x₀ a v hR hK ha hLam hv hvK hsub ↦ ⟨?_, ?_⟩⟩
  · refine csSup_le ⟨v x₀, x₀, mem_ball_self (half_pos hR), rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hball hR hK ha hLam hv hvK hsub x (ball_subset_closedBall hx)
  · refine csSup_le ⟨v x₀, x₀, mem_closedBall_self (half_pos hR).le, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hball hR hK ha hLam hv hvK hsub x hx

/-- **Unit-ball subsolution oscillation lemma** (`x₀ = 0, R = 1, K = 1`). -/
theorem exists_oscillation_lemma_unit_ball {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam : ℝ⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ ι) 1) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball (0 : EuclideanSpace ℝ ι) 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ ι) 1, v x ≤ 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ ι) 1, 0 ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
        sSup (v '' ball (0 : EuclideanSpace ℝ ι) (1 / 2)) ≤
          C * (volume ({x | 0 < v x} ∩ ball (0 : EuclideanSpace ℝ ι) (3 / 4))).toReal := by
  obtain ⟨C₀, hC₀, hball⟩ := exists_oscillation_lemma_ball_sSup (ι := ι) hκ
  set ω₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ ι) 1)).toReal
  have hω₁ : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₀ / ω₁, div_pos hC₀ hω₁, fun lam Lam a v ha hLam hv hv1 hsub ↦ ?_⟩
  simpa [mul_one, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, ω₁] using
    (hball one_pos zero_le_one ha hLam hv hv1 hsub).1

/-- **Pucci subsolution oscillation lemma** assuming `0 ≤ pucciMax lam Lam (D² v x)`. -/
theorem exists_oscillation_lemma_ball_pucciMax {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam R K : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃v : EuclideanSpace ℝ ι → ℝ⦄,
        0 < R → 0 ≤ K → 0 < lam → lam ≤ Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 v (ball x₀ R) → (∀ x ∈ ball x₀ R, v x ≤ K) →
        (∀ x ∈ ball x₀ R, 0 ≤ pucciMax lam Lam (Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) →
        ∀ x ∈ closedBall x₀ (R / 2),
          v x ≤ C * K * (volume ({y | 0 < v y} ∩ ball x₀ (3 / 4 * R))).toReal /
            (volume (ball x₀ R)).toReal := by
  obtain ⟨C, hC, hball⟩ := exists_oscillation_lemma_ball (ι := ι) hκ
  refine ⟨C, hC, fun lam Lam R K x₀ v hR hK hlam hlamLam hLam hv hvK hpucci x hx ↦ ?_⟩
  obtain ⟨a, ha_ue, ha_ge⟩ := exists_uniformlyEllipticOn_of_le_pucciMax hlam hlamLam hpucci
  exact hball hR hK ha_ue hLam hv hvK ha_ge x hx

end OscillationLemma

/-! ### Part 4: Harmonic and Subharmonic Mean-Value Specializations -/

section HarmonicMeanValue

variable {ι : Type*} [Fintype ι]

/-- **Weak `L^1` estimate for nonnegative harmonic functions** (`ball x₀ R`, sharp `t⁻¹`). -/
theorem harmonic_weak_l1_ball {R : ℝ} (hR : 0 < R) {x₀ : EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι → ℝ} (hh : HarmonicOnNhd h (ball x₀ R))
    (hnonneg : ∀ x ∈ ball x₀ R, 0 ≤ h x) {t : ℝ} (ht : 0 < t) :
    volume ({x | t * sInf (h '' ball x₀ (R / 2)) < h x} ∩ ball x₀ (R / 4)) ≤
      ENNReal.ofReal t⁻¹ * volume (ball x₀ R) := by
  let d := Fintype.card ι; set I : ℝ := sInf (h '' ball x₀ (R / 2))
  have hne : (h '' ball x₀ (R / 2)).Nonempty := ⟨h x₀, x₀, mem_ball_self (half_pos hR), rfl⟩
  have hI_nn : 0 ≤ I :=
    le_csInf hne fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hnonneg x (ball_subset_ball (by linarith) hx)
  have hint_ball {c : EuclideanSpace ℝ ι} {r : ℝ} (hsub : closedBall c r ⊆ ball x₀ R) :
      IntegrableOn h (ball c r) volume :=
    ((hh.mono hsub).contDiffOn.continuousOn.integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hmv_mono {a b : EuclideanSpace ℝ ι} {r₁ r₂ : ℝ} (h12 : ball a r₁ ⊆ ball b r₂)
      (hcb : closedBall b r₂ ⊆ ball x₀ R) :
      ∫ z in ball a r₁, h z ≤ volume.real (ball b r₂) * h b := by
    rw [← smul_eq_mul, ← (hh.mono hcb).setIntegral_ball_eq (μ := volume)]
    exact setIntegral_mono_set (hint_ball hcb) ((ae_restrict_iff' measurableSet_ball).mpr
      (ae_of_all _ fun z hz ↦ hnonneg z (hcb (ball_subset_closedBall hz)))) h12.eventuallySubset
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ ι) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvolR_pos : 0 < volume.real (ball x₀ R) := by rw [volume_real_ball_scale x₀ hR]; positivity
  have hint_le (y : EuclideanSpace ℝ ι) (hy : y ∈ ball x₀ (R / 2)) :
      ∫ z in ball x₀ (R / 4), h z ≤ volume.real (ball x₀ R) * h y := by
    set m : EuclideanSpace ℝ ι := (2⁻¹ : ℝ) • (y + x₀)
    have hdm (a b : EuclideanSpace ℝ ι) (hm : m = (2⁻¹ : ℝ) • (a + b)) (hd : dist a b < R / 2) :
        dist m b < R / 4 := by
      rw [dist_eq_norm, show m - b = (2⁻¹ : ℝ) • (a - b) by rw [hm]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]; rw [dist_eq_norm] at hd; linarith
    have hdm_x0 := hdm y x₀ rfl (mem_ball.mp hy)
    have hdm_y := hdm x₀ y (by rw [add_comm]) (by rw [dist_comm]; exact mem_ball.mp hy)
    have hsub_m : closedBall m (R / 2) ⊆ ball x₀ R := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [mem_ball]; linarith [dist_triangle z m x₀]
    have hsub_y : closedBall y (R / 2) ⊆ ball x₀ R := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [mem_ball] at hy ⊢; linarith [dist_triangle z y x₀]
    have hstep2 : volume.real (ball m (R / 4)) * h m ≤ volume.real (ball y (R / 2)) * h y := by
      rw [← smul_eq_mul, ← (hh.mono ((closedBall_subset_closedBall (by linarith)).trans hsub_m)
        ).setIntegral_ball_eq (μ := volume)]
      exact hmv_mono (fun z hz ↦ by rw [mem_ball] at hz ⊢; linarith [dist_triangle z m y]) hsub_y
    have hm_le : h m ≤ (2 : ℝ) ^ d * h y := by
      rw [volume_real_ball_scale m (by positivity), volume_real_ball_scale y (by positivity),
        show (R / 2) ^ d = (2 : ℝ) ^ d * (R / 4) ^ d by rw [← mul_pow]; congr 1; ring] at hstep2
      nlinarith [show 0 < (R / 4) ^ d * volume.real (ball (0 : EuclideanSpace ℝ ι) 1) by positivity]
    exact (hmv_mono (fun z hz ↦ by
      rw [mem_ball] at hz ⊢; linarith [dist_triangle z x₀ m, dist_comm x₀ m]) hsub_m).trans
      ((mul_le_mul_of_nonneg_left hm_le measureReal_nonneg).trans_eq (by
        rw [← mul_assoc]; congr 1
        rw [volume_real_ball_scale m (by positivity), volume_real_ball_scale x₀ hR,
          mul_right_comm, ← mul_pow, div_mul_cancel₀ _ two_ne_zero]))
  have hint_le_I : ∫ z in ball x₀ (R / 4), h z ≤ volume.real (ball x₀ R) * I := by
    rw [mul_comm, ← div_le_iff₀ hvolR_pos]; refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩; exact (div_le_iff₀ hvolR_pos).mpr (by rw [mul_comm]; exact hint_le y hy)
  set E : Set (EuclideanSpace ℝ ι) := {x | t * I < h x} ∩ ball x₀ (R / 4)
  have hE_meas : MeasurableSet E :=
    measurableSet_gt_inter_ball (hh.contDiffOn.continuousOn.mono (ball_subset_ball (by linarith)))
  have hint_R4 := hint_ball (closedBall_subset_ball (by linarith) : closedBall x₀ (R / 4) ⊆ _)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (ball x₀ (R / 4))] h :=
    (ae_restrict_iff' measurableSet_ball).mpr
      (ae_of_all _ fun z hz ↦ hnonneg z (ball_subset_ball (by linarith) hz))
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_R4).mp (le_antisymm
      (by simpa [← hI0] using hint_le_I) (setIntegral_nonneg measurableSet_ball fun z hz ↦
        hnonneg z (ball_subset_ball (by linarith) hz)))
    rw [Filter.EventuallyEq, ae_iff] at hae0
    have h1 : volume.restrict (ball x₀ (R / 4)) E = 0 :=
      measure_mono_null (fun x hx ↦ ne_of_gt (by simpa [E, ← hI0] using hx.1)) hae0
    rw [Measure.restrict_apply hE_meas, inter_eq_left.mpr inter_subset_right] at h1
    rw [h1]; exact bot_le
  · have hfin_E : volume E ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hmarkov : t * I * volume.real E ≤ ∫ z in ball x₀ (R / 4), h z := by
      rw [show t * I * volume.real E = ∫ _ in E, (t * I) by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact (setIntegral_mono_on (integrableOn_const (hs := hfin_E))
        (hint_R4.mono_set inter_subset_right) hE_meas fun _ hz ↦ hz.1.le).trans
        (setIntegral_mono_set hint_R4 hnn_ae inter_subset_right.eventuallySubset)
    rw [← ENNReal.ofReal_toReal hfin_E, ← measureReal_def,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := x₀) (r := R)).ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (((le_div_iff₀' (mul_pos ht hI_pos)).mpr
      (hmarkov.trans hint_le_I)).trans_eq (by field_simp [ht.ne', hI_pos.ne']))

/-- **Oscillation estimate for `C²` subharmonic functions** with exact constant `4 ^ card ι`. -/
theorem subharmonic_oscillation_ball {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    {x₀ : EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball x₀ R)) (hΔ : ∀ x ∈ ball x₀ R, 0 ≤ Δ v x)
    (hvK : ∀ x ∈ ball x₀ R, v x ≤ K) {x : EuclideanSpace ℝ ι} (hx : x ∈ closedBall x₀ (R / 2)) :
    v x ≤ (4 : ℝ) ^ Fintype.card ι * K *
      (volume ({y | 0 < v y} ∩ ball x₀ (3 / 4 * R))).toReal / (volume (ball x₀ R)).toReal := by
  let d := Fintype.card ι
  have hcb_sub : closedBall x (R / 4) ⊆ ball x₀ R := fun z hz ↦ by
    rw [mem_closedBall] at hx hz; rw [mem_ball]; linarith [dist_triangle z x x₀]
  have hball_sub34 : ball x (R / 4) ⊆ ball x₀ (3 / 4 * R) := fun z hz ↦ by
    rw [mem_closedBall] at hx; rw [mem_ball] at hz ⊢; linarith [dist_triangle z x x₀]
  have hball_sub := ball_subset_closedBall.trans hcb_sub
  set P : Set (EuclideanSpace ℝ ι) := {y | 0 < v y} ∩ ball x₀ (3 / 4 * R)
  have hP_meas : MeasurableSet P :=
    measurableSet_gt_inter_ball (hv.continuousOn.mono (ball_subset_ball (by linarith)))
  have hint_le : volume.real (ball x (R / 4)) * v x ≤ K * volume.real P :=
    calc volume.real (ball x (R / 4)) * v x ≤ ∫ z in ball x (R / 4), v z :=
          TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
            (hv.mono hball_sub) (hv.continuousOn.mono hcb_sub) (fun z hz ↦ hΔ z (hball_sub hz))
      _ ≤ ∫ z in ball x (R / 4), P.indicator (fun _ ↦ K) z := setIntegral_mono_on
            (((hv.continuousOn.mono hcb_sub).integrableOn_compact
              (isCompact_closedBall x (R / 4))).mono_set ball_subset_closedBall)
            ((integrableOn_const (hs := measure_ball_lt_top.ne)).indicator hP_meas)
            measurableSet_ball fun z hz ↦ by
              by_cases hzP : z ∈ P
              · rw [indicator_of_mem hzP]; exact hvK z (hball_sub hz)
              · rw [indicator_of_notMem hzP]; by_contra hpos; push Not at hpos
                exact hzP ⟨hpos, hball_sub34 hz⟩
      _ = volume.real (ball x (R / 4) ∩ P) * K := by
          rw [setIntegral_indicator hP_meas, setIntegral_const, smul_eq_mul]
      _ ≤ K * volume.real P := (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono
            (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
            (measure_mono inter_subset_right)) hK).trans_eq (mul_comm _ _)
  have hvol_eq : volume.real (ball x (R / 4)) = (1 / 4 : ℝ) ^ d * volume.real (ball x₀ R) := by
    rw [volume_real_ball_scale x (by positivity), volume_real_ball_scale x₀ hR,
      show (R / 4) ^ d = (1 / 4 : ℝ) ^ d * R ^ d by rw [← mul_pow]; congr 1; ring]; ring
  rw [hvol_eq, measureReal_def, measureReal_def] at hint_le
  rw [le_div_iff₀ (ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne)]
  have h2 := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ d)
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_pow,
    one_mul] at h2
  linarith

end HarmonicMeanValue

/-! ### Part 5: Non-Vacuity `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private theorem harmonic_const_one_witness :
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    HarmonicOnNhd v (ball 0 1) ∧ (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ v x) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        pucciMin 1 2 (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ v) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ 0) := by
  refine ⟨harmonicOnNhd_const 1, fun _ _ ↦ zero_le_one, fun x _ ↦ ?_⟩
  rw [show (Matrix.of fun i j : Fin 2 ↦ fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
    (1 : ℝ))) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 0 by ext i j; simp,
    pucciMin_zero]

private theorem subharmonic_quad_witness :
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1 / 2
    ContDiffOn ℝ 2 v (ball 0 1) ∧ (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v x ≤ 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ Δ v x) := by
  refine ⟨(((contDiff_norm_sq ℝ).of_le le_top).sub contDiff_const).contDiffOn, fun x hx ↦ by
    have : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    nlinarith [norm_nonneg x], fun x _ ↦ ?_⟩
  have h1 := (((contDiff_norm_sq ℝ).of_le le_top).contDiffAt (x := x)).laplacian_sub
    (contDiff_const.contDiffAt : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ)) x)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - (1 / 2 : ℝ)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) - fun _ ↦ (1 / 2 : ℝ) := rfl
  change 0 ≤ Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - (1 / 2 : ℝ)) x
  rw [hfun, h1, TauCeti.laplacian_norm_sq, laplacian_const, finrank_euclideanSpace_fin]; norm_num

private theorem neg_quad_not_subharmonic_witness :
    ¬ (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        0 ≤ Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(‖y‖ ^ 2)) x) := fun h ↦ by
  have h0 := h 0 (mem_ball_self one_pos)
  change 0 ≤ Δ (-(fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)) 0 at h0
  rw [laplacian_neg, Pi.neg_apply, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin] at h0
  norm_num at h0

end Witnesses

end PaperLib.FullyNonlinearElliptic
