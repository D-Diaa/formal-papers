/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.OseenSmoothBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponent-Aware Renormalization of Smooth Time-Periodic Oseen Solutions

This module defines the exponent-aware polynomial renormalization (`renormU`, `renormDu`, `renormP`)
of smooth frequency-localized time-periodic Oseen solutions on $\mathbb{T}_1 \times \mathbb{R}^3$:

1. For $q \ge 4$, subtracts the trace-preserving, $e_1$-column-annihilating projection
   `projMat (duMean lam F)` from $Du$ and the corresponding linear flow from $u$.
2. For $q \ge 2$, subtracts the constant shift `renormConstU` from $u$.
3. For $q \ge 3$, subtracts the spatially constant time-dependent pressure shift `renormShiftP`.
4. Preserves exact linearity, divergence-freeness, $\partial_{x_1} u$, the pointwise Oseen PDE,
   all space-time and slicewise weak derivatives, and coincides identically with the unrenormalized
   smooth fields in every regime where a global mixed $L^q_t L^r_x$ estimate holds.
-/

public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Renormalization Definitions and Algebraic Properties -/

section RenormDefs

/-- Continuity of the quotient lift of a continuous $1$-periodic function $\mathbb{R} \to F$. -/
lemma continuous_periodic_lift_one {F : Type*} [TopologicalSpace F]
    {φ : ℝ → F} (hper : Function.Periodic φ 1) (hφ : Continuous φ) :
    Continuous hper.lift := by
  refine (QuotientAddGroup.isOpenMap_coe.isQuotientMap continuous_quotient_mk'
    QuotientAddGroup.mk_surjective).continuous_iff.2 ?_
  have heq : hper.lift ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = φ := funext hper.lift_coe
  rwa [heq]

/-- Haar time average of the weighted ball average `smoothUAvg` over $\mathbb{T}_1$. -/
noncomputable def uMean (lam : ℝ) (F : AnnulusTrigPoly) : Vec3C :=
  ∫ s : AddCircle (1 : ℝ), (periodic_smoothUAvg lam F).lift s ∂(@AddCircle.haarAddCircle 1 _)

/-- Definitional unfolding of `uMean`. -/
lemma uMean_def (lam : ℝ) (F : AnnulusTrigPoly) :
    uMean lam F =
      ∫ s : AddCircle (1 : ℝ), (periodic_smoothUAvg lam F).lift s
        ∂(@AddCircle.haarAddCircle 1 _) := by rfl

/-- Haar time average of the weighted ball average `smoothDuAvg` over $\mathbb{T}_1$. -/
noncomputable def duMean (lam : ℝ) (F : AnnulusTrigPoly) : Mat3C :=
  ∫ s : AddCircle (1 : ℝ), (periodic_smoothDuAvg lam F).lift s ∂(@AddCircle.haarAddCircle 1 _)

/-- Definitional unfolding of `duMean`. -/
lemma duMean_def (lam : ℝ) (F : AnnulusTrigPoly) :
    duMean lam F =
      ∫ s : AddCircle (1 : ℝ), (periodic_smoothDuAvg lam F).lift s
        ∂(@AddCircle.haarAddCircle 1 _) := by rfl

/-- Linear projection on $\mathbb{C}^{3 \times 3}$ that annihilates column $0$ while preserving
the trace `divOfGrad`: sets column $0$ to $0$ and adds $A_{0,0}/2$ to entries $(1, 1)$ and
$(2, 2)$. -/
noncomputable def projMat (A : Mat3C) : Mat3C :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    if p.2 = 0 then 0
    else if p = (1, 1) then A (1, 1) + A (0, 0) / 2
    else if p = (2, 2) then A (2, 2) + A (0, 0) / 2
    else A p

/-- Entrywise evaluation of `projMat`. -/
lemma projMat_apply (A : Mat3C) (p : Fin 3 × Fin 3) :
    projMat A p =
      if p.2 = 0 then 0
      else if p = (1, 1) then A (1, 1) + A (0, 0) / 2
      else if p = (2, 2) then A (2, 2) + A (0, 0) / 2
      else A p := by rfl

/-- Subtraction linearity of `projMat`. -/
lemma projMat_sub (A B : Mat3C) : projMat (A - B) = projMat A - projMat B := by
  ext ⟨j, k⟩
  fin_cases j <;> fin_cases k <;> simp [projMat_apply] <;> ring

/-- The zeroth column of `projMat A` vanishes identically. -/
@[simp] lemma gradCol_projMat_zero (A : Mat3C) : gradCol (projMat A) 0 = 0 := by
  ext j
  simp [projMat_apply]

/-- `projMat` preserves the trace divergence `divOfGrad`. -/
@[simp] lemma divOfGrad_projMat (A : Mat3C) : divOfGrad (projMat A) = divOfGrad A := by
  rw [divOfGrad_def, divOfGrad_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [projMat_apply, Fin.isValue, ↓reduceIte, Prod.mk.injEq, one_ne_zero,
    and_self, Fin.reduceEq]
  ring

/-- Distance from `A` to `projMat A` is controlled by column $0$:
$\|A - \mathrm{projMat}(A)\| \le 2 \|A_{\cdot, 0}\|$. -/
lemma norm_sub_projMat_le (A : Mat3C) :
    ‖A - projMat A‖ ≤ 2 * ‖gradCol A 0‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, projMat_apply, gradCol_apply, Fin.isValue, ↓reduceIte,
    Prod.mk.injEq, Fin.reduceEq, and_false, false_and, and_self, sub_zero, sub_self, norm_zero,
    zero_pow two_ne_zero, add_zero]
  have h1 : ‖A (1, 1) - (A (1, 1) + A (0, 0) / 2)‖ ^ 2 = ‖A (0, 0)‖ ^ 2 / 4 := by
    have heq : A (1, 1) - (A (1, 1) + A (0, 0) / 2) = -(A (0, 0) / 2) := by ring
    rw [heq, norm_neg, norm_div, Complex.norm_ofNat, div_pow]
    norm_num
  have h2 : ‖A (2, 2) - (A (2, 2) + A (0, 0) / 2)‖ ^ 2 = ‖A (0, 0)‖ ^ 2 / 4 := by
    have heq : A (2, 2) - (A (2, 2) + A (0, 0) / 2) = -(A (0, 0) / 2) := by ring
    rw [heq, norm_neg, norm_div, Complex.norm_ofNat, div_pow]
    norm_num
  rw [h1, h2]
  nlinarith [sq_nonneg ‖A (0, 0)‖, sq_nonneg ‖A (1, 0)‖, sq_nonneg ‖A (2, 0)‖]

/-- Constant gradient renormalization matrix: $0$ for $q < 4$, `projMat (duMean lam F)` for
$q \ge 4$. -/
noncomputable def renormMat (q lam : ℝ) (F : AnnulusTrigPoly) : Mat3C :=
  if q < 4 then 0 else projMat (duMean lam F)

/-- Definitional unfolding of `renormMat`. -/
lemma renormMat_def (q lam : ℝ) (F : AnnulusTrigPoly) :
    renormMat q lam F = if q < 4 then 0 else projMat (duMean lam F) := by rfl

/-- Constant velocity renormalization vector: $0$ for $q < 2$, otherwise chosen so that the
weighted ball average of `renormU` has zero Haar time mean. -/
noncomputable def renormConstU (q lam : ℝ) (F : AnnulusTrigPoly) : Vec3C :=
  if q < 2 then 0
  else uMean lam F -
    ∫ y : Euclid3, oseenUnitBallBump.normed volume y • directionalConvect y (renormMat q lam F)

/-- Definitional unfolding of `renormConstU`. -/
lemma renormConstU_def (q lam : ℝ) (F : AnnulusTrigPoly) :
    renormConstU q lam F =
      if q < 2 then 0
      else uMean lam F -
        ∫ y : Euclid3,
          oseenUnitBallBump.normed volume y • directionalConvect y (renormMat q lam F) := by rfl

/-- Time-dependent spatially constant pressure renormalization: $0$ for $q < 3$, otherwise the
weighted $B_1$-ball average of `smoothP`. -/
noncomputable def renormShiftP (q : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) : ℂ :=
  if q < 3 then 0 else ∫ y : Euclid3, oseenUnitBallBump.normed volume y • smoothP F (t, y)

/-- Definitional unfolding of `renormShiftP`. -/
lemma renormShiftP_def (q : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) :
    renormShiftP q F t =
      if q < 3 then 0 else
        ∫ y : Euclid3, oseenUnitBallBump.normed volume y • smoothP F (t, y) := by rfl

/-- Renormalized smooth velocity field. -/
noncomputable def renormU (q lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) : Vec3C :=
  smoothU lam F z - directionalConvect z.2 (renormMat q lam F) - renormConstU q lam F

/-- Renormalized smooth velocity gradient field. -/
noncomputable def renormDu (q lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) : Mat3C :=
  smoothDu lam F z - renormMat q lam F

/-- Renormalized smooth pressure field. -/
noncomputable def renormP (q : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) : ℂ :=
  smoothP F z - renormShiftP q F z.1

/-- Pointwise unfolding of `renormU`. -/
lemma renormU_apply (q lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    renormU q lam F z =
      smoothU lam F z - directionalConvect z.2 (renormMat q lam F) - renormConstU q lam F := by
  rfl

/-- Pointwise unfolding of `renormDu`. -/
lemma renormDu_apply (q lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    renormDu q lam F z = smoothDu lam F z - renormMat q lam F := by rfl

/-- Pointwise unfolding of `renormP`. -/
lemma renormP_apply (q : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    renormP q F z = smoothP F z - renormShiftP q F z.1 := by rfl

/-- For $q < 4$, `renormDu` coincides identically with `smoothDu`. -/
lemma renormDu_eq_smoothDu {q : ℝ} (hq4 : q < 4) (lam : ℝ) (F : AnnulusTrigPoly) :
    renormDu q lam F = smoothDu lam F := by
  ext z p
  simp [renormDu_apply, renormMat_def, hq4]

/-- For $q < 3$, `renormP` coincides identically with `smoothP`. -/
lemma renormP_eq_smoothP {q : ℝ} (hq3 : q < 3) (F : AnnulusTrigPoly) :
    renormP q F = smoothP F := by
  ext z
  simp [renormP_apply, renormShiftP_def, hq3]

/-- For $q < 2$, `renormU` coincides identically with `smoothU`. -/
lemma renormU_eq_smoothU {q : ℝ} (hq2 : q < 2) (lam : ℝ) (F : AnnulusTrigPoly) :
    renormU q lam F = smoothU lam F := by
  have hq4 : q < 4 := by linarith
  ext z j
  simp [renormU_apply, renormMat_def, renormConstU_def, hq2, hq4]

/-- Integrability of `oseenUnitBallBump.normed volume y • smoothU lam F (t, y)` over
$\mathbb{R}^3$. -/
lemma integrable_unitBallWeight_smul_smoothU (lam : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    Integrable (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y • smoothU lam F (t, y))
      volume :=
  ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
    (contDiff_smoothU_slice lam F t).continuous).integrable_of_hasCompactSupport
    (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right

/-- Integrability of `oseenUnitBallBump.normed volume y • smoothDu lam F (t, y)` over
$\mathbb{R}^3$. -/
lemma integrable_unitBallWeight_smul_smoothDu (lam : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    Integrable (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y • smoothDu lam F (t, y))
      volume :=
  ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
    (contDiff_smoothDu_slice lam F t).continuous).integrable_of_hasCompactSupport
    (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right

/-- Integrability of `oseenUnitBallBump.normed volume y • smoothP F (t, y)` over
$\mathbb{R}^3$. -/
lemma integrable_unitBallWeight_smul_smoothP (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    Integrable (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y • smoothP F (t, y))
      volume :=
  ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
    (contDiff_smoothP_slice F t).continuous).integrable_of_hasCompactSupport
    (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right

/-- Integrability of `oseenUnitBallBump.normed volume y • directionalConvect y A` over
$\mathbb{R}^3$. -/
lemma integrable_unitBallWeight_smul_convect (A : Mat3C) :
    Integrable (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y • directionalConvect y A)
      volume :=
  ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
    (continuous_directionalConvect.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right

/-- Continuity of the lifted weighted ball average `(periodic_smoothUAvg lam F).lift`. -/
lemma continuous_smoothUAvg_lift (lam : ℝ) (F : AnnulusTrigPoly) :
    Continuous (periodic_smoothUAvg lam F).lift :=
  continuous_periodic_lift_one (periodic_smoothUAvg lam F)
    (smoothUAvg_contDiff_and_deriv lam F).1.continuous

/-- Continuity of the lifted weighted ball average `(periodic_smoothDuAvg lam F).lift`. -/
lemma continuous_smoothDuAvg_lift (lam : ℝ) (F : AnnulusTrigPoly) :
    Continuous (periodic_smoothDuAvg lam F).lift :=
  continuous_periodic_lift_one (periodic_smoothDuAvg lam F)
    (smoothDuAvg_contDiff_and_deriv lam F).1.continuous

private lemma smoothUAvg_sub (lam : ℝ) (F G : AnnulusTrigPoly) (t : ℝ) :
    smoothUAvg lam (F.sub G) t = smoothUAvg lam F t - smoothUAvg lam G t := by
  simp only [smoothUAvg_def]
  have heq : (fun y : Euclid3 ↦
        oseenUnitBallBump.normed volume y • smoothU lam (F.sub G) ((t : AddCircle (1 : ℝ)), y)) =
      fun y ↦ oseenUnitBallBump.normed volume y • smoothU lam F ((t : AddCircle (1 : ℝ)), y) -
        oseenUnitBallBump.normed volume y • smoothU lam G ((t : AddCircle (1 : ℝ)), y) := by
    ext y
    rw [smoothU_sub, smul_sub]
  rw [heq, integral_sub (integrable_unitBallWeight_smul_smoothU lam F _)
    (integrable_unitBallWeight_smul_smoothU lam G _)]

private lemma smoothDuAvg_sub (lam : ℝ) (F G : AnnulusTrigPoly) (t : ℝ) :
    smoothDuAvg lam (F.sub G) t = smoothDuAvg lam F t - smoothDuAvg lam G t := by
  simp only [smoothDuAvg_def]
  have heq : (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y •
        smoothDu lam (F.sub G) ((t : AddCircle (1 : ℝ)), y)) =
      fun y ↦
        oseenUnitBallBump.normed volume y • smoothDu lam F ((t : AddCircle (1 : ℝ)), y) -
        oseenUnitBallBump.normed volume y • smoothDu lam G ((t : AddCircle (1 : ℝ)), y) := by
    ext y
    rw [smoothDu_sub, smul_sub]
  rw [heq, integral_sub (integrable_unitBallWeight_smul_smoothDu lam F _)
    (integrable_unitBallWeight_smul_smoothDu lam G _)]

private lemma uMean_sub (lam : ℝ) (F G : AnnulusTrigPoly) :
    uMean lam (F.sub G) = uMean lam F - uMean lam G := by
  simp only [uMean_def]
  have heq : (periodic_smoothUAvg lam (F.sub G)).lift =
      fun s ↦ (periodic_smoothUAvg lam F).lift s - (periodic_smoothUAvg lam G).lift s := by
    ext s j
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [(periodic_smoothUAvg lam (F.sub G)).lift_coe τ,
      (periodic_smoothUAvg lam F).lift_coe τ,
      (periodic_smoothUAvg lam G).lift_coe τ, smoothUAvg_sub]
  rw [heq, integral_sub
    ((continuous_smoothUAvg_lift lam F).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_smoothUAvg_lift lam G).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]

private lemma duMean_sub (lam : ℝ) (F G : AnnulusTrigPoly) :
    duMean lam (F.sub G) = duMean lam F - duMean lam G := by
  simp only [duMean_def]
  have heq : (periodic_smoothDuAvg lam (F.sub G)).lift =
      fun s ↦ (periodic_smoothDuAvg lam F).lift s - (periodic_smoothDuAvg lam G).lift s := by
    ext s p
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [(periodic_smoothDuAvg lam (F.sub G)).lift_coe τ,
      (periodic_smoothDuAvg lam F).lift_coe τ,
      (periodic_smoothDuAvg lam G).lift_coe τ, smoothDuAvg_sub]
  rw [heq, integral_sub
    ((continuous_smoothDuAvg_lift lam F).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_smoothDuAvg_lift lam G).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]

private lemma renormMat_sub (q lam : ℝ) (F G : AnnulusTrigPoly) :
    renormMat q lam (F.sub G) = renormMat q lam F - renormMat q lam G := by
  simp only [renormMat_def]
  split_ifs
  · simp
  · rw [duMean_sub, projMat_sub]

private lemma renormConstU_sub (q lam : ℝ) (F G : AnnulusTrigPoly) :
    renormConstU q lam (F.sub G) = renormConstU q lam F - renormConstU q lam G := by
  simp only [renormConstU_def]
  split_ifs
  · simp
  · rw [uMean_sub, renormMat_sub]
    have heq : (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y •
          directionalConvect y (renormMat q lam F - renormMat q lam G)) =
        fun y ↦ oseenUnitBallBump.normed volume y • directionalConvect y (renormMat q lam F) -
          oseenUnitBallBump.normed volume y • directionalConvect y (renormMat q lam G) := by
      ext y
      rw [directionalConvect_sub_right, smul_sub]
    rw [heq, integral_sub (integrable_unitBallWeight_smul_convect _)
      (integrable_unitBallWeight_smul_convect _)]
    abel

private lemma renormShiftP_sub (q : ℝ) (F G : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) :
    renormShiftP q (F.sub G) t = renormShiftP q F t - renormShiftP q G t := by
  simp only [renormShiftP_def]
  split_ifs
  · simp
  · have heq : (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y • smoothP (F.sub G) (t, y)) =
        fun y ↦ oseenUnitBallBump.normed volume y • smoothP F (t, y) -
          oseenUnitBallBump.normed volume y • smoothP G (t, y) := by
      ext y
      rw [smoothP_sub, smul_sub]
    rw [heq, integral_sub (integrable_unitBallWeight_smul_smoothP F t)
      (integrable_unitBallWeight_smul_smoothP G t)]

/-- Subtraction linearity of `renormU`. -/
lemma renormU_sub (q lam : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    renormU q lam (F.sub G) z = renormU q lam F z - renormU q lam G z := by
  simp only [renormU_apply, smoothU_sub, renormMat_sub, directionalConvect_sub_right,
    renormConstU_sub]
  abel

/-- Subtraction linearity of `renormDu`. -/
lemma renormDu_sub (q lam : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    renormDu q lam (F.sub G) z = renormDu q lam F z - renormDu q lam G z := by
  simp only [renormDu_apply, smoothDu_sub, renormMat_sub]
  abel

/-- Subtraction linearity of `renormP`. -/
lemma renormP_sub (q : ℝ) (F G : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    renormP q (F.sub G) z = renormP q F z - renormP q G z := by
  simp only [renormP_apply, smoothP_sub, renormShiftP_sub]
  ring

/-- The zeroth column $\partial_{x_1} u$ is untouched by renormalization. -/
lemma gradCol_renormDu_zero (q lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    gradCol (renormDu q lam F z) 0 = gradCol (smoothDu lam F z) 0 := by
  rw [renormDu_apply, gradCol_sub]
  have h0 : gradCol (renormMat q lam F) 0 = 0 := by
    simp only [renormMat_def]
    split_ifs
    · exact gradCol_zero 0
    · exact gradCol_projMat_zero _
  rw [h0, sub_zero]

/-- Pointwise divergence-freeness of `renormDu`. -/
lemma divOfGrad_renormDu (q lam : ℝ) (F : AnnulusTrigPoly) (z : AddCircle (1 : ℝ) × Euclid3) :
    divOfGrad (renormDu q lam F z) = 0 := by
  rw [renormDu_apply, divOfGrad_sub, divOfGrad_smoothDu]
  have h0 : divOfGrad (renormMat q lam F) = 0 := by
    simp only [renormMat_def]
    split_ifs
    · exact divOfGrad_zero
    · rw [divOfGrad_projMat]
      have havg0 : ∀ s : AddCircle (1 : ℝ),
          divOfGrad ((periodic_smoothDuAvg lam F).lift s) = 0 := fun s ↦ by
        obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective s
        rw [(periodic_smoothDuAvg lam F).lift_coe τ, divOfGrad_def]
        have hint := integrable_unitBallWeight_smul_smoothDu lam F (τ : AddCircle (1 : ℝ))
        have hcoord : ∀ k : Fin 3, (smoothDuAvg lam F τ) (k, k) =
            ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) *
              smoothDu lam F ((τ : AddCircle (1 : ℝ)), y) (k, k) := fun k ↦ by
          have hproj :=
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (k, k)).integral_comp_comm
              hint
          change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (k, k))
            (smoothDuAvg lam F τ) = _
          rw [smoothDuAvg_def, ← hproj]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp [Complex.real_smul]
        simp_rw [hcoord]
        have hint_k : ∀ k : Fin 3,
            Integrable (fun y : Euclid3 ↦ (oseenUnitBallBump.normed volume y : ℂ) *
              smoothDu lam F ((τ : AddCircle (1 : ℝ)), y) (k, k)) volume := fun k ↦
          ((Complex.continuous_ofReal.comp
            (oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous).mul
            ((PiLp.continuous_apply 2 _ (k, k)).comp
              (contDiff_smoothDu_slice lam F _).continuous)).integrable_of_hasCompactSupport
            (((oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).comp_left
              Complex.ofReal_zero).mul_right)
        rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, ← divOfGrad_def, divOfGrad_smoothDu, mul_zero]
        rfl
      rw [divOfGrad_def]
      have hint_s : Integrable (periodic_smoothDuAvg lam F).lift (@AddCircle.haarAddCircle 1 _) :=
        (continuous_smoothDuAvg_lift lam F).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcoord_s : ∀ k : Fin 3, (duMean lam F) (k, k) =
          ∫ s : AddCircle (1 : ℝ), (periodic_smoothDuAvg lam F).lift s (k, k)
            ∂(@AddCircle.haarAddCircle 1 _) := fun k ↦ by
        have hproj :=
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (k, k)).integral_comp_comm
            hint_s
        change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (k, k))
          (duMean lam F) = _
        rw [duMean_def, ← hproj]
        rfl
      simp_rw [hcoord_s]
      have hint_sk : ∀ k : Fin 3,
          Integrable (fun s : AddCircle (1 : ℝ) ↦ (periodic_smoothDuAvg lam F).lift s (k, k))
            (@AddCircle.haarAddCircle 1 _) := fun k ↦
        ((PiLp.continuous_apply 2 _ (k, k)).comp
          (continuous_smoothDuAvg_lift lam F)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_sk k]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [← divOfGrad_def, havg0 s]
      rfl
  rw [h0, sub_zero]

/-- Pointwise classical momentum equation for the renormalized smooth fields. -/
lemma renorm_oseen_pde_pointwise (q lam : ℝ) (F : AnnulusTrigPoly)
    (z : AddCircle (1 : ℝ) × Euclid3) (j : Fin 3) :
    smoothWt lam F z j - (∑ k : Fin 3, smoothD2u lam F z (j, k, k)) -
      (lam : ℂ) * renormDu q lam F z (j, 0) + smoothDp F z j = F.eval z j := by
  have hcol : renormDu q lam F z (j, 0) = smoothDu lam F z (j, 0) := by
    simpa [gradCol_apply] using congrFun (congrArg WithLp.ofLp (gradCol_renormDu_zero q lam F z)) j
  rw [hcol]
  exact smooth_oseen_pde_pointwise lam F z j

end RenormDefs

/-! ### Section 2: Continuity and Weak Derivatives of Renormalized Fields -/

section RenormWeak

/-- Continuity of `renormShiftP q F`. -/
lemma continuous_renormShiftP (q : ℝ) (F : AnnulusTrigPoly) :
    Continuous (renormShiftP q F) := by
  have hfun : renormShiftP q F = fun t ↦
      if q < 3 then 0 else ∫ y : Euclid3, oseenUnitBallBump.normed volume y • smoothP F (t, y) :=
    funext fun t ↦ renormShiftP_def q F t
  rw [hfun]
  by_cases hq3 : q < 3
  · simp only [hq3, ↓reduceIte]
    exact continuous_const
  · simp only [hq3, ↓reduceIte]
    have heq : (fun t : AddCircle (1 : ℝ) ↦
          ∫ y : Euclid3, oseenUnitBallBump.normed volume y • smoothP F (t, y)) =
        fun t ↦ ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k t : ℂ) *
          ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * pMode F k y := by
      ext t
      have h1 : (fun y : Euclid3 ↦ oseenUnitBallBump.normed volume y • smoothP F (t, y)) =
          fun y ↦ ∑ k ∈ F.I,
            (fourier (T := (1 : ℝ)) k t : ℂ) *
              ((oseenUnitBallBump.normed volume y : ℂ) * pMode F k y) := by
        ext y
        rw [Complex.real_smul, smoothP_apply, trigPolyEval_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint_p : ∀ k ∈ F.I, Integrable (fun y : Euclid3 ↦
          (fourier (T := (1 : ℝ)) k t : ℂ) *
            ((oseenUnitBallBump.normed volume y : ℂ) * pMode F k y)) volume :=
        fun k _ ↦
          (continuous_const.mul ((Complex.continuous_ofReal.comp
            (oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous).mul
            (pMode F k).continuous)).integrable_of_hasCompactSupport
            (((oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).comp_left
              Complex.ofReal_zero).mul_right.mul_left)
      rw [h1, integral_finsetSum F.I hint_p]
      refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [heq]
    exact continuous_finsetSum F.I fun k _ ↦
      ((fourier (T := (1 : ℝ)) k).continuous).mul continuous_const

/-- Joint continuity of `renormU q lam F`. -/
lemma continuous_renormU (q lam : ℝ) (F : AnnulusTrigPoly) :
    Continuous (renormU q lam F) :=
  ((continuous_smoothU lam F).sub
    (continuous_directionalConvect.comp (continuous_snd.prodMk continuous_const))).sub
    continuous_const

/-- Joint continuity of `renormDu q lam F`. -/
lemma continuous_renormDu (q lam : ℝ) (F : AnnulusTrigPoly) :
    Continuous (renormDu q lam F) :=
  (continuous_smoothDu lam F).sub continuous_const

/-- Joint continuity of `renormP q F`. -/
lemma continuous_renormP (q : ℝ) (F : AnnulusTrigPoly) :
    Continuous (renormP q F) :=
  (continuous_smoothP F).sub ((continuous_renormShiftP q F).comp continuous_fst)

private lemma hasComplexMultiIndexWeakDeriv_const (α : Fin 3 → ℕ)
    (hα : multiIndexAbs α ≠ 0) (c : ℂ) :
    HasComplexMultiIndexWeakDeriv Set.univ α (fun _ : Euclid3 ↦ c) 0 := by
  have hreal : ∀ r : ℝ, HasMultiIndexWeakDeriv Set.univ α (fun _ : Euclid3 ↦ r) 0 := fun r ↦ by
    have h0 := hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) α (contDiff_const (c := r))
    have hderiv0 : multiIndexPartialDeriv α (fun _ : Euclid3 ↦ r) = 0 := by
      have hex : ∃ i : Fin 3, 0 < α i := by
        by_contra hall
        push Not at hall
        apply hα
        rw [multiIndexAbs_apply, Fin.sum_univ_three]
        have h0' : α 0 = 0 := Nat.eq_zero_of_le_zero (hall 0)
        have h1' : α 1 = 0 := Nat.eq_zero_of_le_zero (hall 1)
        have h2' : α 2 = 0 := Nat.eq_zero_of_le_zero (hall 2)
        omega
      obtain ⟨i, hi⟩ := hex
      have hsplit : α = (fun j ↦ if j = i then α j - 1 else α j) + unitMultiIndex i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      rw [hsplit, multiIndexPartialDeriv_add _ _ contDiff_const,
        multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
      ext x
      change multiIndexPartialDeriv (fun j ↦ if j = i then α j - 1 else α j) (fun _ ↦ 0) x = 0
      simpa [spaceMultiPartialSpaceTime_apply] using
        congrFun (spaceMultiPartialSpaceTime_zero (fun j ↦ if j = i then α j - 1 else α j)) (0, x)
    simpa [hderiv0] using h0
  exact ⟨hreal c.re, hreal c.im⟩

private lemma partialDerivReal_affine_sum (w : Fin 3 → ℝ) (b : ℝ) (k : Fin 3) :
    partialDerivReal k (fun x : Euclid3 ↦ (∑ a : Fin 3, x a * w a) + b) = fun _ ↦ w k := by
  ext x
  rw [partialDerivReal_apply]
  have hf : HasFDerivAt (fun y : Euclid3 ↦ (∑ a : Fin 3, y a * w a) + b)
      (∑ a : Fin 3, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) a).smulRight (w a)) x := by
    have hs : HasFDerivAt (fun y : Euclid3 ↦ ∑ a : Fin 3, y a * w a)
        (∑ a : Fin 3, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) a).smulRight (w a)) x := by
      refine HasFDerivAt.fun_sum fun a _ ↦ ?_
      have h1 :=
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) a).hasFDerivAt (x := x)).mul_const (w a)
      refine h1.congr_fderiv ?_
      ext v; simp [mul_comm]
    simpa using hs.fun_add (hasFDerivAt_const b x)
  rw [hf.fderiv, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases k <;> simp [EuclideanSpace.single]

private lemma hasWeakSpatialHessVec_affine (A : Mat3C) (c : Vec3C) :
    HasWeakSpatialHessVec Set.univ
      (fun x : Euclid3 ↦ directionalConvect x A + c) (fun _ ↦ A) 0 := by
  have hre_eq : ∀ j : Fin 3, (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).re) =
      fun x ↦ (∑ a : Fin 3, x a * (A (j, a)).re) + (c j).re := fun j ↦ by
    ext x; simp [Complex.add_re]
  have him_eq : ∀ j : Fin 3, (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).im) =
      fun x ↦ (∑ a : Fin 3, x a * (A (j, a)).im) + (c j).im := fun j ↦ by
    ext x; simp [Complex.add_im]
  have hre_cd : ∀ j : Fin 3, ContDiff ℝ ∞
      (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).re) := fun j ↦ by
    rw [hre_eq j]
    exact (ContDiff.sum fun k _ ↦
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff).mul contDiff_const).add
      contDiff_const
  have him_cd : ∀ j : Fin 3, ContDiff ℝ ∞
      (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).im) := fun j ↦ by
    rw [him_eq j]
    exact (ContDiff.sum fun k _ ↦
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff).mul contDiff_const).add
      contDiff_const
  have hpd_re : ∀ j k : Fin 3,
      partialDerivReal k (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).re) =
        fun _ ↦ (A (j, k)).re := fun j k ↦ by
    rw [hre_eq j]; exact partialDerivReal_affine_sum (fun a ↦ (A (j, a)).re) (c j).re k
  have hpd_im : ∀ j k : Fin 3,
      partialDerivReal k (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).im) =
        fun _ ↦ (A (j, k)).im := fun j k ↦ by
    rw [him_eq j]; exact partialDerivReal_affine_sum (fun a ↦ (A (j, a)).im) (c j).im k
  refine ⟨fun j k ↦ ⟨?_, ?_⟩, fun j k l ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have hw := hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) (unitMultiIndex k) (hre_cd j)
    rwa [multiIndexPartialDeriv_unitMultiIndex, hpd_re j k] at hw
  · have hw := hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ) (unitMultiIndex k) (him_cd j)
    rwa [multiIndexPartialDeriv_unitMultiIndex, hpd_im j k] at hw
  · have h2 : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l)
        (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).re) = 0 := by
      rw [add_comm, multiIndexPartialDeriv_add _ _ (hre_cd j),
        multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
        hpd_re j k, partialDerivReal_const]
    have hw := hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ)
      (unitMultiIndex k + unitMultiIndex l) (hre_cd j)
    rwa [h2] at hw
  · have h2 : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l)
        (fun x : Euclid3 ↦ ((directionalConvect x A + c) j).im) = 0 := by
      rw [add_comm, multiIndexPartialDeriv_add _ _ (him_cd j),
        multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
        hpd_im j k, partialDerivReal_const]
    have hw := hasMultiIndexWeakDeriv_of_contDiff (Ω := Set.univ)
      (unitMultiIndex k + unitMultiIndex l) (him_cd j)
    rwa [h2] at hw
  · exact hasComplexMultiIndexWeakDeriv_const (unitMultiIndex l)
      (by simp [multiIndexAbs_unitMultiIndex]) (A (j, k))

/-- Slicewise weak spatial Hessian for `renormU` at every $t \in \mathbb{T}_1$. -/
theorem hasWeakSpatialHessVec_renorm_slice (q lam : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    HasWeakSpatialHessVec Set.univ (fun x ↦ renormU q lam F (t, x))
      (fun x ↦ renormDu q lam F (t, x)) (fun x ↦ smoothD2u lam F (t, x)) := by
  have hsub := (hasWeakSpatialHessVec_smooth_slice lam F t).sub
    (hasWeakSpatialHessVec_affine (renormMat q lam F) (renormConstU q lam F))
  have hu : (fun x ↦ smoothU lam F (t, x)) -
      (fun x ↦ directionalConvect x (renormMat q lam F) + renormConstU q lam F) =
      fun x ↦ renormU q lam F (t, x) := by
    ext x j; simp [renormU_apply]; ring
  have hDu : (fun x ↦ smoothDu lam F (t, x)) - (fun _ ↦ renormMat q lam F) =
      fun x ↦ renormDu q lam F (t, x) := by
    ext x p; simp [renormDu_apply]
  have hD2u : (fun x ↦ smoothD2u lam F (t, x)) - 0 = fun x ↦ smoothD2u lam F (t, x) := by
    ext x p; simp
  rwa [hu, hDu, hD2u] at hsub

/-- Slicewise weak spatial gradient for `renormP` at every $t \in \mathbb{T}_1$. -/
theorem hasWeakGradScalarOn_renorm_slice (q : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    HasWeakGradScalarOn Set.univ (fun x ↦ renormP q F (t, x)) (fun x ↦ smoothDp F (t, x)) := by
  intro k
  have hc := hasComplexMultiIndexWeakDeriv_const (unitMultiIndex k)
    (by simp [multiIndexAbs_unitMultiIndex]) (renormShiftP q F t)
  have hsub := (hasWeakGradScalarOn_smooth_slice F t k).sub hc
  have hp : (fun x ↦ smoothP F (t, x)) - (fun _ ↦ renormShiftP q F t) =
      fun x ↦ renormP q F (t, x) := by
    ext x; simp [renormP_apply]
  have hDp : (fun x ↦ smoothDp F (t, x) k) - 0 = fun x ↦ smoothDp F (t, x) k := by
    ext x; simp
  rwa [hp, hDp] at hsub

private lemma hasSpaceTimeSpatialWeakDeriv_of_continuous_slice (α : Fin 3 → ℕ)
    {u w : AddCircle (1 : ℝ) × Euclid3 → ℂ} (hu : Continuous u) (hw : Continuous w)
    (hslice : ∀ t : AddCircle (1 : ℝ),
      HasComplexMultiIndexWeakDeriv Set.univ α (fun x ↦ u (t, x)) (fun x ↦ w (t, x))) :
    HasSpaceTimeSpatialWeakDeriv 1 α u w := by
  refine ⟨hu.locallyIntegrable, hw.locallyIntegrable, fun φ hφ ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := hφ.2.2
  have hφ_sp := hφ.spaceMultiPartial α
  obtain ⟨R', _, hR'⟩ := hφ_sp.2.2
  have hi_u : Integrable (fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      u p * (liftPeriodicSpaceTime 1 (spaceMultiPartialSpaceTime α φ)
        (spaceMultiPartialSpaceTime_periodic α hφ.2.1) p : ℂ)) (torusSpaceMeasure 1) := by
    simpa only [smul_eq_mul, Function.comp_def] using
      hu.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (Complex.continuous_ofReal.comp
          (continuous_liftPeriodicSpaceTime 1 hφ_sp.1.continuous hφ_sp.2.1))
        ((hasCompactSupport_liftPeriodicSpaceTime hφ_sp.2.1 hR').comp_left Complex.ofReal_zero)
  have hi_w : Integrable (fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      w p * (liftPeriodicSpaceTime 1 φ hφ.2.1 p : ℂ)) (torusSpaceMeasure 1) := by
    simpa only [smul_eq_mul, Function.comp_def] using
      hw.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (Complex.continuous_ofReal.comp
          (continuous_liftPeriodicSpaceTime 1 hφ.1.continuous hφ.2.1))
        ((hasCompactSupport_liftPeriodicSpaceTime hφ.2.1 hR).comp_left Complex.ofReal_zero)
  rw [torusSpaceMeasure_def, integral_prod _ hi_u, integral_prod _ hi_w, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h1 := (hslice (τ : AddCircle (1 : ℝ))).setIntegral_mul_eq
    (isSmoothCompactSupportedOn_univ_slice hφ τ)
  simp only [Measure.restrict_univ] at h1
  simpa only [liftPeriodicSpaceTime_coe, spaceMultiPartialSpaceTime_apply] using h1

/-- Space-time weak spatial Hessian for `renormU`. -/
theorem hasSpaceTimeSpatialHessVec_renorm (q lam : ℝ) (F : AnnulusTrigPoly) :
    HasSpaceTimeSpatialHessVec 1 (renormU q lam F) (renormDu q lam F) (smoothD2u lam F) := by
  have hu_c := continuous_renormU q lam F
  have hDu_c := continuous_renormDu q lam F
  have hD2u_c : Continuous (smoothD2u lam F) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_smoothD2u_coord lam F p)
  refine ⟨fun j k ↦ hasSpaceTimeSpatialWeakDeriv_of_continuous_slice (unitMultiIndex k)
      ((PiLp.continuous_apply 2 _ j).comp hu_c) ((PiLp.continuous_apply 2 _ (j, k)).comp hDu_c)
      (fun t ↦ (hasWeakSpatialHessVec_renorm_slice q lam F t).1 j k),
    fun j k l ↦ ⟨hasSpaceTimeSpatialWeakDeriv_of_continuous_slice
        (unitMultiIndex k + unitMultiIndex l)
        ((PiLp.continuous_apply 2 _ j).comp hu_c)
        ((PiLp.continuous_apply 2 _ (j, k, l)).comp hD2u_c)
        (fun t ↦ ((hasWeakSpatialHessVec_renorm_slice q lam F t).2 j k l).1),
      hasSpaceTimeSpatialWeakDeriv_of_continuous_slice (unitMultiIndex l)
        ((PiLp.continuous_apply 2 _ (j, k)).comp hDu_c)
        ((PiLp.continuous_apply 2 _ (j, k, l)).comp hD2u_c)
        (fun t ↦ ((hasWeakSpatialHessVec_renorm_slice q lam F t).2 j k l).2)⟩⟩

/-- Space-time weak spatial gradient for `renormP`. -/
theorem hasSpaceTimeSpatialGradScalar_renorm (q : ℝ) (F : AnnulusTrigPoly) :
    HasSpaceTimeSpatialGradScalar 1 (renormP q F) (smoothDp F) := by
  intro k
  exact hasSpaceTimeSpatialWeakDeriv_of_continuous_slice (unitMultiIndex k)
    (continuous_renormP q F) (continuous_smoothDp_coord F k)
    (fun t ↦ hasWeakGradScalarOn_renorm_slice q F t k)

private lemma hasWeakShiftedTimeDerivVec_stationary_cont {g : Euclid3 → Vec3C}
    (hg : Continuous g) :
    HasWeakShiftedTimeDerivVec 1 0 (fun p : AddCircle (1 : ℝ) × Euclid3 ↦ g p.2) 0 := by
  refine ⟨(hg.comp continuous_snd).locallyIntegrable, locallyIntegrable_zero, fun j φ hφ ↦ ?_⟩
  have hφ_t := hφ.timePartial
  obtain ⟨R, _, hR⟩ := hφ_t.2.2
  have hi : Integrable (fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      g p.2 j * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)) (torusSpaceMeasure 1) :=
    integrable_cont_mul_lift (fun x ↦ g x j) ((PiLp.continuous_apply 2 _ j).comp hg)
      hφ_t.1.continuous hφ_t.2.1 hR
  have hrew : (fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      g p.2 j * ((Complex.I * ((0 : ℝ) : ℂ)) * (liftPeriodicSpaceTime 1 φ hφ.2.1 p : ℂ) -
        (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
          (timePartialSpaceTime_periodic hφ.2.1) p : ℂ))) =
      fun p ↦ -(g p.2 j * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)) := by
    ext p; simp
  rw [hrew, integral_neg, torusSpaceMeasure_def, integral_prod_symm _ hi]
  have h0 : ∫ x : Euclid3, ∫ t : AddCircle (1 : ℝ),
      g x j * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ) ∂(@AddCircle.haarAddCircle 1 _) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul,
      show (∫ t : AddCircle (1 : ℝ),
          (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
            (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ) ∂(@AddCircle.haarAddCircle 1 _)) =
        ((∫ t : AddCircle (1 : ℝ),
          liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
            (timePartialSpaceTime_periodic hφ.2.1) (t, x) ∂(@AddCircle.haarAddCircle 1 _) : ℝ) : ℂ)
        from integral_ofReal,
      integral_haarAddCircle_timePartialSpaceTime_eq_zero 1 hφ x, Complex.ofReal_zero, mul_zero]
    rfl
  simp [h0]

/-- Space-time weak time derivative for `renormU`. -/
theorem hasWeakShiftedTimeDerivVec_renorm (q lam : ℝ) (F : AnnulusTrigPoly) :
    HasWeakShiftedTimeDerivVec 1 0 (renormU q lam F) (smoothWt lam F) := by
  let g : Euclid3 → Vec3C :=
    fun x ↦ directionalConvect x (renormMat q lam F) + renormConstU q lam F
  have hg : Continuous g :=
    (continuous_directionalConvect.comp (continuous_id.prodMk continuous_const)).add
      continuous_const
  have hadd := (hasWeakShiftedTimeDerivVec_smooth lam F).add
    ((hasWeakShiftedTimeDerivVec_stationary_cont hg).smul (-1 : ℂ))
  have hu : smoothU lam F + (-1 : ℂ) • (fun p : AddCircle (1 : ℝ) × Euclid3 ↦ g p.2) =
      renormU q lam F := by
    ext z j; simp [g, renormU_apply]; ring
  have hw : smoothWt lam F + (-1 : ℂ) • (0 : AddCircle (1 : ℝ) × Euclid3 → Vec3C) =
      smoothWt lam F := by
    ext z j; simp
  rwa [hu, hw] at hadd

end RenormWeak

end TauCeti.PDE
