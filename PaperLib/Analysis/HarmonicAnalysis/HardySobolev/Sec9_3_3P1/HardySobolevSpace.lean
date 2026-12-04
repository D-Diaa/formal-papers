/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P1.ModulatedGroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
public import TauCeti.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hardy–Sobolev Spaces $W_I^{s,2}(G)$, Regular Representation, and Truncation Operators

Let $(G, |\cdot|_G, \tau)$ be an $\mathbb{R}_{>0}$-modulated Hausdorff locally compact abelian
group with left Haar measure $\mu_G$. For a closed symmetric interval $I = [-\alpha, \alpha]$
($\alpha \in \mathbb{R}$) and Sobolev regularity $s \in \mathbb{R}$, this module defines the
Hardy–Sobolev weight
$$
  w_{\alpha, s}(g) := \max(|g|_G^{-2\alpha}, |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}
$$
and its equivalent smooth weight
$$
  w^{\mathrm{sm}}_{\alpha, s}(g) := (|g|_G^{-2\alpha} + |g|_G^{2\alpha})
    (1 + (\log |g|_G)^2)^{s/2},
$$
establishes the Peetre submultiplicativity inequality
$w_{\alpha, s}(g x) \le 2^{|s|/2} w_{\alpha, |s|}(g) w_{\alpha, s}(x)$, constructs the weighted
Hilbert space $W_{[-\alpha, \alpha]}^{s,2}(G) := L^2(G, w_{\alpha, s}\,\mu_G; \mathbb{C})$ with
its canonical unitary equivalence `hardySobolevToL2` to $L^2(G, \mu_G; \mathbb{C})$, defines the
strongly continuous left-regular representation $\rho_G$ on $W_{[-\alpha, \alpha]}^{s,2}(G)$, and
develops the truncation / multiplication operators $M_\rho$ together with their self-adjointness,
positivity, $G^1$-equivariance, and strong convergence to the identity.

## Main declarations

- `MeasureTheory.ModulatedGroup.hardySobolevWeight`,
  `MeasureTheory.ModulatedGroup.hardySobolevSmoothWeight`,
  `MeasureTheory.ModulatedGroup.hardySobolevWeight_mul_le`: canonical and smooth Hardy–Sobolev
  weights, equivalence $w \le w^{\mathrm{sm}} \le 2 w$, monotonicity, exponential-shift bound,
  and Peetre submultiplicativity.
- `MeasureTheory.ModulatedGroup.hardySobolevMeasure`,
  `MeasureTheory.ModulatedGroup.hardySobolevSmoothMeasure`,
  `MeasureTheory.ModulatedGroup.HardySobolevSpace`,
  `MeasureTheory.ModulatedGroup.hardySobolevToL2`,
  `MeasureTheory.ModulatedGroup.hardySobolevSmoothEquiv`,
  `MeasureTheory.ModulatedGroup.hardySobolevInclusion`,
  `MeasureTheory.ModulatedGroup.expShiftCLM`: weighted measures, mutual absolute continuity,
  $\sigma$-finiteness, Hilbert space equivalence with $L^2(G, \mu_G)$, smooth-weight equivalence,
  monotone inclusions, and contractive exponential shifts $|{\cdot}|_G^a$.
- `MeasureTheory.ModulatedGroup.regularRep`,
  `MeasureTheory.ModulatedGroup.coeFn_regularRep`,
  `MeasureTheory.ModulatedGroup.norm_regularRep_le`,
  `MeasureTheory.ModulatedGroup.regularRep_mul`,
  `MeasureTheory.ModulatedGroup.continuous_regularRep_apply`: strongly continuous regular
  representation $\rho_G$ on $W_{[-\alpha, \alpha]}^{s,2}(G)$.
- `MeasureTheory.ModulatedGroup.truncationOp`,
  `MeasureTheory.ModulatedGroup.coeFn_truncationOp`,
  `MeasureTheory.ModulatedGroup.norm_truncationOp_le_one_of_isCutoff`,
  `MeasureTheory.ModulatedGroup.isSelfAdjoint_truncationOp`,
  `MeasureTheory.ModulatedGroup.isPositive_truncationOp`,
  `MeasureTheory.ModulatedGroup.truncationOp_comp_regularRep_of_kernel_invariant`,
  `MeasureTheory.ModulatedGroup.tendsto_truncationOp_id`,
  `MeasureTheory.ModulatedGroup.tendsto_truncationOp_id_of_isCutoff`: truncation operators $M_\rho$
  and strong operator convergence to the identity.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal ComplexInnerProductSpace InnerProduct

namespace MeasureTheory.ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedGroup G)

/-! ### Hardy–Sobolev weights and Peetre submultiplicativity -/

section Weights

/-- Real scalar profile `t ↦ max(t^(-2α), t^(2α)) * (1 + (log t)^2)^(s/2)` of the Hardy–Sobolev
weight on `(0, ∞)`. -/
private def weightProfile (α s t : ℝ) : ℝ :=
  max (t ^ (-2 * α)) (t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

private theorem weightProfile_pos (α s : ℝ) {t : ℝ} (ht : 0 < t) : 0 < weightProfile α s t := by
  unfold weightProfile
  have h1 : 0 < max (t ^ (-2 * α)) (t ^ (2 * α)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) (le_max_left _ _)
  have h2 : 0 < (1 + (Real.log t) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos h1 h2

private theorem continuousOn_weightProfile (α s : ℝ) :
    ContinuousOn (weightProfile α s) (Ioi (0 : ℝ)) := by
  unfold weightProfile
  have hneg : ContinuousOn (fun t : ℝ ↦ t ^ (-2 * α)) (Ioi 0) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-2 * α) (Or.inl ht.ne')).continuousWithinAt
  have hpos : ContinuousOn (fun t : ℝ ↦ t ^ (2 * α)) (Ioi 0) := fun t ht ↦
    (Real.continuousAt_rpow_const t (2 * α) (Or.inl ht.ne')).continuousWithinAt
  have hmax : ContinuousOn (fun t : ℝ ↦ max (t ^ (-2 * α)) (t ^ (2 * α))) (Ioi 0) :=
    ContinuousOn.sup hneg hpos
  have hlog : ContinuousOn (fun t : ℝ ↦ 1 + (Real.log t) ^ 2) (Ioi 0) :=
    continuousOn_const.add
      ((Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).pow 2)
  have hpoly : ContinuousOn (fun t : ℝ ↦ (1 + (Real.log t) ^ 2) ^ (s / 2)) (Ioi 0) :=
    fun t ht ↦ ContinuousAt.comp_continuousWithinAt
      (g := fun u : ℝ ↦ u ^ (s / 2)) (f := fun u : ℝ ↦ 1 + (Real.log u) ^ 2)
      (Real.continuousAt_rpow_const (1 + (Real.log t) ^ 2) (s / 2)
        (Or.inl (by positivity : (1 + (Real.log t) ^ 2 : ℝ) ≠ 0))) (hlog t ht)
  exact hmax.mul hpoly

private theorem one_add_add_sq_le (u v : ℝ) :
    1 + (u + v) ^ 2 ≤ 2 * (1 + u ^ 2) * (1 + v ^ 2) := by
  have h : 0 ≤ 1 + (u - v) ^ 2 + 2 * (u * v) ^ 2 := by positivity
  linarith

private theorem rpow_one_add_add_sq_le (s u v : ℝ) :
    (1 + (u + v) ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (|s| / 2) * (1 + u ^ 2) ^ (|s| / 2) * (1 + v ^ 2) ^ (s / 2) := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  have huv : 0 < 1 + (u + v) ^ 2 := by positivity
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have hmul : (2 * (1 + u ^ 2) * (1 + v ^ 2)) ^ (s / 2) =
        (2 : ℝ) ^ (s / 2) * (1 + u ^ 2) ^ (s / 2) * (1 + v ^ 2) ^ (s / 2) := by
      rw [Real.mul_rpow (by positivity) hv.le, Real.mul_rpow zero_le_two hu.le]
    rw [← hmul]
    exact Real.rpow_le_rpow huv.le (one_add_add_sq_le u v) (by positivity)
  · rw [abs_of_neg hs]
    have hrev : 1 + v ^ 2 ≤ 2 * (1 + u ^ 2) * (1 + (u + v) ^ 2) := by
      have h := one_add_add_sq_le (u + v) (-u)
      have hring : u + v + -u = v := by ring
      rw [hring, neg_sq] at h
      linarith
    have hstep := Real.rpow_le_rpow_of_nonpos hv hrev (by linarith : s / 2 ≤ 0)
    have hmul : (2 * (1 + u ^ 2) * (1 + (u + v) ^ 2)) ^ (s / 2) =
        (2 : ℝ) ^ (s / 2) * (1 + u ^ 2) ^ (s / 2) * (1 + (u + v) ^ 2) ^ (s / 2) := by
      rw [Real.mul_rpow (by positivity) huv.le, Real.mul_rpow zero_le_two hu.le]
    rw [hmul] at hstep
    have h2pos : 0 < (2 : ℝ) ^ (-s / 2) := Real.rpow_pos_of_pos two_pos _
    have hupos : 0 < (1 + u ^ 2) ^ (-s / 2) := Real.rpow_pos_of_pos hu _
    have hinv2 : (2 : ℝ) ^ (-s / 2) * (2 : ℝ) ^ (s / 2) = 1 := by
      rw [← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero 2
    have hinvu : (1 + u ^ 2) ^ (-s / 2) * (1 + u ^ 2) ^ (s / 2) = 1 := by
      rw [← Real.rpow_add hu]; ring_nf; exact Real.rpow_zero _
    have hprod := mul_le_mul_of_nonneg_left hstep (mul_pos h2pos hupos).le
    have hlhs : (2 : ℝ) ^ (-s / 2) * (1 + u ^ 2) ^ (-s / 2) *
        ((2 : ℝ) ^ (s / 2) * (1 + u ^ 2) ^ (s / 2) * (1 + (u + v) ^ 2) ^ (s / 2)) =
        (1 + (u + v) ^ 2) ^ (s / 2) := by
      calc (2 : ℝ) ^ (-s / 2) * (1 + u ^ 2) ^ (-s / 2) *
              ((2 : ℝ) ^ (s / 2) * (1 + u ^ 2) ^ (s / 2) * (1 + (u + v) ^ 2) ^ (s / 2))
          = ((2 : ℝ) ^ (-s / 2) * (2 : ℝ) ^ (s / 2)) *
              ((1 + u ^ 2) ^ (-s / 2) * (1 + u ^ 2) ^ (s / 2)) *
              (1 + (u + v) ^ 2) ^ (s / 2) := by ring
        _ = (1 + (u + v) ^ 2) ^ (s / 2) := by rw [hinv2, hinvu, one_mul, one_mul]
    linarith

private theorem weightProfile_mul_le (α s : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    weightProfile α s (t₁ * t₂) ≤
      (2 : ℝ) ^ (|s| / 2) * weightProfile α |s| t₁ * weightProfile α s t₂ := by
  unfold weightProfile
  have hexp : max ((t₁ * t₂) ^ (-2 * α)) ((t₁ * t₂) ^ (2 * α)) ≤
      max (t₁ ^ (-2 * α)) (t₁ ^ (2 * α)) * max (t₂ ^ (-2 * α)) (t₂ ^ (2 * α)) := by
    rw [Real.mul_rpow ht₁.le ht₂.le, Real.mul_rpow ht₁.le ht₂.le]
    exact max_le
      (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (Real.rpow_nonneg ht₂.le _) (le_trans (Real.rpow_nonneg ht₁.le _) (le_max_left _ _)))
      (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (Real.rpow_nonneg ht₂.le _) (le_trans (Real.rpow_nonneg ht₁.le _) (le_max_right _ _)))
  have hpoly : (1 + (Real.log (t₁ * t₂)) ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (|s| / 2) * (1 + (Real.log t₁) ^ 2) ^ (|s| / 2) *
        (1 + (Real.log t₂) ^ 2) ^ (s / 2) := by
    rw [Real.log_mul ht₁.ne' ht₂.ne']
    exact rpow_one_add_add_sq_le s (Real.log t₁) (Real.log t₂)
  have hexp_nonneg : 0 ≤ max ((t₁ * t₂) ^ (-2 * α)) ((t₁ * t₂) ^ (2 * α)) :=
    le_trans (Real.rpow_nonneg (mul_pos ht₁ ht₂).le _) (le_max_left _ _)
  have hpoly_nonneg : 0 ≤ (1 + (Real.log (t₁ * t₂)) ^ 2) ^ (s / 2) :=
    Real.rpow_nonneg (by positivity) _
  calc max ((t₁ * t₂) ^ (-2 * α)) ((t₁ * t₂) ^ (2 * α)) *
          (1 + (Real.log (t₁ * t₂)) ^ 2) ^ (s / 2)
      ≤ (max (t₁ ^ (-2 * α)) (t₁ ^ (2 * α)) * max (t₂ ^ (-2 * α)) (t₂ ^ (2 * α))) *
          ((2 : ℝ) ^ (|s| / 2) * (1 + (Real.log t₁) ^ 2) ^ (|s| / 2) *
            (1 + (Real.log t₂) ^ 2) ^ (s / 2)) :=
        mul_le_mul hexp hpoly hpoly_nonneg (mul_nonneg
          (le_trans (Real.rpow_nonneg ht₁.le _) (le_max_left _ _))
          (le_trans (Real.rpow_nonneg ht₂.le _) (le_max_left _ _)))
    _ = (2 : ℝ) ^ (|s| / 2) *
          (max (t₁ ^ (-2 * α)) (t₁ ^ (2 * α)) * (1 + (Real.log t₁) ^ 2) ^ (|s| / 2)) *
          (max (t₂ ^ (-2 * α)) (t₂ ^ (2 * α)) * (1 + (Real.log t₂) ^ 2) ^ (s / 2)) := by
        ring

/-- The canonical Hardy–Sobolev weight on an $\mathbb{R}_{>0}$-modulated group `M`:
`w_{α, s}(g) = max (|g|_G ^ (-2*α)) (|g|_G ^ (2*α)) * (1 + (log |g|_G)^2) ^ (s/2)`. -/
@[expose] def hardySobolevWeight (α s : ℝ) (g : G) : ℝ :=
  max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) * (1 + (M.logNorm g) ^ 2) ^ (s / 2)

/-- The equivalent smooth Hardy–Sobolev weight on `M`:
`w^{sm}_{α, s}(g) = (|g|_G ^ (-2*α) + |g|_G ^ (2*α)) * (1 + (log |g|_G)^2) ^ (s/2)`. -/
@[expose] def hardySobolevSmoothWeight (α s : ℝ) (g : G) : ℝ :=
  (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) * (1 + (M.logNorm g) ^ 2) ^ (s / 2)

theorem hardySobolevWeight_def (α s : ℝ) (g : G) :
    M.hardySobolevWeight α s g =
      max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
        (1 + (M.logNorm g) ^ 2) ^ (s / 2) := rfl

theorem hardySobolevSmoothWeight_def (α s : ℝ) (g : G) :
    M.hardySobolevSmoothWeight α s g =
      (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
        (1 + (M.logNorm g) ^ 2) ^ (s / 2) := rfl

private theorem hardySobolevWeight_eq_weightProfile (α s : ℝ) (g : G) :
    M.hardySobolevWeight α s g = weightProfile α s (M.normReal g) := rfl

/-- The Hardy–Sobolev weight is strictly positive everywhere on `G`. -/
theorem hardySobolevWeight_pos (α s : ℝ) (g : G) : 0 < M.hardySobolevWeight α s g :=
  weightProfile_pos α s (M.normReal_pos g)

/-- The smooth Hardy–Sobolev weight is strictly positive everywhere on `G`. -/
theorem hardySobolevSmoothWeight_pos (α s : ℝ) (g : G) :
    0 < M.hardySobolevSmoothWeight α s g := by
  unfold hardySobolevSmoothWeight
  have h1 : 0 < M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α) :=
    add_pos (Real.rpow_pos_of_pos (M.normReal_pos g) _)
      (Real.rpow_pos_of_pos (M.normReal_pos g) _)
  have h2 : 0 < (1 + (M.logNorm g) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos h1 h2

/-- Lower comparison between the canonical and smooth Hardy–Sobolev weights. -/
theorem hardySobolevWeight_le_smoothWeight (α s : ℝ) (g : G) :
    M.hardySobolevWeight α s g ≤ M.hardySobolevSmoothWeight α s g := by
  unfold hardySobolevWeight hardySobolevSmoothWeight
  have hnonneg : 0 ≤ (1 + (M.logNorm g) ^ 2) ^ (s / 2) := Real.rpow_nonneg (by positivity) _
  refine mul_le_mul_of_nonneg_right ?_ hnonneg
  exact max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (M.normReal_pos g).le _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (M.normReal_pos g).le _))

/-- Upper comparison between the smooth and canonical Hardy–Sobolev weights. -/
theorem hardySobolevSmoothWeight_le_two_mul (α s : ℝ) (g : G) :
    M.hardySobolevSmoothWeight α s g ≤ 2 * M.hardySobolevWeight α s g := by
  unfold hardySobolevWeight hardySobolevSmoothWeight
  have hnonneg : 0 ≤ (1 + (M.logNorm g) ^ 2) ^ (s / 2) := Real.rpow_nonneg (by positivity) _
  have hsum : M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α) ≤
      2 * max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) := by
    have h1 := le_max_left (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))
    have h2 := le_max_right (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))
    linarith
  calc (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) * (1 + (M.logNorm g) ^ 2) ^ (s / 2)
      ≤ (2 * max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))) *
          (1 + (M.logNorm g) ^ 2) ^ (s / 2) := mul_le_mul_of_nonneg_right hsum hnonneg
    _ = 2 * (max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
          (1 + (M.logNorm g) ^ 2) ^ (s / 2)) := by ring

@[grind =]
theorem hardySobolevWeight_zero_zero (g : G) : M.hardySobolevWeight 0 0 g = 1 := by
  simp [hardySobolevWeight]

@[simp, grind =]
theorem hardySobolevWeight_zero_left (s : ℝ) (g : G) :
    M.hardySobolevWeight 0 s g = (1 + (M.logNorm g) ^ 2) ^ (s / 2) := by
  simp [hardySobolevWeight]

@[simp, grind =]
theorem hardySobolevWeight_one (α s : ℝ) : M.hardySobolevWeight α s 1 = 1 := by
  simp [hardySobolevWeight]

@[simp, grind =]
theorem hardySobolevWeight_inv (α s : ℝ) (g : G) :
    M.hardySobolevWeight α s g⁻¹ = M.hardySobolevWeight α s g := by
  unfold hardySobolevWeight
  rw [M.normReal_inv, M.logNorm_inv, neg_sq,
    Real.inv_rpow (M.normReal_pos g).le, Real.inv_rpow (M.normReal_pos g).le,
    ← Real.rpow_neg (M.normReal_pos g).le, ← Real.rpow_neg (M.normReal_pos g).le]
  have h1 : -(-2 * α) = 2 * α := by ring
  have h2 : -(2 * α) = -2 * α := by ring
  rw [h1, h2, max_comm]

/-- The Hardy–Sobolev weight is `G¹`-invariant. -/
theorem hardySobolevWeight_mul_kernel (α s : ℝ) {k : G} (hk : k ∈ M.kernel) (g : G) :
    M.hardySobolevWeight α s (k * g) = M.hardySobolevWeight α s g := by
  unfold hardySobolevWeight
  have hlogk : M.logNorm k = 0 := by
    rw [M.logNorm_def, M.mem_kernel_iff_normReal_eq_one.mp hk, Real.log_one]
  rw [M.normReal_mul, M.mem_kernel_iff_normReal_eq_one.mp hk, one_mul,
    M.logNorm_mul, hlogk, zero_add]

/-- The Hardy–Sobolev weight depends only on `|α|`. -/
theorem hardySobolevWeight_abs (α s : ℝ) (g : G) :
    M.hardySobolevWeight |α| s g = M.hardySobolevWeight α s g := by
  rcases le_or_gt 0 α with hα | hα
  · rw [abs_of_nonneg hα]
  · rw [abs_of_neg hα]
    unfold hardySobolevWeight
    have h1 : -2 * -α = 2 * α := by ring
    have h2 : 2 * -α = -2 * α := by ring
    rw [h1, h2, max_comm]

/-- The canonical Hardy–Sobolev weight is continuous on `G`. -/
theorem continuous_hardySobolevWeight (α s : ℝ) : Continuous (M.hardySobolevWeight α s) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hAt : ContinuousAt (weightProfile α s) (M.normReal g) :=
    (continuousOn_weightProfile α s).continuousAt (isOpen_Ioi.mem_nhds (M.normReal_pos g))
  exact hAt.comp M.continuous_normReal.continuousAt

/-- The smooth Hardy–Sobolev weight is continuous on `G`. -/
theorem continuous_hardySobolevSmoothWeight (α s : ℝ) :
    Continuous (M.hardySobolevSmoothWeight α s) := by
  unfold hardySobolevSmoothWeight
  have hneg : Continuous fun g : G ↦ M.normReal g ^ (-2 * α) :=
    M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_ne_zero g)
  have hpos : Continuous fun g : G ↦ M.normReal g ^ (2 * α) :=
    M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_ne_zero g)
  have hpoly : Continuous fun g : G ↦ (1 + (M.logNorm g) ^ 2) ^ (s / 2) :=
    (continuous_const.add (M.continuous_logNorm.pow 2)).rpow_const fun g ↦
      Or.inl (by positivity : (1 + (M.logNorm g) ^ 2 : ℝ) ≠ 0)
  exact (hneg.add hpos).mul hpoly

/-- Monotonicity of the Hardy–Sobolev weight in `|α|` and `s`. -/
theorem hardySobolevWeight_mono {α₁ α₂ s₁ s₂ : ℝ} (hα : |α₁| ≤ |α₂|) (hs : s₁ ≤ s₂) (g : G) :
    M.hardySobolevWeight α₁ s₁ g ≤ M.hardySobolevWeight α₂ s₂ g := by
  rw [← M.hardySobolevWeight_abs α₁, ← M.hardySobolevWeight_abs α₂]
  unfold hardySobolevWeight
  have hpoly_le : (1 + (M.logNorm g) ^ 2) ^ (s₁ / 2) ≤ (1 + (M.logNorm g) ^ 2) ^ (s₂ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (M.logNorm g)]) (by linarith)
  have hexp_le : max (M.normReal g ^ (-2 * |α₁|)) (M.normReal g ^ (2 * |α₁|)) ≤
      max (M.normReal g ^ (-2 * |α₂|)) (M.normReal g ^ (2 * |α₂|)) := by
    have ht := M.normReal_pos g
    rcases le_or_gt 1 (M.normReal g) with hg | hg
    · exact max_le
        ((Real.rpow_le_rpow_of_exponent_le hg (by linarith [abs_nonneg α₁, abs_nonneg α₂])).trans
          (le_max_right _ _))
        ((Real.rpow_le_rpow_of_exponent_le hg (by linarith)).trans (le_max_right _ _))
    · exact max_le
        ((Real.rpow_le_rpow_of_exponent_ge ht hg.le (by linarith)).trans (le_max_left _ _))
        ((Real.rpow_le_rpow_of_exponent_ge ht hg.le
          (by linarith [abs_nonneg α₁, abs_nonneg α₂])).trans (le_max_left _ _))
  exact mul_le_mul hexp_le hpoly_le (Real.rpow_nonneg (by positivity) _)
    (le_trans (Real.rpow_nonneg (M.normReal_pos g).le _) (le_max_left _ _))

/-- For `s ≥ 0`, the Hardy–Sobolev weight is bounded below by `1`. -/
theorem one_le_hardySobolevWeight {α s : ℝ} (hs : 0 ≤ s) (g : G) :
    1 ≤ M.hardySobolevWeight α s g := by
  have h := M.hardySobolevWeight_mono (α₁ := 0) (α₂ := α) (s₁ := 0) (s₂ := s)
    (by simp) hs g
  simpa using h

/-- Exponential-shift weight comparison: for `|a| ≤ α`,
`(|g|_G ^ a)^2 * w_{0, s}(g) ≤ w_{α, s}(g)`. -/
theorem rpow_normReal_mul_hardySobolevWeight_zero_le {α s a : ℝ} (ha : |a| ≤ α) (g : G) :
    (M.normReal g ^ a) ^ 2 * M.hardySobolevWeight 0 s g ≤ M.hardySobolevWeight α s g := by
  rw [hardySobolevWeight_zero_left]
  unfold hardySobolevWeight
  have ht := M.normReal_pos g
  have hsq : (M.normReal g ^ a) ^ 2 = M.normReal g ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; ring_nf
  rw [hsq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  have hab : -α ≤ a ∧ a ≤ α := abs_le.mp ha
  rcases le_or_gt 1 (M.normReal g) with hg | hg
  · exact (Real.rpow_le_rpow_of_exponent_le hg (by linarith)).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge ht hg.le (by linarith)).trans (le_max_left _ _)

/-- **Peetre submultiplicativity** of the Hardy–Sobolev weight for all `α, s : ℝ` and `g, x : G`:
`w_{α, s}(g * x) ≤ 2^(|s|/2) * w_{α, |s|}(g) * w_{α, s}(x)`. -/
theorem hardySobolevWeight_mul_le (α s : ℝ) (g x : G) :
    M.hardySobolevWeight α s (g * x) ≤
      (2 : ℝ) ^ (|s| / 2) * M.hardySobolevWeight α |s| g * M.hardySobolevWeight α s x := by
  rw [hardySobolevWeight_eq_weightProfile, M.normReal_mul]
  exact weightProfile_mul_le α s (M.normReal_pos g) (M.normReal_pos x)

/-- Ratio form of Peetre submultiplicativity:
`w_{α, s}(x) / w_{α, s}(g⁻¹ * x) ≤ 2^(|s|/2) * w_{α, |s|}(g)`. -/
theorem hardySobolevWeight_div_inv_mul_le (α s : ℝ) (g x : G) :
    M.hardySobolevWeight α s x / M.hardySobolevWeight α s (g⁻¹ * x) ≤
      (2 : ℝ) ^ (|s| / 2) * M.hardySobolevWeight α |s| g := by
  have h := M.hardySobolevWeight_mul_le α s g (g⁻¹ * x)
  rw [mul_inv_cancel_left] at h
  exact (div_le_iff₀ (M.hardySobolevWeight_pos α s (g⁻¹ * x))).mpr h

/-- On any compact subset `K ⊆ G`, the Hardy–Sobolev weight is bounded both above and below by
strictly positive constants. -/
theorem exists_bounds_hardySobolevWeight_of_isCompact (α s : ℝ) {K : Set G} (hK : IsCompact K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ g ∈ K, c ≤ M.hardySobolevWeight α s g ∧ M.hardySobolevWeight α s g ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, one_pos, fun _ h ↦ h.elim⟩
  · obtain ⟨gmin, _, hmin⟩ :=
      hK.exists_isMinOn hne (M.continuous_hardySobolevWeight α s).continuousOn
    obtain ⟨gmax, _, hmax⟩ :=
      hK.exists_isMaxOn hne (M.continuous_hardySobolevWeight α s).continuousOn
    exact ⟨M.hardySobolevWeight α s gmin, M.hardySobolevWeight α s gmax,
      M.hardySobolevWeight_pos α s gmin, M.hardySobolevWeight_pos α s gmax,
      fun g hg ↦ ⟨hmin hg, hmax hg⟩⟩

end Weights

/-! ### Weighted measures and Hardy–Sobolev Hilbert spaces $W_{[-\alpha, \alpha]}^{s,2}(G)$ -/

section Spaces

variable [MeasurableSpace G]

/-- The Hardy–Sobolev weighted Borel measure `w_{α, s} · μ` on `G`. -/
def hardySobolevMeasure (α s : ℝ) (μ : Measure G) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevWeight α s g)

/-- The equivalent smooth Hardy–Sobolev weighted Borel measure `w^{sm}_{α, s} · μ` on `G`. -/
def hardySobolevSmoothMeasure (α s : ℝ) (μ : Measure G) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevSmoothWeight α s g)

/-- Definitional formula for `MeasureTheory.ModulatedGroup.hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (α s : ℝ) (μ : Measure G) :
    M.hardySobolevMeasure α s μ =
      μ.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevWeight α s g) := by rfl

/-- Definitional formula for `MeasureTheory.ModulatedGroup.hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (α s : ℝ) (μ : Measure G) :
    M.hardySobolevSmoothMeasure α s μ =
      μ.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevSmoothWeight α s g) := by rfl

/-- The Hardy–Sobolev Hilbert space `W_{[-α, α]}^{s, 2}(G) := Lp ℂ 2 (w_{α, s} · μ)`. -/
abbrev HardySobolevSpace (α s : ℝ) (μ : Measure G) : Type _ :=
  Lp ℂ 2 (M.hardySobolevMeasure α s μ)

@[simp]
theorem hardySobolevMeasure_zero_zero (μ : Measure G) :
    M.hardySobolevMeasure 0 0 μ = μ := by
  simp [hardySobolevMeasure_def]

/-- `M.hardySobolevMeasure α s μ` is absolutely continuous with respect to `μ`. -/
theorem hardySobolevMeasure_absolutelyContinuous (α s : ℝ) (μ : Measure G) :
    M.hardySobolevMeasure α s μ ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- `M.hardySobolevSmoothMeasure α s μ` is absolutely continuous with respect to `μ`. -/
theorem hardySobolevSmoothMeasure_absolutelyContinuous (α s : ℝ) (μ : Measure G) :
    M.hardySobolevSmoothMeasure α s μ ≪ μ :=
  withDensity_absolutelyContinuous _ _

variable [BorelSpace G]

/-- `μ` is absolutely continuous with respect to `M.hardySobolevMeasure α s μ`. -/
theorem absolutelyContinuous_hardySobolevMeasure (α s : ℝ) (μ : Measure G) :
    μ ≪ M.hardySobolevMeasure α s μ :=
  absolutelyContinuous_withDensity_ofReal
    (M.continuous_hardySobolevWeight α s).measurable.aemeasurable
    (Eventually.of_forall (M.hardySobolevWeight_pos α s))

/-- `μ` is absolutely continuous with respect to `M.hardySobolevSmoothMeasure α s μ`. -/
theorem absolutelyContinuous_hardySobolevSmoothMeasure (α s : ℝ) (μ : Measure G) :
    μ ≪ M.hardySobolevSmoothMeasure α s μ :=
  absolutelyContinuous_withDensity_ofReal
    (M.continuous_hardySobolevSmoothWeight α s).measurable.aemeasurable
    (Eventually.of_forall (M.hardySobolevSmoothWeight_pos α s))

/-- The weighted Hardy–Sobolev measure of a locally finite measure is locally finite. -/
theorem isLocallyFiniteMeasure_hardySobolevMeasure (α s : ℝ) (μ : Measure G)
    [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (M.hardySobolevMeasure α s μ) := by
  let f : G → ℝ≥0 := fun g ↦ ⟨M.hardySobolevWeight α s g, (M.hardySobolevWeight_pos α s g).le⟩
  have hf : Continuous f := (M.continuous_hardySobolevWeight α s).subtype_mk _
  have heq : M.hardySobolevMeasure α s μ = μ.withDensity (fun g ↦ (f g : ℝ≥0∞)) := by
    rw [hardySobolevMeasure_def]
    congr 1; funext g
    exact ENNReal.ofReal_eq_coe_nnreal (M.hardySobolevWeight_pos α s g).le
  rw [heq]
  exact IsLocallyFiniteMeasure.withDensity_coe hf

/-- The weighted Hardy–Sobolev measure of a locally finite measure is $\sigma$-finite. -/
theorem sigmaFinite_hardySobolevMeasure (α s : ℝ) (μ : Measure G)
    [IsLocallyFiniteMeasure μ] :
    SigmaFinite (M.hardySobolevMeasure α s μ) := by
  have : SigmaCompactSpace G := M.sigmaCompactSpace
  have : IsLocallyFiniteMeasure (M.hardySobolevMeasure α s μ) :=
    M.isLocallyFiniteMeasure_hardySobolevMeasure α s μ
  infer_instance

/-- Canonical linear isometric equivalence `W_{[-α, α]}^{s,2}(G) ≃ₗᵢ[ℂ] L²(G, μ)` given by
multiplication by `√(w_{α, s})`. -/
def hardySobolevToL2 (α s : ℝ) (μ : Measure G) :
    M.HardySobolevSpace α s μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  TauCeti.weightL2Isometry ℂ μ (M.hardySobolevWeight α s)
    (Eventually.of_forall (M.hardySobolevWeight_pos α s))
    (M.continuous_hardySobolevWeight α s).measurable.aemeasurable

/-- `hardySobolevToL2` acts by pointwise multiplication by `√(w_{α, s})`. -/
theorem coeFn_hardySobolevToL2 (α s : ℝ) (μ : Measure G) (ψ : M.HardySobolevSpace α s μ) :
    M.hardySobolevToL2 α s μ ψ =ᵐ[μ] fun x ↦ √(M.hardySobolevWeight α s x) • ψ x :=
  TauCeti.coeFn_weightL2Isometry _ _ _ _ _ ψ

/-- `(hardySobolevToL2).symm` acts by pointwise multiplication by `(√(w_{α, s}))⁻¹`. -/
theorem coeFn_hardySobolevToL2_symm (α s : ℝ) (μ : Measure G) (f : Lp ℂ 2 μ) :
    (M.hardySobolevToL2 α s μ).symm f =ᵐ[μ] fun x ↦ (√(M.hardySobolevWeight α s x))⁻¹ • f x :=
  TauCeti.coeFn_weightL2Isometry_symm _ _ _ _ _ f

/-- Canonical isometry from the smooth-weighted space `L²(G, w^{sm}_{α, s} · μ)` to `L²(G, μ)`. -/
private def smoothToL2 (α s : ℝ) (μ : Measure G) :
    Lp ℂ 2 (M.hardySobolevSmoothMeasure α s μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  TauCeti.weightL2Isometry ℂ μ (M.hardySobolevSmoothWeight α s)
    (Eventually.of_forall (M.hardySobolevSmoothWeight_pos α s))
    (M.continuous_hardySobolevSmoothWeight α s).measurable.aemeasurable

private theorem coeFn_smoothToL2 (α s : ℝ) (μ : Measure G)
    (ψ : Lp ℂ 2 (M.hardySobolevSmoothMeasure α s μ)) :
    M.smoothToL2 α s μ ψ =ᵐ[μ] fun x ↦ √(M.hardySobolevSmoothWeight α s x) • ψ x :=
  TauCeti.coeFn_weightL2Isometry _ _ _ _ _ ψ

private theorem coeFn_smoothToL2_symm (α s : ℝ) (μ : Measure G) (f : Lp ℂ 2 μ) :
    (M.smoothToL2 α s μ).symm f =ᵐ[μ] fun x ↦ (√(M.hardySobolevSmoothWeight α s x))⁻¹ • f x :=
  TauCeti.coeFn_weightL2Isometry_symm _ _ _ _ _ f

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [BorelSpace G] in
private theorem memLp_top_ratio_of_bound {r : G → ℝ} (hr_meas : Measurable r) {C : ℝ}
    (hC : ∀ g, 0 ≤ r g ∧ r g ≤ C) (μ : Measure G) :
    MemLp (fun g ↦ (r g : ℂ)) ⊤ μ := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hr_meas).aestronglyMeasurable
    C (Eventually.of_forall fun g ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hC g).1]
  exact (hC g).2

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [BorelSpace G] in
private theorem norm_toLp_of_bound {ν : Measure G} {f : G → ℂ} (hf : MemLp f ⊤ ν) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ g, ‖f g‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp f hf, eLpNorm_exponent_top]
  · have h := eLpNormEssSup_le_of_ae_bound (μ := ν) (Eventually.of_forall hb)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)
  · exact hf.aestronglyMeasurable

private theorem memLp_top_smoothFwd (α s : ℝ) (μ : Measure G) :
    MemLp (fun g ↦ (√(M.hardySobolevSmoothWeight α s g / M.hardySobolevWeight α s g) : ℂ)) ⊤ μ :=
  memLp_top_ratio_of_bound
    (((M.continuous_hardySobolevSmoothWeight α s).div (M.continuous_hardySobolevWeight α s)
      fun g ↦ (M.hardySobolevWeight_pos α s g).ne').sqrt.measurable)
    (fun g ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt <|
      (div_le_iff₀ (M.hardySobolevWeight_pos α s g)).mpr
        (M.hardySobolevSmoothWeight_le_two_mul α s g)⟩) μ

private theorem memLp_top_smoothInv (α s : ℝ) (μ : Measure G) :
    MemLp (fun g ↦ (√(M.hardySobolevWeight α s g / M.hardySobolevSmoothWeight α s g) : ℂ)) ⊤ μ :=
  memLp_top_ratio_of_bound
    (((M.continuous_hardySobolevWeight α s).div (M.continuous_hardySobolevSmoothWeight α s)
      fun g ↦ (M.hardySobolevSmoothWeight_pos α s g).ne').sqrt.measurable)
    (C := 1)
    (fun g ↦ ⟨Real.sqrt_nonneg _, by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt <|
        (div_le_one (M.hardySobolevSmoothWeight_pos α s g)).mpr
          (M.hardySobolevWeight_le_smoothWeight α s g)⟩) μ

/-- Continuous linear equivalence between `W_{[-α, α]}^{s,2}(G)` and the smooth-weighted space
`L²(G, w^{sm}_{α, s} · μ)`, acting as the identity on almost-everywhere functions. -/
def hardySobolevSmoothEquiv (α s : ℝ) (μ : Measure G) :
    M.HardySobolevSpace α s μ ≃L[ℂ] Lp ℂ 2 (M.hardySobolevSmoothMeasure α s μ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((M.smoothToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
      Lp.multiplicationOperator ((M.memLp_top_smoothFwd α s μ).toLp _) ∘L
      (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap)
    ((M.hardySobolevToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
      Lp.multiplicationOperator ((M.memLp_top_smoothInv α s μ).toLp _) ∘L
      (M.smoothToL2 α s μ).toLinearIsometry.toContinuousLinearMap)
    (fun ψ ↦ by
      refine (M.hardySobolevToL2 α s μ).injective (Lp.ext ?_)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
      set u : Lp ℂ 2 μ := Lp.multiplicationOperator ((M.memLp_top_smoothFwd α s μ).toLp _)
        (M.hardySobolevToL2 α s μ ψ)
      filter_upwards [Lp.multiplicationOperator_ae ((M.memLp_top_smoothInv α s μ).toLp _) u,
        Lp.multiplicationOperator_ae ((M.memLp_top_smoothFwd α s μ).toLp _)
          (M.hardySobolevToL2 α s μ ψ),
        (M.memLp_top_smoothInv α s μ).coeFn_toLp,
        (M.memLp_top_smoothFwd α s μ).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4, smul_smul]
      have hprod :
          (√(M.hardySobolevWeight α s x / M.hardySobolevSmoothWeight α s x) : ℂ) *
            (√(M.hardySobolevSmoothWeight α s x / M.hardySobolevWeight α s x) : ℂ) = 1 := by
        norm_cast
        rw [← Real.sqrt_mul (div_nonneg (M.hardySobolevWeight_pos α s x).le
          (M.hardySobolevSmoothWeight_pos α s x).le),
          div_mul_div_cancel₀ (M.hardySobolevSmoothWeight_pos α s x).ne',
          div_self (M.hardySobolevWeight_pos α s x).ne', Real.sqrt_one]
      rw [hprod, one_smul])
    (fun φ ↦ by
      refine (M.smoothToL2 α s μ).injective (Lp.ext ?_)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
      set v : Lp ℂ 2 μ := Lp.multiplicationOperator ((M.memLp_top_smoothInv α s μ).toLp _)
        (M.smoothToL2 α s μ φ)
      filter_upwards [Lp.multiplicationOperator_ae ((M.memLp_top_smoothFwd α s μ).toLp _) v,
        Lp.multiplicationOperator_ae ((M.memLp_top_smoothInv α s μ).toLp _)
          (M.smoothToL2 α s μ φ),
        (M.memLp_top_smoothFwd α s μ).coeFn_toLp,
        (M.memLp_top_smoothInv α s μ).coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4, smul_smul]
      have hprod :
          (√(M.hardySobolevSmoothWeight α s x / M.hardySobolevWeight α s x) : ℂ) *
            (√(M.hardySobolevWeight α s x / M.hardySobolevSmoothWeight α s x) : ℂ) = 1 := by
        norm_cast
        rw [← Real.sqrt_mul (div_nonneg (M.hardySobolevSmoothWeight_pos α s x).le
          (M.hardySobolevWeight_pos α s x).le),
          div_mul_div_cancel₀ (M.hardySobolevWeight_pos α s x).ne',
          div_self (M.hardySobolevSmoothWeight_pos α s x).ne', Real.sqrt_one]
      rw [hprod, one_smul])

/-- `hardySobolevSmoothEquiv` acts as the identity on almost-everywhere functions. -/
theorem coeFn_hardySobolevSmoothEquiv (α s : ℝ) (μ : Measure G) (ψ : M.HardySobolevSpace α s μ) :
    M.hardySobolevSmoothEquiv α s μ ψ =ᵐ[μ] ψ := by
  have heq : M.hardySobolevSmoothEquiv α s μ ψ =
      (M.smoothToL2 α s μ).symm
        (Lp.multiplicationOperator ((M.memLp_top_smoothFwd α s μ).toLp _)
          (M.hardySobolevToL2 α s μ ψ)) := rfl
  rw [heq]
  filter_upwards [M.coeFn_smoothToL2_symm α s μ _,
    Lp.multiplicationOperator_ae ((M.memLp_top_smoothFwd α s μ).toLp _)
      (M.hardySobolevToL2 α s μ ψ),
    (M.memLp_top_smoothFwd α s μ).coeFn_toLp,
    M.coeFn_hardySobolevToL2 α s μ ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hw := M.hardySobolevWeight_pos α s x
  have hws := M.hardySobolevSmoothWeight_pos α s x
  have hr' : (√(M.hardySobolevSmoothWeight α s x))⁻¹ *
      (√(M.hardySobolevSmoothWeight α s x / M.hardySobolevWeight α s x) *
        √(M.hardySobolevWeight α s x)) = 1 := by
    rw [Real.sqrt_div hws.le]
    field_simp [(Real.sqrt_pos.mpr hw).ne', (Real.sqrt_pos.mpr hws).ne']
  calc (((√(M.hardySobolevSmoothWeight α s x))⁻¹ : ℝ) : ℂ) *
          ((√(M.hardySobolevSmoothWeight α s x / M.hardySobolevWeight α s x) : ℂ) *
            ((√(M.hardySobolevWeight α s x) : ℂ) * ψ x))
      = ((((√(M.hardySobolevSmoothWeight α s x))⁻¹ *
          (√(M.hardySobolevSmoothWeight α s x / M.hardySobolevWeight α s x) *
            √(M.hardySobolevWeight α s x)) : ℝ) : ℂ)) * ψ x := by push_cast; ring
    _ = ψ x := by rw [hr', Complex.ofReal_one, one_mul]

/-- Norm equivalence `‖ψ‖ ≤ ‖hardySobolevSmoothEquiv ψ‖ ≤ √2 * ‖ψ‖`. -/
theorem norm_hardySobolevSmoothEquiv_bounds (α s : ℝ) (μ : Measure G)
    (ψ : M.HardySobolevSpace α s μ) :
    ‖ψ‖ ≤ ‖M.hardySobolevSmoothEquiv α s μ ψ‖ ∧
      ‖M.hardySobolevSmoothEquiv α s μ ψ‖ ≤ √2 * ‖ψ‖ := by
  have hnorm_ψ : ‖ψ‖ = ‖M.hardySobolevToL2 α s μ ψ‖ :=
    ((M.hardySobolevToL2 α s μ).norm_map ψ).symm
  have hnorm_e : ‖M.hardySobolevSmoothEquiv α s μ ψ‖ =
      ‖M.smoothToL2 α s μ (M.hardySobolevSmoothEquiv α s μ ψ)‖ :=
    ((M.smoothToL2 α s μ).norm_map _).symm
  rw [hnorm_ψ, hnorm_e]
  have h1 : ∀ᵐ x ∂μ, ‖M.hardySobolevToL2 α s μ ψ x‖ ≤
      ‖M.smoothToL2 α s μ (M.hardySobolevSmoothEquiv α s μ ψ) x‖ := by
    filter_upwards [M.coeFn_hardySobolevToL2 α s μ ψ,
      M.coeFn_smoothToL2 α s μ (M.hardySobolevSmoothEquiv α s μ ψ),
      M.coeFn_hardySobolevSmoothEquiv α s μ ψ] with x h1 h2 h3
    rw [h1, h2, h3, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (M.hardySobolevWeight_le_smoothWeight α s x)) (norm_nonneg _)
  have h2 : ∀ᵐ x ∂μ, ‖M.smoothToL2 α s μ (M.hardySobolevSmoothEquiv α s μ ψ) x‖ ≤
      ‖(√2 : ℝ) • M.hardySobolevToL2 α s μ ψ x‖ := by
    filter_upwards [M.coeFn_hardySobolevToL2 α s μ ψ,
      M.coeFn_smoothToL2 α s μ (M.hardySobolevSmoothEquiv α s μ ψ),
      M.coeFn_hardySobolevSmoothEquiv α s μ ψ] with x h1 h2 h3
    rw [h1, h2, h3, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← mul_assoc, ← Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (M.hardySobolevSmoothWeight_le_two_mul α s x)) (norm_nonneg _)
  refine ⟨Lp.norm_le_norm_of_ae_le h1, ?_⟩
  have hsmul : ‖M.smoothToL2 α s μ (M.hardySobolevSmoothEquiv α s μ ψ)‖ ≤
      ‖(√2 : ℝ) • M.hardySobolevToL2 α s μ ψ‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h2, Lp.coeFn_smul (√2 : ℝ) (M.hardySobolevToL2 α s μ ψ)] with x hx hsm
    simpa [hsm] using hx
  rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmul

private theorem memLp_top_inclusionRatio {α₁ α₂ s₁ s₂ : ℝ} (hα : |α₁| ≤ |α₂|) (hs : s₁ ≤ s₂)
    (μ : Measure G) :
    MemLp (fun g ↦ (√(M.hardySobolevWeight α₁ s₁ g / M.hardySobolevWeight α₂ s₂ g) : ℂ)) ⊤ μ :=
  memLp_top_ratio_of_bound
    (((M.continuous_hardySobolevWeight α₁ s₁).div (M.continuous_hardySobolevWeight α₂ s₂)
      fun g ↦ (M.hardySobolevWeight_pos α₂ s₂ g).ne').sqrt.measurable)
    (C := 1)
    (fun g ↦ ⟨Real.sqrt_nonneg _, by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt <|
        (div_le_one (M.hardySobolevWeight_pos α₂ s₂ g)).mpr (M.hardySobolevWeight_mono hα hs g)⟩) μ

/-- Contractive continuous inclusion `W_{[-α₂, α₂]}^{s₂, 2}(G) →L[ℂ] W_{[-α₁, α₁]}^{s₁, 2}(G)`
whenever `|α₁| ≤ |α₂|` and `s₁ ≤ s₂`. -/
def hardySobolevInclusion {α₁ α₂ s₁ s₂ : ℝ} (hα : |α₁| ≤ |α₂|) (hs : s₁ ≤ s₂) (μ : Measure G) :
    M.HardySobolevSpace α₂ s₂ μ →L[ℂ] M.HardySobolevSpace α₁ s₁ μ :=
  (M.hardySobolevToL2 α₁ s₁ μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Lp.multiplicationOperator ((M.memLp_top_inclusionRatio hα hs μ).toLp _) ∘L
    (M.hardySobolevToL2 α₂ s₂ μ).toLinearIsometry.toContinuousLinearMap

/-- `hardySobolevInclusion` acts as the identity on almost-everywhere functions. -/
theorem coeFn_hardySobolevInclusion {α₁ α₂ s₁ s₂ : ℝ} (hα : |α₁| ≤ |α₂|) (hs : s₁ ≤ s₂)
    (μ : Measure G) (ψ : M.HardySobolevSpace α₂ s₂ μ) :
    M.hardySobolevInclusion hα hs μ ψ =ᵐ[μ] ψ := by
  have heq : M.hardySobolevInclusion hα hs μ ψ =
      (M.hardySobolevToL2 α₁ s₁ μ).symm
        (Lp.multiplicationOperator ((M.memLp_top_inclusionRatio hα hs μ).toLp _)
          (M.hardySobolevToL2 α₂ s₂ μ ψ)) := rfl
  rw [heq]
  filter_upwards [M.coeFn_hardySobolevToL2_symm α₁ s₁ μ _,
    Lp.multiplicationOperator_ae ((M.memLp_top_inclusionRatio hα hs μ).toLp _)
      (M.hardySobolevToL2 α₂ s₂ μ ψ),
    (M.memLp_top_inclusionRatio hα hs μ).coeFn_toLp,
    M.coeFn_hardySobolevToL2 α₂ s₂ μ ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hw1 := M.hardySobolevWeight_pos α₁ s₁ x
  have hw2 := M.hardySobolevWeight_pos α₂ s₂ x
  have hr' : (√(M.hardySobolevWeight α₁ s₁ x))⁻¹ *
      (√(M.hardySobolevWeight α₁ s₁ x / M.hardySobolevWeight α₂ s₂ x) *
        √(M.hardySobolevWeight α₂ s₂ x)) = 1 := by
    rw [Real.sqrt_div hw1.le]
    field_simp [(Real.sqrt_pos.mpr hw1).ne', (Real.sqrt_pos.mpr hw2).ne']
  calc (((√(M.hardySobolevWeight α₁ s₁ x))⁻¹ : ℝ) : ℂ) *
          ((√(M.hardySobolevWeight α₁ s₁ x / M.hardySobolevWeight α₂ s₂ x) : ℂ) *
            ((√(M.hardySobolevWeight α₂ s₂ x) : ℂ) * ψ x))
      = ((((√(M.hardySobolevWeight α₁ s₁ x))⁻¹ *
          (√(M.hardySobolevWeight α₁ s₁ x / M.hardySobolevWeight α₂ s₂ x) *
            √(M.hardySobolevWeight α₂ s₂ x)) : ℝ) : ℂ)) * ψ x := by push_cast; ring
    _ = ψ x := by rw [hr', Complex.ofReal_one, one_mul]

/-- The monotone Hardy–Sobolev inclusion is contractive (`‖inclusion‖ ≤ 1`). -/
theorem norm_hardySobolevInclusion_le {α₁ α₂ s₁ s₂ : ℝ} (hα : |α₁| ≤ |α₂|) (hs : s₁ ≤ s₂)
    (μ : Measure G) : ‖M.hardySobolevInclusion hα hs μ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, ← (M.hardySobolevToL2 α₁ s₁ μ).norm_map, ← (M.hardySobolevToL2 α₂ s₂ μ).norm_map]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [M.coeFn_hardySobolevToL2 α₁ s₁ μ (M.hardySobolevInclusion hα hs μ ψ),
    M.coeFn_hardySobolevToL2 α₂ s₂ μ ψ, M.coeFn_hardySobolevInclusion hα hs μ ψ] with x h1 h2 h3
  rw [h1, h2, h3, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (M.hardySobolevWeight_mono hα hs x)) (norm_nonneg _)

private theorem memLp_top_expShiftRatio {α a : ℝ} (s : ℝ) (ha : |a| ≤ α) (μ : Measure G) :
    MemLp (fun g ↦
      (((M.normReal g ^ a * √(M.hardySobolevWeight 0 s g / M.hardySobolevWeight α s g) : ℝ) : ℂ)))
      ⊤ μ :=
  memLp_top_ratio_of_bound
    (r := fun g ↦ M.normReal g ^ a * √(M.hardySobolevWeight 0 s g / M.hardySobolevWeight α s g))
    (((M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_ne_zero g)).mul
      (((M.continuous_hardySobolevWeight 0 s).div (M.continuous_hardySobolevWeight α s)
        fun g ↦ (M.hardySobolevWeight_pos α s g).ne').sqrt)).measurable)
    (C := 1)
    (fun g ↦ by
      have hnonneg : 0 ≤ M.normReal g ^ a *
          √(M.hardySobolevWeight 0 s g / M.hardySobolevWeight α s g) :=
        mul_nonneg (Real.rpow_nonneg (M.normReal_pos g).le _) (Real.sqrt_nonneg _)
      refine ⟨hnonneg, ?_⟩
      have hsq : (M.normReal g ^ a *
          √(M.hardySobolevWeight 0 s g / M.hardySobolevWeight α s g)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (M.hardySobolevWeight_pos 0 s g).le
          (M.hardySobolevWeight_pos α s g).le), mul_div_assoc']
        exact (div_le_one (M.hardySobolevWeight_pos α s g)).mpr
          (M.rpow_normReal_mul_hardySobolevWeight_zero_le ha g)
      nlinarith [sq_nonneg (M.normReal g ^ a *
        √(M.hardySobolevWeight 0 s g / M.hardySobolevWeight α s g) - 1)]) μ

/-- Contractive exponential-shift map `ψ ↦ |·|_G^a · ψ` from `W_{[-α, α]}^{s,2}(G)` into
`W_{{0}}^{s,2}(G)` whenever `|a| ≤ α`. -/
def expShiftCLM {α a : ℝ} (s : ℝ) (ha : |a| ≤ α) (μ : Measure G) :
    M.HardySobolevSpace α s μ →L[ℂ] M.HardySobolevSpace 0 s μ :=
  (M.hardySobolevToL2 0 s μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Lp.multiplicationOperator ((M.memLp_top_expShiftRatio s ha μ).toLp _) ∘L
    (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap

/-- `expShiftCLM` acts pointwise almost everywhere by multiplication by `|g|_G ^ a`. -/
theorem coeFn_expShiftCLM {α a : ℝ} (s : ℝ) (ha : |a| ≤ α) (μ : Measure G)
    (ψ : M.HardySobolevSpace α s μ) :
    M.expShiftCLM s ha μ ψ =ᵐ[μ] fun x ↦ ((M.normReal x ^ a : ℝ) : ℂ) * ψ x := by
  have heq : M.expShiftCLM s ha μ ψ =
      (M.hardySobolevToL2 0 s μ).symm
        (Lp.multiplicationOperator ((M.memLp_top_expShiftRatio s ha μ).toLp _)
          (M.hardySobolevToL2 α s μ ψ)) := rfl
  rw [heq]
  filter_upwards [M.coeFn_hardySobolevToL2_symm 0 s μ _,
    Lp.multiplicationOperator_ae ((M.memLp_top_expShiftRatio s ha μ).toLp _)
      (M.hardySobolevToL2 α s μ ψ),
    (M.memLp_top_expShiftRatio s ha μ).coeFn_toLp,
    M.coeFn_hardySobolevToL2 α s μ ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hw0 := M.hardySobolevWeight_pos 0 s x
  have hwa := M.hardySobolevWeight_pos α s x
  have hr' : (√(M.hardySobolevWeight 0 s x))⁻¹ *
      (M.normReal x ^ a * √(M.hardySobolevWeight 0 s x / M.hardySobolevWeight α s x) *
        √(M.hardySobolevWeight α s x)) = M.normReal x ^ a := by
    rw [Real.sqrt_div hw0.le]
    field_simp [(Real.sqrt_pos.mpr hw0).ne', (Real.sqrt_pos.mpr hwa).ne']
  calc (((√(M.hardySobolevWeight 0 s x))⁻¹ : ℝ) : ℂ) *
          (((M.normReal x ^ a *
              √(M.hardySobolevWeight 0 s x / M.hardySobolevWeight α s x) : ℝ) : ℂ) *
            ((√(M.hardySobolevWeight α s x) : ℂ) * ψ x))
      = ((((√(M.hardySobolevWeight 0 s x))⁻¹ *
          (M.normReal x ^ a * √(M.hardySobolevWeight 0 s x / M.hardySobolevWeight α s x) *
            √(M.hardySobolevWeight α s x)) : ℝ) : ℂ)) * ψ x := by push_cast; ring
    _ = ((M.normReal x ^ a : ℝ) : ℂ) * ψ x := by rw [hr']

/-- The exponential-shift operator `expShiftCLM` is contractive (`‖expShiftCLM s ha μ‖ ≤ 1`). -/
theorem norm_expShiftCLM_le {α a : ℝ} (s : ℝ) (ha : |a| ≤ α) (μ : Measure G) :
    ‖M.expShiftCLM s ha μ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, ← (M.hardySobolevToL2 0 s μ).norm_map, ← (M.hardySobolevToL2 α s μ).norm_map]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [M.coeFn_hardySobolevToL2 0 s μ (M.expShiftCLM s ha μ ψ),
    M.coeFn_hardySobolevToL2 α s μ ψ, M.coeFn_expShiftCLM s ha μ ψ] with x h1 h2 h3
  rw [h1, h2, h3, norm_smul, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (M.normReal_pos x).le _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hle : (√(M.hardySobolevWeight 0 s x) * M.normReal x ^ a) ^ 2 ≤
      (√(M.hardySobolevWeight α s x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (M.hardySobolevWeight_pos 0 s x).le,
      Real.sq_sqrt (M.hardySobolevWeight_pos α s x).le, mul_comm]
    exact M.rpow_normReal_mul_hardySobolevWeight_zero_le ha x
  exact le_of_sq_le_sq hle (Real.sqrt_nonneg _)

/-! ### Strongly continuous regular representation $\rho_G$ on $W_{[-\alpha, \alpha]}^{s,2}(G)$ -/

section RegularRep

/-- Real scalar ratio `x ↦ √(w_{α, s}(x) / w_{α, s}(g⁻¹ * x))` governing conjugation of left
translation into `L²(G, μ)`. -/
private def transWeightRatio (α s : ℝ) (g x : G) : ℝ :=
  √(M.hardySobolevWeight α s x / M.hardySobolevWeight α s (g⁻¹ * x))

omit [MeasurableSpace G] [BorelSpace G] in
private theorem transWeightRatio_nonneg (α s : ℝ) (g x : G) :
    0 ≤ M.transWeightRatio α s g x :=
  Real.sqrt_nonneg _

omit [MeasurableSpace G] [BorelSpace G] in
private theorem transWeightRatio_le (α s : ℝ) (g x : G) :
    M.transWeightRatio α s g x ≤ (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) := by
  have h2pow : √((2 : ℝ) ^ (|s| / 2)) = (2 : ℝ) ^ (|s| / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have h2 : (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) =
      √((2 : ℝ) ^ (|s| / 2) * M.hardySobolevWeight α |s| g) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg zero_le_two _), h2pow]
  rw [h2]
  exact Real.sqrt_le_sqrt (M.hardySobolevWeight_div_inv_mul_le α s g x)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_transWeightRatio (α s : ℝ) (g : G) :
    Continuous (M.transWeightRatio α s g) :=
  ((M.continuous_hardySobolevWeight α s).div
    ((M.continuous_hardySobolevWeight α s).comp (continuous_const_mul g⁻¹))
    fun x ↦ (M.hardySobolevWeight_pos α s (g⁻¹ * x)).ne').sqrt

private theorem memLp_top_transWeightRatio (α s : ℝ) (μ : Measure G) (g : G) :
    MemLp (fun x ↦ (M.transWeightRatio α s g x : ℂ)) ⊤ μ :=
  memLp_top_ratio_of_bound (M.continuous_transWeightRatio α s g).measurable
    (fun x ↦ ⟨M.transWeightRatio_nonneg α s g x, M.transWeightRatio_le α s g x⟩) μ

/-- The left-regular representation `ρ_G(g)` on `W_{[-α, α]}^{s,2}(G)`, acting pointwise almost
everywhere by `(ρ_G(g) ψ)(x) = ψ(g⁻¹ * x)`. Constructed by conjugating `M_{R_g} ∘ L_g` through
`hardySobolevToL2`. -/
def regularRep (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) :
    M.HardySobolevSpace α s μ →L[ℂ] M.HardySobolevSpace α s μ :=
  (M.hardySobolevToL2 α s μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Lp.multiplicationOperator ((M.memLp_top_transWeightRatio α s μ g).toLp _) ∘L
    (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap ∘L
    (M.hardySobolevToL2 α s μ).toLinearIsometry.toContinuousLinearMap

private theorem hardySobolevToL2_regularRep (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (ψ : M.HardySobolevSpace α s μ) :
    M.hardySobolevToL2 α s μ (M.regularRep α s μ g ψ) =
      Lp.multiplicationOperator ((M.memLp_top_transWeightRatio α s μ g).toLp _)
        (Lp.leftTranslation μ 2 ℂ g (M.hardySobolevToL2 α s μ ψ)) := by
  simp [regularRep]

/-- Pointwise almost-everywhere action `(ρ_G(g) ψ)(x) = ψ(g⁻¹ * x)` with respect to `μ`. -/
theorem coeFn_regularRep (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (ψ : M.HardySobolevSpace α s μ) :
    M.regularRep α s μ g ψ =ᵐ[μ] fun x ↦ ψ (g⁻¹ * x) := by
  have heq : M.regularRep α s μ g ψ =
      (M.hardySobolevToL2 α s μ).symm
        (Lp.multiplicationOperator ((M.memLp_top_transWeightRatio α s μ g).toLp _)
          (Lp.leftTranslation μ 2 ℂ g (M.hardySobolevToL2 α s μ ψ))) := rfl
  rw [heq]
  set fL : Lp ℂ 2 μ := Lp.leftTranslation μ 2 ℂ g (M.hardySobolevToL2 α s μ ψ)
  have hL := Lp.coeFn_leftTranslation (𝕜 := ℂ) g (M.hardySobolevToL2 α s μ ψ)
  have hU_shift := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
    (M.coeFn_hardySobolevToL2 α s μ ψ)
  filter_upwards [M.coeFn_hardySobolevToL2_symm α s μ _,
    Lp.multiplicationOperator_ae ((M.memLp_top_transWeightRatio α s μ g).toLp _) fL,
    (M.memLp_top_transWeightRatio α s μ g).coeFn_toLp, hL, hU_shift] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hwx := M.hardySobolevWeight_pos α s x
  have hwgx := M.hardySobolevWeight_pos α s (g⁻¹ * x)
  have hcancel : (√(M.hardySobolevWeight α s x))⁻¹ *
      (M.transWeightRatio α s g x * √(M.hardySobolevWeight α s (g⁻¹ * x))) = 1 := by
    simp only [transWeightRatio, Real.sqrt_div hwx.le]
    field_simp [(Real.sqrt_pos.mpr hwx).ne', (Real.sqrt_pos.mpr hwgx).ne']
  calc (((√(M.hardySobolevWeight α s x))⁻¹ : ℝ) : ℂ) *
          ((M.transWeightRatio α s g x : ℂ) *
            ((√(M.hardySobolevWeight α s (g⁻¹ * x)) : ℂ) * ψ (g⁻¹ * x)))
      = ((((√(M.hardySobolevWeight α s x))⁻¹ *
          (M.transWeightRatio α s g x *
            √(M.hardySobolevWeight α s (g⁻¹ * x))) : ℝ) : ℂ)) * ψ (g⁻¹ * x) := by
          push_cast; ring
    _ = ψ (g⁻¹ * x) := by rw [hcancel, Complex.ofReal_one, one_mul]

/-- Pointwise almost-everywhere action `(ρ_G(g) ψ)(x) = ψ(g⁻¹ * x)` with respect to the
Hardy–Sobolev measure `w_{α, s} · μ`. -/
theorem coeFn_regularRep_weighted (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (ψ : M.HardySobolevSpace α s μ) :
    M.regularRep α s μ g ψ =ᵐ[M.hardySobolevMeasure α s μ] fun x ↦ ψ (g⁻¹ * x) :=
  (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_eq (M.coeFn_regularRep α s μ g ψ)

/-- Peetre norm bound on the regular representation applied to `ψ`. -/
theorem norm_regularRep_apply_le (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (ψ : M.HardySobolevSpace α s μ) :
    ‖M.regularRep α s μ g ψ‖ ≤
      (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) * ‖ψ‖ := by
  rw [← (M.hardySobolevToL2 α s μ).norm_map, M.hardySobolevToL2_regularRep α s μ g ψ]
  have hbound : ‖(M.memLp_top_transWeightRatio α s μ g).toLp _‖ ≤
      (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) :=
    norm_toLp_of_bound (M.memLp_top_transWeightRatio α s μ g)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _)) fun x ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (M.transWeightRatio_nonneg α s g x)]
        exact M.transWeightRatio_le α s g x
  calc ‖Lp.multiplicationOperator ((M.memLp_top_transWeightRatio α s μ g).toLp _)
          (Lp.leftTranslation μ 2 ℂ g (M.hardySobolevToL2 α s μ ψ))‖
      ≤ ‖(M.memLp_top_transWeightRatio α s μ g).toLp _‖ *
          ‖Lp.leftTranslation μ 2 ℂ g (M.hardySobolevToL2 α s μ ψ)‖ :=
        Lp.norm_multiplicationOperator_apply_le _ _
    _ = ‖(M.memLp_top_transWeightRatio α s μ g).toLp _‖ * ‖ψ‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    _ ≤ (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg ψ)

/-- Operator norm bound `‖ρ_G(g)‖ ≤ 2^(|s|/4) * √(w_{α, |s|}(g))`. -/
theorem norm_regularRep_le (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) :
    ‖M.regularRep α s μ g‖ ≤ (2 : ℝ) ^ (|s| / 4) * √(M.hardySobolevWeight α |s| g) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _))
    (M.norm_regularRep_apply_le α s μ g)

@[simp]
theorem regularRep_one (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] :
    M.regularRep α s μ 1 = ContinuousLinearMap.id ℂ (M.HardySobolevSpace α s μ) := by
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [M.coeFn_regularRep_weighted α s μ 1 ψ] with x hx
  simpa using hx

/-- Group homomorphism law `ρ_G(g * h) = ρ_G(g) ∘ ρ_G(h)`. -/
theorem regularRep_mul (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant] (g h : G) :
    M.regularRep α s μ (g * h) = M.regularRep α s μ g ∘L M.regularRep α s μ h := by
  ext1 ψ
  refine Lp.ext <| (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_eq ?_
  have hshift := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
    (M.coeFn_regularRep α s μ h ψ)
  filter_upwards [M.coeFn_regularRep α s μ (g * h) ψ,
    M.coeFn_regularRep α s μ g (M.regularRep α s μ h ψ), hshift] with x hgh hg hh
  rw [hgh, ContinuousLinearMap.comp_apply, hg, hh, mul_inv_rev, mul_assoc]

/-- The regular representation acts isometrically for every element `k ∈ G¹`. -/
theorem norm_regularRep_of_mem_kernel (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    {k : G} (hk : k ∈ M.kernel) (ψ : M.HardySobolevSpace α s μ) :
    ‖M.regularRep α s μ k ψ‖ = ‖ψ‖ := by
  have hratio : ∀ᵐ x ∂μ, ‖((M.memLp_top_transWeightRatio α s μ k).toLp _) x‖ = 1 := by
    filter_upwards [(M.memLp_top_transWeightRatio α s μ k).coeFn_toLp] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (M.transWeightRatio_nonneg α s k x)]
    simp only [transWeightRatio, M.hardySobolevWeight_mul_kernel α s (inv_mem hk) x,
      div_self (M.hardySobolevWeight_pos α s x).ne', Real.sqrt_one]
  rw [← (M.hardySobolevToL2 α s μ).norm_map, M.hardySobolevToL2_regularRep α s μ k ψ,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hratio,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- At `α = 0, s = 0`, the regular representation is unitary (isometric). -/
theorem norm_regularRep_zero_zero (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (ψ : M.HardySobolevSpace 0 0 μ) :
    ‖M.regularRep 0 0 μ g ψ‖ = ‖ψ‖ := by
  have hratio : ∀ᵐ x ∂μ, ‖((M.memLp_top_transWeightRatio 0 0 μ g).toLp _) x‖ = 1 := by
    filter_upwards [(M.memLp_top_transWeightRatio 0 0 μ g).coeFn_toLp] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (M.transWeightRatio_nonneg 0 0 g x)]
    simp [transWeightRatio]
  rw [← (M.hardySobolevToL2 0 0 μ).norm_map, M.hardySobolevToL2_regularRep 0 0 μ g ψ,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hratio,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- At `α = 0, s = 0`, `hardySobolevToL2` intertwines `regularRep` with `Lp.leftTranslation`. -/
theorem hardySobolevToL2_zero_zero_regularRep (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (ψ : M.HardySobolevSpace 0 0 μ) :
    M.hardySobolevToL2 0 0 μ (M.regularRep 0 0 μ g ψ) =
      Lp.leftTranslation μ 2 ℂ g (M.hardySobolevToL2 0 0 μ ψ) := by
  refine Lp.ext ?_
  have hshift := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
    (M.coeFn_hardySobolevToL2 0 0 μ ψ)
  filter_upwards [M.coeFn_hardySobolevToL2 0 0 μ (M.regularRep 0 0 μ g ψ),
    M.coeFn_regularRep 0 0 μ g ψ, Lp.coeFn_leftTranslation (𝕜 := ℂ) g (M.hardySobolevToL2 0 0 μ ψ),
    hshift] with x h1 h2 h3 h4
  simp [h1, h2, h3, h4]

/-- **Strong continuity of the regular representation** on `W_{[-α, α]}^{s,2}(G)` for every
left-invariant locally finite inner-regular Borel measure `μ` (e.g. any regular Haar measure),
requiring no countability hypothesis on `G`. -/
theorem continuous_regularRep_apply (α s : ℝ) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] (ψ : M.HardySobolevSpace α s μ) :
    Continuous fun g ↦ M.regularRep α s μ g ψ := by
  rw [continuous_iff_continuousAt]
  intro g₀
  set U := M.hardySobolevToL2 α s μ
  set f : Lp ℂ 2 μ := U ψ
  have hU_apply (g : G) : U (M.regularRep α s μ g ψ) =
      Lp.multiplicationOperator ((M.memLp_top_transWeightRatio α s μ g).toLp _)
        (Lp.leftTranslation μ 2 ℂ g f) :=
    M.hardySobolevToL2_regularRep α s μ g ψ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: Uniform bound on `R_g` in a compact neighborhood of `g₀`.
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨_, Cw, _, hCw_pos, hCw⟩ := M.exists_bounds_hardySobolevWeight_of_isCompact α |s| hK_comp
  set C : ℝ := (2 : ℝ) ^ (|s| / 4) * √Cw
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr hCw_pos)
  have hR_bound : ∀ g ∈ K, ∀ x : G, M.transWeightRatio α s g x ≤ C := fun g hg x ↦
    (M.transWeightRatio_le α s g x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hCw g hg).2) (by positivity))
  -- Step 2: Term 1 — `L_g f → L_{g₀} f` in `Lp ℂ 2 μ`.
  have hL_cont : ContinuousAt (fun g ↦ Lp.leftTranslation μ 2 ℂ g f) g₀ :=
    (Lp.continuous_leftTranslation_apply (μ := μ) (p := 2) (𝕜 := ℂ)
      ENNReal.ofNat_ne_top f).continuousAt
  have h1_ev : ∀ᶠ g in 𝓝 g₀, ‖Lp.leftTranslation μ 2 ℂ g f - Lp.leftTranslation μ 2 ℂ g₀ f‖ <
      ε / (2 * C) := by
    have hlt := (Metric.tendsto_nhds.mp hL_cont.tendsto) (ε / (2 * C)) (by positivity)
    filter_upwards [hlt] with g hg
    rwa [dist_eq_norm] at hg
  -- Step 3: Term 2 — `(R_g - R_{g₀}) · L_{g₀} f → 0` in `L²(μ)` by DCT along `t → |g₀|_G` in `ℝ`.
  set h0 : Lp ℂ 2 μ := Lp.leftTranslation μ 2 ℂ g₀ f
  set t₀ : ℝ := M.normReal g₀
  have ht₀_pos : 0 < t₀ := M.normReal_pos g₀
  let rT : ℝ → G → ℝ := fun t x ↦
    √(weightProfile α s (M.normReal x) / weightProfile α s (t⁻¹ * M.normReal x))
  have hrT_eq : ∀ g x, M.transWeightRatio α s g x = rT (M.normReal g) x := fun g x ↦ by
    simp only [transWeightRatio, rT, hardySobolevWeight_eq_weightProfile, M.normReal_mul,
      M.normReal_inv]
  have hI_comp : IsCompact (Icc (t₀ / 2) (2 * t₀)) := isCompact_Icc
  have hI_pos : ∀ t ∈ Icc (t₀ / 2) (2 * t₀), 0 < t := fun t ht ↦ by linarith [ht.1]
  have hI_mem : Icc (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨tMax, _, htMax⟩ := hI_comp.exists_isMaxOn ⟨t₀, by linarith, by linarith⟩
    ((continuousOn_weightProfile α |s|).mono fun t ht ↦ hI_pos t ht)
  set C' : ℝ := (2 : ℝ) ^ (|s| / 4) * √(weightProfile α |s| tMax)
  have hC'_nonneg : 0 ≤ C' := by positivity
  have hrT_le : ∀ t ∈ Icc (t₀ / 2) (2 * t₀), ∀ x : G, rT t x ≤ C' := fun t ht x ↦ by
    have ht_pos : 0 < t := hI_pos t ht
    have hdiv : weightProfile α s (M.normReal x) / weightProfile α s (t⁻¹ * M.normReal x) ≤
        (2 : ℝ) ^ (|s| / 2) * weightProfile α |s| t := by
      have hm := weightProfile_mul_le α s ht_pos (mul_pos (inv_pos.mpr ht_pos) (M.normReal_pos x))
      rw [mul_inv_cancel_left₀ ht_pos.ne'] at hm
      exact (div_le_iff₀ (weightProfile_pos α s
        (mul_pos (inv_pos.mpr ht_pos) (M.normReal_pos x)))).mpr hm
    have h2pow : √((2 : ℝ) ^ (|s| / 2)) = (2 : ℝ) ^ (|s| / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have h2 : C' = √((2 : ℝ) ^ (|s| / 2) * weightProfile α |s| tMax) := by
      simp only [C', Real.sqrt_mul (Real.rpow_nonneg zero_le_two _), h2pow]
    rw [h2]
    exact Real.sqrt_le_sqrt (hdiv.trans
      (mul_le_mul_of_nonneg_left (htMax ht) (Real.rpow_nonneg zero_le_two _)))
  have hInt_tendsto : Tendsto
      (fun t : ℝ ↦ ∫ x, ‖((rT t x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2 ∂μ) (𝓝 t₀) (𝓝 0) := by
    have hbound_int : Integrable (fun x ↦ (2 * C') ^ 2 * ‖h0 x‖ ^ 2) μ :=
      ((Lp.memLp h0).norm.integrable_sq).const_mul _
    have hF_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun x ↦ ‖((rT t x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2) μ := by
      filter_upwards [hI_mem] with t ht
      have ht_pos : 0 < t := hI_pos t ht
      have hr_cont : Continuous fun x : G ↦ rT t x := by
        have h1 : Continuous fun x : G ↦ weightProfile α s (M.normReal x) :=
          M.continuous_hardySobolevWeight α s
        have h2 : Continuous fun x : G ↦ weightProfile α s (t⁻¹ * M.normReal x) := by
          rw [continuous_iff_continuousAt]
          intro x
          exact ContinuousAt.comp (f := fun y : G ↦ t⁻¹ * M.normReal y)
            ((continuousOn_weightProfile α s).continuousAt
              (isOpen_Ioi.mem_nhds (mul_pos (inv_pos.mpr ht_pos) (M.normReal_pos x))))
            ((continuous_const.mul M.continuous_normReal).continuousAt (x := x))
        exact (h1.div h2 fun x ↦ (weightProfile_pos α s
          (mul_pos (inv_pos.mpr ht_pos) (M.normReal_pos x))).ne').sqrt
      have hr0_cont : Continuous fun x : G ↦ rT t₀ x := by
        have : (fun x : G ↦ rT t₀ x) = M.transWeightRatio α s g₀ :=
          funext fun x ↦ (hrT_eq g₀ x).symm
        rw [this]; exact M.continuous_transWeightRatio α s g₀
      exact (((Complex.continuous_ofReal.comp (hr_cont.sub hr0_cont)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable h0)).norm).pow 2
    have hF_bound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ x ∂μ,
        ‖‖((rT t x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2‖ ≤ (2 * C') ^ 2 * ‖h0 x‖ ^ 2 := by
      filter_upwards [hI_mem] with t ht
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs]
      have hdiff : |rT t x - rT t₀ x| ≤ 2 * C' := by
        have h1 : 0 ≤ rT t x := Real.sqrt_nonneg _
        have h2 : 0 ≤ rT t₀ x := Real.sqrt_nonneg _
        have h3 : rT t x ≤ C' := hrT_le t ht x
        have h4 : rT t₀ x ≤ C' := hrT_le t₀ ⟨by linarith, by linarith⟩ x
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * C')]; exact hdiff))
        (sq_nonneg _)
    have hF_pt : ∀ᵐ x ∂μ, Tendsto
        (fun t : ℝ ↦ ‖((rT t x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
      refine Eventually.of_forall fun x ↦ ?_
      have hcont_t : ContinuousAt (fun t : ℝ ↦ rT t x) t₀ := by
        have hinv : ContinuousAt (fun t : ℝ ↦ t⁻¹ * M.normReal x) t₀ :=
          (continuousAt_inv₀ ht₀_pos.ne').mul continuousAt_const
        have hden : ContinuousAt (fun t : ℝ ↦ weightProfile α s (t⁻¹ * M.normReal x)) t₀ :=
          ContinuousAt.comp (f := fun t : ℝ ↦ t⁻¹ * M.normReal x)
            ((continuousOn_weightProfile α s).continuousAt
              (isOpen_Ioi.mem_nhds (mul_pos (inv_pos.mpr ht₀_pos) (M.normReal_pos x)))) hinv
        exact ((continuousAt_const.div hden
          (weightProfile_pos α s (mul_pos (inv_pos.mpr ht₀_pos) (M.normReal_pos x))).ne')).sqrt
      have hsub : Tendsto (fun t : ℝ ↦ rT t x - rT t₀ x) (𝓝 t₀) (𝓝 0) := by
        simpa [sub_self] using hcont_t.tendsto.sub (tendsto_const_nhds (x := rT t₀ x))
      have hmul : Tendsto (fun t : ℝ ↦ ‖((rT t x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2)
          (𝓝 t₀) (𝓝 (‖((0 : ℝ) : ℂ) * h0 x‖ ^ 2)) :=
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hsub).mul
          tendsto_const_nhds).norm).pow 2
      simpa using hmul
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ (2 * C') ^ 2 * ‖h0 x‖ ^ 2)
        hF_meas hF_bound hbound_int hF_pt
  have h2_ev_t : ∀ᶠ t in 𝓝 t₀,
      ∫ x, ‖((rT t x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2 ∂μ < (ε / 2) ^ 2 :=
    hInt_tendsto.eventually (Iio_mem_nhds (by positivity))
  have h2_ev : ∀ᶠ g in 𝓝 g₀,
      ∫ x, ‖((rT (M.normReal g) x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2 ∂μ < (ε / 2) ^ 2 :=
    M.continuous_normReal.continuousAt.eventually h2_ev_t
  -- Step 4: Combine both terms on `𝓝 g₀`.
  filter_upwards [hK_nhds, h1_ev, h2_ev] with g hgK hg1 hg2
  rw [dist_eq_norm, ← U.norm_map, map_sub, hU_apply g, hU_apply g₀]
  set Mg := Lp.multiplicationOperator (E := ℂ) ((M.memLp_top_transWeightRatio α s μ g).toLp _)
  set Mg₀ := Lp.multiplicationOperator (E := ℂ) ((M.memLp_top_transWeightRatio α s μ g₀).toLp _)
  have hsplit : Mg (Lp.leftTranslation μ 2 ℂ g f) - Mg₀ h0 =
      Mg (Lp.leftTranslation μ 2 ℂ g f - h0) + (Mg - Mg₀) h0 := by
    simp [map_sub]
  rw [hsplit]
  have hterm1 : ‖Mg (Lp.leftTranslation μ 2 ℂ g f - h0)‖ < ε / 2 := by
    have hMg : ‖(M.memLp_top_transWeightRatio α s μ g).toLp _‖ ≤ C :=
      norm_toLp_of_bound _ hC_pos.le fun x ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (M.transWeightRatio_nonneg α s g x)]
        exact hR_bound g hgK x
    calc ‖Mg (Lp.leftTranslation μ 2 ℂ g f - h0)‖
        ≤ ‖(M.memLp_top_transWeightRatio α s μ g).toLp _‖ *
            ‖Lp.leftTranslation μ 2 ℂ g f - h0‖ := Lp.norm_multiplicationOperator_apply_le _ _
      _ ≤ C * ‖Lp.leftTranslation μ 2 ℂ g f - h0‖ :=
          mul_le_mul_of_nonneg_right hMg (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hg1 hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have hterm2 : ‖(Mg - Mg₀) h0‖ < ε / 2 := by
    have hsq : ‖(Mg - Mg₀) h0‖ ^ 2 =
        ∫ x, ‖((rT (M.normReal g) x - rT t₀ x : ℝ) : ℂ) * h0 x‖ ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Mg h0) (Mg₀ h0),
        Lp.multiplicationOperator_ae ((M.memLp_top_transWeightRatio α s μ g).toLp _) h0,
        Lp.multiplicationOperator_ae ((M.memLp_top_transWeightRatio α s μ g₀).toLp _) h0,
        (M.memLp_top_transWeightRatio α s μ g).coeFn_toLp,
        (M.memLp_top_transWeightRatio α s μ g₀).coeFn_toLp] with x hs hm1 hm2 hr1 hr2
      change ‖(Mg h0 - Mg₀ h0) x‖ ^ 2 = _
      rw [hs, Pi.sub_apply, hm1, hm2, hr1, hr2, smul_eq_mul, smul_eq_mul, ← sub_mul,
        ← Complex.ofReal_sub, hrT_eq g x, hrT_eq g₀ x]
    have hlt_sq : ‖(Mg - Mg₀) h0‖ ^ 2 < (ε / 2) ^ 2 := hsq.trans_lt hg2
    nlinarith [norm_nonneg ((Mg - Mg₀) h0), half_pos hε]
  exact (norm_add_le _ _).trans_lt (by linarith)

end RegularRep

/-! ### Truncation / multiplication operators $M_\rho$ on $W_{[-\alpha, \alpha]}^{s,2}(G)$ -/

section TruncationOp

omit [BorelSpace G] in
/-- Transport `MemLp ρ ⊤ μ` to `MemLp ρ ⊤ (M.hardySobolevMeasure α s μ)` via mutual absolute
continuity. -/
private theorem memLp_top_hardySobolevMeasure (α s : ℝ) (μ : Measure G) {ρ : G → ℂ}
    (hρ : MemLp ρ ⊤ μ) : MemLp ρ ⊤ (M.hardySobolevMeasure α s μ) := by
  have hlt : eLpNormEssSup ρ μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (f := ρ) (μ := μ)]
    · exact hρ.eLpNorm_lt_top.ne
    · exact hρ.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂M.hardySobolevMeasure α s μ, ‖ρ x‖ ≤ (eLpNormEssSup ρ μ).toReal := by
    refine (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_le ?_
    filter_upwards [ae_le_eLpNormEssSup (f := ρ) (μ := μ)] with x hx
    simpa [ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono hlt hx
  exact memLp_top_of_bound
    (hρ.aestronglyMeasurable.mono_ac (M.hardySobolevMeasure_absolutelyContinuous α s μ)) _ hbound

/-- The truncation / multiplication operator `M_ρ : W_{[-α, α]}^{s,2}(G) →L[ℂ] W_{[-α, α]}^{s,2}(G)`
for any essentially bounded symbol `ρ` (`hρ : MemLp ρ ⊤ μ`). -/
def truncationOp (α s : ℝ) (μ : Measure G) (ρ : G → ℂ) (hρ : MemLp ρ ⊤ μ) :
    M.HardySobolevSpace α s μ →L[ℂ] M.HardySobolevSpace α s μ :=
  Lp.multiplicationOperator ((M.memLp_top_hardySobolevMeasure α s μ hρ).toLp ρ)

omit [BorelSpace G] in
/-- Pointwise almost-everywhere action `(M_ρ ψ)(x) = ρ(x) * ψ(x)` under `w_{α, s} · μ`. -/
theorem coeFn_truncationOp_weighted (α s : ℝ) (μ : Measure G) {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.truncationOp α s μ ρ hρ ψ =ᵐ[M.hardySobolevMeasure α s μ] fun x ↦ ρ x * ψ x := by
  have heq : M.truncationOp α s μ ρ hρ ψ =
      Lp.multiplicationOperator ((M.memLp_top_hardySobolevMeasure α s μ hρ).toLp ρ) ψ := rfl
  rw [heq]
  filter_upwards [Lp.multiplicationOperator_ae
      ((M.memLp_top_hardySobolevMeasure α s μ hρ).toLp ρ) ψ,
    (M.memLp_top_hardySobolevMeasure α s μ hρ).coeFn_toLp] with x h1 h2
  rw [h1, h2, smul_eq_mul]

/-- Pointwise almost-everywhere action `(M_ρ ψ)(x) = ρ(x) * ψ(x)` under `μ`. -/
theorem coeFn_truncationOp (α s : ℝ) (μ : Measure G) {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.truncationOp α s μ ρ hρ ψ =ᵐ[μ] fun x ↦ ρ x * ψ x :=
  (M.absolutelyContinuous_hardySobolevMeasure α s μ).ae_eq
    (M.coeFn_truncationOp_weighted α s μ hρ ψ)

omit [BorelSpace G] in
/-- Pointwise bound on `M_ρ ψ` from a uniform bound on `ρ`. -/
theorem norm_truncationOp_apply_le_of_bound (α s : ℝ) (μ : Measure G) {ρ : G → ℂ}
    (hρ : MemLp ρ ⊤ μ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ g, ‖ρ g‖ ≤ C)
    (ψ : M.HardySobolevSpace α s μ) :
    ‖M.truncationOp α s μ ρ hρ ψ‖ ≤ C * ‖ψ‖ := by
  have hle : ‖(M.memLp_top_hardySobolevMeasure α s μ hρ).toLp ρ‖ ≤ C :=
    norm_toLp_of_bound (M.memLp_top_hardySobolevMeasure α s μ hρ) hC hb
  exact (Lp.norm_multiplicationOperator_apply_le _ ψ).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg ψ))

omit [BorelSpace G] in
/-- Operator norm bound `‖M_ρ‖ ≤ C` from a uniform bound `‖ρ g‖ ≤ C`. -/
theorem norm_truncationOp_le_of_bound (α s : ℝ) (μ : Measure G) {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ g, ‖ρ g‖ ≤ C) :
    ‖M.truncationOp α s μ ρ hρ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (M.norm_truncationOp_apply_le_of_bound α s μ hρ hC hb)

/-- Every `(Λ, ε)`-cutoff induces a contractive truncation operator `‖M_ρ‖ ≤ 1`. -/
theorem norm_truncationOp_le_one_of_isCutoff (α s : ℝ) (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {Λ ε : ℝ} (hΛ : 0 < Λ) {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) :
    ‖M.truncationOp α s μ ρ (hρ.memLp μ hΛ ⊤)‖ ≤ 1 :=
  M.norm_truncationOp_le_of_bound α s μ (hρ.memLp μ hΛ ⊤) zero_le_one hρ.norm_le_one

/-- `hardySobolevToL2` intertwines `truncationOp` with `Lp.multiplicationOperator` on `L²(μ)`. -/
theorem hardySobolevToL2_truncationOp (α s : ℝ) (μ : Measure G) {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    (ψ : M.HardySobolevSpace α s μ) :
    M.hardySobolevToL2 α s μ (M.truncationOp α s μ ρ hρ ψ) =
      Lp.multiplicationOperator (hρ.toLp ρ) (M.hardySobolevToL2 α s μ ψ) := by
  refine Lp.ext ?_
  filter_upwards [M.coeFn_hardySobolevToL2 α s μ (M.truncationOp α s μ ρ hρ ψ),
    M.coeFn_truncationOp α s μ hρ ψ,
    Lp.multiplicationOperator_ae (hρ.toLp ρ) (M.hardySobolevToL2 α s μ ψ),
    hρ.coeFn_toLp, M.coeFn_hardySobolevToL2 α s μ ψ] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  ring

omit [BorelSpace G] in
/-- `M_ρ` is self-adjoint whenever `ρ` is real-valued (`star (ρ g) = ρ g`). -/
theorem isSelfAdjoint_truncationOp (α s : ℝ) (μ : Measure G) {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    (hstar : ∀ g, star (ρ g) = ρ g) :
    IsSelfAdjoint (M.truncationOp α s μ ρ hρ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, truncationOp,
    Lp.adjoint_multiplicationOperator]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star ((M.memLp_top_hardySobolevMeasure α s μ hρ).toLp ρ),
    (M.memLp_top_hardySobolevMeasure α s μ hρ).coeFn_toLp] with x h1 h2
  rw [h1, Pi.star_apply, h2, hstar x]

omit [BorelSpace G] in
/-- `M_ρ` is a positive operator on `W_{[-α, α]}^{s,2}(G)` whenever `ρ` is real nonnegative. -/
theorem isPositive_truncationOp (α s : ℝ) (μ : Measure G) {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    (him : ∀ g, (ρ g).im = 0) (hre : ∀ g, 0 ≤ (ρ g).re) :
    (M.truncationOp α s μ ρ hρ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hinner : ⟪M.truncationOp α s μ ρ hρ ψ, ψ⟫ =
      ∫ x, (((ρ x).re * ‖ψ x‖ ^ 2 : ℝ) : ℂ) ∂M.hardySobolevMeasure α s μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [M.coeFn_truncationOp_weighted α s μ hρ ψ] with x hx
    rw [hx, RCLike.inner_apply, map_mul]
    have hρ_eq : ρ x = ((ρ x).re : ℂ) := Complex.ext rfl (by simp [him x])
    rw [hρ_eq, Complex.conj_ofReal, mul_comm (ψ x), mul_assoc, mul_comm (starRingEnd ℂ (ψ x)),
      Complex.mul_conj']
    push_cast
    rfl
  rw [hinner, _root_.integral_complex_ofReal]
  exact ⟨by simp, integral_nonneg fun x ↦ mul_nonneg (hre x) (sq_nonneg _)⟩

/-- A `G¹`-invariant truncation operator `M_ρ` commutes with `ρ_G(k)` for every `k ∈ G¹`. -/
theorem truncationOp_comp_regularRep_of_kernel_invariant (α s : ℝ) (μ : Measure G)
    [μ.IsMulLeftInvariant] {ρ : G → ℂ} (hρ : MemLp ρ ⊤ μ)
    (hinv : ∀ k ∈ M.kernel, ∀ g : G, ρ (k * g) = ρ g) {k : G} (hk : k ∈ M.kernel) :
    M.truncationOp α s μ ρ hρ ∘L M.regularRep α s μ k =
      M.regularRep α s μ k ∘L M.truncationOp α s μ ρ hρ := by
  ext1 ψ
  refine Lp.ext <| (M.hardySobolevMeasure_absolutelyContinuous α s μ).ae_eq ?_
  have hshift := (measurePreserving_mul_left μ k⁻¹).quasiMeasurePreserving.ae
    (M.coeFn_truncationOp α s μ hρ ψ)
  filter_upwards [M.coeFn_truncationOp α s μ hρ (M.regularRep α s μ k ψ),
    M.coeFn_regularRep α s μ k ψ,
    M.coeFn_regularRep α s μ k (M.truncationOp α s μ ρ hρ ψ), hshift] with x h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3, h4,
    hinv k⁻¹ (inv_mem hk) x]

omit [BorelSpace G] in
/-- Strong operator convergence `M_{ρ_i} ψ → ψ` along any countably generated filter for a
uniformly bounded family `ρ_i` converging pointwise to `1`. -/
theorem tendsto_truncationOp_id (α s : ℝ) (μ : Measure G) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ρ : ι → G → ℂ} (hρ : ∀ i, MemLp (ρ i) ⊤ μ) {C : ℝ}
    (hC : ∀ i g, ‖ρ i g‖ ≤ C) (htend : ∀ g : G, Tendsto (fun i ↦ ρ i g) l (𝓝 1))
    (ψ : M.HardySobolevSpace α s μ) :
    Tendsto (fun i ↦ M.truncationOp α s μ (ρ i) (hρ i) ψ) l (𝓝 ψ) := by
  set ν := M.hardySobolevMeasure α s μ
  have hC1 : 0 ≤ max C 0 + 1 := by positivity
  have hInt : Tendsto (fun i ↦ ∫ x, ‖(ρ i x - 1) * ψ x‖ ^ 2 ∂ν) l (𝓝 0) := by
    have hbound_int : Integrable (fun x ↦ (max C 0 + 1) ^ 2 * ‖ψ x‖ ^ 2) ν :=
      ((Lp.memLp ψ).norm.integrable_sq).const_mul _
    have hF_meas : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ ‖(ρ i x - 1) * ψ x‖ ^ 2) ν :=
      Eventually.of_forall fun i ↦
        ((((M.memLp_top_hardySobolevMeasure α s μ (hρ i)).aestronglyMeasurable.sub
          aestronglyMeasurable_const).mul (Lp.aestronglyMeasurable ψ)).norm).pow 2
    have hF_bound : ∀ᶠ i in l, ∀ᵐ x ∂ν,
        ‖‖(ρ i x - 1) * ψ x‖ ^ 2‖ ≤ (max C 0 + 1) ^ 2 * ‖ψ x‖ ^ 2 := by
      refine Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have h1 : ‖ρ i x - 1‖ ≤ max C 0 + 1 :=
        (norm_sub_le (ρ i x) 1).trans (by
          have := hC i x; rw [norm_one]; linarith [le_max_left C 0])
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC1])) (sq_nonneg _)
    have hF_pt : ∀ᵐ x ∂ν, Tendsto (fun i ↦ ‖(ρ i x - 1) * ψ x‖ ^ 2) l (𝓝 0) := by
      refine Eventually.of_forall fun x ↦ ?_
      have hsub : Tendsto (fun i ↦ ρ i x - 1) l (𝓝 0) := by
        simpa [sub_self] using (htend x).sub (tendsto_const_nhds (x := (1 : ℂ)))
      simpa using ((hsub.mul tendsto_const_nhds).norm).pow 2
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ (max C 0 + 1) ^ 2 * ‖ψ x‖ ^ 2)
        hF_meas hF_bound hbound_int hF_pt
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hInt.eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with i hi
  rw [dist_eq_norm]
  have hsq : ‖M.truncationOp α s μ (ρ i) (hρ i) ψ - ψ‖ ^ 2 =
      ∫ x, ‖(ρ i x - 1) * ψ x‖ ^ 2 ∂ν := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (M.truncationOp α s μ (ρ i) (hρ i) ψ) ψ,
      M.coeFn_truncationOp_weighted α s μ (hρ i) ψ] with x hsub hmul
    rw [hsub, Pi.sub_apply, hmul, sub_mul, one_mul]
  have hlt : ‖M.truncationOp α s μ (ρ i) (hρ i) ψ - ψ‖ ^ 2 < ε ^ 2 := hsq.trans_lt hi
  nlinarith [norm_nonneg (M.truncationOp α s μ (ρ i) (hρ i) ψ - ψ)]

/-- Strong operator convergence `M_{ρ_i} ψ → ψ` for any family of `(Λ_i, ε_i)`-cutoffs whose inner
plateaus exhaust `(0, ∞)` (`Λ_i⁻¹ + ε_i → 0` and `Λ_i - ε_i → ∞`), valid along any filter `l`. -/
theorem tendsto_truncationOp_id_of_isCutoff (α s : ℝ) (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {Λ ε : ι → ℝ} {ρ : ι → G → ℂ}
    (hΛ : ∀ i, 0 < Λ i) (hρ : ∀ i, M.IsCutoff (Λ i) (ε i) (ρ i))
    (hlo : Tendsto (fun i ↦ (Λ i)⁻¹ + ε i) l (𝓝 0))
    (hhi : Tendsto (fun i ↦ Λ i - ε i) l atTop)
    (ψ : M.HardySobolevSpace α s μ) :
    Tendsto (fun i ↦ M.truncationOp α s μ (ρ i) ((hρ i).memLp μ (hΛ i) ⊤) ψ) l (𝓝 ψ) := by
  set ν := M.hardySobolevMeasure α s μ
  -- First show the tail integrals over `G \ G_{[1/(n+1), n+1]}` tend to `0` as `n → ∞`.
  have htail : Tendsto (fun n : ℕ ↦
      ∫ x, (M.symmShell ((n : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖ψ y‖ ^ 2) x ∂ν) atTop (𝓝 0) := by
    have hbound : Integrable (fun x ↦ ‖ψ x‖ ^ 2) ν := (Lp.memLp ψ).norm.integrable_sq
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        ((M.symmShell ((n : ℝ) + 1))ᶜ.indicator fun y ↦ ‖ψ y‖ ^ 2) ν := fun n ↦
      hbound.aestronglyMeasurable.indicator (M.measurableSet_symmShell _).compl
    have hdom : ∀ n : ℕ, ∀ᵐ x ∂ν,
        ‖(M.symmShell ((n : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖ψ y‖ ^ 2) x‖ ≤ ‖ψ x‖ ^ 2 := fun n ↦
      Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ (M.symmShell ((n : ℝ) + 1))ᶜ
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
    have hpt : ∀ᵐ x ∂ν, Tendsto (fun n : ℕ ↦
        (M.symmShell ((n : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖ψ y‖ ^ 2) x) atTop (𝓝 0) := by
      refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max (M.normReal x) (M.normReal x)⁻¹)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hmem : x ∈ M.symmShell ((n : ℝ) + 1) := by
        have hn_cast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine ⟨?_, ?_⟩
        · have hgt : (M.normReal x)⁻¹ < (n : ℝ) + 1 :=
            (le_max_right _ _).trans_lt (hN.trans_le (by linarith))
          exact (inv_le_comm₀ hpos (M.normReal_pos x)).mpr hgt.le
        · exact (le_max_left _ _).trans (hN.le.trans (by linarith))
      simp [Set.indicator_of_notMem (show x ∉ (M.symmShell ((n : ℝ) + 1))ᶜ by simpa using hmem)]
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖ ^ 2) hmeas hbound hdom hpt
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have htarget : 0 < δ ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := (htail.eventually (Iio_mem_nhds htarget)).exists
  have hN_pos : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
  have hev_lo : ∀ᶠ i in l, (Λ i)⁻¹ + ε i ≤ ((N : ℝ) + 1)⁻¹ :=
    (hlo.eventually (Iio_mem_nhds hN_pos)).mono fun _ h ↦ h.le
  have hev_hi : ∀ᶠ i in l, (N : ℝ) + 1 ≤ Λ i - ε i :=
    hhi.eventually (eventually_ge_atTop ((N : ℝ) + 1))
  filter_upwards [hev_lo, hev_hi] with i hilo hihi
  rw [dist_eq_norm]
  have hsq : ‖M.truncationOp α s μ (ρ i) ((hρ i).memLp μ (hΛ i) ⊤) ψ - ψ‖ ^ 2 ≤
      4 * ∫ x, (M.symmShell ((N : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖ψ y‖ ^ 2) x ∂ν := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    have hInt_lhs : Integrable
        (fun x ↦ ‖(M.truncationOp α s μ (ρ i) ((hρ i).memLp μ (hΛ i) ⊤) ψ - ψ) x‖ ^ 2) ν :=
      (Lp.memLp _).norm.integrable_sq
    have hInt_rhs : Integrable
        (fun x ↦ 4 * (M.symmShell ((N : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖ψ y‖ ^ 2) x) ν :=
      (((Lp.memLp ψ).norm.integrable_sq).indicator (M.measurableSet_symmShell _).compl).const_mul 4
    refine integral_mono_ae hInt_lhs hInt_rhs ?_
    filter_upwards [Lp.coeFn_sub (M.truncationOp α s μ (ρ i) ((hρ i).memLp μ (hΛ i) ⊤) ψ) ψ,
      M.coeFn_truncationOp_weighted α s μ ((hρ i).memLp μ (hΛ i) ⊤) ψ] with x hsub hmul
    rw [hsub, Pi.sub_apply, hmul, ← sub_one_mul, norm_mul, mul_pow]
    by_cases hx : x ∈ M.symmShell ((N : ℝ) + 1)
    · have hinner : x ∈ M.shell (Icc ((Λ i)⁻¹ + ε i) (Λ i - ε i)) :=
        ⟨hilo.trans hx.1, hx.2.trans hihi⟩
      rw [(hρ i).eq_one_on_inner hinner, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
    · have hxc : x ∈ (M.symmShell ((N : ℝ) + 1))ᶜ := hx
      rw [Set.indicator_of_mem hxc]
      have h2 : ‖ρ i x - 1‖ ≤ 2 :=
        (norm_sub_le (ρ i x) 1).trans (by
          rw [norm_one]; linarith [(hρ i).norm_le_one x])
      have h2sq : ‖ρ i x - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ρ i x - 1)]
      exact mul_le_mul_of_nonneg_right h2sq (sq_nonneg _)
  have hlt : ‖M.truncationOp α s μ (ρ i) ((hρ i).memLp μ (hΛ i) ⊤) ψ - ψ‖ ^ 2 < δ ^ 2 :=
    hsq.trans_lt (by linarith)
  nlinarith [norm_nonneg (M.truncationOp α s μ (ρ i) ((hρ i).memLp μ (hΛ i) ⊤) ψ - ψ)]

end TruncationOp

end Spaces

end MeasureTheory.ModulatedGroup
