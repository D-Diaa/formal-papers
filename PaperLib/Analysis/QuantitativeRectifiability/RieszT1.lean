module

public import PaperLib.Analysis.QuantitativeRectifiability.LayerPotential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Riesz Derivative Kernel and Global ADR Shell Geometry

This module establishes the kernel estimates and Ahlfors–David regular (ADR) geometric shell bounds
underlying the off-set Riesz square-function $T(1)$ theorem on any $(n, C)$-ADR subset
$E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$):

1. **Coordinate Riesz derivative kernel**: explicit closed-form formula, symmetry, evenness,
   trace-zero harmonicity, size decay, off-diagonal Lipschitz regularity, and pointwise gradient
   bound for `MeasureTheory.rieszDerivKernel` and `MeasureTheory.vectorRieszLayerPotential`.
2. **Global ADR geometry, dyadic shells, and Schur shell integrals**: unrestricted upper $n$-ADR
   ball bounds for all $r > 0$ (even beyond $\mathrm{diam}\,E$), dyadic annular $L^1$ bounds
   against $\mathcal{H}^n \llcorner_E$, dyadic shell volume bounds for
   $\mathrm{nearShell}\; E\; m = \{x \in \mathrm{nearSet}\; E :
   2^m \le \mathrm{dist}(x, E) < 2^{m+1}\}$,
   and the uniform Schur integral bound over $\mathrm{nearShell}\; E\; m$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Explicit Riesz Derivative Kernel and Global ADR Estimates -/

section RieszDerivKernel

/-- Coordinate partial derivative kernel
$\partial_k K_{n, j}(z) = D(K_{n, j})(z)(e_k)$ on $\mathbb{R}^{n+1}$. -/
noncomputable def rieszDerivKernel (n : ℕ) (j k : Fin (n + 1))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  fderiv ℝ (rieszCoordKernel n j) z (EuclideanSpace.single k 1)

/-- Definitional expansion of `MeasureTheory.rieszDerivKernel`. -/
theorem rieszDerivKernel_def (n : ℕ) (j k : Fin (n + 1))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszDerivKernel n j k z = fderiv ℝ (rieszCoordKernel n j) z (EuclideanSpace.single k 1) :=
  rfl

/-- Explicit Fréchet derivative of `rieszCoordKernel n j` away from the origin. -/
theorem hasFDerivAt_rieszCoordKernel {n : ℕ} (j : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    HasFDerivAt (rieszCoordKernel n j)
      (‖z‖ ^ (-(n : ℝ) - 1) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) +
        ((-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 3) * z j) •
          (innerSL ℝ z : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
  have hnsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2)
      (2 • (innerSL ℝ z : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hrpow_sq : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (‖x‖ ^ 2) ^ ((-(n : ℝ) - 1) / 2))
      ((((-(n : ℝ) - 1) / 2) * (‖z‖ ^ 2) ^ ((-(n : ℝ) - 1) / 2 - 1)) •
        (2 • (innerSL ℝ z : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))) z := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := (-(n : ℝ) - 1) / 2)
        (Or.inl hsq_pos.ne')).comp_hasFDerivAt z hnsq
  have hrpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ (-(n : ℝ) - 1))
      (((-(n : ℝ) - 1) * ‖z‖ ^ (-(n : ℝ) - 3)) •
        (innerSL ℝ z : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z := by
    refine hrpow_sq.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_fderiv ?_
    · dsimp only
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring
    · ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hpow : (‖z‖ ^ 2) ^ ((-(n : ℝ) - 1) / 2 - 1) = ‖z‖ ^ (-(n : ℝ) - 3) := by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
        congr 1; push_cast; ring
      rw [hpow]; ring
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
  have hmul := hrpow.mul hproj
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ rieszCoordKernel_eq_mul j x)
    |>.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply]
  ring

/-- Closed-form formula for `rieszDerivKernel n j k z` at $z \ne 0$:
$\partial_k K_{n, j}(z) = \delta_{jk} \lVert z \rVert^{-(n+1)}
- (n + 1) z_j z_k \lVert z \rVert^{-(n+3)}$. -/
theorem rieszDerivKernel_of_ne_zero {n : ℕ} (j k : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    rieszDerivKernel n j k z =
      (if j = k then ‖z‖ ^ (-(n : ℝ) - 1) else 0) -
        ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * z j * z k := by
  rw [rieszDerivKernel_def, (hasFDerivAt_rieszCoordKernel j hz).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply]
  split_ifs with hjk
  · subst hjk; ring
  · ring

/-- Symmetry of the Hessian kernel:
$\partial_k K_{n, j}(z) = \partial_j K_{n, k}(z)$ for $z \ne 0$. -/
theorem rieszDerivKernel_symm {n : ℕ} (j k : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    rieszDerivKernel n j k z = rieszDerivKernel n k j z := by
  rw [rieszDerivKernel_of_ne_zero j k hz, rieszDerivKernel_of_ne_zero k j hz]
  by_cases h : j = k
  · subst h; ring
  · have h' : k ≠ j := Ne.symm h
    simp [h, h']; ring

/-- Evenness of `rieszDerivKernel` away from the origin. -/
theorem rieszDerivKernel_neg {n : ℕ} (j k : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    rieszDerivKernel n j k (-z) = rieszDerivKernel n j k z := by
  rw [rieszDerivKernel_of_ne_zero j k (neg_ne_zero.mpr hz), rieszDerivKernel_of_ne_zero j k hz]
  simp [norm_neg]

/-- Trace-zero (harmonicity) identity $\sum_{j=0}^n \partial_j K_{n, j}(z) = 0$ for $z \ne 0$. -/
theorem sum_rieszDerivKernel_diag {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    ∑ j : Fin (n + 1), rieszDerivKernel n j j z = 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsum : ∑ j : Fin (n + 1), rieszDerivKernel n j j z =
      ∑ j : Fin (n + 1),
        (‖z‖ ^ (-(n : ℝ) - 1) - ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * z j ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rieszDerivKernel_of_ne_zero j j hz]
    simp; ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  have hpow : ‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ ^ 2 = ‖z‖ ^ (-(n : ℝ) - 1) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos]
    congr 1; push_cast; ring
  push_cast
  calc ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 1) -
        ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ ^ 2
      = ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 1) -
        ((n : ℝ) + 1) * (‖z‖ ^ (-(n : ℝ) - 3) * ‖z‖ ^ 2) := by ring
    _ = 0 := by rw [hpow, sub_self]

/-- Pointwise size bound $|\partial_k K_{n, j}(z)| \le (n + 2) \lVert z \rVert^{-(n + 1)}$ for
$z \ne 0$. -/
theorem abs_rieszDerivKernel_le {n : ℕ} (j k : Fin (n + 1))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    |rieszDerivKernel n j k z| ≤ ((n : ℝ) + 2) * ‖z‖ ^ (-((n : ℝ) + 1)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [rieszDerivKernel_of_ne_zero j k hz]
  have h1 : |if j = k then ‖z‖ ^ (-(n : ℝ) - 1) else 0| ≤ ‖z‖ ^ (-((n : ℝ) + 1)) := by
    split_ifs
    · rw [abs_of_nonneg (Real.rpow_nonneg hz_pos.le _),
        show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring]
    · rw [abs_zero]; exact Real.rpow_nonneg hz_pos.le _
  have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hzk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  have h2 : |((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * z j * z k| ≤
      ((n : ℝ) + 1) * ‖z‖ ^ (-((n : ℝ) + 1)) := by
    have hpow : ‖z‖ ^ (-(n : ℝ) - 3) * (‖z‖ * ‖z‖) = ‖z‖ ^ (-((n : ℝ) + 1)) := by
      rw [← sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hz_pos]
      congr 1; push_cast; ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
      abs_of_nonneg (Real.rpow_nonneg hz_pos.le _), mul_assoc]
    calc ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * (|z j| * |z k|)
        ≤ ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * (‖z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hzj hzk (abs_nonneg _) hz_pos.le) (by positivity)
      _ = ((n : ℝ) + 1) * (‖z‖ ^ (-(n : ℝ) - 3) * (‖z‖ * ‖z‖)) := by ring
      _ = ((n : ℝ) + 1) * ‖z‖ ^ (-((n : ℝ) + 1)) := by rw [hpow]
  calc |(if j = k then ‖z‖ ^ (-(n : ℝ) - 1) else 0) -
          ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * z j * z k|
      ≤ |if j = k then ‖z‖ ^ (-(n : ℝ) - 1) else 0| +
          |((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) * z j * z k| := abs_sub _ _
    _ ≤ ‖z‖ ^ (-((n : ℝ) + 1)) + ((n : ℝ) + 1) * ‖z‖ ^ (-((n : ℝ) + 1)) :=
        add_le_add h1 h2
    _ = ((n : ℝ) + 2) * ‖z‖ ^ (-((n : ℝ) + 1)) := by ring

/-- Off-origin continuity of `rieszDerivKernel n j k`. -/
theorem continuousOn_rieszDerivKernel (n : ℕ) (j k : Fin (n + 1)) :
    ContinuousOn (rieszDerivKernel n j k) ({0}ᶜ) := by
  have h := (isC2OddHomogeneousKernel_rieszCoordKernel n j).continuousOn_fderiv
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp_continuousOn h

/-- Uniform off-diagonal Lipschitz bound for `rieszDerivKernel n j k`. -/
theorem exists_abs_rieszDerivKernel_sub_le (n : ℕ) :
    ∃ L_K : ℝ, 0 < L_K ∧ ∀ (j k : Fin (n + 1))
      {x y : EuclideanSpace ℝ (Fin (n + 1))},
      x ≠ 0 → ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x‖ →
      |rieszDerivKernel n j k x - rieszDerivKernel n j k y| ≤
        L_K * ‖x - y‖ * ‖x‖ ^ (-((n : ℝ) + 2)) := by
  choose L hL_pos hL using fun j : Fin (n + 1) ↦
    (isC2OddHomogeneousKernel_rieszCoordKernel n j).exists_norm_fderiv_sub_le
  set L_K : ℝ := (∑ j : Fin (n + 1), L j) + 1
  have hLK_pos : 0 < L_K :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ (hL_pos j).le) zero_lt_one
  refine ⟨L_K, hLK_pos, fun j k x y hx hxy ↦ ?_⟩
  have h1 : |rieszDerivKernel n j k x - rieszDerivKernel n j k y| ≤
      ‖fderiv ℝ (rieszCoordKernel n j) x - fderiv ℝ (rieszCoordKernel n j) y‖ := by
    rw [rieszDerivKernel_def, rieszDerivKernel_def, ← _root_.sub_apply, ← Real.norm_eq_abs]
    have hle :=
      (fderiv ℝ (rieszCoordKernel n j) x - fderiv ℝ (rieszCoordKernel n j) y).le_opNorm
        (EuclideanSpace.single k (1 : ℝ))
    simpa [EuclideanSpace.single, PiLp.norm_single] using hle
  have h2 := hL j (x := x) (y := 0) (y' := x - y) hx (by simpa [norm_sub_rev] using hxy)
  simp only [sub_zero, zero_sub, norm_neg, sub_sub_cancel] at h2
  have hLj_le : L j ≤ L_K :=
    (Finset.single_le_sum (fun i _ ↦ (hL_pos i).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hexp : -(n : ℝ) - 2 = -((n : ℝ) + 2) := by ring
  rw [hexp] at h2
  have hpow_nn : 0 ≤ ‖x‖ ^ (-((n : ℝ) + 2)) := Real.rpow_nonneg (norm_nonneg x) _
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hLj_le (norm_nonneg _)) hpow_nn))

/-- Hilbert–Schmidt upper bound for the Fréchet derivative of `vectorRieszLayerPotential`
on $E^c$. -/
theorem norm_fderiv_vectorRieszLayerPotential_sq_le {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f 2 (μH[n].restrict E))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2 ≤
      ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]) ^ 2 := by
  set S : ℝ := ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
    (∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoord (j : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))) :
      fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x v =
        ∑ k : Fin (n + 1), v k * ∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n] := by
    have hv : v = ∑ k : Fin (n + 1), v k • EuclideanSpace.single k (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      hE.fderiv_scalarLayerPotential (isC2OddHomogeneousKernel_rieszCoordKernel n j) hf hx]
    congr 1
    have hint : IntegrableOn (fun y ↦ f y • fderiv ℝ (rieszCoordKernel n j) (x - y)) E μH[n] := by
      obtain ⟨M_K, hMK_nn, hMK⟩ :=
        (isC2OddHomogeneousKernel_rieszCoordKernel n j).exists_norm_fderiv_le
      have hcont : ContinuousOn (fun y ↦ fderiv ℝ (rieszCoordKernel n j) (x - y)) E :=
        (isC2OddHomogeneousKernel_rieszCoordKernel n j).continuousOn_fderiv.comp
          (continuous_const.sub continuous_id).continuousOn fun y hy ↦
            sub_ne_zero.mpr fun hxy ↦ hx (hxy ▸ hy)
      have hdom : Integrable (fun y ↦ (M_K * ‖x - y‖ ^ (-((n : ℝ) + 1))) * ‖f y‖)
          (μH[n].restrict E) :=
        ((hE.memLp_norm_sub_rpow_neg hx (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
          (Or.inr (Or.inr (by linarith)))).const_mul M_K).integrable_mul hf.norm
      refine hdom.mono'
        (hf.aestronglyMeasurable.smul (hcont.aestronglyMeasurable hE.isClosed.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by simpa [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring] using hMK hxy) (norm_nonneg _)
    change ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))
        (∫ y in E, f y • fderiv ℝ (rieszCoordKernel n j) (x - y) ∂μH[n]) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    refine setIntegral_congr_fun hE.isClosed.measurableSet fun y _ ↦ ?_
    simp [rieszDerivKernel_def, mul_comm]
  have hop : ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)),
      mul_pow, Real.sq_sqrt hS_nn, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hE.fderiv_vectorRieszLayerPotential_apply hf hx v]
    have hcomp : (∑ i : Fin (n + 1),
        fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n i) E f) x v •
          EuclideanSpace.single i (1 : ℝ)) j =
        fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x v := by
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hcomp, hcoord j v, EuclideanSpace.real_norm_sq_eq, mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ v k)
      (fun k ↦ ∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n])
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hS_nn)

end RieszDerivKernel

/-! ### Section 2: Global ADR Upper Bounds, Annular Sums, and Dyadic Shell Volumes -/

section ADRGeometry

/-- Every closed nonempty subset $E$ of $\mathbb{R}^{m}$ attains `Metric.infDist x E`. -/
theorem exists_dist_eq_infDist {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hEc : IsClosed E) (hEne : E.Nonempty) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ y ∈ E, dist x y = Metric.infDist x E := by
  obtain ⟨y, hy, h⟩ := hEc.exists_infDist_eq_dist hEne x
  exact ⟨y, hy, h.symm⟩

/-- Packing bound: the number of pairwise $r$-separated points in a ball of radius $R$
in $\mathbb{R}^{m + 1}$ is bounded by $((2 R + r) / r)^{m + 1}$. -/
private lemma card_separated_in_ball_le {m : ℕ} {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) {S : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (hS_sub : ∀ y ∈ S, y ∈ Metric.ball x₀ R)
    (hS_sep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r ≤ dist y z) :
    (S.card : ℝ) ≤ ((2 * R + r) / r) ^ (m + 1) := by
  have hdisj : (S : Set (EuclideanSpace ℝ (Fin (m + 1)))).PairwiseDisjoint
      (fun y ↦ Metric.ball y (r / 2)) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr fun w hwy hwz ↦ ?_
    have hlt : dist y z < r := by
      calc dist y z ≤ dist y w + dist w z := dist_triangle y w z
        _ = dist w y + dist w z := by rw [dist_comm]
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hwy) (Metric.mem_ball.mp hwz)
        _ = r := add_halves r
    exact not_lt_of_ge (hS_sep y hy z hz hyz) hlt
  have hunion_sub : (⋃ y ∈ S, Metric.ball y (r / 2)) ⊆ Metric.ball x₀ (R + r / 2) := by
    intro w hw
    simp only [mem_iUnion, mem_ball] at hw
    obtain ⟨y, hyS, hwy⟩ := hw
    have hyx : dist y x₀ < R := Metric.mem_ball.mp (hS_sub y hyS)
    exact Metric.mem_ball.mpr ((dist_triangle w y x₀).trans_lt (by linarith))
  have hvol_le : ∑ y ∈ S, volume (Metric.ball y (r / 2)) ≤ volume (Metric.ball x₀ (R + r / 2)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hunion_sub
  have hconst_pos : 0 < √Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (m + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have hball_eq (y : EuclideanSpace ℝ (Fin (m + 1))) (ρ : ℝ) (hρ : 0 < ρ) :
      volume (Metric.ball y ρ) =
        ENNReal.ofReal (ρ ^ (m + 1) *
          (√Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin,
      ← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (pow_nonneg hρ.le (m + 1))]
  simp_rw [hball_eq _ (r / 2) (half_pos hr)] at hvol_le
  rw [hball_eq x₀ (R + r / 2) (by positivity), Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have hcancel : (S.card : ℝ) * (r / 2) ^ (m + 1) ≤ (R + r / 2) ^ (m + 1) := by
    have hmul : ((S.card : ℝ) * (r / 2) ^ (m + 1)) *
          (√Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) ≤
        (R + r / 2) ^ (m + 1) *
          (√Real.pi ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1)) := by
      linarith
    exact le_of_mul_le_mul_right hmul hconst_pos
  have hr2_pos : 0 < (r / 2) ^ (m + 1) := pow_pos (half_pos hr) (m + 1)
  calc (S.card : ℝ) ≤ (R + r / 2) ^ (m + 1) / (r / 2) ^ (m + 1) := (le_div_iff₀ hr2_pos).mpr hcancel
    _ = ((R + r / 2) / (r / 2)) ^ (m + 1) := (div_pow _ _ (m + 1)).symm
    _ = ((2 * R + r) / r) ^ (m + 1) := by congr 1; field_simp

/-- Every bounded subset $A \subseteq \mathbb{R}^{m + 1}$ contained in $B(x_0, R)$ can be covered
by at most $5^{m + 1}$ balls of radius $R / 2$ centered at points of $A$. -/
private lemma exists_finset_cover_ball {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R) (hA_sub : A ⊆ Metric.ball x₀ R) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin (m + 1))),
      (↑S : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ A ∧
      (S.card : ℝ) ≤ (5 : ℝ) ^ (m + 1) ∧
      A ⊆ ⋃ y ∈ S, Metric.ball y (R / 2) := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin (m + 1))) → Prop := fun S ↦
    (↑S : Set _) ⊆ A ∧ ∀ y ∈ S, ∀ z ∈ S, y ≠ z → R / 2 ≤ dist y z
  have hbdd : ∀ S, P S → S.card ≤ 5 ^ (m + 1) := fun S ⟨hSA, hSsep⟩ ↦ by
    have hle := card_separated_in_ball_le hR (half_pos hR)
      (fun y hy ↦ hA_sub (hSA hy)) hSsep
    have h5 : (2 * R + R / 2) / (R / 2) = (5 : ℝ) := by field_simp; ring
    rw [h5] at hle
    exact_mod_cast hle
  let cards : Set ℕ := {k : ℕ | ∃ S, P S ∧ S.card = k}
  have hcards_ne : cards.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hcards_bdd : BddAbove cards := ⟨5 ^ (m + 1), by rintro k ⟨S, hS, rfl⟩; exact hbdd S hS⟩
  have hmax_mem : sSup cards ∈ cards := Nat.sSup_mem hcards_ne hcards_bdd
  obtain ⟨S, hSP, hScard⟩ := hmax_mem
  refine ⟨S, hSP.1, ?_, fun a ha ↦ ?_⟩
  · exact_mod_cast hbdd S hSP
  · by_contra hnot
    simp only [mem_iUnion, mem_ball, not_exists, not_lt] at hnot
    have haS : a ∉ S := fun haS ↦ by linarith [hnot a haS, dist_self a]
    let S' : Finset (EuclideanSpace ℝ (Fin (m + 1))) := insert a S
    have hS'P : P S' := by
      refine ⟨by rw [Finset.coe_insert]; exact Set.insert_subset ha hSP.1, ?_⟩
      intro y hy z hz hyz
      rw [Finset.mem_insert] at hy hz
      rcases hy with rfl | hy <;> rcases hz with rfl | hz
      · exact absurd rfl hyz
      · exact hnot z hz
      · rw [dist_comm]; exact hnot y hy
      · exact hSP.2 y hy z hz hyz
    have hle_max : S'.card ≤ sSup cards := le_csSup hcards_bdd ⟨S', hS'P, rfl⟩
    rw [Finset.card_insert_of_notMem haS, hScard] at hle_max
    omega

/-- Global measure bound for a bounded $(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$:
if $\mathrm{ediam}\,E < \infty$, then
$\mathcal{H}^n(E) \le 5^{n+1} C (\mathrm{diam}\,E)^n$. -/
theorem IsADRegularSetWith.measure_le_of_ediam_lt_top {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (hdiam : Metric.ediam E < ⊤) :
    μH[n] E ≤ ENNReal.ofReal ((5 : ℝ) ^ (n + 1) * C * (Metric.ediam E).toReal ^ n) := by
  have hdiam_pos : 0 < Metric.ediam E := hE.ediam_pos hn
  set D : ℝ := (Metric.ediam E).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam.ne
  have hD_eq : ENNReal.ofReal D = Metric.ediam E := ENNReal.ofReal_toReal hdiam.ne
  obtain ⟨x₀, hx₀⟩ := hE.nonempty
  have hE_sub : E ⊆ Metric.ball x₀ (2 * D) := fun y hy ↦ by
    rw [Metric.mem_ball]
    have hed : edist y x₀ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hy hx₀
    have hd : dist y x₀ ≤ D := by
      rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
      exact ENNReal.toReal_mono hdiam.ne hed
    linarith
  obtain ⟨S, hSE, hScard, hEcov⟩ := exists_finset_cover_ball (by positivity : 0 < 2 * D) hE_sub
  have hhalf : (2 * D) / 2 = D := by ring
  rw [hhalf] at hEcov
  have hsub2 : E ⊆ ⋃ y ∈ S, (E ∩ Metric.ball y D) := fun y hy ↦ by
    have := hEcov hy
    simp only [mem_iUnion] at this ⊢
    obtain ⟨z, hzS, hzy⟩ := this
    exact ⟨z, hzS, hy, hzy⟩
  have hle1 : μH[n] E ≤ ∑ y ∈ S, μH[n] (E ∩ Metric.ball y D) :=
    (measure_mono hsub2).trans (measure_biUnion_finset_le S _)
  have hle2 : ∑ y ∈ S, μH[n] (E ∩ Metric.ball y D) ≤
      ∑ _y ∈ S, ENNReal.ofReal (C * D ^ n) :=
    Finset.sum_le_sum fun y hy ↦ hE.upper_bound (hSE hy) hD_pos hD_eq.le
  refine (hle1.trans hle2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hC_pos := hE.pos_constant
  refine ENNReal.ofReal_le_ofReal ?_
  calc (S.card : ℝ) * (C * D ^ n)
      ≤ (5 : ℝ) ^ (n + 1) * (C * D ^ n) :=
        mul_le_mul_of_nonneg_right hScard (by positivity)
    _ = (5 : ℝ) ^ (n + 1) * C * D ^ n := by ring

/-- Unrestricted upper $n$-ADR ball bound for ALL $r > 0$ (without assuming
$r \le \mathrm{diam}\,E$) and ALL centers $x \in \mathbb{R}^{n+1}$ (not necessarily in $E$):
$\mathcal{H}^n(E \cap B(x, r)) \le 10^{n+1} C r^n$. -/
theorem IsADRegularSetWith.upper_bound_all {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    μH[n] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * r ^ n) := by
  have hC_pos := hE.pos_constant
  by_cases hne : (E ∩ Metric.ball x r).Nonempty
  · obtain ⟨y, hyE, hyx⟩ := hne
    have hsub : E ∩ Metric.ball x r ⊆ E ∩ Metric.ball y (2 * r) := fun z ⟨hzE, hzx⟩ ↦
      ⟨hzE, Metric.mem_ball.mpr ((dist_triangle_right z y x).trans_lt
        (by linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hyx]))⟩
    refine (measure_mono hsub).trans ?_
    by_cases h2r : ENNReal.ofReal (2 * r) ≤ Metric.ediam E
    · refine (hE.upper_bound hyE (by positivity) h2r).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_pow]
      have h210 : (2 : ℝ) ^ n ≤ (10 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) ^ n ≤ (10 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
          _ ≤ (10 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      calc C * ((2 : ℝ) ^ n * r ^ n) = (2 : ℝ) ^ n * C * r ^ n := by ring
        _ ≤ (10 : ℝ) ^ (n + 1) * C * r ^ n := by gcongr
    · rw [not_le] at h2r
      have hdiam_lt : Metric.ediam E < ⊤ := h2r.trans_le le_top
      have hD_lt : (Metric.ediam E).toReal < 2 * r := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * r),
          ENNReal.ofReal_toReal hdiam_lt.ne]
        exact h2r
      refine (measure_mono inter_subset_left).trans
        ((hE.measure_le_of_ediam_lt_top hn hdiam_lt).trans (ENNReal.ofReal_le_ofReal ?_))
      have hD_pow : (Metric.ediam E).toReal ^ n ≤ (2 * r) ^ n :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hD_lt.le n
      calc (5 : ℝ) ^ (n + 1) * C * (Metric.ediam E).toReal ^ n
          ≤ (5 : ℝ) ^ (n + 1) * C * (2 * r) ^ n := by gcongr
        _ = (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * r ^ n := by rw [mul_pow]; ring
        _ ≤ (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C * r ^ n := by
            have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.le_succ n)
            gcongr
        _ = (10 : ℝ) ^ (n + 1) * C * r ^ n := by rw [← mul_pow]; norm_num
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le

/-- Unrestricted upper bound on closed balls for $(n, C)$-ADR sets:
$\mathcal{H}^n(E \cap \overline{B}(x, r)) \le 20^{n+1} C r^n$ for all $x$ and $r > 0$. -/
theorem IsADRegularSetWith.upper_bound_closedBall_all {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    μH[n] (E ∩ Metric.closedBall x r) ≤ ENNReal.ofReal ((20 : ℝ) ^ (n + 1) * C * r ^ n) := by
  have hC_pos := hE.pos_constant
  have hsub : E ∩ Metric.closedBall x r ⊆ E ∩ Metric.ball x (2 * r) :=
    inter_subset_inter_right E (Metric.closedBall_subset_ball (x := x) (by linarith : r < 2 * r))
  refine (measure_mono hsub).trans
    ((hE.upper_bound_all hn x (by positivity : 0 < 2 * r)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_pow]
  have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
  calc (10 : ℝ) ^ (n + 1) * C * ((2 : ℝ) ^ n * r ^ n)
      = (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * r ^ n := by ring
    _ ≤ (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C * r ^ n := by gcongr
    _ = (20 : ℝ) ^ (n + 1) * C * r ^ n := by rw [← mul_pow]; norm_num

/-- Annular $L^1$ decay estimate on an $(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$:
for any center $z \in \mathbb{R}^{n+1}$, scale $s > 0$, and exponent $\alpha > 0$,
$\int_E (s + \lVert z - y \rVert)^{-(n + \alpha)} \, d\mathcal{H}^n(y) \le C' s^{-\alpha}$. -/
theorem IsADRegularSetWith.lintegral_add_norm_rpow_neg_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin (n + 1))) {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    ∫⁻ y in E, ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) + α))) ∂μH[n] ≤
      ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C /
        (1 - (2 : ℝ) ^ (-α)) * s ^ (-α)) := by
  have hC_pos := hE.pos_constant
  let B0 : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.ball z s
  let A (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    E ∩ ({y | (2 : ℝ) ^ k * s ≤ ‖z - y‖} ∩ {y | ‖z - y‖ < (2 : ℝ) ^ (k + 1) * s})
  have hcov : E ⊆ B0 ∪ ⋃ k : ℕ, A k := fun y hy ↦ by
    by_cases hlt : ‖z - y‖ < s
    · exact Or.inl ⟨hy, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]⟩
    · right
      push Not at hlt
      have hm_pos := Nat.floor_pos.mpr ((one_le_div hs).mpr hlt)
      let k : ℕ := Nat.log 2 (Nat.floor (‖z - y‖ / s))
      refine mem_iUnion.mpr ⟨k, hy, ?_, ?_⟩
      · have hle := (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm_pos.ne')).trans
          (Nat.floor_le (by positivity : 0 ≤ ‖z - y‖ / s))
        have hc : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
        rwa [Set.mem_ofPred_eq, ← le_div_iff₀ hs, ← hc]
      · have hlt' : ‖z - y‖ / s < ((2 ^ (k + 1) : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le
            (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
        have hc : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
        rwa [Set.mem_ofPred_eq, ← div_lt_iff₀ hs, ← hc]
  have hB0_le : ∫⁻ y in B0, ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) + α))) ∂μH[n] ≤
      ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * s ^ (-α)) := by
    have hB0m : MeasurableSet B0 := hE.isClosed.measurableSet.inter measurableSet_ball
    refine (setLIntegral_mono' hB0m fun y _ ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hs (le_add_of_nonneg_right (norm_nonneg _))
        (by linarith))).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right (hE.upper_bound_all hn z hs) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow : s ^ (-((n : ℝ) + α)) * s ^ n = s ^ (-α) := by
      rw [← Real.rpow_natCast s n, ← Real.rpow_add hs]; congr 1; ring
    calc s ^ (-((n : ℝ) + α)) * ((10 : ℝ) ^ (n + 1) * C * s ^ n)
        = (10 : ℝ) ^ (n + 1) * C * (s ^ (-((n : ℝ) + α)) * s ^ n) := by ring
      _ = (10 : ℝ) ^ (n + 1) * C * s ^ (-α) := by rw [hpow]
  have hAk_le (k : ℕ) :
      ∫⁻ y in A k, ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) + α))) ∂μH[n] ≤
      ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * s ^ (-α)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ k := by
    have hnm : Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z - y‖ :=
      (continuous_const.sub continuous_id).norm.measurable
    have hAkm : MeasurableSet (A k) := hE.isClosed.measurableSet.inter
      ((measurableSet_le measurable_const hnm).inter (measurableSet_lt hnm measurable_const))
    have hsub : A k ⊆ E ∩ Metric.ball z ((2 : ℝ) ^ (k + 1) * s) := fun y ⟨hyE, _, hlt⟩ ↦
      ⟨hyE, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]⟩
    refine (setLIntegral_mono' hAkm fun y ⟨_, hlo, _⟩ ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (hlo.trans (le_add_of_nonneg_left hs.le)) (by linarith))).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right ((measure_mono hsub).trans
      (hE.upper_bound_all hn z (by positivity))) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hs.le, mul_pow,
      show ((2 : ℝ) ^ (k + 1)) ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n by ring,
      ← Real.rpow_natCast ((2 : ℝ) ^ k) n, ← Real.rpow_natCast s n]
    have h2k : ((2 : ℝ) ^ k) ^ (-((n : ℝ) + α)) * ((2 : ℝ) ^ k) ^ (n : ℝ) =
        ((2 : ℝ) ^ (-α)) ^ k := by
      rw [← Real.rpow_add (by positivity), show -((n : ℝ) + α) + (n : ℝ) = -α by ring,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul zero_le_two, mul_comm]
    have hsp : s ^ (-((n : ℝ) + α)) * s ^ (n : ℝ) = s ^ (-α) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    calc ((2 : ℝ) ^ k) ^ (-((n : ℝ) + α)) * s ^ (-((n : ℝ) + α)) *
          ((10 : ℝ) ^ (n + 1) * C * ((2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (n : ℝ) * s ^ (n : ℝ)))
        = (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C *
          (s ^ (-((n : ℝ) + α)) * s ^ (n : ℝ)) *
          (((2 : ℝ) ^ k) ^ (-((n : ℝ) + α)) * ((2 : ℝ) ^ k) ^ (n : ℝ)) := by ring
      _ = (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * s ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
          rw [hsp, h2k]
  have hsum_le :
      ∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) + α))) ∂μH[n] ≤
      ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * s ^ (-α)) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ := by
    refine (lintegral_iUnion_le _ _).trans ((tsum_le_tsum hAk_le).trans_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h2neg_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr h2neg_lt
  have hinv_eq : (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _),
      ENNReal.ofReal_inv_of_pos h1sub_pos]
  refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add hB0_le hsum_le).trans ?_
  rw [hinv_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
  have hinv_ge : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ :=
    (one_le_inv₀ h1sub_pos).mpr (by linarith [Real.rpow_pos_of_pos zero_lt_two (-α)])
  have h1_le_term : (1 : ℝ) ≤ (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α))⁻¹ := by nlinarith
  have hgoal : (10 : ℝ) ^ (n + 1) * C * s ^ (-α) +
      (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * s ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹ ≤
      (10 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * 2) * C / (1 - (2 : ℝ) ^ (-α)) * s ^ (-α) := by
    have hA_nn : 0 ≤ (10 : ℝ) ^ (n + 1) * C * s ^ (-α) := by positivity
    rw [div_eq_mul_inv]
    nlinarith
  simpa [pow_succ] using hgoal

/-- Singletons have zero $n$-dimensional Hausdorff measure on an $(n, C)$-ADR set when $n \ge 1$. -/
theorem IsADRegularSetWith.measure_singleton_eq_zero {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    μH[n] (E ∩ {z}) = 0 := by
  have hC_pos := hE.pos_constant
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
  rw [zero_add]
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact le_top
  set δ : ℝ := ε.toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
  set K : ℝ := (10 : ℝ) ^ (n + 1) * C
  have hK_pos : 0 < K := by positivity
  set r : ℝ := min 1 (δ / K)
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hδ_pos hK_pos)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hsub : E ∩ {z} ⊆ E ∩ Metric.ball z r := fun y ⟨hyE, hyz⟩ ↦
    ⟨hyE, by simp [Set.mem_singleton_iff.mp hyz, hr_pos]⟩
  refine (measure_mono hsub).trans ((hE.upper_bound_all hn z hr_pos).trans ?_)
  have hrn : r ^ n ≤ r := by
    calc r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le_one hn
      _ = r := pow_one r
  have hKr : K * r ^ n ≤ δ := by
    calc K * r ^ n ≤ K * r := mul_le_mul_of_nonneg_left hrn hK_pos.le
      _ ≤ K * (δ / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
      _ = δ := mul_div_cancel₀ δ hK_pos.ne'
  exact (ENNReal.ofReal_le_ofReal hKr).trans_eq (ENNReal.ofReal_toReal hε_top)

/-- Local sub-critical annular bound on an $(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$
($n \ge 1$): for any center $z$, $s \ge 0$, and $R > 0$,
$\int_{E \cap B(z, R)} (s + \lVert z - y \rVert)^{-(n - 1/2)} \, d\mathcal{H}^n(y)
\le C'(n, C) R^{1/2}$. -/
theorem IsADRegularSetWith.lintegral_ball_add_norm_rpow_sub_half_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin (n + 1))) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R) :
    ∫⁻ y in E ∩ Metric.ball z R,
        ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) - 1 / 2))) ∂μH[n] ≤
      ENNReal.ofReal ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * C /
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) * R ^ (1 / 2 : ℝ)) := by
  have hC_pos := hE.pos_constant
  have hexp_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let B (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    E ∩ ({y | R / (2 : ℝ) ^ (k + 1) < ‖z - y‖} ∩ {y | ‖z - y‖ ≤ R / (2 : ℝ) ^ k})
  have hcov : E ∩ Metric.ball z R ⊆ (E ∩ {z}) ∪ ⋃ k : ℕ, B k := fun y ⟨hyE, hyB⟩ ↦ by
    by_cases hyz : y = z
    · exact Or.inl ⟨hyE, hyz⟩
    · right
      have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz))
      have hlt : ‖z - y‖ < R := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hyB
      have hgt1 : 1 < R / ‖z - y‖ := (one_lt_div hpos).mpr hlt
      have hm_pos : 0 < Nat.floor (R / ‖z - y‖) := Nat.floor_pos.mpr hgt1.le
      let k : ℕ := Nat.log 2 (Nat.floor (R / ‖z - y‖))
      have hle' : ((2 ^ k : ℕ) : ℝ) ≤ R / ‖z - y‖ :=
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm_pos.ne')).trans
          (Nat.floor_le (by positivity))
      have hlt' : R / ‖z - y‖ < ((2 ^ (k + 1) : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le
          (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
      have hck : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      have hck1 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [hck, le_div_iff₀ hpos] at hle'
      rw [hck1, div_lt_iff₀ hpos] at hlt'
      refine mem_iUnion.mpr ⟨k, hyE, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, div_lt_iff₀ (by positivity)]; linarith
      · rw [Set.mem_ofPred_eq, le_div_iff₀ (by positivity)]; linarith
  have hBk_le (k : ℕ) :
      ∫⁻ y in B k, ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) - 1 / 2))) ∂μH[n] ≤
      ENNReal.ofReal ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * C * R ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) ^ k := by
    have hnm : Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z - y‖ :=
      (continuous_const.sub continuous_id).norm.measurable
    have hBkm : MeasurableSet (B k) := hE.isClosed.measurableSet.inter
      ((measurableSet_lt measurable_const hnm).inter (measurableSet_le hnm measurable_const))
    have hsub : B k ⊆ E ∩ Metric.closedBall z (R / (2 : ℝ) ^ k) := fun y ⟨hyE, _, hle⟩ ↦
      ⟨hyE, by rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]⟩
    refine (setLIntegral_mono' hBkm fun y ⟨_, hlo, _⟩ ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (hlo.le.trans (le_add_of_nonneg_left hs)) (by linarith))).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right ((measure_mono hsub).trans
      (hE.upper_bound_closedBall_all hn z (by positivity))) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hR.le (by positivity), div_pow, ← Real.rpow_natCast R n,
      ← Real.rpow_natCast ((2 : ℝ) ^ k) n]
    have hRpow : R ^ (-((n : ℝ) - 1 / 2)) * R ^ (n : ℝ) = R ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    have h2pow : ((2 : ℝ) ^ (k + 1)) ^ (-((n : ℝ) - 1 / 2)) =
        (2 : ℝ) ^ (-((n : ℝ) - 1 / 2)) * ((2 : ℝ) ^ k) ^ (-((n : ℝ) - 1 / 2)) := by
      rw [pow_succ', Real.mul_rpow zero_le_two (by positivity)]
    have h2k_eq : (((2 : ℝ) ^ (k + 1)) ^ (-((n : ℝ) - 1 / 2)))⁻¹ *
        (((2 : ℝ) ^ k) ^ (n : ℝ))⁻¹ =
        (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
      rw [h2pow, mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
        ← Real.rpow_neg (by positivity), neg_neg,
        ← Real.rpow_neg (by positivity), mul_assoc, ← Real.rpow_add (by positivity),
        show ((n : ℝ) - 1 / 2) + -(n : ℝ) = -(1 / 2 : ℝ) by ring,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k, ← Real.rpow_mul zero_le_two]
      congr 2; ring
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc R ^ (-((n : ℝ) - 1 / 2)) * (((2 : ℝ) ^ (k + 1)) ^ (-((n : ℝ) - 1 / 2)))⁻¹ *
          ((20 : ℝ) ^ (n + 1) * C * (R ^ (n : ℝ) * (((2 : ℝ) ^ k) ^ (n : ℝ))⁻¹))
        = (20 : ℝ) ^ (n + 1) * C * (R ^ (-((n : ℝ) - 1 / 2)) * R ^ (n : ℝ)) *
          ((((2 : ℝ) ^ (k + 1)) ^ (-((n : ℝ) - 1 / 2)))⁻¹ * (((2 : ℝ) ^ k) ^ (n : ℝ))⁻¹) := by
          ring
      _ = (20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * C * R ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by rw [hRpow, h2k_eq]; ring
  have hsum_le :
      ∫⁻ y in ⋃ k : ℕ, B k, ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) - 1 / 2))) ∂μH[n] ≤
      ENNReal.ofReal ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * C * R ^ (1 / 2 : ℝ)) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))))⁻¹ := by
    refine (lintegral_iUnion_le _ _).trans ((tsum_le_tsum hBk_le).trans_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h2neg_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := sub_pos.mpr h2neg_lt
  have hinv_eq : (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))))⁻¹ =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _),
      ENNReal.ofReal_inv_of_pos h1sub_pos]
  refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [setLIntegral_measure_zero _ _ (hE.measure_singleton_eq_zero hn z), zero_add]
  refine hsum_le.trans ?_
  rw [hinv_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- The near region of $E^c$ where $32 \, \mathrm{dist}(x, E) \le \mathrm{diam}\,E$. -/
def nearSet {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x ∈ Eᶜ | ENNReal.ofReal (32 * Metric.infDist x E) ≤ Metric.ediam E}

/-- Dyadic distance shell $\{x \in E^c : 2^m \le \mathrm{dist}(x, E) < 2^{m+1}\}$. -/
def dyadicShell {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) (m : ℤ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {x ∈ Eᶜ | (2 : ℝ) ^ m ≤ Metric.infDist x E ∧ Metric.infDist x E < (2 : ℝ) ^ (m + 1)}

/-- Near dyadic shell `nearSet E ∩ dyadicShell E m`. -/
def nearShell {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) (m : ℤ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  nearSet E ∩ dyadicShell E m

@[simp]
theorem mem_nearSet {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ nearSet E ↔ x ∈ Eᶜ ∧ ENNReal.ofReal (32 * Metric.infDist x E) ≤ Metric.ediam E :=
  Iff.rfl

@[simp]
theorem mem_dyadicShell {k : ℕ} {E : Set (EuclideanSpace ℝ (Fin k))} {m : ℤ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ dyadicShell E m ↔
      x ∈ Eᶜ ∧ (2 : ℝ) ^ m ≤ Metric.infDist x E ∧ Metric.infDist x E < (2 : ℝ) ^ (m + 1) :=
  Iff.rfl

@[simp]
theorem mem_nearShell {k : ℕ} {E : Set (EuclideanSpace ℝ (Fin k))} {m : ℤ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ nearShell E m ↔ x ∈ nearSet E ∧ x ∈ dyadicShell E m :=
  Iff.rfl

theorem measurableSet_nearSet {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))} (hEc : IsClosed E) :
    MeasurableSet (nearSet E) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (32 * Metric.infDist x E) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Metric.continuous_infDist_pt E))
  exact hEc.measurableSet.compl.inter (measurableSet_le hcont.measurable measurable_const)

theorem measurableSet_dyadicShell {k : ℕ} {E : Set (EuclideanSpace ℝ (Fin k))}
    (hEc : IsClosed E) (m : ℤ) : MeasurableSet (dyadicShell E m) :=
  hEc.measurableSet.compl.inter
    ((measurableSet_le measurable_const (Metric.continuous_infDist_pt E).measurable).inter
      (measurableSet_lt (Metric.continuous_infDist_pt E).measurable measurable_const))

theorem measurableSet_nearShell {k : ℕ} {E : Set (EuclideanSpace ℝ (Fin k))}
    (hEc : IsClosed E) (m : ℤ) : MeasurableSet (nearShell E m) :=
  (measurableSet_nearSet hEc).inter (measurableSet_dyadicShell hEc m)

theorem nearSet_eq_iUnion_nearShell {k : ℕ} {E : Set (EuclideanSpace ℝ (Fin k))}
    (hEc : IsClosed E) (hEne : E.Nonempty) :
    nearSet E = ⋃ m : ℤ, nearShell E m := by
  ext x
  simp only [mem_iUnion, nearShell, mem_inter_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hpos : 0 < Metric.infDist x E := (hEc.notMem_iff_infDist_pos hEne).mp hx.1
  let m : ℤ := Int.floor (Real.logb 2 (Metric.infDist x E))
  refine ⟨m, hx, hx.1, ?_, ?_⟩
  · have hle : (m : ℝ) ≤ Real.logb 2 (Metric.infDist x E) := Int.floor_le _
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_intCast 2 m).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (Metric.infDist x E)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = Metric.infDist x E := Real.rpow_logb zero_lt_two (by norm_num) hpos
  · have hlt : Real.logb 2 (Metric.infDist x E) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    calc Metric.infDist x E = (2 : ℝ) ^ (Real.logb 2 (Metric.infDist x E)) :=
          (Real.rpow_logb zero_lt_two (by norm_num) hpos).symm
      _ < (2 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
      _ = (2 : ℝ) ^ (m + 1) := by rw [← Real.rpow_intCast 2 (m + 1)]; push_cast; rfl

theorem pairwise_disjoint_nearShell {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k))) :
    Pairwise (Function.onFun Disjoint (nearShell E)) := by
  intro m₁ m₂ hne
  refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
  have hlt_or : m₁ < m₂ ∨ m₂ < m₁ := lt_or_gt_of_ne hne
  rcases hlt_or with hlt | hlt
  · have hle : m₁ + 1 ≤ m₂ := by omega
    have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := zpow_le_zpow_right₀ one_le_two hle
    linarith [h1.2.2.2, h2.2.2.1]
  · have hle : m₂ + 1 ≤ m₁ := by omega
    have hpow : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ := zpow_le_zpow_right₀ one_le_two hle
    linarith [h2.2.2.2, h1.2.2.1]

/-- Volume bound for a near dyadic shell intersected with a ball $B(z, r)$:
$\mathrm{vol}(\mathrm{nearShell}\; E\; m \cap B(z, r)) \le C_{\mathrm{vol}}(n, C) \cdot 2^m
\cdot (r + 2^m)^n$. -/
theorem IsADRegularSetWith.volume_nearShell_inter_ball_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (m : ℤ) (z : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    volume (nearShell E m ∩ Metric.ball z r) ≤
      ENNReal.ofReal
        ((180 : ℝ) ^ (n + 1) * C ^ 2 *
          (√Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)) *
          (2 : ℝ) ^ m * (r + (2 : ℝ) ^ m) ^ n) := by
  classical
  have hC_pos := hE.pos_constant
  set s : ℝ := (2 : ℝ) ^ m
  have hs_pos : 0 < s := zpow_pos zero_lt_two m
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * s := by rw [zpow_add_one₀ two_ne_zero]; ring
  by_cases hne : (nearShell E m ∩ Metric.ball z r).Nonempty
  · obtain ⟨x₀, hx₀_ns, _⟩ := hne
    have hdiam_ge : ENNReal.ofReal (s / 2) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith [hx₀_ns.2.2.1])).trans hx₀_ns.1.2
    let A : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {y ∈ E | ∃ x ∈ nearShell E m ∩ Metric.ball z r, dist x y = Metric.infDist x E}
    have hA_sub : A ⊆ Metric.ball z (r + 2 * s) := fun y ⟨_, x, ⟨hx_ns, hxB⟩, hxy⟩ ↦ by
      rw [Metric.mem_ball]
      have hdx : dist x z < r := Metric.mem_ball.mp hxB
      have hdy : dist x y < 2 * s := hxy.trans_lt (by simpa [h2m1] using hx_ns.2.2.2)
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ = dist x y + dist x z := by rw [dist_comm]
        _ < 2 * s + r := add_lt_add hdy hdx
        _ = r + 2 * s := by ring
    let P : Finset (EuclideanSpace ℝ (Fin (n + 1))) → Prop := fun S ↦
      (↑S : Set _) ⊆ A ∧ ∀ y ∈ S, ∀ w ∈ S, y ≠ w → s ≤ dist y w
    have hbdd_card : ∀ S, P S → S.card ≤ Nat.ceil (((2 * (r + 2 * s) + s) / s) ^ (n + 1)) :=
      fun S ⟨hSA, hSsep⟩ ↦ by
        have hle := card_separated_in_ball_le (by positivity : 0 < r + 2 * s) hs_pos
          (fun y hy ↦ hA_sub (hSA hy)) hSsep
        exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))
    let cards : Set ℕ := {k : ℕ | ∃ S, P S ∧ S.card = k}
    have hcards_ne : cards.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hcards_bdd : BddAbove cards :=
      ⟨Nat.ceil (((2 * (r + 2 * s) + s) / s) ^ (n + 1)),
        by rintro k ⟨S, hS, rfl⟩; exact hbdd_card S hS⟩
    obtain ⟨S, ⟨hSA, hSsep⟩, hScard⟩ := Nat.sSup_mem hcards_ne hcards_bdd
    have hAcov : A ⊆ ⋃ w ∈ S, Metric.ball w s := fun a ha ↦ by
      by_contra hnot
      simp only [mem_iUnion, mem_ball, not_exists, not_lt] at hnot
      have haS : a ∉ S := fun haS ↦ by linarith [hnot a haS, dist_self a]
      let S' := insert a S
      have hS'P : P S' := by
        refine ⟨by rw [Finset.coe_insert]; exact Set.insert_subset ha hSA, ?_⟩
        intro y hy w hw hyw
        rw [Finset.mem_insert] at hy hw
        rcases hy with rfl | hy <;> rcases hw with rfl | hw
        · exact absurd rfl hyw
        · exact hnot w hw
        · rw [dist_comm]; exact hnot y hy
        · exact hSsep y hy w hw hyw
      have hle_max : S'.card ≤ sSup cards := le_csSup hcards_bdd ⟨S', hS'P, rfl⟩
      rw [Finset.card_insert_of_notMem haS, hScard] at hle_max
      omega
    have hcov_shell : nearShell E m ∩ Metric.ball z r ⊆ ⋃ w ∈ S, Metric.ball w (3 * s) := by
      intro x hx
      obtain ⟨y, hyE, hxy⟩ := exists_dist_eq_infDist hE.isClosed hE.nonempty x
      have hyA : y ∈ A := ⟨hyE, x, hx, hxy⟩
      obtain ⟨w, hwS, hyw⟩ := by simpa only [mem_iUnion] using hAcov hyA
      refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hwS, Metric.mem_ball.mpr ?_⟩⟩
      have hxy_lt : dist x y < 2 * s := hxy.trans_lt (by simpa [h2m1] using hx.1.2.2.2)
      calc dist x w ≤ dist x y + dist y w := dist_triangle x y w
        _ < 2 * s + s := add_lt_add hxy_lt (Metric.mem_ball.mp hyw)
        _ = 3 * s := by ring
    have hdisj : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        (fun w ↦ E ∩ Metric.ball w (s / 2)) := by
      intro y hy w hw hyw
      refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      have hlt : dist y w < s := by
        calc dist y w ≤ dist y p + dist p w := dist_triangle y p w
          _ = dist p y + dist p w := by rw [dist_comm]
          _ < s / 2 + s / 2 := add_lt_add (Metric.mem_ball.mp hp1.2) (Metric.mem_ball.mp hp2.2)
          _ = s := add_halves s
      exact not_lt_of_ge (hSsep y hy w hw hyw) hlt
    have hunion_E : (⋃ w ∈ S, E ∩ Metric.ball w (s / 2)) ⊆ E ∩ Metric.ball z (r + 3 * s) := by
      intro p hp
      simp only [mem_iUnion] at hp
      obtain ⟨w, hwS, hpE, hpw⟩ := hp
      refine ⟨hpE, Metric.mem_ball.mpr ?_⟩
      have hwz : dist w z < r + 2 * s := Metric.mem_ball.mp (hA_sub (hSA hwS))
      calc dist p z ≤ dist p w + dist w z := dist_triangle p w z
        _ < s / 2 + (r + 2 * s) := add_lt_add (Metric.mem_ball.mp hpw) hwz
        _ ≤ r + 3 * s := by linarith
    have hcard_bound : (S.card : ℝ) * (C⁻¹ * (s / 2) ^ n) ≤
        (10 : ℝ) ^ (n + 1) * C * (r + 3 * s) ^ n := by
      have hmeas_le : ∑ w ∈ S, μH[n] (E ∩ Metric.ball w (s / 2)) ≤
          μH[n] (E ∩ Metric.ball z (r + 3 * s)) := by
        rw [← measure_biUnion_finset hdisj (fun _ _ ↦ hE.isClosed.measurableSet.inter
          measurableSet_ball)]
        exact measure_mono hunion_E
      have hlo : ∑ _w ∈ S, ENNReal.ofReal (C⁻¹ * (s / 2) ^ n) ≤
          ∑ w ∈ S, μH[n] (E ∩ Metric.ball w (s / 2)) :=
        Finset.sum_le_sum fun w hw ↦ hE.lower_bound (hSA hw).1 (half_pos hs_pos) hdiam_ge
      have htot := hlo.trans (hmeas_le.trans (hE.upper_bound_all hn z (by positivity)))
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at htot
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
    have hcard_le : (S.card : ℝ) ≤ (20 : ℝ) ^ (n + 1) * C ^ 2 * ((r + 3 * s) / s) ^ n := by
      have hpos_f : 0 < C⁻¹ * (s / 2) ^ n := by positivity
      calc (S.card : ℝ) ≤ (10 : ℝ) ^ (n + 1) * C * (r + 3 * s) ^ n / (C⁻¹ * (s / 2) ^ n) :=
            (le_div_iff₀ hpos_f).mpr hcard_bound
        _ = (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C ^ 2 * ((r + 3 * s) / s) ^ n := by
            rw [div_pow, div_pow]; field_simp
        _ ≤ (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C ^ 2 * ((r + 3 * s) / s) ^ n := by
            have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.le_succ n)
            gcongr
        _ = (20 : ℝ) ^ (n + 1) * C ^ 2 * ((r + 3 * s) / s) ^ n := by
            rw [← mul_pow]; norm_num
    have hvol_le : volume (nearShell E m ∩ Metric.ball z r) ≤
        ∑ w ∈ S, volume (Metric.ball w (3 * s)) :=
      (measure_mono hcov_shell).trans (measure_biUnion_finset_le S _)
    have hball_vol (w : EuclideanSpace ℝ (Fin (n + 1))) :
        volume (Metric.ball w (3 * s)) = ENNReal.ofReal ((3 * s) ^ (n + 1) *
          (√Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1))) := by
      rw [EuclideanSpace.volume_ball, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hball_vol] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
    refine hvol_le.trans (ENNReal.ofReal_le_ofReal ?_)
    set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
    have hω_pos : 0 < ω :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
        (Real.Gamma_pos_of_pos (by positivity))
    have h3r : r + 3 * s ≤ 3 * (r + s) := by linarith
    have h3pow : ((r + 3 * s) / s) ^ n * (3 * s) ^ (n + 1) ≤
        (3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1) * s * (r + s) ^ n := by
      have h1 : (r + 3 * s) ^ n ≤ (3 * (r + s)) ^ n :=
        pow_le_pow_left₀ (by positivity) h3r n
      rw [div_pow, mul_pow]
      have hsn : s ^ (n + 1) = s * s ^ n := by rw [pow_succ']
      rw [hsn]
      have hcancel : (r + 3 * s) ^ n / s ^ n * ((3 : ℝ) ^ (n + 1) * (s * s ^ n)) =
          (3 : ℝ) ^ (n + 1) * s * (r + 3 * s) ^ n := by field_simp
      rw [hcancel]
      have h3n : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      calc (3 : ℝ) ^ (n + 1) * s * (r + 3 * s) ^ n
          ≤ (3 : ℝ) ^ (n + 1) * s * ((3 : ℝ) ^ n * (r + s) ^ n) := by
            gcongr; simpa [mul_pow] using h1
        _ ≤ (3 : ℝ) ^ (n + 1) * s * ((3 : ℝ) ^ (n + 1) * (r + s) ^ n) := by gcongr
        _ = (3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1) * s * (r + s) ^ n := by ring
    have h180 : (20 : ℝ) ^ (n + 1) * ((3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1)) =
        (180 : ℝ) ^ (n + 1) := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc (S.card : ℝ) * ((3 * s) ^ (n + 1) * ω)
        ≤ ((20 : ℝ) ^ (n + 1) * C ^ 2 * ((r + 3 * s) / s) ^ n) * ((3 * s) ^ (n + 1) * ω) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (20 : ℝ) ^ (n + 1) * C ^ 2 * ω * (((r + 3 * s) / s) ^ n * (3 * s) ^ (n + 1)) := by ring
      _ ≤ (20 : ℝ) ^ (n + 1) * C ^ 2 * ω *
          ((3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1) * s * (r + s) ^ n) :=
          mul_le_mul_of_nonneg_left h3pow (by positivity)
      _ = ((20 : ℝ) ^ (n + 1) * ((3 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (n + 1))) *
          C ^ 2 * ω * s * (r + s) ^ n := by ring
      _ = (180 : ℝ) ^ (n + 1) * C ^ 2 * ω * s * (r + s) ^ n := by rw [h180]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le

/-- Schur integral bound over a near dyadic shell: for any $m \in \mathbb{Z}$,
$z \in \mathbb{R}^{n+1}$, and $t > 0$ with $2^m \le t$,
$\int_{\mathrm{nearShell}\; E\; m} t (t + \lVert z - x' \rVert)^{-(n+1)}
\mathrm{dist}(x', E)^{-1} \, dx' \le C_{\mathrm{Schur}}(n, C)$. -/
theorem IsADRegularSetWith.lintegral_nearShell_schur_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (m : ℤ) (z : EuclideanSpace ℝ (Fin (n + 1))) {t : ℝ}
    (ht : 0 < t) (hmt : (2 : ℝ) ^ m ≤ t) :
    ∫⁻ x in nearShell E m,
        ENNReal.ofReal (t * (t + ‖z - x‖) ^ (-((n : ℝ) + 1)) * (Metric.infDist x E)⁻¹) ∂volume ≤
      ENNReal.ofReal
        ((180 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) * C ^ 2 *
          (√Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1))) := by
  have hC_pos := hE.pos_constant
  set s : ℝ := (2 : ℝ) ^ m
  have hs_pos : 0 < s := zpow_pos zero_lt_two m
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  set K_vol : ℝ := (180 : ℝ) ^ (n + 1) * C ^ 2 * ω
  have hKvol_pos : 0 < K_vol := by positivity
  let B0 : Set (EuclideanSpace ℝ (Fin (n + 1))) := nearShell E m ∩ Metric.ball z t
  let A (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    nearShell E m ∩ ({x | (2 : ℝ) ^ k * t ≤ ‖z - x‖} ∩ {x | ‖z - x‖ < (2 : ℝ) ^ (k + 1) * t})
  have hcov : nearShell E m ⊆ B0 ∪ ⋃ k : ℕ, A k := fun x hx ↦ by
    by_cases hlt : ‖z - x‖ < t
    · exact Or.inl ⟨hx, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]⟩
    · right
      push Not at hlt
      have hm_pos := Nat.floor_pos.mpr ((one_le_div ht).mpr hlt)
      let k : ℕ := Nat.log 2 (Nat.floor (‖z - x‖ / t))
      refine mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
      · have hle := (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm_pos.ne')).trans
          (Nat.floor_le (by positivity : 0 ≤ ‖z - x‖ / t))
        have hc : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
        rwa [Set.mem_ofPred_eq, ← le_div_iff₀ ht, ← hc]
      · have hlt' : ‖z - x‖ / t < ((2 ^ (k + 1) : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le
            (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
        have hc : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
        rwa [Set.mem_ofPred_eq, ← div_lt_iff₀ ht, ← hc]
  have hB0_le : ∫⁻ x in B0,
        ENNReal.ofReal (t * (t + ‖z - x‖) ^ (-((n : ℝ) + 1)) * (Metric.infDist x E)⁻¹) ∂volume ≤
      ENNReal.ofReal (K_vol * (2 : ℝ) ^ n) := by
    have hB0m : MeasurableSet B0 :=
      (measurableSet_nearShell hE.isClosed m).inter measurableSet_ball
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (t * t ^ (-((n : ℝ) + 1)) * s⁻¹))
      hB0m fun x ⟨hxns, _⟩ ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have h1 : (t + ‖z - x‖) ^ (-((n : ℝ) + 1)) ≤ t ^ (-((n : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)
      have h2 : (Metric.infDist x E)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hxns.2.2.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) h2
        (inv_nonneg.mpr Metric.infDist_nonneg) (by positivity)
    rw [setLIntegral_const]
    refine (mul_le_mul_right (hE.volume_nearShell_inter_ball_le hn m z ht) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hts : t + s ≤ 2 * t := by linarith
    have htpow : t * t ^ (-((n : ℝ) + 1)) * t ^ n = 1 := by
      rw [← Real.rpow_natCast t n, mul_assoc, ← Real.rpow_add ht,
        show -((n : ℝ) + 1) + (n : ℝ) = -1 by ring, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
    have hpow_le : (t + s) ^ n ≤ (2 : ℝ) ^ n * t ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hts n
    calc t * t ^ (-((n : ℝ) + 1)) * s⁻¹ * (K_vol * s * (t + s) ^ n)
        = K_vol * (t * t ^ (-((n : ℝ) + 1))) * (s⁻¹ * s) * (t + s) ^ n := by ring
      _ = K_vol * (t * t ^ (-((n : ℝ) + 1))) * (t + s) ^ n := by
          rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
      _ ≤ K_vol * (t * t ^ (-((n : ℝ) + 1))) * ((2 : ℝ) ^ n * t ^ n) := by gcongr
      _ = K_vol * (2 : ℝ) ^ n * (t * t ^ (-((n : ℝ) + 1)) * t ^ n) := by ring
      _ = K_vol * (2 : ℝ) ^ n := by rw [htpow, mul_one]
  have hAk_le (k : ℕ) : ∫⁻ x in A k,
        ENNReal.ofReal (t * (t + ‖z - x‖) ^ (-((n : ℝ) + 1)) * (Metric.infDist x E)⁻¹) ∂volume ≤
      ENNReal.ofReal (K_vol * (3 : ℝ) ^ n) * (ENNReal.ofReal (2⁻¹ : ℝ)) ^ k := by
    have hnm : Measurable fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z - x‖ :=
      (continuous_const.sub continuous_id).norm.measurable
    have hAkm : MeasurableSet (A k) := (measurableSet_nearShell hE.isClosed m).inter
      ((measurableSet_le measurable_const hnm).inter (measurableSet_lt hnm measurable_const))
    have hsub : A k ⊆ nearShell E m ∩ Metric.ball z ((2 : ℝ) ^ (k + 1) * t) :=
      fun x ⟨hxns, _, hlt⟩ ↦ ⟨hxns, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]⟩
    refine (setLIntegral_mono'
      (g := fun _ ↦ ENNReal.ofReal (t * ((2 : ℝ) ^ k * t) ^ (-((n : ℝ) + 1)) * s⁻¹))
      hAkm fun x ⟨hxns, hlo, _⟩ ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have h1 : (t + ‖z - x‖) ^ (-((n : ℝ) + 1)) ≤ ((2 : ℝ) ^ k * t) ^ (-((n : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hlo.trans (le_add_of_nonneg_left ht.le))
          (by linarith)
      have h2 : (Metric.infDist x E)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hxns.2.2.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) h2
        (inv_nonneg.mpr Metric.infDist_nonneg) (by positivity)
    rw [setLIntegral_const]
    refine (mul_le_mul_right ((measure_mono hsub).trans
      (hE.volume_nearShell_inter_ball_le hn m z (by positivity))) _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have hrad : (2 : ℝ) ^ (k + 1) * t + s ≤ 3 * ((2 : ℝ) ^ k * t) := by
      have : s ≤ (2 : ℝ) ^ k * t := by nlinarith
      rw [pow_succ]; linarith
    have hrad_pow : ((2 : ℝ) ^ (k + 1) * t + s) ^ n ≤
        (3 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n * t ^ n := by
      calc ((2 : ℝ) ^ (k + 1) * t + s) ^ n ≤ (3 * ((2 : ℝ) ^ k * t)) ^ n :=
            pow_le_pow_left₀ (by positivity) hrad n
        _ = (3 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n * t ^ n := by rw [mul_pow, mul_pow]; ring
    have htpow : t * t ^ (-((n : ℝ) + 1)) * t ^ n = 1 := by
      rw [← Real.rpow_natCast t n, mul_assoc, ← Real.rpow_add ht,
        show -((n : ℝ) + 1) + (n : ℝ) = -1 by ring, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
    have h2kpow : ((2 : ℝ) ^ k) ^ (-((n : ℝ) + 1)) * ((2 : ℝ) ^ k) ^ n = (2⁻¹ : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ k) n, ← Real.rpow_add (by positivity),
        show -((n : ℝ) + 1) + (n : ℝ) = -1 by ring, Real.rpow_neg_one, inv_pow]
    rw [Real.mul_rpow (by positivity) ht.le]
    calc t * (((2 : ℝ) ^ k) ^ (-((n : ℝ) + 1)) * t ^ (-((n : ℝ) + 1))) * s⁻¹ *
          (K_vol * s * ((2 : ℝ) ^ (k + 1) * t + s) ^ n)
        = K_vol * (t * t ^ (-((n : ℝ) + 1))) * ((2 : ℝ) ^ k) ^ (-((n : ℝ) + 1)) * (s⁻¹ * s) *
          ((2 : ℝ) ^ (k + 1) * t + s) ^ n := by ring
      _ = K_vol * (t * t ^ (-((n : ℝ) + 1))) * ((2 : ℝ) ^ k) ^ (-((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (k + 1) * t + s) ^ n := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
      _ ≤ K_vol * (t * t ^ (-((n : ℝ) + 1))) * ((2 : ℝ) ^ k) ^ (-((n : ℝ) + 1)) *
          ((3 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n * t ^ n) := by gcongr
      _ = K_vol * (3 : ℝ) ^ n * (t * t ^ (-((n : ℝ) + 1)) * t ^ n) *
          (((2 : ℝ) ^ k) ^ (-((n : ℝ) + 1)) * ((2 : ℝ) ^ k) ^ n) := by ring
      _ = K_vol * (3 : ℝ) ^ n * (2⁻¹ : ℝ) ^ k := by rw [htpow, h2kpow, mul_one]
  have hsum_le : ∫⁻ x in ⋃ k : ℕ, A k,
        ENNReal.ofReal (t * (t + ‖z - x‖) ^ (-((n : ℝ) + 1)) * (Metric.infDist x E)⁻¹) ∂volume ≤
      ENNReal.ofReal (K_vol * (3 : ℝ) ^ n) * (1 - ENNReal.ofReal (2⁻¹ : ℝ))⁻¹ := by
    refine (lintegral_iUnion_le _ _).trans ((tsum_le_tsum hAk_le).trans_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hinv_eq : (1 - ENNReal.ofReal (2⁻¹ : ℝ))⁻¹ = ENNReal.ofReal (2 : ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add hB0_le hsum_le).trans ?_
  rw [hinv_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h23 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by norm_num) n
  have h34 : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hpow4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
  have hK4 : 0 ≤ K_vol * (4 : ℝ) ^ n := by positivity
  calc K_vol * (2 : ℝ) ^ n + K_vol * (3 : ℝ) ^ n * 2
      ≤ K_vol * (4 : ℝ) ^ n + K_vol * (4 : ℝ) ^ n * 2 := by gcongr
    _ ≤ K_vol * (4 * (4 : ℝ) ^ n) := by linarith
    _ = (180 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) * C ^ 2 * ω := by rw [← hpow4]; dsimp [K_vol]; ring

end ADRGeometry

end MeasureTheory
