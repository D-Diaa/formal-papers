module

public import PaperLib.Analysis.QuasilinearElliptic.Defs
public import PaperLib.Analysis.NonlinearPotentialPDE.MacroWeakHarnack

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Real-Valued Essential Infimum, Negative-Power Caccioppoli, and Ball Sobolev Helpers

This module provides the foundational ball essential infimum API, smooth sublinear power clamping,
scale-invariant ball Sobolev composition inequality, and negative-power Caccioppoli estimates for
nonnegative weak quasilinear supersolutions $-\mathrm{div}\, A(x, u, \nabla u) \ge 0$ on open sets
$\Omega \subseteq \mathbb{R}^N$:

1. **Real-valued essential infimum on balls (`ballEssInfReal`)**: wrapper and order/shift API
   bridging `PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf` on `EReal`-lifted functions to `ℝ`.
2. **Smooth sublinear power clamping and ball Sobolev composition**: `posPowSmoothClamp` and
   `qe_exists_sobolev_ball_smul_comp` for $\varphi \cdot (\Phi \circ W)$ on balls $B(y, \rho_2)$.
3. **Negative-power Caccioppoli estimate (`qe_negPow_caccioppoli`)**: testing
   `IsWeakQuasilinearSupersol.integral_nonneg_of_w1p0` against $\eta^n (u + \varepsilon)^{-\beta}$
   ($\beta > 0$).

## Main declarations

* `PDE.ballEssInfReal`, `PDE.ballEssInfReal_def`, `PDE.ballEssInfReal_ae_le`,
  `PDE.le_ballEssInfReal_iff`, `PDE.ballEssInfReal_mono_radius`, `PDE.ballEssInfReal_sub_const`:
  real-valued essential infimum on Euclidean balls and its order and shift API.
* `PDE.qe_exists_sobolev_ball_smul_comp`: scale-invariant ball Sobolev inequality for
  $\varphi \cdot (\Phi \circ W)$.
* `PDE.qe_negPow_caccioppoli`: negative-power Caccioppoli inequality for weak quasilinear
  supersolutions.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Real-Valued Essential Infimum on Balls -/

section BallEssInfReal

variable {N : ℕ}

/-- Real-valued essential infimum of `u : ℝ^N → ℝ` on `Metric.ball x r` with respect to Lebesgue
measure, defined via `(ballEssInf (fun y ↦ (u y : EReal)) x r).toReal`. -/
def ballEssInfReal (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  (ballEssInf (fun y ↦ (u y : EReal)) x r).toReal

/-- Definitional formula for `ballEssInfReal`. -/
theorem ballEssInfReal_def (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ballEssInfReal u x r = (ballEssInf (fun y ↦ (u y : EReal)) x r).toReal := by
  unfold ballEssInfReal
  rfl

private lemma exists_ballEssInf_eq_coe {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hbdd : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y) :
    ∃ t : ℝ, ballEssInf (fun y ↦ (u y : EReal)) x r = (t : EReal) ∧ ballEssInfReal u x r = t := by
  obtain ⟨m, hm⟩ := hbdd
  have hm_le : (m : EReal) ≤ ballEssInf (fun y ↦ (u y : EReal)) x r :=
    le_ballEssInf_iff.mpr (hm.mono fun _ hy ↦ EReal.coe_le_coe_iff.mpr hy)
  cases h : ballEssInf (fun y ↦ (u y : EReal)) x r with
  | bot =>
    rw [h] at hm_le
    exact absurd hm_le (not_le.mpr (EReal.bot_lt_coe m))
  | top =>
    have hae := ballEssInf_ae_le (fun y ↦ (u y : EReal)) x r
    rw [h] at hae
    have hemp_ae : ∀ᵐ y ∂volume.restrict (Metric.ball x r), False :=
      hae.mono fun y hy ↦ by simp at hy
    have hemp : (volume.restrict (Metric.ball x r)) {y | ¬False} = 0 := ae_iff.mp hemp_ae
    simp only [not_false_eq_true] at hemp
    rw [Set.ofPred_true, Measure.restrict_apply_univ] at hemp
    exact absurd hemp (measure_ball_pos volume x hr).ne'
  | coe t =>
    exact ⟨t, rfl, by unfold ballEssInfReal; simp [h]⟩

/-- Whenever `u` is essentially bounded below on `Metric.ball x r`, `ballEssInfReal u x r` is an
essential lower bound for `u` on `Metric.ball x r`. -/
theorem ballEssInfReal_ae_le {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hbdd : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y) :
    ∀ᵐ y ∂volume.restrict (Metric.ball x r), ballEssInfReal u x r ≤ u y := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  obtain ⟨t, hcoe, hreal⟩ := exists_ballEssInf_eq_coe hr hbdd
  rw [hreal]
  have hae := ballEssInf_ae_le (fun y ↦ (u y : EReal)) x r
  rw [hcoe] at hae
  exact hae.mono fun _ hy ↦ EReal.coe_le_coe_iff.mp hy

/-- On a positive-radius ball where `u` is essentially bounded below, `c ≤ ballEssInfReal u x r`
holds if and only if `c ≤ u` almost everywhere on `Metric.ball x r`. -/
theorem le_ballEssInfReal_iff {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hbdd : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y) {c : ℝ} :
    c ≤ ballEssInfReal u x r ↔ ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y := by
  obtain ⟨t, hcoe, hreal⟩ := exists_ballEssInf_eq_coe hr hbdd
  rw [hreal, ← EReal.coe_le_coe_iff, ← hcoe, le_ballEssInf_iff]
  exact ⟨fun h ↦ h.mono fun _ hy ↦ EReal.coe_le_coe_iff.mp hy,
    fun h ↦ h.mono fun _ hy ↦ EReal.coe_le_coe_iff.mpr hy⟩

/-- Antitonicity of `ballEssInfReal u x r` with respect to the radius `r` when `0 < r₁ ≤ r₂` and
`u` is essentially bounded below on `Metric.ball x r₂`. -/
theorem ballEssInfReal_mono_radius {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂)
    (hbdd : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r₂), m ≤ u y) :
    ballEssInfReal u x r₂ ≤ ballEssInfReal u x r₁ := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd₁ : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r₁), m ≤ u y :=
    ⟨m, ae_mono (Measure.restrict_mono (Metric.ball_subset_ball h) le_rfl) hm⟩
  obtain ⟨t₁, hcoe₁, hreal₁⟩ := exists_ballEssInf_eq_coe hr₁ hbdd₁
  obtain ⟨t₂, hcoe₂, hreal₂⟩ := exists_ballEssInf_eq_coe (hr₁.trans_le h) ⟨m, hm⟩
  rw [hreal₁, hreal₂, ← EReal.coe_le_coe_iff, ← hcoe₁, ← hcoe₂]
  exact ballEssInf_mono_radius h

/-- Shifting `u` down by a constant `a` shifts `ballEssInfReal` down by `a` on any positive-radius
ball where `u` is essentially bounded below. -/
theorem ballEssInfReal_sub_const {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hbdd : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y) (a : ℝ) :
    ballEssInfReal (fun y ↦ u y - a) x r = ballEssInfReal u x r - a := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_sub : ∃ m' : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m' ≤ u y - a :=
    ⟨m - a, hm.mono fun _ hy ↦ by linarith⟩
  refine le_antisymm ?_ ?_
  · have h1 : ballEssInfReal (fun y ↦ u y - a) x r + a ≤ ballEssInfReal u x r :=
      (le_ballEssInfReal_iff hr ⟨m, hm⟩).mpr
        ((ballEssInfReal_ae_le hbdd_sub).mono fun _ hy ↦ by linarith)
    linarith
  · exact (le_ballEssInfReal_iff hr hbdd_sub).mpr
      ((ballEssInfReal_ae_le ⟨m, hm⟩).mono fun _ hy ↦ by linarith)

end BallEssInfReal

/-! ### 2. Smooth Sublinear Power Clamping and Scale-Invariant Ball Sobolev Estimate -/

section SublinearClampAndSobolev

variable {N : ℕ}

/-- Globally `C¹` sublinear power clamp of `(t + ε)^q` (`0 < q < 1`, `ε > 0`, `k ≥ 1`) with
bounded derivative on `ℝ`. -/
def posPowSmoothClamp (k ε q t : ℝ) : ℝ :=
  if t < 0 then ε ^ q + q * ε ^ (q - 1) * t
  else if t < k then (t + ε) ^ q
  else if t < k + 1 then (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((t - k) - (t - k) ^ 2 / 2)
  else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2

private def posPowSmoothClampDeriv (k ε q t : ℝ) : ℝ :=
  if t < 0 then q * ε ^ (q - 1)
  else if t < k then q * (t + ε) ^ (q - 1)
  else if t < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (t - k))
  else 0

private lemma hasDerivAt_posPowSmoothClampLeftExt {ε q : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun s ↦ if s < -ε / 2 then (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2)
        else (s + ε) ^ q)
      (if t < -ε / 2 then q * (ε / 2) ^ (q - 1) else q * (t + ε) ^ (q - 1)) t := by
  refine hasDerivAt_piecewise_lt (c := -ε / 2)
    (f₁ := fun s ↦ (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2))
    (f₂ := fun r ↦ (r + ε) ^ q)
    (d₁ := fun _ ↦ q * (ε / 2) ^ (q - 1))
    (d₂ := fun r ↦ q * (r + ε) ^ (q - 1))
    (fun s _ ↦ ?_) (fun r hr ↦ ?_) ?_ ?_ t
  · have hd := (((hasDerivAt_id' s).add_const (ε / 2)).const_mul (q * (ε / 2) ^ (q - 1))).const_add
      ((ε / 2) ^ q)
    rwa [mul_one] at hd
  · have hr0 : 0 < r + ε := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ u + ε) 1 r := (hasDerivAt_id' r).add_const ε
    simpa [mul_one] using h1.rpow_const (Or.inl hr0.ne')
  · ring_nf
  · ring_nf

private lemma contDiff_posPowSmoothClampLeftExt {ε q : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun s ↦ if s < -ε / 2 then (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2)
      else (s + ε) ^ q) := by
  refine contDiff_piecewise_lt (c := -ε / 2)
    (f₁ := fun s ↦ (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2))
    (f₂ := fun r ↦ (r + ε) ^ q)
    (d₁ := fun _ ↦ q * (ε / 2) ^ (q - 1))
    (d₂ := fun r ↦ q * (r + ε) ^ (q - 1))
    (fun s _ ↦ ?_) (fun r hr ↦ ?_) continuousOn_const ?_ (by ring_nf) (by ring_nf)
  · have hd := (((hasDerivAt_id' s).add_const (ε / 2)).const_mul (q * (ε / 2) ^ (q - 1))).const_add
      ((ε / 2) ^ q)
    rwa [mul_one] at hd
  · have hr0 : 0 < r + ε := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ u + ε) 1 r := (hasDerivAt_id' r).add_const ε
    simpa [mul_one] using h1.rpow_const (Or.inl hr0.ne')
  · intro r hr
    have hr0 : 0 < r + ε := by linarith [mem_Ici.mp hr]
    exact (continuousAt_const.mul
      ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hr0.ne'))).continuousWithinAt

private lemma hasDerivAt_posPowSmoothClampMid {k ε q : ℝ} (t : ℝ) :
    HasDerivAt (fun s ↦ if s < k + 1 then
        (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
      else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
      (if t < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (t - k)) else 0) t := by
  refine hasDerivAt_piecewise_lt (c := k + 1)
    (f₁ := fun s ↦ (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2))
    (f₂ := fun _ ↦ (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
    (d₁ := fun s ↦ q * (k + ε) ^ (q - 1) * (1 - (s - k))) (d₂ := fun _ ↦ 0)
    (fun s _ ↦ ?_) (fun s _ ↦ hasDerivAt_const s _) ?_ ?_ t
  · have h1 : HasDerivAt (fun r : ℝ ↦ r - k) 1 s := (hasDerivAt_id' s).sub_const k
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - k) ^ 2) (2 * (s - k)) s := by
      simpa [mul_one] using h1.fun_pow 2
    have h3 : HasDerivAt (fun r : ℝ ↦ (r - k) - (r - k) ^ 2 / 2) (1 - (s - k)) s := by
      have hd := h1.sub (h2.div_const 2)
      convert hd using 1; ring
    exact (h3.const_mul (q * (k + ε) ^ (q - 1))).const_add ((k + ε) ^ q)
  · ring
  · ring

private lemma contDiff_posPowSmoothClampMid {k ε q : ℝ} :
    ContDiff ℝ 1 (fun s ↦ if s < k + 1 then
      (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
    else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2) := by
  refine contDiff_piecewise_lt (c := k + 1)
    (f₁ := fun s ↦ (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2))
    (f₂ := fun _ ↦ (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
    (d₁ := fun s ↦ q * (k + ε) ^ (q - 1) * (1 - (s - k))) (d₂ := fun _ ↦ 0)
    (fun s _ ↦ ?_) (fun s _ ↦ hasDerivAt_const s _) ?_ continuousOn_const (by ring) (by ring)
  · have h1 : HasDerivAt (fun r : ℝ ↦ r - k) 1 s := (hasDerivAt_id' s).sub_const k
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - k) ^ 2) (2 * (s - k)) s := by
      simpa [mul_one] using h1.fun_pow 2
    have h3 : HasDerivAt (fun r : ℝ ↦ (r - k) - (r - k) ^ 2 / 2) (1 - (s - k)) s := by
      have hd := h1.sub (h2.div_const 2)
      convert hd using 1; ring
    exact (h3.const_mul (q * (k + ε) ^ (q - 1))).const_add ((k + ε) ^ q)
  · exact (continuous_const.mul
      (continuous_const.sub (continuous_id.sub continuous_const))).continuousOn

private lemma hasDerivAt_posPowSmoothClampRight {k ε q : ℝ} (hk : 1 ≤ k) (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ if s < k then (s + ε) ^ q
        else if s < k + 1 then (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
        else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
      (if t < k then q * (t + ε) ^ (q - 1)
        else if t < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (t - k)) else 0) t := by
  have hk1 : k < k + 1 := by linarith
  have hev : (fun s ↦ if s < k then (s + ε) ^ q
        else if s < k + 1 then (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
        else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2) =ᶠ[𝓝 t]
      (fun s ↦ if s < k then (if s < -ε / 2 then (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2)
          else (s + ε) ^ q)
        else if s < k + 1 then (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
        else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2) := by
    filter_upwards [Ioi_mem_nhds (show -ε / 2 < t by linarith)] with s hs
    simp only [Set.mem_Ioi] at hs
    simp [not_lt.mpr hs.le]
  have h0 : HasDerivAt (fun s ↦ if s < k then (if s < -ε / 2 then (ε / 2) ^ q +
          q * (ε / 2) ^ (q - 1) * (s + ε / 2) else (s + ε) ^ q)
        else if s < k + 1 then (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
        else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
      (if t < k then (if t < -ε / 2 then q * (ε / 2) ^ (q - 1) else q * (t + ε) ^ (q - 1))
        else if t < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (t - k)) else 0) t := by
    refine hasDerivAt_piecewise_lt (c := k)
      (f₁ := fun s ↦ if s < -ε / 2 then (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2)
        else (s + ε) ^ q)
      (f₂ := fun s ↦ if s < k + 1 then
        (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
      else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
      (d₁ := fun s ↦ if s < -ε / 2 then q * (ε / 2) ^ (q - 1) else q * (s + ε) ^ (q - 1))
      (d₂ := fun s ↦ if s < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (s - k)) else 0)
      (fun s _ ↦ hasDerivAt_posPowSmoothClampLeftExt hε s)
      (fun s _ ↦ hasDerivAt_posPowSmoothClampMid s)
      ?_ ?_ t
    · simp only [show ¬k < -ε / 2 by linarith, hk1, ↓reduceIte]; ring
    · simp only [show ¬k < -ε / 2 by linarith, hk1, ↓reduceIte]; ring
  simp only [show ¬t < -ε / 2 by linarith, ↓reduceIte] at h0
  exact h0.congr_of_eventuallyEq hev

private lemma hasDerivAt_posPowSmoothClamp {k ε q : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (posPowSmoothClamp k ε q) (posPowSmoothClampDeriv k ε q t) t := by
  have hk_pos : 0 < k := by linarith
  refine hasDerivAt_piecewise_lt (c := 0)
    (f₁ := fun s ↦ ε ^ q + q * ε ^ (q - 1) * s)
    (f₂ := fun s ↦ if s < k then (s + ε) ^ q
      else if s < k + 1 then (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
      else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2)
    (d₁ := fun _ ↦ q * ε ^ (q - 1))
    (d₂ := fun s ↦ if s < k then q * (s + ε) ^ (q - 1)
      else if s < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (s - k)) else 0)
    (fun s _ ↦ ?_) (fun s hs ↦ hasDerivAt_posPowSmoothClampRight hk hε hs)
    (by simp [hk_pos]) (by simp [hk_pos]) t
  have hd := ((hasDerivAt_id' s).const_mul (q * ε ^ (q - 1))).const_add (ε ^ q)
  rwa [mul_one] at hd

/-- `C¹` regularity of `posPowSmoothClamp k ε q` on `ℝ` for `1 ≤ k` and `0 < ε`. -/
theorem contDiff_posPowSmoothClamp {k ε q : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) :
    ContDiff ℝ 1 (posPowSmoothClamp k ε q) := by
  have hk_pos : 0 < k := by linarith
  have hk1 : k < k + 1 := by linarith
  let fL : ℝ → ℝ := fun s ↦ if s < -ε / 2 then
    (ε / 2) ^ q + q * (ε / 2) ^ (q - 1) * (s + ε / 2) else (s + ε) ^ q
  let dL : ℝ → ℝ := fun s ↦ if s < -ε / 2 then q * (ε / 2) ^ (q - 1) else q * (s + ε) ^ (q - 1)
  have hfL_cd : ContDiff ℝ 1 fL := contDiff_posPowSmoothClampLeftExt hε
  have hfL_d : deriv fL = dL := funext fun s ↦ (hasDerivAt_posPowSmoothClampLeftExt hε s).deriv
  let fM : ℝ → ℝ := fun s ↦ if s < k + 1 then
    (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((s - k) - (s - k) ^ 2 / 2)
  else (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2
  let dM : ℝ → ℝ := fun s ↦ if s < k + 1 then q * (k + ε) ^ (q - 1) * (1 - (s - k)) else 0
  have hfM_cd : ContDiff ℝ 1 fM := contDiff_posPowSmoothClampMid
  have hfM_d : deriv fM = dM := funext fun s ↦ (hasDerivAt_posPowSmoothClampMid s).deriv
  let fR : ℝ → ℝ := fun s ↦ if s < k then fL s else fM s
  let dR : ℝ → ℝ := fun s ↦ if s < k then dL s else dM s
  have hfR_hasDeriv : ∀ s, HasDerivAt fR (dR s) s := fun s ↦ by
    refine hasDerivAt_piecewise_lt (c := k) (f₁ := fL) (f₂ := fM) (d₁ := dL) (d₂ := dM)
      (fun r _ ↦ hasDerivAt_posPowSmoothClampLeftExt hε r)
      (fun r _ ↦ hasDerivAt_posPowSmoothClampMid r) ?_ ?_ s
    · dsimp only [fL, fM]; simp only [show ¬k < -ε / 2 by linarith, hk1, ↓reduceIte]; ring
    · dsimp only [dL, dM]; simp only [show ¬k < -ε / 2 by linarith, hk1, ↓reduceIte]; ring
  have hfR_cd : ContDiff ℝ 1 fR := by
    refine contDiff_piecewise_lt (c := k) (f₁ := fL) (f₂ := fM) (d₁ := dL) (d₂ := dM)
      (fun r _ ↦ hasDerivAt_posPowSmoothClampLeftExt hε r)
      (fun r _ ↦ hasDerivAt_posPowSmoothClampMid r) ?_ ?_ ?_ ?_
    · rw [← hfL_d]; exact (hfL_cd.continuous_deriv le_rfl).continuousOn
    · rw [← hfM_d]; exact (hfM_cd.continuous_deriv le_rfl).continuousOn
    · dsimp only [fL, fM]; simp only [show ¬k < -ε / 2 by linarith, hk1, ↓reduceIte]; ring
    · dsimp only [dL, dM]; simp only [show ¬k < -ε / 2 by linarith, hk1, ↓reduceIte]; ring
  have hfR_d : deriv fR = dR := funext fun s ↦ (hfR_hasDeriv s).deriv
  have heq : posPowSmoothClamp k ε q = fun s ↦
      if s < 0 then ε ^ q + q * ε ^ (q - 1) * s else fR s := by
    ext s
    unfold posPowSmoothClamp
    by_cases hs0 : s < 0
    · simp [hs0]
    · simp only [hs0, ↓reduceIte, fR, fL, fM, show ¬s < -ε / 2 by linarith]
  rw [heq]
  refine contDiff_piecewise_lt (c := 0)
    (f₁ := fun s ↦ ε ^ q + q * ε ^ (q - 1) * s) (f₂ := fR)
    (d₁ := fun _ ↦ q * ε ^ (q - 1)) (d₂ := dR)
    (fun s _ ↦ ?_) (fun s _ ↦ hfR_hasDeriv s) continuousOn_const ?_ ?_ ?_
  · have hd := ((hasDerivAt_id' s).const_mul (q * ε ^ (q - 1))).const_add (ε ^ q)
    rwa [mul_one] at hd
  · rw [← hfR_d]; exact (hfR_cd.continuous_deriv le_rfl).continuousOn
  · dsimp only [fR, fL]; simp [hk_pos, show ¬(0 : ℝ) < -ε / 2 by linarith]
  · dsimp only [dR, dL]; simp [hk_pos, show ¬(0 : ℝ) < -ε / 2 by linarith]

/-- Global Lipschitz bound `|deriv (posPowSmoothClamp k ε q) t| ≤ q * ε^(q - 1)` for `0 < q < 1`. -/
theorem abs_deriv_posPowSmoothClamp_le {k ε q : ℝ} (hk : 1 ≤ k) (hε : 0 < ε)
    (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    |deriv (posPowSmoothClamp k ε q) t| ≤ q * ε ^ (q - 1) := by
  rw [(hasDerivAt_posPowSmoothClamp hk hε t).deriv]
  unfold posPowSmoothClampDeriv; split_ifs with h1 h2 h3
  · rw [abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hε.le _))]
  · rw [abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)) hq0.le
  · have hnn : 0 ≤ q * (k + ε) ^ (q - 1) * (1 - (t - k)) :=
      mul_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)) (by linarith)
    rw [abs_of_nonneg hnn]
    calc q * (k + ε) ^ (q - 1) * (1 - (t - k))
        ≤ q * (k + ε) ^ (q - 1) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _))
      _ ≤ q * ε ^ (q - 1) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)) hq0.le
  · rw [abs_zero]; positivity

/-- Derivative bounds `0 ≤ deriv (posPowSmoothClamp k ε q) t ≤ 2 q (t + ε)^(q - 1)` for `t ≥ 0`. -/
theorem deriv_posPowSmoothClamp_bounds_of_nonneg {k ε q t : ℝ} (hk : 1 ≤ k) (hε : 0 < ε)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) :
    0 ≤ deriv (posPowSmoothClamp k ε q) t ∧
      deriv (posPowSmoothClamp k ε q) t ≤ 2 * q * (t + ε) ^ (q - 1) := by
  rw [(hasDerivAt_posPowSmoothClamp hk hε t).deriv]
  unfold posPowSmoothClampDeriv
  simp only [not_lt.mpr ht, ↓reduceIte]
  split_ifs with h2 h3
  · refine ⟨mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _), ?_⟩
    have hnn : 0 ≤ q * (t + ε) ^ (q - 1) :=
      mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)
    linarith
  · have hnn : 0 ≤ q * (k + ε) ^ (q - 1) * (1 - (t - k)) :=
      mul_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)) (by linarith)
    refine ⟨hnn, ?_⟩
    have hkε : 0 < k + ε := by linarith
    have ht_le : t + ε ≤ 2 * (k + ε) := by linarith
    have hrpow : (k + ε) ^ (q - 1) ≤ 2 * (t + ε) ^ (q - 1) := by
      have h1 : (2 * (k + ε)) ^ (q - 1) ≤ (t + ε) ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) ht_le (by linarith)
      rw [Real.mul_rpow zero_le_two hkε.le] at h1
      have h2pow : (2 : ℝ) ^ (1 - q) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      have hmul : (2 : ℝ) ^ (1 - q) * ((2 : ℝ) ^ (q - 1) * (k + ε) ^ (q - 1)) ≤
          2 * (t + ε) ^ (q - 1) :=
        mul_le_mul h2pow h1 (by positivity) zero_le_two
      have hcancel : (2 : ℝ) ^ (1 - q) * ((2 : ℝ) ^ (q - 1) * (k + ε) ^ (q - 1)) =
          (k + ε) ^ (q - 1) := by
        rw [← mul_assoc, ← Real.rpow_add two_pos]
        have he : 1 - q + (q - 1) = 0 := by ring
        rw [he, Real.rpow_zero, one_mul]
      rwa [hcancel] at hmul
    calc q * (k + ε) ^ (q - 1) * (1 - (t - k))
        ≤ q * (k + ε) ^ (q - 1) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hq0.le (Real.rpow_nonneg hkε.le _))
      _ ≤ q * (2 * (t + ε) ^ (q - 1)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hrpow hq0.le
      _ = 2 * q * (t + ε) ^ (q - 1) := by ring
  · exact ⟨le_rfl, by positivity⟩

/-- Value bounds `0 ≤ posPowSmoothClamp k ε q t ≤ 2 (t + ε)^q` for `t ≥ 0`. -/
theorem posPowSmoothClamp_bounds_of_nonneg {k ε q t : ℝ} (hk : 1 ≤ k) (hε : 0 < ε)
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) :
    0 ≤ posPowSmoothClamp k ε q t ∧ posPowSmoothClamp k ε q t ≤ 2 * (t + ε) ^ q := by
  unfold posPowSmoothClamp
  simp only [not_lt.mpr ht, ↓reduceIte]
  have hkε : 0 < k + ε := by linarith
  have htail : q * (k + ε) ^ (q - 1) / 2 ≤ (k + ε) ^ q := by
    calc q * (k + ε) ^ (q - 1) / 2
        ≤ 1 * (k + ε) ^ (q - 1) * (k + ε) := by
          have : 0 ≤ (k + ε) ^ (q - 1) := Real.rpow_nonneg hkε.le _
          nlinarith
      _ = (k + ε) ^ (q - 1 + 1) := by
          rw [one_mul, ← Real.rpow_add_one hkε.ne']
      _ = (k + ε) ^ q := by congr 1; ring
  split_ifs with h2 h3
  · have hnn : 0 ≤ (t + ε) ^ q := Real.rpow_nonneg (by linarith) q
    exact ⟨hnn, by linarith⟩
  · have hpoly_nn : 0 ≤ (t - k) - (t - k) ^ 2 / 2 := by nlinarith
    have hpoly_le : (t - k) - (t - k) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    have hnn : 0 ≤ (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((t - k) - (t - k) ^ 2 / 2) :=
      add_nonneg (Real.rpow_nonneg hkε.le q)
        (mul_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hkε.le _)) hpoly_nn)
    refine ⟨hnn, ?_⟩
    have hle1 : (k + ε) ^ q + q * (k + ε) ^ (q - 1) * ((t - k) - (t - k) ^ 2 / 2) ≤
        2 * (k + ε) ^ q := by
      have h1 := mul_le_mul_of_nonneg_left hpoly_le
        (mul_nonneg hq0.le (Real.rpow_nonneg hkε.le (q - 1)))
      linarith
    have hle2 : (k + ε) ^ q ≤ (t + ε) ^ q :=
      Real.rpow_le_rpow hkε.le (by linarith) hq0.le
    linarith
  · have hnn : 0 ≤ (k + ε) ^ q + q * (k + ε) ^ (q - 1) / 2 := by positivity
    have hle2 : (k + ε) ^ q ≤ (t + ε) ^ q :=
      Real.rpow_le_rpow hkε.le (by linarith) hq0.le
    exact ⟨hnn, by linarith⟩

/-- Exact formula `posPowSmoothClamp k ε q t = (t + ε)^q` on `0 ≤ t < k`. -/
theorem posPowSmoothClamp_eq_of_lt {k ε q t : ℝ} (ht0 : 0 ≤ t) (htk : t < k) :
    posPowSmoothClamp k ε q t = (t + ε) ^ q := by
  unfold posPowSmoothClamp
  simp only [not_lt.mpr ht0, htk, ↓reduceIte]

/-- Lower bound `(min t k + ε)^q ≤ posPowSmoothClamp k ε q t` for `t ≥ 0` and `k ≥ 0`. -/
theorem min_add_rpow_le_posPowSmoothClamp {k ε q t : ℝ} (hk : 0 ≤ k) (hε : 0 < ε)
    (hq0 : 0 < q) (ht : 0 ≤ t) :
    (min t k + ε) ^ q ≤ posPowSmoothClamp k ε q t := by
  have hkε : 0 < k + ε := by linarith
  rcases lt_or_ge t k with hlt | hge
  · rw [min_eq_left hlt.le, posPowSmoothClamp_eq_of_lt ht hlt]
  · rw [min_eq_right hge]
    unfold posPowSmoothClamp
    simp only [not_lt.mpr ht, not_lt.mpr hge, ↓reduceIte]
    split_ifs with h3
    · have hpoly_nn : 0 ≤ (t - k) - (t - k) ^ 2 / 2 := by nlinarith
      have hterm_nn : 0 ≤ q * (k + ε) ^ (q - 1) * ((t - k) - (t - k) ^ 2 / 2) :=
        mul_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hkε.le _)) hpoly_nn
      linarith
    · have hterm_nn : 0 ≤ q * (k + ε) ^ (q - 1) / 2 := by positivity
      linarith

/-- Scale-invariant critical ball Sobolev inequality (`1 < p < N`, `κ = N / (N - p)`) for
`φ * (Φ ∘ W)` on `Metric.ball y ρ₂`, built directly from `W1p.testFunctionSMulComp` and
`W1p.eLpNorm_value_le_mul_enorm_gradient`. -/
theorem qe_exists_sobolev_ball_smul_comp [NeZero N] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) :
    ∃ C_S : ℝ, 0 < C_S ∧
      let κ : ℝ := (N : ℝ) / ((N : ℝ) - p)
      ∀ {y : EuclideanSpace ℝ (Fin N)} {ρ₂ : ℝ} (_hρ₂ : 0 < ρ₂),
        let V : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y ρ₂, Metric.isOpen_ball⟩
        ∀ (W : TauCeti.W1p volume V (ENNReal.ofReal p)) (φ : 𝓓(V, ℝ))
          {Φ : ℝ → ℝ} (_hΦ : ContDiff ℝ 1 Φ) {L : ℝ≥0} (_hL : ∀ t, ‖deriv Φ t‖₊ ≤ L),
          (⨍⁻ x in Metric.ball y ρ₂, ‖φ x * Φ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume) ^
              (1 / (κ * p)) ≤
            ENNReal.ofReal (C_S * ρ₂) *
              (⨍⁻ x in Metric.ball y ρ₂,
                ‖(φ x * deriv Φ (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
                  Φ (TauCeti.W1p.value W x) • gradient (φ : _ → ℝ) x‖ₑ ^ p ∂volume) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  set κ : ℝ := (N : ℝ) / ((N : ℝ) - p)
  have hκ0 : 0 < κ := div_pos hN_pos hNp
  have hκp : 0 < κ * p := mul_pos hκ0 hp0
  set C_gns : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin N))) p
  set volU : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hvolU_pos : 0 < volU :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_S : ℝ := ((C_gns : ℝ) + 1) * volU ^ ((N : ℝ)⁻¹)
  refine ⟨C_S, by positivity, ?_⟩
  dsimp only
  intro y ρ₂ hρ₂ W φ Φ hΦ L hL
  let V : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y ρ₂, Metric.isOpen_ball⟩
  have hp_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  set pstar : ℝ≥0∞ := ENNReal.ofReal (κ * p)
  have hpstar_ne0 : pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hκp).ne'
  have hpstar_top : pstar ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hκ1 : 1 < κ := by dsimp only [κ]; rw [one_lt_div hNp]; linarith
  have : Fact (1 ≤ pstar) := ⟨ENNReal.one_le_ofReal.mpr (by nlinarith)⟩
  have hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hκp, ← ENNReal.ofReal_inv_of_pos hN_pos,
      ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [κ]; field_simp [hN_pos.ne', hp0.ne', hNp.ne']; ring
  let u := TauCeti.W1p.testFunctionSMulComp hp_top φ hΦ hL W
  have hu0 := TauCeti.W1p.testFunctionSMulComp_mem_w1p0Submodule hp_top φ hΦ hL W
  have hgns := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient hpstar_top hexp hu0
  rw [ENNReal.toReal_ofReal hp0.le] at hgns
  set B := Metric.ball y ρ₂
  change eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) pstar (volume.restrict B) ≤
    (C_gns : ℝ≥0∞) * ‖TauCeti.W1p.gradient u‖ₑ at hgns
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume y hρ₂).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hLHS_eq : eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) pstar
      (volume.restrict B) =
      volume B ^ (1 / (κ * p)) *
        (⨍⁻ x in B, ‖φ x * Φ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p)) := by
    change eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) pstar
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) = _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar_ne0 hpstar_top
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u)), ENNReal.toReal_ofReal hκp.le]
    change (∫⁻ x in B, ‖TauCeti.W1p.value u x‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p)) = _
    have hcongr : ∫⁻ x in B, ‖TauCeti.W1p.value u x‖ₑ ^ (κ * p) ∂volume =
        ∫⁻ x in B, ‖φ x * Φ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_testFunctionSMulComp_ae hp_top φ hΦ hL W] with x hx
      rw [hx]
    rw [hcongr, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    exact (ENNReal.mul_div_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne'
      (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ 1 / (κ * p) by positivity) hBtop)).symm
  have hRHS_eq : ‖TauCeti.W1p.gradient u‖ₑ =
      volume B ^ (1 / p) *
        (⨍⁻ x in B,
          ‖(φ x * deriv Φ (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
            Φ (TauCeti.W1p.value W x) • gradient (φ : _ → ℝ) x‖ₑ ^ p ∂volume) ^ (1 / p) := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      hp_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hp0.le]
    change (∫⁻ x in B, ‖TauCeti.W1p.gradient u x‖ₑ ^ p ∂volume) ^ (1 / p) = _
    have hcongr : ∫⁻ x in B, ‖TauCeti.W1p.gradient u x‖ₑ ^ p ∂volume =
        ∫⁻ x in B,
          ‖(φ x * deriv Φ (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
            Φ (TauCeti.W1p.value W x) • gradient (φ : _ → ℝ) x‖ₑ ^ p ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_testFunctionSMulComp_ae hp_top φ hΦ hL W] with x hx
      rw [hx]
    rw [hcongr, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    exact (ENNReal.mul_div_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne'
      (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ 1 / p by positivity) hBtop)).symm
  rw [hLHS_eq, hRHS_eq] at hgns
  have hB_pow_pos : (volume B ^ (1 / (κ * p))) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne'
  have hB_pow_top : (volume B ^ (1 / (κ * p))) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hBtop
  have hvol_ratio : volume B ^ (1 / p) / volume B ^ (1 / (κ * p)) =
      ENNReal.ofReal (ρ₂ * volU ^ ((N : ℝ)⁻¹)) := by
    have hsub_exp : 1 / p - 1 / (κ * p) = (N : ℝ)⁻¹ := by
      dsimp only [κ]; field_simp [hN_pos.ne', hp0.ne', hNp.ne']; ring
    rw [div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hB0 hBtop, ← sub_eq_add_neg,
      hsub_exp, volume_ball_eq_ofReal_pow y hρ₂, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hρ₂.le N)]
    change ENNReal.ofReal (ρ₂ ^ N * volU) ^ ((N : ℝ)⁻¹) = _
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hρ₂ N) hvolU_pos),
      Real.mul_rpow (pow_nonneg hρ₂.le N) hvolU_pos.le,
      ← Real.rpow_natCast ρ₂ N, ← Real.rpow_mul hρ₂.le, mul_inv_cancel₀ hN_pos.ne',
      Real.rpow_one]
  rw [mul_comm (volume B ^ (1 / (κ * p))),
    ← ENNReal.le_div_iff_mul_le (Or.inl hB_pow_pos) (Or.inl hB_pow_top)] at hgns
  calc (⨍⁻ x in B, ‖φ x * Φ (TauCeti.W1p.value W x)‖ₑ ^ (κ * p) ∂volume) ^ (1 / (κ * p))
      ≤ ((C_gns : ℝ≥0∞) * (volume B ^ (1 / p) *
          (⨍⁻ x in B,
            ‖(φ x * deriv Φ (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
              Φ (TauCeti.W1p.value W x) • gradient (φ : _ → ℝ) x‖ₑ ^ p ∂volume) ^ (1 / p))) /
          volume B ^ (1 / (κ * p)) := hgns
    _ = ((C_gns : ℝ≥0∞) * (volume B ^ (1 / p) / volume B ^ (1 / (κ * p)))) *
          (⨍⁻ x in B,
            ‖(φ x * deriv Φ (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
              Φ (TauCeti.W1p.value W x) • gradient (φ : _ → ℝ) x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ ENNReal.ofReal (C_S * ρ₂) *
          (⨍⁻ x in B,
            ‖(φ x * deriv Φ (TauCeti.W1p.value W x)) • TauCeti.W1p.gradient W x +
              Φ (TauCeti.W1p.value W x) • gradient (φ : _ → ℝ) x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        refine mul_le_mul' ?_ le_rfl
        rw [hvol_ratio, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (C_gns : ℝ) ≤ (C_gns : ℝ) + 1 := by linarith
        calc (C_gns : ℝ) * (ρ₂ * volU ^ ((N : ℝ)⁻¹))
            ≤ ((C_gns : ℝ) + 1) * (ρ₂ * volU ^ ((N : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = C_S * ρ₂ := by dsimp only [C_S]; ring

end SublinearClampAndSobolev

/-! ### 3. Negative-Power Caccioppoli Estimate for Quasilinear Supersolutions -/

section QuasilinearCaccioppoli

variable {N : ℕ}

private lemma rpow_le_max_add_rpow {p ε α t : ℝ} (_hp : 0 < p) (hε : 0 < ε) (hεt : ε ≤ t)
    (hαp : α ≤ p) :
    t ^ α ≤ max (ε ^ α) 1 + t ^ p := by
  have ht0 : 0 ≤ t := hε.le.trans hεt
  rcases le_or_gt α 0 with hα | hα
  · exact (Real.rpow_le_rpow_of_nonpos hε hεt hα).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right (Real.rpow_nonneg ht0 p)))
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact (Real.rpow_le_one ht0 ht1 hα.le).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right (Real.rpow_nonneg ht0 p)))
    · exact (Real.rpow_le_rpow_of_exponent_le ht1.le hαp).trans
        (le_add_of_nonneg_left (le_max_of_le_right zero_le_one))

private lemma qe_negPow_caccioppoli_pointwise {p C₁ C₂ β η_v v_v : ℝ}
    {g_u g_η a_v : EuclideanSpace ℝ (Fin N)}
    (hp1 : 1 < p) (hC1 : 0 < C₁) (hC2 : 0 < C₂) (hβ : 0 < β)
    (hη0 : 0 ≤ η_v) (hη1 : η_v ≤ 1) (hv : 0 < v_v)
    (hcoerc_a : C₁ * ‖g_u‖ ^ p ≤ ⟪g_u, a_v⟫_ℝ)
    (hgrowth_a : ‖a_v‖ ≤ C₂ * ‖g_u‖ ^ (p - 1)) :
    let n := Nat.ceil p;
    -(β * η_v ^ n * v_v ^ (-β - 1)) * ⟪g_u, a_v⟫_ℝ +
      ((n : ℝ) * η_v ^ (n - 1) * v_v ^ (-β)) * ⟪a_v, g_η⟫_ℝ ≤
      -((β * C₁) / 2) * (η_v ^ n * v_v ^ (-β - 1) * ‖g_u‖ ^ p) +
        (2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p *
          (v_v ^ (p - 1 - β) * ‖g_η‖ ^ p) := by
  intro n
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hcoerc : -(β * η_v ^ n * v_v ^ (-β - 1)) * ⟪g_u, a_v⟫_ℝ ≤
      -(β * C₁) * (η_v ^ n * v_v ^ (-β - 1) * ‖g_u‖ ^ p) := by
    have h1 := mul_le_mul_of_nonneg_left hcoerc_a
      (mul_nonneg (mul_nonneg hβ.le (pow_nonneg hη0 n)) (Real.rpow_nonneg hv.le (-β - 1)))
    linarith
  have hgrowth : ((n : ℝ) * η_v ^ (n - 1) * v_v ^ (-β)) * ⟪a_v, g_η⟫_ℝ ≤
      ((n : ℝ) * η_v ^ (n - 1) * v_v ^ (-β)) * (C₂ * ‖g_u‖ ^ (p - 1) * ‖g_η‖) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg hη0 (n - 1))) (Real.rpow_nonneg hv.le _))
    calc ⟪a_v, g_η⟫_ℝ ≤ |⟪a_v, g_η⟫_ℝ| := le_abs_self _
      _ ≤ ‖a_v‖ * ‖g_η‖ := abs_real_inner_le_norm _ _
      _ ≤ (C₂ * ‖g_u‖ ^ (p - 1)) * ‖g_η‖ := mul_le_mul_of_nonneg_right hgrowth_a (norm_nonneg _)
      _ = C₂ * ‖g_u‖ ^ (p - 1) * ‖g_η‖ := by ring
  have hη_pow := rpow_nat_pred_le_ceil_div hp1 hη0 hη1
  set A_t := η_v ^ ((n : ℝ) / p) * v_v ^ ((-β - 1) / p) * ‖g_u‖
  set B_t := (C₂ * (n : ℝ) / p) * v_v ^ ((p - 1 - β) / p) * ‖g_η‖
  have hA_nn : 0 ≤ A_t :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hη0 _) (Real.rpow_nonneg hv.le _)) (norm_nonneg _)
  have hB_nn : 0 ≤ B_t :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hv.le _)) (norm_nonneg _)
  have hY := young_p_absorb hp1 hA_nn hB_nn (mul_pos hβ hC1) (A := A_t) (B := B_t)
  have hAB : ((n : ℝ) * η_v ^ (n - 1) * v_v ^ (-β)) *
      (C₂ * ‖g_u‖ ^ (p - 1) * ‖g_η‖) ≤ p * A_t ^ (p - 1) * B_t := by
    have hAp : A_t ^ (p - 1) = (η_v ^ ((n : ℝ) / p)) ^ (p - 1) *
        v_v ^ ((-β - 1) * (p - 1) / p) * ‖g_u‖ ^ (p - 1) := by
      dsimp only [A_t]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hη0 _) (Real.rpow_nonneg hv.le _))
          (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hη0 _) (Real.rpow_nonneg hv.le _),
        ← Real.rpow_mul hv.le]
      congr 3; ring
    have hv_eq : v_v ^ ((-β - 1) * (p - 1) / p) * v_v ^ ((p - 1 - β) / p) = v_v ^ (-β) := by
      rw [← Real.rpow_add hv]; congr 1; field_simp [hp0.ne']; ring
    have hprod : p * A_t ^ (p - 1) * B_t =
        ((n : ℝ) * (η_v ^ ((n : ℝ) / p)) ^ (p - 1) * v_v ^ (-β)) *
          (C₂ * ‖g_u‖ ^ (p - 1) * ‖g_η‖) := by
      rw [hAp]; dsimp only [B_t]
      calc p * ((η_v ^ ((n : ℝ) / p)) ^ (p - 1) * v_v ^ ((-β - 1) * (p - 1) / p) *
              ‖g_u‖ ^ (p - 1)) * ((C₂ * (n : ℝ) / p) * v_v ^ ((p - 1 - β) / p) * ‖g_η‖)
          = (n : ℝ) * (η_v ^ ((n : ℝ) / p)) ^ (p - 1) *
              (v_v ^ ((-β - 1) * (p - 1) / p) * v_v ^ ((p - 1 - β) / p)) *
              (C₂ * ‖g_u‖ ^ (p - 1) * ‖g_η‖) := by field_simp [hp0.ne']
        _ = ((n : ℝ) * (η_v ^ ((n : ℝ) / p)) ^ (p - 1) * v_v ^ (-β)) *
              (C₂ * ‖g_u‖ ^ (p - 1) * ‖g_η‖) := by rw [hv_eq]
    rw [hprod]
    gcongr
  have hApow : A_t ^ p = η_v ^ n * v_v ^ (-β - 1) * ‖g_u‖ ^ p := by
    dsimp only [A_t]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hη0 _) (Real.rpow_nonneg hv.le _))
        (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hη0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hη0, ← Real.rpow_mul hv.le,
      div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
  have hBpow : B_t ^ p = (C₂ * (n : ℝ) / p) ^ p * (v_v ^ (p - 1 - β) * ‖g_η‖ ^ p) := by
    dsimp only [B_t]
    rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hv.le _)) (norm_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hv.le, div_mul_cancel₀ _ hp0.ne']
    ring
  rw [hApow, hBpow] at hY
  linarith

private lemma qe_negPow_caccioppoli_integrable {p ε β : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hβ : 0 < β)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {ρ₂ : ℝ}
    (huV_lp : MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball y ρ₂)))
    (hguV_lp : MemLp gu (ENNReal.ofReal p) (volume.restrict (Metric.ball y ρ₂)))
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ₂), 0 ≤ u x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    let n := Nat.ceil p
    IntegrableOn (fun x ↦ η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p)
      (Metric.ball y ρ₂) volume ∧
    IntegrableOn (fun x ↦ (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p)
      (Metric.ball y ρ₂) volume := by
  intro n
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hη_cd1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd1.continuous_fderiv one_ne_zero)
  have huV_m : AEStronglyMeasurable u (volume.restrict (Metric.ball y ρ₂)) :=
    huV_lp.aestronglyMeasurable
  have hvV_m : AEStronglyMeasurable (fun x ↦ u x + ε) (volume.restrict (Metric.ball y ρ₂)) :=
    huV_m.add aestronglyMeasurable_const
  have hgu_int : IntegrableOn (fun x ↦ ‖gu x‖ ^ p) (Metric.ball y ρ₂) volume := by
    change Integrable _ (volume.restrict (Metric.ball y ρ₂))
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hguV_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun x ↦ η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p)
        (volume.restrict (Metric.ball y ρ₂)) :=
      (((hη_cd1.continuous.pow n).aestronglyMeasurable.restrict).mul
        (hvV_m.aemeasurable.pow_const _).aestronglyMeasurable).mul
        hgu_int.aestronglyMeasurable
    refine (hgu_int.const_mul (ε ^ (-β - 1))).mono' hmeas ?_
    filter_upwards [hu_nn] with x hux
    have hv_lo : ε ≤ u x + ε := by linarith
    have hv_pos : 0 < u x + ε := hε.trans_le hv_lo
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
      (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (norm_nonneg _) p))]
    calc η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p
        ≤ 1 * ε ^ (-β - 1) * ‖gu x‖ ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
            (Real.rpow_le_rpow_of_nonpos hε hv_lo (by linarith))
            (Real.rpow_nonneg hv_pos.le _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) p)
      _ = ε ^ (-β - 1) * ‖gu x‖ ^ p := by ring
  · have : IsFiniteMeasure (volume.restrict (Metric.ball y ρ₂)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hvV_lp : MemLp (fun x ↦ u x + ε) (ENNReal.ofReal p) (volume.restrict (Metric.ball y ρ₂)) :=
      huV_lp.add (memLp_const ε)
    have hv_p_int : IntegrableOn (fun x ↦ ‖u x + ε‖ ^ p) (Metric.ball y ρ₂) volume := by
      change Integrable _ (volume.restrict (Metric.ball y ρ₂))
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hvV_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    obtain ⟨M₁, hM₁⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
    set M_grad : ℝ := (max M₁ 0) ^ p
    have hMg_nn : 0 ≤ M_grad := Real.rpow_nonneg (le_max_right M₁ 0) p
    set C_max : ℝ := max (ε ^ (p - 1 - β)) 1
    have hCm_nn : 0 ≤ C_max := zero_le_one.trans (le_max_right _ _)
    have hmeas : AEStronglyMeasurable (fun x ↦ (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p)
        (volume.restrict (Metric.ball y ρ₂)) :=
      ((hvV_m.aemeasurable.pow_const _).aestronglyMeasurable.mul
        ((Real.continuous_rpow_const hp0.le).comp hgη_cont.norm).aestronglyMeasurable.restrict)
    refine (((integrableOn_const (C := C_max) measure_ball_lt_top.ne).add hv_p_int).const_mul
      M_grad).mono' hmeas ?_
    filter_upwards [hu_nn] with x hux
    have hv_lo : ε ≤ u x + ε := by linarith
    have hv_pos : 0 < u x + ε := hε.trans_le hv_lo
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    have hv_dom : (u x + ε) ^ (p - 1 - β) ≤ C_max + ‖u x + ε‖ ^ p := by
      rw [Real.norm_of_nonneg hv_pos.le]
      exact rpow_le_max_add_rpow hp0 hε hv_lo (by linarith)
    have hg_dom : ‖gradient η x‖ ^ p ≤ M_grad :=
      Real.rpow_le_rpow (norm_nonneg _) ((hM₁ x).trans (le_max_left M₁ 0)) hp0.le
    calc (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p
        ≤ (C_max + ‖u x + ε‖ ^ p) * M_grad :=
          mul_le_mul hv_dom hg_dom (Real.rpow_nonneg (norm_nonneg _) p) (by positivity)
      _ = M_grad * (C_max + ‖u x + ε‖ ^ p) := mul_comm _ _

private lemma qe_negPow_caccioppoli_const {p C₁ C₂ β : ℝ} (hp1 : 1 < p) (hC1 : 0 < C₁)
    (hβ : 0 < β) (n : ℕ) :
    (2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p / ((β * C₁) / 2) =
      2 ^ p * (p - 1) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p / (C₁ ^ p * β ^ p) := by
  rw [Real.div_rpow (by positivity) (mul_pos hβ hC1).le,
    Real.mul_rpow zero_le_two (sub_pos.mpr hp1).le,
    Real.mul_rpow hβ.le hC1.le]
  have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
  have hβp : β ^ (p - 1) * β = β ^ p := by
    rw [← Real.rpow_add_one hβ.ne']; congr 1; ring
  have hC1p : C₁ ^ (p - 1) * C₁ = C₁ ^ p := by
    rw [← Real.rpow_add_one hC1.ne']; congr 1; ring
  field_simp [hβ.ne', hC1.ne', (Real.rpow_pos_of_pos hβ (p - 1)).ne',
    (Real.rpow_pos_of_pos hC1 (p - 1)).ne']
  rw [← h2p, ← hβp, ← hC1p]; ring

/-- Negative-power Caccioppoli estimate for a nonnegative weak quasilinear supersolution
`-div A(x, u, ∇u) ≥ 0` on `Ω`: for every `β > 0`, `ε > 0`, and smooth cutoff
`η ∈ C_c^∞(B(y, ρ₂); [0, 1])`,
`∫_{B(y, ρ₂)} η^n (u + ε)^{-β - 1} |∇u|^p ≤ C ∫_{B(y, ρ₂)} (u + ε)^{p - 1 - β} |∇η|^p`. -/
theorem qe_negPow_caccioppoli {p C₁ C₂ : ℝ} (hp1 : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgu : HasWeakGradLoc p Ω u gu) (hsol : IsWeakQuasilinearSupersol p Ω A 0 u)
    {y : EuclideanSpace ℝ (Fin N)} {ρ₂ ε β : ℝ} (_hρ₂ : 0 < ρ₂) (hε : 0 < ε) (hβ : 0 < β)
    (hcbΩ : Metric.closedBall y ρ₂ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ₂), 0 ≤ u x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηB : tsupport η ⊆ Metric.ball y ρ₂) :
    let n := Nat.ceil p
    ∫ x in Metric.ball y ρ₂, η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p ∂volume ≤
      (2 ^ p * (p - 1) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p / (C₁ ^ p * β ^ p)) *
        ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume := by
  intro n
  have hC1 : 0 < C₁ := hAp.1
  have hC2 : 0 < C₂ := hAp.2.1
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := hp1.trans_le (Nat.le_ceil p)
    have : 1 < n := by exact_mod_cast this
    omega
  have hn_ne : n ≠ 0 := by omega
  let V : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y ρ₂, Metric.isOpen_ball⟩
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isCompact_closedBall y ρ₂).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    closure_ball_subset_closedBall.trans hcbΩ
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hp_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨W, hWv, hWg⟩ := hgu.exists_w1p hVc hVO
  let ηn_tf : 𝓓(V, ℝ) :=
    ⟨fun x ↦ η x ^ n, hη.pow n, hasCompactSupport_pow_of_ne_zero hηc hn_ne,
      (tsupport_pow_le hn_ne).trans hηB⟩
  let L_nn : ℝ≥0 := ⟨β * ε ^ (-β - 1), by positivity⟩
  have hL : ∀ t, ‖deriv (negPowTest 0 ε β) t‖₊ ≤ L_nn := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_deriv_negPowTest_le hε hβ t
  let w_test : TauCeti.W1p0 volume V (ENNReal.ofReal p) :=
    ⟨TauCeti.W1p.testFunctionSMulComp hp_top ηn_tf (contDiff_negPowTest hε) hL W,
      TauCeti.W1p.testFunctionSMulComp_mem_w1p0Submodule hp_top ηn_tf
        (contDiff_negPowTest hε) hL W⟩
  have hw0 : 0 ≤ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
      TauCeti.W1p.value (w_test : TauCeti.W1p volume V (ENNReal.ofReal p)) := by
    filter_upwards [TauCeti.W1p.value_testFunctionSMulComp_ae hp_top ηn_tf
      (contDiff_negPowTest hε) hL W] with x hx
    rw [hx]
    exact mul_nonneg (pow_nonneg (hη01 x).1 n) (negPowTest_pos hε hβ _).le
  obtain ⟨gu', hgu', hsup⟩ := hsol.integral_nonneg_of_w1p0 hAc hAp hVc hVO w_test hw0
  have hgu_eq : gu =ᵐ[volume.restrict (Metric.ball y ρ₂)] gu' :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVO) (hgu.ae_eq hgu')
  have hsup_gu : 0 ≤ ∫ x in Metric.ball y ρ₂,
      ⟪A x (u x) (gu x),
        TauCeti.W1p.gradient (w_test : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume := by
    refine hsup.trans_eq (integral_congr_ae ?_)
    filter_upwards [hgu_eq] with x hx
    rw [hx]
  have hη_cd1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hpt : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ₂),
      ⟪A x (u x) (gu x),
        TauCeti.W1p.gradient (w_test : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ≤
      -((β * C₁) / 2) * (η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p) +
        (2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p *
          ((u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p) := by
    filter_upwards [TauCeti.W1p.gradient_testFunctionSMulComp_ae hp_top ηn_tf
      (contDiff_negPowTest hε) hL W, hWv, hWg, hu_nn, ae_restrict_of_ae hAp.2.2.2]
      with x hgw hxv hxg hux hAp_x
    have hv_pos : 0 < u x + ε := by linarith
    have hgradηn : gradient (ηn_tf : EuclideanSpace ℝ (Fin N) → ℝ) x =
        ((n : ℝ) * η x ^ (n - 1)) • gradient η x :=
      gradient_pow_apply hη_cd1 n x
    have hsplit : ⟪A x (u x) (gu x),
        TauCeti.W1p.gradient (w_test : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ =
        -(β * η x ^ n * (u x + ε) ^ (-β - 1)) * ⟪gu x, A x (u x) (gu x)⟫_ℝ +
          ((n : ℝ) * η x ^ (n - 1) * (u x + ε) ^ (-β)) * ⟪A x (u x) (gu x), gradient η x⟫_ℝ := by
      rw [hgw, hxv, hxg, negPowTest_eq_of_ge hux, deriv_negPowTest_eq_of_ge hε hux,
        sub_zero, hgradηn, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_comm (A x (u x) (gu x)) (gu x)]
      have hηn_x : ηn_tf x = η x ^ n := rfl
      rw [hηn_x, real_inner_smul_right]
      ring
    rw [hsplit]
    exact qe_negPow_caccioppoli_pointwise hp1 hC1 hC2 hβ (hη01 x).1 (hη01 x).2 hv_pos
      (hAp_x (u x) (gu x)).1 (hAp_x (u x) (gu x)).2
  have ⟨huV_lp, hguV_lp⟩ := hgu.memLp_ball hcbΩ
  have hgφ_int : IntegrableOn (fun x ↦ ⟪A x (u x) (gu x),
      TauCeti.W1p.gradient (w_test : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ)
      (Metric.ball y ρ₂) volume :=
    hAp.integrable_inner_comp hAc huV_lp.aestronglyMeasurable hguV_lp (Lp.memLp _)
  obtain ⟨hLHS_int, hRHS_int⟩ := qe_negPow_caccioppoli_integrable hp1 hε hβ
    huV_lp hguV_lp hu_nn hη hηc hη01
  have hA_int := hLHS_int.const_mul (-((β * C₁) / 2))
  have hB_int := hRHS_int.const_mul
    ((2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p)
  have hint_le : ∫ x in Metric.ball y ρ₂, ⟪A x (u x) (gu x),
        TauCeti.W1p.gradient (w_test : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume ≤
      ∫ x in Metric.ball y ρ₂,
        ((fun z ↦ -((β * C₁) / 2) * (η z ^ ⌈p⌉₊ * (u z + ε) ^ (-β - 1) * ‖gu z‖ ^ p)) +
          (fun z ↦ (2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p *
            ((u z + ε) ^ (p - 1 - β) * ‖gradient η z‖ ^ p))) x ∂volume :=
    integral_mono_ae hgφ_int (hA_int.add hB_int) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hA_int hB_int, integral_const_mul, integral_const_mul] at hint_le
  have hfinal : ((β * C₁) / 2) *
      ∫ x in Metric.ball y ρ₂, η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p ∂volume ≤
      (2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p *
        ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume := by
    linarith
  calc ∫ x in Metric.ball y ρ₂, η x ^ n * (u x + ε) ^ (-β - 1) * ‖gu x‖ ^ p ∂volume
      ≤ ((2 * (p - 1) / (β * C₁)) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p *
          ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume) /
          ((β * C₁) / 2) := (le_div_iff₀' (by positivity)).mpr hfinal
    _ = (2 ^ p * (p - 1) ^ (p - 1) * (C₂ * (n : ℝ) / p) ^ p / (C₁ ^ p * β ^ p)) *
          ∫ x in Metric.ball y ρ₂, (u x + ε) ^ (p - 1 - β) * ‖gradient η x‖ ^ p ∂volume := by
        rw [← qe_negPow_caccioppoli_const hp1 hC1 hβ n]; ring

end QuasilinearCaccioppoli

end PDE
