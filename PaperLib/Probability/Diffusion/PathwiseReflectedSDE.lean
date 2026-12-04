module

public import PaperLib.Topology.ConstrainedRoughPaths.TwoBarrierSkorokhod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.Diffusion.AdditiveNoise
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Pathwise Two-Barrier Reflected Additive-Noise SDEs

This module develops deterministic pathwise well-posedness, quantitative Grönwall stability,
Stieltjes boundary-support integrals, and filtration adaptedness for one-dimensional additive-noise
Skorokhod reflected integral equations on a nondegenerate compact interval $[\alpha, \beta]$
($\alpha < \beta$) over $\mathbb{R}_{\ge 0}$:
$$Z_t = z_0 + \int_0^t b(Z_s)\,\mathrm{d}s + (w_t - w_0) + \ell^+_t - \ell^-_t, \qquad
  Z_t \in [\alpha, \beta],$$
driven by a continuous trajectory $w : \mathbb{R}_{\ge 0} \to \mathbb{R}$, initial pre-jump state
$z_0 \in \mathbb{R}$, and a drift $b : \mathbb{R} \to \mathbb{R}$ that is Lipschitz on
$[\alpha, \beta]$.

1. **Predicate and fixed-point characterization** (`ProbabilityTheory.SolvesPathwiseTwoBarrierSDE`,
   `ProbabilityTheory.solvesPathwiseTwoBarrierSDE_iff_eq_twoBarrierReflect`,
   `ProbabilityTheory.solvesPathwiseTwoBarrierSDE_clamp`): characterization via
   `RoughPath.twoBarrierReflect`, confinement $Z_t \in [\alpha, \beta]$, initial clamping
   $Z_0 = \min(\beta, \max(\alpha, z_0))$, and invariance under clamping $b$ to $[\alpha, \beta]$.
2. **Quantitative Grönwall stability and uniqueness**
   (`ProbabilityTheory.abs_sub_le_of_solvesPathwiseTwoBarrierSDE_of_bound`,
   `ProbabilityTheory.abs_sub_le_of_solvesPathwiseTwoBarrierSDE`,
   `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE.unique`): stability bound
   $\lvert Z_1(t) - Z_2(t) \rvert \le 2 e^{2 K t}(\lvert z_1 - z_2 \rvert + \Delta)$ and full
   uniqueness of $(Z, \ell^+, \ell^-)$.
3. **Picard iteration, existence, $C^1$ corollaries, and Stieltjes regulators**
   (`ProbabilityTheory.picardTwoBarrierSDE`, `ProbabilityTheory.pathwiseTwoBarrierSDESolution`,
   `ProbabilityTheory.pathwiseTwoBarrierRegPos`, `ProbabilityTheory.pathwiseTwoBarrierRegNeg`,
   `ProbabilityTheory.abs_picardTwoBarrierSDE_succ_sub_le`,
   `ProbabilityTheory.existsUnique_solvesPathwiseTwoBarrierSDE`,
   `ProbabilityTheory.pathwiseTwoBarrierStieltjesPos`,
   `ProbabilityTheory.pathwiseTwoBarrierStieltjesNeg`): factorial contraction
   $C_T (2 K t)^n / n!$, global existence/uniqueness for Lipschitz and $C^1$ drifts, and
   Stieltjes boundary-support integral identities.
4. **Filtration adaptedness and non-vacuity witnesses**
   (`ProbabilityTheory.stronglyAdapted_pathwiseTwoBarrierSDESolution`,
   `ProbabilityTheory.stronglyAdapted_pathwiseTwoBarrierRegPos`,
   `ProbabilityTheory.stronglyAdapted_pathwiseTwoBarrierRegNeg`,
   `ProbabilityTheory.pathwiseTwoBarrierSDESolution_zero_drift`,
   `ProbabilityTheory.solvesPathwiseTwoBarrierSDE_linear_drift_witness`,
   `ProbabilityTheory.not_solvesPathwiseTwoBarrierSDE_const_id`).

## Main declarations

* `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE`: predicate for pathwise two-barrier reflected
  additive-noise SDE solutions $(Z, \ell^+, \ell^-)$ on $[\alpha, \beta]$.
* `ProbabilityTheory.solvesPathwiseTwoBarrierSDE_iff_eq_twoBarrierReflect`: equivalence with the
  global Skorokhod operators `RoughPath.twoBarrierReflect`, `twoBarrierRegPos`, and
  `twoBarrierRegNeg`.
* `ProbabilityTheory.abs_sub_le_of_solvesPathwiseTwoBarrierSDE`,
  `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE.unique`: Grönwall stability and uniqueness.
* `ProbabilityTheory.picardTwoBarrierSDE`, `ProbabilityTheory.pathwiseTwoBarrierSDESolution`,
  `ProbabilityTheory.pathwiseTwoBarrierRegPos`, `ProbabilityTheory.pathwiseTwoBarrierRegNeg`,
  `ProbabilityTheory.existsUnique_solvesPathwiseTwoBarrierSDE`: Picard scheme and global
  well-posedness.
* `ProbabilityTheory.pathwiseTwoBarrierStieltjesPos`,
  `ProbabilityTheory.pathwiseTwoBarrierStieltjesNeg`,
  `ProbabilityTheory.setIntegral_comp_pathwiseTwoBarrierReflect_pos`,
  `ProbabilityTheory.setIntegral_comp_pathwiseTwoBarrierReflect_neg`: Stieltjes regulator measures
  and boundary-support integral identities.
* `ProbabilityTheory.stronglyAdapted_pathwiseTwoBarrierSDESolution`,
  `ProbabilityTheory.stronglyAdapted_pathwiseTwoBarrierRegPos`,
  `ProbabilityTheory.stronglyAdapted_pathwiseTwoBarrierRegNeg`:
  strong $(\mathcal{F}_t)$-adaptedness.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real RoughPath
open scoped NNReal ENNReal Topology

section Definition

private noncomputable def drivingDriftNoise (b : ℝ → ℝ) (z₀ : ℝ) (w Z : ℝ≥0 → ℝ)
    (t : ℝ≥0) : ℝ :=
  z₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Z s.toNNReal)) + (w t - w 0)

private lemma continuous_drivingDriftNoise {α β : ℝ} {b : ℝ → ℝ} {w Z : ℝ≥0 → ℝ}
    (z₀ : ℝ) (hb : ContinuousOn b (Icc α β)) (hw : Continuous w) (hZ : Continuous Z)
    (hZ_mem : ∀ t : ℝ≥0, Z t ∈ Icc α β) : Continuous (drivingDriftNoise b z₀ w Z) := by
  have hcomp : Continuous (fun s : ℝ ↦ b (Z s.toNNReal)) :=
    hb.comp_continuous (hZ.comp continuous_real_toNNReal) fun s ↦ hZ_mem s.toNNReal
  have hprim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, b (Z s.toNNReal)) :=
    intervalIntegral.continuous_primitive (fun a c ↦ hcomp.intervalIntegrable a c) 0
  exact (continuous_const.add (hprim.comp NNReal.continuous_coe)).add (hw.sub continuous_const)

private lemma intervalIntegrable_comp {α β : ℝ} {b : ℝ → ℝ} {Z : ℝ≥0 → ℝ}
    (hb : ContinuousOn b (Icc α β)) (hZ : Continuous Z) (hZ_mem : ∀ t : ℝ≥0, Z t ∈ Icc α β)
    (a c : ℝ) : IntervalIntegrable (fun s : ℝ ↦ b (Z s.toNNReal)) volume a c :=
  (hb.comp_continuous (hZ.comp continuous_real_toNNReal)
    fun s ↦ hZ_mem s.toNNReal).intervalIntegrable a c

private lemma drivingDriftNoise_sub_eq_integral {α β : ℝ} {b : ℝ → ℝ} {w Z₁ Z₂ : ℝ≥0 → ℝ}
    (z₀ : ℝ) (hb : ContinuousOn b (Icc α β)) (hZ₁ : Continuous Z₁) (hZ₂ : Continuous Z₂)
    (h₁ : ∀ t, Z₁ t ∈ Icc α β) (h₂ : ∀ t, Z₂ t ∈ Icc α β) (s : ℝ≥0) :
    drivingDriftNoise b z₀ w Z₁ s - drivingDriftNoise b z₀ w Z₂ s =
      ∫ r in (0 : ℝ)..(s : ℝ), (b (Z₁ r.toNNReal) - b (Z₂ r.toNNReal)) := by
  have hi₁ := intervalIntegrable_comp hb hZ₁ h₁ 0 (s : ℝ)
  have hi₂ := intervalIntegrable_comp hb hZ₂ h₂ 0 (s : ℝ)
  rw [show drivingDriftNoise b z₀ w Z₁ s - drivingDriftNoise b z₀ w Z₂ s =
      (∫ r in (0 : ℝ)..(s : ℝ), b (Z₁ r.toNNReal)) -
        ∫ r in (0 : ℝ)..(s : ℝ), b (Z₂ r.toNNReal) by dsimp [drivingDriftNoise]; ring,
    ← intervalIntegral.integral_sub hi₁ hi₂]

/-- A triple $(Z, \ell^+, \ell^-)$ solves the pathwise two-barrier Skorokhod reflected
additive-noise SDE on $[\alpha, \beta]$ with drift $b$, initial pre-jump state $z_0$, and driving
path $w$ if $Z, \ell^+, \ell^-$ are continuous on $\mathbb{R}_{\ge 0}$ and solve the two-barrier
Skorokhod problem on $[\alpha, \beta]$ over $[0, T]$ for every $T \ge 0$ driven by
$t \mapsto z_0 + \int_0^t b(Z_s)\,\mathrm{d}s + (w_t - w_0)$. -/
def SolvesPathwiseTwoBarrierSDE (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ)
    (w Z ℓPos ℓNeg : ℝ≥0 → ℝ) : Prop :=
  Continuous Z ∧ Continuous ℓPos ∧ Continuous ℓNeg ∧
    ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
      (fun t : ℝ ↦ z₀ + (∫ s in (0 : ℝ)..t, b (Z s.toNNReal)) + (w t.toNNReal - w 0))
      (fun t ↦ Z t.toNNReal) (fun t ↦ ℓPos t.toNNReal) (fun t ↦ ℓNeg t.toNNReal) α β 0 T

/-- Definitional equation unfolding `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE`. -/
lemma solvesPathwiseTwoBarrierSDE_def (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ)
    (w Z ℓPos ℓNeg : ℝ≥0 → ℝ) :
    SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg =
      (Continuous Z ∧ Continuous ℓPos ∧ Continuous ℓNeg ∧
        ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
          (fun t : ℝ ↦ z₀ + (∫ s in (0 : ℝ)..t, b (Z s.toNNReal)) + (w t.toNNReal - w 0))
          (fun t ↦ Z t.toNNReal) (fun t ↦ ℓPos t.toNNReal)
          (fun t ↦ ℓNeg t.toNNReal) α β 0 T) := by rfl

/-- Logical characterization of `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE`. -/
@[simp, grind =]
lemma solvesPathwiseTwoBarrierSDE_iff {α β : ℝ} {b : ℝ → ℝ} {z₀ : ℝ}
    {w Z ℓPos ℓNeg : ℝ≥0 → ℝ} :
    SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg ↔
      Continuous Z ∧ Continuous ℓPos ∧ Continuous ℓNeg ∧
        ∀ T : ℝ≥0, RoughPath.IsTwoBarrierSkorokhodOn
          (fun t : ℝ ↦ z₀ + (∫ s in (0 : ℝ)..t, b (Z s.toNNReal)) + (w t.toNNReal - w 0))
          (fun t ↦ Z t.toNNReal) (fun t ↦ ℓPos t.toNNReal)
          (fun t ↦ ℓNeg t.toNNReal) α β 0 T := by
  rw [solvesPathwiseTwoBarrierSDE_def]

namespace SolvesPathwiseTwoBarrierSDE

variable {α β : ℝ} {b : ℝ → ℝ} {z₀ : ℝ} {w Z ℓPos ℓNeg : ℝ≥0 → ℝ}

/-- Sample-path continuity of the reflected trajectory $Z$. -/
protected lemma continuous (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Continuous Z := (solvesPathwiseTwoBarrierSDE_iff.mp h).1

/-- Sample-path continuity of the lower boundary regulator $\ell^+$. -/
protected lemma continuous_ℓPos (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Continuous ℓPos := (solvesPathwiseTwoBarrierSDE_iff.mp h).2.1

/-- Sample-path continuity of the upper boundary regulator $\ell^-$. -/
protected lemma continuous_ℓNeg (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Continuous ℓNeg := (solvesPathwiseTwoBarrierSDE_iff.mp h).2.2.1

/-- Underlying compact-horizon two-barrier Skorokhod problem on $[0, T]$. -/
protected lemma isTwoBarrierSkorokhodOn (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg)
    (T : ℝ≥0) :
    RoughPath.IsTwoBarrierSkorokhodOn
      (fun t : ℝ ↦ z₀ + (∫ s in (0 : ℝ)..t, b (Z s.toNNReal)) + (w t.toNNReal - w 0))
      (fun t ↦ Z t.toNNReal) (fun t ↦ ℓPos t.toNNReal)
      (fun t ↦ ℓNeg t.toNNReal) α β 0 T := (solvesPathwiseTwoBarrierSDE_iff.mp h).2.2.2 T

/-- Pointwise reflected integral equation at every $t \in \mathbb{R}_{\ge 0}$. -/
protected lemma eq_at (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) (t : ℝ≥0) :
    Z t = z₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Z s.toNNReal)) + (w t - w 0) +
      ℓPos t - ℓNeg t := by
  simpa using (h.isTwoBarrierSkorokhodOn t).1 (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩

/-- State-space confinement $Z_t \in [\alpha, \beta]$ for all $t \in \mathbb{R}_{\ge 0}$. -/
protected lemma mem_Icc (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) (t : ℝ≥0) :
    Z t ∈ Icc α β := by
  simpa using (h.isTwoBarrierSkorokhodOn t).2.1 (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩

/-- Instantaneous lower boundary regulator value at $t = 0$. -/
protected lemma ℓPos_zero (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    ℓPos 0 = max 0 (α - z₀) := by simpa using (h.isTwoBarrierSkorokhodOn 0).2.2.1

/-- Instantaneous upper boundary regulator value at $t = 0$. -/
protected lemma ℓNeg_zero (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    ℓNeg 0 = max 0 (z₀ - β) := by simpa using (h.isTwoBarrierSkorokhodOn 0).2.2.2.1

/-- Initial reflected state $Z_0 = \min(\beta, \max(\alpha, z_0))$. -/
protected lemma apply_zero (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Z 0 = min β (max α z₀) := by
  simpa using (h.isTwoBarrierSkorokhodOn 0).z_left_eq
    ((h.mem_Icc 0).1.trans (h.mem_Icc 0).2) le_rfl

/-- Monotonicity of the lower boundary regulator $\ell^+$ on $\mathbb{R}_{\ge 0}$. -/
protected lemma monotone_ℓPos (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Monotone ℓPos := fun s t hst ↦ by
  simpa using (h.isTwoBarrierSkorokhodOn t).2.2.2.2.1
    ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩ ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.mpr hst)

/-- Monotonicity of the upper boundary regulator $\ell^-$ on $\mathbb{R}_{\ge 0}$. -/
protected lemma monotone_ℓNeg (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Monotone ℓNeg := fun s t hst ↦ by
  simpa using (h.isTwoBarrierSkorokhodOn t).2.2.2.2.2.1
    ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩ ⟨t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.mpr hst)

/-- Congruence of `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE` under equality on
$[\alpha, \beta]$ for $b$ and pointwise equality for $w, Z, \ell^+, \ell^-$. -/
lemma congr {b' : ℝ → ℝ} {w' Z' ℓPos' ℓNeg' : ℝ≥0 → ℝ}
    (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg)
    (hb : EqOn b b' (Icc α β)) (hw : ∀ t, w t = w' t)
    (hZ : ∀ t, Z t = Z' t) (hPos : ∀ t, ℓPos t = ℓPos' t) (hNeg : ∀ t, ℓNeg t = ℓNeg' t) :
    SolvesPathwiseTwoBarrierSDE α β b' z₀ w' Z' ℓPos' ℓNeg' := by
  have hw_eq : w = w' := funext hw
  have hZ_eq : Z = Z' := funext hZ
  have hPos_eq : ℓPos = ℓPos' := funext hPos
  have hNeg_eq : ℓNeg = ℓNeg' := funext hNeg
  subst hw_eq hZ_eq hPos_eq hNeg_eq
  refine solvesPathwiseTwoBarrierSDE_iff.mpr
    ⟨h.continuous, h.continuous_ℓPos, h.continuous_ℓNeg, fun T ↦ ?_⟩
  rcases h.isTwoBarrierSkorokhodOn T with ⟨heq, hmem, hp0, hn0, hmp, hmn, hfp, hfn⟩
  have hint_eq : ∀ t : ℝ,
      ∫ s in (0 : ℝ)..t, b (Z s.toNNReal) = ∫ s in (0 : ℝ)..t, b' (Z s.toNNReal) := fun t ↦
    intervalIntegral.integral_congr fun s _ ↦ hb (h.mem_Icc s.toNNReal)
  refine ⟨fun t ht ↦ ?_, hmem, ?_, ?_, hmp, hmn, hfp, hfn⟩
  · simpa [hint_eq t] using heq t ht
  · simpa [hint_eq 0] using hp0
  · simpa [hint_eq 0] using hn0

private lemma isTwoBarrierSkorokhodOn_drivingDriftNoise
    (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) (T : ℝ≥0) :
    RoughPath.IsTwoBarrierSkorokhodOn (fun s ↦ drivingDriftNoise b z₀ w Z s.toNNReal)
      (fun s ↦ Z s.toNNReal) (fun s ↦ ℓPos s.toNNReal) (fun s ↦ ℓNeg s.toNNReal) α β 0 T := by
  rcases h.isTwoBarrierSkorokhodOn T with ⟨heq0, hmem0, hp0, hn0, hmp, hmn, hfp, hfn⟩
  refine ⟨fun s hs ↦ ?_, hmem0, ?_, ?_, hmp, hmn, hfp, hfn⟩
  · simpa [drivingDriftNoise, Real.coe_toNNReal s hs.1] using heq0 s hs
  · simpa [drivingDriftNoise] using hp0
  · simpa [drivingDriftNoise] using hn0

/-- Identification of $Z$ with `RoughPath.twoBarrierReflect` applied to the driving
drift-plus-noise path. -/
protected lemma eq_twoBarrierReflect (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg)
    (hαβ : α < β) (hb : ContinuousOn b (Icc α β)) (hw : Continuous w) (t : ℝ≥0) :
    Z t = RoughPath.twoBarrierReflect α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0)) t := by
  have hD := continuous_drivingDriftNoise z₀ hb hw h.continuous h.mem_Icc
  have hD' : Continuous
      (fun u : ℝ≥0 ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0)) := hD
  rw [twoBarrierReflect_eq_twoBarrierReflectOn hαβ hD' (le_rfl : t ≤ t)]
  simpa [drivingDriftNoise] using
    (h.isTwoBarrierSkorokhodOn_drivingDriftNoise t).eq_twoBarrierReflectOn hαβ
      (hD.comp continuous_real_toNNReal).continuousOn
      (h.continuous_ℓPos.comp continuous_real_toNNReal).continuousOn
      (h.continuous_ℓNeg.comp continuous_real_toNNReal).continuousOn ⟨t.coe_nonneg, le_rfl⟩

/-- Identification of $\ell^+$ with `RoughPath.twoBarrierRegPos` applied to the driving
drift-plus-noise path. -/
protected lemma eq_twoBarrierRegPos (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg)
    (hαβ : α < β) (hb : ContinuousOn b (Icc α β)) (hw : Continuous w) (t : ℝ≥0) :
    ℓPos t = RoughPath.twoBarrierRegPos α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0)) t := by
  have hD := continuous_drivingDriftNoise z₀ hb hw h.continuous h.mem_Icc
  have hD' : Continuous
      (fun u : ℝ≥0 ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0)) := hD
  rw [twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hD' (le_rfl : t ≤ t)]
  simpa [drivingDriftNoise] using
    (h.isTwoBarrierSkorokhodOn_drivingDriftNoise t).eq_twoBarrierRegPosOn hαβ
      (hD.comp continuous_real_toNNReal).continuousOn
      (h.continuous_ℓPos.comp continuous_real_toNNReal).continuousOn
      (h.continuous_ℓNeg.comp continuous_real_toNNReal).continuousOn ⟨t.coe_nonneg, le_rfl⟩

/-- Identification of $\ell^-$ with `RoughPath.twoBarrierRegNeg` applied to the driving
drift-plus-noise path. -/
protected lemma eq_twoBarrierRegNeg (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg)
    (hαβ : α < β) (hb : ContinuousOn b (Icc α β)) (hw : Continuous w) (t : ℝ≥0) :
    ℓNeg t = RoughPath.twoBarrierRegNeg α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0)) t := by
  have hD := continuous_drivingDriftNoise z₀ hb hw h.continuous h.mem_Icc
  have hD' : Continuous
      (fun u : ℝ≥0 ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0)) := hD
  rw [twoBarrierRegNeg_eq_twoBarrierRegNegOn hαβ hD' (le_rfl : t ≤ t)]
  simpa [drivingDriftNoise] using
    (h.isTwoBarrierSkorokhodOn_drivingDriftNoise t).eq_twoBarrierRegNegOn hαβ
      (hD.comp continuous_real_toNNReal).continuousOn
      (h.continuous_ℓPos.comp continuous_real_toNNReal).continuousOn
      (h.continuous_ℓNeg.comp continuous_real_toNNReal).continuousOn ⟨t.coe_nonneg, le_rfl⟩

end SolvesPathwiseTwoBarrierSDE

/-- Invariance under clamping the drift $b$ to $[\alpha, \beta]$ via
`b ∘ fun y ↦ (Set.projIcc α β hαβ.le y : ℝ)`. -/
theorem solvesPathwiseTwoBarrierSDE_clamp {α β : ℝ} (hαβ : α < β) (b : ℝ → ℝ) (z₀ : ℝ)
    (w Z ℓPos ℓNeg : ℝ≥0 → ℝ) :
    SolvesPathwiseTwoBarrierSDE α β
        (fun y ↦ b (Set.projIcc α β hαβ.le y : ℝ)) z₀ w Z ℓPos ℓNeg ↔
      SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg := by
  have heq : EqOn (fun y ↦ b (Set.projIcc α β hαβ.le y : ℝ)) b (Icc α β) := fun y hy ↦ by
    dsimp only; rw [Set.projIcc_of_mem hαβ.le hy]
  exact ⟨fun h ↦ h.congr heq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    fun h ↦ h.congr heq.symm (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Fixed-point characterization of `ProbabilityTheory.SolvesPathwiseTwoBarrierSDE` via the
half-line Skorokhod operators `RoughPath.twoBarrierReflect`, `twoBarrierRegPos`, and
`twoBarrierRegNeg`. -/
theorem solvesPathwiseTwoBarrierSDE_iff_eq_twoBarrierReflect {α β : ℝ} (hαβ : α < β)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Icc α β)) (z₀ : ℝ) {w Z ℓPos ℓNeg : ℝ≥0 → ℝ}
    (hw : Continuous w) :
    SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg ↔
      Continuous Z ∧ (∀ t : ℝ≥0, Z t ∈ Icc α β) ∧
        (Z = RoughPath.twoBarrierReflect α β
          (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0))) ∧
        (ℓPos = RoughPath.twoBarrierRegPos α β
          (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0))) ∧
        (ℓNeg = RoughPath.twoBarrierRegNeg α β
          (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Z s.toNNReal)) + (w u - w 0))) := by
  refine ⟨fun h ↦ ⟨h.continuous, h.mem_Icc, funext (h.eq_twoBarrierReflect hαβ hb hw),
    funext (h.eq_twoBarrierRegPos hαβ hb hw), funext (h.eq_twoBarrierRegNeg hαβ hb hw)⟩, ?_⟩
  rintro ⟨hZ_cont, hZ_mem, hZ_eq, hpos, hneg⟩
  let D := drivingDriftNoise b z₀ w Z
  have hD_cont : Continuous D := continuous_drivingDriftNoise z₀ hb hw hZ_cont hZ_mem
  have hZ_eq' : ∀ t : ℝ≥0, Z t = RoughPath.twoBarrierReflect α β D t := congrFun hZ_eq
  rw [hpos, hneg, solvesPathwiseTwoBarrierSDE_iff]
  refine ⟨hZ_cont, continuous_twoBarrierRegPos hαβ hD_cont,
    continuous_twoBarrierRegNeg hαβ hD_cont, fun T ↦ ?_⟩
  rcases isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
      (hD_cont.comp continuous_real_toNNReal).continuousOn (a := 0) (b := (T : ℝ)) with
    ⟨heq, hmem, hp0, hn0, hmp, hmn, hfp, hfn⟩
  have hcongr_D : ∀ t : ℝ, 0 ≤ t →
      z₀ + (∫ s in (0 : ℝ)..t, b (Z s.toNNReal)) + (w t.toNNReal - w 0) = D t.toNNReal :=
    fun t ht ↦ by simp [D, drivingDriftNoise, Real.coe_toNNReal t ht]
  have href : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      twoBarrierReflectOn α β 0 (T : ℝ) (fun s ↦ D s.toNNReal) t = Z t.toNNReal := fun t ht ↦ by
    have h1 := twoBarrierReflect_eq_twoBarrierReflectOn hαβ hD_cont
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [Real.coe_toNNReal t ht.1] at h1
    rw [← h1, hZ_eq']
  have hpos_eq : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      twoBarrierRegPosOn α β 0 (T : ℝ) (fun s ↦ D s.toNNReal) t =
        twoBarrierRegPos α β D t.toNNReal := fun t ht ↦ by
    have h1 := twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hD_cont
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [Real.coe_toNNReal t ht.1] at h1
    exact h1.symm
  have hneg_eq : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      twoBarrierRegNegOn α β 0 (T : ℝ) (fun s ↦ D s.toNNReal) t =
        twoBarrierRegNeg α β D t.toNNReal := fun t ht ↦ by
    have h1 := twoBarrierRegNeg_eq_twoBarrierRegNegOn hαβ hD_cont
      (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [Real.coe_toNNReal t ht.1] at h1
    exact h1.symm
  change RoughPath.IsTwoBarrierSkorokhodOn
    (fun t : ℝ ↦ z₀ + (∫ s in (0 : ℝ)..t, b (Z s.toNNReal)) + (w t.toNNReal - w 0))
    (fun t ↦ Z t.toNNReal) (fun t ↦ twoBarrierRegPos α β D t.toNNReal)
    (fun t ↦ twoBarrierRegNeg α β D t.toNNReal) α β 0 (T : ℝ)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [← href t ht, ← hpos_eq t ht, ← hneg_eq t ht, hcongr_D t ht.1]
    exact heq t ht
  · dsimp only; rw [← href t ht]; exact hmem t ht
  · dsimp only; rw [← hpos_eq 0 ⟨le_rfl, T.coe_nonneg⟩, hcongr_D 0 le_rfl]; exact hp0
  · dsimp only; rw [← hneg_eq 0 ⟨le_rfl, T.coe_nonneg⟩, hcongr_D 0 le_rfl]; exact hn0
  · intro s hs t ht hst; dsimp only; rw [← hpos_eq s hs, ← hpos_eq t ht]; exact hmp hs ht hst
  · intro s hs t ht hst; dsimp only; rw [← hneg_eq s hs, ← hneg_eq t ht]; exact hmn hs ht hst
  · intro s t hs ht hst hgt; dsimp only; rw [← hpos_eq s hs, ← hpos_eq t ht]
    exact hfp hs ht hst fun u hu ↦ by
      dsimp only [Function.comp_def]
      rw [href u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩]; exact hgt u hu
  · intro s t hs ht hst hlt; dsimp only; rw [← hneg_eq s hs, ← hneg_eq t ht]
    exact hfn hs ht hst fun u hu ↦ by
      dsimp only [Function.comp_def]
      rw [href u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩]; exact hlt u hu

end Definition

section Stability

private lemma continuousOn_of_lipschitzOn_Icc {α β K : ℝ} {b : ℝ → ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|) :
    ContinuousOn b (Icc α β) :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun x hx y hy ↦ by
    simpa [Real.coe_toNNReal K hK, Real.dist_eq] using hb x hx y hy).continuousOn

/-- Quantitative Grönwall stability for pathwise two-barrier reflected additive-noise SDEs under a
uniform driving discrepancy bound $\Delta$:
$\lvert Z_1(t) - Z_2(t) \rvert \le 2 e^{2 K t}(\lvert z_1 - z_2 \rvert + \Delta)$ for $t \le T$.
-/
theorem abs_sub_le_of_solvesPathwiseTwoBarrierSDE_of_bound {α β K : ℝ} (hαβ : α < β)
    (hK : 0 ≤ K) {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    {z₁ z₂ : ℝ} {w₁ w₂ Z₁ ℓ₁Pos ℓ₁Neg Z₂ ℓ₂Pos ℓ₂Neg : ℝ≥0 → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (h₁ : SolvesPathwiseTwoBarrierSDE α β b z₁ w₁ Z₁ ℓ₁Pos ℓ₁Neg)
    (h₂ : SolvesPathwiseTwoBarrierSDE α β b z₂ w₂ Z₂ ℓ₂Pos ℓ₂Neg)
    {T : ℝ≥0} {Δ : ℝ} (hΔ : ∀ s ≤ T, |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)| ≤ Δ)
    {t : ℝ≥0} (ht : t ≤ T) :
    |Z₁ t - Z₂ t| ≤ 2 * Real.exp (2 * K * (t : ℝ)) * (|z₁ - z₂| + Δ) := by
  have hb_cont := continuousOn_of_lipschitzOn_Icc hK hb
  let D₁ := drivingDriftNoise b z₁ w₁ Z₁
  let D₂ := drivingDriftNoise b z₂ w₂ Z₂
  have hD₁_cont := continuous_drivingDriftNoise z₁ hb_cont hw₁ h₁.continuous h₁.mem_Icc
  have hD₂_cont := continuous_drivingDriftNoise z₂ hb_cont hw₂ h₂.continuous h₂.mem_Icc
  let u : ℝ → ℝ := fun r ↦ |Z₁ r.toNNReal - Z₂ r.toNNReal|
  have hu_cont : Continuous u :=
    continuous_abs.comp ((h₁.continuous.comp continuous_real_toNNReal).sub
      (h₂.continuous.comp continuous_real_toNNReal))
  have hD_bound : ∀ s : ℝ≥0, s ≤ T →
      |D₁ s - D₂ s| ≤ |z₁ - z₂| + Δ + K * ∫ r in (0 : ℝ)..(s : ℝ), u r := fun s hs ↦ by
    have hint1 := intervalIntegrable_comp hb_cont h₁.continuous h₁.mem_Icc 0 (s : ℝ)
    have hint2 := intervalIntegrable_comp hb_cont h₂.continuous h₂.mem_Icc 0 (s : ℝ)
    have hdiff : D₁ s - D₂ s = (z₁ - z₂) +
        (∫ r in (0 : ℝ)..(s : ℝ), (b (Z₁ r.toNNReal) - b (Z₂ r.toNNReal))) +
        ((w₁ s - w₁ 0) - (w₂ s - w₂ 0)) := by
      rw [show D₁ s - D₂ s = (z₁ - z₂) +
          ((∫ r in (0 : ℝ)..(s : ℝ), b (Z₁ r.toNNReal)) -
            ∫ r in (0 : ℝ)..(s : ℝ), b (Z₂ r.toNNReal)) +
          ((w₁ s - w₁ 0) - (w₂ s - w₂ 0)) by dsimp [D₁, D₂, drivingDriftNoise]; ring,
        ← intervalIntegral.integral_sub hint1 hint2]
    have habs_int : |∫ r in (0 : ℝ)..(s : ℝ), (b (Z₁ r.toNNReal) - b (Z₂ r.toNNReal))| ≤
        K * ∫ r in (0 : ℝ)..(s : ℝ), u r :=
      (intervalIntegral.abs_integral_le_integral_abs s.coe_nonneg).trans <|
        (intervalIntegral.integral_mono_on s.coe_nonneg
          ((continuous_abs.comp ((hb_cont.comp_continuous
            (h₁.continuous.comp continuous_real_toNNReal) fun r ↦ h₁.mem_Icc r.toNNReal).sub
            (hb_cont.comp_continuous (h₂.continuous.comp continuous_real_toNNReal)
              fun r ↦ h₂.mem_Icc r.toNNReal))).intervalIntegrable 0 (s : ℝ))
          ((hu_cont.const_mul K).intervalIntegrable 0 (s : ℝ))
          fun r _ ↦ hb _ (h₁.mem_Icc _) _ (h₂.mem_Icc _)).trans_eq
          (intervalIntegral.integral_const_mul K u)
    rw [hdiff]
    have htri := (abs_add_le (z₁ - z₂ +
        ∫ r in (0 : ℝ)..(s : ℝ), (b (Z₁ r.toNNReal) - b (Z₂ r.toNNReal)))
      ((w₁ s - w₁ 0) - (w₂ s - w₂ 0))).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [hΔ s hs]
  have hu_le : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      u r ≤ 2 * (|z₁ - z₂| + Δ) + (2 * K) * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hr₀_le : r₀ ≤ T := by exact_mod_cast hr₀_coe.le.trans hr.2
    have hC_nn : ∀ s ≤ r₀, |D₁ s - D₂ s| ≤ |z₁ - z₂| + Δ + K * ∫ q in (0 : ℝ)..r, u q := by
      intro s hs
      have hs_coe : (s : ℝ) ≤ r := hr₀_coe ▸ NNReal.coe_le_coe.mpr hs
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        (hu_cont.intervalIntegrable 0 (s : ℝ) (μ := volume))
        (hu_cont.intervalIntegrable (s : ℝ) r (μ := volume))
      have hnn : 0 ≤ ∫ q in (s : ℝ)..r, u q :=
        intervalIntegral.integral_nonneg hs_coe fun _ _ ↦ abs_nonneg _
      nlinarith [hD_bound s (hs.trans hr₀_le)]
    have href := RoughPath.abs_twoBarrierReflect_sub_le hαβ hD₁_cont hD₂_cont hC_nn
    have heq1 := h₁.eq_twoBarrierReflect hαβ hb_cont hw₁ r₀
    have heq2 := h₂.eq_twoBarrierReflect hαβ hb_cont hw₂ r₀
    change Z₁ r₀ = RoughPath.twoBarrierReflect α β D₁ r₀ at heq1
    change Z₂ r₀ = RoughPath.twoBarrierReflect α β D₂ r₀ at heq2
    rw [← heq1, ← heq2] at href
    dsimp [u, r₀] at href ⊢
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn
    (by positivity : 0 ≤ 2 * K) hu_le (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa [u, sub_zero, mul_assoc, mul_comm, mul_left_comm] using hgron

/-- Quantitative Grönwall stability in compact-interval supremum form for pathwise two-barrier
reflected additive-noise SDEs driven by continuous paths $w_1, w_2$. -/
theorem abs_sub_le_of_solvesPathwiseTwoBarrierSDE {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    {z₁ z₂ : ℝ} {w₁ w₂ Z₁ ℓ₁Pos ℓ₁Neg Z₂ ℓ₂Pos ℓ₂Neg : ℝ≥0 → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (h₁ : SolvesPathwiseTwoBarrierSDE α β b z₁ w₁ Z₁ ℓ₁Pos ℓ₁Neg)
    (h₂ : SolvesPathwiseTwoBarrierSDE α β b z₂ w₂ Z₂ ℓ₂Pos ℓ₂Neg)
    {T t : ℝ≥0} (ht : t ≤ T) :
    |Z₁ t - Z₂ t| ≤ 2 * Real.exp (2 * K * (t : ℝ)) * (|z₁ - z₂| +
      sSup ((fun s : ℝ≥0 ↦ |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)|) '' Icc 0 T)) := by
  let g : ℝ≥0 → ℝ := fun s ↦ |(w₁ s - w₁ 0) - (w₂ s - w₂ 0)|
  have hg_cont : Continuous g :=
    continuous_abs.comp ((hw₁.sub continuous_const).sub (hw₂.sub continuous_const))
  have hIcc_ne : (Icc (0 : ℝ≥0) T).Nonempty := nonempty_Icc.mpr (by positivity)
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont.continuousOn with ⟨s₀, hs₀, hmax⟩
  have hmax_eq : g s₀ = sSup (g '' Icc (0 : ℝ≥0) T) :=
    le_antisymm (le_csSup (isCompact_Icc.image hg_cont).bddAbove (mem_image_of_mem g hs₀))
      (csSup_le (hIcc_ne.image g) (forall_mem_image.mpr hmax))
  rw [← hmax_eq]
  exact abs_sub_le_of_solvesPathwiseTwoBarrierSDE_of_bound hαβ hK hb hw₁ hw₂ h₁ h₂
    (fun s hs ↦ hmax ⟨by positivity, hs⟩) ht

/-- Full pathwise uniqueness for the two-barrier reflected additive-noise SDE: when
$\alpha < \beta$, $w$ is continuous, and $b$ is $K$-Lipschitz on $[\alpha, \beta]$, any two
solutions agree in all three components $(Z, \ell^+, \ell^-)$. -/
theorem SolvesPathwiseTwoBarrierSDE.unique {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    {z₀ : ℝ} {w Z₁ ℓ₁Pos ℓ₁Neg Z₂ ℓ₂Pos ℓ₂Neg : ℝ≥0 → ℝ} (hw : Continuous w)
    (h₁ : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z₁ ℓ₁Pos ℓ₁Neg)
    (h₂ : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z₂ ℓ₂Pos ℓ₂Neg) :
    Z₁ = Z₂ ∧ ℓ₁Pos = ℓ₂Pos ∧ ℓ₁Neg = ℓ₂Neg := by
  have hb_cont := continuousOn_of_lipschitzOn_Icc hK hb
  have hZ : Z₁ = Z₂ := by
    ext t
    have hle := abs_sub_le_of_solvesPathwiseTwoBarrierSDE_of_bound hαβ hK hb hw hw h₁ h₂
      (T := t) (Δ := 0) (fun _ _ ↦ by simp) le_rfl
    rw [sub_self, abs_zero, add_zero, mul_zero] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  refine ⟨hZ, ?_, ?_⟩
  · ext t; rw [h₁.eq_twoBarrierRegPos hαβ hb_cont hw t, h₂.eq_twoBarrierRegPos hαβ hb_cont hw t, hZ]
  · ext t; rw [h₁.eq_twoBarrierRegNeg hαβ hb_cont hw t, h₂.eq_twoBarrierRegNeg hαβ hb_cont hw t, hZ]

end Stability

section Existence

/-- Picard iteration for the pathwise two-barrier reflected additive-noise SDE on $[\alpha, \beta]$:
$Z^{[0]}_t \equiv \min(\beta, \max(\alpha, z_0))$ and
$Z^{[n+1]} = \mathcal{R}^{\alpha, \beta}(t \mapsto z_0 + \int_0^t b(Z^{[n]}_s)\,\mathrm{d}s +
(w_t - w_0))$. -/
@[expose] noncomputable def picardTwoBarrierSDE (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ)
    (w : ℝ≥0 → ℝ) : ℕ → ℝ≥0 → ℝ
  | 0 => fun _ ↦ min β (max α z₀)
  | n + 1 => fun t ↦ RoughPath.twoBarrierReflect α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
        b (picardTwoBarrierSDE α β b z₀ w n s.toNNReal)) + (w u - w 0)) t

/-- Definitional recursion equality for `ProbabilityTheory.picardTwoBarrierSDE`. -/
lemma picardTwoBarrierSDE_def (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    picardTwoBarrierSDE α β b z₀ w =
      Nat.rec (fun _ ↦ min β (max α z₀)) (fun _ Zn t ↦ RoughPath.twoBarrierReflect α β
        (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Zn s.toNNReal)) + (w u - w 0)) t) := by
  ext n t
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hfun : picardTwoBarrierSDE α β b z₀ w n =
        Nat.rec (fun _ ↦ min β (max α z₀)) (fun _ Zn v ↦ RoughPath.twoBarrierReflect α β
          (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ), b (Zn s.toNNReal)) + (w u - w 0)) v) n :=
      funext ih
    simp [picardTwoBarrierSDE, hfun]

/-- Zeroth Picard iterate of `ProbabilityTheory.picardTwoBarrierSDE`. -/
@[simp, grind =]
lemma picardTwoBarrierSDE_zero (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    picardTwoBarrierSDE α β b z₀ w 0 t = min β (max α z₀) := rfl

/-- Successor step of `ProbabilityTheory.picardTwoBarrierSDE`. -/
@[simp, grind =]
lemma picardTwoBarrierSDE_succ (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) (n : ℕ)
    (t : ℝ≥0) :
    picardTwoBarrierSDE α β b z₀ w (n + 1) t = RoughPath.twoBarrierReflect α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
        b (picardTwoBarrierSDE α β b z₀ w n s.toNNReal)) + (w u - w 0)) t := rfl

private lemma picardTwoBarrierSDE_mem_Icc_and_continuous {α β : ℝ} (hαβ : α < β)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Icc α β)) (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∀ n : ℕ, Continuous (picardTwoBarrierSDE α β b z₀ w n) ∧
      ∀ t : ℝ≥0, picardTwoBarrierSDE α β b z₀ w n t ∈ Icc α β
  | 0 => ⟨continuous_const, fun _ ↦ ⟨le_min hαβ.le (le_max_left α z₀), min_le_left β _⟩⟩
  | n + 1 => by
    obtain ⟨hc, hm⟩ := picardTwoBarrierSDE_mem_Icc_and_continuous hαβ hb z₀ hw n
    have hD := continuous_drivingDriftNoise z₀ hb hw hc hm
    have h1 : picardTwoBarrierSDE α β b z₀ w (n + 1) = RoughPath.twoBarrierReflect α β
        (drivingDriftNoise b z₀ w (picardTwoBarrierSDE α β b z₀ w n)) := rfl
    rw [h1]
    exact ⟨continuous_twoBarrierReflect hαβ hD, fun t ↦ twoBarrierReflect_mem_Icc hαβ hD t⟩

/-- Every Picard iterate takes values in $[\alpha, \beta]$. -/
theorem picardTwoBarrierSDE_mem_Icc {α β : ℝ} (hαβ : α < β) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc α β)) (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (n : ℕ)
    (t : ℝ≥0) : picardTwoBarrierSDE α β b z₀ w n t ∈ Icc α β :=
  (picardTwoBarrierSDE_mem_Icc_and_continuous hαβ hb z₀ hw n).2 t

private lemma continuous_picardTwoBarrierSDE {α β : ℝ} (hαβ : α < β) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc α β)) (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (n : ℕ) :
    Continuous (picardTwoBarrierSDE α β b z₀ w n) :=
  (picardTwoBarrierSDE_mem_Icc_and_continuous hαβ hb z₀ hw n).1

private lemma abs_integral_sub_factorial_step {f : ℝ → ℝ} {C r : ℝ} {n : ℕ}
    (hf : Continuous f) (hr : 0 ≤ r)
    (hf_le : ∀ s ∈ Icc (0 : ℝ) r, |f s| ≤ C * s ^ n / (n.factorial : ℝ)) :
    ∫ s in (0 : ℝ)..r, |f s| ≤ C * r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hint_f : IntervalIntegrable (fun s ↦ |f s|) volume 0 r :=
    (continuous_abs.comp hf).intervalIntegrable 0 r
  have hint_poly : IntervalIntegrable (fun s : ℝ ↦ C * s ^ n / (n.factorial : ℝ)) volume 0 r :=
    (by fun_prop : Continuous fun s : ℝ ↦ C * s ^ n / (n.factorial : ℝ)).intervalIntegrable 0 r
  refine (intervalIntegral.integral_mono_on hr hint_f hint_poly fun s hs ↦ hf_le s hs).trans_eq ?_
  rw [show (fun s : ℝ ↦ C * s ^ n / (n.factorial : ℝ)) = fun s : ℝ ↦ (C / (n.factorial : ℝ)) * s ^ n
      from funext fun s ↦ by ring,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

/-- Quantitative factorial contraction estimate for Picard iterates on $[0, T]$: if
$\alpha < \beta$ and $b$ is $K$-Lipschitz on $[\alpha, \beta]$, then there exists $C \ge 0$ such
that $\lvert Z^{[n+1]}_t - Z^{[n]}_t \rvert \le C\,(2 K t)^n / n!$ for all $n$ and $t \le T$. -/
theorem abs_picardTwoBarrierSDE_succ_sub_le {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      |picardTwoBarrierSDE α β b z₀ w (n + 1) t - picardTwoBarrierSDE α β b z₀ w n t| ≤
        C * (2 * K * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
  have hb_cont := continuousOn_of_lipschitzOn_Icc hK hb
  let g₀ : ℝ≥0 → ℝ := fun t ↦
    |picardTwoBarrierSDE α β b z₀ w 1 t - picardTwoBarrierSDE α β b z₀ w 0 t|
  have hg₀_cont : Continuous g₀ :=
    continuous_abs.comp ((continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw 1).sub
      (continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw 0))
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity : (0 : ℝ≥0) ≤ T))
    hg₀_cont.continuousOn with ⟨s₀, -, hmax⟩
  refine ⟨g₀ s₀, abs_nonneg _, fun n ↦ ?_⟩
  induction n with
  | zero => intro t ht; simpa [g₀] using hmax ht
  | succ n ih =>
    intro t ht
    have hcn1 := continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw (n + 1)
    have hcn := continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw n
    have hmn1 := picardTwoBarrierSDE_mem_Icc hαβ hb_cont z₀ hw (n + 1)
    have hmn := picardTwoBarrierSDE_mem_Icc hαβ hb_cont z₀ hw n
    let D₁ := drivingDriftNoise b z₀ w (picardTwoBarrierSDE α β b z₀ w (n + 1))
    let D₀ := drivingDriftNoise b z₀ w (picardTwoBarrierSDE α β b z₀ w n)
    have hD₁ := continuous_drivingDriftNoise z₀ hb_cont hw hcn1 hmn1
    have hD₀ := continuous_drivingDriftNoise z₀ hb_cont hw hcn hmn
    let f : ℝ → ℝ := fun s ↦ b (picardTwoBarrierSDE α β b z₀ w (n + 1) s.toNNReal) -
      b (picardTwoBarrierSDE α β b z₀ w n s.toNNReal)
    have hf_cont : Continuous f :=
      (hb_cont.comp_continuous (hcn1.comp continuous_real_toNNReal) fun s ↦ hmn1 s.toNNReal).sub
        (hb_cont.comp_continuous (hcn.comp continuous_real_toNNReal) fun s ↦ hmn s.toNNReal)
    have hf_bound : ∀ u ∈ Icc (0 : ℝ) (t : ℝ),
        |f u| ≤ K * (g₀ s₀ * (2 * K) ^ n) * u ^ n / (n.factorial : ℝ) := fun u hu ↦ by
      have hu_mem : u.toNNReal ∈ Icc (0 : ℝ≥0) T :=
        ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans (NNReal.coe_le_coe.mpr ht.2))⟩
      have h_ih := ih u.toNNReal hu_mem
      rw [Real.coe_toNNReal u hu.1] at h_ih
      exact ((hb _ (hmn1 _) _ (hmn _)).trans (mul_le_mul_of_nonneg_left h_ih hK)).trans_eq
        (by rw [mul_pow]; ring)
    have hint_bound : ∀ s ≤ t, |D₁ s - D₀ s| ≤
        K * (g₀ s₀ * (2 * K) ^ n) * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := fun s hs ↦ by
      have hsub := drivingDriftNoise_sub_eq_integral (w := w) z₀ hb_cont hcn1 hcn hmn1 hmn s
      have habs_s : |D₁ s - D₀ s| ≤ ∫ r in (0 : ℝ)..(s : ℝ), |f r| :=
        hsub ▸ intervalIntegral.abs_integral_le_integral_abs s.coe_nonneg
      have hint_mono : ∫ r in (0 : ℝ)..(s : ℝ), |f r| ≤ ∫ r in (0 : ℝ)..(t : ℝ), |f r| := by
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          ((continuous_abs.comp hf_cont).intervalIntegrable 0 (s : ℝ) (μ := volume))
          ((continuous_abs.comp hf_cont).intervalIntegrable (s : ℝ) (t : ℝ) (μ := volume))
        have hnn : 0 ≤ ∫ r in (s : ℝ)..(t : ℝ), |f r| :=
          intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hs) fun _ _ ↦ abs_nonneg _
        change (∫ r in (0 : ℝ)..(s : ℝ), |f r|) + ∫ r in (s : ℝ)..(t : ℝ), |f r| =
          ∫ r in (0 : ℝ)..(t : ℝ), |f r| at h_add
        linarith
      exact habs_s.trans (hint_mono.trans
        (abs_integral_sub_factorial_step hf_cont t.coe_nonneg hf_bound))
    have href := RoughPath.abs_twoBarrierReflect_sub_le hαβ hD₁ hD₀ hint_bound
    have hrhs : 2 * (K * (g₀ s₀ * (2 * K) ^ n) * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        g₀ s₀ * (2 * K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [mul_pow]
      ring
    change |twoBarrierReflect α β D₁ t - twoBarrierReflect α β D₀ t| ≤
      g₀ s₀ * (2 * K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)
    exact href.trans_eq hrhs

/-- Canonical pathwise solution trajectory $Z$ of the two-barrier reflected additive-noise SDE
on $[\alpha, \beta]$, defined as the pointwise limit of `ProbabilityTheory.picardTwoBarrierSDE`. -/
@[expose] noncomputable def pathwiseTwoBarrierSDESolution (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n ↦ picardTwoBarrierSDE α β b z₀ w n t)

/-- Definitional function equality for `ProbabilityTheory.pathwiseTwoBarrierSDESolution`. -/
lemma pathwiseTwoBarrierSDESolution_def (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseTwoBarrierSDESolution α β b z₀ w =
      fun t ↦ limUnder atTop (fun n ↦ picardTwoBarrierSDE α β b z₀ w n t) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseTwoBarrierSDESolution`. -/
@[grind =]
lemma pathwiseTwoBarrierSDESolution_apply (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) :
    pathwiseTwoBarrierSDESolution α β b z₀ w t =
      limUnder atTop (fun n ↦ picardTwoBarrierSDE α β b z₀ w n t) := rfl

/-- Canonical lower boundary regulator $\ell^+$ associated with
`ProbabilityTheory.pathwiseTwoBarrierSDESolution`. -/
@[expose] noncomputable def pathwiseTwoBarrierRegPos (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  RoughPath.twoBarrierRegPos α β (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
    b (pathwiseTwoBarrierSDESolution α β b z₀ w s.toNNReal)) + (w u - w 0)) t

/-- Canonical upper boundary regulator $\ell^-$ associated with
`ProbabilityTheory.pathwiseTwoBarrierSDESolution`. -/
@[expose] noncomputable def pathwiseTwoBarrierRegNeg (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  RoughPath.twoBarrierRegNeg α β (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
    b (pathwiseTwoBarrierSDESolution α β b z₀ w s.toNNReal)) + (w u - w 0)) t

/-- Definitional equality for `ProbabilityTheory.pathwiseTwoBarrierRegPos`. -/
lemma pathwiseTwoBarrierRegPos_def (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseTwoBarrierRegPos α β b z₀ w = fun t ↦ RoughPath.twoBarrierRegPos α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
        b (pathwiseTwoBarrierSDESolution α β b z₀ w s.toNNReal)) + (w u - w 0)) t := rfl

/-- Definitional equality for `ProbabilityTheory.pathwiseTwoBarrierRegNeg`. -/
lemma pathwiseTwoBarrierRegNeg_def (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseTwoBarrierRegNeg α β b z₀ w = fun t ↦ RoughPath.twoBarrierRegNeg α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
        b (pathwiseTwoBarrierSDESolution α β b z₀ w s.toNNReal)) + (w u - w 0)) t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseTwoBarrierRegPos`. -/
@[grind =]
lemma pathwiseTwoBarrierRegPos_apply (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) :
    pathwiseTwoBarrierRegPos α β b z₀ w t = RoughPath.twoBarrierRegPos α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
        b (pathwiseTwoBarrierSDESolution α β b z₀ w s.toNNReal)) + (w u - w 0)) t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseTwoBarrierRegNeg`. -/
@[grind =]
lemma pathwiseTwoBarrierRegNeg_apply (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) :
    pathwiseTwoBarrierRegNeg α β b z₀ w t = RoughPath.twoBarrierRegNeg α β
      (fun u ↦ z₀ + (∫ s in (0 : ℝ)..(u : ℝ),
        b (pathwiseTwoBarrierSDESolution α β b z₀ w s.toNNReal)) + (w u - w 0)) t := rfl

private lemma tendstoUniformlyOn_picardTwoBarrierSDE {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    TendstoUniformlyOn (picardTwoBarrierSDE α β b z₀ w)
      (pathwiseTwoBarrierSDESolution α β b z₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  rcases abs_picardTwoBarrierSDE_succ_sub_le hαβ hK hb z₀ hw T with ⟨C, hC, hstep⟩
  let d : ℕ → ℝ := fun n ↦ C * (2 * K * (T : ℝ)) ^ n / (n.factorial : ℝ)
  have hd_sum : Summable d :=
    ((Real.summable_pow_div_factorial (2 * K * (T : ℝ))).mul_left C).congr fun n ↦ by
      dsimp [d]; ring
  have hdist : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardTwoBarrierSDE α β b z₀ w n t)
        (picardTwoBarrierSDE α β b z₀ w (n + 1) t) ≤ d n := fun n t ht ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    refine (hstep n t ht).trans ?_
    have hpow : (2 * K * (t : ℝ)) ^ n ≤ (2 * K * (T : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by gcongr; exact NNReal.coe_le_coe.mpr ht.2) n
    dsimp [d]; gcongr
  have hpt : ∀ t ∈ Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ picardTwoBarrierSDE α β b z₀ w n t) atTop
        (𝓝 (pathwiseTwoBarrierSDESolution α β b z₀ w t)) := fun t ht ↦
    (cauchySeq_of_dist_le_of_summable d (fun n ↦ hdist n t ht) hd_sum).tendsto_limUnder
  have htail : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardTwoBarrierSDE α β b z₀ w n t)
        (pathwiseTwoBarrierSDESolution α β b z₀ w t) ≤ ∑' m, d (n + m) := fun n t ht ↦
    dist_le_tsum_of_dist_le_of_tendsto d (fun k ↦ hdist k t ht) hd_sum (hpt t ht) n
  have htail_lim : Tendsto (fun n : ℕ ↦ ∑' m, d (n + m)) atTop (𝓝 0) := by
    simpa only [add_comm] using tendsto_sum_nat_add d
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htail_lim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  exact (htail n t ht).trans_lt hn

/-- Global pathwise existence: for $\alpha < \beta$, $b$ $K$-Lipschitz on $[\alpha, \beta]$, any
initial pre-jump state $z_0$, and any continuous driver $w$,
`ProbabilityTheory.pathwiseTwoBarrierSDESolution` and its regulators solve
`ProbabilityTheory.SolvesPathwiseTwoBarrierSDE`. -/
theorem solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution {α β K : ℝ} (hαβ : α < β)
    (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseTwoBarrierSDE α β b z₀ w
      (pathwiseTwoBarrierSDESolution α β b z₀ w)
      (pathwiseTwoBarrierRegPos α β b z₀ w)
      (pathwiseTwoBarrierRegNeg α β b z₀ w) := by
  have hb_cont := continuousOn_of_lipschitzOn_Icc hK hb
  let Z := pathwiseTwoBarrierSDESolution α β b z₀ w
  have hZ_contOn : ∀ T : ℝ≥0, ContinuousOn Z (Icc (0 : ℝ≥0) T) := fun T ↦
    (tendstoUniformlyOn_picardTwoBarrierSDE hαβ hK hb z₀ hw T).continuousOn
      (Frequently.of_forall fun n ↦
        (continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw n).continuousOn)
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun t ↦
    (hZ_contOn (t + 1)).continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one t))
      fun s hs ↦ ⟨by positivity, le_of_lt hs⟩)
  have hZ_mem : ∀ t : ℝ≥0, Z t ∈ Icc α β := fun t ↦ isClosed_Icc.mem_of_tendsto
    ((tendstoUniformlyOn_picardTwoBarrierSDE hαβ hK hb z₀ hw t).tendsto_at ⟨by positivity, le_rfl⟩)
    (Eventually.of_forall fun n ↦ picardTwoBarrierSDE_mem_Icc hαβ hb_cont z₀ hw n t)
  have hD_cont := continuous_drivingDriftNoise z₀ hb_cont hw hZ_cont hZ_mem
  have hZ_eq : Z = RoughPath.twoBarrierReflect α β (drivingDriftNoise b z₀ w Z) := by
    ext t
    have hunif := tendstoUniformlyOn_picardTwoBarrierSDE hαβ hK hb z₀ hw t
    have hlhs : Tendsto (fun n ↦ picardTwoBarrierSDE α β b z₀ w (n + 1) t) atTop (𝓝 (Z t)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hunif.tendsto_at ⟨by positivity, le_rfl⟩)
    let Dₙ : ℕ → ℝ≥0 → ℝ := fun n ↦ drivingDriftNoise b z₀ w (picardTwoBarrierSDE α β b z₀ w n)
    have hDₙ_cont : ∀ n, Continuous (Dₙ n) := fun n ↦ continuous_drivingDriftNoise z₀ hb_cont hw
      (continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw n)
      (picardTwoBarrierSDE_mem_Icc hαβ hb_cont z₀ hw n)
    have hD_unif : TendstoUniformlyOn (fun n (s : ℝ) ↦ Dₙ n s.toNNReal)
        (fun s : ℝ ↦ drivingDriftNoise b z₀ w Z s.toNNReal) atTop (Icc 0 (t : ℝ)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hpos : 0 < (K + 1) * ((t : ℝ) + 1) := by positivity
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      filter_upwards [hunif (ε / ((K + 1) * ((t : ℝ) + 1))) (div_pos hε hpos)] with n hn s hs
      have hcn := continuous_picardTwoBarrierSDE hαβ hb_cont z₀ hw n
      have hmn := picardTwoBarrierSDE_mem_Icc hαβ hb_cont z₀ hw n
      have hi_n := intervalIntegrable_comp hb_cont hcn hmn 0 s
      have hi_Z := intervalIntegrable_comp hb_cont hZ_cont hZ_mem 0 s
      have hdiff_D : drivingDriftNoise b z₀ w Z s.toNNReal - Dₙ n s.toNNReal =
          ∫ r in (0 : ℝ)..s,
            (b (Z r.toNNReal) - b (picardTwoBarrierSDE α β b z₀ w n r.toNNReal)) := by
        have h_alg : drivingDriftNoise b z₀ w Z s.toNNReal - Dₙ n s.toNNReal =
            (∫ r in (0 : ℝ)..s, b (Z r.toNNReal)) -
              ∫ r in (0 : ℝ)..s, b (picardTwoBarrierSDE α β b z₀ w n r.toNNReal) := by
          dsimp [Dₙ, drivingDriftNoise]
          rw [max_eq_left hs.1]
          ring
        rw [h_alg, ← intervalIntegral.integral_sub hi_Z hi_n]
      rw [Real.dist_eq, hdiff_D]
      have hnorm_le : ‖∫ r in (0 : ℝ)..s,
          (b (Z r.toNNReal) - b (picardTwoBarrierSDE α β b z₀ w n r.toNNReal))‖ ≤
          K * (ε / ((K + 1) * ((t : ℝ) + 1))) * |s - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
        rw [uIoc_of_le hs.1] at hr
        have hdist_r : |Z r.toNNReal - picardTwoBarrierSDE α β b z₀ w n r.toNNReal| ≤
            ε / ((K + 1) * ((t : ℝ) + 1)) :=
          Real.dist_eq _ _ ▸ (hn r.toNNReal
            ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hs.2)⟩).le
        rw [Real.norm_eq_abs]
        exact (hb _ (hZ_mem _) _ (hmn _)).trans (mul_le_mul_of_nonneg_left hdist_r hK)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hnorm_le
      have hnum : K * s < (K + 1) * ((t : ℝ) + 1) := by nlinarith [hs.1, hs.2, hK]
      calc |∫ r in (0 : ℝ)..s, _| ≤ K * (ε / ((K + 1) * ((t : ℝ) + 1))) * s := hnorm_le
        _ = ε * ((K * s) / ((K + 1) * ((t : ℝ) + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε
        _ = ε := mul_one ε
    have href_on := (RoughPath.tendstoUniformlyOn_twoBarrierReflectOn hαβ
      (hD_cont.comp continuous_real_toNNReal).continuousOn
      (Eventually.of_forall fun n ↦ ((hDₙ_cont n).comp continuous_real_toNNReal).continuousOn)
      hD_unif).tendsto_at ⟨t.coe_nonneg, le_rfl⟩
    have hrhs : Tendsto (fun n ↦ picardTwoBarrierSDE α β b z₀ w (n + 1) t) atTop
        (𝓝 (RoughPath.twoBarrierReflect α β (drivingDriftNoise b z₀ w Z) t)) := by
      rw [twoBarrierReflect_eq_twoBarrierReflectOn hαβ hD_cont (le_rfl : t ≤ t)]
      refine href_on.congr fun n ↦ ?_
      exact (twoBarrierReflect_eq_twoBarrierReflectOn hαβ (hDₙ_cont n) (le_rfl : t ≤ t)).symm
    exact tendsto_nhds_unique hlhs hrhs
  exact (solvesPathwiseTwoBarrierSDE_iff_eq_twoBarrierReflect hαβ hb_cont z₀ hw).mpr
    ⟨hZ_cont, hZ_mem, hZ_eq,
      funext (pathwiseTwoBarrierRegPos_apply α β b z₀ w),
      funext (pathwiseTwoBarrierRegNeg_apply α β b z₀ w)⟩

/-- Every solution agrees with the canonical Picard solution triple. -/
theorem eq_pathwiseTwoBarrierSDESolution_of_solvesPathwiseTwoBarrierSDE {α β K : ℝ}
    (hαβ : α < β) (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    {z₀ : ℝ} {w Z ℓPos ℓNeg : ℝ≥0 → ℝ} (hw : Continuous w)
    (h : SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg) :
    Z = pathwiseTwoBarrierSDESolution α β b z₀ w ∧
      ℓPos = pathwiseTwoBarrierRegPos α β b z₀ w ∧
      ℓNeg = pathwiseTwoBarrierRegNeg α β b z₀ w :=
  h.unique hαβ hK hb hw
    (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw)

/-- Global pathwise existence and uniqueness for two-barrier reflected additive-noise SDEs on
$[\alpha, \beta]$ ($\alpha < \beta$) with $K$-Lipschitz drift on $[\alpha, \beta]$ and continuous
driving trajectory $w$. -/
theorem existsUnique_solvesPathwiseTwoBarrierSDE {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! sol : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
      SolvesPathwiseTwoBarrierSDE α β b z₀ w sol.1 sol.2.1 sol.2.2 := by
  refine ⟨(pathwiseTwoBarrierSDESolution α β b z₀ w,
      pathwiseTwoBarrierRegPos α β b z₀ w, pathwiseTwoBarrierRegNeg α β b z₀ w),
    solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw, ?_⟩
  rintro ⟨Z, ℓPos, ℓNeg⟩ h
  obtain ⟨rfl, rfl, rfl⟩ :=
    eq_pathwiseTwoBarrierSDESolution_of_solvesPathwiseTwoBarrierSDE hαβ hK hb hw h
  rfl

/-- `LipschitzOnWith` specialization of
`ProbabilityTheory.solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution`. -/
theorem solvesPathwiseTwoBarrierSDE_of_lipschitzOnWith {α β : ℝ} {K : ℝ≥0} (hαβ : α < β)
    {b : ℝ → ℝ} (hb : LipschitzOnWith K b (Icc α β)) (z₀ : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) :
    SolvesPathwiseTwoBarrierSDE α β b z₀ w
      (pathwiseTwoBarrierSDESolution α β b z₀ w)
      (pathwiseTwoBarrierRegPos α β b z₀ w)
      (pathwiseTwoBarrierRegNeg α β b z₀ w) :=
  solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ K.coe_nonneg
    (fun x hx y hy ↦ by simpa [Real.dist_eq] using hb.dist_le_mul x hx y hy) z₀ hw

/-- `LipschitzOnWith` specialization of
`ProbabilityTheory.existsUnique_solvesPathwiseTwoBarrierSDE`. -/
theorem existsUnique_solvesPathwiseTwoBarrierSDE_of_lipschitzOnWith {α β : ℝ} {K : ℝ≥0}
    (hαβ : α < β) {b : ℝ → ℝ} (hb : LipschitzOnWith K b (Icc α β)) (z₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! sol : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
      SolvesPathwiseTwoBarrierSDE α β b z₀ w sol.1 sol.2.1 sol.2.2 :=
  existsUnique_solvesPathwiseTwoBarrierSDE hαβ K.coe_nonneg
    (fun x hx y hy ↦ by simpa [Real.dist_eq] using hb.dist_le_mul x hx y hy) z₀ hw

/-- Smoothness corollary for $C^1$ drift on $[\alpha, \beta]$ ($\alpha < \beta$). -/
theorem solvesPathwiseTwoBarrierSDE_of_contDiffOn {α β : ℝ} (hαβ : α < β) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b (Icc α β)) (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseTwoBarrierSDE α β b z₀ w
      (pathwiseTwoBarrierSDESolution α β b z₀ w)
      (pathwiseTwoBarrierRegPos α β b z₀ w)
      (pathwiseTwoBarrierRegNeg α β b z₀ w) := by
  obtain ⟨K, hK⟩ := hb.exists_lipschitzOnWith one_ne_zero (convex_Icc α β) isCompact_Icc
  exact solvesPathwiseTwoBarrierSDE_of_lipschitzOnWith hαβ hK z₀ hw

/-- Smoothness corollary: global pathwise existence and uniqueness for $C^1$ drift on
$[\alpha, \beta]$ ($\alpha < \beta$). -/
theorem existsUnique_solvesPathwiseTwoBarrierSDE_of_contDiffOn {α β : ℝ} (hαβ : α < β)
    {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc α β)) (z₀ : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) :
    ∃! sol : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
      SolvesPathwiseTwoBarrierSDE α β b z₀ w sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨K, hK⟩ := hb.exists_lipschitzOnWith one_ne_zero (convex_Icc α β) isCompact_Icc
  exact existsUnique_solvesPathwiseTwoBarrierSDE_of_lipschitzOnWith hαβ hK z₀ hw

/-- Smoothness corollary for globally $C^1$ drifts `ContDiff ℝ 1 b`. -/
theorem existsUnique_solvesPathwiseTwoBarrierSDE_of_contDiff {α β : ℝ} (hαβ : α < β)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! sol : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ),
      SolvesPathwiseTwoBarrierSDE α β b z₀ w sol.1 sol.2.1 sol.2.2 :=
  existsUnique_solvesPathwiseTwoBarrierSDE_of_contDiffOn hαβ hb.contDiffOn z₀ hw

/-- Continuity of `ProbabilityTheory.pathwiseTwoBarrierSDESolution`. -/
theorem continuous_pathwiseTwoBarrierSDESolution {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (pathwiseTwoBarrierSDESolution α β b z₀ w) :=
  (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw).continuous

/-- Continuity of `ProbabilityTheory.pathwiseTwoBarrierRegPos`. -/
theorem continuous_pathwiseTwoBarrierRegPos {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (pathwiseTwoBarrierRegPos α β b z₀ w) :=
  (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw).continuous_ℓPos

/-- Continuity of `ProbabilityTheory.pathwiseTwoBarrierRegNeg`. -/
theorem continuous_pathwiseTwoBarrierRegNeg {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (pathwiseTwoBarrierRegNeg α β b z₀ w) :=
  (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw).continuous_ℓNeg

/-- State-space confinement of `ProbabilityTheory.pathwiseTwoBarrierSDESolution`. -/
theorem pathwiseTwoBarrierSDESolution_mem_Icc {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    pathwiseTwoBarrierSDESolution α β b z₀ w t ∈ Icc α β :=
  (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw).mem_Icc t

/-- Initial value `pathwiseTwoBarrierSDESolution α β b z₀ w 0 = min β (max α z₀)`. -/
@[simp, grind =]
theorem pathwiseTwoBarrierSDESolution_apply_zero {α β : ℝ} (hαβ : α ≤ β) (b : ℝ → ℝ)
    (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseTwoBarrierSDESolution α β b z₀ w 0 = min β (max α z₀) := by
  have heq : (fun n ↦ picardTwoBarrierSDE α β b z₀ w n 0) =
      fun _ ↦ min β (max α z₀) := by
    ext n
    cases n with
    | zero => rfl
    | succ n =>
      rw [picardTwoBarrierSDE_succ]
      change RoughPath.twoBarrierReflect α β (drivingDriftNoise b z₀ w _) 0 = min β (max α z₀)
      rw [RoughPath.twoBarrierReflect_zero hαβ]
      simp [drivingDriftNoise]
  rw [pathwiseTwoBarrierSDESolution_apply, heq]
  exact tendsto_const_nhds.limUnder_eq

/-- Initial lower regulator value `pathwiseTwoBarrierRegPos α β b z₀ w 0 = max 0 (α - z₀)`. -/
@[simp, grind =]
theorem pathwiseTwoBarrierRegPos_zero (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseTwoBarrierRegPos α β b z₀ w 0 = max 0 (α - z₀) := by
  simp [pathwiseTwoBarrierRegPos_apply]

/-- Initial upper regulator value `pathwiseTwoBarrierRegNeg α β b z₀ w 0 = max 0 (z₀ - β)`. -/
@[simp, grind =]
theorem pathwiseTwoBarrierRegNeg_zero (α β : ℝ) (b : ℝ → ℝ) (z₀ : ℝ) (w : ℝ≥0 → ℝ) :
    pathwiseTwoBarrierRegNeg α β b z₀ w 0 = max 0 (z₀ - β) := by
  simp [pathwiseTwoBarrierRegNeg_apply]

/-- Monotonicity of `ProbabilityTheory.pathwiseTwoBarrierRegPos`. -/
theorem monotone_pathwiseTwoBarrierRegPos {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Monotone (pathwiseTwoBarrierRegPos α β b z₀ w) :=
  (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw).monotone_ℓPos

/-- Monotonicity of `ProbabilityTheory.pathwiseTwoBarrierRegNeg`. -/
theorem monotone_pathwiseTwoBarrierRegNeg {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Monotone (pathwiseTwoBarrierRegNeg α β b z₀ w) :=
  (solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw).monotone_ℓNeg

end Existence

section StieltjesAndAdapted

private lemma continuous_drivingDriftNoise_solution {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w)) := by
  have hsol := solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw
  exact continuous_drivingDriftNoise z₀ (continuousOn_of_lipschitzOn_Icc hK hb) hw
    hsol.continuous hsol.mem_Icc

private lemma eq_twoBarrierReflect_drivingDriftNoise_solution {α β K : ℝ} (hαβ : α < β)
    (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    pathwiseTwoBarrierSDESolution α β b z₀ w =
      RoughPath.twoBarrierReflect α β
        (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w)) := by
  have hsol := solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hw
  exact funext (hsol.eq_twoBarrierReflect hαβ (continuousOn_of_lipschitzOn_Icc hK hb) hw)

/-- Bundled `StieltjesFunction ℝ≥0` for the lower boundary regulator $\ell^+$. -/
noncomputable def pathwiseTwoBarrierStieltjesPos {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) : StieltjesFunction ℝ≥0 :=
  RoughPath.twoBarrierStieltjesPos α β hαβ
    (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w))
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw)

/-- Bundled `StieltjesFunction ℝ≥0` for the upper boundary regulator $\ell^-$. -/
noncomputable def pathwiseTwoBarrierStieltjesNeg {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) : StieltjesFunction ℝ≥0 :=
  RoughPath.twoBarrierStieltjesNeg α β hαβ
    (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w))
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw)

private lemma pathwiseTwoBarrierStieltjesPos_eq {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw =
      RoughPath.twoBarrierStieltjesPos α β hαβ
        (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w))
        (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw) := rfl

private lemma pathwiseTwoBarrierStieltjesNeg_eq {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw =
      RoughPath.twoBarrierStieltjesNeg α β hαβ
        (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w))
        (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw) := rfl

/-- Coercion of `ProbabilityTheory.pathwiseTwoBarrierStieltjesPos` to `ℝ≥0 → ℝ`. -/
lemma pathwiseTwoBarrierStieltjesPos_def {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    (pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw : ℝ≥0 → ℝ) =
      pathwiseTwoBarrierRegPos α β b z₀ w := by
  ext t
  rw [pathwiseTwoBarrierStieltjesPos_eq, RoughPath.twoBarrierStieltjesPos_apply,
    pathwiseTwoBarrierRegPos_apply]
  rfl

/-- Coercion of `ProbabilityTheory.pathwiseTwoBarrierStieltjesNeg` to `ℝ≥0 → ℝ`. -/
lemma pathwiseTwoBarrierStieltjesNeg_def {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    (pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw : ℝ≥0 → ℝ) =
      pathwiseTwoBarrierRegNeg α β b z₀ w := by
  ext t
  rw [pathwiseTwoBarrierStieltjesNeg_eq, RoughPath.twoBarrierStieltjesNeg_apply,
    pathwiseTwoBarrierRegNeg_apply]
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseTwoBarrierStieltjesPos`. -/
@[simp, grind =]
lemma pathwiseTwoBarrierStieltjesPos_apply {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw t =
      pathwiseTwoBarrierRegPos α β b z₀ w t := by
  rw [pathwiseTwoBarrierStieltjesPos_def]

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseTwoBarrierStieltjesNeg`. -/
@[simp, grind =]
lemma pathwiseTwoBarrierStieltjesNeg_apply {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw t =
      pathwiseTwoBarrierRegNeg α β b z₀ w t := by
  rw [pathwiseTwoBarrierStieltjesNeg_def]

/-- Atomlessness of `ProbabilityTheory.pathwiseTwoBarrierStieltjesPos`. -/
theorem measure_singleton_pathwiseTwoBarrierStieltjesPos {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    (pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw).measure {t} = 0 := by
  rw [pathwiseTwoBarrierStieltjesPos_eq]
  exact RoughPath.measure_singleton_twoBarrierStieltjesPos hαβ
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw) t

/-- Atomlessness of `ProbabilityTheory.pathwiseTwoBarrierStieltjesNeg`. -/
theorem measure_singleton_pathwiseTwoBarrierStieltjesNeg {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    (pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw).measure {t} = 0 := by
  rw [pathwiseTwoBarrierStieltjesNeg_eq]
  exact RoughPath.measure_singleton_twoBarrierStieltjesNeg hαβ
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw) t

/-- Lower-barrier support: $Z_s = \alpha$ almost everywhere with respect to
`pathwiseTwoBarrierStieltjesPos.measure`. -/
theorem ae_eq_alpha_pathwiseTwoBarrierStieltjesPos {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∀ᵐ s ∂(pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw).measure,
      pathwiseTwoBarrierSDESolution α β b z₀ w s = α := by
  rw [pathwiseTwoBarrierStieltjesPos_eq]
  have heq := eq_twoBarrierReflect_drivingDriftNoise_solution hαβ hK hb z₀ hw
  filter_upwards [RoughPath.ae_eq_alpha_twoBarrierStieltjesPos hαβ
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw)] with s hs
  exact (congrFun heq s).trans hs

/-- Upper-barrier support: $Z_s = \beta$ almost everywhere with respect to
`pathwiseTwoBarrierStieltjesNeg.measure`. -/
theorem ae_eq_beta_pathwiseTwoBarrierStieltjesNeg {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∀ᵐ s ∂(pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw).measure,
      pathwiseTwoBarrierSDESolution α β b z₀ w s = β := by
  rw [pathwiseTwoBarrierStieltjesNeg_eq]
  have heq := eq_twoBarrierReflect_drivingDriftNoise_solution hαβ hK hb z₀ hw
  filter_upwards [RoughPath.ae_eq_beta_twoBarrierStieltjesNeg hαβ
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw)] with s hs
  exact (congrFun heq s).trans hs

/-- Stieltjes boundary-support integral identity at the lower barrier $\alpha$:
$\int_{(0, T]} g(Z_s)\,\mathrm{d}\ell^+_s = g(\alpha)\,(\ell^+_T - \ell^+_0)$. -/
theorem setIntegral_comp_pathwiseTwoBarrierReflect_pos {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (g : ℝ → ℝ) (T : ℝ≥0) :
    ∫ s in Ioc (0 : ℝ≥0) T, g (pathwiseTwoBarrierSDESolution α β b z₀ w s)
      ∂(pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw).measure =
      g α * (pathwiseTwoBarrierRegPos α β b z₀ w T -
        pathwiseTwoBarrierRegPos α β b z₀ w 0) := by
  have heq := eq_twoBarrierReflect_drivingDriftNoise_solution hαβ hK hb z₀ hw
  rw [pathwiseTwoBarrierStieltjesPos_eq]
  have hid := RoughPath.setIntegral_comp_twoBarrierReflect_pos hαβ
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw) g T
  have hL : (fun s ↦ g (pathwiseTwoBarrierSDESolution α β b z₀ w s)) =
      fun s ↦ g (RoughPath.twoBarrierReflect α β
        (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w)) s) :=
    funext fun s ↦ congrArg g (congrFun heq s)
  have hreg : ∀ t : ℝ≥0, RoughPath.twoBarrierRegPos α β
      (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w)) t =
      pathwiseTwoBarrierRegPos α β b z₀ w t := fun t ↦
    (pathwiseTwoBarrierRegPos_apply α β b z₀ w t).symm
  rw [hL, hid, hreg T, hreg 0]

/-- Stieltjes boundary-support integral identity at the upper barrier $\beta$:
$\int_{(0, T]} g(Z_s)\,\mathrm{d}\ell^-_s = g(\beta)\,(\ell^-_T - \ell^-_0)$. -/
theorem setIntegral_comp_pathwiseTwoBarrierReflect_neg {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K)
    {b : ℝ → ℝ} (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (g : ℝ → ℝ) (T : ℝ≥0) :
    ∫ s in Ioc (0 : ℝ≥0) T, g (pathwiseTwoBarrierSDESolution α β b z₀ w s)
      ∂(pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw).measure =
      g β * (pathwiseTwoBarrierRegNeg α β b z₀ w T -
        pathwiseTwoBarrierRegNeg α β b z₀ w 0) := by
  have heq := eq_twoBarrierReflect_drivingDriftNoise_solution hαβ hK hb z₀ hw
  rw [pathwiseTwoBarrierStieltjesNeg_eq]
  have hid := RoughPath.setIntegral_comp_twoBarrierReflect_neg hαβ
    (continuous_drivingDriftNoise_solution hαβ hK hb z₀ hw) g T
  have hL : (fun s ↦ g (pathwiseTwoBarrierSDESolution α β b z₀ w s)) =
      fun s ↦ g (RoughPath.twoBarrierReflect α β
        (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w)) s) :=
    funext fun s ↦ congrArg g (congrFun heq s)
  have hreg : ∀ t : ℝ≥0, RoughPath.twoBarrierRegNeg α β
      (drivingDriftNoise b z₀ w (pathwiseTwoBarrierSDESolution α β b z₀ w)) t =
      pathwiseTwoBarrierRegNeg α β b z₀ w t := fun t ↦
    (pathwiseTwoBarrierRegNeg_apply α β b z₀ w t).symm
  rw [hL, hid, hreg T, hreg 0]

/-- Boundary-indicator Stieltjes integral at the lower barrier $\alpha$. -/
theorem setIntegral_indicator_singleton_pathwiseTwoBarrierReflect_pos {α β K : ℝ} (hαβ : α < β)
    (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∫ s in Ioc (0 : ℝ≥0) T,
      ({α} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (pathwiseTwoBarrierSDESolution α β b z₀ w s)
      ∂(pathwiseTwoBarrierStieltjesPos hαβ hK hb z₀ hw).measure =
      pathwiseTwoBarrierRegPos α β b z₀ w T - pathwiseTwoBarrierRegPos α β b z₀ w 0 := by
  simpa using setIntegral_comp_pathwiseTwoBarrierReflect_pos hαβ hK hb z₀ hw
    (({α} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) T

/-- Boundary-indicator Stieltjes integral at the upper barrier $\beta$. -/
theorem setIntegral_indicator_singleton_pathwiseTwoBarrierReflect_neg {α β K : ℝ} (hαβ : α < β)
    (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|)
    (z₀ : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∫ s in Ioc (0 : ℝ≥0) T,
      ({β} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (pathwiseTwoBarrierSDESolution α β b z₀ w s)
      ∂(pathwiseTwoBarrierStieltjesNeg hαβ hK hb z₀ hw).measure =
      pathwiseTwoBarrierRegNeg α β b z₀ w T - pathwiseTwoBarrierRegNeg α β b z₀ w 0 := by
  simpa using setIntegral_comp_pathwiseTwoBarrierReflect_neg hαβ hK hb z₀ hw
    (({β} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) T

private lemma stronglyAdapted_drivingDriftNoise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β : ℝ} (hαβ : α ≤ β) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc α β)) (z₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW_adap : StronglyAdapted ℱ W) {Z : ℝ≥0 → Ω → ℝ} (hZ_adap : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) (hZ_mem : ∀ ω t, Z t ω ∈ Icc α β) :
    StronglyAdapted ℱ (fun t ω ↦ drivingDriftNoise b z₀ (fun s ↦ W s ω) (fun s ↦ Z s ω) t) := by
  let btilde : ℝ → ℝ := fun y ↦ b (Set.projIcc α β hαβ y : ℝ)
  have hbtilde_cont : Continuous btilde :=
    hb.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun y ↦ (Set.projIcc α β hαβ y).2
  have hprog : IsStronglyProgressive ℱ (fun s ω ↦ b (Z s ω)) := by
    refine StronglyAdapted.isStronglyProgressive_of_isRightContinuous (fun s ↦ ?_) fun ω ↦
      (hb.comp_continuous (hZ_cont ω) (hZ_mem ω)).isRightContinuous
    have heq : (fun ω ↦ b (Z s ω)) = fun ω ↦ btilde (Z s ω) := funext fun ω ↦ by
      dsimp [btilde]; rw [Set.projIcc_of_mem hαβ (hZ_mem ω s)]
    change StronglyMeasurable[ℱ s] (fun ω ↦ b (Z s ω))
    rw [heq]
    exact hbtilde_cont.comp_stronglyMeasurable (hZ_adap s)
  intro t
  have hW0 : StronglyMeasurable[ℱ t] (W 0) := (hW_adap 0).mono (ℱ.mono (by positivity))
  exact (stronglyMeasurable_const.add (hprog.stronglyAdapted_timeIntegral t)).add
    ((hW_adap t).sub hW0)

private lemma stronglyAdapted_picardTwoBarrierSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β : ℝ} (hαβ : α < β) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc α β)) (z₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW_adap : StronglyAdapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    ∀ n : ℕ, StronglyAdapted ℱ
      (fun t ω ↦ picardTwoBarrierSDE α β b z₀ (fun s ↦ W s ω) n t)
  | 0 => fun _ ↦ stronglyMeasurable_const
  | n + 1 => by
    have ih := stronglyAdapted_picardTwoBarrierSDE hαβ hb z₀ hW_adap hW_cont n
    have hD_adap := stronglyAdapted_drivingDriftNoise hαβ.le hb z₀ hW_adap ih
      (fun ω ↦ continuous_picardTwoBarrierSDE hαβ hb z₀ (hW_cont ω) n)
      (fun ω t ↦ picardTwoBarrierSDE_mem_Icc hαβ hb z₀ (hW_cont ω) n t)
    have hD_cont : ∀ ω, Continuous (fun t ↦ drivingDriftNoise b z₀ (fun s ↦ W s ω)
        (picardTwoBarrierSDE α β b z₀ (fun s ↦ W s ω) n) t) := fun ω ↦
      continuous_drivingDriftNoise z₀ hb (hW_cont ω)
        (continuous_picardTwoBarrierSDE hαβ hb z₀ (hW_cont ω) n)
        (picardTwoBarrierSDE_mem_Icc hαβ hb z₀ (hW_cont ω) n)
    simpa [picardTwoBarrierSDE_succ, drivingDriftNoise] using
      RoughPath.StronglyAdapted.twoBarrierReflect hαβ hD_adap hD_cont

/-- Strong $(\mathcal{F}_t)$-adaptedness of `ProbabilityTheory.pathwiseTwoBarrierSDESolution`.
-/
theorem stronglyAdapted_pathwiseTwoBarrierSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|) (z₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ
      (fun t ω ↦ pathwiseTwoBarrierSDESolution α β b z₀ (fun s ↦ W s ω) t) := by
  have hb_cont := continuousOn_of_lipschitzOn_Icc hK hb
  have hadap_pic := stronglyAdapted_picardTwoBarrierSDE hαβ hb_cont z₀ hW_adap hW_cont
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact stronglyMeasurable_of_tendsto atTop (fun n ↦ hadap_pic n t)
    (tendsto_pi_nhds.mpr fun ω ↦ (tendstoUniformlyOn_picardTwoBarrierSDE hαβ hK hb z₀
      (hW_cont ω) t).tendsto_at ⟨by positivity, le_rfl⟩)

/-- Strong $(\mathcal{F}_t)$-adaptedness of `ProbabilityTheory.pathwiseTwoBarrierRegPos`. -/
theorem stronglyAdapted_pathwiseTwoBarrierRegPos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|) (z₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ
      (fun t ω ↦ pathwiseTwoBarrierRegPos α β b z₀ (fun s ↦ W s ω) t) := by
  have hD_adap := stronglyAdapted_drivingDriftNoise hαβ.le (continuousOn_of_lipschitzOn_Icc hK hb)
    z₀ hW_adap (stronglyAdapted_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hW_adap hW_cont)
    (fun ω ↦ continuous_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ (hW_cont ω))
    (fun ω t ↦ pathwiseTwoBarrierSDESolution_mem_Icc hαβ hK hb z₀ (hW_cont ω) t)
  have hD_cont : ∀ ω, Continuous (fun t ↦ drivingDriftNoise b z₀ (fun s ↦ W s ω)
      (pathwiseTwoBarrierSDESolution α β b z₀ (fun s ↦ W s ω)) t) := fun ω ↦
    continuous_drivingDriftNoise_solution hαβ hK hb z₀ (hW_cont ω)
  simpa [pathwiseTwoBarrierRegPos_apply, drivingDriftNoise] using
    RoughPath.StronglyAdapted.twoBarrierRegPos hαβ hD_adap hD_cont

/-- Strong $(\mathcal{F}_t)$-adaptedness of `ProbabilityTheory.pathwiseTwoBarrierRegNeg`. -/
theorem stronglyAdapted_pathwiseTwoBarrierRegNeg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α β K : ℝ} (hαβ : α < β) (hK : 0 ≤ K) {b : ℝ → ℝ}
    (hb : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |b x - b y| ≤ K * |x - y|) (z₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ
      (fun t ω ↦ pathwiseTwoBarrierRegNeg α β b z₀ (fun s ↦ W s ω) t) := by
  have hD_adap := stronglyAdapted_drivingDriftNoise hαβ.le (continuousOn_of_lipschitzOn_Icc hK hb)
    z₀ hW_adap (stronglyAdapted_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ hW_adap hW_cont)
    (fun ω ↦ continuous_pathwiseTwoBarrierSDESolution hαβ hK hb z₀ (hW_cont ω))
    (fun ω t ↦ pathwiseTwoBarrierSDESolution_mem_Icc hαβ hK hb z₀ (hW_cont ω) t)
  have hD_cont : ∀ ω, Continuous (fun t ↦ drivingDriftNoise b z₀ (fun s ↦ W s ω)
      (pathwiseTwoBarrierSDESolution α β b z₀ (fun s ↦ W s ω)) t) := fun ω ↦
    continuous_drivingDriftNoise_solution hαβ hK hb z₀ (hW_cont ω)
  simpa [pathwiseTwoBarrierRegNeg_apply, drivingDriftNoise] using
    RoughPath.StronglyAdapted.twoBarrierRegNeg hαβ hD_adap hD_cont

end StieltjesAndAdapted

section Witnesses

/-- Zero-drift reduction: when $b = 0$, $\alpha < \beta$, and $w$ is continuous,
`ProbabilityTheory.pathwiseTwoBarrierSDESolution` reduces directly to
`RoughPath.twoBarrierReflect`. -/
theorem pathwiseTwoBarrierSDESolution_zero_drift {α β : ℝ} (hαβ : α < β) (z₀ : ℝ)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    pathwiseTwoBarrierSDESolution α β 0 z₀ w =
      RoughPath.twoBarrierReflect α β (fun t ↦ z₀ + (w t - w 0)) := by
  have h0 : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |(0 : ℝ → ℝ) x - (0 : ℝ → ℝ) y| ≤ 0 * |x - y| :=
    fun _ _ _ _ ↦ by simp
  have heq := eq_twoBarrierReflect_drivingDriftNoise_solution hαβ le_rfl h0 z₀ hw
  ext t
  have hfun : drivingDriftNoise 0 z₀ w (pathwiseTwoBarrierSDESolution α β 0 z₀ w) =
      fun u ↦ z₀ + (w u - w 0) := funext fun u ↦ by simp [drivingDriftNoise]
  rw [congrFun heq t, hfun]

/-- Non-vacuity positive witness with nonzero linear drift $b(y) = y$ on $[0, 1]$. -/
theorem solvesPathwiseTwoBarrierSDE_linear_drift_witness :
    ∃ Z ℓPos ℓNeg : ℝ≥0 → ℝ,
      SolvesPathwiseTwoBarrierSDE 0 1 id (1 / 2)
        (fun t : ℝ≥0 ↦ 4 * (t : ℝ) ^ 2 - 4 * (t : ℝ)) Z ℓPos ℓNeg ∧
        Z 0 = 1 / 2 ∧ (∀ t : ℝ≥0, Z t ∈ Icc 0 1) := by
  have hK : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |id x - id y| ≤ 1 * |x - y| :=
    fun x _ y _ ↦ by simp
  let w : ℝ≥0 → ℝ := fun t ↦ 4 * (t : ℝ) ^ 2 - 4 * (t : ℝ)
  have hw : Continuous w := by fun_prop
  refine ⟨pathwiseTwoBarrierSDESolution 0 1 id (1 / 2) w,
    pathwiseTwoBarrierRegPos 0 1 id (1 / 2) w,
    pathwiseTwoBarrierRegNeg 0 1 id (1 / 2) w,
    solvesPathwiseTwoBarrierSDE_pathwiseTwoBarrierSDESolution (by norm_num) zero_le_one hK
      (1 / 2) hw, ?_, ?_⟩
  · rw [pathwiseTwoBarrierSDESolution_apply_zero (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  · exact pathwiseTwoBarrierSDESolution_mem_Icc (by norm_num) zero_le_one hK (1 / 2) hw

/-- Sharpness of $\alpha \le \beta$: whenever $\beta < \alpha$, no triple solves
`ProbabilityTheory.SolvesPathwiseTwoBarrierSDE`. -/
theorem not_solvesPathwiseTwoBarrierSDE_of_lt {α β : ℝ} (hβα : β < α) (b : ℝ → ℝ) (z₀ : ℝ)
    (w Z ℓPos ℓNeg : ℝ≥0 → ℝ) :
    ¬ SolvesPathwiseTwoBarrierSDE α β b z₀ w Z ℓPos ℓNeg := by
  intro h
  obtain ⟨h1, h2⟩ := h.mem_Icc 0
  linarith

/-- Non-tautology negative witness on $[0, 1]$: $(0, 0, 0)$ is not a solution for $b = \mathrm{id}$,
$z_0 = 0$, $w(t) = t$. -/
theorem not_solvesPathwiseTwoBarrierSDE_const_id :
    ¬ SolvesPathwiseTwoBarrierSDE 0 1 id 0 (fun t : ℝ≥0 ↦ (t : ℝ)) 0 0 0 := by
  intro h
  have h1 := h.eq_at 1
  simp only [Pi.zero_apply, NNReal.coe_one, NNReal.coe_zero, id_eq, zero_add,
    intervalIntegral.integral_zero, sub_zero, add_zero] at h1
  norm_num at h1

end Witnesses

end ProbabilityTheory
