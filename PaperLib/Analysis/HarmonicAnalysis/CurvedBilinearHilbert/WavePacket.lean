module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Curved Wave-Packet Discretization, Stationary-Phase Families, and Model Trilinear Forms

Canonical carriers and properties (under standard Lean axioms) for dyadic wave-packet cutoffs,
Legendre
stationary-phase kernels, scale-uniform curved stationary-phase families, and summed model
trilinear forms used in time-frequency analysis along non-flat curves.

## Main declarations

* `MeasureTheory.frequencyAnnulus`, `MeasureTheory.IsWavePacketCutoff`,
  `MeasureTheory.modelBumpAtOne`, `MeasureTheory.modelWavePacketCutoff`,
  `MeasureTheory.IsStationaryPhaseCutoff`.
* `MeasureTheory.fourierTransformPaper`, `MeasureTheory.invFourierTransformPaper`,
  `MeasureTheory.convOp`, `MeasureTheory.convOp_reflect_right`.
* `MeasureTheory.dyadicIndexSet`, `MeasureTheory.wavePacketPhiScale`,
  `MeasureTheory.wavePacketPhiFreq`, `MeasureTheory.stationaryPhaseTheta`,
  `MeasureTheory.stationaryPhasePsiMain`.
* `MeasureTheory.curvedPhaseOpenAnnulus`, `MeasureTheory.curvedPhaseActiveAnnulus`,
  `MeasureTheory.IsCurvedStationaryPhase`, `MeasureTheory.IsUniformCurvedStationaryPhaseFamily`,
  `MeasureTheory.isCurvedStationaryPhase_id_modelWavePacketCutoff`,
  `MeasureTheory.IsCurvedStationaryPhase.isUniformCurvedStationaryPhaseFamily_const`,
  `MeasureTheory.not_isCurvedStationaryPhase_log`.
* `MeasureTheory.wavePacketTrilinearPiece`, `MeasureTheory.generalWavePacketFamilyPiece`,
  `MeasureTheory.curvedWavePacketFamilyPiece`, `MeasureTheory.curvedWavePacketPiece`,
  `MeasureTheory.trilinearFormPiece`, `MeasureTheory.trilinearFormPos`,
  `MeasureTheory.trilinearFormPosTail`, `MeasureTheory.trilinearFormPosFinset`,
  `MeasureTheory.trilinearFormNeg`, `MeasureTheory.trilinearFormNegTail`,
  `MeasureTheory.trilinearFormScaleM`, `MeasureTheory.trilinearFormTwoSidedTail`,
  `MeasureTheory.trilinearFormScaleMTail`, `MeasureTheory.trilinearFormSeriesTail`,
  `MeasureTheory.trilinearFormLambda`, `MeasureTheory.midpointL2DecayFactor`.
-/

@[expose] public section

namespace MeasureTheory

section CutoffsAndConvolutions

open Filter Set intervalIntegral
open scoped Topology ContDiff

/-- The frequency annulus $\{x \in \mathbb{R} \mid \frac{1}{10} < |x| < 10\}$. -/
def frequencyAnnulus : Set ℝ := {x : ℝ | (1 : ℝ) / 10 < |x| ∧ |x| < 10}

lemma frequencyAnnulus_def : frequencyAnnulus = {x : ℝ | (1 : ℝ) / 10 < |x| ∧ |x| < 10} := rfl

@[simp, grind =] lemma mem_frequencyAnnulus_iff {x : ℝ} :
    x ∈ frequencyAnnulus ↔ (1 : ℝ) / 10 < |x| ∧ |x| < 10 := Iff.rfl

lemma zero_notMem_frequencyAnnulus : (0 : ℝ) ∉ frequencyAnnulus := by
  simp [mem_frequencyAnnulus_iff]

lemma frequencyAnnulus_subset_Icc : frequencyAnnulus ⊆ Set.Icc (-10) 10 := fun _ hx ↦
  let h := abs_lt.mp hx.2; ⟨h.1.le, h.2.le⟩

/-- Smooth wave-packet cutoff $\phi \in C^\infty(\mathbb{R})$ supported in `frequencyAnnulus`. -/
def IsWavePacketCutoff (ϕ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ϕ ∧ Function.support ϕ ⊆ frequencyAnnulus

@[simp, grind =] lemma isWavePacketCutoff_iff {ϕ : ℝ → ℂ} :
    IsWavePacketCutoff ϕ ↔ ContDiff ℝ (⊤ : ℕ∞) ϕ ∧ Function.support ϕ ⊆ frequencyAnnulus :=
  Iff.rfl

lemma IsWavePacketCutoff.contDiff {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) :
    ContDiff ℝ (⊤ : ℕ∞) ϕ := hϕ.1

lemma IsWavePacketCutoff.support_subset {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) :
    Function.support ϕ ⊆ frequencyAnnulus := hϕ.2

lemma IsWavePacketCutoff.hasCompactSupport {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) :
    HasCompactSupport ϕ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (hϕ.support_subset.trans frequencyAnnulus_subset_Icc)

lemma IsWavePacketCutoff.apply_eq_zero_of_notMem {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ)
    {x : ℝ} (hx : x ∉ frequencyAnnulus) : ϕ x = 0 := by
  by_contra hne; exact hx (hϕ.support_subset hne)

lemma IsWavePacketCutoff.apply_zero {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) : ϕ 0 = 0 :=
  hϕ.apply_eq_zero_of_notMem zero_notMem_frequencyAnnulus

/-- Smooth bump centered at $1 \in \mathbb{R}$ with inner radius $1/4$ and outer radius $1/2$. -/
noncomputable def modelBumpAtOne : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩

/-- Non-zero smooth wave-packet cutoff supported in $(\frac{1}{2}, \frac{3}{2})$, $1$ at $1$. -/
noncomputable def modelWavePacketCutoff (x : ℝ) : ℂ := (modelBumpAtOne x : ℂ)

lemma modelWavePacketCutoff_def (x : ℝ) : modelWavePacketCutoff x = (modelBumpAtOne x : ℂ) := rfl

@[simp, grind =] lemma modelWavePacketCutoff_one : modelWavePacketCutoff 1 = 1 := by
  rw [modelWavePacketCutoff_def,
    modelBumpAtOne.one_of_mem_closedBall (Metric.mem_closedBall_self modelBumpAtOne.rIn_pos.le),
    Complex.ofReal_one]

theorem isWavePacketCutoff_modelWavePacketCutoff : IsWavePacketCutoff modelWavePacketCutoff := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ modelBumpAtOne)
    exact Complex.ofRealCLM.contDiff.comp modelBumpAtOne.contDiff
  · have hreal : x ∈ Function.support modelBumpAtOne := fun h0 ↦
      hx (by simp [modelWavePacketCutoff_def, h0])
    rw [modelBumpAtOne.support_eq, Metric.mem_ball, Real.dist_eq] at hreal
    have hb := abs_lt.mp (show |x - 1| < 1 / 2 from hreal)
    rw [mem_frequencyAnnulus_iff, abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩

theorem not_isWavePacketCutoff_const_one : ¬ IsWavePacketCutoff (fun _ ↦ 1) :=
  fun h ↦ one_ne_zero h.apply_zero

/-- Fourier transform $\hat{f}(\xi) := \int_{\mathbb{R}} f(x) e^{-i \xi x} \, dx$. -/
noncomputable def fourierTransformPaper (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))

lemma fourierTransformPaper_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierTransformPaper f ξ = ∫ x : ℝ, f x * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := rfl

/-- Inverse Fourier transform $\check{m}(x) := \int_{\mathbb{R}} m(\xi) e^{i \xi x} \, d\xi$. -/
noncomputable def invFourierTransformPaper (m : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))

lemma invFourierTransformPaper_def (m : ℝ → ℂ) (x : ℝ) :
    invFourierTransformPaper m x =
      ∫ ξ : ℝ, m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) := rfl

/-- Convolution $(f * g)(x) := \int_{\mathbb{R}} f(x - y) g(y) \, dy$. -/
noncomputable def convOp (f g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y : ℝ, f (x - y) * g y

lemma convOp_def (f g : ℝ → ℂ) (x : ℝ) : convOp f g x = ∫ y : ℝ, f (x - y) * g y := rfl

theorem convOp_eq_integral_mul_sub (f g : ℝ → ℂ) (x : ℝ) :
    convOp f g x = ∫ y : ℝ, f y * g (x - y) := by
  rw [convOp_def]
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y : ℝ ↦ f y * g (x - y)) volume x

theorem convOp_comm (f g : ℝ → ℂ) (x : ℝ) : convOp f g x = convOp g f x := by
  rw [convOp_eq_integral_mul_sub, convOp_def]; congr 1 with y; exact mul_comm _ _

@[simp, grind =] lemma convOp_zero_left (g : ℝ → ℂ) (x : ℝ) : convOp 0 g x = 0 := by
  simp [convOp_def]

@[simp, grind =] lemma convOp_zero_right (f : ℝ → ℂ) (x : ℝ) : convOp f 0 x = 0 := by
  simp [convOp_def]

lemma convOp_add_left {f₁ f₂ g : ℝ → ℂ} {x : ℝ}
    (h₁ : Integrable (fun y ↦ f₁ (x - y) * g y)) (h₂ : Integrable (fun y ↦ f₂ (x - y) * g y)) :
    convOp (f₁ + f₂) g x = convOp f₁ g x + convOp f₂ g x := by
  simp only [convOp_def, Pi.add_apply, add_mul]; exact integral_add h₁ h₂

@[simp] lemma convOp_smul_left (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    convOp (c • f) g x = c * convOp f g x := by
  simp only [convOp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma convOp_add_right {f g₁ g₂ : ℝ → ℂ} {x : ℝ}
    (h₁ : Integrable (fun y ↦ f (x - y) * g₁ y)) (h₂ : Integrable (fun y ↦ f (x - y) * g₂ y)) :
    convOp f (g₁ + g₂) x = convOp f g₁ x + convOp f g₂ x := by
  simp only [convOp_def, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

@[simp] lemma convOp_smul_right (c : ℂ) (f g : ℝ → ℂ) (x : ℝ) :
    convOp f (c • g) x = c * convOp f g x := by
  rw [convOp_comm, convOp_smul_left, convOp_comm]

/-- Reflection identity $(h * (K \circ (-\cdot)))(x) = ((h \circ (-\cdot)) * K)(-x)$. -/
theorem convOp_reflect_right (h K : ℝ → ℂ) (x : ℝ) :
    convOp h (fun y ↦ K (-y)) x = convOp (fun y ↦ h (-y)) K (-x) := by
  rw [convOp_def, convOp_def, ← integral_neg_eq_self (fun y : ℝ ↦ h (-(-x - y)) * K y) volume]
  congr 1 with y; congr 2; ring

/-- Dyadic index set $[2^m, 2^{m+1}) \cap \mathbb{N}$ of cardinality $2^m$. -/
def dyadicIndexSet (m : ℕ) : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))

lemma dyadicIndexSet_def (m : ℕ) : dyadicIndexSet m = Finset.Ico (2 ^ m) (2 ^ (m + 1)) := rfl

@[simp, grind =] lemma mem_dyadicIndexSet_iff {m p₀ : ℕ} :
    p₀ ∈ dyadicIndexSet m ↔ 2 ^ m ≤ p₀ ∧ p₀ < 2 ^ (m + 1) := Finset.mem_Ico

@[simp, grind =] lemma card_dyadicIndexSet (m : ℕ) : (dyadicIndexSet m).card = 2 ^ m := by
  rw [dyadicIndexSet_def, Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]

lemma dyadicIndexSet_nonempty (m : ℕ) : (dyadicIndexSet m).Nonempty := by
  rw [← Finset.card_pos, card_dyadicIndexSet]; positivity

lemma pos_of_mem_dyadicIndexSet {m p₀ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) : 0 < p₀ :=
  lt_of_lt_of_le (by positivity) (mem_dyadicIndexSet_iff.mp hp₀).1

/-- Scale-$k$ wave packet $\phi_k(\xi) := \phi(\xi / 2^k)$. -/
noncomputable def wavePacketPhiScale (ϕ : ℝ → ℂ) (k : ℤ) (ξ : ℝ) : ℂ := ϕ (ξ / (2 : ℝ) ^ k)

lemma wavePacketPhiScale_def (ϕ : ℝ → ℂ) (k : ℤ) (ξ : ℝ) :
    wavePacketPhiScale ϕ k ξ = ϕ (ξ / (2 : ℝ) ^ k) := rfl

@[simp, grind =] lemma wavePacketPhiScale_zero (ϕ : ℝ → ℂ) (ξ : ℝ) :
    wavePacketPhiScale ϕ 0 ξ = ϕ ξ := by simp [wavePacketPhiScale_def]

private lemma integral_eq_mul_integral_comp_mul_left (F : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ ξ : ℝ, F ξ) = ((a : ℝ) : ℂ) * ∫ ξ : ℝ, F (a * ξ) := by
  rw [Measure.integral_comp_mul_left F a, abs_of_pos (inv_pos.mpr ha), Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

theorem invFourierTransformPaper_wavePacketPhiScale (ϕ : ℝ → ℂ) (k : ℤ) (x : ℝ) :
    invFourierTransformPaper (wavePacketPhiScale ϕ k) x =
      (((2 : ℝ) ^ k : ℝ) : ℂ) * invFourierTransformPaper ϕ ((2 : ℝ) ^ k * x) := by
  have hpow : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  rw [invFourierTransformPaper_def, invFourierTransformPaper_def,
    integral_eq_mul_integral_comp_mul_left _ hpow]
  congr 1; congr 1 with ξ
  rw [wavePacketPhiScale_def, mul_div_cancel_left₀ ξ hpow.ne']; congr 2; push_cast; ring

/-- Frequency-shifted wave packet $\phi_{j, p_0}(\eta) := \phi(\gamma'(2^{-j}) \eta / 2^j - p_0)$
at scale $(j, p_0)$. -/
noncomputable def wavePacketPhiFreq (γ : ℝ → ℝ) (ϕ : ℝ → ℂ) (j : ℤ) (p₀ : ℝ) (η : ℝ) : ℂ :=
  ϕ (deriv γ ((2 : ℝ) ^ (-j)) * η / (2 : ℝ) ^ j - p₀)

lemma wavePacketPhiFreq_def (γ : ℝ → ℝ) (ϕ : ℝ → ℂ) (j : ℤ) (p₀ : ℝ) (η : ℝ) :
    wavePacketPhiFreq γ ϕ j p₀ η = ϕ (deriv γ ((2 : ℝ) ^ (-j)) * η / (2 : ℝ) ^ j - p₀) := rfl

lemma wavePacketPhiFreq_neg_curve (γ : ℝ → ℝ) (ϕ : ℝ → ℂ) (j : ℤ) (p₀ η : ℝ) :
    wavePacketPhiFreq (-γ) ϕ j p₀ (-η) = wavePacketPhiFreq γ ϕ j p₀ η := by
  simp only [wavePacketPhiFreq_def, deriv.neg, neg_mul_neg]

/-- Spatial reflection of the inverse Fourier transform of `wavePacketPhiFreq` coincides with
replacing the curve $\gamma$ by $-\gamma$. -/
theorem invFourierTransformPaper_wavePacketPhiFreq_neg_arg
    (γ : ℝ → ℝ) (ϕ : ℝ → ℂ) (j : ℤ) (p₀ y : ℝ) :
    invFourierTransformPaper (wavePacketPhiFreq γ ϕ j p₀) (-y) =
      invFourierTransformPaper (wavePacketPhiFreq (-γ) ϕ j p₀) y := by
  rw [invFourierTransformPaper_def, invFourierTransformPaper_def,
    ← integral_neg_eq_self (fun η : ℝ ↦
      wavePacketPhiFreq (-γ) ϕ j p₀ η * Complex.exp (Complex.I * (η : ℂ) * (y : ℂ))) volume]
  congr 1 with η
  rw [wavePacketPhiFreq_neg_curve]
  congr 2
  push_cast
  ring

/-- Stationary-phase function $\vartheta_{p_0}(u) := p_0 \int_0^{r^{-1}(u)} t r'(t) \, dt$. -/
noncomputable def stationaryPhaseTheta (r rInv : ℝ → ℝ) (p₀ u : ℝ) : ℝ :=
  p₀ * ∫ t in (0 : ℝ)..(rInv u), t * deriv r t

lemma stationaryPhaseTheta_def (r rInv : ℝ → ℝ) (p₀ u : ℝ) :
    stationaryPhaseTheta r rInv p₀ u = p₀ * ∫ t in (0 : ℝ)..(rInv u), t * deriv r t := rfl

@[simp, grind =] lemma stationaryPhaseTheta_zero_left (r rInv : ℝ → ℝ) (u : ℝ) :
    stationaryPhaseTheta r rInv 0 u = 0 := by simp [stationaryPhaseTheta_def]

theorem hasDerivAt_stationaryPhaseTheta {r rInv : ℝ → ℝ} {p₀ u d_inv : ℝ}
    (hcont : Continuous (fun t ↦ t * deriv r t))
    (hinv : HasDerivAt rInv d_inv u) (hchain : deriv r (rInv u) * d_inv = 1) :
    HasDerivAt (stationaryPhaseTheta r rInv p₀) (p₀ * rInv u) u := by
  have hint : HasDerivAt (fun w ↦ ∫ t in (0 : ℝ)..w, t * deriv r t)
      (rInv u * deriv r (rInv u)) (rInv u) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (rInv u))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (rInv u))) hcont.continuousAt
  have hcomp := (hint.comp u hinv).const_mul p₀
  rwa [show p₀ * (rInv u * deriv r (rInv u) * d_inv) = p₀ * rInv u by
    rw [mul_assoc (rInv u), hchain, mul_one]] at hcomp

theorem deriv_stationaryPhaseTheta {r rInv : ℝ → ℝ} {p₀ u d_inv : ℝ}
    (hcont : Continuous (fun t ↦ t * deriv r t))
    (hinv : HasDerivAt rInv d_inv u) (hchain : deriv r (rInv u) * d_inv = 1) :
    deriv (stationaryPhaseTheta r rInv p₀) u = p₀ * rInv u :=
  (hasDerivAt_stationaryPhaseTheta hcont hinv hchain).deriv

/-- Main stationary-phase kernel
$2^j e^{i \vartheta_{p_0}(2^j x)} \phi^*(\frac{p_0}{2^m} r^{-1}(2^j x))$. -/
noncomputable def stationaryPhasePsiMain (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ)
    (m : ℕ) (p₀ : ℝ) (j : ℤ) (x : ℝ) : ℂ :=
  (((2 : ℝ) ^ j : ℝ) : ℂ) *
    Complex.exp (Complex.I * (stationaryPhaseTheta r rInv p₀ ((2 : ℝ) ^ j * x) : ℂ)) *
    ϕStar ((p₀ / (2 : ℝ) ^ m) * rInv ((2 : ℝ) ^ j * x))

lemma stationaryPhasePsiMain_def (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ)
    (m : ℕ) (p₀ : ℝ) (j : ℤ) (x : ℝ) :
    stationaryPhasePsiMain r rInv ϕStar m p₀ j x = (((2 : ℝ) ^ j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (stationaryPhaseTheta r rInv p₀ ((2 : ℝ) ^ j * x) : ℂ)) *
      ϕStar ((p₀ / (2 : ℝ) ^ m) * rInv ((2 : ℝ) ^ j * x)) := rfl

@[simp] theorem norm_stationaryPhasePsiMain (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ)
    (m : ℕ) (p₀ : ℝ) (j : ℤ) (x : ℝ) :
    ‖stationaryPhasePsiMain r rInv ϕStar m p₀ j x‖ =
      (2 : ℝ) ^ j * ‖ϕStar ((p₀ / (2 : ℝ) ^ m) * rInv ((2 : ℝ) ^ j * x))‖ := by
  rw [stationaryPhasePsiMain_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (zpow_pos two_pos j).le, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Predicate asserting that $\phi^* \in C_0^\infty(\mathbb{R})$ is supported away from $0$. -/
def IsStationaryPhaseCutoff (ϕStar : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ϕStar ∧ HasCompactSupport ϕStar ∧ (0 : ℝ) ∉ tsupport ϕStar

@[simp, grind =] lemma isStationaryPhaseCutoff_iff {ϕStar : ℝ → ℂ} :
    IsStationaryPhaseCutoff ϕStar ↔
      ContDiff ℝ (⊤ : ℕ∞) ϕStar ∧ HasCompactSupport ϕStar ∧ (0 : ℝ) ∉ tsupport ϕStar := Iff.rfl

lemma IsStationaryPhaseCutoff.contDiff {ϕStar : ℝ → ℂ} (hϕ : IsStationaryPhaseCutoff ϕStar) :
    ContDiff ℝ (⊤ : ℕ∞) ϕStar := hϕ.1

lemma IsStationaryPhaseCutoff.hasCompactSupport {ϕStar : ℝ → ℂ}
    (hϕ : IsStationaryPhaseCutoff ϕStar) : HasCompactSupport ϕStar := hϕ.2.1

lemma IsStationaryPhaseCutoff.zero_notMem_tsupport {ϕStar : ℝ → ℂ}
    (hϕ : IsStationaryPhaseCutoff ϕStar) : (0 : ℝ) ∉ tsupport ϕStar := hϕ.2.2

lemma IsStationaryPhaseCutoff.apply_zero {ϕStar : ℝ → ℂ}
    (hϕ : IsStationaryPhaseCutoff ϕStar) : ϕStar 0 = 0 := by
  by_contra hne; exact hϕ.zero_notMem_tsupport (subset_tsupport ϕStar hne)

theorem IsWavePacketCutoff.isStationaryPhaseCutoff {ϕ : ℝ → ℂ} (hϕ : IsWavePacketCutoff ϕ) :
    IsStationaryPhaseCutoff ϕ := by
  refine ⟨hϕ.contDiff, hϕ.hasCompactSupport, fun h0 ↦ ?_⟩
  have hle : (1 : ℝ) / 10 ≤ |(0 : ℝ)| := closure_minimal (fun _ hx ↦ (hϕ.support_subset hx).1.le)
    (isClosed_le continuous_const continuous_abs) h0
  norm_num at hle

theorem isStationaryPhaseCutoff_modelWavePacketCutoff :
    IsStationaryPhaseCutoff modelWavePacketCutoff :=
  isWavePacketCutoff_modelWavePacketCutoff.isStationaryPhaseCutoff

theorem not_isStationaryPhaseCutoff_const_one : ¬ IsStationaryPhaseCutoff (fun _ ↦ 1) :=
  fun h ↦ h.zero_notMem_tsupport (subset_tsupport _ (by simp))

end CutoffsAndConvolutions

section StationaryPhaseFamilies

open Filter Set intervalIntegral
open scoped Topology ContDiff

/-- Open phase domain $\mathcal{U}(C_\gamma) := \{y \in \mathbb{R} : (8 C_\gamma)^{-1} < |y| <
8 C_\gamma\}$. -/
def curvedPhaseOpenAnnulus (Cγ : ℝ) : Set ℝ :=
  {y : ℝ | (8 * Cγ)⁻¹ < |y| ∧ |y| < 8 * Cγ}

lemma curvedPhaseOpenAnnulus_def (Cγ : ℝ) :
    curvedPhaseOpenAnnulus Cγ = {y : ℝ | (8 * Cγ)⁻¹ < |y| ∧ |y| < 8 * Cγ} := rfl

@[simp, grind =] lemma mem_curvedPhaseOpenAnnulus_iff {Cγ y : ℝ} :
    y ∈ curvedPhaseOpenAnnulus Cγ ↔ (8 * Cγ)⁻¹ < |y| ∧ |y| < 8 * Cγ := Iff.rfl

theorem isOpen_curvedPhaseOpenAnnulus (Cγ : ℝ) : IsOpen (curvedPhaseOpenAnnulus Cγ) :=
  (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)

/-- Compact active annulus $\mathcal{K}(C_\gamma) := \{y \in \mathbb{R} : (4 C_\gamma)^{-1} \le
|y| \le 4 C_\gamma\}$. -/
def curvedPhaseActiveAnnulus (Cγ : ℝ) : Set ℝ :=
  {y : ℝ | (4 * Cγ)⁻¹ ≤ |y| ∧ |y| ≤ 4 * Cγ}

lemma curvedPhaseActiveAnnulus_def (Cγ : ℝ) :
    curvedPhaseActiveAnnulus Cγ = {y : ℝ | (4 * Cγ)⁻¹ ≤ |y| ∧ |y| ≤ 4 * Cγ} := rfl

@[simp, grind =] lemma mem_curvedPhaseActiveAnnulus_iff {Cγ y : ℝ} :
    y ∈ curvedPhaseActiveAnnulus Cγ ↔ (4 * Cγ)⁻¹ ≤ |y| ∧ |y| ≤ 4 * Cγ := Iff.rfl

theorem isCompact_curvedPhaseActiveAnnulus (Cγ : ℝ) : IsCompact (curvedPhaseActiveAnnulus Cγ) := by
  refine (isCompact_Icc (a := -(4 * Cγ)) (b := 4 * Cγ)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)) fun y hy ↦ ?_
  have hb := abs_le.mp hy.2
  exact ⟨hb.1, hb.2⟩

theorem curvedPhaseActiveAnnulus_subset_open {Cγ : ℝ} (hC : 1 < Cγ) :
    curvedPhaseActiveAnnulus Cγ ⊆ curvedPhaseOpenAnnulus Cγ := fun _ hy ↦
  ⟨lt_of_lt_of_le (inv_strictAnti₀ (by linarith) (by linarith)) hy.1,
   lt_of_le_of_lt hy.2 (by linarith)⟩

theorem mem_curvedPhaseActiveAnnulus_of_two_mul {Cγ y : ℝ} (hC : 1 < Cγ)
    (hlo : (2 * Cγ)⁻¹ ≤ |y|) (hhi : |y| ≤ 2 * Cγ) :
    y ∈ curvedPhaseActiveAnnulus Cγ :=
  ⟨le_trans (inv_anti₀ (by linarith) (by linarith)) hlo, by linarith⟩

theorem mem_curvedPhaseOpenAnnulus_of_two_mul {Cγ y : ℝ} (hC : 1 < Cγ)
    (hlo : (2 * Cγ)⁻¹ ≤ |y|) (hhi : |y| ≤ 2 * Cγ) :
    y ∈ curvedPhaseOpenAnnulus Cγ :=
  curvedPhaseActiveAnnulus_subset_open hC (mem_curvedPhaseActiveAnnulus_of_two_mul hC hlo hhi)

/-- Curved stationary-phase condition on $(r, r^{-1}, \phi^*)$ at parameter $C_\gamma > 1$:
smooth invertibility on $\mathcal{U}(C_\gamma)$, annular cutoff localization in
$(C_\gamma^{-1}, C_\gamma)$, and genuine second-order curvature via lower bounds on
$|r'(r^{-1}(y))|$ and the dual-phase bi-Lipschitz quotient
$|s_1 r'(s_1) - s_2 r'(s_2)| / |s_1 - s_2|$. -/
def IsCurvedStationaryPhase (Cγ : ℝ) (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ) : Prop :=
  1 < Cγ ∧
  IsStationaryPhaseCutoff ϕStar ∧
  Continuous (fun t : ℝ ↦ t * deriv r t) ∧
  ContDiffOn ℝ 3 rInv (curvedPhaseOpenAnnulus Cγ) ∧
  (∃ V : Set ℝ, IsOpen V ∧ MapsTo rInv (curvedPhaseOpenAnnulus Cγ) V ∧ ContDiffOn ℝ 3 r V) ∧
  (∀ y ∈ curvedPhaseOpenAnnulus Cγ,
    r (rInv y) = y ∧ deriv r (rInv y) * deriv rInv y = 1 ∧ rInv y ≠ 0) ∧
  (∀ (m : ℕ), ∀ p₀ ∈ dyadicIndexSet m, ∀ y : ℝ,
    ϕStar (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInv y) ≠ 0 → Cγ⁻¹ < |y| ∧ |y| < Cγ) ∧
  (∃ c₀ > (0 : ℝ),
    (∀ y ∈ curvedPhaseOpenAnnulus Cγ, c₀ ≤ |deriv r (rInv y)|) ∧
    (∀ y₁ ∈ curvedPhaseOpenAnnulus Cγ, ∀ y₂ ∈ curvedPhaseOpenAnnulus Cγ,
      0 < y₁ * y₂ → rInv y₁ ≠ rInv y₂ →
      c₀ ≤ |rInv y₁ * deriv r (rInv y₁) - rInv y₂ * deriv r (rInv y₂)| / |rInv y₁ - rInv y₂|))

/-- Scale-uniform $\mathbb{Z}$-indexed family $(r_j, r_j^{-1}, \phi_j^*)_{j \in \mathbb{Z}}$ of
curved stationary-phase tuples at parameter $C_\gamma > 1$, with $j$-independent lower bound
$c_0 > 0$, uniform $C^3$ and phase-integral upper bound $B \ge 0$ on $\mathcal{K}(C_\gamma)$, and
uniform $C^\infty$ and annular-support bounds on $(\phi_j^*)_{j \in \mathbb{Z}}$. -/
def IsUniformCurvedStationaryPhaseFamily (Cγ : ℝ)
    (rFam rInvFam : ℤ → ℝ → ℝ) (ϕStarFam : ℤ → ℝ → ℂ) : Prop :=
  1 < Cγ ∧
  (∀ j : ℤ, IsStationaryPhaseCutoff (ϕStarFam j)) ∧
  (∀ j : ℤ, Continuous (fun t : ℝ ↦ t * deriv (rFam j) t)) ∧
  (∀ j : ℤ, ContDiffOn ℝ 3 (rInvFam j) (curvedPhaseOpenAnnulus Cγ)) ∧
  (∀ j : ℤ, ∃ V : Set ℝ, IsOpen V ∧
    MapsTo (rInvFam j) (curvedPhaseOpenAnnulus Cγ) V ∧ ContDiffOn ℝ 3 (rFam j) V) ∧
  (∀ j : ℤ, ∀ y ∈ curvedPhaseOpenAnnulus Cγ,
    rFam j (rInvFam j y) = y ∧
      deriv (rFam j) (rInvFam j y) * deriv (rInvFam j) y = 1 ∧ rInvFam j y ≠ 0) ∧
  (∀ (j : ℤ) (m : ℕ), ∀ p₀ ∈ dyadicIndexSet m, ∀ y : ℝ,
    ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y) ≠ 0 → Cγ⁻¹ < |y| ∧ |y| < Cγ) ∧
  (∃ c₀ > (0 : ℝ), ∀ j : ℤ,
    (∀ y ∈ curvedPhaseOpenAnnulus Cγ, c₀ ≤ |deriv (rFam j) (rInvFam j y)|) ∧
    (∀ y ∈ curvedPhaseActiveAnnulus Cγ, c₀ ≤ |rInvFam j y|) ∧
    (∀ y₁ ∈ curvedPhaseOpenAnnulus Cγ, ∀ y₂ ∈ curvedPhaseOpenAnnulus Cγ,
      0 < y₁ * y₂ → rInvFam j y₁ ≠ rInvFam j y₂ →
      c₀ ≤ |rInvFam j y₁ * deriv (rFam j) (rInvFam j y₁) -
        rInvFam j y₂ * deriv (rFam j) (rInvFam j y₂)| / |rInvFam j y₁ - rInvFam j y₂|)) ∧
  (∃ B ≥ (0 : ℝ), ∀ j : ℤ,
    (∀ k ≤ 3, ∀ y ∈ curvedPhaseActiveAnnulus Cγ, |iteratedDeriv k (rInvFam j) y| ≤ B) ∧
    (∀ k ≤ 3, ∀ y ∈ curvedPhaseActiveAnnulus Cγ, |iteratedDeriv k (rFam j) (rInvFam j y)| ≤ B) ∧
    (∀ y ∈ curvedPhaseActiveAnnulus Cγ,
      |∫ t in (0 : ℝ)..(rInvFam j y), t * deriv (rFam j) t| ≤ B) ∧
    (∀ k ≤ 2, ∀ s : ℝ, ‖iteratedDeriv k (ϕStarFam j) s‖ ≤ B)) ∧
  (∀ k : ℕ, ∃ B_k ≥ (0 : ℝ), ∀ (j : ℤ) (s : ℝ), ‖iteratedDeriv k (ϕStarFam j) s‖ ≤ B_k) ∧
  (∃ R_s > (0 : ℝ), ∀ (j : ℤ) (s : ℝ), ϕStarFam j s ≠ 0 → R_s⁻¹ ≤ |s| ∧ |s| ≤ R_s)

theorem IsUniformCurvedStationaryPhaseFamily.isCurvedStationaryPhase
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (h : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam) (j : ℤ) :
    IsCurvedStationaryPhase Cγ (rFam j) (rInvFam j) (ϕStarFam j) := by
  obtain ⟨hC, hcut, hcont, hcdInv, hcdR, hinv, hsupp, ⟨c₀, hc₀, hlow⟩, _, _, _⟩ := h
  exact ⟨hC, hcut j, hcont j, hcdInv j, hcdR j, hinv j, hsupp j,
    ⟨c₀, hc₀, (hlow j).1, (hlow j).2.2⟩⟩

/-- Uniform quadratic decay bound on $\phi_j^*((p_0 / 2^m) r_j^{-1}(u))$ across all $j \in
\mathbb{Z}$, $m \in \mathbb{N}$, $p_0 \in D_m$, and $u \in \mathbb{R}$, deduced from uniform
boundedness and annular support localization in $(-C_\gamma, C_\gamma)$. -/
theorem IsUniformCurvedStationaryPhaseFamily.exists_norm_phiStar_le_inv_one_add_sq
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (h : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam) :
    ∃ C_K ≥ (0 : ℝ), ∀ (j : ℤ) (m : ℕ), ∀ p₀ ∈ dyadicIndexSet m, ∀ u : ℝ,
      ‖ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)‖ ≤ C_K * (1 / (1 + u ^ 2)) := by
  obtain ⟨hCγ, _, _, _, _, _, hsupp, _, ⟨B, hB_nn, hB⟩, _, _⟩ := h
  refine ⟨B * (1 + Cγ ^ 2), by positivity, fun j m p₀ hp₀ u ↦ ?_⟩
  by_cases hne : ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u) = 0
  · rw [hne, norm_zero]
    positivity
  · have hu_lt : |u| < Cγ := (hsupp j m p₀ hp₀ u hne).2
    have hu_sq : 1 + u ^ 2 ≤ 1 + Cγ ^ 2 := by
      have habs : u ^ 2 ≤ Cγ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg u) hu_lt.le 2
      linarith
    have hnorm : ‖ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)‖ ≤ B := by
      simpa only [iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
    have hpos : 0 < 1 + u ^ 2 := by positivity
    calc ‖ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)‖
        ≤ B * 1 := by linarith
      _ ≤ B * ((1 + Cγ ^ 2) * (1 / (1 + u ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hB_nn
          rwa [mul_one_div, le_div_iff₀ hpos, one_mul]
      _ = B * (1 + Cγ ^ 2) * (1 / (1 + u ^ 2)) := by ring

private lemma contDiffAt_iteratedDeriv_le {n k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : k ≤ n) :
    ContDiffAt ℝ (n - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing n f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ', show (n - (k + 1) : ℕ) = (n - 1) - k by omega]
    exact ih (hf.derivWithin (by norm_cast; omega)) (by omega)

private lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma bddAbove_abs_iteratedDeriv_on_compact {K U : Set ℝ} {f : ℝ → ℝ} {n k : ℕ}
    (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) (hk : k ≤ n) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ K, |iteratedDeriv k f x| ≤ M := by
  have hcont : ContinuousOn (fun x : ℝ ↦ |iteratedDeriv k f x|) K := fun x hx ↦
    (contDiffAt_iteratedDeriv_le (hf.contDiffAt (hU.mem_nhds (hsub hx)))
      hk).continuousAt.abs.continuousWithinAt
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)

private lemma exists_annular_bound_of_isStationaryPhaseCutoff {ϕStar : ℝ → ℂ}
    (hcut : IsStationaryPhaseCutoff ϕStar) :
    ∃ R_s > (0 : ℝ), ∀ s : ℝ, ϕStar s ≠ 0 → R_s⁻¹ ≤ |s| ∧ |s| ≤ R_s := by
  by_cases hne : (tsupport ϕStar).Nonempty
  · have hcomp : IsCompact (tsupport ϕStar) := hcut.hasCompactSupport
    obtain ⟨s_min, hs_min_mem, hs_min⟩ := hcomp.exists_isMinOn hne continuous_abs.continuousOn
    obtain ⟨s_max, _, hs_max⟩ := hcomp.exists_isMaxOn hne continuous_abs.continuousOn
    have hmin_pos : 0 < |s_min| := abs_pos.mpr fun h0 ↦
      hcut.zero_notMem_tsupport (h0 ▸ hs_min_mem)
    let R_s : ℝ := max (max |s_max| |s_min|⁻¹) 1
    have hRs_pos : 0 < R_s := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨R_s, hRs_pos, fun s hs ↦ ?_⟩
    have hts : s ∈ tsupport ϕStar := subset_tsupport ϕStar hs
    have hlo : R_s⁻¹ ≤ |s| := by
      have hle_Rs : |s_min|⁻¹ ≤ R_s := (le_max_right _ _).trans (le_max_left _ _)
      calc R_s⁻¹ ≤ (|s_min|⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hmin_pos) hle_Rs
        _ = |s_min| := inv_inv _
        _ ≤ |s| := hs_min hts
    have hhi : |s| ≤ R_s :=
      (hs_max hts).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨hlo, hhi⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun s hs ↦ False.elim ?_⟩
    have : s ∈ (∅ : Set ℝ) := hne ▸ subset_tsupport ϕStar hs
    exact this

/-- Every curved stationary-phase tuple $(r, r^{-1}, \phi^*)$ induces a constant-in-$j$ uniform
curved stationary-phase family. -/
theorem IsCurvedStationaryPhase.isUniformCurvedStationaryPhaseFamily_const
    {Cγ : ℝ} {r rInv : ℝ → ℝ} {ϕStar : ℝ → ℂ}
    (h : IsCurvedStationaryPhase Cγ r rInv ϕStar) :
    IsUniformCurvedStationaryPhaseFamily Cγ (fun _ ↦ r) (fun _ ↦ rInv) (fun _ ↦ ϕStar) := by
  obtain ⟨hCγ, hcut, hcont, hcdInv, ⟨V, hV_open, hmaps, hcdR⟩, hinv, hsupp,
      ⟨c₀, hc₀, hc_d, hc_q⟩⟩ := h
  have hK : IsCompact (curvedPhaseActiveAnnulus Cγ) := isCompact_curvedPhaseActiveAnnulus Cγ
  have hsub : curvedPhaseActiveAnnulus Cγ ⊆ curvedPhaseOpenAnnulus Cγ :=
    curvedPhaseActiveAnnulus_subset_open hCγ
  have h1_mem : (1 : ℝ) ∈ curvedPhaseActiveAnnulus Cγ := by
    rw [mem_curvedPhaseActiveAnnulus_iff, abs_one]
    exact ⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩
  have hrInv_cont : ContinuousOn rInv (curvedPhaseActiveAnnulus Cγ) :=
    hcdInv.continuousOn.mono hsub
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := hK.exists_isMinOn ⟨1, h1_mem⟩ hrInv_cont.abs
  have hy_min_pos : 0 < |rInv y_min| := abs_pos.mpr (hinv y_min (hsub hy_min_mem)).2.2
  have hbInv : ∀ k ≤ 3, ∃ M ≥ (0 : ℝ),
      ∀ y ∈ curvedPhaseActiveAnnulus Cγ, |iteratedDeriv k rInv y| ≤ M :=
    fun k hk ↦ bddAbove_abs_iteratedDeriv_on_compact hK (isOpen_curvedPhaseOpenAnnulus Cγ) hsub
      hcdInv hk
  have hK_img : IsCompact (rInv '' curvedPhaseActiveAnnulus Cγ) :=
    hK.image_of_continuousOn hrInv_cont
  have hsub_img : rInv '' curvedPhaseActiveAnnulus Cγ ⊆ V :=
    (Set.image_mono hsub).trans hmaps.image_subset
  have hbR : ∀ k ≤ 3, ∃ M ≥ (0 : ℝ),
      ∀ s ∈ rInv '' curvedPhaseActiveAnnulus Cγ, |iteratedDeriv k r s| ≤ M :=
    fun k hk ↦ bddAbove_abs_iteratedDeriv_on_compact hK_img hV_open hsub_img hcdR hk
  have hprim_cont : Continuous (fun w : ℝ ↦ ∫ t in (0 : ℝ)..w, t * deriv r t) :=
    continuous_iff_continuousAt.mpr fun w ↦
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 w)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 w)) hcont.continuousAt).continuousAt
  obtain ⟨MInt_raw, hMInt_raw⟩ :=
    (hK.image_of_continuousOn (hprim_cont.abs.comp_continuousOn hrInv_cont)).bddAbove
  let MInt : ℝ := max MInt_raw 0
  have hMInt_nn : 0 ≤ MInt := le_max_right _ _
  have hMInt : ∀ y ∈ curvedPhaseActiveAnnulus Cγ,
      |∫ t in (0 : ℝ)..(rInv y), t * deriv r t| ≤ MInt :=
    fun y hy ↦ (hMInt_raw ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hbPhiAll : ∀ k : ℕ, ∃ M ≥ (0 : ℝ), ∀ s : ℝ, ‖iteratedDeriv k ϕStar s‖ ≤ M := fun k ↦ by
    have hcs_k : HasCompactSupport (iteratedDeriv k ϕStar) :=
      hasCompactSupport_iteratedDeriv hcut.hasCompactSupport k
    have hcont_k : Continuous (iteratedDeriv k ϕStar) := by
      have hcd_k : ContDiff ℝ k ϕStar := hcut.contDiff.of_le (by simp)
      exact hcd_k.continuous_iteratedDeriv k le_rfl
    obtain ⟨M, hM⟩ := hcs_k.exists_bound_of_continuous hcont_k
    exact ⟨max M 0, le_max_right _ _, fun s ↦ (hM s).trans (le_max_left _ _)⟩
  obtain ⟨R_s, hRs_pos, hRs⟩ := exists_annular_bound_of_isStationaryPhaseCutoff hcut
  choose MInv hMInv_nn hMInv using fun k : Fin 4 ↦ hbInv k.1 (Nat.lt_succ_iff.mp k.2)
  choose MR hMR_nn hMR using fun k : Fin 4 ↦ hbR k.1 (Nat.lt_succ_iff.mp k.2)
  choose MPhi hMPhi_nn hMPhi using fun k : Fin 3 ↦ hbPhiAll k.1
  let B : ℝ :=
    (∑ k : Fin 4, MInv k) + (∑ k : Fin 4, MR k) + MInt + (∑ k : Fin 3, MPhi k)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hMInv_nn i)
      (Finset.sum_nonneg fun i _ ↦ hMR_nn i)) hMInt_nn) (Finset.sum_nonneg fun i _ ↦ hMPhi_nn i)
  refine ⟨hCγ, fun _ ↦ hcut, fun _ ↦ hcont, fun _ ↦ hcdInv,
    fun _ ↦ ⟨V, hV_open, hmaps, hcdR⟩, fun _ ↦ hinv, fun _ ↦ hsupp,
    ⟨min c₀ |rInv y_min|, lt_min hc₀ hy_min_pos, fun _ ↦
      ⟨fun y hy ↦ (min_le_left _ _).trans (hc_d y hy),
       fun y hy ↦ (min_le_right _ _).trans (hy_min hy),
       fun y₁ hy₁ y₂ hy₂ hpos hne ↦ (min_le_left _ _).trans (hc_q y₁ hy₁ y₂ hy₂ hpos hne)⟩⟩,
    ⟨B, hB_nn, fun _ ↦ ⟨fun k hk y hy ↦ ?_, fun k hk y hy ↦ ?_, fun y hy ↦ ?_, fun k hk s ↦ ?_⟩⟩,
    fun k ↦ let ⟨M, hM_nn, hM⟩ := hbPhiAll k; ⟨M, hM_nn, fun _ s ↦ hM s⟩,
    ⟨R_s, hRs_pos, fun _ s hs ↦ hRs s hs⟩⟩
  · let ik : Fin 4 := ⟨k, Nat.lt_succ_of_le hk⟩
    have h1 : MInv ik ≤ ∑ i : Fin 4, MInv i :=
      Finset.single_le_sum (fun i _ ↦ hMInv_nn i) (Finset.mem_univ ik)
    have h2 : 0 ≤ (∑ i : Fin 4, MR i) + MInt + (∑ i : Fin 3, MPhi i) :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hMR_nn i) hMInt_nn)
        (Finset.sum_nonneg fun i _ ↦ hMPhi_nn i)
    dsimp only [B]; linarith [hMInv ik y hy]
  · let ik : Fin 4 := ⟨k, Nat.lt_succ_of_le hk⟩
    have h1 : MR ik ≤ ∑ i : Fin 4, MR i :=
      Finset.single_le_sum (fun i _ ↦ hMR_nn i) (Finset.mem_univ ik)
    have h2 : 0 ≤ (∑ i : Fin 4, MInv i) + MInt + (∑ i : Fin 3, MPhi i) :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hMInv_nn i) hMInt_nn)
        (Finset.sum_nonneg fun i _ ↦ hMPhi_nn i)
    dsimp only [B]; linarith [hMR ik (rInv y) ⟨y, hy, rfl⟩]
  · have h2 : 0 ≤ (∑ i : Fin 4, MInv i) + (∑ i : Fin 4, MR i) + (∑ i : Fin 3, MPhi i) :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hMInv_nn i)
        (Finset.sum_nonneg fun i _ ↦ hMR_nn i)) (Finset.sum_nonneg fun i _ ↦ hMPhi_nn i)
    dsimp only [B]; linarith [hMInt y hy]
  · let ik : Fin 3 := ⟨k, Nat.lt_succ_of_le hk⟩
    have h1 : MPhi ik ≤ ∑ i : Fin 3, MPhi i :=
      Finset.single_le_sum (fun i _ ↦ hMPhi_nn i) (Finset.mem_univ ik)
    have h2 : 0 ≤ (∑ i : Fin 4, MInv i) + (∑ i : Fin 4, MR i) + MInt :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hMInv_nn i)
        (Finset.sum_nonneg fun i _ ↦ hMR_nn i)) hMInt_nn
    dsimp only [B]; linarith [hMPhi ik s]

/-- Witness (under standard Lean axioms): the parabola phase $(r, r^{-1}) = (\mathrm{id},
  \mathrm{id})$ with
`modelWavePacketCutoff` satisfies `IsCurvedStationaryPhase` at $C_\gamma = 20$. -/
theorem isCurvedStationaryPhase_id_modelWavePacketCutoff :
    IsCurvedStationaryPhase 20 id id modelWavePacketCutoff := by
  have hderiv_id : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext deriv_id
  refine ⟨by norm_num, isStationaryPhaseCutoff_modelWavePacketCutoff, ?_, contDiffOn_id,
    ⟨Set.univ, isOpen_univ, mapsTo_univ _ _, contDiffOn_id⟩,
    fun y hy ↦ ⟨rfl, by simp [hderiv_id], fun h0 ↦ ?_⟩,
    fun m p₀ hp₀ y hne ↦ ?_,
    ⟨1, one_pos, fun y _ ↦ by simp [hderiv_id], fun y₁ _ y₂ _ _ hne ↦ ?_⟩⟩
  · rw [hderiv_id]; exact continuous_id.mul continuous_const
  · rw [id_eq] at h0; subst h0; simp [mem_curvedPhaseOpenAnnulus_iff] at hy; norm_num at hy
  · have hmem := isWavePacketCutoff_modelWavePacketCutoff.support_subset hne
    rw [mem_frequencyAnnulus_iff, id_eq, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (p₀ : ℝ) / (2 : ℝ) ^ m)] at hmem
    have hlo : (1 : ℝ) ≤ (p₀ : ℝ) / (2 : ℝ) ^ m := (one_le_div (by positivity)).mpr
      (by exact_mod_cast (mem_dyadicIndexSet_iff.mp hp₀).1)
    have hhi : (p₀ : ℝ) / (2 : ℝ) ^ m ≤ 2 := (div_le_iff₀ (by positivity)).mpr
      ((by exact_mod_cast (mem_dyadicIndexSet_iff.mp hp₀).2.le :
        (p₀ : ℝ) ≤ (2 : ℝ) ^ (m + 1)).trans_eq (by rw [pow_succ']))
    exact ⟨by nlinarith [abs_nonneg y], by nlinarith [abs_nonneg y]⟩
  · rw [id_eq, id_eq] at hne
    simp only [id_eq, hderiv_id, mul_one]
    rw [div_self (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]

/-- Sharpness counterexample (under standard Lean axioms): the logarithmic phase $r(s) = \log |s|$
  fails
`IsCurvedStationaryPhase` for every $C_\gamma \in \mathbb{R}$, inverse candidate $r^{-1}$, and
cutoff $\phi^*$, because $s r'(s) = 1$ violates the dual-phase bi-Lipschitz lower bound. -/
theorem not_isCurvedStationaryPhase_log (Cγ : ℝ) (rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ) :
    ¬ IsCurvedStationaryPhase Cγ (fun s : ℝ ↦ Real.log |s|) rInv ϕStar := by
  intro h
  obtain ⟨hCγ, _, _, _, _, hinv, _, ⟨c₀, hc₀, _, hbilip⟩⟩ := h
  have h1_mem : (1 : ℝ) ∈ curvedPhaseOpenAnnulus Cγ := by
    rw [mem_curvedPhaseOpenAnnulus_iff, abs_one]
    exact ⟨inv_lt_one_of_one_lt₀ (by linarith), by linarith⟩
  have h2_mem : (2 : ℝ) ∈ curvedPhaseOpenAnnulus Cγ := by
    rw [mem_curvedPhaseOpenAnnulus_iff, abs_of_pos two_pos]
    exact ⟨lt_trans (inv_lt_one_of_one_lt₀ (by linarith)) one_lt_two, by linarith⟩
  have hr_eq : (fun s : ℝ ↦ Real.log |s|) = Real.log := funext Real.log_abs
  have hne : rInv 1 ≠ rInv 2 := fun heq ↦ by
    have hlog1 := (hinv 1 h1_mem).1
    have hlog2 := (hinv 2 h2_mem).1
    rw [heq] at hlog1
    linarith
  have hs1 : rInv 1 ≠ 0 := (hinv 1 h1_mem).2.2
  have hs2 : rInv 2 ≠ 0 := (hinv 2 h2_mem).2.2
  have hq := hbilip 1 h1_mem 2 h2_mem (by norm_num) hne
  rw [hr_eq, Real.deriv_log, Real.deriv_log, mul_inv_cancel₀ hs1, mul_inv_cancel₀ hs2,
    sub_self, abs_zero, zero_div] at hq
  linarith

end StationaryPhaseFamilies

section ModelTrilinearForms

open scoped ENNReal NNReal

/-- Operator-pairing trilinear form $\Lambda_{j,m}^{\mathrm{op}}(f, g, h) := \int T_{j,m}(f,g) h$.
-/
noncomputable def trilinearFormPieceOp (Tjm : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ := ∫ x : ℝ, Tjm j m f g x * h x

lemma trilinearFormPieceOp_def (Tjm : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPieceOp Tjm j m f g h = ∫ x : ℝ, Tjm j m f g x * h x := rfl

/-- Symmetric wave-packet trilinear form piece with common packet family `pF` on $(g, h)$. -/
noncomputable def wavePacketTrilinearPiece
    (pS : ℤ → ℝ → ℂ) (pC : ℕ → ℕ → ℤ → ℝ → ℂ) (pF : ℤ → ℕ → ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  ∑ p₀ ∈ dyadicIndexSet m, ∫ x : ℝ,
    convOp (convOp f (pS ((m : ℤ) + j))) (pC m p₀ j) x *
      convOp g (pF j p₀) x * convOp h (pF j p₀) x

lemma wavePacketTrilinearPiece_def
    (pS : ℤ → ℝ → ℂ) (pC : ℕ → ℕ → ℤ → ℝ → ℂ) (pF : ℤ → ℕ → ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    wavePacketTrilinearPiece pS pC pF j m f g h = ∑ p₀ ∈ dyadicIndexSet m, ∫ x : ℝ,
      convOp (convOp f (pS ((m : ℤ) + j))) (pC m p₀ j) x *
        convOp g (pF j p₀) x * convOp h (pF j p₀) x := rfl

/-- General scale-dependent wave-packet trilinear form piece $\Lambda_{j,m}^{(\sigma)}(f, g, h)$
with independent cutoffs $(\phi_f, \phi_g, \phi_h)$, scale-indexed stationary-phase family
$(r_j, r_j^{-1}, \phi_j^*)$, and reflection flag `reflectH` ($\sigma = -1$ when `true`,
$\sigma = +1$ when `false`). -/
noncomputable def generalWavePacketFamilyPiece
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (reflectH : Bool)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  ∑ p₀ ∈ dyadicIndexSet m, ∫ x : ℝ,
    convOp (convOp f (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j))))
      (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) x *
      convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ))) x *
      convOp h (cond reflectH
        (fun y ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y))
        (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)))) x

lemma generalWavePacketFamilyPiece_def
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (reflectH : Bool)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH j m f g h =
      ∑ p₀ ∈ dyadicIndexSet m, ∫ x : ℝ,
        convOp (convOp f (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j))))
          (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) x *
          convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ))) x *
          convOp h (cond reflectH
            (fun y ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y))
            (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)))) x := rfl

/-- Plancherel-reflected ($\sigma = -1$) scale-dependent wave-packet trilinear form piece arising
from Section 3 stationary phase and paraproduct reduction of $H_\Gamma$. -/
noncomputable def curvedWavePacketFamilyPiece
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam true j m f g h

lemma curvedWavePacketFamilyPiece_def
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    curvedWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam j m f g h =
      generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam true j m f g h := rfl

/-- Constant-phase Plancherel-reflected ($\sigma = -1$) wave-packet trilinear form piece. -/
noncomputable def curvedWavePacketPiece
    (γ r rInv : ℝ → ℝ) (ϕf ϕg ϕh ϕStar : ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  curvedWavePacketFamilyPiece γ (fun _ ↦ r) (fun _ ↦ rInv) ϕf ϕg ϕh (fun _ ↦ ϕStar) j m f g h

/-- Symmetric model wave-packet trilinear form piece $\Lambda_{j,m}(f, g, h)$ ($\sigma = +1$,
$\phi_f = \phi_g = \phi_h = \phi$, constant $(r, r^{-1}, \phi^*)$). -/
noncomputable def trilinearFormPiece (γ r rInv : ℝ → ℝ) (ϕ ϕStar : ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  wavePacketTrilinearPiece (fun k ↦ invFourierTransformPaper (wavePacketPhiScale ϕ k))
    (fun m p₀ j ↦ stationaryPhasePsiMain r rInv ϕStar m (p₀ : ℝ) j)
    (fun j p₀ ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕ j (p₀ : ℝ))) j m f g h

lemma trilinearFormPiece_def (γ r rInv : ℝ → ℝ) (ϕ ϕStar : ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPiece γ r rInv ϕ ϕStar j m f g h =
      wavePacketTrilinearPiece (fun k ↦ invFourierTransformPaper (wavePacketPhiScale ϕ k))
        (fun m p₀ j ↦ stationaryPhasePsiMain r rInv ϕStar m (p₀ : ℝ) j)
        (fun j p₀ ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕ j (p₀ : ℝ))) j m f g h := rfl

@[simp] lemma generalWavePacketFamilyPiece_const_false
    (γ r rInv : ℝ → ℝ) (ϕ ϕStar : ℝ → ℂ) :
    generalWavePacketFamilyPiece γ (fun _ ↦ r) (fun _ ↦ rInv) ϕ ϕ ϕ (fun _ ↦ ϕStar) false =
      trilinearFormPiece γ r rInv ϕ ϕStar := rfl

theorem wavePacketTrilinearPiece_comm_gh (pS : ℤ → ℝ → ℂ) (pC : ℕ → ℕ → ℤ → ℝ → ℂ)
    (pF : ℤ → ℕ → ℝ → ℂ) (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    wavePacketTrilinearPiece pS pC pF j m f g h =
      wavePacketTrilinearPiece pS pC pF j m f h g := by
  rw [wavePacketTrilinearPiece_def, wavePacketTrilinearPiece_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1 with x; ring

theorem trilinearFormPiece_comm_gh (γ r rInv : ℝ → ℝ) (ϕ ϕStar : ℝ → ℂ)
    (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPiece γ r rInv ϕ ϕStar j m f g h =
      trilinearFormPiece γ r rInv ϕ ϕStar j m f h g :=
  wavePacketTrilinearPiece_comm_gh _ _ _ j m f g h

/-- Unified $(g, h)$-swap identity for `generalWavePacketFamilyPiece`: swapping $(g, h)$ swaps
$(\phi_g, \phi_h)$ and replaces $\gamma$ by $-\gamma$ when `reflectH = true` (leaving $\gamma$
unchanged when `reflectH = false`). -/
theorem generalWavePacketFamilyPiece_comm_gh
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (reflectH : Bool) (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH j m f g h =
      generalWavePacketFamilyPiece (cond reflectH (-γ) γ) rFam rInvFam ϕf ϕh ϕg ϕStarFam reflectH
        j m f h g := by
  rw [generalWavePacketFamilyPiece_def, generalWavePacketFamilyPiece_def]
  refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
  cases reflectH
  · dsimp only [Bool.cond_false]
    congr 1 with x
    ring
  · dsimp only [Bool.cond_true]
    have h1 : (fun y : ℝ ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y)) =
        invFourierTransformPaper (wavePacketPhiFreq (-γ) ϕh j (p₀ : ℝ)) :=
      funext (invFourierTransformPaper_wavePacketPhiFreq_neg_arg γ ϕh j (p₀ : ℝ))
    have h2 : (fun y : ℝ ↦ invFourierTransformPaper (wavePacketPhiFreq (-γ) ϕg j (p₀ : ℝ)) (-y)) =
        invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ)) := by
      simpa only [neg_neg] using
        funext (invFourierTransformPaper_wavePacketPhiFreq_neg_arg (-γ) ϕg j (p₀ : ℝ))
    rw [h1, h2]
    congr 1 with x
    ring

theorem generalWavePacketFamilyPiece_false_comm_gh
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam false j m f g h =
      generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕh ϕg ϕStarFam false j m f h g :=
  generalWavePacketFamilyPiece_comm_gh γ rFam rInvFam ϕf ϕg ϕh ϕStarFam false j m f g h

theorem curvedWavePacketFamilyPiece_comm_gh
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ)
    (ϕStarFam : ℤ → ℝ → ℂ) (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ) :
    curvedWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam j m f g h =
      curvedWavePacketFamilyPiece (-γ) rFam rInvFam ϕf ϕh ϕg ϕStarFam j m f h g :=
  generalWavePacketFamilyPiece_comm_gh γ rFam rInvFam ϕf ϕg ϕh ϕStarFam true j m f g h

section SummedTrilinearForms

variable (Λjm : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ)

/-- Positive half-line trilinear form $\Lambda_m^+ := \sum_{j \in \mathbb{N}} \Lambda_{j,m}$. -/
noncomputable def trilinearFormPos (m : ℕ) (f g h : ℝ → ℂ) : ℂ := ∑' j : ℕ, Λjm (j : ℤ) m f g h

lemma trilinearFormPos_def (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPos Λjm m f g h = ∑' j : ℕ, Λjm (j : ℤ) m f g h := rfl

/-- Tail positive half-line form $\sum_{j \ge j_0} \Lambda_{j, m}(f, g, h)$. -/
noncomputable def trilinearFormPosTail (j₀ m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  ∑' j : ℕ, Λjm (((j + j₀ : ℕ) : ℤ)) m f g h

lemma trilinearFormPosTail_def (j₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPosTail Λjm j₀ m f g h = ∑' j : ℕ, Λjm (((j + j₀ : ℕ) : ℤ)) m f g h := rfl

@[simp] lemma trilinearFormPosTail_zero : trilinearFormPosTail Λjm 0 = trilinearFormPos Λjm := by
  ext m f g h; simp [trilinearFormPosTail_def, trilinearFormPos_def]

/-- Finite truncation $\sum_{j \in J} \Lambda_{j,m}(f, g, h)$ of $\Lambda_m^+$. -/
noncomputable def trilinearFormPosFinset (J : Finset ℕ) (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  ∑ j ∈ J, Λjm (j : ℤ) m f g h

lemma trilinearFormPosFinset_def (J : Finset ℕ) (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPosFinset Λjm J m f g h = ∑ j ∈ J, Λjm (j : ℤ) m f g h := rfl

/-- Negative half-line form $\Lambda_m^- := \sum_{k \in \mathbb{N}} \Lambda_{-(k+1), m}$. -/
noncomputable def trilinearFormNeg (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, Λjm (-((k + 1 : ℕ) : ℤ)) m f g h

lemma trilinearFormNeg_def (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormNeg Λjm m f g h = ∑' k : ℕ, Λjm (-((k + 1 : ℕ) : ℤ)) m f g h := rfl

/-- Tail negative half-line form $\sum_{k \ge k_0} \Lambda_{-(k + 1), m}(f, g, h)$. -/
noncomputable def trilinearFormNegTail (k₀ m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  ∑' k : ℕ, Λjm (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h

lemma trilinearFormNegTail_def (k₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormNegTail Λjm k₀ m f g h =
      ∑' k : ℕ, Λjm (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h := rfl

@[simp] lemma trilinearFormNegTail_zero : trilinearFormNegTail Λjm 0 = trilinearFormNeg Λjm := by
  ext m f g h; simp [trilinearFormNegTail_def, trilinearFormNeg_def]

/-- Combined scale-$m$ form $\Lambda_m := \Lambda_m^+ + \Lambda_m^-$. -/
noncomputable def trilinearFormScaleM (m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  trilinearFormPos Λjm m f g h + trilinearFormNeg Λjm m f g h

lemma trilinearFormScaleM_def (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormScaleM Λjm m f g h =
      trilinearFormPos Λjm m f g h + trilinearFormNeg Λjm m f g h := rfl

/-- Combined two-sided tail scale-$m$ form with distinct positive-scale ($j \ge j_0$) and
negative-scale ($k \ge k_0$) summands:
$\sum_{j \ge j_0} \Lambda^+_{j, m} + \sum_{k \ge k_0} \Lambda^-_{-(k+1), m}$. -/
noncomputable def trilinearFormTwoSidedTail
    (Λpos Λneg : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  trilinearFormPosTail Λpos j₀ m f g h + trilinearFormNegTail Λneg k₀ m f g h

lemma trilinearFormTwoSidedTail_def
    (Λpos Λneg : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormTwoSidedTail Λpos Λneg j₀ k₀ m f g h =
      trilinearFormPosTail Λpos j₀ m f g h + trilinearFormNegTail Λneg k₀ m f g h := rfl

/-- Combined two-sided tail scale-$m$ form
$\Lambda_{m, j_0, k_0} := \sum_{j \ge j_0} \Lambda_{j, m} + \sum_{k \ge k_0} \Lambda_{-(k+1), m}$.
-/
noncomputable def trilinearFormScaleMTail (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) : ℂ :=
  trilinearFormTwoSidedTail Λjm Λjm j₀ k₀ m f g h

lemma trilinearFormScaleMTail_def (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormScaleMTail Λjm j₀ k₀ m f g h =
      trilinearFormPosTail Λjm j₀ m f g h + trilinearFormNegTail Λjm k₀ m f g h := rfl

@[simp] lemma trilinearFormTwoSidedTail_self (j₀ k₀ : ℕ) :
    trilinearFormTwoSidedTail Λjm Λjm j₀ k₀ = trilinearFormScaleMTail Λjm j₀ k₀ := rfl

@[simp] lemma trilinearFormScaleMTail_zero_zero :
    trilinearFormScaleMTail Λjm 0 0 = trilinearFormScaleM Λjm := by
  ext m f g h; simp [trilinearFormScaleMTail_def, trilinearFormScaleM_def]

/-- Tail scale-$m$ series $\sum_{m \ge m_0} \Lambda_m(f, g, h)$ for an arbitrary family $\Lambda_m$.
-/
noncomputable def trilinearFormSeriesTail (Λm : ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (m₀ : ℕ)
    (f g h : ℝ → ℂ) : ℂ := ∑' m : ℕ, Λm (m + m₀) f g h

lemma trilinearFormSeriesTail_def (Λm : ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (m₀ : ℕ)
    (f g h : ℝ → ℂ) :
    trilinearFormSeriesTail Λm m₀ f g h = ∑' m : ℕ, Λm (m + m₀) f g h := rfl

/-- Full trilinear form $\Lambda := \sum_{m \in \mathbb{N}} \Lambda_m$. -/
noncomputable def trilinearFormLambda (f g h : ℝ → ℂ) : ℂ :=
  ∑' m : ℕ, trilinearFormScaleM Λjm m f g h

lemma trilinearFormLambda_def (f g h : ℝ → ℂ) :
    trilinearFormLambda Λjm f g h = ∑' m : ℕ, trilinearFormScaleM Λjm m f g h := rfl

@[simp] lemma trilinearFormSeriesTail_scaleM_zero :
    trilinearFormSeriesTail (trilinearFormScaleM Λjm) 0 = trilinearFormLambda Λjm := by
  ext f g h; simp [trilinearFormSeriesTail_def, trilinearFormLambda_def]

lemma enorm_trilinearFormScaleM_le (m : ℕ) (f g h : ℝ → ℂ) :
    (‖trilinearFormScaleM Λjm m f g h‖₊ : ℝ≥0∞) ≤
      (‖trilinearFormPos Λjm m f g h‖₊ : ℝ≥0∞) + (‖trilinearFormNeg Λjm m f g h‖₊ : ℝ≥0∞) := by
  rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)

lemma enorm_trilinearFormTwoSidedTail_le
    (Λpos Λneg : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ) (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) :
    ‖trilinearFormTwoSidedTail Λpos Λneg j₀ k₀ m f g h‖ₑ ≤
      ‖trilinearFormPosTail Λpos j₀ m f g h‖ₑ + ‖trilinearFormNegTail Λneg k₀ m f g h‖ₑ :=
  eNorm_add_le _ _

lemma enorm_trilinearFormScaleMTail_le (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) :
    ‖trilinearFormScaleMTail Λjm j₀ k₀ m f g h‖ₑ ≤
      ‖trilinearFormPosTail Λjm j₀ m f g h‖ₑ + ‖trilinearFormNegTail Λjm k₀ m f g h‖ₑ :=
  eNorm_add_le _ _

end SummedTrilinearForms

section SummedSymm

variable {Λjm : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ}

lemma trilinearFormPos_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (m : ℕ) (f g h : ℝ → ℂ) : trilinearFormPos Λjm m f g h = trilinearFormPos Λjm m f h g := by
  rw [trilinearFormPos_def, trilinearFormPos_def]; congr 1 with j; exact hsym _ m f g h

lemma trilinearFormPosTail_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (j₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPosTail Λjm j₀ m f g h = trilinearFormPosTail Λjm j₀ m f h g := by
  rw [trilinearFormPosTail_def, trilinearFormPosTail_def]; congr 1 with j; exact hsym _ m f g h

lemma trilinearFormPosFinset_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (J : Finset ℕ) (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormPosFinset Λjm J m f g h = trilinearFormPosFinset Λjm J m f h g :=
  Finset.sum_congr rfl fun _ _ ↦ hsym _ m f g h

lemma trilinearFormNeg_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (m : ℕ) (f g h : ℝ → ℂ) : trilinearFormNeg Λjm m f g h = trilinearFormNeg Λjm m f h g := by
  rw [trilinearFormNeg_def, trilinearFormNeg_def]; congr 1 with k; exact hsym _ m f g h

lemma trilinearFormNegTail_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (k₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormNegTail Λjm k₀ m f g h = trilinearFormNegTail Λjm k₀ m f h g := by
  rw [trilinearFormNegTail_def, trilinearFormNegTail_def]; congr 1 with k; exact hsym _ m f g h

lemma trilinearFormScaleM_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormScaleM Λjm m f g h = trilinearFormScaleM Λjm m f h g := by
  rw [trilinearFormScaleM_def, trilinearFormScaleM_def,
    trilinearFormPos_comm_gh hsym, trilinearFormNeg_comm_gh hsym]

lemma trilinearFormTwoSidedTail_comm_gh
    {Λpos Λneg : ℤ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ}
    (hsym₁ : ∀ j m f g h, Λpos j m f g h = Λpos j m f h g)
    (hsym₂ : ∀ j m f g h, Λneg j m f g h = Λneg j m f h g) (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormTwoSidedTail Λpos Λneg j₀ k₀ m f g h =
      trilinearFormTwoSidedTail Λpos Λneg j₀ k₀ m f h g := by
  rw [trilinearFormTwoSidedTail_def, trilinearFormTwoSidedTail_def,
    trilinearFormPosTail_comm_gh hsym₁, trilinearFormNegTail_comm_gh hsym₂]

lemma trilinearFormScaleMTail_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (j₀ k₀ m : ℕ) (f g h : ℝ → ℂ) :
    trilinearFormScaleMTail Λjm j₀ k₀ m f g h = trilinearFormScaleMTail Λjm j₀ k₀ m f h g :=
  trilinearFormTwoSidedTail_comm_gh hsym hsym j₀ k₀ m f g h

lemma trilinearFormLambda_comm_gh (hsym : ∀ j m f g h, Λjm j m f g h = Λjm j m f h g)
    (f g h : ℝ → ℂ) : trilinearFormLambda Λjm f g h = trilinearFormLambda Λjm f h g := by
  rw [trilinearFormLambda_def, trilinearFormLambda_def]
  congr 1 with m; exact trilinearFormScaleM_comm_gh hsym m f g h

end SummedSymm

@[simp] lemma trilinearFormPos_zero : trilinearFormPos (fun _ _ _ _ _ ↦ 0) = fun _ _ _ _ ↦ 0 := by
  ext m f g h; simp [trilinearFormPos_def]

@[simp] lemma trilinearFormScaleM_zero :
    trilinearFormScaleM (fun _ _ _ _ _ ↦ 0) = fun _ _ _ _ ↦ 0 := by
  ext m f g h; simp [trilinearFormScaleM_def, trilinearFormNeg_def]

@[simp] lemma trilinearFormLambda_zero :
    trilinearFormLambda (fun _ _ _ _ _ ↦ 0) = fun _ _ _ ↦ 0 := by
  ext f g h; simp [trilinearFormLambda_def]

/-- Midpoint $L^2$ exponential decay factor $2^{-m / 16}$ from Lie (2015), Theorem 5. -/
noncomputable def midpointL2DecayFactor (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℝ) / 16)

lemma midpointL2DecayFactor_def (m : ℕ) :
    midpointL2DecayFactor m = (2 : ℝ) ^ (-(m : ℝ) / 16) := rfl

@[simp] lemma midpointL2DecayFactor_zero : midpointL2DecayFactor 0 = 1 := by
  simp [midpointL2DecayFactor_def]

lemma midpointL2DecayFactor_pos (m : ℕ) : 0 < midpointL2DecayFactor m :=
  Real.rpow_pos_of_pos two_pos _

lemma midpointL2DecayFactor_le_one (m : ℕ) : midpointL2DecayFactor m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- Summability of `midpointL2DecayFactor (n + m₀)` as a geometric series in $n \in \mathbb{N}$. -/
theorem summable_midpointL2DecayFactor_shift (m₀ : ℕ) :
    Summable (fun n : ℕ ↦ midpointL2DecayFactor (n + m₀)) := by
  have hr_pos : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 16) := by positivity
  have hr_lt : (2 : ℝ) ^ (-(1 : ℝ) / 16) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hgeom : Summable (fun n : ℕ ↦ midpointL2DecayFactor m₀ * ((2 : ℝ) ^ (-(1 : ℝ) / 16)) ^ n) :=
    (summable_geometric_of_lt_one hr_pos hr_lt).mul_left _
  refine hgeom.congr fun n ↦ ?_
  rw [midpointL2DecayFactor_def, midpointL2DecayFactor_def, ← Real.rpow_natCast,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
  congr 1; push_cast; ring

end ModelTrilinearForms

end MeasureTheory
