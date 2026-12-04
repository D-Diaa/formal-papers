module

public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.Weights
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Shifted Half-Plane Hardy–Sobolev Predicates, Dilation Covariance, and Laplace–Mellin Bridge

This module develops the foundational complex-analytic and Mellin–Laplace infrastructure for
shifted half-plane Hardy–Sobolev spaces $H^{2N, 2}(\mathbb{C}_{>b})$,
$H^{2N, 2}(\mathbb{C}_{<b})$, and compactly supported Paley–Wiener spaces
$\mathrm{PW}_b^{2N, 2}(\mathbb{C}, a)$ ($a > 1$):

1. **Shifted half-planes and Hardy–Sobolev / Paley–Wiener predicates**:
   Defines `leftHalfPlane b`, `rightHalfPlane b`, `HasRightHardyBoundary`, `HasLeftHardyBoundary`,
   `IsInRightHardySobolev`, `IsInLeftHardySobolev`, and `IsInPaleyWiener`, together with a.e.
   boundary-trace uniqueness, congruence, `DifferentiableOn` consequences, and Fatou identification
   of boundary traces for continuous extensions.
2. **Dilation covariance of `mellinPlancherelₗᵢ`**:
   Constructs the bounded dilation operator `dilateMellinL2 b ha` sending $u(t) \mapsto u(t/a)$ on
   `Lp ℂ 2 (mellinMeasure b)` with exact norm scaling $a^b$ and proves its Mellin–Plancherel
   intertwining law
   `(mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u)) y = a^{b + iy} * (mellinPlancherelₗᵢ ℂ b u) y`.
3. **Laplace–Mellin bridge and iterated derivatives**:
   Proves `iteratedDeriv_halfPlaneLaplace` for arbitrary `σ ∈ L²(0, ∞)` and arbitrary order `k : ℕ`,
   and identifies `mellin f (b ± z)` with `Complex.halfPlaneLaplace` for functions supported on
   $(0, 1]$ or $[1, \infty)$.

## Main declarations

* `MeasureTheory.HardySobolev.leftHalfPlane`, `MeasureTheory.HardySobolev.rightHalfPlane`,
  `MeasureTheory.HardySobolev.HasRightHardyBoundary`,
  `MeasureTheory.HardySobolev.HasLeftHardyBoundary`,
  `MeasureTheory.HardySobolev.IsInRightHardySobolev`,
  `MeasureTheory.HardySobolev.IsInLeftHardySobolev`,
  `MeasureTheory.HardySobolev.IsInPaleyWiener`.
* `MeasureTheory.HardySobolev.dilateMellinL2`,
  `MeasureTheory.HardySobolev.coeFn_dilateMellinL2`,
  `MeasureTheory.HardySobolev.norm_dilateMellinL2`,
  `MeasureTheory.HardySobolev.coeFn_mellinPlancherel_dilate`.
* `MeasureTheory.HardySobolev.iteratedDeriv_halfPlaneLaplace`,
  `MeasureTheory.HardySobolev.mellin_eq_halfPlaneLaplace_of_support_Ioc_one`,
  `MeasureTheory.HardySobolev.mellin_eq_halfPlaneLaplace_of_support_Ici_one`.

## Source correspondence

Shifted half-plane Hardy–Sobolev predicates, dilation covariance of Mellin–Plancherel, and the
unilateral Laplace–Mellin bridge for the Paley–Wiener theorems on $W_b^{2N,2}(\mathbb{R}_{>0})$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace BigOperators

namespace MeasureTheory.HardySobolev

/-! ### 1. Shifted half-planes and Hardy–Sobolev / Paley–Wiener predicates -/

section HalfPlaneDefs

/-- The open left half-plane `{s ∈ ℂ | Re s < b}` bounded on the right by `Re s = b`. -/
def leftHalfPlane (b : ℝ) : Set ℂ :=
  {s : ℂ | s.re < b}

/-- The open right half-plane `{s ∈ ℂ | b < Re s}` bounded on the left by `Re s = b`. -/
def rightHalfPlane (b : ℝ) : Set ℂ :=
  {s : ℂ | b < s.re}

/-- Membership characterization for `leftHalfPlane`. -/
@[simp]
theorem mem_leftHalfPlane_iff {b : ℝ} {s : ℂ} : s ∈ leftHalfPlane b ↔ s.re < b := by rfl

/-- Membership characterization for `rightHalfPlane`. -/
@[simp]
theorem mem_rightHalfPlane_iff {b : ℝ} {s : ℂ} : s ∈ rightHalfPlane b ↔ b < s.re := by rfl

/-- `leftHalfPlane b` is open in `ℂ`. -/
theorem isOpen_leftHalfPlane (b : ℝ) : IsOpen (leftHalfPlane b) :=
  isOpen_lt Complex.continuous_re continuous_const

/-- `rightHalfPlane b` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane (b : ℝ) : IsOpen (rightHalfPlane b) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `F` belongs to the shifted right half-plane Hardy space $H^2(\mathbb{C}_{>b})$ with boundary
trace `g` along `Re s = b`. -/
def HasRightHardyBoundary (b : ℝ) (F : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) + z) else g z.im)

/-- `F` belongs to the shifted left half-plane Hardy space $H^2(\mathbb{C}_{<b})$ with boundary
trace `g` along `Re s = b` (so `F (b - z)` approaches `g (-z.im)` as `Re z → 0+`). -/
def HasLeftHardyBoundary (b : ℝ) (F : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) - z) else g (-z.im))

/-- Shifted right half-plane Hardy–Sobolev space $H^{2N,2}(\mathbb{C}_{>b})$: all complex
derivatives `iteratedDeriv k F` ($0 \le k \le N$) lie in $H^2(\mathbb{C}_{>b})$. -/
def IsInRightHardySobolev (b : ℝ) (N : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ k : Fin (N + 1), ∃ g : ℝ → ℂ, HasRightHardyBoundary b (iteratedDeriv (k : ℕ) F) g

/-- Shifted left half-plane Hardy–Sobolev space $H^{2N,2}(\mathbb{C}_{<b})$: all complex
derivatives `iteratedDeriv k F` ($0 \le k \le N$) lie in $H^2(\mathbb{C}_{<b})$. -/
def IsInLeftHardySobolev (b : ℝ) (N : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ k : Fin (N + 1), ∃ g : ℝ → ℂ, HasLeftHardyBoundary b (iteratedDeriv (k : ℕ) F) g

/-- Paley–Wiener Hardy–Sobolev space $\mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$: entire functions
`ϕ` belonging to $H^{2N,2}(\mathbb{C}_{>b})$ such that $s \mapsto a^s \phi(s)$ belongs to
$H^{2N,2}(\mathbb{C}_{<b})$. -/
def IsInPaleyWiener (b : ℝ) (N : ℕ) (a : ℝ) (ϕ : ℂ → ℂ) : Prop :=
  Differentiable ℂ ϕ ∧ IsInRightHardySobolev b N ϕ ∧
    IsInLeftHardySobolev b N (fun s : ℂ ↦ ((a : ℂ) ^ s) * ϕ s)

/-- Definitional characterization of `HasRightHardyBoundary`. -/
theorem hasRightHardyBoundary_iff (b : ℝ) (F : ℂ → ℂ) (g : ℝ → ℂ) :
    HasRightHardyBoundary b F g ↔
      Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) + z) else g z.im) := by
  rfl

/-- Definitional characterization of `HasLeftHardyBoundary`. -/
theorem hasLeftHardyBoundary_iff (b : ℝ) (F : ℂ → ℂ) (g : ℝ → ℂ) :
    HasLeftHardyBoundary b F g ↔
      Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) - z) else g (-z.im)) := by
  rfl

/-- Definitional characterization of `IsInRightHardySobolev`. -/
theorem isInRightHardySobolev_iff (b : ℝ) (N : ℕ) (F : ℂ → ℂ) :
    IsInRightHardySobolev b N F ↔
      ∀ k : Fin (N + 1), ∃ g : ℝ → ℂ, HasRightHardyBoundary b (iteratedDeriv (k : ℕ) F) g := by
  rfl

/-- Definitional characterization of `IsInLeftHardySobolev`. -/
theorem isInLeftHardySobolev_iff (b : ℝ) (N : ℕ) (F : ℂ → ℂ) :
    IsInLeftHardySobolev b N F ↔
      ∀ k : Fin (N + 1), ∃ g : ℝ → ℂ, HasLeftHardyBoundary b (iteratedDeriv (k : ℕ) F) g := by
  rfl

/-- Definitional characterization of `IsInPaleyWiener`. -/
theorem isInPaleyWiener_iff (b : ℝ) (N : ℕ) (a : ℝ) (ϕ : ℂ → ℂ) :
    IsInPaleyWiener b N a ϕ ↔
      Differentiable ℂ ϕ ∧ IsInRightHardySobolev b N ϕ ∧
        IsInLeftHardySobolev b N (fun s : ℂ ↦ ((a : ℂ) ^ s) * ϕ s) := by
  rfl

/-- Congruence of `Complex.IsInHalfPlaneHardy` under equality on the open right half-plane and
a.e. equality on the imaginary axis. -/
theorem isInHalfPlaneHardy_congr_ae {F G : ℂ → ℂ} (hF : Complex.IsInHalfPlaneHardy F)
    (hopen : Set.EqOn F G Complex.openRightHalfPlane)
    (hbdry : (fun ω : ℝ ↦ F (Complex.I * (ω : ℂ))) =ᵐ[volume]
      fun ω : ℝ ↦ G (Complex.I * (ω : ℂ))) :
    Complex.IsInHalfPlaneHardy G := by
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  have hvert : ∀ η : ℝ, 0 < η → ∀ ω : ℝ,
      F ((η : ℂ) + Complex.I * (ω : ℂ)) = G ((η : ℂ) + Complex.I * (ω : ℂ)) :=
    fun η hη ω ↦ hopen (by simp [Complex.mem_openRightHalfPlane_iff, hη])
  rw [Complex.isInHalfPlaneHardy_def]
  refine ⟨hF.differentiableOn.congr (fun z hz ↦ (hopen hz).symm),
    ⟨M, fun η hη ↦ by simpa only [← hvert η hη] using hM η hη⟩,
    ⟨hF.aestronglyMeasurable_boundary.congr hbdry,
      hF.integrable_sq_boundary.congr (hbdry.mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [hω])⟩, ?_⟩
  refine hF.tendsto_boundary.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ ?_)
  refine integral_congr_ae (hbdry.mono fun ω hω ↦ ?_)
  dsimp only at hω ⊢
  rw [hvert η hη ω, hω]

private lemma isInHalfPlaneHardy_boundary_ae_zero_of_eqOn_zero {H : ℂ → ℂ}
    (hH : Complex.IsInHalfPlaneHardy H) (h0 : ∀ z ∈ Complex.openRightHalfPlane, H z = 0) :
    (fun ω : ℝ ↦ H (Complex.I * (ω : ℂ))) =ᵐ[volume] 0 := by
  have hev : (fun η : ℝ ↦ ∫ ω : ℝ, ‖H ((η : ℂ) + Complex.I * (ω : ℂ)) -
        H (Complex.I * (ω : ℂ))‖ ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ : ℝ ↦ ∫ ω : ℝ, ‖H (Complex.I * (ω : ℂ))‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [h0 _ (by simp [Complex.mem_openRightHalfPlane_iff, hη]), zero_sub, norm_neg]
  have hint0 : ∫ ω : ℝ, ‖H (Complex.I * (ω : ℂ))‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hH.tendsto_boundary.congr' hev)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hH.integrable_sq_boundary).mp hint0
  exact hae.mono fun ω hω ↦ by
    have hsq : ‖H (Complex.I * (ω : ℂ))‖ ^ 2 = 0 := hω
    simpa [Pi.zero_apply] using sq_eq_zero_iff.mp hsq

/-- Uniqueness of the boundary trace for `HasRightHardyBoundary` almost everywhere on `ℝ`. -/
theorem HasRightHardyBoundary.ae_eq {b : ℝ} {F : ℂ → ℂ} {g₁ g₂ : ℝ → ℂ}
    (h₁ : HasRightHardyBoundary b F g₁) (h₂ : HasRightHardyBoundary b F g₂) :
    g₁ =ᵐ[volume] g₂ := by
  have hsub := h₁.sub h₂
  have h0 := isInHalfPlaneHardy_boundary_ae_zero_of_eqOn_zero hsub fun z hz ↦ by
    have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simp [hre]
  refine h0.mono fun ω hω ↦ ?_
  have hre : ¬(0 < (Complex.I * (ω : ℂ)).re) := by simp
  simp only [hre, ↓reduceIte, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Pi.zero_apply] at hω
  exact sub_eq_zero.mp hω

/-- Uniqueness of the boundary trace for `HasLeftHardyBoundary` almost everywhere on `ℝ`. -/
theorem HasLeftHardyBoundary.ae_eq {b : ℝ} {F : ℂ → ℂ} {g₁ g₂ : ℝ → ℂ}
    (h₁ : HasLeftHardyBoundary b F g₁) (h₂ : HasLeftHardyBoundary b F g₂) :
    g₁ =ᵐ[volume] g₂ := by
  have hsub := h₁.sub h₂
  have h0 := isInHalfPlaneHardy_boundary_ae_zero_of_eqOn_zero hsub fun z hz ↦ by
    have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simp [hre]
  have hneg : (fun ω : ℝ ↦ g₁ (-ω)) =ᵐ[volume] fun ω : ℝ ↦ g₂ (-ω) :=
    h0.mono fun ω hω ↦ by
      have hre : ¬(0 < (Complex.I * (ω : ℂ)).re) := by simp
      simp only [hre, ↓reduceIte, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Pi.zero_apply] at hω
      exact sub_eq_zero.mp hω
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  exact (hmp.ae_eq_comp hneg).mono fun y hy ↦ by simpa [Function.comp_apply] using hy

/-- Congruence for `HasRightHardyBoundary` under equality on `rightHalfPlane b` and a.e. equality
of boundary traces. -/
theorem HasRightHardyBoundary.congr_ae {b : ℝ} {F₁ F₂ : ℂ → ℂ} {g₁ g₂ : ℝ → ℂ}
    (h : HasRightHardyBoundary b F₁ g₁) (hF : Set.EqOn F₁ F₂ (rightHalfPlane b))
    (hg : g₁ =ᵐ[volume] g₂) : HasRightHardyBoundary b F₂ g₂ := by
  refine isInHalfPlaneHardy_congr_ae h (fun z hz ↦ ?_) ?_
  · have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simp only [hre, ↓reduceIte]
    exact hF (by simp [mem_rightHalfPlane_iff, hre])
  · exact hg.mono fun ω hω ↦ by simp [hω]

/-- Congruence for `HasLeftHardyBoundary` under equality on `leftHalfPlane b` and a.e. equality
of boundary traces. -/
theorem HasLeftHardyBoundary.congr_ae {b : ℝ} {F₁ F₂ : ℂ → ℂ} {g₁ g₂ : ℝ → ℂ}
    (h : HasLeftHardyBoundary b F₁ g₁) (hF : Set.EqOn F₁ F₂ (leftHalfPlane b))
    (hg : g₁ =ᵐ[volume] g₂) : HasLeftHardyBoundary b F₂ g₂ := by
  have hg_neg : (fun ω : ℝ ↦ g₁ (-ω)) =ᵐ[volume] fun ω : ℝ ↦ g₂ (-ω) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hg
  refine isInHalfPlaneHardy_congr_ae h (fun z hz ↦ ?_) ?_
  · have hre : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
    simp only [hre, ↓reduceIte]
    exact hF (by simp [mem_leftHalfPlane_iff, hre])
  · exact hg_neg.mono fun ω hω ↦ by simpa using hω

/-- A function with a right Hardy boundary trace on `Re s = b` is holomorphic on
`rightHalfPlane b`. -/
theorem HasRightHardyBoundary.differentiableOn {b : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasRightHardyBoundary b F g) : DifferentiableOn ℂ F (rightHalfPlane b) := by
  intro s hs
  have hz : s - (b : ℂ) ∈ Complex.openRightHalfPlane := by
    simp only [Complex.mem_openRightHalfPlane_iff, Complex.sub_re, Complex.ofReal_re]
    linarith [mem_rightHalfPlane_iff.mp hs]
  have hdH : DifferentiableAt ℂ
      (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) + z) else g z.im) (s - (b : ℂ)) :=
    (Complex.IsInHalfPlaneHardy.differentiableOn h).differentiableAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds hz)
  have hcomp : DifferentiableAt ℂ
      (fun w : ℂ ↦ (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) + z) else g z.im) (w - (b : ℂ))) s :=
    hdH.comp s ((differentiableAt_id).sub (differentiableAt_const (b : ℂ)))
  have heq : (fun w : ℂ ↦ if 0 < (w - (b : ℂ)).re then F ((b : ℂ) + (w - (b : ℂ))) else
        g (w - (b : ℂ)).im) =ᶠ[𝓝 s] F := by
    filter_upwards [(isOpen_rightHalfPlane b).mem_nhds hs] with w hw
    simp [mem_rightHalfPlane_iff.mp hw]
  exact (hcomp.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- A function with a left Hardy boundary trace on `Re s = b` is holomorphic on
`leftHalfPlane b`. -/
theorem HasLeftHardyBoundary.differentiableOn {b : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasLeftHardyBoundary b F g) : DifferentiableOn ℂ F (leftHalfPlane b) := by
  intro s hs
  have hz : (b : ℂ) - s ∈ Complex.openRightHalfPlane := by
    simp only [Complex.mem_openRightHalfPlane_iff, Complex.sub_re, Complex.ofReal_re]
    linarith [mem_leftHalfPlane_iff.mp hs]
  have hdH : DifferentiableAt ℂ
      (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) - z) else g (-z.im)) ((b : ℂ) - s) :=
    (Complex.IsInHalfPlaneHardy.differentiableOn h).differentiableAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds hz)
  have hcomp : DifferentiableAt ℂ
      (fun w : ℂ ↦ (fun z : ℂ ↦ if 0 < z.re then F ((b : ℂ) - z) else g (-z.im)) ((b : ℂ) - w))
      s :=
    hdH.comp s ((differentiableAt_const (b : ℂ)).sub differentiableAt_id)
  have heq : (fun w : ℂ ↦ if 0 < ((b : ℂ) - w).re then F ((b : ℂ) - ((b : ℂ) - w)) else
        g (-((b : ℂ) - w).im)) =ᶠ[𝓝 s] F := by
    filter_upwards [(isOpen_leftHalfPlane b).mem_nhds hs] with w hw
    simp [mem_leftHalfPlane_iff.mp hw]
  exact (hcomp.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- Every function in `IsInRightHardySobolev b N` is holomorphic on `rightHalfPlane b`. -/
theorem IsInRightHardySobolev.differentiableOn {b : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (hF : IsInRightHardySobolev b N F) : DifferentiableOn ℂ F (rightHalfPlane b) := by
  obtain ⟨g, hg⟩ := hF ⟨0, Nat.zero_lt_succ N⟩
  simpa using hg.differentiableOn

/-- Every function in `IsInLeftHardySobolev b N` is holomorphic on `leftHalfPlane b`. -/
theorem IsInLeftHardySobolev.differentiableOn {b : ℝ} {N : ℕ} {F : ℂ → ℂ}
    (hF : IsInLeftHardySobolev b N F) : DifferentiableOn ℂ F (leftHalfPlane b) := by
  obtain ⟨g, hg⟩ := hF ⟨0, Nat.zero_lt_succ N⟩
  simpa using hg.differentiableOn

/-- The boundary trace in `HasRightHardyBoundary` lies in `MemLp · 2 volume`. -/
theorem HasRightHardyBoundary.memLp_boundary {b : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasRightHardyBoundary b F g) : MemLp g 2 volume := by
  have hm : AEStronglyMeasurable g volume := by simpa using h.aestronglyMeasurable_boundary
  have hi : Integrable (fun ω : ℝ ↦ ‖g ω‖ ^ 2) volume := by simpa using h.integrable_sq_boundary
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-- The boundary trace in `HasLeftHardyBoundary` lies in `MemLp · 2 volume`. -/
theorem HasLeftHardyBoundary.memLp_boundary {b : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasLeftHardyBoundary b F g) : MemLp g 2 volume := by
  have hm : AEStronglyMeasurable (fun ω : ℝ ↦ g (-ω)) volume := by
    simpa using h.aestronglyMeasurable_boundary
  have hi : Integrable (fun ω : ℝ ↦ ‖g (-ω)‖ ^ 2) volume := by
    simpa using h.integrable_sq_boundary
  have hmem : MemLp (fun ω : ℝ ↦ g (-ω)) 2 volume := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  simpa [Function.comp_def] using
    hmem.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma isInHalfPlaneHardy_boundary_ae_eq_of_continuous {F : ℂ → ℂ} {g : ℝ → ℂ}
    (hH : Complex.IsInHalfPlaneHardy (fun z : ℂ ↦ if 0 < z.re then F z else g z.im))
    (hcont : ∀ y : ℝ, ContinuousAt F (Complex.I * (y : ℂ))) :
    g =ᵐ[volume] fun y : ℝ ↦ F (Complex.I * (y : ℂ)) := by
  let η : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ inv_pos.mpr (by positivity)
  have hη_tend : Tendsto η atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hη_pos)
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub : ∀ n : ℕ,
      Integrable (fun y : ℝ ↦ ‖F ((η n : ℂ) + Complex.I * (y : ℂ)) - g y‖ ^ 2) volume := fun n ↦ by
    simpa [hη_pos n] using hH.integrable_sq_sub_boundary (hη_pos n)
  have hcont_line : Continuous (fun y : ℝ ↦ F (Complex.I * (y : ℂ))) :=
    continuous_iff_continuousAt.mpr fun y ↦
      ContinuousAt.comp (g := F) (f := fun t : ℝ ↦ Complex.I * (t : ℂ)) (hcont y)
        (continuous_const.mul Complex.continuous_ofReal).continuousAt
  have hg_meas : AEStronglyMeasurable g volume := by simpa using hH.aestronglyMeasurable_boundary
  have hpt : ∀ y : ℝ, Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (‖F ((η n : ℂ) + Complex.I * (y : ℂ)) - g y‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal (‖F (Complex.I * (y : ℂ)) - g y‖ ^ 2))) := fun y ↦ by
    have hz : Tendsto (fun n : ℕ ↦ (η n : ℂ) + Complex.I * (y : ℂ)) atTop
        (𝓝 (Complex.I * (y : ℂ))) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp
        (hη_tend.mono_right nhdsWithin_le_nhds)).add (tendsto_const_nhds (x := Complex.I * (y : ℂ)))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((hcont y).tendsto.comp hz).sub tendsto_const_nhds).norm.pow 2)
  have hlim_int : Tendsto (fun n : ℕ ↦
      ∫⁻ y : ℝ, ENNReal.ofReal (‖F ((η n : ℂ) + Complex.I * (y : ℂ)) - g y‖ ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (∫ y : ℝ, ‖F ((η n : ℂ) + Complex.I * (y : ℂ)) - g y‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal 0)) := by
      have ht := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hH.tendsto_boundary.comp hη_tend))
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); simp [hη_pos n]
    rw [ENNReal.ofReal_zero] at h1
    refine h1.congr fun n ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal (hsub n) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hfatou : ∫⁻ y : ℝ, ENNReal.ofReal (‖F (Complex.I * (y : ℂ)) - g y‖ ^ 2) ≤ 0 := by
    calc ∫⁻ y : ℝ, ENNReal.ofReal (‖F (Complex.I * (y : ℂ)) - g y‖ ^ 2)
        = ∫⁻ y : ℝ, liminf (fun n : ℕ ↦
            ENNReal.ofReal (‖F ((η n : ℂ) + Complex.I * (y : ℂ)) - g y‖ ^ 2)) atTop := by
          refine lintegral_congr fun y ↦ (hpt y).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ ↦
            ∫⁻ y : ℝ, ENNReal.ofReal (‖F ((η n : ℂ) + Complex.I * (y : ℂ)) - g y‖ ^ 2)) atTop :=
          lintegral_liminf_le' fun n ↦ (hsub n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ = 0 := hlim_int.liminf_eq
  have hzero : ∫⁻ y : ℝ, ENNReal.ofReal (‖F (Complex.I * (y : ℂ)) - g y‖ ^ 2) = 0 :=
    le_antisymm hfatou bot_le
  have hae := (lintegral_eq_zero_iff'
    (((hcont_line.aestronglyMeasurable.sub hg_meas).norm.pow 2).aemeasurable.ennreal_ofReal)).mp
    hzero
  refine hae.mono fun y hy ↦ ?_
  have hle : ‖F (Complex.I * (y : ℂ)) - g y‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
  have hsq : ‖F (Complex.I * (y : ℂ)) - g y‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

/-- If `F` is continuous along `Re s = b` and satisfies `HasRightHardyBoundary b F g`, then
`g` agrees a.e. with the vertical restriction `y ↦ F (b + y * I)`. -/
theorem HasRightHardyBoundary.boundary_ae_eq_of_continuous {b : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasRightHardyBoundary b F g) (hcont : Continuous F) :
    g =ᵐ[volume] fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hae := isInHalfPlaneHardy_boundary_ae_eq_of_continuous (F := fun z ↦ F ((b : ℂ) + z)) h
    fun y ↦ (hcont.comp (continuous_const.add continuous_id)).continuousAt
  exact hae.mono fun y hy ↦ by simpa [mul_comm] using hy

/-- If `F` is continuous along `Re s = b` and satisfies `HasLeftHardyBoundary b F g`, then
`g` agrees a.e. with the vertical restriction `y ↦ F (b + y * I)`. -/
theorem HasLeftHardyBoundary.boundary_ae_eq_of_continuous {b : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasLeftHardyBoundary b F g) (hcont : Continuous F) :
    g =ᵐ[volume] fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hae := isInHalfPlaneHardy_boundary_ae_eq_of_continuous
    (F := fun z ↦ F ((b : ℂ) - z)) (g := fun ω ↦ g (-ω)) h
    fun y ↦ (hcont.comp (continuous_const.sub continuous_id)).continuousAt
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  exact (hmp.ae_eq_comp hae).mono fun y hy ↦ by
    dsimp only [Function.comp_apply] at hy
    rw [neg_neg] at hy
    simpa [sub_neg_eq_add, mul_comm] using hy

end HalfPlaneDefs

/-! ### 2. Dilation covariance of `mellinPlancherelₗᵢ` -/

section DilationCovariance

private lemma mellinLogPullback_div (b : ℝ) {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    mellinLogPullback b (fun t : ℝ ↦ f (t / a)) =
      fun u : ℝ ↦ (a ^ b : ℝ) • mellinLogPullback b f (u + Real.log a) := by
  ext u
  rw [mellinLogPullback_apply, mellinLogPullback_apply, smul_smul]
  have hdiv : Real.exp (-u) / a = Real.exp (-(u + Real.log a)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log a), Real.exp_log ha, div_eq_mul_inv]
  have hpow : a ^ b * Real.exp (-b * (u + Real.log a)) = Real.exp (-b * u) := by
    rw [Real.rpow_def_of_pos ha, ← Real.exp_add]
    congr 1; ring
  rw [hdiv, hpow]

private lemma eLpNorm_dilate (b : ℝ) {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    eLpNorm (fun t : ℝ ↦ f (t / a)) 2 (mellinMeasure b) =
      ENNReal.ofReal (a ^ b) * eLpNorm f 2 (mellinMeasure b) := by
  rw [eLpNorm_two_mellinMeasure_eq_mellinLogPullback,
    eLpNorm_two_mellinMeasure_eq_mellinLogPullback, mellinLogPullback_div b ha f,
    show (fun u : ℝ ↦ (a ^ b : ℝ) • mellinLogPullback b f (u + Real.log a)) =
      (a ^ b : ℝ) • fun u : ℝ ↦ mellinLogPullback b f (u + Real.log a) by rfl,
    eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.rpow_nonneg ha.le b)]
  congr 1
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + Real.log a) volume volume :=
    measurePreserving_add_right volume (Real.log a)
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ u + Real.log a) :=
    (Homeomorph.addRight (Real.log a)).measurableEmbedding
  have h := hemb.eLpNorm_map_measure (g := mellinLogPullback b f) (μ := volume) (p := 2)
  rw [hmp.map_eq] at h
  exact h.symm

/-- Dilation `t ↦ f (t / a)` preserves `MemLp · 2 (mellinMeasure b)` for `a > 0`. -/
theorem memLp_dilate (b : ℝ) {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : MemLp f 2 (mellinMeasure b)) :
    MemLp (fun t : ℝ ↦ f (t / a)) 2 (mellinMeasure b) := by
  rw [memLp_iff, eLpNorm_dilate b ha f]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top

/-- Division by `a > 0` is quasi-measure-preserving on `(0, ∞)` with Lebesgue measure. -/
theorem quasiMeasurePreserving_div_Ioi {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t / a) (volume.restrict (Set.Ioi 0))
      (volume.restrict (Set.Ioi 0)) := by
  have hm : Measurable (fun t : ℝ ↦ t / a) := (continuous_id.div_const a).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  have hpre : (fun t : ℝ ↦ t / a) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext t; simp [div_pos_iff_of_pos_right ha]
  have hmap : Measure.map (fun t : ℝ ↦ t / a) volume = ENNReal.ofReal a • volume := by
    have hfn : (fun t : ℝ ↦ t / a) = fun t : ℝ ↦ a⁻¹ • t := by
      ext t; simp [div_eq_inv_mul]
    rw [hfn, Measure.map_addHaar_smul volume (inv_ne_zero ha.ne'), Module.finrank_self, pow_one,
      inv_inv, abs_of_pos ha]
  have hrmap : Measure.map (fun t : ℝ ↦ t / a) (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal a • volume.restrict (Set.Ioi (0 : ℝ)) := by
    calc Measure.map (fun t : ℝ ↦ t / a) (volume.restrict (Set.Ioi (0 : ℝ)))
        = Measure.map (fun t : ℝ ↦ t / a)
            (volume.restrict ((fun t : ℝ ↦ t / a) ⁻¹' Set.Ioi (0 : ℝ))) := by rw [hpre]
      _ = (Measure.map (fun t : ℝ ↦ t / a) volume).restrict (Set.Ioi (0 : ℝ)) :=
            (Measure.restrict_map hm measurableSet_Ioi).symm
      _ = ENNReal.ofReal a • volume.restrict (Set.Ioi (0 : ℝ)) := by
            rw [hmap, Measure.restrict_smul]
  rw [hrmap]
  exact Measure.AbsolutelyContinuous.rfl.smul_left (ENNReal.ofReal a)

/-- Multiplication by `a > 0` is quasi-measure-preserving on `(0, ∞)` with Lebesgue measure. -/
theorem quasiMeasurePreserving_mul_Ioi {a : ℝ} (ha : 0 < a) :
    QuasiMeasurePreserving (fun t : ℝ ↦ a * t) (volume.restrict (Set.Ioi 0))
      (volume.restrict (Set.Ioi 0)) := by
  have h := quasiMeasurePreserving_div_Ioi (inv_pos.mpr ha)
  have hfn : (fun t : ℝ ↦ t / a⁻¹) = fun t : ℝ ↦ a * t := by
    ext t; rw [div_inv_eq_mul, mul_comm]
  rwa [hfn] at h

private lemma ae_dilate_congr (b : ℝ) {a : ℝ} (ha : 0 < a) {f₁ f₂ : ℝ → ℂ}
    (h : f₁ =ᵐ[mellinMeasure b] f₂) :
    (fun t : ℝ ↦ f₁ (t / a)) =ᵐ[mellinMeasure b] fun t : ℝ ↦ f₂ (t / a) :=
  ae_mellinMeasure_iff.2 ((quasiMeasurePreserving_div_Ioi ha).ae_eq_comp (ae_mellinMeasure_iff.1 h))

/-- Bounded dilation operator `u ↦ (t ↦ u (t / a))` on `Lp ℂ 2 (mellinMeasure b)` for `a > 0`. -/
noncomputable def dilateMellinL2 (b : ℝ) {a : ℝ} (ha : 0 < a) :
    Lp ℂ 2 (mellinMeasure b) →L[ℂ] Lp ℂ 2 (mellinMeasure b) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_dilate b ha (Lp.memLp u)).toLp (fun t : ℝ ↦ (u : ℝ → ℂ) (t / a))
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact ae_dilate_congr b ha (Lp.coeFn_add u v)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact ae_dilate_congr b ha (Lp.coeFn_smul c u) }
    (a ^ b)
    (fun u ↦ by
      change ‖(memLp_dilate b ha (Lp.memLp u)).toLp (fun t : ℝ ↦ (u : ℝ → ℂ) (t / a))‖ ≤
        a ^ b * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_dilate b ha (u : ℝ → ℂ), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le b)])

/-- Almost-everywhere representative of `dilateMellinL2 b ha u`. -/
theorem coeFn_dilateMellinL2 (b : ℝ) {a : ℝ} (ha : 0 < a) (u : Lp ℂ 2 (mellinMeasure b)) :
    (dilateMellinL2 b ha u : ℝ → ℂ) =ᵐ[mellinMeasure b] fun t : ℝ ↦ (u : ℝ → ℂ) (t / a) :=
  MemLp.coeFn_toLp (memLp_dilate b ha (Lp.memLp u))

/-- Exact norm scaling of `dilateMellinL2 b ha`: `‖dilateMellinL2 b ha u‖ = a ^ b * ‖u‖`. -/
theorem norm_dilateMellinL2 (b : ℝ) {a : ℝ} (ha : 0 < a) (u : Lp ℂ 2 (mellinMeasure b)) :
    ‖dilateMellinL2 b ha u‖ = a ^ b * ‖u‖ := by
  change ‖(memLp_dilate b ha (Lp.memLp u)).toLp (fun t : ℝ ↦ (u : ℝ → ℂ) (t / a))‖ =
    a ^ b * ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_dilate b ha (u : ℝ → ℂ), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le b)]

private lemma dilateMellinL2_toLp (b : ℝ) {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : MemLp f 2 (mellinMeasure b)) :
    dilateMellinL2 b ha (hf.toLp f) = (memLp_dilate b ha hf).toLp (fun t : ℝ ↦ f (t / a)) :=
  Lp.ext ((coeFn_dilateMellinL2 b ha (hf.toLp f)).trans
    ((ae_dilate_congr b ha hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm))

private lemma norm_cpow_vertical {a : ℝ} (ha : 0 < a) (c b y : ℝ) :
    ‖(a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I))‖ = a ^ (c * b) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

private lemma continuous_cpow_vertical {a : ℝ} (ha : 0 < a) (c b : ℝ) :
    Continuous (fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I))) := by
  have heq : (fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ ↦ Complex.exp
        (Complex.log (a : ℂ) * ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I))) :=
    funext fun y ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') _
  rw [heq]; fun_prop

private lemma memLp_phaseMul {a : ℝ} (ha : 0 < a) (c b : ℝ) {g : ℝ → ℂ}
    (hg : MemLp g 2 mellinVerticalMeasure) :
    MemLp (fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) * g y) 2
      mellinVerticalMeasure := by
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) * g y)
      mellinVerticalMeasure :=
    (continuous_cpow_vertical ha c b).aestronglyMeasurable.mul hg.aestronglyMeasurable
  refine (hg.const_smul (a ^ (c * b) : ℝ)).mono hmeas (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_cpow_vertical ha c b y, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]

private noncomputable def phaseMulCLM (b : ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Lp ℂ 2 mellinVerticalMeasure →L[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_phaseMul ha c b (Lp.memLp g)).toLp
        (fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) * (g : ℝ → ℂ) y)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
        change (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) *
            (g₁ + g₂ : Lp ℂ 2 mellinVerticalMeasure) y = _
        rw [hy, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun r g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul r g] with y hy
        change (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) *
            (r • g : Lp ℂ 2 mellinVerticalMeasure) y = _
        rw [hy, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (a ^ (c * b))
    (fun g ↦ by
      change ‖(memLp_phaseMul ha c b (Lp.memLp g)).toLp _‖ ≤ a ^ (c * b) * ‖g‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm
          (fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) * (g : ℝ → ℂ) y)
          2 mellinVerticalMeasure ≤
          ENNReal.ofReal (a ^ (c * b)) * eLpNorm (g : ℝ → ℂ) 2 mellinVerticalMeasure := by
        rw [← Real.eNorm_eq_ofReal (Real.rpow_nonneg ha.le _), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae
          ((memLp_phaseMul ha c b (Lp.memLp g)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul, norm_cpow_vertical ha c b y, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)]
      refine (ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _)])

private lemma coeFn_phaseMulCLM (b : ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ)
    (g : Lp ℂ 2 mellinVerticalMeasure) :
    (phaseMulCLM b ha c g : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (a : ℂ) ^ ((c : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) * (g : ℝ → ℂ) y :=
  ae_mellinVerticalMeasure_iff.1 (MemLp.coeFn_toLp (memLp_phaseMul ha c b (Lp.memLp g)))

/-- Dilation identity for the Mellin transform under `t ↦ f (t / a)` for `a > 0`. -/
theorem mellin_comp_div (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    mellin (fun t : ℝ ↦ f (t / a)) s = (a : ℂ) ^ s * mellin f s := by
  have h1 : (fun t : ℝ ↦ f (t / a)) = fun t : ℝ ↦ f (a⁻¹ * t) := by
    ext t; rw [div_eq_inv_mul]
  rw [h1, mellin_comp_mul_left f s (inv_pos.mpr ha), smul_eq_mul]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (inv_pos.mpr ha).le, ← Complex.ofReal_log ha.le, Real.log_inv]
  push_cast; ring_nf

/-- Dilation covariance of the unitary Mellin–Plancherel isometry:
`(mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u)) y` agrees a.e. with
`a ^ (b + y * I) * (mellinPlancherelₗᵢ ℂ b u) y`. -/
theorem coeFn_mellinPlancherel_dilate (b : ℝ) {a : ℝ} (ha : 0 < a)
    (u : Lp ℂ 2 (mellinMeasure b)) :
    (mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (a : ℂ) ^ ((b : ℂ) + (y : ℂ) * Complex.I) *
        (mellinPlancherelₗᵢ ℂ b u : ℝ → ℂ) y := by
  let T : Lp ℂ 2 (mellinMeasure b) →L[ℂ] Lp ℂ 2 mellinVerticalMeasure :=
    (phaseMulCLM b ha (-1)).comp
      ((mellinPlancherelₗᵢ ℂ b).toLinearIsometry.toContinuousLinearMap.comp (dilateMellinL2 b ha))
  have hT : T = (mellinPlancherelₗᵢ ℂ b).toLinearIsometry.toContinuousLinearMap := by
    refine eq_mellinPlancherel_of_ae_eq_mellin fun f hf₁ hf₂ ↦ ?_
    have hf₁_dil : MellinConvergent (fun t : ℝ ↦ f (t / a)) b := by
      simpa only [div_eq_inv_mul] using
        (MellinConvergent.comp_mul_left (f := f) (s := (b : ℂ)) (inv_pos.mpr ha)).2 hf₁
    have hstep : T (hf₂.toLp f) =
        phaseMulCLM b ha (-1) (mellinPlancherelₗᵢ ℂ b
          ((memLp_dilate b ha hf₂).toLp (fun t : ℝ ↦ f (t / a)))) := by
      simp only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, dilateMellinL2_toLp]
    rw [hstep]
    filter_upwards [coeFn_phaseMulCLM b ha (-1)
        (mellinPlancherelₗᵢ ℂ b ((memLp_dilate b ha hf₂).toLp (fun t : ℝ ↦ f (t / a)))),
      coeFn_mellinPlancherelₗᵢ_toLp hf₁_dil (memLp_dilate b ha hf₂)] with y hy₁ hy₂
    rw [hy₁, hy₂, mellin_comp_div f ha, ← mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
    have hzero : ((-1 : ℝ) : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I) +
        ((b : ℂ) + (y : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [hzero, Complex.cpow_zero, one_mul]
  have heq : phaseMulCLM b ha (-1) (mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u)) =
      mellinPlancherelₗᵢ ℂ b u :=
    congrArg (fun L : Lp ℂ 2 (mellinMeasure b) →L[ℂ] Lp ℂ 2 mellinVerticalMeasure ↦ L u) hT
  have hcancel : phaseMulCLM b ha 1 (phaseMulCLM b ha (-1)
      (mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u))) =
      mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u) := by
    refine Lp.ext (ae_mellinVerticalMeasure_iff.2 ?_)
    filter_upwards [coeFn_phaseMulCLM b ha 1
        (phaseMulCLM b ha (-1) (mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u))),
      coeFn_phaseMulCLM b ha (-1) (mellinPlancherelₗᵢ ℂ b (dilateMellinL2 b ha u))] with y h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
    have hzero : ((1 : ℝ) : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I) +
        ((-1 : ℝ) : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [hzero, Complex.cpow_zero, one_mul]
  rw [heq] at hcancel
  have hcoe := coeFn_phaseMulCLM b ha 1 (mellinPlancherelₗᵢ ℂ b u)
  rw [hcancel] at hcoe
  exact hcoe.mono fun y hy ↦ by simpa using hy

end DilationCovariance

/-! ### 3. Laplace–Mellin bridge and iterated derivatives of `halfPlaneLaplace` -/

section LaplaceMellinBridge

/-- Exponential-polynomial domination `t^m exp(-c t) ≤ (2(m+1)/c)^m exp(-(c/2) t)` for
`c > 0` and `t ≥ 0`. -/
theorem pow_mul_exp_neg_le (m : ℕ) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    t ^ m * Real.exp (-c * t) ≤
      (2 * ((m : ℝ) + 1) / c) ^ m * Real.exp (-(c / 2) * t) := by
  let δ : ℝ := c / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hlin : δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
  have hpow : (δ * t) ^ m ≤ Real.exp ((m : ℝ) * δ * t) := by
    calc (δ * t) ^ m ≤ (Real.exp (δ * t)) ^ m := pow_le_pow_left₀ (by positivity) hlin m
      _ = Real.exp ((m : ℝ) * (δ * t)) := (Real.exp_nat_mul (δ * t) m).symm
      _ = Real.exp ((m : ℝ) * δ * t) := by ring_nf
  have hmδ : (m : ℝ) * δ ≤ c / 2 := by
    dsimp only [δ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have ht_le : t ^ m ≤ δ⁻¹ ^ m * Real.exp ((c / 2) * t) := by
    have h1 : t ^ m = δ⁻¹ ^ m * (δ * t) ^ m := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (hpow.trans (Real.exp_le_exp.mpr ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hmδ ht
  have hinv : δ⁻¹ = 2 * ((m : ℝ) + 1) / c := by simp [δ]
  rw [hinv] at ht_le
  calc t ^ m * Real.exp (-c * t)
      ≤ (2 * ((m : ℝ) + 1) / c) ^ m * Real.exp ((c / 2) * t) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
    _ = (2 * ((m : ℝ) + 1) / c) ^ m * Real.exp (-(c / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma memLp_pow_mul_exp_neg_Ioi (m : ℕ) {c : ℝ} (hc : 0 < c) :
    MemLp (fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (-(c : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))]
  let C : ℝ := (2 * ((m : ℝ) + 1) / c) ^ m
  refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul (C ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  have hle := pow_mul_exp_neg_le m hc ht.le
  calc (t ^ m * Real.exp (-(c * t))) ^ 2
      = (t ^ m * Real.exp (-c * t)) ^ 2 := by ring_nf
    _ ≤ (C * Real.exp (-(c / 2) * t)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
    _ = C ^ 2 * Real.exp (-(c * t)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Integrability of `(-t)^k * σ t * exp(-z t)` on `(0, ∞)` for `σ ∈ L²(0, ∞)` and
`Re z > 0`. -/
theorem integrableOn_pow_mul_sigma_exp_neg {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (k : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openRightHalfPlane) :
    IntegrableOn (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ t * Complex.exp (-z * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  have hz0 : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
  have hw := memLp_pow_mul_exp_neg_Ioi k hz0
  have hint := (hσ.integrable_mul hw).norm
  refine hint.mono' (((Continuous.aestronglyMeasurable (by fun_prop)).mul
    hσ.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp only [Pi.mul_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos ht, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact le_of_eq (by ring)

private lemma hasDerivAt_halfPlaneLaplace_pow {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (k : ℕ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Complex.openRightHalfPlane) :
    HasDerivAt
      (fun z : ℂ ↦ Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ t) z)
      (Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ (k + 1) * σ t) z₀) z₀ := by
  have hz0 : 0 < z₀.re := Complex.mem_openRightHalfPlane_iff.mp hz₀
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (k + 1) * Complex.exp (-((z₀.re / 2 : ℝ) : ℂ) * (t : ℂ))
  have hw_mem : MemLp w 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    memLp_pow_mul_exp_neg_Ioi (k + 1) (half_pos hz0)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z t ↦ ((-t : ℝ) : ℂ) ^ k * σ t * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t ↦ ((-t : ℝ) : ℂ) ^ (k + 1) * σ t * Complex.exp (-z * (t : ℂ)))
    (bound := fun t ↦ ‖σ t‖ * ‖w t‖) (ball_mem_nhds z₀ (half_pos hz0))
    (Eventually.of_forall fun _ ↦
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
    (integrableOn_pow_mul_sigma_exp_neg hσ k hz₀)
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hσ.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
    ?_
    (by simpa [norm_mul] using (hσ.integrable_mul hw_mem).norm)
    ?_
  · exact hderiv.2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) z hz ↦ ?_
    have hre : z₀.re / 2 < z.re := by
      have h := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
      simp only [Complex.sub_re] at h; linarith [(abs_lt.mp h).1]
    have hlhs : ‖((-t : ℝ) : ℂ) ^ (k + 1) * σ t * Complex.exp (-z * (t : ℂ))‖ =
        ‖σ t‖ * (t ^ (k + 1) * Real.exp (-z.re * t)) := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht0, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have hrhs : ‖σ t‖ * ‖w t‖ = ‖σ t‖ * (t ^ (k + 1) * Real.exp (-(z₀.re / 2) * t)) := by
      simp only [w, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
      (norm_nonneg _)
  · refine ae_of_all _ fun t z _ ↦ ?_
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)))
        (((-t : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    simpa [pow_succ, mul_assoc, mul_left_comm] using hd.const_mul (((-t : ℝ) : ℂ) ^ k * σ t)

/-- **Iterated complex derivatives of the unilateral Laplace transform**: for every
`σ ∈ L²(0, ∞)`, `k : ℕ`, and `z ∈ openRightHalfPlane`,
`iteratedDeriv k (halfPlaneLaplace σ) z = halfPlaneLaplace (fun t ↦ (-t)^k * σ t) z`. -/
theorem iteratedDeriv_halfPlaneLaplace {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (k : ℕ) {z : ℂ}
    (hz : z ∈ Complex.openRightHalfPlane) :
    iteratedDeriv k (Complex.halfPlaneLaplace σ) z =
      Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ t) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (Complex.halfPlaneLaplace σ) =ᶠ[𝓝 z]
        Complex.halfPlaneLaplace (fun t : ℝ ↦ ((-t : ℝ) : ℂ) ^ k * σ t) := by
      filter_upwards [Complex.isOpen_openRightHalfPlane.mem_nhds hz] with w hw
      exact ih hw
    rw [heq.deriv_eq, (hasDerivAt_halfPlaneLaplace_pow hσ k hz).deriv]

private lemma mellin_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g)
    (s : ℂ) : mellin f s = mellin g s :=
  integral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma mellinConvergent_congr_ae {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g) (s : ℂ) :
    MellinConvergent f s ↔ MellinConvergent g s :=
  integrable_congr (h.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma cpow_exp_neg_mul (b : ℝ) (z : ℂ) (v : ℝ) :
    (Real.exp (-v) : ℂ) * ((Real.exp (-v) : ℂ) ^ ((b : ℂ) + z - 1)) =
      (Real.exp (-b * v) : ℂ) * Complex.exp (-z * (v : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-v)).ne'),
    ← Complex.ofReal_log (Real.exp_pos (-v)).le, Real.log_exp, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma cpow_exp_pos_mul (b : ℝ) (z : ℂ) (v : ℝ) :
    (Real.exp v : ℂ) * ((Real.exp v : ℂ) ^ ((b : ℂ) - z - 1)) =
      (Real.exp (b * v) : ℂ) * Complex.exp (-z * (v : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma himg_exp_neg :
    (fun v : ℝ ↦ Real.exp (-v)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext t
  refine ⟨fun ⟨v, hv, ht⟩ ↦
      ht ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hv])⟩,
    fun ⟨ht0, ht1⟩ ↦
      ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), by simp [Real.exp_log ht0]⟩⟩

private lemma himg_exp_pos : (fun v : ℝ ↦ Real.exp v) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
  ext t
  refine ⟨fun ⟨v, hv, ht⟩ ↦ ht ▸ Real.one_lt_exp_iff.mpr (mem_Ioi.mp hv),
    fun ht ↦ ⟨Real.log t, Real.log_pos ht, Real.exp_log (zero_lt_one.trans ht)⟩⟩

private lemma setIntegral_Ioi_eq_Ioo_one {g : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → g t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t in Set.Ioc (0 : ℝ) 1, g t := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hsupp] with t ht
    by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
    · by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
      · simp [ht0, ht1]
      · simp [ht0, ht1, ht ht0 ht1]
    · have ht1 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht0 h.1
      simp [ht0, ht1]
  rw [h1, integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Ioi_eq_Ioi_one {g : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → g t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t in Set.Ioi (1 : ℝ), g t := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t in Set.Ici (1 : ℝ), g t := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hsupp] with t ht
    by_cases ht1 : t ∈ Set.Ici (1 : ℝ)
    · have ht0 : t ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans_le ht1
      simp [ht0, ht1]
    · by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · simp [ht0, ht1, ht ht0 ht1]
      · simp [ht0, ht1]
  rw [h1, integral_Ici_eq_integral_Ioi]

/-- **Right half-plane Mellin–Laplace bridge**: for `f` vanishing a.e. outside `(0, 1]`,
`mellin f (b + z) = halfPlaneLaplace (mellinLogPullback b f) z` via `t = exp (-v)`. -/
theorem mellin_eq_halfPlaneLaplace_of_support_Ioc_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → f t = 0) (z : ℂ) :
    mellin f ((b : ℂ) + z) = Complex.halfPlaneLaplace (mellinLogPullback b f) z := by
  have hgsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 →
      (t : ℂ) ^ ((b : ℂ) + z - 1) • f t = 0 :=
    hsupp.mono fun t ht hnot ↦ by rw [ht hnot, smul_zero]
  rw [mellin, setIntegral_Ioi_eq_Ioo_one hgsupp, ← himg_exp_neg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ ↦ by simpa using ((hasDerivAt_id v).neg.exp).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ by simpa using Real.exp_injective h),
    Complex.halfPlaneLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _), mellinLogPullback_apply, smul_eq_mul,
    Complex.real_smul, Complex.real_smul, ← mul_assoc, cpow_exp_neg_mul]
  ring

/-- **Left half-plane Mellin–Laplace bridge**: for `f` vanishing a.e. outside `[1, ∞)`,
`mellin f (b - z) = halfPlaneLaplace (fun v ↦ mellinLogPullback b f (-v)) z` via `t = exp v`. -/
theorem mellin_eq_halfPlaneLaplace_of_support_Ici_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0) (z : ℂ) :
    mellin f ((b : ℂ) - z) =
      Complex.halfPlaneLaplace (fun v : ℝ ↦ mellinLogPullback b f (-v)) z := by
  have hgsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) →
      (t : ℂ) ^ ((b : ℂ) - z - 1) • f t = 0 :=
    hsupp.mono fun t ht hnot ↦ by rw [ht hnot, smul_zero]
  rw [mellin, setIntegral_Ioi_eq_Ioi_one hgsupp, ← himg_exp_pos,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ Real.exp_injective h),
    Complex.halfPlaneLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos _), mellinLogPullback_apply, neg_mul_neg, neg_neg, smul_eq_mul,
    Complex.real_smul, Complex.real_smul, ← mul_assoc, cpow_exp_pos_mul]
  ring

/-- `u ↦ exp (-u)` is quasi-measure-preserving from `volume` to `volume.restrict (Ioi 0)`. -/
theorem quasiMeasurePreserving_exp_neg :
    QuasiMeasurePreserving (fun u : ℝ ↦ Real.exp (-u)) volume
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm : Measurable (fun u : ℝ ↦ Real.exp (-u)) :=
    (Real.continuous_exp.comp continuous_neg).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_⟩
  rw [Measure.map_apply hm hE]
  have hE' : volume (E ∩ Set.Ioi (0 : ℝ)) = 0 := by
    simpa [Measure.restrict_apply hE] using hE0
  have hpre : (fun u : ℝ ↦ Real.exp (-u)) ⁻¹' E =
      (fun t : ℝ ↦ -Real.log t) '' (E ∩ Set.Ioi (0 : ℝ)) := by
    ext u
    refine ⟨fun hu ↦ ⟨Real.exp (-u), ⟨hu, Real.exp_pos _⟩, by simp⟩,
      fun ⟨t, ⟨htE, ht0⟩, htu⟩ ↦ ?_⟩
    simpa [← htu, Real.exp_log ht0] using htE
  rw [hpre]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
    (s := E ∩ Set.Ioi (0 : ℝ)) ?_ hE'
  intro t ht
  exact (Real.hasDerivAt_log ht.2.ne').neg.differentiableAt.differentiableWithinAt

/-- `t ↦ -log t` is quasi-measure-preserving from `volume.restrict (Ioi 0)` to `volume`. -/
theorem quasiMeasurePreserving_neg_log :
    QuasiMeasurePreserving (fun t : ℝ ↦ -Real.log t)
      (volume.restrict (Set.Ioi (0 : ℝ))) volume := by
  have hm : Measurable (fun t : ℝ ↦ -Real.log t) := Real.measurable_log.neg
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_⟩
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE)]
  have hpre : (fun t : ℝ ↦ -Real.log t) ⁻¹' E ∩ Set.Ioi (0 : ℝ) =
      (fun u : ℝ ↦ Real.exp (-u)) '' E := by
    ext t
    refine ⟨fun ⟨htE, ht0⟩ ↦ ⟨-Real.log t, htE, by simp [Real.exp_log ht0]⟩,
      fun ⟨u, huE, hut⟩ ↦ ⟨by simpa [← hut] using huE, hut ▸ Real.exp_pos _⟩⟩
  rw [hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
    (Real.differentiable_exp.comp differentiable_neg).differentiableOn hE0

/-- Support on `[1, ∞)` forces `mellinLogPullback b f u = 0` for a.e. `u > 0`. -/
theorem ae_mellinLogPullback_eq_zero_of_support_Ici_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0) :
    ∀ᵐ u : ℝ, 0 < u → mellinLogPullback b f u = 0 := by
  filter_upwards [quasiMeasurePreserving_exp_neg.ae hsupp] with u hu hu0
  rw [mellinLogPullback_apply, hu (not_le.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0))),
    smul_zero]

/-- Support on `(0, 1]` forces `mellinLogPullback b f u = 0` for a.e. `u < 0`. -/
theorem ae_mellinLogPullback_eq_zero_of_support_Ioc_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ioc (0 : ℝ) 1 → f t = 0) :
    ∀ᵐ u : ℝ, u < 0 → mellinLogPullback b f u = 0 := by
  filter_upwards [quasiMeasurePreserving_exp_neg.ae hsupp] with u hu hu0
  have hgt : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hu0)
  rw [mellinLogPullback_apply, hu (fun h ↦ not_le.mpr hgt h.2), smul_zero]

private lemma mellinConvergent_of_support_Ici_one {b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici (1 : ℝ) → f t = 0)
    (hf : MemLp f 2 (mellinMeasure b)) (k : ℕ) {s : ℂ} (hs : s ∈ leftHalfPlane b) :
    MellinConvergent (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t) s := by
  have hpull : MemLp (mellinLogPullback b f) 2 volume :=
    memLp_two_mellinMeasure_iff_mellinLogPullback.1 hf
  have hσ : MemLp (fun v : ℝ ↦ mellinLogPullback b f (-v)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hpull.comp_measurePreserving (Measure.measurePreserving_neg volume)).restrict (Set.Ioi 0)
  have hz : (b : ℂ) - s ∈ Complex.openRightHalfPlane := by
    simp only [Complex.mem_openRightHalfPlane_iff, Complex.sub_re, Complex.ofReal_re]
    linarith [mem_leftHalfPlane_iff.mp hs]
  have hint := integrableOn_pow_mul_sigma_exp_neg hσ k hz
  rw [mellinConvergent_iff_integrable_mellinLogPullback]
  have hint_ind : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
      (fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k * mellinLogPullback b f (-v) *
        Complex.exp (-((b : ℂ) - s) * (v : ℂ)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hint_neg : Integrable (fun u : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
      (fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k * mellinLogPullback b f (-v) *
        Complex.exp (-((b : ℂ) - s) * (v : ℂ))) (-u)) volume :=
    hint_ind.comp_neg
  have hint_norm : Integrable (fun u : ℝ ↦ ‖Set.indicator (Set.Ioi (0 : ℝ))
      (fun v : ℝ ↦ ((-v : ℝ) : ℂ) ^ k * mellinLogPullback b f (-v) *
        Complex.exp (-((b : ℂ) - s) * (v : ℂ))) (-u)‖) volume := hint_neg.norm
  have hmeas : AEStronglyMeasurable
      (mellinLogPullback s.re (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t)) volume := by
    have h1 : mellinLogPullback s.re (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • f t) =
        fun u : ℝ ↦ (Real.exp ((b - s.re) * u) * (-u) ^ k : ℝ) • mellinLogPullback b f u := by
      ext u
      rw [mellinLogPullback_apply, mellinLogPullback_apply, Real.log_exp, smul_smul, smul_smul]
      congr 1
      rw [mul_assoc, mul_comm ((-u) ^ k), ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hc : Continuous (fun u : ℝ ↦ Real.exp ((b - s.re) * u) * (-u) ^ k) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_neg.pow k)
    rw [h1]
    exact hc.aestronglyMeasurable.smul hpull.aestronglyMeasurable
  refine hint_norm.mono' hmeas ?_
  have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [ae_mellinLogPullback_eq_zero_of_support_Ici_one (b := b) hsupp, hne0]
    with u hu hne
  rcases lt_or_gt_of_ne hne with hu_neg | hu_pos
  · have hmem : -u ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hu_neg
    rw [Set.indicator_of_mem hmem, neg_neg, norm_mellinLogPullback, norm_smul, Real.norm_eq_abs,
      Real.log_exp, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, norm_mellinLogPullback]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [abs_pow (-u) k, abs_neg]
    have hexp : Real.exp (-(b * u)) * Real.exp (-((b - s.re) * -u)) = Real.exp (-(s.re * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(s.re * u)) * (|u| ^ k * ‖f (Real.exp (-u))‖)
        = |u| ^ k * (Real.exp (-(b * u)) * Real.exp (-((b - s.re) * -u))) *
            ‖f (Real.exp (-u))‖ := by rw [hexp]; ring
      _ = |u| ^ k * (Real.exp (-(b * u)) * ‖f (Real.exp (-u))‖) *
            Real.exp (-((b - s.re) * -u)) := by ring
      _ ≤ _ := le_rfl
  · have hnot : -u ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (neg_nonpos.mpr hu_pos.le)
    rw [Set.indicator_of_notMem hnot, norm_zero, mellinLogPullback_apply, smul_comm,
      ← mellinLogPullback_apply, show mellinLogPullback s.re f u =
        Real.exp ((b - s.re) * u) • mellinLogPullback b f u by
      rw [mellinLogPullback_apply, mellinLogPullback_apply, smul_smul, ← Real.exp_add]
      congr 2; ring, hu hu_pos, smul_zero, smul_zero, norm_zero]

end LaplaceMellinBridge


end MeasureTheory.HardySobolev
