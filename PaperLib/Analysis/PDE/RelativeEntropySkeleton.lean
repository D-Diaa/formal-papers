module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative-Entropy Sobolev Framework for Nonlinear Diffusion Skeleton Equations

This module develops a paper-independent Sobolev and weak-solution framework on
$\mathbb{R}^d \times [0, T]$ for nonlinear diffusion skeleton equations of the form
$$
  \partial_t \rho = \Delta \Phi(\rho) + \eta \Delta \rho - \nabla \cdot (\sigma(\rho) g).
$$

## Main definitions

* `PDE.HasL2WeakGradient`: $L^2(\mathbb{R}^d)$ weak gradient predicate built on
  `TauCeti.HasWeakFDerivOn`.
* `PDE.homogeneousH1Energy` and `PDE.entropyDissipation`: homogeneous $\dot{H}^1(\mathbb{R}^d)$
  energy and nonlinear entropy dissipation $\int_{\mathbb{R}^d} |\nabla \sqrt{\Phi(v)}|^2 \, dx$.
* `PDE.relativeEntropyPotential`, `PDE.signedRelativeEntropyPotential`,
  `PDE.relativeEntropyIntegral`, `PDE.HasFiniteRelativeEntropy`, and `PDE.relativeEntropyDist`:
  the relative entropy potential $\Psi_{\Phi,\gamma}$, its signed strictly monotone counterpart
  $\tilde{\Psi}_{\Phi,\gamma}$, the relative entropy functional, and the induced metric.
* `PDE.IsShiftedLp`, `PDE.IsShiftedH1`, and `PDE.HasStrongL1LocContinuity`: shifted Sobolev
  spaces $L^p_\gamma(\mathbb{R}^d)$, $H^1_\gamma(\mathbb{R}^d)$, and strong
  $C([0, T]; L^1_{\mathrm{loc}}(\mathbb{R}^d))$ continuity.
* `PDE.IsRegularizedSkeletonWeakSolution` and `PDE.IsSkeletonWeakSolution`: weak solutions of the
  regularized ($\eta \neq 0$) and unregularized ($\eta = 0$) skeleton equations.

All results are proved under standard Lean axioms.
-/

public section

namespace PDE

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology Distributions

/-! ### Homogeneous $\dot{H}^1(\mathbb{R}^d)$ weak gradients and energy -/

/-- A scalar function `u` on $\mathbb{R}^d$ has an $L^2$ weak gradient `g` if `innerSL ℝ ∘ g` is
the weak Fréchet derivative of `u` on $\mathbb{R}^d$ and `g` lies in $L^2(\mathbb{R}^d)$. -/
@[expose] def HasL2WeakGradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) u
    (fun x ↦ innerSL ℝ (g x)) ∧ MemLp g 2 volume

theorem hasL2WeakGradient_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasL2WeakGradient u g =
      (TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) u
        (fun x ↦ innerSL ℝ (g x)) ∧ MemLp g 2 volume) :=
  rfl

@[simp]
theorem hasL2WeakGradient_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasL2WeakGradient u g ↔
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) u
        (fun x ↦ innerSL ℝ (g x)) ∧ MemLp g 2 volume :=
  Iff.rfl

/-- Extract the weak Fréchet derivative witness from `HasL2WeakGradient`. -/
theorem HasL2WeakGradient.hasWeakFDerivOn {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : HasL2WeakGradient u g) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) u
      (fun x ↦ innerSL ℝ (g x)) :=
  h.1

/-- Extract the $L^2$ integrability witness from `HasL2WeakGradient`. -/
theorem HasL2WeakGradient.memLp {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : HasL2WeakGradient u g) :
    MemLp g 2 volume :=
  h.2

/-- Two $L^2$ weak gradients of the same function agree almost everywhere on $\mathbb{R}^d$. -/
theorem HasL2WeakGradient.ae_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasL2WeakGradient u g₁) (h₂ : HasL2WeakGradient u g₂) :
    g₁ =ᵐ[volume] g₂ := by
  have hderiv := h₁.hasWeakFDerivOn.ae_eq h₂.hasWeakFDerivOn
  rw [Opens.coe_top, Measure.restrict_univ] at hderiv
  filter_upwards [hderiv] with x hx
  apply ext_inner_right ℝ
  intro v
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) hx

/-- Every constant function on $\mathbb{R}^d$ has zero $L^2$ weak gradient. -/
theorem HasL2WeakGradient.const {d : ℕ} (c : ℝ) :
    HasL2WeakGradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) 0 := by
  refine ⟨?_, MemLp.zero⟩
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hzero : (fun x : EuclideanSpace ℝ (Fin d) ↦
      innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) v) =
      fun _ ↦ (0 : ℝ) := by
    ext x
    simp
  rw [hzero]
  exact TauCeti.hasWeakLineDerivOn_const c

/-- The homogeneous $\dot{H}^1(\mathbb{R}^d)$ energy of `u`, equal to
$\int_{\mathbb{R}^d} |\nabla u|^2 \, dx$ when `u` admits an $L^2$ weak gradient and $\infty$
otherwise. -/
@[expose] noncomputable def homogeneousH1Energy {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  by
    classical
    exact if h : ∃ g, HasL2WeakGradient u g then
      ∫⁻ x, ‖Classical.choose h x‖ₑ ^ (2 : ℕ) ∂volume
    else ⊤

theorem homogeneousH1Energy_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    homogeneousH1Energy u =
      by
        classical
        exact if h : ∃ g, HasL2WeakGradient u g then
          ∫⁻ x, ‖Classical.choose h x‖ₑ ^ (2 : ℕ) ∂volume
        else ⊤ :=
  rfl

/-- If `u` has $L^2$ weak gradient `g`, then its homogeneous $\dot{H}^1$ energy equals
$\int_{\mathbb{R}^d} \|g(x)\|^2 \, dx$. -/
theorem homogeneousH1Energy_eq_of_hasL2WeakGradient {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasL2WeakGradient u g) :
    homogeneousH1Energy u = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂volume := by
  classical
  rw [homogeneousH1Energy_def]
  split_ifs with hex
  · refine lintegral_congr_ae ?_
    filter_upwards [(Classical.choose_spec hex).ae_eq h] with x hx
    rw [hx]
  · exact (hex ⟨g, h⟩).elim

private theorem lintegral_enorm_sq_lt_top_of_memLp {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 volume) :
    ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂volume < ⊤ := by
  have hlt : eLpNorm g 2 volume < ⊤ := hg.eLpNorm_lt_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hg.aestronglyMeasurable] at hlt
  simp only [ENNReal.toReal_ofNat] at hlt
  have hpow :
      ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow
  simpa [ENNReal.rpow_two] using hpow

/-- The homogeneous $\dot{H}^1$ energy of `u` is infinite if and only if `u` admits no $L^2$ weak
gradient. -/
theorem homogeneousH1Energy_eq_top_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    homogeneousH1Energy u = ⊤ ↔ ¬ ∃ g, HasL2WeakGradient u g := by
  classical
  constructor
  · intro htop ⟨g, hg⟩
    rw [homogeneousH1Energy_eq_of_hasL2WeakGradient hg] at htop
    exact (lintegral_enorm_sq_lt_top_of_memLp hg.memLp).ne htop
  · intro hno
    rw [homogeneousH1Energy_def, dite_eq_right_iff.mpr (fun hex ↦ (hno hex).elim)]

/-- The homogeneous $\dot{H}^1$ energy of `u` is finite if and only if `u` admits an $L^2$ weak
gradient. -/
theorem homogeneousH1Energy_lt_top_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    homogeneousH1Energy u < ⊤ ↔ ∃ g, HasL2WeakGradient u g := by
  rw [lt_top_iff_ne_top, ne_eq, homogeneousH1Energy_eq_top_iff, not_not]

/-- Constant functions have zero homogeneous $\dot{H}^1$ energy. -/
@[simp]
theorem homogeneousH1Energy_const {d : ℕ} (c : ℝ) :
    homogeneousH1Energy (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
  rw [homogeneousH1Energy_eq_of_hasL2WeakGradient (HasL2WeakGradient.const c)]
  simp

/-- The nonlinear entropy dissipation functional
$\int_{\mathbb{R}^d} |\nabla \sqrt{\Phi(v(x))}|^2 \, dx$. -/
@[expose] noncomputable def entropyDissipation {d : ℕ} (Φ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  homogeneousH1Energy (fun x ↦ Real.sqrt (Φ (v x)))

theorem entropyDissipation_def {d : ℕ} (Φ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    entropyDissipation Φ v = homogeneousH1Energy (fun x ↦ Real.sqrt (Φ (v x))) :=
  rfl

/-- Constant fields have zero entropy dissipation. -/
@[simp]
theorem entropyDissipation_const {d : ℕ} (Φ : ℝ → ℝ) (c : ℝ) :
    entropyDissipation Φ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 :=
  homogeneousH1Energy_const (Real.sqrt (Φ c))

/-! ### Relative entropy potential $\Psi_{\Phi,\gamma}$ and space $\mathrm{Ent}_{\Phi,\gamma}$ -/

/-- The relative entropy potential
$\Psi_{\Phi,\gamma}(\xi) = \int_\gamma^\xi \log(\Phi(s)/\Phi(\gamma)) \, ds$. -/
@[expose] noncomputable def relativeEntropyPotential (Φ : ℝ → ℝ) (γ ξ : ℝ) : ℝ :=
  ∫ s in γ..ξ, Real.log (Φ s / Φ γ)

theorem relativeEntropyPotential_def (Φ : ℝ → ℝ) (γ ξ : ℝ) :
    relativeEntropyPotential Φ γ ξ = ∫ s in γ..ξ, Real.log (Φ s / Φ γ) :=
  rfl

/-- The relative entropy potential vanishes at the reference level `γ`. -/
@[simp]
theorem relativeEntropyPotential_self (Φ : ℝ → ℝ) (γ : ℝ) :
    relativeEntropyPotential Φ γ γ = 0 :=
  intervalIntegral.integral_same

private theorem continuousOn_log_div_Ioi {Φ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hpos : ∀ s > 0, 0 < Φ s) :
    ContinuousOn (fun s ↦ Real.log (Φ s / Φ γ)) (Set.Ioi 0) := by
  intro s hs
  have hΦs : ContinuousWithinAt Φ (Set.Ioi 0) s :=
    (hcont s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
  have hdiv : ContinuousWithinAt (fun t ↦ Φ t / Φ γ) (Set.Ioi 0) s :=
    hΦs.div_const (Φ γ)
  have hne : Φ s / Φ γ ≠ 0 := div_ne_zero (hpos s hs).ne' (hpos γ hγ).ne'
  exact hdiv.log hne

/-- For $\xi > 0$, the derivative of $\Psi_{\Phi,\gamma}$ at $\xi$ is
$\log(\Phi(\xi)/\Phi(\gamma))$. -/
theorem hasDerivAt_relativeEntropyPotential {Φ : ℝ → ℝ} {γ ξ : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hpos : ∀ s > 0, 0 < Φ s) (hξ : 0 < ξ) :
    HasDerivAt (relativeEntropyPotential Φ γ) (Real.log (Φ ξ / Φ γ)) ξ := by
  have hclog : ContinuousOn (fun s ↦ Real.log (Φ s / Φ γ)) (Set.Ioi 0) :=
    continuousOn_log_div_Ioi hγ hcont hpos
  have hca : ContinuousAt (fun s ↦ Real.log (Φ s / Φ γ)) ξ :=
    hclog.continuousAt (isOpen_Ioi.mem_nhds hξ)
  have hsub : Set.uIcc γ ξ ⊆ Set.Ioi 0 := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hγ h1
    · exact lt_of_lt_of_le hξ h1
  have hint : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume γ ξ :=
    (hclog.mono hsub).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hclog.stronglyMeasurableAtFilter isOpen_Ioi ξ hξ) hca

/-- The relative entropy potential $\Psi_{\Phi,\gamma}(\xi)$ is nonnegative for all $\xi \ge 0$. -/
theorem relativeEntropyPotential_nonneg {Φ : ℝ → ℝ} {γ ξ : ℝ} (hγ : 0 < γ)
    (hmono : StrictMonoOn Φ (Set.Ici 0)) (hpos : ∀ s > 0, 0 < Φ s) (hξ : 0 ≤ ξ) :
    0 ≤ relativeEntropyPotential Φ γ ξ := by
  rw [relativeEntropyPotential_def]
  rcases le_or_gt γ ξ with hle | hlt
  · refine intervalIntegral.integral_nonneg hle ?_
    intro s hs
    have hΦγ : 0 < Φ γ := hpos γ hγ
    have hΦle : Φ γ ≤ Φ s := hmono.monotoneOn (le_of_lt hγ) (le_trans (le_of_lt hγ) hs.1) hs.1
    exact Real.log_nonneg ((one_le_div hΦγ).2 hΦle)
  · rw [intervalIntegral.integral_symm, neg_nonneg, intervalIntegral.integral_of_le hlt.le]
    refine setIntegral_nonpos measurableSet_Ioc ?_
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt hξ hs.1
    have hΦγ : 0 < Φ γ := hpos γ hγ
    have hΦs : 0 < Φ s := hpos s hs_pos
    have hΦle : Φ s ≤ Φ γ := hmono.monotoneOn (le_of_lt hs_pos) (le_of_lt hγ) hs.2
    exact Real.log_nonpos (div_pos hΦs hΦγ).le ((div_le_one hΦγ).2 hΦle)

private theorem integral_log_div_pos_of_gt {Φ : ℝ → ℝ} {γ a b : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hmono : StrictMonoOn Φ (Set.Ici 0))
    (hpos : ∀ s > 0, 0 < Φ s) (hγa : γ ≤ a) (hab : a < b) :
    0 < ∫ s in a..b, Real.log (Φ s / Φ γ) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le hγ (le_trans hγa hs.1)
  have hca : ContinuousOn (fun s ↦ Real.log (Φ s / Φ γ)) (Set.Icc a b) :=
    (continuousOn_log_div_Ioi hγ hcont hpos).mono hsub
  have hnn : ∀ s ∈ Set.Icc a b, 0 ≤ Real.log (Φ s / Φ γ) := by
    intro s hs
    have hΦle : Φ γ ≤ Φ s :=
      hmono.monotoneOn (le_of_lt hγ) (le_of_lt (hsub hs)) (le_trans hγa hs.1)
    exact Real.log_nonneg ((one_le_div (hpos γ hγ)).2 hΦle)
  have hpos_b : 0 < Real.log (Φ b / Φ γ) := by
    have hlt : Φ γ < Φ b :=
      hmono (le_of_lt hγ) (le_of_lt (lt_of_lt_of_le hγ (le_trans hγa hab.le)))
        (lt_of_le_of_lt hγa hab)
    exact Real.log_pos ((one_lt_div (hpos γ hγ)).2 hlt)
  exact intervalIntegral.integral_pos hab hca
    (fun s hs ↦ hnn s (Set.Ioc_subset_Icc_self hs))
    ⟨b, Set.right_mem_Icc.2 hab.le, hpos_b⟩

private theorem integral_neg_log_div_pos_of_pos_lt {Φ : ℝ → ℝ} {γ a b : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hmono : StrictMonoOn Φ (Set.Ici 0))
    (hpos : ∀ s > 0, 0 < Φ s) (ha : 0 < a) (hab : a < b) (hbγ : b ≤ γ) :
    0 < ∫ s in a..b, -Real.log (Φ s / Φ γ) := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le ha hs.1
  have hca : ContinuousOn (fun s ↦ -Real.log (Φ s / Φ γ)) (Set.Icc a b) :=
    ((continuousOn_log_div_Ioi hγ hcont hpos).mono hsub).neg
  have hnn : ∀ s ∈ Set.Icc a b, 0 ≤ -Real.log (Φ s / Φ γ) := by
    intro s hs
    have hs_pos : 0 < s := hsub hs
    have hΦle : Φ s ≤ Φ γ :=
      hmono.monotoneOn (le_of_lt hs_pos) (le_of_lt hγ) (le_trans hs.2 hbγ)
    exact neg_nonneg.2 (Real.log_nonpos (div_pos (hpos s hs_pos) (hpos γ hγ)).le
      ((div_le_one (hpos γ hγ)).2 hΦle))
  have hpos_a : 0 < -Real.log (Φ a / Φ γ) := by
    have hlt : Φ a < Φ γ := hmono (le_of_lt ha) (le_of_lt hγ) (lt_of_lt_of_le hab hbγ)
    exact neg_pos.2 (Real.log_neg (div_pos (hpos a ha) (hpos γ hγ))
      ((div_lt_one (hpos γ hγ)).2 hlt))
  exact intervalIntegral.integral_pos hab hca
    (fun s hs ↦ hnn s (Set.Ioc_subset_Icc_self hs))
    ⟨a, Set.left_mem_Icc.2 hab.le, hpos_a⟩

/-- On $(0, \infty)$, the relative entropy potential vanishes if and only if $\xi = \gamma$. -/
theorem relativeEntropyPotential_eq_zero_iff {Φ : ℝ → ℝ} {γ ξ : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hmono : StrictMonoOn Φ (Set.Ici 0))
    (hpos : ∀ s > 0, 0 < Φ s) (hξ : 0 < ξ) :
    relativeEntropyPotential Φ γ ξ = 0 ↔ ξ = γ := by
  constructor
  · intro hzero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos_int := integral_neg_log_div_pos_of_pos_lt hγ hcont hmono hpos hξ hlt le_rfl
      rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at hpos_int
      exact hpos_int.ne' hzero
    · have hpos_int := integral_log_div_pos_of_gt hγ hcont hmono hpos le_rfl hgt
      exact hpos_int.ne' hzero
  · rintro rfl
    exact relativeEntropyPotential_self Φ ξ

/-- The relative entropy potential $\Psi_{\Phi,\gamma}$ is convex on $(0, \infty)$. -/
theorem convexOn_relativeEntropyPotential {Φ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hmono : StrictMonoOn Φ (Set.Ici 0))
    (hpos : ∀ s > 0, 0 < Φ s) :
    ConvexOn ℝ (Set.Ioi 0) (relativeEntropyPotential Φ γ) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (relativeEntropyPotential Φ γ) (Real.log (Φ x / Φ γ)) x :=
    fun x hx ↦ hasDerivAt_relativeEntropyPotential hγ hcont hpos hx
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact Real.log_le_log (div_pos (hpos x hx) (hpos γ hγ))
      (div_le_div_of_nonneg_right (hmono.monotoneOn (le_of_lt hx) (le_of_lt hy) hxy)
        (hpos γ hγ).le)

/-- The signed relative entropy potential $\tilde{\Psi}_{\Phi,\gamma}$, positive above $\gamma$
and negative below $\gamma$. -/
@[expose] noncomputable def signedRelativeEntropyPotential (Φ : ℝ → ℝ) (γ ξ : ℝ) : ℝ :=
  if γ ≤ ξ then relativeEntropyPotential Φ γ ξ else -relativeEntropyPotential Φ γ ξ

theorem signedRelativeEntropyPotential_def (Φ : ℝ → ℝ) (γ ξ : ℝ) :
    signedRelativeEntropyPotential Φ γ ξ =
      if γ ≤ ξ then relativeEntropyPotential Φ γ ξ else -relativeEntropyPotential Φ γ ξ :=
  rfl

/-- The signed relative entropy potential vanishes at `γ`. -/
@[simp]
theorem signedRelativeEntropyPotential_self (Φ : ℝ → ℝ) (γ : ℝ) :
    signedRelativeEntropyPotential Φ γ γ = 0 := by
  simp [signedRelativeEntropyPotential_def]

private theorem signedRelativeEntropyPotential_eq_neg_of_le {Φ : ℝ → ℝ} {γ ξ : ℝ} (h : ξ ≤ γ) :
    signedRelativeEntropyPotential Φ γ ξ = -relativeEntropyPotential Φ γ ξ := by
  rw [signedRelativeEntropyPotential_def]
  split_ifs with hge
  · have heq : ξ = γ := le_antisymm h hge
    subst heq
    simp
  · rfl

private theorem integral_neg_log_div_pos_of_nonneg_lt {Φ : ℝ → ℝ} {γ a b : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hmono : StrictMonoOn Φ (Set.Ici 0))
    (hpos : ∀ s > 0, 0 < Φ s)
    (hint : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume 0 γ)
    (ha : 0 ≤ a) (hab : a < b) (hbγ : b ≤ γ) :
    0 < ∫ s in a..b, -Real.log (Φ s / Φ γ) := by
  set c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc_pos : 0 < c := lt_of_le_of_lt ha hac
  have hsub_ac : Set.uIcc a c ⊆ Set.uIcc 0 γ := by
    rw [Set.uIcc_of_le hac.le, Set.uIcc_of_le hγ.le]
    exact Set.Icc_subset_Icc ha (le_trans hcb.le hbγ)
  have hsub_cb : Set.uIcc c b ⊆ Set.uIcc 0 γ := by
    rw [Set.uIcc_of_le hcb.le, Set.uIcc_of_le hγ.le]
    exact Set.Icc_subset_Icc hc_pos.le hbγ
  have hint_ac : IntervalIntegrable (fun s ↦ -Real.log (Φ s / Φ γ)) volume a c :=
    (hint.mono_set hsub_ac).neg
  have hint_cb : IntervalIntegrable (fun s ↦ -Real.log (Φ s / Φ γ)) volume c b :=
    (hint.mono_set hsub_cb).neg
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb]
  have hnn_ac : 0 ≤ ∫ s in a..c, -Real.log (Φ s / Φ γ) := by
    rw [intervalIntegral.integral_of_le hac.le]
    refine setIntegral_nonneg measurableSet_Ioc ?_
    intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
    have hΦle : Φ s ≤ Φ γ :=
      hmono.monotoneOn hs_pos.le hγ.le (le_trans hs.2 (le_trans hcb.le hbγ))
    exact neg_nonneg.2 (Real.log_nonpos (div_pos (hpos s hs_pos) (hpos γ hγ)).le
      ((div_le_one (hpos γ hγ)).2 hΦle))
  have hpos_cb := integral_neg_log_div_pos_of_pos_lt hγ hcont hmono hpos hc_pos hcb hbγ
  linarith

/-- The signed relative entropy potential $\tilde{\Psi}_{\Phi,\gamma}$ is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_signedRelativeEntropyPotential {Φ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hmono : StrictMonoOn Φ (Set.Ici 0))
    (hpos : ∀ s > 0, 0 < Φ s)
    (hint : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume 0 γ) :
    StrictMonoOn (signedRelativeEntropyPotential Φ γ) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases le_or_gt γ a with hγa | haγ
  · have hγb : γ ≤ b := le_trans hγa hab.le
    rw [signedRelativeEntropyPotential_def, ite_eq_left_iff.mpr (fun h ↦ (h hγa).elim),
      signedRelativeEntropyPotential_def, ite_eq_left_iff.mpr (fun h ↦ (h hγb).elim),
      relativeEntropyPotential_def, relativeEntropyPotential_def]
    have hsub_γa : Set.uIcc γ a ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hγa]
      exact fun s hs ↦ lt_of_lt_of_le hγ hs.1
    have hsub_ab : Set.uIcc a b ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hab.le]
      exact fun s hs ↦ lt_of_lt_of_le hγ (le_trans hγa hs.1)
    have hint_γa : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume γ a :=
      ((continuousOn_log_div_Ioi hγ hcont hpos).mono hsub_γa).intervalIntegrable
    have hint_ab : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume a b :=
      ((continuousOn_log_div_Ioi hγ hcont hpos).mono hsub_ab).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_γa hint_ab]
    have hpos_ab := integral_log_div_pos_of_gt hγ hcont hmono hpos hγa hab
    linarith
  · rcases le_or_gt b γ with hbγ | hγb
    · rw [signedRelativeEntropyPotential_eq_neg_of_le haγ.le,
        signedRelativeEntropyPotential_eq_neg_of_le hbγ,
        relativeEntropyPotential_def, relativeEntropyPotential_def,
        intervalIntegral.integral_symm a γ, intervalIntegral.integral_symm b γ,
        neg_neg, neg_neg]
      have hsub_ab : Set.uIcc a b ⊆ Set.uIcc 0 γ := by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hγ.le]
        exact Set.Icc_subset_Icc ha hbγ
      have hsub_bγ : Set.uIcc b γ ⊆ Set.uIcc 0 γ := by
        rw [Set.uIcc_of_le hbγ, Set.uIcc_of_le hγ.le]
        exact Set.Icc_subset_Icc hb le_rfl
      have hint_ab : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume a b :=
        hint.mono_set hsub_ab
      have hint_bγ : IntervalIntegrable (fun s ↦ Real.log (Φ s / Φ γ)) volume b γ :=
        hint.mono_set hsub_bγ
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bγ]
      have hpos_ab :=
        integral_neg_log_div_pos_of_nonneg_lt hγ hcont hmono hpos hint ha hab hbγ
      rw [intervalIntegral.integral_neg] at hpos_ab
      linarith
    · rw [signedRelativeEntropyPotential_eq_neg_of_le haγ.le,
        signedRelativeEntropyPotential_def, ite_eq_left_iff.mpr (fun h ↦ (h hγb.le).elim),
        relativeEntropyPotential_def, relativeEntropyPotential_def,
        intervalIntegral.integral_symm a γ, neg_neg]
      have hpos_aγ :=
        integral_neg_log_div_pos_of_nonneg_lt hγ hcont hmono hpos hint ha haγ le_rfl
      rw [intervalIntegral.integral_neg] at hpos_aγ
      have hpos_γb := integral_log_div_pos_of_gt hγ hcont hmono hpos le_rfl hγb
      linarith

/-- The total relative entropy $\int_{\mathbb{R}^d} \Psi_{\Phi,\gamma}(\rho_0(x)) \, dx$ in
`ℝ≥0∞`. -/
@[expose] noncomputable def relativeEntropyIntegral {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (relativeEntropyPotential Φ γ (ρ₀ x)) ∂volume

theorem relativeEntropyIntegral_def {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    relativeEntropyIntegral Φ γ ρ₀ =
      ∫⁻ x, ENNReal.ofReal (relativeEntropyPotential Φ γ (ρ₀ x)) ∂volume :=
  rfl

/-- The constant state `γ` has zero relative entropy integral. -/
@[simp]
theorem relativeEntropyIntegral_const {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ) :
    relativeEntropyIntegral Φ γ (fun _ : EuclideanSpace ℝ (Fin d) ↦ γ) = 0 := by
  simp [relativeEntropyIntegral_def]

/-- Predicate for nonnegative measurable states of finite relative entropy relative to `γ`. -/
@[expose] def HasFiniteRelativeEntropy {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  AEStronglyMeasurable ρ₀ volume ∧ (∀ᵐ x ∂volume, 0 ≤ ρ₀ x) ∧
    relativeEntropyIntegral Φ γ ρ₀ < ⊤

theorem hasFiniteRelativeEntropy_def {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasFiniteRelativeEntropy Φ γ ρ₀ =
      (AEStronglyMeasurable ρ₀ volume ∧ (∀ᵐ x ∂volume, 0 ≤ ρ₀ x) ∧
        relativeEntropyIntegral Φ γ ρ₀ < ⊤) :=
  rfl

@[simp]
theorem hasFiniteRelativeEntropy_iff {d : ℕ} {Φ : ℝ → ℝ} {γ : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasFiniteRelativeEntropy Φ γ ρ₀ ↔
      AEStronglyMeasurable ρ₀ volume ∧ (∀ᵐ x ∂volume, 0 ≤ ρ₀ x) ∧
        relativeEntropyIntegral Φ γ ρ₀ < ⊤ :=
  Iff.rfl

/-- The constant state `γ ≥ 0` has finite relative entropy. -/
theorem hasFiniteRelativeEntropy_const {d : ℕ} (Φ : ℝ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasFiniteRelativeEntropy Φ γ (fun _ : EuclideanSpace ℝ (Fin d) ↦ γ) := by
  refine ⟨aestronglyMeasurable_const, Eventually.of_forall (fun _ ↦ hγ), ?_⟩
  simp

/-- The $L^1$ metric induced by the signed relative entropy potential:
$d(f, g) = \int_{\mathbb{R}^d} |\tilde{\Psi}_{\Phi,\gamma}(f(x)) -
\tilde{\Psi}_{\Phi,\gamma}(g(x))| \, dx$. -/
@[expose] noncomputable def relativeEntropyDist {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖signedRelativeEntropyPotential Φ γ (f x) -
    signedRelativeEntropyPotential Φ γ (g x)‖ₑ ∂volume

theorem relativeEntropyDist_def {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    relativeEntropyDist Φ γ f g =
      ∫⁻ x, ‖signedRelativeEntropyPotential Φ γ (f x) -
        signedRelativeEntropyPotential Φ γ (g x)‖ₑ ∂volume :=
  rfl

/-- `relativeEntropyDist` vanishes on the diagonal. -/
@[simp]
theorem relativeEntropyDist_self {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    relativeEntropyDist Φ γ f f = 0 := by
  simp [relativeEntropyDist_def]

/-- `relativeEntropyDist` is symmetric. -/
theorem relativeEntropyDist_comm {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    relativeEntropyDist Φ γ f g = relativeEntropyDist Φ γ g f := by
  simp only [relativeEntropyDist_def]
  congr 1 with x
  rw [← neg_sub, eNorm_neg]

/-- `relativeEntropyDist` satisfies the triangle inequality whenever the first signed potential
difference is a.e.-measurable. -/
theorem relativeEntropyDist_triangle {d : ℕ} (Φ : ℝ → ℝ) (γ : ℝ)
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : AEMeasurable
      (fun x ↦ signedRelativeEntropyPotential Φ γ (f x) -
        signedRelativeEntropyPotential Φ γ (g x)) volume) :
    relativeEntropyDist Φ γ f h ≤ relativeEntropyDist Φ γ f g + relativeEntropyDist Φ γ g h := by
  simp only [relativeEntropyDist_def]
  rw [← lintegral_add_left' hfg.eNorm]
  refine lintegral_mono fun x ↦ ?_
  calc
    ‖signedRelativeEntropyPotential Φ γ (f x) - signedRelativeEntropyPotential Φ γ (h x)‖ₑ
      = ‖(signedRelativeEntropyPotential Φ γ (f x) - signedRelativeEntropyPotential Φ γ (g x)) +
          (signedRelativeEntropyPotential Φ γ (g x) -
            signedRelativeEntropyPotential Φ γ (h x))‖ₑ := by ring_nf
    _ ≤ ‖signedRelativeEntropyPotential Φ γ (f x) - signedRelativeEntropyPotential Φ γ (g x)‖ₑ +
        ‖signedRelativeEntropyPotential Φ γ (g x) -
          signedRelativeEntropyPotential Φ γ (h x)‖ₑ := eNorm_add_le _ _

/-! ### Shifted spaces $L^p_\gamma$, $H^1_\gamma$, and strong $L^1_{\mathrm{loc}}$ continuity -/

/-- Nonnegative states `ρ` whose shift `ρ - γ` belongs to $L^p(\mathbb{R}^d)$. -/
@[expose] def IsShiftedLp {d : ℕ} (p : ℝ≥0∞) (γ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ᵐ x ∂volume, 0 ≤ ρ x) ∧ MemLp (fun x ↦ ρ x - γ) p volume

theorem isShiftedLp_def {d : ℕ} (p : ℝ≥0∞) (γ : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsShiftedLp p γ ρ = ((∀ᵐ x ∂volume, 0 ≤ ρ x) ∧ MemLp (fun x ↦ ρ x - γ) p volume) :=
  rfl

@[simp]
theorem isShiftedLp_iff {d : ℕ} {p : ℝ≥0∞} {γ : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsShiftedLp p γ ρ ↔ (∀ᵐ x ∂volume, 0 ≤ ρ x) ∧ MemLp (fun x ↦ ρ x - γ) p volume :=
  Iff.rfl

/-- The constant state `γ ≥ 0` belongs to $L^p_\gamma(\mathbb{R}^d)$. -/
theorem isShiftedLp_const {d : ℕ} (p : ℝ≥0∞) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsShiftedLp p γ (fun _ : EuclideanSpace ℝ (Fin d) ↦ γ) := by
  refine ⟨Eventually.of_forall (fun _ ↦ hγ), ?_⟩
  simp

/-- Nonnegative states `ρ` in $L^2_\gamma(\mathbb{R}^d)$ whose shift `ρ - γ` admits an $L^2$ weak
gradient. -/
@[expose] def IsShiftedH1 {d : ℕ} (γ : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsShiftedLp 2 γ ρ ∧ ∃ g, HasL2WeakGradient (fun x ↦ ρ x - γ) g

theorem isShiftedH1_def {d : ℕ} (γ : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsShiftedH1 γ ρ = (IsShiftedLp 2 γ ρ ∧ ∃ g, HasL2WeakGradient (fun x ↦ ρ x - γ) g) :=
  rfl

@[simp]
theorem isShiftedH1_iff {d : ℕ} {γ : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsShiftedH1 γ ρ ↔ IsShiftedLp 2 γ ρ ∧ ∃ g, HasL2WeakGradient (fun x ↦ ρ x - γ) g :=
  Iff.rfl

/-- The constant state `γ ≥ 0` belongs to $H^1_\gamma(\mathbb{R}^d)$. -/
theorem isShiftedH1_const {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    IsShiftedH1 γ (fun _ : EuclideanSpace ℝ (Fin d) ↦ γ) := by
  refine ⟨isShiftedLp_const 2 hγ, 0, ?_⟩
  simpa using (HasL2WeakGradient.const (d := d) (0 : ℝ))

/-- Strong continuity of `t ↦ ρ t` in the Fréchet space $L^1_{\mathrm{loc}}(\mathbb{R}^d)$ over
the closed time interval $[0, T]$. -/
@[expose] def HasStrongL1LocContinuity {d : ℕ} (T : ℝ≥0)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), LocallyIntegrable (ρ t) volume) ∧
  ∀ (R : ℝ), 0 < R → ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)),
    Filter.Tendsto
      (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |ρ s x - ρ t x|)
      (𝓝 ⟨t, ht⟩) (𝓝 0)

theorem hasStrongL1LocContinuity_def {d : ℕ} (T : ℝ≥0)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasStrongL1LocContinuity T ρ =
      ((∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), LocallyIntegrable (ρ t) volume) ∧
      ∀ (R : ℝ), 0 < R → ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)),
        Filter.Tendsto
          (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |ρ s x - ρ t x|)
          (𝓝 ⟨t, ht⟩) (𝓝 0)) :=
  rfl

@[simp]
theorem hasStrongL1LocContinuity_iff {d : ℕ} {T : ℝ≥0}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasStrongL1LocContinuity T ρ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), LocallyIntegrable (ρ t) volume) ∧
      ∀ (R : ℝ), 0 < R → ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)),
        Filter.Tendsto
          (fun s : Set.Icc (0 : ℝ) (T : ℝ) ↦
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |ρ s x - ρ t x|)
          (𝓝 ⟨t, ht⟩) (𝓝 0) :=
  Iff.rfl

/-- Constant-in-time-and-space trajectories are strongly $L^1_{\mathrm{loc}}$-continuous. -/
theorem hasStrongL1LocContinuity_const {d : ℕ} (T : ℝ≥0) (c : ℝ) :
    HasStrongL1LocContinuity T (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin d)) ↦ c) := by
  refine ⟨fun _ _ ↦ locallyIntegrable_const c, fun R _ t ht ↦ ?_⟩
  simp

/-! ### Weak solutions of the regularized and unregularized skeleton equations -/

/-- Weak solution of the regularized nonlinear diffusion skeleton equation
$\partial_t \rho = \Delta \Phi(\rho) + \eta \Delta \rho - \nabla \cdot (\sigma(\rho) g)$
on $\mathbb{R}^d \times [0, T]$ with initial datum $\rho_0$. -/
@[expose] def IsRegularizedSkeletonWeakSolution {d : ℕ} (T : ℝ≥0) (Φ σ : ℝ → ℝ) (γ η : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ᵐ x ∂volume, 0 ≤ ρ t x) ∧
  HasStrongL1LocContinuity T ρ ∧
  (∃ gradSqrtPhi : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
      HasL2WeakGradient (fun x ↦ Real.sqrt (Φ (ρ t x))) (gradSqrtPhi t)) ∧
    (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ),
      ∫⁻ x, ‖gradSqrtPhi t x‖ₑ ^ (2 : ℕ) ∂volume ∂volume < ⊤) ∧
    ∃ gradRho : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (η ≠ 0 → ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
        HasL2WeakGradient (fun x ↦ ρ t x - γ) (gradRho t)) ∧
      ∀ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
        ∫ x, ρ t x * ψ x =
          (∫ x, ρ₀ x * ψ x) -
            (∫ s in (0 : ℝ)..t,
              ∫ x, inner ℝ ((2 * Real.sqrt (Φ (ρ s x))) • gradSqrtPhi s x)
                (gradient (fun y ↦ ψ y) x)) -
            η * (∫ s in (0 : ℝ)..t,
              ∫ x, inner ℝ (gradRho s x) (gradient (fun y ↦ ψ y) x)) +
            (∫ s in (0 : ℝ)..t,
              ∫ x, inner ℝ (σ (ρ s x) • g s x) (gradient (fun y ↦ ψ y) x)))

theorem isRegularizedSkeletonWeakSolution_def {d : ℕ} (T : ℝ≥0) (Φ σ : ℝ → ℝ) (γ η : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRegularizedSkeletonWeakSolution T Φ σ γ η ρ₀ g ρ =
      ((∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ᵐ x ∂volume, 0 ≤ ρ t x) ∧
      HasStrongL1LocContinuity T ρ ∧
      (∃ gradSqrtPhi : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
          HasL2WeakGradient (fun x ↦ Real.sqrt (Φ (ρ t x))) (gradSqrtPhi t)) ∧
        (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ),
          ∫⁻ x, ‖gradSqrtPhi t x‖ₑ ^ (2 : ℕ) ∂volume ∂volume < ⊤) ∧
        ∃ gradRho : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          (η ≠ 0 → ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
            HasL2WeakGradient (fun x ↦ ρ t x - γ) (gradRho t)) ∧
          ∀ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (t : ℝ),
            t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
            ∫ x, ρ t x * ψ x =
              (∫ x, ρ₀ x * ψ x) -
                (∫ s in (0 : ℝ)..t,
                  ∫ x, inner ℝ ((2 * Real.sqrt (Φ (ρ s x))) • gradSqrtPhi s x)
                    (gradient (fun y ↦ ψ y) x)) -
                η * (∫ s in (0 : ℝ)..t,
                  ∫ x, inner ℝ (gradRho s x) (gradient (fun y ↦ ψ y) x)) +
                (∫ s in (0 : ℝ)..t,
                  ∫ x, inner ℝ (σ (ρ s x) • g s x) (gradient (fun y ↦ ψ y) x)))) :=
  rfl

@[simp]
theorem isRegularizedSkeletonWeakSolution_iff {d : ℕ} {T : ℝ≥0} {Φ σ : ℝ → ℝ} {γ η : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRegularizedSkeletonWeakSolution T Φ σ γ η ρ₀ g ρ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ᵐ x ∂volume, 0 ≤ ρ t x) ∧
      HasStrongL1LocContinuity T ρ ∧
      (∃ gradSqrtPhi : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
          HasL2WeakGradient (fun x ↦ Real.sqrt (Φ (ρ t x))) (gradSqrtPhi t)) ∧
        (∫⁻ t in Set.Icc (0 : ℝ) (T : ℝ),
          ∫⁻ x, ‖gradSqrtPhi t x‖ₑ ^ (2 : ℕ) ∂volume ∂volume < ⊤) ∧
        ∃ gradRho : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          (η ≠ 0 → ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
            HasL2WeakGradient (fun x ↦ ρ t x - γ) (gradRho t)) ∧
          ∀ (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (t : ℝ),
            t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
            ∫ x, ρ t x * ψ x =
              (∫ x, ρ₀ x * ψ x) -
                (∫ s in (0 : ℝ)..t,
                  ∫ x, inner ℝ ((2 * Real.sqrt (Φ (ρ s x))) • gradSqrtPhi s x)
                    (gradient (fun y ↦ ψ y) x)) -
                η * (∫ s in (0 : ℝ)..t,
                  ∫ x, inner ℝ (gradRho s x) (gradient (fun y ↦ ψ y) x)) +
                (∫ s in (0 : ℝ)..t,
                  ∫ x, inner ℝ (σ (ρ s x) • g s x) (gradient (fun y ↦ ψ y) x))) :=
  Iff.rfl

/-- Weak solution of the unregularized ($\eta = 0$, $\sigma = \sqrt{\Phi}$) skeleton equation
$\partial_t \rho = \Delta \Phi(\rho) - \nabla \cdot (\sqrt{\Phi(\rho)} g)$. -/
abbrev IsSkeletonWeakSolution {d : ℕ} (T : ℝ≥0) (Φ : ℝ → ℝ) (γ : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsRegularizedSkeletonWeakSolution T Φ (fun ξ ↦ Real.sqrt (Φ ξ)) γ 0 ρ₀ g ρ

theorem isSkeletonWeakSolution_iff {d : ℕ} {T : ℝ≥0} {Φ : ℝ → ℝ} {γ : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSkeletonWeakSolution T Φ γ ρ₀ g ρ ↔
      IsRegularizedSkeletonWeakSolution T Φ (fun ξ ↦ Real.sqrt (Φ ξ)) γ 0 ρ₀ g ρ :=
  Iff.rfl

/-! ### Non-vacuity and sharpness witnesses -/

/-- The constant state `1` has finite relative entropy with respect to `Φ = id` and `γ = 1`. -/
theorem hasFiniteRelativeEntropy_id_one {d : ℕ} :
    HasFiniteRelativeEntropy id 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ 1) :=
  hasFiniteRelativeEntropy_const id zero_le_one

/-- The constant state `1` has zero entropy dissipation for `Φ = id`. -/
theorem entropyDissipation_id_one {d : ℕ} :
    entropyDissipation id (fun _ : EuclideanSpace ℝ (Fin d) ↦ 1) = 0 :=
  entropyDissipation_const id 1

/-- Positive witness: the constant trajectory `ρ ≡ 1` is a weak solution of the unregularized
skeleton equation with `Φ = id`, `γ = 1`, `ρ₀ ≡ 1`, and zero control `g = 0`. -/
theorem isSkeletonWeakSolution_const_one {d : ℕ} (T : ℝ≥0) :
    IsSkeletonWeakSolution T id 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ 1) 0 (fun _ _ ↦ 1) := by
  refine ⟨fun _ _ ↦ Eventually.of_forall (fun _ ↦ zero_le_one),
    hasStrongL1LocContinuity_const T 1, fun _ _ ↦ 0, ?_, ?_, fun _ _ ↦ 0, ?_, ?_⟩
  · exact Eventually.of_forall (fun _ ↦ HasL2WeakGradient.const (Real.sqrt 1))
  · simp
  · intro hne
    exact (hne rfl).elim
  · intro ψ t _
    simp

private noncomputable def unitBumpTestFunction (d : ℕ) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  ⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩

private theorem integral_unitBumpTestFunction_pos (d : ℕ) :
    0 < ∫ x, (unitBumpTestFunction d : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  have hcoe : (unitBumpTestFunction d : EuclideanSpace ℝ (Fin d) → ℝ) = b := rfl
  rw [hcoe]
  have h0 : (b : EuclideanSpace ℝ (Fin d) → ℝ) 0 ≠ 0 := by
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    exact one_ne_zero
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    b.continuous (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
    (fun _ ↦ b.nonneg) h0

/-- Negative witness: the constant trajectory `ρ ≡ 2` fails to be a weak solution for initial
datum `ρ₀ ≡ 1` and zero control `g = 0`, even on a degenerate time horizon `T`. -/
theorem not_isSkeletonWeakSolution_const_two {d : ℕ} (T : ℝ≥0) :
    ¬ IsSkeletonWeakSolution T id 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ 1) 0 (fun _ _ ↦ 2) := by
  rintro ⟨_, _, _, _, _, _, _, hweak⟩
  let ψ := unitBumpTestFunction d
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
  have heq := hweak ψ 0 h0
  simp only [intervalIntegral.integral_same, sub_zero, one_mul] at heq
  rw [integral_const_mul] at heq
  have hpos := integral_unitBumpTestFunction_pos d
  linarith

end PDE
