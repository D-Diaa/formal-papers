module

public import PaperLib.Analysis.NonlinearPotentialPDE.ChoquetCapacity

import PaperLib.Analysis.Quasiconformal.SphericalRing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Variational Conformal Condenser Capacity and Zero-Capacity Sets

This module develops the variational nonnegative relative Sobolev $p$-capacity
`MeasureTheory.relNonnegSobolevCapacity` on finite-dimensional real inner product spaces and its
conformal $d$-capacity specialization `MeasureTheory.conformalCondenserCapacity` on
$\mathbb{R}^d$, together with the class `MeasureTheory.HasZeroConformalCapacity` of sets of zero
conformal capacity.

Under standard Lean axioms (with zero `sorry` or external axioms), we establish:
- general variational bounds, monotonicity in the condenser core, domain antitonicity via zero
  extension of test functions, finiteness on compact balls, and comparison with the unrestricted
  relative Sobolev capacity (`MeasureTheory.relSobolevCapacity_le_relNonnegSobolevCapacity`);
- vanishing of singletons for $d \ge 2$ (`MeasureTheory.hasZeroConformalCapacity_singleton`) via
  smooth radial logarithmic cutoffs and spherical-ring polar coarea integration;
- finite zero-capacity sets (`MeasureTheory.hasZeroConformalCapacity_finite`), positive capacity of
  closed balls (`MeasureTheory.conformalCondenserCapacity_closedBall_pos`), and non-vanishing on
  closed balls (`MeasureTheory.not_hasZeroConformalCapacity_closedBall`).

## Main declarations

- `MeasureTheory.relNonnegSobolevCapacity`, `MeasureTheory.relNonnegSobolevCapacity_def`,
  `MeasureTheory.relNonnegSobolevCapacity_le_lintegral`,
  `MeasureTheory.le_relNonnegSobolevCapacity_iff`, `MeasureTheory.relNonnegSobolevCapacity_empty`,
  `MeasureTheory.relNonnegSobolevCapacity_mono_set`,
  `MeasureTheory.relNonnegSobolevCapacity_anti_domain`,
  `MeasureTheory.relNonnegSobolevCapacity_eq_top_of_not_subset`,
  `MeasureTheory.relNonnegSobolevCapacity_closedBall_lt_top`,
  `MeasureTheory.relSobolevCapacity_le_relNonnegSobolevCapacity`: nonnegative relative Sobolev
  $p$-capacity and its core API.
- `MeasureTheory.conformalCondenserCapacity`, `MeasureTheory.conformalCondenserCapacity_def`,
  `MeasureTheory.conformalCondenserCapacity_empty`: conformal $d$-capacity on $\mathbb{R}^d$.
- `MeasureTheory.HasZeroConformalCapacity`, `MeasureTheory.hasZeroConformalCapacity_def`,
  `MeasureTheory.hasZeroConformalCapacity_iff`, `MeasureTheory.hasZeroConformalCapacity_empty`,
  `MeasureTheory.HasZeroConformalCapacity.mono`: sets of zero conformal capacity.
- `MeasureTheory.conformalCondenserCapacity_singleton`,
  `MeasureTheory.hasZeroConformalCapacity_singleton`,
  `MeasureTheory.hasZeroConformalCapacity_finite`,
  `MeasureTheory.conformalCondenserCapacity_closedBall_pos`,
  `MeasureTheory.not_hasZeroConformalCapacity_closedBall`: zero-capacity and positive-capacity
  witnesses under standard Lean axioms.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

namespace MeasureTheory

section GeneralInnerProduct

variable {E_sp : Type*} [NormedAddCommGroup E_sp] [InnerProductSpace ℝ E_sp]
  [FiniteDimensional ℝ E_sp] [MeasurableSpace E_sp]

/-- Variational nonnegative relative Sobolev `p`-capacity of `K ⊆ E_sp` in `Ω : Opens E_sp`,
defined as the infimum of `∫⁻ x in Ω, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m` over test functions
`u : 𝓓(Ω, ℝ)` satisfying `∀ x, 0 ≤ u x` and `∀ x ∈ K, 1 ≤ u x`. -/
noncomputable def relNonnegSobolevCapacity (m : Measure E_sp) (p : ℝ) (K : Set E_sp)
    (Ω : Opens E_sp) : ℝ≥0∞ :=
  sInf ((fun u : 𝓓(Ω, ℝ) ↦ ∫⁻ x in Ω, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m) ''
    {u : 𝓓(Ω, ℝ) | (∀ x, 0 ≤ u x) ∧ ∀ x ∈ K, 1 ≤ u x})

/-- Definitional equation for `MeasureTheory.relNonnegSobolevCapacity`. -/
theorem relNonnegSobolevCapacity_def (m : Measure E_sp) (p : ℝ) (K : Set E_sp)
    (Ω : Opens E_sp) :
    relNonnegSobolevCapacity m p K Ω =
      sInf ((fun u : 𝓓(Ω, ℝ) ↦ ∫⁻ x in Ω, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m) ''
        {u : 𝓓(Ω, ℝ) | (∀ x, 0 ≤ u x) ∧ ∀ x ∈ K, 1 ≤ u x}) := rfl

/-- Any nonnegative test function `u : 𝓓(Ω, ℝ)` with `1 ≤ u` on `K` upper-bounds
`MeasureTheory.relNonnegSobolevCapacity m p K Ω`. -/
theorem relNonnegSobolevCapacity_le_lintegral (m : Measure E_sp) (p : ℝ)
    {K : Set E_sp} {Ω : Opens E_sp} {u : 𝓓(Ω, ℝ)}
    (hnn : ∀ x, 0 ≤ u x) (hu : ∀ x ∈ K, 1 ≤ u x) :
    relNonnegSobolevCapacity m p K Ω ≤ ∫⁻ x in Ω, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m :=
  sInf_le ⟨u, ⟨hnn, hu⟩, rfl⟩

/-- Lower-bound characterization of `MeasureTheory.relNonnegSobolevCapacity m p K Ω` over
nonnegative test functions `u : 𝓓(Ω, ℝ)` satisfying `1 ≤ u` on `K`. -/
theorem le_relNonnegSobolevCapacity_iff {m : Measure E_sp} {p : ℝ}
    {K : Set E_sp} {Ω : Opens E_sp} {c : ℝ≥0∞} :
    c ≤ relNonnegSobolevCapacity m p K Ω ↔
      ∀ u : 𝓓(Ω, ℝ), (∀ x, 0 ≤ u x) → (∀ x ∈ K, 1 ≤ u x) →
        c ≤ ∫⁻ x in Ω, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m := by
  rw [relNonnegSobolevCapacity_def, sInf_image, le_iInf_iff]; simp

private lemma setLIntegral_enorm_gradient_rpow_eq_lintegral (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) {Ω : Opens E_sp} (u : 𝓓(Ω, ℝ)) :
    ∫⁻ x in Ω, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m =
      ∫⁻ x, ‖gradient (u : E_sp → ℝ) x‖ₑ ^ p ∂m :=
  setLIntegral_eq_of_support_subset fun _ hx ↦ by
    rw [Function.mem_support] at hx
    exact by_contra fun hxΩ ↦ hx (by
      simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hxΩ (u.tsupport_subset h),
        ENNReal.zero_rpow_of_pos hp])

private lemma lintegral_enorm_rpow_eq_eLpNorm_rpow {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {p : ℝ} (hp : 0 < p) {g : α → G}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = eLpNorm g (ENNReal.ofReal p) μ ^ p := by
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hpE_top : pE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto : pE.toReal = p := ENNReal.toReal_ofReal hp.le
  calc ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ∫⁻ x, ‖g x‖ₑ ^ pE.toReal ∂μ := by rw [hto]
    _ = eLpNorm' g pE.toReal μ ^ pE.toReal :=
        lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hpE0 hpE_top)
    _ = eLpNorm g pE μ ^ p := by rw [← eLpNorm_eq_eLpNorm' hpE0 hpE_top hg, hto]

/-- For `0 < p`, `MeasureTheory.relNonnegSobolevCapacity m p ∅ Ω = 0`. -/
@[simp] theorem relNonnegSobolevCapacity_empty (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) (Ω : Opens E_sp) : relNonnegSobolevCapacity m p ∅ Ω = 0 :=
  nonpos_iff_eq_zero.1 ((relNonnegSobolevCapacity_le_lintegral m p (u := (0 : 𝓓(Ω, ℝ)))
    (fun _ ↦ le_rfl) (by simp)).trans (by simp [ENNReal.zero_rpow_of_pos hp]))

/-- Monotonicity of `MeasureTheory.relNonnegSobolevCapacity` in `K₁ ⊆ K₂`. -/
@[gcongr] theorem relNonnegSobolevCapacity_mono_set (m : Measure E_sp) (p : ℝ)
    {K₁ K₂ : Set E_sp} (hK : K₁ ⊆ K₂) (Ω : Opens E_sp) :
    relNonnegSobolevCapacity m p K₁ Ω ≤ relNonnegSobolevCapacity m p K₂ Ω :=
  le_relNonnegSobolevCapacity_iff.2 fun _ hnn hu ↦
    relNonnegSobolevCapacity_le_lintegral m p hnn fun x hx ↦ hu x (hK hx)

/-- Domain antitonicity of `MeasureTheory.relNonnegSobolevCapacity` via zero extension along
`Ω₁ ≤ Ω₂` (`0 < p`). -/
theorem relNonnegSobolevCapacity_anti_domain (m : Measure E_sp) {p : ℝ}
    (hp : 0 < p) (K : Set E_sp) {Ω₁ Ω₂ : Opens E_sp} (hΩ : Ω₁ ≤ Ω₂) :
    relNonnegSobolevCapacity m p K Ω₂ ≤ relNonnegSobolevCapacity m p K Ω₁ :=
  le_relNonnegSobolevCapacity_iff.2 fun u hnn hu ↦
    (relNonnegSobolevCapacity_le_lintegral m p (u := u.extendDomain hΩ)
      (fun x ↦ by simpa using hnn x) (fun x hx ↦ by simpa using hu x hx)).trans_eq <| by
      rw [setLIntegral_enorm_gradient_rpow_eq_lintegral m hp (u.extendDomain hΩ),
        setLIntegral_enorm_gradient_rpow_eq_lintegral m hp u, TestFunction.coe_extendDomain]

/-- If `¬ K ⊆ Ω`, no test function in `𝓓(Ω, ℝ)` satisfies `1 ≤ u` on `K`, so
`MeasureTheory.relNonnegSobolevCapacity m p K Ω = ⊤`. -/
theorem relNonnegSobolevCapacity_eq_top_of_not_subset (m : Measure E_sp) (p : ℝ)
    {K : Set E_sp} {Ω : Opens E_sp} (hnot : ¬ K ⊆ Ω) :
    relNonnegSobolevCapacity m p K Ω = ⊤ :=
  let ⟨x₀, hx₀K, hx₀Ω⟩ := not_subset.1 hnot
  eq_top_iff.2 <| le_relNonnegSobolevCapacity_iff.2 fun u _ hu ↦
    False.elim (by linarith [hu x₀ hx₀K, show u x₀ = 0 from u.zero_on_compl hx₀Ω])

/-- Smooth-bump finiteness of `MeasureTheory.relNonnegSobolevCapacity` on `Metric.closedBall c r`
when `Metric.closedBall c R ⊆ Ω` (`0 < r < R`, `0 < p`). -/
theorem relNonnegSobolevCapacity_closedBall_lt_top [OpensMeasurableSpace E_sp] (m : Measure E_sp)
    [m.IsAddHaarMeasure] {p : ℝ} (hp : 0 < p) {Ω : Opens E_sp} {c : E_sp} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hball : Metric.closedBall c R ⊆ Ω) :
    relNonnegSobolevCapacity m p (Metric.closedBall c r) Ω < ⊤ := by
  let χ : ContDiffBump c := ⟨r, R, hr, hrR⟩
  let u : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq ▸ hball⟩
  have hmem := u.hasCompactSupport.memLp_gradient (μ := m.restrict Ω) (p := ENNReal.ofReal p)
    (u.contDiff.of_le (by simp))
  exact (relNonnegSobolevCapacity_le_lintegral m p (u := u)
    (fun _ ↦ χ.nonneg) fun _ hx ↦ (χ.one_of_mem_closedBall hx).ge).trans_lt <|
    (lintegral_enorm_rpow_eq_eLpNorm_rpow hp hmem.aestronglyMeasurable).trans_lt <|
      ENNReal.rpow_lt_top_of_nonneg hp.le hmem.eLpNorm_lt_top.ne

/-- Comparison between unrestricted relative Sobolev `p`-capacity and nonnegative-test relative
Sobolev `p`-capacity. -/
theorem relSobolevCapacity_le_relNonnegSobolevCapacity (m : Measure E_sp) (p : ℝ)
    (K : Set E_sp) (Ω : Opens E_sp) :
    relSobolevCapacity m p K Ω ≤ relNonnegSobolevCapacity m p K Ω :=
  le_relNonnegSobolevCapacity_iff.2 fun _ _ hu ↦
    relSobolevCapacity_le_lintegral m p hu

end GeneralInnerProduct

section ConformalCondenser

/-- Variational conformal $d$-capacity $\mathrm{cap}_d(K, \Omega)$ of $K \subseteq \mathbb{R}^d$
relative to an open set $\Omega \subseteq \mathbb{R}^d$, defined as
`relNonnegSobolevCapacity volume (d : ℝ) K Ω`. -/
noncomputable def conformalCondenserCapacity (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  relNonnegSobolevCapacity volume (d : ℝ) K Ω

/-- Definitional equation for `MeasureTheory.conformalCondenserCapacity`. -/
theorem conformalCondenserCapacity_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    conformalCondenserCapacity d K Ω = relNonnegSobolevCapacity volume (d : ℝ) K Ω := rfl

/-- Any nonnegative test function `u : 𝓓(Ω, ℝ)` with `1 ≤ u` on `K` upper-bounds
`MeasureTheory.conformalCondenserCapacity d K Ω`. -/
theorem conformalCondenserCapacity_le_lintegral {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : 𝓓(Ω, ℝ)}
    (hnn : ∀ x, 0 ≤ u x) (hu : ∀ x ∈ K, 1 ≤ u x) :
    conformalCondenserCapacity d K Ω ≤
      ∫⁻ x in Ω, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ) :=
  relNonnegSobolevCapacity_le_lintegral volume (d : ℝ) hnn hu

/-- Lower-bound characterization of `MeasureTheory.conformalCondenserCapacity d K Ω`. -/
theorem le_conformalCondenserCapacity_iff {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : ℝ≥0∞} :
    c ≤ conformalCondenserCapacity d K Ω ↔
      ∀ u : 𝓓(Ω, ℝ), (∀ x, 0 ≤ u x) → (∀ x ∈ K, 1 ≤ u x) →
        c ≤ ∫⁻ x in Ω, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ) :=
  le_relNonnegSobolevCapacity_iff

/-- For `0 < d`, `MeasureTheory.conformalCondenserCapacity d ∅ Ω = 0`. -/
@[simp] theorem conformalCondenserCapacity_empty {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) : conformalCondenserCapacity d ∅ Ω = 0 :=
  relNonnegSobolevCapacity_empty volume (Nat.cast_pos.2 hd) Ω

/-- Monotonicity of `MeasureTheory.conformalCondenserCapacity` in `K₁ ⊆ K₂`. -/
@[gcongr] theorem conformalCondenserCapacity_mono_set (d : ℕ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK : K₁ ⊆ K₂)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    conformalCondenserCapacity d K₁ Ω ≤ conformalCondenserCapacity d K₂ Ω :=
  relNonnegSobolevCapacity_mono_set volume (d : ℝ) hK Ω

/-- Domain antitonicity of `MeasureTheory.conformalCondenserCapacity` along `Ω₁ ≤ Ω₂` (`0 < d`). -/
theorem conformalCondenserCapacity_anti_domain {d : ℕ} (hd : 0 < d)
    (K : Set (EuclideanSpace ℝ (Fin d))) {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω₁ ≤ Ω₂) :
    conformalCondenserCapacity d K Ω₂ ≤ conformalCondenserCapacity d K Ω₁ :=
  relNonnegSobolevCapacity_anti_domain volume (Nat.cast_pos.2 hd) K hΩ

/-- If `¬ K ⊆ Ω`, then `MeasureTheory.conformalCondenserCapacity d K Ω = ⊤`. -/
theorem conformalCondenserCapacity_eq_top_of_not_subset (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hnot : ¬ K ⊆ Ω) : conformalCondenserCapacity d K Ω = ⊤ :=
  relNonnegSobolevCapacity_eq_top_of_not_subset volume (d : ℝ) hnot

/-- Smooth-bump finiteness of `MeasureTheory.conformalCondenserCapacity` on closed balls
(`0 < d`, `0 < r < R`, `closedBall c R ⊆ Ω`). -/
theorem conformalCondenserCapacity_closedBall_lt_top {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hball : Metric.closedBall c R ⊆ Ω) :
    conformalCondenserCapacity d (Metric.closedBall c r) Ω < ⊤ :=
  relNonnegSobolevCapacity_closedBall_lt_top volume (Nat.cast_pos.2 hd) hr hrR hball

/-- Comparison `relSobolevCapacity volume (d : ℝ) K Ω ≤ conformalCondenserCapacity d K Ω`. -/
theorem relSobolevCapacity_le_conformalCondenserCapacity (d : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    relSobolevCapacity volume (d : ℝ) K Ω ≤ conformalCondenserCapacity d K Ω :=
  relSobolevCapacity_le_relNonnegSobolevCapacity volume (d : ℝ) K Ω

/-- A subset $C \subseteq \mathbb{R}^d$ has *zero conformal capacity* if every compact subset
$F \subseteq C$ has zero conformal $d$-capacity in every bounded open set $A \supseteq F$. -/
def HasZeroConformalCapacity (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ F ⊆ C, IsCompact F → ∀ A : Opens (EuclideanSpace ℝ (Fin d)),
    F ⊆ A → Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin d))) →
      conformalCondenserCapacity d F A = 0

/-- Definitional equation for `MeasureTheory.HasZeroConformalCapacity`. -/
theorem hasZeroConformalCapacity_def (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    HasZeroConformalCapacity d C =
      (∀ F ⊆ C, IsCompact F → ∀ A : Opens (EuclideanSpace ℝ (Fin d)),
        F ⊆ A → Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin d))) →
          conformalCondenserCapacity d F A = 0) := rfl

/-- Characterization of `MeasureTheory.HasZeroConformalCapacity`. -/
@[simp, grind =] theorem hasZeroConformalCapacity_iff {d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} :
    HasZeroConformalCapacity d C ↔
      ∀ F ⊆ C, IsCompact F → ∀ A : Opens (EuclideanSpace ℝ (Fin d)),
        F ⊆ A → Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin d))) →
          conformalCondenserCapacity d F A = 0 := Iff.rfl

/-- For `0 < d`, the empty set has zero conformal capacity. -/
theorem hasZeroConformalCapacity_empty {d : ℕ} (hd : 0 < d) :
    HasZeroConformalCapacity d (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro F hF _ A _ _
  rw [subset_empty_iff.1 hF]
  exact conformalCondenserCapacity_empty hd A

/-- Anti-monotonicity of `MeasureTheory.HasZeroConformalCapacity` under set inclusion. -/
theorem HasZeroConformalCapacity.mono {d : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C₁ ⊆ C₂) (h₂ : HasZeroConformalCapacity d C₂) :
    HasZeroConformalCapacity d C₁ :=
  fun F hF hFc A hFA hAb ↦ h₂ F (hF.trans hC) hFc A hFA hAb

private lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcd.continuous_deriv (by simp)).continuousOn
  have hzero : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ max M 0 + 1 := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hM t ht).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
    · have h0 : deriv Real.smoothTransition t = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt
        · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
            (Iio_mem_nhds hlt) fun _ hs ↦ Real.smoothTransition.zero_of_nonpos hs.le)).deriv
        · exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
            (Ioi_mem_nhds hgt) fun _ hs ↦ Real.smoothTransition.one_of_one_le hs.le)).deriv
      rw [h0, norm_zero]; positivity
  exact ⟨max M 0 + 1, by positivity, hzero⟩

private lemma lintegral_inv_Ioo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (r₂ / r₁)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo r₁ r₂) :=
    (continuousOn_inv₀.mono fun r (hr' : r ∈ Icc r₁ r₂) ↦
      (hr₁.trans_le hr'.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo r₁ r₂)] fun r : ℝ ↦ r⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr' using
      inv_nonneg.mpr (hr₁.trans hr'.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, integral_inv_of_pos hr₁ (hr₁.trans hr)]

private lemma exists_radialLogCutoff_testFunction {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hball : Metric.closedBall x₀ r₂ ⊆ Ω)
    (hM_pos : 0 < M) (hM : ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ M) :
    ∃ u : 𝓓(Ω, ℝ), (∀ x, 0 ≤ u x) ∧ u x₀ = 1 ∧
      ∫⁻ x in Ω, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ) ≤
        ENNReal.ofReal (unitSphereArea d * M ^ d / Real.log (r₂ / r₁) ^ (d - 1)) := by
  have hd_pos : 0 < d := Nat.zero_lt_two.trans_le hd
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - t)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ_nonneg (t : ℝ) : 0 ≤ ψ t := Real.smoothTransition.nonneg (1 - t)
  have hψ_le_one (t : ℝ) : ψ t ≤ 1 := Real.smoothTransition.le_one (1 - t)
  have hψ_one {t : ℝ} (ht : t ≤ 0) : ψ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hψ_zero {t : ℝ} (ht : 1 ≤ t) : ψ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ_deriv (t : ℝ) : ‖deriv ψ t‖ ≤ M := by
    have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 - t)) (1 - t) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (1 - t)).hasDerivAt
    have hd_ψ : HasDerivAt ψ (deriv Real.smoothTransition (1 - t) * (-1)) t :=
      hd_st.comp t ((hasDerivAt_id t).const_sub 1)
    rw [hd_ψ.deriv, mul_neg_one, norm_neg]
    exact hM (1 - t)
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ψ ((Real.log ‖x - x₀‖ - Real.log r₁) / Real.log (r₂ / r₁))
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if dist x x₀ < r₁ then 1 else ψ (Real.log (dist x x₀ / r₁) / Real.log (r₂ / r₁))
  have hf_eq_g {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ x₀) : f y = g y := by
    have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hlog_eq : Real.log (dist y x₀ / r₁) = Real.log ‖y - x₀‖ - Real.log r₁ := by
      rw [dist_eq_norm, Real.log_div hnorm_pos.ne' hr₁.ne']
    by_cases hlt : dist y x₀ < r₁
    · have hdiv_lt : dist y x₀ / r₁ < 1 := (div_lt_one hr₁).mpr hlt
      have hdiv_pos : 0 < dist y x₀ / r₁ := div_pos (dist_eq_norm y x₀ ▸ hnorm_pos) hr₁
      have harg_neg : (Real.log ‖y - x₀‖ - Real.log r₁) / Real.log (r₂ / r₁) ≤ 0 := by
        rw [← hlog_eq]
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hdiv_pos.le hdiv_lt.le) hlog_pos.le
      simp [f, g, hlt, hψ_one harg_neg]
    · simp [f, g, hlt, hlog_eq]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    rcases eq_or_ne x x₀ with rfl | hx
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds x hr₁] with y hy
      simp [f, Metric.mem_ball.mp hy]
    · have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g x := by
        have hsub : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
          contDiffAt_id.sub contDiffAt_const
        have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖) x :=
          (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x hsub
        have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖y - x₀‖) x :=
          hnorm.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
        exact hψ_cd.contDiffAt.comp x ((hlog.sub contDiffAt_const).div_const _)
      refine hg_cd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact hf_eq_g hy
  have hf_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ f x := by
    dsimp [f]; split_ifs
    · exact zero_le_one
    · exact hψ_nonneg _
  have hf_le_one (x : EuclideanSpace ℝ (Fin d)) : f x ≤ 1 := by
    dsimp [f]; split_ifs
    · exact le_rfl
    · exact hψ_le_one _
  have hf_zero_of_le {x : EuclideanSpace ℝ (Fin d)} (hx : r₂ ≤ ‖x - x₀‖) : f x = 0 := by
    have hnot : ¬ dist x x₀ < r₁ := by rw [dist_eq_norm]; linarith
    have harg : 1 ≤ Real.log (dist x x₀ / r₁) / Real.log (r₂ / r₁) := by
      rw [one_le_div hlog_pos, dist_eq_norm]
      exact Real.log_le_log (div_pos (hr₁.trans hr) hr₁) (div_le_div_of_nonneg_right hx hr₁.le)
    simp [f, hnot, hψ_zero harg]
  have hf_one_of_le {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ ≤ r₁) : f x = 1 := by
    by_cases hlt : dist x x₀ < r₁
    · simp [f, hlt]
    · have hdist_eq : ‖x - x₀‖ = r₁ := le_antisymm hx (not_lt.mp (dist_eq_norm x x₀ ▸ hlt))
      have hne : x ≠ x₀ := sub_ne_zero.mp (norm_pos_iff.mp (hdist_eq ▸ hr₁))
      rw [hf_eq_g hne]
      simp [g, hdist_eq, hψ_one le_rfl]
  have hf_tsub : tsupport f ⊆ Metric.closedBall x₀ r₂ := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support, ne_eq] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_not_gt fun hgt ↦ hx (hf_zero_of_le hgt.le)
  have hf_supp : HasCompactSupport f :=
    (isCompact_closedBall x₀ r₂).of_isClosed_subset (isClosed_tsupport f) hf_tsub
  let u : 𝓓(Ω, ℝ) := ⟨f, hf_cd, hf_supp, hf_tsub.trans hball⟩
  have hf_x₀ : u x₀ = 1 := hf_one_of_le (by simp [hr₁.le])
  have hgrad_bound : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ) ≤
        (Metric.sphericalRing r₁ r₂ x₀).indicator
          (fun y ↦ ENNReal.ofReal ((M * (Real.log (r₂ / r₁) * ‖y - x₀‖)⁻¹) ^ d)) x := by
    intro x
    by_cases hx : x ∈ Metric.sphericalRing r₁ r₂ x₀
    · rw [indicator_of_mem hx, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hd_rpos.le, Real.rpow_natCast]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ d)
      rw [Metric.mem_sphericalRing_iff_norm] at hx
      have hne : x ≠ x₀ := sub_ne_zero.mp (norm_pos_iff.mp (hr₁.trans hx.1))
      have hfg_nhds : f =ᶠ[𝓝 x] g :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hne) fun _ hy ↦ hf_eq_g hy
      have hfd_eq : fderiv ℝ f x = fderiv ℝ g x := hfg_nhds.fderiv_eq
      let t : ℝ := (Real.log ‖x - x₀‖ - Real.log r₁) / Real.log (r₂ / r₁)
      have hlog_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖y - x₀‖)
          ((‖x - x₀‖ ^ 2)⁻¹ • innerSL ℝ (x - x₀)) x := by
        have hcomp := (TauCeti.hasFDerivAt_log_norm_of_ne (sub_ne_zero.mpr hne)).comp x
          ((hasFDerivAt_id x).sub_const x₀)
        refine hcomp.congr_fderiv ?_
        ext v; simp
      have harg_fd : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            (Real.log ‖y - x₀‖ - Real.log r₁) / Real.log (r₂ / r₁))
          ((Real.log (r₂ / r₁))⁻¹ • ((‖x - x₀‖ ^ 2)⁻¹ • innerSL ℝ (x - x₀))) x := by
        convert (hlog_fd.sub_const (Real.log r₁)).const_mul (Real.log (r₂ / r₁))⁻¹ using 1
        ext y; simp [div_eq_mul_inv, mul_comm]
      have hg_fd : HasFDerivAt g
          (deriv ψ t • ((Real.log (r₂ / r₁))⁻¹ • ((‖x - x₀‖ ^ 2)⁻¹ • innerSL ℝ (x - x₀)))) x :=
        show HasFDerivAt (ψ ∘ fun y : EuclideanSpace ℝ (Fin d) ↦
            (Real.log ‖y - x₀‖ - Real.log r₁) / Real.log (r₂ / r₁))
          (deriv ψ t • ((Real.log (r₂ / r₁))⁻¹ • ((‖x - x₀‖ ^ 2)⁻¹ • innerSL ℝ (x - x₀)))) x from
          (hψ_cd.differentiable (by decide) t).hasDerivAt.comp_hasFDerivAt x harg_fd
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      change ‖fderiv ℝ f x‖ ≤ _
      rw [hfd_eq, hg_fd.fderiv, norm_smul, norm_smul, norm_smul, innerSL_apply_norm,
        Real.norm_of_nonneg (inv_nonneg.mpr hlog_pos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      have hnorm_pos : 0 < ‖x - x₀‖ := hr₁.trans hx.1
      have hsimp : (Real.log (r₂ / r₁))⁻¹ * ((‖x - x₀‖ ^ 2)⁻¹ * ‖x - x₀‖) =
          (Real.log (r₂ / r₁) * ‖x - x₀‖)⁻¹ := by
        field_simp [hlog_pos.ne', hnorm_pos.ne']
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right (hψ_deriv t) (by positivity)
    · rw [indicator_of_notMem hx, ← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv]
      rw [Metric.mem_sphericalRing_iff_norm, not_and_or, not_lt, not_lt] at hx
      have hfd0 : fderiv ℝ f x = 0 := by
        rcases hx with hle | hge
        · have hmax : IsLocalMax f x := Filter.Eventually.of_forall fun y ↦
            (hf_le_one y).trans_eq (hf_one_of_le hle).symm
          exact hmax.fderiv_eq_zero
        · have hmin : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦
            (hf_zero_of_le hge).trans_le (hf_nonneg y)
          exact hmin.fderiv_eq_zero
      change ENNReal.ofReal ‖fderiv ℝ f x‖ ^ (d : ℝ) ≤ 0
      rw [hfd0, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hd_rpos]
  let Φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((M * (Real.log (r₂ / r₁) * r)⁻¹) ^ d)
  have hΦ_meas : Measurable Φ :=
    ((measurable_const.mul (measurable_const.mul measurable_id).inv).pow_const d).ennreal_ofReal
  have hradial :
      (∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Φ ‖x - x₀‖) =
        ENNReal.ofReal (unitSphereArea d * M ^ d / Real.log (r₂ / r₁) ^ (d - 1)) := by
    rw [setLIntegral_sphericalRing_radial hd_pos x₀ hr₁.le r₂ hΦ_meas]
    have hrad_congr :
        (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ (d - 1)) * Φ r) =
          ENNReal.ofReal (M ^ d / Real.log (r₂ / r₁) ^ d) *
            ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r⁻¹ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
      have hr_pos : 0 < r := hr₁.trans hr_mem.1
      dsimp [Φ]
      rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hM_pos.le d) (pow_nonneg hlog_pos.le d))]
      congr 1
      have hpow_r : r ^ d = r ^ (d - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hd_pos)]
      rw [mul_pow, inv_pow, mul_pow, hpow_r]
      field_simp [hlog_pos.ne', hr_pos.ne']
    rw [hrad_congr, lintegral_inv_Ioo hr₁ hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (unitSphereArea_nonneg d),
      ← ENNReal.ofReal_mul (mul_nonneg (unitSphereArea_nonneg d)
        (div_nonneg (pow_nonneg hM_pos.le d) (pow_nonneg hlog_pos.le d)))]
    congr 1
    have hpow_l : Real.log (r₂ / r₁) ^ d =
        Real.log (r₂ / r₁) ^ (d - 1) * Real.log (r₂ / r₁) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hd_pos)]
    rw [hpow_l]
    field_simp [hlog_pos.ne']
  refine ⟨u, hf_nonneg, hf_x₀, ?_⟩
  calc ∫⁻ x in Ω, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ)
      = ∫⁻ x, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ) :=
          setLIntegral_enorm_gradient_rpow_eq_lintegral volume hd_rpos u
    _ ≤ ∫⁻ x, (Metric.sphericalRing r₁ r₂ x₀).indicator (fun y ↦ Φ ‖y - x₀‖) x :=
          lintegral_mono hgrad_bound
    _ = ∫⁻ x in Metric.sphericalRing r₁ r₂ x₀, Φ ‖x - x₀‖ :=
          lintegral_indicator (Metric.isOpen_sphericalRing r₁ r₂ x₀).measurableSet _
    _ = ENNReal.ofReal (unitSphereArea d * M ^ d / Real.log (r₂ / r₁) ^ (d - 1)) := hradial

/-- The conformal $d$-capacity of a singleton $\{x_0\}$ relative to any open neighborhood
$\Omega \ni x_0$ in $\mathbb{R}^d$ ($d \ge 2$) is zero. -/
theorem conformalCondenserCapacity_singleton {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hx₀ : x₀ ∈ Ω) : conformalCondenserCapacity d {x₀} Ω = 0 := by
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let r₂ : ℝ := R / 2
  have hr₂ : 0 < r₂ := half_pos hR
  have hr₂_sub : Metric.closedBall x₀ r₂ ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hR_sub
  obtain ⟨M, hM_pos, hM⟩ := exists_deriv_smoothTransition_bound
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  let B : ℝ := max 1 (unitSphereArea d * M ^ d / (ε : ℝ) + 1)
  have hB_pos : 0 < B := lt_max_of_lt_left zero_lt_one
  let r₁ : ℝ := r₂ * Real.exp (-B)
  have hr₁_pos : 0 < r₁ := mul_pos hr₂ (Real.exp_pos _)
  have hr₁_lt : r₁ < r₂ := mul_lt_of_lt_one_right hr₂ (Real.exp_lt_one_iff.mpr (by linarith))
  have hlog_eq : Real.log (r₂ / r₁) = B := by
    have hdiv : r₂ / r₁ = Real.exp B := by
      dsimp [r₁]; rw [div_mul_eq_div_div, div_self hr₂.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp]
  obtain ⟨u, hunn, hux₀, huint⟩ := exists_radialLogCutoff_testFunction hd x₀ hr₁_pos hr₁_lt
    hr₂_sub hM_pos hM
  calc conformalCondenserCapacity d {x₀} Ω
      ≤ ∫⁻ x in Ω, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ^ (d : ℝ) :=
          conformalCondenserCapacity_le_lintegral hunn (fun x hx ↦ by
            rw [mem_singleton_iff.mp hx, hux₀])
    _ ≤ ENNReal.ofReal (unitSphereArea d * M ^ d / B ^ (d - 1)) := by
          rwa [hlog_eq] at huint
    _ ≤ ε := by
          have hB_pow : B ≤ B ^ (d - 1) := le_self_pow₀ (le_max_left _ _) (by omega)
          have h1 : unitSphereArea d * M ^ d / B ^ (d - 1) ≤ unitSphereArea d * M ^ d / B :=
            div_le_div_of_nonneg_left
              (mul_nonneg (unitSphereArea_nonneg d) (pow_nonneg hM_pos.le d))
              hB_pos hB_pow
          have h2 : unitSphereArea d * M ^ d / B ≤ (ε : ℝ) := by
            rw [div_le_iff₀ hB_pos]
            have hB_gt : unitSphereArea d * M ^ d / (ε : ℝ) < B :=
              lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
            linarith [(div_lt_iff₀ hε_pos).mp hB_gt]
          simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- Every singleton $\{x_0\} \subseteq \mathbb{R}^d$ ($d \ge 2$) has zero conformal capacity. -/
theorem hasZeroConformalCapacity_singleton {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) : HasZeroConformalCapacity d {x₀} := by
  intro F hF _ A hFA _
  rcases eq_empty_or_nonempty F with rfl | hne
  · exact conformalCondenserCapacity_empty (Nat.zero_lt_two.trans_le hd) A
  · obtain ⟨y, hy⟩ := hne
    have hFy : F = {x₀} := subset_antisymm hF (singleton_subset_iff.mpr (hF hy ▸ hy))
    rw [hFy] at hFA ⊢
    exact conformalCondenserCapacity_singleton hd x₀ (hFA rfl)

private lemma finset_sum_testFunction_apply {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} (s : Finset ι) (u : ι → 𝓓(Ω, ℝ)) (y : E) :
    (∑ x ∈ s, u x : 𝓓(Ω, ℝ)) y = ∑ x ∈ s, u x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact congrArg (u a y + ·) ih

private lemma gradient_finset_sum_testFunction {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Opens E} (s : Finset ι)
    (u : ι → 𝓓(Ω, ℝ)) (y : E) :
    gradient ((∑ x ∈ s, u x : 𝓓(Ω, ℝ)) : E → ℝ) y =
      ∑ x ∈ s, gradient (u x : E → ℝ) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have h1 : DifferentiableAt ℝ (u a : E → ℝ) y :=
      (u a).contDiff.differentiable (by simp) y
    have h2 : DifferentiableAt ℝ ((∑ x ∈ t, u x : 𝓓(Ω, ℝ)) : E → ℝ) y :=
      (∑ x ∈ t, u x : 𝓓(Ω, ℝ)).contDiff.differentiable (by simp) y
    simp only [gradient, FunLike.coe_add, fderiv_add h1 h2, map_add]
    exact congrArg (_ + ·) ih

/-- Every finite subset of $\mathbb{R}^d$ ($d \ge 2$) has zero conformal capacity. -/
theorem hasZeroConformalCapacity_finite {d : ℕ} (hd : 2 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : C.Finite) : HasZeroConformalCapacity d C := by
  intro F hF _ A hFA _
  have hF_fin : F.Finite := hC.subset hF
  let S : Finset (EuclideanSpace ℝ (Fin d)) := hF_fin.toFinset
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have hFe : F = ∅ := by simpa [S] using hSe
    rw [hFe]
    exact conformalCondenserCapacity_empty (Nat.zero_lt_two.trans_le hd) A
  · have hd_pos : 0 < d := Nat.zero_lt_two.trans_le hd
    have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_of_lt hd_pos
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    let δ_val : ℝ := ((ε : ℝ) ^ (1 / (d : ℝ)) / (S.card : ℝ)) ^ d
    have hδ_val_pos : 0 < δ_val := by dsimp [δ_val]; positivity
    let δ : ℝ≥0 := ⟨δ_val, hδ_val_pos.le⟩
    have hδ_pos : 0 < δ := NNReal.coe_pos.mp hδ_val_pos
    have hex (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S) : ∃ u : 𝓓(A, ℝ),
        (∀ y, 0 ≤ u y) ∧ 1 ≤ u x ∧
          ∫⁻ y in A, ‖gradient (u : EuclideanSpace ℝ (Fin d) → ℝ) y‖ₑ ^ (d : ℝ) < δ := by
      have hcap : conformalCondenserCapacity d {x} A = 0 :=
        conformalCondenserCapacity_singleton hd x (hFA (hF_fin.mem_toFinset.mp hx))
      have hlt : conformalCondenserCapacity d {x} A < (δ : ℝ≥0∞) := by
        rw [hcap]; exact ENNReal.coe_pos.mpr hδ_pos
      obtain ⟨_, ⟨u, ⟨hnn, hu⟩, rfl⟩, hult⟩ :=
        sInf_lt_iff.1 (conformalCondenserCapacity_def d {x} A ▸ hlt)
      exact ⟨u, hnn, hu x rfl, hult⟩
    choose! u hu_nn hu_one hu_lt using hex
    let U : 𝓓(A, ℝ) := ∑ x ∈ S, u x
    have hU_nn (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ U y := by
      dsimp [U]; rw [finset_sum_testFunction_apply]
      exact Finset.sum_nonneg fun x hx ↦ hu_nn x hx y
    have hU_adm (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ F) : 1 ≤ U y := by
      have hyS : y ∈ S := hF_fin.mem_toFinset.mpr hy
      dsimp [U]; rw [finset_sum_testFunction_apply]
      exact (hu_one y hyS).trans (Finset.single_le_sum (fun x hx ↦ hu_nn x hx y) hyS)
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x y ↦ gradient (u x : EuclideanSpace ℝ (Fin d) → ℝ) y
    have hg_meas (x : EuclideanSpace ℝ (Fin d)) :
        AEStronglyMeasurable (g x) (volume.restrict A) :=
      ((u x).contDiff.continuous_gradient (by simp)).aestronglyMeasurable
    have hterm (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S) :
        eLpNorm (g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A) ≤
          ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ)) / (S.card : ℝ)) := by
      have hint : eLpNorm (g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A) ^ (d : ℝ) ≤
          ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ)) / (S.card : ℝ)) ^ (d : ℝ) := by
        rw [← lintegral_enorm_rpow_eq_eLpNorm_rpow hd_rpos (hg_meas x)]
        refine (hu_lt x hx).le.trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_rpos.le, Real.rpow_natCast,
          ← ENNReal.ofReal_coe_nnreal]
        rfl
      calc eLpNorm (g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A)
          = (eLpNorm (g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A) ^ (d : ℝ)) ^
              (1 / (d : ℝ)) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hd_rpos.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ)) / (S.card : ℝ)) ^ (d : ℝ)) ^
              (1 / (d : ℝ)) := ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hd_rpos.le)
        _ = ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ)) / (S.card : ℝ)) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hd_rpos.ne', ENNReal.rpow_one]
    have hnorm : eLpNorm (∑ x ∈ S, g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A) ≤
        ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ))) := by
      calc eLpNorm (∑ x ∈ S, g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A)
          ≤ ∑ x ∈ S, eLpNorm (g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A) :=
            eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hd1)
        _ ≤ ∑ _x ∈ S, ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ)) / (S.card : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hcard_pos.ne']
    calc conformalCondenserCapacity d F A
        ≤ ∫⁻ y in A, ‖gradient (U : EuclideanSpace ℝ (Fin d) → ℝ) y‖ₑ ^ (d : ℝ) :=
            conformalCondenserCapacity_le_lintegral hU_nn hU_adm
      _ = eLpNorm (∑ x ∈ S, g x) (ENNReal.ofReal (d : ℝ)) (volume.restrict A) ^ (d : ℝ) := by
            simp_rw [show ∀ y, gradient (U : EuclideanSpace ℝ (Fin d) → ℝ) y = (∑ x ∈ S, g x) y from
              fun y ↦ by dsimp [U]; rw [gradient_finset_sum_testFunction, Finset.sum_apply]]
            exact lintegral_enorm_rpow_eq_eLpNorm_rpow hd_rpos
              (Finset.aestronglyMeasurable_sum S fun x _ ↦ hg_meas x)
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (1 / (d : ℝ))) ^ (d : ℝ) :=
            ENNReal.rpow_le_rpow hnorm hd_rpos.le
      _ = (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_rpos.le,
              ← Real.rpow_mul hε_pos.le, one_div_mul_cancel hd_rpos.ne', Real.rpow_one,
              ENNReal.ofReal_coe_nnreal]

/-- For $1 \le d$, $r > 0$, and any bounded open set $\Omega \subseteq \mathbb{R}^d$, the closed
ball $\overline{B(x_0, r)}$ has strictly positive conformal $d$-capacity in $\Omega$. -/
theorem conformalCondenserCapacity_closedBall_pos {d : ℕ} (hd : 1 ≤ d)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < conformalCondenserCapacity d (Metric.closedBall x₀ r) Ω := by
  cases d with
  | zero => exact absurd hd (by decide)
  | succ n =>
    obtain ⟨R, hR, hΩ_ball⟩ := hΩ.subset_ball_lt 0 x₀
    have hvol_pos : 0 < volume (Metric.closedBall x₀ r) :=
      (Metric.measure_ball_pos volume x₀ hr).trans_le (measure_mono Metric.ball_subset_closedBall)
    have hpoinc :
        volume (Metric.closedBall x₀ r) ≤
          ENNReal.ofReal ((2 * R) ^ ((n + 1 : ℕ) : ℝ)) *
            conformalCondenserCapacity (n + 1) (Metric.closedBall x₀ r) Ω :=
      (volume_le_mul_relSobolevCapacity_of_subset_ball hR hΩ_ball
        (by exact_mod_cast Nat.succ_pos n) measurableSet_closedBall).trans
        (mul_le_mul_of_nonneg_left
          (relSobolevCapacity_le_conformalCondenserCapacity (n + 1) _ _) zero_le)
    by_contra hnot
    rw [nonpos_iff_eq_zero.1 (not_lt.1 hnot), mul_zero] at hpoinc
    exact hvol_pos.not_ge hpoinc

/-- Negative witness for `MeasureTheory.HasZeroConformalCapacity`: for $d \ge 2$ and $r > 0$,
no closed ball $\overline{B(x_0, r)} \subseteq \mathbb{R}^d$ has zero conformal capacity. -/
theorem not_hasZeroConformalCapacity_closedBall {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hd : 2 ≤ d) (hr : 0 < r) :
    ¬ HasZeroConformalCapacity d (Metric.closedBall x₀ r) := by
  intro hzero
  let A : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ (r + 1), Metric.isOpen_ball⟩
  have hcap0 : conformalCondenserCapacity d (Metric.closedBall x₀ r) A = 0 :=
    hzero (Metric.closedBall x₀ r) Subset.rfl (isCompact_closedBall x₀ r) A
      (Metric.closedBall_subset_ball (lt_add_one r)) Metric.isBounded_ball
  have hcap_pos : 0 < conformalCondenserCapacity d (Metric.closedBall x₀ r) A :=
    conformalCondenserCapacity_closedBall_pos (by omega) hr Metric.isBounded_ball
  exact hcap_pos.ne' hcap0

end ConformalCondenser

end MeasureTheory
