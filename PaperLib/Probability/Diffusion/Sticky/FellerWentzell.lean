module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperLib.Probability.LevyProcess.ScaleFunction

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Feller–Wentzell Sticky Generator Domain and Kink-Subtraction Equivalence

This module develops the one-dimensional Feller–Wentzell sticky domain $C^L((0, \infty))$ at an
interior threshold $\zeta > 0$ for the geometric-volatility operator
$L f(x) = \frac{1}{2} \sigma^2 x^2 f''(x)$, its exact $C^2$-plus-kink representation, and classical
solutions of the backward sticky pricing PDE:

1. **Sticky Feller–Wentzell domain**: `PaperLib.ProbabilityTheory.InStickyFellerDomainIoi σ ζ ρ f`
   requires `f` to be continuous on `(0, ∞)`, $C^2$ on `(0, ∞) \ {ζ}`, and to admit finite
   one-sided first and second derivatives `dL, dR, d2L, d2R` at `ζ` satisfying the sticky
   flux-curvature law $\frac{1}{2}\sigma^2 \zeta^2 f''(\zeta-) =
   \frac{1}{2}\sigma^2 \zeta^2 f''(\zeta+) = \frac{1}{2\rho}(f'(\zeta+) - f'(\zeta-))$.
2. **Exact kink-subtraction equivalence**: for `0 < σ`, `0 < ζ`, `0 < ρ`,
   `InStickyFellerDomainIoi σ ζ ρ f` holds if and only if there exists `φ : ℝ → ℝ` with
   `ContDiffOn ℝ 2 φ (Ioi 0)` such that
   `f x = φ x + ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ * max (x - ζ) 0` for all `x > 0`
   (`PaperLib.ProbabilityTheory.inStickyFellerDomainIoi_iff_exists_contDiffOn`).
3. **Right-derivative evaluation and discontinuity criterion**: `ProbabilityTheory.rightDeriv`
   evaluates spatial and temporal right derivatives uniformly across the threshold `ζ`,
   establishing `d2R ≠ 0 ↔ dR ≠ dL` (`PaperLib.ProbabilityTheory.stickyBoundary_d2R_ne_zero_iff`)
   and the exact local-time drift cancellation identity at `ζ`.
4. **Sticky parabolic pricing solutions and examples**:
   `PaperLib.ProbabilityTheory.IsStickyPricingClassicalSol` formalizes classical
   $C^{1, L}([0, T) \times (0, \infty))$ solutions of the backward sticky pricing equation,
   accompanied by explicit closed-form kinked positive and negative examples (including
   non-membership of smooth $x^2$ and the call payoff $(x - \zeta)_+$).

## Main declarations

* `PaperLib.ProbabilityTheory.InStickyFellerDomainIoi`,
  `PaperLib.ProbabilityTheory.inStickyFellerDomainIoi_iff_exists_contDiffOn`: sticky
  Feller–Wentzell domain on `(0, ∞)` and exact $C^2$ kink-subtraction characterization.
* `PaperLib.ProbabilityTheory.stickyBoundary_d2R_ne_zero_iff`,
  `PaperLib.ProbabilityTheory.InStickyFellerDomainIoi.d2R_ne_zero_iff_dR_ne_dL`: equivalence
  between nonvanishing second derivative at `ζ` and slope discontinuity `dR ≠ dL`.
* `PaperLib.ProbabilityTheory.inStickyFellerDomainIoi_iff_of_contDiffOn`,
  `PaperLib.ProbabilityTheory.InStickyFellerDomainIoi.add`,
  `PaperLib.ProbabilityTheory.InStickyFellerDomainIoi.smul`: smooth-membership criterion and
  vector-space closure.
* `PaperLib.ProbabilityTheory.IsStickyPricingClassicalSol`,
  `PaperLib.ProbabilityTheory.IsStickyPricingClassicalSol.inStickyFellerDomainIoi`,
  `PaperLib.ProbabilityTheory.IsStickyPricingClassicalSol.kink_jump_eq_neg_rho_time_rightDeriv`:
  classical sticky pricing PDE solutions (using `ProbabilityTheory.rightDeriv`), and threshold
  local-time cancellation.
* `PaperLib.ProbabilityTheory.exists_nontrivial_inStickyFellerDomainIoi_kink`,
  `PaperLib.ProbabilityTheory.not_inStickyFellerDomainIoi_sq`,
  `PaperLib.ProbabilityTheory.not_inStickyFellerDomainIoi_callPayoff`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_isStickyPricingClassicalSol`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_not_isStickyPricingClassicalSol`: explicit
  positive and negative examples.
-/

public section

open Filter Set ProbabilityTheory
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Sticky Feller–Wentzell domain and discontinuity equivalence -/

section StickyDomain

/-- Membership in the one-dimensional Feller–Wentzell sticky generator domain $C^L((0, \infty))$
at threshold `ζ` with volatility `σ` and stickiness `ρ` (intended for `σ, ζ, ρ > 0`). -/
def InStickyFellerDomainIoi (σ ζ ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ ContDiffOn ℝ 2 f (Ioi 0 \ {ζ}) ∧
    ∃ dL dR d2L d2R : ℝ,
      Tendsto (deriv f) (𝓝[<] ζ) (𝓝 dL) ∧
      Tendsto (deriv f) (𝓝[>] ζ) (𝓝 dR) ∧
      Tendsto (deriv (deriv f)) (𝓝[<] ζ) (𝓝 d2L) ∧
      Tendsto (deriv (deriv f)) (𝓝[>] ζ) (𝓝 d2R) ∧
      (σ ^ 2 * ζ ^ 2 / 2) * d2L = (σ ^ 2 * ζ ^ 2 / 2) * d2R ∧
      (σ ^ 2 * ζ ^ 2 / 2) * d2R = (1 / (2 * ρ)) * (dR - dL)

theorem inStickyFellerDomainIoi_def (σ ζ ρ : ℝ) (f : ℝ → ℝ) :
    InStickyFellerDomainIoi σ ζ ρ f =
      (ContinuousOn f (Ioi 0) ∧ ContDiffOn ℝ 2 f (Ioi 0 \ {ζ}) ∧
        ∃ dL dR d2L d2R : ℝ,
          Tendsto (deriv f) (𝓝[<] ζ) (𝓝 dL) ∧
          Tendsto (deriv f) (𝓝[>] ζ) (𝓝 dR) ∧
          Tendsto (deriv (deriv f)) (𝓝[<] ζ) (𝓝 d2L) ∧
          Tendsto (deriv (deriv f)) (𝓝[>] ζ) (𝓝 d2R) ∧
          (σ ^ 2 * ζ ^ 2 / 2) * d2L = (σ ^ 2 * ζ ^ 2 / 2) * d2R ∧
          (σ ^ 2 * ζ ^ 2 / 2) * d2R = (1 / (2 * ρ)) * (dR - dL)) := by rfl

theorem inStickyFellerDomainIoi_iff (σ ζ ρ : ℝ) (f : ℝ → ℝ) :
    InStickyFellerDomainIoi σ ζ ρ f ↔
      ContinuousOn f (Ioi 0) ∧ ContDiffOn ℝ 2 f (Ioi 0 \ {ζ}) ∧
        ∃ dL dR d2L d2R : ℝ,
          Tendsto (deriv f) (𝓝[<] ζ) (𝓝 dL) ∧
          Tendsto (deriv f) (𝓝[>] ζ) (𝓝 dR) ∧
          Tendsto (deriv (deriv f)) (𝓝[<] ζ) (𝓝 d2L) ∧
          Tendsto (deriv (deriv f)) (𝓝[>] ζ) (𝓝 d2R) ∧
          (σ ^ 2 * ζ ^ 2 / 2) * d2L = (σ ^ 2 * ζ ^ 2 / 2) * d2R ∧
          (σ ^ 2 * ζ ^ 2 / 2) * d2R = (1 / (2 * ρ)) * (dR - dL) := by rfl

/-- **Threshold slope-jump equivalence**: for `0 < σ`, `0 < ζ`, `0 < ρ`, under the sticky boundary
relation `(σ ^ 2 * ζ ^ 2 / 2) * d2R = (1 / (2 * ρ)) * (dR - dL)`, `d2R ≠ 0` holds if and only if
the first derivative jumps (`dR ≠ dL`). -/
theorem stickyBoundary_d2R_ne_zero_iff {σ ζ ρ dL dR d2R : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hbc : (σ ^ 2 * ζ ^ 2 / 2) * d2R = (1 / (2 * ρ)) * (dR - dL)) :
    d2R ≠ 0 ↔ dR ≠ dL := by
  have hc : 0 < σ ^ 2 * ζ ^ 2 / 2 := by positivity
  have h2ρ : 0 < 1 / (2 * ρ) := by positivity
  refine ⟨fun hd2 hEq ↦ hd2 ?_, fun hne hd2 ↦ hne ?_⟩
  · rw [hEq, sub_self, mul_zero] at hbc
    exact (mul_eq_zero.mp hbc).resolve_left hc.ne'
  · rw [hd2, mul_zero] at hbc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hbc.symm).resolve_left h2ρ.ne')

/-- Limit-level discontinuity equivalence for any `f ∈ InStickyFellerDomainIoi σ ζ ρ`. -/
theorem InStickyFellerDomainIoi.d2R_ne_zero_iff_dR_ne_dL {σ ζ ρ : ℝ} {f : ℝ → ℝ}
    (hf : InStickyFellerDomainIoi σ ζ ρ f)
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ)
    {dL dR d2R : ℝ}
    (hdL : Tendsto (deriv f) (𝓝[<] ζ) (𝓝 dL))
    (hdR : Tendsto (deriv f) (𝓝[>] ζ) (𝓝 dR))
    (hd2R : Tendsto (deriv (deriv f)) (𝓝[>] ζ) (𝓝 d2R)) :
    d2R ≠ 0 ↔ dR ≠ dL := by
  rcases hf with ⟨_, _, dL', dR', _, d2R', hdL', hdR', _, hd2R', _, hbc⟩
  obtain rfl : dL' = dL := tendsto_nhds_unique hdL' hdL
  obtain rfl : dR' = dR := tendsto_nhds_unique hdR' hdR
  obtain rfl : d2R' = d2R := tendsto_nhds_unique hd2R' hd2R
  exact stickyBoundary_d2R_ne_zero_iff hσ hζ hρ hbc

end StickyDomain

/-! ### Section 2: Exact $C^2$ kink-subtraction equivalence -/

section KinkSubtraction

private lemma contDiffOn_two_open_unpack {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g U) :
    (∀ x ∈ U, DifferentiableAt ℝ g x) ∧
      (∀ x ∈ U, DifferentiableAt ℝ (deriv g) x) ∧
      ContinuousOn (deriv g) U ∧
      ContinuousOn (deriv (deriv g)) U := by
  have h1 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp hg
  have h0 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).mp h1.2.2
  refine ⟨fun x hx ↦ (h1.1 x hx).differentiableAt (hU.mem_nhds hx),
    fun x hx ↦ (h0.1 x hx).differentiableAt (hU.mem_nhds hx),
    h1.2.2.continuousOn, contDiffOn_zero.mp h0.2.2⟩

private lemma contDiffOn_two_open_pack {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg1 : DifferentiableOn ℝ g U) (hg2 : DifferentiableOn ℝ (deriv g) U)
    (hg3 : ContinuousOn (deriv (deriv g)) U) :
    ContDiffOn ℝ 2 g U :=
  (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mpr
    ⟨hg1, by simp, (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).mpr
      ⟨hg2, by simp, contDiffOn_zero.mpr hg3⟩⟩

private lemma continuousAt_of_tendsto_nhdsLT_nhdsGT {g : ℝ → ℝ} {ζ : ℝ}
    (hL : Tendsto g (𝓝[<] ζ) (𝓝 (g ζ))) (hR : Tendsto g (𝓝[>] ζ) (𝓝 (g ζ))) :
    ContinuousAt g ζ :=
  continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp hL, continuousWithinAt_Ioi_iff_Ici.mp hR⟩

private lemma hasDerivAt_of_left_right_tendsto {g : ℝ → ℝ} {ζ L : ℝ} (hζ : 0 < ζ)
    (hcont : ContinuousAt g ζ)
    (hdiffL : DifferentiableOn ℝ g (Ioo 0 ζ))
    (hdiffR : DifferentiableOn ℝ g (Ioi ζ))
    (hlimL : Tendsto (deriv g) (𝓝[<] ζ) (𝓝 L))
    (hlimR : Tendsto (deriv g) (𝓝[>] ζ) (𝓝 L)) :
    HasDerivAt g L ζ := by
  have hA : HasDerivWithinAt g L (Ici ζ) ζ :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hdiffR hcont.continuousWithinAt self_mem_nhdsWithin hlimR
  have hB : HasDerivWithinAt g L (Iic ζ) ζ :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hdiffL hcont.continuousWithinAt (Ioo_mem_nhdsLT hζ) hlimL
  have hU := hB.union hA
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU

private lemma hasDerivAt_kink_sub_Ioo {f : ℝ → ℝ} {ζ c : ℝ}
    (hf : ∀ x ∈ Ioo 0 ζ, DifferentiableAt ℝ f x)
    {x : ℝ} (hx : x ∈ Ioo 0 ζ) :
    HasDerivAt (fun y ↦ f y - c * max (y - ζ) 0) (deriv f x) x := by
  refine (hf x hx).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [max_eq_right (by linarith [hy.2]), mul_zero, sub_zero]

private lemma hasDerivAt_kink_sub_Ioi {f : ℝ → ℝ} {ζ c : ℝ}
    (hf : ∀ x ∈ Ioi ζ, DifferentiableAt ℝ f x)
    {x : ℝ} (hx : x ∈ Ioi ζ) :
    HasDerivAt (fun y ↦ f y - c * max (y - ζ) 0) (deriv f x - c) x := by
  have hd : HasDerivAt (fun y ↦ f y - c * (y - ζ)) (deriv f x - c) x := by
    have hlin : HasDerivAt (fun y ↦ c * (y - ζ)) c x := by
      simpa using ((hasDerivAt_id' x).sub_const ζ).const_mul c
    exact (hf x hx).hasDerivAt.sub hlin
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y (hy : ζ < y)
  rw [max_eq_left (by linarith)]

private lemma inStickyFellerDomainIoi_of_exists_contDiffOn {σ ζ ρ : ℝ}
    (hζ : 0 < ζ) (hρ : 0 < ρ) {f φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hfg : ∀ x > 0, f x = φ x + ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ * max (x - ζ) 0) :
    InStickyFellerDomainIoi σ ζ ρ f := by
  let c : ℝ := ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ
  obtain ⟨hφ_d1, hφ_d2, hφ'_cont, hφ''_cont⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (hφ.continuousOn.add
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
        |>.continuousOn)).congr fun x hx ↦ hfg x hx
  have h_on_L : ∀ x ∈ Ioo 0 ζ, HasDerivAt f (deriv φ x) x := fun x hx ↦
    (hφ_d1 x hx.1).hasDerivAt.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hfg y hy.1, max_eq_right (by linarith [hy.2]), mul_zero, add_zero]
  have h_on_R : ∀ x ∈ Ioi ζ, HasDerivAt f (deriv φ x + c) x := fun x (hx : ζ < x) ↦ by
    have hlin : HasDerivAt (fun y ↦ c * (y - ζ)) c x := by
      simpa using ((hasDerivAt_id' x).sub_const ζ).const_mul c
    have hd : HasDerivAt (fun y ↦ φ y + c * (y - ζ)) (deriv φ x + c) x :=
      (hφ_d1 x (hζ.trans hx)).hasDerivAt.add hlin
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y (hy : ζ < y)
    rw [hfg y (hζ.trans hy), max_eq_left (by linarith)]
  have h_d2_L : ∀ x ∈ Ioo 0 ζ, HasDerivAt (deriv f) (deriv (deriv φ) x) x := fun x hx ↦
    (hφ_d2 x hx.1).hasDerivAt.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (h_on_L y hy).deriv
  have h_d2_R : ∀ x ∈ Ioi ζ, HasDerivAt (deriv f) (deriv (deriv φ) x) x := fun x (hx : ζ < x) ↦
    ((hφ_d2 x (hζ.trans hx)).hasDerivAt.add_const c).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hx] with y hy using (h_on_R y hy).deriv
  let U : Set ℝ := Ioi 0 \ {ζ}
  have hU_open : IsOpen U := isOpen_Ioi.sdiff isClosed_singleton
  have hU_cases : ∀ x ∈ U, x ∈ Ioo 0 ζ ∨ x ∈ Ioi ζ := fun x ⟨hx0, hne⟩ ↦
    (lt_or_gt_of_ne (mem_singleton_iff.not.mp hne)).imp (fun hlt ↦ ⟨hx0, hlt⟩) id
  have hf_d1_U : DifferentiableOn ℝ f U := fun x hx ↦
    (hU_cases x hx).elim (fun h ↦ (h_on_L x h).differentiableAt.differentiableWithinAt)
      (fun h ↦ (h_on_R x h).differentiableAt.differentiableWithinAt)
  have hf_d2_U : DifferentiableOn ℝ (deriv f) U := fun x hx ↦
    (hU_cases x hx).elim (fun h ↦ (h_d2_L x h).differentiableAt.differentiableWithinAt)
      (fun h ↦ (h_d2_R x h).differentiableAt.differentiableWithinAt)
  have hf_c2_U : ContinuousOn (deriv (deriv f)) U := fun x hx ↦ by
    rcases hU_cases x hx with h | (h : ζ < x)
    · have hev : deriv (deriv f) =ᶠ[𝓝 x] deriv (deriv φ) := by
        filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy using (h_d2_L y hy).deriv
      exact ((hφ''_cont.continuousAt (Ioi_mem_nhds h.1)).congr hev.symm).continuousWithinAt
    · have hev : deriv (deriv f) =ᶠ[𝓝 x] deriv (deriv φ) := by
        filter_upwards [Ioi_mem_nhds h] with y hy using (h_d2_R y hy).deriv
      exact ((hφ''_cont.continuousAt (Ioi_mem_nhds (hζ.trans h))).congr
        hev.symm).continuousWithinAt
  have hdφ_at : ContinuousAt (deriv φ) ζ := hφ'_cont.continuousAt (Ioi_mem_nhds hζ)
  have hd2φ_at : ContinuousAt (deriv (deriv φ)) ζ := hφ''_cont.continuousAt (Ioi_mem_nhds hζ)
  refine ⟨hf_cont, contDiffOn_two_open_pack hU_open hf_d1_U hf_d2_U hf_c2_U,
    deriv φ ζ, deriv φ ζ + c, deriv (deriv φ) ζ, deriv (deriv φ) ζ, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · refine (hdφ_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hζ] with y hy using (h_on_L y hy).deriv.symm
  · refine ((hdφ_at.tendsto.mono_left nhdsWithin_le_nhds).add_const c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (h_on_R y hy).deriv.symm
  · refine (hd2φ_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hζ] with y hy using (h_d2_L y hy).deriv.symm
  · refine (hd2φ_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (h_d2_R y hy).deriv.symm
  · dsimp only [c]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp
    ring

/-- **Exact kink-subtraction characterization of $C^L((0, \infty))$**: for `0 < σ`, `0 < ζ`,
`0 < ρ`, `InStickyFellerDomainIoi σ ζ ρ f` holds if and only if there exists `φ : ℝ → ℝ` of class
$C^2$ on `(0, ∞)` such that `f x = φ x + ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ * max (x - ζ) 0`
for all `x > 0`. -/
theorem inStickyFellerDomainIoi_iff_exists_contDiffOn {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) (f : ℝ → ℝ) :
    InStickyFellerDomainIoi σ ζ ρ f ↔
      ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ioi 0) ∧
        ∀ x > 0, f x = φ x + ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ * max (x - ζ) 0 := by
  refine ⟨fun hf ↦ ?_, fun ⟨φ, hφ, hfg⟩ ↦
    inStickyFellerDomainIoi_of_exists_contDiffOn hζ hρ hφ hfg⟩
  rcases hf with ⟨hf_cont, hf_c2, dL, dR, d2L, d2R, hdL, hdR, hd2L, hd2R, heq1, heq2⟩
  have hfac : 0 < σ ^ 2 * ζ ^ 2 / 2 := by positivity
  have hd2_eq : d2L = d2R := mul_left_cancel₀ hfac.ne' heq1
  have hjump : dR - dL = ρ * σ ^ 2 * ζ ^ 2 * d2R := by
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have h1 : (1 / (2 * ρ)) * (dR - dL) = (σ ^ 2 * ζ ^ 2 / 2) * d2R := heq2.symm
    field_simp at h1
    linarith
  let U : Set ℝ := Ioi 0 \ {ζ}
  have hU_open : IsOpen U := isOpen_Ioi.sdiff isClosed_singleton
  obtain ⟨hf_d1, hf_d2, _, hf_c2_cont⟩ := contDiffOn_two_open_unpack hU_open hf_c2
  have hf_d1_L : ∀ x ∈ Ioo 0 ζ, DifferentiableAt ℝ f x := fun x hx ↦
    hf_d1 x ⟨hx.1, mem_singleton_iff.not.mpr hx.2.ne⟩
  have hf_d1_R : ∀ x ∈ Ioi ζ, DifferentiableAt ℝ f x := fun x (hx : ζ < x) ↦
    hf_d1 x ⟨hζ.trans hx, mem_singleton_iff.not.mpr hx.ne'⟩
  let c : ℝ := dR - dL
  let φ : ℝ → ℝ := fun x ↦ f x - c * max (x - ζ) 0
  have hφ_L : ∀ x ∈ Ioo 0 ζ, HasDerivAt φ (deriv f x) x := fun _ hx ↦
    hasDerivAt_kink_sub_Ioo hf_d1_L hx
  have hφ_R : ∀ x ∈ Ioi ζ, HasDerivAt φ (deriv f x - c) x := fun _ hx ↦
    hasDerivAt_kink_sub_Ioi hf_d1_R hx
  have hφ_cont_ζ : ContinuousAt φ ζ :=
    (hf_cont.continuousAt (Ioi_mem_nhds hζ)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
        |>.continuousAt)
  have hφ_limL : Tendsto (deriv φ) (𝓝[<] ζ) (𝓝 dL) :=
    hdL.congr' (by filter_upwards [Ioo_mem_nhdsLT hζ] with y hy using (hφ_L y hy).deriv.symm)
  have hφ_limR : Tendsto (deriv φ) (𝓝[>] ζ) (𝓝 dL) := by
    have hsub : Tendsto (fun y ↦ deriv f y - c) (𝓝[>] ζ) (𝓝 (dR - c)) := hdR.sub_const c
    rw [show dR - c = dL by dsimp only [c]; ring] at hsub
    exact hsub.congr'
      (by filter_upwards [self_mem_nhdsWithin] with y hy using (hφ_R y hy).deriv.symm)
  have hφ_at_ζ : HasDerivAt φ dL ζ :=
    hasDerivAt_of_left_right_tendsto hζ hφ_cont_ζ
      (fun x hx ↦ (hφ_L x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hφ_R x hx).differentiableAt.differentiableWithinAt)
      hφ_limL hφ_limR
  have hφ_diff1 : DifferentiableOn ℝ φ (Ioi 0) := fun x hx ↦ by
    rcases lt_trichotomy x ζ with hlt | rfl | hgt
    · exact (hφ_L x ⟨hx, hlt⟩).differentiableAt.differentiableWithinAt
    · exact hφ_at_ζ.differentiableAt.differentiableWithinAt
    · exact (hφ_R x hgt).differentiableAt.differentiableWithinAt
  have hdφ_ζ : deriv φ ζ = dL := hφ_at_ζ.deriv
  have hdφ_cont_ζ : ContinuousAt (deriv φ) ζ :=
    continuousAt_of_tendsto_nhdsLT_nhdsGT (hdφ_ζ.symm ▸ hφ_limL) (hdφ_ζ.symm ▸ hφ_limR)
  have hd2φ_L : ∀ x ∈ Ioo 0 ζ, HasDerivAt (deriv φ) (deriv (deriv f) x) x := fun x hx ↦
    (hf_d2 x ⟨hx.1, mem_singleton_iff.not.mpr hx.2.ne⟩).hasDerivAt.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hφ_L y hy).deriv
  have hd2φ_R : ∀ x ∈ Ioi ζ, HasDerivAt (deriv φ) (deriv (deriv f) x) x := fun x (hx : ζ < x) ↦
    ((hf_d2 x ⟨hζ.trans hx, mem_singleton_iff.not.mpr hx.ne'⟩).hasDerivAt.sub_const c)
      |>.congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hx] with y hy using (hφ_R y hy).deriv
  have hd2φ_limL : Tendsto (deriv (deriv φ)) (𝓝[<] ζ) (𝓝 d2R) :=
    (hd2_eq ▸ hd2L).congr'
      (by filter_upwards [Ioo_mem_nhdsLT hζ] with y hy using (hd2φ_L y hy).deriv.symm)
  have hd2φ_limR : Tendsto (deriv (deriv φ)) (𝓝[>] ζ) (𝓝 d2R) :=
    hd2R.congr'
      (by filter_upwards [self_mem_nhdsWithin] with y hy using (hd2φ_R y hy).deriv.symm)
  have hd2φ_at_ζ : HasDerivAt (deriv φ) d2R ζ :=
    hasDerivAt_of_left_right_tendsto hζ hdφ_cont_ζ
      (fun x hx ↦ (hd2φ_L x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd2φ_R x hx).differentiableAt.differentiableWithinAt)
      hd2φ_limL hd2φ_limR
  have hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Ioi 0) := fun x hx ↦ by
    rcases lt_trichotomy x ζ with hlt | rfl | hgt
    · exact (hd2φ_L x ⟨hx, hlt⟩).differentiableAt.differentiableWithinAt
    · exact hd2φ_at_ζ.differentiableAt.differentiableWithinAt
    · exact (hd2φ_R x hgt).differentiableAt.differentiableWithinAt
  have hd2φ_ζ : deriv (deriv φ) ζ = d2R := hd2φ_at_ζ.deriv
  have hd2φ_cont : ContinuousOn (deriv (deriv φ)) (Ioi 0) := fun x hx ↦ by
    rcases lt_trichotomy x ζ with hlt | rfl | hgt
    · have hev : deriv (deriv φ) =ᶠ[𝓝 x] deriv (deriv f) := by
        filter_upwards [Ioo_mem_nhds hx hlt] with y hy using (hd2φ_L y hy).deriv
      have hc_at : ContinuousAt (deriv (deriv f)) x :=
        hf_c2_cont.continuousAt (hU_open.mem_nhds ⟨hx, mem_singleton_iff.not.mpr hlt.ne⟩)
      exact (hc_at.congr hev.symm).continuousWithinAt
    · exact (continuousAt_of_tendsto_nhdsLT_nhdsGT
        (hd2φ_ζ.symm ▸ hd2φ_limL) (hd2φ_ζ.symm ▸ hd2φ_limR)).continuousWithinAt
    · have hev : deriv (deriv φ) =ᶠ[𝓝 x] deriv (deriv f) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy using (hd2φ_R y hy).deriv
      have hc_at : ContinuousAt (deriv (deriv f)) x :=
        hf_c2_cont.continuousAt (hU_open.mem_nhds ⟨hx, mem_singleton_iff.not.mpr hgt.ne'⟩)
      exact (hc_at.congr hev.symm).continuousWithinAt
  refine ⟨φ, contDiffOn_two_open_pack isOpen_Ioi hφ_diff1 hφ_diff2 hd2φ_cont, fun x _ ↦ ?_⟩
  dsimp only [φ, c]
  rw [hd2φ_ζ, ← hjump]
  ring

/-- A smooth $C^2$ function `φ` on `(0, ∞)` belongs to `InStickyFellerDomainIoi σ ζ ρ`
(`σ, ζ, ρ > 0`) if and only if `deriv (deriv φ) ζ = 0`. -/
theorem inStickyFellerDomainIoi_iff_of_contDiffOn {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) :
    InStickyFellerDomainIoi σ ζ ρ φ ↔ deriv (deriv φ) ζ = 0 := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨_, _, hc1, hc2⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
    have hd1 : ContinuousAt (deriv φ) ζ := hc1.continuousAt (Ioi_mem_nhds hζ)
    have hd2 : ContinuousAt (deriv (deriv φ)) ζ := hc2.continuousAt (Ioi_mem_nhds hζ)
    have hiff := h.d2R_ne_zero_iff_dR_ne_dL hσ hζ hρ
      (hd1.tendsto.mono_left nhdsWithin_le_nhds)
      (hd1.tendsto.mono_left nhdsWithin_le_nhds)
      (hd2.tendsto.mono_left nhdsWithin_le_nhds)
    by_contra hne
    exact (hiff.mp hne) rfl
  · rw [inStickyFellerDomainIoi_iff_exists_contDiffOn hσ hζ hρ]
    refine ⟨φ, hφ, fun x _ ↦ ?_⟩
    simp [h0]

/-- Every affine function `x ↦ a * x + b` belongs to `InStickyFellerDomainIoi σ ζ ρ`
(`σ, ζ, ρ > 0`). -/
theorem inStickyFellerDomainIoi_affine {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) (a b : ℝ) :
    InStickyFellerDomainIoi σ ζ ρ (fun x ↦ a * x + b) := by
  have hc2 : ContDiffOn ℝ 2 (fun x ↦ a * x + b) (Ioi 0) :=
    (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  rw [inStickyFellerDomainIoi_iff_of_contDiffOn hσ hζ hρ hc2]
  have hd1 : deriv (fun x : ℝ ↦ a * x + b) = fun _ ↦ a := by
    ext x
    have hda : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
      simpa using ((hasDerivAt_id' x).const_mul a).add_const b
    exact hda.deriv
  rw [hd1, deriv_const]

theorem inStickyFellerDomainIoi_const {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) (b : ℝ) :
    InStickyFellerDomainIoi σ ζ ρ (fun _ ↦ b) := by
  simpa using inStickyFellerDomainIoi_affine hσ hζ hρ 0 b

/-- `InStickyFellerDomainIoi σ ζ ρ` is closed under pointwise addition. -/
theorem InStickyFellerDomainIoi.add {σ ζ ρ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ)
    {f g : ℝ → ℝ} (hf : InStickyFellerDomainIoi σ ζ ρ f) (hg : InStickyFellerDomainIoi σ ζ ρ g) :
    InStickyFellerDomainIoi σ ζ ρ (fun x ↦ f x + g x) := by
  rw [inStickyFellerDomainIoi_iff_exists_contDiffOn hσ hζ hρ] at hf hg ⊢
  rcases hf with ⟨φ, hφ, hf_eq⟩
  rcases hg with ⟨ψ, hψ, hg_eq⟩
  obtain ⟨hφ1, hφ2, _, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
  obtain ⟨hψ1, hψ2, _, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hψ
  have hd1_ev : deriv (fun x ↦ φ x + ψ x) =ᶠ[𝓝 ζ] fun x ↦ deriv φ x + deriv ψ x := by
    filter_upwards [Ioi_mem_nhds hζ] with x hx
    exact ((hφ1 x hx).hasDerivAt.add (hψ1 x hx).hasDerivAt).deriv
  have hd2_ζ : deriv (deriv (fun x ↦ φ x + ψ x)) ζ =
      deriv (deriv φ) ζ + deriv (deriv ψ) ζ := by
    rw [hd1_ev.deriv_eq]
    exact ((hφ2 ζ hζ).hasDerivAt.add (hψ2 ζ hζ).hasDerivAt).deriv
  refine ⟨fun x ↦ φ x + ψ x, hφ.add hψ, fun x hx ↦ ?_⟩
  rw [hf_eq x hx, hg_eq x hx, hd2_ζ]
  ring

/-- `InStickyFellerDomainIoi σ ζ ρ` is closed under scalar multiplication. -/
theorem InStickyFellerDomainIoi.smul {σ ζ ρ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (a : ℝ) {f : ℝ → ℝ} (hf : InStickyFellerDomainIoi σ ζ ρ f) :
    InStickyFellerDomainIoi σ ζ ρ (fun x ↦ a * f x) := by
  rw [inStickyFellerDomainIoi_iff_exists_contDiffOn hσ hζ hρ] at hf ⊢
  rcases hf with ⟨φ, hφ, hf_eq⟩
  obtain ⟨hφ1, hφ2, _, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
  have hd1_ev : deriv (fun x ↦ a * φ x) =ᶠ[𝓝 ζ] fun x ↦ a * deriv φ x := by
    filter_upwards [Ioi_mem_nhds hζ] with x hx
    exact ((hφ1 x hx).hasDerivAt.const_mul a).deriv
  have hd2_ζ : deriv (deriv (fun x ↦ a * φ x)) ζ = a * deriv (deriv φ) ζ := by
    rw [hd1_ev.deriv_eq]
    exact ((hφ2 ζ hζ).hasDerivAt.const_mul a).deriv
  refine ⟨fun x ↦ a * φ x, contDiffOn_const.mul hφ, fun x hx ↦ ?_⟩
  rw [hf_eq x hx, hd2_ζ]
  ring

end KinkSubtraction

/-! ### Section 3: Right derivatives and classical sticky pricing PDE solutions -/

section PricingPDE

/-- For `f` agreeing on `(0, ∞)` with `φ + c * max (· - ζ) 0` (`φ` of class $C^2$ on `(0, ∞)`,
`0 < ζ`), `rightDeriv f x = deriv φ x` for `0 < x < ζ` and `rightDeriv f x = deriv φ x + c` for
`ζ ≤ x`. -/
theorem rightDeriv_eq_of_kink {φ f : ℝ → ℝ} {ζ c : ℝ} (hζ : 0 < ζ)
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hfg : ∀ x > 0, f x = φ x + c * max (x - ζ) 0) :
    (∀ x ∈ Ioo 0 ζ, rightDeriv f x = deriv φ x) ∧
      ∀ x ≥ ζ, rightDeriv f x = deriv φ x + c := by
  obtain ⟨hφ1, _, _, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ((hφ1 x hx.1).hasDerivAt.congr_of_eventuallyEq ?_).rightDeriv_eq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [hfg y hy.1, max_eq_right (by linarith [hy.2]), mul_zero, add_zero]
  · have hx0 : 0 < x := hζ.trans_le hx
    have hlin : HasDerivAt (fun y ↦ c * (y - ζ)) c x := by
      simpa using ((hasDerivAt_id' x).sub_const ζ).const_mul c
    have hd : HasDerivWithinAt (fun y ↦ φ y + c * (y - ζ)) (deriv φ x + c) (Ici x) x :=
      ((hφ1 x hx0).hasDerivAt.add hlin).hasDerivWithinAt
    refine (hd.congr (fun y (hy : x ≤ y) ↦ ?_) ?_).rightDeriv_eq_of_Ici
    · rw [hfg y (hx0.trans_le hy), max_eq_left (by linarith)]
    · rw [hfg x hx0, max_eq_left (by linarith)]

/-- Under the hypotheses of `rightDeriv_eq_of_kink`, the iterated right derivative
`rightDeriv (rightDeriv f) x` equals `deriv (deriv φ) x` at every `x > 0`, including `x = ζ`. -/
theorem rightDeriv_rightDeriv_eq_of_kink {φ f : ℝ → ℝ} {ζ c : ℝ} (hζ : 0 < ζ)
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hfg : ∀ x > 0, f x = φ x + c * max (x - ζ) 0) {x : ℝ} (hx : 0 < x) :
    rightDeriv (rightDeriv f) x = deriv (deriv φ) x := by
  obtain ⟨_, hφ2, _, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
  obtain ⟨hdL, hdR⟩ := rightDeriv_eq_of_kink hζ hφ hfg
  by_cases hlt : x < ζ
  · refine ((hφ2 x hx).hasDerivAt.congr_of_eventuallyEq ?_).rightDeriv_eq
    filter_upwards [Ioo_mem_nhds hx hlt] with y hy using hdL y hy
  · have hge : ζ ≤ x := le_of_not_gt hlt
    have hd : HasDerivWithinAt (fun y ↦ deriv φ y + c) (deriv (deriv φ) x) (Ici x) x :=
      ((hφ2 x hx).hasDerivAt.add_const c).hasDerivWithinAt
    exact (hd.congr (fun y (hy : x ≤ y) ↦ hdR y (hge.trans hy))
      (hdR x hge)).rightDeriv_eq_of_Ici

/-- Classical solution predicate `IsStickyPricingClassicalSol σ ζ ρ T h v` for the backward sticky
Black–Scholes pricing PDE on `[0, T) × (0, ∞)` with terminal payoff `h` at `T`. -/
def IsStickyPricingClassicalSol (σ ζ ρ : ℝ) (T : ℝ≥0) (h : ℝ → ℝ)
    (v : ℝ≥0 → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Iic T ×ˢ Ioi 0) ∧
    (∀ x > 0, ContDiffOn ℝ 1 (fun s : ℝ ↦ v s.toNNReal x) (Ico (0 : ℝ) (T : ℝ))) ∧
    (∀ t < T, InStickyFellerDomainIoi σ ζ ρ (v t)) ∧
    (∀ t < T, ∀ x > 0,
      rightDeriv (fun s ↦ v s.toNNReal x) (t : ℝ) =
        -(σ ^ 2 * x ^ 2 / 2) * rightDeriv (rightDeriv (v t)) x) ∧
    ∀ x > 0, v T x = h x

theorem isStickyPricingClassicalSol_def (σ ζ ρ : ℝ) (T : ℝ≥0) (h : ℝ → ℝ)
    (v : ℝ≥0 → ℝ → ℝ) :
    IsStickyPricingClassicalSol σ ζ ρ T h v =
      (ContinuousOn (Function.uncurry v) (Iic T ×ˢ Ioi 0) ∧
        (∀ x > 0, ContDiffOn ℝ 1 (fun s : ℝ ↦ v s.toNNReal x) (Ico (0 : ℝ) (T : ℝ))) ∧
        (∀ t < T, InStickyFellerDomainIoi σ ζ ρ (v t)) ∧
        (∀ t < T, ∀ x > 0,
          rightDeriv (fun s ↦ v s.toNNReal x) (t : ℝ) =
            -(σ ^ 2 * x ^ 2 / 2) * rightDeriv (rightDeriv (v t)) x) ∧
        ∀ x > 0, v T x = h x) := by rfl

theorem isStickyPricingClassicalSol_iff (σ ζ ρ : ℝ) (T : ℝ≥0) (h : ℝ → ℝ)
    (v : ℝ≥0 → ℝ → ℝ) :
    IsStickyPricingClassicalSol σ ζ ρ T h v ↔
      ContinuousOn (Function.uncurry v) (Iic T ×ˢ Ioi 0) ∧
        (∀ x > 0, ContDiffOn ℝ 1 (fun s : ℝ ↦ v s.toNNReal x) (Ico (0 : ℝ) (T : ℝ))) ∧
        (∀ t < T, InStickyFellerDomainIoi σ ζ ρ (v t)) ∧
        (∀ t < T, ∀ x > 0,
          rightDeriv (fun s ↦ v s.toNNReal x) (t : ℝ) =
            -(σ ^ 2 * x ^ 2 / 2) * rightDeriv (rightDeriv (v t)) x) ∧
        ∀ x > 0, v T x = h x := by rfl

/-- Every spatial slice `v t` (`t < T`) of a classical solution belongs to
`InStickyFellerDomainIoi σ ζ ρ`. -/
theorem IsStickyPricingClassicalSol.inStickyFellerDomainIoi {σ ζ ρ : ℝ} {T : ℝ≥0}
    {h : ℝ → ℝ} {v : ℝ≥0 → ℝ → ℝ} (hv : IsStickyPricingClassicalSol σ ζ ρ T h v)
    {t : ℝ≥0} (ht : t < T) :
    InStickyFellerDomainIoi σ ζ ρ (v t) :=
  hv.2.2.1 t ht

/-- **Threshold local-time cancellation identity**: for any classical solution `v` (`0 < σ`,
`0 < ζ`, `0 < ρ`) and any `t < T`, the half-jump `(1 / 2) * (dR - dL)` of `deriv (v t)` across `ζ`
equals `-ρ * rightDeriv (fun s ↦ v s.toNNReal ζ) (t : ℝ)`. -/
theorem IsStickyPricingClassicalSol.kink_jump_eq_neg_rho_time_rightDeriv
    {σ ζ ρ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ)
    {T : ℝ≥0} {h : ℝ → ℝ} {v : ℝ≥0 → ℝ → ℝ}
    (hv : IsStickyPricingClassicalSol σ ζ ρ T h v)
    {t : ℝ≥0} (ht : t < T) {dL dR : ℝ}
    (hdL : Tendsto (deriv (v t)) (𝓝[<] ζ) (𝓝 dL))
    (hdR : Tendsto (deriv (v t)) (𝓝[>] ζ) (𝓝 dR)) :
    (1 / 2 : ℝ) * (dR - dL) = -ρ * rightDeriv (fun s ↦ v s.toNNReal ζ) (t : ℝ) := by
  have hdom := hv.inStickyFellerDomainIoi ht
  obtain ⟨φ, hφ, hfg⟩ := (inStickyFellerDomainIoi_iff_exists_contDiffOn hσ hζ hρ (v t)).mp hdom
  let c : ℝ := ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ
  obtain ⟨hφ1, _, hc1, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
  have hdL' : Tendsto (deriv (v t)) (𝓝[<] ζ) (𝓝 (deriv φ ζ)) := by
    refine ((hc1.continuousAt (Ioi_mem_nhds hζ)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hζ] with x hx
    have hev : v t =ᶠ[𝓝 x] φ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [hfg y hy.1, max_eq_right (by linarith [hy.2]), mul_zero, add_zero]
    exact hev.deriv_eq.symm
  have hdR' : Tendsto (deriv (v t)) (𝓝[>] ζ) (𝓝 (deriv φ ζ + c)) := by
    refine (((hc1.continuousAt (Ioi_mem_nhds hζ)).tendsto.mono_left nhdsWithin_le_nhds).add_const c)
      |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : ζ < x)
    have hlin : HasDerivAt (fun y ↦ c * (y - ζ)) c x := by
      simpa using ((hasDerivAt_id' x).sub_const ζ).const_mul c
    have hd : HasDerivAt (v t) (deriv φ x + c) x :=
      ((hφ1 x (hζ.trans hx)).hasDerivAt.add hlin).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hx] with y (hy : ζ < y)
        rw [hfg y (hζ.trans hy), max_eq_left (by linarith)]
        rfl
    exact hd.deriv.symm
  obtain rfl : dL = deriv φ ζ := tendsto_nhds_unique hdL hdL'
  obtain rfl : dR = deriv φ ζ + c := tendsto_nhds_unique hdR hdR'
  rw [hv.2.2.2.1 t ht ζ hζ, rightDeriv_rightDeriv_eq_of_kink hζ hφ hfg hζ]
  dsimp only [c]
  ring

end PricingPDE

/-! ### Section 4: Concrete positive and negative examples -/

section Witnesses

private lemma contDiffOn_scaled_log (σ : ℝ) :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ (2 / σ ^ 2) * Real.log x) (Ioi 0) :=
  contDiffOn_const.mul
    (Real.contDiffOn_log.mono fun _ (hx : 0 < _) ↦ mem_compl_singleton_iff.mpr hx.ne')

private lemma deriv_deriv_scaled_log {σ x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun y : ℝ ↦ (2 / σ ^ 2) * Real.log y)) x = -(2 / (σ ^ 2 * x ^ 2)) := by
  have hd1 : deriv (fun y : ℝ ↦ (2 / σ ^ 2) * Real.log y) =ᶠ[𝓝 x] fun y ↦ (2 / σ ^ 2) * y⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    exact ((Real.hasDerivAt_log hy.ne').const_mul (2 / σ ^ 2)).deriv
  rw [hd1.deriv_eq, ((hasDerivAt_inv hx.ne').const_mul (2 / σ ^ 2)).deriv]
  ring

private lemma not_differentiableAt_add_kink {c ζ : ℝ} (hc : c ≠ 0) {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ ζ) :
    ¬ DifferentiableAt ℝ (fun x ↦ φ x + c * max (x - ζ) 0) ζ := fun hd ↦ by
  have hkink : DifferentiableAt ℝ (fun x ↦ c * max (x - ζ) 0) ζ :=
    (hd.sub hφ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  have hL : HasDerivWithinAt (fun x ↦ c * max (x - ζ) 0) 0 (Iic ζ) ζ :=
    (hasDerivWithinAt_const ζ (Iic ζ) (0 : ℝ)).congr
      (fun x (hx : x ≤ ζ) ↦ by rw [max_eq_right (by linarith), mul_zero]) (by simp)
  have hlin : HasDerivAt (fun x ↦ c * (x - ζ)) c ζ := by
    simpa using ((hasDerivAt_id' ζ).sub_const ζ).const_mul c
  have hR : HasDerivWithinAt (fun x ↦ c * max (x - ζ) 0) c (Ici ζ) ζ :=
    hlin.hasDerivWithinAt.congr
      (fun x (hx : ζ ≤ x) ↦ by rw [max_eq_left (by linarith)]) (by simp)
  have h0 := hL.derivWithin (uniqueDiffWithinAt_Iic ζ)
  have h1 := hR.derivWithin (uniqueDiffWithinAt_Ici ζ)
  rw [hkink.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic ζ)] at h0
  rw [hkink.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici ζ)] at h1
  exact hc (h1.symm.trans h0)

/-- **Positive kinked example for `InStickyFellerDomainIoi`**: for every `σ, ζ, ρ > 0`,
`x ↦ (2 / σ ^ 2) * log x - 2 * ρ * max (x - ζ) 0` lies in `InStickyFellerDomainIoi σ ζ ρ` and has
a genuine non-zero slope jump `-2 * ρ ≠ 0` at `ζ`. -/
theorem exists_nontrivial_inStickyFellerDomainIoi_kink {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) :
    Nontrivial ℝ ∧ ∃ f : ℝ → ℝ,
      InStickyFellerDomainIoi σ ζ ρ f ∧ ¬ DifferentiableAt ℝ f ζ := by
  let φ : ℝ → ℝ := fun x ↦ (2 / σ ^ 2) * Real.log x
  let f : ℝ → ℝ := fun x ↦ φ x + (-(2 * ρ)) * max (x - ζ) 0
  have hφ : ContDiffOn ℝ 2 φ (Ioi 0) := contDiffOn_scaled_log σ
  have hc_eq : ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ = -(2 * ρ) := by
    rw [deriv_deriv_scaled_log hζ]
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hζ0 : ζ ≠ 0 := hζ.ne'
    field_simp
  have hf_mem : InStickyFellerDomainIoi σ ζ ρ f :=
    (inStickyFellerDomainIoi_iff_exists_contDiffOn hσ hζ hρ f).mpr
      ⟨φ, hφ, fun _ _ ↦ by dsimp only [f]; rw [hc_eq]⟩
  exact ⟨inferInstance, f, hf_mem,
    not_differentiableAt_add_kink (by linarith)
      ((Real.differentiableAt_log hζ.ne').const_mul (2 / σ ^ 2))⟩

/-- **Negative example (smooth quadratic)**: `x ↦ x ^ 2` is $C^\infty$ on `(0, ∞)`
yet fails `InStickyFellerDomainIoi σ ζ ρ` for all `σ, ζ, ρ > 0`. -/
theorem not_inStickyFellerDomainIoi_sq {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) :
    ¬ InStickyFellerDomainIoi σ ζ ρ (fun x ↦ x ^ 2) := by
  have hc2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2) (Ioi 0) := contDiffOn_id.pow 2
  rw [inStickyFellerDomainIoi_iff_of_contDiffOn hσ hζ hρ hc2]
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
    ext x
    simp [(hasDerivAt_pow 2 x).deriv]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) ζ = 2 := by
    rw [hd1]
    simp [((hasDerivAt_id' ζ).const_mul (2 : ℝ)).deriv]
  linarith

/-- **Negative example (call payoff)**: the hockey-stick call payoff
`x ↦ max (x - ζ) 0` does not belong to `InStickyFellerDomainIoi σ ζ ρ` for `σ, ζ, ρ > 0`. -/
theorem not_inStickyFellerDomainIoi_callPayoff {σ ζ ρ : ℝ}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) :
    ¬ InStickyFellerDomainIoi σ ζ ρ (fun x ↦ max (x - ζ) 0) := fun h ↦ by
  have hd_sub : ∀ y : ℝ, deriv (fun z : ℝ ↦ z - ζ) y = 1 := fun y ↦
    ((hasDerivAt_id' y).sub_const ζ).deriv
  have hdL : Tendsto (deriv (fun x ↦ max (x - ζ) 0)) (𝓝[<] ζ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hζ] with x hx
    have hev : (fun y ↦ max (y - ζ) 0) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using max_eq_right (by linarith [hy.2])
    rw [hev.deriv_eq, deriv_const]
  have hdR : Tendsto (deriv (fun x ↦ max (x - ζ) 0)) (𝓝[>] ζ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : ζ < x)
    have hev : (fun y ↦ max (y - ζ) 0) =ᶠ[𝓝 x] fun y ↦ y - ζ := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : ζ < y) using max_eq_left (by linarith)
    rw [hev.deriv_eq, hd_sub x]
  have hd2R : Tendsto (deriv (deriv (fun x ↦ max (x - ζ) 0))) (𝓝[>] ζ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : ζ < x)
    have hev : deriv (fun y ↦ max (y - ζ) 0) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : ζ < y)
      have hev2 : (fun z ↦ max (z - ζ) 0) =ᶠ[𝓝 y] fun z ↦ z - ζ := by
        filter_upwards [Ioi_mem_nhds hy] with z (hz : ζ < z) using max_eq_left (by linarith)
      rw [hev2.deriv_eq, hd_sub y]
    rw [hev.deriv_eq, deriv_const]
  exact ((h.d2R_ne_zero_iff_dR_ne_dL hσ hζ hρ hdL hdR hd2R).mpr one_ne_zero) rfl

/-- **Positive example for `IsStickyPricingClassicalSol`**: explicit closed-form
classical solution `v t x = (t : ℝ) - (T : ℝ) + (2 / σ ^ 2) * log x - 2 * ρ * max (x - ζ) 0` for
all `σ, ζ, ρ > 0` and `T > 0`. -/
theorem exists_nontrivial_isStickyPricingClassicalSol {σ ζ ρ : ℝ} {T : ℝ≥0}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) (hT : 0 < T) :
    Nontrivial ℝ≥0 ∧ ∃ (h : ℝ → ℝ) (v : ℝ≥0 → ℝ → ℝ),
      0 < T ∧ IsStickyPricingClassicalSol σ ζ ρ T h v ∧ ¬ DifferentiableAt ℝ (v 0) ζ := by
  let φ : ℝ → ℝ := fun x ↦ (2 / σ ^ 2) * Real.log x
  let h : ℝ → ℝ := fun x ↦ φ x + (-(2 * ρ)) * max (x - ζ) 0
  let v : ℝ≥0 → ℝ → ℝ := fun t x ↦ (t : ℝ) - (T : ℝ) + h x
  have hφ : ContDiffOn ℝ 2 φ (Ioi 0) := contDiffOn_scaled_log σ
  have hc_eq : ρ * σ ^ 2 * ζ ^ 2 * deriv (deriv φ) ζ = -(2 * ρ) := by
    rw [deriv_deriv_scaled_log hζ]
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hζ0 : ζ ≠ 0 := hζ.ne'
    field_simp
  have hh_dom : InStickyFellerDomainIoi σ ζ ρ h :=
    (inStickyFellerDomainIoi_iff_exists_contDiffOn hσ hζ hρ h).mpr
      ⟨φ, hφ, fun _ _ ↦ by dsimp only [h]; rw [hc_eq]⟩
  have hv_cont : ContinuousOn (Function.uncurry v) (Iic T ×ˢ Ioi 0) :=
    ((NNReal.continuous_coe.comp continuous_fst).sub continuous_const).continuousOn.add
      (hh_dom.1.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  have hv_c1 : ∀ x > 0, ContDiffOn ℝ 1 (fun s : ℝ ↦ v s.toNNReal x) (Ico (0 : ℝ) (T : ℝ)) :=
    fun x _ ↦ ((contDiffOn_id.sub (contDiffOn_const (c := (T : ℝ)))).add
      (contDiffOn_const (c := h x))).congr fun s hs ↦ by simp [v, Real.coe_toNNReal s hs.1]
  have hv_dom : ∀ t < T, InStickyFellerDomainIoi σ ζ ρ (v t) := fun t _ ↦
    (inStickyFellerDomainIoi_const hσ hζ hρ ((t : ℝ) - (T : ℝ))).add hσ hζ hρ hh_dom
  have hv_pde : ∀ t < T, ∀ x > 0,
      rightDeriv (fun s ↦ v s.toNNReal x) (t : ℝ) =
        -(σ ^ 2 * x ^ 2 / 2) * rightDeriv (rightDeriv (v t)) x := fun t _ x hx ↦ by
    have ht_der : rightDeriv (fun s ↦ v s.toNNReal x) (t : ℝ) = 1 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ s - (T : ℝ) + h x) 1 (Ici (t : ℝ)) (t : ℝ) := by
        simpa using (((hasDerivAt_id' (t : ℝ)).sub_const (T : ℝ)).add_const (h x)).hasDerivWithinAt
      refine (hd.congr (fun s (hs : (t : ℝ) ≤ s) ↦ ?_) ?_).rightDeriv_eq_of_Ici
      · simp [v, Real.coe_toNNReal s (t.coe_nonneg.trans hs)]
      · simp [v]
    have hx_der : rightDeriv (rightDeriv (v t)) x = -(2 / (σ ^ 2 * x ^ 2)) := by
      let ψ : ℝ → ℝ := fun y ↦ (t : ℝ) - (T : ℝ) + φ y
      have hψ : ContDiffOn ℝ 2 ψ (Ioi 0) := contDiffOn_const.add hφ
      have hv_eq : ∀ y > 0, v t y = ψ y + (-(2 * ρ)) * max (y - ζ) 0 := fun _ _ ↦ by
        dsimp only [v, h, ψ]; ring
      rw [rightDeriv_rightDeriv_eq_of_kink hζ hψ hv_eq hx]
      have hd1_ev : deriv ψ =ᶠ[𝓝 x] deriv φ := by
        obtain ⟨hφ1, _, _, _⟩ := contDiffOn_two_open_unpack isOpen_Ioi hφ
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ((hφ1 y hy).hasDerivAt.const_add ((t : ℝ) - (T : ℝ))).deriv
      rw [hd1_ev.deriv_eq, deriv_deriv_scaled_log hx]
    rw [ht_der, hx_der]
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  have hv0_nd : ¬ DifferentiableAt ℝ (v 0) ζ := by
    have heq : v 0 = fun x ↦ (-(T : ℝ) + φ x) + (-(2 * ρ)) * max (x - ζ) 0 := by
      ext x; dsimp only [v, h]; simp only [NNReal.coe_zero]; ring
    rw [heq]
    exact not_differentiableAt_add_kink (by linarith)
      (((Real.differentiableAt_log hζ.ne').const_mul (2 / σ ^ 2)).const_add _)
  exact ⟨inferInstance, h, v, hT, ⟨hv_cont, hv_c1, hv_dom, hv_pde, fun _ _ ↦ by simp [v]⟩, hv0_nd⟩

/-- **Negative example for `IsStickyPricingClassicalSol`**: stationary quadratic
profile `v t x = x ^ 2` fails `IsStickyPricingClassicalSol` whenever `σ, ζ, ρ, T > 0`. -/
theorem exists_nontrivial_not_isStickyPricingClassicalSol {σ ζ ρ : ℝ} {T : ℝ≥0}
    (hσ : 0 < σ) (hζ : 0 < ζ) (hρ : 0 < ρ) (hT : 0 < T) :
    Nontrivial ℝ≥0 ∧ ∃ (h : ℝ → ℝ) (v : ℝ≥0 → ℝ → ℝ),
      ¬ IsStickyPricingClassicalSol σ ζ ρ T h v :=
  ⟨inferInstance, fun x ↦ x ^ 2, fun _ x ↦ x ^ 2, fun hv ↦
    not_inStickyFellerDomainIoi_sq hσ hζ hρ (hv.inStickyFellerDomainIoi hT)⟩

end Witnesses

end PaperLib.ProbabilityTheory
