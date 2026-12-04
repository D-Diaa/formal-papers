module

public import PaperLib.Analysis.PorousMedium.CrandallLiggett
public import PaperLib.Analysis.PorousMedium.FiltrationElliptic1D
public import PaperLib.Analysis.PorousMedium.HelmholtzKernel
public import PaperLib.Analysis.PorousMedium.RegResolvent1D

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Bounded-Datum 1D Filtration Resolvent and Sequential PDE Limits

Distributional stationary filtration resolvent predicate `IsFiltrationResolventSol1D`, `L¹ ∩ L^∞`
uniqueness, Dini uniform convergence, Kolmogorov–Riesz sequential PDE stability, and the
bounded-datum resolvent `bddResolvent` constructed as the limit `δ → 0⁺` of `regSolV`.

## Main declarations

- `PorousMedium.IsFiltrationResolventSol1D`, `PorousMedium.isFiltrationResolventSol1D_iff`,
  `PorousMedium.isFiltrationResolventSol1D_sub_const_iff`,
  `PorousMedium.IsFiltrationResolventSol1D.ae_eq`,
  `PorousMedium.IsFiltrationResolventSol1D.comp_add_right`.
- `PorousMedium.tendstoUniformlyOn_of_monotone_tendsto`, `PorousMedium.exists_subseq_pde_of_seq`.
- `PorousMedium.bddResolvent`, `PorousMedium.bddResolvent_spec`, `PorousMedium.bddResolvent_mono`,
  `PorousMedium.bddResolvent_norm_sub_le`, `PorousMedium.bddResolvent_eq_of_sol`,
  `PorousMedium.bddResolvent_translate_le`, `PorousMedium.bddResolvent_tail_le`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Distributional Stationary Resolvent Predicate and Uniqueness -/

section ResolventPredicate

/-- Distributional stationary filtration resolvent relation `w - lam * (Ψ(w))'' = f` on `ℝ` for
`w ∈ L¹(ℝ) ∩ L^∞(ℝ)`. -/
def IsFiltrationResolventSol1D (Ψ : ℝ → ℝ) (lam : ℝ) (f w : ℝ → ℝ) : Prop :=
  Integrable w ∧ (∃ M : ℝ, ∀ᵐ x, |w x| ≤ M) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
      ∫ x, (w x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) = ∫ x, f x * φ x

@[simp, grind =]
theorem isFiltrationResolventSol1D_iff {Ψ : ℝ → ℝ} {lam : ℝ} {f w : ℝ → ℝ} :
    IsFiltrationResolventSol1D Ψ lam f w ↔
      Integrable w ∧ (∃ M : ℝ, ∀ᵐ x, |w x| ≤ M) ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
          ∫ x, (w x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) = ∫ x, f x * φ x :=
  Iff.rfl

theorem deriv_eq_zero_of_abs_ge {φ : ℝ → ℝ} {R : ℝ}
    (hφ : ∀ x, R ≤ |x| → φ x = 0) {x : ℝ} (hx : R + 1 ≤ |x|) : deriv φ x = 0 := by
  have hnhds : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : R < |x|)]
      with y hy
    exact hφ y hy.le
  simpa [deriv_const] using hnhds.deriv_eq

private lemma hasCompactSupport_of_abs_ge {φ : ℝ → ℝ} {R : ℝ}
    (hφ : ∀ x, R ≤ |x| → φ x = 0) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
    abs_le.1 (lt_of_not_ge fun hle ↦ hx (hφ x hle)).le

theorem integrable_mul_compact_of_integrable {u g : ℝ → ℝ} (hu : Integrable u)
    (hg : Continuous g) {R : ℝ} (hg_supp : ∀ x, R ≤ |x| → g x = 0) :
    Integrable (fun x ↦ u x * g x) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-R) R))
  simpa only [mul_comm] using hu.bdd_mul (c := max B 0) hg.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : |x| ≤ R
      · exact le_trans (by simpa [Real.norm_eq_abs] using hB x (abs_le.1 hx)) (le_max_left _ _)
      · rw [hg_supp x (not_le.1 hx).le, abs_zero]; exact le_max_right _ _)

theorem integrable_ae_bdd_mul_compact {q g : ℝ → ℝ} {M R : ℝ}
    (hq_meas : AEStronglyMeasurable q volume) (hq_bdd : ∀ᵐ x, |q x| ≤ M)
    (hg : Continuous g) (hg_supp : ∀ x, R ≤ |x| → g x = 0) :
    Integrable (fun x ↦ q x * g x) :=
  (hg.integrable_of_hasCompactSupport (hasCompactSupport_of_abs_ge hg_supp)).bdd_mul (c := M)
    hq_meas (hq_bdd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

private lemma integral_deriv_deriv_eq_zero_of_compact {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → φ x = 0) :
    ∫ x, deriv (deriv φ) x = 0 := by
  have hdd_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
  have hsupp_d : ∀ x, R + 1 ≤ |x| → deriv φ x = 0 := fun x hx ↦ deriv_eq_zero_of_abs_ge hsupp hx
  have hsupp_dd : ∀ x, R + 2 ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge hsupp_d (by linarith)
  have hint_eq : ∫ x, deriv (deriv φ) x = ∫ x in (-(R + 2))..(R + 2), deriv (deriv φ) x := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-(R + 2)) (R + 2)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [hsupp_dd x (by linarith [neg_le_abs x])]
      · rw [hsupp_dd x (by linarith [le_abs_self x])]
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((contDiff_deriv_of_contDiff_infty hφ).differentiable (by simp) x).hasDerivAt)
      (hdd_cont.intervalIntegrable _ _),
    hsupp_d (R + 2) (by rw [abs_of_pos (by positivity)]; linarith),
    hsupp_d (-(R + 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith), sub_zero]

/-- The zero `L¹` function solves `IsFiltrationResolventSol1D Ψ lam 0 0`. -/
theorem isFiltrationResolventSol1D_zero (Ψ : ℝ → ℝ) (lam : ℝ) :
    IsFiltrationResolventSol1D Ψ lam ((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ)
      ((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) := by
  refine ⟨memLp_one_iff_integrable.1 (Lp.memLp 0),
    ⟨0, (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun _ hx ↦ by
      rw [hx, Pi.zero_apply, abs_zero]⟩,
    fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
  have hL : ∫ x, (((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x * φ x -
      lam * Ψ (((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x) * deriv (deriv φ) x) =
      ∫ x, (-lam * Ψ 0) * deriv (deriv φ) x :=
    integral_congr_ae ((Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply]; ring)
  have hR0 : ∫ x, ((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x * φ x = 0 := by
    trans ∫ _ : ℝ, (0 : ℝ)
    · exact integral_congr_ae ((Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, zero_mul])
    · exact integral_zero _ _
  rw [hL, MeasureTheory.integral_const_mul,
    integral_deriv_deriv_eq_zero_of_compact hφ hR hsupp, mul_zero, hR0]

/-- Shifting `Ψ` by a constant preserves `IsFiltrationResolventSol1D`. -/
theorem isFiltrationResolventSol1D_sub_const_iff {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (c : ℝ) {lam : ℝ} {f w : ℝ → ℝ} :
    IsFiltrationResolventSol1D (fun r ↦ Ψ r - c) lam f w ↔
      IsFiltrationResolventSol1D Ψ lam f w := by
  refine and_congr_right fun hw_int ↦ and_congr_right fun ⟨M, hw_bdd⟩ ↦
    forall₂_congr fun φ hφ ↦ ?_
  have heq : ∀ R > 0, (∀ x, R ≤ |x| → φ x = 0) →
      ∫ x, (w x * φ x - lam * (Ψ (w x) - c) * deriv (deriv φ) x) =
        ∫ x, (w x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) := fun R hR hsupp ↦ by
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
    have hsupp_dd : ∀ x, R + 2 ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
      deriv_eq_zero_of_abs_ge (fun y hy ↦ deriv_eq_zero_of_abs_ge hsupp hy) (by linarith)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨ.continuousOn (s := Icc (-M) M))
    have hΨw : ∀ᵐ x, |Ψ (w x)| ≤ max C 0 := hw_bdd.mono fun x hx ↦ le_trans
      (by simpa [Real.norm_eq_abs] using hC (w x) (abs_le.1 hx)) (le_max_left _ _)
    have h12 : Integrable (fun x ↦ w x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) :=
      ((integrable_mul_compact_of_integrable hw_int hφ.continuous hsupp).sub
        ((integrable_ae_bdd_mul_compact
          (hΨ.comp_aestronglyMeasurable hw_int.aestronglyMeasurable) hΨw hdd_cont
          hsupp_dd).const_mul lam)).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, mul_assoc])
    have h3 : Integrable (fun x ↦ (lam * c) * deriv (deriv φ) x) :=
      (continuous_const.mul hdd_cont).integrable_of_hasCompactSupport
        ((hasCompactSupport_of_abs_ge hsupp_dd).comp_left (mul_zero _))
    rw [show (fun x ↦ w x * φ x - lam * (Ψ (w x) - c) * deriv (deriv φ) x) =
        fun x ↦ (w x * φ x - lam * Ψ (w x) * deriv (deriv φ) x) +
          (lam * c) * deriv (deriv φ) x from funext fun _ ↦ by ring,
      integral_add h12 h3, MeasureTheory.integral_const_mul,
      integral_deriv_deriv_eq_zero_of_compact hφ hR hsupp, mul_zero, add_zero]
  exact ⟨fun h ⟨R, hR, hsupp⟩ ↦ by rw [← heq R hR hsupp]; exact h ⟨R, hR, hsupp⟩,
    fun h ⟨R, hR, hsupp⟩ ↦ by rw [heq R hR hsupp]; exact h ⟨R, hR, hsupp⟩⟩

/-- Uniqueness for the stationary filtration resolvent via `elliptic_uniqueness_1D`. -/
theorem IsFiltrationResolventSol1D.ae_eq {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {lam : ℝ} (hlam : 0 < lam) {f w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsFiltrationResolventSol1D Ψ lam f w₁)
    (hw₂ : IsFiltrationResolventSol1D Ψ lam f w₂) : w₁ =ᵐ[volume] w₂ := by
  rcases hw₁ with ⟨hw₁_int, ⟨M₁, hM₁⟩, hpde₁⟩
  rcases hw₂ with ⟨hw₂_int, ⟨M₂, hM₂⟩, hpde₂⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΨc.continuousOn (s := Icc (-(max M₁ M₂)) (max M₁ M₂)))
  have hq_bdd : ∃ Mq : ℝ, ∀ᵐ x, |Ψ (w₁ x) - Ψ (w₂ x)| ≤ Mq := ⟨2 * max C 0, by
    filter_upwards [hM₁, hM₂] with x h1 h2
    have h1' : |Ψ (w₁ x)| ≤ max C 0 := le_trans
      (by simpa [Real.norm_eq_abs] using hC (w₁ x) (abs_le.1 (h1.trans (le_max_left _ _))))
      (le_max_left _ _)
    have h2' : |Ψ (w₂ x)| ≤ max C 0 := le_trans
      (by simpa [Real.norm_eq_abs] using hC (w₂ x) (abs_le.1 (h2.trans (le_max_right _ _))))
      (le_max_left _ _)
    linarith [abs_sub (Ψ (w₁ x)) (Ψ (w₂ x))]⟩
  have hpde : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
      ∫ x, ((w₁ x - w₂ x) * φ x - lam * (Ψ (w₁ x) - Ψ (w₂ x)) * deriv (deriv φ) x) = 0 := by
    intro φ hφ ⟨R, hR, hsupp⟩
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
    have hsupp_dd : ∀ x, R + 2 ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
      deriv_eq_zero_of_abs_ge (fun y hy ↦ deriv_eq_zero_of_abs_ge hsupp hy) (by linarith)
    have hint : ∀ (u : ℝ → ℝ) (hu_int : Integrable u) (Mu : ℝ) (hMu : ∀ᵐ x, |u x| ≤ Mu),
        Integrable (fun x ↦ u x * φ x - lam * Ψ (u x) * deriv (deriv φ) x) := by
      intro u hu_int Mu hMu
      obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hΨc.continuousOn (s := Icc (-Mu) Mu))
      have hΨu : ∀ᵐ x, |Ψ (u x)| ≤ max Cu 0 := hMu.mono fun x hx ↦ le_trans
        (by simpa [Real.norm_eq_abs] using hCu (u x) (abs_le.1 hx)) (le_max_left _ _)
      exact (integrable_mul_compact_of_integrable hu_int hφ.continuous hsupp).sub
        (by simpa only [mul_assoc] using (integrable_ae_bdd_mul_compact
          (hΨc.comp_aestronglyMeasurable hu_int.aestronglyMeasurable) hΨu hdd_cont
          hsupp_dd).const_mul lam)
    rw [show (fun x ↦ (w₁ x - w₂ x) * φ x - lam * (Ψ (w₁ x) - Ψ (w₂ x)) * deriv (deriv φ) x) =
        fun x ↦ (w₁ x * φ x - lam * Ψ (w₁ x) * deriv (deriv φ) x) -
          (w₂ x * φ x - lam * Ψ (w₂ x) * deriv (deriv φ) x) from funext fun _ ↦ by ring,
      integral_sub (hint w₁ hw₁_int M₁ hM₁) (hint w₂ hw₂_int M₂ hM₂),
      hpde₁ φ hφ ⟨R, hR, hsupp⟩, hpde₂ φ hφ ⟨R, hR, hsupp⟩, sub_self]
  refine (elliptic_uniqueness_1D hlam (hw₁_int.sub hw₂_int)
    ⟨M₁ + M₂, hM₁.and hM₂ |>.mono fun _ ⟨h1, h2⟩ ↦ (abs_sub _ _).trans (add_le_add h1 h2)⟩
    ((hΨc.comp_aestronglyMeasurable hw₁_int.aestronglyMeasurable).sub
      (hΨc.comp_aestronglyMeasurable hw₂_int.aestronglyMeasurable)) hq_bdd
    (Eventually.of_forall fun x ↦ by
      rcases le_total (w₁ x) (w₂ x) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hΨm h))
      · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hΨm h)))
    (Eventually.of_forall fun x hx ↦ by
      simp only [Pi.sub_apply] at hx ⊢; rw [sub_eq_zero.1 hx, sub_self]) hpde).mono
    fun _ hx ↦ sub_eq_zero.1 hx

/-- Spatial translation invariance of `IsFiltrationResolventSol1D`. -/
theorem IsFiltrationResolventSol1D.comp_add_right {Ψ : ℝ → ℝ} {lam : ℝ} {f w : ℝ → ℝ}
    (hw : IsFiltrationResolventSol1D Ψ lam f w) (h : ℝ) :
    IsFiltrationResolventSol1D Ψ lam (fun x ↦ f (x + h)) (fun x ↦ w (x + h)) := by
  rcases hw with ⟨hw_int, ⟨M, hw_bdd⟩, hpde⟩
  refine ⟨hw_int.comp_add_right h, ⟨M,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hw_bdd⟩,
    fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
  let ψ : ℝ → ℝ := fun y ↦ φ (y - h)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hd1 : ∀ y, deriv ψ y = deriv φ (y - h) := fun y ↦ by
    have h1 : HasDerivAt (fun z ↦ z - h) 1 y := by simpa using (hasDerivAt_id y).sub_const h
    simpa [ψ, Function.comp_def] using
      (((hφ.differentiable (by simp) (y - h)).hasDerivAt).comp y h1).deriv
  have hd2 : ∀ y, deriv (deriv ψ) y = deriv (deriv φ) (y - h) := fun y ↦ by
    rw [show deriv ψ = fun z ↦ deriv φ (z - h) from funext hd1]
    have h1 : HasDerivAt (fun z ↦ z - h) 1 y := by simpa using (hasDerivAt_id y).sub_const h
    simpa [Function.comp_def] using
      ((((contDiff_deriv_of_contDiff_infty hφ).differentiable (by simp)
        (y - h)).hasDerivAt).comp y h1).deriv
  rw [show ∫ x, (w (x + h) * φ x - lam * Ψ (w (x + h)) * deriv (deriv φ) x) =
      ∫ y, (w y * ψ y - lam * Ψ (w y) * deriv (deriv ψ) y) from by
    rw [← integral_add_right_eq_self (fun y ↦ w y * ψ y - lam * Ψ (w y) * deriv (deriv ψ) y) h]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [ψ, hd2 (x + h), add_sub_cancel_right]),
    show ∫ x, f (x + h) * φ x = ∫ y, f y * ψ y from by
      rw [← integral_add_right_eq_self (fun y ↦ f y * ψ y) h]
      simp only [ψ, add_sub_cancel_right]]
  exact hpde ψ hψ ⟨R + |h|, by positivity, fun y hy ↦
    hsupp (y - h) (by linarith [abs_sub_abs_le_abs_sub y h])⟩

end ResolventPredicate

/-! ### 2. Dini Uniform Convergence, Sequential PDE Limit, and Bounded-Datum Resolvent -/

section BddResolvent

/-- Dini-type uniform convergence on `[-M, M]` for monotone functions converging pointwise to a
continuous limit. -/
theorem tendstoUniformlyOn_of_monotone_tendsto {Ψs : ℕ → ℝ → ℝ} {Ψ_inf : ℝ → ℝ}
    (hΨm : ∀ n, Monotone (Ψs n)) (hΨc : Continuous Ψ_inf)
    (htend : ∀ r, Tendsto (fun n ↦ Ψs n r) atTop (𝓝 (Ψ_inf r))) {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn Ψs Ψ_inf atTop (Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  rcases hM.eq_or_lt with rfl | hMp
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htend 0) ε hε
    refine eventually_atTop.2 ⟨N, fun n hn r hr ↦ ?_⟩
    simpa [le_antisymm (by simpa using hr.2) (by simpa using hr.1), dist_comm] using hN n hn
  have huc : UniformContinuousOn Ψ_inf (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΨc.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / δ)
  set step : ℝ := 2 * M / (K + 1 : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < K + 1)]
    exact (div_lt_iff₀ hδ).1 (hK.trans (by linarith)) |>.trans_eq (mul_comm _ _)
  let x : ℕ → ℝ := fun i ↦ -M + (i : ℝ) * step
  have hx_mem : ∀ i ≤ K + 1, x i ∈ Icc (-M) M := fun i hi ↦ by
    refine ⟨by simp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
    have hi' : (i : ℝ) ≤ K + 1 := by exact_mod_cast hi
    have hmul : (i : ℝ) * step ≤ (K + 1 : ℝ) * step := mul_le_mul_of_nonneg_right hi' hstep_pos.le
    have htop : (K + 1 : ℝ) * step = 2 * M := by simp only [step]; field_simp
    simp only [x]; linarith
  have hfin : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (K + 2), |Ψs n (x i) - Ψ_inf (x i)| < ε / 4 :=
    Filter.eventually_all_finset (Finset.range (K + 2)) |>.2 fun i _ ↦
      (eventually_atTop.2 (Metric.tendsto_atTop.1 (htend (x i)) (ε / 4) (by positivity))).mono
        fun _ hn ↦ by simpa [Real.dist_eq] using hn
  refine hfin.mono fun n hn r hr ↦ ?_
  set i : ℕ := min K ⌊(r + M) / step⌋₊
  have hi_le : i ≤ K := min_le_left _ _
  have hxr_lo : x i ≤ r := by
    have hmul : (i : ℝ) * step ≤ r + M := (le_div_iff₀ hstep_pos).1
      ((Nat.cast_le.2 (min_le_right K _)).trans (Nat.floor_le (div_nonneg (by linarith [hr.1])
        hstep_pos.le)))
    simp only [x]; linarith
  have hxr_hi : r ≤ x (i + 1) := by
    by_cases hcap : K ≤ ⌊(r + M) / step⌋₊
    · have htop : x (K + 1) = M := by
        simp only [x, step, Nat.cast_add, Nat.cast_one]; field_simp; ring
      dsimp only [i]; rw [min_eq_left hcap, htop]; exact hr.2
    · push Not at hcap
      have hmul : r + M < ((i : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).1
        (by dsimp only [i]; rw [min_eq_right hcap.le]; exact Nat.lt_floor_add_one _)
      simp only [x, Nat.cast_add, Nat.cast_one]; linarith
  have hgap : x (i + 1) - x i = step := by simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have huc_lo : |Ψ_inf r - Ψ_inf (x i)| < ε / 4 := by
    simpa [Real.dist_eq] using hδ_uc r hr (x i) (hx_mem i (by omega))
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxr_lo)]; linarith)
  have huc_hi : |Ψ_inf (x (i + 1)) - Ψ_inf r| < ε / 4 := by
    simpa [Real.dist_eq] using hδ_uc (x (i + 1)) (hx_mem (i + 1) (by omega)) r hr
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxr_hi)]; linarith)
  have hpt_lo := hn i (Finset.mem_range.2 (by omega))
  have hpt_hi := hn (i + 1) (Finset.mem_range.2 (by omega))
  have hmon_lo : Ψs n (x i) ≤ Ψs n r := hΨm n hxr_lo
  have hmon_hi : Ψs n r ≤ Ψs n (x (i + 1)) := hΨm n hxr_hi
  rw [dist_comm, Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.1 hpt_lo).1, (abs_lt.1 huc_lo).2],
    by linarith [(abs_lt.1 hpt_hi).2, (abs_lt.1 huc_hi).2]⟩

private lemma integral_mul_eq_setIntegral_Icc {u g : ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ x, R ≤ |x| → g x = 0) :
    ∫ x, u x * g x = ∫ x in Icc (-R) R, u x * g x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-R) R
  · dsimp only; rw [Set.indicator_of_mem hx]
  · dsimp only; rw [Set.indicator_of_notMem hx]
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [hsupp x (by linarith [neg_le_abs x]), mul_zero]
    · rw [hsupp x (by linarith [le_abs_self x]), mul_zero]

/-- Kolmogorov–Riesz sequential PDE compactness lemma: extracts an `L¹`-convergent subsequence
and passes to the distributional limit `w - lam_inf * (Ψ_inf(w))'' = f_inf`. -/
theorem exists_subseq_pde_of_seq
    (Ψs : ℕ → ℝ → ℝ) (Ψ_inf : ℝ → ℝ) (hΨs_c : ∀ k, Continuous (Ψs k)) (hΨc : Continuous Ψ_inf)
    {M : ℝ} (hΨ_unif : TendstoUniformlyOn Ψs Ψ_inf atTop (Icc (-M) M))
    (lams : ℕ → ℝ) (lam_inf : ℝ) (hlam_tend : Tendsto lams atTop (𝓝 lam_inf))
    (fs : ℕ → ℝ → ℝ) (f_inf : ℝ → ℝ) (hf : ∀ k, Integrable (fs k)) (hf_inf : Integrable f_inf)
    (hf_tend : Tendsto (fun k ↦ ∫ x, |fs k x - f_inf x|) atTop (𝓝 0))
    (vs : ℕ → ℝ → ℝ) (hv_int : ∀ k, Integrable (vs k)) (hv_bdd : ∀ k, ∀ᵐ x, |vs k x| ≤ M)
    (hv_L1 : ∃ C, ∀ k, ∫ x, |vs k x| ≤ C)
    (hv_trans : ∀ ε > 0, ∃ δ > 0, ∀ k (h : ℝ), |h| < δ → ∫ x, |vs k (x + h) - vs k x| < ε)
    (hv_tight : ∀ ε > 0, ∃ R > 0, ∀ k, ∫ x in {x : ℝ | R < |x|}, |vs k x| < ε)
    (hv_pde : ∀ k φ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
      ∫ x, (vs k x * φ x - lams k * Ψs k (vs k x) * deriv (deriv φ) x) = ∫ x, fs k x * φ x) :
    ∃ w : ℝ → ℝ, Integrable w ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k ↦ ∫ x, |vs (σ k) x - w x|) atTop (𝓝 0)) ∧
      (∀ᵐ x, |w x| ≤ M) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
        ∫ x, (w x * φ x - lam_inf * Ψ_inf (w x) * deriv (deriv φ) x) = ∫ x, f_inf x * φ x := by
  obtain ⟨w, hw_int, σ, hσ, htend_w⟩ :=
    exists_subseq_tendsto_L1_of_kolmogorovRiesz vs hv_int hv_L1 hv_trans hv_tight
  have hw_lo := ae_le_of_tendsto_L1 (fun k ↦ hv_int (σ k)) hw_int aestronglyMeasurable_const
    htend_w (fun k ↦ (hv_bdd (σ k)).mono fun _ hx ↦ (abs_le.1 hx).1)
  have hw_hi := ae_ge_of_tendsto_L1 (fun k ↦ hv_int (σ k)) hw_int aestronglyMeasurable_const
    htend_w (fun k ↦ (hv_bdd (σ k)).mono fun _ hx ↦ (abs_le.1 hx).2)
  have hw_bdd : ∀ᵐ x, |w x| ≤ M := (hw_lo.and hw_hi).mono fun _ ⟨h1, h2⟩ ↦ abs_le.2 ⟨h1, h2⟩
  refine ⟨w, hw_int, ⟨σ, hσ, htend_w⟩, hw_bdd, fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
  set R₂ : ℝ := R + 2; have hR₂ : 0 < R₂ := by positivity
  have hdd_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
  have hsupp_dd : ∀ x, R₂ ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge (fun y hy ↦ deriv_eq_zero_of_abs_ge hsupp hy) (by linarith)
  obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous.continuousOn (s := Icc (-R₂) R₂))
  obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdd_cont.continuousOn (s := Icc (-R₂) R₂))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΨc.continuousOn (s := Icc (-M) M))
  have hlin_tend : ∀ {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ},
      (∀ k, Integrable (u k)) → Integrable u₀ →
      Tendsto (fun k ↦ ∫ x, |u k x - u₀ x|) atTop (𝓝 0) →
      Tendsto (fun k ↦ ∫ x, u k x * φ x) atTop (𝓝 (∫ x, u₀ x * φ x)) := by
    intro u u₀ hu hu₀ ht
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 ht (ε / (max Bφ 0 + 1)) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdiff_int := integrable_mul_compact_of_integrable ((hu k).sub hu₀) hφ.continuous hsupp
    have h1 := integrable_mul_compact_of_integrable (hu k) hφ.continuous hsupp
    have h2 := integrable_mul_compact_of_integrable hu₀ hφ.continuous hsupp
    have hsub : (∫ x, u k x * φ x) - ∫ x, u₀ x * φ x = ∫ x, (u k x - u₀ x) * φ x := by
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [Real.dist_eq, hsub]
    calc |∫ x, (u k x - u₀ x) * φ x|
        ≤ ∫ x, |(u k x - u₀ x) * φ x| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun x ↦ (u k x - u₀ x) * φ x)
      _ ≤ ∫ x, max Bφ 0 * |u k x - u₀ x| :=
          integral_mono_ae hdiff_int.abs (((hu k).sub hu₀).abs.const_mul _)
            (Eventually.of_forall fun x ↦ by
              dsimp only; rw [abs_mul, mul_comm (max Bφ 0)]
              by_cases hx : |x| ≤ R₂
              · exact mul_le_mul_of_nonneg_left
                  (le_trans (by simpa [Real.norm_eq_abs] using hBφ x (abs_le.1 hx))
                    (le_max_left _ _))
                  (abs_nonneg _)
              · rw [hsupp x (by linarith [not_le.1 hx]), abs_zero, mul_zero]
                exact mul_nonneg (abs_nonneg _) (le_max_right _ _))
      _ = max Bφ 0 * ∫ x, |u k x - u₀ x| := MeasureTheory.integral_const_mul _ _
      _ < (max Bφ 0 + 1) * (ε / (max Bφ 0 + 1)) := by
          have hk' := hK k hk
          have hnn : 0 ≤ ∫ x, |u k x - u₀ x| := integral_nonneg fun _ ↦ abs_nonneg _
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk'
          exact mul_lt_mul' (by linarith) hk' hnn (by positivity)
      _ = ε := by field_simp [show max Bφ 0 + 1 ≠ 0 by positivity]
  have hw_lim := hlin_tend (fun k ↦ hv_int (σ k)) hw_int htend_w
  have hf_lim := hlin_tend (fun k ↦ hf (σ k)) hf_inf (hf_tend.comp hσ.tendsto_atTop)
  have hΨ_lim : Tendsto (fun k ↦ ∫ x, Ψs (σ k) (vs (σ k) x) * deriv (deriv φ) x) atTop
      (𝓝 (∫ x, Ψ_inf (w x) * deriv (deriv φ) x)) := by
    have hcomp_lim := tendsto_setIntegral_abs_comp_sub hΨc hR₂
      (Eventually.of_forall fun k ↦ (hv_int (σ k)).aestronglyMeasurable)
      hw_int.aestronglyMeasurable (Eventually.of_forall fun k ↦ hv_bdd (σ k)) hw_bdd
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_w
        (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        (fun k ↦ setIntegral_le_integral ((hv_int (σ k)).sub hw_int).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)))
    have hUnif : TendstoUniformlyOn (fun k ↦ Ψs (σ k)) Ψ_inf atTop (Icc (-M) M) :=
      Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
        hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 hΨ_unif ε hε)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.1 hUnif) (ε / (4 * (2 * R₂) * (max Bdd 0 + 1)))
        (by positivity))
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hcomp_lim (ε / (2 * (max Bdd 0 + 1))) (by positivity)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hK₁k := hK₁ k (le_trans (le_max_left _ _) hk)
    have hK₂k := hK₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)] at hK₂k
    have hI1 : IntegrableOn (fun x ↦ Ψs (σ k) (vs (σ k) x) * deriv (deriv φ) x) (Icc (-R₂) R₂) := by
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hΨs_c (σ k)).continuousOn (s := Icc (-M) M))
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
        (C := max C₁ 0 * max Bdd 0)).mono' (((hΨs_c (σ k)).comp_aestronglyMeasurable
          (hv_int (σ k)).aestronglyMeasurable).restrict.mul
          hdd_cont.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_of_ae (hv_bdd (σ k)), ae_restrict_mem measurableSet_Icc]
        with x hvx hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hC₁ _ (abs_le.1 hvx))
        (le_max_left _ _)) (le_trans (by simpa [Real.norm_eq_abs] using hBdd x hx)
        (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    have hI2 : IntegrableOn (fun x ↦ Ψ_inf (w x) * deriv (deriv φ) x) (Icc (-R₂) R₂) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max C₂ 0 * max Bdd 0)).mono'
        ((hΨc.comp_aestronglyMeasurable hw_int.aestronglyMeasurable).restrict.mul
          hdd_cont.aestronglyMeasurable.restrict)
        (by filter_upwards [ae_restrict_of_ae hw_bdd, ae_restrict_mem measurableSet_Icc]
              with x hwx hx
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hC₂ _ (abs_le.1 hwx))
              (le_max_left _ _))
              (le_trans (by simpa [Real.norm_eq_abs] using hBdd x hx) (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _))
    have hint_c : IntegrableOn (fun x ↦ |Ψ_inf (vs (σ k) x) - Ψ_inf (w x)|) (Icc (-R₂) R₂) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 2 * max C₂ 0)).mono'
        (continuous_abs.comp_aestronglyMeasurable
          (((hΨc.comp_aestronglyMeasurable (hv_int (σ k)).aestronglyMeasurable).sub
            (hΨc.comp_aestronglyMeasurable hw_int.aestronglyMeasurable)).restrict))
        (by filter_upwards [ae_restrict_of_ae (hv_bdd (σ k)), ae_restrict_of_ae hw_bdd]
              with x h1 h2
            rw [Real.norm_eq_abs, abs_abs]
            have ha : |Ψ_inf (vs (σ k) x)| ≤ max C₂ 0 := le_trans
              (by simpa [Real.norm_eq_abs] using hC₂ _ (abs_le.1 h1)) (le_max_left _ _)
            have hb : |Ψ_inf (w x)| ≤ max C₂ 0 := le_trans
              (by simpa [Real.norm_eq_abs] using hC₂ _ (abs_le.1 h2)) (le_max_left _ _)
            linarith [abs_sub (Ψ_inf (vs (σ k) x)) (Ψ_inf (w x))])
    rw [Real.dist_eq, integral_mul_eq_setIntegral_Icc hsupp_dd,
      integral_mul_eq_setIntegral_Icc hsupp_dd, ← integral_sub hI1 hI2]
    calc |∫ x in Icc (-R₂) R₂, (Ψs (σ k) (vs (σ k) x) * deriv (deriv φ) x -
            Ψ_inf (w x) * deriv (deriv φ) x)|
        ≤ ∫ x in Icc (-R₂) R₂, |(Ψs (σ k) (vs (σ k) x) - Ψ_inf (w x)) * deriv (deriv φ) x| := by
          have := MeasureTheory.norm_integral_le_integral_norm
            (μ := volume.restrict (Icc (-R₂) R₂))
            (fun x ↦ Ψs (σ k) (vs (σ k) x) * deriv (deriv φ) x -
              Ψ_inf (w x) * deriv (deriv φ) x)
          simpa only [Real.norm_eq_abs, sub_mul] using this
      _ ≤ ∫ x in Icc (-R₂) R₂, max Bdd 0 *
            (ε / (4 * (2 * R₂) * (max Bdd 0 + 1)) + |Ψ_inf (vs (σ k) x) - Ψ_inf (w x)|) := by
          refine setIntegral_mono_ae_restrict
            ((hI1.sub hI2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
              measurableSet_Icc).abs
            (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hint_c).const_mul _) ?_
          filter_upwards [ae_restrict_of_ae (hv_bdd (σ k)), ae_restrict_mem measurableSet_Icc]
            with x hvx hx
          rw [abs_mul, mul_comm (max Bdd 0)]
          refine mul_le_mul ?_ (le_trans (by simpa [Real.norm_eq_abs] using hBdd x hx)
            (le_max_left _ _)) (abs_nonneg _) (by positivity)
          have hu : |Ψs (σ k) (vs (σ k) x) - Ψ_inf (vs (σ k) x)| <
              ε / (4 * (2 * R₂) * (max Bdd 0 + 1)) := by
            simpa [dist_comm, Real.dist_eq] using hK₁k (vs (σ k) x) (abs_le.1 hvx)
          linarith [abs_sub_le (Ψs (σ k) (vs (σ k) x)) (Ψ_inf (vs (σ k) x)) (Ψ_inf (w x))]
      _ = max Bdd 0 * ((2 * R₂) * (ε / (4 * (2 * R₂) * (max Bdd 0 + 1))) +
            ∫ x in Icc (-R₂) R₂, |Ψ_inf (vs (σ k) x) - Ψ_inf (w x)|) := by
          rw [MeasureTheory.integral_const_mul,
            integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_c,
            setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          ring_nf
      _ ≤ max Bdd 0 * (ε / (4 * (max Bdd 0 + 1)) + ε / (2 * (max Bdd 0 + 1))) := by
          rw [show (2 * R₂) * (ε / (4 * (2 * R₂) * (max Bdd 0 + 1))) =
            ε / (4 * (max Bdd 0 + 1)) by field_simp [hR₂.ne']]
          gcongr
      _ = max Bdd 0 * (3 * ε / (4 * (max Bdd 0 + 1))) := by
          rw [show ε / (4 * (max Bdd 0 + 1)) + ε / (2 * (max Bdd 0 + 1)) =
            3 * ε / (4 * (max Bdd 0 + 1)) by field_simp; ring]
      _ < (max Bdd 0 + 1) * (3 * ε / (4 * (max Bdd 0 + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 3 * ε / 4 := by field_simp [show max Bdd 0 + 1 ≠ 0 by positivity]
      _ < ε := by linarith
  have hLHS : Tendsto (fun k ↦ ∫ x, (vs (σ k) x * φ x -
        lams (σ k) * Ψs (σ k) (vs (σ k) x) * deriv (deriv φ) x)) atTop
      (𝓝 ((∫ x, w x * φ x) - lam_inf * ∫ x, Ψ_inf (w x) * deriv (deriv φ) x)) := by
    refine (hw_lim.sub ((hlam_tend.comp hσ.tendsto_atTop).mul hΨ_lim)).congr fun k ↦ ?_
    obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hΨs_c (σ k)).continuousOn (s := Icc (-M) M))
    have h1 := integrable_mul_compact_of_integrable (hv_int (σ k)) hφ.continuous hsupp
    have h2 := integrable_ae_bdd_mul_compact
      ((hΨs_c (σ k)).comp_aestronglyMeasurable (hv_int (σ k)).aestronglyMeasurable)
      ((hv_bdd (σ k)).mono fun _ hx ↦ le_trans
        (by simpa [Real.norm_eq_abs] using hCk _ (abs_le.1 hx)) (le_max_left Ck (0 : ℝ)))
      hdd_cont hsupp_dd
    dsimp only [Function.comp_def]
    rw [← MeasureTheory.integral_const_mul (lams (σ k)), ← integral_sub h1 (h2.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [show (fun k ↦ ∫ x, (vs (σ k) x * φ x -
        lams (σ k) * Ψs (σ k) (vs (σ k) x) * deriv (deriv φ) x)) =
      fun k ↦ ∫ x, fs (σ k) x * φ x from funext fun k ↦ hv_pde (σ k) φ hφ ⟨R, hR, hsupp⟩] at hLHS
  have hlim_eq := tendsto_nhds_unique hLHS hf_lim
  have hw1 : Integrable (fun x ↦ w x * φ x) :=
    integrable_mul_compact_of_integrable hw_int hφ.continuous hsupp
  have hw2 : Integrable (fun x ↦ lam_inf * (Ψ_inf (w x) * deriv (deriv φ) x)) :=
    (integrable_ae_bdd_mul_compact
      (hΨc.comp_aestronglyMeasurable hw_int.aestronglyMeasurable)
      (hw_bdd.mono fun _ hx ↦ le_trans
        (by simpa [Real.norm_eq_abs] using hC₂ _ (abs_le.1 hx)) (le_max_left C₂ (0 : ℝ)))
      hdd_cont hsupp_dd).const_mul lam_inf
  have hsub_eq : ∫ x, (w x * φ x - lam_inf * Ψ_inf (w x) * deriv (deriv φ) x) =
      (∫ x, w x * φ x) - lam_inf * ∫ x, Ψ_inf (w x) * deriv (deriv φ) x := by
    rw [← MeasureTheory.integral_const_mul lam_inf, ← integral_sub hw1 hw2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact hsub_eq.trans hlim_eq

private noncomputable def regSolLp {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_one_iff_integrable.2 (integrable_regSolV hΨc hΨm hM hδ (lam := lam) f)).toLp
    (regSolV hΨc hΨm hM hδ (lam := lam) f)

private lemma regSolLp_ae {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (regSolLp hΨc hΨm hM hδ (lam := lam) f : ℝ → ℝ) =ᵐ[volume]
      regSolV hΨc hΨm hM hδ (lam := lam) f :=
  (memLp_one_iff_integrable.2 (integrable_regSolV hΨc hΨm hM hδ (lam := lam) f)).coeFn_toLp

theorem exists_bddResolvent_data {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    ∃ w : Lp ℝ 1 (volume : Measure ℝ),
      IsFiltrationResolventSol1D Ψ lam f w ∧ (∀ᵐ x, |(w : ℝ → ℝ) x| ≤ M) ∧
        ∫ x, (w : ℝ → ℝ) x = ∫ x, (f : ℝ → ℝ) x := by
  set Ψ₀ : ℝ → ℝ := fun r ↦ Ψ r - Ψ 0
  have hΨ₀c : Continuous Ψ₀ := hΨc.sub continuous_const
  have hΨ₀m : Monotone Ψ₀ := fun _ _ h ↦ sub_le_sub_right (hΨm h) _
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδp : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ1 : ∀ k, δ k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδt : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hδp)
  let vs : ℕ → ℝ → ℝ := fun k ↦ regSolV hΨ₀c hΨ₀m hM (hδp k) (lam := lam) f
  have hkr := kolmogorovRiesz_hyps_of_resolvent_bounds f vs
    (fun k ↦ integrable_regSolV hΨ₀c hΨ₀m hM (hδp k) f)
    (fun k ↦ (MeasureTheory.integral_congr_ae ((regSolV_zero hΨ₀c hΨ₀m hM (hδp k)).2.mono
        fun x hx ↦ by dsimp only [vs]; rw [hx, Pi.zero_apply, sub_zero])).symm.trans_le
      ((regSolV_integral_abs_sub_le hΨ₀c hΨ₀m hM (hδp k) hlam f 0).trans_eq
        (MeasureTheory.integral_congr_ae ((Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono
          fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, sub_zero]))))
    (fun k h ↦ regSolV_translate_le hΨ₀c hΨ₀m hM (hδp k) hlam f h)
    (by positivity : 0 ≤ 2 * lam * (2 * max |Ψ₀ (-M)| |Ψ₀ M| + M))
    (fun k {R} hR ↦ regSolV_tail_le hΨ₀c hΨ₀m hM (hδp k) (hδ1 k) hlam hf_bdd hR)
  have hUnif : TendstoUniformlyOn (fun k ↦ regPsi Ψ₀ M (δ k)) Ψ₀ atTop (Icc (-M) M) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      hδt.eventually (Metric.tendstoUniformlyOn_iff.1
        (tendstoUniformlyOn_regPsi hΨ₀c (sub_self (Ψ 0)) hM) ε hε)
  obtain ⟨w, hw_int, ⟨σ, hσ, htend_w⟩, hw_bdd, hpde⟩ := exists_subseq_pde_of_seq
    (fun k ↦ regPsi Ψ₀ M (δ k)) Ψ₀
    (fun k ↦ continuous_regPsi hΨ₀c hΨ₀m hM (hδp k))
    hΨ₀c hUnif
    (fun _ ↦ lam) lam tendsto_const_nhds (fun _ ↦ (f : ℝ → ℝ)) (f : ℝ → ℝ)
    (fun _ ↦ memLp_one_iff_integrable.1 (Lp.memLp f))
    (memLp_one_iff_integrable.1 (Lp.memLp f)) (by simp)
    vs (fun k ↦ integrable_regSolV hΨ₀c hΨ₀m hM (hδp k) f)
    (fun k ↦ (regSolV_ae_abs_le hΨ₀c hΨ₀m hM (hδp k) hlam hf_bdd).2)
    hkr.1 hkr.2.1 hkr.2.2
    (fun k φ hφ ⟨R, hR, hsupp⟩ ↦ by
      have hspec := regPsiInv_spec hΨ₀c hΨ₀m hM (hδp k)
      rw [← regSolV_pde hΨ₀c hΨ₀m hM (hδp k) hlam f hφ hR hsupp]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [vs]; rw [regSolV_def, hspec.2.2.2.2.1]))
  set wLp : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hw_int).toLp w
  have hwLp_ae : (wLp : ℝ → ℝ) =ᵐ[volume] w := (memLp_one_iff_integrable.2 hw_int).coeFn_toLp
  have hsol₀ : IsFiltrationResolventSol1D Ψ₀ lam f wLp := by
    refine ⟨memLp_one_iff_integrable.1 (Lp.memLp wLp), ⟨M, hwLp_ae.and hw_bdd |>.mono
      fun _ ⟨h1, h2⟩ ↦ by rw [h1]; exact h2⟩, fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
    rw [← hpde φ hφ ⟨R, hR, hsupp⟩]
    exact integral_congr_ae (hwLp_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hmass : ∫ x, (wLp : ℝ → ℝ) x = ∫ x, (f : ℝ → ℝ) x := by
    rw [integral_congr_ae hwLp_ae]
    have hL : Tendsto (fun k ↦ ∫ x, vs (σ k) x) atTop (𝓝 (∫ x, w x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htend_w ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hsub : (∫ x, vs (σ k) x) - ∫ x, w x = ∫ x, (vs (σ k) x - w x) :=
        (integral_sub (integrable_regSolV hΨ₀c hΨ₀m hM (hδp (σ k)) f) hw_int).symm
      rw [Real.dist_eq, hsub]
      calc |∫ x, (vs (σ k) x - w x)|
          ≤ ∫ x, |vs (σ k) x - w x| := by
            simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
              (fun x ↦ vs (σ k) x - w x)
        _ < ε := by
            have hk' := hK k hk
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
              at hk'
    have hconst : (fun k ↦ ∫ x, vs (σ k) x) = fun _ ↦ ∫ x, (f : ℝ → ℝ) x :=
      funext fun k ↦ regSolV_integral_eq hΨ₀c hΨ₀m hM (hδp (σ k)) hlam f
    rw [hconst] at hL; exact tendsto_nhds_unique hL tendsto_const_nhds
  exact ⟨wLp, (isFiltrationResolventSol1D_sub_const_iff hΨc (Ψ 0)).1 hsol₀,
    hwLp_ae.and hw_bdd |>.mono fun _ ⟨h1, h2⟩ ↦ by rw [h1]; exact h2, hmass⟩

/-- Canonical `L¹(ℝ) ∩ L^∞(ℝ)` resolvent solution for bounded datum `|f| ≤ M`. -/
def bddResolvent {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  Classical.choose (exists_bddResolvent_data hΨc hΨm hM hlam f hf_bdd)

theorem bddResolvent_spec {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    IsFiltrationResolventSol1D Ψ lam f (bddResolvent hΨc hΨm hM hlam f hf_bdd) ∧
      (∀ᵐ x, |(bddResolvent hΨc hΨm hM hlam f hf_bdd : ℝ → ℝ) x| ≤ M) ∧
      ∫ x, (bddResolvent hΨc hΨm hM hlam f hf_bdd : ℝ → ℝ) x = ∫ x, (f : ℝ → ℝ) x :=
  Classical.choose_spec (exists_bddResolvent_data hΨc hΨm hM hlam f hf_bdd)

private lemma tendsto_regSolV_bddResolvent {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    Tendsto (fun k : ℕ ↦ regSolLp (Ψ := fun r ↦ Ψ r - Ψ 0) (hΨc.sub continuous_const)
        (fun _ _ h ↦ sub_le_sub_right (hΨm h) _) hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹)
        (lam := lam) f)
      atTop (𝓝 (bddResolvent hΨc hΨm hM hlam f hf_bdd)) := by
  set Ψ₀ : ℝ → ℝ := fun r ↦ Ψ r - Ψ 0
  have hΨ₀c : Continuous Ψ₀ := hΨc.sub continuous_const
  have hΨ₀m : Monotone Ψ₀ := fun _ _ h ↦ sub_le_sub_right (hΨm h) _
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδp : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ1 : ∀ k, δ k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδt : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall hδp)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let vs : ℕ → ℝ → ℝ := fun k ↦ regSolV hΨ₀c hΨ₀m hM (hδp (ns k)) (lam := lam) f
  have hkr := kolmogorovRiesz_hyps_of_resolvent_bounds f vs
    (fun k ↦ integrable_regSolV hΨ₀c hΨ₀m hM (hδp (ns k)) f)
    (fun k ↦ (MeasureTheory.integral_congr_ae ((regSolV_zero hΨ₀c hΨ₀m hM (hδp (ns k))).2.mono
        fun x hx ↦ by dsimp only [vs]; rw [hx, Pi.zero_apply, sub_zero])).symm.trans_le
      ((regSolV_integral_abs_sub_le hΨ₀c hΨ₀m hM (hδp (ns k)) hlam f 0).trans_eq
        (MeasureTheory.integral_congr_ae ((Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono
          fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, sub_zero]))))
    (fun k h ↦ regSolV_translate_le hΨ₀c hΨ₀m hM (hδp (ns k)) hlam f h)
    (by positivity : 0 ≤ 2 * lam * (2 * max |Ψ₀ (-M)| |Ψ₀ M| + M))
    (fun k {R} hR ↦ regSolV_tail_le hΨ₀c hΨ₀m hM (hδp (ns k)) (hδ1 (ns k)) hlam hf_bdd hR)
  have hUnif : TendstoUniformlyOn (fun k ↦ regPsi Ψ₀ M (δ (ns k))) Ψ₀ atTop (Icc (-M) M) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (hδt.comp hns).eventually (Metric.tendstoUniformlyOn_iff.1
        (tendstoUniformlyOn_regPsi hΨ₀c (sub_self (Ψ 0)) hM) ε hε)
  obtain ⟨w, hw_int, ⟨σ, hσ, htend_w⟩, hw_bdd, hpde⟩ := exists_subseq_pde_of_seq
    (fun k ↦ regPsi Ψ₀ M (δ (ns k))) Ψ₀
    (fun k ↦ continuous_regPsi hΨ₀c hΨ₀m hM (hδp (ns k)))
    hΨ₀c hUnif
    (fun _ ↦ lam) lam tendsto_const_nhds (fun _ ↦ (f : ℝ → ℝ)) (f : ℝ → ℝ)
    (fun _ ↦ memLp_one_iff_integrable.1 (Lp.memLp f))
    (memLp_one_iff_integrable.1 (Lp.memLp f)) (by simp)
    vs (fun k ↦ integrable_regSolV hΨ₀c hΨ₀m hM (hδp (ns k)) f)
    (fun k ↦ (regSolV_ae_abs_le hΨ₀c hΨ₀m hM (hδp (ns k)) hlam hf_bdd).2)
    hkr.1 hkr.2.1 hkr.2.2
    (fun k φ hφ ⟨R, hR, hsupp⟩ ↦ by
      have hspec := regPsiInv_spec hΨ₀c hΨ₀m hM (hδp (ns k))
      rw [← regSolV_pde hΨ₀c hΨ₀m hM (hδp (ns k)) hlam f hφ hR hsupp]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [vs]; rw [regSolV_def, hspec.2.2.2.2.1]))
  have hsol : IsFiltrationResolventSol1D Ψ lam f w :=
    (isFiltrationResolventSol1D_sub_const_iff hΨc (Ψ 0)).1 ⟨hw_int, ⟨M, hw_bdd⟩, hpde⟩
  have hae := hsol.ae_eq hΨc hΨm hlam (bddResolvent_spec hΨc hΨm hM hlam f hf_bdd).1
  refine ⟨σ, tendsto_Lp_one_iff_integral_abs.2 ?_⟩
  refine htend_w.congr fun k ↦ integral_congr_ae ?_
  filter_upwards [regSolLp_ae hΨ₀c hΨ₀m hM (hδp (ns (σ k))) (lam := lam) f, hae] with x h1 h2
  rw [h1, h2]

theorem bddResolvent_mono {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    {f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)}
    (hf₁ : ∀ᵐ x, |(f₁ : ℝ → ℝ) x| ≤ M) (hf₂ : ∀ᵐ x, |(f₂ : ℝ → ℝ) x| ≤ M)
    (hle : (f₁ : ℝ → ℝ) ≤ᵐ[volume] f₂) :
    (bddResolvent hΨc hΨm hM hlam f₁ hf₁ : ℝ → ℝ) ≤ᵐ[volume]
      bddResolvent hΨc hΨm hM hlam f₂ hf₂ := by
  set Ψ₀ : ℝ → ℝ := fun r ↦ Ψ r - Ψ 0
  have hΨ₀c : Continuous Ψ₀ := hΨc.sub continuous_const
  have hΨ₀m : Monotone Ψ₀ := fun _ _ h ↦ sub_le_sub_right (hΨm h) _
  let u : ℕ → Lp ℝ 1 (volume : Measure ℝ) := fun k ↦
    regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂ -
    regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁
  have htend := tendsto_Lp_one_iff_integral_abs.1
    ((tendsto_regSolV_bddResolvent hΨc hΨm hM hlam f₂ hf₂).sub
      (tendsto_regSolV_bddResolvent hΨc hΨm hM hlam f₁ hf₁))
  have hnn : ∀ k, (0 : ℝ → ℝ) ≤ᵐ[volume] (u k : ℝ → ℝ) := fun k ↦ by
    filter_upwards [Lp.coeFn_sub
        (regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂)
        (regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁),
      regSolLp_ae hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂,
      regSolLp_ae hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁,
      regSolV_mono hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) hle]
      with x hsub h2 h1 hm
    dsimp only [u]; rw [hsub, Pi.sub_apply, h2, h1]; exact sub_nonneg.2 hm
  have hge := ae_le_of_tendsto_L1 (fun k ↦ memLp_one_iff_integrable.1 (Lp.memLp (u k)))
    (memLp_one_iff_integrable.1 (Lp.memLp _)) aestronglyMeasurable_const htend hnn
  filter_upwards [hge, Lp.coeFn_sub (bddResolvent hΨc hΨm hM hlam f₂ hf₂)
    (bddResolvent hΨc hΨm hM hlam f₁ hf₁)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx
  change (0 : ℝ) ≤ _ at hx
  linarith

theorem bddResolvent_norm_sub_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ))
    (hf₁ : ∀ᵐ x, |(f₁ : ℝ → ℝ) x| ≤ M) (hf₂ : ∀ᵐ x, |(f₂ : ℝ → ℝ) x| ≤ M) :
    ‖bddResolvent hΨc hΨm hM hlam f₁ hf₁ - bddResolvent hΨc hΨm hM hlam f₂ hf₂‖ ≤
      ‖f₁ - f₂‖ := by
  set Ψ₀ : ℝ → ℝ := fun r ↦ Ψ r - Ψ 0
  have hΨ₀c : Continuous Ψ₀ := hΨc.sub continuous_const
  have hΨ₀m : Monotone Ψ₀ := fun _ _ h ↦ sub_le_sub_right (hΨm h) _
  have htend : Tendsto (fun k : ℕ ↦
      ‖regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁ -
        regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂‖) atTop
      (𝓝 ‖bddResolvent hΨc hΨm hM hlam f₁ hf₁ - bddResolvent hΨc hΨm hM hlam f₂ hf₂‖) :=
    ((tendsto_regSolV_bddResolvent hΨc hΨm hM hlam f₁ hf₁).sub
      (tendsto_regSolV_bddResolvent hΨc hΨm hM hlam f₂ hf₂)).norm
  refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hL : ∫ x, ‖(regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁ -
        regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂ :
        Lp ℝ 1 (volume : Measure ℝ)) x‖ =
      ∫ x, |regSolV hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁ x -
        regSolV hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂ x| :=
    integral_congr_ae ((Lp.coeFn_sub
        (regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁)
        (regSolLp hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂)).and
      (regSolLp_ae hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₁) |>.and
      (regSolLp_ae hΨ₀c hΨ₀m hM (by positivity : 0 < ((k : ℝ) + 1)⁻¹) (lam := lam) f₂) |>.mono
      fun x ⟨⟨hsub, h1⟩, h2⟩ ↦ by dsimp only; rw [Real.norm_eq_abs, hsub, Pi.sub_apply, h1, h2])
  have hR : ∫ x, ‖(f₁ - f₂ : Lp ℝ 1 (volume : Measure ℝ)) x‖ = ∫ x, |(f₁ : ℝ → ℝ) x - f₂ x| :=
    integral_congr_ae ((Lp.coeFn_sub f₁ f₂).mono fun x hsub ↦ by
      dsimp only; rw [Real.norm_eq_abs, hsub, Pi.sub_apply])
  rw [hL, hR]
  exact regSolV_integral_abs_sub_le hΨ₀c hΨ₀m hM (by positivity) hlam f₁ f₂

theorem bddResolvent_eq_of_sol {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    {f u : Lp ℝ 1 (volume : Measure ℝ)} (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M)
    (hu : IsFiltrationResolventSol1D Ψ lam f u) :
    bddResolvent hΨc hΨm hM hlam f hf_bdd = u :=
  Lp.ext ((bddResolvent_spec hΨc hΨm hM hlam f hf_bdd).1.ae_eq hΨc hΨm hlam hu)

theorem bddResolvent_translate_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) (h : ℝ) :
    ∫ x, |(bddResolvent hΨc hΨm hM hlam f hf_bdd : ℝ → ℝ) (x + h) -
        bddResolvent hΨc hΨm hM hlam f hf_bdd x| ≤
      ∫ x, |(f : ℝ → ℝ) (x + h) - f x| := by
  set w := bddResolvent hΨc hΨm hM hlam f hf_bdd
  set fh := (volume : Measure ℝ).translateLp 1 h f
  have hfh_ae := MeasureTheory.Measure.coeFn_translateLp h f
  have hfh_bdd : ∀ᵐ x, |(fh : ℝ → ℝ) x| ≤ M :=
    hfh_ae.and ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hf_bdd) |>.mono
      fun _ ⟨h1, h2⟩ ↦ by dsimp only [Function.comp_def] at h1; rw [h1]; exact h2
  have hw_tr : IsFiltrationResolventSol1D Ψ lam fh (fun x ↦ w (x + h)) := by
    rcases (bddResolvent_spec hΨc hΨm hM hlam f hf_bdd).1.comp_add_right h with ⟨hi, hb, hp⟩
    refine ⟨hi, hb, fun φ hφ ⟨R, hR, hsupp⟩ ↦ ?_⟩
    rw [hp φ hφ ⟨R, hR, hsupp⟩]
    exact integral_congr_ae (hfh_ae.mono fun x hx ↦ by dsimp only; rw [hx, Function.comp_apply])
  have hae := hw_tr.ae_eq hΨc hΨm hlam (bddResolvent_spec hΨc hΨm hM hlam fh hfh_bdd).1
  have hle := bddResolvent_norm_sub_le hΨc hΨm hM hlam fh f hfh_bdd hf_bdd
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm] at hle
  have hL : ∫ x, |w (x + h) - w x| =
      ∫ x, ‖(bddResolvent hΨc hΨm hM hlam fh hfh_bdd - w : Lp ℝ 1 (volume : Measure ℝ)) x‖ :=
    integral_congr_ae (hae.and (Lp.coeFn_sub (bddResolvent hΨc hΨm hM hlam fh hfh_bdd) w)
      |>.mono fun _ ⟨h1, h2⟩ ↦ by dsimp only at h1 ⊢; rw [Real.norm_eq_abs, h2, Pi.sub_apply, h1])
  have hR : ∫ x, ‖(fh - f : Lp ℝ 1 (volume : Measure ℝ)) x‖ =
      ∫ x, |(f : ℝ → ℝ) (x + h) - f x| :=
    integral_congr_ae ((Lp.coeFn_sub fh f).and hfh_ae |>.mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only; rw [Real.norm_eq_abs, h1, Pi.sub_apply, h2, Function.comp_apply])
  linarith

theorem bddResolvent_tail_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in {x : ℝ | 2 * R ≤ |x|}, |(bddResolvent hΨc hΨm hM hlam f hf_bdd : ℝ → ℝ) x| ≤
      2 * (∫ x in {x : ℝ | R < |x|}, |(f : ℝ → ℝ) x|) +
        2 * lam * max |Ψ (-M) - Ψ 0| |Ψ M - Ψ 0| *
          ∫ x, |deriv (deriv (smoothCutoff R)) x| := by
  set Ψ₀ : ℝ → ℝ := fun r ↦ Ψ r - Ψ 0
  have hΨ₀c : Continuous Ψ₀ := hΨc.sub continuous_const
  have hΨ₀m : Monotone Ψ₀ := fun _ _ h ↦ sub_le_sub_right (hΨm h) _
  have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
  set fAbs : Lp ℝ 1 (volume : Measure ℝ) :=
    (memLp_one_iff_integrable.2 hf_int.abs).toLp (fun x ↦ |f x|)
  have hfAbs_ae := (memLp_one_iff_integrable.2 hf_int.abs).coeFn_toLp
  have hfAbs_nn : ∀ᵐ x, 0 ≤ (fAbs : ℝ → ℝ) x :=
    hfAbs_ae.mono fun x hx ↦ by rw [hx]; exact abs_nonneg _
  have hfAbs_bdd : ∀ᵐ x, |(fAbs : ℝ → ℝ) x| ≤ M :=
    hfAbs_ae.and hf_bdd |>.mono fun x ⟨hx, hb⟩ ↦ by rw [hx, abs_abs]; exact hb
  have hfneg_bdd : ∀ᵐ x, |((-fAbs : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x| ≤ M :=
    (Lp.coeFn_neg fAbs).and hfAbs_bdd |>.mono fun x ⟨h1, h2⟩ ↦ by
      rw [h1, Pi.neg_apply, abs_neg]; exact h2
  have hf0_bdd : ∀ᵐ x, |((0 : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x| ≤ M :=
    (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).mono fun _ hx ↦ by
      rw [hx, Pi.zero_apply, abs_zero]; exact hM
  have hw0 : (bddResolvent hΨc hΨm hM hlam 0 hf0_bdd : ℝ → ℝ) =ᵐ[volume] 0 :=
    (bddResolvent_spec hΨc hΨm hM hlam 0 hf0_bdd).1.ae_eq hΨc hΨm hlam
      (isFiltrationResolventSol1D_zero Ψ lam) |>.trans (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ))
  set w := bddResolvent hΨc hΨm hM hlam f hf_bdd
  set wpos := bddResolvent hΨc hΨm hM hlam fAbs hfAbs_bdd
  set wneg := bddResolvent hΨc hΨm hM hlam (-fAbs) hfneg_bdd
  have hpos_spec := bddResolvent_spec hΨc hΨm hM hlam fAbs hfAbs_bdd
  have hneg_spec := bddResolvent_spec hΨc hΨm hM hlam (-fAbs) hfneg_bdd
  have hwpos_nn : ∀ᵐ x, 0 ≤ (wpos : ℝ → ℝ) x :=
    hw0.and (bddResolvent_mono hΨc hΨm hM hlam hf0_bdd hfAbs_bdd
      (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ) |>.and hfAbs_nn |>.mono fun _ ⟨h0, h⟩ ↦ by
        rw [h0]; exact h)) |>.mono fun _ ⟨h0, hp⟩ ↦ by rw [h0, Pi.zero_apply] at hp; exact hp
  have hwneg_nn : ∀ᵐ x, 0 ≤ -(wneg : ℝ → ℝ) x :=
    hw0.and (bddResolvent_mono hΨc hΨm hM hlam hfneg_bdd hf0_bdd
      (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ) |>.and (Lp.coeFn_neg fAbs) |>.and hfAbs_nn
        |>.mono fun _ ⟨⟨h0, hn⟩, h⟩ ↦ by rw [h0, hn, Pi.zero_apply, Pi.neg_apply]; linarith))
      |>.mono fun _ ⟨h0, hn⟩ ↦ by rw [h0, Pi.zero_apply] at hn; linarith
  have hw_abs : ∀ᵐ x, |(w : ℝ → ℝ) x| ≤ (wpos : ℝ → ℝ) x + -(wneg : ℝ → ℝ) x :=
    hwpos_nn.and hwneg_nn |>.and (bddResolvent_mono hΨc hΨm hM hlam hf_bdd hfAbs_bdd
        (hfAbs_ae.mono fun _ hx ↦ by rw [hx]; exact le_abs_self _)) |>.and
      (bddResolvent_mono hΨc hΨm hM hlam hfneg_bdd hf_bdd
        ((Lp.coeFn_neg fAbs).and hfAbs_ae |>.mono fun _ ⟨hn, ha⟩ ↦ by
          rw [hn, Pi.neg_apply, ha]; exact neg_abs_le _)) |>.mono
      fun _ ⟨⟨⟨hp, hn⟩, h1⟩, h2⟩ ↦ abs_le.2 ⟨by linarith, by linarith⟩
  have hB : ∀ {u : ℝ → ℝ}, (∀ᵐ x, |u x| ≤ M) → ∀ᵐ x, |Ψ₀ (u x)| ≤ max |Ψ₀ (-M)| |Ψ₀ M| :=
    fun {u} hu ↦ hu.mono fun x hx ↦ by
      have hlo : Ψ₀ (-M) ≤ Ψ₀ (u x) := hΨ₀m (abs_le.1 hx).1
      have hhi : Ψ₀ (u x) ≤ Ψ₀ M := hΨ₀m (abs_le.1 hx).2
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
        hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hpde_pos := ((isFiltrationResolventSol1D_sub_const_iff hΨc (Ψ 0)).2 hpos_spec.1).2.2
  have hpde_neg := ((isFiltrationResolventSol1D_sub_const_iff hΨc (Ψ 0)).2 hneg_spec.1).2.2
  have hres := abs_tail_le_of_pos_neg_pdes hlam
    (memLp_one_iff_integrable.1 (Lp.memLp w)) (memLp_one_iff_integrable.1 (Lp.memLp wpos))
    (memLp_one_iff_integrable.1 (Lp.memLp wneg)).neg
    (hΨ₀c.comp_aestronglyMeasurable
      (memLp_one_iff_integrable.1 (Lp.memLp wpos)).aestronglyMeasurable)
    (hΨ₀c.comp_aestronglyMeasurable
      (memLp_one_iff_integrable.1 (Lp.memLp wneg)).aestronglyMeasurable).neg
    (memLp_one_iff_integrable.1 (Lp.memLp fAbs)) hfAbs_nn hwpos_nn hwneg_nn hw_abs
    (hB hpos_spec.2.1)
    ((hB hneg_spec.2.1).mono fun _ hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hx)
    hpos_spec.2.2
    (by
      change ∫ x, (-(wneg : ℝ → ℝ) x) = _
      rw [MeasureTheory.integral_neg, hneg_spec.2.2, ← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae ((Lp.coeFn_neg fAbs).and hfAbs_ae |>.mono
        fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, Pi.neg_apply, neg_neg, h2]))
    hpde_pos
    (fun φ hφ ⟨R₀, hR₀, hsupp⟩ ↦ by
      have hp := hpde_neg φ hφ ⟨R₀, hR₀, hsupp⟩
      have hneg_eq : (fun x ↦ (-(wneg : ℝ → ℝ) x) * φ x -
          lam * (-Ψ₀ (wneg x)) * deriv (deriv φ) x) =
          fun x ↦ -(wneg x * φ x - lam * Ψ₀ (wneg x) * deriv (deriv φ) x) := by ext x; ring
      simp only [Pi.neg_apply]
      rw [hneg_eq, MeasureTheory.integral_neg, hp, ← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae ((Lp.coeFn_neg fAbs).and hfAbs_ae |>.mono
        fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, Pi.neg_apply, neg_mul, neg_neg, h2])) hR
  have hmeas_R : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rwa [setIntegral_congr_ae hmeas_R (hfAbs_ae.mono fun x hx _ ↦ hx)] at hres

end BddResolvent

end PorousMedium
