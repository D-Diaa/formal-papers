/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak and Classical Solutions of One-Dimensional Scalar Conservation Laws

Establishes the foundational theory of weak and classical solutions on
$(0, \infty) \times \mathbb{R}$ for one-dimensional scalar conservation laws
$\partial_t \rho + \partial_x (f(\rho)) = 0$ parameterized by an arbitrary flux function
$f : \mathbb{R} \to \mathbb{R}$, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.IsScalarConservationWeakSolution`: weak solutions on
  $(0, \infty) \times \mathbb{R}$ tested against $C_c^1(\mathbb{R} \times \mathbb{R})$ functions
  compactly supported in $(0, \infty) \times \mathbb{R}$.
* `PaperLib.Analysis.PDE.IsScalarConservationClassicalSolution`: classical $C^1$ solutions on
  $(0, \infty) \times \mathbb{R}$ satisfying the pointwise PDE.

## Main results

* `PaperLib.Analysis.PDE.isScalarConservationWeakSolution_iff`,
  `PaperLib.Analysis.PDE.isScalarConservationClassicalSolution_iff`: unfolding equivalences.
* `PaperLib.Analysis.PDE.IsScalarConservationClassicalSolution.isWeakSolution`: every classical
  solution for a $C^1$ flux is a weak solution.
* `PaperLib.Analysis.PDE.isScalarConservationClassicalSolution_const`,
  `PaperLib.Analysis.PDE.isScalarConservationWeakSolution_const`: constant densities are classical
  and weak solutions for arbitrary (not necessarily differentiable) fluxes.
* `PaperLib.Analysis.PDE.isScalarConservationClassicalSolution_linearAdvection`,
  `PaperLib.Analysis.PDE.isScalarConservationWeakSolution_linearAdvection`: smooth traveling-wave
  solutions $g(x - c t)$ for linear advection fluxes $u \mapsto c u$.
* `PaperLib.Analysis.PDE.not_isScalarConservationClassicalSolution_time`: the time-linear
  function $(t, x) \mapsto t$ is never a classical solution.

## References

* M. E. Taylor, *Partial differential equations I. Basic theory*, 2nd ed., Applied Mathematical
  Sciences, Vol. 115, Springer, New York, 2011, ISBN 978-1-4419-7054-1,
  DOI `10.1007/978-1-4419-7055-8`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN 0-07-100276-6.
* V. I. Bogachev, *Measure Theory, Vol. I*, Springer-Verlag, Berlin, 2007,
  ISBN 978-3-540-34513-8, DOI `10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace PaperLib.Analysis.PDE

/-- Weak solution of the one-dimensional scalar conservation law
$\partial_t \rho + \partial_x (f(\rho)) = 0$ on $(0, \infty) \times \mathbb{R}$ for an arbitrary
flux $f : \mathbb{R} \to \mathbb{R}$. -/
structure IsScalarConservationWeakSolution (f : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  /-- Local integrability of the density on $(0, \infty) \times \mathbb{R}$. -/
  locallyIntegrable_density : LocallyIntegrableOn (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Local integrability of the flux composition on $(0, \infty) \times \mathbb{R}$. -/
  locallyIntegrable_flux :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ f (ρ p.1 p.2)) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Weak distributional conservation identity against $C_c^1$ test functions supported in
  $(0, \infty) \times \mathbb{R}$. -/
  weak_eq : ∀ ⦃φ : ℝ × ℝ → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ →
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      (ρ t x * deriv (fun s ↦ φ (s, x)) t + f (ρ t x) * deriv (fun y ↦ φ (t, y)) x) = 0

/-- Classical $C^1$ solution of the one-dimensional scalar conservation law
$\partial_t \rho + \partial_x (f(\rho)) = 0$ on $(0, \infty) \times \mathbb{R}$. -/
structure IsScalarConservationClassicalSolution (f : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  /-- Continuous differentiability of the density on $(0, \infty) \times \mathbb{R}$. -/
  contDiff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Pointwise spatial differentiability of the composite flux on $(0, \infty) \times \mathbb{R}$.
  -/
  flux_differentiable : ∀ t > (0 : ℝ), ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ f (ρ t y)) x
  /-- Pointwise partial differential equation on $(0, \infty) \times \mathbb{R}$. -/
  pde : ∀ t > (0 : ℝ), ∀ x : ℝ, deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ f (ρ t y)) x = 0

/-- Equivalence unfolding `IsScalarConservationWeakSolution` into its three conditions. -/
theorem isScalarConservationWeakSolution_iff {f : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsScalarConservationWeakSolution f ρ ↔
      LocallyIntegrableOn (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ) ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ f (ρ p.1 p.2)) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ∀ ⦃φ : ℝ × ℝ → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ →
          ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
            (ρ t x * deriv (fun s ↦ φ (s, x)) t + f (ρ t x) * deriv (fun y ↦ φ (t, y)) x) = 0 :=
  ⟨fun h ↦ ⟨h.locallyIntegrable_density, h.locallyIntegrable_flux, h.weak_eq⟩,
   fun ⟨hd, hf, hw⟩ ↦ ⟨hd, hf, hw⟩⟩

/-- Equivalence unfolding `IsScalarConservationClassicalSolution` into its three conditions. -/
theorem isScalarConservationClassicalSolution_iff {f : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsScalarConservationClassicalSolution f ρ ↔
      ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ) ∧
        (∀ t > (0 : ℝ), ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ f (ρ t y)) x) ∧
        ∀ t > (0 : ℝ), ∀ x : ℝ,
          deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ f (ρ t y)) x = 0 :=
  ⟨fun h ↦ ⟨h.contDiff, h.flux_differentiable, h.pde⟩,
   fun ⟨hc, hfd, hp⟩ ↦ ⟨hc, hfd, hp⟩⟩

section Helpers

private lemma box_of_nonempty_tsupport {φ : ℝ × ℝ → ℝ} (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ) (hne : (tsupport φ).Nonempty) :
    ∃ t₀ T a b : ℝ, 0 < t₀ ∧ t₀ ≤ T ∧ a ≤ b ∧ tsupport φ ⊆ Icc t₀ T ×ˢ Icc a b := by
  have hK : IsCompact (tsupport φ) := hφ_supp
  have hK₁ : IsCompact (Prod.fst '' tsupport φ) := hK.image continuous_fst
  have hK₂ : IsCompact (Prod.snd '' tsupport φ) := hK.image continuous_snd
  have hne₁ : (Prod.fst '' tsupport φ).Nonempty := hne.image Prod.fst
  have hne₂ : (Prod.snd '' tsupport φ).Nonempty := hne.image Prod.snd
  refine ⟨sInf (Prod.fst '' tsupport φ), sSup (Prod.fst '' tsupport φ),
    sInf (Prod.snd '' tsupport φ), sSup (Prod.snd '' tsupport φ), ?_, ?_, ?_, ?_⟩
  · have ht₀ : sInf (Prod.fst '' tsupport φ) ∈ Prod.fst '' tsupport φ := hK₁.sInf_mem hne₁
    rcases ht₀ with ⟨p, hp, hpeq⟩
    rw [← hpeq]
    exact (hφ_sub hp).1
  · rcases hne₁ with ⟨t, ht⟩
    exact le_trans (csInf_le hK₁.bddBelow ht) (le_csSup hK₁.bddAbove ht)
  · rcases hne₂ with ⟨x, hx⟩
    exact le_trans (csInf_le hK₂.bddBelow hx) (le_csSup hK₂.bddAbove hx)
  · rintro ⟨t, x⟩ htx
    exact ⟨⟨csInf_le hK₁.bddBelow ⟨(t, x), htx, rfl⟩,
      le_csSup hK₁.bddAbove ⟨(t, x), htx, rfl⟩⟩,
      ⟨csInf_le hK₂.bddBelow ⟨(t, x), htx, rfl⟩,
      le_csSup hK₂.bddAbove ⟨(t, x), htx, rfl⟩⟩⟩

private lemma deriv_test_eq_zero_of_notMem_tsupport {φ : ℝ × ℝ → ℝ}
    (hp : ∀ p, p ∉ tsupport φ) (t x : ℝ) :
    deriv (fun s ↦ φ (s, x)) t = 0 ∧ deriv (fun y ↦ φ (t, y)) x = 0 := by
  have hzero : ∀ q, φ q = 0 := fun q ↦ image_eq_zero_of_notMem_tsupport (hp q)
  simp [hzero]

private lemma hasDerivAt_prod_left (t x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)

private lemma hasDerivAt_prod_right (t x : ℝ) : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
  HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x)

private lemma prod_measure_Ioi_univ :
    (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma integrableOn_of_continuous_box {F : ℝ × ℝ → ℝ} {t₀ T a b : ℝ}
    (hF_cont : Continuous F) (hF_zero : ∀ p, p ∉ Icc t₀ T ×ˢ Icc a b → F p = 0) :
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ univ) volume := by
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := t₀) (b := T)).prod (isCompact_Icc (a := a) (b := b))) ?_
    intro p hp
    by_contra hp_not
    exact hp (hF_zero p hp_not)
  exact (hF_cont.integrable_of_hasCompactSupport hF_supp).integrableOn

private lemma integral_Ioi_prod_eq_zero_of_hasDerivAt_t {F h : ℝ × ℝ → ℝ} {t₀ T a b : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    (hF_cont : Continuous F) (hF_zero : ∀ p, p ∉ Icc t₀ T ×ˢ Icc a b → F p = 0)
    (h_deriv : ∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) (T + 1), HasDerivAt (fun s ↦ h (s, x)) (F (t, x)) t)
    (h_bdry : ∀ x : ℝ, h (0, x) = 0 ∧ h (T + 1, x) = 0) :
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F (t, x) = 0 := by
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [← prod_measure_Ioi_univ]
    exact integrableOn_of_continuous_box hF_cont hF_zero
  have hF_prod :
      ∫ p in Ioi (0 : ℝ) ×ˢ univ, F p = ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F (t, x) := by
    rw [prod_measure_Ioi_univ]
    exact integral_prod F hF_int
  have hF_symm :
      ∫ p in Ioi (0 : ℝ) ×ˢ univ, F p = ∫ x : ℝ, ∫ t in Ioi (0 : ℝ), F (t, x) := by
    rw [prod_measure_Ioi_univ]
    exact integral_prod_symm F hF_int
  rw [← hF_prod, hF_symm]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.zero_apply]
  have hI : ∫ t in Ioi (0 : ℝ), F (t, x) = ∫ t in Ioc (0 : ℝ) (T + 1), F (t, x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc t₀ T
    · have ht1 : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le ht₀ ht.1
      have ht2 : t ∈ Ioc (0 : ℝ) (T + 1) := ⟨ht1, le_trans ht.2 (by linarith)⟩
      simp [indicator_of_mem ht1, indicator_of_mem ht2]
    · have hzero : F (t, x) = 0 := hF_zero (t, x) fun hmem ↦ ht hmem.1
      simp [indicator_apply, hzero]
  rw [hI, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont_t : ContinuousOn (fun t ↦ F (t, x)) (uIcc 0 (T + 1)) :=
    (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have h_deriv' : ∀ t ∈ uIcc (0 : ℝ) (T + 1), HasDerivAt (fun s ↦ h (s, x)) (F (t, x)) t := by
    rw [uIcc_of_le (by linarith)]
    exact h_deriv x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv' hcont_t.intervalIntegrable]
  rcases h_bdry x with ⟨h0, hT⟩
  rw [h0, hT, sub_self]

private lemma integral_Ioi_prod_eq_zero_of_hasDerivAt_x {F h : ℝ × ℝ → ℝ} {t₀ T a b : ℝ}
    (hab : a ≤ b)
    (hF_cont : Continuous F) (hF_zero : ∀ p, p ∉ Icc t₀ T ×ˢ Icc a b → F p = 0)
    (h_deriv : ∀ t > (0 : ℝ), ∀ x ∈ Icc (a - 1) (b + 1),
      HasDerivAt (fun y ↦ h (t, y)) (F (t, x)) x)
    (h_bdry : ∀ t > (0 : ℝ), h (t, a - 1) = 0 ∧ h (t, b + 1) = 0) :
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F (t, x) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hI : ∫ x : ℝ, F (t, x) = ∫ x in Ioc (a - 1) (b + 1), F (t, x) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Icc a b
    · have hx2 : x ∈ Ioc (a - 1) (b + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [indicator_of_mem hx2]
    · have hzero : F (t, x) = 0 := hF_zero (t, x) fun hmem ↦ hx hmem.2
      simp [indicator_apply, hzero]
  rw [hI, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont_x : ContinuousOn (fun x ↦ F (t, x)) (uIcc (a - 1) (b + 1)) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have h_deriv' : ∀ x ∈ uIcc (a - 1) (b + 1), HasDerivAt (fun y ↦ h (t, y)) (F (t, x)) x := by
    rw [uIcc_of_le (by linarith)]
    exact h_deriv t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv' hcont_x.intervalIntegrable]
  rcases h_bdry t ht with ⟨ha, hb⟩
  rw [ha, hb, sub_self]

end Helpers

/-- Every classical $C^1$ solution of a one-dimensional scalar conservation law with a $C^1$ flux
is a weak solution. -/
theorem IsScalarConservationClassicalSolution.isWeakSolution {f : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (h : IsScalarConservationClassicalSolution f ρ) :
    IsScalarConservationWeakSolution f ρ := by
  have hD_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hρ_cont : ContinuousOn (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ) := h.contDiff.continuousOn
  refine ⟨hρ_cont.locallyIntegrableOn hD_open.measurableSet,
    (hf.continuous.comp_continuousOn hρ_cont).locallyIntegrableOn hD_open.measurableSet, ?_⟩
  intro φ hφ_cd hφ_supp hφ_sub
  by_cases hne : (tsupport φ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ p, p ∉ tsupport φ := by simp [hne]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.zero_apply]
    obtain ⟨hdt, hdx⟩ := deriv_test_eq_zero_of_notMem_tsupport hnot t x
    rw [hdt, hdx, mul_zero, mul_zero, add_zero]
  obtain ⟨t₀, T, a, b, ht₀, ht₀T, hab, hbox⟩ :=
    box_of_nonempty_tsupport hφ_supp hφ_sub hne
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ ρ s p.2 * φ (s, p.2)) p.1
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ f (ρ p.1 y) * φ (p.1, y)) p.2
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hρ_diffOn : DifferentiableOn ℝ (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ) :=
    h.contDiff.differentiableOn (by simp)
  have h_deriv_slices : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      HasDerivAt (fun s ↦ ρ s p.2) (fderiv ℝ (Function.uncurry ρ) p (1, 0)) p.1 ∧
      HasDerivAt (fun y ↦ ρ p.1 y) (fderiv ℝ (Function.uncurry ρ) p (0, 1)) p.2 := by
    intro ⟨t, x⟩ hp
    have hdiff : DifferentiableAt ℝ (Function.uncurry ρ) (t, x) :=
      hρ_diffOn.differentiableAt (hD_open.mem_nhds hp)
    refine ⟨?_, ?_⟩
    · exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_left t x)
    · exact hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)
  have hφ_deriv_slices : ∀ p : ℝ × ℝ,
      HasDerivAt (fun s ↦ φ (s, p.2)) (fderiv ℝ φ p (1, 0)) p.1 ∧
      HasDerivAt (fun y ↦ φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 := by
    intro ⟨t, x⟩
    have hdiff := hφ_diff.differentiableAt (x := (t, x))
    refine ⟨?_, ?_⟩
    · exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_left t x)
    · exact hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)
  have hF₁_eq_on_D : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      HasDerivAt (fun s ↦ ρ s p.2 * φ (s, p.2))
        (fderiv ℝ (Function.uncurry ρ) p (1, 0) * φ p + ρ p.1 p.2 * fderiv ℝ φ p (1, 0)) p.1 := by
    intro ⟨t, x⟩ hp
    exact (h_deriv_slices (t, x) hp).1.mul (hφ_deriv_slices (t, x)).1
  have hF₂_eq_on_D : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      HasDerivAt (fun y ↦ f (ρ p.1 y) * φ (p.1, y))
        ((deriv f (ρ p.1 p.2) * fderiv ℝ (Function.uncurry ρ) p (0, 1)) * φ p +
          f (ρ p.1 p.2) * fderiv ℝ φ p (0, 1)) p.2 := by
    intro ⟨t, x⟩ hp
    have hf_d : HasDerivAt f (deriv f (ρ t x)) (ρ t x) := hf_diff.differentiableAt.hasDerivAt
    exact (hf_d.comp x (h_deriv_slices (t, x) hp).2).mul (hφ_deriv_slices (t, x)).2
  have hφ_zero_compl : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, φ p = 0 :=
    fun p hp ↦ image_eq_zero_of_notMem_tsupport fun hk ↦ hp (hbox hk)
  have hF₁_zero : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, F₁ p = 0 := by
    intro ⟨t, x⟩ hp
    have hnot : (t, x) ∉ tsupport φ := fun hk ↦ hp (hbox hk)
    have hev_nhds : φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev_s : (fun s ↦ ρ s x * φ (s, x)) =ᶠ[𝓝 t] 0 := by
      have htend : Tendsto (fun s ↦ (s, x)) (𝓝 t) (𝓝 (t, x)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [htend.eventually hev_nhds] with s hs
      simp [hs]
    exact (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (0 : ℝ)) hev_s).deriv
  have hF₂_zero : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, F₂ p = 0 := by
    intro ⟨t, x⟩ hp
    have hnot : (t, x) ∉ tsupport φ := fun hk ↦ hp (hbox hk)
    have hev_nhds : φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev_y : (fun y ↦ f (ρ t y) * φ (t, y)) =ᶠ[𝓝 x] 0 := by
      have htend : Tendsto (fun y ↦ (t, y)) (𝓝 x) (𝓝 (t, x)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [htend.eventually hev_nhds] with y hy
      simp [hy]
    exact (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (0 : ℝ)) hev_y).deriv
  have hρ_fderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry ρ)) (Ioi (0 : ℝ) ×ˢ univ) := by
    have hc := h.contDiff.continuousOn_fderivWithin hD_open.uniqueDiffOn (by simp)
    refine hc.congr fun p hp ↦ ?_
    exact (fderivWithin_of_isOpen hD_open hp).symm
  have hφ_fderiv_cont : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by simp)
  have hf_deriv_cont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hU₁_open : IsOpen (Iio t₀ ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
  have hU₂_open : IsOpen (Ioi (t₀ / 2) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hU₂_sub : Ioi (t₀ / 2) ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    fun p hp ↦ ⟨lt_trans (half_pos ht₀) hp.1, trivial⟩
  have hF₁_cont : Continuous F₁ := by
    rw [continuous_iff_continuousAt]
    intro p
    rcases lt_or_ge p.1 t₀ with hp1 | hp1
    · have hpU₁ : p ∈ Iio t₀ ×ˢ (univ : Set ℝ) := ⟨hp1, trivial⟩
      have hcon : EqOn F₁ (fun _ ↦ 0) (Iio t₀ ×ˢ univ) := fun q hq ↦
        hF₁_zero q fun hmem ↦ absurd hmem.1.1 (not_le.mpr hq.1)
      exact continuousOn_const.continuousAt (hU₁_open.mem_nhds hpU₁) |>.congr
        (EventuallyEq.symm (eventually_of_mem (hU₁_open.mem_nhds hpU₁) hcon))
    · have hpU₂ : p ∈ Ioi (t₀ / 2) ×ˢ (univ : Set ℝ) := ⟨show t₀ / 2 < p.1 by linarith, trivial⟩
      let G₁ : ℝ × ℝ → ℝ := fun q ↦
        fderiv ℝ (Function.uncurry ρ) q (1, 0) * φ q +
          Function.uncurry ρ q * fderiv ℝ φ q (1, 0)
      have hG₁_cont : ContinuousOn G₁ (Ioi (t₀ / 2) ×ˢ univ) := by
        have h1 : ContinuousOn (fun q ↦ fderiv ℝ (Function.uncurry ρ) q (1, 0))
            (Ioi (t₀ / 2) ×ˢ univ) :=
          (hρ_fderiv_cont.mono hU₂_sub).clm_apply continuousOn_const
        have h2 : ContinuousOn (fun q ↦ fderiv ℝ φ q (1, 0)) (Ioi (t₀ / 2) ×ˢ univ) :=
          (hφ_fderiv_cont.clm_apply continuous_const).continuousOn
        exact (h1.mul hφ_cd.continuous.continuousOn).add ((hρ_cont.mono hU₂_sub).mul h2)
      have hcon : EqOn F₁ G₁ (Ioi (t₀ / 2) ×ˢ univ) := fun q hq ↦
        (hF₁_eq_on_D q (hU₂_sub hq)).deriv
      exact (hG₁_cont.continuousAt (hU₂_open.mem_nhds hpU₂)).congr
        (EventuallyEq.symm (eventually_of_mem (hU₂_open.mem_nhds hpU₂) hcon))
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]
    intro p
    rcases lt_or_ge p.1 t₀ with hp1 | hp1
    · have hpU₁ : p ∈ Iio t₀ ×ˢ (univ : Set ℝ) := ⟨hp1, trivial⟩
      have hcon : EqOn F₂ (fun _ ↦ 0) (Iio t₀ ×ˢ univ) := fun q hq ↦
        hF₂_zero q fun hmem ↦ absurd hmem.1.1 (not_le.mpr hq.1)
      exact continuousOn_const.continuousAt (hU₁_open.mem_nhds hpU₁) |>.congr
        (EventuallyEq.symm (eventually_of_mem (hU₁_open.mem_nhds hpU₁) hcon))
    · have hpU₂ : p ∈ Ioi (t₀ / 2) ×ˢ (univ : Set ℝ) := ⟨show t₀ / 2 < p.1 by linarith, trivial⟩
      let G₂ : ℝ × ℝ → ℝ := fun q ↦
        (deriv f (Function.uncurry ρ q) * fderiv ℝ (Function.uncurry ρ) q (0, 1)) * φ q +
          f (Function.uncurry ρ q) * fderiv ℝ φ q (0, 1)
      have hG₂_cont : ContinuousOn G₂ (Ioi (t₀ / 2) ×ˢ univ) := by
        have h1 : ContinuousOn (fun q ↦ deriv f (Function.uncurry ρ q)) (Ioi (t₀ / 2) ×ˢ univ) :=
          hf_deriv_cont.comp_continuousOn (hρ_cont.mono hU₂_sub)
        have h2 : ContinuousOn (fun q ↦ fderiv ℝ (Function.uncurry ρ) q (0, 1))
            (Ioi (t₀ / 2) ×ˢ univ) :=
          (hρ_fderiv_cont.mono hU₂_sub).clm_apply continuousOn_const
        have h3 : ContinuousOn (fun q ↦ f (Function.uncurry ρ q)) (Ioi (t₀ / 2) ×ˢ univ) :=
          hf.continuous.comp_continuousOn (hρ_cont.mono hU₂_sub)
        have h4 : ContinuousOn (fun q ↦ fderiv ℝ φ q (0, 1)) (Ioi (t₀ / 2) ×ˢ univ) :=
          (hφ_fderiv_cont.clm_apply continuous_const).continuousOn
        exact ((h1.mul h2).mul hφ_cd.continuous.continuousOn).add (h3.mul h4)
      have hcon : EqOn F₂ G₂ (Ioi (t₀ / 2) ×ˢ univ) := fun q hq ↦
        (hF₂_eq_on_D q (hU₂_sub hq)).deriv
      exact (hG₂_cont.continuousAt (hU₂_open.mem_nhds hpU₂)).congr
        (EventuallyEq.symm (eventually_of_mem (hU₂_open.mem_nhds hpU₂) hcon))
  have hInt₁ : ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F₁ (t, x) = 0 := by
    refine integral_Ioi_prod_eq_zero_of_hasDerivAt_t (h := fun p ↦ ρ p.1 p.2 * φ p) ht₀ ht₀T
      hF₁_cont hF₁_zero (fun x t ht ↦ ?_) (fun x ↦ ?_)
    · rcases lt_or_ge t t₀ with htt₀ | htt₀
      · have hev : (fun s ↦ ρ s x * φ (s, x)) =ᶠ[𝓝 t] 0 := by
          have hmem : (t, x) ∈ Iio t₀ ×ˢ (univ : Set ℝ) := ⟨htt₀, trivial⟩
          have htend : Tendsto (fun s ↦ (s, x)) (𝓝 t) (𝓝 (t, x)) :=
            (continuous_id.prodMk continuous_const).continuousAt
          filter_upwards [htend.eventually (hU₁_open.mem_nhds hmem)] with s hs
          have hz : φ (s, x) = 0 := hφ_zero_compl (s, x) fun hbox_mem ↦
            absurd hbox_mem.1.1 (not_le.mpr hs.1)
          simp [hz]
        have hFz : F₁ (t, x) = 0 := hF₁_zero (t, x) fun hbox_mem ↦
          absurd hbox_mem.1.1 (not_le.mpr htt₀)
        rw [hFz]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have hpD : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨lt_of_lt_of_le ht₀ htt₀, trivial⟩
        have hd := hF₁_eq_on_D (t, x) hpD
        simpa [F₁, hd.deriv] using hd
    · refine ⟨?_, ?_⟩
      · have hz0 : φ (0, x) = 0 := hφ_zero_compl (0, x) fun hm ↦ absurd hm.1.1 (not_le.mpr ht₀)
        simp [hz0]
      · have hzT : φ (T + 1, x) = 0 := hφ_zero_compl (T + 1, x) fun hm ↦ by linarith [hm.1.2]
        simp [hzT]
  have hInt₂ : ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F₂ (t, x) = 0 := by
    refine integral_Ioi_prod_eq_zero_of_hasDerivAt_x (h := fun p ↦ f (ρ p.1 p.2) * φ p) hab
      hF₂_cont hF₂_zero (fun t ht x _ ↦ ?_) (fun t _ ↦ ?_)
    · have hpD : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
      have hd := hF₂_eq_on_D (t, x) hpD
      simpa [F₂, hd.deriv] using hd
    · refine ⟨?_, ?_⟩
      · have hza : φ (t, a - 1) = 0 := hφ_zero_compl (t, a - 1) fun hm ↦ by linarith [hm.2.1]
        simp [hza]
      · have hzb : φ (t, b + 1) = 0 := hφ_zero_compl (t, b + 1) fun hm ↦ by linarith [hm.2.2]
        simp [hzb]
  have h_ptwise : ∀ t > (0 : ℝ), ∀ x : ℝ,
      ρ t x * deriv (fun s ↦ φ (s, x)) t + f (ρ t x) * deriv (fun y ↦ φ (t, y)) x =
        F₁ (t, x) + F₂ (t, x) := by
    intro t ht x
    have hpD : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
    have hd1 := hF₁_eq_on_D (t, x) hpD
    have hd2 := hF₂_eq_on_D (t, x) hpD
    have hρt : deriv (fun s ↦ ρ s x) t = fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0) :=
      (h_deriv_slices (t, x) hpD).1.deriv
    have hfρx : deriv (fun y ↦ f (ρ t y)) x =
        deriv f (ρ t x) * fderiv ℝ (Function.uncurry ρ) (t, x) (0, 1) := by
      have hf_d : HasDerivAt f (deriv f (ρ t x)) (ρ t x) := hf_diff.differentiableAt.hasDerivAt
      exact (hf_d.comp x (h_deriv_slices (t, x) hpD).2).deriv
    have hφt : deriv (fun s ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
      (hφ_deriv_slices (t, x)).1.deriv
    have hφx : deriv (fun y ↦ φ (t, y)) x = fderiv ℝ φ (t, x) (0, 1) :=
      (hφ_deriv_slices (t, x)).2.deriv
    have hpde := h.pde t ht x
    have hsum : F₁ (t, x) + F₂ (t, x) =
        (deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ f (ρ t y)) x) * φ (t, x) +
          (ρ t x * deriv (fun s ↦ φ (s, x)) t + f (ρ t x) * deriv (fun y ↦ φ (t, y)) x) := by
      change deriv (fun s ↦ ρ s x * φ (s, x)) t + deriv (fun y ↦ f (ρ t y) * φ (t, y)) x = _
      rw [hd1.deriv, hd2.deriv, ← hρt, ← hfρx, ← hφt, ← hφx]
      ring
    rw [hpde, zero_mul, zero_add] at hsum
    exact hsum.symm
  have hF₁_int : Integrable F₁ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [← prod_measure_Ioi_univ]
    exact integrableOn_of_continuous_box hF₁_cont hF₁_zero
  have hF₂_int : Integrable F₂ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [← prod_measure_Ioi_univ]
    exact integrableOn_of_continuous_box hF₂_cont hF₂_zero
  have h_congr :
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          (ρ t x * deriv (fun s ↦ φ (s, x)) t + f (ρ t x) * deriv (fun y ↦ φ (t, y)) x) =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, (F₁ (t, x) + F₂ (t, x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ h_ptwise t ht x)
  rw [h_congr]
  have h_inner_add : ∀ t : ℝ,
      ∫ x : ℝ, (F₁ (t, x) + F₂ (t, x)) = (∫ x : ℝ, F₁ (t, x)) + ∫ x : ℝ, F₂ (t, x) := by
    intro t
    have hi1 : Integrable (fun x ↦ F₁ (t, x)) := by
      refine (hF₁_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
          fun x hx ↦ ?_)
      by_contra hx_not
      exact hx (hF₁_zero (t, x) fun hm ↦ hx_not hm.2)
    have hi2 : Integrable (fun x ↦ F₂ (t, x)) := by
      refine (hF₂_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
          fun x hx ↦ ?_)
      by_contra hx_not
      exact hx (hF₂_zero (t, x) fun hm ↦ hx_not hm.2)
    exact integral_add hi1 hi2
  simp_rw [h_inner_add]
  rw [integral_add hF₁_int.integral_prod_left hF₂_int.integral_prod_left, hInt₁, hInt₂, add_zero]

/-- Any constant density is a classical solution of the one-dimensional scalar conservation law
for an arbitrary flux function. -/
theorem isScalarConservationClassicalSolution_const (f : ℝ → ℝ) (c : ℝ) :
    IsScalarConservationClassicalSolution f (fun _ _ ↦ c) where
  contDiff := contDiff_const.contDiffOn
  flux_differentiable := fun _ _ _ ↦ differentiableAt_const _
  pde := fun t _ x ↦ by
    change deriv (fun _ ↦ c) t + deriv (fun _ ↦ f c) x = 0
    simp

/-- Any constant density is a weak solution of the one-dimensional scalar conservation law for an
arbitrary flux function (without requiring differentiability or continuity of `f`). -/
theorem isScalarConservationWeakSolution_const (f : ℝ → ℝ) (c : ℝ) :
    IsScalarConservationWeakSolution f (fun _ _ ↦ c) := by
  have hD_open : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  refine ⟨continuousOn_const.locallyIntegrableOn hD_open.measurableSet,
    continuousOn_const.locallyIntegrableOn hD_open.measurableSet, ?_⟩
  intro φ hφ_cd hφ_supp hφ_sub
  by_cases hne : (tsupport φ).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ p, p ∉ tsupport φ := by simp [hne]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.zero_apply]
    obtain ⟨hdt, hdx⟩ := deriv_test_eq_zero_of_notMem_tsupport hnot t x
    rw [hdt, hdx, mul_zero, mul_zero, add_zero]
  obtain ⟨t₀, T, a, b, ht₀, ht₀T, hab, hbox⟩ :=
    box_of_nonempty_tsupport hφ_supp hφ_sub hne
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hφ_fderiv_cont : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by simp)
  have hφ_zero_compl : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, φ p = 0 :=
    fun p hp ↦ image_eq_zero_of_notMem_tsupport fun hk ↦ hp (hbox hk)
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ c * deriv (fun s ↦ φ (s, p.2)) p.1
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ f c * deriv (fun y ↦ φ (p.1, y)) p.2
  have hφt_eq : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ φ p (1, 0) := fun ⟨t, x⟩ ↦
    (hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_left t x)).deriv
  have hφx_eq : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := fun ⟨t, x⟩ ↦
    (hφ_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)).deriv
  have hG₁_cont : Continuous G₁ := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ c * fderiv ℝ φ p (1, 0)) :=
      continuous_const.mul (hφ_fderiv_cont.clm_apply continuous_const)
    exact h1.congr fun p ↦ by simp [G₁, hφt_eq]
  have hG₂_cont : Continuous G₂ := by
    have h2 : Continuous (fun p : ℝ × ℝ ↦ f c * fderiv ℝ φ p (0, 1)) :=
      continuous_const.mul (hφ_fderiv_cont.clm_apply continuous_const)
    exact h2.congr fun p ↦ by simp [G₂, hφx_eq]
  have hG₁_zero : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, G₁ p = 0 := by
    intro ⟨t, x⟩ hp
    have hnot : (t, x) ∉ tsupport φ := fun hk ↦ hp (hbox hk)
    have hev_nhds : φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev_s : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] 0 :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hev_nhds)
    have hd : deriv (fun s ↦ φ (s, x)) t = 0 :=
      (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (0 : ℝ)) hev_s).deriv
    simp [G₁, hd]
  have hG₂_zero : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, G₂ p = 0 := by
    intro ⟨t, x⟩ hp
    have hnot : (t, x) ∉ tsupport φ := fun hk ↦ hp (hbox hk)
    have hev_nhds : φ =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev_y : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hev_nhds)
    have hd : deriv (fun y ↦ φ (t, y)) x = 0 :=
      (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const x (0 : ℝ)) hev_y).deriv
    simp [G₂, hd]
  have hInt₁ : ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, G₁ (t, x) = 0 := by
    refine integral_Ioi_prod_eq_zero_of_hasDerivAt_t (h := fun p ↦ c * φ p) ht₀ ht₀T
      hG₁_cont hG₁_zero (fun x t _ ↦ ?_) (fun x ↦ ?_)
    · have hφd := hφ_diff.differentiableAt (x := (t, x)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prod_left t x)
      have hcd := hφd.const_mul c
      simpa [G₁, hφt_eq] using hcd
    · refine ⟨?_, ?_⟩
      · simp [hφ_zero_compl (0, x) fun hm ↦ absurd hm.1.1 (not_le.mpr ht₀)]
      · simp [hφ_zero_compl (T + 1, x) fun hm ↦ by linarith [hm.1.2]]
  have hInt₂ : ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, G₂ (t, x) = 0 := by
    refine integral_Ioi_prod_eq_zero_of_hasDerivAt_x (h := fun p ↦ f c * φ p) hab
      hG₂_cont hG₂_zero (fun t _ x _ ↦ ?_) (fun t _ ↦ ?_)
    · have hφd := hφ_diff.differentiableAt (x := (t, x)).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_prod_right t x)
      have hcd := hφd.const_mul (f c)
      simpa [G₂, hφx_eq] using hcd
    · refine ⟨?_, ?_⟩
      · simp [hφ_zero_compl (t, a - 1) fun hm ↦ by linarith [hm.2.1]]
      · simp [hφ_zero_compl (t, b + 1) fun hm ↦ by linarith [hm.2.2]]
  have hG₁_int : Integrable G₁ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [← prod_measure_Ioi_univ]
    exact integrableOn_of_continuous_box hG₁_cont hG₁_zero
  have hG₂_int : Integrable G₂ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [← prod_measure_Ioi_univ]
    exact integrableOn_of_continuous_box hG₂_cont hG₂_zero
  have h_inner_add : ∀ t : ℝ,
      ∫ x : ℝ, (c * deriv (fun s ↦ φ (s, x)) t + f c * deriv (fun y ↦ φ (t, y)) x) =
        (∫ x : ℝ, G₁ (t, x)) + ∫ x : ℝ, G₂ (t, x) := by
    intro t
    have hi1 : Integrable (fun x ↦ G₁ (t, x)) := by
      refine (hG₁_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
          fun x hx ↦ ?_)
      by_contra hx_not
      exact hx (hG₁_zero (t, x) fun hm ↦ hx_not hm.2)
    have hi2 : Integrable (fun x ↦ G₂ (t, x)) := by
      refine (hG₂_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
          fun x hx ↦ ?_)
      by_contra hx_not
      exact hx (hG₂_zero (t, x) fun hm ↦ hx_not hm.2)
    exact integral_add hi1 hi2
  simp_rw [h_inner_add]
  rw [integral_add hG₁_int.integral_prod_left hG₂_int.integral_prod_left, hInt₁, hInt₂, add_zero]

/-- Every $C^1$ traveling wave $(t, x) \mapsto g(x - c t)$ is a classical solution of the
linear advection equation $\partial_t \rho + \partial_x (c \rho) = 0$. -/
theorem isScalarConservationClassicalSolution_linearAdvection (c : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) :
    IsScalarConservationClassicalSolution (fun u ↦ c * u) (fun t x ↦ g (x - c * t)) where
  contDiff :=
    (hg.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))).contDiffOn
  flux_differentiable := fun t _ x ↦ by
    have hg_d : HasDerivAt g (deriv g (x - c * t)) (x - c * t) :=
      (hg.differentiable (by simp)).differentiableAt.hasDerivAt
    have hx_lin : HasDerivAt (fun y ↦ y - c * t) 1 x :=
      (hasDerivAt_id x).sub_const (c * t)
    exact ((hg_d.comp x hx_lin).const_mul c).differentiableAt
  pde := fun t _ x ↦ by
    have hg_d : HasDerivAt g (deriv g (x - c * t)) (x - c * t) :=
      (hg.differentiable (by simp)).differentiableAt.hasDerivAt
    have ht_lin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      have h := ((hasDerivAt_id t).const_mul c).const_sub x
      simpa only [mul_one, id_eq] using h
    have hx_lin : HasDerivAt (fun y ↦ y - c * t) 1 x :=
      (hasDerivAt_id x).sub_const (c * t)
    have ht_deriv : deriv (fun s ↦ g (x - c * s)) t = deriv g (x - c * t) * (-c) :=
      (hg_d.comp t ht_lin).deriv
    have hx_deriv : deriv (fun y ↦ c * g (y - c * t)) x = c * (deriv g (x - c * t) * 1) :=
      ((hg_d.comp x hx_lin).const_mul c).deriv
    rw [ht_deriv, hx_deriv]
    ring

/-- Every $C^1$ traveling wave $(t, x) \mapsto g(x - c t)$ is a weak solution of the linear
advection equation $\partial_t \rho + \partial_x (c \rho) = 0$. -/
theorem isScalarConservationWeakSolution_linearAdvection (c : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) :
    IsScalarConservationWeakSolution (fun u ↦ c * u) (fun t x ↦ g (x - c * t)) :=
  (isScalarConservationClassicalSolution_linearAdvection c hg).isWeakSolution
    (contDiff_const.mul contDiff_id)

/-- The time-linear density $(t, x) \mapsto t$ is never a classical solution of a scalar
conservation law for any flux $f : \mathbb{R} \to \mathbb{R}$. -/
theorem not_isScalarConservationClassicalSolution_time (f : ℝ → ℝ) :
    ¬ IsScalarConservationClassicalSolution f (fun t _ ↦ t) := by
  intro h
  have hpde := h.pde 1 zero_lt_one 0
  have hdt : deriv (fun s : ℝ ↦ s) 1 = 1 := deriv_id 1
  have hdx : deriv (fun _ : ℝ ↦ f 1) 0 = 0 := deriv_const 0 (f 1)
  rw [hdt, hdx] at hpde
  norm_num at hpde

section Examples

/- Non-vacuity witness: quadratic Burgers flux $f(u) = u^2 / 2$ with constant state. -/
example : IsScalarConservationClassicalSolution (fun u ↦ u ^ 2 / 2) (fun _ _ ↦ (1 : ℝ)) :=
  isScalarConservationClassicalSolution_const _ 1

example : IsScalarConservationWeakSolution (fun u ↦ u ^ 2 / 2) (fun _ _ ↦ (1 : ℝ)) :=
  (isScalarConservationClassicalSolution_const (fun u ↦ u ^ 2 / 2) 1).isWeakSolution
    ((contDiff_id.pow 2).div_const 2)

/- Non-vacuity witness: smooth non-constant traveling wave for linear advection $c = 1$. -/
example : IsScalarConservationClassicalSolution (fun u ↦ 1 * u)
    (fun t x ↦ Real.sin (x - 1 * t)) :=
  isScalarConservationClassicalSolution_linearAdvection 1 Real.contDiff_sin

example : IsScalarConservationWeakSolution (fun u ↦ 1 * u)
    (fun t x ↦ Real.sin (x - 1 * t)) :=
  isScalarConservationWeakSolution_linearAdvection 1 Real.contDiff_sin

/- Sharpness witness: non-differentiable flux $f(u) = |u|$ still admits constant weak solutions. -/
example : IsScalarConservationWeakSolution (fun u ↦ |u|) (fun _ _ ↦ (2 : ℝ)) :=
  isScalarConservationWeakSolution_const _ 2

/- Sharpness witness: time-linear profile $(t, x) \mapsto t$ fails the classical PDE. -/
example : ¬ IsScalarConservationClassicalSolution (fun u ↦ u ^ 2 / 2) (fun t _ ↦ t) :=
  not_isScalarConservationClassicalSolution_time _

/- Sharpness witness: discontinuous Heaviside step flux excludes non-differentiable classical
profiles via `flux_differentiable`. -/
example :
    ¬ IsScalarConservationClassicalSolution
        (fun u : ℝ ↦ if 0 < u then (1 : ℝ) else 0) (fun _ x ↦ x) := by
  intro h
  have hc : ContinuousAt (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) 0 :=
    (h.flux_differentiable 1 zero_lt_one 0).continuousAt
  have ht : Tendsto (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (if (0 : ℝ) < 0 then (1 : ℝ) else 0) = 0 := by simp
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    eventually_nhdsWithin_of_forall fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' h1.symm) ht
  norm_num at h10

end Examples

end PaperLib.Analysis.PDE
